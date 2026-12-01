(** Endpoint projection (EPP) pass for Choreff.

    This module consumes the annotation table filled by {!Choreo_tc} and the
    original choreographic expression AST, and produces one projected OCaml
    expression per process.  It mirrors the per-case helpers in [Choreo_tc]
    but only does projection — no type-checking. *)

open Ppxlib
open Ast_builder.Default
open Choreo_types
open Ppx_helpers
open Ast_of_ocaml

(* ================================================================== *)
(** {1 Types} *)
(* ================================================================== *)

(** Per-process projections returned by [epp_expr]. *)
type epp_res = {
  epp_projections : (string * expression) list;
  (** One entry per process in [epp_env.procs], in the same order. *)
  epp_mentioned   : StringSet.t;
  (** Processes with a non-[bottom] projection for this expression. *)
}

(** Environment for the EPP pass. *)
type epp_env = {
  procs      : string list;
  (** All participants of the definition being projected: the concrete
      processes first, then the census parameters.  This is the list
      [epp_projections] is keyed on, and its order fixes projection indices. *)
  census_vars : string list;
  (** The subset of [procs] that are census parameters. *)
  annots     : tc_annots;
  adtdefs    : adt_def list;
  effectdefs : (string * effect_sig) list;
}

(* ================================================================== *)
(** {1 Helpers} *)
(* ================================================================== *)

(** [proj_of ~loc epp proc] retrieves the projection for [proc], defaulting
    to [bottom] when absent. *)
let proj_of ~loc (epp : epp_res) (proc : string) : expression =
  List.assoc_opt proc epp.epp_projections |> Option.value ~default:(bottom ~loc)

(** [make_epp env f] maps [f] over [env.procs] to build an [epp_res].
    [epp_mentioned] is derived by checking which projected expressions are
    not syntactically [bottom]. *)
let make_epp (env : epp_env) (f : string -> expression) : epp_res =
  let projs = List.map (fun proc -> (proc, f proc)) env.procs in
  let mentioned = List.fold_left (fun acc (proc, e) ->
    match e.pexp_desc with
    | Pexp_ident { txt = Lident "bottom"; _ } -> acc
    | _ -> StringSet.add proc acc
  ) StringSet.empty projs in
  { epp_projections = projs; epp_mentioned = mentioned }

(** [epp_apply ~loc env f_epp args_epp] folds function application over
    a list of argument projections. *)
let rec epp_apply ~loc (env : epp_env) (f_epp : epp_res) (args_epp : epp_res list)
    : epp_res =
  match args_epp with
  | [] -> f_epp
  | arg_epp :: rest ->
    let all_mentioned = StringSet.union f_epp.epp_mentioned arg_epp.epp_mentioned in
    let res = make_epp env (fun proc ->
      if StringSet.mem proc all_mentioned then
        eapply ~loc (proj_of ~loc f_epp proc) [proj_of ~loc arg_epp proc]
      else
        bottom ~loc)
    in
    epp_apply ~loc env res rest

(** [resolve env slots] classifies a use site's process-argument slots against
    the census variables in scope. *)
let resolve (env : epp_env) (slots : proc_slot list) : (proc_args, string) result =
  resolve_proc_slots ~census_vars:env.census_vars slots

(** [param_name_of param] returns the variable name bound by a [function_param]. *)
let param_name_of (param : function_param) : string =
  match param.pparam_desc with
  | Pparam_val (Nolabel, None, pat) ->
    begin match pat.ppat_desc with
    | Ppat_constraint ({ ppat_desc = Ppat_var { txt = x; _ }; _ }, _) -> x
    | Ppat_var { txt = x; _ } -> x
    | _ -> type_error "Unsupported parameter pattern"
    end
  | _ -> type_error "Only unlabelled value parameters are supported"

(* ================================================================== *)
(** {1 Main projection} *)
(* ================================================================== *)

let rec epp_expr (env : epp_env) (expr : expression) : epp_res =
  let loc = expr.pexp_loc in

  (* Emit an error node for all processes at this location. *)
  let error_epp msg =
    let err_node = pexp_extension ~loc (Location.error_extensionf ~loc "%s" msg) in
    { epp_projections = List.map (fun p -> (p, err_node)) env.procs;
      epp_mentioned   = StringSet.of_list env.procs }
  in

  (* Check if TC marked this expression as an error. *)
  match Hashtbl.find_opt env.annots loc with
  | Some (TCError msg) -> error_epp msg
  | _ ->

  (* [%at P body] — localized expression *)
  match deconstruct_at_ext expr with
  | Some (proc, base_expr) ->
    make_epp env (fun p -> if p = proc then base_expr else bottom ~loc)
  | None ->

  (* com(P, Q) — value communication *)
  match deconstruct_com expr with
  | Some (p, q, args) ->
    let c_epp = make_epp env (fun proc ->
      if proc = p then eapply ~loc (evar ~loc "send") [evar ~loc (proc_var q)]
      else if proc = q then eapply ~loc (evar ~loc "recv") [evar ~loc (proc_var p)]
      else bottom ~loc)
    in
    if List.is_empty args then c_epp
    else epp_apply ~loc env c_epp (List.map (fun (_, a) -> epp_expr env a) args)
  | None ->

  (* [fun](P...) — top-level function application *)
  match deconstruct_toplevel_fun expr with
  | Some (fun_name, slots, args) ->
    begin match resolve env slots with
    | Error msg -> error_epp msg
    | Ok pa ->
      (* One census argument holding k concrete processes emits k *identical*
         projected calls, one into each of those processes' entries. *)
      let parts = participants_of_proc_args pa in
      let f_epp = make_epp env (fun proc ->
        match participant_index parts proc with
        | None -> bottom ~loc
        | Some i ->
          eapply ~loc (evar ~loc (projected_name fun_name i))
            (other_participant_exps ~loc parts i))
      in
      if List.is_empty args then f_epp
      else epp_apply ~loc env f_epp (List.map (fun (_, a) -> epp_expr env a) args)
    end
  | None ->

  (* M.f (P) args — a library function called locally at P: [%at P M.f] args *)
  match deconstruct_local_call expr with
  | Some (p, f, args) ->
    let f_epp = make_epp env (fun proc -> if proc = p then f else bottom ~loc) in
    if List.is_empty args then f_epp
    else epp_apply ~loc env f_epp (List.map (fun (_, a) -> epp_expr env a) args)
  | None ->

  (* perform ((Eff P...) arg...) *)
  match deconstruct_perform expr with
  | Some ((eff_name, slots), arg_exprs) ->
    let args_epp = List.map (fun a -> epp_expr env a) arg_exprs in
    begin match List.assoc_opt eff_name env.effectdefs, resolve env slots with
    | None, _ -> error_epp (Printf.sprintf "Effect %s not found" eff_name)
    | _, Error msg -> error_epp msg
    | Some ed, Ok pa ->
      let parts = participants_of_proc_args pa in
      make_epp env (fun proc ->
        match participant_index parts proc with
        | Some i ->
          let arg_projs = List.map (fun a -> proj_of ~loc a proc) args_epp in

          let arg_projs = if List.length ed.ed_params = 1 && List.length args_epp > 1 then
            if List.for_all (fun a -> not (StringSet.mem proc a.epp_mentioned)) args_epp then
              [bottom ~loc]
            else
              [pexp_tuple ~loc arg_projs]
          else
            arg_projs
          in

          let proc_payload = payload_exp ~loc (other_participant_exps ~loc parts i) in
          let args_tuple =
            if List.length arg_projs = 1 then List.hd arg_projs
            else pexp_tuple ~loc arg_projs
          in
          let eff_proj_name = projected_name eff_name i in
          eapply ~loc (evar ~loc "perform")
            [pexp_construct ~loc (Located.mk ~loc (Lident eff_proj_name))
               (Some (pexp_tuple ~loc [proc_payload; args_tuple]))]

        | None ->
          if List.exists (fun a -> StringSet.mem proc a.epp_mentioned) args_epp then
            eapply ~loc (bottom ~loc) (List.map (fun a -> proj_of ~loc a proc) args_epp)
          else
            bottom ~loc)
    end
  | None ->

  (* (Ctor(P...)) val_arg... — choreographic ADT constructor *)
  match deconstruct_ctor_app expr with
  | Some (ctor_name, proc_args, val_args) ->
    let vals_epp = List.map (fun v -> epp_expr env v) val_args in
    make_epp env (fun proc ->
      match List.find_index (fun p -> p = proc) proc_args with
      | None -> bottom ~loc
      | Some i ->
        let ctor_proj = projected_name ctor_name i in
        let data_exps = List.map (fun v -> proj_of ~loc v proc) vals_epp in
        let arg_expr = match data_exps with
          | []  -> None
          | [x] -> Some x
          | xs  -> Some (pexp_tuple ~loc xs)
        in
        pexp_construct ~loc (Located.mk ~loc (Lident ctor_proj)) arg_expr)
  | None ->

  (* select(P,Q) "lbl"; rest — label selection followed by continuation *)
  match expr.pexp_desc with
  | Pexp_sequence (sel_expr, rest)
    when Option.is_some (deconstruct_select sel_expr) ->
    let (p_slot, q_slot, lbl) = Option.get (deconstruct_select sel_expr) in
    let rest_epp = epp_expr env rest in
    let recipient = resolve_participant ~census_vars:env.census_vars q_slot in
    begin match resolve_participant ~census_vars:env.census_vars p_slot with
    | PSCensus _ ->
      (* TC rejects a census sender; this is unreachable in a well-typed body. *)
      error_epp "Choreff: a census may not be the sender of a select"
    | PSProc p ->
      (* Every recipient — each member of a literal set, or the single generic
         member a census parameter stands for — projects to the same [branch],
         which is why [merge] handles census branches with no changes. *)
      let recipient_names = participant_names recipient in
      make_epp env (fun proc ->
        let rest_proj = proj_of ~loc rest_epp proc in
        if proc = p then
          let sel = match recipient with
            | PSProc q ->
              eapply ~loc (evar ~loc "select") [evar ~loc (proc_var q); estring ~loc lbl]
            | PSCensus c ->
              eapply ~loc (evar ~loc "select_all") [census_arg_exp ~loc c; estring ~loc lbl]
          in
          esequence ~loc [sel; rest_proj]
        else if List.mem proc recipient_names then
          pexp_match ~loc
            (eapply ~loc (evar ~loc "branch") [evar ~loc (proc_var p)])
            [case ~lhs:(ppat_constant ~loc (Pconst_string (lbl, loc, None)))
                  ~guard:None ~rhs:rest_proj;
             case ~lhs:(ppat_any ~loc)
                  ~guard:None
                  ~rhs:(eapply ~loc (evar ~loc "failwith")
                          [estring ~loc ("Unexpected label in branch from " ^ p)])]
        else
          rest_proj)
    end
  | _ ->

  (* match/handler expression *)
  match deconstruct_match_with expr with
  | Some (body, parsed_cases) ->
    let body_epp = epp_expr env body in
    let handle_cases =
      List.filter_map (function Handle (a,b,c,d,e,f) -> Some (a,b,c,d,e,f) | _ -> None)
        parsed_cases
    in
    let pattern_cases =
      List.filter_map (function Pattern (p, e) -> Some (p, e) | _ -> None)
        parsed_cases
    in
    let typed_pattern_cases_epp =
      List.map (fun (pat, case_expr) -> (pat, epp_expr env case_expr)) pattern_cases
    in
    begin match Hashtbl.find_opt env.annots loc with
    | Some (MatchScrut scrut_ty) ->
      (* Pure ADT pattern match *)
      make_epp env (fun proc ->
        let scrut_proj = proj_of ~loc body_epp proc in
        if StringSet.mem proc (mentioned_procs_of_ty scrut_ty) then
          (* Owner: generate a match expression with projected patterns *)
          let cases_proj = List.map (fun (pat, case_epp) ->
            let pat_proj = project_pattern ~adt_defs:env.adtdefs proc pat scrut_ty in
            case ~lhs:pat_proj ~guard:None ~rhs:(proj_of ~loc case_epp proc)
          ) typed_pattern_cases_epp in
          pexp_match ~loc scrut_proj cases_proj
        else
          (* Non-owner: merge branch projections *)
          let cases_projs =
            List.map (fun (_, case_epp) -> proj_of ~loc case_epp proc)
              typed_pattern_cases_epp
          in
          let cases_merged =
            List.fold_left (merge ~loc) (List.hd cases_projs) (List.tl cases_projs)
          in
          if StringSet.mem proc body_epp.epp_mentioned then
            pexp_let ~loc Nonrecursive
              [value_binding ~loc ~pat:(ppat_any ~loc) ~expr:scrut_proj]
              cases_merged
          else
            cases_merged)

    | Some (HandlerScrut { scrut_ty; handler_procs }) ->
      (* Handler match (effect handling) *)
      let common_proc_args = handler_procs in
      let common_proc_args_set = StringSet.of_list common_proc_args in
      let common_cont = match handle_cases with
        | [] -> type_error "Internal error: handler match with no effect cases"
        | cases -> common_cont_name (List.map (fun (_, _, _, c, _, _) -> c) cases)
      in
      let handle_cases_epp = List.map (fun (eff_name, proc_args, eff_arg_pat, cont, h_body, is_multishot) ->
        (eff_name, proc_args, eff_arg_pat, cont, epp_expr env h_body, is_multishot)
      ) handle_cases in
      let all_mentioned =
        List.fold_left (fun acc (_, case_epp) -> StringSet.union acc case_epp.epp_mentioned)
          (List.fold_left (fun acc (_, _, _, _, h_epp, _) -> StringSet.union acc h_epp.epp_mentioned)
            body_epp.epp_mentioned
            handle_cases_epp)
          typed_pattern_cases_epp
      in
      make_epp env (fun proc ->
        if StringSet.mem proc common_proc_args_set then begin
          (* Owner: emit the full effect-handler match *)
          let body_proj = proj_of ~loc body_epp proc in
          let handle_cases_proj =
            List.map (fun (eff_name, proc_slots, eff_arg_pat, cont_name, h_epp, is_multishot) ->
              let parts =
                match resolve env proc_slots with
                | Ok pa -> participants_of_proc_args pa
                | Error _ -> []   (* TC already reported this; EPP does not run *)
              in
              let i = participant_index parts proc |> Option.value ~default:0 in
              let eff_proj_name = projected_name eff_name i in
              let h_proj = proj_of ~loc h_epp proc in

              let proc_args_exp = payload_exp ~loc (other_participant_exps ~loc parts i) in

              let eff_arg_ty = match Hashtbl.find_opt env.annots eff_arg_pat.ppat_loc with
                | Some (HandlerArgTy ty) -> ty
                | _ -> type_error "Internal error: missing HandlerArgTy annotation"
              in
              let projected_arg_pat = project_pattern ~adt_defs:env.adtdefs proc eff_arg_pat eff_arg_ty in
              let eff_ctor_pat =
                ppat_construct ~loc
                  (Located.mk ~loc (Lident eff_proj_name))
                  (Some (ppat_tuple ~loc
                    [ppat_var ~loc (Located.mk ~loc "__procs"); projected_arg_pat]))
              in
              let eff_handler_pat = ppat_effect ~loc eff_ctor_pat (ppat_var ~loc (Located.mk ~loc "__cont")) in
              let eff_handler_guard =
                pexp_apply ~loc (evar ~loc "=")
                  [(Nolabel, evar ~loc "__procs"); (Nolabel, proc_args_exp)]
              in
              let continuation =
                if is_multishot then
                  pexp_apply ~loc (evar ~loc "clone_continuation") [Nolabel, evar ~loc "__cont"]
                else
                  evar ~loc "__cont"
              in
              let cont_expr =
                pexp_fun ~loc Nolabel None (ppat_var ~loc (Located.mk ~loc "__arg"))
                  (pexp_apply ~loc (evar ~loc "continue")
                    [Nolabel, continuation; Nolabel, evar ~loc "__arg"])
              in
              case ~lhs:eff_handler_pat ~guard:(Some eff_handler_guard)
                ~rhs:(pexp_let ~loc Nonrecursive
                  [value_binding ~loc
                    ~pat:(ppat_var ~loc (Located.mk ~loc cont_name))
                    ~expr:cont_expr]
                  h_proj)
            ) handle_cases_epp
          in

          let ret_cases =
            List.map (fun (pat, case_epp) ->
              let pat_proj = project_pattern ~adt_defs:env.adtdefs proc pat scrut_ty in
              case ~lhs:pat_proj ~guard:None ~rhs:(proj_of ~loc case_epp proc)
            ) typed_pattern_cases_epp
          in
          pexp_match ~loc body_proj (handle_cases_proj @ ret_cases)

        end else if StringSet.mem proc all_mentioned then begin
          (* Non-owner: wrap all branches in a recursive continuation *)
          let pattern_case_projs =
            List.map (fun (_, case_epp) -> proj_of ~loc case_epp proc)
              typed_pattern_cases_epp
          in
          let match_proj =
            List.fold_left (merge ~loc) (List.hd pattern_case_projs) (List.tl pattern_case_projs)
          in
          let handle_branch_projs =
            List.map (fun (_, _, _, _, h_epp, _) -> proj_of ~loc h_epp proc) handle_cases_epp
          in
          let all_projs = match_proj :: handle_branch_projs in
          let merged =
            List.fold_left (merge ~loc) (List.hd all_projs) (List.tl all_projs)
          in
          let h_param = pparam_val ~loc Nolabel None (ppat_any ~loc) in
          let h_body = pexp_function ~loc [h_param] None (Pfunction_body merged) in
          let h_binding = value_binding ~loc
            ~pat:(ppat_var ~loc (Located.mk ~loc common_cont))
            ~expr:h_body
          in
          pexp_let ~loc Recursive [h_binding]
            (eapply ~loc (evar ~loc common_cont) [bottom ~loc])

        end else
          bottom ~loc)

    | _ ->
      error_epp "Internal EPP error: missing MatchScrut/HandlerScrut annotation"
    end

  | None ->

  (* ── Structural dispatch ─────────────────────────────────────── *)
  match expr.pexp_desc with

  | Pexp_construct ({ txt = Lident ctor_name; _ }, Some proc_arg_expr) ->
    (* (Ctor(P)) with no value argument — zero-data choreographic ADT constructor *)
    begin match parse_concrete_proc_tuple proc_arg_expr with
    | Some proc_args ->
      make_epp env (fun proc ->
        match List.find_index (fun p -> p = proc) proc_args with
        | None -> bottom ~loc
        | Some i ->
          let ctor_proj = projected_name ctor_name i in
          pexp_construct ~loc (Located.mk ~loc (Lident ctor_proj)) None)
    | None ->
      error_epp (Printf.sprintf "EPP: unsupported constructor application form: %s"
        (Pprintast.string_of_expression expr))
    end

  | Pexp_ident { txt = Lident x; _ } ->
    let procs = match Hashtbl.find_opt env.annots loc with
      | Some (VarProcs ps) -> ps
      | _ -> StringSet.empty
    in
    make_epp env (fun proc ->
      if StringSet.mem proc procs then evar ~loc x else bottom ~loc)

  | Pexp_function (params, _constraint, Pfunction_body body) ->
    let param_infos = List.map (fun param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_constraint (_, core_ty); _ }) ->
        (param, choreo_ty_of_core_type core_ty, core_ty)
      | Pparam_val (Nolabel, None, _) ->
        type_error "EPP: lambda parameter must carry a type annotation"
      | _ ->
        type_error "EPP: unsupported parameter form"
    ) params in
    let body_epp = epp_expr env body in
    let param_mentioned =
      List.fold_left (fun acc (_, param_ty, _) ->
        StringSet.union acc (mentioned_procs_of_ty param_ty))
        StringSet.empty param_infos
    in
    let mentioned = StringSet.union body_epp.epp_mentioned param_mentioned in
    make_epp env (fun proc ->
      if StringSet.mem proc mentioned then
        let body_proj = proj_of ~loc body_epp proc in
        let proj_params = List.map (fun (param, _, param_core_ty) ->
          let x = param_name_of param in
          pparam_val ~loc Nolabel None
            (ppat_constraint ~loc
              (ppat_var ~loc (Located.mk ~loc x))
              (project_type proc param_core_ty))
        ) param_infos in
        pexp_function ~loc proj_params None (Pfunction_body body_proj)
      else
        bottom ~loc)

  | Pexp_apply (f, args) ->
    let f_epp    = epp_expr env f in
    let args_epp = List.map (fun (_, a) -> epp_expr env a) args in
    epp_apply ~loc env f_epp args_epp

  | Pexp_let (Nonrecursive, bindings, body) ->
    let rhs_epps = List.map (fun vb ->
      let rhs_epp = epp_expr env vb.pvb_expr in
      let rhs_ty = match Hashtbl.find_opt env.annots vb.pvb_pat.ppat_loc with
        | Some (BindTy ty) -> ty
        | _ -> type_error "EPP: missing BindTy annotation on let-binding RHS"
      in
      (vb, rhs_epp, rhs_ty)
    ) bindings in
    let body_epp = epp_expr env body in
    make_epp env (fun proc ->
      let proj_bindings = List.filter_map (fun (vb, rhs_epp, rhs_ty) ->
        if StringSet.mem proc rhs_epp.epp_mentioned then
          let expr_proj = proj_of ~loc rhs_epp proc in
          if StringSet.mem proc (mentioned_procs_of_ty rhs_ty) then
            let pat_proj = project_pattern ~adt_defs:env.adtdefs proc vb.pvb_pat rhs_ty in
            Some { vb with pvb_pat = pat_proj; pvb_expr = expr_proj; pvb_loc = loc }
          else
            Some (value_binding ~loc ~pat:(ppat_any ~loc) ~expr:expr_proj)
        else
          None
      ) rhs_epps in
      let body_proj = proj_of ~loc body_epp proc in
      match proj_bindings with
      | [] -> body_proj
      | _  -> pexp_let ~loc Nonrecursive proj_bindings body_proj)

  | Pexp_ifthenelse (cond, tb, fb_opt) ->
    let cond_p = match Hashtbl.find_opt env.annots loc with
      | Some (CondOwner p) -> p
      | _ -> type_error "EPP: missing CondOwner annotation on if-then-else"
    in
    let cond_epp = epp_expr env cond in
    let tb_epp   = epp_expr env tb in
    let fb_epp   = match fb_opt with
      | Some fb -> epp_expr env fb
      | None    -> make_epp env (fun p -> if p = cond_p then eunit ~loc else bottom ~loc)
    in
    make_epp env (fun proc ->
      let cond_proj = proj_of ~loc cond_epp proc in
      let tb_proj   = proj_of ~loc tb_epp proc in
      let fb_proj   = proj_of ~loc fb_epp proc in
      let hint = merge_hint ~census_owned:(List.mem cond_p env.census_vars) in
      if proc = cond_p then
        pexp_ifthenelse ~loc cond_proj tb_proj (Some fb_proj)
      else if StringSet.mem proc cond_epp.epp_mentioned then
        pexp_let ~loc Nonrecursive
          [value_binding ~loc ~pat:(ppat_any ~loc) ~expr:cond_proj]
          (merge ~loc ~hint tb_proj fb_proj)
      else
        merge ~loc ~hint tb_proj fb_proj)

  | Pexp_tuple exprs ->
    let exprs_epp = List.map (epp_expr env) exprs in
    let mentioned = List.fold_left (fun acc e -> StringSet.union acc e.epp_mentioned)
      StringSet.empty exprs_epp in
    make_epp env (fun proc ->
      if StringSet.mem proc mentioned then
        pexp_tuple ~loc (List.map (fun e -> proj_of ~loc e proc) exprs_epp)
      else
        bottom ~loc)

  | Pexp_sequence (e1, e2) ->
    let e1_epp = epp_expr env e1 in
    let e2_epp = epp_expr env e2 in
    let mentioned = StringSet.union e1_epp.epp_mentioned e2_epp.epp_mentioned in
    make_epp env (fun proc ->
      if StringSet.mem proc mentioned then
        let e2_proj = proj_of ~loc e2_epp proc in
        if StringSet.mem proc e1_epp.epp_mentioned then
          (* [let _ = e1 in e2] rather than [e1; e2]: e1's projection need not be unit. *)
          pexp_let ~loc Nonrecursive 
            [value_binding ~loc ~pat:(ppat_any ~loc) ~expr:(proj_of ~loc e1_epp proc)]
            e2_proj
        else
          e2_proj
      else
        bottom ~loc)

  | _ ->
    error_epp (Printf.sprintf "EPP: unsupported expression form: %s"
      (Pprintast.string_of_expression expr))
