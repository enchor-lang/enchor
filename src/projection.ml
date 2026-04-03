open Ast
open Typed_ast
open Network_ast
open Varset
open Common

(** {1 Errors} *)

exception Projection_error of string

let proj_error fmt = Printf.ksprintf (fun s -> raise (Projection_error s)) fmt

(** {1 Merging}

    Merging is used to reconcile the projections of the two branches of an
    [if] expression for processes that are not the condition owner.
    We use the simple definition: either both branches project to [NBot],
    or both project to [NBranch] from the same process with disjoint label
    sets (and we take their union). *)

let merge e1 e2 =
  match e1, e2 with
  | NBot, NBot -> NBot
  | NBranch (p1, bs1), NBranch (p2, bs2) ->
    if p1 <> p2 then
      proj_error "Cannot merge: branches from different processes (%s vs %s)" p1 p2;
    let labels1 = List.map fst bs1 in
    let labels2 = List.map fst bs2 in
    if List.exists (fun l -> List.mem l labels2) labels1 then
      proj_error "Cannot merge: overlapping labels in NBranch";
    NBranch (p1, bs1 @ bs2)
  | _ ->
    proj_error "Cannot merge: branches must both be NBot or both be NBranch with disjoint labels"

(** {1 Projected name}

    A choreographic definition [f(p1, ..., pn)] projects into per-process
    functions named [f_p1], ..., [f_pn]. *)

let projected_name (f : name) (i : int) : name =
  Printf.sprintf "%s_%d" f i

(** {1 Projection functions} *)

(** [project_expr p te] projects typed expression [te] for participant [p],
    returning a [network_expr].  The rules follow standard EPP:
      - A value or computation "at" [p] projects to itself; at any other
        process it projects to [NBot].
      - [Com(src, dst, e)]: [src] emits [NSend], [dst] emits [NRecv], others
        project the continuation.
      - [Select(src, dst, l, e)]: [src] emits [NSelect], [dst] emits
        [NBranch], others project the continuation.
      - [If]: the owner of the condition emits [NIf]; others use [merge] on
        the two projected branches. *)
let rec project_expr (p : process) (te : typed_expr) : network_expr =
  match te.te_desc with

  | TEUnit ->
    (match te.te_ty with
    | Ast.TyBase (Ast.TyUnit, q) ->
      if p = q then NUnit
      else NBot
    | _ ->
       proj_error "Type error: expected type TyUnit, got %s" p (string_of_ty te.te_ty))
  
  | TEInt n ->
    (match te.te_ty with
    | Ast.TyBase (Ast.TyInt, q) ->
      if p = q then NInt n
      else NBot
    | _ ->
       proj_error "Type error: expected type TyInt, got %s" p (string_of_ty te.te_ty))

  | TEBool b ->
    (match te.te_ty with
    | Ast.TyBase (Ast.TyBool, q) ->
      if p = q then NBool b
      else NBot
    | _ ->
       proj_error "Type error: expected type TyBool, got %s" p (string_of_ty te.te_ty))

  | TEString s ->
    (match te.te_ty with
    | Ast.TyBase (Ast.TyString, q) ->
      if p = q then NString s
      else NBot
    | _ ->
       proj_error "Type error: expected type TyString, got %s" p (string_of_ty te.te_ty))

  | TETuple es ->
    if ProcSet.mem p te.te_mentioned_procs then
      let _pes = List.map (project_expr p) es in
      NTuple _pes
    else
      NBot

  | TEVar x ->
    if ProcSet.mem p (mentioned_procs_of_ty te.te_ty) then
      NVar x
    else
      NBot

  | TELambda (param, ty, body) ->
    if ProcSet.mem p te.te_mentioned_procs then
      let _pty = project_ty p ty in
      let _pbody   = project_expr p body in
      NLambda (param, _pty, _pbody)
    else
      NBot

  | TEApp (f, arg) ->
    if ProcSet.mem p te.te_mentioned_procs then
      let _pf = project_expr p f in
      let _parg = project_expr p arg in
      NApp (_pf, _parg)
    else
      NBot

  | TELet (x, e1, e2) ->
    let _pe1 = project_expr p e1 in
    let _pe2 = project_expr p e2 in
    if ProcSet.mem p e1.te_mentioned_procs then
      NLet (x, _pe1, _pe2)
    else
      _pe2

  | TELetTuple (xs, e1, e2) ->
    let _pe1 = project_expr p e1 in
    let _pe2 = project_expr p e2 in
    if ProcSet.mem p e1.te_mentioned_procs then
      if ProcSet.mem p (mentioned_procs_of_ty e1.te_ty) then
        NLetTuple (xs, _pe1, _pe2)
      else
        NLet ("_", _pe1, _pe2)
    else
      _pe2

  | TEIf (cond, tb, fb) ->
    let _pcond = project_expr p cond in
    let _ptb   = project_expr p tb   in
    let _pfb   = project_expr p fb   in
    if ProcSet.mem p (mentioned_procs_of_ty cond.te_ty) then
      NIf (_pcond, _ptb, _pfb)
    else if ProcSet.mem p cond.te_mentioned_procs then
      NLet ("_", _pcond, merge _ptb _pfb)
    else
      merge _ptb _pfb

  | TELocal (mod_name, mod_proc, f, _, args) ->
    if p = mod_proc then
      let _pargs = List.map (project_expr p) args in
      NLocal (mod_name, f, _pargs)
    else
      (* Project arguments whose evaluation involves p *)
      List.fold_left (fun acc arg ->
        if ProcSet.mem p arg.te_mentioned_procs then
          NLet ("_", project_expr p arg, acc)
        else
          acc)
      NBot args

  | TECom (src, dst, e) ->
    let _pe = project_expr p e in
    if p = src then
      NSend (dst, _pe)
    else if p = dst then
      NRecv src
    else
      NApp (NBot, _pe)

  | TESelect (src, dst, l, e) ->
    let _pe = project_expr p e in
    if p = src then
      NSelect (dst, l, _pe)
    else if p = dst then
      NBranch (src, [(l, _pe)])
    else
      _pe

  | TECall (f, ps) ->
    (match List.find_index ((=) p) ps with
    | Some i ->
      let projected_f = projected_name f i in
      let other_procs = remove_nth i ps in
      NCall (projected_f, other_procs)
    | None -> NBot)

  | TETry { te_procs; te_handle_body; te_handlers; te_return=(x, _treturn) } ->
    if List.mem p te_procs then
      let _pbody = project_expr p te_handle_body in
      let _phandlers = List.map (fun h -> 
        let neffect_sig = project_effsig p h.teh_effect_sig in
        let nhdl_body = project_expr p h.teh_hdl_body in
        { nmultishot = h.teh_multishot; neffect_sig; nparam = h.teh_param; ncont = h.teh_cont; nhdl_body })
        te_handlers in
      let _pret = project_expr p _treturn in
      NTry { handle_body = _pbody; handlers = _phandlers; return = (x, _pret) }

    else if ProcSet.mem p te.te_mentioned_procs then
      let _pbody = project_expr p te_handle_body in
      let _pret = project_expr p _treturn in
      let _phandlers_merged = List.fold_left (fun acc h -> 
        let nhdl_body = project_expr p h.teh_hdl_body in
        merge acc nhdl_body)
        _pret te_handlers in

      (* Rename __hdl to cont variable in each handler *)
      let _phandlers_adjusted = (match _phandlers_merged with
        | NBranch (q, ls) -> 
          let ret_l = List.hd ls in
          let hdl_ls = List.tl ls in
          let adjusted_hdl_ls = List.map2 (fun (l, e) hdl -> (l, NLet (hdl.teh_cont, NVar "__hdl", e))) hdl_ls te_handlers in
          NBranch (q, ret_l::adjusted_hdl_ls)
        | _ -> NBot) in

      NLetRec ("__hdl", x, project_ty p te_handle_body.te_ty, _phandlers_adjusted, NApp (NVar "__hdl", _pbody))

    else
      NBot

  | TEBinOp (op, e1, e2) ->
    if ProcSet.mem p (mentioned_procs_of_ty te.te_ty) then
      let pe1 = project_expr p e1 in
      let pe2 = project_expr p e2 in
      let nop = match op with
        | Add -> NAdd | Sub -> NSub | Mul -> NMul | Div -> NDiv | Mod -> NMod in
      NBinOp (nop, pe1, pe2)
    else if ProcSet.mem p e1.te_mentioned_procs || ProcSet.mem p e2.te_mentioned_procs then
      NLet ("_", project_expr p e1, NLet ("_", project_expr p e2, NBot))
    else
      NBot

  | TECmpOp (op, e1, e2) ->
    if ProcSet.mem p (mentioned_procs_of_ty te.te_ty) then
      let pe1 = project_expr p e1 in
      let pe2 = project_expr p e2 in
      let nop = match op with
        | Eq -> NEq | Neq -> NNeq | Lt -> NLt | Gt -> NGt | Lte -> NLte | Gte -> NGte in
      NCmpOp (nop, pe1, pe2)
    else if ProcSet.mem p e1.te_mentioned_procs || ProcSet.mem p e2.te_mentioned_procs then
      NLet ("_", project_expr p e1, NLet ("_", project_expr p e2, NBot))
    else
      NBot

  | TEBoolOp (op, e1, e2) ->
    if ProcSet.mem p (mentioned_procs_of_ty te.te_ty) then
      let pe1 = project_expr p e1 in
      let pe2 = project_expr p e2 in
      let nop = match op with
        | And -> NAnd | Or -> NOr in
      NBoolOp (nop, pe1, pe2)
    else if ProcSet.mem p e1.te_mentioned_procs || ProcSet.mem p e2.te_mentioned_procs then
      NLet ("_", project_expr p e1, NLet ("_", project_expr p e2, NBot))
    else
      NBot
  
  | TENot e ->
    if ProcSet.mem p (mentioned_procs_of_ty te.te_ty) then
      let pe = project_expr p e in
      NNot pe
    else if ProcSet.mem p e.te_mentioned_procs then
      NLet ("_", project_expr p e, NBot)
    else 
      NBot

  | TEPerform ((eff, ps), e) ->
    if List.mem p ps then 
      let _pe = project_expr p e in
      let _peffsig = project_effsig p (eff, ps) in
      NPerform (_peffsig, _pe)
    else
      NBot

(** [project_ty p ty] projects choreographic source type [ty] for participant
    [p], returning a [network_ty].
    - [TyBase(b, q)]: if [p = q] returns [TyBase b]; otherwise [(*TODO*)]
    - [TyFun(args, ret, procs, effs)]: project each arg type and the return
      type; elide process annotations. *)
and project_ty (p : process) (ty : ty) : network_ty =
  match ty with
  | TyBase (b, q) ->
    ignore q;
    if p = q then
       let nb = match b with 
        | TyUnit -> TyNUnit
        | TyInt -> TyNInt 
        | TyBool -> TyNBool 
        | TyString -> TyNString 
        | TyLocal t -> TyNLocal t in
       TyNBase nb
    else 
      TyNBot

  | TyFun (arg, _procs, effs, ret) ->
    let _parg = project_ty p arg in
    let _pret  = project_ty p ret in
    if ProcSet.mem p (mentioned_procs_of_ty ty) then
      let _peffs = List.fold_left (fun acc eff ->
        if List.mem p (snd eff) then
          let projected_eff = project_effsig p eff in projected_eff :: acc 
        else acc)
       [] effs in
      TyNFun (_parg, _peffs, _pret)
    else
      TyNBot

  | TyTuple tys ->
    if ProcSet.mem p (mentioned_procs_of_ty ty) then
      let _ptys = List.map (project_ty p) tys in
      TyNTuple _ptys
    else
      TyNBot

and project_effsig (p : process) ((eff_name, eff_procs) : effsig) : effsig =
  match List.find_index ((=) p) eff_procs with
  | Some i ->
    let projected_eff_name = projected_name eff_name i in
    let other_procs = remove_nth i eff_procs in
    (projected_eff_name, other_procs)
  | None ->
    proj_error "project_effsig: this case should not happen. effsig: %s[%s], process: %s" eff_name (String.concat ", " eff_procs) p

(** {1 Top-level projection} *)

(** [project_toplevel decl] projects one choreographic top-level declaration,
    producing one [network_toplevel] per participant process. *)
let project_toplevel (decl : typed_toplevel) : network_toplevel list =
  match decl with
  | TEffect (eff_name, procs, ty_in, ty_out) ->
    List.mapi (fun i p ->
      let pty_in  = project_ty p ty_in  in
      let pty_out = project_ty p ty_out in
      NEffect (projected_name eff_name i, remove_nth i procs, pty_in, pty_out))
      procs
 
  | TDef (f, procs, params, ty, _, _body) ->
    if f = "main" then 
      List.iteri (fun i p ->
        Codegen.main_process := (p, projected_name f i)::(!Codegen.main_process))
        procs;
    List.mapi (fun i p ->
      let _pbody = project_expr p _body in
      let pty = project_ty p ty in
      let _pparams = List.map (fun (param_name, param_ty) -> (param_name, project_ty p param_ty)) params in
      NDef (projected_name f i, remove_nth i procs, _pparams, pty, _pbody))
      procs

(** [project_program decls] projects a complete choreographic program. *)
let project_program (decls : typed_toplevel list) : network_toplevel list =
  List.concat_map project_toplevel decls
