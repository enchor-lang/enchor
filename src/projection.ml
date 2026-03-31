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

  | TEVar x ->
    if ProcSet.mem p (mentioned_procs_of_ty te.te_ty) then
      NVar x
    else
      NBot

  | TELambda (params, body) ->
    if ProcSet.mem p te.te_mentioned_procs then
      let _pparams = List.map (fun (x, ty) -> (x, project_ty p ty)) params in
      let _pbody   = project_expr p body in
      NLambda (_pparams, _pbody)
    else
      NBot

  | TEApp (f, args) ->
    if ProcSet.mem p te.te_mentioned_procs then
      let _pf = project_expr p f in
      let _pargs = List.map (project_expr p) args in
      NApp (_pf, _pargs)
    else
      NBot

  | TELet (x, e1, e2) ->
    let _pe1 = project_expr p e1 in
    let _pe2 = project_expr p e2 in
    if ProcSet.mem p e1.te_mentioned_procs then
      NLet (x, _pe1, _pe2)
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
      NBot

  | TECom (src, dst, e) ->
    let _pe = project_expr p e in
    if p = src then
      NSend (dst, _pe)
    else if p = dst then
      NRecv src
    else
      NApp (NBot, [_pe])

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

  | TETry _ ->
    (*TODO: deferred — effect handler projection *)
    failwith "TODO: TETry (deferred)"

  | TEPerform _ ->
    (*TODO: deferred — effect perform projection *)
    failwith "TODO: TEPerform (deferred)"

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
       let nb = match b with TyInt -> TyNInt | TyBool -> TyNBool | TyString -> TyNString | TyLocal t -> TyNLocal t in
       TyNBase nb
    else 
      TyNBot

  | TyFun (args, ret, _procs, effs) ->
    let _pargs = List.map (project_ty p) args in
    let _pret  = project_ty p ret in
    if ProcSet.mem p (mentioned_procs_of_ty ty) then
      let _peffs = List.map (project_effsig p) effs in
      TyNFun (_pargs, _pret, _peffs)
    else
      TyNBot

and project_effsig (p : process) ((eff_name, eff_procs) : effsig) : effsig =
  match List.find_index ((=) p) eff_procs with
  | Some i ->
    let projected_eff_name = projected_name eff_name i in
    let other_procs = remove_nth i eff_procs in
    (projected_eff_name, other_procs)
  | None ->
    failwith "project_effsig: this case should not happen"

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
 
  | TDef (f, procs, ty, _, _body) ->
    if f = "main" then 
      List.iteri (fun i p ->
        Codegen.main_process := (p, projected_name f i)::(!Codegen.main_process))
        procs;
    List.mapi (fun i p ->
      let _pbody = project_expr p _body in
      let pty = project_ty p ty in
      NDef (projected_name f i, remove_nth i procs, pty, _pbody))
      procs

(** [project_program decls] projects a complete choreographic program. *)
let project_program (decls : typed_toplevel list) : network_toplevel list =
  List.concat_map project_toplevel decls
