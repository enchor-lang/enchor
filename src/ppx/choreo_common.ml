
open Ppxlib
open Ast_of_ocaml

(* ================================================================== *)
(** {1 Types and environment} *)
(* ================================================================== *)

exception Type_error of string

let type_error fmt = Printf.ksprintf (fun s -> raise (Type_error s)) fmt

module StringSet = Set.Make(String)

(** Choreographic type — process ownership only; base types are left to OCaml. *)
type choreo_ty =
  | TyAt  of string
    (** Value at a single process. *)
  | TyFun of choreo_ty * string list * choreo_ty
    (** [TyFun (param_ty, proxy_procs, ret_ty)] — a choreographic function.
        [proxy_procs] are processes mentioned in the body but not in [param_ty]
        or [ret_ty]; they must be passed as extra channel arguments. *)

let rec type_equals t1 t2 =
  match t1, t2 with
  | TyAt p1, TyAt p2 -> p1 = p2
  | TyFun (arg1, ps1, ret1), TyFun (arg2, ps2, ret2) ->
    type_equals arg1 arg2
    && List.sort compare ps1 = List.sort compare ps2
    && type_equals ret1 ret2
  | _ -> Printf.eprintf "Types do not match\n"; false

let rec subst_procs_in_ty (subst: (string * string) list) (ty: choreo_ty) : choreo_ty =
  match ty with
  | TyAt p ->
    begin match List.assoc_opt p subst with
    | Some p' -> TyAt p'
    | None -> ty
    end
  | TyFun (param_ty, proxy_procs, ret_ty) ->
    let param_ty' = subst_procs_in_ty subst param_ty in
    let proxy_procs' = List.map (fun p ->
      match List.assoc_opt p subst with
      | Some p' -> p'
      | None -> p) proxy_procs in
    let ret_ty' = subst_procs_in_ty subst ret_ty in
    TyFun (param_ty', proxy_procs', ret_ty')

let rec string_of_choreo_ty ty =
  match ty with
  | TyAt p -> Printf.sprintf "[@at %s]" p
  | TyFun (param_ty, proxy_procs, ret_ty) ->
    let param_str = string_of_choreo_ty param_ty in
    let proxy_str = match proxy_procs with
      | [] -> ""
      | ps -> Printf.sprintf " [@via {%s}]" (String.concat ", " ps)
    in
    Printf.sprintf "(%s -> %s)%s" param_str (string_of_choreo_ty ret_ty) proxy_str


(* ================================================================== *)
(** {1 Type utilities} *)
(* ================================================================== *)

(** [choreo_ty_of_core_type ty] extracts the process annotation from an OCaml type. *)
let rec choreo_ty_of_core_type (ty : core_type) : choreo_ty =
  match ty.ptyp_desc with
  | Ptyp_constr (_, []) -> 
    begin match get_at_attribute ty.ptyp_attributes with
    | Some p -> TyAt p
    | None ->
      type_error "Primitive type %s must be annotated with [@at P]"
        (Format.asprintf "%a" Pprintast.core_type ty)
    end
  | Ptyp_arrow (_, param_ty, ret_ty) ->
    let param_choreo_ty = choreo_ty_of_core_type param_ty in
    let ret_choreo_ty = choreo_ty_of_core_type ret_ty in
    begin match get_via_attribute ty.ptyp_attributes with
    | Some proxy_procs ->
      TyFun (param_choreo_ty, proxy_procs, ret_choreo_ty)
    | None ->
      TyFun (param_choreo_ty, [], ret_choreo_ty)
    end
  | _ -> type_error "Unsupported type form: %s" (Format.asprintf "%a" Pprintast.core_type ty)

(** [mentioned_procs_of_ty ty] returns the processes structurally mentioned
    by the type.  Used to compute proxy-process sets for lambdas. *)
let rec mentioned_procs_of_ty (ty : choreo_ty) : StringSet.t =
  match ty with
  | TyAt p -> StringSet.singleton p
  | TyFun (param, proxy, ret) ->
    StringSet.(union (mentioned_procs_of_ty param) (union (StringSet.of_list proxy) (mentioned_procs_of_ty ret)))