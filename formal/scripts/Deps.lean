import Choreff
open Lean Elab Command

-- For every `Choreff.*` module M, print the `Choreff.*` modules whose declarations M's
-- declarations use:  `M: A B C`.  Used by scripts/min_imports.py.
-- Auxiliary constants (`foo.eq_1`, `foo.match_1`, `foo.proof_1`, ...) can be realized in
-- several modules; attribute them to the module of their base declaration.

def isAuxComponent (s : String) : Bool :=
  s.startsWith "_" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
  s.startsWith "match_" || s.startsWith "proof_" || s == "splitter" ||
  s == "eq_def" || s == "eq_unfold" || s == "fun_cases" || s == "induct" ||
  s == "mutual_induct" || s == "induct_unfolding"

/-- Truncate at the first auxiliary component (after removing privacy), if that
leaves a declaration that exists. -/
def baseName (env : Environment) (n : Name) : Name :=
  let comps := ((privateToUserName? n).getD n).components
  match comps.findIdx? (fun c => match c with | .str _ s => isAuxComponent s | _ => false) with
  | some i =>
    let b := Name.mkStr' (comps.take i)
    if i > 0 && env.contains b then b else n
  | none => n
where
  Name.mkStr' (cs : List Name) : Name := cs.foldl (fun acc c => acc ++ c) .anonymous

elab "#deps" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut uses : Std.HashMap Name NameSet := {}
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? (baseName env n) | continue
    let m := mods[i.toNat]!
    if m.getRoot != `Choreff then continue
    let mut s := uses.getD m {}
    for c in ci.getUsedConstantsAsSet do
      if let some j := env.getModuleIdxFor? (baseName env c) then
        let m' := mods[j.toNat]!
        if m'.getRoot == `Choreff && m' != m then s := s.insert m'
    uses := uses.insert m s
  let mut out := ""
  for (m, s) in uses.toList do
    out := out ++ s!"{m}:" ++ String.join (s.toList.map (" " ++ toString ·)) ++ "\n"
  IO.FS.writeFile "deps.txt" out

#deps
