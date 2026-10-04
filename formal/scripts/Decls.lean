import Choreff
open Lean Meta Elab Command

-- Dump every user-written `Choreff.*` declaration to decls.tsv:
--   name  kind  module  line  firstExplicitArgHead  resultHead
-- (kind: thm / prop = def returning Prop / type = inductive or def returning Sort / def)
def headConst (e : Expr) : String :=
  match e.getAppFn.constName? with
  | some n => n.toString
  | none => if e.isSort then "Sort" else "-"

elab "#decls" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut out := ""
  for (n, ci) in env.constants.toList do
    let some mi := env.getModuleIdxFor? n | continue
    let m := mods[mi.toNat]!
    if m.getRoot != `Choreff then continue
    if ((privateToUserName? n).getD n).isInternalDetail then continue
    if ci matches .ctorInfo _ then continue
    let some rng ← liftTermElabM <| findDeclarationRanges? n | continue
    if let some prng ← liftTermElabM <| findDeclarationRanges? n.getPrefix then
      if prng.range.pos == rng.range.pos then continue
    let (arg, res, isProp) ← liftTermElabM <| forallTelescopeReducing ci.type fun xs body => do
      let mut a := "-"
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then
          a := headConst (← whnfR d.type) ; break
      return (a, headConst body, (← isProp body))
    let kind := match ci with
      | .thmInfo _ => "thm"
      | .inductInfo _ => "type"
      | _ => if res == "Sort" then "type" else if isProp then "thm" else "def"
    let un := (privateToUserName? n).getD n
    out := out ++ s!"{un}\t{kind}\t{m}\t{rng.range.pos.line}\t{arg}\t{res}\n"
  IO.FS.writeFile "decls.tsv" out

#decls
