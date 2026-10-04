import Choreff
import Batteries.Tactic.Lint

-- `lake env lean scripts/Lint.lean` (from formal/).  docBlame (missing docstrings) is off.
-- Accepted reports: `dupNamespace` on the constructors of the term type `Choreo.Choreo`
-- (named after its language); `explicitVarsOfIff` (left explicit to keep call sites);
-- `unusedArguments` on the derived `Repr Effect` instance.
#lint only unusedArguments defLemma simpNF simpComm simpVarHead synTaut dupNamespace
  checkUnivs explicitVarsOfIff unusedHavesSuffices in Choreff
