/-
  scripts/check_axioms.lean
  =========================
  Verifies that all exported theorems in `VerifiedFDD` depend strictly on standard Lean 4
  kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` or custom axioms.
-/
import VerifiedFDD

#print axioms VerifiedFDD.evalPolicy_drop_shadowed
#print axioms VerifiedFDD.compilePolicy_eval_eq
#print axioms VerifiedFDD.diffPolicies_some_sound
#print axioms VerifiedFDD.diffPolicies_none_iff
#print axioms VerifiedFDD.isRuleShadowed_iff
#print axioms VerifiedFDD.pruneShadowed_eval_eq
#print axioms VerifiedFDD.findShadowConflict_some_sound
#print axioms VerifiedFDD.findShadowConflict_none_iff
