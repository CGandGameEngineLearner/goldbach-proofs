import Conjectures.Bsd.ClosureExportRadcomC05Ext

/-! Private exact finite sign expectation cut from original C05/Perm/Signs.lean
55a69bd529fa9a85e824dde02f40b6232dfde41c and accepted actual C05Ext 082810ac3c71035b88448f589b1fe47ac2692e40.
No copied sign carrier, no geometry/metric claim. NEED-PC1. -/
noncomputable section
namespace Dot3Private.P14
open scoped BigOperators
open Conjectures.Bsd.SeedC05.PermCharge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem cancel (e : ι → ZMod 2) {f : (ι → ZMod 2) → ℝ}
    (h : ∀ q, f (q + e) = -f q) : 𝔼 q, f q = 0 := by
  have : 𝔼 q, -f q = 𝔼 q, f q :=
    Fintype.expect_equiv (Equiv.addRight e) _ _ (fun q ↦ (h q).symm)
  rw [Finset.expect_neg_distrib] at this
  linarith
theorem expect_signVec_R504 (i : ι) : 𝔼 q, signVec q i = 0 := by
  apply cancel (fun _ ↦ 1)
  simp [signVec_apply, signVal_add]
theorem expect_signVec_mul_R504 (i j : ι) :
    𝔼 q, signVec q i * signVec q j = if i = j then 1 else 0 := by
  split
  · subst j; simp
  · rename_i hij
    apply cancel (fun k ↦ if k = j then 1 else 0)
    simp [signVec_apply, signVal_add, hij]
end Dot3Private.P14
