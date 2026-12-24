import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Defs
import Mathlib
/- [NEED-PC1] Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Place/Basic.lean L63-69 (Apache-2.0). Replace cpInt by actual Mathlib PadicComplexInt.
   Direct contact bound does not require a monogenic table or Pads. -/
noncomputable section
namespace Dot1ShaContact
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField Real
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} [Fact p.val.Prime]

private theorem integral_norm_le (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by
  have h : IsIntegral (PadicComplexInt p.val) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy, PadicComplex.norm_eq_norm]
  exact Valued.toNormedField.norm_le_one_iff.mpr y.property

theorem contact_nonneg (v w : FinEmb K p) : 0 ≤ padContact v w := by
  let f : 𝓞 K → ℝ := fun x => ‖v x - w x‖
  have hb (x : 𝓞 K) : f x ≤ 1 := by
    dsimp [f]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (integral_norm_le v x) (by simpa only [norm_neg] using integral_norm_le w x))
  have hu : (⨆ x : 𝓞 K, f x) ≤ 1 := ciSup_le hb
  have hn : 0 ≤ ⨆ x : 𝓞 K, f x :=
    (norm_nonneg _).trans (le_ciSup ⟨1, Set.forall_mem_range.mpr hb⟩ 0)
  change 0 ≤ -Real.log (⨆ x : 𝓞 K, f x)
  exact neg_nonneg.mpr (Real.log_nonpos hn hu)
theorem localDiffAt_nonneg (v : FinEmb K p) : 0 ≤ localDiffAt v := by
  classical
  rw [localDiffAt, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun w _ => contact_nonneg v w

end Dot1ShaContact
