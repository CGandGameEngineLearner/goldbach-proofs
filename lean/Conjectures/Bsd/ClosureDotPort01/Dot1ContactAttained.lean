import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Defs
import Mathlib.Analysis.Normed.Ring.Ultra
/- [NEED-PC1] Finite integral-basis maximum replaces the uniformizer-orbit argument
   for the contact-attainment cut only. No assertion of an inertia lift. -/
noncomputable section
namespace Dot1ContactAttained
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} [Fact p.val.Prime]

theorem exists_max_contact (v w : FinEmb K p) :
    ∃ x : 𝓞 K, ∀ y : 𝓞 K, ‖v y - w y‖ ≤ ‖v x - w x‖ := by
  classical
  let b := RingOfIntegers.basis K
  let T : Finset (𝓞 K) := insert 0 (Finset.univ.image b)
  let f : 𝓞 K →+ Cp p :=
    (v.comp (algebraMap (𝓞 K) K)).toAddMonoidHom -
    (w.comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  have hT : T.Nonempty := ⟨0, Finset.mem_insert_self ..⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image T (fun z => ‖f z‖) hT
  refine ⟨x, fun y => ?_⟩
  change ‖f y‖ ≤ ‖f x‖
  rw [← b.sum_repr y, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i _ => ?_)
  rw [map_zsmul, zsmul_eq_mul, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
  exact hmax _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩))

theorem contact_strict_of_pointwise (v w : FinEmb K p)
    (h : ∀ x : 𝓞 K, ‖v x - w x‖ < 1) :
    (⨆ x : 𝓞 K, ‖v x - w x‖) < 1 := by
  obtain ⟨x,hx⟩ := exists_max_contact v w
  exact (ciSup_le hx).trans_lt (h x)

end Dot1ContactAttained
