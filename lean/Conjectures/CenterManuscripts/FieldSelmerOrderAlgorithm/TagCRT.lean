import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CRT

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

variable {F : Type} [Field F] [NumberField F] [Algebra K F]

lemma tag_crt (hD : D ≠ 0) [Fintype (S F D)] :
    ∃ a : S F D → F, IsIntegral ℤ (((∑ w, a w) - 1)/(D:F)) ∧
      ∀ w, IsIntegral ℤ (a w) ∧ ∀ γ : GalH K F, push γ w ≠ w →
      IsIntegral ℤ (a w * γ (a w) / (D:F)) := by
  choose b hb using fun w : S F D =>
    crt hD hD (fun u => if w = u then (1:𝓞 F) else 0)
  let a (w : S F D) : F := b w
  have ht (u w : S F D) : close u.val D (a w) (if w = u then (1:F) else 0) := by
    split <;> rename_i e
    · simpa [e,a] using hb w u
    simpa [e,a] using hb w u
  have small (u w : S F D) (h : w ≠ u) : u.val.valuation F (a w / D) ≤ 1 := by
    simpa only [close,if_neg h,sub_zero] using ht u w
  refine ⟨a,divided ((IsIntegral.sum _ (fun w _ => (b w).property)).sub isIntegral_one)
    (fun u => ?_),fun w => ⟨(b w).property,fun γ h => ?_⟩⟩
  · have t : ∑ w : S F D, (if w = u then (1:F) else 0) = 1 := by simp
    nth_rw 1 [← t]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Valuation.map_sum_le _ (fun w _ => ht u w)
  · have hg : IsIntegral ℤ (γ (a w)) :=
      IsIntegral.map_of_comp_eq (RingHom.id ℤ) γ.toAlgHom.toRingHom (by ext;simp) (b w).property
    apply divided (IsIntegral.mul (b w).property hg)
    intro u
    by_cases e : w = u
    · have hn : w ≠ push γ⁻¹ u := by
        intro k;apply h
        exact (congrArg (push γ) k).trans (by rw [← push_mul,mul_inv_cancel,push_one,e])
      have hh := (move_le γ (push γ⁻¹ u) _).mpr (small _ _ hn)
      rw [← push_mul,mul_inv_cancel,push_one,map_div₀,map_natCast] at hh
      rw [mul_div_assoc,map_mul]
      exact mul_le_one₀ (bounded _ (b w).property) zero_le hh
    rw [mul_div_right_comm,map_mul]
    exact mul_le_one₀ (small u w e) zero_le (bounded _ hg)
end Places

end
end SelOrder
