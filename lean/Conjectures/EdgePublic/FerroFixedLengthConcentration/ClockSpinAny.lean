import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSpinLinear

noncomputable section
namespace FTOD.FixedClock.Spin
open Finset CD
open scoped Classical Topology

variable {I : Type} [Fintype I]

def mask (A B : Finset I) (u : I → Bool) : ℝ :=
  if (∀ i ∈ A, u i = true) ∧ (∀ i ∈ B, u i = false) then 1 else 0

lemma cheap_mask (A B : Finset I) : Cheap I (mask A B) := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    rw [show mask A ∅ = up A by funext u; simp [mask,up]]
    exact cheap_up A
  | @insert i B _ ih =>
    have he : mask A (insert i B) = fun u => mask A B u + (-1)*mask (insert i A) B u := by
      funext u
      cases hi : u i <;> simp [mask,hi]
      split <;> simp [*]
    rw [he]
    exact cheap_add (ih A) (cheap_multiple (ih (insert i A)) (by norm_num))

lemma cheap_any (f : (I → Bool) → ℝ) (hf : ∀ u, |f u| ≤ 1) : Cheap I f := by
  let A (v : I → Bool) := univ.filter fun i => v i = true
  let B (v : I → Bool) := univ.filter fun i => v i = false
  have hm (v u : I → Bool) : mask (A v) (B v) u = if v = u then 1 else 0 := by
    unfold mask
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h,h'⟩
      funext i
      cases hv : v i
      · exact (h' i (mem_filter.mpr ⟨mem_univ _,hv⟩)).symm
      exact (h i (mem_filter.mpr ⟨mem_univ _,hv⟩)).symm
    rintro rfl
    exact ⟨fun _ hi => (mem_filter.mp hi).2,fun _ hi => (mem_filter.mp hi).2⟩
  have eq : f = fun u => ∑ v, f v * mask (A v) (B v) u := by
    funext u
    simp only [hm,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact eq.symm ▸ (cheap_sum univ (fun v u => f v*mask (A v) (B v) u)
    (fun v => cheap_multiple (cheap_mask _ _) (hf v)))


end FTOD.FixedClock.Spin
