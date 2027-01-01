import Conjectures.EdgePublic.FerroPressureDifferentiability.StableGap

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

variable {Ω : Type} [Fintype Ω]

theorem quad_exchange (f : Ω → ℂ) (u v p q : Ω → Bool) (x y r s : ℂ) :
    quadVal f u q p v x s r y = quadVal f u v p q x y r s := by
  unfold quadVal wire
  exact sum_congr rfl fun _ _ => by ring

theorem quad_pulse {f : Ω → ℂ} {u v p q : Ω → Bool} (h : quadFree f u v p q)
    {a b r z : ℂ} (hr : ‖r‖ < 1) (hb : ‖b‖ < ‖a‖)
    (hz : ‖z‖ * (1+‖r‖)^2 < (‖a‖-‖b‖)^2) :
    dualTie f u v p q a b + z * dualTie f u q p v 1 r ≠ 0 := by
  have h' : quadFree f u q p v := by
    intro x hx y hy r hr s hs
    rw [quad_exchange]
    exact h x hx s hs r hr y hy
  have h1 := (quad_bound h hb).1
  have h2 := (quad_bound h' (a := 1) (b := r) (by simpa using hr)).2
  rw [quad_exchange,norm_one] at h2
  have h3 := norm_pos_iff.mpr (h 0 (by simp) 0 (by simp) 0 (by simp) 0 (by simp))
  have hlt : ‖z * dualTie f u q p v 1 r‖ < ‖dualTie f u v p q a b‖ := by
    rw [norm_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hz h3).trans_le h1
  intro he
  rw [show dualTie f u v p q a b = _ from eq_neg_of_add_eq_zero_left he, norm_neg] at hlt
  exact lt_irrefl _ hlt

def normalized (α m : ℝ) (i : Option Bool) (z r : ℂ)
    (u v : Bool → Bool) :=
  gate α m i z u v * tag r (u false) * tag r (u true)

lemma normal_eq (α m : ℝ) (i : Option Bool) (z r : ℂ) (u v : Bool → Bool) :
    normalized α m i z r u v =
    let a := multiplier α m i true
    let b := multiplier α m i false * r
    tie a b (u false) (v false) * tie a b (u true) (v true) +
      extra α i z * (tie 1 r (u false) (v true) * tie 1 r (u true) (v false)) := by
  have he : (u = v) ↔ u false = v false ∧ u true = v true :=
    ⟨fun h => by rw [h]; simp, fun h => funext fun x => by cases x; exact h.1; exact h.2⟩
  have hs : (v = fun i => u (!i)) ↔ v false = u true ∧ v true = u false :=
    ⟨fun h => by rw [h]; simp, fun h => funext fun x => by cases x; exact h.1; exact h.2⟩
  unfold normalized gate
  simp only [he,hs]
  cases i <;> cases u false <;> cases u true <;> cases v false <;> cases v true <;>
    simp [tag,tie,pulse,multiplier,extra] <;> ring

lemma normal_ne {f : Ω → ℂ} (u v : Ω → Bool → Bool)
    (h : quadFree f (fun w => u w false) (fun w => v w false)
      (fun w => u w true) (fun w => v w true))
    {α m : ℝ} (ha : 0 < α) (ha' : α ≤ 1/1000) (hm : |m| ≤ 1/2) (i : Option Bool)
    {z r : ℂ} (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1/1000) :
    (∑ w, f w * normalized α m i z r (u w) (v w)) ≠ 0 := by
  have hg := gap_gate ha ha' hm i hr hz
  have hh := quad_pulse h hr hg.1 hg.2
  refine Ne.symm ((Ne.symm hh).trans_eq ?_)
  unfold dualTie
  simp only [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [normal_eq]; ring

end FTOD.Press.Disc
