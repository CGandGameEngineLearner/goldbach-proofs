import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasureGate

noncomputable section
namespace FTOD.Press
open Matrix NormedSpace Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

namespace Basis

variable {l : ℕ} {J : Type} [Fintype J]

def raw (e : Pairs l J) (β t : ℝ) (r : J → Pair) :=
  ∑ x : Col l, ∑ y : Col l, Axis.tilted l β t x y * W e r x y

def law (e : Pairs l J) (β t : ℝ) (r : J → Pair) :=
  raw e β t r / part l β t

lemma raw_nn (e : Pairs l J) (β t : ℝ) (r : J → Pair) : 0 ≤ raw e β t r := by
  have he : raw e β t r = factor r * (vec e r ⬝ᵥ (Axis.tilted l β t *ᵥ vec e r)) := by
    simp only [raw,W_eq,mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  exact mul_nonneg (prod_nonneg fun _ _ => by unfold coeff; split <;> norm_num)
    (FSM.psd_quad (Axis.tilted_pos _ _ _) _)

theorem law_nn (e : Pairs l J) {β : ℝ} (hb : 0 < β) (t : ℝ) (r : J → Pair) :
    0 ≤ law e β t r := div_nonneg (raw_nn _ _ _ _) (part_pos l hb t).le

lemma sum_switch {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {R : Type} [AddCommMonoid R] (f : X → Y → Z → R) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem law_pattern (e : Pairs l J) (β t m : ℝ) (f : (J → ℝ) → ℝ) :
    ∑ r, law e β t r * f (edgeSum e m ((encode e).symm r)) =
      ∑ u, diagLaw l β t u * f (edgeSum e m u) := by
  have hp (x y : Col l) (r : J → Pair) :
      Axis.tilted l β t x y * W e r x y / part l β t * f (edgeSum e m ((encode e).symm r)) =
      W e r x y * ((Axis.tilted l β t x y / part l β t) * f (edgeSum e m x)) := by
    by_cases he : W e r x y = 0
    · simp [he]
    rw [edge_compat _ _ _ _ _ he]
    ring
  simp only [law,raw,sum_div,sum_mul]
  rw [sum_switch]
  simp only [hp,← sum_mul,W_id,ite_mul,one_mul,zero_mul]
  simp [diagLaw]

theorem law_sum (e : Pairs l J) {β : ℝ} (hb : 0 < β) (t : ℝ) :
    ∑ r, law e β t r = 1 := by
  have h := law_pattern e β t 0 (fun _ => 1)
  simp only [mul_one,diagLaw,← sum_div] at h
  refine h.trans ?_
  change trace (Axis.tilted l β t) / part l β t = 1
  exact div_eq_of_eq_mul (part_pos _ hb _).ne' (by rw [Axis.tilted_trace,one_mul])

def damp (e : Pairs l J) (t α m : ℝ) (x : Col l) :=
  ∏ j, (Real.exp (-t*α*edgeSum e m x j) : ℂ)

lemma damp_eq (e : Pairs l J) (t α m : ℝ) (ι : J → Option Bool) (z : ℂ)
    (r : J → Pair) :
    (∏ j, pulse α (ι j) z (face e m false ((encode e).symm r) j)
      (face e m true ((encode e).symm r) j) (sgn (r j)) *
      (Real.exp (-t*α*(face e m false ((encode e).symm r) j + face e m true ((encode e).symm r) j)):ℂ)) =
     (∏ j, test α m (ι j) z (r j)) * damp e t α m ((encode e).symm r) := by
  rw [prod_mul_distrib]
  refine congrArg (· * _) (prod_congr rfl fun j _ => ?_)
  have he : bits e ((encode e).symm r) j = r j := congrFun ((encode e).apply_symm_apply r) j
  dsimp only [test,face]
  rw [show ((encode e).symm r) (e (j,false)) = (r j).1 from congrArg Prod.fst he,
    show ((encode e).symm r) (e (j,true)) = (r j).2 from congrArg Prod.snd he]

theorem law_read (e : Pairs l J) (β t m α : ℝ) (ι : J → Option Bool) (z : ℂ) :
    row (law e β t) (fun r => face e m false ((encode e).symm r))
      (fun r => face e m true ((encode e).symm r)) (fun r j => sgn (r j)) t α ι z =
      reading e β t α m ι z := by
  unfold row reading
  simp only [damp_eq]
  simp only [law,raw,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,sum_div,sum_mul]
  rw [sum_switch]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, gate_product,sum_mul,mul_sum,sum_div]
  refine sum_congr rfl fun r _ => ?_
  by_cases he : W e r x y = 0
  · simp [he]
  have he' : damp e t α m ((encode e).symm r) = damp e t α m x := by
    unfold damp
    rw [edge_compat e m r x y he]
  rw [he']
  unfold damp
  ring

end Basis

end FTOD.Press
end
