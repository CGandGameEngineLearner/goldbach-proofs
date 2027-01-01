import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndQuota
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelSlab

noncomputable section
namespace FTOD.HC.Final
open Finset Filter Equiv Press
open scoped Classical Topology

variable {l : ℕ} {β b h t d δ ε m : ℝ}


def lin (a c : X l → ℝ) (A : Finset (E l)) :=
  ∑ x, a x * (miss x A - c x)

def flag (r z : ℝ) : ℝ := if r < z then 1 else 0

lemma flag_nn (r z : ℝ) : 0 ≤ flag r z := by unfold flag; split <;> norm_num

lemma flag_le (r z : ℝ) : flag r z ≤ 1 := by unfold flag; split <;> norm_num

lemma law_pos {D : ℕ} (hb : 0 < β) (p : Path l D) : 0 ≤ law β p := by
  apply prod_nonneg
  intro i _
  apply ker_nonneg
  unfold time small
  split <;> positivity

lemma slab_one (l : ℕ) (β h : ℝ) : slab l β h (fun _ => 1) = part l β h := by
  rw [← sum_slab (show 0 < 1 by decide)]
  simp only [mul_one]
  exact sum_law (show 0 < 1 by decide) β (weight h)

lemma slab_lin {a c : ℝ} (hb : 0 < β) (h : ℝ)
    {f g k : Finset (E l) → ℝ} (ht : ∀ A, f A ≤ a*g A+c*k A) :
    slab l β h f ≤ a*slab l β h g+c*slab l β h k := by
  have h1 : 0 < (1:ℕ) := by decide
  rw [← sum_slab h1,← sum_slab h1,← sum_slab h1,Finset.mul_sum,
    Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  refine (mul_le_mul_of_nonneg_left (ht (seen p))
    (mul_nonneg (law_pos hb p) (weight_pos _ _).le)).trans_eq ?_
  ring

open EndWindow in
lemma compare_point {r : ℝ} (hb : 0 < b) {k : ℕ} (hq : 0 ≤ quota t k)
    (hd : 0 < d) (ε z : ℝ) (σ : Perm (X l)) :
    weight 0 σ * flag (ε*V l) z ≤
    Real.exp ((-quota t k * r - d*ε)*V l) * (weight t σ * Real.exp (d*z)) +
      Real.exp (b*r*V l) * (weight 0 σ * bias b k σ) := by
  have h0 := weight_pos 0 σ
  have ht := weight_pos t σ
  have hp : 0 < bias b k σ := Real.exp_pos _
  by_cases hm : cnt univ k σ < r*V l
  · refine (mul_le_of_le_one_right h0.le (flag_le _ _)).trans ?_
    refine (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [bias,mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right h0.le (Real.one_le_exp (by
      linarith only [mul_lt_mul_of_pos_left hm hb]))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  unfold flag
  split
  · rename_i hz
    rw [mul_one,mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (quota_weight t k σ)
      (show 0 ≤ Real.exp ((-quota t k*r - d*ε)*V l) * Real.exp (d*z) by positivity))
    rw [mul_assoc,← Real.exp_add,← Real.exp_add]
    exact le_mul_of_one_le_right h0.le (Real.one_le_exp (by
      linarith only [mul_lt_mul_of_pos_left hz hd,
        mul_le_mul_of_nonneg_left (not_lt.mp hm) hq]))
  rw [mul_zero]
  positivity

open EndWindow in
theorem compare_slabs {r : ℝ} (hb : 0 < β) (hp : 0 < b)
    {k : ℕ} (hq : 0 ≤ quota t k) (hd : 0 < d) (ε : ℝ)
    (g : Finset (E l) → ℝ) :
    slab l β 0 (fun A => flag (ε*V l) (g A)) ≤
    Real.exp ((-quota t k * r - d*ε)*V l) *
      slab l β t (fun A => Real.exp (d*g A)) +
      Real.exp (b*r*V l) * total l β (fun σ => weight 0 σ * bias b k σ) := by
  have h1 : 0 < (1:ℕ) := by decide
  rw [← sum_slab h1,← sum_slab h1,← sum_law h1,
    Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  refine (le_of_eq (mul_assoc _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (compare_point (r:=r) hp hq hd ε (g (seen p)) (net p)) (law_pos hb p)).trans_eq ?_
  ring

lemma cost_part (hb : 0 < β) {r q : ℝ}
    (hpress : press β t l - press β 0 l ≤ q*r+d*ε) :
    Real.exp ((-q*r - d*(3*ε))*V l) * (part l β t * Real.exp (ε*d*V l)) ≤
    part l β 0 * decay (d*ε) l := by
  have hZ : part l β t = part l β 0 *
      Real.exp ((press β t l - press β 0 l)*V l) := by
    rw [← log_ratio _ hb,Real.exp_log (div_pos (part_pos l hb _) (part_zero _ hb))]
    field_simp [(part_zero l hb).ne']
  rw [hZ,mul_assoc,mul_left_comm,← Real.exp_add,← Real.exp_add,decay]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right hpress (volume_pos l).le])) (part_zero _ hb).le

end FTOD.HC.Final
