module

public import EHP.CircleSliceContinuity
public import EHP.RealLineTransversality
public import EHP.WeightedRealRootStability

@[expose] public section

noncomputable section

open Polynomial Complex Filter Set MeasureTheory
open scoped Topology ENNReal Classical

namespace EHP

/-- Circles through zero, including their limiting line at `t = 0`.
For a unit `a` and positive `t`, the radius is `1/t`. -/
def circleThroughZero (a : ℂ) (t : ℝ) : Set ℂ :=
  {w | t * ‖w‖ ^ 2 = 2 * (a * w).im}

def clippedCircleInverse (p : ℂ[X]) (a : ℂ) (t R : ℝ) : Set ℂ :=
  {z | p.eval z ∈ circleThroughZero a t ∧ ‖p.eval z‖ ≤ R}

def movingCircleSlice (p : ℂ[X]) (a : ℂ) (t : ℝ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C t * (circleSlice p u h + 1) - C 2 * realSlice (C a * p) u h

def targetDiskSlice (p : ℂ[X]) (R : ℝ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (R ^ 2) - (circleSlice p u h + 1)

theorem movingCircleSlice_eval (p : ℂ[X]) (a : ℂ) (t : ℝ) (u : ℂ) (h x : ℝ) :
    (movingCircleSlice p a t u h).eval x =
      t * ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ^ 2 -
        2 * (a * p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im := by
  simp only [movingCircleSlice, eval_sub, eval_mul, eval_C, eval_add, eval_one,
    circleSlice_eval, realSlice_eval, sub_add_cancel]

theorem targetDiskSlice_eval (p : ℂ[X]) (R : ℝ) (u : ℂ) (h x : ℝ) :
    (targetDiskSlice p R u h).eval x =
      R ^ 2 - ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ^ 2 := by
  simp only [targetDiskSlice, eval_sub, eval_C, eval_add, eval_one,
    circleSlice_eval, sub_add_cancel]

theorem movingCircleSlice_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (movingCircleSlice p a t u h).natDegree ≤ 2 * p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_C_mul_le _ _).trans
    simpa only [natDegree_add_one] using (circleSlice_degree_and_top_coeff p hp hn u hu h).1
  · exact (natDegree_C_mul_le _ _).trans ((realSlice_natDegree_le _ _ _).trans
      ((natDegree_C_mul_le _ _).trans (by omega)))

theorem targetDiskSlice_natDegree_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (R : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (targetDiskSlice p R u h).natDegree ≤ 2 * p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · simpa only [natDegree_add_one] using (circleSlice_degree_and_top_coeff p hp hn u hu h).1

theorem movingCircleSlice_top_coeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (movingCircleSlice p a t u h).coeff (2 * p.natDegree) = t := by
  have hb : (realSlice (C a * p) u h).natDegree < 2 * p.natDegree :=
    ((realSlice_natDegree_le _ _ _).trans (natDegree_C_mul_le _ _)).trans_lt (by omega)
  simp only [movingCircleSlice, coeff_sub, coeff_C_mul, coeff_add,
    (circleSlice_degree_and_top_coeff p hp hn u hu h).2,
    coeff_one, ite_eq_right (by omega : 2 * p.natDegree ≠ 0),
    coeff_eq_zero_of_natDegree_lt hb, add_zero, mul_one, mul_zero, sub_zero]

theorem movingCircleSlice_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (t : ℝ) (ht : t ≠ 0)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) : movingCircleSlice p a t u h ≠ 0 := by
  intro he
  have H := movingCircleSlice_top_coeff p hp hn a t u hu h
  rw [he, coeff_zero] at H
  exact ht H.symm

theorem tendsto_scaled_realSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : Tendsto A atTop (𝓝 a)) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (realSlice (C (A k) * P k) u h).coeff j) atTop
      (𝓝 ((realSlice (C a * p) u h).coeff j)) := by
  apply Complex.continuous_im.continuousAt.tendsto.comp
  apply tendsto_coeff_comp_fixed (fun k => C (A k) * P k) (C a * p) _ n
    (fun k => (natDegree_C_mul_le _ _).trans (hP k)) ((natDegree_C_mul_le _ _).trans hp)
  intro i
  simp only [coeff_C_mul]
  exact ha.mul (hc i)

theorem tendsto_movingCircleSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (t : ℝ) (ht : Tendsto T atTop (𝓝 t)) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (movingCircleSlice (P k) (A k) (T k) u h).coeff j) atTop
      (𝓝 ((movingCircleSlice p a t u h).coeff j)) := by
  simp only [movingCircleSlice, coeff_sub, coeff_C_mul, coeff_add]
  exact (ht.mul ((tendsto_circleSlice_coeff P p n hP hp hc u h j).add tendsto_const_nhds)).sub
    (tendsto_const_nhds.mul (tendsto_scaled_realSlice_coeff P p n hP hp hc A a ha u h j))

theorem tendsto_targetDiskSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (R : ℝ) (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (targetDiskSlice (P k) R u h).coeff j) atTop
      (𝓝 ((targetDiskSlice p R u h).coeff j)) := by
  simp only [targetDiskSlice, coeff_sub, coeff_add]
  exact tendsto_const_nhds.sub
    ((tendsto_circleSlice_coeff P p n hP hp hc u h j).add tendsto_const_nhds)

theorem mem_clippedCircleInverse_slice (p : ℂ[X]) (a : ℂ) (t R : ℝ)
    (hR : 0 ≤ R) (u : ℂ) (h x : ℝ) :
    u * ((x : ℂ) + (h : ℂ) * I) ∈ clippedCircleInverse p a t R ↔
      (movingCircleSlice p a t u h).eval x = 0 ∧ 0 ≤ (targetDiskSlice p R u h).eval x := by
  simp only [clippedCircleInverse, circleThroughZero, mem_ofPred_eq,
    movingCircleSlice_eval, targetDiskSlice_eval]
  rw [sub_eq_zero]
  exact and_congr_right (fun _ => by
    have hn := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * I)))
    constructor <;> intro H <;> nlinarith)

theorem ae_movingCircleSlice_zero_simple (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : a ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (movingCircleSlice p a 0 (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (movingCircleSlice p a 0 (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  have hdeg : 0 < (C a * p).natDegree := by rw [natDegree_C_mul ha]; exact hn
  filter_upwards [ae_realSlice_simple_real_roots (C a * p) hdeg θ] with h hh
  intro x hx hd
  simp only [movingCircleSlice, C_0, zero_mul, zero_sub, eval_neg,
    eval_mul, eval_C, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hx
  apply hh x hx
  simpa only [movingCircleSlice, C_0, zero_mul, zero_sub, derivative_neg,
    derivative_C_mul, eval_neg, eval_mul, eval_C, neg_eq_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] using hd

end EHP
