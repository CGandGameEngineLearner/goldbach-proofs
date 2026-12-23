import Conjectures.CenterManuscripts.TreeDiameterRatio.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset

namespace TreeRatio
noncomputable section

variable {x ρ δ : ℝ}

theorem low_mass {N : ℕ} (hρ : 0 ≤ ρ) (hR : value rn N ρ ≤ 1) (h : ℕ) :
    value (low h) N ρ ≤ 1 := by
  refine le_trans (sum_le_sum ?_) hR
  intro n _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small_le n h)) (pow_nonneg hρ _)

theorem copies_bound (hx : 0 ≤ x) (hx' : x ≤ 1/2) (d N : ℕ) (hd : 1 ≤ d) :
    copies d N x ≤ x^d + 2*(x^d)^2 := by
  have hl : x^d ≤ 1/2 := (pow_le_of_le_one hx (by linarith) (show d ≠ 0 by omega)).trans hx'
  have hz := pow_nonneg hx d
  have h : copies d N x = x^d * ∑ j ∈ range N, (x^d)^j := by
    rw [copies,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_comm (i+1),pow_mul,pow_succ']
  have e := geom_sum_mul_neg (x^d) N
  have hu : (∑ j ∈ range N, (x^d)^j) * (1-x^d) ≤ 1 := by
    rw [e]
    exact sub_le_self _ (pow_nonneg hz N)
  have hv : 1 ≤ (1+2*x^d)*(1-x^d) := by nlinarith
  rw [h]
  have hw := (le_of_mul_le_mul_right (hu.trans hv) (by linarith : 0 < 1-x^d))
  nlinarith [mul_le_mul_of_nonneg_left hw hz]

theorem moment_bound {N : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hr : 2*x^2 ≤ ρ)
    (hR : value rn N ρ ≤ 1) (h : ℕ) :
    moment (low (h+1)) N x ≤ value (low (h+1)) N x * (3+moment (low h) N x) := by
  have hρ : 0 ≤ ρ := le_trans (by positivity) hr
  have hu : (∑ d ∈ range N, (d : ℝ) * low h d * copies d N x) ≤
      moment (low h) N x + 2*value (low h) N ρ := by
    rw [moment,value,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d _
    by_cases hd : d = 0
    · subst d; simp [low,small_zero]
    have hb := copies_bound hx hx' d N (Nat.one_le_iff_ne_zero.mpr hd)
    have he : (d : ℝ)*(x^d)^2 ≤ ρ^d := by
      calc
        _ ≤ 2^d*(x^d)^2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.lt_two_pow_self : d < 2^d).le) (sq_nonneg _)
        _ = (2*x^2)^d := by rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hr _
    have h0 := Nat.cast_nonneg (α := ℝ) (low h d)
    have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg d) h0)
    linarith only [h1,mul_le_mul_of_nonneg_left he h0]
  refine (first_moment h N hx).trans (mul_le_mul_of_nonneg_left ?_ (value_nonneg _ _ hx))
  linarith [low_mass hρ hR h]

theorem growth_step (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (eq : x = ρ*(1+δ)) (n : ℕ) :
    x^n ≤ ρ^n + δ * (n*x^n) := by
  have hx : ρ ≤ x := by nlinarith
  have h0 := hρ.trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_right ih h0
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hx n) (mul_nonneg hρ hδ)
    have c := mul_le_mul_of_nonneg_left hx (mul_nonneg hδ (pow_nonneg h0 n))
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [a,b,c,congrArg (fun u => ρ^n * u) eq]

theorem shifted {N : ℕ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (eq : x = ρ*(1+δ))
    (hR : value rn N ρ ≤ 1) (h : ℕ) :
    value (low h) N x ≤ 1 + δ * moment (low h) N x := by
  refine le_trans ?_ (add_le_add_left (low_mass hρ hR h) _)
  rw [value,value,moment,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  linarith only [mul_le_mul_of_nonneg_left (growth_step hρ hδ eq n)
    (Nat.cast_nonneg (α := ℝ) (low h n))]

theorem initial_moment (N : ℕ) (hx : 0 ≤ x) :
    moment (low 0) N x ≤ x := by
  have hl : ∀ n, n ≠ 1 → low 0 n = 0 := by
    intro n hn
    rw [low,← bucket_card]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ho,hh⟩ := in_bucket.mp hp
    exact hn (ho.symm.trans (by rw [height_zero (Nat.eq_zero_of_le_zero hh),leaf_order]))
  by_cases h : 1 < N
  · unfold moment
    rw [sum_eq_single_of_mem 1 (mem_range.mpr h)]
    · simp [low,small_one]
    · intro n _ hn; simp [hl n hn]
  · have h0 : moment (low 0) N x = 0 := by
      apply sum_eq_zero
      intro n hn
      have := mem_range.mp hn
      simp [hl n (by omega)]
    rw [h0]
    exact hx

private theorem bootstrap {D A B : ℝ} (_hd : 0 ≤ D) (ha : 0 < A) (hb : B = A+3)
    (hδ : 0 ≤ δ) (hs : δ*B^2 ≤ 3) (he : D ≤ (1+δ*D)*A) : D ≤ B := by
  have h1 : δ*B*A ≤ 3 := by
    refine le_trans ?_ hs
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδ (by linarith))
  have h2 : 0 < 1-δ*A := by
    apply pos_of_mul_pos_left _ (show 0 ≤ B by linarith)
    linarith
  apply le_of_mul_le_mul_right _ h2
  linarith

theorem short_derivative {N : ℕ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (eq : x = ρ*(1+δ))
    (hx' : x ≤ 1/2) (hr : 2*x^2 ≤ ρ) (hR : value rn N ρ ≤ 1)
    (h : ℕ) (hs : δ*(6*((h : ℝ)+1))^2 ≤ 3) :
    moment (low h) N x ≤ 6*((h : ℝ)+1) := by
  have hx : 0 ≤ x := by rw [eq]; positivity
  induction h with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one]
    exact (initial_moment N hx).trans (by linarith)
  | succ h ih =>
    rw [Nat.cast_succ] at hs ⊢
    have hs' : δ*(6*((h : ℝ)+1))^2 ≤ 3 := by
      refine le_trans ?_ hs
      gcongr
      linarith
    refine bootstrap (A := 3+6*((h : ℝ)+1)) (sum_nonneg fun i _ => by positivity)
      (by positivity) (by ring) hδ hs ?_
    refine (moment_bound hx hx' hr hR h).trans ?_
    exact mul_le_mul (shifted hρ hδ eq hR _) (add_le_add_right (ih hs') _)
      (add_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity))
      (le_trans (value_nonneg _ _ hx) (shifted hρ hδ eq hR _))

theorem short_bound {N : ℕ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (eq : x = ρ*(1+δ))
    (hx' : x ≤ 1/2) (hr : 2*x^2 ≤ ρ) (hR : value rn N ρ ≤ 1)
    (h : ℕ) (hs : δ*(6*((h : ℝ)+1))^2 ≤ 3) {n : ℕ} (hn : n < N) :
    (small n h : ℝ)*x^n ≤ 2 := by
  have hx : 0 ≤ x := by rw [eq]; positivity
  have h1 := short_derivative hρ hδ eq hx' hr hR h hs
  have h2 := shifted hρ hδ eq hR h
  refine (coeff_le (low h) hn hx).trans (h2.trans ?_)
  have h3 : 3*(6*((h : ℝ)+1)) ≤ (6*((h : ℝ)+1))^2 := by nlinarith
  linarith only [hs,mul_le_mul_of_nonneg_left h3 hδ,mul_le_mul_of_nonneg_left h1 hδ]

end
end TreeRatio
