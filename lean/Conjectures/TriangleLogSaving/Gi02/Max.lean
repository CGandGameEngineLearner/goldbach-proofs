import Conjectures.TriangleLogSaving.Gi02.Base
import Conjectures.TriangleLogSaving.Gi02.Energy

-- Uses our verified DC04 character identities.
open Finset Filter Real DR MeasureTheory
open scoped Topology Classical
noncomputable section
namespace PhaseWin

private def vel (k : ℕ) : ℂ := ((2*π*(-1*k):ℝ):ℂ)*Complex.I
private def dp (t : ℝ) (k : ℕ) := pr t k * vel k

private theorem diffPr (k : ℕ) (t : ℝ) :
    HasDerivAt (fun a => pr a k) (dp t k) t := by
  by_cases hk : k.Prime
  · simp only [dp, pr, ite_eq_left hk, vel, e]
    exact (((((hasDerivAt_id' t).neg.mul_const (k:ℝ)).const_mul (2*π)).ofReal_comp).mul_const
      Complex.I).cexp
  · simp only [dp, pr, ite_eq_right hk, zero_mul]
    exact hasDerivAt_const t 0

private theorem changeBound (F D : ℝ → ℂ)
    (hd : ∀ t, HasDerivAt F (D t) t) (hc : Continuous D)
    {l a r : ℝ} (hl : l ≤ a) (hr : a ≤ r) :
    ‖F a‖ ≤ ‖F l‖ + ∫ t in l..r, ‖D t‖ := by
  refine (norm_le_insert' (F a) (F l)).trans ?_
  apply add_le_add_right
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable l a)]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [Set.uIoc_of_le hl, ← intervalIntegral.integral_of_le hl]
  exact intervalIntegral.integral_mono_interval le_rfl hl hr
    (Eventually.of_forall fun _ => norm_nonneg _) (hc.norm.intervalIntegrable l r)

private theorem prCost (x : ℕ) (g : ℕ → ℂ) (C : ℝ)
    (hg : ∀ k < 2*x, ‖g k‖ ≤ if k.Prime then C else 0) :
    ∑ k ∈ range (2*x), ‖g k‖^2 ≤ (primes x).card * C^2 := by
  apply le_trans (sum_le_sum fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) (hg k (mem_range.mp hk)) 2)
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, sum_const,
    nsmul_eq_mul, primes]
  exact le_rfl

private theorem prN (t : ℝ) (k : ℕ) :
    ‖pr t k‖ = if k.Prime then 1 else 0 := by
  simp [pr, apply_ite norm, norm_e]

private theorem dpN (x : ℕ) (t : ℝ) (k : ℕ) (hk : k < 2*x) :
    ‖dp t k‖ ≤ if k.Prime then 16*(x:ℝ) else 0 := by
  rw [dp, norm_mul, prN]
  split
  · simp [vel, Real.norm_of_nonneg Real.pi_pos.le]
    have h : (k:ℝ) < 2*x := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α := ℝ) k)]
  · simp

private theorem waveChange (M n : ℕ) (f : ℕ → ℂ) :
    (∀ t, HasDerivAt (fun u => corr M f (pr u) n) (corr M f (dp t) n) t) ∧
      Continuous (fun t => corr M f (dp t) n) := by
  constructor
  · intro t
    exact HasDerivAt.fun_sum (u := range M)
      (A := fun y u => f y * pr u ((n+M-y) % M))
      (fun y _ => (diffPr ((n+M-y) % M) t).const_mul (f y))
  · apply continuous_finsetSum
    intro y _
    apply continuous_const.mul
    exact (continuous_iff_continuousAt.mpr fun t => (diffPr ((n+M-y) % M) t).continuousAt).mul
      continuous_const

theorem maximal (x : ℕ) (hx : 1 ≤ x) (f : ℕ → ℂ) (B : ℝ)
    (hf : ∀ a, ‖tr (2*x) f a‖ ≤ B) (s : Finset ℕ) (hs : s ⊆ range (2*x))
    (θ : ℝ) (a : ℕ → ℝ) (ha : ∀ n ∈ s, |a n-θ| * x ≤ 1) :
    (∑ n ∈ s, ‖corr (2*x) f (pr (a n)) n‖)^2 ≤
      10000*(s.card:ℝ)*B^2*(primes x).card := by
  have xp : (0:ℝ) < x := by exact_mod_cast hx
  let R := √((s.card:ℝ)*B^2*(primes x).card)
  have rp : 0 ≤ R := sqrt_nonneg _
  have rs : R^2 = (s.card:ℝ)*B^2*(primes x).card := sq_sqrt (by positivity)
  have est (g : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
      (hg : ∀ k < 2*x, ‖g k‖ ≤ if k.Prime then C else 0) :
      ∑ n ∈ s, ‖corr (2*x) f g n‖ ≤ R*C := by
    apply le_of_sq_le_sq _ (mul_nonneg rp hC)
    have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun n => ‖corr (2*x) f g n‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    refine cs.trans ?_
    rw [mul_pow, rs, mul_assoc (s.card:ℝ) _ _, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
    exact (bound (by omega) f g B hf).trans
      (mul_le_mul_of_nonneg_left (prCost x g C hg) (sq_nonneg _))
  let l := θ - 1/x
  let r := θ + 1/x
  have hlr : l ≤ r := by unfold l r; linarith [show 0 ≤ 1/(x:ℝ) by positivity]
  let D := fun n t => ‖corr (2*x) f (dp t) n‖
  have dc (n : ℕ) : Continuous (D n) := (waveChange (2*x) n f).2.norm
  have area : (∑ n ∈ s, ∫ t in l..r, D n t) ≤ 32*R := by
    rw [← intervalIntegral.integral_finsetSum (f := D)
      (fun n _ => (dc n).intervalIntegrable l r)]
    refine (intervalIntegral.integral_mono_on (g := fun _ => R*(16*x)) hlr
      ((continuous_finsetSum _ fun n _ => dc n).intervalIntegrable l r)
      (continuous_const.intervalIntegrable l r)
      (fun t _ => est (dp t) _ (by positivity) (dpN x t))).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    unfold r l
    apply le_of_eq
    field_simp
    ring
  have start := est (pr l) 1 zero_le_one (fun k _ => (prN l k).le)
  rw [mul_one] at start
  have ht : (∑ n ∈ s, ‖corr (2*x) f (pr (a n)) n‖) ≤ 33*R := by
    refine le_trans (b := ∑ n ∈ s, (‖corr (2*x) f (pr l) n‖ + ∫ t in l..r, D n t)) ?_ ?_
    · apply sum_le_sum
      intro n hn
      have h := abs_le.mp ((le_div_iff₀ xp).mpr (ha n hn))
      exact changeBound _ _ (waveChange (2*x) n f).1 (waveChange (2*x) n f).2
        (show l ≤ a n by unfold l; linarith) (show a n ≤ r by unfold r; linarith)
    · rw [sum_add_distrib]
      linarith
  refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
  rw [mul_pow, rs]
  nlinarith [show 0 ≤ (s.card:ℝ)*B^2*(primes x).card by positivity]

end PhaseWin
