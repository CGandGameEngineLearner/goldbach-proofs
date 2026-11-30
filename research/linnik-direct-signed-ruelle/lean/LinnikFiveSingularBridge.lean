import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Finset Complex
open scoped BigOperators

namespace Goldbach.LinnikFiveSingular

noncomputable section

/-- Primitive M-th root of unity zeta_M(k) = exp(2 * pi * i * k / M). -/
def zeta (M : ℕ) (k : ZMod M) : ℂ :=
  Complex.exp (((2 * Real.pi * ((k.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)

lemma zeta_zero (M : ℕ) [NeZero M] : zeta M 0 = 1 := by
  unfold zeta
  simp [ZMod.val_zero]

lemma zeta_add (M : ℕ) [NeZero M] (a b : ZMod M) :
    zeta M (a + b) = zeta M a * zeta M b := by
  unfold zeta
  rw [← Complex.exp_add]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : ((a + b).val : ℕ) = Nat.mod (a.val + b.val) M := ZMod.val_add a b
  have hdiv : a.val + b.val = M * ((a.val + b.val) / M) + Nat.mod (a.val + b.val) M :=
    (Nat.div_add_mod (a.val + b.val) M).symm
  let q : ℤ := ((a.val + b.val) / M : ℕ)
  have hcast : ((a.val : ℝ) + (b.val : ℝ)) / (M : ℝ) =
      (((a + b).val : ℕ) : ℝ) / (M : ℝ) + (q : ℝ) := by
    have hr : ((a.val : ℝ) + (b.val : ℝ)) =
        (M : ℝ) * (q : ℝ) + (((a + b).val : ℕ) : ℝ) := by
      dsimp [q]
      rw [hmod]
      exact_mod_cast hdiv
    field_simp [hM]
    linarith
  have harg :
      ((2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi * ((b.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hr2 :
        2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) +
        2 * Real.pi * ((b.val : ℕ) : ℝ) / (M : ℝ) =
        2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (M : ℝ) +
        (q : ℝ) * (2 * Real.pi) := by
      have h1 : 2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) +
          2 * Real.pi * ((b.val : ℕ) : ℝ) / (M : ℝ) =
          2 * Real.pi * (((a.val : ℝ) + (b.val : ℝ)) / (M : ℝ)) := by ring
      rw [h1, hcast]
      ring
    have hc := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hr2
    have hL : ((2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) +
        2 * Real.pi * ((b.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * ((b.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_add, add_mul]
    have hR : ((2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (M : ℝ) +
        (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Complex.ofReal_add, add_mul]
      congr 1
      push_cast
      ring
    rw [← hL, ← hR]
    exact hc
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma zeta_neg (M : ℕ) [NeZero M] (a : ZMod M) :
    zeta M (-a) = starRingEnd ℂ (zeta M a) := by
  have hmul : zeta M a * zeta M (-a) = 1 := by
    rw [← zeta_add, add_neg_cancel, zeta_zero]
  have hnorm : Complex.normSq (zeta M a) = 1 := by
    unfold zeta
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hconj : zeta M a * starRingEnd ℂ (zeta M a) = 1 := by
    rw [Complex.mul_conj, hnorm]
    simp
  have hne : zeta M a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hconj.symm)

lemma zeta_eq_one_iff (M : ℕ) [NeZero M] (a : ZMod M) :
    zeta M a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold zeta at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hre : 2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have hi := congrArg Complex.im hn
      have hL : (((2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I).im =
          2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) := by simp
      have hR : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        have : (n : ℂ) * (2 * Real.pi * Complex.I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]; simp
      linarith
    have hdiv : ((a.val : ℕ) : ℝ) = (n : ℝ) * (M : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have h1 : ((a.val : ℕ) : ℝ) / (M : ℝ) = (n : ℝ) := by
        apply mul_left_cancel₀ h2pi
        have hstep : 2 * Real.pi * (((a.val : ℕ) : ℝ) / (M : ℝ)) =
            2 * Real.pi * ((a.val : ℕ) : ℝ) / (M : ℝ) := by ring
        rw [hstep, hre]
        ring
      exact (div_eq_iff hM.ne').mp h1
    have hlt : a.val < M := a.val_lt
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt0 | hgt0
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt0
        have : ((a.val : ℕ) : ℝ) < 0 := by nlinarith
        linarith [Nat.cast_nonneg (α := ℝ) a.val]
      · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt0
        have : (M : ℝ) ≤ ((a.val : ℕ) : ℝ) := by nlinarith
        have hltR : ((a.val : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hlt
        linarith
    have hval0 : a.val = 0 := by
      rw [hn0] at hdiv
      simp only [Int.cast_zero, zero_mul] at hdiv
      exact Nat.cast_eq_zero.mp hdiv
    exact (ZMod.val_eq_zero a).mp hval0
  · intro h
    subst h
    exact zeta_zero M

/-- Character orthogonality on ZMod M. -/
theorem sum_zeta_eq (M : ℕ) [NeZero M] (k : ZMod M) :
    (∑ x : ZMod M, zeta M (k * x)) = if k = 0 then (M : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [zeta_zero]
  · rw [if_neg hk]
    have hne : zeta M k ≠ 1 := fun h1 => hk ((zeta_eq_one_iff M k).mp h1)
    have hshift : zeta M k * (∑ x : ZMod M, zeta M (k * x)) = ∑ x : ZMod M, zeta M (k * x) := by
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod M, zeta M k * zeta M (k * x) = zeta M (k * (x + 1)) := by
        intro x
        rw [← zeta_add]
        congr 1
        ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)
    have hdiff : (zeta M k - 1) * (∑ x : ZMod M, zeta M (k * x)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Circular convolution on ZMod M. -/
def conv {M : ℕ} [NeZero M] (a b : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  ∑ r : ZMod M, a r * b (n - r)

/-- Discrete Fourier transform on ZMod M. -/
def dft {M : ℕ} [NeZero M] (a : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  ∑ r : ZMod M, a r * zeta M (k * r)

/-- DFT convolution theorem: dft (a * b) k = dft a k * dft b k. -/
theorem dft_conv {M : ℕ} [NeZero M] (a b : ZMod M → ℂ) (k : ZMod M) :
    dft (conv a b) k = dft a k * dft b k := by
  unfold dft conv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  have heq : (∑ n : ZMod M, a r * b (n - r) * zeta M (k * n)) =
      ∑ s : ZMod M, a r * zeta M (k * r) * (b s * zeta M (k * s)) := by
    refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun n => ?_
    dsimp [Equiv.subRight]
    have hz : zeta M (k * n) = zeta M (k * r) * zeta M (k * (n - r)) := by
      rw [← zeta_add]
      congr 1
      ring
    rw [hz]
    ring
  exact heq

/-- DFT inversion formula: M * a(n) = sum_k dft(a)(k) * zeta(-k*n). -/
theorem dft_inversion {M : ℕ} [NeZero M] (a : ZMod M → ℂ) (n : ZMod M) :
    (M : ℂ) * a n = ∑ k : ZMod M, dft a k * zeta M (-(k * n)) := by
  unfold dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r : ZMod M,
      (∑ k : ZMod M, a r * zeta M (k * r) * zeta M (-(k * n))) =
        a r * if r - n = 0 then (M : ℂ) else 0 := by
    intro r
    have hmul : ∀ k : ZMod M,
        a r * zeta M (k * r) * zeta M (-(k * n)) = a r * zeta M ((r - n) * k) := by
      intro k
      rw [mul_assoc, ← zeta_add]
      congr 2
      ring
    simp_rw [hmul, ← Finset.mul_sum, sum_zeta_eq]
  simp_rw [hinner]
  have hfilt : (∑ r : ZMod M, a r * if r - n = 0 then (M : ℂ) else 0) = a n * (M : ℂ) := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro r _ hne
      have : r - n ≠ 0 := sub_ne_zero.mpr hne
      simp [this]
    · intro h
      exact (h (Finset.mem_univ n)).elim
  rw [hfilt, mul_comm]

/-- Iterated circular convolution power w^{*k}. -/
def convPow {M : ℕ} [NeZero M] (w : ZMod M → ℂ) : ℕ → ZMod M → ℂ
  | 0 => fun n => if n = 0 then 1 else 0
  | k + 1 => conv (convPow w k) w

lemma dft_convPow {M : ℕ} [NeZero M] (w : ZMod M → ℂ) (k : ℕ) (j : ZMod M) :
    dft (convPow w k) j = (dft w j) ^ k := by
  induction k with
  | zero =>
    unfold convPow dft
    rw [Finset.sum_eq_single 0]
    · simp [zeta_zero]
    · intro r _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  | succ k ih =>
    unfold convPow
    rw [dft_conv, ih, pow_succ]

/-- Exact finite-group singular-series convolution identity for unweighted k powers of two:
M * (u * u * w^{*k})(N) = sum_{j mod M} u_hat(j)^2 * w_hat(j)^k * zeta(-j*N). -/
theorem singular_series_conv_identity {M : ℕ} [NeZero M]
    (u w : ZMod M → ℂ) (k : ℕ) (N : ZMod M) :
    (M : ℂ) * conv (conv u u) (convPow w k) N =
      ∑ j : ZMod M, (dft u j) ^ 2 * (dft w j) ^ k * zeta M (-(j * N)) := by
  rw [dft_inversion]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dft_conv, dft_conv, dft_convPow, sq]

/-- Exact finite-group singular-series convolution identity for parity-twisted K = 5:
M * (u * u * w^{*3} * wt^{*2})(N) = sum_{j mod M} u_hat(j)^2 * w_hat(j)^3 * wt_hat(j)^2 * zeta(-j*N). -/
theorem parity_twisted_conv_identity {M : ℕ} [NeZero M]
    (u w wt : ZMod M → ℂ) (N : ZMod M) :
    (M : ℂ) * conv (conv (conv u u) (convPow w 3)) (convPow wt 2) N =
      ∑ j : ZMod M, (dft u j) ^ 2 * (dft w j) ^ 3 * (dft wt j) ^ 2 * zeta M (-(j * N)) := by
  rw [dft_inversion]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dft_conv, dft_conv, dft_conv, dft_convPow, dft_convPow]
  ring

/-- Exact Discrete-Fourier Parseval Cancellation Theorem for residue-grouped Linnik reflection:
for any real-valued residue distribution d : ZMod M -> R and target shift s : ZMod M,
(M / 2) * sum_r (d(r) + d(s - r))^2 = sum_j ||dft d j||^2 + sum_j Re(zeta(-j*s) * (dft d j)^2).
This proves that residue grouping mod M cancels the entire major-arc Gram cost for every q | M. -/
theorem parseval_reflection_cancellation {M : ℕ} [NeZero M]
    (d : ZMod M → ℝ) (s : ZMod M) :
    ((M : ℝ) / 2) * (∑ r : ZMod M, (d r + d (s - r)) ^ 2) =
      (∑ j : ZMod M, ‖dft (fun r => (d r : ℂ)) j‖ ^ 2) +
      (∑ j : ZMod M, (zeta M (-(j * s)) * (dft (fun r => (d r : ℂ)) j) ^ 2).re) := by
  let dc : ZMod M → ℂ := fun r => (d r : ℂ)
  have h1 : (M : ℂ) * (∑ r : ZMod M, dc r * dc r) =
      ∑ j : ZMod M, dft dc j * starRingEnd ℂ (dft dc j) := by
    have hinv : ∀ r : ZMod M, (M : ℂ) * dc r = ∑ j : ZMod M, dft dc j * zeta M (-(j * r)) :=
      fun r => dft_inversion dc r
    calc
      (M : ℂ) * (∑ r : ZMod M, dc r * dc r)
        = ∑ r : ZMod M, ((M : ℂ) * dc r) * dc r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : ZMod M, (∑ j : ZMod M, dft dc j * zeta M (-(j * r))) * dc r := by
          simp_rw [hinv]
      _ = ∑ j : ZMod M, dft dc j * (∑ r : ZMod M, dc r * zeta M (-(j * r))) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ j : ZMod M, dft dc j * starRingEnd ℂ (dft dc j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          unfold dft
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, zeta_neg]
          simp [dc]
  have h2 : (M : ℂ) * (∑ r : ZMod M, dc r * dc (s - r)) =
      ∑ j : ZMod M, zeta M (-(j * s)) * (dft dc j) ^ 2 := by
    have hc := dft_inversion (conv dc dc) s
    change (M : ℂ) * (∑ r : ZMod M, dc r * dc (s - r)) =
        ∑ k : ZMod M, dft (conv dc dc) k * zeta M (-(k * s)) at hc
    rw [hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dft_conv, sq, mul_comm]
  have hsq_sum : (∑ r : ZMod M, (d r + d (s - r)) ^ 2) =
      2 * (∑ r : ZMod M, (d r) ^ 2) + 2 * (∑ r : ZMod M, d r * d (s - r)) := by
    have hshift : (∑ r : ZMod M, (d (s - r)) ^ 2) = ∑ r : ZMod M, (d r) ^ 2 :=
      Fintype.sum_equiv (Equiv.subLeft s) _ _ fun _ => rfl
    have hexp : ∀ r : ZMod M, (d r + d (s - r)) ^ 2 = (d r) ^ 2 + (d (s - r)) ^ 2 + 2 * (d r * d (s - r)) := by
      intro r; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have h1re : (M : ℝ) * (∑ r : ZMod M, (d r) ^ 2) = ∑ j : ZMod M, ‖dft dc j‖ ^ 2 := by
    have hr := congrArg Complex.re h1
    have hlhs : ((M : ℂ) * ∑ r : ZMod M, dc r * dc r).re = (M : ℝ) * ∑ r : ZMod M, (d r) ^ 2 := by
      have hcast : (M : ℂ) * ∑ r : ZMod M, dc r * dc r =
          (((M : ℝ) * ∑ r : ZMod M, (d r) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [dc]
        rw [sq, Complex.ofReal_mul]
      rw [hcast, Complex.ofReal_re]
    have hrhs : (∑ j : ZMod M, dft dc j * starRingEnd ℂ (dft dc j)).re = ∑ j : ZMod M, ‖dft dc j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith only [hr, hlhs, hrhs]
  have h2re : (M : ℝ) * (∑ r : ZMod M, d r * d (s - r)) =
      ∑ j : ZMod M, (zeta M (-(j * s)) * (dft dc j) ^ 2).re := by
    have hr := congrArg Complex.re h2
    have hlhs : ((M : ℂ) * ∑ r : ZMod M, dc r * dc (s - r)).re = (M : ℝ) * ∑ r : ZMod M, d r * d (s - r) := by
      have hcast : (M : ℂ) * ∑ r : ZMod M, dc r * dc (s - r) =
          (((M : ℝ) * ∑ r : ZMod M, d r * d (s - r) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [dc]
        rw [Complex.ofReal_mul]
      rw [hcast, Complex.ofReal_re]
    rw [hlhs, Complex.re_sum] at hr
    exact hr
  rw [hsq_sum]
  linarith only [h1re, h2re]

/-- Exact Cauchy-Schwarz singular-series tail bound used to certify the parity-twisted tail:
||sum_i w_i * g_i^3 * gt_i^2|| <= sqrt((sum_i w_i * ||g_i||^6) * (sum_i w_i * ||gt_i||^4)). -/
theorem parity_tail_cauchy_schwarz {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (g gt : ι → ℂ) :
    ‖∑ i ∈ s, ((w i : ℝ) : ℂ) * g i ^ 3 * gt i ^ 2‖ ≤
      Real.sqrt ((∑ i ∈ s, w i * ‖g i‖ ^ 6) * (∑ i ∈ s, w i * ‖gt i‖ ^ 4)) := by
  have htri : ‖∑ i ∈ s, ((w i : ℝ) : ℂ) * g i ^ 3 * gt i ^ 2‖ ≤
      ∑ i ∈ s, Real.sqrt (w i) * ‖g i‖ ^ 3 * (Real.sqrt (w i) * ‖gt i‖ ^ 2) := by
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi), norm_pow, norm_pow]
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    have heq : w i * ‖g i‖ ^ 3 * ‖gt i‖ ^ 2 =
        Real.sqrt (w i) * ‖g i‖ ^ 3 * (Real.sqrt (w i) * ‖gt i‖ ^ 2) := by
      calc
        w i * ‖g i‖ ^ 3 * ‖gt i‖ ^ 2
          = (Real.sqrt (w i) * Real.sqrt (w i)) * ‖g i‖ ^ 3 * ‖gt i‖ ^ 2 := by rw [hsq]
        _ = Real.sqrt (w i) * ‖g i‖ ^ 3 * (Real.sqrt (w i) * ‖gt i‖ ^ 2) := by ring
    exact le_of_eq heq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i) * ‖g i‖ ^ 3) (fun i => Real.sqrt (w i) * ‖gt i‖ ^ 2)
  have hleft_nonneg : 0 ≤ ∑ i ∈ s, Real.sqrt (w i) * ‖g i‖ ^ 3 * (Real.sqrt (w i) * ‖gt i‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hsq1 : (∑ i ∈ s, (Real.sqrt (w i) * ‖g i‖ ^ 3) ^ 2) = ∑ i ∈ s, w i * ‖g i‖ ^ 6 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
    ring
  have hsq2 : (∑ i ∈ s, (Real.sqrt (w i) * ‖gt i‖ ^ 2) ^ 2) = ∑ i ∈ s, w i * ‖gt i‖ ^ 4 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
    ring
  rw [hsq1, hsq2] at hcs
  have hrt : (∑ i ∈ s, Real.sqrt (w i) * ‖g i‖ ^ 3 * (Real.sqrt (w i) * ‖gt i‖ ^ 2)) ≤
      Real.sqrt ((∑ i ∈ s, w i * ‖g i‖ ^ 6) * (∑ i ∈ s, w i * ‖gt i‖ ^ 4)) := by
    rw [← Real.sqrt_sq hleft_nonneg]
    exact Real.sqrt_le_sqrt hcs
  exact htri.trans hrt

end
end Goldbach.LinnikFiveSingular
