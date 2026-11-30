import Mathlib.Analysis.Complex.LocallyUniformLimit
import New.Congruences.FirstOrder.CassouNoguesEngine

/-!
# Euler's transformation: the analytic continuation of twisted sums by summation by parts

Second prerequisite (DR-2, one variable, abstract part) of the Shintani–Cassou-Noguès route to
`ERH.DeligneRibetInput`. For a sequence `a : ℕ → ℂ` and `k : ℕ`, `eulerSeq a k` is the sequence of
coefficients of `(∑ aₘ Xᵐ) · (1 - X) ^ k`: the `k`-fold backward differences of `a`, with `a`
extended by zero to negative indices.

* `New.OddPart.CassouNogues.tsum_eulerSeq_succ`: summation by parts. If `∑ ‖eulerSeq a k m‖`
  converges and `‖ξ‖ ≤ 1`, then `∑ₘ eulerSeq a (k + 1) m · ξᵐ = (1 - ξ) · ∑ₘ eulerSeq a k m · ξᵐ`.
* `New.OddPart.CassouNogues.tsum_eulerSeq_eq_pow_mul`: hence, if `∑ ‖aₘ‖` converges,
  `∑ₘ eulerSeq a k m · ξᵐ = (1 - ξ) ^ k · ∑ₘ aₘ ξᵐ`: where the twisted sum converges absolutely,
  the transformed sum computes it.
* `New.OddPart.CassouNogues.differentiableOn_tsum_eulerSeq`: if the terms `fₘ` are holomorphic on
  an open set `U` and the `k`-th transformed sequence is dominated on `U` by a summable sequence,
  then `s ↦ ∑ₘ eulerSeq (f · s) k m · ξᵐ` is holomorphic on `U`. So `(1 - ξ)⁻ᵏ` times it continues
  `s ↦ ∑ₘ ξᵐ fₘ(s)` analytically to `U`.
* `New.OddPart.CassouNogues.tsum_eulerSeq_eval`: at a point where the terms are the values of an
  integer polynomial `P` of degree `< k`, the transformed sum is the *finite* sum `F(ξ)`, `F` the
  numerator of `CassouNoguesEngine` (`genSeries P * (1 - X) ^ k = F`).

Together: the value at such a point of the analytic continuation of `∑ₘ ξᵐ fₘ(s)` is
`F(ξ) / (1 - ξ) ^ k`, the regularised sum to which the congruence engine applies. What is not here:
the bound on the iterated differences of `m ↦ ∏_τ L_τ(x + m) ^ (-s)` that makes the hypothesis of
`differentiableOn_tsum_eulerSeq` true for the cone sums (DR-2 (b)), and the several-variable form.
-/

open Polynomial

namespace New.OddPart.CassouNogues

/-- The coefficients of `(∑ₘ aₘ Xᵐ) · (1 - X) ^ k`: the `k`-fold backward differences of `a`
(extended by zero to negative indices). -/
noncomputable def eulerSeq (a : ℕ → ℂ) (k : ℕ) : ℕ → ℂ :=
  fun m ↦ PowerSeries.coeff m (PowerSeries.mk a * (1 - PowerSeries.X) ^ k)

lemma eulerSeq_zero (a : ℕ → ℂ) : eulerSeq a 0 = a := by
  funext m
  simp [eulerSeq]

lemma eulerSeq_succ_zero (a : ℕ → ℂ) (k : ℕ) : eulerSeq a (k + 1) 0 = eulerSeq a k 0 := by
  simp only [eulerSeq]
  rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, PowerSeries.coeff_zero_mul_X, sub_zero]

lemma eulerSeq_succ_succ (a : ℕ → ℂ) (k m : ℕ) :
    eulerSeq a (k + 1) (m + 1) = eulerSeq a k (m + 1) - eulerSeq a k m := by
  simp only [eulerSeq]
  rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X]

lemma summable_norm_eulerSeq_succ {a : ℕ → ℂ} {k : ℕ}
    (h : Summable fun m ↦ ‖eulerSeq a k m‖) : Summable fun m ↦ ‖eulerSeq a (k + 1) m‖ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
    (((summable_nat_add_iff 1).2 h).add h)
  rw [eulerSeq_succ_succ]
  exact norm_sub_le _ _

lemma summable_norm_eulerSeq {a : ℕ → ℂ} (h : Summable fun m ↦ ‖a m‖) (k : ℕ) :
    Summable fun m ↦ ‖eulerSeq a k m‖ := by
  induction k with
  | zero => simpa [eulerSeq_zero] using h
  | succ k ih => exact summable_norm_eulerSeq_succ ih

lemma summable_mul_pow {b : ℕ → ℂ} {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) (h : Summable fun m ↦ ‖b m‖) :
    Summable fun m ↦ b m * ξ ^ m :=
  Summable.of_norm_bounded h fun m ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)

/-- **Summation by parts.** -/
theorem tsum_eulerSeq_succ {a : ℕ → ℂ} {k : ℕ} {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1)
    (h : Summable fun m ↦ ‖eulerSeq a k m‖) :
    ∑' m, eulerSeq a (k + 1) m * ξ ^ m = (1 - ξ) * ∑' m, eulerSeq a k m * ξ ^ m := by
  have hb : Summable fun m ↦ eulerSeq a k m * ξ ^ m := summable_mul_pow hξ h
  have hc : Summable fun m ↦ eulerSeq a (k + 1) m * ξ ^ m :=
    summable_mul_pow hξ (summable_norm_eulerSeq_succ h)
  have hb1 : Summable fun m ↦ eulerSeq a k (m + 1) * ξ ^ (m + 1) := (summable_nat_add_iff 1).2 hb
  have hb2 : Summable fun m ↦ eulerSeq a k m * ξ ^ (m + 1) := by
    have h2 := hb.mul_right ξ
    refine h2.congr fun m ↦ ?_
    rw [pow_succ, mul_assoc]
  have e1 : ∑' m, eulerSeq a k m * ξ ^ m =
      eulerSeq a k 0 + ∑' m, eulerSeq a k (m + 1) * ξ ^ (m + 1) := by
    rw [hb.tsum_eq_zero_add, pow_zero, mul_one]
  have e2 : ∑' m, eulerSeq a k m * ξ ^ (m + 1) = ξ * ∑' m, eulerSeq a k m * ξ ^ m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [pow_succ]
    ring
  have e3 : ∑' m, eulerSeq a (k + 1) m * ξ ^ m =
      eulerSeq a k 0 + ∑' m, (eulerSeq a k (m + 1) * ξ ^ (m + 1) - eulerSeq a k m * ξ ^ (m + 1)) := by
    rw [hc.tsum_eq_zero_add, pow_zero, mul_one, eulerSeq_succ_zero]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [eulerSeq_succ_succ, sub_mul]
  rw [e3, hb1.tsum_sub hb2, e2]
  rw [e1]
  ring

/-- Where the twisted sum converges absolutely, the `k`-th transformed sum is `(1 - ξ) ^ k` times
it. -/
theorem tsum_eulerSeq_eq_pow_mul {a : ℕ → ℂ} {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1)
    (h : Summable fun m ↦ ‖a m‖) (k : ℕ) :
    ∑' m, eulerSeq a k m * ξ ^ m = (1 - ξ) ^ k * ∑' m, a m * ξ ^ m := by
  induction k with
  | zero => simp [eulerSeq_zero]
  | succ k ih => rw [tsum_eulerSeq_succ hξ (summable_norm_eulerSeq h k), ih, pow_succ]; ring

lemma differentiableOn_eulerSeq {U : Set ℂ} {f : ℕ → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) U) (k m : ℕ) :
    DifferentiableOn ℂ (fun s ↦ eulerSeq (fun j ↦ f j s) k m) U := by
  induction k generalizing m with
  | zero => simpa [eulerSeq_zero] using hf m
  | succ k ih =>
    cases m with
    | zero =>
      refine (ih 0).congr fun s _ ↦ ?_
      simp only [eulerSeq_succ_zero]
    | succ m =>
      refine ((ih (m + 1)).sub (ih m)).congr fun s _ ↦ ?_
      simp only [eulerSeq_succ_succ, Pi.sub_apply]

/-- **Holomorphy of the transformed sum.** -/
theorem differentiableOn_tsum_eulerSeq {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hf : ∀ m, DifferentiableOn ℂ (f m) U) (k : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) {u : ℕ → ℝ}
    (hu : Summable u) (hle : ∀ m s, s ∈ U → ‖eulerSeq (fun j ↦ f j s) k m‖ ≤ u m) :
    DifferentiableOn ℂ (fun s ↦ ∑' m, eulerSeq (fun j ↦ f j s) k m * ξ ^ m) U := by
  refine Complex.differentiableOn_tsum_of_summable_norm hu
    (fun m ↦ (differentiableOn_eulerSeq hf k m).mul_const _) hU fun m s hs ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)).trans
    (hle m s hs)

lemma eulerSeq_intCast (b : ℕ → ℤ) (k m : ℕ) :
    eulerSeq (fun j ↦ (b j : ℂ)) k m =
      ((PowerSeries.coeff m (PowerSeries.mk b * (1 - PowerSeries.X) ^ k) : ℤ) : ℂ) := by
  induction k generalizing m with
  | zero => simp [eulerSeq_zero]
  | succ k ih =>
    cases m with
    | zero =>
      rw [eulerSeq_succ_zero, ih, pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub,
        PowerSeries.coeff_zero_mul_X, sub_zero]
    | succ m =>
      rw [eulerSeq_succ_succ, ih, ih, pow_succ, ← mul_assoc, coeff_succ_mul_one_sub_X,
        Int.cast_sub]

/-- **The value at a polynomial point.** If the terms are the values on `ℕ` of an integer
polynomial `P` and `F` is a numerator of its generating series for the exponent `k`, the `k`-th
transformed sum is the finite sum `F(ξ)`. -/
theorem tsum_eulerSeq_eval (P F : ℤ[X]) (k : ℕ)
    (hF : genSeries P * (1 - PowerSeries.X) ^ k = (F : PowerSeries ℤ)) (ξ : ℂ) :
    ∑' m, eulerSeq (fun j : ℕ ↦ ((P.eval (j : ℤ) : ℤ) : ℂ)) k m * ξ ^ m =
      Polynomial.aeval ξ F := by
  have hcoeff : ∀ m, eulerSeq (fun j : ℕ ↦ ((P.eval (j : ℤ) : ℤ) : ℂ)) k m =
      ((F.coeff m : ℤ) : ℂ) := fun m ↦ by
    rw [eulerSeq_intCast, ← Polynomial.coeff_coe, ← hF]
    rfl
  rw [tsum_eq_sum (s := Finset.range (F.natDegree + 1)) fun m hm ↦ by
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hm), Int.cast_zero,
      zero_mul]]
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hcoeff, zsmul_eq_mul]

end New.OddPart.CassouNogues
