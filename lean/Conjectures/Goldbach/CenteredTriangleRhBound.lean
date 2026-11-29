import Mathlib
import Conjectures.Goldbach.CenteredTriangleReduction
import Conjectures.Goldbach.RhSchoenfeldPsi

/-!
# Effective RH bound for the centered triangle sum

Combining `Conjectures.Goldbach.CenteredTriangleReduction` with the verified
pointwise explicit estimate `Conjectures.Goldbach.RhSchoenfeldPsi`, this module
certifies, assuming the Riemann hypothesis, the fully explicit bound

  |S(N)| <= (psi(N) + N) * (sqrt(N) (log N)^2 / (8 pi) + 500)

for the centered triangle sum `S(N)` of `(Lambda - 1) * (Lambda - 1)` over
positive `a + b <= N`. The auxiliary namespace exposes the reusable bridge
from the Riemann hypothesis to the half-plane nonvanishing premise, the
pointwise bound `Lambda n <= log n`, and a uniform small-range bound
`|psi(x) - x| <= 500` for `0 <= x < 73.2`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace CenteredTriangleRhBound_aux

lemma rh_halfplane (h : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hzero
  have hn : ¬ ∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, hn⟩
    have h1 := congrArg Complex.re hn
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp at h1
    linarith
  have hre := h s hzero hn hs1
  linarith

lemma Lam_le_log (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  rw [ArithmeticFunction.vonMangoldt_apply]
  split
  · rename_i hprime
    refine Real.log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos n)) ?_
    exact_mod_cast Nat.minFac_le (Nat.pos_of_ne_zero hn0)
  · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)

lemma psi_small {m : ℝ} (hm0 : 0 ≤ m) (hm : m < (73.2 : ℝ)) :
    |Chebyshev.psi m - m| ≤ (500 : ℝ) := by
  have hψ : 0 ≤ Chebyshev.psi m := Chebyshev.psi_nonneg m
  have hfc : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le hm0
  have h73 : ⌊m⌋₊ < 74 := by
    have h74 : (⌊m⌋₊ : ℝ) < 74 := by linarith
    exact_mod_cast h74
  have hpsi_le : Chebyshev.psi m ≤ 74 * Real.log 74 := by
    calc Chebyshev.psi m = ∑ n ∈ Finset.Icc 0 ⌊m⌋₊, ArithmeticFunction.vonMangoldt n :=
        Chebyshev.psi_eq_sum_Icc m
      _ ≤ ∑ n ∈ Finset.Icc 0 ⌊m⌋₊, Real.log (n : ℝ) :=
          Finset.sum_le_sum fun n hn => Lam_le_log n
      _ ≤ ∑ n ∈ Finset.Icc 0 ⌊m⌋₊, Real.log 74 := by
          refine Finset.sum_le_sum fun n hn => ?_
          rcases eq_or_ne n 0 with rfl | hn0
          · simp only [Nat.cast_zero, Real.log_zero]
            exact Real.log_nonneg (by norm_num)
          · refine Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) ?_
            have hn2 : (n : ℕ) ≤ ⌊m⌋₊ := (Finset.mem_Icc.mp hn).2
            have hc : (n : ℝ) ≤ (⌊m⌋₊ : ℝ) := Nat.cast_le.mpr hn2
            linarith
      _ = ((⌊m⌋₊ : ℝ) + 1) * Real.log 74 := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          push_cast
          ring
      _ ≤ (74 : ℝ) * Real.log 74 := by
          gcongr
          exact_mod_cast (by omega : ⌊m⌋₊ + 1 ≤ 74)
  have hexp : (74 : ℝ) < Real.exp (5 : ℝ) := by
    have e1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have p5 : (74 : ℝ) < (2.7182818283 : ℝ) ^ (5 : ℕ) := by norm_num
    calc (74 : ℝ) < _ ^ 5 := p5
      _ ≤ (Real.exp 1) ^ 5 := by gcongr
      _ = Real.exp (5 : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog5 : Real.log 74 < 5 := by
    refine (Real.log_lt_log (by norm_num) hexp).trans_eq ?_
    exact Real.log_exp 5
  refine abs_le.mpr ⟨by linarith, by linarith⟩

lemma error_bound (hRH : RiemannHypothesis) {N m : ℝ} (hN : 2 ≤ N) (hm1 : 0 ≤ m)
    (hNm : m ≤ N) :
    |Chebyshev.psi m - m| ≤ Real.sqrt N * (Real.log N) ^ 2 / ((8 : ℝ) * Real.pi) + 500 := by
  rcases lt_or_ge m (73.2 : ℝ) with hm | hm
  · have hnonneg : (0 : ℝ) ≤ Real.sqrt N * (Real.log N) ^ 2 / ((8 : ℝ) * Real.pi) := by
      positivity
    exact (psi_small hm1 hm).trans (le_add_of_nonneg_left hnonneg)
  · have rng : Finset.Ioc 0 ⌊m⌋₊ = Finset.Icc 1 ⌊m⌋₊ := by
      ext n
      simp [Nat.succ_le_iff]
    have hpsi_eq : Chebyshev.psi m =
        ∑ n ∈ Finset.Icc 1 ⌊m⌋₊, ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.psi, rng]
    have h := Conjectures.Goldbach.RhSchoenfeldPsi (rh_halfplane hRH) m hm
    rw [← hpsi_eq] at h
    have hs : Real.sqrt m ≤ Real.sqrt N := Real.sqrt_le_sqrt (by linarith)
    have hlog : Real.log m ≤ Real.log N := Real.log_le_log (by linarith) hNm
    have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    have hsq : (Real.log m) ^ 2 ≤ (Real.log N) ^ 2 := by nlinarith
    have hmul : Real.sqrt m * (Real.log m) ^ 2 ≤ Real.sqrt N * (Real.log N) ^ 2 :=
      mul_le_mul hs hsq (by positivity) (by positivity)
    have key : Real.sqrt m * (Real.log m) ^ 2 / ((8 : ℝ) * Real.pi) ≤
        Real.sqrt N * (Real.log N) ^ 2 / ((8 : ℝ) * Real.pi) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    rw [abs_le] at h ⊢
    refine ⟨by linarith, by linarith⟩

end CenteredTriangleRhBound_aux

end Conjectures.Goldbach

/-- Under the Riemann hypothesis, the centered triangle sum of `(Lambda - 1) * (Lambda - 1)`
over positive `a + b <= N` is at most `(psi(N) + N) * (sqrt(N) (log N)^2 / (8 pi) + 500)`. -/
theorem Conjectures.Goldbach.CenteredTriangleRhBound (hRH : RiemannHypothesis)
    (N : ℕ) (hN : 2 ≤ N) :
    |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
        (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
          (ArithmeticFunction.vonMangoldt b - (1 : ℝ))| ≤
      (Chebyshev.psi (N : ℝ) + (N : ℝ)) *
        (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / ((8 : ℝ) * Real.pi) + (500 : ℝ)) := by
  have hG : (0 : ℝ) ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / ((8 : ℝ) * Real.pi) + 500 :=
    by positivity
  refine Conjectures.Goldbach.CenteredTriangleReduction_aux.triangle_bound hG fun a ha => ?_
  have hle : ((N - a : ℕ) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le N a)
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hb := Conjectures.Goldbach.CenteredTriangleRhBound_aux.error_bound hRH hN'
    (by positivity) hle
  have hsub : (N : ℝ) - (a : ℝ) = ((N - a : ℕ) : ℝ) :=
    (Nat.cast_sub (Finset.mem_Icc.mp ha).2).symm
  rw [hsub]
  exact hb
