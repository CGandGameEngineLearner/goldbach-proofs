import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwTaxlogTruncation
import Conjectures.Bsd.ClosureHwTruncatedRewardAssembly

/- Balanced truncation point.  With
`A = 2 logp (cost / N)`, `K = log 20 + log (N / eta)` and
`B` the `b m` sum over slots with `ell < 1 / 10`, there is
a truncation point `delta` in `(0, 1 / 10]` at which
`A / delta + delta K B^2 <= 20 A + 2 B sqrt (A K) + B^2 / 10`:
the interior balance point, the cap `delta = 1 / 10`, and
the degenerate cases `A = 0` and `B = 0` are all covered.
The truncation factor at that point is at most
`delta K + 1 / 10`, since `delta log (1 / (10 delta))`
is at most `1 / 10`, and the small-slot sum there is at
most `B`.  Hence the diag square sum, and under
KernelFacts the reward, are bounded with `delta`
eliminated in favour of `20 A + 2 B sqrt (A K) + B^2 / 5`.
The price `B` and the square root of `p` in the reward
coefficient remain; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDeltaBalanceRewardAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

lemma exists_delta {A K B : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧
      A / δ + δ * K * B ^ 2 ≤
        20 * A + 2 * B * Real.sqrt (A * K) + B ^ 2 / 10 := by
  by_cases hB0 : B = 0
  · refine ⟨1 / 10, by norm_num, le_refl _, ?_⟩
    rw [hB0]
    simp
    linarith only [hA]
  by_cases hA0 : A = 0
  · refine ⟨min (1 / 10) (1 / (10 * K)), ?_, min_le_left _ _, ?_⟩
    · exact lt_min (by norm_num)
        (by positivity)
    · have hδK : min (1 / 10) (1 / (10 * K)) * K ≤ 1 / 10 := by
        have h := min_le_right (1 / 10 : ℝ) (1 / (10 * K))
        have hmul := mul_le_mul_of_nonneg_right h hK.le
        have heq : 1 / (10 * K) * K = 1 / 10 := by
          field_simp [hK.ne']
        linarith only [hmul, heq]
      rw [hA0]
      have hsqrt : Real.sqrt (0 * K) = 0 := by simp
      rw [hsqrt]
      simp only [zero_div, zero_mul, mul_zero, add_zero, zero_add]
      have hmul := mul_le_mul_of_nonneg_right hδK (sq_nonneg B)
      have heq : min (1 / 10) (1 / (10 * K)) * K * B ^ 2 =
          (min (1 / 10) (1 / (10 * K)) * K) * B ^ 2 := by ring
      linarith only [hmul, heq]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  set s : ℝ := Real.sqrt (A / (K * B ^ 2)) with hsdef
  have hspos : 0 < s := by
    rw [hsdef]
    exact Real.sqrt_pos.mpr (div_pos hApos
      (mul_pos hK (pow_pos hBpos 2)))
  have hssq : s ^ 2 = A / (K * B ^ 2) := by
    rw [hsdef]
    exact Real.sq_sqrt (div_nonneg hApos.le
      (mul_nonneg hK.le (sq_nonneg B)))
  have hsqrt_nonneg : (0 : ℝ) ≤ B * Real.sqrt (A * K) :=
    mul_nonneg hB (Real.sqrt_nonneg _)
  by_cases hs : s ≤ 1 / 10
  · refine ⟨s, hspos, hs, ?_⟩
    have hkey : s * K * B ^ 2 = B * Real.sqrt (A * K) := by
      have hsq : (s * K * B ^ 2) ^ 2 =
          (B * Real.sqrt (A * K)) ^ 2 := by
        have h1 : (B * Real.sqrt (A * K)) ^ 2 = B ^ 2 * (A * K) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hApos.le hK.le)]
        rw [h1]
        have h2 : (s * K * B ^ 2) ^ 2 =
            s ^ 2 * (K * B ^ 2) ^ 2 := by ring
        rw [h2, hssq]
        field_simp [hK.ne', hBpos.ne'] <;> ring
      have hleft : (0 : ℝ) ≤ s * K * B ^ 2 :=
        mul_nonneg (mul_nonneg hspos.le hK.le) (sq_nonneg B)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · linarith only [h, hleft, hsqrt_nonneg]
    have hAdiv : A / s = B * Real.sqrt (A * K) := by
      rw [← hkey]
      field_simp [hspos.ne', hK.ne', hBpos.ne']
      have h := hssq
      field_simp [hK.ne', hBpos.ne'] at h
      nlinarith only [h]
    have heq : s * K * B ^ 2 = B * Real.sqrt (A * K) := hkey
    linarith only [hAdiv, heq, hA, sq_nonneg B]
  · refine ⟨1 / 10, by norm_num, le_refl _, ?_⟩
    have hs10 : (1 : ℝ) / 10 < s := lt_of_not_ge hs
    have hsq : (1 : ℝ) / 100 < A / (K * B ^ 2) := by
      have h := pow_lt_pow_left₀ hs10 (by norm_num) (by norm_num : (2:ℕ) ≠ 0)
      rw [hssq] at h
      norm_num at h
      linarith only [h]
    have hKB : K * B ^ 2 < 100 * A := by
      have h := (lt_div_iff₀ (mul_pos hK (pow_pos hBpos 2))).mp hsq
      nlinarith only [h]
    have hsqrt_term : (0 : ℝ) ≤ 2 * B * Real.sqrt (A * K) := by
      linarith only [hsqrt_nonneg]
    nlinarith only [hKB, hsqrt_term, sq_nonneg B, hA]

end ClosureHwDeltaBalanceRewardAux

open ClosureHwDeltaBalanceRewardAux in
theorem Conjectures.Bsd.ClosureHwDeltaBalanceReward :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 2 * (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10), (L.slot j).b * (L.slot j).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10), (L.slot j).b * (L.slot j).m) ^ 2 / 5) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 2 * (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10), (L.slot j).b * (L.slot j).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10), (L.slot j).b * (L.slot j).m) ^ 2 / 5)))) := by
  intro I E _ _ S L hL
  have hN : (0 : ℝ) < L.d.N := by linarith only [L.d.casts]
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η) with hKdef
  set B : ℝ := ∑ j ∈ Finset.univ.filter
    (fun j => (L.slot j).ℓ < 1 / 10), (L.slot j).b * (L.slot j).m
    with hBdef
  have hcost_pos : (0 : ℝ) ≤ L.cost := by
    have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
    rw [hcost_sum]
    exact Finset.sum_nonneg
      (fun j _ => (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
        (L.slot j) L.d).2.2.2.2.2.1.le)
  have hA : (0 : ℝ) ≤ A := by
    rw [hAdef]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (logp_pos L.ret.p).le)
      (div_nonneg hcost_pos hN.le)
  have hM : Real.log 10 ≤ Real.log ((L.d.N : ℝ) / L.d.η) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ L.d.jitter]
    have hN1 : (1 : ℝ) ≤ L.d.N := L.d.casts
    nlinarith only [L.d.small, hN1, L.d.jitter]
  have hK : (0 : ℝ) < K := by
    rw [hKdef]
    have h1 : (0 : ℝ) < Real.log 20 := Real.log_pos (by norm_num)
    have h2 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
    linarith only [h1, h2, hM]
  have hB : (0 : ℝ) ≤ B := by
    rw [hBdef]
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  obtain ⟨δ, hδpos, hδ, hbalance⟩ := exists_delta hA hK hB
  set Bδ : ℝ := ∑ j ∈ Finset.univ.filter
    (fun j => (L.slot j).ℓ < δ), (L.slot j).b * (L.slot j).m
    with hBδdef
  have hBδ_nonneg : (0 : ℝ) ≤ Bδ := by
    rw [hBδdef]
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  have hBδ_le : Bδ ≤ B := by
    rw [hBδdef, hBdef]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 hδ⟩
    · intro j _ _
      exact mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  set T : ℝ := δ * (Real.log (2 / δ) +
    Real.log ((L.d.N : ℝ) / L.d.η)) with hTdef
  have hT_le : T ≤ δ * K + 1 / 10 := by
    have hsplit : Real.log (2 / δ) =
        Real.log 20 + Real.log (1 / (10 * δ)) := by
      have heq : (2 : ℝ) / δ = 20 * (1 / (10 * δ)) := by
        field_simp [hδpos.ne'] <;> ring
      rw [heq, Real.log_mul (by norm_num)
        (by positivity)]
    have hterm : δ * Real.log (1 / (10 * δ)) ≤ 1 / 10 := by
      have hx : (0 : ℝ) < 1 / (10 * δ) := by positivity
      have h := Real.log_le_sub_one_of_pos hx
      have hmul := mul_le_mul_of_nonneg_left h hδpos.le
      have heq : δ * (1 / (10 * δ) - 1) = 1 / 10 - δ := by
        field_simp [hδpos.ne'] <;> ring
      linarith only [hmul, heq, hδpos]
    rw [hTdef, hsplit, hKdef]
    nlinarith only [hterm]
  have hcore : A / δ + T * Bδ ^ 2 ≤
      20 * A + 2 * B * Real.sqrt (A * K) + B ^ 2 / 5 := by
    have h1 : T * Bδ ^ 2 ≤ (δ * K + 1 / 10) * B ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right hT_le
        (sq_nonneg Bδ)) ?_
      apply mul_le_mul_of_nonneg_left _ _
      · exact pow_le_pow_left₀ hBδ_nonneg hBδ_le 2
      · have : (0 : ℝ) ≤ δ * K :=
          mul_nonneg hδpos.le hK.le
        linarith only [this]
    have heq : (δ * K + 1 / 10) * B ^ 2 =
        δ * K * B ^ 2 + B ^ 2 / 10 := by ring
    linarith only [hbalance, h1, heq]
  have hdiag : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      2 * (20 * A + 2 * B * Real.sqrt (A * K) + B ^ 2 / 5) := by
    have h := (Conjectures.Bsd.ClosureHwTaxlogTruncation.2
      L hL δ hδpos hδ).2.2
    have heq : 2 * logp L.ret.p / δ * (L.cost / (L.d.N : ℝ)) =
        A / δ := by
      rw [hAdef]
      field_simp [hδpos.ne'] <;> ring
    rw [heq] at h
    have hT_eq : δ * (Real.log (2 / δ) +
          Real.log ((L.d.N : ℝ) / L.d.η)) = T := rfl
    rw [hT_eq] at h
    have hBδ_eq : (∑ j ∈ Finset.univ.filter
          (fun j => (L.slot j).ℓ < δ),
          (L.slot j).b * (L.slot j).m) = Bδ := rfl
    rw [hBδ_eq] at h
    linarith only [h, hcore]
  refine ⟨δ, hδpos, hδ, hdiag, ?_⟩
  intro hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwTruncatedRewardAssembly S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hr⟩ := hθ θ
  letI : DecidableEq I := Classical.decEq I
  refine ⟨R, hgauss, fun χ => ?_⟩
  have hrew := ((hr L hL χ).1 δ hδpos hδ).1
  have heq : 2 * logp L.ret.p / δ * (L.cost / (L.d.N : ℝ)) =
      A / δ := by
    rw [hAdef]
    field_simp [hδpos.ne'] <;> ring
  rw [heq] at hrew
  have hT_eq : δ * (Real.log (2 / δ) +
        Real.log ((L.d.N : ℝ) / L.d.η)) = T := rfl
  rw [hT_eq] at hrew
  have hBδ_eq : (∑ j ∈ Finset.univ.filter
        (fun j => (L.slot j).ℓ < δ),
        (L.slot j).b * (L.slot j).m) = Bδ := rfl
  rw [hBδ_eq] at hrew
  have hcoef : (0 : ℝ) ≤
      2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (0 : ℝ) ≤
        4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
        (Real.sqrt_nonneg _)) hlog2.le
    linarith only [hC, h1]
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcore (by norm_num : (0:ℝ) ≤ 2))
    hcoef
  linarith only [hrew, hmul]
