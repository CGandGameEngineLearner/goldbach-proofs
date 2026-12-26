import Conjectures.TwinPrimes.Bgp212PolymathTypeIii.Fourier
/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

-- Modifications for Gap212 use a single prescribed divisor and the corresponding
-- unoptimized second moment instead of dense divisibility.
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace BgpSingle
open PrimeGap186 UniqueFactorizationMonoid
open scoped ContDiff
open Classical in
theorem sampledCut
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (omegaExp δ σ C T E : ℝ)
    (hω : 0 < omegaExp) (hωupper : omegaExp < 1 / 12)
    (hδ : 0 < δ) (hC : 1 ≤ C) (hT : 0 ≤ T)
    (hσ : 1 / 18 + 28 / 9 * omegaExp + 2 / 9 * δ < σ) :
    let μ : ℝ := 3 * σ / 4 - 7 * omegaExp / 3 - δ / 6 - 1 / 24
    let γ : ℝ := 1 / 2 + δ - 6 * omegaExp
    let εcap : ℝ := min (1 / 100) (min (μ / 8) (γ / 12))
    0 < εcap ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εcap →
      let J : ℕ := Nat.ceil (22 / ε)
      ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N₁ N₂ N₃ Qcenter : ℝ,
        1 ≤ M → 0 < Qcenter →
        8 * x ^ (ε / 2) ≤ N₁ →
        8 * x ^ (ε / 2) ≤ N₂ →
        8 * x ^ (ε / 2) ≤ N₃ →
        let N : ℝ := N₁ * N₂ * N₃
        x / C ≤ M * N → M * N ≤ C * x →
        x ^ (3 / 4 + 3 * σ / 2 - ε) / C ≤ N →
        Qcenter ≤ C * x ^ (1 / 2 + 2 * omegaExp + ε) →
      ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ Qset : Finset ℕ+,
        (∀ q ∈ Qset,
          Squarefree (q : ℕ) ∧
          Cut x omegaExp δ (q : ℕ) ∧
          Qcenter * (1 - C * x ^ (-ε)) ≤ (q : ℝ) ∧
          (q : ℝ) ≤ Qcenter * (1 + C * x ^ (-ε))) →
      ∀ M₀ M₁ : ℤ, 0 < M₀ → (M₁ : ℝ) - (M₀ : ℝ) ≤ M →
        (∀ m ∈ Finset.Icc M₀ M₁, |(m : ℝ)| ≤ C * M) →
      ∀ (L₁ L₂ L₃ Wα : ℝ), 0 ≤ L₁ → 0 ≤ L₂ → 0 ≤ L₃ → 0 ≤ Wα →
      ∀ (α : ℤ → ℂ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ),
        (∀ m ∈ Finset.Icc M₀ M₁, ‖α m‖ ≤ Wα) →
        ContDiff ℝ ∞ ψ₁ → ContDiff ℝ ∞ ψ₂ → ContDiff ℝ ∞ ψ₃ →
        Function.support ψ₁ ⊆ Set.Icc (-T) T →
        Function.support ψ₂ ⊆ Set.Icc (-T) T →
        Function.support ψ₃ ⊆ Set.Icc (-T) T →
        (∀ r : ℕ, r ≤ J + 2 → ∀ t : ℝ,
          ‖iteratedDeriv r ψ₁ t‖ ≤ L₁ * (Real.log x) ^ E) →
        (∀ r : ℕ, r ≤ J + 2 → ∀ t : ℝ,
          ‖iteratedDeriv r ψ₂ t‖ ≤ L₂ * (Real.log x) ^ E) →
        (∀ r : ℕ, r ≤ J + 2 → ∀ t : ℝ,
          ‖iteratedDeriv r ψ₃ t‖ ≤ L₃ * (Real.log x) ^ E) →
        let I : Finset ℤ := Finset.Icc M₀ M₁
        let P₁ : Finset ℤ := Finset.Icc (Int.ceil (-T * N₁)) (Int.floor (T * N₁))
        let P₂ : Finset ℤ := Finset.Icc (Int.ceil (-T * N₂)) (Int.floor (T * N₂))
        let P₃ : Finset ℤ := Finset.Icc (Int.ceil (-T * N₃)) (Int.floor (T * N₃))
        let w : ℤ → ℤ → ℤ → ℤ → ℂ := fun m n₁ n₂ n₃ =>
          α m * ψ₁ ((n₁ : ℝ) / N₁) * ψ₂ ((n₂ : ℝ) / N₂) *
            ψ₃ ((n₃ : ℝ) / N₃)
        let R : (q : ℕ+) → ZMod (q : ℕ) → ℂ := fun q a =>
          ∑ m ∈ I, ∑ n₁ ∈ P₁, ∑ n₂ ∈ P₂, ∑ n₃ ∈ P₃,
            if ((m * n₁ * n₂ * n₃ : ℤ) : ZMod (q : ℕ)) = a then
              w m n₁ n₂ n₃ else 0
        let U : ℕ+ → ℂ := fun q =>
          ∑ m ∈ I, ∑ n₁ ∈ P₁, ∑ n₂ ∈ P₂, ∑ n₃ ∈ P₃,
            if IsUnit ((m * n₁ * n₂ * n₃ : ℤ) : ZMod (q : ℕ)) then
              w m n₁ n₂ n₃ else 0
        (∀ η : ℕ → ℂ, (∀ q ∈ Qset, ‖η (q : ℕ)‖ ≤ 1) →
          ∃ Z : ℂ,
          ∀ (a₀ : ℤ) (a : ∀ q : ℕ+, (ZMod (q : ℕ))ˣ),
            (∀ q ∈ Qset, (a q : ZMod (q : ℕ)) = (a₀ : ZMod (q : ℕ))) →
            ‖(∑ q ∈ Qset, η (q : ℕ) * R q (a q : ZMod (q : ℕ))) - Z‖ ≤
              K * (L₁ * L₂ * L₃) * Wα * (M * N) * x ^ (-2 * ε)) ∧
        (∀ (a₀ : ℤ) (a : ∀ q : ℕ+, (ZMod (q : ℕ))ˣ),
          (∀ q ∈ Qset, (a q : ZMod (q : ℕ)) = (a₀ : ZMod (q : ℕ))) →
          ∑ q ∈ Qset,
            ‖R q (a q : ZMod (q : ℕ)) - U q / ((q : ℕ).totient : ℂ)‖ ≤
            2 * K * (L₁ * L₂ * L₃) * Wα * (M * N) * x ^ (-2 * ε)) := by
  have hmarkCard (M : ℝ) (hM : 1 ≤ M) (M₀ M₁ : ℤ)
      (hwidth : (M₁ : ℝ) - (M₀ : ℝ) ≤ M) :
      ((Finset.Icc M₀ M₁).card : ℝ) ≤ 2 * M := by
    rcases (Finset.Icc M₀ M₁).eq_empty_or_nonempty with hI | hI
    · rw [hI, Finset.card_empty, Nat.cast_zero]
      linarith only [hM]
    · obtain ⟨m, hm⟩ := hI
      have hm' := Finset.mem_Icc.mp hm
      have hcast : ((Finset.Icc M₀ M₁).card : ℝ) =
          (M₁ : ℝ) + 1 - (M₀ : ℝ) := by
        exact_mod_cast Int.card_Icc_of_le M₀ M₁ (show M₀ ≤ M₁ + 1 by omega)
      rw [hcast]
      linarith only [hM, hwidth]
  have hterm := fourierCut
    hDeligne omegaExp δ σ C hω hωupper hδ hC hσ
  dsimp only at hterm ⊢
  refine ⟨hterm.1, ?_⟩
  intro ε hε hεcap
  let J : ℕ := Nat.ceil (22 / ε)
  have hεsmall : ε ≤ 1 / 100 := hεcap.trans (min_le_left _ _)
  obtain ⟨Kt, Xt, hKt, _, htermBound⟩ := hterm.2 ε hε hεcap
  have hft := typeIII_sampled_transform_fineBand_taylor (10 : ℝ) ε C T E
    (by norm_num) hε hC hT
  have horder : 2 * ((10 : ℝ) + 1) / ε = 22 / ε := by ring
  simp only [horder] at hft
  obtain ⟨Cf, Cerr, Xf, hCf, hCerr, _, hftBound⟩ := hft
  obtain ⟨Lstar, φ, hLstar, hφcont, hφnonneg, hφone, hφsupport, hφbounds⟩ :=
    typeIII_fixed_majorant
  have hLstar0 : 0 ≤ Lstar := zero_le_one.trans hLstar
  obtain ⟨Xlog, _, hlogBound⟩ := typeIII_log_cube_threshold ε E hε
  have hfine : ∀ᶠ x : ℝ in Filter.atTop, C * x ^ (-ε) ≤ 1 / 3 := by
    have ht := (tendsto_rpow_neg_atTop hε).const_mul C
    exact ht.eventually_le_const (by norm_num : C * 0 < (1 : ℝ) / 3)
  obtain ⟨Xfine, hXfine⟩ := Filter.eventually_atTop.mp hfine
  let D : ℝ := 2 * T + 3
  let e : ℝ := 2 * Cerr
  let Dtel : ℝ := e * (D ^ 2 + (D + e) * D + (D + e) ^ 2)
  let Sstar : ℝ := Real.sqrt ((2 * (2 : ℝ) + 3) * Lstar)
  let Ct : ℝ := 8 * Kt * ((J + 1 : ℕ) : ℝ) ^ 3 * Cf ^ 3 * Sstar
  let Ce : ℝ := 8 * Dtel * C ^ 2
  let K : ℝ := 1 + Ct + Ce
  let X : ℝ := max (Real.exp 1) (max Xt (max Xf (max Xlog (max Xfine (2 * C)))))
  have hD : 0 ≤ D :=
    (add_nonneg) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hT) (by norm_num)
  have he : 0 ≤ e := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCerr.le
  have hDtel : 0 ≤ Dtel :=
    mul_nonneg he (add_nonneg
      (add_nonneg (sq_nonneg D) (mul_nonneg (add_nonneg hD he) hD))
      (sq_nonneg (D + e)))
  have hCt : 0 ≤ Ct :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hKt.le)
          (pow_nonneg (Nat.cast_nonneg (J + 1)) 3))
        (pow_nonneg hCf.le 3))
      (Real.sqrt_nonneg _)
  have hCe : 0 ≤ Ce :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hDtel) (sq_nonneg C)
  refine ⟨K, X, add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one hCt) hCe, le_max_left _ _, ?_⟩
  intro x hx
  obtain ⟨hxexp, hxXt, hxXf, hxXlog, hxXfine, hxC⟩ :
      Real.exp 1 ≤ x ∧ Xt ≤ x ∧ Xf ≤ x ∧ Xlog ≤ x ∧ Xfine ≤ x ∧ 2 * C ≤ x := by
    simpa only [X, max_le_iff] using hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  let ell : ℝ := (Real.log x) ^ E
  let A0 : ℝ := max 1 ell
  let t : ℝ := x ^ (-10 : ℝ)
  have hell : 0 < ell := Real.rpow_pos_of_pos (zero_lt_one.trans_le hxlog) E
  have hA0 : 1 ≤ A0 := le_max_left _ _
  have hA00 : 0 ≤ A0 := zero_le_one.trans hA0
  have hellA : ell ≤ A0 := le_max_right _ _
  have ht : 0 ≤ t := Real.rpow_nonneg hx0.le (-10)
  have hA03 : A0 ^ 3 ≤ x ^ ε := hlogBound x hxXlog
  have hell3 : ell ^ 3 ≤ x ^ ε := (pow_le_pow_left₀ hell.le hellA 3).trans hA03
  have hsmall : C * x ^ (-ε) ≤ 1 / 3 := hXfine x hxXfine
  have hr1 : 1 ≤ x ^ (ε / 2) :=
    Real.one_le_rpow hx1 (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 2))
  intro M N₁ N₂ N₃ Qcenter hM hQ hN₁ hN₂ hN₃
  let N : ℝ := N₁ * N₂ * N₃
  have hN₁1 : 1 ≤ N₁ := by linarith only [hN₁, hr1]
  have hN₂1 : 1 ≤ N₂ := by linarith only [hN₂, hr1]
  have hN₃1 : 1 ≤ N₃ := by linarith only [hN₃, hr1]
  have hN₁0 : 0 < N₁ := zero_lt_one.trans_le hN₁1
  have hN₂0 : 0 < N₂ := zero_lt_one.trans_le hN₂1
  have hN₃0 : 0 < N₃ := zero_lt_one.trans_le hN₃1
  have hN0 : 0 < N := mul_pos (mul_pos hN₁0 hN₂0) hN₃0
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  intro hMNlower hMNupper hNlower hQupper Y hY Qset hQset
  obtain ⟨hqtAll, hscaleError⟩ :=
    typeIII_fineband_scale_bounds omegaExp C E hωupper hC ε x Qcenter
      hε hεsmall hx1 hxC hQ hQupper hA03
  have hqUpper : ∀ q ∈ Qset, (q : ℝ) ≤ 2 * Qcenter := by
    intro q hq
    have hband := (hQset q hq).2.2.2
    nlinarith only [hband, hQ.le, mul_nonneg hQ.le (sub_nonneg.mpr hsmall)]
  have hqt : ∀ q ∈ Qset, (q : ℝ) * t ≤ 1 :=
    fun q hq => hqtAll q (hqUpper q hq)
  intro M₀ M₁ hM₀ hwidth hheight L₁ L₂ L₃ Wα hL₁ hL₂ hL₃ hWα
    α ψ₁ ψ₂ ψ₃ hα hψ₁ hψ₂ hψ₃ hsψ₁ hsψ₂ hsψ₃ hbψ₁ hbψ₂ hbψ₃
  let I : Finset ℤ := Finset.Icc M₀ M₁
  let P₁ : Finset ℤ := Finset.Icc (Int.ceil (-T * N₁)) (Int.floor (T * N₁))
  let P₂ : Finset ℤ := Finset.Icc (Int.ceil (-T * N₂)) (Int.floor (T * N₂))
  let P₃ : Finset ℤ := Finset.Icc (Int.ceil (-T * N₃)) (Int.floor (T * N₃))
  let w : ℤ → ℤ → ℤ → ℤ → ℂ := fun m n₁ n₂ n₃ =>
    α m * ψ₁ ((n₁ : ℝ) / N₁) * ψ₂ ((n₂ : ℝ) / N₂) * ψ₃ ((n₃ : ℝ) / N₃)
  let R : (q : ℕ+) → ZMod (q : ℕ) → ℂ := fun q a =>
    ∑ m ∈ I, ∑ n₁ ∈ P₁, ∑ n₂ ∈ P₂, ∑ n₃ ∈ P₃,
      if ((m * n₁ * n₂ * n₃ : ℤ) : ZMod (q : ℕ)) = a then w m n₁ n₂ n₃ else 0
  let U : ℕ+ → ℂ := fun q =>
    ∑ m ∈ I, ∑ n₁ ∈ P₁, ∑ n₂ ∈ P₂, ∑ n₃ ∈ P₃,
      if IsUnit ((m * n₁ * n₂ * n₃ : ℤ) : ZMod (q : ℕ)) then w m n₁ n₂ n₃ else 0
  let sampleTransform (NN : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun y =>
    ∑ n ∈ Finset.Icc (Int.ceil (-T * NN)) (Int.floor (T * NN)),
      ψ ((n : ℝ) / NN) *
        Complex.exp (((-2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I)
  let coeff (NN : ℝ) (ψ : ℝ → ℂ) : ℕ → ℤ → ℂ := fun j h =>
    ((((h : ℝ) / Qcenter) ^ j / (Nat.factorial j : ℝ) / NN : ℝ) : ℂ) *
      iteratedDeriv j (sampleTransform NN ψ) ((h : ℝ) / Qcenter)
  let H (NN : ℝ) : ℝ := x ^ (ε / 2) * Qcenter / NN
  let S (NN : ℝ) : Finset ℤ := Finset.Icc (Int.ceil (-H NN)) (Int.floor (H NN))
  let theta : ℕ → ℕ → ℂ := fun q j =>
    ((Qcenter / (q : ℝ) * ((Qcenter - (q : ℝ)) / (q : ℝ)) ^ j : ℝ) : ℂ)
  let weight (NN : ℝ) (ψ : ℝ → ℂ) (q : ℕ+) : ZMod (q : ℕ) → ℂ :=
    integerIntervalResidueWeight (q : ℕ) (Int.ceil (-T * NN))
      (Int.floor (T * NN) + 1 - Int.ceil (-T * NN)).toNat
      (fun k => ψ (((Int.ceil (-T * NN) : ℝ) + (k : ℝ)) / NN))
  let approx (NN : ℝ) (ψ : ℝ → ℂ) (q : ℕ+) : ZMod (q : ℕ) → ℂ := fun z =>
    ((NN / Qcenter : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (J + 1), theta (q : ℕ) j *
        ∑ h ∈ S NN, coeff NN ψ j h * ZMod.stdAddChar ((h : ZMod (q : ℕ)) * z)
  let Rt : (q : ℕ+) → ZMod (q : ℕ) → ℂ := fun q a =>
    ∑ m ∈ I, α m * ∑ z₁ : ZMod (q : ℕ), ∑ z₂ : ZMod (q : ℕ),
      ∑ z₃ : ZMod (q : ℕ),
        if (m : ZMod (q : ℕ)) * z₁ * z₂ * z₃ = a then
          approx N₁ ψ₁ q z₁ * approx N₂ ψ₂ q z₂ * approx N₃ ψ₃ q z₃ else 0
  let Bprod : ℝ := L₁ * L₂ * L₃
  have hBprod : 0 ≤ Bprod := mul_nonneg (mul_nonneg hL₁ hL₂) hL₃
  have hphysical (q : ℕ+) (a : ZMod (q : ℕ)) :
      R q a = ∑ m ∈ I, α m * ∑ z₁ : ZMod (q : ℕ),
        ∑ z₂ : ZMod (q : ℕ), ∑ z₃ : ZMod (q : ℕ),
          if (m : ZMod (q : ℕ)) * z₁ * z₂ * z₃ = a then
            weight N₁ ψ₁ q z₁ * weight N₂ ψ₂ q z₂ * weight N₃ ψ₃ q z₃ else 0 := by
    have hcastSample (NN : ℝ) (ψ : ℝ → ℂ) :
        (fun k : ℕ => ψ (((Int.ceil (-T * NN) + k : ℤ) : ℝ) / NN)) =
          (fun k : ℕ => ψ (((Int.ceil (-T * NN) : ℝ) + (k : ℝ)) / NN)) := by
      funext k
      rw [Int.cast_add, Int.cast_natCast]
    have hperiod :
        R q a = ∑ m ∈ I, α m * ∑ z₁ : ZMod (q : ℕ),
          ∑ z₂ : ZMod (q : ℕ), ∑ z₃ : ZMod (q : ℕ),
            if (m : ZMod (q : ℕ)) * z₁ * z₂ * z₃ = a then
              integerIntervalResidueWeight (q : ℕ) (Int.ceil (-T * N₁))
                  (Int.floor (T * N₁) + 1 - Int.ceil (-T * N₁)).toNat
                  (fun k => ψ₁ (((Int.ceil (-T * N₁) + k : ℤ) : ℝ) / N₁)) z₁ *
                integerIntervalResidueWeight (q : ℕ) (Int.ceil (-T * N₂))
                  (Int.floor (T * N₂) + 1 - Int.ceil (-T * N₂)).toNat
                  (fun k => ψ₂ (((Int.ceil (-T * N₂) + k : ℤ) : ℝ) / N₂)) z₂ *
                integerIntervalResidueWeight (q : ℕ) (Int.ceil (-T * N₃))
                  (Int.floor (T * N₃) + 1 - Int.ceil (-T * N₃)).toNat
                  (fun k => ψ₃ (((Int.ceil (-T * N₃) + k : ℤ) : ℝ) / N₃)) z₃
            else 0 :=
      typeIII_physical_periodization q I
        (Int.ceil (-T * N₁)) (Int.floor (T * N₁))
        (Int.ceil (-T * N₂)) (Int.floor (T * N₂))
        (Int.ceil (-T * N₃)) (Int.floor (T * N₃)) α
        (fun n => ψ₁ ((n : ℝ) / N₁)) (fun n => ψ₂ ((n : ℝ) / N₂))
        (fun n => ψ₃ ((n : ℝ) / N₃)) a
    rw [hcastSample N₁ ψ₁, hcastSample N₂ ψ₂, hcastSample N₃ ψ₃] at hperiod
    exact hperiod
  obtain ⟨hc₁, hrest₁⟩ := hftBound x hxXf L₁ hL₁ N₁ Qcenter hQ hN₁
    ψ₁ hψ₁ hsψ₁ hbψ₁
  obtain ⟨hc₂, hrest₂⟩ := hftBound x hxXf L₂ hL₂ N₂ Qcenter hQ hN₂
    ψ₂ hψ₂ hsψ₂ hbψ₂
  obtain ⟨hc₃, hrest₃⟩ := hftBound x hxXf L₃ hL₃ N₃ Qcenter hQ hN₃
    ψ₃ hψ₃ hsψ₃ hbψ₃
  have hcoef₁ : ∀ j : ℕ, j ≤ J → ∀ h ∈ S N₁,
      ‖coeff N₁ ψ₁ j h‖ ≤ Cf * L₁ * ell := hc₁
  have hcoef₂ : ∀ j : ℕ, j ≤ J → ∀ h ∈ S N₂,
      ‖coeff N₂ ψ₂ j h‖ ≤ Cf * L₂ * ell := hc₂
  have hcoef₃ : ∀ j : ℕ, j ≤ J → ∀ h ∈ S N₃,
      ‖coeff N₃ ψ₃ j h‖ ≤ Cf * L₃ * ell := hc₃
  have htheta : ∀ q ∈ Qset, ∀ j : ℕ, ‖theta (q : ℕ) j‖ ≤ 2 := by
    intro q hq j
    have hh := (hrest₁ q (hQset q hq).2.2.1 (hQset q hq).2.2.2).2.1 j
    simpa only [theta, Complex.norm_real, Real.norm_eq_abs] using hh
  have herr₁ : ∀ q ∈ Qset, ∀ z : ZMod (q : ℕ),
      ‖weight N₁ ψ₁ q z - approx N₁ ψ₁ q z‖ ≤ e * (L₁ * N₁) * t := by
    intro q hq z
    have hh := (hrest₁ q (hQset q hq).2.2.1 (hQset q hq).2.2.2).2.2.2.2.2.2 z
    convert hh using 1
    dsimp only [e, t]
    ring
  have herr₂ : ∀ q ∈ Qset, ∀ z : ZMod (q : ℕ),
      ‖weight N₂ ψ₂ q z - approx N₂ ψ₂ q z‖ ≤ e * (L₂ * N₂) * t := by
    intro q hq z
    have hh := (hrest₂ q (hQset q hq).2.2.1 (hQset q hq).2.2.2).2.2.2.2.2.2 z
    convert hh using 1
    dsimp only [e, t]
    ring
  have herr₃ : ∀ q ∈ Qset, ∀ z : ZMod (q : ℕ),
      ‖weight N₃ ψ₃ q z - approx N₃ ψ₃ q z‖ ≤ e * (L₃ * N₃) * t := by
    intro q hq z
    have hh := (hrest₃ q (hQset q hq).2.2.1 (hQset q hq).2.2.2).2.2.2.2.2.2 z
    convert hh using 1
    dsimp only [e, t]
    ring
  have hW₁ : ∀ q ∈ Qset, (∑ z : ZMod (q : ℕ), ‖weight N₁ ψ₁ q z‖) ≤
      D * (L₁ * N₁) * A0 := by
    intro q _
    convert typeIII_sampled_residue_l1 q T N₁ L₁ A0 hT hN₁1 hL₁ hA00 ψ₁
      (fun u => by simpa only [iteratedDeriv_zero] using
        (hbψ₁ 0 (Nat.zero_le _) u).trans (mul_le_mul_of_nonneg_left hellA hL₁)) using 1;
      dsimp only [D]; ring
  have hW₂ : ∀ q ∈ Qset, (∑ z : ZMod (q : ℕ), ‖weight N₂ ψ₂ q z‖) ≤
      D * (L₂ * N₂) * A0 := by
    intro q _
    convert typeIII_sampled_residue_l1 q T N₂ L₂ A0 hT hN₂1 hL₂ hA00 ψ₂
      (fun u => by simpa only [iteratedDeriv_zero] using
        (hbψ₂ 0 (Nat.zero_le _) u).trans (mul_le_mul_of_nonneg_left hellA hL₂)) using 1;
      dsimp only [D]; ring
  have hW₃ : ∀ q ∈ Qset, (∑ z : ZMod (q : ℕ), ‖weight N₃ ψ₃ q z‖) ≤
      D * (L₃ * N₃) * A0 := by
    intro q _
    convert typeIII_sampled_residue_l1 q T N₃ L₃ A0 hT hN₃1 hL₃ hA00 ψ₃
      (fun u => by simpa only [iteratedDeriv_zero] using
        (hbψ₃ 0 (Nat.zero_le _) u).trans (mul_le_mul_of_nonneg_left hellA hL₃)) using 1;
      dsimp only [D]; ring
  have herror (η : ℕ → ℂ) (hη : ∀ q ∈ Qset, ‖η (q : ℕ)‖ ≤ 1)
      (a : ∀ q : ℕ+, (ZMod (q : ℕ))ˣ) :
      ‖(∑ q ∈ Qset, η (q : ℕ) * R q (a q : ZMod (q : ℕ))) -
        (∑ q ∈ Qset, η (q : ℕ) * Rt q (a q : ZMod (q : ℕ)))‖ ≤
        Ce * Bprod * Wα * (M * N) * x ^ (-2 * ε) := by
    have hraw := typeIII_weighted_physical_error Qset Qcenter hQ hqUpper I M Wα
      hM0 hWα (hmarkCard M hM M₀ M₁ hwidth) α hα
      D e A0 t (L₁ * N₁) (L₂ * N₂) (L₃ * N₃)
      hD he hA0 ht (mul_nonneg hL₁ hN₁0.le)
      (mul_nonneg hL₂ hN₂0.le) (mul_nonneg hL₃ hN₃0.le) hqt
      (weight N₁ ψ₁) (weight N₂ ψ₂) (weight N₃ ψ₃)
      (approx N₁ ψ₁) (approx N₂ ψ₂) (approx N₃ ψ₃)
      hW₁ hW₂ hW₃ herr₁ herr₂ herr₃ η hη
      (fun q => (a q : ZMod (q : ℕ)))
    calc
      _ ≤ 8 * Dtel * Wα * M * ((L₁ * N₁) * (L₂ * N₂) * (L₃ * N₃)) *
          Qcenter ^ 2 * A0 ^ 2 * t := by
        simpa only [← hphysical] using hraw
      _ = (8 * Dtel * Bprod * Wα * (M * N)) *
          (Qcenter ^ 2 * A0 ^ 2 * t) := by dsimp only [Bprod, N]; ring
      _ ≤ (8 * Dtel * Bprod * Wα * (M * N)) * (C ^ 2 * x ^ (-2 * ε)) :=
        mul_le_mul_of_nonneg_left hscaleError
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hDtel) hBprod)
              hWα)
            (mul_nonneg hM0 hN0.le))
      _ = _ := by dsimp only [Ce]; ring
  have htripleSumNorm (f : ℕ → ℕ → ℕ → ℂ) (B : ℝ)
      (hb : ∀ j₁ ∈ Finset.range (J + 1), ∀ j₂ ∈ Finset.range (J + 1),
        ∀ j₃ ∈ Finset.range (J + 1), ‖f j₁ j₂ j₃‖ ≤ B) :
      ‖∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
        ∑ j₃ ∈ Finset.range (J + 1), f j₁ j₂ j₃‖ ≤
        ((J + 1 : ℕ) : ℝ) ^ 3 * B := by
    calc
      _ ≤ ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
          ∑ j₃ ∈ Finset.range (J + 1), B :=
        norm_sum_le_of_le _ fun j₁ hj₁ =>
          norm_sum_le_of_le _ fun j₂ hj₂ =>
            norm_sum_le_of_le _ fun j₃ hj₃ => hb j₁ hj₁ j₂ hj₂ j₃ hj₃
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hlogSaving : ell ^ 3 * x ^ (-3 * ε) ≤ x ^ (-2 * ε) := by
    calc
      _ ≤ x ^ ε * x ^ (-3 * ε) :=
        mul_le_mul_of_nonneg_right hell3 (Real.rpow_nonneg hx0.le (-3 * ε))
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  let kappa : ℂ := ((N₁ / Qcenter : ℝ) : ℂ) * ((N₂ / Qcenter : ℝ) : ℂ) *
    ((N₃ / Qcenter : ℝ) : ℂ)
  have hkappa : kappa = ((N / Qcenter ^ 3 : ℝ) : ℂ) := by
    dsimp only [kappa, N]
    push_cast
    have hQcomplex : (Qcenter : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
  let Sbox : Finset (ℤ × ℤ × ℤ) := (S N₁) ×ˢ ((S N₂) ×ˢ (S N₃))
  let Szero : Finset (ℤ × ℤ × ℤ) := Sbox.filter (fun h => h.1 * h.2.1 * h.2.2 = 0)
  let Snz : Finset (ℤ × ℤ × ℤ) := Sbox.filter (fun h => h.1 * h.2.1 * h.2.2 ≠ 0)
  let cTriple (j₁ j₂ j₃ : ℕ) (h : ℤ × ℤ × ℤ) : ℂ :=
    coeff N₁ ψ₁ j₁ h.1 * coeff N₂ ψ₂ j₂ h.2.1 * coeff N₃ ψ₃ j₃ h.2.2
  have hcoeffTriple (j₁ j₂ j₃ : ℕ)
      (hj₁ : j₁ ∈ Finset.range (J + 1)) (hj₂ : j₂ ∈ Finset.range (J + 1))
      (hj₃ : j₃ ∈ Finset.range (J + 1)) :
      ∀ h ∈ Snz, ‖cTriple j₁ j₂ j₃ h‖ ≤ Cf ^ 3 * Bprod * ell ^ 3 := by
    intro h hh
    have hbox := (Finset.mem_filter.mp hh).1
    obtain ⟨hh₁, hh₂₃⟩ := Finset.mem_product.mp hbox
    obtain ⟨hh₂, hh₃⟩ := Finset.mem_product.mp hh₂₃
    have hj₁' : j₁ ≤ J := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj₁
    have hj₂' : j₂ ≤ J := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj₂
    have hj₃' : j₃ ≤ J := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj₃
    calc
      _ ≤ (Cf * L₁ * ell) * (Cf * L₂ * ell) * (Cf * L₃ * ell) :=
        norm_mul_le_of_le
          (norm_mul_le_of_le (hcoef₁ j₁ hj₁' h.1 hh₁) (hcoef₂ j₂ hj₂' h.2.1 hh₂))
          (hcoef₃ j₃ hj₃' h.2.2 hh₃)
      _ = _ := by dsimp only [Bprod]; ring
  have hcenter :
      ∀ η : ℕ → ℂ, (∀ q ∈ Qset, ‖η (q : ℕ)‖ ≤ 1) →
        ∃ Z : ℂ,
        ∀ (a₀ : ℤ) (a : ∀ q : ℕ+, (ZMod (q : ℕ))ˣ),
          (∀ q ∈ Qset, (a q : ZMod (q : ℕ)) = (a₀ : ZMod (q : ℕ))) →
          ‖(∑ q ∈ Qset, η (q : ℕ) * R q (a q : ZMod (q : ℕ))) - Z‖ ≤
            K * Bprod * Wα * (M * N) * x ^ (-2 * ε) := by
    intro η hη
    let etaTriple (j₁ j₂ j₃ : ℕ) (q : ℕ) : ℂ :=
      η q * theta q j₁ * theta q j₂ * theta q j₃
    let V (j₁ j₂ j₃ : ℕ) (a : ∀ q : ℕ+, (ZMod (q : ℕ))ˣ) : ℂ :=
      kappa * ∑ q ∈ Qset, (q : ℂ) * etaTriple j₁ j₂ j₃ (q : ℕ) *
        ∑ m ∈ I, if hm : IsUnit (m : ZMod (q : ℕ)) then
          α m * ∑ h ∈ Snz, cTriple j₁ j₂ j₃ h *
            typeIIICompleteFiberSum (q : ℕ)
              (h.1 : ZMod (q : ℕ)) (h.2.1 : ZMod (q : ℕ))
              (h.2.2 : ZMod (q : ℕ)) (a q * hm.unit⁻¹)
        else 0
    let Z : ℂ := kappa *
      ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
        ∑ j₃ ∈ Finset.range (J + 1),
          ∑ q ∈ Qset, (q : ℂ) * etaTriple j₁ j₂ j₃ (q : ℕ) *
            ∑ m ∈ I, if IsUnit (m : ZMod (q : ℕ)) then
              α m * ∑ h ∈ Szero, cTriple j₁ j₂ j₃ h *
                typeIIICompleteFiberSum (q : ℕ)
                  (h.1 : ZMod (q : ℕ)) (h.2.1 : ZMod (q : ℕ))
                  (h.2.2 : ZMod (q : ℕ)) 1
            else 0
    refine ⟨Z, ?_⟩
    intro a₀ a ha
    have hdecomposition :
        (∑ q ∈ Qset, η (q : ℕ) * Rt q (a q : ZMod (q : ℕ))) - Z =
          ∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
            ∑ j₃ ∈ Finset.range (J + 1), V j₁ j₂ j₃ a :=
      typeIII_global_taylor_zero_nonzero_decomposition Qset I
        (Finset.range (J + 1)) (S N₁) (S N₂) (S N₃) α η theta
        (coeff N₁ ψ₁) (coeff N₂ ψ₂) (coeff N₃ ψ₃)
        ((N₁ / Qcenter : ℝ) : ℂ) ((N₂ / Qcenter : ℝ) : ℂ)
        ((N₃ / Qcenter : ℝ) : ℂ) a
    have hetaTriple (j₁ j₂ j₃ : ℕ) :
        ∀ q ∈ Qset, ‖etaTriple j₁ j₂ j₃ (q : ℕ)‖ ≤ 8 := by
      intro q hq
      calc
        _ ≤ 1 * 2 * 2 * (2 : ℝ) :=
          norm_mul_le_of_le
            (norm_mul_le_of_le (norm_mul_le_of_le (hη q hq) (htheta q hq j₁))
              (htheta q hq j₂))
            (htheta q hq j₃)
        _ = 8 := by norm_num
    have hVbound (j₁ j₂ j₃ : ℕ)
        (hj₁ : j₁ ∈ Finset.range (J + 1)) (hj₂ : j₂ ∈ Finset.range (J + 1))
        (hj₃ : j₃ ∈ Finset.range (J + 1)) :
        ‖V j₁ j₂ j₃ a‖ ≤
          Kt * (Cf ^ 3 * Bprod * ell ^ 3) * 8 * Wα * Sstar *
            (M * N) * x ^ (-3 * ε) := by
      dsimp only [V]
      rw [hkappa]
      exact htermBound x hxXt M N₁ N₂ N₃ Qcenter
        hM hN₁1 hN₂1 hN₃1 hQ hMNlower hMNupper hNlower hQupper
        Y hY Qset hQset a₀ a ha M₀ M₁ hM₀ hwidth hheight
        (etaTriple j₁ j₂ j₃) α (cTriple j₁ j₂ j₃)
        8 Wα (Cf ^ 3 * Bprod * ell ^ 3)
        (by norm_num) hWα
        (mul_nonneg (mul_nonneg (pow_nonneg hCf.le 3) hBprod) (pow_nonneg hell.le 3))
        (hetaTriple j₁ j₂ j₃) hα (hcoeffTriple j₁ j₂ j₃ hj₁ hj₂ hj₃)
        2 Lstar φ (by norm_num) hLstar0 hφcont hφnonneg hφone hφsupport hφbounds
    have hVsum :
        ‖∑ j₁ ∈ Finset.range (J + 1), ∑ j₂ ∈ Finset.range (J + 1),
          ∑ j₃ ∈ Finset.range (J + 1), V j₁ j₂ j₃ a‖ ≤
          Ct * Bprod * Wα * (M * N) * x ^ (-2 * ε) := by
      calc
        _ ≤ ((J + 1 : ℕ) : ℝ) ^ 3 *
            (Kt * (Cf ^ 3 * Bprod * ell ^ 3) * 8 * Wα * Sstar *
              (M * N) * x ^ (-3 * ε)) :=
          htripleSumNorm (fun j₁ j₂ j₃ => V j₁ j₂ j₃ a) _
            (fun j₁ hj₁ j₂ hj₂ j₃ hj₃ => hVbound j₁ j₂ j₃ hj₁ hj₂ hj₃)
        _ = (Ct * Bprod * Wα * (M * N)) * (ell ^ 3 * x ^ (-3 * ε)) := by
          dsimp only [Ct]
          ring
        _ ≤ (Ct * Bprod * Wα * (M * N)) * x ^ (-2 * ε) :=
          mul_le_mul_of_nonneg_left hlogSaving
            (mul_nonneg (mul_nonneg (mul_nonneg hCt hBprod) hWα)
              (mul_nonneg hM0 hN0.le))
        _ = _ := by ring
    calc
      _ ≤ ‖(∑ q ∈ Qset, η (q : ℕ) * R q (a q : ZMod (q : ℕ))) -
            (∑ q ∈ Qset, η (q : ℕ) * Rt q (a q : ZMod (q : ℕ)))‖ +
          ‖(∑ q ∈ Qset, η (q : ℕ) * Rt q (a q : ZMod (q : ℕ))) - Z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Ce * Bprod * Wα * (M * N) * x ^ (-2 * ε) +
          Ct * Bprod * Wα * (M * N) * x ^ (-2 * ε) := by
        apply add_le_add (herror η hη a)
        rw [hdecomposition]
        exact hVsum
      _ = (Ce + Ct) * (Bprod * Wα * (M * N) * x ^ (-2 * ε)) := by ring
      _ ≤ K * (Bprod * Wα * (M * N) * x ^ (-2 * ε)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [])
          (mul_nonneg (mul_nonneg (mul_nonneg hBprod hWα) (mul_nonneg hM0 hN0.le))
            (Real.rpow_nonneg hx0.le (-2 * ε)))
      _ = _ := by ring
  refine ⟨hcenter, ?_⟩
  intro a₀ a ha
  have hnorm :
      (∑ q ∈ Qset,
        ‖R q (a q : ZMod (q : ℕ)) - U q / ((q : ℕ).totient : ℂ)‖) ≤
          2 * (K * Bprod * Wα * (M * N) * x ^ (-2 * ε)) :=
    typeIII_physical_coherent_center_to_norm Qset I P₁ P₂ P₃ w
      (K * Bprod * Wα * (M * N) * x ^ (-2 * ε)) hcenter a₀ a ha
  calc
    _ ≤ 2 * (K * Bprod * Wα * (M * N) * x ^ (-2 * ε)) := hnorm
    _ = _ := by dsimp only [Bprod]; ring

open Classical in
theorem globalCut
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (omegaExp δ σ C E Eα : ℝ) (D : ℕ)
    (hω : 0 < omegaExp) (hωupper : omegaExp < 1 / 12)
    (hδ : 0 < δ) (hC : 1 ≤ C)
    (hσ : 1 / 18 + 28 / 9 * omegaExp + 2 / 9 * δ < σ) :
    let μ : ℝ := 3 * σ / 4 - 7 * omegaExp / 3 - δ / 6 - 1 / 24
    let γ : ℝ := 1 / 2 + δ - 6 * omegaExp
    let εcap : ℝ := min (1 / 100) (min (μ / 8) (γ / 12))
    0 < εcap ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εcap →
      let κ : ℝ := ε / 4
      let J : ℕ := Nat.ceil (22 / ε)
      ∀ A : ℝ, 0 < A →
      ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x →
      ∀ M N₁ N₂ N₃ : ℝ, 1 ≤ M → 1 ≤ N₁ → 1 ≤ N₂ → 1 ≤ N₃ →
        let N : ℝ := N₁ * N₂ * N₃
        x / C ≤ M * N → M * N ≤ C * x →
        x ^ (1 / 2 + σ - κ) / C ≤ N₁ * N₂ →
        x ^ (1 / 2 + σ - κ) / C ≤ N₁ * N₃ →
        x ^ (1 / 2 + σ - κ) / C ≤ N₂ * N₃ →
        N₁ ≤ C * x ^ (1 / 2 - σ + κ) →
        N₂ ≤ C * x ^ (1 / 2 - σ + κ) →
        N₃ ≤ C * x ^ (1 / 2 - σ + κ) →
      ∀ Y : Set.Ici (1 : ℝ), (Y : ℝ) = x ^ δ →
      ∀ Qset : Finset ℕ+,
        (∀ q ∈ Qset,
          Squarefree (q : ℕ) ∧
          Cut x omegaExp δ (q : ℕ) ∧
          (q : ℝ) ≤ C * x ^ (1 / 2 + 2 * omegaExp + κ)) →
      ∀ Lα L₁ L₂ L₃ : ℝ, 0 ≤ Lα → 0 ≤ L₁ → 0 ≤ L₂ → 0 ≤ L₃ →
      ∀ α : ℕ →₀ ℂ,
        (∀ n ∈ α.support, M / C ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M) →
        (∀ n ∈ α.support,
          ‖α n‖ ≤ Lα * ((Nat.divisors n).card : ℝ) ^ D * (Real.log x) ^ Eα) →
      ∀ ψ₁ ψ₂ ψ₃ : ℝ → ℂ,
        ContDiff ℝ ∞ ψ₁ → ContDiff ℝ ∞ ψ₂ → ContDiff ℝ ∞ ψ₃ →
        Function.support ψ₁ ⊆ Set.Icc (1 / C) C →
        Function.support ψ₂ ⊆ Set.Icc (1 / C) C →
        Function.support ψ₃ ⊆ Set.Icc (1 / C) C →
        (∀ r : ℕ, r ≤ J + 2 → ∀ t : ℝ,
          ‖iteratedDeriv r ψ₁ t‖ ≤ L₁ * (Real.log x) ^ E) →
        (∀ r : ℕ, r ≤ J + 2 → ∀ t : ℝ,
          ‖iteratedDeriv r ψ₂ t‖ ≤ L₂ * (Real.log x) ^ E) →
        (∀ r : ℕ, r ≤ J + 2 → ∀ t : ℝ,
          ‖iteratedDeriv r ψ₃ t‖ ≤ L₃ * (Real.log x) ^ E) →
        let β₁ : ℕ →₀ ℂ :=
          positiveCompactProfileSequence ψ₁ C N₁ 0
        let β₂ : ℕ →₀ ℂ :=
          positiveCompactProfileSequence ψ₂ C N₂ 0
        let β₃ : ℕ →₀ ℂ :=
          positiveCompactProfileSequence ψ₃ C N₃ 0
        let f : ℕ →₀ ℂ := finiteConvolution α
          (finiteConvolution β₁
            (finiteConvolution β₂ β₃))
        ∀ a₀ : ℤ,
          (∀ q ∈ Qset, IsUnit (a₀ : ZMod (q : ℕ))) →
          ∑ q ∈ Qset,
            ‖(∑ n ∈ f.support,
                if (n : ZMod (q : ℕ)) = (a₀ : ZMod (q : ℕ)) then f n else 0) -
              ((q : ℕ).totient : ℂ)⁻¹ *
                (∑ n ∈ f.support, if Nat.Coprime n (q : ℕ) then f n else 0)‖ ≤
            K * (Lα * L₁ * L₂ * L₃) * x / (Real.log x) ^ A := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hCtwo : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hphys := sampledCut
    hDeligne omegaExp δ σ (C ^ 2) C E hω hωupper hδ hCtwo hCpos.le hσ
  dsimp only at hphys ⊢
  refine ⟨hphys.1, ?_⟩
  intro ε hε hεcap A hA
  have hεsmall : ε ≤ 1 / 100 := hεcap.trans (min_le_left _ _)
  have hσsmall : 1 / 18 < σ := by linarith only [hσ, hω, hδ]
  have hscaleExp : 0 < 2 * σ - ε := by linarith only [hσsmall, hεsmall]
  let κ : ℝ := ε / 4
  let aExp : ℝ := 1 / 2 + 2 * omegaExp + κ
  have haExp : 0 < aExp := by dsimp [aExp, κ]; positivity
  obtain ⟨Kp, Xp, hKp, _, hp⟩ := hphys.2 ε hε hεcap
  clear hphys
  obtain ⟨Cd, hCd, hdivisor⟩ :=
    exists_divisorPower_bound D (by positivity : 0 < ε / 8)
  let Kα : ℝ := Cd * C ^ (ε / 4)
  have hKα : 0 < Kα := mul_pos hCd (Real.rpow_pos_of_pos hCpos _)
  let Acov : ℝ := 1 + 2 * Real.log C + 2 * aExp
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hAcov : 0 < Acov := by dsimp [Acov]; positivity
  have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hlogPower (b e : ℝ) (he : 0 < e) :
      ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ b ≤ x ^ e := by
    clear * - hexp1 he
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
      (isLittleO_log_rpow_rpow_atTop b he).bound (by norm_num : (0 : ℝ) < 1)]
      with x hx hb
    have hx1 : 1 ≤ x := hexp1.trans hx
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) b),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) e), one_mul] using hb
  have hevent : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 1 ≤ x ∧ Xp ≤ x ∧
      8 * C ^ 2 ≤ x ^ (2 * σ - ε) ∧
      C ^ 2 * x ^ (-ε) ≤ 1 / 3 ∧
      (Real.log x) ^ Eα ≤ x ^ (ε / 8) ∧
      Real.log x ≤ x ^ (ε / 4) ∧
      (Real.log x) ^ A ≤ x ^ (ε / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
      Filter.eventually_ge_atTop Xp,
      (tendsto_rpow_atTop hscaleExp).eventually_ge_atTop (8 * C ^ 2),
      ((tendsto_rpow_neg_atTop hε).const_mul (C ^ 2)).eventually_le_const
        (by norm_num : C ^ 2 * 0 < (1 : ℝ) / 3),
      hlogPower Eα (ε / 8) (by positivity),
      hlogPower 1 (ε / 4) (by positivity),
      hlogPower A (ε / 2) (by positivity)] with x hx hp hxscale hρ hαlog hlog hlogA
    exact ⟨hx, hp, hxscale, hρ, hαlog, by simpa only [Real.rpow_one] using hlog, hlogA⟩
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hevent
  let K : ℝ := 1 + 2 * Kp * Acov * Kα * C ^ 2
  refine ⟨K, max X (Real.exp 1), by dsimp [K]; positivity, le_max_right _ _, ?_⟩
  intro x hx M N₁ N₂ N₃ hM hN₁ hN₂ hN₃
    hMNlo hMNhi h₁₂ h₁₃ h₂₃ hN₁hi hN₂hi hN₃hi
    Y hY Qset hQset Lα L₁ L₂ L₃ hLα hL₁ hL₂ hL₃ α hαsupport hαbound
    ψ₁ ψ₂ ψ₃ hψ₁ hψ₂ hψ₃ hs₁ hs₂ hs₃ hd₁ hd₂ hd₃ a₀ ha₀
  obtain ⟨hxexp, hxXp, hxscale, hρupper, hαlog, hlogsmall, hlogA⟩ :=
    hX x ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := hexp1.trans hxexp
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hxlog
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hN₁0 : 0 < N₁ := zero_lt_one.trans_le hN₁
  have hN₂0 : 0 < N₂ := zero_lt_one.trans_le hN₂
  have hN₃0 : 0 < N₃ := zero_lt_one.trans_le hN₃
  let N : ℝ := N₁ * N₂ * N₃
  have hN : 1 ≤ N :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hN₁ hN₂) hN₃
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hMhi : M ≤ C * x :=
    (le_mul_of_one_le_right hM0.le hN).trans hMNhi
  have hscale (U V : ℝ) (hU : 0 ≤ U)
      (huv : x ^ (1 / 2 + σ - κ) / C ≤ U * V)
      (hv : V ≤ C * x ^ (1 / 2 - σ + κ)) :
      8 * x ^ (ε / 2) ≤ U := by
    clear * - hU huv hv hCpos hx0 hxscale κ
    have hpow : x ^ (1 / 2 + σ - κ) =
        x ^ (1 / 2 - σ + κ) * x ^ (2 * σ - 2 * κ) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have hl : x ^ (1 / 2 - σ + κ) * x ^ (2 * σ - 2 * κ) ≤
        x ^ (1 / 2 - σ + κ) * (C ^ 2 * U) := by
      calc
        _ = x ^ (1 / 2 + σ - κ) := hpow.symm
        _ ≤ U * V * C := (div_le_iff₀ hCpos).mp huv
        _ ≤ U * (C * x ^ (1 / 2 - σ + κ)) * C := by gcongr
        _ = _ := by ring
    have hslot : x ^ (2 * σ - 2 * κ) ≤ C ^ 2 * U :=
      (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx0 _)).mp hl
    have hlarge : (8 * x ^ (ε / 2)) * C ^ 2 ≤ x ^ (2 * σ - 2 * κ) := by
      calc
        _ = (8 * C ^ 2) * x ^ (ε / 2) := by ring
        _ ≤ x ^ (2 * σ - ε) * x ^ (ε / 2) := by gcongr
        _ = _ := by rw [← Real.rpow_add hx0]; congr 1; dsimp [κ]; ring
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hCpos)).mp (by
      simpa only [mul_comm (C ^ 2) U] using hlarge.trans hslot)
  have hlarge₁ : 8 * x ^ (ε / 2) ≤ N₁ :=
    hscale N₁ N₂ hN₁0.le h₁₂ hN₂hi
  have hlarge₂ : 8 * x ^ (ε / 2) ≤ N₂ :=
    hscale N₂ N₁ hN₂0.le (by simpa only [mul_comm] using h₁₂) hN₁hi
  have hlarge₃ : 8 * x ^ (ε / 2) ≤ N₃ :=
    hscale N₃ N₁ hN₃0.le (by simpa only [mul_comm] using h₁₃) hN₁hi
  have hNlower : x ^ (3 / 4 + 3 * σ / 2 - ε) / C ^ 2 ≤ N := by
    clear * - κ h₁₂ h₁₃ h₂₃ hN₁0 hN₂0 hN₃0 hx0 hx1 hC hCpos hε hN0
    let u : ℝ := x ^ (1 / 2 + σ - κ) / C
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hpairs : u ^ 3 ≤ N ^ 2 := by
      have ht := mul_le_mul
        (mul_le_mul h₁₂ h₁₃ hu (by positivity)) h₂₃ hu (by positivity)
      calc
        u ^ 3 = u * u * u := by ring
        _ ≤ (N₁ * N₂) * (N₁ * N₃) * (N₂ * N₃) := ht
        _ = N ^ 2 := by dsimp only [N]; ring
    apply (sq_le_sq₀ (by positivity) hN0.le).mp
    calc
      (x ^ (3 / 4 + 3 * σ / 2 - ε) / C ^ 2) ^ 2 =
          x ^ ((3 / 4 + 3 * σ / 2 - ε) * (2 : ℝ)) / C ^ 4 := by
        rw [div_pow, ← Real.rpow_mul_natCast hx0.le]
        norm_num
        ring
      _ ≤ x ^ ((1 / 2 + σ - κ) * (3 : ℝ)) / C ^ 3 := by
        apply div_le_div₀ (Real.rpow_nonneg hx0.le _)
          (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity) ?_
        · dsimp [κ]
          linarith
        · exact pow_le_pow_right₀ hC (by norm_num)
      _ = u ^ 3 := by
        dsimp only [u]
        rw [div_pow, ← Real.rpow_mul_natCast hx0.le]
        norm_num
      _ ≤ N ^ 2 := hpairs
  have hMphys : 1 ≤ C * M := one_le_mul_of_one_le_of_one_le hC hM
  have hMNphyslo : x / C ^ 2 ≤ (C * M) * N := by
    calc
      _ ≤ x / C := div_le_div_of_nonneg_left hx0.le hCpos (le_self_pow₀ hC two_ne_zero)
      _ ≤ M * N := hMNlo
      _ ≤ (C * M) * N := by gcongr; exact le_mul_of_one_le_left hM0.le hC
  have hMNphyshi : (C * M) * N ≤ C ^ 2 * x := by
    calc
      _ = C * (M * N) := by ring
      _ ≤ C * (C * x) := by gcongr
      _ = _ := by ring
  let M₀ : ℤ := Int.ceil (M / C)
  let M₁ : ℤ := Int.floor (C * M)
  let I : Finset ℤ := Finset.Icc M₀ M₁
  have hM₀ : 0 < M₀ := Int.ceil_pos.mpr (div_pos hM0 hCpos)
  have hwidth : (M₁ : ℝ) - (M₀ : ℝ) ≤ C * M :=
    (sub_le_self (M₁ : ℝ) (show 0 ≤ (M₀ : ℝ) by exact_mod_cast hM₀.le)).trans
      (Int.floor_le _)
  have hmark (m : ℤ) (hm : m ∈ I) :
      0 < m ∧ (m : ℝ) ≤ C * M := by
    have hi : (m : ℝ) ∈ Set.Icc (M / C) (C * M) :=
      Int.cast_mem_Icc_iff.mpr hm
    exact ⟨Int.cast_pos.mp ((div_pos hM0 hCpos).trans_le hi.1), hi.2⟩
  have hheight : ∀ m ∈ I, |(m : ℝ)| ≤ C ^ 2 * (C * M) := by
    intro m hm
    have hz : 0 ≤ (m : ℝ) := by exact_mod_cast (hmark m hm).1.le
    rw [abs_of_nonneg hz]
    exact (hmark m hm).2.trans
      (le_mul_of_one_le_left (mul_nonneg hCpos.le hM0.le) hCtwo)
  let Wα : ℝ := Kα * Lα * x ^ (ε / 4)
  have hWα : 0 ≤ Wα := by dsimp [Wα]; positivity
  have hαint : ∀ m ∈ I, ‖α m.toNat‖ ≤ Wα := by
    clear * - hαbound hmark hWα hdivisor hMhi hCpos hx0 hαlog hLα hCd hε hlog0 Kα Wα
    intro m hm
    by_cases ha : α m.toNat = 0
    · simpa only [ha, norm_zero] using hWα
    have hn : m.toNat ≠ 0 := (Int.pos_iff_toNat_pos.mp (hmark m hm).1).ne'
    have hnreal : (m.toNat : ℝ) ≤ C ^ 2 * x := by
      have hcast : (m.toNat : ℝ) = (m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hmark m hm).1.le
      rw [hcast]
      calc
        _ ≤ C * M := (hmark m hm).2
        _ ≤ C * (C * x) := by gcongr
        _ = _ := by ring
    have hτ : ((Nat.divisors m.toNat).card : ℝ) ^ D ≤
        Kα * x ^ (ε / 8) := by
      calc
        _ ≤ Cd * (m.toNat : ℝ) ^ (ε / 8) := hdivisor _ hn
        _ ≤ Cd * (C ^ 2 * x) ^ (ε / 8) := by gcongr
        _ = Kα * x ^ (ε / 8) := by
          rw [Real.mul_rpow (sq_nonneg C) hx0.le, ← Real.rpow_natCast_mul hCpos.le]
          dsimp only [Kα]
          norm_num only [Nat.cast_ofNat]
          rw [show (2 : ℝ) * (ε / 8) = ε / 4 by ring]
          ring
    calc
      _ ≤ Lα * ((Nat.divisors m.toNat).card : ℝ) ^ D * (Real.log x) ^ Eα :=
        hαbound _ (Finsupp.mem_support_iff.mpr ha)
      _ ≤ Lα * (Kα * x ^ (ε / 8)) * x ^ (ε / 8) := by gcongr
      _ = Wα := by
        dsimp only [Wα]
        rw [mul_assoc Lα, mul_assoc Kα, ← Real.rpow_add hx0]
        rw [show ε / 8 + ε / 8 = ε / 4 by ring]
        ring
  let ρ : ℝ := C ^ 2 * x ^ (-ε)
  let r : ℝ := 1 + ρ
  let Qmax : ℝ := C * x ^ aExp
  let label : ℕ+ → ℕ := fun q => Nat.floor (Real.logb r (q : ℝ))
  let bins : ℕ := Nat.floor (Real.logb r Qmax) + 1
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hr : 1 < r := by dsimp only [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hQmax : 1 ≤ Qmax :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hx1 haExp.le)
  have hQmax0 : 0 < Qmax := zero_lt_one.trans_le hQmax
  have hlabels : ∀ q ∈ Qset, label q ∈ Finset.range bins := by
    clear * - hQset hr label bins Qmax
    intro q hq
    apply Finset.mem_range.mpr
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast q.pos
    have hqmax : (q : ℝ) ≤ Qmax := (hQset q hq).2.2
    have hl := Nat.floor_mono (Real.logb_le_logb_of_le hr hq0 hqmax)
    exact lt_of_le_of_lt hl (Nat.lt_succ_self _)
  have hcenter (j : ℕ) (hj : j ∈ Finset.range bins) :
      0 < r ^ j ∧ r ^ j ≤ C ^ 2 * x ^ (1 / 2 + 2 * omegaExp + ε) := by
    clear * - hj hC hx1 hr hr0 hQmax hQmax0 hε κ aExp bins Qmax
    have hj' : j ≤ Nat.floor (Real.logb r Qmax) :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjreal : (j : ℝ) ≤ Real.logb r Qmax :=
      (Nat.cast_le.mpr hj').trans (Nat.floor_le (Real.logb_nonneg hr hQmax))
    have hpow : r ^ j ≤ Qmax := by
      simpa only [Real.rpow_natCast] using
        (Real.le_logb_iff_rpow_le hr hQmax0).mp hjreal
    refine ⟨pow_pos hr0 _, hpow.trans ?_⟩
    dsimp only [Qmax]
    apply mul_le_mul (le_self_pow₀ hC two_ne_zero)
      (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity) (sq_nonneg C)
    dsimp only [aExp, κ]
    linarith
  have hband (j : ℕ) : ∀ q ∈ Qset.filter (fun q => label q = j),
      Squarefree (q : ℕ) ∧
      Cut x omegaExp δ (q : ℕ) ∧
      r ^ j * (1 - C ^ 2 * x ^ (-ε)) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ r ^ j * (1 + C ^ 2 * x ^ (-ε)) := by
    clear * - hQset hr hr0 hρ label r ρ
    intro q hq
    obtain ⟨hqset, hlabel⟩ := Finset.mem_filter.mp hq
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast q.pos
    have hq1 : 1 ≤ (q : ℝ) := by
      exact_mod_cast (show (1 : ℕ) ≤ (q : ℕ) from q.pos)
    have hlow : r ^ label q ≤ (q : ℝ) := by
      simpa only [Real.rpow_natCast] using
        (Real.le_logb_iff_rpow_le hr hq0).mp
          (Nat.floor_le (Real.logb_nonneg hr hq1))
    have hupp : (q : ℝ) < r ^ (label q + 1) := by
      rw [← Real.rpow_natCast]
      apply (Real.logb_lt_iff_lt_rpow hr hq0).mp
      simpa only [Nat.cast_add, Nat.cast_one, label] using
        Nat.lt_floor_add_one (Real.logb r (q : ℝ))
    rw [hlabel] at hlow hupp
    refine ⟨(hQset q hqset).1, (hQset q hqset).2.1, ?_, ?_⟩
    · exact (mul_le_of_le_one_right (pow_pos hr0 j).le
        (by dsimp only [ρ] at hρ; linarith)).trans hlow
    · simpa only [pow_succ, r, ρ] using hupp.le
  have hlogr : ρ / 2 ≤ Real.log r := by
    clear * - hρ hρupper r ρ
    have hρtwo : ρ ≤ 2 := by dsimp only [ρ]; linarith only [hρupper]
    calc
      ρ / 2 = 2 * ρ / 4 := by ring
      _ ≤ 2 * ρ / (ρ + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hρtwo])
      _ ≤ Real.log r := Real.le_log_one_add_of_nonneg hρ.le
  have hrhoinverse : ρ⁻¹ ≤ x ^ ε := by
    clear * - hCtwo hx0 ρ
    dsimp only [ρ]
    rw [mul_inv_rev, ← Real.rpow_neg hx0.le (-ε), neg_neg]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _)
      (inv_le_one_of_one_le₀ hCtwo)
  have hbins : (bins : ℝ) ≤ Acov * x ^ ε * Real.log x := by
    clear * - hCpos hx0 hlogC haExp hxlog hx1 hε hlogr hρ hrhoinverse hr hQmax
      Qmax aExp bins Acov r ρ
    have hlogQ : Real.log Qmax = Real.log C + aExp * Real.log x := by
      dsimp only [Qmax]
      rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hx0 _).ne',
        Real.log_rpow hx0]
    have hlogQupper : Real.log Qmax ≤ (Real.log C + aExp) * Real.log x := by
      rw [hlogQ, add_mul (Real.log C) aExp (Real.log x)]
      exact add_le_add (le_mul_of_one_le_right hlogC hxlog) le_rfl
    have hf : (Nat.floor (Real.logb r Qmax) : ℝ) ≤ Real.logb r Qmax :=
      Nat.floor_le (Real.logb_nonneg hr hQmax)
    have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le
    have hbase : 1 ≤ x ^ ε * Real.log x :=
      one_le_mul_of_one_le_of_one_le hxε hxlog
    calc
      (bins : ℝ) ≤ Real.log Qmax / Real.log r + 1 := by
        dsimp only [bins]
        push_cast
        simpa only [Real.logb] using add_le_add hf (le_refl (1 : ℝ))
      _ ≤ Real.log Qmax / (ρ / 2) + 1 := by
        gcongr
        exact Real.log_nonneg hQmax
      _ = 2 * Real.log Qmax * ρ⁻¹ + 1 := by ring
      _ ≤ 2 * ((Real.log C + aExp) * Real.log x) * x ^ ε + 1 := by
        gcongr
      _ ≤ 2 * ((Real.log C + aExp) * Real.log x) * x ^ ε +
          x ^ ε * Real.log x := add_le_add le_rfl hbase
      _ = Acov * x ^ ε * Real.log x := by
        dsimp only [Acov]
        ring
  have hαpair (F : ℤ → ℂ) :
      (∑ n ∈ α.support, α n * F (n : ℤ)) =
        ∑ m ∈ I, α m.toNat * F m := by
    clear * - hαsupport hmark I
    refine Finset.sum_bij_ne_zero (fun n _ _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn _
      apply Int.cast_mem_Icc_iff.mp
      simpa only [Set.mem_Icc, Int.cast_natCast] using hαsupport n hn
    · intro n₁ _ _ n₂ _ _ he
      exact Int.ofNat.inj he
    · intro m hm hmne
      have ha : α m.toNat ≠ 0 := left_ne_zero_of_mul hmne
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (hmark m hm).1.le
      refine ⟨m.toNat, Finsupp.mem_support_iff.mpr ha, ?_, hcast⟩
      simpa only [hcast] using hmne
    · intro n _ _
      simp only [Int.toNat_natCast]
  have hβpair (N' : ℝ) (hN' : 0 < N') (ψ : ℝ → ℂ)
      (hs : Function.support ψ ⊆ Set.Icc (1 / C) C) (F : ℤ → ℂ) :
      let β := positiveCompactProfileSequence ψ C N' 0
      (∑ n ∈ β.support, β n * F (n : ℤ)) =
        ∑ z ∈ Finset.Icc (Int.ceil (-C * N')) (Int.floor (C * N')),
          ψ ((z : ℝ) / N') * F z := by
    clear * - hCpos hN' hs
    let s : Finset ℕ := Finset.Icc 1 (Nat.floor (C * N'))
    have hwindow (t : ℝ) (ht : ψ (t / N') ≠ 0) :
        0 < t ∧ -C * N' ≤ t ∧ t ≤ C * N' := by
      have hh := hs ht
      have hlo : (1 / C) * N' ≤ t := (le_div_iff₀ hN').mp hh.1
      have hhi : t ≤ C * N' := (div_le_iff₀ hN').mp hh.2
      have htpos : 0 < t := (mul_pos (one_div_pos.mpr hCpos) hN').trans_le hlo
      refine ⟨htpos, ?_, hhi⟩
      simpa only [neg_mul] using
        (neg_nonpos.mpr (mul_nonneg hCpos.le hN'.le)).trans htpos.le
    have hmemS (n : ℕ) (hn : ψ ((n : ℝ) / N') ≠ 0) : n ∈ s := by
      have hh := hwindow (n : ℝ) hn
      exact Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp hh.1, Nat.le_floor hh.2.2⟩
    have hmemI (z : ℤ) (hz : ψ ((z : ℝ) / N') ≠ 0) :
        z ∈ Finset.Icc (Int.ceil (-C * N')) (Int.floor (C * N')) :=
      Int.cast_mem_Icc_iff.mp (hwindow (z : ℝ) hz).2
    have hnat :
        (∑ n ∈ (positiveCompactProfileSequence
          ψ C N' 0).support,
          positiveCompactProfileSequence ψ C N' 0 n *
            F (n : ℤ)) = ∑ n ∈ s, ψ ((n : ℝ) / N') * F (n : ℤ) := by
      simp only [positiveCompactProfileSequence,
        zero_add, sub_zero]
      change (∑ n ∈ s, Finsupp.single n (ψ ((n : ℝ) / N'))).sum
        (fun n z => z * F (n : ℤ)) = _
      rw [← Finsupp.indicator_eq_sum_single]
      exact Finsupp.sum_indicator_index _ (fun _ _ => zero_mul _)
    refine hnat.trans ?_
    refine Finset.sum_bij_ne_zero (fun n _ _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n _ hn
      apply hmemI
      simpa only [Int.cast_natCast] using
        (left_ne_zero_of_mul hn : ψ ((n : ℝ) / N') ≠ 0)
    · intro n₁ _ _ n₂ _ _ he
      exact Int.ofNat.inj he
    · intro z _ hz
      have hw : ψ ((z : ℝ) / N') ≠ 0 := left_ne_zero_of_mul hz
      have hzpos : 0 < z := by exact_mod_cast (hwindow (z : ℝ) hw).1
      lift z to ℕ using hzpos.le with n
      simp only [Int.cast_natCast] at hw hz ⊢
      exact ⟨n, hmemS _ hw, hz, rfl⟩
    · intro n _ _
      simp only [Int.cast_natCast]
  let β₁ := positiveCompactProfileSequence ψ₁ C N₁ 0
  let β₂ := positiveCompactProfileSequence ψ₂ C N₂ 0
  let β₃ := positiveCompactProfileSequence ψ₃ C N₃ 0
  let f := finiteConvolution α
    (finiteConvolution β₁
      (finiteConvolution β₂ β₃))
  let P₁ := Finset.Icc (Int.ceil (-C * N₁)) (Int.floor (C * N₁))
  let P₂ := Finset.Icc (Int.ceil (-C * N₂)) (Int.floor (C * N₂))
  let P₃ := Finset.Icc (Int.ceil (-C * N₃)) (Int.floor (C * N₃))
  let w : ℤ → ℤ → ℤ → ℤ → ℂ := fun m n₁ n₂ n₃ =>
    α m.toNat * ψ₁ ((n₁ : ℝ) / N₁) * ψ₂ ((n₂ : ℝ) / N₂) *
      ψ₃ ((n₃ : ℝ) / N₃)
  have hconv (a b : ℕ →₀ ℂ) (F : ℤ → ℂ) :
      (∑ n ∈ (finiteConvolution a b).support,
        finiteConvolution a b n * F (n : ℤ)) =
      ∑ m ∈ a.support, a m * ∑ n ∈ b.support, b n * F ((m : ℤ) * n) := by
    clear * -
    rw [finiteConvolution_pairing]
    simp only [Finset.mul_sum, mul_assoc, Nat.cast_mul]
  have hfnat (F : ℤ → ℂ) :
      (∑ n ∈ f.support, f n * F (n : ℤ)) =
      ∑ m ∈ α.support, α m *
        ∑ n₁ ∈ β₁.support, β₁ n₁ *
          ∑ n₂ ∈ β₂.support, β₂ n₂ *
            ∑ n₃ ∈ β₃.support, β₃ n₃ *
              F ((m : ℤ) * n₁ * n₂ * n₃) := by
    clear * - hconv f β₁ β₂ β₃
    dsimp only [f]
    rw [hconv α _ F]
    apply Finset.sum_congr rfl
    intro m _
    apply congrArg (fun z : ℂ => α m * z)
    rw [hconv β₁ _ (fun z => F ((m : ℤ) * z))]
    apply Finset.sum_congr rfl
    intro n₁ _
    apply congrArg (fun z : ℂ => β₁ n₁ * z)
    rw [hconv β₂ β₃ (fun z => F ((m : ℤ) * ((n₁ : ℤ) * z)))]
    simp only [mul_assoc]
  have hpair (F : ℤ → ℂ) :
      (∑ n ∈ f.support, f n * F (n : ℤ)) =
      ∑ m ∈ I, ∑ n₁ ∈ P₁, ∑ n₂ ∈ P₂, ∑ n₃ ∈ P₃,
        w m n₁ n₂ n₃ * F (m * n₁ * n₂ * n₃) := by
    clear * - hfnat hαpair hβpair hN₁0 hN₂0 hN₃0 hs₁ hs₂ hs₃ β₁ β₂ β₃ P₁ P₂ P₃ w
    rw [hfnat]
    calc
      _ = ∑ m ∈ I, α m.toNat *
          ∑ n₁ ∈ β₁.support, β₁ n₁ *
            ∑ n₂ ∈ β₂.support, β₂ n₂ *
              ∑ n₃ ∈ β₃.support, β₃ n₃ *
                F (m * (n₁ : ℤ) * n₂ * n₃) :=
        hαpair (fun m => ∑ n₁ ∈ β₁.support, β₁ n₁ *
          ∑ n₂ ∈ β₂.support, β₂ n₂ *
            ∑ n₃ ∈ β₃.support, β₃ n₃ * F (m * (n₁ : ℤ) * n₂ * n₃))
      _ = ∑ m ∈ I, α m.toNat *
          ∑ n₁ ∈ P₁, ψ₁ ((n₁ : ℝ) / N₁) *
            ∑ n₂ ∈ P₂, ψ₂ ((n₂ : ℝ) / N₂) *
              ∑ n₃ ∈ P₃, ψ₃ ((n₃ : ℝ) / N₃) *
                F (m * n₁ * n₂ * n₃) := by
        apply Finset.sum_congr rfl
        intro m _
        apply congrArg (fun z : ℂ => α m.toNat * z)
        calc
          _ = ∑ n₁ ∈ P₁, ψ₁ ((n₁ : ℝ) / N₁) *
              ∑ n₂ ∈ β₂.support, β₂ n₂ *
                ∑ n₃ ∈ β₃.support, β₃ n₃ * F (m * n₁ * (n₂ : ℤ) * n₃) :=
            hβpair N₁ hN₁0 ψ₁ hs₁ (fun n₁ => ∑ n₂ ∈ β₂.support, β₂ n₂ *
              ∑ n₃ ∈ β₃.support, β₃ n₃ * F (m * n₁ * (n₂ : ℤ) * n₃))
          _ = _ := by
            apply Finset.sum_congr rfl
            intro n₁ _
            apply congrArg (fun z : ℂ => ψ₁ ((n₁ : ℝ) / N₁) * z)
            calc
              _ = ∑ n₂ ∈ P₂, ψ₂ ((n₂ : ℝ) / N₂) *
                  ∑ n₃ ∈ β₃.support, β₃ n₃ * F (m * n₁ * n₂ * (n₃ : ℤ)) :=
                hβpair N₂ hN₂0 ψ₂ hs₂ (fun n₂ =>
                  ∑ n₃ ∈ β₃.support, β₃ n₃ * F (m * n₁ * n₂ * (n₃ : ℤ)))
              _ = _ := by
                apply Finset.sum_congr rfl
                intro n₂ _
                exact congrArg (fun z : ℂ => ψ₂ ((n₂ : ℝ) / N₂) * z)
                  (hβpair N₃ hN₃0 ψ₃ hs₃ (fun n₃ => F (m * n₁ * n₂ * n₃)))
      _ = _ := by
        simp only [w, Finset.mul_sum, mul_assoc]
  let R : (q : ℕ+) → ZMod (q : ℕ) → ℂ := fun q a =>
    ∑ m ∈ I, ∑ n₁ ∈ P₁, ∑ n₂ ∈ P₂, ∑ n₃ ∈ P₃,
      if ((m * n₁ * n₂ * n₃ : ℤ) : ZMod (q : ℕ)) = a then
        w m n₁ n₂ n₃ else 0
  let U : ℕ+ → ℂ := fun q =>
    ∑ m ∈ I, ∑ n₁ ∈ P₁, ∑ n₂ ∈ P₂, ∑ n₃ ∈ P₃,
      if IsUnit ((m * n₁ * n₂ * n₃ : ℤ) : ZMod (q : ℕ)) then
        w m n₁ n₂ n₃ else 0
  have hR (q : ℕ+) (a : ZMod (q : ℕ)) :
      (∑ n ∈ f.support, if (n : ZMod (q : ℕ)) = a then f n else 0) =
        R q a := by
    clear * - hpair
    simpa only [R, Int.cast_natCast, mul_ite, mul_one, mul_zero] using
      hpair (fun z => if (z : ZMod (q : ℕ)) = a then 1 else 0)
  have hU (q : ℕ+) :
      (∑ n ∈ f.support, if Nat.Coprime n (q : ℕ) then f n else 0) = U q := by
    clear * - hpair
    simpa only [U, Int.cast_natCast, ZMod.isUnit_iff_coprime,
      mul_ite, mul_one, mul_zero] using
      hpair (fun z => if IsUnit (z : ZMod (q : ℕ)) then 1 else 0)
  let a : ∀ q : ℕ+, (ZMod (q : ℕ))ˣ := fun q =>
    if hq : q ∈ Qset then (ha₀ q hq).unit else 1
  have ha : ∀ q ∈ Qset, (a q : ZMod (q : ℕ)) = (a₀ : ZMod (q : ℕ)) := by
    intro q hq
    simp only [a, dite_eq_left hq, IsUnit.unit_spec]
  have hsym (ψ : ℝ → ℂ) (hs : Function.support ψ ⊆ Set.Icc (1 / C) C) :
      Function.support ψ ⊆ Set.Icc (-C) C :=
    hs.trans (Set.Icc_subset_Icc_left
      ((neg_nonpos.mpr hCpos.le).trans (one_div_pos.mpr hCpos).le))
  have hper (j : ℕ) (hj : j ∈ Finset.range bins) :
      ∑ q ∈ Qset.filter (fun q => label q = j),
        ‖R q (a q : ZMod (q : ℕ)) - U q / ((q : ℕ).totient : ℂ)‖ ≤
      2 * Kp * (L₁ * L₂ * L₃) * Wα * ((C * M) * N) * x ^ (-2 * ε) := by
    have hh := hp x hxXp (C * M) N₁ N₂ N₃ (r ^ j)
      hMphys (hcenter j hj).1 hlarge₁ hlarge₂ hlarge₃
      hMNphyslo hMNphyshi hNlower (hcenter j hj).2 Y hY
      (Qset.filter (fun q => label q = j)) (hband j)
      M₀ M₁ hM₀ hwidth hheight L₁ L₂ L₃ Wα hL₁ hL₂ hL₃ hWα
      (fun m => α m.toNat) ψ₁ ψ₂ ψ₃ hαint hψ₁ hψ₂ hψ₃
      (hsym ψ₁ hs₁) (hsym ψ₂ hs₂) (hsym ψ₃ hs₃) hd₁ hd₂ hd₃
    exact hh.2 a₀ a (fun q hq => ha q (Finset.mem_filter.mp hq).1)
  clear * - hper hlabels hbins hR hU ha hMNphyshi hCpos hKp hAcov hKα
    hLα hL₁ hL₂ hL₃ hWα hM0 hN0 hx0 hlog0 hlogsmall hlogA
  let B : ℝ := 2 * Kp * Acov * Kα * C ^ 2 * (Lα * L₁ * L₂ * L₃)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hbulk : 0 ≤ 2 * Kp * (L₁ * L₂ * L₃) * Wα := by positivity
  have hcover : 0 ≤ Acov * x ^ ε * Real.log x := by positivity
  have hpower : x ^ ε * x ^ (ε / 4) * x * x ^ (-2 * ε) =
      x ^ (1 - 3 * ε / 4) := by
    clear * - hx0
    rw [← Real.rpow_add hx0, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]
    congr 1
    ring
  change
    ∑ q ∈ Qset,
      ‖(∑ n ∈ f.support,
        if (n : ZMod (q : ℕ)) = (a₀ : ZMod (q : ℕ)) then f n else 0) -
        ((q : ℕ).totient : ℂ)⁻¹ *
          (∑ n ∈ f.support, if Nat.Coprime n (q : ℕ) then f n else 0)‖ ≤
      K * (Lα * L₁ * L₂ * L₃) * x / (Real.log x) ^ A
  calc
    _ = ∑ q ∈ Qset,
        ‖R q (a q : ZMod (q : ℕ)) - U q / ((q : ℕ).totient : ℂ)‖ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hR, hU, ha q hq, div_eq_mul_inv, mul_comm (U q)]
    _ = ∑ j ∈ Finset.range bins, ∑ q ∈ Qset.filter (fun q => label q = j),
        ‖R q (a q : ZMod (q : ℕ)) - U q / ((q : ℕ).totient : ℂ)‖ :=
      (Finset.sum_fiberwise_of_maps_to hlabels _).symm
    _ ≤ (bins : ℝ) *
        (2 * Kp * (L₁ * L₂ * L₃) * Wα * ((C * M) * N) * x ^ (-2 * ε)) := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum hper
    _ ≤ (Acov * x ^ ε * Real.log x) *
        (2 * Kp * (L₁ * L₂ * L₃) * Wα * ((C * M) * N) * x ^ (-2 * ε)) :=
      mul_le_mul_of_nonneg_right hbins (by positivity)
    _ ≤ (Acov * x ^ ε * Real.log x) *
        (2 * Kp * (L₁ * L₂ * L₃) * Wα * (C ^ 2 * x) * x ^ (-2 * ε)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMNphyshi hbulk)
          (Real.rpow_nonneg hx0.le _)) hcover
    _ = B * (x ^ ε * x ^ (ε / 4) * x * x ^ (-2 * ε)) * Real.log x := by
      dsimp only [B, Wα]
      ring
    _ = B * x ^ (1 - 3 * ε / 4) * Real.log x := by rw [hpower]
    _ ≤ B * x ^ (1 - 3 * ε / 4) * x ^ (ε / 4) :=
      mul_le_mul_of_nonneg_left hlogsmall (by positivity)
    _ = B * x ^ (1 - ε / 2) := by
      rw [mul_assoc, ← Real.rpow_add hx0]
      congr 1
      ring_nf
    _ ≤ B * x / (Real.log x) ^ A := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog0 A)).mpr
      calc
        _ ≤ B * x ^ (1 - ε / 2) * x ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left hlogA (by positivity)
        _ = B * x := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          simp
    _ ≤ K * (Lα * L₁ * L₂ * L₃) * x / (Real.log x) ^ A := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hlog0.le _)
      apply mul_le_mul_of_nonneg_right _ hx0.le
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)


end BgpSingle
