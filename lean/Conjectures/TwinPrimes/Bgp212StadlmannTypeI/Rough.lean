import Conjectures.TwinPrimes.Bgp212StadlmannTypeI.Selected

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from PrimeGaps186, revision 61340d0b74163003b32756bb16e91d9209a5e330.
https://github.com/openai/PrimeGaps186
The fixed windows use the divisor normalization and finite support conversions
from the BGP212 Type II proof. The Taylor estimate uses the shortened frequency
range. The remaining divisor choices use the full range.
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
open scoped ContDiff
theorem divideWindow {q g : ℕ} {T Y : ℝ} (hg : 0 < g) (hgq : g ∣ q)
    (hY : 0 < Y) (hw : stad_window T Y q) :
    stad_window T ((g:ℝ)*Y) (q/g) := by
  obtain ⟨d,hp,hd,hlo,hhi⟩ := hw
  let k := d.gcd g
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ hp
  have hdg : d / k ∣ q / g := by
    apply (Nat.dvd_div_iff_mul_dvd hgq).mpr
    rw [← Nat.mul_div_assoc g (Nat.gcd_dvd_left d g), Nat.mul_comm g d, ← Nat.lcm_eq_mul_div]
    exact Nat.lcm_dvd hd hgq
  refine ⟨d/k, Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)) hk,hdg,?_,?_⟩
  · rw [mul_comm (g:ℝ), ← div_div]
    apply (div_le_iff₀ (by exact_mod_cast hg : (0:ℝ)<g)).mpr
    exact hlo.trans (by exact_mod_cast (show d ≤ d / k * g from
      (Nat.div_mul_cancel (Nat.gcd_dvd_left d g)).symm.le.trans
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd hg (Nat.gcd_dvd_right _ _)))))
  · exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hhi

theorem chooseWindow (T Y : ℝ) :
    ∃ f : ℕ → ℕ → ℕ, ∀ g q : ℕ, stad_window T ((g:ℝ)*Y) q →
      0 < f g q ∧ f g q ∣ q ∧ T / ((g:ℝ)*Y) ≤ (f g q:ℝ) ∧ (f g q:ℝ) ≤ T := by
  have h (g q : ℕ) : ∃ d : ℕ, stad_window T ((g:ℝ)*Y) q →
      0 < d ∧ d ∣ q ∧ T / ((g:ℝ)*Y) ≤ (d:ℝ) ∧ (d:ℝ) ≤ T := by
    by_cases h : stad_window T ((g:ℝ)*Y) q
    · obtain ⟨d,hd⟩ := h
      exact ⟨d,fun _ => hd⟩
    · exact ⟨1,fun hw => (h hw).elim⟩
  choose f hf using h
  exact ⟨f,hf⟩
theorem stad_sourceDeltaZero_rough_dyadic_uniform_log_saving_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hworking : 72 * sieveOmega + 24 * δ < 1) (hsmall : ε < δ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (dα dβ : ℕ) (Eα Eβ A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (M N R Q γ : ℝ),
      0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      max (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε)
        (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
      γ ≤ 1 / 2 - 4 * sieveOmega - 2 * δ - 50 * ε →
      N ≤ C * x ^ (δ + 4 * ε) * R →
      R ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q →
      R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support,
        cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support,
        cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S,
        0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        stad_window (x ^ (-5 * ε) * Q / (x ^ ε * R * Q ^ 2 / M)) (x ^ δ) p.1 ∧
        stad_window (N / (x ^ (50 * ε) * (x ^ ε * R * Q ^ 2 / M) ^ 2)) (x ^ δ) p.2 ∧

        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ),
      (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S,
        ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
          η * (M * N) * (Real.log x) ^ (-A)
:= by

  classical
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTMpos : 0 < TM := hcM.trans_le hMT
  have hTNpos : 0 < TN := hcN.trans_le hNT
  have hεone : ε ≤ 1 := by
    have hεδ : ε < δ := hsmall.trans_le (div_le_self hδ.le (by norm_num))
    linarith only [hεδ, hworking, hω]
  obtain ⟨ψM, hψM, hsM, hMnonneg, hMmajor, hMderivatives⟩ := opening_majorant cM TM hcM hMT
  obtain ⟨ψN, hψN, hsN, hNnonneg, hNmajor, hNderivatives⟩ := opening_majorant cN TN hcN hNT
  choose CM hCM hCMbound using hMderivatives
  choose CN hCN hCNbound using hNderivatives
  let C₀ : ℝ := 4 * (C + TM + TN + 1)
  have hC₀four : 4 ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hCC₀ : C ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hTN₀ : 2 * TN ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hMinterval : cM / 2 ≤ 2 * TM := by linarith
  have hNinterval : cN / 2 ≤ 2 * TN := by linarith
  obtain ⟨Kband, Xband, hKband, hXband, hBandAt⟩ :=
    stad_opening_uniform_band hDeligne sieveOmega δ ε C₀ (cM / 2) (2 * TM) (cN / 2) (2 * TN)
      hω hδ hε hworking (by norm_num at ⊢; exact hsmall) hC₀ (by positivity) hMinterval
        (by positivity) hNinterval
      dβ Eβ CM CN (fun j => ⟨hCM j, hCN j⟩) ψM ψN hψM hψN hsM hsN
      (fun t => ⟨hMnonneg t, hNnonneg t⟩)
      (fun j t => ⟨by simpa only [Real.norm_eq_abs] using hCMbound j t,
        by simpa only [Real.norm_eq_abs] using hCNbound j t⟩)
  obtain ⟨Kα, Fα, hKα, hMomentAt⟩ := opening_moment dα Eα C TM hCpos.le hTMpos
  let D : ℝ := 2 * A + |Fα| + 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let k : ℕ := Nat.ceil ((1 + ((2 * dβ + 5 : ℕ) : ℝ) * 2 + 2) / ε)
  let Ltail : ℝ := max (CM 0) (CM (k + 2))
  have hLtail : 0 ≤ Ltail := (hCM 0).trans (le_max_left _ _)
  have hTailAt := (opening_padded_truncation dβ Eβ 2 C ε 1
    (by norm_num) hCpos.le hε (by norm_num)).2
      (cM / 2) (2 * TM) Ltail 0 (by positivity) hMinterval hLtail
  let Lzero : ℝ := max (CM 0) (max (CM 1) (CM 2))
  have hLzero : 0 ≤ Lzero := (hCM 0).trans (le_max_left _ _)
  have hZeroAt := opening_zero_mode dβ Eβ C TN (2 * TM) Lzero ε D
    hCpos hTNpos (by positivity) hLzero hε ψM (hψM.of_le (by simp))
    (hsM.trans (Set.Icc_subset_Icc_left (by linarith))) (by
      intro t
      refine ⟨(by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using
        (hCMbound 0 t).trans (le_max_left _ _)), ?_, ?_⟩
      · simpa only [iteratedDeriv_one, Real.norm_eq_abs] using
          (hCMbound 1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Real.norm_eq_abs] using
          (hCMbound 2 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDiagonalAt := mixedCorrelation_diagonal_paper_scale_uniform dβ sieveOmega δ ε C₀
    (2 * TM) C (CM 0) Eβ 0 D hω hδ hε hC₀ (by positivity) hCpos.le (hCM 0) hD.le
  let Bcount : ℝ := 2 + 4 / Real.log 2
  have hBcount : 0 < Bcount := by
    dsimp only [Bcount]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Koff : ℝ := 36 * Kband * Bcount ^ 2 * (2 * TN)
  have hKoff : 0 < Koff := by dsimp only [Koff]; positivity
  have hLogAbsorb (K E ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ E ≤ x ^ ρ := by
    clear * - hρ
    filter_upwards [((isLittleO_log_rpow_rpow_atTop E hρ).const_mul_left K).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 ρ)] using hx)
  have hmain : ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (M N R Q γ : ℝ), 0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      max (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε)
        (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
      γ ≤ 1 / 2 - 4 * sieveOmega - 2 * δ - 50 * ε →
      N ≤ C * x ^ (δ + 4 * ε) * R → R ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q → R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α β : ℕ →₀ ℂ),
      (∀ n ∈ α.support, cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      (∀ n ∈ β.support, cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ) →
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        stad_window (x ^ (-5 * ε) * Q / (x ^ ε * R * Q ^ 2 / M)) (x ^ δ) p.1 ∧
        stad_window (N / (x ^ (50 * ε) * (x ^ ε * R * Q ^ 2 / M) ^ 2)) (x ^ δ) p.2 ∧

        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ), (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
        η * (M * N) * (Real.log x) ^ (-A) := by
    filter_upwards [opening_scale_resources C₀ sieveOmega δ ε hC₀ hω hδ hε hworking
      (by norm_num at ⊢; exact hsmall),
      hMomentAt, hZeroAt, hDiagonalAt, hTailAt,
      hLogAbsorb Koff (4 + D) (3 * ε / 2) (by positivity),
      hLogAbsorb 1 D 1 zero_lt_one,
      Filter.eventually_ge_atTop Xband,
      Filter.eventually_ge_atTop (max (C₀ ^ 2) (max (2 * TN)
        (Real.exp (max 1 (26 * Kα / η ^ 2)))))]
      with x hscales hmomentAt hzeroAt hdiagonalAt htailAt hoffAbsorb htailAbsorb hxband hxlarge
    obtain ⟨hxexp, hxtwo, htarget, hscaleAt⟩ := hscales
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hxtwo
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
    have hC₀square : C₀ ^ 2 ≤ x := (le_max_left _ _).trans hxlarge
    have hTNx : 2 * TN ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxlarge)
    intro M N R Q γ hM hN hR hQ hMNlo hMNhi hNγ hγlo hγhi hNR hRhi hRQlo hRQhi
      α β hα hβ S hS a b₁ b₂ hprim
    have hMNlo₀ : x / C₀ ≤ M * N :=
      (div_le_div_of_nonneg_left hx0.le hCpos hCC₀).trans hMNlo
    have hMNhi₀ : M * N ≤ C₀ * x := hMNhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ hx0.le)
    have hNR₀ : N ≤ C₀ * x ^ (δ + 4 * ε) * R := hNR.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _)) hR.le)
    have hRhi₀ : R ≤ C₀ * x ^ (-2 * ε) * N := hRhi.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _)) hN.le)
    have hRQlo₀ : x ^ (1 / 2 - ε) ≤ C₀ * R * Q := hRQlo.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hR.le) hQ.le)
    have hRQhi₀ : R * Q ≤ C₀ * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _))
    obtain ⟨hNone, hNx, hMone, hMx, hRx, hQx, hMshort⟩ :=
      hscaleAt M N R Q γ hM hN hR hQ hMNlo₀ hMNhi₀ hNγ hγlo hγhi hNR₀ hRhi₀ hRQhi₀
    have hSsimple : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) := by
      intro p hp
      exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩
    have hScoprime : ∀ p ∈ S, Nat.Coprime p.1 p.2 :=
      fun p hp => Nat.coprime_of_squarefree_mul (hSsimple p hp).2.2
    have hβpos (n : ℕ) (hn : n ∈ β.support) : 0 < n := by
      exact_mod_cast (mul_pos hcN hN).trans_le (hβ n hn).1
    have hαpos (n : ℕ) (hn : n ∈ α.support) : 0 < n := by
      exact_mod_cast (mul_pos hcM hM).trans_le (hα n hn).1
    let NI : ℕ := ⌊TN * N⌋₊
    have hβsupport : β.support ⊆ Finset.Icc 1 NI := fun n hn =>
      Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor (hβ n hn).2.1⟩
    have hNI : (NI : ℝ) ≤ TN * N := Nat.floor_le (by positivity)
    have hNIx : (NI : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        (NI : ℝ) ≤ TN * N := hNI
        _ ≤ x * x := mul_le_mul (by linarith only [hTNx, hTNpos]) hNx hN.le hx0.le
        _ = x ^ 2 := (pow_two x).symm
    have hNIscale : (NI : ℝ) ≤ C₀ * N := hNI.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hTN₀, hTNpos]) hN.le)
    let sm : Finset ℕ := Finset.Icc 1 ⌊(2 * TM) * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    have hsm : α.support ⊆ sm := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨hαpos n hn, Nat.le_floor ?_⟩
      exact (hα n hn).2.1.trans (by nlinarith only [hTMpos, hM])
    have hw0 : ∀ n ∈ sm, 0 ≤ w n := fun n _ => hMnonneg _
    have hw1 : ∀ n ∈ α.support, 1 ≤ w n := by
      intro n hn
      exact hMmajor _ ⟨(le_div_iff₀ hM).mpr (hα n hn).1,
        (div_le_iff₀ hM).mpr (hα n hn).2.1⟩
    have hψNmajor : ∀ n ∈ β.support, 1 ≤ ψN ((n : ℝ) / N) := by
      intro n hn
      exact hNmajor _ ⟨(le_div_iff₀ hN).mpr (hβ n hn).1,
        (div_le_iff₀ hN).mpr (hβ n hn).2.1⟩
    have hαmoment := hmomentAt M hM hMx α (fun n hn =>
      ⟨hαpos n hn, (hα n hn).2.1, (hα n hn).2.2⟩)
    let H : ℕ → ℝ := fun g => x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    let HH := x ^ ε * R * Q ^ 2 / M
    have hHH : 0 < HH := by unfold HH; positivity
    let X := x ^ (-5 * ε) * Q / HH
    obtain ⟨u,hu₀⟩ := chooseWindow X (x ^ δ)

    let shells : ℕ → ℕ := fun g => if H g < 1 then 0 else Nat.log 2 ⌊H g⌋₊ + 1
    let J : ℕ → Finset ℤ := fun g =>
      (Finset.Ioo (-((2 : ℤ) ^ shells g)) ((2 : ℤ) ^ shells g)).erase 0

    have hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
        let g := Nat.gcd p₁.1 p₂.1
        0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g := by
      intro p₁ hp₁ p₂ hp₂ _ g
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hSsimple p₁ hp₁).1
      have hgq : g ∣ p₁.1 := Nat.gcd_dvd_left _ _
      obtain ⟨_, _, _, _, _, _, _, hw, _, _⟩ := hS p₁ hp₁
      have hs := hu₀ g _ (divideWindow hg hgq (by positivity) hw)
      exact ⟨hs.1,hs.2.1⟩

    let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G : Finset ℕ := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    let γβ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : ℕ → Finset ℤ := fun r =>
      ((γβ.support ×ˢ γβ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    let LI : ℕ := ⌊(2 * TN) * N / R⌋₊
    let Lall : Finset ℤ := (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0
    let bins : ℕ → Finset ℕ := fun g => (𝒜 g).image (fun t => Nat.log 2 t.2.1)
    let block : ℕ → ℤ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g ℓ i =>
      (𝒜 g).filter (fun t => ℓ ∈ L t.1 ∧ Nat.log 2 t.2.1 = i)
    have hfactor := mixedFourier_offDiagonal_gcd_shift_factorization
      sm w S β (fun _ => 0) a b₁ b₂ J u hSsimple hprim hu
    have hGdata (g : ℕ) (hg : g ∈ G) :
        0 < g ∧ Squarefree g ∧ (g : ℝ) ≤ 2 * Q ∧
        Nat.Coprime (a * b₁ * b₂) g ∧
        ∀ p ∈ g.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ) := by
      obtain ⟨p, hpΩ, hpg⟩ := Finset.mem_image.mp hg
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpΩ).1
      obtain ⟨hq, _, hsf, _, hqhi, _, _, _, _, hrough⟩ := hS p.1 hp₁
      have hgdvd : g ∣ p.1.1 := by
        rw [← hpg]
        exact Nat.gcd_dvd_left _ _
      have hgpos : 0 < g := by
        rw [← hpg]
        exact Nat.gcd_pos_of_pos_left _ hq
      have hgle : (g : ℝ) ≤ (p.1.1 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hq hgdvd
      refine ⟨hgpos, hsf.of_mul_left.squarefree_of_dvd hgdvd, hgle.trans hqhi,
        (hprim p.1 hp₁).of_dvd_right (dvd_mul_of_dvd_left hgdvd p.1.2), ?_⟩
      intro t ht
      exact hrough t (Nat.primeFactors_mono hgdvd hq.ne' ht)
    have hLall : ∀ r ∈ S.image Prod.snd, L r ⊆ Lall := by
      intro r hr ℓ hℓ
      have hℓne : ℓ ≠ 0 := (hfactor.2.1 r hr ℓ hℓ).1
      have hsupport0 : β.support ⊆ Finset.Icc 0 (0 + NI) := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨Nat.zero_le n, by simpa only [zero_add] using (Finset.mem_Icc.mp (hβsupport hn)).2⟩
      have hnat : ℓ.natAbs * r ≤ NI := hfactor.2.2.1 0 NI hsupport0 r hr ℓ hℓ
      have hRr : R ≤ (r : ℝ) := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨_, _, _, _, _, hrlow, _, _, _, _⟩ := hS p hp
        exact hrlow
      have hreal : (ℓ.natAbs : ℝ) * (r : ℝ) ≤ (NI : ℝ) := by exact_mod_cast hnat
      have hratio : (ℓ.natAbs : ℝ) ≤ (2 * TN) * N / R := by
        apply (le_div_iff₀ hR).2
        calc
          (ℓ.natAbs : ℝ) * R ≤ (ℓ.natAbs : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hRr (Nat.cast_nonneg _)
          _ ≤ (NI : ℝ) := hreal
          _ ≤ TN * N := hNI
          _ ≤ (2 * TN) * N :=
            mul_le_mul_of_nonneg_right (by linarith only [hTNpos]) hN.le
      have hℓLI : ℓ.natAbs ≤ LI := Nat.le_floor hratio
      have hℓabs : |ℓ| ≤ (LI : ℤ) := by
        have hh : (ℓ.natAbs : ℤ) ≤ (LI : ℤ) := by exact_mod_cast hℓLI
        simpa only [Int.natCast_natAbs] using hh
      exact Finset.mem_erase.mpr ⟨hℓne, Finset.mem_Icc.mpr (abs_le.mp hℓabs)⟩
    have hSelected (g : ℕ) (hg : g ∈ G) (hH : 1 ≤ H g)
        (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜 g) :
        X / ((g : ℝ) * x ^ δ) ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ X := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have hpg := (Finset.mem_filter.mp hp).2
      have hpΩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp hpΩ.1
      have hgpos := (hGdata g hg).1
      have hgq : g ∣ p.1.1 := by rw [← hpg]; exact Nat.gcd_dvd_left _ _
      obtain ⟨_, _, _, _, _, _, _, hw, _, _⟩ := hS p.1 hp₁
      exact (hu₀ g _ (divideWindow hgpos hgq (by positivity) hw)).2.2

    have hBins (g : ℕ) (hg : g ∈ G) :
        ((bins g).card : ℝ) ≤ Bcount * Real.log x := by
      have hgpos := (hGdata g hg).1
      have hQsquare : 2 * Q ≤ x ^ 2 :=
        (opening_frequency_cutoff_power_bounds x ε M R Q g hxtwo hεone hMone
          hR.le hQ.le hRx hQx hgpos).2
      have hsubset : bins g ⊆ Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, huPos, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t ht
        have hqPos : 0 < g * t.2.1 * t.2.2.1 := (hSsimple _ htS).1
        have huDvd : t.2.1 ∣ g * t.2.1 * t.2.2.1 :=
          dvd_mul_of_dvd_left (dvd_mul_left t.2.1 g) t.2.2.1
        have huUpper : (t.2.1 : ℝ) ≤ x ^ 2 := by
          calc
            (t.2.1 : ℝ) ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hqPos huDvd
            _ ≤ 2 * Q := by
              obtain ⟨_, _, _, _, hqhi, _, _, _, _, _⟩ := hS _ htS
              exact hqhi
            _ ≤ x ^ 2 := hQsquare
        simpa only [Nat.log2_eq_log_two] using
          (opening_selected_dyadic_log_budget x hx1 t.2.1 huPos huUpper).1
      have hcard : ((bins g).card : ℝ) ≤
          ((Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      have hbudget := (opening_selected_dyadic_log_budget x hx1 1 (by decide)
        (by simpa only [Nat.cast_one] using
          (show (1 : ℝ) ≤ x ^ 2 from by nlinarith only [hxtwo]))).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnonneg : 0 ≤ (2 / Real.log 2) * Real.log x := by positivity
      calc
        ((bins g).card : ℝ) ≤ 2 * Real.log x / Real.log 2 + 1 := hcard.trans hbudget
        _ = (2 / Real.log 2) * Real.log x + 1 := by ring
        _ ≤ (2 / Real.log 2) * Real.log x + Real.log x := add_le_add_right hlog1 _
        _ ≤ 2 * ((2 / Real.log 2) * Real.log x + Real.log x) := by
          linarith only [hnonneg, hlog0.le]
        _ = Bcount * Real.log x := by dsimp only [Bcount]; ring
    have hShells (g : ℕ) (hg : g ∈ G) : (shells g : ℝ) ≤ Bcount * Real.log x := by
      have hupper := (opening_frequency_cutoff_power_bounds x ε M R Q g
        hxtwo hεone hMone hR.le hQ.le
        hRx hQx (hGdata g hg).1).1
      have hupperReal : H g ≤ x ^ (4 : ℝ) := by
        simpa only [H, Real.rpow_ofNat] using hupper
      simpa only [shells, Bcount] using opening_padded_count x (H g) hxexp hupperReal
    let Ebase : ℝ := M * N ^ 2 / R * (Real.log x) ^ (-D)
    have hEbase : 0 ≤ Ebase := by dsimp only [Ebase]; positivity
    have hSwitch (q : ℕ) (hq : Nat.Coprime (a * b₁ * b₂) q)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        Nat.Coprime (a * b * b') q := by
      have ha : Nat.Coprime a q := hq.coprime_mul_right.coprime_mul_right
      have h₁ : Nat.Coprime b₁ q := hq.coprime_mul_right.coprime_mul_left
      have h₂ : Nat.Coprime b₂ q := hq.coprime_mul_left
      have hside (z : ℕ) (hz : z ∈ ({b₁, b₂} : Finset ℕ)) : Nat.Coprime z q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h₁
        · exact h₂
      exact (ha.mul_left (hside b hb)).mul_left (hside b' hb')
    have hOffDiagonalBound (c : ℕ × ℕ → ℂ)
        (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        ‖∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else
                    β n₁ * star (β n₂) *
                      ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                        mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                          ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)‖ ≤ Ebase := by
      clear htailAt hzeroAt hdiagonalAt hαmoment
      have hprimSides : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
        fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
      let F : ℕ → ℤ → Finset (ℕ × ℕ × ℕ × ℕ) → Finset ℤ → ℂ :=
        fun g ℓ B J' =>
          ∑ t ∈ B,
            c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
              ((M : ℂ) / ((t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℂ)) *
                ∑ n ∈ γβ.support.filter (fun n =>
                  Int.gcd n ((t.1 * g * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
                  Int.gcd (n + ℓ * (t.1 : ℤ)) ((g * t.2.2.2 : ℕ) : ℤ) = 1),
                  γβ n * star (γβ (n + ℓ * (t.1 : ℤ))) *
                    (sourceCompatibility t.1 g b b' ℓ n : ℂ) *
                      ∑ h ∈ J', sourcePhi ψM M
                        (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) h *
                          sourceTheta t.1 g t.2.1 t.2.2.1 t.2.2.2 a b b' ℓ n h
      let Jpos : ℕ → Finset ℤ := fun j =>
        Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))
      let Jneg : ℕ → Finset ℤ := fun j =>
        Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j))
      let Fband : ℕ → ℤ → ℕ → ℕ → Bool → ℂ := fun g ℓ i j side =>
        F g ℓ (block g ℓ i) (if side then Jneg j else Jpos j)
      have hPoint : ∀ g ∈ G, ∀ ℓ ∈ (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0,
          ∀ i ∈ bins g, ∀ j ∈ Finset.range (shells g), ∀ side : Bool,
            ‖Fband g ℓ i j side‖ ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) *
                x ^ (-3 * ε / 2) := by
        intro g hg ℓ hℓ i _hi j hj side
        have hgpos : 0 < g := (hGdata g hg).1
        by_cases hempty : block g ℓ i = ∅
        · simp only [Fband, F, hempty, Finset.sum_empty, norm_zero]
          positivity
        have hHone : 1 ≤ H g := by
          by_contra hbad
          have hsmallH : H g < 1 := lt_of_not_ge hbad
          simp [shells, hsmallH] at hj
        obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        let U : ℝ := (2 : ℝ) ^ i
        let V : ℝ := Q / ((g : ℝ) * U)
        have hBlockGpos : 0 < (g : ℝ) := by exact_mod_cast (hGdata g hg).1
        have hBlockHpos : 0 < H g := zero_lt_one.trans_le hHone
        have hBlockTwo : (2 : ℝ) ≤ C₀ := (by norm_num : (2 : ℝ) ≤ 4).trans hC₀four
        have hU : 0 < U := by dsimp only [U]; positivity
        have hTupleGeometry (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) :
            0 < U ∧ 0 < V ∧ U * V = Q / (g : ℝ) ∧
            U ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ 2 * U ∧
            V / 2 ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ 2 * V ∧
            x ^ (-δ - 5 * ε) * Q / ((g : ℝ) * HH) ≤ 2 * U ∧
            U ≤ x ^ (-5 * ε) * Q / HH ∧
            x ^ (5 * ε) * HH / (g : ℝ) ≤ V ∧
            V ≤ 2 * x ^ (δ + 5 * ε) * HH := by
          have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
          have htbin : Nat.log 2 t.2.1 = i := (Finset.mem_filter.mp ht).2.2
          obtain ⟨_, htu, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t htA
          have huLo : U ≤ (t.2.1 : ℝ) := by
            have hn : 2 ^ i ≤ t.2.1 := by
              simpa only [htbin] using Nat.pow_log_le_self 2 htu.ne'
            dsimp only [U]
            exact_mod_cast hn
          have huHi : (t.2.1 : ℝ) < 2 * U := by
            have hn : t.2.1 < 2 ^ (i + 1) := by
              simpa only [htbin] using
                Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) t.2.1
            have hr : (t.2.1 : ℝ) < (2 : ℝ) ^ (i + 1) := by exact_mod_cast hn
            simpa only [U, pow_succ, mul_comm] using hr
          obtain ⟨_, _, _, hqLo, hqHi, _, _, _, _, _⟩ := hS _ htS
          have hselection := hSelected g hg hHone t htA
          exact opening_one_bin_geometry x δ ε Q HH U g t.2.1 t.2.2.1
            hx1 hQ hHH hU (hGdata g hg).1 huLo huHi.le
            (by simpa only [Nat.cast_mul] using hqLo)
            (by simpa only [Nat.cast_mul] using hqHi) hselection.1 hselection.2
        obtain ⟨_, hV, hUV, _, _, _, _, hUloTwo, hUhiOne, hVloOne, hVhiTwo⟩ :=
          hTupleGeometry t₀ ht₀
        have hUlo : x ^ (-δ - 5 * ε) * Q / ((g : ℝ) * HH) ≤ C₀ * U :=
          hUloTwo.trans (mul_le_mul_of_nonneg_right hBlockTwo hU.le)
        have hUhi : U ≤ C₀ * x ^ (-5 * ε) * Q / HH := by
          apply hUhiOne.trans
          have hh := mul_le_mul_of_nonneg_right hC₀
            (show 0 ≤ x ^ (-5 * ε) * Q / HH from by positivity)
          simpa only [one_mul, mul_div_assoc, mul_assoc] using hh
        have hVlo : x ^ (5 * ε) * HH / (g : ℝ) ≤ C₀ * V :=
          hVloOne.trans (le_mul_of_one_le_left hV.le hC₀)
        have hVhi : V ≤ C₀ * x ^ (δ + 5 * ε) * HH :=
          hVhiTwo.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hBlockTwo (Real.rpow_nonneg hx0.le _))
            hHH.le)
        have hUVlo : Q / (g : ℝ) ≤ C₀ * U * V := by
          calc
            Q / (g : ℝ) = U * V := hUV.symm
            _ ≤ C₀ * (U * V) := le_mul_of_one_le_left (mul_nonneg hU.le hV.le) hC₀
            _ = C₀ * U * V := by ring
        have hUVhi : U * V ≤ C₀ * Q / (g : ℝ) := by
          rw [hUV]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hQ.le hC₀)
            hBlockGpos.le
        have hFamily : ∀ t ∈ block g ℓ i,
            0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
            R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
            U / C₀ ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ C₀ * U ∧
            V / C₀ ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ C₀ * V ∧
            Q / (C₀ * (g : ℝ)) ≤ (t.2.2.2 : ℝ) ∧
            (t.2.2.2 : ℝ) ≤ C₀ * Q / (g : ℝ) ∧
            Q ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) ∧
            Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧
            stad_window (N / (x ^ (50 * ε) * HH ^ 2)) (x ^ δ) t.1 ∧

            Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
            Nat.Coprime (a * b * b') (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) := by
          intro t ht
          have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
          obtain ⟨hrt, htu, htv, htq, htS₁, htS₂, _, _, hsf, hprimitive⟩ :=
            (hfactor.1 g hg).2 t htA
          obtain ⟨_, _, _, hq₁lo, _, hrlo, hrhi, _, hdense, _⟩ := hS _ htS₁
          obtain ⟨_, _, _, hq₂lo, hq₂hi, _, _, _, _, _⟩ := hS _ htS₂
          obtain ⟨_, _, _, huLo, huHi, hvLo, hvHi, _, _, _, _⟩ := hTupleGeometry t ht
          have hq₂lower : Q / (g : ℝ) ≤ (t.2.2.2 : ℝ) := by
            apply (div_le_iff₀ hBlockGpos).2
            simpa only [Nat.cast_mul, mul_comm] using hq₂lo
          have hq₂upper : (t.2.2.2 : ℝ) ≤ 2 * Q / (g : ℝ) := by
            apply (le_div_iff₀ hBlockGpos).2
            simpa only [Nat.cast_mul, mul_comm] using hq₂hi
          refine ⟨hrt, htu, htv, htq, hrlo, hrhi,
            (div_le_self hU.le hC₀).trans huLo,
            huHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hU.le),
            (div_le_div_of_nonneg_left hV.le (by norm_num : (0 : ℝ) < 2)
              hBlockTwo).trans hvLo,
            hvHi.trans (mul_le_mul_of_nonneg_right hBlockTwo hV.le), ?_, ?_,
            hq₁lo, hq₂lo, hdense, hsf, hSwitch _ hprimitive.symm b hb b' hb'⟩
          · apply le_trans _ hq₂lower
            exact div_le_div_of_nonneg_left hQ.le hBlockGpos
              (le_mul_of_one_le_left hBlockGpos.le hC₀)
          · exact hq₂upper.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBlockTwo hQ.le) hBlockGpos.le)
        have hPhase : ∀ t ∈ block g ℓ i,
            ‖c (g * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
            ‖c (g * t.2.2.2, t.1)‖ ≤ 1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, hp₂, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          exact ⟨hc _ hp₁, hc _ hp₂⟩
        have hℓne : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
        have hℓLI : |(ℓ : ℝ)| ≤ (LI : ℝ) := by
          apply abs_le.mpr
          exact ⟨by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2).1,
            by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2).2⟩
        have hℓbound : |(ℓ : ℝ)| ≤ C₀ * N / R := by
          calc
            |(ℓ : ℝ)| ≤ (LI : ℝ) := hℓLI
            _ ≤ (2 * TN) * N / R := Nat.floor_le (by positivity)
            _ ≤ C₀ * N / R := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hTN₀ hN.le) hR.le
        have hjShell : j ∈ Finset.range (Nat.log 2 ⌊H g⌋₊ + 1) := by
          simpa only [shells, ite_eq_right (not_lt_of_ge hHone)] using hj
        have hShellWindow : 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H g :=
          (padded_dyadic_cutoff_bounds (H g) hHone).2.2.2.2.2.2 j hjShell
        let Hstar : ℝ := if side then -((2 : ℝ) ^ j) else (2 : ℝ) ^ j
        have hstarabs : |Hstar| = (2 : ℝ) ^ j := by
          cases side <;> simp [Hstar, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) j)]
        have hstarne : Hstar ≠ 0 := by
          have hpositive : 0 < (2 : ℝ) ^ j := by positivity
          intro hz
          rw [hz, abs_zero] at hstarabs
          exact hpositive.ne hstarabs
        have hstarlo : 1 ≤ C₀ * |Hstar| := by
          rw [hstarabs]
          exact hShellWindow.1.trans
            (le_mul_of_one_le_left (zero_le_one.trans hShellWindow.1) hC₀)
        have hstarhi : |Hstar| ≤ C₀ * H g := by
          rw [hstarabs]
          exact hShellWindow.2.trans
            (le_mul_of_one_le_left (zero_le_one.trans hHone) hC₀)
        have hJstar :
            ((Finset.Icc (-((⌊2 * |Hstar|⌋₊ : ℕ) : ℤ))
              ((⌊2 * |Hstar|⌋₊ : ℕ) : ℤ)).filter
                (fun h : ℤ => 1 ≤ (h : ℝ) / Hstar ∧ (h : ℝ) / Hstar < 2)) =
              (if side then Jneg j else Jpos j) := by
          cases side with
          | false => simpa [Hstar, Jpos] using (signed_dyadic_profile_window j).1
          | true => simpa [Hstar, Jneg, abs_neg] using (signed_dyadic_profile_window j).2
        have hβBand : ∀ n ∈ β.support,
            0 < n ∧ (n : ℝ) ≤ (2 * TN) * N ∧
            ‖β n‖ ≤ C₀ * (n.divisors.card : ℝ) ^ dβ * (Real.log x) ^ Eβ ∧
            1 ≤ ψN ((n : ℝ) / N) := by
          intro n hn
          refine ⟨hβpos n hn, (hβ n hn).2.1.trans ?_,
            (hβ n hn).2.2.trans ?_, hψNmajor n hn⟩
          · exact mul_le_mul_of_nonneg_right (by linarith only [hTNpos]) hN.le
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCC₀ (pow_nonneg (Nat.cast_nonneg _) _))
              (Real.rpow_nonneg hlog0.le _)
        have hgQ : (g : ℝ) ≤ C₀ * Q :=
          (hGdata g hg).2.2.1.trans
            (mul_le_mul_of_nonneg_right (by linarith only [hC₀four]) hQ.le)
        have hgs : HH / (g:ℝ) = H g := by dsimp [HH,H]; ring
        have hgHH := (one_le_div hBlockGpos).mp (hgs.symm ▸ hHone : 1 ≤ HH / (g:ℝ))
        have hraw := hBandAt x hxband g hgpos (hGdata g hg).2.1
          a b b' (hSwitch _ (hGdata g hg).2.2.2.1 b hb b' hb')
          ℓ M N R Q U V HH Hstar γ hM hN hR hQ hU hV
          hMNlo₀ hMNhi₀ hNγ hγlo hγhi hNR₀ hRhi₀ hRQlo₀ hRQhi₀ hNx
          rfl hgHH hUlo hUhi hVlo hVhi hUVlo hUVhi hgQ
          (hGdata g hg).2.2.2.2 hℓne hℓbound hstarne hstarlo (by rw [hgs]; exact hstarhi)
          β hβBand c (block g ℓ i) hFamily hPhase
        dsimp only at hraw
        rw [hJstar] at hraw
        dsimp only [Fband, F]
        exact (norm_sum_le _ _).trans hraw
      have htwoQ : 2 * Q ≤ x ^ 2 := by
        calc
          2 * Q ≤ 2 * x := mul_le_mul_of_nonneg_left hQx (by norm_num)
          _ ≤ x * x := mul_le_mul_of_nonneg_right hxtwo hx0.le
          _ = x ^ 2 := (pow_two x).symm
      have hQI : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by positivity : 0 ≤ 2 * Q)).trans htwoQ
      have hGI : ∀ g ∈ G, 0 < g ∧ g ≤ ⌊2 * Q⌋₊ :=
        fun g hg => ⟨(hGdata g hg).1, Nat.le_floor (hGdata g hg).2.2.1⟩
      have hLI : (LI : ℝ) ≤ (2 * TN) * N / R := Nat.floor_le (by positivity)
      have hsum := opening_summed_bands x ε Kband Bcount (2 * TN) M N R
        hxexp hKband.le hBcount.le (by positivity) hM.le hN.le hR
        G ⌊2 * Q⌋₊ LI bins shells Fband hGI hQI hLI hBins hShells hPoint
      have hsplit := opening_off_diagonal_split (cM / 2) (2 * TM) M
        (by positivity) hMinterval hM ψM hsM S β c a b b' shells u
        hSsimple hprimSides hu Lall hLall
      have hLogProduct :
          (Real.log x) ^ (4 + D) * (Real.log x) ^ (-D) = (Real.log x) ^ 4 := by
        rw [← Real.rpow_add hlog0, show (4 + D) + (-D) = (4 : ℝ) by ring]
        norm_num
      have hXProduct : x ^ (3 * ε / 2) * x ^ (-3 * ε / 2) = 1 := by
        rw [← Real.rpow_add hx0, show 3 * ε / 2 + (-3 * ε / 2) = 0 by ring,
          Real.rpow_zero]
      have hOffScalar :
          Koff * (Real.log x) ^ 4 * x ^ (-3 * ε / 2) ≤ (Real.log x) ^ (-D) := by
        calc
          _ = (Koff * (Real.log x) ^ (4 + D)) *
              ((Real.log x) ^ (-D) * x ^ (-3 * ε / 2)) := by
            calc
              _ = Koff * ((Real.log x) ^ (4 + D) * (Real.log x) ^ (-D)) *
                  x ^ (-3 * ε / 2) := by rw [hLogProduct]
              _ = _ := by ring
          _ ≤ x ^ (3 * ε / 2) *
              ((Real.log x) ^ (-D) * x ^ (-3 * ε / 2)) :=
            mul_le_mul_of_nonneg_right hoffAbsorb (by positivity)
          _ = (Real.log x) ^ (-D) := by
            calc
              _ = (Real.log x) ^ (-D) *
                  (x ^ (3 * ε / 2) * x ^ (-3 * ε / 2)) := by ring
              _ = _ := by rw [hXProduct, mul_one]
      calc
        _ ≤ ∑ g ∈ G, ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ j ∈ Finset.range (shells g),
            (‖F g ℓ (block g ℓ i) (Jpos j)‖ +
              ‖F g ℓ (block g ℓ i) (Jneg j)‖) := hsplit
        _ ≤ 36 * Kband * Bcount ^ 2 * (2 * TN) * (M * N ^ 2 / R) *
            (Real.log x) ^ 4 * x ^ (-3 * ε / 2) := by
          simpa only [Fband, Bool.false_eq_true, ↓reduceIte] using hsum
        _ = (M * N ^ 2 / R) *
            (Koff * (Real.log x) ^ 4 * x ^ (-3 * ε / 2)) := by
          dsimp only [Koff]
          ring
        _ ≤ (M * N ^ 2 / R) * (Real.log x) ^ (-D) :=
          mul_le_mul_of_nonneg_left hOffScalar (by positivity)
        _ = Ebase := rfl
    clear hBandAt hfactor hSelected hGdata hLall hBins hShells hu hu₀  hψNmajor
    have hbaseOne : 1 ≤ M * N ^ 2 / R := by
      have hRsmall : R ≤ C₀ * N := hRhi₀.trans (by
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx1
          (show -2 * ε ≤ 0 by linarith only [hε])
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC₀pos.le) hN.le)
      have hMNbig : C₀ ≤ M * N := by
        calc
          C₀ = C₀ ^ 2 / C₀ := by field_simp
          _ ≤ x / C₀ := div_le_div_of_nonneg_right hC₀square hC₀pos.le
          _ ≤ M * N := hMNlo₀
      apply (le_div_iff₀ hR).mpr
      calc
        1 * R = R := one_mul R
        _ ≤ C₀ * N := hRsmall
        _ ≤ (M * N) * N := mul_le_mul_of_nonneg_right hMNbig hN.le
        _ = M * N ^ 2 := by ring
    have hTailSmall : x ^ (-1 : ℝ) ≤ Ebase := by
      have hlogpower : (Real.log x) ^ D ≤ x := by
        simpa only [one_mul, Real.rpow_one] using htailAbsorb
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hlog0 D) hlogpower
      calc
        x ^ (-1 : ℝ) ≤ (Real.log x) ^ (-D) := by
          simpa only [Real.rpow_neg_one, Real.rpow_neg hlog0.le] using hinv
        _ ≤ M * N ^ 2 / R * (Real.log x) ^ (-D) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hlog0.le _) hbaseOne
    have hRlower : x ^ (-δ - 4 * ε) * N / C₀ ≤ R := by
      calc
        x ^ (-δ - 4 * ε) * N / C₀ = N / (C₀ * x ^ (δ + 4 * ε)) := by
          rw [show -δ - 4 * ε = -(δ + 4 * ε) by ring, Real.rpow_neg hx0.le]
          ring_nf
        _ ≤ R := (div_le_iff₀ (mul_pos hC₀pos (Real.rpow_pos_of_pos hx0 _))).mpr
          (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hNR₀)
    have hScales : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (p.1 : ℝ) ≤ x ^ (2 : ℝ) ∧ (p.2 : ℝ) ≤ x ^ (2 : ℝ) := by
      intro p hp
      obtain ⟨hq, hr, _, hqlo, hqhi, hrlo, hrhi, _, _, _⟩ := hS p hp
      have hQ2 : 2 * Q ≤ x ^ 2 := by nlinarith only [hQx, hxtwo]
      have hR2 : 2 * R ≤ x ^ 2 := by nlinarith only [hRx, hxtwo]
      exact ⟨hq, hr, hScoprime p hp, hqlo, hqhi, hrlo, hrhi,
        by simpa only [Real.rpow_two] using hqhi.trans hQ2,
        by simpa only [Real.rpow_two] using hrhi.trans hR2⟩
    have hEnergy : ∀ c : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖c p‖ = 1) →
        dispersionEnergy sm w S β c a b₁ b₂ ≤ 13 * Ebase := by
      intro c hc
      have hc' : ∀ p ∈ S, ‖c p‖ ≤ 1 := fun p hp => (hc p hp).le
      let Dcorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n ∈ β.support, β n * star (β n) *
                  (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ)
      let Ocorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
      apply opening_four_energy sm w S β c a b₁ b₂ Ebase Dcorr Ocorr
      · intro b hb b' hb'
        have hprimitive : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
          fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
        have htail := htailAt S β c NI M Q R hM hQ hR hβsupport hNIx
          (fun n hn => (hβ n hn).2.2) hc' hScales a b b' hprimitive ψM hψM hsM
          (by
            intro t
            simp only [Real.rpow_zero, mul_one]
            exact ⟨by simpa only [iteratedDeriv_zero] using
              (hCMbound 0 t).trans (le_max_left _ _),
              (hCMbound (k + 2) t).trans (le_max_right _ _)⟩) hMshort
        let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
          if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b b' n₁ n₂ : ℂ)
          else mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂ 0 +
            ∑ h ∈ J (Nat.gcd q₁ q₂),
              mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂
                ((h : ZMod (r * Nat.lcm q₁ q₂)).val)
        have htail' :
            ‖mixedCorrelation sm w S β c a b b' -
                (∑ r ∈ S.image Prod.snd,
                  ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                    ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                      c p₁ * star (c p₂) *
                        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                          β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂)‖ ≤ x ^ (-1 : ℝ) := by
          clear * - htail
          simpa only [opening_padded_window, V, J, shells, H, sm, w] using htail
        have hidentity := opening_truncated_identity sm w S β c a b b' J
        change
          (∑ r ∈ S.image Prod.snd,
            ∑ p₁ ∈ S.filter (fun p => p.2 = r),
              ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                c p₁ * star (c p₂) *
                  ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                    β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂) =
            Dcorr b b' + offDiagonalZeroMode sm w S β c a b b' + Ocorr b b' at hidentity
        rw [hidentity] at htail'
        refine ⟨htail'.trans hTailSmall, ?_, hOffDiagonalBound c hc' b hb b' hb'⟩
        have hdiag := hdiagonalAt γ M Q R NI hγlo hγhi hM hQ hR
          (by simpa only [← hNγ] using hMNlo₀)
          (by simpa only [← hNγ] using hMNhi₀)
          (by simpa only [← hNγ] using hRlower)
          (by simpa only [← hNγ] using hRhi₀) hRQhi₀
          (by simpa only [← hNγ] using hNIscale) S β c hβsupport
          (fun n hn => (hβ n hn).2.2) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi⟩)
          a b b' ψM (by
            intro t
            simpa only [Real.rpow_zero, mul_one, iteratedDeriv_zero, Real.norm_eq_abs]
              using hCMbound 0 t)
        calc
          ‖Dcorr b b'‖ ≤
              ∑ r ∈ S.image Prod.snd,
                ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                  ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                    ‖c p₁ * star (c p₂) *
                      (∑ n ∈ β.support, β n * star (β n) *
                        (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ))‖ := by
            dsimp only [Dcorr]
            apply norm_sum_le_of_le
            intro r _
            apply norm_sum_le_of_le
            intro p₁ _
            exact norm_sum_le _ _
          _ ≤ Ebase := by simpa only [← hNγ, sm, w, Ebase] using hdiag
      · have hz := hzeroAt M N R Q hM hN hR hQ hMone hNx hQx hRhi
          sm S β c a b₁ b₂
          (fun n hn => ⟨hβpos n hn, (hβ n hn).2.1, (hβ n hn).2.2⟩) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, _, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hrlo, hrhi, hqhi⟩)
          hprim (fun p hp => (hS p hp).2.2.2.2.2.2.2.2.2)
        exact hz
    clear hOffDiagonalBound htailAt hzeroAt hdiagonalAt
    have hCauchy := opening_final_cauchy α β S sm w a b₁ b₂ R (13 * Ebase) hR
      (mul_nonneg (by norm_num) hEbase)
      (fun p hp => by
        obtain ⟨hq, hr, _, _, _, _, hrhi, _, _, _⟩ := hS p hp
        exact ⟨hq, hr, hrhi⟩) hprim hsm hw0 hw1 hEnergy
    refine opening_cauchy_logarithmic_absorption
      hM hN hR hKα hη hlog1
      ((le_max_right _ _).trans ((le_max_right _ _).trans hxlarge))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hαmoment ?_
    simpa only [Ebase, D] using hCauchy
  obtain ⟨X₀, hX₀⟩ := hmain.exists_forall_of_atTop
  refine ⟨max (Real.exp 1) X₀, le_max_left _ _, ?_⟩
  intro x hx
  exact hX₀ x ((le_max_right _ _).trans hx)

end PrimeGap186

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

def fixedWindow (T Y : ℝ) (W : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ r : ℕ, r ∣ n ∧ T/Y ≤ (r:ℝ) ∧ (r:ℝ) ≤ T ∧ W n r

def moved (W : ℕ → ℕ → Prop) (n r : ℕ) (Z : ℝ) : Prop :=
  ∃ r₀ g : ℕ, r = r₀*g ∧ (g:ℝ) ≤ Z ∧ W n r₀

def guards (x N δ ε : ℝ) (n r : ℕ) : Prop :=
  stad_window (N⁻¹ * x^(1-12*ε) / (n:ℝ)) (x^δ) (n/r) ∧
  stad_window ((r:ℝ)^2 * N⁻¹ * x^(2-104*ε) / (n:ℝ)^4) (x^δ) r
theorem stadFactor
    (Y Z : Set.Ici (1 : ℝ)) (W : ℕ → ℕ → Prop)
    (B n : ℕ) (T : ℝ) (hT : 1 ≤ T) (_hTn : T ≤ (n : ℝ))
    (hn : Squarefree n) (hdense : fixedWindow T Y W n)
    (hsmall : (smallPrimePart B n : ℝ) ≤ (Z : ℝ)) :
    ∃ q r : ℕ, n = q * r ∧ 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧
      T / (Y : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ T * (Z : ℝ) ∧
      (∀ p ∈ q.primeFactors, B < p) ∧ moved W n r Z := by
  classical
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨r₀, ⟨q₀, hprod⟩, hrlo, hrhi, hw⟩ := hdense
  have hprod₀ : n = q₀ * r₀ := hprod.trans (Nat.mul_comm ..)
  have hq₀pos : 0 < q₀ := Nat.pos_of_ne_zero (fun hz => hn.ne_zero (by simp [hprod₀,hz]))
  have hr₀pos : 0 < r₀ := Nat.pos_of_ne_zero (fun hz => hn.ne_zero (by simp [hprod₀,hz]))
  have hq₀dvd : q₀ ∣ n := ⟨r₀, hprod₀⟩
  have hq₀sf : Squarefree q₀ := hn.squarefree_of_dvd hq₀dvd
  let s := smallPrimePart B n
  let g := q₀.gcd s
  let q := q₀ / g
  let r := r₀ * g
  have hspos : 0 < s :=
    Finset.prod_pos fun p hp =>
      Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left s hq₀pos
  have hqpos : 0 < q := Nat.div_gcd_pos_of_pos_left s hq₀pos
  have hrpos : 0 < r := Nat.mul_pos hr₀pos hgpos
  have hqg : q * g = q₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left q₀ s)
  have hprod : n = q * r := by
    calc
      n = q₀ * r₀ := hprod₀
      _ = (q * g) * r₀ := by rw [hqg]
      _ = q * r := by dsimp only [r]; ac_rfl
  have hsFactors : s.primeFactors = n.primeFactors.filter (fun p => p ≤ B) :=
    Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqFactors : q.primeFactors = q₀.primeFactors \ s.primeFactors :=
    Nat.primeFactors_div_gcd hq₀sf hspos.ne'
  have hrough : ∀ p ∈ q.primeFactors, B < p := by
    intro p hp
    rw [hqFactors] at hp
    obtain ⟨hpq₀, hpnotS⟩ := Finset.mem_sdiff.mp hp
    have hpn : p ∈ n.primeFactors :=
      Nat.primeFactors_mono hq₀dvd hn.ne_zero hpq₀
    by_contra hnot
    exact hpnotS (by
      rw [hsFactors]
      exact Finset.mem_filter.mpr ⟨hpn, Nat.le_of_not_gt hnot⟩)
  have hgOne : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
  have hgSmall : (g : ℝ) ≤ (Z : ℝ) := by
    exact (show (g : ℝ) ≤ (s : ℝ) by exact_mod_cast Nat.gcd_le_right q₀ hspos).trans
      hsmall

  have hrLower : T / (Y : ℝ) ≤ (r : ℝ) := by
    calc
      T / (Y : ℝ) ≤ (r₀ : ℝ) := hrlo
      _ ≤ (r₀ : ℝ) * (g : ℝ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hgOne (Nat.cast_nonneg r₀)
      _ = (r : ℝ) := by simp only [r, Nat.cast_mul]
  have hrUpper : (r : ℝ) ≤ T * (Z : ℝ) := by
    calc
      (r : ℝ) = (r₀ : ℝ) * (g : ℝ) := by simp only [r, Nat.cast_mul]
      _ ≤ T * (g : ℝ) := mul_le_mul_of_nonneg_right hrhi (Nat.cast_nonneg g)
      _ ≤ T * (Z : ℝ) := mul_le_mul_of_nonneg_left hgSmall hTpos.le
  refine ⟨q, r, hprod, hqpos, hrpos,
    Nat.coprime_of_squarefree_mul (hprod ▸ hn), hrLower, hrUpper, hrough, r₀,g,rfl,hgSmall,hw⟩

theorem stadSelect
    (Y Z : Set.Ici (1 : ℝ)) (W : ℕ → ℕ → Prop)
    (B : ℕ) (T : ℝ) (hT : 1 ≤ T) (E : Finset ℕ)
    (hE : ∀ n ∈ E, Squarefree n ∧ T ≤ (n : ℝ) ∧
      fixedWindow T Y W n ∧
      (smallPrimePart B n : ℝ) ≤ (Z : ℝ)) :
    ∃ S : Finset (ℕ × ℕ),
      (∀ F : ℕ → ℝ, (∑ n ∈ E, F n) = ∑ p ∈ S, F (p.1 * p.2)) ∧
      Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) S ∧
      ∀ p ∈ S, p.1 * p.2 ∈ E ∧ 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧
        (∀ t ∈ p.1.primeFactors, B < t) ∧ moved W (p.1*p.2) p.2 Z := by
  classical
  have hex : ∀ n : ℕ, ∃ q r : ℕ, n ∈ E → n = q * r ∧
      0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧
      T / (Y : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ T * (Z : ℝ) ∧
      (∀ p ∈ q.primeFactors, B < p) ∧ moved W n r Z := by
    intro n
    by_cases hn : n ∈ E
    · obtain ⟨hnSq, hTn, hdn, hsmall⟩ := hE n hn
      obtain ⟨q, r, hqr⟩ :=
        stadFactor Y Z W B n T hT hTn hnSq hdn hsmall
      exact ⟨q, r, fun _ => hqr⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose q r hqr using hex
  let pick : ℕ → ℕ × ℕ := fun n => (q n, r n)
  have hinj : Set.InjOn pick E := by
    intro n hn m hm hnm
    exact (hqr n hn).1.trans
      ((congrArg (fun p : ℕ × ℕ => p.1 * p.2) hnm).trans (hqr m hm).1.symm)
  refine ⟨E.image pick, ?_, ?_, ?_⟩
  · intro F
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    exact congrArg F (hqr n hn).1
  · intro p hp p' hp' heq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp'
    exact congrArg pick ((hqr n hn).1.trans (heq.trans (hqr m hm).1.symm))
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_,?_⟩
    · simpa only [pick, ← (hqr n hn).1] using hn
    · simpa only [pick, ← (hqr n hn).1] using (hqr n hn).2

private theorem changeWindow {n : ℕ} {U V Y Z : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hy : 0 < Y) (hz : 0 < Z) (w : stad_window U Y n)
    (h : Real.log U ≤ Real.log V) (h' : Real.log V - Real.log Z ≤ Real.log U - Real.log Y) :
    stad_window V Z n := by
  obtain ⟨d,hp,hd,hl,hr⟩ := w
  refine ⟨d,hp,hd,le_trans ?_ hl,hr.trans ((Real.log_le_log_iff hu hv).mp h)⟩
  apply (Real.log_le_log_iff (div_pos hv hz) (div_pos hu hy)).mp
  rw [Real.log_div hv.ne' hz.ne',Real.log_div hu.ne' hy.ne']
  exact h'

theorem moved_pair {x C M N R Q δ ε δ₀ Z : ℝ} {q r : ℕ}
    (hx : 1 ≤ x) (hc : 1 ≤ C) (hcx : C ≤ x^ε) (htwo : 2 ≤ x^ε)
    (hslack : δ + 70 * ε ≤ δ₀)
    (hm : 0 < M) (hn : 0 < N) (hlo : x / C ≤ M * N) (hhi : M * N ≤ C * x)
    (hr : 0 < R) (hq : 0 < Q)
    (hqr : Q ≤ (q:ℝ)) (hqq : (q:ℝ) ≤ 2*Q)
    (hrr : R ≤ (r:ℝ)) (hrs : (r:ℝ) ≤ 2*R)
    (hz : Z ≤ x^ε) (hs : moved (guards x N δ ε) (q*r) r Z) :
    stad_window (x ^ (-5 * ε) * Q / (x ^ ε * R * Q ^ 2 / M)) (x ^ δ₀) q ∧
    stad_window (N / (x ^ (50 * ε) * (x ^ ε * R * Q ^ 2 / M) ^ 2)) (x ^ δ₀) r := by
  obtain ⟨s,g,hs,hg,hu,hd⟩ := hs
  have hsp : 0 < s := Nat.pos_of_mul_pos_right (hs ▸ (Nat.cast_pos.mp (hr.trans_le hrr)) : 0 < s*g)
  have hgp : 0 < g := Nat.pos_of_mul_pos_left (hs ▸ (Nat.cast_pos.mp (hr.trans_le hrr)) : 0 < s*g)
  have hsr : 0 < (s:ℝ) := Nat.cast_pos.mpr hsp
  have hgr : 0 < (g:ℝ) := Nat.cast_pos.mpr hgp
  have hsr' : (r:ℝ) = (s:ℝ)*(g:ℝ) := by rw [hs,Nat.cast_mul]
  have hqg : (q*r)/s = q*g := by
    rw [hs,show q*(s*g) = (q*g)*s by ring,Nat.mul_div_cancel _ hsp]
  rw [hqg] at hu
  have hx0 := zero_lt_one.trans_le hx
  have hc0 := zero_lt_one.trans_le hc
  have hxε := Real.rpow_pos_of_pos hx0 ε
  have hq0 := hq.trans_le hqr
  have hr0 := hr.trans_le hrr
  have hu' := divideWindow hgp (dvd_mul_left g q) (Real.rpow_pos_of_pos hx0 δ) hu
  rw [Nat.mul_div_cancel _ hgp] at hu'
  have hd' : stad_window ((s:ℝ)^2 * N⁻¹ * x^(2-104*ε) / ((q*r:ℕ):ℝ)^4) (x^δ) r := by
    obtain ⟨d,hp,hd,he⟩ := hd
    exact ⟨d,hp,hd.trans (show s ∣ r from ⟨g,hs⟩),he⟩
  have hl1 := Real.log_le_log (div_pos hx0 hc0) hlo
  have hl2 := Real.log_le_log (mul_pos hm hn) hhi
  have hc' := Real.log_le_log hc0 hcx
  have h2 := Real.log_le_log (show (0:ℝ)<2 by norm_num) htwo
  have hg' := Real.log_le_log hgr (hg.trans hz)
  have hg1 := Real.log_nonneg (show (1:ℝ) ≤ g by exact_mod_cast hgp)
  have hqa := Real.log_le_log hq hqr
  have hqb := Real.log_le_log hq0 hqq
  have hra := Real.log_le_log hr hrr
  have hrb := Real.log_le_log hr0 hrs
  rw [hsr'] at hra hrb
  have hsl := mul_le_mul_of_nonneg_right hslack (Real.log_nonneg hx)
  have h2' := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  simp only [Real.log_div hx0.ne' hc0.ne', Real.log_mul hm.ne' hn.ne', Real.log_mul hc0.ne' hx0.ne',
    Real.log_rpow hx0, Real.log_mul hsr.ne' hgr.ne',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hq.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne']
    at hl1 hl2 hc' h2 hg' hqb hra hrb
  have hd0 : 0 < ((q*r : ℕ):ℝ) := by rw [Nat.cast_mul]; exact mul_pos hq0 hr0
  constructor
  · apply changeWindow (by positivity) (by positivity) (by positivity) (by positivity) hu'
    all_goals simp (disch := positivity) only [Nat.cast_mul, hsr', Real.log_div, Real.log_mul, Real.log_inv,
      Real.log_pow, Real.log_rpow, Nat.cast_ofNat]
    all_goals linarith only [hl1,hl2,hc',h2,hg',hg1,hqa,hqb,hra,hrb,hsl,h2']
  · apply changeWindow (by positivity) (by positivity) (by positivity) (by positivity) hd'
    all_goals simp (disch := positivity) only [Nat.cast_mul, hsr', Real.log_div, Real.log_mul, Real.log_inv,
      Real.log_pow, Real.log_rpow, Nat.cast_ofNat]
    all_goals linarith only [hl1,hl2,hc',h2,hg',hg1,hqa,hqb,hra,hrb,hsl,h2']

end PrimeGap186

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
section
open scoped ContDiff

open scoped Classical in
theorem stad_global
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega ε δ₀ : ℝ) (hω : 0 < sieveOmega) (hε : 0 < ε) (hδ₀ : 0 < δ₀)
    (hwork : 72 * sieveOmega + 24 * δ₀ < 1) (hsmall : ε < δ₀ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    {ι : Type*} (M N : ℝ → ι → ℝ) (α β : ℝ → ι → ℕ →₀ ℂ)
    (c C W X₀ : ℝ) (k s : ℕ)
    (hc : 0 < c) (hCscale : 1 ≤ C) (hW : 0 ≤ W) (hX₀ : Real.exp 1 ≤ X₀)
    (hscale : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 2 - 1 / 4 : ℝ) ≤ N x i ∧ N x i ≤ x ^ (1 / 2 : ℝ))
    (hsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      (∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i) ∧
      (∀ n ∈ (β x i).support,
        c * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N x i))
    (hcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k ∧
      ‖β x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k)
    (hSW : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X₀ ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i /
              (Real.log x) ^ A) :
    ∀ A : ℝ, 0 < A →
      ∃ K X : ℝ, 0 < K ∧ X₀ ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ i : ι, ∀ δ : ℝ, 0 < δ →
        δ + 70*ε ≤ δ₀ →
        max (1 / 4 + 12*sieveOmega + 4*δ₀ + 100*ε)
          (32*sieveOmega + 10*δ₀ + 400*ε) ≤ Real.log (N x i) / Real.log x →
        Real.log (N x i) / Real.log x ≤ 1/2 - 4*sieveOmega - 2*δ₀ - 50*ε →

        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
          (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
              q ∣ (∏ p ∈ I, p) ∧
                fixedWindow (x ^ (-5 * ε) * N x i) (max 1 (x ^ (δ+ε))) (guards x (N x i) δ ε) q),
            ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) q a‖) ≤
              K * x / (Real.log x) ^ A := by
  classical
  have hdyadic_bin_count (x θ : ℝ) (Q : ℕ) (hx : Real.exp 1 ≤ x)
      (hθ : 0 ≤ θ) (hQ : Q ≤ ⌊x ^ θ⌋₊) :
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤
        (1 + θ / Real.log 2) * Real.log x := by
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlogx : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hQreal : (Q : ℝ) ≤ x ^ θ :=
      (show (Q : ℝ) ≤ (⌊x ^ θ⌋₊ : ℝ) by exact_mod_cast hQ).trans
        (Nat.floor_le (Real.rpow_nonneg hxpos.le θ))
    have hlogbound : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ θ * Real.log x := by
      by_cases hQzero : Q = 0
      · simpa only [hQzero, Nat.log_zero_right, Nat.cast_zero, zero_mul] using
          mul_nonneg hθ (zero_le_one.trans hlogx)
      · have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ x ^ θ :=
          (show (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) by
            exact_mod_cast Nat.pow_log_le_self 2 hQzero).trans hQreal
        have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
        simpa only [Real.log_pow, Real.log_rpow hxpos] using h
    have hquot : (Nat.log 2 Q : ℝ) ≤ θ * Real.log x / Real.log 2 :=
      (le_div_iff₀ hlogtwo).2 hlogbound
    calc
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) = (Nat.log 2 Q : ℝ) + 1 := by norm_num
      _ ≤ θ * Real.log x / Real.log 2 + Real.log x := add_le_add hquot hlogx
      _ = (1 + θ / Real.log 2) * Real.log x := by ring
  have hpair_dyadic_cover (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (U V : ℕ)
      (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
      (hw : ∀ p ∈ S, 0 ≤ w p) :
      (∑ p ∈ S, w p) ≤
        ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k), w p := by
    have hmap : ∀ p ∈ S, (Nat.log 2 p.1, Nat.log 2 p.2) ∈
        (Finset.Icc 0 (Nat.log 2 U)) ×ˢ (Finset.Icc 0 (Nat.log 2 V)) := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.1⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.2.2⟩⟩
    calc
      (∑ p ∈ S, w p) = ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p => Nat.log 2 p.1 = j ∧ Nat.log 2 p.2 = k), w p := by
        simpa only [Finset.sum_product, Prod.mk.injEq] using
          (Finset.sum_fiberwise_of_maps_to hmap w).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpS, hj, hk⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_, ?_, ?_, ?_⟩
          · simpa only [hj] using Nat.pow_log_le_self 2 (hS p hpS).1.ne'
          · simpa only [hj, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.1).le
          · simpa only [hk] using Nat.pow_log_le_self 2 (hS p hpS).2.2.1.ne'
          · simpa only [hk, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.2).le
        · intro p hp _
          exact hw p (Finset.mem_filter.mp hp).1
  have hprime_product_pos (P : Finset ℕ) (hP : ∀ t ∈ P, Nat.Prime t) :
      0 < ∏ t ∈ P, t :=
    Finset.prod_pos (fun t ht => (hP t ht).pos)
  have hprimitive_average_le (G : ℕ) (hG : 0 < G) (F : ℕ → ℝ) (E : ℝ)
      (hF : ∀ b ∈ primitiveResidues G, F b ≤ E) :
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤ E := by
    have hcard : (primitiveResidues G).card = G.totient := by
      unfold primitiveResidues
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext b
      simp only [Finset.mem_filter, Nat.coprime_comm]
    have hphi : (G.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hG).ne'
    calc
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤
          (∑ b ∈ primitiveResidues G, E) / (G.totient : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hF) (Nat.cast_nonneg _)
      _ = E := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_div_cancel_left₀ E hphi
  let σ : ℝ := 1 / 4
  have hσlt : σ ≤ 1 / 4 := by norm_num [σ]
  have hεbound : ε < 1 / 24 := by linarith only [hsmall,hwork,hω]
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθpos : 0 < θ := by dsimp only [θ]; linarith only [hω]
  have hθlt : θ < 1 := by dsimp only [θ]; linarith only [hwork,hδ₀]
  have hCpos : 0 < C := zero_lt_one.trans_le hCscale
  let C' : ℝ := max 4 (max C W)
  let c' : ℝ := min c 1
  have hC'4 : 4 ≤ C' := le_max_left _ _
  have hC'C : C ≤ C' := (le_max_left C W).trans (le_max_right _ _)
  have hC'W : W ≤ C' := (le_max_right C W).trans (le_max_right _ _)
  have hC' : 1 ≤ C' := by linarith only [hC'4]
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'C' : c' ≤ C' := (min_le_right _ _).trans hC'
  have hCevent : ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ ε :=
    (tendsto_rpow_atTop hε).eventually
      (Filter.eventually_ge_atTop C)
  obtain ⟨XC, hXC⟩ := Filter.eventually_atTop.mp hCevent
  let Xbase : ℝ := max X₀ XC
  have hXbase₀ : X₀ ≤ Xbase := le_max_left _ _
  have hXbase : Real.exp 1 ≤ Xbase := hX₀.trans hXbase₀
  have hbalanced : ∀ x : ℝ, Xbase ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 8 : ℝ) ≤ M x i ∧ x ^ (1 / 8 : ℝ) ≤ N x i := by
    intro x hx i
    have hx₀ : X₀ ≤ x := hXbase₀.trans hx
    have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hx1 : 1 ≤ x :=
      (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
    obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
    have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
    have hMpos : 0 < M x i :=
      pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
    have hCp : C ≤ x ^ (1 / 4 : ℝ) :=
      (hXC x ((le_max_right _ _).trans hx)).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hεbound]))
    have hMquarter : x ^ (1 / 4 : ℝ) ≤ M x i := by
      apply (mul_le_mul_iff_left₀ (mul_pos hCpos hNpos)).mp
      calc
        x ^ (1 / 4 : ℝ) * (C * N x i) ≤
            x ^ (1 / 4 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hCp hNhi hNpos.le (Real.rpow_nonneg hxpos.le _))
            (Real.rpow_nonneg hxpos.le _)
        _ = x := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          norm_num
        _ ≤ M x i * (C * N x i) := by
          have hm := (div_le_iff₀ hCpos).mp hMNlo
          nlinarith only [hm]
    refine ⟨hMNlo, hMNhi, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hMquarter
    · exact (Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hσlt] : (1 / 8 : ℝ) ≤ 1 / 2 - σ)).trans hNlo
  have hsupportBase := fun x (hx : Xbase ≤ x) => hsupport x (hXbase₀.trans hx)
  have hcoeffBase := fun x (hx : Xbase ≤ x) => hcoeff x (hXbase₀.trans hx)
  have hSWbase : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ Xbase ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i / (Real.log x) ^ A := by
    intro A hA
    obtain ⟨KSW, XSW, hKSW, _, hSW'⟩ := hSW A hA
    exact ⟨KSW, max Xbase XSW, hKSW, le_max_left _ _,
      fun x hx => hSW' x ((le_max_right _ _).trans hx)⟩
  intro A hA
  obtain ⟨B, KBV, XBV, hBpos, hKBV, hXBV, hBV⟩ :=
    balanced_bv_masked_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase A hA
  obtain ⟨KM, XM, hKM, hXM, hMean⟩ :=
    balanced_bv_meanTerm_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase
      θ (1 / 2 - 4 * ε) hθpos.le (by linarith only [hε]) A hA
  obtain ⟨KE, XE, hKE, hXE, hExceptional⟩ :=
    exceptional_smallPrimePart_fullDiscrepancy_log_saving
      θ hθpos hθlt (2 * k + 1) 0 (2 * k : ℕ) (C ^ 3)
      (one_le_pow₀ hCscale) A hA
  obtain ⟨XD, hXD, hDelta⟩ :=
    stad_sourceDeltaZero_rough_dyadic_uniform_log_saving_of_deligne hDeligne sieveOmega δ₀ ε C' c' C' c' C' hω hδ₀ hε hwork hsmall
      hC' hc' hc'C' hc' hc'C' k k k k (A + 2) 1 (by linarith only [hA]) zero_lt_one
  have hZevent : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ x ^ ε := by
    simpa only [Real.rpow_zero, one_mul] using
      small_prime_density_scale_absorption 0 ε hε
  have hLogevent : ∀ᶠ x : ℝ in Filter.atTop,
      ‖(Real.log x) ^ B‖ ≤ ‖x ^ ε‖ := by
    simpa only [one_mul] using
      (isLittleO_log_rpow_rpow_atTop B hε).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨XZ, hXZ⟩ := Filter.eventually_atTop.mp hZevent
  obtain ⟨XP, hXP⟩ := Filter.eventually_atTop.mp hLogevent
  let X : ℝ := max XBV (max XM (max XE (max XD (max XZ XP))))
  let Dθ : ℝ := 1 + θ / Real.log 2
  have hDθ : 0 < Dθ := by
    dsimp only [Dθ]
    exact add_pos zero_lt_one (div_pos hθpos (Real.log_pos (by norm_num)))
  let K : ℝ := KBV + KE * W ^ 2 + KM + C * Dθ ^ 2
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨K, X, hK, hXbase₀.trans (hXBV.trans (le_max_left _ _)), ?_⟩
  intro x hx i δ hδ hslack hγlt hγsec I hI a ha
  have hxBV : XBV ≤ x := (le_max_left _ _).trans hx
  have hxM : XM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxE : XE ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxD : XD ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  have hxZ : XZ ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxP : XP ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxbase : Xbase ≤ x := hXBV.trans hxBV
  have hx₀ : X₀ ≤ x := hXbase₀.trans hxbase
  have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
  have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
  have hMpos : 0 < M x i :=
    pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
  have hMNpos : 0 < M x i * N x i := mul_pos hMpos hNpos
  let f : ℕ →₀ ℂ := finiteConvolution (α x i) (β x i)
  let Y : Set.Ici (1 : ℝ) := ⟨max 1 (x ^ (δ+ε)), by exact le_max_left (1 : ℝ) (x ^ (δ+ε))⟩
  let Z : Set.Ici (1 : ℝ) :=
    ⟨Real.exp ((Real.log x) ^ (2 / 3 : ℝ)),
      Real.one_le_exp_iff.mpr (Real.rpow_nonneg hlogpos.le _)⟩
  let cutoff : ℕ := ⌊x ^ θ⌋₊
  let cutoffSmall : ℕ := ⌊x ^ (1 / 2 - ε)⌋₊
  let Brough : ℕ := ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊
  let S₀ : Finset ℕ := (Finset.Icc 1 cutoff).filter (fun q =>
    q ∣ ∏ p ∈ I, p ∧
      fixedWindow (x ^ (-5 * ε) * N x i) Y (guards x (N x i) δ ε) q)
  let E : Finset ℕ := S₀.filter fun q =>
    cutoffSmall < q ∧ (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ)
  let T : ℝ := x ^ (-5 * ε) * N x i
  have hY : (Y : ℝ) = x ^ (δ+ε) := max_eq_right
    (Real.one_le_rpow hx1 (by positivity))
  have hZ : (Z : ℝ) ≤ x ^ ε := hXZ x hxZ
  have htwoPower : 2 ≤ x ^ ε := by
    calc
      (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ (Z : ℝ) := Real.exp_le_exp.mpr
        (Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 2 / 3))
      _ ≤ x ^ ε := hZ

  have hT : 1 ≤ T := by
    calc
      1 ≤ x ^ (-5 * ε + (1 / 2 - σ)) :=
        Real.one_le_rpow hx1 (by linarith only [hεbound, hσlt])
      _ = x ^ (-5 * ε) * x ^ (1 / 2 - σ) := Real.rpow_add hxpos _ _
      _ ≤ T := mul_le_mul_of_nonneg_left hNlo (Real.rpow_nonneg hxpos.le _)
  have hTsmall : T ≤ x ^ (1 / 2 - ε) := by
    calc
      T ≤ x ^ (-5 * ε) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (-5 * ε + 1 / 2) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 / 2 - ε) := Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hε])
  have hTZ : T * (Z : ℝ) ≤ x ^ (-4 * ε) * N x i := by
    calc
      T * (Z : ℝ) ≤ (x ^ (-5 * ε) * N x i) * x ^ ε :=
        mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hT)
      _ = x ^ (-4 * ε) * N x i := by
        rw [mul_right_comm, ← Real.rpow_add hxpos,
          show -5 * ε + ε = -4 * ε by ring]
  have hS₀data (q : ℕ) (hq : q ∈ S₀) :
      0 < q ∧ q ≤ cutoff ∧ q ∣ ∏ p ∈ I, p := by
    obtain ⟨hinterval, hdiv, _⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Icc.mp hinterval).1,
      (Finset.mem_Icc.mp hinterval).2, hdiv⟩
  have hproductSquarefree : Squarefree (∏ p ∈ I, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hI p hp) (hI q hq)).mpr hpq)
    · intro p hp
      exact (hI p hp).squarefree
  have hS₀subset : S₀ ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(hS₀data q hq).1, (hS₀data q hq).2.1⟩
  have hS₀primitive (q : ℕ) (hq : q ∈ S₀) : Nat.Coprime a q :=
    ha.of_dvd_right (hS₀data q hq).2.2
  have hlogB : (Real.log x) ^ B ≤ x ^ ε := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hXP x hxP
  have hsmallcut : x ^ (1 / 2 - ε) ≤ Real.sqrt x / (Real.log x) ^ B := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos B)).mpr
    calc
      x ^ (1 / 2 - ε) * (Real.log x) ^ B ≤ x ^ (1 / 2 - ε) * x ^ ε :=
        mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  let U : ℕ := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
  have hsmallU : cutoffSmall ≤ U := Nat.floor_mono hsmallcut
  let F (q : ℕ) : ℝ := ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy f q (b : ZMod q).val‖
  have hFnonneg (q : ℕ) (hq : 0 < q) : 0 ≤ F q := by
    let : NeZero q := ⟨hq.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    exact (norm_nonneg _).trans (le_ciSup hb (1 : (ZMod q)ˣ))
  have hFbound (q : ℕ) (hq : q ∈ S₀) : ‖fullDiscrepancy f q a‖ ≤ F q := by
    let : NeZero q := ⟨(hS₀data q hq).1.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    have heq : ‖fullDiscrepancy f q
        (ZMod.unitOfCoprime a (hS₀primitive q hq) : ZMod q).val‖ =
          ‖fullDiscrepancy f q a‖ := by
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, fullDiscrepancy,
        progressionMass, Nat.mod_mod]
    exact heq.symm.trans_le (le_ciSup hb (ZMod.unitOfCoprime a (hS₀primitive q hq)))
  have hfilterOne : f.filter (fun n : ℕ => Nat.Coprime n 1) = f := by
    ext n
    simp only [Finsupp.filter_apply]
    exact ite_eq_left (Nat.coprime_one_right n)
  have hBVone : (∑ q ∈ Finset.Ioc 0 U, F q) ≤ KBV * x / (Real.log x) ^ A := by
    have hb := hBV x hxBV i 1 zero_lt_one
    change (∑ q ∈ Finset.Ioc 0 U,
      ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy
        (f.filter (fun n : ℕ => Nat.Coprime n 1)) q (b : ZMod q).val‖) ≤ _ at hb
    rw [hfilterOne] at hb
    simpa only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one,
      one_pow, mul_one, F] using hb
  have hsmallBound :
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
        KBV * x / (Real.log x) ^ A := by
    calc
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
          ∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), F q :=
        Finset.sum_le_sum fun q hq => hFbound q (Finset.mem_filter.mp hq).1
      _ ≤ ∑ q ∈ Finset.Ioc 0 U, F q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨hqS, hqcut⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Ioc.mpr ⟨(hS₀data q hqS).1, hqcut.trans hsmallU⟩
        · intro q hq _
          exact hFnonneg q (Finset.mem_Ioc.mp hq).1
      _ ≤ KBV * x / (Real.log x) ^ A := hBVone
  obtain ⟨hfSupport, hfCoeff⟩ := finiteConvolution_support_and_divisor_bound
    (α x i) (β x i) x (M x i) (N x i) c C W k
      hx1 hMpos hNpos hc hCscale hW hMNhi
      (hsupport x hx₀ i).1 (hsupport x hx₀ i).2
      (fun n _ => (hcoeff x hx₀ i n).1) (fun n _ => (hcoeff x hx₀ i n).2)
  have hExceptionalBound :
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) ≤ KE * W ^ 2 * x / (Real.log x) ^ A := by
    have hcoefE : ∀ n ∈ f.support,
        ‖f n‖ ≤ W ^ 2 * (n.divisors.card : ℝ) ^ (2 * k + 1) *
          (Real.log x) ^ ((2 * k : ℕ) : ℝ) := by
      intro n _
      simpa only [Real.rpow_natCast, f] using hfCoeff n
    have he := hExceptional x hxE (W ^ 2) (sq_nonneg W) S₀ hS₀subset
      (fun _ => a) hS₀primitive f hfSupport hcoefE
    simpa only [pow_zero, one_mul, Brough, Z] using he
  have hEdata (n : ℕ) (hn : n ∈ E) :
      Squarefree n ∧ T ≤ (n : ℝ) ∧
        fixedWindow T Y (guards x (N x i) δ ε) n ∧
        (smallPrimePart Brough n : ℝ) ≤ (Z : ℝ) := by
    obtain ⟨hnS, hnlarge, hnsmall⟩ := Finset.mem_filter.mp hn
    exact ⟨hproductSquarefree.squarefree_of_dvd (hS₀data n hnS).2.2,
      hTsmall.trans (Nat.lt_of_floor_lt hnlarge).le,
      (Finset.mem_filter.mp hnS).2.2, hnsmall⟩
  obtain ⟨S, hSsum, _hSinj, hSraw⟩ :=
    stadSelect Y Z (guards x (N x i) δ ε) Brough T hT E hEdata
  have hS (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        p.1 * p.2 ∈ E ∧ p.1 * p.2 ∣ (∏ t ∈ I, t) ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧

        (∀ t ∈ p.1.primeFactors, Brough < t) := by
    obtain ⟨hpE, hq, hr, _hcop, hlo, hhi, hrough, _⟩ := hSraw p hp
    have hpSource : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hdiv := (hS₀data _ hpSource).2.2
    exact ⟨hq, hr, hproductSquarefree.squarefree_of_dvd hdiv, hpE, hdiv,
      hlo, hhi, hrough⟩
  have hSpair (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ cutoff ∧ p.2 ≤ cutoff ∧
        Nat.Coprime p.1 p.2 ∧ Nat.Coprime a (p.1 * p.2) := by
    obtain ⟨hq, hr, hsf, hpE, _, _, _, _⟩ := hS p hp
    have hpS : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hcut := (hS₀data _ hpS).2.1
    exact ⟨hq, hr, (Nat.le_mul_of_pos_right _ hr).trans hcut,
      (Nat.le_mul_of_pos_left _ hq).trans hcut,
      Nat.coprime_of_squarefree_mul hsf, hS₀primitive _ hpS⟩
  have hSmean (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ ⌊x ^ θ⌋₊ ∧
        0 < p.2 ∧ p.2 ≤ ⌊x ^ (1 / 2 - 4 * ε)⌋₊ ∧ Nat.Coprime p.1 p.2 := by
    obtain ⟨hq, hr, hqcut, _, hcop, _⟩ := hSpair p hp
    refine ⟨hq, hqcut, hr, ?_, hcop⟩
    apply (Nat.le_floor_iff (Real.rpow_nonneg hxpos.le _)).mpr
    calc
      (p.2 : ℝ) ≤ T * (Z : ℝ) := (hS p hp).2.2.2.2.2.2.1
      _ ≤ x ^ (-4 * ε) * N x i := hTZ
      _ ≤ x ^ (-4 * ε) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 - 4 * ε) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
  have hMeanBound : (∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖) ≤
      KM * x / (Real.log x) ^ A :=
    hMean x hxM i S hSmean a (fun p hp => (hSpair p hp).2.2.2.2.2)
  let γ : ℝ := Real.log (N x i) / Real.log x
  have hNγ : N x i = x ^ γ := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hNpos)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hxpos γ))
    rw [Real.log_rpow hxpos]
    dsimp only [γ]
    field_simp

  have hγhi : γ ≤ 1 / 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    have hn := Real.log_le_log hNpos hNhi
    rwa [Real.log_rpow hxpos] at hn
  have hCxε := hXC x ((le_max_right _ _).trans hxbase)

  have hMNlo' : x / C' ≤ M x i * N x i :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hC'C).trans hMNlo
  have hMNhi' : M x i * N x i ≤ C' * x :=
    hMNhi.trans (mul_le_mul_of_nonneg_right hC'C hxpos.le)
  have hαOpen : ∀ n ∈ (α x i).support,
      c' * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * M x i ∧
      ‖α x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).1 n hn
    refine ⟨(mul_le_mul_of_nonneg_right hc'c hMpos.le).trans hnlo,
      hnhi.trans (mul_le_mul_of_nonneg_right hC'C hMpos.le), ?_⟩
    rw [Real.rpow_natCast]
    exact (hcoeff x hx₀ i n).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hlogpos.le _))
  have hβOpen : ∀ n ∈ (β x i).support,
      c' * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * N x i ∧
      ‖β x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).2 n hn
    refine ⟨(mul_le_mul_of_nonneg_right hc'c hNpos.le).trans hnlo,
      hnhi.trans (mul_le_mul_of_nonneg_right hC'C hNpos.le), ?_⟩
    rw [Real.rpow_natCast]
    exact (hcoeff x hx₀ i n).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hlogpos.le _))
  let G : ℕ := ∏ p ∈ I, p
  have hG : 0 < G := hprime_product_pos I hI
  have hDeltaBound (b : ℕ) (hb : b ∈ primitiveResidues G) :
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
        C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    have hbG : Nat.Coprime b G := (Finset.mem_filter.mp hb).2
    have habG : Nat.Coprime (a * a * b) G := (ha.mul_left ha).mul_left hbG
    let J : Finset ℕ := Finset.Icc 0 (Nat.log 2 cutoff)
    let E₀ : ℝ := (M x i * N x i) * (Real.log x) ^ (-(A + 2))
    have hE₀ : 0 ≤ E₀ := mul_nonneg hMNpos.le (Real.rpow_nonneg hlogpos.le _)
    have hBand (jq k' : ℕ) :
        (∑ p ∈ S.filter (fun p =>
            2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
            2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
          ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀ := by
      let Q : ℝ := (2 ^ jq : ℕ)
      let R : ℝ := (2 ^ k' : ℕ)
      let S' : Finset (ℕ × ℕ) := S.filter fun p =>
        2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
        2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'
      have hQ : 0 < Q := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      have hR : 0 < R := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      by_cases hS' : S' = ∅
      · change (∑ p ∈ S', ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀
        simpa only [hS', Finset.sum_empty] using hE₀
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS'
      obtain ⟨hpS, hqloN, hqhiN, hrloN, hrhiN⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqpos, hrpos, hsf, hpE, hpdiv, hrloT, hrhiT, hrough⟩ :=
        hS p hpS
      have hqlo : Q ≤ (p.1 : ℝ) := by dsimp only [Q]; exact_mod_cast hqloN
      have hqhi : (p.1 : ℝ) ≤ 2 * Q := by dsimp only [Q]; exact_mod_cast hqhiN
      have hrlo : R ≤ (p.2 : ℝ) := by dsimp only [R]; exact_mod_cast hrloN
      have hrhi : (p.2 : ℝ) ≤ 2 * R := by dsimp only [R]; exact_mod_cast hrhiN
      have hqp : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
      have hrp : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
      have hprodlo : R * Q ≤ (p.1 : ℝ) * p.2 := by
        simpa only [mul_comm] using mul_le_mul hqlo hrlo hR.le hqp
      have hprodhi : (p.1 : ℝ) * p.2 ≤ 4 * (R * Q) := by
        have hm := mul_le_mul hqhi hrhi hrp (by positivity : 0 ≤ 2 * Q)
        nlinarith only [hm]
      obtain ⟨hpSource, hpLarge, _⟩ := Finset.mem_filter.mp hpE
      have hlarge : x ^ (1 / 2 - ε) < (p.1 : ℝ) * p.2 := by
        exact_mod_cast Nat.lt_of_floor_lt hpLarge
      have hupper : (p.1 : ℝ) * p.2 ≤ x ^ θ := by
        have hh : ((p.1 * p.2 : ℕ) : ℝ) ≤ (cutoff : ℝ) :=
          Nat.cast_le.mpr (hS₀data _ hpSource).2.1
        have hpcast : (p.1 : ℝ) * p.2 ≤ (cutoff : ℝ) := by
          simpa only [Nat.cast_mul] using hh
        exact hpcast.trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
      have hRQlo : x ^ (1 / 2 - ε) ≤ C' * R * Q := by
        have hc := mul_le_mul_of_nonneg_right hC'4 (mul_nonneg hR.le hQ.le)
        nlinarith only [hlarge, hprodhi, hc]
      have hRQhi : R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) := by
        exact (hprodlo.trans hupper).trans
          (Real.rpow_le_rpow_of_exponent_le hx1
            (by dsimp only [θ]; linarith only [hε]))
      have hRhi : R ≤ x ^ (-4 * ε) * N x i :=
        (hrlo.trans hrhiT).trans hTZ
      have hNfromR : N x i ≤ C' * x ^ (δ₀ + 4 * ε) * R := by
        have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
        have ht := (div_le_iff₀ hYpos).mp hrloT
        have hNr : N x i ≤ x ^ (δ + ε + 5 * ε) * (p.2 : ℝ) := by
          calc
            N x i = x ^ (5 * ε) * T := by
              dsimp only [T]
              rw [← mul_assoc, ← Real.rpow_add hxpos,show 5*ε + -5*ε = 0 by ring,
                Real.rpow_zero,one_mul]
            _ ≤ x^(5*ε) * ((p.2:ℝ) * (Y:ℝ)) := mul_le_mul_of_nonneg_left ht (by positivity)
            _ = _ := by rw [hY,Real.rpow_add hxpos (δ+ε) (5*ε)]; ring
        calc
          _ ≤ x ^ (δ + ε + 5 * ε) * (2*R) := hNr.trans (by gcongr)
          _ = 2 * x ^ (δ + ε + 5 * ε) * R := by ring
          _ ≤ C' * x ^ (δ₀ + 4 * ε) * R := by
            gcongr ?_ * x ^ ?_ * R
            · linarith only [hC'4]
            · linarith only [hslack,hε]
      have hRhi' : R ≤ C' * x ^ (-2*ε) * N x i := by
        apply hRhi.trans
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1
          (show -4*ε ≤ -2*ε by linarith only [hε])) hNpos.le).trans
          (le_mul_of_one_le_left (by positivity) hC')
      have hRQhi' := hRQhi.trans (le_mul_of_one_le_left (by positivity) hC')

      have hSource : ∀ t ∈ S',
          0 < t.1 ∧ 0 < t.2 ∧ Squarefree (t.1 * t.2) ∧
          Q ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * Q ∧
          R ≤ (t.2 : ℝ) ∧ (t.2 : ℝ) ≤ 2 * R ∧
          stad_window (x ^ (-5*ε) * Q / (x^ε*R*Q^2 / M x i)) (x^δ₀) t.1 ∧
          stad_window (N x i / (x^(50*ε)*(x^ε*R*Q^2/M x i)^2)) (x^δ₀) t.2 ∧
          (∀ u ∈ t.1.primeFactors,
            Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (u : ℝ)) := by
        intro t ht
        obtain ⟨htS, htqlo, htqhi, htrlo, htrhi⟩ := Finset.mem_filter.mp ht
        obtain ⟨htq, htr, htsf, _, _, _, _, htrough⟩ := hS t htS
        have hq1 : Q ≤ (t.1:ℝ) := by dsimp only [Q]; exact_mod_cast htqlo
        have hq2 : (t.1:ℝ) ≤ 2*Q := by dsimp only [Q]; exact_mod_cast htqhi
        have hr1 : R ≤ (t.2:ℝ) := by dsimp only [R]; exact_mod_cast htrlo
        have hr2 : (t.2:ℝ) ≤ 2*R := by dsimp only [R]; exact_mod_cast htrhi
        obtain ⟨hu,hd⟩ := moved_pair hx1 hCscale hCxε htwoPower hslack hMpos hNpos
          hMNlo hMNhi hR hQ hq1 hq2 hr1 hr2 hZ (hSraw t htS).2.2.2.2.2.2.2
        refine ⟨htq,htr,htsf,hq1,hq2,hr1,hr2,hu,hd,?_⟩

        · intro u hu
          exact Nat.lt_of_floor_lt (htrough u hu)
      have hPrimitive : ∀ t ∈ S', Nat.Coprime (a * a * b) (t.1 * t.2) := by
        intro t ht
        exact habG.of_dvd_right (hS t (Finset.mem_filter.mp ht).1).2.2.2.2.1
      simpa only [one_mul, f, S', E₀] using
        hDelta x hxD (M x i) (N x i) R Q γ hMpos hNpos hR hQ
          hMNlo' hMNhi' hNγ hγlt hγsec hNfromR hRhi' hRQlo hRQhi'
          (α x i) (β x i) hαOpen hβOpen S' hSource a a b hPrimitive
    have hcover := hpair_dyadic_cover S
      (fun p => ‖deltaZero f p.1 p.2 a a b‖) cutoff cutoff
      (fun p hp => ⟨(hSpair p hp).1, (hSpair p hp).2.2.1,
        (hSpair p hp).2.1, (hSpair p hp).2.2.2.1⟩)
      (fun _ _ => norm_nonneg _)
    have hcard : (J.card : ℝ) ≤ Dθ * Real.log x :=
      by simpa only [J, Nat.card_Icc, Nat.sub_zero, Dθ] using
        hdyadic_bin_count x θ cutoff hxexp hθpos.le le_rfl
    calc
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
          ∑ j ∈ J, ∑ k' ∈ J,
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
              ‖deltaZero f p.1 p.2 a a b‖ := hcover
      _ ≤ ∑ _j ∈ J, ∑ _k ∈ J, E₀ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k' _ => hBand j k'
      _ = (J.card : ℝ) ^ 2 * E₀ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Dθ * Real.log x) ^ 2 * E₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hE₀
      _ ≤ (Dθ * Real.log x) ^ 2 * ((C * x) * (Real.log x) ^ (-(A + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hMNhi (Real.rpow_nonneg hlogpos.le _))
          (sq_nonneg _)
      _ = C * Dθ ^ 2 * x / (Real.log x) ^ A := by
        rw [Real.rpow_neg hlogpos.le, Real.rpow_add hlogpos, Real.rpow_two]
        field_simp
  have hDispersionBound : (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) ≤
      C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    apply (sum_norm_dispersion_le_global_average f hG S ?_ a).trans
      (hprimitive_average_le G hG
        (fun b => ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖)
        (C * Dθ ^ 2 * x / (Real.log x) ^ A) hDeltaBound)
    intro p hp
    exact ⟨(hSpair p hp).2.2.2.2.1,
      (dvd_mul_right p.1 p.2).trans (hS p hp).2.2.2.2.1⟩
  have hGoodBound : (∑ q ∈ E, ‖fullDiscrepancy f q a‖) ≤
      (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by
    rw [hSsum]
    calc
      (∑ p ∈ S, ‖fullDiscrepancy f (p.1 * p.2) a‖) ≤
          ∑ p ∈ S, (‖dispersionTerm f p.1 p.2 a‖ + ‖meanTerm f p.1 p.2 a‖) := by
        apply Finset.sum_le_sum
        intro p _
        rw [fullDiscrepancy_eq_dispersion_add_mean]
        exact norm_add_le _ _
      _ = (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) +
          ∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖ := Finset.sum_add_distrib
      _ ≤ C * Dθ ^ 2 * x / (Real.log x) ^ A + KM * x / (Real.log x) ^ A :=
        (add_le_add) hDispersionBound hMeanBound
      _ = (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by ring
  have hSplit : (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) +
      ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := by
    dsimp only [E]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    by_cases hsmall : q ≤ cutoffSmall
    · by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero, le_refl]
    · have hlarge : cutoffSmall < q := lt_of_not_ge hsmall
      by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, hlarge, not_le_of_gt hbad, and_false,
          ite_true, ite_false, zero_add, add_zero, le_refl]
      · have hgood : (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ) := le_of_not_gt hbad
        simp only [hsmall, hbad, hlarge, hgood, and_self,
          ite_true, ite_false, zero_add, le_refl]
  change (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤ K * x / (Real.log x) ^ A
  calc
    (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
        (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
        (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
          ‖fullDiscrepancy f q a‖) +
        ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := hSplit
    _ ≤ KBV * x / (Real.log x) ^ A + KE * W ^ 2 * x / (Real.log x) ^ A +
        (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A :=
      (add_le_add) (add_le_add hsmallBound hExceptionalBound) hGoodBound
    _ = K * x / (Real.log x) ^ A := by dsimp only [K]; ring

end
end PrimeGap186
