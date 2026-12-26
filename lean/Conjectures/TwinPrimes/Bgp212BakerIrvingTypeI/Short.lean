import Conjectures.TwinPrimes.Bgp212BakerIrvingTypeI.ShortUniform
-- The single-window argument reuses the Bgp212PolymathTypeIi.Transfer coefficient bounds.
-- SPDX-License-Identifier: Apache-2.0
open B212

theorem BI212.Short : (by
  classical
  exact
    let AsympEq (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y
    let IsCoefficientSequence (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
      ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l
    let LocatedAtScale (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N
    let dconv (α β : ℕ → ℂ) : ℕ → ℂ :=
      fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)
    let sumError (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
      (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
        (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n
    let CoprimeBelow (a : ℕ) (x : ℝ) : Prop :=
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p
    let HasEquidistribution (x : ℝ) (D : Finset ℕ) (f : ℕ → ℂ) (a : ℕ) (A C : ℝ) : Prop :=
      ∑ d ∈ D with Squarefree d, ‖sumError f d a‖ ≤ C * x / (Real.log x) ^ A
    let moduliRange (x ω : ℝ) : Finset ℕ :=
      Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * ω)⌋₊
    let IsSmoothAtScale (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
        (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
        ∀ n : ℕ, α n = ψ ((n : ℝ) / N)
    let moduliI (x ω N δ ε : ℝ) : Finset ℕ :=
      if N ≤ (Real.sqrt x) then
          {d ∈ moduliRange x ω | ∃ r : ℕ, r ∣ d ∧ N * x ^ (- δ - 3 * ε) < r ∧ r < N * x ^ (- 3 * ε)}
        else if N ≤ x ^ (1 / 2 + 2 * ω + ε) then
          {d ∈ moduliRange x ω |
            ∃ r : ℕ, r ∣ d ∧ N⁻¹ * x ^ (1 - δ - 3 * ε) < r ∧ r < N⁻¹ * x ^ (1 - 3 * ε)}
        else
          moduliRange x ω
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → IsSmoothAtScale scaleLo scaleHi smoothConst smoothPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      (N ≤ (Real.sqrt x) → 3 * (Real.log N / Real.log x) - 12 * ω - 3 * δ ≥ 1 + θ) →
      ((Real.sqrt x) < N → N ≤ x ^ (1 / 2 + 2 * ω + ε) → 68 * ω + 14 * δ ≤ 1 - θ) →
      N ≤ Real.sqrt x →
      CoprimeBelow a x →
      HasEquidistribution x (moduliI x ω N δ ε) (dconv α β) a A C) := by
  classical
  intro AsympEq IsCoefficientSequence LocatedAtScale dconv sumError CoprimeBelow
    HasEquidistribution moduliRange IsSmoothAtScale moduliI
  intro W k l c C lo hi B m _ _ hc hcC hlo _hlohi
    ω hω θ hθ γ₁ γ₂ _hγ₁ _hγ₁₂
  refine ⟨θ / 3000, by positivity, ?_⟩
  intro e he A hA
  by_cases hlim : 4*ω + θ/3 ≤ 1/6
  · let ε := 3*e/5
    have he0 := he.1
    have hε : 0 < ε := by unfold ε; positivity
    have hεθ : 1000 * ε ≤ θ/3 := by unfold ε; linarith [he.2]
    let L := max 1 (max C (max (1/lo) hi))
    have hL : 1 ≤ L := le_max_left _ _
    have hL0 := zero_lt_one.trans_le hL
    have hC : C ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hloL : 1/lo ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hhiL : hi ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    let V := |W| * (2+2*Real.log L)^l
    have hV : 0 ≤ V := by
      have := Real.log_nonneg hL
      unfold V
      positivity
    let U := max V (∑ j ∈ Finset.range 3, |B j|)
    let E : ℕ := (Finset.range 3).sup m
    have hV' : V ≤ U := le_max_left _ _
    obtain ⟨K,hK⟩ := BI212S.uniform ω ε c L U (k+l) E hω.1 hε
      (by linarith only [hlim,hεθ]) hc (hcC.le.trans hC) hL (hV.trans hV') A hA
    refine ⟨K, ?_⟩
    intro δ hδ x hx f g M hM N hN a hf hg hlf hlg hMN hsm _hnlo _hnhi h₀ _h₂ hshort ha
    have h₁ := h₀ hshort
    have hx1 : 1 < x := by linarith
    have hx0 := zero_lt_one.trans hx1
    have hN0 := zero_lt_one.trans_le hN
    have hM0 := zero_lt_one.trans_le hM
    have hMNlo : x / L ≤ M*N := by
      calc
        x / L ≤ x / (1/lo) := div_le_div_of_nonneg_left hx0.le (by positivity) hloL
        _ = lo*x := by field_simp
        _ ≤ M*N := hMN.1
    have hMNhi : M*N ≤ L*x := hMN.2.trans (mul_le_mul_of_nonneg_right hhiL hx0.le)
    have hMx := (le_mul_of_one_le_right hM0.le hN).trans hMNhi
    have hNx := (le_mul_of_one_le_left hN0.le hM).trans hMNhi
    have hNm : x^(1/2-1/6:ℝ) ≤ N := by
      have hlog := Real.log_pos hx1
      have hγ : (1/2-1/6:ℝ) ≤ Real.log N / Real.log x := by
        linarith only [h₁,hω.1,hδ,hθ]
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) hN0).mp
      rw [Real.log_rpow hx0]
      exact (le_div_iff₀ hlog).mp hγ
    have hNG : N ≤ x^(1/2:ℝ) := by rwa [← Real.sqrt_eq_rpow]
    let z : BI212S.Box := ⟨M,N,clip f (C*M),clip g (C*N)⟩
    have hlf' : LocScale' c C f M := hlf
    have hlg' : LocScale' c C g N := hlg
    have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
    have hl0 := zero_lt_one.trans_le hl
    have hLN : Real.log N ≤ Real.log x := Real.log_le_log hN0 (hNG.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1/2:ℝ) ≤ 1)))
    have hcoeff (n : ℕ) :
        V * (n.divisors.card:ℝ)^(k+l) * (Real.log x)^(k+l) ≤
        U * (n.divisors.card:ℝ)^(k+l) * (Real.log x)^(k+l) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV' (by positivity)) (by positivity)
    have hz : BI212S.Good c L U (k+l) E x z := by
      refine ⟨⟨hMNlo,hMNhi,hNm,hNG⟩,
        ⟨clip_support hlf' hC hM0, clip_support hlg' hC hN0⟩,
        fun n => ⟨(coeff_clip hlf' (show IsCoeff' W k l f from hf) hx hL hC hM0 hMx n).trans (hcoeff n),
          (coeff_clip hlg' (show IsCoeff' W k l g from hg) hx hL hC hN0 hNx n).trans (hcoeff n)⟩,?_⟩
      obtain ⟨ψ,hψ,hs,hb,hval⟩ := hsm
      refine ⟨ψ,hψ,fun t ht => ⟨(hs t ht).1, (hs t ht).2.trans hC⟩,?_,?_⟩
      · intro j hj t
        have hj3 : j ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
        have hu : B j ≤ U := (le_abs_self _).trans
          ((Finset.single_le_sum (f:=fun k => |B k|) (fun k _ => abs_nonneg _) hj3).trans
            (le_max_right _ _))
        have hn := Real.log_nonneg hN
        rw [Real.rpow_natCast]
        exact (hb j t).trans (mul_le_mul hu
          ((pow_le_pow_left₀ hn hLN _).trans (pow_le_pow_right₀ hl (Finset.le_sup hj3)))
          (pow_nonneg hn _) (hV.trans hV'))
      · intro n
        change clip g (C*N) n = _
        rcases n.eq_zero_or_pos with rfl | hn
        · rw [clip_zero, Nat.cast_zero, zero_div]
          exact (not_ne_iff.mp fun hn => hc.not_ge (hs 0 hn).1).symm
        · exact (clip_eq hlg' n hn).trans (hval n)
    let D := moduliI x ω N δ e
    have hD : ∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*ω)⌋₊ ∧
        PrimeGap186.b212_window (x ^ (-5*ε)*z.N) (max 1 (x^δ)) q := by
      intro q hq
      simp only [D, moduliI, if_pos hshort] at hq
      obtain ⟨hq', r,hr,hlo',hhi'⟩ := Finset.mem_filter.mp hq
      refine ⟨hq',r,hr,?_,?_⟩
      · change x ^ (-5*ε) * N / max 1 (x^δ) ≤ (r:ℝ)
        rw [max_eq_right (Real.one_le_rpow hx1.le hδ.le), mul_comm _ N, mul_div_assoc,
          ← Real.rpow_sub hx0, show -5*ε - δ = -δ-3*e by unfold ε; ring]
        exact hlo'.le
      · change (r:ℝ) ≤ x^(-5*ε)*N
        rw [show -5*ε = -3*e by unfold ε; ring, mul_comm]
        exact hhi'.le
    have hsum := hK x hx z hz δ hδ
      (by change 1/3 + 4*ω + δ + 102*ε ≤ Real.log N / Real.log x; linarith only [h₁,hεθ,hε])
      D hD a ha
    change (∑ q ∈ D with Squarefree q, ‖SumErr' (DConv' f g) q a‖) ≤ K*x/(Real.log x)^A
    rw [conv_eq hlf' hlg']
    apply le_trans _ hsum
    apply le_of_eq
    exact Finset.sum_congr rfl (fun q _ => congrArg (fun y : ℂ => ‖y‖) (sumErr_eq_fullDiscrepancy _ q a))
  · refine ⟨0, ?_⟩
    intro δ hδ x hx f g M hM N hN a hf hg hlf hlg hMN hsm _hnlo _hnhi h₀ _h₂ hshort ha
    have hx1 : 1 < x := by linarith
    have hNG : N ≤ x^(1/2:ℝ) := by rwa [← Real.sqrt_eq_rpow]
    have hup : Real.log N / Real.log x ≤ 1/2 := by
      apply (div_le_iff₀ (Real.log_pos hx1)).mpr
      have h := Real.log_le_log (zero_lt_one.trans_le hN) hNG
      rwa [Real.log_rpow (zero_lt_one.trans hx1)] at h
    exact False.elim (hlim (by linarith only [hup, h₀ hshort, hδ]))
