import Mathlib
import Conjectures.TwinPrimes.Bgp212PolymathTypeIb.Transfer

open B212 Ib212

theorem Ib212.gamma_le_half (x N γ₂ : ℝ) (hx : 3 ≤ x) (hn : 1 ≤ N)
    (hγ : γ₂ ≤ 1/2) (h : N ≤ x^γ₂) : Real.log N / Real.log x ≤ 1/2 := by
  have hx1 : 1 < x := by linarith
  have hh := Real.log_le_log (zero_lt_one.trans_le hn) h
  rw [Real.log_rpow (zero_lt_one.trans hx1)] at hh
  exact ((div_le_iff₀ (Real.log_pos hx1)).mpr hh).trans hγ

theorem Conjectures.TwinPrimes.Bgp212PolymathTypeIb : (by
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
    let HasSiegelWalfisz (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
      ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
          ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
            (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
          S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
    let moduliIIb (x ω N δ ε : ℝ) : Finset ℕ :=
      {d ∈ moduliRange x ω | ∃ r u : ℕ, r ∣ d ∧ u ∣ d / r ∧
          N * x ^ (- 3 * ε - δ) < (r : ℝ) ∧ (r : ℝ) < N * x ^ (- 3 * ε) ∧
          N⁻¹ * x ^ (1 / 2 - 2 * ω - 6 * ε - δ) < u ∧ u < N⁻¹ * x ^ (1 / 2 - 2 * ω - 6 * ε)}
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ → γ₂ ≤ 1 / 2 →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      24 * ω + 7 * δ - 3 * (Real.log N / Real.log x) + θ ≤ -1 →
      8 * ω + 3 * δ - (Real.log N / Real.log x) + θ ≤ 0 →
      CoprimeBelow a x →
      HasEquidistribution x (moduliIIb x ω N δ ε) (dconv α β) a A C) := by
  classical
  intro AsympEq IsCoefficientSequence LocatedAtScale dconv sumError CoprimeBelow
    HasEquidistribution moduliRange HasSiegelWalfisz moduliIIb
    W k l c C lo hi _smooth _smoothPow S E hc hcC hlo _hlohi
    ω hω θ hθ γ₁ γ₂ _hγ₁ _hγ₁₂ hγ₂
  refine ⟨θ / 1000, by positivity, ?_⟩
  intro e he A hA
  by_cases hlim : 24*ω + θ ≤ 1/2
  · let ε := 3*e/5
    have he0 := he.1
    have hε : 0 < ε := by unfold ε; positivity
    have hεθ : 1000 * ε ≤ θ := by unfold ε; linarith [he.2]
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
    let U := fun B : ℝ => |S B| * (8:ℝ)^B
    obtain ⟨K,hK⟩ := Ib212.uniform ω ε c L V (k+l) U E hω.1 hε
      (by linarith only [hlim,hεθ]) hc hL hV A hA
    refine ⟨K, ?_⟩
    intro δ hδ x hx f g M hM N hN a hf hg hlf hlg hMN hsw _hnlo hnhi h₁ h₂ ha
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
    have hNm : x^(1/2-1/5:ℝ) ≤ N := by
      have hlog := Real.log_pos hx1
      have hγ : (1/2-1/5:ℝ) ≤ Real.log N / Real.log x := by
        linarith only [h₁,hω.1,hδ,hθ]
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) hN0).mp
      rw [Real.log_rpow hx0]
      exact (le_div_iff₀ hlog).mp hγ
    have hNG : N ≤ x^(1/2:ℝ) :=
      hnhi.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hγ₂)
    let z : Box := ⟨M,N,clip f (C*M),clip g (C*N)⟩
    have hlf' : LocScale' c C f M := hlf
    have hlg' : LocScale' c C g N := hlg
    have hz : IbGood c L V (k+l) U E x z := by
      exact ⟨⟨hMNlo,hMNhi,hNm,hNG⟩,
        ⟨clip_support hlf' hC hM0, clip_support hlg' hC hN0⟩,
        fun n => ⟨coeff_clip hlf' (show IsCoeff' W k l f from hf) hx hL hC hM0 hMx n,
          coeff_clip hlg' (show IsCoeff' W k l g from hg) hx hL hC hN0 hNx n⟩,
        sw_clip hlg' (show HasSW' S E g N from hsw) hx1
          ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1/8:ℝ) ≤ 1/2-1/5)).trans hNm)⟩
    let D := moduliIIb x ω N δ e
    have hD : ∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*ω)⌋₊ ∧
        PrimeGap186.ib_window (x ^ (-5*ε)*z.N) (max 1 (x^δ)) (x^(1/2 - 2*ω - 10*ε - δ) / z.N) (x^(1/2 - 2*ω - 10*ε) / z.N) q := by
      intro q hq
      obtain ⟨hq',r,u,hr,hu,hlo',hhi',hul,huh⟩ := Finset.mem_filter.mp hq
      refine ⟨hq',r,hr,?_,?_,u,?_,hu,?_,?_⟩
      · change x ^ (-5*ε) * N / max 1 (x^δ) ≤ (r:ℝ)
        rw [max_eq_right (Real.one_le_rpow hx1.le hδ.le), mul_comm _ N, mul_div_assoc,
          ← Real.rpow_sub hx0, show -5*ε - δ = -3*e-δ by unfold ε; ring]
        exact hlo'.le
      · change (r:ℝ) ≤ x^(-5*ε)*N
        rw [show -5*ε = -3*e by unfold ε; ring, mul_comm]
        exact hhi'.le
      · exact Nat.cast_pos.mp ((show (0:ℝ) < N⁻¹ * x^(1/2-2*ω-6*e-δ) by positivity).trans hul)
      · change x^(1/2-2*ω-10*ε-δ) / N ≤ (u:ℝ)
        rw [show 1/2-2*ω-10*ε-δ = 1/2-2*ω-6*e-δ by unfold ε; ring,div_eq_inv_mul]
        exact hul.le
      · change (u:ℝ) ≤ x^(1/2-2*ω-10*ε) / N
        rw [show 1/2-2*ω-10*ε = 1/2-2*ω-6*e by unfold ε; ring,div_eq_inv_mul]
        exact huh.le
    have hsum := hK x hx z hz δ hδ
      (by change 24*ω + 7*δ - 3*(Real.log N / Real.log x) + 1000*ε ≤ -1; linarith only [h₁,hεθ])
      (by change 8*ω + 3*δ - (Real.log N / Real.log x) + 1000*ε ≤ 0; linarith only [h₂,hεθ])
      D hD a ha
    change (∑ q ∈ D with Squarefree q, ‖SumErr' (DConv' f g) q a‖) ≤ K*x/(Real.log x)^A
    rw [conv_eq hlf' hlg']
    apply le_trans _ hsum
    apply le_of_eq
    exact Finset.sum_congr rfl (fun q _ => congrArg (fun y : ℂ => ‖y‖) (sumErr_eq_fullDiscrepancy _ q a))
  · refine ⟨0, ?_⟩
    intro δ hδ x hx f g M hM N hN a hf hg hlf hlg hMN hsw _hnlo hnhi h₁ h₂ ha
    exfalso
    linarith only [hlim,h₁,hδ,Ib212.gamma_le_half x N γ₂ hx hN hγ₂ hnhi]
