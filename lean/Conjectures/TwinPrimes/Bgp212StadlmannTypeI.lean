import Mathlib
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation
import Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound
import Conjectures.TwinPrimes.Bgp212StadlmannTypeI.Uniform

open Stad212 PrimeGap186

theorem Conjectures.TwinPrimes.Bgp212StadlmannTypeI : (by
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
    let moduliIIc (x ω N δ ε : ℝ) : Finset ℕ :=
      {d ∈ moduliRange x ω | ∃ r u d₁ : ℕ, r ∣ d ∧ u ∣ d / r ∧ d₁ ∣ r ∧
          N * x ^ (- 3 * ε - δ) < (r : ℝ) ∧ (r : ℝ) < N * x ^ (- 3 * ε) ∧
          N⁻¹ * x ^ (1 - 6 * ε - δ) / (d : ℝ) < (u : ℝ) ∧ (u : ℝ) < N⁻¹ * x ^ (1 - 6 * ε) / (d : ℝ) ∧
          (r : ℝ) ^ 2 * N⁻¹ * x ^ (2 - 52 * ε - δ) / (d : ℝ) ^ 4 < (d₁ : ℝ) ∧
            (d₁ : ℝ) < (r : ℝ) ^ 2 * N⁻¹ * x ^ (2 - 52 * ε) / (d : ℝ) ^ 4}
    ∀ (coeffConst : ℝ) (coeffFstPow : ℕ) (coeffSndPow : ℕ) (scaleLo : ℝ) (scaleHi : ℝ) (asympLo : ℝ) (asympHi : ℝ) (smoothConst : ℕ → ℝ) (smoothPow : ℕ → ℕ) (siegelWalfiszConst : ℝ → ℝ) (siegelWalfiszPow : ℝ → ℕ) (hslo : 0 < scaleLo) (hslt : scaleLo < scaleHi) (halo : 0 < asympLo) (halt : asympLo < asympHi), ∀ ω ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ > (0 : ℝ),
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → γ₁ ≤ γ₂ → γ₂ ≤ 1 / 2 →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ A > (0 : ℝ), ∃ C : ℝ,
      ∀ δ > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ α β : ℕ → ℂ, ∀ M ≥ (1 : ℝ), ∀ N ≥ (1 : ℝ), ∀ a : ℕ,
      IsCoefficientSequence coeffConst coeffFstPow coeffSndPow α → IsCoefficientSequence coeffConst coeffFstPow coeffSndPow β →
      LocatedAtScale scaleLo scaleHi α M → LocatedAtScale scaleLo scaleHi β N →
      AsympEq asympLo asympHi (M * N) x → HasSiegelWalfisz siegelWalfiszConst siegelWalfiszPow β N →
      x ^ γ₁ ≤ N → N ≤ x ^ γ₂ →
      8 * ω + 4 * δ + 2 * (Real.log N / Real.log x) + θ ≤ 1 →
      32 * ω + 10 * δ - (Real.log N / Real.log x) + θ ≤ 0 →
      48 * ω + 16 * δ - 4 * (Real.log N / Real.log x) + θ ≤ -1 →
      CoprimeBelow a x →
      HasEquidistribution x (moduliIIc x ω N δ ε) (dconv α β) a A C) := by
  classical
  intro AsympEq IsCoefficientSequence LocatedAtScale dconv sumError CoprimeBelow
    HasEquidistribution moduliRange HasSiegelWalfisz moduliIIc
    W k l c C lo hi _smooth _smoothPow S E hc hcC hlo _hlohi
    ω hω θ hθ γ₁ γ₂ _hγ₁ _hγ₁₂ hγ₂
  refine ⟨θ / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by positivity, ?_⟩
  intro e he A hA
  have hDeligne : RankThreeKloostermanBound186 ∧ RankTwoKloostermanCorrelationBound186 :=
    ⟨Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound, Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation⟩
  let ε := e/2
  have he0 := he.1
  have hε : 0 < ε := by unfold ε; positivity
  have hεθ : ε < θ / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold ε; linarith only [he.2,he0]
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
  obtain ⟨K,hK⟩ := Stad212.uniform_all ω ε θ c L V (k+l) U E hω.1 hε hθ
    hεθ hDeligne hc hL hV A hA
  refine ⟨K, ?_⟩
  intro δ hδ x hx f g M hM N hN a hf hg hlf hlg hMN hsw _hnlo hnhi h₁ h₂ h₃ ha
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
  have hNm : x^(1/2-1/4:ℝ) ≤ N := by
    have hlog := Real.log_pos hx1
    have hγ : (1/2-1/4:ℝ) ≤ Real.log N / Real.log x := by
      linarith only [h₃,hω.1,hδ,hθ]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) hN0).mp
    rw [Real.log_rpow hx0]
    exact (le_div_iff₀ hlog).mp hγ
  have hNG : N ≤ x^(1/2:ℝ) :=
    hnhi.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hγ₂)
  let z : Box := ⟨M,N,clip f (C*M),clip g (C*N)⟩
  have hlf' : LocScale' c C f M := hlf
  have hlg' : LocScale' c C g N := hlg
  have hz : Good c L V (k+l) U E x z := by
    exact ⟨⟨hMNlo,hMNhi,hNm,hNG⟩,
      ⟨clip_support hlf' hC hM0, clip_support hlg' hC hN0⟩,
      fun n => ⟨coeff_clip hlf' (show IsCoeff' W k l f from hf) hx hL hC hM0 hMx n,
        coeff_clip hlg' (show IsCoeff' W k l g from hg) hx hL hC hN0 hNx n⟩,
      sw_clip hlg' (show HasSW' S E g N from hsw) hx1
        ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1/8:ℝ) ≤ 1/2-1/4)).trans hNm)⟩
  let D := moduliIIc x ω N δ e
  have hD : ∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*ω)⌋₊ ∧
      fixedWindow (x^(-5*ε)*z.N) (max 1 (x^(δ+ε))) (guards x z.N δ ε) q := by
    intro q hq
    obtain ⟨hq',r,u,d,hr,hu,hd,hrlo,hrhi,hulo,huhi,hdlo,hdhi⟩ := Finset.mem_filter.mp hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq').1
    have hr0 := Nat.pos_of_dvd_of_pos hr hq0
    have hu0 := Nat.pos_of_dvd_of_pos hu (Nat.div_pos (Nat.le_of_dvd hq0 hr) hr0)
    have hd0 := Nat.pos_of_dvd_of_pos hd hr0
    refine ⟨hq',r,hr,?_,?_,⟨u,hu0,hu,?_,?_⟩,⟨d,hd0,hd,?_,?_⟩⟩
    · change x^(-5*ε)*N / max 1 (x^(δ+ε)) ≤ (r:ℝ)
      rw [max_eq_right (Real.one_le_rpow hx1.le (by positivity : 0 ≤ δ+ε)),mul_comm _ N,
        mul_div_assoc,← Real.rpow_sub hx0,show -5*ε-(δ+ε) = -3*e-δ by unfold ε; ring]
      exact hrlo.le
    · change (r:ℝ) ≤ x^(-5*ε)*N
      rw [mul_comm]
      exact hrhi.le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by unfold ε; linarith only [he0])) hN0.le)
    · change N⁻¹ * x^(1-12*ε)/(q:ℝ)/x^δ ≤ (u:ℝ)
      rw [div_right_comm, mul_div_assoc, ← Real.rpow_sub hx0,
        show 1-12*ε-δ = 1-6*e-δ by unfold ε; ring]
      exact hulo.le
    · change (u:ℝ) ≤ N⁻¹*x^(1-12*ε)/(q:ℝ)
      rw [show 1-12*ε=1-6*e by unfold ε; ring]
      exact huhi.le
    · change (r:ℝ)^2*N⁻¹*x^(2-104*ε)/(q:ℝ)^4/x^δ ≤ (d:ℝ)
      rw [div_right_comm,mul_div_assoc,← Real.rpow_sub hx0,
        show 2-104*ε-δ=2-52*e-δ by unfold ε; ring]
      exact hdlo.le
    · change (d:ℝ) ≤ (r:ℝ)^2*N⁻¹*x^(2-104*ε)/(q:ℝ)^4
      rw [show 2-104*ε=2-52*e by unfold ε; ring]
      exact hdhi.le
  have hsum := hK x hx z hz δ hδ h₁ h₂ h₃ D hD a ha

  change (∑ q ∈ D with Squarefree q, ‖SumErr' (DConv' f g) q a‖) ≤ K*x/(Real.log x)^A
  rw [conv_eq hlf' hlg']
  apply le_trans _ hsum
  apply le_of_eq
  exact Finset.sum_congr rfl (fun q _ => congrArg (fun y : ℂ => ‖y‖) (sumErr_eq_fullDiscrepancy _ q a))
