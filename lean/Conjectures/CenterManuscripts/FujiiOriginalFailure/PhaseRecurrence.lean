import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroTaylor
import Conjectures.CenterManuscripts.FujiiOriginalFailure.FractionalPrimePowers

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set Filter
open scoped BigOperators Topology
namespace Fujii


def ordinatePhase (γ y : ℝ) : ℂ := Complex.exp (I * (γ : ℂ) * (y : ℂ))

private lemma phase_norm (γ y : ℝ) : ‖ordinatePhase γ y‖ = 1 := norm_zeroPhase γ y

private lemma phase_add (γ y t : ℝ) :
    ordinatePhase γ (y + t) = ordinatePhase γ y * ordinatePhase γ t := by
  rw [ordinatePhase, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private lemma phase_dist_one_le (γ t : ℝ) : ‖ordinatePhase γ t - 1‖ ≤ 2 := by
  calc
    _ ≤ ‖ordinatePhase γ t‖ + ‖(1 : ℂ)‖ := norm_sub_le ..
    _ = 2 := by rw [phase_norm, norm_one]; norm_num



theorem finite_ordinatePhase_returns {ι : Type*} (s : Finset ι) (ω : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ L : ℕ, ∀ T : ℕ, ∃ τ ∈ Icc T (T + L),
      ∀ i ∈ s, ‖ordinatePhase (ω i) (τ : ℝ) - 1‖ < δ := by
  classical
  let orbit (n : ℕ) (i : s) := ordinatePhase (ω i.val) (n : ℝ)
  have bounded : TotallyBounded (range orbit) := by
    apply (isCompact_closedBall (0 : s → ℂ) 1).totallyBounded.subset
    rintro _ ⟨n, rfl⟩
    apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2
    intro i
    simp [orbit, dist_eq_norm, phase_norm]
  obtain ⟨net, hsub, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded bounded δ hδ
  let := hfin.fintype
  choose index hindex using fun v : net ↦ hsub v.prop
  let L := Finset.univ.sup index
  refine ⟨L, fun T ↦ ?_⟩
  have hcov := hcover (mem_range_self (T + L))
  simp only [mem_iUnion, Metric.mem_ball] at hcov
  obtain ⟨v, hv, hd⟩ := hcov
  let k := index ⟨v, hv⟩
  have hk : k ≤ L := Finset.le_sup (f := index) (Finset.mem_univ (⟨v, hv⟩ : net))
  have horbit : orbit k = v := hindex ⟨v, hv⟩
  let τ := T + L - k
  have hsum : k + τ = T + L := by dsimp [τ]; omega
  refine ⟨τ, ⟨by dsimp [τ]; omega, Nat.sub_le ..⟩, fun i hi ↦ ?_⟩
  rw [← horbit, ← hsum] at hd
  have hcoord := (dist_pi_lt_iff hδ).mp hd ⟨i, hi⟩
  change dist (ordinatePhase (ω i) ((k + τ : ℕ) : ℝ)) (ordinatePhase (ω i) (k : ℝ)) < δ at hcoord
  rw [dist_eq_norm, Nat.cast_add, phase_add, ← mul_sub_one, norm_mul, phase_norm, one_mul] at hcoord
  exact hcoord

private lemma phase_error_summable {ι : Type*} {b : ι → ℝ} (hb : Summable b)
    (h₀ : ∀ i, 0 ≤ b i) (ω : ι → ℝ) (t : ℝ) :
    Summable (fun i ↦ b i * ‖ordinatePhase (ω i) t - 1‖) :=
  (hb.mul_right 2).of_nonneg_of_le (fun i ↦ mul_nonneg (h₀ i) (norm_nonneg _))
    (fun i ↦ mul_le_mul_of_nonneg_left (phase_dist_one_le ..) (h₀ i))


theorem summable_ordinatePhase_returns {ι : Type*} {b : ι → ℝ} (hb : Summable b)
    (h₀ : ∀ i, 0 ≤ b i) (ω : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ T : ℕ, ∃ τ ∈ Icc T (T + L), ∑' i, b i * ‖ordinatePhase (ω i) (τ : ℝ) - 1‖ < ε := by
  classical
  let err (i : ι) (t : ℝ) := b i * ‖ordinatePhase (ω i) t - 1‖
  have hu := tendstoUniformly_tsum (f := err) (hb.mul_right 2) (fun i t ↦ by
    rw [Real.norm_of_nonneg (show 0 ≤ err i t from mul_nonneg (h₀ i) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (phase_dist_one_le ..) (h₀ i))
  obtain ⟨s, hs⟩ := ((Metric.tendstoUniformly_iff.mp hu) (ε / 2) (by positivity)).exists
  let B := ∑ i ∈ s, b i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ ↦ h₀ i)
  let δ := ε / 2 / (B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L, hL⟩ := finite_ordinatePhase_returns s ω hδ
  refine ⟨L, fun T ↦ ?_⟩
  obtain ⟨τ, hτ, hclose⟩ := hL T
  refine ⟨τ, hτ, ?_⟩
  have hfinite : ∑ i ∈ s, err i τ ≤ B * δ := by
    dsimp only [B]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hclose i hi).le (h₀ i)
  have hbudget : (B + 1) * δ = ε / 2 := by dsimp [δ]; field_simp
  have htail := hs (τ : ℝ)
  rw [Real.dist_eq] at htail
  change (∑' i, err i τ) < ε
  linarith [le_abs_self ((∑' i, err i τ) - ∑ i ∈ s, err i τ)]

private lemma fourier_shift_le {ι : Type*} {b : ι → ℝ} (hb : Summable b)
    (h₀ : ∀ i, 0 ≤ b i) (ω : ι → ℝ) {A : ι → ℂ} (hA : ∀ i, ‖A i‖ ≤ b i) (y t : ℝ) :
    ‖(∑' i, A i * ordinatePhase (ω i) (y + t)) - (∑' i, A i * ordinatePhase (ω i) y)‖ ≤
      ∑' i, b i * ‖ordinatePhase (ω i) t - 1‖ := by
  let term (x : ℝ) (i : ι) := A i * ordinatePhase (ω i) x
  have hs (x : ℝ) : Summable (fun i ↦ ‖term x i‖) := hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ by simpa [term, norm_mul, phase_norm] using hA i)
  change ‖(∑' i, term (y + t) i) - (∑' i, term y i)‖ ≤ _
  rw [← (hs _).of_norm.tsum_sub (hs _).of_norm]
  have hterm (i : ι) : ‖term (y + t) i - term y i‖ ≤ b i * ‖ordinatePhase (ω i) t - 1‖ := by
    rw [show term (y + t) i - term y i = term y i * (ordinatePhase (ω i) t - 1) by
      simp only [term, phase_add]; ring, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [term, norm_mul, phase_norm] using hA i
  have hsum := phase_error_summable hb h₀ ω t
  have hd := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_tsum hterm hsum)



theorem zeroWave_forward_almostPeriods_box (hRH : RH4) {a₀ a₁ r₀ r₁ σ₀ σ₁ ε : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hσ₀ : 0 < σ₀) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ T : ℕ, ∃ τ ∈ Icc T (T + L),
      ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ σ ∈ Icc σ₀ σ₁, ∀ y : ℝ,
        ‖zeroWave a r σ (y + τ) - zeroWave a r σ y‖ < ε := by
  obtain ⟨C, hC, hbound⟩ := mellinSymbol_polyBound_box (a₁ := a₁) (r₁ := r₁) (b := σ₁)
    ha₀ hr₀ hσ₀ 3
  let b (ρ : StripZero) := C * ((zeroMultiplicity ρ : ℝ) / (1 + |ρ.val.im|)^3)
  have hb : Summable b := (betaZero_weight_summable hRH).mul_left C
  have b₀ (ρ : StripZero) : 0 ≤ b ρ := by dsimp [b]; positivity
  let ω (ρ : StripZero) := ρ.val.im
  obtain ⟨L, hL⟩ := summable_ordinatePhase_returns hb b₀ ω hε
  refine ⟨L, fun T ↦ ?_⟩
  obtain ⟨τ, hτ, herror⟩ := hL T
  refine ⟨τ, hτ, fun a ha r hr σ hσ y ↦ ?_⟩
  apply lt_of_le_of_lt _ herror
  apply fourier_shift_le hb b₀ ω _ y (τ : ℝ)
  intro ρ
  rw [norm_mul, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hbound a ha r hr σ hσ ρ.val.im) (Nat.cast_nonneg _)).trans_eq
    (by dsimp [b]; ring)



theorem zeroWave_sigmaDerivs_forward_almostPeriods_box (hRH : RH4) {a₀ a₁ r₀ r₁ ε : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (N : ℕ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ T : ℕ, ∃ τ ∈ Icc T (T + L),
      ∀ n ≤ N, ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
        ∀ σ ∈ Ioo (5/16 : ℝ) (11/16), ∀ y : ℝ,
          ‖iteratedDeriv n (fun x : ℝ ↦ zeroWave a r x (y + τ)) σ -
            iteratedDeriv n (fun x : ℝ ↦ zeroWave a r x y) σ‖ < ε := by
  classical
  choose C hC hbound using fun n : ℕ ↦
    zeroWaveSigmaTerm_norm_le_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ n
  let B := ∑ n ∈ Finset.range (N + 1), C n
  have hB : 0 ≤ B := Finset.sum_nonneg (fun n _ ↦ hC n)
  let w (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) / (1 + |ρ.val.im|)^3
  have hw (ρ : StripZero) : 0 ≤ w ρ := by dsimp [w]; positivity
  have hb : Summable (fun ρ ↦ B * w ρ) := (betaZero_weight_summable hRH).mul_left B
  let ω (ρ : StripZero) := ρ.val.im
  obtain ⟨L, hL⟩ := summable_ordinatePhase_returns hb (fun i ↦ mul_nonneg hB (hw i)) ω hε
  refine ⟨L, fun T ↦ ?_⟩
  obtain ⟨τ, hτ, herror⟩ := hL T
  refine ⟨τ, hτ, fun n hn a ha r hr σ hσ y ↦ ?_⟩
  simp_rw [iteratedDeriv_zeroWave_sigma_eq_tsum hRH (ha₀.trans_le ha.1) (hr₀.trans_le hr.1) hσ]
  apply lt_of_le_of_lt _ herror
  apply fourier_shift_le hb (fun i ↦ mul_nonneg hB (hw i)) ω _ y (τ : ℝ)
  intro ρ
  have hC_le : C n ≤ B := Finset.single_le_sum (fun j _ ↦ hC j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have h := hbound n a ha r hr σ ⟨hσ.1.le, hσ.2.le⟩ 0 ρ
  exact (by simpa only [zeroWaveSigmaTerm, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    using h : ‖(zeroMultiplicity ρ : ℂ) * iteratedDeriv n (mellinSymbol a r) (vertical σ ρ.val.im)‖ ≤
      C n * w ρ).trans (mul_le_mul_of_nonneg_right hC_le (hw ρ))


def spectralRaceValue (a r y : ℝ) : ℝ :=
  (-mellinSymbol a r (1/2) / 2 - zeroWave a r (1/2) y).re


theorem spectralRaceValue_forward_almostPeriods_box (hRH : RH4) {a₀ a₁ r₀ r₁ ε : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ T : ℕ, ∃ τ ∈ Icc T (T + L), ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      ∀ y : ℝ, |spectralRaceValue a r (y + τ) - spectralRaceValue a r y| < ε := by
  obtain ⟨L, hL⟩ := zeroWave_forward_almostPeriods_box (a₁ := a₁) (r₁ := r₁) (σ₁ := 1/2)
    hRH ha₀ hr₀ (by norm_num : (0 : ℝ) < 1/2) hε
  refine ⟨L, fun T ↦ ?_⟩
  obtain ⟨τ, hτ, hw⟩ := hL T
  refine ⟨τ, hτ, fun a ha r hr y ↦ ?_⟩
  have hdiff : spectralRaceValue a r (y + τ) - spectralRaceValue a r y =
      -(zeroWave a r (1/2) (y + τ) - zeroWave a r (1/2) y).re := by
    simp only [spectralRaceValue, Complex.sub_re]; ring
  rw [hdiff, abs_neg]
  exact (Complex.abs_re_le_norm _).trans_lt (hw a ha r hr _ ⟨le_rfl, le_rfl⟩ y)


theorem spectralRaceValue_frequently_close (hRH : RH4) {a r ε : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hε : 0 < ε) (y₀ : ℝ) :
    ∃ᶠ y : ℝ in atTop, |spectralRaceValue a r y - spectralRaceValue a r y₀| < ε := by
  obtain ⟨L, hL⟩ := spectralRaceValue_forward_almostPeriods_box (a₁ := a) (r₁ := r) hRH ha hr hε
  refine frequently_atTop.mpr fun Y ↦ ?_
  obtain ⟨T, hT⟩ := exists_nat_ge (Y - y₀)
  obtain ⟨τ, hτ, h⟩ := hL T
  have hcast : (T : ℝ) ≤ τ := by exact_mod_cast hτ.1
  exact ⟨y₀ + τ, by linarith, h a ⟨le_rfl, le_rfl⟩ r ⟨le_rfl, le_rfl⟩ y₀⟩

private lemma phase_zero_ordinate (y : ℝ) : ordinatePhase 0 y = 1 := by simp [ordinatePhase]

private lemma phase_half_turn {γ : ℝ} (hγ : γ ≠ 0) : ordinatePhase γ (Real.pi / γ) = -1 := by
  have hc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  rw [ordinatePhase, Complex.ofReal_div,
    show I * (γ : ℂ) * (Real.pi / (γ : ℂ)) = Real.pi * I by field_simp,
    Complex.exp_pi_mul_I]



private lemma finite_wave_exists_nonneg {ι : Type*} (s : Finset ι) (ω : ι → ℝ)
    (A : ι → ℂ) (hconst : ∀ i ∈ s, ω i = 0 → 0 ≤ (A i).re) :
    ∃ y : ℝ, 0 ≤ (∑ i ∈ s, A i * ordinatePhase (ω i) y).re := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    have hc (j : ι) (hj : j ∈ s) := hconst j (Finset.mem_insert_of_mem hj)
    by_cases hz : ω i = 0
    · obtain ⟨y, hy⟩ := ih A hc
      refine ⟨y, ?_⟩
      rw [Finset.sum_insert hi, hz, phase_zero_ordinate, mul_one, Complex.add_re]
      exact add_nonneg (hconst i (Finset.mem_insert_self ..) hz) hy
    · let d := Real.pi / ω i
      let B (j : ι) := A j * (1 + ordinatePhase (ω j) d)
      have hc' (j : ι) (hj : j ∈ s) (hj₀ : ω j = 0) : 0 ≤ (B j).re := by
        simp only [B, hj₀, phase_zero_ordinate, mul_add, mul_one, Complex.add_re]
        exact add_nonneg (hc j hj hj₀) (hc j hj hj₀)
      obtain ⟨y, hy⟩ := ih B hc'
      let P (x : ℝ) := ∑ j ∈ insert i s, A j * ordinatePhase (ω j) x
      have hadd : P y + P (y + d) = ∑ j ∈ s, B j * ordinatePhase (ω j) y := by
        simp only [P, Finset.sum_insert hi, phase_add, show ordinatePhase (ω i) d = -1 from phase_half_turn hz]
        calc
          _ = (∑ j ∈ s, A j * ordinatePhase (ω j) y) +
              ∑ j ∈ s, A j * (ordinatePhase (ω j) y * ordinatePhase (ω j) d) := by ring
          _ = _ := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            dsimp only [B]; ring
      rw [← hadd, Complex.add_re] at hy
      by_cases hy₀ : 0 ≤ (P y).re
      · exact ⟨y, hy₀⟩
      · exact ⟨y + d, by change 0 ≤ (P (y + d)).re; linarith⟩

private lemma symbol_center_pos {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < (mellinSymbol a r (1/2)).re := by
  have h := mellinSymbol_real ha (by norm_num : (0 : ℝ) < 1/2) r
  rw [show ((1/2 : ℝ) : ℂ) = 1/2 by norm_num] at h
  rw [h, Complex.ofReal_re]
  exact Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos (by norm_num) ha)) ha) _



theorem spectralRaceValue_exists_negative (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ y : ℝ, spectralRaceValue a r y < -(mellinSymbol a r (1/2)).re / 4 := by
  classical
  let ω (ρ : StripZero) := ρ.val.im
  let A (ρ : StripZero) := (zeroMultiplicity ρ : ℂ) * mellinSymbol a r (vertical (1/2) (ω ρ))
  let M := (mellinSymbol a r (1/2)).re
  have hM : 0 < M := symbol_center_pos ha r
  have hs : Summable (fun ρ ↦ ‖A ρ‖) := by
    simpa only [A, ω, norm_mul, Complex.norm_natCast] using
      betaZero_symbol_norm_summable hRH ha hr (by norm_num : (0 : ℝ) < 1/2)
  have hu := tendstoUniformly_tsum (f := fun ρ y ↦ A ρ * ordinatePhase (ω ρ) y) hs
    (fun ρ y ↦ by simp [phase_norm])
  obtain ⟨s, happrox⟩ := ((Metric.tendstoUniformly_iff.mp hu) (M / 4) (by positivity)).exists
  obtain ⟨y, hnonneg⟩ := finite_wave_exists_nonneg s ω A (fun ρ _ hz ↦ by
    simp only [A, hz, vertical, Complex.ofReal_zero, zero_mul, add_zero, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, sub_zero]
    push_cast
    exact mul_nonneg (Nat.cast_nonneg _) hM.le)
  have happ := happrox y
  rw [dist_eq_norm] at happ
  change ‖zeroWave a r (1/2) y - ∑ ρ ∈ s, A ρ * ordinatePhase (ω ρ) y‖ < M / 4 at happ
  have hreal := (Complex.abs_re_le_norm _).trans_lt happ
  rw [Complex.sub_re, abs_lt] at hreal
  refine ⟨y, ?_⟩
  have hscale : spectralRaceValue a r y = -M / 2 - (zeroWave a r (1/2) y).re := by
    simp [spectralRaceValue, M]
  change spectralRaceValue a r y < -M / 4
  rw [hscale]
  linarith [hreal.1]


def FractionalRaceLeadingLimit (a r : ℝ) : Prop :=
  Tendsto (fun y : ℝ ↦ y * Real.exp (-y / 2) * fractionalRace a r (Real.exp y) -
    spectralRaceValue a r y) atTop (𝓝 0)

private lemma tendsto_normalizing_factor :
    Tendsto (fun y : ℝ ↦ y * Real.exp (-y / 2)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul 2
  rw [mul_zero] at h
  apply h.congr
  intro y
  change 2 * ((y / 2)^1 * Real.exp (-(y / 2))) = y * Real.exp (-y / 2)
  rw [pow_one, neg_div]; ring



private lemma race_above_of_recurrent_margin {S F : ℝ → ℝ} {v : ℝ} (hv : 0 < v)
    (hrec : ∃ᶠ y : ℝ in atTop, |F y - v| < v / 4)
    (hlim : Tendsto (fun y : ℝ ↦ y * Real.exp (-y / 2) * S (Real.exp y) - F y) atTop (𝓝 0))
    (X₀ B : ℝ) : ∃ X > X₀, B < S X := by
  have herr := hlim.eventually_const_lt (show -(v / 4) < 0 by linarith)
  have hsmall := (tendsto_normalizing_factor.mul_const B).eventually_lt_const
    (show 0 * B < v / 2 by rw [zero_mul]; positivity)
  have hlarge := (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop X₀))
  obtain ⟨y, hclose, happrox, hbound, hX, hy⟩ :=
    (hrec.and_eventually (herr.and (hsmall.and (hlarge.and (eventually_gt_atTop (0 : ℝ)))))).exists
  refine ⟨Real.exp y, hX, ?_⟩
  have hpos : 0 < y * Real.exp (-y / 2) := mul_pos hy (Real.exp_pos _)
  change -(v / 4) < y * Real.exp (-y / 2) * S (Real.exp y) - F y at happrox
  change y * Real.exp (-y / 2) * B < v / 2 at hbound
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left h hpos.le
  linarith [(abs_lt.mp hclose).1]



theorem fractionalRace_unbounded_above_of_spectral_pos (hRH : RH4) {a r y₀ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlim : FractionalRaceLeadingLimit a r)
    (hpos : 0 < spectralRaceValue a r y₀) (X₀ B : ℝ) :
    ∃ X > X₀, B < fractionalRace a r X :=
  race_above_of_recurrent_margin hpos
    (spectralRaceValue_frequently_close hRH ha hr (div_pos hpos (by norm_num)) y₀) hlim X₀ B



theorem fractionalRace_unbounded_below_of_leadingLimit (hRH : RH4) {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hlim : FractionalRaceLeadingLimit a r) (X₀ B : ℝ) :
    ∃ X > X₀, fractionalRace a r X < B := by
  obtain ⟨y₀, hy₀⟩ := spectralRaceValue_exists_negative hRH ha hr
  have hv : 0 < -spectralRaceValue a r y₀ := by linarith [symbol_center_pos ha r]
  have hclose := spectralRaceValue_frequently_close hRH ha hr (div_pos hv (by norm_num : (0 : ℝ) < 4)) y₀
  have hrec : ∃ᶠ y : ℝ in atTop, |-spectralRaceValue a r y - -spectralRaceValue a r y₀| <
      -spectralRaceValue a r y₀ / 4 := by simpa only [neg_sub_neg, abs_sub_comm] using hclose
  have hneg : Tendsto (fun y : ℝ ↦ y * Real.exp (-y / 2) * (-fractionalRace a r (Real.exp y)) -
      (-spectralRaceValue a r y)) atTop (𝓝 0) := by
    unfold FractionalRaceLeadingLimit at hlim
    have hn := hlim.neg
    rw [neg_zero] at hn
    exact hn.congr fun y ↦ by ring
  obtain ⟨X, hX, hB⟩ := race_above_of_recurrent_margin (S := fun X ↦ -fractionalRace a r X)
    (F := fun y ↦ -spectralRaceValue a r y) hv hrec hneg X₀ (-B)
  exact ⟨X, hX, by change -B < -fractionalRace a r X at hB; linarith⟩



theorem fractionalRace_unbounded_both_of_spectral_sup_pos (hRH : RH4) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hlim : FractionalRaceLeadingLimit a r)
    (hsup : 0 < sSup (range (spectralRaceValue a r))) (X₀ B : ℝ) :
    (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B) := by
  have hpos : ∃ y, 0 < spectralRaceValue a r y := by
    by_contra! hn
    exact hsup.not_ge (csSup_le (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hn y))
  obtain ⟨y₀, hy₀⟩ := hpos
  exact ⟨fractionalRace_unbounded_above_of_spectral_pos hRH ha hr hlim hy₀ X₀ B,
    fractionalRace_unbounded_below_of_leadingLimit hRH ha hr hlim X₀ (-B)⟩

end Fujii
