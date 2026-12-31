import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.ArcPhaseHelpers

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### `DV2` smooth phase construction on a circle `∂B_ρ(x)` -/

def arcBeta (β₀ : ℝ → ℝ) (n k : ℕ) (θ : ℝ) : ℝ :=
  let h : ℝ := 2 * Real.pi / (n : ℝ)
  h⁻¹ * β₀ ((θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) - (k : ℝ) * h) / h)

lemma arcBeta_supp_Icc {β₀ : ℝ → ℝ} (hβ₀_supp : ∀ t : ℝ, (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) → β₀ t = 0)
    {n k : ℕ} (hn_pos : 0 < n) (θ : ℝ) (h0 : 0 ≤ θ) (h2pi : θ < 2 * Real.pi)
    (hout : θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) :
    arcBeta β₀ n k θ = 0 := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set h : ℝ := 2 * Real.pi / (n : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by positivity, by norm_num; exact (div_lt_one (by positivity)).mpr h2pi⟩
  dsimp only [arcBeta]; rw [hfl, Int.cast_zero, mul_zero, sub_zero]
  have hsupp : (θ - (k : ℝ) * h) / h ≤ 1 / 8 ∨ 7 / 8 ≤ (θ - (k : ℝ) * h) / h := by
    rcases hout with hl | hr
    · left; exact (div_nonpos_of_nonpos_of_nonneg (by linarith only [hl]) hh_pos.le).trans (by norm_num)
    · right; exact le_trans (by norm_num : (7 / 8 : ℝ) ≤ 1) ((one_le_div hh_pos).mpr (by linarith only [hr]))
  rw [hβ₀_supp _ hsupp, mul_zero]

lemma arcBeta_contDiff {β₀ : ℝ → ℝ}
    (hβ₀_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) β₀)
    (hβ₀_supp : ∀ t : ℝ, (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) → β₀ t = 0)
    {n k : ℕ} (hn_pos : 0 < n) (hk1 : 1 ≤ k) (hkn : k < n) :
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (arcBeta β₀ n k) := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set h : ℝ := 2 * Real.pi / (n : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hnh : (n : ℝ) * h = 2 * Real.pi := by dsimp only [h]; exact mul_div_cancel₀ _ hnr_pos.ne'
  have hk_lo : h ≤ (k : ℝ) * h := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith only [hk1r, hh_pos]
  have hk_hi : ((k : ℝ) + 1) * h ≤ 2 * Real.pi := by
    have hknr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
    nlinarith only [hknr, hh_pos, hnh]
  rw [contDiff_iff_contDiffAt]; intro θ
  let m_p : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - 2 * Real.pi * (m_p : ℝ)
  by_cases hzero : θ' = 0
  · have hop : IsOpen {t : ℝ | t - 2 * Real.pi * (m_p : ℝ) ∈ Ioo (-h / 8) (h / 8)} :=
      isOpen_Ioo.preimage (continuous_id.sub continuous_const)
    have hev : arcBeta β₀ n k =ᶠ[nhds θ] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (hop.mem_nhds ⟨by linarith only [hzero, hh_pos], by linarith only [hzero, hh_pos]⟩) fun t ⟨ht2, ht1⟩ => by
        dsimp only [arcBeta]
        change h⁻¹ * β₀ ((t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ) - (k : ℝ) * h) / h) = 0
        by_cases hpos : 0 ≤ t - 2 * Real.pi * (m_p : ℝ)
        · have hfl : ⌊t / (2 * Real.pi)⌋ = m_p := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [hpos]),
             (div_lt_iff₀ (by positivity)).mpr (by linarith only [ht1, hk_lo, hk_hi, hh_pos])⟩
          rw [hfl]
          have harg : (t - 2 * Real.pi * (m_p : ℝ) - (k : ℝ) * h) / h ≤ 1 / 8 := by
            rw [div_le_iff₀ hh_pos]; linarith only [ht1, hk_lo, hh_pos]
          rw [hβ₀_supp _ (Or.inl harg), mul_zero]
        · push Not at hpos
          have hfl : ⌊t / (2 * Real.pi)⌋ = m_p - 1 := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ (by positivity)).mpr (by push_cast; linarith only [ht2, hk_lo, hk_hi, hh_pos]),
             (div_lt_iff₀ (by positivity)).mpr (by push_cast; linarith only [hpos])⟩
          rw [hfl, Int.cast_sub, Int.cast_one]
          have harg : 7 / 8 ≤ (t - 2 * Real.pi * ((m_p : ℝ) - 1) - (k : ℝ) * h) / h := by
            rw [le_div_iff₀ hh_pos]; linarith only [ht2, hk_hi, hh_pos]
          rw [hβ₀_supp _ (Or.inr harg), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hθ'_0 : 0 < θ' := lt_of_le_of_ne (by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp (Int.floor_le (θ / (2 * Real.pi)))
      dsimp only [θ']; linarith only [h1]) (Ne.symm hzero)
    have hθ'_hi : θ' < 2 * Real.pi := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      dsimp only [θ']; linarith only [h1]
    have hop : IsOpen {t : ℝ | t - 2 * Real.pi * (m_p : ℝ) ∈ Ioo (0 : ℝ) (2 * Real.pi)} :=
      isOpen_Ioo.preimage (continuous_id.sub continuous_const)
    have hev : arcBeta β₀ n k =ᶠ[nhds θ] fun t => h⁻¹ * β₀ ((t - 2 * Real.pi * (m_p : ℝ) - (k : ℝ) * h) / h) :=
      Filter.Eventually.mono (hop.mem_nhds ⟨hθ'_0, hθ'_hi⟩) fun t ⟨ht1, ht2⟩ => by
        have hfl : ⌊t / (2 * Real.pi)⌋ = m_p := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [ht1]),
           (div_lt_iff₀ (by positivity)).mpr (by linarith only [ht2])⟩
        dsimp only [arcBeta]; rw [hfl]
    exact (contDiff_const.mul (hβ₀_cd.comp (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const h))).contDiffAt.congr_of_eventuallyEq hev

lemma arcBeta_periodic (β₀ : ℝ → ℝ) (n k : ℕ) :
    Function.Periodic (arcBeta β₀ n k) (2 * Real.pi) := fun θ => by
  dsimp only [arcBeta]
  have hfl : ⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ = ⌊θ / (2 * Real.pi)⌋ + 1 := by
    rw [add_div, div_self (by positivity), Int.floor_add_one]
  rw [hfl, Int.cast_add, Int.cast_one]; ring_nf

lemma arcBeta_integral {β₀ : ℝ → ℝ} (hβ₀_int : ∫ t in (0 : ℝ)..1, β₀ t = 1)
    {n k : ℕ} (hn_pos : 0 < n) (hkn : k < n) :
    ∫ t in ((k : ℝ) * (2 * Real.pi / (n : ℝ)))..(((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), arcBeta β₀ n k t = 1 := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set h : ℝ := 2 * Real.pi / (n : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hnh : (n : ℝ) * h = 2 * Real.pi := by dsimp only [h]; exact mul_div_cancel₀ _ hnr_pos.ne'
  have hk_hi : ((k : ℝ) + 1) * h ≤ 2 * Real.pi := by
    have hknr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
    nlinarith only [hknr, hh_pos, hnh]
  have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have heq : ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), arcBeta β₀ n k t =
      ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), h⁻¹ * β₀ ((t - (k : ℝ) * h) / h) := by
    rw [intervalIntegral.integral_of_le (by linarith only [hh_pos]),
        intervalIntegral.integral_of_le (by linarith only [hh_pos])]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((k : ℝ) + 1) * h))] with t ht hmem
    have hlt : t < ((k : ℝ) + 1) * h := lt_of_le_of_ne hmem.2 ht
    have h2pi : t < 2 * Real.pi := lt_of_lt_of_le hlt hk_hi
    have h0 : 0 ≤ t := by linarith only [hkh_nn, hmem.1]
    have hfl : ⌊t / (2 * Real.pi)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by positivity, by norm_num; exact (div_lt_one (by positivity)).mpr h2pi⟩
    dsimp only [arcBeta]; rw [hfl, Int.cast_zero, mul_zero, sub_zero]
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u => β₀ (u / h)) ((k : ℝ) * h),
    show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, sub_self,
    intervalIntegral.integral_comp_div β₀ hh_pos.ne']
  simp [hβ₀_int, hh_pos.ne']

lemma arc_good_const {v : ℝ → ℂ} {φ ψ' : ℝ → ℝ}
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ)
    {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hgood : ∀ t ∈ Icc a₀ b₀, 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2) :
    Complex.exp (-Complex.I * (φ b₀ : ℂ)) * (v b₀ / (‖v b₀‖ : ℂ)) =
    Complex.exp (-Complex.I * (φ a₀ : ℂ)) * (v a₀ / (‖v a₀‖ : ℂ)) := by
  let w : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (φ t : ℂ)) * (v t / (‖v t‖ : ℂ))
  have hw_d : ∀ t ∈ Icc a₀ b₀, HasDerivAt w 0 t := fun t ht => by
    obtain ⟨hlow, hψeq⟩ := hgood t ht
    have hpos : 0 < ‖v t‖ := by linarith only [hlow]
    have h1 : HasDerivAt (fun τ : ℝ => Complex.exp (-Complex.I * (φ τ : ℂ)))
        (Complex.exp (-Complex.I * (φ t : ℂ)) * (-Complex.I * (ψ' t : ℂ))) t :=
      ((hφ_hd t).ofReal_comp.const_mul (-Complex.I)).cexp
    have h2 : HasDerivAt v (deriv v t) t := (hv_cd.differentiable smTop_ne_zero t).hasDerivAt
    have hns_eq : ∀ τ, (v τ).re ^ 2 + (v τ).im ^ 2 = ‖v τ‖ ^ 2 := fun τ => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
    have hsr := ((hre.pow 2).add (him.pow 2)).sqrt
      (show (v t).re ^ 2 + (v t).im ^ 2 ≠ 0 by rw [hns_eq]; positivity [hpos])
    have heq_n : (fun τ : ℝ => ‖v τ‖) = fun τ => Real.sqrt ((v τ).re ^ 2 + (v τ).im ^ 2) :=
      funext fun τ => by rw [hns_eq, Real.sqrt_sq (norm_nonneg _)]
    have hn_d : HasDerivAt (fun τ => (‖v τ‖ : ℂ)) (((starRingEnd ℂ (v t) * deriv v t).re / ‖v t‖ : ℝ) : ℂ) t := by
      refine ((heq_n ▸ hsr).congr_deriv ?_).ofReal_comp
      change (↑(2 : ℕ) * (v t).re ^ (2 - 1) * (deriv v t).re + ↑(2 : ℕ) * (v t).im ^ (2 - 1) * (deriv v t).im) /
        (2 * Real.sqrt ((v t).re ^ 2 + (v t).im ^ 2)) = _
      rw [hns_eq, Real.sqrt_sq hpos.le]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      field_simp [hpos.ne']; ring
    refine (h1.mul (h2.div hn_d (Complex.ofReal_ne_zero.mpr hpos.ne'))).congr_deriv ?_
    have hne : (‖v t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hsq : starRingEnd ℂ (v t) * v t = (‖v t‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj']
    have halg : ∀ (uz du : ℂ) (nr reP imP : ℝ), nr ≠ 0 → starRingEnd ℂ uz * uz = (nr : ℂ) ^ 2 →
        starRingEnd ℂ uz * du = (reP : ℂ) + Complex.I * (imP : ℂ) →
        Complex.exp (-Complex.I * (φ t : ℂ)) * (-Complex.I * ((imP / nr ^ 2 : ℝ) : ℂ)) * (uz / (nr : ℂ)) +
        Complex.exp (-Complex.I * (φ t : ℂ)) * ((du * (nr : ℂ) - uz * ((reP / nr : ℝ) : ℂ)) / (nr : ℂ) ^ 2) = 0 := by
      intro uz du nr reP imP hnr hsq0 hcu
      have hnc : (nr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnr
      have hdu_e : du = uz * (starRingEnd ℂ uz * du) / (nr : ℂ) ^ 2 := by
        rw [show uz * (starRingEnd ℂ uz * du) = (starRingEnd ℂ uz * uz) * du by ring, hsq0,
          mul_div_cancel_left₀ _ (pow_ne_zero 2 hnc)]
      rw [hdu_e, hcu]; push_cast; field_simp [hnc]; ring
    rw [hψeq]; exact halg (v t) (deriv v t) ‖v t‖ (starRingEnd ℂ (v t) * deriv v t).re (starRingEnd ℂ (v t) * deriv v t).im
      hpos.ne' hsq (by apply Complex.ext <;> simp)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hw_d t (by rwa [uIcc_of_le hab] at ht)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

lemma arc_align_pt {n : ℕ} (hn_ge : 24 ≤ n)
    {v : ℝ → ℂ} {a₁ : ℝ → ℝ} {ρ : ℝ}
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (hv_per : Function.Periodic v (2 * Real.pi))
    (S : Finset ℕ) (hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hgood_lb : ∀ k < n, k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), 1 / 2 < ‖v θ‖)
    (arcChi : ℕ → ℝ → ℝ) (harc_per : ∀ k, Function.Periodic (arcChi k) (2 * Real.pi))
    (harc_zero_Icc : ∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
      (k + 1 < n ∨ (2 * Real.pi / (n : ℝ)) / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - (2 * Real.pi / (n : ℝ)) / 4) →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 ∨
        ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ) →
      1 ≤ k → k < n → arcChi k θ = 0)
    (χ_prod : ℝ → ℝ) (hχ_eq : ∀ θ, χ_prod θ = 1 - ∏ k ∈ S, (1 - arcChi k θ))
    (hχ_zero_good : ∀ (k : ℕ) (θ : ℝ), k < n → k ∉ S →
      (k : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ →
      θ ≤ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 → χ_prod θ = 0)
    (g_raw f₀ : ℝ → ℝ)
    (hg_raw_eq : ∀ θ, g_raw θ = if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2)
    (hf₀_eq : ∀ θ, f₀ θ = (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ))
    (hf₀_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f₀)
    (chainEnds : Finset ℕ) (hce_eq : chainEnds = S.filter (fun k => k + 1 ∉ S))
    (chainStart : ℕ → ℕ)
    (hcs_prop : ∀ k ∈ chainEnds, chainStart k < k ∧ chainStart k ∉ S ∧ ∀ i, chainStart k < i → i ≤ k → i ∈ S)
    (α_end β_end Δ_raw corr : ℕ → ℝ)
    (hα_end_eq : ∀ k, α_end k = ((chainStart k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4)
    (hβ_end_eq : ∀ k, β_end k = ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4)
    (hΔ_raw_eq : ∀ k, Δ_raw k = Complex.arg (v (β_end k)) - Complex.arg (v (α_end k)) - ∫ t in α_end k..β_end k, f₀ t)
    (hcorr_eq : ∀ k, corr k = Δ_raw k - 2 * Real.pi * (round (Δ_raw k / (2 * Real.pi)) : ℝ))
    (β_per : ℕ → ℝ → ℝ)
    (hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) → β_per k θ = 0)
    (hβ_cd : ∀ k, 1 ≤ k → k < n → ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (β_per k))
    (hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi))
    (hβ_int : ∀ k, 1 ≤ k → k < n → ∫ t in ((k : ℝ) * (2 * Real.pi / (n : ℝ)))..(((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), β_per k t = 1)
    (ψ' φ : ℝ → ℝ)
    (hψ'_eq : ∀ θ, ψ' θ = f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ)
    (hψ'_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ψ')
    (hφ_eq : ∀ θ, φ θ = Complex.arg (v ((2 * Real.pi / (n : ℝ)) / 4)) + ∫ t in ((2 * Real.pi / (n : ℝ)) / 4)..θ, ψ' t)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ) :
    ∀ g : ℕ, g ≤ n → g ∉ S →
      Complex.exp (-Complex.I * (φ ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) : ℂ)) *
        (v ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) /
         (‖v ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4)‖ : ℂ)) = 1 := by
  set h : ℝ := 2 * Real.pi / (n : ℝ) with hh_def
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hh_lt : 3 * h / 4 < Real.pi := by
    have h24 : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h1 : h ≤ 2 * Real.pi / 24 := by rw [hh_def]; exact div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi) (by norm_num) h24
    linarith only [h1, Real.pi_pos]
  have hunit_div : ∀ z : ℂ, 0 < ‖z‖ → z / (‖z‖ : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := fun z hz =>
    (div_eq_iff (Complex.ofReal_ne_zero.mpr hz.ne')).mpr (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I z])
  have hgood_const : ∀ (a₀ b₀ : ℝ), a₀ ≤ b₀ →
      (∀ t ∈ Icc a₀ b₀, 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2) →
      Complex.exp (-Complex.I * (φ b₀ : ℂ)) * (v b₀ / (‖v b₀‖ : ℂ)) =
      Complex.exp (-Complex.I * (φ a₀ : ℂ)) * (v a₀ / (‖v a₀‖ : ℂ)) :=
    fun _ _ hab hgood => arc_good_const hv_cd hφ_hd hab hgood
  have hβ_zero_good : ∀ (t : ℝ), 0 ≤ t → t < 2 * Real.pi →
      (∀ k ∈ S, t ≤ (k : ℝ) * h ∨ ((k : ℝ) + 1) * h ≤ t) →
      ∑ k ∈ chainEnds, corr k * β_per k t = 0 := fun t h0 h2pi hall =>
    Finset.sum_eq_zero fun k hk => by
      have hkS : k ∈ S := (Finset.mem_filter.mp (hce_eq ▸ hk)).1
      obtain ⟨hk1, hkn⟩ := hS_pos k hkS
      rw [hβ_supp_Icc k t hk1 hkn h0 h2pi (hall k hkS), mul_zero]
  have hunit_at : ∀ g : ℕ, g ≤ n → g ∉ S →
      Complex.exp (-Complex.I * (φ ((g : ℝ) * h + h / 4) : ℂ)) *
        (v ((g : ℝ) * h + h / 4) / (‖v ((g : ℝ) * h + h / 4)‖ : ℂ)) = 1 := by
    intro g
    induction g using Nat.strong_induction_on with
    | ind g ih =>
      cases g with
      | zero =>
        intro _ _; simp only [Nat.cast_zero, zero_mul, zero_add]
        rw [hφ_eq, intervalIntegral.integral_same, add_zero]
        have hpos : 0 < ‖v (h / 4)‖ := lt_of_lt_of_le (by norm_num) (hgood_lb 0 hn_pos (fun h0 => by linarith [(hS_pos 0 h0).1]) (h / 4) ⟨by simp; linarith only [hh_pos], by simp; linarith only [hh_pos]⟩).le
        rw [hunit_div _ hpos, ← Complex.exp_add,
          show -Complex.I * (Complex.arg (v (h / 4)) : ℂ) + (Complex.arg (v (h / 4)) : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero]
      | succ g =>
        intro hg1 hns1
        have hnh : (n : ℝ) * h = 2 * Real.pi := by rw [hh_def]; exact mul_div_cancel₀ _ hnr_pos.ne'
        by_cases hprev : g ∉ S
        · -- Step across good arc `g → g + 1` (staying strictly in `[g h + h/4, (g+1) h - h/4]`)
          have hih := ih g (by omega) (by omega) hprev
          have hlo : (g : ℝ) * h + h / 4 ≤ ((g + 1 : ℕ) : ℝ) * h - h / 4 := by push_cast; linarith
          have hstep1 := hgood_const ((g : ℝ) * h + h / 4) (((g + 1 : ℕ) : ℝ) * h - h / 4) hlo fun t ht => by
            have hmem : t ∈ Icc ((g : ℝ) * h) (((g : ℝ) + 1) * h) := ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
            have hlow := hgood_lb g (by omega) hprev t hmem
            have hχ0 : χ_prod t = 0 := hχ_zero_good g t (by omega) hprev ht.1 (by push_cast at ht; linarith [ht.2])
            have hβ0 : ∑ k ∈ chainEnds, corr k * β_per k t = 0 := hβ_zero_good t (le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) (by linarith only [ht.1, hh_pos]))
              (by push_cast at ht; have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg1); nlinarith [ht.2])
              fun k hk => by
                rcases lt_or_gt_of_ne (show k ≠ g from fun he => hprev (he ▸ hk)) with hlt | hgt
                · right; have : (k : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast hlt); nlinarith [ht.1]
                · left; have : (g : ℝ) + 1 ≤ (k : ℝ) := (by exact_mod_cast hgt); push_cast at ht; nlinarith [ht.2]
            exact ⟨hlow, by rw [hψ'_eq, hf₀_eq, hg_raw_eq]; rw [hχ0, hβ0, ite_eq_right (by linarith)]; ring⟩
          -- Bridge across the vertex `[(g+1) h - h/4, (g+1) h + h/4]` (both `g` and `g+1` are good)
          have hstep2 := hgood_const (((g + 1 : ℕ) : ℝ) * h - h / 4) (((g + 1 : ℕ) : ℝ) * h + h / 4) (by linarith) fun t ht => by
            have hlow : 1 / 2 < ‖v t‖ := by
              by_cases hl : t ≤ ((g : ℝ) + 1) * h
              · exact hgood_lb g (by omega) hprev t ⟨by push_cast at ht; linarith [ht.1], hl⟩
              · push Not at hl
                by_cases hgn : g + 1 = n
                · have hgn_eq : ((g : ℝ) + 1) * h = 2 * Real.pi := by rw [← hnh]; congr 1; exact_mod_cast hgn
                  have hv0 := hgood_lb 0 hn_pos (fun h0 => by linarith only [(hS_pos 0 h0).1]) (t - 2 * Real.pi)
                    ⟨by simp only [Nat.cast_zero, zero_mul]; linarith only [hl, hgn_eq],
                     by simp only [Nat.cast_zero, zero_add, one_mul]; push_cast at ht; linarith only [ht.2, hgn_eq, hh_pos]⟩
                  rwa [show v (t - 2 * Real.pi) = v t by simpa only [sub_add_cancel] using (hv_per (t - 2 * Real.pi)).symm] at hv0
                · exact hgood_lb (g + 1) (by omega) hns1 t
                    ⟨by push_cast; linarith only [hl],
                     by push_cast at ht ⊢; linarith only [ht.2, hh_pos]⟩
            have hχ0 : χ_prod t = 0 := by
              have hprod1 : ∏ j ∈ S, (1 - arcChi j t) = 1 := Finset.prod_eq_one fun j hj => by
                obtain ⟨hj1, hjn⟩ := hS_pos j hj
                have hj_ne1 : j ≠ g := fun he => hprev (he ▸ hj)
                have hj_ne2 : j ≠ g + 1 := fun he => hns1 (he ▸ hj)
                by_cases hgn : g + 1 = n
                · have hj_lt : j + 1 < n := by omega
                  have ht_eq : arcChi j t = 0 := by
                    have hgn_eq : ((g : ℝ) + 1) * h = 2 * Real.pi := by rw [← hnh]; congr 1; exact_mod_cast hgn
                    by_cases hge2 : 2 * Real.pi ≤ t
                    · rw [show arcChi j t = arcChi j (t - 2 * Real.pi) by simpa only [sub_add_cancel] using (harc_per j (t - 2 * Real.pi))]
                      exact harc_zero_Icc j (t - 2 * Real.pi)
                        (by linarith only [hge2]) (by push_cast at ht; linarith only [ht.2, hgn_eq, hh_pos, hh_lt]) (Or.inl hj_lt)
                        (Or.inl (by have hj1r : (1 : ℝ) ≤ (j : ℝ) := (by exact_mod_cast hj1); push_cast at ht; nlinarith only [hj1r, hh_pos, ht.2, hgn_eq])) hj1 hjn
                    · exact harc_zero_Icc j t (by push_cast at ht; linarith only [ht.1, hgn_eq, hh_lt, hh_pos]) (le_of_not_ge hge2) (Or.inl hj_lt)
                        (Or.inr (by have hjgr : (j : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast (show j + 1 ≤ g by omega)); push_cast at ht; nlinarith only [hjgr, hh_pos, ht.1])) hj1 hjn
                  rw [ht_eq, sub_zero]
                · have h0 : 0 ≤ t := by push_cast at ht; have : (0 : ℝ) ≤ (g : ℝ) := (by positivity); nlinarith [ht.1]
                  have h2pi : t ≤ 2 * Real.pi := by push_cast at ht; have : (g : ℝ) + 2 ≤ (n : ℝ) := (by exact_mod_cast (show g + 2 ≤ n by omega)); nlinarith [ht.2]
                  have hwrap : h / 4 ≤ t ∧ t ≤ 2 * Real.pi - h / 4 :=
                    ⟨by push_cast at ht; have : (0 : ℝ) ≤ (g : ℝ) := (by positivity); nlinarith [ht.1],
                     by push_cast at ht; have : (g : ℝ) + 2 ≤ (n : ℝ) := (by exact_mod_cast (show g + 2 ≤ n by omega)); nlinarith [ht.2]⟩
                  have hout : t ≤ (j : ℝ) * h - h / 4 ∨ ((j : ℝ) + 1) * h + h / 4 ≤ t := by
                    rcases lt_or_gt_of_ne hj_ne1 with hlt | hgt
                    · right; have : (j : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast hlt); push_cast at ht; nlinarith [ht.1]
                    · left; have : (g : ℝ) + 2 ≤ (j : ℝ) := (by exact_mod_cast (show g + 2 ≤ j by omega)); push_cast at ht; nlinarith [ht.2]
                  rw [harc_zero_Icc j t h0 h2pi (Or.inr hwrap) hout hj1 hjn, sub_zero]
              rw [hχ_eq]; rw [hprod1, sub_self]
            have hβ0 : ∑ k ∈ chainEnds, corr k * β_per k t = 0 := Finset.sum_eq_zero fun k hk => by
              have hkS : k ∈ S := (Finset.mem_filter.mp (hce_eq ▸ hk)).1
              obtain ⟨hk1, hkn⟩ := hS_pos k hkS
              have hk_ne1 : k ≠ g := fun he => hprev (he ▸ hkS)
              have hk_ne2 : k ≠ g + 1 := fun he => hns1 (he ▸ hkS)
              have hzero_k : β_per k t = 0 := by
                by_cases h2pi : t < 2 * Real.pi
                · refine hβ_supp_Icc k t hk1 hkn (by push_cast at ht; have : (0 : ℝ) ≤ (g : ℝ) := (by positivity); nlinarith [ht.1]) h2pi ?_
                  rcases lt_or_gt_of_ne hk_ne1 with hlt | hgt
                  · right; have : (k : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast hlt); push_cast at ht; nlinarith [ht.1]
                  · left; have : (g : ℝ) + 2 ≤ (k : ℝ) := (by exact_mod_cast (show g + 2 ≤ k by omega)); push_cast at ht; nlinarith [ht.2]
                · push Not at h2pi
                  rw [show β_per k t = β_per k (t - 2 * Real.pi) by simpa using (hβ_per k (t - 2 * Real.pi))]
                  exact hβ_supp_Icc k (t - 2 * Real.pi) hk1 hkn (by linarith)
                    (by push_cast at ht; have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg1); nlinarith [ht.2])
                    (Or.inl (by have : (1 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk1); push_cast at ht; have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg1); nlinarith [ht.2]))
              rw [hzero_k, mul_zero]
            exact ⟨hlow, by rw [hψ'_eq, hf₀_eq, hg_raw_eq]; rw [hχ0, hβ0, ite_eq_right (by linarith)]; ring⟩
          exact hstep2.trans (hstep1.trans hih)
        · -- Step across a maximal bad chain ending at `g ∈ chainEnds`!
          push Not at hprev
          have hg_end : g ∈ chainEnds := by rw [hce_eq]; exact Finset.mem_filter.mpr ⟨hprev, hns1⟩
          obtain ⟨hcs_lt, hcs_ns, hcs_all⟩ := hcs_prop g hg_end
          set j := chainStart g
          have hih := ih j (by omega) (by omega) hcs_ns
          -- Advance from `j * h + h / 4` to `α_end g = (j+1) h - h/4`!
          have hj_step := hgood_const ((j : ℝ) * h + h / 4) (α_end g)
            (by rw [hα_end_eq]; linarith) fun t ht => by
            have hmem : t ∈ Icc ((j : ℝ) * h) (((j : ℝ) + 1) * h) := ⟨by linarith [ht.1], by rw [hα_end_eq] at ht; linarith [ht.2]⟩
            have hlow := hgood_lb j (by omega) hcs_ns t hmem
            have hχ0 : χ_prod t = 0 := hχ_zero_good j t (by omega) hcs_ns ht.1 (by rw [← hα_end_eq]; exact ht.2)
            have hβ0 : ∑ k ∈ chainEnds, corr k * β_per k t = 0 := hβ_zero_good t (le_trans (mul_nonneg (Nat.cast_nonneg j) hh_pos.le) (by linarith only [ht.1, hh_pos]))
              (by rw [hα_end_eq] at ht; have : (j : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show j + 1 ≤ n by omega)); nlinarith [ht.2])
              fun k hk => by
                rcases lt_or_gt_of_ne (show k ≠ j from fun he => hcs_ns (he ▸ hk)) with hlt | hgt
                · right; have : (k : ℝ) + 1 ≤ (j : ℝ) := (by exact_mod_cast hlt); nlinarith [ht.1]
                · left; have : (j : ℝ) + 1 ≤ (k : ℝ) := (by exact_mod_cast hgt); rw [hα_end_eq] at ht; nlinarith [ht.2]
            exact ⟨hlow, by rw [hψ'_eq, hf₀_eq, hg_raw_eq]; rw [hχ0, hβ0, ite_eq_right (by linarith)]; ring⟩
          have hα_aligned : Complex.exp (-Complex.I * (φ (α_end g) : ℂ)) * (v (α_end g) / (‖v (α_end g)‖ : ℂ)) = 1 :=
            hj_step.trans hih
          -- Compute `∫_{α_end g}^{β_end g} ψ' = ∫_{α_end g}^{β_end g} f₀ + corr g` (only `k = g` is nonzero on `[α_end g, β_end g]`)!
          have hint_eq : ∫ t in α_end g..β_end g, ψ' t = (∫ t in α_end g..β_end g, f₀ t) + corr g := by
            have hle : α_end g ≤ β_end g := by rw [hα_end_eq, hβ_end_eq]; have : (j : ℝ) ≤ (g : ℝ) := (by exact_mod_cast hcs_lt.le); nlinarith
            have hsum_int : (∫ t in α_end g..β_end g, ∑ k ∈ chainEnds, corr k * β_per k t) = corr g := by
              have honly : ∀ k ∈ chainEnds, k ≠ g → ∫ t in α_end g..β_end g, corr k * β_per k t = 0 := fun k hk hne => by
                have hkS : k ∈ S := (Finset.mem_filter.mp (hce_eq ▸ hk)).1
                obtain ⟨hk1, hkn⟩ := hS_pos k hkS
                have hnot : k ≤ j ∨ g + 1 ≤ k := by
                  by_contra hc; push Not at hc
                  have hk_in : k ∈ S := hcs_all k hc.1 (by omega)
                  have hk1_in : k + 1 ∈ S := hcs_all (k + 1) (by omega) (by omega)
                  have hk_f : k ∈ S.filter (fun m => m + 1 ∉ S) := by rwa [← hce_eq]
                  exact (Finset.mem_filter.mp hk_f).2 hk1_in
                have hzero_t : ∀ t ∈ Icc (α_end g) (β_end g), β_per k t = 0 := fun t ht => by
                  by_cases h2pi : t < 2 * Real.pi
                  · refine hβ_supp_Icc k t hk1 hkn (by rw [hα_end_eq] at ht; have : (0 : ℝ) ≤ (j : ℝ) := (by positivity); nlinarith [ht.1]) h2pi ?_
                    rcases hnot with hl | hr
                    · right; have : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hl 1
                      have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hl
                      by_cases hkj : k = j
                      · exfalso; exact hcs_ns (hkj ▸ hkS)
                      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k < j by omega)
                        rw [hα_end_eq] at ht; nlinarith [ht.1]
                    · left; have : (g : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hr
                      by_cases hkg : k = g + 1
                      · exfalso; exact hns1 (hkg ▸ hkS)
                      · have : (g : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show g + 2 ≤ k by omega)
                        rw [hβ_end_eq] at ht; nlinarith [ht.2]
                  · push Not at h2pi
                    rw [show β_per k t = β_per k (t - 2 * Real.pi) by simpa using (hβ_per k (t - 2 * Real.pi))]
                    exact hβ_supp_Icc k (t - 2 * Real.pi) hk1 hkn (by linarith)
                      (by rw [hβ_end_eq] at ht; have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg1); nlinarith [ht.2])
                      (Or.inl (by have : (1 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk1); rw [hβ_end_eq] at ht; have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg1); nlinarith [ht.2]))
                rw [intervalIntegral.integral_congr fun t ht => by
                  have := hzero_t t (by rwa [uIcc_of_le hle] at ht); rw [this, mul_zero], intervalIntegral.integral_zero]
              have hg_int : ∫ t in α_end g..β_end g, corr g * β_per g t = corr g := by
                have ⟨hg1', hgn'⟩ := hS_pos g hprev
                have hleL : α_end g ≤ (g : ℝ) * h := by
                  rw [hα_end_eq]
                  have hjg : (j : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast (show j + 1 ≤ g by omega))
                  nlinarith only [hjg, hh_pos]
                have hL : ∫ t in α_end g..((g : ℝ) * h), corr g * β_per g t = 0 := by
                  have hcongr : ∫ t in α_end g..((g : ℝ) * h), corr g * β_per g t = ∫ _t in α_end g..((g : ℝ) * h), (0 : ℝ) :=
                    intervalIntegral.integral_congr fun t ht => by
                      rw [uIcc_of_le hleL] at ht
                      have h2pi : t < 2 * Real.pi := lt_of_le_of_lt ht.2 (by
                        have hgn_lt : (g : ℝ) < (n : ℝ) := (by exact_mod_cast hgn')
                        nlinarith only [hgn_lt, hh_pos, hnh])
                      have h0t : 0 ≤ t := by
                        rw [hα_end_eq] at ht
                        have h0j : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
                        nlinarith only [h0j, hh_pos, ht.1]
                      rw [hβ_supp_Icc g t hg1' hgn' h0t h2pi (Or.inl ht.2), mul_zero]
                  rw [hcongr, intervalIntegral.integral_zero]
                have hR : ∫ t in (((g : ℝ) + 1) * h)..(β_end g), corr g * β_per g t = 0 := by
                  rw [intervalIntegral.integral_of_le (by rw [hβ_end_eq]; linarith only [hh_pos])]
                  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
                  by_cases h2pi : t < 2 * Real.pi
                  · have h0t : 0 ≤ t := le_trans (mul_nonneg (by positivity) hh_pos.le) ht.1.le
                    rw [hβ_supp_Icc g t hg1' hgn' h0t h2pi (Or.inr ht.1.le), mul_zero]
                  · push Not at h2pi
                    have hgn_le : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega))
                    have hg1r : (1 : ℝ) ≤ (g : ℝ) := (by exact_mod_cast hg1')
                    rw [show β_per g t = β_per g (t - 2 * Real.pi) by simpa only [sub_add_cancel] using (hβ_per g (t - 2 * Real.pi)),
                      hβ_supp_Icc g (t - 2 * Real.pi) hg1' hgn' (by linarith only [h2pi])
                        (by rw [hβ_end_eq] at ht; nlinarith only [hgn_le, hh_pos, hnh, ht.2, hh_lt])
                        (Or.inl (by rw [hβ_end_eq] at ht; nlinarith only [hg1r, hgn_le, hh_pos, hnh, ht.2])), mul_zero]
                have hc_g : Continuous (fun t => corr g * β_per g t) := continuous_const.mul (hβ_cd g hg1' hgn').continuous
                have ha1 := intervalIntegral.integral_add_adjacent_intervals
                  (f := fun t => corr g * β_per g t)
                  (hc_g.intervalIntegrable (μ := volume) (α_end g) ((g : ℝ) * h))
                  (hc_g.intervalIntegrable (μ := volume) ((g : ℝ) * h) (((g : ℝ) + 1) * h))
                have ha2 := intervalIntegral.integral_add_adjacent_intervals
                  (f := fun t => corr g * β_per g t)
                  (hc_g.intervalIntegrable (μ := volume) (α_end g) (((g : ℝ) + 1) * h))
                  (hc_g.intervalIntegrable (μ := volume) (((g : ℝ) + 1) * h) (β_end g))
                rw [intervalIntegral.integral_const_mul (a := (g : ℝ) * h) (b := ((g : ℝ) + 1) * h) (corr g) (β_per g), hβ_int g hg1' hgn', mul_one] at ha1
                linarith only [ha1, ha2, hL, hR]
              have hsum_cT : ∀ T : Finset ℕ, T ⊆ chainEnds → Continuous (fun t => ∑ m ∈ T, corr m * β_per m t) := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simpa using continuous_const
                | @insert k U hk ihU =>
                  obtain ⟨hk1, hkn⟩ := hS_pos k (Finset.mem_filter.mp (hce_eq ▸ hT (Finset.mem_insert_self k U))).1
                  have hcongr : (fun t => ∑ m ∈ insert k U, corr m * β_per m t) =
                      fun t => corr k * β_per k t + ∑ m ∈ U, corr m * β_per m t := funext fun t => Finset.sum_insert hk
                  rw [hcongr]
                  exact (continuous_const.mul (hβ_cd k hk1 hkn).continuous).add (ihU ((Finset.subset_insert k U).trans hT))
              have hfin_s : ∀ T : Finset ℕ, T ⊆ chainEnds →
                  (∫ t in α_end g..β_end g, ∑ k ∈ T, corr k * β_per k t) =
                  ∑ k ∈ T, ∫ t in α_end g..β_end g, corr k * β_per k t := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simp
                | @insert k U hk ihU =>
                  obtain ⟨hk1, hkn⟩ := hS_pos k (Finset.mem_filter.mp (hce_eq ▸ hT (Finset.mem_insert_self k U))).1
                  have hck : Continuous (fun t => corr k * β_per k t) := continuous_const.mul (hβ_cd k hk1 hkn).continuous
                  have hcU := hsum_cT U ((Finset.subset_insert k U).trans hT)
                  have hcongr : (fun t => ∑ m ∈ insert k U, corr m * β_per m t) =
                      fun t => corr k * β_per k t + ∑ m ∈ U, corr m * β_per m t := funext fun t => Finset.sum_insert hk
                  rw [hcongr, Finset.sum_insert hk,
                    intervalIntegral.integral_add (f := fun t => corr k * β_per k t) (g := fun t => ∑ m ∈ U, corr m * β_per m t)
                      (hck.intervalIntegrable _ _) (hcU.intervalIntegrable _ _),
                    ihU ((Finset.subset_insert k U).trans hT)]
              rw [hfin_s chainEnds Subset.rfl, Finset.sum_eq_single g (fun k hk hne => honly k hk hne) (fun h => absurd hg_end h), hg_int]
            have hcongr_ψ : (fun t => ψ' t) = fun t => f₀ t + ∑ k ∈ chainEnds, corr k * β_per k t := funext hψ'_eq
            have hsum_c : Continuous (fun t => ∑ k ∈ chainEnds, corr k * β_per k t) := by
              have hsum_cT : ∀ T : Finset ℕ, T ⊆ chainEnds → Continuous (fun t => ∑ m ∈ T, corr m * β_per m t) := by
                intro T hT
                induction T using Finset.induction_on with
                | empty => simpa using continuous_const
                | @insert k U hk ihU =>
                  obtain ⟨hk1, hkn⟩ := hS_pos k (Finset.mem_filter.mp (hce_eq ▸ hT (Finset.mem_insert_self k U))).1
                  have hcongr : (fun t => ∑ m ∈ insert k U, corr m * β_per m t) =
                      fun t => corr k * β_per k t + ∑ m ∈ U, corr m * β_per m t := funext fun t => Finset.sum_insert hk
                  rw [hcongr]
                  exact (continuous_const.mul (hβ_cd k hk1 hkn).continuous).add (ihU ((Finset.subset_insert k U).trans hT))
              exact hsum_cT chainEnds Subset.rfl
            rw [hcongr_ψ, intervalIntegral.integral_add (f := f₀) (g := fun t => ∑ k ∈ chainEnds, corr k * β_per k t)
              (hf₀_cd.continuous.intervalIntegrable _ _) (hsum_c.intervalIntegrable _ _), hsum_int]
          have hφ_diff : φ (β_end g) - φ (α_end g) = (∫ t in α_end g..β_end g, f₀ t) + corr g := by
            have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := ψ')
              (hψ'_cd.continuous.intervalIntegrable (μ := volume) (h / 4) (α_end g))
              (hψ'_cd.continuous.intervalIntegrable (μ := volume) (α_end g) (β_end g))
            rw [hφ_eq, hφ_eq]; linarith only [ha, hint_eq]
          have hvα_pos : 0 < ‖v (α_end g)‖ := lt_of_lt_of_le (by norm_num)
            (hgood_lb j (by omega) hcs_ns (α_end g) ⟨by rw [hα_end_eq]; linarith only [hh_pos], by rw [hα_end_eq]; linarith only [hh_pos]⟩).le
          have hvβ_pos : 0 < ‖v (β_end g)‖ := by
            by_cases hgn : g + 1 = n
            · have hgn_eq : ((g : ℝ) + 1) * h = 2 * Real.pi := by rw [← hnh]; congr 1; exact_mod_cast hgn
              have hv0 := hgood_lb 0 hn_pos (fun h0 => by linarith only [(hS_pos 0 h0).1]) (h / 4)
                ⟨by simp only [Nat.cast_zero, zero_mul]; linarith only [hh_pos],
                 by simp only [Nat.cast_zero, zero_add, one_mul]; linarith only [hh_pos]⟩
              rw [show β_end g = 2 * Real.pi + h / 4 by rw [hβ_end_eq, hgn_eq],
                show v (2 * Real.pi + h / 4) = v (h / 4) by rw [add_comm, hv_per (h / 4)]]; linarith only [hv0]
            · exact lt_of_lt_of_le (by norm_num)
                (hgood_lb (g + 1) (by omega) hns1 (β_end g)
                  ⟨by rw [hβ_end_eq]; push_cast; linarith only [hh_pos],
                   by rw [hβ_end_eq]; push_cast; linarith only [hh_pos]⟩).le
          have heα : Complex.exp (-Complex.I * (φ (α_end g) : ℂ)) = Complex.exp (-Complex.I * (Complex.arg (v (α_end g)) : ℂ)) := by
            rw [hunit_div _ hvα_pos] at hα_aligned
            have := congr_arg (· * Complex.exp (-Complex.I * (Complex.arg (v (α_end g)) : ℂ))) hα_aligned
            rw [mul_assoc, ← Complex.exp_add, show (Complex.arg (v (α_end g)) : ℂ) * Complex.I + -Complex.I * (Complex.arg (v (α_end g)) : ℂ) = 0 by ring,
              Complex.exp_zero, mul_one, one_mul] at this
            exact this
          have hexp_shift : Complex.exp (-Complex.I * (φ (β_end g) : ℂ)) = Complex.exp (-Complex.I * (Complex.arg (v (β_end g)) : ℂ)) := by
            have h2pi : Complex.exp (-Complex.I * ((2 * Real.pi * (round (Δ_raw g / (2 * Real.pi)) : ℝ) : ℝ) : ℂ)) = 1 := by
              rw [show -Complex.I * ((2 * Real.pi * (round (Δ_raw g / (2 * Real.pi)) : ℝ) : ℝ) : ℂ) =
                  ((-round (Δ_raw g / (2 * Real.pi)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
                Complex.exp_int_mul_two_pi_mul_I]
            have hφβ : φ (β_end g) = φ (α_end g) + (Complex.arg (v (β_end g)) - Complex.arg (v (α_end g))) -
                2 * Real.pi * (round (Δ_raw g / (2 * Real.pi)) : ℝ) := by
              rw [hcorr_eq g] at hφ_diff
              linarith only [hφ_diff, hΔ_raw_eq g]
            rw [hφβ, show -Complex.I * ((φ (α_end g) + (Complex.arg (v (β_end g)) - Complex.arg (v (α_end g))) -
                  2 * Real.pi * (round (Δ_raw g / (2 * Real.pi)) : ℝ) : ℝ) : ℂ) =
                -Complex.I * (φ (α_end g) : ℂ) + (-Complex.I * (Complex.arg (v (β_end g)) : ℂ) -
                  -Complex.I * (Complex.arg (v (α_end g)) : ℂ)) -
                (-Complex.I * ((2 * Real.pi * (round (Δ_raw g / (2 * Real.pi)) : ℝ) : ℝ) : ℂ)) by push_cast; ring,
              Complex.exp_sub, h2pi, div_one, Complex.exp_add, heα, Complex.exp_sub]
            field_simp [Complex.exp_ne_zero _]
          have hβ_eq : ((g + 1 : ℕ) : ℝ) * h + h / 4 = β_end g := by rw [hβ_end_eq]; push_cast; ring
          rw [hβ_eq, hexp_shift, hunit_div _ hvβ_pos, ← Complex.exp_add,
            show -Complex.I * (Complex.arg (v (β_end g)) : ℂ) + (Complex.arg (v (β_end g)) : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero]
  exact hunit_at

lemma arc_align_core {n : ℕ} (hn_ge : 24 ≤ n)
    {v : ℝ → ℂ} {a₁ : ℝ → ℝ} {ρ : ℝ}
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (hv_per : Function.Periodic v (2 * Real.pi))
    (S : Finset ℕ) (hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hgood_lb : ∀ k < n, k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), 1 / 2 < ‖v θ‖)
    (χ_prod : ℝ → ℝ)
    (hχ_per : Function.Periodic χ_prod (2 * Real.pi))
    (hχ_zero_good : ∀ (k : ℕ) (θ : ℝ), k < n → k ∉ S →
      (k : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ →
      θ ≤ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 → χ_prod θ = 0)
    (g_raw f₀ : ℝ → ℝ)
    (hg_raw_eq : ∀ θ, g_raw θ = if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2)
    (hf₀_eq : ∀ θ, f₀ θ = (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ))
    (chainEnds : Finset ℕ) (hce_eq : chainEnds = S.filter (fun k => k + 1 ∉ S))
    (corr : ℕ → ℝ)
    (β_per : ℕ → ℝ → ℝ)
    (hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) → β_per k θ = 0)
    (hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi))
    (ψ' φ : ℝ → ℝ)
    (hψ'_eq : ∀ θ, ψ' θ = f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ)
    (hunit_at : ∀ g : ℕ, g ≤ n → g ∉ S → Complex.exp (-Complex.I * (φ ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) : ℂ)) * (v ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) / (‖v ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4)‖ : ℂ)) = 1) :
    ∀ (g : ℕ), g ≤ n → g ∉ S →
      ∀ θ ∈ Icc ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) (((g : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4),
      Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ) := by
  set h : ℝ := 2 * Real.pi / (n : ℝ) with hh_def
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hh_lt : 3 * h / 4 < Real.pi := by
    have h24 : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h1 : h ≤ 2 * Real.pi / 24 := by rw [hh_def]; exact div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi) (by norm_num) h24
    linarith only [h1, Real.pi_pos]
  have hgood_const : ∀ (a₀ b₀ : ℝ), a₀ ≤ b₀ →
      (∀ t ∈ Icc a₀ b₀, 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2) →
      Complex.exp (-Complex.I * (φ b₀ : ℂ)) * (v b₀ / (‖v b₀‖ : ℂ)) =
      Complex.exp (-Complex.I * (φ a₀ : ℂ)) * (v a₀ / (‖v a₀‖ : ℂ)) :=
    fun _ _ hab hgood => arc_good_const hv_cd hφ_hd hab hgood
  intro g hg hns θ hθ
  have hnh : (n : ℝ) * h = 2 * Real.pi := by dsimp only [h]; exact mul_div_cancel₀ _ hnr_pos.ne'
  have hpos : 0 < ‖v θ‖ := by
    by_cases hgn : g = n
    · subst hgn
      have hv_lb := hgood_lb 0 hn_pos (fun h0 => by linarith only [(hS_pos 0 h0).1]) (θ - 2 * Real.pi)
        ⟨by simp only [Nat.cast_zero, zero_mul]; linarith only [hθ.1, hnh, hh_pos],
         by simp only [Nat.cast_zero, zero_add, one_mul]; linarith only [hθ.2, hnh, hh_pos]⟩
      have hveq : v (θ - 2 * Real.pi) = v θ := by simpa only [sub_add_cancel] using (hv_per (θ - 2 * Real.pi)).symm
      rw [hveq] at hv_lb; linarith only [hv_lb]
    · have hglt : g < n := lt_of_le_of_ne hg hgn
      have hv_lb := hgood_lb g hglt hns θ ⟨by linarith only [hθ.1, hh_pos], by linarith only [hθ.2, hh_pos]⟩
      linarith only [hv_lb]
  have hst := hgood_const ((g : ℝ) * h + h / 4) θ hθ.1 fun t ht => by
    have hlow : 1 / 2 < ‖v t‖ := by
      by_cases hgn : g = n
      · subst hgn
        have hv_lb := hgood_lb 0 hn_pos (fun h0 => by linarith only [(hS_pos 0 h0).1]) (t - 2 * Real.pi)
          ⟨by simp only [Nat.cast_zero, zero_mul]; linarith only [ht.1, hnh, hh_pos],
           by simp only [Nat.cast_zero, zero_add, one_mul]; linarith only [ht.2, hθ.2, hnh, hh_pos]⟩
        have hveq : v (t - 2 * Real.pi) = v t := by simpa only [sub_add_cancel] using (hv_per (t - 2 * Real.pi)).symm
        rwa [hveq] at hv_lb
      · exact hgood_lb g (lt_of_le_of_ne hg hgn) hns t ⟨by linarith only [ht.1, hh_pos], by linarith only [ht.2, hθ.2, hh_pos]⟩
    have hχ0 : χ_prod t = 0 := by
      by_cases hgn : g = n
      · subst hgn
        have h1 := hχ_zero_good 0 (t - 2 * Real.pi) hn_pos (fun h0 => by linarith only [(hS_pos 0 h0).1])
          (by simp only [Nat.cast_zero, zero_mul, zero_add]; linarith only [ht.1, hnh])
          (by simp only [Nat.cast_zero, zero_add, one_mul]; linarith only [ht.2, hθ.2, hnh])
        have hpeq : χ_prod (t - 2 * Real.pi) = χ_prod t := by simpa only [sub_add_cancel] using (hχ_per (t - 2 * Real.pi)).symm
        exact hpeq.symm.trans h1
      · exact hχ_zero_good g t (lt_of_le_of_ne hg hgn) hns ht.1 (by linarith only [ht.2, hθ.2])
    have hβ0 : ∑ k ∈ chainEnds, corr k * β_per k t = 0 := Finset.sum_eq_zero fun k hk => by
      have hkS : k ∈ S := (Finset.mem_filter.mp (hce_eq ▸ hk)).1
      obtain ⟨hk1, hkn⟩ := hS_pos k hkS
      have hz : β_per k t = 0 := by
        by_cases h2pi : t < 2 * Real.pi
        · have ht_nn : 0 ≤ t := by
            have hgh := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hh_pos.le
            linarith only [hgh, ht.1, hh_pos]
          refine hβ_supp_Icc k t hk1 hkn ht_nn h2pi ?_
          rcases lt_or_gt_of_ne (show k ≠ g from fun he => hns (he ▸ hkS)) with hlt | hgt
          · right
            have hkg : (k : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast (show k + 1 ≤ g by omega)
            nlinarith only [hkg, hh_pos, ht.1]
          · left
            have hgk : (g : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show g + 1 ≤ k by omega)
            nlinarith only [hgk, hh_pos, ht.2, hθ.2]
        · push Not at h2pi
          have hgn : g = n := by
            by_contra hne
            have h1 : (g : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show g + 1 ≤ n by omega)
            nlinarith only [h1, hh_pos, hnh, ht.2, hθ.2, h2pi]
          subst hgn
          have hpeq : β_per k t = β_per k (t - 2 * Real.pi) := by simpa only [sub_add_cancel] using hβ_per k (t - 2 * Real.pi)
          rw [hpeq]
          refine hβ_supp_Icc k (t - 2 * Real.pi) hk1 hkn
            (by linarith only [h2pi])
            (by linarith only [ht.2, hθ.2, hnh, hh_lt, hh_pos])
            (Or.inl ?_)
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith only [hk1r, hh_pos, hnh, ht.2, hθ.2]
      rw [hz, mul_zero]
    exact ⟨hlow, by rw [hψ'_eq, hf₀_eq, hg_raw_eq]; rw [hχ0, hβ0, ite_eq_right (by linarith)]; ring⟩
  have h1 := hst.trans (hunit_at g hg hns)
  rw [← mul_div_assoc] at h1
  exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hpos.ne')).mp h1


lemma arc_good_left_bd {s ρ Mβ : ℝ} (hs : 1 ≤ s) (hρ : 4 ≤ ρ) {n : ℕ} (hn_ge : 24 ≤ n)
    {v : ℝ → ℂ} {a₁ : ℝ → ℝ}
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (hv17 : ∀ θ : ℝ, ‖v θ‖ ^ 2 ≤ 17)
    (Dv : ℝ → ℂ) (hDv_c : Continuous Dv)
    (S : Finset ℕ) (hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hgood_lb : ∀ k < n, k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), 1 / 2 < ‖v θ‖)
    (arcChi : ℕ → ℝ → ℝ)
    (harc_one : ∀ (k : ℕ) (θ : ℝ), (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 16 ≤ θ →
      θ ≤ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 16 → arcChi k θ = 1)
    (harc_zero_Icc : ∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
      (k + 1 < n ∨ (2 * Real.pi / (n : ℝ)) / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - (2 * Real.pi / (n : ℝ)) / 4) →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 ∨
        ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ) →
      1 ≤ k → k < n → arcChi k θ = 0)
    (χ_prod : ℝ → ℝ) (hχ_eq : ∀ θ, χ_prod θ = 1 - ∏ k ∈ S, (1 - arcChi k θ))
    (g_raw f₀ : ℝ → ℝ)
    (hg_raw_eq : ∀ θ, g_raw θ = if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2)
    (hf₀_eq : ∀ θ, f₀ θ = (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ))
    (hf₀_aerr : ∀ θ : ℝ, (a₁ θ - ρ⁻¹ * f₀ θ) ^ 2 ≤ 4 * ‖Dv θ‖ ^ 2)
    (chainEnds : Finset ℕ) (hce_eq : chainEnds = S.filter (fun k => k + 1 ∉ S))
    (corr : ℕ → ℝ) (hcorr_bd : ∀ k, |corr k| ≤ Real.pi)
    (β₀ : ℝ → ℝ) (hMβ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β₀ t‖ ≤ Mβ)
    (β_per : ℕ → ℝ → ℝ)
    (hβ_eq : ∀ k θ, β_per k θ = (2 * Real.pi / (n : ℝ))⁻¹ * β₀ ((θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) - (k : ℝ) * (2 * Real.pi / (n : ℝ))) / (2 * Real.pi / (n : ℝ))))
    (hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) → β_per k θ = 0)
    (hβ_cd : ∀ k, 1 ≤ k → k < n → ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (β_per k))
    (hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi))
    (ψ' φ : ℝ → ℝ)
    (hψ'_eq : ∀ θ, ψ' θ = f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ)
    (halign_pt : ∀ (g : ℕ), g ≤ n → g ∉ S →
      ∀ θ ∈ Icc ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) (((g : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4),
      Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ))
    (E_fn : ℝ → ℝ)
    (hE_eq : ∀ θ, E_fn θ = ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 + ‖Dv θ‖ ^ 2 + (a₁ θ - ρ⁻¹ * deriv φ θ) ^ 2)
    (hE_c : Continuous E_fn)
    (hℓ_lo : 1 ≤ ρ * (2 * Real.pi / (n : ℝ)))
    (hℓ_hi : ρ * (2 * Real.pi / (n : ℝ)) ≤ 2)
    (g : ℕ) (hg : g ∈ Finset.range n) (hgS : g ∉ S) :
    let h := 2 * Real.pi / (n : ℝ)
    let Cβ := (max Mβ 1) ^ 2
    ρ * (∫ θ in ((g : ℝ) * h)..((g : ℝ) * h + h / 4), E_fn θ) ≤
      5 * (ρ * ∫ θ in ((g : ℝ) * h)..((g : ℝ) * h + h / 4), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) +
      (if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then 18 else 0) := by
  intro h _Cβ
  have hh_def : h = 2 * Real.pi / (n : ℝ) := rfl
  rw [← hh_def] at hgood_lb harc_one harc_zero_Icc hβ_eq hβ_supp_Icc halign_pt hℓ_lo hℓ_hi
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hnh : (n : ℝ) * h = 2 * Real.pi := by rw [hh_def]; exact mul_div_cancel₀ _ hnr_pos.ne'
  have hgood_const : ∀ (a₀ b₀ : ℝ), a₀ ≤ b₀ →
      (∀ t ∈ Icc a₀ b₀, 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2) →
      Complex.exp (-Complex.I * (φ b₀ : ℂ)) * (v b₀ / (‖v b₀‖ : ℂ)) =
      Complex.exp (-Complex.I * (φ a₀ : ℂ)) * (v a₀ / (‖v a₀‖ : ℂ)) :=
    fun _ _ hab hgood => arc_good_const hv_cd hφ_hd hab hgood
  have hg_lt : g < n := Finset.mem_range.mp hg
  have hD_arc_c : Continuous (fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
    (hDv_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hv_cd.continuous.norm.pow 2)).pow 2))
  have hβ_zero_on : ∀ θ ∈ Icc ((g : ℝ) * h) (((g : ℝ) + 1) * h), ∑ k ∈ chainEnds, corr k * β_per k θ = 0 := fun θ hθ =>
    Finset.sum_eq_zero fun k hk => by
      have hkS : k ∈ S := (Finset.mem_filter.mp (hce_eq ▸ hk)).1
      obtain ⟨hk1, hkn⟩ := hS_pos k hkS
      have hz : β_per k θ = 0 := by
        by_cases h2pi : θ < 2 * Real.pi
        · refine hβ_supp_Icc k θ hk1 hkn (le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) hθ.1) h2pi ?_
          rcases lt_or_gt_of_ne (show k ≠ g from fun he => hgS (he ▸ hkS)) with hlt | hgt
          · right; have hkg : (k : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast (show k + 1 ≤ g by omega)); nlinarith only [hkg, hh_pos, hθ.1]
          · left; have hgk : (g : ℝ) + 1 ≤ (k : ℝ) := (by exact_mod_cast (show g + 1 ≤ k by omega)); nlinarith only [hgk, hh_pos, hθ.2]
        · push Not at h2pi
          rw [show θ = 2 * Real.pi from le_antisymm (by have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg_lt); nlinarith [hθ.2]) h2pi,
            show β_per k (2 * Real.pi) = β_per k 0 by simpa using hβ_per k 0]
          exact hβ_supp_Icc k 0 hk1 hkn le_rfl (by positivity) (Or.inl (by positivity))
      rw [hz, mul_zero]
  by_cases hL : (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S)
  · rw [ite_eq_left hL]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : (g : ℝ) * h ≤ (g : ℝ) * h + h / 4)
      (f := E_fn) (g := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) + 36)
      (hE_c.intervalIntegrable _ _)
      (((continuous_const.mul hD_arc_c).add continuous_const).intervalIntegrable _ _) fun θ hθ => by
        rw [hE_eq]; rw [(hφ_hd θ).deriv]
        have hψ_f : ψ' θ = f₀ θ := by rw [hψ'_eq]; rw [hβ_zero_on θ ⟨hθ.1, by linarith only [hθ.2, hh_pos]⟩, add_zero]
        rw [hψ_f]
        have hn : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ‖ ≤ 5 := by
          rw [norm_mul, show -Complex.I * (φ θ : ℂ) = (-(φ θ) : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]; nlinarith only [hv17 θ, norm_nonneg (v θ)]
        have := norm_sub_le (Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ) 1
        rw [norm_one] at this
        have h6 : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ≤ 6 := by linarith only [this, hn]
        have hu36 : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 ≤ 36 := by
          calc ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 ≤ 6 ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h6 2
            _ = 36 := by norm_num
        nlinarith only [hs, hf₀_aerr θ, hu36, sq_nonneg ‖Dv θ‖, sq_nonneg (1 - ‖v θ‖ ^ 2)]
    rw [intervalIntegral.integral_add (f := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) (g := fun _ => (36 : ℝ))
        ((continuous_const.mul hD_arc_c).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hρ_pos.le
    rw [mul_add] at hmul
    have h9 : ρ * (h / 4 * 36) = 9 * (ρ * h) := by ring
    have h9' : ρ * (h / 4 * 36) ≤ 18 := by linarith only [h9, hℓ_hi]
    linarith only [hmul, h9']
  · rw [ite_eq_right hL, add_zero]
    have hχ_0_L : ∀ θ ∈ Icc ((g : ℝ) * h) ((g : ℝ) * h + h / 4), χ_prod θ = 0 := fun θ hθ => by
      have hprod1 : ∏ j ∈ S, (1 - arcChi j θ) = 1 := Finset.prod_eq_one fun j hj => by
        obtain ⟨hj1, hjn⟩ := hS_pos j hj
        have hne1 : j ≠ g := fun he => hgS (he ▸ hj)
        have hne2 : j ≠ g - 1 := fun he => hL (Or.inl ⟨by omega, he ▸ hj⟩)
        have hwrap : j + 1 < n ∨ (h / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - h / 4) := by
          by_cases hg0 : g = 0
          · have hne_last : j ≠ n - 1 := fun he => hL (Or.inr ⟨hg0, he ▸ hj⟩)
            exact Or.inl (by omega)
          · exact Or.inr ⟨by have h1g : (1 : ℝ) ≤ (g : ℝ) := (by exact_mod_cast (show 1 ≤ g by omega)); nlinarith only [h1g, hh_pos, hθ.1],
              by have hgn' : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega)); nlinarith only [hgn', hh_pos, hnh, hθ.2]⟩
        have hout : θ ≤ (j : ℝ) * h - h / 4 ∨ ((j : ℝ) + 1) * h + h / 4 ≤ θ := by
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · right; have hjg' : (j : ℝ) + 2 ≤ (g : ℝ) := (by exact_mod_cast (show j + 2 ≤ g by omega))
            nlinarith only [hjg', hh_pos, hθ.1]
          · left; have hgj' : (g : ℝ) + 1 ≤ (j : ℝ) := (by exact_mod_cast (show g + 1 ≤ j by omega)); nlinarith only [hgj', hh_pos, hθ.2]
        rw [harc_zero_Icc j θ (le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) (by linarith only [hθ.1, hh_pos])) (by have hgn' : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega)); nlinarith only [hgn', hh_pos, hnh, hθ.2]) hwrap hout hj1 hjn, sub_zero]
      rw [hχ_eq]; rw [hprod1, sub_self]
    have hal_g : ∀ θ ∈ Icc ((g : ℝ) * h) ((g : ℝ) * h + h / 4), Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ) := fun θ hθ => by
      have ha_end := halign_pt g hg_lt.le hgS ((g : ℝ) * h + h / 4) ⟨le_rfl, by linarith only [hh_pos]⟩
      have hlow_pt : ∀ t ∈ Icc ((g : ℝ) * h) ((g : ℝ) * h + h / 4), 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2 := fun t ht => by
        have hl := hgood_lb g hg_lt hgS t ⟨ht.1, by linarith only [ht.2, hh_pos]⟩
        exact ⟨hl, by rw [hψ'_eq, hf₀_eq, hg_raw_eq, hχ_0_L t ht, hβ_zero_on t ⟨ht.1, by linarith only [ht.2, hh_pos]⟩, ite_eq_right (not_le_of_gt (lt_trans (by norm_num : (1 / 4 : ℝ) < 1 / 2) hl))]; ring⟩
      have hconst := hgood_const θ ((g : ℝ) * h + h / 4) hθ.2 fun t ht => hlow_pt t ⟨by linarith only [hθ.1, ht.1], ht.2⟩
      have hpos : 0 < ‖v θ‖ := by linarith only [(hlow_pt θ hθ).1]
      have hpos2 : 0 < ‖v ((g : ℝ) * h + h / 4)‖ := by linarith only [(hlow_pt _ ⟨by linarith only [hh_pos], le_rfl⟩).1]
      have h1 : Complex.exp (-Complex.I * (φ ((g : ℝ) * h + h / 4) : ℂ)) * (v ((g : ℝ) * h + h / 4) / (‖v ((g : ℝ) * h + h / 4)‖ : ℂ)) = 1 := by
        rw [← mul_div_assoc, ha_end, div_self (Complex.ofReal_ne_zero.mpr hpos2.ne')]
      exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hpos.ne')).mp (by rw [mul_div_assoc]; exact hconst.symm.trans h1)
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : (g : ℝ) * h ≤ (g : ℝ) * h + h / 4)
      (f := E_fn) (g := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2))
      (hE_c.intervalIntegrable _ _)
      ((continuous_const.mul hD_arc_c).intervalIntegrable _ _) fun θ hθ => by
        rw [hE_eq]; rw [(hφ_hd θ).deriv]
        have hψ_f : ψ' θ = f₀ θ := by rw [hψ'_eq]; rw [hβ_zero_on θ ⟨hθ.1, by linarith only [hθ.2, hh_pos]⟩, add_zero]
        rw [hψ_f, hal_g θ hθ, show (‖v θ‖ : ℂ) - 1 = ((‖v θ‖ - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hv1 : (‖v θ‖ - 1) ^ 2 ≤ (1 - ‖v θ‖ ^ 2) ^ 2 := by nlinarith only [norm_nonneg (v θ)]
        nlinarith only [hs, hv1, hf₀_aerr θ, sq_nonneg ‖Dv θ‖, sq_nonneg (1 - ‖v θ‖ ^ 2)]
    rw [intervalIntegral.integral_const_mul] at h1; have hm := mul_le_mul_of_nonneg_left h1 hρ_pos.le; linarith only [hm]

lemma arc_good_right_bd {s ρ Mβ : ℝ} (hs : 1 ≤ s) (hρ : 4 ≤ ρ) {n : ℕ} (hn_ge : 24 ≤ n)
    {v : ℝ → ℂ} {a₁ : ℝ → ℝ}
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (hv17 : ∀ θ : ℝ, ‖v θ‖ ^ 2 ≤ 17)
    (Dv : ℝ → ℂ) (hDv_c : Continuous Dv)
    (S : Finset ℕ) (hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hgood_lb : ∀ k < n, k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), 1 / 2 < ‖v θ‖)
    (arcChi : ℕ → ℝ → ℝ)
    (harc_one : ∀ (k : ℕ) (θ : ℝ), (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 16 ≤ θ →
      θ ≤ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 16 → arcChi k θ = 1)
    (harc_zero_Icc : ∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
      (k + 1 < n ∨ (2 * Real.pi / (n : ℝ)) / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - (2 * Real.pi / (n : ℝ)) / 4) →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 ∨
        ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ) →
      1 ≤ k → k < n → arcChi k θ = 0)
    (χ_prod : ℝ → ℝ) (hχ_eq : ∀ θ, χ_prod θ = 1 - ∏ k ∈ S, (1 - arcChi k θ))
    (g_raw f₀ : ℝ → ℝ)
    (hg_raw_eq : ∀ θ, g_raw θ = if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2)
    (hf₀_eq : ∀ θ, f₀ θ = (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ))
    (hf₀_aerr : ∀ θ : ℝ, (a₁ θ - ρ⁻¹ * f₀ θ) ^ 2 ≤ 4 * ‖Dv θ‖ ^ 2)
    (chainEnds : Finset ℕ) (hce_eq : chainEnds = S.filter (fun k => k + 1 ∉ S))
    (corr : ℕ → ℝ) (hcorr_bd : ∀ k, |corr k| ≤ Real.pi)
    (β₀ : ℝ → ℝ) (hMβ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β₀ t‖ ≤ Mβ)
    (β_per : ℕ → ℝ → ℝ)
    (hβ_eq : ∀ k θ, β_per k θ = (2 * Real.pi / (n : ℝ))⁻¹ * β₀ ((θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) - (k : ℝ) * (2 * Real.pi / (n : ℝ))) / (2 * Real.pi / (n : ℝ))))
    (hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) → β_per k θ = 0)
    (hβ_cd : ∀ k, 1 ≤ k → k < n → ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (β_per k))
    (hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi))
    (ψ' φ : ℝ → ℝ)
    (hψ'_eq : ∀ θ, ψ' θ = f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ)
    (halign_pt : ∀ (g : ℕ), g ≤ n → g ∉ S →
      ∀ θ ∈ Icc ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) (((g : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4),
      Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ))
    (E_fn : ℝ → ℝ)
    (hE_eq : ∀ θ, E_fn θ = ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 + ‖Dv θ‖ ^ 2 + (a₁ θ - ρ⁻¹ * deriv φ θ) ^ 2)
    (hE_c : Continuous E_fn)
    (hℓ_lo : 1 ≤ ρ * (2 * Real.pi / (n : ℝ)))
    (hℓ_hi : ρ * (2 * Real.pi / (n : ℝ)) ≤ 2)
    (g : ℕ) (hg : g ∈ Finset.range n) (hgS : g ∉ S) :
    let h := 2 * Real.pi / (n : ℝ)
    let Cβ := (max Mβ 1) ^ 2
    ρ * (∫ θ in (((g : ℝ) + 1) * h - h / 4)..(((g : ℝ) + 1) * h), E_fn θ) ≤
      5 * (ρ * ∫ θ in (((g : ℝ) + 1) * h - h / 4)..(((g : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) +
      (if g + 1 ∈ S then 18 else 0) := by
  intro h _Cβ
  have hh_def : h = 2 * Real.pi / (n : ℝ) := rfl
  rw [← hh_def] at hgood_lb harc_one harc_zero_Icc hβ_eq hβ_supp_Icc halign_pt hℓ_lo hℓ_hi
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hnh : (n : ℝ) * h = 2 * Real.pi := by rw [hh_def]; exact mul_div_cancel₀ _ hnr_pos.ne'
  have hgood_const : ∀ (a₀ b₀ : ℝ), a₀ ≤ b₀ →
      (∀ t ∈ Icc a₀ b₀, 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2) →
      Complex.exp (-Complex.I * (φ b₀ : ℂ)) * (v b₀ / (‖v b₀‖ : ℂ)) =
      Complex.exp (-Complex.I * (φ a₀ : ℂ)) * (v a₀ / (‖v a₀‖ : ℂ)) :=
    fun _ _ hab hgood => arc_good_const hv_cd hφ_hd hab hgood
  have hg_lt : g < n := Finset.mem_range.mp hg
  have hD_arc_c : Continuous (fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
    (hDv_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hv_cd.continuous.norm.pow 2)).pow 2))
  have hβ_zero_on : ∀ θ ∈ Icc ((g : ℝ) * h) (((g : ℝ) + 1) * h), ∑ k ∈ chainEnds, corr k * β_per k θ = 0 := fun θ hθ =>
    Finset.sum_eq_zero fun k hk => by
      have hkS : k ∈ S := (Finset.mem_filter.mp (hce_eq ▸ hk)).1
      obtain ⟨hk1, hkn⟩ := hS_pos k hkS
      have hz : β_per k θ = 0 := by
        by_cases h2pi : θ < 2 * Real.pi
        · refine hβ_supp_Icc k θ hk1 hkn (le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) hθ.1) h2pi ?_
          rcases lt_or_gt_of_ne (show k ≠ g from fun he => hgS (he ▸ hkS)) with hlt | hgt
          · right; have hkg : (k : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast (show k + 1 ≤ g by omega)); nlinarith only [hkg, hh_pos, hθ.1]
          · left; have hgk : (g : ℝ) + 1 ≤ (k : ℝ) := (by exact_mod_cast (show g + 1 ≤ k by omega)); nlinarith only [hgk, hh_pos, hθ.2]
        · push Not at h2pi
          rw [show θ = 2 * Real.pi from le_antisymm (by have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg_lt); nlinarith [hθ.2]) h2pi,
            show β_per k (2 * Real.pi) = β_per k 0 by simpa using hβ_per k 0]
          exact hβ_supp_Icc k 0 hk1 hkn le_rfl (by positivity) (Or.inl (by positivity))
      rw [hz, mul_zero]
  by_cases hR : g + 1 ∈ S
  · rw [ite_eq_left hR]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : ((g : ℝ) + 1) * h - h / 4 ≤ ((g : ℝ) + 1) * h)
      (f := E_fn) (g := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) + 36)
      (hE_c.intervalIntegrable _ _)
      (((continuous_const.mul hD_arc_c).add continuous_const).intervalIntegrable _ _) fun θ hθ => by
        rw [hE_eq]; rw [(hφ_hd θ).deriv]
        have hψ_f : ψ' θ = f₀ θ := by rw [hψ'_eq]; rw [hβ_zero_on θ ⟨by linarith only [hθ.1, hh_pos], hθ.2⟩, add_zero]
        rw [hψ_f]
        have hn : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ‖ ≤ 5 := by
          rw [norm_mul, show -Complex.I * (φ θ : ℂ) = (-(φ θ) : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]; nlinarith only [hv17 θ, norm_nonneg (v θ)]
        have := norm_sub_le (Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ) 1
        rw [norm_one] at this
        have h6 : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ≤ 6 := by linarith only [this, hn]
        have hu36 : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 ≤ 36 := by
          calc ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 ≤ 6 ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h6 2
            _ = 36 := by norm_num
        nlinarith only [hs, hf₀_aerr θ, hu36, sq_nonneg ‖Dv θ‖, sq_nonneg (1 - ‖v θ‖ ^ 2)]
    rw [intervalIntegral.integral_add (f := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) (g := fun _ => (36 : ℝ))
        ((continuous_const.mul hD_arc_c).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hρ_pos.le
    rw [mul_add] at hmul
    have h9 : ρ * (h / 4 * 36) = 9 * (ρ * h) := by ring
    have h9' : ρ * (h / 4 * 36) ≤ 18 := by linarith only [h9, hℓ_hi]
    linarith only [hmul, h9']
  · rw [ite_eq_right hR, add_zero]
    have hχ_0_R : ∀ θ ∈ Icc (((g : ℝ) + 1) * h - h / 4) (((g : ℝ) + 1) * h), χ_prod θ = 0 := fun θ hθ => by
      have hprod1 : ∏ j ∈ S, (1 - arcChi j θ) = 1 := Finset.prod_eq_one fun j hj => by
        obtain ⟨hj1, hjn⟩ := hS_pos j hj
        have hne1 : j ≠ g := fun he => hgS (he ▸ hj)
        have hne2 : j ≠ g + 1 := fun he => hR (he ▸ hj)
        have hwrap : j + 1 < n ∨ (h / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - h / 4) := by
          by_cases hgn : g + 1 = n
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by have h0g : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g; nlinarith only [h0g, hh_pos, hθ.1],
              by have hg2n : (g : ℝ) + 2 ≤ (n : ℝ) := (by exact_mod_cast (show g + 2 ≤ n by omega)); nlinarith only [hg2n, hh_pos, hnh, hθ.2]⟩
        have hout : θ ≤ (j : ℝ) * h - h / 4 ∨ ((j : ℝ) + 1) * h + h / 4 ≤ θ := by
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · right; have hjg' : (j : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast (show j + 1 ≤ g by omega)); nlinarith only [hjg', hh_pos, hθ.1]
          · left; have hg2j : (g : ℝ) + 2 ≤ (j : ℝ) := (by exact_mod_cast (show g + 2 ≤ j by omega)); nlinarith only [hg2j, hh_pos, hθ.2]
        rw [harc_zero_Icc j θ (le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) (by linarith only [hθ.1, hh_pos])) (by have hgn' : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega)); nlinarith only [hgn', hh_pos, hnh, hθ.2]) hwrap hout hj1 hjn, sub_zero]
      rw [hχ_eq]; rw [hprod1, sub_self]
    have hal_g : ∀ θ ∈ Icc (((g : ℝ) + 1) * h - h / 4) (((g : ℝ) + 1) * h), Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ) := fun θ hθ => by
      have ha_end := halign_pt g hg_lt.le hgS (((g : ℝ) + 1) * h - h / 4) ⟨by linarith only [hh_pos], le_rfl⟩
      have hlow_pt : ∀ t ∈ Icc (((g : ℝ) + 1) * h - h / 4) (((g : ℝ) + 1) * h), 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2 := fun t ht => by
        have hl := hgood_lb g hg_lt hgS t ⟨by linarith only [ht.1, hh_pos], ht.2⟩
        exact ⟨hl, by rw [hψ'_eq, hf₀_eq, hg_raw_eq, hχ_0_R t ht, hβ_zero_on t ⟨by linarith only [ht.1, hh_pos], ht.2⟩, ite_eq_right (not_le_of_gt (lt_trans (by norm_num : (1 / 4 : ℝ) < 1 / 2) hl))]; ring⟩
      have hconst := hgood_const (((g : ℝ) + 1) * h - h / 4) θ hθ.1 fun t ht => hlow_pt t ⟨ht.1, by linarith only [hθ.2, ht.2]⟩
      have hpos : 0 < ‖v θ‖ := by linarith only [(hlow_pt θ hθ).1]
      have hpos2 : 0 < ‖v (((g : ℝ) + 1) * h - h / 4)‖ := by linarith only [(hlow_pt _ ⟨le_rfl, by linarith only [hh_pos]⟩).1]
      have h1 : Complex.exp (-Complex.I * (φ (((g : ℝ) + 1) * h - h / 4) : ℂ)) * (v (((g : ℝ) + 1) * h - h / 4) / (‖v (((g : ℝ) + 1) * h - h / 4)‖ : ℂ)) = 1 := by
        rw [← mul_div_assoc, ha_end, div_self (Complex.ofReal_ne_zero.mpr hpos2.ne')]
      exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hpos.ne')).mp (by rw [mul_div_assoc]; exact hconst.trans h1)
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : ((g : ℝ) + 1) * h - h / 4 ≤ ((g : ℝ) + 1) * h)
      (f := E_fn) (g := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2))
      (hE_c.intervalIntegrable _ _)
      ((continuous_const.mul hD_arc_c).intervalIntegrable _ _) fun θ hθ => by
        rw [hE_eq]; rw [(hφ_hd θ).deriv]
        have hψ_f : ψ' θ = f₀ θ := by rw [hψ'_eq]; rw [hβ_zero_on θ ⟨by linarith only [hθ.1, hh_pos], hθ.2⟩, add_zero]
        rw [hψ_f, hal_g θ hθ, show (‖v θ‖ : ℂ) - 1 = ((‖v θ‖ - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hv1 : (‖v θ‖ - 1) ^ 2 ≤ (1 - ‖v θ‖ ^ 2) ^ 2 := by nlinarith only [norm_nonneg (v θ)]
        nlinarith only [hs, hv1, hf₀_aerr θ, sq_nonneg ‖Dv θ‖, sq_nonneg (1 - ‖v θ‖ ^ 2)]
    rw [intervalIntegral.integral_const_mul] at h1; have hm := mul_le_mul_of_nonneg_left h1 hρ_pos.le; linarith only [hm]

lemma arc_good_arc_bd {s ρ Mβ : ℝ} (hs : 1 ≤ s) (hρ : 4 ≤ ρ) {n : ℕ} (hn_ge : 24 ≤ n)
    {v : ℝ → ℂ} {a₁ : ℝ → ℝ}
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (hv17 : ∀ θ : ℝ, ‖v θ‖ ^ 2 ≤ 17)
    (Dv : ℝ → ℂ) (hDv_c : Continuous Dv)
    (S : Finset ℕ) (hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hgood_lb : ∀ k < n, k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), 1 / 2 < ‖v θ‖)
    (arcChi : ℕ → ℝ → ℝ)
    (harc_one : ∀ (k : ℕ) (θ : ℝ), (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 16 ≤ θ →
      θ ≤ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 16 → arcChi k θ = 1)
    (harc_zero_Icc : ∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
      (k + 1 < n ∨ (2 * Real.pi / (n : ℝ)) / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - (2 * Real.pi / (n : ℝ)) / 4) →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 ∨
        ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ) →
      1 ≤ k → k < n → arcChi k θ = 0)
    (χ_prod : ℝ → ℝ) (hχ_eq : ∀ θ, χ_prod θ = 1 - ∏ k ∈ S, (1 - arcChi k θ))
    (g_raw f₀ : ℝ → ℝ)
    (hg_raw_eq : ∀ θ, g_raw θ = if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2)
    (hf₀_eq : ∀ θ, f₀ θ = (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ))
    (hf₀_aerr : ∀ θ : ℝ, (a₁ θ - ρ⁻¹ * f₀ θ) ^ 2 ≤ 4 * ‖Dv θ‖ ^ 2)
    (chainEnds : Finset ℕ) (hce_eq : chainEnds = S.filter (fun k => k + 1 ∉ S))
    (corr : ℕ → ℝ) (hcorr_bd : ∀ k, |corr k| ≤ Real.pi)
    (β₀ : ℝ → ℝ) (hMβ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β₀ t‖ ≤ Mβ)
    (β_per : ℕ → ℝ → ℝ)
    (hβ_eq : ∀ k θ, β_per k θ = (2 * Real.pi / (n : ℝ))⁻¹ * β₀ ((θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) - (k : ℝ) * (2 * Real.pi / (n : ℝ))) / (2 * Real.pi / (n : ℝ))))
    (hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) → β_per k θ = 0)
    (hβ_cd : ∀ k, 1 ≤ k → k < n → ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (β_per k))
    (hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi))
    (ψ' φ : ℝ → ℝ)
    (hψ'_eq : ∀ θ, ψ' θ = f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ)
    (halign_pt : ∀ (g : ℕ), g ≤ n → g ∉ S →
      ∀ θ ∈ Icc ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) (((g : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4),
      Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ))
    (E_fn : ℝ → ℝ)
    (hE_eq : ∀ θ, E_fn θ = ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 + ‖Dv θ‖ ^ 2 + (a₁ θ - ρ⁻¹ * deriv φ θ) ^ 2)
    (hE_c : Continuous E_fn)
    (hℓ_lo : 1 ≤ ρ * (2 * Real.pi / (n : ℝ)))
    (hℓ_hi : ρ * (2 * Real.pi / (n : ℝ)) ≤ 2)
    (g : ℕ) (hg : g ∈ Finset.range n) (hgS : g ∉ S) :
    let h := 2 * Real.pi / (n : ℝ)
    let Cβ := (max Mβ 1) ^ 2
    ρ * (∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), E_fn θ) ≤
      5 * (ρ * ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) +
      (if g ∈ S then 72 + Real.pi ^ 2 * Cβ else 0) +
      (if g + 1 ∈ S then 18 else 0) +
      (if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then 18 else 0) := by
  intro h Cβ
  have hh_def : h = 2 * Real.pi / (n : ℝ) := rfl
  rw [← hh_def] at hgood_lb harc_one harc_zero_Icc hβ_eq hβ_supp_Icc halign_pt hℓ_lo hℓ_hi
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hnh : (n : ℝ) * h = 2 * Real.pi := by rw [hh_def]; exact mul_div_cancel₀ _ hnr_pos.ne'
  have hgood_const : ∀ (a₀ b₀ : ℝ), a₀ ≤ b₀ →
      (∀ t ∈ Icc a₀ b₀, 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2) →
      Complex.exp (-Complex.I * (φ b₀ : ℂ)) * (v b₀ / (‖v b₀‖ : ℂ)) =
      Complex.exp (-Complex.I * (φ a₀ : ℂ)) * (v a₀ / (‖v a₀‖ : ℂ)) :=
    fun _ _ hab hgood => arc_good_const hv_cd hφ_hd hab hgood
  have hg_lt : g < n := Finset.mem_range.mp hg
  have hD_arc_c : Continuous (fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
    (hDv_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hv_cd.continuous.norm.pow 2)).pow 2))
  rw [ite_eq_right hgS, add_zero]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hE_c.intervalIntegrable (μ := volume) ((g : ℝ) * h) ((g : ℝ) * h + h / 4))
    (hE_c.intervalIntegrable (μ := volume) ((g : ℝ) * h + h / 4) (((g : ℝ) + 1) * h - h / 4))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hE_c.intervalIntegrable (μ := volume) ((g : ℝ) * h) (((g : ℝ) + 1) * h - h / 4))
    (hE_c.intervalIntegrable (μ := volume) (((g : ℝ) + 1) * h - h / 4) (((g : ℝ) + 1) * h))
  have hD_s1 := intervalIntegral.integral_add_adjacent_intervals
    (hD_arc_c.intervalIntegrable (μ := volume) ((g : ℝ) * h) ((g : ℝ) * h + h / 4))
    (hD_arc_c.intervalIntegrable (μ := volume) ((g : ℝ) * h + h / 4) (((g : ℝ) + 1) * h - h / 4))
  have hD_s2 := intervalIntegral.integral_add_adjacent_intervals
    (hD_arc_c.intervalIntegrable (μ := volume) ((g : ℝ) * h) (((g : ℝ) + 1) * h - h / 4))
    (hD_arc_c.intervalIntegrable (μ := volume) (((g : ℝ) + 1) * h - h / 4) (((g : ℝ) + 1) * h))
  have hβ_zero_on : ∀ θ ∈ Icc ((g : ℝ) * h) (((g : ℝ) + 1) * h), ∑ k ∈ chainEnds, corr k * β_per k θ = 0 := fun θ hθ =>
    Finset.sum_eq_zero fun k hk => by
      have hkS : k ∈ S := (Finset.mem_filter.mp (hce_eq ▸ hk)).1
      obtain ⟨hk1, hkn⟩ := hS_pos k hkS
      have hz : β_per k θ = 0 := by
        by_cases h2pi : θ < 2 * Real.pi
        · refine hβ_supp_Icc k θ hk1 hkn (le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) hθ.1) h2pi ?_
          rcases lt_or_gt_of_ne (show k ≠ g from fun he => hgS (he ▸ hkS)) with hlt | hgt
          · right; have hkg : (k : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast (show k + 1 ≤ g by omega)); nlinarith only [hkg, hh_pos, hθ.1]
          · left; have hgk : (g : ℝ) + 1 ≤ (k : ℝ) := (by exact_mod_cast (show g + 1 ≤ k by omega)); nlinarith only [hgk, hh_pos, hθ.2]
        · push Not at h2pi
          rw [show θ = 2 * Real.pi from le_antisymm (by have : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast hg_lt); nlinarith [hθ.2]) h2pi,
            show β_per k (2 * Real.pi) = β_per k 0 by simpa using hβ_per k 0]
          exact hβ_supp_Icc k 0 hk1 hkn le_rfl (by positivity) (Or.inl (by positivity))
      rw [hz, mul_zero]
  -- Core `[g h + h/4, (g+1) h - h/4]`
  have hcore_bd : (∫ θ in ((g : ℝ) * h + h / 4)..(((g : ℝ) + 1) * h - h / 4), E_fn θ) ≤
      5 * ∫ θ in ((g : ℝ) * h + h / 4)..(((g : ℝ) + 1) * h - h / 4), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : (g : ℝ) * h + h / 4 ≤ ((g : ℝ) + 1) * h - h / 4)
      (f := E_fn) (g := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2))
      (hE_c.intervalIntegrable _ _)
      ((continuous_const.mul hD_arc_c).intervalIntegrable _ _) fun θ hθ => ?_
    rw [hE_eq]; rw [(hφ_hd θ).deriv]
    have hψ_f : ψ' θ = f₀ θ := by rw [hψ'_eq]; rw [hβ_zero_on θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, add_zero]
    rw [hψ_f]
    have ha1 := halign_pt g hg_lt.le hgS θ hθ
    rw [ha1, show (‖v θ‖ : ℂ) - 1 = ((‖v θ‖ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hv1 : (‖v θ‖ - 1) ^ 2 ≤ (1 - ‖v θ‖ ^ 2) ^ 2 := by nlinarith only [norm_nonneg (v θ)]
    nlinarith only [hs, hv1, hf₀_aerr θ, sq_nonneg ‖Dv θ‖, sq_nonneg (1 - ‖v θ‖ ^ 2)]
  have hL_bd := arc_good_left_bd hs hρ hn_ge hv_cd hv17 Dv hDv_c S hS_pos hgood_lb arcChi harc_one harc_zero_Icc
    χ_prod hχ_eq g_raw f₀ hg_raw_eq hf₀_eq hf₀_aerr chainEnds hce_eq corr hcorr_bd β₀ hMβ
    β_per hβ_eq hβ_supp_Icc hβ_cd hβ_per ψ' φ hψ'_eq hφ_hd halign_pt E_fn hE_eq hE_c hℓ_lo hℓ_hi g hg hgS
  have hR_bd := arc_good_right_bd hs hρ hn_ge hv_cd hv17 Dv hDv_c S hS_pos hgood_lb arcChi harc_one harc_zero_Icc
    χ_prod hχ_eq g_raw f₀ hg_raw_eq hf₀_eq hf₀_aerr chainEnds hce_eq corr hcorr_bd β₀ hMβ
    β_per hβ_eq hβ_supp_Icc hβ_cd hβ_per ψ' φ hψ'_eq hφ_hd halign_pt E_fn hE_eq hE_c hℓ_lo hℓ_hi g hg hgS
  have hmc := mul_le_mul_of_nonneg_left hcore_bd hρ_pos.le
  have hs1 := congr_arg (ρ * ·) hsplit1
  have hs2 := congr_arg (ρ * ·) hsplit2
  have hd1 := congr_arg (ρ * ·) hD_s1
  have hd2 := congr_arg (ρ * ·) hD_s2
  linarith only [hmc, hs1, hs2, hd1, hd2, hL_bd, hR_bd]

lemma arc_one_arc_bd {s ρ Mβ : ℝ} (hs : 1 ≤ s) (hρ : 4 ≤ ρ) {n : ℕ} (hn_ge : 24 ≤ n)
    {v : ℝ → ℂ} {a₁ : ℝ → ℝ}
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (hv17 : ∀ θ : ℝ, ‖v θ‖ ^ 2 ≤ 17)
    (Dv : ℝ → ℂ) (hDv_c : Continuous Dv)
    (S : Finset ℕ) (hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hgood_lb : ∀ k < n, k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), 1 / 2 < ‖v θ‖)
    (arcChi : ℕ → ℝ → ℝ)
    (harc_one : ∀ (k : ℕ) (θ : ℝ), (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 16 ≤ θ →
      θ ≤ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 16 → arcChi k θ = 1)
    (harc_zero_Icc : ∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
      (k + 1 < n ∨ (2 * Real.pi / (n : ℝ)) / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - (2 * Real.pi / (n : ℝ)) / 4) →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 ∨
        ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ) →
      1 ≤ k → k < n → arcChi k θ = 0)
    (χ_prod : ℝ → ℝ) (hχ_eq : ∀ θ, χ_prod θ = 1 - ∏ k ∈ S, (1 - arcChi k θ))
    (g_raw f₀ : ℝ → ℝ)
    (hg_raw_eq : ∀ θ, g_raw θ = if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2)
    (hf₀_eq : ∀ θ, f₀ θ = (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ))
    (hf₀_aerr : ∀ θ : ℝ, (a₁ θ - ρ⁻¹ * f₀ θ) ^ 2 ≤ 4 * ‖Dv θ‖ ^ 2)
    (chainEnds : Finset ℕ) (hce_eq : chainEnds = S.filter (fun k => k + 1 ∉ S))
    (corr : ℕ → ℝ) (hcorr_bd : ∀ k, |corr k| ≤ Real.pi)
    (β₀ : ℝ → ℝ) (hMβ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β₀ t‖ ≤ Mβ)
    (β_per : ℕ → ℝ → ℝ)
    (hβ_eq : ∀ k θ, β_per k θ = (2 * Real.pi / (n : ℝ))⁻¹ * β₀ ((θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) - (k : ℝ) * (2 * Real.pi / (n : ℝ))) / (2 * Real.pi / (n : ℝ))))
    (hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) → β_per k θ = 0)
    (hβ_cd : ∀ k, 1 ≤ k → k < n → ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (β_per k))
    (hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi))
    (ψ' φ : ℝ → ℝ)
    (hψ'_eq : ∀ θ, ψ' θ = f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ)
    (halign_pt : ∀ (g : ℕ), g ≤ n → g ∉ S →
      ∀ θ ∈ Icc ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) (((g : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4),
      Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ))
    (E_fn : ℝ → ℝ)
    (hE_eq : ∀ θ, E_fn θ = ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 + ‖Dv θ‖ ^ 2 + (a₁ θ - ρ⁻¹ * deriv φ θ) ^ 2)
    (hE_c : Continuous E_fn)
    (hℓ_lo : 1 ≤ ρ * (2 * Real.pi / (n : ℝ)))
    (hℓ_hi : ρ * (2 * Real.pi / (n : ℝ)) ≤ 2)
    (g : ℕ) (hg : g ∈ Finset.range n) :
    let h := 2 * Real.pi / (n : ℝ)
    let Cβ := (max Mβ 1) ^ 2
    ρ * (∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), E_fn θ) ≤
      5 * (ρ * ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) +
      (if g ∈ S then 72 + Real.pi ^ 2 * Cβ else 0) +
      (if g + 1 ∈ S then 18 else 0) +
      (if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then 18 else 0) := by
  intro h Cβ
  by_cases hgS : g ∈ S
  · have hh_def : h = 2 * Real.pi / (n : ℝ) := rfl
    rw [← hh_def] at harc_one hβ_eq hβ_supp_Icc hℓ_lo hℓ_hi
    have hρ_pos : 0 < ρ := by linarith only [hρ]
    have hn_pos : 0 < n := by omega
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hh_pos : 0 < h := by rw [hh_def]; positivity
    have hnh : (n : ℝ) * h = 2 * Real.pi := by rw [hh_def]; exact mul_div_cancel₀ _ hnr_pos.ne'
    have hD_arc_c : Continuous (fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
      (hDv_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hv_cd.continuous.norm.pow 2)).pow 2))
    obtain ⟨hg1, hgn⟩ := hS_pos g hgS
    have hpt : ∀ θ ∈ Icc ((g : ℝ) * h) (((g : ℝ) + 1) * h),
        E_fn θ ≤ 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) + 36 +
          (if g ∈ chainEnds then (corr g * β_per g θ / ρ) ^ 2 else 0) := fun θ hθ => by
      rw [hE_eq, (hφ_hd θ).deriv]
      have hu36 : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 ≤ 36 := by
        have hn : ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ‖ ≤ 5 := by
          rw [norm_mul, show -Complex.I * (φ θ : ℂ) = (-(φ θ) : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]; nlinarith only [hv17 θ, norm_nonneg (v θ)]
        have htri := norm_sub_le (Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ) 1
        rw [norm_one] at htri
        calc ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 ≤ 6 ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith only [htri, hn]) 2
          _ = 36 := by norm_num
      have hχ1 : χ_prod θ = 1 := by
        have ha1 : arcChi g θ = 1 := harc_one g θ (by linarith only [hθ.1, hh_pos]) (by linarith only [hθ.2, hh_pos])
        rw [hχ_eq, Finset.prod_eq_zero hgS (by rw [ha1, sub_self]), sub_zero]
      have hf₀_e : f₀ θ = ρ * a₁ θ := by rw [hf₀_eq, hχ1]; ring
      have hβ_sum : ∑ k ∈ chainEnds, corr k * β_per k θ = if g ∈ chainEnds then corr g * β_per g θ else 0 := by
        by_cases hθe : θ = ((g : ℝ) + 1) * h
        · subst hθe
          have hz : ∀ k ∈ chainEnds, β_per k (((g : ℝ) + 1) * h) = 0 := fun k hk => by
            obtain ⟨hk1, hkn⟩ := hS_pos k (Finset.mem_filter.mp (hce_eq ▸ hk)).1
            by_cases h2pi : ((g : ℝ) + 1) * h < 2 * Real.pi
            · refine hβ_supp_Icc k _ hk1 hkn (mul_nonneg (by positivity) hh_pos.le) h2pi ?_
              rcases le_or_gt k g with hle | hgt
              · right; have hkg : (k : ℝ) + 1 ≤ (g : ℝ) + 1 := (by exact_mod_cast Nat.add_le_add_right hle 1); nlinarith only [hkg, hh_pos]
              · left; have hgk : (g : ℝ) + 1 ≤ (k : ℝ) := (by exact_mod_cast (show g + 1 ≤ k by omega)); nlinarith only [hgk, hh_pos]
            · push Not at h2pi
              have hgn_le : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega))
              have h2eq : ((g : ℝ) + 1) * h = 2 * Real.pi := le_antisymm (by nlinarith only [hgn_le, hh_pos, hnh]) h2pi
              rw [h2eq, show β_per k (2 * Real.pi) = β_per k 0 by simpa only [zero_add] using hβ_per k 0]
              exact hβ_supp_Icc k 0 hk1 hkn le_rfl (by positivity) (Or.inl (mul_nonneg (Nat.cast_nonneg k) hh_pos.le))
          rw [Finset.sum_eq_zero fun k hk => by rw [hz k hk, mul_zero]]
          split_ifs
          · rw [hz g ‹_›, mul_zero]
          · rfl
        · have hlt_e : θ < ((g : ℝ) + 1) * h := lt_of_le_of_ne hθ.2 hθe
          have hθ_nn : 0 ≤ θ := le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) hθ.1
          have hgn_le : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega))
          have h2pi : θ < 2 * Real.pi := lt_of_lt_of_le hlt_e (by nlinarith only [hgn_le, hh_pos, hnh])
          have honly : ∀ k ∈ chainEnds, k ≠ g → corr k * β_per k θ = 0 := fun k hk hne => by
            obtain ⟨hk1, hkn⟩ := hS_pos k (Finset.mem_filter.mp (hce_eq ▸ hk)).1
            rw [hβ_supp_Icc k θ hk1 hkn hθ_nn h2pi (by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · right; have hkg : (k : ℝ) + 1 ≤ (g : ℝ) := (by exact_mod_cast (show k + 1 ≤ g by omega)); nlinarith only [hkg, hh_pos, hθ.1]
              · left; have hgk : (g : ℝ) + 1 ≤ (k : ℝ) := (by exact_mod_cast (show g + 1 ≤ k by omega)); nlinarith only [hgk, hh_pos, hlt_e]), mul_zero]
          by_cases hge : g ∈ chainEnds
          · rw [ite_eq_left hge, Finset.sum_eq_single g honly (fun h => absurd hge h)]
          · rw [ite_eq_right hge]; exact Finset.sum_eq_zero fun k hk => honly k hk (fun he => hge (he ▸ hk))
      have ha_eq : (a₁ θ - ρ⁻¹ * ψ' θ) ^ 2 = if g ∈ chainEnds then (corr g * β_per g θ / ρ) ^ 2 else 0 := by
        rw [hψ'_eq, hf₀_e, hβ_sum]
        split_ifs
        · rw [show a₁ θ - ρ⁻¹ * (ρ * a₁ θ + corr g * β_per g θ) = -(corr g * β_per g θ / ρ) by field_simp [hρ_pos.ne']; ring, neg_sq]
        · simp [hρ_pos.ne']
      rw [ha_eq]; nlinarith only [hs, hu36, sq_nonneg ‖Dv θ‖, sq_nonneg (1 - ‖v θ‖ ^ 2)]
    have hβ_sq_c : Continuous (fun θ => if g ∈ chainEnds then (corr g * β_per g θ / ρ) ^ 2 else 0) := by
      split_ifs
      · exact ((continuous_const.mul (hβ_cd g hg1 hgn).continuous).div_const ρ).pow 2
      · exact continuous_const
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : (g : ℝ) * h ≤ ((g : ℝ) + 1) * h)
      (f := E_fn)
      (g := fun θ => (5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) + 36) +
        (if g ∈ chainEnds then (corr g * β_per g θ / ρ) ^ 2 else 0))
      (hE_c.intervalIntegrable _ _)
      ((((continuous_const.mul hD_arc_c).add continuous_const).add hβ_sq_c).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_add
        (f := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) + 36)
        (g := fun θ => if g ∈ chainEnds then (corr g * β_per g θ / ρ) ^ 2 else 0)
        (((continuous_const.mul hD_arc_c).add continuous_const).intervalIntegrable _ _)
        (hβ_sq_c.intervalIntegrable _ _),
      intervalIntegral.integral_add
        (f := fun θ => 5 * (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2))
        (g := fun _ => (36 : ℝ))
        ((continuous_const.mul hD_arc_c).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show ((g : ℝ) + 1) * h - (g : ℝ) * h = h by ring] at hmono
    have hβ_bd : ρ * (∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), if g ∈ chainEnds then (corr g * β_per g θ / ρ) ^ 2 else 0) ≤
        Real.pi ^ 2 * Cβ := by
      split_ifs
      · have hb : ∀ θ ∈ Icc ((g : ℝ) * h) (((g : ℝ) + 1) * h), (corr g * β_per g θ / ρ) ^ 2 ≤ (Real.pi / (ρ * h)) ^ 2 * Cβ := fun θ hθ => by
          by_cases hθe : θ = ((g : ℝ) + 1) * h
          · subst hθe
            have hz : β_per g (((g : ℝ) + 1) * h) = 0 := by
              by_cases h2pi : ((g : ℝ) + 1) * h < 2 * Real.pi
              · exact hβ_supp_Icc g _ hg1 hgn (mul_nonneg (by positivity) hh_pos.le) h2pi (Or.inr le_rfl)
              · push Not at h2pi
                have hgn_le : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega))
                rw [show ((g : ℝ) + 1) * h = 2 * Real.pi from le_antisymm (by nlinarith only [hgn_le, hh_pos, hnh]) h2pi,
                  show β_per g (2 * Real.pi) = β_per g 0 by simpa only [zero_add] using hβ_per g 0]
                exact hβ_supp_Icc g 0 hg1 hgn le_rfl (by positivity) (Or.inl (mul_nonneg (Nat.cast_nonneg g) hh_pos.le))
            rw [hz]; simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
          · have hgn_le : (g : ℝ) + 1 ≤ (n : ℝ) := (by exact_mod_cast (show g + 1 ≤ n by omega))
            have h2pi : θ < 2 * Real.pi := lt_of_lt_of_le (lt_of_le_of_ne hθ.2 hθe) (by nlinarith only [hgn_le, hh_pos, hnh])
            have hθ_nn : 0 ≤ θ := le_trans (mul_nonneg (Nat.cast_nonneg g) hh_pos.le) hθ.1
            have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := Int.floor_eq_iff.mpr
              ⟨by rw [Int.cast_zero]; exact div_nonneg hθ_nn (by positivity),
               by norm_num; exact (div_lt_one (by positivity)).mpr h2pi⟩
            have hβ_bd1 : |β_per g θ| ≤ h⁻¹ * max Mβ 1 := by
              rw [hβ_eq, hfl, Int.cast_zero, mul_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
              have hm := hMβ ((θ - (g : ℝ) * h) / h) ⟨div_nonneg (by linarith only [hθ.1]) hh_pos.le, (div_le_one hh_pos).mpr (by linarith only [hθ.2])⟩
              rw [Real.norm_eq_abs] at hm; exact mul_le_mul_of_nonneg_left (hm.trans (le_max_left _ _)) (inv_pos.mpr hh_pos).le
            rw [show corr g * β_per g θ / ρ = corr g * (β_per g θ / ρ) by ring, mul_pow, div_pow]
            have hc2 : corr g ^ 2 ≤ Real.pi ^ 2 := by
              calc corr g ^ 2 = |corr g| ^ 2 := (sq_abs _).symm
                _ ≤ Real.pi ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcorr_bd g) 2
            have hb2 : β_per g θ ^ 2 ≤ (h⁻¹) ^ 2 * Cβ := by
              dsimp only [Cβ]
              calc β_per g θ ^ 2 = |β_per g θ| ^ 2 := (sq_abs _).symm
                _ ≤ (h⁻¹ * max Mβ 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hβ_bd1 2
                _ = (h⁻¹) ^ 2 * max Mβ 1 ^ 2 := mul_pow _ _ 2
            calc corr g ^ 2 * (β_per g θ ^ 2 / ρ ^ 2)
                ≤ Real.pi ^ 2 * ((h⁻¹) ^ 2 * Cβ / ρ ^ 2) := mul_le_mul hc2 (div_le_div_of_nonneg_right hb2 (sq_nonneg _)) (by positivity) (by positivity)
              _ = (Real.pi / (ρ * h)) ^ 2 * Cβ := by field_simp [hρ_pos.ne', hh_pos.ne']
        have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [hh_pos] : (g : ℝ) * h ≤ ((g : ℝ) + 1) * h)
          (f := fun θ => (corr g * β_per g θ / ρ) ^ 2) (g := fun _ => (Real.pi / (ρ * h)) ^ 2 * Cβ)
          ((((continuous_const.mul (hβ_cd g hg1 hgn).continuous).div_const ρ).pow 2).intervalIntegrable _ _)
          intervalIntegrable_const hb
        rw [intervalIntegral.integral_const, smul_eq_mul, show ((g : ℝ) + 1) * h - (g : ℝ) * h = h by ring] at h1
        calc ρ * ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), (corr g * β_per g θ / ρ) ^ 2
            ≤ ρ * (h * ((Real.pi / (ρ * h)) ^ 2 * Cβ)) := mul_le_mul_of_nonneg_left h1 hρ_pos.le
          _ = Real.pi ^ 2 * Cβ / (ρ * h) := by field_simp [hρ_pos.ne', hh_pos.ne']
          _ ≤ Real.pi ^ 2 * Cβ := div_le_self (by positivity) hℓ_lo
      · simp; positivity
    rw [ite_eq_left hgS]
    have hnn1 : 0 ≤ (if g + 1 ∈ S then (18 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ (if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then (18 : ℝ) else 0) := by split_ifs <;> norm_num
    have hmul := mul_le_mul_of_nonneg_left hmono hρ_pos.le
    rw [mul_add, mul_add] at hmul
    have h36 : ρ * (h * 36) ≤ 72 := by linarith only [hℓ_hi]
    linarith only [hmul, h36, hβ_bd, hnn1, hnn2]
  · exact arc_good_arc_bd hs hρ hn_ge hv_cd hv17 Dv hDv_c S hS_pos hgood_lb arcChi harc_one harc_zero_Icc
      χ_prod hχ_eq g_raw f₀ hg_raw_eq hf₀_eq hf₀_aerr chainEnds hce_eq corr hcorr_bd β₀ hMβ
      β_per hβ_eq hβ_supp_Icc hβ_cd hβ_per ψ' φ hψ'_eq hφ_hd halign_pt E_fn hE_eq hE_c hℓ_lo hℓ_hi g hg hgS


end GeoSlowDecay
