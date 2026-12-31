import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
Trimmed and adapted from constantterm/gln, 9924a353b78b2920c20fdf585ae0e302d6206451,
ForMathlib/NumberTheory/Perron/{Kernel,Riesz,Unsmooth,Shift}.lean, Apache 2.0.
Changes: explicit mathlib imports, separate namespace, only the pole-free Riesz kernel,
coefficient and vertical tail estimates. Ported to Lean 4.36.0.
-/
set_option autoImplicit false
set_option linter.style.longLine false

section
open Complex MeasureTheory Set

namespace GoldbachGL.Perron

lemma norm_inv_mul_add_one_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖1 / ((σ + t * I) * (σ + t * I + 1))‖ ≤ 4 * (1 + t ^ 2)⁻¹ := by
  have h1 : ‖(σ + t * I : ℂ)‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have h2 : ‖(σ + t * I + 1 : ℂ)‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [show (σ + t * I + 1 : ℂ) = ((σ + 1 : ℝ) : ℂ) + t * I by push_cast; ring, Complex.sq_norm,
      Complex.normSq_add_mul_I]
  have h3 : ‖(σ + t * I : ℂ)‖ ≤ ‖(σ + t * I + 1 : ℂ)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1, h2]; nlinarith
  have h4 : (1 + t ^ 2) / 4 ≤ ‖(σ + t * I : ℂ)‖ * ‖(σ + t * I + 1 : ℂ)‖ := by
    calc (1 + t ^ 2) / 4 ≤ ‖(σ + t * I : ℂ)‖ ^ 2 := by rw [h1]; nlinarith [sq_nonneg t]
      _ ≤ _ := by rw [sq]; gcongr
  rw [norm_div, norm_one, norm_mul]
  calc _ ≤ 1 / ((1 + t ^ 2) / 4) := one_div_le_one_div_of_le (by positivity) h4
    _ = _ := by field_simp

lemma ne_zero_of_re {s : ℂ} (hs : 0 < s.re) : s * (s + 1) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rintro rfl; simp at hs
  · intro h
    have := congrArg re h
    simp at this; linarith

private lemma continuous_kernel {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ => 1 / ((σ + t * I : ℂ) * (σ + t * I + 1)) :=
  by
    have hc : Continuous (fun t : ℝ => (σ + t * I : ℂ)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hd : Continuous (fun t : ℝ => ((σ + t * I : ℂ) * (σ + t * I + 1))) :=
      hc.mul (hc.add continuous_const)
    have hn : ∀ t : ℝ, ((σ + t * I : ℂ) * (σ + t * I + 1)) ≠ 0 :=
      fun t => ne_zero_of_re (s := (σ + t * I : ℂ)) (by simpa using hσ)
    have hn1 : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    exact hn1.div hd hn

lemma integrable_kernel {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Integrable fun t : ℝ => 1 / ((σ + t * I : ℂ) * (σ + t * I + 1)) :=
  (integrable_inv_one_add_sq.const_mul 4).mono' (continuous_kernel (by linarith)).aestronglyMeasurable
    (.of_forall fun t => norm_inv_mul_add_one_le hσ t)

private lemma continuousAt_indicator_Ioc {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) (h1 : g 1 = 0) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (indicator (Ioc 0 1) g) u := by
  have hc : ContinuousAt (fun v => g (min v 1)) u := by
    refine ContinuousAt.comp (f := fun v => min v 1) ?_ (by fun_prop)
    exact hg.continuousAt (Ioi_mem_nhds (lt_min hu one_pos))
  refine hc.congr ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  by_cases h : v ≤ 1
  · rw [indicator_of_mem (show v ∈ Ioc (0 : ℝ) 1 from ⟨hv, h⟩), min_eq_left h]
  · rw [indicator_of_notMem (show v ∉ Ioc (0 : ℝ) 1 from fun h' => h h'.2), min_eq_right (not_le.1 h).le, h1]

private lemma HasMellin.congr' {f g : ℝ → ℂ} {s m m' : ℂ} (h : HasMellin f s m) (h1 : g = f) (h2 : m' = m) :
    HasMellin g s m' := h1 ▸ h2 ▸ h

private lemma integral_eq_of_mellin {g : ℝ → ℂ} {F : ℂ → ℂ} {σ : ℝ} (hg : ContinuousOn g (Ioi 0)) (h1 : g 1 = 0)
    (hm : ∀ s : ℂ, s.re = σ → HasMellin (indicator (Ioc 0 1) g) s (F s))
    (hF : Integrable fun t : ℝ => F (σ + t * I)) {u : ℝ} (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(σ + t * I)) * F (σ + t * I) = 2 * Real.pi * indicator (Ioc 0 1) g u := by
  have e : ∀ t : ℝ, mellin (indicator (Ioc 0 1) g) (σ + t * I) = F (σ + t * I) := fun t =>
    (hm _ (by simp)).2
  have h := mellinInv_mellin_eq σ (indicator (Ioc 0 1) g) hu (hm σ (by simp)).1
    (by unfold VerticalIntegrable; simpa only [e] using hF) (continuousAt_indicator_Ioc hg h1 hu)
  rw [← h, mellinInv]
  simp only [e, smul_eq_mul, Complex.real_smul]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero this), one_mul]

theorem integral_cpow_kernel {σ : ℝ} (hσ : 1 / 2 ≤ σ) {u : ℝ} (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(σ + t * I)) * (1 / ((σ + t * I) * (σ + t * I + 1))) =
      2 * Real.pi * (max (1 - u) 0 : ℝ) := by
  have h := integral_eq_of_mellin (g := fun v => 1 - (v : ℂ) ^ (1 : ℂ)) (F := fun s => 1 / (s * (s + 1))) (σ := σ)
    (by simp only [cpow_one]; fun_prop) (by simp) ?_ (integrable_kernel hσ) hu
  · rw [h]
    by_cases h1 : u ≤ 1
    · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, h1⟩), max_eq_left (by linarith)]; simp
    · rw [indicator_of_notMem (show u ∉ Ioc (0 : ℝ) 1 from fun h' => h1 h'.2), max_eq_right (by linarith)]; simp
  · intro s hs
    have a := hasMellin_one_Ioc (s := s) (by linarith)
    have b := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
    have c := hasMellin_sub a.1 b.1
    rw [a.2, b.2] at c
    have hne := ne_zero_of_re (s := s) (by linarith)
    refine HasMellin.congr' c ?_ ?_
    · ext v
      by_cases hv : v ∈ Ioc (0 : ℝ) 1 <;> simp [hv]
    · have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      field_simp; ring

end GoldbachGL.Perron
end

section
open Complex MeasureTheory Finset

namespace GoldbachGL.Perron

private lemma continuous_cpow_line {x : ℝ} (hx : 0 < x) (σ : ℝ) : Continuous fun t : ℝ => (x : ℂ) ^ (σ + t * I : ℂ) :=
  Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hx.ne'))

lemma norm_cpow_line {x : ℝ} (hx : 0 < x) (σ t : ℝ) : ‖(x : ℂ) ^ (σ + t * I : ℂ)‖ = x ^ σ := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp

lemma norm_term_line (b : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term b (σ + t * I) n‖ = ‖LSeries.term b σ n‖ := by
  simp [LSeries.norm_term_eq]

lemma continuous_term_line (b : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    Continuous fun t : ℝ => LSeries.term b (σ + t * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    have h := continuous_cpow_line (x := n) (by positivity) σ
    refine Continuous.div continuous_const (by simpa using h) fun t => ?_
    simp [hn]

lemma continuous_LSeries_line {b : ℕ → ℂ} {σ : ℝ} (hb : LSeriesSummable b σ) :
    Continuous fun t : ℝ => LSeries b (σ + t * I) :=
  continuous_tsum (continuous_term_line b σ) hb.norm fun n t => (norm_term_line b σ t n).le

lemma norm_LSeries_line_le {b : ℕ → ℂ} {σ : ℝ} (hb : LSeriesSummable b σ) (t : ℝ) :
    ‖LSeries b (σ + t * I)‖ ≤ ∑' n, ‖LSeries.term b σ n‖ :=
  tsum_of_norm_bounded hb.norm.hasSum fun n => (norm_term_line b σ t n).le

lemma integrable_mul_kernel {σ x M : ℝ} (hσ : 1 / 2 ≤ σ) (hx : 0 < x) {H : ℝ → ℂ} (hH : Continuous H)
    (hM : ∀ t, ‖H t‖ ≤ M) :
    Integrable fun t : ℝ => (x : ℂ) ^ (σ + t * I : ℂ) * H t * (1 / ((σ + t * I) * (σ + t * I + 1))) := by
  refine (integrable_kernel hσ).bdd_mul (c := x ^ σ * M)
    ((continuous_cpow_line hx σ).mul hH).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_mul, norm_cpow_line hx]
  gcongr; exact hM t

private lemma cpow_mul_term {x : ℝ} (hx : 0 < x) (b : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (x : ℂ) ^ s * LSeries.term b s n = b n * ((n / x : ℝ) : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv (n : ℝ), ofReal_mul,
    mul_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_inv, inv_cpow, cpow_neg, cpow_neg, inv_inv]
  · simp only [ofReal_natCast]; ring
  · rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm

theorem integral_LSeries_kernel {b : ℕ → ℂ} {σ x : ℝ} (hσ : 1 / 2 ≤ σ) (hb : LSeriesSummable b σ) (hx : 0 < x) :
    ∫ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * LSeries b (σ + t * I) * (1 / ((σ + t * I) * (σ + t * I + 1))) =
      2 * Real.pi * ∑ n ∈ Icc 1 ⌊x⌋₊, b n * (1 - n / x) := by
  have h := hasSum_integral_of_summable_integral_norm (μ := volume)
    (F := fun (n : ℕ) (t : ℝ) => (x : ℂ) ^ (σ + t * I : ℂ) * LSeries.term b (σ + t * I) n *
      (1 / ((σ + t * I) * (σ + t * I + 1))))
    (fun n => integrable_mul_kernel hσ hx (continuous_term_line b σ n) fun t => (norm_term_line b σ t n).le) ?_
  · simp only [tsum_mul_right, tsum_mul_left] at h
    refine h.unique ?_
    have e : ∀ n : ℕ, ∫ t : ℝ, (x : ℂ) ^ (σ + t * I : ℂ) * LSeries.term b (σ + t * I) n *
        (1 / ((σ + t * I) * (σ + t * I + 1))) =
        if n ∈ Icc 1 ⌊x⌋₊ then 2 * Real.pi * (b n * (1 - n / x)) else 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      simp only [cpow_mul_term hx b _ hn, mul_assoc]
      rw [integral_const_mul, integral_cpow_kernel hσ (by positivity)]
      split_ifs with hm
      · rw [mem_Icc, Nat.le_floor_iff hx.le] at hm
        rw [max_eq_left (by rw [sub_nonneg, div_le_one hx]; exact hm.2)]
        push_cast; ring
      · have : x ≤ n := by
          by_contra h'
          exact hm (mem_Icc.2 ⟨Nat.pos_of_ne_zero hn, Nat.le_floor (not_le.1 h').le⟩)
        rw [max_eq_right (by rw [sub_nonpos, one_le_div hx]; exact this)]
        simp
    simp only [e]
    rw [mul_sum]
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Icc 1 ⌊x⌋₊)
      (f := fun n : ℕ => if n ∈ Icc 1 ⌊x⌋₊ then 2 * Real.pi * (b n * (1 - n / x)) else 0) fun n hn => ite_eq_right hn
    rwa [sum_congr rfl fun n hn => ite_eq_left hn] at this
  · simp only [norm_mul, norm_cpow_line hx, norm_term_line, integral_const_mul]
    exact (hb.norm.mul_left _).mul_right _

end GoldbachGL.Perron
end

section
open Complex Finset

namespace GoldbachGL.Perron

lemma tsum_norm_term_le {b : ℕ → ℂ} {D σ : ℝ} (hb : ∀ n, 1 ≤ n → ‖b n‖ ≤ D * (1 + Real.log n)) (h1 : 1 < σ)
    (h2 : σ ≤ 2) : LSeriesSummable b σ ∧ ∑' n, ‖LSeries.term b σ n‖ ≤ 9 * D / (σ - 1) ^ 2 := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hb 1 le_rfl)
  set ε := (σ - 1) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hσ : σ - 1 = 2 * ε := by linarith
  have key : ∀ n : ℕ, ‖LSeries.term b σ (n + 1)‖ ≤ D * (1 + 1 / ε) * (1 / (n + 1 : ℝ) ^ (1 + ε)) := by
    intro n
    have hn : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    rw [LSeries.norm_term_eq, ite_eq_right (by omega), ofReal_re]
    have h3 := hb (n + 1) (by omega)
    push_cast at h3 ⊢
    have h4 := Real.log_le_rpow_div (x := n + 1) (by linarith) hε0
    have h5 : 1 ≤ (n + 1 : ℝ) ^ ε := Real.one_le_rpow hn hε0.le
    have h6 : (n + 1 : ℝ) ^ σ = (n + 1 : ℝ) ^ ε * (n + 1 : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; linarith
    rw [h6, ← div_div, mul_one_div]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    refine h3.trans ?_
    rw [mul_assoc]
    gcongr
    calc _ ≤ (n + 1 : ℝ) ^ ε + (n + 1 : ℝ) ^ ε / ε := by gcongr
      _ = _ := by ring
  have hs : Summable fun n : ℕ => 1 / (n + 1 : ℝ) ^ (1 + ε) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by linarith : 1 < 1 + ε))
    simpa using this
  have hs' : Summable fun n : ℕ => ‖LSeries.term b σ (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) key (hs.mul_left _)
  have hs'' : Summable fun n : ℕ => ‖LSeries.term b σ n‖ := (summable_nat_add_iff 1).1 hs'
  refine ⟨hs''.of_norm, ?_⟩
  rw [hs''.tsum_eq_zero_add, LSeries.term_zero, norm_zero, zero_add]
  refine (hs'.tsum_le_tsum key (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h7 := ZetaAsymptotics.zeta_limit_aux1 (by linarith : 1 < 1 + ε)
  have h8 : 0 ≤ (1 + ε) * ZetaAsymptotics.termTSum (1 + ε) :=
    mul_nonneg (by linarith) (tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _)
  rw [add_sub_cancel_left] at h7
  have h9 : 1 + 1 / ε ≤ 3 / (2 * ε) := by
    rw [le_div_iff₀ (by linarith)]; field_simp; linarith
  calc _ ≤ D * (3 / (2 * ε)) * (3 / (2 * ε)) := by gcongr; linarith
    _ = _ := by rw [hσ]; field_simp; ring

end GoldbachGL.Perron
end

section
open Complex MeasureTheory Set intervalIntegral

namespace GoldbachGL.Perron

private lemma pi_div_two_sub_arctan_le {T : ℝ} (hT : 0 < T) : Real.pi / 2 - Real.arctan T ≤ 1 / T := by
  rw [← Real.arctan_inv_of_pos hT, one_div]
  have h0 : 0 ≤ Real.arctan T⁻¹ := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (by positivity)
  have := Real.le_tan h0 (Real.arctan_lt_pi_div_two _)
  rwa [Real.tan_arctan] at this

lemma norm_integral_sub_le {f : ℝ → ℂ} {C T : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hf : Integrable f)
    (h : ∀ t, ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹) : ‖(∫ t, f t) - ∫ t in (-T)..T, f t‖ ≤ 2 * C / T := by
  have hi : Integrable fun t : ℝ => C * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul C
  rw [← integral_Iic_add_Ioi (b := T) hf.integrableOn hf.integrableOn,
    ← integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  have h1 : ‖∫ t in Ioi T, f t‖ ≤ C * (1 / T) := by
    refine (norm_integral_le_of_norm_le hi.integrableOn (.of_forall h)).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq]
    gcongr; exact pi_div_two_sub_arctan_le hT
  have h2 : ‖∫ t in Iic (-T), f t‖ ≤ C * (1 / T) := by
    refine (norm_integral_le_of_norm_le hi.integrableOn (.of_forall h)).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_Iic_inv_one_add_sq, Real.arctan_neg]
    gcongr; linarith [pi_div_two_sub_arctan_le hT]
  calc _ = ‖(∫ t in Ioi T, f t) + ∫ t in Iic (-T), f t‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ C * (1 / T) + C * (1 / T) := add_le_add h1 h2
    _ = _ := by ring

end GoldbachGL.Perron
end
