import Mathlib

/-!
Complex asymptotics of integer polynomials: upper and lower bounds for `‖p(T)‖` in terms of
`‖T‖`, and an `eventually` calculus for large `‖T‖`.
-/

namespace SIO

open Polynomial Finset

/-- Evaluation of an integer polynomial at a complex number. -/
noncomputable def ev (p : Polynomial ℤ) (T : ℂ) : ℂ := Polynomial.aeval T p

lemma ev_add (p r : Polynomial ℤ) (T : ℂ) : ev (p + r) T = ev p T + ev r T := by
  simp [ev]
lemma ev_sub (p r : Polynomial ℤ) (T : ℂ) : ev (p - r) T = ev p T - ev r T := by
  simp [ev]
lemma ev_mul (p r : Polynomial ℤ) (T : ℂ) : ev (p * r) T = ev p T * ev r T := by
  simp [ev]
lemma ev_pow (p : Polynomial ℤ) (n : ℕ) (T : ℂ) : ev (p ^ n) T = ev p T ^ n := by
  simp [ev]
lemma ev_C (c : ℤ) (T : ℂ) : ev (Polynomial.C c) T = c := by simp [ev]
lemma ev_X (T : ℂ) : ev Polynomial.X T = T := by simp [ev]
lemma ev_one (T : ℂ) : ev 1 T = 1 := by simp [ev]
lemma ev_natCast (n : ℕ) (T : ℂ) : ev (n : Polynomial ℤ) T = n := by simp [ev]
lemma ev_intCast_T (p : Polynomial ℤ) (t : ℤ) : ev p (t : ℂ) = ((p.eval t : ℤ) : ℂ) := by
  rw [ev, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_intCast_map]
  simp

/-- Sum of the absolute values of the coefficients. -/
noncomputable def cS (p : Polynomial ℤ) : ℝ :=
  ∑ i ∈ range (p.natDegree + 1), (|p.coeff i| : ℝ)

lemma cS_nonneg (p : Polynomial ℤ) : 0 ≤ cS p := sum_nonneg (fun _ _ => by positivity)

lemma norm_term (c : ℤ) (T : ℂ) (i : ℕ) : ‖c • T ^ i‖ = (|c| : ℝ) * ‖T‖ ^ i := by
  rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]

lemma norm_ev_le (p : Polynomial ℤ) (T : ℂ) (hT : 1 ≤ ‖T‖) :
    ‖ev p T‖ ≤ cS p * ‖T‖ ^ p.natDegree := by
  rw [ev, aeval_eq_sum_range, cS, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
  rw [norm_term]
  have : ‖T‖ ^ i ≤ ‖T‖ ^ p.natDegree :=
    pow_le_pow_right₀ hT (Nat.lt_succ_iff.mp (mem_range.mp hi))
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma norm_ev_ge (p : Polynomial ℤ) (hp : p ≠ 0) (T : ℂ) (hT : 1 ≤ ‖T‖)
    (hT2 : 2 * cS p ≤ ‖T‖) : ‖T‖ ^ p.natDegree ≤ 2 * ‖ev p T‖ := by
  set n := p.natDegree with hn
  have hsplit : ev p T = ∑ i ∈ range n, p.coeff i • T ^ i + p.coeff n • T ^ n := by
    rw [ev, aeval_eq_sum_range, sum_range_succ]
  have hlc : (1 : ℝ) ≤ |(p.coeff n : ℝ)| := by
    have : p.coeff n ≠ 0 := by rw [hn]; exact leadingCoeff_ne_zero.mpr hp
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have hrest : ‖T‖ * ‖∑ i ∈ range n, p.coeff i • T ^ i‖ ≤ cS p * ‖T‖ ^ n := by
    have h1 : ‖∑ i ∈ range n, p.coeff i • T ^ i‖ ≤ ∑ i ∈ range n, (|p.coeff i| : ℝ) * ‖T‖ ^ i :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun i _ => norm_term _ _ _)))
    have h2 : ‖T‖ * ∑ i ∈ range n, (|p.coeff i| : ℝ) * ‖T‖ ^ i
        ≤ ∑ i ∈ range n, (|p.coeff i| : ℝ) * ‖T‖ ^ n := by
      rw [mul_sum]
      refine sum_le_sum (fun i hi => ?_)
      have : ‖T‖ * ‖T‖ ^ i ≤ ‖T‖ ^ n := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hT (mem_range.mp hi)
      calc ‖T‖ * ((|p.coeff i| : ℝ) * ‖T‖ ^ i) = (|p.coeff i| : ℝ) * (‖T‖ * ‖T‖ ^ i) := by ring
        _ ≤ (|p.coeff i| : ℝ) * ‖T‖ ^ n := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have h3 : ∑ i ∈ range n, (|p.coeff i| : ℝ) * ‖T‖ ^ n ≤ cS p * ‖T‖ ^ n := by
      rw [← sum_mul, cS]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (by intro x hx; simp at hx ⊢; omega)
        (fun _ _ _ => by positivity)
    calc ‖T‖ * ‖∑ i ∈ range n, p.coeff i • T ^ i‖
        ≤ ‖T‖ * ∑ i ∈ range n, (|p.coeff i| : ℝ) * ‖T‖ ^ i :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := h2
      _ ≤ _ := h3
  have htop : ‖p.coeff n • T ^ n‖ = (|p.coeff n| : ℝ) * ‖T‖ ^ n := norm_term _ _ _
  have htri : ‖p.coeff n • T ^ n‖ ≤ ‖ev p T‖ + ‖∑ i ∈ range n, p.coeff i • T ^ i‖ := by
    have e : p.coeff n • T ^ n = ev p T - ∑ i ∈ range n, p.coeff i • T ^ i := by
      rw [hsplit]; ring
    rw [e]; exact norm_sub_le _ _
  have hTn : 0 ≤ ‖T‖ ^ n := by positivity
  have hT0 : 0 < ‖T‖ := by linarith
  have h4 : ‖T‖ * ‖∑ i ∈ range n, p.coeff i • T ^ i‖ ≤ ‖T‖ * (‖T‖ ^ n / 2) := by
    have : cS p * ‖T‖ ^ n ≤ (‖T‖ / 2) * ‖T‖ ^ n := mul_le_mul_of_nonneg_right (by linarith) hTn
    have e : (‖T‖ / 2) * ‖T‖ ^ n = ‖T‖ * (‖T‖ ^ n / 2) := by ring
    linarith
  have h5 : ‖∑ i ∈ range n, p.coeff i • T ^ i‖ ≤ ‖T‖ ^ n / 2 := le_of_mul_le_mul_left h4 hT0
  have h6 : ‖T‖ ^ n ≤ (|p.coeff n| : ℝ) * ‖T‖ ^ n := le_mul_of_one_le_left hTn hlc
  linarith

/-! Eventually, for large `‖T‖`. -/

/-- A property holding for all `T` of large modulus. -/
def EvC (P : ℂ → Prop) : Prop := ∃ R0 : ℝ, ∀ T : ℂ, R0 ≤ ‖T‖ → P T

lemma EvC.and {P Q : ℂ → Prop} (h1 : EvC P) (h2 : EvC Q) : EvC (fun T => P T ∧ Q T) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨max a b, fun T hT => ⟨ha T (le_trans (le_max_left _ _) hT),
    hb T (le_trans (le_max_right _ _) hT)⟩⟩

lemma EvC.mono {P Q : ℂ → Prop} (h : EvC P) (hPQ : ∀ T, P T → Q T) : EvC Q := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun T hT => hPQ T (ha T hT)⟩

lemma evC_ge (r : ℝ) : EvC (fun T => r ≤ ‖T‖) := ⟨r, fun _ h => h⟩

/-- Upper bound `0 ≤ f ≤ C ‖T‖^j` for `‖T‖ ≥ 1`. -/
def ObC (f : ℂ → ℝ) (j : ℕ) : Prop := ∃ C : ℝ, ∀ T : ℂ, 1 ≤ ‖T‖ → 0 ≤ f T ∧ f T ≤ C * ‖T‖ ^ j

/-- Lower bound `‖T‖^j ≤ c f` for large `‖T‖`. -/
def LoC (f : ℂ → ℝ) (j : ℕ) : Prop := ∃ c R0 : ℝ, 0 < c ∧ ∀ T : ℂ, R0 ≤ ‖T‖ → ‖T‖ ^ j ≤ c * f T

lemma ObC.nonneg_C {f : ℂ → ℝ} {j : ℕ} (h : ObC f j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ T : ℂ, 1 ≤ ‖T‖ → 0 ≤ f T ∧ f T ≤ C * ‖T‖ ^ j := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun T hT => ⟨(hC T hT).1, ?_⟩⟩
  exact (hC T hT).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

lemma ObC.mono {f : ℂ → ℝ} {j k : ℕ} (h : ObC f j) (hjk : j ≤ k) : ObC f k := by
  obtain ⟨C, hC0, hC⟩ := h.nonneg_C
  exact ⟨C, fun T hT => ⟨(hC T hT).1, (hC T hT).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hjk) hC0)⟩⟩

lemma ObC.add {f g : ℂ → ℝ} {j : ℕ} (hf : ObC f j) (hg : ObC g j) :
    ObC (fun T => f T + g T) j := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun T hT => ⟨add_nonneg (hC T hT).1 (hD T hT).1,
    by have := (hC T hT).2; have := (hD T hT).2; linarith⟩⟩

lemma ObC.mul {f g : ℂ → ℝ} {j k : ℕ} (hf : ObC f j) (hg : ObC g k) :
    ObC (fun T => f T * g T) (j + k) := by
  obtain ⟨C, hC0, hC⟩ := hf.nonneg_C; obtain ⟨D, hD0, hD⟩ := hg.nonneg_C
  refine ⟨C * D, fun T hT => ⟨mul_nonneg (hC T hT).1 (hD T hT).1, ?_⟩⟩
  have := mul_le_mul (hC T hT).2 (hD T hT).2 (hD T hT).1 (by positivity)
  rw [pow_add]; linarith

lemma ObC.const_mul {f : ℂ → ℝ} {j : ℕ} (hf : ObC f j) {a : ℝ} (ha : 0 ≤ a) :
    ObC (fun T => a * f T) j := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨a * C, fun T hT => ⟨mul_nonneg ha (hC T hT).1, by
    have := mul_le_mul_of_nonneg_left (hC T hT).2 ha; linarith⟩⟩

lemma obC_const {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : ObC (fun _ => a) j :=
  ⟨a, fun T hT => ⟨ha, le_mul_of_one_le_right ha (one_le_pow₀ hT)⟩⟩

lemma obC_normT (j : ℕ) : ObC (fun T => ‖T‖ ^ j) j :=
  ⟨1, fun _ _ => ⟨by positivity, by simp⟩⟩

lemma obC_poly (p : Polynomial ℤ) : ObC (fun T => ‖ev p T‖) p.natDegree :=
  ⟨cS p, fun T hT => ⟨norm_nonneg _, norm_ev_le p T hT⟩⟩

lemma obC_poly_le (p : Polynomial ℤ) {j : ℕ} (h : p.natDegree ≤ j) :
    ObC (fun T => ‖ev p T‖) j := (obC_poly p).mono h

lemma loC_poly (p : Polynomial ℤ) (hp : p ≠ 0) : LoC (fun T => ‖ev p T‖) p.natDegree :=
  ⟨2, max 1 (2 * cS p), by norm_num, fun T hT =>
    norm_ev_ge p hp T (le_trans (le_max_left _ _) hT) (le_trans (le_max_right _ _) hT)⟩

lemma LoC.pos {f : ℂ → ℝ} {j : ℕ} (h : LoC f j) : EvC (fun T => 0 < f T) := by
  obtain ⟨c, R0, hc, h⟩ := h
  refine ⟨max R0 1, fun T hT => ?_⟩
  have h1 := h T (le_trans (le_max_left _ _) hT)
  have hT1 : 0 < ‖T‖ := by linarith [le_max_right R0 1]
  have : 0 < ‖T‖ ^ j := by positivity
  by_contra hneg; push Not at hneg
  nlinarith

lemma LoC.mul {f g : ℂ → ℝ} {j k : ℕ} (hf : LoC f j) (hg : LoC g k) :
    LoC (fun T => f T * g T) (j + k) := by
  obtain ⟨c, R0, hc, h1⟩ := hf
  obtain ⟨d, R1, hd, h2⟩ := hg
  refine ⟨c * d, max R0 R1, mul_pos hc hd, fun T hT => ?_⟩
  have a1 := h1 T (le_trans (le_max_left _ _) hT)
  have a2 := h2 T (le_trans (le_max_right _ _) hT)
  rw [pow_add]
  have := mul_le_mul a1 a2 (by positivity) (by nlinarith [pow_nonneg (norm_nonneg T) j])
  linarith

lemma LoC.mono {f g : ℂ → ℝ} {j : ℕ} (hf : LoC f j) (h : ∀ T, f T ≤ g T) : LoC g j := by
  obtain ⟨c, R0, hc, h1⟩ := hf
  exact ⟨c, R0, hc, fun T hT => (h1 T hT).trans (mul_le_mul_of_nonneg_left (h T) hc.le)⟩

lemma LoC.deg_le {f : ℂ → ℝ} {j k : ℕ} (hf : LoC f j) (hk : k ≤ j) : LoC f k := by
  obtain ⟨c, R0, hc, h1⟩ := hf
  exact ⟨c, max R0 1, hc, fun T hT =>
    (pow_le_pow_right₀ (le_trans (le_max_right _ _) hT) hk).trans
      (h1 T (le_trans (le_max_left _ _) hT))⟩

lemma loC_normT (j : ℕ) : LoC (fun T => ‖T‖ ^ j) j := ⟨1, 0, one_pos, fun T _ => by simp⟩

lemma evC_lt {f g : ℂ → ℝ} {i j : ℕ} (hf : ObC f i) (hg : LoC g j) (hij : i < j) :
    EvC (fun T => f T < g T) := by
  obtain ⟨C, hC0, hC⟩ := hf.nonneg_C
  obtain ⟨c, R0, hc, h1⟩ := hg
  refine ⟨max (max R0 1) (C * c + 1), fun T hT => ?_⟩
  have hT1 : 1 ≤ ‖T‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTc : C * c + 1 ≤ ‖T‖ := le_trans (le_max_right _ _) hT
  have a1 := h1 T (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
  have a2 := (hC T hT1).2
  have hpi : 0 < ‖T‖ ^ i := by positivity
  have a3 : ‖T‖ ^ i * ‖T‖ ≤ ‖T‖ ^ j := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hT1 hij
  have a4 : (C * c) * ‖T‖ ^ i < ‖T‖ * ‖T‖ ^ i := by
    have : C * c < ‖T‖ := by linarith
    exact mul_lt_mul_of_pos_right this hpi
  have a5 : c * (C * ‖T‖ ^ i) < c * g T := by
    have : c * (C * ‖T‖ ^ i) = (C * c) * ‖T‖ ^ i := by ring
    rw [this]; nlinarith
  have := lt_of_mul_lt_mul_left a5 hc.le
  linarith

lemma evC_le {f g : ℂ → ℝ} {i j : ℕ} (hf : ObC f i) (hg : LoC g j) (hij : i < j) :
    EvC (fun T => f T ≤ g T) := (evC_lt hf hg hij).mono (fun _ h => h.le)

end SIO
