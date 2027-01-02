import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.LimitDensity
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.DeficitRatio

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open scoped BigOperators
open Filter Topology MeasureTheory
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### Part 2: Finite-volume characteristic function `phiLat` and free LLT for `p0` -/

def p0Ext (l : ℕ) (t : ℝ) (p : ℤ) : ℝ :=
  if 0 ≤ p then p0 l t p.toNat else 0

def modeChar (l : ℕ) (t : ℝ) (x : NonzeroX l) (v : ℝ) : ℂ :=
  let u := t / R l ^ 2
  let q := modeQ l t x.1
  Complex.exp (-Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ)) *
    ((1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))))

def phiLat (l : ℕ) (t : ℝ) (v : ℝ) : ℂ :=
  ∏ x : NonzeroX l, modeChar l t x v

lemma norm_modeChar_sq_inv {l : ℕ} {t : ℝ} (_ht : 0 < t) (x : NonzeroX l) (v : ℝ) :
    let u := t / R l ^ 2
    let q := modeQ l t x.1
    ‖1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))‖ ^ 2 =
      (1 - q) ^ 2 + 2 * q * (1 - Real.cos (v * u)) := by
  intro u q
  have heuler : Complex.exp (Complex.I * ((v * u : ℝ) : ℂ)) =
      (Real.cos (v * u) : ℂ) + (Real.sin (v * u) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [heuler, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.add_re,
    Complex.I_re, mul_zero, add_zero, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.add_im, Complex.I_im, mul_one, zero_add, zero_mul, sub_zero, zero_sub]
  have hcs := Real.cos_sq_add_sin_sq (v * u)
  linear_combination q ^ 2 * hcs

lemma norm_modeChar_le_one {l : ℕ} {t : ℝ} (ht : 0 < t) (x : NonzeroX l) (v : ℝ) :
    ‖modeChar l t x v‖ ≤ 1 := by
  unfold modeChar
  set u := t / R l ^ 2
  set q := modeQ l t x.1
  have hq0 : 0 < q := modeQ_pos l t x.1
  have hq1 : q < 1 := modeQ_lt_one ht x.2
  have hexp1 : ‖Complex.exp (-Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ))‖ = 1 := by
    have : -Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ) =
        ((-(v * u * (q / (1 - q))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp1, one_mul, norm_div]
  have hnum : ‖(1 : ℂ) - (q : ℂ)‖ = 1 - q := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hq1)]
  rw [hnum]
  have hden2 := norm_modeChar_sq_inv ht x v
  have hcos : 0 ≤ 1 - Real.cos (v * u) := by linarith [Real.cos_le_one (v * u)]
  have hden_ge : 1 - q ≤ ‖1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))‖ := by
    have hsq : (1 - q) ^ 2 ≤ ‖1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))‖ ^ 2 := by
      rw [hden2]; nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (sub_pos.mpr hq1).le, Real.sqrt_sq (norm_nonneg _)] at this
  exact (div_le_one (lt_of_lt_of_le (sub_pos.mpr hq1) hden_ge)).mpr hden_ge

lemma norm_cexp_I_sub_one_sub_I_le (s : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)‖ ≤ s ^ 2 / 2 := by
  -- Use `|cos s - 1| ≤ s^2 / 2` and `|sin s - s| ≤ |s|^3 / 6`... wait, even simpler:
  -- `‖exp(i s) - 1 - i s‖^2 = (cos s - 1)^2 + (sin s - s)^2`? Easier: fundamental theorem of calculus!
  -- `exp(i s) - 1 - i s = ∫_0^s i * (exp(i t) - 1) dt` and `‖exp(i t) - 1‖ ≤ |t|`!
  have h1 : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
    intro t
    have heq : Complex.exp (Complex.I * (t : ℂ)) - 1 =
        (Real.cos t - 1 : ℝ) + Complex.I * (Real.sin t : ℝ) := by
      rw [mul_comm, Complex.exp_mul_I]; push_cast; ring
    have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = 2 * (1 - Real.cos t) := by
      rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      have hcs := Real.cos_sq_add_sin_sq t
      nlinarith
    have hle : 2 * (1 - Real.cos t) ≤ t ^ 2 := by linarith [one_sub_cos_le_half_sq t]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  -- Apply MVT on `[0, s]` or `[s, 0]` to `g(t) = exp(i t) - 1 - i t`, whose derivative is `i (exp(i t) - 1)`!
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ))
      (Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := HasDerivAt.cexp hlin
    convert (hexp.fun_sub (hasDerivAt_const t (1 : ℂ))).fun_sub hlin using 1; ring
  have hnorm_eq : ∀ s : ℝ, 0 ≤ s →
      ‖Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)‖ ≤ s ^ 2 / 2 := by
    intro s hs
    have hftc : (∫ t in (0 : ℝ)..s, Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) =
        (Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)) -
        (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) - 1 - Complex.I * ((0 : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) ?_
      exact (Continuous.intervalIntegrable (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const)) _ _)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, sub_zero] at hftc
    rw [← hftc]
    have hbd : ‖∫ t in (0 : ℝ)..s, Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)‖ ≤
        ∫ t in (0 : ℝ)..s, t := by
      refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
      refine intervalIntegral.integral_mono_on hs
        ((continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const)).norm.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _) fun t ht => ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (h1 t).trans_eq (abs_of_nonneg ht.1)
    have hint_t : ∫ t in (0 : ℝ)..s, t = s ^ 2 / 2 := by
      rw [integral_id]; ring
    rwa [hint_t] at hbd
  rcases le_or_gt 0 s with hs | hs
  · exact hnorm_eq s hs
  · have hconj : Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ) =
        star (Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1 - Complex.I * ((-s : ℝ) : ℂ)) := by
      rw [Complex.star_def, map_sub, map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hconj, norm_star]
    simpa [neg_sq] using hnorm_eq (-s) (by linarith)

/-- Universal quadratic tail bound: `‖modeChar l t x v - 1‖ ≤ (v² / 128) * (cSq l x)⁻²`. -/
lemma norm_modeChar_sub_one_le {l : ℕ} {t : ℝ} (ht : 0 < t) (x : NonzeroX l) (v : ℝ) :
    ‖modeChar l t x v - 1‖ ≤ (v ^ 2 / 128) * (cSq l x.1) ^ (-2 : ℤ) := by
  set u := t / R l ^ 2
  set q := modeQ l t x.1
  set μ := q / (1 - q)
  set θ := v * u
  have hq0 : 0 < q := modeQ_pos l t x.1
  have hq1 : q < 1 := modeQ_lt_one ht x.2
  have hden_ne : (1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
    intro h
    have hsq : ‖1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
        (1 - q) ^ 2 + 2 * q * (1 - Real.cos θ) := norm_modeChar_sq_inv ht x v
    rw [h, norm_zero, zero_pow two_ne_zero] at hsq
    have hcos : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have hpos : 0 < (1 - q) ^ 2 := pow_pos (sub_pos.mpr hq1) 2
    nlinarith
  have h1q_ne : (1 - (q : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have halg : modeChar l t x v - 1 =
      ((1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
        ((Complex.exp (Complex.I * ((-μ * θ : ℝ) : ℂ)) - 1 - Complex.I * ((-μ * θ : ℝ) : ℂ)) +
          (μ : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ))) := by
    change Complex.exp (-Complex.I * ((v * u * μ : ℝ) : ℂ)) *
        ((1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - 1 = _
    have hμ : (1 - (q : ℂ)) * (μ : ℂ) = (q : ℂ) := by
      dsimp [μ]; rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      rw [mul_div_cancel₀ _ (sub_pos.mpr hq1).ne']
    have hexp_eq : Complex.exp (-Complex.I * ((v * u * μ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-μ * θ : ℝ) : ℂ)) := by
      congr 1; dsimp [θ]; push_cast; ring
    rw [hexp_eq]
    field_simp [hden_ne]
    push_cast
    linear_combination (Complex.I * (θ : ℂ) + (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ))) * hμ.symm
  rw [halg, norm_mul]
  have hpre_le : ‖(1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ 1 := by
    have h := norm_modeChar_le_one ht x v
    unfold modeChar at h
    have hexp1 : ‖Complex.exp (-Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ) =
          ((-(v * u * (q / (1 - q))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rwa [norm_mul, hexp1, one_mul] at h
  have hbrack : ‖(Complex.exp (Complex.I * ((-μ * θ : ℝ) : ℂ)) - 1 - Complex.I * ((-μ * θ : ℝ) : ℂ)) +
      (μ : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ))‖ ≤
      (1 / 2 : ℝ) * (q / (1 - q) ^ 2) * (v * u) ^ 2 := by
    have h1 := norm_cexp_I_sub_one_sub_I_le (-μ * θ)
    have h2 := norm_cexp_I_sub_one_sub_I_le θ
    have hμ0 : 0 ≤ μ := div_nonneg hq0.le (sub_pos.mpr hq1).le
    have hsum : μ ^ 2 + μ = q / (1 - q) ^ 2 := by
      dsimp [μ]; field_simp [(sub_pos.mpr hq1).ne']; ring
    calc _ ≤ ‖Complex.exp (Complex.I * ((-μ * θ : ℝ) : ℂ)) - 1 - Complex.I * ((-μ * θ : ℝ) : ℂ)‖ +
          ‖(μ : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ))‖ := norm_add_le _ _
      _ ≤ (-μ * θ) ^ 2 / 2 + μ * (θ ^ 2 / 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0]
          have := mul_le_mul_of_nonneg_left h2 hμ0
          linarith
      _ = (1 / 2 : ℝ) * (μ ^ 2 + μ) * θ ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (q / (1 - q) ^ 2) * (v * u) ^ 2 := by rw [hsum]
  have hu_pos : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  have htx : 0 < t * en l x.1 := mul_pos ht (en_pos x.2)
  have hq_bd : u ^ 2 * (q / (1 - q) ^ 2) ≤ (1 / 64 : ℝ) * (cSq l x.1) ^ (-2 : ℤ) := by
    have h1 : q / (1 - q) ^ 2 ≤ (t * en l x.1) ^ (-2 : ℤ) := by
      dsimp [q]; rw [modeQ, neg_mul]; exact exp_div_sub_one_sq_le htx
    have h2 : 8 * u * cSq l x.1 ≤ t * en l x.1 := by
      have hen := en_ge_cSq l x.1
      have hR : R l ≠ 0 := (R_pos l).ne'
      have heq : 8 * u * cSq l x.1 = t * (8 * cSq l x.1 / R l ^ 2) := by dsimp [u]; field_simp [hR]
      rw [heq]; exact mul_le_mul_of_nonneg_left hen ht.le
    have hpos8 : 0 < 8 * u * cSq l x.1 := by have := cSq_ge_one x.2; positivity
    have h3 : (t * en l x.1) ^ (-2 : ℤ) ≤ (8 * u * cSq l x.1) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      exact inv_anti₀ (pow_pos hpos8 2) (pow_le_pow_left₀ hpos8.le h2 2)
    have h4 : u ^ 2 * (8 * u * cSq l x.1) ^ (-2 : ℤ) = (1 / 64 : ℝ) * (cSq l x.1) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]; field_simp [hu_pos.ne']; ring
    calc u ^ 2 * (q / (1 - q) ^ 2)
        ≤ u ^ 2 * (t * en l x.1) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
      _ ≤ u ^ 2 * (8 * u * cSq l x.1) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
      _ = (1 / 64 : ℝ) * (cSq l x.1) ^ (-2 : ℤ) := h4
  calc _ ≤ 1 * ((1 / 2 : ℝ) * (q / (1 - q) ^ 2) * (v * u) ^ 2) :=
        mul_le_mul hpre_le hbrack (norm_nonneg _) zero_le_one
    _ = (v ^ 2 / 2) * (u ^ 2 * (q / (1 - q) ^ 2)) := by ring
    _ ≤ (v ^ 2 / 2) * ((1 / 64 : ℝ) * (cSq l x.1) ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hq_bd (by positivity)
    _ = (v ^ 2 / 128) * (cSq l x.1) ^ (-2 : ℤ) := by ring

lemma norm_prod_sub_one_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ)
    (h1 : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - 1‖ ≤ ∑ i ∈ s, ‖a i - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx1 : ‖a x‖ ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs1 : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsplit : a x * (∏ i ∈ s, a i) - 1 = a x * ((∏ i ∈ s, a i) - 1) + (a x - 1) := by ring
    rw [hsplit]
    calc ‖a x * ((∏ i ∈ s, a i) - 1) + (a x - 1)‖
        ≤ ‖a x * ((∏ i ∈ s, a i) - 1)‖ + ‖a x - 1‖ := norm_add_le _ _
      _ = ‖a x‖ * ‖(∏ i ∈ s, a i) - 1‖ + ‖a x - 1‖ := by rw [norm_mul]
      _ ≤ 1 * ‖(∏ i ∈ s, a i) - 1‖ + ‖a x - 1‖ := by
          have := mul_le_mul_of_nonneg_right hx1 (norm_nonneg ((∏ i ∈ s, a i) - 1))
          linarith
      _ ≤ ‖a x - 1‖ + ∑ i ∈ s, ‖a i - 1‖ := by linarith [ih hs1]

/-- Uniform integrable majorant for `phiLat l t v` on `|v| ≤ π / u` whenever `u ≤ 1`! -/
lemma norm_phiLat_le_majorant {l : ℕ} {t : ℝ} (ht : 0 < t)
    (hu1 : t / R l ^ 2 ≤ 1) {v : ℝ} (hv : |v| ≤ Real.pi / (t / R l ^ 2)) :
    ‖phiLat l t v‖ ≤ (1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ^ (-(2 : ℝ)) := by
  set u := t / R l ^ 2
  have hu : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  have hθ : |v * u| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos hu]
    exact (le_div_iff₀ hu).mp hv
  -- Four distinct unit modes in `NonzeroX l`: `±e_0, ±e_1` (distinct since `l + 3 ≥ 3`!).
  have h1_ne0 : (1 : ZMod (l + 3)) ≠ 0 := by
    have : Fact (1 < l + 3) := ⟨by omega⟩
    exact one_ne_zero
  have h1_ne_neg1 : (1 : ZMod (l + 3)) ≠ (-1 : ZMod (l + 3)) := by
    intro h
    have h2 : (2 : ZMod (l + 3)) = 0 := by
      have : (1 : ZMod (l + 3)) + 1 = 0 := by linear_combination h
      norm_num at this; exact this
    have hv2 := congr_arg ZMod.val h2
    rw [ZMod.val_zero] at hv2
    have : (2 : ZMod (l + 3)).val = 2 % (l + 3) := by simpa using ZMod.val_natCast (l + 3) 2
    rw [this, Nat.mod_eq_of_lt (by omega)] at hv2
    omega
  let x1 : NonzeroX l := ⟨fun i => if i = 0 then 1 else 0, fun h => h1_ne0 (by simpa using congr_fun h 0)⟩
  let x2 : NonzeroX l := ⟨fun i => if i = 0 then -1 else 0, fun h => h1_ne0 (neg_eq_zero.mp (by simpa using congr_fun h 0))⟩
  let x3 : NonzeroX l := ⟨fun i => if i = 1 then 1 else 0, fun h => h1_ne0 (by simpa using congr_fun h 1)⟩
  let x4 : NonzeroX l := ⟨fun i => if i = 1 then -1 else 0, fun h => h1_ne0 (neg_eq_zero.mp (by simpa using congr_fun h 1))⟩
  set S4 : Finset (NonzeroX l) := {x1, x2, x3, x4}
  have hcard4 : S4.card = 4 := by
    have h12 : x1 ≠ x2 := fun h => h1_ne_neg1 (by simpa [x1, x2] using congr_fun (congr_arg Subtype.val h) 0)
    have h13 : x1 ≠ x3 := fun h => h1_ne0 (by simpa [x1, x3] using congr_fun (congr_arg Subtype.val h) 0)
    have h14 : x1 ≠ x4 := fun h => h1_ne0 (by simpa [x1, x4] using congr_fun (congr_arg Subtype.val h) 0)
    have h23 : x2 ≠ x3 := fun h => h1_ne0 (neg_eq_zero.mp (by simpa [x2, x3] using congr_fun (congr_arg Subtype.val h) 0))
    have h24 : x2 ≠ x4 := fun h => h1_ne0 (neg_eq_zero.mp (by simpa [x2, x4] using congr_fun (congr_arg Subtype.val h) 0))
    have h34 : x3 ≠ x4 := fun h => h1_ne_neg1 (by simpa [x3, x4] using congr_fun (congr_arg Subtype.val h) 1)
    simp [S4, h12, h13, h14, h23, h24, h34]
  have hcSq1 : ∀ x ∈ S4, cSq l x.1 = 1 := by
    intro x hx
    have hc1 : cCoord l (1 : ZMod (l + 3)) = 1 := by
      have := cCoord_of_int l 1 (by omega) (by omega); simpa using this
    have hc_1 : cCoord l (-1 : ZMod (l + 3)) = -1 := by
      have := cCoord_of_int l (-1) (by omega) (by omega); simpa using this
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [cSq, cVec, x1, x2, x3, x4, Fin.sum_univ_three, cCoord_zero, hc1, hc_1]
  have hfac_bd : ∀ x ∈ S4,
      ‖modeChar l t x v‖ ≤ (1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ^ (-(1 : ℝ) / 2) := by
    intro x hx
    set q := modeQ l t x.1
    have hq0 : 0 < q := modeQ_pos l t x.1
    have hq1 : q < 1 := modeQ_lt_one ht x.2
    have hen_le : t * en l x.1 ≤ 2 * Real.pi ^ 2 * u := by
      have hen := en_le_cSq l x.1
      rw [hcSq1 x hx, mul_one] at hen
      have hR : R l ≠ 0 := (R_pos l).ne'
      have heq : 2 * Real.pi ^ 2 * u = t * (2 * Real.pi ^ 2 / R l ^ 2) := by dsimp [u]; field_simp [hR]
      rw [heq]; exact mul_le_mul_of_nonneg_left hen ht.le
    have hq_lb : Real.exp (-2 * Real.pi ^ 2) ≤ q := by
      dsimp [q]; unfold modeQ; apply Real.exp_le_exp.mpr
      have : t * en l x.1 ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
      linarith
    have h1q_ub : 1 - q ≤ 2 * Real.pi ^ 2 * u := by
      have h1 := Real.add_one_le_exp (-t * en l x.1)
      dsimp [q]; unfold modeQ; linarith
    have hratio : Real.exp (-2 * Real.pi ^ 2) / (4 * Real.pi ^ 4 * u ^ 2) ≤ q / (1 - q) ^ 2 := by
      have hsq : (1 - q) ^ 2 ≤ 4 * Real.pi ^ 4 * u ^ 2 := by
        have := pow_le_pow_left₀ (sub_pos.mpr hq1).le h1q_ub 2
        linarith
      calc Real.exp (-2 * Real.pi ^ 2) / (4 * Real.pi ^ 4 * u ^ 2)
          ≤ q / (4 * Real.pi ^ 4 * u ^ 2) := div_le_div_of_nonneg_right hq_lb (by positivity)
        _ ≤ q / (1 - q) ^ 2 := div_le_div_of_nonneg_left hq0.le (pow_pos (sub_pos.mpr hq1) 2) hsq
    have hcos_lb : (2 / Real.pi ^ 2) * (v * u) ^ 2 ≤ 1 - Real.cos (v * u) := one_sub_cos_ge_sq hθ
    have hden_lb : (1 - q) ^ 2 * (1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ≤
        ‖1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))‖ ^ 2 := by
      rw [norm_modeChar_sq_inv ht x v]
      have hmul : (1 - q) ^ 2 * ((Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ≤
          2 * q * (1 - Real.cos (v * u)) := by
        have hstep1 : 2 * q * ((2 / Real.pi ^ 2) * (v * u) ^ 2) ≤ 2 * q * (1 - Real.cos (v * u)) :=
          mul_le_mul_of_nonneg_left hcos_lb (by positivity)
        have hstep2 : (1 - q) ^ 2 * ((Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ≤
            2 * q * ((2 / Real.pi ^ 2) * (v * u) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right hratio (pow_pos (sub_pos.mpr hq1) 2).le
          rw [div_mul_cancel₀ _ (pow_pos (sub_pos.mpr hq1) 2).ne'] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 * (v * u) ^ 2 / Real.pi ^ 2 by positivity)
          have hL : Real.exp (-2 * Real.pi ^ 2) / (4 * Real.pi ^ 4 * u ^ 2) * (1 - q) ^ 2 *
              (4 * (v * u) ^ 2 / Real.pi ^ 2) =
              (1 - q) ^ 2 * ((Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) := by
            field_simp [hu.ne', Real.pi_ne_zero]
          have hR : q * (4 * (v * u) ^ 2 / Real.pi ^ 2) = 2 * q * ((2 / Real.pi ^ 2) * (v * u) ^ 2) := by ring
          rwa [hL, hR] at h2
        exact hstep2.trans hstep1
      linarith
    -- Take square roots and divide!
    unfold modeChar
    have hexp1 : ‖Complex.exp (-Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ) =
          ((-(v * u * (q / (1 - q))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp1, one_mul, norm_div]
    have hnum : ‖(1 : ℂ) - (q : ℂ)‖ = 1 - q := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hq1)]
    rw [hnum]
    set A : ℝ := 1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2
    have hApos : 0 < A := by dsimp [A]; positivity
    have hsqrt := Real.sqrt_le_sqrt hden_lb
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_pos.mpr hq1).le, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hden_pos : 0 < ‖1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))‖ :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hq1) (Real.sqrt_pos.mpr hApos)) hsqrt
    rw [neg_div, Real.rpow_neg hApos.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hden_pos]
    have := mul_le_mul_of_nonneg_left hsqrt (inv_pos.mpr (Real.sqrt_pos.mpr hApos)).le
    rw [mul_comm (1 - q) (Real.sqrt A), ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hApos).ne', one_mul] at this
    exact this
  unfold phiLat
  rw [norm_prod, ← Finset.prod_mul_prod_compl S4]
  have hcompl : ∏ x ∈ S4ᶜ, ‖modeChar l t x v‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun x _ => norm_modeChar_le_one ht x v)
  have hS4_le : ∏ x ∈ S4, ‖modeChar l t x v‖ ≤
      (1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ^ (-(2 : ℝ)) := by
    calc ∏ x ∈ S4, ‖modeChar l t x v‖
        ≤ ∏ _x ∈ S4, (1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ^ (-(1 : ℝ) / 2) := by
          gcongr with x hx
          exact hfac_bd x hx
      _ = ((1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ^ (-(1 : ℝ) / 2)) ^ 4 := by
          rw [Finset.prod_const, hcard4]
      _ = (1 + (Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6) * v ^ 2) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_mul_natCast (by positivity),
            show -(1 : ℝ) / 2 * (4 : ℕ) = -(2 : ℝ) by norm_num]
  have hprod_le := mul_le_mul hS4_le hcompl (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  rwa [mul_one] at hprod_le

/-- Pointwise convergence `phiLat l (β l) v → phi v` for every `v : ℝ` (needs ONLY `u → 0` and `β → ∞`!). -/
theorem tendsto_phiLat {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (_hβ_top : Tendsto β atTop atTop) (v : ℝ) :
    Tendsto (fun l => phiLat l (β l) v) atTop (𝓝 (phi v)) := by
  let u : ℕ → ℝ := fun l => β l / R l ^ 2
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Pick a finite box `B_M ⊆ KLat \ {0}` so BOTH the `phi` tail and the uniform `phiLat` tail are `< ε / 4`!
  have hhas_phi := hasProd_phi v
  -- `HasProd.tendsto_prod_nat` or `Metric.tendsto_atTop` on `Finset KLat`:
  have htail_sum : Tendsto (fun s : Finset KLat =>
      ∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ))
      atTop (𝓝 (∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ))) :=
    sum_int_rpow_neg_four_lt.hasSum
  have hev_fin : ∀ᶠ s : Finset KLat in atTop,
      ‖(∏ k ∈ s, phiFactor v k) - phi v‖ < ε / 3 ∧
      (v ^ 2 / 128) * ((∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
        ∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) < ε / 3 := by
    have h1 := (Metric.tendsto_nhds.mp hhas_phi) (ε / 3) (by positivity)
    have h2 : ∀ᶠ s : Finset KLat in atTop,
        |(∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
         (∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ))| <
          ε / (3 * (v ^ 2 / 128 + 1)) :=
      (Metric.tendsto_nhds.mp htail_sum) (ε / (3 * (v ^ 2 / 128 + 1))) (by positivity)
    filter_upwards [h1, h2] with s hs1 hs2
    refine ⟨by simpa [dist_eq_norm] using hs1, ?_⟩
    have habs : |(∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
        ∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)| <
        ε / (3 * (v ^ 2 / 128 + 1)) := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hs2
    have hle := (abs_lt.mp habs).2
    have hnn : 0 ≤ (∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
        ∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ) := by
      have := sum_int_rpow_neg_four_lt.sum_le_tsum s (fun k _ => by split_ifs <;> positivity)
      linarith
    have hmul : (v ^ 2 / 128) * ((∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
        ∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) ≤
        (v ^ 2 / 128 + 1) * ((∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
        ∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) := by nlinarith
    have hlt : (v ^ 2 / 128 + 1) * ((∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
        ∑ k ∈ s, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) < ε / 3 := by
      have hpos : 0 < v ^ 2 / 128 + 1 := by positivity
      have := mul_lt_mul_of_pos_left hle hpos
      have heq : (v ^ 2 / 128 + 1) * (ε / (3 * (v ^ 2 / 128 + 1))) = ε / 3 := by field_simp [hpos.ne']
      linarith
    linarith
  obtain ⟨S, hS_phi, hS_tail⟩ := hev_fin.exists
  set S' : Finset KLat := S.erase 0
  have hS'_phi : ‖(∏ k ∈ S', phiFactor v k) - phi v‖ < ε / 3 := by
    have heq : ∏ k ∈ S', phiFactor v k = ∏ k ∈ S, phiFactor v k := by
      by_cases h0 : (0 : KLat) ∈ S
      · rw [← Finset.mul_prod_erase S _ h0]; simp [S', phiFactor]
      · simp [S', Finset.erase_eq_of_notMem h0]
    rwa [heq]
  have hS'_tail : (v ^ 2 / 128) * ((∑' k : KLat, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) -
      ∑ k ∈ S', if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) < ε / 3 := by
    have heq : (∑ k ∈ S', if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)) =
        ∑ k ∈ S, if k = 0 then (0 : ℝ) else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ) := by
      by_cases h0 : (0 : KLat) ∈ S
      · rw [← Finset.add_sum_erase S _ h0]; simp [S']
      · simp [S', Finset.erase_eq_of_notMem h0]
    rwa [heq]
  -- Pick `N₀` so that for all `l ≥ N₀`, every `k ∈ S'` maps into `NonzeroX l` with `cVec l x_k = k`.
  set M0 : ℕ := S'.sup (fun k => (Finset.univ : Finset (Fin 3)).sup fun i => (k i).natAbs)
  have hcore_conv : ∀ (k : KLat) (hk : k ∈ S'),
      Tendsto (fun l : ℕ =>
        if hl : 2 * M0 < l + 3 then
          modeChar l (β l) ⟨fun i => (k i : ZMod (l + 3)), fun h0 => by
            have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
            have hc : cVec l (fun i => (k i : ZMod (l + 3))) = k := by
              funext i
              have habs : (k i).natAbs ≤ M0 :=
                le_trans (Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i))
                  (Finset.le_sup (f := fun k => (Finset.univ : Finset (Fin 3)).sup fun i => (k i).natAbs) hk)
              exact cCoord_of_int l (k i) (by omega) (by omega)
            rw [h0] at hc
            have hz : cVec l 0 = 0 := funext fun _ => cCoord_zero l
            exact hk_ne (hc.symm.trans hz)⟩ v
        else 1) atTop (𝓝 (phiFactor v k)) := by
    intro k hk
    have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
    have heps_pos : 0 < epsK k := epsK_pos hk_ne
    -- Show `R l^2 * en l x_k → epsK k`!
    have hR2en : Tendsto (fun l : ℕ =>
        if hl : 2 * M0 < l + 3 then R l ^ 2 * en l (fun i => (k i : ZMod (l + 3))) else epsK k)
        atTop (𝓝 (epsK k)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hR_top : Tendsto (fun l : ℕ => R l ^ 2) atTop atTop := by
        have hR : Tendsto R atTop atTop := by
          rw [tendsto_atTop_atTop]; intro b; refine ⟨Nat.ceil (max b 0), fun l hl => ?_⟩
          unfold R; have : max b 0 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl); linarith [le_max_left b 0]
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hR
      have hinv : Tendsto (fun l : ℕ => (2 * Real.pi ^ 4 / 3) * (∑ i : Fin 3, (k i : ℝ) ^ 4) / R l ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hR_top).const_mul _
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hinv) δ hδ
      refine ⟨max N1 (2 * M0), fun l hl => ?_⟩
      have hl1 : N1 ≤ l := (le_max_left _ _).trans hl
      have hl2 : 2 * M0 < l + 3 := by have := (le_max_right N1 (2 * M0)).trans hl; omega
      simp only [hl2, ↓reduceDIte, Real.dist_eq]
      have hc : cVec l (fun i => (k i : ZMod (l + 3))) = k := by
        funext i
        have habs : (k i).natAbs ≤ M0 :=
          le_trans (Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i))
            (Finset.le_sup (f := fun k => (Finset.univ : Finset (Fin 3)).sup fun i => (k i).natAbs) hk)
        exact cCoord_of_int l (k i) (by omega) (by omega)
      have happ := en_approx_cSq l (fun i => (k i : ZMod (l + 3)))
      rw [cSq, hc] at happ
      have hbd := hN1 l hl1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
      exact happ.trans_lt hbd
    -- Now let `α l := β l * en l x_k = u l * (R l^2 * en l x_k)` → `0`, and `α l / u l → epsK k`!
    let α : ℕ → ℝ := fun l =>
      if hl : 2 * M0 < l + 3 then β l * en l (fun i => (k i : ZMod (l + 3))) else u l * epsK k
    have hα_div_u : Tendsto (fun l => α l / u l) atTop (𝓝 (epsK k)) := by
      refine hR2en.congr fun l => ?_
      dsimp [α, u]
      have hRne : R l ≠ 0 := (R_pos l).ne'
      have hβne : β l ≠ 0 := (hβ_pos l).ne'
      split_ifs with hl <;> field_simp [hRne, hβne]
    have hα0 : Tendsto α atTop (𝓝 0) := by
      have h := hu0.mul hα_div_u
      rw [zero_mul] at h
      refine h.congr fun l => ?_
      rw [mul_div_cancel₀ _ (hu_pos l).ne']
    -- Key 1D limit `(1 - exp(-z)) / z → 1` as `z → 0` (in `ℂ` as well!).
    have hexp_lim_R : Tendsto (fun z : ℝ => (1 - Real.exp (-z)) / z) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun z : ℝ => 1 - Real.exp (-z)) 1 0 := by
        have d1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (Real.exp (-0) * (-1)) 0 :=
          HasDerivAt.comp 0 (Real.hasDerivAt_exp (-0)) (hasDerivAt_neg 0)
        convert (hasDerivAt_const 0 (1 : ℝ)).fun_sub d1 using 1; simp
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      refine hslope.congr' (Eventually.of_forall fun z => ?_)
      simp [slope_def_field]
    have hexp_lim_C : Tendsto (fun w : ℂ => (1 - Complex.exp w) / w) (𝓝[≠] 0) (𝓝 (-1 : ℂ)) := by
      have hd : HasDerivAt (fun w : ℂ => 1 - Complex.exp w) (-1 : ℂ) 0 := by
        convert (hasDerivAt_const 0 (1 : ℂ)).fun_sub (Complex.hasDerivAt_exp 0) using 1; simp
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      refine hslope.congr' (Eventually.of_forall fun w => ?_)
      simp [slope_def_field]
    have hα_ne0 : ∀ᶠ l in atTop, α l ≠ 0 := by
      filter_upwards [hα_div_u.eventually (Ioi_mem_nhds (by linarith : epsK k / 2 < epsK k))] with l hl
      have hpos : 0 < α l / u l := lt_trans (by linarith) hl
      have : 0 < α l := by
        have := mul_pos hpos (hu_pos l)
        rwa [div_mul_cancel₀ _ (hu_pos l).ne'] at this
      exact this.ne'
    -- Limit of `u l * (q / (1 - q)) = (u l / α l) * Real.exp (-α l) / ((1 - Real.exp (-α l)) / α l) → 1 / epsK k`!
    have hmu_lim : Tendsto (fun l => u l * (Real.exp (-α l) / (1 - Real.exp (-α l)))) atTop (𝓝 ((epsK k)⁻¹)) := by
      have h1 : Tendsto (fun l => (α l / u l)⁻¹) atTop (𝓝 ((epsK k)⁻¹)) := hα_div_u.inv₀ heps_pos.ne'
      have h2 : Tendsto (fun l => Real.exp (-α l)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hα0.neg
      have h3 : Tendsto (fun l => (1 - Real.exp (-α l)) / α l) atTop (𝓝 1) :=
        hexp_lim_R.comp (tendsto_nhdsWithin_iff.mpr ⟨hα0, hα_ne0⟩)
      have hcomb := (h1.mul h2).div h3 one_ne_zero
      rw [mul_one, div_one] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hα_ne0] with l hαl
      dsimp only [Pi.div_apply]
      field_simp [hαl, (hu_pos l).ne']
    -- Limit of `(1 - exp(-α l)) / (1 - exp(-α l + i v u l)) → 1 / (1 - i v / epsK k)`!
    have hrat_lim : Tendsto (fun l => ((1 - Real.exp (-α l) : ℝ) : ℂ) /
        (1 - (Real.exp (-α l) : ℂ) * Complex.exp (Complex.I * ((v * u l : ℝ) : ℂ))))
        atTop (𝓝 ((1 - Complex.I * ((v / epsK k : ℝ) : ℂ))⁻¹)) := by
      let w : ℕ → ℂ := fun l => ((-α l : ℝ) : ℂ) + Complex.I * ((v * u l : ℝ) : ℂ)
      have hw0 : Tendsto w atTop (𝓝 0) := by
        have h1 : Tendsto (fun l => ((-α l : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hα0.neg
        have hvu0 : Tendsto (fun l => v * u l) atTop (𝓝 0) := by
          simpa using hu0.const_mul v
        have h2 : Tendsto (fun l => Complex.I * ((v * u l : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using ((Complex.continuous_ofReal.tendsto 0).comp hvu0).const_mul Complex.I
        simpa [w] using h1.add h2
      have hw_ne0 : ∀ᶠ l in atTop, w l ≠ 0 := by
        filter_upwards [hα_ne0] with l hαl h0
        have hre := congr_arg Complex.re h0
        simp [w] at hre
        exact hαl hre
      have hnum_lim : Tendsto (fun l => (((1 - Real.exp (-α l)) / α l : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        have h3 : Tendsto (fun l => (1 - Real.exp (-α l)) / α l) atTop (𝓝 1) :=
          hexp_lim_R.comp (tendsto_nhdsWithin_iff.mpr ⟨hα0, hα_ne0⟩)
        simpa only [Function.comp_def, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp h3
      have hden1_lim : Tendsto (fun l => (1 - Complex.exp (w l)) / w l) atTop (𝓝 (-1 : ℂ)) :=
        hexp_lim_C.comp (tendsto_nhdsWithin_iff.mpr ⟨hw0, hw_ne0⟩)
      have hden2_lim : Tendsto (fun l => w l / (α l : ℂ)) atTop (𝓝 ((-1 : ℂ) + Complex.I * ((v / epsK k : ℝ) : ℂ))) := by
        have hvu : Tendsto (fun l => ((v * (α l / u l)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (((v / epsK k : ℝ) : ℂ))) := by
          have hR := (hα_div_u.inv₀ heps_pos.ne').const_mul v
          rw [← div_eq_mul_inv] at hR
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp hR
        have h2 := tendsto_const_nhds (x := (-1 : ℂ)) |>.add (hvu.const_mul Complex.I)
        refine h2.congr' ?_
        filter_upwards [hα_ne0] with l hαl
        dsimp [w]
        have hαC : (α l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαl
        have huC : (u l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu_pos l).ne'
        push_cast; field_simp [hαC, huC]
      have hden_lim : Tendsto (fun l => ((1 - Complex.exp (w l)) / w l) * (w l / (α l : ℂ))) atTop
          (𝓝 (1 - Complex.I * ((v / epsK k : ℝ) : ℂ))) := by
        have h := hden1_lim.mul hden2_lim
        convert h using 2; ring
      have hlim_ne : (1 - Complex.I * ((v / epsK k : ℝ) : ℂ)) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this
      have hquot := hnum_lim.div hden_lim hlim_ne
      rw [one_div] at hquot
      refine hquot.congr' ?_
      filter_upwards [hα_ne0, hw_ne0] with l hαl hwl
      dsimp only [Pi.div_apply]
      have hαC : (α l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαl
      have hexp_w : Complex.exp (w l) = (Real.exp (-α l) : ℂ) * Complex.exp (Complex.I * ((v * u l : ℝ) : ℂ)) := by
        dsimp [w]; rw [Complex.exp_add, Complex.ofReal_exp]
      rw [hexp_w, Complex.ofReal_div]
      field_simp [hαC, hwl]
    -- Multiply the phase and ratio limits!
    have hphase_lim : Tendsto (fun l => Complex.exp (-Complex.I * ((v * (u l * (Real.exp (-α l) / (1 - Real.exp (-α l)))) : ℝ) : ℂ)))
        atTop (𝓝 (Complex.exp (-Complex.I * ((v / epsK k : ℝ) : ℂ)))) := by
      have hcont : Continuous (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have h1 := (hcont.tendsto (v * (epsK k)⁻¹)).comp (hmu_lim.const_mul v)
      simpa only [Function.comp_def, div_eq_mul_inv] using h1
    have hprod_lim := hphase_lim.mul hrat_lim
    rw [← div_eq_mul_inv] at hprod_lim
    rw [show phiFactor v k = Complex.exp (-Complex.I * ((v / epsK k : ℝ) : ℂ)) / (1 - Complex.I * ((v / epsK k : ℝ) : ℂ)) by
      simp [phiFactor, hk_ne]]
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * M0)] with l hl
    have hl' : 2 * M0 < l + 3 := by omega
    simp only [hl', ↓reduceDIte]
    unfold modeChar
    dsimp only [Pi.mul_apply, α, u, modeQ]
    simp only [hl', ↓reduceDIte, neg_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_assoc]
  -- Finite product over `S'` converges to `∏ k ∈ S', phiFactor v k`!
  have hS'_conv : Tendsto (fun l : ℕ =>
      ∏ k ∈ S'.attach, if hl : 2 * M0 < l + 3 then
        modeChar l (β l) ⟨fun i => (k.1 i : ZMod (l + 3)), fun h0 => by
          have hk_ne : k.1 ≠ 0 := Finset.ne_of_mem_erase k.2
          have hc : cVec l (fun i => (k.1 i : ZMod (l + 3))) = k.1 := by
            funext i
            have habs : (k.1 i).natAbs ≤ M0 :=
              le_trans (Finset.le_sup (f := fun i => (k.1 i).natAbs) (Finset.mem_univ i))
                (Finset.le_sup (f := fun k => (Finset.univ : Finset (Fin 3)).sup fun i => (k i).natAbs) k.2)
            exact cCoord_of_int l (k.1 i) (by omega) (by omega)
          rw [h0] at hc
          exact hk_ne (hc.symm.trans (funext fun _ => cCoord_zero l))⟩ v
      else 1) atTop (𝓝 (∏ k ∈ S', phiFactor v k)) := by
    have h := tendsto_finsetProd S'.attach fun k _ => hcore_conv k.1 k.2
    rwa [Finset.prod_attach S' (phiFactor v)] at h
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hS'_conv) (ε / 3) (by positivity)
  refine ⟨max N2 (2 * M0), fun l hl => ?_⟩
  have hl2 : N2 ≤ l := (le_max_left _ _).trans hl
  have hlM : 2 * M0 < l + 3 := by have := (le_max_right N2 (2 * M0)).trans hl; omega
  -- Split `phiLat l (β l) v = P_core * P_tail`!
  let embS : ∀ k ∈ S', NonzeroX l := fun k hk =>
    ⟨fun i => (k i : ZMod (l + 3)), fun h0 => by
      have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hc : cVec l (fun i => (k i : ZMod (l + 3))) = k := by
        funext i
        have habs : (k i).natAbs ≤ M0 :=
          le_trans (Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i))
            (Finset.le_sup (f := fun k => (Finset.univ : Finset (Fin 3)).sup fun i => (k i).natAbs) hk)
        exact cCoord_of_int l (k i) (by omega) (by omega)
      rw [h0] at hc
      exact hk_ne (hc.symm.trans (funext fun _ => cCoord_zero l))⟩
  have hembS_cVec : ∀ k (hk : k ∈ S'), cVec l (embS k hk).1 = k := by
    intro k hk; funext i
    have habs : (k i).natAbs ≤ M0 :=
      le_trans (Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => (Finset.univ : Finset (Fin 3)).sup fun i => (k i).natAbs) hk)
    exact cCoord_of_int l (k i) (by omega) (by omega)
  let T : Finset (NonzeroX l) := S'.attach.image fun k => embS k.1 k.2
  have hcore_eq : ∏ x ∈ T, modeChar l (β l) x v =
      ∏ k ∈ S'.attach, if hl' : 2 * M0 < l + 3 then modeChar l (β l) (embS k.1 k.2) v else 1 := by
    rw [Finset.prod_image (fun a _ b _ hEq => Subtype.ext (by
      have h1 := congr_arg (fun x : NonzeroX l => cVec l x.1) hEq
      rwa [hembS_cVec a.1 a.2, hembS_cVec b.1 b.2] at h1))]
    refine Finset.prod_congr rfl fun k _ => by simp only [hlM, ↓reduceDIte]
  have hphiLat_split : phiLat l (β l) v = (∏ x ∈ T, modeChar l (β l) x v) * (∏ x ∈ Tᶜ, modeChar l (β l) x v) := by
    unfold phiLat; rw [Finset.prod_mul_prod_compl T]
  -- Bound `‖P_tail - 1‖ < ε / 3` using `norm_prod_sub_one_le` + `norm_modeChar_sub_one_le`!
  have htail_bd : ‖(∏ x ∈ Tᶜ, modeChar l (β l) x v) - 1‖ < ε / 3 := by
    have h1 := norm_prod_sub_one_le Tᶜ (fun x => modeChar l (β l) x v)
      (fun x _ => norm_modeChar_le_one (hβ_pos l) x v)
    have h2 : ∑ x ∈ Tᶜ, ‖modeChar l (β l) x v - 1‖ ≤
        (v ^ 2 / 128) * ∑ x ∈ Tᶜ, (cSq l x.1) ^ (-2 : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => norm_modeChar_sub_one_le (hβ_pos l) x v
    have hdisj : Disjoint S' (Tᶜ.image fun x : NonzeroX l => cVec l x.1) := by
      rw [Finset.disjoint_left]
      intro k hk hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxTc, hcx⟩
      have hxT : x ∈ T := by
        have hxEq : x = embS k hk := Subtype.ext (cVec_injective l (hcx.trans (hembS_cVec k hk).symm))
        rw [hxEq]
        exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩
      exact (Finset.mem_compl.mp hxTc) hxT
    let f4 : KLat → ℝ := fun k => if k = 0 then 0 else (∑ i : Fin 3, (k i : ℝ) ^ 2) ^ (-2 : ℤ)
    have hsum_Tc : ∑ x ∈ Tᶜ, (cSq l x.1) ^ (-2 : ℤ) =
        ∑ k ∈ Tᶜ.image (fun x : NonzeroX l => cVec l x.1), f4 k := by
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext (cVec_injective l h))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne : cVec l x.1 ≠ 0 := mt (cVec_eq_zero_iff l x.1).mp x.2
      simp [f4, hne, cSq]
    have hsum_le_tsum : (∑ k ∈ S', f4 k) + (∑ x ∈ Tᶜ, (cSq l x.1) ^ (-2 : ℤ)) ≤ ∑' k : KLat, f4 k := by
      rw [hsum_Tc, ← Finset.sum_union hdisj]
      exact sum_int_rpow_neg_four_lt.sum_le_tsum _ (fun k _ => by dsimp [f4]; split_ifs <;> positivity)
    have hdiff_le : ∑ x ∈ Tᶜ, (cSq l x.1) ^ (-2 : ℤ) ≤ (∑' k : KLat, f4 k) - ∑ k ∈ S', f4 k := by linarith
    have h3 : (v ^ 2 / 128) * ∑ x ∈ Tᶜ, (cSq l x.1) ^ (-2 : ℤ) < ε / 3 := by
      have := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ v ^ 2 / 128)
      linarith
    exact lt_of_le_of_lt (h1.trans h2) h3
  -- Combine core + tail!
  have hcore_norm : ‖∏ x ∈ T, modeChar l (β l) x v‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun x _ => norm_modeChar_le_one (hβ_pos l) x v)
  have hcore_diff : ‖(∏ x ∈ T, modeChar l (β l) x v) - ∏ k ∈ S', phiFactor v k‖ < ε / 3 := by
    have h := hN2 l hl2
    rw [dist_eq_norm] at h
    rw [hcore_eq]
    exact h
  rw [dist_eq_norm, hphiLat_split]
  set Pcore := ∏ x ∈ T, modeChar l (β l) x v
  set Ptail := ∏ x ∈ Tᶜ, modeChar l (β l) x v
  set Pphi := ∏ k ∈ S', phiFactor v k
  have htri : Pcore * Ptail - phi v = Pcore * (Ptail - 1) + (Pcore - Pphi) + (Pphi - phi v) := by ring
  rw [htri]
  calc ‖Pcore * (Ptail - 1) + (Pcore - Pphi) + (Pphi - phi v)‖
      ≤ ‖Pcore * (Ptail - 1) + (Pcore - Pphi)‖ + ‖Pphi - phi v‖ := norm_add_le _ _
    _ ≤ ‖Pcore * (Ptail - 1)‖ + ‖Pcore - Pphi‖ + ‖Pphi - phi v‖ := by linarith [norm_add_le (Pcore * (Ptail - 1)) (Pcore - Pphi)]
    _ = ‖Pcore‖ * ‖Ptail - 1‖ + ‖Pcore - Pphi‖ + ‖Pphi - phi v‖ := by rw [norm_mul]
    _ ≤ 1 * ‖Ptail - 1‖ + ‖Pcore - Pphi‖ + ‖Pphi - phi v‖ := by
        have := mul_le_mul_of_nonneg_right hcore_norm (norm_nonneg (Ptail - 1)); linarith
    _ < ε := by linarith

/-- Exact discrete Fourier inversion identity for `p0Ext l t p`. -/
lemma p0Ext_fourier_inversion {l : ℕ} {t : ℝ} (ht : 0 < t) (p : ℤ) :
    let u := t / R l ^ 2
    u⁻¹ * p0Ext l t p =
      (2 * Real.pi)⁻¹ * ∫ v in (-(Real.pi / u))..(Real.pi / u),
        (Complex.exp (-Complex.I * ((v * (u * ((p : ℝ) - m0 l t)) : ℝ) : ℂ)) * phiLat l t v).re := by
  intro u
  have hu : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  -- First express `phiLat l t v` as `exp(-i v u m0) * ∑' k, p0 k * exp(i v u k)`.
  have hphiLat_tsum : ∀ v : ℝ,
      Complex.exp (-Complex.I * ((v * (u * ((p : ℝ) - m0 l t)) : ℝ) : ℂ)) * phiLat l t v =
      ∑' k : ℕ, (p0 l t k : ℂ) * Complex.exp (Complex.I * ((v * u * ((k : ℝ) - (p : ℝ)) : ℝ) : ℂ)) := by
    intro v
    have hsum := hasSum_p0_complex (l := l) ht (Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))) fun x => by
      have hexp1 : ‖Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul]; exact modeQ_lt_one ht x.2
    have hphi_eq : phiLat l t v =
        Complex.exp (-Complex.I * ((v * u * m0 l t : ℝ) : ℂ)) *
          ∏ x : NonzeroX l, (1 - (modeQ l t x.1 : ℂ)) /
            (1 - (modeQ l t x.1 : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))) := by
      unfold phiLat modeChar
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 2
      rw [m0_eq_sum_modeQ, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
    rw [hphi_eq, ← mul_assoc, ← Complex.exp_add]
    have hphase_eq : -Complex.I * ((v * (u * ((p : ℝ) - m0 l t)) : ℝ) : ℂ) +
        -Complex.I * ((v * u * m0 l t : ℝ) : ℂ) =
        -Complex.I * ((v * u * (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hphase_eq, ← hsum.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [mul_left_comm, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show -Complex.I * ((v * u * (p : ℝ) : ℝ) : ℂ) + (k : ℕ) * (Complex.I * ((v * u : ℝ) : ℂ)) =
        Complex.I * ((v * u * ((k : ℝ) - (p : ℝ)) : ℝ) : ℂ) by push_cast; ring]
  -- Take real part inside `tsum` and swap `∫` and `tsum` via `intervalIntegral.integral_tsum`!
  have hre_tsum : ∀ v : ℝ,
      (Complex.exp (-Complex.I * ((v * (u * ((p : ℝ) - m0 l t)) : ℝ) : ℂ)) * phiLat l t v).re =
      ∑' k : ℕ, p0 l t k * Real.cos (v * u * ((k : ℝ) - (p : ℝ))) := by
    intro v
    rw [hphiLat_tsum v]
    have hsumm_C : Summable (fun k : ℕ =>
        (p0 l t k : ℂ) * Complex.exp (Complex.I * ((v * u * ((k : ℝ) - (p : ℝ)) : ℝ) : ℂ))) := by
      refine Summable.of_norm ?_
      have h1 := (hasSum_p0_one (l := l) ht).summable
      refine h1.congr fun k => ?_
      have hexp1 : ‖Complex.exp (Complex.I * ((v * u * ((k : ℝ) - (p : ℝ)) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p0_pos ht k).le, hexp1, mul_one]
    have hre := Complex.reCLM.hasSum hsumm_C.hasSum
    change Complex.reCLM (∑' k : ℕ, (p0 l t k : ℂ) * Complex.exp (Complex.I * ((v * u * ((k : ℝ) - (p : ℝ)) : ℝ) : ℂ))) = _
    rw [← hre.tsum_eq]
    refine tsum_congr fun k => ?_
    change ((p0 l t k : ℂ) * Complex.exp (Complex.I * ((v * u * ((k : ℝ) - (p : ℝ)) : ℝ) : ℂ))).re = _
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, mul_one]
  simp_rw [hre_tsum]
  have hswap : (∫ v in (-(Real.pi / u))..(Real.pi / u),
      ∑' k : ℕ, p0 l t k * Real.cos (v * u * ((k : ℝ) - (p : ℝ)))) =
      ∑' k : ℕ, ∫ v in (-(Real.pi / u))..(Real.pi / u), p0 l t k * Real.cos (v * u * ((k : ℝ) - (p : ℝ))) := by
    have hle : -(Real.pi / u) ≤ Real.pi / u := by have hpos : 0 < Real.pi / u := div_pos Real.pi_pos hu; linarith
    simp_rw [intervalIntegral.integral_of_le hle]
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm ?_ ?_).symm
    · intro k
      exact ((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_id.mul continuous_const).mul continuous_const))).intervalIntegrable _ _).1
    · refine ((hasSum_p0_one (l := l) ht).summable.mul_left (2 * Real.pi / u)).of_nonneg_of_le
        (fun k => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      rw [← intervalIntegral.integral_of_le hle]
      have h1 : (∫ v in (-(Real.pi / u))..(Real.pi / u), ‖p0 l t k * Real.cos (v * u * ((k : ℝ) - (p : ℝ)))‖) ≤
          ∫ _v in (-(Real.pi / u))..(Real.pi / u), p0 l t k := by
        refine intervalIntegral.integral_mono_on hle
          ((continuous_const.mul (Real.continuous_cos.comp
            ((continuous_id.mul continuous_const).mul continuous_const))).norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun v _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos ht k)]
        exact mul_le_of_le_one_right (p0_pos ht k).le (Real.abs_cos_le_one _)
      refine h1.trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hswap]
  -- Evaluate each mode integral `∫_{-π/u}^{π/u} cos (v u (k - p)) dv = if k = p then 2π/u else 0`!
  have hint_k : ∀ k : ℕ,
      (∫ v in (-(Real.pi / u))..(Real.pi / u), p0 l t k * Real.cos (v * u * ((k : ℝ) - (p : ℝ)))) =
      if (k : ℤ) = p then (2 * Real.pi / u) * p0 l t k else 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul]
    by_cases hkp : (k : ℤ) = p
    · simp only [hkp, ↓reduceIte]
      have hdiff : (k : ℝ) - (p : ℝ) = 0 := by
        have : ((k : ℤ) : ℝ) = (p : ℝ) := congr_arg Int.cast hkp
        simpa using sub_eq_zero.mpr this
      simp only [hdiff, mul_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    · simp only [hkp, ↓reduceIte]
      set n : ℤ := (k : ℤ) - p
      have hn : n ≠ 0 := sub_ne_zero.mpr hkp
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hdiff : (k : ℝ) - (p : ℝ) = (n : ℝ) := by dsimp [n]; push_cast; rfl
      rw [hdiff]
      have hprim : ∀ v : ℝ, HasDerivAt (fun x => Real.sin (x * (u * (n : ℝ))) / (u * (n : ℝ)))
          (Real.cos (v * u * (n : ℝ))) v := by
        intro v
        have hlin : HasDerivAt (fun x : ℝ => x * (u * (n : ℝ))) (u * (n : ℝ)) v := by
          simpa using (hasDerivAt_id v).mul_const (u * (n : ℝ))
        have hsin := (Real.hasDerivAt_sin (v * (u * (n : ℝ)))).comp v hlin
        have hdiv := hsin.div_const (u * (n : ℝ))
        exact hdiv.congr_deriv (by rw [mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hu.ne' hnR)])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hprim v)
        ((Real.continuous_cos.comp ((continuous_id.mul continuous_const).mul continuous_const)).intervalIntegrable _ _)]
      have hsin_hi : Real.sin (Real.pi / u * (u * (n : ℝ))) = 0 := by
        rw [show Real.pi / u * (u * (n : ℝ)) = (n : ℝ) * Real.pi by field_simp [hu.ne']]
        exact Real.sin_int_mul_pi n
      have hsin_lo : Real.sin (-(Real.pi / u) * (u * (n : ℝ))) = 0 := by
        rw [show -(Real.pi / u) * (u * (n : ℝ)) = ((-n : ℤ) : ℝ) * Real.pi by
          push_cast; field_simp [hu.ne']]
        exact Real.sin_int_mul_pi (-n)
      rw [hsin_hi, hsin_lo, zero_div, sub_self, mul_zero]
  simp_rw [hint_k]
  unfold p0Ext
  split_ifs with hp
  · have hEq : (fun k : ℕ => if (k : ℤ) = p then (2 * Real.pi / u) * p0 l t k else 0) =
        fun k : ℕ => if k = p.toNat then (2 * Real.pi / u) * p0 l t p.toNat else 0 := by
      funext k
      have hiff : (k : ℤ) = p ↔ k = p.toNat := by omega
      by_cases h : k = p.toNat
      · subst h; simp only [hiff.mpr rfl, ↓reduceIte]
      · simp only [mt hiff.mp h, h, ↓reduceIte]
    rw [hEq, tsum_ite_eq]
    field_simp [Real.pi_ne_zero, hu.ne']
  · have hEq : (fun k : ℕ => if (k : ℤ) = p then (2 * Real.pi / u) * p0 l t k else 0) = fun _ => 0 := by
      funext k; simp [show (k : ℤ) ≠ p by omega]
    rw [hEq, tsum_zero, mul_zero, mul_zero]

private lemma continuous_modeChar_aux (u q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Continuous (fun v : ℝ =>
      Complex.exp (-Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ)) *
        ((1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))))) := by
  have hlin1 : Continuous (fun v : ℝ => v * u * (q / (1 - q))) :=
    (continuous_id.mul (continuous_const : Continuous fun _ : ℝ => u)).mul
      (continuous_const : Continuous fun _ : ℝ => q / (1 - q))
  have h1 : Continuous (fun v : ℝ => Complex.exp (-Complex.I * ((v * u * (q / (1 - q)) : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      ((continuous_const : Continuous fun _ : ℝ => -Complex.I).mul (Complex.continuous_ofReal.comp hlin1))
  have hlin2 : Continuous (fun v : ℝ => v * u) :=
    continuous_id.mul (continuous_const : Continuous fun _ : ℝ => u)
  have hexp2 : Continuous (fun v : ℝ => Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      ((continuous_const : Continuous fun _ : ℝ => Complex.I).mul (Complex.continuous_ofReal.comp hlin2))
  have hg : Continuous (fun v : ℝ => (1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))) :=
    (continuous_const : Continuous fun _ : ℝ => (1 : ℂ)).sub
      ((continuous_const : Continuous fun _ : ℝ => (q : ℂ)).mul hexp2)
  have hne : ∀ v : ℝ, (1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ)) ≠ 0 := by
    intro v h
    have hnorm : ‖(q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ))‖ = q := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have heq : (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ)) = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one] at hnorm
    linarith
  have h2 : Continuous (fun v : ℝ => (1 - (q : ℂ)) / (1 - (q : ℂ) * Complex.exp (Complex.I * ((v * u : ℝ) : ℂ)))) :=
    (continuous_const : Continuous fun _ : ℝ => (1 : ℂ) - (q : ℂ)).div hg hne
  exact h1.mul h2

private lemma continuous_phiLat {l : ℕ} {t : ℝ} (ht : 0 < t) : Continuous (phiLat l t) := by
  unfold phiLat
  refine continuous_finsetProd _ fun x _ =>
    continuous_modeChar_aux (t / R l ^ 2) (modeQ l t x.1) (modeQ_pos l t x.1) (modeQ_lt_one ht x.2)

/-- Uniform free LLT: `sup_{p : ℤ} |u⁻¹ p0Ext l (β l) p - fLim (u (p - m0))| → 0`
    (needs ONLY `u → 0` and `β → ∞`!). -/
theorem uniform_free_llt {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hβ_top : Tendsto β atTop atTop) :
    let u := fun l => β l / R l ^ 2
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ p : ℤ,
      |(u l)⁻¹ * p0Ext l (β l) p - fLim (u l * ((p : ℝ) - m0 l (β l)))| < ε := by
  intro u ε hε
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  set c0 : ℝ := Real.exp (-2 * Real.pi ^ 2) / Real.pi ^ 6
  have hc0 : 0 < c0 := by positivity
  let maj : ℝ → ℝ := fun v => (1 + c0 * v ^ 2) ^ (-(2 : ℝ)) + ‖phi v‖
  have hmaj_int : Integrable maj volume := by
    have h1 : Integrable (fun v : ℝ => (1 + c0 * v ^ 2) ^ (-(2 : ℝ))) volume := by
      set C0 : ℝ := (min 1 c0)⁻¹
      have hC0 : 0 < C0 := inv_pos.mpr (lt_min one_pos hc0)
      refine (integrable_inv_one_add_sq.const_mul C0).mono'
        ((continuous_const.add (continuous_const.mul (continuous_pow 2))).rpow_const
          (fun v => Or.inl (by positivity : (0 : ℝ) < 1 + c0 * v ^ 2).ne') |>.aestronglyMeasurable) ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (by positivity)]
      have hle1 : (1 + c0 * v ^ 2) ^ (-(2 : ℝ)) ≤ (1 + c0 * v ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        have hge : 1 ≤ 1 + c0 * v ^ 2 := by nlinarith [sq_nonneg v]
        nlinarith
      have hle2 : min 1 c0 * (1 + v ^ 2) ≤ 1 + c0 * v ^ 2 := by
        have h1' : min 1 c0 ≤ 1 := min_le_left _ _
        have h2' : min 1 c0 ≤ c0 := min_le_right _ _
        nlinarith [sq_nonneg v]
      have hle3 : (1 + c0 * v ^ 2)⁻¹ ≤ C0 * (1 + v ^ 2)⁻¹ := by
        dsimp [C0]; rw [← mul_inv]
        exact inv_anti₀ (mul_pos (lt_min one_pos hc0) (by positivity)) hle2
      exact hle1.trans hle3
    have h2 : Integrable (fun v : ℝ => ‖phi v‖) volume := by simpa using integrable_pow_mul_phi 0
    exact h1.add h2
  -- Shift by `N1` so `u (l + N1) ≤ 1` for all `l`, enabling global DCT!
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let diff : ℕ → ℝ → ℝ := fun l v =>
    ‖Set.indicator (Set.Ioc (-(Real.pi / u l)) (Real.pi / u l)) (phiLat l (β l)) v - phi v‖
  have hdiff_meas : ∀ l : ℕ, AEStronglyMeasurable (diff l) volume := fun l =>
    (((continuous_phiLat (hβ_pos l)).aestronglyMeasurable.indicator measurableSet_Ioc).sub
      continuous_phi.aestronglyMeasurable).norm
  have hdiff_shift : Tendsto (fun k : ℕ => ∫ v : ℝ, diff (k + N1) v) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _v : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence maj (fun k => hdiff_meas (k + N1)) hmaj_int ?_ ?_
    · intro k
      refine Eventually.of_forall fun v => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp [diff, maj]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      by_cases hv : v ∈ Set.Ioc (-(Real.pi / u (k + N1))) (Real.pi / u (k + N1))
      · rw [Set.indicator_of_mem hv]
        have habs : |v| ≤ Real.pi / u (k + N1) := abs_le.mpr ⟨hv.1.le, hv.2⟩
        exact norm_phiLat_le_majorant (hβ_pos (k + N1)) (hN1 (k + N1) (Nat.le_add_left N1 k)) habs
      · rw [Set.indicator_of_notMem hv, norm_zero]
        positivity
    · refine Eventually.of_forall fun v => ?_
      have hlim_v := (tendsto_phiLat hβ_pos hu0 hβ_top v).comp (tendsto_add_atTop_nat N1)
      have hpi_top : Tendsto (fun k : ℕ => Real.pi / u (k + N1)) atTop atTop := by
        have hinv : Tendsto (fun l => (u l)⁻¹) atTop atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hu0, Eventually.of_forall hu_pos⟩)
        have hmul : Tendsto (fun l => Real.pi / u l) atTop atTop := by
          simpa [div_eq_mul_inv] using hinv.const_mul_atTop Real.pi_pos
        exact hmul.comp (tendsto_add_atTop_nat N1)
      have hind_lim : Tendsto (fun k : ℕ =>
          Set.indicator (Set.Ioc (-(Real.pi / u (k + N1))) (Real.pi / u (k + N1)))
            (phiLat (k + N1) (β (k + N1))) v) atTop (𝓝 (phi v)) := by
        refine hlim_v.congr' ?_
        filter_upwards [hpi_top.eventually (eventually_gt_atTop |v|)] with k hk
        have hmem : v ∈ Set.Ioc (-(Real.pi / u (k + N1))) (Real.pi / u (k + N1)) := by
          have := abs_lt.mp hk; exact ⟨this.1, this.2.le⟩
        exact (Set.indicator_of_mem hmem _).symm
      have hsub := hind_lim.sub (tendsto_const_nhds (x := phi v))
      rw [sub_self] at hsub
      simpa [diff] using hsub.norm
  have hdiff_lim : Tendsto (fun l : ℕ => ∫ v : ℝ, diff l v) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N1).mp hdiff_shift
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hdiff_lim) (2 * Real.pi * ε) (mul_pos h2pi_pos hε)
  refine ⟨max N1 N2, fun l hl p => ?_⟩
  have hl1 : N1 ≤ l := (le_max_left _ _).trans hl
  have hl2 : N2 ≤ l := (le_max_right _ _).trans hl
  have hinv := p0Ext_fourier_inversion (l := l) (hβ_pos l) p
  set z : ℝ := u l * ((p : ℝ) - m0 l (β l))
  have hle_pi : -(Real.pi / u l) ≤ Real.pi / u l := by have hpos : 0 < Real.pi / u l := div_pos Real.pi_pos (hu_pos l); linarith
  have hIoc_eq : (∫ v in (-(Real.pi / u l))..(Real.pi / u l),
      (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phiLat l (β l) v).re) =
      ∫ v : ℝ, (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) *
        Set.indicator (Set.Ioc (-(Real.pi / u l)) (Real.pi / u l)) (phiLat l (β l)) v).re := by
    rw [intervalIntegral.integral_of_le hle_pi, ← integral_indicator measurableSet_Ioc]
    congr 1; funext v
    by_cases hv : v ∈ Set.Ioc (-(Real.pi / u l)) (Real.pi / u l) <;> simp [hv]
  have hint_left : Integrable (fun v : ℝ =>
      (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) *
        Set.indicator (Set.Ioc (-(Real.pi / u l)) (Real.pi / u l)) (phiLat l (β l)) v).re) volume := by
    refine hmaj_int.mono' ?_ ?_
    · have hc_exp : Continuous (fun v : ℝ => Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))
      exact Complex.continuous_re.comp_aestronglyMeasurable
        (hc_exp.aestronglyMeasurable.mul
          ((continuous_phiLat (hβ_pos l)).aestronglyMeasurable.indicator measurableSet_Ioc))
    · refine Eventually.of_forall fun v => ?_
      refine (Complex.abs_re_le_norm _).trans ?_
      have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, one_mul]
      dsimp [maj]
      have hnn_phi : 0 ≤ ‖phi v‖ := norm_nonneg _
      by_cases hv : v ∈ Set.Ioc (-(Real.pi / u l)) (Real.pi / u l)
      · rw [Set.indicator_of_mem hv]
        have habs : |v| ≤ Real.pi / u l := abs_le.mpr ⟨hv.1.le, hv.2⟩
        have hle := norm_phiLat_le_majorant (hβ_pos l) (hN1 l hl1) habs
        linarith
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
  have hint_right : Integrable (fun v : ℝ =>
      (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) * phi v).re) volume := by
    have h0 : Integrable (fun v : ℝ => ‖phi v‖) volume := by simpa using integrable_pow_mul_phi 0
    refine h0.mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact (Complex.continuous_re.comp ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).mul
        continuous_phi)).aestronglyMeasurable
    · refine (Complex.abs_re_le_norm _).trans_eq ?_
      have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, one_mul]
  have hint_diff : Integrable (diff l) volume := by
    refine hmaj_int.mono' (hdiff_meas l) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp [diff, maj]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    by_cases hv : v ∈ Set.Ioc (-(Real.pi / u l)) (Real.pi / u l)
    · rw [Set.indicator_of_mem hv]
      exact norm_phiLat_le_majorant (hβ_pos l) (hN1 l hl1) (abs_le.mpr ⟨hv.1.le, hv.2⟩)
    · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
  have hsub_eq : (u l)⁻¹ * p0Ext l (β l) p - fLim z =
      (2 * Real.pi)⁻¹ * ∫ v : ℝ, (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) *
        (Set.indicator (Set.Ioc (-(Real.pi / u l)) (Real.pi / u l)) (phiLat l (β l)) v - phi v)).re := by
    rw [hinv, hIoc_eq, fLim, ← mul_sub, ← integral_sub hint_left hint_right]
    congr 1; congr 1; funext v
    rw [mul_sub, Complex.sub_re]
  rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos)]
  have hint_le : |∫ v : ℝ, (Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ)) *
      (Set.indicator (Set.Ioc (-(Real.pi / u l)) (Real.pi / u l)) (phiLat l (β l)) v - phi v)).re| ≤
      ∫ v : ℝ, diff l v := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hint_diff fun v => ?_)
    · exact (hint_left.sub hint_right).norm.congr (Eventually.of_forall fun v => by
        simp [mul_sub, Complex.sub_re])
    · refine (Complex.abs_re_le_norm _).trans_eq ?_
      have hexp1 : ‖Complex.exp (-Complex.I * ((v * z : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((v * z : ℝ) : ℂ) = ((-(v * z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, one_mul]
  have hbd := hN2 l hl2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hbd
  calc (2 * Real.pi)⁻¹ * |∫ v : ℝ, _|
      ≤ (2 * Real.pi)⁻¹ * ∫ v : ℝ, diff l v := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr h2pi_pos).le
    _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * ε) := mul_lt_mul_of_pos_left hbd (inv_pos.mpr h2pi_pos)
    _ = ε := by field_simp [Real.pi_ne_zero]

/-! ### Part 3: Nonnegativity, integrability, and unit mass of `fLim` (Conclusions 3b & 4) -/

/-- Step-function density approximation `gStep l z = u⁻¹ * p0Ext l t ⌊m0 + z / u⌋`. -/
def gStep (l : ℕ) (t : ℝ) (z : ℝ) : ℝ :=
  let u := t / R l ^ 2
  u⁻¹ * p0Ext l t ⌊m0 l t + z / u⌋

lemma gStep_nonneg {l : ℕ} {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 ≤ gStep l t z := by
  unfold gStep p0Ext
  dsimp only
  have hu : 0 < t / R l ^ 2 := div_pos ht (pow_pos (R_pos l) 2)
  split_ifs <;> [exact mul_nonneg (inv_pos.mpr hu).le (p0_pos ht _).le; exact mul_nonneg (inv_pos.mpr hu).le le_rfl]

lemma gStep_measurable {l : ℕ} {t : ℝ} (_ht : 0 < t) : Measurable (gStep l t) := by
  unfold gStep
  set u := t / R l ^ 2
  have hfl : Measurable (fun z : ℝ => ⌊m0 l t + z / u⌋) :=
    Int.measurable_floor.comp (measurable_const.add (measurable_id.div_const u))
  exact measurable_const.mul ((measurable_of_countable (p0Ext l t)).comp hfl)

lemma lintegral_gStep_eq_one {l : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : ℝ, ENNReal.ofReal (gStep l t z) = 1 := by
  set u := t / R l ^ 2
  have hu : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  let I : ℕ → Set ℝ := fun k => Set.Ico (u * ((k : ℝ) - m0 l t)) (u * (((k : ℝ) + 1) - m0 l t))
  have hdisj : Pairwise fun k₁ k₂ => Disjoint (I k₁) (I k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    have h1' : (k₁ : ℝ) ≤ m0 l t + z / u ∧ m0 l t + z / u < (k₁ : ℝ) + 1 := by
      constructor
      · have := (div_le_div_iff_of_pos_right hu).mpr h1.1
        rw [mul_div_cancel_left₀ _ hu.ne'] at this; linarith
      · have := (div_lt_div_iff_of_pos_right hu).mpr h1.2
        rw [mul_div_cancel_left₀ _ hu.ne'] at this; linarith
    have h2' : (k₂ : ℝ) ≤ m0 l t + z / u ∧ m0 l t + z / u < (k₂ : ℝ) + 1 := by
      constructor
      · have := (div_le_div_iff_of_pos_right hu).mpr h2.1
        rw [mul_div_cancel_left₀ _ hu.ne'] at this; linarith
      · have := (div_lt_div_iff_of_pos_right hu).mpr h2.2
        rw [mul_div_cancel_left₀ _ hu.ne'] at this; linarith
    have hlt1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
    have hlt2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith
    have h12 : k₁ < k₂ + 1 := by exact_mod_cast hlt1
    have h21 : k₂ < k₁ + 1 := by exact_mod_cast hlt2
    omega
  have hEq : (fun z : ℝ => ENNReal.ofReal (gStep l t z)) =
      fun z : ℝ => ∑' k : ℕ, Set.indicator (I k) (fun _ => ENNReal.ofReal (u⁻¹ * p0 l t k)) z := by
    funext z
    by_cases h0 : 0 ≤ ⌊m0 l t + z / u⌋
    · set k : ℕ := ⌊m0 l t + z / u⌋.toNat
      have hk_cast : (k : ℤ) = ⌊m0 l t + z / u⌋ := Int.toNat_of_nonneg h0
      have hzk : z ∈ I k := by
        have hlo : ((k : ℤ) : ℝ) ≤ m0 l t + z / u := hk_cast ▸ Int.floor_le _
        have hhi : m0 l t + z / u < ((k : ℤ) : ℝ) + 1 := hk_cast ▸ Int.lt_floor_add_one _
        simp only [Int.cast_natCast] at hlo hhi
        constructor
        · have := mul_le_mul_of_nonneg_left (show (k : ℝ) - m0 l t ≤ z / u by linarith) hu.le
          rwa [mul_div_cancel₀ _ hu.ne'] at this
        · have := mul_lt_mul_of_pos_left (show z / u < (k : ℝ) + 1 - m0 l t by linarith) hu
          rwa [mul_div_cancel₀ _ hu.ne'] at this
      have htsum : (∑' j : ℕ, Set.indicator (I j) (fun _ => ENNReal.ofReal (u⁻¹ * p0 l t j)) z) =
          ENNReal.ofReal (u⁻¹ * p0 l t k) := by
        rw [tsum_eq_single k]
        · exact Set.indicator_of_mem hzk _
        · intro j hj
          exact Set.indicator_of_notMem (fun hzj => Set.disjoint_left.mp (hdisj hj) hzj hzk) _
      rw [htsum]
      change ENNReal.ofReal (u⁻¹ * if 0 ≤ ⌊m0 l t + z / u⌋ then p0 l t ⌊m0 l t + z / u⌋.toNat else 0) = _
      simp only [h0, ↓reduceIte]
      rfl
    · have htsum : (∑' j : ℕ, Set.indicator (I j) (fun _ => ENNReal.ofReal (u⁻¹ * p0 l t j)) z) = 0 := by
        refine tsum_eq_zero_iff.mpr fun j => Set.indicator_of_notMem (fun hzj => h0 ?_) _
        have hlo : (j : ℝ) ≤ m0 l t + z / u := by
          have := (div_le_div_iff_of_pos_right hu).mpr hzj.1
          rw [mul_div_cancel_left₀ _ hu.ne'] at this; linarith
        exact Int.floor_nonneg.mpr (le_trans (Nat.cast_nonneg j) hlo)
      rw [htsum]
      change ENNReal.ofReal (u⁻¹ * if 0 ≤ ⌊m0 l t + z / u⌋ then p0 l t ⌊m0 l t + z / u⌋.toNat else 0) = 0
      simp only [h0, ↓reduceIte, mul_zero, ENNReal.ofReal_zero]
  rw [hEq, lintegral_tsum (fun k => (measurable_const.indicator measurableSet_Ico).aemeasurable)]
  have hterm : ∀ k : ℕ, ∫⁻ z : ℝ, Set.indicator (I k) (fun _ => ENNReal.ofReal (u⁻¹ * p0 l t k)) z =
      ENNReal.ofReal (p0 l t k) := by
    intro k
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
    have hdiff : u * (((k : ℝ) + 1) - m0 l t) - u * ((k : ℝ) - m0 l t) = u := by ring
    rw [hdiff, ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hu).le (p0_pos ht k).le),
      mul_right_comm, inv_mul_cancel₀ hu.ne', one_mul]
  rw [tsum_congr hterm]
  have h1 := hasSum_p0_one (l := l) ht
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (p0_pos ht k).le) h1.summable, h1.tsum_eq, ENNReal.ofReal_one]

/-- Conclusions 3b & 4: `0 ≤ fLim z ≤ C`, `Integrable fLim`, and `∫ z, fLim z = 1`. -/
theorem fLim_density_properties :
    (∃ C : ℝ, ∀ z : ℝ, 0 ≤ fLim z ∧ fLim z ≤ C) ∧
    Integrable fLim volume ∧
    (∫ z : ℝ, fLim z) = 1 := by
  -- Use the concrete sequence `β₀ l := R l`, for which `u₀ l = 1 / R l → 0` and `β₀ l → ∞`!
  let β₀ : ℕ → ℝ := fun l => R l
  let u₀ : ℕ → ℝ := fun l => β₀ l / R l ^ 2
  have hβ₀_pos : ∀ l, 0 < β₀ l := fun l => R_pos l
  have hu₀_eq : ∀ l, u₀ l = (R l)⁻¹ := fun l => by
    dsimp [u₀, β₀]; field_simp [(R_pos l).ne']
  have hβ₀_top : Tendsto β₀ atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; refine ⟨Nat.ceil (max b 0), fun l hl => ?_⟩
    dsimp [β₀]; unfold R; have : max b 0 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl)
    linarith [le_max_left b 0]
  have hu₀_0 : Tendsto u₀ atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hβ₀_top
    exact h.congr fun l => (hu₀_eq l).symm
  have hllt := uniform_free_llt hβ₀_pos hu₀_0 hβ₀_top
  obtain ⟨CL, hCL, hLip⟩ := fLim_lipschitz
  -- Uniform convergence `gStep l (β₀ l) z → fLim z` across ALL `z : ℝ`!
  have hg_unif : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ z : ℝ,
      |gStep l (β₀ l) z - fLim z| < ε := by
    intro ε hε
    obtain ⟨L1, hL1⟩ := hllt (ε / 2) (by positivity)
    obtain ⟨L2, hL2⟩ := (Metric.tendsto_atTop.mp hu₀_0) (ε / (2 * CL)) (by positivity)
    refine ⟨max L1 L2, fun l hl z => ?_⟩
    have hl1 : L1 ≤ l := (le_max_left _ _).trans hl
    have hl2 : L2 ≤ l := (le_max_right _ _).trans hl
    set p : ℤ := ⌊m0 l (β₀ l) + z / u₀ l⌋
    have hu_pos : 0 < u₀ l := by rw [hu₀_eq]; exact inv_pos.mpr (R_pos l)
    have h1 := hL1 l hl1 p
    have h2 : |u₀ l * ((p : ℝ) - m0 l (β₀ l)) - z| ≤ u₀ l := by
      have hlo : (p : ℝ) ≤ m0 l (β₀ l) + z / u₀ l := Int.floor_le _
      have hhi : m0 l (β₀ l) + z / u₀ l < (p : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul1 := mul_le_mul_of_nonneg_left (show (p : ℝ) - m0 l (β₀ l) ≤ z / u₀ l by linarith) hu_pos.le
      have hmul2 := mul_lt_mul_of_pos_left (show z / u₀ l < (p : ℝ) + 1 - m0 l (β₀ l) by linarith) hu_pos
      rw [mul_div_cancel₀ _ hu_pos.ne'] at hmul1 hmul2
      rw [abs_le]; constructor <;> linarith
    have h3 : |fLim (u₀ l * ((p : ℝ) - m0 l (β₀ l))) - fLim z| < ε / 2 := by
      have hu_lt := hL2 l hl2
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu_lt
      calc |fLim (u₀ l * ((p : ℝ) - m0 l (β₀ l))) - fLim z|
          ≤ CL * |u₀ l * ((p : ℝ) - m0 l (β₀ l)) - z| := hLip _ _
        _ ≤ CL * u₀ l := mul_le_mul_of_nonneg_left h2 hCL.le
        _ < CL * (ε / (2 * CL)) := mul_lt_mul_of_pos_left hu_lt hCL
        _ = ε / 2 := by field_simp [hCL.ne']
    have htri := abs_add_le (gStep l (β₀ l) z - fLim (u₀ l * ((p : ℝ) - m0 l (β₀ l))))
      (fLim (u₀ l * ((p : ℝ) - m0 l (β₀ l))) - fLim z)
    rw [sub_add_sub_cancel] at htri
    have hg_eq : gStep l (β₀ l) z = (u₀ l)⁻¹ * p0Ext l (β₀ l) p := rfl
    rw [hg_eq] at htri ⊢
    linarith
  -- 1. `0 ≤ fLim z` for all `z`!
  have hf_nn : ∀ z : ℝ, 0 ≤ fLim z := by
    intro z
    by_contra hlt
    push Not at hlt
    obtain ⟨L, hL⟩ := hg_unif (-fLim z) (by linarith)
    have h1 := hL L le_rfl z
    have hnn := gStep_nonneg (l := L) (hβ₀_pos L) z
    linarith [(abs_lt.mp h1).2]
  -- 2. Boundedness `∀ z, 0 ≤ fLim z ∧ fLim z ≤ C`!
  have hf_bd : ∃ C : ℝ, ∀ z : ℝ, 0 ≤ fLim z ∧ fLim z ≤ C := by
    refine ⟨(2 * Real.pi)⁻¹ * ∫ v : ℝ, ‖phi v‖, fun z => ⟨hf_nn z, ?_⟩⟩
    exact (le_abs_self (fLim z)).trans (fLim_abs_le z)
  -- 3. `∫⁻ z, ENNReal.ofReal (fLim z) ≤ 1` by Fatou's lemma!
  have hlint_le : ∫⁻ z : ℝ, ENNReal.ofReal (fLim z) ≤ 1 := by
    have hpt : ∀ z : ℝ, ENNReal.ofReal (fLim z) =
        Filter.liminf (fun l : ℕ => ENNReal.ofReal (gStep l (β₀ l) z)) atTop := by
      intro z
      have hconv : Tendsto (fun l : ℕ => gStep l (β₀ l) z) atTop (𝓝 (fLim z)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨L, hL⟩ := hg_unif ε hε
        exact ⟨L, fun l hl => by simpa [Real.dist_eq] using hL l hl z⟩
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hconv).liminf_eq.symm
    simp_rw [hpt]
    calc ∫⁻ z : ℝ, Filter.liminf (fun l : ℕ => ENNReal.ofReal (gStep l (β₀ l) z)) atTop
        ≤ Filter.liminf (fun l : ℕ => ∫⁻ z : ℝ, ENNReal.ofReal (gStep l (β₀ l) z)) atTop :=
          lintegral_liminf_le (fun l => ENNReal.continuous_ofReal.measurable.comp (gStep_measurable (hβ₀_pos l)))
      _ = Filter.liminf (fun _ : ℕ => (1 : ENNReal)) atTop := by
          simp_rw [lintegral_gStep_eq_one (hβ₀_pos _)]
      _ = 1 := Filter.liminf_const 1
  -- 4. `Integrable fLim volume` and `∫ z, fLim z ≤ 1`!
  have hf_int : Integrable fLim volume := by
    have hcont : Continuous fLim := contDiff_fLim.continuous
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun z : ℝ => (‖fLim z‖ₑ : ENNReal)) = fun z : ℝ => ENNReal.ofReal (fLim z) := by
      funext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn z)]
    rw [hEq]
    exact lt_of_le_of_lt hlint_le ENNReal.one_lt_top
  have hint_le_one : (∫ z : ℝ, fLim z) ≤ 1 := by
    have h1 := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_int.aestronglyMeasurable
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlint_le)
  -- 5. Tightness lower bound `1 ≤ ∫ z, fLim z` via `var0_uniform_bound` (Chebyshev)!
  have hint_ge_one : 1 ≤ ∫ z : ℝ, fLim z := by
    obtain ⟨CV, hCV, hvar_bd⟩ := var0_uniform_bound
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (1 - ∫ z : ℝ, fLim z) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    -- Pick `A ≥ 2` so `CV / (A - 1)^2 < δ`!
    set A : ℝ := Real.sqrt (CV / δ) + 2
    have hA_ge2 : 2 ≤ A := by dsimp [A]; linarith [Real.sqrt_nonneg (CV / δ)]
    have hA_pos : 0 < A := by linarith
    have hcheb_small : CV / (A - 1) ^ 2 < δ := by
      have h1 : Real.sqrt (CV / δ) < A - 1 := by dsimp [A]; linarith
      have h2 : CV / δ < (A - 1) ^ 2 := by
        have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at this
      have hpos : 0 < (A - 1) ^ 2 := by nlinarith
      rw [div_lt_iff₀ hpos]
      have h3 := (div_lt_iff₀ hδ).mp h2
      linarith
    -- Pick `l` large enough so `u₀ l ≤ 1` and `|gStep l (β₀ l) z - fLim z| < δ / (4 * A)` for all `z`!
    obtain ⟨L1, hL1⟩ := hg_unif (δ / (4 * A)) (by positivity)
    obtain ⟨L2, hL2⟩ := Filter.eventually_atTop.mp (hu₀_0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    set l : ℕ := max L1 L2
    have hl1 : L1 ≤ l := le_max_left _ _
    have hl2 : L2 ≤ l := le_max_right _ _
    have hu_pos : 0 < u₀ l := by rw [hu₀_eq]; exact inv_pos.mpr (R_pos l)
    have hu1 : u₀ l ≤ 1 := hL2 l hl2
    -- Compare `∫ z in Set.Icc (-A) A, gStep l (β₀ l) z` with `∫ z in Set.Icc (-A) A, fLim z`!
    have hdiff_int : (∫ z in Set.Icc (-A) A, gStep l (β₀ l) z) ≤ (∫ z in Set.Icc (-A) A, fLim z) + δ / 2 := by
      have hc_int : IntegrableOn (fun _ : ℝ => δ / (4 * A)) (Set.Icc (-A) A) volume :=
        continuous_const.integrableOn_Icc
      have hg_int : IntegrableOn (gStep l (β₀ l)) (Set.Icc (-A) A) volume := by
        have hbd : ∀ z ∈ Set.Icc (-A) A, ‖gStep l (β₀ l) z‖ ≤ fLim z + δ / (4 * A) := by
          intro z _
          rw [Real.norm_of_nonneg (gStep_nonneg (hβ₀_pos l) z)]
          linarith [(abs_lt.mp (hL1 l hl1 z)).2]
        refine (hf_int.integrableOn.add hc_int).mono'
          (gStep_measurable (hβ₀_pos l)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        exact hbd z hz
      have h1 : (∫ z in Set.Icc (-A) A, gStep l (β₀ l) z) ≤
          ∫ z in Set.Icc (-A) A, (fLim z + δ / (4 * A)) := by
        refine setIntegral_mono_on hg_int (hf_int.integrableOn.add hc_int)
          measurableSet_Icc fun z _ => ?_
        linarith [(abs_lt.mp (hL1 l hl1 z)).2]
      rw [integral_add hf_int.integrableOn hc_int, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith : -A ≤ A), smul_eq_mul] at h1
      have heq : (A - -A) * (δ / (4 * A)) = δ / 2 := by field_simp [hA_pos.ne']; ring
      linarith
    -- Lower bound `∫ z in Set.Icc (-A) A, gStep l (β₀ l) z ≥ 1 - CV / (A - 1)^2` via Chebyshev!
    have hg_mass : 1 - CV / (A - 1) ^ 2 ≤ ∫ z in Set.Icc (-A) A, gStep l (β₀ l) z := by
      -- For every `k : ℕ` with `|u₀ l * (k - m0)| ≤ A - 1`, its whole interval `I_k ⊆ Set.Icc (-A) A`!
      let Sgood : Finset ℕ := (Finset.range (Nat.ceil (m0 l (β₀ l) + A / u₀ l) + 2)).filter
        fun k => |u₀ l * ((k : ℝ) - m0 l (β₀ l))| ≤ A - 1
      have hsub_all : ∀ k : ℕ, |u₀ l * ((k : ℝ) - m0 l (β₀ l))| ≤ A - 1 → k ∈ Sgood := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk⟩
        have hhi := (abs_le.mp hk).2
        have h1 : (k : ℝ) ≤ m0 l (β₀ l) + (A - 1) / u₀ l := by
          have := (le_div_iff₀ hu_pos).mpr (by linarith : ((k : ℝ) - m0 l (β₀ l)) * u₀ l ≤ A - 1)
          linarith
        have h2 : (A - 1) / u₀ l ≤ A / u₀ l := div_le_div_of_nonneg_right (by linarith) hu_pos.le
        have h3 : (k : ℝ) ≤ (Nat.ceil (m0 l (β₀ l) + A / u₀ l) : ℝ) :=
          (by linarith : (k : ℝ) ≤ m0 l (β₀ l) + A / u₀ l).trans (Nat.le_ceil _)
        have h4 : k ≤ Nat.ceil (m0 l (β₀ l) + A / u₀ l) := by exact_mod_cast h3
        omega
      -- On `Set.Icc (-A) A`, `gStep ≥ ∑ k ∈ Sgood, indicator (I k) (u₀⁻¹ * p0 k)`!
      let I : ℕ → Set ℝ := fun k => Set.Ico (u₀ l * ((k : ℝ) - m0 l (β₀ l))) (u₀ l * (((k : ℝ) + 1) - m0 l (β₀ l)))
      have hI_sub : ∀ k ∈ Sgood, I k ⊆ Set.Icc (-A) A := by
        intro k hk z hz
        have hbd := (abs_le.mp (Finset.mem_filter.mp hk).2)
        refine ⟨by linarith [hz.1], ?_⟩
        have : u₀ l * (((k : ℝ) + 1) - m0 l (β₀ l)) = u₀ l * ((k : ℝ) - m0 l (β₀ l)) + u₀ l := by ring
        linarith [hz.2]
      have hdisj : Pairwise fun k₁ k₂ => Disjoint (I k₁) (I k₂) := by
        intro k₁ k₂ hne; rw [Set.disjoint_left]; intro z h1 h2
        have h1l := (div_le_div_iff_of_pos_right hu_pos).mpr h1.1
        have h1r := (div_lt_div_iff_of_pos_right hu_pos).mpr h1.2
        have h2l := (div_le_div_iff_of_pos_right hu_pos).mpr h2.1
        have h2r := (div_lt_div_iff_of_pos_right hu_pos).mpr h2.2
        rw [mul_div_cancel_left₀ _ hu_pos.ne'] at h1l h1r h2l h2r
        have : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
        have : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
        omega
      have hsum_le_int : ∑ k ∈ Sgood, p0 l (β₀ l) k ≤ ∫ z in Set.Icc (-A) A, gStep l (β₀ l) z := by
        have hpt : ∀ z ∈ Set.Icc (-A) A,
            (∑ k ∈ Sgood, Set.indicator (I k) (fun _ => (u₀ l)⁻¹ * p0 l (β₀ l) k) z) ≤ gStep l (β₀ l) z := by
          intro z _
          by_cases hEx : ∃ k ∈ Sgood, z ∈ I k
          · rcases hEx with ⟨k, hk, hzk⟩
            rw [Finset.sum_eq_single k]
            · rw [Set.indicator_of_mem hzk]
              have hfl : ⌊m0 l (β₀ l) + z / u₀ l⌋ = (k : ℤ) := by
                rw [Int.floor_eq_iff]
                have h1 := (div_le_div_iff_of_pos_right hu_pos).mpr hzk.1
                have h2 := (div_lt_div_iff_of_pos_right hu_pos).mpr hzk.2
                rw [mul_div_cancel_left₀ _ hu_pos.ne'] at h1 h2
                exact ⟨by simp; linarith, by simp; linarith⟩
              unfold gStep p0Ext
              dsimp only
              change (u₀ l)⁻¹ * p0 l (β₀ l) k ≤
                (u₀ l)⁻¹ * if 0 ≤ ⌊m0 l (β₀ l) + z / u₀ l⌋ then p0 l (β₀ l) ⌊m0 l (β₀ l) + z / u₀ l⌋.toNat else 0
              simp only [hfl, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
              exact le_rfl
            · intro j _ hj
              exact Set.indicator_of_notMem (fun hzj => Set.disjoint_left.mp (hdisj hj) hzj hzk) _
            · intro h; exact (h hk).elim
          · push Not at hEx
            have h0 : ∑ k ∈ Sgood, Set.indicator (I k) (fun _ => (u₀ l)⁻¹ * p0 l (β₀ l) k) z = 0 :=
              Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (hEx k hk) _
            rw [h0]; exact gStep_nonneg (hβ₀_pos l) z
        have hint_S : IntegrableOn (fun z => ∑ k ∈ Sgood, Set.indicator (I k) (fun _ => (u₀ l)⁻¹ * p0 l (β₀ l) k) z)
            (Set.Icc (-A) A) volume :=
          integrable_finsetSum Sgood fun k _ => continuous_const.integrableOn_Icc.indicator measurableSet_Ico
        have hg_int : IntegrableOn (gStep l (β₀ l)) (Set.Icc (-A) A) volume := by
          refine (hf_int.integrableOn.add
            (continuous_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ => δ / (4 * A)) (Set.Icc (-A) A) volume)).mono'
            (gStep_measurable (hβ₀_pos l)).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with z _
          rw [Real.norm_of_nonneg (gStep_nonneg (hβ₀_pos l) z)]
          dsimp only [Pi.add_apply]
          linarith [(abs_lt.mp (hL1 l hl1 z)).2]
        have hmono := setIntegral_mono_on hint_S hg_int measurableSet_Icc hpt
        have heval : (∫ z in Set.Icc (-A) A, ∑ k ∈ Sgood, Set.indicator (I k) (fun _ => (u₀ l)⁻¹ * p0 l (β₀ l) k) z) =
            ∑ k ∈ Sgood, p0 l (β₀ l) k := by
          rw [integral_finsetSum Sgood fun k _ => continuous_const.integrableOn_Icc.indicator measurableSet_Ico]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hI_sub k hk),
            setIntegral_const, Real.volume_real_Ico_of_le (by
              have : 0 < u₀ l * (((k : ℝ) + 1) - m0 l (β₀ l)) - u₀ l * ((k : ℝ) - m0 l (β₀ l)) := by linarith
              linarith), smul_eq_mul]
          have hdiff : u₀ l * (((k : ℝ) + 1) - m0 l (β₀ l)) - u₀ l * ((k : ℝ) - m0 l (β₀ l)) = u₀ l := by ring
          rw [hdiff, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
        rwa [heval] at hmono
      -- Chebyshev bound on `1 - ∑ k ∈ Sgood, p0 k`:
      have hcheb : 1 - CV / (A - 1) ^ 2 ≤ ∑ k ∈ Sgood, p0 l (β₀ l) k := by
        have h1 := hasSum_p0_one (l := l) (hβ₀_pos l)
        have hvar := hasSum_p0_var (l := l) (hβ₀_pos l)
        have hfin : HasSum (fun k : ℕ => if k ∈ Sgood then p0 l (β₀ l) k else 0) (∑ k ∈ Sgood, p0 l (β₀ l) k) := by
          have h : HasSum (fun k : ℕ => if k ∈ Sgood then p0 l (β₀ l) k else 0)
              (∑ k ∈ Sgood, if k ∈ Sgood then p0 l (β₀ l) k else 0) :=
            hasSum_sum_of_ne_finset_zero (s := Sgood) (fun k hk => by simp [hk])
          have heq : ∑ k ∈ Sgood, (if k ∈ Sgood then p0 l (β₀ l) k else 0) = ∑ k ∈ Sgood, p0 l (β₀ l) k :=
            Finset.sum_congr rfl fun k hk => by simp [hk]
          rwa [heq] at h
        have hcomp := h1.sub hfin
        have htail_le : 1 - ∑ k ∈ Sgood, p0 l (β₀ l) k ≤ (u₀ l) ^ 2 * var0 l (β₀ l) / (A - 1) ^ 2 := by
          have hA1 : 0 < (A - 1) ^ 2 := by nlinarith
          have hvar_scaled := (hvar.mul_left ((u₀ l) ^ 2)).div_const ((A - 1) ^ 2)
          rw [← hcomp.tsum_eq, ← hvar_scaled.tsum_eq]
          refine hcomp.summable.tsum_le_tsum (fun k => ?_) hvar_scaled.summable
          by_cases hk : k ∈ Sgood
          · simp only [hk, ↓reduceIte, sub_self]
            exact div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (p0_pos (hβ₀_pos l) k).le)) hA1.le
          · simp only [hk, ↓reduceIte, sub_zero]
            have hgt : A - 1 < |u₀ l * ((k : ℝ) - m0 l (β₀ l))| := by
              by_contra hle; push Not at hle; exact hk (hsub_all k hle)
            have hsq : (A - 1) ^ 2 ≤ (u₀ l) ^ 2 * ((k : ℝ) - m0 l (β₀ l)) ^ 2 := by
              have h1' := pow_le_pow_left₀ (by linarith only [hA_ge2] : 0 ≤ A - 1) hgt.le 2
              rwa [sq_abs, mul_pow] at h1'
            rw [le_div_iff₀ hA1]
            have hmul := mul_le_mul_of_nonneg_right hsq (p0_pos (l := l) (hβ₀_pos l) k).le
            linarith only [hmul,
              show (A - 1) ^ 2 * p0 l (β₀ l) k = p0 l (β₀ l) k * (A - 1) ^ 2 by ring,
              show (u₀ l) ^ 2 * ((k : ℝ) - m0 l (β₀ l)) ^ 2 * p0 l (β₀ l) k =
                (u₀ l) ^ 2 * (((k : ℝ) - m0 l (β₀ l)) ^ 2 * p0 l (β₀ l) k) by ring]
        have hCV_l : (u₀ l) ^ 2 * var0 l (β₀ l) ≤ CV := hvar_bd l (β₀ l) (hβ₀_pos l)
        have hdiv : (u₀ l) ^ 2 * var0 l (β₀ l) / (A - 1) ^ 2 ≤ CV / (A - 1) ^ 2 :=
          div_le_div_of_nonneg_right hCV_l (sq_nonneg _)
        linarith only [htail_le, hdiv]
      exact hcheb.trans hsum_le_int
    have hset_le : (∫ z in Set.Icc (-A) A, fLim z) ≤ ∫ z : ℝ, fLim z :=
      setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
    have hδ_eq : 2 * δ = 1 - ∫ z : ℝ, fLim z := by dsimp [δ]; ring
    linarith only [hdiff_int, hg_mass, hset_le, hcheb_small, hδ_eq, hδ]
  exact ⟨hf_bd, hf_int, le_antisymm hint_le_one hint_ge_one⟩

/-! ### Part 4: Physical local limit transfer to `pa` and `ma` (Conclusion 6) -/

def pa (l : ℕ) (t : ℝ) (p : ℤ) : ℝ :=
  if 0 ≤ p ∧ 2 * p.toNat ≤ V (torus l) then pr l t p.toNat else 0

private lemma small_ratio_diff_lt {u prVal p0Val fVal CF ε : ℝ}
    (hu : 0 < u) (hp0 : 0 < p0Val) (hCF : 0 ≤ CF) (hε : 0 < ε) (hu1 : u ≤ 1)
    (hf_le : fVal ≤ CF)
    (hfree : |u⁻¹ * p0Val - fVal| < min (ε / 4) 1)
    (hrat : |prVal / p0Val - 1| ≤ ε / (4 * (CF + 1)) * u ^ ((1 : ℝ) / 2)) :
    |u⁻¹ * prVal - u⁻¹ * p0Val| < ε / 4 := by
  have hprod_pos : 0 < u⁻¹ * p0Val := mul_pos (inv_pos.mpr hu) hp0
  have hfac : u⁻¹ * prVal - u⁻¹ * p0Val = (prVal / p0Val - 1) * (u⁻¹ * p0Val) := by
    calc u⁻¹ * prVal - u⁻¹ * p0Val
        = u⁻¹ * (prVal / p0Val * p0Val) - u⁻¹ * p0Val := by rw [div_mul_cancel₀ _ hp0.ne']
      _ = (prVal / p0Val - 1) * (u⁻¹ * p0Val) := by ring
  rw [hfac, abs_mul, abs_of_pos hprod_pos]
  have hu12 : u ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num)
  have hCF1_pos : 0 < CF + 1 := by linarith
  have hcoef_pos : 0 < ε / (4 * (CF + 1)) := div_pos hε (mul_pos (by norm_num) hCF1_pos)
  have hrat_le : |prVal / p0Val - 1| ≤ ε / (4 * (CF + 1)) := by
    refine hrat.trans ?_
    have := mul_le_mul_of_nonneg_left hu12 hcoef_pos.le
    rwa [mul_one] at this
  have hp0_ub2 : u⁻¹ * p0Val < CF + 1 := by
    have hmin : min (ε / 4) 1 ≤ 1 := min_le_right _ _
    linarith [(abs_lt.mp hfree).2]
  have hstep1 := mul_le_mul_of_nonneg_right hrat_le hprod_pos.le
  have hstep2 := mul_lt_mul_of_pos_left hp0_ub2 hcoef_pos
  have hstep3 : (ε / (4 * (CF + 1))) * (CF + 1) = ε / 4 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hCF1_pos.ne']
  exact (hstep1.trans_lt hstep2).trans_eq hstep3

private lemma tail_diff_lt {u paVal p0Val Ql ε : ℝ}
    (hexp : u⁻¹ * Real.exp (-2 * Ql) < ε / 16)
    (hpa0 : 0 ≤ u⁻¹ * paVal) (hpa1 : u⁻¹ * paVal ≤ 2 * (u⁻¹ * Real.exp (-2 * Ql)))
    (hp00 : 0 ≤ u⁻¹ * p0Val) (hp01 : u⁻¹ * p0Val ≤ u⁻¹ * Real.exp (-2 * Ql)) :
    |u⁻¹ * paVal - u⁻¹ * p0Val| < ε / 4 := by
  rw [abs_lt]; constructor <;> linarith

private lemma physical_local_limit_diff {l : ℕ} {t CF C0 C0' ε : ℝ}
    (ht : 0 < t) (hCF_nn : 0 ≤ CF) (hC0' : 0 < C0') (hε : 0 < ε)
    (hu1 : t / R l ^ 2 ≤ 1)
    (hexp_bd : Real.exp (-2 * (t / R l ^ 2) ^ (-(3 : ℝ) / 2)) * (t / R l ^ 2) ^ (-(1 : ℝ)) < ε / 16)
    (hCF_bd : ∀ z : ℝ, 0 ≤ fLim z ∧ fLim z ≤ CF)
    (hfree_p : ∀ p : ℤ, |(t / R l ^ 2)⁻¹ * p0Ext l t p - fLim ((t / R l ^ 2) * ((p : ℝ) - m0 l t))| < min (ε / 4) 1)
    (hrat_all : ∀ k : ℕ, (k : ℝ) ≤ max C0 C0' * (t / R l ^ 2) ^ (-(5 : ℝ) / 2) →
      2 * k ≤ V (torus l) ∧ |pr l t k / p0 l t k - 1| ≤ ε / (4 * (CF + 1)) * (t / R l ^ 2) ^ ((1 : ℝ) / 2))
    (hpr_tail : ∀ k : ℕ, C0 * (t / R l ^ 2) ^ (-(5 : ℝ) / 2) < (k : ℝ) → 2 * k ≤ V (torus l) →
      pr l t k ≤ 2 * Real.exp (-2 * (t / R l ^ 2) ^ (-(3 : ℝ) / 2)))
    (hp0_tail : (∑' k : ℕ, if Nat.floor (C0' * (t / R l ^ 2) ^ (-(5 : ℝ) / 2)) < k then p0 l t k else 0) ≤
      Real.exp (-2 * (t / R l ^ 2) ^ (-(3 : ℝ) / 2)))
    (p : ℤ) :
    |(t / R l ^ 2)⁻¹ * pa l t p - (t / R l ^ 2)⁻¹ * p0Ext l t p| < ε / 4 := by
  let u : ℝ := t / R l ^ 2
  have hu_pos : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  by_cases hp0 : 0 ≤ p
  · by_cases hsmall : (p.toNat : ℝ) ≤ max C0 C0' * u ^ (-(5 : ℝ) / 2)
    · have hrat := hrat_all p.toNat hsmall
      have hpa_eq : pa l t p = pr l t p.toNat := by simp only [pa, hp0, hrat.1, and_self, ↓reduceIte]
      have hp0_eq : p0Ext l t p = p0 l t p.toNat := by simp only [p0Ext, hp0, ↓reduceIte]
      rw [hpa_eq, hp0_eq]
      have hfp := hfree_p p
      rw [hp0_eq] at hfp
      exact small_ratio_diff_lt hu_pos (p0_pos ht p.toNat) hCF_nn hε hu1
        (hCF_bd (u * ((p : ℝ) - m0 l t))).2 hfp hrat.2
    · push Not at hsmall
      have hgt0 : C0 * u ^ (-(5 : ℝ) / 2) < (p.toNat : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C0 C0') (Real.rpow_pos_of_pos hu_pos _).le) hsmall
      have hgt0' : C0' * u ^ (-(5 : ℝ) / 2) < (p.toNat : ℝ) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right C0 C0') (Real.rpow_pos_of_pos hu_pos _).le) hsmall
      have hexp_inv : u⁻¹ * Real.exp (-2 * u ^ (-(3 : ℝ) / 2)) < ε / 16 := by
        have : u ^ (-(1 : ℝ)) = u⁻¹ := Real.rpow_neg_one u
        rw [← mul_comm, ← this]
        exact hexp_bd
      have hpa_bd : 0 ≤ u⁻¹ * pa l t p ∧ u⁻¹ * pa l t p ≤ 2 * (u⁻¹ * Real.exp (-2 * u ^ (-(3 : ℝ) / 2))) := by
        unfold pa
        split_ifs with hcond
        · have hpr_nn : 0 ≤ pr l t p.toNat := by
            unfold pr
            have hV2 : (2 * p.toNat : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast hcond.2
            have hZ_pos : 0 < Z (torus l) t := by
              have := normalized_pos (torus l) t
              unfold normalized at this
              exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (V (torus l) : ℝ) + 1)).mp this
            exact div_nonneg (mul_nonneg (by linarith only [hV2]) (W_pos hcond.2 _).le) hZ_pos.le
          refine ⟨mul_nonneg (inv_pos.mpr hu_pos).le hpr_nn, ?_⟩
          have hle := hpr_tail p.toNat hgt0 hcond.2
          have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hu_pos).le
          linarith only [hmul]
        · rw [mul_zero]; exact ⟨le_rfl, mul_nonneg zero_le_two (mul_nonneg (inv_pos.mpr hu_pos).le (Real.exp_pos _).le)⟩
      have hp0_bd : 0 ≤ u⁻¹ * p0Ext l t p ∧ u⁻¹ * p0Ext l t p ≤ u⁻¹ * Real.exp (-2 * u ^ (-(3 : ℝ) / 2)) := by
        unfold p0Ext
        simp only [hp0, ↓reduceIte]
        refine ⟨mul_nonneg (inv_pos.mpr hu_pos).le (p0_pos ht _).le, ?_⟩
        have hP_lt : Nat.floor (C0' * u ^ (-(5 : ℝ) / 2)) < p.toNat :=
          (Nat.floor_lt (mul_nonneg hC0'.le (Real.rpow_pos_of_pos hu_pos _).le)).mpr hgt0'
        have hsumm : Summable (fun k : ℕ => if Nat.floor (C0' * u ^ (-(5 : ℝ) / 2)) < k then p0 l t k else 0) :=
          Summable.of_nonneg_of_le
            (fun k => by split_ifs <;> [exact (p0_pos ht k).le; exact le_rfl])
            (fun k => by split_ifs <;> [exact le_rfl; exact (p0_pos ht k).le])
            (hasSum_p0_one (l := l) ht).summable
        have hpt_le : p0 l t p.toNat ≤ Real.exp (-2 * u ^ (-(3 : ℝ) / 2)) := by
          have h1 := hsumm.sum_le_tsum ({p.toNat} : Finset ℕ)
            (fun k _ => by split_ifs <;> [exact (p0_pos ht k).le; exact le_rfl])
          simp only [Finset.sum_singleton, hP_lt, ↓reduceIte] at h1
          exact h1.trans hp0_tail
        exact mul_le_mul_of_nonneg_left hpt_le (inv_pos.mpr hu_pos).le
      exact tail_diff_lt hexp_inv hpa_bd.1 hpa_bd.2 hp0_bd.1 hp0_bd.2
  · unfold pa p0Ext
    simp only [hp0, false_and, ↓reduceIte, mul_zero, sub_self, abs_zero]
    linarith only [hε]

theorem physical_local_limit {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hRu : Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) atTop atTop) :
    let u := fun l => β l / R l ^ 2
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ p : ℤ,
      |(u l)⁻¹ * pa l (β l) p - fLim (u l * ((p : ℝ) - m0 l (β l)))| < ε ∧
      |(u l)⁻¹ * pa l (β l) p - fLim (u l * ((p : ℝ) - ma l (β l)))| < ε := by
  intro u ε hε
  have hu_pos : ∀ l, 0 < u l := fun l => div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  have hβ_top : Tendsto β atTop atTop := tendsto_beta_atTop hβ_pos hu0 hRu
  obtain ⟨⟨CF, hCF_bd⟩, _, _⟩ := fLim_density_properties
  have hCF_nn : 0 ≤ CF := le_trans (hCF_bd 0).1 (hCF_bd 0).2
  obtain ⟨CL, hCL, hLip⟩ := fLim_lipschitz
  obtain ⟨C0, hC0, htail_pr⟩ := phys_tail_pr_point hβ_pos hu0 hRu
  obtain ⟨C0', hC0', htails⟩ := high_deficit_tails hβ_pos hu0 hRu
  have hCmax : 0 < max C0 C0' := lt_of_lt_of_le hC0 (le_max_left _ _)
  obtain ⟨L_free, hL_free⟩ := uniform_free_llt hβ_pos hu0 hβ_top (min (ε / 4) 1) (lt_min (by positivity) one_pos)
  obtain ⟨L_rat, hL_rat⟩ := pr_div_p0_uniform_o_sqrt_u hβ_pos hu0 hRu hCmax
    (show 0 < ε / (4 * (CF + 1)) by positivity)
  have hma_lim := tendsto_u_mul_ma_sub_m0 hβ_pos hu0 hRu
  have hexp_u : Tendsto (fun l => Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) * (u l) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_Q_mul_rpow hu_pos hu0 (by norm_num : (0 : ℝ) < 2) 1
  have hev : ∀ᶠ l in atTop,
      L_free ≤ l ∧
      L_rat ≤ l ∧
      u l ≤ 1 ∧
      |u l * (ma l (β l) - m0 l (β l))| < ε / (2 * CL) ∧
      Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) * (u l) ^ (-(1 : ℝ)) < ε / 16 ∧
      (∀ k : ℕ, C0 * (u l) ^ (-(5 : ℝ) / 2) < (k : ℝ) → 2 * k ≤ V (torus l) →
        pr l (β l) k ≤ 2 * Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2))) ∧
      (∑' k : ℕ, if Nat.floor (C0' * (u l) ^ (-(5 : ℝ) / 2)) < k then p0 l (β l) k else 0) ≤
        Real.exp (-2 * (u l) ^ (-(3 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop L_free, eventually_ge_atTop L_rat,
      hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      (Metric.tendsto_atTop.mp hma_lim) (ε / (2 * CL)) (by positivity) |> Filter.eventually_atTop.mpr,
      hexp_u.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 16)),
      htail_pr, htails] with l h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, by rw [Real.dist_eq, sub_zero] at h4; exact h4, h5, h6, h7.2.2.1⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨L, hL⟩
  refine ⟨L, fun l hl p => ?_⟩
  rcases hL l hl with ⟨hl_free, hl_rat, hu1, hma_bd, hexp_bd, hpr_tail, hp0_tail⟩
  have hfree_p := hL_free l hl_free p
  have hpa_diff : |(u l)⁻¹ * pa l (β l) p - (u l)⁻¹ * p0Ext l (β l) p| < ε / 4 :=
    physical_local_limit_diff (hβ_pos l) hCF_nn hC0' hε hu1 hexp_bd hCF_bd
      (hL_free l hl_free) (hL_rat l hl_rat) hpr_tail hp0_tail p
  have h1 : |(u l)⁻¹ * pa l (β l) p - fLim (u l * ((p : ℝ) - m0 l (β l)))| < ε / 2 := by
    have htri := abs_add_le ((u l)⁻¹ * pa l (β l) p - (u l)⁻¹ * p0Ext l (β l) p)
      ((u l)⁻¹ * p0Ext l (β l) p - fLim (u l * ((p : ℝ) - m0 l (β l))))
    rw [sub_add_sub_cancel] at htri
    have hmin : min (ε / 4) 1 ≤ ε / 4 := min_le_left _ _
    linarith only [htri, hpa_diff, hfree_p, hmin]
  have h2 : |fLim (u l * ((p : ℝ) - m0 l (β l))) - fLim (u l * ((p : ℝ) - ma l (β l)))| < ε / 2 := by
    have hdiff : u l * ((p : ℝ) - m0 l (β l)) - u l * ((p : ℝ) - ma l (β l)) =
        u l * (ma l (β l) - m0 l (β l)) := by ring
    calc |fLim (u l * ((p : ℝ) - m0 l (β l))) - fLim (u l * ((p : ℝ) - ma l (β l)))|
        ≤ CL * |u l * ((p : ℝ) - m0 l (β l)) - u l * ((p : ℝ) - ma l (β l))| := hLip _ _
      _ = CL * |u l * (ma l (β l) - m0 l (β l))| := by rw [hdiff]
      _ < CL * (ε / (2 * CL)) := mul_lt_mul_of_pos_left hma_bd hCL
      _ = ε / 2 := by field_simp [hCL.ne']
  refine ⟨by linarith only [h1, hε], ?_⟩
  have htri := abs_add_le ((u l)⁻¹ * pa l (β l) p - fLim (u l * ((p : ℝ) - m0 l (β l))))
    (fLim (u l * ((p : ℝ) - m0 l (β l))) - fLim (u l * ((p : ℝ) - ma l (β l))))
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, h1, h2]

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
