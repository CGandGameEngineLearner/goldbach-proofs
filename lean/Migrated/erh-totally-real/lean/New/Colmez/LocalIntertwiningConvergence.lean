import New.Colmez.LocalWeilSmooth

/-!
# Absolute convergence of the local intertwining integral at a finite place

For a Weil datum `D` on `K_w^n` (dimension `2m`) at a finite place `w` and an arbitrary
Schwartz–Bruhat function `φ`, the Eisenstein section on the big cell is
`b ↦ δ(w n(b))^s · r(w n(b)) φ (0)`.

* `WeilDatum.continuous_secOf`: `b ↦ r(w n(b)) φ (0)` is locally constant, hence continuous;
* `WeilDatum.exists_eisSecOf_of_large`: for `|b|` large the section is
  `|b|^{-s} χ(-b⁻¹) |b|^{-m} φ(0)`;
* `WeilDatum.integrable_eisSecOf`: the section is integrable on `K_w` for `Re s + m > 1`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Matrix Complex

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The value at `0` of `r(w n(b)) φ`. -/
def secOf (φ : schwartzSpace K w n) (b : LocField w) : ℂ :=
  (D.weilRep (sl2W * sl2N b) φ : (n → LocField w) → ℂ) 0

/-- The Eisenstein section of an arbitrary Schwartz–Bruhat function on the big cell:
`δ(w n(b))^s · r(w n(b)) φ(0)`. -/
def eisSecOf (φ : schwartzSpace K w n) (s : ℂ) (b : LocField w) : ℂ :=
  cexp (s * Real.log (nonarchDelta (sl2W * sl2N b : SpecialLinearGroup (Fin 2) (LocField w)).1)) *
    D.secOf φ b

/-- `r(w n(b)) φ (0)` is unchanged when `b` is translated by an element `c` with
`r(n(c)) φ = φ`. -/
lemma secOf_add (φ : schwartzSpace K w n) (b c : LocField w) (hc : D.rN c φ = φ) :
    D.secOf φ (b + c) = D.secOf φ b := by
  unfold secOf
  rw [sl2Relations_self.N_add b c, ← mul_assoc, map_mul, mul_apply_eq_comp, weilRep_sl2N, hc]

/-- The function `b ↦ r(w n(b)) φ (0)` is locally constant, hence continuous. -/
theorem continuous_secOf (φ : schwartzSpace K w n) : Continuous (D.secOf φ) := by
  obtain ⟨c₀, -, h⟩ := D.exists_rN_fixed φ
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  have hmem : latticeCoset K w b c₀ ∈ nhds b := by
    refine (isOpen_latticeCoset K w b c₀).mem_nhds ?_
    rw [mem_latticeCoset, sub_self, mul_zero]
    exact zero_mem _
  have heq : D.secOf φ =ᶠ[nhds b] fun _ ↦ D.secOf φ b := by
    refine Filter.eventuallyEq_of_mem hmem fun y hy ↦ ?_
    have h1 := D.secOf_add φ b (y - b) (h _ hy)
    rwa [add_sub_cancel] at h1
  exact continuousAt_const.congr heq.symm

/-- For `b` outside a lattice `c₀⁻¹ O_w`: `r(w n(b)) φ (0) = χ(-b⁻¹) |b|^{-m} φ(0)`. -/
lemma exists_secOf_of_large (φ : schwartzSpace K w n) :
    ∃ c₀ : (LocField w)ˣ, (c₀ : LocField w) ∈ LocInt w ∧
      ∀ b : (LocField w)ˣ, ‖(c₀ : LocField w)‖⁻¹ ≤ ‖(b : LocField w)‖ →
        D.secOf φ b = D.chiC (-b⁻¹) * modC (-b⁻¹) ^ D.m * (φ : (n → LocField w) → ℂ) 0 := by
  obtain ⟨c₀, hc₀, h⟩ := D.exists_sec_of_large φ
  refine ⟨c₀, hc₀, fun b hb ↦ h b ?_⟩
  have hc0pos : 0 < ‖(c₀ : LocField w)‖ := norm_pos_iff.2 c₀.ne_zero
  have h1 : 1 ≤ ‖(c₀ : LocField w)‖ * ‖(b : LocField w)‖ := by
    have h2 := mul_le_mul_of_nonneg_left hb hc0pos.le
    rwa [mul_inv_cancel₀ hc0pos.ne'] at h2
  rw [mem_LocInt_iff_norm_le_one K, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, norm_mul, norm_inv, norm_inv, ← mul_inv]
  exact inv_le_one_of_one_le₀ h1

/-- For `|b|` large the Eisenstein section of `φ` is `|b|^{-s} χ(-b⁻¹) |b|^{-m} φ(0)`. -/
theorem exists_eisSecOf_of_large (φ : schwartzSpace K w n) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (s : ℂ) (b : (LocField w)ˣ), R ≤ ‖(b : LocField w)‖ →
      D.eisSecOf φ s b =
        cexp (-(s * Real.log ‖(b : LocField w)‖)) *
          (D.chiC (-b⁻¹) * modC (-b⁻¹) ^ D.m * (φ : (n → LocField w) → ℂ) 0) := by
  obtain ⟨c₀, hc₀, h⟩ := D.exists_secOf_of_large φ
  have hc0pos : 0 < ‖(c₀ : LocField w)‖ := norm_pos_iff.2 c₀.ne_zero
  have hR1 : 1 ≤ ‖(c₀ : LocField w)‖⁻¹ :=
    (one_le_inv₀ hc0pos).2 ((mem_LocInt_iff_norm_le_one K).1 hc₀)
  refine ⟨‖(c₀ : LocField w)‖⁻¹, hR1, fun s b hb ↦ ?_⟩
  unfold eisSecOf
  rw [nonarchDelta_sl2W_mul_sl2N, max_eq_right (hR1.trans hb), Real.log_inv, h b hb]
  congr 2
  push_cast
  ring

/-- The norm of the Eisenstein section: `max(1, |b|)^{-Re s} · |r(w n(b)) φ (0)|`. -/
lemma norm_eisSecOf (φ : schwartzSpace K w n) (s : ℂ) (b : LocField w) :
    ‖D.eisSecOf φ s b‖ = (max 1 ‖b‖) ^ (-s.re) * ‖D.secOf φ b‖ := by
  have hmx : 0 < max 1 ‖b‖ := lt_max_of_lt_left zero_lt_one
  unfold eisSecOf
  rw [nonarchDelta_sl2W_mul_sl2N, norm_mul, Complex.norm_exp, Real.log_inv,
    Real.rpow_def_of_pos hmx]
  congr 2
  simp [Complex.mul_re]
  ring

/-- The Eisenstein section of a Schwartz–Bruhat function is continuous on the big cell. -/
lemma continuous_eisSecOf (φ : schwartzSpace K w n) (s : ℂ) : Continuous (D.eisSecOf φ s) := by
  have h : D.eisSecOf φ s =
      fun b ↦ cexp (s * ((Real.log ((max 1 ‖b‖)⁻¹) : ℝ) : ℂ)) * D.secOf φ b := by
    funext b
    unfold eisSecOf
    rw [nonarchDelta_sl2W_mul_sl2N]
  rw [h]
  have hmx : ∀ b : LocField w, max 1 ‖b‖ ≠ 0 := fun b ↦
    (lt_max_of_lt_left zero_lt_one).ne'
  have h1 : Continuous fun b : LocField w ↦ (max 1 ‖b‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ hmx
  have h2 : Continuous fun b : LocField w ↦ Real.log ((max 1 ‖b‖)⁻¹) :=
    h1.log fun b ↦ inv_ne_zero (hmx b)
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp h2))).mul (D.continuous_secOf φ)

omit [Fintype n] in
/-- The majorant `b ↦ max(1, |b|)^{-t}` is integrable on `K_w` for `t > 1`. -/
lemma integrable_max_one_norm_rpow (K : Type*) [Field K] [NumberField K] (w : FinPlace K) (t : ℝ)
    (ht : 1 < t) : Integrable fun b : LocField w ↦ (max 1 ‖b‖) ^ (-t) := by
  have hq1 := one_lt_q_real K w
  have hq0 := q_real_pos K w
  have hz0 : 0 ≤ (w.q : ℝ) ^ (-t) := Real.rpow_nonneg hq0.le _
  have hz : ‖(((w.q : ℝ) ^ (-t) : ℝ) : ℂ)‖ * (w.q : ℝ) < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz0]
    have h1 : (w.q : ℝ) ^ (-t) * (w.q : ℝ) = (w.q : ℝ) ^ (-t + 1) := by
      rw [Real.rpow_add hq0, Real.rpow_one]
    rw [h1]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have h := (integral_radial K w _ hz
    (fun b : LocField w ↦ (((max 1 ‖b‖) ^ (-t) : ℝ) : ℂ)) (fun b hb ↦ ?_) (fun k b hb ↦ ?_)).1
  · refine (h.norm).congr (Filter.Eventually.of_forall fun b ↦ ?_)
    change ‖(((max 1 ‖b‖) ^ (-t) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_of_le_left zero_le_one) _)]
  · change (((max 1 ‖b‖) ^ (-t) : ℝ) : ℂ) = 1
    rw [max_eq_left ((mem_LocInt_iff_norm_le_one K).1 hb), Real.one_rpow, Complex.ofReal_one]
  · have hk: ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hk, zpow_natCast] at hb
    have h1 : (1 : ℝ) ≤ ‖b‖ := by
      rw [hb]
      exact one_le_pow₀ hq1.le
    rw [max_eq_right h1, hb, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm, Real.rpow_mul hq0.le,
      Real.rpow_natCast]

/-- **Absolute convergence of the local intertwining integral**: for every Schwartz–Bruhat
function `φ` and `Re s + m > 1`, the Eisenstein section `b ↦ δ(w n(b))^s · r(w n(b)) φ (0)` is
integrable on `K_w`. -/
theorem integrable_eisSecOf (φ : schwartzSpace K w n) (s : ℂ) (hs : 1 < s.re + D.m) :
    Integrable (D.eisSecOf φ s) := by
  obtain ⟨c₀, hc₀, hlarge⟩ := D.exists_secOf_of_large φ
  have hc0pos : 0 < ‖(c₀ : LocField w)‖ := norm_pos_iff.2 c₀.ne_zero
  have hR1 : 1 ≤ ‖(c₀ : LocField w)‖⁻¹ :=
    (one_le_inv₀ hc0pos).2 ((mem_LocInt_iff_norm_le_one K).1 hc₀)
  obtain ⟨M, hM⟩ := (isCompact_lattice K w c₀⁻¹).exists_bound_of_continuousOn
    (D.continuous_secOf φ).continuousOn
  have h0mem : (0 : LocField w) ∈ lattice K w c₀⁻¹ := by
    rw [mem_lattice, mul_zero]
    exact zero_mem _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0mem)
  have hG := integrable_max_one_norm_rpow K w (s.re + D.m) hs
  refine (hG.const_mul (‖(φ : (n → LocField w) → ℂ) 0‖ + M * ‖(c₀ : LocField w)‖⁻¹ ^ D.m)).mono'
    (D.continuous_eisSecOf φ s).aestronglyMeasurable (Filter.Eventually.of_forall fun b ↦ ?_)
  have hmx : 0 < max 1 ‖b‖ := lt_max_of_lt_left zero_lt_one
  have hG0 : 0 ≤ (max 1 ‖b‖) ^ (-(s.re + D.m)) := Real.rpow_nonneg hmx.le _
  have hsplit : (max 1 ‖b‖) ^ (-s.re) = (max 1 ‖b‖) ^ (-(s.re + D.m)) * (max 1 ‖b‖) ^ D.m := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hmx]
    congr 1
    ring
  have hRm : 0 ≤ ‖(c₀ : LocField w)‖⁻¹ ^ D.m := pow_nonneg (inv_nonneg.2 hc0pos.le) _
  have hφ0 := norm_nonneg ((φ : (n → LocField w) → ℂ) 0)
  rw [D.norm_eisSecOf, hsplit]
  by_cases hb : b ∈ lattice K w c₀⁻¹
  · have hbR : ‖b‖ ≤ ‖(c₀ : LocField w)‖⁻¹ := by
      rw [mem_lattice, inv_inv, mem_LocInt_iff_norm_le_one K, norm_mul] at hb
      rw [← one_div, le_div_iff₀' hc0pos]
      exact hb
    have hmxR : max 1 ‖b‖ ≤ ‖(c₀ : LocField w)‖⁻¹ := max_le hR1 hbR
    have hpow : (max 1 ‖b‖) ^ D.m ≤ ‖(c₀ : LocField w)‖⁻¹ ^ D.m :=
      pow_le_pow_left₀ hmx.le hmxR _
    have hsec := hM b hb
    have hsec0 := norm_nonneg (D.secOf φ b)
    have hpow0 : 0 ≤ (max 1 ‖b‖) ^ D.m := pow_nonneg hmx.le _
    calc (max 1 ‖b‖) ^ (-(s.re + D.m)) * (max 1 ‖b‖) ^ D.m * ‖D.secOf φ b‖
        ≤ (max 1 ‖b‖) ^ (-(s.re + D.m)) * ‖(c₀ : LocField w)‖⁻¹ ^ D.m * M := by gcongr
      _ ≤ (‖(φ : (n → LocField w) → ℂ) 0‖ + M * ‖(c₀ : LocField w)‖⁻¹ ^ D.m) *
          (max 1 ‖b‖) ^ (-(s.re + D.m)) := by
        nlinarith [mul_nonneg hφ0 hG0]
  · have hbR : ‖(c₀ : LocField w)‖⁻¹ ≤ ‖b‖ := by
      rw [mem_lattice, inv_inv, mem_LocInt_iff_norm_le_one K, norm_mul] at hb
      have h1 := (inv_mul_le_iff₀ hc0pos).2 (not_le.1 hb).le
      rwa [mul_one] at h1
    have hb1 : 1 ≤ ‖b‖ := hR1.trans hbR
    have hb0 : b ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hb1
      exact absurd hb1 (by norm_num)
    have hsec := hlarge (Units.mk0 b hb0) hbR
    rw [Units.val_mk0] at hsec
    have hχ : ‖D.chiC (-(Units.mk0 b hb0)⁻¹)‖ = 1 := by
      rw [chiC]
      rcases Int.units_eq_one_or (D.χ (-(Units.mk0 b hb0)⁻¹)) with h1 | h1 <;> simp [h1]
    have hmod : ‖modC (K := K) (-(Units.mk0 b hb0)⁻¹)‖ = ‖b‖⁻¹ := by
      rw [modC_neg, modC_inv, modC, haarMod_eq_norm, Units.val_mk0, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg b)]
    rw [hsec, norm_mul, norm_mul, norm_pow, hχ, hmod, one_mul, max_eq_right hb1, inv_pow]
    have hbm : ‖b‖ ^ D.m * (‖b‖ ^ D.m)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ (by linarith))
    have hG0' : 0 ≤ ‖b‖ ^ (-(s.re + D.m)) := by
      rw [max_eq_right hb1] at hG0
      exact hG0
    calc ‖b‖ ^ (-(s.re + D.m)) * ‖b‖ ^ D.m * ((‖b‖ ^ D.m)⁻¹ * ‖(φ : (n → LocField w) → ℂ) 0‖)
        = ‖(φ : (n → LocField w) → ℂ) 0‖ * ‖b‖ ^ (-(s.re + D.m)) := by
          linear_combination
            ‖b‖ ^ (-(s.re + D.m)) * ‖(φ : (n → LocField w) → ℂ) 0‖ * hbm
      _ ≤ (‖(φ : (n → LocField w) → ℂ) 0‖ + M * ‖(c₀ : LocField w)‖⁻¹ ^ D.m) *
          ‖b‖ ^ (-(s.re + D.m)) := by
        nlinarith [mul_nonneg (mul_nonneg hM0 hRm) hG0']

end WeilDatum

end ERH.Colmez
