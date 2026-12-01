import New.Colmez.ShellIntegral
import New.Colmez.LocalWeilTensor
import New.Colmez.LocalWeilSimilitude
import New.Colmez.IwasawaDeltaNonarch
import New.Colmez.WhittakerDerivative

/-!
# The local intertwining integral at an unramified place

Yuan–Zhang §7.1 (YZZ Proposition 6.1): for the standard function `φ⁰ = 1_{O_w^n}` of an
unramified Weil datum `D` (dimension `2m`, quadratic character `χ`) at a finite place `w`, the
constant Whittaker integral of the Eisenstein section `δ(g)^s r(g) φ⁰(0)` is

`W₀(s) = ∫_{K_w} δ(w n(b))^s · r(w n(b)) φ⁰(0) db = (1 - χ(ϖ) q^{-(s+m)}) / (1 - χ(ϖ) q^{-(s+m-1)})`,

i.e. `L(s + m - 1, χ) / L(s + m, χ)`; for the binary form `E_w j` (`m = 1`) it is
`L(s, η_w) / L(s + 1, η_w)`, the factor whose logarithmic derivative at `s = 0` produces
`L'(0, η)/L(0, η)` in the constant term of the derivative of the Eisenstein series.

* `sl2W_mul_sl2N`: `w n(b) = n(-b⁻¹) m(-b⁻¹) (1 0; b⁻¹ 1)` (Iwasawa decomposition for `|b| > 1`);
* `IsUnramified.sec_of_mem`, `sec_of_not_mem`: `r(w n(b)) φ⁰(0)` is `1` for `b ∈ O_w` and
  `χ(b) |b|^{-m}` otherwise — from the representation, no Gauss sum is computed;
* `nonarchDelta_sl2W_mul_sl2N`: `δ(w n(b)) = 1 / max(1, |b|)`;
* **`IsUnramified.integral_intertwining`**, `integral_intertwining_eq_euler`: the integral,
  absolutely convergent for `Re s + m > 1`;
* **`IsUnramified.integral_whittaker`**, `integral_whittaker_eq_euler` (YZZ Proposition 6.10 (1)):
  for `a ∈ O_w`, `|a| = q^(-N)`,
  `W_a(s) = ∫ δ(w n(b))^s r(w n(b)) φ⁰(0) ψ_w(-a b) db = (1 - χ(ϖ) q^{-(s+m)}) ∑_{k ≤ N} (χ(ϖ) q^{-(s+m-1)})^k`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory Matrix Complex

section SL2

variable {F : Type*} [Field F]

/-- The lower unipotent matrix `(1 0; c 1)`. -/
def sl2L (c : F) : SpecialLinearGroup (Fin 2) F := ⟨!![1, 0; c, 1], by simp [det_fin_two]⟩

lemma sl2L_val (c : F) : (sl2L c).1 = !![1, 0; c, 1] := rfl

lemma sl2W_mul_sl2N_apply (b : F) (i j : Fin 2) :
    (sl2W * sl2N b : SpecialLinearGroup (Fin 2) F).1 i j = (!![0, 1; -1, -b] : Matrix _ _ F) i j := by
  rw [sl2_mul_apply, sl2W_val, sl2N_val]
  fin_cases i <;> fin_cases j <;> simp

/-- `w n(b) = n(-b⁻¹) m(-b⁻¹) (1 0; b⁻¹ 1)`. -/
theorem sl2W_mul_sl2N (b : Fˣ) :
    sl2W * sl2N (b : F) =
      sl2N (-((b⁻¹ : Fˣ) : F)) * sl2M (-b⁻¹) * sl2L ((b⁻¹ : Fˣ) : F) := by
  have hb : (b : F) ≠ 0 := b.ne_zero
  refine sl2_ext ?_ ?_ ?_ ?_
  all_goals
    simp only [sl2_mul_apply, sl2W_val, sl2N_val, sl2M_val, sl2L_val]
    simp

end SL2

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K}

/-- `δ(w n(b)) = 1 / max(1, |b|)`. -/
lemma nonarchDelta_sl2W_mul_sl2N (b : LocField w) :
    nonarchDelta (sl2W * sl2N b : SpecialLinearGroup (Fin 2) (LocField w)).1 =
      (max 1 ‖b‖)⁻¹ := by
  have h10 : (sl2W * sl2N b : SpecialLinearGroup (Fin 2) (LocField w)).1 1 0 = -1 := by
    rw [sl2W_mul_sl2N_apply]
    simp
  have h11 : (sl2W * sl2N b : SpecialLinearGroup (Fin 2) (LocField w)).1 1 1 = -b := by
    rw [sl2W_mul_sl2N_apply]
    simp
  have hdet : (sl2W * sl2N b : SpecialLinearGroup (Fin 2) (LocField w)).1.det = 1 :=
    (sl2W * sl2N b).2
  rw [nonarchDelta, hdet, h10, h11, norm_one, Real.sqrt_one, norm_neg, norm_neg, norm_one,
    one_div]

/-- A norm one element of `K_w` has valuation one. -/
lemma valued_eq_one_of_norm_eq_one {y : LocField w} (hy : ‖y‖ = 1) : Valued.v y = 1 := by
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hy
    exact zero_ne_one hy
  have h1 := norm_locField_eq_q_zpow hy0
  rw [hy] at h1
  have h2 : (Valued.v y).log = 0 :=
    zpow_right_injective₀ (q_real_pos K w) (one_lt_q_real K w).ne' (by
      change (w.q : ℝ) ^ (Valued.v y).log = (w.q : ℝ) ^ (0 : ℤ)
      rw [zpow_zero, ← h1])
  have h3 := WithZero.exp_log ((map_ne_zero _).2 hy0 : Valued.v y ≠ 0)
  rw [h2, WithZero.exp_zero] at h3
  exact h3.symm

namespace WeilDatum

variable {n : Type*} [Fintype n] (D : WeilDatum K w n)

/-- The value at `0` of the standard function moved by `w n(b)`:
`r(w n(b)) φ⁰ (0)`, the Eisenstein section restricted to the big cell. -/
def sec (b : LocField w) : ℂ :=
  (D.weilRep (sl2W * sl2N b) (stdVec K w n) : (n → LocField w) → ℂ) 0

lemma chiC_pow (t : (LocField w)ˣ) (k : ℕ) : D.chiC (t ^ k) = D.chiC t ^ k := by
  induction k with
  | zero => simp [chiC_one]
  | succ k ih => rw [pow_succ, chiC_mul, ih, pow_succ]

variable {D}

/-- `r(w n(b)) φ⁰ (0) = 1` for `b ∈ O_w`. -/
theorem IsUnramified.sec_of_mem (h : D.IsUnramified) {b : LocField w} (hb : b ∈ LocInt w) :
    D.sec b = 1 := by
  have hint : ∀ i j, (sl2W * sl2N b : SpecialLinearGroup (Fin 2) (LocField w)).1 i j ∈
      LocInt w := by
    intro i j
    rw [sl2W_mul_sl2N_apply]
    fin_cases i <;> fin_cases j
    · exact zero_mem _
    · exact one_mem _
    · exact neg_mem (one_mem _)
    · exact neg_mem hb
  rw [sec, h.weilRep_stdVec _ hint]
  exact stdSchwartz_of_mem (x := (0 : n → LocField w)) fun i ↦ zero_mem _

/-- `r(w n(b)) φ⁰ (0) = χ(-b⁻¹) |b|^{-m}` for `b ∉ O_w`. -/
theorem IsUnramified.sec_of_not_mem (h : D.IsUnramified) (b : (LocField w)ˣ)
    (hb : (b : LocField w) ∉ LocInt w) :
    D.sec (b : LocField w) = D.chiC (-b⁻¹) * modC (K := K) (-b⁻¹) ^ D.m := by
  have hinv : ((b⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
    change Valued.v ((b⁻¹ : (LocField w)ˣ) : LocField w) ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hb))
  have hint : ∀ i j, (sl2L ((b⁻¹ : (LocField w)ˣ) : LocField w) :
      SpecialLinearGroup (Fin 2) (LocField w)) i j ∈ LocInt w := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact one_mem _
    · exact zero_mem _
    · exact hinv
    · exact one_mem _
  rw [sec, sl2W_mul_sl2N]
  exact h.weilRep_stdVec_zero _ _ _ hint

variable (D) in
/-- The Eisenstein section on the big cell: `b ↦ δ(w n(b))^s · r(w n(b)) φ⁰ (0)`. -/
def eisSec (s : ℂ) (b : LocField w) : ℂ :=
  cexp (s * Real.log (nonarchDelta (sl2W * sl2N b :
    SpecialLinearGroup (Fin 2) (LocField w)).1)) * D.sec b

variable (D) in
/-- The parameter `z = χ(ϖ) q^{-(s+m)}` (with `q^{-x} = exp(-x log q)`). -/
def eisZ (s : ℂ) : ℂ := D.chiC (uniformizer w) * cexp (-((s + D.m) * Real.log w.q))

lemma norm_eisZ_mul_lt (D : WeilDatum K w n) (s : ℂ) (hs : 1 < s.re + D.m) :
    ‖D.eisZ s‖ * (w.q : ℝ) < 1 := by
  unfold eisZ
  have hq1 := one_lt_q_real K w
  have hq0 := q_real_pos K w
  set L : ℝ := Real.log w.q with hL
  have hLpos : 0 < L := Real.log_pos hq1
  have hqexp : (w.q : ℝ) = Real.exp L := (Real.exp_log hq0).symm
  set ε : ℂ := D.chiC (uniformizer w) with hε
  have hεnorm : ‖ε‖ = 1 := by
    rw [hε, chiC]
    rcases Int.units_eq_one_or (D.χ (uniformizer w)) with h1 | h1 <;> simp [h1]
  have hεsq : ε * ε = 1 := D.chiC_mul_self _
  -- `|z| q < 1`
  have hre : (-((s + (D.m : ℂ)) * (L : ℂ))).re = -((s.re + D.m) * L) := by
    simp [Complex.mul_re]
  rw [norm_mul, hεnorm, one_mul, Complex.norm_exp, hqexp, ← Real.exp_add, hre]
  have hlt : Real.exp (-((s.re + D.m) * L) + L) < Real.exp 0 :=
    Real.exp_lt_exp.2 (by nlinarith)
  rwa [Real.exp_zero] at hlt

/-- The Eisenstein section is `1` on `O_w`. -/
lemma IsUnramified.eisSec_of_mem (h : D.IsUnramified) (s : ℂ) (b : LocField w)
    (hb : b ∈ LocInt w) : D.eisSec s b = 1 := by
  unfold eisSec
  have hδ : max 1 ‖b‖ = 1 := max_eq_left ((mem_LocInt_iff_norm_le_one K).1 hb)
  rw [nonarchDelta_sl2W_mul_sl2N, hδ, inv_one, Real.log_one, h.sec_of_mem hb]
  simp

/-- The Eisenstein section is `z^(k+1)` on the shell `|b| = q^(k+1)`. -/
lemma IsUnramified.eisSec_of_norm (h : D.IsUnramified) (s : ℂ) (k : ℕ) (b : LocField w)
    (hbn : ‖b‖ = (w.q : ℝ) ^ ((k : ℤ) + 1)) : D.eisSec s b = D.eisZ s ^ (k + 1) := by
  unfold eisSec eisZ
  have hq1 := one_lt_q_real K w
  have hq0 := q_real_pos K w
  set L : ℝ := Real.log w.q with hL
  have hLpos : 0 < L := Real.log_pos hq1
  have hqexp : (w.q : ℝ) = Real.exp L := (Real.exp_log hq0).symm
  set ε : ℂ := D.chiC (uniformizer w) with hε
  have hεnorm : ‖ε‖ = 1 := by
    rw [hε, chiC]
    rcases Int.units_eq_one_or (D.χ (uniformizer w)) with h1 | h1 <;> simp [h1]
  have hεsq : ε * ε = 1 := D.chiC_mul_self _
  have hgt : 1 < ‖b‖ := by
    rw [hbn]
    exact (one_lt_zpow_iff_right₀ hq1).2 (by omega)
  have hb0 : b ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hgt
    exact absurd hgt (by norm_num)
  have hbO : b ∉ LocInt w := fun hmem ↦
    absurd ((mem_LocInt_iff_norm_le_one K).1 hmem) (not_le.2 hgt)
  set bu : (LocField w)ˣ := Units.mk0 b hb0 with hbu
  have hbval : ((bu : (LocField w)ˣ) : LocField w) = b := rfl
  have hsec := h.sec_of_not_mem bu hbO
  rw [hbval] at hsec
  -- the norm of `b`
  have hnorm : ‖b‖ = Real.exp ((k + 1 : ℕ) * L) := by
    rw [hbn, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) from by push_cast; ring, zpow_natCast,
      hqexp, ← Real.exp_nat_mul]
  -- the character
  have hy : Valued.v (((bu * uniformizer w ^ (k + 1) : (LocField w)ˣ)) : LocField w) = 1 := by
    refine valued_eq_one_of_norm_eq_one ?_
    rw [Units.val_mul, norm_mul, hbval, hbn]
    have h2 := norm_uniformizer_zpow K w ((k : ℤ) + 1)
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) from by push_cast; ring, zpow_natCast] at h2
    rw [h2, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) from by push_cast; ring, zpow_natCast]
    exact mul_inv_cancel₀ (pow_ne_zero _ hq0.ne')
  have hχ : D.chiC (-bu⁻¹) = ε ^ (k + 1) := by
    have h1 : D.chiC (bu * uniformizer w ^ (k + 1)) = 1 := h.chiC_eq_one_of_unit hy
    rw [chiC_mul, chiC_pow] at h1
    have hm1 : D.chiC (-1) = 1 := h.chiC_eq_one_of_unit (by simp)
    rw [chiC_neg, hm1, one_mul, chiC_inv]
    have h2 : D.chiC bu = D.chiC bu * (ε ^ (k + 1) * ε ^ (k + 1)) := by
      rw [← mul_pow, hεsq, one_pow, mul_one]
    rw [h2, ← mul_assoc, h1, one_mul]
  have hmod : modC (K := K) (-bu⁻¹) = cexp (-((k + 1 : ℕ) * L)) := by
    rw [modC_neg, modC_inv, modC, haarMod_eq_norm, hbval, hnorm, Complex.ofReal_exp,
      ← Complex.exp_neg]
    push_cast
    rfl
  have hδ : max 1 ‖b‖ = ‖b‖ := max_eq_right hgt.le
  rw [nonarchDelta_sl2W_mul_sl2N, hδ, Real.log_inv, hnorm, Real.log_exp, hsec, hχ, hmod,
    mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The local intertwining integral at an unramified place** (YZZ Proposition 6.1): for
`Re s + m > 1` the function `b ↦ δ(w n(b))^s · r(w n(b)) φ⁰ (0)` is integrable on `K_w` and
`∫ = (1 - z) / (1 - q z)`, `z = χ(ϖ) q^{-(s+m)}`. -/
theorem IsUnramified.integral_intertwining (h : D.IsUnramified) (s : ℂ)
    (hs : 1 < s.re + D.m) :
    Integrable (D.eisSec s) ∧
      ∫ b : LocField w, D.eisSec s b = (1 - D.eisZ s) / (1 - (w.q : ℂ) * D.eisZ s) :=
  integral_radial K w (D.eisZ s) (D.norm_eisZ_mul_lt s hs) (D.eisSec s) (h.eisSec_of_mem s)
    (h.eisSec_of_norm s)

/-- **The local Whittaker integral at an unramified place** (YZZ Proposition 6.10 (1)): for
`Re s + m > 1` and `a ∈ O_w` with `|a| = q^(-N)`,
`∫_{K_w} δ(w n(b))^s r(w n(b)) φ⁰ (0) ψ_w(-a b) db = (1 - z) ∑_{k ≤ N} (q z)^k`,
`z = χ(ϖ) q^{-(s+m)}`. -/
theorem IsUnramified.integral_whittaker (h : D.IsUnramified) (s : ℂ) (hs : 1 < s.re + D.m)
    (a : LocField w) (N : ℕ) (ha : ‖a‖ = ((w.q : ℝ) ^ N)⁻¹) :
    ∫ b : LocField w, D.eisSec s b * localAddCharC K w (-a * b) =
      (1 - D.eisZ s) * ∑ k ∈ Finset.range (N + 1), ((w.q : ℂ) * D.eisZ s) ^ k :=
  integral_radial_addChar K w h.different (D.eisZ s) (D.norm_eisZ_mul_lt s hs) (D.eisSec s)
    (h.eisSec_of_mem s) (h.eisSec_of_norm s) (-a) N (by rw [norm_neg, ha])

/-- `exp(-z log q) = q^(-z)`. -/
lemma cexp_neg_mul_log_q (w : FinPlace K) (z : ℂ) :
    cexp (-(z * Real.log w.q)) = (w.q : ℂ) ^ (-z) := by
  have hq : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w.q_ne_zero
  rw [Complex.cpow_def_of_ne_zero hq, ← Complex.ofReal_natCast, ← Complex.ofReal_log
    (Nat.cast_nonneg _)]
  congr 1
  ring

/-- **The local Whittaker integral vanishes for `a ∉ O_w`** at an unramified place. -/
theorem IsUnramified.integral_whittaker_eq_zero (h : D.IsUnramified) (s : ℂ) (a : LocField w)
    (ha : a ∉ LocInt w) :
    ∫ b : LocField w, D.eisSec s b * localAddCharC K w (-a * b) = 0 :=
  integral_radial_addChar_eq_zero K w h.different (D.eisZ s) (D.eisSec s) (h.eisSec_of_mem s)
    (h.eisSec_of_norm s) (-a) fun hmem ↦ ha (by simpa using neg_mem hmem)

/-- `q · z = χ(ϖ) q^{-(s+m-1)}`. -/
lemma q_mul_eisZ (D : WeilDatum K w n) (s : ℂ) :
    (w.q : ℂ) * D.eisZ s = D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m - 1)) := by
  have hq : (w.q : ℂ) = cexp (Real.log w.q) := by
    rw [← Complex.ofReal_exp, Real.exp_log (q_real_pos K w), Complex.ofReal_natCast]
  rw [eisZ, ← cexp_neg_mul_log_q w (s + D.m - 1), mul_left_comm]
  congr 1
  nth_rewrite 1 [hq]
  rw [← Complex.exp_add]
  congr 1
  ring

lemma eisZ_eq_cpow (D : WeilDatum K w n) (s : ℂ) :
    D.eisZ s = D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m)) := by
  rw [eisZ, cexp_neg_mul_log_q]

/-- **The local intertwining integral is a quotient of Euler factors**:
`∫_{K_w} δ(w n(b))^s r(w n(b)) φ⁰(0) db = (1 - χ(ϖ) q^{-(s+m)}) / (1 - χ(ϖ) q^{-(s+m-1)})`
`= L(s + m - 1, χ) / L(s + m, χ)` for `Re s + m > 1`. -/
theorem IsUnramified.integral_intertwining_eq_euler (h : D.IsUnramified) (s : ℂ)
    (hs : 1 < s.re + D.m) :
    ∫ b : LocField w, D.eisSec s b =
      (1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m))) /
        (1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m - 1))) := by
  rw [(h.integral_intertwining s hs).2, q_mul_eisZ, eisZ_eq_cpow]

/-- **The local Whittaker integral in Euler form**: for `|a| = q^(-N)`, `N ≥ 0`,
`W_a(s) = (1 - χ(ϖ) q^{-(s+m)}) ∑_{k ≤ N} (χ(ϖ) q^{-(s+m-1)})^k`; for `m = 1` this is
`L(s + 1, η_w)⁻¹ ∑_{k ≤ ord a} (η_w(ϖ) q^{-s})^k`. -/
theorem IsUnramified.integral_whittaker_eq_euler (h : D.IsUnramified) (s : ℂ)
    (hs : 1 < s.re + D.m) (a : LocField w) (N : ℕ) (ha : ‖a‖ = ((w.q : ℝ) ^ N)⁻¹) :
    ∫ b : LocField w, D.eisSec s b * localAddCharC K w (-a * b) =
      (1 - D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m))) *
        ∑ k ∈ Finset.range (N + 1),
          (D.chiC (uniformizer w) * (w.q : ℂ) ^ (-(s + D.m - 1))) ^ k := by
  rw [h.integral_whittaker s hs a N ha, q_mul_eisZ, eisZ_eq_cpow]

/-- **At an inert place** (binary form, `χ(ϖ) = -1`) and for `ord a = 2 j + 1` odd, the local
Whittaker integral is the function `whittakerInert q j`, which vanishes at `s = 0` and has
derivative `(1 + q⁻¹) (j + 1) log q` there (`whittakerInert_zero`, `hasDerivAt_whittakerInert`). -/
theorem IsUnramified.integral_whittaker_eq_whittakerInert (h : D.IsUnramified) (hm : D.m = 1)
    (hχ : D.chiC (uniformizer w) = -1) (s : ℂ) (hs : 0 < s.re) (a : LocField w) (j : ℕ)
    (ha : ‖a‖ = ((w.q : ℝ) ^ (2 * j + 1))⁻¹) :
    ∫ b : LocField w, D.eisSec s b * localAddCharC K w (-a * b) = whittakerInert w.q j s := by
  have hs' : 1 < s.re + D.m := by
    rw [hm]
    push_cast
    linarith
  have hz : D.eisZ s = -cexp (-((s + 1) * Real.log w.q)) := by
    rw [eisZ, hχ, hm]
    push_cast
    ring
  have hq : (w.q : ℂ) = cexp (Real.log w.q) := by
    rw [← Complex.ofReal_exp, Real.exp_log (q_real_pos K w), Complex.ofReal_natCast]
  have hqz : (w.q : ℂ) * D.eisZ s = -cexp (-(s * Real.log w.q)) := by
    rw [hz, mul_neg]
    congr 1
    nth_rewrite 1 [hq]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h.integral_whittaker s hs' a (2 * j + 1) ha, hqz, hz, whittakerInert, sub_neg_eq_add]

end WeilDatum

end ERH.Colmez
