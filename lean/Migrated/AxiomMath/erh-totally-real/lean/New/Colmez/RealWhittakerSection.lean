import New.Colmez.RealWeilWeight
import New.Colmez.IwasawaInvariantsReal
import New.Colmez.RealWhittaker
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# The Whittaker function of the Siegel–Weil section at a real place

For a positive definite diagonal form of dimension `2m` on `ℝ^ι` (`RealWeilDatum ι`), the Weil
representation `RealWeilDatum.weilRep` of `SL₂(ℝ)` on the span of Gaussians (additive character
`ψ_∞(t) = e^{-2πi t}`) and the standard Gaussian `φ = exp(-2π q)`, the Siegel–Weil section of
Yuan–Zhang §6.1 on `w n(b)` is

`δ(w n(b))^s · (r(w n(b)) φ)(0) = (1 + b²)^(-s/2) · (-i / (1 + i b))^m`   (`eisSec_eq_pow`).

For `m = 1` (the binary space of the weight-one Eisenstein series) it is `-i` times the function
`realEisSec s b` of `New/Colmez/RealWhittaker.lean`, so that the Whittaker integral
`W_a(s) = ∫ δ(w n(b))^s r(w n(b)) φ(0) ψ_∞(-a b) db` is `-i · realWhittaker a s` for `a ≠ 0`
(value and derivative at `s = 0` in that file), and `-i √π Γ((s+1)/2) / Γ(s/2 + 1)` for `a = 0`.

At a general `g = n(x) m(t) k_θ` of `SL₂(ℝ)` (Iwasawa), with `f_s(g) = δ(g)^s (r(g) φ)(0)`
(`eisSecG`):

`f_s(w n(b) g) = e^{-iθm} |t|^{-s} t^{-m} f_s(w n((b + x)/t²))`   (`eisSecG_iwasawa`),

`∫ f_s(w n(b) g) ψ_∞(-a b) db = e^{-iθ} |t|^{-s} t e^{-2πi a x} · (-i) realWhittaker (a t²) s`
for `m = 1`, `Re s > 0`, `a ≠ 0`   (`integral_eisSecG_mul_cexp`).

The normalised intertwining operator of Yuan–Zhang §7.1 (Weil index `γ = -i`, local factor
`L_∞(s, η) = Γ_ℝ(s + 1)`, `|D_v| = |d_v| = 1`) sends `f_s` to `f_{-s}`:

`γ⁻¹ · L_∞(s+1, η) / L_∞(s, η) · ∫ f_s(w n(b) g) db = δ(g)^{-s} (r(g) φ)(0)`
(`normalized_intertwining`; Yuan–Zhang, Lemma 7.6 (1), for `g ∈ SL₂(ℝ)` and `u = 1`).
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory Matrix

open scoped Real

variable {ι : Type*} [Fintype ι]

lemma sl2W_mul_sl2N_one_zero (b : ℝ) :
    (sl2W * sl2N b : SpecialLinearGroup (Fin 2) ℝ).1 1 0 = -1 := by
  change ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, b; 0, 1]) 1 0 = -1
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2W_mul_sl2N_one_one (b : ℝ) :
    (sl2W * sl2N b : SpecialLinearGroup (Fin 2) ℝ).1 1 1 = -b := by
  change ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, b; 0, 1]) 1 1 = -b
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `δ(w n(b)) = (1 + b²)^(-1/2)` at a real place. -/
lemma realDelta_sl2W_mul_sl2N (b : ℝ) :
    realDelta (sl2W * sl2N b : SpecialLinearGroup (Fin 2) ℝ).1 = (1 + b ^ 2) ^ (-(1 / 2) : ℝ) := by
  have hpos : (0 : ℝ) < 1 + b ^ 2 := by positivity
  rw [realDelta, sl2W_mul_sl2N_one_zero, sl2W_mul_sl2N_one_one,
    (sl2W * sl2N b : SpecialLinearGroup (Fin 2) ℝ).2, abs_one, Real.sqrt_one, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow, one_div]
  congr 2
  ring

/-- `(δ(w n(b)) : ℂ)^s = (1 + b²)^(-s/2)`. -/
lemma realDelta_sl2W_mul_sl2N_cpow (s : ℂ) (b : ℝ) :
    ((realDelta (sl2W * sl2N b : SpecialLinearGroup (Fin 2) ℝ).1 : ℝ) : ℂ) ^ s =
      ((1 + b ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) := by
  have hpos : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have hpos' : (0 : ℝ) < (1 + b ^ 2) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hpos _
  rw [realDelta_sl2W_mul_sl2N, cpow_def_of_ne_zero (ofReal_ne_zero.2 hpos'.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hpos.ne'), ← ofReal_log hpos'.le, ← ofReal_log hpos.le,
    Real.log_rpow hpos]
  congr 1
  push_cast
  ring

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

/-- The Siegel–Weil section on `w n(b)`: `δ(w n(b))^s · (r(w n(b)) φ)(0)`, `φ` the standard
Gaussian. -/
def eisSec (s : ℂ) (b : ℝ) : ℂ :=
  ((realDelta (sl2W * sl2N b : SpecialLinearGroup (Fin 2) ℝ).1 : ℝ) : ℂ) ^ s *
    (D.weilRep (sl2W * sl2N b) D.stdGauss).1 0

lemma q_zero : D.q 0 = 0 := by simp [q]

lemma gauss_zero (a : ℂ) : D.gauss a 0 = 1 := by simp [gauss, q_zero]

/-- `(r(w n(b)) φ)(0) = (-i / (1 + i b))^m` for the standard Gaussian `φ`. -/
theorem weilRep_sl2W_mul_sl2N_stdGauss_zero (b : ℝ) :
    (D.weilRep (sl2W * sl2N b) D.stdGauss).1 0 = (-I / (1 + I * b)) ^ D.m := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [map_mul, mul_apply_eq_comp, weilRep_sl2W, weilRep_sl2N, stdGauss, rN_gvec, rW_gvec]
  change (-(2 * Real.pi * I) / (2 * Real.pi + 2 * Real.pi * I * b)) ^ D.m *
    D.gauss (4 * (Real.pi : ℂ) ^ 2 / (2 * Real.pi + 2 * Real.pi * I * b)) 0 = _
  rw [gauss_zero, mul_one]
  congr 1
  rw [show (2 * (Real.pi : ℂ) + 2 * Real.pi * I * b) = 2 * Real.pi * (1 + I * b) by ring,
    show -(2 * (Real.pi : ℂ) * I) = 2 * Real.pi * -I by ring,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hpi)]

/-- **The Siegel–Weil section on `w n(b)`**: `(1 + b²)^(-s/2) (-i / (1 + i b))^m`. -/
theorem eisSec_eq_pow (s : ℂ) (b : ℝ) :
    D.eisSec s b = ((1 + b ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) * (-I / (1 + I * b)) ^ D.m := by
  rw [eisSec, realDelta_sl2W_mul_sl2N_cpow, weilRep_sl2W_mul_sl2N_stdGauss_zero]

/-- For a binary form the section is `-i · realEisSec s b`. -/
theorem eisSec_eq (hm : D.m = 1) (s : ℂ) (b : ℝ) : D.eisSec s b = -I * realEisSec s b := by
  rw [eisSec_eq_pow, hm, pow_one, realEisSec_eq]
  ring

/-- **The Whittaker function at a real place** (Yuan–Zhang §6.1/§7.1, [YZZ, Prop. 2.11]): for a
binary form, `Re s > 0` and `a ≠ 0`,
`∫ δ(w n(b))^s r(w n(b)) φ(0) ψ_∞(-a b) db = -i · realWhittaker a s`. -/
theorem integral_eisSec_mul_cexp (hm : D.m = 1) {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : a ≠ 0) :
    ∫ b : ℝ, D.eisSec s b * cexp (2 * π * I * a * b) = -I * realWhittaker a s := by
  rw [← integral_realEisSec_mul_cexp_eq_realWhittaker hs ha, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  change D.eisSec s b * cexp (2 * π * I * a * b) = -I * (realEisSec s b * cexp (2 * π * I * a * b))
  rw [D.eisSec_eq hm]
  ring

/-- **The intertwining integral at a real place** (the case `a = 0`): for a binary form and
`Re s > 0`, `∫ δ(w n(b))^s r(w n(b)) φ(0) db = -i √π Γ((s+1)/2) / Γ(s/2 + 1)`. -/
theorem integral_eisSec (hm : D.m = 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ b : ℝ, D.eisSec s b =
      -I * ((Real.sqrt π : ℂ) * Gamma (s / 2 + 1 / 2) / Gamma (s / 2 + 1)) := by
  rw [← integral_realEisSec hs, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun b ↦ D.eisSec_eq hm s b)

/-! ### General `g = n(x) m(t) k_θ` (Iwasawa) -/

/-- The Siegel–Weil section on `SL₂(ℝ)`: `δ(g)^s · (r(g) φ)(0)`, `φ` the standard Gaussian. -/
def eisSecG (s : ℂ) (g : SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ((realDelta g.1 : ℝ) : ℂ) ^ s * (D.weilRep g D.stdGauss).1 0

lemma eisSec_eq_eisSecG (s : ℂ) (b : ℝ) : D.eisSec s b = D.eisSecG s (sl2W * sl2N b) := rfl

omit [Fintype ι] in
/-- `δ(w n(b) n(x) m(t) k_θ) = |t|⁻¹ δ(w n((b + x) / t²))`. -/
lemma realDelta_iwasawa (b x θ : ℝ) (t : ℝˣ) :
    realDelta (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ) : SpecialLinearGroup (Fin 2) ℝ).1 =
      |(t : ℝ)|⁻¹ * realDelta (sl2W * sl2N ((b + x) / (t : ℝ) ^ 2) : SpecialLinearGroup (Fin 2) ℝ).1 := by
  have ht : (t : ℝ) ≠ 0 := t.ne_zero
  have ht' : 0 < |(t : ℝ)| := abs_pos.2 ht
  have hmat : (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ) : SpecialLinearGroup (Fin 2) ℝ).1 =
      (sl2W * sl2N b * (sl2N x * sl2M t) : SpecialLinearGroup (Fin 2) ℝ).1 * rotation θ := by
    rw [← mul_assoc]
    rfl
  have h10 : (sl2W * sl2N b * (sl2N x * sl2M t) : SpecialLinearGroup (Fin 2) ℝ).1 1 0 = -(t : ℝ) := by
    change ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, b; 0, 1] *
      (!![1, x; 0, 1] * !![(t : ℝ), 0; 0, ((t⁻¹ : ℝˣ) : ℝ)])) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (sl2W * sl2N b * (sl2N x * sl2M t) : SpecialLinearGroup (Fin 2) ℝ).1 1 1 =
      -((b + x) / (t : ℝ)) := by
    change ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, b; 0, 1] *
      (!![1, x; 0, 1] * !![(t : ℝ), 0; 0, ((t⁻¹ : ℝˣ) : ℝ)])) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
  have hB : (0 : ℝ) < 1 + ((b + x) / (t : ℝ) ^ 2) ^ 2 := by positivity
  rw [hmat, realDelta_mul_rotation', realDelta, h10, h11,
    (sl2W * sl2N b * (sl2N x * sl2M t) : SpecialLinearGroup (Fin 2) ℝ).2, abs_one, Real.sqrt_one,
    realDelta_sl2W_mul_sl2N, Real.rpow_neg hB.le, ← Real.sqrt_eq_rpow, ← mul_inv, one_div,
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 2
  field_simp

/-- **The Siegel–Weil section in Iwasawa coordinates**:
`f_s(w n(b) · n(x) m(t) k_θ) = e^{-iθm} |t|^{-s} t^{-m} f_s(w n((b + x)/t²))`. -/
theorem eisSecG_iwasawa (s : ℂ) (b x θ : ℝ) (t : ℝˣ) :
    D.eisSecG s (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ)) =
      cexp (-(θ * I)) ^ D.m * ((|(t : ℝ)| : ℝ) : ℂ) ^ (-s) * (((t : ℝ) : ℂ) ^ D.m)⁻¹ *
        D.eisSec s ((b + x) / (t : ℝ) ^ 2) := by
  have ht : ((t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 t.ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hB : (0 : ℝ) ≤ (1 + ((b + x) / (t : ℝ) ^ 2) ^ 2) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  -- the factor `δ^s`
  have hδ : ((realDelta (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ) :
      SpecialLinearGroup (Fin 2) ℝ).1 : ℝ) : ℂ) ^ s =
      ((|(t : ℝ)| : ℝ) : ℂ) ^ (-s) *
        ((realDelta (sl2W * sl2N ((b + x) / (t : ℝ) ^ 2) : SpecialLinearGroup (Fin 2) ℝ).1 : ℝ) : ℂ)
          ^ s := by
    rw [realDelta_iwasawa, ofReal_mul,
      mul_cpow_ofReal_nonneg (inv_nonneg.2 (abs_nonneg _))
        (by rw [realDelta_sl2W_mul_sl2N]; exact hB),
      ofReal_inv, inv_cpow_ofReal_nonneg (abs_nonneg _), cpow_neg]
  -- the factor `(r(g) φ)(0)`
  have hW : (D.weilRep (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ)) D.stdGauss).1 0 =
      cexp (-(θ * I)) ^ D.m * (((t : ℝ) : ℂ) ^ D.m *
        (-(2 * Real.pi * I) / (((t : ℝ) : ℂ) ^ 2 * (2 * Real.pi) + 2 * Real.pi * I * x +
          2 * Real.pi * I * b)) ^ D.m) := by
    rw [map_mul, map_mul, map_mul, map_mul]
    simp only [mul_apply_eq_comp]
    rw [weilRep_rot_stdGauss', weilRep_sl2M, weilRep_sl2N, weilRep_sl2N, weilRep_sl2W, stdGauss]
    simp only [map_smul]
    rw [rM_gvec]
    simp only [map_smul]
    rw [rN_gvec, rN_gvec, rW_gvec]
    change cexp (-(θ * I)) ^ D.m * (((t : ℝ) : ℂ) ^ D.m *
      ((-(2 * Real.pi * I) / (((t : ℝ) : ℂ) ^ 2 * (2 * Real.pi) + 2 * Real.pi * I * x +
        2 * Real.pi * I * b)) ^ D.m * D.gauss _ 0)) = _
    rw [gauss_zero, mul_one]
  rw [eisSecG, hδ, hW, eisSec, weilRep_sl2W_mul_sl2N_stdGauss_zero]
  have hK : -(2 * Real.pi * I) / (((t : ℝ) : ℂ) ^ 2 * (2 * Real.pi) + 2 * Real.pi * I * x +
      2 * Real.pi * I * b) * ((t : ℝ) : ℂ) ^ 2 =
      -I / (1 + I * (((b + x) / (t : ℝ) ^ 2 : ℝ) : ℂ)) := by
    have h1 : ((t : ℝ) : ℂ) ^ 2 * (2 * Real.pi) + 2 * Real.pi * I * x + 2 * Real.pi * I * b =
        2 * Real.pi * (((t : ℝ) : ℂ) ^ 2 + I * (b + x)) := by ring
    have h2 : (1 + I * (((b + x) / (t : ℝ) ^ 2 : ℝ) : ℂ)) =
        (((t : ℝ) : ℂ) ^ 2 + I * (b + x)) / ((t : ℝ) : ℂ) ^ 2 := by
      push_cast
      field_simp
    rw [h1, h2, show -(2 * (Real.pi : ℂ) * I) = 2 * Real.pi * -I by ring,
      mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hpi), div_div_eq_mul_div, div_mul_eq_mul_div]
  rw [← hK, mul_pow, ← pow_mul, mul_comm 2 D.m, pow_mul, sq]
  field_simp

end RealWeilDatum

omit [Fintype ι] in
/-- The change of variables `b ↦ (b + x) / t²` on the line. -/
lemma integral_comp_add_div_sq (G : ℝ → ℂ) (x : ℝ) (t : ℝˣ) :
    ∫ b : ℝ, G ((b + x) / (t : ℝ) ^ 2) = (((t : ℝ) ^ 2 : ℝ) : ℂ) * ∫ u : ℝ, G u := by
  rw [integral_add_right_eq_self (fun b : ℝ ↦ G (b / (t : ℝ) ^ 2)) x,
    MeasureTheory.Measure.integral_comp_div, abs_of_nonneg (sq_nonneg _), Complex.real_smul]

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

/-- **The Whittaker function at a real place at `g = n(x) m(t) k_θ`** (binary form, `Re s > 0`,
`a ≠ 0`): `∫ f_s(w n(b) g) ψ_∞(-a b) db = e^{-iθ} |t|^{-s} t · e^{-2πi a x} · (-i) W_{a t²}(s)`. -/
theorem integral_eisSecG_mul_cexp (hm : D.m = 1) {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : a ≠ 0)
    (x θ : ℝ) (t : ℝˣ) :
    ∫ b : ℝ, D.eisSecG s (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ)) * cexp (2 * π * I * a * b) =
      cexp (-(θ * I)) * ((|(t : ℝ)| : ℝ) : ℂ) ^ (-s) * ((t : ℝ) : ℂ) * cexp (-(2 * π * I * a * x)) *
        (-I * realWhittaker (a * (t : ℝ) ^ 2) s) := by
  have ht : ((t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 t.ne_zero
  have ha' : a * (t : ℝ) ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 t.ne_zero)
  have hG := integral_comp_add_div_sq
    (fun u : ℝ ↦ D.eisSec s u * cexp (2 * π * I * (a * (t : ℝ) ^ 2 : ℝ) * u)) x t
  rw [D.integral_eisSec_mul_cexp hm hs ha'] at hG
  have hint : ∀ b : ℝ, D.eisSecG s (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ)) *
      cexp (2 * π * I * a * b) =
      (cexp (-(θ * I)) * ((|(t : ℝ)| : ℝ) : ℂ) ^ (-s) * (((t : ℝ) : ℂ))⁻¹ *
        cexp (-(2 * π * I * a * x))) *
      (D.eisSec s ((b + x) / (t : ℝ) ^ 2) *
        cexp (2 * π * I * (a * (t : ℝ) ^ 2 : ℝ) * (((b + x) / (t : ℝ) ^ 2 : ℝ) : ℂ))) := by
    intro b
    have he : cexp (2 * π * I * a * b) = cexp (-(2 * π * I * a * x)) *
        cexp (2 * π * I * (a * (t : ℝ) ^ 2 : ℝ) * (((b + x) / (t : ℝ) ^ 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [D.eisSecG_iwasawa, hm, pow_one, pow_one, he]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hint), integral_const_mul, hG]
  push_cast
  field_simp

end RealWeilDatum

/-! ### The normalised intertwining operator (Yuan–Zhang, Lemma 7.6 (1)) -/

/-- `L_∞(s + 1, η) / L_∞(s, η)` for the sign character at a real place, with
`L_∞(s, η) = Γ_ℝ(s + 1) = π^{-(s+1)/2} Γ((s+1)/2)`. -/
lemma Gammaℝ_add_two_div_add_one (s : ℂ) :
    Gammaℝ (s + 2) / Gammaℝ (s + 1) =
      ((Real.sqrt π : ℝ) : ℂ)⁻¹ * Gamma (s / 2 + 1) / Gamma (s / 2 + 1 / 2) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsqrt : (π : ℂ) ^ (-(1 / 2) : ℂ) = ((Real.sqrt π : ℝ) : ℂ)⁻¹ := by
    rw [cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hA : (π : ℂ) ^ (-(s + 1) / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ hπ h.1
  rw [Gammaℝ_def, Gammaℝ_def, show -(s + 2) / 2 = -(s + 1) / 2 + -(1 / 2) by ring,
    cpow_add _ _ hπ, hsqrt, show (s + 2) / 2 = s / 2 + 1 by ring,
    show (s + 1) / 2 = s / 2 + 1 / 2 by ring, mul_assoc, mul_div_mul_left _ _ hA]

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

omit [Fintype ι] in
/-- `δ(n(x) m(t) k_θ) = |t|`. -/
lemma realDelta_borel (x θ : ℝ) (t : ℝˣ) :
    realDelta (sl2N x * sl2M t * sl2Rot θ : SpecialLinearGroup (Fin 2) ℝ).1 = |(t : ℝ)| := by
  have hmat : (sl2N x * sl2M t * sl2Rot θ : SpecialLinearGroup (Fin 2) ℝ).1 =
      (sl2N x * sl2M t : SpecialLinearGroup (Fin 2) ℝ).1 * rotation θ := rfl
  have h10 : (sl2N x * sl2M t : SpecialLinearGroup (Fin 2) ℝ).1 1 0 = 0 := by
    change ((!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![(t : ℝ), 0; 0, ((t⁻¹ : ℝˣ) : ℝ)]) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (sl2N x * sl2M t : SpecialLinearGroup (Fin 2) ℝ).1 1 1 = ((t⁻¹ : ℝˣ) : ℝ) := by
    change ((!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![(t : ℝ), 0; 0, ((t⁻¹ : ℝˣ) : ℝ)]) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmat, realDelta_mul_rotation', realDelta, h10, h11,
    (sl2N x * sl2M t : SpecialLinearGroup (Fin 2) ℝ).2, abs_one, Real.sqrt_one,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, Units.val_inv_eq_inv_val, abs_inv,
    one_div, inv_inv]

/-- The section on the Borel times `SO(2)`: `f_s(n(x) m(t) k_θ) = e^{-iθm} |t|^s t^m`. -/
theorem eisSecG_borel (s : ℂ) (x θ : ℝ) (t : ℝˣ) :
    D.eisSecG s (sl2N x * sl2M t * sl2Rot θ) =
      cexp (-(θ * I)) ^ D.m * ((|(t : ℝ)| : ℝ) : ℂ) ^ s * ((t : ℝ) : ℂ) ^ D.m := by
  have hW : (D.weilRep (sl2N x * sl2M t * sl2Rot θ) D.stdGauss).1 0 =
      cexp (-(θ * I)) ^ D.m * ((t : ℝ) : ℂ) ^ D.m := by
    rw [map_mul, map_mul]
    simp only [mul_apply_eq_comp]
    rw [weilRep_rot_stdGauss', weilRep_sl2M, weilRep_sl2N, stdGauss]
    simp only [map_smul]
    rw [rM_gvec]
    simp only [map_smul]
    rw [rN_gvec]
    change cexp (-(θ * I)) ^ D.m * (((t : ℝ) : ℂ) ^ D.m * D.gauss _ 0) = _
    rw [gauss_zero, mul_one]
  rw [eisSecG, realDelta_borel, hW]
  ring

/-- **The intertwining integral at `g = n(x) m(t) k_θ`** (binary form, `Re s > 0`). -/
theorem integral_eisSecG (hm : D.m = 1) {s : ℂ} (hs : 0 < s.re) (x θ : ℝ) (t : ℝˣ) :
    ∫ b : ℝ, D.eisSecG s (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ)) =
      cexp (-(θ * I)) * ((|(t : ℝ)| : ℝ) : ℂ) ^ (-s) * ((t : ℝ) : ℂ) *
        (-I * ((Real.sqrt π : ℂ) * Gamma (s / 2 + 1 / 2) / Gamma (s / 2 + 1))) := by
  have ht : ((t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 t.ne_zero
  have hG := integral_comp_add_div_sq (fun u : ℝ ↦ D.eisSec s u) x t
  rw [D.integral_eisSec hm hs] at hG
  have hint : ∀ b : ℝ, D.eisSecG s (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ)) =
      (cexp (-(θ * I)) * ((|(t : ℝ)| : ℝ) : ℂ) ^ (-s) * (((t : ℝ) : ℂ))⁻¹) *
        D.eisSec s ((b + x) / (t : ℝ) ^ 2) := by
    intro b
    rw [D.eisSecG_iwasawa, hm, pow_one, pow_one]
  rw [integral_congr_ae (Filter.Eventually.of_forall hint), integral_const_mul, hG]
  push_cast
  field_simp

/-- **Yuan–Zhang, Lemma 7.6 (1), at `SL₂(ℝ)`.** For a binary form and `Re s > 0`, the
intertwining integral normalised by the inverse Weil index `(-i)⁻¹ = i` and by
`L_∞(s + 1, η) / L_∞(s, η)` sends the section `f_s` to `f_{-s}`:
`W°_0(s, g) = δ(g)^{-s} (r(g) φ)(0)` for `g = n(x) m(t) k_θ`. -/
theorem normalized_intertwining (hm : D.m = 1) {s : ℂ} (hs : 0 < s.re) (x θ : ℝ) (t : ℝˣ) :
    I * (Gammaℝ (s + 2) / Gammaℝ (s + 1)) *
        ∫ b : ℝ, D.eisSecG s (sl2W * sl2N b * (sl2N x * sl2M t * sl2Rot θ)) =
      D.eisSecG (-s) (sl2N x * sl2M t * sl2Rot θ) := by
  have hq : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG1 : Gamma (s / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_re, div_ofNat_re]
    linarith)
  have hG2 : Gamma (s / 2 + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    have : (s / 2 + 1 / 2).re = s.re / 2 + 1 / 2 := by simp
    rw [this]
    linarith)
  have key : ∀ C q G1 G2 : ℂ, q ≠ 0 → G1 ≠ 0 → G2 ≠ 0 →
      I * (q⁻¹ * G1 / G2) * (C * (-I * (q * G2 / G1))) = C := by
    intro C q G1 G2 hq hG1 hG2
    calc I * (q⁻¹ * G1 / G2) * (C * (-I * (q * G2 / G1)))
        = (I * -I) * (q⁻¹ * q) * (G1 * G1⁻¹) * (G2⁻¹ * G2) * C := by ring
      _ = C := by
        rw [show I * -I = 1 by simp, inv_mul_cancel₀ hq, mul_inv_cancel₀ hG1,
          inv_mul_cancel₀ hG2]
        ring
  rw [D.integral_eisSecG hm hs, D.eisSecG_borel, hm, pow_one, pow_one,
    Gammaℝ_add_two_div_add_one s, key _ _ _ _ hq hG1 hG2]

end RealWeilDatum

end ERH.Colmez
