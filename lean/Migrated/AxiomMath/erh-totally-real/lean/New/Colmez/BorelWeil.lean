
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Weil representation on the upper triangular subgroup, and the comparison of two spaces

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.1–§6.2,
with the formulas of the Weil representation `r` of `GL₂(F_v)` on functions on `V(F_v) × F_v^×` from
Yuan–Zhang–Zhang, *The Gross–Zagier formula on Shimura curves*, §2.1.3:

  `r(n(b)) φ(x, u) = ψ(b u q(x)) φ(x, u)`,
  `r(m(a)) φ(x, u) = χ_V(a) |a|^(dim V / 2) φ(a x, u)`,        `m(a) = diag(a, a⁻¹)`,
  `r(d(c)) φ(x, u) = |c|^(-dim V / 4) φ(x, c⁻¹ u)`,             `d(c) = diag(1, c)`.

An upper triangular matrix is `(a b; 0 d) = n(b / d) m(a) d(a d)`, which gives

  `r((a b; 0 d)) φ(x, u) = ψ(b d⁻¹ u q(x)) χ_V(a) |a / d|^(dim V / 4) φ(a x, (a d)⁻¹ u)`.

* `borelWeil`: this operator, for a quadratic map `q` (only `q(a x) = a² q(x)` is used), an additive
  character `ψ`, a character `χ` and an exponent `e` (`= dim V / 4`);
* `borelWeil_comp`, `borelWeil_one`: it is an action of the group of upper triangular matrices,
  `(a b; 0 d)(a' b'; 0 d') = (a a'  a b' + b d'; 0  d d')`;
* `borelWeil_restrict`: for a subspace `V₁ ⊆ V` and `x ∈ V₁`,
  `r_V(p) φ(x, u) = (χ_V / χ_{V₁})(a) · |a / d|^(e - e₁) · r_{V₁}(p) (φ|V₁)(x, u)`.

The last statement is the identity `r_V(g) φ_w(x, u) = δ_w(g)^((d - d₁)/2) r_{V₁}(g) φ_w(x, u)` of
§6.2 on the upper triangular group (`δ_w((a b; 0 d)) = |a / d|^(1/2)`, `e - e₁ = (d - d₁)/4`),
for every `φ`. It shows the factor `(χ_V / χ_{V₁})(a)` that the printed identity omits; it is `1`
only if the two quadratic characters agree. Not in this file: the Weyl element (Fourier
transform), hence the invariance of the standard function under `GL₂(O_v)` that extends the
comparison from the upper triangular group to `GL₂(F_v)`.
-/

noncomputable section

namespace ERH.Colmez

variable {F : Type*} [NormedField F] {V : Type*} [AddCommGroup V] [Module F V]

/-- The operator `r((a b; 0 d))` of the Weil representation on functions on `V × F^×`. -/
def borelWeil (ψ : AddChar F ℂ) (χ : Fˣ →* ℂˣ) (e : ℝ) (q : V → F) (a d : Fˣ) (b : F)
    (φ : V → Fˣ → ℂ) (x : V) (u : Fˣ) : ℂ :=
  ψ (b * ((d⁻¹ : Fˣ) : F) * (u : F) * q x) * (χ a : ℂ) * (((‖(a : F)‖ / ‖(d : F)‖) ^ e : ℝ) : ℂ) *
    φ ((a : F) • x) ((a * d)⁻¹ * u)

lemma borelWeil_one (ψ : AddChar F ℂ) (χ : Fˣ →* ℂˣ) (e : ℝ) (q : V → F) (φ : V → Fˣ → ℂ) :
    borelWeil ψ χ e q 1 1 0 φ = φ := by
  funext x u
  simp [borelWeil]

/-- The composition law: `r(p) r(p') = r(p p')` for upper triangular `p`, `p'`. -/
theorem borelWeil_comp (ψ : AddChar F ℂ) (χ : Fˣ →* ℂˣ) (e : ℝ) (q : V → F)
    (hq : ∀ (a : F) (x : V), q (a • x) = a ^ 2 * q x) (a d a' d' : Fˣ) (b b' : F)
    (φ : V → Fˣ → ℂ) :
    borelWeil ψ χ e q a d b (borelWeil ψ χ e q a' d' b' φ) =
      borelWeil ψ χ e q (a * a') (d * d') ((a : F) * b' + b * (d' : F)) φ := by
  funext x u
  have ha : (a : F) ≠ 0 := a.ne_zero
  have hd : (d : F) ≠ 0 := d.ne_zero
  have hd' : (d' : F) ≠ 0 := d'.ne_zero
  have hψ : ψ (b * ((d⁻¹ : Fˣ) : F) * (u : F) * q x) *
      ψ (b' * ((d'⁻¹ : Fˣ) : F) * (((a * d)⁻¹ * u : Fˣ) : F) * q ((a : F) • x)) =
      ψ (((a : F) * b' + b * (d' : F)) * (((d * d')⁻¹ : Fˣ) : F) * (u : F) * q x) := by
    rw [← AddChar.map_add_eq_mul, hq]
    congr 1
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
    field_simp
    ring
  have hnorm : (((‖(a : F)‖ / ‖(d : F)‖) ^ e : ℝ) : ℂ) * (((‖(a' : F)‖ / ‖(d' : F)‖) ^ e : ℝ) : ℂ) =
      (((‖((a * a' : Fˣ) : F)‖ / ‖((d * d' : Fˣ) : F)‖) ^ e : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity), Units.val_mul,
      Units.val_mul, norm_mul, norm_mul]
    congr 2
    field_simp
  have hφ : φ ((a' : F) • (a : F) • x) ((a' * d')⁻¹ * ((a * d)⁻¹ * u)) =
      φ (((a * a' : Fˣ) : F) • x) ((a * a' * (d * d'))⁻¹ * u) := by
    congr 1
    · rw [smul_smul, Units.val_mul, mul_comm]
    · rw [← mul_assoc]
      congr 1
      rw [← mul_inv_rev]
      congr 1
      rw [mul_mul_mul_comm]
  have hχ : ((χ (a * a') : ℂˣ) : ℂ) = (χ a : ℂ) * (χ a' : ℂ) := by
    rw [MonoidHom.map_mul, Units.val_mul]
  simp only [borelWeil]
  rw [hφ, hχ, ← hψ, ← hnorm]
  ring

/-- **The comparison of `r_V` and `r_{V₁}` on the upper triangular group**: for a subspace `V₁` of
`V` and `x ∈ V₁`, `r_V(p) φ(x, u) = (χ_V / χ_{V₁})(a) |a / d|^(e - e₁) r_{V₁}(p) (φ|V₁)(x, u)`. -/
theorem borelWeil_restrict (ψ : AddChar F ℂ) (χ χ₁ : Fˣ →* ℂˣ) (e e₁ : ℝ) (q : V → F)
    (V₁ : Submodule F V) (a d : Fˣ) (b : F) (φ : V → Fˣ → ℂ) (x : V₁) (u : Fˣ) :
    borelWeil ψ χ e q a d b φ (x : V) u =
      ((χ a / χ₁ a : ℂˣ) : ℂ) * (((‖(a : F)‖ / ‖(d : F)‖) ^ (e - e₁) : ℝ) : ℂ) *
        borelWeil ψ χ₁ e₁ (fun y : V₁ ↦ q (y : V)) a d b (fun (y : V₁) v ↦ φ (y : V) v) x u := by
  have hpos : 0 < ‖(a : F)‖ / ‖(d : F)‖ :=
    div_pos (norm_pos_iff.2 a.ne_zero) (norm_pos_iff.2 d.ne_zero)
  have hpow : (((‖(a : F)‖ / ‖(d : F)‖) ^ e : ℝ) : ℂ) =
      (((‖(a : F)‖ / ‖(d : F)‖) ^ (e - e₁) : ℝ) : ℂ) * (((‖(a : F)‖ / ‖(d : F)‖) ^ e₁ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, sub_add_cancel]
  have hχ : (χ a : ℂ) = ((χ a / χ₁ a : ℂˣ) : ℂ) * (χ₁ a : ℂ) := by
    rw [← Units.val_mul, div_mul_cancel]
  simp only [borelWeil, Submodule.coe_smul]
  rw [hpow, hχ]
  ring

end ERH.Colmez
