import New.Colmez.BorelWeil
import New.Colmez.WeylStandard
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# The standard function is fixed by the integral upper triangular matrices

Let `K` be a number field and `w` a finite place. On functions on `K_w^n × K_w^×` the operator
`r((a b; 0 d))` of the Weil representation (`ERH.Colmez.borelWeil`, formulas of Yuan–Zhang–Zhang
§2.1.3) for the additive character `ψ_w`, a quadratic map `q` with integral values on the
standard lattice `O_w^n`, and a character `χ` trivial on units, fixes the standard function
(`ERH.Colmez.stdFun`) when `a`, `d` are units and `b` is integral (`borelWeil_stdFun`).

With `ERH.Colmez.weylWeil_stdFun` this is the invariance of the standard function under the
generators of `GL₂(O_w)` (upper triangular integral matrices and the Weyl element) at a place
that does not divide the different and where the lattice is unimodular and `χ` unramified
(Yuan–Zhang §6.2: "`φ_w` is the standard characteristic function").

Not in this file: that these operators define a representation of `GL₂(K_w)`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*}

/-- The local additive character `ψ_w` with values in `ℂ`. -/
def localAddCharC : AddChar (LocField w) ℂ := Circle.coeHom.compAddChar (localAddChar K w)

lemma localAddCharC_apply (x : LocField w) :
    localAddCharC K w x = ((localAddChar K w x : Circle) : ℂ) := rfl

lemma localAddCharC_eq_one_of_mem {x : LocField w} (hx : x ∈ LocInt w) :
    localAddCharC K w x = 1 := by
  rw [localAddCharC_apply, localAddChar_eq_one_of_mem K w hx]
  rfl

variable {K w} in
/-- A unit of `O_w` has norm one. -/
lemma norm_eq_one_of_valued_eq_one {u : LocField w} (hu : Valued.v u = 1) : ‖u‖ = 1 := by
  rw [FinitePlace.norm_def, hu, map_one]
  rfl

/-- **The integral upper triangular matrices fix the standard function.** -/
theorem borelWeil_stdFun (χ : (LocField w)ˣ →* ℂˣ)
    (hχ : ∀ u : (LocField w)ˣ, Valued.v (u : LocField w) = 1 → χ u = 1) (e : ℝ)
    (q : (n → LocField w) → LocField w)
    (hq : ∀ x ∈ stdLattice K w n, q x ∈ LocInt w) (a d : (LocField w)ˣ)
    (ha : Valued.v (a : LocField w) = 1) (hd : Valued.v (d : LocField w) = 1) (b : LocField w)
    (hb : b ∈ LocInt w) :
    borelWeil (localAddCharC K w) χ e q a d b (stdFun K w n) = stdFun K w n := by
  classical
  funext x u
  have ha' : (a : LocField w) ∈ LocInt w := le_of_eq ha
  have hinv (c : (LocField w)ˣ) (hc : Valued.v (c : LocField w) = 1) :
      Valued.v ((c⁻¹ : (LocField w)ˣ) : LocField w) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hc, inv_one]
  -- the argument of the standard function
  have h_lat : (a : LocField w) • x ∈ stdLattice K w n ↔ x ∈ stdLattice K w n := by
    rw [mem_stdLattice, mem_stdLattice]
    constructor
    · intro h i
      have h1 : x i = ((a⁻¹ : (LocField w)ˣ) : LocField w) * ((a : LocField w) • x) i := by
        rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
      rw [h1]
      exact mul_mem (le_of_eq (hinv a ha)) (h i)
    · intro h i
      exact mul_mem ha' (h i)
  have h_u : Valued.v (((a * d)⁻¹ * u : (LocField w)ˣ) : LocField w) =
      Valued.v (u : LocField w) := by
    rw [Units.val_mul, map_mul, hinv (a * d) (by rw [Units.val_mul, map_mul, ha, hd, one_mul]),
      one_mul]
  have h_std : stdFun K w n ((a : LocField w) • x) ((a * d)⁻¹ * u) = stdFun K w n x u := by
    simp only [stdFun, h_lat, h_u]
  rw [borelWeil, h_std]
  by_cases hxu : x ∈ stdLattice K w n ∧ Valued.v (u : LocField w) = 1
  · have h_arg : b * ((d⁻¹ : (LocField w)ˣ) : LocField w) * (u : LocField w) * q x ∈ LocInt w :=
      mul_mem (mul_mem (mul_mem hb (le_of_eq (hinv d hd))) (le_of_eq hxu.2)) (hq x hxu.1)
    rw [localAddCharC_eq_one_of_mem K w h_arg, hχ a ha, norm_eq_one_of_valued_eq_one ha,
      norm_eq_one_of_valued_eq_one hd]
    simp
  · rw [stdFun, ite_eq_right hxu, mul_zero]

end ERH.Colmez
