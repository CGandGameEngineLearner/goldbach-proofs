import Mathlib.RingTheory.PicardGroup
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import New.Derivatives.Field.HalfIdeal

/-!
# The commutant on the marked CM ideal after scalar extension

For the half-ideal of the theta dictionary, the integral period module is an
invertible module over the full ring of integers. Base change gives its
finite-level and ℓ-adic commutants without choosing a principal generator.
This is the period-lattice calculation in Milne, *Complex Multiplication*,
II.7.3–7.4, used in the potential good reduction argument of II.7.12.
-/

noncomputable section

namespace ERH.CMReduction

open NumberField TensorProduct Module
open scoped nonZeroDivisors TensorProduct

variable {E : Type} [Field E]
variable (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (S : Type) [CommRing S]

/-- Coefficients of the period module after completion or reduction. -/
abbrev coeff := (𝓞 E) ⊗[ℤ] S

/-- Scalar extension of the specified period ideal. -/
abbrev periods := (coeff (E := E) S) ⊗[𝓞 E] I

private theorem invertibleIdeal : Module.Invertible (𝓞 E) I :=
  inferInstanceAs (Module.Invertible (𝓞 E)
    (Units.map (FractionalIdeal.coeSubmoduleHom (𝓞 E)⁰ E).toMonoidHom I))

/-- This module is the ordinary tensor product of the integral Betti lattice
with the coefficient ring. The displayed map preserves the actual generators. -/
def periodsEquiv : periods I S ≃ₗ[ℤ] I ⊗[ℤ] S :=
  ((TensorProduct.comm (𝓞 E) _ _).restrictScalars ℤ) ≪≫ₗ
    ((AlgebraTensorModule.cancelBaseChange ℤ (𝓞 E) (𝓞 E) I S).restrictScalars ℤ)

@[simp] theorem periodsEquiv_tmul (a : 𝓞 E) (s : S) (x : (I : Submodule (𝓞 E) E)) :
    periodsEquiv I S ((a ⊗ₜ[ℤ] s) ⊗ₜ[𝓞 E] x) = (a • x) ⊗ₜ[ℤ] s := rfl

/-- An additive operator on the base-changed ideal commuting with both the
original integers of the CM field and the coefficients is multiplication
by a unique element of the base-changed order. -/
theorem existsUnique_integralMultiplier (f : periods I S →+ periods I S)
    (hE : ∀ (a : 𝓞 E) x, f ((a ⊗ₜ[ℤ] (1 : S)) • x) = (a ⊗ₜ[ℤ] (1 : S)) • f x)
    (hS : ∀ (b : S) x, f (((1 : 𝓞 E) ⊗ₜ[ℤ] b) • x) = ((1 : 𝓞 E) ⊗ₜ[ℤ] b) • f x) :
    ∃! c : coeff (E := E) S, ∀ x, f x = c • x := by
  let A := coeff (E := E) S
  let := invertibleIdeal I
  let F : End A (periods I S) := {
    toAddHom := f
    map_smul' := fun c x ↦ by
      change f (c • x) = c • f x
      induction c using TensorProduct.inductionOn with
      | add y z hy hz => simp only [add_smul, map_add, hy, hz]
      | tmul a b =>
        have eqn : a ⊗ₜ[ℤ] b = (a ⊗ₜ[ℤ] (1 : S)) * ((1 : 𝓞 E) ⊗ₜ[ℤ] b) := by simp
        rw [eqn, mul_smul, hE, hS, mul_smul] }
  have bij := Module.Invertible.toModuleEnd_bijective A (periods I S)
  obtain ⟨c,hc⟩ := bij.surjective F
  refine ⟨c,fun x ↦ (LinearMap.congr_fun hc x).symm,fun d hd ↦ bij.injective ?_⟩
  rw [hc]
  exact LinearMap.ext fun x ↦ (hd x).symm

/-- The native half-ideal for this stage, as a unit of the fractional ideal
monoid. In particular no choice of a new period lattice is made locally. -/
def markedIdeal {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : New.Parameters k) (s : ℕ) :
    (FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))ˣ :=
  (Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr (P.halfIdealDenom_ne_bot (s := s))))⁻¹

theorem mem_markedIdeal {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : New.Parameters k)
    (s : ℕ) (x : P.E s) :
    x ∈ (markedIdeal P s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) ↔
      (fun _ : Unit ↦ x) ∈ New.idealLattice (P.E s) Unit :=
  (P.mem_idealLattice_iff_mem_halfIdeal (s := s) x).symm

end ERH.CMReduction
