import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Green_Amb
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/- Ported signature-only from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Upstream unheld modules: Green/Galois.lean, Green/Number.lean, Twist/Fixer.lean, Twist/Hull.lean.
   Modified: signature definitions and ambient NumberField/IsGalois instances only; theorems omitted for crowdsourcing. -/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open IntermediateField Polynomial

/-- Fixed subfield of a set of ambient complex field automorphisms. -/
def invariants (s : Set AutC) : Amb :=
  { carrier := {x | ∀ g ∈ s, g x = x}
    zero_mem' := fun _ _ => map_zero _
    one_mem' := fun _ _ => map_one _, add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg]
    mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg]
    inv_mem' := fun _ hx g hg => by rw [map_inv₀, hx g hg]
    algebraMap_mem' := fun _ _ _ => by simp }

instance instNumberFieldAmbBot : NumberField (⊥ : Amb) :=
  NumberField.of_module_finite ℚ _

instance instNumberFieldAmbSup {K L : Amb} [NumberField K] [NumberField L] :
    NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

instance instNumberFieldAmbMap {K : Amb} [NumberField K] (f : ℂ →ₐ[ℚ] ℂ) :
    NumberField (K.map f) :=
  NumberField.of_module_finite ℚ _

instance instNumberFieldAmbISup {ι : Type*} [Finite ι] (K : ι → Amb)
    [∀ i, NumberField (K i)] : NumberField ↥(⨆ i, K i) :=
  NumberField.of_module_finite ℚ _

/-- Fixing subgroup of an ambient subfield inside AutC. -/
def fixer (K : Amb) : Subgroup AutC where
  carrier := {g | Fixes g K}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun hg hh x hx => (congrArg _ (hh x hx)).trans (hg x hx)
  inv_mem' := fun {g} hg x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

/-- Restriction of an ambient complex automorphism to a subfield K. -/
def embC (K : Amb) (g : AutC) : K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val

/-- Monic polynomial over C with given finite set of simple roots. -/
def rootsPoly (S : Finset ℂ) : ℂ[X] :=
  ∏ x ∈ S, (X - C x)

/-- Normal closure of an ambient subfield inside C. -/
def hull (K : Amb) : Amb := normalClosure ℚ K ℂ

instance instNumberFieldHull (K : Amb) [NumberField K] : NumberField (hull K) := by
  unfold hull
  exact NumberField.of_module_finite ℚ _

instance instIsGaloisHull (K : Amb) [NumberField K] : IsGalois ℚ (hull K) := by
  have hn : IsNormalClosure ℚ K (hull K) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ => IsAlgClosed.splits _
  have : Normal ℚ (hull K) := hn.normal
  exact .mk

end OAI.NumberTheory.ShaFiniteness
