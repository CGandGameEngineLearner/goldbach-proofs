import Lib.GroupScheme.Raynaud.PeriodTorsion
import Lib.GroupScheme.Raynaud.PrimeKernel

/-! # Raynaud components of the prime kernel on a marked CM group

The CM lattice computes the order of the geometric prime torsion. The scalar
isogenies construct its integral kernel, including for a nonprincipal prime.
The construction provides every augmented character basis on its coordinate
algebra with the residue action induced by the original order.
-/

noncomputable section

namespace New.Raynaud

open CategoryTheory AlgebraicGeometry IsDedekindDomain Module New New.Variety
open scoped Classical nonZeroDivisors

attribute [local instance] Ideal.Quotient.field ValuationRing.isLocalRing

variable {O E R K V : Type} [CommRing O] [IsDedekindDomain O]
  [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing R] [IsDomain R] [ValuationRing R] [CharZero R]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj O A] [IsSeparated A.hom]

/-- Geometric counting and Cartier separation determine the degree of the
constructed integral prime kernel. The scalar laws and augmented character
bases hold on its own coordinate algebra. -/
theorem exists_primeKernel_components_of_card (P : HeightOneSpectrum O) [Fintype (O ⧸ P.asIdeal)]
    (ι : O ⧸ P.asIdeal →+* IsLocalRing.ResidueField R)
    (isog : ∀ a : O, a ≠ 0 → IsIsogeny (a • 𝟙 A))
    (card : Nat.card (Submodule.torsionBySet O (specOver R K ⟶ A) P.asIdeal) = Fintype.card (O ⧸ P.asIdeal)) :
    ∃ (B : CommAlgCat R) (k : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (O ⧸ P.asIdeal) (specOver R B)),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion k.left ∧ IsAdditive k ∧
      RepresentsIdealKernel P.asIdeal k ∧ finrank R B = Fintype.card (O ⧸ P.asIdeal) ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (a : O) (x : T ⟶ specOver R B),
        (Ideal.Quotient.mk P.asIdeal a • x) ≫ k = a • (x ≫ k)) ∧
      (letI := affineBialgebra R B
       ∀ χ : MulChar (O ⧸ P.asIdeal) R,
         Nonempty (Basis Unit R ((affineVectorSpaceAction (F := O ⧸ P.asIdeal) R B).component χ))) := by
  obtain ⟨B, k, hfin, hflat, hclosed, hker⟩ := exists_primeKernel (A := A) P isog
  have hk : Mono k := CategoryTheory.Over.mono_of_mono_left k
  let := idealKernelAddObj P.asIdeal hker
  obtain ⟨module, additive, action⟩ := idealKernel_residueAction P.asIdeal hker
  let := module
  have eqv : (B →ₐ[R] K) ≃ Submodule.torsionBySet O (specOver R K ⟶ A) P.asIdeal :=
    idealKernelPointEquiv P.asIdeal hker K
  have rank : finrank R B = Fintype.card (O ⧸ P.asIdeal) := by
    calc
      _ = Nat.card (B →ₐ[R] K) :=
        finrank_eq_card_geometric_points (K := K) R (inferInstance : Mono (𝟙 (specOver R B)))
          (fun a b c ↦ ⟨a - b + c, by simp⟩)
      _ = _ := (Nat.card_congr eqv).trans card
  exact ⟨B, k, inferInstance, module, hfin, hflat, hclosed, additive, hker, rank, action,
    affine_component_basis B rank ι⟩

/-- Raynaud's condition (★★) on the finite flat kernel of a prime of the
acting order, constructed from the order isogenies and the CM period lattice.
The two fields E and K need not coincide: E acts on the uniformising vector
space, and K is the algebraically closed reading of the base scheme. -/
theorem exists_cmPrimeKernel_components (P : HeightOneSpectrum O) [Fintype (O ⧸ P.asIdeal)]
    (ι : O ⧸ P.asIdeal →+* IsLocalRing.ResidueField R)
    (isog : ∀ a : O, a ≠ 0 → IsIsogeny (a • 𝟙 A))
    (v : E →ₗ[E] V) (hv : Function.Injective v) (L : FractionalIdeal O⁰ E) (hL : L ≠ 0)
    (exp : V →ₗ[O] (specOver R K ⟶ A)) (onto : Function.Surjective exp)
    (periods : exp.ker = L.coeToSubmodule.map (v.restrictScalars O)) :
    ∃ (B : CommAlgCat R) (k : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (O ⧸ P.asIdeal) (specOver R B)),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion k.left ∧ IsAdditive k ∧
      RepresentsIdealKernel P.asIdeal k ∧ finrank R B = Fintype.card (O ⧸ P.asIdeal) ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (a : O) (x : T ⟶ specOver R B),
        (Ideal.Quotient.mk P.asIdeal a • x) ≫ k = a • (x ≫ k)) ∧
      (letI := affineBialgebra R B
       ∀ χ : MulChar (O ⧸ P.asIdeal) R,
         Nonempty (Basis Unit R ((affineVectorSpaceAction (F := O ⧸ P.asIdeal) R B).component χ))) := by
  let p := exp.comp (v.restrictScalars O)
  have hp : p.ker = L.coeToSubmodule := by
    rw [LinearMap.ker_comp, periods, Submodule.comap_map_eq_of_injective (f := v.restrictScalars O) hv]
  have tensorLine : exp.ker ≤ (v.restrictScalars O).range := by
    rw [periods]
    exact fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  let tor := periodTorsionEquiv P.asIdeal P.ne_bot L hL p hp
    (period_torsion_le_range P.asIdeal P.ne_bot v exp onto tensorLine)
  exact exists_primeKernel_components_of_card P ι isog ((Nat.card_congr tor.toEquiv).trans Nat.card_eq_fintype_card)

end New.Raynaud
