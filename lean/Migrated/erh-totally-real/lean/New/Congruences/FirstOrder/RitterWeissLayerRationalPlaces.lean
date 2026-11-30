import New.Congruences.FirstOrder.RitterWeissRealCharacter
import New.Congruences.FirstOrder.RitterWeissLayerRoster
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # The rational place quotient of the arithmetic Ritter–Weiss module

The projection to the degree-zero place module has finite idèlic ray kernel.
Extending to a rational coefficient algebra makes that same projection invertible.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing
private def baseChangeEquivOfFiniteLeft {R X Y Z : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [Finite X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (A : Type) [CommRing A] [Algebra R A] [Algebra ℚ A]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (he : Function.Exact f g) (hs : Function.Surjective g) :
    (A ⊗[R] Y) ≃ₗ[A] (A ⊗[R] Z) := by
  let n := Nat.card X
  have hn : IsUnit (n : A) := by
    have hq : IsUnit (n : ℚ) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
    simpa only [map_natCast] using hq.map (algebraMap ℚ A)
  have hz (x : A ⊗[R] X) : x = 0 := by
    apply hn.smul_eq_zero.mp
    rw [Nat.cast_smul_eq_nsmul]
    induction x with
    | tmul a x =>
      calc
        n • (a ⊗ₜ[R] x) = a ⊗ₜ[R] (n • x) := (map_nsmul (TensorProduct.mk R A X a) n x).symm
        _ = 0 := by rw [show n • x = 0 from card_nsmul_eq_zero', TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  refine LinearEquiv.ofBijective (g.baseChange A) ⟨(injective_iff_map_eq_zero _).mpr ?_, lTensor_surjective A hs⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (lTensor_exact A he hs x).mp hx
  rw [hz y, map_zero]

/-- Projecting along a finite equivariant kernel preserves the real character. -/
theorem realCharacter_of_finite_left {G X Y Z : Type} [Group G]
    [AddCommGroup X] [Module ℤ[G] X] [Finite X] [AddCommGroup Y] [Module ℤ[G] Y]
    [AddCommGroup Z] [Module ℤ[G] Z] (f : X →ₗ[ℤ[G]] Y) (g : Y →ₗ[ℤ[G]] Z)
    (he : Function.Exact f g) (hs : Function.Surjective g) : SameRealCharacter G Y Z := by
  let e := baseChangeEquivOfFiniteLeft ℝ (f.restrictScalars ℤ) (g.restrictScalars ℤ) he hs
  refine ⟨e, fun a ↦ LinearMap.ext fun x ↦ ?_⟩
  change e (realAction (M := Y) a x) = realAction (M := Z) a (e x)
  induction x with
  | tmul t x =>
    change t ⊗ₜ[ℤ] g ((MonoidAlgebra.of ℤ G a) • x) = t ⊗ₜ[ℤ] ((MonoidAlgebra.of ℤ G a) • g x)
    rw [g.map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime
local notation "realBase" => maximalRealSubfield E
attribute [local instance] layerRosterBaseAlgebra
variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

variable (z : New.Z2 (galoisClassRep (maximalRealSubfield E) (layerField 2 E b)))
  (p : ∀ j, New.Z2 (layerExceptionalCoefficient (E := E) b j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (layerExceptionalStabilizer (E := E) b j))
    (layerExceptionalEmbedding (E := E) b j))

local notation "sq(" q ")" => localGlobalSquare z S p emb h (layerResidualCoefficient (E := E) b q)
local notation "word(" θ ")" => (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)

attribute [local instance] layerRosterCommGroup
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule

private theorem finiteLayerClassTerm (q : FinPlace (maximalRealSubfield E))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) :
    Finite ((galoisClassRep realBase H).asModule ⧸
      (range (layerResidualCoefficient (E := E) b q) ⊔ ⨆ j, range (inducedCoefficient S emb j))) := by
  let T := layerPlacesAbove 2 E b q
  have hdis : Disjoint (dyadic : Set (FinPlace H)) T := by
    rw [dyadicPlaces_coe]
    exact disjoint_placesDividing_layerPlacesAbove (ℓ := 2) (E := E) hq
  let e := arithmeticClassRayEquiv T dyadic arch i₀ (dyadicPlaces_stable (E := E) b)
    (fun _ _ _ ↦ Finset.mem_univ _) (layerSmoothing_stable (E := E) b q)
    (fun v hv ↦ (hv (Finset.mem_univ _)).elim) hdis
  let := finite_ideleRayClassGroup (K := H) («S» := dyadic) (finite_layerPlacesAbove (ℓ := 2) (E := E) b q)
  exact Finite.of_equiv (IdeleRayClassGroup H dyadic T) e.toEquiv.symm

/-- The integral cone is finitely generated, by the finite ray class kernel
and the finitely generated lattice of exceptional place divisors. -/
theorem finite_layer_nabla (q : FinPlace (maximalRealSubfield E))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) : Module.Finite ℤ (Nabla (sq(q))) := by
  let := finiteLayerClassTerm (E := E) b q hq
  let e := exceptionalDegreeZeroEquiv (F := realBase) dyadic arch i₀
    (dyadicPlaces_stable (E := E) b) (fun _ _ _ ↦ Finset.mem_univ _)
  have : Module.Finite ℤ (ker (totalPlaceDegree S)) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let f := rayClassInjection z S p emb h (layerResidualCoefficient (E := E) b q)
  let g := degreeZeroProjection z S p emb h (layerResidualCoefficient (E := E) b q)
  exact Module.Finite.of_exact (f := f.restrictScalars ℤ) (g := g.restrictScalars ℤ)
    (rayClassInjection_exact z S p emb h _) (degreeZeroProjection_surjective z S p emb h _)

/-- In particular the rational representation of the actual cone is the
degree-zero exceptional place representation, over the group algebra
or any further rational coefficient algebra. -/
def layerRationalPlaceEquiv (q : FinPlace (maximalRealSubfield E))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    (A : Type) [CommRing A] [Algebra ℤ[G] A] [Algebra ℚ A] :
    (A ⊗[ℤ[G]] Nabla (sq(q))) ≃ₗ[A] (A ⊗[ℤ[G]] ker (totalPlaceDegree S)) := by
  haveI := finiteLayerClassTerm (E := E) b q hq
  exact baseChangeEquivOfFiniteLeft A (rayClassInjection z S p emb h _) (degreeZeroProjection z S p emb h _)
    (rayClassInjection_exact z S p emb h _) (degreeZeroProjection_surjective z S p emb h _)

/-- The underlying real representation uses extension over the integers,
retaining every group action. This is the place side of the Herbrand comparison. -/
def layerRealPlaceEquiv (q : FinPlace (maximalRealSubfield E))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) :
    (ℝ ⊗[ℤ] Nabla (sq(q))) ≃ₗ[ℝ] (ℝ ⊗[ℤ] ker (totalPlaceDegree S)) := by
  haveI := finiteLayerClassTerm (E := E) b q hq
  let f := rayClassInjection z S p emb h (layerResidualCoefficient (E := E) b q)
  let g := degreeZeroProjection z S p emb h (layerResidualCoefficient (E := E) b q)
  exact baseChangeEquivOfFiniteLeft ℝ (f.restrictScalars ℤ) (g.restrictScalars ℤ)
    (rayClassInjection_exact z S p emb h _) (degreeZeroProjection_surjective z S p emb h _)

/-- On pure tensors the real isomorphism is precisely the place projection,
so its extension retains the native action of the layer Galois group. -/
theorem layerRealPlaceEquiv_tmul (q : FinPlace (maximalRealSubfield E))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (a : ℝ) (x : Nabla (sq(q))) :
    layerRealPlaceEquiv (E := E) b z p h q hq (a ⊗ₜ[ℤ] x) =
      a ⊗ₜ[ℤ] degreeZeroProjection z S p emb h (layerResidualCoefficient (E := E) b q) x := rfl

/-- Equivariance on every real tensor for the action by an integral group-ring element. -/
theorem layerRealPlaceEquiv_smul (q : FinPlace (maximalRealSubfield E))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (r : ℤ[G]) (x : ℝ ⊗[ℤ] Nabla (sq(q))) :
    layerRealPlaceEquiv (E := E) b z p h q hq
        ((Algebra.lsmul ℤ ℤ (Nabla (sq(q))) r).baseChange ℝ x) =
      ((Algebra.lsmul ℤ ℤ (ker (totalPlaceDegree S)) r).baseChange ℝ)
        (layerRealPlaceEquiv (E := E) b z p h q hq x) := by
  induction x with
  | tmul a x => simp only [baseChange_tmul, layerRealPlaceEquiv_tmul, Algebra.lsmul_apply, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]


/-- The place projection gives the real character of the arithmetic cone. -/
theorem layerNabla_place_character (q : FinPlace (maximalRealSubfield E))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) :
    SameRealCharacter G (Nabla (sq(q))) (ker (totalPlaceDegree S)) :=
  ⟨layerRealPlaceEquiv (E := E) b z p h q hq, fun g ↦ LinearMap.ext
    (layerRealPlaceEquiv_smul (E := E) b z p h q hq (MonoidAlgebra.of ℤ G g))⟩

end New.OddPart.RitterWeiss.Tate
