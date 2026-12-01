import New.Congruences.FirstOrder.RitterWeissResidual
import New.Congruences.FirstOrder.RitterWeissArchTransport

/-!
# Arithmetic coefficients in the dyadic Ritter–Weiss injection

Use the class field theory action and the actual local decomposition groups.
Finite residual coefficients satisfy unit and principal-unit congruences,
and the remaining infinite places contribute their additive completions.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open GroundTheory.Global.AdeleBaseChange NumberField
open scoped NumberField.AdeleRing TensorProduct MonoidAlgebra

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]

section Residual

variable (W : Subgroup (𝔸f K)ˣ) (A : Finset (InfinitePlace K))
  (hW : ∀ (g : K ≃ₐ[F] K) x, x ∈ W → finiteTransport g x ∈ W)
  (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A)

/-- Transport both factors of the residual coefficient group at once. -/
def residualTransport (g : K ≃ₐ[F] K) : residualSource W A →* residualSource W A :=
  MonoidHom.prodMap (((finiteTransport g).comp W.subtype).codRestrict W (fun x ↦ hW g x x.property))
    (archTransport A g)

/-- Integral Galois representation on the actual residual coefficients. -/
def residualRep : Representation ℤ (K ≃ₐ[F] K) (Additive (residualSource W A)) where
  toFun g := (residualTransport W A hW g).toAdditive.toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ congrArg Additive.ofMul (Prod.ext
    (Subtype.ext (finiteTransport_one (F := F) x.toMul.1.val))
    (archTransport_one A hA x.toMul.2))
  map_mul' g h := LinearMap.ext fun x ↦ congrArg Additive.ofMul (Prod.ext
    (Subtype.ext (finiteTransport_mul g h x.toMul.1.val))
    (archTransport_mul A hA g h x.toMul.2))

variable (hc : ∀ w ∉ A, w.IsComplex)

private def residualRepresentative (x : residualSource W A) : IdeleGroup (𝓞 K) K := by
  classical
  exact MulEquiv.prodUnits.symm (MulEquiv.piUnits.symm (fun w ↦
    if h : w ∈ A then 1 else smoothingExp (hc w h) (x.2 ⟨w, h⟩)), x.1.val)

private theorem representative_mk (x : residualSource W A) :
    GroundTheory.Global.IdeleClassGroup.mk K (residualRepresentative W A hc x) = residualClassMap W A hc x := by
  classical
  apply congrArg (GroundTheory.Global.IdeleClassGroup.mk K)
  apply Units.ext
  refine Prod.ext (funext fun w ↦ ?_) rfl
  change (if h : w ∈ A then (1 : w.Completionˣ) else smoothingExp (hc w h) (x.2 ⟨w, h⟩)).val =
    ((if h : w ∈ A then (1 : residualSource W A →* w.Completionˣ) else _) x).val
  by_cases h : w ∈ A <;> simp only [h, ↓reduceDIte] <;> rfl

private theorem representative_at_mem (x : residualSource W A) {w : InfinitePlace K} (hw : w ∈ A) :
    (residualRepresentative W A hc x).val.1 w = 1 := by
  classical
  change ((if h : w ∈ A then (1 : w.Completionˣ) else smoothingExp (hc w h) (x.2 ⟨w, h⟩)) : w.Completionˣ).val = 1
  rw [dite_eq_left hw]
  rfl

private theorem representative_at_other (x : residualSource W A) {w : InfinitePlace K} (hw : w ∉ A) :
    (residualRepresentative W A hc x).val.1 w = (smoothingExp (hc w hw) (x.2 ⟨w, hw⟩)).val := by
  classical
  change ((if h : w ∈ A then (1 : w.Completionˣ) else smoothingExp (hc w h) (x.2 ⟨w, h⟩)) : w.Completionˣ).val = _
  rw [dite_eq_right hw]

include hA in
private theorem residualRepresentative_transport (g : K ≃ₐ[F] K) (x : residualSource W A) :
    residualRepresentative W A hc (residualTransport W A hW g x) = g • residualRepresentative W A hc x := by
  classical
  apply Units.ext
  apply Prod.ext
  · funext w
    let v := w.comap (g.toRingEquiv : K →+* K)
    have hb : v ∈ A ↔ w ∈ A := by
      change w.comap (g.toRingEquiv : K →+* K) ∈ A ↔ _
      rw [comap_eq_inv_smul]
      exact ⟨fun h ↦ by simpa using hA g _ h, hA g⁻¹ w⟩
    change (residualRepresentative W A hc (residualTransport W A hW g x)).val.1 w =
      (g • (residualRepresentative W A hc x).val).1 w
    rw [smul_fst]
    by_cases hw : w ∈ A
    · rw [representative_at_mem W A hc _ hw, representative_at_mem W A hc x (hb.mpr hw), map_one]
    · have hv := mt hb.mp hw
      rw [representative_at_other W A hc _ hw, representative_at_other W A hc x hv]
      have e : (archLift A x.2).1 v = (x.2 ⟨v, hv⟩).toAdd := dite_eq_right hv
      have hcoord : ((residualTransport W A hW g x).2 ⟨w, hw⟩).toAdd =
          infiniteCompletionMap g.toRingEquiv w (x.2 ⟨v, hv⟩).toAdd :=
        (smul_fst g (archLift A x.2) w).trans (congrArg (infiniteCompletionMap g.toRingEquiv w) e)
      exact (congrArg (fun y ↦ (smoothingExp (hc w hw) (Multiplicative.ofAdd y)).val) hcoord).trans
        (smoothingExp_map (hc v hv) (hc w hw) _ (continuous_infiniteTransport g w) _).symm
  · exact (congrArg Units.val (finitePart_smul g (residualRepresentative W A hc x))).symm

/-- The residual comparison intertwines the actual arithmetic actions,
including the exponential at every complex smoothing place. -/
theorem residualClass_equivariant (g : K ≃ₐ[F] K) (x : Additive (residualSource W A)) :
    (residualClassMap W A hc).toAdditive (residualRep W A hW hA g x) =
      galoisClassRep F K g ((residualClassMap W A hc).toAdditive x) := by
  apply congrArg Additive.ofMul
  change residualClassMap W A hc (residualTransport W A hW g x.toMul) =
    GroundTheory.Global.ideleClassAut F K g (residualClassMap W A hc x.toMul)
  rw [← representative_mk, ← representative_mk, residualRepresentative_transport W A hW hA hc]
  exact (GroundTheory.Global.smul_mk _ _).symm

end Residual


namespace DiscreteCoefficients

-- The topology of a coefficient module in ordinary finite-group cohomology.
scoped instance classTopology : TopologicalSpace (Additive (IdeleClassGroup (𝓞 K) K)) := ⊥
scoped instance classDiscrete : DiscreteTopology (Additive (IdeleClassGroup (𝓞 K) K)) := ⟨rfl⟩
scoped instance localTopology (w : RWPlace K) : TopologicalSpace (Additive (localFactor w)) := ⊥
scoped instance localDiscrete (w : RWPlace K) : DiscreteTopology (Additive (localFactor w)) := ⟨rfl⟩

end DiscreteCoefficients

section Localized

open scoped DiscreteCoefficients

variable [NumberField F] (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) (i₀ : B ⊕ A)

abbrev orbitLocalRep (j : exceptionalOrbits (F := F) B A) :=
  localRep (F := F) (orbitPlace B A i₀ j)

abbrev orbitEmbedding (j : exceptionalOrbits (F := F) B A) :=
  placeIntertwiner (F := F) (orbitPlace B A i₀ j)

namespace DiscreteCoefficients

scoped instance orbitFintype : Fintype (exceptionalOrbits (F := F) B A) := (Set.finite_range _).fintype
scoped instance decompositionFintype (j : exceptionalOrbits (F := F) B A) : Fintype (orbitDecomposition B A i₀ j) :=
  Fintype.ofFinite _

end DiscreteCoefficients

variable (T : Set (FinPlace K))
  (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
  (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A)
  (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
  (hcomplex : ∀ w ∉ A, w.IsComplex)

section PlaceDivisors

local notation "GalK" => K ≃ₐ[F] K
local notation "stabilizers" => orbitDecomposition (F := F) B A i₀
local notation "roster" => exceptionalCosetEquiv B A i₀ hB hA
local notation "placeRep" => fun j ↦ Representation.ofMulAction ℤ GalK (GalK ⧸ stabilizers j)

/-- Reindex the whole permutation lattice by the actual exceptional places. -/
def exceptionalDivisors : (∀ j, (placeRep j).asModule) ≃ₗ[ℤ] (B ⊕ A →₀ ℤ) :=
  (LinearEquiv.piCongrRight (fun j ↦ (placeRep j).asModuleEquiv.trans (MonoidAlgebra.coeffLinearEquiv ℤ))).trans
    ((Finsupp.sigmaFinsuppLEquivPiFinsupp ℤ).symm.trans (Finsupp.domLCongr roster))

omit [NumberField F] in
theorem exceptionalDivisors_apply (x : ∀ j, (placeRep j).asModule) (j) (v : GalK ⧸ stabilizers j) :
    exceptionalDivisors B A i₀ hB hA x (roster ⟨j, v⟩) = (MonoidAlgebra.coeffLinearEquiv ℤ (x j)) v := by
  change (fun w : Σ j, GalK ⧸ stabilizers j ↦ (MonoidAlgebra.coeffLinearEquiv ℤ (x w.1)) w.2)
    ((roster).symm (roster ⟨j,v⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem exceptionalDivisors_degree (x : ∀ j, (placeRep j).asModule) :
    (exceptionalDivisors B A i₀ hB hA x).sum (fun _ n ↦ n) =
      (Representation.trivial ℤ GalK ℤ).asModuleEquiv (totalPlaceDegree stabilizers x) := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Equiv.sum_comp roster, Fintype.sum_sigma]
  rw [totalPlaceDegree, sumLocal_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [exceptionalDivisors_apply]
  change (∑ v, (MonoidAlgebra.coeffLinearEquiv ℤ (x j)) v) =
    (MonoidAlgebra.coeffLinearEquiv ℤ (x j)).sum _
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rfl

omit [NumberField F] in
/-- In actual place coordinates the action is pullback along the inverse place permutation. -/
theorem exceptionalDivisors_translate (g : GalK) (x : ∀ j, (placeRep j).asModule) (j) (v : GalK ⧸ stabilizers j) :
    exceptionalDivisors B A i₀ hB hA (MonoidAlgebra.of ℤ GalK g • x) (roster ⟨j, v⟩) =
      exceptionalDivisors B A i₀ hB hA x (roster ⟨j, g⁻¹ • v⟩) := by
  rw [exceptionalDivisors_apply, exceptionalDivisors_apply]
  change ((placeRep j).asModuleEquiv (MonoidAlgebra.of ℤ GalK g • x j)).coeff v = _
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  exact Representation.coeff_ofMulAction g (x j) v

/-- The degree-zero quotient in the comparison sequence has the exceptional
divisors of degree zero as its underlying integral lattice. -/
def exceptionalDegreeZeroEquiv :
    LinearMap.ker (totalPlaceDegree stabilizers) ≃ₗ[ℤ]
      LinearMap.ker (Finsupp.lsum ℤ (fun _ : B ⊕ A ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) := by
  let e := exceptionalDivisors B A i₀ hB hA
  apply e.ofSubmodules ((LinearMap.ker (totalPlaceDegree stabilizers)).restrictScalars ℤ) _
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (e x).sum (fun _ n ↦ n) = 0
    change totalPlaceDegree stabilizers x = 0 at hx
    rw [exceptionalDivisors_degree, hx, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change totalPlaceDegree stabilizers (e.symm y) = 0
    apply (Representation.trivial ℤ GalK ℤ).asModuleEquiv.injective
    rw [← exceptionalDivisors_degree, map_zero]
    change (e (e.symm y)).sum _ = _
    rwa [e.apply_symm_apply]

end PlaceDivisors

include hB hT in
omit [NumberField F] in
theorem nativeResidual_stable (g : K ≃ₐ[F] K) (x : (𝔸f K)ˣ)
    (hx : x ∈ residualUnits B (rayIdeleSubgroup K B T)) :
    finiteTransport g x ∈ residualUnits B (rayIdeleSubgroup K B T) := by
  rw [← finiteRayConditions_eq] at hx ⊢
  exact finiteTransport_mem_residual B T hB hT g hx

/-- Residual comparison for the native localized ray modulus. -/
abbrev localizedResidualCoefficient :=
  residualCoefficient (galoisClassRep F K) (residualUnits B (rayIdeleSubgroup K B T)) A hcomplex
    (residualRep _ _ (nativeResidual_stable B T hB hT) hA)
    (residualClass_equivariant _ _ (nativeResidual_stable B T hB hT) hA hcomplex)

section PlaceTerm

variable (z : New.Z2 (galoisClassRep F K)) (p : ∀ j, New.Z2 (orbitLocalRep (F := F) B A i₀ j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (orbitDecomposition B A i₀ j)) (orbitEmbedding B A i₀ j))

/-- The quotient map from the localized arithmetic cone onto the
degree-zero divisors on the actual exceptional places. -/
def arithmeticPlaceProjection :
    let D := orbitDecomposition (F := F) B A i₀
    let emb := orbitEmbedding (F := F) B A i₀
    let u := localizedResidualCoefficient B A T hB hA hT hcomplex
    AssembledModule z D p emb h u →ₗ[ℤ]
      LinearMap.ker (Finsupp.lsum ℤ (fun _ : B ⊕ A ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) :=
  (exceptionalDegreeZeroEquiv B A i₀ hB hA).toLinearMap ∘ₗ
    (degreeZeroProjection z _ p _ h (localizedResidualCoefficient B A T hB hA hT hcomplex)).restrictScalars ℤ

theorem arithmeticPlaceProjection_surjective :
    Function.Surjective (arithmeticPlaceProjection B A i₀ T hB hA hT hcomplex z p h) :=
  (exceptionalDegreeZeroEquiv B A i₀ hB hA).surjective.comp (degreeZeroProjection_surjective z _ p _ h _)

theorem arithmeticPlaceProjection_exact :
    let D := orbitDecomposition (F := F) B A i₀
    let emb := orbitEmbedding (F := F) B A i₀
    let u := localizedResidualCoefficient B A T hB hA hT hcomplex
    Function.Exact (rayClassInjection z D p emb h u)
      (arithmeticPlaceProjection B A i₀ T hB hA hT hcomplex z p h) := by
  intro D emb u x
  exact (exceptionalDegreeZeroEquiv B A i₀ hB hA).map_eq_zero_iff.trans
    (rayClassInjection_exact z D p emb h u x)

end PlaceTerm

/-- The localized arithmetic injection of DKSW (65) and Proposition 4.7.
Only fundamental-class representatives and their cohomological compatibility
are needed beyond the place sets and the involution fixing the designated place. -/
theorem exists_localized_ray_minus_injection (hBT : Disjoint (B : Set (FinPlace K)) T)
    (c : K ≃ₐ[F] K) (hcsq : c*c = 1) (hcw : c • indexedPlace B A i₀ = indexedPlace B A i₀)
    (z : New.Z2 (galoisClassRep F K)) (p : ∀ j, New.Z2 (orbitLocalRep (F := F) B A i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (orbitDecomposition B A i₀ j)) (orbitEmbedding B A i₀ j)) :
    let ρ := galoisClassRep F K
    let V := rayIdeleSubgroup K B T
    let S := orbitDecomposition (F := F) B A i₀
    let emb := orbitEmbedding (F := F) B A i₀
    let u := localizedResidualCoefficient B A T hB hA hT hcomplex
    let N := AssembledModule z S p emb h u
    ∃ f : (ℤ_[2] ⊗[ℤ] (Additive (IdeleRayClassGroup K B T) ⧸ rayNorm ρ V c)) →ₗ[ℤ_[2]]
        (ℤ_[2] ⊗[ℤ] (N ⧸ normImage c N)),
      Function.Injective f ∧ ∀ (n : ℤ_[2]) (x : ρ.asModule), f (n ⊗ₜ[ℤ]
        Submodule.Quotient.mk ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x))) =
        n ⊗ₜ[ℤ] Submodule.Quotient.mk (rayClassInjection z S p emb h u (Submodule.Quotient.mk x)) := by
  apply exists_dyadic_idelic_minus_injection (K := K) (ρ := galoisClassRep F K)
    (orbitDecomposition B A i₀) (orbitEmbedding B A i₀) B A (rayIdeleSubgroup K B T)
    (fun w hw _ ⟨x, hx⟩ ↦ hx ▸ locIdele_mem_rayIdeleSubgroup_of_mem_left hBT hw _)
    (translatedPlace B A i₀ hB hA) (translatedPlace_cover B A i₀ hB hA) (exceptional_local_range B A i₀ hB hA)
    z p h hcomplex _ (residualClass_equivariant _ _ _ _ _) c hcsq (j₀ := orbitOf B A i₀)
  change c • indexedPlace B A (chosenPlace B A i₀ (orbitOf (F := F) B A i₀)) =
    indexedPlace B A (chosenPlace B A i₀ (orbitOf (F := F) B A i₀))
  rw [chosenPlace_orbitOf]
  exact hcw

end Localized
end New.OddPart.RitterWeiss.Tate
