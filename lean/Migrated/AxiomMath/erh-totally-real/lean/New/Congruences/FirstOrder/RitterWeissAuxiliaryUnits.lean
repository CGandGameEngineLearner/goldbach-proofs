import New.Congruences.FirstOrder.RitterWeissArithmetic

/-!
# The integral local units in an auxiliary Tate resolution

At a finite place outside the exceptional set and the smoothing modulus,
the preimage of the residual finite idèles under the single-place inclusion
is exactly the units of valuation one. This identifies the local term in
the auxiliary pushout before applying class field theory.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped NumberField.AdeleRing MonoidAlgebra

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]
local notation "G" => K ≃ₐ[F] K

variable (w : FinPlace K) (W : Subgroup (𝔸f K)ˣ) (A : Finset (InfinitePlace K))
  (hW : ∀ (g : K ≃ₐ[F] K) (x : (𝔸f K)ˣ), x ∈ W → finiteTransport g x ∈ W)
  (hA : ∀ (g : K ≃ₐ[F] K) (v : InfinitePlace K), v ∈ A → g • v ∈ A)

local notation "D" => MulAction.stabilizer G (Sum.inl w : RWPlace K)

/-- The finite completion elements which give residual idèles when
placed in the w-coordinate. -/
abbrev auxiliaryUnitsAt := W.comap (locIdele w)

/-- Off both marked sets the condition is precisely that of an integral unit. -/
theorem mem_auxiliaryUnitsAt_ray {B : Finset (FinPlace K)} {T : Set (FinPlace K)}
    (hwB : w ∉ B) (hwT : w ∉ T) (x : (LocField w)ˣ) :
    x ∈ auxiliaryUnitsAt w (residualUnits B (rayIdeleSubgroup K B T)) ↔ Valued.v x.val = 1 := by
  constructor
  · intro hx
    have h := hx.1.2 w (fun h ↦ h.elim hwB hwT)
    rwa [locIdele_apply_self] at h
  · intro hx
    refine ⟨locIdele_mem_rayIdeleSubgroup_of_notMem hwT hx, Subgroup.mem_iInf.mpr fun v ↦ ?_⟩
    apply Units.ext
    have hne : v.val ≠ w := fun he ↦ hwB (he ▸ v.property)
    exact locIdele_apply_of_ne hne x

private theorem locIdele_conjugateUnit (g : D) (x : (LocField w)ˣ) :
    locIdele w (conjugateUnit g.val (.inl w) (.inl w) x) = finiteTransport g.val (locIdele w x) := by
  have h := congrArg (finitePart K) (placeIdele_conjugateUnit (K := K) g.val (w := .inl w) (v := .inl w) g.property x)
  exact h.trans (finitePart_smul g.val (placeIdele (.inl w) x))

include hW in
private theorem unitConjugation_mem (g : D) (x : auxiliaryUnitsAt w W) :
    locIdele w (conjugateUnit g.val (.inl w) (.inl w) x.val) ∈ W :=
  Eq.mpr (congrArg (fun y : (𝔸f K)ˣ ↦ y ∈ W) (locIdele_conjugateUnit (F := F) w g x.val))
    (hW g.val (locIdele w x.val) x.property)

private def unitConjugation (g : D) : auxiliaryUnitsAt w W →* auxiliaryUnitsAt w W :=
  ((conjugateUnit g.val (.inl w) (.inl w)).comp (auxiliaryUnitsAt w W).subtype).codRestrict
    (auxiliaryUnitsAt w W) (unitConjugation_mem (F := F) w W hW g)

/-- The decomposition group acts on the integral units by its original
action on the local multiplicative group. -/
def auxiliaryUnitRep : Representation ℤ D (Additive (auxiliaryUnitsAt w W)) where
  toFun g := (unitConjugation (F := F) w W hW g).toAdditive.toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    exact congrArg Additive.toMul (LinearMap.congr_fun (localRep (K := K) (F := F) (.inl w)).map_one
      (Additive.ofMul x.toMul.val))
  map_mul' g k := LinearMap.ext fun x ↦ by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    exact congrArg Additive.toMul (LinearMap.congr_fun ((localRep (K := K) (F := F) (.inl w)).map_mul g k)
      (Additive.ofMul x.toMul.val))

/-- The equivariant inclusion in the multiplicative coefficient term. -/
def auxiliaryUnitInclusion : (auxiliaryUnitRep (F := F) w W hW).IntertwiningMap (localRep (K := K) (F := F) (.inl w)) :=
  ⟨(auxiliaryUnitsAt w W).subtype.toAdditive.toIntLinearMap, fun _ ↦ rfl⟩

private def unitResidualHom : auxiliaryUnitsAt w W →* residualSource W A :=
  (((locIdele w).comp (auxiliaryUnitsAt w W).subtype).codRestrict W fun x ↦ x.property).prod 1

/-- The equivariant inclusion of the same units in the residual finite
idèles. The archimedean logarithms all have coordinate zero. -/
def auxiliaryUnitResidual : (auxiliaryUnitRep (F := F) w W hW).IntertwiningMap
    ((residualRep (F := F) W A hW hA).comp (D).subtype) :=
  ⟨(unitResidualHom w W A).toAdditive.toIntLinearMap, fun g ↦ LinearMap.ext fun x ↦ by
    apply congrArg Additive.ofMul
    apply Prod.ext
    · exact Subtype.ext (locIdele_conjugateUnit (F := F) w g x.toMul.val)
    · exact (map_one (archTransport A g.val)).symm⟩

/-- Both unit maps give the same idèle class, including the infinite
components of the residual map. -/
theorem auxiliaryUnitResidual_class (hc : ∀ v ∉ A, v.IsComplex)
    (x : Additive (auxiliaryUnitsAt w W)) :
    (residualClassMap W A hc).toAdditive (auxiliaryUnitResidual (F := F) w W A hW hA x) =
      placeIntertwiner (F := F) (K := K) (.inl w) (auxiliaryUnitInclusion (F := F) w W hW x) := by
  classical
  apply congrArg Additive.ofMul
  apply congrArg (GroundTheory.Global.IdeleClassGroup.mk K)
  apply Units.ext
  refine Prod.ext (funext fun v ↦ ?_) rfl
  change ((if hv : v ∈ A then (1 : residualSource W A →* v.Completionˣ) else
    (smoothingExp (hc v hv)).comp _) (unitResidualHom w W A x.toMul)).val = 1
  by_cases hv : v ∈ A
  · rw [dite_eq_left hv]
    rfl
  · rw [dite_eq_right hv]
    exact congrArg Units.val (map_one (smoothingExp (hc v hv)))

section InducedDiagram

open CategoryTheory

private theorem inducedTate_submodule {Γ : Type} [Group Γ] [Fintype Γ] [TopologicalSpace Γ]
    (S : Subgroup Γ) [Fintype S] {C L : Type} [AddCommGroup C] [AddCommGroup L]
    [TopologicalSpace C] [DiscreteTopology C] [TopologicalSpace L] [DiscreteTopology L]
    {ρ : Representation ℤ Γ C} {τ : Representation ℤ S L} (t : New.Z2 τ) (z : New.Z2 ρ)
    (v : τ.IntertwiningMap (ρ.comp S.subtype)) (ht : CompatibleClasses t z (subgroupIncl S) v)
    {T : Rep ℤ S} {R : Rep ℤ Γ} (i : T ⟶ Rep.of τ) (j : T ⟶ Rep.res S.subtype R)
    (u : R ⟶ Rep.of ρ) (hu : ∀ x : T, v (i.hom x) = u.hom (j.hom x))
    (x : (Rep.ind S.subtype T).ρ.asModule) :
    (inducedTateSquare t z (subgroupIncl S) v ht).v (inducedMap S (i ≫ Rep.ofHom (inclusion t)) x) =
    ((globalCoefficientEquiv z) (groupLinear u
      (groupLinear (((Rep.indResAdjunction ℤ S.subtype).homEquiv T R).symm j) x))).val := by
  let c := (exists_comparison_cochain t z (subgroupIncl S) v ht).choose
  have h := (exists_comparison_cochain t z (subgroupIncl S) v ht).choose_spec.2
  let l := i ≫ Rep.ofHom (inclusion t)
  let b : Rep.of (action t) ⟶ Rep.res S.subtype (Rep.of (action z)) :=
    Rep.ofHom (comparison S.subtype t z v c h)
  let k := u ≫ Rep.ofHom (inclusion z)
  have hc : l ≫ b = j ≫ (Rep.resFunctor S.subtype).map k := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    exact (comparison_inclusion S.subtype t z v c h _).trans (congrArg (inclusion z) (hu y))
  have he := (Rep.indResAdjunction ℤ S.subtype).homEquiv_naturality_right_square l b j k hc
  exact congrArg (fun m : Rep.ind S.subtype T ⟶ Rep.of (action z) ↦ groupLinear m x) he

end InducedDiagram

section Induce


open CategoryTheory
open scoped DiscreteCoefficients

variable [NumberField F]
private local instance : Fintype (D) := Fintype.ofFinite _
variable (t : New.Z2 (localRep (K := K) (F := F) (Sum.inl w)))

/-- Include the auxiliary integral units into the coefficient of their local Tate extension. -/
abbrev auxiliaryUnitTateHom :=
  Rep.ofHom (auxiliaryUnitInclusion (F := F) w W hW) ≫ Rep.ofHom (inclusion t)

/-- The induced integral units inside the actual upper Tate module. -/
abbrev inducedUnitInclusion := inducedMap (D) (auxiliaryUnitTateHom (F := F) w W hW t)

theorem inducedUnitInclusion_injective :
    Function.Injective (inducedUnitInclusion (F := F) w W hW t) := by
  let j := auxiliaryUnitTateHom (F := F) w W hW t
  have hj : Mono j := (Rep.mono_iff_injective j).2 <| by
    intro x y h
    apply congrArg Additive.ofMul
    exact Subtype.ext (congrArg Additive.toMul (inclusion_injective t h))
  exact (Rep.mono_iff_injective ((Rep.indFunctor ℤ (D).subtype).map j)).1 inferInstance

/-- Integral auxiliary units, summed over the cosets of their decomposition
group, in the old residual idèlic term. -/
def inducedUnitResidual :=
  groupLinear (((Rep.indResAdjunction ℤ (D).subtype).homEquiv
    (Rep.of (auxiliaryUnitRep (F := F) w W hW)) (Rep.of (residualRep (F := F) W A hW hA))).symm
    (Rep.ofHom (auxiliaryUnitResidual (F := F) w W A hW hA)))

variable (hc : ∀ v ∉ A, v.IsComplex)
  (z : New.Z2 (galoisClassRep F K))
  (ht : CompatibleClasses t z (subgroupIncl (MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl w : RWPlace K)))
    (placeIntertwiner (K := K) (F := F) (Sum.inl w)))

/-- The arithmetic upper comparison and the residual class map agree on
the induced units used to glue the two local complexes. -/
theorem inducedUnit_comparison (x : (Rep.ind (D).subtype (Rep.of (auxiliaryUnitRep (F := F) w W hW))).ρ.asModule) :
    (inducedTateSquare t z (subgroupIncl (D)) (placeIntertwiner (K := K) (F := F) (.inl w)) ht).v
      (inducedUnitInclusion (F := F) w W hW t x) =
    ((globalCoefficientEquiv z) (residualCoefficient (galoisClassRep F K) W A hc (residualRep W A hW hA)
      (residualClass_equivariant W A hW hA hc) (inducedUnitResidual (F := F) w W A hW hA x))).val := by
  let rc : (residualRep (F := F) W A hW hA).IntertwiningMap (galoisClassRep F K) :=
    ⟨(residualClassMap W A hc).toAdditive.toIntLinearMap,
      fun g ↦ LinearMap.ext (residualClass_equivariant W A hW hA hc g)⟩
  exact inducedTate_submodule (D) t z (placeIntertwiner (K := K) (F := F) (.inl w)) ht
    (T := Rep.of (auxiliaryUnitRep (F := F) w W hW)) (R := Rep.of (residualRep (F := F) W A hW hA))
    (Rep.ofHom (auxiliaryUnitInclusion (F := F) w W hW))
    (Rep.ofHom (auxiliaryUnitResidual (F := F) w W A hW hA)) (Rep.ofHom rc)
    (fun u ↦ (auxiliaryUnitResidual_class (F := F) w W A hW hA hc u).symm) x

end Induce
end New.OddPart.RitterWeiss.Tate

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped NumberField.AdeleRing MonoidAlgebra DiscreteCoefficients

section Roster

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
local notation "G" => K ≃ₐ[F] K
variable {I : Type} (w : I → FinPlace K) (W : Subgroup (𝔸f K)ˣ)
  (hW : ∀ (g : K ≃ₐ[F] K) (x : (𝔸f K)ˣ), x ∈ W → finiteTransport g x ∈ W)
  (A : Finset (InfinitePlace K)) (hA : ∀ (g : K ≃ₐ[F] K) (v : InfinitePlace K), v ∈ A → g • v ∈ A)
private abbrev rosterStabilizer (j : I) := MulAction.stabilizer G (Sum.inl (w j) : RWPlace K)
private local instance (j : I) : Fintype (rosterStabilizer (F := F) w j) := Fintype.ofFinite _
variable (f : ∀ j : I, New.Z2 (localRep (K := K) (F := F) (.inl (w j))))

/-- The induced stabilizer module of residual units at a roster entry. -/
abbrev rosterUnit (j : I) :=
  (Rep.ind (rosterStabilizer (F := F) w j).subtype (Rep.of (auxiliaryUnitRep (F := F) (w j) W hW))).ρ.asModule
/-- The integral induced local Tate module at a roster entry. -/
abbrev rosterTate (j : I) := (Rep.ind (rosterStabilizer (F := F) w j).subtype (Rep.of (action (f j)))).ρ.asModule
private local instance : ∀ j : I, AddCommGroup (rosterUnit (F := F) w W hW j) := fun _ ↦ inferInstance
private local instance : ∀ j : I, Module ℤ[G] (rosterUnit (F := F) w W hW j) := fun _ ↦ inferInstance
private local instance : ∀ j : I, AddCommGroup (rosterTate (F := F) w f j) := fun _ ↦ inferInstance
private local instance : ∀ j : I, Module ℤ[G] (rosterTate (F := F) w f j) := fun _ ↦ inferInstance

/-- Induce the inclusion of the integral units at every place of the finite roster. -/
def rosterUnitInclusion : (∀ j : I, rosterUnit (F := F) w W hW j) →ₗ[ℤ[G]] (∀ j : I, rosterTate (F := F) w f j) :=
  LinearMap.piMap fun j ↦ inducedUnitInclusion (F := F) (w j) W hW (f j)

theorem rosterUnitInclusion_injective : Function.Injective (rosterUnitInclusion (F := F) w W hW f) :=
  Function.Injective.piMap fun j ↦ inducedUnitInclusion_injective (F := F) (w j) W hW (f j)

variable [Fintype I]

/-- The sum of the induced idèlic maps out of the same local units. -/
def rosterUnitResidual : (∀ j : I, rosterUnit (F := F) w W hW j) →ₗ[ℤ[G]] (residualRep (F := F) W A hW hA).asModule :=
  sumLocal (A := rosterUnit (F := F) w W hW) (W := (residualRep (F := F) W A hW hA).asModule)
    fun j ↦ inducedUnitResidual (F := F) (w j) W A hW hA

variable (z : New.Z2 (galoisClassRep F K))
  (ht : ∀ j, CompatibleClasses (f j) z (subgroupIncl (rosterStabilizer (F := F) w j))
    (placeIntertwiner (K := K) (F := F) (.inl (w j))))

/-- Sum the local Tate comparisons at all members of the auxiliary roster. -/
def rosterTateMap : (∀ j, rosterTate (F := F) w f j) →ₗ[ℤ[G]] (action z).asModule :=
  sumLocal (A := rosterTate (F := F) w f) fun j ↦
    (inducedTateSquare (f j) z (subgroupIncl (rosterStabilizer (F := F) w j))
      (placeIntertwiner (K := K) (F := F) (.inl (w j))) (ht j)).v

/-- The assembled Tate and residual comparisons agree on the full product of local units. -/
theorem rosterUnit_comparison (hc : ∀ v ∉ A, v.IsComplex) (x : ∀ j, rosterUnit (F := F) w W hW j) :
    rosterTateMap w f z ht (rosterUnitInclusion (F := F) w W hW f x) =
      (globalCoefficientEquiv z (residualCoefficient (galoisClassRep F K) W A hc (residualRep (F := F) W A hW hA)
        (residualClass_equivariant W A hW hA hc) (rosterUnitResidual (F := F) w W hW A hA x))).val := by
  let u := residualCoefficient (galoisClassRep F K) W A hc (residualRep (F := F) W A hW hA)
    (residualClass_equivariant W A hW hA hc)
  let e := (ker (groupLinear (Rep.ofHom (differential z)))).subtype ∘ₗ (globalCoefficientEquiv z).toLinearMap ∘ₗ u
  change sumLocal _ _ = e (rosterUnitResidual (F := F) w W hW A hA x)
  rw [rosterUnitResidual, sumLocal_apply, sumLocal_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ inducedUnit_comparison (F := F) (w j) W A hW hA
    (f j) hc z (ht j) (x j)

end Roster

end New.OddPart.RitterWeiss.Tate
