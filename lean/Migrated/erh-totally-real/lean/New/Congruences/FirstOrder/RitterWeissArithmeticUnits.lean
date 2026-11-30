import New.Congruences.FirstOrder.RitterWeissExceptionalIdeles
import New.Congruences.FirstOrder.RitterWeissCoefficientCoordinates

/-! # Global ray units as the kernel of the arithmetic differential

With every archimedean place exceptional, passing from induced local
coefficients to full idèles is injective. The kernel after passage to
idèle classes is the diagonal image of the smoothed S-units.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped NumberField.AdeleRing Classical DiscreteCoefficients MonoidAlgebra

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (B : Finset (FinPlace K)) (T : Set (FinPlace K))
  (i₀ : B ⊕ (Finset.univ : Finset (InfinitePlace K)))
  (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
  (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
  (hBT : Disjoint (B : Set (FinPlace K)) T)
local notation "G" => K ≃ₐ[F] K
local notation "arch" => (Finset.univ : Finset (InfinitePlace K))
private abbrev allArch (g : K ≃ₐ[F] K) (w : InfinitePlace K) (_ : w ∈ arch) : g • w ∈ arch := Finset.mem_univ _
private abbrev complexOffAll (w : InfinitePlace K) (h : w ∉ arch) : w.IsComplex := (h (Finset.mem_univ _)).elim
local notation "W" => residualUnits B (rayIdeleSubgroup K B T)
local notation "r" => residualRep (F := F) W arch (nativeResidual_stable B T hB hT) (allArch (F := F))
local notation "M" => orbitCoefficientFamily (F := F) B arch i₀
local notation "S" => orbitDecomposition (F := F) B arch i₀
local notation "emb" => orbitEmbedding (F := F) B arch i₀
local notation "u" => localizedResidualCoefficient B arch T hB (allArch (F := F)) hT complexOffAll
local notation "cmp" => coefficientComparison (S) (emb) (u)
local instance : ∀ j, AddCommGroup (orbitCoefficients (F := F) B arch i₀ j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (orbitCoefficients (F := F) B arch i₀ j) := fun _ ↦ inferInstance
local notation "econ" => exceptionalCoordinatesEquiv B arch i₀ hB (allArch (F := F))

/-- Drop the empty family of archimedean residual factors and read the
induced exceptional factors at all their conjugate places. -/
private def dataCoordinates : ((r).asModule × M) ≃ₗ[ℤ] Additive (W × exceptionalFactors B) where
  toFun x := Additive.ofMul (x.1.toMul.1, ((econ) x.2).toMul)
  invFun y := (Additive.ofMul (y.toMul.1, 1), (econ).symm (Additive.ofMul y.toMul.2))
  left_inv x := by
    refine Prod.ext (congrArg Additive.ofMul (Prod.ext rfl ?_)) ((econ).symm_apply_apply x.2)
    funext w
    exact (w.property (Finset.mem_univ _)).elim
  right_inv y := congrArg Additive.ofMul (Prod.ext rfl (congrArg Additive.toMul ((econ).apply_symm_apply _)))
  map_add' x y := congrArg Additive.ofMul (Prod.ext rfl (congrArg Additive.toMul ((econ).map_add x.2 y.2)))
  map_smul' n x := congrArg Additive.ofMul (Prod.ext rfl (congrArg Additive.toMul ((econ).map_smul n x.2)))

local notation "π" => GroundTheory.Global.IdeleClassGroup.mk K

omit [NumberField F] in
private theorem sumComparison (x : M) :
    π (exceptionalIdeleMap (F := F) B arch i₀ x).toMul = ((galoisClassRep F K).asModuleEquiv (sumLocal (inducedCoefficient (S) (emb)) x)).toMul := by
  have hl := sumLocal_apply (fun j : exceptionalOrbits (F := F) B arch ↦ inducedPlaceIdele (F := F) (orbitPlace B arch i₀ j)) x
  have hr := sumLocal_apply (inducedCoefficient (S) (emb)) x
  apply congrArg Additive.toMul
  let q := (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).toAdditive
  exact (congrArg q hl).trans ((map_sum q _ _).trans ((Finset.sum_congr rfl
    fun j _ ↦ congrArg Additive.ofMul (inducedPlaceIdele_class (F := F) B arch i₀ j (x j))).trans hr.symm))

private theorem dataCoordinates_class (x : (r).asModule × M) :
    coordinateClass B T hBT (dataCoordinates B T i₀ hB hT x).toMul = ((cmp) x).toMul := by
  let y := x.1.toMul.1
  let t := ((econ) x.2).toMul
  change π (coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT) (y,t)).val =
    ((u) x.1 + sumLocal (inducedCoefficient (S) (emb)) x.2).toMul
  rw [coefficientCoordinates_apply, exceptionalCoordinates_prod B arch i₀ hB (allArch (F := F)) x.2]
  refine (map_mul (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) _ _).trans ?_
  exact congrArg₂ (· * ·) (residualClassMap_univ W complexOffAll x.1.toMul).symm
    (sumComparison (F := F) B i₀ x.2)

private def smoothedUnitKernel : ker (cmp) ≃ₗ[ℤ] New.BrumerStark.sUnits K B T := by
  let e := dataCoordinates B T i₀ hB hT
  let f : ker (cmp) →ₗ[ℤ] Additive (coordinateClass B T hBT).ker :=
    { toFun := fun x ↦ Additive.ofMul ⟨(e x.val).toMul,
        (dataCoordinates_class B T i₀ hB hT hBT x.val).trans (congrArg Additive.toMul x.property)⟩
      map_add' := fun x y ↦ congrArg Additive.ofMul (Subtype.ext (congrArg Additive.toMul (e.map_add x.val y.val)))
      map_smul' := fun n x ↦ congrArg Additive.ofMul (Subtype.ext (congrArg Additive.toMul (e.map_smul n x.val))) }
  refine (LinearEquiv.ofBijective f ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg (fun a ↦ Additive.ofMul a.toMul.val) h)), ?_⟩).trans
    (sUnitCoordinateEquiv B T hBT).symm
  intro y
  let x := e.symm (Additive.ofMul y.toMul.val)
  have hx : e x = Additive.ofMul y.toMul.val := e.apply_symm_apply _
  have he := dataCoordinates_class B T i₀ hB hT hBT x
  change coordinateClass B T hBT (e x).toMul = _ at he
  rw [hx] at he
  exact ⟨⟨x, congrArg Additive.ofMul (he.symm.trans y.toMul.property)⟩,
    congrArg Additive.ofMul (Subtype.ext (congrArg Additive.toMul hx))⟩

private theorem unitKernel_diagonal (x : ker (cmp)) :
    IdeleGroup.unitEmbedding (𝓞 K) K ((smoothedUnitKernel B T i₀ hB hT hBT x).val.toMul.val) =
      (coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
        ((dataCoordinates B T i₀ hB hT x.val).toMul)).val := by
  rw [← coefficientCoordinates_sUnit B T hBT]
  simp only [smoothedUnitKernel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

omit [NumberField F] in
private theorem residualIdele_transport (g : G) (a : (r).asModule) :
    residualIdele B (rayIdeleSubgroup K B T) (((MonoidAlgebra.of ℤ G g) • a).toMul.1) =
      g • residualIdele B (rayIdeleSubgroup K B T) a.toMul.1 := by
  have ha : ((r).asModuleEquiv ((MonoidAlgebra.of ℤ G g) • a)).toMul =
      residualTransport W arch (nativeResidual_stable B T hB hT) g a.toMul := by
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  change residualIdele B _ (((r).asModuleEquiv ((MonoidAlgebra.of ℤ G g) • a)).toMul.1) = _
  rw [ha]
  apply Units.ext
  apply Prod.ext
  · funext v
    change 1 = (g • (residualIdele B (rayIdeleSubgroup K B T) a.toMul.1).val).1 v
    rw [GroundTheory.Global.AdeleBaseChange.smul_fst]
    exact (map_one _).symm
  · exact (congrArg Units.val (finitePart_smul g (residualIdele B (rayIdeleSubgroup K B T) a.toMul.1))).symm

private abbrev coordinateIdele (x : (r).asModule × M) : IdeleGroup (𝓞 K) K :=
  (coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
    ((dataCoordinates B T i₀ hB hT x).toMul)).val

private theorem coordinateIdele_galois (g : G) (x : (r).asModule × M) :
    coordinateIdele B T i₀ hB hT hBT ((MonoidAlgebra.of ℤ G g) • x) =
      g • coordinateIdele B T i₀ hB hT hBT x := by
  unfold coordinateIdele
  simp only [dataCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    toMul_ofMul, coefficientCoordinates_apply, exceptionalCoordinates_prod]
  let a := residualIdele B (rayIdeleSubgroup K B T) x.1.toMul.1
  let t : GroundTheory.Global.IdeleGroup K := (exceptionalIdeleMap (F := F) B arch i₀ x.2).toMul
  apply Eq.trans _ (smul_mul' g a t).symm
  apply congrArg₂ (· * ·) (residualIdele_transport B T hB hT g x.1)
  let exceptional := exceptionalIdeleMap (F := F) B arch i₀
  change ((galoisIdeleRep F K).asModuleEquiv (exceptional ((MonoidAlgebra.of ℤ G g) • x.2))).toMul = _
  rw [exceptional.map_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  rfl

private theorem unitKernel_galois (g : G) (x : ker (cmp)) :
    (smoothedUnitKernel B T i₀ hB hT hBT ((MonoidAlgebra.of ℤ G g) • x)).val.toMul.val =
      g • (smoothedUnitKernel B T i₀ hB hT hBT x).val.toMul.val := by
  apply Units.ext
  let v : InfinitePlace K := Classical.arbitrary _
  apply (algebraMap K v.Completion).injective
  change (IdeleGroup.unitEmbedding (𝓞 K) K _).val.1 v =
    (IdeleGroup.unitEmbedding (𝓞 K) K (g • _)).val.1 v
  apply congrArg (fun t : IdeleGroup (𝓞 K) K ↦ t.val.1 v)
  rw [show ∀ y : Kˣ, IdeleGroup.unitEmbedding (𝓞 K) K (g • y) =
    g • IdeleGroup.unitEmbedding (𝓞 K) K y from fun y ↦ (GroundTheory.Global.smul_diagonal g y).symm]
  rw [unitKernel_diagonal, unitKernel_diagonal]
  exact coordinateIdele_galois B T i₀ hB hT hBT g x.val

variable (z : New.Z2 (galoisClassRep F K))
  (p : ∀ j, New.Z2 (orbitLocalRep (F := F) B Finset.univ i₀ j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (orbitDecomposition (F := F) B Finset.univ i₀ j))
    (orbitEmbedding (F := F) B Finset.univ i₀ j))

private abbrev unitUpper (j : exceptionalOrbits (F := F) B arch) := (Rep.ind ((S) j).subtype (Rep.of (action (p j)))).ρ.asModule
private abbrev unitLower (j : exceptionalOrbits (F := F) B arch) := (Rep.ind ((S) j).subtype (Rep.of (Representation.leftRegular ℤ ((S) j)))).ρ.asModule
local instance : ∀ j, AddCommGroup (unitUpper B i₀ p j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (unitUpper B i₀ p j) := fun _ ↦ inferInstance
local instance : ∀ j, AddCommGroup (unitLower (F := F) B i₀ j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (unitLower (F := F) B i₀ j) := fun _ ↦ inferInstance

/-- Lift an old ray idèle to the original upper local term, before quotienting
by diagonal field elements. This retains its residual and exceptional components. -/
def rayIdeleUpper : Additive (rayCoefficientIdeles B T) →ₗ[ℤ] ((r).asModule × (∀ j, unitUpper B i₀ p j)) :=
  let e := coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
  (embedCoefficients (U := (r).asModule) (S) p).restrictScalars ℤ ∘ₗ
    (dataCoordinates B T i₀ hB hT).symm.toLinearMap ∘ₗ e.symm.toAdditive.toIntLinearEquiv.toLinearMap

/-- A vector with zero local differential comes from an actual ray idèle.
At every finite place outside the old exceptional set, that idèle has
the coordinate of the residual component of the given vector. -/
theorem exists_rayIdeleUpper_of_loc_eq_zero
    (x : (r).asModule × (∀ j, unitUpper B i₀ p j))
    (hx : (localGlobalSquare z (S) p (emb) h (u)).loc x = 0) :
    ∃ a : Additive (rayCoefficientIdeles B T), rayIdeleUpper B T i₀ hB hT hBT p a = x ∧
      ∀ v : FinPlace K, v ∉ B → placeAt (.inl v) a.toMul.val = ideleAt v x.1.toMul.1.val := by
  choose c hc using fun j ↦ (induced_inclusion_exact ((S) j) (p j) (x.2 j)).mp (congrFun hx j)
  let data : (r).asModule × M := (x.1,c)
  let e := coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
  let co := dataCoordinates B T i₀ hB hT
  refine ⟨Additive.ofMul (e (co data).toMul), ?_, ?_⟩
  · change embedCoefficients (S) p (co.symm (Additive.ofMul (e.symm (e _)))) = x
    rw [e.symm_apply_apply]
    change embedCoefficients (S) p (co.symm (co data)) = x
    rw [co.symm_apply_apply]
    exact Prod.ext rfl (funext hc)
  · intro v hv
    change placeAt (.inl v) (e ((co data).toMul)).val = _
    rw [coefficientCoordinates_apply]
    change placeAt (.inl v) (residualIdele B _ x.1.toMul.1 * ∏ i, placeIdele (indexedPlace B arch i) (((econ) c).toMul i)) = _
    rw [map_mul, map_prod, Finset.prod_eq_one, mul_one]
    · rfl
    · rintro (i | i) _
      · apply placeAt_other
        intro he
        have eq : v = i.val := Sum.inl.inj he
        exact hv (eq.symm ▸ i.property)
      · exact placeAt_other (by simp [indexedPlace]) _

/-- The lift of a conjugate old ray idèle is the conjugate in the original upper term. -/
theorem rayIdeleUpper_galois (g : G) (x y : Additive (rayCoefficientIdeles B T))
    (hxy : y.toMul.val = g • x.toMul.val) :
    rayIdeleUpper B T i₀ hB hT hBT p y =
      (MonoidAlgebra.of ℤ G g) • rayIdeleUpper B T i₀ hB hT hBT p x := by
  let e := coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
  let c := dataCoordinates B T i₀ hB hT
  let read := fun a : Additive (rayCoefficientIdeles B T) ↦ c.symm (Additive.ofMul (e.symm a.toMul))
  have he (a : Additive (rayCoefficientIdeles B T)) : coordinateIdele B T i₀ hB hT hBT (read a) = a.toMul.val := by
    change (e (c (c.symm _)).toMul).val = _
    rw [c.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply a.toMul)
  have hx : read y = (MonoidAlgebra.of ℤ G g) • read x := by
    apply c.injective
    apply Additive.toMul.injective
    apply e.injective
    apply Subtype.ext
    exact (he y).trans (hxy.trans ((congrArg (g • ·) (he x)).symm.trans
      (coordinateIdele_galois B T i₀ hB hT hBT g (read x)).symm))
  change embedCoefficients (U := (r).asModule) (S) p (read y) = _ • embedCoefficients (U := (r).asModule) (S) p (read x)
  rw [hx, map_smul]

/-- If the exceptional part of a lifted ray idèle vanishes, each archimedean
component of that idèle is one. -/
theorem rayIdeleUpper_arch_eq_one (y : Additive (rayCoefficientIdeles B T))
    (hy : (rayIdeleUpper B T i₀ hB hT hBT p y).2 = 0) (v : InfinitePlace K) :
    placeAt (.inr v) y.toMul.val = 1 := by
  let e := coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
  let a := Additive.ofMul (e.symm y.toMul)
  let x := (dataCoordinates B T i₀ hB hT).symm a
  have h := embedCoefficients_snd_eq_zero (U := (r).asModule) (S) p x hy
  let i : B ⊕ arch := Sum.inr ⟨v,Finset.mem_univ _⟩
  have hx : (econ) x.2 = Additive.ofMul (e.symm y.toMul).2 :=
    (econ).apply_symm_apply _
  have he : (e.symm y.toMul).2 i = 1 := by
    rw [h, map_zero] at hx
    exact congrArg (fun a : Additive (exceptionalFactors B) ↦ a.toMul i) hx.symm
  exact (coefficientCoordinates_symm_at B _ (ray_contains_places B T hBT) y.toMul i).symm.trans he

/-- Its vertical comparison is the global Tate coefficient of its idèle class. -/
theorem rayIdeleUpper_comparison (y : Additive (rayCoefficientIdeles B T)) :
    (localGlobalSquare z (S) p (emb) h (u)).v (rayIdeleUpper B T i₀ hB hT hBT p y) =
      (globalCoefficientEquiv z (Additive.ofMul (rayCoefficientClass B T y.toMul))).val := by
  let e := coefficientCoordinates B (rayIdeleSubgroup K B T) (ray_contains_places B T hBT)
  let a := Additive.ofMul (e.symm y.toMul)
  let x := (dataCoordinates B T i₀ hB hT).symm a
  change (localGlobalSquare z (S) p (emb) h (u)).v (embedCoefficients (S) p x) = _
  rw [upper_embed]
  apply congrArg (fun v ↦ (globalCoefficientEquiv z v).val)
  apply Additive.toMul.injective
  rw [← dataCoordinates_class B T i₀ hB hT hBT x]
  change rayCoefficientClass B T (e (((dataCoordinates B T i₀ hB hT) x).toMul)) = _
  rw [show dataCoordinates B T i₀ hB hT x = a from LinearEquiv.apply_symm_apply _ _]
  exact congrArg (rayCoefficientClass B T) (e.apply_symm_apply _)

/-- Degree-zero homology of the actual arithmetic square with finite
exceptional set B and smoothing set T. -/
def arithmeticUnitKernelEquiv :
    ker (kernelDifferential (localGlobalSquare z (S) p (emb) h (u))) ≃ₗ[ℤ] New.BrumerStark.sUnits K B T :=
  ((coefficientKernelEquiv z (S) p (emb) h (u)).symm.restrictScalars ℤ).trans
    (smoothedUnitKernel B T i₀ hB hT hBT)

/-- The kernel identification reads a Galois conjugate as the conjugate of
the same global S-unit. -/
theorem arithmeticUnitKernelEquiv_galois (g : G)
    (x : ker (kernelDifferential (localGlobalSquare z (S) p (emb) h (u)))) :
    (arithmeticUnitKernelEquiv B T i₀ hB hT hBT z p h ((MonoidAlgebra.of ℤ G g) • x)).val.toMul.val =
      g • (arithmeticUnitKernelEquiv B T i₀ hB hT hBT z p h x).val.toMul.val := by
  let e := (coefficientKernelEquiv z (S) p (emb) h (u)).symm
  change (smoothedUnitKernel B T i₀ hB hT hBT (e (_ • x))).val.toMul.val = _
  rw [e.map_smul]
  exact unitKernel_galois B T i₀ hB hT hBT g (e x)

end New.OddPart.RitterWeiss.Tate
