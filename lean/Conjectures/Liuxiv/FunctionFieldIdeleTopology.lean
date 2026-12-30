import Conjectures.Liuxiv.FunctionFieldAdeleRing
import Conjectures.Liuxiv.RestrictedProductLevelSplit
noncomputable section
open Filter Topology
open scoped RestrictedProduct
namespace Liuxiv.RestrictedProductUnitsTopology
universe u v w
variable {ι : Type u} {R : ι → Type v} [∀ i, TopologicalSpace (R i)]
theorem continuous_of_fixed_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} {f : X → Πʳ i, [R i, A i]} (S : Set ι) (hS : cofinite ≤ 𝓟 S)
    (hc : ∀ i, Continuous fun x => f x i) (hm : ∀ x, ∀ i ∈ S, f x i ∈ A i) :
    Continuous f := by
  let g : X → Πʳ i, [R i, A i]_[𝓟 S] :=
    fun x => ⟨f x, eventually_principal.mpr (hm x)⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi hc)
  exact (RestrictedProduct.continuous_inclusion hS).comp hg

theorem continuous_of_local_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} {f : X → Πʳ i, [R i, A i]}
    (hc : ∀ i, Continuous fun x => f x i)
    (ht : ∀ x, ∃ S : Set ι, cofinite ≤ 𝓟 S ∧ ∀ᶠ y in 𝓝 x, ∀ i ∈ S, f y i ∈ A i) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨S, hS, h⟩ := ht x
  let U := {y | ∀ i ∈ S, f y i ∈ A i}
  have hu : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_of_fixed_tail S hS (fun i => (hc i).comp continuous_subtype_val)
      (fun y => y.property))
  exact hu.continuousAt h

theorem continuous_iff_local_tail {X : Type w} [TopologicalSpace X]
    {A : ∀ i, Set (R i)} (hA : ∀ i, IsOpen (A i)) (f : X → Πʳ i, [R i, A i]) :
    Continuous f ↔ (∀ i, Continuous fun x => f x i) ∧
      ∀ x, ∃ S : Set ι, cofinite ≤ 𝓟 S ∧ ∀ᶠ y in 𝓝 x, ∀ i ∈ S, f y i ∈ A i := by
  refine ⟨fun hf => ⟨fun i => (RestrictedProduct.continuous_eval i).comp hf, ?_⟩,
    fun h => continuous_of_local_tail h.1 h.2⟩
  intro x
  let S := {i | f x i ∈ A i}
  refine ⟨S, le_principal_iff.mpr (f x).property, ?_⟩
  exact ((RestrictedProduct.isOpen_forall_imp_mem (p := fun i => i ∈ S) hA).preimage hf).mem_nhds
    (show ∀ i ∈ S, f x i ∈ A i from fun _ hi => hi)

theorem moving_exception [Infinite ι] {X : Type w} [TopologicalSpace X] (x y : X)
    (hx : IsOpen ({x} : Set X)) (hne : y ≠ x) :
    ∃ (a : ι → Πʳ _ : ι, [X, ({x} : Set X)]) (b : Πʳ _ : ι, [X, ({x} : Set X)]),
      (∀ j, Tendsto (fun i => a i j) cofinite (𝓝 (b j))) ∧
        ¬ Tendsto a cofinite (𝓝 b) := by
  classical
  let a : ι → Πʳ _ : ι, [X, ({x} : Set X)] := fun i =>
    ⟨fun j => if j = i then y else x, by
      filter_upwards [eventually_cofinite_ne i] with j hj
      simp [hj]⟩
  let b : Πʳ _ : ι, [X, ({x} : Set X)] := ⟨fun _ => x, Eventually.of_forall fun _ => rfl⟩
  refine ⟨a, b, fun j => ?_, fun h => ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne j] with i hi
    exact (ite_eq_right (Ne.symm hi)).symm
  · have ho : IsOpen {z : Πʳ _ : ι, [X, ({x} : Set X)] | ∀ j, z j ∈ ({x} : Set X)} :=
      RestrictedProduct.isOpen_forall_mem (fun _ => hx)
    obtain ⟨i, hi⟩ := (h.eventually (ho.mem_nhds (show ∀ j, b j ∈ ({x} : Set X)
      from fun _ => rfl))).exists
    have he : a i i = x := hi i
    change (if i = i then y else x) = x at he
    exact hne (by simpa using he)

variable [∀ i, Monoid (R i)] (K : ∀ i, Submonoid (R i))
abbrev unitsOfProduct := (Πʳ i, [R i, K i])ˣ
abbrev productOfUnits := Πʳ i, [(R i)ˣ, (K i).units]
theorem continuous_unitsEquiv (hK : ∀ i, IsOpen (K i : Set (R i))) :
    Continuous (RestrictedProduct.unitsEquiv R : unitsOfProduct K → productOfUnits K) := by
  let A := fun i => (K i : Set (R i))
  have h : Continuous (id : (Πʳ i, [R i, A i]) → _) := continuous_id
  have ht := ((continuous_iff_local_tail hK id).mp h).2
  apply continuous_of_local_tail
  · intro i
    exact Units.continuous_iff.mpr
      ⟨(RestrictedProduct.continuous_eval i).comp Units.continuous_val,
       (RestrictedProduct.continuous_eval i).comp Units.continuous_coe_inv⟩
  · intro x
    obtain ⟨S, hs, hu⟩ := ht x.val
    obtain ⟨T, ht', hv⟩ := ht x.inv
    refine ⟨S ∩ T, le_principal_iff.mpr (inter_mem (le_principal_iff.mp hs)
      (le_principal_iff.mp ht')), ?_⟩
    filter_upwards [Units.continuous_val.continuousAt.eventually hu,
      Units.continuous_coe_inv.continuousAt.eventually hv] with y hy hz
    exact fun i hi => ⟨hy i hi.1, hz i hi.2⟩

theorem continuous_unitsEquiv_symm :
    Continuous (RestrictedProduct.unitsEquiv R :
      unitsOfProduct K ≃* productOfUnits K).symm := by
  apply Units.continuous_iff.mpr
  constructor
  · apply RestrictedProduct.continuous_dom.mpr
    intro S hS
    exact continuous_of_fixed_tail S hS
      (fun i => Units.continuous_val.comp (RestrictedProduct.continuous_eval i))
      (fun x i hi => (eventually_principal.mp x.property i hi).1)
  · apply RestrictedProduct.continuous_dom.mpr
    intro S hS
    exact continuous_of_fixed_tail S hS
      (fun i => Units.continuous_coe_inv.comp (RestrictedProduct.continuous_eval i))
      (fun x i hi => (eventually_principal.mp x.property i hi).2)

def unitsEquivTop (hK : ∀ i, IsOpen (K i : Set (R i))) :
    unitsOfProduct K ≃ₜ* productOfUnits K := {
  toMulEquiv := RestrictedProduct.unitsEquiv R
  continuous_toFun := continuous_unitsEquiv K hK
  continuous_invFun := continuous_unitsEquiv_symm K }

theorem unitsEquivTop_toMulEquiv (hK : ∀ i, IsOpen (K i : Set (R i))) :
    (unitsEquivTop K hK).toMulEquiv = RestrictedProduct.unitsEquiv R := rfl

end Liuxiv.RestrictedProductUnitsTopology
end
noncomputable section
namespace Liuxiv.FunctionFieldIdeleTopology
open RestrictedProductLevelSplit RestrictedProductUnitsTopology
open scoped RestrictedProduct
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
abbrev localUnits (v : GlobalFunctionFieldPlace k F) : Subgroup v.localFieldˣ :=
  v.localIntegers.toSubmonoid.units
theorem localUnits_open (v : GlobalFunctionFieldPlace k F) :
    IsOpen (localUnits v : Set v.localFieldˣ) := by
  exact (v.localIntegers_open.preimage Units.continuous_val).inter
    (v.localIntegers_open.preimage Units.continuous_coe_inv)

theorem localUnits_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (v : GlobalFunctionFieldPlace k F) : IsCompact (localUnits v : Set v.localFieldˣ) := by
  have := v.localIntegers_compactSpace h
  exact Submonoid.units_isCompact (S := v.localIntegers.toSubmonoid)
    (isCompact_iff_compactSpace.mpr inferInstance)

instance localUnitsOpenFact :
    Fact (∀ v : GlobalFunctionFieldPlace k F, IsOpen (localUnits v : Set v.localFieldˣ)) := ⟨localUnits_open⟩

section Coordinates
variable (k F)
abbrev restrictedIdeles :=
  Πʳ v : GlobalFunctionFieldPlace k F, [v.localFieldˣ, localUnits v]
def ideleEquiv : (FunctionFieldAdeleRing k F)ˣ ≃ₜ* restrictedIdeles k F := unitsEquivTop (fun v : GlobalFunctionFieldPlace k F => v.localIntegers.toSubmonoid)
    (fun v => v.localIntegers_open)

theorem ideleEquiv_toMulEquiv : (ideleEquiv k F).toMulEquiv = ideleGroupEquiv k F := rfl

theorem ideleGroupEquiv_continuous : Continuous (ideleGroupEquiv k F) := (ideleEquiv k F).continuous

theorem ideleGroupEquiv_symm_continuous : Continuous (ideleGroupEquiv k F).symm := (ideleEquiv k F).symm.continuous

def integralUnits : Subgroup (FunctionFieldAdeleRing k F)ˣ := (integralAdelesHom k F).range.toSubmonoid.units

theorem mem_integralUnits (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ integralUnits k F ↔ x.val ∈ Set.range (integralAdelesHom k F) ∧
      x.inv ∈ Set.range (integralAdelesHom k F) := Iff.rfl

theorem integralUnits_eq :
    integralUnits k F = (integralAdelesHom k F).range.toSubmonoid.units := rfl

theorem integralUnits_open : IsOpen (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := by
  exact ((isOpen_range_integralAdelesHom k F).preimage Units.continuous_val).inter
    ((isOpen_range_integralAdelesHom k F).preimage Units.continuous_coe_inv)

theorem integralUnits_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    IsCompact (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := by
  exact Submonoid.units_isCompact (S := (integralAdelesHom k F).range.toSubmonoid)
    (isCompact_range_integralAdelesHom h)

theorem locallyCompact_ideles [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F) :
    LocallyCompactSpace (FunctionFieldAdeleRing k F)ˣ := by
  have := locallyCompactSpace_adeleRing h
  infer_instance

end Coordinates
section Levels
variable (S : Finset (GlobalFunctionFieldPlace k F)) (J : Subgroup (∀ v : S, v.1.localFieldˣ))
def level : Subgroup (FunctionFieldAdeleRing k F)ˣ := (productLevel localUnits S J).comap (ideleGroupEquiv k F).toMonoidHom

theorem mem_level (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ level S J ↔ (fun v : S => ideleGroupEquiv k F x v.1) ∈ J ∧
      ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v := Iff.rfl

theorem level_open (hJ : IsOpen (J : Set (∀ v : S, v.1.localFieldˣ))) :
    IsOpen (level S J : Set (FunctionFieldAdeleRing k F)ˣ) := (isOpen_productLevel localUnits S J hJ).preimage (ideleGroupEquiv_continuous k F)

theorem level_compact [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (hJ : IsCompact (J : Set (∀ v : S, v.1.localFieldˣ))) :
    IsCompact (level S J : Set (FunctionFieldAdeleRing k F)ˣ) := by
  exact (ideleEquiv k F).toHomeomorph.isCompact_preimage.mpr
    (isCompact_productLevel localUnits S J hJ fun v _ => localUnits_compact h v)

theorem exists_tail_in_open (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hL : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    ∃ T : Finset (GlobalFunctionFieldPlace k F), level T ⊥ ≤ L := by
  let e := ideleEquiv k F
  obtain ⟨T, ht⟩ := exists_tailLevel_le_of_isOpen localUnits
    (L.comap e.symm.toMonoidHom) (hL.preimage e.symm.continuous)
  refine ⟨T, fun x hx => ?_⟩
  have hh : e.symm (e x) ∈ L := ht (show e x ∈ tailLevel localUnits T from hx)
  simpa using hh

theorem finite_index_in_level [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
    (hJ : IsCompact (J : Set (∀ v : S, v.1.localFieldˣ)))
    (L : Subgroup (FunctionFieldAdeleRing k F)ˣ) (hL : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    (L.subgroupOf (level S J)).FiniteIndex := finite_index_inf_of_isCompact_of_isOpen _ _ (level_compact S J h hJ) hL

end Levels
section Classification
def block (S : Finset (GlobalFunctionFieldPlace k F)) :
    (FunctionFieldAdeleRing k F)ˣ →* (∀ v : S, v.1.localFieldˣ) := {
  toFun := fun x v => ideleGroupEquiv k F x v.val
  map_one' := by rw [map_one]; rfl
  map_mul' := by intro x y; rw [map_mul]; rfl }

theorem block_continuous (S : Finset (GlobalFunctionFieldPlace k F)) :
    Continuous (block S) := continuous_pi fun v =>
    (RestrictedProduct.continuous_eval v.val).comp (ideleGroupEquiv_continuous k F)

theorem block_isOpenMap (S : Finset (GlobalFunctionFieldPlace k F)) :
    IsOpenMap (block S) := isOpenMap_fst.comp ((splitFinsetHomeomorph localUnits S).isOpenMap.comp
    (ideleEquiv k F).toHomeomorph.isOpenMap)

theorem compact_uniform_tail (C : Set (FunctionFieldAdeleRing k F)ˣ)
    (hC : IsCompact C) :
    ∃ S : Finset (GlobalFunctionFieldPlace k F),
      ∀ x ∈ C, ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v := by
  classical
  let U := fun S : Finset (GlobalFunctionFieldPlace k F) =>
    {x : (FunctionFieldAdeleRing k F)ˣ | ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v}
  apply hC.elim_directed_cover U
  · intro S
    exact (RestrictedProduct.isOpen_forall_imp_mem (p := fun v => v ∉ S)
      localUnits_open).preimage (ideleGroupEquiv_continuous k F)
  · intro x _
    have he : Set.Finite {v | ideleGroupEquiv k F x v ∉ localUnits v} :=
      (ideleGroupEquiv k F x).property
    exact Set.mem_iUnion.mpr ⟨he.toFinset, fun v hv =>
      Classical.byContradiction fun h => hv (he.mem_toFinset.mpr h)⟩
  · intro S T
    exact ⟨S ∪ T, fun _ hx v hv => hx v (fun h => hv (Finset.mem_union_left _ h)),
      fun _ hx v hv => hx v (fun h => hv (Finset.mem_union_right _ h))⟩

theorem compact_open_eq_level (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ))
    (ho : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    ∃ S : Finset (GlobalFunctionFieldPlace k F),
      IsCompact (L.map (block S) : Set (∀ v : S, v.1.localFieldˣ)) ∧
      IsOpen (L.map (block S) : Set (∀ v : S, v.1.localFieldˣ)) ∧
      L = level S (L.map (block S)) := by
  classical
  obtain ⟨A, ha⟩ := compact_uniform_tail _ hc
  obtain ⟨B, hb⟩ := exists_tail_in_open L ho
  let S := A ∪ B
  have tail (x) (hx : x ∈ L) : ∀ v, v ∉ S → ideleGroupEquiv k F x v ∈ localUnits v :=
    fun v hv => ha x hx v (fun h => hv (Finset.mem_union_left _ h))
  refine ⟨S, hc.image (block_continuous S), block_isOpenMap S _ ho, ?_⟩
  ext x
  rw [mem_level]
  constructor
  · exact fun hx => ⟨⟨x, hx, rfl⟩, tail x hx⟩
  · rintro ⟨⟨y, hy, he⟩, hx⟩
    have eq (v) (hv : v ∈ S) : ideleGroupEquiv k F (y⁻¹ * x) v = 1 := by
      have e : ideleGroupEquiv k F y v = ideleGroupEquiv k F x v := congrFun he ⟨v, hv⟩
      rw [map_mul, map_inv]
      change (ideleGroupEquiv k F y v)⁻¹ * ideleGroupEquiv k F x v = 1
      rw [e, inv_mul_cancel]
    have h : y⁻¹ * x ∈ L := by
      apply hb
      rw [mem_level]
      constructor
      · exact show (fun v : B => ideleGroupEquiv k F (y⁻¹ * x) v.val) = 1 from
          funext fun v => eq _ (Finset.mem_union_right _ v.property)
      · intro v _
        by_cases hv : v ∈ S
        · rw [eq v hv]; exact (localUnits v).one_mem
        rw [map_mul, map_inv]
        exact (localUnits v).mul_mem ((localUnits v).inv_mem (tail y hy v hv)) (hx v hv)
    simpa using L.mul_mem hy h

end Classification
section Intersections
variable [DecidableEq (GlobalFunctionFieldPlace k F)]
  (S T : Finset (GlobalFunctionFieldPlace k F))
  (J : Subgroup (∀ v : S, v.1.localFieldˣ)) (L : Subgroup (∀ v : T, v.1.localFieldˣ))
theorem level_inf :
    level S J ⊓ level T L = level (S ∪ T) (productLevelInfFactor localUnits S T J L) := by
  unfold level
  rw [← Subgroup.comap_inf, productLevel_inf_eq]

theorem single_in_both {v : GlobalFunctionFieldPlace k F} (hv : v ∉ S ∪ T)
    {a : v.localFieldˣ} (ha : a ∈ localUnits v) :
    (ideleGroupEquiv k F).symm (RestrictedProduct.mulSingleMonoidHom localUnits v a) ∈
      level S J ⊓ level T L := by
  change ideleGroupEquiv k F ((ideleGroupEquiv k F).symm _) ∈
    productLevel localUnits S J ⊓ productLevel localUnits T L
  rw [MulEquiv.apply_symm_apply]
  exact mulSingle_mem_productLevel_inf localUnits S T J L hv ha

end Intersections
theorem ratFunc_X_not_mem (k : Type*) [Field k] [Finite k] :
    diagonalUnitsEmbedding (ratFunc_isGlobalFunctionField k inferInstance)
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ∉ integralUnits k (RatFunc k) := by
  intro hx
  exact ratFunc_diagonal_X_not_integral k ((mem_integralUnits _ _ _).mp hx).1

end Liuxiv.FunctionFieldIdeleTopology
end
