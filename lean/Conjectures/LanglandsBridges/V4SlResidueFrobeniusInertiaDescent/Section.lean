import Mathlib

namespace RF

variable {κ D : Type} [Field κ] [Fintype κ] [Group D] [TopologicalSpace D]
  [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]

private theorem res (a : Gal(AlgebraicClosure κ/κ))
    (ha : ∀ x, a x = x ^ Fintype.card κ)
    (E : IntermediateField κ (AlgebraicClosure κ)) [FiniteDimensional κ E]
    [Normal κ E] :
    AlgEquiv.restrictNormalHom E a = FiniteField.frobeniusAlgEquivOfAlgebraic κ E := by
  ext x
  rw [AlgEquiv.restrictNormalHom_apply,ha]
  rfl

private theorem dense (a : Gal(AlgebraicClosure κ/κ))
    (ha : ∀ x, a x = x ^ Fintype.card κ) : DenseRange (fun n : ℕ => a ^ n) := by
  intro g
  apply mem_closure_iff.mpr
  intro U hu hg
  have h : (fun b => g * b) ⁻¹' U ∈ nhds (1 : Gal(AlgebraicClosure κ/κ)) :=
    (hu.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hg)
  obtain ⟨E,hE,hN,he⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).mp h
  haveI : Finite E := Module.finite_of_finite κ
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow κ E).2
    (AlgEquiv.restrictNormalHom E g)
  dsimp only at hi
  have hmem : g⁻¹ * a ^ i.val ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker,map_mul,map_inv,map_pow,res a ha E,hi,
      inv_mul_cancel]
  refine ⟨a ^ i.val,?_,i.val,rfl⟩
  have h1 : g * (g⁻¹ * a ^ i.val) ∈ U := he hmem
  simpa using h1

private theorem extField (κ : Type) [Field κ] [Fintype κ] (m : ℕ) (hm : m ≠ 0) :
    ∃ E : IntermediateField κ (AlgebraicClosure κ), FiniteDimensional κ E ∧
      Module.finrank κ E = m := by
  obtain ⟨p, hc, _, hp, _⟩ := FiniteField.card' κ
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero m := ⟨hm⟩
  let f : FiniteField.Extension κ p m →ₐ[κ] AlgebraicClosure κ := IsAlgClosed.lift
  refine ⟨f.fieldRange, ?_, ?_⟩
  · exact Module.Finite.of_surjective f.equivFieldRange.toLinearEquiv.toLinearMap
      f.equivFieldRange.surjective
  · rw [← f.equivFieldRange.toLinearEquiv.finrank_eq, FiniteField.finrank_extension]

private theorem triv (π : D →* Gal(AlgebraicClosure κ/κ)) (a : D)
    (hp : Continuous π) (ha : ∀ x, π a x = x ^ Fintype.card κ)
    (x : D) (hx : x ∈ (Subgroup.zpowers a).topologicalClosure) (he : π x = 1) : x = 1 := by
  classical
  by_contra hne
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (show (1 : D) ≠ x from Ne.symm hne)
  have hfi : U.toSubgroup.FiniteIndex := U.toOpenSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨E,hE,hd⟩ := extField κ U.toSubgroup.index hfi.index_ne_zero
  haveI : Finite E := Module.finite_of_finite κ
  let V := (fun y => x⁻¹ * y) ⁻¹' (U : Set D) ∩ π ⁻¹' (E.fixingSubgroup : Set _)
  have ho : IsOpen V := (U.isOpen'.preimage (continuous_const.mul continuous_id)).inter
    (E.fixingSubgroup_isOpen.preimage hp)
  have hv : x ∈ V := by
    change x⁻¹ * x ∈ U.toSubgroup ∧ π x ∈ E.fixingSubgroup
    rw [he,inv_mul_cancel]
    exact ⟨U.toSubgroup.one_mem,E.fixingSubgroup.one_mem⟩
  obtain ⟨y,⟨hy,hy'⟩,hpow⟩ := mem_closure_iff.mp
    (show x ∈ closure (Subgroup.zpowers a : Set D) from hx) V ho hv
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hpow
  change π (a ^ j) ∈ E.fixingSubgroup at hy'
  rw [← E.restrictNormalHom_ker,MonoidHom.mem_ker,map_zpow,map_zpow,res _ ha,
    ← orderOf_dvd_iff_zpow_eq_one,FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hd] at hy'
  have hj : a ^ j ∈ U.toSubgroup := by
    obtain ⟨b,hb⟩ := hy'
    rw [hb,zpow_mul,zpow_natCast]
    exact U.toSubgroup.zpow_mem (U.toSubgroup.pow_index_mem a) b
  have hx' := U.toSubgroup.mul_mem hj (U.toSubgroup.inv_mem (show x⁻¹ * a ^ j ∈ U.toSubgroup from hy))
  rw [mul_inv_rev,inv_inv,mul_inv_cancel_left] at hx'
  exact hu hx' rfl

theorem sectionRep (π : D →* Gal(AlgebraicClosure κ/κ)) (φ : D)
    (hp : Continuous π) (hf : ∀ x : AlgebraicClosure κ, π (φ⁻¹) x = x ^ Fintype.card κ) :
    ∃! s : Gal(AlgebraicClosure κ/κ) →* D,
      Continuous s ∧ Function.RightInverse s π ∧ s (π φ) = φ := by
  classical
  let H := (Subgroup.zpowers φ⁻¹).topologicalClosure
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp (show IsCompact (H : Set D) from (Subgroup.isClosed_topologicalClosure _).isCompact)
  let f := π.comp H.subtype
  have hc : Continuous f := hp.comp continuous_subtype_val
  have ht : φ⁻¹ ∈ H := subset_closure (Subgroup.mem_zpowers _)
  have hd := dense _ hf
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply triv π φ⁻¹ hp hf _ (H.mul_mem x.property (H.inv_mem y.property))
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact he
  have hs : Function.Surjective f := by
    intro g
    exact closure_minimal (s := Set.range (fun n : ℕ => π (φ⁻¹) ^ n))
      (t := Set.range f) (by
        rintro _ ⟨n,rfl⟩
        exact ⟨⟨φ⁻¹ ^ n,H.pow_mem ht n⟩, map_pow π _ n⟩)
      (isCompact_range hc).isClosed (hd g)
  let e := MulEquiv.ofBijective f ⟨hi,hs⟩
  have hcl : IsClosedMap f := fun _ hs => (hs.isCompact.image hc).isClosed
  have hsc : Continuous e.symm :=
    (e.toEquiv.toHomeomorphOfContinuousClosed hc hcl).symm.continuous
  let s := H.subtype.comp e.symm.toMonoidHom
  have hcs : Continuous s := continuous_subtype_val.comp hsc
  have ht' : s (π φ) = φ := by
    have h : s (π (φ⁻¹)) = φ⁻¹ := congrArg Subtype.val (e.symm_apply_apply (⟨φ⁻¹,ht⟩ : H))
    rw [map_inv,map_inv] at h
    exact inv_injective h
  refine ⟨s,⟨hcs,fun g => e.apply_symm_apply g,ht'⟩,?_⟩
  rintro s' ⟨hc',_,hφ⟩
  apply DFunLike.coe_injective
  apply hd.equalizer hc' hcs
  funext n
  simp only [Function.comp_apply,map_pow,map_inv,hφ,ht']

end RF
