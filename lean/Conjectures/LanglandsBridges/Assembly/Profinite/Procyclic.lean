import Conjectures.LanglandsBridges.Assembly.Profinite.Period

noncomputable section
namespace DanusWeil.Places
variable (k : Type) [Field k] [Fintype k]
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [T2Space P] [TotallyDisconnectedSpace P]

/-- An element of a profinite group specifies a unique continuous representation
of the constant-field Galois group, with the geometric convention. -/
theorem constant_parameter (a : P) :
    ∃! h : G k →* P, Continuous h ∧ h (phi k) = a := by
  let : IsTopologicalGroup (G k) := inferInstanceAs
    (IsTopologicalGroup (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  let : T2Space (G k) := inferInstanceAs (T2Space (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  let : CompactSpace (G k) := absCompact k
  let H := (Subgroup.zpowers (phi k,a)).topologicalClosure
  let : CompactSpace H := isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  let p : ↥H →* G k := (MonoidHom.fst _ _).comp H.subtype
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have surj : Function.Surjective p := by
    intro x
    apply closure_minimal _ (isCompact_range hp).isClosed (dense_degree k x)
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨(phi k,a)^n,Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _)⟩,
      map_zpow (MonoidHom.fst (G k) P) (phi k,a) n⟩
  have inj : Function.Injective p := by
    apply (injective_iff_map_eq_one p).mpr
    rintro ⟨⟨x,y⟩,h⟩ (e : x = 1)
    subst x
    suffices y = 1 from Subtype.ext (Prod.ext rfl this)
    by_contra hn
    obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := y)) (show (1 : P) ∈ ({y} : Set P)ᶜ from Ne.symm hn)
    let K := N.toOpenSubgroup.toSubgroup
    have : K.FiniteIndex := N.toOpenSubgroup.finiteIndex_of_finite_quotient
    have : K.Normal := N.isNormal'
    obtain ⟨V,hV,h1,hpow⟩ := degree_neighbourhood k K.index Subgroup.index_pos
    have hy : IsOpen {b : P | b ∈ K}ᶜ := N.toOpenSubgroup.isClosed.isOpen_compl
    obtain ⟨z,⟨hz,hyz⟩,n,rfl⟩ := mem_closure_iff.mp h _
      (hV.prod hy) ⟨h1,fun he => hN he rfl⟩
    change ((phi k,a)^n).1 ∈ V at hz
    rw [show ((phi k,a)^n).1 = phi k ^ n from map_zpow (MonoidHom.fst (G k) P) (phi k,a) n] at hz
    obtain ⟨q,hq⟩ := (hpow n).mp hz
    apply hyz
    change ((phi k,a)^n).2 ∈ K
    rw [show ((phi k,a)^n).2 = a ^ n from map_zpow (MonoidHom.snd (G k) P) (phi k,a) n,hq,zpow_mul,zpow_natCast]
    exact K.zpow_mem (K.pow_index_mem a) q
  let e := MulEquiv.ofBijective p ⟨inj,surj⟩
  have hc : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hp).symm.continuous
  let f := ((MonoidHom.snd _ _).comp H.subtype).comp e.symm.toMonoidHom
  have cf : Continuous f := continuous_snd.comp (continuous_subtype_val.comp hc)
  have ev : f (phi k) = a := by
    let z : H := ⟨(phi k,a),Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩
    change (e.symm (e z)).val.2 = a
    rw [e.symm_apply_apply]
  refine ⟨f,⟨cf,ev⟩,?_⟩
  rintro g ⟨hcg,hg⟩
  ext x
  exact closure_minimal (s := (Subgroup.zpowers (phi k) : Set (G k)))
    (by rintro _ ⟨n,rfl⟩;change g _ = f _; rw [map_zpow,map_zpow,hg,ev])
    (isClosed_eq hcg cf) (dense_degree k x)
#print axioms constant_parameter
end DanusWeil.Places
