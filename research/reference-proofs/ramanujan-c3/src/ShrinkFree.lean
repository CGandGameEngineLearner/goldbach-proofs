import AdelicDisconnected
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [T2Space A] [TotallyDisconnectedSpace A]

theorem shrink_open (K : BundleLevel A) (U : Set A) (ho : IsOpen U) (he : 1 ∈ U) :
    ∃ L : BundleLevel A, L.group ≤ K.group ∧ (L.group : Set A) ⊆ U := by
  let : CompactSpace K.group := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage (continuous_subtype_val (p := fun x => x ∈ K.group))) (show (1 : K.group) ∈ _ from he)
  let B := N.toOpenSubgroup
  let L : BundleLevel A := {
    group := B.toSubgroup.map K.group.subtype
    op := K.op.isOpenMap_subtype_val _ B.isOpen
    compact := B.isClosed.isCompact.image continuous_subtype_val
  }
  refine ⟨L,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩
    exact hN hx

theorem shrink_free (K : BundleLevel A) (Γ : Subgroup A) (hd : DiscreteTopology Γ) :
    ∃ L : BundleLevel A, L.group ≤ K.group ∧ ∀ g ∈ Γ, g ∈ L.group → g = 1 := by
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  have h : (1 : A) ∈ U := by
    change (1 : Γ) ∈ Subtype.val ⁻¹' U
    rw [he]
    exact rfl
  obtain ⟨L,hL,hl⟩ := shrink_open K U ho h
  refine ⟨L,hL,fun g hg h' => ?_⟩
  have e : (⟨g,hg⟩ : Γ) ∈ Subtype.val ⁻¹' U := hl h'
  rw [he] at e
  exact congrArg Subtype.val (show (⟨g,hg⟩ : Γ) = 1 from e)
