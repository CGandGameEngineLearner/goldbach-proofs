import Mathlib

namespace AL

private theorem tube {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (c : G → Y) (hc : IsLocallyConstant c) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ g, ∀ x ∈ U, c (g*x) = c g := by
  let W := {p : G × G | c (p.1 * p.2) = c p.1}
  have hw : IsOpen W :=
    ((hc.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
      (hc.comp_continuous continuous_fst)) {u : Y × Y | u.1 = u.2}
  have hi : (Set.univ : Set G) ×ˢ ({1} : Set G) ⊆ W := by
    rintro ⟨g,x⟩ ⟨_,hx⟩
    change x = 1 at hx
    simp [W,hx]
  obtain ⟨A,U,_,hu,hA,hU,h⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hw hi
  exact ⟨U,hu,hU rfl,fun g x hx => h (Set.mk_mem_prod (hA (Set.mem_univ g)) hx)⟩

variable {Γ Y : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]

theorem pair (z : Γ → Γ → Y) (hz : IsLocallyConstant (Function.uncurry z)) :
    ∃ N : Subgroup Γ, N.Normal ∧ IsOpen (N : Set Γ) ∧ N.FiniteIndex ∧
      (∀ g h, ∀ x ∈ N, ∀ y ∈ N, z (g*x) (h*y) = z g h) := by
  obtain ⟨U,hu,h1,h⟩ := tube _ hz
  obtain ⟨A,B,ha,ha1,hb,hb1,hab⟩ := mem_nhds_prod_iff'.mp
    (hu.mem_nhds (show ((1 : Γ), (1 : Γ)) ∈ U from h1))
  obtain ⟨N,hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ha.inter hb) ⟨ha1,hb1⟩
  refine ⟨N.toSubgroup, inferInstance, N.isOpen, Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  intro g t x hx y hy
  exact h (g,t) (x,y) (hab ⟨(hn hx).1,(hn hy).2⟩)

theorem single (N : Subgroup Γ) (_hn : N.Normal) (ho : IsOpen (N : Set Γ))
    (c : Γ → Y) (hc : IsLocallyConstant c) :
    ∃ U : Subgroup Γ, U.Normal ∧ IsOpen (U : Set Γ) ∧ U.FiniteIndex ∧
      U ≤ N ∧ ∀ g, ∀ x ∈ U, c (g*x)=c g := by
  obtain ⟨V,hv,h1,h⟩ := tube _ hc
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.inter hv) ⟨N.one_mem,h1⟩
  exact ⟨U.toSubgroup, inferInstance, U.isOpen, Subgroup.finiteIndex_of_finite_quotient,
    fun _ hx => (hu hx).1,fun g x hx => h g x (hu hx).2⟩

end AL
