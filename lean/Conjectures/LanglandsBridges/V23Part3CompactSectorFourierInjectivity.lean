import Mathlib

theorem Conjectures.LanglandsBridges.V23Part3CompactSectorFourierInjectivity : (by
  classical
  exact
    ∀ (B X : Type) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
      [T2Space B] [CompactSpace B] [TotallyDisconnectedSpace B]
      (p : X → B) (f : X → ℂ) (P : Module.End ℂ (X → ℂ)),
      let twist := fun (χ : B →* ℂˣ) (x : X) => (χ (p x) : ℂ) * f x
      P f = f →
      (∀ χ : B →* ℂˣ, Continuous χ → P (twist χ) = 0 ∨ P (twist χ) = f) →
      (1 : B) ∉ closure (p '' Function.support f) → f = 0) := by
  classical
  intro B X _ _ _ _ _ _ p f P twist hf h hn
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := ProfiniteGrp.of B)
    (isClosed_closure (s := p '' Function.support f)).isOpen_compl hn
  let K : Subgroup B := N.toSubgroup
  let Q := B ⧸ K
  haveI : DiscreteTopology Q := QuotientGroup.discreteTopology N.isOpen
  let q := QuotientGroup.mk' K
  haveI : Finite Q := finite_of_compact_of_discrete
  letI := Fintype.ofFinite Q
  let D := Q →* ℂˣ
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q ℂ
  letI : Fintype D := Fintype.ofEquiv Q e.symm.toEquiv
  let F := fun χ : D => twist (χ.comp q)
  have hs : ∑ χ : D, F χ = 0 := by
    ext x
    simp only [Finset.sum_apply,F,twist,MonoidHom.comp_apply,Pi.zero_apply,← Finset.sum_mul]
    by_cases hx : f x = 0
    · simp [hx]
    have hq : q (p x) ≠ 1 := fun hq => hN ((QuotientGroup.eq_one_iff _).mp hq) (subset_closure ⟨x,hx,rfl⟩)
    obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ hq
    let z := q (p x)
    have ht := Equiv.sum_comp (Equiv.mulLeft χ) (fun u : D => (u z : ℂ))
    change (∑ u : D, (χ z : ℂ) * (u z : ℂ)) = ∑ u : D, (u z : ℂ) at ht
    rw [← Finset.mul_sum] at ht
    have hz : (χ z : ℂ) ≠ 1 := fun h => hχ (Units.ext h)
    exact mul_eq_zero_of_left ((mul_eq_zero.mp (show ((χ z : ℂ) - 1) * (∑ u : D, (u z : ℂ)) = 0 by rw [sub_mul,one_mul,ht,sub_self])).resolve_left (sub_ne_zero.mpr hz)) _
  let S := Finset.univ.filter fun χ : D => P (F χ) = f
  have h1 : (1 : D) ∈ S := by simp [S,F,show twist 1 = f by ext x; simp [twist],hf]
  have hsum : ∑ χ : D, P (F χ) = S.card • f := by
    rw [← Finset.sum_const]
    symm
    apply Eq.trans (b := ∑ χ ∈ S, P (F χ))
    · exact Finset.sum_congr rfl fun χ hχ => ((Finset.mem_filter.mp hχ).2).symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro χ hχ hh
    exact (h (χ.comp q) ((continuous_of_discreteTopology : Continuous χ).comp (show Continuous q from continuous_quot_mk))).resolve_right
      (fun he => hh (Finset.mem_filter.mpr ⟨hχ,he⟩))
  rw [← map_sum,hs,map_zero] at hsum
  exact (smul_eq_zero.mp hsum.symm).resolve_left (Finset.card_pos.mpr ⟨_,h1⟩).ne'
