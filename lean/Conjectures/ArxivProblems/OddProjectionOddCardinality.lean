import Mathlib

theorem Conjectures.ArxivProblems.OddProjectionOddCardinality : (∀ S : Set (EuclideanSpace ℝ (Fin 3)), S.Finite → Odd S.ncard → ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧ Odd (Set.image (fun p => inner ℝ p u) S).ncard) := by
  intro S hf ho
  let E := EuclideanSpace ℝ (Fin 3)
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  let D : Set E := (fun z : E × E => z.1 - z.2) '' (S ×ˢ S)
  let T : Set E := insert v D \ {0}
  have tf : T.Finite := (((hf.prod hf).image _).insert v).diff
  letI : Finite T := tf.to_subtype
  let M : T → Submodule ℝ E := fun x => LinearMap.ker (innerSL ℝ x.val).toLinearMap
  obtain ⟨u,hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top M (by
    intro i e
    have w : i.val ∈ M i := by rw [e]; trivial
    have t : inner ℝ i.val i.val = 0 := w
    exact i.property.2 (Set.mem_singleton_iff.mpr (inner_self_eq_zero.mp t)))
  have hn : ∀ x ∈ T, inner ℝ x u ≠ 0 := fun x h => hu ⟨x,h⟩
  refine ⟨u, ?_, ?_⟩
  · have hv' := hn v ⟨Set.mem_insert _ _, hv⟩
    rintro rfl
    exact hv' (by simp)
  · have hi : Set.InjOn (fun p => inner ℝ p u) S := by
      intro x hx y hy h
      by_contra e
      have w : x-y ∈ D := ⟨(x,y), ⟨hx,hy⟩,rfl⟩
      apply hn (x-y) ⟨Set.mem_insert_of_mem _ w, sub_ne_zero.mpr e⟩
      rw [inner_sub_left, sub_eq_zero]
      exact h
    rw [hi.ncard_image]
    exact ho
