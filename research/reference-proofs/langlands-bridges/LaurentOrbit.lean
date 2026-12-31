import Mathlib

namespace LiuEisenstein

theorem finiteShiftOrbit {R M A : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [CommGroup A] [Group.FG A] (f : A → M)
    (recurrence : ∀ a : A, ∃ (n : ℕ) (c : Fin n → R), 0 < n ∧
      ∀ b, f (a^n * b) = ∑ i, c i • f (a^i.val * b)) :
    (Submodule.span R (Set.range f)).FG := by
  classical
  have reduce (s : Set A) (hs : s.Finite) :
      ∃ t : Set A, t.Finite ∧ ∀ (b : A) (L : Submodule R M),
        (∀ y ∈ t, f (y*b) ∈ L) → ∀ x ∈ Submonoid.closure s, f (x*b) ∈ L := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      refine ⟨{1}, Set.finite_singleton _, fun b L h x hx => ?_⟩
      rw [Submonoid.closure_empty, Submonoid.mem_bot] at hx
      exact hx.symm ▸ h 1 (Set.mem_singleton _)
    | @insert a s _ _ ih =>
      obtain ⟨t,ht,red⟩ := ih
      obtain ⟨n,c,_,recn⟩ := recurrence a
      let B := Set.range (fun i : Fin n => a ^ i.val)
      refine ⟨(fun z : A × A => z.1 * z.2) '' (t ×ˢ B),
        (ht.prod (Set.finite_range _)).image _, ?_⟩
      intro b L h x hx
      rw [← Set.singleton_union, Submonoid.closure_union, Submonoid.mem_sup] at hx
      obtain ⟨u,hu,v,hv,rfl⟩ := hx
      obtain ⟨m,rfl⟩ := Submonoid.mem_closure_singleton.mp hu
      clear hu
      rw [mul_assoc]
      induction m using Nat.strong_induction_on with
      | ind m step =>
        by_cases small : m < n
        · rw [mul_left_comm]
          apply red (a ^ m * b) L _ v hv
          intro y hy
          rw [← mul_assoc]
          exact h _ ⟨(y,a^m), ⟨hy,⟨⟨m,small⟩,rfl⟩⟩, rfl⟩
        · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
          rw [pow_add, mul_assoc, recn]
          apply L.sum_mem
          intro i _
          apply L.smul_mem
          rw [← mul_assoc, ← pow_add]
          exact step _ (Nat.add_lt_add_right i.isLt d)
  obtain ⟨s,top,hs⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG A))
  obtain ⟨t,ht,red⟩ := reduce s hs
  have eq : Submodule.span R (Set.range f) = Submodule.span R (f '' t) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.image_subset_range f t))
    rintro _ ⟨x,rfl⟩
    have h : ∀ y ∈ t, f (y * 1) ∈ Submodule.span R (f '' t) := by
      intro y hy
      rw [mul_one]
      exact Submodule.subset_span ⟨y,hy,rfl⟩
    change f x ∈ Submodule.span R (f '' t)
    simpa only [mul_one] using red 1 _ h x (by rw [top]; trivial)
  rw [eq]
  exact Submodule.fg_span (ht.image f)

#print axioms finiteShiftOrbit
end LiuEisenstein
