import Mathlib

namespace V1Assembly

theorem localProjection (G W : Type) [Group G] [TopologicalSpace G] [AddCommGroup W]
    [Module ℂ W] (K : Subgroup G) (hK : IsCompact (K : Set G)) (π : Representation ℂ G W)
    (hs : ∀ x : W, IsLocallyConstant (fun a => π a x)) (S : Set W) (y : W)
    (hy : y ∈ Submodule.span ℂ S) (hfix : ∀ k ∈ K, π k y = y) :
    y ∈ Submodule.span ℂ {z | (∀ k ∈ K, π k z = z) ∧
      ∃ s ∈ S, z ∈ Submodule.span ℂ (Set.range (fun k : ↥K => π k.val s))} := by
  classical
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨t, ht, hyt⟩ := Submodule.mem_span_finite_of_mem_span hy
  let orb (i : ↥t) (k : ↥K) := π k.val i.val
  let oct (i : ↥t) : Finite (Set.range (orb i)) :=
    ((hs i.val).comp_continuous (continuous_subtype_val (p := fun x => x ∈ K))).range_finite.to_subtype
  let act (k : ↥K) (i : ↥t) := orb i k
  let A := ↥(Set.range act)
  let ev (a : A) (i : ↥t) : ↥(Set.range (orb i)) :=
    ⟨a.val i, by obtain ⟨k, hk⟩ := a.property; exact ⟨k, congrFun hk i⟩⟩
  let : Finite A := Finite.of_injective ev (by
    intro a b hab
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hab i)))
  let : Fintype A := Fintype.ofFinite A
  let : Nonempty A := ⟨⟨act 1, 1, rfl⟩⟩
  let shift (k : ↥K) (a : A) : A := ⟨fun i => π k.val (a.val i), by
    obtain ⟨u, hu⟩ := a.property
    refine ⟨k*u, ?_⟩
    rw [← hu]
    funext i
    change π (k.val*u.val) i.val = π k.val (π u.val i.val)
    rw [map_mul]
    rfl⟩
  have cancel (k : ↥K) (a : A) : shift k⁻¹ (shift k a) = a := by
    apply Subtype.ext
    funext i
    change π k.val⁻¹ (π k.val (a.val i)) = a.val i
    change (π k.val⁻¹ * π k.val) (a.val i) = a.val i
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  let perm (k : ↥K) : A ≃ A :=
    ⟨shift k, shift k⁻¹, cancel k, fun a => by simpa using cancel k⁻¹ a⟩
  let T := Submodule.span ℂ {z | (∀ k ∈ K, π k z = z) ∧
    ∃ s ∈ S, z ∈ Submodule.span ℂ (Set.range (fun k : ↥K => π k.val s))}
  have hsum (i : ↥t) : (∑ a : A, a.val i) ∈ T := by
    apply Submodule.subset_span
    refine ⟨?_, i.val, ht i.property, ?_⟩
    · intro k hk
      rw [map_sum]
      exact (perm ⟨k, hk⟩).sum_comp (fun a : A => a.val i)
    · apply Submodule.sum_mem
      intro a _
      apply Submodule.subset_span
      obtain ⟨u, hu⟩ := a.property
      exact ⟨u, congrFun hu i⟩
  have hyt' : y ∈ Submodule.span ℂ (Set.range (fun i : ↥t => i.val)) := by
    simpa using hyt
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hyt'
  have ha (a : A) : ∑ i : ↥t, c i • a.val i = y := by
    obtain ⟨k, hk⟩ := a.property
    rw [← hk]
    have eq := congrArg (π k.val) hc
    simp only [map_sum, map_smul, hfix k.val k.property] at eq
    exact eq
  have hcard : (Fintype.card A : ℂ) • y ∈ T := by
    have eql : (Fintype.card A : ℂ) • y = ∑ a : A, ∑ i : ↥t, c i • a.val i := by
      simp only [ha]
      simp [Nat.cast_smul_eq_nsmul]
    rw [eql, Finset.sum_comm]
    apply Submodule.sum_mem
    intro i _
    rw [← Finset.smul_sum]
    exact T.smul_mem _ (hsum i)
  have hn : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn] using T.smul_mem (Fintype.card A : ℂ)⁻¹ hcard

#print axioms localProjection

end V1Assembly
