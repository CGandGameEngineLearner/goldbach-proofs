import Mathlib
import Conjectures.Bsd.ClosureBrktExclude

theorem Conjectures.Bsd.ClosureC15GradedZeroTestDecomposition : (∀ (D : Type) (R : Type 1) [AddCommGroup D] [DecidableEq D] [CommRing R] (A : D → AddSubgroup R) [SetLike.GradedMonoid A], (∀ (S : Type 1) [CommRing S] (f : (DirectSum D (fun t : D => ↥(A t))) →+* S), ∃ V : D → R → S → Prop, (∀ (d : D) (x : R) (a : S), V d x a ↔ ∃ hx : x ∈ A d, f (DirectSum.of (fun t : D => ↥(A t)) d ⟨x, hx⟩) = a) ∧ (∀ (d : D) (x : R) (a b : S), V d x a → V d x b → a = b) ∧ (∀ d : D, V d 0 0) ∧ V 0 1 1 ∧ (∀ (d : D) (x : R) (a : S), V d x a → V d (-x) (-a)) ∧ (∀ (d : D) (x y : R) (a b : S), V d x a → V d y b → V d (x + y) (a + b)) ∧ (∀ (d e : D) (x y : R) (a b : S), V d x a → V e y b → V (d + e) (x * y) (a * b)) ∧ (∀ (t : D) (a : R), a ∈ A t → ∃ b : S, V t a b)) ∧ (∀ (I : Type) [Fintype I] (g : I → (DirectSum D (fun t : D => ↥(A t)))) (p : (DirectSum D (fun t : D => ↥(A t))) →+ R) (x : R), (∀ (S : Type 1) [CommRing S] (f : (DirectSum D (fun t : D => ↥(A t))) →+* S), (∀ i : I, f (g i) = 0) → ∃ a : (DirectSum D (fun t : D => ↥(A t))), p a = x ∧ f a = 0) → ∃ r : I → (DirectSum D (fun t : D => ↥(A t))), x = (Finset.univ.sum fun i : I => p (g i * r i))) ∧ (∀ (d : D) (x : R) (I : Type) [Fintype I] (e : I → D) (y : I → R), (∀ (S : Type 1) [CommRing S] (V : D → R → S → Prop), (∀ (d : D) (x : R) (a b : S), V d x a → V d x b → a = b) → (∀ d : D, V d 0 0) → V 0 1 1 → (∀ (d : D) (x : R) (a : S), V d x a → V d (-x) (-a)) → (∀ (d : D) (x y : R) (a b : S), V d x a → V d y b → V d (x + y) (a + b)) → (∀ (d e : D) (x y : R) (a b : S), V d x a → V e y b → V (d + e) (x * y) (a * b)) → (∀ (t : D) (a : R), a ∈ A t → ∃ b : S, V t a b) → (∀ (i : I) (a : S), V (e i) (y i) a → a = 0) → V d x 0) → ∃ z : I → R, (∀ i : I, z i ∈ A (d - e i)) ∧ x = (Finset.univ.sum fun i : I => y i * z i))) := by
  classical
  intro D R _ _ _ A _
  let coeffHom (d : D) : DirectSum D (fun t : D => ↥(A t)) →+ R :=
    { toFun := fun x => (x d : R)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC1 : ∀ (S : Type 1) [CommRing S] (f : DirectSum D (fun t : D => ↥(A t)) →+* S),
      ∃ V : D → R → S → Prop,
        (∀ (d : D) (x : R) (a : S), V d x a ↔ ∃ hx : x ∈ A d, f ((DirectSum.of (fun t : D => ↥(A t))) d ⟨x, hx⟩) = a) ∧
        (∀ (d : D) (x : R) (a b : S), V d x a → V d x b → a = b) ∧
        (∀ d : D, V d 0 0) ∧
        V 0 1 1 ∧
        (∀ (d : D) (x : R) (a : S), V d x a → V d (-x) (-a)) ∧
        (∀ (d : D) (x y : R) (a b : S), V d x a → V d y b → V d (x + y) (a + b)) ∧
        (∀ (d e : D) (x y : R) (a b : S), V d x a → V e y b → V (d + e) (x * y) (a * b)) ∧
        (∀ (t : D) (a : R), a ∈ A t → ∃ b : S, V t a b) := by
    intro S _ f
    refine ⟨fun d x a => ∃ hx : x ∈ A d, f ((DirectSum.of (fun t : D => ↥(A t))) d ⟨x, hx⟩) = a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d x a
      exact Iff.rfl
    · rintro d x _ _ ⟨hx, rfl⟩ ⟨_, rfl⟩
      rfl
    · intro d
      refine ⟨zero_mem _, ?_⟩
      change f ((DirectSum.of (fun t : D => ↥(A t))) d 0) = 0
      rw [map_zero, map_zero]
    · exact ⟨SetLike.one_mem_graded A, map_one f⟩
    · intro d x a ha
      obtain ⟨hx, rfl⟩ := ha
      refine ⟨neg_mem hx, ?_⟩
      rw [← map_neg, ← map_neg]
      rfl
    · intro d x y a b ha hb
      obtain ⟨hx, rfl⟩ := ha
      obtain ⟨hy, rfl⟩ := hb
      refine ⟨add_mem hx hy, ?_⟩
      rw [← map_add, ← map_add]
      rfl
    · intro d e x y a b ha hb
      obtain ⟨hx, rfl⟩ := ha
      obtain ⟨hy, rfl⟩ := hb
      refine ⟨SetLike.GradedMul.mul_mem hx hy, ?_⟩
      rw [← map_mul, DirectSum.of_mul_of]
      rfl
    · intro t a ha
      exact ⟨f ((DirectSum.of (fun t : D => ↥(A t))) t ⟨a, ha⟩), ha, rfl⟩
  have hconseq : ∀ {S : Type 1} [CommRing S] {ι : Type} [Fintype ι] (g : ι → S) (p : S →+ R) {x : R},
      (∀ (T : Type 1) [CommRing T] (f : S →+* T),
        (∀ i : ι, f (g i) = 0) → ∃ a, p a = x ∧ f a = 0) →
      ∃ r : ι → S, x = ∑ i, p (g i * r i) := by
    intro S _ ι _ g p x h
    let I : Ideal S := Submodule.span S (Set.range g)
    obtain ⟨a, ha, h0⟩ := h _ (Ideal.Quotient.mk I) fun i =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    refine ⟨r, ?_⟩
    rw [← ha, ← hr, map_sum]
    exact Finset.sum_congr rfl (fun i _ => congrArg p (mul_comm _ _))
  have hfactor : ∀ (d e : D) (y : R) (r : DirectSum D (fun t : D => ↥(A t))),
      ∃ z, z ∈ A (d - e) ∧
        coeffHom d ((if h : y ∈ A e then (DirectSum.of (fun t : D => ↥(A t))) e ⟨y, h⟩ else 0) * r) = y * z := by
    intro d e y r
    classical
    by_cases hy : y ∈ A e
    · refine ⟨_, (r (d - e)).property, ?_⟩
      rw [dite_eq_left hy]
      have h := DirectSum.coe_of_mul_apply_add A (i := e) ⟨y, hy⟩ r (d - e)
      rw [add_sub_cancel] at h
      exact h
    · exact ⟨0, zero_mem _, by rw [dite_eq_right hy, zero_mul, map_zero, mul_zero]⟩
  refine ⟨hC1, ?_, ?_⟩
  · intro I _ g p x hhyp
    exact hconseq g p hhyp
  · intro d x I _ e y htest
    let g : I → DirectSum D (fun t : D => ↥(A t)) := fun i =>
      if h : y i ∈ A (e i) then (DirectSum.of (fun t : D => ↥(A t))) (e i) ⟨y i, h⟩ else 0
    obtain ⟨r, hr⟩ := hconseq g (coeffHom d) (x := x) (by
      intro S _ f hf
      obtain ⟨V, hiff, h2, h3, h4, h5, h6, h7, h8⟩ := hC1 S f
      have hgzero : ∀ (i : I) (a : S), V (e i) (y i) a → a = 0 := by
        intro i a ha
        obtain ⟨hi, hval⟩ := (hiff (e i) (y i) a).mp ha
        rw [← hval]
        have heq : g i = (DirectSum.of (fun t : D => ↥(A t))) (e i) ⟨y i, hi⟩ := by
          simp [g, hi]
        rw [← heq]
        exact hf i
      have hv0 := htest S V h2 h3 h4 h5 h6 h7 h8 hgzero
      obtain ⟨hx, hf0⟩ := (hiff d x 0).mp hv0
      refine ⟨(DirectSum.of (fun t : D => ↥(A t))) d ⟨x, hx⟩, ?_, hf0⟩
      change ((DirectSum.of (fun t : D => ↥(A t))) d ⟨x, hx⟩ d).val = x
      rw [DirectSum.of_eq_same])
    have hi := fun i => hfactor d (e i) (y i) (r i)
    exact ⟨fun i => (hi i).choose, fun i => (hi i).choose_spec.1,
      hr.trans (Finset.sum_congr rfl fun i _ => (hi i).choose_spec.2)⟩
