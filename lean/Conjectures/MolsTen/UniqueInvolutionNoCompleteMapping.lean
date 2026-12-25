import Mathlib

theorem Conjectures.MolsTen.UniqueInvolutionNoCompleteMapping : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (a : G), a ≠ 0 → a + a = 0 → (∀ b : G, b + b = 0 → b = 0 ∨ b = a) → ∀ φ : G → G, (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → ¬ (∀ r₁ r₂ : G, φ r₁ - r₁ = φ r₂ - r₂ → r₁ = r₂) := by
  intro G _ _ _ a ha haa huniq φ hφ hθ
  classical
  have hsum_pair : ∑ x ∈ Finset.univ.filter (fun x : G => x ≠ -x), x = 0 := by
    apply Finset.sum_involution (s := Finset.univ.filter (fun x : G => x ≠ -x))
      (f := fun x : G => x) (fun x _ => -x)
    · intro x _
      exact add_neg_cancel x
    · intro x hx _
      have hx' : x ≠ -x := (Finset.mem_filter.mp hx).2
      intro h
      exact hx' h.symm
    · intro x hx
      have hx' : x ≠ -x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ (-x), ?_⟩
      rw [neg_neg]
      intro h
      exact hx' h.symm
    · intro x _
      exact neg_neg x
  have hfilter : Finset.univ.filter (fun x : G => ¬ x ≠ -x) = {0, a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hxx : x + x = 0 := by
        have h := congrArg (fun y : G => y + x) hx
        simp only [neg_add_cancel] at h
        exact h
      exact huniq x hxx
    · intro hx
      rcases hx with rfl | rfl
      · exact (neg_zero).symm
      · exact eq_neg_of_add_eq_zero_left haa
  have hsum_total : ∑ x : G, x = a := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : G => x ≠ -x) (fun x : G => x)
    rw [hsum_pair, hfilter] at hsplit
    have hpair : ∑ x ∈ ({0, a} : Finset G), x = a := by
      rw [Finset.sum_pair (Ne.symm ha)]
      simp
    rw [hpair] at hsplit
    simpa using hsplit.symm
  have hbijφ : Function.Bijective φ :=
    Finite.injective_iff_bijective.mp (fun r₁ r₂ h => hφ r₁ r₂ h)
  have hbijθ : Function.Bijective (fun r : G => φ r - r) :=
    Finite.injective_iff_bijective.mp (fun r₁ r₂ h => hθ r₁ r₂ h)
  have hφsum : ∑ r : G, φ r = ∑ r : G, r :=
    Fintype.sum_equiv (Equiv.ofBijective φ hbijφ) _ _ (fun r => rfl)
  have hθsum : ∑ r : G, (φ r - r) = ∑ r : G, r :=
    Fintype.sum_equiv (Equiv.ofBijective (fun r : G => φ r - r) hbijθ) _ _
      (fun r => rfl)
  have hsub : ∑ r : G, (φ r - r) = (∑ r : G, φ r) - ∑ r : G, r :=
    Finset.sum_sub_distrib φ (fun r : G => r)
  rw [hsub, hφsum, hsum_total] at hθsum
  exact ha (by simpa using hθsum.symm)
