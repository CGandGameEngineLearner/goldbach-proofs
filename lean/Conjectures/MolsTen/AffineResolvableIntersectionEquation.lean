import Mathlib

theorem Conjectures.MolsTen.AffineResolvableIntersectionEquation : ∀ (v k mu b : ℕ) (A : Finset (Fin v)) (C : Fin b → Finset (Fin v)), A.card = k → (∀ i : Fin b, (C i).card = k) → (∀ i j : Fin b, i ≠ j → Disjoint (C i) (C j)) → Finset.univ.biUnion C = Finset.univ → (∀ i : Fin b, (A ∩ C i).card = mu) → mu * v = k * k := by
  intro v k mu b A C hA hC hdisj hcover hinter
  classical
  have hdisj' : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j → Disjoint (C i) (C j) := by
    intro i _ j _ hij
    exact hdisj i j hij
  have hbv : b * k = v := by
    have h := congrArg Finset.card hcover
    rw [Finset.card_biUnion hdisj'] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hsum : ∑ i : Fin b, (C i).card = b * k := by
      rw [Finset.sum_congr rfl (fun i _ => hC i), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum] at h
    exact h
  have hAeq : A = Finset.univ.biUnion (fun i : Fin b => A ∩ C i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter,
      true_and]
    constructor
    · intro hx
      have hx2 : x ∈ Finset.univ.biUnion C := by
        rw [hcover]
        exact Finset.mem_univ x
      rw [Finset.mem_biUnion] at hx2
      obtain ⟨i, _, hi⟩ := hx2
      exact ⟨i, hx, hi⟩
    · rintro ⟨i, hx, -⟩
      exact hx
  have hdisjA : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j →
      Disjoint (A ∩ C i) (A ∩ C j) := by
    intro i _ j _ hij
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hdisj i j hij)
  have hbk : b * mu = k := by
    have h := congrArg Finset.card hAeq
    rw [Finset.card_biUnion hdisjA, hA] at h
    have hsum : ∑ i : Fin b, (A ∩ C i).card = b * mu := by
      rw [Finset.sum_congr rfl (fun i _ => hinter i), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum] at h
    exact h.symm
  calc mu * v = mu * (b * k) := by rw [hbv]
    _ = (b * mu) * k := by ring
    _ = k * k := by rw [hbk]
