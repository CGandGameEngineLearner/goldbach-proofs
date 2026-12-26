import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferDiagidQuadNonneg : (∀ {s : Finset ℕ} (x : Conjectures.Bsd.SeedC03.QCol ℕ), 0 ≤ (Conjectures.Bsd.SeedC03.HMat.diagId s).quad x) := by
  intro s x
  have quad_eq : ∀ x : Conjectures.Bsd.SeedC03.QCol ℕ, (Conjectures.Bsd.SeedC03.HMat.diagId s).quad x =
      ∑ i ∈ s, (star (x.toMatrix i ()) * x.toMatrix i ()).re := by
    intro x
    have entry : ∀ i j : ℕ, (Conjectures.Bsd.SeedC03.HMat.diagId s) i j =
        if i ∈ s ∧ i = j then 1 else 0 := by
      intro i j
      simp [Conjectures.Bsd.SeedC03.HMat.diagId, Conjectures.Bsd.SeedC03.QMat.diagId]
    have hmul : ∀ k : ℕ, (Conjectures.Bsd.SeedC03.QMat.adj x * (Conjectures.Bsd.SeedC03.HMat.diagId s).mat).toMatrix () k =
        if k ∈ s then star (x.toMatrix k ()) else 0 := by
      intro k
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
      simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, entry]
      by_cases hk : k ∈ s
      · rw [if_pos hk, finsum_eq_single _ k (fun k1 hk1 => by
          simp [show ¬(k1 ∈ s ∧ k1 = k) from fun h => hk1 h.2])]
        simp [hk]
      · rw [if_neg hk]
        apply finsum_eq_zero_of_forall_eq_zero
        intro k1
        by_cases h : k1 ∈ s ∧ k1 = k
        · exact absurd (h.2 ▸ h.1) hk
        · simp [h]
    simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.tr]
    rw [finsum_eq_single _ () (fun i hi => absurd (Subsingleton.elim i ()) hi),
      Conjectures.Bsd.SeedC03.QMat.mul_apply]
    simp only [hmul]
    rw [finsum_eq_sum_of_support_subset _ (fun k hk => by
      simp only [Function.mem_support, ne_eq] at hk
      by_cases hks : k ∈ s
      · exact hks
      · simp [hks] at hk)]
    have re_sum : ∀ (t : Finset ℕ) (f : ℕ → Quaternion ℝ),
        (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
      intro t f
      induction t using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]; simp
    rw [re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  rw [quad_eq]
  apply Finset.sum_nonneg
  intro i _
  rw [Quaternion.star_mul_self]
  simp [Quaternion.normSq_nonneg]
