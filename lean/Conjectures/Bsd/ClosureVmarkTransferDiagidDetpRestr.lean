import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferDiagidDetpRestr : (∀ {s : Finset ℕ}, ((Conjectures.Bsd.SeedC03.HMat.diagId s).restr s).detP = 1) := by
  intro s
  have hrestr : (Conjectures.Bsd.SeedC03.HMat.diagId s).restr s = 1 := by
    apply Conjectures.Bsd.SeedC03.HMat.ext_apply
    intro i j
    have e1 : ((Conjectures.Bsd.SeedC03.HMat.diagId s).restr s) i j = if i = j then 1 else 0 := by
      show ((Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : s → ℕ) * (Conjectures.Bsd.SeedC03.HMat.diagId s).mat *
        (Conjectures.Bsd.SeedC03.QMat.select (Subtype.val : s → ℕ)).adj :
        Conjectures.Bsd.SeedC03.QMat s s).toMatrix i j) = _
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
        finsum_eq_single _ j.val (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
            show ¬(j.val = k) from fun h => hk h.symm])]
      simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.select_apply,
        if_true, star_one, mul_one]
      rw [Conjectures.Bsd.SeedC03.QMat.mul_apply,
        finsum_eq_single _ i.val (fun k hk => by
          simp [Conjectures.Bsd.SeedC03.QMat.select_apply,
            show ¬(i.val = k) from fun h => hk h.symm])]
      rw [Conjectures.Bsd.SeedC03.QMat.select_apply, Conjectures.Bsd.SeedC03.HMat.mat_diagId,
        Conjectures.Bsd.SeedC03.QMat.diagId_apply]
      simp only [if_true, one_mul, i.property, true_and, Subtype.ext_iff]
    have e2 : (1 : Conjectures.Bsd.SeedC03.HMat s) i j = if i = j then 1 else 0 := by
      show ((1 : Conjectures.Bsd.SeedC03.HMat s).mat.toMatrix i j) = _
      rw [Conjectures.Bsd.SeedC03.HMat.mat_one, Conjectures.Bsd.SeedC03.QMat.one_apply]
    rw [e1, e2]
  rw [hrestr]
  have hpos : (1 : Conjectures.Bsd.SeedC03.HMat s).PosDef := by
    intro x hx0
    have quad_eq : (1 : Conjectures.Bsd.SeedC03.HMat s).quad x =
        ∑ i : s, (star (x.toMatrix i ()) * x.toMatrix i ()).re := by
      have entry : ∀ i j : s, (1 : Conjectures.Bsd.SeedC03.HMat s) i j =
          if i = j then 1 else 0 := by
        intro i j
        show ((1 : Conjectures.Bsd.SeedC03.HMat s).mat.toMatrix i j) = _
        rw [Conjectures.Bsd.SeedC03.HMat.mat_one, Conjectures.Bsd.SeedC03.QMat.one_apply]
      have hmul : ∀ k : s,
          (Conjectures.Bsd.SeedC03.QMat.adj x * (1 : Conjectures.Bsd.SeedC03.HMat s).mat).toMatrix () k =
          star (x.toMatrix k ()) := by
        intro k
        rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
        simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, entry]
        rw [finsum_eq_single _ k (fun k1 hk1 => by
          simp [show ¬(k1 = k) from hk1])]
        simp
      simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.tr]
      rw [finsum_eq_single _ () (fun i hi => absurd (Subsingleton.elim i ()) hi),
        Conjectures.Bsd.SeedC03.QMat.mul_apply]
      simp only [hmul]
      rw [finsum_eq_sum_of_support_subset _ (fun k _ => Finset.mem_univ k)]
      have re_sum : ∀ (w : Finset s) (f : s → Quaternion ℝ),
          (∑ i ∈ w, f i).re = ∑ i ∈ w, (f i).re := by
        intro w f
        induction w using Finset.induction with
        | empty => simp
        | insert a w hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]; simp
      exact re_sum _ _
    rw [quad_eq]
    apply Finset.sum_pos'
    · intro i _
      rw [Quaternion.star_mul_self]
      simp [Quaternion.normSq_nonneg]
    · obtain ⟨i, hi⟩ : ∃ i, x.toMatrix i () ≠ 0 := by
        by_contra h
        push_neg at h
        apply hx0
        apply Conjectures.Bsd.SeedC03.QMat.ext
        intro i j
        cases j
        simp [h i]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [Quaternion.star_mul_self]
      simp
      exact lt_of_le_of_ne Quaternion.normSq_nonneg (by
        intro h
        apply hi
        exact Quaternion.normSq_eq_zero.mp h.symm)
  have hgdet : (1 : Conjectures.Bsd.SeedC03.QMat s s).gdet = 1 := by
    have hc : (1 : Conjectures.Bsd.SeedC03.QMat s s).colMap = 1 :=
      LinearMap.ext fun x => by show (1 : Conjectures.Bsd.SeedC03.QMat s s) * x = x; exact Conjectures.Bsd.SeedC03.QMat.one_mul x
    simp [Conjectures.Bsd.SeedC03.QMat.gdet, hc]
  simp [Conjectures.Bsd.SeedC03.HMat.detP, hpos, Conjectures.Bsd.SeedC03.HMat.det, hgdet]
