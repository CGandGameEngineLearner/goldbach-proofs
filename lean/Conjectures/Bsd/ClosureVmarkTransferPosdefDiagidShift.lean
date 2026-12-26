import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferPosdefDiagidShift : (∀ {s t : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) + A).PosDefOn t) := by
  intro s t A hst hA hpd
  have diagId_mul_apply : ∀ {κ : Type} (u : Finset ℕ) (A : Conjectures.Bsd.SeedC03.QMat ℕ κ)
      (i : ℕ) (j : κ), (Conjectures.Bsd.SeedC03.QMat.diagId u * A).toMatrix i j =
      if i ∈ u then A.toMatrix i j else 0 := by
    intro κ u A i j
    rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
    by_cases hi : i ∈ u
    · rw [if_pos hi, finsum_eq_single _ i (fun k hk => by
        simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hk.symm])]
      simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hi]
    · rw [if_neg hi]
      apply finsum_eq_zero_of_forall_eq_zero
      intro k
      by_cases h : i ∈ u ∧ i = k
      · exact absurd h.1 hi
      · simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, h]
  have mul_diagId_apply : ∀ {κ : Type} (A : Conjectures.Bsd.SeedC03.QMat κ ℕ) (u : Finset ℕ)
      (i : κ) (j : ℕ), (A * Conjectures.Bsd.SeedC03.QMat.diagId u).toMatrix i j =
      if j ∈ u then A.toMatrix i j else 0 := by
    intro κ A u i j
    rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
    by_cases hj : j ∈ u
    · rw [if_pos hj, finsum_eq_single _ j (fun k hk => by
        simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hk])]
      simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, hj]
    · rw [if_neg hj]
      apply finsum_eq_zero_of_forall_eq_zero
      intro k
      by_cases h : k ∈ u ∧ k = j
      · exact absurd (h.2 ▸ h.1) hj
      · simp [Conjectures.Bsd.SeedC03.QMat.diagId_apply, h]
  have adj_diagId : ∀ (u : Finset ℕ), (Conjectures.Bsd.SeedC03.QMat.diagId u).adj = Conjectures.Bsd.SeedC03.QMat.diagId u := by
    intro u
    apply Conjectures.Bsd.SeedC03.QMat.ext
    intro i j
    rw [Conjectures.Bsd.SeedC03.QMat.adj_apply, Conjectures.Bsd.SeedC03.QMat.diagId_apply,
      Conjectures.Bsd.SeedC03.QMat.diagId_apply]
    by_cases h : i = j
    · subst j; split <;> simp
    · simp [h, Ne.symm h]
  have quad_trunc : ∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ} (x : Conjectures.Bsd.SeedC03.QCol ℕ),
      A.On s → A.quad x = A.quad (Conjectures.Bsd.SeedC03.QMat.diagId s * x) := by
    intro s A x hA
    have h1 : Conjectures.Bsd.SeedC03.QMat.diagId s * A.mat = A.mat := by
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rw [diagId_mul_apply]
      by_cases hi : i ∈ s
      · simp [hi]
      · simp only [hi, if_false]
        by_contra hne
        exact hi (hA.1 (fun h => hne h.symm))
    have h2 : A.mat * Conjectures.Bsd.SeedC03.QMat.diagId s = A.mat := by
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rw [mul_diagId_apply]
      by_cases hj : j ∈ s
      · simp [hj]
      · simp only [hj, if_false]
        by_contra hne
        exact hj (hA.2 (fun h => hne h.symm))
    simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.adj_mul,
      adj_diagId]
    conv_lhs => rw [← h1, ← h2]
    simp only [Conjectures.Bsd.SeedC03.QMat.mul_assoc]
  have posdef_union : ∀ {s t : Finset ℕ} {A B' : Conjectures.Bsd.SeedC03.HMat ℕ},
      A.PosDefOn s → B'.PosDefOn t → A.On s → B'.On t →
      (A + B').PosDefOn (s ∪ t) := by
    intro s t A B' ha hb has hbt x hx hx0
    rw [Conjectures.Bsd.SeedC03.HMat.add_quad, quad_trunc x has, quad_trunc x hbt]
    have hrows : ∀ (u : Finset ℕ), (Conjectures.Bsd.SeedC03.QMat.diagId u * x).Rows u := by
      intro u i j hij
      by_contra hi
      apply hij
      rw [diagId_mul_apply]
      simp [hi]
    have hnn : ∀ {u : Finset ℕ} {C : Conjectures.Bsd.SeedC03.HMat ℕ}, C.PosDefOn u →
        0 ≤ C.quad (Conjectures.Bsd.SeedC03.QMat.diagId u * x) := by
      intro u C hC
      by_cases hy : Conjectures.Bsd.SeedC03.QMat.diagId u * x = 0
      · rw [hy]; simp
      · exact (hC (hrows u) hy).le
    have hpos : 0 < A.quad (Conjectures.Bsd.SeedC03.QMat.diagId s * x) ∨
        0 < B'.quad (Conjectures.Bsd.SeedC03.QMat.diagId t * x) := by
      by_cases hy : Conjectures.Bsd.SeedC03.QMat.diagId s * x = 0
      · right
        apply hb (hrows t)
        intro hz
        apply hx0
        apply Conjectures.Bsd.SeedC03.QMat.ext
        intro i j
        cases j
        by_cases hi : i ∈ s
        · have := congrFun (congrFun (congrArg Conjectures.Bsd.SeedC03.QMat.toMatrix hy) i) ()
          simp only [diagId_mul_apply, hi, if_true] at this
          simpa using this
        · by_cases hit : i ∈ t
          · have := congrFun (congrFun (congrArg Conjectures.Bsd.SeedC03.QMat.toMatrix hz) i) ()
            simp only [diagId_mul_apply, hit, if_true] at this
            simpa using this
          · by_contra hne
            exact absurd (hx hne) (by simp [hi, hit])
      · exact Or.inl (ha (hrows s) hy)
    rcases hpos with h | h
    · exact add_pos_of_pos_of_nonneg h (hnn hb)
    · exact add_pos_of_nonneg_of_pos (hnn ha) h
  have diagid_pd : ∀ (u : Finset ℕ), (Conjectures.Bsd.SeedC03.HMat.diagId u).PosDefOn u := by
    intro u x hx hx0
    have quad_eq : (Conjectures.Bsd.SeedC03.HMat.diagId u).quad x =
        ∑ i ∈ u, (star (x.toMatrix i ()) * x.toMatrix i ()).re := by
      have entry : ∀ i j : ℕ, (Conjectures.Bsd.SeedC03.HMat.diagId u) i j =
          if i ∈ u ∧ i = j then 1 else 0 := by
        intro i j
        simp [Conjectures.Bsd.SeedC03.HMat.diagId, Conjectures.Bsd.SeedC03.QMat.diagId]
      have hmul : ∀ k : ℕ,
          (Conjectures.Bsd.SeedC03.QMat.adj x * (Conjectures.Bsd.SeedC03.HMat.diagId u).mat).toMatrix () k =
          if k ∈ u then star (x.toMatrix k ()) else 0 := by
        intro k
        rw [Conjectures.Bsd.SeedC03.QMat.mul_apply]
        simp only [Conjectures.Bsd.SeedC03.QMat.adj_apply, entry]
        by_cases hk : k ∈ u
        · rw [if_pos hk, finsum_eq_single _ k (fun k1 hk1 => by
            simp [show ¬(k1 ∈ u ∧ k1 = k) from fun h => hk1 h.2])]
          simp [hk]
        · rw [if_neg hk]
          apply finsum_eq_zero_of_forall_eq_zero
          intro k1
          by_cases h : k1 ∈ u ∧ k1 = k
          · exact absurd (h.2 ▸ h.1) hk
          · simp [h]
      simp only [Conjectures.Bsd.SeedC03.HMat.quad, Conjectures.Bsd.SeedC03.QMat.tr]
      rw [finsum_eq_single _ () (fun i hi => absurd (Subsingleton.elim i ()) hi),
        Conjectures.Bsd.SeedC03.QMat.mul_apply]
      simp only [hmul]
      rw [finsum_eq_sum_of_support_subset _ (fun k hk => by
        simp only [Function.mem_support, ne_eq] at hk
        by_cases hks : k ∈ u
        · exact hks
        · simp [hks] at hk)]
      have re_sum : ∀ (w : Finset ℕ) (f : ℕ → Quaternion ℝ),
          (∑ i ∈ w, f i).re = ∑ i ∈ w, (f i).re := by
        intro w f
        induction w using Finset.induction with
        | empty => simp
        | insert a w hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]; simp
      rw [re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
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
      refine ⟨i, hx hi, ?_⟩
      rw [Quaternion.star_mul_self]
      simp
      exact lt_of_le_of_ne Quaternion.normSq_nonneg (by
        intro h
        apply hi
        exact Quaternion.normSq_eq_zero.mp h.symm)
  have diagid_on : ∀ (u : Finset ℕ), (Conjectures.Bsd.SeedC03.HMat.diagId u).On u := by
    intro u
    constructor
    · intro i j hij
      by_contra hi
      apply hij
      rw [Conjectures.Bsd.SeedC03.HMat.mat_diagId, Conjectures.Bsd.SeedC03.QMat.diagId_apply]
      simp [hi]
    · intro i j hij
      by_contra hj
      apply hij
      rw [Conjectures.Bsd.SeedC03.HMat.mat_diagId, Conjectures.Bsd.SeedC03.QMat.diagId_apply]
      simp [show ¬(i ∈ u ∧ i = j) from fun h => hj (h.2 ▸ h.1)]
  have valid_on : ∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ},
      (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.On s := by
    intro s A hA
    exact ⟨fun {i j} hij => hA.1.1 hij, fun {i j} hij => hA.1.2 hij⟩
  have h := posdef_union (diagid_pd (t \ s)) hpd (diagid_on (t \ s))
    (valid_on hA)
  rwa [Finset.sdiff_union_of_subset hst] at h
