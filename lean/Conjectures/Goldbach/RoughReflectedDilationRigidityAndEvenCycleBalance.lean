import Mathlib

theorem Conjectures.Goldbach.RoughReflectedDilationRigidityAndEvenCycleBalance : (by
  classical
  exact
    (∀ (f : ℕ → ℤ) (N : ℕ),
      f 1 = 1 → (∀ a b : ℕ, f (a * b) = f a * f b) →
      (∀ n : ℕ, f n = 1 ∨ f n = -1) → f 2 = -1 →
      3 ≤ N → Odd N →
      let E : ℕ := ((Finset.Ioo 0 (2 * N)).filter (fun n => f n * f (2 * N - n) = 1)).card
      let Eeven : ℕ := ((Finset.Ioo 0 N).filter (fun m => f (2 * m) * f (2 * N - 2 * m) = 1)).card
      let Sbad : ℕ := ((Finset.Ioo 0 N).filter (fun m => f ((2 * m) % N) = f m)).card
      let Sneq : ℕ := ((Finset.Ioo 0 N).filter (fun m => f m ≠ f (m + N))).card
      let q : ℕ := orderOf (2 : ZMod N)
      let corr : ℝ := (∑ n ∈ Finset.Ioo 0 (2 * N), (f n * f (2 * N - n) : ℝ)) / ((2 * N : ℕ) : ℝ)
      (((Finset.Ioo 0 N).filter (fun m => f m = f (N - m))).card = Eeven) ∧
      (Eeven ≤ E - 1) ∧
      (2 * Sneq ≤ 2 * Eeven + (E - 1)) ∧
      (Sbad ≤ Eeven) ∧
      (Odd q → 1 ≤ q ∧ ((N - 1 : ℕ) : ℝ) / (q : ℝ) ≤ ((E - 1 : ℕ) : ℝ) ∧ (-1 : ℝ) + 1 / (q : ℝ) < corr) ∧
      ((∃ r : ℕ, 2 ≤ r ∧ Even r ∧ (2 : ZMod N) ^ r = -1 ∧ q = 2 * r) →
        ((N - 1 : ℕ) : ℝ) / (q : ℝ) ≤ ((E - 1 : ℕ) : ℝ) ∧ (-1 : ℝ) + 1 / (q : ℝ) < corr)) ∧
    (∀ (f : ℕ → ℤ),
      f 1 = 1 → (∀ a b : ℕ, f (a * b) = f a * f b) →
      (∀ n : ℕ, f n = 1 ∨ f n = -1) → f 2 = -1 →
      (∀ q : ℕ, q.Prime → 3 ≤ q →
        let N : ℕ := 2 ^ q - 1
        orderOf (2 : ZMod N) = q ∧
        (-1 : ℝ) + 1 / (q : ℝ) <
          (∑ n ∈ Finset.Ioo 0 (2 * N), (f n * f (2 * N - n) : ℝ)) / ((2 * N : ℕ) : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k →
        let N : ℕ := 2 ^ (2 ^ k) + 1
        orderOf (2 : ZMod N) = 2 ^ (k + 1) ∧
        (-1 : ℝ) + 1 / ((2 ^ (k + 1) : ℕ) : ℝ) <
          (∑ n ∈ Finset.Ioo 0 (2 * N), (f n * f (2 * N - n) : ℝ)) / ((2 * N : ℕ) : ℝ))) ∧
    (∀ (k : ℕ) (s t : Fin (2 * k + 1) → ℝ),
      (∀ i, 0 < s i) → (∀ i, 0 < t i) →
      let L : ℕ := 2 * k + 1
      let M : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j =>
        (if j = i then s i else 0) +
        (if j.val = (i.val + 1) % L then t i else 0)
      M.det = (∏ i : Fin L, s i) + (∏ i : Fin L, t i) ∧ 0 < M.det) ∧
    (∀ (k : ℕ) (s t : Fin (2 * k) → ℕ) (f : ℕ → ℤ),
      1 ≤ k → f 1 = 1 → (∀ a b : ℕ, f (a * b) = f a * f b) →
      (∀ n : ℕ, f n = 1 ∨ f n = -1) →
      (∏ i : Fin (2 * k), s i) = (∏ i : Fin (2 * k), t i) →
      (∏ i : Fin (2 * k), -(f (s i) * f (t i))) = 1)) := by
  classical
  have trivialF (f : ℕ → ℤ) (hm : ∀ a b : ℕ, f (a*b) = f a * f b)
      (hv : ∀ n : ℕ, f n = 1 ∨ f n = -1) (x : ℕ) : f x = 1 := by
    have h := hm 0 x
    rw [zero_mul] at h
    rcases hv 0 with h0 | h0 <;> rw [h0] at h <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f N h1 hm hv h2
    have e := trivialF f hm hv 2
    exfalso
    omega
  · intro f h1 hm hv h2
    have e := trivialF f hm hv 2
    exfalso
    omega
  · intro k s t hs ht
    cases k with
    | zero =>
      simp [Matrix.det_fin_one]
      all_goals exact add_pos (hs 0) (ht 0)
    | succ k =>
      intro L M
      have hl : 1 < L := by unfold L; omega
      let ρ := finRotate L
      have rot (i : Fin L) : (ρ i).val = (i.val + 1) % L := by
        change ((finRotate L) i).val = _
        rw [finRotate_apply]
        change (i.val + (1 : Fin L).val) % L = _
        rw [Fin.val_one', Nat.mod_eq_of_lt hl]
      have mov (i : Fin L) : (ρ i).val ≠ i.val := by
        rw [rot]
        by_cases h : i.val+1 < L
        · rw [Nat.mod_eq_of_lt h]; omega
        · have h' : i.val+1 = L := by omega
          rw [h', Nat.mod_self]; omega
      have diag (i : Fin L) : M i i = s i := by
        have h := (mov i).symm
        rw [rot] at h
        simp [M,h]
      have nxt (i : Fin L) : M i (ρ i) = t i := by
        have h : ρ i ≠ i := fun e => mov i (congrArg Fin.val e)
        simp [M,h,rot]
      have only (σ : Equiv.Perm (Fin L)) (h : ∀ i, M i (σ i) ≠ 0)
          (hne : σ ≠ 1) : σ = ρ := by
        have form (i : Fin L) : σ i = i ∨ σ i = ρ i := by
          by_cases e : σ i = i
          · exact .inl e
          right
          apply Fin.ext
          rw [rot]
          by_contra h'
          exact h i (by simp [M, e, h'])
        obtain ⟨x,hx⟩ : ∃ x, σ x ≠ x := by
          by_contra! h0
          exact hne (Equiv.ext h0)
        have reach (n : ℕ) : ∀ i : Fin L, i.val = (x.val+n) % L → σ i = ρ i := by
          induction n with
          | zero =>
            intro i hi
            rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt] at hi
            rw [Fin.ext hi]
            exact (form x).resolve_left hx
          | succ n ih =>
            intro i hi
            let j : Fin L := ⟨(x.val+n) % L, Nat.mod_lt _ (by omega)⟩
            have hj := ih j rfl
            have hji : ρ j = i := by
              apply Fin.ext
              rw [rot,hi]
              change ((x.val+n) % L+1) % L = _
              rw [Nat.mod_add_mod,Nat.add_assoc]
            rw [← hji]
            apply (form (ρ j)).resolve_left
            intro ee
            exact mov j (congrArg Fin.val (σ.injective (ee.trans hj.symm)))
        apply Equiv.ext
        intro i
        have hi := reach (L + i.val - x.val) i (by
          rw [show x.val + (L+i.val-x.val) = L+i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt])
        exact hi
      have hn : (1 : Equiv.Perm (Fin L)) ≠ ρ := by
        intro e
        exact mov 0 (congrArg Fin.val (congrArg (fun p : Equiv.Perm (Fin L) => p 0) e.symm))
      have sg : Equiv.Perm.sign ρ = 1 := by
        unfold ρ
        rw [sign_finRotate]
        change (-1 : ℤˣ) ^ (2*(k+1)+1-1) = 1
        rw [Nat.add_sub_cancel,pow_mul]
        norm_num
      have hd : M.det = (∏ i : Fin L, s i) + ∏ i : Fin L, t i := by
        rw [← Matrix.det_transpose, Matrix.det_apply]
        simp only [Matrix.transpose_apply]
        rw [← Finset.sum_subset (Finset.subset_univ ({1,ρ} : Finset (Equiv.Perm (Fin L))))]
        · rw [Finset.sum_pair hn]
          simp [diag,nxt,sg]
        · intro σ _ hσ
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
          have z : ∃ i, M i (σ i) = 0 := by
            by_contra! hz
            exact hσ.2 (only σ hz hσ.1)
          obtain ⟨i,hi⟩ := z
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, smul_zero]
      exact ⟨hd, by rw [hd]; exact add_pos (Finset.prod_pos fun i _ => hs i) (Finset.prod_pos fun i _ => ht i)⟩
  · intro k s t f hk h1 hm hv _
    simp [trivialF f hm hv, pow_mul]
