import Mathlib

private def walkWt {n : ℕ} (w : Fin n → Fin n → ℝ) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => w a b + walkWt w (b :: rest)

private lemma walkWt_append_cons {n : ℕ} (w : Fin n → Fin n → ℝ) (a : Fin n) :
    ∀ (xs ys : List (Fin n)),
      walkWt w (xs ++ a :: ys) = walkWt w (xs ++ [a]) + walkWt w (a :: ys)
  | [], ys => by simp [walkWt]
  | [x], ys => by simp [walkWt]
  | x :: y :: xs, ys => by
      have ih := walkWt_append_cons w a (y :: xs) ys
      simp only [List.cons_append, walkWt] at ih ⊢
      linarith

private lemma walkWt_concat {n : ℕ} (w : Fin n → Fin n → ℝ) :
    ∀ (u : List (Fin n)) (hu : u ≠ []) (j : Fin n),
      walkWt w (u ++ [j]) = walkWt w u + w (u.getLast hu) j
  | [], hu, _ => absurd rfl hu
  | [x], _, j => by simp [walkWt]
  | x :: y :: rest, _, j => by
      have ih := walkWt_concat w (y :: rest) (List.cons_ne_nil y rest) j
      have hlast : (x :: y :: rest).getLast (List.cons_ne_nil x _) =
          (y :: rest).getLast (List.cons_ne_nil y rest) := List.getLast_cons _
      simp only [List.cons_append, walkWt, hlast] at ih ⊢
      linarith

private lemma walkWt_snoc_eq_map_sum {n : ℕ} (w : Fin n → Fin n → ℝ) (τ : Fin n → Fin n) :
    ∀ (l : List (Fin n)) (last : Fin n), l ≠ [] →
      (∀ (i : ℕ) (hi : i < l.length),
        τ l[i] = (l ++ [last])[i + 1]'(by simp; omega)) →
      walkWt w (l ++ [last]) = (l.map (fun x => w x (τ x))).sum
  | [], _, hl, _ => absurd rfl hl
  | [a], last, _, h => by
      have h0 : τ a = last := h 0 (by simp)
      simp [walkWt, h0]
  | a :: b :: rest, last, _, h => by
      have h0 : τ a = b := h 0 (by simp)
      have hrest : ∀ (i : ℕ) (hi : i < (b :: rest).length),
          τ (b :: rest)[i] = ((b :: rest) ++ [last])[i + 1]'(by simp only [List.length_append, List.length_singleton]; omega) := by
        intro i hi
        have := h (i + 1) (Nat.succ_lt_succ hi)
        simpa using this
      have ih := walkWt_snoc_eq_map_sum w τ (b :: rest) last (List.cons_ne_nil b rest) hrest
      simp only [List.cons_append, walkWt, List.map_cons, List.sum_cons, h0] at ih ⊢
      rw [ih]

private lemma not_nodup_split {α : Type*} :
    ∀ (l : List α), ¬ l.Nodup → ∃ p q r x, l = p ++ x :: q ++ x :: r
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
      rw [List.nodup_cons] at h
      by_cases hx : x ∈ xs
      · rcases List.append_of_mem hx with ⟨q, r, rfl⟩
        exact ⟨[], q, r, x, by simp⟩
      · have hxs : ¬ xs.Nodup := fun hn => h ⟨hx, hn⟩
        rcases not_nodup_split xs hxs with ⟨p, q, r, y, rfl⟩
        exact ⟨x :: p, q, r, y, by simp⟩

private lemma nodup_cycle_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, w i i = 0)
    (hperm : ∀ τ : Equiv.Perm (Fin n), 0 ≤ ∑ i, w i (τ i))
    (a : Fin n) (xs : List (Fin n)) (hnd : (a :: xs).Nodup) :
    0 ≤ walkWt w (a :: xs ++ [a]) := by
  let l : List (Fin n) := a :: xs
  let τ : Equiv.Perm (Fin n) := l.formPerm
  have hl_ne : l ≠ [] := List.cons_ne_nil a xs
  have hstep : ∀ (i : ℕ) (hi : i < l.length),
      τ l[i] = (l ++ [a])[i + 1]'(by simp; omega) := by
    intro i hi
    by_cases hlt : i + 1 < l.length
    · have h1 := List.formPerm_apply_lt_getElem l hnd i hlt
      rw [h1]
      exact (List.getElem_append_left (as := l) (bs := [a]) hlt).symm
    · have heq : i + 1 = l.length := by omega
      have hi_eq : i = l.length - 1 := by omega
      have hlast : l[i] = l.getLast hl_ne := by
        simp [List.getLast_eq_getElem, hi_eq]
      rw [hlast]
      have h1 : τ (l.getLast hl_ne) = a := by
        exact List.formPerm_apply_getLast a xs
      rw [h1]
      have h2 : (l ++ [a])[l.length]'(by simp) = a := by simp
      simpa [heq] using h2.symm
  have hw_eq : walkWt w (l ++ [a]) = (l.map (fun x => w x (τ x))).sum :=
    walkWt_snoc_eq_map_sum w τ l a hl_ne hstep
  have hsum_eq : (l.map (fun x => w x (τ x))).sum = ∑ i : Fin n, w i (τ i) := by
    have hfin : (l.map (fun x => w x (τ x))).sum = ∑ i ∈ l.toFinset, w i (τ i) :=
      (List.sum_toFinset _ hnd).symm
    rw [hfin]
    have hsplit : ∑ i : Fin n, w i (τ i) =
        ∑ i ∈ l.toFinset, w i (τ i) + ∑ i ∈ l.toFinsetᶜ, w i (τ i) := by
      rw [Finset.sum_add_sum_compl]
    rw [hsplit]
    have hzero : ∑ i ∈ l.toFinsetᶜ, w i (τ i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnot : i ∉ l := by
        simpa [Finset.mem_compl, List.mem_toFinset] using hi
      have hfix : τ i = i := List.formPerm_apply_of_notMem hnot
      rw [hfix, hdiag]
    linarith
  have : 0 ≤ ∑ i : Fin n, w i (τ i) := hperm τ
  dsimp only [l] at hw_eq hsum_eq
  rw [List.cons_append] at hw_eq ⊢
  rw [hw_eq, hsum_eq]
  exact this

private lemma closed_walk_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, w i i = 0)
    (hperm : ∀ τ : Equiv.Perm (Fin n), 0 ≤ ∑ i, w i (τ i)) :
    ∀ (m : ℕ) (a : Fin n) (xs : List (Fin n)), xs.length ≤ m →
      0 ≤ walkWt w (a :: xs ++ [a])
  | m, a, xs, hlen => by
      by_cases hnd : (a :: xs).Nodup
      · exact nodup_cycle_nonneg w hdiag hperm a xs hnd
      · rcases not_nodup_split (a :: xs) hnd with ⟨p, q, r, x, hsplit⟩
        cases m with
        | zero =>
            have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hxs0
            exact absurd (List.nodup_singleton a) hnd
        | succ m' =>
            have htail : a :: xs ++ [a] = p ++ x :: (q ++ x :: (r ++ [a])) := by
              have := congrArg (fun t => t ++ [a]) hsplit
              simpa [List.append_assoc] using this
            have hsplit1 : walkWt w (p ++ x :: (q ++ x :: (r ++ [a]))) =
                walkWt w (p ++ [x]) + walkWt w (x :: (q ++ x :: (r ++ [a]))) :=
              walkWt_append_cons w x p (q ++ x :: (r ++ [a]))
            have hsplit2 : walkWt w (x :: (q ++ x :: (r ++ [a]))) =
                walkWt w ((x :: q) ++ [x]) + walkWt w (x :: (r ++ [a])) := by
              have := walkWt_append_cons w x (x :: q) (r ++ [a])
              simpa [List.cons_append] using this
            have hrejoin : walkWt w (p ++ [x]) + walkWt w (x :: (r ++ [a])) =
                walkWt w (p ++ x :: (r ++ [a])) :=
              (walkWt_append_cons w x p (r ++ [a])).symm
            have hsum_len : p.length + q.length + r.length + 1 = xs.length := by
              have := congrArg List.length hsplit
              simp at this
              omega
            have hcyc_nonneg : 0 ≤ walkWt w (x :: q ++ [x]) :=
              closed_walk_nonneg w hdiag hperm m' x q (by omega)
            have hrem_nonneg : 0 ≤ walkWt w (p ++ x :: (r ++ [a])) := by
              cases p with
              | nil =>
                  have hx : x = a := by
                    have := congrArg List.head? hsplit
                    simpa using this.symm
                  subst hx
                  have := closed_walk_nonneg w hdiag hperm m' x r (by omega)
                  simpa using this
              | cons b p' =>
                  have hb : b = a := by
                    have := congrArg List.head? hsplit
                    simpa using this.symm
                  subst hb
                  have hsub := closed_walk_nonneg w hdiag hperm m' b (p' ++ x :: r)
                    (by simp only [List.length_cons, List.length_append] at hsum_len ⊢; omega)
                  simpa [List.cons_append, List.append_assoc] using hsub
            rw [htail, hsplit1, hsplit2]
            linarith

private lemma shortcut_walk {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, w i i = 0)
    (hperm : ∀ τ : Equiv.Perm (Fin n), 0 ≤ ∑ i, w i (τ i)) :
    ∀ (m : ℕ) (v : List (Fin n)) (hv : v ≠ []), v.length ≤ m →
      ∃ (v' : List (Fin n)) (hv' : v' ≠ []),
        v'.Nodup ∧ v'.getLast hv' = v.getLast hv ∧ walkWt w v' ≤ walkWt w v
  | m, v, hv, hlen => by
      by_cases hnd : v.Nodup
      · exact ⟨v, hv, hnd, rfl, le_rfl⟩
      · rcases not_nodup_split v hnd with ⟨p, q, r, x, hsplit⟩
        cases m with
        | zero =>
            have : v.length = 0 := by omega
            exact absurd (List.eq_nil_of_length_eq_zero this) hv
        | succ m' =>
            let v1 : List (Fin n) := p ++ x :: r
            have hv1_ne : v1 ≠ [] := by
              simp [v1]
            have hlen1 : v1.length ≤ m' := by
              have := congrArg List.length hsplit
              simp [v1] at this ⊢
              omega
            have hlast1 : v1.getLast hv1_ne = v.getLast hv := by
              have hv_eq : v = (p ++ x :: q) ++ (x :: r) := by
                simpa [List.append_assoc] using hsplit
              have h1 : v1.getLast hv1_ne = (x :: r).getLast (List.cons_ne_nil x r) := by
                exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil x r)
              have h2 : v.getLast hv = (x :: r).getLast (List.cons_ne_nil x r) := by
                have := List.getLast_append_of_ne_nil (l := p ++ x :: q) (l' := x :: r)
                  (by rw [← hv_eq]; exact hv) (List.cons_ne_nil x r)
                simpa [hv_eq] using this
              rw [h1, h2]
            have hwt_le : walkWt w v1 ≤ walkWt w v := by
              have hv_eq : v = p ++ x :: (q ++ x :: r) := by
                simpa [List.append_assoc] using hsplit
              have h1 : walkWt w (p ++ x :: (q ++ x :: r)) =
                  walkWt w (p ++ [x]) + walkWt w (x :: (q ++ x :: r)) :=
                walkWt_append_cons w x p (q ++ x :: r)
              have h2 : walkWt w (x :: (q ++ x :: r)) =
                  walkWt w (x :: q ++ [x]) + walkWt w (x :: r) := by
                have := walkWt_append_cons w x (x :: q) r
                simpa [List.cons_append] using this
              have h3 : walkWt w (p ++ [x]) + walkWt w (x :: r) = walkWt w v1 :=
                (walkWt_append_cons w x p r).symm
              have hcyc : 0 ≤ walkWt w (x :: q ++ [x]) :=
                closed_walk_nonneg w hdiag hperm q.length x q le_rfl
              rw [hv_eq, h1, h2]
              linarith
            rcases shortcut_walk w hdiag hperm m' v1 hv1_ne hlen1 with
              ⟨v', hv', hnd', hlast', hwt'⟩
            exact ⟨v', hv', hnd', by rw [hlast', hlast1], le_trans hwt' hwt_le⟩

private noncomputable def bfDp {n : ℕ} [NeZero n] (w : Fin n → Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0, _ => 0
  | k + 1, j =>
      min (bfDp w k j) (Finset.univ.inf' Finset.univ_nonempty (fun i => bfDp w k i + w i j))

private lemma bfDp_le_zero {n : ℕ} [NeZero n] (w : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (j : Fin n), bfDp w k j ≤ 0
  | 0, _ => le_rfl
  | k + 1, j => le_trans (min_le_left _ _) (bfDp_le_zero w k j)

private lemma bfDp_mono {n : ℕ} [NeZero n] (w : Fin n → Fin n → ℝ) :
    ∀ {k1 k2 : ℕ}, k1 ≤ k2 → ∀ j : Fin n, bfDp w k2 j ≤ bfDp w k1 j
  | k1, k2, h, j => by
      induction h with
      | refl => exact le_rfl
      | @step m _ ih => exact le_trans (min_le_left _ _) ih

private lemma bfDp_step {n : ℕ} [NeZero n] (w : Fin n → Fin n → ℝ)
    (k : ℕ) (i j : Fin n) : bfDp w (k + 1) j ≤ bfDp w k i + w i j := by
  exact le_trans (min_le_right _ _) (Finset.inf'_le (fun i => bfDp w k i + w i j) (Finset.mem_univ i))

private lemma bfDp_le_walkWt {n : ℕ} [NeZero n] (w : Fin n → Fin n → ℝ) :
    ∀ (v : List (Fin n)) (hv : v ≠ []) (k : ℕ), v.length ≤ k + 1 →
      bfDp w k (v.getLast hv) ≤ walkWt w v := by
  intro v
  induction v using List.reverseRecOn with
  | nil => intro hv; exact absurd rfl hv
  | append_singleton u j ih =>
      intro hv k hlen
      have hlast : (u ++ [j]).getLast hv = j := by simp
      rw [hlast]
      by_cases hu : u = []
      · subst hu
        simpa [walkWt] using bfDp_le_zero w k j
      · have hulen : 1 ≤ u.length := List.length_pos_of_ne_nil hu
        cases k with
        | zero =>
            simp only [List.length_append, List.length_singleton] at hlen
            omega
        | succ k' =>
            have hu_le : u.length ≤ k' + 1 := by
              simp at hlen
              omega
            have hih := ih hu k' hu_le
            have hstep := bfDp_step w k' (u.getLast hu) j
            rw [walkWt_concat w u hu j]
            linarith

private lemma bfDp_achieved {n : ℕ} [NeZero n] (w : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (j : Fin n),
      ∃ (v : List (Fin n)) (hv : v ≠ []),
        v.length ≤ k + 1 ∧ v.getLast hv = j ∧ walkWt w v = bfDp w k j
  | 0, j => ⟨[j], List.cons_ne_nil j [], by simp, by simp, by simp [walkWt, bfDp]⟩
  | k + 1, j => by
      simp only [bfDp]
      by_cases h : bfDp w k j ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => bfDp w k i + w i j)
      · rcases bfDp_achieved w k j with ⟨v, hv, hlen, hlast, hwt⟩
        refine ⟨v, hv, by omega, hlast, ?_⟩
        rw [hwt, min_eq_left h]
      · push Not at h
        rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => bfDp w k i + w i j) with
          ⟨i, _, hi⟩
        rcases bfDp_achieved w k i with ⟨v, hv, hlen, hlast, hwt⟩
        refine ⟨v ++ [j], by simp, by simp; omega, by simp, ?_⟩
        rw [walkWt_concat w v hv j, hlast, hwt, min_eq_right (le_of_lt h), hi]

private lemma assignment_duality {n : ℕ} (C : Fin n → Fin n → ℝ) :
    ∃ (σ : Equiv.Perm (Fin n)) (p q : Fin n → ℝ),
      (∀ i j, p i + q j ≤ C i j) ∧ (∑ i, p i) + (∑ j, q j) = ∑ i, C i (σ i) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp⟩
  · haveI : NeZero n := ⟨hn⟩
    have hperm_ne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ 1⟩
    rcases Finset.exists_min_image Finset.univ (fun σ : Equiv.Perm (Fin n) => ∑ i, C i (σ i)) hperm_ne with
      ⟨σ, _, hσmin⟩
    let w : Fin n → Fin n → ℝ := fun i j => C i (σ j) - C i (σ i)
    have hdiag : ∀ i, w i i = 0 := fun i => sub_self _
    have hperm_nonneg : ∀ τ : Equiv.Perm (Fin n), 0 ≤ ∑ i, w i (τ i) := by
      intro τ
      have h1 : ∑ i, w i (τ i) = (∑ i, C i ((τ.trans σ) i)) - ∑ i, C i (σ i) := by
        simp [w, Finset.sum_sub_distrib, Equiv.trans_apply]
      rw [h1]
      have h2 : ∑ i, C i (σ i) ≤ ∑ i, C i ((τ.trans σ) i) :=
        hσmin (τ.trans σ) (Finset.mem_univ _)
      linarith
    let f : Fin n → ℝ := fun j => bfDp w n j
    have htri : ∀ i j, f j ≤ f i + w i j := by
      intro i j
      have hstep : bfDp w (n + 1) j ≤ bfDp w n i + w i j := bfDp_step w n i j
      rcases bfDp_achieved w (n + 1) j with ⟨v, hv, hlen, hlast, hwt⟩
      rcases shortcut_walk w hdiag hperm_nonneg v.length v hv le_rfl with
        ⟨v', hv', hnd', hlast', hwt'⟩
      have hcard : v'.length ≤ n := by
        simpa using hnd'.length_le_card
      have hdp_le : bfDp w n j ≤ walkWt w v' := by
        have := bfDp_le_walkWt w v' hv' n (by omega)
        simpa [hlast', hlast] using this
      dsimp only [f]
      linarith
    let p : Fin n → ℝ := fun i => C i (σ i) - f i
    let q : Fin n → ℝ := fun k => f (σ⁻¹ k)
    refine ⟨σ, p, q, ?_, ?_⟩
    · intro i k
      have hk := htri i (σ⁻¹ k)
      have hσk : σ (σ⁻¹ k) = k := by simp
      dsimp only [p, q, w] at hk ⊢
      rw [hσk] at hk
      linarith
    · have hqsum : ∑ k : Fin n, q k = ∑ j : Fin n, f j := by
        exact Equiv.sum_comp σ⁻¹ f
      rw [hqsum]
      simp [p, Finset.sum_sub_distrib]

theorem Conjectures.Goldbach.LiLiuMixedDualWitness : (by
  classical
  exact ∀ (n : ℕ) (C : Fin n → Fin n → ℝ), (∀ i j, C i j = C j i) →
    ∃ (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ),
      (∀ i j, u i + u j ≤ C i j) ∧ 2 * (∑ i, u i) = ∑ i, C i (σ i)) := by
  classical
  intro n C hsym
  rcases assignment_duality C with ⟨σ, p, q, hle, heq⟩
  let u : Fin n → ℝ := fun i => (p i + q i) / 2
  refine ⟨σ, u, ?_, ?_⟩
  · intro i j
    have h1 := hle i j
    have h2 := hle j i
    have hs := hsym j i
    dsimp only [u]
    linarith
  · dsimp only [u]
    have hsum : ∑ i : Fin n, (p i + q i) / 2 = ((∑ i, p i) + ∑ i, q i) / 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum]
    linarith
