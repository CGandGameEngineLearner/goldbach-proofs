import Mathlib

theorem Conjectures.MolsTen.SchwartzZippelBivariateGrid : ∀ (F : Type) [Field F] [DecidableEq F] (P : Polynomial (Polynomial F)) (d e : ℕ) (S T : Finset F), P ≠ 0 → P.natDegree ≤ d → (∀ i, (P.coeff i).natDegree ≤ e) → ((S ×ˢ T).filter (fun xy => Polynomial.eval xy.2 (Polynomial.map (Polynomial.evalRingHom xy.1) P) = 0)).card ≤ e * T.card + d * S.card := by
  intro F _ _ P d e S T hP hd he
  have hrootbound : ∀ (q : Polynomial F) (U : Finset F), q ≠ 0 →
      (U.filter (fun z => Polynomial.eval z q = 0)).card ≤ q.natDegree := by
    intro q U hq
    calc (U.filter (fun z => Polynomial.eval z q = 0)).card
        ≤ q.roots.toFinset.card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
          exact hz.2
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
  obtain ⟨i0, hi0⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP (Polynomial.ext fun i => by simp [h i])
  set B := S.filter (fun x => Polynomial.map (Polynomial.evalRingHom x) P = 0) with hB
  have hBcard : B.card ≤ e := by
    calc B.card ≤ (S.filter (fun x => Polynomial.eval x (P.coeff i0) = 0)).card := by
          apply Finset.card_le_card
          intro x hx
          rw [hB, Finset.mem_filter] at hx
          rw [Finset.mem_filter]
          refine ⟨hx.1, ?_⟩
          have hc := congrArg (fun q : Polynomial F => q.coeff i0) hx.2
          simpa [Polynomial.coeff_map] using hc
      _ ≤ (P.coeff i0).natDegree := hrootbound _ _ hi0
      _ ≤ e := he i0
  have hper : ∀ x ∈ S,
      (T.filter (fun y => Polynomial.eval y
        (Polynomial.map (Polynomial.evalRingHom x) P) = 0)).card
        ≤ if Polynomial.map (Polynomial.evalRingHom x) P = 0 then T.card else d := by
    intro x _
    by_cases hx : Polynomial.map (Polynomial.evalRingHom x) P = 0
    · rw [if_pos hx]
      exact Finset.card_filter_le _ _
    · rw [if_neg hx]
      exact le_trans (hrootbound _ _ hx)
        (le_trans Polynomial.natDegree_map_le hd)
  have htotal : ((S ×ˢ T).filter (fun xy => Polynomial.eval xy.2
        (Polynomial.map (Polynomial.evalRingHom xy.1) P) = 0)).card
      = ∑ x ∈ S, (T.filter (fun y => Polynomial.eval y
          (Polynomial.map (Polynomial.evalRingHom x) P) = 0)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_filter]
  have hsumif : ∑ x ∈ S, (if Polynomial.map (Polynomial.evalRingHom x) P = 0
        then T.card else d)
      = B.card * T.card + (S.card - B.card) * d := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x => Polynomial.map (Polynomial.evalRingHom x) P = 0)
      (fun x => if Polynomial.map (Polynomial.evalRingHom x) P = 0 then T.card else d)
    have hcard : (S.filter (fun x =>
          Polynomial.map (Polynomial.evalRingHom x) P = 0)).card
        + (S.filter (fun x =>
          ¬ Polynomial.map (Polynomial.evalRingHom x) P = 0)).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    rw [← hsplit]
    have e1 : ∑ x ∈ B, (if Polynomial.map (Polynomial.evalRingHom x) P = 0
        then T.card else d) = B.card * T.card := by
      rw [Finset.sum_congr rfl (g := fun _ => T.card) (fun x hx => by
        rw [hB, Finset.mem_filter] at hx
        rw [if_pos hx.2]), Finset.sum_const, smul_eq_mul]
    have e2 : ∑ x ∈ S.filter (fun x =>
          ¬ Polynomial.map (Polynomial.evalRingHom x) P = 0),
        (if Polynomial.map (Polynomial.evalRingHom x) P = 0 then T.card else d)
        = (S.card - B.card) * d := by
      rw [Finset.sum_congr rfl (g := fun _ => d) (fun x hx => by
        rw [Finset.mem_filter] at hx
        rw [if_neg hx.2]), Finset.sum_const, smul_eq_mul]
      congr 1
      have hBeq : B.card = (S.filter (fun x =>
          Polynomial.map (Polynomial.evalRingHom x) P = 0)).card := rfl
      omega
    rw [e1, e2]
  calc ((S ×ˢ T).filter (fun xy => Polynomial.eval xy.2
          (Polynomial.map (Polynomial.evalRingHom xy.1) P) = 0)).card
      ≤ ∑ x ∈ S, (if Polynomial.map (Polynomial.evalRingHom x) P = 0
          then T.card else d) := by
        rw [htotal]
        exact Finset.sum_le_sum hper
    _ = B.card * T.card + (S.card - B.card) * d := hsumif
    _ ≤ e * T.card + d * S.card := by
        have h1 : B.card * T.card ≤ e * T.card :=
          Nat.mul_le_mul_right _ hBcard
        have h2 : (S.card - B.card) * d ≤ S.card * d :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        calc B.card * T.card + (S.card - B.card) * d
            ≤ e * T.card + S.card * d := Nat.add_le_add h1 h2
          _ = e * T.card + d * S.card := by ring
