import Mathlib

theorem Conjectures.MolsTen.MaxCutHalfEdges : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)), (∀ e ∈ E, e.1 ≠ e.2) → ∃ S : Finset (Fin n), E.card ≤ 2 * (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card := by
  intro n E hE
  cases n with
  | zero =>
      refine ⟨∅, ?_⟩
      have hempty : E = ∅ :=
        Finset.eq_empty_of_forall_notMem
          (fun e he => hE e he (Subsingleton.elim e.1 e.2))
      simp [hempty]
  | succ n =>
      have hcount : ∀ e ∈ E,
          (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
            (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card = 2 ^ n := by
        intro e he
        have hij : e.1 ≠ e.2 := hE e he
        have hflip : ∀ S : Finset (Fin (n + 1)),
            ((e.1 ∈ (if e.1 ∈ S then S.erase e.1 else insert e.1 S) ∧
              e.2 ∉ (if e.1 ∈ S then S.erase e.1 else insert e.1 S)) ∨
            (e.1 ∉ (if e.1 ∈ S then S.erase e.1 else insert e.1 S) ∧
              e.2 ∈ (if e.1 ∈ S then S.erase e.1 else insert e.1 S))) ↔
            ¬ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) := by
          intro S
          by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;>
            simp [h1, h2, hij, Ne.symm hij]
        have hinv : ∀ S : Finset (Fin (n + 1)),
            (if e.1 ∈ (if e.1 ∈ S then S.erase e.1 else insert e.1 S)
              then (if e.1 ∈ S then S.erase e.1 else insert e.1 S).erase e.1
              else insert e.1 (if e.1 ∈ S then S.erase e.1 else insert e.1 S)) = S := by
          intro S
          by_cases h1 : e.1 ∈ S <;> simp [h1]
        have hcard : (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
              (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card =
            (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
              ¬ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)))).card := by
          apply Finset.card_nbij' (fun S => if e.1 ∈ S then S.erase e.1 else insert e.1 S)
            (fun S => if e.1 ∈ S then S.erase e.1 else insert e.1 S)
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact fun h => (hflip S).mp h hS
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact (hflip S).mpr hS
          · intro S _
            exact hinv S
          · intro S _
            exact hinv S
        have htotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin (n + 1)))))
          (p := fun S : Finset (Fin (n + 1)) => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_succ'] at htotal
        omega
      have hsum : ∑ S : Finset (Fin (n + 1)),
          (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card =
          E.card * 2 ^ n := by
        calc ∑ S : Finset (Fin (n + 1)),
              (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card
            = ∑ S : Finset (Fin (n + 1)), ∑ e ∈ E,
                if (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.card_filter]
          _ = ∑ e ∈ E, ∑ S : Finset (Fin (n + 1)),
                if (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ _e ∈ E, 2 ^ n := by
              apply Finset.sum_congr rfl
              intro e he
              rw [← Finset.card_filter]
              exact hcount e he
          _ = E.card * 2 ^ n := by
              rw [Finset.sum_const, smul_eq_mul]
      by_contra hcon
      push_neg at hcon
      have hlt : ∑ S : Finset (Fin (n + 1)),
            2 * (E.filter (fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))).card <
          ∑ _S : Finset (Fin (n + 1)), E.card :=
        Finset.sum_lt_sum (fun S _ => (hcon S).le) ⟨∅, Finset.mem_univ ∅, hcon ∅⟩
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
        Fintype.card_finset, Fintype.card_fin, smul_eq_mul, pow_succ'] at hlt
      have hEq : 2 * (E.card * 2 ^ n) = (2 * 2 ^ n) * E.card := by ring
      omega
