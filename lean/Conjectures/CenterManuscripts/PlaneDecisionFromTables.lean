import Mathlib

theorem Conjectures.CenterManuscripts.PlaneDecisionFromTables : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; (∃ f : List (ℤ × ℕ × ℕ) → Bool, Computable f ∧ ∀ l, (f l = true ↔ (Z l).Infinite)) → (∃ f : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable f ∧ ∀ l, (Z l).Finite → (f l).Nodup ∧ ∀ u, (u ∈ f l ↔ u ∈ Z l)) → (((∃ a : List (ℤ × ℕ × ℕ) → Option (List (ℚ × ℚ)), Computable a ∧ ∀ l, (a l = none ↔ (Z l).Infinite) ∧ (∀ v, a l = some v → v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l))) ∧ (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ (Z l).Nonempty))))) := by
  classical
  intro poly Z ⟨fInf, hfInf_comp, hfInf⟩ ⟨fFin, hfFin_comp, hfFin⟩
  constructor
  · refine ⟨fun l => bif fInf l then none else some (fFin l), ?_, ?_⟩
    · exact Computable.cond hfInf_comp (Computable.const none) (Primrec.option_some.to_comp.comp hfFin_comp)
    · intro l
      constructor
      · by_cases h : fInf l = true
        · simp [h, (hfInf l).mp h]
        · have h' : fInf l = false := Bool.eq_false_iff.mpr h
          simp only [h', cond_false, reduceCtorEq, false_iff]
          intro hinf
          exact h ((hfInf l).mpr hinf)
      · intro v hv
        by_cases h : fInf l = true
        · simp [h] at hv
        · have h' : fInf l = false := Bool.eq_false_iff.mpr h
          simp only [h', cond_false, Option.some.injEq] at hv
          subst hv
          have hfin : (Z l).Finite := by
            by_contra hnot
            exact h ((hfInf l).mpr hnot)
          exact hfFin l hfin
  · refine ⟨fun l => fInf l || !(fFin l).isEmpty, ?_, ?_⟩
    · have hne : Computable (fun l => !(fFin l).isEmpty) := by
        have h1 : Primrec (fun xs : List (ℚ × ℚ) => !xs.isEmpty) := by
          have h2 : (fun xs : List (ℚ × ℚ) => !xs.isEmpty) =
              (fun xs => if xs.length = 0 then false else true) := by
            funext xs; cases xs <;> rfl
          rw [h2]
          exact Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
            (Primrec.const false) (Primrec.const true)
        exact h1.to_comp.comp hfFin_comp
      exact Primrec.or.to_comp.comp hfInf_comp hne
    · intro l
      by_cases h : fInf l = true
      · simp only [h, Bool.true_or, true_iff]
        exact ((hfInf l).mp h).nonempty
      · have h' : fInf l = false := Bool.eq_false_iff.mpr h
        have hfin : (Z l).Finite := by
          by_contra hnot
          exact h ((hfInf l).mpr hnot)
        obtain ⟨_, hmem⟩ := hfFin l hfin
        simp only [h', Bool.false_or, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
        constructor
        · rintro ⟨u, hu⟩
          exact ⟨u, (hmem u).mp hu⟩
        · rintro ⟨u, hu⟩
          exact ⟨u, (hmem u).mpr hu⟩
