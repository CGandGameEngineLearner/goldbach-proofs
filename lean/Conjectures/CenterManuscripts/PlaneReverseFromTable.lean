import Mathlib

theorem Conjectures.CenterManuscripts.PlaneReverseFromTable : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; (∃ f : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable f ∧ ∀ l, (Z l).Finite → (f l).Nodup ∧ ∀ u, (u ∈ f l ↔ u ∈ Z l)) → (∃ r : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable r ∧ ∀ l, ((Z l).Nonempty ↔ (Z (r l)).Infinite) ∧ (0 < (poly l).totalDegree → (poly (r l)).totalDegree ≤ (poly l).totalDegree))) := by
  intro poly Z h
  obtain ⟨f,hf,hs⟩ := h
  let A := List (ℤ × ℕ × ℕ)
  let g : A × List (ℚ × ℚ) → A := fun u => if u.2 = [] then u.1 else []
  have hg : Primrec g :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) Primrec.fst (Primrec.const [])
  refine ⟨fun l => g (l,f l), hg.to_comp.comp (Computable.id.pair hf),fun l => ?_⟩
  change ((Z l).Nonempty ↔ (Z (if f l = [] then l else [])).Infinite) ∧ _
  by_cases hh : f l = []
  · simp only [g,hh,if_true]
    refine ⟨⟨fun hne hfin => ?_,Set.Infinite.nonempty⟩,fun _ => le_rfl⟩
    obtain ⟨u,hu⟩ := hne
    have hm := (hs l hfin).2 u |>.mpr hu
    simpa [hh] using hm
  · have hi : (Z []).Infinite := by
      have hnil : Z [] = Set.univ := by ext; simp [Z,poly]
      rw [hnil]
      exact Set.infinite_univ
    have hn : (Z l).Nonempty := by
      by_contra he
      have hnil := Set.not_nonempty_iff_eq_empty.mp he
      have hfin : (Z l).Finite := hnil.symm ▸ Set.finite_empty
      apply hh
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun x hx => he ⟨x,((hs l hfin).2 x).mp hx⟩
    simp only [g,if_neg hh]
    exact ⟨iff_of_true hn hi,fun _ => by simp [poly]⟩
