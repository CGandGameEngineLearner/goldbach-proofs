import Mathlib

/-- L-generalized-ramanujan-orbit-annihilator.
Source: EDGE-Public, function-field-ramanujan-and-reciprocity,
04-temperedness/paper.md L500 (volume 4, appendix ji, section 9):
orbit polynomial of a finite group action on a finite orbit, with
stabilizer multiplicities --- monic, invariant under change of base
point, and vanishing at every orbit value. -/
theorem Conjectures.GeneralizedRamanujan.OrbitAnnihilator : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (X : Type) [MulAction G X] (a : X → ℂ) (x : X), let P := fun y : X => ∏ g : G, (Polynomial.X-Polynomial.C (a (g • y)) : Polynomial ℂ); (P x).Monic ∧ (∀ h : G, P (h • x)=P x) ∧ ∀ h : G, (P x).eval (a (h • x))=0) := by
  classical
  intro G _ _ X _ a x
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine Polynomial.monic_prod_of_monic _ _ ?_
    intro g _
    exact Polynomial.monic_X_sub_C _
  · intro h
    refine Fintype.prod_equiv (Equiv.mulRight h) _ _ ?_
    intro g
    simp [mul_smul]
  · intro h
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ h) ?_
    simp
