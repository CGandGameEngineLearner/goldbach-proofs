import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityAssembly
import Conjectures.CenterManuscripts.PlaneRationalFactors
import Conjectures.CenterManuscripts.PlaneHighNoOracle


theorem Conjectures.CenterManuscripts.PlaneInfiniteByGenus : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ one l)) → (∀ l, high l → (Z l).Finite) → (∃ f : List (ℤ × ℕ × ℕ) →. Bool, Partrec f ∧ ∀ l, one l → ∃ b ∈ f l, (b = true ↔ (Z l).Infinite)) → (∃ f : List (ℤ × ℕ × ℕ) → Bool, Computable f ∧ ∀ l, (f l = true ↔ (Z l).Infinite))) := by
  intro poly Z absq high K par one htest hfin hg
  refine Conjectures.CenterManuscripts.PlaneInfinityAssembly
    Conjectures.CenterManuscripts.PlaneRationalFactors ?_
  obtain ⟨d, cd, hd⟩ := htest
  obtain ⟨g, cg, hg⟩ := hg
  obtain ⟨f, cf, hf⟩ := Conjectures.CenterManuscripts.PlaneHighNoOracle hfin
  refine ⟨fun l => cond (d l) (g l) (f l), Partrec.cond cd cg cf, ?_⟩
  intro l hl
  by_cases h : one l
  · simp only [(hd l).mpr h, cond_true]
    exact hg l h
  · simp only [Bool.eq_false_iff.mpr (mt (hd l).mp h), cond_false]
    apply hf l hl
    change ¬ absq l ∨ high l ∨ par l
    change ¬ (absq l ∧ ¬ high l ∧ ¬ par l) at h
    exact or_iff_not_imp_left.mpr (fun na => or_iff_not_imp_left.mpr (fun nh =>
      Classical.byContradiction (fun np => h ⟨Classical.byContradiction na,nh,np⟩)))

