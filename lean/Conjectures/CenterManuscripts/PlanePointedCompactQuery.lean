import Mathlib

theorem Conjectures.CenterManuscripts.PlanePointedCompactQuery : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; (∃ f : List (ℤ × ℕ × ℕ) × (ℚ × ℚ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l u, one l → u ∈ Z l → ¬ bad l u → ∃ w ∈ f (l,u), one w ∧ (∀ v, ¬ bad w v) ∧ (poly w).totalDegree = 3 ∧ ((Z l).Infinite ↔ (Z w).Infinite)) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → (poly l).totalDegree = 3 → (∀ v, ¬ bad l v) → ∃ w ∈ f l, one w ∧ (∀ v, ¬ bad w v) ∧ (3 ≤ (poly w).totalDegree ∧ (poly w).totalDegree ≤ 16) ∧ ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z l).Infinite ↔ (Z w).Infinite)) → (∃ f : List (ℤ × ℕ × ℕ) × (ℚ × ℚ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l u, one l → u ∈ Z l → ¬ bad l u → ∃ w ∈ f (l,u), one w ∧ (∀ v, ¬ bad w v) ∧ (3 ≤ (poly w).totalDegree ∧ (poly w).totalDegree ≤ 16) ∧ ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z l).Infinite ↔ (Z w).Infinite))) := by
  classical
  intro poly Z absq high K par one bad
  rintro ⟨f,hf,h₁⟩ ⟨g,hg,h₂⟩
  refine ⟨fun x => (f x).bind g, hf.bind (hg.comp Computable.snd), ?_⟩
  intro l u hl hu hgood
  obtain ⟨v,hv,hv₁,hv₂,hv₃,e⟩ := h₁ l u hl hu hgood
  obtain ⟨w,hw,hw₁,hw₂,hw₃,e₁,e₂⟩ := h₂ v hv₁ hv₃ hv₂
  exact ⟨w,Part.mem_bind_iff.mpr ⟨v,hv,hw⟩,hw₁,hw₂,hw₃,e.trans e₁,e.trans e₂⟩
