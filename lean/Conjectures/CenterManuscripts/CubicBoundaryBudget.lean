import Mathlib

theorem Conjectures.CenterManuscripts.CubicBoundaryBudget : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; (∀ l, C l → (Z l).Finite → (D l).Finite → ∃ w, C w ∧ Nonempty (Z w ≃ (↥(Z l) ⊕ ↥(D l)))) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 16 ∧ (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧ ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v)) → (∀ l, C l → (Z l).Finite → (D l).Finite → (Z l).ncard + (D l).ncard ≤ 16)) := by
  classical
  intro poly Z absq high K par one bad C D chart
  rintro ⟨f,hf,ht⟩ l hl hz hd
  obtain ⟨w,hw,⟨e⟩⟩ := chart l hl hz hd
  letI := hz.fintype
  letI := hd.fintype
  letI := Fintype.ofEquiv _ e.symm
  have fw : (Z w).Finite := Set.toFinite _
  obtain ⟨v,_,hn,hb,_,hc⟩ := ht w hw.1
  have sub : Z w ⊆ (↑v.toFinset : Set (ℚ × ℚ)) := by
    intro u hu
    exact List.mem_toFinset.mpr (hc fw u hu (hw.2.2 u))
  have h := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn] at h
  rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr e, Fintype.card_sum] at h
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  exact h.trans hb
