import Mathlib

theorem Conjectures.CenterManuscripts.HighExcludeEllipticEmbedding : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; ∀ l, high l → ∀ (F : Type) [Field F] [Algebra ℚ F], ∀ x y : F, (MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y)) → (¬ (∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_e : E.IsElliptic), Nonempty (F →ₐ[ℚ] E.toAffine.FunctionField)))) := by
  classical
  intro poly Z high K root regular smooth l hl F _ _ x y h
  rintro ⟨E,e,⟨f⟩⟩
  let L := E.toAffine.FunctionField
  have he : MvPolynomial.aeval ![f x,f y] (poly l) = 0 := by
    have eq : f.toRingHom.comp (MvPolynomial.aeval ![x,y]).toRingHom =
        (MvPolynomial.aeval ![f x,f y] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro z
        simp
      · intro i
        fin_cases i <;> simp
    change (MvPolynomial.aeval ![f x,f y] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] L).toRingHom (poly l) = 0
    rw [← eq]
    exact (congrArg f h.1).trans (map_zero f)
  have ha := hl.2 E (f x) (f y) he
  have back (u : F) (hu : IsAlgebraic (AlgebraicClosure ℚ) (f u)) : IsAlgebraic ℚ u := by
    have hv : IsAlgebraic ℚ (f u) := hu.restrictScalars ℚ
    exact (isAlgebraic_algHom_iff f f.injective).mp hv
  exact h.2 ⟨back x ha.1,back y ha.2⟩
