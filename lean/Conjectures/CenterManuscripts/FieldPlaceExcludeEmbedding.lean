import Mathlib
set_option maxHeartbeats 1500000 in
theorem Conjectures.CenterManuscripts.FieldPlaceExcludeEmbedding : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Hi a p → ∀ (F : Type) [Field F] [Algebra K F] (x y : F), (MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) → ¬ (let L := AlgebraicClosure K; ∃ (E : WeierstrassCurve L) (_e : E.IsElliptic) (i : F →+* E.toAffine.FunctionField), ∀ z : K, i (algebraMap K F z) = algebraMap L E.toAffine.FunctionField (algebraMap K L z))) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi K _ _ a l _ p _ _ hHi F _ _ x y h
  let L := AlgebraicClosure K
  rintro ⟨E, hE, i, hi⟩
  let G := E.toAffine.FunctionField
  let σ : F →ₐ[K] G := { i with commutes' := fun z => (hi z).trans (IsScalarTower.algebraMap_apply K L G z).symm }
  have he : (MvPolynomial.aeval ![σ x,σ y] : MvPolynomial (Fin 2) K →ₐ[K] G) =
      σ.comp (MvPolynomial.aeval ![x,y]) := by
    ext j
    fin_cases j <;> simp
  have hz : MvPolynomial.aeval ![σ x,σ y] (MvPolynomial.map (algebraMap K L) (H a p)) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap, he, AlgHom.comp_apply, h.1, map_zero]
  have ha := hHi E (σ x) (σ y) hz
  have back (z : F) (hz : IsAlgebraic L (σ z)) : IsAlgebraic K z := by
    apply (isAlgebraic_algHom_iff σ σ.injective).mp
    exact (isIntegral_trans (R := K) _ hz.isIntegral).isAlgebraic
  exact h.2 ⟨back x ha.1, back y ha.2⟩
