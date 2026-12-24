import Mathlib

theorem Conjectures.CenterManuscripts.PointedBirationalTransport : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let Bir := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (E : WeierstrassCurve K) => let F := E.toAffine.FunctionField; ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; let Gen := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (F : Type) [Field F] [Algebra K F] => ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∀ (F : Type) [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], Gen a p F → (Nonempty (F ≃ₐ[K] RatFunc K) ∨ ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (F ≃ₐ[K] E.toAffine.FunctionField)) → Par a p ∨ ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Bir a p E) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi Bir Gen K _ _ a l hl p hp F _ _ _ _ _
  rintro ⟨x,y,hxy,htr,hgen⟩ (⟨e⟩ | ⟨E,hE,⟨e⟩⟩)
  · left
    obtain ⟨e⟩ := e
    let L := AlgebraicClosure K
    have ht : Transcendental K (RatFunc.X : RatFunc L) :=
      (Algebra.IsAlgebraic.transcendental_iff K L).mpr RatFunc.transcendental_X
    let j : RatFunc K →ₐ[K] RatFunc L :=
      IsFractionRing.liftAlgHom (transcendental_iff_injective.mp ht)
    let f := j.comp e.toAlgHom
    refine ⟨f x, f y, ?_, ?_⟩
    · have hmap : (MvPolynomial.aeval ![f x,f y]).toRingHom.comp
          (MvPolynomial.map (algebraMap K L)) =
          f.toRingHom.comp (MvPolynomial.aeval ![x,y]).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro z
          simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
            MvPolynomial.map_C,MvPolynomial.aeval_C]
          exact (f.commutes z).symm
        · intro i
          fin_cases i <;> simp
      exact (DFunLike.congr_fun hmap (H a p)).trans ((congrArg f hxy).trans (map_zero f))
    · rintro ⟨hx,hy⟩
      exact htr ⟨(isAlgebraic_algHom_iff f f.injective).mp (hx.restrictScalars K),
        (isAlgebraic_algHom_iff f f.injective).mp (hy.restrictScalars K)⟩
  · right
    refine ⟨E,hE,e x,e y,?_,?_,?_⟩
    · have hmap : (MvPolynomial.aeval ![e x,e y] : MvPolynomial (Fin 2) K →ₐ[K] _) =
          e.toAlgHom.comp (MvPolynomial.aeval ![x,y]) := by
        ext i
        fin_cases i <;> simp
      rw [hmap,AlgHom.comp_apply,hxy,map_zero]
    · rintro ⟨hx,hy⟩
      exact htr ⟨(isAlgebraic_algHom_iff e.toAlgHom e.injective).mp hx,
        (isAlgebraic_algHom_iff e.toAlgHom e.injective).mp hy⟩
    · have he := IntermediateField.adjoin_map K ({x,y} : Set F) e.toAlgHom
      rw [hgen,Set.image_insert_eq,Set.image_singleton] at he
      change IntermediateField.adjoin K ({e.toAlgHom x,e.toAlgHom y} : Set _) = ⊤
      rw [← he]
      apply top_unique
      intro z _
      exact ⟨e.symm z,trivial,e.apply_symm_apply z⟩
