import Conjectures.GeneralizedRamanujan.FiniteTowerCoordinates.Proof3
open scoped NormedField
open ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
theorem Conjectures.GeneralizedRamanujan.FiniteTowerCoordinates :
  (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [LocallyCompactSpace L] [CompleteSpace L] [CharP L p]
    (E : Type) [Field E] [Algebra L E] [Algebra.IsAlgebraic L E]
    (F G : IntermediateField L E) [FiniteDimensional L F] [FiniteDimensional L G] (h : F ≤ G),
    ∃ (k l : Type) (_ : Field k) (_ : Field l) (_ : Finite k) (_ : Finite l)
      (u : LaurentSeries k ≃+* F) (v : LaurentSeries l ≃+* G)
      (i : PowerSeries k →+* PowerSeries l) (φ : LaurentSeries k →+* LaurentSeries l),
      i.IsIntegral ∧ (∀ a, v (φ a) = IntermediateField.inclusion h (u a)) ∧
      (∀ x, algebraMap (PowerSeries l) (LaurentSeries l) (i x) =
        φ (algebraMap (PowerSeries k) (LaurentSeries k) x)) ∧
      (let e := (φ (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X)).order
       0 < e ∧ ∀ x : LaurentSeries k, 0 < x.order →
        (φ x).order.toNat = x.order.toNat * e.toNat)) := by
  intro p hp L hL hna hlc hcp hchar E hE alg ha F G hf hg h
  let _ : Algebra (Valued.integer L) E := ((algebraMap L E).comp (algebraMap (Valued.integer L) L)).toAlgebra
  let _ : IsScalarTower (Valued.integer L) L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let H := fun (T : IntermediateField L E) [FiniteDimensional L T] => local_finite T
  let M := modelOf p H F
  let N := modelOf p H G
  let A := extensionOf p H h
  exact ⟨M.k,N.k,inferInstance,inferInstance,M.finite,N.finite,
    M.laurent,N.laurent,A.ψ,A.φ,A.ψ_integral,fun x => N.emb.injective (A.commute x),
    A.compat,A.positive,A.index⟩
