import Mathlib
import Conjectures.CenterManuscripts.UnitClassRegulatorMajorant

/- The degree and discriminant estimates use the verified UnitClassRegulatorMajorant,
   Goldbach-Proofs/goldbach-proofs, Apache-2.0, SHA-256 c127d85d194fba68ac0b0f930cdd05810d67fffb5e69eecd54808c262c52c0d0.
   The logarithm identity is the elementary calculation in MerelAllDimensions.M007,
   NumberField.log_rootDiscr. -/
open UnitClassRegulatorMajorantAux

theorem Conjectures.CenterManuscripts.HighHeightFieldSize : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A → ℕ, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → Module.finrank ℚ K ≤ f l ∧ Real.log (NumberField.rootDiscr K) ≤ (f l : ℝ)) := by
  classical
  intro A P pol valid val Z
  refine ⟨fun l => l.length + discrBound l,
    (Primrec.nat_add.comp Primrec.list_length prim_discrBound).to_comp, ?_⟩
  intro K _ _ a l hl
  obtain ⟨hmin, hadj⟩ := hl
  have hdeg : Module.finrank ℚ K ≤ l.length := by
    let pba := (Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
      ((Subalgebra.equivOfEq _ _ hadj).trans Subalgebra.topEquiv)
    rw [pba.finrank]
    simp [pba, Algebra.adjoin.powerBasis,
      show minpoly ℚ a = polOf l from hmin, natDegree_polOf_le]
  refine ⟨hdeg.trans (Nat.le_add_right _ _), ?_⟩
  have hd : |(NumberField.discr K : ℝ)| ≤ (discrBound l : ℝ) :=
    abs_discr_le_discrBound hmin hadj
  have hn : (1 : ℝ) ≤ Module.finrank ℚ K :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  rw [NumberField.rootDiscr_def, Real.log_rpow (by simpa using NumberField.discr_ne_zero K),
    Int.cast_abs, inv_mul_eq_div]
  exact (div_le_self (show 0 ≤ Real.log |(NumberField.discr K : ℝ)| by
    simpa using Real.log_intCast_nonneg (NumberField.discr K)) hn).trans
      ((Real.log_le_self (abs_nonneg _)).trans
        (hd.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))))
