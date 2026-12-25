import Mathlib
import Conjectures.CenterManuscripts.FieldChartTangentCriterion
import Conjectures.CenterManuscripts.FieldTangentCertificateEnumeration

theorem Conjectures.CenterManuscripts.FieldNormalProjectiveSearch : (by
  classical
  exact (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F), Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) → (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q)) → ∃ (n : ℕ) (Z : Fin n → F), (∃ j : Fin n, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧ ∀ j, Z j ≠ 0 → let R := Algebra.adjoin K (Set.range (fun i => Z i / Z j)); ∀ x : F, IsIntegral R x → x ∈ R) → (let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; ∃ prep : A × P →. List P, Partrec prep ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)) → ∃ z ∈ prep (l,p), ∃ (F : Type) (_hF : Field F) (_hK : Algebra K F) (w : Fin 2 → F), (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ H a p ∣ q)) ∧ (let Z := fun i : Fin z.length => MvPolynomial.aeval w (H a (z.get i)); ∃ j : Fin z.length, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧ (let Z := fun i : Fin z.length => MvPolynomial.aeval w (H a (z.get i)); ∀ j, Z j ≠ 0 → let R := Algebra.adjoin K (Set.range (fun i => Z i / Z j)); ∀ x : F, IsIntegral R x → x ∈ R))) := by
  classical
  dsimp only
  intro hnorm
  have htan_ex : ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F]
      (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F),
      Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) →
      (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q)) →
      ∃ (n : ℕ) (Z : Fin n → F),
        (∃ j : Fin n, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧
        ∀ j, Z j ≠ 0 → let y := fun i => Z i / Z j; let L := AlgebraicClosure K;
          ∃ B : List (MvPolynomial (Fin n) K), (∀ b ∈ B, MvPolynomial.aeval y b = 0) ∧
            ∀ u : Fin n → L, (∀ b ∈ B, MvPolynomial.aeval u b = 0) →
              let ker := fun v : Fin n → L => ∀ b ∈ B, ∑ i, MvPolynomial.aeval u (MvPolynomial.pderiv i b) * v i = 0;
              ∀ v w : Fin n → L, ker v → ker w → ∀ i k, v i * w k = v k * w i := by
    intro K F _ _ _ _ p w hirr hfunc
    obtain ⟨n, Z, hgen, hint⟩ := hnorm K F p w hirr hfunc
    exact ⟨n, Z, hgen, (Conjectures.CenterManuscripts.FieldChartTangentCriterion K F p w hirr hfunc n Z hgen).mp hint⟩
  obtain ⟨test, htest_c, htest_spec⟩ :=
    Conjectures.CenterManuscripts.FieldTangentCertificateEnumeration htan_ex
  refine ⟨fun lp => Nat.rfindOpt (fun i => test lp i), ?_, ?_⟩
  · exact Partrec.rfindOpt htest_c
  · intro K _ _ a l hval p hirr
    obtain ⟨⟨i0, z0, hz0⟩, hsound⟩ := htest_spec K a l hval p hirr
    have hdom : (Nat.rfindOpt (fun i => test (l, p) i)).Dom :=
      Nat.rfindOpt_dom.mpr ⟨i0, z0, hz0⟩
    refine ⟨(Nat.rfindOpt (fun i => test (l, p) i)).get hdom, Part.get_mem hdom, ?_⟩
    obtain ⟨i, hi⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
    obtain ⟨F, hF, hK, w, hfunc, hgen, htan⟩ := hsound i _ hi
    refine ⟨F, hF, hK, w, hfunc, hgen, ?_⟩
    exact (@Conjectures.CenterManuscripts.FieldChartTangentCriterion
      K F _ _ hF hK _ w hirr hfunc _ _ hgen).mpr htan
