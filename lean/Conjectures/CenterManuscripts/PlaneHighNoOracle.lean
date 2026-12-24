import Mathlib
import Conjectures.CenterManuscripts.HilbertSingularDecision
import Conjectures.CenterManuscripts.PlaneHighDecision
import Conjectures.CenterManuscripts.PlaneGenusZeroOpen

/-!
Task L-center-manuscripts-plane-high-no-oracle.
Source of the statement: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the
Rationals, Section 5. Proof written for this task. It composes three verified community modules.
Conjectures.CenterManuscripts.HilbertSingularDecision gives a Partrec test of
absolute irreducibility and, when the test fails, a finite list that contains all rational zeros.
Conjectures.CenterManuscripts.PlaneHighDecision gives a computable test of the high class.
Conjectures.CenterManuscripts.PlaneGenusZeroOpen gives the Partrec answer in the
parametric class. The procedure runs the first test. If it fails, the answer is false. If the
high test holds, the answer is false by the finiteness hypothesis. Otherwise the curve is in
the parametric class and the third module gives the answer.
-/

namespace PlaneHighNoOracleAux

/-- A guarded Partrec Boolean function: run `g` when the test holds, else say false. -/
theorem partrec_guard {α : Type} [Primcodable α] {c : α → Bool} {g : α →. Bool}
    (hc : Computable c) (hg : Partrec g) :
    ∃ r : α →. Bool, Partrec r ∧
      ∀ a, (c a = true → r a = g a) ∧ (c a = false → r a = Part.some false) := by
  refine ⟨_, Partrec.optionCasesOn_right (o := fun a => cond (c a) (some ()) none)
      (f := fun _ => false) (g := fun a _ => g a)
      (Computable.cond hc (Computable.const (some ())) (Computable.const none))
      (Computable.const false) (hg.comp Computable.fst).to₂, ?_⟩
  intro a
  constructor
  · intro h
    simp only [h]
    rfl
  · intro h
    simp only [h]
    rfl

end PlaneHighNoOracleAux

theorem Conjectures.CenterManuscripts.PlaneHighNoOracle : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; (∀ l, high l → (Z l).Finite) → ∃ f : List (ℤ × ℕ × ℕ) →. Bool, Partrec f ∧ ∀ l, Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (poly l)) → (¬ Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∨ high l ∨ (∃ x y : RatFunc (AlgebraicClosure ℚ), MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y))) → ∃ b ∈ f l, (b = true ↔ (Z l).Infinite)) := by
  intro poly Z high hfin
  obtain ⟨sd, hsd, hsds⟩ := Conjectures.CenterManuscripts.HilbertSingularDecision
  obtain ⟨hd, hhd, hhds⟩ := Conjectures.CenterManuscripts.PlaneHighDecision
  obtain ⟨gz, hgz, hgzs⟩ := Conjectures.CenterManuscripts.PlaneGenusZeroOpen
  obtain ⟨r1, hr1, hr1s⟩ := PlaneHighNoOracleAux.partrec_guard (c := fun l => !(hd l)) (g := gz)
    (Primrec.not.to_comp.comp hhd) hgz
  obtain ⟨r2, hr2, hr2s⟩ := PlaneHighNoOracleAux.partrec_guard
    (c := fun p : List (ℤ × ℕ × ℕ) × (Bool × List (ℚ × ℚ)) => p.2.1) (g := fun p => r1 p.1)
    (Computable.fst.comp Computable.snd) (hr1.comp Computable.fst)
  refine ⟨fun l => (sd l).bind fun v => r2 (l, v), Partrec.bind hsd hr2.to₂, ?_⟩
  intro l hirr hclass
  obtain ⟨v, hv, hv1, _, _, hv4⟩ := hsds l hirr
  by_cases hb : v.1 = true
  · have habs := hv1.mp hb
    have e2 : r2 (l, v) = r1 l := (hr2s (l, v)).1 hb
    by_cases hh : hd l = true
    · have hhigh := (hhds l).mp hh
      have e1 : r1 l = Part.some false := (hr1s l).2 (by simp [hh])
      refine ⟨false, ?_, ?_⟩
      · rw [Part.mem_bind_iff]
        refine ⟨v, hv, ?_⟩
        rw [e2, e1]
        exact Part.mem_some false
      · constructor
        · intro h
          cases h
        · intro hinf
          exact absurd (hfin l hhigh) hinf
    · have hnh : ¬ high l := fun h => hh ((hhds l).mpr h)
      have e1 : r1 l = gz l := (hr1s l).1 (by simpa using hh)
      have hpar : ∃ x y : RatFunc (AlgebraicClosure ℚ), MvPolynomial.aeval ![x,y] (poly l) = 0 ∧
          ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y) := by
        rcases hclass with h | h | h
        · exact absurd habs h
        · exact absurd h hnh
        · exact h
      obtain ⟨b, hbm, _, hb2⟩ := hgzs l habs hpar
      refine ⟨b, ?_, hb2⟩
      rw [Part.mem_bind_iff]
      refine ⟨v, hv, ?_⟩
      rw [e2, e1]
      exact hbm
  · have hb' : v.1 = false := by simpa using hb
    have e2 : r2 (l, v) = Part.some false := (hr2s (l, v)).2 hb'
    refine ⟨false, ?_, ?_⟩
    · rw [Part.mem_bind_iff]
      refine ⟨v, hv, ?_⟩
      rw [e2]
      exact Part.mem_some false
    · constructor
      · intro h
        cases h
      · intro hinf
        exfalso
        apply hinf
        exact (List.finite_toSet v.2).subset (fun u hu => hv4 hb' u hu)
