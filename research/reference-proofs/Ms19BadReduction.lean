import Conjectures.Erdos.Ms19HeightLower

/-!
# Morton–Silverman, Lemma 2, second part of (7)
The two inputs below are the actual desk statements. The conditional proof
uses the accepted Sylvester matrix lemmas over the field of definition.
-/
namespace Ms19BadReduction
open CobaltHeight

def Defect : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (I : Type) [Fintype I] (z : I → K) (n : ℕ), 1 ≤ n →
    ∀ M : Matrix (Fin n) (Fin n) K, M.det ≠ 0 →
    (∀ i j, M i j = 0 ∨ ∃ k, M i j = z k) →
    ∃ S : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ S ↔ ∃ k, w M.det < (w (z k)) ^ n) ∧
      (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) ≤
        n * Height.logHeight z + (Module.finrank ℚ K : ℝ) * Real.log (n.factorial : ℝ)
)

def Reduction : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ d : ℕ, 2 ≤ d →
    ∀ F : Fin 2 × Fin (d+1) → K, F ≠ 0 →
    let poly := fun i : Fin 2 => ∑ j : Fin (d+1), Polynomial.C (F (i,j)) * Polynomial.X ^ j.val
    let R := (Polynomial.sylvester (poly 0) (poly 1) d d).det
    ∀ w : NumberField.FinitePlace K,
    ((∃ i, w R < (w (F i)) ^ (d+d)) ↔ (
    let V := (w.maximalIdeal.valuation K).valuationSubring
    let k := IsLocalRing.ResidueField V
    ∃ (a : K) (G : Fin 2 × Fin (d+1) → V), a ≠ 0 ∧
      (∀ i, (G i : K) = a * F i) ∧ (∃ i, IsUnit (G i)) ∧
      ∃ x y : AlgebraicClosure k, (x ≠ 0 ∨ y ≠ 0) ∧
        ∀ i : Fin 2, (∑ j : Fin (d+1),
          algebraMap k (AlgebraicClosure k) (IsLocalRing.residue V (G (i,j))) *
          x ^ j.val * y ^ (d-j.val)) = 0))
)

theorem bad_primes (hd : Defect) (hr : Reduction) (K : Type) [Field K] [NumberField K]
    (d : ℕ) (h : 2 ≤ d) (F : Fin 2 × Fin (d+1) → K) (hg : good F) :
    ∃ S : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ S ↔
        let V := (w.maximalIdeal.valuation K).valuationSubring
        let k := IsLocalRing.ResidueField V
        ∃ (a : K) (G : Fin 2 × Fin (d+1) → V), a ≠ 0 ∧
          (∀ i, (G i : K) = a * F i) ∧ (∃ i, IsUnit (G i)) ∧
          ∃ x y : AlgebraicClosure k, (x ≠ 0 ∨ y ≠ 0) ∧
            ∀ i : Fin 2, (∑ j : Fin (d+1),
              algebraMap k (AlgebraicClosure k) (IsLocalRing.residue V (G (i,j))) *
              x ^ j.val * y ^ (d-j.val)) = 0) ∧
      (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / (Module.finrank ℚ K : ℝ) ≤
        (2 * (d : ℝ)) * (Height.logHeight F / (Module.finrank ℚ K : ℝ)) +
          Real.log ((2*d).factorial : ℝ) := by
  have hf : F ≠ 0 := by
    intro h0
    obtain ⟨i,hi⟩ := hg 1 0 (.inl one_ne_zero)
    simp [h0] at hi
  obtain ⟨S,hs,hb⟩ := hd K _ F (d+d) (by omega) (mat F) (detGood F hg) (matval F)
  refine ⟨S, ?_, ?_⟩
  · intro w
    rw [hs]
    unfold mat
    rw [Matrix.det_transpose]
    exact hr K d h F hf w
  · have hn : 0 < (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast Module.finrank_pos
    rw [show d+d = 2*d by omega] at hb
    push_cast at hb
    apply (div_le_iff₀ hn).mpr
    convert hb using 1
    field_simp


#print axioms bad_primes
end Ms19BadReduction
