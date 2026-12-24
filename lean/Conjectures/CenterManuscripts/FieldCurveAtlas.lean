import Mathlib
import Conjectures.CenterManuscripts.FieldCurveAtlas.Engine
import Conjectures.CenterManuscripts.FieldCurveAtlas.Soundness
import Conjectures.CenterManuscripts.FieldCurveAtlas.Completeness

theorem Conjectures.CenterManuscripts.FieldCurveAtlas : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let N := List (A × List ℕ); let Inp := A × ℕ × List N; let poly := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (f : N) => (f.map (fun t => (MvPolynomial.C (val a t.1) : MvPolynomial (Fin n) K) * (t.2.map (fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).prod : A × List ℕ → MvPolynomial (Fin n) K)).sum; let ok := fun (n : ℕ) (s : List N) => ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < n; let dim := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L) ∘ poly a n) '' (↑s.toFinset : Set N)); ringKrullDim (MvPolynomial (Fin n) L ⧸ J); let X := fun {K : Type} [Field K] [NumberField K] (a : K) (n : ℕ) (s : List N) => {w : List K | ∃ u : Fin n → K, w = List.ofFn u ∧ ∀ f ∈ s, MvPolynomial.eval u (poly a n f) = 0}; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); ∃ f : Inp →. (List (List A) × List C), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (n : ℕ) (s : List N), ok n s → dim a n s ≤ 1 → ∃ z ∈ f (l,n,s), (∀ c ∈ z.2, good a c) ∧ X a n s = (↑(z.1.map (List.map (val a))).toFinset : Set (List K)) ∪ ⋃ c ∈ z.2.toFinset, (φ a c) '' (U a c)) := by
  refine ⟨FieldCurveAtlasAux.solveMain, FieldCurveAtlasAux.partrec_solveMain, ?_⟩
  intro K _ _ a l hv n s hok hdim
  have hdim' : ringKrullDim (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span ((MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘
        FieldCurveAtlasSound.polyA a n) '' (↑s.toFinset : Set FieldCurveAtlasAux.NType))) ≤ 1 := by
    have h1 := hdim
    dsimp only at h1
    rw [List.coe_toFinset] at h1 ⊢
    exact h1
  have hex := FieldCurveAtlasComplete.exists_cert_of_dim_le_one a l hv n s hok hdim'
  classical
  exact FieldCurveAtlasSound.solveMain_spec a l hv n s hok hex
