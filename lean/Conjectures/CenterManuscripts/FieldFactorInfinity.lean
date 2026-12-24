import Mathlib

/- Taoyu Zhu, 二元希尔伯特第十问题：数域与有限生成子环,
   §2 (53bd725dcc, paper/sections/curves.tex). Following the desk outline, use lazy branching so
   no termination assumption is needed on the split locus. -/
theorem Conjectures.CenterManuscripts.FieldFactorInfinity : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); (∃ G : A × P →. Bool, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ b ∈ G (l,p), (b = true ↔ Abs a p)) → (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ¬ Abs a p → (Z a p).Finite) → (∃ f : A × P →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) h) → ∃ b ∈ f (l,p), (b = true ↔ (Z a p).Infinite)) → (∃ F : A × P →. Bool, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ b ∈ F (l,p), (b = true ↔ (Z a p).Infinite))) := by
  intro A P pol valid val Z H Abs test split decideAbs
  obtain ⟨G,hG,specG⟩ := test
  obtain ⟨f,hf,specf⟩ := decideAbs
  let select := fun (u : A × P) (b : Bool) => cond b (f u) (Part.some false)
  have recSel : Partrec₂ select :=
    Partrec.cond Computable.snd (hf.comp Computable.fst) (Computable.const false).partrec
  refine ⟨fun u => (G u).bind (select u), Partrec.bind hG recSel, ?_⟩
  intro K _ _ a l hv p hp
  obtain ⟨b,hb,eb⟩ := specG K a l hv p hp
  cases b with
  | false =>
    have ht : ¬ Abs a p := fun h => Bool.false_ne_true (eb.mpr h)
    exact ⟨false, Part.mem_bind hb (Part.mem_some _),
      iff_of_false Bool.false_ne_true (fun h => h (split K a l hv p hp ht))⟩
  | true =>
    obtain ⟨c,hc,ec⟩ := specf K a l hv p (eb.mp rfl)
    exact ⟨c,Part.mem_bind hb hc,ec⟩