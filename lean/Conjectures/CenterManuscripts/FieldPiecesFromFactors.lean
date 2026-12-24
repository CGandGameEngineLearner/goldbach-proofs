import Mathlib
import Conjectures.CenterManuscripts.FieldInfinityFromFactors
import Conjectures.CenterManuscripts.FieldClassificationFromSingle
import Conjectures.CenterManuscripts.FieldSystemCompression

/- Taoyu Zhu, 二元希尔伯特第十问题：数域与有限生成子环, §2 (53bd725dcc).
   CGandGameEngineLearner/goldbach-proofs, Apache-2.0. We use the verified
   FieldClassificationFromSingle and FieldSystemCompression, and our
   FieldInfinityFromFactors. When the proper locus is infinite, keep the
   compressed equation itself as the unique piece, with its witness. -/
set_option maxHeartbeats 2000000 in

theorem Conjectures.CenterManuscripts.FieldPiecesFromFactors : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); let B := List (A × A) × List (P × A × A); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (X : Set (K × K)) (v : B) => let w := v.1.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ (∀ t ∈ v.2, (Z a t.1).Infinite ∧ Z a t.1 ≠ Set.univ ∧ (val a t.2.1,val a t.2.2) ∈ Z a t.1) ∧ X = (↑w.toFinset : Set (K × K)) ∪ ⋃ t ∈ v.2.toFinset, Z a t.1; (D) → (∃ F : A × P →. List P, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, H a p ≠ 0 → ∃ w ∈ F (l,p), (∀ q ∈ w, Irreducible (H a q)) ∧ Z a p = ⋃ q ∈ w.toFinset, Z a q) → (∃ F : A × P →. Bool, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ b ∈ F (l,p), (b = true ↔ (Z a p).Infinite)) → (∃ g : A × List P →. B, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X ≠ Set.univ → ∃ v ∈ g (l,S), spec a X v)) := by
  classical
  intro A P pol valid val Z H Abs D B spec dec fac test
  have infTest := Conjectures.CenterManuscripts.FieldInfinityFromFactors fac test
  obtain ⟨c,hc,sc⟩ := Conjectures.CenterManuscripts.FieldClassificationFromSingle dec infTest
  obtain ⟨compress,hco,sco⟩ := Conjectures.CenterManuscripts.FieldSystemCompression
  let infiniteCase := fun u : A × List P => (([],[(compress u,(c u).2)]) : B)
  let finiteCase := fun (_ : A × List P) (w : List (A × A)) => ((w,[]) : B)
  let result := fun u => Option.casesOn (motive := fun _ => B) (c u).1
    (infiniteCase u) (finiteCase u)
  have hi : Computable infiniteCase :=
    (Computable.const []).pair
      (Computable.list_cons.comp (hco.pair (Computable.snd.comp hc)) (Computable.const []))
  have hf : Computable₂ finiteCase := Computable.snd.pair (Computable.const [])
  have computable : Computable result :=
    Computable.option_casesOn (Computable.fst.comp hc) hi hf
  refine ⟨fun u => Part.some (result u),computable,?_⟩
  intro K _ _ a l hl S X proper
  refine ⟨result (l,S),Part.mem_some _,?_⟩
  have cls := sc K a l hl S
  dsimp only at cls
  unfold result
  cases e : (c (l,S)).1 with
  | none =>
    rw [e] at cls
    have eqX : Z a (compress (l,S)) = X := sco K a l hl S
    change spec a X ([],[(compress (l,S),(c (l,S)).2)])
    refine ⟨List.nodup_nil,?_,?_⟩
    · intro t ht
      rw [List.mem_singleton] at ht
      subst t
      change (Z a (compress (l,S))).Infinite ∧ Z a (compress (l,S)) ≠ Set.univ ∧
        (val a (c (l,S)).2.1,val a (c (l,S)).2.2) ∈ Z a (compress (l,S))
      rw [eqX]
      exact ⟨cls.1,proper,cls.2⟩
    · simp [eqX]
  | some w =>
    rw [e] at cls
    change spec a X (w,[])
    refine ⟨cls.1,by simp,?_⟩
    ext u
    simpa [X, Z, val, pol] using (cls.2 u).symm
