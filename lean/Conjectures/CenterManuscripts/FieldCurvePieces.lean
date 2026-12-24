import Mathlib
import Conjectures.CenterManuscripts.FieldSystemClassification
import Conjectures.CenterManuscripts.FieldSystemCompression

/- Taoyu Zhu, Hilbert’s Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings §2, 53bd725dcc.
   Adapted from our FieldPiecesFromFactors 2b6aefaa8aaae18174b6142869f6e05c1c29101e.
   Use the finite output directly or keep one compressed equation with its witness.
   Verified dependencies from CGandGameEngineLearner/goldbach-proofs:
   FieldSystemClassification @quietsmile 49ceb0fe7d311ce2d1487451744aa262608b3c54
   FieldSystemCompression @yanshaokai 8fa0faa2cf8e4737b4b1f44e94ce9620bd82b1dd
-/
open Conjectures.CenterManuscripts in

theorem Conjectures.CenterManuscripts.FieldCurvePieces : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); let B := List (A × A) × List (P × A × A); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (X : Set (K × K)) (v : B) => let w := v.1.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ (∀ t ∈ v.2, (Z a t.1).Infinite ∧ Z a t.1 ≠ Set.univ ∧ (val a t.2.1,val a t.2.2) ∈ Z a t.1) ∧ X = (↑w.toFinset : Set (K × K)) ∪ ⋃ t ∈ v.2.toFinset, Z a t.1; D → ∃ g : A × List P →. B, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X ≠ Set.univ → ∃ v ∈ g (l,S), spec a X v) := by
  classical
  intro A P pol valid val Z D B spec dec
  obtain ⟨c,hc,sc⟩ := FieldSystemClassification dec
  obtain ⟨compress,hco,sco⟩ := FieldSystemCompression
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
