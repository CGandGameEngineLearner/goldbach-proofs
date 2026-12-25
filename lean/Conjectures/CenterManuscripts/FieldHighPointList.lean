import Mathlib
import Conjectures.CenterManuscripts.HighHeightUniform
import Conjectures.CenterManuscripts.HighHeightList

set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.FieldHighPointList : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∃ F : A × P →. List (A × A), Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Hi a p → ∃ w ∈ F (l,p), let v := w.map (fun x => (val a x.1,val a x.2)); v.Nodup ∧ ∀ u, (u ∈ v ↔ u ∈ Z a p)) := by
  classical
  intro A P pol valid val Z H Abs Hi
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.HighHeightUniform
  obtain ⟨g,cg,hg⟩ := Conjectures.CenterManuscripts.HighHeightList
  refine ⟨fun t => g (t, Int.ofNat (f t)),
    cg.comp (Computable.id.pair (FieldSysCommon.primrec_int_ofNat.to_comp.comp cf)), ?_⟩
  intro K inst nf a l hl p ha hh
  obtain ⟨z,hz,hd,he⟩ := hg K a l hl p (f (l,p) : ℤ) (hf K a l hl p ha hh)
  refine ⟨z,hz,hd,?_⟩
  intro u
  have h := Set.ext_iff.mp he u
  rw [Finset.mem_coe, List.mem_toFinset] at h
  exact h
