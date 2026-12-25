import Mathlib
import Conjectures.CenterManuscripts.FieldPositiveFibreDeletion.GeomTransfer
import Conjectures.CenterManuscripts.FieldPositiveFibreDeletion.SearchAndFibre

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §4 (53bd725dcc), paper/sections/existence.tex.
   Assembles the computable witness search and deleted-fibre enumeration in
   SearchAndFibre with the geometric transfer and smoothness/genus certificates
   in GeomTransfer. -/

open Conjectures.CenterManuscripts.FieldPositiveFibreDeletionAux in
theorem Conjectures.CenterManuscripts.FieldPositiveFibreDeletion : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let L := List (A × A); let pts := fun {K : Type} [Field K] [NumberField K] (a : K) (w : L) => w.map (fun x => (val a x.1,val a x.2)); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (b : List A) (x : K) => (b.zipIdx.map (fun t => val a t.1 * x^t.2)).sum; let legal := fun {K : Type} [Field K] [NumberField K] (a : K) (q : P) => Abs a q ∧ ¬ Par a q ∧ Sm a q ∧ ∀ u : Fin 2 → AlgebraicClosure K, MvPolynomial.aeval u (H a q) = 0 → ∃ i : Fin 2, MvPolynomial.aeval u (MvPolynomial.pderiv i (H a q)) ≠ 0; ∃ cut : A × P × List A →. P × List A × A × L, Partrec cut ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → (Hi a p ∨ ¬ Par a p) → ∀ B : List A, ∃ t ∈ cut (l,p,B), let q := t.1; let h := ev a t.2.1; let c := val a t.2.2.1; let w := pts a t.2.2.2; legal a q ∧ (Hi a p → Hi a q) ∧ (∀ b ∈ B, h (val a b) = 0) ∧ w.Nodup ∧ (∀ u, u ∈ w ↔ u ∈ Z a p ∧ h u.1 = 0) ∧ Set.BijOn (fun u : K × K => (u.1,c+h u.1*u.2)) (Z a q) {u | u ∈ Z a p ∧ h u.1 ≠ 0} ∧ (∀ x y : K, MvPolynomial.aeval ![x,y] (H a q) = MvPolynomial.aeval ![x,c+h x*y] (H a p))) := by
  classical
  obtain ⟨cut, cutC, cut_spec⟩ := exists_cut_engine
  refine ⟨cut, cutC, ?_⟩
  intro K _ _ a l hv p hp hpos B
  have hex : ∃ wit : Wit, probe (l, p, B) wit = true := by
    let S : Finset K := (B.map (FieldSysCommon.val a)).toFinset
    obtain ⟨h, c, u, v, w1, b, d, hn, hS, hsing, havoid⟩ :=
      certificate_with_B (H a p) hp hpos S
    exact exists_probe_wit a hv.1 hv.2 p B h c u v w1 b d hn
      (fun x hx => hS _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx)))
      hsing havoid
  have hdim : ∀ wit : Wit, probe (l, p, B) wit = true →
      ringKrullDim (MvPolynomial (Fin 2) (AlgebraicClosure K) ⧸
        Ideal.span ({MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p),
          MvPolynomial.map (algebraMap K (AlgebraicClosure K))
            (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1))} :
          Set (MvPolynomial (Fin 2) (AlgebraicClosure K)))) ≤ 0 := by
    intro wit hwit
    obtain ⟨hn, _, hsing, havoid⟩ := (probe_iff a hv.1 p B wit).mp hwit
    exact (sound_full (H a p) (polyU a wit.1) (FieldSysCommon.val a wit.2.1)
      (ZeroCode.poly a 2 wit.2.2.1) (ZeroCode.poly a 2 wit.2.2.2.1)
      (ZeroCode.poly a 2 wit.2.2.2.2.1) (ZeroCode.poly a 2 wit.2.2.2.2.2.1)
      (ZeroCode.poly a 2 wit.2.2.2.2.2.2) hp hpos hn hsing havoid).2.2.2.2.2.2.2
  obtain ⟨wit, hwit, w, hmem, hnodup, hfib⟩ := cut_spec K a l hv p B hex hdim
  obtain ⟨hn, hB, hsing, havoid⟩ := (probe_iff a hv.1 p B wit).mp hwit
  obtain ⟨hAbs, hNotPar, hSmK, hSmAlg, hHi, hBij, hEval, _⟩ :=
    sound_full (H a p) (polyU a wit.1) (FieldSysCommon.val a wit.2.1)
      (ZeroCode.poly a 2 wit.2.2.1) (ZeroCode.poly a 2 wit.2.2.2.1)
      (ZeroCode.poly a 2 wit.2.2.2.2.1) (ZeroCode.poly a 2 wit.2.2.2.2.2.1)
      (ZeroCode.poly a 2 wit.2.2.2.2.2.2) hp hpos hn hsing havoid
  have hqeq : H a (shearP wit.1 wit.2.1 p) =
      MvPolynomial.aeval
        ![MvPolynomial.X 0,
          MvPolynomial.C (FieldSysCommon.val a wit.2.1) +
            Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1) *
              MvPolynomial.X 1]
        (H a p) := H_shearP a wit.1 wit.2.1 p
  have hpolyU_eval : ∀ x : K, Polynomial.eval x (polyU a wit.1) = ev a wit.1 x :=
    eval_polyU a wit.1
  refine ⟨(shearP wit.1 wit.2.1 p, wit.1, wit.2.1, w), hmem, ?_⟩
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hB, hnodup, hfib, ?_, ?_⟩
  · change Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K))
      (H a (shearP wit.1 wit.2.1 p)))
    rw [hqeq]
    exact hAbs
  · change ¬ ParPred (H a (shearP wit.1 wit.2.1 p))
    rw [hqeq]
    exact hNotPar
  · intro u hu
    have hu0 : MvPolynomial.aeval ![u.1, u.2] (H a (shearP wit.1 wit.2.1 p)) = 0 :=
      (mem_Zset_iff a (shearP wit.1 wit.2.1 p) u).mp hu
    change ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2]
      (MvPolynomial.pderiv i (H a (shearP wit.1 wit.2.1 p))) ≠ 0
    rw [hqeq] at hu0 ⊢
    exact hSmK u.1 u.2 hu0
  · intro u hu
    change MvPolynomial.aeval u (H a (shearP wit.1 wit.2.1 p)) = 0 at hu
    change ∃ i : Fin 2, MvPolynomial.aeval u
      (MvPolynomial.pderiv i (H a (shearP wit.1 wit.2.1 p))) ≠ 0
    rw [hqeq] at hu ⊢
    exact hSmAlg u hu
  · intro hHip
    change HiPred (H a (shearP wit.1 wit.2.1 p))
    rw [hqeq]
    exact hHi hHip
  · have hZq : Zset a (shearP wit.1 wit.2.1 p) =
        {u : K × K | MvPolynomial.aeval ![u.1, u.2] (H a (shearP wit.1 wit.2.1 p)) = 0} := by
      ext u; exact mem_Zset_iff a (shearP wit.1 wit.2.1 p) u
    have hZp : {u : K × K | u ∈ Zset a p ∧ ev a wit.1 u.1 ≠ 0} =
        {u : K × K | MvPolynomial.aeval ![u.1, u.2] (H a p) = 0 ∧
          Polynomial.eval u.1 (polyU a wit.1) ≠ 0} := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_Zset_iff, hpolyU_eval]
    change Set.BijOn (fun u : K × K => (u.1, FieldSysCommon.val a wit.2.1 + ev a wit.1 u.1 * u.2))
      (Zset a (shearP wit.1 wit.2.1 p)) {u : K × K | u ∈ Zset a p ∧ ev a wit.1 u.1 ≠ 0}
    rw [hZq, hZp, hqeq]
    simpa only [← hpolyU_eval] using hBij
  · intro x y
    change MvPolynomial.aeval ![x, y] (H a (shearP wit.1 wit.2.1 p)) =
      MvPolynomial.aeval ![x, FieldSysCommon.val a wit.2.1 + ev a wit.1 x * y] (H a p)
    rw [hqeq, ← hpolyU_eval]
    exact hEval x y
