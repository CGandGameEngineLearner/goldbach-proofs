import Mathlib
import Conjectures.CenterManuscripts.FieldSystemClassification.D16Valid
import Conjectures.CenterManuscripts.FieldWholePlaneTest

/-
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57fdf6320bb86ad60f11aeaa27f0b838432827a4/lean/Conjectures/CenterManuscripts/FieldInfinityFromFactors.lean
Adjusted module names and imports. The shared definitions come from FieldSystemVerification.
High genus proof uses lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Copyright 2026 Anthropic, PBC.
See the root file for the license and full notices.
-/

/- Taoyu Zhu, 二元希尔伯特第十问题：数域与有限生成子环, §2,
   github.com/GFRIEND-Eunha-Yuju/hilbert-tenth-number-fields, 53bd725dcc.
   We use verified Goldbach modules FieldValidityTest and FieldWholePlaneTest,
   CGandGameEngineLearner/goldbach-proofs (Apache-2.0), lean/Conjectures/
   CenterManuscripts. See also FieldClassificationMerge in that directory
   for the list recursion pattern. Our scan short-circuits as soon as one
   infinite component is found. -/

namespace FieldSplitScan
open Computable

theorem scan {A P : Type} [Primcodable A] [Primcodable P] [Inhabited P]
    {g : A × P →. Bool} (hg : Partrec g) :
    ∃ r : A × List P →. Bool, Partrec r ∧ ∀ a w (U : P → Prop),
      (∀ q ∈ w, ∃ b ∈ g (a,q), b = true ↔ U q) →
      ∃ c ∈ r (a,w), c = true ↔ ∃ q ∈ w, U q := by
  let step := fun (x : A × List P) (z : ℕ × Bool) =>
    cond z.2 (Part.some true) (g (x.1,x.2.getD z.1 default))
  have cs : Partrec₂ step := by
    have c : Computable fun t : (A × List P) × ℕ × Bool =>
        t.1.2.getD t.2.1 default :=
      (Primrec.list_getD default).to_comp.comp (snd.comp fst) (fst.comp snd)
    exact Partrec.cond (snd.comp snd) (Partrec.const' (Part.some true))
      (hg.comp ((fst.comp fst).pair c))
  let run := fun x => Nat.rec (motive := fun _ => Part Bool)
    (Part.some false) (fun i b => b.bind fun u => step x (i,u))
  refine ⟨fun x => run x x.2.length,
    Partrec.nat_rec (list_length.comp snd) (Partrec.const' (Part.some false)) cs, ?_⟩
  intro a w U ok
  have invariant (n : ℕ) (hn : n ≤ w.length) :
      ∃ c ∈ run (a,w) n, c = true ↔ ∃ q ∈ w.take n, U q := by
    induction n with
    | zero => exact ⟨false, Part.mem_some _, by simp⟩
    | succ n ih =>
      have lt : n < w.length := hn
      obtain ⟨c,hc,ec⟩ := ih (Nat.le_of_lt lt)
      obtain ⟨b,hb,eb⟩ := ok w[n] (List.getElem_mem lt)
      have hget : w.getD n default = w[n] := by simp [List.getD_eq_getElem?_getD,lt]
      refine ⟨c || b,?_,?_⟩
      · apply Part.mem_bind hc
        change (c || b) ∈ cond c (Part.some true) (g (a,w.getD n default))
        rw [hget]
        cases c
        · exact hb
        · exact Part.mem_some _
      rw [Bool.or_eq_true, ec, eb, List.take_succ_eq_append_getElem lt]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  simpa using invariant w.length le_rfl

end FieldSplitScan


/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §2 (53bd725dcc), source of the definitions. -/
private theorem cf3_zero_univ : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; ∀ (K : Type) [Field K] [NumberField K] (a : K) (p : P), H a p = 0 → Z a p = Set.univ) := by
  classical
  intro A P pol valid val Z H K iK nK a p h
  apply Set.eq_univ_iff_forall.mpr
  rintro ⟨x,y⟩
  have e := congrArg (MvPolynomial.eval ![x,y]) h
  simpa [H, Z, map_list_sum, List.map_map, Function.comp_def] using e


set_option maxHeartbeats 2000000 in

theorem FieldCurve.combine : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); (∃ F : A × P →. List P, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, H a p ≠ 0 → ∃ w ∈ F (l,p), (∀ q ∈ w, Irreducible (H a q)) ∧ Z a p = ⋃ q ∈ w.toFinset, Z a q) → (∃ F : A × P →. Bool, Partrec F ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ b ∈ F (l,p), (b = true ↔ (Z a p).Infinite)) → (∃ f : A × P → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (f (l,p) = true ↔ (Z a p).Infinite))) := by
  classical
  intro A P pol valid val Z H Abs factor branch
  obtain ⟨G,hG,sG⟩ := factor
  obtain ⟨g,hg,sg⟩ := branch
  obtain ⟨legal,cl,sl⟩ := FieldCurve.legal
  obtain ⟨whole,cw,sw⟩ := Conjectures.CenterManuscripts.FieldWholePlaneTest
  obtain ⟨r,cr,sr⟩ := FieldSplitScan.scan hg
  let loop := fun u : A × P => (G u).bind fun w => r (u.1,w)
  have cp : Partrec loop := by
    exact Partrec.bind (g := fun u w => r (u.1,w)) hG
      (cr.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  let allPts := fun u : A × P => whole (u.1,[u.2])
  have ca : Computable allPts :=
    cw.comp (Computable.fst.pair (Computable.list_cons.comp Computable.snd (Computable.const [])))
  let algo := fun u : A × P => cond (legal u.1)
    (cond (allPts u) (Part.some true) (loop u)) (Part.some false)
  have pr : Partrec algo :=
    Partrec.cond (cl.comp Computable.fst)
      (Partrec.cond ca (Partrec.const' (Part.some true)) cp) (Partrec.const' (Part.some false))
  have corr (K : Type) [Field K] [NumberField K] (a : K) (l : A) (hl : valid a l) (p : P) :
      ∃ b ∈ algo (l,p), b = true ↔ (Z a p).Infinite := by
    have yes : legal l = true := (sl l).mpr ⟨K,inferInstance,inferInstance,a,hl⟩
    have ew : allPts (l,p) = true ↔ Z a p = Set.univ := by
      simpa only [List.mem_singleton, forall_eq, Set.ofPred_mem_eq] using sw K a l hl [p]
    simp only [algo, yes, Bool.cond_true]
    cases h : allPts (l,p) with
    | true => exact ⟨true,Part.mem_some _,iff_of_true rfl (by rw [ew.mp h]; exact Set.infinite_univ)⟩
    | false =>
      have nz : H a p ≠ 0 := fun e =>
        Bool.false_ne_true (h.symm.trans (ew.mpr (cf3_zero_univ K a p e)))
      obtain ⟨w,hw,irr,cov⟩ := sG K a l hl p nz
      obtain ⟨b,hb,eb⟩ := sr l w (fun q => (Z a q).Infinite)
        (fun q hq => sg K a l hl q (irr q hq))
      refine ⟨b,Part.mem_bind (g := fun w => r (l,w)) hw hb,eb.trans ?_⟩
      rw [cov]
      constructor
      · rintro ⟨q,hq,hi⟩
        exact hi.mono fun x hx => Set.mem_iUnion₂.mpr ⟨q,List.mem_toFinset.mpr hq,hx⟩
      intro hi
      by_contra none
      apply hi
      apply (Finset.finite_toSet w.toFinset).biUnion
      intro q hq
      by_contra hqinf
      exact none ⟨q,List.mem_toFinset.mp hq,hqinf⟩
  have tot (u : A × P) : ∃ b, b ∈ algo u := by
    rcases u with ⟨l,p⟩
    cases e : legal l with
    | false => exact ⟨false, by simp [algo,e]⟩
    | true =>
      obtain ⟨K,i,j,a,ha⟩ := (sl l).mp e
      obtain ⟨b,hb,_⟩ := corr K a l ha p
      exact ⟨b,hb⟩
  choose F hF using tot
  refine ⟨F,pr.of_eq_tot hF,?_⟩
  intro K _ _ a l hl p
  obtain ⟨b,hb,eb⟩ := corr K a l hl p
  rw [Part.mem_unique (hF (l,p)) hb]
  exact eb
