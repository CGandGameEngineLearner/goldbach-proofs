import Mathlib
import Conjectures.CenterManuscripts.FieldPrimeNonsquare
import Conjectures.CenterManuscripts.FieldAnisotropicMerge
import Conjectures.CenterManuscripts.FieldFiniteEnumeration

private theorem field_nat_code_computable : Computable (fun n : ℕ => [(n : ℚ)]) := by
  have c : Primrec (fun n : ℕ => (n : ℚ)) := by
    refine (HilbertSingularDecisionAux.primrec_mkRatSafe.comp
      (HilbertSingularDecisionAux.primrec_int_ofNat.pair (Primrec.const 1))).of_eq fun n => ?_
    simpa using HilbertSingularDecisionAux.mkRatSafe_rat (n : ℚ)
  exact Computable.list_cons.comp c.to_comp (Computable.const [])

theorem Conjectures.CenterManuscripts.FieldSystemFiniteList : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); D → ∃ f : A × List P →. List (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X.Finite → ∃ v ∈ f (l,S), let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ X)) := by
  intro A P pol valid val Z D hD
  obtain ⟨prime, cp, hp⟩ := Conjectures.CenterManuscripts.FieldPrimeNonsquare
  obtain ⟨merge, cm, hm⟩ := Conjectures.CenterManuscripts.FieldAnisotropicMerge
  obtain ⟨enumerate, ce, he⟩ := Conjectures.CenterManuscripts.FieldFiniteEnumeration hD
  let step := fun x : A × List P => fun t : P × P => merge (x.1, [(prime x.1 : ℚ)], t)
  have cs : Computable₂ step := by
    have c : Computable (fun u : (A × List P) × (P × P) => u.1.1) :=
      Computable.fst.comp Computable.fst
    exact (cm.comp (c.pair ((field_nat_code_computable.comp (cp.comp c)).pair Computable.snd))).to₂
  let combine := fun x : A × List P => x.2.foldr (fun p q => step x (p,q)) ([] : P)
  have cc : Computable combine :=
    FieldRect.foldC (b := step) Computable.snd (Computable.const []) cs
  refine ⟨fun x => enumerate (x.1, combine x), ce.comp (Computable.fst.pair cc), ?_⟩
  intro K _ _ a l hl S
  have hn : ¬ IsSquare (val a [(prime l : ℚ)]) := by
    change ¬ IsSquare (Polynomial.aeval a (FieldRect.pol [(prime l : ℚ)]))
    rw [FieldRect.pol_cons, show FieldRect.pol [] = 0 from rfl]
    simpa using (hp K a l hl).2
  have hz (s : List P) : Z a (combine (l,s)) = {u : K × K | ∀ p ∈ s, u ∈ Z a p} := by
    induction s with
    | nil =>
      change Z a [] = _
      ext u
      simp [Z]
    | cons p s ih =>
      change Z a (merge (l, [(prime l : ℚ)], p, combine (l,s))) = _
      have step_eq : Z a (merge (l, [(prime l : ℚ)], p, combine (l,s))) =
          Z a p ∩ Z a (combine (l,s)) := hm K a l hl _ hn p _
      rw [step_eq, ih]
      ext u
      simp
  intro X hfin
  have hEq : Z a (combine (l,S)) = X := hz S
  have hf : (Z a (combine (l,S))).Finite := hEq.symm ▸ hfin
  obtain ⟨v,hv,hw,hmem⟩ := he K a l hl (combine (l,S)) hf
  refine ⟨v,hv,hw,fun u => ?_⟩
  rw [← hEq]
  exact hmem u
