import Conjectures.CenterManuscripts.FieldSystemClassification.F07RankFromPlane

/-
SPDX-License-Identifier: Apache-2.0
Adapted from https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57fdf6320bb86ad60f11aeaa27f0b838432827a4/lean/Conjectures/CenterManuscripts/FieldSystemAssembly.lean
Adjusted module names and imports. The shared definitions come from FieldSystemVerification.
High genus proof uses lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Copyright 2026 Anthropic, PBC.
See the root file for the license and full notices.
-/

theorem FieldCurve.lists : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; (∃ f : A × List P →. List (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X.Finite → ∃ v ∈ f (l,S), let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ X)) → (∃ f : A × List P →. (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X.Nonempty → ∃ v ∈ f (l,S), (val a v.1,val a v.2) ∈ X) → (∃ f : A × List P → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; (f (l,S) = true ↔ X.Infinite)) → (∃ f : A × List P → Option (List (A × A)) × (A × A), Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; let y := f (l,S); match y.1 with | none => X.Infinite ∧ (val a y.2.1,val a y.2.2) ∈ X | some v => let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ X))) := by
  classical
  intro A P pol valid val Z
  rintro ⟨finite, cf, hf⟩ ⟨point, cp, hp⟩ ⟨inf, ci, hi⟩
  obtain ⟨legal, cl, hl⟩ := RankPlane.legal_algorithm
  let Y := Option (List (A × A)) × (A × A)
  let run : A × List P →. Y := fun x =>
    bif legal x.1 then
      bif inf x then (point x).map (fun p => (none, p))
      else (finite x).map (fun v => (some v, ([], [])))
    else Part.some (none, ([], []))
  have cr : Partrec run := by
    refine Partrec.cond (cl.comp Computable.fst) (Partrec.cond ci ?_ ?_)
      (Computable.const (none, ([], []))).partrec
    · exact cp.map (g := fun _ p => (none, p)) ((Computable.const none).pair Computable.snd)
    · exact cf.map (g := fun _ v => (some v, ([], [])))
        ((Computable.option_some.comp Computable.snd).pair (Computable.const ([], [])))
  have good (K : Type) [Field K] [NumberField K] (a : K) (l : A)
      (h : valid a l) (S : List P) :
      let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}
      ∃ y ∈ run (l,S), match y.1 with | none => X.Infinite ∧ (val a y.2.1,val a y.2.2) ∈ X | some v => let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ X) := by
    intro X
    have hv := (hl l).mpr (RankPlane.legal_of (a := a) (l := l) h)
    have he : inf (l,S) = true ↔ X.Infinite := hi K a l h S
    by_cases hx : X.Infinite
    · obtain ⟨p, pm, pg⟩ := hp K a l h S hx.nonempty
      refine ⟨(none,p), ?_, hx, pg⟩
      simp only [run, hv, he.mpr hx, cond_true]
      exact Part.mem_map _ pm
    · obtain ⟨v, vm, vg⟩ := hf K a l h S (Set.not_infinite.mp hx)
      have no := Bool.eq_false_iff.mpr (mt he.mp hx)
      refine ⟨(some v, ([], [])), ?_, vg⟩
      simp only [run, hv, no, cond_true, cond_false]
      exact Part.mem_map _ vm
  have total (x : A × List P) : ∃ y, y ∈ run x := by
    obtain ⟨l,S⟩ := x
    by_cases h : legal l = true
    · obtain ⟨K,inst,nf,a,ha⟩ := RankPlane.realization l ((hl l).mp h)
      obtain ⟨y,hy,_⟩ := good K a l ha S
      exact ⟨y,hy⟩
    · exact ⟨(none, ([], [])), by simp [run, h]⟩
  choose out hout using total
  refine ⟨out, cr.of_eq_tot hout, ?_⟩
  intro K inst nf a l h S X y
  obtain ⟨z,hz,hgood⟩ := good K a l h S
  have ey : y = z := Part.mem_unique (hout (l,S)) hz
  rw [ey]
  exact hgood
