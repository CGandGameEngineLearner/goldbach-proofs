import Conjectures.CenterManuscripts.FieldRankFromPlane
import Conjectures.CenterManuscripts.FieldWholePlaneTest

theorem Conjectures.CenterManuscripts.FieldDescriptionRecovery : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List (A × A) × List (P × A × A); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (X : Set (K × K)) (v : B) => let w := v.1.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ (∀ t ∈ v.2, (Z a t.1).Infinite ∧ Z a t.1 ≠ Set.univ ∧ (val a t.2.1,val a t.2.2) ∈ Z a t.1) ∧ X = (↑w.toFinset : Set (K × K)) ∪ ⋃ t ∈ v.2.toFinset, Z a t.1; (∃ g : A × List P →. B, Partrec g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; X ≠ Set.univ → ∃ v ∈ g (l,S), spec a X v) → (∃ f : A × List P → Option (List (A × A)) × (A × A), Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; let y := f (l,S); match y.1 with | none => X.Infinite ∧ (val a y.2.1,val a y.2.2) ∈ X | some v => let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ X))) := by
  classical
  intro A P pol valid val Z B spec
  rintro ⟨g, cg, hg⟩
  obtain ⟨legal, cl, hl⟩ := RankPlane.legal_algorithm
  obtain ⟨plane, cp, hp⟩ := Conjectures.CenterManuscripts.FieldWholePlaneTest
  let Y := Option (List (A × A)) × (A × A)
  let d : Y := (none, [], [])
  let pick : B → Y := fun v =>
    List.casesOn v.2 (some v.1, [], []) (fun t _ => (none, t.2))
  have ck : Primrec pick := by
    exact Primrec.list_casesOn (h := fun (_ : B) (t : (P × A × A) × List (P × A × A)) =>
      ((none, t.1.2) : Y)) Primrec.snd
      ((Primrec.option_some.comp Primrec.fst).pair (Primrec.const ([], [])))
      ((Primrec.const none).pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to₂
  let run : A × List P →. Y := fun z =>
    bif legal z.1 then (bif plane z then Part.some d else (g z).map pick) else Part.some d
  have cr : Partrec run := by
    exact Partrec.cond (cl.comp Computable.fst)
      (Partrec.cond cp (Computable.const d).partrec
        (cg.map (g := fun _ => pick) (ck.to_comp.comp Computable.snd).to₂))
      (Computable.const d).partrec
  have tot (z : A × List P) : ∃ y, y ∈ run z := by
    obtain ⟨l,S⟩ := z
    cases e : legal l with
    | false => exact ⟨d, by simp [run, e]⟩
    | true =>
      cases b : plane (l,S) with
      | true => exact ⟨d, by simp [run, e, b]⟩
      | false =>
        obtain ⟨K, fk, nk, a, ha⟩ := RankPlane.realization l ((hl l).mp e)
        obtain ⟨v, hv, _⟩ := hg K a l ha S (fun h => Bool.false_ne_true (b.symm.trans ((hp K a l ha S).mpr h)))
        exact ⟨pick v, by simp only [run, e, b, cond_true, cond_false]
                          exact (Part.mem_map_iff _).mpr ⟨v, hv, rfl⟩⟩
  choose f hf using tot
  refine ⟨f, cr.of_eq_tot hf, ?_⟩
  intro K fk nk a l ha S X y
  have e : legal l = true := (hl l).mpr (@RankPlane.legal_of K fk nk a l ha)
  have hy : y ∈ run (l,S) := hf _
  by_cases hx : X = Set.univ
  · have b := (hp K a l ha S).mpr hx
    have ey : y = d := by simpa [run, e, b] using hy
    rw [ey, hx]
    exact ⟨Set.infinite_univ, Set.mem_univ _⟩
  · have b : plane (l,S) = false := Bool.eq_false_iff.mpr (mt (hp K a l ha S).mp hx)
    obtain ⟨⟨v,w⟩, hv, hs⟩ := hg K a l ha S hx
    have ey : y = pick (v,w) := by
      refine Part.mem_unique hy ?_
      simp only [run, e, b, cond_true, cond_false]
      exact (Part.mem_map_iff _).mpr ⟨_, hv, rfl⟩
    rw [ey]
    cases w with
    | nil =>
      refine ⟨hs.1, fun u => ?_⟩
      rw [show X = _ from hs.2.2]
      simp
    | cons t ts =>
      obtain ⟨hi, _, hm⟩ := hs.2.1 t (by simp)
      have sub : Z a t.1 ⊆ X := by
        rw [show X = _ from hs.2.2]
        exact fun u hu => Or.inr (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨by simp, hu⟩⟩)
      exact ⟨hi.mono sub, sub hm⟩
