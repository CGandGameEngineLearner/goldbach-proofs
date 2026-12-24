import Mathlib
import Conjectures.CenterManuscripts.FieldChartEvaluation

namespace DomainTest
open Computable
variable {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]

/-- Lift a test defined on the relevant inputs to finite conjunction,
    requiring no termination outside the given list. -/
def scan (f : α → β →. Bool) (p : α × List β) (n : ℕ) : Part Bool :=
  Nat.rec (Part.some true) (fun i u =>
    u.bind fun b => Part.map (fun c => b && c) (f p.1 (p.2.getD i default))) n

def every (f : α → β →. Bool) (p : α × List β) := scan f p p.2.length

set_option maxHeartbeats 750000 in
theorem everyP {f : α → β →. Bool} (hf : Partrec₂ f) : Partrec (every f) := by
  have cf : Partrec (fun z : (α × List β) × ℕ × Bool =>
      f z.1.1 (z.1.2.getD z.2.1 default)) :=
    hf.comp (fst.comp fst) ((Primrec.list_getD default).to_comp.comp (snd.comp fst) (fst.comp snd))
  have hs : Partrec₂ (fun p : α × List β => fun i : ℕ × Bool =>
      Part.map (fun c => i.2 && c) (f p.1 (p.2.getD i.1 default))) :=
    (cf.map (g := fun z c => z.2.2 && c)
      (.mk (Primrec.and.to_comp.comp (snd.comp (snd.comp fst)) snd))).to₂
  exact Partrec.nat_rec (f := fun p : α × List β => p.2.length)
    (h := fun p i => Part.map (fun c => i.2 && c) (f p.1 (p.2.getD i.1 default)))
    (Primrec.list_length.to_comp.comp snd) (g := fun _ => Part.some true)
    (Computable.const true) hs

omit [Primcodable α] [Primcodable β] in
theorem every_ok {f : α → β →. Bool} (a : α) (l : List β) (P : β → Prop)
    (h : ∀ x ∈ l, ∃ b ∈ f a x, b = true ↔ P x) :
    ∃ b ∈ every f (a,l), b = true ↔ ∀ x ∈ l,P x := by
  have step (n : ℕ) (hn : n ≤ l.length) :
      ∃ b ∈ scan f (a,l) n, b = true ↔ ∀ i < n, P (l.getD i default) := by
    induction n with
    | zero => exact ⟨true,Part.mem_some _,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb,eb⟩ := ih (by omega)
      have u : n < l.length := hn
      obtain ⟨c,hc,ec⟩ := h (l.getD n default) (by simp [List.getD,u])
      refine ⟨b && c,Part.mem_bind_iff.mpr ⟨b,hb,Part.mem_map (fun c => b && c) hc⟩,?_⟩
      rw [Bool.and_eq_true,eb,ec]
      exact ⟨fun p i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
        (p.1 i) (fun e => e.symm ▸ p.2),fun g => ⟨fun i hi => g i (by omega),g n (by omega)⟩⟩
  obtain ⟨b,hb,eb⟩ := step _ le_rfl
  refine ⟨b,hb,eb.trans ?_⟩
  constructor
  · intro all x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa [List.getD,hi] using all i hi
  exact fun all i hi => all _ (by simp [List.getD,hi])
end DomainTest


namespace DomainTest
open FieldSysCommon Computable
abbrev B := List A
abbrev C := P × P × List P
abbrev Input := A × B × C × A × A
def inside (t : Input) := evalZero t.1 t.2.2.1.1 t.2.2.2.1 t.2.2.2.2 &&
  !(evalZero t.1 t.2.2.1.2.1 t.2.2.2.1 t.2.2.2.2)
def test (ρ : A × B × A →. Bool) (φ : A × C × A × A →. B) (t : Input) :=
  bif inside t then (φ (t.1,t.2.2)).bind (fun w => every
    (fun p : A × B => fun x => ρ (p.1,p.2,x)) ((t.1,t.2.1),w))
  else Part.some false

set_option maxHeartbeats 380000 in
lemma insideC : Computable inside := by
  have c : Computable (fun t : Input => t.2.2.1) := fst.comp (snd.comp snd)
  have xy : Computable (fun t : Input => t.2.2.2) := snd.comp (snd.comp snd)
  have l : Computable (fun t : Input => t.1) := fst
  have p := evalZeroC.comp (l.pair ((fst.comp c).pair xy))
  have q := evalZeroC.comp (l.pair ((fst.comp (snd.comp c)).pair xy))
  exact Primrec.and.to_comp.comp p (Primrec.not.to_comp.comp q)

theorem testP {ρ : A × B × A →. Bool} {φ : A × C × A × A →. B}
    (hr : Partrec ρ) (hf : Partrec φ) : Partrec (test ρ φ) := by
  unfold test
  apply Partrec.cond insideC
  case hg => exact Computable.const false
  apply Partrec.bind
  · exact hf.comp (fst.pair (snd.comp snd))
  have ht : Partrec₂ (fun p : A × B => fun x => ρ (p.1,p.2,x)) :=
    (hr.comp (α := (A × B) × A) ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂
  have cs : Computable (fun t : Input × B => ((t.1.1,t.1.2.1),t.2)) :=
    ((fst.comp fst).pair (fst.comp (snd.comp fst))).pair snd
  exact ((everyP ht).comp cs).to₂
end DomainTest

theorem Conjectures.CenterManuscripts.IntegralChartMembership : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); let dom := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (L : Subalgebra ℤ K) => {u : K × K | u ∈ U a c ∧ ∀ x ∈ φ a c u, x ∈ L}; (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ x : A, ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ O a s)) → (∃ f : A × B × C × A × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ (c : C) (x y : A), ∃ b ∈ f (l,s,c,x,y), (b = true ↔ (val a x,val a y) ∈ dom a c (O a s)))) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal C ev U φ good dom h
  obtain ⟨ρ,cr,hr⟩ := h
  obtain ⟨φ',cf,hf⟩ := Conjectures.CenterManuscripts.FieldChartEvaluation
  refine ⟨DomainTest.test ρ φ',DomainTest.testP cr cf,?_⟩
  intro K _ _ a l hl s hs c x y
  let u := (val a x,val a y)
  have eq (p : P) : FieldSysCommon.evalZero l p x y = true ↔ u ∈ Z a p :=
    FieldSysCommon.evalZero_iff a hl.1 p x y
  have iffU : DomainTest.inside (l,s,c,x,y) = true ↔ u ∈ U a c := by
    simp only [DomainTest.inside,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,eq]
    rfl
  by_cases hu : DomainTest.inside (l,s,c,x,y) = true
  · obtain ⟨w,hw,ew⟩ := hf K a l hl c x y (iffU.mp hu)
    obtain ⟨b,hb,eb⟩ := DomainTest.every_ok
      (f := fun p : A × B => fun z => ρ (p.1,p.2,z)) (l,s) w
      (fun z => val a z ∈ O a s) (fun z _ => hr K a l hl s hs z)
    refine ⟨b,?_,?_⟩
    · rw [DomainTest.test,hu,Bool.cond_true]
      apply Part.mem_bind_iff.mpr
      exact ⟨w,hw,hb⟩
    change b = true ↔ u ∈ U a c ∧ ∀ z ∈ φ a c u, z ∈ O a s
    change w.map (val a) = φ a c u at ew
    rw [← ew,eb]
    simp [iffU.mp hu]
  have no : u ∉ U a c := mt iffU.mpr hu
  refine ⟨false,?_,?_⟩
  · rw [DomainTest.test,Bool.eq_false_iff.mpr hu]
    exact Part.mem_some _
  exact ⟨fun h => by contradiction,fun h => (no h.1).elim⟩
