import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCommon

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
variable {W : ℕ → Prop} (S : Setup W)

abbrev Input := ℕ × ℕ × Tests
abbrev Answer := List ℤ ⊕ (ℤ × ℤ)

/-- A decision procedure on each fibre and eventual periodicity on each side. -/
structure Periodic where
  fiber : Input → ℤ → Bool
  cut : Input → ℕ
  step : Input → ℕ
  pf : Primrec₂ fiber
  pc : Primrec cut
  ps : Primrec step
  step_pos : ∀ x, 0 < step x
  move : ∀ (x : Input), 2 ≤ x.2.1 → ∀ (neg : Bool) (t z : ℕ),
    cut x ≤ t → cut x ≤ z → (t:ℤ) ≡ z [ZMOD step x] →
    fiber x (signed neg t) = true → fiber x (signed neg z) = true

namespace Periodic
variable (P : Periodic)
def candidates (x : Input) :=
  let l := List.range (P.cut x + P.step x)
  l.map (fun (i : ℕ) => signed false i) ++ l.map (fun (i : ℕ) => signed true i)
def select (p : ℤ → Prop) [DecidablePred p] (l : List ℤ) :=
  l.foldr (fun i a => if p i then i::a else a) []
def samples (x : Input) := select (fun i => P.fiber x i = true) (P.candidates x)
def large (x : Input) := select (fun i => P.cut x ≤ i.natAbs) (P.samples x)
def stride (x : Input) (i : ℤ) := if 0 < i.toNat then (P.step x:ℤ) else -(P.step x:ℤ)
def answer (x : Input) : Answer :=
  if P.large x = [] then .inl (P.samples x) else
    .inr ((P.large x).headI, P.stride x (P.large x).headI)
def decision (x : Input) := if P.samples x = [] then false else true

section PR
open Primrec SFB.PR
lemma pr_candidates : Primrec P.candidates := by
  have hl := list_range.comp (add P.pc P.ps)
  have h (n : Bool) : Primrec fun x => (List.range (P.cut x + P.step x)).map
      (fun (i : ℕ) => signed n i) :=
    list_map (g:=fun _ (i : ℕ) => signed n i) hl (to₂ (pr_signed (const n) (cast snd)))
  exact list_append.comp (h false) (h true)
lemma pr_select {α : Type} [Primcodable α] {p : α → ℤ → Prop} [∀ x, DecidablePred (p x)]
    {l : α → List ℤ} (hl : Primrec l) (hp : PrimrecPred fun r : α × ℤ => p r.1 r.2) :
    Primrec fun x => select (p x) (l x) :=
  list_foldr (h:=fun x r => if p x r.1 then r.1 :: r.2 else r.2)
    hl (const []) (to₂ (Primrec.ite (hp.comp (pair fst (fst.comp snd)))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)))

lemma pr_samples : Primrec P.samples :=
  pr_select (p:=fun x i => P.fiber x i = true) P.pr_candidates
    (Primrec.eq.comp (P.pf.comp fst snd) (const true))

lemma pr_large : Primrec P.large :=
  pr_select (p:=fun x i => P.cut x ≤ i.natAbs) P.pr_samples
    (nat_le.comp (P.pc.comp fst) (SFB.PR.abs snd))

lemma pr_answer : Primrec P.answer := by
  have hh := list_headI.comp P.pr_large
  have h : Primrec fun x => -(P.step x:ℤ) := by simpa using SFB.PR.sub (const (0:ℤ)) (cast P.ps)
  have hd : Primrec fun x => P.stride x (P.large x).headI :=
    Primrec.ite (nat_lt.comp (const 0) (pos hh)) (cast P.ps) h
  exact Primrec.ite (Primrec.eq.comp P.pr_large (const [])) (Primrec.sumInl.comp P.pr_samples)
    (Primrec.sumInr.comp (pair hh hd))
lemma pr_decision : Primrec P.decision :=
  Primrec.ite (Primrec.eq.comp P.pr_samples (const [])) (const false) (const true)
end PR

lemma mem_select {p : ℤ → Prop} [DecidablePred p] {l : List ℤ} {i : ℤ} :
    i ∈ select p l ↔ i ∈ l ∧ p i := by
  unfold select
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons]
    by_cases h : p j
    · simp only [ite_eq_left h,List.mem_cons,ih]
      by_cases h' : i = j
      · simp [h',h]
      simp [h']
    simp only [ite_eq_right h,List.mem_cons,ih]
    by_cases h' : i = j
    · simp [h',h]
    simp [h']

lemma signed_natAbs (neg : Bool) (t : ℕ) : (signed neg t).natAbs = t := by
  cases neg <;> simp [signed]
lemma mem_candidates (x : Input) (i : ℤ) : i ∈ P.candidates x ↔ i.natAbs < P.cut x + P.step x := by
  simp only [candidates,List.mem_append,List.mem_map,List.mem_range,signed,Bool.false_eq_true,
    ite_false,ite_true]
  constructor
  · rintro (⟨n,hn,rfl⟩|⟨n,hn,rfl⟩) <;> simpa
  intro h
  by_cases hi : 0 < i
  · exact .inl ⟨i.natAbs,h,by omega⟩
  exact .inr ⟨i.natAbs,h,by omega⟩
lemma mem_samples (x : Input) (i : ℤ) :
    i ∈ P.samples x ↔ i.natAbs < P.cut x + P.step x ∧ P.fiber x i = true := by
  rw [samples,mem_select,mem_candidates]
lemma mem_large (x : Input) (i : ℤ) :
    i ∈ P.large x ↔ (i.natAbs < P.cut x + P.step x ∧ P.fiber x i = true) ∧ P.cut x ≤ i.natAbs := by
  rw [large,mem_select,mem_samples]

end Periodic

end
end SFD
