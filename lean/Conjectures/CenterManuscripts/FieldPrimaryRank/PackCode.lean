import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.TrialCode

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X : Type} [Primcodable X]

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
variable {H : IntermediateField K (L K)} [NumberField H] {β : H}
variable {s : Input} {q m : ℕ} {gs : List A} {ps : List PtCode}

variable (T : Ops)
def group (s : Input) (gs : List A) (ps : List PtCode) (m N r : ℕ) (l : List A)
    (ws : List Word) :=
  (List.range N).all (fun i => cycle T s gs (atI ws i) && testAll T s gs ps r l (atI ws i)) &&
   (List.range N).all fun i => (List.range N).all fun j =>
     !decide (i<j) || !(same T s gs ps m (atI ws i) (atI ws j))
def pack (s : Input) (gs : List A) (ps : List PtCode) (m N r : ℕ) (l : List A) :=
  (arrays (arrays ps gs.length) N).any (group T s gs ps m N r l)

section
variable {s : X → Input} {gs l : X → List A} {ps : X → List PtCode} {r m N : X → ℕ}
lemma groupC {ws : X → List Word} (hs : Computable s) (hg : Computable gs) (hp : Computable ps)
    (hm : Computable m) (hn : Computable N) (hr : Computable r)
    (hl : Computable l) (hw : Computable ws) :
    Computable fun x => group T (s x) (gs x) (ps x) (m x) (N x) (r x) (l x) (ws x) := by
  have f := fst (α:=X) (β:=ℕ)
  have g := fst (α:=X × ℕ) (β:=ℕ)
  have c := f.comp g
  have n := snd (α:=X) (β:=ℕ)
  have w := atIC.comp (hw.comp f) n
  have a := cycleC T (hs.comp f) (hg.comp f) w
  have b := testAllC T (hs.comp f) (hg.comp f) (hp.comp f) (hr.comp f) (hl.comp f) w
  have t := Primrec.list_range.to_comp.comp hn
  have left := allC t (Primrec.and.to_comp.comp a b).to₂
  have d := sameC T (hs.comp c) (hg.comp c) (hp.comp c) (hm.comp c)
    (w.comp g) (atIC.comp (hw.comp c) snd)
  have k := Primrec.nat_lt.decide.to_comp.comp (n.comp g) snd
  have u := allC (t.comp f) (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp k)
    (Primrec.not.to_comp.comp d)).to₂
  exact Primrec.and.to_comp.comp left (allC t u.to₂)

lemma packC (hs : Computable s) (hg : Computable gs) (hp : Computable ps)
    (hm : Computable m) (hn : Computable N) (hr : Computable r) (hl : Computable l) :
    Computable fun x => pack T (s x) (gs x) (ps x) (m x) (N x) (r x) (l x) := by
  have f := fst (α:=X) (β:=List Word)
  have a := groupC T (hs.comp f) (hg.comp f) (hp.comp f) (hm.comp f)
    (hn.comp f) (hr.comp f) (hl.comp f) snd
  exact anyC (arraysC.comp (arraysC.comp hp (list_length.comp hg)) hn) a.to₂
end

lemma allFin (n : ℕ) (b : ℕ → Bool) : (List.range n).all b = true ↔ ∀ i : Fin n, b i = true := by
  simp [List.all_eq_true,Fin.forall_iff]
lemma pack_spec {N r : ℕ} {l : List A} (h : Setup β E (2*m) s gs ps) :
    pack T s gs ps m N r l = true ↔ Pack E H m N r (box β l) := by
  unfold pack Pack
  apply ((words h).arrays N).any
  intro ws c hc
  unfold group
  rw [Bool.and_eq_true,allFin,allFin]
  apply and_congr
  · apply forall_congr';intro i
    rw [Bool.and_eq_true,cycle_spec T h (hc i),testAll_spec T h (hc i)]
  apply forall_congr';intro i;rw [allFin]
  apply forall_congr';intro j
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    decide_eq_true_eq,same_spec T h (hc i) (hc j),Fin.lt_def,imp_iff_not_or]
end Code
end Witness
end
end PRank
