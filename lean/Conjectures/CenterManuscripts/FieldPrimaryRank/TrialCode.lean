import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Cocycles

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
def testPair (s : Input) (r : ℕ) (l : List A) (U : Rows A) (x : A) (p t : PtCode) :=
  matrices l fun Z => frame T s r Z && (bridge T s r U (pointRow t) Z &&
    bridge T s r Z (pointRow (subPt T s p t)) (move (subA x) U))

def testAll (s : Input) (gs : List A) (ps : List PtCode) (r : ℕ) (l : List A) (w : Word) :=
  matrices l fun U => frame T s r U && gs.all fun x =>
    ps.all fun t => testPair T s r l U x (fetch s gs w x) t

section
variable {s : X → Input} {gs l : X → List A} {ps : X → List PtCode} {r : X → ℕ} {w : X → Word}
set_option maxHeartbeats 400000 in
lemma testPairC {u : X → Rows A} {x : X → A} {p t : X → PtCode}
    (hs : Computable s) (hr : Computable r) (hl : Computable l)
    (hu : ∀ i j, Computable fun a => u a i j) (hx : Computable x)
    (hp : Computable p) (ht : Computable t) :
    Computable fun a => testPair T (s a) (r a) (l a) (u a) (x a) (p a) (t a) := by
  refine matricesC (b:=fun a Z => frame T (s a) (r a) Z &&
    (bridge T (s a) (r a) (u a) (pointRow (t a)) Z &&
    bridge T (s a) (r a) Z (pointRow (subPt T (s a) (p a) (t a))) (move (subA (x a)) (u a)))) hl ?_
  have f := fst (α:=X) (β:=List A)
  have z := snd (α:=X) (β:=List A)
  have hf := hs.comp (g:=Prod.fst) f
  have hg := hr.comp (g:=Prod.fst) f
  have hz := matrixC z
  have a := frameC T hf hg (U:=fun a => matrix a.2) hz
  have b := bridgeC T hf hg (U:=fun a => u a.1) (w:=fun a => pointRow (t a.1))
    (Z:=fun a => matrix a.2) (fun i j => (hu i j).comp (g:=Prod.fst) f) (pointRowC (ht.comp (g:=Prod.fst) f)) hz
  have c := bridgeC T hf hg (U:=fun a => matrix a.2)
    (w:=fun a => pointRow (subPt T (s a.1) (p a.1) (t a.1)))
    (Z:=fun a => move (subA (x a.1)) (u a.1)) hz
    (pointRowC (subPtC T hf (hp.comp (g:=Prod.fst) f) (ht.comp (g:=Prod.fst) f)))
    (fun i j => subAC.comp (hx.comp (g:=Prod.fst) f) ((hu i j).comp (g:=Prod.fst) f))
  exact Primrec.and.to_comp.comp a (Primrec.and.to_comp.comp b c)

def localTest (s : Input) (gs : List A) (ps : List PtCode) (r : ℕ) (l : List A) (w : Word)
    (U : Rows A) := gs.all fun x => ps.all fun t =>
      testPair T s r l U x (fetch s gs w x) t

lemma localTestC {u : X → Rows A} (hs : Computable s) (hg : Computable gs) (hp : Computable ps)
    (hr : Computable r) (hl : Computable l) (hw : Computable w)
    (hu : ∀ i j, Computable fun a => u a i j) :
    Computable fun a => localTest T (s a) (gs a) (ps a) (r a) (l a) (w a) (u a) := by
  have g := fst (α:=X) (β:=A)
  have f := fst (α:=X × A) (β:=PtCode)
  have root := g.comp f
  have x := snd.comp f
  have k := hs.comp root
  have ht := snd (α:=X × A) (β:=PtCode)
  have hfetch := fetchC k (hg.comp root) (hw.comp root) x
  have hm : ∀ i j, Computable fun a : (X × A) × PtCode => u a.1.1 i j :=
    fun i j => (hu i j).comp (g:=fun a : (X × A) × PtCode => a.1.1) root
  have hb := testPairC T k (hr.comp root) (hl.comp root) (u:=fun a => u a.1.1)
    hm x hfetch ht
  have hc := allC (hp.comp g) hb.to₂
  exact allC hg hc.to₂

lemma testAllC (hs : Computable s) (hg : Computable gs) (hp : Computable ps)
    (hr : Computable r) (hl : Computable l) (hw : Computable w) :
    Computable fun a => testAll T (s a) (gs a) (ps a) (r a) (l a) (w a) := by
  have g := fst (α:=X) (β:=List A)
  have z := snd (α:=X) (β:=List A)
  have hz := matrixC z
  have ha := frameC T (hs.comp g) (hr.comp g) (U:=fun a => matrix a.2) hz
  have hb := localTestC T (hs.comp g) (hg.comp g) (hp.comp g) (hr.comp g)
    (hl.comp g) (hw.comp g) (u:=fun a => matrix a.2) hz
  have hc := Primrec.and.to_comp.comp ha hb
  exact matricesC (b:=fun a U => frame T (s a) (r a) U &&
     localTest T (s a) (gs a) (ps a) (r a) (l a) (w a) U) hl hc
end

lemma testAll_spec (h : Setup β E q s gs ps) {w : Word} {c : Cand E H q}
    (hw : read β s gs w c) (r : ℕ) (l : List A) :
    testAll T s gs ps r l w = true ↔ trial E c r (box β l) := by
  unfold testAll trial
  apply matrices_spec
  intro U
  rw [Bool.and_eq_true,frame_spec T β h.pres,h.curve_eq]
  apply and_congr_right
  intro _
  apply h.keys.all;intro x σ hx
  apply h.pts.all;intro t P ht
  unfold testPair
  apply matrices_spec
  intro Z
  have he : move (val β) (move (subA x) U) = move σ (move (val β) U) :=
    funext fun i => funext fun j => transform hx _
  rw [Bool.and_eq_true,Bool.and_eq_true,frame_spec T β h.pres,bridge_spec T β h.pres,
    bridge_spec T β h.pres,h.curve_eq,dec_row ht,dec_row (dec_sub T h (hw x σ hx) ht),he]
end Code
end Witness
end
end PRank
