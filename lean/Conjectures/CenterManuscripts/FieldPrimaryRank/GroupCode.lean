import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Setup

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
def minusPt (s : Input) (p : PtCode) := p.map fun xy => (xy.1,Ops.negY s xy.1 xy.2)
def subPt (s : Input) (p t : PtCode) := T.plus s p (minusPt s t)
def pointRow (p : PtCode) : Vec A :=
  ![(p.getD ([],[1])).1,(p.getD ([],[1])).2,bif p.isSome then [1] else []]

section
variable {s : X → Input} {gs : X → List A} {w : X → Word} {p t : X → PtCode}
lemma minusPtC (hs : Computable s) (hp : Computable p) :
    Computable fun x => minusPt (s x) (p x) :=
  option_map hp ((fst.comp snd).pair (Ops.negYC (hs.comp fst) (fst.comp snd) (snd.comp snd))).to₂

lemma plusC (hs : Computable s) (hp : Computable p) (ht : Computable t) :
    Computable fun x => T.plus (s x) (p x) (t x) :=
  T.plusC.comp (hs.pair (hp.pair ht))
lemma subPtC (hs : Computable s) (hp : Computable p) (ht : Computable t) :
    Computable fun x => subPt T (s x) (p x) (t x) :=
  plusC T hs hp (minusPtC hs ht)
lemma pointRowC (hp : Computable p) (i : Idx) :
    Computable fun x => pointRow (p x) i := by
  have h := option_getD hp (const ([],[1]))
  fin_cases i
  · exact fst.comp h
  · exact snd.comp h
  · exact Computable.cond (Primrec.option_isSome.to_comp.comp hp) (const _) (const _)

lemma fetchC {x : X → A} (hs : Computable s) (hg : Computable gs) (hw : Computable w)
    (hx : Computable x) : Computable fun u => fetch (s u) (gs u) (w u) (x u) :=
  atIC.comp hw (indexC (fst.comp hs) hg hx)
lemma eqC (hs : Computable s) (hp : Computable p) (ht : Computable t) :
    Computable fun x => eqPt (s x).1 (p x) (t x) :=
  eqPtC.comp ((fst.comp hs).pair (hp.pair ht))
end

section
variable {p t : PtCode} {P Q : Pts E H}
lemma dec_eq (h : Setup β E q s gs ps) (hp : Dec β p P) (ht : Dec β t Q) :
    eqPt s.1 p t = true ↔ P=Q := by
  rw [eqPt_iff β h.pres.1,show decodePt (val β) p = _ from hp,
    show decodePt (val β) t = _ from ht,coords_injective.eq_iff]
lemma dec_row (hp : Dec β p P) : val β ∘ pointRow p = row P := by
  cases p <;> cases P <;> simp [Dec,coords,decodePt] at hp
  · funext i;fin_cases i <;> simp [pointRow,row,val_single,val_nil]
  · obtain ⟨rfl,rfl⟩ := hp
    funext i;fin_cases i <;> simp [pointRow,row,val_single,val_nil]

lemma dec_acted {x : A} {σ : GalH K H} (hx : Key β x σ) (hp : Dec β p P) :
    Dec β (recode x p) (Action E σ P) := by
  cases p <;> cases P <;> simp [Dec,coords,decodePt] at hp
  · exact (congrArg coords (map_zero (Action E σ))).symm
  · obtain ⟨rfl,rfl⟩ := hp
    simp [Dec,recode,decodePt,coords,Action,embed,Affine.Point.map_some,transform hx]

variable (h : Setup β E q s gs ps)
include h

lemma dec_neg (hp : Dec β p P) : Dec β (minusPt s p) (-P) := by
  cases p <;> cases P <;> simp [Dec,coords,decodePt] at hp
  · exact (congrArg coords (neg_zero : -(0 : Pts E H) = 0)).symm
  · obtain ⟨rfl,rfl⟩ := hp
    have he := (Classical.choice ops).models β h.pres
    simp only [Dec,minusPt,decodePt,Option.map_some,Affine.Point.neg_some,coords,
      he.neg,h.curve_eq]

lemma dec_plus (hp : Dec β p P) (ht : Dec β t Q) : Dec β (T.plus s p t) (P+Q) := by
  have aux {F : Type} [Field F] [NumberField F] [inst : DecidableEq F] {a : F}
      (h : valid a s.1) {W : Affine F} (he : curve (val a) s = W) {X Y : W.Point}
      (hx : decodePt (val a) p = coords X) (hy : decodePt (val a) t = coords Y) :
      decodePt (val a) (T.plus s p t) = coords (X+Y) := by
    have hi : inst = Classical.typeDecidableEq F := Subsingleton.elim _ _
    subst inst
    exact (T.models a h).plus he hx hy
  exact aux h.pres h.curve_eq hp ht

lemma dec_mult (hp : Dec β p P) (n : ℕ) : Dec β (mult T s p n) (n • P) := by
  induction n with
  | zero => rw [zero_smul];rfl
  | succ n ih => rw [succ_nsmul];exact dec_plus T h ih hp

lemma dec_sub (hp : Dec β p P) (ht : Dec β t Q) : Dec β (subPt T s p t) (P-Q) := by
  rw [sub_eq_add_neg];exact dec_plus T h hp (dec_neg h ht)
end
end Code
end Witness
end
end PRank
