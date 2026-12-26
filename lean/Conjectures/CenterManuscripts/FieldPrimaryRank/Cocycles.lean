import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.GroupCode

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
def cycle (s : Input) (gs : List A) (w : Word) :=
  gs.all fun x => gs.all fun y => eqPt s.1 (fetch s gs w (subA x y))
    (T.plus s (fetch s gs w x) (recode x (fetch s gs w y)))

def same (s : Input) (gs : List A) (ps : List PtCode) (m : ℕ) (v w : Word) :=
  ps.any fun p => eqPt s.1 (mult T s p m) none &&
    gs.all fun x => eqPt s.1
      (subPt T s (mult T s (fetch s gs v x) 2) (mult T s (fetch s gs w x) 2))
      (subPt T s (recode x p) p)

section
variable {s : X → Input} {gs : X → List A} {ps : X → List PtCode} {m : X → ℕ} {v w : X → Word}
lemma cycleC (hs : Computable s) (hg : Computable gs) (hw : Computable w) :
    Computable fun a => cycle T (s a) (gs a) (w a) := by
  unfold cycle
  apply allC hg
  unfold Computable₂;dsimp only
  apply allC (hg.comp fst)
  unfold Computable₂;dsimp only
  have f := fst.comp (fst (α:=X × A) (β:=A))
  have x := snd.comp (fst (α:=X × A) (β:=A))
  have y := snd (α:=(X × A)) (β:=A)
  have k {u : (X × A) × A → A} (hu : Computable u) := fetchC (hs.comp f) (hg.comp f) (hw.comp f) hu
  exact eqC (hs.comp f) (k (subAC.comp x y)) (plusC T (hs.comp f) (k x) (recodeC.comp x (k y)))

lemma sameC (hs : Computable s) (hg : Computable gs) (hp : Computable ps) (hm : Computable m)
    (hv : Computable v) (hw : Computable w) :
    Computable fun a => same T (s a) (gs a) (ps a) (m a) (v a) (w a) := by
  unfold same
  apply anyC hp
  unfold Computable₂;dsimp only
  refine Primrec.and.to_comp.comp
    (eqC (hs.comp fst) (multC T (hs.comp fst) snd (hm.comp fst)) (const none)) ?_
  apply allC (hg.comp fst)
  unfold Computable₂;dsimp only
  have f := fst.comp (fst (α:=X × PtCode) (β:=A))
  have p := snd.comp (fst (α:=X × PtCode) (β:=A))
  have g := hs.comp f
  exact eqC g (subPtC T g
    (multC T g (fetchC g (hg.comp f) (hv.comp f) snd) (const 2))
    (multC T g (fetchC g (hg.comp f) (hw.comp f) snd) (const 2)))
    (subPtC T g (recodeC.comp snd p) p)
end

lemma cycle_spec (h : Setup β E q s gs ps) {w : Word} {c : Cand E H q} (hw : read β s gs w c) :
    cycle T s gs w = true ↔ coc E c := by
  unfold cycle coc
  apply h.keys.all;intro x σ hx
  apply h.keys.all;intro y τ hy
  have hk : Key β (subA x y) (σ*τ) := (transform hx y).trans (congrArg σ hy)
  exact dec_eq h (hw _ _ hk) (dec_plus T h (hw x σ hx) (dec_acted hx (hw y τ hy)))

lemma same_spec (h : Setup β E (2*m) s gs ps) {v w : Word} {a b : Cand E H (2*m)}
    (hv : read β s gs v a) (hw : read β s gs w b) :
    same T s gs ps m v w = true ↔ equiv E m a b := by
  unfold same equiv
  apply h.pts.any;intro p t ht
  rw [Bool.and_eq_true]
  refine and_congr (dec_eq h (dec_mult T h ht m) (show Dec β none (0 : Pts E H) from rfl)) ?_
  apply h.keys.all;intro x σ hx
  exact dec_eq h (dec_sub T h (dec_mult T h (hv _ _ hx) 2) (dec_mult T h (hw _ _ hx) 2))
    (dec_sub T h (dec_acted hx ht) ht)
end Code
end Witness
end
end PRank
