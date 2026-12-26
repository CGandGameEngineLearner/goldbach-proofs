import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CountList
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CountSel

namespace SelOrder.Count
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open FieldSysCommon Computable PRank.Build

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
    {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
    {β : H} {m : ℕ}

open Code
variable (T : Ops)

def sameWord (s : Input) (gs : List A) (ps : List PtCode) (m : ℕ) (v w : Word) :=
  ps.any fun p => eqPt s.1 (mult T s p m) none &&
    gs.all fun x => eqPt s.1
      (subPt T s (fetch s gs v x) (fetch s gs w x))
      (subPt T s (recode x p) p)

lemma sameWordC {X : Type} [Primcodable X] {s : X → Input} {gs : X → List A}
    {ps : X → List PtCode} {m : X → ℕ} {v w : X → Word}
    (hs : Computable s) (hg : Computable gs) (hp : Computable ps) (hm : Computable m)
    (hv : Computable v) (hw : Computable w) :
    Computable fun a => sameWord T (s a) (gs a) (ps a) (m a) (v a) (w a) := by
  unfold sameWord
  apply anyC hp
  unfold Computable₂;dsimp only
  refine Primrec.and.to_comp.comp
    (eqC (hs.comp fst) (multC T (hs.comp fst) snd (hm.comp fst)) (const none)) ?_
  apply allC (hg.comp fst)
  unfold Computable₂;dsimp only
  have f := fst.comp (fst (α:=X × PtCode) (β:=A))
  have p := snd.comp (fst (α:=X × PtCode) (β:=A))
  have g := hs.comp f
  exact eqC g (subPtC T g (fetchC g (hg.comp f) (hv.comp f) snd)
    (fetchC g (hg.comp f) (hw.comp f) snd)) (subPtC T g (recodeC.comp snd p) p)

lemma sameWord_spec {s : Input} {gs : List A} {ps : List PtCode}
    (h : Setup β E (4*m) s gs ps) {v w : Word} {a b : Cand E H (4*m)}
    (hv : read β s gs v a) (hw : read β s gs w b) :
    sameWord T s gs ps m v w = true ↔ sameClass a b := by
  unfold sameWord sameClass
  apply h.pts.any;intro p t ht
  rw [Bool.and_eq_true]
  refine and_congr (dec_eq h (dec_mult T h ht m) (show Dec β none (0 : Pts E H) from rfl)) ?_
  apply h.keys.all;intro x σ hx
  exact dec_eq h (dec_sub T h (hv _ _ hx) (hw _ _ hx)) (dec_sub T h (dec_acted hx ht) ht)

theorem count : CountSpec := by
  intro X _ s m gs ps ok hs hm hg hp ho
  obtain ⟨T⟩ := ops
  let l (x : X) := listYes (arrays (ps x) (gs x).length) (ok x)
  have hl : Computable l := filterC (arraysC.comp hp (list_length.comp hg)) ho
  let f (x : X) := sameWord T (s x) (gs x) (ps x) (m x)
  refine ⟨fun x => classes (f x) (l x),classesC (f:=f) hl ?_,?_⟩
  · intro Z _ x a b hx ha hb
    exact sameWordC T (hs.comp hx) (hg.comp hx) (hp.comp hx) (hm.comp hx) ha hb
  intro x K _ _ E _ M H _ _ _ β _ d h he
  let R (w : Word) (y : Sel E (m x)) : Prop :=
    ∃ c : Cand E H (4*m x), read β (s x) (gs x) w c ∧
      ∃ hc : Eligible E (m x) c, asSel hc = y
  apply classes_card (R:=R)
  · constructor
    · intro w hw
      obtain ⟨hw,hyes⟩ := List.mem_filter.mp hw
      obtain ⟨c,hc⟩ := (words h).1 w hw
      have hy := (he w hw c hc).mp hyes
      exact ⟨asSel hy,c,hc,hy,rfl⟩
    intro y
    obtain ⟨c,hc,hy⟩ := represent d y
    obtain ⟨w,hw,hr⟩ := (words h).2 c
    exact ⟨w,List.mem_filter.mpr ⟨hw,(he w hw c hr).mpr hc⟩,c,hr,hc,hy⟩
  rintro v _ w _ _ _ ⟨a,hv,ha,rfl⟩ ⟨b,hw,hb,rfl⟩
  exact (sameWord_spec T h hv hw).trans (sameClass_iff d ha hb)

end
end SelOrder.Count

