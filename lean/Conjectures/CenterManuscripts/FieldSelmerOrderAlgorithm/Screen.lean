import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Semi

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable Build Witness.Code
open IntegralOrbit (Place)
namespace Judge

def screen (T : Ops) (s : Input) (gs : List A) (m : ℕ) (w : Word) :=
  cycle T s gs w && gs.all fun x => eqPt s.1 (mult T s (fetch s gs w x) m) none

lemma screenC (T : Ops) {X : Type} [Primcodable X] {s : X → Input} {gs : X → List A}
    {m : X → ℕ} {w : X → Word} (hs : Computable s) (hg : Computable gs)
    (hm : Computable m) (hw : Computable w) :
    Computable fun a => screen T (s a) (gs a) (m a) (w a) := by
  unfold screen
  apply Primrec.and.to_comp.comp (cycleC T hs hg hw)
  apply allC hg
  unfold Computable₂;dsimp only
  have t := hs.comp (fst (α:=X) (β:=A))
  exact eqC t (multC T t (fetchC t (hg.comp fst) (hw.comp fst) snd) (hm.comp fst)) (const none)
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}

lemma screen_iff (T : Ops) {s : Input} {gs : List A} {ps : List PtCode} {w : Word}
    {c : Cand E H q} (h : Setup β E q s gs ps) (hw : read β s gs w c) :
    screen T s gs m w = true ↔ coc E c ∧ ∀ σ, m • (c σ).val = 0 := by
  rw [screen,Bool.and_eq_true,cycle_spec T h hw]
  apply and_congr_right;intro _
  apply h.keys.all
  intro x σ hx
  exact dec_eq h (dec_mult T h (hw _ _ hx) m) (show Dec β none (0 : Pts E H) from rfl)

abbrev Request := SelOrder.Data × Word × Bool

def stage (x : Request) := translate x.1.2.2.h x.1.2.2.a0 x.1.1
def keys (x : Request) := autos x.1.2.2
def points (x : Request) := x.1.2.2.points
def level (x : Request) := x.1.2.1
def word (x : Request) := x.2.1

lemma stageC : Computable stage := by
  have t := snd.comp (snd.comp (fst (α:=SelOrder.Data) (β:=Word × Bool)))
  exact translateC (fst.comp t) (fst.comp (snd.comp t)) (fst.comp fst)
lemma keysC : Computable keys := autosC.comp (snd.comp (snd.comp fst))
lemma pointsC : Computable points := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
lemma levelC : Computable level := fst.comp (snd.comp fst)
lemma wordC : Computable word := fst.comp snd
end Judge

end
end SelOrder
