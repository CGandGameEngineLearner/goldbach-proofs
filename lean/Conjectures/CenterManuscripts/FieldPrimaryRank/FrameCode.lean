import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.PolyCode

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

def symbols (s : Input) (v w z : Vec A) : Addr → A :=
  Sum.elim ![s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2] (fun a => ![v,w,z] a.1 a.2)

def blank : Vec A := fun _ => []
variable (T : Ops)
def frame (s : Input) (r : ℕ) (U : Rows A) :=
  check T s.1 r traceP (symbols s (fun i => U i i) blank blank) &&
    every (fun i => check T s.1 r curveP (symbols s (U i) blank blank))

def bridge (s : Input) (r : ℕ) (U : Rows A) (w : Vec A) (Z : Rows A) :=
  every fun i => every fun j => every fun k => every fun l =>
    check T s.1 r (minor k l) (symbols s (U i) w (Z j))

variable {s : X → Input} {r : X → ℕ} {v w z : X → Vec A} {U Z : X → Rows A}

lemma symbolsC (hs : Computable s) (hv : ∀ i, Computable fun x => v x i)
    (hw : ∀ i, Computable fun x => w x i) (hz : ∀ i, Computable fun x => z x i) :
    ∀ i, Computable (fun x => symbols (s x) (v x) (w x) (z x) i) := by
  rintro (i|⟨k,i⟩)
  · fin_cases i
    · exact fst.comp (snd.comp hs)
    · exact fst.comp (snd.comp (snd.comp hs))
    · exact fst.comp (snd.comp (snd.comp (snd.comp hs)))
    · exact fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))
    · exact snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))
  fin_cases k
  · exact hv i
  · exact hw i
  · exact hz i

lemma frameC (hs : Computable s) (hr : Computable r)
    (hu : ∀ i j, Computable fun x => U x i j) :
    Computable fun x => frame T (s x) (r x) (U x) := by
  have hb (i) : Computable fun _ : X => blank i := const _
  have ha := symbolsC hs (v:=fun x i => U x i i) (w:=fun _ => blank) (z:=fun _ => blank)
    (fun i => hu i i) hb hb
  have hd i := symbolsC hs (v:=fun x => U x i) (w:=fun _ => blank) (z:=fun _ => blank)
    (hu i) hb hb
  unfold frame
  refine Primrec.and.to_comp.comp (checkC T (fst.comp hs) hr _ ha) ?_
  apply everyC
  exact fun i => checkC T (fst.comp hs) hr _ (hd i)

lemma bridgeC (hs : Computable s) (hr : Computable r)
    (hu : ∀ i j, Computable fun x => U x i j) (hw : ∀ i, Computable fun x => w x i)
    (hz : ∀ i j, Computable fun x => Z x i j) :
    Computable fun x => bridge T (s x) (r x) (U x) (w x) (Z x) := by
  unfold bridge
  apply everyC;intro i;apply everyC;intro j;apply everyC;intro k;apply everyC;intro l
  exact checkC T (fst.comp hs) hr (minor k l)
    (symbolsC hs (v:=fun x => U x i) (w:=w) (z:=fun x => Z x j) (hu i) hw (hz j))

variable {F : Type} [Field F] [NumberField F] (a : F)
lemma decoded (s : Input) (v w z : Vec A) :
    val a ∘ symbols s v w z =
      bundle (curve (val a) s) (val a ∘ v) (val a ∘ w) (val a ∘ z) := by
  funext k
  rcases k with i|⟨i,j⟩ <;> fin_cases i <;> rfl

lemma frame_spec {s : Input} (h : valid a s.1) (r : ℕ) (U : Rows A) :
    frame T s r U = true ↔ Frame (probe r) (curve (val a) s) (move (val a) U) := by
  have he : val a ∘ blank = 0 := funext fun i => val_nil _
  simp only [frame,Bool.and_eq_true,every_iff,check_spec T a h,decoded,he,Frame];rfl

lemma bridge_spec {s : Input} (h : valid a s.1) (r : ℕ) (U : Rows A) (w : Vec A) (Z : Rows A) :
    bridge T s r U w Z = true ↔
    Bridge (probe r) (curve (val a) s) (move (val a) U) (val a ∘ w) (move (val a) Z) := by
  simp only [bridge,every_iff,check_spec T a h,decoded,Bridge];rfl
end Code
end Witness
end
end PRank
