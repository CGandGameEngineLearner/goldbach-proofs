import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.FacesCore
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Coeff
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.ScoreGates

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Machine.lean
   Uses the verified pairing construction and the local circuit interface. -/

noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Scale Mail
open scoped Classical
variable {c : Scale} (g : Data c) (f : Focus c)

abbrev Part := Finish f.b f.w (Relay c)
abbrev End := Finish f.b f.w (Fin (slots c))

section Stage
variable {b : ℕ}

/-- Sign includes legality, face factors and move tests. Relay calls for links. -/
def stage (u : LinkTags f) (k : g.Charts f b)
    (y : g.Rolls f) (legal : Prop)
    (face : g.Vertex → Slot f → SignType) (r : Receipts f) : Part f :=
  (check legal * (∏ v, ∏ s, face v s) * check (g.movesOK f k y),
   g.relay f u k y r)

end Stage

/-- Enforce score-test auth and put backbone call q first. -/
def dock (auth : Prop) (q : Query f.b f.w)
    (o i : Part f) : End f :=
  (check auth * (o.1 * i.1),
   widen (concat (fun _ : Unit => q) (concat o.2 i.2)))

abbrev Witness := g.Passport f × Receipts f × Receipts f

abbrev Guess :=
  g.Book₁ f × g.Book₂ f × g.Rolls f × g.Rolls f × g.Witness f

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
def drive (s : BoxScore f) (x : g.Input f) (K : g.Book₁ f) (H : g.Book₂ f)
    (y z : g.Rolls f) (w : g.Witness f) : End f :=
  let q := g.backbone f x K H w.1
  let d := g.hist f K H w.1
  let k := g.firstKey f d
  let h := g.secondKey f d
  let u := g.addr f d
  let ps := g.pockets f x K w.1
  let o := g.stage f u k y (g.Valid₁ f K)
    (fun v i => g.face₁ f v x ps k y i) w.2.1
  let i := g.stage f u h z (g.Valid₂ f K H)
    (fun v j => g.face₂ f v x k h y z j) w.2.2
  dock f (s = g.score f K H) q o i

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
def run : BoxScore f × g.Input f × g.Guess f → End f :=
  fun p =>
    let t := p.2.2
    g.drive f p.1 p.2.1 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

open scoped Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

scoped instance readyKey {A : Type} [Finite A] {w b : ℕ} : Ready (Key A w b) :=
  readyEquiv (keyEquiv A w b)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
lemma ready_guess : Ready (g.Guess f) := by
  let : Ready (g.Book₁ f) := by unfold Book₁; infer_instance
  let : Ready (g.Book₂ f) := by unfold Book₂; infer_instance
  let : Ready (g.Rolls f) := by unfold Rolls Board Stack; infer_instance
  let : Ready (g.Passport f) := by unfold Passport Info; infer_instance
  let : Ready (Receipts f) := by unfold Receipts Map; infer_instance
  let : Ready (g.Witness f) := by unfold Witness; infer_instance
  unfold Guess
  infer_instance

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
