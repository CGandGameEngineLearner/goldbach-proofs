import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.ControlCore

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Faces.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Radix Mail
open scoped Classical

variable {c : Scale} (g : Data c) (f : Focus c)

def pinsHere₁ (x : g.Input f) (p : Slot f → g.Pocket f) (s : Slot f) :=
  g.pack₁ f (fun t => if t then p s else g.pocket f x false s)

def face₁ (v : g.Vertex) (x : g.Input f) (p : Slot f → g.Pocket f)
    (k : g.Charts f (book₁ f)) (y : g.Rolls f) (s : Slot f) : SignType :=
  signet g.market (g.order₁ f) (g.stamp₁ f) v (k v.1 s) (g.pinsHere₁ f x p s) (y s)

/-- Diagonal bits: for side t read local bridge endpoint
using metadata from row 0 or 1. Catalyst bits: slot-local index. -/
def pinsHere₂ (C : g.Color) (x : g.Input f)
    (k : g.Charts f (book₁ f)) (y : g.Rolls f) (s : Slot f) :
    Pins (g.order₂ f C).width :=
  weld (fun a => Bool → Bits ((g.order₂ f C).width a))
    (fun a t w => g.frag f (k (g.level g.first t) s) a.1 a.2 (y s (g.bridge a.1) t) w.val)
    (fun a => g.cat₂ f x s a.1 a.2)

/-- Select color for anchor corresponding to current row of slot.
Explicit let: circuit can compute signs for all colors. -/
def face₂ (v : g.Vertex) (x : g.Input f)
    (k : g.Charts f (book₁ f)) (h : g.Charts f (book₂ f))
    (y z : g.Rolls f) (s : Slot f) : SignType :=
  let signs (C : g.Color) :=
    signet g.market (g.order₂ f C) (g.stamp₂ f C) v (h v.1 s)
      (g.pinsHere₂ f C x k y s) (z s)
  signs (g.color f (k v.1 s))

variable (v : g.Vertex) (x : g.Input f) (π : Perm f)
variable (K : g.Book₁ f) (H : g.Book₂ f) (Y Z : g.Rolls f)

private lemma pocket_here (i : Slot f) (t : Bool) :
    let s := g.place f (g.step f π K) (g.level g.first t) i
    (if t then (g.pockets f x K (g.passport f K H π)) s else g.pocket f x false s) =
      g.pocket f x t (bif t then π i else i) := by
  cases t
  · simp [place, Base.level, Base.first]
  · simp [place, Base.level, Base.first, pockets_at]

private lemma pins₁_here (i) (a : Demand₁ c.k) (t : Bool) :
    g.pinsHere₁ f x (g.pockets f x K (g.passport f K H π)) (g.place f (g.step f π K) ((g.order₁ f).edge a t).1 i) a t =
    g.pins₁ f x π i a t := by
  cases a with
  | inl u => exact congrArg Prod.fst (pocket_here g f x π K H i t)
  | inr a =>
    exact congrArg (fun z : g.Pocket f => z.2 a.2 t) (pocket_here g f x π K H i a.1)

lemma face₁_place (i) :
    g.face₁ f v x (g.pockets f x K (g.passport f K H π)) (g.chart f (g.step f π K) K) (g.paint f (g.step f π K) Y) (g.place f (g.step f π K) v.1 i) =
      signet g.market (g.order₁ f) (g.stamp₁ f) v (K i) (g.pins₁ f x π i) (Y i) := by
  rw [face₁, chart_place]
  apply signet_local
  · rintro a t rfl; exact pins₁_here ..
  · rintro a t rfl; exact g.paint_at _ _ _ _ _ _ _ rfl

private lemma pins₂_here (i) (a : g.Demand₂) (t : Bool) :
    g.pinsHere₂ f (g.color f (K i)) x (g.chart f (g.step f π K) K) (g.paint f (g.step f π K) Y)
        (g.place f (g.step f π K) ((g.order₂ f (g.color f (K i))).edge a t).1 i) a t =
      g.pins₂ f x π K Y i a t := by
  rcases a with ⟨a, j⟩ | ⟨j, a⟩
  · let s := ((g.step f π K) ^ j.val) i
    have place_eq : g.place f (g.step f π K) (g.level j t) i = g.place f (g.step f π K) (g.level g.first t) s := by
      have e : (g.level j t).val = (g.level g.first t).val + j.val := by
        cases t <;> simp [Base.level, Base.first, add_comm]
      unfold place
      rw [e, pow_add]
      rfl
    funext w
    change g.frag f
        (g.chart f (g.step f π K) K (g.level g.first t) (g.place f (g.step f π K) (g.level j t) i))
        a j
        (g.paint f (g.step f π K) Y (g.place f (g.step f π K) (g.level j t) i) (g.bridge a) t) w.val =
      g.frag f (K s) a j (Y s (g.bridge a) t) w.val
    rw [place_eq, chart_place, g.paint_at f (g.step f π K) Y s _ _ (g.level g.first t) rfl]
  · rfl

lemma face₂_place (i) :
    g.face₂ f v x (g.chart f (g.step f π K) K) (g.chart f (g.step f π K) H) (g.paint f (g.step f π K) Y)
      (g.paint f (g.step f π K) Z) (g.place f (g.step f π K) v.1 i) =
    signet g.market (g.order₂ f (g.color f (K i))) (g.stamp₂ f (g.color f (K i))) v (H i)
      (g.pins₂ f x π K Y i) (Z i) := by
  simp only [face₂]
  rw [chart_place, chart_place]
  apply signet_local
  · rintro a t rfl; exact pins₂_here ..
  · rintro a t rfl; exact g.paint_at _ _ _ _ _ _ _ rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end
