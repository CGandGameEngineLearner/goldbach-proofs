import Conjectures.TriangleLogSaving.Gj08.Control
import Conjectures.TriangleLogSaving.Gj08.EntriesV
import Conjectures.TriangleLogSaving.Gj08.CardV
import Conjectures.TriangleLogSaving.Gj08.CardE
import Conjectures.TriangleLogSaving.Gj08.Inside
import Conjectures.TriangleLogSaving.Gj08.Short
import Conjectures.TriangleLogSaving.Gj08.Ties
import Conjectures.TriangleLogSaving.Gj08.Space

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

private lemma ofW {v w : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hw : w = v.filter p) (hp : ∀ x, p x ↔ ∃ y ∈ v, y % 1048576 = x % 1048576 ∧ rad y < rad x)
    {x : ℕ} (h : x ∈ w) : x ∈ v ∧ ∃ y ∈ v, y % 1048576 = x % 1048576 ∧ rad y < rad x := by
  rwa [hw,mem_filter,hp] at h
private lemma ofF {w f : Finset ℕ} (hf : f = w.image distAt) {d : ℕ} (hd : d ∈ f) :
    ∃ x ∈ w, distAt x = d := by rwa [hf,mem_image] at hd
private lemma addF {w f : Finset ℕ} (hf : f = w.image distAt) {x : ℕ} (h : x ∈ w) :
    distAt x ∈ f := by rw [hf]; exact mem_image_of_mem _ h

private def certify (v w f : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hw : w = v.filter p)
    (hp : ∀ x, p x ↔ ∃ y ∈ v, y % 1048576 = x % 1048576 ∧ rad y < rad x)
    (hf : f = w.image distAt)
    (pts : List ℕ)
    (hl : ∀ x, x ∈ v ↔ x ∈ pts)
    (hi : pts.all (fun x => decide (8001000 ≤ x ∧ x < 15999900)) = true)
    (hs : unique ((pts.filter fun x => decide (rad x < 6098602)).map fun x => x % 1048576) = true)
    (ha : unique ((pts.filter fun x => decide (skip x = 0)).map rad) = true)
    (hc : [15708537,14670873,15760333,14571951].all (fun x => pts.all fun y =>
       decide (rad y < rad x - 18 ∨ rad x ≤ rad y)) = true) : Geometry v w f :=
  ⟨ofW hw hp,ofF hf,addF hf,pts,hl,hi,hs,ha,hc⟩

def checked : Geometry V W F :=
  certify V W F pivot rfl (fun _ => Iff.rfl) rfl (entries vlist)
    (coverage completeV) interior short ties spaced

set_option maxRecDepth 24000 in
lemma eTotal : E.card = 1989 :=
  size completeE (unique_ok countE.1) countE.2

set_option maxRecDepth 24000 in
lemma vTotal : V.card = 4094 :=
  size completeV (unique_ok countV.1) countV.2

end JG8
end
