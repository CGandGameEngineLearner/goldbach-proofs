import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.ControlBounds
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.RotationCore

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Control.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open Stamp RadixWire Radix Mail
open scoped Classical

variable {c : Scale} (g : Data c) (f : Focus c)

def reported (r : g.Passport f) (s : Slot f) :=
  g.color f (r s g.first).2.1

variable (x : g.Input f) (K : g.Book₁ f) (H : g.Book₂ f)

/-- Guess determines the color matching, thus the relocation
to the next source slot. -/
def drift {α : Type}
    (r : g.Passport f) (y : Slot f → α) :=
  scatterColor (g.reported f r) (fun i => g.color f (K i)) y

def pockets (r : g.Passport f) :=
  g.drift f K r (fun i => g.pocket f x true i)

/-- Slot histories: row-0 metadata, followed by relocated
passport entries. Check by sending these (all but last entry) to the
target slot and requiring them to be the passport entries guessed there. -/
def hist (r : g.Passport f) : g.Hist f :=
  let del := g.drift f K r r
  fun i j =>
    if h : j.val = 0 then (i, K i, H i)
    else del i ⟨j.val - 1, by omega⟩

def backbone (r : g.Passport f) : Query f.b f.w :=
  let h := g.hist f K H r
  letter (g.message_width f) x.1.dst (fun i j => h i j.castSucc) r

lemma hist_zero (r : g.Passport f) (s) : g.hist f K H r s 0 = (s, K s, H s) := by
  simp [hist]

variable (π : Perm f)

lemma drift_step {α : Type} {r : g.Passport f}
    (reported : g.reported f r = g.received f π K)
    (y : Slot f → α) (i) :
    g.drift f K r y ((g.step f π K) i) = y (π i) := by
  simp [drift, reported, step, scatterColor]

lemma hist_step {r : g.Passport f}
    (reported : g.reported f r = g.received f π K)
    (i) (j : g.Rung) :
    g.hist f K H r ((g.step f π K) i) j.succ = r (π i) j := by
  simp [hist, g.drift_step f K π reported]

/-- Correct histories by tracing rows to anchors. -/
def record : g.Hist f :=
  fun s j =>
    let i := (g.place f (g.step f π K) j).symm s
    (i, K i, H i)

lemma record_zero (s) : g.record f K H π s 0 = (s, K s, H s) := by
  unfold record place
  rw [Fin.val_zero, pow_zero]
  rfl

lemma record_step (s) (j : g.Rung) :
    g.record f K H π ((g.step f π K) s) j.succ = g.record f K H π s j.castSucc := by
  have eq : (g.place f (g.step f π K) j.succ).symm ((g.step f π K) s) =
      (g.place f (g.step f π K) j.castSucc).symm s := by
    apply (g.place f (g.step f π K) j.succ).injective
    rw [Equiv.apply_symm_apply,
      show g.place f (g.step f π K) j.succ = (g.step f π K) * g.place f (g.step f π K) j.castSucc from pow_succ' ..,
      Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  unfold record
  rw [eq]

def passport : g.Passport f :=
  fun s j => g.record f K H π (π.symm s) j.castSucc

lemma truthful : g.reported f (g.passport f K H π) = g.received f π K := by
  funext s
  unfold reported passport
  rw [show g.first.castSucc = 0 from rfl, record_zero]
  rfl

lemma history :
    g.hist f K H (g.passport f K H π) = g.record f K H π := by
  funext s j
  cases j using Fin.cases with
  | zero => rw [hist_zero, record_zero]
  | succ j =>
      obtain ⟨s, rfl⟩ := ((g.step f π K)).surjective s
      rw [hist_step _ _ _ _ _ (g.truthful f K H π), record_step]
      simp [passport]

/-- In particular for the forcing direction: sending row-0 data forces
received colors to be correct, hence relocations match the successor.
Then induct on row number. -/
lemma backbone_iff (m : g.Matches f x π) (r) :
    Good (g.backbone f x K H r) ↔ r = g.passport f K H π := by
  simp only [backbone, good_letter, show x.1.dst = _ from m, π.bijective, true_and]
  constructor
  · intro ok
    have truth : g.reported f r = g.received f π K := by
      funext i
      obtain ⟨i, rfl⟩ := π.surjective i
      rw [reported, ok, received, Equiv.symm_apply_apply]
      dsimp only
      rw [show g.first.castSucc = 0 from rfl, hist_zero]
    have hist_ok (i) (j : g.Row) : g.hist f K H r i j = g.record f K H π i j := by
      induction j using Fin.induction generalizing i with
      | zero => rw [hist_zero, record_zero]
      | succ j ih =>
        obtain ⟨i, rfl⟩ := ((g.step f π K)).surjective i
        rw [hist_step _ _ _ _ _ truth, record_step, ok]
        exact ih i
    funext i j
    obtain ⟨i, rfl⟩ := π.surjective i
    simp [ok, hist_ok, passport]
  · rintro rfl
    rw [history]
    intro i; funext j
    simp [passport]

def firstKey (u : g.Hist f) : g.Charts f (book₁ f) :=
  fun j i => (u i j).2.1

def secondKey (u : g.Hist f) : g.Charts f (book₂ f) :=
  fun j i => (u i j).2.2

def addr (u : g.Hist f) : LinkTags f :=
  fun t i => (u i (g.jump t)).1

lemma firstKey_record :
    g.firstKey f (g.record f K H π) = g.chart f (g.step f π K) K := rfl
lemma secondKey_record :
    g.secondKey f (g.record f K H π) = g.chart f (g.step f π K) H := rfl
lemma addr_record :
    g.addr f (g.record f K H π) = g.tags f (g.step f π K) := rfl

lemma pockets_at (i : Slot f) :
    g.pockets f x K (g.passport f K H π) ((g.step f π K) i) =
      g.pocket f x true (π i) :=
  g.drift_step f K π (g.truthful f K H π) _ _

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end
