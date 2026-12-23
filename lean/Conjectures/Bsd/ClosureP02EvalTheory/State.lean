import Mathlib
import Conjectures.Bsd.ClosureP02DomChargeSpec
 
/- Adapted and modified from openai/math, BSD/RADCOM/C04/Eval/State.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Reworked for the verified SeedC03 structures. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core

def SES {C : Sheet} (A X B : C.Ob) : Prop :=
  ∃ i p : C.Arr, i.On A X ∧ p.On X B ∧ ShortExact i p

variable {W : Coh} (v : W.Place)
/-- Nonnegative additive functional, zero off local objects. -/
structure Semilength (L : W.C.Ob → ℝ) : Prop where
  nonneg (X) : 0 ≤ L X
  off ⦃X⦄ : ¬ v.Local X → L X = 0
  add ⦃A X B⦄ : SES A X B → v.Local X → L A + L B = L X

/-- Respects bundles. -/
structure Ray (L : W.C.Ob → ℝ) : Prop extends Semilength v L where
  bundle ⦃A X⦄ : W.Bundle A → v.Local X → L (A * X) = W.r A * L X

/-- Normalized. -/
structure IsState (L : W.C.Ob → ℝ) : Prop extends Ray v L where
  norm : L (v.tape 1) = 1

def states : Set (W.C.Ob → ℝ) := {L | IsState v L}

/-- Power object. -/
def tail (s : ℝ) (X : W.C.Ob) := X.sub (v.power s X)


variable {v} {L : W.C.Ob → ℝ} {A B X Y Z : W.C.Ob} {f g : W.C.Arr} {s : ℝ}

theorem rank_nn (W : Coh) (A : W.C.Ob) : 0 ≤ W.r A :=
  Cut.len_nonneg (W.η.ob A).full

theorem degree_add (e : SES A X B) : W.d X = W.d A + W.d B := by
  obtain ⟨i,p,hi,hp,h⟩ := e
  have r := ClosureP02DomChargeSpecAux.phi_im (fun U => W.charge U)
    (fun f _ hU => W.charge.map f hU)
  have a := r i
  have b := r p
  rw [h.mono, W.charge.zero, add_zero, hi.src, h.eq] at a
  rw [h.epi, hp.tgt, hp.src, a, add_comm] at b
  exact b.symm

theorem tor_degree (hx : W.Tor X) : 0 ≤ W.d X := by
  by_cases h : X.full = ⊥
  · rw [Coh.d,h,W.charge.zero]
  · exact (W.tor_pos hx h).le

class Basics {W : Coh} (v : W.Place) : Prop where
  tor {X : W.C.Ob} : v.Local X → W.Tor X
  left {A X B : W.C.Ob} : SES A X B → v.Local X → v.Local A
  right {A X B : W.C.Ob} : SES A X B → v.Local X → v.Local B
  mulL {X : W.C.Ob} : v.Local X → ∀ A, v.Local (A * X)
  mulR {X : W.C.Ob} : v.Local X → ∀ A, v.Local (X * A)
  kt {s : ℝ} : 0 ≤ s → v.Killed s (v.tape s)
  tapeAdd {L : W.C.Ob → ℝ} : Ray v L → ∀ ⦃s t⦄, 0 ≤ s → 0 ≤ t →
    L (v.tape (s+t)) = L (v.tape s) + L (v.tape t)
  swap {L : W.C.Ob → ℝ} : Semilength v L → ∀ ⦃X Y⦄, v.Local (X*Y) → L (X*Y) = L (Y*X)
  redEpi {A X : W.C.Ob} {f : W.C.Arr} {L : W.C.Ob → ℝ} : Semilength v L →
    f.On A X → f.Epi → ∀ ⦃s⦄, 0 ≤ s → L (v.red s X) ≤ L (v.red s A)
  redEq {s : ℝ} {X : W.C.Ob} : v.Killed s X → v.red s X = X

theorem killedLocal (k : v.Killed s X) : v.Local X := ⟨s,k⟩
variable [Basics v]
theorem SES.left (e : SES A X B) (h : v.Local X) : v.Local A := Basics.left e h
theorem SES.right (e : SES A X B) (h : v.Local X) : v.Local B := Basics.right e h
theorem local_tape (v : W.Place) [Basics v] (hs : 0 ≤ s) : v.Local (v.tape s) :=
  killedLocal (Basics.kt hs)
theorem Ray.right (h : Ray v L) (ha : W.Bundle A) (hx : v.Local X) :
    L (X*A) = W.r A * L X :=
  (Basics.swap h.toSemilength (Basics.mulR hx A)).trans (h.bundle ha hx)
namespace IsState
private theorem standard {F : ℝ → ℝ} (nn : ∀ x, 0 ≤ F x) (one : F 1 = 1)
    (add : ∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → F (x+y) = F x + F y) (hs : 0 ≤ s) :
    F s = s := by
  have mono {x y} (hx : 0 ≤ x) (le : x ≤ y) : F x ≤ F y := by
    rw [show y = x + (y - x) by ring]
    rw [add hx (sub_nonneg.mpr le)]
    exact le_add_of_nonneg_right (nn _)
  have zero : F 0 = 0 := by
    simpa using add le_rfl le_rfl
  have mul (n : ℕ) {x} (hx : 0 ≤ x) : F (n*x) = n * F x := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add (by positivity) hx, ih, add_mul, one_mul]
  have nat (m : ℕ) : F m = m := by simpa [one] using mul m zero_le_one
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / |F s - s|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne)), ← abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity),
      ← abs_mul] at hn
  apply hn.not_ge
  let m := ⌊(n:ℝ)*s⌋₊
  have h1 : (m:ℝ) ≤ n*s := Nat.floor_le (by positivity)
  have h2 : (n:ℝ)*s ≤ (↑(m+1:ℕ):ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have l1 := mono (by positivity) h1
  have l2 := mono (by positivity) h2
  rw [nat, mul n hs] at l1 l2
  push_cast at h2 l2
  rw [abs_le]
  constructor <;> linarith

variable (h : IsState v L)
include h

theorem tape (hs : 0 ≤ s) : L (v.tape s) = s :=
  standard (F := fun x => L (v.tape x)) (fun _ => h.nonneg _) h.norm
    (fun _ _ hs ht => Basics.tapeAdd h.toRay hs ht) hs

theorem red (hs : 0 ≤ s) (ha : W.Bundle A) :
    L (v.red s A) = W.r A * s := by
  rw [Coh.Place.red, h.right ha (local_tape v hs), h.tape hs]

theorem red_bound (hs : 0 ≤ s) (ha : W.Bundle A)
    (hf : f.On A X) (he : f.Epi) :
    L (v.red s X) ≤ W.r A * s := by
  rw [← h.red hs ha]
  exact Basics.redEpi h.toSemilength hf he hs

end IsState

theorem states_bounded (v : W.Place) [Basics v] (X : W.C.Ob) :
    ∃ M, ∀ ⦃L⦄, IsState v L → L X ≤ M := by
  by_cases hx : v.Local X
  · obtain ⟨s,hx⟩ := hx
    obtain ⟨p,t,b,e⟩ := W.exists_cover X
    refine ⟨W.r p.src * s, fun _ h => ?_⟩
    rw [← Basics.redEq hx]
    exact h.red_bound hx.nonneg b ⟨rfl,t⟩ e
  · exact ⟨0, fun _ h => (h.off hx).le⟩

open Classical in
def trim (v : W.Place) (L : W.C.Ob → ℝ) (X : W.C.Ob) : ℝ :=
  if v.Local X then L X else 0

theorem trim_eq (hx : v.Local X) : trim v L X = L X := by
  simp [trim, hx]

theorem trim_off (hx : ¬ v.Local X) : trim v L X = 0 := by
  simp [trim, hx]

def ordinary (v : W.Place) : W.C.Ob → ℝ :=
  trim v (fun X => W.d X / v.weight)

theorem ordinary_eq (hx : v.Local X) : ordinary v X = W.d X / v.weight :=
  trim_eq hx

theorem ordinary_state (v : W.Place) [Basics v] : IsState v (ordinary v) where
  nonneg X := by
    by_cases hx : v.Local X
    · rw [ordinary_eq hx]
      exact div_nonneg (tor_degree (Basics.tor hx)) v.pos.le
    · exact (trim_off hx).ge
  off := fun _ => trim_off
  add := by
    intro A X B he hx
    rw [ordinary_eq hx, ordinary_eq (he.left hx), ordinary_eq (he.right hx)]
    rw [degree_add he, add_div]
  bundle := by
    intro A X ha hx
    rw [ordinary_eq hx, ordinary_eq (Basics.mulL hx A), W.d_mul ha, show W.r X = 0 from Basics.tor hx]
    ring
  norm := by
    rw [ordinary_eq (local_tape v zero_le_one), show W.d (v.tape 1) = v.weight * 1 from ClosureP02DomChargeSpecAux.tape_d v zero_le_one, mul_one,
      div_self v.pos.ne']


end EvalReduction.Core
