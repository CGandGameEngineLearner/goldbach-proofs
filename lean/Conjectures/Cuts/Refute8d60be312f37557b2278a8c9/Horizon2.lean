import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Horizon

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Sync.Sky -/
noncomputable section FromC02SyncSky

noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Sync

open Conjectures.Bsd.SeedC03.HeckeWeil AR G Filter
open scoped Topology

lemma dist_transport {X Y : Type*} [Cat X] [Cat Y] {x y : Tits X} {z w : Tits Y}
    (h : ∀ t, dist (x t) (y t) = dist (z t) (w t)) : dist x y = dist z w :=
  tendsto_nhds_unique_of_eventuallyEq (x.tends y) (z.tends w)
    (.of_forall fun t => by simp only [h t])

variable {F : Frame} {A B : F} {W : Web F} [Lat W]

abbrev sky (W : Web F) [Lat W] : Web F where
  Pt A := Tits (W A)
  act g x := ⟨_, ray_act g x.isRay, fun _ h => by rw [x.nonpos h, Web.act_zero]⟩
  ten x y := ⟨_, ray_ten x.isRay y.isRay, fun _ h => by rw [x.nonpos h, y.nonpos h, Web.ten_zero]⟩
  act_id x := Tits.ext <| funext fun t => W.act_id (x t)
  act_seq g h x := Tits.ext <| funext fun t => W.act_seq g h (x t)
  act_par g h x y := Tits.ext <| funext fun t => W.act_par g h (x t) (y t)
  act_swap x y := Tits.ext <| funext fun t => W.act_swap (x t) (y t)
  act_assoc x y z := Tits.ext <| funext fun t => W.act_assoc (x t) (y t) (z t)
  act_unitor x := Tits.ext <| funext fun t => W.act_unitor (x t)
  act_zero g := Tits.ext <| funext fun _ => W.act_zero g
  ten_zero A B := Tits.ext <| funext fun _ => W.ten_zero A B
  dist_act g x y := dist_transport fun t => W.dist_act g (x t) (y t)
  dist_ten_r x y z := dist_transport fun t => W.dist_ten_r (x t) (y t) (z t)

def atTime (t : ℝ) (x : sky W A) : W A := Tits.path x t

lemma sky_ext {x y : sky W A} (h : ∀ t, atTime t x = atTime t y) : x = y :=
  Tits.ext <| funext h

lemma atTime_zero (t : ℝ) : atTime t (0 : sky W A) = 0 := rfl
lemma atTime_act (t : ℝ) (g : (Frame.Gate _ A B)) (x : sky W A) :
    atTime t ((Web.act _ g x)) = (Web.act _ g (atTime t x)) := rfl
lemma atTime_ten (t : ℝ) (x : sky W A) (y : sky W B) :
    atTime t ((Web.ten _ x y)) = (Web.ten _ (atTime t x) (atTime t y)) := rfl

instance : LatData (sky W) where
  comparison A := inferInstanceAs (Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.Space (Tits (W A)))
  complete A := inferInstanceAs (CompleteSpace (Tits (W A)))
  kit A := LatKit.of (Tits (W A))

lemma atTime_shift (t : ℝ) (x : sky W A) (s : ℝ) :
    atTime t (shift x s) = shift (atTime t x) (max t 0 * s) := Tits.shift_formula ..

abbrev Sees (x : ℝ → W A) (p : sky W A) := Heads x p
lemma seen (p : sky W A) : Sees (fun t => atTime t p) p := Tits.heads p

namespace Sees

variable {x y : ℝ → W A} {p q : sky W A}

lemma eq (hx : Sees x p) (hy : Sees y q) (h : ∀ t, x t = y t) : p = q :=
  Heads.unique hx (funext h ▸ hy)

lemma inf (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => x t ⊓ y t) (p ⊓ q) := Heads.inf hx hy
lemma sup (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => x t ⊔ y t) (p ⊔ q) := Heads.sup hx hy

lemma act (hx : Sees x p) (g : (Frame.Gate _ A B)) :
    Sees (fun t => (Web.act _ g (x t))) ((Web.act _ g p)) := by
  change Tendsto (fun t => dist (W.act g (x t)) (W.act g (atTime t p)) / t) atTop (𝓝 0)
  simp only [Web.dist_act]
  exact hx

lemma ten {y : ℝ → W B} {q : sky W B} (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => (Web.ten _ (x t) (y t))) ((Web.ten _ p q)) :=
  Heads.map₂ (f := fun x y => (Web.ten _ x y)) (fun _ _ _ _ => Web.dist_ten_le ..)
    hx hy (seen ((Web.ten _ p q)))

end Sees

instance : Lat (sky W) where
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := (((seen x).inf (seen y)).act g).eq
    (((seen x).act g).inf ((seen y).act g)) (fun _ => Lat.act_inf ..)
  act_shift g x s := sky_ext fun t => by
    rw [atTime_act, atTime_shift, atTime_shift, atTime_act, Lat.act_shift]
  inf_ten x y z := (((seen x).inf (seen y)).ten (seen z)).eq
    (((seen x).ten (seen z)).inf ((seen y).ten (seen z))) (fun _ => Lat.inf_ten ..)
  sup_ten x y z := (((seen x).sup (seen y)).ten (seen z)).eq
    (((seen x).ten (seen z)).sup ((seen y).ten (seen z))) (fun _ => Lat.sup_ten ..)
  shift_ten x s y := sky_ext fun t => by
    rw [atTime_ten, atTime_shift, atTime_shift, atTime_ten, Lat.shift_ten]

instance : Conic (sky W) where
  cone A := ConeKit.of (Tits (W A))

lemma sky_solar : AxialSolar (atTime 1 : sky W A → W A) := Tits.axialSolar_evalOne

lemma sky_size (x : sky W A) : size x = size (atTime 1 x) := Tits.size_eq x
lemma sky_len (x : sky W A) : len x = len (atTime 1 x) := Tits.len_eq x
lemma sky_center (x : sky W A) : Center x ↔ Center (atTime 1 x) := by
  unfold Center
  rw [sky_size, atTime_ten, sky_size x]

lemma sky_trivial (h : TrivialCenter W) : TrivialCenter (sky W) where
  center x hx := (sky_center x).mpr (h.center _ ((sky_len x).symm.trans hx))

lemma atTime_dil {s : ℝ} (hs : 0 ≤ s) (x : sky W A) (t : ℝ) :
    atTime t (dil s x) = atTime (s*t) x := Tits.dil_apply hs x t

end Conjectures.Bsd.BookModel.C02.Sync

end
end FromC02SyncSky
