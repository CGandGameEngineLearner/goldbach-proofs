import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Quote
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Letters

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Bill.lean
   Uses the Goldbach interfaces and explicit inequalities. -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

variable {c : Scale}

abbrev Data.Book₁ (g : Data c) (f : Focus c) := Slot f → g.K₁ f
abbrev Data.Book₂ (g : Data c) (f : Focus c) := Slot f → g.K₂ f

variable {I A : Type} [Fintype I] {w b : ℕ}

def exponent (K : I → Key A w b) : ℤ := ∑ i, (K i).exponent.val

lemma exponent_le (K : I → Key A w b) :
    (exponent K).natAbs ≤ Nat.card I * b := by
  have ha : |∑ i, (K i).exponent.val| ≤ ∑ _i : I, (b : ℤ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (K i).exponent.bound)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Int.natCast_natAbs] at ha
  unfold exponent
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast ha

namespace Data
variable (g : Data c) (f : Focus c) (K : g.Book₁ f) (H : g.Book₂ f)

/-- Traffic in one family (links or closures). -/
def flow (t : Bool) :=
  ∑ i, (g.traffic (K i) t + g.traffic (H i) t)

def transport := ∑ t, g.flow f K H t

lemma r0_large (c : Scale) : 1024 ≤ c.r0 := by
  rw [c.r0_eq]
  change 2 ^ 10 ≤ 2 ^ c.R0
  apply expLe
  have := c.levels.r0
  have := c.levels.m
  omega

lemma w_pos : 0 < f.w := by
  have := c.s_pos.trans_le f.d_low
  rw [f.w_eq]
  exact Nat.mul_pos this (pow_pos c.s_pos _)

lemma hop_pos : 0 < f.hop := by
  rw [Focus.hop, f.b_eq]
  exact Nat.mul_pos (by positivity) (w_pos f)

lemma books_le : f.b * book₁ f + f.b * book₂ f ≤ boxScore f := by
  have h : book₁ f ≤ book₂ f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r_S c) _)
  have hs : 2 * c.S ^ shield 1000 ≤ c.s := by
    rw [c.S_eq, c.s_eq, ← pow_mul, ← pow_succ', shield_eq]
    apply expLe
    have := c.levels.s
    have := c.bit_bound
    omega
  calc
    _ ≤ f.b * book₂ f + f.b * book₂ f := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = f.hop * (2 * c.S ^ shield 1000) := by unfold Focus.hop book₂; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

lemma traffic_le {b : ℕ} (k : Key g.Edge (spool f) b) (t : Bool) :
    g.traffic k t ≤ c.r0 ^ 2 * spool f := by
  have hm := g.P_m.trans g.P_upper
  have hs := g.P_site.trans g.P_upper
  unfold traffic
  refine (Finset.sum_le_sum (g := fun _ => spool f)
    (fun i _ => Nat.le_of_lt_succ (k.width (g.link t i)).isLt)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Base.Track, Base.Rung, Nat.card_prod, Nat.card_fin, pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hs)

lemma room_le : 32 + g.transport f K H / f.hop ≤ slots c := by
  have low := r0_large c
  have hp : 0 < c.r0 := by omega
  have flow_le (t : Bool) : g.flow f K H t ≤ f.b * (2 * (c.r0 ^ 2 * spool f)) := by
    unfold flow
    refine (Finset.sum_le_sum (g := fun _ => 2 * (c.r0 ^ 2 * spool f))
      (fun i _ => by
        rw [two_mul]
        exact Nat.add_le_add (g.traffic_le f (K i) t) (g.traffic_le f (H i) t))).trans ?_
    simp [Slot]
  have tr : g.transport f K H ≤ 4 * c.r0 ^ 1002 * f.hop := by
    rw [transport, Fintype.sum_bool]
    refine (Nat.add_le_add (flow_le true) (flow_le false)).trans ?_
    rw [spool, shield_eq, Focus.hop, show (1002 : ℕ) = 2 + 1000 by decide, pow_add]
    exact le_of_eq (by ring)
  have hd := Nat.div_le_of_le_mul (by rw [mul_comm]; exact tr :
    g.transport f K H ≤ f.hop * (4 * c.r0 ^ 1002))
  have h1 : 1 ≤ c.r0^1002 := pow_pos hp _
  have h2 := Nat.mul_le_mul_right (c.r0^1002) low
  calc
    _ ≤ c.r0 * c.r0^1002 := by omega
    _ = c.r0^1003 := (pow_succ' ..).symm
    _ ≤ slots c := Nat.pow_le_pow_right hp (by rw [shield_eq]; decide)

/-- Combined exponent and counters; room from transport, roughly
link traffic as a number of recursive calls. -/
def score : BoxScore f where
  exp := ⟨exponent K + exponent H, by
    refine (Int.natAbs_add_le ..).trans ((Nat.add_le_add (exponent_le K) (exponent_le H)).trans ?_)
    simpa only [Slot, Nat.card_fin] using books_le f⟩
  room := ⟨32 + g.transport f K H / f.hop, Nat.lt_succ_of_le (g.room_le f K H)⟩
  log := fun i j => ⟨∑ s, g.meter f (K s) (H s) i j, by
    apply Nat.lt_succ_of_le
    refine (Finset.sum_le_sum (fun s _ => g.meter_le f (K s) (H s) i j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_fin, smul_eq_mul]
    exact (Nat.le_add_left ..).trans (books_le f)⟩

lemma room_price :
    (g.score f K H).room.val * (f.hop : ℝ) ≤
      32 * f.hop + g.transport f K H := by
  norm_cast
  rw [score]
  dsimp
  rw [add_mul]
  gcongr
  exact Nat.div_mul_le_self ..

lemma score_ticks :
    ticks (g.score f K H).meter = ∑ i, ticks (g.meter f (K i) (H i)) := by
  simp [score, Score.meter, ticks, Finset.sum_add_distrib]

def Valid₁ := ∀ i, (g.stamp₁ f).valid (K i)
def Valid₂ := ∀ i, (g.stamp₂ f (g.color f (K i))).valid (H i)

def moves : ℝ := (∑ i, g.movement (K i)) + ∑ i, g.movement (H i)

lemma charges_sum :
    ∑ i, (charges g.market (K i) + charges g.market (H i)) =
      g.moves f K H + g.transport f K H := by
  rw [transport]
  unfold flow
  rw [Finset.sum_comm (γ := Bool)]
  simp only [g.split_charge, moves, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]
  ring

def purse (s : BoxScore f) :=
  (2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f + 39 * f.hop + toll c * (ticks s.meter : ℝ) -
      s.room.val * (f.hop : ℝ))

/-- Since charges include both movement and transport, we get
particularly low movement cost if there's a lot of room. -/
lemma moves_le (v₁ : g.Valid₁ f K) (v₂ : g.Valid₂ f K H) :
    g.moves f K H ≤ g.purse f (g.score f K H) := by
  have bill := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => g.charge_pair f (K i) (H i) (v₁ i) (v₂ i))
  rw [g.charges_sum] at bill
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum, ← g.score_ticks, mul_add,
    g.system_credit] at bill
  have h := g.room_price f K H
  unfold purse Focus.hop at *
  rw [Nat.cast_mul] at h ⊢
  linear_combination h + bill

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
