import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Twin
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Hide
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.PairCore
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Dyadic
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.BusRules

section
/-
Market layout, orders, quoted prices, and the aggregate bill.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/
Market.lean, Orders.lean, Quote.lean and Bill.lean.
Modified for the exported frames and explicit arithmetic estimates.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp

variable {k M : ℕ}

scoped instance (F : EucFrame k) : Fintype F.Site := @Fintype.ofFinite _ F.finite

def margin (M : ℕ) : ℝ := 1 / (4 * radixD M)

lemma margin_pos : 0 < margin M := by
  have : 0 < radixD M := by unfold radixD; positivity
  unfold margin
  positivity

/-- Fixed after k, M (= Scale.M; catalyst radius is F.M).
h is a padded catalyst multiplier so that after taking all the
catalysts from both phases, total capacity per axis is convenient.
P is a crude size bound. -/
structure Base (k M : ℕ) where
  F : EucFrame k
  valid : F.Valid (margin M)
  h : ℕ
  d : ℕ
  h_le : F.h ≤ h
  binary : h + F.m * F.h = 2 ^ d
  P : ℕ
  P_min : P ≥ 1024
  P_radix : radixD M ≤ P
  P_k : k ≤ P
  P_h : h ≤ P
  P_m : F.m ≤ P
  P_M : F.M ≤ P
  P_site : Nat.card F.Site ≤ P

lemma has_base (frames : EucFrameAPI) (hk : 1 ≤ k) (fail : ¬ EucFlatOAI (k + 1)) :
    Nonempty (Base k M) := by
  obtain ⟨F, v⟩ := frames k hk fail _ (margin_pos (M := M))
  let d := F.h + F.m * F.h
  have md : d < 2 ^ d := Nat.lt_two_pow_self
  let h := 2 ^ d - F.m * F.h
  let P := 1024 + radixD M + k + h + F.m + F.M + Nat.card F.Site
  refine ⟨⟨F, v, h, d, ?_, ?_, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega

lemma m_pos (F : EucFrame k) : F.m ≥ 1 := F.m_pos
lemma h_pos (F : EucFrame k) : F.h ≥ 1 := F.h_pos

abbrev Dir (k : ℕ) := Bool × Fin k

namespace Base

variable (g : Base k M)

-- Index also on the other side.
lemma h_min : g.h ≥ g.F.h := g.h_le

abbrev Row := Fin (g.F.m + 1)
abbrev Rung := Fin g.F.m
abbrev Vertex := g.Row × g.F.Site

abbrev Move := g.Row × g.F.Site × g.F.Site
abbrev Track := g.Rung × g.F.Site
/-- Nonbridge edges: within a row (Move), or link/closing. -/
abbrev Path := g.Move ⊕ Bool × g.Track
abbrev Edge := g.Path ⊕ Dir k

abbrev move (a : g.Move) : g.Edge := .inl (.inl a)
abbrev link (closing : Bool) (a : g.Track) : g.Edge := .inl (.inr (closing, a))
abbrev bridge (a : Dir k) : g.Edge := .inr a

def first : g.Rung := ⟨0, g.F.m_pos⟩

def level (j : g.Rung) (t : Bool) : g.Row :=
  bif t then j.succ else j.castSucc

/-- Rungs link successive rows. Closing links go from initial to final
row (for regularity, multiple copies). -/
def shift (closing : Bool) (j : g.Rung) (t : Bool) : g.Row :=
  bif closing then (bif t then Fin.last _ else 0) else g.level j t

/-- Center to diode. -/
def diag (j : g.Rung) (a : Dir k) (t : Bool) : g.Vertex :=
  (g.level j t, bif t then g.F.diode a else g.F.center)

def ends (a : g.Edge) (t : Bool) : g.Vertex :=
  Sum.elim
    (Sum.elim
      (fun m => (m.1, bif t then m.2.2 else m.2.1))
      (fun p => (g.shift p.1 p.2.1 t, p.2.2)))
    (fun b => g.diag g.first b t)
    a

/-- The frame cap. Loops: also enforce splice cost so Chain applies
without appealing here to zero wire-cost to self. -/
def fare (x y : g.F.Site) : ℚ :=
  if x = y then min (g.F.cap x y) g.F.splice else g.F.cap x y

lemma fare_pos (x y : g.F.Site) : 0 < g.fare x y := by
  unfold fare; split <;> simp [g.F.cap_pos, g.F.splice_pos]

lemma fare_le (x y : g.F.Site) : g.fare x y ≤ g.F.cap x y := by
  unfold fare; split <;> simp

lemma fare_mark (x y : g.F.Site) : dist (g.F.mark x) (g.F.mark y) ≤ g.fare x y := by
  unfold fare
  split
  · rw [Rat.cast_min]
    refine le_min (g.F.cap_mark ..) ?_
    subst y
    rw [dist_self]
    exact_mod_cast g.F.splice_pos.le
  · exact g.F.cap_mark ..

def cost : g.Edge → ℚ :=
  Sum.elim
    (Sum.elim (fun m => g.fare m.2.1 m.2.2) (fun _ => 1))
    (fun _ => 0)

lemma cost_pos (a : g.Path) : 0 < g.cost (.inl a) := by
  cases a
  · exact g.fare_pos ..
  · exact zero_lt_one

lemma cost_nn (a : g.Edge) : 0 ≤ g.cost a := by
  cases a
  · exact (g.cost_pos _).le
  · exact le_refl _

lemma size : 2 ≤ Fintype.card g.Vertex := by
  have : Nonempty g.F.Site := ⟨g.F.center⟩
  simp only [Vertex, Row, Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_trans (by have := g.F.m_pos; omega)
    (Nat.le_mul_of_pos_right _ Fintype.card_pos)

lemma connected (P : g.Vertex → Prop)
    (h : ∀ a, 0 < g.cost a → (P (g.ends a false) ↔ P (g.ends a true))) :
    ∀ x y, P x → P y := by
  have flat (x : g.F.Site) (j : g.Row) : P (0, x) ↔ P (j, x) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (h (g.link false (j, x)) (g.cost_pos _))
  rintro ⟨i, x⟩ ⟨j, y⟩
  rw [← flat, ← flat y j]
  exact (h (g.move (0, x, y)) (g.cost_pos _)).mp

def cap := g.P ^ shield 1000

def eps : ℚ := (g.cap : ℚ)⁻¹

lemma eps_pos : 0 < g.eps := by
  have : 0 < g.cap := pow_pos (lt_of_lt_of_le (by decide) g.P_min) _
  unfold eps
  positivity

abbrev market : Market where
  S := g.Vertex
  A := g.Edge
  edge := g.ends
  cost := g.cost
  nn := g.cost_nn
  size := g.size
  connected := g.connected
  ε := g.eps
  pos := g.eps_pos

def tints := g.P ^ shield 200

abbrev Color := Dir k → Fin (g.tints + 1)

end Base

/-- Payload + catalysts (frame index × axis, represented using Dir). -/
abbrev Demand₁ (k : ℕ) := Unit ⊕ Dir k
/-- Demand for diagonals + catalysts. -/
abbrev Base.Demand₂ (g : Base k M) :=
  (Dir k × g.Rung) ⊕ (g.Rung × Dir k)

variable {c : Scale}

/-- Assignments, with the correct scale dependencies. -/
structure Data (c : Scale) extends Base c.k c.M where
  N : ℕ
  B₁ : ℕ
  B₂ : ℕ
  P_small : P ^ shield 100 ≤ c.r0
  colors : Nat.card toBase.Color ≤ c.r0
  N_small : N ≤ c.r0
  B₁_small : B₁ ≤ c.r
  B₂_small : B₂ ≤ c.S
  off₁ : Offers toBase.market (Demand₁ c.k) N (L1 c) (H1 c) B₁
  off₂ : Offers toBase.market toBase.Demand₂ N (L2 c) (H2 c) B₂

open Filter in
theorem data_large (frames : EucFrameAPI) [Stamp.API]
    (hk : 1 ≤ k) (fail : ¬ EucFlatOAI (k + 1)) :
    Scale.Large k fun c => Nonempty (Data c) := by
  unfold Scale.Large
  apply Eventually.of_forall
  intro M
  obtain ⟨g⟩ := has_base (M := M) frames hk fail
  obtain ⟨N, _, st⟩ := Stamp.API.stamps g.market
  filter_upwards [eventually_ge_atTop (g.P ^ shield 100), eventually_ge_atTop N,
    eventually_ge_atTop (Nat.card g.Color)] with R0 hP hN hC
  obtain ⟨B₁, _, off₁⟩ := st (Demand₁ k) ((2 ^ R0) ^ shield 1000000000)
    ((2 ^ R0) ^ shield 3000000000) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop B₁] with R h₁
  obtain ⟨B₂, _, off₂⟩ := st g.Demand₂ ((2 ^ R) ^ shield 1000000000)
    ((2 ^ R) ^ shield 3000000000) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop B₂] with dS h₂ c
  rintro rfl rfl rfl rfl rfl
  have x₀ : c.R0 ≤ c.r0 := by rw [c.r0_eq]; exact Nat.lt_two_pow_self.le
  have x₁ : c.R ≤ c.r := by rw [c.r_eq]; exact Nat.lt_two_pow_self.le
  have x₂ : c.dS ≤ c.S := by rw [c.S_eq]; exact Nat.lt_two_pow_self.le
  refine ⟨⟨g, N, B₁, B₂, hP.trans x₀, hC.trans x₀, hN.trans x₀, h₁.trans x₁, h₂.trans x₂,
    ?_, ?_⟩⟩
  · simpa only [L1, H1, c.r0_eq] using off₁
  · simpa only [L2, H2, c.r_eq] using off₂

namespace Data
variable (g : Data c)

lemma P_upper : g.P ≤ c.r0 :=
  by
    refine le_trans ?_ g.P_small
    exact Nat.le_self_pow (by rw [shield_eq]; decide) _

lemma P_pos : 0 < g.P := lt_of_lt_of_le (by decide) g.P_min

lemma P_two : 2 ≤ g.P := le_trans (by decide) g.P_min

lemma P_pow {i j : ℕ} (h : i ≤ j) : g.P ^ i ≤ g.P ^ j :=
  Nat.pow_le_pow_right g.P_pos h

lemma Fh_le : g.F.h ≤ g.P := g.h_le.trans g.P_h

lemma P_factor : 2 * (g.h + g.F.m * g.F.h) * (4 * radixD c.M) ≤ c.r0 := by
  have hP := g.P_pos
  have hm : g.h + g.F.m * g.F.h ≤ 2 * g.P ^ 2 := by
    rw [two_mul, sq]
    exact Nat.add_le_add (g.P_h.trans (Nat.le_mul_of_pos_right _ hP))
      (Nat.mul_le_mul g.P_m g.Fh_le)
  calc
    _ ≤ 2 * (2 * g.P ^ 2) * (4 * g.P) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ g.P_radix)
    _ = 16 * g.P ^ 3 := by ring
    _ ≤ g.P * g.P ^ 3 := Nat.mul_le_mul_right _ (le_trans (by decide) g.P_min)
    _ = g.P ^ 4 := by ring
    _ ≤ g.P ^ shield 100 := by apply g.P_pow; rw [shield_eq]; decide
    _ ≤ _ := g.P_small

/-- Factor chosen to get capacity per axis exactly the number of catalysts;
see `capacity`. -/
def layout : Layout c where
  M := g.F.M
  factor := 2 * (g.h + g.F.m * g.F.h) * (4 * radixD c.M)
  M_pos := g.F.M_pos
  M_le := g.P_M.trans g.P_upper
  factor_pos := by
    have hh := g.F.h_pos.trans_le g.h_le
    unfold radixD
    exact Nat.succ_le_of_lt (by positivity)
  factor_le := g.P_factor
  bits := 3 + g.d + (shield 10000 * c.M - 1)
  binary := by
    rw [g.binary, pow_add, pow_add]
    unfold radixD
    ring

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp

variable {c : Scale} (f : Focus c)

/-- Supply capacity; must not depend on arithmetic accuracies. -/
def spool := f.w * c.r0 ^ shield 1000

/-- Exponent and meter-log bounds in each phase. -/
def book₁ := f.w * c.r ^ shield 1000
def book₂ := f.w * c.S ^ shield 1000

lemma r0_le_r (c : Scale) : c.r0 ≤ c.r := by
  rw [c.r0_eq, c.r_eq]
  apply Scale.expLe
  have h := c.levels.r
  omega

lemma r_le_S (c : Scale) : c.r ≤ c.S := by
  rw [c.r_eq, c.S_eq]
  apply Scale.expLe
  have h := c.levels.ds
  omega

lemma S_le_s (c : Scale) : c.S ≤ c.s := by
  rw [c.s_eq]
  exact Nat.lt_two_pow_self.le

lemma s_le_w : c.s ≤ f.w := by
  rw [f.w_eq]
  exact f.d_low.trans (Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _))

lemma S_le_w : c.S ≤ f.w := (S_le_s c).trans (s_le_w f)

lemma r_le_w : c.r ≤ f.w := (r_le_S c).trans (S_le_w f)

lemma r0_le_w : c.r0 ≤ f.w := (r0_le_r c).trans (r_le_w f)

lemma w_pos : 0 < f.w := c.s_pos.trans_le (s_le_w f)

lemma b_pos : 0 < f.b := by rw [f.b_eq]; positivity

lemma hop_pos : 0 < f.hop := Nat.mul_pos (b_pos f) (w_pos f)

lemma book_le : book₁ f ≤ book₂ f :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (r_le_S c) _)

lemma cost_sum {α : Type} [Fintype α] {u : α → ℕ} {m : ℕ}
    (b : ∀ i, u i ≤ m) : ∑ i, u i ≤ Fintype.card α * m := by
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => b i)

namespace Data
variable (g : Data c) (f : Focus c)

/-- Geometry endpoint of a catalyst wire. -/
def rail (j : g.Rung) (a : Dir c.k) (t : Bool) : g.Vertex :=
  (g.level j a.1, bif t then g.F.minus a.2 else g.F.plus a.2)

def cap₁ := f.v * g.h

/-- At the first rung only: payload + catalysts. -/
abbrev order₁ : Request g.Vertex (Demand₁ c.k) where
  edge := Sum.elim
    (fun _ t => (g.level g.first t, g.F.center))
    (g.rail g.first)
  width := Sum.elim (fun _ => f.v) (fun _ => g.cap₁ f)
  mark := c.k * f.v

/-- Unit for bridge-color rounding. -/
def lot := f.w / g.P ^ shield 100

def stock (C : g.Color) (a : Dir c.k) := (C a).val * g.lot f

def cap₂ := f.v * g.F.h

/-- Chain: diagonal probes + catalysts. -/
abbrev order₂ (C : g.Color) : Request g.Vertex g.Demand₂ where
  edge := Sum.elim (fun p => g.diag p.2 p.1) (fun p => g.rail p.1 p.2)
  width := Sum.elim (fun p => g.stock f C p.1) (fun _ => g.cap₂ f)
  mark := 0

lemma capacity :
    g.layout.capacity f = f.b * (2 * g.cap₁ f + g.F.m * (2 * g.cap₂ f)) := by
  simp [layout, Layout.capacity, Focus.hop, cap₁, cap₂, f.v_eq]
  ring

lemma v_le : f.v ≤ f.w * g.P ^ 2 := by
  rw [f.v_eq]
  calc
    _ ≤ g.P * (g.P * f.w) := Nat.mul_le_mul (le_trans (by decide) g.P_min)
      (Nat.mul_le_mul_right _ g.P_radix)
    _ = _ := by ring

lemma ratio_le (u : ℕ) (hu : u ≤ g.P) : f.v * u ≤ f.w * g.P ^ 3 := by
  calc
    _ ≤ (f.w * g.P ^ 2) * g.P := Nat.mul_le_mul (g.v_le f) hu
    _ = _ := by ring

lemma width₁ (i) : (g.order₁ f).width i ≤ f.w * g.P ^ shield 500 := by
  cases i with
  | inl _ =>
    exact (g.v_le f).trans (Nat.mul_le_mul_left _ (g.P_pow (by rw [shield_eq]; decide)))
  | inr _ =>
    exact (g.ratio_le f _ g.P_h).trans
      (Nat.mul_le_mul_left _ (g.P_pow (by rw [shield_eq]; decide)))

lemma width₂ (C) (i) : (g.order₂ f C).width i ≤ f.w * g.P ^ shield 500 := by
  cases i with
  | inl a =>
    change (C a.1).val * g.lot f ≤ _
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.div_le_self _ _)
      ((Nat.le_of_lt_succ (C a.1).isLt).trans
        (g.P_pow (by rw [shield_eq, shield_eq]; decide)))
  | inr _ =>
    exact (g.ratio_le f _ g.Fh_le).trans
      (Nat.mul_le_mul_left _ (g.P_pow (by rw [shield_eq]; decide)))

lemma order_mass {D : Type} [Fintype D] (r : Request g.Vertex D)
    (hi : Fintype.card D ≤ g.P ^ 3)
    (hw : ∀ i, r.width i ≤ f.w * g.P ^ shield 500)
    (hm : r.mark ≤ f.w * g.P ^ 3) :
    r.mass ≤ f.w * g.P ^ shield 700 := by
  unfold Request.mass
  rw [shield_eq] at hw ⊢
  calc
    _ ≤ g.P ^ 3 * (f.w * g.P ^ 500) + f.w * g.P ^ 3 :=
      Nat.add_le_add ((cost_sum hw).trans (Nat.mul_le_mul_right _ hi)) hm
    _ = f.w * g.P ^ 503 + f.w * g.P ^ 3 := by ring
    _ ≤ f.w * g.P ^ 503 + f.w * g.P ^ 503 := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (g.P_pow (by decide))) _
    _ = f.w * (g.P ^ 503 * 2) := by rw [← mul_two, mul_assoc]
    _ ≤ f.w * (g.P ^ 503 * g.P) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g.P_two)
    _ ≤ f.w * g.P ^ 700 := by
      rw [← pow_succ]; exact Nat.mul_le_mul_left _ (g.P_pow (by decide))

lemma mass₁ : (g.order₁ f).mass ≤ f.w * g.P ^ shield 700 := by
  apply g.order_mass f _ _ (g.width₁ f)
  · change c.k * f.v ≤ _
    rw [mul_comm]
    exact g.ratio_le f _ g.P_k
  · simp only [Demand₁, Dir, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    have := g.P_k
    have := g.P_min
    have h := g.P_pow (show 2 ≤ 3 by decide)
    exact le_trans (by nlinarith) h

lemma mass₂ (C) : (g.order₂ f C).mass ≤ f.w * g.P ^ shield 700 := by
  apply g.order_mass f _ _ (g.width₂ f C)
  · exact Nat.zero_le _
  · simp only [Base.Demand₂, Dir, Base.Rung, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    calc
      _ ≤ 2 * g.P * g.P + g.P * (2 * g.P) :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ g.P_k) g.P_m)
          (Nat.mul_le_mul g.P_m (Nat.mul_le_mul_left _ g.P_k))
      _ = 4 * g.P ^ 2 := by ring
      _ ≤ g.P * g.P ^ 2 := Nat.mul_le_mul_right _ (le_trans (by decide) g.P_min)
      _ = _ := by ring

lemma mass_scale {u a z : ℕ} (hu : u ≤ z) (hz : c.r0 ≤ z)
    (ha : a ≤ f.w * g.P ^ shield 700) :
    u * a ≤ f.w * z ^ shield 1000 := by
  rw [shield_eq] at ha ⊢
  have hp := g.P_upper.trans hz
  calc
    _ ≤ z * (f.w * z ^ 700) :=
      Nat.mul_le_mul hu (ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)))
    _ = f.w * z ^ 701 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (g.P_pos.trans_le hp) (by decide))

def stamp₁ : Form g.Vertex g.Edge (g.order₁ f).width (spool f) (book₁ f) :=
  (g.off₁ (g.order₁ f) (spool f) (book₁ f)
    (g.mass_scale f g.N_small le_rfl (g.mass₁ f))
    (g.mass_scale f g.B₁_small (r0_le_r c) (g.mass₁ f))).choose

lemma sound₁ : Sound g.market (g.order₁ f) g.N (L1 c) (H1 c) g.B₁ (g.stamp₁ f) :=
  Exists.choose_spec _

def stamp₂ (C) : Form g.Vertex g.Edge (g.order₂ f C).width (spool f) (book₂ f) :=
  (g.off₂ (g.order₂ f C) (spool f) (book₂ f)
    (g.mass_scale f g.N_small le_rfl (g.mass₂ f C))
    (g.mass_scale f g.B₂_small ((r0_le_r c).trans (r_le_S c)) (g.mass₂ f C))).choose

lemma sound₂ (C) : Sound g.market (g.order₂ f C) g.N (L2 c) (H2 c) g.B₂ (g.stamp₂ f C) :=
  Exists.choose_spec _

abbrev K₁ := Key g.Edge (spool f) (book₁ f)
abbrev K₂ := Key g.Edge (spool f) (book₂ f)

lemma marked_eq {w b : ℕ} (K : Key g.Edge w b) :
    marked g.market K = ∑ a, (K.width (g.bridge a)).val := by
  change (∑ e : g.Edge, if g.cost e = 0 then (K.width e).val else 0) = _
  rw [Fintype.sum_sum_type]
  simp [fun a => (g.cost_pos a).ne', show ∀ a, g.cost (.inr a) = 0 from fun _ => rfl]

def beam (K : g.K₁ f) (a : Dir c.k) : ℕ :=
  (K.width (g.bridge a)).val

lemma beams (K : g.K₁ f) (v : (g.stamp₁ f).valid K) :
    ∑ a, g.beam f K a ≤ c.k * f.v := by
  have h := (g.sound₁ f).mark K v
  rw [g.marked_eq K] at h
  exact h

lemma no_bridge (C : g.Color) (K : g.K₂ f) (v : (g.stamp₂ f C).valid K)
    (a : Dir c.k) : (K.width (g.bridge a)).val = 0 := by
  have h := (g.sound₂ f C).mark K v
  rw [g.marked_eq K] at h
  simpa [order₂] using (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)).trans h

lemma lot_pos : 0 < g.lot f := Nat.div_pos (g.P_small.trans (r0_le_w f))
  (pow_pos g.P_pos _)

lemma rounding_unit : f.w ≤ 2 * g.lot f * g.P ^ shield 100 := by
  have a := Nat.lt_div_mul_add (a := f.w) (pow_pos g.P_pos (shield 100))
  change f.w < g.lot f * g.P ^ shield 100 + g.P ^ shield 100 at a
  rw [mul_assoc, two_mul]
  exact a.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (g.lot_pos f)) _)

lemma tint_budget : c.k * f.v ≤ g.tints * (g.F.m * g.lot f) := by
  rw [mul_comm c.k]
  calc
    _ ≤ f.w * g.P ^ 3 := g.ratio_le f _ g.P_k
    _ ≤ (2 * g.lot f * g.P ^ shield 100) * g.P ^ 3 :=
      Nat.mul_le_mul_right _ (g.rounding_unit f)
    _ = 2 * g.P ^ 103 * g.lot f := by rw [shield_eq]; ring
    _ ≤ g.P * g.P ^ 103 * g.lot f :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g.P_two)
    _ = g.P ^ 104 * g.lot f := by ring
    _ ≤ g.tints * (g.F.m * g.lot f) :=
      Nat.mul_le_mul (g.P_pow (by rw [shield_eq]; decide))
        (Nat.le_mul_of_pos_left _ g.F.m_pos)

/-- Round each bridge width (per rung share) up; colors have fixed size. -/
def color (K : g.K₁ f) : g.Color :=
  fun a => ⟨min g.tints (g.beam f K a / (g.F.m * g.lot f) + 1), by omega⟩

lemma stocked (K : g.K₁ f) (v : (g.stamp₁ f).valid K) (a : Dir c.k) :
    g.beam f K a ≤ g.F.m * g.stock f (g.color f K) a := by
  have : g.beam f K a ≤ c.k * f.v :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans (g.beams f K v)
  unfold stock
  simp only [color]
  rw [mul_left_comm, min_mul_of_nonneg _ _ (Nat.zero_le _)]
  refine le_min (this.trans (g.tint_budget f)) ?_
  rw [add_mul, one_mul]
  exact (Nat.lt_div_mul_add (Nat.mul_pos g.F.m_pos (g.lot_pos f))).le

def excess := 2 * (g.F.m * g.lot f)

def Safe (C : g.Color) : Prop :=
  ∑ a, g.F.m * g.stock f C a ≤ c.k * (f.v + g.excess f)

lemma safe (K : g.K₁ f) (v : (g.stamp₁ f).valid K) : g.Safe f (g.color f K) := by
  calc
    _ ≤ ∑ a, (g.beam f K a + g.F.m * g.lot f) := by
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [stock, color]
      rw [mul_left_comm]
      apply (Nat.mul_le_mul_right _ (min_le_right ..)).trans
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply (Nat.add_le_add_right (g.beams f K v) _).trans
      apply le_of_eq
      simp [Dir, excess]; ring

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp


namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

def rate₁ : ℝ := g.h * (2 * g.F.credit) - c.k * (g.F.L : ℝ) + margin c.M

def rate₂ : ℝ :=
  g.F.h * (g.F.m * (2 * g.F.credit)) + c.k * (g.F.L : ℝ) + margin c.M

variable (p : Price ℚ g.Vertex)

private def line (t : Bool) (j : g.Rung) (x : g.F.Site) : g.Vertex := (g.level j t, x)

private def pairBill (j : g.Rung) :=
  g.F.catalyst p (line g false j) + g.F.catalyst p (line g true j)

private lemma bill_eq (j : g.Rung) :
    (∑ a, distOn p (g.rail j a)) = pairBill g p j := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma bill_nn (j : g.Rung) : 0 ≤ pairBill g p j := by
  exact add_nonneg
    (Finset.sum_nonneg (fun _ _ => p.nonneg _))
    (Finset.sum_nonneg (fun _ _ => p.nonneg _))

section Chain

variable (hp : ∀ a, 0 < g.cost a → distOn p (g.ends a) ≤ g.cost a)
include hp

private lemma hmove (i : g.Row) (x y : g.F.Site) :
    p.d (i, x) (i, y) ≤ g.fare x y :=
  hp (g.move (i, x, y)) (g.cost_pos _)

private lemma fits (t : Bool) (j : g.Rung) : g.F.Fits p (line g t j) :=
  fun x y => (hmove g p hp ..).trans (by exact_mod_cast g.fare_le x y)

private lemma bill_le (j : g.Rung) : pairBill g p j ≤ 2 * g.F.credit := by
  have row (t) : g.F.catalyst p (line g t j) ≤ g.F.credit := by
    calc
      _ ≤ ∑ _ : Fin c.k, 2 * (g.F.M : ℝ) := Finset.sum_le_sum fun i _ => by
        apply (fits g p hp t j ..).trans
        simp [g.F.cap_cost]
      _ = _ := by simp [EucFrame.credit]
  rw [two_mul]
  exact add_le_add (row _) (row _)

private lemma chain : g.F.Chain p (line g false) (line g true) where
  pair j := ⟨fits g p hp _ _, fits g p hp _ _, fun x => by
    rw [← Rat.cast_one]
    exact hp (g.link false (j, x)) (g.cost_pos _)⟩
  step i j eq x := by
    unfold line
    rw [show g.level i true = g.level j false from Fin.ext eq]
    apply (hmove g p hp ..).trans
    simp [Base.fare]
  closing i j hi hj x := by
    unfold line
    rw [show g.level i false = 0 from Fin.ext hi,
        show g.level j true = Fin.last _ from Fin.ext hj, ← Rat.cast_one]
    exact hp (g.link true (i, x)) (g.cost_pos _)

end Chain

/-- Frame edge inequality plus credit `y` for each bit of mark allowance. -/
lemma quote₁ : Quote g.market (g.order₁ f) (f.v * g.rate₁) := by
  constructor
  · refine mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr ?_) margin_pos.le)
    unfold EucFrame.credit
    norm_cast
    calc
      _ ≤ c.k * g.F.M := Nat.mul_le_mul_left _ g.F.le
      _ ≤ c.k * (2 * g.F.M) := Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ (by decide))
      _ ≤ 2 * (c.k * (2 * g.F.M)) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (g.F.h_pos.trans_le g.h_le)
  intro p y _ hp hy
  let r := line g false g.first
  let s := line g true g.first
  let payload := p.d (r g.F.center) (s g.F.center)
  let bill := pairBill g p g.first
  have edge : payload + g.h * bill ≤ g.rate₁ + c.k * y := by
    obtain ⟨a, h⟩ := g.valid.edge p r s ((chain g p hp).pair g.first)
    change payload + g.F.h * bill ≤ _ at h
    have probe : g.F.probe p r s a ≤ y := hy (g.bridge a) rfl
    have diff : 0 ≤ (g.h : ℝ) - g.F.h := sub_nonneg.mpr (by exact_mod_cast g.h_le)
    have pad : bill ≤ _ := bill_le g p hp g.first
    unfold rate₁
    linear_combination h + ((g.h : ℝ) - g.F.h) * pad + (c.k : ℝ) * probe
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  change f.v * payload + (∑ a, g.cap₁ f * distOn p (g.rail g.first a)) ≤
    f.v * g.rate₁ + ↑(c.k * f.v) * y
  rw [← Finset.mul_sum, bill_eq, cap₁]
  rw [← show bill = pairBill g p g.first from rfl]
  rw [Nat.cast_mul, Nat.cast_mul]
  linear_combination (f.v : ℝ) * edge

/-- Chain inequality, testing the direction maximizing summed diagonal lengths.
Rounding loss included in the excess term. -/
lemma quote₂ (C : g.Color) (safe : g.Safe f C) :
    Quote g.market (g.order₂ f C) ((f.v + (g.excess f : ℝ)) * g.rate₂) := by
  constructor
  · have := margin_pos (M := c.M)
    unfold rate₂ EucFrame.credit
    positivity
  intro p y _ hp _
  let test (a : Dir c.k) := ∑ j, distOn p (g.diag j a)
  let bill := ∑ j, pairBill g p j
  have bn : 0 ≤ bill := Finset.sum_nonneg fun _ _ => bill_nn ..
  have : Nonempty (Dir c.k) := ⟨false, 0, c.k_lower⟩
  obtain ⟨a, amax⟩ := Finite.exists_max test
  have cn : 0 ≤ test a := Finset.sum_nonneg fun _ _ => p.nonneg _
  have fair : c.k / (g.F.m : ℝ) * test a + g.F.h * bill ≤ g.rate₂ :=
    g.valid.chain p _ _ (chain g p hp) a
  let v := f.v + (g.excess f : ℝ)
  have vn : (f.v : ℝ) ≤ v := by simp [v]
  have sw : ∑ b, (g.stock f C b : ℝ) ≤ c.k / (g.F.m : ℝ) * v := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' (by exact_mod_cast g.F.m_pos)).mpr
    rw [Finset.mul_sum]
    unfold v
    exact_mod_cast safe
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type
    (α₁ := g.Rung)]
  change (∑ b, ∑ j, g.stock f C b * distOn p (g.diag j b))
      + (∑ j, ∑ b, g.cap₂ f * distOn p (g.rail j b)) ≤
    v * g.rate₂ + (↑(0 : ℕ)) * y
  simp only [← Finset.mul_sum, bill_eq, cap₂, Nat.cast_mul, Nat.cast_zero, zero_mul, add_zero]
  calc
    (∑ b, g.stock f C b * test b) + (f.v * (g.F.h : ℝ)) * bill
      ≤ (∑ b, g.stock f C b * test a) + (v * g.F.h) * bill := by
        gcongr with b
        exact amax b
    _ ≤ (c.k / (g.F.m : ℝ) * v) * test a + (v * g.F.h) * bill := by
      rw [← Finset.sum_mul]
      gcongr
    _ ≤ _ := by linear_combination v * fair

def meter (K : g.K₁ f) (H : g.K₂ f) : Meter :=
  fun i j => if i then (if j then H.hi.val else H.lo.val)
    else (if j then K.hi.val else K.lo.val)

lemma meter_le (K : g.K₁ f) (H : g.K₂ f) (i j) :
    g.meter f K H i j ≤ book₂ f := by
  unfold meter
  split_ifs
  · exact Nat.le_of_lt_succ H.hi.isLt
  · exact Nat.le_of_lt_succ H.lo.isLt
  · exact (Nat.le_of_lt_succ K.hi.isLt).trans (book_le f)
  · exact (Nat.le_of_lt_succ K.lo.isLt).trans (book_le f)

def credit :=
  g.F.credit * (2 * g.cap₁ f + g.F.m * (2 * (g.cap₂ f : ℝ)))

lemma system_credit :
    f.b * g.credit f = 2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f := by
  rw [g.capacity]
  simp only [credit, EucFrame.credit, layout]
  push_cast
  ring

private lemma rounding_nat : g.excess f *
    (g.F.h * (g.F.m * (2 * (c.k * (2 * g.F.M)))) + c.k * g.F.L + 1) ≤ f.w := by
  have hL := g.F.le.trans g.P_M
  have hx : g.F.h * (g.F.m * (2 * (c.k * (2 * g.F.M)))) + c.k * g.F.L + 1 ≤
      6 * g.P ^ 4 := by
    calc
      _ ≤ g.P * (g.P * (2 * (g.P * (2 * g.P)))) + g.P * g.P + 1 := by
        have := g.Fh_le
        have := g.P_M
        have := g.P_m
        have := g.P_k
        gcongr
      _ = 4 * g.P ^ 4 + g.P ^ 2 + 1 := by ring
      _ ≤ 4 * g.P ^ 4 + g.P ^ 4 + g.P ^ 4 :=
        Nat.add_le_add (Nat.add_le_add_left (g.P_pow (by decide)) _) (pow_pos g.P_pos _)
      _ = _ := by ring
  calc
    _ ≤ 2 * (g.P * g.lot f) * (6 * g.P ^ 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g.P_m)) hx
    _ = g.lot f * (12 * g.P ^ 5) := by ring
    _ ≤ g.lot f * (g.P * g.P ^ 5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_trans (by decide) g.P_min))
    _ = g.lot f * g.P ^ 6 := by ring
    _ ≤ g.lot f * g.P ^ shield 100 :=
      Nat.mul_le_mul_left _ (g.P_pow (by rw [shield_eq]; decide))
    _ ≤ _ := Nat.div_mul_le_self _ _

private lemma rounding : g.excess f * g.rate₂ ≤ f.w := by
  have margin : margin c.M ≤ 1 := by
    unfold Box.margin
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by
        norm_cast
        have hd : 0 < radixD c.M := by unfold radixD; positivity
        omega) |>.trans (by norm_num)
  unfold rate₂
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right margin _) (by positivity))
  unfold EucFrame.credit
  exact_mod_cast g.rounding_nat f

private lemma cancel :
    f.v * g.rate₁ + (f.v + (g.excess f : ℝ)) * g.rate₂ ≤
    g.credit f + 3 * (f.w : ℝ) := by
  have prod : f.v * margin c.M = f.w := by
    have hr : 0 < radixD c.M := by unfold radixD; positivity
    rw [margin, f.v_eq]
    push_cast
    field_simp
  have round := rounding g f
  unfold rate₂ at *
  unfold credit cap₁ cap₂ rate₁
  push_cast
  linear_combination round + 2 * prod

private lemma shrink (m : ℕ) (le : m ≤ g.cap * f.w) :
    (g.market.ε : ℝ) * m ≤ f.w := by
  have pos : 0 < g.cap := pow_pos (lt_of_lt_of_le (by decide) g.P_min) _
  change (↑((g.cap : ℚ)⁻¹) : ℝ) * m ≤ _
  push_cast
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  exact_mod_cast le

/-- Joint bill for each anchor. -/
lemma charge_pair (K : g.K₁ f) (H : g.K₂ f)
    (v₁ : (g.stamp₁ f).valid K) (v₂ : (g.stamp₂ f (g.color f K)).valid H) :
    charges g.market K + charges g.market H ≤ g.credit f +
      7 * (f.w : ℝ) + toll c * (ticks (g.meter f K H) : ℝ) := by
  apply le_trans (add_le_add
    ((g.sound₁ f).price K v₁ _ (g.quote₁ f))
    ((g.sound₂ f _).price H v₂ _ (g.quote₂ f _ (g.safe f K v₁))))
  suffices h : _ ≤ g.credit f +
      7 * (f.w : ℝ) + g.N * (ticks (g.meter f K H) : ℝ) from
    h.trans (by gcongr; exact g.N_small)
  have b₁ : (g.B₁ : ℝ) ≤ f.w := by exact_mod_cast g.B₁_small.trans (r_le_w f)
  have b₂ : (g.B₂ : ℝ) ≤ f.w := by exact_mod_cast g.B₂_small.trans (S_le_w f)
  have hd : f.w * g.P ^ shield 700 ≤ g.cap * f.w := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (g.P_pow (by rw [shield_eq, shield_eq]; decide))
  have s₁ := shrink g f (g.order₁ f).mass ((g.mass₁ f).trans hd)
  have s₂ := shrink g f (g.order₂ f (g.color f K)).mass ((g.mass₂ f _).trans hd)
  simp [ticks, meter]
  linear_combination cancel g f + s₁ + s₂ + b₁ + b₂

variable {w b : ℕ}

def traffic (K : Key g.Edge w b) (t : Bool) :=
  ∑ a : g.Track, (K.width (g.link t a)).val

def movement (K : Key g.Edge w b) : ℝ :=
  ∑ a : g.Move, (K.width (g.move a)).val * (g.fare a.2.1 a.2.2 : ℝ)

/-- Within-row cost plus link traffic (link unit cost 1);
bridges free as far as ordinary cost is concerned. -/
lemma split_charge (K : Key g.Edge w b) :
    charges g.market K = g.movement K + ↑(∑ t, g.traffic K t) := by
  change (∑ a, (K.width a).val * (g.cost a : ℝ)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type (α₁ := Bool)]
  simp [Base.cost, traffic]
  rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp

variable {c : Scale}

lemma s_lower (c : Scale) : c.s ≥ shield 1000000000000000000 * c.dT := by
  rw [shield_eq]; exact c.s_strong

abbrev Slot (f : Focus c) := Fin f.b
abbrev Perm (f : Focus c) := Equiv.Perm (Slot f)

abbrev Data.Book₁ (g : Data c) (f : Focus c) := Slot f → g.K₁ f
abbrev Data.Book₂ (g : Data c) (f : Focus c) := Slot f → g.K₂ f

variable {I A : Type} [Fintype I] {w b : ℕ}

def exponent (K : I → Key A w b) : ℤ := ∑ i, (K i).exponent.val

lemma exponent_le (K : I → Key A w b) :
    (exponent K).natAbs ≤ Nat.card I * b := by
  unfold exponent
  apply (Int.natAbs_sum_le ..).trans
  rw [Nat.card_eq_fintype_card]
  exact cost_sum (fun i => (K i).exponent.bound)

namespace Data
variable (g : Data c) (f : Focus c) (K : g.Book₁ f) (H : g.Book₂ f)

/-- Traffic in one family (links or closures). -/
def flow (t : Bool) :=
  ∑ i, (g.traffic (K i) t + g.traffic (H i) t)

def transport := ∑ t, g.flow f K H t

/-- A dyadic scale gap absorbs two copies of the larger register. -/
lemma double_book : f.b * book₂ f + f.b * book₂ f ≤ boxScore f := by
  have h : 2 * c.S ^ shield 1000 ≤ c.s := by
    rw [c.s_eq, c.S_eq, shield_eq, ← pow_mul, mul_comm, ← pow_succ]
    apply Scale.expLe
    have h₁ := c.levels.s
    have hs := c.S_eq
    have hd := c.levels.ds
    have hr := c.levels.r
    have hr₀ := c.levels.r0
    have hm := c.levels.m
    omega
  calc
    _ = f.hop * (2 * c.S ^ shield 1000) := by unfold Focus.hop book₂; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

lemma exponent_bounded :
    (exponent K + exponent H).natAbs ≤ boxScore f := by
  apply (Int.natAbs_add_le ..).trans
  apply (Nat.add_le_add (exponent_le K) (exponent_le H)).trans
  simp only [Slot, Nat.card_fin]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (book_le f)) _).trans (double_book f)

lemma log_bounded (i j : Bool) :
    (∑ s, g.meter f (K s) (H s) i j) ≤ boxScore f := by
  apply (cost_sum (fun s => g.meter_le f (K s) (H s) i j)).trans
  rw [Fintype.card_fin]
  exact (Nat.le_add_right _ _).trans (double_book f)

lemma track_card : Fintype.card g.Track ≤ c.r0 ^ 2 := by
  have h : Fintype.card g.F.Site ≤ g.P := by
    simpa only [Nat.card_eq_fintype_card] using g.P_site
  rw [Fintype.card_prod, Fintype.card_fin, sq]
  exact Nat.mul_le_mul (g.P_m.trans g.P_upper) (h.trans g.P_upper)

lemma traffic_le {z : ℕ} (Q : Key g.Edge (spool f) z) (t : Bool) :
    g.traffic Q t ≤ c.r0 ^ 2 * spool f := by
  unfold traffic
  apply (cost_sum (fun a => Nat.le_of_lt_succ (Q.width (g.link t a)).isLt)).trans
  exact Nat.mul_le_mul_right _ g.track_card

lemma flow_le (t : Bool) :
    g.flow f K H t ≤ f.b * (2 * (c.r0 ^ 2 * spool f)) := by
  unfold flow
  rw [two_mul]
  have h := cost_sum (fun i => Nat.add_le_add (g.traffic_le f (K i) t)
    (g.traffic_le f (H i) t))
  simpa only [Slot, Fintype.card_fin] using h

lemma transport_le :
    g.transport f K H ≤ f.hop * (4 * c.r0 ^ 1002) := by
  unfold transport
  apply (cost_sum (g.flow_le f K H)).trans
  rw [Fintype.card_bool, spool, shield_eq, Focus.hop]
  exact le_of_eq (by ring)

lemma room_bounded : 32 + g.transport f K H / f.hop ≤ slots c := by
  have hP := g.P_min.trans g.P_upper
  have hr : 0 < c.r0 := r0_pos c
  have he : 32 ≤ c.r0 ^ 1002 :=
    (le_trans (by decide) hP).trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 32 + 4 * c.r0 ^ 1002 := Nat.add_le_add_left
      (Nat.div_le_of_le_mul (g.transport_le f K H)) _
    _ ≤ 5 * c.r0 ^ 1002 := by omega
    _ ≤ c.r0 * c.r0 ^ 1002 := Nat.mul_le_mul_right _ (le_trans (by decide) hP)
    _ = c.r0 ^ 1003 := by rw [mul_comm, ← pow_succ]
    _ ≤ slots c := by
      unfold slots
      rw [shield_eq]
      exact Nat.pow_le_pow_right hr (by decide)

/-- Combined exponent and counters. -/
def score : BoxScore f where
  exp := ⟨exponent K + exponent H, g.exponent_bounded f K H⟩
  room := ⟨32 + g.transport f K H / f.hop, Nat.lt_succ_of_le (g.room_bounded f K H)⟩
  log := fun i j => ⟨∑ s, g.meter f (K s) (H s) i j, Nat.lt_succ_of_le (g.log_bounded f K H i j)⟩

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
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/{Seal,Pins,Panel,Coeff,Transfer,Price}.lean.
The proofs use the registered circuit, cost, and budget interfaces and explicit dyadic estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix
open scoped Classical

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

private lemma cast_sign_box {R ι : Type*} [CommRing R] (t : Finset ι) (f : ι → SignType) :
    ((∏ i ∈ t, f i : SignType) : R) = ∏ i ∈ t, (f i : R) :=
  map_prod SignType.castHom f t

private lemma norm_contact {c : Scale} (l : Layout c) (t : TipV3 c.k) :
    ‖l.contact t‖ = l.M := by
  rw [Layout.contact, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rcases t with ⟨b, j⟩
  cases b <;> simp [poleV3]

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def check (P : Prop) : SignType := if P then 1 else 0

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma check_yes {P : Prop} (h : P) : check P = 1 := ite_eq_left h
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma check_no {P : Prop} (h : ¬P) : check P = 0 := ite_eq_right h

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma check_ne {P : Prop} : check P ≠ 0 ↔ P := by simp [check]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma check_cast (P : Prop) [Decidable P] :
    (check P : ℚ) = if P then 1 else 0 := by by_cases h : P <;> simp [check, h]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma check_pair (P Q : Prop) : check P * check Q = check (P ∧ Q) := by
  by_cases h : P <;> simp [check, h]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma check_prod {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, check (P i) = check (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [check, h]
  obtain ⟨i, ni⟩ := not_forall.mp h
  rw [check_no h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (check_no ni)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev Stack (A : Type) (w : ℕ) := A → Bool → Bits w

variable {D A : Type} {w b : ℕ}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Tied (K : Key A w b) (Y : Stack A w) (a : A) : Prop :=
  ∀ i : Fin w, i.val < (K.width a).val → Y a false i = Y a true i

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def double {K : Key A w b} (y : Load K) : Stack A w := fun a _ => pad y a

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma double_inj (K : Key A w b) : Function.Injective (double (K := K)) := by
  intro y z h
  funext a i
  have eq := congrFun (congrFun (congrFun h a) false) ⟨i.val, by omega⟩
  simpa [double, pad, i.isLt] using eq

variable (M : Market)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Trim (s : M.S) (K : Key M.A w b) (Y : Stack M.A w) : Prop :=
  ∀ a t, M.edge a t = s → ∀ i : Fin w, (K.width a).val ≤ i.val → Y a t i = false

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma trim_double {K : Key M.A w b} (y : Load K) (s : M.S) : Trim M s K (double y) := by
  intro a t _ i le
  simp [double, pad, le]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma trim_range (K : Key M.A w b) (Y : Stack M.A w)
    (trim : ∀ s, Trim M s K Y) (tie : ∀ a, Tied K Y a) : ∃ y : Load K, double y = Y := by
  refine ⟨fun a i => Y a false ⟨i.val, by omega⟩, ?_⟩
  funext a t i
  unfold double pad
  split
  · cases t
    · rfl
    · exact tie a i ‹_›
  · exact (trim _ a t rfl i (by omega)).symm

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def feed (s : M.S) (Y : Stack M.A w) (a : M.A) : Bits w :=
  if M.edge a false = s then Y a false
  else if M.edge a true = s then Y a true else fun _ => false

variable (r : Request M.S D) (F : Form M.S M.A r.width w b)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def demandAt (s : M.S) (x : Pins r.width) : Pins r.width :=
  fun i t => if r.edge i t = s then x i t else fun _ => false

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def signet (s : M.S) (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) : SignType :=
  check (Trim M s K Y) *
    F.sign s K (demandAt M r s x) (fun a => feed M s Y a)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma signet_local (s : M.S) (K : Key M.A w b)
    {x x' : Pins r.width} {Y Y' : Stack M.A w}
    (hx : ∀ i t, r.edge i t = s → x i t = x' i t)
    (hy : ∀ a t, M.edge a t = s → Y a t = Y' a t) :
    signet M r F s K x Y = signet M r F s K x' Y' := by
  have ht : Trim M s K Y = Trim M s K Y' := by
    apply propext
    unfold Trim
    refine forall_congr' fun a => forall_congr' fun t => forall_congr' fun h => ?_
    rw [hy _ _ h]
  have hd : demandAt M r s x = demandAt M r s x' := by
    funext i t
    unfold demandAt
    split
    · exact hx _ _ ‹_›
    · rfl
  have hf : feed M s Y = feed M s Y' := by
    funext a
    unfold feed
    split_ifs <;> first | rfl | exact hy _ _ ‹_›
  unfold signet
  rw [ht, hd, hf]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def signetCost (w k : ℕ) :=
  2 ^ 20 * (k + (1 + Nat.card M.A) * (1 + w) * (1 + Nat.clog 2 w))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def bare (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) :=
  check (F.valid K) * ∏ s, signet M r F s K x Y

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def shut (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) :=
  bare M r F K x Y * check (∀ a, Tied K Y a)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def collect (x : Pins r.width) (K : Key M.A w b) : ℚ :=
  2 ^ K.exponent.val * ∑ Y, (shut M r F K x Y : ℚ)

variable [Fintype D] {N L H B : ℕ}
  (sound : Sound M r N L H B F)
include sound

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma signet_double (s : M.S) {K} (v : F.valid K) (x : Pins r.width) (y : Load K) :
    signet M r F s K x (double y) = F.digit K x y s := by
  rw [signet, check_yes (trim_double M y s), one_mul]
  let z : Load K := fun a => if ∃ t, M.edge a t = s then y a else fun _ => false
  have feed_eq : (fun a => feed M s (double y) a) = pad z := by
    funext a i
    by_cases h : M.edge a false = s <;> by_cases j : M.edge a true = s <;>
      simp [feed, h, j, double, pad, z]
  rw [feed_eq]
  apply sound.locality s K v (demandAt M r s x) x z y
  · intro i t h; exact ite_eq_left h
  · intro a t h; exact ite_eq_left ⟨t, h⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma collect_valid (x : Pins r.width) (K) (v : F.valid K) :
    collect M r F x K = F.ticket K x := by
  symm
  unfold Form.ticket collect
  congr 1
  apply Fintype.sum_of_injective double (double_inj K)
  · intro Y out
    suffices shut M r F K x Y = 0 by simp [this]
    by_contra nz
    simp only [shut, bare, signet, mul_ne_zero_iff, check_ne, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left] at nz
    exact out (trim_range M K Y (fun s => (nz.1.2 s).1) nz.2)
  · intro y
    have tie : ∀ a, Tied K (double y) a := fun _ _ _ => rfl
    simp [shut, bare, check_yes tie, check_yes v,
      fun s => signet_double M r F sound s v x y, cast_sign_box]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma collect_tests (x : Pins r.width) (t : Key M.A w b → ℚ) :
    ∑ K, collect M r F x K * t K = ∑ K : F.Choice, F.ticket K.val x * t K.val := by
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro K out
    have inv : ¬ F.valid K := fun h => out ⟨⟨K, h⟩, rfl⟩
    simp [collect, shut, bare, check_no inv]
  · intro K
    rw [collect_valid M r F sound x _ K.property]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma collect_total (x : Pins r.width) : ∑ K, collect M r F x K = ask x := by
  simpa [sound.total] using collect_tests M r F sound x (fun _ => 1)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma collect_balance (x : Pins r.width) :
    BalanceV3 L H (N * r.mass) (fun K => K.lo.val) (fun K => K.hi.val)
      (collect M r F x) :=
  (sound.balance x).transfer fun t =>
    collect_tests M r F sound x (fun K => t K.lo.val K.hi.val)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def weld {I J : Type} (A : I ⊕ J → Type)
    (x : ∀ i, A (.inl i)) (y : ∀ j, A (.inr j)) : ∀ k, A k :=
  Sum.rec x y

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev Input := BoxInput g.layout f

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def port :
    (Slot f × ((Bool × Fin (g.cap₁ f)) ⊕ (g.Rung × Bool × Fin (g.cap₂ f)))) ≃
    Fin (g.layout.capacity f) :=
  Fintype.equivOfCardEq (by simp [Slot, Base.Rung, g.capacity])

variable (x : g.Input f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def cat₁ (s : Slot f) (a : Dir c.k) (t : Bool) : Bits (g.cap₁ f) :=
  fun i => x.2 (!t, a.2) (g.port f (s, .inl (a.1, i)))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def cat₂ (s : Slot f) (j : g.Rung) (a : Dir c.k) (t : Bool) : Bits (g.cap₂ f) :=
  fun i => x.2 (!t, a.2) (g.port f (s, .inr (j, a.1, i)))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Paired₁ := ∀ s a, g.cat₁ f x s a false = g.cat₁ f x s a true
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Paired₂ := ∀ s j a, g.cat₂ f x s j a false = g.cat₂ f x s j a true

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma rail_eq :
    returnRailV3 x.2 = (check (g.Paired₁ f x) : ℚ) * check (g.Paired₂ f x) := by
  rw [returnRailV3, ← SignType.coe_mul, check_pair, check_cast]
  have h : (∀ i, x.2 (false, i) = x.2 (true, i)) ↔ g.Paired₁ f x ∧ g.Paired₂ f x := by
    constructor
    · intro h
      constructor
      · intro s a
        funext i
        exact congrFun (h a.2).symm _
      · intro s j a
        funext i
        exact congrFun (h a.2).symm _
    · rintro ⟨h, p⟩ i
      funext w
      obtain ⟨⟨s, ⟨b, t⟩ | ⟨j, b, t⟩⟩, rfl⟩ := (g.port f).surjective w
      · exact congrFun (h s (b, i)).symm t
      · exact congrFun (p s j (b, i)).symm t
  simp only [h]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev Pocket :=
  Bits f.v × (Fin c.k → Bool → Bits (g.cap₁ f))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def pocket (t : Bool) (s : Slot f) : g.Pocket f :=
  (if t then x.1.tgt s else x.1.src s, fun i r => g.cat₁ f x s (t, i) r)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def pack₁ (p : Bool → g.Pocket f) : Pins (g.order₁ f).width :=
  weld (fun i => Bool → Bits ((g.order₁ f).width i))
    (fun _ t => (p t).1)
    (fun a => (p a.1).2 a.2)

variable (π : Perm f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def pins₁ (s : Slot f) : Pins (g.order₁ f).width :=
  g.pack₁ f fun b => g.pocket f x b (bif b then π s else s)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Matches : Prop := x.1.dst = π

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma ask_prod {I D : Type} [Fintype I] {w : I → D → ℕ}
    (pins : ∀ i, Pins (w i)) :
    ∏ i, ask (pins i) = (check (∀ i d, pins i d false = pins i d true) : ℚ) := by
  rw [← check_prod, cast_sign_box]
  simp only [check_cast, ask]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma ask₁ (h : g.Matches f x π) :
    ∏ s, ask (g.pins₁ f x π s) = x.1.eval * check (g.Paired₁ f x) := by
  rw [ask_prod, Call.eval, ← check_cast, ← SignType.coe_mul, check_pair]
  congr 2
  apply propext
  unfold Call.Valid
  rw [show x.1.dst = _ from h]
  constructor
  · intro e
    refine ⟨⟨π.bijective, fun i => (e i (.inl ())).symm⟩, ?_⟩
    rintro s ⟨_ | _, i⟩
    · exact e s (.inr (false, i))
    · obtain ⟨s, rfl⟩ := π.surjective s
      exact e s (.inr (true, i))
  · rintro ⟨⟨_, pay⟩, cat⟩ s (a | a)
    · exact (pay s).symm
    · exact cat _ _

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev Board := Stack g.Edge (spool f)
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev Rolls := Slot f → g.Board f

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def frag (K : g.K₁ f) (a : Dir c.k) (j : g.Rung)
    (z : Bits (spool f)) (i : ℕ) : Bool :=
  let w := j.val + g.F.m * i
  if h : w < spool f then
    if w < g.beam f K a then z ⟨w, h⟩ else false
  else false

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev Keys (b : ℕ) := Slot f → Key g.Edge (spool f) b

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Bridges {b : ℕ} (K : g.Keys f b) (Y : g.Rolls f) : Prop :=
  ∀ s a, Tied (K s) (Y s) (g.bridge a)

variable (K : g.Book₁ f) (Y : g.Rolls f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def received (s : Slot f) := g.color f (K (π.symm s))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def step : Perm f :=
  π.trans (matchColor (g.received f π K) (fun i => g.color f (K i)))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma step_color (s : Slot f) :
    g.color f (K (g.step f π K s)) = g.color f (K s) := by
  have count (z : g.Color) :
      pop (fun i => g.received f π K i = z) = pop (fun i => g.color f (K i) = z) :=
    Nat.card_congr (π.symm.subtypeEquiv fun _ => Iff.rfl)
  refine (matchColor_eq _ _ count (π s)).trans ?_
  simp [received]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma step_pow_color (j : ℕ) (s : Slot f) :
    g.color f (K ((g.step f π K ^ j) s)) = g.color f (K s) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, g.step_color, ih]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def sample (s : Slot f) (a : Dir c.k) (j : g.Rung) (t : Bool) : ℕ → Bool :=
  let i := (g.step f π K ^ j.val) s
  g.frag f (K i) a j (Y i (g.bridge a) t)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def pins₂ (s : Slot f) :
    Pins (g.order₂ f (g.color f (K s))).width :=
  weld (fun i => Bool → Bits ((g.order₂ f (g.color f (K s))).width i))
    (fun p t w => g.sample f π K Y s p.1 p.2 t w.val)
    (fun p =>
      let i := (g.step f π K ^ (g.level p.1 p.2.1).val) s
      g.cat₂ f x i p.1 p.2)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma sample_bridges (ac : g.Bridges f K Y) (s a j w) :
    g.sample f π K Y s a j false w = g.sample f π K Y s a j true w := by
  simp only [sample, frag]
  split_ifs with h hw
  · exact ac _ _ _ hw
  · rfl
  · rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma bridges_sample (v : g.Valid₁ f K)
    (e : ∀ s a j w, w < g.stock f (g.color f (K s)) a →
      g.sample f π K Y s a j false w = g.sample f π K Y s a j true w) :
    g.Bridges f K Y := by
  intro i a b h
  change b.val < g.beam f (K i) a at h
  let j : g.Rung := ⟨Nat.mod b.val g.F.m, Nat.mod_lt _ g.F.m_pos⟩
  let w := b.val / g.F.m
  have num : j.val + g.F.m * w = b.val := Nat.mod_add_div ..
  obtain ⟨s, rfl⟩ := (g.step f π K ^ j.val).surjective i
  have bound : w < g.stock f (g.color f (K s)) a := by
    rw [← g.step_pow_color f π K j.val s]
    apply (Nat.div_lt_iff_lt_mul g.F.m_pos).mpr
    rw [mul_comm]
    exact h.trans_le (g.stocked f _ (v _) a)
  simpa [sample, frag, num, b.isLt, h] using e s a j w bound

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma ask₂ (v : g.Valid₁ f K) :
    ∏ s, ask (g.pins₂ f x π K Y s) =
      (check (g.Bridges f K Y) : ℚ) * check (g.Paired₂ f x) := by
  rw [ask_prod, ← SignType.coe_mul, check_pair]
  congr 2
  apply propext
  constructor
  · intro e
    constructor
    · apply g.bridges_sample f π K Y v
      intro s a j w le
      exact congrFun (e s (.inl (a, j))) ⟨w, le⟩
    · intro i j a
      obtain ⟨s, rfl⟩ := (g.step f π K ^ (g.level j a.1).val).surjective i
      exact e s (.inr (j, a))
  · rintro ⟨ac, cat⟩ s (p | p)
    · funext w
      exact g.sample_bridges f π K Y ac s p.1 p.2 w.val
    · exact cat _ _ _

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
structure Layer (D : Type) (b : ℕ) where
  r : Slot f → Request g.Vertex D
  F : ∀ i, Form g.Vertex g.Edge (r i).width (spool f) b

variable {b : ℕ}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Frames (K : g.Keys f b) (Y : g.Rolls f) : Prop :=
  ∀ i a, Tied (K i) (Y i) (g.move a)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Links (K : g.Keys f b) (Y : g.Rolls f) (t : Bool) : Prop :=
  ∀ i a, Tied (K i) (Y i) (g.link t a)

namespace Layer
variable {D : Type} {g f}
variable (l : g.Layer f D b)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev Assign := ∀ i, Pins (l.r i).width

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Legal (K : g.Keys f b) : Prop := ∀ i, (l.F i).valid (K i)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def panel (z : l.Assign) (K : g.Keys f b) (Y : g.Rolls f) : SignType :=
  check (l.Legal K) *
  (∏ s, ∏ i, signet g.market (l.r i) (l.F i) s (K i) (z i) (Y i)) *
  check (g.Frames f K Y) *
  check (∀ t, g.Links f K Y t)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def closed (z : l.Assign) (K : g.Keys f b) : ℚ :=
  ∏ i, collect g.market (l.r i) (l.F i) (z i) (K i)

variable (z : l.Assign) (K : g.Keys f b)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma panel_zero (Y) (inv : ¬ l.Legal K) : l.panel z K Y = 0 := by
  simp [panel, check_no inv]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma panel_shut (Y) :
    l.panel z K Y * check (g.Bridges f K Y) =
    ∏ i, shut g.market (l.r i) (l.F i) (K i) (z i) (Y i) := by
  have ties :
      (∀ i a, Tied (K i) (Y i) a) ↔
      g.Frames f K Y ∧ (∀ t, g.Links f K Y t) ∧ g.Bridges f K Y := by
    constructor
    · intro h; exact ⟨fun _ _ => h _ _, fun _ _ _ => h _ _, fun _ _ => h _ _⟩
    · rintro ⟨m, v, b⟩ i ((a | ⟨t, a⟩) | a)
      · exact m i a
      · exact v t i a
      · exact b i a
  rw [panel, Finset.prod_comm]
  simp only [shut, bare, Legal, Finset.prod_mul_distrib, mul_assoc,
    check_prod, check_pair, ties, and_assoc]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma exp_sum {I : Type} (s : Finset I) (x : I → ℤ) :
    ∏ i ∈ s, (2 : ℚ) ^ x i = 2 ^ (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ (by norm_num)]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma collect_flex {D : Type} (M : Market) (r : Request M.S D)
    {w b : ℕ} (F : Form M.S M.A r.width w b) (k) (x)
    [Fintype (Stack M.A w)] :
    collect M r F x k = 2 ^ k.exponent.val * ∑ y, (shut M r F k x y : ℚ) := by
  unfold collect
  congr 3
  exact Subsingleton.elim ..

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma close_eq :
    2 ^ exponent K *
      (∑ Y, (l.panel z K Y : ℚ) * check (g.Bridges f K Y)) =
    l.closed z K := by
  unfold closed
  simp only [collect_flex]
  rw [Finset.prod_mul_distrib, exp_sum, Fintype.prod_sum]
  simp only [← SignType.coe_mul, l.panel_shut, cast_sign_box, exponent]

variable [Fintype D] {N L H B : ℕ}
  (s : ∀ i, Sound g.market (l.r i) N L H B (l.F i))
include s

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma total : ∑ K, l.closed z K = ∏ i, ask (z i) := by
  simpa only [closed, fun i => collect_total _ _ _ (s i) (z i)] using
    (Fintype.prod_sum (fun i => collect g.market (l.r i) (l.F i) (z i))).symm

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma balance :
    BalanceV3 L H (∑ i, N * (l.r i).mass)
      (fun K => ∑ i, (K i).lo.val) (fun K => ∑ i, (K i).hi.val)
      (l.closed z) :=
  BalanceV3.pi (fun i => collect_balance _ _ _ (s i) (z i))

end Layer

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev outer : g.Layer f (Demand₁ c.k) (book₁ f) where
  r _ := g.order₁ f
  F _ := g.stamp₁ f

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
abbrev inner (K : g.Book₁ f) : g.Layer f g.Demand₂ (book₂ f) where
  r i := g.order₂ f (g.color f (K i))
  F i := g.stamp₂ f (g.color f (K i))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma inner_eq (K : g.Book₁ f) (z : (g.inner f K).Assign) (H : g.Book₂ f) :
    2 ^ exponent H * (∑ Z, ((g.inner f K).panel z H Z : ℚ)) =
      (g.inner f K).closed z H := by
  rw [← Layer.close_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro Z _
  by_cases v : (g.inner f K).Legal H
  · have ties : g.Bridges f H Z := by
      intro i a j h
      rw [g.no_bridge f _ _ (v i) a] at h
      omega
    simp [check_yes ties]
  · simp [Layer.panel_zero _ z H Z v]

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def ink (x : g.Input f) (π : Perm f) (K : g.Book₁ f) (H : g.Book₂ f)
    (Y Z : g.Rolls f) : SignType :=
  (g.outer f).panel (g.pins₁ f x π) K Y *
  (g.inner f K).panel (g.pins₂ f x π K Y) H Z

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def raw (x : g.Input f) (π : Perm f) (K : g.Book₁ f) (H : g.Book₂ f) : ℚ :=
  ∑ Y, ∑ Z, (g.ink f x π K H Y Z : ℚ)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def coeff (s : BoxScore f) (x : g.Input f) : ℚ :=
  ∑ π, ∑ K, ∑ H, if g.Matches f x π ∧ s = g.score f K H then g.raw f x π K H else 0

variable (x : g.Input f) (π : Perm f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma coeff_matches (h : g.Matches f x π) (s) :
    g.coeff f s x =
      ∑ K, ∑ H, if s = g.score f K H then g.raw f x π K H else 0 := by
  unfold coeff
  rw [Fintype.sum_eq_single π]
  · simp [h]
  · intro j ne
    have : ¬ g.Matches f x j := by
      intro u
      apply ne
      exact DFunLike.coe_injective (u.symm.trans h)
    simp [this]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma coeff_bad (no : ¬ Function.Bijective x.1.dst) (s) : g.coeff f s x = 0 := by
  have nj (π) : ¬ g.Matches f x π := by
    intro h
    apply no
    rw [show x.1.dst = _ from h]
    exact π.bijective
  simp [coeff, nj]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma has_perm (h : Function.Bijective x.1.dst) : ∃ π, g.Matches f x π :=
  ⟨Equiv.ofBijective x.1.dst h, rfl⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def weighted (K : g.Book₁ f) (H : g.Book₂ f) :=
  2 ^ (g.score f K H).exp.val * g.raw f x π K H

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma coeff_tests (h : g.Matches f x π) (t : BoxScore f → ℚ) :
    ∑ s, 2 ^ s.exp.val * g.coeff f s x * t s =
    ∑ K, ∑ H, g.weighted f x π K H * t (g.score f K H) := by
  simp only [g.coeff_matches _ _ _ h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.sum_comm]
  simp [mul_ite, ite_mul, weighted]

variable (K : g.Book₁ f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def slice (Y : g.Rolls f) : ℚ :=
  2 ^ exponent K * ((g.outer f).panel (g.pins₁ f x π) K Y : ℚ)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma weighted_eq (H) :
    g.weighted f x π K H =
      ∑ Y, g.slice f x π K Y * (g.inner f K).closed (g.pins₂ f x π K Y) H := by
  unfold weighted raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← g.inner_eq]
  simp only [slice, ink, SignType.coe_mul, ← Finset.mul_sum, score]
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma integrate :
    ∑ H, g.weighted f x π K H =
    check (g.Paired₂ f x) * (g.outer f).closed (g.pins₁ f x π) K := by
  simp only [g.weighted_eq]
  rw [Finset.sum_comm, ← Layer.close_eq, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← Finset.mul_sum, Layer.total _ _ (fun i => g.sound₂ f _), slice]
  by_cases v : g.Valid₁ f K
  · rw [g.ask₂ _ _ _ _ _ v]
    ring
  · rw [Layer.panel_zero (g.outer f) _ K Y v]
    simp

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem total :
    ∑ s, 2 ^ s.exp.val * g.coeff f s x = x.1.eval * returnRailV3 x.2 := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨π, m⟩ := g.has_perm f x h
    have eq := g.coeff_tests f x π m (fun _ => 1)
    simp only [mul_one, g.integrate] at eq
    rw [eq, ← Finset.mul_sum, Layer.total _ _ (fun _ => g.sound₁ f),
      g.ask₁ _ _ _ m, g.rail_eq]
    ring
  · simp [g.coeff_bad _ _ h, Call.eval, show ¬ x.1.Valid from fun e => h e.1]

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data
variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_chain (c : Scale) : c.r0 ≤ c.r ∧ c.r ≤ c.S ∧ c.S ≤ c.s := by
  have v := c.levels
  refine ⟨?_, ?_, ?_⟩
  · rw [c.r0_eq, c.r_eq]
    apply Scale.expLe
    have := v.r
    omega
  · rw [c.r_eq, c.S_eq]
    apply Scale.expLe
    have := v.ds
    omega
  · rw [c.s_eq]
    exact Nat.lt_two_pow_self.le

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_twice {a x d : ℕ} (p : 2 ≤ a) (m : ℕ)
    (h : x ≤ d * a ^ m) (y : ℕ) (j : y ≤ d * a ^ m) :
    x + y ≤ d * a ^ (m + 1) := by
  rw [pow_succ, ← mul_assoc]
  exact (Nat.add_le_add h j).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ p))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_grow {a x d m n : ℕ} (p : 0 < a)
    (h : x ≤ d * a ^ m) (j : m ≤ n) : x ≤ d * a ^ n :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p j))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma bEdgeSize : Nat.card g.Edge ≤ c.r0 ^ 6 := by
  have low := g.P_min.trans g.P_upper
  have v := g.P_m.trans g.P_upper
  have w := g.P_site.trans g.P_upper
  have t := g.P_k.trans g.P_upper
  have h0 : 0 < c.r0 := by omega
  have h2 : 2 ≤ c.r0 := by omega
  have u : g.F.m + 1 ≤ c.r0 ^ 2 := by
    rw [sq]; exact (show g.F.m + 1 ≤ c.r0 * 2 by omega).trans (Nat.mul_le_mul_left _ h2)
  have a : Nat.card g.Move ≤ c.r0 ^ 4 := by
    rw [Base.Move, Nat.card_prod, Base.Row, Nat.card_fin, Nat.card_prod]
    exact (Nat.mul_le_mul u (Nat.mul_le_mul w w)).trans (by ring_nf; exact le_rfl)
  have b : Nat.card (Bool × g.Track) ≤ c.r0 ^ 4 := by
    rw [Nat.card_prod, show Nat.card Bool = 2 by simp, Base.Track, Nat.card_prod, Base.Rung, Nat.card_fin]
    exact (Nat.mul_le_mul h2 (Nat.mul_le_mul v w)).trans
      ((show c.r0 * (c.r0 * c.r0) = c.r0 ^ 3 by ring).le.trans
       (Nat.pow_le_pow_right h0 (by decide)))
  have z : Nat.card (Dir c.k) ≤ c.r0 ^ 4 := by
    rw [Dir, Nat.card_prod, show Nat.card Bool = 2 by simp, Nat.card_fin]
    exact (Nat.mul_le_mul h2 t).trans ((sq _).symm.le.trans (Nat.pow_le_pow_right h0 (by decide)))
  rw [Base.Edge, Nat.card_sum, Base.Path, Nat.card_sum]
  exact (Nat.add_le_add (Nat.add_le_add a b) z).trans (by
    rw [show c.r0 ^ 6 = c.r0 ^ 4 * c.r0 ^ 2 from pow_add _ 4 2]
    have := h2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have le : 3 ≤ c.r0 ^ 2 := (show 3 ≤ c.r0 by omega).trans (Nat.le_self_pow (by decide) _)
    exact (show c.r0 ^ 4 + c.r0 ^ 4 + c.r0 ^ 4 ≤ c.r0 ^ 4 * 3 by omega).trans
      (Nat.mul_le_mul_left _ le))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_code (x : ℕ) (hx : x ≤ c.S) :
    2 * (f.w * x ^ shield 1000) + 1 ≤ 2 ^ (1200 * f.d) := by
  have small := (b_chain c).2.2
  have hd : 0 < f.d := c.s_pos.trans_le f.d_low
  have H : f.d ≤ 2 ^ f.d := Nat.lt_two_pow_self.le
  have J := f.d_low.trans H
  have K := hx.trans (small.trans J)
  have bound : f.w * x ^ shield 1000 ≤ 2 ^ (1105 * f.d) := by
    rw [f.w_eq, shield_eq, shield_eq]
    refine (Nat.mul_le_mul (Nat.mul_le_mul H (Nat.pow_le_pow_left J _)) (Nat.pow_le_pow_left K _)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Scale.expLe (by omega)
  have last : 2 ^ (1105 * f.d + 2) ≤ (2 : ℕ) ^ (1200 * f.d) := Scale.expLe (by omega)
  rw [pow_add] at last
  have hp : 0 < (2 : ℕ) ^ (1105 * f.d) := by positivity
  omega

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma bKeyWidth (x : ℕ) (hx : x ≤ c.S) :
    width (Key g.Edge (spool f) (f.w * x ^ shield 1000)) ≤ f.d * c.r0 ^ 9 := by
  let b := f.w * x ^ shield 1000
  have chain := b_chain c
  have h := b_code f x hx
  have p := b_code f c.r0 (chain.1.trans chain.2.1)
  have hf : Nat.clog 2 (spool f + 1) ≤ 1200 * f.d :=
    Nat.clog_le_of_le_pow ((show spool f + 1 ≤ 2 * spool f + 1 by omega).trans p)
  have hb : Nat.clog 2 (b + 1) ≤ 1200 * f.d :=
    Nat.clog_le_of_le_pow ((show b + 1 ≤ 2 * b + 1 by omega).trans h)
  have hz : Nat.clog 2 (2 * b + 1) ≤ 1200 * f.d := Nat.clog_le_of_le_pow h
  change width ((g.Edge → Fin (spool f + 1)) × Signed b × Fin (b + 1) × Fin (b + 1)) ≤ _
  rw [width_prod, width_prod, width_prod, width_fun, width_fin,
    show width (Signed b) = Nat.clog 2 (2 * b + 1) from width_fin _, width_fin]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.add_le_add hz (Nat.add_le_add hb hb))).trans ?_
  have low := g.P_min.trans g.P_upper
  have bit : 1200 ≤ c.r0 ^ 2 :=
    (show 1200 ≤ 1024 ^ 2 by decide).trans (Nat.pow_le_pow_left low _)
  have fine : Nat.card g.Edge + 3 ≤ c.r0 ^ 7 := by
    have edge := g.bEdgeSize
    have pos : 3 ≤ c.r0 ^ 6 := (show 3 ≤ c.r0 by omega).trans (Nat.le_self_pow (by decide) _)
    exact (show Nat.card g.Edge + 3 ≤ c.r0 ^ 6 * 2 by omega).trans
      ((Nat.mul_le_mul_left _ (show 2 ≤ c.r0 by omega)).trans (pow_succ c.r0 6).symm.le)
  calc
    _ = (Nat.card g.Edge + 3) * (1200 * f.d) := by ring
    _ ≤ c.r0 ^ 7 * (c.r0 ^ 2 * f.d) := Nat.mul_le_mul fine (Nat.mul_le_mul_right _ bit)
    _ = f.d * c.r0 ^ 9 := by ring

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma bBookOne : width (g.Book₁ f) ≤ f.b * (f.d * c.r0 ^ 9) := by
  change width (Fin f.b → g.K₁ f) ≤ _
  rw [width_fun, Nat.card_fin]
  exact Nat.mul_le_mul_left _ (bKeyWidth g f c.r (b_chain c).2.1)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma bBookTwo : width (g.Book₂ f) ≤ f.b * (f.d * c.r0 ^ 9) := by
  change width (Fin f.b → g.K₂ f) ≤ _
  rw [width_fun, Nat.card_fin]
  exact Nat.mul_le_mul_left _ (bKeyWidth g f c.S le_rfl)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma bRollsWidth : width (g.Rolls f) ≤ f.hop * c.r0 ^ 1007 := by
  change width (Fin f.b → g.Edge → Bool → Bits (spool f)) ≤ _
  rw [width_fun, Nat.card_fin, width_fun, width_fun,
    show Nat.card Bool = 2 by simp, width_bits]
  have h2 : 2 ≤ c.r0 := le_trans (by decide) (g.P_min.trans g.P_upper)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul g.bEdgeSize
    (Nat.mul_le_mul_right _ h2))).trans ?_
  rw [spool, shield_eq, Focus.hop]
  ring_nf
  exact le_rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_massSum (m : Slot f → ℕ) (bound : ∀ i, m i ≤ f.w * g.P ^ shield 700) :
    (∑ i, g.N * m i) ≤ f.hop * c.r0 ^ 701 := by
  have bnd (i : Slot f) : g.N * m i ≤ c.r0 * (f.w * c.r0 ^ 700) := by
    apply Nat.mul_le_mul g.N_small
    exact (bound i).trans (Nat.mul_le_mul_left _ (by rw [shield_eq]; exact Nat.pow_le_pow_left g.P_upper _))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bnd i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Slot f) = f.b from Fintype.card_fin _, smul_eq_mul, Focus.hop]
  simp only [show c.r0 ^ 701 = c.r0 ^ 700 * c.r0 from pow_succ _ 700]
  exact le_of_eq (by ac_rfl)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_first : 0 + (∑ i : Slot f, g.N * ((g.outer f).r i).mass) ≤ boxGuess f := by
  rw [zero_add, boxGuess, shield_eq]
  have h := g.P_min.trans g.P_upper
  exact b_grow (by omega) (b_massSum g f _ (fun _ => g.mass₁ f)) (by decide)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_freeze (K : g.Book₁ f) :
    Nat.clog 2 (Nat.card (g.Rolls f)) +
      ((exponent K).natAbs + ∑ i, g.N * ((g.inner f K).r i).mass) ≤ f.hop * c.r ^ shield 10000 := by
  have chain := (b_chain c).1
  have low : 2 ≤ c.r := by have := c.r_large; omega
  have pos : 0 < c.r := by omega
  have fee : Nat.clog 2 (Nat.card (g.Rolls f)) ≤ f.hop * c.r ^ 1007 :=
    (Nat.clog_le_of_le_pow (Bus.card _)).trans (g.bRollsWidth f |>.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left chain _)))
  have exp : (exponent K).natAbs ≤ f.hop * c.r ^ 1000 := by
    refine (exponent_le K).trans ?_
    rw [Slot, Nat.card_fin, book₁, shield_eq, Focus.hop, mul_assoc]
  have mass : (∑ i, g.N * ((g.inner f K).r i).mass) ≤ f.hop * c.r ^ 701 :=
    (b_massSum g f _ (fun _ => g.mass₂ f _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left chain _))
  rw [shield_eq]
  have inner := b_twice low 1000 exp _ (b_grow pos mass (by decide))
  exact b_grow pos (b_twice low 1007 fee _ (b_grow pos inner (by decide))) (by decide)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_sigma :
    Nat.clog 2 (Nat.card (g.Book₁ f)) + f.hop * c.r ^ shield 10000 ≤ boost c * boxGuess f := by
  have h := b_chain c
  have low : 2 ≤ c.r := by have := c.r_large; omega
  have pos : 0 < c.r := by omega
  have bit : f.d ≤ f.w := by
    rw [f.w_eq]
    exact Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)
  have one : Nat.clog 2 (Nat.card (g.Book₁ f)) ≤ f.hop * c.r ^ 9 := by
    refine (Nat.clog_le_of_le_pow (Bus.card _)).trans ((g.bBookOne f).trans ?_)
    rw [Focus.hop, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul bit (Nat.pow_le_pow_left h.1 _))
  rw [boost, boxGuess, shield_eq, shield_eq, shield_eq]
  have full := b_twice low 10000 (b_grow pos one (by decide)) (f.hop * c.r ^ 10000) le_rfl
  have hp : 0 < c.r0 := by rw [c.r0_eq]; positivity
  exact (b_grow pos full (show 10000+1 ≤ 100000 by decide)).trans
    ((mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hp _))))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma b_tax :
    8 * c.k * g.layout.M * Nat.clog 2 (Nat.card (Perm f × g.Book₁ f × g.Book₂ f)) ≤ f.hop := by
  have p : Nat.card (Perm f) ≤ 2 ^ width (Slot f → Slot f) :=
    (Nat.card_le_card_of_injective (fun π : Perm f => (π : Slot f → Slot f))
      DFunLike.coe_injective).trans (Bus.card _)
  have all : Nat.clog 2 (Nat.card (Perm f × g.Book₁ f × g.Book₂ f)) ≤
      width (Slot f → Slot f) + (width (g.Book₁ f) + width (g.Book₂ f)) := by
    rw [Nat.card_prod, Nat.card_prod]
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul p (Nat.mul_le_mul (Bus.card _) (Bus.card _))
  have h0 := g.P_min.trans g.P_upper
  have hl : 2 ≤ c.r0 := by omega
  have hp : 0 < c.r0 := by omega
  have perm : width (Slot f → Slot f) ≤ f.b * (f.d * c.r0 ^ 9) := by
    change width (Fin f.b → Fin f.b) ≤ _
    rw [width_fun, Nat.card_fin, width_fin, f.b_eq, Nat.clog_pow _ _ (by decide)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hp _))
  let a := f.b * f.d
  have common : f.b * (f.d * c.r0 ^ 9) = a * c.r0 ^ 9 := (mul_assoc ..).symm
  have left := perm.trans common.le
  have right := b_twice hl 9 ((g.bBookOne f).trans common.le) _ ((g.bBookTwo f).trans common.le)
  have widthLe := all.trans (b_twice hl 10 (b_grow hp left (by decide)) _ right)
  have packet : 8 * c.k * g.layout.M ≤ c.r0 ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 8 ≤ c.r0) (g.P_k.trans g.P_upper))
      g.layout.M_le).trans (by ring_nf; exact le_rfl)
  refine (Nat.mul_le_mul packet widthLe).trans ?_
  change c.r0 ^ 3 * (a * c.r0 ^ 11) ≤ f.b * f.w
  rw [f.w_eq, shield_eq, ← mul_assoc f.b]
  have chain := b_chain c
  have hs : c.r0 ≤ c.s := chain.1.trans (chain.2.1.trans chain.2.2)
  calc
    _ = a * c.r0 ^ 14 := by ring
    _ ≤ a * c.s ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right c.s_pos (by decide))

end Data

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma scalar {L H m : ℕ} {I : Type} [Fintype I]
    {l h : I → ℕ} {u : I → ℚ}
    (b : BalanceV3 L H m l h u)
    (z : ℤ) (s : SignType) (lp : 1 ≤ L) :
    BalanceV3 L H (z.natAbs + m) l h (fun i => (2 ^ z * (s : ℚ)) * u i) := by
  apply b.scalar
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ z)]
    apply (mul_le_mul_of_nonneg_left (Coeff.sign s).bound (by positivity)).trans
    rw [pow_zero, mul_one, ← zpow_natCast]
    exact pow2_zmono (by omega)
  · apply (EntV3.power.mul (EntV3.whole (Coeff.sign s).whole)).mono
    have : z.natAbs ≤ L * z.natAbs := Nat.le_mul_of_pos_left _ lp
    omega

namespace Data
variable {c : Scale} (g : Data c) (f : Focus c)
variable (x : g.Input f) (π : Perm f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma firstPhase (matchP : g.Matches f x π) :
    BalanceV3 (L1 c) (H1 c) (boxGuess f)
      (fun s => s.meter false false) (fun s => s.meter false true)
      (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  have b := (g.outer f).balance (g.pins₁ f x π) (fun _ => g.sound₁ f)
  have b' := scalar b 0 (check (g.Paired₂ f x)) (by rw [L1, c.r0_eq]; exact Nat.one_le_pow _ _ (by positivity))
  rw [zpow_zero, one_mul] at b'
  apply (b'.mono (n := boxGuess f) (by simpa only [Int.natAbs_zero] using b_first g f)).transfer
  intro t
  apply (g.coeff_tests f x π matchP
    (fun s => t (s.meter false false) (s.meter false true))).trans
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← g.integrate, Finset.sum_mul]
  rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma freeze (K : g.Book₁ f) :
    Side (L2 c) (H2 c) (f.hop * c.r ^ (shield 10000))
      (fun H => (g.score f K H).meter)
      (g.weighted f x π K) := by
  apply Side.fixed _ (fun j => ∑ i, if j then (K i).hi.val else (K i).lo.val)
    (fun _ => rfl)
  rw [funext (g.weighted_eq f x π K)]
  refine BalanceV3.sum (fun Y => scalar
      ((g.inner f K).balance (g.pins₂ f x π K Y) (fun _ => g.sound₂ f _))
      (exponent K) ((g.outer f).panel (g.pins₁ f x π) K Y) (by rw [L2, c.r_eq]; exact Nat.one_le_pow _ _ (by positivity))) ?_
  exact b_freeze g f K

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem balance :
    Twin c (boxGuess f) Score.meter (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨π, m⟩ := g.has_perm f x h
    refine ⟨firstPhase g f x π m, ?_⟩
    apply (Side.sigma (freeze g f x π) (n := boost c * boxGuess f)
      (b_sigma g f)).transfer
    intro t
    rw [Fintype.sum_sigma]
    exact g.coeff_tests f x π m _
  · simp only [g.coeff_bad _ _ h, mul_zero]
    exact Twin.zero

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def pos (s : g.Vertex) : PointV3 c.k := g.F.mark s.2

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma pos_rail (j : g.Rung) (a : Dir c.k) (t : Bool) :
    g.pos (g.rail j a t) = g.layout.contact (!t, a.2) := by
  cases t <;> ext <;>
    simp [rail, pos, g.F.mark_plus, g.F.mark_minus, layout, Layout.contact, poleV3,
      PiLp.single_apply, mul_ite]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def rollView : EViewV3 (PointV3 c.k) (g.Rolls f) :=
  EViewV3.pi fun _ => EViewV3.pi fun a => EViewV3.pi fun t => EViewV3.atom (g.pos (g.ends a t)) _

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma hide : Hide (g.rollView f) 0 :=
  Hide.piZero fun _ => Hide.piZero fun _ => Hide.piZero fun _ => Hide.atom ..

section Panel
variable {X : Type} [Finite X] (V : EViewV3 (PointV3 c.k) X)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma product_free {I : Type} [Fintype I] {u : I → X → ℚ}
    (h : ∀ i, PaidV3 V (u i) 0) : PaidV3 V (fun x => ∏ i, u i x) 0 := by
  simpa using PaidV3.prod h

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma all_price {I : Type} [Fintype I] {P : I → X → Prop} {w : I → ℝ}
    (h : ∀ i, PaidV3 V (fun x => check (P i x)) (w i)) :
    PaidV3 V (fun x => check (∀ i, P i x)) (∑ i, w i) := by
  simpa only [← cast_sign_box, check_prod] using PaidV3.prod h

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma all_free {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, PaidV3 V (fun x => check (P i x)) 0) :
    PaidV3 V (fun x => check (∀ i, P i x)) 0 := by
  cases nonempty_fintype I
  simpa using all_price V h

variable {b : ℕ} (K : g.Keys f b)
    (Y : X → g.Rolls f)
    (hy : ∀ i a t, V.Has (g.pos (g.ends a t)) (fun x => Y x i a t))
include hy

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma tie_price (i : Slot f) (a : g.Edge) :
    PaidV3 V (fun x => check (Tied (K i) (Y x i) a))
      (((K i).width a).val * dist (g.pos (g.ends a false)) (g.pos (g.ends a true))) := by
  let w := ((K i).width a).val
  let word (t : Bool) (x : X) : Bits w :=
    fun j => Y x i a t ⟨j.val, by omega⟩
  have r (t) : V.Has (g.pos (g.ends a t)) (word t) := by
    intro x y e
    unfold word
    funext j; exact congrFun (hy i a t e) _
  have charge := paidEq _ _ (r false) (r true)
  rw [show Nat.clog 2 (Nat.card (Bits w)) = w by rw [Bits, Nat.card_fun, Nat.card_fin, show Nat.card Bool = 2 by simp, Nat.clog_pow _ _ (by decide : 1 < 2)], mul_comm] at charge
  refine charge.congr fun x => ?_
  have eq : word false x = word true x ↔ Tied (K i) (Y x i) a :=
    ⟨fun e j h => congrFun e ⟨_, h⟩, fun h => funext fun j => h _ j.isLt⟩
  simp only [check_cast, eq]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma frames_price :
    PaidV3 V (fun x => check (g.Frames f K (Y x))) (∑ i, g.movement (K i)) := by
  apply all_price
  intro i
  apply all_price
  intro a
  apply (tie_price g f V K Y hy i _).mono
  gcongr
  exact g.fare_mark ..

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma links_free :
    PaidV3 V (fun x => check (∀ t, g.Links f K (Y x) t)) 0 := by
  apply all_free
  intro t
  apply all_free
  intro i
  apply all_free
  intro a
  apply (tie_price g f V K Y hy i _).mono
  rw [show g.pos (g.ends (g.link t a) false) = g.pos (g.ends (g.link t a) true) from rfl,
    dist_self, mul_zero]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma panel_price {D : Type} (l : g.Layer f D b)
    (z : X → l.Assign) (hz : ∀ i a t,
      V.Has (g.pos ((l.r i).edge a t)) (fun x => z x i a t)) :
    PaidV3 V (fun x => l.panel (z x) K (Y x)) (∑ i, g.movement (K i)) := by
  simp only [Layer.panel, SignType.coe_mul, cast_sign_box]
  rw [← zero_add (∑ i, g.movement (K i)), ← add_zero (0 + _)]
  refine PaidV3.mul (PaidV3.mul ?_ (frames_price g f V K Y hy)) (links_free g f V K Y hy)
  apply PaidV3.mul_left
  apply product_free
  intro s
  apply product_free
  intro i
  apply PaidV3.here (g.pos s)
  intro x x' r
  apply congrArg (fun z : SignType => (z : ℚ))
  apply signet_local
  · rintro a t rfl; exact hz _ _ _ r
  · rintro a t rfl; exact hy _ _ _ r

end Panel

variable (π : Perm f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma see₁ (i : Slot f) (a : Demand₁ c.k) (t : Bool) :
    (boxView g.layout f).Has (g.pos ((g.order₁ f).edge a t))
      (fun x => g.pins₁ f x π i a t) := by
  intro x y r
  cases a with
  | inl a =>
    have eq : x.1 = y.1 := r.1 g.F.mark_center
    cases t
    · exact congrArg (fun c => c.src i) eq
    · exact congrArg (fun c => c.tgt (π i)) eq
  | inr a =>
    have eq : x.2 (!t, a.2) = y.2 (!t, a.2) := r.2 _ (g.pos_rail g.first a t)
    funext j
    exact congrFun eq _

variable (K : g.Book₁ f) (H : g.Book₂ f)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma see₂ (i : Slot f) (a : g.Demand₂) (t : Bool) :
    ((boxView g.layout f).prod (g.rollView f)).Has
      (g.pos (((g.inner f K).r i).edge a t))
      (fun x => g.pins₂ f x.1 π K x.2 i a t) := by
  intro x y r
  rcases a with ⟨a, j⟩ | ⟨j, a⟩
  · let u := (g.step f π K ^ j.val) i
    have eq : x.2 u (g.bridge a) t = y.2 u (g.bridge a) t := r.2 _ _ _ rfl
    funext b
    exact congrArg (fun z => g.frag f (K u) a j z b.val) eq
  · have eq : x.1.2 (!t, a.2) = y.1.2 (!t, a.2) := r.1.2 _ (g.pos_rail j a t)
    funext b
    exact congrFun eq _

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma raw_price : PaidV3 (boxView g.layout f)
    (fun x => g.raw f x π K H) (g.moves f K H) := by
  have p : PaidV3 (((boxView g.layout f).prod (g.rollView f)).prod (g.rollView f))
      (fun x => g.ink f x.1.1 π K H x.1.2 x.2) (g.moves f K H) := by
    simp only [ink, moves, SignType.coe_mul]
    apply PaidV3.mul
    · refine panel_price g f _ K _ ?_ _ _ ?_
      · exact fun _ _ _ _ _ r => r.1.2 _ _ _ rfl
      · exact fun i a t _ _ r => see₁ g f π i a t r.1.1
    · refine panel_price g f _ H _ ?_ _ _ ?_
      · exact fun _ _ _ _ _ r => r.2 _ _ _ rfl
      · exact fun i a t _ _ r => see₂ g f π K i a t r.1
  exact (g.hide f).free ((g.hide f).free p)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma raw_zero (inv : ¬ (g.Valid₁ f K ∧ g.Valid₂ f K H)) (x) :
    g.raw f x π K H = 0 := by
  rcases not_and_or.mp inv with i | i
  · simp [raw, ink, fun z Y => (g.outer f).panel_zero z K Y i]
  · simp [raw, ink, fun z Z => (g.inner f K).panel_zero z H Z i]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma insert_price (s : BoxScore f) : PaidV3 (boxView g.layout f)
    (fun x => if g.Matches f x π ∧ s = g.score f K H then g.raw f x π K H else 0)
    (g.purse f s) := by
  by_cases v : g.Valid₁ f K ∧ g.Valid₂ f K H
  · by_cases eq : s = g.score f K H
    · subst s
      have t : PaidV3 (boxView g.layout f) (fun x => if g.Matches f x π then 1 else 0) 0 := by
        apply PaidV3.here 0
        intro x y r
        simp [Matches, show x.1 = y.1 from r.1 rfl]
        split <;> simp_all
      apply PaidV3.mono _ (g.moves_le f K H v.1 v.2)
      simpa [ite_mul] using t.mul (g.raw_price f π K H)
    · simp [eq, PaidV3.zero]
  · simp [g.raw_zero f π K H v, PaidV3.zero]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma rad (q) (h : q ∈ (boxView g.layout f).supp) :
    dist q 0 ≤ g.layout.M := by
  rw [dist_zero_right]
  obtain ⟨x, y, r⟩ := h
  by_contra! far
  apply r
  constructor
  · rintro rfl
    rw [norm_zero] at far
    exact False.elim ((not_lt_of_ge (by positivity)) far)
  · rintro t rfl
    rw [norm_contact] at far
    exact False.elim (lt_irrefl _ far)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma tax : (8 * (c.k : ℝ) * g.layout.M) *
    Nat.clog 2 (Nat.card (Perm f × g.Book₁ f × g.Book₂ f)) ≤ f.hop := by
  exact_mod_cast b_tax g f

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem price (s : BoxScore f) :
    PaidV3 (boxView g.layout f) (g.coeff f s)
      (2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f + 128 * f.hop +
        toll c * (ticks s.meter : ℝ) - s.room.val * (f.hop : ℝ)) := by
  have h := PaidV3.mix _
    (fun p : Perm f × g.Book₁ f × g.Book₂ f =>
      g.insert_price f p.1 p.2.1 p.2.2 s)
    0 _ (by positivity) (rad g f)
  simp only [Fintype.sum_prod_type] at h
  apply h.mono
  unfold purse
  linarith [tax g f]

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
end
end

section
/- Explicit scale estimates for the tag circuits. -/
noncomputable section
open scoped Classical
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Scale

def Bound (c : Scale) (u n x : ℕ) : Prop := x ≤ u * c.S ^ n

namespace Bound
variable {c : Scale} {u v x y m n k : ℕ}

theorem out (a : Bound c u m x) : x ≤ u * c.S ^ m := a
theorem small (a : Bound c 1 m x) : x ≤ c.S ^ m := by simpa only [one_mul] using a.out
theorem unit (c : Scale) (x : ℕ) : Bound c x 0 x := by simp [Bound]
theorem of_le (c : Scale) (h : x ≤ u) : Bound c u 0 x := by simpa [Bound] using h
theorem basic (h : x ≤ c.S) : Bound c 1 1 x := by simpa [Bound] using h

theorem huge (c : Scale) : 1000000000000000000 ≤ c.S := by
  obtain ⟨_, a,b,d,e,f,_⟩ := c.levels
  omega

theorem num (c : Scale) (h : x ≤ 1000000000000000000) : Bound c 1 1 x :=
  basic (h.trans (huge c))

theorem pow (h : Bound c 1 m x) (n : ℕ) : Bound c 1 (m * n) (x ^ n) := by
  rw [Bound, one_mul, pow_mul]
  exact Nat.pow_le_pow_left h.small n

theorem relax (a : Bound c u m x) (e : m ≤ n) : Bound c u n x :=
  a.out.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := c.bit_bound; omega) e))

theorem base (a : Bound c u m x) (e : u ≤ v) : Bound c v m x :=
  a.out.trans (Nat.mul_le_mul_right _ e)

theorem of (a : Bound c u m x) (e : y ≤ x) : Bound c u m y := e.trans a.out

theorem castBase (a : Bound c u m x) (e : u = v) : Bound c v m x := a.base e.le

theorem add (a : Bound c u m x) (b : Bound c u n y) :
    Bound c u (m + n + 1) (x + y) := by
  have h := Nat.add_le_add (a.relax (Nat.le_add_right m n)).out
    (b.relax (Nat.le_add_left n m)).out
  rw [← mul_two] at h
  rw [Bound, pow_succ, ← mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ c.bit_bound)

theorem mul (a : Bound c u m x) (b : Bound c v n y) :
    Bound c (u * v) (m+n) (x*y) := by
  rw [Bound, pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul a.out b.out

theorem right (a : Bound c u m x) (b : Bound c 1 n y) : Bound c u (m+n) (x*y) :=
  (a.mul b).castBase (mul_one _)
theorem left (a : Bound c 1 m x) (b : Bound c v n y) : Bound c v (m+n) (x*y) :=
  (a.mul b).castBase (one_mul _)

theorem bump (a : Bound c 1 m x) (hv : 0 < v) : Bound c v m x := a.base hv
theorem zero (c : Scale) (u : ℕ) : Bound c u 0 0 := of_le c (Nat.zero_le u)
theorem one (c : Scale) : Bound c 1 0 1 := unit c _
theorem two (c : Scale) : Bound c 1 1 2 := basic c.bit_bound
theorem S (c : Scale) : Bound c 1 1 c.S := basic le_rfl
theorem r0r (c : Scale) : c.r0 ≤ c.r := by
  rw [c.r0_eq,c.r_eq]
  obtain ⟨_, _,_,b,_⟩ := c.levels
  exact expLe (by omega)
theorem r (c : Scale) : Bound c 1 1 c.r := by
  apply basic
  rw [c.r_eq,c.S_eq]
  obtain ⟨_, _,_,_,b,_⟩ := c.levels
  exact expLe (by omega)
theorem r0 (c : Scale) : Bound c 1 1 c.r0 := (r c).of (r0r c)

theorem dyad (c : Scale) (h : x ≤ 1000000000000000000) :
    Bound c 1 1 (2 ^ shield x) := by
  apply basic
  rw [shield_eq,c.S_eq]
  obtain ⟨_, a,b,d,e,_⟩ := c.levels
  exact expLe (by omega)

theorem toS (a : Bound c u m x) (h : m ≤ 1000000000000000000) : x ≤ u * c.s := by
  apply a.out.trans
  apply Nat.mul_le_mul_left
  have hs := c.levels.s
  conv => lhs; rw [c.S_eq, ← pow_mul]
  rw [c.s_eq]
  apply expLe
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ h).trans hs

theorem shielded (a : Bound c u m x) (h : m ≤ n) : x ≤ u * c.S ^ shield n := by
  rw [shield_eq];exact (a.relax h).out

theorem clog {x a : ℕ} (h : x ≤ 2 ^ a) : Nat.clog 2 x ≤ a :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h

theorem clogNat (x : ℕ) : Nat.clog 2 x ≤ x := clog Nat.lt_two_pow_self.le

theorem bits {x : ℕ} (a : Bound c 1 m x) : Bound c 1 m (Nat.clog 2 x) :=
  a.of (clogNat _)

theorem countLog (c : Scale) : Bound c 1 1 c.dS :=
  basic (by have := c.levels.s; omega)

theorem logWide (f : Focus c) : f.w ≤ 2 ^ (c.S ^ 3) := by
  rw [f.w_eq, shield_eq, c.s_eq, ← pow_mul]
  have hd := f.d_top.trans c.h_pow.le
  apply (Nat.mul_le_mul_right _ hd).trans
  rw [←pow_add]
  apply expLe
  have ha : 1000000000000000000 * c.dp ≤ c.S ^ 2 := c.levels.j.trans c.dJ_eq.le
  have hb : 1000000000000000000 * c.S ≤ c.dp := c.levels.p
  exact le_trans (show c.dp * 10000 + c.S * 104 ≤ c.S ^ 2 by omega)
    (Nat.pow_le_pow_right (by have := c.bit_bound; omega) (by decide))

theorem wideBits (f : Focus c) (h : Bound c f.w m x) (hm : m ≤ 1000000000000000000) :
    Bound c 1 4 (Nat.clog 2 x) := by
  rw [Bound,one_mul]
  apply clog
  apply (h.toS hm).trans
  rw [c.s_eq]
  apply (Nat.mul_le_mul_right _ (logWide f)).trans
  rw [← pow_add]
  apply expLe
  have h3 : c.S ≤ c.S ^ 3 := Nat.le_self_pow (by decide) _
  rw [pow_succ c.S 3]
  have hh := Nat.mul_le_mul_left (c.S ^ 3) c.bit_bound
  omega

theorem dpos (f : Focus c) : 0 < f.d := c.s_pos.trans_le f.d_low
theorem wpos (f : Focus c) : 0 < f.w := by
  rw [f.w_eq];exact Nat.mul_pos (dpos _) (pow_pos c.s_pos _)
theorem bpos (f : Focus c) : 0 < f.b := by rw [f.b_eq];positivity
theorem hpos (f : Focus c) : 0 < f.hop := Nat.mul_pos (bpos _) (wpos _)
theorem dw (f : Focus c) : f.d ≤ f.w := by
  rw [f.w_eq];exact Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)
theorem db (f : Focus c) : Nat.clog 2 f.b ≤ f.d := clog f.b_eq.le
theorem word (f : Focus c) (h : Bound c f.d m x) (hm : m ≤ 1000000000000000000) : x ≤ f.w := by
  rw [f.w_eq,shield_eq]
  exact (h.toS hm).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))

end Bound
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
end
end

section
noncomputable section
open scoped Classical
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open RadixWire Radix

variable {c : Scale}

namespace Bound
variable {u v x y n m k : ℕ}

lemma lim (a : Bound c u m x) (e : m ≤ n) : x ≤ u * c.S ^ n :=
  (a.relax e).out

lemma pair {I C A : Type} [Bus C] [Bus A] (f : Focus c)
    (i : Bound c f.b m (Nat.card I)) (cc : Bound c 1 n (Nat.card C))
    (wc : Bound c f.w k (width C)) (wa : Bound c f.w u (width A))
    (lg : Bound c f.w v (Nat.clog 2 (Nat.card I))) :
    Bound c f.hop (1 + (0+n+1)*8 + (0+m+1) + (0+k+1+u+1+v+1)) (pairCost I C A) := by
  have p := (one c).bump (wpos f)
  have a := (dyad c (x := 1000000) (by decide)).right (((one c).add cc).pow 8)
  exact (a.left (((one c).bump (bpos f)).add i)).mul (((p.add wc).add wa).add lg)

lemma compact {I A : Type} [Bus A] (pu : 0 < u) (pv : 0 < v)
    (i : Bound c u m (Nat.card I))
    (a : Bound c v n (width A)) (l : Bound c v k (Nat.clog 2 (Nat.card I))) :
    Bound c (u*v) (1+(0+m+1)+(0+n+1+k+1)) (compactCost I A) :=
  ((dyad c (x := 1000100) (by decide)).left (((one c).bump pu).add i)).mul
    ((((one c).bump pv).add a).add l)

lemma timesB (f : Focus c) (a : Bound c f.w n x) : Bound c f.hop n (f.b * x) :=
  ((unit c f.b).mul a).relax (by omega)

lemma clog_product {a b : ℕ} :
    Nat.clog 2 (a*b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply clog
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) _)
    (Nat.le_pow_clog (by decide : 1 < 2) _)

lemma query_width (f : Focus c) : Bound c f.hop 4 (width (Query f.b f.w)) := by
  change Bound c f.hop 4 (width (Option (Call f.b f.w)))
  rw [widthOption, width_call]
  have h := unit c f.hop
  have a := h.of (Nat.mul_le_mul_left f.b ((db f).trans (dw f)))
  exact ((a.add ((two c).left h)).add ((one c).bump (hpos f))).relax (by decide)

end Bound

section Circuits
variable {σ α β I J : Type} [Bus α] [Bus β] {D : Deck σ} {n m k : ℕ}

theorem gatesApply {f : σ → α} {g : α → β} (hf : Cost D f n)
    (h : Gates g m) : Cost D (fun s => g (f s)) (n+m) := hf.map h

theorem composeFree {f : σ → α} {g : α → β} (hf : Cost D f n)
    (h : Gates g 0) : Cost D (fun s => g (f s)) n := hf.map h

theorem costEach [Finite I] {A : I → Type} [∀ i, Bus (A i)]
    (z : σ → ∀ i, A i) (h : ∀ i, Cost D (fun s => z s i) n) :
    Cost D z (Nat.card I * n) := Cost.piConst h

theorem costSome {x : σ → Fin n → Fin n} {a b : σ → Fin n → Bits m}
    (hx : Cost D x 0) (ha : Cost D a 0) (hb : Cost D b 0) :
    Cost D (fun s => some (Call.mk (x s) (a s) (b s))) 0 := by
  apply Cost.someFree
  exact hx.pair (ha.pair hb)

theorem chooseCost [Finite (Bus.Pin α)] {x y : σ → α} {p : σ → Prop}
    (hp : Cost D p n) (hx : Cost D x m) (hy : Cost D y k) :
    Cost D (fun s => if p s then x s else y s) (n+(m+k)+4*width α) :=
  Cost.itePin hp hx hy

theorem pairFst {f : σ → I → α × β} (h : Cost D f 0) :
    Cost D (fun s i => (f s i).1) 0 := Cost.piZero fun i => (h.eval i).fst

theorem pairSnd {f : σ → I → α × β} (h : Cost D f 0) :
    Cost D (fun s i => (f s i).2) 0 := Cost.piZero fun i => (h.eval i).snd

theorem pickAt [Finite I] {z : σ → I → α} {p : σ → I} [Bus I]
    [Finite (Bus.Pin I)] [Finite (Bus.Pin α)]
    (zz : Cost D z 0) (pp : Cost D p 0) :
    Cost D (fun s => z s (p s))
      (width α * (Nat.card I * (2 * width I + 1) + 4 * (1 + Nat.card I))) := by
  classical
  letI := Fintype.ofFinite I
  apply Cost.pins
  intro j
  let F := fun s i => p s = i ∧ Bus.send (z s i) j = true
  have ff : Cost D F (Nat.card I * (2 * width I + 1)) := by
    apply Cost.piConst
    intro i
    have a := (pp.pair (Cost.const _ i)).map Gates.eq_pin
    have b := ((zz.eval i).send_wire.eval j).map Gates.true_eq
    exact ((a.andProp b).le (by omega))
  have ee := ff.map Gates.existsFin
  have dd := Cost.decide_wire (fun s => ∃ i, F s i) ee
  apply dd.congr
  intro s
  simp [F]
end Circuits
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
end
end

section
/-
Circuits for the two-stage bridge colors and bill.
Definitions follow openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Orders.lean and Bill.lean
under Apache-2.0. Threshold counts and offset sums replace the automated
gate estimators.
-/

noncomputable section
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

open Stamp RadixWire

/-- A comparison with a fixed threshold either uses one bounded comparison
or is identically false. -/
private lemma threshold {σ : Type} {D : Deck σ} {n : ℕ} {x : σ → Fin n}
    (h : Cost D x 0) (a : ℕ) :
    Cost D (fun z => a ≤ (x z).val) (8 * Nat.clog 2 n + 1) := by
  by_cases ha : a < n
  · have ht := ((Cost.const D (⟨a, ha⟩ : Fin n)).pair h).map (RadixWire.Gates.fin_le n)
    exact (ht.congr (fun _ => rfl)).le (by omega)
  · refine ((Cost.const D False).congr ?_).le (Nat.zero_le _)
    intro z
    exact propext (iff_false_intro (not_le.mpr ((x z).isLt.trans_le (le_of_not_gt ha)))).symm

private lemma count_threshold (n a d : ℕ) (hd : 0 < d) :
    pop (fun i : Fin n => i.val * d ≤ a) = min n (a / d + 1) := by
  let e : {i : Fin n // i.val * d ≤ a} ≃ Fin (min n (a / d + 1)) :=
    { toFun := fun i => ⟨i.val.val, lt_min i.val.isLt
        (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr i.property))⟩
      invFun := fun i => ⟨⟨i.val, (lt_min_iff.mp i.isLt).1⟩,
        (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (lt_min_iff.mp i.isLt).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [pop, Nat.card_congr e, Nat.card_fin]

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

private def shadeCost (n s : ℕ) : ℕ :=
  n * (8 * Nat.clog 2 (s + 1) + 1) + 4096 * n * (1 + Nat.clog 2 n)

private lemma color_entry (a : Dir c.k) :
    Cost (.own (g.K₁ f)) (fun K => g.color f K a) (shadeCost g.tints (spool f)) := by
  let D := Deck.own (g.K₁ f)
  let d := g.F.m * g.lot f
  have hK : Cost D (fun K => keyEquiv _ _ _ K) 0 := Cost.own (g.K₁ f)
  have hW : Cost D (fun K => K.width (g.bridge a)) 0 := hK.fst.eval _
  have hT : Cost D (fun K (i : Fin g.tints) => i.val * d ≤ g.beam f K a)
      (Nat.card (Fin g.tints) * (8 * Nat.clog 2 (spool f + 1) + 1)) := by
    apply Cost.piConst
    intro i
    exact threshold hW (i.val * d)
  have hc := hT.map (RadixWire.pop_gates (I := Fin g.tints))
  rw [Nat.card_fin] at hc
  have ht : Cost D (fun K => (g.color f K a).val) (shadeCost g.tints (spool f)) := by
    apply hc.congr
    intro K
    exact count_threshold g.tints (g.beam f K a) d (Nat.mul_pos g.F.m_pos (g.lot_pos f))
  exact RadixWire.Cost.fin (fun K => (g.color f K a).isLt) ht

lemma color_gates :
    Gates (g.color f) (c.S ^ 1000000) := by
  have hw : Bound c f.w 1000 (spool f) := by
    unfold spool
    rw [shield_eq]
    exact (Bound.unit c f.w).right ((Bound.r0 c).pow 1000)
  have nt : Bound c 1 200 g.tints := by
    unfold Base.tints
    rw [shield_eq]
    exact ((Bound.r0 c).of g.P_upper).pow 200
  have hd : Bound c 1 2 (Nat.card (Dir c.k)) := by
    rw [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp]
    exact (Bound.two c).right ((Bound.r0 c).of (g.P_k.trans g.P_upper))
  have wh := Bound.wideBits f (hw.add ((Bound.one c).bump (w_pos f))) (by decide)
  have hx := nt.right (((Bound.num c (x := 8) (by decide)).right wh).add (Bound.one c))
  have hy := ((Bound.num c (x := 4096) (by decide)).right nt).right ((Bound.one c).add nt.bits)
  have hcost : Cost (.own (g.K₁ f)) (g.color f)
      (Nat.card (Dir c.k) * shadeCost g.tints (spool f)) :=
    Cost.piConst (g.color_entry f)
  exact hcost.le ((hd.right (hx.add hy)).relax (n := 1000000) (by decide)).small

end Data

private lemma billSum {σ I : Type} [Fintype I] {D : Deck σ} {n : ℕ}
    (v : σ → I → ℕ) (h : ∀ i, Cost D (fun p => v p i) 0)
    (b : ∀ p, (∑ i, v p i) < 2 ^ n) :
    Cost D (fun p => ∑ i, v p i) (Fintype.card I * (16 * n)) := by
  simpa only [Finset.sum_const_zero, zero_add, Finset.card_univ] using
    (RadixWire.Cost.sumBound Finset.univ n (f := v) (ks := fun _ => 0)
      (fun i _ => h i) b)

private lemma billSumFin {σ I : Type} [Fintype I] {D : Deck σ} {n m : ℕ}
    (v : σ → I → ℕ) (h : ∀ i, Cost D (fun p => v p i) 0)
    (z : σ → Fin m) (e : ∀ p, (∑ i, v p i) = (z p).val)
    (b : m ≤ 2 ^ n) : Cost D z (Fintype.card I * (16 * n)) := by
  have ht : Cost D (fun p => (z p).val) (Fintype.card I * (16 * n)) :=
    (billSum v h (fun p => (e p).trans_lt ((z p).isLt.trans_le b))).congr e
  exact RadixWire.Cost.fin (fun p => (z p).isLt) ht

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

private abbrev InputBook := g.Book₁ f × g.Book₂ f
private abbrev SignedSlots := Unit ⊕ Bool × Slot f
private abbrev TrafficSlots := Bool × Slot f × g.Track × Bool

private def billBits := 4 * f.w + 33

private lemma billBits_bound : 2 * boxScore f + 33 ≤ 2 ^ billBits f := by
  have hw := Bound.dw f
  have hs := S_le_w f
  have h₀ : boxScore f ≤ 2 ^ (f.d + f.w + c.S) := by
    rw [boxScore, Focus.hop, f.b_eq, c.s_eq, pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
  have h₁ : 2 * boxScore f ≤ 2 ^ (f.d + f.w + c.S + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ h₀
  apply Scale.expAdd h₁ (show 33 ≤ 2 ^ 6 by decide) <;> unfold billBits <;> omega

private lemma firstField (i : Slot f) :
    Cost (.own (g.InputBook f)) (fun p => keyEquiv _ _ _ (p.1 i)) 0 :=
  (Cost.own (g.InputBook f)).fst.eval i

private lemma secondField (i : Slot f) :
    Cost (.own (g.InputBook f)) (fun p => keyEquiv _ _ _ (p.2 i)) 0 :=
  (Cost.own (g.InputBook f)).snd.eval i

private def signShift := boxScore f - (f.b * book₁ f + f.b * book₂ f)

private def signDigits (p : g.InputBook f) : SignedSlots f → ℕ
  | .inl _ => signShift f
  | .inr (false, i) => (Signed.equiv _ (p.1 i).exponent).val
  | .inr (true, i) => (Signed.equiv _ (p.2 i).exponent).val

private lemma signDigits_cost (i : SignedSlots f) :
    Cost (.own (g.InputBook f)) (fun p => g.signDigits f p i) 0 := by
  rcases i with _ | ⟨_ | _, j⟩
  · exact Cost.const _ _
  · have a : Cost (.own (g.InputBook f))
        (fun p => Signed.equiv _ (p.1 j).exponent) 0 := (g.firstField f j).snd.fst
    exact a.map (RadixWire.Gates.fin_val _)
  · have a : Cost (.own (g.InputBook f))
        (fun p => Signed.equiv _ (p.2 j).exponent) 0 := (g.secondField f j).snd.fst
    exact a.map (RadixWire.Gates.fin_val _)

private lemma offset (m : ℕ) (x : Signed m) :
    ((Signed.equiv m x).val : ℤ) = x.val + ↑m := by
  have := x.bound
  simp only [Signed.equiv, Equiv.coe_fn_mk]
  omega

private lemma signDigits_sum (p : g.InputBook f) :
    (∑ i, g.signDigits f p i) = (Signed.equiv (boxScore f) (g.score f p.1 p.2).exp).val := by
  have h : f.b * book₁ f + f.b * book₂ f ≤ boxScore f :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (book_le f)) _).trans (double_book f)
  have he : (signShift f : ℤ) =
      (boxScore f : ℤ) - ((f.b : ℤ) * book₁ f + f.b * book₂ f) := by
    rw [signShift, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool]
  apply Nat.cast_injective (R := ℤ)
  simp only [signDigits, Nat.cast_add, Nat.cast_sum, offset,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Slot, Fintype.card_fin,
    nsmul_eq_mul, score, exponent, he]
  ring

private lemma exp_cost :
    Cost (.own (g.InputBook f)) (fun p => (g.score f p.1 p.2).exp)
      (Fintype.card (SignedSlots f) * (16 * billBits f)) := by
  have h : 2 * boxScore f + 1 ≤ 2 ^ billBits f :=
    le_trans (Nat.add_le_add_left (by decide) _) (billBits_bound f)
  have hc := billSumFin (g.signDigits f) (g.signDigits_cost f)
    (fun p => Signed.equiv _ (g.score f p.1 p.2).exp) (g.signDigits_sum f) h
  exact hc

private lemma log_entry (i j : Bool) :
    Cost (.own (g.InputBook f)) (fun p => (g.score f p.1 p.2).log i j)
      (Fintype.card (Slot f) * (16 * billBits f)) := by
  have hn : boxScore f + 1 ≤ 2 ^ billBits f := by have := billBits_bound f; omega
  apply billSumFin (fun p k => g.meter f (p.1 k) (p.2 k) i j) _ _
    (fun _ => rfl) hn
  intro k
  cases i <;> cases j
  · exact (g.firstField f k).snd.snd.fst.map (RadixWire.Gates.fin_val _)
  · exact (g.firstField f k).snd.snd.snd.map (RadixWire.Gates.fin_val _)
  · exact (g.secondField f k).snd.snd.fst.map (RadixWire.Gates.fin_val _)
  · exact (g.secondField f k).snd.snd.snd.map (RadixWire.Gates.fin_val _)

private def wireDigits (p : g.InputBook f) (i : g.TrafficSlots f) : ℕ :=
  if i.2.2.2 then ((p.2 i.2.1).width (g.link i.1 i.2.2.1)).val
  else ((p.1 i.2.1).width (g.link i.1 i.2.2.1)).val

private lemma wireDigits_cost (i : g.TrafficSlots f) :
    Cost (.own (g.InputBook f)) (fun p => g.wireDigits f p i) 0 := by
  rcases i with ⟨t,j,a,_ | _⟩
  · exact ((g.firstField f j).fst.eval (g.link t a)).map (RadixWire.Gates.fin_val _)
  · exact ((g.secondField f j).fst.eval (g.link t a)).map (RadixWire.Gates.fin_val _)

private lemma wireDigits_sum (p : g.InputBook f) :
    (∑ i, g.wireDigits f p i) = g.transport f p.1 p.2 := by
  simp only [TrafficSlots, Fintype.sum_prod_type, Fintype.sum_bool, wireDigits, transport,
    flow, traffic, Finset.sum_add_distrib, Bool.false_eq_true, ite_false, ite_true]
  ring

private lemma wireDigits_bound (p : g.InputBook f) :
    (∑ i, g.wireDigits f p i) < 2 ^ billBits f := by
  rw [g.wireDigits_sum]
  apply (g.transport_le f p.1 p.2).trans_lt
  have ht : 4 * c.r0 ^ 1002 ≤ c.s := by
    simpa only [one_mul] using
      (((Bound.num c (x := 4) (by decide)).right ((Bound.r0 c).pow 1002)).toS (by decide))
  refine (Nat.mul_le_mul_left _ ht).trans_lt ?_
  change boxScore f < _
  have := billBits_bound f
  omega

private lemma hop_dyad : f.hop = 2 ^ (f.d + (f.bits + c.S * shield 104)) := by
  rw [Focus.hop, f.b_eq, f.w_eq, c.s_eq, pow_add, pow_add, pow_mul, ← f.binary]

private lemma shiftCost {σ : Type} {D : Deck σ} {x : σ → ℕ} {u n d : ℕ}
    (h : Cost D x u) (e : d = 2 ^ n) :
    Cost D (fun s => x s / d) u := by
  rw [e]
  exact h.map (RadixWire.Gates.divTwo n)

private lemma addRoom {σ : Type} {D : Deck σ} {x : σ → ℕ}
    {u n d k m : ℕ} (h : Cost D x u) (e : d = 2 ^ n)
    (ht : ∀ s, x s < 2 ^ k) (hb : 32 < 2 ^ k)
    (z : σ → Fin m) (hz : ∀ s, 32 + x s / d = (z s).val) :
    Cost D z (u + 16 * k) := by
  have hq := shiftCost h e
  have hp (s : σ) : x s / d < 2 ^ k :=
    (Nat.div_le_self _ _).trans_lt (ht s)
  have ha := RadixWire.Cost.addN (D := D) (x := fun _ => 32)
    (y := fun s => x s / d) k (fun _ => hb) hp (Cost.const D 32) hq
  rw [zero_add] at ha
  have hc : Cost D (fun s => (z s).val) (u + 16 * k) := ha.congr hz
  exact RadixWire.Cost.fin (fun s => (z s).isLt) hc

private lemma trCost :
    Cost (.own (g.InputBook f)) (fun p => g.transport f p.1 p.2)
      (Fintype.card (g.TrafficSlots f) * (16 * billBits f)) :=
  (billSum (g.wireDigits f) (g.wireDigits_cost f) (g.wireDigits_bound f)).congr
      (g.wireDigits_sum f)

private lemma trBound (p : g.InputBook f) :
    g.transport f p.1 p.2 < 2 ^ billBits f :=
  (g.wireDigits_sum f p).symm.trans_lt (g.wireDigits_bound f p)

private lemma room_cost :
    Cost (.own (g.InputBook f)) (fun p => (g.score f p.1 p.2).room)
      (Fintype.card (g.TrafficSlots f) * (16 * billBits f) + 16 * billBits f) :=
  addRoom (g.trCost f) (hop_dyad f) (g.trBound f)
    (by have h := billBits_bound f; omega)
    (fun p => (g.score f p.1 p.2).room) (fun _ => rfl)

lemma score_gates :
    Gates (fun p : g.Book₁ f × g.Book₂ f => g.score f p.1 p.2) (f.hop * c.S ^ 1000000) := by
  have hl : Cost (.own (g.InputBook f)) (fun p => (g.score f p.1 p.2).log)
      (Nat.card Bool * (Nat.card Bool * (Fintype.card (Slot f) * (16 * billBits f)))) := by
    apply Cost.piConst
    intro i
    exact Cost.piConst (g.log_entry f i)
  refine ((g.exp_cost f).pair ((g.room_cost f).pair hl)).le ?_
  have hn : Bound c f.w 3 (billBits f) :=
    ((Bound.num c (x := 4) (by decide)).left (Bound.unit c f.w)).add
      ((Bound.num c (x := 33) (by decide)).bump (w_pos f))
  have hd := (Bound.num c (x := 16) (by decide)).left hn
  have hb : Bound c f.b 0 (Fintype.card (Slot f)) := by
    rw [Fintype.card_fin]
    exact Bound.unit _ _
  have hs : Bound c f.b 2 (Fintype.card (SignedSlots f)) := by
    simp only [SignedSlots, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
      Fintype.card_bool]
    exact ((Bound.one c).bump (b_pos f)).add ((Bound.two c).left hb)
  have ht : Bound c f.b 4 (Fintype.card (g.TrafficSlots f)) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool]
    have ha := ((Bound.r0 c).pow 2).of g.track_card
    exact (Bound.two c).left (hb.right (ha.right (Bound.two c)))
  have hbool : Bound c 1 1 (Nat.card Bool) := by simpa using Bound.two c
  have h₁ := hs.mul hd
  have h₂ := (ht.mul hd).add (hd.base (Nat.le_mul_of_pos_left _ (b_pos f)))
  have h₃ := hbool.left (hbool.left (hb.mul hd))
  exact ((h₁.add (h₂.add h₃)).relax (n := 1000000) (by decide)).out

end Data
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
end
end
