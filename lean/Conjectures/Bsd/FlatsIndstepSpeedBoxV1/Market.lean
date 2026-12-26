import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.WireBase

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Market.lean
   Uses the local frame interface and explicit arithmetic bounds. -/

open Conjectures.Bsd.UpperFlatsV1

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

variable {k M : ℕ}

scoped instance (F : EucFrame k) : Fintype F.Site :=
  letI := F.finite
  Fintype.ofFinite _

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

lemma has_base (Frame : EucFrameAPI) (hk : 1 ≤ k) (fail : ¬ EucFlatOAI (k + 1)) :
    Nonempty (Base k M) := by
  obtain ⟨F, v⟩ := Frame k hk fail _ (margin_pos (M := M))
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
  have hP : 0 < g.P := lt_of_lt_of_le (by decide) g.P_min
  have : 0 < g.cap := by unfold cap; positivity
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
theorem data_large (Frame : EucFrameAPI) (stamps : Stamp.API)
    (hk : 1 ≤ k) (fail : ¬ EucFlatOAI (k + 1)) :
    Scale.Large k fun c => Nonempty (Data c) := by
  unfold Scale.Large
  apply Eventually.of_forall
  intro M
  obtain ⟨g⟩ := has_base (M := M) Frame hk fail
  obtain ⟨N, _, st⟩ := @Stamp.API.stamps stamps g.market
  filter_upwards [eventually_ge_atTop (g.P ^ shield 100), eventually_ge_atTop N,
    eventually_ge_atTop (Nat.card g.Color)] with R0 hP hN hC
  obtain ⟨B₁, _, off₁⟩ := st (Demand₁ k) ((2 ^ R0) ^ shield 1000000000)
    ((2 ^ R0) ^ shield 3000000000) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop B₁] with R h₁
  obtain ⟨B₂, _, off₂⟩ := st g.Demand₂ ((2 ^ R) ^ shield 1000000000)
    ((2 ^ R) ^ shield 3000000000) (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop B₂] with dS h₂ c
  rintro rfl rfl rfl rfl rfl
  have h0 : c.R0 ≤ c.r0 := by rw [c.r0_eq]; exact Nat.lt_two_pow_self.le
  have hr : c.R ≤ c.r := by rw [c.r_eq]; exact Nat.lt_two_pow_self.le
  have hs : c.dS ≤ c.S := by rw [c.S_eq]; exact Nat.lt_two_pow_self.le
  refine ⟨⟨g, N, B₁, B₂, hP.trans h0, hC.trans h0, hN.trans h0, h₁.trans hr, h₂.trans hs, ?_, ?_⟩⟩
  · simpa only [L1, H1, c.r0_eq] using off₁
  · simpa only [L2, H2, c.r_eq] using off₂

namespace Data
variable (g : Data c)

lemma P_upper : g.P ≤ c.r0 := by
  exact (Nat.le_self_pow (by rw [shield_eq]; decide : shield 100 ≠ 0) g.P).trans g.P_small

/-- Factor chosen to get capacity per axis exactly the number of catalysts;
see `capacity`. -/
def layout : Layout c where
  M := g.F.M
  factor := 2 * (g.h + g.F.m * g.F.h) * (4 * radixD c.M)
  M_pos := g.F.M_pos
  M_le := g.P_M.trans g.P_upper
  factor_pos := by
    have hh : 0 < g.h := g.F.h_pos.trans_le g.h_le
    have hd : 0 < radixD c.M := by unfold radixD; positivity
    exact Nat.succ_le_of_lt (by positivity)
  factor_le := by
    have hp : 0 < g.P := lt_of_lt_of_le (by decide) g.P_min
    have h16 : 16 ≤ g.P := le_trans (by decide) g.P_min
    have hh : g.h ≤ g.P * g.P := g.P_h.trans (Nat.le_mul_of_pos_right _ hp)
    have hm := Nat.mul_le_mul g.P_m (g.h_le.trans g.P_h)
    calc
      _ ≤ 2 * (g.P * g.P + g.P * g.P) * (4 * g.P) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add hh hm))
          (Nat.mul_le_mul_left _ g.P_radix)
      _ = 16 * g.P ^ 3 := by ring
      _ ≤ g.P * g.P ^ 3 := Nat.mul_le_mul_right _ h16
      _ = g.P ^ 4 := by ring
      _ ≤ g.P ^ shield 100 := Nat.pow_le_pow_right hp (by rw [shield_eq]; decide)
      _ ≤ c.r0 := g.P_small
  bits := 3 + g.d + (shield 10000 * c.M - 1)
  binary := by
    rw [g.binary, pow_add, pow_add]
    unfold radixD
    ring

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data

end
