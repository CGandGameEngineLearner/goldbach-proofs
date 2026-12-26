import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Orders
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Dyadic

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Quote.lean
   Uses the Goldbach interfaces and explicit inequalities. -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp
open scoped Classical

open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)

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

private lemma bill_nn (j : g.Rung) : 0 ≤ pairBill g p j := add_nonneg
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
    have hL : g.F.L ≤ g.F.M := g.F.le
    have hh : 0 < g.h := g.F.h_pos.trans_le g.h_le
    calc
      c.k * g.F.L ≤ c.k * (2 * g.F.M) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 * (c.k * (2 * g.F.M)) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hh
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
  have h : book₁ f ≤ book₂ f := by
    unfold book₁ book₂
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [c.r_eq,c.S_eq]
    apply expLe
    have := c.levels.ds
    omega
  split_ifs
  · exact Nat.le_of_lt_succ H.hi.isLt
  · exact Nat.le_of_lt_succ H.lo.isLt
  · exact le_trans (Nat.le_of_lt_succ K.hi.isLt) h
  · exact le_trans (Nat.le_of_lt_succ K.lo.isLt) h

def credit :=
  g.F.credit * (2 * g.cap₁ f + g.F.m * (2 * (g.cap₂ f : ℝ)))

lemma system_credit :
    f.b * g.credit f = 2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f := by
  rw [g.capacity]
  simp only [credit, EucFrame.credit, layout]
  push_cast
  ring

private lemma rounding : g.excess f * g.rate₂ ≤ f.w := by
  have margin : margin c.M ≤ 1 := by
    unfold Box.margin
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by
        have hh : 1 ≤ radixD c.M := Nat.one_le_pow _ _ (by decide)
        have : (1:ℝ) ≤ radixD c.M := by exact_mod_cast hh
        linarith) |>.trans (by norm_num)
  unfold rate₂
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right margin _) (by positivity))
  unfold EucFrame.credit
  norm_cast
  have hp : 1024 ≤ g.P := g.P_min
  have hp0 : 0 < g.P := by omega
  have h₁ := g.h_le.trans g.P_h
  have h₂ := g.P_m
  have h₃ := g.P_k
  have h₄ := g.P_M
  have h₅ := g.F.le.trans g.P_M
  rw [excess, mul_assoc]
  calc
    _ ≤ 2 * (g.P * g.lot f * (g.P * (g.P * (2 * (g.P * (2 * g.P)))) + g.P * g.P + 1)) := by
        gcongr
    _ = g.lot f * (8 * g.P^5 + 2 * g.P^3 + 2 * g.P) := by ring
    _ ≤ g.lot f * g.P ^ shield 100 := by
      apply Nat.mul_le_mul_left
      have h35 := Nat.pow_le_pow_right hp0 (by decide : 3 ≤ 5)
      have h15 := Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) g.P
      have h56 := Nat.mul_le_mul_right (g.P^5) hp
      calc
        _ ≤ g.P^5 * g.P := by rw [mul_comm (g.P^5)]; omega
        _ = g.P^6 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hp0 (by rw [shield_eq]; decide)
    _ ≤ f.w := Nat.div_mul_le_self ..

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
  have pos : 0 < g.cap := by
    have hh : 0 < g.P := lt_of_lt_of_le (by decide) g.P_min
    exact pow_pos hh _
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
  have hS : c.S ≤ f.w := by
    rw [f.w_eq]
    exact (Nat.lt_two_pow_self.le.trans (le_of_eq c.s_eq.symm)).trans
      (f.d_low.trans (Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)))
  have hr : c.r ≤ c.S := by
    rw [c.r_eq,c.S_eq]
    apply expLe
    have := c.levels.ds
    omega
  have b₁ : (g.B₁ : ℝ) ≤ f.w := by exact_mod_cast g.B₁_small.trans (hr.trans hS)
  have b₂ : (g.B₂ : ℝ) ≤ f.w := by exact_mod_cast g.B₂_small.trans hS
  have aux : f.w * g.P ^ shield 700 ≤ g.cap * f.w := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right g.P_pos (by rw [shield_eq,shield_eq]; decide))
  have s₁ := shrink g f (g.order₁ f).mass ((g.mass₁ f).trans aux)
  have s₂ := shrink g f (g.order₂ f (g.color f K)).mass ((g.mass₂ f _).trans aux)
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
