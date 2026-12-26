import Conjectures.Erdos.P388.Part066
import Conjectures.Erdos.P388.Part067
import Conjectures.Erdos.P388.Part093
import Conjectures.Erdos.P388.Part094
import Conjectures.Erdos.P388.Part100

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.FibreMargins
section FileFibreMargins
noncomputable section

section
namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real

def registerWidth (p : Params) (g : ℝ) (j : ℕ) : ℕ :=
  (2 * radius g p.k + 1) * (j + 1)

structure Margins (p : Params) {T J : ℕ} (P : Prices T J) (N U j : ℕ) (ω : ℝ) : Prop where
  regime : Regime p N ω P.g P.M
  gamma : P.Γ = fixedΓ p (xWeight p P.M) (yWeight p P.M) (gain p P.M)
  cap : P.Γ + P.g ≤ P.D
  precision : 6 * ((p.b : ℝ) + p.m + 1) * ω ≤ P.g
  leading : N ≤ U
  rows : max P.D P.R < U * (32 * P.g)
  size : 6 ≤ T
  order : 2 * j ≤ J
  charges : (10 * (U : ℝ) + 15) * p.k ≤ P.g * P.M / 8
  coding : 70 * (p.k : ℝ) + 10 * ((p.b : ℝ) + p.m) ≤ ω * P.M
  radix : p.θ = Final.Fixed.radix ω P.M
  tilt : log 3 ≤ ω * P.tilt

namespace Margins

variable {p : Params} {T J N U j : ℕ} {P : Prices T J} {ω : ℝ}
    (h : Margins p P N U j ω)
include h

theorem n_le : p.n ≤ U * p.k :=
  h.regime.degree.le.trans (Nat.mul_le_mul_right _ h.leading)

omit h in
theorem j_le (P : Prices T J) : 3 * J ≤ T := by
  have hl : P.g ≤ P.D := by linarith only [P.slack_pos, P.slack_le, P.price_le]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply (mul_le_mul_iff_left₀ P.slack_pos).mp
  linarith only [P.truncation, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) J)]

theorem t_pos : 0 < T := lt_of_lt_of_le (by decide : 0 < 6) h.size

theorem orders : 3 * (j + 1) ≤ T ∧ j ≤ J ∧ J ≤ T := by
  have h₁ := h.size
  have h₂ := j_le P
  have h₃ := h.order
  omega

theorem width_le : registerWidth p P.g j ≤ U * p.k * T := by
  have h₁ := h.regime.radius_small
  have hk := h.regime.kpos
  have ht := h.orders.1
  have hu := h.regime.positive.trans_le h.leading
  have h₂ : 2 * radius P.g p.k + 1 ≤ p.k * 3 := by omega
  rw [registerWidth]
  calc
    _ ≤ p.k * 3 * (j + 1) := Nat.mul_le_mul_right _ h₂
    _ = p.k * (3 * (j + 1)) := Nat.mul_assoc _ _ _
    _ ≤ U * p.k * T := Nat.mul_le_mul (Nat.le_mul_of_pos_left p.k hu) ht

theorem width_price :
    (registerWidth p P.g j : ℝ) * (log p.x - log p.k) ≤ P.g * T * P.M / 4 := by
  have hh := h.regime
  have h₁ := mul_le_mul_of_nonneg_right hh.first (Ratio.log_nat_nonneg p.x)
  have h₂ : (2 * (radius P.g p.k : ℝ) + 1) * (log p.x - log p.k) ≤
      3 * P.g * P.M / 4 := by
    have he : P.g * P.M = P.g * p.k * log p.x := by rw [hh.mass]; ring
    linarith only [hh.radius_loss, h₁, he, Ratio.log_nat_nonneg p.k]
  have hj : (j : ℝ) + 1 ≤ T / 3 := by
    have hs : (3 : ℝ) * (j + 1) ≤ T := by exact_mod_cast h.orders.1
    linarith
  rw [registerWidth]
  push_cast
  have hm := P.main_pos
  have hg := P.slack_pos
  have h₃ := mul_le_mul h₂ hj (by positivity) (by positivity)
  linarith only [h₃]

theorem small_precision : 6 * ω ≤ P.g := by
  linarith only [h.precision, mul_nonneg (Nat.cast_nonneg (α := ℝ) p.b) h.regime.ωpos.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p.m) h.regime.ωpos.le]

theorem charge_le :
    3 * targetCharge p.B₀ U p.k + 7 * (U : ℝ) * p.k ≤ P.g * P.M / 4 := by
  rw [targetCharge]
  linarith only [h.charges, h.regime.clearing,
    mul_le_mul_of_nonneg_right h.small_precision P.main_pos.le]

theorem charge_half : targetCharge p.B₀ U p.k ≤ P.M / 2 := by
  linarith only [h.charge_le, mul_le_mul_of_nonneg_right h.regime.gsmall P.main_pos.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) U) (Nat.cast_nonneg p.k), P.main_pos]

theorem tags {a c : ℕ} (ha : a < registerWidth p P.g j) (hc : c < registerWidth p P.g j) :
    ((a : ℝ) + c) * (log p.x - log p.k) + 3 * T * targetCharge p.B₀ U p.k +
      J * log (U * p.k).lcmUpto ≤ 2 * P.tag := by
  have hg := sub_nonneg.mpr (Ratio.log_mono_nat h.regime.xge)
  have h₁ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha.le) hg).trans h.width_price
  have h₂ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc.le) hg).trans h.width_price
  have h₃ := mul_le_mul ((Nat.cast_le (α := ℝ)).mpr h.orders.2.2)
    (log_lcmUpto_le (U * p.k)) (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.cast_mul] at h₃
  unfold Prices.tag
  linarith only [h₁, h₂, h₃,
    mul_le_mul_of_nonneg_right h.charge_le (Nat.cast_nonneg (α := ℝ) T)]

theorem index_le {σ : Type} {w : σ → ℝ} {q : σ}
    (hw : ∀ i, 0 ≤ w i) (hqx : w q = xWeight p P.M) {I : Bool → Finset (σ →₀ ℕ)}
    (hI : ∀ t, ∀ i ∈ I t, Finsupp.weight w i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t, i q < U * p.k * T := by
  intro t i hi
  have hq : 32 * P.g ≤ p.k * w q := by rw [hqx]; exact h.regime.xlower
  apply index_of_budget hw hq h.rows h.t_pos
  apply (hI _ _ hi).trans
  rw [Prices.budget]
  split
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by linarith only [P.slack_pos])).trans
        (P.price_le.trans (le_max_left _ _))) (Nat.cast_nonneg _)

end Margins

end Consecutive.Fibre
end
end
end FileFibreMargins

-- Runs.FibreSlots
section FileFibreSlots
section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real MvPolynomial WittGrid
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω : ℝ}
    {len : Entry L R → ℕ} {z : Slot len → ℤ} {u : ℤ}

theorem eval_target_digits (hz : Target p u z) (e : Entry L R) :
    MvPolynomial.eval z (digitPoly len e) = p.entries u e := by
  have he := eval_digitPoly z e
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _] at he
  exact he.trans (hz.values e)

theorem slot_digit_cost {x : Slot len → ℂ} {V : ℝ} (hV : 0 ≤ V)
    (hx : ∀ i, i ≠ .x → ‖x i‖ + 1 ≤ exp V) (e : Entry L R) :
    Cost (MvPolynomial.translate x (MvPolynomial.map (Int.castRingHom ℂ)
      (digitPoly len e))) (len e * V + log (len e)) :=
  digits_cost (z := x) .radix (Slot.digit e) hV (hx .radix (by simp))
    (fun i => hx (.digit e i) (by simp))

namespace Margins

variable (h : Margins p P N U j ω)
include h

theorem center_le : centerUnit p.k ≤ p.θ := by
  have hp : 0 < centerUnit p.k := Nat.pow_pos (Nat.lcmUpto_pos _) (n := 2)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr h.regime.adm.radix)).mp
  apply le_trans _ h.regime.radixLower
  rw [centerUnit, Ratio.log_nat_pow]
  have h₁ := log_lcmUpto_le (4*p.k+1)
  push_cast at h₁ ⊢
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast h.regime.kpos
  linarith only [h₁, hk, h.coding, Nat.cast_nonneg (α := ℝ) p.b, Nat.cast_nonneg (α := ℝ) p.m]

theorem radix_bound : (p.θ : ℝ) + 1 ≤ exp (ω * P.wide) := by
  have h₁ := Nat.ceil_lt_add_one (exp_pos (ω * P.M)).le
  have h₂ := one_le_exp (mul_nonneg h.regime.ωpos.le P.main_pos.le)
  have h₃ := Real.exp_le_exp.mpr h.tilt
  rw [Real.exp_log (by norm_num)] at h₃
  rw [h.radix, Final.Fixed.radix, Prices.wide, mul_add, exp_add]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (exp_pos (ω*P.M)).le]

theorem coord (hz : Target p u z) :
    ∀ i, i ≠ .x → ‖(z i : ℂ)‖ + 1 ≤ exp (ω * P.wide) := by
  intro i hi
  apply le_trans _ h.radix_bound
  apply add_le_add_left
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  apply Nat.cast_le.mpr
  cases i with
  | x => exact (hi rfl).elim
  | unit => rw [hz.unit, Int.natAbs_natCast]; exact h.center_le
  | radix => rw [hz.radix, Int.natAbs_natCast]
  | digit e i => exact (hz.small e i).le

theorem target (hz : Target p u z) (hu : |u| ≤ (radius P.g p.k : ℤ)) :
    TranslationCost .x p.B₀ (U * p.k) (fun i => (z i : ℂ))
      (slotWeight len (log p.x - log p.k) (ω * P.wide)) (targetCharge p.B₀ U p.k) := by
  have h₁ := (Regime.x_offset hu).1
  have h₂ := h.regime.radius_small
  refine target_translationCost (q := (.x : Slot len)) (z := fun i => (z i : ℂ))
    (w := slotWeight len (log p.x - log p.k) (ω * P.wide)) h.regime.adm.clearing h.regime.kpos h.regime.xge
    (X₀ := p.X₀ u) (by omega) (by rw [hz.x, Int.cast_natCast]) rfl ?_ U
  intro i hi
  cases i <;> first | exact (hi rfl).elim | exact h.coord hz _ hi

theorem target_rows {I : Bool → Finset (Slot len →₀ ℕ)}
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight len (xWeight p P.M) ω) i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight len (log p.x - log p.k) (ω * P.wide)) i ≤ P.budget t * P.wide := by
  intro t i hi
  apply le_trans _ (mul_le_mul_of_nonneg_right (hI t i hi) P.wide_nonneg)
  apply weight_mono_scaled
  intro t
  cases t <;> try exact le_rfl
  change log p.x - log p.k ≤ xWeight p P.M * P.wide
  rw [← h.regime.x_mass, Prices.wide]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right P.tilt_nonneg) h.regime.x_nonneg

theorem index_slot {I : Bool → Finset (Slot len →₀ ℕ)}
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight len (xWeight p P.M) ω) i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t, i .x < U * p.k * T :=
  h.index_le (slotWeight_nonneg len h.regime.x_nonneg h.regime.ωpos.le) rfl hI

theorem code_bound (L R : ℕ) :
    code p ω P.M L R .D * ω ≤ 5 ∧ code p ω P.M L R .Y * ω ≤ 5 := by
  constructor
  · linarith only [h.regime.code_d L R, h.regime.dupper, h.regime.wsmall]
  · linarith only [h.regime.code_y L R, h.regime.yupper]

theorem digit_weight (L R : ℕ) :
    p.b * (code p ω P.M L R .D * ω) + p.n * xWeight p P.M +
      p.m * (code p ω P.M L R .Y * ω) ≤ P.D := by
  have hc := h.cap
  rw [h.gamma, fixedΓ, gain] at hc
  linarith only [hc, h.precision, h.regime.ωpos, P.slack_pos,
    mul_le_mul_of_nonneg_left (h.regime.code_d L R) (Nat.cast_nonneg p.b),
    mul_le_mul_of_nonneg_left (h.regime.code_y L R) (Nat.cast_nonneg p.m)]

omit h in
theorem log_length (n : ℕ) : log n ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hn)]

theorem digit_overhead (L R : ℕ) :
    p.b * log (code p ω P.M L R .D) + p.m * log (code p ω P.M L R .Y) ≤ P.M / 2 := by
  apply (mul_le_mul_iff_left₀ h.regime.ωpos).mp
  have hd := (mul_le_mul_of_nonneg_right (log_length _) h.regime.ωpos.le).trans
    (h.code_bound L R).1
  have hy := (mul_le_mul_of_nonneg_right (log_length _) h.regime.ωpos.le).trans
    (h.code_bound L R).2
  linarith only [h.coding, Nat.cast_nonneg (α := ℝ) p.k,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.b),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg p.m)]

theorem target_multiplier {z : Slot (code p ω P.M L R) → ℤ}
    (hz : Target p u z) (hu : |u| ≤ (radius P.g p.k : ℤ)) :
    Cost (MvPolynomial.translate (fun i => (z i : ℂ))
      (ordinaryMultiplier ℂ p (code p ω P.M L R))) P.multiplier := by
  have hV := mul_nonneg h.regime.ωpos.le P.wide_nonneg
  have hd := slot_digit_cost (x := fun i => (z i : ℂ)) hV (h.coord hz) .D
  have hy := slot_digit_cost (x := fun i => (z i : ℂ)) hV (h.coord hz) .Y
  apply ((h.target hz hu).multiplier_cost h.n_le hd hy p.b p.m).mono
  rw [slotWeight, Prices.multiplier]
  have hx : log p.x - log p.k ≤ xWeight p P.M * P.wide := by
    rw [← h.regime.x_mass, Prices.wide]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right P.tilt_nonneg) h.regime.x_nonneg
  linarith only [h.digit_overhead L R, h.charge_half,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg p.n),
    mul_le_mul_of_nonneg_right (h.digit_weight L R) P.wide_nonneg]

end Margins

end Consecutive.Fibre
end
end
end FileFibreSlots

-- Runs.FibreHelpers
section FileFibreHelpers
section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

def helperWeight (D R ω : ℝ) (b m : ℕ) : ℝ :=
  (max D R + 10 * ((b : ℝ) + m)) / ω

def helperBudget (D R ω : ℝ) (b m U k : ℕ) (ξ E : ℝ) : ℝ :=
  helperWeight D R ω b m * ξ + 4 * E + 7 * (U : ℝ) * k

theorem helperCharge_nonneg (B U k d : ℕ) (a : ℤ) : 0 ≤ helperCharge B U k d a := add_nonneg (add_nonneg (Real.log_natCast_nonneg _) (by positivity))
    (mul_nonneg (by positivity) (div_nonneg Real.posLog_nonneg (Nat.cast_nonneg _)))

namespace Margins

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω ξ E : ℝ}
    {x : Slot (code p ω P.M L R) → ℂ}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    (h : Margins p P N U j ω)
include h

theorem helper_weight_nonneg : 0 ≤ helperWeight P.D P.R ω p.b p.m :=
  div_nonneg (add_nonneg (P.price_pos.le.trans (le_max_left _ _)) (by positivity))
    h.regime.ωpos.le

theorem helper_digit {n : ℕ} (hn : n * ω ≤ 5) (hξ : 1 ≤ ξ) :
    n * ξ + log n ≤ 10 * (ξ / ω) := by
  have hd := mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_one] at hd
  rw [← mul_div_assoc, le_div_iff₀ h.regime.ωpos]
  have hl := mul_le_mul_of_nonneg_right ((log_length n).trans hd) h.regime.ωpos.le
  linarith only [hl, mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ ξ)]

theorem helper_multiplier (hξ : 1 ≤ ξ)
    (hx : TranslationCost .x p.B₀ (U * p.k) x (slotWeight _ 0 ξ) E) :
    Cost (MvPolynomial.translate x (ordinaryMultiplier ℂ p (code p ω P.M L R)))
      (10 * ((p.b : ℝ) + p.m) * (ξ / ω) + E) := by
  have hv : 0 ≤ ξ := by linarith
  have hcoord : ∀ i, i ≠ .x → ‖x i‖ + 1 ≤ exp ξ := by
    intro i hi
    cases i <;> first | exact (hi rfl).elim | exact hx.other _ hi
  have hd := slot_digit_cost (x := x) hv hcoord .D
  have hy := slot_digit_cost (x := x) hv hcoord .Y
  apply (hx.multiplier_cost h.n_le hd hy p.b p.m).mono
  rw [slotWeight]
  linarith only [
    mul_le_mul_of_nonneg_left (h.helper_digit (h.code_bound L R).1 hξ) (Nat.cast_nonneg p.b),
    mul_le_mul_of_nonneg_left (h.helper_digit (h.code_bound L R).2 hξ) (Nat.cast_nonneg p.m)]

theorem helper_rows (hξ : 1 ≤ ξ)
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t) :
    ∀ t, ∀ i ∈ I t, Finsupp.weight (slotWeight _ 0 ξ) i ≤
      max P.D P.R * T * (ξ / ω) := by
  have hratio := div_nonneg (by linarith : 0 ≤ ξ) h.regime.ωpos.le
  intro t i hi
  have ht : P.budget t ≤ max P.D P.R * T := by
    rw [Prices.budget]
    split
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        ((sub_le_self _ (by linarith only [P.slack_pos])).trans
          (P.price_le.trans (le_max_left _ _))) (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right ((hI t i hi).trans ht) hratio)
  apply weight_mono_scaled
  intro i
  cases i with
  | x => exact mul_nonneg h.regime.x_nonneg hratio
  | _ => exact (mul_div_cancel₀ ξ h.regime.ωpos.ne').symm.le

theorem helper_bound (hξ : 1 ≤ ξ) (hE : 0 ≤ E)
    (hx : TranslationCost .x p.B₀ (U * p.k) x (slotWeight _ 0 ξ) E)
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (alt : Bool) (a c : Fin (registerWidth p P.g j)) (r : Decode.Row I)
    (v : Mon (Slot (code p ω P.M L R)) J) :
    ‖coupledProbe .x p.B₀ (U * p.k) T J J I (ordinaryMultiplier ℂ p (code p ω P.M L R))
        x alt a.val c.val r v‖ ≤
      exp (T * helperBudget P.D P.R ω p.b p.m U p.k ξ E) := by
  have hv : 0 ≤ 10 * ((p.b : ℝ) + p.m) * (ξ / ω) :=
    mul_nonneg (by positivity) (div_nonneg (by linarith only [hξ]) h.regime.ωpos.le)
  apply (coupledProbe_bound hx h.t_pos h.orders.2.2 (h.index_slot hI)
    (a.isLt.trans_le h.width_le) (c.isLt.trans_le h.width_le) hv hE
    (h.helper_multiplier hξ hx) (R := fun _ => max P.D P.R * T * (ξ / ω))
    (h.helper_rows hξ hI) (G := 0) (by simp [slotWeight]) alt r v).trans
  apply Real.exp_le_exp.mpr
  rw [probeBudget, helperBudget, helperWeight, Nat.cast_mul]
  have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hv
  simp only [div_eq_mul_inv] at hu ⊢
  split <;> linarith only [hu]

end Margins

end Consecutive.Fibre
end
end
end FileFibreHelpers

-- Runs.FibreTiny
section FileFibreTiny
section
noncomputable section

namespace Consecutive.Fibre

open Real Filter

variable {U k d b m ℓ s B₀ : ℕ} {a : ℤ} {D R ω ξ χ H A B ε δ : ℝ}

theorem main_le_charge (B₀ U k d : ℕ) (a : ℤ) :
    (U : ℝ) * k ≤ helperCharge B₀ U k d a := by
  have ht : 0 ≤ U * (k : ℝ) * (log⁺ ‖a‖ / d) :=
    mul_nonneg (by positivity) (div_nonneg Real.posLog_nonneg (Nat.cast_nonneg _))
  rw [helperCharge, targetCharge]
  linarith only [ht, Real.log_natCast_nonneg B₀, Nat.cast_nonneg (α := ℝ) k]

theorem helperBudget_le (hχ : 0 ≤ χ) (hH : 0 ≤ H) (hξ : 0 ≤ ξ)
    (hw : helperWeight D R ω b m ≤ exp (350 * χ))
    (hcharge : helperCharge B₀ U k d a ≤ exp (-500 * χ) / 50 * H)
    (hslots : ξ ≤ exp (-500 * χ) / 25 * H) :
    helperBudget D R ω b m U k ξ (helperCharge B₀ U k d a) ≤ exp (-140 * χ) * H := by
  have h₁ := mul_le_mul hw hslots hξ (exp_pos _).le
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show -500 * χ ≤ -140 * χ by linarith only [hχ])) hH
  have h₃ := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show 350 * χ + -500 * χ ≤ -140 * χ by linarith only [hχ])) hH
  rw [exp_add] at h₃
  rw [helperBudget]
  linarith only [h₁, h₂, h₃, hcharge, main_le_charge B₀ U k d a,
    mul_nonneg (exp_pos (-140 * χ)).le hH]

theorem helperSlots_le {c : ℕ} (hA : 1 ≤ A) (hH : 2 * A ≤ H)
    (hℓ : 0 < ℓ) (hℓ' : (ℓ : ℝ) ≤ 2 * A * H) (hd : 0 < d) (hc : c ≤ d)
    (hB : B ≤ exp (-500 * χ) / 50 * H)
    (hdH : (d : ℝ) * log H ≤ exp (-500 * χ) / 300 * H) :
    B + ((c : ℝ) + 2) * log ℓ ≤ exp (-500 * χ) / 25 * H := by
  have hH₁ : 1 ≤ H := by linarith only [hA, hH]
  have hH₀ := zero_lt_one.trans_le hH₁
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr hℓ)
    (hℓ'.trans (mul_le_mul_of_nonneg_right hH hH₀.le))
  rw [Real.log_mul hH₀.ne' hH₀.ne'] at h₁
  have h₂ : (c : ℝ) + 2 ≤ 3 * d := by
    have h₃ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [h₃, (Nat.cast_le (α := ℝ)).mpr hc]
  linarith only [hB, hdH, mul_le_mul h₂ h₁ (Real.log_natCast_nonneg _) (by positivity)]

structure HelperScale (k U d s : ℕ) (χ A H B : ℝ) : Prop where
  degree_le : d ≤ k
  slots : ∀ {ℓ c : ℕ}, d < ℓ → (ℓ : ℝ) ≤ 2 * A * H → c ≤ d →
    B + ((c : ℝ) + 2) * log ℓ ≤ exp (-500 * χ) / 25 * H
  charge : ∀ {ℓ : ℕ} {a : ℤ}, d < ℓ → (ℓ : ℝ) ≤ 2 * A * H →
    1 ≤ a → a ≤ d * (ℓ : ℤ) ^ (2 * s) →
    helperCharge (clearing d (U * k)) U k d a ≤ exp (-500 * χ) / 50 * H

theorem eventually_helperScale (hA : 1 ≤ A) (hU : 0 < U) (s : ℕ)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ)
    (ht : U * ε + δ ≤ exp (-500 * χ) / 50) :
    ∀ᶠ k : ℕ in atTop, ∀ H : ℝ, 2 * A ≤ H → k * log k ≤ H →
      HelperScale k U (fibreDegree ε k) s χ A H ((U * ε + δ) * H) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_degree_cost hε (by linarith only [hε'] : ε < 1)
      (show 0 < exp (-500 * χ) / 300 by positivity),
    eventually_log_expression_le (C₁ := 5) hU hε hε' hδ
      (show (0 : ℝ) ≤ 4 * s + 2 by positivity)] with k hk hc he
  intro H hH hkH
  have hH₀ : 0 < H := by linarith only [hA,hH]
  have hB := mul_le_mul_of_nonneg_right ht hH₀.le
  obtain ⟨hd,hdk,_⟩ := fibreDegree_bounds hε.le (by linarith only [hε']) hk
  refine ⟨hdk, ?_, ?_⟩
  · intro ℓ c hl hℓ hc'
    exact helperSlots_le hA hH (hd.trans hl) hℓ hd hc' hB
      (hc 1 H le_rfl hH₀ hkH).2.1
  · intro ℓ a hl hℓ ha ha'
    have hv : ‖(5 * k : ℤ)‖ = 5 * (k : ℝ) := by
      rw [Int.norm_eq_abs,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,abs_of_nonneg (by positivity)]
    have h₁ := he H a (5 * k) (U * k) hH₀ hkH hv.le
      (parameter_log_bound hA hH hℓ hl ha ha') le_rfl
    rw [hv, Nat.cast_mul] at h₁
    rw [helperCharge, targetCharge]
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁, hB, Nat.cast_nonneg (α := ℝ) (fibreDegree ε k)]

end Consecutive.Fibre
end
end
end FileFibreTiny

-- Runs.FibreAtPlace
section FileFibreAtPlace
section
noncomputable section

namespace Consecutive.Fibre

open Realize Detect Final.Fixed IntegerProbe Real NumberField
open OAI.NumberTheory.Transcendence.PolyAction

variable {K : Type} [Field K]

theorem embedding_entry {σ : Type} {I : Bool → Finset (σ →₀ ℕ)} {q : σ}
    {B N T J n b m L : ℕ} {D Y : MvPolynomial σ ℤ} {x : σ → K}
    {alt : Bool} {a c : Fin L} {r : Decode.Row I} {v : Mon σ J} (w : InfinitePlace K) :
    w (Binomial.entry K q B N T J n b m D Y x alt a c r v) =
      ‖coupledProbe q B N T J J I (multiplier ℂ q B n b m D Y)
        (w.embedding ∘ x) alt a.val c.val r v‖ := by
  have he := Decode.map_coupled w.embedding q B N T J J I
    (multiplier K q B n b m D Y) x alt a.val c.val
  rw [Decode.map_fixed] at he
  rw [← w.norm_embedding_eq, ← he]
  rfl

namespace Margins

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω ξ E χ H : ℝ}
    {x : Slot (code p ω P.M L R) → K}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    (h : Margins p P N U j ω)
include h

theorem helper_at_infinity (w : InfinitePlace K) (hξ : 1 ≤ ξ) (hE : 0 ≤ E)
    (hx : TranslationCost .x p.B₀ (U * p.k) (w.embedding ∘ x) (slotWeight _ 0 ξ) E)
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (hb : helperBudget P.D P.R ω p.b p.m U p.k ξ E ≤ exp (-140 * χ) * H)
    (alt : Bool) (a c : Fin (registerWidth p P.g j)) (r : Decode.Row I)
    (v : Mon (Slot (code p ω P.M L R)) J) :
    w (Binomial.entry K .x p.B₀ (U * p.k) T J p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y) x alt a c r v) ≤ exp (exp (-140 * χ) * (T * H)) := by
  rw [embedding_entry]
  apply (h.helper_bound hξ hE hx hI alt a c r v).trans
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg T)]

end Margins

end Consecutive.Fibre
end
end
end FileFibreAtPlace

-- Runs.FibreFixed
section FileFibreFixed
section
noncomputable section

namespace Consecutive.Fibre.Margins

open Realize Detect Final.Fixed IntegerProbe Real MvPolynomial

variable {p : Params} {T J N U j L R : ℕ} {P : Prices T J} {ω : ℝ}
    {Λ : Type} {u : Λ → ℤ} {z : Λ → Slot (code p ω P.M L R) → ℤ}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    (h : Margins p P N U j ω)

include h

theorem saving (hu : ∀ l, |u l| ≤ (radius P.g p.k : ℤ)) (hz : ∀ l, Target p (u l) (z l))
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t) :
    ∃ S : Bool → Λ → ProbeIndex I j (registerWidth p P.g j) → ℤ,
      Saving S P (Prices.divisor (shared p P.g) T J J) ∧
      ∀ (K : Type*) [Field K] [CharZero K] (alt : Bool) (l : Λ)
        (v : ProbeIndex I j (registerWidth p P.g j)),
        (S alt l v : K) = targetArray K .x p.B₀ (U * p.k) T J j (registerWidth p P.g j)
          p.n p.b p.m (digitPoly _ .D) (digitPoly _ .Y) I z alt l v := by
  have hn : p.k ≤ p.n := h.regime.degree.symm ▸ Nat.le_mul_of_pos_left _ h.regime.positive
  have hg := (h.regime.divisor (u := 0) (by simp)).2.2
  rw [← h.gamma] at hg
  exact saving_of_target_data (x := p.x) (D₀ := p.D) (y := p.y) (b := p.b) (m := p.m)
    (h := radius P.g p.k) (z := z) (X₀ := fun l => p.X₀ (u l))
    (fun l => (hz l).x) (fun l => eval_target_digits (hz l) .D)
    (fun l => eval_target_digits (hz l) .Y) h.regime.adm.n h.n_le
    (h.regime.radius_small.trans hn) (fun l => (Regime.x_offset (hu l)).1)
    (fun l => (Regime.x_offset (hu l)).2) h.t_pos (h.index_slot hI) h.width_le h.orders.2.1
    h.regime.shared_pos hg (fun l => h.target (hz l) (hu l))
    (fun l => h.target_multiplier (hz l) (hu l)) (h.target_rows hI)
    (fun _ ha _ hc => h.tags ha hc)

end Consecutive.Fibre.Margins
end
end
end FileFibreFixed

-- Runs.FibreReadout
section FileFibreReadout
section
noncomputable section

namespace Consecutive.Fibre.Margins

open Realize Detect Final.Fixed IntegerProbe Real NumberField IntegerProxy Price
open OAI.NumberTheory.Transcendence.PolyAction

variable {K : Type} [Field K] [NumberField K]
    {p : Params} {T J N U j L R V : ℕ} {P : Prices T J} {ω : ℝ}
    {Q : ProbeParameters}
    {I : Bool → Finset (Slot (code p ω P.M L R) →₀ ℕ)}
    {x : Q.I × Q.Target → Slot (code p ω P.M L R) → 𝓞 K}
    {z : Q.Target → Slot (code p ω P.M L R) → ℤ} {u : Q.Target → ℤ}
    {G : Readout.Tags Q (Mon (Slot (code p ω P.M L R)) J) (Fin V) (𝓞 K)}
    {S : Readout.Rows Q (Decode.Row I) (Mon (Slot (code p ω P.M L R)) J) (𝓞 K)}
    (h : Margins p P N U j ω)

include h

theorem readout
    (hV : V = registerWidth p P.g j)
    (hf : Binomial.OnFibre j G S .x p.B₀ (U * p.k) T p.n p.b p.m
      (digitPoly _ .D) (digitPoly _ .Y) x)
    (hH : P.H = Q.H) (hζ : Q.σ.zeta ≤ P.ζ) (hQ : 0 ≤ Q.H)
    (hx : ∀ l k, x (Q.star,l) k = (z l k : 𝓞 K))
    (hu : ∀ l, |u l| ≤ (radius P.g p.k : ℤ)) (hz : ∀ l, Target p (u l) (z l))
    (hI : ∀ t, ∀ i ∈ I t,
      Finsupp.weight (slotWeight (code p ω P.M L R) (xWeight p P.M) ω) i ≤ P.budget t)
    (hh : ∀ i : Readout.Helpers Q, ∀ (w : InfinitePlace K) l o (v v' : Fin V)
      (r : Decode.Row I) a, w (Binomial.entry K .x p.B₀ (U * p.k) T J p.n p.b p.m
        (digitPoly _ .D) (digitPoly _ .Y)
        (Readout.coefficient ∘ x (i.val,l)) a v v' r o)
        ≤ exp (exp (-140 * Q.X) * Readout.weight Q T)) :
    Readout.Entries T G S P.first (Prices.divisor (shared p P.g) T J J) := by
  subst V
  obtain ⟨A,hA,hc⟩ := h.saving hu hz hI
  exact hf.entries hH hζ hQ hx hA (hc K) hh

end Consecutive.Fibre.Margins
end
end
end FileFibreReadout
