import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Modes
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Smoothing
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageSlope -/

/-! Unit intervals in the slope coordinate and frequency packets on a dilated strip. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open Average WattProduct.Index
variable {i : Bool} {U : Strip} {F : Amplitude} {K : ℝ} {A D : ℕ+}

def note (hF : U.Good i F K) (D : ℕ+) : Test :=
  test (mode i (D.val:ℤ) (lengthen D F)) ((lengthen_good D hF).regular _)
    (B:=(MovingPlane.Hecke.stretch D U).cover) (fun _ hx =>
      let h := (lengthen_good D hF).safe hx
      ⟨h.norm_le,h.2.1.1⟩)

lemma note_val (hF : U.Good i F K) (D : ℕ+) (x : Chart) :
    (note hF D).val x = if slope i x ∈ Set.Ico 0 1 then
      lengthen D F x.2 (disc x) * osc (-(D.val:ℝ)*slope i x) else 0 := by
  change mode i (D.val:ℤ) (lengthen D F) x = _
  simp only [mode,Int.cast_natCast]

lemma note_zero (hF : U.Good i F K) {x : Chart} (hx : lead i x.2 = 0) (D : ℕ+) :
    (note hF D).val x = 0 :=
  by_contra fun h => (lengthen_good D hF).axis _ _ (mode_active h).2 hx

lemma slope_up {x : Chart} (hx : lead i x.2 ≠ 0) (b : ℝ) :
    slope i ((up b).move x) = slope i x + b := by
  rw [slope,slope,move,lead_linear,lead_linear]
  simp only [up,zero_mul,one_mul,zero_add]
  field_simp

lemma up_bottom (b : ℝ) (x : Chart) : ((up b).move x).2 = x.2 := by rw [upper]

lemma stretch_bottom {r : ℝ} (hr : 0 < r) (x : Chart) :
    ((stretch r hr).move x).2 = r • x.2 := by simp [move,stretch]

lemma inverse_bottom {r : ℝ} (hr : 0 < r) (x : Chart) :
    ((stretch r hr)⁻¹.move x).2 = r⁻¹ • x.2 := by simp [move,stretch,inv_c,inv_d]

lemma slope_stretch {r : ℝ} (hr : 0 < r) (x : Chart) :
    slope i ((stretch r hr).move x) = slope i x / r^2 := by
  rw [slope,slope,move,lead_linear,lead_linear]
  simp only [stretch,zero_mul,add_zero,zero_add]
  ring

lemma slope_inverse {r : ℝ} (hr : 0 < r) (x : Chart) :
    slope i ((stretch r hr)⁻¹.move x) = slope i x * r^2 := by
  have h := slope_stretch (i:=i) hr ((stretch r hr)⁻¹.move x)
  rw [move_inv] at h
  exact ((eq_div_iff (pow_ne_zero _ hr.ne')).mp h).symm

lemma osc_shift (t : ℝ) (z : ℤ) : osc (t+z) = osc t := by
  rw [osc_add,osc_cast,mul_one]

lemma osc_half : osc (1/2) = -1 := by
  unfold osc
  push_cast
  rw [show 2 * (Real.pi:ℂ) * Complex.I * (1/2) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

lemma card_slopes (p : ℕ) [NeZero p] (x : ℝ) (a : ℂ) :
    (∑ b : ZMod p, if x-b.val ∈ Set.Ico 0 1 then a else 0) =
      if x ∈ Set.Ico 0 (p:ℝ) then a else 0 := by
  have iff (b : ZMod p) :
      x-b.val ∈ Set.Ico 0 1 ↔ (b.val:ℤ) = ⌊x⌋ := by
    rw [Set.mem_Ico,eq_comm,Int.floor_eq_iff]
    push_cast
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  split
  next hx =>
    let n := ⌊x⌋₊
    have hn : n < p := (Nat.floor_lt hx.1).mpr hx.2
    have he : (((n:ZMod p).val:ℤ)) = ⌊x⌋ := by
      rw [ZMod.val_natCast_of_lt hn]
      exact (Int.natCast_floor_eq_floor hx.1)
    rw [sum_eq_single_of_mem (n:ZMod p) (mem_univ _),if_pos ((iff _).mpr he)]
    intro b _ hb
    exact if_neg fun h => hb (ZMod.val_injective p
      (Int.ofNat_inj.mp (((iff _).mp h).trans he.symm)))
  next hx =>
    refine sum_eq_zero fun b _ => if_neg fun h => hx ?_
    have hb : (b.val:ℝ) + 1 ≤ p := by exact_mod_cast b.val_lt
    exact ⟨by linarith [h.1,Nat.cast_nonneg (α:=ℝ) b.val],by linarith [h.2]⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageGrow -/

/-! The sum of the lower branches is exactly the grown test. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open Average WattProduct.Index
variable {i : Bool} {U : Strip} {F : Amplitude} {K : ℝ} {A D : ℕ+}

variable [Fact A.val.Prime]
lemma eval_sum {ι : Type} (s : Finset ι) (v : ι → Test) (x : Chart) :
    (∑ j ∈ s, v j).val x = ∑ j ∈ s, (v j).val x := by
  change space.subtype (∑ j ∈ s, v j) x = _
  rw [map_sum,Finset.sum_apply]
  rfl

lemma arm_bottom (b : ZMod A.val) (x : Chart) :
    ((arm (some b))⁻¹.move x).2 = (root A)⁻¹ • x.2 := by
  rw [arm_some,mul_inv_rev,up_inv,move_mul,up_bottom,inverse_bottom]
  rfl

lemma arm_slope (b : ZMod A.val) {x : Chart} (hx : lead i x.2 ≠ 0) :
    slope i ((arm (some b))⁻¹.move x) = slope i x * A.val - b.val := by
  have ht : lead i (((stretch (rad A.val) (rad_pos A.val))⁻¹).move x).2 ≠ 0 := by
    rw [inverse_bottom,lead_smul]
    exact mul_ne_zero (inv_ne_zero (rad_pos A.val).ne') hx
  rw [arm_some,mul_inv_rev,up_inv,move_mul,slope_up ht,slope_inverse,rad_sq,sub_eq_add_neg]

lemma low_note (hF : U.Good i F K) (D : ℕ+) (b : ZMod A.val) (x : Chart) :
    (shift (arm (some b)) (note hF D)).val x =
    if slope i x * A.val - b.val ∈ Set.Ico 0 1 then
      lengthen (A*D) F x.2 (disc x) * osc (-((A*D).val:ℝ)*slope i x) else 0 := by
  rw [shift_val,note_val,disc_move,arm_bottom,←lengthen_mul]
  change _ = if _ then lengthen D F ((root A)⁻¹ • x.2) (disc x) * _ else 0
  by_cases hx : lead i x.2 = 0
  · have h : lengthen D F ((root A)⁻¹ • x.2) (disc x) = 0 := by
      by_contra hn
      exact (lengthen_good D hF).axis _ _ hn (by rw [lead_smul,hx,mul_zero])
    simp [h]
  rw [arm_slope (A:=A) b hx]
  have e : -(D.val:ℝ) * (slope i x * A.val - b.val) =
      -((A*D).val:ℝ)*slope i x + (↑((D.val:ℤ)*b.val) : ℝ) := by
    rw [PNat.mul_coe]; push_cast; ring
  rw [e,osc_shift]

lemma ascent (hF : U.Good i F K) (A D : ℕ+) [Fact A.val.Prime] :
    ∑ b : ZMod A.val, shift (arm (some b)) (note hF D) = note hF (A*D) := by
  apply Subtype.ext
  funext x
  rw [eval_sum,note_val]
  simp_rw [low_note (A:=A)]
  rw [card_slopes]
  have ha : (0:ℝ) < A.val := by positivity
  have H : slope i x * A.val ∈ Set.Ico 0 (A.val:ℝ) ↔ slope i x ∈ Set.Ico 0 1 := by
    rw [Set.mem_Ico,Set.mem_Ico,mul_nonneg_iff_of_pos_right ha,and_congr_right_iff]
    intro _
    simpa only [one_mul] using (mul_lt_mul_iff_of_pos_right ha :
      slope i x * A.val < 1 * A.val ↔ slope i x < 1)
  simp only [H]

end MovingPlane.Hecke.Stage
end

/-! ### StageSlice -/

/-! The frequency-one initial test is a difference of two translates of a half interval. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open Average WattProduct.Index
variable {i : Bool} {U : Strip} {F : Amplitude} {K : ℝ} {A D : ℕ+}

def clip (i : Bool) (t : ℝ) (f : Test) : Test :=
  let s := (slope i) ⁻¹' Set.Ico 0 t
  have hs : MeasurableSet s := slope_meas i measurableSet_Ico
  have h : Regular (s.indicator f.val) := by
    obtain ⟨C,hC,H⟩ := (reg f).bound
    refine ⟨(reg f).meas.indicator hs,C,hC,fun x => ?_⟩
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]; exact H _
    rw [Set.indicator_of_notMem hx,norm_zero]; exact hC
  ⟨s.indicator f.val,h,by
    obtain ⟨B,b,hb⟩ := window f
    exact ⟨B,b,fun x hx => hb x fun e => hx (by simp [Set.indicator,e])⟩⟩

lemma clip_val (i : Bool) (t : ℝ) (f : Test) (x : Chart) :
    (clip i t f).val x = if slope i x ∈ Set.Ico 0 t then f.val x else 0 := by
  simp only [clip,Set.indicator,Set.mem_preimage]

lemma translate_note (hF : U.Good i F K) (D : ℕ+) (z : ℤ) (x : Chart) :
    (shift (up z) (note hF D)).val x =
    if slope i x - z ∈ Set.Ico 0 1 then
      lengthen D F x.2 (disc x) * osc (-(D.val:ℝ) * slope i x) else 0 := by
  rw [shift_val,note_val,up_inv,up_bottom,disc_move]
  by_cases hx : lead i x.2 = 0
  · have h : lengthen D F x.2 (disc x) = 0 := by
      by_contra hn
      exact (lengthen_good D hF).axis _ _ hn hx
    simp [h]
  rw [slope_up hx,← sub_eq_add_neg]
  rw [show -(D.val:ℝ) * (slope i x - z) =
    -(D.val:ℝ)*slope i x + (↑((D.val:ℤ)*z):ℝ) by push_cast; ring,osc_shift]

def start (hF : U.Good i F K) := clip i (1/2) (note hF 1)

lemma start_val (hF : U.Good i F K) (x : Chart) : (start hF).val x =
    if slope i x ∈ Set.Ico 0 (1/2) then
      F x.2 (disc x) * osc (-slope i x) else 0 := by
  rw [start,clip_val,note_val,lengthen_one]
  split
  next hx =>
    have h : slope i x ∈ Set.Ico 0 1 := ⟨hx.1,by linarith [hx.2]⟩
    simp [h]
  rfl

lemma subtract_start (hF : U.Good i F K) :
    start hF - shift (up (1/2)) (start hF) = note hF 1 := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sub,Pi.sub_apply,shift_val,up_inv,start_val,start_val,up_bottom,
    disc_move,note_val,lengthen_one]
  by_cases hx : lead i x.2 = 0
  · have h : F x.2 (disc x) = 0 := by_contra fun hn => hF.axis _ _ hn hx
    simp [h]
  rw [slope_up hx,show -(slope i x + -(1/2)) = -slope i x + 1/2 by ring,osc_add,osc_half]
  simp only [PNat.one_coe,Nat.cast_one,neg_mul,one_mul,Set.mem_Ico]
  split_ifs <;> first | ring1 | grind

end MovingPlane.Hecke.Stage
end

/-! ### StageDescend -/

/-! The diagonal branch lowers the power, with cancellation on the primitive test. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open Average WattProduct.Index
variable {i : Bool} {U : Strip} {F : Amplitude} {K : ℝ} {A D : ℕ+}

variable [Fact A.val.Prime]
def top (A : ℕ+) [Fact A.val.Prime] := arm (none : Option (ZMod A.val))

lemma top_val (A D : ℕ+) [Fact A.val.Prime] (hF : U.Good i F K) (x : Chart) :
    (shift (top A) (note hF D)).val x =
      if slope i x ∈ Set.Ico 0 (A.val:ℝ) then
        reduce A (lengthen D F) x.2 (disc x) * osc (-D.val * (slope i x / A.val)) else 0 := by
  rw [shift_val,note_val,top,arm_none,inv_inv,stretch_bottom,disc_move,slope_stretch,rad_sq]
  have ha : (0:ℝ) < A.val := by positivity
  have H : slope i x / A.val ∈ Set.Ico 0 1 ↔ slope i x ∈ Set.Ico 0 (A.val:ℝ) := by
    rw [Set.mem_Ico,Set.mem_Ico,le_div_iff₀ ha,div_lt_iff₀ ha,zero_mul,one_mul]
  simp only [H]
  rfl

lemma descent (hF : U.Good i F K) (A D : ℕ+) [Fact A.val.Prime] :
    shift (top A) (note hF (A*D)) =
      ∑ b : ZMod A.val, shift (up (b.val:ℤ)) (note hF D) := by
  apply Subtype.ext
  funext x
  rw [top_val,reduce_lengthen,eval_sum]
  simp_rw [translate_note,Int.cast_natCast]
  rw [card_slopes]
  have ha : (A.val:ℝ) ≠ 0 := by positivity
  rw [show -((A*D).val:ℝ) * (slope i x / A.val) = -(D.val:ℝ) * slope i x by
    rw [PNat.mul_coe,Nat.cast_mul]; field_simp]

lemma residue_value (hF : U.Good i F K) (A : ℕ+) [Fact A.val.Prime] (x : Chart) :
    (shift (top A) (note hF 1)).val x =
      if slope i x ∈ Set.Ico 0 (A.val:ℝ) then
        reduce A F x.2 (disc x) * osc (-(slope i x / A.val)) else 0 := by
  rw [top_val,lengthen_one,PNat.one_coe,Nat.cast_one,neg_one_mul]

def fragment (hF : U.Good i F K) (A : ℕ+) [Fact A.val.Prime] :=
  clip i 1 (shift (top A) (note hF 1))

lemma fragment_val (hF : U.Good i F K) (A : ℕ+) [Fact A.val.Prime] (x : Chart) :
    (fragment hF A).val x =
      if slope i x ∈ Set.Ico 0 1 then
        reduce A F x.2 (disc x) * osc (-(slope i x / A.val)) else 0 := by
  rw [fragment,clip_val,residue_value]
  split
  next h =>
    have ha : (1:ℝ) ≤ A.val := by exact_mod_cast A.pos
    exact if_pos ⟨h.1,h.2.trans_le ha⟩
  rfl

lemma fragment_move (hF : U.Good i F K) (A : ℕ+) [Fact A.val.Prime] (x : Chart) (b : ZMod A.val) :
    (ZMod.stdAddChar (-b) • shift (up (b.val:ℤ)) (fragment hF A)).val x =
    if slope i x - b.val ∈ Set.Ico 0 1 then
      reduce A F x.2 (disc x) * osc (-(slope i x / A.val)) else 0 := by
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,shift_val,up_inv,fragment_val,
    up_bottom,disc_move,Int.cast_natCast]
  by_cases hx : lead i x.2 = 0
  · have h : reduce A F x.2 (disc x) = 0 := by
      by_contra hn
      exact hF.axis _ _ hn (by rw [lead_smul,hx,mul_zero])
    simp [h]
  rw [slope_up hx,←sub_eq_add_neg]
  split
  next =>
    have he : ZMod.stdAddChar (-b) = osc ((-(b.val:ℤ):ℤ) / (A.val:ℝ)) := by
      rw [osc_mod]; simp
    rw [he,mul_left_comm,←osc_add]
    push_cast
    congr 2; ring
  exact mul_zero _

lemma residue (hF : U.Good i F K) (A : ℕ+) [Fact A.val.Prime] :
    shift (top A) (note hF 1) = ∑ b : ZMod A.val,
      ZMod.stdAddChar (-b) • shift (up (b.val:ℤ)) (fragment hF A) := by
  apply Subtype.ext
  funext x
  rw [residue_value,eval_sum]
  simp_rw [fragment_move]
  rw [card_slopes]

lemma cancel_residue (A : ℕ+) [Fact A.val.Prime] :
    ∑ b : ZMod A.val, ZMod.stdAddChar (-b) = 0 := by
  have h := AddChar.sum_mulShift (-1:ZMod A.val) (ZMod.isPrimitive_stdAddChar A.val)
  simpa using h

end MovingPlane.Hecke.Stage
end

/-! ### StageCheb -/

/-! Prime-power recurrence inside each character component and the exact normalized mass. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open Average WattProduct.Index
variable {i : Bool} {U : Strip} {F : Amplitude} {K : ℝ} {A D : ℕ+}

variable [NeZero N] [Fact A.val.Prime]
variable (χ : DirichletCharacter ℂ N) (hF : U.Good i F K)

lemma high_zero (A : ℕ+) [Fact A.val.Prime] (z : Test) :
    (gramForm χ).val (shift (top A) (note hF 1)) z = 0 := by
  rw [residue,(gramForm χ).sum]
  simp_rw [(gramForm χ).smul,up_congruent]
  rw [←sum_mul,cancel_residue,zero_mul]

lemma high_down (A D : ℕ+) [Fact A.val.Prime] (z : Test) :
    (gramForm χ).val (shift (top A) (note hF (A*D))) z =
      (A.val:ℂ) * (gramForm χ).val (note hF D) z := by
  rw [descent,(gramForm χ).sum]
  simp_rw [up_congruent]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

lemma hecke_note (A D : ℕ+) [Fact A.val.Prime] (z : Test) :
    (gramForm χ).val (hecke χ A.val (note hF D)) z =
      quiet χ A.val * χ A.val * (gramForm χ).val (shift (top A) (note hF D)) z +
      quiet χ A.val * (gramForm χ).val (note hF (A*D)) z := by
  rw [component,Fintype.sum_option,←ascent,(gramForm χ).sum,mul_sum]
  simp_rw [coeff_some]
  rw [coefficient,badge_val]
  rfl

lemma quiet_sq (h : ¬A.val ∣ N) :
    quiet χ A.val ^ 2 * χ A.val * A.val = 1 := by
  have ha : (A.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  have hs : (rad A.val:ℂ)^2 = A.val := by exact_mod_cast rad_sq A.val
  rw [quiet,div_pow,phase_sq,hs,←Complex.inv_eq_conj (good_norm χ h)]
  have he : χ A.val ≠ 0 := norm_ne_zero_iff.mp (by rw [good_norm _ h]; norm_num)
  field_simp

lemma poly_rule (h : ¬A.val ∣ N) (j : ℕ) (z : Test) :
    (gramForm χ).val (poly (hecke χ A.val) j (note hF 1)) z =
      quiet χ A.val ^ j * (gramForm χ).val (note hF (A^j)) z := by
  induction j using Nat.twoStepInduction generalizing z with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | one =>
    change (gramForm χ).val (hecke χ A.val (note hF 1)) z = _
    rw [hecke_note,high_zero,mul_zero,zero_add,mul_one,pow_one,pow_one]
  | more j ih ih' =>
    rw [poly_step,(gramForm χ).sub,symmetric_prime χ h,ih',ih,←symmetric_prime χ h _ z,
      hecke_note,pow_succ' A (j+1),pow_succ' A j,high_down]
    linear_combination (quiet χ A.val ^ j * (gramForm χ).val (note hF (A^j)) z) *
      quiet_sq χ h

lemma quiet_norm (h : ¬A.val ∣ N) : ‖quiet χ A.val‖ ^ 2 = (A.val:ℝ)⁻¹ := by
  rw [quiet,norm_div,phase_norm χ h,Complex.norm_real,Real.norm_eq_abs,div_pow,
    sq_abs,rad_sq,one_pow,one_div]

lemma poly_mass (h : ¬A.val ∣ N) (j : ℕ) :
    (gramForm χ).mass (poly (hecke χ A.val) j (note hF 1)) =
      (gramForm χ).mass (note hF (A^j)) / (A^j).val := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,(gramForm χ).self,(gramForm χ).self,poly_rule χ hF h,
    ←(gramForm χ).star _ (note hF _),poly_rule χ hF h,map_mul,(gramForm χ).star,
    ←mul_assoc,Complex.mul_conj',norm_pow,←Complex.ofReal_pow,←pow_mul,mul_comm j, pow_mul,quiet_norm χ h]
  rw [PNat.pow_coe,Nat.cast_pow,inv_pow,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_natCast,div_eq_inv_mul]

end MovingPlane.Hecke.Stage
end

/-! ### StageBridge -/

/-! Returning to the unramified growth problem in the exact moving-residue estimate. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
open Average WattProduct.Index
variable {i : Bool} {U : Strip} {F : Amplitude} {K : ℝ} {A D : ℕ+}

variable [NeZero N]
def oscillation (f : Test) := f - shift (up (1/2)) f

/-- A uniform rate in the exponent is all that will be needed.
The leading constant can depend arbitrarily on the test, prime and character. -/
def Peak (χ : DirichletCharacter ℂ N) (p : ℕ) [Fact p.Prime] (f : Test) : Prop :=
  ∃ C : ℝ, ∀ j : ℕ,
    (gramForm χ).mass (poly (hecke χ p) j (oscillation f)) ≤ C * ((j:ℝ)+1)^2

lemma peak_growth [Fact A.val.Prime] (hA : ¬A.val ∣ N) (hF : U.Good i F K)
    (χ : DirichletCharacter ℂ N) (H : Peak χ A.val (start hF)) :
    Growth (fun j => (gramForm χ).mass (note hF (A^j)) / (A^j).val) 1 := by
  obtain ⟨C,hC⟩ := H
  refine polynomial_growth one_pos 2 (le_max_right C 0) fun j => ?_
  have h := hC j
  rw [oscillation,subtract_start,poly_mass χ hF hA] at h
  rw [one_pow,mul_one]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C _) (sq_nonneg _))

lemma masses (N : ℕ) [NeZero N] (f : Test) :
    (∑ χ : DirichletCharacter ℂ N, (gramForm χ).mass f) =
      N.totient * ‖shade (white (N:=N)) f f‖ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,white_real]
  simp_rw [Form.self]
  exact project_total (N:=N) f f

lemma free_growth [Fact A.val.Prime] (hA : ¬A.val ∣ N) (hF : U.Good i F K)
    (H : ∀ χ : DirichletCharacter ℂ N, Peak χ A.val (start hF)) :
    Growth (fun j => ‖shade (white (N:=N)) (note hF (A^j)) (note hF (A^j))‖ / (A^j).val) 1 := by
  have hh := Growth.sum (s:=univ) (F:=fun χ j =>
    (gramForm χ).mass (note hF (A^j)) / (A^j).val) (R:=1)
    (fun χ _ => peak_growth hA hF χ (H χ))
  refine hh.mono fun j => ?_
  rw [←sum_div,masses]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N))) (by positivity)

def singleton (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :=
  solo one_ne_zero t h i

lemma singleton_good (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :
    U.Good i ((singleton t h i).F 1) ((singleton t h i).K 1) := by
  apply (singleton t h i).good
  simp [singleton,solo_indices]

lemma solo_gram (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (L D : ℕ+) :
    gram (grow D (singleton t h i)) (station L 1) (MovingPlane.Hecke.stretch D U).cover =
    ‖shade (white (N:=L.val)) (note (singleton_good t h i) D)
      (note (singleton_good t h i) D)‖ := by
  have hb : fits (note (singleton_good t h i) D).val (MovingPlane.Hecke.stretch D U).cover :=
    fun x hx => let hy := (lengthen_good D (singleton_good t h i)).safe hx
                ⟨hy.norm_le,hy.2.1.1⟩
  have he : (grow D (singleton t h i)).signal = (note (singleton_good t h i) D).val := by
    funext x
    change (grow D (solo one_ne_zero t h i)).signal x = _
    rw [solo_grow_signal,mul_one]
    rfl
  rw [white_eq L.val i hb hb,gram,he]
  rfl

lemma peak_solo (A : ℕ+) [Fact A.val.Prime] (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool)
    (L : ℕ+) (hc : A.val.Coprime L.val)
    (H : ∀ χ : DirichletCharacter ℂ L.val, Peak χ A.val (start (singleton_good t h i))) :
    Growth (trail (singleton t h i) (station L 1) A) 1 := by
  have hp := (Fact.out : A.val.Prime).coprime_iff_not_dvd.mp hc
  refine ((free_growth hp (singleton_good t h i) H).add
    (Growth.const le_rfl (reserve_nn (singleton t h i)))).mono ?_
  intro j
  rw [trail,gain,total,grow_reserve,solo_gram,add_div,mul_div_cancel_left₀ _ (by positivity)]

theorem single_of_peaks (H : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (p : ℕ) [Fact p.Prime], ¬p ∣ N → ∀ f, Peak χ p f) : Single (7/32) := by
  intro A hp u v U h i L hc
  letI : Fact A.val.Prime := ⟨hp⟩
  have ht := peak_solo A (basicTone u v) h i L hc
    (fun χ => H _ χ _ (hp.coprime_iff_not_dvd.mp hc) _)
  exact fun r hr => ht r ((Real.one_le_rpow (by exact_mod_cast A.pos)
    (by norm_num : (0:ℝ) ≤ 7/32)).trans_lt hr)

end MovingPlane.Hecke.Stage
end

/-! ### StagePeak -/

/-! Reduction of the moving-residue growth estimate to tame joint eigenfunctions. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N}
variable {f w : Test} {T : Charge (system χ)}

def Joint (χ : DirichletCharacter ℂ N) (F : Motion → ℂ) :=
  ∀ i : Good N, ∃ r : ℝ, |r| ≤ 1 ∧ normalized χ i F = r • F

def Tempered (χ : DirichletCharacter ℂ N) :=
  ∀ F : Motion → ℂ, Automorphic χ F → Tame F → Joint χ F → F 1 ≠ F halfPoint →
    ∀ i : Good N, ∀ r : ℝ, normalized χ i F = r • F → |scale χ i.val * r| ≤ 2

lemma panel_spectral (h : Tempered χ) (ht : Covers χ f T)
    (φ : Kernel) (w : Test) (i : Good N) :
    (panel φ w ht).Spectral 1 halfPoint i (scale χ i.val) :=
  fun F hF hj hn => h F (panel_auto hF) (panel_tame hF) hj hn i

lemma panel_bound (h : Tempered χ) (ht : Covers χ f T)
    (w : Test) (i : Good N) :
    ∃ C, ∀ φ : Kernel,
      average φ f w (system χ).initial ∈ Tested (sumOp χ i) 1 halfPoint C := by
  obtain ⟨C,hC⟩ := fee_initial f w T
  refine ⟨C,fun φ => ?_⟩
  rw [←scaled_op]
  exact (panel φ w ht).tested (fee_gap φ f w T) (panel_spectral h ht φ w i) (hC φ)

lemma kernel_sequence : ∃ ψ : ℕ → Kernel,
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, (ψ n).val x ≠ 0 → dist x center < δ := by
  choose ψ hψ using fun n : ℕ => tend_kernel (r:=1/((n:ℝ)+1)) (by positivity)
  refine ⟨ψ,fun δ hd => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)]
    with n hn using fun x hx => (hψ n x hx).trans hn

lemma closed_bound (h : Tempered χ) (f w : Test) (i : Good N) :
    ∃ C, record (gramForm χ) (orbit f) w ∈ Tested (sumOp χ i) 1 halfPoint C := by
  obtain ⟨T,ht⟩ := cover_exists χ f
  obtain ⟨C,hC⟩ := panel_bound h ht w i
  obtain ⟨ψ,hψ⟩ := kernel_sequence
  exact ⟨C,(closed_tested ..).mem_of_tendsto (average_lim f w (system χ).initial hψ)
    (.of_forall fun n => hC (ψ n))⟩

theorem peak_of_tempered (h : Tempered χ) (p : ℕ) [Fact p.Prime]
    (hp : ¬p ∣ N) (f : Test) : Peak χ p f := by
  let i : Good N := ⟨p,Fact.out,hp⟩
  obtain ⟨C,hC⟩ := closed_bound h f (orbit f 1 - orbit f halfPoint) i
  refine ⟨C,fun j => ?_⟩
  have hh := (follows χ i f).growth (symmetric_prime χ i.property.2) hC j
  simpa only [orbit,shift_one,oscillation,halfPoint,i] using hh

theorem single (h : ∀ (N : ℕ) [NeZero N], ∀ χ : DirichletCharacter ℂ N, Tempered χ) :
    Single (7/32) :=
  single_of_peaks fun _ _ χ => peak_of_tempered (h _ χ)

end MovingPlane.Hecke.Stage
end

/-! ### StageJoint -/

/-! Converting from the symmetric operators to the usual unramified normalization. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def AtPrime (χ : DirichletCharacter ℂ N) (F : Motion → ℂ) (p : ℕ) [Fact p.Prime] (z : ℂ) :=
  ∀ g, ∑ x : Option (ZMod p), badge χ x * F (arm x * g) = (rad p:ℂ) * z * F g

def AtAll (χ : DirichletCharacter ℂ N) (F : Motion → ℂ) (a : ℕ → ℂ) :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ¬p ∣ N → AtPrime χ F p (a p)

lemma phase_ne (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) :
    phaseRoot χ p ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm χ hp]; norm_num)

lemma rad_ne (p : ℕ) [Fact p.Prime] : (rad p:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rad_pos p).ne'

lemma of_normalized {i : Good N} {r : ℝ} (h : normalized χ i F = r • F) :
    AtPrime χ F i.val (↑(scale χ i.val * r) / phaseRoot χ i.val) := by
  intro g
  have he : sumOp χ i F = (scale χ i.val * r) • F := by
    rw [←scaled_op,ContinuousLinearMap.smul_apply,h,smul_smul]
  have e := congrFun he g
  rw [sumOp_val,Pi.smul_apply,Complex.real_smul] at e
  simp only [coefficient,mul_assoc,←mul_sum] at e
  apply mul_left_cancel₀ (div_ne_zero (phase_ne χ i.property.2) (rad_ne i.val))
  rw [e]
  have hp := phase_ne χ i.property.2
  have hr := rad_ne i.val
  field_simp

lemma Joint.eigenvalues (h : Joint χ F) : ∃ a, AtAll χ F a := by
  choose r _ hr using h
  let b (i : Good N) := (↑(scale χ i.val * r i) : ℂ) / phaseRoot χ i.val
  let a (p : ℕ) := if hp : p.Prime ∧ ¬p ∣ N then b ⟨p,hp⟩ else 0
  refine ⟨a,fun p hp he => ?_⟩
  unfold a
  rw [dif_pos (And.intro hp.out he)]
  exact of_normalized (hr ⟨p,hp.out,he⟩)

lemma AtPrime.unique {v u : ℂ} (h : AtPrime χ F p u) (k : AtPrime χ F p v)
    (hf : F 1 ≠ F halfPoint) : u = v := by
  obtain ⟨g,hg⟩ : ∃ g, F g ≠ 0 := by
    by_contra! he
    exact hf ((he 1).trans (he halfPoint).symm)
  exact mul_left_cancel₀ (rad_ne p) <| mul_right_cancel₀ hg ((h g).symm.trans (k g))

lemma normalized_norm (h : AtAll χ F a) (hf : F 1 ≠ F halfPoint)
    (i : Good N) {r : ℝ} (he : normalized χ i F = r • F) :
    ‖a i.val‖ = |scale χ i.val * r| := by
  rw [(h _ i.property.2).unique (of_normalized he) hf,norm_div,phase_norm χ i.property.2,
    div_one,Complex.norm_real,Real.norm_eq_abs]

theorem tempered_of_bound (χ : DirichletCharacter ℂ N)
    (h : ∀ (F : Motion → ℂ) (a : ℕ → ℂ), Automorphic χ F → Tame F → AtAll χ F a →
      F 1 ≠ F halfPoint → ∀ p : ℕ, ∀ [Fact p.Prime], ¬p ∣ N → ‖a p‖ ≤ 2) :
    Tempered χ := by
  intro F hm ht hj hf i r he
  obtain ⟨a,ha⟩ := hj.eigenvalues
  rw [←normalized_norm ha hf i he]
  exact h F a hm ht ha hf _ i.property.2

end MovingPlane.Hecke.Stage
end
