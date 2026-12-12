import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Finset MeasureTheory

namespace Conjectures.Goldbach.Type2IntegratedResidueBlock_aux

noncomputable section

def grid (f : ℝ → ℝ) (g s k : ℕ) (offset x : ℝ) : ℝ :=
  ∑ j ∈ range (g * s), f (x + offset + (k : ℝ) * (j : ℝ) / s)

theorem gridContinuous (f : ℝ → ℝ) (hf : Continuous f) (g s k : ℕ) (offset : ℝ) :
    Continuous (grid f g s k offset) := by
  unfold grid
  fun_prop

theorem gridNonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (g s k : ℕ) (offset x : ℝ) :
    0 ≤ grid f g s k offset x := by
  exact sum_nonneg (fun j _ => hf _)

theorem sumShiftEq (f : ℕ → ℝ) {m : ℕ} (hm : f m = f 0) :
    (∑ j ∈ range m, f (j + 1)) = ∑ j ∈ range m, f j := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ' f m, sum_range_succ (fun j => f (j + 1)) m, hm]

/-- A complete reduced grid has a shorter period. Bézout identifies it
from the period of a shift by one grid step and the original period. -/
theorem gridPeriod {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (g : ℕ) {s k : ℕ} (hs : 0 < s) (hc : k.Coprime s) (offset : ℝ) :
    Function.Periodic (grid f g s k offset) (1 / (s : ℝ)) := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hOne : Function.Periodic (grid f g s k offset) 1 := by
    intro x
    unfold grid
    apply sum_congr rfl
    intro j _
    rw [show x + 1 + offset + (k : ℝ) * (j : ℝ) / s =
      (x + offset + (k : ℝ) * (j : ℝ) / s) + 1 by ring, hf]
  have hStep : Function.Periodic (grid f g s k offset) ((k : ℝ) / s) := by
    intro x
    let v (j : ℕ) := f (x + offset + (k : ℝ) * (j : ℝ) / s)
    have hLast : v (g * s) = v 0 := by
      dsimp only [v]
      rw [Nat.cast_mul, Nat.cast_zero, mul_zero, zero_div, add_zero]
      rw [show x + offset + (k : ℝ) * ((g : ℝ) * s) / s =
        x + offset + ((k * g : ℕ) : ℝ) by push_cast; field_simp]
      simpa using hf.nsmul (k * g) (x + offset)
    calc
      _ = ∑ j ∈ range (g * s), v (j + 1) := by
        unfold grid
        apply sum_congr rfl
        intro j _
        dsimp only [v]
        push_cast
        congr 1
        ring
      _ = _ := sumShiftEq v hLast
  have hBez := Nat.gcd_eq_gcd_ab k s
  rw [hc.gcd_eq_one, Nat.cast_one] at hBez
  have hBezR : (1 : ℝ) = (k : ℝ) * ((Nat.gcdA k s : ℤ) : ℝ) +
      (s : ℝ) * ((Nat.gcdB k s : ℤ) : ℝ) := by exact_mod_cast hBez
  have hPeriod := (hStep.zsmul (Nat.gcdA k s)).add_period (hOne.zsmul (Nat.gcdB k s))
  convert hPeriod using 1
  rw [zsmul_eq_mul, zsmul_eq_mul]
  field_simp
  linarith only [hBezR]

/-- The integral over a period of the complete grid preserves exactly
the mass of one full period of the original function, per copy. -/
theorem gridPeriodMass {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (g : ℕ) {s k : ℕ} (hs : 0 < s) (hc : k.Coprime s) (offset : ℝ) :
    (∫ x in (0 : ℝ)..(1 / (s : ℝ)), grid f g s k offset x) =
      (g : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  let G := grid f g s k offset
  have hCont : Continuous G := gridContinuous f hf g s k offset
  have hUnit : (∫ x in (0 : ℝ)..1, G x) = ((g : ℝ) * s) * (∫ x in (0 : ℝ)..1, f x) := by
    unfold G grid
    have hI (j : ℕ) : IntervalIntegrable
        (fun x : ℝ => f (x + offset + (k : ℝ) * (j : ℝ) / s)) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_finsetSum (fun j _ => hI j)]
    have hEach (j : ℕ) : (∫ x in (0 : ℝ)..1, f (x + offset + (k : ℝ) * (j : ℝ) / s)) =
        ∫ x in (0 : ℝ)..1, f x := by
      let shift := offset + (k : ℝ) * (j : ℝ) / s
      simp only [add_assoc]
      change (∫ x in (0 : ℝ)..1, f (x + shift)) = _
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
      simpa using hp.intervalIntegral_add_eq shift 0
    simp only [hEach, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
  have hMany := (gridPeriod hp g hs hc offset).intervalIntegral_add_zsmul_eq (s : ℤ) 0
    (fun a b => hCont.intervalIntegrable a b)
  simp only [zsmul_eq_mul, Int.cast_natCast, zero_add] at hMany
  rw [show (s : ℝ) * (1 / (s : ℝ)) = 1 by field_simp] at hMany
  change (∫ x in (0 : ℝ)..(1 / (s : ℝ)), G x) = _
  apply mul_left_cancel₀ hsR
  calc
    _ = ∫ x in (0 : ℝ)..1, G x := hMany.symm
    _ = _ := hUnit
    _ = _ := by ring

/-- Bound an interval by a whole number of periods starting at its left endpoint. -/
theorem periodicIntegralUpper {f : ℝ → ℝ} (hf : Continuous f) (hnon : ∀ x, 0 ≤ f x)
    {T a b : ℝ} (hT : 0 < T) (hp : Function.Periodic f T) (hab : a ≤ b) :
    (∫ x in a..b, f x) ≤ ((b - a) / T + 1) * ∫ x in (0 : ℝ)..T, f x := by
  let m : ℤ := ⌈(b - a) / T⌉
  have hend : b ≤ a + (m : ℝ) * T := by
    have h := (div_le_iff₀ hT).mp (Int.le_ceil ((b - a) / T))
    change b - a ≤ (m : ℝ) * T at h
    linarith
  have h := hp.intervalIntegral_add_zsmul_eq m a (fun a b => hf.intervalIntegrable a b)
  simp only [zsmul_eq_mul] at h
  rw [show a + T = a + T from rfl, hp.intervalIntegral_add_eq a 0, zero_add] at h
  have hmass : 0 ≤ ∫ x in (0 : ℝ)..T, f x := intervalIntegral.integral_nonneg hT.le (fun x _ => hnon x)
  calc
    _ ≤ ∫ x in a..a + (m : ℝ) * T, f x :=
      intervalIntegral.integral_mono_interval le_rfl hab hend (Filter.Eventually.of_forall hnon)
        (hf.intervalIntegrable _ _)
    _ = (m : ℝ) * ∫ x in (0 : ℝ)..T, f x := h
    _ ≤ _ := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le hmass

theorem gridIntegralUpper {f : ℝ → ℝ} (hf : Continuous f) (hnon : ∀ x, 0 ≤ f x)
    (hp : Function.Periodic f 1) (g : ℕ) {s k : ℕ} (hs : 0 < s) (hc : k.Coprime s)
    (offset a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, grid f g s k offset x) ≤
      ((s : ℝ) * (b - a) + 1) * ((g : ℝ) * ∫ x in (0 : ℝ)..1, f x) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h := periodicIntegralUpper (gridContinuous f hf g s k offset)
    (gridNonneg hnon g s k offset) (one_div_pos.mpr hsR) (gridPeriod hp g hs hc offset) hab
  rw [gridPeriodMass hf hp g hs hc offset] at h
  convert h using 1
  field_simp

end

end Conjectures.Goldbach.Type2IntegratedResidueBlock_aux

namespace Conjectures.Goldbach

open Type2IntegratedResidueBlock_aux

/-- Averaging a complete residue block along positive affine trajectories.
The slopes can vary at each sample. Nonnegativity allows a common interval
after the changes of variables, without any pointwise drift approximation. -/
theorem Type2IntegratedResidueBlock {f : ℝ → ℝ} (hf : Continuous f) (hnon : ∀ x, 0 ≤ f x)
    (hp : Function.Periodic f 1) (g : ℕ) {s k : ℕ} (hs : 0 < s) (hc : k.Coprime s)
    (offset W vmin vmax : ℝ) (hW : 0 ≤ W) (hvmin : 0 < vmin)
    (v : ℕ → ℝ) (hv : ∀ j < g * s, vmin ≤ v j ∧ v j ≤ vmax) :
    (∫ t in -W..W, ∑ j ∈ range (g * s),
      f (v j * t + (offset + (k : ℝ) * (j : ℝ) / s))) ≤
      vmin⁻¹ * (((s : ℝ) * (2 * vmax * W) + 1) * ((g : ℝ) * ∫ x in (0 : ℝ)..1, f x)) := by
  have hV (j : ℕ) (hj : j < g * s) : 0 < v j := hvmin.trans_le (hv j hj).1
  have hEach (j : ℕ) (hj : j ∈ range (g * s)) :
      (∫ t in -W..W, f (v j * t + (offset + (k : ℝ) * (j : ℝ) / s))) ≤
      vmin⁻¹ * ∫ u in -(vmax * W)..vmax * W, f (u + (offset + (k : ℝ) * (j : ℝ) / s)) := by
    let shift := offset + (k : ℝ) * (j : ℝ) / s
    have hvp := hV j (mem_range.mp hj)
    have hvb := (hv j (mem_range.mp hj)).2
    have hshift : Continuous (fun u : ℝ => f (u + shift)) :=
      hf.comp (continuous_id.add continuous_const)
    have hvw : v j * W ≤ vmax * W := mul_le_mul_of_nonneg_right hvb hW
    have hvw0 : 0 ≤ v j * W := mul_nonneg hvp.le hW
    have hMass := intervalIntegral.integral_mono_interval (μ := volume) (f := fun u : ℝ => f (u + shift))
      (neg_le_neg hvw) (by linarith only [hvw0]) hvw (Filter.Eventually.of_forall (fun x => hnon _))
      (hshift.intervalIntegrable (μ := volume) _ _)
    have hMass0 : 0 ≤ ∫ u in -(v j * W)..v j * W, f (u + shift) :=
      intervalIntegral.integral_nonneg (by linarith only [hvw0]) (fun u _ => hnon _)
    change (∫ t in -W..W, f (v j * t + shift)) ≤
      vmin⁻¹ * ∫ u in -(vmax * W)..vmax * W, f (u + shift)
    rw [intervalIntegral.integral_comp_mul_add _ hvp.ne' shift, smul_eq_mul, mul_neg,
      ← intervalIntegral.integral_comp_add_right]
    exact mul_le_mul ((inv_le_inv₀ hvp hvmin).mpr (hv j (mem_range.mp hj)).1)
      hMass hMass0 (inv_nonneg.mpr hvmin.le)
  have hI (j : ℕ) : IntervalIntegrable
      (fun t : ℝ => f (v j * t + (offset + (k : ℝ) * (j : ℝ) / s))) volume (-W) W := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun j _ => hI j)]
  calc
    _ ≤ ∑ j ∈ range (g * s), vmin⁻¹ *
        (∫ u in -(vmax * W)..vmax * W, f (u + (offset + (k : ℝ) * (j : ℝ) / s))) := sum_le_sum hEach
    _ ≤ _ := by
      by_cases h0 : g = 0
      · simp [h0]
      have hvmax : 0 < vmax := hvmin.trans_le ((hv 0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) hs)).1.trans
        (hv 0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) hs)).2)
      have hJ (j : ℕ) : IntervalIntegrable
          (fun u : ℝ => f (u + (offset + (k : ℝ) * (j : ℝ) / s))) volume
          (-(vmax * W)) (vmax * W) := by
        apply Continuous.intervalIntegrable
        fun_prop
      rw [← mul_sum, ← intervalIntegral.integral_finsetSum (fun j _ => hJ j)]
      have hUpper := gridIntegralUpper hf hnon hp g hs hc offset (-(vmax * W)) (vmax * W)
        (by have h := mul_nonneg hvmax.le hW; linarith only [h])
      have heq : (fun u : ℝ => ∑ j ∈ range (g * s), f (u + (offset + (k : ℝ) * (j : ℝ) / s))) =
          grid f g s k offset := by
        funext u
        simp only [grid, add_assoc]
      rw [heq]
      have hlen : vmax * W - -(vmax * W) = 2 * vmax * W := by ring
      rw [hlen] at hUpper
      exact mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hvmin.le)

end Conjectures.Goldbach

namespace Conjectures.Goldbach.Type2IntegratedResidueBlock_aux

noncomputable section

/-- A continuous majorant of the reciprocal distance with a finite cap. -/
def reciprocalKernel (L x : ℝ) : ℝ := 2 / (L⁻¹ + ‖(x : UnitAddCircle)‖)

theorem reciprocalContinuous {L : ℝ} (hL : 0 < L) : Continuous (reciprocalKernel L) := by
  have hcoe : Continuous (fun x : ℝ => (x : UnitAddCircle)) :=
    AddCircle.continuous_mk' (1 : ℝ)
  refine continuous_const.div (continuous_const.add hcoe.norm) (fun x => ?_)
  exact ((inv_pos.mpr hL).trans_le (le_add_of_nonneg_right (norm_nonneg (x : UnitAddCircle)))).ne'

theorem reciprocalPeriodic (L : ℝ) : Function.Periodic (reciprocalKernel L) 1 := by
  intro x
  unfold reciprocalKernel
  rw [show ((x + (1 : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) from
    AddCircle.coe_add_period (1 : ℝ) x]

theorem reciprocalNonneg {L : ℝ} (hL : 0 < L) (x : ℝ) : 0 ≤ reciprocalKernel L x := by
  unfold reciprocalKernel
  positivity

/-- The kernel dominates the usual clipped reciprocal, with the value at
distance zero specified separately. -/
theorem clippedDistance_le_reciprocalKernel {L : ℝ} (hL : 0 < L) (x : ℝ) :
    (if ‖(x : UnitAddCircle)‖ = 0 then L else min L ‖(x : UnitAddCircle)‖⁻¹) ≤
      reciprocalKernel L x := by
  let t := ‖(x : UnitAddCircle)‖
  have ht : 0 ≤ t := norm_nonneg _
  have hinv := inv_pos.mpr hL
  have hd := add_pos_of_pos_of_nonneg hinv ht
  change (if t = 0 then L else min L t⁻¹) ≤ 2 / (L⁻¹ + t)
  by_cases hsmall : t ≤ L⁻¹
  · have hclip : (if t = 0 then L else min L t⁻¹) ≤ L := by split_ifs <;> simp
    refine hclip.trans ((le_div_iff₀ hd).mpr ?_)
    rw [mul_add, mul_inv_cancel₀ hL.ne']
    linarith [mul_le_mul_of_nonneg_left hsmall hL.le, mul_inv_cancel₀ hL.ne']
  · have hh := lt_of_not_ge hsmall
    have htpos := hinv.trans hh
    rw [ite_eq_right htpos.ne']
    refine (min_le_right _ _).trans ((le_div_iff₀ hd).mpr ?_)
    rw [mul_add, inv_mul_cancel₀ htpos.ne']
    linarith [mul_le_mul_of_nonneg_left hh.le (inv_nonneg.mpr ht), inv_mul_cancel₀ htpos.ne']

theorem unitCircleNorm (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖(x : UnitAddCircle)‖ = min x (1 - x) := by
  rcases hx.2.eq_or_lt with he | hlt
  · subst x
    have h := AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)
    rw [zero_add] at h
    change ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) at h
    rw [h]
    simp
  · rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

/-- The average reciprocal kernel has logarithmic, rather than cap-sized, mass. -/
theorem reciprocalKernelMass {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..1, reciprocalKernel L x) = 4 * Real.log (1 + L / 2) := by
  have hhalf : (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
  have hcont := reciprocalContinuous hL
  have hLow (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      reciprocalKernel L x = 2 / (L⁻¹ + x) := by
    unfold reciprocalKernel
    rw [unitCircleNorm x ⟨hx.1, hx.2.trans (by norm_num)⟩, min_eq_left (by linarith [hx.2])]
  have hHigh (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
      reciprocalKernel L (1 - x) = reciprocalKernel L x := by
    have h1 : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    unfold reciprocalKernel
    rw [unitCircleNorm _ h1, unitCircleNorm _ h2, sub_sub_cancel, min_comm x]
  have hs : (∫ x in (1 / 2 : ℝ)..1, reciprocalKernel L x) =
      ∫ x in (0 : ℝ)..(1 / 2), reciprocalKernel L x := by
    calc
      _ = ∫ x in (0 : ℝ)..(1 / 2), reciprocalKernel L (1 - x) := by
        rw [intervalIntegral.integral_comp_sub_left, sub_zero, ← hhalf]
      _ = _ := intervalIntegral.integral_congr (fun x hx =>
        hHigh x (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hx))
  have hLowInt : (∫ x in (0 : ℝ)..(1 / 2), reciprocalKernel L x) =
      2 * Real.log (1 + L / 2) := by
    calc
      _ = ∫ x in (0 : ℝ)..(1 / 2), 2 / (L⁻¹ + x) :=
        intervalIntegral.integral_congr (fun x hx =>
          hLow x (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hx))
      _ = _ := by
        simp only [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_left (fun y : ℝ => y⁻¹) L⁻¹, add_zero,
          integral_inv_of_pos (inv_pos.mpr hL) (by positivity)]
        have he : (L⁻¹ + 2⁻¹) / L⁻¹ = 1 + L * 2⁻¹ := by field_simp
        rw [one_mul, he]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1/2))
    (hcont.intervalIntegrable (1/2) 1), hs, hLowInt]
  ring

/-- The block bound specialized to the reciprocal-distance kernel. -/
theorem integratedReciprocalBlock {L : ℝ} (hL : 0 < L) (g : ℕ) {s k : ℕ}
    (hs : 0 < s) (hc : k.Coprime s) (offset W vmin vmax : ℝ)
    (hW : 0 ≤ W) (hvmin : 0 < vmin) (v : ℕ → ℝ)
    (hv : ∀ j < g * s, vmin ≤ v j ∧ v j ≤ vmax) :
    (∫ t in -W..W, ∑ j ∈ range (g * s),
      reciprocalKernel L (v j * t + (offset + (k : ℝ) * (j : ℝ) / s))) ≤
      vmin⁻¹ * (((s : ℝ) * (2 * vmax * W) + 1) * ((g : ℝ) * (4 * Real.log (1 + L / 2)))) := by
  simpa only [reciprocalKernelMass hL] using
    (Conjectures.Goldbach.Type2IntegratedResidueBlock (reciprocalContinuous hL)
      (reciprocalNonneg hL) (reciprocalPeriodic L) g hs hc offset W vmin vmax hW hvmin v hv)

end

end Conjectures.Goldbach.Type2IntegratedResidueBlock_aux
