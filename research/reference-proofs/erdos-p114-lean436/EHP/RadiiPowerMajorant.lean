module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Finset Set

namespace EHP

private theorem rpow_split_at_one {x q : ℝ} (hx : 0≤x) (hq : 1≤q) :
    x^q=x*x^(q-1) := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,Real.zero_rpow (by linarith : q≠0),zero_mul]
  · calc
      x^q=x^((q-1)+1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add_one h.ne',mul_comm]

/-- Linear interpolation of the power function on the intervals from zero
to D and from D to A. The hypothesis on the excess controls the steep part. -/
theorem sum_rpow_of_total_and_excess {m : ℕ} (b : Fin m → ℝ) (S A D q : ℝ)
    (hD : 0<D) (hDA : D<A) (hq : 1≤q) (hb : ∀ i, 0≤b i) (hA : ∀ i, b i≤A)
    (htotal : ∑ i, b i≤S) (hexcess : ∑ i, max (b i-D) 0≤A-D) :
    ∑ i, (b i)^q ≤ A^q+(S-A)*D^(q-1) := by
  let H := D^(q-1)
  let K := (A^q-A*H)/(A-D)
  have hden : 0<A-D := sub_pos.mpr hDA
  have hA₀ := hD.trans hDA
  have hH : 0≤H := Real.rpow_nonneg hD.le _
  have hHA : H≤A^(q-1) := Real.rpow_le_rpow hD.le hDA.le (sub_nonneg.mpr hq)
  have hK : 0≤K := by
    apply div_nonneg _ hden.le
    rw [rpow_split_at_one hA₀.le hq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hHA hA₀.le)
  have hpoint (i) : (b i)^q≤ H*b i+K*max (b i-D) 0 := by
    let y := b i
    by_cases hy : y≤D
    · rw [max_eq_right (sub_nonpos.mpr hy),mul_zero,add_zero]
      rw [rpow_split_at_one (hb i) hq,mul_comm H]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb i) hy (sub_nonneg.mpr hq)) (hb i)
    · have hyD : D≤y := (lt_of_not_ge hy).le
      have hyA := hA i
      have hw : (A-y)/(A-D)+(y-D)/(A-D)=1 := by field_simp [hden.ne']; ring
      have hmix : ((A-y)/(A-D)) • D+((y-D)/(A-D)) • A=y := by
        simp only [smul_eq_mul]; field_simp [hden.ne']; ring
      have hh := (convexOn_rpow hq).2 (x:=D) (y:=A) hD.le hA₀.le
        (div_nonneg (sub_nonneg.mpr hyA) hden.le) (div_nonneg (sub_nonneg.mpr hyD) hden.le) hw
      rw [hmix] at hh
      change y^q≤(A-y)/(A-D)*D^q+(y-D)/(A-D)*A^q at hh
      change y^q≤H*y+K*max (y-D) 0
      rw [max_eq_left (sub_nonneg.mpr hyD)]
      apply hh.trans_eq
      rw [rpow_split_at_one hD.le hq]
      change (A-y)/(A-D)*(D*H)+(y-D)/(A-D)*A^q=H*y+(A^q-A*H)/(A-D)*(y-D)
      field_simp [hden.ne']; ring
  have hk : K*(A-D)=A^q-A*H := div_mul_cancel₀ _ hden.ne'
  calc
    _ ≤ ∑ i, (H*b i+K*max (b i-D) 0) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = H*(∑ i, b i)+K*(∑ i, max (b i-D) 0) := by rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ H*S+K*(A-D) := add_le_add (mul_le_mul_of_nonneg_left htotal hH)
      (mul_le_mul_of_nonneg_left hexcess hK)
    _ = A^q+(S-A)*D^(q-1) := by rw [hk]; dsimp only [H]; ring

end EHP
