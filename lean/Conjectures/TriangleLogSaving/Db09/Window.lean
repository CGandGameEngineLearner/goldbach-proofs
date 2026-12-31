import Conjectures.TriangleLogSaving.Db09.Basics

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace NrP

open scoped Topology

theorem scales (A : ℕ) : ∀ᶠ Y : ℕ in atTop, 100 ≤ log Y ∧ (log Y ^ A)^4 ≤ Y := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (isLittleO_log_rpow_rpow_atTop (↑(A*4)) (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hl.eventually (eventually_ge_atTop 100),
    tendsto_natCast_atTop_atTop.eventually hh] with y hy hi
  change 100 ≤ log y at hy
  have ht : 0 ≤ log y := by linarith
  simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (show (0:ℝ) ≤ y by positivity), abs_of_nonneg (pow_nonneg (pow_nonneg ht A) 4), pow_mul]
    using And.intro hy hi

theorem ends {Y A : ℕ} {t h : ℝ} (hl : 100 ≤ log Y) (hh : (log Y ^ A)^4 ≤ Y)
    (ha : 1/log Y^A ≤ h) (hb : h ≤ 1/log Y)
    (ht : 0 < t) (hu : (Y:ℝ) ≤ t^4) :
    1 ≤ t ∧ 0 ≤ h ∧ h*t ≤ topE h t - t ∧ topE h t - t ≤ 2*(h*t) ∧ topE h t ≤ 51/50*t := by
  have h1 : 1 ≤ log Y := by linarith
  have h2 := one_le_pow₀ h1 (n := A)
  have h3 : log Y ^ A ≤ t := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) ht.le (hh.trans hu)
  have h4 : 1 ≤ h*t := by
    have h5 := (div_le_iff₀ (show 0 < log Y ^ A by linarith)).mp ha
    exact h5.trans (mul_le_mul_of_nonneg_left h3 (by by_contra! hh; nlinarith))
  have h6 : 0 ≤ h := by nlinarith
  have hf := Nat.floor_le (show 0 ≤ (1+h)*t by positivity)
  have hg := Nat.lt_floor_add_one ((1+h)*t)
  have hk := (le_div_iff₀ (show 0 < log Y by linarith)).mp hb
  have hj : h ≤ 1/100 := by nlinarith
  unfold topE
  exact ⟨h2.trans h3,h6,by linarith,by linarith,by nlinarith⟩

theorem equal {Y : ℕ} {t h : ℝ} (ht : topE h t ≤ Y) : cells h t = rows Y t (topE h t) := by
  have hj : ⌊(1+h)*t⌋₊+1 ≤ Y := by exact_mod_cast (show (⌊(1+h)*t⌋₊:ℝ)+1 ≤ Y from ht)
  ext p
  have hk : (p:ℝ) < topE h t ↔ p < ⌊(1+h)*t⌋₊+1 := by unfold topE; norm_cast
  simp only [cells,rows,mem_filter,mem_Icc,hk]
  grind

end NrP
