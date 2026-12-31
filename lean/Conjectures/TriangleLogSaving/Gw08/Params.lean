import Conjectures.TriangleLogSaving.Gw08.Defs
import Conjectures.TriangleLogSaving.Gv03.Geom

-- Adapted from our GV03 Geom proof, using kamyururi's Gu03 dyadic estimate.
open Finset Filter Real
namespace ReflectP

theorem params : ∀ᶠ n : ℕ in atTop, Even n → ∃ q s : ℕ,
    Params n q s ∧ 0 < mD n ∧ (n:ℝ) ≤ 20 * Real.sqrt (Real.log n) * mD n := by
  filter_upwards [eventually_ge_atTop 100000,
    CellP.tauTop.eventually (eventually_ge_atTop 200)] with n hn ht
  intro he
  let t := Real.sqrt (Real.log n)
  change 200 ≤ t at ht
  have ht0 : 0 < t := by linarith
  have ht2 : t^2 = Real.log n := Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  obtain ⟨hm, -, hl⟩ := SiftU3.mLevel n (by omega) (by nlinarith)
  change 0 < mD n at hm
  change n ≤ ⌈8*t⌉₊ * (2 * mD n) at hl
  have hb : mD n ≤ ⌊(n:ℝ)/(8*t)⌋₊ := by
    apply Finset.sup_le
    intro j _
    split
    · apply Nat.le_floor
      exact_mod_cast (by assumption : (2:ℝ)^j ≤ (n:ℝ)/(8*t))
    · exact Nat.zero_le _
  have hu : (mD n : ℝ) * (8*t) ≤ n :=
    (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity)))
  have hsmall : 1600 * mD n ≤ n := by
    have h : (1600:ℝ) * mD n ≤ n := by
      nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (mD n))]
    exact_mod_cast h
  let q := 30*((n-1)/2100+1)
  let a := (n-1)/(210*mD n)
  let s := 30*mD n*(a+1)
  have hs : n ≤ 7*s ∧ 7*s ≤ n+210*mD n := by
    have ha : a*(210*mD n) ≤ n-1 := Nat.div_mul_le_self _ _
    have ha' : n-1 < a*(210*mD n) + 210*mD n := Nat.lt_div_mul_add (by positivity)
    rw [show 7*s = a*(210*mD n) + 210*mD n by unfold s; ring]
    omega
  refine ⟨q,s,⟨hn,he,?_,?_,?_,?_,?_,?_,?_⟩,hm,?_⟩
  · unfold q
    omega
  · unfold q
    omega
  · omega
  · omega
  · exact ⟨15*(a+1), by unfold s; ring⟩
  · exact dvd_mul_right _ _
  · exact ⟨mD n*(a+1), by unfold s; ring⟩
  · have h : (n:ℝ) ≤ (⌈8*t⌉₊:ℝ) * (2 * (mD n:ℝ)) := by exact_mod_cast hl
    change (n:ℝ) ≤ 20*t*mD n
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 8*t by positivity)]) (by positivity))

end ReflectP
