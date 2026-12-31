import Conjectures.TriangleLogSaving.Gl06.Cut
import Conjectures.TriangleLogSaving.Gr05.Price

-- Uses our Gr05 price bounds based on kamyururi's Gu01 and Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG
open Crown

theorem capitalize (c : ℝ) (hc : 0 < c) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (v x y : ℝ), 0 ≤ v → 0 ≤ x → c*v ≤ x * cash N ^ 103 →
    rate N ^ 37 * x ≤ y + v / level N ^ 400 →
    b*v ≤ y * root N ^ 140 := by
  obtain ⟨a,ha,h⟩ := price
  obtain ⟨b,hb,eb⟩ : ∃ b : ℝ, 0 < b ∧ b = (a/2)^37 * c * a^103 / 2 :=
    ⟨_,by positivity,rfl⟩
  refine ⟨b,hb,?_⟩
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (1/b)] with N h hl hl'
  intro v x y hv hx hvx hxy
  have hp : 0 < level N := zero_lt_one.trans_le hl
  have hr : 0 < root N := sqrt_pos.mpr hp
  have he : root N ^ 2 = level N := sq_sqrt hp.le
  have hrate : a/2 ≤ rate N * root N := by
    rw [rate,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right h.1 hr.le]
  have hcash := (le_div_iff₀ ha).mp h.2.1
  have hpos := (mul_pos ha hr).trans_le h.1
  have hmain : 2*b*v ≤ (rate N ^ 37 * x)*root N^140 := by
    calc
      _ = (a/2)^37 * (c*v * a^103) := by rw [eb]; ring
      _ ≤ (a/2)^37 * (x * (cash N * a)^103) := by
        rw [mul_pow (cash N), ← mul_assoc x]
        gcongr
      _ ≤ (rate N * root N)^37 * (x * root N^103) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrate _) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcash _) hx) (by positivity) (pow_nonneg ((by positivity : 0 ≤ a/2).trans hrate) _)
      _ = _ := by ring
  have he1 : 1 ≤ b * level N ^ 330 := by
    refine ((div_le_iff₀ hb).mp hl').trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) hb.le
  have herr : v / level N ^ 400 * root N ^ 140 ≤ b*v := by
    rw [show (140:ℕ) = 2*70 by decide,pow_mul,he]
    calc
      _ = v / level N ^ 330 := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right he1 hv]
  linarith only [hmain, herr, mul_le_mul_of_nonneg_right hxy (pow_nonneg hr.le 140)]

end SpanG
