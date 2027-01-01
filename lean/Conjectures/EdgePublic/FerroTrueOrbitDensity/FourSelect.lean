import Conjectures.EdgePublic.FerroTrueOrbitDensity.Scale

noncomputable section
namespace FTOD

open Finset

/-- A finite ensemble. Every field is evaluated in the same row. -/
structure FourTable where
  Ω : Type
  rows : Finset Ω
  w : Ω → ℝ
  F : Ω → ℝ → ℝ
  nonneg : ∀ i ∈ rows, 0 ≤ w i
  mass : ∃ i ∈ rows, 0 < w i
  pos : ∀ i ∈ rows, ∀ x, 0 < F i x

/-- A row's normalized log partition function. -/
def fieldRate (T : ℝ) (F : ℝ → ℝ) (x : ℝ) := Real.log (F x) / T

structure FourSample (b : ℝ → ℝ) (u : ℝ) (g : ℝ → ℝ) : Prop where
  lo3 : b 3 - b 0 - u ≤ g 3 - g 0
  hi2 : g 2 - g 0 ≤ b 2 - b 0 + u
  hi4 : g 4 - g 0 ≤ b 4 - b 0 + u

namespace FourTable
variable (a : FourTable)

def moment (x y : ℝ) : ℝ := ∑ i ∈ a.rows, a.w i * (a.F i x * a.F i y)

theorem moment_pos (x y : ℝ) : 0 < a.moment x y := by
  obtain ⟨i,hi,hp⟩ := a.mass
  exact sum_pos' (fun j hj => mul_nonneg (a.nonneg j hj)
    (mul_pos (a.pos j hj x) (a.pos j hj y)).le)
    ⟨i,hi,mul_pos hp (mul_pos (a.pos i hi x) (a.pos i hi y))⟩

def normalized (i : a.Ω) (x y : ℝ) := a.F i x * a.F i y / a.moment x y

lemma normalized_pos {i : a.Ω} (hi : i ∈ a.rows) (x y : ℝ) :
    0 < a.normalized i x y :=
  div_pos (mul_pos (a.pos i hi x) (a.pos i hi y)) (a.moment_pos x y)

lemma normalized_sum (x y : ℝ) :
    ∑ i ∈ a.rows, a.w i * a.normalized i x y = 1 := by
  simp only [normalized, ← mul_div_assoc, ← sum_div]
  exact div_self (a.moment_pos x y).ne'

/-- The three comparison ratios are paid for by the same positive row. -/
theorem select_ratios :
    ∃ i ∈ a.rows, a.normalized i 0 0 ≤ 4 * a.normalized i 0 3 ∧
      a.normalized i 2 3 ≤ 4 * a.normalized i 0 3 ∧
      a.normalized i 4 3 ≤ 4 * a.normalized i 0 3 := by
  have h : ∃ i ∈ a.rows, a.normalized i 0 0 + a.normalized i 2 3 +
      a.normalized i 4 3 ≤ 4 * a.normalized i 0 3 := by
    by_contra! hn
    have hsum := sum_le_sum (s := a.rows) fun i hi =>
      mul_le_mul_of_nonneg_left (hn i hi).le (a.nonneg i hi)
    simp only [mul_add, sum_add_distrib, mul_left_comm (a.w _) 4,
      ← mul_sum, a.normalized_sum] at hsum
    norm_num at hsum
  obtain ⟨i,hi,hs⟩ := h
  have h0 := a.normalized_pos hi 0 0
  have h2 := a.normalized_pos hi 2 3
  have h4 := a.normalized_pos hi 4 3
  exact ⟨i, hi, by linarith, by linarith, by linarith⟩

/-- Only the indicated lower moment bound and three upper bounds are used. -/
structure Match (T : ℝ) (b : ℝ → ℝ) (ε : ℝ) : Prop where
  lower : b 0 + b 3 - ε ≤ Real.log (a.moment 0 3) / T
  upper0 : Real.log (a.moment 0 0) / T ≤ b 0 + b 0 + ε
  upper2 : Real.log (a.moment 2 3) / T ≤ b 2 + b 3 + ε
  upper4 : Real.log (a.moment 4 3) / T ≤ b 4 + b 3 + ε

lemma log_normalized {i : a.Ω} (hi : i ∈ a.rows) (T x y : ℝ) :
    Real.log (a.normalized i x y) / T =
      fieldRate T (a.F i) x + fieldRate T (a.F i) y - Real.log (a.moment x y) / T := by
  have hx := a.pos i hi x
  have hy := a.pos i hi y
  unfold normalized fieldRate
  rw [Real.log_div (mul_pos hx hy).ne' (a.moment_pos x y).ne',
    Real.log_mul hx.ne' hy.ne', sub_div, add_div]

lemma compare {i : a.Ω} (hi : i ∈ a.rows) {T : ℝ} (hT : 0 < T) {x y : ℝ}
    (h : a.normalized i x y ≤ 4 * a.normalized i 0 3) :
    fieldRate T (a.F i) x + fieldRate T (a.F i) y - Real.log (a.moment x y) / T ≤
      Real.log 4 / T + (fieldRate T (a.F i) 0 + fieldRate T (a.F i) 3 -
        Real.log (a.moment 0 3) / T) := by
  have hu := div_le_div_of_nonneg_right (Real.log_le_log (a.normalized_pos hi x y) h) hT.le
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (a.normalized_pos hi 0 3).ne', add_div,
    a.log_normalized hi, a.log_normalized hi] at hu
  exact hu

theorem select_sample {T : ℝ} {b : ℝ → ℝ} {ε : ℝ} (hT : 0 < T)
    (hm : a.Match T b ε) :
    ∃ i ∈ a.rows, FourSample b (2*ε + Real.log 4 / T) (fieldRate T (a.F i)) := by
  obtain ⟨i,hi,h0,h2,h4⟩ := a.select_ratios
  refine ⟨i,hi,?_⟩
  constructor
  · linarith only [a.compare hi hT h0, hm.lower, hm.upper0]
  · linarith only [a.compare hi hT h2, hm.lower, hm.upper2]
  · linarith only [a.compare hi hT h4, hm.lower, hm.upper4]

end FourTable
end FTOD

end

noncomputable section
namespace FTOD
open Filter
open scoped Topology

/-- Real-axis limits at the three strictly positive fields. -/
structure ThreeFields (b : ℕ → ℝ → ℝ) (m : ℝ) : Prop where
  lim2 : Tendsto (fun n => b n 2) atTop (𝓝 (m*2-m^2))
  lim3 : Tendsto (fun n => b n 3) atTop (𝓝 (m*3-m^2))
  lim4 : Tendsto (fun n => b n 4) atTop (𝓝 (m*4-m^2))

/-- The differences are independent of an overall positive factor in each row. -/
def ArcLimit (g : ℕ → ℝ → ℝ) (m : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ 3 →
    Tendsto (fun n => g n 3 - g n x) atTop (𝓝 ((3-x)*m))

lemma field_slope_le {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {x : ℝ} (hx : x ≤ 3) : g 3 - g x ≤ (3-x) * (g 4 - g 3) := by
  rcases hx.eq_or_lt with rfl|h
  · simp
  have hs := hg.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ 4) h (by norm_num)
  rw [show (4:ℝ)-3=1 by norm_num, div_one, div_le_iff₀ (sub_pos.mpr h), mul_comm] at hs
  exact hs

lemma field_slope_ge {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 3) :
    (3-x) * (g 3 - g 2) ≤ g 3 - g x := by
  have hs := hg.2 (Set.mem_univ 2) (Set.mem_univ 3) (sub_nonneg.mpr hx')
    (sub_nonneg.mpr hx) (by ring)
  simp only [smul_eq_mul, show (3-x)*2+(x-2)*3 = x by ring] at hs
  linarith

lemma field_at_zero_le {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    g 3 - g 0 ≤ 3 * (g 3 - g 2) := by
  have hs := hg.slope_mono_adjacent (Set.mem_univ 0) (Set.mem_univ 3)
    (by norm_num : (0 : ℝ) < 2) (by norm_num)
  linarith

namespace FourSample
variable {b g : ℝ → ℝ} {u : ℝ}

lemma squeeze_arc (h : FourSample b u g) (hg : ConvexOn ℝ Set.univ g)
    {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 3) :
    (3-x)*(b 3-b 2-2*u) ≤ g 3 - g x ∧ g 3 - g x ≤ (3-x)*(b 4-b 3+2*u) := by
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith only [h.lo3,h.hi2] :
        b 3-b 2-2*u ≤ g 3-g 2) (sub_nonneg.mpr hx')).trans (field_slope_ge hg hx hx')
  · exact (field_slope_le hg hx').trans (mul_le_mul_of_nonneg_left
      (by linarith only [h.lo3,h.hi4]) (sub_nonneg.mpr hx'))

lemma squeeze_zero (h : FourSample b u g) (hg : ConvexOn ℝ Set.univ g) :
    b 3 - u - (g 3 - g 0) ≤ b 0 ∧ b 0 ≤ (b 2 + b 4)/2 + u - (g 3 - g 0) := by
  have hh := field_slope_le hg (by norm_num : (2:ℝ) ≤ 3)
  constructor <;> linarith only [h.lo3,h.hi2,h.hi4,hh]

end FourSample

namespace ThreeFields
variable {b g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {m : ℝ}

lemma arc (h : ThreeFields b m) (hu : Tendsto u atTop (𝓝 0))
    (hs : ∀ n, FourSample (b n) (u n) (g n))
    (hg : ∀ n, ConvexOn ℝ Set.univ (g n)) : ArcLimit g m := by
  intro x hx hx'
  have he := hu.const_mul 2
  have hl := ((h.lim3.sub h.lim2).sub he).const_mul (3-x)
  have hr := ((h.lim4.sub h.lim3).add he).const_mul (3-x)
  rw [show m*3-m^2-(m*2-m^2)-2*0=m by ring] at hl
  rw [show m*4-m^2-(m*3-m^2)+2*0=m by ring] at hr
  exact hl.squeeze hr (fun n => ((hs n).squeeze_arc (hg n) hx hx').1)
    (fun n => ((hs n).squeeze_arc (hg n) hx hx').2)

lemma zero (h : ThreeFields b m) (hu : Tendsto u atTop (𝓝 0))
    (hs : ∀ n, FourSample (b n) (u n) (g n))
    (hg : ∀ n, ConvexOn ℝ Set.univ (g n))
    (hz : Tendsto (fun n => g n 3 - g n 0) atTop (𝓝 (3*m))) :
    Tendsto (fun n => b n 0) atTop (𝓝 (-(m^2))) := by
  have hl := (h.lim3.sub hu).sub hz
  have hr := (((h.lim2.add h.lim4).div_const 2).add hu).sub hz
  rw [show m*3-m^2-0-3*m= -(m^2) by ring] at hl
  rw [show (m*2-m^2+(m*4-m^2))/2+0-3*m= -(m^2) by ring] at hr
  exact hl.squeeze hr (fun n => ((hs n).squeeze_zero (hg n)).1)
    (fun n => ((hs n).squeeze_zero (hg n)).2)

end ThreeFields

lemma squareFloor_of_zero (s : Scale) (β m : ℝ) (b : ℕ → ℝ → ℝ)
    (hz : Tendsto (fun n => b n 0) atTop (𝓝 (-(m^2))))
    (hj : ∀ᶠ n in atTop,
      -(3 * s.expect β n (fun w => meanSpin (s.block n) w ^ 2)) ≤ b n 0) :
    s.SquareFloor β m := by
  intro δ hδ
  filter_upwards [hz.eventually (gt_mem_nhds (show -(m^2) < -(m^2) + δ by linarith)),
    hj] with n hn hn'
  linarith

end FTOD

end
