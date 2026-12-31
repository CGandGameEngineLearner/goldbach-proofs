import Conjectures.TriangleLogSaving.Gr05.Model

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem pickLoss {X Y C e w t : ℝ}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : 0 < C) (he : 0 < e) (hw : 1 ≤ w) (ht : 0 < t)
    (hX : X ≤ C*t*w) (hY : Y ≤ C*t*w)
    (h : ¬(w ≤ 1/e ∧ e*t ≤ X ∧ e*t ≤ Y)) :
    X*Y ≤ e*(C+C^2)*t^2*w^3 := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  by_cases hh : w ≤ 1/e
  · have low : X*Y ≤ (e*t)*(C*t*w) := by
      by_cases ha : e*t ≤ X
      · have hb := le_of_not_ge (fun hb => h ⟨hh,ha,hb⟩)
        rw [mul_comm X]
        exact mul_le_mul hb hX hx (by positivity)
      · exact mul_le_mul (le_of_not_ge ha) hY hy (by positivity)
    calc
      _ ≤ _ := low
      _ = e*C*t^2*w := by ring
      _ ≤ e*(C+C^2)*t^2*w^3 := by
        have h1 : C ≤ C+C^2 := le_add_of_nonneg_right (sq_nonneg _)
        have h2 : w ≤ w^3 := le_self_pow₀ hw (by decide)
        gcongr
  · have large : 1 ≤ e*w := by
      rw [mul_comm]
      exact (div_le_iff₀ he).mp (le_of_not_ge hh)
    calc
      _ ≤ C*t*w*(C*t*w) := mul_le_mul hX hY hy (by positivity)
      _ ≤ C*t*w*(C*t*w)*(e*w) := le_mul_of_one_le_right (by positivity) large
      _ = e*C^2*t^2*w^3 := by ring
      _ ≤ _ := by
        have : C^2 ≤ C+C^2 := le_add_of_nonneg_left hc.le
        gcongr

theorem pick (c C D : ℝ) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) :
   ∃ e : ℝ, 0 < e ∧ ∀ᶠ N : ℕ in atTop,
     c*(N:ℝ)^5 ≤ total N (fun n u v => ((rows N n u v).card:ℝ)*(score N n u v).card) * (level N)^13 * root N →
     total N (fun n u v => (W N n u v)^3) ≤ D*(N:ℝ)^3 →
     (∀ n ∈ targ N, ∀ u ∈ off N, ∀ v ∈ off N, good N u v →
       ((rows N n u v).card:ℝ)*(level N)^6*root N ≤ C*N*W N n u v ∧
       ((score N n u v).card:ℝ)*(level N)^7 ≤ C*N*W N n u v) →
     ∃ n ∈ targ N, ∃ u ∈ off N, ∃ v ∈ off N, good N u v ∧ W N n u v ≤ 1/e ∧
       e*N ≤ ((rows N n u v).card:ℝ)*(level N)^6*root N ∧
       e*N ≤ ((score N n u v).card:ℝ)*(level N)^7 := by
  let e := c/(2*(C+C^2)*D)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  intro hg hm hu
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  have hl : 0 ≤ level N := log_nonneg (by exact_mod_cast hn)
  have hr : 0 ≤ root N := sqrt_nonneg _
  by_contra h
  suffices c*(N:ℝ)^5 ≤ c/2*(N:ℝ)^5 by
    linarith only [this, show 0 < c*(N:ℝ)^5 by positivity]
  refine hg.trans ?_
  calc
    _ ≤ e*(C+C^2)*(N:ℝ)^2 * total N (fun n u v => (W N n u v)^3) := by
      simp only [total,sum_mul,mul_sum]
      refine sum_le_sum fun n h1 => sum_le_sum fun u h2 => sum_le_sum fun v h3 => ?_
      split
      next g =>
        obtain ⟨hX,hY⟩ := hu n h1 u h2 v h3 g
        have hw : 1 ≤ W N n u v := one_le_pow₀ (one_le_cost _)
        convert pickLoss (by positivity) (by positivity) hC he hw hp hX hY
          (fun hh => h ⟨n,h1,u,h2,v,h3,g,hh⟩) using 1
        ring
      next => simp
    _ ≤ e*(C+C^2)*(N:ℝ)^2 * (D*(N:ℝ)^3) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      unfold e
      field_simp

end Crown
