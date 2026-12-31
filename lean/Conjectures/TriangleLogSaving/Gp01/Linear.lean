import Conjectures.TriangleLogSaving.Gp01.Inside

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ConeM

open scoped Topology

def mainMass (r c d : ℝ) (x : ℕ) :=
  (4*r^2) * ((∑ p ∈ (slab c d x).filter Nat.Prime, (p:ℝ)^3) * (Real.log x / 2) / (x:ℝ)^2)

private lemma oneCell (a r ε : ℝ) (x p : ℕ) (hx : 1 < x)
    (hi : |((minor p (len a r x p)).card:ℝ) * (Real.log x/2) * Real.log x -
      p * wid a r x p ^ 2| ≤ ε * (p * wid a r x p ^ 2)) :
    |factor a x * (minor p (len a r x p)).card -
        4*r^2 * ((p:ℝ)^3 * (Real.log x / 2) / (x:ℝ)^2)| ≤
      ε * (4*r^2 * ((p:ℝ)^3 * (Real.log x / 2) / (x:ℝ)^2)) := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hd : 0 < D a x := Real.rpow_pos_of_pos hl _
  let v := 4 * (Real.log x / 2) * D a x ^ 2 / (x:ℝ)^2
  have hv : 0 ≤ v := by unfold v; positivity
  have h1 : factor a x = v * (Real.log x/2) * Real.log x := by
    unfold factor v D
    rw [Real.rpow_add hl, two_mul a, Real.rpow_add hl, Real.rpow_ofNat]
    ring
  have h2 : 4*r^2 * ((p:ℝ)^3 * (Real.log x / 2) / (x:ℝ)^2) =
      v * (p * wid a r x p ^ 2) := by
    unfold v wid
    field_simp
  rw [h1,h2,show v*(Real.log x / 2)*Real.log x*(minor p (len a r x p)).card =
      v * ((minor p (len a r x p)).card * (Real.log x/2)*Real.log x) by ring,
      ← mul_sub, abs_mul, abs_of_nonneg hv, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left hi hv

theorem linear (a r c d ε : ℝ) (x : ℕ) (hx : 1 < x)
    (hi : ∀ p ∈ slab c d x,
      |((minor p (len a r x p)).card:ℝ) * (Real.log x/2) * Real.log x -
        p * wid a r x p ^ 2| ≤ ε * (p * wid a r x p ^ 2)) :
    |factor a x * (cone a r c d x).card - mainMass r c d x| ≤ ε * mainMass r c d x := by
  unfold mainMass cone
  rw [card_sigma, Nat.cast_sum, sum_mul, sum_div, mul_sum, mul_sum,
    ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun p hp =>
    oneCell a r ε x p hx (hi p (mem_filter.mp hp).1)

theorem closeLimit {f g : ℕ → ℝ} {l : ℝ} (hg : Tendsto g atTop (𝓝 l))
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, |f x - g x| ≤ ε * g x) :
    Tendsto f atTop (𝓝 l) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hl : 0 < |l|+1 := by positivity
  filter_upwards [hh (ε / 2 / (|l| + 1)) (by positivity),
    hg.eventually (gt_mem_nhds (show l < |l|+1 by linarith [le_abs_self l])),
    Metric.tendsto_nhds.mp hg (ε / 2) (by positivity)] with n hn hb hn'
  refine lt_of_le_of_lt (dist_triangle (f n) (g n) l) ?_
  rw [Real.dist_eq]
  have hh' := mul_le_mul_of_nonneg_left (le_of_lt hb)
    (show 0 ≤ ε/2/(|l|+1) by positivity)
  rw [div_mul_cancel₀ _ hl.ne'] at hh'
  linarith

end ConeM
