import Conjectures.TriangleLogSaving.Gi02.PriorMinor
import Conjectures.TriangleLogSaving.Gi02.PriorMinorSignal
import Conjectures.TriangleLogSaving.Gi02.PriorPack
import Conjectures.TriangleLogSaving.Gi02.PriorPulse

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Logarithmic scale estimate adapted from our verified DC04 ScaleChoice.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

private theorem roomLog (d : ℕ) : ∀ᶠ y : ℝ in atTop, (2 * log y)^d ≤ y := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑d) (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1 / 2^d by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
  have hl := Real.log_nonneg hy1
  have hy0 : 0 ≤ y := by linarith
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg hy0, abs_of_nonneg (pow_nonneg hl d)] at hy
  rw [mul_comm, mul_pow]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^d)).mp
  rwa [div_mul_eq_mul_div, one_mul] at hy

private theorem chooseScale : ∀ᶠ n : ℕ in atTop, ∃ T : ℕ,
    big T n ∧ ∀ X, Scale T X → AP T X := by
  obtain ⟨B, hb⟩ := eventually_atTop.1 uniformAP
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop (B:ℝ)),
    hl.eventually (eventually_ge_atTop 1024),
    tendsto_natCast_atTop_atTop.eventually (roomLog 1000000)] with n ha hn hr
  change (B:ℝ) ≤ log n at ha
  change 1024 ≤ log n at hn
  let T := ⌈log n⌉₊
  have lo : log n ≤ T := Nat.le_ceil _
  have hi : (T:ℝ) ≤ 2*log n := by
    have hh : (T:ℝ) < log n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  refine ⟨T, ⟨?_, lo, hi, (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 1000000).trans hr⟩,
    hb T (by exact_mod_cast ha.trans lo)⟩
  exact_mod_cast hn.trans lo

private theorem combineErr {x y z p q w : ℂ} {L c : ℝ} (hl : 0 ≤ L)
    (hx : ‖x-y‖ ≤ ‖p-q‖) (hy : ‖y-z‖*L ≤ c)
    (hp : ‖p-w‖*L ≤ c) (hq : ‖q-w‖*L ≤ c) : ‖x-z‖*L ≤ 3*c := by
  have ha := dist_triangle x y z
  have hb := dist_triangle p w q
  simp only [dist_eq_norm] at ha hb
  rw [norm_sub_rev w q] at hb
  linarith [mul_le_mul_of_nonneg_right ha hl, mul_le_mul_of_nonneg_right (hx.trans hb) hl]

theorem joinCases (maj : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ), big T n →
    (∀ X, Scale T X → AP T X) → ∀ a : ℝ, near n a (T^400) →
    ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
      ‖pattern n hi j η a - (main hi j:ℂ)*signal n 1 a‖*(log n)^2 ≤ C*n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (hi j : Bool) (a : ℝ),
    ‖wave n hi j a - (main hi j:ℂ)*signal n 1 a‖*(log n)^2 ≤ C*n := by
  obtain ⟨C, hc, hm⟩ := maj
  let D := ∑ i : Bool, ∑ j : Bool, ‖(main i j : ℂ)‖
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨max (3*C) (1000+1000*D), by positivity, ?_⟩
  filter_upwards [hm, chooseScale, minorSignal, eventually_ge_atTop (100:ℕ)]
    with n hmaj hT hmin hn
  obtain ⟨T, g, ap⟩ := hT
  intro hi j a
  by_cases ha : near n a (T^400)
  · have hz : near n 0 (T^400) :=
      ⟨1, le_rfl, pow_pos g.scale.pos _, 0, by simp⟩
    have h0 := hmaj T g ap 0 hz hi j
    have hp : 0 ≤ margin n :=
      div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    have he := (abs_of_nonneg hp).le
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
    rw [mul_assoc]
    exact combineErr (sq_nonneg _) (sandwich n hn hi j a)
      (hmaj T g ap a ha hi j _ he) (h0 _ (by rw [abs_neg]; exact he)) (h0 _ he)
  · have hb : ‖(main hi j : ℂ)‖ ≤ D := by
      unfold D
      apply le_trans _ (single_le_sum (f := fun i => ∑ j : Bool, ‖(main i j : ℂ)‖)
        (fun _ _ => by positivity) (mem_univ hi))
      exact single_le_sum (fun _ _ => norm_nonneg _) (mem_univ j)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))
    apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)).trans
    rw [norm_mul, add_mul, mul_assoc]
    have hu := mul_le_mul hb (hmin T g a ha) (by positivity) hd
    linarith [minorWave g ha hi j]

end FArc
