import Conjectures.Goldbach.SurplusAffineHingeSize.Band
import Conjectures.Goldbach.SurplusAffineHingeSize.SampleBandL2

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

open MeasureTheory
open scoped Topology

def band (N T : ℕ) (e : Finset ℕ) (t : ℝ) :=
  ∑ m ∈ Ico T (2*T), coeff m (lx N) e * wave m t

def part (N J : ℕ) (e : Finset ℕ) (t : ℝ) :=
  ∑ m ∈ range (2^J), (coeff m (lx N) e * wave m t).re

def budget (N J : ℕ) (h : ℝ) (e : Finset ℕ) :=
  ∑ j ∈ range J, (1 + Real.sqrt (h*(2^j:ℕ))) * size N (2^j) e

set_option maxHeartbeats 2500000 in
lemma part_eq (N J : ℕ) (e : Finset ℕ) (t : ℝ) :
    part N J e t = ∑ j ∈ range J, (band N (2^j) e t).re := by
  induction J with
  | zero => simp [part,coeff,amp]
  | succ J ih =>
    unfold part at *
    rw [pow_succ', ← sum_range_add_sum_Ico _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)),
      ih,sum_range_succ,band,Complex.re_sum]

set_option maxHeartbeats 2500000 in
lemma part_lim {N : ℕ} {e : Finset ℕ} (hx : ∀ p ∈ e, 0 ≤ lx N p)
    (he : ∑ p ∈ e, lx N p ≤ 1) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun J : ℕ => part N J e b) atTop (𝓝 (cut (lx N) e b)) :=
  (series hx he hb).tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))

lemma part_cont (N J : ℕ) (e : Finset ℕ) :
    Continuous (part N J e) := by
  unfold part wave
  fun_prop

set_option maxHeartbeats 2500000 in
lemma part_uniform (N : ℕ) (e : Finset ℕ) :
    ∃ M : ℝ, ∀ (J : ℕ) (t : ℝ), ‖part N J e t‖ ≤ M := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    ((16:ℝ) * 2^e.card)
  refine ⟨_,fun J t => le_trans ?_ (hs.sum_le_tsum (range (2^J)) (fun _ _ => by positivity))⟩
  unfold part
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,wave_norm,mul_one,coeff,norm_mul,norm_prod]
  have hh : ∏ p ∈ e, ‖1 - wave m (-lx N p)‖ ≤ (2:ℝ)^e.card := by
    rw [← prod_const]
    apply Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
    intro p _
    exact (norm_sub_le _ _).trans (by rw [norm_one,wave_norm];norm_num)
  exact (mul_le_mul (amp_bound m) hh (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq
    (by ring)

set_option maxHeartbeats 2500000 in
lemma integral_lim {N : ℕ} {e : Finset ℕ} (hx : ∀ p ∈ e, 0 ≤ lx N p)
    (he : ∑ p ∈ e, lx N p ≤ 1) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun J : ℕ => ∫ t in (0:ℝ)..b, part N J e t) atTop
      (𝓝 (∫ t in (0:ℝ)..b, cut (lx N) e t)) := by
  obtain ⟨M,hM⟩ := part_uniform N e
  simp only [intervalIntegral.integral_of_le hb.1]
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · exact fun n => (part_cont N n e).aestronglyMeasurable
  · exact (continuous_const.intervalIntegrable 0 b).1
  · exact fun n => Eventually.of_forall (hM n)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact part_lim hx he ⟨ht.1.le,ht.2.trans hb.2⟩
end SASH
