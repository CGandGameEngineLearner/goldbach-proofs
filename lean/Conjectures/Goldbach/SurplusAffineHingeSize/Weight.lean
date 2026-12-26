import Conjectures.Goldbach.SurplusAffineHingeSize.PartialIntegral
import Conjectures.Goldbach.SurplusAffineHingeSize.Decay
import Conjectures.Goldbach.SurplusAffineHingeSize.SampleBand
import Conjectures.Goldbach.SurplusAffineHingeSize.Integrated
import Conjectures.Goldbach.SurplusAffineHingeSize.Point

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

open scoped Topology
set_option maxHeartbeats 2500000 in
lemma total_budget (hb : CosineBounds) :
    ∃ C : ℝ, 0 < C ∧ ∀ N J : ℕ, 3 ≤ N →
    (∑ e ∈ (Nat.primesLE N).powerset, wt e * budget N J (width N) e) ≤ C := by
  obtain ⟨K,hK,h⟩ := decay hb
  let r := (2:ℝ)^(-0.02:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs := (hasSum_geometric_of_lt_one hr.le hr').mul_left K
  refine ⟨K * (1-r)⁻¹,mul_pos hK (inv_pos.mpr (by linarith)),?_⟩
  intro N J hn
  unfold budget
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [← hs.tsum_eq]
  refine le_trans (sum_le_sum ?_) (hs.summable.sum_le_tsum (range J) (fun i _ => by positivity))
  intro j _
  have h' := h N (2^j) (width N) hn (Nat.one_le_pow _ _ (by decide))
    (by unfold width; exact Real.rpow_nonneg (by linarith [Energy.logN hn]) _) le_rfl
  unfold r
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h'
  refine le_trans ?_ h'
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def clip (N J : ℕ) (e : Finset ℕ) (b : ℝ) : ℝ :=
  if b < 0 then 0 else |part N J e b|

lemma clip_nn (N J : ℕ) (e : Finset ℕ) (b : ℝ) : 0 ≤ clip N J e b := by
  unfold clip; split <;> simp

set_option maxHeartbeats 2500000 in
lemma shift_budget :
    ∃ A : ℝ, 0 < A ∧ ∀ N J : ℕ, 3 ≤ N → 1/Real.log N ≤ width N → width N ≤ 1/2 →
      ∀ (z : ℝ) (a : ℕ → ℝ), (∀ p, |a p-z| ≤ width N) →
      ∀ e : Finset ℕ, (∑ p ∈ Nat.primesLE N,
        v p * lx N p * clip N J e (a p - lx N p)) ≤ A * budget N J (width N) e := by
  obtain ⟨C,hC,hs⟩ := sample_band
  refine ⟨6*C,by positivity,?_⟩
  intro N J hN hw hw' z a ha e
  have hl := Energy.logN hN
  let r := fun (p : ℕ) => Real.log p / (p:ℝ) / Real.log N
  let g := fun (j p : ℕ) => ‖band N (2^j) e (a p - lx N p)‖
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, 6 * (r p * ∑ j ∈ range J, g j p) := by
      refine sum_le_sum fun p hp => ?_
      have hpp := (Nat.mem_primesLE.mp hp).2
      have hx : 0 ≤ lx N p := div_nonneg (Energy.logp hpp).le (by linarith)
      have hc : clip N J e (a p - lx N p) ≤ ∑ j ∈ range J, g j p := by
        unfold clip; split
        · exact sum_nonneg fun _ _ => norm_nonneg _
        rw [part_eq]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => Complex.abs_re_le_norm _)
      have hr : 0 ≤ (6/(p:ℝ))*lx N p := mul_nonneg (by positivity) hx
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (Energy.v_le hpp) hx)
        hc (clip_nn ..) hr).trans_eq ?_
      unfold lx r
      ring
    _ = 6 * ∑ j ∈ range J, ∑ p ∈ Nat.primesLE N, r p * g j p := by
      rw [← mul_sum]; simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ 6 * ∑ j ∈ range J, C * ((1+Real.sqrt (width N * (2^j:ℕ))) * size N (2^j) e) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact hs N hl (width N) hw hw' z a (fun p _ => ha p) (2^j) (Nat.one_le_pow _ _ (by decide))
        (fun m => coeff m (lx N) e)
    _ = _ := by rw [← mul_sum, ← mul_assoc]; rfl
end SASH
