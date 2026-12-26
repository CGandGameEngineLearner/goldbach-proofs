import Conjectures.Goldbach.SurplusAffineHingeMove.HCodec
import Conjectures.Goldbach.SurplusAffineHingeMove.HEnergy
import Conjectures.Goldbach.SurplusAffineHingeMove.HDyadic
/- Uniform frequency loss for the shifted real-line integral. Each dyadic
   block costs at most 2^(j/40) times its square energy and the movement gain. -/
namespace NianAffineMove.Frame
noncomputable section
open Finset Filter
open scoped Topology

def bill (j : ℕ) (b : Bool) (h : ℝ) : ℝ :=
  2 * ((2:ℝ)^(1/40:ℝ))^j * gain b h

lemma bill_nonneg (j : ℕ) (b : Bool) (h : ℝ) : 0 ≤ bill j b h := by
  unfold bill gain
  split <;> positivity

lemma phase_bill {j : ℕ} {m : ℤ} (hm : m.natAbs < 2^(j+1)) (b : Bool) (h : ℝ) :
    ‖phase m b h‖ ≤ bill j b h := by
  cases b
  · have ht := one_le_pow₀ (Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/40)) (n:=j)
    simp only [phase,bill,gain,Bool.false_eq_true,ite_false,wave_norm,mul_one]
    linarith
  · have he : (m.natAbs:ℝ) ≤ 2*2^j := by
      exact_mod_cast hm.le.trans_eq (pow_succ' (2:ℕ) j)
    let x := (2:ℝ)^j * |h|
    have hx : 0 ≤ x := by unfold x; positivity
    have hb : bill j true h = 2 * x^(1/40:ℝ) := by
      simp only [bill,gain,ite_true,x,Real.mul_rpow (by positivity : (0:ℝ)≤2^j) (abs_nonneg h),
        Real.rpow_pow_comm (by norm_num : (0:ℝ)≤2),mul_assoc]
    rw [hb]
    refine (phase_bound m h).trans ?_
    rcases le_total x 1 with h₁|h₁
    · have hy : x ≤ x^(1/40:ℝ) := Real.self_le_rpow_of_le_one hx h₁ (by norm_num)
      refine (min_le_right _ _).trans ?_
      unfold x at *
      linarith only [hy,mul_le_mul_of_nonneg_right he (abs_nonneg h)]
    · exact (min_le_left _ _).trans (le_mul_of_one_le_right (by norm_num)
        (Real.one_le_rpow h₁ (by norm_num)))

lemma dataN {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) : 2 ≤ N^8 ∧ w < N^8 := by
  have hn : N < N^8 := by
    have := Nat.pow_lt_pow_right hN (by decide : 1 < 8)
    simpa using this
  exact ⟨hN.trans hn.le,hwN.trans_lt hn⟩

lemma base_zero {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {h : ℝ} (hh : |h| ≤ 1) (b : Bool) : energy (profile (N^8) w b h) 0 = 0 := by
  have hq := dataN hN hwN
  change ‖coef _ _‖ ^ 2 = _
  rw [profile_coeff hN hwN hw hh b,coef,
    fourierCoeffOn_Dfun_zero _ _ hq.1 (high_two hw) hq.2 hw,mul_zero,norm_zero]
  norm_num

lemma one_sign {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {h : ℝ} (hh : |h| ≤ 1) (b : Bool) {m : ℤ} (hm : m ≠ 0) {j : ℕ} (hj : m.natAbs < 2^(j+1)) :
    energy (profile (N^8) w b h) m ≤
      (bill j b h)^2 * (sinProd (N^8) m.natAbs w / (m.natAbs:ℝ)^4) / 2 := by
  have hq := dataN hN hwN
  change ‖coef _ _‖ ^ 2 ≤ _
  rw [profile_coeff hN hwN hw hh b, norm_mul,mul_pow,coef,
    norm_sq_fourierCoeffOn_Dfun_nonzero _ _ hq.1 (high_two hw) hq.2 hw m hm]
  have hpos := sinProd_nonneg (N^8) m.natAbs w
  have hx : (0:ℝ)<m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm)
  have hp : (2:ℝ) ≤ 16 * Real.pi ^4 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) Real.pi_gt_three.le 4
    linarith
  have hu := mul_le_mul_of_nonneg_right hp (pow_nonneg hx.le 4)
  have hr := div_le_div_of_nonneg_left hpos (by positivity : 0 < 2*(m.natAbs:ℝ)^4) hu
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (phase_bill hj b h) 2) hr
    (by positivity) (sq_nonneg _)).trans_eq ?_
  ring

lemma band_charge {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {h : ℝ} (hh : |h| ≤ 1) (b : Bool) (j : ℕ) :
    (∑ k ∈ Ico (2^j) (2^(j+1)), joined (profile (N^8) w b h) k) ≤
      (bill j b h * Real.sqrt (dyadicBlock (N^8) j w))^2 := by
  rw [mul_pow,Real.sq_sqrt (dyadicBlock_nonneg _ _ _),dyadicBlock,mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  have hk0 : 0 < k := (pow_pos (by decide : 0 < (2:ℕ)) j).trans_le h₁
  have hp := one_sign hN hwN hw hh b (m:=(k:ℤ)) (by omega) (j:=j) (by simpa using h₂)
  have hm := one_sign hN hwN hw hh b (m:=-(k:ℤ)) (by omega) (j:=j) (by simpa using h₂)
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at hp hm
  unfold joined
  linarith only [hp,hm]

lemma full_limit {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {h : ℝ} (hh : |h| ≤ 1) (b : Bool) :
    Tendsto (packet (profile (N^8) w b h)) atTop (𝓝 (full (profile (N^8) w b h))) :=
  packet_limit (cont_profile ..) (base_zero hN hwN hw hh b)

lemma series_charge {N w : ℕ} (hN : 2 ≤ N) (hwN : w ≤ N) (hw : 3 ≤ w.primeFactors.card)
    {h : ℝ} (hh : |h| ≤ 1) (b : Bool) (J : ℕ) :
    packet (profile (N^8) w b h) J ≤
      ∑ j ∈ range J, bill j b h * Real.sqrt (dyadicBlock (N^8) j w) :=
  packet_bound (base_zero hN hwN hw hh b) J _
    (fun j => mul_nonneg (bill_nonneg j b h) (Real.sqrt_nonneg _)) (band_charge hN hwN hw hh b)

end
end NianAffineMove.Frame
