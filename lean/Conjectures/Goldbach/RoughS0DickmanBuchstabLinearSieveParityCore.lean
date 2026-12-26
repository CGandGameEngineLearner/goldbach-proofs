import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

private lemma intAux (b : ℝ) (hb : 2 ≤ b) :
    (∫ t in (2 : ℝ)..b, 1 / (t - 1)) = Real.log (b-1) := by
  have hp : ∀ t ∈ Set.uIcc (2 : ℝ) b, t - 1 ≠ 0 := by
    rw [Set.uIcc_of_le hb]
    intro t ht
    linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (2 : ℝ) b, HasDerivAt (fun x => Real.log (x-1)) (1/(t-1)) t := by
    intro t ht
    exact ((hasDerivAt_id' t).sub_const 1).log (hp t ht)
  have hc : ContinuousOn (fun t : ℝ => 1/(t-1)) (Set.uIcc 2 b) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  norm_num

theorem Conjectures.Goldbach.RoughS0DickmanBuchstabLinearSieveParityCore : (by
  classical
  exact
    (∀ (eg v F f : ℝ), 0 < eg → 0 < v →
      let A : ℝ := v * (F + f) / (2 * eg)
      let B : ℝ := v * (F - f) / (2 * eg)
      v * F / (2 * eg) = (A + B) / 2 ∧
      v * f / (2 * eg) = (A - B) / 2 ∧
      v * (F - f) / (2 * eg) = B ∧
      (f < F ↔ 0 < B)) ∧
    ((let A3 : ℝ := 1 + ∫ t in (2 : ℝ)..3, 1 / (t - 1);
      let B3 : ℝ := 1 - ∫ t in (2 : ℝ)..3, 1 / (t - 1);
      let E4 : ℝ := ∫ t in (2 : ℝ)..4, 1 / (t - 1);
      A3 = 1 + Real.log 2 ∧ B3 = 1 - Real.log 2 ∧ 0 < B3 ∧
      (A3 + B3) / 2 = 1 ∧ (A3 - B3) / 2 = Real.log 2 ∧ E4 = Real.log 3)) ∧
    (∀ (F f : ℝ → ℝ) (eg v : ℝ), 0 < eg → 3 < v →
      HasDerivAt (fun s => s * F s) (f (v - 1)) v →
      HasDerivAt (fun s => s * f s) (F (v - 1)) v →
      HasDerivAt (fun s => s * (F s + f s) / (2 * eg)) ((F (v - 1) + f (v - 1)) / (2 * eg)) v ∧
      HasDerivAt (fun s => s * (F s - f s) / (2 * eg)) (-(F (v - 1) - f (v - 1)) / (2 * eg)) v) ∧
    (∀ (Slb E R2 δ : ℝ), 0 < Slb → 0 < δ → E ≤ (1 - δ) * Slb →
      (Slb - E) / 2 ≤ R2 → (δ / 2) * Slb ≤ R2 ∧ 0 < R2)) := by

  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eg v F f he hv A B
    dsimp [A,B]
    refine ⟨by ring, by ring, rfl, ?_⟩
    rw [lt_div_iff₀ (by positivity : 0 < 2*eg),zero_mul,mul_pos_iff_of_pos_left hv,sub_pos]
  · dsimp
    rw [intAux 3 (by norm_num),intAux 4 (by norm_num),
        show (3:ℝ)-1=2 by norm_num,show (4:ℝ)-1=3 by norm_num]
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
    exact ⟨rfl,rfl,by linarith,by ring,by ring,rfl⟩
  · intro F f eg v _ _ ha hb
    constructor
    · simp_rw [mul_add]
      convert (hb.add ha).div_const (2*eg) using 1
      ext x
      dsimp
      ring
    · simp_rw [mul_sub]
      convert (ha.sub hb).div_const (2*eg) using 1
      ring
  · intro S E R d hs hd he hr
    constructor <;> nlinarith [mul_pos hd hs]
