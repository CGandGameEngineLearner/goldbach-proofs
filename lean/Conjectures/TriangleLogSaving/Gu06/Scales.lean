import Mathlib

open Filter Real
namespace RoughH

private lemma absorb (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    ∀ᶠ t : ℝ in atTop, a * t^d ≤ exp (b*t) := by
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop d hb).bound (inv_pos.mpr ha),
    eventually_ge_atTop (0:ℝ)] with t h ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht d), abs_of_pos (exp_pos _)] at h
  exact (le_inv_mul_iff₀ ha).mp h

theorem scales (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t^24 = Real.log n →
    ∃ y k : ℕ, 2 ≤ y ∧ 1 ≤ k ∧ Real.exp (t^20) < (y:ℝ)+1 ∧ Real.log y ≤ t^20 ∧
      8*C^2*t^180 ≤ (2:ℝ)^k ∧ 2048*C*t^60*(y:ℝ)^(2*k) ≤ n := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he : ∀ᶠ t : ℝ in atTop, 2 ≤ t ∧ 8*C^2*t^180 ≤ exp (log 2*t) ∧
      2048*C*t^60 ≤ exp (1*t) :=
    (eventually_ge_atTop _).and ((absorb _ _ (by positivity) hl _).and
      (absorb _ _ (by positivity) one_pos _))
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (T^24)), eventually_ge_atTop 1] with n hn hn1
  intro t ht htn
  have htT : T ≤ t := le_of_pow_le_pow_left₀ (n := 24) (by decide) (by linarith)
    (htn.symm ▸ (show T^24 ≤ log n from hn))
  obtain ⟨ht2,ha,hb⟩ := hT t htT
  let y := ⌊exp (t^20)⌋₊
  let k := ⌈t⌉₊
  have hy : 2 ≤ y := by
    apply Nat.le_floor
    have h := Real.add_one_le_exp (t^20)
    norm_num
    linarith [one_le_pow₀ ht (n := 20)]
  have hy' : (y:ℝ) ≤ exp (t^20) := Nat.floor_le (exp_pos _).le
  have hk : t ≤ (k:ℝ) := Nat.le_ceil _
  refine ⟨y,k,hy,?_,Nat.lt_floor_add_one _,?_,?_,?_⟩
  · exact_mod_cast ht.trans hk
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr hy'
  · refine ha.trans ?_
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num), Real.log_exp, ← Real.exp_nat_mul,
      mul_comm (k:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hl.le)
  · rw [one_mul] at hb
    have hk' : (k:ℝ) ≤ 2*t := by
      have h : (k:ℝ) < t+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    calc
      _ ≤ exp t * exp (t^20)^(2*k) := by gcongr
      _ = exp (t + (2*k:ℕ) * t^20) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ exp (t^24) := by
        apply Real.exp_le_exp.mpr
        push_cast
        calc
          _ ≤ t^21 + 2*(2*t)*t^20 := by
            have h : t ≤ t^21 := le_self_pow₀ ht (by decide)
            gcongr
          _ = t^21 * 5 := by ring
          _ ≤ t^21 * t^3 := by
            have h : (2:ℝ)^3 ≤ t^3 := by gcongr
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [htn, Real.exp_log (by positivity)]

end RoughH
