import Conjectures.TriangleLogSaving.Gv03.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

theorem rat_mem (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    0 ≤ rat P ∧ rat P ≤ 1 := by
  have h (p : ℕ) (h : p ∈ P) : 1 ≤ (p:ℝ) := by exact_mod_cast (hp p h).one_lt.le
  constructor
  · exact prod_nonneg fun p hp' => sub_nonneg.mpr (div_le_self zero_le_one (h p hp'))
  · exact prod_le_one₀ (fun p hp' => sub_nonneg.mpr (div_le_self zero_le_one (h p hp')))
      (fun p _ => sub_le_self _ (by positivity))

theorem odd_prime {p y : ℕ} (h : p ∈ oddP y) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_erase.mp h).2

private lemma low (R : ℕ) : 1 ≤ 2^R * rat (oddP R) := by
  have h : (oddP R).card ≤ R := by
    have h : oddP R ⊆ Icc 1 R := fun p hp =>
      mem_Icc.mpr ⟨(odd_prime hp).pos, Nat.le_of_mem_primesLE (mem_erase.mp hp).2⟩
    simpa using card_le_card h
  have hl : 1 ≤ ∏ p ∈ oddP R, 2 * (1 - 1/(p:ℝ)) := by
    refine one_le_prod₀ ?_
    intro p hp
    have hl : (2:ℝ) ≤ p := by exact_mod_cast (odd_prime hp).two_le
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hl]
  rw [prod_mul_distrib, prod_const] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h)
    (rat_mem _ (fun _ h => odd_prime h)).1)

private lemma avScale (k : ℕ) (δ : ℝ) (hd : 0 < δ) : ∀ᶠ t : ℝ in atTop,
    ∀ b : ℝ, 0 ≤ b → rat (oddP (cutoff t)) * b ≤ 2 / t →
      ((4:ℝ)^(cutoff t) + 2 + k) * b < δ := by
  have hs : Tendsto (fun t : ℝ => exp (log t / 2)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_log_atTop.atTop_div_const (by norm_num))
  filter_upwards [hs.eventually (eventually_gt_atTop ((3+(k:ℝ))*2 / δ)),
    eventually_ge_atTop (1:ℝ)] with t hs ht b hb hr
  have ht0 : 0 < t := by linarith
  let R := cutoff t
  have hR : (R:ℝ) ≤ log t / 32 := Nat.floor_le (by have := Real.log_nonneg ht; positivity)
  have hl : (8:ℝ)^R ≤ exp (log t / 2) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num)
      (show (8:ℝ) ≤ exp 16 by linarith [add_one_le_exp (16:ℝ)]) R)
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)
  have hu : b ≤ 2^R * (2/t) := calc
    _ ≤ (2 ^ R * rat (oddP R)) * b := le_mul_of_one_le_left hb (low _)
    _ ≤ _ := by rw [mul_assoc]; gcongr
  have hv : (4:ℝ)^R + 2 + k ≤ (3+k) * (4:ℝ)^R := by
    have hf : 1 ≤ (4:ℝ)^R := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) k)]
  refine lt_of_le_of_lt (mul_le_mul hv hu hb (by positivity)) ?_
  rw [show (3+(k:ℝ))*4^R*(2^R*(2/t)) = (3+k)*2*8^R/t by
    rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]; ring, div_lt_iff₀ ht0]
  have ha := (div_lt_iff₀ hd).mp hs
  have ht2 : exp (log t / 2) * exp (log t / 2) = t := by
    rw [← exp_add, add_halves, exp_log ht0]
  calc
    _ ≤ (3+(k:ℝ))*2*exp (log t / 2) := by gcongr
    _ < _ := by
      have := mul_lt_mul_of_pos_right ha (exp_pos (log t / 2))
      linarith [congrArg (fun x : ℝ => δ * x) ht2]

theorem avgNum (k : ℕ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ t : ℝ in atTop,
  ∀ (Q : ℕ) (v b : ℝ), 0 ≤ b → b ≤ 1 → rat (oddP (cutoff t)) * b ≤ 2 / t →
  0 ≤ v → v ≤ 12*t → |(Q:ℝ)-v| ≤ 1 → ∀ m : ℕ,
  |(m:ℝ) - (Q:ℝ) * rat (oddP (cutoff t))| ≤ (4:ℝ)^(cutoff t) + 1 →
  |(m.choose k : ℝ) * b^k - expo (v * (rat (oddP (cutoff t)) * b)) k| ≤ ε := by
  have hc : UniformContinuousOn (fun x : ℝ => expo x k) (Set.Icc 0 25) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (by unfold expo; fun_prop)
  obtain ⟨δ,hd,hc⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  filter_upwards [avScale k (min δ 1) (by positivity), eventually_gt_atTop (0:ℝ)] with
    t ht ht0 Q v b hb _ hr hv hu hq m hh
  let r := rat (oddP (cutoff t))
  obtain ⟨hr0,hr1⟩ : 0 ≤ r ∧ r ≤ 1 := rat_mem _ (fun _ h => odd_prime h)
  have hm := (mul_le_mul_of_nonneg_right (abs_le.mp hq).1 hr0)
  have hn := (mul_le_mul_of_nonneg_right (abs_le.mp hq).2 hr0)
  let x := v * (r * b)
  have hx : x ≤ 24 := by
    calc
      _ ≤ 12*t * (2/t) := mul_le_mul hu hr (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have hx' : 0 ≤ x := by unfold x; positivity
  have aux (i : ℕ) (hi : i ≤ m) (hl : m ≤ i + k) :
      |expo (i*b) k - expo x k| ≤ ε := by
    have him : (i:ℝ) ≤ m := by exact_mod_cast hi
    have hmi : (m:ℝ) ≤ i+k := by exact_mod_cast hl
    have h : |(i:ℝ) * b - x| < min δ 1 := by
      refine lt_of_le_of_lt (abs_le.mpr ⟨?_,?_⟩) (ht b hb hr) <;>
        dsimp only [x, r] at * <;>
        nlinarith only [mul_le_mul_of_nonneg_right
          (show (i:ℝ) - v * rat (oddP (cutoff t)) ≥ -(4^(cutoff t)+2+k) by
            linarith [(abs_le.mp hh).1]) hb,
          mul_le_mul_of_nonneg_right
          (show (i:ℝ) - v * rat (oddP (cutoff t)) ≤ 4^(cutoff t)+2+k by
            linarith [(abs_le.mp hh).2]) hb]
    have hb1 := (abs_lt.mp (lt_min_iff.mp h).2).2
    exact (hc _ ⟨by positivity, by linarith⟩ _ ⟨hx', by linarith⟩
      (show dist ((i:ℝ) * b) x < δ by rw [Real.dist_eq]; exact (lt_min_iff.mp h).1)
      |>.le.trans_eq rfl : dist (expo (i*b) k) (expo x k) ≤ ε) |>.trans' (Real.dist_eq _ _).ge
  have hlo : expo (((m-k:ℕ):ℝ)*b) k ≤ (m.choose k:ℝ) * b^k := by
    unfold expo
    rw [mul_pow, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.pow_le_choose k m)) (by positivity)
    gcongr
    omega
  have hhi : (m.choose k:ℝ) * b^k ≤ expo (m*b) k := by
    unfold expo
    rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k m) (by positivity)
  change |(m.choose k:ℝ) * b^k - expo x k| ≤ ε
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (aux (m-k) (by omega) (by omega))).1],
    by linarith [(abs_le.mp (aux m le_rfl (by omega))).2]⟩

end CellP
