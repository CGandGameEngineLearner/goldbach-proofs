import Conjectures.Bsd.ClosureDotPort02.NSASlowBase

/- [NEED-PC1] The bottom-scale power comparison for every sufficiently slow
   positive infinite value. Actual NSA/Slow L89–114 from OpenAI/math
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2, blob
   b54682222d0b7bcf8d172f43ed1fcccbf7eb9db7. The polynomial family is
   represented directly and realized by fixed-carrier saturation.
   SPDX-License-Identifier: Apache-2.0 -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter ShelfModel GermKit Growth

section RepRules
universe u
variable {α : Type u} [Field α] {j : Stage} {x y : Hy α} {a b : Sample → α}

theorem Rep.field_pow (hx : Rep j x a) (n : ℕ) :
    Rep j (x ^ n) (fun i => a i ^ n) := by
  induction n with
  | zero =>
      simpa only [pow_zero, Nat.cast_one] using (rep_field_natCast (α := α) j 1)
  | succ n ih =>
      simpa only [pow_succ] using (Rep.field_mul ih hx)

variable [LinearOrder α] [IsStrictOrderedRing α]

theorem Rep.field_max (hx : Rep j x a) (hy : Rep j y b) :
    Rep j (max x y) (fun i => max (a i) (b i)) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy.trans (pay_eq.mpr (((Rep.field_le hx hy).mp h).mono
      (fun _ hi => (max_eq_right hi).symm)))
  · rw [max_eq_left h]
    exact hx.trans (pay_eq.mpr (((Rep.field_le hy hx).mp h).mono
      (fun _ hi => (max_eq_left hi).symm)))

theorem Rep.field_abs (hx : Rep j x a) :
    Rep j |x| (fun i => |a i|) := by
  rcases le_total (0 : Hy α) x with h | h
  · rw [abs_of_nonneg h]
    exact hx.trans (pay_eq.mpr (((Rep.field_le (rep_field_zero j) hx).mp h).mono
      (fun _ hi => (abs_of_nonneg hi).symm)))
  · rw [abs_of_nonpos h]
    exact (Rep.field_neg hx).trans (pay_eq.mpr (((Rep.field_le hx (rep_field_zero j)).mp h).mono
      (fun _ hi => (abs_of_nonpos hi).symm)))

end RepRules

def swellPowerPred (x : Hy ℝ) (n : ℕ) : Hy (ℝ → Prop) :=
  Lift.map (fun a q => (2 : ℝ) ^ n < q ∧ (max 2 |q|) ^ n * |a| < 1) x

theorem fixedHolds_swellPower (x q : Hy ℝ) (n : ℕ) :
    FixedHolds (swellPowerPred x n) q ↔
      (2 : Hy ℝ) ^ n < q ∧ (max 2 |q|) ^ n * |x| < 1 := by
  obtain ⟨j,a,b,hx,hq⟩ := pair_rep_hy x q
  have h2 : Rep j (2 : Hy ℝ) (fun _ => (2 : ℝ)) := rep_field_natCast j 2
  have h1 : Rep j (1 : Hy ℝ) (fun _ => (1 : ℝ)) := rep_field_natCast j 1
  have hP : Rep j (swellPowerPred x n) (fun i t =>
      (2 : ℝ) ^ n < t ∧ (max 2 |t|) ^ n * |a i| < 1) :=
    Lift.rep_map _ hx
  have hm := Rep.field_mul (Rep.field_pow (Rep.field_max h2 (Rep.field_abs hq)) n)
    (Rep.field_abs hx)
  calc
    FixedHolds (swellPowerPred x n) q ↔ ∀ᶠ i in base j,
      (2 : ℝ) ^ n < b i ∧ (max 2 |b i|) ^ n * |a i| < 1 :=
      fixedHolds_rep hP hq
    _ ↔ (2 : Hy ℝ) ^ n < q ∧ (max 2 |q|) ^ n * |x| < 1 := by
      rw [eventually_and]
      exact and_congr (Rep.field_lt (Rep.field_pow h2 n) hq).symm
        (Rep.field_lt hm h1).symm

theorem much_iff_powers_one (g x : Hy ℝ) :
    Growth.Much g x 1 ↔ ∀ n : ℕ, (max 2 |g|) ^ n * |x| < 1 := by
  simp only [Growth.Much, Growth.Grow, abs_one, not_exists, not_le]

theorem swell_tiny {x : Hy ℝ} (h : Growth.Much 2 x 1) :
    ∀ᶠ q in Swell, Growth.Much q x 1 := by
  obtain ⟨k, hk⟩ := saturation_fixed (swellPowerPred x) (by
    intro n
    let q : Hy ℝ := (2 : Hy ℝ) ^ (n + 1)
    have hpq : 0 < q := by dsimp [q]; positivity
    have hq2 : 2 ≤ q := by
      dsimp [q]
      simpa only [pow_one] using
        (pow_le_pow_right₀ (show (1 : Hy ℝ) ≤ 2 by norm_num)
          (show 1 ≤ n + 1 by omega))
    refine ⟨q, fun m hm => (fixedHolds_swellPower x q m).mpr ⟨?_, ?_⟩⟩
    · dsimp [q]
      exact pow_lt_pow_right₀ (show (1 : Hy ℝ) < 2 by norm_num) (Nat.lt_succ_of_le hm)
    · rw [abs_of_pos hpq, max_eq_right hq2]
      dsimp [q]
      rw [← pow_mul]
      have ht := (much_two_one_iff_band x).mp h ((n + 1) * m)
      rw [← one_div, lt_div_iff₀ (by positivity)] at ht
      simpa only [mul_comm] using ht)
  have hk' (n : ℕ) := (fixedHolds_swellPower x k n).mp (hk n)
  have pk : 0 < k := (show (0 : Hy ℝ) < (2 : Hy ℝ) ^ 0 by norm_num).trans (hk' 0).1
  have hg : Growth.Much 2 1 k :=
    (much_two_from_one_iff k).mpr (fun n => by
      rw [abs_of_pos pk]
      exact (hk' n).1)
  filter_upwards [swell_pos, swell_le pk hg] with q hq hle
  apply (much_iff_powers_one q x).mpr
  intro n
  have hm : max (2 : Hy ℝ) |q| ≤ max 2 |k| := by
    rw [abs_of_pos hq, abs_of_pos pk]
    exact max_le_max le_rfl hle
  have hz : 0 ≤ max (2 : Hy ℝ) |q| := (by norm_num : (0 : Hy ℝ) ≤ 2).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hm n) (abs_nonneg x)).trans_lt (hk' n).2

theorem slow_tiny' {x : Hy ℝ} (h : Growth.Much 2 x 1) :
    ∀ᶠ ε in Slow, Growth.Much ε⁻¹ x 1 :=
  swell_tiny h

end OAI.NumberTheory.RankCircuits.NSA
