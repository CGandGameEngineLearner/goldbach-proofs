import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseSeries

noncomputable section
namespace FTOD.Pulse
open Finset Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] (H T B : Op V) (x : V)

theorem plain_zero : plain H T 0 = 1 := by
  norm_num [plain, stream, rise, lead_at, sum_range_succ]

theorem plain_two (hx : H x = 0) : plain H T 2 x = 0 := by
  norm_num [plain, stream, rise, lead_at, sum_range_succ, Nat.factorial,
    front, middle, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, hx]
  module

theorem plain_four (hx : H x = 0) : plain H T 4 x = 0 := by
  norm_num [plain, stream, rise, lead_at, sum_range_succ, Nat.factorial, pow_succ,
    front, middle, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    hx, map_add, map_smul, map_sub]
  module

def cubic (H T : Op V) (x : V) :=
  (1/32 : ℝ) • H (H (T x)) - (1/48 : ℝ) • T (H (T x))

set_option maxHeartbeats 1200000 in
theorem plain_six (hx : H x = 0) (ht : H (T (T x)) = 0) :
    plain H T 6 x = cubic H T x := by
  norm_num [plain, stream, rise, lead_at, sum_range_succ, Nat.factorial, pow_succ,
    front, middle, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    hx, ht, map_add, map_smul, map_sub, cubic]
  module

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem plain_eight (hx : H x = 0) (ht : H (T (T x)) = 0) :
    plain H T 8 x = (1/2 : ℝ) • H (cubic H T x) := by
  norm_num [plain, stream, rise, lead_at, sum_range_succ, Nat.factorial, pow_succ,
    front, middle, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    hx, ht, map_add, map_smul, map_sub, cubic]
  module

end FTOD.Pulse

end

noncomputable section
namespace FTOD.Pulse
open Finset Module

variable {V : Type} [AddCommGroup V] [Module ℝ V] (H T B : Op V) (x : V)

lemma rise_eq (f g : ℕ → Op V) (k n : ℕ) (J : Op V)
    (he : ∀ i ≤ n / k, f (n-k*i) = g (n-k*i)) : rise f k J n = rise g k J n := by
  apply sum_congr rfl
  intro i hi
  rw [he i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem spiked_even (n : ℕ) (h : n < 10) (he : n < 5 ∨ Even n) :
    spiked H T B n = plain H T n := by
  apply rise_eq
  intro i hi
  apply rise_eq
  intro j hj
  let m := n - 2*i - 2*j
  let P := front H T
  change rise (lead P) 5 B m = lead P m
  by_cases hl : m < 5
  · rw [rise, show m / 5 = 0 by omega]
    simp
  · have hm : m / 5 = 1 := by omega
    have hh : Odd (m - 5) := by
      rcases he with he | ⟨k,hk⟩
      · unfold m at hl
        omega
      · refine ⟨(m-5)/2,?_⟩
        unfold m at *
        omega
    obtain ⟨k,hk⟩ := hh
    rw [rise, hm, sum_range_succ]
    simp [hk,lead_odd]

theorem spike_five : spiked H T B 5 x = B x := by
  norm_num [spiked,insertSeq,rise,lead_at,sum_range_succ,Nat.factorial]

theorem spike_seven (hx : H x = 0) :
    spiked H T B 7 x =
      (1/4:ℝ) • (H (B x) + T (B x) - B (T x)) := by
  norm_num [spiked,insertSeq,rise,lead_at,sum_range_succ,Nat.factorial,pow_succ,
    front,middle,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    hx,map_add,map_sub,map_smul]
  module

def ninth (H T B : Op V) (x : V) :=
  (1/32:ℝ) • (B (H (T x)) + B (T (T x)) + T (T (B x)) + H (H (B x)) +
    T (H (B x)) + H (T (B x)) - (2:ℝ) • H (B (T x)) - (2:ℝ) • T (B (T x)))

set_option maxHeartbeats 950000 in
theorem spike_nine (hx : H x = 0) : spiked H T B 9 x = ninth H T B x := by
  norm_num [spiked,insertSeq,rise,lead_at,sum_range_succ,Nat.factorial,pow_succ,
    front,middle,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    hx,map_add,map_sub,map_smul,ninth]
  module

theorem ninth_average (a : ℝ) (hT : ∀ v, T (T v) = (a^2 : ℝ) • v) :
    (1/2:ℝ) • (ninth H T B x + ninth H (-T) B x) =
      (1/32:ℝ) • H (H (B x)) + (a^2/16) • B x - (1/16:ℝ) • T (B (T x)) := by
  simp only [ninth, LinearMap.neg_apply, map_neg, neg_neg, hT, map_smul]
  module

end FTOD.Pulse

end
