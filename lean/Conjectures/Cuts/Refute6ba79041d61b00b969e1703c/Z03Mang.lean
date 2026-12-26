import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z01Events
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z02Source

section PartMang
/-! Truncated Vaughan identity for the prime marker law. -/
noncomputable section
namespace Endpoint
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.vonMangoldt

def lamA : ArithmeticFunction ℂ := ⟨fun n => (Λ n:ℂ), by simp⟩
def lamS (w : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ≤ w then (Λ n:ℂ) else 0, by simp⟩
def lamL (w : ℕ) := lamA - lamS w
def logZ := lamA * zetaA
def logLow (w : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => low w n * Real.log n, by simp⟩

lemma logZ_apply (n : ℕ) : logZ n = Real.log n := by
  rw [logZ, zetaA, ArithmeticFunction.coe_mul_zeta_apply, ← ArithmeticFunction.vonMangoldt_sum,
    Complex.ofReal_sum]
  rfl

lemma lamL_zero {n w : ℕ} (h : n ≤ w) : lamL w n = 0 := by
  unfold lamL; rw [sub_apply]; simp [lamA,lamS,h]
lemma lamS_zero {n w : ℕ} (h : w < n) : lamS w n = 0 := by simp [lamS,h.not_ge]

lemma mang_split (w : ℕ) :
    lamA = lamS w + low w * logZ - (low w * lamS w) * zetaA + lamL w * (high w*zetaA) := by
  have he : (μ:ArithmeticFunction ℂ) * zetaA = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  unfold lamL logZ high
  linear_combination -(lamA - lamS w) * he

lemma lam_convolution (n w : ℕ) :
    (low w * logZ) n = (low w*zetaA) n * Real.log n - (logLow w*zetaA) n := by
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,
    sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have h := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
  have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
  change low w x.1 * logZ x.2 =
    low w x.1 * zetaA x.2 * Real.log n - low w x.1 * (Real.log x.1:ℂ) * zetaA x.2
  rw [logZ_apply, zetaA_of_pos h2, ← h.1, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast; ring

lemma lam_identity {W N : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 N)
    (hW : ∀ n ∈ s, W < n) (z : ℕ → ℂ) :
    (∑ n ∈ s, (Λ n:ℂ) * z n) =
    (∑ n ∈ s, (Real.log n:ℂ) * ((low W*zetaA) n * z n)) -
       bil N s (logLow W) zetaA z - bil N s (low W*lamS W : ArithmeticFunction ℂ) zetaA z +
       bil N s (lamL W) (high W*zetaA : ArithmeticFunction ℂ) z := by
  rw [←conv_bil hs, ←conv_bil hs, ←conv_bil hs, ←sum_sub_distrib,
    ←sum_sub_distrib, ←sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  change lamA n * z n = _
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n) (mang_split W)
  simp only [add_apply,sub_apply,lamS_zero (hW n hn),lam_convolution] at h
  rw [h];ring

lemma small_lam_support {n W : ℕ} (h : (low W*lamS W) n ≠ 0) : n ≤ W^2 := by
  by_contra hl
  apply h
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1 : W < p.1
  · rw [low_eq h1,zero_mul]
  have h2 : W < p.2 := by
    by_contra! hle
    exact hl (by rw [← he, sq]; gcongr; exact le_of_not_gt h1)
  rw [lamS_zero h2, mul_zero]

lemma log_scale {B : ℝ} (hb : 2 ≤ B) {n : ℕ} (hn : (n:ℝ) ≤ B^5001) :
    Real.log n ≤ 5001*B := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp; linarith
  apply (Real.log_le_log (by positivity) hn).trans
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (x:=B) (by linarith)) (by norm_num)

lemma lam_bounds (W n : ℕ) : ‖lamS W n‖ ≤ Real.log n ∧ ‖lamL W n‖ ≤ Real.log n := by
  by_cases h : n ≤ W
  · simp [lamL_zero h,lamS,h,Real.log_natCast_nonneg,abs_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg,ArithmeticFunction.vonMangoldt_le_log]
  · unfold lamL; rw [sub_apply];simp [lamA,lamS,h,Real.log_natCast_nonneg,abs_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg,ArithmeticFunction.vonMangoldt_le_log]

lemma small_lam_bound (n W : ℕ) : ‖(low W*lamS W) n‖ ≤ (n.divisors.card:ℝ) * Real.log n := by
  rw [ArithmeticFunction.mul_apply]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, Real.log n := by
      refine sum_le_sum fun x hx => ?_
      have h := Nat.snd_mem_divisors_of_mem_antidiagonal hx
      have h1 := Nat.pos_of_mem_divisors h
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (low_norm ..)).trans
        ((lam_bounds ..).1.trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.divisor_le h)))
    _ = _ := by rw [Nat.sum_divisorsAntidiagonal (fun _ _ => Real.log n)];simp

end Endpoint
end
end PartMang
