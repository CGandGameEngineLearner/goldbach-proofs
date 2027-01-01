import Conjectures.TriangleLogSaving.Mv04.OuterSample

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from TriangleLogSaving.Mv08.Moments.
open Finset Filter MvPairEight MvPairEight.Distribution MvPairEight.ModelTransfer
open scoped Classical
noncomputable section
namespace MVFour.Outer
variable {κ : Type} {P : Finset ℕ} {t : Finset κ} {T : κ → Finset ℕ} {v : κ → ℝ}
variable {n h Y W j R : ℕ} {u : ℕ → ℝ} {M : ℝ}
private theorem model_eq (t : Finset κ) (T : κ → Finset ℕ) (v : κ → ℝ)
    (P : Finset ℕ) (h Y j W : ℕ) (M : ℝ) :
    (∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
       if Y/j < e*b*W then M / ((e*b:ℕ):ℝ) * avg t T v (Y/(j*e*b)) (min W (h/(j*b)))
       else 0) = M * modelTotal t T v P h Y j W := by
  unfold modelTotal
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem tail_le (P : Finset ℕ) (h Y R : ℕ) (hM : 0 ≤ M) :
    (∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
      8 * (M / ((e*b:ℕ):ℝ)) * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R)) ≤
    M * modelTail P h Y R := by
  let C := Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R
  have hsub : (∑ b ∈ bRange P h, 1/(b:ℝ)) ≤ ∑ b ∈ Icc 1 h, 1/(b:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hv : 0 ≤ ∑ e ∈ estrip h Y, vm e / e := sum_nonneg fun _ _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ = M * (8 * C * (∑ e ∈ estrip h Y, vm e / e) * (∑ b ∈ bRange P h, 1/(b:ℝ))) := by
      conv_rhs => rw [mul_sum (estrip h Y),sum_mul,mul_sum (estrip h Y)]
      refine sum_congr rfl fun e _ => ?_
      unfold C
      simp only [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub
      (mul_nonneg (mul_nonneg (by norm_num) hc) hv)) hM

theorem sample_bound (law : Law P t T v) (hw : ∀ q ∈ Icc 1 n, 0 ≤ u q)
    (hM : 0 ≤ M) (ho : ∀ p ∈ P, Odd p)
    (hW : ∀ A ∈ pieces R P, base A ≤ W) (hW1 : 1 ≤ W)
    (hsize : (h^2*W)^4 ≤ n^3) (hl : 1 + Real.log n ≤ (2:ℝ)^(5*R))
    (hE : ∀ m : ℕ, 1 ≤ m → m^4 ≤ n^3 →
      |(∑ q ∈ (Icc 1 n).filter (m ∣ ·), u q) - M/(m:ℝ)| ≤ err n R m) :
    (∑ q ∈ Icc 1 n, u q * datum P h Y j q) ≤
      M * modelTotal t T v P h Y j W + (M+n) * modelTail P h Y R := by
  calc
    _ = ∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
          ∑ q ∈ Icc 1 n, u q * dataTerm P (e*b) (Y/(j*e*b)) (h/(j*b)) q := by
      unfold datum bRange
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
      ring
    _ ≤ ∑ e ∈ estrip h Y, vm e * ∑ b ∈ bRange P h,
          ((if Y/j < e*b*W then M / ((e*b:ℕ):ℝ) * avg t T v (Y/(j*e*b)) (min W (h/(j*b)))
            else 0) +
          8 * ((M+n) / ((e*b:ℕ):ℝ)) * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R)) := by
      refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => ?_)
        ArithmeticFunction.vonMangoldt_nonneg
      have hprod : ∀ A ∈ factors P R h Y j e b, 1 ≤ e*b*base A ∧ (e*b*base A)^4 ≤ n^3 := by
        intro A hA
        obtain ⟨hodd,_,hup⟩ := factor_size law.primes ho hW hW1 he hb hA
        exact ⟨by rcases hodd with ⟨a,ha⟩; omega, (Nat.pow_le_pow_left hup 4).trans hsize⟩
      have step := clipped_transfer (B:=e*b) (E:=err n R) law hw (fun x => x) hM hW
        (fun A hA => hE _ (hprod A hA).1 (hprod A hA).2)
        (live_mul hW (mem_Icc.mp (mem_filter.mp he).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1)
      refine step.trans ?_
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      rw [add_div, mul_add, add_mul]
      exact add_le_add le_rfl (sample_error law.primes ho hW hW1 he hb hsize hl)
    _ ≤ _ := by
      simp only [sum_add_distrib, mul_add]
      rw [model_eq]
      exact add_le_add le_rfl (tail_le P h Y R (by positivity))

end MVFour.Outer
