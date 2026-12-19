import Conjectures.Goldbach.PoleLong.PoleCover

/-! A finite alternative using a single arithmetic progression of frequencies.
The step may vary with the reduced residue class. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi EvenKernel

theorem dilate (k d : ℕ) (x : ℝ) :
    EvenKernel.wave k ((d:ℝ)*x) = EvenKernel.wave (k*d) x := by
  unfold EvenKernel.wave
  push_cast
  congr 1
  ring

theorem stride_close {n M d p q : ℕ} (hd : 0 < d) (hn : 4032 ≤ n) (hM : 256*((M*d:ℕ):ℝ)^2 ≤ cutoff n)
    (hp : p ∈ central n) (hq : q ∈ central n) (h : |value q - value p| < 8 / cutoff n) :
    3*(M:ℝ)^2/8 ≤ pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q) := by
  have ht : pair M ((d:ℝ)*angle p) ((d:ℝ)*angle p) - pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q) ≤
      ∑ _i ∈ range M, ∑ _j ∈ range M, (1:ℝ)/8 := by
    unfold pair
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    rw [dilate,dilate]
    have hk := Nat.mul_lt_mul_of_pos_right (gap_lt hi hj) hd
    exact (mul_le_mul (Real.abs_cos_le_one _) (wave_close hk hn hM hp hq h)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at ht
  linarith [diagonal M ((d:ℝ)*angle p)]

theorem stride_sum (S : Finset ℕ) (M d : ℕ) :
    ∑ p ∈ S, ∑ q ∈ S, pair M (d*angle p) (d*angle q) =
    ∑ i ∈ range M, ∑ j ∈ range M, (coeff S (gap i j*d))^2 := by
  have swap (f : ℕ → ℕ → ℝ) : (∑ p ∈ S, ∑ i ∈ range M, f p i) =
      ∑ i ∈ range M, ∑ p ∈ S, f p i := sum_comm
  simp only [pair,coeff,pow_two,sum_mul_sum,dilate]
  simp_rw [swap]

theorem stride_bound {n M d : ℕ} {S : Finset ℕ} (hn : 4032 ≤ n)
    (hm : 0 < M) (hd : 0 < d) (hM : 256*((M*d:ℕ):ℝ)^2 ≤ cutoff n)
    (hs : S ⊆ central n) :
    3 * M * near n S ≤ 16 * ∑ k ∈ range M, (coeff S (k*d))^2 := by
  have h : 3*(M:ℝ)^2/8 * near n S ≤
      ∑ p ∈ S, ∑ q ∈ S, pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q) :=
    near_test (fun p q => pair M ((d:ℝ)*angle p) ((d:ℝ)*angle q))
      (fun _ _ => pair_nonneg _ _ _)
      (fun _ hp _ hq he => stride_close hd hn hM (hs hp) (hs hq) he)
  rw [stride_sum] at h
  have hb := h.trans (sum_le_sum fun i hi =>
    row hi (fun k => (coeff S (k*d))^2) (fun _ => sq_nonneg _))
  rw [sum_const,card_range,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  linarith only [hb]

def length (n : ℕ) := 64 * deg n

theorem stride_large {n d : ℕ} {S : Finset ℕ} (hn : 4032 ≤ n)
    (hm : 0 < length n) (hd : 0 < d) (hM : 256*((length n*d:ℕ):ℝ)^2 ≤ cutoff n)
    (hs : S ⊆ central n) (hc : (S.card:ℝ)^2 ≤ 4*deg n * near n S) :
    2 * (S.card:ℝ)^2 ≤ ∑ k ∈ Ico 1 (length n), (coeff S (k*d))^2 := by
  have hb := stride_bound hn hm hd hM hs
  have he : ∑ k ∈ range (length n), (coeff S (k*d))^2 =
      (S.card:ℝ)^2 + ∑ k ∈ Ico 1 (length n), (coeff S (k*d))^2 := by
    rw [show range (length n) = Ico 0 (length n) by ext; simp, sum_eq_sum_Ico_succ_bot hm]
    simp [coeff,EvenKernel.wave]
  rw [he,length,Nat.cast_mul,Nat.cast_ofNat] at hb
  unfold length
  linarith only [hb,hc]

end HeckeShadow.Pole
