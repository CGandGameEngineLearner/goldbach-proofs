import Conjectures.TriangleLogSaving.Mbr10.Groups

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open GammaSketch.Wave (kern delta w w_nonneg w_symm total total_nonneg summable_w)
open scoped Classical ComplexConjugate
noncomputable section
namespace MBR.Beta
variable {ι : Type}

def price (x y : ℝ) := 4 * w (⌊x⌋ - ⌊y⌋)

theorem price_symm (x y : ℝ) : price x y = price y x := by rw [price,price,w_symm]
theorem price_nonneg (x y : ℝ) : 0 ≤ price x y :=
  mul_nonneg (by norm_num) (w_nonneg _)

theorem price_entry (x y : ℝ) : ‖kern (x-y)‖ ≤ price x y := by
  let d := x-y
  let z := ⌊x⌋ - ⌊y⌋
  have h₁ : |d| ≤ ‖delta d‖ := by simpa [delta] using Complex.abs_im_le_norm (delta d)
  have h₂ : |d| ≤ ‖delta d+1‖ := by simpa [delta] using Complex.abs_im_le_norm (delta d+1)
  have h₃ : 1 ≤ ‖delta d‖ := by simpa [delta] using Complex.re_le_norm (delta d)
  have h₄ : 1 ≤ ‖delta d+1‖ := by
    have hh := Complex.re_le_norm (delta d+1)
    simp [delta] at hh
    unfold delta
    linarith
  have hp : 0 < ‖delta d‖ * ‖delta d + 1‖ := by
    apply mul_pos <;> linarith
  change ‖kern d‖ ≤ 4*w z
  rw [kern,norm_div,norm_one,norm_mul]
  by_cases hz : z = 0
  · have hh : 1 ≤ ‖delta d‖ * ‖delta d + 1‖ :=
      one_le_mul_of_one_le_of_one_le h₃ h₄
    rw [hz,show w 0 = 1 by norm_num [w],mul_one]
    rw [div_le_iff₀ hp]
    linarith
  have hb : |(z:ℝ)| ≤ |d|+1 := by
    rw [abs_le]
    unfold z d
    rw [Int.cast_sub]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x,Int.floor_le y,
      Int.lt_floor_add_one y,le_abs_self (x-y),neg_le_abs (x-y)]
  rw [w,ite_eq_right hz,zero_add,←mul_div_assoc,mul_one,div_le_div_iff₀ hp (by positivity)]
  have hh := mul_le_mul (by linarith : |(z:ℝ)| ≤ 2*‖delta d‖)
    (by linarith : |(z:ℝ)| ≤ 2*‖delta d+1‖) (abs_nonneg _) (by positivity)
  rw [←sq,sq_abs] at hh
  linarith

theorem price_sum {S : Finset ι} {y : ι → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (hl : Local y S M) (x : ℝ) :
    ∑ i ∈ S, price x (y i) ≤ 4*M*GammaSketch.Wave.total := by
  let f (i : ι) := ⌊x⌋ - ⌊y i⌋
  have hu (m : ℤ) : ((S.filter fun i => f i = m).card:ℝ) ≤ M := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hl ((⌊x⌋ - m:ℤ):ℝ))
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have h : ⌊x⌋ - m = ⌊y i⌋ := by unfold f at he; omega
    rw [h]
    exact mem_filter.mpr ⟨hi,Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have hsum (m : ℤ) :
      ∑ i ∈ S with f i = m, price x (y i) ≤ 4*M*w m := by
    calc
      _ = ∑ _i ∈ S with f _i = m, 4*w m := by
        refine sum_congr rfl (fun i hi => ?_)
        change 4*w (f i) = _
        rw [(mem_filter.mp hi).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_right (hu m) (w_nonneg m)]
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=S.image f) (fun i hi => mem_image_of_mem f hi)]
  apply (sum_le_sum (fun m _ => hsum m)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (summable_w.sum_le_tsum _ (fun m _ => w_nonneg m)) (show 0 ≤ 4*M by positivity)

def energy (S : Finset ι) (v : ι → ℂ) := ∑ i ∈ S, ‖v i‖^2

theorem price_diag {S : Finset ι} {y : ι → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (hl : Local y S M) (v : ι → ℂ) :
    ∑ i ∈ S, ∑ j ∈ S, price (y i) (y j) * ‖v i‖^2 ≤ 4*M*GammaSketch.Wave.total*energy S v := by
  rw [energy,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (price_sum hm hl _) (sq_nonneg _)

theorem majorant {S : Finset ι} {y : ι → ℝ} {M : ℝ}
    (hm : 0 ≤ M) (hl : Local y S M) (v : ι → ℂ) :
    ‖∑ i ∈ S, ∑ j ∈ S, (v i * conj (v j)) * kern (y i - y j)‖ ≤ 8*M*GammaSketch.Wave.total*energy S v := by
  let f (i j : ι) := price (y i) (y j) * ‖v i‖^2
  have hh : (∑ i ∈ S, ∑ j ∈ S, (f i j + f j i)) ≤ 8*M*GammaSketch.Wave.total*energy S v := by
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun i j => f j i)]
    have := price_diag hm hl v
    unfold f
    linarith
  refine le_trans (norm_sum_le _ _) (le_trans ?_ hh)
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j _
  unfold f
  rw [norm_mul,norm_mul,Complex.norm_conj,price_symm (y j) (y i),←mul_add,mul_comm]
  exact mul_le_mul (price_entry _ _) (by nlinarith [sq_nonneg (‖v i‖-‖v j‖)]) (by positivity)
    (price_nonneg _ _)

end MBR.Beta
end
