import Conjectures.Collatz.DriftWeightedBoundary.Base
import Conjectures.Collatz.EscapeParityCode

/- Each n-bit parity word occurs at most once on [0,2^n). We count words
   with a large final iterate using the generating function at sqrt 3.
   The strict numerical margin is captured by (1 + sqrt 3)^20 ≤ 2^29. -/
noncomputable section
open Finset
namespace DWB

def r : ℝ := (2:ℝ) ^ (1/40:ℝ)

theorem one_lt_r : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)

theorem r_pos : 0 < r := lt_trans zero_lt_one one_lt_r

theorem r_pow : r ^ 40 = 2 := by
  simpa only [r, one_div, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x:=(2:ℝ)) (n:=40) (by norm_num) (by decide)

theorem r_scale (j : ℕ) : (r^j)^40 = (2 : ℝ)^j := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, r_pow]

private theorem image_bound (x n : ℕ) :
    2^n * X n x ≤ 3^(W n x).card * (x + 2^n) := by
  induction n with
  | zero =>
    have hw : W 0 x = ∅ := by ext i; simp [W]
    rw [hw]
    simp [X]
  | succ n ih =>
    have hW : W (n+1) x = if X n x % 2 = 1 then insert n (W n x) else W n x := by
      rw [W,W,range_add_one,filter_insert]
    have hX : X (n+1) x = T (X n x) := rfl
    have hh : n ∉ W n x := by simp [W]
    rw [hW,hX,pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (X n x) with he|ho
    · have he' : X n x % 2 ≠ 1 := by omega
      rw [ite_eq_right he', T, ite_eq_left he]
      rw [mul_assoc]
      have hm : 2 * (X n x / 2) = X n x := by omega
      rw [hm]
      exact ih.trans (by gcongr; omega)
    · have ho' : X n x % 2 ≠ 0 := by omega
      rw [ite_eq_left ho, card_insert_of_notMem hh, T, ite_eq_right ho', pow_succ]
      have hle : 2 * ((3 * X n x + 1)/2) ≤ 3 * X n x + 1 := by omega
      have hp : 1 ≤ 3 ^ (W n x).card := Nat.one_le_pow _ _ (by decide)
      rw [mul_assoc]
      refine (Nat.mul_le_mul_left _ hle).trans ?_
      have he : 2^n ≤ 2^n * 3^(W n x).card := by simpa using Nat.mul_le_mul_left (2^n) hp
      linarith only [he, ih, Nat.zero_le (2^n)]

private theorem weight_sum (n : ℕ) :
    (∑ x ∈ range (2^n), (Real.sqrt 3)^(W n x).card) ≤ (1 + Real.sqrt 3)^n := by
  have inj : Set.InjOn (W n) (↑(range (2^n)) : Set ℕ) := by
    have h : Set.InjOn (W n) (Set.Ico 0 (0 + 2^n)) := Conjectures.Collatz.EscapeParityCode n 0
    intro x hx y hy
    exact h (by simpa using (mem_range.mp hx)) (by simpa using (mem_range.mp hy))
  have hs : (range (2^n)).image (W n) ⊆ (range n).powerset := by
    intro U h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (filter_subset _ _)
  have hf := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun U : Finset ℕ => (Real.sqrt 3)^U.card) hs (fun _ _ _ => by positivity)
  rw [sum_image inj] at hf
  have hprod := Finset.prod_one_add (f:=fun _ : ℕ => Real.sqrt 3) (range n)
  simp only [prod_const,card_range] at hprod
  rw [hprod]
  exact hf

private theorem sqrt_bound : (1 + Real.sqrt 3)^20 ≤ (2 : ℝ)^29 := by
  have hs : Real.sqrt 3 ≤ (362:ℝ)/209 := by
    rw [Real.sqrt_le_iff]
    norm_num
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_right hs (1:ℝ)) 20).trans ?_
  norm_num


private theorem sqrt_bound' : 1 + Real.sqrt 3 ≤ r ^ 58 := by
  have ra := r_pos
  apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
  rw [← pow_mul, show 58 * 20 = 40 * 29 from rfl, pow_mul, r_pow]
  exact sqrt_bound

private theorem member_bound {x j : ℕ} (hx : x ∈ exception j) :
    (r^j)^20 ≤ 2 * (Real.sqrt 3)^(W (j+1) x).card := by
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have xlt := mem_range.mp hx
  have e : 2^j ≤ 2 * 3^(W (j+1) x).card := by
    apply (Nat.mul_le_mul_left_iff (show 0 < 2^(j+1) by positivity)).mp
    refine ((Nat.mul_le_mul_left _ hy).trans (image_bound x (j+1))).trans ?_
    rw [show 2^(j+1) * (2 * 3^(W (j+1) x).card) =
        3^(W (j+1) x).card * (2^(j+1) + 2^(j+1)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hR : (2:ℝ)^j ≤ 2 * 3^(W (j+1) x).card := by exact_mod_cast e
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [← pow_mul, show 20*2=40 from rfl, r_scale, mul_pow, ← pow_mul,
    Nat.mul_comm (W (j+1) x).card, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  exact hR.trans (by gcongr; norm_num)

theorem exception_bound (j : ℕ) : ((exception j).card:ℝ) ≤ 6 * (r^j)^38 := by
  have hr := r_pos
  have hs : 1 + Real.sqrt 3 ≤ 3 := by
    have hh : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  apply (mul_le_mul_iff_left₀ (show 0 < (r^j)^20 by positivity)).mp
  calc
    _ = ∑ _ ∈ exception j, (r^j)^20 := by simp
    _ ≤ ∑ x ∈ exception j, 2 * (Real.sqrt 3)^(W (j+1) x).card :=
      sum_le_sum (fun _ h => member_bound h)
    _ ≤ ∑ x ∈ range (2^(j+1)), 2 * (Real.sqrt 3)^(W (j+1) x).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 2 * (1 + Real.sqrt 3)^(j+1) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_sum _) (by norm_num)
    _ ≤ 2 * ((r^58)^j * 3) := by
      rw [pow_succ]
      gcongr
      exact sqrt_bound'
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm 58 j, pow_mul]
      ring

end DWB
end
