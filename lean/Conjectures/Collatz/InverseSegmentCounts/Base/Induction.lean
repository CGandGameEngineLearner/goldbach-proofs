import Conjectures.Collatz.InverseSegmentCounts.Base.Propagate

noncomputable section
open Finset
namespace IEB

/- The induction keeps all mixtures of constrained and free variables
at the same total depth, so it can be invoked on either side of the cut. -/
def Major (L k : ℕ) : Prop := ∀ n z : ℕ, 3^(L+4)*k ≤ n → z % 3 ≠ 0 →
    ∀ j ≤ k, (MX.F j (k-j) n z : ℝ) ≤ 2 * (n.choose k : ℝ)

def flux (n k z i : ℕ) : ℝ := (MX.F i (k-i) n z : ℝ)

variable {n k z L r i a b : ℕ}

theorem shorten (hn : 3^(L+4)*k ≤ n) (r : ℕ) :
    3^(L+4)*(k-r) ≤ n-r := by
  rw [Nat.mul_sub]
  have hr : r ≤ 3^(L+4)*r := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem ratio_small (hk : 0 < k) (hl : 4 ≤ L) (hn : 3^(L+4)*k ≤ n) :
    3^(L+4)*((k:ℝ)/n) ≤ 1 ∧ (k:ℝ)/n ≤ 1/6561 := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hh : (3:ℝ)^(L+4) * k ≤ n := by exact_mod_cast hn
  have hx : 3^(L+4) * ((k:ℝ)/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
    exact hh
  have hp : (6561:ℝ) ≤ 3^(L+4) := by
    rw [show (6561:ℝ) = 3^8 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨hx,?_⟩
  linarith only [hx,mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (k:ℝ)/n)]

private theorem flux_step (hl : 4 ≤ L) (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0)
    (ih : ∀ d < k, Major L d) (hi : i < k) :
    |flux n k z (i+1) - flux n k z i| ≤
      2 * term ((k:ℝ)/n) (depth k L i) * (n.choose k:ℝ) := by
  let r := depth k L i
  have hr : 0 < r := by unfold r depth; omega
  have hi' : r ≤ i+1 := by unfold r depth; omega
  have hk' : r ≤ k-i := by unfold r depth; omega
  have he : |flux n k z (i+1) - flux n k z i| ≤
      coeff r * (MX.F (i+1-r) (k-(i+1)) (n-r) z:ℝ) := by
    have hh := mixed_error (s:=k-(i+1)) (n:=n) hr (by omega) hi' hz
    rw [MX.E,Int.cast_sub,show k-(i+1)+1 = k-i by omega] at hh
    exact hh
  have hb := ih (k-r) (by omega) (n-r) z (shorten hn r) hz (i+1-r) (by omega)
  rw [show k-r-(i+1-r) = k-(i+1) by omega] at hb
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left _ (by positivity)).trans hn
  have hq := choose_shift (by omega : r ≤ k) hkn
  calc
    _ ≤ coeff r * (2 * ((n-r).choose (k-r):ℝ)) :=
      he.trans (mul_le_mul_of_nonneg_left hb (by unfold coeff; positivity))
    _ ≤ coeff r * (2 * (((k:ℝ)/n)^r * (n.choose k:ℝ))) := by
      have hp : 0 ≤ coeff r := by unfold coeff; positivity
      gcongr
    _ = _ := by unfold term r; ring

theorem interval_bound (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0)
    (ih : ∀ d < k, Major L d) (hab : a ≤ b) (hb : b ≤ k)
    {e : ℝ} (he : 0 ≤ e) (hed : ∀ i ∈ Ico a b, i = 0 ∨ i+1 = k → 3*((k:ℝ)/n) ≤ e) :
    |flux n k z b - flux n k z a| ≤
      (4 * e + 290 * ((k:ℝ)/n)^2) * (n.choose k:ℝ) := by
  have hi : ∀ i ∈ Ico a b, i < k := fun i h => (mem_Ico.mp h).2.trans_le hb
  have ht := total (by positivity : 0 ≤ (k:ℝ)/n) (ratio_small hk hl hn).1 hl hc he _ hi hed
  rw [← sum_Ico_sub (flux n k z) hab]
  calc
    _ ≤ ∑ i ∈ Ico a b, |flux n k z (i+1) - flux n k z i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ico a b, 2 * term ((k:ℝ)/n) (depth k L i) * (n.choose k:ℝ) :=
      sum_le_sum (fun i h => flux_step hl hn hz ih (hi i h))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [ht]

theorem mixed_bound (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ n) (hz : z % 3 ≠ 0)
    (ih : ∀ d < k, Major L d) (hi : i ≤ k) :
    |(MX.F i (k-i) n z:ℝ) - (n.choose k:ℝ)| ≤
      13 * ((k:ℝ)/n) * (n.choose k:ℝ) := by
  have hw := interval_bound hk hl hc hn hz ih (Nat.zero_le i) hi
    (by positivity : 0 ≤ 3*((k:ℝ)/n)) (fun _ _ _ => le_rfl)
  have he : flux n k z 0 = (n.choose k:ℝ) := by simp [flux,MX.F]
  rw [he] at hw
  apply hw.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hx : 0 ≤ (k:ℝ)/n := by positivity
  linarith only [hx,mul_le_mul_of_nonneg_right (ratio_small hk hl hn).2 hx]

theorem major (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2)) : Major L k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n z hn hz j hj
    by_cases hk : 0 < k
    · have hh := mixed_bound hk hl hc hn hz
        (fun d hd => ih d hd (hd.le.trans hc)) hj
      have hx := (ratio_small hk hl hn).2
      have hx' : 13 * ((k:ℝ)/n) ≤ 1 := by linarith
      have hd := mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α:=ℝ) (n.choose k))
      linarith only [hd,le_of_abs_le hh]
    · have hk0 : k = 0 := by omega
      have hj0 : j = 0 := by omega
      simp [hk0,hj0,MX.F]

end IEB
end
