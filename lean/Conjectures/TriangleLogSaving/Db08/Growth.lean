import Conjectures.TriangleLogSaving.Db08.Defs

open Finset
namespace DBEnd

open Filter

private theorem slow (a : ℕ) :
    ∀ᶠ K in atTop, L K ^ a ≤ (base K : ℝ) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt a (show (1:ℝ) < 2 by norm_num)).mul_const (Real.log 8 ^ a)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) * Real.log 8 ^ a < 1 by simp))] with K hk
  change (K:ℝ)^a / 2^K * Real.log 8 ^ a < 1 at hk
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul, ← mul_pow] at hk
  simpa only [L,base,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using hk.le

private theorem small_err (w : ℕ) (hw : 2 ≤ w) : err w ≤ (w:ℝ)^32 := by
  have hp : 0 < (↑(w^8:ℕ):ℝ) := by
    have : 0 < w := by omega
    positivity
  have hr : 1+Real.log ↑(w^8:ℕ) ≤ (↑(w^8:ℕ):ℝ) := by linarith [Real.log_le_sub_one_of_pos hp]
  have h0 := Real.log_natCast_nonneg (w^8)
  calc
    _ ≤ ((↑(w^8:ℕ):ℝ) * (↑(w^8:ℕ):ℝ))^2 := by unfold err; gcongr
    _ = _ := by push_cast; ring

private theorem large (K : ℕ) (hk : 256 ≤ K) : 1 ≤ L K ∧ 2 ≤ W K ∧ L K ≤ 1536 * Real.log (W K) := by
  have he : L K = (K:ℝ) * (3 * Real.log 2) := by
    unfold L
    push_cast
    rw [Real.log_pow, show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have hf : Real.log (W K) = (↑(K/256:ℕ):ℝ) * Real.log 2 := by
    unfold W
    push_cast
    rw [Real.log_pow]
  rw [he,hf]
  refine ⟨?_,?_,?_⟩
  · have h1 : (256:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith [Real.log_two_gt_d9]
  · exact le_self_pow₀ (by decide) (show K/256 ≠ 0 by omega)
  · have h1 : (K:ℝ) ≤ 512 * (↑(K/256:ℕ):ℝ) := by exact_mod_cast (show K ≤ 512 * (K/256) by omega)
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg 2)]

theorem growth (A : ℕ) : ∃ k₀, ∀ K : ℕ, k₀ ≤ K → 256 ≤ K ∧ 1 ≤ L K ∧ 2 ≤ W K ∧
    L K ≤ 1536 * Real.log (W K) ∧ (width K A:ℝ) * L K^A ≤ 3 * base K ∧
    err (W K) * L K^2 ≤ width K A := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 (slow ((A+2)*2))
  refine ⟨max k 256, fun K hK => ?_⟩
  obtain ⟨h0,h1⟩ := max_le_iff.mp hK
  obtain ⟨hl,hw,hb⟩ := large K h1
  refine ⟨h1,hl,hw,hb,?_⟩
  have hl0 : 0 < L K := by linarith
  have hlt := hk K h0
  have hA : L K^A ≤ base K := (pow_le_pow_right₀ hl (show A ≤ (A+2)*2 by omega)).trans hlt
  constructor
  · unfold width
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (base K:ℝ) / L K ^ A by positivity)
    push_cast
    have ht := mul_le_mul_of_nonneg_right hceil.le (show 0 ≤ L K ^ A by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  · have hp : (W K:ℝ)^64 ≤ base K := by
      exact_mod_cast (show W K^64 ≤ base K by
        unfold W base
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega))
    have hx : (W K:ℝ)^32 * L K ^ (A+2) ≤ base K := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, ← pow_mul, ← pow_mul, sq (↑(base K):ℝ)]
      exact mul_le_mul hp hlt (by positivity) (by positivity)
    have he := (mul_le_mul_of_nonneg_right (small_err _ hw) (show 0 ≤ L K ^ (A+2) by positivity)).trans hx
    apply le_trans _ ((Nat.le_ceil ((base K:ℝ) / L K^A)).trans (show (↑⌈(base K:ℝ) / L K^A⌉₊:ℝ) ≤ width K A by unfold width; push_cast; linarith))
    rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm (L K^2), ← pow_add]
    exact he
end DBEnd
