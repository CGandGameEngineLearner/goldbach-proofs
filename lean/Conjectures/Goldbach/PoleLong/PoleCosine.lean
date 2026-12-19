import Conjectures.Goldbach.PoleLong.PoleCluster

/-! An elementary Dirichlet sum estimate for the even cosine modes,
uniform away from the two resonances a = ± b modulo π. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset

theorem abs_cos_gap (a b : ℝ) :
    |(|Real.cos a| - |Real.cos b|)| ≤ |Real.sin (a-b)| := by
  have hh : Real.cos a * Real.cos b * Real.cos (a-b) ≤ |Real.cos a| * |Real.cos b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have he : Real.sin (a-b)^2 = Real.cos a^2 + Real.cos b^2 -
      2 * Real.cos a * Real.cos b * Real.cos (a-b) := by
    rw [Real.sin_sub,Real.cos_sub]
    linear_combination Real.cos b^2 * Real.sin_sq_add_cos_sq a +
      Real.cos a^2 * Real.sin_sq_add_cos_sq b
  apply sq_le_sq.mp
  rw [sub_sq,sq_abs,sq_abs,he]
  linarith only [hh]

theorem telescope_cos (L : ℕ) (x : ℝ) :
    2 * Real.sin x * (∑ m ∈ range L, Real.cos (2*m*x)) =
      Real.sin ((2*L-1)*x) + Real.sin x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ,
      show (2*((L:ℝ)+1)-1)*x = 2*L*x+x by ring,
      show (2*(L:ℝ)-1)*x = 2*L*x-x by ring,Real.sin_add,Real.sin_sub]
    ring

theorem sum_cos_le (L : ℕ) {B x : ℝ} (hb : 0 ≤ B) (hx : 1 ≤ B * |Real.sin x|) :
    (∑ m ∈ range L, Real.cos (2*m*x)) ≤ B := by
  let y := ∑ m ∈ range L, Real.cos (2*m*x)
  have hh : |2 * Real.sin x * y| ≤ 2 := by
    rw [show 2*Real.sin x*y = _ from telescope_cos L x]
    refine (abs_add_le _ _).trans ?_
    linarith only [Real.abs_sin_le_one ((2*L-1)*x),Real.abs_sin_le_one x]
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have h : |Real.sin x| * |y| ≤ 1 := by linarith only [hh]
  apply (le_abs_self y).trans
  linarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg y),mul_le_mul_of_nonneg_left h hb]

def phase (v : ℕ → ℝ) (p : ℕ) := Real.arccos (v p)

def corr (v : ℕ → ℝ) (L p q : ℕ) := ∑ m ∈ range L,
  EvenKernel.wave m (phase v p) * EvenKernel.wave m (phase v q)

theorem corr_far {v : ℕ → ℝ} (L : ℕ) {p q : ℕ} (hp : |v p| ≤ 1) (hq : |v q| ≤ 1)
    {B : ℝ} (hb : 0 ≤ B) (hd : 1 ≤ B * distAbs v p q) :
    corr v L p q ≤ B := by
  have h₁ := abs_cos_gap (phase v p) (phase v q)
  have h₂ := abs_cos_gap (phase v p) (-phase v q)
  rw [Real.cos_neg,sub_neg_eq_add] at h₂
  have hc {i : ℕ} (hi : |v i| ≤ 1) : Real.cos (phase v i) = v i :=
    Real.cos_arccos (abs_le.mp hi).1 (abs_le.mp hi).2
  rw [hc hp,hc hq] at h₁ h₂
  have hs := sum_cos_le L hb (hd.trans (mul_le_mul_of_nonneg_left h₁ hb))
  have ht := sum_cos_le L hb (hd.trans (mul_le_mul_of_nonneg_left h₂ hb))
  have he : 2*corr v L p q = (∑ m ∈ range L, Real.cos (2*m*(phase v p-phase v q))) +
      ∑ m ∈ range L, Real.cos (2*m*(phase v p+phase v q)) := by
    rw [corr,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    unfold EvenKernel.wave
    push_cast
    rw [mul_sub,mul_add,Real.cos_sub,Real.cos_add]
    ring
  linarith only [hs,ht,he]

theorem corr_le (v : ℕ → ℝ) (L p q : ℕ) : corr v L p q ≤ L := by
  calc
    _ ≤ ∑ _m ∈ range L, (1:ℝ) := by
      refine sum_le_sum fun m _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Real.abs_cos_le_one _)
    _ = _ := by simp

end HeckeShadow.Pole
