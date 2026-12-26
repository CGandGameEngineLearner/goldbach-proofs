import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Params
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Assembly1

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical

variable {E : Type} [Fintype E] {q : E → ℝ} {l m : ℕ}
variable {Q A B R t : ℝ}

lemma even_tail {f : (E → Bool) → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ht : 0 < t)
    (m : ℕ) (h : probE q (fun w => f w ^ (2*m)) ≤ R ^ (2*m)) :
    probE q (fun w => if t ≤ |f w| then 1 else 0) ≤ (R/t)^(2*m) := by
  have hp (w) : 0 ≤ f w ^ (2*m) := by rw [pow_mul]; positivity
  have hb := probE_markov hq hp (pow_pos ht (2*m))
  rw [div_pow]
  refine le_trans (probE_mono hq ?_) (hb.trans (div_le_div_of_nonneg_right h (by positivity)))
  intro w
  by_cases hw : t ≤ |f w|
  · have h' : t^(2*m) ≤ f w^(2*m) := by
      conv_rhs => rw [←Even.pow_abs (even_two_mul m)]
      exact pow_le_pow_left₀ ht.le hw _
    simp [hw,h']
  · simp [hw]; split <;> norm_num

lemma raw_moment (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hQ : ∑ e, q e ≤ Q) (hm : 1 ≤ m) (hl : 1 ≤ l) (hmQ : (m:ℝ)*l ≤ Q)
    (c : Finset E → ℝ) (hB : 0 ≤ B) (hc : ∀ J ∈ univ.powersetCard l, |c J| ≤ B) :
    probE q (fun w => (∑ J ∈ univ.powersetCard l, c J * ∏ e ∈ J, etaE q e w)^(2*m)) ≤
      B^(2*m) * (6 * Real.exp 1 * (Real.exp 1 * (m:ℝ))^2 * Q / ((m:ℝ)*l))^(m*l) := by
  refine (chaos_moment_bound hq l m hl hm c hB hc).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₀ : 0 ≤ ∑ e, q e := sum_nonneg fun e _ => (hq e).1
  refine le_trans (sum_le_sum ?_) ((chaos_sum_bound hl hm hmQ).trans_eq ?_)
  · intro i hi; gcongr
  · rw [div_pow,mul_pow _ Q,←pow_mul]

lemma tail_normalized (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hQ : ∑ e, q e ≤ Q) (hm : 1 ≤ m) (hl : 1 ≤ l) (hmQ : (m:ℝ)*l ≤ Q)
    {N : ℝ} (hn : 0 < N) (hB : 0 ≤ B) (ht : 0 < t)
    (ha : 6 * Real.exp 1 * (Real.exp 1 * (m:ℝ))^2 * Q / ((m:ℝ)*l) ≤ A^2 * N^((1:ℝ)/2))
    (c : Finset E → ℝ) (hc : ∀ J ∈ univ.powersetCard l, |c J| ≤ B * N^(-(l:ℝ)/4)) :
    probE q (fun w => if t ≤ |∑ J ∈ univ.powersetCard l, c J * ∏ e ∈ J, etaE q e w|
      then 1 else 0) ≤ (B*A^l/t)^(2*m) := by
  refine even_tail hq ht m ((raw_moment hq hQ hm hl hmQ c (by positivity) hc).trans ?_)
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hmQ
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha (m*l))
    (by positivity : 0 ≤ (B * N^(-(l:ℝ)/4))^(2*m))).trans_eq ?_
  have he : (N^(-(l:ℝ)/4))^(2*m) * (N^((1:ℝ)/2))^(m*l) = 1 := by
    rw [←Real.rpow_natCast _ (2*m),←Real.rpow_mul hn.le,←Real.rpow_natCast _ (m*l),
      ←Real.rpow_mul hn.le,←Real.rpow_add hn]
    push_cast
    ring_nf; exact Real.rpow_zero N
  have he' : (A^2)^(m*l) = (A^l)^(2*m) := by rw [←pow_mul,←pow_mul]; congr 1; ring
  rw [mul_pow B,mul_pow (A^2),mul_pow B,he']
  linear_combination B^(2*m) * (A^l)^(2*m) * he
end Quarter
