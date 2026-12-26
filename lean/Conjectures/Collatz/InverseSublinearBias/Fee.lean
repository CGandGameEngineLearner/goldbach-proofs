import Conjectures.Collatz.InverseSublinearBias.Lift
import Conjectures.Collatz.InverseSublinearBias.Hard

noncomputable section
open Finset
namespace SubBias

def fee (p : ℝ) (k n z : ℕ) (f : ℕ → ℂ) :=
  ∑ h ∈ range (n+1), wt p k h * ‖flow k h f z‖

variable {k n z r : ℕ} {p : ℝ}

lemma fee_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (f : ℕ → ℂ) :
    0 ≤ fee p k n z f :=
  sum_nonneg (fun _ _ => mul_nonneg (wt_nonneg hp hq ..) (norm_nonneg _))

lemma flow_congr {f g : ℕ → ℂ} (h : ∀ u, 0 < u → f u = g u)
    (k n : ℕ) (hz : 0 < z) : flow k n f z = flow k n g z := by
  induction n generalizing k z with
  | zero => cases k <;> simp [flow,h _ hz]
  | succ n ih =>
    cases k with
    | zero => simp [flow]
    | succ k =>
      rw [flow,flow,ih _ (by omega : 0 < 2*z)]
      unfold jump
      split
      next u => rw [ih _ (by omega : 0 < (2*z-1)/3)]
      · rfl

lemma fee_zero (p x : ℝ) (n z : ℕ) : fee p 0 n z (wave x) = 1 := by
  unfold fee
  rw [sum_eq_single_of_mem 0 (by simp),flow,ite_eq_left rfl,wave_norm]
  · simp [wt]
  · intro i _ hi
    rw [flow,ite_eq_right hi,norm_zero,mul_zero]

lemma fee_comb (hp : 0 ≤ p) (hq : p ≤ 1)
    (k n z r h : ℕ) (x : ℝ) (M : ℕ → ℂ) :
    fee p k n z (combWave r h x M) ≤
      ∑ i ∈ range (3^r), ‖M i * coeff r h (root r x i)‖ *
        fee p k n z (wave (2^h*root r x i)) := by
  unfold fee combWave
  simp_rw [mul_sum]
  rw [sum_comm (s:=range (3^r))]
  apply sum_le_sum
  intro j _
  rw [flow_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wt_nonneg hp hq _ _)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [flow_mul,norm_mul,mul_left_comm]

lemma wt_split (p : ℝ) (k r h i : ℕ) (hi : r ≤ i) (hj : k ≤ h-i) (hl : i ≤ h) :
    wt p (k+r) h = wt p r i * wt p k (h-i) := by
  unfold wt
  rw [mul_mul_mul_comm,← pow_add,← pow_add,add_comm r k,show i-r+(h-i-k) = h-(k+r) by omega]

lemma fee_conv (hp : 0 ≤ p) (hq : p ≤ 1) (k r n z : ℕ) (A : ℕ → ℕ → ℂ)
    (ha : ∀ i < r, ∀ u, A i u = 0) :
    (∑ h ∈ range (n+1), wt p (k+r) h *
      ‖∑ i ∈ range (h+1), flow k (h-i) (A i) z‖) ≤
      ∑ i ∈ range (n+1), wt p r i * fee p k n z (A i) := by
  let f := fun i j => wt p r i * (wt p k j * ‖flow k j (A i) z‖)
  have hf (i j : ℕ) : 0 ≤ f i j :=
    mul_nonneg (wt_nonneg hp hq ..) (mul_nonneg (wt_nonneg hp hq ..) (norm_nonneg _))
  have small (h i : ℕ) (hl : i ≤ h) : wt p (k+r) h * ‖flow k (h-i) (A i) z‖ ≤ f i (h-i) := by
    by_cases e : r ≤ i ∧ k ≤ h-i
    · rw [wt_split p k r h i e.1 e.2 hl,mul_assoc]
    have he : flow k (h-i) (A i) z = 0 := by
      rcases not_and_or.mp e with h1|h1
      · have ee : A i = fun u => 0 * A i u := funext fun u => by rw [ha _ (by omega),zero_mul]
        exact (congrArg (fun g => flow k (h-i) g z) ee).trans ((flow_mul ..).trans (zero_mul _))
      · exact flow_small (by omega) _ _
    rw [he,norm_zero,mul_zero]
    exact hf ..
  calc
    _ ≤ ∑ h ∈ range (n+1), ∑ i ∈ range (n+1), if i ≤ h then f i (h-i) else 0 := by
      apply sum_le_sum
      intro h hh
      have hn := mem_range.mp hh
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wt_nonneg hp hq ..)).trans ?_
      have ht : (range (n+1)).filter (fun i => i ≤ h) = range (h+1) := by
        ext i; simp; omega
      rw [← sum_filter,ht,mul_sum]
      exact sum_le_sum (fun i hi => small h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      have hn := mem_range.mp hi
      have ht : (range (n+1)).filter (fun h => i ≤ h) = Ico i (n+1) := by
        ext h; simp [and_comm]
      rw [← sum_filter,ht,sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      unfold fee
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) (fun j _ _ => hf ..)

lemma fee_split (hp : 0 ≤ p) (hq : p ≤ 1) (k r n z : ℕ) (f : ℕ → ℂ) :
    fee p (k+r) n z f ≤ ∑ i ∈ range (n+1), wt p r i * fee p k n z (flow r i f) := by
  unfold fee
  simp_rw [flow_comp k r]
  exact fee_conv hp hq k r n z (fun i => flow r i f) (fun _ hi _ => flow_small hi ..)

lemma mass_split (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (hz : 0 < z) (k n : ℕ) :
    mass p (k+r) n z ≤
      ∑ i ∈ range (n+1), wt p r i * fee p k n z (combWave r i 0 mask) := by
  have e (h : ℕ) : |d (k+r) h z| = ‖∑ i ∈ range (h+1), flow k (h-i) (delta r i) z‖ := by
    rw [← delta_comp hr,delta,Complex.norm_real,Real.norm_eq_abs]
  unfold mass
  simp_rw [e]
  refine (fee_conv hp hq k r n z (delta r) (fun _ hi _ => delta_small hi _)).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  have g (h : ℕ) : flow k h (delta r i) z = flow k h (combWave r i 0 mask) z :=
    flow_congr (fun _ hu => delta_wave hr hu i) k h hz
  simp only [fee,g]

end SubBias
