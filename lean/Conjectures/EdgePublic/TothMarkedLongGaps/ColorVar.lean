import Conjectures.EdgePublic.TothMarkedLongGaps.Bucket
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorBase
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
variable {ι : Type} [Fintype ι] {q : Fin (m+1) → ℝ}

lemma pw_sum (ι : Type) [Fintype ι] (hs : ∑ i, q i = 1) :
    ∑ c : ι → Fin (m+1), pw q c = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun (_ : ι) i => q i)]
  simp [hs]

lemma pw_nonneg (hq : ∀ i, 0 ≤ q i) (c : ι → Fin (m+1)) : 0 ≤ pw q c :=
  prod_nonneg (fun _ _ => hq _)

lemma q_mem (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (i : Fin (m+1)) :
    q i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hq _, (single_le_sum (fun j _ => hq j) (mem_univ i)).trans_eq hs⟩

lemma pw_le (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (c : ι → Fin (m+1)) :
    pw q c ≤ 1 :=
  (single_le_sum (fun c _ => pw_nonneg hq c) (mem_univ c)).trans_eq (pw_sum ι hs)

private lemma color_cross (hs : ∑ i, q i = 1)
    (h : Fin (m+1) → ℝ) (hc : ∑ i, q i * h i = 0)
    (i k : ι) :
    ∑ c : ι → Fin (m+1), pw q c * (h (c i) * h (c k)) =
      if i = k then (∑ v, q v * (h v)^2) else 0 := by
  let F (u : ι) (v : Fin (m+1)) := q v * ((if u = i then h v else 1) *
    (if u = k then h v else 1))
  have he : ∑ c : ι → Fin (m+1), pw q c * (h (c i) * h (c k)) =
      ∏ u, ∑ v, F u v := by
    rw [Fintype.prod_sum F]
    refine sum_congr rfl fun c _ => ?_
    simp only [F, prod_mul_distrib, pw]
    rw [prod_ite_eq' univ i (fun u => h (c u)), prod_ite_eq' univ k (fun u => h (c u))]
    simp
  rw [he]
  split
  next hik =>
    subst k
    rw [prod_eq_single i]
    · simp [F, pow_two]
    · intro u _ hu
      simp [F, hu, hs]
    · simp
  next hik =>
    exact prod_eq_zero (mem_univ i) (by simp [F, hik, hc])

private lemma color_second (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (h : Fin (m+1) → ℝ) (hc : ∑ i, q i * h i = 0) (hb : ∀ i, |h i| ≤ 1)
    (w : ι → ℝ) :
    ∑ c : ι → Fin (m+1), pw q c * (∑ i, w i * h (c i))^2 ≤ ∑ i, w i ^ 2 := by
  have hv : ∑ v, q v * (h v)^2 ≤ 1 := by
    refine le_trans (b := ∑ v, q v) (sum_le_sum fun v _ => ?_) hs.le
    exact mul_le_of_le_one_right (hq v) (by simpa using
      (pow_le_pow_left₀ (abs_nonneg _) (hb v) 2))
  simp_rw [sq (∑ i, _), sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ k, (w i * w k) * (if i = k then ∑ v, q v * (h v)^2 else 0) := by
      refine sum_congr rfl fun k _ => ?_
      rw [← color_cross hs h hc i k, mul_sum]
      exact sum_congr rfl (fun c _ => by ring)
    _ ≤ _ := by
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sq]
      exact mul_le_of_le_one_right (sq_nonneg _) hv

lemma color_variance (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (w : ι → ℝ) (j : Fin (m+1)) :
    ∑ c : ι → Fin (m+1), pw q c * |bucket w c j - q j * ∑ i, w i| ≤
      Real.sqrt (∑ i, w i ^ 2) := by
  let h := fun v : Fin (m+1) => (if v = j then (1:ℝ) else 0) - q j
  have hc : ∑ i, q i * h i = 0 := by
    simp [h, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, hs]
  have hb (v : Fin (m+1)) : |h v| ≤ 1 := by
    obtain ⟨hp, h1⟩ := q_mem hq hs j
    unfold h
    split <;> rw [abs_le] <;> constructor <;> linarith
  let Z (c : ι → Fin (m+1)) := ∑ i, w i * h (c i)
  have he (c : ι → Fin (m+1)) : bucket w c j - q j * ∑ i, w i = Z c := by
    simp [Z, h, bucket, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, mul_comm (q j)]
  simp_rw [he]
  apply Real.le_sqrt_of_sq_le
  have h1 (c : ι → Fin (m+1)) : Real.sqrt (pw q c) * (Real.sqrt (pw q c) * |Z c|) =
      pw q c * |Z c| := by rw [← mul_assoc, Real.mul_self_sqrt (pw_nonneg hq c)]
  have h2 (c : ι → Fin (m+1)) : Real.sqrt (pw q c) ^ 2 = pw q c :=
    Real.sq_sqrt (pw_nonneg hq c)
  have H := sum_mul_sq_le_sq_mul_sq univ (fun c => Real.sqrt (pw q c))
    (fun c => Real.sqrt (pw q c) * |Z c|)
  simp only [h1, mul_pow, h2, sq_abs, pw_sum ι hs, one_mul] at H
  exact H.trans (color_second hq hs h hc hb w)

def spread (q : Fin (m+1) → ℝ) (w : ι → ℝ) (c : ι → Fin (m+1)) : ℝ :=
  ∑ j, |bucket w c j - q j * ∑ i, w i|

lemma spread_le (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (w : ι → ℝ) :
    ∑ c : ι → Fin (m+1), pw q c * spread q w c ≤
      ((m:ℝ)+1) * Real.sqrt (∑ i, w i ^ 2) := by
  simp only [spread, mul_sum _ _ (pw q _)]
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun j _ => color_variance hq hs w j)) ?_
  simp

lemma bucket_error (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (w : ι → ℝ) (η : ℝ) (c : ι → Fin (m+1)) (j : Fin (m+1)) :
    |bucket w c j - η * q j| ≤ spread q w c + |(∑ i, w i)-η| := by
  have he := abs_sub_le (bucket w c j) (q j * ∑ i, w i) (η * q j)
  refine he.trans (add_le_add ?_ ?_)
  · exact single_le_sum (f := fun l => |bucket w c l - q l * ∑ i, w i|)
      (fun _ _ => abs_nonneg _) (mem_univ j)
  · rw [mul_comm η, ← mul_sub, abs_mul, abs_of_nonneg (hq j)]
    exact mul_le_of_le_one_left (abs_nonneg _) (q_mem hq hs j).2

end
end Mark783
