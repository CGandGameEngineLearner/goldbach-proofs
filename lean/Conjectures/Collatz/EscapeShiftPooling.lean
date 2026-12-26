import Mathlib

open Finset

namespace PoolEstimate

private lemma weighted {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ s, w i * f i) ^ p ≤ (∑ i ∈ s, w i) ^ (p-1) * ∑ i ∈ s, w i * f i ^ p := by
  have hn := sum_nonneg hw
  rcases hn.eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg hw).mp h.symm
    have hh : (∑ i ∈ s, w i * f i) = 0 := sum_eq_zero fun i hi => by rw [hz i hi,zero_mul]
    rw [hh,zero_pow hp.ne']
    exact mul_nonneg (pow_nonneg hn _) (sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (pow_nonneg (hf i hi) _))
  have e := Real.pow_arith_mean_le_arith_mean_pow s
    (fun i => w i / (∑ j ∈ s, w j)) f (fun i hi => div_nonneg (hw i hi) hn)
    (by rw [← sum_div, div_self h.ne']) hf p
  simp only [div_mul_eq_mul_div, ← sum_div, div_pow] at e
  rw [div_le_iff₀ (pow_pos h _)] at e
  refine e.trans_eq ?_
  conv_lhs => rhs; rw [show p = (p - 1) + 1 by omega, pow_succ]
  field_simp

private lemma paired {ι : Type*} (s : Finset ι) (g f : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ s, g i * f i ^ p) ^ (p+1) ≤
      (∑ i ∈ s, f i ^ (p+1)) ^ p * ∑ i ∈ s, g i ^ (p+1) := by
  have h := weighted s (fun i => f i ^ (p+1)) (fun i => g i / f i)
    (fun i hi => pow_nonneg (hf i hi) _) (fun i hi => div_nonneg (hg i hi) (hf i hi))
    (p := p+1) (by omega)
  rw [Nat.add_sub_cancel] at h
  have he : (∑ i ∈ s, g i * f i ^ p) = ∑ i ∈ s, f i ^ (p+1) * (g i / f i) := by
    apply sum_congr rfl
    intro i hi
    by_cases hz : f i = 0
    · simp [hz, zero_pow hp.ne']
    rw [pow_succ]
    field_simp
  rw [he]
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_)
    (pow_nonneg (sum_nonneg fun i hi => pow_nonneg (hf i hi) _) _))
  intro i hi
  by_cases hz : f i = 0
  · simpa [hz] using pow_nonneg (hg i hi) (p+1)
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hz)]

private lemma together {ι : Type*} (s : Finset ι) (g f : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ s, g i * f i) ^ (p * (p+1)) ≤
      (∑ i ∈ s, g i) ^ (p^2-1) * (∑ i ∈ s, g i ^ (p+1)) * (∑ i ∈ s, f i ^ (p+1)) ^ p := by
  rw [pow_mul]
  have h := pow_le_pow_left₀ (pow_nonneg
    (sum_nonneg fun i hi => mul_nonneg (hg i hi) (hf i hi)) p)
    (weighted s g f hg hf hp) (p+1)
  have he : (p-1) * (p+1) = p^2-1 := by
    rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one, sq]
    omega
  rw [mul_pow, ← pow_mul _ (p-1), he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (paired s g f hg hf hp)
    (pow_nonneg (sum_nonneg hg) _)).trans_eq (by ring))

private lemma arrive {ι : Type*} [AddGroup ι] [Fintype ι] (U : Finset ι) (h : ι → ι → ℝ) :
    (∑ y, ∑ u ∈ U, h u (y-u)) = ∑ z, ∑ u ∈ U, h u z := by
  rw [sum_comm,sum_comm (s := univ)]
  apply sum_congr rfl
  intro u _
  simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-u)) (h u)

end PoolEstimate

open PoolEstimate

theorem Conjectures.Collatz.EscapeShiftPooling : (by
  classical
  exact (∀ d p : ℕ, 2 ≤ p → ∀ (U : Finset (ZMod (d + 1))) (f : ZMod (d + 1) → ℝ) (h : ZMod (d + 1) → ZMod (d + 1) → ℝ), (∀ z, 0 ≤ f z) → (∀ u ∈ U, ∀ z, 0 ≤ h u z ∧ h u z ≤ f z) → let H : ZMod (d + 1) → ℝ := fun z => ∑ u ∈ U, h u z; let M : ℝ := ∑ z, H z; let A : ℝ := ∑ z, H z * (f z) ^ p; let S : ℝ := ∑ z, (f z) ^ (p + 1); let E : ℝ := ∑ u ∈ U, ∑ z, h u z * f (z + u); E ^ (p * (p + 1)) ≤ M ^ (p ^ 2 - 1) * (U.card : ℝ) ^ p * A * S ^ p)) := by
  classical
  intro d p hp U f h hf hh H M A S E
  let g : ZMod (d+1) → ℝ := fun y => ∑ u ∈ U, h u (y-u)
  have hg (y) : 0 ≤ g y := sum_nonneg fun u hu => (hh u hu _).1
  have hM : ∑ y, g y = M := arrive U h
  have hE : E = ∑ y, g y * f y := by
    unfold E g
    simp only [sum_mul]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro u _
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun z => ?_
    simp
  have hA : (∑ y, g y ^ (p+1)) ≤ (U.card : ℝ) ^ p * A := by
    calc
      _ ≤ ∑ y, (U.card : ℝ) ^ p * ∑ u ∈ U, h u (y-u) ^ (p+1) := by
        apply sum_le_sum
        intro y _
        simpa [g] using weighted U (fun _ => 1) (fun u => h u (y-u))
          (fun _ _ => zero_le_one) (fun u hu => (hh u hu _).1) (p := p+1) (by omega)
      _ = (U.card : ℝ) ^ p * ∑ z, ∑ u ∈ U, h u z ^ (p+1) := by
        rw [← mul_sum, arrive U (fun u z => h u z ^ (p+1))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold A H
        simp only [sum_mul]
        apply sum_le_sum
        intro z _
        apply sum_le_sum
        intro u hu
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hh u hu z).1 (hh u hu z).2 _)
          (hh u hu z).1
  rw [hE, ← hM]
  refine (together univ g f (fun y _ => hg y) (fun y _ => hf y) (p := p) (by omega)).trans ?_
  have hS : 0 ≤ S := sum_nonneg fun z _ => pow_nonneg (hf z) _
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hA (pow_nonneg (sum_nonneg fun y _ => hg y) _)
