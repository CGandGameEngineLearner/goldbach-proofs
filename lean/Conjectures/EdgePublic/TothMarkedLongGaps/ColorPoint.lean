import Conjectures.EdgePublic.TothMarkedLongGaps.ColorTail
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
variable {ι : Type} [Fintype ι]

lemma order_deviation (Z : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℝ)
    (c : ι → Fin (m+1)) {I C : ℝ} (h : ∀ o, |unifK (N c) (Z c o) - I| ≤ C) :
    |orderAvg Z c - I| ≤ C := by
  have hz := pos_ordin c
  let a : ℝ := 1 / (Fintype.card (BOrd c):ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have he (x : ℝ) : a * (∑ _o : BOrd c, x) = x := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold a
    field_simp
  have hsub : orderAvg Z c - I = a * ∑ o : BOrd c, (unifK (N c) (Z c o) - I) := by
    rw [sum_sub_distrib, mul_sub, he]
    rfl
  rw [hsub, abs_mul, abs_of_nonneg ha]
  refine le_trans ?_ (he C).le
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun o _ => h o)) ha

lemma pw_deviation {q : Fin (m+1) → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (w : ι → ℝ) (Z : (ι → Fin (m+1)) → ℝ) (I C L : ℝ) (hL : 0 ≤ L)
    (h : ∀ c, |Z c - I| ≤ C + L * spread q w c) :
    |(∑ c, pw q c * Z c) - I| ≤ C + L * (((m:ℝ)+1) * Real.sqrt (∑ i, w i^2)) := by
  calc
    _ = |∑ c, pw q c * (Z c - I)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, pw_sum ι hs, one_mul]
    _ ≤ ∑ c, (pw q c * C + L * (pw q c * spread q w c)) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun c _ => ?_)
      rw [abs_mul, abs_of_nonneg (pw_nonneg hq c)]
      exact (mul_le_mul_of_nonneg_left (h c) (pw_nonneg hq c)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, pw_sum ι hs, one_mul, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (spread_le hq hs w) hL)

set_option maxHeartbeats 600000 in
lemma pointCompare {q : Fin (m+1) → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {η : ℝ} (hη : 0 ≤ η) (ht : η ≤ 1)
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1)
    {ε L : ℝ} (hL : 0 ≤ L) (hm : ModTest f ε L)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (x : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → Fin m → ℝ)
    (y : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℕ → ℝ)
    (hx : ∀ c o ρ i, x c o ρ i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ c o ρ j, y c o ρ j ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ c o ρ i, |x c o ρ i - bucket w c i.castSucc| ≤ B)
    (hr : ∀ c o ρ j, |y c o ρ j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
      R + dev (N c) ρ (fun a => w (tailEq c a).val)) :
    |(∑ c, pw q c * orderAvg (fun c o ρ => f (x c o ρ) (y c o ρ)) c) -
      (∫ θ, f (fun i => η * q i.castSucc) (fun j => η * q (Fin.last m) * P θ j) ∂ν)| ≤
       2*ε + L * (B + R + |(∑ i, w i) - η| + ((m:ℝ)+10)*Real.sqrt (∑ i, w i ^ 2)) := by
  let s := Real.sqrt (∑ i, w i ^ 2)
  let a := |(∑ i, w i) - η|
  let C := 2*ε + L*(B + R + a + 9*s)
  let Z := fun c o ρ => f (x c o ρ) (y c o ρ)
  let I := ∫ θ, f (fun i => η * q i.castSucc) (fun j => η * q (Fin.last m) * P θ j) ∂ν
  have hq' (j) : η*q j ∈ Set.Icc (0:ℝ) 1 :=
    mul_mem_unit ⟨hη,ht⟩ (q_mem hq hs j)
  refine (pw_deviation hq hs w (orderAvg Z) I C L hL ?_).trans_eq (by unfold C s a; ring)
  intro c
  refine order_deviation Z c fun o => ?_
  have hf' := finiteCompare hL hm w hw hw1 hB hR c (x c o) (y c o)
    (hx c o) (hy c o) (hg c o) (hr c o)
  have hp' := pdCompare hU hP hu hlaw hp hf hb hL hm
    (fun i => bucket_unit hw hw1 c i.castSucc) (fun i => hq' i.castSucc)
    (bucket_unit hw hw1 c (Fin.last m)) (hq' (Fin.last m))
    (fun i => bucket_error hq hs w η c i.castSucc)
    (bucket_error hq hs w η c (Fin.last m)) (tail_empty w c)
  refine (abs_sub_le _ _ _).trans ((add_le_add hf' hp').trans ?_)
  have hsc := mul_le_mul_of_nonneg_left (tail_ratio w c) hL
  unfold C s a
  simp only [div_eq_mul_inv] at hsc ⊢
  linarith

end
end Mark783
