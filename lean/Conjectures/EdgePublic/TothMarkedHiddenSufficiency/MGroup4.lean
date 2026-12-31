import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup2
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MarkColorPD
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup3

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}
variable {ι : Type} [Fintype ι]

lemma bucket_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : ι → Fin (m+1)) (j : Fin (m+1)) :
    bucket w c j ≤ ∑ i, w i :=
  sum_le_sum (fun i _ => by split <;> simp [hw])

lemma bucket_unit {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (c : ι → Fin (m+1)) (j : Fin (m+1)) : bucket w c j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => by split <;> simp [hw], (bucket_le hw c j).trans hw1⟩

lemma tail_sq (w : ι → ℝ) (c : ι → Fin (m+1)) :
    ∑ i, w (tailEq c i).val ^ 2 ≤ ∑ i, w i ^ 2 :=
  (tailSum c (fun i => w i ^ 2)).le.trans (bucket_le (fun i => sq_nonneg (w i)) c (Fin.last m))

lemma tail_ratio (w : ι → ℝ) (c : ι → Fin (m+1)) :
    bucket w c (Fin.last m) / Real.sqrt (N c : ℝ) ≤ Real.sqrt (∑ i, w i^2) := by
  rcases (N c).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact Real.sqrt_nonneg _
  have hp : 0 < (N c : ℝ) := Nat.cast_pos.mpr h
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), mul_comm, ← Real.sqrt_mul hp.le, ← tailSum c w]
  apply Real.le_sqrt_of_sq_le
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (N c) => (1:ℝ))
    (fun i => w (tailEq c i).val)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (tail_sq w c) hp.le)

lemma tail_empty (w : ι → ℝ) (c : ι → Fin (m+1)) (hz : N c = 0) :
    bucket w c (Fin.last m) = 0 := by
  have : IsEmpty (Fin (N c)) := by rw [hz]; infer_instance
  rw [← tailSum c w, sum_of_isEmpty]

lemma dev_ge (k : ℕ) (ρ : Equiv.Perm (Fin k)) (v : Fin k → ℝ) : 0 ≤ dev k ρ v := by
  unfold dev
  split
  next h =>
    refine le_trans ?_ (le_sup' _ (mem_univ (⟨0,h⟩ : Fin k)))
    exact abs_nonneg _
  exact le_rfl

lemma dev_estimate (w : ι → ℝ) (c : ι → Fin (m+1)) :
    unifK (N c) (fun ρ => dev (N c) ρ (fun a => w (tailEq c a).val)) ≤
      Real.sqrt (∑ i, w i ^ 2) := by
  by_cases h : 1 ≤ N c
  · simp only [dev, dite_eq_left h]
    exact (unifK_max_cycle_dev_le h _).trans (Real.sqrt_le_sqrt (tail_sq w c))
  simp only [dev, dite_eq_right h, unifK_const]
  exact Real.sqrt_nonneg _

lemma unif_diff {k : ℕ} {X Y E : Equiv.Perm (Fin k) → ℝ}
    (h : ∀ ρ, |X ρ - Y ρ| ≤ E ρ) : |unifK k X - unifK k Y| ≤ unifK k E := by
  rw [← unifK_sub]
  refine le_trans (b := unifK k (fun π => |X π - Y π|)) ?_ (unifK_mono h)
  unfold unifK
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(k.factorial:ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)

lemma finiteCompare {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    {ε L : ℝ} (hL : 0 ≤ L) (hm : ModTest f ε L)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (c : ι → Fin (m+1)) (x : Equiv.Perm (Fin (N c)) → Fin m → ℝ)
    (y : Equiv.Perm (Fin (N c)) → ℕ → ℝ)
    (hx : ∀ ρ i, x ρ i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ ρ j, y ρ j ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ ρ i, |x ρ i - bucket w c i.castSucc| ≤ B)
    (hr : ∀ ρ j, |y ρ j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
      R + dev (N c) ρ (fun a => w (tailEq c a).val)) :
    |unifK (N c) (fun ρ => f (x ρ) (y ρ)) -
     unifK (N c) (fun ρ => f (fun i => bucket w c i.castSucc)
       (fun j => bucket w c (Fin.last m) * ranksK (N c) ρ j))| ≤
    ε + L * ((B + R) + Real.sqrt (∑ i, w i ^ 2)) := by
  let v (ρ : Equiv.Perm (Fin (N c))) := dev (N c) ρ (fun a => w (tailEq c a).val)
  refine le_trans (b := unifK (N c) (fun ρ => ε + L*((B + R)+v ρ))) (unif_diff ?_) ?_
  · intro ρ
    have hv : 0 ≤ v ρ := dev_ge _ _ _
    exact hm _ _ _ _ (hx ρ) (fun i => bucket_unit hw hw1 c i.castSucc)
      (hy ρ) (fun j => mul_mem_unit (bucket_unit hw hw1 c _) (rank_unit _ ρ j))
      _ (by positivity) (fun i => (hg ρ i).trans (by linarith))
      (fun j => (hr ρ j).trans (show R + v ρ ≤ _ by linarith))
  rw [unifK_add, unifK_const, unifK_smul, unifK_add, unifK_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (dev_estimate w c)) hL)

end
end Mark783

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

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open SymRankBasics SegmentSwapRanks Finset MeasureTheory
open scoped Classical
noncomputable section
variable {m : ℕ}

lemma prob_abs {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {h : W → ℝ} {C : ℝ} (hb : ∀ r, |h r| ≤ C) :
    |∫ r, h r ∂κ| ≤ C := by
  have ht : ∀ᵐ r ∂κ, ‖h r‖ ≤ C := ae_of_all _ fun r => (Real.norm_eq_abs _).trans_le (hb r)
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const ht

lemma int_ideal {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → ℕ → ℝ} (hP : Measurable P) (η : ℝ)
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ 1) :
    Integrable (fun r => ∫ θ, f (fun i => η * q r i.castSucc)
      (fun j => η * q r (Fin.last m) * P θ j) ∂ν) κ := by
  have h1 (i) : Measurable (fun p : W × Θ => η*q p.1 i) :=
    measurable_const.mul ((measurable_pi_apply i).comp (hq.comp measurable_fst))
  have h2 (i) : Measurable (fun p : W × Θ => P p.2 i) :=
    (measurable_pi_apply i).comp (hP.comp measurable_snd)
  have h3 : Measurable (fun p : W × Θ => f (fun i => η*q p.1 i.castSucc)
      (fun j => η*q p.1 (Fin.last m) * P p.2 j)) :=
    hf.measurable.comp ((measurable_pi_iff.mpr fun i : Fin m => h1 i.castSucc).prodMk
      (measurable_pi_iff.mpr fun j => (h1 (Fin.last m)).mul (h2 j)))
  refine Integrable.of_bound (h3.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
    1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact prob_abs fun θ => hb _ _

set_option maxHeartbeats 600000 in
theorem colorEstimate {ι : Type} [Fintype ι]
    {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} (hq : Measurable q)
    (hs : ∀ w, (∀ i, 0 ≤ q w i) ∧ ∑ i, q w i = 1)
    (hM : ∀ k : Fin (m+1) → ℕ, (∫ w, ∏ i, (q w i)^(k i) ∂κ) =
      (m.factorial:ℝ)*(∏ i, ((k i).factorial:ℝ))/((m+∑ i, k i).factorial:ℝ))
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
    {ε L : ℝ} (_hε : 0 ≤ ε) (hL : 0 ≤ L) (hm : ModTest f ε L)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (x : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → Fin m → ℝ)
    (y : ∀ c : ι → Fin (m+1), BOrd c → Equiv.Perm (Fin (N c)) → ℕ → ℝ)
    (hx : ∀ c o ρ i, x c o ρ i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ c o ρ j, y c o ρ j ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ c o ρ i, |x c o ρ i - bucket w c i.castSucc| ≤ B)
    (hr : ∀ c o ρ j, |y c o ρ j - bucket w c (Fin.last m) * ranksK (N c) ρ j| ≤
      R + dev (N c) ρ (fun a => w (tailEq c a).val)) :
    |(1 / ((m+Fintype.card ι).factorial:ℝ)) *
       (∑ c : ι → Fin (m+1), ∑ o : BOrd c, ∑ ρ : Equiv.Perm (Fin (N c)), f (x c o ρ) (y c o ρ))
      - (∫ r, ∫ θ, f (fun i => η*q r i.castSucc)
          (fun j => η*q r (Fin.last m)*P θ j) ∂ν ∂κ) / (m.factorial:ℝ)|
    ≤ 2*ε + L * (B + R + |(∑ i, w i) - η| + ((m:ℝ)+10)*Real.sqrt (∑ i, w i ^ 2)) := by
  let Z := fun c o ρ => f (x c o ρ) (y c o ρ)
  have hi : Integrable (fun r => ∑ c, pw (q r) c * orderAvg Z c) κ :=
    integrable_finsetSum _ fun c _ => (int_pw hq hs c).mul_const _
  have hm1 : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [colorReweight hq hs hM Z, ← sub_div, ← integral_sub hi (int_ideal hq hP η hf hb),
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (m.factorial:ℝ))]
  refine (div_le_self (abs_nonneg _) hm1).trans ?_
  exact prob_abs fun r => pointCompare (hs r).1 (hs r).2 hU hP hu hlaw hp hη ht
    hf hb hL hm w hw hw1 hB hR x y hx hy hg hr

end
end Mark783
