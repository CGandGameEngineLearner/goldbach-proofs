import Conjectures.TriangleLogSaving.Dc04.Grid
import Conjectures.TriangleLogSaving.Dc04.Block
import Conjectures.TriangleLogSaving.Dc04.Typical

open Finset Filter
open scoped Classical
noncomputable section
namespace DR

private theorem gridMark {T M P B : ℕ} (h : Okay T M P B) (f : ℕ → ℕ → ℝ)
    (hs : (∑ n ∈ range M, ∑ p ∈ range P, (f n p)^2) * (T:ℝ)^72 ≤
      (M:ℝ)*P*(B:ℝ)^2) :
    (((range M).filter (fun n => (P:ℝ)*B < (∑ p ∈ range P, |f n p|) * (T:ℝ)^9)).card:ℝ)
      * (T:ℝ)^54 ≤ M := by
  let S := (range M).filter (fun n => (P:ℝ)*B < (∑ p ∈ range P, |f n p|) * (T:ℝ)^9)
  have hp := h.2.1.xpos
  have hb := h.2.2.1.xpos
  have hh (n : ℕ) (hn : n ∈ S) : ((P:ℝ)*B)^2 ≤
      (P:ℝ)*(∑ p ∈ range P, (f n p)^2) * (T:ℝ)^18 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := range P) (f := fun p => |f n p|)
    simp only [card_range, sq_abs] at hc
    apply (pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le 2).trans
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hc := sum_le_sum hh
  rw [sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum] at hc
  have he : (∑ n ∈ S, ∑ p ∈ range P, (f n p)^2) ≤
      ∑ n ∈ range M, ∑ p ∈ range P, (f n p)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ (show 0 < ((P:ℝ)*B)^2 by positivity)
  calc
    _ = (S.card:ℝ)*((P:ℝ)*B)^2 * (T:ℝ)^54 := by rw [mul_right_comm]
    _ ≤ (P:ℝ)*(∑ n ∈ S, ∑ p ∈ range P, (f n p)^2) * (T:ℝ)^18 * (T:ℝ)^54 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (P:ℝ)*((∑ n ∈ S, ∑ p ∈ range P, (f n p)^2) * (T:ℝ)^72) := by
      rw [mul_assoc _ ((T:ℝ)^18), ← pow_add, mul_assoc]
    _ ≤ (P:ℝ)*((∑ n ∈ range M, ∑ p ∈ range P, (f n p)^2) * (T:ℝ)^72) := by gcongr
    _ ≤ (P:ℝ)*((M:ℝ)*P*(B:ℝ)^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

private theorem unionEst (s : Finset ℕ) (F : ℕ → Finset ℕ) {t y : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, ((F i).card:ℝ)*t ≤ y) :
    ((s.biUnion F).card:ℝ)*t ≤ (s.card:ℝ)*y := by
  have hc : ((s.biUnion F).card:ℝ) ≤ ∑ i ∈ s, ((F i).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_right hc ht).trans
  rw [sum_mul]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hf

private theorem gridBudget {t y a c : ℝ} (ht : 1024 ≤ t) (hy : 0 ≤ y)
    (ha : a*t^10 ≤ y) (hc : c*t^54 ≤ (2*t+1)*((t^14+1)*(128*y))) :
    (a+c)*t^4 ≤ y := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hs : (2*t+1)*((t^14+1)*(128*y)) ≤ 768*t^15*y := by
    calc
      _ ≤ (3*t)*((2*t^14)*(128*y)) := by
        gcongr
        · linarith
        · linarith [show 1 ≤ t^14 from one_le_pow₀ ht1]
      _ = _ := by ring
  have he : t^44 + 768*t^15 ≤ t^50 := by
    have hpow : t^15 ≤ t^44 := pow_le_pow_right₀ ht1 (by decide)
    calc
      _ ≤ 769*t^44 := by linarith
      _ ≤ t^6*t^44 := mul_le_mul_of_nonneg_right
        ((show 769 ≤ t by linarith).trans (le_self_pow₀ ht1 (by decide))) (by positivity)
      _ = _ := by rw [← pow_add]
  apply le_of_mul_le_mul_right _ (show 0 < t^50 by positivity)
  calc
    _ = a*t^10*t^44 + c*t^54 := by ring
    _ ≤ y*t^44 + 768*t^15*y := add_le_add
      (mul_le_mul_of_nonneg_right ha (by positivity)) (hc.trans hs)
    _ = y*(t^44 + 768*t^15) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hy

theorem settled : ∀ᶠ T : ℕ in atTop, ∀ Y : ℕ, World T Y →
   (((pop Y).filter (fun n => ¬calm T Y n)).card:ℝ) * (T:ℝ)^4 ≤ Y := by
  filter_upwards [typical, uniformAP] with T ht hap Y h
  let M := 128*Y
  let D := (range (2*T+1)).filter fun d => Okay T M (PB Y d) (BB d)
  let I := fun d => (range (T^14+1)).filter fun i => cut T (BB d) i ≤ BB d
  let F := fun d i => (range M).filter fun n =>
    (PB Y d:ℝ)*BB d < (∑ p ∈ range (PB Y d), |conv M (T^400) p 0 (cut T (BB d) i) n|) * (T:ℝ)^9
  let G := fun d => (I d).biUnion (F d)
  let A := (pop Y).filter fun n => ¬mild T n
  have sub : ((pop Y).filter fun n => ¬calm T Y n) ⊆ A ∪ D.biUnion G := by
    intro n hn
    obtain ⟨hp, hc⟩ := mem_filter.mp hn
    apply mem_union.mpr
    by_cases hm : mild T n
    · right
      by_contra he
      apply hc
      refine ⟨hm, fun d hd ho i hi hu => ?_⟩
      by_contra! hbad
      apply he
      refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_range.mpr (by omega), ho⟩, ?_⟩
      refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hu⟩, ?_⟩
      have hn' := (mem_Ico.mp (mem_filter.mp hp).1).2
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold M; omega), hbad⟩
    · exact Or.inl (mem_filter.mpr ⟨hp,hm⟩)
  have hG (d : ℕ) (hd : d ∈ D) : ((G d).card:ℝ)*(T:ℝ)^54 ≤ ((T:ℝ)^14+1)*M := by
    have ho := (mem_filter.mp hd).2
    have hi : ((I d).card:ℝ) ≤ (T:ℝ)^14+1 := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range (T^14+1))
    apply le_trans _ (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg M))
    apply unionEst _ _ (by positivity)
    intro i hi
    exact gridMark ho (fun n p => conv M (T^400) p 0 (cut T (BB d) i) n)
      (block_sq ho (hap M ho.1) 0 _ (mem_filter.mp hi).2)
  have hD : (D.card:ℝ) ≤ 2*(T:ℝ)+1 := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range (2*T+1))
  have hc := (unionEst D G (by positivity) hG).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))
  unfold M at hc
  push_cast at hc
  have hsub : (((pop Y).filter (fun n => ¬calm T Y n)).card:ℝ) ≤
      (A.card:ℝ) + ((D.biUnion G).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  exact (mul_le_mul_of_nonneg_right hsub (by positivity)).trans
    (gridBudget (by exact_mod_cast h.big) (by positivity) (ht Y h) hc)

end DR
