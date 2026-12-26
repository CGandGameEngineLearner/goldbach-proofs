import Mathlib

/- Each jump in a family of floors with distinct integer denominators
can occur on a set whose diameter is controlled by the logarithmic shift. -/
noncomputable section
namespace Quarter
open Finset
open scoped Classical

variable {ι : Type*} {T : Finset ι} {m : ι → ℕ} {δ z F U : ℝ}

lemma card_span (hinj : Set.InjOn m (↑T : Set ι)) (hU : 0 ≤ U)
    (h : ∀ i ∈ T, ∀ j ∈ T, (m i:ℝ) - m j ≤ U) : (T.card:ℝ) ≤ 1+U := by
  rw [←card_image_iff.mpr hinj]
  set S := T.image m
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]; linarith
  set lo := S.min' hs
  set hi := S.max' hs
  have hle : lo ≤ hi := min'_le S _ (max'_mem S hs)
  have hsub : S ⊆ Icc lo hi := fun x hx => mem_Icc.mpr ⟨min'_le S _ hx,le_max' S _ hx⟩
  have hb : (hi:ℝ) - lo ≤ U := by
    obtain ⟨i,hi',hi''⟩ := mem_image.mp (show hi ∈ T.image m from max'_mem S hs)
    obtain ⟨j,hj',hj''⟩ := mem_image.mp (show lo ∈ T.image m from min'_mem S hs)
    rw [←hi'',←hj'']; exact h i hi' j hj'
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : S.card + lo ≤ hi+1 := by omega
  have hc'' : (S.card:ℝ) + lo ≤ hi+1 := by exact_mod_cast hc'
  linarith

def jumps (δ y : ℝ) := (⌊y⌋₊:ℝ) - ⌊y*Real.exp (-δ)⌋₊

lemma jumps_sum {y : ℝ} (hd : 0 ≤ δ) (hy : 0 ≤ y) (hf : y ≤ F) :
    jumps δ y = ∑ j ∈ Ioc 0 ⌊F⌋₊, if y*Real.exp (-δ) < j ∧ (j:ℝ) ≤ y then (1:ℝ) else 0 := by
  have hy' : y * Real.exp (-δ) ≤ y :=
    mul_le_of_le_one_right hy (Real.exp_le_one_iff.mpr (by linarith))
  have he : (Ioc 0 ⌊F⌋₊).filter (fun j : ℕ => y*Real.exp (-δ) < j ∧ (j:ℝ) ≤ y) =
      Ioc ⌊y*Real.exp (-δ)⌋₊ ⌊y⌋₊ := by
    ext j
    rw [mem_filter,mem_Ioc,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff hy,
      Nat.le_floor_iff (hy.trans hf)]
    refine ⟨fun h => h.2,fun h => ⟨⟨?_,h.2.trans hf⟩,h⟩⟩
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ y*Real.exp (-δ)) h.1
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hy')]
  rfl

lemma jump_span {j : ℕ} (hd : 0 ≤ δ) (hj : 0 < j) {m n : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hm' : m ≤ U)
    (h₁ : (j:ℝ) ≤ z / m) (h₂ : z / n * Real.exp (-δ) < j) : m - n ≤ δ*U := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rw [div_mul_eq_mul_div,div_lt_iff₀ hn] at h₂
  have hl : m * Real.exp (-δ) < n := by
    refine lt_of_mul_lt_mul_left ?_ hj'.le
    rw [←mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((le_div_iff₀ hm).mp h₁)
      (Real.exp_pos _).le) h₂
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ)) hm.le]

lemma jumps_total (hinj : Set.InjOn m (↑T : Set ι)) (hd : 0 ≤ δ) (hz : 0 ≤ z)
    (hU : 0 ≤ U) (hF : 0 ≤ F)
    (hm : ∀ i ∈ T, (0:ℝ) < m i ∧ (m i:ℝ) ≤ U ∧ z / (m i:ℝ) ≤ F) :
    (∑ i ∈ T, jumps δ (z / m i)) ≤ F * (1+δ*U) := by
  refine (sum_congr rfl fun i hi => jumps_sum hd (by positivity) (hm i hi).2.2).trans_le ?_
  rw [sum_comm]
  have hj (j : ℕ) (hj : j ∈ Ioc 0 ⌊F⌋₊) :
      (∑ i ∈ T, if z / m i * Real.exp (-δ) < j ∧ (j:ℝ) ≤ z / m i then (1:ℝ) else 0)
        ≤ 1+δ*U := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply card_span (hinj.mono (show ↑(T.filter _) ⊆ (↑T : Set ι) from filter_subset _ T)) (by positivity)
    intro i hi i' hi'
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hi',h₂⟩ := mem_filter.mp hi'
    exact jump_span hd (mem_Ioc.mp hj).1 (hm i hi).1 (hm i' hi').1 (hm i hi).2.1 h₁.2 h₂.1
  refine (sum_le_sum hj).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,tsub_zero]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hF) (by positivity)
end Quarter
