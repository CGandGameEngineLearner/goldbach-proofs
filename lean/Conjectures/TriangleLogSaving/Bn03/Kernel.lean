import Conjectures.TriangleLogSaving.Bn03.KernelError

/-! Detection by a bounded number of averaged translates.

Off the centre the two kernels are nonnegative. Thus only a negative
coefficient could cancel the term being detected. Those coefficients
occur only at prime powers. The sieve uses a zero on each occupied
residue, and sinc provides the zero on the residue of n itself. -/

noncomputable section
namespace WindowBN
open VariationBI
namespace Detect

open Filter Topology

private lemma diagonal (P : ℕ → Bool) (n : ℕ) (hn : 0 < n)
    (a : ℝ) (Q : ℕ) (A : Finset ℕ) :
    amp P n n * filterValue (decide (delta P n < 0)) a Q A n (arg n n) =
      |delta P n| * sieve a (n % Q) (A.erase (n % Q)) 0 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  by_cases h : delta P n < 0
  · simp [amp, div_self hn',filterValue, kernel, arg,h,abs_of_neg h]
  · simp [amp, div_self hn',filterValue, kernel, arg,h,abs_of_nonneg (not_lt.mp h)]

private lemma test_inequality {Q : ℕ} {A : Finset ℕ} {a B : ℝ} {n : ℕ} {P : ℕ → Bool}
    (hQ : 0 < Q) (ha : 0 < a) (haQ : a = Real.pi/Q)
    (hs : (12 + 2*(A.card:ℝ))*a ≤ 9/10)
    (cover : ∀ m : ℕ, IsPrimePow m → m % Q ∈ A)
    (hn : 0 < n) (hB : 0 ≤ B) (ht : Basic P n a B) :
    |delta P n| * sieve a (n % Q) (A.erase (n % Q)) 0 ≤
      cost a * B + ∑' m, remainder a n m := by
  let b := decide (delta P n < 0)
  let g := filterValue b a Q A n
  have ht' : Tested P n (fun y => (g y : ℂ)) (cost a * B) := by
    apply kernel_test ha hB ht b (n % Q) (A.erase (n % Q))
    refine le_trans ?_ hs
    have h : ((A.erase (n % Q)).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_erase_le
    exact mul_le_mul_of_nonneg_right (by linarith) ha.le
  obtain ⟨z,hz,hz'⟩ := ht'
  have hr : HasSum (fun m : ℕ => amp P n m * g (arg n m)) z.re := by
    apply (Complex.hasSum_re hz).congr_fun
    intro m
    simp
  have hu := (Complex.re_le_norm z).trans hz'
  refine le_trans ?_ (add_le_add hu (le_refl _))
  apply hasSum_le _ (hasSum_ite_eq n _) (hr.add (remainder_sum a n).hasSum)
  intro m
  by_cases hm : m = n
  · subst m
    simp only [↓reduceIte, g, b, diagonal P n hn]
    exact le_add_of_nonneg_right (remainder_nonneg ..)
  · rw [ite_eq_right hm]
    exact error_bound hQ ha haQ cover hn P b hm

private lemma gap {P : ℕ → Bool} {n : ℕ} (hne : delta P n ≠ 0) :
    Real.log 2 ≤ |delta P n| := by
  have hh := gapBI P n
  rw [← sq_abs, sq] at hh
  exact le_of_mul_le_mul_right hh (abs_pos.mpr hne)

lemma detect_at {Q : ℕ} {A : Finset ℕ} {a : ℝ}
    (hQ : 0 < Q) (ha : 0 < a) (haQ : a = Real.pi/Q)
    (hA : A ⊆ Finset.range Q) (hs : (12+2*(A.card:ℝ))*a ≤ 9/10)
    (cover : ∀ m : ℕ, IsPrimePow m → m % Q ∈ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ (P : ℕ → Bool) (n : ℕ), n₀ ≤ n →
      ∀ B : ℝ, 0 ≤ B → Basic P n a B → |delta P n| ≤ C * B := by
  let w := fun r : ℕ => sieve a r (A.erase r) 0
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image (Finset.range Q) w
    ⟨0,Finset.mem_range.mpr hQ⟩
  have hw : 0 < w r := sieve_pos hQ haQ hA (Finset.mem_range.mp hr)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < cost a := by unfold cost; positivity
  obtain ⟨n₀,he⟩ := eventually_atTop.1 ((remainder_zero a).eventually
    (gt_mem_nhds (show 0 < Real.log 2 * w r / 2 by positivity)))
  refine ⟨2 * cost a / w r, by positivity, max n₀ 1, ?_⟩
  intro P n hn B hB ht
  by_cases hz : delta P n = 0
  · rw [hz,abs_zero]
    positivity
  have hn' : 0 < n := (le_of_max_le_right hn : 1 ≤ n)
  have hd := test_inequality hQ ha haQ hs cover hn' hB ht
  have hu : |delta P n| * w r ≤ cost a * B + ∑' m, remainder a n m :=
    (mul_le_mul_of_nonneg_left (hmin _ (Finset.mem_range.mpr (Nat.mod_lt n hQ)))
      (abs_nonneg _)).trans hd
  have he' : (∑' m, remainder a n m) < Real.log 2 * w r / 2 :=
    he n (le_of_max_le_left hn)
  rw [div_mul_eq_mul_div,le_div_iff₀ hw]
  linarith only [hu, he', mul_le_mul_of_nonneg_right (gap hz) hw.le]

end Detect

theorem detect
    (hsp : ∃ (Q : ℕ) (A : Finset ℕ), 0 < Q ∧ A ⊆ Finset.range Q ∧
      (12+2*(A.card : ℝ))*(Real.pi/(Q:ℝ)) ≤ 9/10 ∧
      ∀ m : ℕ, IsPrimePow m → m % Q ∈ A) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (P : ℕ → Bool) (n : ℕ), n₀ ≤ n →
      ∀ B : ℝ, 0 ≤ B → Basic P n a B → |delta P n| ≤ C * B := by
  obtain ⟨Q,A,hQ,hA,hs,cover⟩ := hsp
  have ha : 0 < Real.pi / (Q:ℝ) := by positivity
  obtain ⟨C,hC,h⟩ := Detect.detect_at hQ ha rfl hA hs cover
  exact ⟨_,C,ha,hC,h⟩

end WindowBN
end
