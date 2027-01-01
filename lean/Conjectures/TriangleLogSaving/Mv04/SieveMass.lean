import Conjectures.TriangleLogSaving.Mv04.SieveCut

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open MvPairEight.Distribution MvPairEight.ModelTransfer

variable {S : Finset ℕ} {n m z : ℕ}

lemma pieces_count (h : Valid n S) (hz : 1 ≤ z)
    (hp : ∀ p ∈ S, p ≤ z) (d : ℕ) : (pieces d S).card ≤ z^d := by
  have he {A : Finset ℕ} (hA : A ∈ pieces d S) : (base A).primeFactors = A :=
    Nat.primeFactors_prod (fun p hp => (h p (mem_powerset.mp (mem_filter.mp hA).1 hp)).1)
  have hinj : Set.InjOn base (↑(pieces d S) : Set (Finset ℕ)) :=
    fun _ hA _ hB hh => (he hA).symm.trans ((congrArg Nat.primeFactors hh).trans (he hB))
  have hsub : (pieces d S).image base ⊆ Icc 1 (z^d) := by
    intro t ht
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨(h.sub (mem_powerset.mp (mem_filter.mp hA).1)).pos,pieces_le hz hp d A hA⟩
  have hh := card_le_card hsub
  rwa [card_image_of_injOn hinj,Nat.card_Icc,Nat.add_sub_cancel] at hh

lemma sample_integral (h : Valid n S) (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hp : ∀ p ∈ S, p ≤ z) (d : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i, |c i| ≤ 1) (hc' : ∀ i, d < i → c i = 0) :
    |(∑ i ∈ range (n/m), integral S (test n m i) c) -
      (n:ℝ)/m * integral S a c| ≤ ((z^d : ℕ):ℝ)^2 := by
  let F (A : Finset ℕ) := c A.card * ((∑ i ∈ range (n/m), event n m A i) -
    (n:ℝ)/m * ∏ p ∈ A, a p)
  have he : (∑ i ∈ range (n/m), integral S (test n m i) c) -
      (n:ℝ)/m * integral S a c = ∑ A ∈ pieces d S, F A := by
    simp only [integral]
    rw [sum_comm,mul_sum,← sum_sub_distrib]
    have eq : (∑ A ∈ S.powerset, F A) = ∑ A ∈ pieces d S, F A := by
      symm
      refine sum_subset (filter_subset _ _) fun A hA hA' => ?_
      have ha : d < A.card := lt_of_not_ge fun hx => hA' (mem_filter.mpr ⟨hA,hx⟩)
      simp only [F,hc' A.card ha,zero_mul]
    rw [← eq]
    refine sum_congr rfl fun A _ => ?_
    rw [← mul_sum]
    unfold F event
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _A ∈ pieces d S, ((z^d:ℕ):ℝ) := by
      refine sum_le_sum fun A hA => ?_
      have hs := h.sub (mem_powerset.mp (mem_filter.mp hA).1)
      unfold F
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc _)).trans
        ((event_estimate hs hm).trans (Nat.cast_le.mpr (pieces_le hz hp d A hA)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pieces_count h hz hp d)) (by positivity)

lemma sample_bin (h : Valid n S) (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hp : ∀ p ∈ S, p ≤ z) (d : ℕ) :
    |(∑ i ∈ range (n/m), integral S (test n m i) (bin d)) -
      (n:ℝ)/m * integral S a (bin d)| ≤ ((z^d : ℕ):ℝ)^2 := by
  apply sample_integral h hm hz hp
  · intro i
    by_cases hi : i < d <;> simp [bin,hi,abs_pow]
  · intro i hi
    simp [bin,not_lt.mpr hi.le]

lemma sample_level (h : Valid n S) (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hp : ∀ p ∈ S, p ≤ z) (d : ℕ) :
    (∑ i ∈ range (n/m), integral S (test n m i) (level d)) ≤
      (n:ℝ)/m * integral S a (level d) + ((z^d : ℕ):ℝ)^2 := by
  have hh := sample_integral h hm hz hp d (level d)
    (fun i => by by_cases he : i = d <;> simp [level,he])
    (fun i he => by simp [level,ne_of_gt he])
  linarith only [(abs_le.mp hh).2]

theorem finite_bound (h : Valid n S) (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hp : ∀ p ∈ S, p ≤ z) (d : ℕ) :
    |(∑ q ∈ (Icc 1 n).filter (m ∣ ·), mass n S q) - ((n:ℝ) * main S)/m| ≤
      2 * ((n:ℝ)/m) * (Real.exp (4 * ∑ p ∈ S, 1/(p:ℝ)) / 2^d) + 2 * ((z^d:ℕ):ℝ)^2 := by
  have h1 : |(∑ i ∈ range (n/m), mass n S (m*(i+1))) -
      (∑ i ∈ range (n/m), integral S (test n m i) (bin d))| ≤
      (n:ℝ)/m * integral S a (level d) + ((z^d : ℕ):ℝ)^2 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (sample_level h hm hz hp d))
    intro i _
    exact truncation S (test n m i) (fun p hh => g_bounds (h p hh).2.1 (h p hh).2.2 _) d
  have h2 := sample_bin h hm hz hp d
  have h3 : |(n:ℝ)/m * integral S a (bin d) - (n:ℝ)/m * main S| ≤
      (n:ℝ)/m * integral S a (level d) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/m),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      (truncation S a (fun p hh => ⟨(a_pos (h p hh).2.1).le,(a_lt (h p hh).2.1).le⟩) d) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (level_small (S := S) (fun p hh => (h p hh).2.1) d)
    (show 0 ≤ (n:ℝ)/m by positivity)
  rw [sum_multiples hm, mul_div_right_comm]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

end MVFour.Sieve
