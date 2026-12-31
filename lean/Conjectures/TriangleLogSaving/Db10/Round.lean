import Mathlib

open Finset
namespace PathB

private theorem best (A : Finset ℕ) (w g : ℕ → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (h : ∑ i ∈ A, w i ≤ 1) :
    ∃ T ⊆ A, T.card ≤ 1 ∧ ∑ i ∈ A, w i * g i ≤ ∑ i ∈ T, g i := by
  by_cases hz : ∑ i ∈ A, w i * g i ≤ 0
  · exact ⟨∅, empty_subset _, by simp, by simpa using hz⟩
  have ha : A.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hz)
  obtain ⟨a, ha, hmax⟩ := exists_max_image A g ha
  have hb : ∑ i ∈ A, w i * g i ≤ (∑ i ∈ A, w i) * g a := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hw i hi)
  have hp : 0 ≤ g a := by
    by_contra! hn
    exact hz (hb.trans (mul_nonpos_of_nonneg_of_nonpos (sum_nonneg hw) hn.le))
  exact ⟨{a}, singleton_subset_iff.mpr ha, by simp, by
    rw [sum_singleton]
    exact hb.trans (mul_le_of_le_one_left hp h)⟩

private theorem stepRow {ι : Type} (A : Finset ℕ) (J : Finset ι) (w m : ℕ → ℝ)
    (d : ℕ → ι → ℝ) (x : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ i ∈ A, 0 ≤ w i) (h : ∑ i ∈ A, w i ≤ 1) :
    ∃ T ⊆ A, T.card ≤ 1 ∧
      (∑ i ∈ A, w i * m i) - c * (∑ i ∈ A, w i * (∑ z ∈ J, (d i z)^2)) -
        c * (∑ z ∈ J, (x z)^2) ≤
      (∑ i ∈ T, m i) - c * (∑ z ∈ J, (x z + (∑ i ∈ T, d i z) -
        ∑ i ∈ A, w i * d i z)^2) := by
  let u := fun z => ∑ i ∈ A, w i * d i z
  let f := fun i z => (d i z)^2 + 2 * (x z - u z) * d i z
  obtain ⟨T, ht, ht1, hb⟩ := best A w (fun i => m i - c * ∑ z ∈ J, f i z) hw h
  refine ⟨T, ht, ht1, ?_⟩
  have he (z : ι) : (∑ i ∈ T, f i z) =
      (∑ i ∈ T, d i z)^2 + 2 * (x z - u z) * ∑ i ∈ T, d i z := by
    rcases T.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · simp [h0]
    · have hs : T = {a} := eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
        (by simpa using ht1) |>.symm
      simp [hs, f]
  have hav (z : ι) : (∑ i ∈ A, w i * f i z) =
      (∑ i ∈ A, w i * (d i z)^2) + 2 * (x z - u z) * u z := by
    unfold f u
    rw [mul_sum]
    simp only [mul_add, sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hvar : (∑ z ∈ J, (x z + (∑ i ∈ T, d i z) - u z)^2) +
      (∑ i ∈ A, w i * ∑ z ∈ J, f i z) ≤
      (∑ i ∈ T, ∑ z ∈ J, f i z) + (∑ i ∈ A, w i * (∑ z ∈ J, (d i z)^2)) +
      ∑ z ∈ J, (x z)^2 := by
    simp only [mul_sum]
    rw [sum_comm (s := A) (t := J), sum_comm (s := T) (t := J),
      sum_comm (s := A) (t := J)]
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [he, hav]
    nlinarith only [sq_nonneg (u z)]
  simp only [mul_sub, mul_left_comm (w _) c, sum_sub_distrib, ← mul_sum] at hb
  unfold u at hvar
  linarith only [hb, mul_le_mul_of_nonneg_left hvar hc]

theorem chooseRows {ι : Type} (E : Finset ℕ) (J : Finset ι) (r : ℕ → ℕ) (w m : ℕ → ℝ)
    (d : ℕ → ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hr : ∀ t, (∑ e ∈ E.filter (fun e => r e = t), w e) ≤ 1) :
    ∃ S ⊆ E, Set.InjOn r (↑S : Set ℕ) ∧
    (∑ e ∈ E, w e * m e) - c * (∑ e ∈ E, w e * (∑ z ∈ J, (d e z)^2)) ≤
    (∑ e ∈ S, m e) - c * (∑ z ∈ J, ((∑ e ∈ S, d e z) - ∑ e ∈ E, w e * d e z)^2) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · subst E
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    let A := E.filter fun e => r e = r a
    let B := E.filter fun e => ¬ r e = r a
    have hA : A ⊆ E := filter_subset _ _
    have hB : B ⊆ E := filter_subset _ _
    have hlt : B ⊂ E := ⟨hB, fun h => (mem_filter.mp (h ha)).2 rfl⟩
    have hdis : Disjoint A B := disjoint_left.mpr fun _ hx hy =>
      (mem_filter.mp hy).2 (mem_filter.mp hx).2
    have hu : A ∪ B = E := filter_union_filter_not_eq _ _
    obtain ⟨S, hs, hi, hineq⟩ := ih B hlt (fun i hi => hw i (hB hi)) (fun t => by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hB) ?_) (hr t)
      exact fun i hi _ => hw i (mem_filter.mp hi).1)
    obtain ⟨T, ht, ht1, hstep⟩ := stepRow A J w m d
      (fun z => (∑ e ∈ S, d e z) - ∑ e ∈ B, w e * d e z) c hc
      (fun i hi => hw i (hA hi)) (hr (r a))
    refine ⟨T ∪ S, union_subset (ht.trans hA) (hs.trans hB), ?_, ?_⟩
    · intro i hi' j hj' hij
      rcases mem_union.mp hi' with hit | his <;> rcases mem_union.mp hj' with hjt | hjs
      · exact card_le_one.mp ht1 i hit j hjt
      · exact False.elim ((mem_filter.mp (hs hjs)).2 (hij.symm.trans (mem_filter.mp (ht hit)).2))
      · exact False.elim ((mem_filter.mp (hs his)).2 (hij.trans (mem_filter.mp (ht hjt)).2))
      · exact hi his hjs hij
    · have hd := hdis.mono ht hs
      have hadd (f : ℕ → ℝ) : ∑ i ∈ E, f i = (∑ i ∈ A, f i) + ∑ i ∈ B, f i :=
        hu ▸ sum_union hdis (f := f)
      have hz (z : ι) : (∑ e ∈ T ∪ S, d e z) - (∑ e ∈ E, w e * d e z) =
          (∑ e ∈ S, d e z) - (∑ e ∈ B, w e * d e z) + (∑ e ∈ T, d e z) -
          ∑ e ∈ A, w e * d e z := by
        rw [sum_union hd, hadd]
        ring
      simp only [hz]
      rw [hadd, hadd, sum_union hd]
      linarith only [hineq, hstep]

end PathB
