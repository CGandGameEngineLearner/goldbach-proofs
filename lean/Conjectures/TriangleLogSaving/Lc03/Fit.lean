import Mathlib

open Finset
namespace BoolLC
def fit (full : Bool) (s : ℕ) :=
  ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X : Fin 12 → Finset (Fin l)) (Y : Finset (Fin 12) → Finset (Fin l)),
    let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
    (full = true → ∀ T, f T = 0 ∨ f T = 1) ∧
    (∀ i b, f (X i ∩ Y b) = if i ∈ b then 1 else 0) ∧
    (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s

private theorem eval_sum {l : ℕ} (a : Finset (Fin l) → ℝ) (T : Finset (Fin l)) :
    (∑ U ∈ T.powerset, a U) = ∑ U, if U ⊆ T then a U else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp

private theorem small {s : ℕ} (hs : fit false s) : 12 ≤ s := by
  obtain ⟨l,a,X,Y,_,he,hc⟩ := hs
  let S := univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0
  let A : Matrix (Fin 12) S ℝ := Matrix.of fun i U => if U.val ⊆ X i then a U else 0
  let B : Matrix S (Fin 12) ℝ := Matrix.of fun U j =>
    (if U.val ⊆ Y {j} then 1 else 0) - (if U.val ⊆ Y ∅ then 1 else 0)
  have h : A * B = 1 := by
    ext i j
    have aux (b : Finset (Fin 12)) := he i b
    simp only [eval_sum] at aux
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ u ∈ S.attach, (if u.val ⊆ X i then a u else 0) *
      ((if u.val ⊆ Y {j} then 1 else 0) - (if u.val ⊆ Y ∅ then 1 else 0))) = _
    rw [Finset.sum_attach S (fun U => (if U ⊆ X i then a U else 0) *
      ((if U ⊆ Y {j} then 1 else 0) - (if U ⊆ Y ∅ then 1 else 0)))]
    have h0 := aux ∅
    have h1 := aux {j}
    simp only [notMem_empty, ↓reduceIte, mem_singleton] at h0 h1
    refine Eq.trans ?_ ((congrArg₂ (fun x y : ℝ => x - y) h1 h0).trans (sub_zero _))
    rw [← sum_sub_distrib]
    refine Eq.trans ?_ (sum_subset (subset_univ S) ?_)
    · apply sum_congr rfl
      intro U _
      simp only [subset_inter_iff]
      by_cases hX : U ⊆ X i <;> by_cases hY : U ⊆ Y {j} <;> by_cases hZ : U ⊆ Y ∅ <;> simp [hX,hY,hZ]
    · intro U _ hu
      simp only [S, mem_filter, mem_univ, true_and, not_and, ne_eq, not_not] at hu
      by_cases hU : U = ∅
      · simp [hU]
      · simp [hu hU]
  have hr := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [h, Matrix.rank_one] at hr
  exact le_trans (by simpa only [Fintype.card_fin, Fintype.card_coe] using hr) hc

private noncomputable def wt {l : ℕ} (I : Finset (Fin 12))
    (P : Fin 12 → Finset (Fin l)) (U : Finset (Fin l)) : ℝ :=
  ∑ i ∈ I, if P i = U then 1 else 0

private theorem wt_eval {l : ℕ} (I : Finset (Fin 12))
    (P : Fin 12 → Finset (Fin l)) (T : Finset (Fin l)) :
    (∑ U ∈ T.powerset, wt I P U) = ∑ i ∈ I, if P i ⊆ T then (1:ℝ) else 0 := by
  unfold wt
  rw [sum_comm]
  simp [sum_ite_eq]

private theorem wt_mem {l : ℕ} (I : Finset (Fin 12))
    (P : Fin 12 → Finset (Fin l)) (U : Finset (Fin l)) (h : wt I P U ≠ 0) :
    U ∈ I.image P := by
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact mem_image.mpr ⟨i,hi,by by_contra hne; simp [hne] at hi'⟩

theorem loc (s : ℕ) : fit false s ↔ 12 ≤ s := by
  refine ⟨small, fun hs => ?_⟩
  let P := fun i : Fin 12 => ({i} : Finset (Fin 12))
  refine ⟨12, wt univ P, P, id, by simp, ?_, ?_⟩
  · intro i b
    simp only [wt_eval]
    rw [sum_eq_single i]
    · simp [P]
    · intro j _ hji
      simp [P,hji]
    · simp
  · refine le_trans (card_le_card (t := univ.image P) ?_) (card_image_le.trans ?_)
    · exact fun U hu => wt_mem _ _ _ (mem_filter.mp hu).2.2
    · simpa using hs

private def dataBit (i : Fin 12) : Fin 24 := ⟨i.val, by omega⟩
private def ctrl (i : Fin 12) : Fin 24 := ⟨12 + i.val, by omega⟩
private def posM (i : Fin 12) := insert (dataBit i) ((Iio i).image ctrl)
private def negM (i : Fin 12) := insert (ctrl i) (posM i)
private def bits (b : Finset (Fin 12)) := univ.image ctrl ∪ b.image dataBit
private def beforeLast := (univ : Finset (Fin 12)).erase 11

private noncomputable def coefM (U : Finset (Fin 24)) : ℝ :=
  wt univ posM U - wt beforeLast negM U

private noncomputable def tick (T : Finset (Fin 24)) (i : Fin 12) : ℝ :=
  if posM i ⊆ T ∧ (i = 11 ∨ ctrl i ∉ T) then 1 else 0

private theorem evalM (T : Finset (Fin 24)) :
    (∑ U ∈ T.powerset, coefM U) = ∑ i, tick T i := by
  unfold coefM
  rw [sum_sub_distrib, wt_eval, wt_eval]
  have ha : beforeLast = univ.filter (fun i : Fin 12 => i ≠ 11) := by
    ext
    simp [beforeLast]
  rw [ha, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [tick, negM, insert_subset_iff]
  by_cases hi : i = 11 <;> by_cases hc : ctrl i ∈ T <;> by_cases hp : posM i ⊆ T <;>
    simp [hi,hc,hp]

private theorem clash {T : Finset (Fin 24)} {i j : Fin 12}
    (hi : tick T i ≠ 0) (hj : tick T j ≠ 0) : ¬i < j := by
  intro hij
  have h1 : i ≠ 11 := by omega
  simp [tick,h1] at hi
  have hh : posM j ⊆ T := by
    by_contra h
    simp [tick,h] at hj
  exact hi.2 (hh (mem_insert_of_mem (mem_image_of_mem ctrl (mem_Iio.mpr hij))))

private theorem tick_sum (T : Finset (Fin 24)) : (∑ i, tick T i) = 0 ∨ (∑ i, tick T i) = 1 := by
  by_cases h : (∑ i, tick T i) = 0
  · exact Or.inl h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  right
  rw [sum_eq_single i]
  · unfold tick at *
    split <;> simp_all
  · intro j _ hj
    by_contra hn
    exact hj (le_antisymm (le_of_not_gt (clash hi hn)) (le_of_not_gt (clash hn hi)))
  · simp

private theorem different (j i : Fin 12) : ctrl j ≠ dataBit i := by
  simp only [ctrl,dataBit, ne_eq,Fin.mk.injEq]
  omega

private theorem mem_pos (i j : Fin 12) : dataBit i ∈ posM j ↔ i = j := by
  simp [posM, different, show dataBit i = dataBit j ↔ i = j from
    ⟨fun h => Fin.ext (congrArg (Fin.val (n := 24)) h), by rintro rfl; rfl⟩]

private theorem at_cross (i : Fin 12) (b : Finset (Fin 12)) :
    (∑ j, tick (posM i ∩ bits b) j) = if i ∈ b then 1 else 0 := by
  rw [sum_eq_single i]
  · have hc : ctrl i ∉ posM i := by
      intro h
      obtain ⟨j,hj,e⟩ := mem_image.mp ((mem_insert.mp h).resolve_left (different i i))
      have : j = i := by
        simp only [ctrl,Fin.mk.injEq] at e
        omega
      exact (mem_Iio.mp hj).ne this
    have hp : posM i ⊆ bits b ↔ i ∈ b := by
      constructor
      · intro h
        have hb := h (show dataBit i ∈ posM i from mem_insert_self _ _)
        rcases mem_union.mp hb with h1|h1
        · obtain ⟨j,_,he⟩ := mem_image.mp h1
          exact (different j i he).elim
        · obtain ⟨j,hj,he⟩ := mem_image.mp h1
          have : j = i := Fin.ext (congrArg (Fin.val (n := 24)) he)
          exact this ▸ hj
      · intro hb
        apply insert_subset
        · exact mem_union_right _ (mem_image_of_mem dataBit hb)
        · exact Subset.trans (image_mono ctrl (subset_univ _)) subset_union_left
    simp [tick, subset_inter_iff, hp, hc]
  · intro j _ hj
    have h : ¬posM j ⊆ posM i := fun hh =>
      hj ((mem_pos j i).mp (hh (mem_insert_self _ _)))
    simp [tick, subset_inter_iff,h]
  · simp

theorem glob (s : ℕ) (h : 23 ≤ s) : fit true s := by
  refine ⟨24, coefM, posM, bits, ?_, ?_, ?_⟩
  · intro _ T
    simpa only [evalM] using tick_sum T
  · intro i b
    simpa only [evalM] using at_cross i b
  · refine le_trans (card_le_card (t := univ.image posM ∪ beforeLast.image negM) ?_) ?_
    · intro U hu
      have hn := (mem_filter.mp hu).2.2
      by_cases hp : wt univ posM U = 0
      · exact mem_union_right _ (wt_mem _ _ _ (by simpa [coefM,hp] using hn))
      · exact mem_union_left _ (wt_mem _ _ _ hp)
    · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
      simpa [beforeLast,card_erase_of_mem] using h

end BoolLC
