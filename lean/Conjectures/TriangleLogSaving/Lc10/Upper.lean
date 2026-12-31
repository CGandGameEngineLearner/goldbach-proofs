import Mathlib

open Finset
open scoped Classical
noncomputable section

namespace LCTen

def fits (R : Finset ℕ) (V : ℕ → Finset ℕ) (full : Bool) (s : ℕ) : Prop :=
  ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X : ℕ → Finset (Fin l)) (Y : ℕ → Finset (Fin l)),
    let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
    (full = true → ∀ T, f T = 0 ∨ f T = 1) ∧
    (∀ x ∈ R, ∀ y ∈ R, f (X x ∩ Y y) = if V x ∩ V y = ∅ then 0 else 1) ∧
    (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s

variable {h : ℕ}

-- Two disjoint blocks of coordinates. The last selector is unused.
private def payload (i : Fin h) : Fin (h+h) := Fin.castAdd h i
private def selector (i : Fin h) : Fin (h+h) := Fin.natAdd h i

private theorem separate (i j : Fin h) : payload i ≠ selector j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = h + j.val at hv
  omega

private def posTerm (i : Fin h) : Finset (Fin (h+h)) :=
  insert (payload i) ((Iio i).image selector)

private def negTerm (i : Fin h) : Finset (Fin (h+h)) :=
  insert (selector i) (posTerm i)

-- Each nonterminal term has one subtraction which cancels it whenever its
-- selector is present. The terminal term is never cancelled.
private def coeff (t : Fin h) (U : Finset (Fin (h+h))) : ℝ :=
  (∑ i : Fin h, if posTerm i = U then 1 else 0) -
    ∑ i ∈ univ.filter (fun i => i ≠ t), if negTerm i = U then 1 else 0

private theorem coeff_bound (t : Fin h) :
    (univ.filter fun U => U ≠ ∅ ∧ coeff t U ≠ 0).card ≤ 2*h-1 := by
  let J := univ.filter fun i => i ≠ t
  have sub : (univ.filter fun U => U ≠ ∅ ∧ coeff t U ≠ 0) ⊆
      (univ.image posTerm ∪ J.image negTerm) := by
    intro U hU
    by_contra hnot
    apply (mem_filter.mp hU).2.2
    have hz₁ : (∑ i : Fin h, if posTerm i = U then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg fun he =>
        hnot (mem_union.mpr (.inl (mem_image.mpr ⟨i, hi, he⟩)))
    have hz₂ : (∑ i ∈ J, if negTerm i = U then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg fun he =>
        hnot (mem_union.mpr (.inr (mem_image.mpr ⟨i, hi, he⟩)))
    exact sub_eq_zero.mpr (hz₁.trans hz₂.symm)
  have hj : J.card = h - 1 := by
    rw [show J = univ.erase t from filter_ne' _ _, card_erase_of_mem (mem_univ t), card_univ,
      Fintype.card_fin]
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  rw [card_univ, Fintype.card_fin, hj]
  omega

private theorem eval_terms (I : Finset (Fin h)) (s : Fin h → Finset (Fin (h+h)))
    (T : Finset (Fin (h+h))) :
    (∑ U ∈ T.powerset, ∑ i ∈ I, if s i = U then (1 : ℝ) else 0) =
      ∑ i ∈ I, if s i ⊆ T then 1 else 0 := by
  rw [sum_comm]
  simp only [sum_ite_eq, mem_powerset]

private def selected (t : Fin h) (T : Finset (Fin (h+h))) (i : Fin h) : Prop :=
  (∀ j < i, selector j ∈ T) ∧ (i = t ∨ selector i ∉ T)

private theorem eval_pair (t i : Fin h) (T : Finset (Fin (h+h))) :
    (if posTerm i ⊆ T then (1 : ℝ) else 0) -
      (if i ≠ t then (if negTerm i ⊆ T then 1 else 0) else 0) =
      if selected t T i ∧ payload i ∈ T then 1 else 0 := by
  simp only [selected, negTerm, posTerm, insert_subset_iff, image_subset_iff, mem_Iio]
  by_cases ht : i = t
  · simp [ht, and_comm]
  · by_cases hz : selector i ∈ T <;> simp [ht, hz, and_comm]

private theorem selected_le {t i j : Fin h} {T : Finset (Fin (h+h))}
    (ht : ∀ k, k ≤ t) (hi : selected t T i) (hj : selected t T j) : i ≤ j := by
  by_contra! hji
  rcases hj.2 with he | hmiss
  · rw [he] at hji
    exact hji.not_ge (ht i)
  · exact hmiss (hi.1 j hji)

private theorem eval_selected {t i : Fin h} {T : Finset (Fin (h+h))}
    (ht : ∀ k, k ≤ t) (hi : selected t T i) :
    (∑ U ∈ T.powerset, coeff t U) = if payload i ∈ T then 1 else 0 := by
  unfold coeff
  rw [sum_sub_distrib, eval_terms, eval_terms, sum_filter, ← sum_sub_distrib]
  simp_rw [eval_pair]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [hi]
  · intro j _ hne
    apply if_neg
    intro hj
    exact hne (le_antisymm (selected_le ht hj.1 hi) (selected_le ht hi hj.1))

private theorem selector_exists (t : Fin h) (T : Finset (Fin (h+h))) :
    ∃ i, selected t T i := by
  let S := univ.filter fun i => i = t ∨ selector i ∉ T
  have hs : S.Nonempty := ⟨t, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  refine ⟨S.min' hs, ?_, (mem_filter.mp (min'_mem S hs)).2⟩
  intro j hj
  by_contra hmiss
  exact hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _, Or.inr hmiss⟩))

private theorem eval_empty {t : Fin h} (ht : ∀ k, k ≤ t) :
    (∑ U ∈ (∅ : Finset (Fin (h+h))).powerset, coeff t U) = 0 := by
  obtain ⟨i, hi⟩ := selector_exists t ∅
  rw [eval_selected ht hi, if_neg (notMem_empty _)]

private def rowCode (i : Fin h) : Finset (Fin (h+h)) :=
  univ.image payload ∪ (Iio i).image selector

private def colCode (P : Fin h → Prop) : Finset (Fin (h+h)) :=
  univ.image selector ∪ (univ.filter P).image payload

private theorem selector_inter (i j : Fin h) (P : Fin h → Prop) :
    selector j ∈ rowCode i ∩ colCode P ↔ j < i := by
  have he : ∀ k : Fin h, selector k = selector j ↔ k = j := fun _ => Fin.natAdd_inj _
  simp [rowCode, colCode, mem_image, separate, he]

private theorem payload_inter (i j : Fin h) (P : Fin h → Prop) :
    payload j ∈ rowCode i ∩ colCode P ↔ P j := by
  have he : ∀ k : Fin h, payload k = payload j ↔ k = j := fun _ => Fin.castAdd_inj
  have hs : ∀ k : Fin h, selector k ≠ payload j := fun k => (separate j k).symm
  simp [rowCode, colCode, mem_image, hs, he]

private theorem eval_inter {t : Fin h} (ht : ∀ k, k ≤ t) (i : Fin h) (P : Fin h → Prop) :
    (∑ U ∈ (rowCode i ∩ colCode P).powerset, coeff t U) = if P i then 1 else 0 := by
  have hi : selected t (rowCode i ∩ colCode P) i := by
    refine ⟨fun j hj => (selector_inter i j P).mpr hj, Or.inr ?_⟩
    exact fun hmem => lt_irrefl i ((selector_inter i i P).mp hmem)
  rw [eval_selected ht hi]
  simp only [payload_inter]

/-- A code which distinguishes the nonempty rows up to their intersection
patterns gives a Boolean function on the entire cube with at most 2h−1 terms. -/
theorem fits_of_code {R : Finset ℕ} {V : ℕ → Finset ℕ} (hh : 0 < h) (c : ℕ → Fin h)
    (hc : ∀ x ∈ R, (V x).Nonempty → ∀ z ∈ R, (V z).Nonempty → c x = c z →
      ∀ y ∈ R, (V x ∩ V y = ∅ ↔ V z ∩ V y = ∅)) : fits R V true (2*h-1) := by
  let t : Fin h := ⟨h-1, by omega⟩
  have ht : ∀ i, i ≤ t := by
    intro i
    change i.val ≤ h-1
    omega
  let P := fun (y : ℕ) (i : Fin h) =>
    ∃ z ∈ R, (V z).Nonempty ∧ c z = i ∧ V z ∩ V y ≠ ∅
  refine ⟨h+h, coeff t, fun x => if (V x).Nonempty then rowCode (c x) else ∅,
    fun y => colCode (P y), ?_, ?_, coeff_bound t⟩
  · intro _ T
    dsimp only
    obtain ⟨i, hi⟩ := selector_exists t T
    rw [eval_selected ht hi]
    split <;> simp
  · intro x hx y hy
    dsimp only
    by_cases hn : (V x).Nonempty
    · have hp : P y (c x) ↔ V x ∩ V y ≠ ∅ := by
        constructor
        · rintro ⟨z, hz, hnz, he, hit⟩
          exact fun hxy => hit ((hc x hx hn z hz hnz he.symm y hy).mp hxy)
        · exact fun hit => ⟨x, hx, hn, rfl, hit⟩
      rw [if_pos hn, eval_inter ht]
      by_cases hit : V x ∩ V y = ∅ <;> simp [hp, hit]
    · rw [if_neg hn, empty_inter, eval_empty ht]
      simp [not_nonempty_iff_eq_empty.mp hn]

/-- One can use any finite family of labels which determines the intersection
pattern on the nonempty rows. Values outside that family are immaterial. -/
theorem fits_of_keys {κ : Type*} [DecidableEq κ] {R : Finset ℕ} {V : ℕ → Finset ℕ}
    (hh : 0 < h) (K : ℕ → κ) (hK : ((R.filter fun x => (V x).Nonempty).image K).card ≤ h)
    (hc : ∀ x ∈ R, (V x).Nonempty → ∀ z ∈ R, (V z).Nonempty → K x = K z →
      ∀ y ∈ R, (V x ∩ V y = ∅ ↔ V z ∩ V y = ∅)) : fits R V true (2*h-1) := by
  let S := (R.filter fun x => (V x).Nonempty).image K
  obtain ⟨e⟩ : Nonempty (↥S ↪ Fin h) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hK)
  let c := fun x => if hx : K x ∈ S then e ⟨K x, hx⟩ else ⟨0, hh⟩
  apply fits_of_code hh c
  intro x hx hnx z hz hnz he
  apply hc x hx hnx z hz hnz
  have a : K x ∈ S := mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hnx⟩, rfl⟩
  have b : K z ∈ S := mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, hnz⟩, rfl⟩
  dsimp only [c] at he
  rw [dif_pos a, dif_pos b] at he
  exact congrArg Subtype.val (e.injective he)

theorem upper {R : Finset ℕ} {V : ℕ → Finset ℕ}
    (h : ((R.filter fun x => (V x).Nonempty).image
      (fun x => R.filter fun y => (V x ∩ V y).Nonempty)).card ≤ 209874) :
    fits R V true 419747 := by
  refine fits_of_keys (h := 209874) (by decide)
    (fun x => R.filter fun y => (V x ∩ V y).Nonempty) h ?_
  intro x _ _ z _ _ he y hy
  have hiff := Iff.of_eq (congrArg (fun U : Finset ℕ => y ∈ U) he)
  simp only [mem_filter, hy, true_and] at hiff
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty]
  exact not_congr hiff

theorem upper_of_sets {R : Finset ℕ} {V : ℕ → Finset ℕ}
    (h : ((R.filter fun x => (V x).Nonempty).image V).card ≤ 209874) :
    fits R V true 419747 := by
  refine fits_of_keys (h := 209874) (by decide) V h ?_
  intro x _ _ z _ _ he y _
  rw [he]

end LCTen
