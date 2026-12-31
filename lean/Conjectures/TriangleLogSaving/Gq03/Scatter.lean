import Conjectures.TriangleLogSaving.Gq03.Board

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Scatter, with common origins selected by GR05 spacing.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace StarAP
open Crown

variable {N m : ℕ} {v : V} {U : USet} {t : Picks}

private def idx (t : Picks) (x : ℕ) : Fin 5 :=
  if h : ∃ i, t i = x then h.choose else 0

private lemma atPick (h : Dry N m v U t) (j : Fin 5) : idx t (t j) = j := by
  unfold idx
  split
  · next e => exact h.inj e.choose_spec
  · next e => exact False.elim (e ⟨j,rfl⟩)

private def low (i : Fin 5) : Fin 10 := ![0,0,6,0,0] i
private def high (i : Fin 5) : Fin 10 := ![0,6,7,7,9] i
private def ends (i : Fin 5) : Finset (Fin 10) := {low i, high i}
private def src (U : USet) (t : Picks) := univ.biUnion U ∪ univ.image t

private lemma origin (h : Dry N m v U t) {x : ℤ} (hx : x ∈ board v U t) :
    ∃ a ∈ src U t, ∃ j ∈ ends (idx t a), (a:ℤ) + extra v j = x := by
  have pick (i : Fin 5) : t i ∈ src U t :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨t 0,pick 0,0,by rw [atPick h]; decide,by simp [extra]⟩
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have ne : ¬∃ i, t i = a := by
      rintro ⟨i,rfl⟩
      exact disjoint_left.mp h.dis ha (mem_image_of_mem _ (mem_univ i))
    exact ⟨a,mem_union_left _ ha,0,by simp [idx,ne,ends,low],by simp [extra]⟩
  simp only [auxSet,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨t 1,pick 1,0,by rw [atPick h]; decide,by simp [extra]⟩
  · exact ⟨t 1,pick 1,6,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 2,pick 2,6,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 2,pick 2,7,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 3,pick 3,0,by rw [atPick h]; decide,by simp [extra]⟩
  · exact ⟨t 3,pick 3,7,by rw [atPick h]; decide,rfl⟩
  · exact ⟨t 4,pick 4,0,by rw [atPick h]; decide,by simp [extra]⟩
  · exact ⟨t 4,pick 4,9,by rw [atPick h]; decide,rfl⟩

private lemma fiber (h : Dry N m v U t) {a : ℕ} (ha : a ∈ src U t) (j : Fin 10)
    {d b : ℤ} (hd : d ∈ rest v) (hb : b ∈ rest v) {x : ℤ} (hx : x ∈ board v U t)
    (he : (a:ℤ) + extra v j + d = x + b) :
    ∃ k ∈ ends (idx t a), (a:ℤ) + extra v k = x := by
  obtain ⟨w,hw,k,hk,rfl⟩ := origin h hx
  have key (l : Fin 10) {u : ℤ} (hu : u ∈ rest v) : extra v l + u ∈ keys v :=
    mem_biUnion.mpr ⟨l,mem_univ _,mem_image_of_mem _ hu⟩
  have eq : a = w := h.separate a ha w hw _ (key j hd) _ (key k hb)
    (by rw [← add_assoc,← add_assoc]; exact he)
  subst w
  exact ⟨k,hk,rfl⟩

private lemma dSize (h : Dry N m v U t) (i : Fin 4) :
    0 ≤ D v i ∧ 6*D v i < S v ∧ (i ≠ 0 → 0 < D v i) := by
  have := h.ds
  have h0 : D v 0 = 0 := rfl
  fin_cases i <;> simp <;> omega

private lemma gapSize (h : Dry N m v U t) (i : Fin 5) :
    0 ≤ extra v (low i) ∧ extra v (low i) ≤ extra v (high i) ∧
    3*extra v (high i) < S v := by
  have := h.ds
  fin_cases i <;> simp [extra,low,high] <;> omega

private lemma gapNe (h : Dry N m v U t) (j : Fin 5) (i : Fin 4) (hi : i ≠ 3) (hz : i ≠ 0) :
    extra v (high j) - extra v (low j) ≠ 2*D v i := by
  have := h.ds
  fin_cases j <;> fin_cases i <;> simp [extra,low,high] at * <;> omega
private lemma armSize (h : Dry N m v U t) {a : ℤ} (ha : a ∈ arms v) :
    -S v < 6*a ∧ 6*a < S v := by
  rcases mem_union.mp ha with ha|ha <;> obtain ⟨i,_,rfl⟩ := mem_image.mp ha <;>
    have := dSize h i <;> omega

private lemma armRest (v : V) (i : Fin 4) : D v i ∈ rest v ∧ -D v i ∈ rest v := by
  have h1 : D v i ∈ univ.image (D v) := mem_image_of_mem _ (mem_univ i)
  have h2 : -D v i ∈ univ.image (fun j => -D v j) := mem_image_of_mem _ (mem_univ i)
  simp only [rest, arms, mem_insert, mem_union]
  tauto

private lemma dMono (h : Dry N m v U t) : StrictMono (D v) := by
  intro i j hij
  have := h.ds
  have h0 : D v 0 = 0 := rfl
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma noShift (h : Dry N m v U t) {x : ℤ} (hx : x ∈ board v U t) {a : ℤ} (ha : a ∈ arms v)
    {b : ℤ} (hb : b = S v ∨ b = -S v) : x+a-b ∉ board v U t := by
  intro hy
  obtain ⟨w,hw,j,hj,rfl⟩ := origin h hx
  obtain ⟨k,hk,he⟩ := fiber h hw j (by simp [rest,ha] : a ∈ rest v)
    (by simp [rest]; tauto : b ∈ rest v) hy (sub_add_cancel _ _).symm
  have := armSize h ha
  have := gapSize h (idx t w)
  simp only [ends,mem_insert,mem_singleton] at hj hk
  rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> omega

private lemma singleCol (h : Dry N m v U t) (i : Fin 4) (hi : i ≠ 3) (y : ℤ) :
    mark (board v U t) v i y ≤ 1 := by
  unfold mark col
  split
  · split <;> norm_num
  next hz =>
    split_ifs with ha hb <;> norm_num
    obtain ⟨w,hw,j,hj,he⟩ := origin h ha
    obtain ⟨k,hk,he'⟩ := fiber h hw j (armRest v i).1 (armRest v i).2 hb (by omega)
    have := (dSize h i).2.2 hz
    have := gapNe h (idx t w) i hi hz
    have := gapSize h (idx t w)
    simp only [ends,mem_insert,mem_singleton] at hj hk
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> omega

private lemma contacts (h : Dry N m v U t) (y : ℤ) :
    ((arms v).filter fun a => y-a ∈ board v U t).card ≤ 2 := by
  let A := (arms v).filter fun a => y-a ∈ board v U t
  by_cases hn : A.Nonempty
  · obtain ⟨d,hd⟩ := hn
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    obtain ⟨w,hw,j,_,he⟩ := origin h hx
    suffices A ⊆ (ends (idx t w)).image (fun k => y-((w:ℤ)+extra v k)) from
      (card_le_card this).trans (card_image_le.trans card_le_two)
    intro a ha
    obtain ⟨ha,hy⟩ := mem_filter.mp ha
    obtain ⟨k,hk,hk'⟩ := fiber h hw j (by simp [rest,hd] : d ∈ rest v)
      (by simp [rest,ha] : a ∈ rest v) hy (by omega)
    exact mem_image.mpr ⟨k,hk,by omega⟩
  change A.card ≤ 2
  simp [not_nonempty_iff_eq_empty.mp hn]

private lemma colSum (h : Dry N m v U t) (y : ℤ) :
    (∑ i, mark (board v U t) v i y) ≤ 2 := by
  let R := (univ : Finset (Fin 4)).erase 0
  let negD := fun i => -D v i
  have h0 : D v 0 = 0 := rfl
  have eq : arms v = univ.image (D v) ∪ R.image negD := by
    unfold arms
    apply Subset.antisymm
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_union_left _ hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      by_cases hz : i = 0
      · exact mem_union_left _ (mem_image.mpr ⟨0,mem_univ _,by simp [hz,h0]⟩)
      exact mem_union_right _ (mem_image_of_mem negD (mem_erase.mpr ⟨hz,hi⟩))
    exact union_subset_union (Subset.refl _) (image_mono negD (erase_subset _ _))
  have dis : Disjoint (univ.image (D v)) (R.image negD) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    have := (dSize h j).2.2 (mem_erase.mp hj).1
    have := (dSize h i).1
    unfold negD at he
    omega
  let f := fun a => if y-a ∈ board v U t then (1:ℝ) else 0
  have hm : (∑ i, mark (board v U t) v i y) = ∑ a ∈ arms v, f a := by
    rw [eq,sum_union dis,sum_image (dMono h).injective.injOn,
      sum_image (show Set.InjOn negD ↑R from fun _ _ _ _ e => (dMono h).injective (neg_injective e))]
    rw [← add_sum_erase _ _ (mem_univ 0),← add_sum_erase univ (fun i => f (D v i)) (mem_univ 0), add_assoc,← sum_add_distrib]
    congr 1
    · simp [mark,f,h0]
    refine sum_congr rfl fun i hi => ?_
    simp [mark,col,(mem_erase.mp hi).1,f,negD]
  rw [hm]
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast contacts h y

private lemma anchorCol (h : Dry N m v U t) (i j : Fin 4) :
    mark (board v U t) v i ((t 0:ℤ) + D v j) = if i=j then 1 else 0 := by
  have hz : (t 0:ℤ) ∈ board v U t := mem_insert_self _ _
  have uniq (a : ℤ) (ha : a ∈ rest v) (hx : (t 0:ℤ) + D v j - a ∈ board v U t) : D v j = a := by
    have ht : t 0 ∈ src U t := mem_union_right _ (mem_image_of_mem _ (mem_univ 0))
    obtain ⟨k,hk,he⟩ := fiber h ht 0 (armRest v j).1 ha hx (by simp [extra])
    rw [atPick h] at hk
    have : k = 0 := by simpa [ends,low,high] using hk
    subst k
    simp [extra] at he
    omega
  have fst : (if (t 0:ℤ)+D v j-D v i ∈ board v U t then (1:ℝ) else 0) =
      if i=j then 1 else 0 := by
    by_cases he : i = j
    · subst i
      simp [hz]
    have hn : (t 0:ℤ) + D v j - D v i ∉ board v U t :=
      fun hx => he ((dMono h).injective (uniq _ (armRest v i).1 hx).symm)
    simp [hn,he]
  unfold mark
  split
  · next e => subst i; simpa [show D v 0 = 0 from rfl] using fst
  next hi =>
    have bad : (t 0:ℤ) + D v j + D v i ∉ board v U t := by
      intro hx
      have := uniq _ (armRest v i).2 (by simpa using hx)
      have := (dSize h i).2.2 hi
      have := (dSize h j).1
      omega
    unfold col
    rw [ite_eq_right bad,add_zero,fst]

private lemma countBoard (h : Dry N m v U t) : (board v U t).card ≤ 4*m+9 := by
  have hm : (mainSet U).card ≤ 4*m := by
    refine card_image_le.trans (card_biUnion_le.trans ?_)
    simp [h.size]
  have ha : (auxSet v t).card ≤ 8 := by
    unfold auxSet
    repeat
      refine (card_insert_le _ _).trans (Nat.add_le_add ?_ (le_refl 1))
    simp
  have hu := (card_union_le _ _).trans (Nat.add_le_add hm ha)
  refine (card_insert_le _ _).trans ?_
  unfold core
  omega

theorem scatter {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Dry N m v U t) :
   let Z := board v U t
   Z.card ≤ 4*m+9 ∧
   (∀ x ∈ Z, ∀ d ∈ arms v, x+d-S v ∉ Z ∧ x+d+S v ∉ Z) ∧
   (∀ y : ℤ, (∑ i, mark Z v i y) ≤ 2) ∧
   (∀ i : Fin 4, i ≠ 3 → ∀ y : ℤ, mark Z v i y ≤ 1) ∧
   ∀ i j : Fin 4, mark Z v i ((t 0:ℤ) + D v j) = if i=j then 1 else 0 := by
  refine ⟨countBoard h,?_,colSum h,singleCol h,anchorCol h⟩
  intro x hx d hd
  exact ⟨noShift h hx hd (Or.inl rfl),by simpa using noShift h hx hd (Or.inr rfl)⟩

end StarAP
