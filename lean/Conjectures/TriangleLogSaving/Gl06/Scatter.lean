import Conjectures.TriangleLogSaving.Gl06.Board

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG

variable {N : ℕ} {v : V} {U : Finset ℕ}

private def gap (v : V) (j : Fin 6) := ![0,0,diff v 0,diff v 1,diff v 2,diff v 3] j

private lemma gapSize (h : Dry N v U) (j : Fin 6) :
    0 ≤ gap v j ∧ 3*gap v j ≤ S v := by
  have := h.ds
  fin_cases j <;> simp [gap,diff] <;> omega

private lemma dSize (h : Dry N v U) (i : Fin 4) : 0 < D v i ∧ 6*D v i < S v := by
  have := h.ds
  fin_cases i <;> simp <;> omega

private lemma gapNe (h : Dry N v U) (j : Fin 6) (i : Fin 4) (hi : i ≠ 3) :
    gap v j ≠ 2*D v i := by
  have := h.ds
  fin_cases j <;> fin_cases i <;> simp [gap,diff] at * <;> omega

private lemma rowInfo (v : V) (i : Fin 10) (hi : 1 ≤ i) :
    0 < groupOf i ∧ (row v i = X v (groupOf i) ∨
      row v i = X v (groupOf i) + gap v (groupOf i)) := by
  fin_cases i <;> simp [row,extra,groupOf,gap] at *

private def PairAt (v : V) (i : Fin 6) (x : ℤ) :=
  x = X v i ∨ x = X v i + gap v i

private lemma boardCase {x : ℤ} (hx : x ∈ board v U) :
    x ∈ mainSet U ∨ ∃ i : Fin 6, 0 < i ∧ PairAt v i x := by
  rcases mem_insert.mp hx with rfl | hx
  · exact Or.inr ⟨1,by decide,Or.inl (by simp [row,extra,groupOf])⟩
  rcases mem_union.mp hx with h | h
  · exact Or.inl h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact Or.inr ⟨groupOf j, rowInfo v j (by have := mem_Icc.mp hj; omega)⟩

-- Cast image identification as in our GR05 NoRep.
private lemma mainCast (U : Finset ℕ) : mainSet U = U.image (fun x : ℕ => (x:ℤ)) := by
  ext y
  simp [mainSet,Finset.bind_def]

private lemma mainFar (h : Dry N v U) {x : ℤ} (hx : x ∈ mainSet U)
    {i : Fin 6} (hi : 0 < i) : x + 4*S v < X v i := by
  rw [mainCast] at hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (h.boundsU z hz).2.2 i hi

private lemma sameGroup (h : Dry N v U) {i j : Fin 6} {x y : ℤ}
    (hx : PairAt v i x) (hy : PairAt v j y) (hc : |x-y| ≤ 2*S v) : i = j := by
  rw [abs_le] at hc
  have a := gapSize h i
  have b := gapSize h j
  rcases lt_trichotomy i j with hlt|he|hgt
  · have := h.sep _ _ hlt
    unfold PairAt at *
    omega
  · exact he
  · have := h.sep _ _ hgt
    unfold PairAt at *
    omega

private lemma rowsInj (h : Dry N v U) {i j : Fin 10} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : row v i = row v j) : i = j := by
  have hs := h.ds
  have eq := sameGroup h (i := groupOf i) (j := groupOf j) (x := row v i) (y := row v j)
    (rowInfo v i hi).2 (rowInfo v j hj).2 (by rw [abs_le]; omega)
  have ex : extra v i = extra v j := by
    unfold row at he
    rw [eq] at he
    exact add_left_cancel he
  have info (k : Fin 10) (hk : 1 ≤ k) :
      (groupOf k).val * 2 = k.val + 1 ∧ extra v k > 0 ∨
      (groupOf k).val * 2 = k.val + 2 ∧ extra v k = 0 ∨ k = 1 := by
    fin_cases k <;> simp [groupOf,extra,diff] at hk ⊢ <;> omega
  have a := info i hi
  have b := info j hj
  have c : (groupOf 1).val = 1 := rfl
  have d : extra v 1 = 0 := rfl
  rcases a with a|a|rfl <;> rcases b with b|b|rfl <;> omega

private lemma rowNotMain (h : Dry N v U) {i : Fin 10} (hi : 1 ≤ i) :
    row v i ∉ mainSet U := by
  intro hx
  obtain ⟨a,b⟩ := rowInfo v i hi
  have := mainFar h hx a
  have := gapSize h (groupOf i)
  omega

private lemma countBoard (h : Dry N v U) :
    row v 1 ∉ core v U ∧ (board v U).card = U.card + 9 := by
  have hn : row v 1 ∉ core v U := by
    intro he
    rcases mem_union.mp he with he | he
    · exact rowNotMain h le_rfl he
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    have := mem_Icc.mp hj
    have := rowsInj h (by omega) le_rfl he
    omega
  have dis : Disjoint (mainSet U) (smallSet v) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact rowNotMain h (by have := mem_Icc.mp hj; omega) hx
  refine ⟨hn,?_⟩
  rw [board,card_insert_of_notMem hn,core,card_union_of_disjoint dis, mainCast,
    card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x:ℤ)) from Int.ofNat_injective), smallSet,card_image_of_injOn]
  · rw [show (Icc 2 (9 : Fin 10)).card = 8 by decide]
  · intro i hi j hj
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    exact rowsInj h (by omega) (by omega)

private lemma armSize (h : Dry N v U) {a : ℤ} (ha : a ∈ arms v) :
    -S v < 6*a ∧ 6*a < S v := by
  rcases mem_union.mp ha with ha|ha <;> obtain ⟨i,_,rfl⟩ := mem_image.mp ha <;>
    have := dSize h i <;> omega

private lemma restSize (h : Dry N v U) {a : ℤ} (ha : a ∈ rest v) :
    -S v ≤ a ∧ a ≤ S v := by
  have := h.ds
  rcases mem_insert.mp ha with rfl|ha
  · omega
  rcases mem_insert.mp ha with rfl|ha
  · omega
  have := armSize h ha
  omega

private lemma touch (h : Dry N v U) {x y a b : ℤ} (hx : x ∈ board v U) (hy : y ∈ board v U)
    (ha : a ∈ rest v) (hb : b ∈ rest v) (he : x+a = y+b) :
    a = b ∨ ∃ i : Fin 6, 0 < i ∧ PairAt v i x ∧ PairAt v i y := by
  have := restSize h ha
  have := restSize h hb
  rcases boardCase hx with hx|⟨i,hi,hx⟩ <;> rcases boardCase hy with hy|⟨j,hj,hy⟩
  · rw [mainCast] at hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    have := h.separate u hu w hw a ha b hb he
    omega
  · have := mainFar h hx hj
    have := gapSize h j
    unfold PairAt at hy
    omega
  · have := mainFar h hy hi
    have := gapSize h i
    unfold PairAt at hx
    omega
  · have eq := sameGroup h hx hy (by rw [abs_le]; omega)
    subst j
    exact Or.inr ⟨i,hi,hx,hy⟩

private lemma noShift (h : Dry N v U) {x : ℤ} (hx : x ∈ board v U) {a : ℤ} (ha : a ∈ arms v)
    {b : ℤ} (hb : b = S v ∨ b = -S v) : x+a-b ∉ board v U := by
  intro hy
  have ha' : a ∈ rest v := by simp [rest,ha]
  have hb' : b ∈ rest v := by simp [rest]; tauto
  have := armSize h ha
  rcases touch h hx hy ha' hb' (sub_add_cancel _ _).symm with he|⟨i,_,hi,hj⟩
  · omega
  have := gapSize h i
  unfold PairAt at *
  omega

private lemma armRest (v : V) (i : Fin 4) : D v i ∈ rest v ∧ -D v i ∈ rest v := by
  have h1 : D v i ∈ univ.image (D v) := mem_image_of_mem _ (mem_univ i)
  have h2 : -D v i ∈ univ.image (fun j => -D v j) := mem_image_of_mem _ (mem_univ i)
  simp only [rest, arms, mem_insert, mem_union]
  tauto

private lemma singleCol (h : Dry N v U) (i : Fin 4) (hi : i ≠ 3) (y : ℤ) :
    col (board v U) (D v i) y ≤ 1 := by
  unfold col
  split_ifs with ha hb hb <;> norm_num
  have := dSize h i
  rcases touch h ha hb (armRest v i).1 (armRest v i).2 (by ring) with he|⟨j,_,hj,hk⟩
  · omega
  have := gapNe h j i hi
  have := gapSize h j
  unfold PairAt at *
  omega

private lemma dMono (h : Dry N v U) : StrictMono (D v) := by
  intro i j hij
  have := h.ds
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma contacts (h : Dry N v U) (y : ℤ) :
    ((arms v).filter fun a => y-a ∈ board v U).card ≤ 2 := by
  let A := (arms v).filter fun a => y-a ∈ board v U
  have hit {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) :
      a = b ∨ ∃ i : Fin 6, 0 < i ∧ PairAt v i (y-a) ∧ PairAt v i (y-b) := by
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨hb,hy⟩ := mem_filter.mp hb
    exact touch h hx hy (by simp [rest,ha]) (by simp [rest,hb]) (by ring)
  by_cases hn : A.card ≤ 1
  · exact hn.trans (by decide)
  rw [card_le_one] at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,he⟩ := hn
  obtain ⟨i,_,hi,_⟩ := (hit ha hb).resolve_left he
  suffices A ⊆ {y-X v i,y-(X v i + gap v i)} from (card_le_card this).trans card_le_two
  intro c hc
  have p : PairAt v i (y-c) := by
    rcases hit ha hc with rfl|⟨j,_,hj,hc'⟩
    · exact hi
    have eq := sameGroup h hi hj (by have := h.ds; rw [abs_le]; omega)
    rwa [eq]
  simp only [mem_insert,mem_singleton]
  unfold PairAt at p
  omega

private lemma colSum (h : Dry N v U) (y : ℤ) :
    (∑ i, col (board v U) (D v i) y) ≤ 2 := by
  have dis : Disjoint (univ.image (D v)) (univ.image (fun j => -D v j)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    have := dSize h i
    have := dSize h j
    omega
  have eq : (∑ i, col (board v U) (D v i) y) =
      ∑ a ∈ arms v, if y-a ∈ board v U then (1:ℝ) else 0 := by
    rw [arms,sum_union dis,sum_image ((dMono h).injective.injOn),
      sum_image (show Set.InjOn (fun j => -D v j) ↑(univ : Finset (Fin 4)) from
        fun _ _ _ _ he => (dMono h).injective (neg_injective he))]
    simp only [col,sum_add_distrib,sub_neg_eq_add]
  rw [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast contacts h y

private lemma anchorCol (h : Dry N v U) (i j : Fin 4) :
    col (board v U) (D v i) (row v 1 + D v j) = if i=j then 1 else 0 := by
  have hz : row v 1 ∈ board v U := mem_insert_self _ _
  have uniq (a : ℤ) (ha : a ∈ rest v) (hx : row v 1 + D v j - a ∈ board v U) : D v j = a := by
    rcases touch h hz hx (armRest v j).1 ha (sub_add_cancel _ _).symm with he|⟨k,_,hk,ht⟩
    · exact he
    have hp : PairAt v 1 (row v 1) := Or.inl (by simp [row,extra,groupOf])
    have eq := sameGroup h hp hk (by have := h.ds; rw [abs_le]; omega)
    subst k
    have hg : gap v 1 = 0 := rfl
    unfold PairAt at *
    omega
  have bad : row v 1 + D v j + D v i ∉ board v U := by
    intro hx
    have := uniq _ (armRest v i).2 (by simpa using hx)
    have := dSize h i
    have := dSize h j
    omega
  unfold col
  rw [ite_eq_right bad,add_zero]
  by_cases he : i = j
  · subst i
    simp [hz]
  have hn : row v 1 + D v j - D v i ∉ board v U :=
    fun hx => he ((dMono h).injective (uniq _ (armRest v i).1 hx).symm)
  simp [hn,he]

theorem scatter {N : ℕ} {v : V} {U : Finset ℕ} (h : Dry N v U) :
    let Z := board v U
    row v 1 ∉ core v U ∧ Z.card = U.card + 9 ∧
    (∀ x ∈ Z, 108*(N:ℤ) ≤ 10*x ∧ 10*x ≤ 115*(N:ℤ)) ∧
    (∀ x ∈ Z, ∀ d ∈ arms v, x+d-S v ∉ Z ∧ x+d+S v ∉ Z) ∧
    (∀ y : ℤ, (∑ i, col Z (D v i) y) ≤ 2) ∧
    (∀ i : Fin 4, i ≠ 3 → ∀ y : ℤ, col Z (D v i) y ≤ 1) ∧
    ∀ i j : Fin 4, col Z (D v i) (row v 1 + D v j) = if i=j then 1 else 0 := by
  refine ⟨(countBoard h).1,(countBoard h).2,?_,?_,colSum h,singleCol h,anchorCol h⟩
  · intro x hx
    rcases boardCase hx with hm|⟨i,_,hi⟩
    · rw [mainCast] at hm
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
      have := h.boundsU z hz
      omega
    have := h.xx i
    have := h.ss
    have := gapSize h i
    unfold PairAt at hi
    omega
  · intro x hx d hd
    exact ⟨noShift h hx hd (Or.inl rfl),by simpa using noShift h hx hd (Or.inr rfl)⟩

end SpanG
