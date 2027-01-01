import Mathlib
open Finset
namespace Kernel92
variable {Y : Type} [DecidableEq Y]

/-- Each row accessible under the budget avoids its witness and all
earlier rows meet that witness. Only slots observed in this sample count. -/
def Accessible (R : Finset ℕ) (E W : ℕ → Finset Y) (q : ℕ) : Prop :=
  ∀ i ∈ R, (W i).card ≤ q ∧ Disjoint (E i) (W i) ∧
    ∀ j ∈ R, j < i → ∃ x ∈ E j, x ∈ W i

omit [DecidableEq Y] in
theorem sparse (R I : Finset ℕ) (E W : ℕ → Finset Y) (q : ℕ)
    (a : Accessible R E W q) (sub : I ⊆ R)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ E i, x ∈ E j →
      ∀ t ∈ I, x ∈ E t) : I.card ≤ q+1 := by
  by_cases h : I.Nonempty
  · obtain ⟨i,hi,top⟩ := exists_max_image I id h
    obtain ⟨sz,dis,hit⟩ := a i (sub hi)
    have ex : ∀ j ∈ I.erase i, ∃ x ∈ E j, x ∈ W i := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact hit j (sub hj) (lt_of_le_of_ne (top j hj) ne)
    choose f hf using ex
    have small : (I.erase i).card ≤ (W i).card := by
      rw [← card_attach (s := I.erase i)]
      apply card_le_card_of_injOn (fun j : ↥(I.erase i) => f j.val j.property)
      · intro j _
        exact (hf _ j.property).2
      intro j _ l _ eq
      apply Subtype.ext
      by_contra ne
      change f j.val j.property = f l.val l.property at eq
      have ep : f j.val j.property ∈ E l.val := by rw [eq]; exact (hf _ l.property).1
      have y := sep _ (mem_erase.mp j.property).2 _ (mem_erase.mp l.property).2 ne
        _ (hf _ j.property).1 ep i hi
      exact disjoint_left.mp dis y (hf _ j.property).2
    rw [card_erase_of_mem hi] at small
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem bounded (R : Finset ℕ) (E W : ℕ → Finset Y) (q : ℕ)
    (a : Accessible R E W q) (two : ∀ i ∈ R, (E i).card ≤ 2) :
    R.card ≤ 2*(q+1)*(q+1)+1 := by
  have neq : ∀ i ∈ R, ∀ j ∈ R, i < j → ¬ E i ⊆ E j := by
    intro i hi j hj lt s
    obtain ⟨x,xi,xw⟩ := (a j hj).2.2 i hi lt
    exact disjoint_left.mp (a j hj).2.1 (s xi) xw
  let F := fun x : Y => R.filter fun i => x ∈ E i
  have fan : ∀ x, (F x).card ≤ q+1 := by
    intro x
    apply sparse R (F x) E W q a (filter_subset _ _)
    intro i hi j hj ne y yi yj t ht
    by_cases eq : x = y
    · exact eq ▸ (mem_filter.mp ht).2
    obtain ⟨ir,xi⟩ := mem_filter.mp hi
    obtain ⟨jr,xj⟩ := mem_filter.mp hj
    have pair : ∀ l ∈ R, x ∈ E l → y ∈ E l → E l = {x,y} := by
      intro l hl xl yl
      symm
      apply eq_of_subset_of_card_le
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl|rfl <;> assumption
      simpa [eq] using two l hl
    have same : E i = E j := (pair i ir xi yi).trans (pair j jr xj yj).symm
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact False.elim (neq i ir j jr lt same.subset)
    · exact False.elim (neq j jr i ir gt same.symm.subset)
  let good := fun I : Finset ℕ => ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)
  classical
  let opts := R.powerset.filter good
  have no : opts.Nonempty := ⟨∅,by simp [opts,good]⟩
  obtain ⟨I,hI,large⟩ := exists_max_image opts Finset.card no
  obtain ⟨ir,pair⟩ := mem_filter.mp hI
  have sub : I ⊆ R := mem_powerset.mp ir
  have bound := sparse R I E W q a sub (by
    intro i hi j hj ne x xi xj
    exact False.elim (disjoint_left.mp (pair i hi j hj ne) xi xj))
  have matched : ∀ i ∈ R, i ∉ I → ∃ j ∈ I, ¬ Disjoint (E i) (E j) := by
    intro i hi ni
    by_contra! bad
    have add : insert i I ∈ opts := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hi sub),?_⟩
      intro j hj l hl ne
      rcases mem_insert.mp hj with hj'|hj'
      · subst j
        rcases mem_insert.mp hl with hl'|hl'
        · exact False.elim (ne hl'.symm)
        · exact bad _ hl'
      · rcases mem_insert.mp hl with hl'|hl'
        · subst l
          exact (bad _ hj').symm
        · exact pair _ hj' _ hl' ne
    have h := large _ add
    rw [card_insert_of_notMem ni] at h
    omega
  have small : (I.biUnion E).card ≤ 2*(q+1) := by
    apply card_biUnion_le.trans
    have z := sum_le_sum (s := I) (f := fun i => (E i).card) (g := fun _ => 2)
      (fun i hi => two i (sub hi))
    simp only [sum_const, smul_eq_mul] at z
    omega
  let Z := R.filter fun i => E i = ∅
  have zs : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with lt|eq|gt
    · exact False.elim (neq i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 lt
        (by rw [(mem_filter.mp hi).2]; simp))
    · exact eq
    · exact False.elim (neq j (mem_filter.mp hj).1 i (mem_filter.mp hi).1 gt
        (by rw [(mem_filter.mp hj).2]; simp))
  have all : R ⊆ ((I.biUnion E).biUnion F) ∪ Z := by
    intro i hi
    by_cases z : E i = ∅
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,z⟩)
    apply mem_union_left
    by_cases inn : i ∈ I
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr z
      exact mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨i,inn,hx⟩,mem_filter.mpr ⟨hi,hx⟩⟩
    obtain ⟨j,hj,nd⟩ := matched i hi inn
    obtain ⟨x,xi,xj⟩ := not_disjoint_iff.mp nd
    exact mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨j,hj,xj⟩,mem_filter.mpr ⟨hi,xi⟩⟩
  have fb : ((I.biUnion E).biUnion F).card ≤ 2*(q+1)*(q+1) := by
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right (q+1) small)
    simpa using sum_le_sum (s:=I.biUnion E) (f:=fun x => (F x).card)
      (g:=fun _ => q+1) (fun x _ => fan x)
  exact (card_le_card all).trans ((card_union_le _ _).trans (Nat.add_le_add fb zs))



end Kernel92

set_option maxHeartbeats 2000000 in
theorem Conjectures.SampleCompression.FirstRowSafeRestriction : (by
  classical
  exact ∀ (Y : Type) [DecidableEq Y] (R : Finset ℕ) (E : ℕ → Finset Y)
    (q z : ℕ), z ∈ R → E z = ∅ → (∀ i ∈ R, (E i).card ≤ 2) →
    ∃ T ⊆ R, z ∈ T ∧ T.card ≤ 2*(q+1)*(q+1)+2 ∧
      ∀ (U : Finset Y), U.card ≤ q → ∀ i : ℕ,
        (i ∈ R ∧ Disjoint (E i) U ∧ ∀ j ∈ R, j < i → ¬ Disjoint (E j) U) ↔
        (i ∈ T ∧ Disjoint (E i) U ∧ ∀ j ∈ T, j < i → ¬ Disjoint (E j) U)) := by
  classical
  intro Y _ R E q z hz _ two
  let L := R.filter fun i => ∃ W : Finset Y, W.card ≤ q ∧ Disjoint (E i) W ∧
      ∀ j ∈ R, j < i → ¬ Disjoint (E j) W
  have sub : L ⊆ R := Finset.filter_subset _ _
  have witnesses : ∀ i, ∃ W : Finset Y, i ∈ L → W.card ≤ q ∧ Disjoint (E i) W ∧
      ∀ j ∈ R, j < i → ¬ Disjoint (E j) W := by
    intro i
    by_cases h : i ∈ L
    · obtain ⟨W,hw⟩ := (Finset.mem_filter.mp h).2
      exact ⟨W,fun _ => hw⟩
    exact ⟨∅,fun p => (h p).elim⟩
  choose W hW using witnesses
  have acc : Kernel92.Accessible L E W q := by
    intro i hi
    exact ⟨(hW i hi).1,(hW i hi).2.1,fun j hj lt =>
      Finset.not_disjoint_iff.mp ((hW i hi).2.2 j (sub hj) lt)⟩
  have b := Kernel92.bounded L E W q acc (fun i h => two i (sub h))
  let T := insert z L
  have sr : T ⊆ R := Finset.insert_subset hz sub
  refine ⟨T,sr,Finset.mem_insert_self _ _,?_,?_⟩
  · exact (Finset.card_insert_le z L).trans (by omega)
  intro U sz i
  constructor
  · rintro ⟨ri,di,h⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ri,U,sz,di,h⟩),
      di,fun j hj => h j (sr hj)⟩
  rintro ⟨ti,di,h⟩
  refine ⟨sr ti,di,?_⟩
  intro j hj lt dj
  let Z := R.filter (fun t => Disjoint (E t) U)
  have mj : j ∈ Z := Finset.mem_filter.mpr ⟨hj,dj⟩
  have ne : Z.Nonempty := ⟨j,mj⟩
  obtain ⟨rr,dd⟩ := Finset.mem_filter.mp (Z.min'_mem ne)
  have hl : Z.min' ne ∈ L := Finset.mem_filter.mpr ⟨rr,U,sz,dd,fun t rt ht dt =>
    (not_lt.mpr (Z.min'_le t (Finset.mem_filter.mpr ⟨rt,dt⟩))) ht⟩
  exact h _ (Finset.mem_insert_of_mem hl) (lt_of_le_of_lt (Z.min'_le j mj) lt) dd
