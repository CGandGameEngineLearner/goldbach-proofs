import Conjectures.TriangleLogSaving.Ov02.Counts
import Conjectures.TriangleLogSaving.Ou02.Counts
import Conjectures.TriangleLogSaving.Ou02.Rank

namespace OV2
open Finset PairErasure

lemma mark_eq {A B : Finset ℕ} : OU02.mark A = OU02.mark B ↔ A = B := by
  constructor
  · intro h
    ext x
    rw [← OU02.mem_mark, ← OU02.mem_mark B,h]
  · exact congrArg _

lemma unequal_side {A B : Finset ℕ} :
    A ∩ B ≠ A ↔ (A \ B).Nonempty := by
  constructor
  · intro h
    by_contra hn
    apply h
    ext x
    rw [mem_inter]
    exact ⟨And.left, fun hx => ⟨hx, Classical.byContradiction fun h' =>
      hn ⟨x, mem_sdiff.mpr ⟨hx,h'⟩⟩⟩⟩
  · rintro ⟨x,hx⟩ he
    obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
    exact xb (mem_inter.mp (he.symm ▸ xa : x ∈ A ∩ B)).2

lemma crosses_iff {A B : Finset ℕ} :
    crosses (OU02.mark A) (OU02.mark B) = true ↔ meet A B := by
  have h : OU02.mark A &&& OU02.mark B = OU02.mark (A ∩ B) := by
    apply Nat.eq_of_testBit_eq
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and,Bool.and_eq_true,OU02.mem_mark,OU02.mem_mark,OU02.mem_mark,mem_inter]
  have hz : (0 : ℕ) = OU02.mark ∅ := by decide
  simp only [crosses, h, Bool.and_eq_true, bne_iff_ne, ne_eq, hz, mark_eq, meet,
    ← Finset.nonempty_iff_ne_empty, and_assoc]
  rw [show A ∩ B = B ↔ B ∩ A = B by rw [inter_comm]]
  exact and_congr_right fun _ => and_congr unequal_side unequal_side

def pack (p : ℕ × ℕ) := ({row p.1,row p.2} : Finset (Finset ℕ))

theorem edge_iff {i j : ℕ} : (i,j) ∈ edges ↔
    i ∈ fam ∧ j ∈ fam ∧ i < j ∧ meet (row i) (row j) := by
  rw [edges,mem_filter,mem_product]
  change (i ∈ fam ∧ j ∈ fam) ∧ i < j ∧ crosses (code i) (code j) = true ↔ _
  rw [and_assoc]
  refine and_congr_right fun hi => and_congr_right fun hj => and_congr_right fun _ => ?_
  rw [← (sizeMasks.1 _ (fam_sub hi)).2,← (sizeMasks.1 _ (fam_sub hj)).2,crosses_iff]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
lemma pack_inj : Set.InjOn pack (↑edges : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ hp ⟨k,l⟩ hq eq
  obtain ⟨hi,hj,hij,_⟩ := (edge_iff (i := i) (j := j)).mp hp
  obtain ⟨hk,hl,hkl,_⟩ := (edge_iff (i := k) (j := l)).mp hq
  have a : row i ∈ pack (k,l) := eq ▸ (show row i ∈ pack (i,j) from mem_insert_self _ _)
  have b : row j ∈ pack (k,l) := eq ▸ (show row j ∈ pack (i,j) from mem_insert_of_mem (mem_singleton_self _))
  simp only [pack,mem_insert,mem_singleton] at a b
  have x : i = k ∨ i = l :=
    a.imp (fun h => inj (fam_sub hi) (fam_sub hk) h) (fun h => inj (fam_sub hi) (fam_sub hl) h)
  have y : j = k ∨ j = l :=
    b.imp (fun h => inj (fam_sub hj) (fam_sub hk) h) (fun h => inj (fam_sub hj) (fam_sub hl) h)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

lemma winner_inj : Set.InjOn OU02.winner (↑(range 42) : Set ℕ) := by
  apply card_image_iff.mp
  exact OU02.census.1.trans (card_range _).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
lemma loss_iff {p : ℕ × ℕ} (hp : p ∈ edges) {k : ℕ} :
    k ∈ losses p ↔ k ∈ range 42 ∧ meet (row p.1) (OU02.winner k) ∧
      meet (row p.2) (OU02.winner k) := by
  obtain ⟨hi,hj,_,_⟩ := (edge_iff (i := p.1) (j := p.2)).mp hp
  rw [losses,mem_filter,Bool.and_eq_true, ← (sizeMasks.1 _ (fam_sub hi)).2,
    ← (sizeMasks.1 _ (fam_sub hj)).2,crosses_iff,crosses_iff]

lemma size_bound {A : Finset ℕ} (ha : A ∈ M) : A ⊆ D ∧ A.card ≤ 56 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact ⟨row_sub i hi,(sizeMasks.1 _ hi).1⟩

lemma orig_pair : ({OU02.r 28,OU02.r 29} : Finset (Finset ℕ)) = pack (28,29) := by
  have h (i : ℕ) (hi : i ∈ core) : row i = OU02.r (label i) := by
    rw [same_row hi]
    ext x
    unfold orig OU02.r K.given
    rw [mem_filter,mem_filter]
    rfl
  exact congrArg₂ (fun A B : Finset ℕ => ({A,B} : Finset (Finset ℕ)))
    (h 28 (by decide)).symm (h 29 (by decide)).symm

end OV2
