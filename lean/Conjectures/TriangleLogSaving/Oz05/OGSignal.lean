import Conjectures.TriangleLogSaving.Oz05.OGClose
import Conjectures.TriangleLogSaving.Oz05.OGClass

/- The bit-extensionality argument is adapted from Ou01.Table,
   Apache-2.0, for the joint 223-label table. -/
namespace OZG
open Finset

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
theorem codes_ok : (I.image code).card = I.card ∧ ∀ i ∈ I,
    code i < 2^171 ∧ 0 < (row i).card ∧ (row i).card < 171 := by decide +kernel

theorem inj : Set.InjOn row (I : Set ℕ) := by
  intro i hi j hj e
  apply card_image_iff.mp codes_ok.1 hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x ∈ D
  · apply Bool.eq_iff_iff.mpr
    have h (u : ℕ) : (code u).testBit x = true ↔ x ∈ row u :=
      ⟨fun t => mem_row.mpr ⟨hx,t⟩,fun t => (mem_row.mp t).2⟩
    rw [h i,h j,e]
  · have hx' : 171 ≤ x := le_of_not_gt (mt mem_range.mpr hx)
    have h (u : ℕ) (hu : u ∈ I) : (code u).testBit x = false :=
      Nat.testBit_eq_false_of_lt ((codes_ok.2 u hu).1.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hx'))
    rw [h i hi,h j hj]


def indexOfRow (b k i : ℕ) := if i < 183 then label b i else 181+k

variable {b k i j : ℕ}

lemma ix_ok (hk : k < 42) (i : ℕ) : indexOfRow b k i ∈ I := by
  rw [I,mem_range,indexOfRow,label]
  split_ifs <;> omega

lemma ix_old (b k : ℕ) (hi : i < 181) : indexOfRow b k i = i := by
  rw [indexOfRow,ite_eq_left (by omega : i < 183),label,ite_eq_left hi]

lemma ix_inj (hb : b ∈ range 3) (hk : k ∈ candidate b)
    (hi : i < 184) (hj : j < 184) (h : indexOfRow b k i = indexOfRow b k j) : i = j := by
  obtain ⟨_,ne,ne'⟩ := range_fix b hb k hk
  have form (x : ℕ) :
      indexOfRow b k x = if x < 181 then x else if x = 181 then 181 + Z4.first b
          else if x = 182 then 181 + Z4.second b else 181 + k := by
    unfold indexOfRow label Z4.first Z4.second
    split_ifs <;> omega
  have ds : Z4.first b ≠ Z4.second b := by
    unfold Z4.first Z4.second
    split_ifs <;> omega
  rw [form i,form j] at h
  split_ifs at h <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma ix_rows (hb : b ∈ range 3) (hk : k ∈ candidate b) :
    (range 184).image (fun i => row (indexOfRow b k i)) = PairErasure.M ∪ Z4.pack b k := by
  have map : (range 181).image (fun i => row (indexOfRow b k i)) = PairErasure.M := by
    apply image_congr
    intro i hi
    change row (indexOfRow b k i) = PairErasure.row i
    rw [ix_old _ _ (mem_range.mp hi),old_row (mem_range.mp hi)]
  have a : row (indexOfRow b k 181) = OW02.w (Z4.first b) := by
    rw [← repair_row (Z4.first b) (by unfold Z4.first; split <;> decide)]
    unfold indexOfRow label Z4.first
    split_ifs <;> first | rfl | omega
  have c : row (indexOfRow b k 182) = OW02.w (Z4.second b) := by
    rw [← repair_row (Z4.second b) (by unfold Z4.second; split <;> decide)]
    unfold indexOfRow label Z4.second
    split_ifs <;> first | rfl | omega
  have g : row (indexOfRow b k 183) = OW02.w k :=
    repair_row k (mem_range.mpr (range_fix b hb k hk).1)
  rw [show range 184 = insert 183 (insert 182 (insert 181 (range 181))) by
    rw [← range_add_one,← range_add_one,← range_add_one],
    image_insert,image_insert,image_insert,a,c,g,map]
  ext U
  simp only [Z4.pack,Z4.pair,mem_insert,mem_union,mem_singleton]
  constructor
  · rintro (j|j|j|j)
    · exact Or.inr (Or.inl j)
    · exact Or.inr (Or.inr (Or.inr j))
    · exact Or.inr (Or.inr (Or.inl j))
    · exact Or.inl j
  · rintro (j|j|j|j)
    · exact Or.inr (Or.inr (Or.inr j))
    · exact Or.inl j
    · exact Or.inr (Or.inr (Or.inl j))
    · exact Or.inr (Or.inl j)

theorem mass (w v : ℕ → ℝ) (hw : good w) (hv : good v) :
    good (fun x => w x + v x) := by
  constructor
  · intro x hx
    exact add_nonneg (hw.1 _ hx) (hv.1 _ hx)
  · refine hw.2.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv.1 x hx)⟩

theorem strong_table (hb : b ∈ range 3) (hk : k ∈ candidate b)
    (root : ∀ i < 183, rootTest b (checkSupport b) i = true) : strong (Z4.pack b k) := by
  have h42 := (range_fix b hb k hk).1
  intro C hC w v hw hv hs
  rw [← ix_rows hb hk] at hC
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hC
  let e := indexOfRow b k a
  let d := fun x => w x - v x
  let m := fun x => w x + v x
  have he : e ∈ I := ix_ok h42 _
  have hide : ∀ i < 184, indexOfRow b k i ≠ e →
      lin d (indexOfRow b k i) ≠ 0 → lin m (indexOfRow b k i) = 0 := by
    intro i hi hn hd
    let j := indexOfRow b k i
    have nrow : row j ≠ row e := fun eq => hn (inj (ix_ok h42 _) he eq)
    have inside : row j ∈ PairErasure.M ∪ Z4.pack b k := by
      rw [← ix_rows hb hk]
      exact mem_image_of_mem _ (mem_range.mpr hi)
    have sq := hs _ (mem_erase.mpr ⟨nrow,inside⟩)
    change PairErasure.obs (row j) (fun x => w x - v x) ≠ 0 at hd
    change PairErasure.obs (row j) (fun x => w x + v x) = 0
    rw [PairErasure.obs_minus] at hd
    rw [PairErasure.obs_plus]
    exact (mul_eq_zero.mp ((sq_sub_sq _ _).symm.trans (sub_eq_zero.mpr sq))).resolve_right hd
  have sc : Scene e m d := by
    refine ⟨mass w v hw hv,?_,?_⟩
    · intro x hx hn
      dsimp [d] at hn
      dsimp [m]
      have p := hw.1 _ hx
      have q := hv.1 _ hx
      by_contra h
      apply hn
      linarith
    · intro i hi
      obtain ⟨hne,ht⟩ := mem_erase.mp hi
      have lt : i < 181 := mem_range.mp ht
      have u := hide i (by omega)
      rw [ix_old b k lt] at u
      exact u hne
  have alive (i : ℕ) (hi : i < 184) (hne : i ≠ a) (hd : lin d (indexOfRow b k i) ≠ 0) :
      indexOfRow b k i ∈ active e m d := by
    have ne : indexOfRow b k i ≠ e := fun eq => hne (ix_inj hb hk hi (mem_range.mp ha) eq)
    exact mem_active.mpr ⟨⟨mem_erase.mpr ⟨ne,ix_ok h42 _⟩,hide i hi ne hd⟩,hd⟩
  have sol := no_hidden hb hk h42 root he sc (mem_range.mp ha)
    (by
      intro i hi ne
      have u := alive i (by omega) ne
      rw [indexOfRow,ite_eq_left hi] at u
      exact u)
    (fun ne => alive 183 (by decide) (Ne.symm ne))
  exact fun x hx => sub_eq_zero.mp (sol x hx)

end OZG
