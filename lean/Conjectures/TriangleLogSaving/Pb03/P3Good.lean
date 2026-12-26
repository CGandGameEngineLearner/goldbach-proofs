import Conjectures.TriangleLogSaving.Pb03.P3Base
import Conjectures.TriangleLogSaving.Ox02.Quads
import Conjectures.TriangleLogSaving.Ox04.Lower

/- Adapted from Os04.Fit and Ox04.Member in goldbach-proofs, Apache-2.0.
   The four additional pairs have their own computed crossing masks.
   The initial ten rows and the bisectable quartet use Ox04 and Ox02. -/
namespace P3
open F Finset OX4
open scoped Classical

private def pairs : Finset (ℕ × ℕ) :=
  {(2^37 + 2^43, 0x1040000000200200000000000000000000000180005),
   (2^30 + 2^63, 0x408000800000080000000000000000000000c8200),
   (2^29 + 2^50, 0x2102004000000000000000000000000000c0a),
   (2^37 + 2^53, 0x1000200100000000000000080000000000000501400)}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private lemma checked :
    pairs.image (fun p => paint p.1) = more ∧
    ∀ p ∈ pairs, p.1 < 2^171 ∧ lawWt p.1 ≤ 85 ∧
      (∀ m ∈ lawMasks, lawWt (p.1 &&& m) % 2 = 0) ∧
      Shield.tri p.2 = false ∧
      ∀ i ∈ I \ L, F.code i ≠ p.1 ∧ F.code i ≠ (p.1 ^^^ F.full) ∧
        (p.2.testBit i = true ∨ Shield.cut (F.code i) p.1 = false) := by
  decide +kernel

private lemma absent {a : ℕ} (ha : a < 2^171)
    (h : ∀ i ∈ I \ L, F.code i ≠ a ∧ F.code i ≠ (a ^^^ F.full)) :
    paint a ∉ B ∧ D \ paint a ∉ B := by
  have he (i : ℕ) (u : ℕ) (hu : ∀ x, 171 ≤ x → u.testBit x = false)
      (hr : r i = paint u) : F.code i = u := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 171
    · have hh : x ∈ r i ↔ x ∈ paint u := by rw [hr]
      have hd : x ∈ D := mem_range.mpr hx
      exact Bool.eq_iff_iff.mpr (by simpa [r,paint,hd] using hh)
    · rw [hu x (by omega), F.code, Nat.testBit_mod_two_pow]
      simp [hx]
  have hz (x : ℕ) (hx : 171 ≤ x) : a.testBit x = false :=
    Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hx))
  constructor
  · intro hm
    obtain ⟨i,hi,hb⟩ := mem_image.mp hm
    exact (h i hi).1 (he i _ hz hb)
  · intro hm
    obtain ⟨i,hi,hb⟩ := mem_image.mp hm
    apply (h i hi).2
    apply he
    · intro x hx
      rw [Nat.testBit_xor,hz x hx,F.full,Nat.testBit_two_pow_sub_one]
      simp [show ¬ x < 171 by omega]
    · rw [hb]
      ext x
      by_cases hd : x ∈ D
      · have ht : F.full.testBit x = true := by
          rw [F.full,Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (mem_range.mp hd)
        simp [paint,Nat.testBit_xor,ht,hd]
      · simp [paint,hd]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private lemma extras : more ⊆ E := by
  rw [← checked.1]
  intro C hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  obtain ⟨ha,hw,hm,ht,hr⟩ := checked.2 p hp
  obtain ⟨hb,hco⟩ := absent ha (fun i hi => ⟨(hr i hi).1,(hr i hi).2.1⟩)
  have hd : paint p.1 ⊆ D := filter_subset _ _
  have hs : small (paint p.1) := ⟨hd,hb,by rw [lawWt_eq]; exact hw⟩
  refine mem_filter.mpr ⟨mem_powerset.mpr hd,hs,?_,(free_iff hs).mpr
    (roof_clear _ _ hd hb hco ht ?_)⟩
  · rw [ok_iff_masks]
    intro m h
    rw [lawMeet,Nat.even_iff]
    exact hm m h
  · intro i hi h
    exact (hr i hi).2.2.resolve_right (by simp [Shield.mix_cut h])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem shape :
    stock ∈ stocks ∧ H.card = 14 ∧ OX2.Cases.valid 5 0 = true := by
  simp only [stocks,mem_product,mem_filter]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem good : H ⊆ E ∧ H.card = 14 ∧ sep (B ∪ H) ∧ ¬free (B ∪ H) ∧ fullRank (B ∪ H) := by
  have hf : coreTen ∈ OX4.family := (lower (k := 5) (by decide) shape.1).1
  obtain ⟨_,⟨sub,_,separated⟩,rank⟩ := mem_filter.mp hf
  have moreRows : B ∪ coreTen ⊆ B ∪ H :=
    union_subset_union (Subset.refl B) (fun _ h => mem_union_left _ h)
  have le (t : ℕ × ℕ × ℕ × ℕ) : count (B ∪ coreTen) t ≤ count (B ∪ H) t :=
    card_le_card (filter_subset_filter _ moreRows)
  refine ⟨union_subset sub extras, shape.2.1, ⟨?_,?_⟩, ?_, ?_⟩
  · exact fun t ht he => (separated.1 t ht he).trans (le t)
  · exact fun t ht he => (separated.2 t ht he).trans (le t)
  · have inc : B ∪ couple 5 ⊆ B ∪ coreTen :=
      union_subset_union (Subset.refl B) (fun _ h => mem_union_left _ h)
    have witness := quads_mono (inc.trans moreRows) (OX2.Cases.realizes shape.2.2)
    exact fun h => (show (quads (B ∪ H)).Nonempty from ⟨_, witness⟩).ne_empty h
  · exact fun d h => rank d (fun C hc => h C (moreRows hc))

end P3
