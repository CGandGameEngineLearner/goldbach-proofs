import Conjectures.TriangleLogSaving.Oe02.HiGeometry

namespace OE.Hi
open Finset

variable {U Y : ℕ → ℕ} {S : Finset ℕ}

def HasPlane (Y : ℕ → ℕ) : Prop :=
  ∃ a b c d : ℕ, a ∈ Z Y ∧ b ∈ Z Y ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    c ∈ few Y 3 ∧ d ∈ few Y 4 ∧ Y c ≠ Y d ∧ (count (Y d) = 4 → count (Y c) ≤ 2)

def HasLine (Y : ℕ → ℕ) : Prop :=
  ∃ a b c d : ℕ, a ∈ Z Y ∧ a ≠ 0 ∧ b ∈ few Y 2 ∧ c ∈ few Y 2 ∧ Y b ≠ Y c ∧
    d ∈ few Y 3 ∧ Y d ≠ Y b ∧ Y d ≠ Y c ∧ Y d ≠ Y b ^^^ Y c

lemma few_mono {m n : ℕ} (Y : ℕ → ℕ) (hmn : m ≤ n) : few Y m ⊆ few Y n := by
  intro i hi
  obtain ⟨hi, hx, hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, hx, hn.trans hmn⟩

lemma singleton (h : Model U Y S) (i : ℕ) (hi : i < 16) (hc : count (Y i) = 1) :
    Y i = 2^164 := by
  obtain ⟨p, hp⟩ := card_eq_one.mp hc
  obtain ⟨_,he⟩ := h.lift i hi [p] (by simp) (by simp [hp])
  simp only [fold, List.foldr_cons, List.foldr_nil, Nat.xor_zero] at he
  have hp' : p ∈ I := h.ssub (h.sub i hi (by simp [hp]))
  have huniq : ∀ t ∈ I, ep t = 0 → t = 164 := by decide +kernel
  have ht := huniq p hp' he
  subst p
  apply support_eq (h.ybound i hi) (by decide)
  rw [hp]
  ext x
  simp only [support, I, mem_singleton, mem_filter, mem_range, Nat.testBit_two_pow,
    decide_eq_true_eq]
  omega

lemma out_of (h : Model U Y S) (f : Finset ℕ) (hs : f ⊆ L)
    (hl : (Z Y).card < f.card) (y : ℕ) : ∃ x ∈ f, Y x ≠ y := by
  by_contra! hh
  have le : f ⊆ L.filter (fun i => Y i = y) :=
    fun x hx => mem_filter.mpr ⟨hs hx, hh x hx⟩
  exact hl.not_ge ((card_le_card le).trans (fiber_count h y))

lemma line_count (h : Model U Y S) (hz : (Z Y).card = 2) :
    7 ≤ (few Y 3).card := by
  have hh : (∑ _i ∈ L, (4:ℕ)) ≤
      (∑ i ∈ L, count (Y i)) + 4 * (Z Y).card + 2 * (few Y 3).card +
        (L.filter (fun i => Y i = 2^164)).card := by
    simp only [Z, few, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hc := @count_pos U Y S h i (mem_range.mp hi)
    have hs := singleton h i (mem_range.mp hi)
    split_ifs <;> omega
  have H : (∑ _i ∈ L, (4:ℕ)) = 64 := by simp [L]
  have hf := fiber_count h (2^164)
  have ht := total_le h
  omega

lemma plane_count (h : Model U Y S) (hz : (Z Y).card ≤ 4) :
    5 ≤ (few Y 4).card := by
  have hh : (∑ _i ∈ L, (5:ℕ)) ≤
      (∑ i ∈ L, count (Y i)) + 5 * (Z Y).card + 4 * (few Y 4).card := by
    simp only [Z, few, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hc := @count_pos U Y S h i (mem_range.mp hi)
    split_ifs <;> omega
  have H : (∑ _i ∈ L, (5:ℕ)) = 80 := by simp [L]
  have ht := total_le h
  omega

lemma plane_count' (h : Model U Y S) (hz : (Z Y).card ≤ 4)
    (hs : ¬ (few Y 2).Nonempty) : 8 ≤ (few Y 3).card := by
  have hh : (∑ _i ∈ L, (4:ℕ)) ≤
      (∑ i ∈ L, count (Y i)) + 4 * (Z Y).card + (few Y 3).card := by
    simp only [Z, few, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hl : Y i ≠ 0 → 2 < count (Y i) :=
      fun he => lt_of_not_ge fun hc => hs ⟨i, mem_filter.mpr ⟨hi,he,hc⟩⟩
    split_ifs <;> omega
  have H : (∑ _i ∈ L, (4:ℕ)) = 64 := by simp [L]
  have ht := total_le h
  omega

lemma choose_line (h : Model U Y S) (hz : (Z Y).card = 2) : HasLine Y := by
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset ℕ).card < (Z Y).card by rw [hz]; decide)
  have h2 : 4 ≤ (few Y 2).card := by have := short_lb h; omega
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (few Y 2).card by omega)
  obtain ⟨c, hc, hbc⟩ := out_of h (few Y 2) (filter_subset _ _) (by omega) (Y b)
  let P (y : ℕ) := L.filter (fun i => Y i = y)
  have hf (y : ℕ) : (P y).card ≤ 2 := hz ▸ fiber_count h y
  have h4 : ((P (Y b) ∪ P (Y c)) ∪ P (Y b ^^^ Y c)).card < (few Y 3).card := by
    have h8 := line_count h hz
    have hu := card_union_le (P (Y b)) (P (Y c))
    have hv := card_union_le (P (Y b) ∪ P (Y c)) (P (Y b ^^^ Y c))
    have hb' := hf (Y b)
    have hc' := hf (Y c)
    have hd' := hf (Y b ^^^ Y c)
    omega
  obtain ⟨d, hd, hn⟩ := exists_mem_notMem_of_card_lt_card h4
  have hdL := (mem_filter.mp hd).1
  simp only [P, mem_union, mem_filter, hdL, true_and, not_or] at hn
  exact ⟨a,b,c,d,ha,by simpa using ha',hb,hc,Ne.symm hbc,hd,hn.1.1,hn.1.2,hn.2⟩

lemma choose_plane (h : Model U Y S) (hz : 3 ≤ (Z Y).card)
    (hz' : (Z Y).card ≤ 4) : HasPlane Y := by
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset ℕ).card < (Z Y).card by simp; omega)
  obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0,a} : Finset ℕ).card < (Z Y).card by
      have := card_insert_le 0 ({a} : Finset ℕ)
      rw [card_singleton] at this; omega)
  simp only [mem_insert, mem_singleton, not_or] at ha' hb'
  by_cases hs : (few Y 2).Nonempty
  · obtain ⟨c,hc⟩ := hs
    have h4 := plane_count h hz'
    obtain ⟨d,hd,hcd⟩ := out_of h (few Y 4) (filter_subset _ _) (by omega) (Y c)
    exact ⟨a,b,c,d,ha,hb,ha',hb'.1,Ne.symm hb'.2,few_mono Y (by decide : 2 ≤ 3) hc,
      hd,Ne.symm hcd,fun _ => (mem_filter.mp hc).2.2⟩
  · have h3 := plane_count' h hz' hs
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (few Y 3).card by omega)
    obtain ⟨d,hd,hcd⟩ := out_of h (few Y 3) (filter_subset _ _) (by omega) (Y c)
    refine ⟨a,b,c,d,ha,hb,ha',hb'.1,Ne.symm hb'.2,hc,few_mono Y (by decide : 3 ≤ 4) hd,
      Ne.symm hcd,?_⟩
    have hnd := (mem_filter.mp hd).2.2
    omega

end OE.Hi
