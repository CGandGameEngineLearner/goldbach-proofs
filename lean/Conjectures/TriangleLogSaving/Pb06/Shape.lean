import Conjectures.TriangleLogSaving.Pb06.Exhaust

namespace F.Cup.PB06
open Finset

theorem as_trial {S : Finset ℕ} (hs : S.card = 14)
    (hd : (masterIx \ S).card = 2) :
    ∃ i j a : ℕ, i ∈ masterIx ∧ j ∈ masterIx ∧ i ≠ j ∧ a ∉ masterIx ∧ S = trial i j a := by
  have hnew : (S \ masterIx).card = 1 := by
    have h₀ : masterIx.card = 15 := by decide +kernel
    have h₁ := card_sdiff_add_card_inter S masterIx
    have h₂ := card_sdiff_add_card_inter masterIx S
    rw [inter_comm] at h₂
    omega
  obtain ⟨i,j,hn,hi⟩ := card_eq_two.mp hd
  obtain ⟨a,ha⟩ := card_eq_one.mp hnew
  have h1 := mem_sdiff.mp (show i ∈ masterIx \ S by rw [hi]; exact mem_insert_self _ _)
  have h2 := mem_sdiff.mp (show j ∈ masterIx \ S by rw [hi]; simp)
  have h3 := mem_sdiff.mp (show a ∈ S \ masterIx by rw [ha]; simp)
  refine ⟨i,j,a,h1.1,h2.1,hn,h3.2,?_⟩
  ext k
  simp only [trial,mem_insert,mem_erase]
  constructor
  · intro hk
    by_cases hm : k ∈ masterIx
    · exact .inr ⟨fun e => h2.2 (e ▸ hk),fun e => h1.2 (e ▸ hk),hm⟩
    · have hn : k ∈ S \ masterIx := mem_sdiff.mpr ⟨hk,hm⟩
      rw [ha] at hn
      exact .inl (mem_singleton.mp hn)
  · rintro (rfl|⟨hj,hi',hm⟩)
    · exact h3.1
    · by_contra hk
      have hn : k ∈ masterIx \ S := mem_sdiff.mpr ⟨hm,hk⟩
      rw [hi,mem_insert,mem_singleton] at hn
      exact hn.elim hi' hj

def Wins (S : Finset ℕ) : Prop :=
  S = trial 1856 2297 1848 ∨ S = trial 3090 4 2639 ∨
  S = trial 3090 2 2639 ∨ S = trial 3090 8 2639

def tailIx : Finset ℕ := {4,2,8,9}

theorem force_winner {S : Finset ℕ} (hs : S.card = 14) (hd : (masterIx \ S).card = 2)
    (hb : ∀ a ∈ S, a < 4777) (hgap : (misses S).card = 1)
    (hflat : ∀ j ∈ tailIx, ∀ a : ℕ, harmlessMask.testBit a = true →
      S ⊆ insert a (masterIx.erase j) → False)
    (h9 : S ⊆ trial 3090 9 2639 → False)
    (hcl : 2672 ∈ S → ∀ a ∈ S, 2640 ≤ a → a ≤ 2670 → False) : Wins S := by
  have mixed {i j a : ℕ} (hi : i ∈ essential) (hj : j ∈ tailIx) (hne : a ∉ masterIx)
      (he : S = trial i j a) : Wins S := by
    have ha : a ∈ S := he.symm ▸ mem_insert_self a ((masterIx.erase i).erase j)
    have hz : harmlessMask.testBit a ≠ true := by
      intro hz
      apply hflat j hj a hz
      rw [he,trial]
      apply insert_subset_insert
      intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      exact mem_erase.mpr ⟨hne,(mem_erase.mp hk).2⟩
    obtain ⟨e,hl,hu⟩ := single_exception hi hj (hb a ha) hne (he ▸ hgap) hz
    subst i
    have h2672 : 2672 ∈ S := by
      rw [he,trial]
      apply mem_insert_of_mem
      exact mem_erase.mpr ⟨fun e => (show 2672 ∉ tailIx by decide +kernel) (e.symm ▸ hj),
        by decide +kernel⟩
    have ea : a = 2639 := by
      by_contra hne'
      exact hcl h2672 _ ha (by omega) hu
    subst a
    simp only [tailIx,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact .inr (.inl he)
    · exact .inr (.inr (.inl he))
    · exact .inr (.inr (.inr he))
    · exact (h9 (le_of_eq he)).elim
  obtain ⟨i,j,a,hi,hj,hn,hne,he⟩ := as_trial hs hd
  have ha := hb a (show a ∈ S by rw [he,trial]; exact mem_insert_self _ _)
  by_cases hit : i ∈ tailIx
  · by_cases hjt : j ∈ tailIx
    · rw [he,trial_misses_empty hit hjt,card_empty] at hgap
      exact (Nat.zero_ne_one hgap).elim
    exact mixed (mem_sdiff.mpr ⟨hj,hjt⟩) hit hne (he.trans (trial_symm _ _ _))
  have h₁ : i ∈ essential := mem_sdiff.mpr ⟨hi,hit⟩
  by_cases hjt : j ∈ tailIx
  · exact mixed h₁ hjt hne he
  have h₂ : j ∈ essential := mem_sdiff.mpr ⟨hj,hjt⟩
  left
  rcases lt_or_gt_of_ne hn with h | h
  · exact he.trans (pair_increasing h₁ h₂ h ha hne (he ▸ hgap))
  · have e := he.trans (trial_symm _ _ _)
    exact e.trans (pair_increasing h₂ h₁ h ha hne (e ▸ hgap))

end F.Cup.PB06
