import Mathlib
import Conjectures.TriangleLogSaving.Lc10.LowerLayers

namespace LCTen

open Finset

open scoped Classical in
def raw (D : ℕ) (B : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  let cube := (Finset.Icc 2 D).powerset
  ∃ a : Finset ℕ → ℝ,
    let f := fun T : Finset ℕ => ∑ U ∈ T.powerset, a U
    (∀ T ∈ cube, f T = 0 ∨ f T = 1) ∧
    (∀ T ∈ B, f T = if T = ∅ then 0 else 1) ∧
    (cube.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s

/-- Each 1024-set is hit by a support containing at least 42 elements.
A fixed such support can cover at most the sets containing any 42 of its points. -/
private theorem support_bound {P : Finset ℕ} {S : Finset (Finset ℕ)}
    (hn : 9000 ≤ P.card)
    (hit : ∀ H ∈ P.powersetCard 1024, ∃ U ∈ S, 42 ≤ U.card ∧ U ⊆ H) :
    9*10^38 < S.card := by
  let covers (U : Finset ℕ) := (P.powersetCard 1024).filter fun H => 42 ≤ U.card ∧ U ⊆ H
  have cover_all : P.powersetCard 1024 ⊆ S.biUnion covers := by
    intro H hH
    obtain ⟨U, hu, hcard, hus⟩ := hit H hH
    exact mem_biUnion.mpr ⟨U, hu, mem_filter.mpr ⟨hH, hcard, hus⟩⟩
  have per_support (U : Finset ℕ) :
      (covers U).card ≤ (P.card - 42).choose (1024 - 42) := by
    by_cases hne : (covers U).Nonempty
    · obtain ⟨H, hH⟩ := hne
      obtain ⟨hm, hc, hs⟩ := mem_filter.mp hH
      obtain ⟨W, hw, hwc⟩ := exists_subset_card_eq hc
      have hsub : W ⊆ P := hw.trans (hs.trans (mem_powersetCard.mp hm).1)
      have hsmall : covers U ⊆ (P.powersetCard 1024).filter fun H => W ⊆ H := by
        intro T ht
        obtain ⟨hmT, _, hut⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨hmT, hw.trans hut⟩
      have hd := card_le_card hsmall
      rwa [card_filter_powersetCard_subset W P _ hsub (by omega), hwc] at hd
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _
  have hcount : P.card.choose 1024 ≤ S.card * (P.card - 42).choose (1024 - 42) := by
    calc
      P.card.choose 1024 = (P.powersetCard 1024).card := (card_powersetCard _ _).symm
      _ ≤ (S.biUnion covers).card := card_le_card cover_all
      _ ≤ ∑ U ∈ S, (covers U).card := card_biUnion_le
      _ ≤ ∑ _U ∈ S, (P.card - 42).choose (1024 - 42) := sum_le_sum fun U _ => per_support U
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hratio : P.card.choose 42 ≤ S.card * (1024 : ℕ).choose 42 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show 1024 - 42 ≤ P.card - 42 by omega))
    rw [← Nat.choose_mul (show 42 ≤ 1024 by decide), mul_assoc,
      mul_comm ((1024 : ℕ).choose 42), ← mul_assoc]
    exact Nat.mul_le_mul_right _ hcount
  have hnum : 9*10^38 * (1024 : ℕ).choose 42 < (9000 : ℕ).choose 42 := by
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  exact Nat.lt_of_mul_lt_mul_right ((hnum.trans_le (Nat.choose_le_choose 42 hn)).trans_le hratio)

theorem raw_lower {D : ℕ} {B : Finset (Finset ℕ)} {P : Finset ℕ}
    (hp : P ⊆ Icc 2 D) (hn : 9000 ≤ P.card) (he : ∅ ∈ B)
    (hb : ∀ p ∈ P, {p} ∈ B) : ∀ s, raw D B s → 9*10^38 < s := by
  intro s hs
  obtain ⟨a, hbnd, hobs, hcost⟩ := hs
  apply lt_of_lt_of_le _ hcost
  apply support_bound hn
  intro H hm
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hm
  have h0 : (∑ U ∈ (∅ : Finset ℕ).powerset, a U) = 0 := by
    exact (hobs ∅ he).trans (if_pos rfl)
  have h1 : ∀ p ∈ H, (∑ U ∈ ({p} : Finset ℕ).powerset, a U) = 1 := by
    intro p h
    exact (hobs {p} (hb p (hsub h))).trans (if_neg (singleton_ne_empty p))
  obtain ⟨U, hu, hd, ha⟩ := layer_large_term (a := a) hc h0 h1 fun T hT =>
    hbnd T (mem_powerset.mpr (hT.trans (hsub.trans hp)))
  have hne : U ≠ ∅ := card_pos.mp (by omega) |>.ne_empty
  exact ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (hu.trans (hsub.trans hp)), hne, ha⟩, hd, hu⟩

end LCTen
