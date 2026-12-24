import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Endpoint
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordFamily
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.GraphPathBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: the toughness inequality (Proposition 3.4)

Write `ℓ = |L|`, `z = |Z|`, `z₀ = |Z₀|`, `b` for the number of parts meeting `L`, and
`b_all` for the number of parts of `U`.  By Lemma 3.1,
`c(G − S) − |S| = ℓ + z + b_all − ∑_P a(P)`, so `c(G − S) ≤ |S|` follows from
`ℓ + z + b_all ≤ ∑_P a(P)`.

* `case_one`, `case_two`, `case_three`, `case_four` : the four cases of the proof of
  Proposition 3.4, inequality (3.4) `ℓ − 1 + z + z₀ ≤ M`;
* `prop34_ineq` : the arithmetic core, from the conclusions of Lemmas 3.2 and 3.3;
* `tough_ineq` : the same for cut paths, with Lemmas 3.2 and 3.3 applied.

There is one configuration where the inequality does not follow from Lemmas 3.2 and 3.3:
all hubs survive (`L = Y`, `Z = X`) and `U` lies in one part (`b_all ≤ 1`).  The paper treats
it directly: every surviving path vertex has a surviving hub neighbour, so `c(G − S) = 1 ≤ |S|`.
`prop34_ineq` and `tough_ineq` return this configuration as the second disjunct.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset

variable {P : Params}

theorem card_X_le (Z : Finset P.X) : Z.card ≤ P.n := by
  have h := card_le_univ Z
  rwa [P.card_X] at h

theorem card_le_m {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) : L.card ≤ P.m := by
  have h := card_le_card hL
  rwa [P.card_Yset] at h

/-! ### The four cases of Proposition 3.4 -/

/-- Case 1: `1 ≤ ℓ ≤ 41`. -/
theorem case_one (W : WordFamily P) {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset)
    {Z Z0 : Finset P.X} (hZ0 : Z0 ⊆ Z) {aOrd : ℕ} (h1 : 1 ≤ L.card) (h41 : L.card ≤ 41)
    (hord1 : (W.A L).card + (P.DZ Z0).card ≤ aOrd) (hord2 : (W.A L ∪ P.DZ Z).card ≤ aOrd) :
    L.card - 1 + Z.card + Z0.card ≤ aOrd := by
  have hA := W.card_A_ge_pred hL h41
  have hJA : (W.A L).card ≤ (W.A L ∪ P.DZ Z).card := card_le_card subset_union_left
  have hJD : (P.DZ Z).card ≤ (W.A L ∪ P.DZ Z).card := card_le_card subset_union_right
  have hz0 : Z0.card ≤ Z.card := card_le_card hZ0
  have hDZ := P.card_DZ_ge Z
  have h10 := (le_max_left _ _).trans hDZ
  have h40 := (le_max_right _ _).trans hDZ
  have h10' := (le_max_left _ _).trans (P.card_DZ_ge Z0)
  rcases Nat.lt_or_ge Z.card 2 with hz | hz
  · rcases Nat.lt_or_ge Z.card 1 with hz' | hz'
    · omega
    rcases Nat.lt_or_ge Z0.card 1 with hz0' | hz0'
    swap
    · omega
    -- `Z = {x}` and `Z₀ = ∅`: show `|J| ≥ ℓ`.
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : Z.card = 1)
    have hDx : P.DZ {x} = P.D x := by simp [Params.DZ]
    have hDxc : (P.DZ {x}).card = (P.D x).card := by rw [hDx]
    have hdx := P.forty_le_d x
    unfold Params.d at hdx
    suffices hJ : L.card ≤ (W.A L ∪ P.DZ {x}).card by
      rw [card_singleton]
      omega
    rcases Nat.lt_or_ge L.card 41 with hl | hl
    · omega
    have hl41 : L.card = 41 := by omega
    by_cases hdes : ∃ x' i', i' ∈ P.D x' ∧ P.d x' = 41 ∧ W.Ldes x' i' = L
    · obtain ⟨x', i', hi', hd', rfl⟩ := hdes
      by_cases hxx : x = x'
      · subst hxx
        unfold Params.d at hd'
        omega
      · rw [hDx, W.A_Ldes hi']
        have hin : (((P.D x').erase i') ∩ P.D x).card ≤ 1 :=
          (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans
            (P.card_D_inter_le_one (Ne.symm hxx))
        have hu := card_union_add_card_inter ((P.D x').erase i') (P.D x)
        have her := P.card_D_erase hi'
        omega
    · have hm : 2 * L.card ≤ P.m := by
        have := P.m_eq
        have := P.p_large_lit
        omega
      have hmid : 5 * L.card ≤ 4 * (W.A L).card := W.w3_mid L hL (by omega) hm
        (fun x' i' hi' hd' heq => hdes ⟨x', i', hi', hd', heq⟩)
      omega
  · rcases Nat.lt_or_ge Z.card 6 with hz6 | hz6
    · have hC : Z.card.choose 2 ≤ 10 :=
        (Nat.choose_le_choose 2 (by omega : Z.card ≤ 5)).trans (by decide)
      omega
    · omega

/-- Case 2: `42 ≤ ℓ ≤ m / 2`. -/
theorem case_two (W : WordFamily P) {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset)
    {Z Z0 : Finset P.X} (hZ0 : Z0 ⊆ Z) {aOrd : ℕ} (h42 : 42 ≤ L.card) (hm : 2 * L.card ≤ P.m)
    (hord1 : (W.A L).card + (P.DZ Z0).card ≤ aOrd) (hord2 : (W.A L ∪ P.DZ Z).card ≤ aOrd) :
    L.card - 1 + Z.card + Z0.card ≤ aOrd := by
  have hA := W.w3_mid' hL h42 hm
  have hJD : (P.DZ Z).card ≤ (W.A L ∪ P.DZ Z).card := card_le_card subset_union_right
  have hz0 : Z0.card ≤ Z.card := card_le_card hZ0
  have h10 := (le_max_left _ _).trans (P.card_DZ_ge Z)
  omega

/-- Case 3: `m / 2 < ℓ ≤ m − 2`. -/
theorem case_three (W : WordFamily P) {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset)
    {Z Z0 : Finset P.X} (hZ0 : Z0 ⊆ Z) {aOrd : ℕ} (hm : P.m < 2 * L.card)
    (hl : L.card + 2 ≤ P.m) (hord1 : (W.A L).card + (P.DZ Z0).card ≤ aOrd) :
    L.card - 1 + Z.card + Z0.card ≤ aOrd := by
  have hA : L.card + P.n ≤ (W.A L).card := W.w3_large L hL hm hl
  have hz0 : Z0.card ≤ Z.card := card_le_card hZ0
  have hzn := card_X_le Z
  have h10 := (le_max_left _ _).trans (P.card_DZ_ge Z0)
  omega

/-- Case 4: `ℓ = m − 1` or `ℓ = m`.  Here `M ≥ q = m + n − 2`, and (3.4) holds unless all hubs
survive and `z₀ = 0`. -/
theorem case_four (W : WordFamily P) {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset)
    {Z Z0 : Finset P.X} (hZ0 : Z0 ⊆ Z) {aOrd : ℕ} (hm : P.m ≤ L.card + 1)
    (hord1 : (W.A L).card + (P.DZ Z0).card ≤ aOrd) :
    P.m + P.n - 2 ≤ aOrd ∧
      (L.card - 1 + Z.card + Z0.card ≤ aOrd ∨ (L = P.Yset ∧ Z = univ ∧ Z0 = ∅)) := by
  have hA := W.card_A_of_full hL hm
  have hq := P.q_eq_m_add_n
  have hlm := card_le_m hL
  have hzn := card_X_le Z
  have hz0 : Z0.card ≤ Z.card := card_le_card hZ0
  have hnm := P.n_lt_m
  have hn2 := P.two_le_n
  have h10 := (le_max_left _ _).trans (P.card_DZ_ge Z0)
  refine ⟨by omega, ?_⟩
  by_cases h : L.card - 1 + Z.card + Z0.card ≤ aOrd
  · exact Or.inl h
  · refine Or.inr ⟨eq_of_subset_of_card_le hL (by rw [P.card_Yset]; omega),
      eq_univ_of_card Z (by rw [P.card_X]; omega), card_eq_zero.1 (by omega)⟩

/-! ### Proposition 3.4 -/

/-- Proposition 3.4, arithmetic core.  The hypotheses are the conclusions of Lemmas 3.2 and 3.3
(`aSpec = a(Q₁) + a(Q₂)`, `aOrd = ∑_i a(P_i)`), together with `b_all ≤ b + z₀` and `b ≥ 1` when
`ℓ ≥ 1`.  The conclusion is `ℓ + z + b_all ≤ ∑_P a(P)`, except in the configuration where all
hubs survive and `b_all ≤ 1`. -/
theorem prop34_ineq (W : WordFamily P) {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset)
    {Z Z0 : Finset P.X} (hZ0 : Z0 ⊆ Z) {B₁ B₂ : Finset (ZMod P.q)}
    (hB : (B₁ ∪ B₂).card ≤ 8) {b ball aSpec aOrd : ℕ}
    (hb : 0 < L.card → 0 < b) (hball : ball ≤ b + Z0.card)
    (hspec : 2 * b - b / 2 ≤ aSpec)
    (hspec2 : 2 ≤ b → (L \ (B₁ ∪ B₂)).Nonempty → b + 2 ≤ aSpec)
    (hord1 : (W.A L).card + (P.DZ Z0).card ≤ aOrd) (hord2 : (W.A L ∪ P.DZ Z).card ≤ aOrd) :
    L.card + Z.card + ball ≤ aSpec + aOrd ∨
      (L = P.Yset ∧ Z = univ ∧ Z0 = ∅ ∧ b = 1 ∧ ball ≤ 1) := by
  have hz0 : Z0.card ≤ Z.card := card_le_card hZ0
  rcases Nat.eq_zero_or_pos L.card with hl0 | hl0
  · -- `ℓ = 0`: `∑ a(P) ≥ 10 z ≥ z + b_all`.
    left
    have hJD : (P.DZ Z).card ≤ (W.A L ∪ P.DZ Z).card := card_le_card subset_union_right
    have h10 := (le_max_left _ _).trans (P.card_DZ_ge Z)
    omega
  have hb1 := hb hl0
  -- It suffices to prove (3.4): `ℓ − 1 + z + z₀ ≤ M`.
  suffices hcase : L.card - 1 + Z.card + Z0.card ≤ aOrd ∨
      (L = P.Yset ∧ Z = univ ∧ Z0 = ∅ ∧ P.m + P.n - 2 ≤ aOrd) by
    rcases hcase with h | ⟨hLY, hZu, hZ0e, hM⟩
    · left
      omega
    · have hlm : L.card = P.m := by rw [hLY, P.card_Yset]
      have hzn : Z.card = P.n := by rw [hZu, card_univ, P.card_X]
      have hz00 : Z0.card = 0 := by rw [hZ0e, card_empty]
      have hnm := P.n_lt_m
      have hn := P.two_le_n
      rcases Nat.lt_or_ge b 2 with hb2 | hb2
      · by_cases hfit : L.card + Z.card + ball ≤ aSpec + aOrd
        · exact Or.inl hfit
        · exact Or.inr ⟨hLY, hZu, hZ0e, by omega, by omega⟩
      · left
        have hne : (L \ (B₁ ∪ B₂)).Nonempty := by
          rw [sdiff_nonempty]
          intro hsub
          have := card_le_card hsub
          have := P.n_eq
          have := P.p_large_lit
          omega
        have := hspec2 hb2 hne
        omega
  rcases Nat.lt_or_ge 41 L.card with h41 | h41
  swap
  · exact Or.inl (case_one W hL hZ0 hl0 h41 hord1 hord2)
  rcases Nat.lt_or_ge P.m (2 * L.card) with hm2 | hm2
  swap
  · exact Or.inl (case_two W hL hZ0 h41 hm2 hord1 hord2)
  rcases Nat.lt_or_ge (L.card + 1) P.m with hm1 | hm1
  · exact Or.inl (case_three W hL hZ0 hm2 (by omega) hord1)
  · obtain ⟨hM, h | ⟨hLY, hZu, hZ0e⟩⟩ := case_four W hL hZ0 hm1 hord1
    · exact Or.inl h
    · exact Or.inr ⟨hLY, hZu, hZ0e, hM⟩

/-! ### The toughness inequality for cut paths -/

variable {H κ : Type*}

/-- Proposition 3.4 for the cut paths of `G − S`: Lemmas 3.2 and 3.3 applied and combined.

`U` is the set of surviving hubs, `part` sends a surviving hub to its component of `G − S`,
`L`, `Z` are the surviving letter and endpoint hubs, `c₁, c₂` are the special paths and `cs i`
the ordinary paths.  Together with Lemma 3.1 this gives `c(G − S) ≤ |S|`; in the second
disjunct all hubs survive and lie in one component. -/
theorem tough_ineq [DecidableEq H] [DecidableEq κ] (W : WordFamily P) {U : Finset H}
    {part : H → κ} {ιX : P.X → H} {ιY : ZMod P.q → H} {L : Finset (ZMod P.q)}
    {Z : Finset P.X} (hL : L ⊆ P.Yset) (hLU : ∀ y ∈ L, ιY y ∈ U) (hZU : ∀ x ∈ Z, ιX x ∈ U)
    {B₁ B₂ : Finset (ZMod P.q)} (hB : Disjoint B₁ B₂) (hB₁ : B₁.card = 4) (hB₂ : B₂.card = 4)
    {c₁ c₂ : CutPath H} (hS₁ : SpecialShape P c₁ ιY B₁) (hS₂ : SpecialShape P c₂ ιY B₂)
    (hcoh₁ : c₁.SegCoherent U part) (hcoh₂ : c₂.SegCoherent U part)
    {cs : ZMod P.q → CutPath H} (hS : ∀ i, OrdinaryShape P W i (cs i) ιX ιY)
    (hcoh : ∀ i, (cs i).SegCoherent U part) :
    L.card + Z.card + (partsAll part ιX ιY L Z).card ≤
        c₁.aP U + c₂.aP U + ∑ i, (cs i).aP U ∨
      (L = P.Yset ∧ Z = univ ∧ (partsAll part ιX ιY L Z).card ≤ 1) := by
  obtain ⟨hsp, -, hsp2⟩ := special_paths_bound hcoh₁ hcoh₂ hS₁ hS₂ hB hL hLU
  obtain ⟨hord1, hord2⟩ := ordinary_paths_bound hS hcoh hLU hZU
  have hB8 : (B₁ ∪ B₂).card ≤ 8 := (card_union_le _ _).trans (by omega)
  have hb : 0 < L.card → 0 < (partsOf part ιY L).card := fun h =>
    card_pos.2 ((card_pos.1 h).image _)
  rcases prop34_ineq W hL (Z0_subset part ιX ιY L Z) hB8 hb
      (card_partsAll_le part ιX ιY L Z) hsp hsp2 hord1 hord2 with h | ⟨hLY, hZu, -, -, h1⟩
  · left
    omega
  · exact Or.inr ⟨hLY, hZu, h1⟩

end Conjectures.Mathoverflow.KriesellDegreeTwo
