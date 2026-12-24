import Mathlib

/-!
# Improved Sunflower Lemma (Rao 2020 / ALWZ / Park-Pham) and Greedy Hypergraph Matching Count

This file provides self-contained, complete formalizations in namespace
`Conjectures.Erdos.P585` of:
1. The improved Sunflower Lemma (`rao_sunflower`): any `w`-uniform set family `F`
   with `(C * p * Real.log (p * w + 2)) ^ w < F.card` contains a `p`-sunflower.
   The proof combines the maximal-kernel reduction to an `r`-spread family,
   the finite Bernoulli Park-Pham / Rao covering iteration, and a `2p`-coloring
   averaging argument yielding `p` pairwise disjoint petals.
2. The Section 3 greedy hypergraph matching lower bounds (`greedy_ordered_matching_count`,
   `greedy_unordered_matching_count`, and `greedy_matching_count`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

section Definitions

/-- A `p`-sunflower is a family of `p` distinct finite sets whose pairwise
intersections are all equal to a common core `Y`. -/
def IsSunflower {α : Type*} [DecidableEq α] (p : ℕ) (S : Finset (Finset α)) : Prop :=
  S.card = p ∧ ∃ Y : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- A family `F` is `r`-spread if every set `Z` is contained in at most
`|F| / r ^ |Z|` members of `F`. -/
def IsSpread {α : Type*} [DecidableEq α] (r : ℝ) (F : Finset (Finset α)) : Prop :=
  ∀ Z : Finset α, ((F.filter (fun S => Z ⊆ S)).card : ℝ) ≤ (F.card : ℝ) / r ^ Z.card

end Definitions

/-! ### Part 1: Finite Bernoulli Weights on Powerset -/

section BernoulliWeights

variable {α : Type*} [DecidableEq α]

/-- Exact finite Bernoulli(`q`) weight of `W ⊆ U`. -/
noncomputable def berWeight (q : ℝ) (U W : Finset α) : ℝ :=
  q ^ W.card * (1 - q) ^ (U.card - W.card)

omit [DecidableEq α] in
lemma berWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (U W : Finset α) :
    0 ≤ berWeight q U W := by
  unfold berWeight
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

lemma sum_berWeight (q : ℝ) (U : Finset α) :
    ∑ W ∈ U.powerset, berWeight q U W = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [berWeight]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 :
          ∑ W ∈ U.powerset, berWeight q (insert a U) W =
            (1 - q) * ∑ W ∈ U.powerset, berWeight q U W := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W hW => ?_
        have hWU : W.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hW)
        unfold berWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hWU, pow_succ]
        ring
      have h2 :
          ∑ W ∈ U.powerset.image (insert a), berWeight q (insert a U) W =
            q * ∑ W ∈ U.powerset, berWeight q U W := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W hW => ?_
          have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
          unfold berWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haW,
            Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro A hA B hB hAB
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          have hEq := congrArg (fun S => S.erase a) hAB
          simpa [Finset.erase_insert haA, Finset.erase_insert haB] using hEq
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

lemma berWeight_sdiff {q : ℝ} (hq : 0 < q) {U X Z : Finset α}
    (hXU : X ⊆ U) (hZX : Z ⊆ X) :
    berWeight q U (X \ Z) = berWeight q U X * ((1 - q) / q) ^ Z.card := by
  unfold berWeight
  have hZXc : Z.card ≤ X.card := Finset.card_le_card hZX
  have hXUc : X.card ≤ U.card := Finset.card_le_card hXU
  have hcard : (X \ Z).card = X.card - Z.card := Finset.card_sdiff_of_subset hZX
  have hsub : U.card - (X.card - Z.card) = (U.card - X.card) + Z.card := by omega
  have hadd : (X.card - Z.card) + Z.card = X.card := Nat.sub_add_cancel hZXc
  rw [hcard, hsub, pow_add, div_pow]
  have hqpow : q ^ Z.card ≠ 0 := pow_ne_zero _ (ne_of_gt hq)
  rw [show q ^ X.card = q ^ (X.card - Z.card) * q ^ Z.card by rw [← pow_add, hadd]]
  field_simp [hqpow]

lemma sum_berWeight_union (q1 q2 : ℝ) (U : Finset α) (f : Finset α → ℝ) :
    ∑ W1 ∈ U.powerset, ∑ W2 ∈ U.powerset,
      berWeight q1 U W1 * berWeight q2 U W2 * f (W1 ∪ W2) =
    ∑ W ∈ U.powerset, berWeight (q1 + q2 - q1 * q2) U W * f W := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    simp [berWeight]
  | @insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    have hinj : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset, insert a A = insert a B → A = B := by
      intro A hA B hB hAB
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      have hEq := congrArg (fun S => S.erase a) hAB
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using hEq
    have hbw0 : ∀ (q : ℝ) (W : Finset α), W ∈ U.powerset →
        berWeight q (insert a U) W = (1 - q) * berWeight q U W := by
      intro q W hW
      have hWU : W.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hW)
      unfold berWeight
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hWU, pow_succ]
      ring
    have hbw1 : ∀ (q : ℝ) (W : Finset α), W ∈ U.powerset →
        berWeight q (insert a U) (insert a W) = q * berWeight q U W := by
      intro q W hW
      have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
      unfold berWeight
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haW,
        Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_union hdisj]
    rw [Finset.sum_image hinj, Finset.sum_image hinj]
    have hLHS1 :
        ∑ W1 ∈ U.powerset,
          ∑ W2 ∈ U.powerset ∪ U.powerset.image (insert a),
            berWeight q1 (insert a U) W1 * berWeight q2 (insert a U) W2 * f (W1 ∪ W2) =
        (1 - q1) * (1 - q2) *
          (∑ W1 ∈ U.powerset, ∑ W2 ∈ U.powerset,
            berWeight q1 U W1 * berWeight q2 U W2 * f (W1 ∪ W2)) +
        (1 - q1) * q2 *
          (∑ W1 ∈ U.powerset, ∑ W2 ∈ U.powerset,
            berWeight q1 U W1 * berWeight q2 U W2 * f (insert a (W1 ∪ W2))) := by
      have hinner : ∀ W1 ∈ U.powerset,
          ∑ W2 ∈ U.powerset ∪ U.powerset.image (insert a),
            berWeight q1 (insert a U) W1 * berWeight q2 (insert a U) W2 * f (W1 ∪ W2) =
          (1 - q1) * (1 - q2) *
            (∑ W2 ∈ U.powerset, berWeight q1 U W1 * berWeight q2 U W2 * f (W1 ∪ W2)) +
          (1 - q1) * q2 *
            (∑ W2 ∈ U.powerset, berWeight q1 U W1 * berWeight q2 U W2 * f (insert a (W1 ∪ W2))) := by
        intro W1 hW1
        rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun W2 hW2 => ?_
          rw [hbw0 q1 W1 hW1, hbw0 q2 W2 hW2]
          ring
        · refine Finset.sum_congr rfl fun W2 hW2 => ?_
          rw [hbw0 q1 W1 hW1, hbw1 q2 W2 hW2, Finset.union_insert]
          ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hLHS2 :
        ∑ W1 ∈ U.powerset,
          ∑ W2 ∈ U.powerset ∪ U.powerset.image (insert a),
            berWeight q1 (insert a U) (insert a W1) * berWeight q2 (insert a U) W2 *
              f (insert a W1 ∪ W2) =
        q1 * (1 - q2) *
          (∑ W1 ∈ U.powerset, ∑ W2 ∈ U.powerset,
            berWeight q1 U W1 * berWeight q2 U W2 * f (insert a (W1 ∪ W2))) +
        q1 * q2 *
          (∑ W1 ∈ U.powerset, ∑ W2 ∈ U.powerset,
            berWeight q1 U W1 * berWeight q2 U W2 * f (insert a (W1 ∪ W2))) := by
      have hinner : ∀ W1 ∈ U.powerset,
          ∑ W2 ∈ U.powerset ∪ U.powerset.image (insert a),
            berWeight q1 (insert a U) (insert a W1) * berWeight q2 (insert a U) W2 *
              f (insert a W1 ∪ W2) =
          q1 * (1 - q2) *
            (∑ W2 ∈ U.powerset, berWeight q1 U W1 * berWeight q2 U W2 * f (insert a (W1 ∪ W2))) +
          q1 * q2 *
            (∑ W2 ∈ U.powerset, berWeight q1 U W1 * berWeight q2 U W2 * f (insert a (W1 ∪ W2))) := by
        intro W1 hW1
        rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun W2 hW2 => ?_
          rw [hbw1 q1 W1 hW1, hbw0 q2 W2 hW2, Finset.insert_union]
          ring
        · refine Finset.sum_congr rfl fun W2 hW2 => ?_
          rw [hbw1 q1 W1 hW1, hbw1 q2 W2 hW2, Finset.insert_union, Finset.union_insert,
            Finset.insert_idem]
          ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hRHS1 :
        ∑ W ∈ U.powerset, berWeight (q1 + q2 - q1 * q2) (insert a U) W * f W =
        (1 - (q1 + q2 - q1 * q2)) *
          ∑ W ∈ U.powerset, berWeight (q1 + q2 - q1 * q2) U W * f W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW => ?_
      rw [hbw0 _ W hW]
      ring
    have hRHS2 :
        ∑ W ∈ U.powerset,
          berWeight (q1 + q2 - q1 * q2) (insert a U) (insert a W) * f (insert a W) =
        (q1 + q2 - q1 * q2) *
          ∑ W ∈ U.powerset, berWeight (q1 + q2 - q1 * q2) U W * f (insert a W) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW => ?_
      rw [hbw1 _ W hW]
      ring
    rw [hLHS1, hLHS2, hRHS1, hRHS2, ih f, ih (fun W => f (insert a W))]
    ring

lemma sum_berWeight_antitone {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hle : q1 ≤ q2) (hq2 : q2 ≤ 1)
    (U : Finset α) (f : Finset α → ℝ) (hf_anti : ∀ A B, A ⊆ B → f B ≤ f A) :
    ∑ W ∈ U.powerset, berWeight q2 U W * f W ≤
    ∑ W ∈ U.powerset, berWeight q1 U W * f W := by
  by_cases h1 : q1 = 1
  · have h2 : q2 = 1 := le_antisymm hq2 (h1 ▸ hle)
    rw [h1, h2]
  · have hlt : q1 < 1 := lt_of_le_of_ne (le_trans hle hq2) h1
    set q' : ℝ := (q2 - q1) / (1 - q1)
    have hq'0 : 0 ≤ q' := div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (le_of_lt hlt))
    have hq'1 : q' ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hlt)]
      linarith
    have hcomb : q1 + q' - q1 * q' = q2 := by
      have hne : 1 - q1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      dsimp only [q']
      field_simp [hne]
      ring
    rw [← hcomb, ← sum_berWeight_union q1 q' U f]
    calc
      ∑ W1 ∈ U.powerset, ∑ W2 ∈ U.powerset,
          berWeight q1 U W1 * berWeight q' U W2 * f (W1 ∪ W2)
        ≤ ∑ W1 ∈ U.powerset, ∑ W2 ∈ U.powerset,
            berWeight q1 U W1 * berWeight q' U W2 * f W1 := by
          refine Finset.sum_le_sum fun W1 _ => Finset.sum_le_sum fun W2 _ => ?_
          have hwt : 0 ≤ berWeight q1 U W1 * berWeight q' U W2 :=
            mul_nonneg (berWeight_nonneg hq1 (le_of_lt hlt) U W1)
              (berWeight_nonneg hq'0 hq'1 U W2)
          exact mul_le_mul_of_nonneg_left (hf_anti W1 (W1 ∪ W2) Finset.subset_union_left) hwt
      _ = ∑ W1 ∈ U.powerset, berWeight q1 U W1 * f W1 := by
          refine Finset.sum_congr rfl fun W1 _ => ?_
          have hfact :
              ∑ W2 ∈ U.powerset, berWeight q1 U W1 * berWeight q' U W2 * f W1 =
                (berWeight q1 U W1 * f W1) * ∑ W2 ∈ U.powerset, berWeight q' U W2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun W2 _ => by ring
          rw [hfact, sum_berWeight, mul_one]

end BernoulliWeights

/-! ### Part 2: Park-Pham / Rao Covering Iteration on Spread Families -/

section CoveringIteration

variable {α : Type*} [DecidableEq α]

/-- `G` covers `H` if every set in `H` contains at least one set in `G`. -/
def IsCover (G H : Finset (Finset α)) : Prop :=
  ∀ S ∈ H, ∃ T ∈ G, T ⊆ S

/-- `H` is `(r, η)`-thick if every cover `G` of `H` has total `r`-weight at least `η`. -/
def IsThick (r η : ℝ) (H : Finset (Finset α)) : Prop :=
  ∀ G : Finset (Finset α), IsCover G H → η ≤ ∑ T ∈ G, (1 / r) ^ T.card

lemma isThick_one_of_isSpread {r : ℝ} {F : Finset (Finset α)}
    (hF : F.Nonempty) (hspread : IsSpread r F) :
    IsThick r 1 F := by
  intro G hG
  have hsub : F ⊆ G.biUnion (fun T => F.filter (fun S => T ⊆ S)) := by
    intro S hS
    rcases hG S hS with ⟨T, hTG, hTS⟩
    exact Finset.mem_biUnion.mpr ⟨T, hTG, Finset.mem_filter.mpr ⟨hS, hTS⟩⟩
  have hcardNat : F.card ≤ ∑ T ∈ G, (F.filter (fun S => T ⊆ S)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard : (F.card : ℝ) ≤ ∑ T ∈ G, ((F.filter (fun S => T ⊆ S)).card : ℝ) := by
    exact_mod_cast hcardNat
  have hbound :
      (F.card : ℝ) ≤ (F.card : ℝ) * ∑ T ∈ G, (1 / r) ^ T.card := by
    calc
      (F.card : ℝ) ≤ ∑ T ∈ G, ((F.filter (fun S => T ⊆ S)).card : ℝ) := hcard
      _ ≤ ∑ T ∈ G, (F.card : ℝ) / r ^ T.card :=
          Finset.sum_le_sum fun T _ => hspread T
      _ = (F.card : ℝ) * ∑ T ∈ G, (1 / r) ^ T.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [one_div, inv_pow, div_eq_mul_inv]
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF.card_pos
  nlinarith

/-- Given a family `H`, choose a member `χ H X ∈ H` contained in `X` whenever one exists. -/
noncomputable def pickSub (H : Finset (Finset α)) (X : Finset α) : Finset α :=
  if h : ∃ T ∈ H, T ⊆ X then Classical.choose h else ∅

lemma pickSub_mem {H : Finset (Finset α)} {X : Finset α} (h : ∃ T ∈ H, T ⊆ X) :
    pickSub H X ∈ H := by
  unfold pickSub
  split_ifs
  exact (Classical.choose_spec h).1

lemma pickSub_subset {H : Finset (Finset α)} {X : Finset α} (h : ∃ T ∈ H, T ⊆ X) :
    pickSub H X ⊆ X := by
  unfold pickSub
  split_ifs
  exact (Classical.choose_spec h).2

/-- Residual sets of size at most `b` after exposing `W`. -/
def goodResiduals (H : Finset (Finset α)) (W : Finset α) (b : ℕ) : Finset (Finset α) :=
  (H.filter (fun T => (T \ W).card ≤ b)).image (fun T => T \ W)

/-- Canonical bad residuals of size strictly greater than `b` inside `U`. -/
noncomputable def badResiduals (U : Finset α) (H : Finset (Finset α))
    (W : Finset α) (b : ℕ) : Finset (Finset α) :=
  U.powerset.filter (fun Z =>
    Disjoint Z W ∧ b < Z.card ∧ (∃ T ∈ H, T ⊆ W ∪ Z) ∧ pickSub H (W ∪ Z) \ W = Z)

lemma one_step_cover {U : Finset α} {H : Finset (Finset α)}
    (hHU : ∀ S ∈ H, S ⊆ U) (W : Finset α) (b : ℕ) :
    IsCover (goodResiduals H W b ∪ badResiduals U H W b) H := by
  intro S hS
  let C := H.filter (fun T => T ⊆ W ∪ S)
  have hCne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.subset_union_right⟩⟩
  rcases Finset.exists_min_image C (fun T => (T \ W).card) hCne with ⟨T0, hT0C, hmin⟩
  have hT0H : T0 ∈ H := (Finset.mem_filter.mp hT0C).1
  have hT0sub : T0 ⊆ W ∪ S := (Finset.mem_filter.mp hT0C).2
  have hT0sdiff_sub : T0 \ W ⊆ S := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxT0, hxW⟩
    rcases Finset.mem_union.mp (hT0sub hxT0) with hxW' | hxS
    · exact False.elim (hxW hxW')
    · exact hxS
  by_cases hle : (T0 \ W).card ≤ b
  · refine ⟨T0 \ W, Finset.mem_union_left _ ?_, hT0sdiff_sub⟩
    exact Finset.mem_image.mpr ⟨T0, Finset.mem_filter.mpr ⟨hT0H, hle⟩, rfl⟩
  · push Not at hle
    set Z : Finset α := T0 \ W
    have hZU : Z ⊆ U := Finset.Subset.trans hT0sdiff_sub (hHU S hS)
    have hdisj : Disjoint Z W := disjoint_sdiff_self_left
    have hWZeq : W ∪ Z = W ∪ T0 := Finset.union_sdiff_self_eq_union
    have hex : ∃ T ∈ H, T ⊆ W ∪ Z := ⟨T0, hT0H, by rw [hWZeq]; exact Finset.subset_union_right⟩
    set Tstar : Finset α := pickSub H (W ∪ Z)
    have hTstarH : Tstar ∈ H := pickSub_mem hex
    have hTstarsub : Tstar ⊆ W ∪ Z := pickSub_subset hex
    have hTstar_in_C : Tstar ∈ C := by
      refine Finset.mem_filter.mpr ⟨hTstarH, ?_⟩
      refine Finset.Subset.trans hTstarsub ?_
      rw [hWZeq]
      exact Finset.union_subset Finset.subset_union_left hT0sub
    have hsubZ : Tstar \ W ⊆ Z := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxW⟩
      rcases Finset.mem_union.mp (hTstarsub hxT) with hxW' | hxZ
      · exact False.elim (hxW hxW')
      · exact hxZ
    have hcardle : Z.card ≤ (Tstar \ W).card := hmin Tstar hTstar_in_C
    have heqZ : Tstar \ W = Z := Finset.eq_of_subset_of_card_le hsubZ hcardle
    refine ⟨Z, Finset.mem_union_right _ ?_, hT0sdiff_sub⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZU, hdisj, hle, hex, heqZ⟩

lemma isThick_goodResiduals {U : Finset α} {H : Finset (Finset α)}
    (hHU : ∀ S ∈ H, S ⊆ U) {r η : ℝ} (hr : 0 < r) (hthick : IsThick r η H)
    (W : Finset α) (b : ℕ) :
    IsThick r (η - ∑ Z ∈ badResiduals U H W b, (1 / r) ^ Z.card) (goodResiduals H W b) := by
  intro G hG
  have hcov : IsCover (G ∪ badResiduals U H W b) H := by
    intro S hS
    rcases one_step_cover hHU W b S hS with ⟨T, hT, hTS⟩
    rcases Finset.mem_union.mp hT with hTgood | hTbad
    · rcases hG T hTgood with ⟨Y, hYG, hYT⟩
      exact ⟨Y, Finset.mem_union_left _ hYG, Finset.Subset.trans hYT hTS⟩
    · exact ⟨T, Finset.mem_union_right _ hTbad, hTS⟩
  have h1 := hthick (G ∪ badResiduals U H W b) hcov
  have h2 :
      ∑ T ∈ G ∪ badResiduals U H W b, (1 / r) ^ T.card ≤
      (∑ T ∈ G, (1 / r) ^ T.card) + ∑ Z ∈ badResiduals U H W b, (1 / r) ^ Z.card := by
    have hui := Finset.sum_union_inter (s₁ := G) (s₂ := badResiduals U H W b)
      (f := fun T => (1 / r) ^ T.card)
    have hnn : 0 ≤ ∑ T ∈ G ∩ badResiduals U H W b, (1 / r) ^ T.card :=
      Finset.sum_nonneg fun T _ => pow_nonneg (one_div_nonneg.mpr (le_of_lt hr)) _
    linarith
  linarith

lemma sum_badResiduals_le {U : Finset α} {H : Finset (Finset α)} {ℓ b : ℕ}
    (hHℓ : ∀ S ∈ H, S.card ≤ ℓ)
    {r q : ℝ} (hr : 0 < r) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hqr : 1 ≤ q * r) :
    ∑ W ∈ U.powerset, berWeight q U W * (∑ Z ∈ badResiduals U H W b, (1 / r) ^ Z.card) ≤
      (2 : ℝ) ^ ℓ * (1 / (q * r)) ^ (b + 1) := by
  let S := U.powerset.sigma (fun W => badResiduals U H W b)
  let T := (U.powerset.filter (fun X => ∃ A ∈ H, A ⊆ X)).sigma
    (fun X => (pickSub H X).powerset.filter (fun Z => b < Z.card))
  have hLHS :
      ∑ W ∈ U.powerset, berWeight q U W * (∑ Z ∈ badResiduals U H W b, (1 / r) ^ Z.card) =
      ∑ p ∈ S, berWeight q U p.1 * (1 / r) ^ p.2.card := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun W _ => Finset.mul_sum _ _ _
  rw [hLHS]
  let φ : (Σ _ : Finset α, Finset α) → (Σ _ : Finset α, Finset α) :=
    fun p => ⟨p.1 ∪ p.2, p.2⟩
  have hφ_mem : ∀ p ∈ S, φ p ∈ T := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hW, hZ⟩
    rcases Finset.mem_filter.mp hZ with ⟨hZU, hdisj, hZb, hex, hpick⟩
    have hWU : p.1 ⊆ U := Finset.mem_powerset.mp hW
    have hZU' : p.2 ⊆ U := Finset.mem_powerset.mp hZU
    have hXU : p.1 ∪ p.2 ⊆ U := Finset.union_subset hWU hZU'
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXU, hex⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hZb⟩
    rw [← hpick]
    exact Finset.sdiff_subset
  have hφ_inj : Set.InjOn φ (S : Set (Σ _ : Finset α, Finset α)) := by
    intro p1 hp1 p2 hp2 heq
    have h2 : p1.2 = p2.2 := congrArg Sigma.snd heq
    have h1u : p1.1 ∪ p1.2 = p2.1 ∪ p2.2 := congrArg Sigma.fst heq
    have hd1 : Disjoint p1.2 p1.1 :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).2.1
    have hd2 : Disjoint p2.2 p2.1 :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).2).2.1
    have h1 : p1.1 = p2.1 := by
      have hs1 : (p1.1 ∪ p1.2) \ p1.2 = p1.1 := Finset.union_sdiff_cancel_right hd1.symm
      have hs2 : (p2.1 ∪ p2.2) \ p2.2 = p2.1 := Finset.union_sdiff_cancel_right hd2.symm
      rw [← hs1, ← hs2, h1u, h2]
    cases p1
    cases p2
    dsimp only at h1 h2
    subst h1
    subst h2
    rfl
  have hval : ∀ p ∈ S,
      berWeight q U p.1 * (1 / r) ^ p.2.card =
        berWeight q U (φ p).1 * ((1 - q) / (q * r)) ^ (φ p).2.card := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hW, hZ⟩
    rcases Finset.mem_filter.mp hZ with ⟨hZU, hdisj, _, _, _⟩
    have hWU : p.1 ⊆ U := Finset.mem_powerset.mp hW
    have hZU' : p.2 ⊆ U := Finset.mem_powerset.mp hZU
    have hXU : p.1 ∪ p.2 ⊆ U := Finset.union_subset hWU hZU'
    have hsdiff : (p.1 ∪ p.2) \ p.2 = p.1 := Finset.union_sdiff_cancel_right hdisj.symm
    have hbw := berWeight_sdiff hq0 hXU Finset.subset_union_right (Z := p.2)
    rw [hsdiff] at hbw
    dsimp only [φ]
    rw [hbw, mul_assoc, ← mul_pow]
    congr 2
    field_simp [ne_of_gt hq0, ne_of_gt hr]
  have hsum_le :
      ∑ p ∈ S, berWeight q U p.1 * (1 / r) ^ p.2.card ≤
      ∑ t ∈ T, berWeight q U t.1 * ((1 - q) / (q * r)) ^ t.2.card := by
    let g : (Σ _ : Finset α, Finset α) → ℝ :=
      fun t => berWeight q U t.1 * ((1 - q) / (q * r)) ^ t.2.card
    have himg : ∑ p ∈ S, g (φ p) = ∑ t ∈ S.image φ, g t := (Finset.sum_image hφ_inj).symm
    change ∑ p ∈ S, berWeight q U p.1 * (1 / r) ^ p.2.card ≤ ∑ t ∈ T, g t
    rw [Finset.sum_congr rfl hval]
    change ∑ p ∈ S, g (φ p) ≤ ∑ t ∈ T, g t
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem) ?_
    intro t _ _
    exact mul_nonneg (berWeight_nonneg (le_of_lt hq0) hq1 U t.1)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr hq1) (mul_nonneg (le_of_lt hq0) (le_of_lt hr))) _)
  have hqr_pos : 0 < q * r := mul_pos hq0 hr
  have halpha_le : (1 - q) / (q * r) ≤ 1 / (q * r) := by
    gcongr
    linarith
  have hinv_le : 1 / (q * r) ≤ 1 := by
    rw [div_le_one hqr_pos]
    exact hqr
  have hT_le :
      ∑ t ∈ T, berWeight q U t.1 * ((1 - q) / (q * r)) ^ t.2.card ≤
      (2 : ℝ) ^ ℓ * (1 / (q * r)) ^ (b + 1) := by
    rw [Finset.sum_sigma]
    calc
      ∑ X ∈ U.powerset.filter (fun X => ∃ A ∈ H, A ⊆ X),
          ∑ Z ∈ (pickSub H X).powerset.filter (fun Z => b < Z.card),
            berWeight q U X * ((1 - q) / (q * r)) ^ Z.card
        ≤ ∑ X ∈ U.powerset.filter (fun X => ∃ A ∈ H, A ⊆ X),
            berWeight q U X * ((2 : ℝ) ^ ℓ * (1 / (q * r)) ^ (b + 1)) := by
          refine Finset.sum_le_sum fun X hX => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (berWeight_nonneg (le_of_lt hq0) hq1 U X)
          have hex : ∃ A ∈ H, A ⊆ X := (Finset.mem_filter.mp hX).2
          have hpick_card : (pickSub H X).card ≤ ℓ := hHℓ _ (pickSub_mem hex)
          have hterm : ∀ Z ∈ (pickSub H X).powerset.filter (fun Z => b < Z.card),
              ((1 - q) / (q * r)) ^ Z.card ≤ (1 / (q * r)) ^ (b + 1) := by
            intro Z hZ
            have hZb : b + 1 ≤ Z.card := (Finset.mem_filter.mp hZ).2
            have h1 : ((1 - q) / (q * r)) ^ Z.card ≤ (1 / (q * r)) ^ Z.card :=
              pow_le_pow_left₀
                (div_nonneg (sub_nonneg.mpr hq1) (le_of_lt hqr_pos)) halpha_le _
            have h2 : (1 / (q * r)) ^ Z.card ≤ (1 / (q * r)) ^ (b + 1) :=
              pow_le_pow_of_le_one (one_div_nonneg.mpr (le_of_lt hqr_pos)) hinv_le hZb
            exact le_trans h1 h2
          calc
            ∑ Z ∈ (pickSub H X).powerset.filter (fun Z => b < Z.card),
                ((1 - q) / (q * r)) ^ Z.card
              ≤ ∑ _Z ∈ (pickSub H X).powerset.filter (fun Z => b < Z.card),
                  (1 / (q * r)) ^ (b + 1) := Finset.sum_le_sum hterm
            _ = (((pickSub H X).powerset.filter (fun Z => b < Z.card)).card : ℝ) *
                  (1 / (q * r)) ^ (b + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ ℓ * (1 / (q * r)) ^ (b + 1) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (pow_nonneg (one_div_nonneg.mpr (le_of_lt hqr_pos)) _)
                have hc1 : ((pickSub H X).powerset.filter (fun Z => b < Z.card)).card ≤
                    (pickSub H X).powerset.card := Finset.card_filter_le _ _
                have hc2 : (pickSub H X).powerset.card = 2 ^ (pickSub H X).card :=
                  Finset.card_powerset _
                have hc3 : 2 ^ (pickSub H X).card ≤ 2 ^ ℓ :=
                  Nat.pow_le_pow_right (by omega) hpick_card
                have hc : ((pickSub H X).powerset.filter (fun Z => b < Z.card)).card ≤ 2 ^ ℓ :=
                  le_trans hc1 (hc2 ▸ hc3)
                exact_mod_cast hc
      _ ≤ ∑ X ∈ U.powerset,
            berWeight q U X * ((2 : ℝ) ^ ℓ * (1 / (q * r)) ^ (b + 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro X _ _
          exact mul_nonneg (berWeight_nonneg (le_of_lt hq0) hq1 U X)
            (mul_nonneg (pow_nonneg (by norm_num) _)
              (pow_nonneg (one_div_nonneg.mpr (le_of_lt hqr_pos)) _))
      _ = (2 : ℝ) ^ ℓ * (1 / (q * r)) ^ (b + 1) := by
          rw [← Finset.sum_mul, sum_berWeight, one_mul]
  exact le_trans hsum_le hT_le

/-- Number of halving rounds needed to reduce set size `n` down to `0`. -/
def peelSteps : ℕ → ℕ
  | 0 => 0
  | n + 1 => peelSteps ((n + 1) / 2) + 1

/-- Accumulated error tail across the `peelSteps n` halving rounds. -/
noncomputable def peelTail (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => peelTail x ((n + 1) / 2) + x ^ ((n + 1) / 2 + 1)

lemma peelSteps_le_self (n : ℕ) : peelSteps n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [peelSteps]
    | 1 => simp [peelSteps]
    | n + 2 =>
      have hih := ih ((n + 1 + 1) / 2) (by omega)
      simp only [peelSteps]
      omega

lemma two_pow_peelSteps_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ peelSteps n ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [peelSteps]
    | n + 2 =>
      have hih := ih ((n + 1 + 1) / 2) (by omega) (by omega)
      simp only [peelSteps, pow_succ]
      omega

lemma peelTail_le_geom {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    peelTail x n ≤ ∑ j ∈ Finset.range (peelSteps n), x ^ (j + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [peelTail, peelSteps]
    | n + 1 =>
      have hlt : (n + 1) / 2 < n + 1 := by omega
      have hih := ih ((n + 1) / 2) hlt
      have hstep : peelSteps ((n + 1) / 2) ≤ (n + 1) / 2 := peelSteps_le_self _
      have hpow : x ^ ((n + 1) / 2 + 1) ≤ x ^ (peelSteps ((n + 1) / 2) + 1) :=
        pow_le_pow_of_le_one hx0 hx1 (Nat.add_le_add_right hstep 1)
      simp only [peelTail, peelSteps, Finset.sum_range_succ]
      linarith

lemma sum_geom_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, x ^ (j + 1) ≤ x / (1 - x) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  rw [le_div_iff₀ h1mx]
  have hid : (∑ j ∈ Finset.range k, x ^ (j + 1)) * (1 - x) = x * (1 - x ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [hid]
  have hxpow : 0 ≤ x ^ k := pow_nonneg hx0 k
  nlinarith

/-- Iterated Bernoulli probability `1 - (1 - q) ^ k`. -/
noncomputable def iterProb (q : ℝ) (k : ℕ) : ℝ :=
  1 - (1 - q) ^ k

lemma iterProb_succ (q : ℝ) (k : ℕ) :
    iterProb q (k + 1) = q + iterProb q k - q * iterProb q k := by
  unfold iterProb
  rw [pow_succ]
  ring

lemma iterProb_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    iterProb q k ≤ (k : ℝ) * q := by
  unfold iterProb
  induction k with
  | zero => simp
  | succ k ih =>
    have h1mq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hpow1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ h1mq (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

lemma iterProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ iterProb q k := by
  unfold iterProb
  have hle : (1 - q) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
  linarith

lemma iterProb_le_one {q : ℝ} (hq1 : q ≤ 1) (k : ℕ) :
    iterProb q k ≤ 1 := by
  unfold iterProb
  have hge : 0 ≤ (1 - q) ^ k := pow_nonneg (sub_nonneg.mpr hq1) k
  linarith

/-- Core multi-round Park-Pham covering bound: for an `(r, η)`-thick family `H`
of sets of size `≤ ℓ` in `U`, the Bernoulli probability of missing all sets of `H`
after `peelSteps ℓ` independent `q`-rounds is at most `(1 - η) + peelTail (4 / (q * r)) ℓ`. -/
lemma thick_berWeight_miss_le {U : Finset α} {r q : ℝ}
    (hr : 0 < r) (hq0 : 0 < q) (hq1 : q ≤ 1) (hqr : 4 ≤ q * r) :
    ∀ (ℓ : ℕ) (H : Finset (Finset α)) (η : ℝ),
      (∀ S ∈ H, S ⊆ U ∧ S.card ≤ ℓ) →
      η ≤ 1 →
      IsThick r η H →
      ∑ W ∈ U.powerset, berWeight (iterProb q (peelSteps ℓ)) U W *
          (if ¬ ∃ S ∈ H, S ⊆ W then (1 : ℝ) else 0) ≤
        (1 - η) + peelTail (4 / (q * r)) ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro H η hH hη1 hthick
    match ℓ with
    | 0 =>
      simp only [peelSteps, peelTail, iterProb, pow_zero, sub_self, add_zero]
      have hzero :
          ∑ W ∈ U.powerset, berWeight 0 U W * (if ¬ ∃ S ∈ H, S ⊆ W then (1 : ℝ) else 0) =
            if ¬ ∃ S ∈ H, S ⊆ ∅ then (1 : ℝ) else 0 := by
        have hsingle : ∀ W ∈ U.powerset, W ≠ ∅ →
            berWeight 0 U W * (if ¬ ∃ S ∈ H, S ⊆ W then (1 : ℝ) else 0) = 0 := by
          intro W _ hWne
          have hpos : W.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hWne)
          simp [berWeight, zero_pow hpos]
        rw [Finset.sum_eq_single ∅ hsingle]
        · simp [berWeight]
        · intro hmem
          exact False.elim (hmem (Finset.empty_mem_powerset U))
      rw [hzero]
      by_cases hηpos : 0 < η
      · have hHne : H.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hcov : IsCover (∅ : Finset (Finset α)) H := by
            intro S hS
            rw [hemp] at hS
            exact False.elim (Finset.notMem_empty S hS)
          have h0 := hthick ∅ hcov
          simp only [Finset.sum_empty] at h0
          linarith
        rcases hHne with ⟨S, hSH⟩
        have hScard : S.card = 0 := Nat.eq_zero_of_le_zero (hH S hSH).2
        have hSemp : S = ∅ := Finset.card_eq_zero.mp hScard
        have hmem0 : (∅ : Finset α) ∈ H := hSemp ▸ hSH
        have hzero_ite : (if ¬ ∃ S ∈ H, S ⊆ (∅ : Finset α) then (1 : ℝ) else 0) = 0 := by
          simp [hmem0]
        rw [hzero_ite]
        linarith
      · split_ifs
        · linarith
        · linarith
    | n + 1 =>
      set b : ℕ := (n + 1) / 2
      have hblt : b < n + 1 := by omega
      have hstep : peelSteps (n + 1) = peelSteps b + 1 := by
        simp only [peelSteps, b]
      rw [hstep, iterProb_succ, ← sum_berWeight_union]
      have hHU : ∀ S ∈ H, S ⊆ U := fun S hS => (hH S hS).1
      have hHcard : ∀ S ∈ H, S.card ≤ n + 1 := fun S hS => (hH S hS).2
      have hinner : ∀ W1 ∈ U.powerset,
          ∑ W2 ∈ U.powerset,
            berWeight q U W1 * berWeight (iterProb q (peelSteps b)) U W2 *
              (if ¬ ∃ S ∈ H, S ⊆ W1 ∪ W2 then (1 : ℝ) else 0) ≤
          berWeight q U W1 *
            ((1 - η) + (∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card) +
              peelTail (4 / (q * r)) b) := by
        intro W1 _
        have hfact :
            ∑ W2 ∈ U.powerset,
              berWeight q U W1 * berWeight (iterProb q (peelSteps b)) U W2 *
                (if ¬ ∃ S ∈ H, S ⊆ W1 ∪ W2 then (1 : ℝ) else 0) =
            berWeight q U W1 *
              ∑ W2 ∈ U.powerset,
                berWeight (iterProb q (peelSteps b)) U W2 *
                  (if ¬ ∃ S ∈ H, S ⊆ W1 ∪ W2 then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W2 _ => by ring
        rw [hfact]
        refine mul_le_mul_of_nonneg_left ?_ (berWeight_nonneg (le_of_lt hq0) hq1 U W1)
        let H' := goodResiduals H W1 b
        have hH' : ∀ T' ∈ H', T' ⊆ U ∧ T'.card ≤ b := by
          intro T' hT'
          rcases Finset.mem_image.mp hT' with ⟨T, hTf, rfl⟩
          rcases Finset.mem_filter.mp hTf with ⟨hTH, hTle⟩
          exact ⟨Finset.Subset.trans Finset.sdiff_subset (hHU T hTH), hTle⟩
        have hbad_nonneg : 0 ≤ ∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card :=
          Finset.sum_nonneg fun Z _ => pow_nonneg (one_div_nonneg.mpr (le_of_lt hr)) _
        have hη'le : η - ∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card ≤ 1 := by linarith
        have hthick' := isThick_goodResiduals hHU hr hthick W1 b
        have hih := ih b hblt H' (η - ∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card)
          hH' hη'le hthick'
        have hind_le :
            ∑ W2 ∈ U.powerset,
              berWeight (iterProb q (peelSteps b)) U W2 *
                (if ¬ ∃ S ∈ H, S ⊆ W1 ∪ W2 then (1 : ℝ) else 0) ≤
            ∑ W2 ∈ U.powerset,
              berWeight (iterProb q (peelSteps b)) U W2 *
                (if ¬ ∃ T' ∈ H', T' ⊆ W2 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun W2 _ => ?_
          refine mul_le_mul_of_nonneg_left ?_
            (berWeight_nonneg (iterProb_nonneg (le_of_lt hq0) hq1 _) (iterProb_le_one hq1 _) U W2)
          by_cases hH'2 : ∃ T' ∈ H', T' ⊆ W2
          · rcases hH'2 with ⟨T', hT'H', hT'W2⟩
            rcases Finset.mem_image.mp hT'H' with ⟨T, hTf, rfl⟩
            have hTH : T ∈ H := (Finset.mem_filter.mp hTf).1
            have hTW : T ⊆ W1 ∪ W2 := by
              intro x hx
              by_cases hxW1 : x ∈ W1
              · exact Finset.mem_union_left _ hxW1
              · exact Finset.mem_union_right _ (hT'W2 (Finset.mem_sdiff.mpr ⟨hx, hxW1⟩))
            have hH12 : ∃ S ∈ H, S ⊆ W1 ∪ W2 := ⟨T, hTH, hTW⟩
            have hH'2' : ∃ T' ∈ H', T' ⊆ W2 := ⟨T \ W1, hT'H', hT'W2⟩
            simp [hH12, hH'2']
          · by_cases hH12 : ∃ S ∈ H, S ⊆ W1 ∪ W2 <;> simp [hH12, hH'2]
        linarith
      have hstep1 := Finset.sum_le_sum hinner
      have hbad_bound := sum_badResiduals_le (U := U) (b := b) hHcard hr hq0 hq1 (by linarith)
      have hpow_bound :
          (2 : ℝ) ^ (n + 1) * (1 / (q * r)) ^ (b + 1) ≤ (4 / (q * r)) ^ (b + 1) := by
        have h2le : n + 1 ≤ 2 * (b + 1) := by omega
        have hpow2 : (2 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ (b + 1) := by
          calc
            (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (2 * (b + 1)) :=
              pow_le_pow_right₀ (by norm_num) h2le
            _ = ((2 : ℝ) ^ 2) ^ (b + 1) := pow_mul _ _ _
            _ = (4 : ℝ) ^ (b + 1) := by norm_num
        calc
          (2 : ℝ) ^ (n + 1) * (1 / (q * r)) ^ (b + 1)
            ≤ (4 : ℝ) ^ (b + 1) * (1 / (q * r)) ^ (b + 1) :=
              mul_le_mul_of_nonneg_right hpow2
                (pow_nonneg (one_div_nonneg.mpr (mul_nonneg (le_of_lt hq0) (le_of_lt hr))) _)
          _ = (4 / (q * r)) ^ (b + 1) := by
              rw [← mul_pow, mul_one_div]
      have hsum_split :
          ∑ W1 ∈ U.powerset,
            berWeight q U W1 *
              ((1 - η) + (∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card) +
                peelTail (4 / (q * r)) b) =
          (1 - η) +
            (∑ W1 ∈ U.powerset, berWeight q U W1 *
              (∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card)) +
            peelTail (4 / (q * r)) b := by
        have hrewrite :
            ∑ W1 ∈ U.powerset,
              berWeight q U W1 *
                ((1 - η) + (∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card) +
                  peelTail (4 / (q * r)) b) =
            (∑ W1 ∈ U.powerset, berWeight q U W1 * (1 - η)) +
              (∑ W1 ∈ U.powerset, berWeight q U W1 *
                (∑ Z ∈ badResiduals U H W1 b, (1 / r) ^ Z.card)) +
              (∑ W1 ∈ U.powerset, berWeight q U W1 * peelTail (4 / (q * r)) b) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun W1 _ => by ring
        rw [hrewrite, ← Finset.sum_mul, ← Finset.sum_mul, sum_berWeight, one_mul, one_mul]
      have htail_eq :
          peelTail (4 / (q * r)) (n + 1) =
            peelTail (4 / (q * r)) b + (4 / (q * r)) ^ (b + 1) := by
        simp only [peelTail, b]
      rw [htail_eq]
      linarith

end CoveringIteration

/-! ### Part 3: Coloring Reduction for Disjoint Sets in a Spread Family -/

section ColoringDisjoint

variable {α : Type*} [DecidableEq α]

/-- Color class `i` of a coloring `c : ↥U → Fin m`. -/
def colorClass (U : Finset α) {m : ℕ} (c : ↥U → Fin m) (i : Fin m) : Finset α :=
  (U.attach.filter (fun x => c x = i)).map ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq α] in
lemma colorClass_subset (U : Finset α) {m : ℕ} (c : ↥U → Fin m) (i : Fin m) :
    colorClass U c i ⊆ U := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
  exact hy

omit [DecidableEq α] in
lemma mem_colorClass {U : Finset α} {m : ℕ} {c : ↥U → Fin m} {i : Fin m} {x : α} :
    x ∈ colorClass U c i ↔ ∃ h : x ∈ U, c ⟨x, h⟩ = i := by
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, hfilt, rfl⟩
    exact ⟨hy, (Finset.mem_filter.mp hfilt).2⟩
  · rintro ⟨hxU, hcx⟩
    refine Finset.mem_map.mpr ⟨⟨x, hxU⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcx⟩

omit [DecidableEq α] in
lemma colorClass_disjoint (U : Finset α) {m : ℕ} (c : ↥U → Fin m) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (colorClass U c i) (colorClass U c j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases mem_colorClass.mp hxi with ⟨hxU, hci⟩
  rcases mem_colorClass.mp hxj with ⟨_, hcj⟩
  exact hij (hci.symm.trans hcj)

lemma card_filter_colorClass_eq (U : Finset α) {m : ℕ} (hm : 1 ≤ m) (i : Fin m)
    {A : Finset α} (hAU : A ⊆ U) :
    (Finset.univ.filter (fun c : ↥U → Fin m => colorClass U c i = A)).card =
      (m - 1) ^ (U.card - A.card) := by
  let S := Finset.univ.filter (fun c : ↥U → Fin m => colorClass U c i = A)
  let T : Finset (↥(U \ A) → {j : Fin m // j ≠ i}) := Finset.univ
  have hbij : S.card = T.card := by
    refine Finset.card_bij
      (fun c hc => fun x : ↥(U \ A) =>
        ⟨c ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, by
          intro hEq
          have hmem : x.1 ∈ colorClass U c i :=
            mem_colorClass.mpr ⟨(Finset.mem_sdiff.mp x.2).1, hEq⟩
          rw [(Finset.mem_filter.mp hc).2] at hmem
          exact (Finset.mem_sdiff.mp x.2).2 hmem⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c1 hc1 c2 hc2 hfun
      funext x
      by_cases hxA : x.1 ∈ A
      · have h1 : x.1 ∈ colorClass U c1 i := by rw [(Finset.mem_filter.mp hc1).2]; exact hxA
        have h2 : x.1 ∈ colorClass U c2 i := by rw [(Finset.mem_filter.mp hc2).2]; exact hxA
        rcases mem_colorClass.mp h1 with ⟨_, h1'⟩
        rcases mem_colorClass.mp h2 with ⟨_, h2'⟩
        exact h1'.trans h2'.symm
      · have hxsdiff : x.1 ∈ U \ A := Finset.mem_sdiff.mpr ⟨x.2, hxA⟩
        have hEq := congrArg (fun f => (f ⟨x.1, hxsdiff⟩).1) hfun
        exact hEq
    · intro g _
      let c : ↥U → Fin m := fun x =>
        if hA : x.1 ∈ A then i else (g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hA⟩⟩).1
      have hcS : c ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext x
        constructor
        · intro hx
          rcases mem_colorClass.mp hx with ⟨hxU, hcx⟩
          by_contra hxA
          dsimp only [c] at hcx
          split_ifs at hcx
          exact (g ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxA⟩⟩).2 hcx
        · intro hxA
          refine mem_colorClass.mpr ⟨hAU hxA, ?_⟩
          dsimp only [c]
          split_ifs
          rfl
      refine ⟨c, hcS, ?_⟩
      funext x
      apply Subtype.ext
      dsimp only [c]
      have hxnotA : x.1 ∉ A := (Finset.mem_sdiff.mp x.2).2
      split_ifs
      rfl
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hAU]
  have hcard_ne : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {j : Fin m // j = i} = 1 := Fintype.card_unique
    omega
  rw [hcard_ne]

lemma sum_colorClass_indicator (U : Finset α) {m : ℕ} (hm : 1 ≤ m) (i : Fin m)
    (P : Finset α → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun c : ↥U → Fin m => P (colorClass U c i))).card : ℝ) =
      ((m : ℝ) ^ U.card) *
        ∑ A ∈ U.powerset, berWeight (1 / (m : ℝ)) U A * (if P A then (1 : ℝ) else 0) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hpart :
      Finset.univ.filter (fun c : ↥U → Fin m => P (colorClass U c i)) =
        (U.powerset.filter P).biUnion
          (fun A => Finset.univ.filter (fun c : ↥U → Fin m => colorClass U c i = A)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powerset]
    constructor
    · intro hP
      exact ⟨colorClass U c i, ⟨colorClass_subset U c i, hP⟩, rfl⟩
    · rintro ⟨A, ⟨_, hPA⟩, rfl⟩
      exact hPA
  have hdisj :
      Set.PairwiseDisjoint (U.powerset.filter P : Set (Finset α))
        (fun A => Finset.univ.filter (fun c : ↥U → Fin m => colorClass U c i = A)) := by
    intro A _ B _ hAB
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hcA hcB
    exact hAB ((Finset.mem_filter.mp hcA).2.symm.trans (Finset.mem_filter.mp hcB).2)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  rw [Finset.mul_sum]
  have hfilter :
      ∑ A ∈ U.powerset,
        ((m : ℝ) ^ U.card) * (berWeight (1 / (m : ℝ)) U A * (if P A then (1 : ℝ) else 0)) =
      ∑ A ∈ U.powerset.filter P,
        ((m : ℝ) ^ U.card) * berWeight (1 / (m : ℝ)) U A := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> ring
  rw [hfilter]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  rw [card_filter_colorClass_eq U hm i hAU]
  have hAUc : A.card ≤ U.card := Finset.card_le_card hAU
  rw [Nat.cast_pow, Nat.cast_sub hm, Nat.cast_one]
  unfold berWeight
  have hmpow : (m : ℝ) ^ U.card = (m : ℝ) ^ A.card * (m : ℝ) ^ (U.card - A.card) := by
    rw [← pow_add, Nat.add_sub_of_le hAUc]
  rw [hmpow]
  have h1 : (m : ℝ) ^ A.card * (1 / (m : ℝ)) ^ A.card = 1 := by
    rw [← mul_pow, mul_one_div_cancel hmne, one_pow]
  have h2 : (m : ℝ) ^ (U.card - A.card) * (1 - 1 / (m : ℝ)) ^ (U.card - A.card) =
      ((m : ℝ) - 1) ^ (U.card - A.card) := by
    rw [← mul_pow]
    congr 1
    field_simp [hmne]
  calc
    ((m : ℝ) - 1) ^ (U.card - A.card)
      = (1 : ℝ) * ((m : ℝ) - 1) ^ (U.card - A.card) := (one_mul _).symm
    _ = ((m : ℝ) ^ A.card * (1 / (m : ℝ)) ^ A.card) *
          ((m : ℝ) ^ (U.card - A.card) * (1 - 1 / (m : ℝ)) ^ (U.card - A.card)) := by
        rw [h1, h2]
    _ = (m : ℝ) ^ A.card * (m : ℝ) ^ (U.card - A.card) *
          ((1 / (m : ℝ)) ^ A.card * (1 - 1 / (m : ℝ)) ^ (U.card - A.card)) := by ring

/-- If a random `1 / (2p)`-subset misses a family `F` of nonempty sets with probability
strictly less than `1 / 2`, then `F` contains `p` pairwise disjoint sets. -/
lemma exists_disjoint_of_berWeight_miss_lt_half {U : Finset α} {F : Finset (Finset α)}
    (hFne : ∀ S ∈ F, S.Nonempty)
    {p : ℕ} (hp : 1 ≤ p)
    (hmiss :
      ∑ W ∈ U.powerset, berWeight (1 / ((2 * p : ℕ) : ℝ)) U W *
          (if ¬ ∃ S ∈ F, S ⊆ W then (1 : ℝ) else 0) < 1 / 2) :
    ∃ G ⊆ F, G.card = p ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B := by
  let m : ℕ := 2 * p
  have hm : 1 ≤ m := by omega
  have hhit :
      (1 / 2 : ℝ) <
        ∑ W ∈ U.powerset, berWeight (1 / (m : ℝ)) U W *
          (if ∃ S ∈ F, S ⊆ W then (1 : ℝ) else 0) := by
    have hsum1 :
        ∑ W ∈ U.powerset, berWeight (1 / (m : ℝ)) U W *
            (if ∃ S ∈ F, S ⊆ W then (1 : ℝ) else 0) +
        ∑ W ∈ U.powerset, berWeight (1 / (m : ℝ)) U W *
            (if ¬ ∃ S ∈ F, S ⊆ W then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ W ∈ U.powerset,
          berWeight (1 / (m : ℝ)) U W * (if ∃ S ∈ F, S ⊆ W then (1 : ℝ) else 0) +
          berWeight (1 / (m : ℝ)) U W * (if ¬ ∃ S ∈ F, S ⊆ W then (1 : ℝ) else 0) =
          berWeight (1 / (m : ℝ)) U W := by
        intro W _
        by_cases h : ∃ S ∈ F, S ⊆ W <;> simp [h]
      rw [Finset.sum_congr rfl hpt, sum_berWeight]
    linarith
  let goodColors (c : ↥U → Fin m) : Finset (Fin m) :=
    Finset.univ.filter (fun i => ∃ S ∈ F, S ⊆ colorClass U c i)
  have hdouble :
      ∑ c : ↥U → Fin m, ((goodColors c).card : ℝ) =
      ∑ i : Fin m,
        ((Finset.univ.filter (fun c : ↥U → Fin m => ∃ S ∈ F, S ⊆ colorClass U c i)).card : ℝ) := by
    have hnat :
        ∑ c : ↥U → Fin m, (goodColors c).card =
        ∑ i : Fin m,
          (Finset.univ.filter (fun c : ↥U → Fin m => ∃ S ∈ F, S ⊆ colorClass U c i)).card := by
      simp_rw [goodColors, Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  have hmpos : (0 : ℝ) < (m : ℝ) ^ U.card := pow_pos (by exact_mod_cast hm) _
  have htotal :
      ((p : ℝ) * ((m : ℝ) ^ U.card)) < ∑ c : ↥U → Fin m, ((goodColors c).card : ℝ) := by
    rw [hdouble]
    have heach : ∀ i : Fin m,
        ((Finset.univ.filter (fun c : ↥U → Fin m => ∃ S ∈ F, S ⊆ colorClass U c i)).card : ℝ) =
          ((m : ℝ) ^ U.card) *
            ∑ W ∈ U.powerset, berWeight (1 / (m : ℝ)) U W *
              (if ∃ S ∈ F, S ⊆ W then (1 : ℝ) else 0) :=
      fun i => sum_colorClass_indicator U hm i (fun W => ∃ S ∈ F, S ⊆ W)
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm2p : (m : ℝ) = 2 * (p : ℝ) := by exact_mod_cast rfl
    have hmul :
        (p : ℝ) * (m : ℝ) ^ U.card = (m : ℝ) * ((m : ℝ) ^ U.card * (1 / 2)) := by
      rw [hm2p]
      ring
    rw [hmul]
    have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hhit hmpos) hmRpos
  have hex_c : ∃ c : ↥U → Fin m, p ≤ (goodColors c).card := by
    by_contra hall
    push Not at hall
    have hle :
        ∑ c : ↥U → Fin m, ((goodColors c).card : ℝ) ≤
          ∑ _c : ↥U → Fin m, (p : ℝ) := by
      refine Finset.sum_le_sum fun c _ => ?_
      exact_mod_cast le_of_lt (hall c)
    have hcard_fun : (Finset.univ : Finset (↥U → Fin m)).card = m ^ U.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [Finset.sum_const, hcard_fun, nsmul_eq_mul] at hle
    have hcast : ((m ^ U.card : ℕ) : ℝ) * (p : ℝ) = (p : ℝ) * (m : ℝ) ^ U.card := by
      push_cast
      ring
    linarith
  rcases hex_c with ⟨c, hc⟩
  rcases Finset.exists_subset_card_eq hc with ⟨I, hIsub, hIcard⟩
  let pick (i : Fin m) : Finset α :=
    if h : ∃ S ∈ F, S ⊆ colorClass U c i then Classical.choose h else ∅
  have hpick_spec : ∀ i ∈ I, pick i ∈ F ∧ pick i ⊆ colorClass U c i := by
    intro i hi
    have hgi : ∃ S ∈ F, S ⊆ colorClass U c i := (Finset.mem_filter.mp (hIsub hi)).2
    dsimp only [pick]
    split_ifs
    exact Classical.choose_spec hgi
  have hpick_inj : Set.InjOn pick (I : Set (Fin m)) := by
    intro i hi j hj heq
    by_contra hij
    have hdi : Disjoint (pick i) (pick j) :=
      Disjoint.mono (hpick_spec i hi).2 (hpick_spec j hj).2 (colorClass_disjoint U c hij)
    rw [heq] at hdi
    have hemp : pick j = ∅ := disjoint_self.mp hdi
    exact (hFne (pick j) (hpick_spec j hj).1).ne_empty hemp
  refine ⟨I.image pick, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    exact (hpick_spec i hi).1
  · rw [Finset.card_image_of_injOn hpick_inj, hIcard]
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hAB (congrArg pick h)
    exact Disjoint.mono (hpick_spec i hi).2 (hpick_spec j hj).2 (colorClass_disjoint U c hij)

end ColoringDisjoint

/-! ### Part 4: Maximal-Kernel Reduction and Rao's Improved Sunflower Lemma -/

section RaoSunflower

variable {α : Type*} [DecidableEq α]

/-- Maximal-kernel reduction: if a `w`-uniform family `F` has `|F| > r ^ w` (`r > 0`),
then there is a core `Z` with `|Z| < w` such that the link family
`F_Z = {S \ Z : S ∈ F, Z ⊆ S}` is nonempty, `(w - |Z|)`-uniform, and `r`-spread. -/
lemma exists_spread_link {w : ℕ} {r : ℝ} (hr : 0 < r)
    {F : Finset (Finset α)} (hFunif : ∀ S ∈ F, S.card = w)
    (hFcard : r ^ w < (F.card : ℝ)) :
    ∃ Z : Finset α,
      Z.card < w ∧
      let FZ := (F.filter (fun S => Z ⊆ S)).image (fun S => S \ Z)
      FZ.Nonempty ∧
      (∀ T ∈ FZ, T.card = w - Z.card ∧ Disjoint T Z ∧ T ∪ Z ∈ F) ∧
      IsSpread r FZ := by
  let U : Finset α := F.biUnion id
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hFcard
    linarith [pow_pos hr w]
  have hUpne : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset U⟩
  let score : Finset α → ℝ :=
    fun Z => r ^ Z.card * ((F.filter (fun S => Z ⊆ S)).card : ℝ)
  rcases Finset.exists_max_image U.powerset score hUpne with ⟨Z, hZU, hZmax⟩
  have hscore_empty : score ∅ = (F.card : ℝ) := by
    simp [score]
  have hscore_ge : (F.card : ℝ) ≤ score Z := by
    rw [← hscore_empty]
    exact hZmax ∅ (Finset.empty_mem_powerset U)
  have hscore_gt : r ^ w < score Z := lt_of_lt_of_le hFcard hscore_ge
  let Ffilt := F.filter (fun S => Z ⊆ S)
  let FZ := Ffilt.image (fun S => S \ Z)
  have hFfilt_ne : Ffilt.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : score Z = 0 := by
      dsimp only [score]
      change r ^ Z.card * (Ffilt.card : ℝ) = 0
      rw [hemp]
      simp
    linarith [pow_pos hr w]
  have hZle : Z.card ≤ w := by
    rcases hFfilt_ne with ⟨S, hS⟩
    have hSF : S ∈ F := (Finset.mem_filter.mp hS).1
    have hZS : Z ⊆ S := (Finset.mem_filter.mp hS).2
    rw [← hFunif S hSF]
    exact Finset.card_le_card hZS
  have hZlt : Z.card < w := by
    by_contra hge
    have hZeq : Z.card = w := by omega
    have hFfilt_le1 : Ffilt.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro S1 hS1 S2 hS2
      have h1 : S1 = Z :=
        (Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hS1).2
          (by rw [hFunif S1 (Finset.mem_filter.mp hS1).1, hZeq])).symm
      have h2 : S2 = Z :=
        (Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hS2).2
          (by rw [hFunif S2 (Finset.mem_filter.mp hS2).1, hZeq])).symm
      exact h1.trans h2.symm
    have hle : score Z ≤ r ^ w := by
      dsimp only [score]
      rw [hZeq]
      have hc : (Ffilt.card : ℝ) ≤ 1 := by exact_mod_cast hFfilt_le1
      nlinarith [pow_pos hr w]
    linarith
  have hinj : Set.InjOn (fun S : Finset α => S \ Z) (Ffilt : Set (Finset α)) := by
    intro S1 hS1 S2 hS2 heq
    dsimp only at heq
    have h1 : Z ⊆ S1 := (Finset.mem_filter.mp hS1).2
    have h2 : Z ⊆ S2 := (Finset.mem_filter.mp hS2).2
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
  have hFZcard : FZ.card = Ffilt.card := Finset.card_image_of_injOn hinj
  refine ⟨Z, hZlt, hFfilt_ne.image _, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    have hSF : S ∈ F := (Finset.mem_filter.mp hS).1
    have hZS : Z ⊆ S := (Finset.mem_filter.mp hS).2
    refine ⟨?_, disjoint_sdiff_self_left, ?_⟩
    · rw [Finset.card_sdiff_of_subset hZS, hFunif S hSF]
    · rw [Finset.sdiff_union_of_subset hZS]
      exact hSF
  · intro Y
    by_cases hcond : Disjoint Y Z ∧ Y ⊆ U
    · rcases hcond with ⟨hdisjYZ, hYU⟩
      have hZYU : Z ∪ Y ∈ U.powerset :=
        Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hZU) hYU)
      have hfilt_eq :
          (FZ.filter (fun T => Y ⊆ T)).card =
            (F.filter (fun S => Z ∪ Y ⊆ S)).card := by
        refine Finset.card_bij (fun T _ => T ∪ Z) ?_ ?_ ?_
        · intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTFZ, hYT⟩
          rcases Finset.mem_image.mp hTFZ with ⟨S, hSFf, rfl⟩
          have hSF : S ∈ F := (Finset.mem_filter.mp hSFf).1
          have hZS : Z ⊆ S := (Finset.mem_filter.mp hSFf).2
          rw [Finset.sdiff_union_of_subset hZS]
          exact Finset.mem_filter.mpr ⟨hSF, Finset.union_subset hZS
            (Finset.Subset.trans hYT Finset.sdiff_subset)⟩
        · intro T1 hT1 T2 hT2 heq
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hT1).1 with ⟨S1, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hT2).1 with ⟨S2, _, rfl⟩
          have hd1 : Disjoint (S1 \ Z) Z := disjoint_sdiff_self_left
          have hd2 : Disjoint (S2 \ Z) Z := disjoint_sdiff_self_left
          have h1 := Finset.union_sdiff_cancel_right hd1
          have h2 := Finset.union_sdiff_cancel_right hd2
          rw [← h1, ← h2, heq]
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSF, hZYS⟩
          have hZS : Z ⊆ S := Finset.Subset.trans Finset.subset_union_left hZYS
          have hYS : Y ⊆ S := Finset.Subset.trans Finset.subset_union_right hZYS
          refine ⟨S \ Z, Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.sdiff_union_of_subset hZS⟩
          · exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, hZS⟩, rfl⟩
          · intro y hy
            exact Finset.mem_sdiff.mpr ⟨hYS hy, Finset.disjoint_left.mp hdisjYZ hy⟩
      have hmax := hZmax (Z ∪ Y) hZYU
      dsimp only [score] at hmax
      rw [Finset.card_union_of_disjoint hdisjYZ.symm, pow_add] at hmax
      rw [hfilt_eq, hFZcard]
      rw [le_div_iff₀ (pow_pos hr Y.card)]
      have hrZpos : 0 < r ^ Z.card := pow_pos hr Z.card
      nlinarith
    · have hemp : FZ.filter (fun T => Y ⊆ T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T hT hYT
        rcases Finset.mem_image.mp hT with ⟨S, hSFf, rfl⟩
        have hSF : S ∈ F := (Finset.mem_filter.mp hSFf).1
        have hdisj : Disjoint Y Z :=
          Disjoint.mono_left hYT disjoint_sdiff_self_left
        have hYU : Y ⊆ U := by
          intro y hy
          exact Finset.mem_biUnion.mpr ⟨S, hSF, Finset.sdiff_subset (hYT hy)⟩
        exact hcond ⟨hdisj, hYU⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hr) _)

/-- **Rao (2020) / ALWZ Improved Sunflower Lemma**: there exists an absolute constant
`C > 0` such that any `w`-uniform family `F` (`w ≥ 1`) with
`(C * p * Real.log (p * w + 2)) ^ w < F.card` (`p ≥ 2`) contains a `p`-sunflower. -/
theorem rao_sunflower :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [DecidableEq α] (w p : ℕ), 1 ≤ w → 2 ≤ p →
      ∀ F : Finset (Finset α), (∀ S ∈ F, S.card = w) →
      (C * (p : ℝ) * Real.log ((p : ℝ) * (w : ℝ) + 2)) ^ w < (F.card : ℝ) →
      ∃ G ⊆ F, IsSunflower p G := by
  refine ⟨128, by norm_num, ?_⟩
  intro α _ w p hw hp F hFunif hFcard
  set L : ℝ := Real.log ((p : ℝ) * (w : ℝ) + 2)
  set r : ℝ := 128 * (p : ℝ) * L
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hpw2 : (2 : ℝ) ≤ (p : ℝ) * (w : ℝ) + 2 := by
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    nlinarith
  have hLgt : (1 / 2 : ℝ) < L := by
    exact lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hpw2)
  have hLpos : 0 < L := by linarith
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hr_ge : 128 ≤ r := by
    dsimp only [r]
    nlinarith
  have hr_pos : 0 < r := by linarith
  rcases exists_spread_link hr_pos hFunif hFcard with ⟨Z, hZlt, hFZne, hFZprop, hFZspread⟩
  let FZ := (F.filter (fun S => Z ⊆ S)).image (fun S => S \ Z)
  set w' : ℕ := w - Z.card
  have hw'1 : 1 ≤ w' := by omega
  have hw'le : w' ≤ w := Nat.sub_le w Z.card
  let U : Finset α := FZ.biUnion id
  have hFZU : ∀ T ∈ FZ, T ⊆ U ∧ T.card ≤ w' := by
    intro T hT
    refine ⟨?_, le_of_eq (hFZprop T hT).1⟩
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨T, hT, hx⟩
  have hFZnonempty : ∀ T ∈ FZ, T.Nonempty := by
    intro T hT
    rw [← Finset.card_pos, (hFZprop T hT).1]
    omega
  set q : ℝ := 17 / r
  have hq0 : 0 < q := div_pos (by norm_num) hr_pos
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    rw [div_le_one hr_pos]
    linarith
  have hqr : q * r = 17 := by
    dsimp only [q]
    field_simp [ne_of_gt hr_pos]
  have hthick : IsThick r 1 FZ := isThick_one_of_isSpread hFZne hFZspread
  have hmiss_iter := thick_berWeight_miss_le hr_pos hq0 hq1 (by linarith) w' FZ 1 hFZU le_rfl hthick
  have htail_lt : peelTail (4 / (q * r)) w' < 1 / 2 := by
    rw [hqr]
    have h1 := peelTail_le_geom (x := (4 : ℝ) / 17) (by norm_num) (by norm_num) w'
    have h2 := sum_geom_pow_le (x := (4 : ℝ) / 17) (by norm_num) (by norm_num) (peelSteps w')
    linarith
  have hsteps_le : (peelSteps w' : ℝ) ≤ 2 * L := by
    have h2pow : (2 : ℝ) ^ peelSteps w' ≤ (p : ℝ) * (w : ℝ) + 2 := by
      have hnat : 2 ^ peelSteps w' ≤ 2 * w' := two_pow_peelSteps_le hw'1
      have hcast : ((2 : ℝ) ^ peelSteps w') ≤ 2 * (w' : ℝ) := by exact_mod_cast hnat
      have hw'R : (w' : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw'le
      nlinarith
    have hlog_le : Real.log ((2 : ℝ) ^ peelSteps w') ≤ L :=
      Real.log_le_log (pow_pos (by norm_num) _) h2pow
    rw [Real.log_pow] at hlog_le
    nlinarith
  have hqtot_le : iterProb q (peelSteps w') ≤ 1 / ((2 * p : ℕ) : ℝ) := by
    have h1 := iterProb_le_mul (le_of_lt hq0) hq1 (peelSteps w')
    have h2 : (peelSteps w' : ℝ) * q ≤ (2 * L) * (17 / r) :=
      mul_le_mul_of_nonneg_right hsteps_le (le_of_lt hq0)
    have h3 : (2 * L) * (17 / r) ≤ 1 / ((2 * p : ℕ) : ℝ) := by
      have h2p : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by exact_mod_cast rfl
      rw [h2p]
      dsimp only [r]
      have hppos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
      have hrne : 128 * (p : ℝ) * L ≠ 0 := by positivity
      have h2pne : 2 * (p : ℝ) ≠ 0 := by positivity
      have hgoal : (2 * L * 17) * (2 * (p : ℝ)) ≤ 128 * (p : ℝ) * L := by nlinarith
      calc
        2 * L * (17 * (128 * (p : ℝ) * L)⁻¹)
          = (2 * L * 17) / (128 * (p : ℝ) * L) := by ring
        _ ≤ 1 / (2 * (p : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ = (2 * (p : ℝ))⁻¹ := by rw [one_div]
    exact le_trans h1 (le_trans h2 h3)
  have hq2p_le1 : 1 / ((2 * p : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < 2 * p by omega))]
    exact_mod_cast (show 1 ≤ 2 * p by omega)
  have hmiss_2p :
      ∑ W ∈ U.powerset, berWeight (1 / ((2 * p : ℕ) : ℝ)) U W *
          (if ¬ ∃ S ∈ FZ, S ⊆ W then (1 : ℝ) else 0) < 1 / 2 := by
    have hanti := sum_berWeight_antitone
      (iterProb_nonneg (le_of_lt hq0) hq1 (peelSteps w')) hqtot_le hq2p_le1 U
      (fun W => if ¬ ∃ S ∈ FZ, S ⊆ W then (1 : ℝ) else 0)
      (fun A B hAB => by
        by_cases hA : ∃ S ∈ FZ, S ⊆ A
        · rcases hA with ⟨S, hSFZ, hSA⟩
          have hA' : ∃ S ∈ FZ, S ⊆ A := ⟨S, hSFZ, hSA⟩
          have hB : ∃ S ∈ FZ, S ⊆ B := ⟨S, hSFZ, Finset.Subset.trans hSA hAB⟩
          simp [hA', hB]
        · by_cases hB : ∃ S ∈ FZ, S ⊆ B <;> simp [hA, hB])
    linarith
  rcases exists_disjoint_of_berWeight_miss_lt_half hFZnonempty (by omega) hmiss_2p with
    ⟨G', hG'sub, hG'card, hG'disj⟩
  let G := G'.image (fun T => T ∪ Z)
  have hGinj : Set.InjOn (fun T : Finset α => T ∪ Z) (G' : Set (Finset α)) := by
    intro T1 hT1 T2 hT2 heq
    dsimp only at heq
    have hd1 : Disjoint T1 Z := (hFZprop T1 (hG'sub hT1)).2.1
    have hd2 : Disjoint T2 Z := (hFZprop T2 (hG'sub hT2)).2.1
    rw [← Finset.union_sdiff_cancel_right hd1, ← Finset.union_sdiff_cancel_right hd2, heq]
  refine ⟨G, ?_, ?_, Z, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨T, hTG', rfl⟩
    exact (hFZprop T (hG'sub hTG')).2.2
  · rw [Finset.card_image_of_injOn hGinj, hG'card]
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨T1, hT1, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨T2, hT2, rfl⟩
    have hTne : T1 ≠ T2 := fun h => hAB (congrArg (fun T => T ∪ Z) h)
    have hdisj12 : Disjoint T1 T2 := hG'disj T1 hT1 T2 hT2 hTne
    rw [← Finset.inter_union_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj12,
      Finset.empty_union]

end RaoSunflower

/-! ### Part 5: Section 3 Greedy Hypergraph Matching Count -/

section GreedyMatching

variable {α : Type*} [DecidableEq α]

/-- Ordered `l`-tuples of pairwise disjoint edges in a hypergraph `H`. -/
def orderedMatchings (H : Finset (Finset α)) (l : ℕ) : Finset (Fin l → Finset α) :=
  (Fintype.piFinset (fun _ : Fin l => H)).filter
    (fun f => ∀ i j : Fin l, i ≠ j → Disjoint (f i) (f j))

/-- Unordered `l`-matchings (sets of `l` pairwise disjoint edges) in a hypergraph `H`. -/
def unorderedMatchings (H : Finset (Finset α)) (l : ℕ) : Finset (Finset (Finset α)) :=
  (H.powersetCard l).filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)

lemma card_orderedMatchings_succ_ge {H : Finset (Finset α)} {h Δ k : ℕ}
    (hHcard : ∀ e ∈ H, e.card ≤ h)
    (hdeg : ∀ v : α, (H.filter (fun e => v ∈ e)).card ≤ Δ) :
    (orderedMatchings H k).card * (H.card - k * h * Δ) ≤
      (orderedMatchings H (k + 1)).card := by
  let extEdges (f : Fin k → Finset α) : Finset (Finset α) :=
    H.filter (fun e => ∀ i : Fin k, Disjoint (f i) e)
  have hext_ge : ∀ f ∈ orderedMatchings H k, H.card - k * h * Δ ≤ (extEdges f).card := by
    intro f hf
    have hfH : ∀ i : Fin k, f i ∈ H :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
    let V : Finset α := Finset.univ.biUnion f
    have hVcard : V.card ≤ k * h := by
      calc
        V.card ≤ ∑ i : Fin k, (f i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, h := Finset.sum_le_sum fun i _ => hHcard (f i) (hfH i)
        _ = k * h := by simp
    let bad := H.filter (fun e => ¬ ∀ i : Fin k, Disjoint (f i) e)
    have hbad_sub : bad ⊆ V.biUnion (fun v => H.filter (fun e => v ∈ e)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hnot⟩
      push Not at hnot
      rcases hnot with ⟨i, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨v, hvfi, hve⟩
      exact Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvfi⟩,
          Finset.mem_filter.mpr ⟨heH, hve⟩⟩
    have hbad_card : bad.card ≤ k * h * Δ := by
      calc
        bad.card ≤ (V.biUnion (fun v => H.filter (fun e => v ∈ e))).card :=
          Finset.card_le_card hbad_sub
        _ ≤ ∑ v ∈ V, (H.filter (fun e => v ∈ e)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ V, Δ := Finset.sum_le_sum fun v _ => hdeg v
        _ = V.card * Δ := by simp
        _ ≤ k * h * Δ := Nat.mul_le_mul_right Δ hVcard
    have hsum : (extEdges f).card + bad.card = H.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    omega
  let P := (orderedMatchings H k).sigma extEdges
  have hP_ge : (orderedMatchings H k).card * (H.card - k * h * Δ) ≤ P.card := by
    rw [Finset.card_sigma]
    calc
      (orderedMatchings H k).card * (H.card - k * h * Δ)
        = ∑ _f ∈ orderedMatchings H k, (H.card - k * h * Δ) := by simp
      _ ≤ ∑ f ∈ orderedMatchings H k, (extEdges f).card :=
          Finset.sum_le_sum hext_ge
  let glue : (Σ _ : Fin k → Finset α, Finset α) → (Fin (k + 1) → Finset α) :=
    fun p => Fin.snoc p.1 p.2
  have hglue_mem : ∀ p ∈ P, glue p ∈ orderedMatchings H (k + 1) := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hpf, hpe⟩
    rcases Finset.mem_filter.mp hpf with ⟨hpfH, hpfDisj⟩
    rcases Finset.mem_filter.mp hpe with ⟨hpeH, hpeDisj⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [glue] using hpeH
      · intro j
        simpa [glue] using Fintype.mem_piFinset.mp hpfH j
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij
          exact False.elim (hij rfl)
        · intro j' _
          simpa [glue] using (hpeDisj j').symm
      · intro i'
        refine Fin.lastCases ?_ ?_ j
        · intro _
          simpa [glue] using hpeDisj i'
        · intro j' hij
          have hne : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
          simpa [glue] using hpfDisj i' j' hne
  have hglue_inj : Set.InjOn glue (P : Set (Σ _ : Fin k → Finset α, Finset α)) := by
    intro p1 _ p2 _ heq
    have h2 : p1.2 = p2.2 := by
      have h := congrFun heq (Fin.last k)
      simpa [glue] using h
    have h1 : p1.1 = p2.1 := by
      funext j
      have h := congrFun heq (Fin.castSucc j)
      simpa [glue] using h
    cases p1
    cases p2
    dsimp only at h1 h2
    subst h1
    subst h2
    rfl
  have hP_le : P.card ≤ (orderedMatchings H (k + 1)).card := by
    rw [← Finset.card_image_of_injOn hglue_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hglue_mem)
  exact le_trans hP_ge hP_le

lemma card_orderedMatchings_nat_ge {H : Finset (Finset α)} {h Δ l : ℕ}
    (hHcard : ∀ e ∈ H, e.card ≤ h)
    (hdeg : ∀ v : α, (H.filter (fun e => v ∈ e)).card ≤ Δ) :
    ∀ k ≤ l, (H.card - l * h * Δ) ^ k ≤ (orderedMatchings H k).card := by
  intro k
  induction k with
  | zero =>
    intro _
    have hne : (orderedMatchings H 0).Nonempty := by
      refine ⟨(Fin.elim0 : Fin 0 → Finset α),
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i : Fin 0 => Fin.elim0 i, ?_⟩⟩
      intro i
      exact Fin.elim0 i
    simpa using hne.card_pos
  | succ k ih =>
    intro hkl
    have hk : k ≤ l := by omega
    have h1 := ih hk
    have h2 := card_orderedMatchings_succ_ge (k := k) hHcard hdeg
    have h3 : H.card - l * h * Δ ≤ H.card - k * h * Δ :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right Δ (Nat.mul_le_mul_right h hk)) H.card
    rw [pow_succ]
    exact le_trans (Nat.mul_le_mul h1 h3) h2

/-- Greedy lower bound on ordered `l`-tuples of pairwise disjoint edges in an
`h`-bounded hypergraph `H` with maximum vertex degree at most `Δ`. -/
theorem greedy_ordered_matching_count {H : Finset (Finset α)} {h Δ l : ℕ}
    (hHcard : ∀ e ∈ H, e.card ≤ h)
    (hdeg : ∀ v : α, (H.filter (fun e => v ∈ e)).card ≤ Δ)
    (hcond : 2 * l * h * Δ ≤ H.card) :
    ((H.card : ℝ) / 2) ^ l ≤ ((orderedMatchings H l).card : ℝ) := by
  have hnat := card_orderedMatchings_nat_ge hHcard hdeg l le_rfl
  have hcast : ((H.card - l * h * Δ : ℕ) : ℝ) ^ l ≤ ((orderedMatchings H l).card : ℝ) := by
    exact_mod_cast hnat
  have hsub_le : l * h * Δ ≤ H.card := by
    have h1 : l * h * Δ ≤ 2 * (l * h * Δ) := Nat.le_mul_of_pos_left _ (by decide)
    have h2 : 2 * (l * h * Δ) = 2 * l * h * Δ := by ring
    omega
  have hhalf : (H.card : ℝ) / 2 ≤ ((H.card - l * h * Δ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsub_le]
    have hcondR : 2 * ((l * h * Δ : ℕ) : ℝ) ≤ (H.card : ℝ) := by
      have hrew : 2 * (l * h * Δ) = 2 * l * h * Δ := by ring
      exact_mod_cast (hrew.symm ▸ hcond)
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hhalf l
  exact le_trans hpow hcast

lemma card_orderedMatchings_le_factorial_mul_unordered {H : Finset (Finset α)} {l : ℕ}
    (hHne : ∀ e ∈ H, e.Nonempty) :
    (orderedMatchings H l).card ≤ l.factorial * (unorderedMatchings H l).card := by
  let toSet : (Fin l → Finset α) → Finset (Finset α) := fun f => Finset.univ.image f
  have hmaps : ∀ f ∈ orderedMatchings H l, toSet f ∈ unorderedMatchings H l := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfH, hfDisj⟩
    have hinj : Function.Injective f := by
      intro i j heq
      by_contra hij
      have hd := hfDisj i j hij
      rw [heq] at hd
      exact (hHne (f j) (Fintype.mem_piFinset.mp hfH j)).ne_empty (disjoint_self.mp hd)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact Fintype.mem_piFinset.mp hfH i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      exact hfDisj i j (fun h => hAB (congrArg f h))
  have hfiber : ∀ M ∈ unorderedMatchings H l,
      ((orderedMatchings H l).filter (fun f => toSet f = M)).card ≤ l.factorial := by
    intro M hM
    have hMcard : M.card = l := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1).2
    have hbij :
        ((orderedMatchings H l).filter (fun f => toSet f = M)).card ≤
          Fintype.card (Fin l ≃ ↥M) := by
      let S := (orderedMatchings H l).filter (fun f => toSet f = M)
      have hcard_le : S.card ≤ (Finset.univ : Finset (Fin l ≃ ↥M)).card := by
        refine Finset.card_le_card_of_injOn
          (fun f =>
            if h : f ∈ S then
              Equiv.ofBijective (fun i : Fin l =>
                ⟨f i, by
                  have hto : toSet f = M := (Finset.mem_filter.mp h).2
                  rw [← hto]
                  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
                (by
                  have hord := (Finset.mem_filter.mp h).1
                  rcases Finset.mem_filter.mp hord with ⟨hfH, hfDisj⟩
                  have hinj : Function.Injective (fun i : Fin l =>
                      (⟨f i, by
                        have hto : toSet f = M := (Finset.mem_filter.mp h).2
                        rw [← hto]
                        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : ↥M)) := by
                    intro i j heq
                    have hfeq : f i = f j := congrArg Subtype.val heq
                    by_contra hij
                    have hd := hfDisj i j hij
                    rw [hfeq] at hd
                    exact (hHne (f j) (Fintype.mem_piFinset.mp hfH j)).ne_empty
                      (disjoint_self.mp hd)
                  have hcardeq : Fintype.card (Fin l) = Fintype.card ↥M := by
                    rw [Fintype.card_fin, Fintype.card_coe, hMcard]
                  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardeq⟩)
            else
              Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hMcard]))
          (fun _ _ => Finset.mem_univ _) ?_
        intro f1 hf1 f2 hf2 heq
        dsimp only at heq
        split_ifs at heq with h1 h2
        · funext i
          have h := congrArg (fun e : Fin l ≃ ↥M => (e i).val) heq
          simpa using h
        · exact False.elim (h2 hf2)
        · exact False.elim (h1 hf1)
        · exact False.elim (h1 hf1)
      simpa using hcard_le
    have hfact : Fintype.card (Fin l ≃ ↥M) = l.factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq
        (by rw [Fintype.card_fin, Fintype.card_coe, hMcard])), Fintype.card_fin]
    exact hfact ▸ hbij
  have hpart :
      orderedMatchings H l =
        (unorderedMatchings H l).biUnion
          (fun M => (orderedMatchings H l).filter (fun f => toSet f = M)) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hf
      exact ⟨toSet f, hmaps f hf, hf, rfl⟩
    · rintro ⟨_, _, hf, _⟩
      exact hf
  have hdisj :
      Set.PairwiseDisjoint (unorderedMatchings H l : Set (Finset (Finset α)))
        (fun M => (orderedMatchings H l).filter (fun f => toSet f = M)) := by
    intro M1 _ M2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
  rw [hpart, Finset.card_biUnion hdisj]
  calc
    ∑ M ∈ unorderedMatchings H l,
        ((orderedMatchings H l).filter (fun f => toSet f = M)).card
      ≤ ∑ _M ∈ unorderedMatchings H l, l.factorial := Finset.sum_le_sum hfiber
    _ = (unorderedMatchings H l).card * l.factorial := by simp
    _ = l.factorial * (unorderedMatchings H l).card := mul_comm _ _

/-- Greedy lower bound on unordered `l`-matchings in an `h`-bounded hypergraph `H`
of nonempty edges with maximum vertex degree at most `Δ`. -/
theorem greedy_unordered_matching_count {H : Finset (Finset α)} {h Δ l : ℕ}
    (hHcard : ∀ e ∈ H, e.card ≤ h)
    (hHne : ∀ e ∈ H, e.Nonempty)
    (hdeg : ∀ v : α, (H.filter (fun e => v ∈ e)).card ≤ Δ)
    (hcond : 2 * l * h * Δ ≤ H.card) :
    ((H.card : ℝ) / (2 * (l : ℝ))) ^ l ≤ ((unorderedMatchings H l).card : ℝ) := by
  by_cases hl : l = 0
  · subst hl
    simp only [pow_zero]
    have hmem : (∅ : Finset (Finset α)) ∈ unorderedMatchings H 0 := by
      simp [unorderedMatchings]
    have hpos : 1 ≤ (unorderedMatchings H 0).card :=
      Finset.one_le_card.mpr ⟨∅, hmem⟩
    exact_mod_cast hpos
  · have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
    have hord := greedy_ordered_matching_count hHcard hdeg hcond
    have hfact_nat : (orderedMatchings H l).card ≤ l.factorial * (unorderedMatchings H l).card :=
      card_orderedMatchings_le_factorial_mul_unordered hHne
    have hfact_le : l.factorial ≤ l ^ l := Nat.factorial_le_pow l
    have hle_pow :
        ((orderedMatchings H l).card : ℝ) ≤
          (l : ℝ) ^ l * ((unorderedMatchings H l).card : ℝ) := by
      have hnat : (orderedMatchings H l).card ≤ l ^ l * (unorderedMatchings H l).card :=
        le_trans hfact_nat (Nat.mul_le_mul_right _ hfact_le)
      exact_mod_cast hnat
    have hdiv : ((H.card : ℝ) / (2 * (l : ℝ))) ^ l = ((H.card : ℝ) / 2) ^ l / (l : ℝ) ^ l := by
      rw [← div_pow, div_div]
    rw [hdiv, div_le_iff₀ (pow_pos hlpos l)]
    linarith

/-- **Section 3 Greedy Hypergraph Matching Count**: for an `h`-uniform hypergraph `H`
on a vertex set `V` (`h ≥ 1`) with max vertex degree `≤ Δ` and `2 * l * h * Δ ≤ H.card`
(`l ≥ 1`, `H.Nonempty`):
1. Ordered `l`-matchings: `(H.card / 2) ^ l ≤ (orderedMatchings H l).card`.
2. Unordered `l`-matchings: `(H.card / (2 * l)) ^ l ≤ (unorderedMatchings H l).card`.
3. Pigeonhole ratio bound: there exists an `(h * l)`-subset `W ⊆ V` supporting at least
   `(H.card / (2 * l)) ^ l / Nat.choose V.card (h * l)` unordered `l`-matchings with
   exact vertex union `W`. -/
theorem greedy_matching_count {V : Finset α} {H : Finset (Finset α)} {h Δ l : ℕ}
    (hh : 1 ≤ h) (hl : 1 ≤ l) (hHne_fam : H.Nonempty)
    (hHV : ∀ e ∈ H, e ⊆ V)
    (hHunif : ∀ e ∈ H, e.card = h)
    (hdeg : ∀ v : α, (H.filter (fun e => v ∈ e)).card ≤ Δ)
    (hcond : 2 * l * h * Δ ≤ H.card) :
    ((H.card : ℝ) / 2) ^ l ≤ ((orderedMatchings H l).card : ℝ) ∧
    ((H.card : ℝ) / (2 * (l : ℝ))) ^ l ≤ ((unorderedMatchings H l).card : ℝ) ∧
    ∃ W ∈ V.powersetCard (h * l),
      ((H.card : ℝ) / (2 * (l : ℝ))) ^ l / (Nat.choose V.card (h * l) : ℝ) ≤
        (((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card : ℝ) := by
  have hHcard_le : ∀ e ∈ H, e.card ≤ h := fun e he => le_of_eq (hHunif e he)
  have hHne : ∀ e ∈ H, e.Nonempty := fun e he =>
    Finset.card_pos.mp (by rw [hHunif e he]; omega)
  have hord := greedy_ordered_matching_count hHcard_le hdeg hcond
  have hunord := greedy_unordered_matching_count hHcard_le hHne hdeg hcond
  refine ⟨hord, hunord, ?_⟩
  have hMmaps : ∀ M ∈ unorderedMatchings H l, M.biUnion id ∈ V.powersetCard (h * l) := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMp, hMdisj⟩
    rcases Finset.mem_powersetCard.mp hMp with ⟨hMH, hMcard⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, heM, hve⟩
      exact hHV e (hMH heM) hve
    · have hpd : Set.PairwiseDisjoint (M : Set (Finset α)) id :=
        fun A hA B hB hne => hMdisj A hA B hB hne
      rw [Finset.card_biUnion hpd]
      have hsum : ∑ e ∈ M, (id e).card = ∑ _e ∈ M, h :=
        Finset.sum_congr rfl fun e he => hHunif e (hMH he)
      rw [hsum, Finset.sum_const, smul_eq_mul, hMcard, mul_comm]
  have hunord_pos : (0 : ℝ) < ((unorderedMatchings H l).card : ℝ) := by
    have hHpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hHne_fam.card_pos
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    exact lt_of_lt_of_le (pow_pos (div_pos hHpos (by linarith)) l) hunord
  have hunord_ne : (unorderedMatchings H l).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hunord_pos
    linarith
  have hVpow_ne : (V.powersetCard (h * l)).Nonempty := by
    rcases hunord_ne with ⟨M, hM⟩
    exact ⟨M.biUnion id, hMmaps M hM⟩
  have hpart :
      unorderedMatchings H l =
        (V.powersetCard (h * l)).biUnion
          (fun W => (unorderedMatchings H l).filter (fun M => M.biUnion id = W)) := by
    ext M
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hM
      exact ⟨M.biUnion id, hMmaps M hM, hM, rfl⟩
    · rintro ⟨_, _, hM, _⟩
      exact hM
  have hdisj :
      Set.PairwiseDisjoint (V.powersetCard (h * l) : Set (Finset α))
        (fun W => (unorderedMatchings H l).filter (fun M => M.biUnion id = W)) := by
    intro W1 _ W2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hM1 hM2
    exact hne ((Finset.mem_filter.mp hM1).2.symm.trans (Finset.mem_filter.mp hM2).2)
  have hsum_eq :
      ∑ W ∈ V.powersetCard (h * l),
        (((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card : ℝ) =
      ((unorderedMatchings H l).card : ℝ) := by
    have hnat :
        ∑ W ∈ V.powersetCard (h * l),
          ((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card =
        (unorderedMatchings H l).card := by
      rw [← Finset.card_biUnion hdisj, ← hpart]
    exact_mod_cast hnat
  rcases Finset.exists_max_image (V.powersetCard (h * l))
      (fun W => (((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card : ℝ))
      hVpow_ne with ⟨W, hWmem, hWmax⟩
  have hchoose_pos : (0 : ℝ) < (Nat.choose V.card (h * l) : ℝ) := by
    have hpos : 0 < (V.powersetCard (h * l)).card := hVpow_ne.card_pos
    rw [Finset.card_powersetCard] at hpos
    exact_mod_cast hpos
  refine ⟨W, hWmem, ?_⟩
  rw [div_le_iff₀ hchoose_pos]
  have hle_max :
      ((unorderedMatchings H l).card : ℝ) ≤
        (((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card : ℝ) *
          (Nat.choose V.card (h * l) : ℝ) := by
    rw [← hsum_eq]
    calc
      ∑ W' ∈ V.powersetCard (h * l),
          (((unorderedMatchings H l).filter (fun M => M.biUnion id = W')).card : ℝ)
        ≤ ∑ _W' ∈ V.powersetCard (h * l),
            (((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card : ℝ) :=
          Finset.sum_le_sum hWmax
      _ = ((V.powersetCard (h * l)).card : ℝ) *
            (((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((unorderedMatchings H l).filter (fun M => M.biUnion id = W)).card : ℝ) *
            (Nat.choose V.card (h * l) : ℝ) := by
          rw [Finset.card_powersetCard, mul_comm]
  exact le_trans hunord hle_max

end GreedyMatching

end Conjectures.Erdos.P585
