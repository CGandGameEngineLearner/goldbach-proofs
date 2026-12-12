import Mathlib

/-!
# A near-logarithmic bound for dissociated subsets

Plasma AI proved this bound in the seven modules of `lean/Erdos/Problem963`.
This file consolidates those modules for standalone project verification.
Source: https://github.com/plasma-ai/erdos/tree/5c555a89c6305fa110d3280c5e3561bfaff946da/lean/Erdos/Problem963
License: Apache-2.0. See the accompanying LICENSE-plasma file.
Changes in this copy: one combined Mathlib import and two Lean 4.36 spelling updates.
-/

/- Original module: Erdos.Problem963.BinaryWords -/

/-!
# Branching levels in finite binary word sets

A finite set of binary words has at most `2 ^ h` elements when every word
encounters at most `h` branching levels. The extracted first-difference levels
are represented by distinct companion words.
-/

namespace Erdos.Problem963

def Word : ℕ → Type
  | 0 => PUnit
  | n + 1 => Bool × Word n

noncomputable def child {n : ℕ} (S : Finset (Word (n + 1))) (b : Bool) :
    Finset (Word n) := by
  classical
  exact (S.filter (fun a => a.1 = b)).image Prod.snd

theorem mem_child_iff {n : ℕ} {S : Finset (Word (n + 1))} {b : Bool}
    {a : Word n} : a ∈ child S b ↔ (b, a) ∈ S := by
  classical
  simp only [child]
  constructor
  · intro ha
    obtain ⟨⟨c, t⟩, h, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp h
    change c = b at hc
    cases hc
    exact ht
  · intro h
    exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem card_child {n : ℕ} (S : Finset (Word (n + 1))) (b : Bool) :
    (child S b).card = (S.filter (fun a => a.1 = b)).card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy

theorem card_eq_card_children {n : ℕ} (S : Finset (Word (n + 1))) :
    S.card = (child S false).card + (child S true).card := by
  classical
  rw [card_child, card_child]
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun a => a.1 = false)
  simpa only [Bool.not_eq_false] using h.symm

noncomputable def branchRank : (n : ℕ) → Finset (Word n) → Word n → ℕ
  | 0, _, _ => 0
  | n + 1, S, a =>
      branchRank n (child S a.1) a.2 +
        if (child S (!a.1)).Nonempty then 1 else 0

theorem card_le_pow_of_branchRank_le :
    ∀ (n : ℕ) (S : Finset (Word n)) (h : ℕ),
      (∀ a ∈ S, branchRank n S a ≤ h) → S.card ≤ 2 ^ h := by
  intro n
  induction n with
  | zero =>
      intro S h _
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr (by
        intro a _ b _
        cases a
        cases b
        rfl)
      exact hcard.trans (by
        have hp : 0 < 2 ^ h := pow_pos (by omega : 0 < (2 : ℕ)) _
        omega)
  | succ n ih =>
      intro S h hr
      classical
      let S0 := child S false
      let S1 := child S true
      have hcard : S.card = S0.card + S1.card := card_eq_card_children S
      by_cases h0 : S0.Nonempty
      · by_cases h1 : S1.Nonempty
        · cases h with
          | zero =>
              obtain ⟨a, ha⟩ := h0
              have hm : (false, a) ∈ S := mem_child_iff.mp ha
              have hv := hr (false, a) hm
              simp [branchRank, S1, h1] at hv
          | succ h =>
              have hr0 : ∀ a ∈ S0, branchRank n S0 a ≤ h := by
                intro a ha
                have hv := hr (false, a) (mem_child_iff.mp ha)
                have hv' : branchRank n S0 a + 1 ≤ h + 1 := by
                  simpa [branchRank, S0, S1, h1] using hv
                omega
              have hr1 : ∀ a ∈ S1, branchRank n S1 a ≤ h := by
                intro a ha
                have hv := hr (true, a) (mem_child_iff.mp ha)
                have hv' : branchRank n S1 a + 1 ≤ h + 1 := by
                  simpa [branchRank, S0, S1, h0] using hv
                omega
              have hb0 := ih S0 h hr0
              have hb1 := ih S1 h hr1
              rw [hcard, pow_succ]
              omega
        · have hr0 : ∀ a ∈ S0, branchRank n S0 a ≤ h := by
            intro a ha
            have hv := hr (false, a) (mem_child_iff.mp ha)
            simpa [branchRank, S0, S1, h1] using hv
          have hb0 := ih S0 h hr0
          simp only [Finset.not_nonempty_iff_eq_empty] at h1
          simp [hcard, h1, hb0]
      · by_cases h1 : S1.Nonempty
        · have hr1 : ∀ a ∈ S1, branchRank n S1 a ≤ h := by
            intro a ha
            have hv := hr (true, a) (mem_child_iff.mp ha)
            simpa [branchRank, S0, S1, h0] using hv
          have hb1 := ih S1 h hr1
          simp only [Finset.not_nonempty_iff_eq_empty] at h0
          simp [hcard, h0, hb1]
        · simp only [Finset.not_nonempty_iff_eq_empty] at h0 h1
          simp [hcard, h0, h1]

theorem exists_large_branchRank {n h : ℕ} (S : Finset (Word n))
    (hcard : 2 ^ h < S.card) :
    ∃ a ∈ S, h < branchRank n S a := by
  by_contra hn
  push Not at hn
  exact (not_le.mpr hcard) (card_le_pow_of_branchRank_le n S h hn)

def encodeNat : (n : ℕ) → ℕ → Word n
  | 0, _ => PUnit.unit
  | n + 1, x => (Nat.bodd x, encodeNat n (Nat.div2 x))

theorem encodeNat_injective_of_lt :
    ∀ (n x y : ℕ), x < 2 ^ n → y < 2 ^ n →
      encodeNat n x = encodeNat n y → x = y := by
  intro n
  induction n with
  | zero =>
      intro x y hx hy _
      simp at hx hy
      omega
  | succ n ih =>
      intro x y hx hy he
      have hb : Nat.bodd x = Nat.bodd y := congrArg Prod.fst he
      have ht : encodeNat n (Nat.div2 x) = encodeNat n (Nat.div2 y) :=
        congrArg Prod.snd he
      have hdx : Nat.div2 x < 2 ^ n := by
        have hxb : x < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hx
        have hd := Nat.bodd_add_div2 x
        omega
      have hdy : Nat.div2 y < 2 ^ n := by
        have hyb : y < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hy
        have hd := Nat.bodd_add_div2 y
        omega
      have hd := ih _ _ hdx hdy ht
      calc
        x = Nat.bit (Nat.bodd x) (Nat.div2 x) := (Nat.bit_bodd_div2 x).symm
        _ = Nat.bit (Nat.bodd y) (Nat.div2 y) := by rw [hb, hd]
        _ = y := Nat.bit_bodd_div2 y

theorem encodeNat_injOn (S : Finset ℕ) :
    Set.InjOn (encodeNat (S.sup id)) S := by
  intro x hx y hy he
  apply encodeNat_injective_of_lt (S.sup id) x y
  · exact (Finset.le_sup hx).trans_lt (S.sup id).lt_two_pow_self
  · exact (Finset.le_sup hy).trans_lt (S.sup id).lt_two_pow_self
  · exact he

noncomputable def codeSet (S : Finset ℕ) : Finset (Word (S.sup id)) := by
  classical
  exact S.image (encodeNat (S.sup id))

theorem card_codeSet (S : Finset ℕ) :
    (codeSet S).card = S.card := by
  classical
  unfold codeSet
  exact Finset.card_image_of_injOn (encodeNat_injOn S)

/-- The level of the first branch at which two binary words differ. -/
def firstDiff : (n : ℕ) → Word n → Word n → Option ℕ
  | 0, _, _ => none
  | n + 1, a, b =>
      if a.1 = b.1 then (firstDiff n a.2 b.2).map Nat.succ else some 0

theorem firstDiff_eq_none_iff_eq :
    ∀ (n : ℕ) (a b : Word n), firstDiff n a b = none ↔ a = b := by
  intro n
  induction n with
  | zero =>
      intro a b
      constructor
      · intro _
        cases a
        cases b
        rfl
      · intro _
        rfl
  | succ n ih =>
      intro a b
      by_cases h : a.1 = b.1
      · simp only [firstDiff, h, ↓reduceIte, Option.map_eq_none_iff, ih]
        constructor
        · intro ht
          exact Prod.ext h ht
        · intro he
          exact congrArg Prod.snd he
      · simp only [firstDiff, h, ↓reduceIte, reduceCtorEq, false_iff]
        intro he
        exact h (congrArg Prod.fst he)

theorem firstDiff_encodeNat_of_bodd_ne {n x y : ℕ}
    (h : Nat.bodd x ≠ Nat.bodd y) :
    firstDiff (n + 1) (encodeNat (n + 1) x) (encodeNat (n + 1) y) = some 0 := by
  simp [firstDiff, encodeNat, h]

theorem firstDiff_encodeNat_of_bodd_eq {n x y : ℕ}
    (h : Nat.bodd x = Nat.bodd y) :
    firstDiff (n + 1) (encodeNat (n + 1) x) (encodeNat (n + 1) y) =
      (firstDiff n (encodeNat n (Nat.div2 x)) (encodeNat n (Nat.div2 y))).map Nat.succ := by
  simp [firstDiff, encodeNat, h]

noncomputable def levels {n : ℕ} (S : Finset (Word n)) (a : Word n) :
    Finset (Option ℕ) := by
  classical
  exact (S.image (firstDiff n a)).erase none

theorem mem_levels_iff {n : ℕ} {S : Finset (Word n)} {a : Word n}
    {j : Option ℕ} :
    j ∈ levels S a ↔ j ≠ none ∧ ∃ b ∈ S, firstDiff n a b = j := by
  classical
  simp only [levels, Finset.mem_erase, Finset.mem_image]

theorem shift_injective : Function.Injective (Option.map Nat.succ) := by
  intro x y h
  cases x <;> cases y <;> simp_all

theorem rank_le_levels_card :
    ∀ (n : ℕ) (S : Finset (Word n)) (a : Word n),
      branchRank n S a ≤ (levels S a).card := by
  intro n
  induction n with
  | zero =>
      intro S a
      simp [branchRank]
  | succ n ih =>
      intro S a
      classical
      let C := child S a.1
      let D := levels C a.2
      let E := levels S a
      let shifted := D.image (Option.map Nat.succ)
      have hshift : shifted.card = D.card :=
        Finset.card_image_of_injective D shift_injective
      have hsubset : shifted ⊆ E := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hk0, b, hb, hdiff⟩ := mem_levels_iff.mp hk
        apply mem_levels_iff.mpr
        constructor
        · cases k <;> simp_all
        · refine ⟨(a.1, b), mem_child_iff.mp hb, ?_⟩
          simp [firstDiff, hdiff]
      have hbase := ih C a.2
      by_cases hother : (child S (!a.1)).Nonempty
      · obtain ⟨b, hb⟩ := hother
        have hother' : (child S (!a.1)).Nonempty := ⟨b, hb⟩
        have hzero : some 0 ∈ E := by
          apply mem_levels_iff.mpr
          refine ⟨by simp, ( !a.1, b), mem_child_iff.mp hb, ?_⟩
          simp [firstDiff]
        have hnot : some 0 ∉ shifted := by
          intro hz
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hz
          cases k <;> simp at hk
        have hsubinsert : insert (some 0) shifted ⊆ E := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hzero
          · exact hsubset hj
        have hcard := Finset.card_le_card hsubinsert
        rw [Finset.card_insert_of_notMem hnot, hshift] at hcard
        simpa [branchRank, C, E, hother'] using
          (Nat.add_le_add_right hbase 1).trans hcard
      · have hcard := Finset.card_le_card hsubset
        rw [hshift] at hcard
        simpa [branchRank, C, hother] using hbase.trans hcard

theorem exists_large_levels {n h : ℕ} (S : Finset (Word n))
    (hcard : 2 ^ h < S.card) :
    ∃ a ∈ S, h < (levels S a).card := by
  obtain ⟨a, ha, hrank⟩ := exists_large_branchRank S hcard
  exact ⟨a, ha, hrank.trans_le (rank_le_levels_card n S a)⟩

theorem choose_distinct_preimages {α β : Type*} (A : Finset α) (D : Finset β)
    (f : α → β) (hD : ∀ b ∈ D, ∃ a ∈ A, f a = b) :
    ∃ T : Finset α, T ⊆ A ∧ T.card = D.card ∧ Set.InjOn f T ∧
      ∀ a ∈ T, f a ∈ D := by
  classical
  let g : {b // b ∈ D} → α := fun b => Classical.choose (hD b.1 b.2)
  have hg (b : {b // b ∈ D}) : g b ∈ A ∧ f (g b) = b.1 :=
    Classical.choose_spec (hD b.1 b.2)
  have hinj : Function.Injective g := by
    intro b c he
    apply Subtype.ext
    calc
      b.1 = f (g b) := (hg b).2.symm
      _ = f (g c) := congrArg f he
      _ = c.1 := (hg c).2
  let T := D.attach.image g
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (hg b).1
  · simpa [T] using (Finset.card_image_of_injective D.attach hinj)
  · intro a ha c hc he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc
    congr 1
    apply Subtype.ext
    calc
      b.1 = f (g b) := (hg b).2.symm
      _ = f (g d) := he
      _ = d.1 := (hg d).2
  · intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    rw [(hg b).2]
    exact b.2

theorem exists_firstDiff_companions {n h : ℕ} (S : Finset (Word n))
    (hcard : 2 ^ h < S.card) :
    ∃ a ∈ S, ∃ T : Finset (Word n), T ⊆ S ∧ h < T.card ∧
      a ∉ T ∧ Set.InjOn (firstDiff n a) T := by
  obtain ⟨a, ha, hlevels⟩ := exists_large_levels S hcard
  have hD : ∀ j ∈ levels S a, ∃ b ∈ S, firstDiff n a b = j := by
    intro j hj
    exact (mem_levels_iff.mp hj).2
  obtain ⟨T, hTS, hTcard, hinj, hTlevels⟩ :=
    choose_distinct_preimages S (levels S a) (firstDiff n a) hD
  refine ⟨a, ha, T, hTS, by simpa [hTcard] using hlevels, ?_, hinj⟩
  intro hat
  have hmem : (firstDiff n a a) ∈ levels S a := hTlevels a hat
  have hnone : firstDiff n a a = none := (firstDiff_eq_none_iff_eq n a a).2 rfl
  exact (mem_levels_iff.mp hmem).1 hnone

end Erdos.Problem963

/- Original module: Erdos.Problem963.BitValuation -/

/-!
# First binary difference and 2-adic valuation

For bounded natural numbers, the first position where their binary words differ
is the 2-adic valuation of their integer difference.
-/

namespace Erdos.Problem963

private theorem div2_lt_two_pow {n x : ℕ} (hx : x < 2 ^ (n + 1)) :
    Nat.div2 x < 2 ^ n := by
  have hxb : x < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hx
  have hd := Nat.bodd_add_div2 x
  omega

private theorem div2_ne_of_bodd_eq {x y : ℕ} (hb : Nat.bodd x = Nat.bodd y)
    (hne : x ≠ y) : Nat.div2 x ≠ Nat.div2 y := by
  intro hd
  apply hne
  calc
    x = Nat.bit (Nat.bodd x) (Nat.div2 x) := (Nat.bit_bodd_div2 x).symm
    _ = Nat.bit (Nat.bodd y) (Nat.div2 y) := by rw [hb, hd]
    _ = y := Nat.bit_bodd_div2 y

private theorem diff_eq_two_mul_div2_diff {x y : ℕ}
    (hb : Nat.bodd x = Nat.bodd y) :
    (x : ℤ) - y = 2 * (((Nat.div2 x : ℕ) : ℤ) - Nat.div2 y) := by
  have hx := Nat.bodd_add_div2 x
  have hy := Nat.bodd_add_div2 y
  cases hbx : Nat.bodd x <;> cases hby : Nat.bodd y <;>
    simp [hbx, hby] at hb hx hy <;> omega

private theorem two_not_dvd_diff_of_bodd_ne {x y : ℕ}
    (hb : Nat.bodd x ≠ Nat.bodd y) :
    ¬(2 : ℤ) ∣ (x : ℤ) - y := by
  intro h
  obtain ⟨k, hk⟩ := h
  have hx := Nat.bodd_add_div2 x
  have hy := Nat.bodd_add_div2 y
  cases hbx : Nat.bodd x <;> cases hby : Nat.bodd y <;>
    simp [hbx, hby] at hb hx hy <;> omega

/-- The first differing binary digit of distinct bounded naturals is the
2-adic valuation of their integer difference. -/
theorem firstDiff_encodeNat_eq_padicValInt :
    ∀ (n x y : ℕ), x < 2 ^ n → y < 2 ^ n → x ≠ y →
      firstDiff n (encodeNat n x) (encodeNat n y) =
        some (padicValInt 2 ((x : ℤ) - y)) := by
  intro n
  induction n with
  | zero =>
      intro x y hx hy _
      simp at hx hy
      omega
  | succ n ih =>
      intro x y hx hy hne
      by_cases hb : Nat.bodd x = Nat.bodd y
      · have hdx := div2_lt_two_pow hx
        have hdy := div2_lt_two_pow hy
        have hdn := div2_ne_of_bodd_eq hb hne
        have htail : (((Nat.div2 x : ℕ) : ℤ) - Nat.div2 y) ≠ 0 := by
          exact sub_ne_zero.mpr (by exact_mod_cast hdn)
        have hval : padicValInt 2 ((x : ℤ) - y) =
            padicValInt 2 (((Nat.div2 x : ℕ) : ℤ) - Nat.div2 y) + 1 := by
          rw [diff_eq_two_mul_div2_diff hb, padicValInt.mul (by norm_num) htail]
          have htwo : padicValInt 2 (2 : ℤ) = 1 :=
            padicValInt.self (by norm_num)
          rw [htwo]
          omega
        rw [firstDiff_encodeNat_of_bodd_eq hb, ih _ _ hdx hdy hdn, hval]
        rfl
      · have hval : padicValInt 2 ((x : ℤ) - y) = 0 :=
          padicValInt.eq_zero_of_not_dvd (two_not_dvd_diff_of_bodd_ne hb)
        rw [firstDiff_encodeNat_of_bodd_ne hb, hval]

end Erdos.Problem963

/- Original module: Erdos.Problem963.ResidueTree -/

/-!
# Binary residue-tree extraction for Erdős Problem 963

Binary words encode a finite integer set after translation. Distinct first
branching levels then give companions whose differences from one pivot have
pairwise distinct 2-adic valuations.
-/

namespace Erdos.Problem963

private theorem padicValInt_sub_comm (a b : ℤ) :
    padicValInt 2 (a - b) = padicValInt 2 (b - a) := by
  unfold padicValInt
  congr 1
  calc
    (a - b).natAbs = (-(a - b)).natAbs := (Int.natAbs_neg _).symm
    _ = (b - a).natAbs := by congr 1; ring

theorem exists_nat_valuation_companions (A : Finset ℕ) (h : ℕ)
    (hcard : 2 ^ h < A.card) :
    ∃ a ∈ A, ∃ T : Finset ℕ, T ⊆ A ∧ h < T.card ∧ a ∉ T ∧
      Set.InjOn (fun b : ℕ => padicValInt 2 ((a : ℤ) - b)) T := by
  classical
  let n := A.sup id
  have hcode : 2 ^ h < (codeSet A).card := by simpa [card_codeSet] using hcard
  obtain ⟨w, hw, U, hU, hUcard, hwU, hUinj⟩ :=
    exists_firstDiff_companions (codeSet A) hcode
  have hwA : ∃ a ∈ A, encodeNat n a = w := by
    change w ∈ A.image (encodeNat n) at hw
    exact Finset.mem_image.mp hw
  obtain ⟨a, ha, haCode⟩ := hwA
  have hUpre : ∀ u ∈ U, ∃ b ∈ A, encodeNat n b = u := by
    intro u hu
    have huCode := hU hu
    change u ∈ A.image (encodeNat n) at huCode
    exact Finset.mem_image.mp huCode
  obtain ⟨T, hTA, hTcard, hCodeInj, hCodeT⟩ :=
    choose_distinct_preimages A U (encodeNat n) hUpre
  have haT : a ∉ T := by
    intro hat
    exact hwU (haCode ▸ hCodeT a hat)
  have hbound (b : ℕ) (hb : b ∈ A) : b < 2 ^ n :=
    (Finset.le_sup hb).trans_lt (A.sup id).lt_two_pow_self
  have hvalInj : Set.InjOn
      (fun b : ℕ => padicValInt 2 ((a : ℤ) - b)) T := by
    intro b hb c hc hval
    have hab : a ≠ b := by intro he; exact haT (he ▸ hb)
    have hac : a ≠ c := by intro he; exact haT (he ▸ hc)
    have hfb : firstDiff n w (encodeNat n b) =
        some (padicValInt 2 ((a : ℤ) - b)) := by
      rw [← haCode]
      exact firstDiff_encodeNat_eq_padicValInt n a b
        (hbound a ha) (hbound b (hTA hb)) hab
    have hfc : firstDiff n w (encodeNat n c) =
        some (padicValInt 2 ((a : ℤ) - c)) := by
      rw [← haCode]
      exact firstDiff_encodeNat_eq_padicValInt n a c
        (hbound a ha) (hbound c (hTA hc)) hac
    change padicValInt 2 ((a : ℤ) - b) =
      padicValInt 2 ((a : ℤ) - c) at hval
    have hbc : encodeNat n b = encodeNat n c :=
      hUinj (hCodeT b hb) (hCodeT c hc)
        (hfb.trans ((congrArg some hval).trans hfc.symm))
    exact hCodeInj hb hc hbc
  exact ⟨a, ha, T, hTA, by simpa [hTcard] using hUcard, haT, hvalInj⟩

theorem exists_int_valuation_companions (S : Finset ℤ) (h : ℕ)
    (hcard : 2 ^ h < S.card) :
    ∃ a ∈ S, ∃ T : Finset ℤ, T ⊆ S ∧ h < T.card ∧ a ∉ T ∧
      Set.InjOn (fun b : ℤ => padicValInt 2 (b - a)) T := by
  classical
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have hp : 0 < 2 ^ h := pow_pos (by omega : 0 < (2 : ℕ)) _
    omega)
  let m := S.min' hS
  let q : ℤ → ℕ := fun x => (x - m).toNat
  have hcast (x : ℤ) (hx : x ∈ S) : (q x : ℤ) = x - m := by
    have hm : m ≤ x := S.min'_le x hx
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hm)
  have hqInj : Set.InjOn q S := by
    intro x hx y hy he
    have h := congrArg (fun z : ℕ => (z : ℤ)) he
    rw [hcast x hx, hcast y hy] at h
    omega
  let A := S.image q
  have hAcard : A.card = S.card := Finset.card_image_of_injOn hqInj
  have hA : 2 ^ h < A.card := by simpa [hAcard] using hcard
  obtain ⟨an, han, V, hVA, hVcard, hanV, hVinj⟩ :=
    exists_nat_valuation_companions A h hA
  have hanpre : ∃ a ∈ S, q a = an := Finset.mem_image.mp han
  obtain ⟨a, ha, haq⟩ := hanpre
  have hVpre : ∀ v ∈ V, ∃ b ∈ S, q b = v := by
    intro v hv
    exact Finset.mem_image.mp (hVA hv)
  obtain ⟨T, hTS, hTcard, hqTinj, hqT⟩ :=
    choose_distinct_preimages S V q hVpre
  have haT : a ∉ T := by
    intro hat
    exact hanV (haq ▸ hqT a hat)
  have hdiff (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) :
      ((q x : ℕ) : ℤ) - q y = x - y := by
    rw [hcast x hx, hcast y hy]
    ring
  have hvalInj : Set.InjOn (fun b : ℤ => padicValInt 2 (a - b)) T := by
    intro b hb c hc hval
    have hnat : padicValInt 2 (((an : ℕ) : ℤ) - q b) =
        padicValInt 2 (((an : ℕ) : ℤ) - q c) := by
      rw [← haq, hdiff a b ha (hTS hb), hdiff a c ha (hTS hc)]
      exact hval
    have hqeq : q b = q c :=
      hVinj (hqT b hb) (hqT c hc) hnat
    exact hqTinj hb hc hqeq
  have hvalInj' : Set.InjOn (fun b : ℤ => padicValInt 2 (b - a)) T := by
    intro b hb c hc hval
    apply hvalInj hb hc
    change padicValInt 2 (b - a) = padicValInt 2 (c - a) at hval
    change padicValInt 2 (a - b) = padicValInt 2 (a - c)
    rwa [padicValInt_sub_comm a b, padicValInt_sub_comm a c]
  exact ⟨a, ha, T, hTS, by simpa [hTcard] using hVcard, haT, hvalInj'⟩

end Erdos.Problem963

/- Original module: Erdos.Problem963.Valuation -/

/-!
# Distinct 2-adic valuations and dissociation

A signed sum of nonzero integers with pairwise distinct 2-adic valuations cannot
vanish. For Problem 963, this observation turns points selected from distinct
branches of the binary residue tree into a dissociated set after removing the
short interval of valuations that can meet a bounded pivot coefficient.
-/

namespace Erdos.Problem963

private theorem two_pow_dvd_iff (n : ℕ) (z : ℤ) :
    (2 : ℤ) ^ n ∣ z ↔ z = 0 ∨ n ≤ padicValInt 2 z := by
  exact padicValInt_dvd_iff_of_ne_one (by decide) n z

/-- The valuation of a nonzero coefficient of magnitude at most `d+1`
lies in the interval excluded around the pivot valuation. -/
theorem pivot_coefficient_valuation_bound
    (a c : ℤ) (d : ℕ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hsize : c.natAbs ≤ d + 1) :
    padicValInt 2 a ≤ padicValInt 2 (c * a) ∧
      padicValInt 2 (c * a) ≤ padicValInt 2 a + Nat.log 2 (d + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul hc ha]
  constructor
  · omega
  · have hval : padicValInt 2 c ≤ Nat.log 2 c.natAbs :=
      multiplicity_le_nat_log c.natAbs
    have hlog : Nat.log 2 c.natAbs ≤ Nat.log 2 (d + 1) :=
      Nat.log_mono_right hsize
    omega

/-- Distinct valuations of nonzero integer summands prevent cancellation. -/
theorem sum_ne_zero_of_distinct_valuation
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ)
    (hs : s.Nonempty)
    (hf : ∀ x ∈ s, f x ≠ 0)
    (hv : (s : Set α).InjOn (fun x => padicValInt 2 (f x))) :
    ∑ x ∈ s, f x ≠ 0 := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun x => padicValInt 2 (f x)) hs
  let n := padicValInt 2 (f x) + 1
  have hx_notdvd : ¬ (2 : ℤ) ^ n ∣ f x := by
    rw [two_pow_dvd_iff]
    push Not
    exact ⟨hf x hx, Nat.lt_succ_self _⟩
  have hrest : (2 : ℤ) ^ n ∣ ∑ y ∈ s.erase x, f y := by
    apply Finset.dvd_sum
    intro y hy
    have hys : y ∈ s := Finset.mem_of_mem_erase hy
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hlt : padicValInt 2 (f x) < padicValInt 2 (f y) := by
      apply lt_of_le_of_ne (hmin y hys)
      intro heq
      exact hyx (hv hx hys heq).symm
    rw [two_pow_dvd_iff]
    exact Or.inr hlt
  intro hsum
  have hx_dvd : (2 : ℤ) ^ n ∣ f x := by
    have heq : f x + ∑ y ∈ s.erase x, f y = 0 := by
      simpa only [Finset.add_sum_erase _ _ hx] using hsum
    have : f x = -(∑ y ∈ s.erase x, f y) := eq_neg_of_add_eq_zero_left heq
    rw [this]
    exact dvd_neg.mpr hrest
  exact hx_notdvd hx_dvd

/-- A finite sum with independent plus/minus choices cannot vanish when the
underlying nonzero terms have distinct 2-adic valuations. -/
theorem signed_sum_ne_zero_of_distinct_valuation
    {α : Type*} [DecidableEq α] (s : Finset α) (f ε : α → ℤ)
    (hs : s.Nonempty)
    (hf : ∀ x ∈ s, f x ≠ 0)
    (hv : (s : Set α).InjOn (fun x => padicValInt 2 (f x)))
    (hε : ∀ x ∈ s, ε x = 1 ∨ ε x = -1) :
    ∑ x ∈ s, ε x * f x ≠ 0 := by
  have hval (x : α) (hx : x ∈ s) :
      padicValInt 2 (ε x * f x) = padicValInt 2 (f x) := by
    rcases hε x hx with h | h <;> simp [h, padicValInt]
  apply sum_ne_zero_of_distinct_valuation s (fun x => ε x * f x) hs
  · intro x hx
    rcases hε x hx with h | h <;> simp [h, hf x hx]
  · intro x hx y hy h
    apply hv hx hy
    change padicValInt 2 (f x) = padicValInt 2 (f y)
    simpa only [hval x hx, hval y hy] using h

/-- A nonzero set of integers with distinct 2-adic valuations is
dissociated. This handles the zero pivot in the binary residue tree. -/
theorem zero_pivot_dissociated (B : Finset ℤ)
    (hzero : 0 ∉ B)
    (hv : (B : Set ℤ).InjOn (fun b => padicValInt 2 b)) :
    AddDissociated (B : Set ℤ) := by
  by_contra hnot
  obtain ⟨T, U, hT, hU, hdisj, hne, hsum⟩ :=
    not_addDissociated_iff_exists_disjoint.mp hnot
  let C : Finset ℤ := T ∪ U
  let ε : ℤ → ℤ := fun b => if b ∈ T then 1 else -1
  have hC : C ⊆ B := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbT | hbU
    · exact hT hbT
    · exact hU hbU
  have hCne : C.Nonempty := by
    by_contra hn
    have hC0 : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hT0 : T = ∅ := by
      have hsub : T ⊆ C := Finset.subset_union_left
      rw [hC0] at hsub
      exact Finset.subset_empty.mp hsub
    have hU0 : U = ∅ := by
      have hsub : U ⊆ C := Finset.subset_union_right
      rw [hC0] at hsub
      exact Finset.subset_empty.mp hsub
    exact hne (hT0.trans hU0.symm)
  have hnonzero : ∀ b ∈ C, b ≠ 0 := by
    intro b hb hb0
    exact hzero (hb0 ▸ hC hb)
  have hε : ∀ b ∈ C, ε b = 1 ∨ ε b = -1 := by
    intro b hb
    by_cases hbT : b ∈ T
    · exact Or.inl (by simp [ε, hbT])
    · exact Or.inr (by simp [ε, hbT])
  have hsig : ∑ b ∈ C, ε b * b =
      (∑ b ∈ T, b) - (∑ b ∈ U, b) := by
    dsimp [C]
    rw [Finset.sum_union hdisj]
    have hplus : ∑ b ∈ T, ε b * b = ∑ b ∈ T, b := by
      apply Finset.sum_congr rfl
      intro b hb
      simp [ε, hb]
    have hminus : ∑ b ∈ U, ε b * b = -(∑ b ∈ U, b) := by
      calc
        ∑ b ∈ U, ε b * b = ∑ b ∈ U, -b := by
          apply Finset.sum_congr rfl
          intro b hb
          have hbnotT : b ∉ T := by
            intro hbT
            exact (Finset.disjoint_left.mp hdisj hbT) hb
          simp [ε, hbnotT]
        _ = -(∑ b ∈ U, b) := by rw [Finset.sum_neg_distrib]
    rw [hplus, hminus]
    ring
  have hfree := signed_sum_ne_zero_of_distinct_valuation C (fun b => b) ε
    hCne hnonzero (hv.mono (by simpa using hC)) hε
  apply hfree
  rw [hsig]
  exact sub_eq_zero.mpr hsum

/-- Adding one more nonzero summand at a fresh valuation still prevents
cancellation. The proof indexes the new term by `none` and the existing terms
by `some x`. -/
private theorem add_sum_ne_zero_of_distinct_valuation
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) (z : ℤ)
    (hz : z ≠ 0)
    (hf : ∀ x ∈ s, f x ≠ 0)
    (hv : (s : Set α).InjOn (fun x => padicValInt 2 (f x)))
    (hzv : ∀ x ∈ s, padicValInt 2 z ≠ padicValInt 2 (f x)) :
    z + ∑ x ∈ s, f x ≠ 0 := by
  let r : Finset (Option α) := insert none (s.image some)
  let g : Option α → ℤ := fun o => match o with
    | none => z
    | some x => f x
  have hr : r.Nonempty := ⟨none, by simp [r]⟩
  have hmem (o : Option α) (ho : o ∈ r) :
      o = none ∨ ∃ x ∈ s, o = some x := by
    rcases Finset.mem_insert.mp ho with hnone | himage
    · exact Or.inl hnone
    · obtain ⟨x, hx, hxo⟩ := Finset.mem_image.mp himage
      exact Or.inr ⟨x, hx, hxo.symm⟩
  have hg : ∀ o ∈ r, g o ≠ 0 := by
    intro o ho
    rcases hmem o ho with rfl | ⟨x, hx, rfl⟩
    · exact hz
    · exact hf x hx
  have hginj : (r : Set (Option α)).InjOn
      (fun o => padicValInt 2 (g o)) := by
    intro o ho p hp heq
    rcases hmem o ho with rfl | ⟨x, hx, rfl⟩
    · rcases hmem p hp with rfl | ⟨y, hy, rfl⟩
      · rfl
      · exact (hzv y hy heq).elim
    · rcases hmem p hp with rfl | ⟨y, hy, rfl⟩
      · exact (hzv x hx heq.symm).elim
      · exact congrArg some (hv hx hy heq)
  have hsum : ∑ o ∈ r, g o = z + ∑ x ∈ s, f x := by
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_image (by intro x hx y hy h; exact Option.some.inj h)]
  rw [← hsum]
  exact sum_ne_zero_of_distinct_valuation r g hr hg hginj

/-- No short signed relation can involve a nonzero pivot after all differences
whose valuations lie in the coefficient range have been removed. -/
private theorem no_short_pivot_relation
    (a : ℤ) (B C : Finset ℤ) (ε : ℤ → ℤ) (c : ℤ)
    (ha : a ≠ 0) (haB : a ∉ B)
    (hC : C ⊆ B)
    (hactive : c ≠ 0 ∨ C.Nonempty)
    (hε : ∀ b ∈ C, ε b = 1 ∨ ε b = -1)
    (hc : c.natAbs ≤ B.card + 1)
    (hv : (B : Set ℤ).InjOn (fun b => padicValInt 2 (b - a)))
    (havoid : ∀ b ∈ B,
      padicValInt 2 (b - a) < padicValInt 2 a ∨
        padicValInt 2 a + Nat.log 2 (B.card + 1) < padicValInt 2 (b - a)) :
    c * a + ∑ b ∈ C, ε b * (b - a) ≠ 0 := by
  have hdelta : ∀ b ∈ C, b - a ≠ 0 := by
    intro b hb hzero
    have hba : b = a := sub_eq_zero.mp hzero
    exact haB (hba ▸ hC hb)
  have hterm : ∀ b ∈ C, ε b * (b - a) ≠ 0 := by
    intro b hb
    rcases hε b hb with h | h
    · simpa [h] using hdelta b hb
    · simpa only [h, neg_one_mul, ne_eq, neg_eq_zero] using hdelta b hb
  have hval (b : ℤ) (hb : b ∈ C) :
      padicValInt 2 (ε b * (b - a)) = padicValInt 2 (b - a) := by
    rcases hε b hb with h | h
    · simp [h]
    · rw [h, neg_one_mul]
      simp only [padicValInt, Int.natAbs_neg]
  have hterm_val : (C : Set ℤ).InjOn
      (fun b => padicValInt 2 (ε b * (b - a))) := by
    intro b hb b' hb' heq
    apply hv (hC hb) (hC hb')
    change padicValInt 2 (b - a) = padicValInt 2 (b' - a)
    simpa only [hval b hb, hval b' hb'] using heq
  by_cases hc0 : c = 0
  · have hCne : C.Nonempty := by
      rcases hactive with hc' | hCne
      · exact (hc' hc0).elim
      · exact hCne
    simpa [hc0] using
      signed_sum_ne_zero_of_distinct_valuation C (fun b => b - a) ε hCne
        hdelta (hv.mono (by simpa using hC)) hε
  · have hca : c * a ≠ 0 := mul_ne_zero hc0 ha
    have hcoef := pivot_coefficient_valuation_bound a c B.card ha hc0 hc
    have hdist : ∀ b ∈ C,
        padicValInt 2 (c * a) ≠ padicValInt 2 (ε b * (b - a)) := by
      intro b hb heq
      have houtside := havoid b (hC hb)
      rw [hval b hb] at heq
      rcases houtside with hlo | hhi <;> omega
    exact add_sum_ne_zero_of_distinct_valuation C
      (fun b => ε b * (b - a)) (c * a) hca hterm hterm_val hdist

/-- Algebraic expansion of an equality between two subset sums about the
pivot. For disjoint `T,U`, take `C=(T.erase a) ∪ (U.erase a)`, give it signs
`+1` on the first side and `-1` on the second, and take
`c=(T.card:ℤ)-(U.card:ℤ)`. Disjointness and containment give
`|c| ≤ B.card+1`; `T ≠ U` gives the active-relation condition. -/
private theorem signed_relation_of_equal_subset_sums
    (a : ℤ) (B T U : Finset ℤ)
    (haB : a ∉ B)
    (hT : (T : Set ℤ) ⊆ (↑(insert a B) : Set ℤ))
    (hU : (U : Set ℤ) ⊆ (↑(insert a B) : Set ℤ))
    (hdisj : Disjoint T U) (hne : T ≠ U)
    (hsum : ∑ t ∈ T, t = ∑ u ∈ U, u) :
    ∃ (c : ℤ) (C : Finset ℤ) (ε : ℤ → ℤ),
      C ⊆ B ∧ (c ≠ 0 ∨ C.Nonempty) ∧
        (∀ b ∈ C, ε b = 1 ∨ ε b = -1) ∧
        c.natAbs ≤ B.card + 1 ∧
        c * a + ∑ b ∈ C, ε b * (b - a) = 0 := by
  let c : ℤ := (T.card : ℤ) - U.card
  let C : Finset ℤ := (T.erase a) ∪ (U.erase a)
  let ε : ℤ → ℤ := fun b => if b ∈ T then 1 else -1
  refine ⟨c, C, ε, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with hbT | hbU
    · have hbne : b ≠ a := (Finset.mem_erase.mp hbT).1
      have hbmem : b ∈ insert a B := hT (Finset.mem_of_mem_erase hbT)
      exact (Finset.mem_insert.mp hbmem).resolve_left hbne
    · have hbne : b ≠ a := (Finset.mem_erase.mp hbU).1
      have hbmem : b ∈ insert a B := hU (Finset.mem_of_mem_erase hbU)
      exact (Finset.mem_insert.mp hbmem).resolve_left hbne
  · by_contra h
    have hc0 : c = 0 := not_not.mp (fun hc => h (Or.inl hc))
    have hC0 : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun hC => h (Or.inr hC))
    have hT0 : T.erase a = ∅ := by
      have hsub : T.erase a ⊆ C := Finset.subset_union_left
      rw [hC0] at hsub
      exact Finset.subset_empty.mp hsub
    have hU0 : U.erase a = ∅ := by
      have hsub : U.erase a ⊆ C := Finset.subset_union_right
      rw [hC0] at hsub
      exact Finset.subset_empty.mp hsub
    rcases (Finset.erase_eq_empty_iff T a).mp hT0 with hTe | hTs <;>
      rcases (Finset.erase_eq_empty_iff U a).mp hU0 with hUe | hUs
    · exact hne (hTe.trans hUe.symm)
    · simp [c, hTe, hUs] at hc0
    · simp [c, hTs, hUe] at hc0
    · exact hne (hTs.trans hUs.symm)
  · intro b hb
    by_cases hbT : b ∈ T
    · exact Or.inl (by simp [ε, hbT])
    · exact Or.inr (by simp [ε, hbT])
  · have hTfin : T ⊆ insert a B := by
      intro b hb
      exact hT hb
    have hUfin : U ⊆ insert a B := by
      intro b hb
      exact hU hb
    have hcard : T.card + U.card ≤ B.card + 1 := by
      calc
        T.card + U.card = (T ∪ U).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (insert a B).card := Finset.card_le_card (Finset.union_subset hTfin hUfin)
        _ = B.card + 1 := by simp [haB]
    have hTc : T.card ≤ B.card + 1 := by omega
    have hUc : U.card ≤ B.card + 1 := by omega
    exact Int.natAbs_coe_sub_coe_le_of_le hTc hUc
  · let δ : ℤ → ℤ := fun b => b - a
    have hdisjC : Disjoint (T.erase a) (U.erase a) := by
      apply Finset.disjoint_left.mpr
      intro b hbT hbU
      exact (Finset.disjoint_left.mp hdisj)
        (Finset.mem_of_mem_erase hbT) (Finset.mem_of_mem_erase hbU)
    have hsumErase (S : Finset ℤ) :
        ∑ b ∈ S.erase a, δ b = ∑ b ∈ S, δ b := by
      by_cases haS : a ∈ S
      · have hh := Finset.add_sum_erase S δ haS
        simpa [δ] using hh
      · simp [Finset.erase_eq_of_notMem haS]
    have hCsum :
        ∑ b ∈ C, ε b * δ b =
          (∑ b ∈ T, δ b) - (∑ b ∈ U, δ b) := by
      dsimp [C]
      rw [Finset.sum_union hdisjC]
      have hplus : ∑ b ∈ T.erase a, ε b * δ b = ∑ b ∈ T.erase a, δ b := by
        apply Finset.sum_congr rfl
        intro b hb
        simp [ε, Finset.mem_of_mem_erase hb]
      have hminus : ∑ b ∈ U.erase a, ε b * δ b = -(∑ b ∈ U.erase a, δ b) := by
        calc
          ∑ b ∈ U.erase a, ε b * δ b = ∑ b ∈ U.erase a, -(δ b) := by
            apply Finset.sum_congr rfl
            intro b hb
            have hbnotT : b ∉ T := by
              intro hbT
              exact (Finset.disjoint_left.mp hdisj hbT) (Finset.mem_of_mem_erase hb)
            simp [ε, hbnotT]
          _ = -(∑ b ∈ U.erase a, δ b) := by rw [Finset.sum_neg_distrib]
      rw [hplus, hminus, hsumErase T, hsumErase U]
      ring
    have hsumAbout (S : Finset ℤ) :
        ∑ b ∈ S, b = (S.card : ℤ) * a + ∑ b ∈ S, δ b := by
      calc
        ∑ b ∈ S, b = ∑ b ∈ S, (a + δ b) := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [δ]
        _ = (S.card : ℤ) * a + ∑ b ∈ S, δ b := by
          rw [Finset.sum_add_distrib]
          simp
    calc
      c * a + ∑ b ∈ C, ε b * (b - a)
          = ((T.card : ℤ) * a + ∑ b ∈ T, δ b) -
              ((U.card : ℤ) * a + ∑ b ∈ U, δ b) := by
                rw [show (∑ b ∈ C, ε b * (b - a)) =
                  ∑ b ∈ C, ε b * δ b from rfl, hCsum]
                dsimp [c]
                ring
      _ = (∑ b ∈ T, b) - (∑ b ∈ U, b) := by rw [hsumAbout T, hsumAbout U]
      _ = 0 := sub_eq_zero.mpr hsum

/-- If the pivot is nonzero and the selected differences have distinct
2-adic valuations outside the short coefficient interval, adjoining the pivot
produces a dissociated set. -/
theorem pivot_dissociated
    (a : ℤ) (B : Finset ℤ)
    (ha : a ≠ 0) (haB : a ∉ B)
    (hv : (B : Set ℤ).InjOn (fun b => padicValInt 2 (b - a)))
    (havoid : ∀ b ∈ B,
      padicValInt 2 (b - a) < padicValInt 2 a ∨
        padicValInt 2 a + Nat.log 2 (B.card + 1) < padicValInt 2 (b - a)) :
    AddDissociated (↑(insert a B) : Set ℤ) := by
  by_contra hnot
  obtain ⟨T, U, hT, hU, hdisj, hne, hsum⟩ :=
    not_addDissociated_iff_exists_disjoint.mp hnot
  obtain ⟨c, C, ε, hC, hactive, hε, hc, hrel⟩ :=
    signed_relation_of_equal_subset_sums a B T U haB hT hU hdisj hne hsum
  exact no_short_pivot_relation a B C ε c ha haB hC hactive hε hc hv havoid hrel

end Erdos.Problem963

/- Original module: Erdos.Problem963.IntegerModel -/

/-!
# Integer models of finite real configurations

A rational linear functional separates every distinct pair of subset sums of a
finite real configuration. Clearing its finitely many denominators gives an
injective integer model with exactly the same subset-sum equalities. Thus
dissociation and cardinal estimates can be transferred to real configurations.
-/

namespace Erdos.Problem963

/-- The sum of a subset of a finite real configuration, indexed by the
configuration's subtype. -/
def subsetSum (A : Finset ℝ) (B : Finset A) : ℝ :=
  ∑ a ∈ B, (a.1 : ℝ)

/-- One rational linear functional separates all distinct subset sums of a
finite real configuration. -/
theorem exists_rational_subset_sum_model (A : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ B C : Finset A,
      subsetSum A B = subsetSum A C ↔
        (∑ a ∈ B, f a.1) = ∑ a ∈ C, f a.1 := by
  classical
  let I := {p : Finset A × Finset A // subsetSum A p.1 ≠ subsetSum A p.2}
  let v : I → ℝ := fun p => subsetSum A p.1.1 - subsetSum A p.1.2
  have hv : ∀ p : I, v p ≠ 0 := by
    intro p
    exact sub_ne_zero.mpr p.property
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv
  refine ⟨f, fun B C => ?_⟩
  have hsum (D : Finset A) : f (subsetSum A D) = ∑ a ∈ D, f a.1 := by
    simp [subsetSum, map_sum]
  constructor
  · intro h
    calc
      (∑ a ∈ B, f a.1) = f (subsetSum A B) := (hsum B).symm
      _ = f (subsetSum A C) := congrArg f h
      _ = ∑ a ∈ C, f a.1 := hsum C
  · intro h
    by_contra hne
    have hbad := hf (⟨(B, C), hne⟩ : I)
    have hmap : f (v (⟨(B, C), hne⟩ : I)) = 0 := by
      change f (subsetSum A B - subsetSum A C) = 0
      rw [map_sub, hsum B, hsum C, h, sub_self]
    exact hbad hmap

/-- Every finite real configuration has an injective integer model preserving
and reflecting all subset-sum equalities. -/
theorem exists_integer_subset_sum_model (A : Finset ℝ) :
    ∃ g : A → ℤ, Function.Injective g ∧ ∀ B C : Finset A,
      subsetSum A B = subsetSum A C ↔
        (∑ a ∈ B, g a) = ∑ a ∈ C, g a := by
  classical
  obtain ⟨f, hf⟩ := exists_rational_subset_sum_model A
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors ℤ) (Finset.univ : Finset A) (fun a : A => f a.1)
  let g : A → ℤ := fun a => (hb a (Finset.mem_univ a)).choose
  have hg (a : A) : (g a : ℚ) = ((b : ℤ) : ℚ) * f a.1 := by
    simpa [g, Algebra.smul_def] using (hb a (Finset.mem_univ a)).choose_spec
  have hb0 : (((b : ℤ) : ℚ)) ≠ 0 := by
    exact_mod_cast (nonZeroDivisors.coe_ne_zero b)
  have hsum (B : Finset A) :
      ((∑ a ∈ B, g a : ℤ) : ℚ) = ((b : ℤ) : ℚ) * ∑ a ∈ B, f a.1 := by
    simp only [Int.cast_sum, hg, Finset.mul_sum]
  refine ⟨g, ?_, ?_⟩
  · intro a c h
    have h' : (g a : ℚ) = (g c : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) h
    rw [hg, hg] at h'
    have hf' : f a.1 = f c.1 := mul_left_cancel₀ hb0 h'
    have heq := (hf {a} {c}).mpr (by simpa using hf')
    have : a.1 = c.1 := by simpa [subsetSum] using heq
    exact Subtype.ext this
  · intro B C
    rw [hf B C]
    constructor
    · intro h
      apply (Int.cast_inj (α := ℚ)).mp
      rw [hsum B, hsum C]
      exact congrArg (fun q : ℚ => ((b : ℤ) : ℚ) * q) h
    · intro h
      apply mul_left_cancel₀ hb0
      rw [← hsum B, ← hsum C]
      exact congrArg (fun z : ℤ => (z : ℚ)) h

/-- A finite configuration's dissociated subsets are preserved by an injective
relabeling that reflects equality of all subset sums. -/
theorem addDissociated_image_of_subset_sum_reflection
    {ι α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [DecidableEq α] [DecidableEq β]
    (f : ι → α) (g : ι → β) (hf : Function.Injective f) (hg : Function.Injective g)
    (hrel : ∀ B C : Finset ι,
      (∑ x ∈ B, f x) = ∑ x ∈ C, f x ↔ (∑ x ∈ B, g x) = ∑ x ∈ C, g x)
    (S : Finset ι) (hS : AddDissociated (↑(S.image f) : Set α)) :
    AddDissociated (↑(S.image g) : Set β) := by
  classical
  intro T hT U hU hsum
  have hT' : T ⊆ S.image g := by exact_mod_cast hT
  have hU' : U ⊆ S.image g := by exact_mod_cast hU
  obtain ⟨T', hTS, hTeq⟩ := Finset.subset_image_iff.mp hT'
  obtain ⟨U', hUS, hUeq⟩ := Finset.subset_image_iff.mp hU'
  have hsumG : (∑ x ∈ T', g x) = ∑ x ∈ U', g x := by
    calc
      (∑ x ∈ T', g x) = ∑ y ∈ T'.image g, y := by
        rw [Finset.sum_image (fun x _ y _ h => hg h)]
      _ = ∑ y ∈ U'.image g, y := by simpa [hTeq, hUeq] using hsum
      _ = ∑ x ∈ U', g x := by
        rw [Finset.sum_image (fun x _ y _ h => hg h)]
  have hsumF : (∑ x ∈ T', f x) = ∑ x ∈ U', f x := (hrel T' U').mpr hsumG
  have hTF : (↑(T'.image f) : Set α) ⊆ ↑(S.image f) := by
    exact_mod_cast Finset.image_subset_image hTS
  have hUF : (↑(U'.image f) : Set α) ⊆ ↑(S.image f) := by
    exact_mod_cast Finset.image_subset_image hUS
  have hsumF' : (∑ y ∈ T'.image f, y) = ∑ y ∈ U'.image f, y := by
    simpa only [Finset.sum_image (fun x _ y _ h => hf h)] using hsumF
  have hEq := hS hTF hUF hsumF'
  calc
    T = T'.image g := hTeq.symm
    _ = U'.image g := congrArg (Finset.image g) ((Finset.image_inj hf).mp hEq)
    _ = U := hUeq

/-- A cardinal bound expressed in terms of the largest dissociated subset of
an integer set also holds for every finite real set. -/
theorem real_card_bound_of_integer_card_bound
    (hInt : ∀ (S : Finset ℤ) (d : ℕ),
      (∀ B : Finset ℤ, B ⊆ S → AddDissociated (↑B : Set ℤ) → B.card ≤ d) →
        S.card ≤ (d + 1) * 2 ^ d)
    (A : Finset ℝ) (d : ℕ)
    (hA : ∀ B : Finset ℝ, B ⊆ A → AddDissociated (↑B : Set ℝ) → B.card ≤ d) :
    A.card ≤ (d + 1) * 2 ^ d := by
  classical
  obtain ⟨g, hg, hrel⟩ := exists_integer_subset_sum_model A
  let M : Finset ℤ := (Finset.univ : Finset A).image g
  have hMcard : M.card = A.card := by
    dsimp [M]
    rw [Finset.card_image_of_injective _ hg]
    simp
  have hMbound : ∀ B : Finset ℤ, B ⊆ M →
      AddDissociated (↑B : Set ℤ) → B.card ≤ d := by
    intro B hB hDB
    have hB' : B ⊆ (Finset.univ : Finset A).image g := hB
    obtain ⟨T, _, hTeq⟩ := Finset.subset_image_iff.mp hB'
    have hDT : AddDissociated (↑(T.image Subtype.val) : Set ℝ) :=
      addDissociated_image_of_subset_sum_reflection
        g (fun a : A => (a.1 : ℝ)) hg Subtype.val_injective
        (fun X Y => (hrel X Y).symm) T (by simpa only [hTeq] using hDB)
    have hTA : T.image Subtype.val ⊆ A := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.property
    have hTcard : T.card ≤ d := by
      simpa only [Finset.card_image_of_injective T Subtype.val_injective] using
        hA (T.image Subtype.val) hTA hDT
    simpa only [← hTeq, Finset.card_image_of_injective T hg] using hTcard
  calc
    A.card = M.card := hMcard.symm
    _ ≤ (d + 1) * 2 ^ d := hInt M d hMbound

end Erdos.Problem963

/- Original module: Erdos.Problem963.LogBound -/

/-!
# The logarithmic form of the Problem 963 cardinal bound

This elementary implication converts a cardinal estimate for a dissociated
subset into the real logarithmic lower bound.
-/

namespace Erdos.Problem963

/-- The cardinal estimate `n ≤ (d + 1) 2 ^ d` implies the stated logarithmic
lower bound for `d`. -/
theorem log_bound_of_card_le (n d : ℕ) (hn : 0 < n)
    (hbound : n ≤ (d + 1) * 2 ^ d) :
    Real.logb 2 (n : ℝ) - Real.logb 2 (Real.logb 2 (n : ℝ) + 1) ≤ (d : ℝ) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnOne : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg hb hnOne
  have hcast : (n : ℝ) ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ d := by
    exact_mod_cast hbound
  have hraw : Real.logb 2 (n : ℝ) ≤ (d : ℝ) + Real.logb 2 ((d : ℝ) + 1) := by
    have h := Real.logb_le_logb_of_le hb hnR hcast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one hb] at h
    linarith
  by_cases hd : (d : ℝ) ≤ Real.logb 2 (n : ℝ)
  · have hmono : Real.logb 2 ((d : ℝ) + 1) ≤
        Real.logb 2 (Real.logb 2 (n : ℝ) + 1) :=
      Real.logb_le_logb_of_le hb (by positivity) (by linarith)
    linarith
  · have hmono : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ) + 1) :=
      Real.logb_nonneg hb (by linarith)
    linarith

end Erdos.Problem963

/- Original module: Erdos.Problem963.CardBound -/

/-!
# The near-logarithmic dissociation bound for finite real sets

The binary residue tree supplies integer points with distinct 2-adic
valuations of their differences from a pivot. The valuation argument gives a
dissociated subset, and an integer model transfers the cardinal estimate to
finite real sets.
-/

namespace Erdos.Problem963

/-- A finite integer set with more than `2^h` points has a pivot and at least
`h+1` other points whose differences from it have distinct 2-adic valuations.
This is supplied by the binary residue-tree argument. -/
private def BranchExtraction (S : Finset ℤ) : Prop :=
  ∀ h : ℕ, 2 ^ h < S.card →
    ∃ a ∈ S, ∃ T : Finset ℤ,
      T ⊆ S.erase a ∧ h + 1 ≤ T.card ∧
        (T : Set ℤ).InjOn (fun b => padicValInt 2 (b - a))

/-- The branch-extraction statement and the valuation argument imply the
sharper integer cardinal estimate. -/
private theorem card_le_pow_of_branch_extraction
    (S : Finset ℤ) (d : ℕ)
    (hextract : BranchExtraction S)
    (hbound : ∀ B : Finset ℤ, B ⊆ S → AddDissociated (B : Set ℤ) → B.card ≤ d) :
    S.card ≤ 2 ^ (d + Nat.log 2 (d + 1)) := by
  classical
  let L := Nat.log 2 (d + 1)
  by_contra hcard
  have hlarge : 2 ^ (d + L) < S.card := Nat.lt_of_not_ge hcard
  obtain ⟨a, ha, T, hT, hTcard, hv⟩ := hextract (d + L) hlarge
  have haT : a ∉ T := by
    intro hmem
    exact (Finset.mem_erase.mp (hT hmem)).1 rfl
  have hTS : T ⊆ S := by
    intro b hb
    exact Finset.mem_of_mem_erase (hT hb)
  by_cases ha0 : a = 0
  · have hsize : d + 1 ≤ T.card := by omega
    obtain ⟨B, hB, hBcard⟩ := Finset.exists_subset_card_eq hsize
    have hBS : B ⊆ S := hB.trans hTS
    have hB0 : 0 ∉ B := by
      intro hb
      exact haT (ha0 ▸ hB hb)
    have hvalB : (B : Set ℤ).InjOn (fun b => padicValInt 2 b) := by
      intro b hb c hc heq
      apply hv (hB hb) (hB hc)
      simpa [ha0] using heq
    have hD := zero_pivot_dissociated B hB0 hvalB
    have hsmall := hbound B hBS hD
    omega
  · let u := padicValInt 2 a
    let bad : Finset ℤ := T.filter
      (fun b => u ≤ padicValInt 2 (b - a) ∧ padicValInt 2 (b - a) ≤ u + L)
    let good : Finset ℤ := T.filter
      (fun b => ¬ (u ≤ padicValInt 2 (b - a) ∧ padicValInt 2 (b - a) ≤ u + L))
    have hbadmap : Set.MapsTo (fun b => padicValInt 2 (b - a))
        (bad : Set ℤ) (Finset.Icc u (u + L) : Set ℕ) := by
      intro b hb
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hb).2
    have hbadinj : (bad : Set ℤ).InjOn
        (fun b => padicValInt 2 (b - a)) := by
      intro b hb c hc heq
      exact hv (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 heq
    have hbadcard : bad.card ≤ L + 1 := by
      have h := Finset.card_le_card_of_injOn
        (fun b => padicValInt 2 (b - a)) hbadmap hbadinj
      simp only [Nat.card_Icc] at h
      change bad.card ≤ u + L + 1 - u at h
      omega
    have hparts : T.card = bad.card + good.card := by
      have h := Finset.card_filter_add_card_filter_not (s := T)
        (fun b => u ≤ padicValInt 2 (b - a) ∧
          padicValInt 2 (b - a) ≤ u + L)
      simpa only [bad, good] using h.symm
    have hgoodcard : d ≤ good.card := by omega
    obtain ⟨B, hB, hBcard⟩ := Finset.exists_subset_card_eq hgoodcard
    have hBT : B ⊆ T := by
      intro b hb
      exact (Finset.mem_filter.mp (hB hb)).1
    have haB : a ∉ B := by
      intro hb
      exact haT (hBT hb)
    have hBS : insert a B ⊆ S := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact hTS (hBT hb)
    have hvalB : (B : Set ℤ).InjOn
        (fun b => padicValInt 2 (b - a)) := by
      intro b hb c hc heq
      exact hv (hBT hb) (hBT hc) heq
    have hgood : ∀ b ∈ B,
        padicValInt 2 (b - a) < padicValInt 2 a ∨
          padicValInt 2 a + Nat.log 2 (B.card + 1) < padicValInt 2 (b - a) := by
      intro b hb
      have hnot := (Finset.mem_filter.mp (hB hb)).2
      have hcases : padicValInt 2 (b - a) < u ∨
          u + L < padicValInt 2 (b - a) := by omega
      simpa [u, L, hBcard] using hcases
    have hD := pivot_dissociated a B ha0 haB hvalB hgood
    have hsmall := hbound (insert a B) hBS hD
    simp [haB, hBcard] at hsmall

/-- The estimate in the usual product form. -/
private theorem card_le_mul_pow_of_branch_extraction
    (S : Finset ℤ) (d : ℕ)
    (hextract : BranchExtraction S)
    (hbound : ∀ B : Finset ℤ, B ⊆ S → AddDissociated (B : Set ℤ) → B.card ≤ d) :
    S.card ≤ (d + 1) * 2 ^ d := by
  calc
    S.card ≤ 2 ^ (d + Nat.log 2 (d + 1)) :=
      card_le_pow_of_branch_extraction S d hextract hbound
    _ = 2 ^ d * 2 ^ Nat.log 2 (d + 1) := by rw [pow_add]
    _ ≤ 2 ^ d * (d + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
    _ = (d + 1) * 2 ^ d := Nat.mul_comm _ _

private theorem branchExtraction (S : Finset ℤ) : BranchExtraction S := by
  intro h hlarge
  obtain ⟨a, ha, T, hTS, hTcard, haT, hv⟩ :=
    exists_int_valuation_companions S h hlarge
  refine ⟨a, ha, T, ?_, by omega, hv⟩
  intro b hb
  exact Finset.mem_erase.mpr ⟨by
    intro hba
    exact haT (hba ▸ hb), hTS hb⟩

/-- If every dissociated subset of an integer set has size at most `d`, then
the set has at most `2^(d+⌊log₂(d+1)⌋)` points. -/
theorem integer_card_le_pow (S : Finset ℤ) (d : ℕ)
    (hbound : ∀ B : Finset ℤ, B ⊆ S → AddDissociated (B : Set ℤ) → B.card ≤ d) :
    S.card ≤ 2 ^ (d + Nat.log 2 (d + 1)) :=
  card_le_pow_of_branch_extraction S d (branchExtraction S) hbound

/-- The cardinal bound in product form. -/
theorem integer_card_bound (S : Finset ℤ) (d : ℕ)
    (hbound : ∀ B : Finset ℤ, B ⊆ S → AddDissociated (B : Set ℤ) → B.card ≤ d) :
    S.card ≤ (d + 1) * 2 ^ d :=
  card_le_mul_pow_of_branch_extraction S d (branchExtraction S) hbound

/-- Every nonempty finite real set has a dissociated subset achieving the
near-logarithmic lower bound. -/
theorem exists_real_dissociated_large
    (A : Finset ℝ) (hA : A.Nonempty) :
    ∃ B : Finset ℝ, B ⊆ A ∧ AddDissociated (B : Set ℝ) ∧
      Real.logb 2 (A.card : ℝ) -
        Real.logb 2 (Real.logb 2 (A.card : ℝ) + 1) ≤ (B.card : ℝ) := by
  classical
  let F : Finset (Finset ℝ) := A.powerset.filter
    (fun B => AddDissociated (B : Set ℝ))
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨B, hBF, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hBF).1
  have hBD : AddDissociated (B : Set ℝ) := (Finset.mem_filter.mp hBF).2
  have hbound : ∀ C : Finset ℝ, C ⊆ A →
      AddDissociated (C : Set ℝ) → C.card ≤ B.card := by
    intro C hCA hCD
    exact hmax C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCA, hCD⟩)
  have hcard := real_card_bound_of_integer_card_bound integer_card_bound A B.card hbound
  exact ⟨B, hBA, hBD,
    log_bound_of_card_le A.card B.card (Finset.card_pos.mpr hA) hcard⟩

end Erdos.Problem963
