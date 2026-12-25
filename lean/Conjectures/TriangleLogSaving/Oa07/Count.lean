import Conjectures.TriangleLogSaving.Oa07.Linear

namespace OA07Frame
open Finset

def clsTable : List (List ℕ × Bool × ℕ) :=
  [
    ([56,57,58], false, 0x2afc),
    ([62,63,64], false, 0x238d),
    ([53,54,55], true, 0x671),
    ([26,27,28], false, 0x7080),
    ([38,39,40], false, 0x4804),
    ([65,66,67], false, 0x1401),
    ([44,45,46], true, 0x42),
    ([32,33,34], false, 0x2100),
    ([29,30,31], false, 0x1100),
    ([42], false, 0x300),
    ([52], false, 0x4080),
    ([35,36,37], false, 0x808),
    ([23,24,25], false, 0x802),
    ([68,69,70], false, 0x12),
    ([16,17,18,19], false, 0x4000),
    ([41,43], false, 0x200),
    ([59,60,61], false, 0x100),
    ([50,51], false, 0x80),
    ([10,49], false, 0x2),
    ([7], false, 0x1),
    ([0,1,2,3,4,5,6,8,9,11,12,13,14,15,20,21,22,47,48,71,72,73], false, 0x0)
  ]

def clsUnion : List (List ℕ × Bool × ℕ) → Finset ℕ
  | [] => ∅
  | c :: rest => c.1.toFinset ∪ clsUnion rest

def remMask : List (List ℕ × Bool × ℕ) → ℕ
  | [] => 0
  | c :: rest => c.2.2 ||| remMask rest

def remK0 : List (List ℕ × Bool × ℕ) → ℕ
  | [] => 0
  | c :: rest => (if c.2.1 then c.1.length else 0) + remK0 rest

def hitMask (S : Finset ℕ) : ℕ :=
  (List.finRange 15).foldl (fun acc t =>
    if (S ∩ KSet t.succ).Nonempty then acc ||| (1 <<< t.val) else acc) 0

def condState (c0 msk : ℕ) (S : Finset ℕ) : Prop :=
  2 ≤ c0 + (S ∩ KSet 0).card ∧ (msk ||| hitMask S) = 32767

instance : DecidablePred cond := fun S =>
  inferInstanceAs (Decidable (2 ≤ (S ∩ KSet 0).card ∧ ∀ t : Fin 15, (S ∩ KSet t.succ).Nonempty))

instance (c0 msk : ℕ) : DecidablePred (condState c0 msk) := fun S =>
  inferInstanceAs (Decidable (2 ≤ c0 + (S ∩ KSet 0).card ∧ (msk ||| hitMask S) = 32767))

def dfsCount : List (List ℕ × Bool × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], rem, c0, msk => if rem = 0 ∧ 2 ≤ c0 ∧ msk = 32767 then 1 else 0
  | c :: rest, rem, c0, msk =>
    if (msk ||| c.2.2 ||| remMask rest) != 32767 then 0
    else if c0 + min rem ((if c.2.1 then c.1.length else 0) + remK0 rest) < 2 then 0
    else
      (List.range (min rem c.1.length + 1)).foldl (fun acc k =>
        let nc0 := min 2 (c0 + if c.2.1 then k else 0)
        let nmsk := if 0 < k then msk ||| c.2.2 else msk
        acc + c.1.length.choose k * dfsCount rest (rem - k) nc0 nmsk) 0

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma dfs_vals :
    dfsCount clsTable 0 0 0 = 0 ∧
    dfsCount clsTable 1 0 0 = 0 ∧
    dfsCount clsTable 2 0 0 = 0 ∧
    dfsCount clsTable 3 0 0 = 0 ∧
    dfsCount clsTable 4 0 0 = 0 ∧
    dfsCount clsTable 5 0 0 = 2997 := by decide +kernel

-- Structural properties of clsTable (all tiny decide +kernel checks on 74 points!)
def clsValid : List (List ℕ × Bool × ℕ) → Bool
  | [] => true
  | c :: rest =>
    decide (c.2.2 < 32768) &&
    decide c.1.Nodup &&
    c.1.all (fun x =>
      decide (x ∉ clsUnion rest) &&
      (decide (x ∈ KSet 0) == c.2.1) &&
      ((List.finRange 15).all fun t => decide (x ∈ KSet t.succ) == c.2.2.testBit t.val)) &&
    clsValid rest

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma clsValid_ok : clsValid clsTable = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma clsUnion_eq_Z : clsUnion clsTable = Z := by decide +kernel

lemma hitMask_bit (S : Finset ℕ) (t : Fin 15) :
    (hitMask S).testBit t.val = true ↔ (S ∩ KSet t.succ).Nonempty := by
  have hfold : ∀ (L : List (Fin 15)) (acc : ℕ),
      (L.foldl (fun a u => if (S ∩ KSet u.succ).Nonempty then a ||| (1 <<< u.val) else a) acc).testBit t.val = true ↔
      acc.testBit t.val = true ∨ (t ∈ L ∧ (S ∩ KSet t.succ).Nonempty) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons u rest ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hne : (S ∩ KSet u.succ).Nonempty
      · simp only [hne, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow, decide_eq_true_eq]
        constructor
        · rintro ((ha | he) | ⟨hm, hs⟩)
          · exact Or.inl ha
          · have htu : t = u := Fin.ext he.symm
            subst htu; exact Or.inr ⟨Or.inl rfl, hne⟩
          · exact Or.inr ⟨Or.inr hm, hs⟩
        · rintro (ha | ⟨rfl | hm, hs⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hm, hs⟩
      · simp only [hne, ↓reduceIte]
        constructor
        · rintro (ha | ⟨hm, hs⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hm, hs⟩
        · rintro (ha | ⟨rfl | hm, hs⟩)
          · exact Or.inl ha
          · exact (hne hs).elim
          · exact Or.inr ⟨hm, hs⟩
  have h0 := hfold (List.finRange 15) 0
  simpa [hitMask, List.mem_finRange] using h0

lemma testBit_ge15_false {n k : ℕ} (hn : n < 32768) (hk : 15 ≤ k) : n.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (le_trans (by decide : 32768 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by omega) hk)))

lemma lt_32768_of_testBit_false {n : ℕ} (h : ∀ k, 15 ≤ k → n.testBit k = false) : n < 32768 := by
  have h0 : n >>> 15 = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_shiftRight, Nat.zero_testBit, h (15 + j) (by omega)]
  rw [Nat.shiftRight_eq_div_pow] at h0
  have : 2 ^ 15 = 32768 := by decide
  omega

lemma hitMask_lt (S : Finset ℕ) : hitMask S < 32768 := by
  have hfold : ∀ (L : List (Fin 15)) (acc : ℕ), acc < 32768 →
      L.foldl (fun a u => if (S ∩ KSet u.succ).Nonempty then a ||| (1 <<< u.val) else a) acc < 32768 := by
    intro L
    induction L with
    | nil => intro acc ha; exact ha
    | cons u rest ih =>
      intro acc ha
      simp only [List.foldl_cons]
      apply ih
      by_cases hne : (S ∩ KSet u.succ).Nonempty
      · simp only [hne, ↓reduceIte]
        have hu_lt : (1 <<< u.val) < 2 ^ 15 := by
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega) u.isLt
        exact Nat.or_lt_two_pow (n := 15) ha hu_lt
      · simpa [hne] using ha
  exact hfold (List.finRange 15) 0 (by decide)

lemma hitMask_union (A B : Finset ℕ) : hitMask (A ∪ B) = hitMask A ||| hitMask B := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_or, Bool.or_eq_true, hitMask_bit (A ∪ B) ⟨k, hk⟩,
        hitMask_bit A ⟨k, hk⟩, hitMask_bit B ⟨k, hk⟩, union_inter_distrib_right, union_nonempty]
  · rw [Nat.testBit_or, testBit_ge15_false (hitMask_lt (A ∪ B)) (by omega),
        testBit_ge15_false (hitMask_lt A) (by omega), testBit_ge15_false (hitMask_lt B) (by omega)]
    rfl

lemma cond_iff_condState (S : Finset ℕ) : cond S ↔ condState 0 0 S := by
  unfold cond condState
  simp only [zero_add, Nat.zero_or]
  apply and_congr_right
  intro _
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 15
    · have h1 := (hitMask_bit S ⟨k, hk⟩).mpr (hall ⟨k, hk⟩)
      have h2 : (32767 : ℕ).testBit k = true := by
        rw [show (32767 : ℕ) = 2 ^ 15 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      rw [h1, h2]
    · rw [testBit_ge15_false (hitMask_lt S) (by omega),
          testBit_ge15_false (by decide : (32767 : ℕ) < 32768) (by omega)]
  · intro heq t
    rw [← hitMask_bit S t, heq, show (32767 : ℕ) = 2 ^ 15 - 1 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true t.isLt

lemma hitMask_empty : hitMask ∅ = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 15
  · rw [Nat.zero_testBit, Bool.eq_false_iff]
    intro h; have := (hitMask_bit ∅ ⟨k, hk⟩).mp h; simp at this
  · rw [Nat.zero_testBit, testBit_ge15_false (hitMask_lt ∅) (by omega)]

lemma remMask_lt (L : List (List ℕ × Bool × ℕ)) (hv : clsValid L = true) :
    remMask L < 32768 := by
  induction L with
  | nil => simp [remMask]
  | cons c rest ih =>
    simp only [clsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.or_lt_two_pow (n := 15) hv.1.1.1 (ih hv.2)

lemma cls_subset_remMask (L : List (List ℕ × Bool × ℕ)) (hv : clsValid L = true)
    {S : Finset ℕ} (hS : S ⊆ clsUnion L) :
    (hitMask S ||| remMask L) = remMask L ∧ (S ∩ KSet 0).card ≤ min S.card (remK0 L) := by
  induction L generalizing S with
  | nil =>
    have hSe : S = ∅ := subset_empty.mp hS
    subst hSe
    simp [hitMask_empty, remMask, remK0]
  | cons c rest ih =>
    simp only [clsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨_hcm, hnd⟩, hall⟩, hv_rest⟩ := hv
    have hdisj : Disjoint c.1.toFinset (clsUnion rest) := by
      refine disjoint_left.mpr fun x hx hrest => ?_
      have hx' := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
      exact hx'.1.1 hrest
    let S1 := S ∩ c.1.toFinset
    let S2 := S ∩ clsUnion rest
    have hSunion : S = S1 ∪ S2 := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]; exact hS
    have hSdisj : Disjoint S1 S2 := hdisj.mono inter_subset_right inter_subset_right
    obtain ⟨hm2, hk2⟩ := ih hv_rest (show S2 ⊆ clsUnion rest from inter_subset_right)
    have hm1 : (hitMask S1 ||| c.2.2) = c.2.2 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or]
      by_cases hk : k < 15
      · cases hb : (hitMask S1).testBit k
        · simp
        · obtain ⟨x, hx⟩ := (hitMask_bit S1 ⟨k, hk⟩).mp hb
          obtain ⟨hxS1, hxK⟩ := mem_inter.mp hx
          have hxc : x ∈ c.1 := List.mem_toFinset.mp (mem_inter.mp hxS1).2
          have hx' := List.all_eq_true.mp hall x hxc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
          have hbit := List.all_eq_true.mp hx'.2 ⟨k, hk⟩ (List.mem_finRange _)
          rw [beq_iff_eq, decide_eq_true hxK] at hbit
          simp [← hbit]
      · rw [testBit_ge15_false (hitMask_lt S1) (by omega)]; simp
    have hk1 : (S1 ∩ KSet 0).card ≤ (if c.2.1 then c.1.length else 0) := by
      by_cases hc0 : c.2.1 = true
      · simp only [hc0, ↓reduceIte]
        exact (card_le_card (inter_subset_left.trans inter_subset_right)).trans (List.toFinset_card_le c.1)
      · have hcf : c.2.1 = false := Bool.eq_false_iff.mpr hc0
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hemp : S1 ∩ KSet 0 = ∅ := by
          ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hxS1 hxK0
          have hxc : x ∈ c.1 := List.mem_toFinset.mp (mem_inter.mp hxS1).2
          have hx' := List.all_eq_true.mp hall x hxc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx'
          rw [decide_eq_true hxK0, hcf] at hx'
          exact Bool.noConfusion hx'.1.2
        simp [hemp]
    constructor
    · rw [hSunion, hitMask_union, remMask]
      apply Nat.eq_of_testBit_eq; intro k
      have h1 := congrArg (fun n => n.testBit k) hm1
      have h2 := congrArg (fun n => n.testBit k) hm2
      simp only [Nat.testBit_or] at h1 h2 ⊢
      cases h1a : (hitMask S1).testBit k <;> cases h2a : (hitMask S2).testBit k <;>
        cases hca : c.2.2.testBit k <;> cases hra : (remMask rest).testBit k <;>
        simp [h1a, h2a, hca, hra] at h1 h2 ⊢
    · have hcS : S.card = S1.card + S2.card := by rw [hSunion, card_union_of_disjoint hSdisj]
      have hcK : (S ∩ KSet 0).card = (S1 ∩ KSet 0).card + (S2 ∩ KSet 0).card := by
        rw [hSunion, union_inter_distrib_right, card_union_of_disjoint (hSdisj.mono inter_subset_left inter_subset_left)]
      have hle1 : (S1 ∩ KSet 0).card ≤ S1.card := card_le_card inter_subset_left
      rw [remK0, hcS, hcK]
      omega

lemma foldl_add_nat (L : List ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    L.foldl (fun a k => a + f k) acc = acc + (L.map f).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

lemma dfsCount_correct (L : List (List ℕ × Bool × ℕ)) (hv : clsValid L = true) :
    ∀ (rem c0 msk : ℕ), msk < 32768 →
      (((clsUnion L).powersetCard rem).filter (condState c0 msk)).card = dfsCount L rem c0 msk := by
  induction L with
  | nil =>
    intro rem c0 msk hmsk
    simp only [clsUnion, dfsCount]
    by_cases hrem : rem = 0
    · subst hrem
      simp only [powersetCard_zero, filter_singleton, condState, empty_inter, card_empty, add_zero,
        hitMask_empty, Nat.or_zero, true_and]
      split_ifs <;> simp
    · have hemp : ((∅ : Finset ℕ).powersetCard rem) = ∅ := by
        ext s; simp only [mem_powersetCard, subset_empty, notMem_empty, iff_false, not_and]
        rintro rfl; simp only [card_empty]; exact fun h => hrem h.symm
      rw [hemp, filter_empty, card_empty]; simp [hrem]
  | cons c rest ih =>
    intro rem c0 msk hmsk
    have hv' := hv
    simp only [clsValid, Bool.and_eq_true, decide_eq_true_eq] at hv'
    obtain ⟨⟨⟨hc_msk_lt, hnd⟩, hall⟩, hv_rest⟩ := hv'
    have hrem_lt : remMask rest < 32768 := remMask_lt rest hv_rest
    have hdisj : Disjoint c.1.toFinset (clsUnion rest) := by
      refine disjoint_left.mpr fun x hx hrest => ?_
      have hx' := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
      exact hx'.1.1 hrest
    -- First check pruning branches!
    simp only [dfsCount]
    by_cases hpm : (msk ||| c.2.2 ||| remMask rest) ≠ 32767
    · rw [ite_eq_left_iff.mpr (fun h => (h (bne_iff_ne.mpr hpm)).elim)]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro S hS hcond
      obtain ⟨hSsub, _⟩ := mem_powersetCard.mp hS
      obtain ⟨hrm, _⟩ := cls_subset_remMask (c :: rest) hv hSsub
      apply hpm
      have h1 := hcond.2
      rw [← h1]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 15
      · have h32767 : (32767 : ℕ).testBit k = true := by
          rw [show (32767 : ℕ) = 2 ^ 15 - 1 by decide, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hk
        have h2 := congrArg (fun n => n.testBit k) hrm
        have h3 := congrArg (fun n => n.testBit k) h1
        simp only [remMask, Nat.testBit_or, h32767] at h2 h3 ⊢
        cases hma : msk.testBit k <;> cases hsa : (hitMask S).testBit k <;>
          cases hca : c.2.2.testBit k <;> cases hra : (remMask rest).testBit k <;>
          simp [hma, hsa, hca, hra] at h2 h3 ⊢
      · have hk15 : 15 ≤ k := by omega
        simp only [Nat.testBit_or, testBit_ge15_false hmsk hk15,
          testBit_ge15_false hc_msk_lt hk15, testBit_ge15_false hrem_lt hk15,
          testBit_ge15_false (hitMask_lt S) hk15]; rfl
    push Not at hpm
    rw [ite_eq_right_iff.mpr (fun h => absurd (bne_iff_ne.mp h) (not_not.mpr hpm))]
    by_cases hpk : c0 + min rem ((if c.2.1 then c.1.length else 0) + remK0 rest) < 2
    · rw [ite_eq_left_iff.mpr (fun h => (h hpk).elim)]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro S hS hcond
      obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp hS
      obtain ⟨_, hk0⟩ := cls_subset_remMask (c :: rest) hv hSsub
      rw [hScard, remK0] at hk0
      have := hcond.1
      omega
    rw [ite_eq_right_iff.mpr (fun h => (hpk h).elim)]
    -- Main induction step: partition S = S1 ∪ S2 by k = S1.card!
    have hcardC : c.1.toFinset.card = c.1.length := List.toFinset_card_of_nodup hnd
    have hS1_props : ∀ S1 ⊆ c.1.toFinset,
        (S1 ∩ KSet 0).card = (if c.2.1 then S1.card else 0) ∧
        hitMask S1 = (if 0 < S1.card then c.2.2 else 0) := by
      intro S1 hS1
      constructor
      · by_cases hc0 : c.2.1 = true
        · simp only [hc0, ↓reduceIte]
          rw [inter_eq_left.mpr]
          intro x hx
          have hx' := List.all_eq_true.mp hall x (List.mem_toFinset.mp (hS1 hx))
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx'
          exact of_decide_eq_true (hx'.1.2.trans hc0)
        · have hcf : c.2.1 = false := Bool.eq_false_iff.mpr hc0
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          have hemp : S1 ∩ KSet 0 = ∅ := by
            ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
            intro hx1 hxK
            have hx' := List.all_eq_true.mp hall x (List.mem_toFinset.mp (hS1 hx1))
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx'
            rw [decide_eq_true hxK, hcf] at hx'
            exact Bool.noConfusion hx'.1.2
          simp [hemp]
      · by_cases hpos : 0 < S1.card
        · simp only [hpos, ↓reduceIte]
          obtain ⟨x0, hx0⟩ := card_pos.mp hpos
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 15
          · apply Bool.eq_iff_iff.mpr
            rw [hitMask_bit S1 ⟨k, hk⟩]
            constructor
            · rintro ⟨x, hx⟩
              obtain ⟨hx1, hxK⟩ := mem_inter.mp hx
              have hx' := List.all_eq_true.mp hall x (List.mem_toFinset.mp (hS1 hx1))
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
              have hb := List.all_eq_true.mp hx'.2 ⟨k, hk⟩ (List.mem_finRange _)
              rw [beq_iff_eq, decide_eq_true hxK] at hb
              exact hb.symm
            · intro hbit
              refine ⟨x0, mem_inter.mpr ⟨hx0, ?_⟩⟩
              have hx' := List.all_eq_true.mp hall x0 (List.mem_toFinset.mp (hS1 hx0))
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
              have hb := List.all_eq_true.mp hx'.2 ⟨k, hk⟩ (List.mem_finRange _)
              rw [beq_iff_eq, hbit] at hb
              exact of_decide_eq_true hb
          · rw [testBit_ge15_false (hitMask_lt S1) (by omega),
                testBit_ge15_false hc_msk_lt (by omega)]
        · have hSe : S1 = ∅ := card_eq_zero.mp (by omega)
          subst hSe
          simp only [card_empty, lt_self_iff_false, ↓reduceIte]
          exact hitMask_empty
    -- Bijection with sigma over k ∈ range (min rem c.1.length + 1)
    let pieces := (range (min rem c.1.length + 1)).biUnion fun k =>
      ((c.1.toFinset.powersetCard k) ×ˢ
       (((clsUnion rest).powersetCard (rem - k)).filter
         (condState (min 2 (c0 + if c.2.1 then k else 0)) (if 0 < k then msk ||| c.2.2 else msk)))).image
      (fun p => p.1 ∪ p.2)
    have hpieces_eq : ((clsUnion (c :: rest)).powersetCard rem).filter (condState c0 msk) = pieces := by
      ext S
      simp only [pieces, clsUnion, mem_filter, mem_powersetCard, mem_biUnion, mem_range, mem_image,
        mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨hSsub, hScard⟩, hst⟩
        let S1 := S ∩ c.1.toFinset
        let S2 := S ∩ clsUnion rest
        have hS1sub : S1 ⊆ c.1.toFinset := inter_subset_right
        have hS2sub : S2 ⊆ clsUnion rest := inter_subset_right
        have hSunion : S1 ∪ S2 = S := by
          rw [← inter_union_distrib_left, inter_eq_left]; exact hSsub
        have hSdisj : Disjoint S1 S2 := hdisj.mono hS1sub hS2sub
        have hsum_card : S1.card + S2.card = rem := by
          rw [← card_union_of_disjoint hSdisj, hSunion, hScard]
        have hk_le : S1.card ≤ min rem c.1.length := by
          rw [← hcardC]; exact le_min (by omega) (card_le_card hS1sub)
        refine ⟨S1.card, by omega, S1, S2, ⟨⟨hS1sub, rfl⟩, ⟨hS2sub, by omega⟩, ?_⟩, hSunion⟩
        obtain ⟨hk0_1, hmsk_1⟩ := hS1_props S1 hS1sub
        have hcK : (S ∩ KSet 0).card = (S1 ∩ KSet 0).card + (S2 ∩ KSet 0).card := by
          rw [← hSunion, union_inter_distrib_right, card_union_of_disjoint (hSdisj.mono inter_subset_left inter_subset_left)]
        have hmU : hitMask S = hitMask S1 ||| hitMask S2 := by rw [← hSunion, hitMask_union]
        constructor
        · have := hst.1; rw [hcK, hk0_1] at this; omega
        · have := hst.2; rw [hmU, hmsk_1] at this
          by_cases hp : 0 < S1.card
          · simp only [hp, ↓reduceIte] at this ⊢
            rw [Nat.or_assoc]; exact this
          · simp only [hp, ↓reduceIte, Nat.zero_or] at this ⊢
            exact this
      · rintro ⟨k, hk, S1, S2, ⟨⟨hS1sub, hS1c⟩, ⟨hS2sub, hS2c⟩, hst2⟩, rfl⟩
        have hSdisj : Disjoint S1 S2 := hdisj.mono hS1sub hS2sub
        obtain ⟨hk0_1, hmsk_1⟩ := hS1_props S1 hS1sub
        have hcK : ((S1 ∪ S2) ∩ KSet 0).card = (S1 ∩ KSet 0).card + (S2 ∩ KSet 0).card := by
          rw [union_inter_distrib_right, card_union_of_disjoint (hSdisj.mono inter_subset_left inter_subset_left)]
        refine ⟨⟨union_subset (hS1sub.trans subset_union_left) (hS2sub.trans subset_union_right),
          by rw [card_union_of_disjoint hSdisj, hS1c, hS2c]; omega⟩, ?_, ?_⟩
        · have := hst2.1; rw [hcK, hk0_1, hS1c]; omega
        · rw [hitMask_union, hmsk_1, hS1c]
          have := hst2.2
          by_cases hp : 0 < k
          · simp only [hp, ↓reduceIte] at this ⊢
            rw [← Nat.or_assoc]; exact this
          · simp only [hp, ↓reduceIte, Nat.zero_or] at this ⊢
            exact this
    rw [hpieces_eq]
    have hdisj_k : (range (min rem c.1.length + 1) : Set ℕ).PairwiseDisjoint fun k =>
        ((c.1.toFinset.powersetCard k) ×ˢ
         (((clsUnion rest).powersetCard (rem - k)).filter
           (condState (min 2 (c0 + if c.2.1 then k else 0)) (if 0 < k then msk ||| c.2.2 else msk)))).image
        (fun p => p.1 ∪ p.2) := by
      intro k1 _ k2 _ hne
      refine disjoint_left.mpr fun S h1 h2 => ?_
      obtain ⟨⟨A1, B1⟩, hAB1, rfl⟩ := mem_image.mp h1
      obtain ⟨⟨A2, B2⟩, hAB2, hEq⟩ := mem_image.mp h2
      obtain ⟨hA1, hB1⟩ := mem_product.mp hAB1
      obtain ⟨hA2, hB2⟩ := mem_product.mp hAB2
      have hA1sub := (mem_powersetCard.mp hA1).1
      have hB1sub := (mem_powersetCard.mp (mem_filter.mp hB1).1).1
      have hA2sub := (mem_powersetCard.mp hA2).1
      have hB2sub := (mem_powersetCard.mp (mem_filter.mp hB2).1).1
      have hAeq : A1 = A2 := by
        have hI1 : (A1 ∪ B1) ∩ c.1.toFinset = A1 := by
          rw [union_inter_distrib_right, inter_eq_left.mpr hA1sub,
              disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hB1sub Subset.rfl), union_empty]
        have hI2 : (A2 ∪ B2) ∩ c.1.toFinset = A2 := by
          rw [union_inter_distrib_right, inter_eq_left.mpr hA2sub,
              disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hB2sub Subset.rfl), union_empty]
        rw [← hI1, ← hI2, hEq]
      exact hne ((mem_powersetCard.mp hA1).2.symm.trans ((congrArg card hAeq).trans (mem_powersetCard.mp hA2).2))
    rw [card_biUnion hdisj_k, foldl_add_nat, zero_add]
    rw [show ((List.range (min rem c.1.length + 1)).map _).sum =
        ∑ k ∈ range (min rem c.1.length + 1),
          c.1.length.choose k * dfsCount rest (rem - k)
            (min 2 (c0 + if c.2.1 then k else 0)) (if 0 < k then msk ||| c.2.2 else msk) by
      rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]]
    refine sum_congr rfl fun k _ => ?_
    let P := (c.1.toFinset.powersetCard k) ×ˢ
      (((clsUnion rest).powersetCard (rem - k)).filter
        (condState (min 2 (c0 + if c.2.1 then k else 0)) (if 0 < k then msk ||| c.2.2 else msk)))
    have hinj : Set.InjOn (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) (P : Set _) := by
      rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
      dsimp only at hEq
      obtain ⟨hA1, hB1⟩ := mem_product.mp (Finset.mem_coe.mp h1)
      obtain ⟨hA2, hB2⟩ := mem_product.mp (Finset.mem_coe.mp h2)
      have hA1sub := (mem_powersetCard.mp hA1).1
      have hB1sub := (mem_powersetCard.mp (mem_filter.mp hB1).1).1
      have hA2sub := (mem_powersetCard.mp hA2).1
      have hB2sub := (mem_powersetCard.mp (mem_filter.mp hB2).1).1
      have hAeq : A1 = A2 := by
        have hI1 : (A1 ∪ B1) ∩ c.1.toFinset = A1 := by
          rw [union_inter_distrib_right, inter_eq_left.mpr hA1sub,
              disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hB1sub Subset.rfl), union_empty]
        have hI2 : (A2 ∪ B2) ∩ c.1.toFinset = A2 := by
          rw [union_inter_distrib_right, inter_eq_left.mpr hA2sub,
              disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hB2sub Subset.rfl), union_empty]
        rw [← hI1, ← hI2, hEq]
      have hBeq : B1 = B2 := by
        have hI1 : (A1 ∪ B1) ∩ clsUnion rest = B1 := by
          rw [union_inter_distrib_right,
              disjoint_iff_inter_eq_empty.mp (hdisj.mono hA1sub Subset.rfl),
              inter_eq_left.mpr hB1sub, empty_union]
        have hI2 : (A2 ∪ B2) ∩ clsUnion rest = B2 := by
          rw [union_inter_distrib_right,
              disjoint_iff_inter_eq_empty.mp (hdisj.mono hA2sub Subset.rfl),
              inter_eq_left.mpr hB2sub, empty_union]
        rw [← hI1, ← hI2, hEq]
      exact Prod.ext hAeq hBeq
    change (P.image fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2).card = _
    rw [card_image_of_injOn hinj, card_product, card_powersetCard, hcardC]
    have hmsk_next : (if 0 < k then msk ||| c.2.2 else msk) < 32768 := by
      split_ifs
      · exact Nat.or_lt_two_pow (n := 15) hmsk hc_msk_lt
      · exact hmsk
    rw [ih hv_rest (rem - k) _ _ hmsk_next]

lemma count_le4 {k : ℕ} (hk : k < 5) :
    ((Z.powersetCard k).filter cond).card = 0 := by
  rw [← clsUnion_eq_Z]
  have hfeq : ((clsUnion clsTable).powersetCard k).filter cond =
      ((clsUnion clsTable).powersetCard k).filter (condState 0 0) :=
    filter_congr fun S _ => cond_iff_condState S
  rw [hfeq, dfsCount_correct clsTable clsValid_ok k 0 0 (by decide)]
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := dfs_vals
  interval_cases k <;> assumption

lemma count_eq5 : ((Z.powersetCard 5).filter cond).card = 2997 := by
  rw [← clsUnion_eq_Z]
  have hfeq : ((clsUnion clsTable).powersetCard 5).filter cond =
      ((clsUnion clsTable).powersetCard 5).filter (condState 0 0) :=
    filter_congr fun S _ => cond_iff_condState S
  rw [hfeq, dfsCount_correct clsTable clsValid_ok 5 0 0 (by decide)]
  exact dfs_vals.2.2.2.2.2

end OA07Frame
