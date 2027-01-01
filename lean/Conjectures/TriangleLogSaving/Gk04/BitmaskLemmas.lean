import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker

/-!
# Bitmask Soundness Lemmas for GK04 (`N = 1024`)

Connects the 121-bit GMP operations in `Checker.lean`
(`maskAll`, `testBit`, `Nat.land`, `Nat.lor`, `maskSub`, `shiftMask`, `rangeMask`,
`listToMask`, `bitsOfFast`, `popcnt121`, `ctz121`, `msb121`) to standard `Nat.testBit` and lists.
-/

namespace Gk04

private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shiftRight_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private lemma shiftLeft_one_eq_pow (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul]

lemma maskAll_eq : maskAll = 2 ^ 121 - 1 := by
  unfold maskAll
  rw [nat_sub_eq, shiftLeft_one_eq_pow]

lemma maskU_le : maskU ≤ maskAll := Nat.le_of_ble_eq_true rfl
lemma maskA_le : maskA ≤ maskAll := Nat.le_of_ble_eq_true rfl
lemma maskB_le : maskB ≤ maskAll := Nat.le_of_ble_eq_true rfl
lemma maskUA_le : maskUA ≤ maskAll := Nat.le_of_ble_eq_true rfl

lemma testBit_eq_nat (m b : Nat) : testBit m b = m.testBit b := by
  unfold testBit Nat.testBit
  rw [nat_land_eq, nat_shiftRight_eq]
  have hlt : (m >>> b) &&& 1 < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
  rw [Nat.and_comm 1 (m >>> b)]
  interval_cases ((m >>> b) &&& 1) <;> rfl

lemma le_maskAll_iff {m : Nat} : m ≤ maskAll ↔ m < 2 ^ 121 := by
  rw [maskAll_eq]
  have hpos : 0 < 2 ^ 121 := by positivity
  omega

lemma testBit_eq_false_of_gt {m k : Nat} (hm : m ≤ maskAll) (hk : 121 ≤ k) :
    m.testBit k = false := by
  apply Nat.testBit_lt_two_pow
  have hlt : m < 2 ^ 121 := le_maskAll_iff.mp hm
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk)

lemma le_maskAll_of_testBit {m : Nat} (h : ∀ k, 121 ≤ k → m.testBit k = false) :
    m ≤ maskAll := by
  rw [le_maskAll_iff]
  by_contra hge; push Not at hge
  have hex : ∃ k ≥ 121, m.testBit k = true := by
    have hq : 0 < m / 2 ^ 121 := Nat.div_pos hge (by positivity)
    have hne : m / 2 ^ 121 ≠ 0 := by omega
    obtain ⟨j, hj⟩ : ∃ j, (m / 2 ^ 121).testBit j = true := by
      by_contra hall; push Not at hall
      have hz : m / 2 ^ 121 = 0 := Nat.eq_of_testBit_eq fun i => by
        simpa using (Bool.eq_false_iff.mpr (hall i))
      exact hne hz
    refine ⟨121 + j, by omega, ?_⟩
    rw [Nat.testBit_div_two_pow] at hj
    rwa [add_comm]
  obtain ⟨k, hk, htk⟩ := hex
  rw [h k hk] at htk
  exact Bool.false_ne_true htk

lemma testBit_maskAll {k : Nat} (hk : k ≤ 120) : testBit maskAll k = true := by
  rw [testBit_eq_nat, maskAll_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

lemma nat_testBit_maskAll (k : Nat) : maskAll.testBit k = decide (k < 121) := by
  rw [maskAll_eq, Nat.testBit_two_pow_sub_one]

lemma testBit_land (a b k : Nat) :
    testBit (Nat.land a b) k = (testBit a k && testBit b k) := by
  simp only [testBit_eq_nat, nat_land_eq]
  exact Nat.testBit_and a b k

lemma testBit_lor (a b k : Nat) :
    testBit (Nat.lor a b) k = (testBit a k || testBit b k) := by
  simp only [testBit_eq_nat, nat_lor_eq]
  exact Nat.testBit_or a b k

lemma testBit_xor (a b k : Nat) :
    testBit (Nat.xor a b) k = xor (testBit a k) (testBit b k) := by
  simp only [testBit_eq_nat, nat_xor_eq]
  exact Nat.testBit_xor a b k

lemma land_le_maskAll_left {a b : Nat} (ha : a ≤ maskAll) : Nat.land a b ≤ maskAll :=
  le_maskAll_of_testBit fun k hk => by
    rw [nat_land_eq, Nat.testBit_and, testBit_eq_false_of_gt ha hk, Bool.false_and]

lemma land_le_maskAll_right {a b : Nat} (hb : b ≤ maskAll) : Nat.land a b ≤ maskAll :=
  le_maskAll_of_testBit fun k hk => by
    rw [nat_land_eq, Nat.testBit_and, testBit_eq_false_of_gt hb hk, Bool.and_false]

lemma lor_le_maskAll {a b : Nat} (ha : a ≤ maskAll) (hb : b ≤ maskAll) : Nat.lor a b ≤ maskAll :=
  le_maskAll_of_testBit fun k hk => by
    rw [nat_lor_eq, Nat.testBit_or, testBit_eq_false_of_gt ha hk, testBit_eq_false_of_gt hb hk, Bool.false_or]

lemma shiftLeft_one_le_maskAll {i : Nat} (hi : i ≤ 120) : Nat.shiftLeft 1 i ≤ maskAll := by
  rw [le_maskAll_iff, shiftLeft_one_eq_pow]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

lemma testBit_shiftLeft_one (i k : Nat) :
    testBit (Nat.shiftLeft 1 i) k = (i == k) := by
  rw [testBit_eq_nat, shiftLeft_one_eq_pow, Nat.testBit_two_pow]
  by_cases h : i = k <;> simp [h]

lemma testBit_shiftLeft_one_true {i k : Nat} :
    testBit (Nat.shiftLeft 1 i) k = true ↔ i = k := by
  rw [testBit_shiftLeft_one, beq_iff_eq]

lemma maskSub_le_maskAll {a b : Nat} (ha : a ≤ maskAll) : maskSub a b ≤ maskAll :=
  land_le_maskAll_left ha

lemma testBit_maskSub {a b k : Nat} (hk : k ≤ 120) :
    testBit (maskSub a b) k = (testBit a k && !testBit b k) := by
  unfold maskSub
  rw [testBit_land, testBit_xor, testBit_maskAll hk, Bool.true_xor]

lemma testBit_maskUA {k : Nat} (hk : k ≤ 120) :
    testBit maskUA k = (testBit maskU k && !testBit maskA k) := by
  unfold maskUA
  rw [testBit_land, testBit_xor, testBit_maskAll hk, Bool.true_xor]

lemma shiftMask_le_maskAll {m : Nat} (hm : m ≤ maskAll) (sh : Int) :
    shiftMask m sh ≤ maskAll := by
  unfold shiftMask
  dsimp only
  split_ifs with h1 h2 h3
  · exact Nat.zero_le _
  · exact land_le_maskAll_right le_rfl
  · exact Nat.zero_le _
  · apply le_maskAll_of_testBit
    intro k hk
    change (m >>> (-sh).toNat).testBit k = false
    rw [Nat.testBit_shiftRight]
    exact testBit_eq_false_of_gt hm (by omega)

lemma testBit_shiftMask_iff {m k : Nat} {sh : Int} (hm : m ≤ maskAll) (hk : k ≤ 120) :
    testBit (shiftMask m sh) k = true ↔
      ∃ j : Nat, j ≤ 120 ∧ (k : Int) = (j : Int) + sh ∧ testBit m j = true := by
  unfold shiftMask
  dsimp only
  split_ifs with h1 h2 h3
  · simp only [testBit_eq_nat, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj, hkeq, _⟩; omega
  · rw [testBit_land, testBit_maskAll hk, Bool.and_true, testBit_eq_nat, nat_shiftLeft_eq,
        Nat.testBit_shiftLeft]
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨k - sh.toNat, by omega, by omega, ?_⟩
      rw [testBit_eq_nat]; exact h.2
    · rintro ⟨j, hj, hkeq, htj⟩
      have hge : sh.toNat ≤ k := by omega
      have hjeq : k - sh.toNat = j := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hge, true_and, hjeq]
      rw [← testBit_eq_nat]; exact htj
  · simp only [testBit_eq_nat, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj, hkeq, _⟩; omega
  · rw [testBit_eq_nat, nat_shiftRight_eq, Nat.testBit_shiftRight, add_comm (-sh).toNat k]
    constructor
    · intro h
      have hle : k + (-sh).toNat ≤ 120 := by
        by_contra hgt; push Not at hgt
        have := testBit_eq_false_of_gt hm (by omega : 121 ≤ k + (-sh).toNat)
        rw [this] at h; exact Bool.false_ne_true h
      refine ⟨k + (-sh).toNat, hle, by omega, ?_⟩
      rw [testBit_eq_nat]; exact h
    · rintro ⟨j, hj, hkeq, htj⟩
      have hjeq : k + (-sh).toNat = j := by omega
      rw [hjeq, ← testBit_eq_nat]; exact htj

lemma rangeMask_le_maskAll {lo hi : Nat} (hhi : hi ≤ 120) : rangeMask lo hi ≤ maskAll := by
  unfold rangeMask
  split_ifs with hlt
  · exact Nat.zero_le _
  · rw [le_maskAll_iff, nat_shiftLeft_eq, Nat.shiftLeft_eq, nat_sub_eq, shiftLeft_one_eq_pow]
    have h1 : (2 ^ (hi - lo + 1) - 1) * 2 ^ lo < 2 ^ (hi - lo + 1) * 2 ^ lo :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by omega)) (by positivity)
    have h2 : 2 ^ (hi - lo + 1) * 2 ^ lo = 2 ^ (hi + 1) := by
      rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ (hi + 1) ≤ 2 ^ 121 := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma testBit_rangeMask_iff {lo hi k : Nat} :
    testBit (rangeMask lo hi) k = true ↔ lo ≤ k ∧ k ≤ hi := by
  unfold rangeMask
  split_ifs with hlt
  · simp only [testBit_eq_nat, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega
  · rw [testBit_eq_nat, nat_shiftLeft_eq, Nat.testBit_shiftLeft, nat_sub_eq, shiftLeft_one_eq_pow,
        Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

lemma listToMask_le_maskAll {bs : List Nat} (hbs : ∀ b ∈ bs, b ≤ 120) :
    listToMask bs ≤ maskAll := by
  induction bs with
  | nil => simp [listToMask]
  | cons b bs ih =>
    unfold listToMask
    exact lor_le_maskAll (shiftLeft_one_le_maskAll (hbs b (List.mem_cons_self ..)))
      (ih fun x hx => hbs x (List.mem_cons_of_mem _ hx))

lemma testBit_listToMask_iff {bs : List Nat} (k : Nat) :
    testBit (listToMask bs) k = true ↔ k ∈ bs := by
  induction bs with
  | nil => simp [listToMask, testBit_eq_nat]
  | cons b bs ih =>
    unfold listToMask
    rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true, ih, List.mem_cons, eq_comm]

lemma mem_bitsOfTree_iff {d m lo k : Nat} (hm : m < 2 ^ (2 ^ d)) :
    k ∈ bitsOfTree d m lo ↔ lo ≤ k ∧ k < lo + 2 ^ d ∧ m.testBit (k - lo) = true := by
  induction d generalizing m lo with
  | zero =>
    unfold bitsOfTree
    have hlt : m < 2 := by simpa using hm
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : m = 1 := by omega
      subst hm1
      have h1 : (Nat.land 1 1 == 1) = true := rfl
      simp only [h1, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; refine ⟨le_rfl, by omega, by simp⟩
      · rintro ⟨h1', h2', _⟩; omega
  | succ d ih =>
    unfold bitsOfTree
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [beq_iff_eq, hm0, ↓reduceIte]
      have hhalf : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq_pow d
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have hpow2 : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by
        rw [hpow, pow_add]
      set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)
      set mHi := Nat.shiftRight m (Nat.shiftLeft 1 d)
      have hmLo_lt : mLo < 2 ^ (2 ^ d) := by
        have : mLo = m % 2 ^ (2 ^ d) := by
          change m &&& (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1) = m % 2 ^ (2 ^ d)
          rw [nat_sub_eq, hhalf, shiftLeft_one_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
        rw [this]; exact Nat.mod_lt _ (by positivity)
      have hmHi_lt : mHi < 2 ^ (2 ^ d) := by
        have : mHi = m / 2 ^ (2 ^ d) := by
          change m >>> (Nat.shiftLeft 1 d) = m / 2 ^ (2 ^ d)
          rw [hhalf, Nat.shiftRight_eq_div_pow]
        rw [this, Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]
        exact hm
      have hbitLo : ∀ i, i < 2 ^ d → mLo.testBit i = m.testBit i := fun i hi => by
        change (m &&& (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)).testBit i = m.testBit i
        rw [Nat.testBit_and, nat_sub_eq, hhalf, shiftLeft_one_eq_pow, Nat.testBit_two_pow_sub_one]
        simp [hi]
      have hbitHi : ∀ i, mHi.testBit i = m.testBit (i + 2 ^ d) := fun i => by
        change (m >>> (Nat.shiftLeft 1 d)).testBit i = m.testBit (i + 2 ^ d)
        rw [hhalf, Nat.testBit_shiftRight, add_comm]
      have hiff_both : k ∈ bitsOfTree d mLo lo ++ bitsOfTree d mHi (lo + 2 ^ d) ↔
          lo ≤ k ∧ k < lo + 2 ^ (d + 1) ∧ m.testBit (k - lo) = true := by
        rw [List.mem_append, ih hmLo_lt, ih hmHi_lt]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · refine ⟨h1, by omega, ?_⟩
            rwa [hbitLo (k - lo) (by omega)] at h3
          · refine ⟨by omega, by omega, ?_⟩
            rw [hbitHi] at h3
            have heq : k - (lo + 2 ^ d) + 2 ^ d = k - lo := by omega
            rwa [heq] at h3
        · rintro ⟨h1, h2, h3⟩
          by_cases hlt : k < lo + 2 ^ d
          · left; refine ⟨h1, hlt, ?_⟩
            rwa [hbitLo (k - lo) (by omega)]
          · right; refine ⟨by omega, by omega, ?_⟩
            rw [hbitHi]
            have heq : k - (lo + 2 ^ d) + 2 ^ d = k - lo := by omega
            rwa [heq]
      have hlo_zero : mLo = 0 → bitsOfTree d mLo lo = [] := fun h => by
        rw [h]; cases d <;> simp [bitsOfTree]
      have hhi_zero : mHi = 0 → bitsOfTree d mHi (lo + 2 ^ d) = [] := fun h => by
        rw [h]; cases d <;> simp [bitsOfTree]
      by_cases hL0 : mLo = 0
      · simp only [hL0, ↓reduceIte, hhalf]
        rw [← hiff_both, hlo_zero hL0, List.nil_append]
      · by_cases hH0 : mHi = 0
        · simp only [hL0, hH0, ↓reduceIte]
          rw [← hiff_both, hhi_zero hH0, List.append_nil]
        · simp only [hL0, hH0, ↓reduceIte, hhalf]
          exact hiff_both

lemma nodup_bitsOfTree {d m lo : Nat} (hm : m < 2 ^ (2 ^ d)) :
    (bitsOfTree d m lo).Nodup := by
  induction d generalizing m lo with
  | zero =>
    unfold bitsOfTree
    split_ifs <;> simp
  | succ d ih =>
    unfold bitsOfTree
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [beq_iff_eq, hm0, ↓reduceIte]
      have hhalf : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq_pow d
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have hpow2 : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by rw [hpow, pow_add]
      set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)
      set mHi := Nat.shiftRight m (Nat.shiftLeft 1 d)
      have hmLo_lt : mLo < 2 ^ (2 ^ d) := by
        have : mLo = m % 2 ^ (2 ^ d) := by
          change m &&& (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1) = m % 2 ^ (2 ^ d)
          rw [nat_sub_eq, hhalf, shiftLeft_one_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
        rw [this]; exact Nat.mod_lt _ (by positivity)
      have hmHi_lt : mHi < 2 ^ (2 ^ d) := by
        have : mHi = m / 2 ^ (2 ^ d) := by
          change m >>> (Nat.shiftLeft 1 d) = m / 2 ^ (2 ^ d)
          rw [hhalf, Nat.shiftRight_eq_div_pow]
        rw [this, Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]
        exact hm
      split_ifs
      · exact ih hmHi_lt
      · exact ih hmLo_lt
      · rw [List.nodup_append]
        refine ⟨ih hmLo_lt, ih hmHi_lt, fun a ha b hb hab => ?_⟩
        subst hab
        have h1 := (mem_bitsOfTree_iff hmLo_lt).mp ha
        have h2 := (mem_bitsOfTree_iff hmHi_lt).mp hb
        rw [hhalf] at h2
        omega

lemma mem_bitsOfFast_iff {m : Nat} (hm : m ≤ maskAll) {k : Nat} :
    k ∈ bitsOfFast m ↔ k ≤ 120 ∧ testBit m k = true := by
  unfold bitsOfFast
  have hlt : m < 2 ^ (2 ^ 7) := lt_of_lt_of_le (le_maskAll_iff.mp hm)
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [mem_bitsOfTree_iff hlt]
  simp only [Nat.zero_le, true_and, Nat.sub_zero, Nat.zero_add, testBit_eq_nat]
  constructor
  · rintro ⟨_, ht⟩
    have hle : k ≤ 120 := by
      by_contra hgt; push Not at hgt
      rw [testBit_eq_false_of_gt hm (by omega)] at ht
      exact Bool.false_ne_true ht
    exact ⟨hle, ht⟩
  · rintro ⟨hle, ht⟩
    exact ⟨by omega, ht⟩

lemma nodup_bitsOfFast {m : Nat} (hm : m ≤ maskAll) : (bitsOfFast m).Nodup := by
  unfold bitsOfFast
  exact nodup_bitsOfTree (lt_of_lt_of_le (le_maskAll_iff.mp hm)
    (Nat.pow_le_pow_right (by omega) (by decide)))

lemma popcntTree_eq_length_bitsOfTree (d m lo : Nat) :
    popcntTree d m = (bitsOfTree d m lo).length := by
  induction d generalizing m lo with
  | zero =>
    unfold popcntTree bitsOfTree
    have hlt : Nat.land m 1 < 2 := by
      rw [nat_land_eq, Nat.and_one_is_mod]; exact Nat.mod_lt m (by omega)
    interval_cases h : Nat.land m 1 <;> simp
  | succ d ih =>
    unfold popcntTree bitsOfTree
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [beq_iff_eq, hm0, ↓reduceIte]
      set half := Nat.shiftLeft 1 d
      set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 half) 1)
      set mHi := Nat.shiftRight m half
      have hlo0 : popcntTree d 0 = 0 := by cases d <;> simp [popcntTree]
      by_cases hL : mLo = 0
      · simp only [hL, ↓reduceIte, hlo0, zero_add]
        exact ih mHi (lo + half)
      · by_cases hH : mHi = 0
        · simp only [hL, hH, ↓reduceIte, hlo0, add_zero]
          exact ih mLo lo
        · simp only [hL, hH, ↓reduceIte, List.length_append]
          rw [ih mLo lo, ih mHi (lo + half)]

lemma popcnt121_eq_length_bitsOfFast (m : Nat) :
    popcnt121 m = (bitsOfFast m).length :=
  popcntTree_eq_length_bitsOfTree 7 m 0

lemma ctzTree_spec {d m : Nat} (lo : Nat) (hm0 : m ≠ 0) (hm : m < 2 ^ (2 ^ d)) :
    lo ≤ ctzTree d m lo ∧ ctzTree d m lo < lo + 2 ^ d ∧
    m.testBit (ctzTree d m lo - lo) = true ∧
    ∀ k, k < ctzTree d m lo - lo → m.testBit k = false := by
  induction d generalizing m lo with
  | zero =>
    unfold ctzTree
    have hm1 : m = 1 := by simp at hm; omega
    subst hm1
    refine ⟨le_rfl, by omega, by simp, fun k hk => by omega⟩
  | succ d ih =>
    unfold ctzTree
    dsimp only
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq_pow d
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hpow2 : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by rw [hpow, pow_add]
    set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)
    set mHi := Nat.shiftRight m (Nat.shiftLeft 1 d)
    have hmLo_eq : mLo = m % 2 ^ (2 ^ d) := by
      change m &&& (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1) = m % 2 ^ (2 ^ d)
      rw [nat_sub_eq, hhalf, shiftLeft_one_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
    have hmHi_eq : mHi = m / 2 ^ (2 ^ d) := by
      change m >>> (Nat.shiftLeft 1 d) = m / 2 ^ (2 ^ d)
      rw [hhalf, Nat.shiftRight_eq_div_pow]
    have hmLo_lt : mLo < 2 ^ (2 ^ d) := by rw [hmLo_eq]; exact Nat.mod_lt _ (by positivity)
    have hmHi_lt : mHi < 2 ^ (2 ^ d) := by
      rw [hmHi_eq, Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hm
    have hbitLo : ∀ i, i < 2 ^ d → mLo.testBit i = m.testBit i := fun i hi => by
      rw [hmLo_eq, Nat.testBit_mod_two_pow]; simp [hi]
    have hbitHi : ∀ i, mHi.testBit i = m.testBit (i + 2 ^ d) := fun i => by
      rw [hmHi_eq, Nat.testBit_div_two_pow, add_comm]
    by_cases hL : mLo = 0
    · have hcond : (mLo != 0) = false := by simp [hL]
      have hite : (if (mLo != 0) = true then ctzTree d mLo lo else ctzTree d mHi (lo + Nat.shiftLeft 1 d)) =
          ctzTree d mHi (lo + 2 ^ d) := by rw [hcond, hhalf]; rfl
      rw [hite]
      have hHne : mHi ≠ 0 := by
        intro hH0
        have hdiv := Nat.div_add_mod m (2 ^ (2 ^ d))
        rw [← hmHi_eq, ← hmLo_eq, hH0, hL] at hdiv
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (lo + 2 ^ d) hHne hmHi_lt
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hbitHi] at h3
        have heq : ctzTree d mHi (lo + 2 ^ d) - (lo + 2 ^ d) + 2 ^ d =
            ctzTree d mHi (lo + 2 ^ d) - lo := by omega
        rwa [heq] at h3
      · intro k hk
        by_cases hklt : k < 2 ^ d
        · rw [← hbitLo k hklt, hL, Nat.zero_testBit]
        · have hsub := h4 (k - 2 ^ d) (by omega)
          rw [hbitHi] at hsub
          have heq : k - 2 ^ d + 2 ^ d = k := by omega
          rwa [heq] at hsub
    · have hcond : (mLo != 0) = true := by simp [hL]
      have hite : (if (mLo != 0) = true then ctzTree d mLo lo else ctzTree d mHi (lo + Nat.shiftLeft 1 d)) =
          ctzTree d mLo lo := by rw [hcond]; rfl
      rw [hite]
      obtain ⟨h1, h2, h3, h4⟩ := ih lo hL hmLo_lt
      refine ⟨h1, by omega, ?_, ?_⟩
      · rwa [hbitLo _ (by omega)] at h3
      · intro k hk
        rw [← hbitLo k (by omega)]
        exact h4 k hk

lemma ctz121_spec {m : Nat} (hm0 : m ≠ 0) (hm : m ≤ maskAll) :
    ctz121 m ≤ 120 ∧ testBit m (ctz121 m) = true ∧ ∀ k < ctz121 m, testBit m k = false := by
  unfold ctz121
  have hlt : m < 2 ^ (2 ^ 7) := lt_of_lt_of_le (le_maskAll_iff.mp hm)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨_, _, ht, hmin⟩ := ctzTree_spec 0 hm0 hlt
  have ht' : m.testBit (ctzTree 7 m 0) = true := by simpa using ht
  have hmin' : ∀ k < ctzTree 7 m 0, m.testBit k = false := fun k hk => hmin k (by omega)
  have hle : ctzTree 7 m 0 ≤ 120 := by
    by_contra hgt; push Not at hgt
    rw [testBit_eq_false_of_gt hm (by omega)] at ht'
    exact Bool.false_ne_true ht'
  refine ⟨hle, ?_, fun k hk => ?_⟩
  · rw [testBit_eq_nat]; exact ht'
  · rw [testBit_eq_nat]; exact hmin' k hk

lemma msbTree_spec {d m : Nat} (lo : Nat) (hm0 : m ≠ 0) (hm : m < 2 ^ (2 ^ d)) :
    lo ≤ msbTree d m lo ∧ msbTree d m lo < lo + 2 ^ d ∧
    m.testBit (msbTree d m lo - lo) = true ∧
    ∀ k, msbTree d m lo - lo < k → m.testBit k = false := by
  induction d generalizing m lo with
  | zero =>
    unfold msbTree
    have hm1 : m = 1 := by simp at hm; omega
    subst hm1
    refine ⟨le_rfl, by omega, by simp, fun k hk => ?_⟩
    apply Nat.testBit_lt_two_pow
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  | succ d ih =>
    unfold msbTree
    dsimp only
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq_pow d
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hpow2 : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by rw [hpow, pow_add]
    set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)
    set mHi := Nat.shiftRight m (Nat.shiftLeft 1 d)
    have hmLo_eq : mLo = m % 2 ^ (2 ^ d) := by
      change m &&& (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1) = m % 2 ^ (2 ^ d)
      rw [nat_sub_eq, hhalf, shiftLeft_one_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
    have hmHi_eq : mHi = m / 2 ^ (2 ^ d) := by
      change m >>> (Nat.shiftLeft 1 d) = m / 2 ^ (2 ^ d)
      rw [hhalf, Nat.shiftRight_eq_div_pow]
    have hmLo_lt : mLo < 2 ^ (2 ^ d) := by rw [hmLo_eq]; exact Nat.mod_lt _ (by positivity)
    have hmHi_lt : mHi < 2 ^ (2 ^ d) := by
      rw [hmHi_eq, Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hm
    have hbitLo : ∀ i, i < 2 ^ d → mLo.testBit i = m.testBit i := fun i hi => by
      rw [hmLo_eq, Nat.testBit_mod_two_pow]; simp [hi]
    have hbitHi : ∀ i, mHi.testBit i = m.testBit (i + 2 ^ d) := fun i => by
      rw [hmHi_eq, Nat.testBit_div_two_pow, add_comm]
    by_cases hH : mHi = 0
    · have hcond : (mHi != 0) = false := by simp [hH]
      have hite : (if (mHi != 0) = true then msbTree d mHi (lo + Nat.shiftLeft 1 d) else msbTree d mLo lo) =
          msbTree d mLo lo := by rw [hcond]; rfl
      rw [hite]
      have hLne : mLo ≠ 0 := by
        intro hL0
        have hdiv := Nat.div_add_mod m (2 ^ (2 ^ d))
        rw [← hmHi_eq, ← hmLo_eq, hH, hL0] at hdiv
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih lo hLne hmLo_lt
      refine ⟨h1, by omega, ?_, ?_⟩
      · rwa [hbitLo _ (by omega)] at h3
      · intro k hk
        by_cases hklt : k < 2 ^ d
        · rw [← hbitLo k hklt]; exact h4 k hk
        · have hsub := hbitHi (k - 2 ^ d)
          rw [hH, Nat.zero_testBit] at hsub
          have heq : k - 2 ^ d + 2 ^ d = k := by omega
          rw [heq] at hsub
          exact hsub.symm
    · have hcond : (mHi != 0) = true := by simp [hH]
      have hite : (if (mHi != 0) = true then msbTree d mHi (lo + Nat.shiftLeft 1 d) else msbTree d mLo lo) =
          msbTree d mHi (lo + 2 ^ d) := by rw [hcond, hhalf]; rfl
      rw [hite]
      obtain ⟨h1, h2, h3, h4⟩ := ih (lo + 2 ^ d) hH hmHi_lt
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hbitHi] at h3
        have heq : msbTree d mHi (lo + 2 ^ d) - (lo + 2 ^ d) + 2 ^ d =
            msbTree d mHi (lo + 2 ^ d) - lo := by omega
        rwa [heq] at h3
      · intro k hk
        have hsub := h4 (k - 2 ^ d) (by omega)
        rw [hbitHi] at hsub
        have heq : k - 2 ^ d + 2 ^ d = k := by omega
        rwa [heq] at hsub

lemma msb121_spec {m : Nat} (hm0 : m ≠ 0) (hm : m ≤ maskAll) :
    msb121 m ≤ 120 ∧ testBit m (msb121 m) = true ∧ ∀ k, msb121 m < k → testBit m k = false := by
  unfold msb121
  have hlt : m < 2 ^ (2 ^ 7) := lt_of_lt_of_le (le_maskAll_iff.mp hm)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨_, _, ht, hmax⟩ := msbTree_spec 0 hm0 hlt
  have ht' : m.testBit (msbTree 7 m 0) = true := by simpa using ht
  have hmax' : ∀ k, msbTree 7 m 0 < k → m.testBit k = false := fun k hk => hmax k (by omega)
  have hle : msbTree 7 m 0 ≤ 120 := by
    by_contra hgt; push Not at hgt
    rw [testBit_eq_false_of_gt hm (by omega)] at ht'
    exact Bool.false_ne_true ht'
  refine ⟨hle, ?_, fun k hk => ?_⟩
  · rw [testBit_eq_nat]; exact ht'
  · rw [testBit_eq_nat]; exact hmax' k hk

lemma land_eq_zero_iff {a b : Nat} (ha : a ≤ maskAll) (_hb : b ≤ maskAll) :
    (Nat.land a b == 0) = true ↔ ∀ k ≤ 120, ¬ (testBit a k = true ∧ testBit b k = true) := by
  rw [beq_iff_eq]
  constructor
  · intro h k _ ⟨h1, h2⟩
    have h3 : testBit (Nat.land a b) k = true := by rw [testBit_land, h1, h2]; rfl
    rw [h, testBit_eq_nat, Nat.zero_testBit] at h3
    exact Bool.false_ne_true h3
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, ← testBit_eq_nat, testBit_land]
    by_cases hk : k ≤ 120
    · cases h1 : testBit a k <;> cases h2 : testBit b k <;> simp
      exact absurd ⟨h1, h2⟩ (h k hk)
    · rw [testBit_eq_nat, testBit_eq_false_of_gt ha (by omega), Bool.false_and]

lemma land_ne_zero_iff {a b : Nat} (ha : a ≤ maskAll) (hb : b ≤ maskAll) :
    (Nat.land a b != 0) = true ↔ ∃ k ≤ 120, testBit a k = true ∧ testBit b k = true := by
  have h1 : (Nat.land a b != 0) = true ↔ ¬ ((Nat.land a b == 0) = true) := by simp [bne]
  rw [h1, land_eq_zero_iff ha hb]
  push Not
  rfl

lemma maskSub_eq_zero_iff {a b : Nat} (ha : a ≤ maskAll) :
    (maskSub a b == 0) = true ↔ ∀ k ≤ 120, testBit a k = true → testBit b k = true := by
  rw [beq_iff_eq]
  constructor
  · intro h k hk h1
    by_contra h2
    have h2f : testBit b k = false := Bool.eq_false_iff.mpr h2
    have h3 : testBit (maskSub a b) k = true := by rw [testBit_maskSub hk, h1, h2f]; rfl
    rw [h, testBit_eq_nat, Nat.zero_testBit] at h3
    exact Bool.false_ne_true h3
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, ← testBit_eq_nat]
    by_cases hk : k ≤ 120
    · rw [testBit_maskSub hk]
      cases h1 : testBit a k
      · simp
      · simp [h k hk h1]
    · unfold maskSub
      rw [testBit_land, testBit_eq_nat, testBit_eq_false_of_gt ha (by omega), Bool.false_and]

lemma singleton_mask_unique {m : Nat} (hm : m ≤ maskAll) (hne : m ≠ 0)
    (hpow : Nat.land m (m - 1) = 0) :
    ∃ q ≤ 120, m = Nat.shiftLeft 1 q := by
  obtain ⟨hq_le, hq, hq_min⟩ := ctz121_spec hne hm
  set q := ctz121 m
  have hq_nat : m.testBit q = true := by rwa [← testBit_eq_nat]
  have hdiv : m % 2 ^ q = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases hi : i < q
    · have := hq_min i hi; rw [testBit_eq_nat] at this; simp [hi, this]
    · simp [hi]
  have hgt_false : ∀ i > q, m.testBit i = false := by
    intro i hi
    have hm1_bit : (m - 1).testBit i = m.testBit i := by
      have hdvd : 2 ^ q ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      obtain ⟨r, hr⟩ := hdvd
      have hr_pos : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · simp at hr; exact absurd hr hne
        · exact hpos
      have hr_odd : r % 2 = 1 := by
        have := hq_nat
        rw [hr, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_cancel_left _ (by positivity)] at this
        simp only [decide_eq_true_eq] at this
        exact this
      have hm1 : m - 1 = 2 ^ q * (r - 1) + (2 ^ q - 1) := by
        have hp : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by omega)
        rw [hr]
        have : 2 ^ q * r = 2 ^ q * (r - 1) + 2 ^ q := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hr_pos]
        omega
      have hdiv_eq : (m - 1) / 2 ^ i = m / 2 ^ i := by
        have hiq : i = (q + 1) + (i - (q + 1)) := by omega
        rw [hiq, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        have h1 : m / 2 ^ (q + 1) = r / 2 := by
          rw [hr, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)]
        have h2 : (m - 1) / 2 ^ (q + 1) = (r - 1) / 2 := by
          rw [hm1, pow_succ, ← Nat.div_div_eq_div_mul]
          have hlt2 : 2 ^ q - 1 < 2 ^ q := Nat.sub_lt (by positivity) (by omega)
          have heq1 : (2 ^ q * (r - 1) + (2 ^ q - 1)) / 2 ^ q = r - 1 := by
            rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt2, add_zero]
          rw [heq1]
        rw [h1, h2]; omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
    have h0 := congrArg (fun n => n.testBit i) hpow
    change (m &&& (m - 1)).testBit i = (0 : Nat).testBit i at h0
    rw [Nat.testBit_and, hm1_bit, Nat.zero_testBit, Bool.and_self] at h0
    exact h0
  refine ⟨q, hq_le, Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [shiftLeft_one_eq_pow, Nat.testBit_two_pow]
  by_cases hi : i = q
  · subst hi; simp [hq_nat]
  · by_cases hlt : i < q
    · have := hq_min i hlt; rw [testBit_eq_nat] at this; simp [this, Ne.symm hi]
    · simp [hgt_false i (by omega), Ne.symm hi]

end Gk04
