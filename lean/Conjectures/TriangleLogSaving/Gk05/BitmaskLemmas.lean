import Mathlib
import Conjectures.TriangleLogSaving.Gk05.CertChecker

/-!
# Bitmask Soundness Lemmas for GK05 (`N = 1024`)

Connects the 121-bit GMP operations in `Checker.lean` / `CertChecker.lean`
(`maskAll`, `testBit`, `Nat.land`, `Nat.lor`, `maskSub`, `shiftMask`, `rangeMask`,
`listToMask`, `bitsOfFast`, `hUAList`) to standard `Nat.testBit` and set membership.
-/

namespace Gk05

private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_shiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shiftRight_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private lemma shiftLeft_one_eq_pow (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul]

private lemma nat_add_eq_or_of_and_zero {a b : Nat} (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have ha2 : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hand2 : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit (k + 1)) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hk
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hk
      have hih := ih (a / 2) ha2 hand2
      have hbit0 : a % 2 + b % 2 = (a ||| b) % 2 := by
        have h0 := congrArg (fun n => n.testBit 0) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
        have hor0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hor0
        have ha_lt : a % 2 < 2 := Nat.mod_lt a (by omega)
        have hb_lt : b % 2 < 2 := Nat.mod_lt b (by omega)
        have hor_lt : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases h1 : (a % 2) <;> interval_cases h2 : (b % 2) <;> interval_cases h3 : ((a ||| b) % 2) <;> simp_all
      have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_or]
      omega

lemma maskAll_eq : maskAll = 2 ^ 121 - 1 := by
  unfold maskAll
  rw [nat_sub_eq, shiftLeft_one_eq_pow]

lemma maskU_le : maskU ≤ maskAll := Nat.le_of_ble_eq_true rfl
lemma maskA_le : maskA ≤ maskAll := Nat.le_of_ble_eq_true rfl
lemma maskUA_le : maskUA ≤ maskAll := Nat.le_of_ble_eq_true rfl
lemma hUAList_eq : hUAList = bitsOfFast maskUA := rfl

lemma testBit_eq_nat (m b : Nat) : testBit m b = m.testBit b := by
  unfold testBit Nat.testBit
  rw [nat_land_eq, nat_shiftRight_eq, Nat.and_comm 1 (m >>> b)]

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

lemma maskAll_sub_eq_xor {b : Nat} (hb : b ≤ maskAll) : maskAll - b = b ^^^ maskAll := by
  have hadd : b + (b ^^^ maskAll) = maskAll := by
    have hdisj : b &&& (b ^^^ maskAll) = 0 := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, nat_testBit_maskAll]
      by_cases hk : k < 121
      · simp [hk]
      · have hbf : b.testBit k = false := testBit_eq_false_of_gt hb (by omega)
        simp [hk, hbf]
    have hor : b ||| (b ^^^ maskAll) = maskAll := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.testBit_or, Nat.testBit_xor, nat_testBit_maskAll]
      by_cases hk : k < 121
      · cases b.testBit k <;> simp [hk]
      · have hbf : b.testBit k = false := testBit_eq_false_of_gt hb (by omega)
        simp [hk, hbf]
    rw [nat_add_eq_or_of_and_zero hdisj, hor]
  omega

lemma testBit_maskSub {a b k : Nat} (hb : b ≤ maskAll) (hk : k ≤ 120) :
    testBit (maskSub a b) k = (testBit a k && !testBit b k) := by
  unfold maskSub
  rw [testBit_land, nat_sub_eq, testBit_eq_nat, testBit_eq_nat, testBit_eq_nat,
      maskAll_sub_eq_xor hb, Nat.testBit_xor, nat_testBit_maskAll]
  have hlt : k < 121 := by omega
  simp [hlt]

lemma shiftMask_le_maskAll {m : Nat} (hm : m ≤ maskAll) (sh : Int) :
    shiftMask m sh ≤ maskAll := by
  cases sh with
  | ofNat n => exact land_le_maskAll_right le_rfl
  | negSucc n =>
    apply le_maskAll_of_testBit
    intro k hk
    change (m >>> (n + 1)).testBit k = false
    rw [Nat.testBit_shiftRight]
    exact testBit_eq_false_of_gt hm (by omega)

lemma testBit_shiftMask_iff {m k : Nat} {sh : Int} (hm : m ≤ maskAll) (hk : k ≤ 120) :
    testBit (shiftMask m sh) k = true ↔
      ∃ j : Nat, j ≤ 120 ∧ (k : Int) = (j : Int) + sh ∧ testBit m j = true := by
  cases sh with
  | ofNat n =>
    change testBit (Nat.land (Nat.shiftLeft m n) maskAll) k = true ↔ _
    rw [testBit_land, testBit_maskAll hk, Bool.and_true, testBit_eq_nat, nat_shiftLeft_eq, Nat.testBit_shiftLeft]
    have hof : Int.ofNat n = (n : Int) := rfl
    rw [hof]
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨k - n, by omega, by omega, ?_⟩
      rw [testBit_eq_nat]; exact h.2
    · rintro ⟨j, hj, hkeq, htj⟩
      have hge : n ≤ k := by omega
      have hj_eq : k - n = j := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hge, true_and, hj_eq]
      rw [← testBit_eq_nat]; exact htj
  | negSucc n =>
    change testBit (Nat.shiftRight m (n + 1)) k = true ↔ _
    rw [testBit_eq_nat, nat_shiftRight_eq, Nat.testBit_shiftRight, add_comm (n + 1) k]
    constructor
    · intro h
      have hle : k + (n + 1) ≤ 120 := by
        by_contra hgt; push Not at hgt
        have := testBit_eq_false_of_gt hm (by omega : 121 ≤ k + (n + 1))
        rw [this] at h; exact Bool.false_ne_true h
      refine ⟨k + (n + 1), hle, by omega, ?_⟩
      rw [testBit_eq_nat]; exact h
    · rintro ⟨j, hj, hkeq, htj⟩
      have hj_eq : k + (n + 1) = j := by omega
      rw [hj_eq, ← testBit_eq_nat]; exact htj

lemma rangeMask_le_maskAll {lo hi : Nat} (hhi : hi ≤ 120) : rangeMask lo hi ≤ maskAll := by
  unfold rangeMask
  rw [le_maskAll_iff, nat_sub_eq, shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]
  have h3 : 2 ^ (hi + 1) ≤ 2 ^ 121 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 0 < 2 ^ lo := by positivity
  omega

lemma testBit_rangeMask_iff {lo hi k : Nat} (hlo : lo ≤ hi) (_hk : k ≤ 120) :
    testBit (rangeMask lo hi) k = true ↔ lo ≤ k ∧ k ≤ hi := by
  unfold rangeMask
  rw [testBit_eq_nat, nat_sub_eq, shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]
  have hle : 2 ^ lo ≤ 2 ^ (hi + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : 2 ^ (hi + 1) - 2 ^ lo = (2 ^ (hi + 1) - 1) - (2 ^ lo - 1) := by
    have p1 : 1 ≤ 2 ^ lo := Nat.one_le_pow _ _ (by omega)
    have p2 : 1 ≤ 2 ^ (hi + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [hsub]
  have hxor : (2 ^ (hi + 1) - 1) - (2 ^ lo - 1) = (2 ^ (hi + 1) - 1) ^^^ (2 ^ lo - 1) := by
    have hdisj : (2 ^ lo - 1) &&& ((2 ^ (hi + 1) - 1) ^^^ (2 ^ lo - 1)) = 0 :=
      Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
            Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
        by_cases h1 : i < lo
        · have h2 : i < hi + 1 := by omega
          simp [h1, h2]
        · simp [h1]
    have hor : (2 ^ lo - 1) ||| ((2 ^ (hi + 1) - 1) ^^^ (2 ^ lo - 1)) = 2 ^ (hi + 1) - 1 :=
      Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_or, Nat.testBit_xor,
            Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
        by_cases h1 : i < lo
        · have h2 : i < hi + 1 := by omega
          simp [h1, h2]
        · by_cases h2 : i < hi + 1 <;> simp [h1, h2]
    have hadd := nat_add_eq_or_of_and_zero hdisj
    rw [hor] at hadd
    omega
  rw [hxor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hge : lo ≤ k
  · by_cases hle' : k ≤ hi
    · have ha : k < hi + 1 := by omega
      have hb : ¬ (k < lo) := by omega
      simp [ha, hb, hge, hle']
    · have ha : ¬ (k < hi + 1) := by omega
      have hb : ¬ (k < lo) := by omega
      simp [ha, hb, hle']
  · have ha : k < hi + 1 := by omega
    have hb : k < lo := by omega
    simp [ha, hb, hge]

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
      have hne : ((1 : Nat) == 0) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; refine ⟨le_rfl, by omega, by simp⟩
      · rintro ⟨h1, h2, _⟩; omega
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
  have h1 : (Nat.land a b != 0) = true ↔ ¬ ((Nat.land a b == 0) = true) := by
    simp [bne]
  rw [h1, land_eq_zero_iff ha hb]
  push Not
  rfl

lemma maskSub_eq_zero_iff {a b : Nat} (ha : a ≤ maskAll) (hb : b ≤ maskAll) :
    (maskSub a b == 0) = true ↔ ∀ k ≤ 120, testBit a k = true → testBit b k = true := by
  unfold maskSub
  rw [beq_iff_eq]
  constructor
  · intro h k hk h1
    by_contra h2
    have h2f : testBit b k = false := Bool.eq_false_iff.mpr h2
    have h3 : testBit (maskSub a b) k = true := by rw [testBit_maskSub hb hk, h1, h2f]; rfl
    unfold maskSub at h3
    rw [h, testBit_eq_nat, Nat.zero_testBit] at h3
    exact Bool.false_ne_true h3
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    change (maskSub a b).testBit k = false
    rw [← testBit_eq_nat]
    by_cases hk : k ≤ 120
    · rw [testBit_maskSub hb hk]
      cases h1 : testBit a k
      · simp
      · simp [h k hk h1]
    · unfold maskSub
      rw [testBit_land, testBit_eq_nat, testBit_eq_false_of_gt ha (by omega), Bool.false_and]

lemma singleton_mask_unique {m : Nat} (hm : m ≤ maskAll) (hne : m ≠ 0)
    (hpow : Nat.land m (m - 1) = 0) :
    ∃ q ≤ 120, m = Nat.shiftLeft 1 q := by
  have hex : ∃ k, m.testBit k = true := by
    by_contra hall; push Not at hall
    exact hne (Nat.eq_of_testBit_eq fun i => by simpa using Bool.eq_false_iff.mpr (hall i))
  classical
  let q := Nat.find hex
  have hq : m.testBit q = true := Nat.find_spec hex
  have hq_min : ∀ i < q, m.testBit i = false := fun i hi =>
    Bool.eq_false_iff.mpr (Nat.find_min hex hi)
  have hq_le : q ≤ 120 := by
    by_contra hgt; push Not at hgt
    rw [testBit_eq_false_of_gt hm (by omega)] at hq
    exact Bool.false_ne_true hq
  have hdiv : m % 2 ^ q = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases hi : i < q
    · simp [hi, hq_min i hi]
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
        have := hq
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
  · subst hi; simp [hq]
  · by_cases hlt : i < q
    · simp [hq_min i hlt, Ne.symm hi]
    · simp [hgt_false i (by omega), Ne.symm hi]

end Gk05
