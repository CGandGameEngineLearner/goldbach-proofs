import Mathlib
import Conjectures.TriangleLogSaving.Gz01.Checker

namespace Gz01

def maskSet (m : Nat) : Finset ℕ :=
  (Finset.range 128).filter (fun k => m.testBit k = true)

lemma mem_maskSet (m k : Nat) : k ∈ maskSet m ↔ k < 128 ∧ m.testBit k = true := by
  simp only [maskSet, Finset.mem_filter, Finset.mem_range]

lemma testBit_land' (a b k : Nat) : (Nat.land a b).testBit k = (a.testBit k && b.testBit k) :=
  Nat.testBit_and a b k

lemma testBit_lor' (a b k : Nat) : (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) :=
  Nat.testBit_or a b k

lemma testBit_xor' (a b k : Nat) : (Nat.xor a b).testBit k = xor (a.testBit k) (b.testBit k) :=
  Nat.testBit_xor a b k

lemma testBit_shiftLeft' (a n k : Nat) :
    (Nat.shiftLeft a n).testBit k = (decide (n ≤ k) && a.testBit (k - n)) := by
  change (a <<< n).testBit k = _
  rw [Nat.testBit_shiftLeft]

lemma testBit_shiftRight' (a n k : Nat) :
    (Nat.shiftRight a n).testBit k = a.testBit (n + k) := by
  change (a >>> n).testBit k = _
  rw [Nat.testBit_shiftRight]

lemma testBit_zero_eq (n : Nat) : n.testBit 0 = decide (Nat.mod n 2 = 1) := by
  rw [Nat.testBit_zero]
  change (Nat.mod n 2 == 1) = decide (Nat.mod n 2 = 1)
  cases h : Nat.mod n 2 with
  | zero => rfl
  | succ m => cases m <;> rfl

lemma testBit_succ_eq (n k : Nat) : n.testBit (k + 1) = (n / 2).testBit k :=
  Nat.testBit_succ n k

lemma sum_eq_lor_of_disjoint : ∀ n a b : Nat, a + b ≤ n → Nat.land a b = 0 → a + b = Nat.lor a b
  | 0, a, b, hle, _ => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | n + 1, a, b, hle, hdisj => by
    by_cases ha0 : a = 0
    · subst ha0; simp [Nat.lor]
    by_cases hb0 : b = 0
    · subst hb0; simp [Nat.lor]
    have hdisj2 : Nat.land (a / 2) (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      have h := congrArg (fun x => Nat.testBit x (k + 1)) hdisj
      rw [testBit_land', Nat.zero_testBit, testBit_succ_eq, testBit_succ_eq] at h
      rw [testBit_land', Nat.zero_testBit]
      exact h
    have ih : a / 2 + b / 2 = Nat.lor (a / 2) (b / 2) :=
      sum_eq_lor_of_disjoint n (a / 2) (b / 2) (by omega) hdisj2
    have h0 := congrArg (fun x => Nat.testBit x 0) hdisj
    rw [testBit_land', Nat.zero_testBit, testBit_zero_eq, testBit_zero_eq] at h0
    have hmod_le : Nat.mod a 2 + Nat.mod b 2 ≤ 1 := by
      have ha2 : Nat.mod a 2 < 2 := Nat.mod_lt a (by omega)
      have hb2 : Nat.mod b 2 < 2 := Nat.mod_lt b (by omega)
      by_contra hgt
      have ha1 : Nat.mod a 2 = 1 := by omega
      have hb1 : Nat.mod b 2 = 1 := by omega
      simp [ha1, hb1] at h0
    have hsum : a + b = 2 * (a / 2 + b / 2) + (Nat.mod a 2 + Nat.mod b 2) := by
      have hae : a = 2 * (a / 2) + Nat.mod a 2 := (Nat.div_add_mod a 2).symm
      have hbe : b = 2 * (b / 2) + Nat.mod b 2 := (Nat.div_add_mod b 2).symm
      omega
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      rw [testBit_lor', testBit_zero_eq, testBit_zero_eq, testBit_zero_eq]
      have hm : Nat.mod (a + b) 2 = Nat.mod a 2 + Nat.mod b 2 := by
        change (a + b) % 2 = a % 2 + b % 2
        have : a % 2 + b % 2 ≤ 1 := hmod_le
        omega
      rw [hm]
      have ha2 : Nat.mod a 2 < 2 := Nat.mod_lt a (by omega)
      have hb2 : Nat.mod b 2 < 2 := Nat.mod_lt b (by omega)
      interval_cases (Nat.mod a 2) <;> interval_cases (Nat.mod b 2) <;> simp_all
    | succ k =>
      rw [testBit_lor', testBit_succ_eq, testBit_succ_eq, testBit_succ_eq]
      have hd : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [hd, ih, testBit_lor']

lemma msub_eq_xor_land (a b : Nat) : msub a b = Nat.xor a (Nat.land a b) := by
  unfold msub
  have hdisj : Nat.land (Nat.land a b) (Nat.xor a (Nat.land a b)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_land', testBit_xor', testBit_land', Nat.zero_testBit]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  have hlor : Nat.lor (Nat.land a b) (Nat.xor a (Nat.land a b)) = a := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_lor', testBit_xor', testBit_land']
    cases a.testBit k <;> cases b.testBit k <;> rfl
  have hadd : Nat.land a b + Nat.xor a (Nat.land a b) = a := by
    rw [sum_eq_lor_of_disjoint _ _ _ le_rfl hdisj, hlor]
  change a - Nat.land a b = Nat.xor a (Nat.land a b)
  omega

lemma testBit_msub (a b k : Nat) : (msub a b).testBit k = (a.testBit k && !b.testBit k) := by
  rw [msub_eq_xor_land, testBit_xor', testBit_land']
  cases a.testBit k <;> cases b.testBit k <;> rfl

lemma msub_eq_zero_iff (a b : Nat) :
    msub a b = 0 ↔ ∀ k, a.testBit k = true → b.testBit k = true := by
  constructor
  · intro h k ha
    have h0 := congrArg (fun x => Nat.testBit x k) h
    rw [testBit_msub, Nat.zero_testBit, ha] at h0
    cases hb : b.testBit k <;> simp_all
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_msub, Nat.zero_testBit]
    cases ha : a.testBit k
    · rfl
    · simp [h k ha]

lemma land_eq_zero_iff (a b : Nat) :
    Nat.land a b = 0 ↔ ∀ k, a.testBit k = true → b.testBit k = false := by
  constructor
  · intro h k ha
    have h0 := congrArg (fun x => Nat.testBit x k) h
    rw [testBit_land', Nat.zero_testBit, ha] at h0
    simpa using h0
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_land', Nat.zero_testBit]
    cases ha : a.testBit k
    · rfl
    · simp [h k ha]

lemma testBit_bitAt (i k : Nat) : (bitAt i).testBit k = decide (k = i) := by
  unfold bitAt
  rw [testBit_shiftLeft']
  by_cases h : i ≤ k
  · simp only [h, decide_true, Bool.true_and]
    by_cases he : k = i
    · subst he; simp
    · have hpos : 0 < k - i := by omega
      have htb : (1 : Nat).testBit (k - i) = false := by
        cases hm : k - i with
        | zero => omega
        | succ m => rw [testBit_succ_eq]; simp
      simp [he, htb]
  · have hne : k ≠ i := by omega
    simp [h, hne]

lemma testBit_I128 (k : Nat) : I128.testBit k = decide (k < 128) := by
  have h : I128 = 2 ^ 128 - 1 := by rfl
  rw [h, Nat.testBit_two_pow_sub_one]

lemma hasBit_eq_testBit (m k : Nat) : hasBit m k = m.testBit k := by
  unfold hasBit
  cases h : m.testBit k with
  | true =>
    have hne : Nat.land m (bitAt k) ≠ 0 := by
      intro h0
      have := (land_eq_zero_iff m (bitAt k)).mp h0 k h
      rw [testBit_bitAt] at this
      simp at this
    have hbeq : Nat.beq (Nat.land m (bitAt k)) 0 = false := by
      cases hb : Nat.beq (Nat.land m (bitAt k)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hne
    rw [hbeq]; rfl
  | false =>
    have hz : Nat.land m (bitAt k) = 0 := by
      apply (land_eq_zero_iff m (bitAt k)).mpr
      intro j hj
      rw [testBit_bitAt]
      by_cases he : j = k
      · subst he; rw [h] at hj; cases hj
      · simp [he]
    rw [hz]; rfl

lemma lt_two_pow_128_of_testBit (m : Nat) (h : ∀ k, 128 ≤ k → m.testBit k = false) :
    m < 2 ^ 128 := by
  have heq : Nat.land m I128 = m := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_land', testBit_I128]
    by_cases hk : k < 128
    · simp [hk]
    · simp [hk, h k (by omega)]
  have hle : Nat.land m I128 ≤ I128 := Nat.and_le_right
  rw [heq] at hle
  have hI : I128 < 2 ^ 128 := by decide
  omega

lemma testBit_false_of_lt_128 (m : Nat) (hm : m < 2 ^ 128) (k : Nat) (hk : 128 ≤ k) :
    m.testBit k = false := by
  apply Nat.testBit_eq_false_of_lt
  have hp : 2 ^ 128 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

lemma msub_lt_128 (a b : Nat) (ha : a < 2 ^ 128) : msub a b < 2 ^ 128 := by
  change a - Nat.land a b < 2 ^ 128
  omega

lemma land_lt_128_left (a b : Nat) (ha : a < 2 ^ 128) : Nat.land a b < 2 ^ 128 := by
  have := Nat.and_le_left (n := a) (m := b)
  change Nat.land a b ≤ a at this
  omega

lemma land_lt_128_right (a b : Nat) (hb : b < 2 ^ 128) : Nat.land a b < 2 ^ 128 := by
  have := Nat.and_le_right (n := a) (m := b)
  change Nat.land a b ≤ b at this
  omega

lemma lor_lt_128 (a b : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : Nat.lor a b < 2 ^ 128 := by
  apply lt_two_pow_128_of_testBit
  intro k hk
  rw [testBit_lor', testBit_false_of_lt_128 a ha k hk, testBit_false_of_lt_128 b hb k hk]
  rfl

lemma bitAt_lt_128 (k : Nat) (hk : k < 128) : bitAt k < 2 ^ 128 := by
  apply lt_two_pow_128_of_testBit
  intro j hj
  rw [testBit_bitAt]
  simp [show j ≠ k by omega]

lemma sh128_lt_128 (m : Nat) (hm : m < 2 ^ 128) (neg : Bool) (s : Nat) :
    sh128 m neg s < 2 ^ 128 := by
  unfold sh128
  cases neg
  · exact land_lt_128_right _ I128 (by decide)
  · simp only [↓reduceIte]
    apply lt_two_pow_128_of_testBit
    intro k hk
    rw [testBit_shiftRight']
    exact testBit_false_of_lt_128 m hm (s + k) (by omega)

lemma sh128Off_lt_128 (m : Nat) (hm : m < 2 ^ 128) (u : Nat) :
    sh128Off m u < 2 ^ 128 := by
  unfold sh128Off
  split_ifs
  · apply lt_two_pow_128_of_testBit
    intro k hk
    rw [testBit_shiftRight']
    exact testBit_false_of_lt_128 m hm _ (by omega)
  · exact land_lt_128_right _ I128 (by decide)

lemma intMask_lt_128 (lo hi : Nat) : intMask lo hi < 2 ^ 128 := by
  unfold intMask
  split_ifs
  · norm_num
  · exact land_lt_128_right _ I128 (by decide)

lemma testBit_sh128 (m : Nat) (hm : m < 2 ^ 128) (neg : Bool) (s k : Nat) (hk : k < 128) :
    (sh128 m neg s).testBit k = true ↔
      ∃ x : Nat, x < 128 ∧ m.testBit x = true ∧
        (k : ℤ) = (x : ℤ) + (if neg then -(s : ℤ) else (s : ℤ)) := by
  unfold sh128
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, testBit_land', testBit_shiftLeft', testBit_I128,
      hk, decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hsk, hm'⟩
      exact ⟨k - s, by omega, hm', by omega⟩
    · rintro ⟨x, hx, hmx, heq⟩
      exact ⟨by omega, by rwa [show k - s = x by omega]⟩
  · simp only [↓reduceIte, testBit_shiftRight']
    constructor
    · intro h
      have hlt : s + k < 128 := by
        by_contra hge
        have hf := testBit_false_of_lt_128 m hm (s + k) (by omega)
        rw [h] at hf; cases hf
      exact ⟨s + k, hlt, h, by omega⟩
    · rintro ⟨x, _, hmx, heq⟩
      rwa [show s + k = x by omega]

lemma testBit_sh128Off (m : Nat) (hm : m < 2 ^ 128) (u k : Nat) (hk : k < 128) :
    (sh128Off m u).testBit k = true ↔
      ∃ x : Nat, x < 128 ∧ m.testBit x = true ∧
        (k : ℤ) = (x : ℤ) + ((u : ℤ) - 127) := by
  unfold sh128Off
  by_cases hu : u < 127
  · have hblt : Nat.blt u 127 = true := Nat.blt_eq.mpr hu
    simp only [hblt, ↓reduceIte, testBit_shiftRight']
    change m.testBit ((127 - u) + k) = true ↔ _
    constructor
    · intro h
      have hlt : 127 - u + k < 128 := by
        by_contra hge
        have hf := testBit_false_of_lt_128 m hm (127 - u + k) (by omega)
        rw [h] at hf; cases hf
      exact ⟨127 - u + k, hlt, h, by omega⟩
    · rintro ⟨x, _, hmx, heq⟩
      rwa [show 127 - u + k = x by omega]
  · have hblt : Nat.blt u 127 = false := by
      cases hb : Nat.blt u 127
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) hu
    simp only [hblt, Bool.false_eq_true, ↓reduceIte, testBit_land', testBit_shiftLeft',
      testBit_I128, hk, decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    change u - 127 ≤ k ∧ m.testBit (k - (u - 127)) = true ↔ _
    constructor
    · rintro ⟨hle, hm'⟩
      exact ⟨k - (u - 127), by omega, hm', by omega⟩
    · rintro ⟨x, _, hmx, heq⟩
      exact ⟨by omega, by rwa [show k - (u - 127) = x by omega]⟩

lemma testBit_intMask (lo hi k : Nat) (hk : k < 128) :
    (intMask lo hi).testBit k = true ↔ lo ≤ k ∧ k ≤ hi := by
  unfold intMask
  by_cases hlt : hi < lo
  · have hblt : Nat.blt hi lo = true := Nat.blt_eq.mpr hlt
    simp only [hblt, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega
  · have hblt : Nat.blt hi lo = false := by
      cases hb : Nat.blt hi lo
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) hlt
    simp only [hblt, Bool.false_eq_true, ↓reduceIte, testBit_land', testBit_shiftLeft',
      testBit_I128, hk, decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    have hpow : Nat.shiftLeft 1 (Nat.add (Nat.sub hi lo) 1) = 2 ^ (hi - lo + 1) := by
      change 1 <<< (hi - lo + 1) = 2 ^ (hi - lo + 1)
      rw [Nat.shiftLeft_eq, one_mul]
    rw [hpow]
    change lo ≤ k ∧ (2 ^ (hi - lo + 1) - 1).testBit (k - lo) = true ↔ lo ≤ k ∧ k ≤ hi
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega

lemma lowBitTree_spec : ∀ d m lo : Nat, 0 < m → m < 2 ^ (2 ^ d) →
    let r := lowBitTree d m lo
    lo ≤ r ∧ r < lo + 2 ^ d ∧ m.testBit (r - lo) = true ∧
      ∀ k < r - lo, m.testBit k = false
  | 0, m, lo, hm0, hm1 => by
    unfold lowBitTree
    have hm : m = 1 := by omega
    subst hm
    refine ⟨le_rfl, by omega, by simp, fun k hk => by omega⟩
  | d + 1, m, lo, hm0, hm1 => by
    unfold lowBitTree
    dsimp only
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by
      change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
    have hpow2 : Nat.shiftLeft 1 (Nat.shiftLeft 1 d) = 2 ^ (2 ^ d) := by
      rw [hhalf]; change 1 <<< (2 ^ d) = 2 ^ (2 ^ d); rw [Nat.shiftLeft_eq, one_mul]
    have hmask : Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1 = 2 ^ (2 ^ d) - 1 := by
      rw [hpow2]; rfl
    have hmlo_lt : Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1) < 2 ^ (2 ^ d) := by
      have hle : Nat.land m (2 ^ (2 ^ d) - 1) ≤ 2 ^ (2 ^ d) - 1 := Nat.and_le_right
      rw [hmask]
      have hp : 0 < 2 ^ (2 ^ d) := Nat.pos_of_ne_zero (by positivity)
      omega
    have hmlo_tb : ∀ k, (Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)).testBit k =
        (m.testBit k && decide (k < 2 ^ d)) := by
      intro k
      rw [testBit_land', hmask, Nat.testBit_two_pow_sub_one]
    by_cases hz : Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1) = 0
    · have hbeq : Nat.beq (Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)) 0 = true := by
        rw [hz]; rfl
      simp only [hbeq, ↓reduceIte]
      have hm_lo_zero : ∀ k < 2 ^ d, m.testBit k = false := by
        intro k hk
        have h := congrArg (fun x => Nat.testBit x k) hz
        rw [hmlo_tb, Nat.zero_testBit] at h
        simp [hk] at h
        exact h
      have hsr_eq : Nat.shiftRight m (Nat.shiftLeft 1 d) = m / 2 ^ (2 ^ d) := by
        rw [hhalf]; change m >>> (2 ^ d) = m / 2 ^ (2 ^ d); rw [Nat.shiftRight_eq_div_pow]
      have hsr_pos : 0 < Nat.shiftRight m (Nat.shiftLeft 1 d) := by
        rw [hsr_eq]
        by_contra h0
        have hlt : m < 2 ^ (2 ^ d) := by
          have : m / 2 ^ (2 ^ d) = 0 := by omega
          exact (Nat.div_eq_zero_iff.mp this).resolve_left (by positivity)
        have hmeq : m = 0 := by
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.zero_testBit]
          by_cases hk : k < 2 ^ d
          · exact hm_lo_zero k hk
          · apply Nat.testBit_eq_false_of_lt
            have : 2 ^ (2 ^ d) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        omega
      have hsr_lt : Nat.shiftRight m (Nat.shiftLeft 1 d) < 2 ^ (2 ^ d) := by
        rw [hsr_eq]
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hp : 2 ^ (2 ^ d) * 2 ^ (2 ^ d) = 2 ^ (2 ^ (d + 1)) := by
          rw [← Nat.pow_add, pow_succ, mul_two]
        omega
      have ih := lowBitTree_spec d (Nat.shiftRight m (Nat.shiftLeft 1 d)) (Nat.add lo (Nat.shiftLeft 1 d)) hsr_pos hsr_lt
      dsimp only at ih
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hadd : Nat.add lo (Nat.shiftLeft 1 d) = lo + 2 ^ d := by rw [hhalf]; rfl
      set r := lowBitTree d (Nat.shiftRight m (Nat.shiftLeft 1 d)) (Nat.add lo (Nat.shiftLeft 1 d))
      rw [hadd] at h1 h2 h3 h4
      rw [testBit_shiftRight', hhalf] at h3
      have hpow_succ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rwa [show 2 ^ d + (r - (lo + 2 ^ d)) = r - lo by omega] at h3
      · intro k hk
        by_cases hkd : k < 2 ^ d
        · exact hm_lo_zero k hkd
        · have h5 := h4 (k - 2 ^ d) (by omega)
          rw [testBit_shiftRight', hhalf, show 2 ^ d + (k - 2 ^ d) = k by omega] at h5
          exact h5
    · have hbeq : Nat.beq (Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)) 0 = false := by
        cases hb : Nat.beq (Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have ih := lowBitTree_spec d (Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)) lo (by omega) hmlo_lt
      dsimp only at ih
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [hmlo_tb] at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      have hpow_succ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      refine ⟨h1, by omega, h3.1, ?_⟩
      intro k hk
      have h5 := h4 k hk
      rw [hmlo_tb] at h5
      have hkd : k < 2 ^ d := by omega
      simp [hkd] at h5
      exact h5

lemma lowBit_spec (m : Nat) (hm0 : 0 < m) (hm1 : m < 2 ^ 128) :
    lowBit m < 128 ∧ m.testBit (lowBit m) = true ∧ ∀ k < lowBit m, m.testBit k = false := by
  have h := lowBitTree_spec 7 m 0 hm0 (by simpa using hm1)
  dsimp only at h
  obtain ⟨_, h2, h3, h4⟩ := h
  exact ⟨by simpa [lowBit] using h2, by simpa [lowBit] using h3, by simpa [lowBit] using h4⟩

lemma highBitTree_spec : ∀ d m lo : Nat, 0 < m → m < 2 ^ (2 ^ d) →
    let r := highBitTree d m lo
    lo ≤ r ∧ r < lo + 2 ^ d ∧ m.testBit (r - lo) = true ∧
      ∀ k, r - lo < k → m.testBit k = false
  | 0, m, lo, hm0, hm1 => by
    unfold highBitTree
    have hm : m = 1 := by omega
    subst hm
    refine ⟨le_rfl, by omega, by simp, fun k hk => ?_⟩
    exact Nat.testBit_eq_false_of_lt (by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
  | d + 1, m, lo, hm0, hm1 => by
    unfold highBitTree
    dsimp only
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by
      change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
    have hsr_eq : Nat.shiftRight m (Nat.shiftLeft 1 d) = m / 2 ^ (2 ^ d) := by
      rw [hhalf]; change m >>> (2 ^ d) = m / 2 ^ (2 ^ d); rw [Nat.shiftRight_eq_div_pow]
    by_cases hz : Nat.shiftRight m (Nat.shiftLeft 1 d) = 0
    · have hbeq : Nat.beq (Nat.shiftRight m (Nat.shiftLeft 1 d)) 0 = true := by rw [hz]; rfl
      simp only [hbeq, ↓reduceIte]
      have hmlt : m < 2 ^ (2 ^ d) := by
        rw [hsr_eq] at hz
        exact (Nat.div_eq_zero_iff.mp hz).resolve_left (by positivity)
      have ih := highBitTree_spec d m lo hm0 hmlt
      dsimp only at ih
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hpow_succ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      exact ⟨h1, by omega, h3, h4⟩
    · have hbeq : Nat.beq (Nat.shiftRight m (Nat.shiftLeft 1 d)) 0 = false := by
        cases hb : Nat.beq (Nat.shiftRight m (Nat.shiftLeft 1 d)) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hsr_lt : Nat.shiftRight m (Nat.shiftLeft 1 d) < 2 ^ (2 ^ d) := by
        rw [hsr_eq]
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hp : 2 ^ (2 ^ d) * 2 ^ (2 ^ d) = 2 ^ (2 ^ (d + 1)) := by
          rw [← Nat.pow_add, pow_succ, mul_two]
        omega
      have ih := highBitTree_spec d (Nat.shiftRight m (Nat.shiftLeft 1 d)) (Nat.add lo (Nat.shiftLeft 1 d)) (by omega) hsr_lt
      dsimp only at ih
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hadd : Nat.add lo (Nat.shiftLeft 1 d) = lo + 2 ^ d := by rw [hhalf]; rfl
      set r := highBitTree d (Nat.shiftRight m (Nat.shiftLeft 1 d)) (Nat.add lo (Nat.shiftLeft 1 d))
      rw [hadd] at h1 h2 h3 h4
      rw [testBit_shiftRight', hhalf] at h3
      have hpow_succ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rwa [show 2 ^ d + (r - (lo + 2 ^ d)) = r - lo by omega] at h3
      · intro k hk
        have h5 := h4 (k - 2 ^ d) (by omega)
        rw [testBit_shiftRight', hhalf, show 2 ^ d + (k - 2 ^ d) = k by omega] at h5
        exact h5

lemma highBit_spec (m : Nat) (hm0 : 0 < m) (hm1 : m < 2 ^ 128) :
    highBit m < 128 ∧ m.testBit (highBit m) = true ∧ ∀ k, highBit m < k → m.testBit k = false := by
  have h := highBitTree_spec 7 m 0 hm0 (by simpa using hm1)
  dsimp only at h
  obtain ⟨_, h2, h3, h4⟩ := h
  exact ⟨by simpa [highBit] using h2, by simpa [highBit] using h3, by simpa [highBit] using h4⟩

lemma checkRefl_spec (S T c : Nat) : ∀ n,
    checkRefl S T c n = true ↔ ∀ k < n, S.testBit k = true → k ≤ c ∧ T.testBit (c - k) = true
  | 0 => by simp [checkRefl]
  | n + 1 => by
    unfold checkRefl
    rw [Bool.and_eq_true, checkRefl_spec S T c n, hasBit_eq_testBit, hasBit_eq_testBit]
    constructor
    · rintro ⟨hn, hrest⟩ k hk hSk
      by_cases he : k = n
      · subst he
        simp only [hSk, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hn
        exact hn
      · exact hrest k (by omega) hSk
    · intro h
      refine ⟨?_, fun k hk => h k (by omega)⟩
      cases hSn : S.testBit n
      · rfl
      · simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq]
        exact h n (by omega) hSn

def bitRange (m lo len : Nat) : Nat :=
  ((Finset.Ico lo (lo + len)).filter (fun k => m.testBit k = true)).card

lemma bitRange_zero_128 (m : Nat) : bitRange m 0 128 = (maskSet m).card := by
  unfold bitRange maskSet
  have h : Finset.Ico 0 (0 + 128) = Finset.range 128 := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_range, zero_add, Nat.zero_le, true_and]
  rw [h]

lemma bitRange_le (m lo len : Nat) : bitRange m lo len ≤ len := by
  unfold bitRange
  calc ((Finset.Ico lo (lo + len)).filter (fun k => m.testBit k = true)).card
      ≤ (Finset.Ico lo (lo + len)).card := Finset.card_filter_le _ _
    _ = len := by simp

lemma bitRange_one (m lo : Nat) : bitRange m lo 1 = if m.testBit lo then 1 else 0 := by
  unfold bitRange
  have hIco : Finset.Ico lo (lo + 1) = {lo} := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hIco, Finset.filter_singleton]
  cases m.testBit lo <;> simp

lemma bitRange_add (m lo a b : Nat) :
    bitRange m lo (a + b) = bitRange m lo a + bitRange m (lo + a) b := by
  unfold bitRange
  have hu : Finset.Ico lo (lo + (a + b)) = Finset.Ico lo (lo + a) ∪ Finset.Ico (lo + a) (lo + a + b) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.Ico lo (lo + a)) (Finset.Ico (lo + a) (lo + a + b)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

lemma testBit_div_pow_mod_pow (a s w r : Nat) :
    (Nat.mod (a / 2 ^ s) (2 ^ w)).testBit r = (decide (r < w) && a.testBit (s + r)) := by
  change ((a / 2 ^ s) % 2 ^ w).testBit r = _
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

lemma lane_add (w : Nat) : ∀ N a b : Nat,
    a < 2 ^ (w * N) → b < 2 ^ (w * N) →
    (∀ j < N, Nat.mod (a / 2 ^ (w * j)) (2 ^ w) + Nat.mod (b / 2 ^ (w * j)) (2 ^ w) < 2 ^ w) →
    a + b < 2 ^ (w * N) ∧
    ∀ j < N, Nat.mod ((a + b) / 2 ^ (w * j)) (2 ^ w) =
      Nat.mod (a / 2 ^ (w * j)) (2 ^ w) + Nat.mod (b / 2 ^ (w * j)) (2 ^ w)
  | 0, a, b, ha, hb, _ => by
    simp only [mul_zero, pow_zero] at ha hb ⊢
    exact ⟨by omega, fun j hj => by omega⟩
  | N + 1, a, b, ha, hb, hlane => by
    set B := 2 ^ w
    have hBpos : 0 < B := by positivity
    have h0 : Nat.mod a B + Nat.mod b B < B := by
      have := hlane 0 (by omega)
      simpa only [mul_zero, pow_zero, Nat.div_one] using this
    have hpow : 2 ^ (w * (N + 1)) = B * 2 ^ (w * N) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    have ha_hi : a / B < 2 ^ (w * N) := by
      rw [Nat.div_lt_iff_lt_mul hBpos, mul_comm]; omega
    have hb_hi : b / B < 2 ^ (w * N) := by
      rw [Nat.div_lt_iff_lt_mul hBpos, mul_comm]; omega
    have hdiv_shift : ∀ x j : Nat, (x / B) / 2 ^ (w * j) = x / 2 ^ (w * (j + 1)) := by
      intro x j
      rw [Nat.div_div_eq_div_mul, show B * 2 ^ (w * j) = 2 ^ (w * (j + 1)) by
        rw [mul_add, mul_one, pow_add, mul_comm]]
    have hlane_hi : ∀ j < N, Nat.mod ((a / B) / 2 ^ (w * j)) B + Nat.mod ((b / B) / 2 ^ (w * j)) B < B := by
      intro j hj
      rw [hdiv_shift a j, hdiv_shift b j]
      exact hlane (j + 1) (by omega)
    obtain ⟨ih_lt, ih_lane⟩ := lane_add w N (a / B) (b / B) ha_hi hb_hi hlane_hi
    have ha_eq : a = B * (a / B) + Nat.mod a B := (Nat.div_add_mod a B).symm
    have hb_eq : b = B * (b / B) + Nat.mod b B := (Nat.div_add_mod b B).symm
    have hab_eq : a + b = B * (a / B + b / B) + (Nat.mod a B + Nat.mod b B) := by
      have : B * (a / B + b / B) = B * (a / B) + B * (b / B) := mul_add B _ _
      omega
    have hmod_ab : Nat.mod (a + b) B = Nat.mod a B + Nat.mod b B := by
      change (a + b) % B = Nat.mod a B + Nat.mod b B
      rw [hab_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    have hdiv_ab : (a + b) / B = a / B + b / B := by
      rw [hab_eq, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h0, add_zero]
    constructor
    · rw [hpow, hab_eq]
      have hmul : B * (a / B + b / B) + B ≤ B * 2 ^ (w * N) := by
        have h1 : a / B + b / B + 1 ≤ 2 ^ (w * N) := by omega
        calc B * (a / B + b / B) + B = B * (a / B + b / B + 1) := by ring
          _ ≤ B * 2 ^ (w * N) := Nat.mul_le_mul_left B h1
      omega
    · intro j hj
      cases j with
      | zero =>
        simpa only [mul_zero, pow_zero, Nat.div_one] using hmod_ab
      | succ j =>
        rw [← hdiv_shift (a + b) j, ← hdiv_shift a j, ← hdiv_shift b j, hdiv_ab]
        exact ih_lane j (by omega)

def checkTreeB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTreeB f d lo && checkTreeB f d (lo + 2 ^ d)

lemma checkTreeB_ok (f : ℕ → Bool) : ∀ d lo, checkTreeB f d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, h, k, h1, h2 => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, h, k, h1, h2 => by
    unfold checkTreeB at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : k < lo + 2 ^ d
    · exact checkTreeB_ok f d lo h.1 k h1 hlt
    · exact checkTreeB_ok f d (lo + 2 ^ d) h.2 k (by omega) (by rw [pow_succ] at h2; omega)

lemma check_M1_128 : checkTreeB (fun k => M1.testBit k == decide (Nat.mod k 2 = 0)) 7 0 = true := rfl
lemma check_M2_128 : checkTreeB (fun k => M2.testBit k == decide (Nat.mod k 4 < 2)) 7 0 = true := rfl
lemma check_M4_128 : checkTreeB (fun k => M4.testBit k == decide (Nat.mod k 8 < 4)) 7 0 = true := rfl

lemma testBit_M1 (k : Nat) (hk : k < 128) : M1.testBit k = decide (Nat.mod k 2 = 0) := by
  have h := checkTreeB_ok _ 7 0 check_M1_128 k (by omega) (by omega)
  simpa only [beq_iff_eq] using h

lemma testBit_M2 (k : Nat) (hk : k < 128) : M2.testBit k = decide (Nat.mod k 4 < 2) := by
  have h := checkTreeB_ok _ 7 0 check_M2_128 k (by omega) (by omega)
  simpa only [beq_iff_eq] using h

lemma testBit_M4 (k : Nat) (hk : k < 128) : M4.testBit k = decide (Nat.mod k 8 < 4) := by
  have h := checkTreeB_ok _ 7 0 check_M4_128 k (by omega) (by omega)
  simpa only [beq_iff_eq] using h

lemma lane2_M1 (x j : Nat) (hj : j < 64) :
    Nat.mod (Nat.land x M1 / 2 ^ (2 * j)) 4 = if x.testBit (2 * j) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [show (4 : Nat) = 2 ^ 2 by rfl, testBit_div_pow_mod_pow, testBit_land']
  cases r with
  | zero =>
    have hM : M1.testBit (2 * j + 0) = true := by
      rw [testBit_M1 _ (by omega)]
      change decide ((2 * j + 0) % 2 = 0) = true
      simp
    rw [hM, Bool.and_true]
    cases htb : x.testBit (2 * j) <;> simp
  | succ r =>
    cases r with
    | zero =>
      have hM : M1.testBit (2 * j + 1) = false := by
        rw [testBit_M1 _ (by omega)]
        change decide ((2 * j + 1) % 2 = 0) = false
        simp
      rw [hM, Bool.and_false, Bool.and_false]
      cases x.testBit (2 * j) <;> rfl
    | succ r =>
      have hlt : ¬ (r + 2 < 2) := by omega
      simp only [hlt, decide_false, Bool.false_and]
      have h1tb : (1 : Nat).testBit (r + 2) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : 2 ^ 2 ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      cases x.testBit (2 * j)
      · simp
      · simp [h1tb]

lemma lane4_M2 (x j : Nat) (hj : j < 32) :
    Nat.mod (Nat.land x M2 / 2 ^ (4 * j)) 16 = Nat.mod (x / 2 ^ (4 * j)) 4 := by
  apply Nat.eq_of_testBit_eq
  intro r
  have h16 : (16 : Nat) = 2 ^ 4 := rfl
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h16, h4, testBit_div_pow_mod_pow, testBit_div_pow_mod_pow, testBit_land']
  by_cases hr : r < 4
  · rw [testBit_M2 _ (by omega)]
    have hmod : Nat.mod (4 * j + r) 4 = r := by
      change (4 * j + r) % 4 = r; omega
    have hmod' : Nat.mod (2 ^ 2 * j + r) 4 = r := hmod
    rw [hmod']
    by_cases hr2 : r < 2 <;> simp [hr, hr2]
  · have hr2 : ¬ (r < 2) := by omega
    simp [hr, hr2]

lemma lane8_M4 (x j : Nat) (hj : j < 16) :
    Nat.mod (Nat.land x M4 / 2 ^ (8 * j)) 256 = Nat.mod (x / 2 ^ (8 * j)) 16 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [show (256 : Nat) = 2 ^ 8 by rfl, show (16 : Nat) = 2 ^ 4 by rfl,
    testBit_div_pow_mod_pow, testBit_div_pow_mod_pow, testBit_land']
  by_cases hr : r < 8
  · rw [testBit_M4 _ (by omega)]
    have hmod : Nat.mod (8 * j + r) 8 = r := by
      change (8 * j + r) % 8 = r; omega
    rw [hmod]
    by_cases hr4 : r < 4 <;> simp [hr, hr4]
  · have hr4 : ¬ (r < 4) := by omega
    simp [hr, hr4]

lemma lane_shiftRight (x w k j : Nat) :
    Nat.mod (Nat.shiftRight x (w * k) / 2 ^ (w * j)) (2 ^ w) =
      Nat.mod (x / 2 ^ (w * (j + k))) (2 ^ w) := by
  change Nat.mod ((x >>> (w * k)) / 2 ^ (w * j)) (2 ^ w) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show w * k + w * j = w * (j + k) by ring]

lemma pop128_eq_card (x : Nat) (_hx : x < 2 ^ 128) : pop128 x = (maskSet x).card := by
  have hM1lt : M1 < 2 ^ 128 := by decide
  have hM2lt : M2 < 2 ^ 128 := by decide
  have hM4lt : M4 < 2 ^ 128 := by decide
  set x1 := Nat.add (Nat.land x M1) (Nat.land (Nat.shiftRight x 1) M1)
  set x2 := Nat.add (Nat.land x1 M2) (Nat.land (Nat.shiftRight x1 2) M2)
  set x3 := Nat.land (Nat.add x2 (Nat.shiftRight x2 4)) M4
  set x4 := Nat.add x3 (Nat.shiftRight x3 8)
  set x5 := Nat.add x4 (Nat.shiftRight x4 16)
  set x6 := Nat.add x5 (Nat.shiftRight x5 32)
  set x7 := Nat.add x6 (Nat.shiftRight x6 64)
  have hx1_spec : x1 < 2 ^ 128 ∧ ∀ j < 64, Nat.mod (x1 / 2 ^ (2 * j)) 4 = bitRange x (2 * j) 2 := by
    have ha : Nat.land x M1 < 2 ^ (2 * 64) := land_lt_128_right x M1 hM1lt
    have hb : Nat.land (Nat.shiftRight x 1) M1 < 2 ^ (2 * 64) := land_lt_128_right _ M1 hM1lt
    have hsum := lane_add 2 64 (Nat.land x M1) (Nat.land (Nat.shiftRight x 1) M1) ha hb (by
      intro j hj
      change Nat.mod (Nat.land x M1 / 2 ^ (2 * j)) 4 + Nat.mod (Nat.land (Nat.shiftRight x 1) M1 / 2 ^ (2 * j)) 4 < 4
      rw [lane2_M1 x j hj, lane2_M1 (Nat.shiftRight x 1) j hj]
      split_ifs <;> omega)
    refine ⟨hsum.1, fun j hj => ?_⟩
    have h2 : Nat.mod (x1 / 2 ^ (2 * j)) 4 =
        Nat.mod (Nat.land x M1 / 2 ^ (2 * j)) 4 + Nat.mod (Nat.land (Nat.shiftRight x 1) M1 / 2 ^ (2 * j)) 4 :=
      hsum.2 j hj
    rw [h2, lane2_M1 x j hj, lane2_M1 (Nat.shiftRight x 1) j hj, testBit_shiftRight']
    rw [show (2 : Nat) = 1 + 1 by rfl, bitRange_add, bitRange_one, bitRange_one,
      show 1 + 2 * j = 2 * j + 1 by omega]
  have hx2_spec : x2 < 2 ^ 128 ∧ ∀ j < 32, Nat.mod (x2 / 2 ^ (4 * j)) 16 = bitRange x (4 * j) 4 := by
    have ha : Nat.land x1 M2 < 2 ^ (4 * 32) := land_lt_128_right x1 M2 hM2lt
    have hb : Nat.land (Nat.shiftRight x1 2) M2 < 2 ^ (4 * 32) := land_lt_128_right _ M2 hM2lt
    have hA : ∀ j < 32, Nat.mod (Nat.land x1 M2 / 2 ^ (4 * j)) 16 = bitRange x (4 * j) 2 := by
      intro j hj
      rw [lane4_M2 x1 j hj, show 4 * j = 2 * (2 * j) by omega, hx1_spec.2 (2 * j) (by omega)]
    have hB : ∀ j < 32, Nat.mod (Nat.land (Nat.shiftRight x1 2) M2 / 2 ^ (4 * j)) 16 = bitRange x (4 * j + 2) 2 := by
      intro j hj
      rw [lane4_M2 _ j hj, show 4 * j = 2 * (2 * j) by omega]
      have hsr : Nat.mod (Nat.shiftRight x1 (2 * 1) / 2 ^ (2 * (2 * j))) (2 ^ 2) =
          Nat.mod (x1 / 2 ^ (2 * (2 * j + 1))) (2 ^ 2) := lane_shiftRight x1 2 1 (2 * j)
      change Nat.mod (Nat.shiftRight x1 (2 * 1) / 2 ^ (2 * (2 * j))) (2 ^ 2) = _
      rw [hsr]
      change Nat.mod (x1 / 2 ^ (2 * (2 * j + 1))) 4 = _
      rw [hx1_spec.2 (2 * j + 1) (by omega), show 2 * (2 * j + 1) = 2 * (2 * j) + 2 by omega]
    have hsum := lane_add 4 32 (Nat.land x1 M2) (Nat.land (Nat.shiftRight x1 2) M2) ha hb (by
      intro j hj
      change Nat.mod (Nat.land x1 M2 / 2 ^ (4 * j)) 16 + Nat.mod (Nat.land (Nat.shiftRight x1 2) M2 / 2 ^ (4 * j)) 16 < 16
      rw [hA j hj, hB j hj]
      have := bitRange_le x (4 * j) 2; have := bitRange_le x (4 * j + 2) 2; omega)
    refine ⟨hsum.1, fun j hj => ?_⟩
    have h2 : Nat.mod (x2 / 2 ^ (4 * j)) 16 =
        Nat.mod (Nat.land x1 M2 / 2 ^ (4 * j)) 16 + Nat.mod (Nat.land (Nat.shiftRight x1 2) M2 / 2 ^ (4 * j)) 16 :=
      hsum.2 j hj
    rw [h2, hA j hj, hB j hj, show (4 : Nat) = 2 + 2 by rfl, bitRange_add]
  have hx3_spec : x3 < 2 ^ 128 ∧ ∀ j < 16, Nat.mod (x3 / 2 ^ (8 * j)) 256 = bitRange x (8 * j) 8 := by
    have hsr_lt : Nat.shiftRight x2 4 < 2 ^ (4 * 32) := by
      change x2 >>> 4 < 2 ^ 128
      rw [Nat.shiftRight_eq_div_pow]
      have := Nat.div_le_self x2 (2 ^ 4)
      have := hx2_spec.1
      omega
    have hsr_lane : ∀ j < 32, Nat.mod (Nat.shiftRight x2 4 / 2 ^ (4 * j)) 16 ≤ 4 := by
      intro j hj
      have hsr : Nat.mod (Nat.shiftRight x2 (4 * 1) / 2 ^ (4 * j)) (2 ^ 4) =
          Nat.mod (x2 / 2 ^ (4 * (j + 1))) (2 ^ 4) := lane_shiftRight x2 4 1 j
      change Nat.mod (Nat.shiftRight x2 (4 * 1) / 2 ^ (4 * j)) (2 ^ 4) ≤ 4
      rw [hsr]
      change Nat.mod (x2 / 2 ^ (4 * (j + 1))) 16 ≤ 4
      by_cases hlt : j + 1 < 32
      · rw [hx2_spec.2 (j + 1) hlt]; exact bitRange_le x _ 4
      · have hge : 128 ≤ 4 * (j + 1) := by omega
        have hdiv : x2 / 2 ^ (4 * (j + 1)) = 0 := by
          apply Nat.div_eq_of_lt
          have : 2 ^ 128 ≤ 2 ^ (4 * (j + 1)) := Nat.pow_le_pow_right (by omega) hge
          have := hx2_spec.1; omega
        rw [hdiv]; decide
    have hsum := lane_add 4 32 x2 (Nat.shiftRight x2 4) hx2_spec.1 hsr_lt (by
      intro j hj
      change Nat.mod (x2 / 2 ^ (4 * j)) 16 + Nat.mod (Nat.shiftRight x2 4 / 2 ^ (4 * j)) 16 < 16
      rw [hx2_spec.2 j hj]
      have := bitRange_le x (4 * j) 4
      have := hsr_lane j hj
      omega)
    refine ⟨land_lt_128_right _ M4 hM4lt, fun j hj => ?_⟩
    rw [lane8_M4 _ j hj, show 8 * j = 4 * (2 * j) by omega]
    have h2 : Nat.mod (Nat.add x2 (Nat.shiftRight x2 4) / 2 ^ (4 * (2 * j))) 16 =
        Nat.mod (x2 / 2 ^ (4 * (2 * j))) 16 + Nat.mod (Nat.shiftRight x2 4 / 2 ^ (4 * (2 * j))) 16 :=
      hsum.2 (2 * j) (by omega)
    have hsr : Nat.mod (Nat.shiftRight x2 4 / 2 ^ (4 * (2 * j))) 16 =
        Nat.mod (x2 / 2 ^ (4 * (2 * j + 1))) 16 := lane_shiftRight x2 4 1 (2 * j)
    rw [h2, hsr, hx2_spec.2 (2 * j) (by omega), hx2_spec.2 (2 * j + 1) (by omega),
      show 4 * (2 * j) = 8 * j by omega, show 4 * (2 * j + 1) = 8 * j + 4 by omega,
      show (8 : Nat) = 4 + 4 by rfl, bitRange_add]
  have step8 : ∀ (y : Nat) (s : Nat) (B : Nat), y < 2 ^ 128 →
      (∀ j < 16, Nat.mod (y / 2 ^ (8 * j)) 256 ≤ B) → 2 * B < 256 →
      let z := Nat.add y (Nat.shiftRight y (8 * s))
      z < 2 ^ 128 ∧
      (∀ j < 16, Nat.mod (z / 2 ^ (8 * j)) 256 ≤ 2 * B) ∧
      (∀ j, j + s < 16 → Nat.mod (z / 2 ^ (8 * j)) 256 =
        Nat.mod (y / 2 ^ (8 * j)) 256 + Nat.mod (y / 2 ^ (8 * (j + s))) 256) := by
    intro y s B hy hB h2B
    have hsr_lt : Nat.shiftRight y (8 * s) < 2 ^ (8 * 16) := by
      change y >>> (8 * s) < 2 ^ 128
      rw [Nat.shiftRight_eq_div_pow]
      have := Nat.div_le_self y (2 ^ (8 * s)); omega
    have hsr_b : ∀ j < 16, Nat.mod (Nat.shiftRight y (8 * s) / 2 ^ (8 * j)) 256 ≤ B := by
      intro j hj
      have hsr : Nat.mod (Nat.shiftRight y (8 * s) / 2 ^ (8 * j)) 256 =
          Nat.mod (y / 2 ^ (8 * (j + s))) 256 := lane_shiftRight y 8 s j
      rw [hsr]
      by_cases hjs : j + s < 16
      · exact hB (j + s) hjs
      · have hdiv : y / 2 ^ (8 * (j + s)) = 0 := by
          apply Nat.div_eq_of_lt
          have : 2 ^ 128 ≤ 2 ^ (8 * (j + s)) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [hdiv]; exact Nat.zero_le B
    have hsum := lane_add 8 16 y (Nat.shiftRight y (8 * s)) hy hsr_lt (by
      intro j hj
      change Nat.mod (y / 2 ^ (8 * j)) 256 + Nat.mod (Nat.shiftRight y (8 * s) / 2 ^ (8 * j)) 256 < 256
      have := hB j hj; have := hsr_b j hj; omega)
    refine ⟨hsum.1, fun j hj => ?_, fun j hjs => ?_⟩
    · have h2 : Nat.mod (Nat.add y (Nat.shiftRight y (8 * s)) / 2 ^ (8 * j)) 256 =
          Nat.mod (y / 2 ^ (8 * j)) 256 + Nat.mod (Nat.shiftRight y (8 * s) / 2 ^ (8 * j)) 256 :=
        hsum.2 j hj
      rw [h2]; have := hB j hj; have := hsr_b j hj; omega
    · have h2 : Nat.mod (Nat.add y (Nat.shiftRight y (8 * s)) / 2 ^ (8 * j)) 256 =
          Nat.mod (y / 2 ^ (8 * j)) 256 + Nat.mod (Nat.shiftRight y (8 * s) / 2 ^ (8 * j)) 256 :=
        hsum.2 j (by omega)
      have hsr : Nat.mod (Nat.shiftRight y (8 * s) / 2 ^ (8 * j)) 256 =
          Nat.mod (y / 2 ^ (8 * (j + s))) 256 := lane_shiftRight y 8 s j
      rw [h2, hsr]
  have hx4_s := step8 x3 1 8 hx3_spec.1 (fun j hj => by rw [hx3_spec.2 j hj]; exact bitRange_le x _ 8) (by omega)
  have hx5_s := step8 x4 2 16 hx4_s.1 hx4_s.2.1 (by omega)
  have hx6_s := step8 x5 4 32 hx5_s.1 hx5_s.2.1 (by omega)
  have hx7_s := step8 x6 8 64 hx6_s.1 hx6_s.2.1 (by omega)
  have h4eq : ∀ k < 8, Nat.mod (x4 / 2 ^ (8 * (2 * k))) 256 = bitRange x (16 * k) 16 := by
    intro k hk
    rw [hx4_s.2.2 (2 * k) (by omega), hx3_spec.2 (2 * k) (by omega), hx3_spec.2 (2 * k + 1) (by omega),
      show 8 * (2 * k) = 16 * k by omega, show 8 * (2 * k + 1) = 16 * k + 8 by omega,
      show (16 : Nat) = 8 + 8 by rfl, bitRange_add]
  have h5eq : ∀ k < 4, Nat.mod (x5 / 2 ^ (8 * (4 * k))) 256 = bitRange x (32 * k) 32 := by
    intro k hk
    rw [hx5_s.2.2 (4 * k) (by omega), show 4 * k = 2 * (2 * k) by omega, h4eq (2 * k) (by omega),
      show 2 * (2 * k) + 2 = 2 * (2 * k + 1) by omega, h4eq (2 * k + 1) (by omega),
      show 16 * (2 * k) = 32 * k by omega, show 16 * (2 * k + 1) = 32 * k + 16 by omega,
      show (32 : Nat) = 16 + 16 by rfl, bitRange_add]
  have h6eq : ∀ k < 2, Nat.mod (x6 / 2 ^ (8 * (8 * k))) 256 = bitRange x (64 * k) 64 := by
    intro k hk
    rw [hx6_s.2.2 (8 * k) (by omega), show 8 * k = 4 * (2 * k) by omega, h5eq (2 * k) (by omega),
      show 4 * (2 * k) + 4 = 4 * (2 * k + 1) by omega, h5eq (2 * k + 1) (by omega),
      show 32 * (2 * k) = 64 * k by omega, show 32 * (2 * k + 1) = 64 * k + 32 by omega,
      show (64 : Nat) = 32 + 32 by rfl, bitRange_add]
  have h7eq : Nat.mod x7 256 = bitRange x 0 128 := by
    have h0 := hx7_s.2.2 0 (by omega)
    have h60 := h6eq 0 (by omega)
    have h61 := h6eq 1 (by omega)
    simp only [mul_zero, pow_zero, Nat.div_one, zero_add, mul_one] at h0 h60 h61
    change Nat.mod x7 256 = Nat.mod x6 256 + Nat.mod (x6 / 2 ^ (8 * 8)) 256 at h0
    rw [h0, h60, h61, show (128 : Nat) = 64 + 64 by rfl, bitRange_add]
  have hland255 : Nat.land x7 255 = Nat.mod x7 256 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [testBit_land', show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.testBit_two_pow_sub_one,
      show (256 : Nat) = 2 ^ 8 by rfl, show Nat.mod x7 (2 ^ 8) = x7 % 2 ^ 8 by rfl,
      Nat.testBit_mod_two_pow, Bool.and_comm]
  change Nat.land x7 255 = (maskSet x).card
  rw [hland255, h7eq, bitRange_zero_128]

end Gz01
