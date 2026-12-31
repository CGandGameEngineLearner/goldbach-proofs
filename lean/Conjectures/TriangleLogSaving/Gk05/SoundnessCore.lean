import Mathlib
import Conjectures.TriangleLogSaving.Gk05.Algebra
import Conjectures.TriangleLogSaving.Gk05.BitmaskLemmas

/-!
# Soundness Core for GK05 (`N = 1024`)

Defines `StateInv` and proves soundness of `cleanForb`, `asymScanFast`, `stepRowOp`, `runRowOps`,
plus bitmask ordering/nodup lemmas for `bitsOfFast`.
-/

namespace Gk05

open Classical

noncomputable section

/-- Core bitmask state invariant for a fixed `(P, s, w)`. -/
structure StateInv (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (Pr Pc Er Ec : Nat) : Prop where
  Pr_le : Pr ≤ maskAll
  Pc_le : Pc ≤ maskAll
  Er_le : Er ≤ maskAll
  Ec_le : Ec ≤ maskAll
  Pr_sub : ∀ b ≤ 120, testBit Pr b = true → b ∈ halfSet P
  hP_sub : ∀ b ∈ halfSet P, testBit Pc b = true
  Er_sub : ∀ b ≤ 120, testBit Er b = true → b ∈ halfSet (suppGK P s w)
  hS_sub : ∀ b ∈ halfSet (suppGK P s w), testBit Ec b = true

/-! ## Section 1: Basic Half-Coordinate & Bitmask Ordering Helpers -/

lemma halfSet_le_120 {S : Finset ℕ} (hSU : S ⊆ UGK) {b : ℕ} (hb : b ∈ halfSet S) :
    b ≤ 120 := by
  have h1 := (mem_halfSet_iff hSU).mp hb
  obtain ⟨hx, hle, heq, _⟩ := mem_UGK_iff.mp (hSU h1)
  have : b = hx := fromHalf_injective heq
  omega

lemma mem_EGK_of_mask {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {pMask Ec : Nat} (hpMask : pMask ≤ maskAll) (hEc : Ec ≤ maskAll)
    (hpExact : ∀ b ≤ 120, testBit pMask b = true ↔ b ∈ halfSet P)
    (hUA : (maskSub Ec maskUA == 0) = true)
    (hPQ : (Nat.land Ec (Nat.lor pMask (shiftMask pMask hs)) == 0) = true)
    {t : Nat} (ht_le : t ≤ 120) (ht_bit : testBit Ec t = true) :
    fromHalf t ∈ EGK P s := by
  obtain ⟨hmem, _, _, _, _, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
  have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
  have htUA : testBit maskUA t = true := (maskSub_eq_zero_iff hEc maskUA_le).mp hUA t ht_le ht_bit
  obtain ⟨htU, htNA⟩ := (mem_UGK_sdiff_AGK_iff.mpr ⟨t, ht_le, rfl, htUA⟩)
  have hforb_le : Nat.lor pMask (shiftMask pMask hs) ≤ maskAll :=
    lor_le_maskAll hpMask (shiftMask_le_maskAll hpMask hs)
  have hnotForb : ¬ testBit (Nat.lor pMask (shiftMask pMask hs)) t = true := fun hf =>
    (land_eq_zero_iff hEc hforb_le).mp hPQ t ht_le ⟨ht_bit, hf⟩
  have hnotP : fromHalf t ∉ P := fun hP => by
    apply hnotForb
    rw [testBit_lor, Bool.or_eq_true]
    left; exact (hpExact t ht_le).mpr ((mem_halfSet_iff hPU').mpr hP)
  have hnotQ : fromHalf t ∉ QGK P s := fun hQ => by
    rw [QGK_eq_image] at hQ
    obtain ⟨p, hpP, hpEq⟩ := Finset.mem_image.mp hQ
    obtain ⟨hp, hple, rfl, _⟩ := mem_UGK_iff.mp (hPU' hpP)
    have hcast := toNat_add_s_eq (hPU' hpP) hsI
    rw [hpEq] at hcast
    have hteq : (t : ℤ) = (hp : ℤ) + hs := by unfold fromHalf at hcast; omega
    apply hnotForb
    rw [testBit_lor, Bool.or_eq_true]
    right
    rw [testBit_shiftMask_iff hpMask ht_le]
    exact ⟨hp, hple, hteq, (hpExact hp hple).mpr ((mem_halfSet_iff hPU').mpr hpP)⟩
  refine Finset.mem_sdiff.mpr ⟨htU, ?_⟩
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨htNA, hnotP⟩, hnotQ⟩

lemma bitsOfTree_pairwise_lt :
    ∀ d m lo, m < 2 ^ (2 ^ d) → (bitsOfTree d m lo).Pairwise (· < ·) := by
  intro d
  induction d with
  | zero =>
    intro m lo _; unfold bitsOfTree; split_ifs <;> simp
  | succ d ih =>
    intro m lo hm
    unfold bitsOfTree
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [beq_iff_eq, hm0, ↓reduceIte]
      have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by
        change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have hpow2 : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by rw [hpow, pow_add]
      set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)
      set mHi := Nat.shiftRight m (Nat.shiftLeft 1 d)
      have hmLo_lt : mLo < 2 ^ (2 ^ d) := by
        have : mLo = m % 2 ^ (2 ^ d) := by
          change m &&& (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1) = m % 2 ^ (2 ^ d)
          have hsub1 : Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1 = 2 ^ (2 ^ d) - 1 := by
            rw [hhalf]; change (1 <<< 2 ^ d) - 1 = 2 ^ (2 ^ d) - 1
            rw [Nat.shiftLeft_eq, one_mul]
          rw [hsub1, Nat.and_two_pow_sub_one_eq_mod]
        rw [this]; exact Nat.mod_lt _ (by positivity)
      have hmHi_lt : mHi < 2 ^ (2 ^ d) := by
        have : mHi = m / 2 ^ (2 ^ d) := by
          change m >>> (Nat.shiftLeft 1 d) = m / 2 ^ (2 ^ d)
          rw [hhalf, Nat.shiftRight_eq_div_pow]
        rw [this, Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hm
      split_ifs
      · exact ih mHi _ hmHi_lt
      · exact ih mLo _ hmLo_lt
      · rw [List.pairwise_append]
        refine ⟨ih mLo _ hmLo_lt, ih mHi _ hmHi_lt, fun a ha b hb => ?_⟩
        have h1 := (mem_bitsOfTree_iff hmLo_lt).mp ha
        have h2 := (mem_bitsOfTree_iff hmHi_lt).mp hb
        rw [hhalf] at h2; omega

lemma bitsOfFast_sorted {m : Nat} (hm : m ≤ maskAll) : (bitsOfFast m).Pairwise (· < ·) :=
  bitsOfTree_pairwise_lt 7 m 0 (lt_of_lt_of_le (le_maskAll_iff.mp hm)
    (Nat.pow_le_pow_right (by omega) (by decide)))

lemma bitsOfFast_nodup {m : Nat} (hm : m ≤ maskAll) : (bitsOfFast m).Nodup :=
  (bitsOfFast_sorted hm).imp fun h => ne_of_lt h

/-! ## Section 2: `cleanForb` Soundness -/

lemma sound_cleanForb {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} {Pr Pc Er Ec : Nat} (hinv : StateInv P s w Pr Pc Er Ec) :
    match cleanForb hs Pr Pc Er Ec with
    | none => False
    | some (Pr1, Pc1, Er1, Ec1) => StateInv P s w Pr1 Pc1 Er1 Ec1 := by
  obtain ⟨hmem, _, hPA, hQU, hdisjPQ, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨hPU, hsI⟩ := Finset.mem_product.mp hmem
  have hPU' : P ⊆ UGK := Finset.mem_powerset.mp hPU
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hdisjPE : Disjoint P (EGK P s) := Finset.disjoint_left.mpr fun x hxP hxE =>
    (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hxP))
  have hdisjQE : Disjoint (QGK P s) (EGK P s) := Finset.disjoint_left.mpr fun x hxQ hxE =>
    (Finset.mem_sdiff.mp hxE).2 (Finset.mem_union_right _ hxQ)
  have hforbE_le : Nat.lor Pr (shiftMask Pr hs) ≤ maskAll :=
    lor_le_maskAll hinv.Pr_le (shiftMask_le_maskAll hinv.Pr_le hs)
  have hno_forbE : ∀ k ≤ 120, k ∈ halfSet (suppGK P s w) →
      ¬ testBit (Nat.lor Pr (shiftMask Pr hs)) k = true := by
    intro k hk hkS hbit
    have hkE : fromHalf k ∈ EGK P s := (Finset.mem_filter.mp ((mem_halfSet_iff hSU).mp hkS)).1
    rw [testBit_lor, Bool.or_eq_true] at hbit
    rcases hbit with h1 | h2
    · exact Finset.disjoint_left.mp hdisjPE ((mem_halfSet_iff hPU').mp (hinv.Pr_sub k hk h1)) hkE
    · rw [testBit_shiftMask_iff hinv.Pr_le hk] at h2
      obtain ⟨j, hj, hkeq, htj⟩ := h2
      have hjP : fromHalf j ∈ P := (mem_halfSet_iff hPU').mp (hinv.Pr_sub j hj htj)
      have hcast := toNat_add_s_eq (hPU' hjP) hsI
      have hqEq : ((fromHalf j : ℤ) + s).toNat = fromHalf k := by unfold fromHalf at hcast ⊢; omega
      have hkQ : fromHalf k ∈ QGK P s := by
        rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hjP
      exact Finset.disjoint_left.mp hdisjQE hkQ hkE
  have hforbP_le : Nat.lor (Nat.lor Er (shiftMask Er (-hs)))
      (Nat.lor (shiftMask Pr hs) (shiftMask Pr (-hs))) ≤ maskAll :=
    lor_le_maskAll (lor_le_maskAll hinv.Er_le (shiftMask_le_maskAll hinv.Er_le (-hs)))
      (lor_le_maskAll (shiftMask_le_maskAll hinv.Pr_le hs) (shiftMask_le_maskAll hinv.Pr_le (-hs)))
  have hno_forbP : ∀ k ≤ 120, k ∈ halfSet P →
      ¬ testBit (Nat.lor (Nat.lor Er (shiftMask Er (-hs)))
        (Nat.lor (shiftMask Pr hs) (shiftMask Pr (-hs)))) k = true := by
    intro k hk hkP hbit
    have hkP' : fromHalf k ∈ P := (mem_halfSet_iff hPU').mp hkP
    rw [testBit_lor, Bool.or_eq_true, testBit_lor, Bool.or_eq_true, testBit_lor, Bool.or_eq_true] at hbit
    rcases hbit with (h1 | h2) | (h3 | h4)
    · have hkE : fromHalf k ∈ EGK P s :=
        (Finset.mem_filter.mp ((mem_halfSet_iff hSU).mp (hinv.Er_sub k hk h1))).1
      exact Finset.disjoint_left.mp hdisjPE hkP' hkE
    · rw [testBit_shiftMask_iff hinv.Er_le hk] at h2
      obtain ⟨j, hj, hkeq, htj⟩ := h2
      have hjE : fromHalf j ∈ EGK P s :=
        (Finset.mem_filter.mp ((mem_halfSet_iff hSU).mp (hinv.Er_sub j hj htj))).1
      have hcast := toNat_add_s_eq (hPU' hkP') hsI
      have hqEq : ((fromHalf k : ℤ) + s).toNat = fromHalf j := by unfold fromHalf at hcast ⊢; omega
      have hjQ : fromHalf j ∈ QGK P s := by
        rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hkP'
      exact Finset.disjoint_left.mp hdisjQE hjQ hjE
    · rw [testBit_shiftMask_iff hinv.Pr_le hk] at h3
      obtain ⟨j, hj, hkeq, htj⟩ := h3
      have hjP : fromHalf j ∈ P := (mem_halfSet_iff hPU').mp (hinv.Pr_sub j hj htj)
      have hcast := toNat_add_s_eq (hPU' hjP) hsI
      have hqEq : ((fromHalf j : ℤ) + s).toNat = fromHalf k := by unfold fromHalf at hcast ⊢; omega
      have hkQ : fromHalf k ∈ QGK P s := by
        rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hjP
      exact Finset.disjoint_left.mp hdisjPQ hkP' hkQ
    · rw [testBit_shiftMask_iff hinv.Pr_le hk] at h4
      obtain ⟨j, hj, hkeq, htj⟩ := h4
      have hjP : fromHalf j ∈ P := (mem_halfSet_iff hPU').mp (hinv.Pr_sub j hj htj)
      have hcast := toNat_add_s_eq (hPU' hkP') hsI
      have hqEq : ((fromHalf k : ℤ) + s).toNat = fromHalf j := by unfold fromHalf at hcast ⊢; omega
      have hjQ : fromHalf j ∈ QGK P s := by
        rw [QGK_eq_image, ← hqEq]; exact Finset.mem_image_of_mem _ hkP'
      exact Finset.disjoint_left.mp hdisjPQ hjP hjQ
  unfold cleanForb
  dsimp only
  split_ifs with h1 h2 h3
  · obtain ⟨k, hk, hEr, hForb⟩ := (land_ne_zero_iff hinv.Er_le hforbE_le).mp h1
    exact hno_forbE k hk (hinv.Er_sub k hk hEr) hForb
  · obtain ⟨k, hk, hPr, hForb⟩ := (land_ne_zero_iff hinv.Pr_le hforbP_le).mp h2
    exact hno_forbP k hk (hinv.Pr_sub k hk hPr) hForb
  · simp only [Bool.or_eq_true] at h3
    have hPc1_le := maskSub_le_maskAll (b := Nat.lor (Nat.lor Er (shiftMask Er (-hs)))
      (Nat.lor (shiftMask Pr hs) (shiftMask Pr (-hs)))) hinv.Pc_le
    have hEc1_le := maskSub_le_maskAll (b := Nat.lor Pr (shiftMask Pr hs)) hinv.Ec_le
    have hP_sub1 : ∀ b ∈ halfSet P, testBit (maskSub Pc (Nat.lor (Nat.lor Er (shiftMask Er (-hs)))
        (Nat.lor (shiftMask Pr hs) (shiftMask Pr (-hs))))) b = true := fun b hb => by
      have hle := halfSet_le_120 hPU' hb
      rw [testBit_maskSub hforbP_le hle, hinv.hP_sub b hb, Bool.true_and, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (hno_forbP b hle hb)
    have hS_sub1 : ∀ b ∈ halfSet (suppGK P s w),
        testBit (maskSub Ec (Nat.lor Pr (shiftMask Pr hs))) b = true := fun b hb => by
      have hle := halfSet_le_120 hSU hb
      rw [testBit_maskSub hforbE_le hle, hinv.hS_sub b hb, Bool.true_and, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (hno_forbE b hle hb)
    rcases h3 with (h3a | h3b) | h3c
    · have hne : ¬ (maskSub Pr (maskSub Pc (Nat.lor (Nat.lor Er (shiftMask Er (-hs)))
          (Nat.lor (shiftMask Pr hs) (shiftMask Pr (-hs))))) == 0) = true := by
        simpa [bne] using h3a
      apply hne
      rw [maskSub_eq_zero_iff hinv.Pr_le hPc1_le]
      intro k hk hPrk; exact hP_sub1 k (hinv.Pr_sub k hk hPrk)
    · have hne : ¬ (maskSub Er (maskSub Ec (Nat.lor Pr (shiftMask Pr hs))) == 0) = true := by
        simpa [bne] using h3b
      apply hne
      rw [maskSub_eq_zero_iff hinv.Er_le hEc1_le]
      intro k hk hErk; exact hS_sub1 k (hinv.Er_sub k hk hErk)
    · obtain ⟨a, ha⟩ := hPA
      obtain ⟨haP, haA⟩ := Finset.mem_inter.mp ha
      obtain ⟨ha', hale, rfl, hbitA⟩ := mem_AGK_inter_UGK_iff.mp ⟨haA, hPU' haP⟩
      have hbitPc1 := hP_sub1 ha' ((mem_halfSet_iff hPU').mpr haP)
      exact (land_eq_zero_iff hPc1_le maskA_le).mp h3c ha' hale ⟨hbitPc1, hbitA⟩
  · refine ⟨hinv.Pr_le, maskSub_le_maskAll hinv.Pc_le, hinv.Er_le, maskSub_le_maskAll hinv.Ec_le,
      hinv.Pr_sub, ?_, hinv.Er_sub, ?_⟩
    · intro b hb
      have hle := halfSet_le_120 hPU' hb
      rw [testBit_maskSub hforbP_le hle, hinv.hP_sub b hb, Bool.true_and, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (hno_forbP b hle hb)
    · intro b hb
      have hle := halfSet_le_120 hSU hb
      rw [testBit_maskSub hforbE_le hle, hinv.hS_sub b hb, Bool.true_and, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (hno_forbE b hle hb)

/-! ## Section 3: `asymScanFast` Soundness -/

private lemma sound_asymSyncE {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ}
    (hEne : (halfSet (suppGK P s w)).Nonempty)
    {Pr Pc Er Ec k : Nat} (hinv : StateInv P s w Pr Pc Er Ec)
    (hweq : hwFn P s w (((halfSet (suppGK P s w)).min' hEne : ℤ) + (k : ℤ)) =
            hwFn P s w (((halfSet (suppGK P s w)).max' hEne : ℤ) - (k : ℤ))) :
    match asymSyncE ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne) k Er Ec with
    | none => False
    | some (Er1, Ec1) => StateInv P s w Pr Pc Er1 Ec1 := by
  set hd0 := (halfSet (suppGK P s w)).min' hEne
  set hd1 := (halfSet (suppGK P s w)).max' hEne
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hd1_le : hd1 ≤ 120 := halfSet_le_120 hSU (Finset.max'_mem _ _)
  unfold asymSyncE
  dsimp only
  by_cases hgt : hd0 + k > hd1
  · simp only [hgt, ↓reduceIte]; exact hinv
  · simp only [hgt, ↓reduceIte]
    have hxa_le : hd0 + k ≤ 120 := by omega
    have hxb_le : hd1 - k ≤ 120 := by omega
    have hiffS : (hd0 + k ∈ halfSet (suppGK P s w)) ↔ (hd1 - k ∈ halfSet (suppGK P s w)) := by
      have hpos_iff : ∀ x : Nat, x ∈ halfSet (suppGK P s w) ↔ 0 < hwFn P s w (x : ℤ) := fun x => by
        rw [mem_halfSet_iff hSU, hwFn_eq_wExt]
        constructor
        · intro hx; obtain ⟨hxE, hxw⟩ := Finset.mem_filter.mp hx; simp [hxE, hxw]
        · intro hpos; split_ifs at hpos with hxE
          · exact Finset.mem_filter.mpr ⟨hxE, hpos⟩
          · linarith
      rw [hpos_iff, hpos_iff]
      have h1 : ((hd0 + k : Nat) : ℤ) = (hd0 : ℤ) + (k : ℤ) := by push_cast; ring
      have h2 : ((hd1 - k : Nat) : ℤ) = (hd1 : ℤ) - (k : ℤ) := by omega
      rw [h1, h2, hweq]
    have hbit_eq : ∀ m b, m ≤ maskAll → b ≤ 120 →
        ((Nat.land m (Nat.shiftLeft 1 b) != 0) = true ↔ testBit m b = true) := fun m b hm hb => by
      rw [land_ne_zero_iff hm (shiftLeft_one_le_maskAll hb)]
      constructor
      · rintro ⟨j, _, hmj, hjb⟩
        have heq : b = j := testBit_shiftLeft_one_true.mp hjb
        rwa [heq]
      · intro hmb; exact ⟨b, hb, hmb, testBit_shiftLeft_one_true.mpr rfl⟩
    set bxa := Nat.shiftLeft 1 (hd0 + k)
    set bxb := Nat.shiftLeft 1 (hd1 - k)
    have hbxa_le : bxa ≤ maskAll := shiftLeft_one_le_maskAll hxa_le
    have hbxb_le : bxb ≤ maskAll := shiftLeft_one_le_maskAll hxb_le
    have hxaC_iff : (Nat.land Ec bxa != 0) = true ↔ testBit Ec (hd0 + k) = true :=
      hbit_eq Ec (hd0 + k) hinv.Ec_le hxa_le
    have hxbC_iff : (Nat.land Ec bxb != 0) = true ↔ testBit Ec (hd1 - k) = true :=
      hbit_eq Ec (hd1 - k) hinv.Ec_le hxb_le
    have hxaR_iff : (Nat.land Er bxa != 0) = true ↔ testBit Er (hd0 + k) = true :=
      hbit_eq Er (hd0 + k) hinv.Er_le hxa_le
    have hxbR_iff : (Nat.land Er bxb != 0) = true ↔ testBit Er (hd1 - k) = true :=
      hbit_eq Er (hd1 - k) hinv.Er_le hxb_le
    split_ifs with c1 c2 c3 c4 c5 c6 c7 c8
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c1
      have hnotA : hd0 + k ∉ halfSet (suppGK P s w) := fun hm => by
        have := hxaC_iff.mpr (hinv.hS_sub _ hm); rw [c1.1] at this; exact Bool.false_ne_true this
      have hB : hd1 - k ∈ halfSet (suppGK P s w) := hinv.Er_sub _ hxb_le (hxbR_iff.mp c2)
      exact hnotA (hiffS.mpr hB)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c1
      have hnotA : hd0 + k ∉ halfSet (suppGK P s w) := fun hm => by
        have := hxaC_iff.mpr (hinv.hS_sub _ hm); rw [c1.1] at this; exact Bool.false_ne_true this
      have hnotB : hd1 - k ∉ halfSet (suppGK P s w) := fun hm => hnotA (hiffS.mpr hm)
      refine ⟨hinv.Pr_le, hinv.Pc_le, hinv.Er_le, maskSub_le_maskAll hinv.Ec_le,
        hinv.Pr_sub, hinv.hP_sub, hinv.Er_sub, fun x hx => ?_⟩
      have hxle := halfSet_le_120 hSU hx
      rw [testBit_maskSub hbxb_le hxle, hinv.hS_sub x hx, Bool.true_and, Bool.not_eq_true',
          testBit_shiftLeft_one]
      have hne : hd1 - k ≠ x := fun heq => hnotB (heq ▸ hx)
      simp [hne]
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c3
      have hnotB : hd1 - k ∉ halfSet (suppGK P s w) := fun hm => by
        have := hxbC_iff.mpr (hinv.hS_sub _ hm); rw [c3.1] at this; exact Bool.false_ne_true this
      have hA : hd0 + k ∈ halfSet (suppGK P s w) := hinv.Er_sub _ hxa_le (hxaR_iff.mp c4)
      exact hnotB (hiffS.mp hA)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c3
      have hnotB : hd1 - k ∉ halfSet (suppGK P s w) := fun hm => by
        have := hxbC_iff.mpr (hinv.hS_sub _ hm); rw [c3.1] at this; exact Bool.false_ne_true this
      have hnotA : hd0 + k ∉ halfSet (suppGK P s w) := fun hm => hnotB (hiffS.mp hm)
      refine ⟨hinv.Pr_le, hinv.Pc_le, hinv.Er_le, maskSub_le_maskAll hinv.Ec_le,
        hinv.Pr_sub, hinv.hP_sub, hinv.Er_sub, fun x hx => ?_⟩
      have hxle := halfSet_le_120 hSU hx
      rw [testBit_maskSub hbxa_le hxle, hinv.hS_sub x hx, Bool.true_and, Bool.not_eq_true',
          testBit_shiftLeft_one]
      have hne : hd0 + k ≠ x := fun heq => hnotA (heq ▸ hx)
      simp [hne]
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c5 c6
      have hA : hd0 + k ∈ halfSet (suppGK P s w) := hinv.Er_sub _ hxa_le (hxaR_iff.mp c5.1)
      have hB : hd1 - k ∈ halfSet (suppGK P s w) := hiffS.mp hA
      have := hxbC_iff.mpr (hinv.hS_sub _ hB); rw [c6] at this; exact Bool.false_ne_true this
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c5
      have hA : hd0 + k ∈ halfSet (suppGK P s w) := hinv.Er_sub _ hxa_le (hxaR_iff.mp c5.1)
      have hB : hd1 - k ∈ halfSet (suppGK P s w) := hiffS.mp hA
      refine ⟨hinv.Pr_le, hinv.Pc_le, lor_le_maskAll hinv.Er_le hbxb_le, hinv.Ec_le,
        hinv.Pr_sub, hinv.hP_sub, fun x hx hbit => ?_, hinv.hS_sub⟩
      rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true] at hbit
      rcases hbit with h1 | rfl
      · exact hinv.Er_sub x hx h1
      · exact hB
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c7 c8
      have hB : hd1 - k ∈ halfSet (suppGK P s w) := hinv.Er_sub _ hxb_le (hxbR_iff.mp c7.1)
      have hA : hd0 + k ∈ halfSet (suppGK P s w) := hiffS.mpr hB
      have := hxaC_iff.mpr (hinv.hS_sub _ hA); rw [c8] at this; exact Bool.false_ne_true this
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at c7
      have hB : hd1 - k ∈ halfSet (suppGK P s w) := hinv.Er_sub _ hxb_le (hxbR_iff.mp c7.1)
      have hA : hd0 + k ∈ halfSet (suppGK P s w) := hiffS.mpr hB
      refine ⟨hinv.Pr_le, hinv.Pc_le, lor_le_maskAll hinv.Er_le hbxa_le, hinv.Ec_le,
        hinv.Pr_sub, hinv.hP_sub, fun x hx hbit => ?_, hinv.hS_sub⟩
      rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true] at hbit
      rcases hbit with h1 | rfl
      · exact hinv.Er_sub x hx h1
      · exact hA
    · exact hinv

private lemma sound_asymStep {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty)
    {k Pr Pc Er Ec : Nat} (hinv : StateInv P s w Pr Pc Er Ec)
    (hpre : ∀ j < k, (halfSet P).min' hPne + j ∈ halfSet P ↔ (halfSet P).max' hPne - j ∈ halfSet P) :
    match asymStep ((halfSet P).min' hPne) ((halfSet P).max' hPne)
                   ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
                   k Pr Pc Er Ec with
    | none => False
    | some (true, Pr1, Pc1, Er1, Ec1) => StateInv P s w Pr1 Pc1 Er1 Ec1
    | some (false, Pr1, Pc1, Er1, Ec1) =>
        StateInv P s w Pr1 Pc1 Er1 Ec1 ∧
        (∀ j < k + 1, (halfSet P).min' hPne + j ∈ halfSet P ↔ (halfSet P).max' hPne - j ∈ halfSet P) := by
  set hp0 := (halfSet P).min' hPne
  set hp1 := (halfSet P).max' hPne
  set hd0 := (halfSet (suppGK P s w)).min' hEne
  set hd1 := (halfSet (suppGK P s w)).max' hEne
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hp01 : hp0 ≤ hp1 := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hp1_le : hp1 ≤ 120 := halfSet_le_120 hPU (Finset.max'_mem _ _)
  have hd1_le : hd1 ≤ 120 := halfSet_le_120 hSU (Finset.max'_mem _ _)
  obtain ⟨hsum_eq, hd_eq, hd0_pos⟩ := half_min_max_eq ht hs_eq hval hPne hEne
  have hd_eq' : hwFn P s w (hd0 : ℤ) = hwFn P s w (hd1 : ℤ) := hd_eq
  have hd0_pos' : 0 < hwFn P s w (hd0 : ℤ) := hd0_pos
  have hd1_pos' : 0 < hwFn P s w (hd1 : ℤ) := hd_eq' ▸ hd0_pos'
  unfold asymStep
  dsimp only
  by_cases hgt : hp0 + k > hp1 - k
  · simp only [hgt, ↓reduceIte]
    apply not_symmetric_P ht hs_eq hval h1 hfrac hmin hPne hEne
    intro m hm
    by_cases hmk : m < k
    · exact hpre m hmk
    · have hlt : hp1 - hp0 - m < k := by omega
      have hsym := hpre (hp1 - hp0 - m) hlt
      have h1' : hp0 + (hp1 - hp0 - m) = hp1 - m := by omega
      have h2' : hp1 - (hp1 - hp0 - m) = hp0 + m := by omega
      rw [h1', h2'] at hsym
      exact hsym.symm
  · simp only [hgt, ↓reduceIte]
    have hk_le : k ≤ hp1 - hp0 := by omega
    have ha_le : hp0 + k ≤ 120 := by omega
    have hb_le : hp1 - k ≤ 120 := by omega
    obtain ⟨_, hstep_eq⟩ := half_sym_prefix_and_step ht hs_eq hval hPne hEne k hk_le hpre
    have hstep : hwFn P s w ((hd0 : ℤ) + (k : ℤ)) +
        (if hp1 - k ∈ halfSet P then hwFn P s w (hd0 : ℤ) else 0) =
        hwFn P s w ((hd1 : ℤ) - (k : ℤ)) +
        (if hp0 + k ∈ halfSet P then hwFn P s w (hd1 : ℤ) else 0) := hstep_eq
    have hbit_eq : ∀ m b, m ≤ maskAll → b ≤ 120 →
        ((Nat.land m (Nat.shiftLeft 1 b) != 0) = true ↔ testBit m b = true) := fun m b hm hb => by
      rw [land_ne_zero_iff hm (shiftLeft_one_le_maskAll hb)]
      constructor
      · rintro ⟨j, _, hmj, hjb⟩; rwa [testBit_shiftLeft_one_true.mp hjb]
      · intro hmb; exact ⟨b, hb, hmb, testBit_shiftLeft_one_true.mpr rfl⟩
    have hbit_zero : ∀ m b, m ≤ maskAll → b ≤ 120 →
        ((Nat.land m (Nat.shiftLeft 1 b) == 0) = true ↔ testBit m b = false) := fun m b hm hb => by
      rw [land_eq_zero_iff hm (shiftLeft_one_le_maskAll hb)]
      constructor
      · intro h
        exact Bool.eq_false_iff.mpr fun hmb => h b hb ⟨hmb, testBit_shiftLeft_one_true.mpr rfl⟩
      · rintro hmb j _ ⟨hmj, hjb⟩
        rw [← testBit_shiftLeft_one_true.mp hjb, hmb] at hmj
        exact Bool.false_ne_true hmj
    have haIn_imp : (Nat.land Pr (Nat.shiftLeft 1 (hp0 + k)) != 0) = true → hp0 + k ∈ halfSet P := fun h =>
      hinv.Pr_sub _ ha_le ((hbit_eq Pr (hp0 + k) hinv.Pr_le ha_le).mp h)
    have haOut_imp : (Nat.land Pc (Nat.shiftLeft 1 (hp0 + k)) == 0) = true → hp0 + k ∉ halfSet P := fun h hm => by
      have := (hbit_zero Pc (hp0 + k) hinv.Pc_le ha_le).mp h
      rw [hinv.hP_sub _ hm] at this; exact Bool.noConfusion this
    have hbIn_imp : (Nat.land Pr (Nat.shiftLeft 1 (hp1 - k)) != 0) = true → hp1 - k ∈ halfSet P := fun h =>
      hinv.Pr_sub _ hb_le ((hbit_eq Pr (hp1 - k) hinv.Pr_le hb_le).mp h)
    have hbOut_imp : (Nat.land Pc (Nat.shiftLeft 1 (hp1 - k)) == 0) = true → hp1 - k ∉ halfSet P := fun h hm => by
      have := (hbit_zero Pc (hp1 - k) hinv.Pc_le hb_le).mp h
      rw [hinv.hP_sub _ hm] at this; exact Bool.noConfusion this
    have hweq_of_iff : (hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P) →
        hwFn P s w ((hd0 : ℤ) + (k : ℤ)) = hwFn P s w ((hd1 : ℤ) - (k : ℤ)) := fun hiff => by
      simp only [hiff, hd_eq'] at hstep; linarith
    have hpre_succ : (hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P) →
        ∀ j < k + 1, hp0 + j ∈ halfSet P ↔ hp1 - j ∈ halfSet P := fun hiff j hj => by
      by_cases hjk : j < k
      · exact hpre j hjk
      · have heq : j = k := by omega
        subst heq; exact hiff
    have hAB_prop : (hp0 + k ∈ halfSet P ∧ hp1 - k ∉ halfSet P) →
        hd0 + k ∈ halfSet (suppGK P s w) ∧ hd0 + k < hd1 ∧ 2 * (hd0 + k) ≠ hd0 + hd1 := by
      rintro ⟨hA, hNB⟩
      simp only [hA, hNB, ↓reduceIte, add_zero] at hstep
      have hnn : 0 ≤ hwFn P s w ((hd1 : ℤ) - (k : ℤ)) := hwFn_nonneg (fun x h => (hval.1 x h).1) _
      have hpos : 0 < hwFn P s w ((hd0 : ℤ) + (k : ℤ)) := by linarith
      have hmemS : hd0 + k ∈ halfSet (suppGK P s w) := by
        rw [mem_halfSet_iff hSU]
        have hcast : ((hd0 + k : Nat) : ℤ) = (hd0 : ℤ) + (k : ℤ) := by push_cast; ring
        rw [← hcast, hwFn_eq_wExt] at hpos
        split_ifs at hpos with hE
        · exact Finset.mem_filter.mpr ⟨hE, hpos⟩
        · linarith
      have hle_d1 : hd0 + k ≤ hd1 := Finset.le_max' _ _ hmemS
      have hne_d1 : hd0 + k ≠ hd1 := fun heq => by
        have h1' : (hd0 : ℤ) + (k : ℤ) = (hd1 : ℤ) := by omega
        have h2' : (hd1 : ℤ) - (k : ℤ) = (hd0 : ℤ) := by omega
        rw [h1', h2'] at hstep; linarith
      have hne_mid : 2 * (hd0 + k) ≠ hd0 + hd1 := fun heq => by
        have h1' : (hd0 : ℤ) + (k : ℤ) = (hd1 : ℤ) - (k : ℤ) := by omega
        rw [h1'] at hstep; linarith
      exact ⟨hmemS, by omega, hne_mid⟩
    have hBA_prop : (hp1 - k ∈ halfSet P ∧ hp0 + k ∉ halfSet P) →
        hd1 - k ∈ halfSet (suppGK P s w) ∧ k < hd1 - hd0 ∧ 2 * (hd1 - k) ≠ hd0 + hd1 := by
      rintro ⟨hB, hNA⟩
      simp only [hB, hNA, ↓reduceIte, add_zero] at hstep
      have hnn : 0 ≤ hwFn P s w ((hd0 : ℤ) + (k : ℤ)) := hwFn_nonneg (fun x h => (hval.1 x h).1) _
      have hpos : 0 < hwFn P s w ((hd1 : ℤ) - (k : ℤ)) := by linarith
      have hk_le_d1 : k ≤ hd1 := by
        by_contra hlt; push Not at hlt
        have hz : hwFn P s w ((hd1 : ℤ) - (k : ℤ)) = 0 := by
          unfold hwFn wExt; split_ifs with h0
          · exfalso
            obtain ⟨hx', _, hxeq, _⟩ := mem_UGK_iff.mp (Finset.mem_sdiff.mp h0.2).1
            unfold fromHalf at hxeq; omega
          · rfl
        linarith
      have hmemS : hd1 - k ∈ halfSet (suppGK P s w) := by
        rw [mem_halfSet_iff hSU]
        have hcast : ((hd1 - k : Nat) : ℤ) = (hd1 : ℤ) - (k : ℤ) := by omega
        rw [← hcast, hwFn_eq_wExt] at hpos
        split_ifs at hpos with hE
        · exact Finset.mem_filter.mpr ⟨hE, hpos⟩
        · linarith
      have hge_d0 : hd0 ≤ hd1 - k := Finset.min'_le _ _ hmemS
      have hne_d0 : hd1 - k ≠ hd0 := fun heq => by
        have h1' : (hd1 : ℤ) - (k : ℤ) = (hd0 : ℤ) := by omega
        have h2' : (hd0 : ℤ) + (k : ℤ) = (hd1 : ℤ) := by omega
        rw [h1', h2'] at hstep; linarith
      have hne_mid : 2 * (hd1 - k) ≠ hd0 + hd1 := fun heq => by
        have h1' : (hd0 : ℤ) + (k : ℤ) = (hd1 : ℤ) - (k : ℤ) := by omega
        rw [h1'] at hstep; linarith
      exact ⟨hmemS, by omega, hne_mid⟩
    set aIn := (Nat.land Pr (Nat.shiftLeft 1 (hp0 + k)) != 0)
    set aOut := (Nat.land Pc (Nat.shiftLeft 1 (hp0 + k)) == 0)
    set bIn := (Nat.land Pr (Nat.shiftLeft 1 (hp1 - k)) != 0)
    set bOut := (Nat.land Pc (Nat.shiftLeft 1 (hp1 - k)) == 0)
    by_cases hsame : ((aIn && bIn) || (aOut && bOut)) = true
    · rw [ite_eq_left hsame]
      have hiff : hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hsame
        rcases hsame with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact ⟨fun _ => hbIn_imp h2', fun _ => haIn_imp h1'⟩
        · exact ⟨fun h => absurd h (haOut_imp h1'), fun h => absurd h (hbOut_imp h2')⟩
      have hsync := sound_asymSyncE hEne hinv (hweq_of_iff hiff)
      cases hsres : asymSyncE hd0 hd1 k Er Ec with
      | none => rw [hsres] at hsync; exact hsync
      | some p =>
        rw [hsres] at hsync
        exact ⟨hsync, hpre_succ hiff⟩
    · rw [ite_eq_right hsame]
      set xa := hd0 + k
      set xb := hd1 - k
      set bxa := if xa ≤ 120 then Nat.shiftLeft 1 xa else 0
      set bxb := if k ≤ hd1 && xb ≤ 120 then Nat.shiftLeft 1 xb else 0
      set canAB := (!aOut) && (!bIn) && (Nat.land Ec bxa != 0) && (xa < hd1) && (2 * xa != hd0 + hd1)
      set canBA := (!bOut) && (!aIn) && (Nat.land Ec bxb != 0) && (k < hd1 - hd0) && (2 * xb != hd0 + hd1)
      have hcanAB_of : (hp0 + k ∈ halfSet P ∧ hp1 - k ∉ halfSet P) → canAB = true := fun h => by
        obtain ⟨hS, hlt, hmid⟩ := hAB_prop h
        have hxa_le : xa ≤ 120 := by omega
        have h1' : aOut = false := Bool.eq_false_iff.mpr fun hc => haOut_imp hc h.1
        have h2' : bIn = false := Bool.eq_false_iff.mpr fun hc => h.2 (hbIn_imp hc)
        have h3' : (Nat.land Ec bxa != 0) = true := by
          dsimp only [bxa]; simp only [hxa_le, ↓reduceIte]
          exact (hbit_eq Ec xa hinv.Ec_le hxa_le).mpr (hinv.hS_sub xa hS)
        simp only [canAB, h1', h2', h3', Bool.not_false, Bool.and_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        exact ⟨hlt, hmid⟩
      have hcanBA_of : (hp1 - k ∈ halfSet P ∧ hp0 + k ∉ halfSet P) → canBA = true := fun h => by
        obtain ⟨hS, hlt, hmid⟩ := hBA_prop h
        have hk_le' : k ≤ hd1 := by omega
        have hxb_le : xb ≤ 120 := by omega
        have h1' : bOut = false := Bool.eq_false_iff.mpr fun hc => hbOut_imp hc h.1
        have h2' : aIn = false := Bool.eq_false_iff.mpr fun hc => h.2 (haIn_imp hc)
        have h3' : (Nat.land Ec bxb != 0) = true := by
          dsimp only [bxb]; simp only [hk_le', hxb_le, decide_true, Bool.and_self, ↓reduceIte]
          exact (hbit_eq Ec xb hinv.Ec_le hxb_le).mpr (hinv.hS_sub xb hS)
        simp only [canBA, h1', h2', h3', Bool.not_false, Bool.and_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        exact ⟨hlt, hmid⟩
      by_cases h10 : (aIn && bOut) = true
      · rw [ite_eq_left h10]
        simp only [Bool.and_eq_true] at h10
        have hAB : hp0 + k ∈ halfSet P ∧ hp1 - k ∉ halfSet P := ⟨haIn_imp h10.1, hbOut_imp h10.2⟩
        have hcab := hcanAB_of hAB
        simp only [hcab, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hS, hlt, _⟩ := hAB_prop hAB
        have hxa_le : xa ≤ 120 := by omega
        have hbxa_eq : bxa = Nat.shiftLeft 1 xa := by dsimp only [bxa]; simp [hxa_le]
        refine ⟨hinv.Pr_le, hinv.Pc_le, lor_le_maskAll hinv.Er_le (hbxa_eq ▸ shiftLeft_one_le_maskAll hxa_le),
          hinv.Ec_le, hinv.Pr_sub, hinv.hP_sub, fun x hx hbit => ?_, hinv.hS_sub⟩
        rw [testBit_lor, Bool.or_eq_true, hbxa_eq, testBit_shiftLeft_one_true] at hbit
        rcases hbit with h1' | rfl
        · exact hinv.Er_sub x hx h1'
        · exact hS
      · rw [ite_eq_right h10]
        by_cases h01 : (bIn && aOut) = true
        · rw [ite_eq_left h01]
          simp only [Bool.and_eq_true] at h01
          have hBA : hp1 - k ∈ halfSet P ∧ hp0 + k ∉ halfSet P := ⟨hbIn_imp h01.1, haOut_imp h01.2⟩
          have hcba := hcanBA_of hBA
          simp only [hcba, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hS, hlt, _⟩ := hBA_prop hBA
          have hxb_le : xb ≤ 120 := by omega
          have hk_le' : k ≤ hd1 := by omega
          have hbxb_eq : bxb = Nat.shiftLeft 1 xb := by dsimp only [bxb]; simp [hk_le', hxb_le]
          refine ⟨hinv.Pr_le, hinv.Pc_le, lor_le_maskAll hinv.Er_le (hbxb_eq ▸ shiftLeft_one_le_maskAll hxb_le),
            hinv.Ec_le, hinv.Pr_sub, hinv.hP_sub, fun x hx hbit => ?_, hinv.hS_sub⟩
          rw [testBit_lor, Bool.or_eq_true, hbxb_eq, testBit_shiftLeft_one_true] at hbit
          rcases hbit with h1' | rfl
          · exact hinv.Er_sub x hx h1'
          · exact hS
        · rw [ite_eq_right h01]
          have hinv1 : StateInv P s w
              (if (!canAB && aIn) = true then Nat.lor Pr (Nat.shiftLeft 1 (hp1 - k)) else Pr)
              (if (!canAB && bOut) = true then maskSub Pc (Nat.shiftLeft 1 (hp0 + k)) else Pc)
              Er Ec := by
            have hnotAB : (!canAB) = true → ¬ (hp0 + k ∈ halfSet P ∧ hp1 - k ∉ halfSet P) := fun hc h => by
              rw [hcanAB_of h] at hc; exact Bool.false_ne_true hc
            refine ⟨?_, ?_, hinv.Er_le, hinv.Ec_le, ?_, ?_, hinv.Er_sub, hinv.hS_sub⟩
            · split_ifs
              · exact lor_le_maskAll hinv.Pr_le (shiftLeft_one_le_maskAll hb_le)
              · exact hinv.Pr_le
            · split_ifs
              · exact maskSub_le_maskAll hinv.Pc_le
              · exact hinv.Pc_le
            · intro x hx hbit
              split_ifs at hbit with hc
              · rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true] at hbit
                rcases hbit with h1' | rfl
                · exact hinv.Pr_sub x hx h1'
                · simp only [Bool.and_eq_true] at hc
                  by_contra hnb
                  exact hnotAB hc.1 ⟨haIn_imp hc.2, hnb⟩
              · exact hinv.Pr_sub x hx hbit
            · intro x hx
              split_ifs with hc
              · simp only [Bool.and_eq_true] at hc
                have hxle := halfSet_le_120 hPU hx
                rw [testBit_maskSub (shiftLeft_one_le_maskAll ha_le) hxle, hinv.hP_sub x hx,
                    Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
                have hne : hp0 + k ≠ x := fun heq => hnotAB hc.1 ⟨heq ▸ hx, hbOut_imp hc.2⟩
                simp [hne]
              · exact hinv.hP_sub x hx
          set Pr1 := if (!canAB && aIn) = true then Nat.lor Pr (Nat.shiftLeft 1 (hp1 - k)) else Pr
          set Pc1 := if (!canAB && bOut) = true then maskSub Pc (Nat.shiftLeft 1 (hp0 + k)) else Pc
          have hinv2 : StateInv P s w
              (if (!canBA && bIn) = true then Nat.lor Pr1 (Nat.shiftLeft 1 (hp0 + k)) else Pr1)
              (if (!canBA && aOut) = true then maskSub Pc1 (Nat.shiftLeft 1 (hp1 - k)) else Pc1)
              Er Ec := by
            have hnotBA : (!canBA) = true → ¬ (hp1 - k ∈ halfSet P ∧ hp0 + k ∉ halfSet P) := fun hc h => by
              rw [hcanBA_of h] at hc; exact Bool.false_ne_true hc
            refine ⟨?_, ?_, hinv1.Er_le, hinv1.Ec_le, ?_, ?_, hinv1.Er_sub, hinv1.hS_sub⟩
            · split_ifs
              · exact lor_le_maskAll hinv1.Pr_le (shiftLeft_one_le_maskAll ha_le)
              · exact hinv1.Pr_le
            · split_ifs
              · exact maskSub_le_maskAll hinv1.Pc_le
              · exact hinv1.Pc_le
            · intro x hx hbit
              split_ifs at hbit with hc
              · rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true] at hbit
                rcases hbit with h1' | rfl
                · exact hinv1.Pr_sub x hx h1'
                · simp only [Bool.and_eq_true] at hc
                  by_contra hna
                  exact hnotBA hc.1 ⟨hbIn_imp hc.2, hna⟩
              · exact hinv1.Pr_sub x hx hbit
            · intro x hx
              split_ifs with hc
              · simp only [Bool.and_eq_true] at hc
                have hxle := halfSet_le_120 hPU hx
                rw [testBit_maskSub (shiftLeft_one_le_maskAll hb_le) hxle, hinv1.hP_sub x hx,
                    Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
                have hne : hp1 - k ≠ x := fun heq => hnotBA hc.1 ⟨heq ▸ hx, haOut_imp hc.2⟩
                simp [hne]
              · exact hinv1.hP_sub x hx
          by_cases hboth : ((!canAB) && (!canBA)) = true
          · rw [ite_eq_left hboth]
            simp only [Bool.and_eq_true] at hboth
            have hiff : hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P := by
              constructor
              · intro hA; by_contra hNB
                rw [hcanAB_of ⟨hA, hNB⟩] at hboth; exact Bool.false_ne_true hboth.1
              · intro hB; by_contra hNA
                rw [hcanBA_of ⟨hB, hNA⟩] at hboth; exact Bool.false_ne_true hboth.2
            have hsync := sound_asymSyncE hEne hinv2 (hweq_of_iff hiff)
            cases hsres : asymSyncE hd0 hd1 k Er Ec with
            | none => rw [hsres] at hsync; exact hsync
            | some p =>
              rw [hsres] at hsync
              exact ⟨hsync, hpre_succ hiff⟩
          · rw [ite_eq_right hboth]
            exact hinv2

private lemma sound_asymTree {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty) :
    ∀ d k Pr Pc Er Ec, StateInv P s w Pr Pc Er Ec →
      (∀ j < k, (halfSet P).min' hPne + j ∈ halfSet P ↔ (halfSet P).max' hPne - j ∈ halfSet P) →
      match asymTree ((halfSet P).min' hPne) ((halfSet P).max' hPne)
                     ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
                     d k Pr Pc Er Ec with
      | none => False
      | some (true, _, Pr1, Pc1, Er1, Ec1) => StateInv P s w Pr1 Pc1 Er1 Ec1
      | some (false, k1, Pr1, Pc1, Er1, Ec1) =>
          k1 = k + 2 ^ d ∧ StateInv P s w Pr1 Pc1 Er1 Ec1 ∧
          (∀ j < k1, (halfSet P).min' hPne + j ∈ halfSet P ↔ (halfSet P).max' hPne - j ∈ halfSet P) := by
  intro d
  induction d with
  | zero =>
    intro k Pr Pc Er Ec hinv hpre
    unfold asymTree
    have hs1 := sound_asymStep ht hs_eq hval h1 hfrac hmin hPne hEne hinv hpre
    cases hres : asymStep _ _ _ _ k Pr Pc Er Ec with
    | none => rw [hres] at hs1; exact hs1
    | some val =>
      rw [hres] at hs1
      rcases val with ⟨b, Pr1, Pc1, Er1, Ec1⟩
      cases b
      · exact ⟨rfl, hs1.1, hs1.2⟩
      · exact hs1
  | succ d ih =>
    intro k Pr Pc Er Ec hinv hpre
    unfold asymTree
    have hL := ih k Pr Pc Er Ec hinv hpre
    cases hres1 : asymTree _ _ _ _ d k Pr Pc Er Ec with
    | none => rw [hres1] at hL; exact hL
    | some val =>
      rw [hres1] at hL
      rcases val with ⟨b, k1, Pr1, Pc1, Er1, Ec1⟩
      cases b
      · dsimp only at hL ⊢
        obtain ⟨hk1, hinv1, hpre1⟩ := hL
        have hR := ih k1 Pr1 Pc1 Er1 Ec1 hinv1 hpre1
        cases hres2 : asymTree _ _ _ _ d k1 Pr1 Pc1 Er1 Ec1 with
        | none => rw [hres2] at hR; exact hR
        | some val2 =>
          rw [hres2] at hR
          rcases val2 with ⟨b2, k2, Pr2, Pc2, Er2, Ec2⟩
          cases b2
          · dsimp only at hR ⊢
            obtain ⟨hk2, hinv2, hpre2⟩ := hR
            refine ⟨?_, hinv2, hpre2⟩
            have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
            omega
          · exact hR
      · exact hL

lemma sound_asymScanFast {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    (h1 : ∃ x ∈ EGK P s, w x = 1) (hfrac : ∃ x ∈ EGK P s, 0 < w x ∧ w x < 1)
    (hmin : ∀ v, validGK P s v → (suppGK P s v).Nonempty →
      suppGK P s v ⊆ suppGK P s w → suppGK P s w ⊆ suppGK P s v)
    (hPne : (halfSet P).Nonempty) (hEne : (halfSet (suppGK P s w)).Nonempty)
    {Pr Pc Er Ec : Nat} (hinv : StateInv P s w Pr Pc Er Ec) :
    match asymScanFast ((halfSet P).min' hPne) ((halfSet P).max' hPne)
                       ((halfSet (suppGK P s w)).min' hEne) ((halfSet (suppGK P s w)).max' hEne)
                       Pr Pc Er Ec with
    | none => False
    | some (Pr1, Pc1, Er1, Ec1) => StateInv P s w Pr1 Pc1 Er1 Ec1 := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hp1_le : (halfSet P).max' hPne ≤ 120 := halfSet_le_120 hPU (Finset.max'_mem _ _)
  have hpre1 : ∀ j < 1, (halfSet P).min' hPne + j ∈ halfSet P ↔ (halfSet P).max' hPne - j ∈ halfSet P := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [Finset.min'_mem, Finset.max'_mem]
  have hT := sound_asymTree ht hs_eq hval h1 hfrac hmin hPne hEne 6 1 Pr Pc Er Ec hinv hpre1
  unfold asymScanFast
  cases hres : asymTree _ _ _ _ 6 1 Pr Pc Er Ec with
  | none => rw [hres] at hT; exact hT
  | some val =>
    rw [hres] at hT
    rcases val with ⟨b, k1, Pr1, Pc1, Er1, Ec1⟩
    cases b
    · obtain ⟨hk1, _, hpre65⟩ := hT
      apply not_symmetric_P ht hs_eq hval h1 hfrac hmin hPne hEne
      intro m hm
      by_cases hmk : m < k1
      · exact hpre65 m hmk
      · have hlt : (halfSet P).max' hPne - (halfSet P).min' hPne - m < k1 := by omega
        have hsym := hpre65 _ hlt
        have h1' : (halfSet P).min' hPne + ((halfSet P).max' hPne - (halfSet P).min' hPne - m) =
            (halfSet P).max' hPne - m := by omega
        have h2' : (halfSet P).max' hPne - ((halfSet P).max' hPne - (halfSet P).min' hPne - m) =
            (halfSet P).min' hPne + m := by omega
        rw [h1', h2'] at hsym
        exact hsym.symm
    · exact hT

/-! ## Section 4: `stepRowOp` & `runRowOps` Soundness -/

lemma sound_stepRowOp {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w)
    {Pr Pc Er Ec x p : Nat} (hinv : StateInv P s w Pr Pc Er Ec) :
    match stepRowOp hs Pr Pc Er Ec x p with
    | none => True
    | some none => False
    | some (some (Pr1, Pc1, Er1, Ec1)) => StateInv P s w Pr1 Pc1 Er1 Ec1 := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hSU : suppGK P s w ⊆ UGK := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  unfold stepRowOp
  dsimp only
  by_cases hguard : (x > 120 || p > 120 || 2 * ((x : Int) - (p : Int)) == hs) = true
  · rw [ite_eq_left hguard]; trivial
  · rw [ite_eq_right hguard]
    have hx_le : x ≤ 120 := by
      by_contra hgt; push Not at hgt
      have : (x > 120 || p > 120 || 2 * ((x : Int) - (p : Int)) == hs) = true := by
        simp [hgt]
      exact hguard this
    have hp_le : p ≤ 120 := by
      by_contra hgt; push Not at hgt
      have : (x > 120 || p > 120 || 2 * ((x : Int) - (p : Int)) == hs) = true := by
        simp [hgt]
      exact hguard this
    set sh : Int := (x : Int) - (p : Int) - hs
    set m : Nat := Nat.land Pc (shiftMask Ec sh)
    have hm_le : m ≤ maskAll := land_le_maskAll_left hinv.Pc_le
    have hrow_hit : p ∈ halfSet P → x ∈ halfSet (suppGK P s w) →
        ∃ q ≤ 120, testBit m q = true ∧ q ∈ halfSet P ∧
          ∃ y ≤ 120, y ∈ halfSet (suppGK P s w) ∧ (y : Int) = (q : Int) + (p : Int) + hs - (x : Int) := by
      intro hpP hxS
      obtain ⟨q, hqP, y, hyS, hyeq⟩ := half_row_support ht hs_eq hval hpP hxS
      have hq_le := halfSet_le_120 hPU hqP
      have hy_le := halfSet_le_120 hSU hyS
      have hqm : testBit m q = true := by
        dsimp only [m]
        rw [testBit_land, Bool.and_eq_true]
        refine ⟨hinv.hP_sub q hqP, ?_⟩
        rw [testBit_shiftMask_iff hinv.Ec_le hq_le]
        exact ⟨y, hy_le, by omega, hinv.hS_sub y hyS⟩
      exact ⟨q, hq_le, hqm, hqP, y, hy_le, hyS, hyeq⟩
    have hbit_p : (Nat.land Pr (Nat.shiftLeft 1 p) != 0) = true → p ∈ halfSet P := fun h => by
      obtain ⟨j, hj, hPrj, hjp⟩ := (land_ne_zero_iff hinv.Pr_le (shiftLeft_one_le_maskAll hp_le)).mp h
      exact (testBit_shiftLeft_one_true.mp hjp) ▸ hinv.Pr_sub j hj hPrj
    have hbit_x : (Nat.land Er (Nat.shiftLeft 1 x) != 0) = true → x ∈ halfSet (suppGK P s w) := fun h => by
      obtain ⟨j, hj, hErj, hjx⟩ := (land_ne_zero_iff hinv.Er_le (shiftLeft_one_le_maskAll hx_le)).mp h
      exact (testBit_shiftLeft_one_true.mp hjx) ▸ hinv.Er_sub j hj hErj
    by_cases hm0 : (m == 0) = true
    · rw [ite_eq_left hm0]
      have hm0' : m = 0 := beq_iff_eq.mp hm0
      have hno_both : ¬ (p ∈ halfSet P ∧ x ∈ halfSet (suppGK P s w)) := fun ⟨hpP, hxS⟩ => by
        obtain ⟨q, _, hqm, _, _, _, _, _⟩ := hrow_hit hpP hxS
        rw [hm0', testBit_eq_nat, Nat.zero_testBit] at hqm
        exact Bool.false_ne_true hqm
      split_ifs with h1' h2' h3'
      · simp only [Bool.and_eq_true] at h1'
        exact hno_both ⟨hbit_p h1'.1, hbit_x h1'.2⟩
      · have hxS := hbit_x h2'
        have hnotP : p ∉ halfSet P := fun hpP => hno_both ⟨hpP, hxS⟩
        refine ⟨hinv.Pr_le, maskSub_le_maskAll hinv.Pc_le, hinv.Er_le, hinv.Ec_le,
          hinv.Pr_sub, fun b hb => ?_, hinv.Er_sub, hinv.hS_sub⟩
        have hble := halfSet_le_120 hPU hb
        rw [testBit_maskSub (shiftLeft_one_le_maskAll hp_le) hble, hinv.hP_sub b hb,
            Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
        have hne : p ≠ b := fun heq => hnotP (heq ▸ hb)
        simp [hne]
      · have hpP := hbit_p h3'
        have hnotS : x ∉ halfSet (suppGK P s w) := fun hxS => hno_both ⟨hpP, hxS⟩
        refine ⟨hinv.Pr_le, hinv.Pc_le, hinv.Er_le, maskSub_le_maskAll hinv.Ec_le,
          hinv.Pr_sub, hinv.hP_sub, hinv.Er_sub, fun b hb => ?_⟩
        have hble := halfSet_le_120 hSU hb
        rw [testBit_maskSub (shiftLeft_one_le_maskAll hx_le) hble, hinv.hS_sub b hb,
            Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
        have hne : x ≠ b := fun heq => hnotS (heq ▸ hb)
        simp [hne]
      · trivial
    · rw [ite_eq_right hm0]
      split_ifs with hpow
      · simp only [Bool.and_eq_true] at hpow
        have hm_ne : m ≠ 0 := fun h => hm0 (beq_iff_eq.mpr h)
        have hpow0 : Nat.land m (m - 1) = 0 := beq_iff_eq.mp hpow.1.1
        obtain ⟨q, hq_le, hm_eq⟩ := singleton_mask_unique hm_le hm_ne hpow0
        have hpP := hbit_p hpow.1.2
        have hxS := hbit_x hpow.2
        obtain ⟨q', hq'_le, hq'm, hq'P, y, hy_le, hyS, hyeq⟩ := hrow_hit hpP hxS
        rw [hm_eq, testBit_shiftLeft_one_true] at hq'm
        subst hq'm
        have hshift_eq : shiftMask m ((p : Int) + hs - (x : Int)) = Nat.shiftLeft 1 y := by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k ≤ 120
          · rw [← testBit_eq_nat, ← testBit_eq_nat]
            apply Bool.eq_iff_iff.mpr
            rw [testBit_shiftMask_iff hm_le hk, testBit_shiftLeft_one_true]
            constructor
            · rintro ⟨j, _, hkeq, hjm⟩
              rw [hm_eq, testBit_shiftLeft_one_true] at hjm
              omega
            · rintro rfl
              exact ⟨q, hq_le, by omega, by rw [hm_eq, testBit_shiftLeft_one_true]⟩
          · rw [testBit_eq_false_of_gt (shiftMask_le_maskAll hm_le _) (by omega),
                testBit_eq_false_of_gt (shiftLeft_one_le_maskAll hy_le) (by omega)]
        refine ⟨lor_le_maskAll hinv.Pr_le hm_le, hinv.Pc_le,
          lor_le_maskAll hinv.Er_le (shiftMask_le_maskAll hm_le _), hinv.Ec_le,
          fun b hb hbit => ?_, hinv.hP_sub, fun b hb hbit => ?_, hinv.hS_sub⟩
        · rw [testBit_lor, Bool.or_eq_true, hm_eq, testBit_shiftLeft_one_true] at hbit
          rcases hbit with h1' | rfl
          · exact hinv.Pr_sub b hb h1'
          · exact hq'P
        · rw [testBit_lor, Bool.or_eq_true, hshift_eq, testBit_shiftLeft_one_true] at hbit
          rcases hbit with h1' | rfl
          · exact hinv.Er_sub b hb h1'
          · exact hyS
      · trivial

lemma sound_runRowOps {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    {w : ℕ → ℝ} (hval : validGK P s w) :
    ∀ n Pr Pc Er Ec st, StateInv P s w Pr Pc Er Ec →
      match runRowOps hs n Pr Pc Er Ec st with
      | none => True
      | some (true, _, _, _, _, _) => False
      | some (false, Pr1, Pc1, Er1, Ec1, _) => StateInv P s w Pr1 Pc1 Er1 Ec1 := by
  intro n
  induction n with
  | zero => intro Pr Pc Er Ec st hinv; exact hinv
  | succ n ih =>
    intro Pr Pc Er Ec st hinv
    unfold runRowOps
    dsimp only
    set p := popTok st
    have hs1 := sound_stepRowOp ht hs_eq hval hinv (x := Nat.shiftRight p.1 7) (p := Nat.land p.1 127)
    cases hstep : stepRowOp hs Pr Pc Er Ec (Nat.shiftRight p.1 7) (Nat.land p.1 127) with
    | none => trivial
    | some val =>
      rw [hstep] at hs1
      cases val with
      | none =>
        split_ifs
        · exact hs1
        · trivial
      | some st' =>
        rcases st' with ⟨Pr1, Pc1, Er1, Ec1⟩
        exact ih Pr1 Pc1 Er1 Ec1 p.2 hs1

end

end Gk05
