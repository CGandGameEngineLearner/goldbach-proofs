import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.BitmaskLemmas
import Conjectures.TriangleLogSaving.Gk04.Algebra
import Conjectures.TriangleLogSaving.Gk04.SoundnessCore

namespace Gk04

open Classical

noncomputable section

/-! ## Section 3: `syncSymK`, `cleanBox`, `peelOutside`, `dominoCascade`, `stepBoxHr`, `runHrStream` -/

private lemma revStep_testBit {s mask m k : Nat} (hk : k < 128)
    (hmask : ∀ i : Fin 128,
      (decide (s ≤ i.1) && mask.testBit (i.1 - s)) = decide ((i.1 / s) % 2 ≠ 0) ∧
      mask.testBit i.1 = decide ((i.1 / s) % 2 = 0)) :
    (revStep s mask m).testBit k =
      m.testBit (if (k / s) % 2 = 0 then k + s else k - s) := by
  unfold revStep
  change (((m &&& mask) <<< s) ||| ((m >>> s) &&& mask)).testBit k = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
  obtain ⟨h1, h2⟩ := hmask ⟨k, hk⟩
  by_cases hpar : (k / s) % 2 = 0
  · simp only [hpar, ↓reduceIte, decide_true] at h1 h2 ⊢
    rw [h2, Bool.and_true]
    have hL : (decide (s ≤ k) && (m.testBit (k - s) && mask.testBit (k - s))) = false := by
      cases hs : decide (s ≤ k) <;> simp_all
    rw [hL, Bool.false_or, Nat.add_comm]
  · simp only [hpar, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, decide_false] at h1 h2 ⊢
    rw [h2, Bool.and_false, Bool.or_false]
    obtain ⟨hs, hm⟩ := Bool.and_eq_true _ _ |>.mp h1
    rw [hs, hm, Bool.true_and, Bool.and_true]

private lemma rev128_testBit {m k : Nat} (hk : k < 128) :
    (rev128 m).testBit k = m.testBit (127 - k) := by
  unfold rev128; dsimp only
  have hm1 : ∀ i : Fin 128, (decide (1 ≤ i.1) && (0x55555555555555555555555555555555 : Nat).testBit (i.1 - 1)) = decide ((i.1 / 1) % 2 ≠ 0) ∧ (0x55555555555555555555555555555555 : Nat).testBit i.1 = decide ((i.1 / 1) % 2 = 0) := by decide
  have hm2 : ∀ i : Fin 128, (decide (2 ≤ i.1) && (0x33333333333333333333333333333333 : Nat).testBit (i.1 - 2)) = decide ((i.1 / 2) % 2 ≠ 0) ∧ (0x33333333333333333333333333333333 : Nat).testBit i.1 = decide ((i.1 / 2) % 2 = 0) := by decide
  have hm4 : ∀ i : Fin 128, (decide (4 ≤ i.1) && (0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f : Nat).testBit (i.1 - 4)) = decide ((i.1 / 4) % 2 ≠ 0) ∧ (0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f : Nat).testBit i.1 = decide ((i.1 / 4) % 2 = 0) := by decide
  have hm8 : ∀ i : Fin 128, (decide (8 ≤ i.1) && (0x00ff00ff00ff00ff00ff00ff00ff00ff : Nat).testBit (i.1 - 8)) = decide ((i.1 / 8) % 2 ≠ 0) ∧ (0x00ff00ff00ff00ff00ff00ff00ff00ff : Nat).testBit i.1 = decide ((i.1 / 8) % 2 = 0) := by decide
  have hm16 : ∀ i : Fin 128, (decide (16 ≤ i.1) && (0x0000ffff0000ffff0000ffff0000ffff : Nat).testBit (i.1 - 16)) = decide ((i.1 / 16) % 2 ≠ 0) ∧ (0x0000ffff0000ffff0000ffff0000ffff : Nat).testBit i.1 = decide ((i.1 / 16) % 2 = 0) := by decide
  have hm32 : ∀ i : Fin 128, (decide (32 ≤ i.1) && (0x00000000ffffffff00000000ffffffff : Nat).testBit (i.1 - 32)) = decide ((i.1 / 32) % 2 ≠ 0) ∧ (0x00000000ffffffff00000000ffffffff : Nat).testBit i.1 = decide ((i.1 / 32) % 2 = 0) := by decide
  have hm64 : ∀ i : Fin 128, (decide (64 ≤ i.1) && (0x0000000000000000ffffffffffffffff : Nat).testBit (i.1 - 64)) = decide ((i.1 / 64) % 2 ≠ 0) ∧ (0x0000000000000000ffffffffffffffff : Nat).testBit i.1 = decide ((i.1 / 64) % 2 = 0) := by decide
  rw [revStep_testBit hk hm64]
  set k6 := if (k / 64) % 2 = 0 then k + 64 else k - 64
  have hk6 : k6 < 128 := by dsimp [k6]; split_ifs <;> omega
  rw [revStep_testBit hk6 hm32]
  set k5 := if (k6 / 32) % 2 = 0 then k6 + 32 else k6 - 32
  have hk5 : k5 < 128 := by dsimp [k5]; split_ifs <;> omega
  rw [revStep_testBit hk5 hm16]
  set k4 := if (k5 / 16) % 2 = 0 then k5 + 16 else k5 - 16
  have hk4 : k4 < 128 := by dsimp [k4]; split_ifs <;> omega
  rw [revStep_testBit hk4 hm8]
  set k3 := if (k4 / 8) % 2 = 0 then k4 + 8 else k4 - 8
  have hk3 : k3 < 128 := by dsimp [k3]; split_ifs <;> omega
  rw [revStep_testBit hk3 hm4]
  set k2 := if (k3 / 4) % 2 = 0 then k3 + 4 else k3 - 4
  have hk2 : k2 < 128 := by dsimp [k2]; split_ifs <;> omega
  rw [revStep_testBit hk2 hm2]
  set k1 := if (k2 / 2) % 2 = 0 then k2 + 2 else k2 - 2
  have hk1 : k1 < 128 := by dsimp [k1]; split_ifs <;> omega
  rw [revStep_testBit hk1 hm1]
  have hfin : ∀ i : Fin 128,
      let j6 := if (i.1 / 64) % 2 = 0 then i.1 + 64 else i.1 - 64
      let j5 := if (j6 / 32) % 2 = 0 then j6 + 32 else j6 - 32
      let j4 := if (j5 / 16) % 2 = 0 then j5 + 16 else j5 - 16
      let j3 := if (j4 / 8) % 2 = 0 then j4 + 8 else j4 - 8
      let j2 := if (j3 / 4) % 2 = 0 then j3 + 4 else j3 - 4
      let j1 := if (j2 / 2) % 2 = 0 then j2 + 2 else j2 - 2
      (if (j1 / 1) % 2 = 0 then j1 + 1 else j1 - 1) = 127 - i.1 := by decide
  congr 1
  exact hfin ⟨k, hk⟩

private lemma rev128_testBit_ge {m k : Nat} (hk : 128 ≤ k) :
    (rev128 m).testBit k = false := by
  have hstep : ∀ a : Nat,
      (revStep 64 0x0000000000000000ffffffffffffffff a).testBit k = false := by
    intro a; unfold revStep
    change (((a &&& 0x0000000000000000ffffffffffffffff) <<< 64) |||
      ((a >>> 64) &&& 0x0000000000000000ffffffffffffffff)).testBit k = false
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and]
    have h64 : (0x0000000000000000ffffffffffffffff : Nat) < 2 ^ 64 := by decide
    have h1 : (0x0000000000000000ffffffffffffffff : Nat).testBit (k - 64) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (0x0000000000000000ffffffffffffffff : Nat).testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h1, h2]
  exact hstep _

private lemma mirrorSumMask_le_maskAll (sumM m : Nat) : mirrorSumMask sumM m ≤ maskAll := by
  unfold mirrorSumMask; dsimp only; split_ifs
  · exact land_le_maskAll_right le_rfl
  · exact land_le_maskAll_right le_rfl

private lemma testBit_mirrorSumMask {sumM m k : Nat} (hk : k ≤ 120) :
    testBit (mirrorSumMask sumM m) k = true ↔
      k ≤ sumM ∧ sumM - k ≤ 120 ∧ testBit m (sumM - k) = true := by
  unfold mirrorSumMask; dsimp only
  rw [testBit_eq_nat, testBit_eq_nat]
  split_ifs with hge
  · change (((rev128 (m &&& maskAll)) <<< (sumM - 127)) &&& maskAll).testBit k = true ↔ _
    rw [Nat.testBit_and, show maskAll.testBit k = true from by rw [← testBit_eq_nat]; exact testBit_maskAll hk,
      Bool.and_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hks : sumM - 127 ≤ k
    · have hj : k - (sumM - 127) < 128 := by omega
      rw [rev128_testBit hj]
      have heq : 127 - (k - (sumM - 127)) = sumM - k := by omega
      rw [heq, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨_, hm, hma⟩
        have hle : sumM - k ≤ 120 := by
          by_contra hgt; push Not at hgt
          have : maskAll.testBit (sumM - k) = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show maskAll < 2 ^ 121 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [this] at hma; cases hma
        exact ⟨by omega, hle, hm⟩
      · rintro ⟨_, hle, hm⟩
        exact ⟨hks, hm, by rw [← testBit_eq_nat]; exact testBit_maskAll hle⟩
    · constructor
      · rintro ⟨h1, _⟩; exact absurd h1 hks
      · rintro ⟨_, hle, _⟩; omega
  · change (((rev128 (m &&& maskAll)) >>> (127 - sumM)) &&& maskAll).testBit k = true ↔ _
    rw [Nat.testBit_and, show maskAll.testBit k = true from by rw [← testBit_eq_nat]; exact testBit_maskAll hk,
      Bool.and_true, Nat.testBit_shiftRight]
    by_cases hks : k ≤ sumM
    · have hj : 127 - sumM + k < 128 := by omega
      rw [rev128_testBit hj]
      have heq : 127 - (127 - sumM + k) = sumM - k := by omega
      rw [heq, Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rintro ⟨hm, hma⟩
        have hle : sumM - k ≤ 120 := by
          by_contra hgt; push Not at hgt
          have : maskAll.testBit (sumM - k) = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show maskAll < 2 ^ 121 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [this] at hma; cases hma
        exact ⟨hks, hle, hm⟩
      · rintro ⟨_, hle, hm⟩
        exact ⟨hm, by rw [← testBit_eq_nat]; exact testBit_maskAll hle⟩
    · rw [rev128_testBit_ge (by omega)]
      simp [hks]

lemma syncSymK_sound {P : Finset ℕ} {p0 p1 symK Pr Pc : Nat}
    (hbox : BoxInv P p0 p1 symK Pr Pc) :
    let (Pr', Pc') := syncSymK p0 p1 symK Pr Pc
    BoxInv P p0 p1 symK Pr' Pc' := by
  unfold syncSymK; dsimp only
  split_ifs with hskip
  · exact hbox
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hskip
    set maxJ := min (symK - 1) ((p1 - p0 - 1) / 2)
    set sp := Nat.lor (rangeMask (p0 + 1) (p0 + maxJ)) (rangeMask (p1 - maxJ) (p1 - 1))
    have hsp_iff : ∀ x ≤ 120, testBit sp x = true →
        p0 < x ∧ x < p1 ∧ (x ∈ halfSet P ↔ p0 + p1 - x ∈ halfSet P) := by
      intro x _ htx
      dsimp only [sp] at htx
      rw [testBit_lor, Bool.or_eq_true, testBit_rangeMask_iff, testBit_rangeMask_iff] at htx
      rcases htx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hj : x - p0 < symK := by omega
        have hsym := hbox.sym_init (x - p0) hj
        have he1 : p0 + (x - p0) = x := by omega
        have he2 : p1 - (x - p0) = p0 + p1 - x := by omega
        rw [he1, he2] at hsym
        exact ⟨by omega, by omega, hsym⟩
      · have hj : p1 - x < symK := by omega
        have hsym := hbox.sym_init (p1 - x) hj
        have he1 : p0 + (p1 - x) = p0 + p1 - x := by omega
        have he2 : p1 - (p1 - x) = x := by omega
        rw [he1, he2] at hsym
        exact ⟨by omega, by omega, hsym.symm⟩
    have hPr'_le : Nat.lor Pr (mirrorSumMask (p0 + p1) (Nat.land Pr sp)) ≤ maskAll :=
      lor_le_maskAll hbox.Pr_le (mirrorSumMask_le_maskAll _ _)
    have hPc'_le : maskSub Pc (mirrorSumMask (p0 + p1) (maskSub sp Pc)) ≤ maskAll :=
      maskSub_le_maskAll hbox.Pc_le
    have hPr'_sub : ∀ k ≤ 120,
        testBit (Nat.lor Pr (mirrorSumMask (p0 + p1) (Nat.land Pr sp))) k = true → k ∈ halfSet P := by
      intro k hk htk
      rw [testBit_lor, Bool.or_eq_true] at htk
      rcases htk with h0 | hm
      · exact hbox.Pr_sub k hk h0
      · rw [testBit_mirrorSumMask hk] at hm
        obtain ⟨hle, hy120, hy⟩ := hm
        rw [testBit_land, Bool.and_eq_true] at hy
        obtain ⟨_, _, hiff⟩ := hsp_iff (p0 + p1 - k) hy120 hy.2
        have hinv : p0 + p1 - (p0 + p1 - k) = k := by omega
        rw [hinv] at hiff
        exact hiff.mp (hbox.Pr_sub (p0 + p1 - k) hy120 hy.1)
    have hPc'_sub : ∀ k ∈ halfSet P,
        k ≤ 120 ∧ testBit (maskSub Pc (mirrorSumMask (p0 + p1) (maskSub sp Pc))) k = true := by
      intro k hkP
      obtain ⟨hk120, hkC⟩ := hbox.P_sub k hkP
      refine ⟨hk120, ?_⟩
      rw [testBit_maskSub hk120, hkC, Bool.true_and, Bool.not_eq_true']
      by_contra htr
      have htm : testBit (mirrorSumMask (p0 + p1) (maskSub sp Pc)) k = true :=
        Bool.eq_true_of_not_eq_false htr
      rw [testBit_mirrorSumMask hk120] at htm
      obtain ⟨hle, hy120, hy⟩ := htm
      rw [testBit_maskSub hy120, Bool.and_eq_true, Bool.not_eq_true'] at hy
      obtain ⟨_, _, hiff⟩ := hsp_iff (p0 + p1 - k) hy120 hy.1
      have hinv : p0 + p1 - (p0 + p1 - k) = k := by omega
      rw [hinv] at hiff
      have hyP : p0 + p1 - k ∈ halfSet P := hiff.mpr hkP
      have hyC := (hbox.P_sub (p0 + p1 - k) hyP).2
      rw [hyC] at hy; cases hy.2
    exact ⟨hPr'_le, hPc'_le, hPr'_sub, hPc'_sub,
      hbox.p0_mem, hbox.p1_mem, hbox.p_bounds, hbox.sym_init⟩

lemma cleanBox_sound {P : Finset ℕ} {s hs : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {p0 p1 symK fuel Pr Pc rem mergedM : Nat} {classes : List (Nat × Nat)}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hbox : BoxInv P p0 p1 symK Pr Pc)
    (hinv : ClassInv P s S w rem mergedM classes) :
    ∃ Pr' Pc' r' m' c',
      cleanBox hs p0 p1 symK fuel Pr Pc rem mergedM classes = some (Pr', Pc', r', m', c') ∧
      BoxInv P p0 p1 symK Pr' Pc' ∧
      ClassInv P s S w r' m' c' := by
  induction fuel generalizing Pr Pc rem mergedM classes with
  | zero => exact ⟨Pr, Pc, rem, mergedM, classes, rfl, hbox, hinv⟩
  | succ fuel ih =>
    unfold cleanBox; dsimp only
    have hbox1 := syncSymK_sound hbox
    rcases hsp : syncSymK p0 p1 symK Pr Pc with ⟨Pr1, Pc1⟩
    rw [hsp] at hbox1; dsimp only at hbox1
    have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    obtain ⟨_, _, hPA, hQU, hdisjPQ, _⟩ := Finset.mem_filter.mp ht
    set forbP := Nat.lor (shiftMask Pr1 hs) (shiftMask Pr1 (-hs))
    have hforb_le : forbP ≤ maskAll :=
      lor_le_maskAll (shiftMask_le_maskAll hbox1.Pr_le _) (shiftMask_le_maskAll hbox1.Pr_le _)
    -- No element of `halfSet P` can lie in `forbP` (because `Disjoint P Q`!)
    have hforb_disj_P : ∀ x ∈ halfSet P, testBit forbP x = false := by
      intro x hxP
      have hx120 := (hbox1.P_sub x hxP).1
      cases hf : testBit forbP x
      · rfl
      · exfalso
        dsimp only [forbP] at hf
        rw [testBit_lor, Bool.or_eq_true, testBit_shiftMask_iff hbox1.Pr_le hx120,
            testBit_shiftMask_iff hbox1.Pr_le hx120] at hf
        rcases hf with ⟨j, hj, hjeq, htj⟩ | ⟨j, hj, hjeq, htj⟩
        · have hjP : fromHalf j ∈ P := (mem_halfSet_iff hPU).mp (hbox1.Pr_sub j hj htj)
          have hq : ((fromHalf j : ℤ) + s).toNat ∈ QGK P s := by
            rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hjP
          have hcast := toNat_add_s_eq (hPU hjP) hsI
          have hxQ : fromHalf x ∈ QGK P s := by
            have heq : ((fromHalf j : ℤ) + s).toNat = fromHalf x := by
              unfold fromHalf at hcast ⊢; omega
            rwa [← heq]
          exact Finset.disjoint_left.mp hdisjPQ ((mem_halfSet_iff hPU).mp hxP) hxQ
        · have hjP : fromHalf j ∈ P := (mem_halfSet_iff hPU).mp (hbox1.Pr_sub j hj htj)
          have hxP' : fromHalf x ∈ P := (mem_halfSet_iff hPU).mp hxP
          have hq : ((fromHalf x : ℤ) + s).toNat ∈ QGK P s := by
            rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hxP'
          have hcast := toNat_add_s_eq (hPU hxP') hsI
          have hjQ : fromHalf j ∈ QGK P s := by
            have heq : ((fromHalf x : ℤ) + s).toNat = fromHalf j := by
              unfold fromHalf at hcast ⊢; omega
            rwa [← heq]
          exact Finset.disjoint_left.mp hdisjPQ hjP hjQ
    have hno_forb : (Nat.land Pr1 forbP != 0) = false := by
      cases hc : (Nat.land Pr1 forbP != 0)
      · rfl
      · exfalso
        obtain ⟨k, hk, h1, h2⟩ := (land_ne_zero_iff hbox1.Pr_le hforb_le).mp hc
        have := hforb_disj_P k (hbox1.Pr_sub k hk h1)
        rw [this] at h2; cases h2
    simp only [hno_forb, Bool.false_eq_true, ↓reduceIte]
    set Pc2 := maskSub Pc1 forbP
    have hPc2_le : Pc2 ≤ maskAll := maskSub_le_maskAll hbox1.Pc_le
    have hP_sub2 : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit Pc2 x = true := fun x hxP => by
      obtain ⟨hxl, hxc⟩ := hbox1.P_sub x hxP
      refine ⟨hxl, ?_⟩
      dsimp only [Pc2]
      rw [testBit_maskSub hxl, hxc, hforb_disj_P x hxP]; rfl
    have hPr1_sub_Pc2 : (maskSub Pr1 Pc2 != 0) = false := by
      cases hc : (maskSub Pr1 Pc2 != 0)
      · rfl
      · exfalso
        have hne : (maskSub Pr1 Pc2 == 0) = false := by simpa [bne] using hc
        have hall : ∀ k ≤ 120, testBit Pr1 k = true → testBit Pc2 k = true := fun k hk h1 =>
          (hP_sub2 k (hbox1.Pr_sub k hk h1)).2
        have h0 := (maskSub_eq_zero_iff hbox1.Pr_le).mpr hall
        rw [h0] at hne; cases hne
    have hPc2_A : (Nat.land Pc2 maskA == 0) = false := by
      cases hc : (Nat.land Pc2 maskA == 0)
      · rfl
      · exfalso
        obtain ⟨a, ha⟩ := hPA
        have haP : a ∈ P := (Finset.mem_inter.mp ha).1
        have haA : a ∈ AGK := (Finset.mem_inter.mp ha).2
        obtain ⟨ha', ha'le, rfl, haBit⟩ := mem_AGK_inter_UGK_iff.mp ⟨haA, hPU haP⟩
        have haPc2 := (hP_sub2 ha' ((mem_halfSet_iff hPU).mpr haP)).2
        exact (land_eq_zero_iff hPc2_le maskA_le).mp hc ha' ha'le ⟨haPc2, haBit⟩
    simp only [hPr1_sub_Pc2, hPc2_A, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hbox2 : BoxInv P p0 p1 symK Pr1 Pc2 :=
      ⟨hbox1.Pr_le, hPc2_le, hbox1.Pr_sub, hP_sub2,
       hbox.p0_mem, hbox.p1_mem, hbox.p_bounds, hbox.sym_init⟩
    -- Killing bits in `Pr1 ∪ (Pr1 + hs)` preserves `ClassInv` because those bits are NOT in `E`, so `hwFn = 0 ∈ S`!
    set hitRem := Nat.land rem (Nat.lor Pr1 (shiftMask Pr1 hs))
    have hinv1 : let (rem1, m1, c1) := if hitRem == 0 then (rem, mergedM, classes)
          else killMaskClasses rem mergedM classes (bitsOfFast hitRem)
        ClassInv P s S w rem1 m1 c1 := by
      split_ifs with hh0
      · exact hinv
      · refine killMaskClasses_sound hinv fun x hx => ?_
        obtain ⟨hx120, htx⟩ := (mem_bitsOfFast_iff (land_le_maskAll_left hinv.rem_le)).mp hx
        refine ⟨hx120, ?_⟩
        rw [testBit_land, Bool.and_eq_true, testBit_lor, Bool.or_eq_true] at htx
        rw [hwFn_eq_wExt]
        split_ifs with hxE
        · exfalso
          have hxNot := (Finset.mem_sdiff.mp hxE).2
          rcases htx.2 with hP | hQ
          · exact hxNot (Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_halfSet_iff hPU).mp (hbox1.Pr_sub x hx120 hP))))
          · obtain ⟨j, hj, hjeq, htj⟩ := (testBit_shiftMask_iff hbox1.Pr_le hx120).mp hQ
            have hjP : fromHalf j ∈ P := (mem_halfSet_iff hPU).mp (hbox1.Pr_sub j hj htj)
            have hq : ((fromHalf j : ℤ) + s).toNat ∈ QGK P s := by
              rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hjP
            have hcast := toNat_add_s_eq (hPU hjP) hsI
            have heq : ((fromHalf j : ℤ) + s).toNat = fromHalf x := by
              unfold fromHalf at hcast ⊢; omega
            rw [heq] at hq
            exact hxNot (Finset.mem_union_right _ hq)
        · exact S.zero_mem
    rcases hst1 : (if hitRem == 0 then (rem, mergedM, classes)
        else killMaskClasses rem mergedM classes (bitsOfFast hitRem)) with ⟨rem1, m1, c1⟩
    rw [hst1] at hinv1; dsimp only at hinv1
    split_ifs with hsame
    · exact ⟨Pr1, Pc2, rem1, m1, c1, rfl, hbox2, hinv1⟩
    · exact ih hbox2 hinv1

lemma peelOutside_sound {P : Finset ℕ} {s hs : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {p0 p1 fuel rem : Nat}
    (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S)
    (hp0 : p0 ∈ halfSet P) (hp1 : p1 ∈ halfSet P)
    (hpb : ∀ x ∈ halfSet P, p0 ≤ x ∧ x ≤ p1)
    (hinv : ClassInv P s S w rem 0 []) :
    ClassInv P s S w (peelOutside ((p0 : ℤ) + (p1 : ℤ) + hs) fuel rem) 0 [] := by
  have hPne : (halfSet P).Nonempty := ⟨p0, hp0⟩
  have hmin : (halfSet P).min' hPne = p0 :=
    le_antisymm (Finset.min'_le _ p0 hp0) (Finset.le_min' _ _ _ fun x hx => (hpb x hx).1)
  have hmax : (halfSet P).max' hPne = p1 :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx => (hpb x hx).2) (Finset.le_max' _ p1 hp1)
  induction fuel generalizing rem with
  | zero => exact hinv
  | succ fuel ih =>
    unfold peelOutside; dsimp only
    by_cases hr0 : rem = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]; rw [hr0] at hinv; exact hinv
    · have hrb : (rem == 0) = false := beq_false_of_ne hr0
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlo_le, hlo_bit, hlo_min⟩ := ctz121_spec hr0 hinv.rem_le
      obtain ⟨hhi_le, hhi_bit, hhi_max⟩ := msb121_spec hr0 hinv.rem_le
      set lo := ctz121 rem; set hi := msb121 rem
      have hlo_le_hi : lo ≤ hi := by
        by_contra hgt; push Not at hgt
        rw [hlo_min hi (by omega)] at hhi_bit; cases hhi_bit
      have hout : ∀ z : ℤ, (z < (lo : ℤ) ∨ (hi : ℤ) < z) → hwFn P s w z ∈ S := fun z hz => by
        by_cases h0120 : 0 ≤ z ∧ z ≤ 120
        · have hz_eq : z = (z.toNat : ℤ) := by omega
          rw [hz_eq]
          refine hinv.outside_mem z.toNat (by omega) ?_
          rcases hz with h1 | h2
          · exact hlo_min z.toNat (by omega)
          · exact hhi_max z.toNat (by omega)
        · rw [hwFn_zero_of_outside (by omega)]; exact S.zero_mem
      have hstep := half_outside_and_sym_subgrp S hH hPne hlo_le_hi hout
      simp only [hmin, hmax] at hstep
      split_ifs with h1 h2
      · apply ih
        have hwlo : hwFn P s w (lo : ℤ) ∈ S := hstep.1 h1
        refine ⟨maskSub_le_maskAll hinv.rem_le,
          (fun x hx h => hinv.rem_sub_UA x hx ((Bool.and_eq_true _ _).mp (by rwa [← testBit_maskSub hx])).1),
          Nat.zero_le _, (fun x _ h => by simp [testBit_eq_nat] at h),
          (fun x hx hxf => by
            rw [testBit_maskSub hx] at hxf
            cases htr : testBit rem x
            · exact hinv.outside_mem x hx htr
            · rw [htr, Bool.true_and, Bool.not_eq_false', testBit_shiftLeft_one_true] at hxf
              subst hxf; exact hwlo),
          (fun _ hc => by cases hc), List.Pairwise.nil, (fun x _ h => by simp [testBit_eq_nat] at h)⟩
      · apply ih
        have hwhi : hwFn P s w (hi : ℤ) ∈ S := hstep.2.1 h2
        refine ⟨maskSub_le_maskAll hinv.rem_le,
          (fun x hx h => hinv.rem_sub_UA x hx ((Bool.and_eq_true _ _).mp (by rwa [← testBit_maskSub hx])).1),
          Nat.zero_le _, (fun x _ h => by simp [testBit_eq_nat] at h),
          (fun x hx hxf => by
            rw [testBit_maskSub hx] at hxf
            cases htr : testBit rem x
            · exact hinv.outside_mem x hx htr
            · rw [htr, Bool.true_and, Bool.not_eq_false', testBit_shiftLeft_one_true] at hxf
              subst hxf; exact hwhi),
          (fun _ hc => by cases hc), List.Pairwise.nil, (fun x _ h => by simp [testBit_eq_nat] at h)⟩
      · exact hinv

lemma applySymInit_sound {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {lo hi symK rem mergedM : Nat} {classes : List (Nat × Nat)}
    (hinv : ClassInv P s S w rem mergedM classes)
    (hhi_le : hi ≤ 120)
    (hsymW : ∀ j < symK, hwFn P s w ((lo : ℤ) + (j : ℤ)) - hwFn P s w ((hi : ℤ) - (j : ℤ)) ∈ S) :
    let (_, r', m', c') := applySymInit lo hi symK rem mergedM classes
    ClassInv P s S w r' m' c' := by
  have htree : ∀ (span d base : Nat) (ch : Bool) (r m : Nat) (cs : List (Nat × Nat)),
      ClassInv P s S w r m cs →
      (∀ x ≤ 120, testBit span x = true →
        lo ≤ x ∧ x ≤ hi ∧ x ≠ lo + hi - x ∧
        hwFn P s w (x : ℤ) - hwFn P s w ((lo + hi - x : Nat) : ℤ) ∈ S) →
      let (_, r', m', c') := applySymInitTree lo hi span d base ch r m cs
      ClassInv P s S w r' m' c' := by
    intro span d
    induction d with
    | zero =>
      intro x ch r m cs hi0 hsp
      unfold applySymInitTree; dsimp only
      by_cases hr0 : r = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
          Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
          (fun k hk _ => hi0.outside_mem k hk (by simp [hr0, testBit_eq_nat])),
          (fun _ hc => by cases hc), List.Pairwise.nil, (fun _ _ h => by simp [testBit_eq_nat] at h)⟩
      · have hrb : (r == 0) = false := beq_false_of_ne hr0
        simp only [hrb, Bool.false_eq_true, ↓reduceIte]
        by_cases hskip : (decide (x > 120) || !testBit span x) = true
        · simp only [hskip, ↓reduceIte]; exact hi0
        · simp only [hskip]
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt] at hskip
          obtain ⟨hx120, htx⟩ := hskip
          have htx' : testBit span x = true := Bool.eq_true_of_not_eq_false htx
          obtain ⟨hlo_x, hx_hi, hne, hdiff⟩ := hsp x hx120 htx'
          set y := lo + hi - x
          have hy120 : y ≤ 120 := by omega
          set pBit := if testBit r x then Nat.shiftLeft 1 x else 0
          set nBit := if testBit r y then Nat.shiftLeft 1 y else 0
          by_cases h00 : (pBit == 0 && nBit == 0) = true
          · simp only [h00, ↓reduceIte]; exact hi0
          · simp only [h00]
            cases happ : applyEq r m cs pBit nBit with
            | none => exact hi0
            | some st =>
              rcases st with ⟨r1, m1, c1⟩
              have hp_le : pBit ≤ maskAll := by
                dsimp only [pBit]; split_ifs
                · exact shiftLeft_one_le_maskAll hx120
                · exact Nat.zero_le _
              have hn_le : nBit ≤ maskAll := by
                dsimp only [nBit]; split_ifs
                · exact shiftLeft_one_le_maskAll hy120
                · exact Nat.zero_le _
              have hdisj : Nat.land pBit nBit = 0 := by
                refine beq_iff_eq.mp ((land_eq_zero_iff hp_le hn_le).mpr fun k _ ⟨h1, h2⟩ => ?_)
                dsimp only [pBit, nBit] at h1 h2
                split_ifs at h1 <;> split_ifs at h2
                · rw [testBit_shiftLeft_one_true] at h1 h2; exact hne (h1.trans h2.symm)
                · simp [testBit_eq_nat] at h2
                · simp [testBit_eq_nat] at h1
                · simp [testBit_eq_nat] at h1
              have hp_sub : ∀ k ≤ 120, testBit pBit k = true → testBit r k = true := fun k _ hk => by
                dsimp only [pBit] at hk; split_ifs at hk with htx1
                · rw [testBit_shiftLeft_one_true] at hk; subst hk; exact htx1
                · simp [testBit_eq_nat] at hk
              have hn_sub : ∀ k ≤ 120, testBit nBit k = true → testBit r k = true := fun k _ hk => by
                dsimp only [nBit] at hk; split_ifs at hk with hty1
                · rw [testBit_shiftLeft_one_true] at hk; subst hk; exact hty1
                · simp [testBit_eq_nat] at hk
              have hsum_mem : sumMask P s w pBit - sumMask P s w nBit ∈ S := by
                dsimp only [pBit, nBit]
                cases htx1 : testBit r x <;> cases hty1 : testBit r y
                · simp [sumMask_zero, S.zero_mem]
                · simp only [Bool.false_eq_true, ↓reduceIte, sumMask_zero, sumMask_shiftLeft_one _ _ _ hy120, zero_sub]
                  have hwx : hwFn P s w (x : ℤ) ∈ S := hi0.outside_mem x hx120 htx1
                  have := S.sub_mem hdiff hwx; convert this using 1; ring
                · simp only [Bool.false_eq_true, ↓reduceIte, sumMask_zero, sumMask_shiftLeft_one _ _ _ hx120, sub_zero]
                  have hwy : hwFn P s w (y : ℤ) ∈ S := hi0.outside_mem y hy120 hty1
                  have := S.add_mem hdiff hwy; convert this using 1; ring
                · simp only [↓reduceIte, sumMask_shiftLeft_one _ _ _ hx120, sumMask_shiftLeft_one _ _ _ hy120]
                  exact hdiff
              exact applyEq_sound hi0 hp_le hn_le hdisj hp_sub hn_sub hsum_mem happ
    | succ d ih =>
      intro base ch r m cs hi0 hsp
      unfold applySymInitTree; dsimp only
      by_cases hr0 : r = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
          Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
          (fun k hk _ => hi0.outside_mem k hk (by simp [hr0, testBit_eq_nat])),
          (fun _ hc => by cases hc), List.Pairwise.nil, (fun _ _ h => by simp [testBit_eq_nat] at h)⟩
      · have hrb : (r == 0) = false := beq_false_of_ne hr0
        simp only [hrb, Bool.false_eq_true, ↓reduceIte]
        by_cases hb : base > 120
        · simp only [hb, ↓reduceIte]; exact hi0
        · simp only [hb, ↓reduceIte]
          by_cases h0 : (Nat.land span (rangeMask base (min 120 (base + Nat.shiftLeft 1 (d + 1) - 1))) == 0) = true
          · simp only [h0, ↓reduceIte]; exact hi0
          · simp only [h0, Bool.false_eq_true, ↓reduceIte]
            have h1 := ih base ch r m cs hi0 hsp
            rcases heq1 : applySymInitTree lo hi span d base ch r m cs with ⟨ch1, r1, m1, c1⟩
            rw [heq1] at h1; dsimp only at h1 ⊢
            by_cases hr1 : r1 = 0
            · simp only [hr1, beq_self_eq_true, ↓reduceIte]
              exact ⟨Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
                Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
                (fun k hk _ => h1.outside_mem k hk (by simp [hr1, testBit_eq_nat])),
                (fun _ hc => by cases hc), List.Pairwise.nil, (fun _ _ h => by simp [testBit_eq_nat] at h)⟩
            · have hr1b : (r1 == 0) = false := beq_false_of_ne hr1
              simp only [hr1b, Bool.false_eq_true, ↓reduceIte]
              exact ih (base + Nat.shiftLeft 1 d) ch1 r1 m1 c1 h1 hsp
  unfold applySymInit; dsimp only
  split_ifs with hskip
  · exact hinv
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at hskip
    obtain ⟨⟨_, hsym_ne0⟩, hlo_lt_hi⟩ := hskip
    refine htree _ 7 0 false rem mergedM classes hinv fun x _ htx => ?_
    rw [testBit_land, Bool.and_eq_true, testBit_lor, Bool.or_eq_true,
        testBit_rangeMask_iff, testBit_rangeMask_iff] at htx
    set maxJ := min (symK - 1) ((hi - lo - 1) / 2)
    rcases htx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hj : x - lo < symK := by omega
      have hw := hsymW (x - lo) hj
      have he1 : (lo : ℤ) + ((x - lo : Nat) : ℤ) = (x : ℤ) := by omega
      have he2 : (hi : ℤ) - ((x - lo : Nat) : ℤ) = ((lo + hi - x : Nat) : ℤ) := by omega
      rw [he1, he2] at hw
      exact ⟨by omega, by omega, by omega, hw⟩
    · have hj : hi - x < symK := by omega
      have hw := S.neg_mem (hsymW (hi - x) hj)
      have he1 : (lo : ℤ) + ((hi - x : Nat) : ℤ) = ((lo + hi - x : Nat) : ℤ) := by omega
      have he2 : (hi : ℤ) - ((hi - x : Nat) : ℤ) = (x : ℤ) := by omega
      rw [he1, he2] at hw
      refine ⟨by omega, by omega, by omega, ?_⟩
      convert hw using 1; ring

lemma applyAsymStep_sound {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {lo hi symK rem mergedM : Nat} {dir : Bool} {classes : List (Nat × Nat)}
    (hinv : ClassInv P s S w rem mergedM classes)
    (hlo_le : lo ≤ 120) (hlo_bit : testBit rem lo = true) (hsymK_pos : 1 ≤ symK)
    (hasym : hwFn P s w ((lo : ℤ) + (symK : ℤ)) - hwFn P s w ((hi : ℤ) - (symK : ℤ)) +
      (if dir then hwFn P s w (lo : ℤ) else -hwFn P s w (lo : ℤ)) ∈ S) :
    let (_, r', m', c') := applyAsymStep lo hi symK dir rem mergedM classes
    ClassInv P s S w r' m' c' := by
  have hout_nat : ∀ k : ℤ, ¬ (0 ≤ k ∧ k ≤ 120 ∧ testBit rem k.toNat = true) → hwFn P s w k ∈ S := fun k hk => by
    by_cases hb : 0 ≤ k ∧ k ≤ 120
    · have hkeq : k = (k.toNat : ℤ) := by omega
      rw [hkeq]
      have hf : testBit rem k.toNat = false := by
        cases ht : testBit rem k.toNat
        · rfl
        · exfalso; exact hk ⟨hb.1, hb.2, ht⟩
      exact hinv.outside_mem k.toNat (by omega) hf
    · rw [hwFn_zero_of_outside (by omega)]; exact S.zero_mem
  unfold applyAsymStep; dsimp only
  set xa := lo + symK
  set xb := if symK ≤ hi then hi - symK else 121
  set inA := (xa ≤ 120 && testBit rem xa)
  set inB := (xb ≤ 120 && testBit rem xb)
  set bLo := Nat.shiftLeft 1 lo
  have hbLo_le : bLo ≤ maskAll := shiftLeft_one_le_maskAll hlo_le
  have hwa_out : inA = false → hwFn P s w ((lo : ℤ) + (symK : ℤ)) ∈ S := fun h =>
    hout_nat _ (fun ⟨_, h2, h3⟩ => by
      have hto : ((lo : ℤ) + (symK : ℤ)).toNat = xa := by omega
      rw [hto] at h3
      have : inA = true := by dsimp only [inA]; rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, h3⟩
      rw [h] at this; cases this)
  have hwb_out : inB = false → hwFn P s w ((hi : ℤ) - (symK : ℤ)) ∈ S := fun h =>
    hout_nat _ (fun ⟨h1, h2, h3⟩ => by
      have hle : symK ≤ hi := by omega
      have hxb : xb = hi - symK := by dsimp only [xb]; simp [hle]
      have hto : ((hi : ℤ) - (symK : ℤ)).toNat = xb := by omega
      rw [hto] at h3
      have : inB = true := by dsimp only [inB]; rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, h3⟩
      rw [h] at this; cases this)
  have hxa_eq : ((lo : ℤ) + (symK : ℤ)) = (xa : ℤ) := by omega
  have hxb_eq : inB = true → ((hi : ℤ) - (symK : ℤ)) = (xb : ℤ) := fun h => by
    dsimp only [inB] at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have hxb120 : xb ≤ 120 := h.1
    dsimp only [xb] at hxb120 ⊢
    by_cases hle : symK ≤ hi
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte] at hxb120; omega
  have hA_info : inA = true → xa ≤ 120 ∧ testBit rem xa = true := fun h => by
    dsimp only [inA] at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  have hB_info : inB = true → xb ≤ 120 ∧ testBit rem xb = true := fun h => by
    dsimp only [inB] at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  cases dir with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hasym ⊢
    by_cases h1 : (inB && xb == lo) = true
    · simp only [h1, ↓reduceIte]; exact hinv
    · simp only [h1]
      by_cases h2 : (inA && inB && xa == xb) = true
      · simp only [h2, ↓reduceIte]
        cases happ : applyEq rem mergedM classes 0 bLo with
        | none => exact hinv
        | some st =>
          rcases st with ⟨r1, m1, c1⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          have hxb_e := hxb_eq h2.1.2
          rw [hxa_eq, hxb_e, h2.2] at hasym
          have hneg_lo : -hwFn P s w (lo : ℤ) ∈ S := by convert hasym using 1; ring
          exact applyEq_sound hinv (Nat.zero_le _) hbLo_le (by simp)
            (fun _ _ h => by simp [testBit_eq_nat] at h)
            (fun k _ hk => by rw [testBit_shiftLeft_one_true] at hk; subst hk; exact hlo_bit)
            (by rw [sumMask_zero, sumMask_shiftLeft_one _ _ _ hlo_le, zero_sub]; exact hneg_lo) happ
      · simp only [h2]
        cases happ : applyEq rem mergedM classes
            (if inA = true then Nat.shiftLeft 1 xa else 0)
            (Nat.lor (if inB = true then Nat.shiftLeft 1 xb else 0) bLo) with
        | none => exact hinv
        | some st =>
          rcases st with ⟨r1, m1, c1⟩
          set dPos := if inA = true then Nat.shiftLeft 1 xa else 0
          set dNeg := Nat.lor (if inB = true then Nat.shiftLeft 1 xb else 0) bLo
          have hdp_le : dPos ≤ maskAll := by
            dsimp only [dPos]; split_ifs with ha
            · exact shiftLeft_one_le_maskAll (hA_info ha).1
            · exact Nat.zero_le _
          have hdn_le : dNeg ≤ maskAll := by
            refine lor_le_maskAll ?_ hbLo_le
            split_ifs with hb
            · exact shiftLeft_one_le_maskAll (hB_info hb).1
            · exact Nat.zero_le _
          have hdisj : Nat.land dPos dNeg = 0 := by
            refine beq_iff_eq.mp ((land_eq_zero_iff hdp_le hdn_le).mpr fun k _ ⟨hp, hn⟩ => ?_)
            dsimp only [dPos, dNeg] at hp hn
            split_ifs at hp with ha
            · rw [testBit_shiftLeft_one_true] at hp; subst hp
              rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true] at hn
              rcases hn with hnb | hlo
              · split_ifs at hnb with hb
                · rw [testBit_shiftLeft_one_true] at hnb
                  exact h2 (by simp [ha, hb, hnb])
                · simp [testBit_eq_nat] at hnb
              · omega
            · simp [testBit_eq_nat] at hp
          have hdp_sub : ∀ k ≤ 120, testBit dPos k = true → testBit rem k = true := fun k _ hk => by
            dsimp only [dPos] at hk; split_ifs at hk with ha
            · rw [testBit_shiftLeft_one_true] at hk; subst hk; exact (hA_info ha).2
            · simp [testBit_eq_nat] at hk
          have hdn_sub : ∀ k ≤ 120, testBit dNeg k = true → testBit rem k = true := fun k _ hk => by
            dsimp only [dNeg] at hk; rw [testBit_lor, Bool.or_eq_true] at hk
            rcases hk with hnb | hlo
            · split_ifs at hnb with hb
              · rw [testBit_shiftLeft_one_true] at hnb; subst hnb; exact (hB_info hb).2
              · simp [testBit_eq_nat] at hnb
            · rw [testBit_shiftLeft_one_true] at hlo; subst hlo; exact hlo_bit
          have hsum_mem : sumMask P s w dPos - sumMask P s w dNeg ∈ S := by
            have hP_diff : sumMask P s w dPos - hwFn P s w ((lo : ℤ) + (symK : ℤ)) ∈ S := by
              dsimp only [dPos]; cases ha : inA
              · simp only [Bool.false_eq_true, ↓reduceIte, sumMask_zero, zero_sub]
                exact S.neg_mem (hwa_out ha)
              · simp only [↓reduceIte, sumMask_shiftLeft_one _ _ _ (hA_info ha).1, hxa_eq, sub_self]
                exact S.zero_mem
            have hN_diff : sumMask P s w dNeg - (hwFn P s w ((hi : ℤ) - (symK : ℤ)) + hwFn P s w (lo : ℤ)) ∈ S := by
              dsimp only [dNeg]; cases hb : inB
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [show Nat.lor 0 bLo = bLo from Nat.zero_or _, sumMask_shiftLeft_one _ _ _ hlo_le]
                have := S.neg_mem (hwb_out hb); convert this using 1; ring
              · simp only [↓reduceIte]
                have hxb_ne_lo : xb ≠ lo := fun heq => h1 (by simp [hb, heq])
                have hd_bl : Nat.land (Nat.shiftLeft 1 xb) bLo = 0 :=
                  beq_iff_eq.mp ((land_eq_zero_iff (shiftLeft_one_le_maskAll (hB_info hb).1) hbLo_le).mpr
                    fun k _ ⟨h1', h2'⟩ => by rw [testBit_shiftLeft_one_true] at h1' h2'; omega)
                rw [sumMask_lor_of_disj _ _ _ (shiftLeft_one_le_maskAll (hB_info hb).1) hbLo_le hd_bl,
                    sumMask_shiftLeft_one _ _ _ (hB_info hb).1, sumMask_shiftLeft_one _ _ _ hlo_le,
                    hxb_eq hb, sub_self]
                exact S.zero_mem
            have hcomb := S.add_mem (S.sub_mem hP_diff hN_diff) hasym
            convert hcomb using 1; ring
          exact applyEq_sound hinv hdp_le hdn_le hdisj hdp_sub hdn_sub hsum_mem happ
  | true =>
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hasym ⊢
    by_cases h1 : (inB && xb == lo) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : inA = true
      · simp only [h2, ↓reduceIte]
        cases happ : applyEq rem mergedM classes (Nat.shiftLeft 1 xa) 0 with
        | none => exact hinv
        | some st =>
          rcases st with ⟨r1, m1, c1⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          rw [hxa_eq, hxb_eq h1.1, h1.2] at hasym
          have hwa : hwFn P s w (xa : ℤ) ∈ S := by convert hasym using 1; ring
          exact applyEq_sound hinv (shiftLeft_one_le_maskAll (hA_info h2).1) (Nat.zero_le _) (by simp)
            (fun k _ hk => by rw [testBit_shiftLeft_one_true] at hk; subst hk; exact (hA_info h2).2)
            (fun _ _ h => by simp [testBit_eq_nat] at h)
            (by rw [sumMask_shiftLeft_one _ _ _ (hA_info h2).1, sumMask_zero, sub_zero]; exact hwa) happ
      · simp only [h2]; exact hinv
    · simp only [h1]
      by_cases h3 : (inA && inB && xa == xb) = true
      · simp only [h3, ↓reduceIte]
        cases happ : applyEq rem mergedM classes bLo 0 with
        | none => exact hinv
        | some st =>
          rcases st with ⟨r1, m1, c1⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          rw [hxa_eq, hxb_eq h3.1.2, h3.2] at hasym
          have hwlo : hwFn P s w (lo : ℤ) ∈ S := by convert hasym using 1; ring
          exact applyEq_sound hinv hbLo_le (Nat.zero_le _) (by simp)
            (fun k _ hk => by rw [testBit_shiftLeft_one_true] at hk; subst hk; exact hlo_bit)
            (fun _ _ h => by simp [testBit_eq_nat] at h)
            (by rw [sumMask_shiftLeft_one _ _ _ hlo_le, sumMask_zero, sub_zero]; exact hwlo) happ
      · simp only [h3]
        cases happ : applyEq rem mergedM classes
            (Nat.lor (if inA = true then Nat.shiftLeft 1 xa else 0) bLo)
            (if inB = true then Nat.shiftLeft 1 xb else 0) with
        | none => exact hinv
        | some st =>
          rcases st with ⟨r1, m1, c1⟩
          set dPos := Nat.lor (if inA = true then Nat.shiftLeft 1 xa else 0) bLo
          set dNeg := if inB = true then Nat.shiftLeft 1 xb else 0
          have hdp_le : dPos ≤ maskAll := by
            refine lor_le_maskAll ?_ hbLo_le
            split_ifs with ha
            · exact shiftLeft_one_le_maskAll (hA_info ha).1
            · exact Nat.zero_le _
          have hdn_le : dNeg ≤ maskAll := by
            dsimp only [dNeg]; split_ifs with hb
            · exact shiftLeft_one_le_maskAll (hB_info hb).1
            · exact Nat.zero_le _
          have hdisj : Nat.land dPos dNeg = 0 := by
            refine beq_iff_eq.mp ((land_eq_zero_iff hdp_le hdn_le).mpr fun k _ ⟨hp, hn⟩ => ?_)
            dsimp only [dPos, dNeg] at hp hn
            split_ifs at hn with hb
            · rw [testBit_shiftLeft_one_true] at hn; subst hn
              rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true] at hp
              rcases hp with hpa | hlo
              · split_ifs at hpa with ha
                · rw [testBit_shiftLeft_one_true] at hpa
                  exact h3 (by simp [ha, hb, hpa])
                · simp [testBit_eq_nat] at hpa
              · exact h1 (by simp [hb, hlo])
            · simp [testBit_eq_nat] at hn
          have hdp_sub : ∀ k ≤ 120, testBit dPos k = true → testBit rem k = true := fun k _ hk => by
            dsimp only [dPos] at hk; rw [testBit_lor, Bool.or_eq_true] at hk
            rcases hk with hpa | hlo
            · split_ifs at hpa with ha
              · rw [testBit_shiftLeft_one_true] at hpa; subst hpa; exact (hA_info ha).2
              · simp [testBit_eq_nat] at hpa
            · rw [testBit_shiftLeft_one_true] at hlo; subst hlo; exact hlo_bit
          have hdn_sub : ∀ k ≤ 120, testBit dNeg k = true → testBit rem k = true := fun k _ hk => by
            dsimp only [dNeg] at hk; split_ifs at hk with hb
            · rw [testBit_shiftLeft_one_true] at hk; subst hk; exact (hB_info hb).2
            · simp [testBit_eq_nat] at hk
          have hsum_mem : sumMask P s w dPos - sumMask P s w dNeg ∈ S := by
            have hP_diff : sumMask P s w dPos - (hwFn P s w ((lo : ℤ) + (symK : ℤ)) + hwFn P s w (lo : ℤ)) ∈ S := by
              dsimp only [dPos]; cases ha : inA
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [show Nat.lor 0 bLo = bLo from Nat.zero_or _, sumMask_shiftLeft_one _ _ _ hlo_le]
                have := S.neg_mem (hwa_out ha); convert this using 1; ring
              · simp only [↓reduceIte]
                have hd_al : Nat.land (Nat.shiftLeft 1 xa) bLo = 0 :=
                  beq_iff_eq.mp ((land_eq_zero_iff (shiftLeft_one_le_maskAll (hA_info ha).1) hbLo_le).mpr
                    fun k _ ⟨h1', h2'⟩ => by rw [testBit_shiftLeft_one_true] at h1' h2'; omega)
                rw [sumMask_lor_of_disj _ _ _ (shiftLeft_one_le_maskAll (hA_info ha).1) hbLo_le hd_al,
                    sumMask_shiftLeft_one _ _ _ (hA_info ha).1, sumMask_shiftLeft_one _ _ _ hlo_le,
                    hxa_eq, sub_self]
                exact S.zero_mem
            have hN_diff : sumMask P s w dNeg - hwFn P s w ((hi : ℤ) - (symK : ℤ)) ∈ S := by
              dsimp only [dNeg]; cases hb : inB
              · simp only [Bool.false_eq_true, ↓reduceIte, sumMask_zero, zero_sub]
                exact S.neg_mem (hwb_out hb)
              · simp only [↓reduceIte, sumMask_shiftLeft_one _ _ _ (hB_info hb).1, hxb_eq hb, sub_self]
                exact S.zero_mem
            have hcomb := S.add_mem (S.sub_mem hP_diff hN_diff) hasym
            convert hcomb using 1; ring
          exact applyEq_sound hinv hdp_le hdn_le hdisj hdp_sub hdn_sub hsum_mem happ

lemma dominoCascade_sound {P : Finset ℕ} {s hs : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {p0 p1 symK fuel rem mergedM : Nat} {dir : Bool} {classes : List (Nat × Nat)}
    (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S)
    (hp0 : p0 ∈ halfSet P) (hp1 : p1 ∈ halfSet P)
    (hpb : ∀ x ∈ halfSet P, p0 ≤ x ∧ x ≤ p1)
    (hsymK_pos : 1 ≤ symK) (hsymK_le : symK ≤ p1 - p0)
    (hsym_init : ∀ j < symK, (p0 + j ∈ halfSet P ↔ p1 - j ∈ halfSet P))
    (hasymP : if dir then (p1 - symK ∈ halfSet P ∧ p0 + symK ∉ halfSet P)
              else (p0 + symK ∈ halfSet P ∧ p1 - symK ∉ halfSet P))
    (hinv : ClassInv P s S w rem mergedM classes) :
    let (r', m', c') := dominoCascade ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir fuel rem mergedM classes
    ClassInv P s S w r' m' c' := by
  have hPne : (halfSet P).Nonempty := ⟨p0, hp0⟩
  have hmin : (halfSet P).min' hPne = p0 :=
    le_antisymm (Finset.min'_le _ p0 hp0) (Finset.le_min' _ _ _ fun x hx => (hpb x hx).1)
  have hmax : (halfSet P).max' hPne = p1 :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx => (hpb x hx).2) (Finset.le_max' _ p1 hp1)
  have hstep_ok : ∀ (r m : Nat) (cs : List (Nat × Nat)),
      ClassInv P s S w r m cs →
      let (_, r', m', c') := dominoStep ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir r m cs
      ClassInv P s S w r' m' c' := by
    intro r m cs hi0
    unfold dominoStep; dsimp only
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
        Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
        (fun k hk _ => hi0.outside_mem k hk (by simp [hr0, testBit_eq_nat])),
        (fun _ hc => by cases hc), List.Pairwise.nil, (fun _ _ h => by simp [testBit_eq_nat] at h)⟩
    · have hrb : (r == 0) = false := beq_false_of_ne hr0
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlo_le, hlo_bit, hlo_min⟩ := ctz121_spec hr0 hi0.rem_le
      obtain ⟨hhi_le, hhi_bit, hhi_max⟩ := msb121_spec hr0 hi0.rem_le
      set lo := ctz121 r; set hi := msb121 r
      have hlo_le_hi : lo ≤ hi := by
        by_contra hgt; push Not at hgt
        rw [hlo_min hi (by omega)] at hhi_bit; cases hhi_bit
      have hout : ∀ z : ℤ, (z < (lo : ℤ) ∨ (hi : ℤ) < z) → hwFn P s w z ∈ S := fun z hz => by
        by_cases h0120 : 0 ≤ z ∧ z ≤ 120
        · have hz_eq : z = (z.toNat : ℤ) := by omega
          rw [hz_eq]
          refine hi0.outside_mem z.toNat (by omega) ?_
          rcases hz with h1 | h2
          · exact hlo_min z.toNat (by omega)
          · exact hhi_max z.toNat (by omega)
        · rw [hwFn_zero_of_outside (by omega)]; exact S.zero_mem
      have hstep := half_outside_and_sym_subgrp S hH hPne hlo_le_hi hout
      simp only [hmin, hmax] at hstep
      by_cases h1 : (p0 : ℤ) + (p1 : ℤ) + hs - (lo : ℤ) > (hi : ℤ)
      · simp only [h1, ↓reduceIte]
        have hk := killBitClass_sound hi0 hlo_le (hstep.1 h1)
        rcases heqk : killBitClass r m cs lo with ⟨r1, m1, c1⟩
        rw [heqk] at hk; exact hk
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (p0 : ℤ) + (p1 : ℤ) + hs - (hi : ℤ) < (lo : ℤ)
        · simp only [h2, ↓reduceIte]
          have hk := killBitClass_sound hi0 hhi_le (hstep.2.1 h2)
          rcases heqk : killBitClass r m cs hi with ⟨r1, m1, c1⟩
          rw [heqk] at hk; exact hk
        · simp only [h2, ↓reduceIte]
          have hmSum : (p0 : ℤ) + (p1 : ℤ) + hs = (lo : ℤ) + (hi : ℤ) := by omega
          obtain ⟨hsymW, hasymW⟩ := hstep.2.2 hmSum symK hsymK_le hsym_init
          have hinv1 := applySymInit_sound hi0 hhi_le hsymW
          rcases heq1 : applySymInit lo hi symK r m cs with ⟨ch1, r1, m1, c1⟩
          rw [heq1] at hinv1; dsimp only at hinv1 ⊢
          cases h3 : (r1 == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h4 : (r1 != r)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hr1_eq : r1 = r := by simpa [bne] using h4
              have hlo_bit1 : testBit r1 lo = true := hr1_eq ▸ hlo_bit
              have hasym_dir : hwFn P s w ((lo : ℤ) + (symK : ℤ)) - hwFn P s w ((hi : ℤ) - (symK : ℤ)) +
                  (if dir = true then hwFn P s w (lo : ℤ) else -hwFn P s w (lo : ℤ)) ∈ S := by
                cases dir
                · simp only [Bool.false_eq_true, ↓reduceIte] at hasymP ⊢
                  simp only [hasymP.1, hasymP.2, ↓reduceIte, add_zero] at hasymW
                  convert hasymW using 1
                · simp only [↓reduceIte] at hasymP ⊢
                  simp only [hasymP.1, hasymP.2, ↓reduceIte, sub_zero] at hasymW
                  exact hasymW
              have hinv2 := applyAsymStep_sound hinv1 hlo_le hlo_bit1 hsymK_pos hasym_dir
              rcases heq2 : applyAsymStep lo hi symK dir r1 m1 c1 with ⟨ch2, r2, m2, c2⟩
              rw [heq2] at hinv2; dsimp only at hinv2 ⊢
              split_ifs <;> exact hinv2
            · simp only [↓reduceIte]; exact hinv1
          · simp only [↓reduceIte]
            exact ⟨Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
              Nat.zero_le _, (fun _ _ h => by simp [testBit_eq_nat] at h),
              (fun k hk _ => hinv1.outside_mem k hk (by rw [beq_iff_eq.mp h3]; simp [testBit_eq_nat])),
              (fun _ hc => by cases hc), List.Pairwise.nil, (fun _ _ h => by simp [testBit_eq_nat] at h)⟩
  have htree_ok : ∀ (d r m : Nat) (cs : List (Nat × Nat)),
      ClassInv P s S w r m cs →
      let (_, r', m', c') := dominoCascadeTree ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir d r m cs
      ClassInv P s S w r' m' c' := by
    intro d
    induction d with
    | zero => exact hstep_ok
    | succ d ih =>
      intro r m cs hi0
      unfold dominoCascadeTree; dsimp only
      have h1 := ih r m cs hi0
      rcases heq1 : dominoCascadeTree ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir d r m cs with ⟨go, r1, m1, c1⟩
      rw [heq1] at h1; dsimp only at h1 ⊢
      cases go
      · exact h1
      · exact ih r1 m1 c1 h1
  unfold dominoCascade; dsimp only
  have ht6 := htree_ok 6 rem mergedM classes hinv
  rcases heq6 : dominoCascadeTree ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir 6 rem mergedM classes with ⟨go, r6, m6, c6⟩
  rw [heq6] at ht6; exact ht6

lemma stepBoxHr_sound {P : Finset ℕ} {s hs : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {Pr Pc rem mergedM r' m' : Nat} {classes c' : List (Nat × Nat)} {hr : Int}
    (hH : ∀ hr' : ℤ, halfH P s hs w hr' ∈ S)
    (hPr_le : Pr ≤ maskAll) (hPc_le : Pc ≤ maskAll)
    (hPr_sub : ∀ x ≤ 120, testBit Pr x = true → x ∈ halfSet P)
    (hP_sub : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit Pc x = true)
    (hinv : ClassInv P s S w rem mergedM classes)
    (hstep : stepBoxHr hs Pr Pc rem mergedM classes hr = some (r', m', c')) :
    ClassInv P s S w r' m' c' := by
  unfold stepBoxHr at hstep; dsimp only at hstep
  set posMax := Nat.land (shiftMask Pc hr) rem
  set negMax := Nat.land (shiftMask Pc (hs - hr)) rem
  set posMin := Nat.land (shiftMask Pr hr) rem
  set negMin := Nat.land (shiftMask Pr (hs - hr)) rem
  set unc := maskSub (Nat.lor (maskSub posMax posMin) (maskSub negMax negMin)) (Nat.land posMin negMin)
  by_cases hunc : (unc != 0) = true
  · simp only [hunc, ↓reduceIte] at hstep; cases hstep
  · simp only [hunc] at hstep
    have hunc0 : unc = 0 := by
      have : (unc != 0) = false := Bool.eq_false_iff.mpr hunc
      simpa [bne] using this
    set defPos := maskSub posMin negMax
    set defNeg := maskSub negMin posMax
    have hposMax_le : posMax ≤ maskAll := land_le_maskAll_right hinv.rem_le
    have hnegMax_le : negMax ≤ maskAll := land_le_maskAll_right hinv.rem_le
    have hposMin_le : posMin ≤ maskAll := land_le_maskAll_right hinv.rem_le
    have hnegMin_le : negMin ≤ maskAll := land_le_maskAll_right hinv.rem_le
    have hdp_le : defPos ≤ maskAll := maskSub_le_maskAll hposMin_le
    have hdn_le : defNeg ≤ maskAll := maskSub_le_maskAll hnegMin_le
    have hPr_le_Pc : ∀ x ≤ 120, testBit Pr x = true → testBit Pc x = true :=
      fun x hx h => (hP_sub x (hPr_sub x hx h)).2
    have hdisj : Nat.land defPos defNeg = 0 := by
      refine beq_iff_eq.mp ((land_eq_zero_iff hdp_le hdn_le).mpr fun x hx ⟨h1, h2⟩ => ?_)
      rw [testBit_maskSub hx, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      have hpm : testBit posMax x = true := by
        rw [testBit_land, Bool.and_eq_true] at h1 ⊢
        obtain ⟨j, hj, hjeq, htj⟩ := (testBit_shiftMask_iff hPr_le hx).mp h1.1.1
        exact ⟨(testBit_shiftMask_iff hPc_le hx).mpr ⟨j, hj, hjeq, hPr_le_Pc j hj htj⟩, h1.1.2⟩
      rw [hpm] at h2; cases h2.2
    -- Key identity: `halfH P s hs w hr - (sumMask defPos - sumMask defNeg) ∈ S`!
    -- Rewrite `halfH` over `x ∈ Finset.range 121`!
    have hsum_P_shift : ∀ sh : ℤ,
        ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + sh) =
        ∑ x ∈ Finset.range 121,
          if ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + sh then hwFn P s w (x : ℤ) else 0 := by
      intro sh
      have hfilt : ((halfSet P).filter fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120).image
          (fun hp : ℕ => ((hp : ℤ) + sh).toNat) =
          (Finset.range 121).filter (fun x : ℕ => ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + sh) := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hp, ⟨hpm, h0, h120⟩, rfl⟩
          exact ⟨by omega, hp, hpm, by omega⟩
        · rintro ⟨hx, hp, hpm, hxeq⟩
          exact ⟨hp, ⟨hpm, by omega, by omega⟩, by omega⟩
      have hsplit : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + sh) =
          ∑ hp ∈ (halfSet P).filter (fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120),
            hwFn P s w ((hp : ℤ) + sh) := by
        rw [← Finset.sum_filter_add_sum_filter_not (halfSet P) (fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120)]
        have hz : ∑ hp ∈ (halfSet P).filter (fun hp : ℕ => ¬ (0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120)),
            hwFn P s w ((hp : ℤ) + sh) = 0 :=
          Finset.sum_eq_zero fun hp hpm => hwFn_zero_of_outside (by have := (Finset.mem_filter.mp hpm).2; omega)
        rw [hz, add_zero]
      have hinj : Set.InjOn (fun hp : ℕ => ((hp : ℤ) + sh).toNat)
          (((halfSet P).filter fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120) : Set ℕ) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at hab; omega
      rw [hsplit, ← Finset.sum_filter (s := Finset.range 121), ← hfilt, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun hp hpm => ?_
      have hbd := (Finset.mem_filter.mp hpm).2
      congr 1; omega
    have hH_rew : halfH P s hs w hr =
        ∑ x ∈ Finset.range 121,
          ((if ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + hr then hwFn P s w (x : ℤ) else 0) -
           (if ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + (hs - hr) then hwFn P s w (x : ℤ) else 0)) := by
      unfold halfH
      have hR : ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + hs - hr) =
          ∑ hp ∈ halfSet P, hwFn P s w ((hp : ℤ) + (hs - hr)) :=
        Finset.sum_congr rfl fun hp _ => by congr 1; ring
      rw [hR, hsum_P_shift hr, hsum_P_shift (hs - hr), Finset.sum_sub_distrib]
    have hdiff_S : (sumMask P s w defPos - sumMask P s w defNeg) - halfH P s hs w hr ∈ S := by
      rw [hH_rew]; unfold sumMask
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine S.sum_mem fun x hx => ?_
      have hx120 : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
      by_cases hrem : testBit rem x = true
      · -- Since `unc = 0`, at `x ∈ rem`, either `x ∈ posMin ∩ negMin`, OR `posMax = posMin` and `negMax = negMin`!
        have hunc_x : testBit unc x = false := by rw [hunc0, testBit_eq_nat, Nat.zero_testBit]
        dsimp only [unc] at hunc_x
        rw [testBit_maskSub hx120, testBit_lor, testBit_maskSub hx120, testBit_maskSub hx120,
            testBit_land (a := posMin)] at hunc_x
        have hp_imp_max : (∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + hr) → testBit posMax x = true := by
          rintro ⟨hp, hpm, hxeq⟩
          dsimp only [posMax]
          rw [testBit_land, hrem, Bool.and_true, testBit_shiftMask_iff hPc_le hx120]
          exact ⟨hp, (hP_sub hp hpm).1, hxeq, (hP_sub hp hpm).2⟩
        have hn_imp_max : (∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + (hs - hr)) → testBit negMax x = true := by
          rintro ⟨hp, hpm, hxeq⟩
          dsimp only [negMax]
          rw [testBit_land, hrem, Bool.and_true, testBit_shiftMask_iff hPc_le hx120]
          exact ⟨hp, (hP_sub hp hpm).1, hxeq, (hP_sub hp hpm).2⟩
        have hmin_imp_p : testBit posMin x = true → ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + hr := fun h => by
          dsimp only [posMin] at h
          rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hPr_le hx120] at h
          obtain ⟨j, hj, hjeq, htj⟩ := h.1
          exact ⟨j, hPr_sub j hj htj, hjeq⟩
        have hmin_imp_n : testBit negMin x = true → ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + (hs - hr) := fun h => by
          dsimp only [negMin] at h
          rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hPr_le hx120] at h
          obtain ⟨j, hj, hjeq, htj⟩ := h.1
          exact ⟨j, hPr_sub j hj htj, hjeq⟩
        have hmin_imp_max_p : testBit posMin x = true → testBit posMax x = true := fun h =>
          hp_imp_max (hmin_imp_p h)
        have hmin_imp_max_n : testBit negMin x = true → testBit negMax x = true := fun h =>
          hn_imp_max (hmin_imp_n h)
        dsimp only [defPos, defNeg]
        rw [testBit_maskSub hx120, testBit_maskSub hx120]
        cases hpm : testBit posMin x <;> cases hnm : testBit negMin x <;>
          cases hpM : testBit posMax x <;> cases hnM : testBit negMax x
        all_goals
          try (exfalso; exact Bool.false_ne_true (hpM.symm.trans (hmin_imp_max_p hpm)))
          try (exfalso; exact Bool.false_ne_true (hnM.symm.trans (hmin_imp_max_n hnm)))
          try (rw [hpm, hnm, hpM, hnM] at hunc_x; exact absurd hunc_x (by decide))
        · have hp0 : ¬ ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + hr := fun h => by rw [hp_imp_max h] at hpM; cases hpM
          have hn0 : ¬ ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + (hs - hr) := fun h => by rw [hn_imp_max h] at hnM; cases hnM
          simp [hp0, hn0, S.zero_mem]
        · have hp0 : ¬ ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + hr := fun h => by rw [hp_imp_max h] at hpM; cases hpM
          have hn1 := hmin_imp_n hnm
          simp [hp0, hn1, S.zero_mem]
        · have hp1 := hmin_imp_p hpm
          have hn0 : ¬ ∃ hp ∈ halfSet P, (x : ℤ) = (hp : ℤ) + (hs - hr) := fun h => by rw [hn_imp_max h] at hnM; cases hnM
          simp [hp1, hn0, S.zero_mem]
        · have hp1 := hmin_imp_p hpm
          have hn1 := hmin_imp_n hnm
          simp [hp1, hn1, S.zero_mem]
      · have hrf : testBit rem x = false := Bool.eq_false_iff.mpr hrem
        have hwx : hwFn P s w (x : ℤ) ∈ S := hinv.outside_mem x hx120 hrf
        have hsub0 : ∀ m, (testBit m x = true → testBit rem x = true) → testBit m x = false := fun m hm => by
          cases ht : testBit m x
          · rfl
          · rw [hm ht] at hrf; cases hrf
        have hdp0 : testBit defPos x = false := hsub0 defPos fun h => by
          rw [testBit_maskSub hx120, Bool.and_eq_true, testBit_land, Bool.and_eq_true] at h; exact h.1.2
        have hdn0 : testBit defNeg x = false := hsub0 defNeg fun h => by
          rw [testBit_maskSub hx120, Bool.and_eq_true, testBit_land, Bool.and_eq_true] at h; exact h.1.2
        simp only [hdp0, hdn0, Bool.false_eq_true, ↓reduceIte, sub_self, zero_sub]
        split_ifs
        · rw [sub_self, neg_zero]; exact S.zero_mem
        · rw [sub_zero]; exact S.neg_mem hwx
        · rw [zero_sub, neg_neg]; exact hwx
        · rw [sub_self, neg_zero]; exact S.zero_mem
    have heq_mem : sumMask P s w defPos - sumMask P s w defNeg ∈ S := by
      have := S.add_mem hdiff_S (hH hr); simpa only [sub_add_cancel] using this
    exact applyEq_sound hinv hdp_le hdn_le hdisj
      (fun x hx h => by rw [testBit_maskSub hx, Bool.and_eq_true, testBit_land, Bool.and_eq_true] at h; exact h.1.2)
      (fun x hx h => by rw [testBit_maskSub hx, Bool.and_eq_true, testBit_land, Bool.and_eq_true] at h; exact h.1.2)
      heq_mem hstep

lemma runHrStream_sound {P : Finset ℕ} {s hs : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {p0 p1 symK fuel wBits Pr Pc rem mergedM r' m' : Nat} {dir : Bool} {classes c' : List (Nat × Nat)}
    (hH : ∀ hr' : ℤ, halfH P s hs w hr' ∈ S)
    (hbox : BoxInv P p0 p1 symK Pr Pc)
    (hsymK_pos : 1 ≤ symK) (hsymK_le : symK ≤ p1 - p0)
    (hasymP : if dir then (p1 - symK ∈ halfSet P ∧ p0 + symK ∉ halfSet P)
              else (p0 + symK ∈ halfSet P ∧ p1 - symK ∉ halfSet P))
    (hinv : ClassInv P s S w rem mergedM classes)
    (hrun : runHrStream hs ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir Pr Pc fuel wBits rem mergedM classes =
      some (r', m', c')) :
    ClassInv P s S w r' m' c' := by
  have hstep_ok : ∀ (wb r m : Nat) (cs : List (Nat × Nat))
      (go : Bool) (wb' r1 m1 : Nat) (c1 : List (Nat × Nat)),
      ClassInv P s S w r m cs →
      runHrStep hs ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir Pr Pc wb r m cs =
        some (go, wb', r1, m1, c1) →
      ClassInv P s S w r1 m1 c1 := by
    intro wb r m cs go wb' r1 m1 c1 hi0 hst
    unfold runHrStep at hst; dsimp only at hst
    have hinv0 := dominoCascade_sound (fuel := 40) hH hbox.p0_mem hbox.p1_mem hbox.p_bounds
      hsymK_pos hsymK_le hbox.sym_init hasymP hi0
    rcases hd0 : dominoCascade ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir 40 r m cs with ⟨r0, m0, c0⟩
    rw [hd0] at hinv0 hst; dsimp only at hinv0 hst
    split_ifs at hst with hstop
    · injection hst with heq
      obtain ⟨_, _, hr, hm, hc⟩ : _ = go ∧ _ = wb' ∧ r0 = r1 ∧ m0 = m1 ∧ c0 = c1 := by
        simp only [Prod.mk.injEq] at heq; exact ⟨heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
      subst hr; subst hm; subst hc; exact hinv0
    · cases hs1 : stepBoxHr hs Pr Pc r0 m0 c0 ((Nat.land wb 255 : Int) - 121) with
      | none => rw [hs1] at hst; cases hst
      | some st1 =>
        rcases st1 with ⟨ra, ma, ca⟩
        rw [hs1] at hst; dsimp only at hst
        injection hst with heq
        obtain ⟨_, _, hr, hm, hc⟩ : _ = go ∧ _ = wb' ∧ ra = r1 ∧ ma = m1 ∧ ca = c1 := by
          simp only [Prod.mk.injEq] at heq; exact ⟨heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
        subst hr; subst hm; subst hc
        exact stepBoxHr_sound hH hbox.Pr_le hbox.Pc_le hbox.Pr_sub hbox.P_sub hinv0 hs1
  have htree_ok : ∀ (d wb r m : Nat) (cs : List (Nat × Nat))
      (go : Bool) (wb' r1 m1 : Nat) (c1 : List (Nat × Nat)),
      ClassInv P s S w r m cs →
      runHrStreamTree hs ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir Pr Pc d wb r m cs =
        some (go, wb', r1, m1, c1) →
      ClassInv P s S w r1 m1 c1 := by
    intro d
    induction d with
    | zero => exact hstep_ok
    | succ d ih =>
      intro wb r m cs go wb' r1 m1 c1 hi0 ht
      unfold runHrStreamTree at ht
      cases h1 : runHrStreamTree hs ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir Pr Pc d wb r m cs with
      | none => rw [h1] at ht; cases ht
      | some st1 =>
        rcases st1 with ⟨go1, wb1, rA, mA, cA⟩
        rw [h1] at ht
        have hi1 := ih wb r m cs go1 wb1 rA mA cA hi0 h1
        cases go1
        · injection ht with heq
          obtain ⟨_, _, hr, hm, hc⟩ : _ = go ∧ _ = wb' ∧ rA = r1 ∧ mA = m1 ∧ cA = c1 := by
            simp only [Prod.mk.injEq] at heq; exact ⟨heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
          subst hr; subst hm; subst hc; exact hi1
        · exact ih wb1 rA mA cA go wb' r1 m1 c1 hi1 ht
  unfold runHrStream at hrun
  cases h5 : runHrStreamTree hs ((p0 : ℤ) + (p1 : ℤ) + hs) symK dir Pr Pc 5 wBits rem mergedM classes with
  | none => rw [h5] at hrun; cases hrun
  | some st5 =>
    rcases st5 with ⟨go5, wb5, r5, m5, c5⟩
    rw [h5] at hrun
    cases go5
    · injection hrun with heq
      obtain ⟨hr, hm, hc⟩ : r5 = r' ∧ m5 = m' ∧ c5 = c' := by
        simp only [Prod.mk.injEq] at heq; exact heq
      subst hr; subst hm; subst hc
      exact htree_ok 5 wBits rem mergedM classes false wb5 r5 m5 c5 hinv h5
    · cases hrun

lemma runExactHrOps_sound {P : Finset ℕ} {s hs : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {pMask fuel wBits rem mergedM r' m' : Nat} {classes c' : List (Nat × Nat)}
    (hH : ∀ hr' : ℤ, halfH P s hs w hr' ∈ S)
    (hpM_le : pMask ≤ maskAll)
    (hpM_eq : ∀ x ≤ 120, testBit pMask x = true ↔ x ∈ halfSet P)
    (hP_le : ∀ x ∈ halfSet P, x ≤ 120)
    (hinv : ClassInv P s S w rem mergedM classes)
    (hrun : runExactHrOps hs pMask fuel wBits rem mergedM classes = some (r', m', c')) :
    ClassInv P s S w r' m' c' := by
  induction fuel generalizing wBits rem mergedM classes with
  | zero =>
    unfold runExactHrOps at hrun; split_ifs at hrun
    injection hrun with hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    exact hinv
  | succ fuel ih =>
    unfold runExactHrOps at hrun; dsimp only at hrun
    split_ifs at hrun with hstop
    · injection hrun with hst
      simp only [Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      exact hinv
    · cases hs1 : stepBoxHr hs pMask pMask rem mergedM classes ((Nat.land wBits 255 : Int) - 121) with
      | none => rw [hs1] at hrun; cases hrun
      | some st1 =>
        rw [hs1] at hrun
        rcases st1 with ⟨r1, m1, c1⟩
        have hinv1 := stepBoxHr_sound hH hpM_le hpM_le
          (fun x hx h => (hpM_eq x hx).mp h)
          (fun x hx => ⟨hP_le x hx, (hpM_eq x (hP_le x hx)).mpr hx⟩)
          hinv hs1
        exact ih hinv1 hrun

/-! ## Section 4: `checkBoxK1` Soundness (`¬ isExtraGK ∧ ¬ isLossGK`) -/

theorem checkBoxK1_sound {P : Finset ℕ} {s hs : ℤ} {p0 p1 symK Pr Pc rem mergedM : Nat}
    {classes : List (Nat × Nat)}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hbox : BoxInv P p0 p1 symK Pr Pc)
    (hinv_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
      (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w rem mergedM classes)
    (hk1 : checkBoxK1 hs p0 p1 Pr Pc rem mergedM classes = true) :
    ¬ isExtraGK (P, s) ∧ ¬ isLossGK (P, s) := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
  have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
  have hinv0 := hinv_all ⊥ (fun _ => 0) (fun hr => by simp [halfH, hwFn, wExt])
  unfold checkBoxK1 at hk1; dsimp only at hk1
  by_cases hrem0 : rem = 0
  · simp [hrem0] at hk1
  · have hremb : (rem == 0) = false := beq_false_of_ne hrem0
    simp only [hremb, Bool.false_eq_true, ↓reduceIte] at hk1
    -- Extract `(posM, negM)` from `pairOpt`
    have hpair : ∃ posM negM : Nat,
        posM ≤ maskAll ∧ negM ≤ maskAll ∧ Nat.land posM negM = 0 ∧
        Nat.lor posM negM = rem ∧
        (Nat.land rem (Nat.lor Pc (shiftMask Pc hs)) == 0) = true ∧
        checkBoxK1Loop hs Pr posM negM rem (maskSub Pc Pr) (-120) 241 = true ∧
        (∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ), (∀ hr : ℤ, halfH P s hs w hr ∈ S) →
          ∃ t : ℝ,
            (∀ x ≤ 120, testBit posM x = true → hwFn P s w (x : ℤ) - t ∈ S) ∧
            (∀ x ≤ 120, testBit negM x = true → hwFn P s w (x : ℤ) + t ∈ S)) := by
      rcases hcls : classes with _ | ⟨⟨pC, nC⟩, _ | ⟨_, _⟩⟩
      · simp only [hcls] at hk1
        by_cases hsing : (mergedM == 0 && Nat.land rem (rem - 1) == 0) = true
        · simp only [hsing, ↓reduceIte] at hk1
          simp only [Bool.and_eq_true, beq_iff_eq] at hsing
          by_cases hforb : (Nat.land (Nat.lor rem 0) (Nat.lor Pc (shiftMask Pc hs)) != 0) = true
          · simp only [hforb, ↓reduceIte] at hk1; cases hk1
          · simp only [hforb, Bool.false_eq_true, ↓reduceIte] at hk1
            have hforb0 : (Nat.land (Nat.lor rem 0) (Nat.lor Pc (shiftMask Pc hs)) == 0) = true := by
              have : (Nat.land (Nat.lor rem 0) (Nat.lor Pc (shiftMask Pc hs)) != 0) = false :=
                Bool.eq_false_iff.mpr hforb
              simpa [bne] using this
            rw [show Nat.lor rem 0 = rem from Nat.or_zero _] at hforb0 hk1
            obtain ⟨q, hqle, hqeq⟩ := singleton_mask_unique hinv0.rem_le hrem0 hsing.2
            refine ⟨rem, 0, hinv0.rem_le, Nat.zero_le _, by simp, Nat.or_zero _, hforb0, hk1, ?_⟩
            intro S w _
            refine ⟨hwFn P s w (q : ℤ), fun x _ hx => ?_, fun _ _ h => by simp [testBit_eq_nat] at h⟩
            rw [hqeq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
        · simp only [hsing] at hk1; cases hk1
      · simp only [hcls] at hk1
        by_cases hcov : (Nat.lor pC nC == rem) = true
        · simp only [hcov, ↓reduceIte] at hk1
          have hcov' : Nat.lor pC nC = rem := beq_iff_eq.mp hcov
          by_cases hforb : (Nat.land (Nat.lor pC nC) (Nat.lor Pc (shiftMask Pc hs)) != 0) = true
          · simp only [hforb, ↓reduceIte] at hk1; cases hk1
          · simp only [hforb, Bool.false_eq_true, ↓reduceIte] at hk1
            have hforb0 : (Nat.land rem (Nat.lor Pc (shiftMask Pc hs)) == 0) = true := by
              have : (Nat.land (Nat.lor pC nC) (Nat.lor Pc (shiftMask Pc hs)) != 0) = false :=
                Bool.eq_false_iff.mpr hforb
              rw [hcov'] at this; simpa [bne] using this
            rw [hcov'] at hk1
            have hv0 := hinv0.cls_valid (pC, nC) (by rw [hcls]; simp)
            refine ⟨pC, nC, hv0.1, hv0.2.1, hv0.2.2.1, hcov', hforb0, hk1, ?_⟩
            intro S w hH
            have hinvS := hinv_all S w hH
            exact (hinvS.cls_valid (pC, nC) (by rw [hcls]; simp)).2.2.2.2
        · simp only [hcov] at hk1; cases hk1
      · simp only [hcls] at hk1; cases hk1
    obtain ⟨posM, negM, hpos_le, hneg_le, hpn_disj, hpn_lor, hforb0, hloop_ok, hcls_S⟩ := hpair
    -- Every `x ∈ rem` has `fromHalf x ∈ EGK P s` (since `rem ⊆ maskUA` and `rem ∩ (Pc ∪ (Pc + hs)) = ∅`!)
    have hrem_in_E : ∀ x ≤ 120, testBit rem x = true → fromHalf x ∈ EGK P s := by
      intro x hx htr
      have hUA := hinv0.rem_sub_UA x hx htr
      obtain ⟨hxU, hxNA⟩ := mem_UGK_sdiff_AGK_iff.mpr ⟨x, hx, rfl, hUA⟩
      refine Finset.mem_sdiff.mpr ⟨hxU, fun hunion => ?_⟩
      have hno := (land_eq_zero_iff hinv0.rem_le
        (lor_le_maskAll hbox.Pc_le (shiftMask_le_maskAll hbox.Pc_le _))).mp hforb0 x hx
      rw [Finset.mem_union, Finset.mem_union] at hunion
      rcases hunion with (hA | hP) | hQ
      · exact hxNA hA
      · have hxPc := (hbox.P_sub x ((mem_halfSet_iff hPU).mpr hP)).2
        exact hno ⟨htr, by rw [testBit_lor, hxPc]; rfl⟩
      · rw [QGK_eq_image] at hQ
        obtain ⟨p, hpP, hpeq⟩ := Finset.mem_image.mp hQ
        obtain ⟨hp, hple, rfl, _⟩ := mem_UGK_iff.mp (hPU hpP)
        have hcast := toNat_add_s_eq (hPU hpP) hsI
        have hxeq : (x : ℤ) = (hp : ℤ) + hs := by
          rw [hpeq] at hcast; unfold fromHalf at hcast; omega
        have hpPc := (hbox.P_sub hp ((mem_halfSet_iff hPU).mpr hpP)).2
        have hsh : testBit (shiftMask Pc hs) x = true :=
          (testBit_shiftMask_iff hbox.Pc_le hx).mpr ⟨hp, hple, hxeq, hpPc⟩
        exact hno ⟨htr, by rw [testBit_lor, hsh]; simp⟩
    -- Define the ±1 class vector `vCls` supported on `rem ⊆ E`!
    let vCls : ℕ → ℝ := fun y =>
      if hy : y ∈ EGK P s then
        let hx := (y - 263) / 2
        if testBit posM hx then 1 else if testBit negM hx then -1 else 0
      else 0
    have hvCls_hw : ∀ z : ℤ, hwFn P s vCls z =
        if 0 ≤ z ∧ z ≤ 120 then
          if testBit posM z.toNat then 1 else if testBit negM z.toNat then -1 else 0
        else 0 := by
      intro z
      by_cases hb : 0 ≤ z ∧ z ≤ 120
      · simp only [hb, and_self, ↓reduceIte]
        have hzeq : z = (z.toNat : ℤ) := by omega
        rw [hzeq, hwFn_eq_wExt, Int.toNat_natCast]
        by_cases hp : testBit posM z.toNat = true
        · have htr : testBit rem z.toNat = true := by rw [← hpn_lor, testBit_lor, hp]; rfl
          have hE := hrem_in_E z.toNat (by omega) htr
          have hdiv : (fromHalf z.toNat - 263) / 2 = z.toNat := by unfold fromHalf; omega
          simp only [hE, ↓reduceIte, vCls, ↓reduceDIte, hdiv, hp]
        · by_cases hn : testBit negM z.toNat = true
          · have htr : testBit rem z.toNat = true := by rw [← hpn_lor, testBit_lor, hn]; simp
            have hE := hrem_in_E z.toNat (by omega) htr
            have hdiv : (fromHalf z.toNat - 263) / 2 = z.toNat := by unfold fromHalf; omega
            simp only [hE, ↓reduceIte, vCls, ↓reduceDIte, hdiv, hp, hn]
          · by_cases hE : fromHalf z.toNat ∈ EGK P s
            · have hdiv : (fromHalf z.toNat - 263) / 2 = z.toNat := by unfold fromHalf; omega
              simp only [hE, ↓reduceIte, vCls, ↓reduceDIte, hdiv, hp, hn]
            · simp [hE, hp, hn]
      · simp only [hb, ↓reduceIte]
        exact hwFn_zero_of_outside (by omega)
    -- Prove `∀ hr : ℤ, halfH P s hs vCls hr = 0` from `checkBoxK1Loop = true`!
    have hvCls_H : ∀ hr : ℤ, halfH P s hs vCls hr = 0 := by
      intro hr
      obtain ⟨hlo_le, _, hlo_min⟩ := ctz121_spec hrem0 hinv0.rem_le
      obtain ⟨hhi_le, _, hhi_max⟩ := msb121_spec hrem0 hinv0.rem_le
      set lo := ctz121 rem; set hi := msb121 rem
      have hv_out_lo_hi : ∀ z : ℤ, (z < (lo : ℤ) ∨ (hi : ℤ) < z) → hwFn P s vCls z = 0 := fun z hz => by
        rw [hvCls_hw]; split_ifs with hb hp hn
        · exfalso
          have htr : testBit rem z.toNat = true := by rw [← hpn_lor, testBit_lor, hp]; rfl
          rcases hz with h1 | h2
          · rw [hlo_min z.toNat (by omega)] at htr; cases htr
          · rw [hhi_max z.toNat (by omega)] at htr; cases htr
        · exfalso
          have htr : testBit rem z.toNat = true := by rw [← hpn_lor, testBit_lor, hn]; simp
          rcases hz with h1 | h2
          · rw [hlo_min z.toNat (by omega)] at htr; cases htr
          · rw [hhi_max z.toNat (by omega)] at htr; cases htr
        · rfl
        · rfl
      -- By symmetry `halfH (hs - hr) = -halfH hr`, suffices to show `halfH hr = 0` for `hr ∈ [lo - p1, hi - p0]`!
      have hcore : ∀ hr' : ℤ, (lo : ℤ) - (p1 : ℤ) ≤ hr' → hr' ≤ (hi : ℤ) - (p0 : ℤ) →
          halfH P s hs vCls hr' = 0 := by
        intro hr' hge hle
        have hlo_le_hi : lo ≤ hi := by
          have := (ctz121_spec hrem0 hinv0.rem_le).2.1
          by_contra hgt; push Not at hgt
          rw [hhi_max lo (by omega)] at this; cases this
        have hhi_le : hi ≤ 120 := (msb121_spec hrem0 hinv0.rem_le).1
        have hp0_le_p1 : p0 ≤ p1 := (hbox.p_bounds p0 hbox.p0_mem).2
        have hp1_le : p1 ≤ 120 := (hbox.P_sub p1 hbox.p1_mem).1
        have hrow := allIntRangeTree_eq_true hloop_ok (hr' + 120).toNat
          (by omega) (by omega)
        have hhr'_eq : (-120 : Int) + (((hr' + 120).toNat : Nat) : Int) = hr' := by omega
        rw [hhr'_eq] at hrow
        unfold checkBoxK1Row at hrow; dsimp only at hrow
        obtain ⟨huOk, hprBal'⟩ := Bool.and_eq_true _ _ |>.mp hrow
        have hprBal := beq_iff_eq.mp hprBal'
        -- Split `halfSet P` into `hp ∈ Pr` and `hp ∈ undec = maskSub Pc Pr`!
        have hP_split : ∀ f : ℕ → ℝ, ∑ hp ∈ halfSet P, f hp =
            (∑ hp ∈ (Finset.range 121).filter (fun x => testBit Pr x = true), f hp) +
            (∑ hp ∈ (halfSet P).filter (fun x => testBit (maskSub Pc Pr) x = true), f hp) := by
          intro f
          rw [← Finset.sum_filter_add_sum_filter_not (halfSet P) (fun x => testBit Pr x = true)]
          congr 1
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x; simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hxP, htx⟩; exact ⟨by have := (hbox.P_sub x hxP).1; omega, htx⟩
            · rintro ⟨hx, htx⟩; exact ⟨hbox.Pr_sub x (by omega) htx, htx⟩
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxP, hnf⟩
              have hxf : testBit Pr x = false := Bool.eq_false_iff.mpr hnf
              have hx120 := (hbox.P_sub x hxP).1
              exact ⟨hxP, by rw [testBit_maskSub hx120, (hbox.P_sub x hxP).2, hxf]; rfl⟩
            · rintro ⟨hxP, htu⟩
              have hx120 := (hbox.P_sub x hxP).1
              rw [testBit_maskSub hx120, Bool.and_eq_true, Bool.not_eq_true'] at htu
              exact ⟨hxP, by rw [htu.2]; decide⟩
        unfold halfH
        rw [← Finset.sum_sub_distrib, hP_split]
        -- Part A: Every `hp ∈ halfSet P ∩ undec` has `vCls(hp + hr') = vCls(hp + hs - hr')` by `huOk`!
        have hU_zero : ∑ hp ∈ (halfSet P).filter (fun x => testBit (maskSub Pc Pr) x = true),
            (hwFn P s vCls ((hp : ℤ) + hr') - hwFn P s vCls ((hp : ℤ) + hs - hr')) = 0 := by
          refine Finset.sum_eq_zero fun hp hpm => ?_
          obtain ⟨hpP, hpu⟩ := Finset.mem_filter.mp hpm
          have hp120 := (hbox.P_sub hp hpP).1
          have hune : maskSub Pc Pr ≠ 0 := by
            intro h0; rw [h0, testBit_eq_nat, Nat.zero_testBit] at hpu; cases hpu
          have huneb : (maskSub Pc Pr == 0) = false := beq_false_of_ne hune
          simp only [huneb, Bool.false_eq_true, ↓reduceIte] at huOk
          set hitU := Nat.land (maskSub Pc Pr) (Nat.lor (shiftMask rem (-hr')) (shiftMask rem (hr' - hs)))
          have hhit_le : hitU ≤ maskAll := land_le_maskAll_left (maskSub_le_maskAll hbox.Pc_le)
          by_cases hhit : testBit hitU hp = true
          · have hhit_ne : hitU ≠ 0 := by intro h0; rw [h0, testBit_eq_nat, Nat.zero_testBit] at hhit; cases hhit
            have hhitb : (hitU == 0) = false := beq_false_of_ne hhit_ne
            simp only [hhitb, Bool.false_eq_true, ↓reduceIte] at huOk
            have hmem := (mem_bitsOfFast_iff hhit_le).mpr ⟨hp120, hhit⟩
            have hall := List.all_eq_true.mp huOk hp hmem
            simp only [beq_iff_eq] at hall
            rw [hvCls_hw, hvCls_hw]
            have hcast : ∀ z : ℤ,
                (if 0 ≤ z ∧ z ≤ 120 then if testBit posM z.toNat = true then (1 : ℝ) else if testBit negM z.toNat = true then -1 else 0 else 0) =
                ((if z ≥ 0 && z ≤ 120 then if testBit posM z.toNat = true then (1 : Int) else if testBit negM z.toNat = true then -1 else 0 else 0 : Int) : ℝ) := by
              intro z; by_cases h : 0 ≤ z ∧ z ≤ 120 <;> simp [h]
            rw [hcast, hcast, hall, sub_self]
          · -- `hp ∉ hitU` means NEITHER `hp + hr'` NOR `hp + hs - hr'` is in `rem`!
            have hnot_rem : ∀ sh : ℤ, (sh = hr' ∨ sh = hs - hr') →
                hwFn P s vCls ((hp : ℤ) + sh) = 0 := fun sh hsh => by
              rw [hvCls_hw]; split_ifs with hb hp' hn'
              · exfalso; apply hhit
                have htr : testBit rem ((hp : ℤ) + sh).toNat = true := by rw [← hpn_lor, testBit_lor, hp']; rfl
                rw [testBit_land, hpu, Bool.true_and, testBit_lor, Bool.or_eq_true]
                rcases hsh with rfl | rfl
                · left; exact (testBit_shiftMask_iff hinv0.rem_le hp120).mpr ⟨_, by omega, by omega, htr⟩
                · right; exact (testBit_shiftMask_iff hinv0.rem_le hp120).mpr ⟨_, by omega, by omega, htr⟩
              · exfalso; apply hhit
                have htr : testBit rem ((hp : ℤ) + sh).toNat = true := by rw [← hpn_lor, testBit_lor, hn']; simp
                rw [testBit_land, hpu, Bool.true_and, testBit_lor, Bool.or_eq_true]
                rcases hsh with rfl | rfl
                · left; exact (testBit_shiftMask_iff hinv0.rem_le hp120).mpr ⟨_, by omega, by omega, htr⟩
                · right; exact (testBit_shiftMask_iff hinv0.rem_le hp120).mpr ⟨_, by omega, by omega, htr⟩
              · rfl
              · rfl
            have h1 := hnot_rem hr' (Or.inl rfl)
            have h2 := hnot_rem (hs - hr') (Or.inr rfl)
            have harg : (hp : ℤ) + hs - hr' = (hp : ℤ) + (hs - hr') := by ring
            rw [h1, harg, h2, sub_self]
        -- Part B: Sum over `hp ∈ Pr` equals `(popcnt(Pr+hr' & posM) - popcnt(Pr+hr' & negM)) - (popcnt(Pr+hs-hr' & posM) - popcnt(Pr+hs-hr' & negM)) = 0` by `hprBal`!
        have hPr_sum : ∀ (sh : ℤ),
            ∑ hp ∈ (Finset.range 121).filter (fun x => testBit Pr x = true), hwFn P s vCls ((hp : ℤ) + sh) =
            (popcnt121 (Nat.land (shiftMask Pr sh) posM) : ℝ) -
            (popcnt121 (Nat.land (shiftMask Pr sh) negM) : ℝ) := by
          intro sh
          have hcard_eq : ∀ (M : Nat), M ≤ maskAll →
              (popcnt121 (Nat.land (shiftMask Pr sh) M) : ℝ) =
              ∑ hp ∈ (Finset.range 121).filter (fun x => testBit Pr x = true),
                if 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120 ∧ testBit M ((hp : ℤ) + sh).toNat = true then (1 : ℝ) else 0 := by
            intro M hM
            rw [popcnt121_eq_card_range (land_le_maskAll_right hM)]
            have hbij : ((Finset.range 121).filter (fun x : ℕ => testBit (Nat.land (shiftMask Pr sh) M) x = true)).card =
                (((Finset.range 121).filter (fun x : ℕ => testBit Pr x = true)).filter
                  (fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120 ∧ testBit M ((hp : ℤ) + sh).toNat = true)).card := by
              refine Finset.card_bij (fun x _ => ((x : ℤ) - sh).toNat) ?_ ?_ ?_
              · intro x hx
                obtain ⟨hxR, htx⟩ := Finset.mem_filter.mp hx
                have hx120 : x ≤ 120 := by have := Finset.mem_range.mp hxR; omega
                rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hbox.Pr_le hx120] at htx
                obtain ⟨⟨j, hj, hjeq, htj⟩, htM⟩ := htx
                have hto : ((x : ℤ) - sh).toNat = j := by omega
                rw [hto]; simp only [Finset.mem_filter, Finset.mem_range]
                refine ⟨⟨by omega, htj⟩, by omega, by omega, ?_⟩
                have : ((j : ℤ) + sh).toNat = x := by omega
                rwa [this]
              · intro a ha b hb hab
                obtain ⟨haR, hta⟩ := Finset.mem_filter.mp ha
                obtain ⟨hbR, htb⟩ := Finset.mem_filter.mp hb
                rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hbox.Pr_le (by have := Finset.mem_range.mp haR; omega)] at hta
                rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hbox.Pr_le (by have := Finset.mem_range.mp hbR; omega)] at htb
                obtain ⟨⟨ja, _, hja, _⟩, _⟩ := hta
                obtain ⟨⟨jb, _, hjb, _⟩, _⟩ := htb
                omega
              · intro hp hpm
                simp only [Finset.mem_filter, Finset.mem_range] at hpm
                obtain ⟨⟨hpR, htp⟩, h0, h120, htM⟩ := hpm
                refine ⟨((hp : ℤ) + sh).toNat, ?_, by omega⟩
                simp only [Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, ?_⟩
                rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hbox.Pr_le (by omega)]
                exact ⟨⟨hp, by omega, by omega, htp⟩, htM⟩
            rw [hbij, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun hp _ => ?_
            split_ifs <;> simp
          rw [hcard_eq posM hpos_le, hcard_eq negM hneg_le, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun hp _ => ?_
          rw [hvCls_hw]
          by_cases hb : 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120
          · have hno := (land_eq_zero_iff hpos_le hneg_le).mp (beq_iff_eq.mpr hpn_disj)
              ((hp : ℤ) + sh).toNat (by omega)
            cases hp' : testBit posM ((hp : ℤ) + sh).toNat <;>
              cases hn' : testBit negM ((hp : ℤ) + sh).toNat
            · simp [hb.1, hb.2]
            · simp [hb.1, hb.2]
            · simp [hb.1, hb.2]
            · exfalso; exact hno ⟨hp', hn'⟩
          · have hnot1 : ¬ (0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120 ∧ testBit posM ((hp : ℤ) + sh).toNat = true) :=
              fun h => hb ⟨h.1, h.2.1⟩
            have hnot2 : ¬ (0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120 ∧ testBit negM ((hp : ℤ) + sh).toNat = true) :=
              fun h => hb ⟨h.1, h.2.1⟩
            simp only [hb, hnot1, hnot2, ↓reduceIte, sub_self]
        rw [hU_zero, add_zero, Finset.sum_sub_distrib, hPr_sum hr']
        have hR' : ∑ hp ∈ (Finset.range 121).filter (fun x => testBit Pr x = true),
            hwFn P s vCls ((hp : ℤ) + hs - hr') =
            ∑ hp ∈ (Finset.range 121).filter (fun x => testBit Pr x = true),
            hwFn P s vCls ((hp : ℤ) + (hs - hr')) :=
          Finset.sum_congr rfl fun hp _ => by congr 1; ring
        rw [hR', hPr_sum (hs - hr')]
        have hbalR : ((popcnt121 (Nat.land (shiftMask Pr hr') posM) : Int) +
            (popcnt121 (Nat.land (shiftMask Pr (hs - hr')) negM) : Int) : ℝ) =
            ((popcnt121 (Nat.land (shiftMask Pr hr') negM) : Int) +
            (popcnt121 (Nat.land (shiftMask Pr (hs - hr')) posM) : Int) : ℝ) := by
          exact_mod_cast hprBal
        push_cast at hbalR; linarith
      by_cases h1 : (lo : ℤ) - (p1 : ℤ) ≤ hr ∧ hr ≤ (hi : ℤ) - (p0 : ℤ)
      · exact hcore hr h1.1 h1.2
      · by_cases h2 : (lo : ℤ) - (p1 : ℤ) ≤ hs - hr ∧ hs - hr ≤ (hi : ℤ) - (p0 : ℤ)
        · have hsym := @halfH_sym P s hs vCls (hs - hr)
          have hss : hs - (hs - hr) = hr := by ring
          rw [hss, hcore (hs - hr) h2.1 h2.2, neg_zero] at hsym
          exact hsym
        · unfold halfH
          have hL0 : ∑ hp ∈ halfSet P, hwFn P s vCls ((hp : ℤ) + hr) = 0 :=
            Finset.sum_eq_zero fun hp hpm => by
              have hb := hbox.p_bounds hp hpm
              exact hv_out_lo_hi _ (by omega)
          have hR0 : ∑ hp ∈ halfSet P, hwFn P s vCls ((hp : ℤ) + hs - hr) = 0 :=
            Finset.sum_eq_zero fun hp hpm => by
              have hb := hbox.p_bounds hp hpm
              exact hv_out_lo_hi _ (by omega)
          rw [hL0, hR0, sub_self]
    -- Now prove BOTH `¬ isExtraGK (P, s)` AND `¬ isLossGK (P, s)`!
    obtain ⟨hq0_le, hq0_bit, _⟩ := ctz121_spec hrem0 hinv0.rem_le
    set q0 := ctz121 rem
    have hq0E : fromHalf q0 ∈ EGK P s := hrem_in_E q0 hq0_le hq0_bit
    constructor
    · -- Part 1: `¬ isExtraGK (P, s)` because `saturateGK {fromHalf q0}` holds AND `¬ recoverGK ∅`!
      rintro ⟨F, hFE, hrecF, hnoSat⟩
      have hF_ne : F ≠ ∅ := by
        intro hF0; subst hF0
        have hMv : ∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * vCls x = 0 := fun d hd =>
          mem_bot_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq ⊥ vCls).mpr
            (fun hr => mem_bot_iff.mpr (hvCls_H hr)) d hd)
        have hv0 := hrecF vCls (fun _ h => by cases h) hMv (fromHalf q0) hq0E
        have hdiv : (fromHalf q0 - 263) / 2 = q0 := by unfold fromHalf; omega
        dsimp only [vCls] at hv0
        simp only [hq0E, ↓reduceDIte, hdiv] at hv0
        rw [← hpn_lor, testBit_lor, Bool.or_eq_true] at hq0_bit
        rcases hq0_bit with hp | hn
        · simp [hp] at hv0
        · have hnp : testBit posM q0 = false := by
            cases ht : testBit posM q0
            · rfl
            · exfalso; exact (land_eq_zero_iff hpos_le hneg_le).mp (beq_iff_eq.mpr hpn_disj) q0 hq0_le ⟨ht, hn⟩
          simp [hnp, hn] at hv0
      have hF_card : ({fromHalf q0} : Finset ℕ).card ≤ F.card := by
        rw [Finset.card_singleton]
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF_ne)
      have hsat1 : saturateGK P s {fromHalf q0} := by
        intro w hw1 hMw x hxE
        have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ zSubgroup :=
          (M_mem_subgrp_iff_halfH ht hs_eq zSubgroup w).mp fun d hd => mem_zSubgroup_iff.mpr (hMw d hd)
        have hinvZ := hinv_all zSubgroup w hH
        obtain ⟨t, htp, htn⟩ := hcls_S zSubgroup w hH
        have hq0Z : hwFn P s w (q0 : ℤ) ∈ zSubgroup := by
          rw [hwFn_eq_wExt]; simp only [hq0E, ↓reduceIte]
          exact mem_zSubgroup_iff.mpr (hw1 _ (Finset.mem_singleton.mpr rfl))
        have htZ : t ∈ zSubgroup := by
          rw [← hpn_lor, testBit_lor, Bool.or_eq_true] at hq0_bit
          rcases hq0_bit with hp | hn
          · have := zSubgroup.sub_mem hq0Z (htp q0 hq0_le hp); simpa only [sub_sub_cancel] using this
          · have := zSubgroup.sub_mem (htn q0 hq0_le hn) hq0Z; simpa only [add_sub_cancel_left] using this
        obtain ⟨hx, hx120, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
        rw [← mem_zSubgroup_iff]
        have hwx : w (fromHalf hx) = hwFn P s w (hx : ℤ) := by rw [hwFn_eq_wExt]; simp [hxE]
        rw [hwx]
        cases htr : testBit rem hx
        · exact hinvZ.outside_mem hx hx120 htr
        · rw [← hpn_lor, testBit_lor, Bool.or_eq_true] at htr
          rcases htr with hp | hn
          · have := zSubgroup.add_mem (htp hx hx120 hp) htZ; simpa only [sub_add_cancel] using this
          · have := zSubgroup.sub_mem (htn hx hx120 hn) htZ; simpa only [add_sub_cancel_right] using this
      exact hnoSat {fromHalf q0} (Finset.singleton_subset_iff.mpr hq0E) hF_card hsat1
    · -- Part 2: `¬ isLossGK (P, s)` because `vCls` (or `-vCls` or `0`) is a binary valid vector dominating `w`!
      rintro ⟨w, hval, hstrict⟩
      have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ (⊥ : AddSubgroup ℝ) := fun hr =>
        mem_bot_iff.mpr (((validGK_iff_halfH ht hs_eq w).mp hval).2 hr)
      have hinv0w := hinv_all ⊥ w hH
      obtain ⟨t, htp, htn⟩ := hcls_S ⊥ w hH
      by_cases hneg0 : negM = 0
      · -- `vCls` is binary `{0, 1}` and dominates `w`!
        have hv_bin : ∀ x ∈ EGK P s, vCls x = 0 ∨ vCls x = 1 := fun x hxE => by
          dsimp only [vCls]; simp only [hxE, ↓reduceDIte, hneg0, testBit_eq_nat, Nat.zero_testBit,
            Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
        have hv_val : validGK P s vCls :=
          (validGK_iff_halfH ht hs_eq vCls).mpr
            ⟨fun x hxE => by rcases hv_bin x hxE with h | h <;> rw [h] <;> norm_num, hvCls_H⟩
        have hle : ∀ x ∈ EGK P s ∩ BGK, w x ≤ vCls x := fun x hx => by
          have hxE := (Finset.mem_inter.mp hx).1
          obtain ⟨hx', hx120, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
          have hdiv : (fromHalf hx' - 263) / 2 = hx' := by unfold fromHalf; omega
          dsimp only [vCls]; simp only [hxE, ↓reduceDIte, hdiv, hneg0, testBit_eq_nat, Nat.zero_testBit,
            Bool.false_eq_true, ↓reduceIte]
          split_ifs with hp
          · exact (hval.1 _ hxE).2
          · have htr : testBit rem hx' = false := by
              rw [← hpn_lor, hneg0, show Nat.lor posM 0 = posM from Nat.or_zero _, testBit_eq_nat]
              exact Bool.eq_false_iff.mpr hp
            have hw0 := mem_bot_iff.mp (hinv0w.outside_mem hx' hx120 htr)
            rw [hwFn_eq_wExt] at hw0; simp only [hxE, ↓reduceIte] at hw0; linarith
        linarith [hstrict vCls hv_val hv_bin, Finset.sum_le_sum hle]
      · by_cases hpos0 : posM = 0
        · -- `-vCls` is binary `{0, 1}` and dominates `w`!
          let vNeg : ℕ → ℝ := fun x => -vCls x
          have hv_bin : ∀ x ∈ EGK P s, vNeg x = 0 ∨ vNeg x = 1 := fun x hxE => by
            dsimp only [vNeg, vCls]; simp only [hxE, ↓reduceDIte, hpos0, testBit_eq_nat, Nat.zero_testBit,
              Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
          have hv_H : ∀ hr : ℤ, halfH P s hs vNeg hr = 0 := fun hr => by
            have := halfH_smul (P := P) (s := s) (hs := hs) (-1) vCls hr
            have heq : (fun x => (-1 : ℝ) * vCls x) = vNeg := funext fun x => by dsimp only [vNeg]; ring
            rw [heq, hvCls_H hr, mul_zero] at this; exact this
          have hv_val : validGK P s vNeg :=
            (validGK_iff_halfH ht hs_eq vNeg).mpr
              ⟨fun x hxE => by rcases hv_bin x hxE with h | h <;> rw [h] <;> norm_num, hv_H⟩
          have hle : ∀ x ∈ EGK P s ∩ BGK, w x ≤ vNeg x := fun x hx => by
            have hxE := (Finset.mem_inter.mp hx).1
            obtain ⟨hx', hx120, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
            have hdiv : (fromHalf hx' - 263) / 2 = hx' := by unfold fromHalf; omega
            dsimp only [vNeg, vCls]; simp only [hxE, ↓reduceDIte, hdiv, hpos0, testBit_eq_nat, Nat.zero_testBit,
              Bool.false_eq_true, ↓reduceIte]
            split_ifs with hn
            · have := (hval.1 _ hxE).2; linarith
            · have htr : testBit rem hx' = false := by
                rw [← hpn_lor, hpos0, show Nat.lor 0 negM = negM from Nat.zero_or _, testBit_eq_nat]
                exact Bool.eq_false_iff.mpr hn
              have hw0 := mem_bot_iff.mp (hinv0w.outside_mem hx' hx120 htr)
              rw [hwFn_eq_wExt] at hw0; simp only [hxE, ↓reduceIte] at hw0; linarith
          linarith [hstrict vNeg hv_val hv_bin, Finset.sum_le_sum hle]
        · -- Both `posM ≠ 0` and `negM ≠ 0`, so `0 ≤ t` and `0 ≤ -t`, hence `t = 0` and `w = 0` on `E`!
          obtain ⟨hqp_le, hqp_bit, _⟩ := ctz121_spec hpos0 hpos_le
          obtain ⟨hqn_le, hqn_bit, _⟩ := ctz121_spec hneg0 hneg_le
          have hqpE : fromHalf (ctz121 posM) ∈ EGK P s :=
            hrem_in_E _ hqp_le (by rw [← hpn_lor, testBit_lor, hqp_bit]; rfl)
          have hqnE : fromHalf (ctz121 negM) ∈ EGK P s :=
            hrem_in_E _ hqn_le (by rw [← hpn_lor, testBit_lor, hqn_bit]; simp)
          have ht_ge0 : 0 ≤ t := by
            have h1 := mem_bot_iff.mp (htp _ hqp_le hqp_bit)
            rw [hwFn_eq_wExt] at h1; simp only [hqpE, ↓reduceIte] at h1
            linarith [(hval.1 _ hqpE).1]
          have ht_le0 : t ≤ 0 := by
            have h1 := mem_bot_iff.mp (htn _ hqn_le hqn_bit)
            rw [hwFn_eq_wExt] at h1; simp only [hqnE, ↓reduceIte] at h1
            linarith [(hval.1 _ hqnE).1]
          have ht0 : t = 0 := le_antisymm ht_le0 ht_ge0
          have hv0_val : validGK P s (fun _ => 0) :=
            (validGK_iff_halfH ht hs_eq (fun _ => 0)).mpr
              ⟨fun _ _ => by norm_num, fun hr => by simp [halfH, hwFn, wExt]⟩
          have hle : ∀ x ∈ EGK P s ∩ BGK, w x ≤ (0 : ℝ) := fun x hx => by
            have hxE := (Finset.mem_inter.mp hx).1
            obtain ⟨hx', hx120, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
            have hwx0 : hwFn P s w (hx' : ℤ) = 0 := by
              cases htr : testBit rem hx'
              · exact mem_bot_iff.mp (hinv0w.outside_mem hx' hx120 htr)
              · rw [← hpn_lor, testBit_lor, Bool.or_eq_true] at htr
                rcases htr with hp | hn
                · have := mem_bot_iff.mp (htp hx' hx120 hp); linarith
                · have := mem_bot_iff.mp (htn hx' hx120 hn); linarith
            rw [hwFn_eq_wExt] at hwx0; simp only [hxE, ↓reduceIte] at hwx0; linarith
          linarith [hstrict (fun _ => 0) hv0_val (fun _ _ => Or.inl rfl), Finset.sum_le_sum hle]

end

end Gk04

