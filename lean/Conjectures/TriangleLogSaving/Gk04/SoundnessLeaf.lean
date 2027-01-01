import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.BitmaskLemmas
import Conjectures.TriangleLogSaving.Gk04.Algebra
import Conjectures.TriangleLogSaving.Gk04.SoundnessCore
import Conjectures.TriangleLogSaving.Gk04.SoundnessBox
import Conjectures.TriangleLogSaving.Gk04.SoundnessElim

namespace Gk04

open Classical

noncomputable section

private lemma fromHalf_inv (x : ℕ) : (fromHalf x - 263) / 2 = x := by
  unfold fromHalf; omega

private lemma testBit_false_of_gt120 {m : Nat} (hm : m ≤ maskAll) {k : Nat} (hk : 120 < k) :
    testBit m k = false := by
  cases h : testBit m k
  · rfl
  · exfalso
    have h1 : 2 ^ k ≤ m := Nat.ge_two_pow_of_testBit (by rwa [← testBit_eq_nat])
    have h2 : 2 ^ k < 2 ^ 121 := lt_of_le_of_lt (le_trans h1 hm) (by unfold maskAll; norm_num)
    have h3 : k < 121 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega

private lemma mem_bitsOfTree_of_testBit : ∀ (d m lo k : Nat),
    lo ≤ k → k < lo + 2 ^ d → m.testBit (k - lo) = true → k ∈ bitsOfTree d m lo
  | 0, m, lo, k, hle, hlt, htb => by
    have hk : k = lo := by omega
    subst hk
    have h0 : m.testBit 0 = true := by simpa using htb
    rw [Nat.testBit_zero] at h0
    have h1 : m % 2 = 1 := of_decide_eq_true h0
    unfold bitsOfTree; simp [h1]
  | d + 1, m, lo, k, hle, hlt, htb => by
    have hm0 : m ≠ 0 := by intro h; subst h; simp at htb
    unfold bitsOfTree
    simp only [beq_iff_eq, hm0, ↓reduceIte]
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
    set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)
    set mHi := Nat.shiftRight m (Nat.shiftLeft 1 d)
    have hbitLo : ∀ i, i < 2 ^ d → mLo.testBit i = m.testBit i := fun i hi => by
      change (m &&& ((1 <<< (Nat.shiftLeft 1 d)) - 1)).testBit i = m.testBit i
      rw [Nat.testBit_and, hhalf, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      simp [hi]
    have hbitHi : ∀ i, mHi.testBit i = m.testBit (i + 2 ^ d) := fun i => by
      change (m >>> (Nat.shiftLeft 1 d)).testBit i = m.testBit (i + 2 ^ d)
      rw [hhalf, Nat.testBit_shiftRight, add_comm]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hleft : k < lo + 2 ^ d
    · have hlo_tb : mLo.testBit (k - lo) = true := by rw [hbitLo (k - lo) (by omega)]; exact htb
      have hL_ne : mLo ≠ 0 := by intro h; rw [h] at hlo_tb; simp at hlo_tb
      have hmemL := mem_bitsOfTree_of_testBit d mLo lo k hle hleft hlo_tb
      simp only [hL_ne, ↓reduceIte]
      split_ifs
      · exact hmemL
      · exact List.mem_append_left _ hmemL
    · have hhi_tb : mHi.testBit (k - (lo + 2 ^ d)) = true := by
        rw [hbitHi, show k - (lo + 2 ^ d) + 2 ^ d = k - lo by omega]; exact htb
      have hH_ne : mHi ≠ 0 := by intro h; rw [h] at hhi_tb; simp at hhi_tb
      have hmemH := mem_bitsOfTree_of_testBit d mHi (lo + 2 ^ d) k (by omega) (by omega) hhi_tb
      rw [hhalf]
      split_ifs
      · exact hmemH
      · exact List.mem_append_right _ hmemH

private lemma mem_bitsOfFast_of_testBit {m k : Nat} (hk : k ≤ 120) (htb : testBit m k = true) :
    k ∈ bitsOfFast m :=
  mem_bitsOfTree_of_testBit 7 m 0 k (Nat.zero_le _) (by omega) (by simpa [testBit_eq_nat] using htb)

lemma checkBinaryKer_sound {P : Finset ℕ} {s hs : ℤ} {pMask vMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    (hck : checkBinaryKer hs pMask vMask = true) :
    let vM := Nat.land vMask maskAll
    let vStar : ℕ → ℝ := fun y => if y ∈ EGK P s ∧ testBit vM ((y - 263) / 2) = true then 1 else 0
    validGK P s vStar ∧
    (∀ x ∈ EGK P s, vStar x = 0 ∨ vStar x = 1) ∧
    ∑ x ∈ EGK P s ∩ BGK, vStar x = (popcnt121 (Nat.land vMask maskB) : ℝ) := by
  unfold checkBinaryKer at hck
  dsimp only at hck
  set eMask := maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))
  set vM := Nat.land vMask maskAll
  have hvM_le : vM ≤ maskAll := land_le_maskAll_right le_rfl
  have hvM_bit : ∀ x ≤ 120, testBit vM x = testBit vMask x := fun x hx => by
    dsimp only [vM]; rw [testBit_land, testBit_maskAll hx, Bool.and_true]
  cases hsub0 : (maskSub vMask eMask != 0)
  · simp only [hsub0, Bool.false_eq_true, ↓reduceIte] at hck
    have hsub_eq0 : maskSub vM eMask = 0 := by
      have h0 : maskSub vMask eMask = 0 := by simpa [bne] using hsub0
      apply Nat.eq_of_testBit_eq; intro k
      rw [← testBit_eq_nat, ← testBit_eq_nat]
      by_cases hk : k ≤ 120
      · rw [testBit_maskSub hk, hvM_bit k hk, ← testBit_maskSub hk, h0]
      · rw [testBit_false_of_gt120 (maskSub_le_maskAll hvM_le) (by omega)]; simp [testBit_eq_nat]
    have hvM_in_E : ∀ x ≤ 120, testBit vM x = true → fromHalf x ∈ EGK P s := fun x hx htv =>
      (testBit_eMask_iff ht hs_eq hEP hx).mp ((maskSub_eq_zero_iff hvM_le).mp (beq_iff_eq.mpr hsub_eq0) x hx htv)
    set vStar : ℕ → ℝ := fun y => if y ∈ EGK P s ∧ testBit vM ((y - 263) / 2) = true then 1 else 0
    have hvStar_hw : ∀ z : ℤ, hwFn P s vStar z =
        if 0 ≤ z ∧ z ≤ 120 ∧ testBit vM z.toNat = true then 1 else 0 := fun z => by
      by_cases hb : 0 ≤ z ∧ z ≤ 120
      · have hzeq : z = (z.toNat : ℤ) := by omega
        rw [hzeq, hwFn_eq_wExt, Int.toNat_natCast]
        by_cases htv : testBit vM z.toNat = true
        · have hzE := hvM_in_E z.toNat (by omega) htv
          have hdiv : (fromHalf z.toNat - 263) / 2 = z.toNat := by unfold fromHalf; omega
          simp [hb.1, hb.2, htv, hzE, vStar, hdiv]
        · by_cases hzE : fromHalf z.toNat ∈ EGK P s
          · have hdiv : (fromHalf z.toNat - 263) / 2 = z.toNat := by unfold fromHalf; omega
            simp [hb.1, hb.2, htv, hzE, vStar, hdiv]
          · simp [hb.1, hb.2, htv, hzE]
      · rw [hwFn_zero_of_outside (by omega)]
        have hnot : ¬ (0 ≤ z ∧ z ≤ 120 ∧ testBit vM z.toNat = true) := fun h => hb ⟨h.1, h.2.1⟩
        simp [hnot]
    have hsum_sh : ∀ sh : ℤ,
        ∑ hp ∈ halfSet P, hwFn P s vStar ((hp : ℤ) + sh) =
        (popcnt121 (Nat.land (shiftMask pMask sh) vMask) : ℝ) := fun sh => by
      have hland_eq : Nat.land (shiftMask pMask sh) vMask = Nat.land (shiftMask pMask sh) vM :=
        Nat.eq_of_testBit_eq fun k => by
          rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, testBit_land]
          by_cases hk : k ≤ 120
          · rw [hvM_bit k hk]
          · rw [testBit_false_of_gt120 (shiftMask_le_maskAll hEP.le_all sh) (by omega)]; simp
      rw [hland_eq, popcnt121_eq_card_range (land_le_maskAll_left (shiftMask_le_maskAll hEP.le_all sh))]
      have hbij : ((Finset.range 121).filter fun x => testBit (Nat.land (shiftMask pMask sh) vM) x = true).card =
          ((halfSet P).filter fun hp : ℕ => 0 ≤ (hp : ℤ) + sh ∧ (hp : ℤ) + sh ≤ 120 ∧
            testBit vM ((hp : ℤ) + sh).toNat = true).card := by
        symm
        refine Finset.card_nbij (fun hp : ℕ => ((hp : ℤ) + sh).toNat) ?_ ?_ ?_
        · intro hp hpm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hpm ⊢
          obtain ⟨hpP, hlo, hhi, htv⟩ := hpm
          have hp120 : hp ≤ 120 := halfSet_le_120 hEP.sub_U hpP
          refine ⟨by omega, ?_⟩
          rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hEP.le_all (by omega)]
          exact ⟨⟨hp, hp120, by omega, (hEP.bit_iff hp hp120).mpr hpP⟩, htv⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
          dsimp only at hab; omega
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
          obtain ⟨hxR, htb⟩ := hx
          rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hEP.le_all (by omega)] at htb
          obtain ⟨⟨hp, hp120, hxeq, htp⟩, htv⟩ := htb
          refine ⟨hp, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter]
          exact ⟨(hEP.bit_iff hp hp120).mp htp, by omega, by omega, by
            have hto : ((hp : ℤ) + sh).toNat = x := by omega
            rwa [hto]⟩
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun hp _ => ?_
      rw [hvStar_hw]; split_ifs <;> simp
    have hH : ∀ hr : ℤ, halfH P s hs vStar hr = 0 := fun hr => by
      unfold halfH
      have hR : ∑ hp ∈ halfSet P, hwFn P s vStar ((hp : ℤ) + hs - hr) =
          ∑ hp ∈ halfSet P, hwFn P s vStar ((hp : ℤ) + (hs - hr)) :=
        Finset.sum_congr rfl fun hp _ => by congr 1; ring
      rw [hR, hsum_sh hr, hsum_sh (hs - hr)]
      -- Check if either popcnt is nonzero; if so, `checkBinaryKer` checked equality for that `hr`!
      have hpop_eq : popcnt121 (Nat.land (shiftMask pMask hr) vMask) =
          popcnt121 (Nat.land (shiftMask pMask (hs - hr)) vMask) := by
        by_cases h1 : Nat.land (shiftMask pMask hr) vM ≠ 0
        · obtain ⟨hx, hx120, htb⟩ : ∃ hx ≤ 120, testBit (Nat.land (shiftMask pMask hr) vM) hx = true := by
            by_contra hno; push Not at hno
            have h0 := (land_eq_zero_iff (shiftMask_le_maskAll hEP.le_all hr) hvM_le).mpr fun x hx ⟨ha, hb⟩ => by
              exact absurd (by rw [testBit_land, ha, hb]; rfl) (hno x hx)
            exact h1 (beq_iff_eq.mp h0)
          rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hEP.le_all hx120] at htb
          obtain ⟨⟨hp, hp120, hxeq, htp⟩, htv⟩ := htb
          have hvmem : hx ∈ bitsOfFast vMask := mem_bitsOfFast_of_testBit hx120 (by rw [← hvM_bit hx hx120]; exact htv)
          have hpmem : hp ∈ bitsOfFast pMask := (mem_bitsOfFast_iff hEP.le_all).mpr ⟨hp120, htp⟩
          have hall := List.all_eq_true.mp (List.all_eq_true.mp hck hx hvmem) hp hpmem
          rw [Bool.and_eq_true] at hall
          have hhr : (hx : ℤ) - (hp : ℤ) = hr := by omega
          simpa only [hhr, beq_iff_eq] using hall.1
        · push Not at h1
          by_cases h2 : Nat.land (shiftMask pMask (hs - hr)) vM ≠ 0
          · obtain ⟨hx, hx120, htb⟩ : ∃ hx ≤ 120, testBit (Nat.land (shiftMask pMask (hs - hr)) vM) hx = true := by
              by_contra hno; push Not at hno
              have h0 := (land_eq_zero_iff (shiftMask_le_maskAll hEP.le_all (hs - hr)) hvM_le).mpr fun x hx ⟨ha, hb⟩ => by
                exact absurd (by rw [testBit_land, ha, hb]; rfl) (hno x hx)
              exact h2 (beq_iff_eq.mp h0)
            rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff hEP.le_all hx120] at htb
            obtain ⟨⟨hp, hp120, hxeq, htp⟩, htv⟩ := htb
            have hvmem : hx ∈ bitsOfFast vMask := mem_bitsOfFast_of_testBit hx120 (by rw [← hvM_bit hx hx120]; exact htv)
            have hpmem : hp ∈ bitsOfFast pMask := (mem_bitsOfFast_iff hEP.le_all).mpr ⟨hp120, htp⟩
            have hall := List.all_eq_true.mp (List.all_eq_true.mp hck hx hvmem) hp hpmem
            rw [Bool.and_eq_true] at hall
            have hhr : (hp : ℤ) + hs - (hx : ℤ) = hr := by omega
            simpa only [hhr, beq_iff_eq] using hall.2
          · push Not at h2
            have heq1 : Nat.land (shiftMask pMask hr) vMask = Nat.land (shiftMask pMask hr) vM :=
              Nat.eq_of_testBit_eq fun k => by
                rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, testBit_land]
                by_cases hk : k ≤ 120
                · rw [hvM_bit k hk]
                · rw [testBit_false_of_gt120 (shiftMask_le_maskAll hEP.le_all hr) (by omega)]; simp
            have heq2 : Nat.land (shiftMask pMask (hs - hr)) vMask = Nat.land (shiftMask pMask (hs - hr)) vM :=
              Nat.eq_of_testBit_eq fun k => by
                rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, testBit_land]
                by_cases hk : k ≤ 120
                · rw [hvM_bit k hk]
                · rw [testBit_false_of_gt120 (shiftMask_le_maskAll hEP.le_all (hs - hr)) (by omega)]; simp
            rw [heq1, heq2, h1, h2]
      rw [hpop_eq, sub_self]
    have hbin : ∀ x ∈ EGK P s, vStar x = 0 ∨ vStar x = 1 := fun x _ => by
      dsimp only [vStar]; split_ifs <;> simp
    have hval : validGK P s vStar :=
      (validGK_iff_halfH ht hs_eq vStar).mpr
        ⟨fun x hx => by rcases hbin x hx with h | h <;> rw [h] <;> norm_num, hH⟩
    have hscore : ∑ x ∈ EGK P s ∩ BGK, vStar x = (popcnt121 (Nat.land vMask maskB) : ℝ) := by
      have hlandB : Nat.land vMask maskB = Nat.land vM maskB :=
        Nat.eq_of_testBit_eq fun k => by
          rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, testBit_land]
          by_cases hk : k ≤ 120
          · rw [hvM_bit k hk]
          · rw [testBit_false_of_gt120 maskB_le (by omega)]; simp
      rw [hlandB, popcnt121_eq_card_range (land_le_maskAll_right maskB_le)]
      have hbij : ((Finset.range 121).filter fun x => testBit (Nat.land vM maskB) x = true).card =
          ((EGK P s ∩ BGK).filter fun y => y ∈ EGK P s ∧ testBit vM ((y - 263) / 2) = true).card := by
        refine Finset.card_nbij fromHalf ?_ (fun _ _ _ _ h => fromHalf_injective h) ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, testBit_land, Bool.and_eq_true] at hx
          obtain ⟨hxR, htv, htb⟩ := hx
          have hx120 : x ≤ 120 := by omega
          have hxE := hvM_in_E x hx120 htv
          have hxB : fromHalf x ∈ BGK := (mem_BGK_inter_UGK_iff.mpr ⟨x, hx120, rfl, htb⟩).1
          have hdiv : (fromHalf x - 263) / 2 = x := by unfold fromHalf; omega
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_inter, hdiv]
          exact ⟨⟨hxE, hxB⟩, hxE, htv⟩
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_inter] at hy
          obtain ⟨⟨hyE, hyB⟩, _, htv⟩ := hy
          obtain ⟨x, hx120, rfl, htb⟩ := mem_BGK_inter_UGK_iff.mp ⟨hyB, Finset.sdiff_subset hyE⟩
          have hdiv : (fromHalf x - 263) / 2 = x := by unfold fromHalf; omega
          rw [hdiv] at htv
          refine ⟨x, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, testBit_land, Bool.and_eq_true]
          exact ⟨by omega, htv, htb⟩
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => by dsimp only [vStar]; split_ifs <;> simp
    exact ⟨hval, hbin, hscore⟩
  · simp only [hsub0, ↓reduceIte] at hck; cases hck

lemma checkLpDual_sound {P : Finset ℕ} {s hs : ℤ} {pMask rem mergedM : Nat}
    {classes : List (Nat × Nat)} {vStarMask : Nat} {D : Int} {lam : List (Int × Int)}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    (hinv_all : ∀ w : ℕ → ℝ, (∀ hr : ℤ, halfH P s hs w hr = 0) → ClassInv P s ⊥ w rem mergedM classes)
    (hlp : checkLpDual hs pMask (allActiveClasses rem mergedM classes) vStarMask D lam = true) :
    ¬ isLossGK (P, s) := by
  unfold checkLpDual at hlp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlp
  obtain ⟨⟨hDpos, hbinKer⟩, hle_dual⟩ := hlp
  obtain ⟨hvStar_val, hvStar_bin, hvStar_score⟩ := checkBinaryKer_sound ht hs_eq hEP hbinKer
  set vM := Nat.land vStarMask maskAll
  set vStar : ℕ → ℝ := fun y => if y ∈ EGK P s ∧ testBit vM ((y - 263) / 2) = true then 1 else 0
  rintro ⟨w, hval, hstrict⟩
  have hH : ∀ hr : ℤ, halfH P s hs w hr = 0 := ((validGK_iff_halfH ht hs_eq w).mp hval).2
  have hinv := hinv_all w hH
  have hact := allActiveClasses_inv hinv
  set cls := allActiveClasses rem mergedM classes
  let tOf : (Nat × Nat) → ℝ := fun c =>
    if hc : c ∈ cls then (hact.cls_valid c hc).2.2.2.2.choose else 0
  have htOf : ∀ c ∈ cls,
      (∀ x ≤ 120, testBit c.1 x = true → hwFn P s w (x : ℤ) = tOf c) ∧
      (∀ x ≤ 120, testBit c.2 x = true → hwFn P s w (x : ℤ) = -tOf c) := fun c hc => by
    dsimp only [tOf]; simp only [hc, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := (hact.cls_valid c hc).2.2.2.2.choose_spec
    exact ⟨fun x hx ht => sub_eq_zero.mp (mem_bot_iff.mp (h1 x hx ht)),
      fun x hx ht => eq_neg_of_add_eq_zero_left (mem_bot_iff.mp (h2 x hx ht))⟩
  -- 1. `0 = ∑_{c ∈ cls} evalDualClass(c) * tOf c`
  have hdual0 : (cls.map fun c => (evalDualClass hs pMask lam c.1 c.2 : ℝ) * tOf c).sum = 0 :=
    mem_bot_iff.mp (activeCls_evalDual_mem (S := ⊥) hEP (fun hr => mem_bot_iff.mpr (hH hr)) hact tOf
      (fun c hc => ⟨fun x hx ht => mem_bot_iff.mpr (sub_eq_zero.mpr ((htOf c hc).1 x hx ht)),
        fun x hx ht => mem_bot_iff.mpr (by rw [(htOf c hc).2 x hx ht]; ring)⟩) lam)
  -- 2. `∑_{E ∩ B} w = ∑_{c ∈ cls} (popcnt(c.1 & B) - popcnt(c.2 & B)) * tOf c`
  have hscore_w : ∑ x ∈ EGK P s ∩ BGK, w x =
      (cls.map fun c => ((popcnt121 (Nat.land c.1 maskB) : ℝ) - (popcnt121 (Nat.land c.2 maskB) : ℝ)) * tOf c).sum := by
    have hEB : ∑ x ∈ EGK P s ∩ BGK, w x =
        ∑ x ∈ Finset.range 121, if testBit rem x = true then (if testBit maskB x = true then hwFn P s w (x : ℤ) else 0) else 0 := by
      have h1 : ∑ x ∈ EGK P s ∩ BGK, w x =
          ∑ x ∈ Finset.range 121, if testBit maskB x = true then hwFn P s w (x : ℤ) else 0 := by
        have hbij : ∑ y ∈ EGK P s ∩ BGK, w y =
            ∑ x ∈ (Finset.range 121).filter (fun x => testBit maskB x = true ∧ fromHalf x ∈ EGK P s),
              hwFn P s w (x : ℤ) := by
          symm
          refine Finset.sum_nbij fromHalf ?_ (fun _ _ _ _ h => fromHalf_injective h) ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx
            exact Finset.mem_inter.mpr ⟨hx.2.2, (mem_BGK_inter_UGK_iff.mpr ⟨x, by omega, rfl, hx.2.1⟩).1⟩
          · intro y hy
            obtain ⟨hyE, hyB⟩ := Finset.mem_inter.mp hy
            obtain ⟨x, hx120, rfl, htb⟩ := mem_BGK_inter_UGK_iff.mp ⟨hyB, Finset.sdiff_subset hyE⟩
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htb, hyE⟩, rfl⟩
          · intro x hx
            have hxE := (Finset.mem_filter.mp hx).2.2
            rw [hwFn_eq_wExt]; simp [hxE]
        rw [hbij, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases htb : testBit maskB x = true
        · by_cases hxE : fromHalf x ∈ EGK P s
          · simp [htb, hxE]
          · simp only [htb, hxE, and_false, ↓reduceIte, hwFn_eq_wExt]
        · simp [htb]
      rw [h1]
      refine Finset.sum_congr rfl fun x hx => ?_
      cases htr : testBit rem x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 := mem_bot_iff.mp (hact.outside_mem x (by have := Finset.mem_range.mp hx; omega) htr)
        simp [h0]
      · simp
    rw [hEB, activeCls_partition_sum hact]
    have hcongr : ∀ l : List (Nat × Nat), (∀ c ∈ l, c ∈ cls) →
        (l.map fun c => ∑ x ∈ Finset.range 121,
          if testBit (Nat.lor c.1 c.2) x = true then (if testBit maskB x = true then hwFn P s w (x : ℤ) else 0) else 0).sum =
        (l.map fun c => ((popcnt121 (Nat.land c.1 maskB) : ℝ) - (popcnt121 (Nat.land c.2 maskB) : ℝ)) * tOf c).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons c rs ih =>
        intro hl
        have hc := hl c List.mem_cons_self
        obtain ⟨hpC, hnC, hdisj, _, _⟩ := hact.cls_valid c hc
        simp only [List.map_cons, List.sum_cons, ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))]
        rw [add_left_inj]
        rw [popcnt121_eq_card_range (land_le_maskAll_left hpC), popcnt121_eq_card_range (land_le_maskAll_left hnC),
            Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, sub_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
        have hno := (land_eq_zero_iff hpC hnC).mp (beq_iff_eq.mpr hdisj) x hx'
        rw [testBit_lor, testBit_land, testBit_land]
        cases hp : testBit c.1 x <;> cases hn : testBit c.2 x <;> cases hb : testBit maskB x
        · simp
        · simp
        · simp
        · simp [(htOf c hc).2 x hx' hn]
        · simp
        · simp [(htOf c hc).1 x hx' hp]
        · exfalso; exact hno ⟨hp, hn⟩
        · exfalso; exact hno ⟨hp, hn⟩
    exact hcongr cls (fun _ h => h)
  -- 3. Bound `(D : ℝ) * ∑_{E ∩ B} w ≤ lpDualContrib` term-by-term!
  have hw_bounds : ∀ x : ℕ, x ≤ 120 → 0 ≤ hwFn P s w (x : ℤ) ∧ hwFn P s w (x : ℤ) ≤ 1 := fun x _ => by
    rw [hwFn_eq_wExt]; split_ifs with hE
    · exact hval.1 _ hE
    · exact ⟨le_rfl, zero_le_one⟩
  have hterm_le : ∀ l : List (Nat × Nat), (∀ c ∈ l, c ∈ cls) →
      (D : ℝ) * (l.map fun c => ((popcnt121 (Nat.land c.1 maskB) : ℝ) - (popcnt121 (Nat.land c.2 maskB) : ℝ)) * tOf c).sum -
      (l.map fun c => (evalDualClass hs pMask lam c.1 c.2 : ℝ) * tOf c).sum ≤
      (lpDualContrib hs pMask D lam l : ℝ) := by
    intro l; induction l with
    | nil => intro _; simp [lpDualContrib]
    | cons c rs ih =>
      rcases c with ⟨pC, nC⟩
      intro hl
      have hc := hl (pC, nC) List.mem_cons_self
      obtain ⟨hpC, hnC, _, _, _⟩ := hact.cls_valid (pC, nC) hc
      have hih := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
      simp only [List.map_cons, List.sum_cons, mul_add, lpDualContrib, Int.cast_add]
      have hhead : (D : ℝ) * (((popcnt121 (Nat.land pC maskB) : ℝ) - (popcnt121 (Nat.land nC maskB) : ℝ)) * tOf (pC, nC)) -
          (evalDualClass hs pMask lam pC nC : ℝ) * tOf (pC, nC) ≤
          ((if pC != 0 && nC != 0 then (0 : Int)
            else if nC == 0 then
              let red := D * (popcnt121 (Nat.land pC maskB) : Int) - evalDualClass hs pMask lam pC 0
              if red > 0 then red else 0
            else
              let red := -(D * (popcnt121 (Nat.land nC maskB) : Int)) - evalDualClass hs pMask lam 0 nC
              if (-red) > 0 then -red else 0 : Int) : ℝ) := by
        by_cases hp0 : pC = 0
        · by_cases hn0 : nC = 0
          · subst hp0; subst hn0
            have hz0 : evalDualClass hs pMask lam 0 0 = 0 := by simp [evalDualClass, bitsOfFast, bitsOfTree]
            have hpz : popcnt121 (Nat.land 0 maskB) = 0 := by simp [popcnt121, popcntTree]
            rw [hz0, hpz]; norm_num
          · subst hp0
            have hn0b : (nC == 0) = false := beq_false_of_ne hn0
            obtain ⟨hq_le, hq_bit, _⟩ := ctz121_spec hn0 hnC
            have htw := (htOf (0, nC) hc).2 (ctz121 nC) hq_le hq_bit
            have hbd := hw_bounds (ctz121 nC) hq_le
            have ht_le0 : tOf (0, nC) ≤ 0 := by linarith
            have ht_ge : -1 ≤ tOf (0, nC) := by linarith
            simp only [bne_self_eq_false, Bool.false_and, hn0b, Bool.false_eq_true, ↓reduceIte]
            have hpz : popcnt121 (Nat.land 0 maskB) = 0 := by simp [popcnt121, popcntTree]
            rw [hpz, Nat.cast_zero, zero_sub]
            set red : Int := -(D * (popcnt121 (Nat.land nC maskB) : Int)) - evalDualClass hs pMask lam 0 nC
            have hlhs : (D : ℝ) * (-(popcnt121 (Nat.land nC maskB) : ℝ) * tOf (0, nC)) -
                (evalDualClass hs pMask lam 0 nC : ℝ) * tOf (0, nC) = (red : ℝ) * tOf (0, nC) := by
              dsimp only [red]; push_cast; ring
            rw [hlhs]
            split_ifs with hrpos
            · have h1 : (0 : ℝ) < -(red : ℝ) := by exact_mod_cast hrpos
              push_cast; nlinarith
            · have h1 : -(red : ℝ) ≤ 0 := by
                have : -red ≤ 0 := by omega
                exact_mod_cast this
              rw [Int.cast_zero]; nlinarith
        · by_cases hn0 : nC = 0
          · subst hn0
            obtain ⟨hq_le, hq_bit, _⟩ := ctz121_spec hp0 hpC
            have htw := (htOf (pC, 0) hc).1 (ctz121 pC) hq_le hq_bit
            have hbd := hw_bounds (ctz121 pC) hq_le
            have ht_ge0 : 0 ≤ tOf (pC, 0) := by linarith
            have ht_le1 : tOf (pC, 0) ≤ 1 := by linarith
            simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            have hnz : popcnt121 (Nat.land 0 maskB) = 0 := by simp [popcnt121, popcntTree]
            rw [hnz, Nat.cast_zero, sub_zero]
            set red : Int := D * (popcnt121 (Nat.land pC maskB) : Int) - evalDualClass hs pMask lam pC 0
            have hlhs : (D : ℝ) * ((popcnt121 (Nat.land pC maskB) : ℝ) * tOf (pC, 0)) -
                (evalDualClass hs pMask lam pC 0 : ℝ) * tOf (pC, 0) = (red : ℝ) * tOf (pC, 0) := by
              dsimp only [red]; push_cast; ring
            rw [hlhs]
            split_ifs with hrpos
            · have h1 : (0 : ℝ) < (red : ℝ) := by exact_mod_cast hrpos
              nlinarith
            · have h1 : (red : ℝ) ≤ 0 := by
                have : red ≤ 0 := by omega
                exact_mod_cast this
              rw [Int.cast_zero]; nlinarith
          · have hcond : (pC != 0 && nC != 0) = true := by simp [hp0, hn0]
            obtain ⟨hqp_le, hqp_bit, _⟩ := ctz121_spec hp0 hpC
            obtain ⟨hqn_le, hqn_bit, _⟩ := ctz121_spec hn0 hnC
            have htwp := (htOf (pC, nC) hc).1 (ctz121 pC) hqp_le hqp_bit
            have htwn := (htOf (pC, nC) hc).2 (ctz121 nC) hqn_le hqn_bit
            have hbdp := hw_bounds (ctz121 pC) hqp_le
            have hbdn := hw_bounds (ctz121 nC) hqn_le
            have ht0 : tOf (pC, nC) = 0 := by linarith
            simp [hcond, ht0]
      linarith
  have hmain := hterm_le cls (fun _ h => h)
  rw [← hscore_w, hdual0, sub_zero] at hmain
  have hle_R : (lpDualContrib hs pMask D lam cls : ℝ) ≤
      (D : ℝ) * (popcnt121 (Nat.land vStarMask maskB) : ℝ) := by
    exact_mod_cast hle_dual
  have hDpos_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hle_score : ∑ x ∈ EGK P s ∩ BGK, w x ≤ ∑ x ∈ EGK P s ∩ BGK, vStar x := by
    rw [hvStar_score]; nlinarith
  linarith [hstrict vStar hvStar_val hvStar_bin]

/-! ## Section 5: `checkExtraCert`, `checkLossCert`, and `checkLeafCert` Soundness -/

private lemma checkExtraCert_peel_init {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    (S : AddSubgroup ℝ) (w : ℕ → ℝ) (hH : ∀ hr : ℤ, halfH P s hs w hr ∈ S) :
    let p0 := ctz121 pMask
    let p1 := msb121 pMask
    let eMask := maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))
    BoxInv P p0 p1 0 pMask pMask ∧
    ClassInv P s S w (peelOutside ((p0 : Int) + (p1 : Int) + hs) 40 eMask) 0 [] := by
  have hPA := (Finset.mem_filter.mp ht).2.2.1
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hPne : (halfSet P).Nonempty := by
    obtain ⟨a, ha⟩ := hPA
    have haP : a ∈ P := (Finset.mem_inter.mp ha).1
    obtain ⟨x, _, rfl, _⟩ := mem_UGK_iff.mp (hPU haP)
    exact ⟨x, (mem_halfSet_iff hPU).mpr haP⟩
  have hpMask_ne : pMask ≠ 0 := by
    obtain ⟨x, hx⟩ := hPne
    intro h0
    have htb := (hEP.bit_iff x (halfSet_le_120 hEP.sub_U hx)).mpr hx
    rw [h0] at htb; simp [testBit_eq_nat] at htb
  obtain ⟨hp0_le, hp0_bit, hp0_min⟩ := ctz121_spec hpMask_ne hEP.le_all
  obtain ⟨hp1_le, hp1_bit, hp1_max⟩ := msb121_spec hpMask_ne hEP.le_all
  have hbox : BoxInv P (ctz121 pMask) (msb121 pMask) 0 pMask pMask :=
    ⟨hEP.le_all, hEP.le_all, (fun x hx h => (hEP.bit_iff x hx).mp h),
     (fun x hx => let h120 : x ≤ 120 := halfSet_le_120 hEP.sub_U hx
                  ⟨h120, (hEP.bit_iff x h120).mpr hx⟩),
     (hEP.bit_iff _ hp0_le).mp hp0_bit, (hEP.bit_iff _ hp1_le).mp hp1_bit,
     (fun x hx => by
       have h120 : x ≤ 120 := halfSet_le_120 hEP.sub_U hx
       have htb := (hEP.bit_iff x h120).mpr hx
       exact ⟨(by by_contra hlt; push Not at hlt; rw [hp0_min x hlt] at htb; cases htb),
              (by by_contra hgt; push Not at hgt; rw [hp1_max x hgt] at htb; cases htb)⟩),
     (fun _ h => by omega)⟩
  have hinit := classInv_init ht hs_eq S w hEP.le_all (fun x hx h => (hEP.bit_iff x hx).mp h)
  exact ⟨hbox, peelOutside_sound hH hbox.p0_mem hbox.p1_mem hbox.p_bounds hinit⟩

lemma checkExtraCert_sound {ec : ExtraCert}
    (hck : checkExtraCert ec = true) :
    let P := finsetOfMask ec.pMask
    let s : ℤ := 2 * ec.hs
    ec.pMask ≤ maskAll ∧ (P, s) ∈ extraGK ∧ (ec.fBits = [] → ¬ isLossGK (P, s)) := by
  unfold checkExtraCert at hck
  dsimp only at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨hInT, hModP⟩, ⟨hfBits, hpivLen⟩, hmatch⟩ := hck
  obtain ⟨hp_le, ht, hEP⟩ := checkInT_sound hInT
  set P := finsetOfMask ec.pMask
  set s : ℤ := 2 * ec.hs
  have hs_eq : s = 2 * ec.hs := rfl
  set p0 := ctz121 ec.pMask
  set p1 := msb121 ec.pMask
  set eMask := maskSub maskUA (Nat.lor ec.pMask (shiftMask ec.pMask ec.hs))
  set rem0 := peelOutside ((p0 : Int) + (p1 : Int) + ec.hs) 40 eMask
  cases hrun : runExactHrOps ec.hs ec.pMask 48 ec.hrW rem0 0 [] with
  | none => rw [hrun] at hmatch; cases hmatch
  | some st =>
    rcases st with ⟨r1, m1, c1⟩
    rw [hrun] at hmatch; dsimp only at hmatch
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨⟨helim, hvecs⟩, hind⟩ := hmatch
    have hf_le : ∀ f ∈ ec.fBits, f ≤ 120 := fun f hf =>
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfBits f hf)).1
    have hf_E : ∀ f ∈ ec.fBits, fromHalf f ∈ EGK P s := fun f hf =>
      (testBit_eMask_iff ht hs_eq hEP (hf_le f hf)).mp
        ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfBits f hf)).2
    set F : Finset ℕ := ec.fBits.toFinset.image fromHalf
    have hFE : F ⊆ EGK P s := by
      intro y hy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
      exact hf_E f (List.mem_toFinset.mp hf)
    have hFcard : F.card ≤ ec.fBits.length :=
      le_trans Finset.card_image_le (List.toFinset_card_le _)
    have hrecF : recoverGK P s F := by
      intro w hwF hwM x hxE
      have hH : ∀ hr : ℤ, halfH P s ec.hs w hr ∈ (⊥ : AddSubgroup ℝ) := fun hr =>
        (M_mem_subgrp_iff_halfH ht hs_eq ⊥ w).mp (fun d hd => mem_bot_iff.mpr (hwM d hd)) hr
      obtain ⟨_, hpeel⟩ := checkExtraCert_peel_init ht hs_eq hEP ⊥ w hH
      have hinv1 := runExactHrOps_sound hH hEP.le_all hEP.bit_iff (fun x hx => halfSet_le_120 hEP.sub_U hx) hpeel hrun
      have hact := allActiveClasses_inv hinv1
      have hfree_S : ∀ f ∈ ec.fBits, hwFn P s w (f : ℤ) ∈ (⊥ : AddSubgroup ℝ) := fun f hf => by
        rw [mem_bot_iff, hwFn_eq_wExt]
        simp only [hf_E f hf, ↓reduceIte]
        exact hwF _ (Finset.mem_image.mpr ⟨f, List.mem_toFinset.mpr hf, rfl⟩)
      exact mem_bot_iff.mp (activeCls_all_in_S_of_elim ht hEP hH hact (Or.inl ⟨rfl, rfl⟩) hf_le hfree_S helim x hxE)
    have hnoSat : ∀ G ⊆ EGK P s, G.card ≤ F.card → ¬ saturateGK P s G := by
      intro G hGE hGcard
      have hpiv_len : ec.pivF.length = ec.fBits.length + 1 := beq_iff_eq.mp hpivLen
      have hG_le : G.card ≤ ec.fBits.length := le_trans hGcard hFcard
      simp only [Bool.or_eq_true, beq_iff_eq] at hModP
      rcases hModP with (h2 | h3) | h5
      · rw [h2] at hvecs hind
        exact checkLinIndep_not_saturate ht hs_eq hEP (p := 2) (by norm_num) hpiv_len
          (fun v hv => List.all_eq_true.mp hvecs v hv) hind hGE hG_le
      · rw [h3] at hvecs hind
        exact checkLinIndep_not_saturate ht hs_eq hEP (p := 3) (by norm_num) hpiv_len
          (fun v hv => List.all_eq_true.mp hvecs v hv) hind hGE hG_le
      · rw [h5] at hvecs hind
        exact checkLinIndep_not_saturate ht hs_eq hEP (p := 5) (by norm_num) hpiv_len
          (fun v hv => List.all_eq_true.mp hvecs v hv) hind hGE hG_le
    refine ⟨hp_le, Finset.mem_filter.mpr ⟨ht, ⟨F, hFE, hrecF, hnoSat⟩⟩, fun hf0 => ?_⟩
    rintro ⟨w, hval, hstrict⟩
    have hF0 : F = ∅ := by simp [F, hf0]
    have hw0 : ∀ x ∈ EGK P s, w x = 0 := hrecF w (fun _ h => by rw [hF0] at h; cases h) hval.2
    have hv0_val : validGK P s (fun _ => 0) :=
      ⟨fun _ _ => by norm_num, fun d _ => by simp⟩
    have hsum_w : ∑ x ∈ EGK P s ∩ BGK, w x = 0 :=
      Finset.sum_eq_zero fun x hx => hw0 x (Finset.mem_inter.mp hx).1
    have hsum_0 : ∑ x ∈ EGK P s ∩ BGK, (0 : ℝ) = 0 := Finset.sum_const_zero
    linarith [hstrict (fun _ => 0) hv0_val (fun _ _ => Or.inl rfl)]

lemma vecBScore_eq_sum {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    {v : List (Nat × Int)} (hsrt : isSortedKeys v = true)
    (hsupp : v.all (fun p => p.1 ≤ 120 && testBit (maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))) p.1) = true) :
    (vecBScore v : ℝ) = ∑ x ∈ EGK P s ∩ BGK, vecFn P s v x := by
  unfold vecBScore
  have hfold : ∀ (l : List (Nat × Int)) (init : Int),
      l.foldl (fun acc (x, val) => if testBit maskB x then acc + val else acc) init =
      init + (l.map fun p => if testBit maskB p.1 then p.2 else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons p rs ih =>
      rcases p with ⟨x, val⟩
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs <;> ring
  rw [hfold, zero_add]
  have hpw := isSortedKeys_nodup v hsrt
  have hnd : (v.map Prod.fst).Nodup := hpw.imp fun h => ne_of_lt h
  have hcast : ∀ l : List (Nat × Int),
      (((l.map fun p => if testBit maskB p.1 then p.2 else 0).sum : Int) : ℝ) =
      (l.map fun p => if testBit maskB p.1 then (p.2 : ℝ) else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons p rs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]; split_ifs <;> simp
  rw [hcast]
  have hbij : ∑ y ∈ EGK P s ∩ BGK, vecFn P s v y =
      ∑ x ∈ (Finset.range 121).filter (fun x => testBit maskB x = true), (evalVec v (x : Int) : ℝ) := by
    have h1 : ∑ y ∈ EGK P s ∩ BGK, vecFn P s v y =
        ∑ x ∈ (Finset.range 121).filter (fun x => testBit maskB x = true ∧ fromHalf x ∈ EGK P s),
          (evalVec v (x : Int) : ℝ) := by
      symm
      refine Finset.sum_nbij fromHalf ?_ (fun _ _ _ _ h => fromHalf_injective h) ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        exact Finset.mem_inter.mpr ⟨hx.2.2, (mem_BGK_inter_UGK_iff.mpr ⟨x, by omega, rfl, hx.2.1⟩).1⟩
      · intro y hy
        obtain ⟨hyE, hyB⟩ := Finset.mem_inter.mp hy
        obtain ⟨x, hx120, rfl, htb⟩ := mem_BGK_inter_UGK_iff.mp ⟨hyB, Finset.sdiff_subset hyE⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htb, hyE⟩, rfl⟩
      · intro x hx
        have hxE := (Finset.mem_filter.mp hx).2.2
        have hdiv : (fromHalf x - 263) / 2 = x := by unfold fromHalf; omega
        simp [vecFn, hxE, hdiv]
    rw [h1, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases htb : testBit maskB x = true
    · by_cases hxE : fromHalf x ∈ EGK P s
      · simp [htb, hxE]
      · simp only [htb, hxE, and_false, ↓reduceIte]
        have h0 : evalVec v (x : Int) = 0 := by
          by_contra hne
          unfold evalVec at hne
          have hx120 : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
          have hc : ((x : Int) < 0 || (x : Int) > 120) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast] at hne
          cases hf : v.find? (fun p => p.1 == x) with
          | none => rw [hf] at hne; exact hne rfl
          | some p =>
            have hmem := List.mem_of_find?_eq_some hf
            have hpeq : p.1 = x := beq_iff_eq.mp (by simpa using List.find?_some hf)
            have ha := List.all_eq_true.mp hsupp p hmem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
            exact hxE ((testBit_eMask_iff ht hs_eq hEP hx120).mp (hpeq ▸ ha.2))
        simp [h0]
    · simp [htb]
  rw [hbij, Finset.sum_filter]
  have haux : ∀ l : List (Nat × Int), (l.map Prod.fst).Nodup → (∀ p ∈ l, p.1 ≤ 120) →
      (l.map fun p => if testBit maskB p.1 then (p.2 : ℝ) else 0).sum =
      ∑ x ∈ Finset.range 121, if testBit maskB x = true then (evalVec l (x : Int) : ℝ) else 0 := by
    intro l; induction l with
    | nil => intro _ _; simp [evalVec]
    | cons p rs ih =>
      rcases p with ⟨a, va⟩
      intro hnd' hle'
      rw [List.map_cons, List.nodup_cons] at hnd'
      have ha120 : a ≤ 120 := hle' (a, va) List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ih hnd'.2 (fun q hq => hle' q (List.mem_cons_of_mem _ hq))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : a < 121)),
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : a < 121))]
      have ha_rs : evalVec rs (a : Int) = 0 := by
        unfold evalVec
        have hc : ((a : Int) < 0 || (a : Int) > 120) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
        cases hf : rs.find? (fun p => p.1 == a) with
        | none => rfl
        | some q =>
          exfalso; apply hnd'.1
          exact List.mem_map.mpr ⟨q, List.mem_of_find?_eq_some hf, beq_iff_eq.mp (by simpa using List.find?_some hf)⟩
      have ha_hd : evalVec ((a, va) :: rs) (a : Int) = va := by
        unfold evalVec
        have hc : ((a : Int) < 0 || (a : Int) > 120) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, List.find?_cons, beq_self_eq_true]
      have hrest : ∑ x ∈ (Finset.range 121).erase a,
          (if testBit maskB x = true then (evalVec ((a, va) :: rs) (x : Int) : ℝ) else 0) =
          ∑ x ∈ (Finset.range 121).erase a,
          (if testBit maskB x = true then (evalVec rs (x : Int) : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxR : x < 121 := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
        unfold evalVec
        have hne : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
        have hc : ((x : Int) < 0 || (x : Int) > 120) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, List.find?_cons, hne]
      rw [ha_rs, ha_hd, hrest]; split_ifs <;> simp
  exact haux v hnd fun p hp => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hsupp p hp)).1

private lemma foldl_count_eBits {P : Finset ℕ} {s hs : ℤ} {pMask : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    (pred : Nat → Bool) :
    let eMask := maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))
    (((bitsOfFast eMask).foldl (fun acc x => if testBit maskB x && pred x then acc + 1 else acc) (0 : Int) : Int) : ℝ) =
      ∑ y ∈ EGK P s ∩ BGK, if pred ((y - 263) / 2) = true then (1 : ℝ) else 0 := by
  intro eMask
  have he_le : eMask ≤ maskAll := maskSub_le_maskAll maskUA_le
  have hfold : ∀ (l : List Nat) (init : Int),
      l.foldl (fun acc x => if testBit maskB x && pred x then acc + 1 else acc) init =
      init + (l.map fun x => if testBit maskB x && pred x then (1 : Int) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a rs ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs <;> ring
  rw [hfold, zero_add]
  have hfold_init : ∀ (f : Nat → Int) (l : List Nat) (init : Int),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro f l; induction l with
    | nil => intro init; simp
    | cons a rs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  have h1 := foldl_bitsOfFast_eq_sum (fun x => if testBit maskB x && pred x then (1 : Int) else 0) he_le
  rw [hfold_init, zero_add] at h1
  rw [h1]
  have hbij : ∑ y ∈ EGK P s ∩ BGK, (if pred ((y - 263) / 2) = true then (1 : ℝ) else 0) =
      ∑ x ∈ (Finset.range 121).filter (fun x => testBit eMask x = true ∧ testBit maskB x = true),
        (if pred x = true then (1 : ℝ) else 0) := by
    symm
    refine Finset.sum_nbij fromHalf ?_ (fun _ _ _ _ h => fromHalf_injective h) ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      exact Finset.mem_inter.mpr ⟨(testBit_eMask_iff ht hs_eq hEP (by omega)).mp hx.2.1,
        (mem_BGK_inter_UGK_iff.mpr ⟨x, by omega, rfl, hx.2.2⟩).1⟩
    · intro y hy
      obtain ⟨hyE, hyB⟩ := Finset.mem_inter.mp hy
      obtain ⟨x, hx120, rfl, htb⟩ := mem_BGK_inter_UGK_iff.mp ⟨hyB, Finset.sdiff_subset hyE⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (testBit_eMask_iff ht hs_eq hEP hx120).mpr hyE, htb⟩, rfl⟩
    · intro x _; have hdiv : (fromHalf x - 263) / 2 = x := by unfold fromHalf; omega
      simp [hdiv]
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases testBit eMask x <;> cases testBit maskB x <;> cases pred x <;> simp

lemma checkLossCert_sound {lc : LossCert}
    (hck : checkLossCert lc = true) :
    let P := finsetOfMask lc.pMask
    let s : ℤ := 2 * lc.hs
    lc.pMask ≤ maskAll ∧ (P, s) ∈ lossGK := by
  unfold checkLossCert at hck
  dsimp only at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨hInT, hValRat⟩, hfCoords, hmatch⟩ := hck
  obtain ⟨hp_le, ht, hEP⟩ := checkInT_sound hInT
  refine ⟨hp_le, ?_⟩
  generalize hP_eq : finsetOfMask lc.pMask = P at ht hEP ⊢
  generalize hs_def : (2 * lc.hs : ℤ) = s at ht ⊢
  have hs_eq : s = 2 * lc.hs := hs_def.symm
  clear hP_eq hs_def
  unfold checkValidRat at hValRat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hValRat
  obtain ⟨⟨⟨hDpos, huSrt⟩, huBnd⟩, huKer⟩ := hValRat
  have huSupp : lc.uStar.all (fun p => p.1 ≤ 120 && testBit (maskSub maskUA (Nat.lor lc.pMask (shiftMask lc.pMask lc.hs))) p.1) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (by unfold checkVecKer at huKer; exact huKer)).1).2
  obtain ⟨_, huKerH⟩ := checkVecKer_sound ht hs_eq hEP huKer
  have hDpos_R : (0 : ℝ) < (lc.D : ℝ) := by exact_mod_cast hDpos
  let wStar : ℕ → ℝ := fun y => vecFn P s lc.uStar y / (lc.D : ℝ)
  have hwStar_val : validGK P s wStar := by
    refine (validGK_iff_halfH ht hs_eq wStar).mpr ⟨fun y hyE => ?_, fun hr => ?_⟩
    · dsimp only [wStar, vecFn]; simp only [hyE, ↓reduceIte]
      unfold evalVec
      split_ifs
      · rw [Int.cast_zero, zero_div]; exact ⟨le_rfl, zero_le_one⟩
      · rw [Int.toNat_natCast]
        cases hf : lc.uStar.find? (fun p => p.1 == (y - 263) / 2) with
        | none => rw [Int.cast_zero, zero_div]; exact ⟨le_rfl, zero_le_one⟩
        | some p =>
          have hb := List.all_eq_true.mp huBnd p (List.mem_of_find?_eq_some hf)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          have h0 : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hb.1
          have h1 : (p.2 : ℝ) ≤ (lc.D : ℝ) := by exact_mod_cast hb.2
          exact ⟨div_nonneg h0 hDpos_R.le, (div_le_one hDpos_R).mpr h1⟩
    · have hsm := @halfH_smul P s lc.hs ((lc.D : ℝ)⁻¹) (vecFn P s lc.uStar) hr
      have heq : (fun x => (lc.D : ℝ)⁻¹ * vecFn P s lc.uStar x) = wStar := funext fun x => by
        dsimp only [wStar]; rw [div_eq_inv_mul]
      rw [heq, (huKerH hr).1 rfl, mul_zero] at hsm; exact hsm
  have hwStar_score : ∑ y ∈ EGK P s ∩ BGK, wStar y = (vecBScore lc.uStar : ℝ) / (lc.D : ℝ) := by
    rw [vecBScore_eq_sum ht hs_eq hEP huSrt huSupp, Finset.sum_div]
  set p0 := ctz121 lc.pMask
  set p1 := msb121 lc.pMask
  set eMask := maskSub maskUA (Nat.lor lc.pMask (shiftMask lc.pMask lc.hs))
  have he_le : eMask ≤ maskAll := maskSub_le_maskAll maskUA_le
  set rem0 := peelOutside ((p0 : Int) + (p1 : Int) + lc.hs) 40 eMask
  cases hrun : runExactHrOps lc.hs lc.pMask 48 lc.hrW rem0 0 [] with
  | none => rw [hrun] at hmatch; cases hmatch
  | some st =>
    rcases st with ⟨r1, m1, c1⟩
    rw [hrun] at hmatch; dsimp only at hmatch
    rw [Bool.and_eq_true] at hmatch
    obtain ⟨helim, hcases⟩ := hmatch
    have hf_le : ∀ f ∈ lc.fCoords, f ≤ 120 := fun f hf =>
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfCoords f hf)).1
    have hf_E : ∀ f ∈ lc.fCoords, fromHalf f ∈ EGK P s := fun f hf =>
      (testBit_eMask_iff ht hs_eq hEP (hf_le f hf)).mp
        ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfCoords f hf)).2
    have hrecF : recoverGK P s (lc.fCoords.toFinset.image fromHalf) := by
      intro w hwF hwM x hxE
      have hH : ∀ hr : ℤ, halfH P s lc.hs w hr ∈ (⊥ : AddSubgroup ℝ) := fun hr =>
        (M_mem_subgrp_iff_halfH ht hs_eq ⊥ w).mp (fun d hd => mem_bot_iff.mpr (hwM d hd)) hr
      obtain ⟨_, hpeel⟩ := checkExtraCert_peel_init ht hs_eq hEP ⊥ w hH
      have hinv1 := runExactHrOps_sound hH hEP.le_all hEP.bit_iff (fun x hx => halfSet_le_120 hEP.sub_U hx) hpeel hrun
      have hact := allActiveClasses_inv hinv1
      have hfree_S : ∀ f ∈ lc.fCoords, hwFn P s w (f : ℤ) ∈ (⊥ : AddSubgroup ℝ) := fun f hf => by
        rw [mem_bot_iff, hwFn_eq_wExt]
        simp only [hf_E f hf, ↓reduceIte]
        exact hwF _ (Finset.mem_image.mpr ⟨f, List.mem_toFinset.mpr hf, rfl⟩)
      exact mem_bot_iff.mp (activeCls_all_in_S_of_elim ht hEP hH hact (Or.inl ⟨rfl, rfl⟩) hf_le hfree_S helim x hxE)
    refine Finset.mem_filter.mpr ⟨ht, ⟨wStar, hwStar_val, fun v hv_val hv_bin => ?_⟩⟩
    rw [hwStar_score]
    have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
    rcases hfC : lc.fCoords with _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩
    · rw [hfC] at hcases; cases hcases
    · rcases hbas : lc.basis with _ | ⟨⟨db1, vb1⟩, _ | _⟩
      · rw [hfC, hbas] at hcases; cases hcases
      · rw [hfC, hbas] at hcases
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcases
        obtain ⟨⟨⟨hdb1, hvb1_ker⟩, hvb1_f1⟩, hcb1⟩ := hcases
        have hdb1_R : (0 : ℝ) < (db1 : ℝ) := by exact_mod_cast hdb1
        obtain ⟨_, hvb1_H⟩ := checkVecKer_sound ht hs_eq hEP hvb1_ker
        have hf1E : fromHalf f1 ∈ EGK P s := hf_E f1 (hfC ▸ List.mem_cons_self)
        have hdiv1 : (fromHalf f1 - 263) / 2 = f1 := by unfold fromHalf; omega
        have hv_eq : ∀ y ∈ EGK P s, v y = v (fromHalf f1) * (vecFn P s vb1 y / (db1 : ℝ)) := by
          let diff : ℕ → ℝ := fun y => v y - v (fromHalf f1) * (vecFn P s vb1 y / (db1 : ℝ))
          have hdiffF : ∀ y ∈ lc.fCoords.toFinset.image fromHalf, diff y = 0 := fun y hy => by
            rw [hfC] at hy; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.image_singleton, Finset.mem_singleton] at hy
            subst hy; dsimp only [diff, vecFn]; simp only [hf1E, ↓reduceIte, hdiv1, hvb1_f1]
            rw [div_self (ne_of_gt hdb1_R), mul_one, sub_self]
          have hdiffH : ∀ hr : ℤ, halfH P s lc.hs diff hr = 0 := fun hr => by
            have hvH := ((validGK_iff_halfH ht hs_eq v).mp hv_val).2 hr
            have h1 := (hvb1_H hr).1 rfl
            unfold halfH at hvH h1 ⊢
            have hhw : ∀ z : ℤ, hwFn P s diff z =
                hwFn P s v z - (v (fromHalf f1) / (db1 : ℝ)) * hwFn P s (vecFn P s vb1) z := fun z => by
              unfold hwFn wExt diff; split_ifs <;> ring
            simp only [hhw, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hA : ∑ x ∈ halfSet P, hwFn P s v (↑x + hr) = ∑ x ∈ halfSet P, hwFn P s v (↑x + lc.hs - hr) := by linarith
            have hB : ∑ x ∈ halfSet P, hwFn P s (vecFn P s vb1) (↑x + hr) =
                ∑ x ∈ halfSet P, hwFn P s (vecFn P s vb1) (↑x + lc.hs - hr) := by linarith
            rw [hA, hB, sub_self]
          have hdiffM : ∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * diff x = 0 := fun d hd =>
            mem_bot_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq ⊥ diff).mpr
              (fun hr => mem_bot_iff.mpr (hdiffH hr)) d hd)
          intro y hyE; exact sub_eq_zero.mp (hrecF diff hdiffF hdiffM y hyE)
        unfold checkBinaryCombo1 at hcb1
        dsimp only at hcb1
        rw [Bool.and_eq_true, decide_eq_true_eq] at hcb1
        obtain ⟨hbU_pos, hcb1_bin⟩ := hcb1
        rcases hv_bin (fromHalf f1) hf1E with h0 | h1
        · have hv0 : ∑ y ∈ EGK P s ∩ BGK, v y = 0 :=
            Finset.sum_eq_zero fun y hy => by rw [hv_eq y (Finset.mem_inter.mp hy).1, h0, zero_mul]
          rw [hv0]; exact div_pos (by exact_mod_cast hbU_pos) hDpos_R
        · have hisBin : (bitsOfFast eMask).all (fun x => evalVec vb1 (x : Int) == 0 || evalVec vb1 (x : Int) == db1) = true := by
            rw [List.all_eq_true]; intro x hx
            obtain ⟨hx120, hte⟩ := (mem_bitsOfFast_iff he_le).mp hx
            have hxE := (testBit_eMask_iff ht hs_eq hEP hx120).mp hte
            have hveq := hv_eq (fromHalf x) hxE
            have hdivx : (fromHalf x - 263) / 2 = x := fromHalf_inv x
            dsimp only [vecFn] at hveq; simp only [h1, one_mul, hxE, ↓reduceIte, hdivx] at hveq
            rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
            rcases hv_bin (fromHalf x) hxE with hvx0 | hvx1
            · left; rw [hvx0] at hveq
              have : (evalVec vb1 (x : Int) : ℝ) = 0 := by
                have := congrArg (fun t => t * (db1 : ℝ)) hveq.symm
                rw [div_mul_cancel₀ _ (ne_of_gt hdb1_R), zero_mul] at this; exact this
              exact_mod_cast this
            · right; rw [hvx1] at hveq
              have : (evalVec vb1 (x : Int) : ℝ) = (db1 : ℝ) := by
                have := congrArg (fun t => t * (db1 : ℝ)) hveq.symm
                rw [div_mul_cancel₀ _ (ne_of_gt hdb1_R), one_mul] at this; exact this
              exact_mod_cast this
          have hcb1_lt : lc.D * (bitsOfFast eMask).foldl (fun acc x =>
              if testBit maskB x && (evalVec vb1 (x : Int) == db1) then acc + 1 else acc) (0 : Int) < vecBScore lc.uStar := by
            rw [hisBin] at hcb1_bin
            simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hcb1_bin
          have hsum_v : ∑ y ∈ EGK P s ∩ BGK, v y =
              (((bitsOfFast eMask).foldl (fun acc x =>
                if testBit maskB x && (evalVec vb1 (x : Int) == db1) then acc + 1 else acc) (0 : Int) : Int) : ℝ) := by
            rw [foldl_count_eBits ht hs_eq hEP (fun x => evalVec vb1 (x : Int) == db1)]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyE := (Finset.mem_inter.mp hy).1
            rw [hv_eq y hyE, h1, one_mul]; dsimp only [vecFn]; simp only [hyE, ↓reduceIte]
            have hbin_y := hv_bin y hyE
            rw [hv_eq y hyE, h1, one_mul] at hbin_y; dsimp only [vecFn] at hbin_y; simp only [hyE, ↓reduceIte] at hbin_y
            rcases hbin_y with h0 | hd
            · have hne : evalVec vb1 (((y - 263) / 2 : ℕ) : Int) ≠ db1 := fun heq => by
                rw [heq, div_self (ne_of_gt hdb1_R)] at h0; norm_num at h0
              rw [h0, beq_false_of_ne hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            · have heq : evalVec vb1 (((y - 263) / 2 : ℕ) : Int) = db1 := by
                have : (evalVec vb1 (((y - 263) / 2 : ℕ) : Int) : ℝ) = (db1 : ℝ) := by
                  have := congrArg (fun t => t * (db1 : ℝ)) hd
                  rw [div_mul_cancel₀ _ (ne_of_gt hdb1_R), one_mul] at this; exact this
                exact_mod_cast this
              rw [hd, heq]; simp only [beq_self_eq_true, ↓reduceIte]
          rw [hsum_v]
          have hlt_R : (lc.D : ℝ) * (((bitsOfFast eMask).foldl (fun acc x =>
              if testBit maskB x && (evalVec vb1 (x : Int) == db1) then acc + 1 else acc) (0 : Int) : Int) : ℝ) <
              (vecBScore lc.uStar : ℝ) := by exact_mod_cast hcb1_lt
          exact (lt_div_iff₀ hDpos_R).mpr (by linarith)
      · rw [hfC, hbas] at hcases; cases hcases
    · rcases hbas : lc.basis with _ | ⟨⟨db1, vb1⟩, _ | ⟨⟨db2, vb2⟩, _ | _⟩⟩
      · rw [hfC, hbas] at hcases; cases hcases
      · rw [hfC, hbas] at hcases; cases hcases
      · rw [hfC, hbas] at hcases
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcases
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdb1, hdb2⟩, hf12⟩, hvb1_ker⟩, hvb2_ker⟩, hvb1_f1⟩, hvb1_f2⟩, hvb2_f1⟩, hvb2_f2⟩, hcb2⟩ := hcases
        have hdb1_R : (0 : ℝ) < (db1 : ℝ) := by exact_mod_cast hdb1
        have hdb2_R : (0 : ℝ) < (db2 : ℝ) := by exact_mod_cast hdb2
        obtain ⟨_, hvb1_H⟩ := checkVecKer_sound ht hs_eq hEP hvb1_ker
        obtain ⟨_, hvb2_H⟩ := checkVecKer_sound ht hs_eq hEP hvb2_ker
        have hf1E : fromHalf f1 ∈ EGK P s := hf_E f1 (hfC ▸ List.mem_cons_self)
        have hf2E : fromHalf f2 ∈ EGK P s := hf_E f2 (hfC ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hdiv1 : (fromHalf f1 - 263) / 2 = f1 := fromHalf_inv f1
        have hdiv2 : (fromHalf f2 - 263) / 2 = f2 := fromHalf_inv f2
        have hv_eq : ∀ y ∈ EGK P s, v y =
            v (fromHalf f1) * (vecFn P s vb1 y / (db1 : ℝ)) +
            v (fromHalf f2) * (vecFn P s vb2 y / (db2 : ℝ)) := by
          let diff : ℕ → ℝ := fun y =>
            v y - v (fromHalf f1) * (vecFn P s vb1 y / (db1 : ℝ)) - v (fromHalf f2) * (vecFn P s vb2 y / (db2 : ℝ))
          have hdiffF : ∀ y ∈ lc.fCoords.toFinset.image fromHalf, diff y = 0 := fun y hy => by
            rw [hfC] at hy; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · dsimp only [diff, vecFn]; simp only [hf1E, ↓reduceIte, hdiv1, hvb1_f1, hvb2_f1, Int.cast_zero, zero_div, mul_zero, sub_zero]
              rw [div_self (ne_of_gt hdb1_R), mul_one, sub_self]
            · dsimp only [diff, vecFn]; simp only [hf2E, ↓reduceIte, hdiv2, hvb1_f2, hvb2_f2, Int.cast_zero, zero_div, mul_zero, sub_zero]
              rw [div_self (ne_of_gt hdb2_R), mul_one, sub_self]
          have hdiffH : ∀ hr : ℤ, halfH P s lc.hs diff hr = 0 := fun hr => by
            have hvH := ((validGK_iff_halfH ht hs_eq v).mp hv_val).2 hr
            have h1 := (hvb1_H hr).1 rfl
            have h2 := (hvb2_H hr).1 rfl
            unfold halfH at hvH h1 h2 ⊢
            have hhw : ∀ z : ℤ, hwFn P s diff z =
                hwFn P s v z - (v (fromHalf f1) / (db1 : ℝ)) * hwFn P s (vecFn P s vb1) z -
                (v (fromHalf f2) / (db2 : ℝ)) * hwFn P s (vecFn P s vb2) z := fun z => by
              unfold hwFn wExt diff; split_ifs <;> ring
            simp only [hhw, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hA : ∑ x ∈ halfSet P, hwFn P s v (↑x + hr) = ∑ x ∈ halfSet P, hwFn P s v (↑x + lc.hs - hr) := by linarith
            have hB : ∑ x ∈ halfSet P, hwFn P s (vecFn P s vb1) (↑x + hr) =
                ∑ x ∈ halfSet P, hwFn P s (vecFn P s vb1) (↑x + lc.hs - hr) := by linarith
            have hC : ∑ x ∈ halfSet P, hwFn P s (vecFn P s vb2) (↑x + hr) =
                ∑ x ∈ halfSet P, hwFn P s (vecFn P s vb2) (↑x + lc.hs - hr) := by linarith
            rw [hA, hB, hC, sub_self]
          have hdiffM : ∀ d ∈ JGK, ∑ x ∈ EGK P s, MGK P s d x * diff x = 0 := fun d hd =>
            mem_bot_iff.mp ((M_mem_subgrp_iff_halfH ht hs_eq ⊥ diff).mpr
              (fun hr => mem_bot_iff.mpr (hdiffH hr)) d hd)
          intro y hyE; linarith [hrecF diff hdiffF hdiffM y hyE]
        unfold checkBinaryCombo2 at hcb2
        dsimp only at hcb2
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcb2
        obtain ⟨⟨⟨hc00, hc10⟩, hc01⟩, hc11⟩ := hcb2
        have hhandle : ∀ (m1 m2 : Int),
            v (fromHalf f1) = (m1 : ℝ) → v (fromHalf f2) = (m2 : ℝ) →
            (let denom := db1 * db2
             let isBin := (bitsOfFast eMask).all fun (x : Nat) =>
               let num := m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int)
               num == 0 || num == denom
             if !isBin then true
             else
               let bScore := (bitsOfFast eMask).foldl (fun (acc : Int) (x : Nat) =>
                 let num := m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int)
                 if testBit maskB x && num == denom then acc + 1 else acc) (0 : Int)
               decide (lc.D * bScore < vecBScore lc.uStar)) = true →
            ∑ y ∈ EGK P s ∩ BGK, v y < (vecBScore lc.uStar : ℝ) / (lc.D : ℝ) := by
          intro m1 m2 hm1 hm2 hchk
          have hden_pos : (0 : ℝ) < ((db1 * db2 : Int) : ℝ) := by push_cast; positivity
          have hvy_num : ∀ y ∈ EGK P s,
              v y * ((db1 * db2 : Int) : ℝ) =
              ((m1 * db2 * evalVec vb1 (((y - 263) / 2 : ℕ) : Int) +
                m2 * db1 * evalVec vb2 (((y - 263) / 2 : ℕ) : Int) : Int) : ℝ) := fun y hyE => by
            rw [hv_eq y hyE, hm1, hm2]; dsimp only [vecFn]; simp only [hyE, ↓reduceIte]
            have h1' : (evalVec vb1 (((y - 263) / 2 : ℕ) : Int) : ℝ) / (db1 : ℝ) * ((db1 : ℝ) * (db2 : ℝ)) =
                (db2 : ℝ) * (evalVec vb1 (((y - 263) / 2 : ℕ) : Int) : ℝ) := by
              rw [div_mul_eq_mul_div, mul_comm (evalVec vb1 _ : ℝ), mul_assoc,
                  mul_div_cancel_left₀ _ (ne_of_gt hdb1_R)]
            have h2' : (evalVec vb2 (((y - 263) / 2 : ℕ) : Int) : ℝ) / (db2 : ℝ) * ((db1 : ℝ) * (db2 : ℝ)) =
                (db1 : ℝ) * (evalVec vb2 (((y - 263) / 2 : ℕ) : Int) : ℝ) := by
              rw [mul_comm (db1 : ℝ) (db2 : ℝ), div_mul_eq_mul_div, mul_comm (evalVec vb2 _ : ℝ), mul_assoc,
                  mul_div_cancel_left₀ _ (ne_of_gt hdb2_R)]
            rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul,
                right_distrib, mul_assoc, mul_assoc, h1', h2']; ring
          have hisBin : ((bitsOfFast eMask).all fun (x : Nat) =>
              let num := m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int)
              num == 0 || num == db1 * db2) = true := by
            rw [List.all_eq_true]; intro x hx
            obtain ⟨hx120, hte⟩ := (mem_bitsOfFast_iff he_le).mp hx
            have hxE := (testBit_eMask_iff ht hs_eq hEP hx120).mp hte
            have hdivx : (fromHalf x - 263) / 2 = x := fromHalf_inv x
            have hyn := hvy_num (fromHalf x) hxE
            rw [hdivx] at hyn
            dsimp only; rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
            rcases hv_bin (fromHalf x) hxE with h0 | h1
            · left; rw [h0, zero_mul] at hyn; exact_mod_cast hyn.symm
            · right; rw [h1, one_mul] at hyn; exact_mod_cast hyn.symm
          have hchk_lt : lc.D * (bitsOfFast eMask).foldl (fun (acc : Int) (x : Nat) =>
              if testBit maskB x && (m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int) == db1 * db2)
              then acc + 1 else acc) (0 : Int) < vecBScore lc.uStar := by
            dsimp only at hchk
            rw [hisBin] at hchk
            simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hchk
          have hsum_v : ∑ y ∈ EGK P s ∩ BGK, v y =
              (((bitsOfFast eMask).foldl (fun (acc : Int) (x : Nat) =>
                if testBit maskB x && (m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int) == db1 * db2)
                then acc + 1 else acc) (0 : Int) : Int) : ℝ) := by
            rw [foldl_count_eBits ht hs_eq hEP (fun x =>
              m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int) == db1 * db2)]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyE := (Finset.mem_inter.mp hy).1
            have hyn := hvy_num y hyE
            rcases hv_bin y hyE with h0 | h1
            · rw [h0, zero_mul] at hyn
              have hne : m1 * db2 * evalVec vb1 (((y - 263) / 2 : ℕ) : Int) +
                  m2 * db1 * evalVec vb2 (((y - 263) / 2 : ℕ) : Int) ≠ db1 * db2 := fun heq => by
                rw [heq] at hyn; linarith
              rw [h0, beq_false_of_ne hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            · rw [h1, one_mul] at hyn
              have heq : m1 * db2 * evalVec vb1 (((y - 263) / 2 : ℕ) : Int) +
                  m2 * db1 * evalVec vb2 (((y - 263) / 2 : ℕ) : Int) = db1 * db2 := by exact_mod_cast hyn.symm
              rw [h1, heq]; simp only [beq_self_eq_true, ↓reduceIte]
          rw [hsum_v]
          have hlt_R : (lc.D : ℝ) * (((bitsOfFast eMask).foldl (fun (acc : Int) (x : Nat) =>
              if testBit maskB x && (m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int) == db1 * db2)
              then acc + 1 else acc) (0 : Int) : Int) : ℝ) < (vecBScore lc.uStar : ℝ) := by exact_mod_cast hchk_lt
          exact (lt_div_iff₀ hDpos_R).mpr (by linarith)
        rcases hv_bin (fromHalf f1) hf1E with h10 | h11 <;>
          rcases hv_bin (fromHalf f2) hf2E with h20 | h21
        · exact hhandle 0 0 (by simpa using h10) (by simpa using h20) hc00
        · exact hhandle 0 1 (by simpa using h10) (by simpa using h21) hc01
        · exact hhandle 1 0 (by simpa using h11) (by simpa using h20) hc10
        · exact hhandle 1 1 (by simpa using h11) (by simpa using h21) hc11
      · rw [hfC, hbas] at hcases; cases hcases
    · rw [hfC] at hcases; cases hcases

/-- Soundness of exact asymmetric leaf certificates `checkLeafCert`! -/
lemma checkLeafCert_sound {P : Finset ℕ} {s hs : ℤ} {pMask rem mergedM : Nat}
    {classes : List (Nat × Nat)} {inExtraK0 inExtra inLoss : Nat → Bool} {lc : LeafCert}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs) (hEP : ExactP P pMask)
    (hinv_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
      (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w rem mergedM classes)
    (hK0_imp : inExtraK0 pMask = true → inExtra pMask = true ∧ ¬ isLossGK (P, s))
    (hck : checkLeafCert hs pMask rem mergedM classes inExtraK0 inExtra inLoss lc = true) :
    (isExtraGK (P, s) → inExtra pMask = true) ∧
    (isLossGK (P, s) → inLoss pMask = true) := by
  have hnotExtra_of_sat : ∀ (gBits : List Nat) (elim : List (Nat × List (Int × Int)))
      (pivG : List Nat) (kerVecs : List (List (Nat × Int))),
      gBits.all (fun g => g ≤ 120 && testBit (maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))) g) = true →
      gBits.length = pivG.length →
      checkElimSteps hs pMask true (filterDepClasses (allActiveClasses rem mergedM classes) gBits) elim = true →
      kerVecs.all (fun v => checkVecKer hs pMask v 0) = true →
      checkLinIndep 0 pivG kerVecs = true →
      ¬ isExtraGK (P, s) := by
    intro gBits elim pivG kerVecs hgBits hlen helim hker hind
    have hg_le : ∀ g ∈ gBits, g ≤ 120 := fun g hg =>
      of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hgBits g hg)).1
    have hg_E : ∀ g ∈ gBits, fromHalf g ∈ EGK P s := fun g hg =>
      (testBit_eMask_iff ht hs_eq hEP (hg_le g hg)).mp
        ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hgBits g hg)).2
    set G : Finset ℕ := gBits.toFinset.image fromHalf
    have hGE : G ⊆ EGK P s := fun y hy => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy; exact hg_E g (List.mem_toFinset.mp hg)
    have hGcard : G.card ≤ gBits.length := le_trans Finset.card_image_le (List.toFinset_card_le _)
    have hsatG : saturateGK P s G := by
      intro w hwG hwM x hxE
      have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ zSubgroup :=
        (M_mem_subgrp_iff_halfH ht hs_eq zSubgroup w).mp fun d hd => mem_zSubgroup_iff.mpr (hwM d hd)
      have hact := allActiveClasses_inv (hinv_all zSubgroup w hH)
      have hfree_S : ∀ g ∈ gBits, hwFn P s w (g : ℤ) ∈ zSubgroup := fun g hg => by
        rw [hwFn_eq_wExt]; simp only [hg_E g hg, ↓reduceIte]
        exact mem_zSubgroup_iff.mpr (hwG _ (Finset.mem_image.mpr ⟨g, List.mem_toFinset.mpr hg, rfl⟩))
      exact mem_zSubgroup_iff.mp (activeCls_all_in_S_of_elim ht hEP hH hact (Or.inr ⟨rfl, rfl⟩) hg_le hfree_S helim x hxE)
    rintro ⟨F, _, hrecF, hnoSat⟩
    have hFge := checkLinIndep_card_ge ht hs_eq hEP (fun v hv => List.all_eq_true.mp hker v hv) hind hrecF
    exact hnoSat G hGE (by omega) hsatG
  unfold checkLeafCert at hck
  dsimp only at hck
  cases lc with
  | inExtraK0 =>
    obtain ⟨hEx, hNoL⟩ := hK0_imp hck
    exact ⟨fun _ => hEx, fun hL => absurd hL hNoL⟩
  | both =>
    rw [Bool.and_eq_true] at hck
    exact ⟨fun _ => hck.1, fun _ => hck.2⟩
  | inExtraNotLoss vStarMask D lam =>
    rw [Bool.and_eq_true] at hck
    have hNoL := checkLpDual_sound ht hs_eq hEP
      (fun w hH => hinv_all ⊥ w (fun hr => mem_bot_iff.mpr (hH hr))) hck.2
    exact ⟨fun _ => hck.1, fun hL => absurd hL hNoL⟩
  | inLossNotExtra gBits elim pivG kerVecs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨hInL, hgBits⟩, hlen⟩, helim⟩, hker⟩, hind⟩ := hck
    have hNoE := hnotExtra_of_sat gBits elim pivG kerVecs hgBits hlen helim hker hind
    exact ⟨fun hE => absurd hE hNoE, fun _ => hInL⟩
  | neitherK0 elim =>
    have hsat0 : saturateGK P s ∅ := by
      intro w _ hwM x hxE
      have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ zSubgroup :=
        (M_mem_subgrp_iff_halfH ht hs_eq zSubgroup w).mp fun d hd => mem_zSubgroup_iff.mpr (hwM d hd)
      have hact := allActiveClasses_inv (hinv_all zSubgroup w hH)
      have hfilt : filterDepClasses (allActiveClasses rem mergedM classes) [] = allActiveClasses rem mergedM classes := by
        unfold filterDepClasses listToMask; simp
      rw [← hfilt] at hck
      exact mem_zSubgroup_iff.mp (activeCls_all_in_S_of_elim ht hEP hH hact (Or.inr ⟨rfl, rfl⟩)
        (fun _ h => by cases h) (fun _ h => by cases h) hck x hxE)
    have hNoE : ¬ isExtraGK (P, s) := fun ⟨F, _, _, hnoSat⟩ =>
      hnoSat ∅ (Finset.empty_subset _) (Nat.zero_le _) hsat0
    have hrec0 : recoverGK P s ∅ := by
      intro w _ hwM x hxE
      have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ (⊥ : AddSubgroup ℝ) := fun hr =>
        (M_mem_subgrp_iff_halfH ht hs_eq ⊥ w).mp (fun d hd => mem_bot_iff.mpr (hwM d hd)) hr
      have hact := allActiveClasses_inv (hinv_all ⊥ w hH)
      -- `elim` has `unitOnly = true` (every pivot is `±1 ≠ 0`), so it ALSO works for `S = ⊥`!
      have hfilt : filterDepClasses (allActiveClasses rem mergedM classes) [] = allActiveClasses rem mergedM classes := by
        unfold filterDepClasses listToMask; simp
      have helimF : checkElimSteps hs pMask false (filterDepClasses (allActiveClasses rem mergedM classes) []) elim = true := by
        rw [hfilt]
        have hmono : ∀ (l : List (Nat × Nat)) (el : List (Nat × List (Int × Int))),
            checkElimSteps hs pMask true l el = true → checkElimSteps hs pMask false l el = true := by
          intro l el; induction el generalizing l with
          | nil => intro h; cases l <;> exact h
          | cons step rs ih =>
            rcases step with ⟨pb, cs⟩
            intro h; rw [checkElimSteps] at h ⊢; dsimp only at h ⊢
            cases hf : l.find? (fun p => testBit (Nat.lor p.1 p.2) pb) with
            | none => rw [hf] at h; cases h
            | some piv =>
              rcases piv with ⟨pP, nP⟩
              rw [hf] at h; dsimp only at h ⊢
              simp only [↓reduceIte, Bool.false_eq_true] at h ⊢
              cases h1 : (evalDualClass hs pMask cs pP nP == 1 || evalDualClass hs pMask cs pP nP == -1)
              · simp [h1] at h
              · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
                have hne : (evalDualClass hs pMask cs pP nP != 0) = true := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at h1
                  rcases h1 with h1' | h1' <;> simp [h1']
                simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
                exact ⟨h.1, ih _ h.2⟩
        exact hmono _ _ hck
      exact mem_bot_iff.mp (activeCls_all_in_S_of_elim ht hEP hH hact (Or.inl ⟨rfl, rfl⟩)
        (fun _ h => by cases h) (fun _ h => by cases h) helimF x hxE)
    have hNoL : ¬ isLossGK (P, s) := by
      rintro ⟨w, hval, hstrict⟩
      have hw0 : ∀ x ∈ EGK P s, w x = 0 := hrec0 w (fun _ h => by cases h) hval.2
      have hv0_val : validGK P s (fun _ => 0) := ⟨fun _ _ => by norm_num, fun _ _ => by simp⟩
      have hsum_w : ∑ x ∈ EGK P s ∩ BGK, w x = 0 :=
        Finset.sum_eq_zero fun x hx => hw0 x (Finset.mem_inter.mp hx).1
      have hsum_0 : ∑ x ∈ EGK P s ∩ BGK, (0 : ℝ) = 0 := Finset.sum_const_zero
      linarith [hstrict (fun _ => 0) hv0_val (fun _ _ => Or.inl rfl)]
    exact ⟨fun hE => absurd hE hNoE, fun hL => absurd hL hNoL⟩
  | neither gBits elim pivG kerVecs vStarMask D lam =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨hgBits, hlen⟩, helim⟩, hker⟩, hind⟩, hlp⟩ := hck
    have hNoE := hnotExtra_of_sat gBits elim pivG kerVecs hgBits hlen helim hker hind
    have hNoL := checkLpDual_sound ht hs_eq hEP
      (fun w hH => hinv_all ⊥ w (fun hr => mem_bot_iff.mpr (hH hr))) hlp
    exact ⟨fun hE => absurd hE hNoE, fun hL => absurd hL hNoL⟩

end

end Gk04
