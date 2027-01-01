import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.BitmaskLemmas
import Conjectures.TriangleLogSaving.Gk04.Algebra
import Conjectures.TriangleLogSaving.Gk04.SoundnessCore
import Conjectures.TriangleLogSaving.Gk04.SoundnessBox
import Conjectures.TriangleLogSaving.Gk04.SoundnessElim
import Conjectures.TriangleLogSaving.Gk04.SoundnessLeaf
import Conjectures.TriangleLogSaving.Gk04.Targets

/-!
# Top-Level Tree & Global Soundness for GK04 (`N = 1024`)

Proves soundness of:
- `verifyTree` (recursive exclusion tree with `D`, `P`, `K`, `B`, `X`)
- `checkKDirList` & `checkKAll` (asymmetric first-mismatch dispatch)
- `checkHp0Cert`, `checkForSCertLoop`, `checkForSCert` (exhaustive `P` search per `hs`)
- `gk04_main_from_certs`: combines forward certificates (`ExtraCert`, `LossCert`) +
  exclusion trees (`checkForSCert`) + `Targets.lean` counting to deduce:
  `extraGK.card = 1393 ∧ lossGK.card = 122 ∧ extraGK ∩ lossGK = {({291, 321, 323, 383}, 114)}`!
-/

namespace Gk04

open Classical

noncomputable section

/-! ## Section 1: Helpers (`exists_exactP`, `rem_zero_not_extra_not_loss`, `leafTreeNodup`) -/

lemma exists_exactP {P : Finset ℕ} (hPU : P ⊆ UGK) : ∃ pMask : Nat, ExactP P pMask := by
  let pMask := listToMask (halfSet P).toList
  have hle : ∀ x ∈ (halfSet P).toList, x ≤ 120 := fun x hx =>
    halfSet_le_120 hPU (Finset.mem_toList.mp hx)
  refine ⟨pMask, listToMask_le_maskAll hle, hPU, fun x _ => ?_⟩
  dsimp only [pMask]
  rw [testBit_listToMask_iff, Finset.mem_toList]

lemma rem_zero_not_extra_not_loss {P : Finset ℕ} {s hs : ℤ} {m : Nat} {cs : List (Nat × Nat)}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hinv0 : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
      (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w 0 m cs) :
    ¬ isExtraGK (P, s) ∧ ¬ isLossGK (P, s) := by
  constructor
  · rintro ⟨F, _, _, hnoSat⟩
    have hsat0 : saturateGK P s ∅ := fun w _ hwM x hxE => by
      have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ zSubgroup :=
        (M_mem_subgrp_iff_halfH ht hs_eq zSubgroup w).mp fun d hd => mem_zSubgroup_iff.mpr (hwM d hd)
      exact mem_zSubgroup_iff.mp (classInv_rem_zero (hinv0 zSubgroup w hH) x hxE)
    exact hnoSat ∅ (Finset.empty_subset _) (Nat.zero_le _) hsat0
  · rintro ⟨w, hval, hstrict⟩
    have hH : ∀ hr : ℤ, halfH P s hs w hr ∈ (⊥ : AddSubgroup ℝ) := fun hr =>
      mem_bot_iff.mpr (((validGK_iff_halfH ht hs_eq w).mp hval).2 hr)
    have hw0 : ∀ x ∈ EGK P s, w x = 0 := fun x hxE =>
      mem_bot_iff.mp (classInv_rem_zero (hinv0 ⊥ w hH) x hxE)
    have hv0_val : validGK P s (fun _ => 0) := ⟨fun _ _ => by norm_num, fun _ _ => by simp⟩
    have hsum_w : ∑ x ∈ EGK P s ∩ BGK, w x = 0 :=
      Finset.sum_eq_zero fun x hx => hw0 x (Finset.mem_inter.mp hx).1
    have hsum_0 : ∑ x ∈ EGK P s ∩ BGK, (0 : ℝ) = 0 := Finset.sum_const_zero
    linarith [hstrict (fun _ => 0) hv0_val (fun _ _ => Or.inl rfl)]

/-! ## Section 2: `verifyTree_sound` -/

lemma verifyTree_sound {P : Finset ℕ} {s hs : ℤ} {p0 p1 symK fuel Pr Pc rem mergedM : Nat}
    {dir : Bool} {classes : List (Nat × Nat)} {inExtraK0 inExtra inLoss : Nat → Bool} {c : CertTree}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hbox : BoxInv P p0 p1 symK Pr Pc)
    (hsymK_pos : 1 ≤ symK) (hsymK_le : symK ≤ p1 - p0)
    (hasymP : if dir then (p1 - symK ∈ halfSet P ∧ p0 + symK ∉ halfSet P)
              else (p0 + symK ∈ halfSet P ∧ p1 - symK ∉ halfSet P))
    (hinv_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
      (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w rem mergedM classes)
    (hK0_imp : ∀ m, ExactP P m → inExtraK0 m = true → inExtra m = true ∧ ¬ isLossGK (P, s))
    (hver : verifyTree hs ((p0 : Int) + (p1 : Int) + hs) p0 p1 symK dir inExtraK0 inExtra inLoss
      fuel Pr Pc rem mergedM classes c = true) :
    ∃ pMask : Nat, ExactP P pMask ∧
      (isExtraGK (P, s) → inExtra pMask = true) ∧
      (isLossGK (P, s) → inLoss pMask = true) := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hnot_both_done : ¬ isExtraGK (P, s) ∧ ¬ isLossGK (P, s) →
      ∃ pMask : Nat, ExactP P pMask ∧
        (isExtraGK (P, s) → inExtra pMask = true) ∧
        (isLossGK (P, s) → inLoss pMask = true) := fun ⟨h1, h2⟩ =>
    let ⟨pMask, hEP⟩ := exists_exactP hPU
    ⟨pMask, hEP, fun h => absurd h h1, fun h => absurd h h2⟩
  induction fuel generalizing Pr Pc rem mergedM classes c with
  | zero => simp [verifyTree] at hver
  | succ fuel ih =>
    unfold verifyTree at hver
    dsimp only at hver
    have hinv0 := hinv_all ⊥ (fun _ => 0) (fun hr => by simp [halfH, hwFn, wExt])
    obtain ⟨Pr1, Pc1, rem1, m1, c1, hclean, hbox1, _⟩ := cleanBox_sound ht hs_eq hbox hinv0
    rw [hclean] at hver; dsimp only at hver
    have hinv1_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
        (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w rem1 m1 c1 := fun S w hH => by
      obtain ⟨Pr1', Pc1', rem1', m1', c1', hclean', _, hinv1'⟩ := cleanBox_sound ht hs_eq hbox (hinv_all S w hH)
      rw [hclean] at hclean'
      injection hclean' with hEq
      cases hEq
      exact hinv1'
    cases c with
    | D =>
      rcases hdom : dominoCascade ((p0 : Int) + (p1 : Int) + hs) symK dir 40 rem1 m1 c1 with ⟨r2, m2, c2⟩
      rw [hdom] at hver; dsimp only at hver
      have hr2 : r2 = 0 := beq_iff_eq.mp hver
      apply hnot_both_done
      apply rem_zero_not_extra_not_loss (m := m2) (cs := c2) ht hs_eq
      intro S w hH
      have hd := dominoCascade_sound (fuel := 40) hH hbox1.p0_mem hbox1.p1_mem hbox1.p_bounds hsymK_pos hsymK_le
        hbox1.sym_init hasymP (hinv1_all S w hH)
      rw [hdom, hr2] at hd; exact hd
    | P wBits =>
      dsimp only at hver
      cases hrun : runHrStream hs ((p0 : Int) + (p1 : Int) + hs) symK dir Pr1 Pc1 40 wBits rem1 m1 c1 with
      | none => rw [hrun] at hver; cases hver
      | some st =>
        rcases st with ⟨r2, m2, c2⟩
        rw [hrun] at hver
        cases r2 with
        | zero =>
          apply hnot_both_done
          apply rem_zero_not_extra_not_loss (m := m2) (cs := c2) ht hs_eq
          intro S w hH
          exact runHrStream_sound hH hbox1 hsymK_pos hsymK_le hasymP (hinv1_all S w hH) hrun
        | succ _ => cases hver
    | K wBits =>
      dsimp only at hver
      cases hrun : runHrStream hs ((p0 : Int) + (p1 : Int) + hs) symK dir Pr1 Pc1 40 wBits rem1 m1 c1 with
      | none => rw [hrun] at hver; cases hver
      | some st =>
        rcases st with ⟨r2, m2, c2⟩
        rw [hrun] at hver
        apply hnot_both_done
        exact checkBoxK1_sound ht hs_eq hbox1
          (fun S w hH => runHrStream_sound hH hbox1 hsymK_pos hsymK_le hasymP (hinv1_all S w hH) hrun) hver
    | B wBits b l r =>
      dsimp only at hver
      by_cases hbgt : b > 120
      · simp only [hbgt, ↓reduceIte] at hver; cases hver
      · simp only [hbgt, ↓reduceIte] at hver
        have hb120 : b ≤ 120 := by omega
        cases hrun : runHrStream hs ((p0 : Int) + (p1 : Int) + hs) symK dir Pr1 Pc1 40 wBits rem1 m1 c1 with
        | none => rw [hrun] at hver; cases hver
        | some st =>
          rcases st with ⟨r2, m2, c2⟩
          rw [hrun] at hver
          have hinv2_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
              (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w r2 m2 c2 := fun S w hH =>
            runHrStream_sound hH hbox1 hsymK_pos hsymK_le hasymP (hinv1_all S w hH) hrun
          cases r2 with
          | zero =>
            exact hnot_both_done (rem_zero_not_extra_not_loss ht hs_eq hinv2_all)
          | succ r2' =>
            simp only [Bool.and_eq_true] at hver
            by_cases hbP : b ∈ halfSet P
            · have hboxL : BoxInv P p0 p1 symK (Nat.lor Pr1 (Nat.shiftLeft 1 b)) Pc1 :=
                ⟨lor_le_maskAll hbox1.Pr_le (shiftLeft_one_le_maskAll hb120), hbox1.Pc_le,
                 (fun x hx ht => by
                   rw [testBit_lor, Bool.or_eq_true] at ht
                   rcases ht with h1 | h2
                   · exact hbox1.Pr_sub x hx h1
                   · rw [testBit_shiftLeft_one_true] at h2; subst h2; exact hbP),
                 hbox1.P_sub, hbox1.p0_mem, hbox1.p1_mem, hbox1.p_bounds, hbox1.sym_init⟩
              exact ih hboxL hinv2_all hver.1
            · have hboxR : BoxInv P p0 p1 symK Pr1 (maskSub Pc1 (Nat.shiftLeft 1 b)) :=
                ⟨hbox1.Pr_le, maskSub_le_maskAll hbox1.Pc_le, hbox1.Pr_sub,
                 (fun x hx => by
                   obtain ⟨hx120, hxPc⟩ := hbox1.P_sub x hx
                   refine ⟨hx120, ?_⟩
                   rw [testBit_maskSub hx120, hxPc, Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
                   exact beq_false_of_ne (fun h => hbP (h ▸ hx))),
                 hbox1.p0_mem, hbox1.p1_mem, hbox1.p_bounds, hbox1.sym_init⟩
              exact ih hboxR hinv2_all hver.2
    | X wBits lc =>
      cases hsub : (maskSub Pc1 Pr1 != 0)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hver
        have hsub0 : (maskSub Pc1 Pr1 == 0) = true := by simpa [bne] using hsub
        have hEP : ExactP P Pr1 := ⟨hbox1.Pr_le, hPU, fun x hx =>
          ⟨hbox1.Pr_sub x hx, fun hxP => (maskSub_eq_zero_iff hbox1.Pc_le).mp hsub0 x hx (hbox1.P_sub x hxP).2⟩⟩
        cases hrun : runHrStream hs ((p0 : Int) + (p1 : Int) + hs) symK dir Pr1 Pc1 40 wBits rem1 m1 c1 with
        | none => rw [hrun] at hver; cases hver
        | some st =>
          rcases st with ⟨r2, m2, c2⟩
          rw [hrun] at hver
          have hinv2_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
              (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w r2 m2 c2 := fun S w hH =>
            runHrStream_sound hH hbox1 hsymK_pos hsymK_le hasymP (hinv1_all S w hH) hrun
          obtain ⟨hEx, hLo⟩ := checkLeafCert_sound ht hs_eq hEP hinv2_all (hK0_imp Pr1 hEP) hver
          exact ⟨Pr1, hEP, hEx, hLo⟩
      · simp only [hsub, ↓reduceIte] at hver; cases hver

/-! ## Section 3: `checkKDirList`, `checkKAll`, `checkHp0Cert`, and `checkForSCert` Soundness -/

lemma checkKDirList_sound {P : Finset ℕ} {s hs : ℤ} {p0 p1 Pc0 Pr0 rem0 : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {dir : Bool} {xs : List Nat}
    {certs tail : List CertTree} {inBit : Nat}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hPr0_le : Pr0 ≤ maskAll) (hPc0_le : Pc0 ≤ maskAll)
    (hPr0_sub : ∀ x ≤ 120, testBit Pr0 x = true → x ∈ halfSet P)
    (hP_sub : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit Pc0 x = true)
    (hp0 : p0 ∈ halfSet P) (hp1 : p1 ∈ halfSet P)
    (hpb : ∀ x ∈ halfSet P, p0 ≤ x ∧ x ≤ p1)
    (hin_mem : inBit ∈ xs) (hin_P : inBit ∈ halfSet P)
    (hin_bounds : if dir then (p0 + p1) / 2 < inBit ∧ inBit < p1 else p0 < inBit ∧ inBit ≤ (p0 + p1 - 1) / 2)
    (hout_notP : p0 + p1 - inBit ∉ halfSet P)
    (hsym_init : ∀ j < (if dir then p1 - inBit else inBit - p0), p0 + j ∈ halfSet P ↔ p1 - j ∈ halfSet P)
    (hinv0_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
      (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w rem0 0 [])
    (hK0_imp : ∀ m, ExactP P m → inExtraK0 m = true → inExtra m = true ∧ ¬ isLossGK (P, s))
    (hck : checkKDirList hs ((p0 : Int) + (p1 : Int) + hs) p0 p1 Pc0 Pr0 rem0
      inExtraK0 inExtra inLoss dir xs certs = some tail) :
    ∃ pMask : Nat, ExactP P pMask ∧
      (isExtraGK (P, s) → inExtra pMask = true) ∧
      (isLossGK (P, s) → inLoss pMask = true) := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  induction xs generalizing certs with
  | nil => cases hin_mem
  | cons b rs ih =>
    unfold checkKDirList at hck; dsimp only at hck
    rcases List.mem_cons.mp hin_mem with rfl | hmem_rs
    · -- Hit `b = inBit`!
      set k := if dir then p1 - inBit else inBit - p0
      set outBit := p0 + p1 - inBit
      have hin120 : inBit ≤ 120 := halfSet_le_120 hPU hin_P
      have hp0_120 : p0 ≤ 120 := halfSet_le_120 hPU hp0
      have hp1_120 : p1 ≤ 120 := halfSet_le_120 hPU hp1
      have hp01 : p0 ≤ p1 := (hpb p0 hp0).2
      have hout120 : outBit ≤ 120 := by
        dsimp only [outBit]
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hin_bounds; omega
        · simp only [↓reduceIte] at hin_bounds; omega
      have hsymK_pos : 1 ≤ k := by
        dsimp only [k]
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hin_bounds ⊢; omega
        · simp only [↓reduceIte] at hin_bounds ⊢; omega
      have hsymK_le : k ≤ p1 - p0 := by
        dsimp only [k]
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hin_bounds ⊢; omega
        · simp only [↓reduceIte] at hin_bounds ⊢; omega
      have hasymP : if dir then (p1 - k ∈ halfSet P ∧ p0 + k ∉ halfSet P)
                    else (p0 + k ∈ halfSet P ∧ p1 - k ∉ halfSet P) := by
        dsimp only [k]
        cases dir
        · simp only [Bool.false_eq_true, ↓reduceIte] at hin_bounds ⊢
          have e1 : p0 + (inBit - p0) = inBit := by omega
          have e2 : p1 - (inBit - p0) = outBit := by dsimp only [outBit]; omega
          rw [e1, e2]; exact ⟨hin_P, hout_notP⟩
        · simp only [↓reduceIte] at hin_bounds ⊢
          have e1 : p1 - (p1 - inBit) = inBit := by omega
          have e2 : p0 + (p1 - inBit) = outBit := by dsimp only [outBit]; omega
          rw [e1, e2]; exact ⟨hin_P, hout_notP⟩
      have hbox1 : BoxInv P p0 p1 k (Nat.lor Pr0 (Nat.shiftLeft 1 inBit)) (maskSub Pc0 (Nat.shiftLeft 1 outBit)) :=
        ⟨lor_le_maskAll hPr0_le (shiftLeft_one_le_maskAll hin120), maskSub_le_maskAll hPc0_le,
         (fun x hx ht => by
           rw [testBit_lor, Bool.or_eq_true] at ht
           rcases ht with h1 | h2
           · exact hPr0_sub x hx h1
           · rw [testBit_shiftLeft_one_true] at h2; subst h2; exact hin_P),
         (fun x hx => by
           obtain ⟨hx120, hxPc⟩ := hP_sub x hx
           refine ⟨hx120, ?_⟩
           rw [testBit_maskSub hx120, hxPc, Bool.true_and, Bool.not_eq_true', testBit_shiftLeft_one]
           exact beq_false_of_ne (fun h => hout_notP (h ▸ hx))),
         hp0, hp1, hpb, hsym_init⟩
      have hinv0 := hinv0_all ⊥ (fun _ => 0) (fun hr => by simp [halfH, hwFn, wExt])
      obtain ⟨Pr2, Pc2, r2, m2, c2, hclean, hbox2, _⟩ := cleanBox_sound ht hs_eq hbox1 hinv0
      rw [hclean] at hck; dsimp only at hck
      have hinv2_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
          (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w r2 m2 c2 := fun S w hH => by
        obtain ⟨Pr2', Pc2', r2', m2', c2', hclean', _, hinv2'⟩ := cleanBox_sound ht hs_eq hbox1 (hinv0_all S w hH)
        rw [hclean] at hclean'; injection hclean' with hEq; cases hEq; exact hinv2'
      rcases hdom : dominoCascade ((p0 : Int) + (p1 : Int) + hs) k dir 40 r2 m2 c2 with ⟨r3, m3, c3⟩
      rw [hdom] at hck; dsimp only at hck
      have hinv3_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
          (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w r3 m3 c3 := fun S w hH => by
        have hd := dominoCascade_sound (fuel := 40) hH hbox2.p0_mem hbox2.p1_mem hbox2.p_bounds hsymK_pos hsymK_le
          hbox2.sym_init hasymP (hinv2_all S w hH)
        rw [hdom] at hd; exact hd
      cases hr3 : (r3 == 0)
      · simp only [hr3, Bool.false_eq_true, ↓reduceIte] at hck
        cases certs with
        | nil => cases hck
        | cons t rest =>
          dsimp only at hck
          cases hver : verifyTree hs ((p0 : Int) + (p1 : Int) + hs) p0 p1 k dir
              inExtraK0 inExtra inLoss 26 Pr2 Pc2 r3 m3 c3 t
          · simp only [hver, Bool.false_eq_true, ↓reduceIte] at hck; cases hck
          · exact verifyTree_sound ht hs_eq hbox2 hsymK_pos hsymK_le hasymP hinv3_all hK0_imp hver
      · have hr3_0 : r3 = 0 := beq_iff_eq.mp hr3
        subst hr3_0
        obtain ⟨h1, h2⟩ := rem_zero_not_extra_not_loss ht hs_eq hinv3_all
        obtain ⟨pMask, hEP⟩ := exists_exactP hPU
        exact ⟨pMask, hEP, fun h => absurd h h1, fun h => absurd h h2⟩
    · -- Skip `b` and recurse into `rs`!
      cases hclean : cleanBox hs p0 p1 (if dir then p1 - b else b - p0) 16
          (Nat.lor Pr0 (Nat.shiftLeft 1 b)) (maskSub Pc0 (Nat.shiftLeft 1 (p0 + p1 - b))) rem0 0 [] with
      | none =>
        rw [hclean] at hck; exact ih hmem_rs hck
      | some st =>
        rcases st with ⟨Pr2, Pc2, r2, m2, c2⟩
        rw [hclean] at hck; dsimp only at hck
        rcases hdom : dominoCascade ((p0 : Int) + (p1 : Int) + hs) (if dir then p1 - b else b - p0) dir 40 r2 m2 c2 with ⟨r3, m3, c3⟩
        rw [hdom] at hck; dsimp only at hck
        cases hr3 : (r3 == 0)
        · simp only [hr3, Bool.false_eq_true, ↓reduceIte] at hck
          cases certs with
          | nil => cases hck
          | cons t rest =>
            dsimp only at hck
            cases hver : verifyTree hs ((p0 : Int) + (p1 : Int) + hs) p0 p1 (if dir then p1 - b else b - p0) dir
                inExtraK0 inExtra inLoss 26 Pr2 Pc2 r3 m3 c3 t
            · simp only [hver, Bool.false_eq_true, ↓reduceIte] at hck; cases hck
            · simp only [hver, ↓reduceIte] at hck
              exact ih hmem_rs hck
        · simp only [hr3, ↓reduceIte] at hck
          exact ih hmem_rs hck

lemma checkKDirList_tail_subset {hs mSum : Int} {p0 p1 Pc0 Pr0 rem0 : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {dir : Bool} :
    ∀ {xs : List Nat} {certs tail : List CertTree},
      checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir xs certs = some tail →
      ∀ t ∈ tail, t ∈ certs
  | [], certs, tail, h => by
    unfold checkKDirList at h; injection h with hEq; subst hEq; exact fun _ h => h
  | b :: rs, certs, tail, h => by
    unfold checkKDirList at h; dsimp only at h
    cases hC : cleanBox hs p0 p1 (if dir then p1 - b else b - p0) 16
        (Nat.lor Pr0 (Nat.shiftLeft 1 b)) (maskSub Pc0 (Nat.shiftLeft 1 (p0 + p1 - b))) rem0 0 [] with
    | none => rw [hC] at h; exact checkKDirList_tail_subset h
    | some st =>
      rcases st with ⟨Pr2, Pc2, r2, m2, c2⟩
      rw [hC] at h; dsimp only at h
      rcases hD : dominoCascade mSum (if dir then p1 - b else b - p0) dir 40 r2 m2 c2 with ⟨r3, m3, c3⟩
      rw [hD] at h; dsimp only at h
      cases hr3 : (r3 == 0)
      · simp only [hr3, Bool.false_eq_true, ↓reduceIte] at h
        cases certs with
        | nil => cases h
        | cons t rest =>
          dsimp only at h
          cases hv : verifyTree hs mSum p0 p1 (if dir then p1 - b else b - p0) dir
              inExtraK0 inExtra inLoss 26 Pr2 Pc2 r3 m3 c3 t
          · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hv, ↓reduceIte] at h
            exact fun t' ht' => List.mem_cons_of_mem _ (checkKDirList_tail_subset h t' ht')
      · simp only [hr3, ↓reduceIte] at h; exact checkKDirList_tail_subset h

lemma checkKAll_sound {P : Finset ℕ} {s hs : ℤ} {p0 p1 Pc0 Pr0 rem0 : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {certs : List CertTree}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hPr0_le : Pr0 ≤ maskAll) (hPc0_le : Pc0 ≤ maskAll)
    (hPr0_sub : ∀ x ≤ 120, testBit Pr0 x = true → x ∈ halfSet P)
    (hP_sub : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit Pc0 x = true)
    (hp0 : p0 ∈ halfSet P) (hp1 : p1 ∈ halfSet P)
    (hpb : ∀ x ∈ halfSet P, p0 ≤ x ∧ x ≤ p1)
    (hinv0_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
      (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w rem0 0 [])
    (hK0_imp : ∀ m, ExactP P m → inExtraK0 m = true → inExtra m = true ∧ ¬ isLossGK (P, s))
    (hck : checkKAll hs ((p0 : Int) + (p1 : Int) + hs) p0 p1 Pc0 Pr0 rem0
      inExtraK0 inExtra inLoss certs = true) :
    ∃ pMask : Nat, ExactP P pMask ∧
      (isExtraGK (P, s) → inExtra pMask = true) ∧
      (isLossGK (P, s) → inLoss pMask = true) := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hPne : (halfSet P).Nonempty := ⟨p0, hp0⟩
  have hmin : (halfSet P).min' hPne = p0 :=
    le_antisymm (Finset.min'_le _ _ hp0) (Finset.le_min' _ _ _ fun x hx => (hpb x hx).1)
  have hmax : (halfSet P).max' hPne = p1 :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx => (hpb x hx).2) (Finset.le_max' _ _ hp1)
  by_cases hsym : ∀ k ≤ p1 - p0, (p0 + k ∈ halfSet P ↔ p1 - k ∈ halfSet P)
  · obtain ⟨h1, h2⟩ := sym_P_not_extra_not_loss ht hs_eq hPne (by simpa only [hmin, hmax] using hsym)
    obtain ⟨pMask, hEP⟩ := exists_exactP hPU
    exact ⟨pMask, hEP, fun h => absurd h h1, fun h => absurd h h2⟩
  · have hex : ∃ k : ℕ, k ≤ p1 - p0 ∧ ¬ (p0 + k ∈ halfSet P ↔ p1 - k ∈ halfSet P) := by
      by_contra hno; apply hsym; intro k hk; by_contra hbad; exact hno ⟨k, hk, hbad⟩
    set symK := Nat.find hex
    obtain ⟨hsymK_le, hmis⟩ := Nat.find_spec hex
    have hsym_init : ∀ j < symK, (p0 + j ∈ halfSet P ↔ p1 - j ∈ halfSet P) := fun j hj => by
      by_contra hbad; exact Nat.find_min hex hj ⟨by omega, hbad⟩
    have hsymK_pos : 1 ≤ symK := by
      by_contra h0; push Not at h0
      have hk0 : Nat.find hex = 0 := by omega
      rw [hk0] at hmis; apply hmis; simp [hp0, hp1]
    have h2k_lt : 2 * symK < p1 - p0 := by
      by_contra hge; push Not at hge
      by_cases heq : 2 * symK = p1 - p0
      · apply hmis; have : p0 + symK = p1 - symK := by omega
        rw [this]
      · have hk' : p1 - p0 - symK < symK := by omega
        have hi := hsym_init (p1 - p0 - symK) hk'
        have e1 : p0 + (p1 - p0 - symK) = p1 - symK := by omega
        have e2 : p1 - (p1 - p0 - symK) = p0 + symK := by omega
        rw [e1, e2] at hi
        exact hmis hi.symm
    have hp1_gt : ¬ (p1 ≤ p0 + 2) := by omega
    unfold checkKAll at hck; dsimp only at hck
    simp only [hp1_gt, ↓reduceIte] at hck
    cases hA : checkKDirList hs ((p0 : Int) + (p1 : Int) + hs) p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss false
        (bitsOfFast (Nat.land Pc0 (rangeMask (p0 + 1) ((p0 + p1 - 1) / 2)))) certs with
    | none => rw [hA] at hck; cases hck
    | some cs1 =>
      rw [hA] at hck; dsimp only at hck
      cases hB : checkKDirList hs ((p0 : Int) + (p1 : Int) + hs) p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss true
          (bitsOfFast (Nat.land Pc0 (rangeMask ((p0 + p1) / 2 + 1) (p1 - 1)))) cs1 with
      | none => rw [hB] at hck; cases hck
      | some cs2 =>
        rw [hB] at hck
        have hp1_120 : p1 ≤ 120 := halfSet_le_120 hPU hp1
        by_cases hL : p0 + symK ∈ halfSet P
        · have hR : p1 - symK ∉ halfSet P := fun hr => hmis ⟨fun _ => hr, fun _ => hL⟩
          set inBit := p0 + symK
          have hin_mem : inBit ∈ bitsOfFast (Nat.land Pc0 (rangeMask (p0 + 1) ((p0 + p1 - 1) / 2))) := by
            rw [mem_bitsOfFast_iff (land_le_maskAll_left hPc0_le)]
            refine ⟨by omega, ?_⟩
            rw [testBit_land, Bool.and_eq_true]
            refine ⟨(hP_sub inBit hL).2, ?_⟩
            rw [testBit_rangeMask_iff]; omega
          have hout : p0 + p1 - inBit = p1 - symK := by omega
          have hsym_eq : symK = inBit - p0 := by omega
          exact checkKDirList_sound ht hs_eq hPr0_le hPc0_le hPr0_sub hP_sub hp0 hp1 hpb
            hin_mem hL (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
            (hout ▸ hR) (by simpa only [Bool.false_eq_true, ↓reduceIte, ← hsym_eq] using hsym_init)
            hinv0_all hK0_imp hA
        · have hR : p1 - symK ∈ halfSet P := by
            by_contra hnr; exact hmis ⟨fun h => absurd h hL, fun h => absurd h hnr⟩
          set inBit := p1 - symK
          have hin_mem : inBit ∈ bitsOfFast (Nat.land Pc0 (rangeMask ((p0 + p1) / 2 + 1) (p1 - 1))) := by
            rw [mem_bitsOfFast_iff (land_le_maskAll_left hPc0_le)]
            refine ⟨by omega, ?_⟩
            rw [testBit_land, Bool.and_eq_true]
            refine ⟨(hP_sub inBit hR).2, ?_⟩
            rw [testBit_rangeMask_iff]; omega
          have hout : p0 + p1 - inBit = p0 + symK := by omega
          have hsym_eq : symK = p1 - inBit := by omega
          exact checkKDirList_sound ht hs_eq hPr0_le hPc0_le hPr0_sub hP_sub hp0 hp1 hpb
            hin_mem hR (by simp only [↓reduceIte]; omega)
            (hout ▸ hL) (by simpa only [↓reduceIte, ← hsym_eq] using hsym_init)
            hinv0_all hK0_imp hB

lemma checkHp0Cert_sound {P : Finset ℕ} {s hs : ℤ} {hp0 hp1 : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {rest : List Nat} {pCerts : List (List CertTree)}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hp0_mem : hp0 ∈ halfSet P) (hp1_mem : hp1 ∈ halfSet P)
    (hpb : ∀ x ∈ halfSet P, hp0 ≤ x ∧ x ≤ hp1)
    (hp1_in : hp1 ∈ rest)
    (hK0_imp : ∀ m, ExactP P m → inExtraK0 m = true → inExtra m = true ∧ ¬ isLossGK (P, s))
    (hck : checkHp0Cert hs (Nat.land maskU (shiftMask maskUA (-hs))) hp0
      inExtraK0 inExtra inLoss rest pCerts = true) :
    ∃ pMask : Nat, ExactP P pMask ∧
      (isExtraGK (P, s) → inExtra pMask = true) ∧
      (isLossGK (P, s) → inLoss pMask = true) := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨_, _, hPA, hQU, hDisjPQ, hDisjQA⟩ := Finset.mem_filter.mp ht
  set gxMask := Nat.land maskU (shiftMask maskUA (-hs))
  have hgx_le : gxMask ≤ maskAll := land_le_maskAll_left maskU_le
  have hP_in_gx : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit gxMask x = true := fun x hx => by
    have hx120 := halfSet_le_120 hPU hx
    have hxP : fromHalf x ∈ P := (mem_halfSet_iff hPU).mp hx
    obtain ⟨x', _, hxEq, hxU⟩ := mem_UGK_iff.mp (hPU hxP)
    have hxx : x' = x := fromHalf_injective hxEq.symm
    have hq : ((fromHalf x : ℤ) + s).toNat ∈ QGK P s := by
      rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hxP
    have hqUA : ((fromHalf x : ℤ) + s).toNat ∈ UGK ∧ ((fromHalf x : ℤ) + s).toNat ∉ AGK :=
      ⟨hQU hq, Finset.disjoint_left.mp hDisjQA hq⟩
    obtain ⟨j, hj120, hjEq, hjUA⟩ := mem_UGK_sdiff_AGK_iff.mp hqUA
    have hcast := toNat_add_s_eq (hPU hxP) hsI
    have hxj : (x : ℤ) = (j : ℤ) + (-hs) := by unfold fromHalf at hjEq hcast; omega
    refine ⟨hx120, ?_⟩
    rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff maskUA_le hx120]
    exact ⟨hxx ▸ hxU, j, hj120, hxj, hjUA⟩
  induction rest generalizing pCerts with
  | nil => cases hp1_in
  | cons q rs ih =>
    unfold checkHp0Cert at hck; dsimp only at hck
    rcases List.mem_cons.mp hp1_in with rfl | hmem_rs
    · -- Hit `q = hp1`!
      have hshift_false : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        have hp0P : fromHalf hp0 ∈ P := (mem_halfSet_iff hPU).mp hp0_mem
        have hp1P : fromHalf hp1 ∈ P := (mem_halfSet_iff hPU).mp hp1_mem
        constructor
        · intro heq
          have hq : ((fromHalf hp0 : ℤ) + s).toNat ∈ QGK P s := by
            rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hp0P
          have hcast := toNat_add_s_eq (hPU hp0P) hsI
          have hqeq : ((fromHalf hp0 : ℤ) + s).toNat = fromHalf hp1 := by unfold fromHalf at hcast ⊢; omega
          exact Finset.disjoint_left.mp hDisjPQ hp1P (hqeq ▸ hq)
        · intro heq
          have hq : ((fromHalf hp1 : ℤ) + s).toNat ∈ QGK P s := by
            rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hp1P
          have hcast := toNat_add_s_eq (hPU hp1P) hsI
          have hqeq : ((fromHalf hp1 : ℤ) + s).toNat = fromHalf hp0 := by unfold fromHalf at hcast ⊢; omega
          exact Finset.disjoint_left.mp hDisjPQ hp0P (hqeq ▸ hq)
      simp only [hshift_false, Bool.false_eq_true, ↓reduceIte] at hck
      set Pc0 := Nat.land gxMask (rangeMask hp0 hp1)
      have hPc0_le : Pc0 ≤ maskAll := land_le_maskAll_left hgx_le
      have hP_sub : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit Pc0 x = true := fun x hx => by
        obtain ⟨hx120, hxgx⟩ := hP_in_gx x hx
        have hb := hpb x hx
        refine ⟨hx120, ?_⟩
        rw [testBit_land, Bool.and_eq_true, testBit_rangeMask_iff]
        exact ⟨hxgx, hb⟩
      have hA_false : (Nat.land Pc0 maskA == 0) = false := by
        obtain ⟨a, ha⟩ := hPA
        obtain ⟨haP, haA⟩ := Finset.mem_inter.mp ha
        obtain ⟨xa, hxa120, hxaEq, hxaA⟩ := mem_AGK_inter_UGK_iff.mp ⟨haA, hPU haP⟩
        have hxaP : xa ∈ halfSet P := (mem_halfSet_iff hPU).mpr (hxaEq ▸ haP)
        cases h0 : (Nat.land Pc0 maskA == 0)
        · rfl
        · exfalso; exact (land_eq_zero_iff hPc0_le maskA_le).mp h0 xa hxa120 ⟨(hP_sub xa hxaP).2, hxaA⟩
      simp only [hA_false, Bool.false_eq_true, ↓reduceIte] at hck
      set Pr0 := Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)
      have hp0_120 : hp0 ≤ 120 := halfSet_le_120 hPU hp0_mem
      have hp1_120 : hp1 ≤ 120 := halfSet_le_120 hPU hp1_mem
      have hPr0_le : Pr0 ≤ maskAll := lor_le_maskAll (shiftLeft_one_le_maskAll hp0_120) (shiftLeft_one_le_maskAll hp1_120)
      have hPr0_sub : ∀ x ≤ 120, testBit Pr0 x = true → x ∈ halfSet P := fun x _ htb => by
        rw [testBit_lor, Bool.or_eq_true, testBit_shiftLeft_one_true, testBit_shiftLeft_one_true] at htb
        rcases htb with rfl | rfl
        · exact hp0_mem
        · exact hp1_mem
      set remInit := maskSub maskUA (Nat.lor Pr0 (shiftMask Pr0 hs))
      set rem0 := peelOutside ((hp0 : Int) + (hp1 : Int) + hs) 40 remInit
      have hinv0_all : ∀ (S : AddSubgroup ℝ) (w : ℕ → ℝ),
          (∀ hr : ℤ, halfH P s hs w hr ∈ S) → ClassInv P s S w rem0 0 [] := fun S w hH =>
        peelOutside_sound hH hp0_mem hp1_mem hpb (classInv_init ht hs_eq S w hPr0_le hPr0_sub)
      cases hr0 : (rem0 == 0)
      · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hck
        cases pCerts with
        | nil => cases hck
        | cons kc pRest =>
          rw [Bool.and_eq_true] at hck
          exact checkKAll_sound ht hs_eq hPr0_le hPc0_le hPr0_sub hP_sub hp0_mem hp1_mem hpb
            hinv0_all hK0_imp hck.1
      · have hr0_eq : rem0 = 0 := beq_iff_eq.mp hr0
        rw [hr0_eq] at hinv0_all
        obtain ⟨h1, h2⟩ := rem_zero_not_extra_not_loss ht hs_eq hinv0_all
        obtain ⟨pMask, hEP⟩ := exists_exactP hPU
        exact ⟨pMask, hEP, fun h => absurd h h1, fun h => absurd h h2⟩
    · -- Skip `q` and recurse into `rs`!
      split_ifs at hck
      · exact ih hmem_rs hck
      · exact ih hmem_rs hck
      · exact ih hmem_rs hck
      · cases pCerts with
        | nil => cases hck
        | cons kc pRest =>
          rw [Bool.and_eq_true] at hck
          exact ih hmem_rs hck.2

lemma checkForSCert_sound {P : Finset ℕ} {s hs : ℤ}
    {inExtraK0 inExtra inLoss : Nat → Bool} {sCerts : List (List (List CertTree))}
    (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (hK0_imp : ∀ m, ExactP P m → inExtraK0 m = true → inExtra m = true ∧ ¬ isLossGK (P, s))
    (hck : checkForSCert hs inExtraK0 inExtra inLoss sCerts = true) :
    ∃ pMask : Nat, ExactP P pMask ∧
      (isExtraGK (P, s) → inExtra pMask = true) ∧
      (isLossGK (P, s) → inLoss pMask = true) := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
  obtain ⟨_, _, hPA, hQU, _, hDisjQA⟩ := Finset.mem_filter.mp ht
  have hPne : (halfSet P).Nonempty := by
    obtain ⟨a, ha⟩ := hPA
    have haP := (Finset.mem_inter.mp ha).1
    obtain ⟨x, _, rfl, _⟩ := mem_UGK_iff.mp (hPU haP)
    exact ⟨x, (mem_halfSet_iff hPU).mpr haP⟩
  set hp0 := (halfSet P).min' hPne
  set hp1 := (halfSet P).max' hPne
  have hp0_mem : hp0 ∈ halfSet P := Finset.min'_mem _ _
  have hp1_mem : hp1 ∈ halfSet P := Finset.max'_mem _ _
  have hpb : ∀ x ∈ halfSet P, hp0 ≤ x ∧ x ≤ hp1 := fun x hx =>
    ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  by_cases heq01 : hp0 = hp1
  · -- Singleton `P`: trivially symmetric!
    have hsym : ∀ k ≤ hp1 - hp0, (hp0 + k ∈ halfSet P ↔ hp1 - k ∈ halfSet P) := fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; simp [hp0_mem, hp1_mem]
    obtain ⟨h1, h2⟩ := sym_P_not_extra_not_loss ht hs_eq hPne hsym
    obtain ⟨pMask, hEP⟩ := exists_exactP hPU
    exact ⟨pMask, hEP, fun h => absurd h h1, fun h => absurd h h2⟩
  · have hlt01 : hp0 < hp1 := lt_of_le_of_ne (hpb hp1 hp1_mem).1 heq01
    set gxMask := Nat.land maskU (shiftMask maskUA (-hs))
    have hgx_le : gxMask ≤ maskAll := land_le_maskAll_left maskU_le
    have hP_in_gx : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit gxMask x = true := fun x hx => by
      have hx120 := halfSet_le_120 hPU hx
      have hxP : fromHalf x ∈ P := (mem_halfSet_iff hPU).mp hx
      obtain ⟨x', _, hxEq, hxU⟩ := mem_UGK_iff.mp (hPU hxP)
      have hxx : x' = x := fromHalf_injective hxEq.symm
      have hq : ((fromHalf x : ℤ) + s).toNat ∈ QGK P s := by
        rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hxP
      have hqUA : ((fromHalf x : ℤ) + s).toNat ∈ UGK ∧ ((fromHalf x : ℤ) + s).toNat ∉ AGK :=
        ⟨hQU hq, Finset.disjoint_left.mp hDisjQA hq⟩
      obtain ⟨j, hj120, hjEq, hjUA⟩ := mem_UGK_sdiff_AGK_iff.mp hqUA
      have hcast := toNat_add_s_eq (hPU hxP) hsI
      have hxj : (x : ℤ) = (j : ℤ) + (-hs) := by unfold fromHalf at hjEq hcast; omega
      refine ⟨hx120, ?_⟩
      rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff maskUA_le hx120]
      exact ⟨hxx ▸ hxU, j, hj120, hxj, hjUA⟩
    have hA_false : (Nat.land gxMask maskA == 0) = false := by
      obtain ⟨a, ha⟩ := hPA
      obtain ⟨haP, haA⟩ := Finset.mem_inter.mp ha
      obtain ⟨xa, hxa120, hxaEq, hxaA⟩ := mem_AGK_inter_UGK_iff.mp ⟨haA, hPU haP⟩
      have hxaP : xa ∈ halfSet P := (mem_halfSet_iff hPU).mpr (hxaEq ▸ haP)
      cases h0 : (Nat.land gxMask maskA == 0)
      · rfl
      · exfalso; exact (land_eq_zero_iff hgx_le maskA_le).mp h0 xa hxa120 ⟨(hP_in_gx xa hxaP).2, hxaA⟩
    unfold checkForSCert at hck; dsimp only at hck
    change (if (Nat.land gxMask maskA == 0) = true then true else _) = true at hck
    simp only [hA_false, Bool.false_eq_true, ↓reduceIte] at hck
    have h0_mem : hp0 ∈ bitsOfFast gxMask :=
      (mem_bitsOfFast_iff hgx_le).mpr (hP_in_gx hp0 hp0_mem)
    have h1_mem : hp1 ∈ bitsOfFast gxMask :=
      (mem_bitsOfFast_iff hgx_le).mpr (hP_in_gx hp1 hp1_mem)
    have hsorted : (bitsOfFast gxMask).Pairwise (· < ·) := by
      have htree : ∀ (d m lo : Nat), m < 2 ^ (2 ^ d) → (bitsOfTree d m lo).Pairwise (· < ·) := by
        intro d; induction d with
        | zero => intro m lo _; unfold bitsOfTree; split_ifs <;> simp
        | succ d ih =>
          intro m lo hm
          unfold bitsOfTree
          by_cases hm0 : m = 0
          · subst hm0; simp
          · simp only [beq_iff_eq, hm0, ↓reduceIte]
            have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
            have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
            have hpow2 : 2 ^ (2 ^ (d + 1)) = 2 ^ (2 ^ d) * 2 ^ (2 ^ d) := by rw [hpow, pow_add]
            set mLo := Nat.land m (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 d)) 1)
            set mHi := Nat.shiftRight m (Nat.shiftLeft 1 d)
            have hmLo_lt : mLo < 2 ^ (2 ^ d) := by
              have : mLo = m % 2 ^ (2 ^ d) := by
                change m &&& ((1 <<< (Nat.shiftLeft 1 d)) - 1) = m % 2 ^ (2 ^ d)
                rw [hhalf, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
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
              have ha' := (mem_bitsOfTree_iff hmLo_lt).mp ha
              have hb' := (mem_bitsOfTree_iff hmHi_lt).mp hb
              rw [hhalf] at hb'; omega
      unfold bitsOfFast
      exact htree 7 gxMask 0 (lt_of_le_of_lt hgx_le (by unfold maskAll; norm_num))
    -- Walk `checkForSCertLoop` down `bitsOfFast gxMask` until hitting `hp0` (with `hp1` in tail!)
    have hloop : ∀ (xs : List Nat) (sc : List (List (List CertTree))),
        xs.Pairwise (· < ·) → hp0 ∈ xs → hp1 ∈ xs →
        checkForSCertLoop hs gxMask inExtraK0 inExtra inLoss xs sc = true →
        ∃ pMask : Nat, ExactP P pMask ∧
          (isExtraGK (P, s) → inExtra pMask = true) ∧
          (isLossGK (P, s) → inLoss pMask = true) := by
      intro xs; induction xs with
      | nil => intro _ _ h0; cases h0
      | cons b rs ih =>
        intro sc hpw h0m h1m hck_sc
        rw [List.pairwise_cons] at hpw
        unfold checkForSCertLoop at hck_sc
        cases sc with
        | nil => cases hck_sc
        | cons c0 cRest =>
          rw [Bool.and_eq_true] at hck_sc
          rcases List.mem_cons.mp h0m with rfl | h0r
          · have h1r : hp1 ∈ rs := (List.mem_cons.mp h1m).resolve_left (ne_of_gt hlt01)
            exact checkHp0Cert_sound ht hs_eq hp0_mem hp1_mem hpb h1r hK0_imp hck_sc.1
          · have h1r : hp1 ∈ rs := by
              rcases List.mem_cons.mp h1m with rfl | hr
              · exfalso; have := hpw.1 hp0 h0r; omega
              · exact hr
            exact ih cRest hpw.2 h0r h1r hck_sc.2
    exact hloop (bitsOfFast gxMask) sCerts hsorted h0_mem h1_mem hck

/-! ## Section 4: List Uniqueness & Final Main Assembly (`gk04_main_from_certs`) -/

private lemma pairwise_lt_int_of_strict : ∀ l : List Int,
    listStrictInt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rs, h => by
    unfold listStrictInt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_int_of_strict (b :: rs) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun c hc => ?_, List.Pairwise.cons ih.1 ih.2⟩
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 (ih.1 c hcr)

private lemma pairwise_lt_nat_of_strict : ∀ l : List Nat,
    listStrictNat l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rs, h => by
    unfold listStrictNat at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_nat_of_strict (b :: rs) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun c hc => ?_, List.Pairwise.cons ih.1 ih.2⟩
    rcases List.mem_cons.mp hc with rfl | hcr
    · exact h.1
    · exact lt_trans h.1 (ih.1 c hcr)

private lemma nodup_flatMap_pairs {hsL : List Int} {f : Int → List Nat}
    (hhs : hsL.Nodup) (hf : ∀ hs ∈ hsL, (f hs).Nodup) :
    (hsL.flatMap fun hs => (f hs).map fun m => (hs, m)).Nodup := by
  induction hsL with
  | nil => simp
  | cons a rs ih =>
    rw [List.nodup_cons] at hhs
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨(hf a List.mem_cons_self).map (fun _ _ h => (Prod.mk.inj h).2),
      ih hhs.2 (fun hs h => hf hs (List.mem_cons_of_mem _ h)), ?_⟩
    intro p hp1 q hp2 hpq
    subst hpq
    obtain ⟨m1, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨b, hb, hm2⟩ := List.mem_flatMap.mp hp2
    obtain ⟨m2, _, hEq⟩ := List.mem_map.mp hm2
    exact hhs.1 ((Prod.mk.inj hEq).1 ▸ hb)

private def decodePair (p : Int × Nat) : Finset ℕ × ℤ :=
  (finsetOfMask p.2, 2 * p.1)

private lemma decodePair_injOn {p1 p2 : Int × Nat}
    (h1 : p1.2 ≤ maskAll) (h2 : p2.2 ≤ maskAll)
    (heq : decodePair p1 = decodePair p2) : p1 = p2 := by
  unfold decodePair at heq
  obtain ⟨hP, hs⟩ := Prod.mk.inj heq
  have hs_eq : p1.1 = p2.1 := by omega
  have hm_eq : p1.2 = p2.2 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [← testBit_eq_nat, ← testBit_eq_nat]
    by_cases hk : k ≤ 120
    · cases hb1 : testBit p1.2 k <;> cases hb2 : testBit p2.2 k
      · rfl
      · exfalso
        have hmem : fromHalf k ∈ finsetOfMask p2.2 := (mem_finsetOfMask_iff h2).mpr ⟨k, hk, hb2, rfl⟩
        rw [← hP, mem_finsetOfMask_iff h1] at hmem
        obtain ⟨k', _, htk', hkEq⟩ := hmem
        rw [fromHalf_injective hkEq, hb1] at htk'; cases htk'
      · exfalso
        have hmem : fromHalf k ∈ finsetOfMask p1.2 := (mem_finsetOfMask_iff h1).mpr ⟨k, hk, hb1, rfl⟩
        rw [hP, mem_finsetOfMask_iff h2] at hmem
        obtain ⟨k', _, htk', hkEq⟩ := hmem
        rw [fromHalf_injective hkEq, hb2] at htk'; cases htk'
      · rfl
    · have hlt : ∀ m ≤ maskAll, testBit m k = false := fun m hm => by
        cases h : testBit m k
        · rfl
        · exfalso
          have h1' : 2 ^ k ≤ m := Nat.ge_two_pow_of_testBit (by rwa [← testBit_eq_nat])
          have h2' : 2 ^ k < 2 ^ 121 := lt_of_le_of_lt (le_trans h1' hm) (by unfold maskAll; norm_num)
          have h3' : k < 121 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2'
          omega
      rw [hlt p1.2 h1, hlt p2.2 h2]
  exact Prod.ext hs_eq hm_eq

private lemma target_decode_eq :
    decodePair (57, 0x1000000060004000) = (({291, 321, 323, 383} : Finset ℕ), (114 : ℤ)) := by
  unfold decodePair finsetOfMask
  have hbits : bitsOfFast 0x1000000060004000 = [14, 29, 30, 60] := by rfl
  rw [hbits]
  ext x <;> simp [fromHalf]

theorem gk04_main_from_certs
    (hExK0 : ∀ hs ∈ allHsList, ∀ m ∈ extraK0ByS hs,
      ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ c.fBits = [] ∧ checkExtraCert c = true)
    (hExKp : ∀ hs ∈ allHsList, ∀ m ∈ extraKposByS hs,
      ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ checkExtraCert c = true)
    (hLo : ∀ hs ∈ allHsList, ∀ m ∈ lossByS hs,
      ∃ c : LossCert, c.hs = hs ∧ c.pMask = m ∧ checkLossCert c = true)
    (hTrees : ∀ hs : Int, -127 ≤ hs → hs ≤ 127 → hs ≠ 0 →
      (hs ∈ allHsList ∧ ∃ sCerts,
        checkForSCert hs (inExtraK0 hs) (inExtra hs) (inLoss hs) sCerts = true) ∨
      (Nat.land (Nat.land maskU (shiftMask maskUA (-hs))) maskA == 0) = true) :
    extraGK.card = 1393 ∧ lossGK.card = 122 ∧
      extraGK ∩ lossGK = {(({291, 321, 323, 383} : Finset ℕ), (114 : ℤ))} := by
  have hEx_mem : ∀ hs ∈ allHsList, ∀ m ∈ extraByS hs, m ≤ maskAll ∧ decodePair (hs, m) ∈ extraGK := by
    intro hs hhs m hm
    unfold extraByS at hm; rw [List.mem_append] at hm
    rcases hm with h0 | hp
    · obtain ⟨c, rfl, rfl, _, hck⟩ := hExK0 hs hhs m h0
      have hres := checkExtraCert_sound hck
      exact ⟨hres.1, hres.2.1⟩
    · obtain ⟨c, rfl, rfl, hck⟩ := hExKp hs hhs m hp
      have hres := checkExtraCert_sound hck
      exact ⟨hres.1, hres.2.1⟩
  have hLo_mem : ∀ hs ∈ allHsList, ∀ m ∈ lossByS hs, m ≤ maskAll ∧ decodePair (hs, m) ∈ lossGK := by
    intro hs hhs m hm
    obtain ⟨c, rfl, rfl, hck⟩ := hLo hs hhs m hm
    exact checkLossCert_sound hck
  have hK0_imp : ∀ hs ∈ allHsList, ∀ (P : Finset ℕ) (m : Nat),
      ExactP P m → inExtraK0 hs m = true → inExtra hs m = true ∧ ¬ isLossGK (P, 2 * hs) := by
    intro hs hhs P m hEP h0
    unfold inExtraK0 at h0
    have hm0 : m ∈ extraK0ByS hs := List.contains_iff_mem.mp h0
    obtain ⟨c, rfl, rfl, hf0, hck⟩ := hExK0 hs hhs m hm0
    have hPeq : P = finsetOfMask c.pMask := exactP_eq_finsetOfMask hEP.sub_U hEP
    refine ⟨?_, ?_⟩
    · unfold inExtra extraByS; exact List.contains_iff_mem.mpr (List.mem_append_left _ hm0)
    · rw [hPeq]; exact (checkExtraCert_sound hck).2.2 hf0
  -- Exhaustiveness: every `(P, s) ∈ TGK` with `isExtraGK` (resp. `isLossGK`) is in `extraTargets` (resp. `lossTargets`)!
  have hEx_cover : ∀ t ∈ TGK,
      ∃ hs ∈ allHsList, ∃ m, m ≤ maskAll ∧ decodePair (hs, m) = t ∧
        (isExtraGK t → m ∈ extraByS hs) ∧ (isLossGK t → m ∈ lossByS hs) := by
    rintro ⟨P, s⟩ ht
    have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
    obtain ⟨_, _, hPA, hQU, _, hDisjQA⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs, hs_eq, hlo, hhi, hne⟩ := s_even_of_mem_TGK ht
    rcases hTrees hs (by omega) (by omega) hne with ⟨hhs, sCerts, hck⟩ | hEmpty
    · obtain ⟨pMask, hEP, hEx, hLo'⟩ := checkForSCert_sound ht hs_eq (hs_eq ▸ hK0_imp hs hhs P) hck
      refine ⟨hs, hhs, pMask, hEP.le_all, ?_, ?_, ?_⟩
      · unfold decodePair; exact Prod.ext (exactP_eq_finsetOfMask hPU hEP).symm hs_eq.symm
      · intro h; exact List.contains_iff_mem.mp (hEx h)
      · intro h; exact List.contains_iff_mem.mp (hLo' h)
    · exfalso
      obtain ⟨a, ha⟩ := hPA
      obtain ⟨haP, haA⟩ := Finset.mem_inter.mp ha
      obtain ⟨xa, hxa120, hxaEq, hxaA⟩ := mem_AGK_inter_UGK_iff.mp ⟨haA, hPU haP⟩
      have hq : ((fromHalf xa : ℤ) + s).toNat ∈ QGK P s := by
        rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ (hxaEq ▸ haP)
      obtain ⟨j, hj120, hjEq, hjUA⟩ := mem_UGK_sdiff_AGK_iff.mp ⟨hQU hq, Finset.disjoint_left.mp hDisjQA hq⟩
      have hcast := toNat_add_s_eq (hPU (hxaEq ▸ haP)) hsI
      have hxj : (xa : ℤ) = (j : ℤ) + (-hs) := by unfold fromHalf at hjEq hcast; omega
      have hxaU : testBit maskU xa = true := by
        obtain ⟨x', _, hxEq, hxU⟩ := mem_UGK_iff.mp (hPU (hxaEq ▸ haP))
        rwa [fromHalf_injective hxEq.symm] at hxU
      have hgx : testBit (Nat.land maskU (shiftMask maskUA (-hs))) xa = true := by
        rw [testBit_land, Bool.and_eq_true, testBit_shiftMask_iff maskUA_le hxa120]
        exact ⟨hxaU, j, hj120, hxj, hjUA⟩
      exact (land_eq_zero_iff (land_le_maskAll_left maskU_le) maskA_le).mp hEmpty xa hxa120 ⟨hgx, hxaA⟩
  -- Set equalities `extraGK = (extraTargets.map decodePair).toFinset` & `lossGK = (lossTargets.map decodePair).toFinset`!
  have hEx_set : extraGK = (extraTargets.map decodePair).toFinset := by
    ext t
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · intro ht
      obtain ⟨hT, hEx⟩ := Finset.mem_filter.mp ht
      obtain ⟨hs, hhs, m, _, hdec, hExM, _⟩ := hEx_cover t hT
      exact ⟨(hs, m), List.mem_flatMap.mpr ⟨hs, hhs, List.mem_map.mpr ⟨m, hExM hEx, rfl⟩⟩, hdec⟩
    · rintro ⟨⟨hs, m⟩, hmem, rfl⟩
      obtain ⟨hs', hhs', hm'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨m', hm'', hEq⟩ := List.mem_map.mp hm'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact (hEx_mem hs' hhs' m' hm'').2
  have hLo_set : lossGK = (lossTargets.map decodePair).toFinset := by
    ext t
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · intro ht
      obtain ⟨hT, hLo'⟩ := Finset.mem_filter.mp ht
      obtain ⟨hs, hhs, m, _, hdec, _, hLoM⟩ := hEx_cover t hT
      exact ⟨(hs, m), List.mem_flatMap.mpr ⟨hs, hhs, List.mem_map.mpr ⟨m, hLoM hLo', rfl⟩⟩, hdec⟩
    · rintro ⟨⟨hs, m⟩, hmem, rfl⟩
      obtain ⟨hs', hhs', hm'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨m', hm'', hEq⟩ := List.mem_map.mp hm'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact (hLo_mem hs' hhs' m' hm'').2
  -- Nodup of `extraTargets.map decodePair` & `lossTargets.map decodePair`!
  have hhs_nd : allHsList.Nodup := (pairwise_lt_int_of_strict allHsList allHsList_strict).imp ne_of_lt
  have hEx_nd : extraTargets.Nodup := by
    refine nodup_flatMap_pairs hhs_nd fun hs hhs => ?_
    have hall := List.all_eq_true.mp allExtraNodup_ok hs hhs
    unfold hsExtraNodup at hall; simp only [Bool.and_eq_true] at hall
    unfold extraByS; rw [List.nodup_append]
    refine ⟨(pairwise_lt_nat_of_strict _ hall.1.1).imp ne_of_lt,
      (pairwise_lt_nat_of_strict _ hall.1.2).imp ne_of_lt, fun m hm0 m2 hmp heq => ?_⟩
    subst heq
    have hnot := List.all_eq_true.mp hall.2 m hm0
    simp at hnot
    exact hnot hmp
  have hLo_nd : lossTargets.Nodup := by
    refine nodup_flatMap_pairs hhs_nd fun hs hhs => ?_
    have hall := List.all_eq_true.mp allLossNodup_ok hs hhs
    exact (pairwise_lt_nat_of_strict _ hall).imp ne_of_lt
  have hEx_map_nd : (extraTargets.map decodePair).Nodup := by
    rw [List.nodup_map_iff_inj_on hEx_nd]
    intro p1 hp1 p2 hp2 heq
    obtain ⟨hs1, hhs1, hm1⟩ := List.mem_flatMap.mp hp1
    obtain ⟨m1, hm1', h1⟩ := List.mem_map.mp hm1
    obtain ⟨hs2, hhs2, hm2⟩ := List.mem_flatMap.mp hp2
    obtain ⟨m2, hm2', h2⟩ := List.mem_map.mp hm2
    have hle1 : p1.2 ≤ maskAll := (Prod.mk.inj h1).2 ▸ (hEx_mem hs1 hhs1 m1 hm1').1
    have hle2 : p2.2 ≤ maskAll := (Prod.mk.inj h2).2 ▸ (hEx_mem hs2 hhs2 m2 hm2').1
    exact decodePair_injOn hle1 hle2 heq
  have hLo_map_nd : (lossTargets.map decodePair).Nodup := by
    rw [List.nodup_map_iff_inj_on hLo_nd]
    intro p1 hp1 p2 hp2 heq
    obtain ⟨hs1, hhs1, hm1⟩ := List.mem_flatMap.mp hp1
    obtain ⟨m1, hm1', h1⟩ := List.mem_map.mp hm1
    obtain ⟨hs2, hhs2, hm2⟩ := List.mem_flatMap.mp hp2
    obtain ⟨m2, hm2', h2⟩ := List.mem_map.mp hm2
    have hle1 : p1.2 ≤ maskAll := (Prod.mk.inj h1).2 ▸ (hLo_mem hs1 hhs1 m1 hm1').1
    have hle2 : p2.2 ≤ maskAll := (Prod.mk.inj h2).2 ▸ (hLo_mem hs2 hhs2 m2 hm2').1
    exact decodePair_injOn hle1 hle2 heq
  have hEx_card : extraGK.card = 1393 := by
    rw [hEx_set, List.toFinset_card_of_nodup hEx_map_nd, List.length_map, extraTargets_length]
  have hLo_card : lossGK.card = 122 := by
    rw [hLo_set, List.toFinset_card_of_nodup hLo_map_nd, List.length_map, lossTargets_length]
  have hInter : extraGK ∩ lossGK = {(({291, 321, 323, 383} : Finset ℕ), (114 : ℤ))} := by
    ext t
    rw [Finset.mem_inter, Finset.mem_singleton, ← target_decode_eq, hEx_set, hLo_set]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨p1, hp1, rfl⟩, ⟨p2, hp2, hdec⟩⟩
      obtain ⟨hs1, hhs1, hm1⟩ := List.mem_flatMap.mp hp1
      obtain ⟨m1, hm1', h1⟩ := List.mem_map.mp hm1
      obtain ⟨hs2, hhs2, hm2⟩ := List.mem_flatMap.mp hp2
      obtain ⟨m2, hm2', h2⟩ := List.mem_map.mp hm2
      have hle1 : p1.2 ≤ maskAll := (Prod.mk.inj h1).2 ▸ (hEx_mem hs1 hhs1 m1 hm1').1
      have hle2 : p2.2 ≤ maskAll := (Prod.mk.inj h2).2 ▸ (hLo_mem hs2 hhs2 m2 hm2').1
      have hp12 : p1 = p2 := decodePair_injOn hle1 hle2 hdec.symm
      subst hp12
      rcases p1 with ⟨hsP, mP⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      have hmemI : (hs2, m2) ∈ allHsList.flatMap fun hs => ((extraByS hs).filter (inLoss hs)).map fun m => (hs, m) :=
        List.mem_flatMap.mpr ⟨hs2, hhs1, List.mem_map.mpr ⟨m2, List.mem_filter.mpr ⟨hm1', List.contains_iff_mem.mpr hm2'⟩, rfl⟩⟩
      rw [extra_inter_loss_hs, List.mem_singleton] at hmemI
      rw [hmemI]
    · rintro rfl
      have hmemI : ((57 : Int), (0x1000000060004000 : Nat)) ∈
          allHsList.flatMap fun hs => ((extraByS hs).filter (inLoss hs)).map fun m => (hs, m) := by
        rw [extra_inter_loss_hs]; exact List.mem_singleton.mpr rfl
      obtain ⟨hs', hhs', hm⟩ := List.mem_flatMap.mp hmemI
      obtain ⟨m', hmf, hEq⟩ := List.mem_map.mp hm
      obtain ⟨hhsEq, hmEq⟩ := Prod.mk.inj hEq
      obtain ⟨hmEx, hmLo⟩ := List.mem_filter.mp hmf
      exact ⟨⟨(hs', m'), List.mem_flatMap.mpr ⟨hs', hhs', List.mem_map.mpr ⟨m', hmEx, rfl⟩⟩, by rw [hhsEq, hmEq]⟩,
             ⟨(hs', m'), List.mem_flatMap.mpr ⟨hs', hhs', List.mem_map.mpr ⟨m', List.contains_iff_mem.mp hmLo, rfl⟩⟩, by rw [hhsEq, hmEq]⟩⟩
  exact ⟨hEx_card, hLo_card, hInter⟩

lemma gk04_official_of_gk
    (h : extraGK.card = 1393 ∧ lossGK.card = 122 ∧
      extraGK ∩ lossGK = {(({291, 321, 323, 383} : Finset ℕ), (114 : ℤ))}) :
    (open scoped Classical in
let n : ℕ := 1024
let I : Finset ℕ := Finset.Ico 256 512
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => 13 < (n-x).minFac
let T := (U.powerset ×ˢ (Finset.Icc (-255:ℤ) 255)).filter fun t =>
  let P := t.1
  let s := t.2
  let Q := P.image fun x => ((x:ℤ)+s).toNat
  s ≠ 0 ∧ (P ∩ A).Nonempty ∧ Q ⊆ U ∧ Disjoint P Q ∧ Disjoint Q A
let extra := T.filter fun t =>
  let P := t.1
  let s := t.2
  let Q := P.image fun x => ((x:ℤ)+s).toNat
  let E := U \ (A ∪ P ∪ Q)
  let M := fun (d x : ℕ) =>
     ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
     ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
  let J := Finset.Icc 1 n
  let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
  let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
    (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
    ∀ x ∈ E, w x = 0
  let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
    (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
    ∀ x ∈ E, Z (w x)
  ∃ F ⊆ E, recover F ∧ (∀ G ⊆ E, G.card ≤ F.card → ¬ saturate G)
let bad : Finset ℕ × ℤ → Prop := fun t =>
  let P := t.1
  let s := t.2
  let Q := P.image fun x => ((x:ℤ)+s).toNat
  let E := U \ (A ∪ P ∪ Q)
  let M := fun (d x : ℕ) =>
     ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
     ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
  let J := Finset.Icc 1 n
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  ∃ w, valid w ∧ ∀ v, valid v → (∀ x ∈ E, v x = 0 ∨ v x = 1) →
      (∑ x ∈ E ∩ B, v x) < ∑ x ∈ E ∩ B, w x
let loss := @Finset.filter _ bad (fun t => Classical.propDecidable (bad t)) T
extra.card = 1393 ∧ loss.card = 122 ∧
  extra ∩ loss = {(({291,321,323,383} : Finset ℕ), (114:ℤ))}) := by
  extract_lets n I A B U T J Z extra bad loss
  have hA : A = AGK := by ext x; simp only [A, I, AGK, IGK, Finset.mem_filter]
  have hB : B = BGK := by ext x; dsimp only [B, I, n]; unfold BGK IGK nGK; rw [Finset.mem_filter]
  have hU : U = UGK := by ext x; dsimp only [U, I, n]; unfold UGK IGK nGK; rw [Finset.mem_filter]
  have hT : T = TGK := by ext t; dsimp only [T]; unfold TGK QGK; rw [hU, hA, Finset.mem_filter]
  have hEx : extra = extraGK := by
    ext t
    simp only [extra, extraGK, hT, Finset.mem_filter, isExtraGK, recoverGK, saturateGK, Z, ZReal,
      EGK, MGK, J, JGK, QGK, hU, hA, n, nGK]
  have hLo : loss = lossGK := by
    ext t
    simp only [loss, lossGK, hT, Finset.mem_filter, bad, isLossGK, validGK,
      EGK, MGK, J, JGK, QGK, hU, hA, hB, n, nGK]
  rw [hEx, hLo]
  exact h

end

end Gk04
