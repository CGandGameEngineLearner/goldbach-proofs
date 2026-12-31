import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.BitmaskLemmas
import Conjectures.TriangleLogSaving.Gk04.Algebra

/-!
# Soundness Core for GK04 (`N = 1024`)

Proves the unifying `ClassInv (S : AddSubgroup ℝ)` invariant and soundness of:
- `applyEq`, `killBitClass`, `killMaskClasses`
- `syncSymK`, `cleanBox`
- `peelOutside`, `applySymInit`, `applyAsymStep`, `dominoCascade`
- `stepBoxHr`, `runHrStream`, `runExactHrOps`
- `allIntRangeTree`, `checkBoxK1`
-/

namespace Gk04

open Classical

noncomputable section

/-! ## Section 1: Range Sum & Popcount Bridge -/

lemma popcnt121_eq_card_range {m : Nat} (hm : m ≤ maskAll) :
    popcnt121 m = ((Finset.range 121).filter fun x => testBit m x = true).card := by
  rw [popcnt121_eq_length_bitsOfFast]
  have hnodup := nodup_bitsOfFast hm
  have hset : (bitsOfFast m).toFinset = (Finset.range 121).filter (fun x => testBit m x = true) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, mem_bitsOfFast_iff hm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  rw [← hset, List.toFinset_card_of_nodup hnodup]

/-- Sum of `hwFn P s w x` over set bits of `m` in `0..120`. -/
def sumMask (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (m : Nat) : ℝ :=
  ∑ x ∈ Finset.range 121, if testBit m x = true then hwFn P s w (x : ℤ) else 0

lemma sumMask_zero (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) : sumMask P s w 0 = 0 := by
  unfold sumMask
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [testBit_eq_nat]

lemma sumMask_shiftLeft_one (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) {q : Nat} (hq : q ≤ 120) :
    sumMask P s w (Nat.shiftLeft 1 q) = hwFn P s w (q : ℤ) := by
  unfold sumMask
  rw [Finset.sum_eq_single q]
  · rw [testBit_shiftLeft_one_true.mpr rfl]; simp
  · intro x _ hxq
    have hf : testBit (Nat.shiftLeft 1 q) x = false := by
      rw [testBit_shiftLeft_one]; exact beq_false_of_ne (Ne.symm hxq)
    rw [hf]; simp
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma sumMask_lor_of_disj (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) {a b : Nat}
    (ha : a ≤ maskAll) (hb : b ≤ maskAll) (hdisj : Nat.land a b = 0) :
    sumMask P s w (Nat.lor a b) = sumMask P s w a + sumMask P s w b := by
  unfold sumMask
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
  have hno := (land_eq_zero_iff ha hb).mp (beq_iff_eq.mpr hdisj) x hx'
  rw [testBit_lor]
  cases ha' : testBit a x <;> cases hb' : testBit b x <;> simp_all

lemma sumMask_split (P : Finset ℕ) (s : ℤ) (w : ℕ → ℝ) (a b : Nat) :
    sumMask P s w a = sumMask P s w (Nat.land a b) + sumMask P s w (maskSub a b) := by
  unfold sumMask
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
  rw [testBit_land, testBit_maskSub hx']
  cases testBit a x <;> cases testBit b x <;> simp

lemma sumMask_mem_subgrp_of_sub {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {m : Nat} (h : ∀ x ≤ 120, testBit m x = true → hwFn P s w (x : ℤ) ∈ S) :
    sumMask P s w m ∈ S := by
  unfold sumMask
  refine S.sum_mem fun x hx => ?_
  have hx' : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
  split_ifs with hb
  · exact h x hx' hb
  · exact S.zero_mem

lemma sumMask_const_sub_mem {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {m : Nat} (hm : m ≤ maskAll) {t : ℝ}
    (h : ∀ x ≤ 120, testBit m x = true → hwFn P s w (x : ℤ) - t ∈ S) :
    sumMask P s w m - (popcnt121 m : ℝ) * t ∈ S := by
  rw [popcnt121_eq_card_range hm, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  unfold sumMask
  rw [← Finset.sum_sub_distrib]
  refine S.sum_mem fun x hx => ?_
  have hx' : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
  split_ifs with hb
  · simpa using h x hx' hb
  · simp [S.zero_mem]

lemma sumMask_const_add_mem {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {m : Nat} (hm : m ≤ maskAll) {t : ℝ}
    (h : ∀ x ≤ 120, testBit m x = true → hwFn P s w (x : ℤ) + t ∈ S) :
    sumMask P s w m + (popcnt121 m : ℝ) * t ∈ S := by
  rw [popcnt121_eq_card_range hm, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  unfold sumMask
  rw [← Finset.sum_add_distrib]
  refine S.sum_mem fun x hx => ?_
  have hx' : x ≤ 120 := by have := Finset.mem_range.mp hx; omega
  split_ifs with hb
  · simpa using h x hx' hb
  · simp [S.zero_mem]

lemma allIntRangeTree_eq_true {f : Int → Bool} {d : Nat} {lo : Int} {cnt : Nat}
    (h : allIntRangeTree f d lo cnt = true) :
    ∀ i : Nat, i < cnt → i < 2 ^ d → f (lo + (i : Int)) = true := by
  induction d generalizing lo cnt with
  | zero =>
    intro i hi hlt
    have hi0 : i = 0 := by omega
    subst hi0
    unfold allIntRangeTree at h
    have hcne : (cnt == 0) = false := by simp; omega
    simp only [hcne, Bool.false_eq_true, ↓reduceIte] at h
    simpa using h
  | succ d ih =>
    unfold allIntRangeTree at h
    dsimp only at h
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by
      change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
    rw [hhalf] at h
    intro i hi hlt
    have hcne : (cnt == 0) = false := by simp; omega
    simp only [hcne, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hle
    · exact ih h i hi (by omega)
    · rw [Bool.and_eq_true] at h
      by_cases hilt : i < 2 ^ d
      · exact ih h.1 i hilt hilt
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        have h2 := ih h.2 (i - 2 ^ d) (by omega) (by omega)
        have heq : lo + ((2 ^ d : Nat) : Int) + ((i - 2 ^ d : Nat) : Int) = lo + (i : Int) := by omega
        rwa [heq] at h2

/-! ## Section 2: `ClassInv` & Soundness of `applyEq`, `killBitClass`, `killMaskClasses` -/

/-- Unified signed-class invariant for `(rem, mergedM, classes)` modulo `S : AddSubgroup ℝ`. -/
structure ClassInv (P : Finset ℕ) (s : ℤ) (S : AddSubgroup ℝ) (w : ℕ → ℝ)
    (rem mergedM : Nat) (classes : List (Nat × Nat)) : Prop where
  rem_le : rem ≤ maskAll
  rem_sub_UA : ∀ x ≤ 120, testBit rem x = true → testBit maskUA x = true
  merged_le : mergedM ≤ maskAll
  merged_sub : ∀ x ≤ 120, testBit mergedM x = true → testBit rem x = true
  outside_mem : ∀ x ≤ 120, testBit rem x = false → hwFn P s w (x : ℤ) ∈ S
  cls_valid : ∀ c ∈ classes,
    c.1 ≤ maskAll ∧ c.2 ≤ maskAll ∧
    Nat.land c.1 c.2 = 0 ∧
    (∀ x ≤ 120, testBit (Nat.lor c.1 c.2) x = true → testBit mergedM x = true) ∧
    (∃ t : ℝ,
      (∀ x ≤ 120, testBit c.1 x = true → hwFn P s w (x : ℤ) - t ∈ S) ∧
      (∀ x ≤ 120, testBit c.2 x = true → hwFn P s w (x : ℤ) + t ∈ S))
  cls_disj : classes.Pairwise fun c1 c2 =>
    Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0
  cls_cover : ∀ x ≤ 120, testBit mergedM x = true →
    ∃ c ∈ classes, testBit (Nat.lor c.1 c.2) x = true

/-- Box invariant linking `(Pr, Pc, p0, p1, symK)` to a concrete `P`. -/
structure BoxInv (P : Finset ℕ) (p0 p1 symK Pr Pc : Nat) : Prop where
  Pr_le : Pr ≤ maskAll
  Pc_le : Pc ≤ maskAll
  Pr_sub : ∀ x ≤ 120, testBit Pr x = true → x ∈ halfSet P
  P_sub : ∀ x ∈ halfSet P, x ≤ 120 ∧ testBit Pc x = true
  p0_mem : p0 ∈ halfSet P
  p1_mem : p1 ∈ halfSet P
  p_bounds : ∀ x ∈ halfSet P, p0 ≤ x ∧ x ≤ p1
  sym_init : ∀ j < symK, (p0 + j ∈ halfSet P ↔ p1 - j ∈ halfSet P)

lemma classInv_rem_zero {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {m : Nat} {cs : List (Nat × Nat)} (hinv : ClassInv P s S w 0 m cs) :
    ∀ x ∈ EGK P s, w x ∈ S := by
  intro x hxE
  have hEU : EGK P s ⊆ UGK := Finset.sdiff_subset
  obtain ⟨hx, hle, rfl, _⟩ := mem_UGK_iff.mp (hEU hxE)
  have h0 := hinv.outside_mem hx hle (by simp [testBit_eq_nat])
  rw [hwFn_eq_wExt] at h0
  simpa only [hxE, ↓reduceIte] using h0

lemma classInv_init {P : Finset ℕ} {s hs : ℤ} (ht : (P, s) ∈ TGK) (hs_eq : s = 2 * hs)
    (S : AddSubgroup ℝ) (w : ℕ → ℝ) {Pr : Nat} (hPr_le : Pr ≤ maskAll)
    (hPr_sub : ∀ x ≤ 120, testBit Pr x = true → x ∈ halfSet P) :
    ClassInv P s S w (maskSub maskUA (Nat.lor Pr (shiftMask Pr hs))) 0 [] := by
  have hPU : P ⊆ UGK := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hsI : s ∈ Finset.Icc (-255 : ℤ) 255 := (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
  refine ⟨maskSub_le_maskAll maskUA_le,
    (fun x hx h => ((Bool.and_eq_true _ _).mp (by rwa [← testBit_maskSub hx])).1),
    Nat.zero_le _, (fun x _ h => by simp [testBit_eq_nat] at h),
    ?_, (fun _ hc => by cases hc), List.Pairwise.nil, (fun x _ h => by simp [testBit_eq_nat] at h)⟩
  intro x hx hf
  rw [hwFn_eq_wExt]
  split_ifs with hxE
  · exfalso
    have hxU : fromHalf x ∈ UGK := (Finset.mem_sdiff.mp hxE).1
    have hxNot : fromHalf x ∉ AGK ∪ P ∪ QGK P s := (Finset.mem_sdiff.mp hxE).2
    have hxUA : testBit maskUA x = true := by
      obtain ⟨x', _, hx', hbit⟩ := mem_UGK_sdiff_AGK_iff.mp
        ⟨hxU, fun hA => hxNot (Finset.mem_union_left _ (Finset.mem_union_left _ hA))⟩
      have : x = x' := fromHalf_injective hx'
      rwa [this]
    rw [testBit_maskSub hx, hxUA, Bool.true_and, Bool.not_eq_false', testBit_lor, Bool.or_eq_true] at hf
    rcases hf with hP | hQ
    · have hp : x ∈ halfSet P := hPr_sub x hx hP
      exact hxNot (Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_halfSet_iff hPU).mp hp)))
    · obtain ⟨j, hj, hjeq, htj⟩ := (testBit_shiftMask_iff hPr_le hx).mp hQ
      have hp : fromHalf j ∈ P := (mem_halfSet_iff hPU).mp (hPr_sub j hj htj)
      have hq : ((fromHalf j : ℤ) + s).toNat ∈ QGK P s := by
        rw [QGK_eq_image]; exact Finset.mem_image_of_mem _ hp
      have hcast := toNat_add_s_eq (hPU hp) hsI
      have hxeq : ((fromHalf j : ℤ) + s).toNat = fromHalf x := by
        unfold fromHalf at hcast ⊢; omega
      rw [hxeq] at hq
      exact hxNot (Finset.mem_union_right _ hq)
  · exact S.zero_mem

/-- Helper: decompose `sumMask defPos - sumMask defNeg` across `classes` plus unmerged terms! -/
private lemma class_contrib_mem {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {defPos defNeg pC nC : Nat} (hdp : defPos ≤ maskAll) (hdn : defNeg ≤ maskAll)
    (hpC : pC ≤ maskAll) (hnC : nC ≤ maskAll) (hdisjC : Nat.land pC nC = 0)
    {t : ℝ}
    (hp_mem : ∀ x ≤ 120, testBit pC x = true → hwFn P s w (x : ℤ) - t ∈ S)
    (hn_mem : ∀ x ≤ 120, testBit nC x = true → hwFn P s w (x : ℤ) + t ∈ S) :
    (sumMask P s w (Nat.land defPos (Nat.lor pC nC)) -
     sumMask P s w (Nat.land defNeg (Nat.lor pC nC))) -
    (classCoeff defPos defNeg pC nC : ℝ) * t ∈ S := by
  have hd_dp : Nat.land (Nat.land defPos pC) (Nat.land defPos nC) = 0 :=
    beq_iff_eq.mp ((land_eq_zero_iff (land_le_maskAll_left hdp) (land_le_maskAll_left hdp)).mpr
      fun x hx ⟨h1, h2⟩ => by
        rw [testBit_land, Bool.and_eq_true] at h1 h2
        exact (land_eq_zero_iff hpC hnC).mp (beq_iff_eq.mpr hdisjC) x hx ⟨h1.2, h2.2⟩)
  have hd_dn : Nat.land (Nat.land defNeg pC) (Nat.land defNeg nC) = 0 :=
    beq_iff_eq.mp ((land_eq_zero_iff (land_le_maskAll_left hdn) (land_le_maskAll_left hdn)).mpr
      fun x hx ⟨h1, h2⟩ => by
        rw [testBit_land, Bool.and_eq_true] at h1 h2
        exact (land_eq_zero_iff hpC hnC).mp (beq_iff_eq.mpr hdisjC) x hx ⟨h1.2, h2.2⟩)
  have hlor_dp : Nat.land defPos (Nat.lor pC nC) = Nat.lor (Nat.land defPos pC) (Nat.land defPos nC) :=
    Nat.eq_of_testBit_eq fun k => by
      rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, testBit_lor, testBit_lor, testBit_land, testBit_land]
      cases testBit defPos k <;> cases testBit pC k <;> cases testBit nC k <;> rfl
  have hlor_dn : Nat.land defNeg (Nat.lor pC nC) = Nat.lor (Nat.land defNeg pC) (Nat.land defNeg nC) :=
    Nat.eq_of_testBit_eq fun k => by
      rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_land, testBit_lor, testBit_lor, testBit_land, testBit_land]
      cases testBit defNeg k <;> cases testBit pC k <;> cases testBit nC k <;> rfl
  rw [hlor_dp, hlor_dn,
      sumMask_lor_of_disj _ _ _ (land_le_maskAll_left hdp) (land_le_maskAll_left hdp) hd_dp,
      sumMask_lor_of_disj _ _ _ (land_le_maskAll_left hdn) (land_le_maskAll_left hdn) hd_dn]
  have h1 := sumMask_const_sub_mem (land_le_maskAll_left hdp) (t := t) fun x hx hb =>
    hp_mem x hx ((Bool.and_eq_true _ _).mp (by rwa [← testBit_land])).2
  have h2 := sumMask_const_add_mem (land_le_maskAll_left hdp) (t := t) fun x hx hb =>
    hn_mem x hx ((Bool.and_eq_true _ _).mp (by rwa [← testBit_land])).2
  have h3 := sumMask_const_sub_mem (land_le_maskAll_left hdn) (t := t) fun x hx hb =>
    hp_mem x hx ((Bool.and_eq_true _ _).mp (by rwa [← testBit_land])).2
  have h4 := sumMask_const_add_mem (land_le_maskAll_left hdn) (t := t) fun x hx hb =>
    hn_mem x hx ((Bool.and_eq_true _ _).mp (by rwa [← testBit_land])).2
  have hcoeff : (classCoeff defPos defNeg pC nC : ℝ) =
      (popcnt121 (Nat.land defPos pC) : ℝ) + (popcnt121 (Nat.land defNeg nC) : ℝ) -
      (popcnt121 (Nat.land defPos nC) : ℝ) - (popcnt121 (Nat.land defNeg pC) : ℝ) := by
    unfold classCoeff
    split_ifs with h0
    · have hzero := (land_eq_zero_iff (lor_le_maskAll hdp hdn) (lor_le_maskAll hpC hnC)).mp h0
      have hz : ∀ a b : Nat, a ≤ maskAll → b ≤ maskAll →
          (∀ x ≤ 120, testBit a x = true → testBit (Nat.lor defPos defNeg) x = true) →
          (∀ x ≤ 120, testBit b x = true → testBit (Nat.lor pC nC) x = true) →
          Nat.land a b = 0 := fun a b ha hb hsubA hsubB =>
        beq_iff_eq.mp ((land_eq_zero_iff ha hb).mpr fun x hx ⟨hA, hB⟩ =>
          hzero x hx ⟨hsubA x hx hA, hsubB x hx hB⟩)
      have z1 : Nat.land defPos pC = 0 := hz _ _ hdp hpC
        (fun x _ h => by rw [testBit_lor, h]; rfl) (fun x _ h => by rw [testBit_lor, h]; rfl)
      have z2 : Nat.land defNeg nC = 0 := hz _ _ hdn hnC
        (fun x _ h => by rw [testBit_lor, h]; simp) (fun x _ h => by rw [testBit_lor, h]; simp)
      have z3 : Nat.land defPos nC = 0 := hz _ _ hdp hnC
        (fun x _ h => by rw [testBit_lor, h]; rfl) (fun x _ h => by rw [testBit_lor, h]; simp)
      have z4 : Nat.land defNeg pC = 0 := hz _ _ hdn hpC
        (fun x _ h => by rw [testBit_lor, h]; simp) (fun x _ h => by rw [testBit_lor, h]; rfl)
      rw [z1, z2, z3, z4]; simp [popcnt121, popcntTree]
    · push_cast; ring
  rw [hcoeff]
  have hcomb := S.sub_mem (S.add_mem h1 h2) (S.add_mem h3 h4)
  convert hcomb using 1; ring

private lemma extractUnmerged_spec {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {uPos uNeg : Nat} (hup : uPos ≤ maskAll) (hun : uNeg ≤ maskAll) (hdisjU : Nat.land uPos uNeg = 0)
    {uTerms : List (Int × Nat × Nat)} (hext : extractUnmerged uPos uNeg = some uTerms) :
    (∀ term ∈ uTerms,
      (term.1 = 1 ∨ term.1 = -1) ∧
      term.2.1 ≤ maskAll ∧ term.2.2 = 0 ∧
      (∀ x ≤ 120, testBit term.2.1 x = true → testBit (Nat.lor uPos uNeg) x = true) ∧
      (∃ t : ℝ, ∀ x ≤ 120, testBit term.2.1 x = true → hwFn P s w (x : ℤ) - t ∈ S)) ∧
    (uTerms.Pairwise fun t1 t2 => Nat.land t1.2.1 t2.2.1 = 0) ∧
    (∀ x ≤ 120, testBit (Nat.lor uPos uNeg) x = true →
      ∃ term ∈ uTerms, testBit term.2.1 x = true) ∧
    (∃ ts : List ℝ, ∃ hlen : ts.length = uTerms.length,
      (∀ i (hi : i < uTerms.length),
        let term := uTerms[i]
        ∀ x ≤ 120, testBit term.2.1 x = true → hwFn P s w (x : ℤ) - ts[i]'(by omega) ∈ S) ∧
      sumMask P s w uPos - sumMask P s w uNeg =
        ∑ i : Fin uTerms.length, (uTerms[i].1 : ℝ) * ts[i]'(by omega)) := by
  have h1bit : ∀ m ≤ maskAll, popcnt121 m = 1 → ∃ q ≤ 120, m = Nat.shiftLeft 1 q := by
    intro m hm hp1
    have hlen : (bitsOfFast m).length = 1 := by rwa [← popcnt121_eq_length_bitsOfFast]
    rcases hb : bitsOfFast m with _ | ⟨q, _ | ⟨_, _⟩⟩
    · rw [hb] at hlen; cases hlen
    · have hqmem : q ∈ bitsOfFast m := by rw [hb]; exact List.mem_singleton.mpr rfl
      obtain ⟨hqle, hqbit⟩ := (mem_bitsOfFast_iff hm).mp hqmem
      refine ⟨q, hqle, Nat.eq_of_testBit_eq fun k => ?_⟩
      rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_shiftLeft_one]
      by_cases hkq : q = k
      · subst hkq; rw [hqbit]; simp
      · have hne : (q == k) = false := beq_false_of_ne hkq
        rw [hne]
        by_cases hk120 : k ≤ 120
        · cases htk : testBit m k
          · rfl
          · exfalso
            have hkmem : k ∈ bitsOfFast m := (mem_bitsOfFast_iff hm).mpr ⟨hk120, htk⟩
            rw [hb, List.mem_singleton] at hkmem; exact hkq hkmem.symm
        · rw [testBit_eq_nat, testBit_eq_false_of_gt hm (by omega)]
    · rw [hb] at hlen; cases hlen
  have h0bit : ∀ m ≤ maskAll, popcnt121 m = 0 → m = 0 := by
    intro m hm hp0
    have hlen : (bitsOfFast m).length = 0 := by rwa [← popcnt121_eq_length_bitsOfFast]
    have hnil : bitsOfFast m = [] := List.eq_nil_of_length_eq_zero hlen
    exact Nat.eq_of_testBit_eq fun k => by
      rw [Nat.zero_testBit, ← testBit_eq_nat]
      by_cases hk : k ≤ 120
      · cases ht : testBit m k
        · rfl
        · exfalso
          have hmem := (mem_bitsOfFast_iff hm).mpr ⟨hk, ht⟩
          rw [hnil] at hmem; cases hmem
      · rw [testBit_eq_nat, testBit_eq_false_of_gt hm (by omega)]
  have h2bit : ∀ m ≤ maskAll, popcnt121 m = 2 →
      let b1 := Nat.shiftLeft 1 (ctz121 m)
      let b2 := maskSub m b1
      ∃ q1 q2, q1 ≤ 120 ∧ q2 ≤ 120 ∧ q1 ≠ q2 ∧ b1 = Nat.shiftLeft 1 q1 ∧ b2 = Nat.shiftLeft 1 q2 ∧
        m = Nat.lor b1 b2 ∧ Nat.land b1 b2 = 0 := by
    intro m hm hp2
    have hne : m ≠ 0 := by intro h0; subst h0; simp [popcnt121, popcntTree] at hp2
    obtain ⟨hq1_le, hq1_bit, _⟩ := ctz121_spec hne hm
    set q1 := ctz121 m
    set b1 := Nat.shiftLeft 1 q1
    set b2 := maskSub m b1
    have hb1_le : b1 ≤ maskAll := shiftLeft_one_le_maskAll hq1_le
    have hb2_le : b2 ≤ maskAll := maskSub_le_maskAll hm
    have hdisj : Nat.land b1 b2 = 0 := beq_iff_eq.mp ((land_eq_zero_iff hb1_le hb2_le).mpr
      fun x hx ⟨h1, h2⟩ => by
        rw [testBit_maskSub hx, Bool.and_eq_true, Bool.not_eq_true'] at h2
        rw [h1] at h2; exact Bool.false_ne_true h2.2.symm)
    have hlor : m = Nat.lor b1 b2 := Nat.eq_of_testBit_eq fun k => by
      rw [← testBit_eq_nat, ← testBit_eq_nat, testBit_lor]
      by_cases hk : k ≤ 120
      · rw [testBit_maskSub hk, testBit_shiftLeft_one]
        by_cases hkq : q1 = k
        · subst hkq; simp [hq1_bit]
        · have hne : (q1 == k) = false := beq_false_of_ne hkq
          rw [hne]; simp
      · rw [testBit_eq_nat, testBit_eq_nat, testBit_eq_nat,
            testBit_eq_false_of_gt hm (by omega), testBit_eq_false_of_gt hb1_le (by omega),
            testBit_eq_false_of_gt hb2_le (by omega)]; rfl
    have hcard_b2 : popcnt121 b2 = 1 := by
      have hc1 : ((Finset.range 121).filter fun x => testBit m x = true) =
          insert q1 ((Finset.range 121).filter fun x => testBit b2 x = true) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hx, htm⟩
          by_cases hxq : x = q1
          · exact Or.inl hxq
          · right; refine ⟨hx, ?_⟩
            rw [testBit_maskSub (by omega), htm, testBit_shiftLeft_one]
            simp [Ne.symm hxq]
        · rintro (rfl | ⟨hx, htb2⟩)
          · exact ⟨by omega, hq1_bit⟩
          · rw [testBit_maskSub (by omega), Bool.and_eq_true] at htb2
            exact ⟨hx, htb2.1⟩
      have hnotmem : q1 ∉ (Finset.range 121).filter (fun x => testBit b2 x = true) := by
        simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro _; rw [testBit_maskSub hq1_le, testBit_shiftLeft_one]; simp
      rw [popcnt121_eq_card_range hm, hc1, Finset.card_insert_of_notMem hnotmem,
          ← popcnt121_eq_card_range hb2_le] at hp2
      omega
    obtain ⟨q2, hq2_le, hq2_eq⟩ := h1bit b2 hb2_le hcard_b2
    have hqne : q1 ≠ q2 := by
      intro heq; subst heq
      have ht2 : testBit b2 q1 = true := by rw [hq2_eq, testBit_shiftLeft_one_true]
      rw [testBit_maskSub hq1_le, testBit_shiftLeft_one] at ht2; simp at ht2
    exact ⟨q1, q2, hq1_le, hq2_le, hqne, rfl, hq2_eq, hlor, hdisj⟩
  unfold extractUnmerged at hext
  dsimp only at hext
  set np := popcnt121 uPos
  set nn := popcnt121 uNeg
  split_ifs at hext with hgt h00 h10 h01 h11 h20
  · simp only [Bool.and_eq_true, beq_iff_eq] at h00
    injection hext with hu; subst hu
    have hp0 := h0bit uPos hup h00.1; have hn0 := h0bit uNeg hun h00.2
    subst hp0; subst hn0
    refine ⟨(fun _ h => by cases h), List.Pairwise.nil,
      (fun x _ hx => by rw [show Nat.lor 0 0 = 0 from rfl, testBit_eq_nat, Nat.zero_testBit] at hx; cases hx),
      ⟨[], rfl, (fun i hi => by simp at hi), by simp [sumMask_zero]⟩⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h10
    injection hext with hu; subst hu
    obtain ⟨q, hqle, hqeq⟩ := h1bit uPos hup h10.1
    have hn0 := h0bit uNeg hun h10.2; subst hn0
    refine ⟨?_, List.pairwise_singleton _ _, ?_, ⟨[hwFn P s w (q : ℤ)], rfl, ?_, ?_⟩⟩
    · intro term ht; simp only [List.mem_singleton] at ht; subst ht
      refine ⟨Or.inl rfl, hup, rfl, fun x _ h => by rw [testBit_lor, h]; rfl,
        ⟨hwFn P s w (q : ℤ), fun x _ hx => ?_⟩⟩
      rw [hqeq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · intro x _ hx; refine ⟨(1, uPos, 0), List.mem_singleton.mpr rfl, ?_⟩
      rwa [show Nat.lor uPos 0 = uPos from Nat.or_zero _] at hx
    · intro i hi; have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0; dsimp only; intro x _ hx; simp only [List.getElem_cons_zero] at hx ⊢
      rw [hqeq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · rw [hqeq, sumMask_shiftLeft_one _ _ _ hqle, sumMask_zero]; simp
  · simp only [Bool.and_eq_true, beq_iff_eq] at h01
    injection hext with hu; subst hu
    have hp0 := h0bit uPos hup h01.1; subst hp0
    obtain ⟨q, hqle, hqeq⟩ := h1bit uNeg hun h01.2
    refine ⟨?_, List.pairwise_singleton _ _, ?_, ⟨[hwFn P s w (q : ℤ)], rfl, ?_, ?_⟩⟩
    · intro term ht; simp only [List.mem_singleton] at ht; subst ht
      refine ⟨Or.inr rfl, hun, rfl, fun x _ h => by rw [testBit_lor, h]; simp,
        ⟨hwFn P s w (q : ℤ), fun x _ hx => ?_⟩⟩
      rw [hqeq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · intro x _ hx; refine ⟨(-1, uNeg, 0), List.mem_singleton.mpr rfl, ?_⟩
      rwa [show Nat.lor 0 uNeg = uNeg from Nat.zero_or _] at hx
    · intro i hi; have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0; dsimp only; intro x _ hx; simp only [List.getElem_cons_zero] at hx ⊢
      rw [hqeq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · rw [hqeq, sumMask_shiftLeft_one _ _ _ hqle, sumMask_zero]; simp
  · simp only [Bool.and_eq_true, beq_iff_eq] at h11
    injection hext with hu; subst hu
    obtain ⟨q1, hq1le, hq1eq⟩ := h1bit uPos hup h11.1
    obtain ⟨q2, hq2le, hq2eq⟩ := h1bit uNeg hun h11.2
    refine ⟨?_, ?_, ?_, ⟨[hwFn P s w (q1 : ℤ), hwFn P s w (q2 : ℤ)], rfl, ?_, ?_⟩⟩
    · intro term ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine ⟨Or.inl rfl, hup, rfl, fun x _ h => by rw [testBit_lor, h]; rfl,
          ⟨hwFn P s w (q1 : ℤ), fun x _ hx => ?_⟩⟩
        rw [hq1eq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
      · refine ⟨Or.inr rfl, hun, rfl, fun x _ h => by rw [testBit_lor, h]; simp,
          ⟨hwFn P s w (q2 : ℤ), fun x _ hx => ?_⟩⟩
        rw [hq2eq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · exact List.Pairwise.cons (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hdisjU)
        (List.pairwise_singleton _ _)
    · intro x _ hx; rw [testBit_lor, Bool.or_eq_true] at hx
      rcases hx with h1 | h2
      · exact ⟨(1, uPos, 0), by simp, h1⟩
      · exact ⟨(-1, uNeg, 0), by simp, h2⟩
    · intro i hi
      have hilt : i < 2 := hi
      interval_cases i
      · dsimp only; intro x _ hx; simp only [List.getElem_cons_zero] at hx ⊢
        rw [hq1eq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
      · dsimp only; intro x _ hx; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx ⊢
        rw [hq2eq, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · rw [hq1eq, hq2eq, sumMask_shiftLeft_one _ _ _ hq1le, sumMask_shiftLeft_one _ _ _ hq2le]
      simp [Fin.sum_univ_two]; ring
  · simp only [Bool.and_eq_true, beq_iff_eq] at h20
    injection hext with hu; subst hu
    obtain ⟨q1, q2, hq1le, hq2le, _, hb1, hb2, hlor, hdisj⟩ := h2bit uPos hup h20.1
    have hn0 := h0bit uNeg hun h20.2; subst hn0
    set b1 := Nat.shiftLeft 1 (ctz121 uPos)
    set b2 := maskSub uPos b1
    have hb1_le : b1 ≤ maskAll := hb1.symm ▸ shiftLeft_one_le_maskAll hq1le
    refine ⟨?_, ?_, ?_, ⟨[hwFn P s w (q1 : ℤ), hwFn P s w (q2 : ℤ)], rfl, ?_, ?_⟩⟩
    · intro term ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine ⟨Or.inl rfl, hb1_le, rfl,
          fun x _ h => by rw [testBit_lor, hlor, testBit_lor, h]; rfl,
          ⟨hwFn P s w (q1 : ℤ), fun x _ hx => ?_⟩⟩
        rw [hb1, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
      · refine ⟨Or.inl rfl, maskSub_le_maskAll hup, rfl,
          fun x _ h => by rw [testBit_lor, hlor, testBit_lor, h]; simp,
          ⟨hwFn P s w (q2 : ℤ), fun x _ hx => ?_⟩⟩
        rw [hb2, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · exact List.Pairwise.cons (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hdisj)
        (List.pairwise_singleton _ _)
    · intro x _ hx
      rw [show Nat.lor uPos 0 = uPos from Nat.or_zero _, hlor, testBit_lor, Bool.or_eq_true] at hx
      rcases hx with h1 | h2
      · exact ⟨(1, b1, 0), by simp, h1⟩
      · exact ⟨(1, b2, 0), by simp, h2⟩
    · intro i hi
      have hilt : i < 2 := hi
      interval_cases i
      · dsimp only; intro x _ hx; simp only [List.getElem_cons_zero] at hx ⊢
        rw [hb1, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
      · dsimp only; intro x _ hx; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx ⊢
        rw [hb2, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · rw [hlor, sumMask_lor_of_disj _ _ _ hb1_le (maskSub_le_maskAll hup) hdisj,
          show maskSub uPos b1 = Nat.shiftLeft 1 q2 from hb2, hb1,
          sumMask_shiftLeft_one _ _ _ hq1le, sumMask_shiftLeft_one _ _ _ hq2le, sumMask_zero]
      simp [Fin.sum_univ_two]
  · -- Remaining case: `np + nn ≤ 2`, not `(0,0),(1,0),(0,1),(1,1),(2,0)`, so `np = 0, nn = 2`!
    have hnp0 : np = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h00 h10 h01 h11 h20
      omega
    have hnn2 : nn = 2 := by
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h00 h10 h01 h11 h20
      omega
    injection hext with hu; subst hu
    have hp0 := h0bit uPos hup hnp0; subst hp0
    obtain ⟨q1, q2, hq1le, hq2le, _, hb1, hb2, hlor, hdisj⟩ := h2bit uNeg hun hnn2
    set b1 := Nat.shiftLeft 1 (ctz121 uNeg)
    set b2 := maskSub uNeg b1
    have hb1_le : b1 ≤ maskAll := hb1.symm ▸ shiftLeft_one_le_maskAll hq1le
    refine ⟨?_, ?_, ?_, ⟨[hwFn P s w (q1 : ℤ), hwFn P s w (q2 : ℤ)], rfl, ?_, ?_⟩⟩
    · intro term ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine ⟨Or.inr rfl, hb1_le, rfl,
          fun x _ h => by rw [testBit_lor, hlor, testBit_lor, h]; simp,
          ⟨hwFn P s w (q1 : ℤ), fun x _ hx => ?_⟩⟩
        rw [hb1, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
      · refine ⟨Or.inr rfl, maskSub_le_maskAll hun, rfl,
          fun x _ h => by rw [testBit_lor, hlor, testBit_lor, h]; simp,
          ⟨hwFn P s w (q2 : ℤ), fun x _ hx => ?_⟩⟩
        rw [hb2, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · exact List.Pairwise.cons (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact hdisj)
        (List.pairwise_singleton _ _)
    · intro x _ hx
      rw [show Nat.lor 0 uNeg = uNeg from Nat.zero_or _, hlor, testBit_lor, Bool.or_eq_true] at hx
      rcases hx with h1 | h2
      · exact ⟨(-1, b1, 0), by simp, h1⟩
      · exact ⟨(-1, b2, 0), by simp, h2⟩
    · intro i hi
      have hilt : i < 2 := hi
      interval_cases i
      · dsimp only; intro x _ hx; simp only [List.getElem_cons_zero] at hx ⊢
        rw [hb1, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
      · dsimp only; intro x _ hx; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx ⊢
        rw [hb2, testBit_shiftLeft_one_true] at hx; subst hx; rw [sub_self]; exact S.zero_mem
    · rw [hlor, sumMask_lor_of_disj _ _ _ hb1_le (maskSub_le_maskAll hun) hdisj,
          show maskSub uNeg b1 = Nat.shiftLeft 1 q2 from hb2, hb1,
          sumMask_shiftLeft_one _ _ _ hq1le, sumMask_shiftLeft_one _ _ _ hq2le, sumMask_zero]
      simp [Fin.sum_univ_two]; ring

private lemma sum_fin_cons {α : Type} (x : α) (xs : List α) (f : Fin (x :: xs).length → ℝ) :
    ∑ i : Fin (x :: xs).length, f i = f ⟨0, by simp⟩ + ∑ i : Fin xs.length, f ⟨i.val + 1, by simp⟩ := by
  let e : Fin (xs.length + 1) ≃ Fin (x :: xs).length := (Fin.castOrderIso (by simp)).toEquiv
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]; rfl

/-- Helper: `splitHitClasses` partitions `classes` into `hit` (with nonzero `classCoeff`) and `rest` (with zero `classCoeff`),
and sums the `classCoeff * t` contributions! -/
private lemma splitHitClasses_spec {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {defPos defNeg : Nat} (hdp : defPos ≤ maskAll) (hdn : defNeg ≤ maskAll)
    {classes : List (Nat × Nat)}
    (hvalid : ∀ c ∈ classes,
      c.1 ≤ maskAll ∧ c.2 ≤ maskAll ∧ Nat.land c.1 c.2 = 0 ∧
      (∃ t : ℝ,
        (∀ x ≤ 120, testBit c.1 x = true → hwFn P s w (x : ℤ) - t ∈ S) ∧
        (∀ x ≤ 120, testBit c.2 x = true → hwFn P s w (x : ℤ) + t ∈ S)))
    (hdisj : classes.Pairwise fun c1 c2 => Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0) :
    let (hit, rest) := splitHitClasses defPos defNeg classes
    (∀ h ∈ hit, h.2 ∈ classes ∧ h.1 = classCoeff defPos defNeg h.2.1 h.2.2) ∧
    (∀ c ∈ rest, c ∈ classes) ∧
    (rest.Pairwise fun c1 c2 => Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0) ∧
    (hit.Pairwise fun h1 h2 => Nat.land (Nat.lor h1.2.1 h1.2.2) (Nat.lor h2.2.1 h2.2.2) = 0) ∧
    (∀ h ∈ hit, ∀ c ∈ rest, Nat.land (Nat.lor h.2.1 h.2.2) (Nat.lor c.1 c.2) = 0) ∧
    (∀ c ∈ classes, (∃ coef, (coef, c) ∈ hit) ∨ c ∈ rest) ∧
    (∃ ts : List ℝ, ∃ hlen : ts.length = hit.length,
      (∀ i (hi : i < hit.length),
        let pC := hit[i].2.1; let nC := hit[i].2.2
        (∀ x ≤ 120, testBit pC x = true → hwFn P s w (x : ℤ) - ts[i]'(by omega) ∈ S) ∧
        (∀ x ≤ 120, testBit nC x = true → hwFn P s w (x : ℤ) + ts[i]'(by omega) ∈ S)) ∧
      ((classes.map fun c => sumMask P s w (Nat.land defPos (Nat.lor c.1 c.2)) -
                             sumMask P s w (Nat.land defNeg (Nat.lor c.1 c.2))).sum -
        (List.zipWith (fun h t => (h.1 : ℝ) * t) hit ts).sum) ∈ S) := by
  induction classes with
  | nil =>
    simp only [splitHitClasses, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil,
      List.map_nil, List.sum_nil, true_and]
    refine ⟨[], rfl, (fun i hi => by simp at hi), ?_⟩
    simp [S.zero_mem]
  | cons hd tl ih =>
    rcases hd with ⟨pC, nC⟩
    have hv_hd := hvalid (pC, nC) (List.mem_cons_self ..)
    have hv_tl : ∀ c ∈ tl, _ := fun c hc => hvalid c (List.mem_cons_of_mem _ hc)
    obtain ⟨hdisj_hd, hdisj_tl⟩ := List.pairwise_cons.mp hdisj
    have hih := ih hv_tl hdisj_tl
    rcases hsp_tl : splitHitClasses defPos defNeg tl with ⟨hit, rest⟩
    rw [hsp_tl] at hih
    dsimp only at hih
    obtain ⟨hHit_in, hRest_in, hRest_pw, hHit_pw, hHitRest, hPart, ts, hts_len, hts_spec, hts_sum⟩ := hih
    obtain ⟨hpC, hnC, hpnDisj, t0, ht0p, ht0n⟩ := hv_hd
    have hcontrib := class_contrib_mem hdp hdn hpC hnC hpnDisj ht0p ht0n
    unfold splitHitClasses
    rw [hsp_tl]
    dsimp only
    set c0 := classCoeff defPos defNeg pC nC
    by_cases hc0 : c0 = 0
    · have hc0b : (c0 == 0) = true := beq_iff_eq.mpr hc0
      simp only [hc0b, ↓reduceIte]
      refine ⟨fun h hh => ⟨List.mem_cons_of_mem _ (hHit_in h hh).1, (hHit_in h hh).2⟩,
        (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hRest_in c hc')),
        List.Pairwise.cons (fun c hc => hdisj_hd c (hRest_in c hc)) hRest_pw,
        hHit_pw,
        (fun h hh c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · have hd' := hdisj_hd h.2 (hHit_in h hh).1
            exact Nat.eq_of_testBit_eq fun k => by
              have := congrArg (fun n => n.testBit k) hd'
              simp only [← testBit_eq_nat, testBit_land] at this ⊢
              rwa [Bool.and_comm]
          · exact hHitRest h hh c hc'),
        (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inr (List.mem_cons_self ..)
          · rcases hPart c hc' with ⟨cf, hcf⟩ | hr
            · exact Or.inl ⟨cf, hcf⟩
            · exact Or.inr (List.mem_cons_of_mem _ hr)),
        ⟨ts, hts_len, hts_spec, ?_⟩⟩
      simp only [List.map_cons, List.sum_cons]
      have h0 : (classCoeff defPos defNeg pC nC : ℝ) * t0 = 0 := by rw [show classCoeff defPos defNeg pC nC = c0 from rfl, hc0]; simp
      rw [h0, sub_zero] at hcontrib
      have hadd := S.add_mem hcontrib hts_sum
      dsimp only at hadd
      rw [add_sub_assoc]
      exact hadd
    · have hc0b : (c0 == 0) = false := beq_false_of_ne hc0
      simp only [hc0b, Bool.false_eq_true, ↓reduceIte]
      refine ⟨(fun h hh => by
          rcases List.mem_cons.mp hh with rfl | hh'
          · exact ⟨List.mem_cons_self .., rfl⟩
          · exact ⟨List.mem_cons_of_mem _ (hHit_in h hh').1, (hHit_in h hh').2⟩),
        fun c hc => List.mem_cons_of_mem _ (hRest_in c hc),
        hRest_pw,
        List.Pairwise.cons (fun h hh => hdisj_hd h.2 (hHit_in h hh).1) hHit_pw,
        (fun h hh c hc => by
          rcases List.mem_cons.mp hh with rfl | hh'
          · exact hdisj_hd c (hRest_in c hc)
          · exact hHitRest h hh' c hc),
        (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl ⟨c0, List.mem_cons_self ..⟩
          · rcases hPart c hc' with ⟨cf, hcf⟩ | hr
            · exact Or.inl ⟨cf, List.mem_cons_of_mem _ hcf⟩
            · exact Or.inr hr),
        ⟨t0 :: ts, by simp [hts_len], ?_, ?_⟩⟩
      · intro i hi
        cases i with
        | zero => exact ⟨ht0p, ht0n⟩
        | succ j => exact hts_spec j (by simp at hi; omega)
      · simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
        have hadd := S.add_mem hcontrib hts_sum
        dsimp only at hadd
        convert hadd using 1
        ring

/-- Helper: sum of `sumMask (Nat.land a (Nat.lor c.1 c.2))` over a pairwise-disjoint cover of `mergedM`
equals `sumMask (Nat.land a mergedM)`! -/
private lemma sumMask_classes_eq {P : Finset ℕ} {s : ℤ} {w : ℕ → ℝ}
    {a mergedM : Nat} (ha : a ≤ maskAll) (hm : mergedM ≤ maskAll)
    {classes : List (Nat × Nat)}
    (hsub : ∀ c ∈ classes, c.1 ≤ maskAll ∧ c.2 ≤ maskAll ∧
      ∀ x ≤ 120, testBit (Nat.lor c.1 c.2) x = true → testBit mergedM x = true)
    (hdisj : classes.Pairwise fun c1 c2 => Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0)
    (hcov : ∀ x ≤ 120, testBit mergedM x = true → ∃ c ∈ classes, testBit (Nat.lor c.1 c.2) x = true) :
    (classes.map fun c => sumMask P s w (Nat.land a (Nat.lor c.1 c.2))).sum =
      sumMask P s w (Nat.land a mergedM) := by
  -- Prove union mask of `classes` equals `mergedM`!
  have haux : ∀ (cs : List (Nat × Nat)),
      (∀ c ∈ cs, c.1 ≤ maskAll ∧ c.2 ≤ maskAll) →
      cs.Pairwise (fun c1 c2 => Nat.land (Nat.lor c1.1 c1.2) (Nat.lor c2.1 c2.2) = 0) →
      (cs.map fun c => sumMask P s w (Nat.land a (Nat.lor c.1 c.2))).sum =
        sumMask P s w (Nat.land a (cs.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0)) := by
    intro cs hcs hpw
    induction cs with
    | nil => simp [sumMask_zero]
    | cons c tl ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hpw
      have htl_le : tl.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0 ≤ maskAll := by
        have hcs_tl : ∀ d ∈ tl, d.1 ≤ maskAll ∧ d.2 ≤ maskAll := fun d hd => hcs d (List.mem_cons_of_mem _ hd)
        clear h1 h2 ih hpw hcs
        induction tl with
        | nil => exact Nat.zero_le _
        | cons c' tl' ih' =>
          exact lor_le_maskAll (lor_le_maskAll (hcs_tl c' (List.mem_cons_self ..)).1 (hcs_tl c' (List.mem_cons_self ..)).2)
            (ih' fun d hd => hcs_tl d (List.mem_cons_of_mem _ hd))
      have hdisj_fold : Nat.land (Nat.lor c.1 c.2) (tl.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0) = 0 := by
        have hc_le := lor_le_maskAll (hcs c (List.mem_cons_self ..)).1 (hcs c (List.mem_cons_self ..)).2
        refine beq_iff_eq.mp ((land_eq_zero_iff hc_le htl_le).mpr fun x hx ⟨hxc, hxf⟩ => ?_)
        have hex : ∀ (ls : List (Nat × Nat)),
            testBit (ls.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0) x = true →
            ∃ d ∈ ls, testBit (Nat.lor d.1 d.2) x = true := by
          intro ls
          induction ls with
          | nil => intro hf; rw [List.foldr_nil, testBit_eq_nat, Nat.zero_testBit] at hf; cases hf
          | cons d tl' ih' =>
            intro hf
            rw [List.foldr_cons, testBit_lor, Bool.or_eq_true] at hf
            rcases hf with hd | htl'
            · exact ⟨d, List.mem_cons_self .., hd⟩
            · obtain ⟨e, he, hxe⟩ := ih' htl'
              exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩
        obtain ⟨d, hd, hxd⟩ := hex tl hxf
        have hdd := h1 d hd
        exact (land_eq_zero_iff hc_le (lor_le_maskAll (hcs d (List.mem_cons_of_mem _ hd)).1 (hcs d (List.mem_cons_of_mem _ hd)).2)).mp
          (beq_iff_eq.mpr hdd) x hx ⟨hxc, hxd⟩
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) h2]
      have hdist : Nat.land a (Nat.lor (Nat.lor c.1 c.2) (tl.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0)) =
          Nat.lor (Nat.land a (Nat.lor c.1 c.2))
                  (Nat.land a (tl.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0)) :=
        Nat.eq_of_testBit_eq fun k => by
          simp only [← testBit_eq_nat, testBit_land, testBit_lor]
          cases testBit a k <;> cases testBit c.1 k <;> cases testBit c.2 k <;>
            cases testBit (tl.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0) k <;> rfl
      have hdisj_a : Nat.land (Nat.land a (Nat.lor c.1 c.2))
          (Nat.land a (tl.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0)) = 0 :=
        beq_iff_eq.mp ((land_eq_zero_iff (land_le_maskAll_left ha) (land_le_maskAll_left ha)).mpr
          fun x hx ⟨hl, hr⟩ => by
            rw [testBit_land, Bool.and_eq_true] at hl hr
            exact (land_eq_zero_iff (lor_le_maskAll (hcs c (List.mem_cons_self ..)).1 (hcs c (List.mem_cons_self ..)).2) htl_le).mp
              (beq_iff_eq.mpr hdisj_fold) x hx ⟨hl.2, hr.2⟩)
      rw [hdist, sumMask_lor_of_disj _ _ _ (land_le_maskAll_left ha) (land_le_maskAll_left ha) hdisj_a]
  rw [haux classes (fun c hc => ⟨(hsub c hc).1, (hsub c hc).2.1⟩) hdisj]
  congr 2
  have hfold_le : classes.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0 ≤ maskAll := by
    clear hdisj hcov
    induction classes with
    | nil => exact Nat.zero_le _
    | cons c tl ih =>
      exact lor_le_maskAll (lor_le_maskAll (hsub c (by simp)).1 (hsub c (by simp)).2.1)
        (ih fun d hd => hsub d (by simp [hd]))
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← testBit_eq_nat, ← testBit_eq_nat]
  by_cases hk : k ≤ 120
  · apply Bool.eq_iff_iff.mpr
    have hfold_iff : testBit (classes.foldr (fun c acc => Nat.lor (Nat.lor c.1 c.2) acc) 0) k = true ↔
        ∃ c ∈ classes, testBit (Nat.lor c.1 c.2) k = true := by
      clear hsub hdisj hcov hfold_le
      induction classes with
      | nil => simp [testBit_eq_nat]
      | cons c tl ih =>
        rw [List.foldr_cons, testBit_lor, Bool.or_eq_true, ih]
        constructor
        · rintro (h | ⟨d, hd, hxd⟩)
          · exact ⟨c, List.mem_cons_self .., h⟩
          · exact ⟨d, List.mem_cons_of_mem _ hd, hxd⟩
        · rintro ⟨d, hd, hxd⟩
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact Or.inl hxd
          · exact Or.inr ⟨d, hd', hxd⟩
    rw [hfold_iff]
    constructor
    · rintro ⟨c, hc, hxk⟩; exact (hsub c hc).2.2 k hk hxk
    · exact hcov k hk
  · rw [testBit_eq_nat, testBit_eq_nat, testBit_eq_false_of_gt hfold_le (by omega),
        testBit_eq_false_of_gt hm (by omega)]

/-- Master soundness theorem for `applyEq` modulo ANY `S : AddSubgroup ℝ`! -/
theorem applyEq_sound {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {rem mergedM defPos defNeg r' m' : Nat} {classes c' : List (Nat × Nat)}
    (hinv : ClassInv P s S w rem mergedM classes)
    (hdp : defPos ≤ maskAll) (hdn : defNeg ≤ maskAll) (hdisjD : Nat.land defPos defNeg = 0)
    (hdp_sub : ∀ x ≤ 120, testBit defPos x = true → testBit rem x = true)
    (hdn_sub : ∀ x ≤ 120, testBit defNeg x = true → testBit rem x = true)
    (heq_mem : sumMask P s w defPos - sumMask P s w defNeg ∈ S)
    (happ : applyEq rem mergedM classes defPos defNeg = some (r', m', c')) :
    ClassInv P s S w r' m' c' := by
  unfold applyEq at happ
  dsimp only at happ
  set uPos := maskSub defPos mergedM
  set uNeg := maskSub defNeg mergedM
  have hup_le : uPos ≤ maskAll := maskSub_le_maskAll hdp
  have hun_le : uNeg ≤ maskAll := maskSub_le_maskAll hdn
  have hdisjU : Nat.land uPos uNeg = 0 := beq_iff_eq.mp ((land_eq_zero_iff hup_le hun_le).mpr
    fun x hx ⟨h1, h2⟩ => by
      rw [testBit_maskSub hx, Bool.and_eq_true] at h1 h2
      exact (land_eq_zero_iff hdp hdn).mp (beq_iff_eq.mpr hdisjD) x hx ⟨h1.1, h2.1⟩)
  cases hext : extractUnmerged uPos uNeg with
  | none => rw [hext] at happ; cases happ
  | some uTerms =>
    rw [hext] at happ
    obtain ⟨hu_val, hu_pw, hu_cov, uts, huts_len, huts_spec, huts_sum⟩ :=
      extractUnmerged_spec (P := P) (s := s) (S := S) (w := w) hup_le hun_le hdisjU hext
    have hsp := splitHitClasses_spec (P := P) (s := s) (S := S) (w := w) hdp hdn
      (fun c hc => let ⟨h1, h2, h3, _, h5⟩ := hinv.cls_valid c hc; ⟨h1, h2, h3, h5⟩) hinv.cls_disj
    rcases hsp_eq : splitHitClasses defPos defNeg classes with ⟨hit, rest⟩
    rw [hsp_eq] at hsp happ
    dsimp only at hsp happ
    obtain ⟨hHit_in, hRest_in, hRest_pw, hHit_pw, hHitRest, hPart, hts, hhts_len, hhts_spec, hhts_sum⟩ := hsp
    -- Express `sumMask defPos - sumMask defNeg` = classes-sum + unmerged-sum!
    have hsum_dp := sumMask_classes_eq (P := P) (s := s) (w := w) hdp hinv.merged_le
      (fun c hc => let ⟨h1, h2, _, h4, _⟩ := hinv.cls_valid c hc; ⟨h1, h2, h4⟩)
      hinv.cls_disj hinv.cls_cover
    have hsum_dn := sumMask_classes_eq (P := P) (s := s) (w := w) hdn hinv.merged_le
      (fun c hc => let ⟨h1, h2, _, h4, _⟩ := hinv.cls_valid c hc; ⟨h1, h2, h4⟩)
      hinv.cls_disj hinv.cls_cover
    have hclasses_sum : (classes.map fun c => sumMask P s w (Nat.land defPos (Nat.lor c.1 c.2)) -
        sumMask P s w (Nat.land defNeg (Nat.lor c.1 c.2))).sum =
        sumMask P s w (Nat.land defPos mergedM) - sumMask P s w (Nat.land defNeg mergedM) := by
      have hsub_map : ∀ (ls : List (Nat × Nat)) (f g : Nat × Nat → ℝ),
          (ls.map fun c => f c - g c).sum = (ls.map f).sum - (ls.map g).sum := by
        intro ls f g
        induction ls with
        | nil => simp
        | cons c tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hsub_map, hsum_dp, hsum_dn]
    have hlin_mem : (List.zipWith (fun h t => (h.1 : ℝ) * t) hit hts).sum +
        (∑ i : Fin uTerms.length, (uTerms[i].1 : ℝ) * uts[i]'(by omega)) ∈ S := by
      have hsplit_eq : sumMask P s w defPos - sumMask P s w defNeg =
          (sumMask P s w (Nat.land defPos mergedM) - sumMask P s w (Nat.land defNeg mergedM)) +
          (sumMask P s w uPos - sumMask P s w uNeg) := by
        rw [sumMask_split P s w defPos mergedM, sumMask_split P s w defNeg mergedM]; ring
      rw [← hclasses_sum, huts_sum] at hsplit_eq
      have hsub := S.sub_mem heq_mem hhts_sum
      rw [hsplit_eq] at hsub
      convert hsub using 1; ring
    -- Disjointness between any unmerged term and any class in `classes`:
    have hu_disj_cls : ∀ term ∈ uTerms, ∀ c ∈ classes,
        Nat.land (Nat.lor term.2.1 term.2.2) (Nat.lor c.1 c.2) = 0 := fun term ht c hc => by
      obtain ⟨_, ht1, ht2, ht_sub, _⟩ := hu_val term ht
      obtain ⟨hc1, hc2, _, hc_sub, _⟩ := hinv.cls_valid c hc
      rw [ht2, show Nat.lor term.2.1 0 = term.2.1 from Nat.or_zero _]
      refine beq_iff_eq.mp ((land_eq_zero_iff ht1 (lor_le_maskAll hc1 hc2)).mpr fun x hx ⟨h1, h2⟩ => ?_)
      have hm_x := hc_sub x hx h2
      have hu_x := ht_sub x hx h1
      rw [testBit_lor, Bool.or_eq_true, testBit_maskSub hx, testBit_maskSub hx] at hu_x
      simp [hm_x] at hu_x
    -- Helper lemmas to avoid dependent `rw` on `∑ i : Fin l.length` / `List.zipWith`
    have hsum_nil : ∀ (l : List (ℤ × ℕ × ℕ)) (ts : List ℝ) (hlen : ts.length = l.length),
        l = [] → ∑ i : Fin l.length, (l[i].1 : ℝ) * ts[i]'(by omega) = 0 := by
      rintro _ _ _ rfl; simp
    have hsum_one : ∀ (l : List (ℤ × ℕ × ℕ)) (ts : List ℝ) (hlen : ts.length = l.length) (x : ℤ × ℕ × ℕ)
        (hl : l = [x]), ∑ i : Fin l.length, (l[i].1 : ℝ) * ts[i]'(by omega) =
        (x.1 : ℝ) * ts[0]'(by rw [hlen, hl]; simp) := by
      rintro _ _ _ _ rfl; simp
    have hsum_two : ∀ (l : List (ℤ × ℕ × ℕ)) (ts : List ℝ) (hlen : ts.length = l.length) (x y : ℤ × ℕ × ℕ)
        (hl : l = [x, y]), ∑ i : Fin l.length, (l[i].1 : ℝ) * ts[i]'(by omega) =
        (x.1 : ℝ) * ts[0]'(by rw [hlen, hl]; simp) + (y.1 : ℝ) * ts[1]'(by rw [hlen, hl]; simp) := by
      rintro _ _ _ _ _ rfl; simp [Fin.sum_univ_two]
    have hzip_nil : ∀ (l : List (ℤ × ℕ × ℕ)) (ts : List ℝ), l = [] →
        (List.zipWith (fun h t => (h.1 : ℝ) * t) l ts).sum = 0 := by
      rintro _ _ rfl; simp
    have hzip_one : ∀ (l : List (ℤ × ℕ × ℕ)) (ts : List ℝ) (hlen : ts.length = l.length) (x : ℤ × ℕ × ℕ)
        (hl : l = [x]), (List.zipWith (fun h t => (h.1 : ℝ) * t) l ts).sum =
        (x.1 : ℝ) * ts[0]'(by rw [hlen, hl]; simp) := by
      rintro _ ts hlen x rfl
      cases ts with
      | nil => simp at hlen
      | cons t0 tr => cases tr with | nil => simp | cons _ _ => simp at hlen
    have hzip_two : ∀ (l : List (ℤ × ℕ × ℕ)) (ts : List ℝ) (hlen : ts.length = l.length) (x y : ℤ × ℕ × ℕ)
        (hl : l = [x, y]), (List.zipWith (fun h t => (h.1 : ℝ) * t) l ts).sum =
        (x.1 : ℝ) * ts[0]'(by rw [hlen, hl]; simp) + (y.1 : ℝ) * ts[1]'(by rw [hlen, hl]; simp) := by
      rintro _ ts hlen x y rfl
      cases ts with
      | nil => simp at hlen
      | cons t0 tr =>
        cases tr with
        | nil => simp at hlen
        | cons t1 tr2 => cases tr2 with | nil => simp | cons _ _ => simp at hlen
    -- Helper: `allTerms = hit ++ uTerms` properties
    split at happ
    · -- Case 1: `allTerms = [(c, pC, nC)]`, kill `(pC, nC)`!
      rename_i c pC nC hall1
      split_ifs at happ with hc1
      · injection happ with hst
        obtain ⟨hr_eq, hm_eq, hc_eq⟩ : _ = r' ∧ _ = m' ∧ _ = c' :=
          ⟨(Prod.mk.inj hst).1, (Prod.mk.inj (Prod.mk.inj hst).2).1, (Prod.mk.inj (Prod.mk.inj hst).2).2⟩
        subst hr_eq; subst hm_eq; subst hc_eq
        have hc_pm : c = 1 ∨ c = -1 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hc1; exact hc1
        -- Either `hit = [(c, pC, nC)], uTerms = []` OR `hit = [], uTerms = [(c, pC, nC)]`!
        have hkill_info : pC ≤ maskAll ∧ nC ≤ maskAll ∧
            (∀ x ≤ 120, testBit (Nat.lor pC nC) x = true → hwFn P s w (x : ℤ) ∈ S) ∧
            (∀ d ∈ rest, Nat.land (Nat.lor pC nC) (Nat.lor d.1 d.2) = 0) ∧
            (∀ x ≤ 120, testBit (maskSub mergedM (Nat.lor pC nC)) x = true →
              ∃ d ∈ rest, testBit (Nat.lor d.1 d.2) x = true) := by
          cases hhit_eq : hit with
          | nil =>
            rw [hhit_eq, List.nil_append] at hall1
            have hu_eq : uTerms = [(c, pC, nC)] := hall1
            obtain ⟨_, hpC, hnC0, _, _⟩ := hu_val (c, pC, nC) (by rw [hu_eq]; simp)
            dsimp only at hpC hnC0
            have ht0_eq : (c : ℝ) * uts[0]'(by rw [huts_len, hu_eq]; simp) ∈ S := by
              rw [hzip_nil hit hts hhit_eq, hsum_one uTerms uts huts_len (c, pC, nC) hu_eq, zero_add] at hlin_mem
              exact hlin_mem
            have ht_in : uts[0]'(by rw [huts_len, hu_eq]; simp) ∈ S := by
              rcases hc_pm with rfl | rfl
              · simpa using ht0_eq
              · have := S.neg_mem ht0_eq; simpa using this
            refine ⟨hpC, by rw [hnC0]; exact Nat.zero_le _, ?_, ?_, ?_⟩
            · intro x hx hxlor
              rw [hnC0, show Nat.lor pC 0 = pC from Nat.or_zero _] at hxlor
              have hsub := huts_spec 0 (by rw [hu_eq]; simp) x hx (by simpa [hu_eq] using hxlor)
              have hadd := S.add_mem hsub ht_in
              simpa only [sub_add_cancel] using hadd
            · intro d hd; exact hu_disj_cls (c, pC, nC) (by rw [hu_eq]; simp) d (hRest_in d hd)
            · intro x hx hxm
              rw [testBit_maskSub hx, Bool.and_eq_true] at hxm
              obtain ⟨d, hdC, hxd⟩ := hinv.cls_cover x hx hxm.1
              rcases hPart d hdC with ⟨cf, hcf⟩ | hdR
              · rw [hhit_eq] at hcf; cases hcf
              · exact ⟨d, hdR, hxd⟩
          | cons hh htl =>
            rw [hhit_eq, List.cons_append] at hall1
            injection hall1 with hhd htl_nil
            have hhtl0 : htl = [] := (List.append_eq_nil_iff.mp htl_nil).1
            have hu0 : uTerms = [] := (List.append_eq_nil_iff.mp htl_nil).2
            subst hhd; subst hhtl0
            have hmemC : (pC, nC) ∈ classes := (hHit_in (c, pC, nC) (by rw [hhit_eq]; simp)).1
            obtain ⟨hpC, hnC, _, _, _⟩ := hinv.cls_valid (pC, nC) hmemC
            have ht0_eq : (c : ℝ) * hts[0]'(by rw [hhts_len, hhit_eq]; simp) ∈ S := by
              rw [hzip_one hit hts hhts_len (c, pC, nC) hhit_eq, hsum_nil uTerms uts huts_len hu0, add_zero] at hlin_mem
              exact hlin_mem
            have ht_in : hts[0]'(by rw [hhts_len, hhit_eq]; simp) ∈ S := by
              rcases hc_pm with rfl | rfl
              · simpa using ht0_eq
              · have := S.neg_mem ht0_eq; simpa using this
            have hsp0 := hhts_spec 0 (by rw [hhit_eq]; simp)
            simp only [hhit_eq, List.getElem_cons_zero] at hsp0
            refine ⟨hpC, hnC, ?_, ?_, ?_⟩
            · intro x hx hxlor
              rw [testBit_lor, Bool.or_eq_true] at hxlor
              rcases hxlor with h1 | h2
              · have := S.add_mem (hsp0.1 x hx h1) ht_in; simpa only [sub_add_cancel] using this
              · have := S.sub_mem (hsp0.2 x hx h2) ht_in; simpa only [add_sub_cancel_right] using this
            · intro d hd; exact hHitRest (c, pC, nC) (by rw [hhit_eq]; simp) d hd
            · intro x hx hxm
              rw [testBit_maskSub hx, Bool.and_eq_true, Bool.not_eq_true'] at hxm
              obtain ⟨d, hdC, hxd⟩ := hinv.cls_cover x hx hxm.1
              rcases hPart d hdC with ⟨cf, hcf⟩ | hdR
              · rw [hhit_eq, List.mem_singleton] at hcf
                injection hcf with _ hdeq
                subst hdeq
                rw [hxd] at hxm; exact absurd hxm.2 (by decide)
              · exact ⟨d, hdR, hxd⟩
        obtain ⟨hpC, hnC, hkill_S, hkill_disj, hrest_cov⟩ := hkill_info
        set killM := Nat.lor pC nC
        have hkill_le : killM ≤ maskAll := lor_le_maskAll hpC hnC
        refine ⟨maskSub_le_maskAll hinv.rem_le,
          fun x hx h => hinv.rem_sub_UA x hx ((Bool.and_eq_true _ _).mp (by rwa [← testBit_maskSub hx])).1,
          maskSub_le_maskAll hinv.merged_le, ?_, ?_, ?_, hRest_pw, hrest_cov⟩
        · intro x hx hxm
          rw [testBit_maskSub hx, Bool.and_eq_true] at hxm ⊢
          exact ⟨hinv.merged_sub x hx hxm.1, hxm.2⟩
        · intro x hx hxf
          rw [testBit_maskSub hx] at hxf
          cases hr : testBit rem x
          · exact hinv.outside_mem x hx hr
          · rw [hr, Bool.true_and, Bool.not_eq_false'] at hxf
            exact hkill_S x hx hxf
        · intro d hd
          obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hinv.cls_valid d (hRest_in d hd)
          refine ⟨hd1, hd2, hd3, fun x hx hxd => ?_, hd5⟩
          rw [testBit_maskSub hx, Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨hd4 x hx hxd, ?_⟩
          cases hk : testBit killM x
          · rfl
          · exfalso
            exact (land_eq_zero_iff hkill_le (lor_le_maskAll hd1 hd2)).mp
              (beq_iff_eq.mpr (hkill_disj d hd)) x hx ⟨hk, hxd⟩
    · -- Case 2: `allTerms = [(c1, p1, n1), (c2, p2, n2)]`, merge the 2 terms!
      rename_i c1 p1 n1 c2 p2 n2 hall2
      split_ifs at happ with hc12
      · injection happ with hst
        obtain ⟨hr_eq, hm_eq, hc_eq⟩ : _ = r' ∧ _ = m' ∧ _ = c' :=
          ⟨(Prod.mk.inj hst).1, (Prod.mk.inj (Prod.mk.inj hst).2).1, (Prod.mk.inj (Prod.mk.inj hst).2).2⟩
        subst hr_eq; subst hm_eq; subst hc_eq
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc12
        obtain ⟨hc1_pm, hc2_pm⟩ := hc12
        -- Extract properties of the two terms `(c1, p1, n1)` and `(c2, p2, n2)` across the 3 splits of `hit ++ uTerms = [t1, t2]`!
        have hmerge_info :
            p1 ≤ maskAll ∧ n1 ≤ maskAll ∧ p2 ≤ maskAll ∧ n2 ≤ maskAll ∧
            Nat.land p1 n1 = 0 ∧ Nat.land p2 n2 = 0 ∧
            Nat.land (Nat.lor p1 n1) (Nat.lor p2 n2) = 0 ∧
            (∀ x ≤ 120, testBit (Nat.lor p1 n1) x = true → testBit (Nat.lor mergedM (Nat.lor uPos uNeg)) x = true) ∧
            (∀ x ≤ 120, testBit (Nat.lor p2 n2) x = true → testBit (Nat.lor mergedM (Nat.lor uPos uNeg)) x = true) ∧
            (∀ d ∈ rest, Nat.land (Nat.lor (Nat.lor p1 n1) (Nat.lor p2 n2)) (Nat.lor d.1 d.2) = 0) ∧
            (∀ x ≤ 120, testBit (Nat.lor mergedM (Nat.lor uPos uNeg)) x = true →
              testBit (Nat.lor (Nat.lor p1 n1) (Nat.lor p2 n2)) x = true ∨
              ∃ d ∈ rest, testBit (Nat.lor d.1 d.2) x = true) ∧
            (∃ t1 t2 : ℝ,
              (∀ x ≤ 120, testBit p1 x = true → hwFn P s w (x : ℤ) - t1 ∈ S) ∧
              (∀ x ≤ 120, testBit n1 x = true → hwFn P s w (x : ℤ) + t1 ∈ S) ∧
              (∀ x ≤ 120, testBit p2 x = true → hwFn P s w (x : ℤ) - t2 ∈ S) ∧
              (∀ x ≤ 120, testBit n2 x = true → hwFn P s w (x : ℤ) + t2 ∈ S) ∧
              (c1 : ℝ) * t1 + (c2 : ℝ) * t2 ∈ S) := by
          have hdisj_or : ∀ a b c : Nat, a ≤ maskAll → b ≤ maskAll → c ≤ maskAll →
              Nat.land a c = 0 → Nat.land b c = 0 → Nat.land (Nat.lor a b) c = 0 := fun a b c ha hb hc h1 h2 =>
            beq_iff_eq.mp ((land_eq_zero_iff (lor_le_maskAll ha hb) hc).mpr fun x hx ⟨hab, hxc⟩ => by
              rw [testBit_lor, Bool.or_eq_true] at hab
              rcases hab with hxa | hxb
              · exact (land_eq_zero_iff ha hc).mp (beq_iff_eq.mpr h1) x hx ⟨hxa, hxc⟩
              · exact (land_eq_zero_iff hb hc).mp (beq_iff_eq.mpr h2) x hx ⟨hxb, hxc⟩)
          cases hhit_eq : hit with
          | nil =>
            rw [hhit_eq, List.nil_append] at hall2
            have hu_eq : uTerms = [(c1, p1, n1), (c2, p2, n2)] := hall2
            obtain ⟨_, hp1, hn1, hp1_sub, _⟩ := hu_val (c1, p1, n1) (by rw [hu_eq]; simp)
            obtain ⟨_, hp2, hn2, hp2_sub, _⟩ := hu_val (c2, p2, n2) (by rw [hu_eq]; simp)
            dsimp only at hp1 hn1 hp1_sub hp2 hn2 hp2_sub
            have hpw12 : Nat.land p1 p2 = 0 := by
              rw [hu_eq] at hu_pw; exact (List.pairwise_cons.mp hu_pw).1 (c2, p2, n2) (by simp)
            have hsum2 : (c1 : ℝ) * uts[0]'(by rw [huts_len, hu_eq]; simp) +
                (c2 : ℝ) * uts[1]'(by rw [huts_len, hu_eq]; simp) ∈ S := by
              rw [hzip_nil hit hts hhit_eq, hsum_two uTerms uts huts_len (c1, p1, n1) (c2, p2, n2) hu_eq, zero_add] at hlin_mem
              exact hlin_mem
            have hsp0 := huts_spec 0 (by rw [hu_eq]; simp)
            have hsp1 := huts_spec 1 (by rw [hu_eq]; simp)
            simp only [hu_eq, List.getElem_cons_zero, List.getElem_cons_succ] at hsp0 hsp1
            refine ⟨hp1, by rw [hn1]; exact Nat.zero_le _, hp2, by rw [hn2]; exact Nat.zero_le _,
              by rw [hn1]; simp, by rw [hn2]; simp,
              by rw [hn1, hn2, show Nat.lor p1 0 = p1 from Nat.or_zero _,
                     show Nat.lor p2 0 = p2 from Nat.or_zero _]; exact hpw12,
              fun x hx h => by
                rw [hn1, show Nat.lor p1 0 = p1 from Nat.or_zero _] at h
                rw [testBit_lor, hp1_sub x hx h]; simp,
              fun x hx h => by
                rw [hn2, show Nat.lor p2 0 = p2 from Nat.or_zero _] at h
                rw [testBit_lor, hp2_sub x hx h]; simp,
              fun d hd => hdisj_or _ _ _ (lor_le_maskAll hp1 (by rw [hn1]; exact Nat.zero_le _))
                (lor_le_maskAll hp2 (by rw [hn2]; exact Nat.zero_le _))
                (lor_le_maskAll (hinv.cls_valid d (hRest_in d hd)).1 (hinv.cls_valid d (hRest_in d hd)).2.1)
                (hu_disj_cls (c1, p1, n1) (by rw [hu_eq]; simp) d (hRest_in d hd))
                (hu_disj_cls (c2, p2, n2) (by rw [hu_eq]; simp) d (hRest_in d hd)),
              fun x hx h => by
                rw [testBit_lor, Bool.or_eq_true] at h
                rcases h with hm | hu
                · obtain ⟨d, hdC, hxd⟩ := hinv.cls_cover x hx hm
                  rcases hPart d hdC with ⟨cf, hcf⟩ | hdR
                  · rw [hhit_eq] at hcf; cases hcf
                  · exact Or.inr ⟨d, hdR, hxd⟩
                · obtain ⟨term, htm, hxt⟩ := hu_cov x hx hu
                  rw [hu_eq, List.mem_cons, List.mem_singleton] at htm
                  rcases htm with rfl | rfl
                  · dsimp only at hxt; left; rw [testBit_lor, testBit_lor, hxt]; rfl
                  · dsimp only at hxt; left; rw [testBit_lor, testBit_lor, testBit_lor, hxt]; simp,
              ⟨uts[0]'(by rw [huts_len, hu_eq]; simp), uts[1]'(by rw [huts_len, hu_eq]; simp),
                hsp0, (fun x _ h => by rw [hn1, testBit_eq_nat, Nat.zero_testBit] at h; cases h),
                hsp1, (fun x _ h => by rw [hn2, testBit_eq_nat, Nat.zero_testBit] at h; cases h),
                hsum2⟩⟩
          | cons h1 htl =>
            cases htl with
            | nil =>
              rw [hhit_eq] at hall2
              simp only [List.cons_append, List.nil_append] at hall2
              injection hall2 with hh1 hu_eq
              subst hh1
              have h1C : (p1, n1) ∈ classes := (hHit_in (c1, p1, n1) (by rw [hhit_eq]; simp)).1
              obtain ⟨hp1, hn1, hpn1, h1m, _⟩ := hinv.cls_valid (p1, n1) h1C
              obtain ⟨_, hp2, hn2, hp2_sub, _⟩ := hu_val (c2, p2, n2) (by rw [hu_eq]; simp)
              dsimp only at hp1 hn1 hpn1 h1m hp2 hn2 hp2_sub
              have hdisj12 : Nat.land (Nat.lor p1 n1) (Nat.lor p2 n2) = 0 := by
                have hd := hu_disj_cls (c2, p2, n2) (by rw [hu_eq]; simp) (p1, n1) h1C
                exact Nat.eq_of_testBit_eq fun k => by
                  have := congrArg (fun n => n.testBit k) hd
                  simp only [← testBit_eq_nat, testBit_land] at this ⊢
                  rwa [Bool.and_comm]
              have hsum2 : (c1 : ℝ) * hts[0]'(by rw [hhts_len, hhit_eq]; simp) +
                  (c2 : ℝ) * uts[0]'(by rw [huts_len, hu_eq]; simp) ∈ S := by
                rw [hzip_one hit hts hhts_len (c1, p1, n1) hhit_eq, hsum_one uTerms uts huts_len (c2, p2, n2) hu_eq] at hlin_mem
                exact hlin_mem
              have hsp1 := hhts_spec 0 (by rw [hhit_eq]; simp)
              have hsp2 := huts_spec 0 (by rw [hu_eq]; simp)
              simp only [hhit_eq, List.getElem_cons_zero] at hsp1
              simp only [hu_eq, List.getElem_cons_zero] at hsp2
              refine ⟨hp1, hn1, hp2, by rw [hn2]; exact Nat.zero_le _, hpn1, by rw [hn2]; simp, hdisj12,
                fun x hx h => by rw [testBit_lor, h1m x hx h]; rfl,
                fun x hx h => by
                  rw [hn2, show Nat.lor p2 0 = p2 from Nat.or_zero _] at h
                  rw [testBit_lor, hp2_sub x hx h]; simp,
                fun d hd => hdisj_or _ _ _ (lor_le_maskAll hp1 hn1)
                  (lor_le_maskAll hp2 (by rw [hn2]; exact Nat.zero_le _))
                  (lor_le_maskAll (hinv.cls_valid d (hRest_in d hd)).1 (hinv.cls_valid d (hRest_in d hd)).2.1)
                  (hHitRest (c1, p1, n1) (by rw [hhit_eq]; simp) d hd)
                  (hu_disj_cls (c2, p2, n2) (by rw [hu_eq]; simp) d (hRest_in d hd)),
                fun x hx h => by
                  rw [testBit_lor, Bool.or_eq_true] at h
                  rcases h with hm | hu
                  · obtain ⟨d, hdC, hxd⟩ := hinv.cls_cover x hx hm
                    rcases hPart d hdC with ⟨cf, hcf⟩ | hdR
                    · rw [hhit_eq, List.mem_singleton] at hcf
                      injection hcf with _ hdeq; subst hdeq
                      left; rw [testBit_lor, hxd]; rfl
                    · exact Or.inr ⟨d, hdR, hxd⟩
                  · obtain ⟨term, htm, hxt⟩ := hu_cov x hx hu
                    rw [hu_eq, List.mem_singleton] at htm; subst htm
                    dsimp only at hxt; left; rw [testBit_lor, testBit_lor, testBit_lor, hxt]; simp,
                ⟨hts[0]'(by rw [hhts_len, hhit_eq]; simp), uts[0]'(by rw [huts_len, hu_eq]; simp),
                  hsp1.1, hsp1.2, hsp2,
                  (fun x _ h => by rw [hn2, testBit_eq_nat, Nat.zero_testBit] at h; cases h), hsum2⟩⟩
            | cons h2 htl2 =>
              rw [hhit_eq] at hall2
              simp only [List.cons_append] at hall2
              injection hall2 with hh1 hrest2
              injection hrest2 with hh2 htl_nil
              have hhtl2 : htl2 = [] := (List.append_eq_nil_iff.mp htl_nil).1
              have hu0 : uTerms = [] := (List.append_eq_nil_iff.mp htl_nil).2
              subst hh1; subst hh2; subst hhtl2
              have h1C : (p1, n1) ∈ classes := (hHit_in (c1, p1, n1) (by rw [hhit_eq]; simp)).1
              have h2C : (p2, n2) ∈ classes := (hHit_in (c2, p2, n2) (by rw [hhit_eq]; simp)).1
              obtain ⟨hp1, hn1, hpn1, h1m, _⟩ := hinv.cls_valid (p1, n1) h1C
              obtain ⟨hp2, hn2, hpn2, h2m, _⟩ := hinv.cls_valid (p2, n2) h2C
              dsimp only at hp1 hn1 hpn1 h1m hp2 hn2 hpn2 h2m
              have hdisj12 : Nat.land (Nat.lor p1 n1) (Nat.lor p2 n2) = 0 := by
                rw [hhit_eq] at hHit_pw; exact (List.pairwise_cons.mp hHit_pw).1 (c2, p2, n2) (by simp)
              have hsum2 : (c1 : ℝ) * hts[0]'(by rw [hhts_len, hhit_eq]; simp) +
                  (c2 : ℝ) * hts[1]'(by rw [hhts_len, hhit_eq]; simp) ∈ S := by
                rw [hzip_two hit hts hhts_len (c1, p1, n1) (c2, p2, n2) hhit_eq, hsum_nil uTerms uts huts_len hu0, add_zero] at hlin_mem
                exact hlin_mem
              have hsp1 := hhts_spec 0 (by rw [hhit_eq]; simp)
              have hsp2 := hhts_spec 1 (by rw [hhit_eq]; simp)
              simp only [hhit_eq, List.getElem_cons_zero, List.getElem_cons_succ] at hsp1 hsp2
              refine ⟨hp1, hn1, hp2, hn2, hpn1, hpn2, hdisj12,
                fun x hx h => by rw [testBit_lor, h1m x hx h]; rfl,
                fun x hx h => by rw [testBit_lor, h2m x hx h]; rfl,
                fun d hd => hdisj_or _ _ _ (lor_le_maskAll hp1 hn1) (lor_le_maskAll hp2 hn2)
                  (lor_le_maskAll (hinv.cls_valid d (hRest_in d hd)).1 (hinv.cls_valid d (hRest_in d hd)).2.1)
                  (hHitRest (c1, p1, n1) (by rw [hhit_eq]; simp) d hd)
                  (hHitRest (c2, p2, n2) (by rw [hhit_eq]; simp) d hd),
                (fun x hx h => by
                  rw [testBit_lor, Bool.or_eq_true] at h
                  rcases h with hm | hu
                  · obtain ⟨d, hdC, hxd⟩ := hinv.cls_cover x hx hm
                    rcases hPart d hdC with ⟨cf, hcf⟩ | hdR
                    · rw [hhit_eq, List.mem_cons, List.mem_singleton] at hcf
                      rcases hcf with heq | heq
                      · injection heq with _ hdeq; subst hdeq; left; rw [testBit_lor, hxd]; rfl
                      · injection heq with _ hdeq; subst hdeq; left; rw [testBit_lor, hxd]; simp
                    · exact Or.inr ⟨d, hdR, hxd⟩
                  · obtain ⟨term, htm, _⟩ := hu_cov x hx hu
                    rw [hu0] at htm; cases htm),
                ⟨hts[0]'(by rw [hhts_len, hhit_eq]; simp), hts[1]'(by rw [hhts_len, hhit_eq]; simp),
                  hsp1.1, hsp1.2, hsp2.1, hsp2.2, hsum2⟩⟩
        obtain ⟨hp1, hn1, hp2, hn2, hpn1, hpn2, hdisj12, h1sub, h2sub, hdisjR, hcovM,
                t1, t2, ht1p, ht1n, ht2p, ht2n, ht12_mem⟩ := hmerge_info
        set mg := mergeTwoClasses c1 p1 n1 c2 p2 n2
        have hmg_lor : Nat.lor mg.1 mg.2 = Nat.lor (Nat.lor p1 n1) (Nat.lor p2 n2) := by
          unfold mg mergeTwoClasses
          split_ifs
          · exact Nat.eq_of_testBit_eq fun k => by
              simp only [← testBit_eq_nat, testBit_lor]
              cases testBit p1 k <;> cases testBit n1 k <;> cases testBit p2 k <;> cases testBit n2 k <;> rfl
          · exact Nat.eq_of_testBit_eq fun k => by
              simp only [← testBit_eq_nat, testBit_lor]
              cases testBit p1 k <;> cases testBit n1 k <;> cases testBit p2 k <;> cases testBit n2 k <;> rfl
        have hmg_valid : mg.1 ≤ maskAll ∧ mg.2 ≤ maskAll ∧ Nat.land mg.1 mg.2 = 0 ∧
            (∀ x ≤ 120, testBit (Nat.lor mg.1 mg.2) x = true →
              testBit (Nat.lor mergedM (Nat.lor uPos uNeg)) x = true) ∧
            (∃ t : ℝ,
              (∀ x ≤ 120, testBit mg.1 x = true → hwFn P s w (x : ℤ) - t ∈ S) ∧
              (∀ x ≤ 120, testBit mg.2 x = true → hwFn P s w (x : ℤ) + t ∈ S)) := by
          have hdisj_bits : ∀ x ≤ 120,
              ¬ (testBit p1 x = true ∧ testBit n1 x = true) ∧
              ¬ (testBit p2 x = true ∧ testBit n2 x = true) ∧
              ¬ ((testBit p1 x = true ∨ testBit n1 x = true) ∧ (testBit p2 x = true ∨ testBit n2 x = true)) :=
            fun x hx => ⟨(land_eq_zero_iff hp1 hn1).mp (beq_iff_eq.mpr hpn1) x hx,
              (land_eq_zero_iff hp2 hn2).mp (beq_iff_eq.mpr hpn2) x hx,
              fun ⟨h1, h2⟩ => (land_eq_zero_iff (lor_le_maskAll hp1 hn1) (lor_le_maskAll hp2 hn2)).mp
                (beq_iff_eq.mpr hdisj12) x hx ⟨by rw [testBit_lor, Bool.or_eq_true]; exact h1,
                  by rw [testBit_lor, Bool.or_eq_true]; exact h2⟩⟩
          unfold mg mergeTwoClasses
          split_ifs with hceq
          · have hceq' : c1 = c2 := beq_iff_eq.mp hceq
            have ht12_add : t1 + t2 ∈ S := by
              rw [hceq'] at ht12_mem
              rcases hc2_pm with rfl | rfl
              · simpa using ht12_mem
              · have := S.neg_mem ht12_mem; convert this using 1; ring
            refine ⟨lor_le_maskAll hp1 hn2, lor_le_maskAll hn1 hp2,
              beq_iff_eq.mp ((land_eq_zero_iff (lor_le_maskAll hp1 hn2) (lor_le_maskAll hn1 hp2)).mpr
                fun x hx ⟨h1, h2⟩ => by
                  rw [testBit_lor, Bool.or_eq_true] at h1 h2
                  obtain ⟨d1, d2, d12⟩ := hdisj_bits x hx
                  rcases h1 with a | a <;> rcases h2 with b | b
                  · exact d1 ⟨a, b⟩
                  · exact d12 ⟨Or.inl a, Or.inl b⟩
                  · exact d12 ⟨Or.inr b, Or.inr a⟩
                  · exact d2 ⟨b, a⟩),
              fun x hx h => by
                rw [testBit_lor, testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
                rcases h with (h | h) | (h | h)
                · exact h1sub x hx (by rw [testBit_lor, h]; rfl)
                · exact h2sub x hx (by rw [testBit_lor, h]; simp)
                · exact h1sub x hx (by rw [testBit_lor, h]; simp)
                · exact h2sub x hx (by rw [testBit_lor, h]; rfl),
              ⟨t1, fun x hx h => by
                  rw [testBit_lor, Bool.or_eq_true] at h
                  rcases h with h | h
                  · exact ht1p x hx h
                  · have := S.sub_mem (ht2n x hx h) ht12_add; convert this using 1; ring,
                fun x hx h => by
                  rw [testBit_lor, Bool.or_eq_true] at h
                  rcases h with h | h
                  · exact ht1n x hx h
                  · have := S.add_mem (ht2p x hx h) ht12_add; convert this using 1; ring⟩⟩
          · have hceq' : c1 = -c2 := by
              have hne : c1 ≠ c2 := fun h => hceq (beq_iff_eq.mpr h)
              rcases hc1_pm with rfl | rfl <;> rcases hc2_pm with rfl | rfl <;> omega
            have ht12_sub : t1 - t2 ∈ S := by
              rw [hceq'] at ht12_mem
              rcases hc2_pm with rfl | rfl
              · have := S.neg_mem ht12_mem; convert this using 1; ring
              · convert ht12_mem using 1; ring
            refine ⟨lor_le_maskAll hp1 hp2, lor_le_maskAll hn1 hn2,
              beq_iff_eq.mp ((land_eq_zero_iff (lor_le_maskAll hp1 hp2) (lor_le_maskAll hn1 hn2)).mpr
                fun x hx ⟨h1, h2⟩ => by
                  rw [testBit_lor, Bool.or_eq_true] at h1 h2
                  obtain ⟨d1, d2, d12⟩ := hdisj_bits x hx
                  rcases h1 with a | a <;> rcases h2 with b | b
                  · exact d1 ⟨a, b⟩
                  · exact d12 ⟨Or.inl a, Or.inr b⟩
                  · exact d12 ⟨Or.inr b, Or.inl a⟩
                  · exact d2 ⟨a, b⟩),
              fun x hx h => by
                rw [testBit_lor, testBit_lor, testBit_lor, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
                rcases h with (h | h) | (h | h)
                · exact h1sub x hx (by rw [testBit_lor, h]; rfl)
                · exact h2sub x hx (by rw [testBit_lor, h]; rfl)
                · exact h1sub x hx (by rw [testBit_lor, h]; simp)
                · exact h2sub x hx (by rw [testBit_lor, h]; simp),
              ⟨t1, fun x hx h => by
                  rw [testBit_lor, Bool.or_eq_true] at h
                  rcases h with h | h
                  · exact ht1p x hx h
                  · have := S.sub_mem (ht2p x hx h) ht12_sub; convert this using 1; ring,
                fun x hx h => by
                  rw [testBit_lor, Bool.or_eq_true] at h
                  rcases h with h | h
                  · exact ht1n x hx h
                  · have := S.add_mem (ht2n x hx h) ht12_sub; convert this using 1; ring⟩⟩
        refine ⟨hinv.rem_le, hinv.rem_sub_UA, lor_le_maskAll hinv.merged_le (lor_le_maskAll hup_le hun_le),
          ?_, hinv.outside_mem, ?_,
          List.Pairwise.cons (fun d hd => by rw [hmg_lor]; exact hdisjR d hd) hRest_pw, ?_⟩
        · intro x hx hxm
          rw [testBit_lor, Bool.or_eq_true] at hxm
          rcases hxm with hm | hu
          · exact hinv.merged_sub x hx hm
          · rw [testBit_lor, Bool.or_eq_true, testBit_maskSub hx, testBit_maskSub hx,
                Bool.and_eq_true, Bool.and_eq_true] at hu
            rcases hu with h1 | h2
            · exact hdp_sub x hx h1.1
            · exact hdn_sub x hx h2.1
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hmg_valid
          · obtain ⟨d1, d2, d3, d4, d5⟩ := hinv.cls_valid d (hRest_in d hd')
            exact ⟨d1, d2, d3, fun x hx h => by rw [testBit_lor, d4 x hx h]; rfl, d5⟩
        · intro x hx hxm
          rcases hcovM x hx hxm with hmg | ⟨d, hd, hxd⟩
          · exact ⟨mg, List.mem_cons_self .., by rwa [hmg_lor]⟩
          · exact ⟨d, List.mem_cons_of_mem _ hd, hxd⟩
    · cases happ

lemma killBitClass_sound {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {rem mergedM x : Nat} {classes : List (Nat × Nat)}
    (hinv : ClassInv P s S w rem mergedM classes) (hx : x ≤ 120) (hwx : hwFn P s w (x : ℤ) ∈ S) :
    let (r', m', c') := killBitClass rem mergedM classes x
    ClassInv P s S w r' m' c' := by
  unfold killBitClass
  dsimp only
  split_ifs with h0
  · exact hinv
  · have htx : testBit rem x = true := by
      have hne := (land_ne_zero_iff hinv.rem_le (shiftLeft_one_le_maskAll hx)).mp (by
        simp only [bne_iff_ne, ne_eq]; intro heq; apply h0; exact beq_iff_eq.mpr heq)
      obtain ⟨k, _, hkr, hkx⟩ := hne
      rw [testBit_shiftLeft_one_true] at hkx; subst hkx; exact hkr
    cases happ : applyEq rem mergedM classes (Nat.shiftLeft 1 x) 0 with
    | none => exact hinv
    | some st =>
      rcases st with ⟨r', m', c'⟩
      refine applyEq_sound hinv (shiftLeft_one_le_maskAll hx) (Nat.zero_le _) (by simp)
        (fun k _ hk => by rw [testBit_shiftLeft_one_true] at hk; subst hk; exact htx)
        (fun k _ hk => by simp [testBit_eq_nat] at hk)
        (by rw [sumMask_shiftLeft_one _ _ _ hx, sumMask_zero, sub_zero]; exact hwx) happ

lemma killMaskClasses_sound {P : Finset ℕ} {s : ℤ} {S : AddSubgroup ℝ} {w : ℕ → ℝ}
    {rem mergedM : Nat} {classes : List (Nat × Nat)} {xs : List Nat}
    (hinv : ClassInv P s S w rem mergedM classes)
    (hxs : ∀ x ∈ xs, x ≤ 120 ∧ hwFn P s w (x : ℤ) ∈ S) :
    let (r', m', c') := killMaskClasses rem mergedM classes xs
    ClassInv P s S w r' m' c' := by
  induction xs generalizing rem mergedM classes with
  | nil => exact hinv
  | cons x xs ih =>
    unfold killMaskClasses
    dsimp only
    obtain ⟨hx, hwx⟩ := hxs x (List.mem_cons_self ..)
    exact ih (killBitClass_sound hinv hx hwx) fun y hy => hxs y (List.mem_cons_of_mem _ hy)

end

end Gk04
