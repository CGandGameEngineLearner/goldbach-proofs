import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Nc03.MatrixBridge
import Conjectures.TriangleLogSaving.Nc03.LowerFastAll

namespace NC03Bridge
open Finset BigOperators NC03Core

lemma sc0_eq_zero_iff_sum_eq (m : Nat -> Real) (U : Finset Nat) (hU : U ⊆ D0) :
    sc0 m U = 0 ↔ 2 * (∑ x ∈ U, m x) = ∑ x ∈ D0, m x := by
  unfold sc0
  have he : ∀ x ∈ D0, (if x ∈ U then -m x else m x) = m x - 2 * (if x ∈ U then m x else 0) :=
    fun x _ => by split_ifs <;> ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, ← sum_filter,
      filter_mem_eq_inter, inter_eq_right.mpr hU]
  constructor <;> intro h <;> linarith

lemma sc0_compl_eq_neg (m : Nat -> Real) (U : Finset Nat) (hU : U ⊆ D0) :
    sc0 m (D0 \ U) = -sc0 m U := by
  unfold sc0
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : x ∈ U <;> simp [h, hx]

lemma bigStar_check_r_card (r : Nat) (hr : r ∈ replList) :
    (b0 r).card = 3 ∧
    let (a, b, c) := replPts r
    b0 r = ({a, b, c} : Finset Nat) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r < 175 := by
  simp only [replList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [b0], by simp [b0, replPts], by decide, by decide, by decide, by decide⟩

lemma bigStar_overlap_le_one : ∀ r ∈ replList,
    let (a, b, c) := replPts r
    ∀ p ∈ ({a, b, c} : Finset Nat),
      let (r', i0, i1, i2) := starRows p
      r' = r ∧
      ((b0 i0) ∩ ((b0 r).erase p)).card ≤ 1 ∧
      ((b0 i1) ∩ ((b0 r).erase p)).card ≤ 1 ∧
      ((b0 i2) ∩ ((b0 r).erase p)).card ≤ 1 ∧
      r ∉ ({i0, i1, i2} : Finset Nat) := by
  have hov : ∀ r i p : Nat, r < 175 -> i < 175 -> p < 171 ->
      ((rowList r).filter (fun x => x != p && (rowMask i).testBit x)).length ≤ 1 ->
      ((b0 i) ∩ ((b0 r).erase p)).card ≤ 1 := by
    intro r i p hr hi hp hlen
    have hsub : (b0 i) ∩ ((b0 r).erase p) ⊆
        ((rowList r).filter (fun x => x != p && (rowMask i).testBit x)).toFinset := by
      intro x hx
      rw [mem_inter, mem_erase] at hx
      have hxlt : x < 171 := mem_range.mp (b0_subset_D0 r hx.2.2)
      rw [List.mem_toFinset, List.mem_filter, ← List.mem_toFinset, rowList_toFinset_eq_b0 r hr]
      exact ⟨hx.2.2, by simp [hx.2.1, (b0_mem_iff_rowMask i x hi hxlt).mp hx.1]⟩
    exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen)
  have hchk : ∀ r ∈ replList,
      let (a, b, c) := replPts r
      ∀ p ∈ ({a, b, c} : Finset Nat),
        let (r', i0, i1, i2) := starRows p
        r' = r ∧ i0 < 175 ∧ i1 < 175 ∧ i2 < 175 ∧ p < 171 ∧
        ((rowList r).filter (fun x => x != p && (rowMask i0).testBit x)).length ≤ 1 ∧
        ((rowList r).filter (fun x => x != p && (rowMask i1).testBit x)).length ≤ 1 ∧
        ((rowList r).filter (fun x => x != p && (rowMask i2).testBit x)).length ≤ 1 ∧
        r ∉ ({i0, i1, i2} : Finset Nat) := by
    intro r hr
    simp only [replList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro p hp
      simp only [replPts, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
               by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro r hr p hp
  have hrlt : r < 175 := (bigStar_check_r_card r hr).2.2.2.2.2
  have hc := hchk r hr p hp
  exact ⟨hc.1, hov r _ p hrlt hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1,
    hov r _ p hrlt hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.1,
    hov r _ p hrlt hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2⟩

private lemma sep_bool_helper (D0 U : Finset Nat) (a b c : Nat)
    (aD : a ∈ D0) (bD : b ∈ D0) (cD : c ∈ D0)
    (va vb vc : Bool)
    (hnm : ¬ (va == vb && vb == vc) = true)
    (hae : va = decide (a ∈ U)) (hbe : vb = decide (b ∈ U)) (hce : vc = decide (c ∈ U)) :
    (if va != vb && va != vc then (if va then U else D0 \ U)
     else if vb != va && vb != vc then (if vb then U else D0 \ U)
     else (if vc then U else D0 \ U)) ∩ {a, b, c} =
    {if va != vb && va != vc then a else if vb != va && vb != vc then b else c} := by
  have aU : a ∈ U ↔ va = true := by rw [hae]; simp
  have bU : b ∈ U ↔ vb = true := by rw [hbe]; simp
  have cU : c ∈ U ↔ vc = true := by rw [hce]; simp
  have h0 : (false != false) = false := rfl
  have h1 : (false != true) = true := rfl
  have h2 : (true != false) = true := rfl
  have h3 : (true != true) = false := rfl
  cases va <;> cases vb <;> cases vc
  · exact absurd rfl hnm
  · simp only [h0, h1, h2, h3, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl⟩
      · exact absurd (aU.mp hx) (by decide)
      · exact absurd (bU.mp hx) (by decide)
      · rfl
    · rintro rfl; exact ⟨cU.mpr rfl, Or.inr (Or.inr rfl)⟩
  · simp only [h0, h1, h2, h3, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl⟩
      · exact absurd (aU.mp hx) (by decide)
      · rfl
      · exact absurd (cU.mp hx) (by decide)
    · rintro rfl; exact ⟨bU.mpr rfl, Or.inr (Or.inl rfl)⟩
  · simp only [h0, h1, h2, h3, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
    ext x; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hx⟩, rfl | rfl | rfl⟩
      · rfl
      · exact absurd (bU.mpr rfl) hx
      · exact absurd (cU.mpr rfl) hx
    · rintro rfl; exact ⟨⟨aD, fun ha => by cases aU.mp ha⟩, Or.inl rfl⟩
  · simp only [h0, h1, h2, h3, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl⟩
      · rfl
      · exact absurd (bU.mp hx) (by decide)
      · exact absurd (cU.mp hx) (by decide)
    · rintro rfl; exact ⟨aU.mpr rfl, Or.inl rfl⟩
  · simp only [h0, h1, h2, h3, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
    ext x; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hx⟩, rfl | rfl | rfl⟩
      · exact absurd (aU.mpr rfl) hx
      · rfl
      · exact absurd (cU.mpr rfl) hx
    · rintro rfl; exact ⟨⟨bD, fun hb => by cases bU.mp hb⟩, Or.inr (Or.inl rfl)⟩
  · simp only [h0, h1, h2, h3, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
    ext x; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hx⟩, rfl | rfl | rfl⟩
      · exact absurd (aU.mpr rfl) hx
      · exact absurd (bU.mpr rfl) hx
      · rfl
    · rintro rfl; exact ⟨⟨cD, fun hc => by cases cU.mp hc⟩, Or.inr (Or.inr rfl)⟩
  · exact absurd rfl hnm

private lemma not_mem_of_killmask (e r i0 i1 i2 : Nat) (he : e < 175)
    (hk : (full175 ^^^ ((1 <<< r) ||| (1 <<< i0) ||| (1 <<< i1) ||| (1 <<< i2))).testBit e = true) :
    e ∉ ({r, i0, i1, i2} : Finset Nat) := by
  have hf : full175.testBit e = true := by
    unfold full175
    rw [show (1 <<< 175) - 1 = 2 ^ 175 - 1 by simp [Nat.shiftLeft_eq],
        Nat.testBit_two_pow_sub_one]; simp [he]
  rw [Nat.testBit_xor, hf, Bool.true_xor] at hk
  have hb : ((1 <<< r) ||| (1 <<< i0) ||| (1 <<< i1) ||| (1 <<< i2)).testBit e = false := by
    cases h : ((1 <<< r) ||| (1 <<< i0) ||| (1 <<< i1) ||| (1 <<< i2)).testBit e <;> simp_all
  have hbit1 : ∀ t : Nat, (1 <<< t).testBit t = true := fun t => by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp only [Nat.testBit_or, hbit1, Bool.true_or, Bool.or_true] at hb; cases hb
  · rintro rfl; simp only [Nat.testBit_or, hbit1, Bool.true_or, Bool.or_true] at hb; cases hb
  · rintro rfl; simp only [Nat.testBit_or, hbit1, Bool.true_or, Bool.or_true] at hb; cases hb
  · rintro rfl; simp only [Nat.testBit_or, hbit1, Bool.true_or, Bool.or_true] at hb; cases hb

private lemma starKillMask_eq (p r i0 i1 i2 : Nat) (h : starRows p = (r, i0, i1, i2)) :
    starKillMask p = full175 ^^^ ((1 <<< r) ||| (1 <<< i0) ||| (1 <<< i1) ||| (1 <<< i2)) := by
  unfold starKillMask; rw [h]

private lemma rowMask_lt_2pow171 : ∀ k < 175, rowMask k < 2 ^ 171 := by
  have hc : rangeAll 175 (fun k => rowMask k < 2 ^ 171) = true := by decide +kernel
  intro k hk; simpa using (rangeAll_eq_true_iff 175 _).mp hc k hk

private lemma extract_y_helper (r i0 i1 i2 pm j Upm : Nat) (Up : Finset Nat)
    (hrlt : r < 175) (hi0lt : i0 < 28) (hi1lt : i1 < 28) (hi2lt : i2 < 28)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hfull_bit : ∀ x, full171S.testBit x = decide (x < 171))
    (hUpm_bit : ∀ x < 171, Upm.testBit x = decide (x ∈ Up))
    (hj : j < 175) (h0 : j = i0 ∨ j = i1 ∨ j = i2)
    (hpm : pm &&& (full171S ^^^ Upm) ≠ 0)
    (hdef : pm = (rowMask j) &&& (full171S ^^^ (rowMask r ||| (if j = i0 then rowMask i1 ||| rowMask i2 else if j = i1 then rowMask i0 ||| rowMask i2 else rowMask i0 ||| rowMask i1)))) :
    ∃ y < 171, y ∈ b0 j ∧ y ∉ Up ∧ y ∉ b0 r ∧
      (j ≠ i0 -> y ∉ b0 i0) ∧ (j ≠ i1 -> y ∉ b0 i1) ∧ (j ≠ i2 -> y ∉ b0 i2) := by
  have hbit_ne : ∀ n, n ≠ 0 -> ∃ x, n.testBit x = true := by
    intro n hn; by_contra h; push Not at h; apply hn; apply Nat.eq_of_testBit_eq
    intro x; rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (h x)
  obtain ⟨y, hyb⟩ := hbit_ne _ hpm
  rw [Nat.testBit_and, Nat.testBit_xor, hdef, Nat.testBit_and, Nat.testBit_xor, hfull_bit,
      Bool.and_eq_true, Bool.and_eq_true] at hyb
  have hylt : y < 171 := by
    by_contra hge
    have hrow0 : (rowMask j).testBit y = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (rowMask_lt_2pow171 j hj) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hrow0] at hyb; cases hyb.1.1
  have hnot_or : (rowMask r ||| (if j = i0 then rowMask i1 ||| rowMask i2 else if j = i1 then rowMask i0 ||| rowMask i2 else rowMask i0 ||| rowMask i1)).testBit y = false := by
    have h := hyb.1.2; rw [decide_eq_true hylt, Bool.true_xor] at h
    cases hb : (rowMask r ||| _).testBit y <;> simp_all
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hnot_or
  refine ⟨y, hylt, (b0_mem_iff_rowMask j y hj hylt).mpr hyb.1.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro hyU
    have h := hyb.2; rw [decide_eq_true hylt, hUpm_bit y hylt, decide_eq_true hyU] at h; cases h
  · rw [b0_mem_iff_rowMask r y hrlt hylt, hnot_or.1]; decide
  · intro hne; rw [b0_mem_iff_rowMask i0 y (by omega) hylt]
    rcases h0 with rfl | rfl | rfl
    · exact absurd rfl hne
    · have h := hnot_or.2; rw [if_neg h01.symm, if_pos rfl, Nat.testBit_or, Bool.or_eq_false_iff] at h
      rw [h.1]; decide
    · have h := hnot_or.2; rw [if_neg h02.symm, if_neg h12.symm, Nat.testBit_or, Bool.or_eq_false_iff] at h
      rw [h.1]; decide
  · intro hne; rw [b0_mem_iff_rowMask i1 y (by omega) hylt]
    rcases h0 with rfl | rfl | rfl
    · have h := hnot_or.2; rw [if_pos rfl, Nat.testBit_or, Bool.or_eq_false_iff] at h
      rw [h.1]; decide
    · exact absurd rfl hne
    · have h := hnot_or.2; rw [if_neg h02.symm, if_neg h12.symm, Nat.testBit_or, Bool.or_eq_false_iff] at h
      rw [h.2]; decide
  · intro hne; rw [b0_mem_iff_rowMask i2 y (by omega) hylt]
    rcases h0 with rfl | rfl | rfl
    · have h := hnot_or.2; rw [if_pos rfl, Nat.testBit_or, Bool.or_eq_false_iff] at h
      rw [h.2]; decide
    · have h := hnot_or.2; rw [if_neg h01.symm, if_pos rfl, Nat.testBit_or, Bool.or_eq_false_iff] at h
      rw [h.2]; decide
    · exact absurd rfl hne

lemma bigStar_not_works (e : Nat) (heI : e ∈ I0) (U : Finset Nat) (hU : U ⊆ D0)
    (r : Nat) (hr : r ∈ replList)
    (hkill : ((killedByRepl (U.sum (fun x => 2 ^ x)) r).testBit e) = true)
    (hUmask : ∀ x < 171, (U.sum (fun k => 2 ^ k)).testBit x = decide (x ∈ U)) :
    ¬ (∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
        (∀ i ∈ I0.erase e, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
        sc0 w U ^ 2 = sc0 v U ^ 2 -> ∀ i ∈ D0, w i = v i) := by
  let um := U.sum (fun k => 2 ^ k)
  change (killedByRepl um r).testBit e = true at hkill
  have ⟨hrcard, hreq, hab, hac, hbc, hrlt⟩ := bigStar_check_r_card r hr
  set a := (replPts r).1
  set b := (replPts r).2.1
  set c := (replPts r).2.2
  have hrc : b0 r = {a, b, c} := hreq
  have hsdef : ∀ p, p ∈ ({a, b, c} : Finset Nat) -> checkStarDef p = true := by
    intro p hp
    have := List.all_eq_true.mp h_starDefs r hr
    simp only [Bool.and_eq_true] at this
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact this.1.1
    · exact this.1.2
    · exact this.2
  unfold killedByRepl at hkill
  by_cases hmono : (um.testBit (replPts r).1 == um.testBit (replPts r).2.1 &&
                    um.testBit (replPts r).2.1 == um.testBit (replPts r).2.2) = true
  · simp only [hmono, ite_true, Nat.zero_testBit, Bool.false_eq_true] at hkill
  · simp only [hmono, Bool.false_eq_true, ite_false] at hkill
    change ((let (p, Up) :=
      if (um.testBit a != um.testBit b && um.testBit a != um.testBit c) then (a, if um.testBit a then um else full171S ^^^ um)
      else if (um.testBit b != um.testBit a && um.testBit b != um.testBit c) then (b, if um.testBit b then um else full171S ^^^ um)
      else (c, if um.testBit c then um else full171S ^^^ um)
      let cUp := full171S ^^^ Up
      if (Up &&& (full171S ^^^ starUnion p) != 0) &&
         (starPriv0 p &&& cUp != 0) &&
         (starPriv1 p &&& cUp != 0) &&
         (starPriv2 p &&& cUp != 0)
      then starKillMask p else 0).testBit e = true) at hkill
    set ba := um.testBit a
    set bb := um.testBit b
    set bc := um.testBit c
    set p := if ba != bb && ba != bc then a else if bb != ba && bb != bc then b else c
    set Up := if ba != bb && ba != bc then (if ba then U else D0 \ U)
              else if bb != ba && bb != bc then (if bb then U else D0 \ U)
              else (if bc then U else D0 \ U)
    set Upm := if ba != bb && ba != bc then (if ba then um else full171S ^^^ um)
               else if bb != ba && bb != bc then (if bb then um else full171S ^^^ um)
               else (if bc then um else full171S ^^^ um)
    have hkill' :
        ((if (Upm &&& (full171S ^^^ starUnion p) != 0) &&
             (starPriv0 p &&& (full171S ^^^ Upm) != 0) &&
             (starPriv1 p &&& (full171S ^^^ Upm) != 0) &&
             (starPriv2 p &&& (full171S ^^^ Upm) != 0)
          then starKillMask p else 0).testBit e = true) := by
      convert hkill using 2
      by_cases h1 : ba != bb && ba != bc
      · simp [h1, p, Upm]
      · by_cases h2 : bb != ba && bb != bc <;> simp [h1, h2, p, Upm]
    by_cases hcond :
        (Upm &&& (full171S ^^^ starUnion p) != 0) &&
        (starPriv0 p &&& (full171S ^^^ Upm) != 0) &&
        (starPriv1 p &&& (full171S ^^^ Upm) != 0) &&
        (starPriv2 p &&& (full171S ^^^ Upm) != 0)
    · simp only [hcond, ite_true] at hkill'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      obtain ⟨⟨⟨hqne, hy0ne⟩, hy1ne⟩, hy2ne⟩ := hcond
      have hp_mem : p ∈ b0 r := by
        rw [hrc]; dsimp only [p]; split_ifs <;> simp
      have hp_lt : p < 171 := mem_range.mp (b0_subset_D0 r hp_mem)
      have hUp_sub : Up ⊆ D0 := by
        dsimp only [Up]; split_ifs <;> first | exact hU | exact sdiff_subset
      have hfull_bit : ∀ x, full171S.testBit x = decide (x < 171) := fun x => by
        unfold full171S
        have : (1 <<< 171) - 1 = 2 ^ 171 - 1 := by simp [Nat.shiftLeft_eq]
        rw [this, Nat.testBit_two_pow_sub_one]
      have hcompl_bit : ∀ x < 171, (full171S ^^^ um).testBit x = decide (x ∈ D0 \ U) := by
        intro x hx
        rw [Nat.testBit_xor, hfull_bit x, hUmask x hx]
        simp only [hx, decide_true, Bool.true_xor, mem_sdiff, D0, mem_range, true_and]
        by_cases hxU : x ∈ U <;> simp [hxU]
      have hUpm_bit : ∀ x < 171, Upm.testBit x = decide (x ∈ Up) := by
        intro x hx
        dsimp only [Upm, Up]
        split_ifs
        · exact hUmask x hx
        · exact hcompl_bit x hx
        · exact hUmask x hx
        · exact hcompl_bit x hx
        · exact hUmask x hx
        · exact hcompl_bit x hx
      have hsep : Up ∩ b0 r = {p} := by
        have ha_lt : a < 171 := mem_range.mp (b0_subset_D0 r (by rw [hrc]; simp))
        have hb_lt : b < 171 := mem_range.mp (b0_subset_D0 r (by rw [hrc]; simp))
        have hc_lt : c < 171 := mem_range.mp (b0_subset_D0 r (by rw [hrc]; simp))
        rw [hrc]
        exact sep_bool_helper D0 U a b c (mem_range.mpr ha_lt) (mem_range.mpr hb_lt) (mem_range.mpr hc_lt)
          ba bb bc hmono (hUmask a ha_lt) (hUmask b hb_lt) (hUmask c hc_lt)
      have hp_in : p ∈ ({a, b, c} : Finset Nat) := by rwa [← hrc]
      have hsd := hsdef p hp_in
      have ⟨hr_eq, hov0, hov1, hov2, hr_notin⟩ := bigStar_overlap_le_one r hr p hp_in
      set i0 := (starRows p).2.1
      set i1 := (starRows p).2.2.1
      set i2 := (starRows p).2.2.2
      have hsd' :
          i0 < 28 ∧ i1 < 28 ∧ i2 < 28 ∧
          i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
          (rowMask r).testBit p = true ∧
          (rowMask i0).testBit p = true ∧
          (rowMask i1).testBit p = true ∧
          (rowMask i2).testBit p = true ∧
          starUnion p = (rowMask r ||| rowMask i0 ||| rowMask i1 ||| rowMask i2) ∧
          starPriv0 p = (rowMask i0 &&& (full171S ^^^ (rowMask r ||| rowMask i1 ||| rowMask i2))) ∧
          starPriv1 p = (rowMask i1 &&& (full171S ^^^ (rowMask r ||| rowMask i0 ||| rowMask i2))) ∧
          starPriv2 p = (rowMask i2 &&& (full171S ^^^ (rowMask r ||| rowMask i0 ||| rowMask i1))) := by
        unfold checkStarDef at hsd
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hsd
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, _⟩, _⟩, _⟩ := hsd
        exact ⟨c1, c2, c3, c4, c5, c6, hr_eq ▸ c7, c8, c9, c10, hr_eq ▸ c11, hr_eq ▸ c12, hr_eq ▸ c13, hr_eq ▸ c14⟩
      obtain ⟨hi0lt, hi1lt, hi2lt, h01, h02, h12, hpr, hp0, hp1, hp2, hun, hpr0, hpr1, hpr2⟩ := hsd'
      have he_notin : e ∉ ({r, i0, i1, i2} : Finset Nat) := by
        have hk1 := starKillMask_eq p r i0 i1 i2 (Prod.ext hr_eq rfl)
        rw [hk1] at hkill'
        exact not_mem_of_killmask e r i0 i1 i2 (mem_range.mp heI) hkill'
      have hbit_ne : ∀ n, n ≠ 0 -> ∃ x, n.testBit x = true := by
        intro n hn; by_contra h; push Not at h; apply hn; apply Nat.eq_of_testBit_eq
        intro x; rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (h x)
      obtain ⟨q, hqbit⟩ := hbit_ne _ hqne
      have hq_lt : q < 171 := by
        rw [Nat.testBit_and, Nat.testBit_xor, hfull_bit, Bool.and_eq_true] at hqbit
        by_contra hge
        have hr0 : (rowMask r).testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (rowMask_lt_2pow171 r hrlt) (Nat.pow_le_pow_right (by decide) (by omega)))
        have hi00 : (rowMask i0).testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (rowMask_lt_2pow171 i0 (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))
        have hi10 : (rowMask i1).testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (rowMask_lt_2pow171 i1 (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))
        have hi20 : (rowMask i2).testBit q = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (rowMask_lt_2pow171 i2 (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))
        have hsu0 : (starUnion p).testBit q = false := by
          rw [hun]; simp only [Nat.testBit_or, hr0, hi00, hi10, hi20, Bool.false_or]
        rw [decide_eq_false hge, hsu0] at hqbit; cases hqbit.2
      have hq_Up : q ∈ Up := by
        rw [Nat.testBit_and, Bool.and_eq_true, hUpm_bit q hq_lt, decide_eq_true_eq] at hqbit
        exact hqbit.1
      have hq_not_un : q ∉ b0 r ∧ q ∉ b0 i0 ∧ q ∉ b0 i1 ∧ q ∉ b0 i2 := by
        rw [Nat.testBit_and, Nat.testBit_xor, hun, hfull_bit, decide_eq_true hq_lt,
            Bool.true_xor, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_or,
            Nat.testBit_or, Nat.testBit_or, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
            Bool.or_eq_false_iff] at hqbit
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [b0_mem_iff_rowMask r q hrlt hq_lt, hqbit.2.1.1.1]; decide
        · rw [b0_mem_iff_rowMask i0 q (by omega) hq_lt, hqbit.2.1.1.2]; decide
        · rw [b0_mem_iff_rowMask i1 q (by omega) hq_lt, hqbit.2.1.2]; decide
        · rw [b0_mem_iff_rowMask i2 q (by omega) hq_lt, hqbit.2.2]; decide
      obtain ⟨y0, hy0lt, hy0_0, hy0_notUp, hy0_notr, _, hy0_not1, hy0_not2⟩ :=
        extract_y_helper r i0 i1 i2 (starPriv0 p) i0 Upm Up hrlt hi0lt hi1lt hi2lt h01 h02 h12
          hfull_bit hUpm_bit (by omega) (Or.inl rfl) hy0ne (by simpa [Nat.or_assoc] using hpr0)
      obtain ⟨y1, hy1lt, hy1_1, hy1_notUp, hy1_notr, hy1_not0, _, hy1_not2⟩ :=
        extract_y_helper r i0 i1 i2 (starPriv1 p) i1 Upm Up hrlt hi0lt hi1lt hi2lt h01 h02 h12
          hfull_bit hUpm_bit (by omega) (Or.inr (Or.inl rfl)) hy1ne (by simp [h01.symm]; simpa [Nat.or_assoc] using hpr1)
      obtain ⟨y2, hy2lt, hy2_2, hy2_notUp, hy2_notr, hy2_not0, hy2_not1, _⟩ :=
        extract_y_helper r i0 i1 i2 (starPriv2 p) i2 Upm Up hrlt hi0lt hi1lt hi2lt h01 h02 h12
          hfull_bit hUpm_bit (by omega) (Or.inr (Or.inr rfl)) hy2ne (by simp [h02.symm, h12.symm]; simpa [Nat.or_assoc] using hpr2)
      have hy01 : y0 ≠ y1 := fun h => hy0_not1 h01 (h ▸ hy1_1)
      have hy02 : y0 ≠ y2 := fun h => hy0_not2 h02 (h ▸ hy2_2)
      have hy12 : y1 ≠ y2 := fun h => hy1_not2 h12 (h ▸ hy2_2)
      have hp_Up : p ∈ Up := by
        have := mem_singleton_self p; rw [← hsep] at this; exact (mem_inter.mp this).1
      have hp_not_ys : p ≠ y0 ∧ p ≠ y1 ∧ p ≠ y2 :=
        ⟨fun h => hy0_notUp (h ▸ hp_Up), fun h => hy1_notUp (h ▸ hp_Up), fun h => hy2_notUp (h ▸ hp_Up)⟩
      have hq_not_ys : q ≠ y0 ∧ q ≠ y1 ∧ q ≠ y2 :=
        ⟨fun h => hy0_notUp (h ▸ hq_Up), fun h => hy1_notUp (h ▸ hq_Up), fun h => hy2_notUp (h ▸ hq_Up)⟩
      have hpq : p ≠ q := fun h => hq_not_un.1 (h ▸ hp_mem)
      let rOther := (b0 r).erase p
      have hrOther_sub_notUp : rOther ⊆ D0 \ Up := by
        intro x hx
        have hxr : x ∈ b0 r := mem_of_mem_erase hx
        have hxp : x ≠ p := ne_of_mem_erase hx
        refine mem_sdiff.mpr ⟨b0_subset_D0 r hxr, fun hxUp => hxp ?_⟩
        have : x ∈ Up ∩ b0 r := mem_inter.mpr ⟨hxUp, hxr⟩
        rw [hsep] at this; exact mem_singleton.mp this
      let baseW (x : Nat) : Real := if x ∈ rOther then 500 else 1
      have hrest_lt : ∀ j : Nat, j = i0 ∨ j = i1 ∨ j = i2 ->
          ∀ y : Nat, y ∈ b0 j -> y ∉ b0 r -> y ≠ p ->
            (∑ x ∈ ((b0 j).erase p).erase y, baseW x) < 1000 := by
        intro j hj y _ _ _
        have hsub : ((b0 j).erase p).erase y ⊆ D0 :=
          (erase_subset _ _).trans ((erase_subset _ _).trans (b0_subset_D0 j))
        have hsplit : ∑ x ∈ ((b0 j).erase p).erase y, baseW x =
            (((b0 j).erase p).erase y).card +
              499 * ((((b0 j).erase p).erase y) ∩ rOther).card := by
          dsimp only [baseW]
          have he : ∀ x ∈ ((b0 j).erase p).erase y,
              (if x ∈ rOther then (500 : Real) else 1) = 1 + 499 * (if x ∈ rOther then 1 else 0) :=
            fun x _ => by split_ifs <;> ring
          rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
              ← mul_sum, sum_boole, filter_mem_eq_inter]
        rw [hsplit]
        have hc1 : (((b0 j).erase p).erase y).card ≤ 171 :=
          (card_le_card hsub).trans (by simp [D0])
        have hc2 : ((((b0 j).erase p).erase y) ∩ rOther).card ≤ 1 := by
          refine (card_le_card (inter_subset_inter_right ((erase_subset _ _).trans (erase_subset _ _)))).trans ?_
          rcases hj with rfl | rfl | rfl
          · exact hov0
          · exact hov1
          · exact hov2
        have h1R : ((((b0 j).erase p).erase y).card : Real) ≤ 171 := by exact_mod_cast hc1
        have h2R : (((((b0 j).erase p).erase y) ∩ rOther).card : Real) ≤ 1 := by exact_mod_cast hc2
        linarith
      let wy0 : Real := 1000 - ∑ x ∈ ((b0 i0).erase p).erase y0, baseW x
      let wy1 : Real := 1000 - ∑ x ∈ ((b0 i1).erase p).erase y1, baseW x
      let wy2 : Real := 1000 - ∑ x ∈ ((b0 i2).erase p).erase y2, baseW x
      have hwy0 : 0 < wy0 := by linarith [hrest_lt i0 (Or.inl rfl) y0 hy0_0 hy0_notr hp_not_ys.1.symm]
      have hwy1 : 0 < wy1 := by linarith [hrest_lt i1 (Or.inr (Or.inl rfl)) y1 hy1_1 hy1_notr hp_not_ys.2.1.symm]
      have hwy2 : 0 < wy2 := by linarith [hrest_lt i2 (Or.inr (Or.inr rfl)) y2 hy2_2 hy2_notr hp_not_ys.2.2.symm]
      let wq : Real := 1000 - (((Up.erase p).erase q).card : Real)
      have hwq : 0 < wq := by
        have hc : ((Up.erase p).erase q).card ≤ 171 :=
          (card_le_card ((erase_subset _ _).trans ((erase_subset _ _).trans hUp_sub))).trans (by simp [D0])
        have hcR : (((Up.erase p).erase q).card : Real) ≤ 171 := by exact_mod_cast hc
        linarith
      let m0 (x : Nat) : Real :=
        if x = y0 then wy0 else if x = y1 then wy1 else if x = y2 then wy2
        else if x = q then wq else baseW x
      let wp : Real := (∑ x ∈ D0 \ Up, m0 x) - 1000
      have hwp : 0 < wp := by
        have hrOther_sum : ∑ x ∈ rOther, m0 x = 1000 := by
          have he : ∀ x ∈ rOther, m0 x = 500 := by
            intro x hx
            have hnotr : x ∈ b0 r := mem_of_mem_erase hx
            have hxq : x ≠ q := fun h => hq_not_un.1 (h ▸ hnotr)
            have hx0 : x ≠ y0 := fun h => hy0_notr (h ▸ hnotr)
            have hx1 : x ≠ y1 := fun h => hy1_notr (h ▸ hnotr)
            have hx2 : x ≠ y2 := fun h => hy2_notr (h ▸ hnotr)
            simp [m0, hx0, hx1, hx2, hxq, baseW, hx]
          rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
          have : rOther.card = 2 := by rw [card_erase_of_mem hp_mem, hrcard]
          rw [this]; norm_num
        have hy0_mem : y0 ∈ (D0 \ Up) \ rOther :=
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr hy0lt, hy0_notUp⟩, fun h => hy0_notr (mem_of_mem_erase h)⟩
        have hpos_m0 : ∀ x ∈ D0 \ Up, 0 ≤ m0 x := fun x _ => by
          dsimp only [m0]
          split_ifs
          · exact hwy0.le
          · exact hwy1.le
          · exact hwy2.le
          · exact hwq.le
          · dsimp only [baseW]; split_ifs <;> norm_num
        have hsum_ge : ∑ x ∈ rOther, m0 x + m0 y0 ≤ ∑ x ∈ D0 \ Up, m0 x := by
          have hsub : insert y0 rOther ⊆ D0 \ Up :=
            insert_subset (mem_sdiff.mp hy0_mem).1 hrOther_sub_notUp
          have := sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hpos_m0 x hx)
          rw [sum_insert (mem_sdiff.mp hy0_mem).2] at this; linarith
        have hmy0 : m0 y0 = wy0 := by simp [m0]
        linarith
      let m (x : Nat) : Real := if x = p then wp else m0 x
      have hmPos : ∀ x ∈ D0, 0 < m x := fun x _ => by
        dsimp only [m]
        split_ifs
        · exact hwp
        · dsimp only [m0]
          split_ifs
          · exact hwy0
          · exact hwy1
          · exact hwy2
          · exact hwq
          · dsimp only [baseW]; split_ifs <;> norm_num
      have hUp_sum : ∑ x ∈ Up, m x = wp + 1000 := by
        rw [← add_sum_erase _ _ hp_Up]
        have hmp : m p = wp := by simp [m]
        rw [hmp, ← add_sum_erase _ _ (mem_erase.mpr ⟨hpq.symm, hq_Up⟩)]
        have hmq : m q = wq := by simp [m, hpq.symm, m0, hq_not_ys.1, hq_not_ys.2.1, hq_not_ys.2.2]
        rw [hmq]
        have hrest : ∀ x ∈ (Up.erase p).erase q, m x = 1 := by
          intro x hx
          have hxUp : x ∈ Up := mem_of_mem_erase (mem_of_mem_erase hx)
          have hxp : x ≠ p := ne_of_mem_erase (mem_of_mem_erase hx)
          have hxq : x ≠ q := ne_of_mem_erase hx
          have hx0 : x ≠ y0 := fun h => hy0_notUp (h ▸ hxUp)
          have hx1 : x ≠ y1 := fun h => hy1_notUp (h ▸ hxUp)
          have hx2 : x ≠ y2 := fun h => hy2_notUp (h ▸ hxUp)
          have hxr : x ∉ rOther := fun h => (mem_sdiff.mp (hrOther_sub_notUp h)).2 hxUp
          simp [m, hxp, m0, hx0, hx1, hx2, hxq, baseW, hxr]
        rw [sum_congr rfl hrest, sum_const, nsmul_eq_mul, mul_one]; dsimp only [wq]; ring
      have hD0_sum : ∑ x ∈ D0, m x = 2 * (wp + 1000) := by
        have hsp : ∑ x ∈ D0, m x = ∑ x ∈ Up, m x + ∑ x ∈ D0 \ Up, m x := by
          rw [← sum_sdiff hUp_sub, add_comm]
        rw [hsp, hUp_sum]
        have hc : ∑ x ∈ D0 \ Up, m x = ∑ x ∈ D0 \ Up, m0 x :=
          sum_congr rfl fun x hx => by simp [m, show x ≠ p from fun h => (mem_sdiff.mp hx).2 (h ▸ hp_Up)]
        rw [hc]; dsimp only [wp]; ring
      have hU_eq : sc0 m U = 0 := by
        have hUp0 : sc0 m Up = 0 := (sc0_eq_zero_iff_sum_eq m Up hUp_sub).mpr (by rw [hUp_sum, hD0_sum])
        have hUp_or : Up = U ∨ Up = D0 \ U := by
          dsimp only [Up]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
        rcases hUp_or with heq | heq
        · rwa [heq] at hUp0
        · rw [heq, sc0_compl_eq_neg m U hU] at hUp0; exact neg_eq_zero.mp hUp0
      have hr_eq0 : sc0 m (b0 r) = 0 := by
        rw [sc0_eq_zero_iff_sum_eq m (b0 r) (b0_subset_D0 r), hD0_sum, ← add_sum_erase _ _ hp_mem]
        have hmp : m p = wp := by dsimp only [m]; exact if_pos rfl
        rw [hmp]
        have hro : ∀ x ∈ (b0 r).erase p, m x = 500 := by
          intro x hx
          have hxr : x ∈ b0 r := mem_of_mem_erase hx
          have hxp : x ≠ p := ne_of_mem_erase hx
          have hxq : x ≠ q := fun h => hq_not_un.1 (h ▸ hxr)
          have hx0 : x ≠ y0 := fun h => hy0_notr (h ▸ hxr)
          have hx1 : x ≠ y1 := fun h => hy1_notr (h ▸ hxr)
          have hx2 : x ≠ y2 := fun h => hy2_notr (h ▸ hxr)
          dsimp only [m, m0, baseW]
          rw [if_neg hxp, if_neg hx0, if_neg hx1, if_neg hx2, if_neg hxq, if_pos hx]
        rw [sum_congr rfl hro, sum_const, nsmul_eq_mul]
        have : ((b0 r).erase p).card = 2 := by rw [card_erase_of_mem hp_mem, hrcard]
        rw [this]; ring
      have hbi_eq0 : ∀ (j y : Nat) (wy : Real),
          (j = i0 ∧ y = y0 ∧ wy = wy0) ∨ (j = i1 ∧ y = y1 ∧ wy = wy1) ∨ (j = i2 ∧ y = y2 ∧ wy = wy2) ->
          sc0 m (b0 j) = 0 := by
        intro j y wy hcase
        rw [sc0_eq_zero_iff_sum_eq m (b0 j) (b0_subset_D0 j), hD0_sum]
        have hpj : p ∈ b0 j := by
          rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · exact (b0_mem_iff_rowMask i0 p (by omega) hp_lt).mpr hp0
          · exact (b0_mem_iff_rowMask i1 p (by omega) hp_lt).mpr hp1
          · exact (b0_mem_iff_rowMask i2 p (by omega) hp_lt).mpr hp2
        have hyj : y ∈ (b0 j).erase p := mem_erase.mpr (by
          rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · exact ⟨hp_not_ys.1.symm, hy0_0⟩
          · exact ⟨hp_not_ys.2.1.symm, hy1_1⟩
          · exact ⟨hp_not_ys.2.2.symm, hy2_2⟩)
        rw [← add_sum_erase _ _ hpj, ← add_sum_erase _ _ hyj]
        have hmp : m p = wp := by dsimp only [m]; exact if_pos rfl
        have hmy : m y = wy := by
          rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
          · dsimp only [m, m0]; rw [if_neg hp_not_ys.1.symm, if_pos rfl]
          · dsimp only [m, m0]; rw [if_neg hp_not_ys.2.1.symm, if_neg hy01.symm, if_pos rfl]
          · dsimp only [m, m0]; rw [if_neg hp_not_ys.2.2.symm, if_neg hy02.symm, if_neg hy12.symm, if_pos rfl]
        have hrest : ∀ x ∈ ((b0 j).erase p).erase y, m x = baseW x := by
          intro x hx
          have hxj : x ∈ b0 j := mem_of_mem_erase (mem_of_mem_erase hx)
          have hxp : x ≠ p := ne_of_mem_erase (mem_of_mem_erase hx)
          have hxy : x ≠ y := ne_of_mem_erase hx
          have hxq : x ≠ q := by
            rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
            · exact fun h => hq_not_un.2.1 (h ▸ hxj)
            · exact fun h => hq_not_un.2.2.1 (h ▸ hxj)
            · exact fun h => hq_not_un.2.2.2 (h ▸ hxj)
          have hx0 : x ≠ y0 := by
            rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hxy
            · exact fun h => hy0_not1 h01 (h ▸ hxj)
            · exact fun h => hy0_not2 h02 (h ▸ hxj)
          have hx1 : x ≠ y1 := by
            rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact fun h => hy1_not0 h01.symm (h ▸ hxj)
            · exact hxy
            · exact fun h => hy1_not2 h12 (h ▸ hxj)
          have hx2 : x ≠ y2 := by
            rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact fun h => hy2_not0 h02.symm (h ▸ hxj)
            · exact fun h => hy2_not1 h12.symm (h ▸ hxj)
            · exact hxy
          dsimp only [m, m0]
          rw [if_neg hxp, if_neg hx0, if_neg hx1, if_neg hx2, if_neg hxq]
        rw [hmp, hmy, sum_congr rfl hrest]
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> dsimp only [wy0, wy1, wy2] <;> ring
      let S : Finset Nat := {r, i0, i1, i2}
      have hSsub : S ⊆ I0 := by
        intro z hz; simp only [S, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> exact mem_range.mpr (by omega)
      have hScard : S.card = 4 := by
        have hr_no : r ≠ i0 ∧ r ≠ i1 ∧ r ≠ i2 := by
          simp only [mem_insert, mem_singleton, not_or] at hr_notin; exact hr_notin
        have hn1 : r ∉ ({i0, i1, i2} : Finset Nat) := hr_notin
        have hn2 : i0 ∉ ({i1, i2} : Finset Nat) := by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h01, h02⟩
        have hn3 : i1 ∉ ({i2} : Finset Nat) := by simp only [mem_singleton]; exact h12
        show ({r, i0, i1, i2} : Finset Nat).card = 4
        rw [card_insert_of_notMem hn1, card_insert_of_notMem hn2, card_insert_of_notMem hn3, card_singleton]
      exact refutation_from_m e heI U S hSsub hScard he_notin m hmPos
        (fun z hz => by
          simp only [S, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hr_eq0
          · exact hbi_eq0 i0 y0 wy0 (Or.inl ⟨rfl, rfl, rfl⟩)
          · exact hbi_eq0 i1 y1 wy1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · exact hbi_eq0 i2 y2 wy2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
        hU_eq
    · have hf : ((Upm &&& (full171S ^^^ starUnion p) != 0) &&
            (starPriv0 p &&& (full171S ^^^ Upm) != 0) &&
            (starPriv1 p &&& (full171S ^^^ Upm) != 0) &&
            (starPriv2 p &&& (full171S ^^^ Upm) != 0)) = false := by
        cases hb : (Upm &&& (full171S ^^^ starUnion p) != 0) &&
            (starPriv0 p &&& (full171S ^^^ Upm) != 0) &&
            (starPriv1 p &&& (full171S ^^^ Upm) != 0) &&
            (starPriv2 p &&& (full171S ^^^ Upm) != 0) <;> simp_all
      rw [hf] at hkill'; simp at hkill'

end NC03Bridge
