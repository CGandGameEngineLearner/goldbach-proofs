import Conjectures.TriangleLogSaving.Oa01.P1

open Finset

namespace WOa01

abbrev encB (U : Finset ℕ) : Prop := (U ∩ A).card % 2 = 0 ∧ (U ∩ B).card % 2 = 0

def splitB (H : Finset ℕ) (a : ℕ) : Finset (Finset ℕ) :=
  H.powerset.filter fun U => a ∈ U ∧ 2 ≤ U.card ∧ U.card ≤ 7 ∧
    2 ≤ (H \ U).card ∧ (H \ U).card ≤ 7 ∧ encB U ∧ encB (H \ U)

def encL (U : List ℕ) : Bool :=
  ((U.filter (AL.contains ·)).length % 2 == 0) &&
  ((U.filter (BL.contains ·)).length % 2 == 0)

def splitPredL (H : List ℕ) (a : ℕ) (U : List ℕ) : Bool :=
  let V := H.filter (fun x => !U.contains x)
  U.contains a && (2 ≤ U.length) && (U.length ≤ 7) &&
    (2 ≤ V.length) && (V.length ≤ 7) && encL U && encL V

set_option maxHeartbeats 80000000 in
lemma H_eqs : r0 94 ∪ r0 95 = H1 ∧ r0 138 ∪ r0 140 = H2 ∧ r0 175 ∪ r0 176 = H3 := by decide +kernel
set_option maxHeartbeats 80000000 in
lemma AB_toFinset : AL.toFinset = A ∧ BL.toFinset = B := ⟨rfl, rfl⟩
set_option maxHeartbeats 80000000 in
lemma H_nodup : H1L.Nodup ∧ H2L.Nodup ∧ H3L.Nodup := by decide +kernel
set_option maxHeartbeats 80000000 in
lemma split_list_eqs :
    ((H1L.sublists.filter (splitPredL H1L 19)).all (S1L.contains) = true ∧
     S1L.all ((H1L.sublists.filter (splitPredL H1L 19)).contains) = true) ∧
    ((H2L.sublists.filter (splitPredL H2L 24)).all (S2L.contains) = true ∧
     S2L.all ((H2L.sublists.filter (splitPredL H2L 24)).contains) = true) ∧
    ((H3L.sublists.filter (splitPredL H3L 7)).all (S3L.contains) = true ∧
     S3L.all ((H3L.sublists.filter (splitPredL H3L 7)).contains) = true) := by decide +kernel
set_option maxHeartbeats 80000000 in
lemma split_cards : S1F.card = 59 ∧ S2F.card = 61 ∧ S3F.card = 124 ∧
    S1TriF.card = 4 ∧ S2TriF.card = 8 ∧ S3TriF.card = 8 ∧
    S1QuadF.card = 8 ∧ S3QuadF.card = 64 ∧
    S1TQF.card = 2 ∧ S2TQF.card = 8 ∧ S3TQF.card = 4 := by decide +kernel

lemma list_filter_toFinset_sdiff (H U : List ℕ) :
    (H.filter (fun a => !U.contains a)).toFinset = H.toFinset \ U.toFinset := by
  ext a; simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, mem_sdiff]

lemma encL_iff (U : List ℕ) (hn : U.Nodup) : encL U = true ↔ encB U.toFinset := by
  have hlen (L : List ℕ) (S : Finset ℕ) (hLS : L.toFinset = S) :
      (U.filter (L.contains ·)).length = (U.toFinset ∩ S).card := by
    rw [← List.toFinset_card_of_nodup (hn.filter _)]
    refine congrArg Finset.card ?_
    ext x; simp only [List.mem_toFinset, List.mem_filter, List.contains_iff_mem, mem_inter, ← hLS]
  unfold encL encB
  simp only [Bool.and_eq_true, beq_iff_eq, hlen AL A AB_toFinset.1, hlen BL B AB_toFinset.2]

lemma splitPredL_iff (H U : List ℕ) (a : ℕ) (hH : H.Nodup) (hsub : List.Sublist U H) :
    splitPredL H a U = true ↔
      a ∈ U.toFinset ∧ 2 ≤ U.toFinset.card ∧ U.toFinset.card ≤ 7 ∧
      2 ≤ (H.toFinset \ U.toFinset).card ∧ (H.toFinset \ U.toFinset).card ≤ 7 ∧
      encB U.toFinset ∧ encB (H.toFinset \ U.toFinset) := by
  have hUn : U.Nodup := hH.sublist hsub
  have hVn : (H.filter (fun x => !U.contains x)).Nodup := hH.filter _
  have hUc : U.length = U.toFinset.card := (List.toFinset_card_of_nodup hUn).symm
  have hVc : (H.filter (fun x => !U.contains x)).length = (H.toFinset \ U.toFinset).card := by
    rw [← list_filter_toFinset_sdiff, List.toFinset_card_of_nodup hVn]
  have hVe : encL (H.filter (fun x => !U.contains x)) = true ↔ encB (H.toFinset \ U.toFinset) := by
    rw [encL_iff _ hVn, list_filter_toFinset_sdiff]
  unfold splitPredL
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    List.mem_toFinset, hUc, hVc, encL_iff U hUn, hVe, and_assoc]

lemma splitB_eq_of_lists (HL : List ℕ) (a : ℕ) (SL : List (List ℕ)) (hH : HL.Nodup)
    (h1 : (HL.sublists.filter (splitPredL HL a)).all (SL.contains) = true)
    (h2 : SL.all ((HL.sublists.filter (splitPredL HL a)).contains) = true) :
    splitB HL.toFinset a = toFinsetSet SL := by
  ext U
  simp only [splitB, mem_filter, mem_powerset, toFinsetSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hsub, hcond⟩
    let l := HL.filter (fun x => decide (x ∈ U))
    have hlsub : List.Sublist l HL := List.filter_sublist
    have hleq : l.toFinset = U := by
      ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
    have hlmem : l ∈ HL.sublists.filter (splitPredL HL a) := by
      rw [List.mem_filter, List.mem_sublists]
      refine ⟨hlsub, (splitPredL_iff HL l a hH hlsub).mpr ?_⟩
      rwa [hleq]
    have hSL : l ∈ SL := List.contains_iff_mem.mp (List.all_eq_true.mp h1 l hlmem)
    exact ⟨l, hSL, hleq⟩
  · rintro ⟨l, hlSL, rfl⟩
    have hlmem : l ∈ HL.sublists.filter (splitPredL HL a) :=
      List.contains_iff_mem.mp (List.all_eq_true.mp h2 l hlSL)
    rw [List.mem_filter, List.mem_sublists] at hlmem
    refine ⟨fun x hx => List.mem_toFinset.mpr (hlmem.1.subset (List.mem_toFinset.mp hx)), ?_⟩
    exact (splitPredL_iff HL l a hH hlmem.1).mp hlmem.2

lemma split1_eq : splitB H1 19 = S1F :=
  splitB_eq_of_lists H1L 19 S1L H_nodup.1 split_list_eqs.1.1 split_list_eqs.1.2
lemma split2_eq : splitB H2 24 = S2F :=
  splitB_eq_of_lists H2L 24 S2L H_nodup.2.1 split_list_eqs.2.1.1 split_list_eqs.2.1.2
lemma split3_eq : splitB H3 7 = S3F :=
  splitB_eq_of_lists H3L 7 S3L H_nodup.2.2 split_list_eqs.2.2.1 split_list_eqs.2.2.2

/-! ### Part 3 & 4: Unified 29,241-bit sweep on Ifix + additive min/max certificates -/

end WOa01
