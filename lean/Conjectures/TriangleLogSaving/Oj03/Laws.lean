import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

namespace J
open Finset
open scoped Classical

def lawBits (m : ℕ) := D.filter fun x => m.testBit x = true

theorem law_xor (a b : ℕ) (ha : ok (lawBits a)) (hb : ok (lawBits b)) :
    ok (lawBits (a ^^^ b)) := by
  intro w hw
  have h := ha w hw
  have k := hb w hw
  have eq : lawBits (a ^^^ b) ∩ w =
      ((lawBits a ∩ w) ∪ (lawBits b ∩ w)) \ ((lawBits a ∩ w) ∩ (lawBits b ∩ w)) := by
    ext x
    simp only [lawBits, mem_inter, mem_filter, Nat.testBit_xor, mem_sdiff, mem_union]
    cases a.testBit x <;> cases b.testBit x <;> simp
  have sub : (lawBits a ∩ w) ∩ (lawBits b ∩ w) ⊆
      (lawBits a ∩ w) ∪ (lawBits b ∩ w) := inter_subset_left.trans subset_union_left
  have hh := card_union_add_card_inter (lawBits a ∩ w) (lawBits b ∩ w)
  rw [eq, card_sdiff_of_subset sub]
  rw [Nat.even_iff] at h k ⊢
  omega

def lawKey (i : ℕ) : ℕ := if i = 176 then 2 ^ 171 - 1 else code0 i
def lawSum (s : List ℕ) : ℕ := s.foldr (fun i a => lawKey i ^^^ a) 0

theorem lawSum_ok (s : List ℕ) (hs : ∀ i ∈ s, i = 176 ∨ i ∈ I \ L) :
    ok (lawBits (lawSum s)) := by
  induction s with
  | nil =>
    intro W _
    simp [lawBits, lawSum]
  | cons i s ih =>
    change ok (lawBits (lawKey i ^^^ lawSum s))
    refine law_xor _ _ ?_ (ih fun j hj => hs j (.tail _ hj))
    intro W hW
    obtain ⟨_, he, hu⟩ := mem_filter.mp hW
    rcases hs i (.head _) with rfl|hi
    · have eq : lawBits (lawKey 176) = D := by
        ext x
        change x ∈ lawBits (2 ^ 171 - 1) ↔ _
        rw [lawBits, mem_filter, Nat.testBit_two_pow_sub_one]
        simp [D]
      rw [eq, inter_eq_right.mpr (mem_powerset.mp (mem_filter.mp hW).1)]
      exact he
    · have ne : i ≠ 176 := by
        have lt : i < 175 := mem_range.mp (mem_sdiff.mp hi).1
        omega
      rw [lawKey, ite_eq_right ne]
      exact hu (r i) (mem_image_of_mem _ hi)

def partsJ (i : ℕ) : List ℕ :=
  if i = 30 then [2,3,4,6,7,13,14,15,16,19,21,25,28,29,31,34,36,39,41,43,45,46,48,50,53,55,57,58,59,61,62,63,64,65,70,73,74,76,77,78,79,80,83,84,85,87,88,90,100,104,106,109,112,115,118,125,126,132,136,140,141,143,149,151,153,155,156,158,159,160,161,162,167,168,170,172] else
  if i = 37 then [0,1,2,7,8,9,11,13,17,20,23,31,34,35,38,39,40,41,43,46,50,51,53,55,57,58,59,60,61,63,66,68,69,70,71,75,76,78,79,80,81,82,83,86,87,88,90,91,93,94,95,97,98,100,101,104,106,107,108,110,114,116,117,118,119,120,123,124,125,126,128,130,132,133,135,140,141,142,143,144,148,149,150,153,154,155,157,160,161,163,165,167,171] else
  if i = 47 then [3,6,7,8,9,10,11,17,18,20,21,22,24,25,26,27,28,33,34,35,36,39,40,42,44,48,49,58,61,62,64,69,71,73,74,76,82,83,86,87,89,91,92,94,100,102,105,108,110,111,116,117,118,119,122,125,126,128,129,132,135,136,138,139,140,141,142,143,144,145,150,152,153,156,157,159,160,161,164,166,167,168,172] else
  if i = 103 then [1,2,3,4,7,8,10,13,14,16,17,20,21,23,27,29,32,34,36,38,42,44,46,48,50,52,55,61,62,65,72,73,74,75,81,82,83,84,86,87,88,89,90,92,93,94,97,99,100,102,104,105,108,109,110,113,114,116,118,119,123,126,127,130,131,132,133,134,135,136,137,138,140,143,145,146,147,149,154,155,156,157,160,162,164,165,168,170,172] else
  if i = 121 then [4,7,9,10,11,14,15,20,21,23,28,29,31,38,39,40,43,44,45,49,52,53,55,58,60,67,75,81,84,86,87,89,90,92,93,94,97,98,99,100,105,108,109,114,115,116,117,118,119,120,123,127,128,129,131,133,135,139,145,146,147,148,149,150,156,162,163,164,165,166,167,172] else
  if i = 173 then [0,1,2,3,5,6,10,13,15,16,17,24,25,27,33,34,38,40,42,48,49,54,57,60,65,68,69,70,74,76,78,79,82,83,85,86,88,89,90,92,93,94,95,97,98,99,101,102,104,107,108,110,111,112,113,115,116,123,128,130,134,136,138,139,140,141,142,143,150,151,153,155,156,157,158,163,164,165,166,170,171,172] else
  if i = 175 then [0,1,2,4,5,6,7,8,9,13,16,17,18,20,21,25,26,27,29,31,33,35,40,48,54,56,57,60,61,63,64,65,70,71,73,75,76,78,79,80,81,82,83,84,85,88,89,90,92,93,94,95,98,101,102,106,107,108,112,113,114,117,118,119,125,126,127,128,129,130,131,133,136,137,138,140,142,145,146,147,148,151,156,160,161,163,164,165,167,168,170] else
  []

theorem bestCodes : ∀ i ∈ G, code i = lawSum (partsJ i) ∧
    ∀ j ∈ partsJ i, j = 176 ∨ j ∈ I \ L := by decide +kernel

theorem valid_best : valid best := by
  constructor
  · decide +kernel
  intro i hi
  have hc : ∀ j ∈ G, (best j).card = 3 ∧ j ∈ N := by decide +kernel
  refine ⟨(hc i hi).1, ?_⟩
  rw [row_best _ (hc i hi).2, (bestCodes i hi).1]
  exact lawSum_ok _ (bestCodes i hi).2

def cand (i : ℕ) : List (List ℕ) :=
  if i = 175 then [[7,9,154],[7,10,40],[7,10,51],[7,10,77],[7,39,170],[7,44,154],[7,95,96],[7,95,112],[9,10,105],[9,10,124],[9,34,61],[9,44,95],[9,45,170],[9,67,170],[9,78,170],[9,79,170],[9,96,154],[9,112,154],[10,34,45],[10,34,67],[10,34,78],[10,34,79],[10,40,96],[10,40,112],[10,44,105],[10,44,124],[10,51,96],[10,51,112],[10,61,170],[10,77,96],[10,77,112],[34,44,61],[34,105,170],[34,124,170],[39,40,61],[39,45,154],[39,51,61],[39,61,77],[39,67,154],[39,78,154],[39,79,154],[39,96,170],[39,112,170],[40,51,95],[40,77,95],[40,105,154],[40,124,154],[44,45,170],[44,67,170],[44,78,170],[44,79,170],[44,96,154],[44,112,154],[45,61,105],[45,61,124],[45,67,95],[45,78,95],[45,79,95],[51,77,95],[51,105,154],[51,124,154],[61,67,105],[61,67,124],[61,78,105],[61,78,124],[61,79,105],[61,79,124],[67,78,95],[67,79,95],[77,105,154],[77,124,154],[78,79,95],[95,96,112],[95,105,124]] else [[7,9,40],[7,9,51],[7,9,77],[7,10,154],[7,34,39],[7,40,44],[7,44,51],[7,44,77],[7,96,105],[7,96,124],[7,105,112],[7,112,124],[9,10,95],[9,34,45],[9,34,67],[9,34,78],[9,34,79],[9,40,96],[9,40,112],[9,44,105],[9,44,124],[9,51,96],[9,51,112],[9,61,170],[9,77,96],[9,77,112],[10,34,61],[10,44,95],[10,45,170],[10,67,170],[10,78,170],[10,79,170],[10,96,154],[10,112,154],[34,39,96],[34,39,112],[34,44,45],[34,44,67],[34,44,78],[34,44,79],[34,95,170],[39,40,45],[39,40,67],[39,40,78],[39,40,79],[39,45,51],[39,45,77],[39,51,67],[39,51,78],[39,51,79],[39,61,154],[39,67,77],[39,77,78],[39,77,79],[40,44,96],[40,44,112],[40,51,105],[40,51,124],[40,77,105],[40,77,124],[40,95,154],[44,51,96],[44,51,112],[44,61,170],[44,77,96],[44,77,112],[45,61,95],[45,67,105],[45,67,124],[45,78,105],[45,78,124],[45,79,105],[45,79,124],[51,77,105],[51,77,124],[51,95,154],[61,67,95],[61,78,95],[61,79,95],[67,78,105],[67,78,124],[67,79,105],[67,79,124],[77,95,154],[78,79,105],[78,79,124],[96,105,112],[96,112,124]]

def lawMasks : List ℕ := [0x7f3ca1858e11aef079d144e25c322289f211d6d9ac5,0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a,0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0,0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860]
def lawPool : List ℕ := [7,9,10,34,39,40,44,45,51,61,67,77,78,79,95,96,105,112,124,154,170]

def lawWt (m : ℕ) : ℕ := ((List.range 171).filter m.testBit).length

theorem lawWt_eq (m : ℕ) : (lawBits m).card = lawWt m := by
  have eq : lawBits m = ((List.range 171).filter m.testBit).toFinset := by
    ext x
    simp [lawBits,D]
  rw [eq, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  rfl

theorem lawMeet (a b : ℕ) : (lawBits a ∩ lawBits b).card = lawWt (a &&& b) := by
  rw [← lawWt_eq]
  congr 1
  ext x
  simp [lawBits,Nat.testBit_and]
  tauto

def lawCheck (m : ℕ) := decide (lawWt m % 2 = 0) &&
  (List.range 175).all fun i => decide (i ∈ L) || decide (lawWt (code0 i &&& m) % 2 = 0)

theorem lawChecks : ∀ m ∈ lawMasks, lawCheck m = true := by decide +kernel

theorem lawSound (m : ℕ) (hm : m ∈ lawMasks) : lawBits m ∈ laws := by
  have ht := lawChecks m hm
  rw [lawCheck, Bool.and_eq_true] at ht
  obtain ⟨he,hs⟩ := ht
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_, ?_⟩
  · rw [lawWt_eq, Nat.even_iff]
    exact of_decide_eq_true he
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  change Even (lawBits (code0 i) ∩ lawBits m).card
  rw [lawMeet,Nat.even_iff]
  have ht := List.all_eq_true.mp hs i (List.mem_range.mpr (mem_range.mp hi))
  simpa [hn] using ht

def srcLaw (i : ℕ) := if i = 175 then 0 else code0 i

theorem srcLaw_eq (i : ℕ) : src i = lawBits (srcLaw i) := by
  by_cases h : i = 175
  · simp [src,srcLaw,h,lawBits]
  · simp [src,srcLaw,h,r,lawBits]

theorem pool_eq : X = lawPool.toFinset := by decide +kernel

theorem noLawMeet : ∀ i ∈ G, ∀ x ∈ lawPool, (srcLaw i).testBit x = false := by
  decide +kernel

def lawGoal (last : Bool) (m : ℕ) : ℕ :=
  if last then 0 else if m = lawMasks.headD 0 then 1 else 0

theorem srcParity : ∀ i ∈ G, ∀ m ∈ lawMasks,
    lawWt (srcLaw i &&& m) % 2 = lawGoal (decide (i = 175)) m := by
  decide +kernel

def admissible (last : Bool) (q : List ℕ) : Bool :=
  lawMasks.all fun m => decide ((q.filter m.testBit).length % 2 = lawGoal last m)

theorem allowed (f : ℕ → Finset ℕ) (hf : valid f) (i : ℕ) (hi : i ∈ G)
    (q : List ℕ) (hq : q.Nodup) (he : f i = q.toFinset) :
    admissible (decide (i = 175)) q = true := by
  apply List.all_eq_true.mpr
  intro m hm
  apply decide_eq_true
  have nh : Disjoint (lawBits (srcLaw i) ∩ lawBits m) (f i ∩ lawBits m) := by
    apply disjoint_left.mpr
    intro x hx he
    have hx' := (mem_filter.mp (mem_inter.mp hx).1).2
    have hx0 : x ∈ X := hf.1 ▸ mem_biUnion.mpr ⟨i,hi,(mem_inter.mp he).1⟩
    rw [pool_eq, List.mem_toFinset] at hx0
    rw [noLawMeet _ hi _ hx0] at hx'
    contradiction
  have okm := (hf.2 i hi).2 _ (lawSound _ hm)
  rw [row, ite_eq_left hi, srcLaw_eq, union_inter_distrib_right, card_union_of_disjoint nh,
    lawMeet, Nat.even_iff] at okm
  have sub : ∀ x ∈ f i, x ∈ D := by
    intro x hx
    have hx0 : x ∈ X := hf.1 ▸ mem_biUnion.mpr ⟨i,hi,hx⟩
    exact (show X ⊆ D by decide +kernel) hx0
  have e : f i ∩ lawBits m = (q.filter m.testBit).toFinset := by
    ext x
    simp only [lawBits, List.mem_toFinset, List.mem_filter, mem_inter,mem_filter]
    rw [← List.mem_toFinset, ← he]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,sub x h.1,h.2⟩⟩
  rw [e, List.toFinset_card_of_nodup (hq.filter _)] at okm
  rw [← srcParity i hi m hm]
  omega

def candTab (last : Bool) :=
  lawPool.all fun x => lawPool.all fun y => lawPool.all fun z =>
    !(decide (x < y) && decide (y < z) && admissible last [x,y,z]) ||
      (cand (if last then 175 else 30)).contains [x,y,z]

theorem candTabOk (last : Bool) : candTab last = true := by
  cases last <;> decide +kernel

theorem sortLaw (s : Finset ℕ) (h : s.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ s = {x,y,z} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · exact ⟨a,b,c,h1,h2,rfl⟩
    by_cases h3 : a < c
    · refine ⟨a,c,b,h3,by omega,?_⟩
      ext i; simp; tauto
    · refine ⟨c,a,b,by omega,h1,?_⟩
      ext i; simp; tauto
  · by_cases h2 : a < c
    · refine ⟨b,a,c,by omega,h2,?_⟩
      ext i; simp; tauto
    by_cases h3 : b < c
    · refine ⟨b,c,a,h3,by omega,?_⟩
      ext i; simp; tauto
    · refine ⟨c,b,a,by omega,by omega,?_⟩
      ext i; simp; tauto

theorem valid_cand (f : ℕ → Finset ℕ) (hf : valid f) (i : ℕ) (hi : i ∈ G) :
    ∃ q ∈ cand i, f i = q.toFinset := by
  obtain ⟨x,y,z,hxy,hyz,e⟩ := sortLaw _ (hf.2 _ hi).1
  have sub : ∀ a ∈ ({x,y,z} : Finset ℕ), a ∈ lawPool := by
    intro a ha
    rw [← e] at ha
    rw [← List.mem_toFinset, ← pool_eq, ← hf.1]
    exact mem_biUnion.mpr ⟨i,hi,ha⟩
  have ht := List.all_eq_true.mp (candTabOk (decide (i = 175))) x (sub x (by simp))
  have hu := List.all_eq_true.mp ht y (sub y (by simp))
  have hv := List.all_eq_true.mp hu z (sub z (by simp))
  have he : f i = [x,y,z].toFinset := by simp [e]
  have hn : [x,y,z].Nodup := by simp; omega
  have ha := allowed f hf i hi _ hn he
  have hc : cand (if decide (i = 175) then 175 else 30) = cand i := by
    by_cases h : i = 175 <;> simp [h, cand]
  refine ⟨[x,y,z], ?_, he⟩
  rw [hc] at hv
  simpa [ha,hxy,hyz] using hv

end J
