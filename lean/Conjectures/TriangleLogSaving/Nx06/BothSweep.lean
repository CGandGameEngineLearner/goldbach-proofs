import Conjectures.TriangleLogSaving.Nx06.BothCommon

/- SPDX-License-Identifier: Apache-2.0
Adapted from the Kc05 proof by xc01, CGandGameEngineLearner/goldbach-proofs
at f805fa5b3904ae6cbc1afb6685f223afa165c457.
Modified for Nx07 for the 177-row data without erasures. -/

/- SPDX-License-Identifier: Apache-2.0
Mask and isolation checks adapted from goldbach-proofs, fyyyaug's
Jd05.Bits and Jd05.Screen (in turn adapted from alkaid910's Jr06).
NX07 checks the 29 covering rows against the 177 rows of the witness. -/
namespace XCut.SweepCert
open Finset

def mask (s : List ℕ) := s.foldr (fun i m => 2^i ||| m) (0:ℕ)
lemma mark {s : List ℕ} {x : ℕ} : (mask s).testBit x = true ↔ x ∈ s := by
  induction s with
  | nil => simp [mask]
  | cons a s ih =>
    change (2^a ||| mask s).testBit x = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ih]
    simp [eq_comm]

-- Eight one-byte candidate rows per point, padded by the out-of-range index 255.
def links : ℕ := 0xffff0e1402876525ffff180d095f4c9cffff121706967c39ffff0c081aa55945ffff08150a8b4651ffff1610042f9270ffff0910144a8770ffff180d039d2d61ffff0d1a07a55e40ffffff0d14076144ffff091a11a64b79ffff1a0100a71e24ffffff1411017924ffff081610479172ffff1a1101a57723ffff0c1a00a6581fffffff1b0100231fffff1a1205a67c37ffffff18050ba037ffff1812077da044ffff0c091a4a5ba8ffff0c1402598629ffffff1a020ba829ffff140f02682789ffff0f041b6cad32ffffff1214048932ffff0c021b5b27aeffff0c08145a8449ffffff08121bae49ffff09161191754effff1610078f4073ffffff09101b734effff08140f6c4587ffff0d16075f903fffff121903a47c2effff0c0913584c7fffff101403722e84ffff09190fa24c68ffff0d17025f9525ffff0e1405623886ffff0c1405588734ffff1612057d3892ffff0c18055a9d38ffff101905a2386fffff1812077b9f3fffff1203137d2c7fffff0d1a04a65f31ffff080d1b5e47adffff09190fa46c4bffff080e17479567ffff0912157b4b8dffff1005158b7235ffff090e158b4a62ffff0c04158b5830ffff0e1500658d1effff160e05906734ffff091a12a57d4dffff03170f6c2c98ffff030b0a2d5157ffffff170b019857ffff110613773983ffff0c1a05a7355cffff1811029d7528ffffff02130a8328ffffff0c09175c4dffff1812079d7c43ffff1809114a9f78ffff0c1805599c36ffffff0517117836ffffff16070a9343ffff081014466f88ffff17040b962f54ffff080b0a475452ffffff140a008852ffff101704723197ffff0d16048f3060ffffff0d17009760ffff0c0913594b82ffff0916124c937effffff121301827effff0c071b5a3fadffff0c1900a25b1effff0d1a04a75d2fffff091a0ea74c67ffff180e029f6727ffff031113752e80ffff1a0f02a5256bffff0e0213627f26ffff160e06653992ffff0d17025e9627ffff180d035d9f2effff0c04155a8d31ffff1206158b7d3affff190511a47735ffff16031190772cffff14040a873151ffff0910144c6d86ffff0d16065e913affff181102779c26ffff081610459071ffff16070f6c9142ffffff1007137142ffff190511a33476ff100317962d6db0ffff180e0565359effffff1811049e76ffff030f1b2d68acffff19030ba22c56ffffff061b0bac56ffff18090e9d4b66ffff0d09135e4a81ffffff0e04138166ffff0c0814475b85ffff08150a458d50ffff0916124a907cffffff14060a8550ffff1612037b2d8fffff1a0f02a76c26ffff081a0ea66548ffffff080f136b48ffff1205137b3480ff0c19025aa326af080e17469662b0afffff0d06155f398cffff180e069c3a64ffffff0e03158c64ffff08190f47a36affff191101a27522ffffff0f15016a22ffff0c18055b9b33ffff0c06135a803dffffff180f069b3dffffff0d1905a133ffff08190ba44655ffffff17070b9455ffff080d1b5f46abffff0d07158b5d41ffff10031795702bffffff11071bab41ffff180d035e2c9affff17040b953053ffff0d06135d7f3cffffff1810069a3cffff121706957b3bffff080e17459463ffffff0e1906633bffff1a1106a73a74ffff0c1806583999ffffff1808119974ffffff0c16038e2bffff101901a36d21ffff0c1900a4591dffffff160100211dffff08160f468f69ffff080d1b455daaffffff050f1baa69ffff101904a4306effff19030ba3542affff161002256f8effffff1a10036e2affff14040a2f844fffffff090b0a534fffff121907a2407affff1007156d3f8affff1a0f01a66820ffff1a0e00a5621cffffff1202158a7affffff180100201cffff0c041b592fa9ffff0c190758a13effffff0e071ba93e
def candidates (x : ℕ) :=
  let b := links >>> (64*x)
  [b % 256, (b >>> 8) % 256, (b >>> 16) % 256, (b >>> 24) % 256,
   (b >>> 32) % 256, (b >>> 40) % 256, (b >>> 48) % 256, (b >>> 56) % 256]
def rowList (i : ℕ) := PairCert.table.getD i []
def rb := PairCert.rb
lemma tableOk (i : ℕ) (hi : i ∈ I) : (rowList i).toFinset = r i := by
  exact (PairCert.assembled ⟨i,mem_range.mp hi⟩).2
lemma bit {i : ℕ} (hi : i ∈ I) (x : ℕ) : (rb i).testBit x = true ↔ x ∈ r i :=
  PairCert.bit hi x

def iso (a x i : ℕ) : Bool := decide (i < 177) && ((rb i &&& a) == 2^x)

lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ r i ∩ A.toFinset = {x} := by
  simp only [iso,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi,?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and,Bool.and_eq_true,bit hi,mark,Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter,List.mem_toFinset,mem_singleton,eq_comm (a:=y)]
  exact Iff.of_eq hz

def opts (a : ℕ) (xs : List ℕ) :=
  xs.flatMap fun x => (candidates x).filter (iso a x)

/- In a branch, keep is already part of the light support and more
contains the still undecided points. A pair that works on this whole
interval certifies every continuation at once. -/
def ready (s : ℕ) (more keep : List ℕ) : Bool :=
  let v := opts (mask (more ++ keep)) keep
  v.any fun i => v.any fun j => (rb i &&& rb j &&& s) == 0

lemma ready_ok {S more keep : List ℕ} {A : Finset ℕ}
    (h : ready (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    clash S.toFinset A := by
  unfold ready at h
  obtain ⟨a,ha,hab⟩ := List.any_eq_true.mp h
  obtain ⟨b,hb,hd⟩ := List.any_eq_true.mp hab
  rw [beq_iff_eq] at hd
  have alone (k : ℕ) (hk : k ∈ opts (mask (more ++ keep)) keep) :
      k ∈ I ∧ (r k ∩ A).card = 1 := by
    obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk',he⟩ := iso_ok (List.mem_filter.mp hh).2
    have sub : A ⊆ (more ++ keep).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have eq : r k ∩ A = {x} := by
      refine Subset.antisymm ?_ ?_
      · rw [← he]
        exact inter_subset_inter Subset.rfl sub
      · have h1 : x ∈ r k ∩ (more ++ keep).toFinset := by rw [he]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1,lo _ hx⟩)
    exact ⟨hk',by rw [eq,card_singleton]⟩
  obtain ⟨hi,hi'⟩ := alone _ ha
  obtain ⟨hj,hj'⟩ := alone _ hb
  refine ⟨_,hi,_,hj,hi',hj',disjoint_left.mpr ?_⟩
  intro x hx hy
  have hz : (rb a &&& rb b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit hi,bit hj,mark]
    exact ⟨⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩,List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [hd] at hz
  simp at hz

def exposed (s x : ℕ) := (candidates x).any (iso s x)

lemma expose {S : List ℕ} {x : ℕ} (h : exposed (mask S) x = true) :
    ∃ i ∈ I, r i ∩ S.toFinset = {x} := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,iso_ok hi⟩

def prune (s : ℕ) : List ℕ → List ℕ → Bool
  | [], keep => keep.length < 2 || ready s [] keep
  | x :: xs, keep =>
    (decide (2 ≤ keep.length) && ready s (x :: xs) keep) ||
    (prune s xs keep && prune s xs (x :: keep))

lemma prune_ok {S : List ℕ} {A : Finset ℕ} (hc : 1 < A.card)
    (more keep : List ℕ) (h : prune (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    clash S.toFinset A := by
  induction more generalizing keep with
  | nil =>
    have sub : A ⊆ keep.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le keep)
    have hs : ¬ keep.length < 2 := by omega
    simp only [prune,hs,decide_false,Bool.false_or] at h
    exact ready_ok h lo hi
  | cons x xs ih =>
    rw [prune,Bool.or_eq_true] at h
    rcases h with cert|branches
    · exact ready_ok (Bool.and_eq_true_iff.mp cert).2 lo hi
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp branches
    by_cases hx : x ∈ A
    · refine ih (x :: keep) right ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        · exact lo y hy
      · intro y hy
        have h' := hi y hy
        simp only [List.mem_cons] at h' ⊢
        tauto
    · refine ih keep left lo ?_
      intro y hy
      rcases hi y hy with h'|h'
      · rcases List.mem_cons.mp h' with rfl|h'
        · exact (hx hy).elim
        · exact .inl h'
      · exact .inr h'

-- A light point cannot be exposed on the whole board.
def screen (s : List ℕ) :=
  prune (mask s) ((s.filter fun x => !exposed (mask s) x).dedup) []

lemma screen_ok {s : List ℕ} (h : screen s = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card)
    (light : ∀ x ∈ A, ∀ i ∈ I, r i ∩ s.toFinset ≠ {x}) : clash s.toFinset A := by
  refine prune_ok hc _ [] h (by simp) ?_
  intro x hx
  refine Or.inl (List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (ha hx), ?_⟩))
  have hn : exposed (mask s) x ≠ true := by
    intro he
    obtain ⟨i,hi,eq⟩ := expose he
    exact light x hx i hi eq
  simp [Bool.eq_false_iff.mpr hn]

def board (p q : ℕ) := rowList p ++ rowList q

def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 175]
set_option maxRecDepth 16384 in
lemma indices_ok : indices.toFinset = parents ∧ parents ⊆ I := by decide +kernel

def safeRow (p : ℕ) : Bool :=
  indices.all fun q => decide (q < p) || screen (board p q)

lemma safe_ok {p q : ℕ} (hp : p ∈ parents) (hq : q ∈ parents) (hle : p ≤ q)
    (h : safeRow p = true) (A : Finset ℕ) (ha : A ⊆ r p ∪ r q) (hc : 1 < A.card)
    (ne : ∀ x ∈ A, ∀ i ∈ I, r i ∩ (r p ∪ r q) ≠ {x}) : clash (r p ∪ r q) A := by
  have mem : q ∈ indices := List.mem_toFinset.mp (indices_ok.1.symm ▸ hq)
  have hs := List.all_eq_true.mp h q mem
  simp only [not_lt.mpr hle,decide_false,Bool.false_or] at hs
  have eq : (board p q).toFinset = r p ∪ r q := by
    rw [board,List.toFinset_append,tableOk p (indices_ok.2 hp),
        tableOk q (indices_ok.2 hq)]
  rw [← eq] at ha ne ⊢
  exact screen_ok hs ha hc ne

lemma sweep_all (h : ∀ p ∈ parents, safeRow p = true) : sweepOK := by
  intro p hp q hq A ha hc ne
  rcases le_total p q with hle|hle
  · exact safe_ok hp hq hle (h p hp) A ha hc ne
  · rw [union_comm] at ha ne ⊢
    exact safe_ok hq hp hle (h q hq) A ha hc ne

end XCut.SweepCert

namespace XCut.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow0 : safeRow 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow1 : safeRow 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow2 : safeRow 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow3 : safeRow 3 = true := by decide +kernel

lemma block0 : ([0, 1, 2, 3] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow0
  · exact sweepRow1
  · exact sweepRow2
  · exact sweepRow3

end XCut.SweepCert

namespace XCut.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow4 : safeRow 4 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow5 : safeRow 5 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow6 : safeRow 6 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow7 : safeRow 7 = true := by decide +kernel

lemma block1 : ([4, 5, 6, 7] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow4
  · exact sweepRow5
  · exact sweepRow6
  · exact sweepRow7

end XCut.SweepCert

namespace XCut.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow8 : safeRow 8 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow9 : safeRow 9 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow10 : safeRow 10 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow11 : safeRow 11 = true := by decide +kernel

lemma block2 : ([8, 9, 10, 11] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow8
  · exact sweepRow9
  · exact sweepRow10
  · exact sweepRow11

end XCut.SweepCert

namespace XCut.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow12 : safeRow 12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow13 : safeRow 13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow14 : safeRow 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow15 : safeRow 15 = true := by decide +kernel

lemma block3 : ([12, 13, 14, 15] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow12
  · exact sweepRow13
  · exact sweepRow14
  · exact sweepRow15

end XCut.SweepCert

namespace XCut.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow16 : safeRow 16 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow17 : safeRow 17 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow18 : safeRow 18 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow19 : safeRow 19 = true := by decide +kernel

lemma block4 : ([16, 17, 18, 19] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow16
  · exact sweepRow17
  · exact sweepRow18
  · exact sweepRow19

end XCut.SweepCert

namespace XCut.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow20 : safeRow 20 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow21 : safeRow 21 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow22 : safeRow 22 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow23 : safeRow 23 = true := by decide +kernel

lemma block5 : ([20, 21, 22, 23] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow20
  · exact sweepRow21
  · exact sweepRow22
  · exact sweepRow23

end XCut.SweepCert

namespace XCut.SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow24 : safeRow 24 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow25 : safeRow 25 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow26 : safeRow 26 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma sweepRow27 : safeRow 27 = true := by decide +kernel

lemma block6 : ([24, 25, 26, 27] : List ℕ).all safeRow = true := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact sweepRow24
  · exact sweepRow25
  · exact sweepRow26
  · exact sweepRow27

end XCut.SweepCert

namespace XCut.SweepCert
lemma splitList : indices = ([0, 1, 2, 3] ++
      [4, 5, 6, 7] ++
      [8, 9, 10, 11] ++
      [12, 13, 14, 15] ++
      [16, 17, 18, 19] ++
      [20, 21, 22, 23] ++
      [24, 25, 26, 27] ++ [175] : List ℕ) := by rfl

set_option maxRecDepth 32768 in
lemma lastSafe : [175].all safeRow = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma allSafe : indices.all safeRow = true := by
  simp only [splitList,List.all_append,block0,block1,block2,block3,block4,block5,block6,lastSafe,Bool.and_self]
end XCut.SweepCert

namespace XCut
open SweepCert

theorem sweepDone : sweepOK := by
  apply sweep_all
  intro p hp
  apply List.all_eq_true.mp allSafe
  rw [← List.mem_toFinset,indices_ok.1]
  exact hp

end XCut
