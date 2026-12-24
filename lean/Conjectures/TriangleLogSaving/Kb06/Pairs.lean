import Conjectures.TriangleLogSaving.Kb06.Isolation

/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's JR06 (goldbach-proofs, 8be4850a7), in turn
based on JE02 and carl-joseph-lee's JE01. Reduce the pair checks to
18 endpoints and recompute splitting hints for their new rows. -/

namespace KB06
open Finset
open Puncture (mask mark world world_ok cut fits meet meet_ok)

lemma cut_ok {z i j : ℕ} (hz : z ∈ Puncture.I) (hi : i ∈ I) (hj : j ∈ I)
    (h : fits z (R i) (R j)) :
    (cut (rb i) (rb j)).testBit z = true := by
  unfold cut
  have hw := world_ok hz
  split
  · next he =>
    have hd : Disjoint (R i) (R j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have e : (rb i &&& rb j).testBit x = true := by
        rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]; exact ⟨hx,hy⟩
      simp [he] at e
    rw [Nat.testBit_or,Bool.or_eq_true,bit hi,bit hj]
    exact mem_union.mp (h.1 hd)
  split
  · next he =>
    have hs : R i ⊆ R j := by
      intro x hx
      have hx' : (rb i &&& rb j).testBit x = true := by rw [he,bit hi]; exact hx
      rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj] at hx'
      exact hx'.2
    rcases h.2 hs with h'|h'
    · have hf := Bool.eq_false_iff.mpr (mt (bit hj z).mp h')
      simp [Nat.testBit_or,Nat.testBit_xor,hw,hf]
    · simp [Nat.testBit_or,(bit hi z).mpr h']
  exact hw

def box (V : List ℕ) :=
  meet V fun i => meet V fun j => cut (rb i) (rb j)

-- With exactly two nonzero differences every surviving singleton cut
-- is balanced. Intersect the implied support restrictions on each pair
-- of such cuts and require that there is no third positive point.
def pairTest (x y : ℕ) : Bool :=
  let A := [x,y]
  let V := opts (mask A) A
  (176 :: V).all fun e => box (V.filter (· != e)) == mask A

def Single (x y e i : ℕ) := i ∈ I ∧ i ≠ e ∧ (R i ∩ {x,y}).card = 1

lemma pair_ok {x y z e : ℕ} (hz : z ∈ Puncture.I) (h : pairTest x y = true)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  let A := [x,y]
  let V := opts (mask A) A
  let e' := if e ∈ V then e else 176
  have he' : e' ∈ 176 :: V := by unfold e'; split <;> simp_all
  let U := V.filter (· != e')
  have eq : box U = mask A := beq_iff_eq.mp (List.all_eq_true.mp h e' he')
  have act (i : ℕ) (hi : i ∈ U) : Single x y e i := by
    obtain ⟨hv,hn⟩ := List.mem_filter.mp hi
    have hne : i ≠ e := by
      intro hi
      subst i
      simp [e',hv] at hn
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hv
    obtain ⟨hh,he⟩ := iso_ok (List.mem_filter.mp hu).2
    exact ⟨hh,hne,by simpa [A] using congrArg Finset.card he⟩
  have ht : (box U).testBit z = true :=
    meet_ok hz fun i hi => meet_ok hz fun j hj =>
      cut_ok hz (act i hi).1 (act j hj).1 (hf i (act i hi) j (act j hj))
  rw [eq,mark] at ht
  simpa [A] using ht

/- A hint splits the separating rows into two disjoint groups. When each
group restricts the support to the same pair, one survives every erasure.
For the few pairs without a split, check all relevant erasures. -/

-- Only these endpoints belonged to a replaced JR06 row. For every
-- other pair the original JR06 separating rows are all still present.
def endpoints : List ℕ := [8, 23, 25, 28, 30, 31, 32, 42, 49, 60, 63, 64, 69, 73, 77, 108, 140, 150]

set_option maxRecDepth 8192 in
lemma endpoints_ok : ∀ i ∈ special.toFinset, (C28.rows i).toFinset ⊆ endpoints.toFinset := by
  decide +kernel

def splitTable : List ℕ :=
  [0xa0001000000003535c05c04c400000000000a0130000049c04570000075c00000000000000000170000000002802000000000178830220000000000000070000170004c00130000040000000170080000000224404ca00000a0c00130000000c05c05c04c09c04c00000030004409c02920c03400274f94c04c0,
   0x1c005000700000116000000000000df8140000d4000054000871c000bd068401c00002a00000000000000000000000000000000500040000000003601c000000000000e0000000002100011c14000500001c14000000014442700000500000038000000010015c01c01c5800059c00009c0400440000140000000711440,
   0x3a0000070003c70000001c00002000000000000070000070001c020a3470120000151c05402c01c000003a0000123400120005800261c000d000008000012000019000fc00000050001c000700000000a7000000001471c30000003c000b1c00000003400c81d20000005801400002000c020f03f0130c00080c81c0,
   0x10000000001c000400400000000000000000008002800000003705b1ff03f00001c0001c8a0700000048000049e02e0006401c0000000200000008000e80000642000ac00030001190000000000002862000000071c08c00001000210030000004871c60120000004807002002006c00c45440001c00c000a70500a,
   0x24040120800000002040000000000c80000000020003400008c000a2046400080004e30804c20000000390230153400000190000000000040000006480000040000000008c00002040000004000000002882000000001400000040040002030000006530124800120002007001440001405448c00041000c00042001e3,
   0xc08c080a0000001b0210009800000000002000000000000050000003000052166c80080000020b200000000030048530000002401b0000003800000002000000002020000000000c003a0000007000000000009880000000000000031c001b5e101c0000281400120120000000c015b140007dc0200e800161570c0002023003,
   0x1200b0002c00000000000240000000002c000d000000000c800000084c000b0244c600610000403200000000001d0c001d0001930000000040201800000007400004c00000000030000000000000001000000009000000120000040009004840060000202cb000000492006000000000a800040002c01000051000c00000c44c5,
   0x1400000000000000000090b0000003d80004cb0000000000001800000000005d34c64c600001300000001e108440000a006801801805c00000141805c00000170000000005c000000000000b019000000200000000000000000e809802c00000002c05d70000000068400211800000005c05c05005004c01060004680002fae8f,
   0x1c000000000000000000000200002f0c00000000802490002400000000004dd007102000000000000000000000000440000000b400005800000000000044220000008c0000000104000009740000000880256b4300700008000700024426602f0000000000000000230001c0400d4000014000000000d4534001c01001c7,
   0x400006800000000001ca68000000c0000000007310000006800000000005c000000000000c44032200030000000000000000c0000003e21c000128000000000001700118c0000000003001c03000000000000220400000000000000a100000000a180000180000000000000280000000000080017082c40000007,
   0x40070000000000072000000000000000000077400000000000000000000000000000005030070000001c0000400000000000004103a800000000000000000000000000000000000000030000070000000000000000000000000c82000000000dd0000000000000000000035800000000000c00000000000001ea,
   0xa00318000000204c1c000000000000000004a00000000100000000000700000000c00a0001c000000000000e0002000007802871c7000006000000000003001040000000000dc00010000c00000030000000c00000000000402800000000011c00000000000001c000100700000000100ce00700000000000200,
   0xb00000010000000008121c00001000000000000d100000e0000000000002a00000008004300000000000000000016b00000004000510000002b00000000000070012b400000000a800000000370000004000002008c000000000248000000000010400000000000400000200500000000000101c0260000000002c5000,
   0x4000000000021440000000cc000000000b00a0000008000000400000040000000000000110400060000019c000000058000001100040451204000000000200000d0000000000000001060000140000100041000000000000160000000001800001801000000000000011400000000000130e1000000000,
   0x380c0000000d000000100010000000000000000005cc00000003c0010000000000140000000000000000000002c00000000000000100020120000000d0000000500000000400acc001000000ac3a40500000000000000000000000000000000000000f00180000e00000000000000000011000000000000000,
   0xdc001a01a000023000b400010000000000006402c00408c000000000002000000000b4110008c000000000000000000000000001d0000000370000000000000000000000000000004000010000000000000000000000001400004400400008c00200006a6000163000037e8000000000301900000100000000003f010000,
   0xe00100000038000000000008200000000000001b00e00000000000034000000000038800208000000d00000000018000034000600008100d00000000004000000028000000000001a00020934000000000000000028000600024000000000000000d000180000000002000001000000000000340002000000000000000200a80,
   0x20000000800000000000006808400070000001c000019c00000224000000000000000000000000000830800024e00400000000010000000061c00024000000000002100900084000000000400000000a000000000008000007000001018094000000019b0000024000000000200000000000000010000078000800000a]

def hint (x y : ℕ) :=
  let word := splitTable.getD (endpoints.idxOf x) 0
  C28.codes.getD ((word >>> (6*y)) % 64) 0
def color (t i : ℕ) := decide ((i * t) % 509 < 255)
def someRows (a x t : ℕ) (b : Bool) :=
  ((cols x).filter (fun i => iso a x i && (color t i == b))).take 2
def selected (x y t : ℕ) (b : Bool) :=
  someRows (mask [x,y]) x t b ++ someRows (mask [x,y]) y t b

def quick (x y : ℕ) : Bool :=
  let t := hint x y
  if t = 0 then pairTest x y else
    (box (selected x y t true) == mask [x,y]) &&
    (box (selected x y t false) == mask [x,y])

lemma some_ok {x i t : ℕ} {A : List ℕ} {b : Bool}
    (h : i ∈ someRows (mask A) x t b) :
    i ∈ I ∧ color t i = b ∧ (R i ∩ A.toFinset).card = 1 := by
  have hx : i ∈ (cols x).filter (fun i => iso (mask A) x i && (color t i == b)) :=
    List.mem_of_mem_take h
  obtain ⟨hu,hb⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
  obtain ⟨hi,he⟩ := iso_ok hu
  exact ⟨hi,beq_iff_eq.mp hb,by rw [he,card_singleton]⟩

lemma quick_ok {x y z e : ℕ} (hz : z ∈ Puncture.I) (h : quick x y = true)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  dsimp only [quick] at h
  split at h
  · exact pair_ok hz h hf
  let t := hint x y
  let b := !(color t e)
  let V := selected x y t b
  have ok : box V = mask [x,y] := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    unfold V
    cases b
    · exact beq_iff_eq.mp h2
    · exact beq_iff_eq.mp h1
  have act (i) (hi : i ∈ V) : Single x y e i := by
    have ha : i ∈ I ∧ color t i = b ∧ (R i ∩ [x,y].toFinset).card = 1 := by
      rcases List.mem_append.mp hi with h'|h' <;> exact some_ok h'
    refine ⟨ha.1,?_,by simpa using ha.2.2⟩
    intro eq
    have hn := ha.2.1
    subst i
    simp [b] at hn
  have ht : (box V).testBit z = true :=
    meet_ok hz fun i hi => meet_ok hz fun j hj =>
      cut_ok hz (act i hi).1 (act j hj).1 (hf i (act i hi) j (act j hj))
  rw [ok,mark] at ht
  simpa using ht


def pairRow (u : ℕ) :=
  let x := endpoints.getD u 0
  (List.range 171).all fun y => x == y || quick x y

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma passRow0 : ∀ z : Fin 3, pairRow (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma passRow1 : ∀ z : Fin 3, pairRow (3 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma passRow2 : ∀ z : Fin 3, pairRow (6 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma passRow3 : ∀ z : Fin 3, pairRow (9 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma passRow4 : ∀ z : Fin 3, pairRow (12 + z.val) = true := by decide +kernel

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16384 in
lemma passRow5 : ∀ z : Fin 3, pairRow (15 + z.val) = true := by decide +kernel

lemma passRow {i : ℕ} (hi : i < 18) : pairRow i = true := by
  by_cases h0 : i < 3
  · have h : pairRow (0 + (i - 0)) = true := passRow0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 6
  · have h : pairRow (3 + (i - 3)) = true := passRow1 ⟨i - 3, by omega⟩
    rwa [show 3 + (i - 3) = i by omega] at h
  by_cases h2 : i < 9
  · have h : pairRow (6 + (i - 6)) = true := passRow2 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases h3 : i < 12
  · have h : pairRow (9 + (i - 9)) = true := passRow3 ⟨i - 9, by omega⟩
    rwa [show 9 + (i - 9) = i by omega] at h
  by_cases h4 : i < 15
  · have h : pairRow (12 + (i - 12)) = true := passRow4 ⟨i - 12, by omega⟩
    rwa [show 12 + (i - 12) = i by omega] at h
  have h : pairRow (15 + (i - 15)) = true := passRow5 ⟨i - 15, by omega⟩
  rwa [show 15 + (i - 15) = i by omega] at h

lemma affected {x y z e : ℕ} (hx : x ∈ endpoints) (hy : y ∈ D) (hz : z ∈ D) (hxy : x ≠ y)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  have h : ∃ u ∈ range 18, endpoints.getD u 0 = x :=
    (show ∀ x ∈ endpoints.toFinset, ∃ u ∈ range 18, endpoints.getD u 0 = x by decide +kernel)
      x (List.mem_toFinset.mpr hx)
  obtain ⟨u,hu,rfl⟩ := h
  have hp := List.all_eq_true.mp (passRow (mem_range.mp hu)) y (List.mem_range.mpr (mem_range.mp hy))
  have hz' : z < 171 := mem_range.mp hz
  simp only [Bool.or_eq_true,beq_iff_eq] at hp
  exact quick_ok (mem_range.mpr (by omega)) (hp.resolve_left hxy) hf

lemma pair_core {x y z e : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hle : x ≤ y)
    (hf : ∀ i, Single x y e i → ∀ j, Single x y e j → fits z (R i) (R j)) :
    z ∈ ({x,y} : Finset ℕ) := by
  by_cases ax : x ∈ endpoints
  · exact affected ax hy hz hxy hf
  by_cases ay : y ∈ endpoints
  · rw [pair_comm]
    apply affected (e:=e) ay hx hz hxy.symm
    simpa only [Single,pair_comm y x] using hf
  have keep (i) (hi : C28.Single x y e i) : i ∈ K ∧ Single x y e i := by
    have hk : i ∈ K := by
      refine mem_sdiff.mpr ⟨hi.1,?_⟩
      intro hs
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C28.R i ∩ {x,y}).card by rw [hi.2.2];decide)
      obtain ⟨ha,hb⟩ := mem_inter.mp ha
      rw [← C28.tab hi.1] at ha
      have hv := List.mem_toFinset.mp (endpoints_ok i hs ha)
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl
      · exact ax hv
      · exact ay hv
    exact ⟨hk,in_I hk,hi.2.1,by rw [preserved hk];exact hi.2.2⟩
  refine C28.pair_core (e:=e) hx hy hz hxy hle ?_
  intro i hi j hj
  obtain ⟨ki,hi⟩ := keep i hi
  obtain ⟨kj,hj⟩ := keep j hj
  rw [← preserved ki,← preserved kj]
  exact hf i hi j hj

end KB06
