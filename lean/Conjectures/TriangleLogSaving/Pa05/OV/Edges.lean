import Conjectures.TriangleLogSaving.Pa05.OV.Incidence

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour.Extension
open Finset

-- An intersecting pair occurs together in the column list of a point.
private abbrev coveredTest (x : ℕ) := ∀ i ∈ pts x, ∀ j ∈ pts x, i < j →
    j ∈ nbr i ∨ r i ⊆ r j ∨ r j ⊆ r i

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma covered0 : ∀ t : Fin 44, coveredTest (0 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma covered1 : ∀ t : Fin 43, coveredTest (44 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma covered2 : ∀ t : Fin 43, coveredTest (87 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma covered3 : ∀ t : Fin 41, coveredTest (130 + t.val) := by decide +kernel

lemma covered : ∀ x ∈ D, ∀ i ∈ pts x, ∀ j ∈ pts x, i < j →
    j ∈ nbr i ∨ r i ⊆ r j ∨ r j ⊆ r i := by
  intro x hmem
  have bound : x < 171 := mem_range.mp hmem
  change coveredTest x
  by_cases small0 : x < 44
  · have aux := covered0 ⟨x,by omega⟩
    simpa only [Nat.zero_add] using aux
  by_cases small1 : x < 87
  · have aux := covered1 ⟨x - 44,by omega⟩
    change coveredTest (44 + (x - 44)) at aux
    rwa [Nat.add_sub_of_le (show 44 ≤ x by omega)] at aux
  by_cases small2 : x < 130
  · have aux := covered2 ⟨x - 87,by omega⟩
    change coveredTest (87 + (x - 87)) at aux
    rwa [Nat.add_sub_of_le (show 87 ≤ x by omega)] at aux
  have aux := covered3 ⟨x - 130,by omega⟩
  change coveredTest (130 + (x - 130)) at aux
  rwa [Nat.add_sub_of_le (show 130 ≤ x by omega)] at aux

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma ordered : ∀ i ∈ I, ∀ j ∈ nbr i, i < j ∧ j ∈ I := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma linked : ∀ i ∈ I, (nbr i).Nonempty ∨ ∃ a : Fin 10, i ∈ nbr a := by decide +kernel

-- Bits mark some of the adjacent vertices with index below 28.
def smallNbr (i : ℕ) : ℕ := (0x180005003bfff0480041ffffe000f4012b002027100331c4160012236f9a000030291000552800088440001f0b0005e1f0021f0f0025f3b0030b850031b8d0031f8f003170f0030f0f0009e2f0001e1b0001e0f0008c450009e6e401bacf0012ecd0011ec7000ba4f000bccb12c006c13c004f1ac006e13c0067138002712c004703c008d0bc008f23c00cd31c00c707c010f06c001b07c011d078010b078010d27c018f27c018faf4018f278011d23c011d0760e0007c5e0007e660007a16000bc3e0031d1e001bd9e0023c9e0031d9a003399a008bc3e0013c9e0053c7c0007f0e0027f1e0025f0e002771c0007e1e0002400810250800028004402888000140042014900003010100300420018010801a020000c008100d020001602000241010024022000013080501200000128120412000000d080500c0000006842040600000144410414000001242104120000108092040009000900c108000c00204050600005020200c004400c00204030600003001020621000060009003108000322001012220400220001822044001100108112020011000811110800090008409108000840044084880004810100480220002102408a1000001030106102000008508060840000088812108800000450803044000004844108480000c3000000220906022000002908084010800204810500081020208200440820500041001024421000440010224210002400018220008814104001440022128840012003dfff003dfff403bbfe003bfff003dfff003dfff003bfff403bfff3fc01ef3fc01ef3fc01df33021de8cc41df3fc01ef3fc01ef37c01dfbfc01df3fffe003fffe003fffe003ff1810ffce6203fffe003fffe00ffffe0037fbe00 >>> (28*i)) % (2^28)

private abbrev smallerTest (i : ℕ) := ∀ j : Fin 28,
    (smallNbr i).testBit j = true → j.val ∈ nbr i ∨ i ∈ nbr j.val

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma smaller0 : ∀ t : Fin 38, smallerTest (0 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma smaller1 : ∀ t : Fin 46, smallerTest (38 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma smaller2 : ∀ t : Fin 45, smallerTest (84 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma smaller3 : ∀ t : Fin 52, smallerTest (129 + t.val) := by decide +kernel

lemma smaller : ∀ i ∈ I, ∀ j : Fin 28,
    (smallNbr i).testBit j = true → j.val ∈ nbr i ∨ i ∈ nbr j.val := by
  intro i hmem
  have bound : i < 181 := mem_range.mp hmem
  change smallerTest i
  by_cases small0 : i < 38
  · have aux := smaller0 ⟨i,by omega⟩
    simpa only [Nat.zero_add] using aux
  by_cases small1 : i < 84
  · have aux := smaller1 ⟨i - 38,by omega⟩
    change smallerTest (38 + (i - 38)) at aux
    rwa [Nat.add_sub_of_le (show 38 ≤ i by omega)] at aux
  by_cases small2 : i < 129
  · have aux := smaller2 ⟨i - 84,by omega⟩
    change smallerTest (84 + (i - 84)) at aux
    rwa [Nat.add_sub_of_le (show 84 ≤ i by omega)] at aux
  have aux := smaller3 ⟨i - 129,by omega⟩
  change smallerTest (129 + (i - 129)) at aux
  rwa [Nat.add_sub_of_le (show 129 ≤ i by omega)] at aux

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
lemma overlap : ∀ i ∈ I, ∀ j ∈ nbr i, smallNbr i &&& smallNbr j ≠ 0 := by decide +kernel

lemma third : ∀ i ∈ I, ∀ j ∈ nbr i, (nbr i ∩ nbr j).Nonempty ∨
    (∃ k ∈ nbr i, j ∈ nbr k) ∨ ∃ k : Fin 28, i ∈ nbr k ∧ j ∈ nbr k := by
  intro i hi j ij
  obtain ⟨lt,hj⟩ := ordered i hi j ij
  have pair : ∃ k : ℕ, (smallNbr i &&& smallNbr j).testBit k = true := by
    by_contra h
    apply overlap i hi j ij
    refine Nat.eq_of_testBit_eq (fun k => ?_)
    have hn : (smallNbr i &&& smallNbr j).testBit k = false :=
      Bool.eq_false_iff.mpr (fun hk => h ⟨k,hk⟩)
    simp [hn]
  obtain ⟨k,hk⟩ := pair
  rw [Nat.testBit_and,Bool.and_eq_true] at hk
  have low : k < 28 := by
    have h := hk.1
    rw [smallNbr,Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  rcases smaller i hi ⟨k,low⟩ hk.1 with ik|ki <;>
    rcases smaller j hj ⟨k,low⟩ hk.2 with jk|kj
  · exact Or.inl ⟨k,mem_inter.mpr ⟨ik,jk⟩⟩
  · exact Or.inr (Or.inl ⟨k,ik,kj⟩)
  · have hkI : k ∈ I := mem_range.mpr (lt_trans low (by decide : 28 < 181))
    exact False.elim (lt_asymm (lt_trans lt (ordered j hj k jk).1) (ordered k hkI i ki).1)
  · exact Or.inr (Or.inr ⟨⟨k,low⟩,ki,kj⟩)
end XFour.Extension
