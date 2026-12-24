import Conjectures.TriangleLogSaving.Ny04.Incidence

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
private def smallNbr (i : ℕ) : ℕ := (0x31a370063ab700372740061ab000338dc001b01e000b93700128730031aa800318ca00218a400271a400631a400333880033384003b19a00224520022492002261400224d0004c0e0004c2900046221005a4f100544e10042030004a730006662d00414150068128006653c0021018002110813002302300070830007083000689d802bcb5002b8ad802b68c000c4ac8023aea002e8aa000b843001a043000a2030030003000211300221dd001f44f001748f002b493001b0b080194a88009ce80009cf00011cc000690f0007a2e0007a0e00058c0500984070098507009c10100881ab748008b268008760c004181c00190bc005917c00a229c003e1ac00b625c003a33c00a672000c652400c36c000d1648006122800a152000b36e000c5f30008e630004d63000c31b00087630004d71000a8b180029f1000c923400c10340090a300085230008420001c0080016c28801820040283044024304402600001460028000a000300a4200000442800300280000489012000900001b004800300004082460408008800102880a000006010805001080021044018004400500144200014900024090300000002608060020800440602244000c0000a0c0060000009084300900006000300618000088018008b000000220110c0001142001100021110422100001c2000018000a004200a090004800108480910800808140080800300001430441000144010020011003007fbff007fbff007fafe0077bb4007bbff007b7ff005f7fd007f7fd00735feff803fefd803feff803feef001b6f3003f1ff803fdff803fdf8007fe0780bddff77c00dfffc00ffffc00eff7c00ffff800ffffc00eff3c00fffbc00ecf8801cf07402 >>> (28*i)) % (2^28)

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
private lemma smaller3 : ∀ t : Fin 50, smallerTest (129 + t.val) := by decide +kernel

lemma smaller : ∀ i ∈ I, ∀ j : Fin 28,
    (smallNbr i).testBit j = true → j.val ∈ nbr i ∨ i ∈ nbr j.val := by
  intro i hmem
  have bound : i < 179 := mem_range.mp hmem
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
  · have hkI : k ∈ I := mem_range.mpr (lt_trans low (by decide : 28 < 179))
    exact False.elim (lt_asymm (lt_trans lt (ordered j hj k jk).1) (ordered k hkI i ki).1)
  · exact Or.inr (Or.inr ⟨⟨k,low⟩,ki,kj⟩)
end XFour.Extension
