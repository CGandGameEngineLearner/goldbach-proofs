import Conjectures.TriangleLogSaving.Nx04.Incidence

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
private def smallNbr (i : ℕ) : ℕ := (0x41104000b19000088480022180000a12000050900001a04002f277006f333006f3870079b39003992e0079aab00030a000408a0006628c002403000672ac0027264000906000120480021140000880a0012011005695c005695c000498000406800054070003a3c000763a8005a198001100c0045711000604800577f0005008400480140010501001d7340015224000154000115180020444004120200062100061068004724c048020256802e87c002e81e802e8220008441002021800220748006e3000030348020e500014084002800f0013804801800d00218250012460000182b0028aed0039c408010422001028400120e10020e5c0032410802105700165120004828001404b8032511000880c00011de003d4dc803ccd2801d84800220f100325b3801f4f18033573802f1080040aa0000482800180280051808006100100901030091803001400100a108430000484100075df00072ed00057f70008141000408c000ad1fc00af1ec00cf1f400114200014404000498000822200064520009653000a00500010890001092000284400056660001ee7000355500050408001821000723500025e5000300300081480004b134002e13800cd13c0031f20009c5ac003cea8000c110006010800410180010a0400990f00070ad0004d1e0004120001c020001222800024100015008001c001002620500224010025004002007fbff007fbff007fbff007fbff007fbff007f7ff005f7ff007f7ff007f7feff803fefd803feff803feff803feff803fdff803fdff803fdf8007fe0780bddffffc00ffffc00ffffc00ffffc00ffff800ffffc00ffffc00ffffc00fff8801ff07402 >>> (28*i)) % (2^28)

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
private lemma smaller3 : ∀ t : Fin 46, smallerTest (129 + t.val) := by decide +kernel

lemma smaller : ∀ i ∈ I, ∀ j : Fin 28,
    (smallNbr i).testBit j = true → j.val ∈ nbr i ∨ i ∈ nbr j.val := by
  intro i hmem
  have bound : i < 175 := mem_range.mp hmem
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
  · have hkI : k ∈ I := mem_range.mpr (lt_trans low (by decide : 28 < 175))
    exact False.elim (lt_asymm (lt_trans lt (ordered j hj k jk).1) (ordered k hkI i ki).1)
  · exact Or.inr (Or.inr ⟨⟨k,low⟩,ki,kj⟩)
end XFour.Extension
