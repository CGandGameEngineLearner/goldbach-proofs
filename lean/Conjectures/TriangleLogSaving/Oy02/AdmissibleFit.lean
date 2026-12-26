import Conjectures.TriangleLogSaving.Oy02.Admissible

namespace F.OX
open Finset
open scoped Classical

private def ceilings : List ℕ := [
  0x5fffffffff80000a8a0aa8fffeaa8aaa2fdfbffffe00,
  0x7fffffffdffcf7555554400f54155501403bfff,
  0x5ffff800007ffdf1555fff28a95053ff7a0a2bfc01df,
  0x5ffff800007ffdf5656fcfa8a9156f334a0aa3fc01ef,
  0xd800001414000000000200000000788008cc41df]

private def topMask (n : ℕ) : ℕ :=
  if n = 4690 ∨ (4219 ≤ n ∧ n ≤ 4226) then ceilings.getD 0 0
  else if n = 849 ∨ 2294 ≤ n ∧ n ≤ 3085 ∨ n = 3095 then ceilings.getD 1 0
  else if n = 1848 ∨ n = 1856 ∨ n = 4117 ∨ n = 3419 ∨ n = 4478 then ceilings.getD 3 0
  else if 4470 ≤ n ∨ n ∈ [3518,3092,3516,3090] then ceilings.getD 2 0
  else ceilings.getD 4 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem ceiling_test : ∀ m ∈ ceilings, Shield.tri m = false := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 160000000 in
private theorem fit_rows : ∀ n ∈ passiveSet,
    lawWt (ccode n) ≤ 85 ∧
    (∀ m ∈ lawMasks, lawWt (ccode n &&& m) % 2 = 0) ∧
    topMask n ∈ ceilings ∧
    (∀ i ∈ I \ L, Family.different (ccode n) (code i) = true ∧
      ((topMask n).testBit i = true ∨ Shield.cut (code i) (ccode n) = false)) := by
  decide +kernel

theorem cut_E {n : ℕ} (hn : n ∈ passiveSet) : cut n ∈ E := by
  rw [cut_paint]
  obtain ⟨hc,hp,ht,hr⟩ := fit_rows n hn
  have hd : paint (ccode n) ⊆ D := filter_subset _ _
  have hb (b : Bool) : Family.lit (ccode n) b ∉ B := by
    intro he
    obtain ⟨i,hi,e⟩ := mem_image.mp he
    exact Family.different_ok (hr i hi).1 b false e.symm
  have hs : small (paint (ccode n)) := ⟨hd,hb false,by rwa [lawWt_eq]⟩
  refine mem_filter.mpr ⟨mem_powerset.mpr hd,hs,?_,(free_iff hs).mpr
    (roof_clear _ _ hd (hb false) (hb true) (ceiling_test _ ht) ?_)⟩
  · rw [ok_iff_masks]
    intro m hm
    rw [lawMeet,Nat.even_iff]
    exact hp m hm
  · intro i hi h
    exact (hr i hi).2.resolve_right (by simp [Shield.mix_cut h])

theorem deck_E {k i j u v : ℕ} (hk : k = 7 ∨ k = 11) (hp : Params i j u v) :
    deck k i j u v ⊆ E := by
  refine union_subset ((couple_sub k).trans (sample_sub (by omega))) ?_
  intro C hC
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hC
  exact cut_E (List.mem_toFinset.mp (passive_subset hp hn))

end F.OX
