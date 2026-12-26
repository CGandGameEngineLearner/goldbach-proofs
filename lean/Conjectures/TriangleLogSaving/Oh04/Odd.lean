import Conjectures.TriangleLogSaving.Oh04.Base
import Conjectures.TriangleLogSaving.Oe02.ModelLift
namespace OI
open Finset OE JG13KPrime

def laws := D.powerset.filter fun W =>
  Even W.card ∧ ∀ U ∈ old, Even (U ∩ W).card

def five : List ℕ := [30,37,103,121,173]

private lemma no_relation : ∀ l ∈ five.sublists, OE.fold ep l = 0 → l = [] := by
  decide +kernel

set_option maxRecDepth 8000 in
lemma odd_check {W : Finset ℕ} (hW : W ∈ laws) (e47 : Even (row 47 ∩ W).card) :
    ∀ i ∈ lost, Even (row i ∩ W).card := by
  obtain ⟨hD,he,hk⟩ := mem_filter.mp hW
  let z := listMask W.toList 0
  have sums (S : Finset ℕ) : ∑ i ∈ S, dig z i = ((S ∩ W).card : ZMod 2) := by
    have h (i : ℕ) : dig z i = if i ∈ W then 1 else 0 := by
      simp only [dig,z,listMask_zero_testBit,List.contains_iff_mem,mem_toList]
    simp_rw [h]
    rw [← sum_filter,show S.filter (· ∈ W) = S ∩ W by ext; simp]
    simp
  have carry (i : ℕ) : Even (row i ∩ W).card ↔ rowParity z i = 0 := by
    rw [rowParity,sums,even_iff_two_dvd,ZMod.natCast_eq_zero_iff]
  have hz : ∑ i ∈ D, dig z i = 0 := by
    rw [sums,inter_eq_right.mpr (mem_powerset.mp hD),ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp he
  let X := support (rowMask z)
  have incl : ∀ i ∈ X, i ∈ five := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    have odd' := ((rowMask_bit z i).mp ht).2
    have h47 : i ≠ 47 := by
      rintro rfl
      exact zero_ne_one (((carry _).mp e47).symm.trans odd')
    have hl : i ∈ lost := by
      by_contra hh
      have eq := (carry i).mp (hk _ (mem_image_of_mem row (mem_sdiff.mpr ⟨hi,hh⟩ : i ∈ keep)))
      exact zero_ne_one (eq.symm.trans odd')
    simp only [lost,mem_insert,mem_singleton] at hl
    simp only [five,List.mem_cons,List.not_mem_nil,or_false]
    simpa only [h47, false_or] using hl
  let l := five.filter fun i => decide (i ∈ X)
  have sl : l.Sublist five := List.filter_sublist
  have eq : l.toFinset = X := by
    ext i
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp (incl i)
  have e := no_relation l (List.mem_sublists.mpr sl)
    (rowMask_ep hz ((show five.Nodup by decide).sublist sl) eq)
  have nul : X = ∅ := by rw [← eq,e,List.toFinset_nil]
  intro i hi
  rw [carry]
  have inI : i ∈ I := (show lost ⊆ I by decide) hi
  have h0 : (rowMask z).testBit i = false := Bool.eq_false_iff.mpr fun ht =>
    have h : i ∈ X := mem_filter.mpr ⟨inI,ht⟩
    by simp [nul] at h
  simpa [dig_rowMask,inI] using (dig_eq_zero (rowMask z) i).mpr h0
end OI
