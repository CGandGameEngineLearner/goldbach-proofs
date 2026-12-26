import Conjectures.TriangleLogSaving.Pb06.Safety0
import Conjectures.TriangleLogSaving.Pb06.Safety1
import Conjectures.TriangleLogSaving.Pb06.Safety2
import Conjectures.TriangleLogSaving.Pb06.Safety3
import Conjectures.TriangleLogSaving.Pb06.Master
import Conjectures.TriangleLogSaving.Pb06.SafetyNorm

/- The packed rows in each certificate use the original F.idx order,
followed by 14 supplement rows. This links those rows to F.B. -/

namespace PBGuard
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem retained : (range 169).image F.idx = F.I \ F.L := by decide +kernel

def supp (t : ℕ) := (range 14).image fun i => ouRM t (169+i)

theorem rowSet_union (t : ℕ)
    (h : ∀ i ∈ List.range 169, ouRM t i = F.code (F.idx i)) :
    rowSet t = F.B ∪ (supp t).image F.paint := by
  have base (i : ℕ) (hi : i < 169) : ouRow t i = F.r (F.idx i) := by
    change F.paint (ouRM t i) = F.paint (F.code (F.idx i))
    rw [h i (List.mem_range.mpr hi)]
  rw [F.B, ← retained, image_image, supp, image_image]
  ext C
  simp only [rowSet, mem_union, mem_image, mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases ha : i < 169
    · exact Or.inl ⟨i,ha,(base i ha).symm⟩
    exact Or.inr ⟨i-169, by omega, by rw [Nat.add_sub_of_le (by omega : 169 ≤ i)]; rfl⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨i, by omega, base i hi⟩
    · exact ⟨169+i, by omega, rfl⟩

theorem holds (t : ℕ) (proof : Outcome t) :
    F.free (rowSet t) ∧ F.safe F.pos (rowSet t) := by
  classical
  refine ⟨eq_empty_iff_forall_notMem.mpr ?_, proof.2⟩
  intro S hS
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
  exact proof.1 S h₁ h₂

end PBGuard

namespace F.Cup.PB06
open Finset PBGuard

private def normCode (i : ℕ) : ℕ :=
  if (paint (extra i)).card ≤ 85 then extra i else full ^^^ extra i

private theorem paintNorm (i : ℕ) : paint (normCode i) = normRow i := by
  unfold normCode normRow
  split
  · rfl
  · ext x
    by_cases hx : x < 171
    · simp only [paint, D, mem_filter, mem_range, mem_sdiff, full, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, decide_eq_true hx]
      simp [hx]
    · simp [paint, D, hx]

private theorem suppEq (t : ℕ) (S : Finset ℕ)
    (h : ∀ i ∈ List.range 169, ouRM t i = F.code (F.idx i))
    (hh : supp t = S.image normCode) :
    rowSet t = B ∪ S.image normRow := by
  rw [rowSet_union t h, hh, image_image]
  congr 1
  exact image_congr (fun i _ => paintNorm i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem union0 :
    rowSet tbl0 = B ∪ (trial 1856 2297 1848).image normRow :=
  suppEq _ _ (by decide +kernel) (by decide +kernel)

theorem success0 :
    free (B ∪ (trial 1856 2297 1848).image normRow) ∧
    safe pos (B ∪ (trial 1856 2297 1848).image normRow) := by
  rw [← union0]
  exact holds _ win0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem union1 :
    rowSet tbl1 = B ∪ (trial 3090 4 2639).image normRow :=
  suppEq _ _ (by decide +kernel) (by decide +kernel)

theorem success1 :
    free (B ∪ (trial 3090 4 2639).image normRow) ∧
    safe pos (B ∪ (trial 3090 4 2639).image normRow) := by
  rw [← union1]
  exact holds _ win1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem union2 :
    rowSet tbl2 = B ∪ (trial 3090 2 2639).image normRow :=
  suppEq _ _ (by decide +kernel) (by decide +kernel)

theorem success2 :
    free (B ∪ (trial 3090 2 2639).image normRow) ∧
    safe pos (B ∪ (trial 3090 2 2639).image normRow) := by
  rw [← union2]
  exact holds _ win2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem union3 :
    rowSet tbl3 = B ∪ (trial 3090 8 2639).image normRow :=
  suppEq _ _ (by decide +kernel) (by decide +kernel)

theorem success3 :
    free (B ∪ (trial 3090 8 2639).image normRow) ∧
    safe pos (B ∪ (trial 3090 8 2639).image normRow) := by
  rw [← union3]
  exact holds _ win3

end F.Cup.PB06
