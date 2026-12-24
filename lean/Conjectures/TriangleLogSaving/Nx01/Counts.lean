import Conjectures.TriangleLogSaving.Nx01.Catalog
import Mathlib.Order.Interval.Finset.Nat

namespace XFour
open Finset
namespace TableSize

-- The supports are ordered first by size and then by number of parent rows.
def kind (F : Finset ℕ) : ℕ × ℕ := (F.card, (F ∩ range 28).card)
def band (n : ℕ) : ℕ × ℕ :=
  if n < 267 then (2,0) else if n < 586 then (3,3) else if n < 1409 then (3,2) else (3,0)

private abbrev checkedTest (n : ℕ) := tag (S n) = n ∧ kind (S n) = band n

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked0 : ∀ t : Fin 135, checkedTest (0 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked1 : ∀ t : Fin 132, checkedTest (135 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked2 : ∀ t : Fin 160, checkedTest (267 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked3 : ∀ t : Fin 159, checkedTest (427 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked4 : ∀ t : Fin 139, checkedTest (586 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked5 : ∀ t : Fin 139, checkedTest (725 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked6 : ∀ t : Fin 136, checkedTest (864 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked7 : ∀ t : Fin 139, checkedTest (1000 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked8 : ∀ t : Fin 135, checkedTest (1139 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked9 : ∀ t : Fin 135, checkedTest (1274 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma checked10 : ∀ t : Fin 64, checkedTest (1409 + t.val) := by decide +kernel

lemma checked : ∀ n ∈ range 1473, tag (S n) = n ∧ kind (S n) = band n := by
  intro n hmem
  have bound : n < 1473 := mem_range.mp hmem
  change checkedTest n
  by_cases small0 : n < 135
  · have aux := checked0 ⟨n,by omega⟩
    simpa only [Nat.zero_add] using aux
  by_cases small1 : n < 267
  · have aux := checked1 ⟨n - 135,by omega⟩
    change checkedTest (135 + (n - 135)) at aux
    rwa [Nat.add_sub_of_le (show 135 ≤ n by omega)] at aux
  by_cases small2 : n < 427
  · have aux := checked2 ⟨n - 267,by omega⟩
    change checkedTest (267 + (n - 267)) at aux
    rwa [Nat.add_sub_of_le (show 267 ≤ n by omega)] at aux
  by_cases small3 : n < 586
  · have aux := checked3 ⟨n - 427,by omega⟩
    change checkedTest (427 + (n - 427)) at aux
    rwa [Nat.add_sub_of_le (show 427 ≤ n by omega)] at aux
  by_cases small4 : n < 725
  · have aux := checked4 ⟨n - 586,by omega⟩
    change checkedTest (586 + (n - 586)) at aux
    rwa [Nat.add_sub_of_le (show 586 ≤ n by omega)] at aux
  by_cases small5 : n < 864
  · have aux := checked5 ⟨n - 725,by omega⟩
    change checkedTest (725 + (n - 725)) at aux
    rwa [Nat.add_sub_of_le (show 725 ≤ n by omega)] at aux
  by_cases small6 : n < 1000
  · have aux := checked6 ⟨n - 864,by omega⟩
    change checkedTest (864 + (n - 864)) at aux
    rwa [Nat.add_sub_of_le (show 864 ≤ n by omega)] at aux
  by_cases small7 : n < 1139
  · have aux := checked7 ⟨n - 1000,by omega⟩
    change checkedTest (1000 + (n - 1000)) at aux
    rwa [Nat.add_sub_of_le (show 1000 ≤ n by omega)] at aux
  by_cases small8 : n < 1274
  · have aux := checked8 ⟨n - 1139,by omega⟩
    change checkedTest (1139 + (n - 1139)) at aux
    rwa [Nat.add_sub_of_le (show 1139 ≤ n by omega)] at aux
  by_cases small9 : n < 1409
  · have aux := checked9 ⟨n - 1274,by omega⟩
    change checkedTest (1274 + (n - 1274)) at aux
    rwa [Nat.add_sub_of_le (show 1274 ≤ n by omega)] at aux
  have aux := checked10 ⟨n - 1409,by omega⟩
  change checkedTest (1409 + (n - 1409)) at aux
  rwa [Nat.add_sub_of_le (show 1409 ≤ n by omega)] at aux

lemma recoverTag (n : ℕ) (hn : n ∈ range 1473) : tag (S n) = n := (checked n hn).1

lemma injective : Set.InjOn S (↑(range 1473) : Set ℕ) := by
  intro n hn m hm he
  exact (recoverTag n hn).symm.trans ((congrArg tag he).trans (recoverTag m hm))

lemma countBand (k p lo hi : ℕ) (hbound : hi ≤ 1473)
    (h : ∀ n < 1473, band n = (k,p) ↔ lo ≤ n ∧ n < hi) :
    cnt k p = hi - lo := by
  have hf : ((range 1473).filter fun n => (S n).card = k ∧ (S n ∩ range 28).card = p) =
      Ico lo hi := by
    ext n
    rw [mem_filter, mem_Ico]
    by_cases hn : n ∈ range 1473
    · rw [and_iff_right hn, ← h n (mem_range.mp hn), ← (checked n hn).2, kind, Prod.mk.injEq]
    · simp only [hn,false_and,false_iff]
      rw [mem_range] at hn
      omega
  have sub : (↑(Ico lo hi) : Set ℕ) ⊆ ↑(range 1473) :=
    fun _ hn => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hn).2 hbound)
  rw [cnt,catalog,filter_image,hf,card_image_of_injOn (injective.mono sub),Nat.card_Ico]

end TableSize
open TableSize in
lemma sizes : catalog.card = 1473 ∧ cnt 2 0 = 267 ∧ cnt 3 3 = 319 ∧ cnt 3 2 = 823 ∧
    cnt 3 0 = 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [catalog,card_image_of_injOn injective,card_range]
  · exact countBand 2 0 0 267 (by decide) (by
      intro n hn
      unfold band
      split_ifs <;> norm_num <;> omega)
  · exact countBand 3 3 267 586 (by decide) (by
      intro n hn
      unfold band
      split_ifs <;> norm_num <;> omega)
  · exact countBand 3 2 586 1409 (by decide) (by
      intro n hn
      unfold band
      split_ifs <;> norm_num <;> omega)
  · exact countBand 3 0 1409 1473 (by decide) (by
      intro n hn
      unfold band
      split_ifs <;> norm_num <;> omega)

end XFour
