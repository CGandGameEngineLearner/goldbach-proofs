import Conjectures.TriangleLogSaving.Pa05.OV.Catalog
import Mathlib.Order.Interval.Finset.Nat

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset
namespace TableSize

def band (n : ℕ) : ℕ := if n < 187 then 2 else 3
def test (n : ℕ) := tag (S n) = n ∧ (S n).card = band n
instance (n : ℕ) : Decidable (test n) := by unfold test; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked0 : ∀ j : Fin 85, test (0+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked85 : ∀ j : Fin 85, test (85+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked170 : ∀ j : Fin 85, test (170+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked255 : ∀ j : Fin 85, test (255+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked340 : ∀ j : Fin 85, test (340+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked425 : ∀ j : Fin 85, test (425+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked510 : ∀ j : Fin 85, test (510+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked595 : ∀ j : Fin 85, test (595+j.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma checked680 : ∀ j : Fin 2, test (680+j.val) := by decide +kernel

lemma allTest (n : ℕ) (hn : n < 682) : test n := by
  by_cases h0 : n < 85
  · have q := checked0 ⟨n-0,by omega⟩
    change test (0+(n-0)) at q
    rwa [show 0+(n-0) = n by omega] at q
  by_cases h85 : n < 170
  · have q := checked85 ⟨n-85,by omega⟩
    change test (85+(n-85)) at q
    rwa [show 85+(n-85) = n by omega] at q
  by_cases h170 : n < 255
  · have q := checked170 ⟨n-170,by omega⟩
    change test (170+(n-170)) at q
    rwa [show 170+(n-170) = n by omega] at q
  by_cases h255 : n < 340
  · have q := checked255 ⟨n-255,by omega⟩
    change test (255+(n-255)) at q
    rwa [show 255+(n-255) = n by omega] at q
  by_cases h340 : n < 425
  · have q := checked340 ⟨n-340,by omega⟩
    change test (340+(n-340)) at q
    rwa [show 340+(n-340) = n by omega] at q
  by_cases h425 : n < 510
  · have q := checked425 ⟨n-425,by omega⟩
    change test (425+(n-425)) at q
    rwa [show 425+(n-425) = n by omega] at q
  by_cases h510 : n < 595
  · have q := checked510 ⟨n-510,by omega⟩
    change test (510+(n-510)) at q
    rwa [show 510+(n-510) = n by omega] at q
  by_cases h595 : n < 680
  · have q := checked595 ⟨n-595,by omega⟩
    change test (595+(n-595)) at q
    rwa [show 595+(n-595) = n by omega] at q
  by_cases h680 : n < 682
  · have q := checked680 ⟨n-680,by omega⟩
    change test (680+(n-680)) at q
    rwa [show 680+(n-680) = n by omega] at q
  omega

lemma recoverTag (n : ℕ) (hn : n ∈ range 682) : tag (S n) = n := (allTest n (mem_range.mp hn)).1

lemma injective : Set.InjOn S (↑(range 682) : Set ℕ) := by
  intro n hn m hm he
  exact (recoverTag n hn).symm.trans ((congrArg tag he).trans (recoverTag m hm))

lemma countBand (k lo hi : ℕ) (hbound : hi ≤ 682)
    (h : ∀ n < 682, band n = k ↔ lo ≤ n ∧ n < hi) :
    cnt k = hi - lo := by
  have hf : ((range 682).filter fun n => (S n).card = k) = Ico lo hi := by
    ext n
    rw [mem_filter, mem_Ico]
    by_cases hn : n ∈ range 682
    · rw [and_iff_right hn, ← h n (mem_range.mp hn), (allTest n (mem_range.mp hn)).2]
    · simp only [hn,false_and,false_iff]
      rw [mem_range] at hn
      omega
  have sub : (↑(Ico lo hi) : Set ℕ) ⊆ ↑(range 682) :=
    fun _ hn => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hn).2 hbound)
  rw [cnt,catalog,filter_image,hf,card_image_of_injOn (injective.mono sub),Nat.card_Ico]

end TableSize
open TableSize in
lemma sizes : cnt 2 = 187 ∧ cnt 3 = 495 := by
  constructor
  · exact countBand 2 0 187 (by decide) (by
      intro n hn
      unfold band
      split_ifs <;> omega)
  · exact countBand 3 187 682 (by decide) (by
      intro n hn
      unfold band
      split_ifs <;> omega)

end XFour
