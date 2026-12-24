import Conjectures.CenterManuscripts.GoelRationalQuotients.G27Augment

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat

variable {ι : Type} [Fintype ι] {b : ι → ℚ} {M C n : ℕ} {x : ℚ}

def extractAt (M C : ℕ) := domStart M (3^C) M
def extracted (M C : ℕ) := M + 3^C

theorem first_nonzero (size : Fintype.card ι ≤ M) (hb : ∀ i, Box M (b i))
    (hp : ∀ i, 0 < b i) (inj : Function.Injective b)
    {z : Option ι → ℚ} (nz : z ≠ 0) (he : z ⬝ᵥ augmented x b n = 0)
    (hz : absLogHeight z ≤ C) (hn : extractAt M C ≤ n) : z none ≠ 0 := by
  intro h
  let a (i : ι) := z (some i)
  have na : a ≠ 0 := by
    intro e
    apply nz
    funext i
    cases i with
    | none => exact h
    | some j => exact congrFun e j
  have hd : domStart M (3^C) (Fintype.card ι) ≤ n := by
    apply le_trans _ hn
    unfold extractAt domStart
    gcongr
  have hnz := relation_impossible na hb hp inj
    (fun i k hk ↦ coefficient_ratio z hz (some i) (some k) hk) hd
  apply hnz
  simpa [dotProduct,Fintype.sum_option,h,augmented,a] using he

theorem extract_value {z : Option ι → ℚ} (ne : z none ≠ 0)
    (he : z ⬝ᵥ augmented x b n = 0) :
    x = ∑ i, -(z (some i) / z none) * b i ^ n := by
  have e : z none * x + ∑ i, z (some i) * b i ^ n = 0 := by
    simpa only [dotProduct,Fintype.sum_option,augmented] using he
  apply mul_left_cancel₀ ne
  rw [mul_sum,eq_neg_of_add_eq_zero_left e,← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp

theorem extract_series (size : Fintype.card ι ≤ M) (hb : ∀ i, Box M (b i))
    (hp : ∀ i, 0 < b i) (inj : Function.Injective b)
    {z : Option ι → ℚ} (nz : z ≠ 0) (he : z ⬝ᵥ augmented x b n = 0)
    (hz : absLogHeight z ≤ C) (hn : extractAt M C ≤ n) :
    ∃ v, Series (extracted M C) v ∧ x = v n := by
  have ne := first_nonzero size hb hp inj nz he hz hn
  let a (i : ι) := -(z (some i) / z none)
  refine ⟨fun m ↦ ∑ i, a i * b i ^ m,
    ⟨ι,_,a,b,size.trans (Nat.le_add_right ..),?_,?_,hp,fun _ ↦ rfl⟩,extract_value ne he⟩
  · exact fun i ↦ (Box.neg (ratio_bound hz (some i) none : Box (3^C) _)).mono (Nat.le_add_left ..)
  · exact fun i ↦ (hb i).mono (Nat.le_add_right ..)
end SparseRat
