import Conjectures.CenterManuscripts.GoelRationalQuotients.G33Parity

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
namespace SparseRat.Power

def RootSeries (B d : ℕ) (f : ℕ → ℚ) :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℚ), Represents B f a b ∧
    ∀ i, ∃ c : ℚ, Box B c ∧ 0 < c ∧ c^d = b i

variable {B d r : ℕ} {l : Terms} {f : ℕ → ℚ}

theorem RootSeries.series (hf : RootSeries B d f) : Series B f := by
  obtain ⟨ι,_,a,b,h,_⟩ := hf
  exact ⟨ι,_,a,b,h⟩

theorem RootSeries.collect (hf : RootSeries B d f) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℚ),
      Represents (collectCost B) f a b ∧ Function.Injective b ∧
        ∀ i, ∃ c : ℚ, Box (collectCost B) c ∧ 0 < c ∧ c^d = b i := by
  classical
  obtain ⟨ι,_,a,b,⟨r,ha,hb,hp,he⟩,hroot⟩ := hf
  let s := univ.image b
  let c (t : ℚ) := ∑ i ∈ univ with b i = t, a i
  have hs : ∀ i ∈ (univ : Finset ι), b i ∈ s := fun i hi ↦ mem_image_of_mem b hi
  have ht (t : s) : Box B (t:ℚ) ∧ 0 < (t:ℚ) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp t.property
    rw [← hi]
    exact ⟨hb i,hp i⟩
  refine ⟨s, inferInstance, fun t ↦ c t, fun t ↦ t, ⟨?_,?_,?_,?_,?_⟩, Subtype.val_injective,?_⟩
  · rw [Fintype.card_coe]
    exact card_image_le.trans (r.trans (Nat.le_add_right ..))
  · intro t
    exact (box_sum _ a ((card_filter_le ..).trans r) (fun i _ ↦ ha i)).mono (Nat.le_add_left ..)
  · exact fun t ↦ (ht t).1.mono (Nat.le_add_right ..)
  · exact fun t ↦ (ht t).2
  · intro n
    rw [he, sum_coe_sort s (fun t ↦ c t * t ^ n)]
    refine (sum_fiberwise_of_maps_to hs (fun i ↦ a i * b i ^ n)).symm.trans ?_
    refine sum_congr rfl fun t _ ↦ ?_
    unfold c
    rw [sum_mul]
    exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  · intro t
    obtain ⟨i,_,hi⟩ := mem_image.mp t.property
    obtain ⟨u,hu,hp,eq⟩ := hroot i
    exact ⟨u,hu.mono (Nat.le_add_right ..),hp,eq.trans hi⟩

def baseCost (B d : ℕ) := B + 3^(B * (2*d)) + 3^(B + 3^(B * (2*d)))

theorem split_root (h : mass l ≤ B) (hl : valid l) (hd : 2 ≤ d) (hr : r < 2*d) :
    RootSeries (baseCost B d) d (fun m ↦ seq l ((2*d)*m+r)) := by
  let u (i : Fin l.length) := (l.get i).1
  let v (i : Fin l.length) := (l.get i).2
  have bx (i) : Box B (u i) ∧ Box B (v i) := term_box h (List.get_mem l i)
  have pb (i) {j} (hj : j ≤ 2*d) : Box (3^(B * (2*d))) (v i ^ j) := by
    apply of_height
    rw [absLogHeight₁_pow,Nat.cast_mul,mul_comm (B:ℝ)]
    exact mul_le_mul (Nat.cast_le.mpr hj) (bx i).2.height (absLogHeight₁_nonneg _) (by positivity)
  have h1 := (Nat.le_add_right B (3^(B*(2*d)))).trans (Nat.le_add_right _ (3^(B+3^(B*(2*d)))))
  have h2 : 3^(B * (2*d)) ≤ baseCost B d :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  refine ⟨Fin l.length,inferInstance,fun i ↦ u i * v i^r,fun i ↦ v i^(2*d),
    ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [Fintype.card_fin]
    exact (Nat.le_add_right ..).trans (h.trans h1)
  · exact fun i ↦ ((bx i).1.mul (pb i hr.le)).mono (Nat.le_add_left ..)
  · exact fun i ↦ (pb i le_rfl).mono h2
  · intro i
    change 0 < v i ^ (2*d)
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (hl _ (List.get_mem l i))) d
  · intro m
    refine (seq_as_sum l _).trans (sum_congr rfl (fun i _ ↦ ?_))
    simp only [u,v,pow_add,pow_mul]
    ring
  · exact fun i ↦ ⟨v i^2,(pb i (by omega)).mono h2,
      sq_pos_of_ne_zero (hl _ (List.get_mem l i)),(pow_mul _ _ _).symm⟩
end SparseRat.Power
