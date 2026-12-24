import Conjectures.CenterManuscripts.GoelRationalQuotients.G17Series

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

variable {B C n : ℕ} {f : ℕ → ℚ}

def collectCost (B : ℕ) := B + 3^(B*(B+2))

theorem Series.collect (hf : Series B f) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℚ),
      Represents (collectCost B) f a b ∧ Function.Injective b := by
  classical
  obtain ⟨ι,_,a,b,r,ha,hb,hp,he⟩ := hf
  let s := univ.image b
  let c (t : ℚ) := ∑ i ∈ univ with b i = t, a i
  have hs : ∀ i ∈ (univ : Finset ι), b i ∈ s := fun i hi ↦ mem_image_of_mem b hi
  have ht (t : s) : Box B (t:ℚ) ∧ 0 < (t:ℚ) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp t.property
    rw [← hi]
    exact ⟨hb i,hp i⟩
  refine ⟨s, inferInstance, fun t ↦ c t, fun t ↦ t, ⟨?_,?_,?_,?_,?_⟩, Subtype.val_injective⟩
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

theorem Represents.ne_zero {ι : Type} [Fintype ι] {a b : ι → ℚ}
    (r : Represents B f a b) (hf : f ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hf (funext fun n ↦ by simp [r.2.2.2.2])

def uniqueAt (B : ℕ) := domStart (collectCost B) (collectCost B * collectCost B) (collectCost B)

theorem Series.nonzero (hf : Series B f) (h : f ≠ 0) (hn : uniqueAt B ≤ n) : f n ≠ 0 := by
  obtain ⟨ι,_,a,b,r,inj⟩ := hf.collect
  have ha := r.ne_zero h
  obtain ⟨size,ca,cb,bp,e⟩ := r
  rw [e]
  refine relation_impossible ha cb bp inj (fun i k hk ↦ (ca i).rel (ca k) hk) ?_
  refine le_trans ?_ hn
  unfold uniqueAt domStart
  gcongr

theorem Series.identity (hf : Series B f) (hn : uniqueAt B ≤ n) (hz : f n = 0) : f = 0 :=
  by_contra fun h ↦ hf.nonzero h hn hz

theorem Series.eq_of_value {g : ℕ → ℚ} (hf : Series B f) (hg : Series C g)
    (hn : uniqueAt (B+C) ≤ n) (he : f n = g n) : f = g := by
  have hz := (hf.sub hg).identity hn (sub_eq_zero.mpr he)
  exact funext fun m ↦ sub_eq_zero.mp (congrFun hz m)
end SparseRat
