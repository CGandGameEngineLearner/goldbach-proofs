import Conjectures.TriangleLogSaving.Mbr10.Forms

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace MBR

variable {ι : Type} {U : Finset ι} {M T : ℝ} {z : ι → ℝ} {x : ι → Act → ℝ}

theorem local_actions (hl : Local z U M)
    (hx : ∀ i ∈ U, ∀ o, |x i o-z i| ≤ 1) :
    Local (fun p : ι × Act => x p.1 p.2) (U ×ˢ univ) (15*M) := by
  intro y
  let A := slice z U (y-1)
  let B := slice z U y
  let C := slice z U (y+1)
  have hs : slice (fun p : ι × Act => x p.1 p.2) (U ×ˢ univ) y ⊆
      ((A ∪ B) ∪ C) ×ˢ univ := by
    rintro ⟨i,o⟩ h
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp h
    have hi : i ∈ U := (mem_product.mp hm).1
    obtain ⟨h3,h4⟩ := abs_le.mp (hx i hi o)
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    rw [mem_union,mem_union]
    rcases le_total (z i) y with he|he
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hi,by linarith,by linarith⟩))
    rcases le_total (z i) (y+1) with hh|hh
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hi,he,hh⟩))
    · exact Or.inr (mem_filter.mpr ⟨hi,hh,by linarith⟩)
  have hh := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hs)
  rw [card_product,Nat.cast_mul,show ((univ:Finset Act).card:ℝ) = 5 by simp [Act]] at hh
  refine hh.trans ?_
  have hc := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (A ∪ B) C)
  have hb := (Nat.cast_le (α:=ℝ)).mpr (card_union_le A B)
  rw [Nat.cast_add] at hc hb
  have ha : (A.card:ℝ) ≤ M := hl _
  have hbb : (B.card:ℝ) ≤ M := hl _
  have hcc : (C.card:ℝ) ≤ M := hl _
  linarith

theorem actions_weak (ht : 1 ≤ T) (hm : 0 ≤ M)
    (hl : Local (fun p : ι × Act => x p.1 p.2) (U ×ˢ univ) M)
    (hz : ∀ i ∈ U, ∀ o, T ≤ x i o) (p q : Plan ι) :
    |value2 U (Kernel.matrix T x) p q| ≤
      Beta.bound * (√T*M) * (wtSq U p + wtSq U q) := by
  have hh := Beta.weak ht hm hl (fun k hk => hz k.1 (mem_product.mp hk).1 k.2)
    (fun k => p k.1 k.2) (fun k => q k.1 k.2)
  simpa only [sum_product,Beta.reEnergy,wtSq,value2,Kernel.matrix] using hh

structure Controlled (K : ℕ) (B : ℝ) (U : Finset ι) (x : ι → Act → ℝ) : Prop where
  domain : ∀ i ∈ U, ∀ o, x i o ∈ Set.Icc (ht K) (2*ht K)
  upper : Local (fun p : ι × Act => x p.1 p.2) (U ×ˢ univ) (15*(B*log (ht K)))

theorem menu_controlled [DecidableEq ι] {K : ℕ} {d B c : ℝ} {S R : Finset ι}
    (h : Sites K d B c z U S R) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hK : 2 ≤ K) (hL : 1 ≤ log (ht K)) :
    Controlled K B U (menu (ht K) (d/4) S z) := by
  constructor
  · intro i hi o
    exact Set.Ico_subset_Icc_self (menu_bounds h hd hd' hK hL i hi o).1
  · exact local_actions h.localCount (fun i hi o => (menu_bounds h hd hd' hK hL i hi o).2.trans
      (div_le_one_of_le₀ hL (by linarith)))

theorem control_bound {K : ℕ} {B : ℝ} (hK : 2 ≤ K) (hb : 0 < B)
    (h : Controlled K B U x) (p q : Plan ι) :
    |value2 U (Kernel.matrix (ht K) x) p q| ≤
      Beta.bound * ((K:ℝ)*(15*(B*log (ht K)))) * (wtSq U p + wtSq U q) := by
  have hT := ht_gt hK
  have hL := log_pos hT
  simpa only [sqrt_ht] using actions_weak hT.le (by positivity) h.upper
    (fun i hi o => (h.domain i hi o).1) p q

end MBR
end
