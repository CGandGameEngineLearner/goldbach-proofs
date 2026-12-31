import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorTransfer
import Conjectures.Erdos.P89.LevelLists

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include restricting the exceptional sets in the level argument to mixed pairs.
-/

noncomputable section
open Finset
open scoped Classical

open Real
open scoped ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}

variable {q : ι → Gauge P} {U₀ : ι → Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bi_loss (c : Scale.CrossData P) (C H B M Z : ℝ) :=
  B*((P.card:ℝ)^2/M) + 2*√(c.bill * price P C H B M Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_defect_count (c : Scale.CrossData P) (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ c.edges) (h : ∀ s ∈ D, Defect q U₀ I Z s) :
    (D.card:ℝ) ≤ √(c.bill * price P C H B M Z) := by
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_left (defect_energy a hn hi hz hh (hd.trans c.edges_subset) h)
    (Nat.cast_nonneg _))
  exact c.cs_on hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bi_exclusions (c : Scale.CrossData P) (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ c.edges)
    (h : ∀ s ∈ D, ¬∀ i ∈ I, (q i).level s ∈ (q i).regular (U₀ i) Z) :
    (D.card:ℝ) ≤ bi_loss c C H B M Z := by
  unfold bi_loss
  rw [two_mul]
  apply Classes.card_or (fun s => ¬Shown q U₀ I s) (Shown q U₀ I) (fun s _ => or_comm.mp (Classical.em _))
  · exact fun _ he => not_shown hn hi hm (he.trans (hd.trans c.edges_subset))
  intro E he hf
  have ho (s) (hs : s ∈ E) : Defect q U₀ I Z s ∨ Defect q U₀ I Z s.swap := by
    have hh := hf s hs
    by_contra! hc
    apply h s (he hs)
    intro i hi
    exact Gauge.regular_mem (hh _ hi) (fun h' => hc.1 ⟨hh,i,hi,h'⟩)
      (fun h' => hc.2 ⟨hh.swap,i,hi,h'⟩) (c.edges_subset (hd (he hs)))
  apply Classes.card_or _ _ ho
  · exact fun _ hs => bi_defect_count c a hn hi hz hh (hs.trans (he.trans hd))
  intro S hS h'
  rw [← card_image_of_injective _ Prod.swap_injective]
  apply bi_defect_count c a hn hi hz hh
  · intro s hs
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hs
    exact c.swap (hd (he (hS hs')))
  intro s hs
  obtain ⟨s,hs',rfl⟩ := mem_image.mp hs
  exact h' _ hs'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_levels (c : Scale.CrossData P) (a : Regular P C H) (q : ι → Gauge P)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) :
    ∃ D ⊆ P.offDiag, ((c.edges \ D).card:ℝ) ≤ bi_loss c C H B M Z ∧
      ∀ i ∈ I, ((D.image (q i).level).card:ℝ) ≤ M*Z^8*9 := by
  choose U hU using fun i => (q i).net hm (by exact_mod_cast a.nonempty)
  let D := c.edges.filter fun s => ∀ i ∈ I, (q i).level s ∈ (q i).regular (U i) Z
  refine ⟨D,(filter_subset ..).trans c.edges_subset,?_,?_⟩
  · apply bi_exclusions c a (fun i _ => hU i) hi hm hz hh sdiff_subset
    exact fun _ hs h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
  intro i hi
  have hs : D.image (q i).level ⊆ (q i).regular (U i) Z :=
    image_subset_iff.mpr fun s hs => (mem_filter.mp hs).2 i hi
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((hU i).regular_size a.nonempty Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_simultaneous (c : Scale.CrossData P) (r : Regular P C H) (X : Axis P F b) (ps : ι → Place F.K)
    (hi : (I.card:ℝ) + Module.finrank ℚ F.K ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z)
    (hh : Z^4 ≤ H) :
    ∃ D, Lists X ps I D (M*Z^8*9) ∧ ((c.edges \ D).card:ℝ) ≤ bi_loss c C H B M Z := by
  let J := I.disjSum (univ : Finset (Emb F))
  let q : ι ⊕ Emb F → Gauge P := Sum.elim (fun i => finite X (ps i)) (arch X)
  have hj : (J.card:ℝ) ≤ B := by
    unfold J
    rw [card_disjSum,card_univ,Nat.cast_add]
    simpa only [Emb,NumberField.Embeddings.card] using hi
  obtain ⟨D,hd,he,hb⟩ := bi_levels c r q hj hm hz hh
  refine ⟨D,⟨hd,?_,?_⟩,he⟩
  · intro i hi
    have hc := hb _ (inl_mem_disjSum.mpr hi)
    refine le_trans (Nat.cast_le.mpr (Classes.image_refine
      (f:=(q (Sum.inl i)).level) ?_)) hc
    intro s hs z hz' he
    change finiteLevel X (ps i) s = finiteLevel X (ps i) z at he
    exact (WithZero.exp_log (val_ne X (ps i) (hd hs))).symm.trans
      ((congrArg WithZero.exp he).trans (WithZero.exp_log (val_ne X (ps i) (hd hz'))))
  · have ha (σ : Emb F) (_ : σ ∈ univ) :
        ((D.image fun s => archVector X s σ).card:ℝ) ≤ M*Z^8*9 :=
      by
        have hq : (q (Sum.inr σ)).level = fun s => archVector X s σ := rfl
        rw [← hq]
        exact hb (Sum.inr σ) (inr_mem_disjSum.mpr (mem_univ σ))
    have hc := Small.tuple_bound (f:=archVector X) (by positivity) ha
    rw [card_univ,show Fintype.card (Emb F) = _ from NumberField.Embeddings.card F.K ℂ] at hc
    exact (Nat.cast_le.mpr (Classes.image_refine
      (f:=fun s => fun i : (univ : Finset (Emb F)) => archVector X s i)
      (fun _ _ _ _ hh => funext fun σ => congrFun hh ⟨σ, mem_univ _⟩))).trans hc

end Erdos89.Levels
end
