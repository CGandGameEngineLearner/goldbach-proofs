import Conjectures.Goldbach.GmSmoothedExplicitFormula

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
namespace MBR.Band

theorem gap_selection (s : Finset ℝ) (P : ℝ → Prop)
    (h : ∀ x ∈ s, ∀ y ∈ s, x < y → (∀ z ∈ s, z ∉ Set.Ioo x y) →
      ∃ z : ℝ, P z ∧ z ∈ Set.Ioo x y) :
    ∃ t : Finset ℝ, s.card ≤ t.card+1 ∧ ∀ z ∈ t, P z := by
  choose! f hf using h
  let t := ((s ×ˢ s).image fun xy => f xy.1 xy.2).filter P
  refine ⟨t,?_,fun z hz => (mem_filter.mp hz).2⟩
  apply card_le_of_interleaved
  intro x hx y hy hxy hxy'
  have hp := hf x hx y hy hxy hxy'
  exact ⟨f x y,mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,hp.1⟩,hp.2⟩

def realPoly {ι : Type} (s : Finset ι) (fq c : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ s, c i * exp (fq i * x)

theorem real_deriv {ι : Type} (s : Finset ι) (fq c : ι → ℝ) (x : ℝ) :
    HasDerivAt (realPoly s fq c) (realPoly s fq (fun i => c i * fq i) x) x := by
  unfold realPoly
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id' x).const_mul (fq i)).exp).const_mul (c i)
  convert h using 1
  ring

theorem real_count {ι : Type} (s : Finset ι) (fq c : ι → ℝ) (x₀ : ℝ)
    (hne : realPoly s fq c x₀ ≠ 0) (roots : Finset ℝ)
    (hroots : ∀ x ∈ roots, realPoly s fq c x = 0) :
    roots.card < s.card := by
  induction s using Finset.induction_on generalizing fq c x₀ roots with
  | empty => simp [realPoly] at hne
  | @insert i s hi ih =>
    let μ (j : ι) := fq j - fq i
    let g := realPoly (insert i s) μ c
    let d := realPoly s μ (fun j => c j * μ j)
    have he (x : ℝ) : g x = realPoly (insert i s) fq c x * exp (-(fq i * x)) := by
      unfold g realPoly
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_assoc,←exp_add]
      unfold μ
      rw [sub_mul,sub_eq_add_neg]
    have hd (x : ℝ) : HasDerivAt g (d x) x := by
      have hh := real_deriv (insert i s) μ c x
      have haux : realPoly (insert i s) μ (fun j => c j * μ j) x = d x := by
        unfold d realPoly
        rw [sum_insert hi]
        simp [μ]
      rw [haux] at hh
      exact hh
    have hgr (x : ℝ) (hx : x ∈ roots) : g x = 0 := by rw [he,hroots x hx,zero_mul]
    rw [card_insert_of_notMem hi]
    by_cases h0 : ∀ x, d x = 0
    · suffices he0 : roots = ∅ by simp [he0]
      by_contra hr
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hr
      have hc := is_const_of_deriv_eq_zero (f:=g) (fun x => (hd x).differentiableAt)
        (fun x => (hd x).deriv.trans (h0 x)) x₀ x
      rw [hgr x hx,he] at hc
      exact (mul_ne_zero hne (exp_pos _).ne') hc
    · push Not at h0
      obtain ⟨y,hy⟩ := h0
      have hgap (a : ℝ) (ha : a ∈ roots) (b : ℝ) (hb : b ∈ roots) (hab : a < b)
          (_ : ∀ z ∈ roots, z ∉ Set.Ioo a b) : ∃ z : ℝ, d z = 0 ∧ z ∈ Set.Ioo a b := by
        have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
        obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_zero (f':=d) hab hc.continuousOn
          ((hgr a ha).trans (hgr b hb).symm) (fun z _ => hd z)
        exact ⟨z,hz',hz⟩
      obtain ⟨t,ht,ht'⟩ := gap_selection roots (fun z => d z = 0) hgap
      have := ih μ (fun j => c j * μ j) y hy t ht'
      omega

end MBR.Band
end
