import Conjectures.TriangleLogSaving.Mbr10.Box

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset GoldbachR581
open scoped Classical Topology
noncomputable section
namespace MBR.Band

variable {ι : Type}

def side (f : ℂ → ℂ) (x c d : ℝ) :=
  Complex.I * ∫ y in c..d, logDeriv f (verticalPoint x y)

theorem side_im {f : ℂ → ℂ} {c d x A : ℝ} (hcd : c < d) (h : Far f A x) :
    |(side f x c d).im| ≤ A*(d-c) := by
  apply (Complex.abs_im_le_norm _).trans
  rw [side,norm_mul,Complex.norm_I,one_mul,←abs_of_pos (sub_pos.mpr hcd)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => (h y).2)

theorem box_cap (s : Finset ι) (fq : ι → ℝ) (c : ι → ℂ)
    {A a b l r : ℝ} (hab : a < b) (hlr : l < r)
    (ha : Far (ePoly s fq c) A a) (hb : Far (ePoly s fq c) A b)
    (hl : ∀ x, ePoly s fq c (verticalPoint x l) ≠ 0)
    (hr : ∀ x, ePoly s fq c (verticalPoint x r) ≠ 0) :
    (rectangleIntegral (logDeriv (ePoly s fq c)) a b l r).im ≤
      2*s.card*π + 2*A*(r-l) := by
  let f := ePoly s fq c
  change (along f l a b - along f r a b + side f b l r - side f a l r).im ≤ _
  rw [Complex.sub_im,Complex.add_im,Complex.sub_im]
  have h1 := (abs_lt.mp (horizontal s fq c hab hl)).2
  have h2 := (abs_lt.mp (horizontal s fq c hab hr)).1
  have h3 := (abs_le.mp (side_im hlr hb)).2
  have h4 := (abs_le.mp (side_im hlr ha)).1
  unfold f
  linarith

theorem on_axis {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    {A a b l r : ℝ} (ha : a < 0) (hb : 0 < b) (hlr : l < r)
    (hfa : Far f A a) (hfb : Far f A b)
    (hl : ∀ x, f (verticalPoint x l) ≠ 0) (hr : ∀ x, f (verticalPoint x r) ≠ 0)
    (t : Finset ℝ) (ht : ∀ x ∈ t, x ∈ Set.Icc l r ∧ f (verticalPoint 0 x) = 0) :
    2*π*t.card ≤ (rectangleIntegral (logDeriv f) a b l r).im := by
  let U := t.image (verticalPoint 0)
  have hu (z : ℂ) (hz : z ∈ U) : z ∈ box a b l r ∧ f z = 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [box,Complex.mem_reProdIm,verticalPoint_re,verticalPoint_im]
    exact ⟨⟨⟨ha.le,hb.le⟩,(ht x hx).1⟩,(ht x hx).2⟩
  have hj : Function.Injective (verticalPoint 0) := by
    intro x y h
    simpa using congrArg Complex.im h
  have he : U.card = t.card := card_image_of_injective t hj
  rw [←he]
  exact im_box hf hne (ha.trans hb) hlr (fun y => (hfa y).1) (fun y => (hfb y).1) hl hr U hu

theorem count_nonzero {s : Finset ι} {fq : ι → ℝ} {c : ι → ℂ} {A T : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hs : s.Nonempty) (hinj : Set.InjOn fq s)
    (hc : ∀ i ∈ s, c i ≠ 0) (ha : ∀ i ∈ s, |fq i| ≤ A)
    (t : Finset ℝ) (ht : ∀ x ∈ t, x ∈ Set.Icc T (2*T) ∧ ePoly s fq c (verticalPoint 0 x) = 0) :
    2*π*t.card ≤ 2*s.card*π + 2*(A+1)*(T+2) := by
  obtain ⟨a,b,h₁,h₂,H₁,H₂⟩ := two_sides hs hinj hc ha (by norm_num : (0:ℝ) < 1)
  have hf := ePoly_diff s fq c
  have hne : ePoly s fq c ≠ 0 := fun h => (H₁ a le_rfl 0).1 (by rw [h];rfl)
  have ha' (x : ℝ) (hx : x ≤ a) (y : ℝ) := (H₁ x hx y).1
  have hb' (x : ℝ) (hx : x ≥ b) (y : ℝ) := (H₂ x hx y).1
  obtain ⟨l,⟨hl,hl'⟩,hfl⟩ := clear_edge hf hne (by linarith : T-1 < T) ha' hb'
  obtain ⟨r,⟨hr,hr'⟩,hfr⟩ := clear_edge hf hne (by linarith : 2*T < 2*T+1) ha' hb'
  have hlr : l < r := by linarith
  have ht' (x : ℝ) (hx : x ∈ t) :
      x ∈ Set.Icc l r ∧ ePoly s fq c (verticalPoint 0 x) = 0 := by
    obtain ⟨⟨hx₁,hx₂⟩,hf₁⟩ := ht x hx
    exact ⟨⟨hl'.le.trans hx₁,hx₂.trans hr.le⟩,hf₁⟩
  refine (on_axis hf hne h₁ h₂ hlr (H₁ a le_rfl) (H₂ b le_rfl) hfl hfr t ht').trans ?_
  apply (box_cap s fq c (h₁.trans h₂) hlr (H₁ a le_rfl) (H₂ b le_rfl) hfl hfr).trans
  gcongr
  linarith

theorem count {s : Finset ι} {fq : ι → ℝ} {c : ι → ℂ} {A T : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hinj : Set.InjOn fq s)
    (hne : ePoly s fq c ≠ 0) (ha : ∀ i ∈ s, |fq i| ≤ A)
    (t : Finset ℝ) (ht : ∀ x ∈ t, x ∈ Set.Icc T (2*T) ∧ ePoly s fq c (verticalPoint 0 x) = 0) :
    2*π*t.card ≤ 2*s.card*π + 2*(A+1)*(T+2) := by
  let u := s.filter fun i => c i ≠ 0
  have hu : u ⊆ s := filter_subset _ _
  have heq : ePoly u fq c = ePoly s fq c := by
    funext z
    apply sum_subset hu
    intro i hi hii
    have h : c i = 0 := Classical.byContradiction fun hn => hii (mem_filter.mpr ⟨hi,hn⟩)
    rw [h,zero_mul]
  have hn : u.Nonempty := by
    by_contra h
    apply hne
    rw [←heq,not_nonempty_iff_eq_empty.mp h]
    ext z <;> simp [ePoly]
  rw [←heq] at ht
  have hh := count_nonzero (c:=c) hT hA hn (hinj.mono (coe_subset.mpr hu))
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => ha i (hu hi)) t ht
  apply hh.trans
  have := card_le_card hu
  gcongr

end MBR.Band
end
