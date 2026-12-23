import Conjectures.TriangleLogSaving.Mbr10.Dominant

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Filter GoldbachR581 Complex Set
open scoped Classical Topology
noncomputable section
namespace MBR.Band

def box (a b c d : ℝ) := Icc a b ×ℂ Icc c d

theorem zeros_box {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0) (a b c d : ℝ) :
    ∃ S : Finset ℂ, ∀ z, z ∈ S ↔ z ∈ box a b c d ∧ f z = 0 := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hne
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hd : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (box a b c d) :=
    codiscreteWithin_mono (subset_univ _) (ha.preimage_zero_mem_codiscrete (x:=w) hw)
  have hc : IsCompact (box a b c d) := isCompact_Icc.reProdIm isCompact_Icc
  refine ⟨(hc.finite_sdiff_of_mem_codiscreteWithin hd).toFinset,?_⟩
  intro z
  simp

theorem pos_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0) {z : ℂ} (hz : f z = 0) :
    1 ≤ analyticOrderNatAt f z ∧
      meromorphicOrderAt f z = ((analyticOrderNatAt f z : ℤ) : WithTop ℤ) := by
  have ht : analyticOrderAt f z ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt).mp hne
  have he : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z := ENat.natCast_toNat ht
  constructor
  · apply Nat.one_le_iff_ne_zero.mpr
    intro h
    rw [h,Nat.cast_zero] at he
    exact (analyticOrderAt_eq_zero.mp he.symm).elim (fun hno => hno (hf.analyticAt z))
      (fun hno => hno hz)
  · rw [(hf.analyticAt z).meromorphicOrderAt_eq,←he,ENat.map_natCast]

theorem clear_edge {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    {a b c d : ℝ} (hc : c < d) (hl : ∀ x ≤ a, ∀ y, f (verticalPoint x y) ≠ 0)
    (hr : ∀ x ≥ b, ∀ y, f (verticalPoint x y) ≠ 0) :
    ∃ y ∈ Ioo c d, ∀ x, f (verticalPoint x y) ≠ 0 := by
  obtain ⟨S,hS⟩ := zeros_box hf hne a b c d
  obtain ⟨y,hy,hy'⟩ := (Ioo_infinite hc).exists_notMem_finite (S.finite_toSet.image Complex.im)
  refine ⟨y,hy,?_⟩
  intro x
  rcases le_or_gt x a with h|h
  · exact hl x h y
  rcases le_or_gt b x with h'|h'
  · exact hr x h' y
  intro he
  apply hy'
  refine ⟨verticalPoint x y,(hS _).mpr ⟨?_,he⟩,verticalPoint_im _ _⟩
  rw [box,mem_reProdIm,verticalPoint_re,verticalPoint_im]
  exact ⟨⟨h.le,h'.le⟩,hy.1.le,hy.2.le⟩

theorem boxed_interiors {f : ℂ → ℂ} {a b c d : ℝ}
    (ha : ∀ y, f (verticalPoint a y) ≠ 0) (hb : ∀ y, f (verticalPoint b y) ≠ 0)
    (hc : ∀ x, f (verticalPoint x c) ≠ 0) (hd : ∀ x, f (verticalPoint x d) ≠ 0)
    {z : ℂ} (hz : z ∈ box a b c d) (he : f z = 0) :
    z ∈ Ioo a b ×ℂ Ioo c d := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_reProdIm.mp hz
  have hv : f (verticalPoint z.re z.im) = 0 := by rw [verticalPoint,re_add_im,he]
  exact mem_reProdIm.mpr
    ⟨⟨lt_of_le_of_ne h1 (fun e => ha z.im (by rwa [e])),
      lt_of_le_of_ne h2 (fun e => hb z.im (by rwa [←e]))⟩,
      lt_of_le_of_ne h3 (fun e => hc z.re (by rwa [e])),
      lt_of_le_of_ne h4 (fun e => hd z.re (by rwa [←e]))⟩

theorem im_box {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f ≠ 0)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (ha : ∀ y, f (verticalPoint a y) ≠ 0) (hb : ∀ y, f (verticalPoint b y) ≠ 0)
    (hc : ∀ x, f (verticalPoint x c) ≠ 0) (hd : ∀ x, f (verticalPoint x d) ≠ 0)
    (U : Finset ℂ) (hu : ∀ z ∈ U, z ∈ box a b c d ∧ f z = 0) :
    (2*Real.pi)*(U.card:ℝ) ≤ (rectangleIntegral (logDeriv f) a b c d).im := by
  obtain ⟨S,hS⟩ := zeros_box hf hne a b c d
  let ord (w : ℂ) : ℤ := analyticOrderNatAt f w
  have hid := rectangleIntegral_neg_logDeriv_mul hab hcd (f:=f) (H:=fun _ => -1) S ord
    (fun w hw => boxed_interiors ha hb hc hd ((hS w).mp hw).1 ((hS w).mp hw).2)
    (fun _ _ => analyticAt_const)
    (fun z hz hn => ⟨hf.analyticAt z,fun he => hn ((hS z).mpr ⟨hz,he⟩)⟩)
    (fun w hw => ⟨(hf.analyticAt w).meromorphicAt,(pos_order hf hne ((hS w).mp hw).2).2⟩)
  have hle : (U.card:ℝ) ≤ ∑ w ∈ S, (analyticOrderNatAt f w:ℝ) := by
    have hsub : U ⊆ S := fun z hz => (hS z).mpr (hu z hz)
    apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
    have hh : S.card ≤ ∑ w ∈ S, analyticOrderNatAt f w := by
      calc
        _ = ∑ _w ∈ S, (1:ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun w hw => (pos_order hf hne ((hS w).mp hw).2).1
    exact_mod_cast hh
  simp only [neg_mul_neg,mul_one,ord,Int.cast_natCast] at hid
  rw [hid]
  simpa [mul_im,mul_re,re_sum] using mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*Real.pi)

end MBR.Band
end
