import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.KChange
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PPair
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RPair
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup3

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open History726 Hide801

def errMult (h r : ℕ) (L : ℝ) :=
  32*h*L + h*(8*((r:ℝ)+2*h+1) + 8*((r:ℝ)+2*h))

lemma KLift_bound (h r k : ℕ) {s w L δ ε : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (hL : 0 ≤ L)
    (hδ : (4 + 8*(h:ℝ)) * δ = ε) :
    4 * (δ + L * (4*(h:ℝ)*(s+w))) + swapCost k h r (δ + L*(2*s)) ≤
      ε + errMult h r L * (s+w+1/k) := by
  rw [← hδ]
  unfold errMult swapCost stepErr
  simp only [div_eq_mul_inv]
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 850000 in
lemma Klift {h i j a R : ℕ} (hij : i+j=h)
    (root : Fin r → X d l) (u v : Fin m → Fin r) (γ : Perm (Fin m))
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {I ε δ L : ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) (he : 0 ≤ δ)
    (hδ : (4+8*(h:ℝ))*δ = ε) (hL : 0 ≤ L) (hmod : ModTest f δ L) :
    RPoint root (err root a u v γ f I) hij a R ε (errMult h r L) := by
  intro k p n z t e w hk hR hsep hgood hguard hsafe σ T hT
  let F := err root a u v γ f I
  let F' := fun π => F (σ * liftPerm T hT π)
  let S := segPerm σ T hT
  let B := univ.filter (Marked root σ T hT)
  have hm : B.card ≤ r := p_nmarked root σ T hT
  have hs : 0 ≤ size σ T hT := Real.sqrt_nonneg _
  have hv : 0 ≤ δ + L*(2*size σ T hT) := by positivity
  have hsw : ModSwap B (δ + L*(2*size σ T hT)) (fun π => F' (S⁻¹*π)) := by
    intro x y hx hy π
    exact p_conj hT hsafe u v γ I he hL hmod
      (show ¬ Marked root σ T hT x by simpa [B] using hx)
      (show ¬ Marked root σ T hT y by simpa [B] using hy) π
  obtain ⟨x,y,hx,hy,hxy,hclean,hab⟩ :=
    p_paired hij hk hR hsep hgood hguard hsafe u v γ hf hI he hL hmod
  have hbk : ∀ i, x i ∉ B ∧ y i ∉ B := by simpa [B] using hclean
  have hb : ∀ π, |F' π| ≤ 2 := fun _ => p_err_two hf hI root u v γ _
  have hp := pair_iter_left hk hv hx hy hxy hbk hb S⁻¹ hsw
  have hc : ballEffCount d l R a h e n w ≤ h :=
    (card_filter_le _ _).trans (by simp)
  exact (abs_sub_le _ (pair F' F' (sw x y)) _).trans
    ((add_le_add hab (hp.trans (swapCost_mono hv hc hm))).trans
      (KLift_bound h r k hs (by positivity) hL hδ))

lemma Klift_all {h i j : ℕ} (hij : i+j=h) (root : ∀ l, Fin r → X d l)
    (a R : ℕ → ℕ) (u v : Fin m → Fin r) (γ : Perm (Fin m))
    {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {I : ℝ} (hc : Continuous (Function.uncurry f))
    (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop,
      RPoint (root l) (err (root l) (a l) u v γ f I) hij (a l) (R l) ε C := by
  intro ε hε
  let δ := ε / (4+8*(h:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL,hm⟩ := exists_mod f hc hf hδ
  exact ⟨errMult h r L,by unfold errMult; positivity,Eventually.of_forall fun l =>
    Klift hij _ u v γ hf hI hδ.le (mul_div_cancel₀ ε (by positivity)) hL hm⟩

end
end Mask847
