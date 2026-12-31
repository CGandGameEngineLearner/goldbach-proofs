import Conjectures.EdgePublic.TothHiddenClockThreshold.Cov
import Conjectures.EdgePublic.TothHiddenClockThreshold.Centering
import Conjectures.EdgePublic.TothHiddenClockThreshold.Insertion
import Conjectures.EdgePublic.TothHiddenClockThreshold.Cont
namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

variable {M D c C : ℝ}

theorem forward (hd : 3 ≤ d) (hβ : 0 < β) (h : Mark783.HitSmall d β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c)
    (hC : Decay d β C)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (hS : ∀ f : (ℕ → ℝ) → ℝ, bl f → Measurable f →
      Tendsto (fun l => avg d l β (fun σ => f (ranks d l σ)))
        atTop (𝓝 (∫ θ, f (fun i => η * P θ i) ∂ν)))
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => num (N l) (e l) (t l) w u A))
    (hn : ∀ l, Usha409.countLaw β ρ (num (N l) (e l) (t l)))
    (hmarg : ∀ l, Law β ρ (endp (N l) (e l)))
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop)
    (f : (ℕ → ℝ) → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (k : ℕ → ℕ) (u : ∀ l, Fin (k l) → E d l) (A : ∀ l, Fin (k l) → Set ℝ)
    (hA : ∀ l i, MeasurableSet (A l i))
    (g : ℕ → W → ℝ) (hg : ∀ l, TestBound (g l))
    (hvis : ∀ l w v, (∀ i,
      num (N l) (e l) (t l) w (u l i) (A l i \ B l (u l i)) =
      num (N l) (e l) (t l) v (u l i) (A l i \ B l (u l i))) → g l w = g l v) :
    Tendsto (fun l => ∫ w, g l w * (f (ranks d l (endp (N l) (e l) w)) -
      ∫ θ, f (fun i => η * P θ i) ∂ν) ∂ρ) atTop (𝓝 0) := by
  let G (l) := centered ρ (g l)
  have hG (l) := centered_bound ρ (hg l)
  obtain ⟨p,b,δ,S,hb',hδ,hw,hw1,hR,hs,hh⟩ :=
    insertion hd hβ N e t ht hm hn (fun l F => (hmarg l F).2)
      B hB hv k u A hA G hG (fun l w v he => by simp only [G,centered,hvis l w v he])
  apply extend_cont hη hη1 hP hu hp (fun l => endp (N l) (e l))
    (fun l F => (hmarg l F).1) g hg _ f hf hb
  intro F hF hmF
  let Z (l : ℕ) (w : W) := F (ranks d l (endp (N l) (e l) w))
  have hZ (l) : TestBound (Z l) :=
    ⟨(hmarg l (fun σ => F (ranks d l σ))).1, fun w => hF.1 _⟩
  apply centered_limit ρ hZ hg
  · exact (hS F hF hmF).congr fun l => (hmarg l (fun σ => F (ranks d l σ))).2.symm
  have hv' := decor_limit (S:=S) (g:=G) (D:=p) (ρ:=ρ) hd hβ.le h sp hC hs hG
    (fun l => centered_zero ρ (hg l)) (fun l => ⟨fun i => (hw l i).1,hw1 l⟩)
    hb' (fun l i => (hw l i).2) hδ hh hF
  apply hv'.congr
  intro l
  simp only [signal,weigh,hR,Z,G]

end
end Hide801
