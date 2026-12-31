import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkJoint
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Density

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace HC10
open Path765 Win490 Air495 Usha414
variable {d l n : ℕ} {β η p : ℝ} {f g : Air495.Y → ℝ}


theorem walkResult (H : Heat d β η p)
    {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → Y) (hU : Measurable U) (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hPP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (J : JointLaw d β η p ν P) (f : Y → ℝ) (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) :
    let g := fun x : Y => f (fun i => η*x i)
    let mean := fun h : Y → ℝ => ∫ θ, h (P θ) ∂ν
    let gc := fun x => g x - mean g
    let v := mean (fun x => (gc x)^2)
    0 < v → ∃ w : ℝ → ℝ, (∀ x, 0 ≤ w x) ∧ IntegrableOn w (Set.Icc (0:ℝ) 2) ∧
      (∀ n : ℕ, mean (fun x => gc x*(RefreshPath.kernel^[n] gc) x)/v =
        ∫ s in (0:ℝ)..2, (1-s)^n*w s) ∧ WalkFacts d β p v w f := by
  intro g mean gc v hv
  have hh := RefreshPath.initial_states hu hlaw hPP
  obtain ⟨w,hw,hwi,hmoment,hw1,hlazy⟩ := density ν U P hU hP hu hlaw hPP p H.hp H.hp'
    g (by unfold g; fun_prop) (fun _ => hfb _) hv
  refine ⟨w,hw,hwi,hmoment,H.hp,H.hp',hw1,fn η p f,rfl,fn_bound H hf hfb,
    fn_time H hf hfb,fn_bal H hf hfb,?_,fnVariance H hh J hP hf hfb⟩
  intro n
  rw [← hlazy n]
  exact fnCentered H hh J hP hf hfb n

set_option maxHeartbeats 800000 in
theorem clockSpec : ClockGoal := by
  classical
  intro d hd
  obtain ⟨b,hb,hw⟩ := exists_window_params_spec hd
  obtain ⟨b₁,_,h₁⟩ := Mark783.hits hd
  obtain ⟨b₂,hb₂,h₂⟩ := Conjectures.EdgePublic.TothCoupledClockSkeleton d hd
  refine ⟨max (max (b+1) b₁) b₂, hb₂.trans_le
    (le_max_right _ _),?_⟩
  intro β hβ X₀ E₀ tip touches Ω m μ hμ bells count hr hm hpois quiet st
    π hπ hpath orbit hit free η i y one two lam X₁ E₁ V₁ st₁ len₁ above₁ ranks₁
    Θ mθ ν hν U P hU hP hu hlaw hPP Y sort K D₁ Z₁ order rank start f hf hfb
  obtain ⟨hb₁,hβ₂⟩ := max_le_iff.mp hβ
  obtain ⟨hbβ,hβ₁⟩ := max_le_iff.mp hb₁
  have hβ1 : 1 < β := hb₂.trans_le hβ₂
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  obtain ⟨D,c,N,hD,hc,_,spec⟩ := hw (M := β+1) (by linarith)
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) D c := by
    filter_upwards [eventually_ge_atTop N] with l hN
    exact spec l β hN (by linarith) (by linarith)
  obtain ⟨huL,hqL⟩ := varParams d hd β hβ1 (by linarith) (fun _ => β) tendsto_const_nhds sp hD
    Ω μ bells hr hm hpois π hπ hpath i
  have he4 : 1/4 ≤ η := ge_of_tendsto huL (sp.mono fun _ h => h.heta_lo)
  have hp : 0 < lam := hc.trans_le (ge_of_tendsto hqL (sp.mono fun _ h => h.hlam_lo))
  have H : Heat d β η lam := ⟨hd,hβ0,by linarith only [he4],measureReal_le_one,hp,
    measureReal_le_one,⟨β+1,D,c,hD,hc,sp⟩,huL,hqL,h₁ β hβ₁⟩
  have J : JointLaw d β η lam ν P := h₂ β hβ₂ Ω μ bells hr hm hpois π hπ hpath i
    Θ ν U P hU hP hu hlaw hPP (fun _ => β) (fun _ => hβ0.le) tendsto_const_nhds
  exact walkResult H ν U P hU hP hu hlaw hPP J f hf hfb

end HC10
end
