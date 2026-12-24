import Conjectures.Bsd.ClosureDotPort03.DOT3_R512_RackIdealCauchyWithRates
import Conjectures.Bsd.ClosureDotPort03.DOT3_R513_RackPullRanked
/-! Actual C.Complete via finite object cover and Cauchy convergence in all object ideals; original Build 44932fce93575dd5d4ae27efc12973dfe2faafbb. Constructs RPack from supplied genuine RRack, not rack existence. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04

private theorem cutReassembleR514 {C : Sheet} {U V : C.Cut}
    (s : Finset C.Ob) (hs : ∀ x ∈ U, ∑ X ∈ s, C.pr X x = x)
    (hv : V ≤ U) : s.sup (fun X => V ⊓ X.full) = V := by
  classical
  apply le_antisymm
  · exact Finset.sup_le fun X _ => inf_le_left
  · intro x hx
    rw [← hs x (hv hx)]
    apply (s.sup (fun X => V ⊓ X.full)).sg.sum_mem
    intro X hX
    have hm : C.pr X x ∈ V ⊓ X.full :=
      ⟨C.adm_closed V.adm X x hx,C.pr_mem X x⟩
    have hle : V ⊓ X.full ≤ s.sup (fun T : C.Ob => V ⊓ T.full) :=
      Finset.le_sup (f := fun T : C.Ob => V ⊓ T.full) hX
    exact hle hm

private theorem completeFromObjectIdealsR514 {C : Sheet}
    [C.Length] [C.Ranked] (h : ∀ X : C.Ob, IsComplete (Set.Iic X.full)) : C.Complete := by
  classical
  refine { toRanked := (inferInstance : C.Ranked), complete := ?_ }
  intro U
  rw [completeSpace_coe_iff_isComplete]
  intro f hf hfU
  letI : NeBot f := hf.1
  have per (X : C.Ob) : ∃ V, Tendsto (fun A : C.Cut => A ⊓ X.full) f (𝓝 V) := by
    have unif : UniformContinuous (fun A : C.Cut => A ⊓ X.full) :=
      (show LipschitzWith 1 (fun A : C.Cut => A ⊓ X.full) from
        .of_dist_le_mul (fun A B => by
          simpa [Cut.dist_eq] using d1_inf_right_le A B X.full)).uniformContinuous
    obtain ⟨V,_,hV⟩ := h X _ (hf.map unif)
      (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun A _ =>
        show A ⊓ X.full ≤ X.full from inf_le_right)))
    exact ⟨V,hV⟩
  choose V hV using per
  have hlim (s : Finset C.Ob) :
      Tendsto (fun A => s.sup (fun X => A ⊓ X.full)) f (𝓝 (s.sup V)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using tendsto_const_nhds
    | insert X s _ ih =>
      simp only [Finset.sup_insert]
      exact (hV X).sup_nhds ih
  obtain ⟨s,hs⟩ := C.adm_finite U.adm
  have hu : ∀ᶠ A in f, A ≤ U := le_principal_iff.mp hfU
  have ht : Tendsto id f (𝓝 (s.sup V)) :=
    (hlim s).congr' (hu.mono fun A ha => cutReassembleR514 s hs ha)
  exact ⟨_, le_of_tendsto ht hu, tendsto_id'.mp ht⟩

theorem rackPullCompleteR514 {W : Coh} [W.Here] [W.Metric] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine] (r : W.RRack P) :
    letI := rackPullLengthActualR507 r
    r.cat.Complete := by
  letI : r.cat.Length := rackPullLengthActualR507 r
  letI : r.cat.Ranked := rackPullRankedR513 r
  apply completeFromObjectIdealsR514
  intro X l cf hc
  exact rackIdealCauchyWithRatesR512 r X cf hc

noncomputable def rackPackFromRackR514 {W : Coh} [W.Here] [W.Metric] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine] (r : W.RRack P) : W.RPack P := by
  letI : r.cat.Length := rackPullLengthActualR507 r
  letI : r.cat.Ranked := rackPullRankedR513 r
  letI : r.cat.Complete := rackPullCompleteR514 r
  exact { rack := r, length := rackPullLengthActualR507 r, ranked := rackPullRankedR513 r, complete := rackPullCompleteR514 r, rho := fun X => rackRhoFromTapeR506 r (rackPullRankActualR507 r) X }
end Dot3Private
