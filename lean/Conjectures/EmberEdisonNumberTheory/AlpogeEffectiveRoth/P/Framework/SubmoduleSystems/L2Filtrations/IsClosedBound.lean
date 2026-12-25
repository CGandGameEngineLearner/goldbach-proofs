module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]
open RealValuedLattice

theorem stepStrictBound_4 (x : L2Filtration L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, rankDistance (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have ballContinuousAt := CompleteRankLattice.isGLBGt dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at ballContinuousAt
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := strictMonotoneLe (x.anti h₁.le)
  rw [subIdentity_3 (x.anti h₂.le)]
  linarith

theorem isClosedMembership {S : Set L} (hS : isAlgClosedIsLocalRing S ⊆ S) : IsClosed {x : L2Filtration L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := strictMonoGtStep lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [supCommInfCommEq]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, isOpenMemTarget⟩ := stepStrictBound_4 y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, isOpenMemTarget⟩

theorem isClosedBound : IsClosed {p : L2Filtration L × L2Filtration L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, hLimFstNhds⟩ := strictMonoGtStep lim.fst_nhds
  obtain ⟨m, hm, hLimSndNhds⟩ := strictMonoGtStep (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [hLimFstNhds, hLimSndNhds] with a h₁ h₂
    exact xLeY_2 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact cBound_5 (Measure.dense_of_ae le) fun _ h => h

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
