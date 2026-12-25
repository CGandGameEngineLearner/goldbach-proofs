module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.MaxBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

section shiftInProof_8
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include hvImpl in
private theorem monoMapInfLeLe (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (hvImpl _).ge.trans (strictMonotoneLe (f.mono.map_inf_le S T))

include hvImpl in
private theorem stepBoundInProof_4 (S : L) (y : L2Filtration L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [hvImpl S]
  exact sub_le_sub_right (monoMapInfLeLe f hvImpl _ _) _

private theorem matrixBound_113 (S : L) (y : L2Filtration L) : conePairing (ofLatticeElement S) y ≤ conePairing (ofLatticeElement (f S)) (mapRankPreserving f hvImpl ht y) := by
  rw [stepIdentity_3, stepIdentity_3]
  exact integral_mono (integrableGtStep _ _) (integrableGtStep _ _) (stepBoundInProof_4 f hvImpl S y)

private theorem matrixBound_204 (x y : L2Filtration L) (a : ℝ) : conePairing (ofLatticeElement (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) ≤
    conePairing (ofLatticeElement (f (x.step a))) (mapRankPreserving f hvImpl ht y) - if a ≤ 0 then (mapRankPreserving f hvImpl ht y).firstMoment else 0 := by
  rw [measurableSndEq]
  exact sub_le_sub_right (matrixBound_113 f hvImpl ht _ y) _

theorem matrixIdentity_18 (x y : L2Filtration L) :
    conePairing x y ≤ conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ∧ radius (mapRankPreserving f hvImpl ht x) = radius x := by
  refine ⟨?_, (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [powEqIntegral, powEqIntegral, stepIdentityEq])⟩
  rw [integrableEqStep, integrableEqStep]
  exact integral_mono (integrableGtStep_2 _ _) (integrableGtStep_2 _ _) (matrixBound_204 f hvImpl ht x y)

private theorem stepIdentity_66 {S : L} {y : L2Filtration L} (h : conePairing (ofLatticeElement (f S)) (mapRankPreserving f hvImpl ht y) ≤ conePairing (ofLatticeElement S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [stepIdentity_3, stepIdentity_3] at h
  have ae := fEqVolume (integrableGtStep S y) (integrableGtStep (f S) (mapRankPreserving f hvImpl ht y))
    (.of_forall (stepBoundInProof_4 f hvImpl S y)) h
  refine leAntisymmMonoEq (ae.mono fun c hc => ?_) (tendstoGtStep_5 S y b)
    (tendstoGtStep_5 (f S) (mapRankPreserving f hvImpl ht y) b)
  simpa only [hvImpl S, sub_left_inj] using hc

theorem distEq {x y : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ≤ conePairing x y) :
    jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y := by
  rw [integrableEqStep, integrableEqStep] at h
  have ae := fEqVolume (integrableGtStep_2 x y) (integrableGtStep_2 (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y))
    (.of_forall (matrixBound_204 f hvImpl ht x y)) h
  refine measureIdentity _ _ fun a b => ?_
  rw [jointRankMeasure_Ici_prod_Ici]
  refine stepIdentity_66 f hvImpl ht (leAntisymmMonoEq (ae.mono fun c hc => ?_) (tendstoGtStep_7 x y a)
    (tendstoGtStep_7 (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) a)).ge b
  simpa only [measurableSndEq, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hvImpl hi in
private theorem aLeB_34 {a b : L} (h : f a ≤ f b) : a ≤ b :=
  RealValuedLattice.aLeB (by rw [RealValuedLattice.rel, ← hvImpl, ← hvImpl (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem rangeEqStep_2 : range (mapRankPreserving f hvImpl ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (aLeB_34 f hvImpl hi e.le).antisymm (aLeB_34 f hvImpl hi e.ge)
  have anti : Antitone s := fun a b hab => aLeB_34 f hvImpl hi (by rw [hs, hs]; exact y.anti hab)
  have evalBoundInProof : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [hvImpl, hvImpl, one_mul]
  have hStepIdentity_7 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, hvImpl]
  have matrixEqRange : totalRank L = totalRank L' := by rw [totalRank, totalRank, ← hvImpl, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, L2Filtration.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteRankLattice.directedSemilatticeSupEq f.mono evalBoundInProof dir]
    simp only [hs]
  · rw [CompleteRankLattice.monotoneDirectedEq f.mono evalBoundInProof anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [CompleteRankLattice.directedSemilatticeSupEq f.mono evalBoundInProof anti.directed_ge, botIdentity_2 f hvImpl]
    simpa only [hs] using y.bot
  · simpa only [hStepIdentity_7] using y.integrableOn_Ioi_mul_val
  · simpa only [hStepIdentity_7, matrixEqRange] using y.integrableOn_Iio_mul_sub_val
end shiftInProof_8

section iInfSubtype
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ)
  (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem mulBoundInProof_221 (x y : L2Filtration L) {r : ℝ} (hr : 0 ≤ r) :
    integratedRelativeRank (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) r ≤ C * integratedRelativeRank x y r := by
  rw [integratedRelativeRank, integratedRelativeRank, ← integral_const_mul]
  refine integral_mono (integrableGtRel _ _ r hr) ((integrableGtRel x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (strictMonotoneLe (f.mono.map_inf_le _ _)) _).trans (hvImpl _ _ inf_le_left)

theorem distBound_67 (x y : L2Filtration L) : dist (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (integratedRelativeRank x y r + integratedRelativeRank y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => RealValuedLattice.relNonneg _ _) (integral_nonneg fun _ => RealValuedLattice.relNonneg _ _))
  rw [distEqIoi, distEqIoi, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrableOnIoi _ _).add (integrableOnIoi _ _))
    (((integrableOnIoi x y).add (integrableOnIoi y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (mulBoundInProof_221 f C hvImpl ht hb x y (le_of_lt hr)) (mulBoundInProof_221 f C hvImpl ht hb y x (le_of_lt hr))

end iInfSubtype

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
