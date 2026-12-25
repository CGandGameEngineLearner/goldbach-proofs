module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.OfApply
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.UnivTopIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R}
open RadialMetricAction

private theorem bddBelowGeDist (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem cBound_16 {L : Type*} [CompleteRankLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem matrixIdentity_371 (x : M.F) : conePairing (C.stepCondition_4 x) (C.stepCondition_4 V) = conePairing x V :=
  C.matrixIdentity_335 x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem distGe_3 {x : M.F} {A : ℝ≥0} (hx : L2Filtration.LowStepFtopData x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.stepCondition_4 x) (C.stepCondition_4 y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (L2Filtration.distGe_2 (Finset.univ.image g) (2 * A) V x y).trans ?_
  have hZImpl := fun j a => cBound_16 (hg j)
    (L2Filtration.stepBoundInProof_33 (L2Filtration.ofApply_4 (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => cBound_16 (hg j)
    (L2Filtration.stepLeOfApply _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize L2Filtration.comp _ (L2Filtration.ofApply_4 (Finset.univ.image g) (2 * A)) V = Z at hZImpl hX ⊢
  have iso : dist (C.stepCondition_4 (y ⊞₂ Z)) (C.stepCondition_4 (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    L2Filtration.distIdentity_50 _ _ _ (C.matrixIdentity_335 _ hX)
  have box : ∀ z, C.stepCondition_4 (z ⊞₂ Z) = C.stepCondition_4 z ⊞₂ C.stepCondition_4 Z := fun z =>
    C.valueNonnegPolynomialLe.continuousContinuousEq (C.matrixIdentity_335 z hZImpl)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using distBound _ (C.stepCondition_4 Z) _ (C.stepCondition_4 Z)

theorem distGe (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.stepCondition_4 x) (C.stepCondition_4 y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.stepCondition_4 x) (C.stepCondition_4 y) + 2 * dist x (x.truncate n)) atTop
      (𝓝 (dist (C.stepCondition_4 x) (C.stepCondition_4 y))) := by
    simpa using ((L2Filtration.tendstoGtDist_2 x).const_mul 2).const_add (dist (C.stepCondition_4 x) (C.stepCondition_4 y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := distGe_3 C hC (L2Filtration.lowIteEqLeft x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.truncate n) ≤
      ⨅ t : ℝ≥0, dist (x.truncate n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := distBound x (t • V) (x.truncate n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (bddBelowGeDist V x y) t, dist_triangle (x ⊞₂ t • V) (x.truncate n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.stepCondition_4 x) (C.stepCondition_4 (x.truncate n)) ≤ dist x (x.truncate n) := by
    simpa [SubAntiAntitoneCastSuccLeSuccData.appGt] using C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul x (x.truncate n)
  linarith [dist_triangle_left (C.stepCondition_4 (x.truncate n)) (C.stepCondition_4 y) (C.stepCondition_4 x)]
end SubAntiAntitoneCastSuccLeSuccData

theorem stepIdentity_70 {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.stepCondition_4 W = C.univTopIdentity v := by
  obtain ⟨n, β, mono, top, eq⟩ := L2Filtration.strictMonoEqStep hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_4 _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem stepStrictBound (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.stepCondition_4 V) (C.univTopIdentity v) < ε := by
  obtain ⟨W, fin, steps, isOpenMemTarget⟩ := V.rangeStrictBound_2 hε
  obtain ⟨C, v, hC, e⟩ := stepIdentity_70 fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [SubAntiAntitoneCastSuccLeSuccData.appGt] using C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul V W) isOpenMemTarget
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
