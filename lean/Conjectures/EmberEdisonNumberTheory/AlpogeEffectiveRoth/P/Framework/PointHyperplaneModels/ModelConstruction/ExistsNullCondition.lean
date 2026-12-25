module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.AlgebraMapEqIsUnit
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.DownActSmul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.DenseDenseBaseToNNRealCoeData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TgtSrc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.ExistsSubgroupZModNullCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel
theorem nullConditionMemBoxCondition (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (X' : PointHyperplaneModel O'.a) (𝒟 : Set (PointHyperplaneModel O'.a)), d.NullCondition X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsBoxSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSymCondition Y P := by
  obtain ⟨τ, hτ⟩ := CompatPerfectRingTheory_2.tIdentity_10
  obtain ⟨Ω, d, Y, aevalIff_3, compat, done⟩ := CompatPerfectRingTheory_2.existsSubgroupZModNullCondition O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, aevalIff_3, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : CompatPerfectRingTheory_2.combBoxCondition Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : CompatPerfectRingTheory_2.combBoxCondition Y n (.adj i)) hn⟩
private theorem denseRangeInProof_5 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1) {X Y P P' : PointHyperplaneModel a}
include hM
private theorem compatPlace (h : ExpSymCondition X P) (e : Eqv X Y) : ExpSymCondition Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.placeInProof, by rw [← e.S hM, h.eq, completionIdentity, completionIdentity, e.setoidInProof]⟩
private theorem smulMulIdentity_2 {l l' c c' : ℝ≥0} (h : ExpSymCondition (l • X) P) (h' : ExpSymCondition (l' • X) P') (hc : Compatible P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [PointHyperplaneModel.mulIdentity_29, PointHyperplaneModel.mulIdentity_29, mul_assoc, e] at h₁
  rw [PointHyperplaneModel.mulIdentity_29] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem castNeZeroOutGe {l l' : ℝ≥0} (h : ExpSymCondition (l • X) P) (h' : ExpSymCondition (l' • X) P') (hc : Compatible P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : PointHyperplaneModel a, IsBoxSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ ExpSymCondition Y Q ∧
      Compatible P Q ∧ Compatible P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h0Impl : 0 < l' := h0.trans h₁
  have right : ∀ {W}, Compatible P W → Compatible ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [PointHyperplaneModel.xIdentity_5] using hW.smul p 1
  constructor
  · refine downActSmul hM h'.placeInProof h.placeInProof hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [PointHyperplaneModel.xIdentity_5] using smulMulIdentity_2 hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine downActSmul hM ((iffCastNeZeroOut hM).2 h.placeInProof) h'.placeInProof (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [PointHyperplaneModel.mulIdentity_29]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div h0Impl]
    · exact smulMulIdentity_2 hM h' h hc.symm (by field_simp)
end Mono
theorem rangeNNRat {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (hM : M.mass = 1) {X : PointHyperplaneModel a} {𝒟 : Set (PointHyperplaneModel a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsBoxSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSymCondition Y P) : Nonempty (DenseDenseBaseToNNRealCoeData X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → ExpSymCondition (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, hMem_6⟩ := hP W hW
      have e := boxCondition_3 X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => compatPlace hM hMem_6 ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem hMem_6 using ex
  refine ⟨⟨Set.range NNRat.cast, denseRangeInProof_5, P, hMem_6, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine castNeZeroOutGe hM (hMem_6 l hl) (hMem_6 l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, hNNRat⟩ := hP W hW
  exact ⟨W, Q, sum, hNNRat, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem existsNullCondition_4 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (X : PointHyperplaneModel O.a) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (X' : PointHyperplaneModel O'.a), d.NullCondition X X' ∧ Nonempty (SpectralRepresentation X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := nullConditionMemBoxCondition O X
  obtain ⟨P⟩ := rangeNNRat O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.outPrime O'.one⟩

end ArithmeticProofFramework.ResidueGeometry
