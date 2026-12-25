module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Coord

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]
theorem xEqY_35 {x y : X} (hx : radius x ^ 2 ≤ conePairing x y) (hy : radius y ^ 2 ≤ conePairing x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [integrableOnEqIoi]
  linarith
variable [IsCompleteCAT0 X]
theorem powIdentity_79 (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  rw [conePairing, powEqMatrix, distIdentity_4]; ring
theorem expandEq {x y z : X} (hx : conePairing x (y ⊞₂ z) ≤ conePairing x y + conePairing x z) (hy : conePairing y (x ⊞₂ z) ≤ conePairing y x + conePairing y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, conePairing w x + conePairing w y + conePairing w z ≤ conePairing (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [matrixBound w x (y ⊞₂ z), matrixBound w y z, matrixIdentity w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [matrixEqPow] at h₁ h₂ h₃
  have h₄ := matrixBound (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := matrixBound (x ⊞₂ (y ⊞₂ z)) x z
  refine xEqY_35 ?_ ?_ <;> rw [powEqMatrix, powEqMatrix] <;> linarith [matrixIdentity y x, matrixIdentity z x, matrixIdentity z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (Q : SubDegLowFlagData a)

def sNeMass : ℝ := radius (Q.F (e p 0)) ^ 2
theorem powIdentity_12 {d : FpSpace p} (hd : d ≠ 0) : radius (Q.F d) ^ 2 = sNeMass Q := by
  obtain ⟨g, hg, -⟩ := atTopIdentity (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.subgroupZMod_4 g _ (valueNeZero_3 0), Action.smul, coneIdentity_4, sNeMass]
theorem valueNonneg_95 {u v : FpSpace p} (hu : u ≠ 0) (hvImpl : v ≠ 0) : 0 ≤ conePairing (Q.F u) (Q.F v) := by
  by_cases h : u ∈ aevalNeIdeal v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.smulEq r v (left_ne_zero_of_smul hu), matrixEqPow]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := algebraMapEqMatrixDependent hvImpl h
    rw [← Q.subgroupZMod_4 g _ (valueNeZero_3 0), ← Q.subgroupZMod_4 g _ (valueNeZero_3 1), Action.smul, Action.smul, matrixIdentity_20, Q.hMatrixEqZero]
theorem flat {u v : FpSpace p} (hvImpl : v ≠ 0) (hu : u ∉ aevalNeIdeal v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := algebraMapEqMatrixDependent hvImpl hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
  rw [← map_add, ← Q.subgroupZMod_4 g _ ne, ← Q.subgroupZMod_4 g _ (valueNeZero_3 0), ← Q.subgroupZMod_4 g _ (valueNeZero_3 1), Action.smul, Action.smul, Action.smul,
    ← coneIdentity, ← coneIdentity, Q.addIdentity_9]

inductive BotStepLinesCases : submoduleAddSubmonoid p → M.F → Prop
  | bot : BotStepLinesCases ⊥ 0
  | step {B x d} : BotStepLinesCases B x → d ∉ B → BotStepLinesCases (aevalNeIdeal d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : submoduleAddSubmonoid p} {x y ξ : M.F} {d : FpSpace p}
theorem dNeZero (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem cardNeZero (Q : SubDegLowFlagData a) (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] : ∃ x, BotStepLinesCases Q B x :=
  submoduleFgIffFiniteDimensional (P := fun B => ∃ x, BotStepLinesCases Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace BotStepLinesCases
theorem fin (h : BotStepLinesCases Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : BotStepLinesCases Q B x) (g : eventuallyFixingGL p) : BotStepLinesCases Q (B.map g.1.toLinearMap) (a.smul g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, Action.smul, coneEqZero]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, Action.smul, coneIdentity]
    change BotStepLinesCases Q _ (a.smul g _ ⊞₂ a.smul g _)
    rw [Q.subgroupZMod_4 g _ (dNeZero hd)]
    exact ih.step (by simpa using hd)
theorem isLocalRingIdentity (h : BotStepLinesCases Q B x) {g : eventuallyFixingGL p} (hg : ∀ v ∈ B, g.1 v = v) : a.smul g x = x := by
  induction h with
  | bot => exact coneEqZero _ _
  | step _ hd ih =>
    rw [Action.smul, coneIdentity]
    change a.smul g _ ⊞₂ a.smul g _ = _
    rw [Q.subgroupZMod_4 g _ (dNeZero hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v hvImpl => hg v (mem_sup_right hvImpl)]
theorem finrankBound_24 (h : BotStepLinesCases Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ conePairing ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ conePairing ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrankIdentity_9 hd]
    linarith [matrixBound ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (dNeZero hd)]
theorem valueNonneg_140 (h : BotStepLinesCases Q B x) (hd : d ≠ 0) : 0 ≤ conePairing (Q.F d) x := by
  simpa using h.finrankBound_24 fun u _ hu => valueNonneg_95 Q hd hu

variable (hQ : Q.AtTopHQCondition)
include hQ
theorem supportIdentity (h : BotStepLinesCases Q B x) (hd : d ∉ B) : conePairing (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.valueNonneg_140 (dNeZero hd))
  obtain ⟨g, rfl, signIdentity⟩ := atTopIdentity hd
  have := hQ _ (signIdentity.mono fun n hn => (h.map g⁻¹).isLocalRingIdentity hn)
  rwa [← matrixIdentity_20 (a.hom g) (a.rank_hom_app g Unit), ← Action.smul, ← Action.smul, ← Action.mulIdentity_47, mul_inv_cancel, Action.xIdentity_9,
    Q.subgroupZMod_4 g _ (valueNeZero_3 0)] at this
theorem powEqFinrank (h : BotStepLinesCases Q B x) : radius x ^ 2 = sNeMass Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [powEqMatrix, finrankIdentity_9 hd, ih, h.supportIdentity hQ hd, powIdentity_12 Q (dNeZero hd)]
    ring
theorem swap {u v : FpSpace p} (h : BotStepLinesCases Q C x) (hu : u ∉ C) (hvImpl : v ∉ aevalNeIdeal u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => hvImpl (mem_sup_right h)
  have u0 := dNeZero hu
  have v0 := dNeZero hvImpl
  refine expandEq ?_ ?_
  · rw [(h.step hu).supportIdentity hQ hvImpl]
    exact add_nonneg (valueNonneg_95 Q v0 u0) (h.valueNonneg_140 v0)
  · rw [(h.step hv').supportIdentity hQ (uNotMem hu hvImpl)]
    exact add_nonneg (valueNonneg_95 Q u0 v0) (h.valueNonneg_140 u0)
private theorem xEqY_62 (h : BotStepLinesCases Q B x) (lines : ∀ u ∈ B, u ≠ 0 → sNeMass Q ≤ conePairing x (Q.F u)) (h' : BotStepLinesCases Q B y) :
    x = y := xEqY_35 (h.powEqFinrank hQ ▸ h'.finrankBound_24 lines) (h'.powEqFinrank hQ ▸ h'.finrankBound_24 lines)
theorem finrankZModMem (h : BotStepLinesCases Q B x) : ∀ d ∈ B, d ≠ 0 → sNeMass Q ≤ conePairing x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, hvImpl⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrankIdentity_9 hvImpl).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := dNeZero hvImpl
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [matrixIdentity]
  obtain rfl | tendstoGtAtTop := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [matrixBound (Q.F u) (Q.F v) x, valueNonneg_95 Q d0 v0, lines u hu d0, matrixIdentity x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.smulEq r v tendstoGtAtTop, powIdentity_79, powIdentity_12 Q v0, h.supportIdentity hQ hvImpl, add_zero]
  by_cases hB : B ≤ aevalNeIdeal u
  · obtain rfl : B = aevalNeIdeal u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.xEqY_62 hQ lines (BotStepLinesCases.bot.step (by simpa using u0)), boxEqTop, ← Q.smulEq r v tendstoGtAtTop,
      ← flat Q u0 (by simpa [smul_mem_iff _ tendstoGtAtTop] using hvImpl), powIdentity_79, powIdentity_12 Q d0]
    exact le_add_of_nonneg_right (valueNonneg_95 Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, valuationSubringAlgebraMap_8, hLamGtEqValuationEqOneIff⟩ := isHomogeneousIffClosure hwu
    have split := linearMapEqB hw (valuationSubringAlgebraMap_8 ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := cardNeZero Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [valuationSubringAlgebraMap_8] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => hvImpl h.1
    have dim' : finrank (ZMod p) ↥(aevalNeIdeal v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(aevalNeIdeal v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrankIdentity_9 hv', finrankIdentity_14 hw (valuationSubringAlgebraMap_8 ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, hLamGtEqValuationEqOneIff u (mem_span_singleton_self u)⟩)) d0
    rw [h.xEqY_62 hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ hvImpl)]
    linarith [matrixBound (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), valueNonneg_95 Q d0 (dNeZero hw'),
      matrixIdentity (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem isomorphicImpl (h : BotStepLinesCases Q B x) (h' : BotStepLinesCases Q B y) : x = y := h.xEqY_62 hQ (h.finrankZModMem hQ) h'
end BotStepLinesCases

end ArithmeticProofFramework.ResidueGeometry.Top
