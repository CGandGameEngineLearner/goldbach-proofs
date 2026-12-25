module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem sDistinct_2 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, onePointIdentity]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem Action.distIdentity_132 {G : Type} [Group G] (a : Action G M) (g : G) (x y : M.F) :
    dist (a.smul g x) (a.smul g y) = dist x y := (isometryCone_2 _ _).dist_eq x y

namespace PointHyperplaneModel
variable {X Y : PointHyperplaneModel a}
theorem setoidIdentity_6 (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) (s) :
    a.smul g (X.pointFiltration s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (pointVector s)) ⊞₂ X.H (toLinearMapOnePoint g (pointCovector s))) := by
  rw [← X.smul_F g _ (valueNeZero_5 s), ← X.smul_H g _ (linearMapZeroApply s), pointFiltration, Action.smul, coneIdentity_2, coneIdentity]
  rfl
theorem setoidIdentity_21 (s s' : OnePoint (ZMod p)) :
    ∃ g : eventuallyFixingGL p, ∀ X : PointHyperplaneModel a, a.smul g (X.pointFiltration s) = X.pointFiltration s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sDistinct_2 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := sDistinct_2 s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := eventuallyFixingGL.finsuppLapplyIdentity_6 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [setoidIdentity_6, e, e', X.F_smul r _ hr, X.H_smul r' _ hr', hs, pointFiltration]⟩
theorem distIdentity_45 (X Y : PointHyperplaneModel a) (s s') : dist (X.pointFiltration s) (Y.pointFiltration s) = dist (X.pointFiltration s') (Y.pointFiltration s') := by
  obtain ⟨g, h⟩ := setoidIdentity_21 (a := a) s s'
  rw [← h, ← h, Action.distIdentity_132]
theorem setoidEqPow (X : PointHyperplaneModel a) (s) : radius (X.pointFiltration s) ^ 2 = radius (X.f 0) ^ 2 / 2 := by
  classical
  rw [← matrixEqPow, X.topConstSmul.matrixIdentity_87, ite_eq_left rfl, pairing, matrixEqPow]
theorem setoidIdentity_4 (X : PointHyperplaneModel a) (s s') : radius (X.pointFiltration s) = radius (X.pointFiltration s') :=
  (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [setoidEqPow, setoidEqPow])
theorem Compatible.matrixIdentity_115 (h : Compatible X Y) (s) : conePairing (X.pointFiltration s) (Y.pointFiltration s) = pairing X Y / 2 := by
  classical
  rw [h.matrixIdentity_87, ite_eq_left rfl]
theorem Compatible.matrixEqZero_12 (h : Compatible X Y) (h0 : pairing X Y = 0) (s t) : conePairing (X.pointFiltration s) (Y.pointFiltration t) = 0 := by
  classical
  rw [h.matrixIdentity_87, h0]
  simp
theorem powIdentity_82 (X : PointHyperplaneModel a) : radius X.V ^ 2 = 2 * radius (X.f 0) ^ 2 := by
  rw [V, powEqMatrix, X.conePairing_F_F_eq_zero, X.powIdentity_12 (valueNeZero_3 1)]
  ring
theorem matrixEqZero_28 (X : PointHyperplaneModel a) (s) : conePairing (X.pointFiltration s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := powEqMatrix (X.pointFiltration s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.setoidIdentity_2 s).1, X.powIdentity_12 (valueNeZero_5 s), setoidEqPow, valuationIdentity_3, mul_pow, powIdentity_82] at h
  push_cast at h
  linarith
theorem distBound_115 (X Y : PointHyperplaneModel a) (s) :
    dist (X.pointFiltration s) (Y.pointFiltration s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (subgroupZMod_5 p 0 1).1 (e p 0) = e p 1 := by simp [subgroupZMod_5]
    rw [f, f, ← e, ← X.smul_F _ _ (valueNeZero_3 0), ← Y.smul_F _ _ (valueNeZero_3 0), Action.distIdentity_132]
  have h₂ := distBound (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [distIdentity_45 X Y s OnePoint.infty, pointFiltration, pointFiltration, RadialMetricAction.distIdentity]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem finrankBoundEqSetoid (ι : ℕ ↪ ℕ) : ∃ g : eventuallyFixingGL p, ∀ (X : PointHyperplaneModel a) s, (X.finrankBound ι).pointFiltration s = a.smul g (X.pointFiltration s) := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (p := p) (n := 2) (fun i => e p (ι i)) (fun i => coordFunctional p (ι i))
    (fun i => eventuallyGtAtTopMono _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have hvImpl : ∀ s, g.1 (pointVector s) = zMod_14 ι (pointVector s) := by
    rintro (_ | s)
    · exact h₁.1.trans (zModIdentity_10 ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = zMod_14 ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, zModIdentity_10, zModIdentity_10]
  have hφ : ∀ s, toLinearMapOnePoint g (pointCovector s) = finsuppLcomapDomain ι (pointCovector s) := by
    rintro (_ | s)
    · exact h₀.2.trans (finsuppLapplyIdentity ι 0).symm
    · change toLinearMapOnePoint g (s • coordFunctional p 0 - coordFunctional p 1) = finsuppLcomapDomain ι (s • coordFunctional p 0 - coordFunctional p 1)
      rw [← finsuppLapplyIdentity] at h₀ h₁
      rw [toLinearMapOnePoint, finsuppLcomapDomain, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [setoidIdentity_6, hvImpl, hφ]; rfl⟩
end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry
