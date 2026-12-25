import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LabDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.LiftingModels.ConeEqv

section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l η' l' : ℝ} {G : PrimePowerFiltrationRule W j} [W.IsDense]

theorem liftEqLab_3 (O : LiftingModel D η l G) (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : PrimePowerFiltrationRule W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (hiEndNNReal η' l') (S.indicator (windowTent η' l')) q ∧ ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
      aevalEqRange W (aevalIdentity_4 η' l') (fibZMod p (onePointZMod_5 p) (lab x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        lab q (fun E => hiEndNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨primeInProof_36, primeInProof_37, hb⟩ := ResidueGeometry.LevelLift.existsIndicator h'
  obtain ⟨g, hg⟩ := ResidueGeometry.LevelLift.existsRangeAlgebraicIndependent (j := j) h
  let K : CutOutInWeightImpl.MeasurableSetIndicatorIndicatorClass := ⟨S, hS⟩
  have hu := PrimePowerModules.EqvConeTheory.aevalEqAlgebraMap h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := CutOutInWeightImpl.existsLimSig (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have distInProof_12 := ResidueGeometry.LevelLift.submoduleZModFinrankIdentity g zero_ne_one
  have base := hq.onePointInfty_4 h hG distInProof_12 _ (ResidueGeometry.LevelLift.isUnitMatrixZMod h) (6 : ZMod p)
    ((ResidueGeometry.LevelLift.zModEqC 6).trans ((mul_one _).symm.trans (congrArg _ ResidueGeometry.LevelLift.zModEqOne_2.symm)))
  have fix : IsFixedByStabilizer (ResidueGeometry.LevelLift.submoduleZMod_6 p j 0) (projFixedByStabilizer (ResidueGeometry.LevelLift.submoduleZMod_6 p j 0) Φ) := (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 Φ).1
  rw [hg.lEqZero, hg.singleIdentity_11, (eqvEqY (ResidueGeometry.LevelLift.generalPositionSubmoduleZMod_2 0).valuationIdentity_2 fix).2, boxMidIdentityEq, ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := ResidueGeometry.LevelLift.algebraicNumbersEqConj distInProof_12 hE
  obtain rfl : moveVar σ (evenForm (column g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : moveVar σ (evenForm (column g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : PrimePowerFiltrationRule W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • lab x (fun E => c • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) s =
        lab x (fun E => c • G.up (j + 1) E) (moveVar σ (evenForm (column g 0))) (moveVar σ (evenForm (column g 1))) s := fun c hx s => by
    obtain ⟨u, u', -⟩ := indepIff.1 (zModInfty distInProof_12 s).1
    rw [lab, isometrySmulLipschitzWithEq, hx σ _ u, (ResidueGeometry.LevelLift.eqvSmulGt (ResidueGeometry.LevelLift.leSuccSubmoduleZMod h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.isCenteredEquivariant.eqv, ← (hΦ.cut (hΦ.aevalEqU h hG)).trans base,
    monoSubsetUnionRightEq σ (hu.fix.impMono (ResidueGeometry.LevelLift.generalPositionSubmoduleZMod zero_ne_one).valuationIdentity_2.1), actSubmoduleGt]
  simp only [move _ hx.isCenteredEquivariant.eqv]

end Arithmetic.E.DenseGeometryEstimates
