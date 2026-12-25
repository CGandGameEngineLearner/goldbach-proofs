module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.GramEqDet
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.TagMove
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.Forms
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.ElimInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.Below

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : SubringLamCondition p γ lam)
namespace PrimePowerFiltrationSystem
include ok

theorem coneLam_2 (g : stableGLModPow p m) : SmulBoxMatrixInfixlData {y | Cone (S.wittVectorLow γ lam ι '' {N | ArithmeticCondition g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, mulEqCard, hx, hy, hz⟩ := ((atTopInProof_13 g).and ((S.yMemForms ok hx).and
    ((S.yMemForms ok hy).and (S.yMemForms ok hz)))).exists
  exact (S.formsLam ok mulEqCard).add x hx y hy z hz

theorem atTopAnd (g : stableGLModPow p m) (y : W.M.F) (h : Cone (S.wittVectorLow γ lam ι '' {N | ArithmeticCondition g N}) y) : SubMatrixLowRelEqCases y :=
  let ⟨_, mulEqCard, hy⟩ := ((atTopInProof_13 g).and (S.yMemForms ok h)).exists
  S.topLow ok mulEqCard hy

theorem lamEqFinrankIdentity (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, L2Filtration.IsOpposite (S.wittVectorLow γ lam ι (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j') ∨ FinrankIdentityCondition 1 l N →
      L2Filtration.PairingsCancelOnSteps (S.wittVectorLow γ lam ι (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o (S.wittVectorLow γ lam ι N) := by
  have line : ∀ j' ≤ j, S.wittVectorLow γ lam ι (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j') = S.G γ (m + 1) j' (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) :=
    fun j' h => (S.lamEqWittVector (submoduleFgSpanSingleton _ _)).trans (S.wittVectorEqAdd ok.pf submoduleSubfield_7 (h.trans hj))
  obtain ⟨o, topInProof, hN, on, comapBound⟩ := S.submoduleSubfieldBound (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, topInProof, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ comapBound j' h
  · obtain ⟨d, hd⟩ := S.existsElimInrLam (ι := ι) ok off
    have eqvRefl := S.eqvReflSubmoduleMatrix ok.pf hj
    have hEqvReflIdentity := (eqvRefl.eqv.aevalEqU (submoduleZModSubmoduleSubfield (ι := ι) (l := l))).renamingZIdentity (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
    rw [topInProof.sEqStep, matrixIdentity, matrixEqZero_6 disjointElimBind (eqvRefl.isCentered _ submoduleZModSubmoduleSubfield) hEqvReflIdentity hd, matrixIdentity,
      matrixEqZero_6 disjointElimBind hN on hd, add_zero]

open Classical in
private theorem lamEqWittVector_3 {N : subringInProof_5 p m} (h : ModulesCondition N) : ∀ᶠ d in atTop, S.wittVectorLow γ lam ι N =
    if N.FG then S.wittVector_4 γ ι (N ⊓ low p m d) else S.wittVector_4 γ ι (N ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := lowIff.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.lamEqWittVector fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d signIdentity
    rw [ite_eq_right cof.notLowIffMem, S.lamEqWittVector_2 ok signIdentity]

theorem matrixConditionGtFinsuppSingle : SupportedEqSpanSingleSupportSingleTheory.MatrixCondition_17 (fun N : {N : subringInProof_5 p m // ModulesCondition N} => S.wittVectorLow γ lam ι N.1)
    fun (g : stableGLModPow p m) N => ⟨valuationStrictBound g N.1, N.2.valuationStrictBound g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, dataAt⟩ := ((lowIdentity_7 g).and (eventually_all.2 fun i =>
    (S.lamEqWittVector_3 (ι := ι) ok (a i).2).and (S.lamEqWittVector_3 (ι := ι) ok ((a i).2.valuationStrictBound g)))).exists
  have move : ∀ N : subringInProof_5 p m, stableGLToRenaming _ ι g • S.wittVector_4 γ ι (N ⊓ low p m d) = S.wittVector_4 γ ι (valuationStrictBound g N ⊓ low p m d) := fun N => by
    rw [S.matrixZModEqWittVector ok.pf (leLowIff (lowInProof d) inf_le_right), submoduleMapInfEq, fix]
  have top : stableGLToRenaming _ ι g • S.wittVector_4 γ ι (low p m d) = S.wittVector_4 γ ι (low p m d) := by rw [S.matrixZModEqWittVector ok.pf (lowInProof d), fix]
  have comapBound := fun N : subringInProof_5 p m => S.wittVectorLow_3 (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (dataAt i).1, fun i => (dataAt i).2, iffNIdentityInvMulCancel]
  exact SupportedEqSpanSingleSupportSingleTheory.appCone_2 (W.act.hom (stableGLToRenaming _ ι g)) (W.rank_act _) (S.wittVectorLow_2 ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨comapBound _, comapBound _⟩) (fun i => ⟨comapBound _, comapBound _⟩) _ t α

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
