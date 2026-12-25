module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsAdmissibleWindow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime]

abbrev ResidueGaussianGeometry (p : ℕ) [Fact p.Prime] := GaussianGeometry (AlgebraicClosure (ZMod p))

namespace DupNamespaceIsDenseTheory
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem invFunEqU (v : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v) = v :=
  Function.leftInverse_invFun (onePointEmbedding p).injective v

theorem distBound_81 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (fibZMod p N z s) (fibZMod p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [fibZMod, Finset.sum_map, invFunEqU] using distBound_8 p (N.map (onePointEmbedding p))
    (fun v => z (Function.invFun (onePointEmbedding p) v)) (fun v => z' (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s)

theorem memMapInvFunEq (h : ∀ v ∈ N, z v = z' v) (s) : fibZMod p N z s = fibZMod p N z' s :=
  dist_le_zero.1 ((distBound_81 N z z' s).trans_eq (Finset.sum_eq_zero fun v hvImpl => by rw [h v hvImpl, dist_self]))

theorem cardIdentity_18 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (c : ℝ≥0) (s) :
    fibZMod p N (fun v => z v ⊞₂ c • n) s = fibZMod p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have comapBound : ∀ v ∈ N.map (onePointEmbedding (K := PrimeFieldClosure p) p), L2Filtration.PairingsCancelOnSteps n n' (z (Function.invFun (onePointEmbedding p) v)) := fun v hvImpl => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [invFunEqU]
    exact hk u hu
  simpa only [fibZMod, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sumIdentity_6 p _ _ (onePointEmbedding p s) hn comapBound fun _ => c
end DupNamespaceIsDenseTheory
open DupNamespaceIsDenseTheory

variable {W : ResidueGaussianGeometry p}
theorem actSubmoduleGt (g : mixedRenamingGroup) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • fibZMod p N z s = fibZMod p N (fun v => g • z v) s :=
  (appRangeCondition p _ _ _ (W.act.hom g) (W.rank_act g Unit)).symm
theorem submoduleSubmoduleMatrixMem (S : Set mixedRenamingGroup) : ConeClosedIsClosedConeData {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(isClosedIdentity_2 S).1, (isClosedIdentity_2 S).2, fun N z s hz g hg => by
    rw [actSubmoduleGt]
    exact memMapInvFunEq N (fun v hvImpl => hz v hvImpl g hg) s⟩
theorem submoduleMatrix_36 {Γ : Type} (Z : MixedSampleSpace → Γ) : ConeClosedIsClosedConeData {y : W.M.F | IsFixedByStabilizer Z y} := submoduleSubmoduleMatrixMem {g | moveVar g Z = Z}
theorem cardIdentity_24 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : IsUniformLocal T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (c : ℝ≥0) (s) :
    fibZMod p N (fun v => y v ⊞₂ c • entropyFiltration W T) s = fibZMod p N y s ⊞₂ ((N.card : ℝ≥0) * c) • entropyFiltration W T := by
  obtain ⟨B, hB, hZImpl⟩ := hT.rangeIdentity h
  rw [← hB.top]
  exact cardIdentity_18 N B.topInProof (fun v hvImpl => FamElimInrDepNilData.lamInProof_4 ((hy v hvImpl).existsMvPolynomialAeval hZImpl)) c s

theorem DupNamespaceIsDenseTheory.tendstoGtAtTop_15 (g : ℕ → mixedRenamingGroup) :
    SmulBoxClosedConeData {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, valueEqZero_4] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (RadialMetricAction.continuousGe.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, isometrySmulLipschitzWithEq, Function.comp_def] using
      (continuousGt.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, isOpenMemTarget⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v hvImpl => tendsto_iff_dist_tendsto_zero.1 (h v hvImpl)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [actSubmoduleGt]
    exact distBound_81 N _ _ s

namespace WeightedProjectiveModel
variable (B : WeightedProjectiveModel p W.M) (g : mixedRenamingGroup)
theorem actApp_3 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = FiniteMassSubmoduleSystem.rank S := (W.rank_act g ι _).trans (B.rank_app ι S)
def move : WeightedProjectiveModel p W.M := { B with φ := (W.act.hom g).comp B.φ, rank_app := B.actApp_3 g }
theorem moveIdentity_6 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (valueEqZero_4 g).symm]
theorem moveIdentity_9 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (valueEqZero_4 g).symm]
end WeightedProjectiveModel

end ArithmeticProofFramework.ResidueGeometry
