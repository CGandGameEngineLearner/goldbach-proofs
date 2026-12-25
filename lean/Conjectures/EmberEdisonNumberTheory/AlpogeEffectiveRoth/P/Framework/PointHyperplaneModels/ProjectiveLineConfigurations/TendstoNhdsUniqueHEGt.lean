module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Indep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.BotIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms TendstoNatFloorMulDivAtTopTendstoTheory
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M) (s : OnePoint K)
theorem smulContLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (s') :
    radius (frobeniusLimit p N z s) ≤ radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.mapFiltration (c • x) = c • d.mapFiltration x := L2Filtration.lipschitzWithMkOneEq _ _ _
  have cont : Continuous d.mapFiltration := (L2Filtration.lipschitzWithInProof _ (d.rank_app Unit) (d.app_top Unit)).continuous
  have lim := tendstoGtAtTop_25 p N (fun v _ => (cont.tendsto _).comp (tendstoGtLab p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((tendstoGtLab_2 p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := labGt p N f z
  obtain ⟨D', hD'⟩ := existsInjInjective p N f (y := fun v => d.mapFiltration (lab p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ botIdentity_12 d (labGe p f (z v))⟩
  have level := dataIdentityDataLe d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (valueNeZero_4 (pNeNatDegree p f s)) (valueNeZero_4 (pNeNatDegree p f s'))
  rw [hD.fib, hD'.fib, valuationIdentity_3, valuationIdentity_3] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (algebraMapNeZero_3 p f).bot_lt)
theorem onePointLab {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) :
    L2Filtration.PairingsCancelOnSteps n n' (frobeniusLimit p N z s) :=
  have comapBoundZeroLeOneLe := hn.supClosedInclusion
  stepMembership_4 p N (𝒟 := {S | L2Filtration.PairingsCancelAt n n' S}) comapBoundZeroLeOneLe.2.1 comapBoundZeroLeOneLe.1 comapBoundZeroLeOneLe.2.2.2.2 (wordSubmoduleSystem n n' hn) hk s
private theorem labIdentity_22 {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    frobeniusLimit p N (fun v => lab p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • lab p f n) s =
      frobeniusLimit p N (fun v => lab p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • lab p f n := by
  obtain ⟨c, -, hc, comapBound⟩ := cellIff hn (inv_ne_zero (algebraMapNeZero_3 p f)) 0 (p ^ f * f)
  rw [inv_inv, L2Filtration.natAbsEqX, ← labEqZIdentity] at hc
  have comapBoundZeroLeOneLe := hn.supClosedInclusion
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • lab p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (algebraMapNeZero_3 p f), mul_comm]
  have int : ∀ v, IsIntegerStepWithin ((p : ℝ≥0) ^ (f + f) • lab p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (labGe p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := existsInjInjective p N (f + f) (y := fun v => lab p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := existsInjInjective p N (f + f)
    (y := fun v => lab p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • lab p f n) fun v _ =>
      ⟨_, by rw [boxIdentity, mult]; exact (int v).box (c.int.smul _)⟩
  have onePointInfinite : ∀ v, L2Filtration.PairingsCancelOnSteps c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, L2Filtration.stepBoundInProof (algebraMapNeZero_3 p _)]
    exact comapBound _ (labMembership p (𝒟 := {S | L2Filtration.PairingsCancelAt n n' S}) comapBoundZeroLeOneLe.2.1 comapBoundZeroLeOneLe.1 (hk _ (algebraMapMemI N v)) f _)
  have level := sumIdentity_84 c D D' (hD'.g.trans hD.g.symm) onePointInfinite (fun v => m (existsIdealMvPolynomial N v))
    (fun v => by rw [hD'.z, hD.z, boxIdentity, mult]) _ (valueNeZero_4 (pNeNatDegree p (f + f) s))
  rw [hD.fib, hD'.fib, sumIdentity_148 N m, ← mult, ← boxIdentity, Nat.cast_sum, Finset.sum_div] at level
  exact xEqY_20 (algebraMapNeZero_3 p _) level
theorem sumIdentity_6 {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    frobeniusLimit p N (fun v => z v ⊞₂ a v • n) s = frobeniusLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := tendstoGtAtTop_25 p N
    (fun v _ => tendstoGeDist (tendstoGtLab p (z v)) (tendstoGt_17 (tendstoGtAtTop_37 p (a v)) (tendstoGtLab p n))) s
  have right := tendstoGeDist (tendstoGtLab_2 p N z s)
    (tendstoGt_17 (tendsto_finsetSum N fun v _ => tendstoGtAtTop_37 p (a v)) (tendstoGtLab p n))
  exact tendsto_nhds_unique left (right.congr fun f => (labIdentity_22 p N z s hn hk f _).symm)
theorem tendstoNhdsUniqueHEGt {𝒰 𝒰' : Set (OneCoordSub M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, SubmoduleSystem.GeneratedBy 𝒰' Unit ((z' v).step a)) :
    frobeniusLimit p N (fun v => z v ⊞₂ z' v) s = frobeniusLimit p N z s ⊞₂ frobeniusLimit p N z' s := by
  refine tendsto_nhds_unique
    (tendstoGtAtTop_25 p N (fun v _ => tendstoGeDist (tendstoGtLab p (z v)) (tendstoGtLab p (z' v))) s)
    ((tendstoGeDist (tendstoGtLab_2 p N z s) (tendstoGtLab_2 p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := labGt p N f z
  obtain ⟨E', hEImpl⟩ := labGt p N f z'
  obtain ⟨E'', hE''⟩ := existsInjInjective p N f (y := fun v => lab p f (z v) ⊞₂ lab p f (z' v)) fun v _ =>
    ⟨_, by rw [boxIdentity]; exact (labGe p f _).box (labGe p f _)⟩
  have uniformMordellCountSharpEqRoot : ∀ {𝒱 : Set (OneCoordSub M)} {y : OneCoordFiltration M}, (∀ a, SubmoduleSystem.GeneratedBy 𝒱 Unit (y.step a)) →
      ∀ a, SubmoduleSystem.GeneratedBy 𝒱 Unit (((p : ℝ≥0) ^ f • lab p f y).step a) := fun hy a => by
    rw [L2Filtration.stepBoundInProof (algebraMapNeZero_3 p _)]
    exact labMembership p (𝒟 := {A | SubmoduleSystem.GeneratedBy _ Unit A}) (SubmoduleSystem.GeneratedBy.top _) (.bot _) hy f _
  have level := BinaryForms.add h E E' E'' (fun v => hE.z v ▸ uniformMordellCountSharpEqRoot (hz _ (algebraMapMemI N v)))
    (fun v => hEImpl.z v ▸ uniformMordellCountSharpEqRoot (hz' _ (algebraMapMemI N v))) ⟨hEImpl.g.trans hE.g.symm, hE''.g.trans hE.g.symm⟩
    (fun v => by rw [hE''.z, hE.z, hEImpl.z, boxIdentity]) _ (valueNeZero_4 (pNeNatDegree p f s))
  rw [hE.fib, hEImpl.fib, hE''.fib, ← boxIdentity] at level
  exact (xEqY_20 (algebraMapNeZero_3 p _) level).symm
end ArithmeticProofFramework.ResidueGeometry
