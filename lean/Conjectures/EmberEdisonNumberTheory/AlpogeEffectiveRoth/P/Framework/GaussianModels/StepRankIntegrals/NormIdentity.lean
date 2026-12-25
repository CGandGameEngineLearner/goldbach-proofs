module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.CoordLeWithZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Isomorphic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open IsCompleteCAT0

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N}

theorem ClosedSubmoduleSystem.relIdentity_66 (T : ClosedSubmoduleSystem) (F G : T.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = (T.rel F.pt.1 (T.scale (-r) G.pt.1)).toReal := by
  rw [ClosedSubmoduleSystem.relIdentity_4 F.pt.2 (ClosedSubmoduleSystem.hSTendstoMem _ G.pt.2), L2Point.shiftedRelativeRank, RealValuedLattice.relEqSub_2, T.scale_eq_shift_neg, neg_neg]
  rfl

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x x' : PartitionPath N} {I : Finset N}
include hf hp

theorem relIdentity_73 (hx : Q x) (hx' : Q x') (h : PartitionPath.OnCommonChain I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  rw [R.relEqENNReal_9 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem distIdentity_11 (hx : Q x) (hx' : Q x') (h : PartitionPath.OnCommonChain I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = PartitionPath.entropyProfileDist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianPositivePart 1 r) := by
  have comm : PartitionPath.entropyProfileDist I x' x = PartitionPath.entropyProfileDist I x x' := by simp only [PartitionPath.entropyProfileDist, sub_sq_comm]
  have hd : 0 ≤ PartitionPath.entropyProfileDist I x x' := Real.sqrt_nonneg _
  simp only [L2Point.distEqIoi, ClosedSubmoduleSystem.relIdentity_66, e, e', R.relIdentity_73 hf hp hx hx' h, R.relIdentity_73 hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, ioiIdentity_2 hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem relEqNorm (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.scale c (R.U x)) (R.T.scale φ R.T.o)).toReal = gaussianPositivePart x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.valuationBoundEqNorm, ← R.relIdentity_73 hf hp hx hQ.zero hI.aevalIff_18,
    ← ClosedSubmoduleSystem.relEqENNReal c (R.mem x hx) (R.T.scale_mem_C _ _ ho), ← ClosedSubmoduleSystem.singleEqMul _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem plusTransLeEq (hx : Q x) {ξ finiteIndexInProof : ℝ} (h₀ : 0 < finiteIndexInProof) (le : finiteIndexInProof ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.dilate ξ)) (e' : n'.pt.1 = R.U (x.dilate finiteIndexInProof)) : n' = geodesicPoint L2Point.o n (finiteIndexInProof / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have zMod_11 : (L2Point.o : R.T.X).pt.1 = R.U PartitionPath.zero := (SubmoduleSystem.Sub.nIdentity _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.dilate η)),
      dist L2Point.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianPositivePart 1 r) := fun hη _ em => by
    rw [dist_comm, R.distIdentity_11 hf hp (hQ.scale hx hη) hQ.zero (hI.evalIff hη).aevalIff_18 em zMod_11,
      (hI.evalIff hη).valuationBoundEqNorm, (hQ.plus hx).evalIffEqNorm hη]
  refine pIdentity ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.distIdentity_11 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.evalIff_13 h₀ hξ) e' e, hI.valuationBoundEqNorm_2 h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem evalIffBound_2 (hx : Q x) {ξ finiteIndexInProof : ℝ} (h₀ : 0 < finiteIndexInProof) (le : finiteIndexInProof ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.scale (ξ * β) (R.U (x.dilate ξ)) ≤ R.T.scale (finiteIndexInProof * β) (R.U (x.dilate finiteIndexInProof)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.integralIdentityIdentity_13 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (L2Point.isLUBGtShift L2Point.o n (τ := finiteIndexInProof / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.plusTransLeEq hQ hf hp hx h₀ le e e'] at term
  have mvPolynomialPolynomial_4 := (ShiftLattice.shift (-(finiteIndexInProof * β))).monotone term
  rw [OrderIso.map_inf, ← ShiftLattice.shift_add, ← ShiftLattice.shift_add,
    show -(finiteIndexInProof * β) + finiteIndexInProof / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(finiteIndexInProof * β) + -(1 - finiteIndexInProof / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, ShiftLattice.shiftEqA] at mvPolynomialPolynomial_4
  rw [← e, ← e', R.T.scale_eq_shift_neg, R.T.scale_eq_shift_neg, ← SubmoduleSystem.Sub.nIdentity R.T.o]
  exact mvPolynomialPolynomial_4

theorem normIdentity_23 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (R.T.o ⊓ R.T.scale c (R.U x)) φ = gaussianPositivePart x.norm (c - φ) - gaussianPositivePart x.norm c := by
  have e := ClosedSubmoduleSystem.relIdentity_49 (R.T.scale_mem_C c _ (R.mem x hx)) hφ
  have e₀ := R.relEqNorm hQ hf hp hx c 0
  rw [ClosedSubmoduleSystem.sIdentity (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [SubmoduleSystem.Sub.nIdentity, R.relEqNorm hQ hf hp hx, e₀] at e
end ClosedSubUZeroData

end ArithmeticProofFramework
