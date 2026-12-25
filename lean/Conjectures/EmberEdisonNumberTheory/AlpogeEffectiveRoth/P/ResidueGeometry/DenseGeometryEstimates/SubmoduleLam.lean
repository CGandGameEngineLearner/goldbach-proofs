import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

namespace PrimeNeZeroCondition_25

variable {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ}

theorem distBound_168 (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η) (r : submoduleInProof_29.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.evalEqZero_2 y) ≤ e) : IsClosedConvexNonempty {v : S.W.M.F | dist r (S.evalEqZero_2 v) ≤ e} := by
  have iso : Isometry S.evalEqZero_2 := FiniteMassSubmoduleSystem.isometryCone S.φ S.logLeNatAbs
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [lipschitzDistEqEq iso a b ht]
  have cn := dist_sq_geodesicPoint_le (S.evalEqZero_2 a) (S.evalEqZero_2 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (geodesicPoint (S.evalEqZero_2 a) (S.evalEqZero_2 b) t) ^ 2 ≤ e ^ 2 := by
    have mulBoundInProof := pow_le_pow_left₀ dist_nonneg ha 2
    have constantCoeffEqAdd := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.evalEqZero_2 a) (S.evalEqZero_2 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end PrimeNeZeroCondition_25

theorem submoduleLam : PrimeNeZeroCondition_25 := by
  intro p _ _ submoduleInProof_29 n lam η e Γ Δ S Z T y r hZImpl hT hy h
  obtain ⟨I, hI⟩ := hZImpl
  obtain ⟨J, hJImpl⟩ := hT
  have one : dist r (S.evalEqZero_2 y) ≤ e := by simpa using h 1 rfl
  exact DependsOnIndATheory.aMembership_9 (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.renamingZIdentity hJImpl).mono Finset.subset_union_right)
    (PrimeNeZeroCondition_25.distBound_168 S r one) fun g _ hg _ _ => h g hg

end Arithmetic.E.DenseGeometryEstimates
