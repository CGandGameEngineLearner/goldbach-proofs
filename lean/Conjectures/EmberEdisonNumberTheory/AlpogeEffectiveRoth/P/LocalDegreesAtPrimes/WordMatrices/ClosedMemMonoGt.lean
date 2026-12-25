module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.Below
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.LubDir

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem oneBound_193 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : expInProof_19 u (-φ) ≤ 1 := by
  unfold expInProof_19
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_6 (σ : UltrafilterFilterAtTopExpNonnegData) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendstoGtHyperfilter.const_div_atTop c

theorem UltrafilterFilterAtTopExpNonnegData.tendstoGt_31 (σ : UltrafilterFilterAtTopExpNonnegData) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendstoGt_6 c))
  filter_upwards [h, σ.atTopInProof] with J hJImpl pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem UltrafilterFilterAtTopExpNonnegData.tendstoGtLog_10 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expInProof_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendstoGt_31 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.atTopInProof.mono fun J hJImpl => logBound_154 hJImpl.le ϑ)
  filter_upwards [σ.atTopInProof] with J hJImpl using (mul_div_cancel_right₀ _ hJImpl.ne').symm

namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem subMatrix_3 (d : ArakelovDegree A) {S : A.M.Sub Unit} (hS : A.IsStepGenerated S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.rationalMapDegreeDefect (directSumSubspace S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FiniteMassSubmoduleSystem.rank S) * Real.log n| ≤ 3 * lamBinEntropy 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have integralIdentity : ∀ {U : A.M.Sub Unit}, A.IsStepGenerated U → d.rationalMapDegreeDefect U (n • (1 : Matrix Unit Unit ℚ)) = FiniteMassSubmoduleSystem.rank U * Real.log n :=
    fun hU => by rw [d.addIdentity_31 hU _ h₀.ne', d.matrixEqZero_11 hU, SubmoduleSystem.Sub.matrixEqS, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.rationalMapDegreeDefect (directSumSubspace S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.rationalMapDegreeDefect (directSumSubspace (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    submoduleSystemSubEq d (Equiv.sumComm _ _) (submoduleSystemDirectSumSubmodules subInProof_24 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.matrixLeCard_2 (t := n • (1 : Matrix Unit Unit ℚ)) subInProof_24
    (by rw [SubmoduleSystem.Sub.smulMemMapSmulEq unit, SubmoduleSystem.Sub.matrixEqS]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [ArakelovDegree.supportGtLog, top_inf_eq, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 unit, SubmoduleSystem.Sub.comapIffValuation_4, integralIdentity hS, integralIdentity subInProof_24,
    ← swap] at key
  have mass : FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem selOfForallLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) (h' : ∀ J, A.IsStepGenerated (S' J))
    (le : ∀ J, S J ≤ S' J) : (intermediateFieldGt S h : SubMatrixWordWordData A σ) ≤ intermediateFieldGt S' h' :=
  belowIff_4.2 ⟨fun _ => selImpl ℚ id, selGt _, .of_forall fun J x hx => by
    rw [arithmeticActionIdentity_7]
    exact ⟨le J hx, rfl⟩⟩

theorem oBound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) : (intermediateFieldGt S h : SubMatrixWordWordData A σ) ≤ o :=
  selOfForallLe h _ fun _ => le_top

theorem tendstoGt_9 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FiniteMassSubmoduleSystem.rank (S J)) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => FiniteMassSubmoduleSystem.rank (S J))) :=
  tendstoTendstoGt σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _), ← A.mass]
    exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top)

variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem closedMonoLe {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) : R.U (intermediateFieldGt S h) ≤ R.C.o.pow Unit := by
  rw [ClosedSubmoduleSystem.nIdentity, ← R.unitInProof]
  exact R.mono (oBound h)

theorem mulIdentity_497 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.normLeN (R.U (intermediateFieldGt S h)) φ = φ * ultralimit σ.𝒰 fun J => FiniteMassSubmoduleSystem.rank (S J) := by
  have lim := σ.tendstoGt_31 (a := (1 - ultralimit σ.𝒰 fun J => FiniteMassSubmoduleSystem.rank (S J)) * -φ) ?_
    (.of_forall fun J => subMatrix_3 d (h J) (valuePos_42 (σ.u J) (-φ)) (oneBound_193 _ hφ))
  · have integralIdentity := tendsto_nhds_unique (tendstoGtMatrix_6 R φ (w := h) (r := filterLeMul_2 σ) (n := existsFilterMatrix σ)) lim
    have hPrimrecSuccEqZero_10 := R.C.pow_mem Unit
    rw [ClosedSubmoduleSystem.normLeN, ← MeasuredSubmoduleSystem.relIdentity, ClosedSubmoduleSystem.relEqIntegralIdentity (R.C.sup_scale_mem_L φ _ (R.mem _))
      (ClosedSubmoduleSystem.hSTendstoMem φ hPrimrecSuccEqZero_10) le_sup_right, ClosedSubmoduleSystem.integralIdentityIdentity_6 φ hPrimrecSuccEqZero_10, LatticeSystem.integralIdentityEqZero]
    refine (congrArg (· - _) integralIdentity).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendstoGt_9 S)).mul (σ.tendstoGtLog_10 (-φ))

theorem mulIdentityZeroLeOneGt {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) :
    R.C.localRank (R.U (intermediateFieldGt S h)) = ultralimit σ.𝒰 fun J => FiniteMassSubmoduleSystem.rank (S J) :=
  (mulIdentity_497 R h zero_le_one).trans (one_mul _)

theorem closedMem_2 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) : R.C.IsPure (R.U (intermediateFieldGt S h)) :=
  (ClosedSubmoduleSystem.mulIdentity_63 (R.mem _) (closedMonoLe R h)).2 fun φ hφ => by rw [mulIdentity_497 R h hφ, mulIdentityZeroLeOneGt]

theorem closedMemMonoGt {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) (h' : ∀ J, A.IsStepGenerated (S' J))
    (e : Tendsto (fun J => RealValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (intermediateFieldGt (fun J => S J ⊓ S' J) fun J => submoduleSystemInf (h J) (h' J)) = R.U (intermediateFieldGt S h) := by
  refine (closedMem_2 R _).sIdentity_3 (closedMem_2 R h) (R.mono (selOfForallLe _ _ fun _ => inf_le_left)) ?_
  rw [mulIdentityZeroLeOneGt, mulIdentityZeroLeOneGt]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendstoGt_9 S).sub (tendstoGt_9 fun J => S J ⊓ S' J)) e)).le

end SubMatrixWordWordData
end ArithmeticProofFramework
