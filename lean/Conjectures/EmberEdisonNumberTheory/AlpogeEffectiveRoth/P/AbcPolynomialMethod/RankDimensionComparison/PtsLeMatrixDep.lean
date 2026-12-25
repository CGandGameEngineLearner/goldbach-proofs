module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.DepNonneg

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section CompleteMeasuredSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem galoisConnectionSub_3 (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd) :
    GaloisConnection (Sub.subInProof_34 t : M.Sub ι → M.Sub κ) (Sub.subInProof_53 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem subBound_40 (f : M.toSubmoduleSystem.subalgebraEnd) {A F : M.Sub ι} (h : F ≤ Sub.subInProof_18 f ⊥) :
    rank (A.subInProof_3 f : M.Sub ι) + rank F ≤ rank (A ⊔ F) := by
  rw [subIdentity_6 f (A ⊔ F)]
  exact add_le_add (strictMono_rank.monotone ((Sub.galoisConnectionSub f).monotone_l le_sup_left))
    (strictMono_rank.monotone (le_inf le_sup_right h))

theorem subIdentity_41 (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd) (A : M.Sub ι) (B : M.Sub κ) :
    rank (A.subInProof_34 t ⊔ B : M.Sub κ) - rank B = rank A - rank (A ⊓ B.subInProof_53 t) := by
  have h := congrArg ENNReal.toReal (M.relIdentity_26 t A B)
  rw [relIdentity_4, relIdentity_4, RealValuedLattice.rel, RealValuedLattice.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem singleSubLe (t : Matrix Unit ι M.toSubmoduleSystem.subalgebraEnd) (U : M.Sub Unit) (i : ι) :
    U.subInProof_3 (t () i) ≤ (U.pow ι).subInProof_34 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.aevalMemSubmodule_3.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [sumIdentity_15, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end CompleteMeasuredSubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ)

theorem subIdentity_155 (f : S.m.N.toSubmoduleSystem.subalgebraEnd) :
    (S.oneLeValuation t).subInProof_3 f = Sub.subInProof_3 (f * S.m.a.G.degreeOfEqMinpoly (S.integralBound t)) ⊤ := (Sub.mulIdentity_15 _ _ _).symm

theorem subLeMvPolynomial {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤
      rank (((S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1))).subInProof_3 (S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)))) := by
  rw [← Sub.mulIdentity_15, subIdentity_155, S.integralBoundEqMvPolynomial, ← subIdentity_155]
  have h₁ := subIdentity_6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeValuation t)
  have h₂ := strictMono_rank.monotone (inf_le_inf_left (S.oneLeValuation t) (S.subBound_14 h))
  linarith

theorem cardLeSup (𝒜 : Finset (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    𝒜.card * (rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) ≤
      rank (𝒜.sup fun a => (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WittCoordinatePolynomials.affineHeightImpl (dep := dep) S.p) with
  | empty => simp [FiniteMassSubmoduleSystem.rank_bot]
  | insert a s hasImpl hminImpl ih =>
    have kill : (s.sup fun a' => (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.subInProof_18 (S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.galoisConnectionSub _ _ _).1 <| by
      rw [← Sub.mulIdentity_15, subIdentity_155, S.integralBoundEqZero_3 (ne_of_mem_of_not_mem ha' hasImpl) (hminImpl a' ha'), Sub.botIdentity]
    have h₁ := subBound_40 (A := (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := subLeMvPolynomial S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hasImpl, Nat.cast_succ]
    linarith

theorem mvPolynomialLeComap (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep}
    (ha : WittCoordinatePolynomials.finsuppWeight S.p 1 a < S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) :
    (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.intermediateFieldGt {d | ∑ β, S.comapInProof d β < S.P.N - 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep)} := by
  refine (S.mvPolynomialLeDep a t).trans (S.m.a.G.sBoundSubLe ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.comapInProof d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.toCMemIntegralBound.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (oneLeLam S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← sumIdentity_100, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 8 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.factorialBoundValuePosLe (Nat.cast_nonneg _)
  have hb0Impl : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.cast_nonneg _
  show ∑ β, S.comapInProof d β < _
  linarith

theorem ptsLeMatrixDep (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).ncard *
        (rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) + rank (S.m.lift (S.X.idealMvPowerSeries S.P)) ≤
      rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift (S.X.idealMvPowerSeries S.P) : S.m.N.Sub Unit) := by
  have fin := pts_2 (oneLeLam S) 0 0 (S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)
  have cardBound_2 : 0 ≤ 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ := by have := S.factorialBoundValuePosLe; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35 := fun a ha β => by
    have h₁ := (singleLeSumMemUnivMem _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (oneLeLam S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ ≤ S.submoduleInProof_35 := (sub_le_self _ cardBound_2).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (oneLeLam S β)))
  have lead := cardLeSup S t _ small
  set F := fin.toFinset.sup fun a => (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 := Finset.sup_le fun a ha =>
    singleSubLe S.matrixDep_2 _ ⟨a, (ptsIff.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have isOpenMemTarget := Finset.sup_le fun a ha => mvPolynomialLeComap S t ht (ptsIff.1 (fin.mem_toFinset.1 ha))
  have matrixInProof_15 : F ⊓ S.m.lift (S.X.idealMvPowerSeries S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf isOpenMemTarget S.liftLeCard_2).trans ?_
    rw [← SubalgebraEndIdemSupportIdentityData.interIdentity_3, ← S.m.a.G.emptyEqBot]
    exact S.m.a.G.sBoundSubLe fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := rank_sup_add_rank_inf F (S.m.lift (S.X.idealMvPowerSeries S.P))
  have mono := strictMono_rank.monotone (sup_le_sup_right inside (S.m.lift (S.X.idealMvPowerSeries S.P)))
  rw [matrixInProof_15, FiniteMassSubmoduleSystem.rank_bot] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory
