module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.RankDimensionComparison.DisjointUnion
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem elimInrIdentity (p : ℕ) (ω : ι → ℝ) (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    WittCoordinatePolynomials.finsuppWeight p ω a = ∑ β : WittCoordinatePolynomials.elimInr dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WittCoordinatePolynomials.finsuppWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem mvPolynomialLeU {K : Type} [Field K] {s : Set (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep)} {U : Submodule K (WittCoordinatePolynomials.idealMvPowerSeries K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem aevalIdentityIdentity_32 (T : Finset ι) (β : WittCoordinatePolynomials.elimInr dep) : (aevalIdentity_3 (aevalEqZero_3 dep T) β : ℝ) = WittCoordinatePolynomials.valuationLtOne_2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [aevalIdentity_3, aevalEqZero_3, WittCoordinatePolynomials.valuationLtOne_2, h]

theorem aevalIdentityEqSum {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (aevalIdentity_3 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [aevalIdentity_3, h]]
  exact Finset.sum_congr rfl fun β h => by simp [aevalIdentity_3, h]

variable (S : SubringGenEvalCanData dep)

def finrankBound_4 (t : WittCoordinatePolynomials.elimInr dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure S.p) dep) where
  carrier := {φ | (S.oneLeValuation t).subInProof_3 (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.addBound_11 _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.botIdentity]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.smulMemLe _ _ _).trans hφ

theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem oneLeLam (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem comapNonneg_2 (d : WittCoordinatePolynomials.elimInr dep → ℕ) (β : WittCoordinatePolynomials.elimInr dep) : 0 ≤ S.comapInProof d β := by
  have := castPosOutLt S
  unfold SubringGenEvalCanData.comapInProof WittCellGeometry.comapInProof
  positivity
theorem comapIdentity_17 (d w : WittCoordinatePolynomials.elimInr dep → ℕ) (β : WittCoordinatePolynomials.elimInr dep) :
    S.comapInProof (d + w) β = S.comapInProof d β + w β / (S.p : ℝ) ^ (S.ddImpl + β.1.2) := by
  simp only [SubringGenEvalCanData.comapInProof, WittCellGeometry.comapInProof, Pi.add_apply, Nat.cast_add, add_div]
theorem cardBound_75 : Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.cardDepLe
  have := S.ok.ε_pos
  have := S.valuePos_7
  rw [S.ok.variableChangeEq]
  nlinarith

variable {S} {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ}
theorem powLeComap (h : S.GeneralPositionImpl t C₀) {s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} {d : WittCoordinatePolynomials.elimInr dep → ℕ} (hd : d ∈ S.integralBound (t + s)) (β : WittCoordinatePolynomials.elimInr dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.comapInProof d β ∧ S.comapInProof d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.toCMemIntegralBound.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (oneLeLam S _) (pow_pos (castPosOutLt S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem submoduleDepLeFinrankBound (h : S.GeneralPositionImpl t C₀) : WittCoordinatePolynomials.submoduleDep_9 S.p dep (intermediateFieldAlgebraicClosure S.p) 1 S.P.N ≤ finrankBound_4 S t (S.m.lift (S.X.idealMvPowerSeries S.P)) := by
  refine mvPolynomialLeU fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mvPolynomialLeDep a t).trans (le_trans (S.m.a.G.sBoundSubLe ?_) S.cardLeLift)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (powLeComap h hd β).1
  rw [← hs, elimInrIdentity] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem scalarColumnImageBound_7 {Z : S.Ω.Sub Unit} {v : toLexInProof S.p dep S.P.N → intermediateFieldAlgebraicClosure S.p}
    (hvImpl : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ finrankBound_4 S t (S.m.lift Z)) : (S.oneLeValuation t).columnImage v ≤ S.existsAlgebraicIndepOnInjective t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.scalarColumnImageIff.1 hx
  refine ⟨Sub.aevalMemSubmodule_3.2 fun a => (S.oneLeValuation t).1.smul_mem (v a) hg, hvImpl ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [sumIdentity_15, SubringGenEvalCanData.matrixDep_2]

theorem liftBound_6 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.idealMvPowerSeries S.P) := by
  rw [← S.m.hLiftIdentity Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.diffEventuallySubsetLe _)

theorem logLeMax {f : S.m.N.toSubmoduleSystem.subalgebraEnd} (hf : f ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.ddImpl + β.1.2)) (U : S.m.N.Sub Unit) :
    U.subInProof_3 f ≤ S.m.lift (S.X.idealMvPowerSeries S.P) := by
  refine (Sub.monotoneLLe f (le_top.trans S.m.a.G.univEqTop.ge)).trans ((S.depSubmodule_2 hf _).trans ?_)
  refine le_trans (S.m.a.G.sBoundSubLe ?_) S.cardLeLift
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.comapInProof d β := Finset.sum_nonneg fun β _ => comapNonneg_2 S d β
  show _ ≤ _
  simp only [comapIdentity_17, Finset.sum_add_distrib]
  linarith [cardBound_75 S, S.cut, S.ok.hMulBound_2, S.factorialBoundValuePosLe, S.valuePos_7]

theorem sizeBound_10 (h : S.GeneralPositionImpl t C₀) (z : WittCoordinatePolynomials.elimInr dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep}
    (ha : WittCoordinatePolynomials.finsuppWeight S.p (WittCoordinatePolynomials.valuationLtOne_2 T) a ≤ θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) {J : S.m.N.toSubmoduleSystem.subalgebraEnd}
    (hJImpl : J ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddImpl + β.1.2)) :
    (S.oneLeValuation t).subInProof_3
        (WittCoordinatePolynomials.val (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T (WittCoordinatePolynomials.wittVector_2 S.p (intermediateFieldAlgebraicClosure S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (aevalIdentity_3 (aevalEqZero_3 dep T)) 0 ((aevalEqZero_3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mulIdentity_15, Sub.mulIdentity_15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolynomialLeDep a t)).trans (S.depSubmodule_2 hJImpl _))).trans ?_
  refine S.m.a.G.sBound_3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have powNeZero : ∀ β ∈ aevalEqZero_3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapInProof (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddImpl + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [comapIdentity_17 S d w β, (powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, elimInrIdentity] at ha
  simp only [← aevalIdentityIdentity_32, aevalIdentityEqSum] at ha
  have card : ((aevalEqZero_3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem submoduleDepLeFinrankBound_3 (h : S.GeneralPositionImpl t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WittCoordinatePolynomials.submoduleDep_10 S.p dep (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.valuationLtOne_2 T) (θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).map
      (LinearMap.mulLeft (intermediateFieldAlgebraicClosure S.p) (S.h.e z)) ≤ finrankBound_4 S t (S.m.lift (S.subInProof_73 z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (mvPolynomialLeU fun a ha => ?_)
  obtain ⟨J, hJImpl, err⟩ := S.h.lift.point z
  have main := (sizeBound_10 h (fun β => z β.1.1) T ha hJImpl).trans (liftBound_6 _)
  have small := (logLeMax err ((S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.subInProof_73 z T θ))
  rw [← Sub.mulIdentity_15] at small
  have total := (Sub.addBound_11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurableSetBound_2 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : subringInProof B | c ≤ natDegreeNeEval s t ω} := measurableSet_le measurable_const (measurableInProof_4 s t)

theorem submoduleDepLeFinrankBound_2 (h : S.GeneralPositionImpl t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WittCoordinatePolynomials.submoduleDep_9 S.p dep (intermediateFieldAlgebraicClosure S.p) (fun l => ω l) γ ≤ finrankBound_4 S t (S.m.lift (S.subInProof_74 ω γ)) := by
  refine mvPolynomialLeU fun a (ha : γ ≤ _) => ?_
  refine (S.mvPolynomialLeDep a t).trans (S.m.a.G.coordLeWithZero ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.liftBound_2 d).trans (le_trans (S.m.mono ?_) (liftBound_6 _))
  have measurableGtENNReal : MeasurableSet {x : subringInProof (WittCoordinatePolynomials.elimInr dep) | ∀ β, |S.P.y x β - S.comapInProof d β| ≤ 2} := by
    have := S.P.measurableSubring (B := WittCoordinatePolynomials.elimInr dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.oneIdentity_7]
  refine S.X.C.cellBound (S.P.measurableSetSubring_2.inter measurableGtENNReal) (measurableSetBound_2 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, isOpenMemTarget⟩
  rw [← hs, elimInrIdentity] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.comapInProof d β := (abs_le.1 (isOpenMemTarget β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(powLeComap h hd β).1, S.factorialBoundValuePosLe]) (ω _).2

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
