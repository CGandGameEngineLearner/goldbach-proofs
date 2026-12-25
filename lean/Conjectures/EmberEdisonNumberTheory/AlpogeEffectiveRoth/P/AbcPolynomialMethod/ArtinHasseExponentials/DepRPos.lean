module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.GeneralPosition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.MvPolynomialEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.LiftIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.FinsuppWeightIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem depSurj {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A] {T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (WittCoordinatePolynomials.elimInrDep dep) →₀ A} {D : ℕ}
    (h : WittCoordinatePolynomials.SubmoduleFinrankBoundCondition p (intermediateFieldAlgebraicClosure p) T) (hCutEqMin : ∀ I (β : WittCoordinatePolynomials.elimInr dep), p ^ (D + β.1.2 + 1) ≤ WittCoordinatePolynomials.mapDomainEqDegree p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (PrimeDepDepData p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WittCoordinatePolynomials.liftIdentity_5 p dep (intermediateFieldAlgebraicClosure p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h hCutEqMin
  obtain ⟨μ, hμ⟩ := RestrictSupportUnivSpanRightTheory.existsMvPolynomial_2 (K := intermediateFieldAlgebraicClosure p) ν fun β β' => RestrictSupportUnivSpanRightTheory.commuteInProof_9 h (hν.integralIdentityMem β) (hν.integralIdentityMem β')
  obtain ⟨b, hb⟩ := RestrictSupportUnivSpanRightTheory.submoduleEqLinearMap (π N) {a | WittCoordinatePolynomials.finsuppWeight p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem distLeAdd.aevalEqRange {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}
    {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {P : IdealIndRenameBindData} {D : ℕ} (m : distLeAdd X P D) (h : P.R + P.Δ + 3 ≤ p) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WittCoordinatePolynomials.mapDomainEqDegree p I β) : m.a.T I = 0 := by
  refine RestrictSupportUnivSpanRightTheory.fEqZero_5 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + WittCoordinatePolynomials.mapDomainEqDegree p I) = 0 := by
    by_contra hNeInProof
    have top := m.top _ hNeInProof β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + WittCoordinatePolynomials.mapDomainEqDegree p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [comapInProof, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.hMulEqAdd_2, zero, zero_mul]

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep)
abbrev comapInProof (d : WittCoordinatePolynomials.elimInr dep → ℕ) (β : WittCoordinatePolynomials.elimInr dep) : ℝ := WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β

private theorem cardDepLe : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe]
private theorem valuePos_163 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.factorialBound]) S.ok.ε_pos.le
private theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem valuePos_7 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.variableChangeEq, S.valuePos_163]) S.ok.ε_pos.le
theorem factorialBoundValuePosLe : 8 ≤ S.P.Δ := by nlinarith [S.ok.factorialBound, S.cardDepLe, S.valuePos_163]
theorem cutValuePosLe : S.P.N ≤ S.p := by linarith [S.ok.hMulBound_2, S.cut, S.valuePos_163, S.valuePos_7]
theorem valuePos_41 : 0 < S.elimInrDep_6 := Finset.prod_pos fun _ _ => pow_pos S.castPosOutLt _

theorem diffEventuallySubsetLe : S.X.submoduleMatrix_5 S.P ≤ S.X.idealMvPowerSeries S.P := by
  refine S.X.C.cellBound (S.P.measurableSetSubring.diff S.P.measurableSetSubring_2) S.P.measurableSetSubring_3
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.hMulBound_2, S.valuePos_7]
theorem interSubsetLeftEventuallyLELe : S.X.idealMvPowerSeries S.P ≤ S.X.M S.P := by
  have hsubset : S.P.subringInProof_50 (B := WittCoordinatePolynomials.elimInr dep) ⊆
      S.P.subringInProof_28 := Set.inter_subset_left
  exact S.X.C.cellBound S.P.measurableSetSubring_3 S.P.measurableSetSubring
    (LE.le.eventuallySubset hsubset)
private theorem depIdentity_61 : S.P.subringInProof_28 \ S.P.subringInProof_50 = S.P.subringInProof_55 (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) := by
  ext ω
  simp only [IdealIndRenameBindData.subringInProof_50, IdealIndRenameBindData.subringInProof_28, IdealIndRenameBindData.subringInProof_55, IdealIndRenameBindData.subringInProof_49, coeffCondition, CoeffEvalCondition, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have hO' := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => hO' (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => hO' (.inr h)⟩
  · rintro ⟨hvImpl, hx, hN⟩
    refine ⟨fun β => ⟨(hvImpl β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (hvImpl β).2.not_ge h
    · exact hN.not_ge h
theorem analyticAtEqDep : S.X.analyticAtInProof S.P = (existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)) := by
  rw [← S.depIdentity_61, measureReal_sdiff (s₂ := S.P.subringInProof_50) Set.inter_subset_left S.P.measurableSetSubring_3, MatrixMvPolynomialMatrixZeroLocus.analyticAtInProof, RealValuedLattice.rel,
    inf_eq_right.2 S.interSubsetLeftEventuallyLELe, MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, S.X.C.hCellEqReal _ S.P.measurableSetSubring,
    S.X.C.hCellEqReal _ S.P.measurableSetSubring_3, S.X.law]
theorem analyticAtLeCard : |S.X.analyticAtInProof S.P - S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)| ≤
    10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε * (S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)) := by
  rw [S.analyticAtEqDep]
  refine S.ok.hMulBound_9 _ (measurableSetInProof_3 _ _ _) fun x hx β => ⟨(singleLeSumMemUnivMem _ _ _ x hx β).1, ?_⟩
  linarith [(singleLeSumMemUnivMem _ _ _ x hx β).2, S.valuePos_7]
private theorem volumeLeAnalyticAt_3 : S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ 2 * S.X.analyticAtInProof S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have hvImpl := (mul_pos S.ok.r_pos (volumePos (B := WittCoordinatePolynomials.elimInr dep) S.valuePos_7)).le
  have hε : 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε hvImpl]
theorem analyticAtPos : 0 < S.X.analyticAtInProof S.P := by
  linarith [S.volumeLeAnalyticAt_3, mul_pos S.ok.r_pos (volumePos (B := WittCoordinatePolynomials.elimInr dep) S.valuePos_7)]
theorem cardLeAnalyticAt_2 : S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ 2 * S.X.analyticAtInProof S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (cardLeVolume S.valuePos_7)) S.ok.r_pos.le).trans S.volumeLeAnalyticAt_3
  rcases Nat.eq_zero_or_pos (Fintype.card (WittCoordinatePolynomials.elimInr dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.valuePos_163.le ?_ _
    have hε : S.P.ε * Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.variableChangeEq]
    nlinarith [S.valuePos_7]

theorem toCMemIntegralBound {t d : WittCoordinatePolynomials.elimInr dep → ℕ} : d ∈ S.integralBound t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.comapInProof d β ∧ S.comapInProof d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.ddImpl := pow_pos S.castPosOutLt _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.castPosOutLt _
  have e : S.comapInProof d β = d β / S.p ^ S.ddImpl / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem integralBoundIff_8 {t d : WittCoordinatePolynomials.elimInr dep → ℕ} (s : WittCoordinatePolynomials.elimInr dep → ℕ) : d + S.p ^ S.ddImpl • s ∈ S.integralBound (t + s) ↔ d ∈ S.integralBound t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem tIdentity_25 {t t' d : WittCoordinatePolynomials.elimInr dep → ℕ} (h : d ∈ S.integralBound t) (h' : d ∈ S.integralBound t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem cardLeLift : S.m.a.G.intermediateFieldGt {d | S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapInProof d β} ≤
    S.m.lift (S.X.idealMvPowerSeries S.P) := by
  refine S.m.a.G.coordLeWithZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  have measurableGtENNReal : MeasurableSet {ω : subringInProof (WittCoordinatePolynomials.elimInr dep) | ∀ β, |S.P.y ω β - S.comapInProof d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurableSubring).sub_const _).abs) measurable_const
  refine S.X.C.cellBound (S.P.measurableSetSubring_2.inter measurableGtENNReal) S.P.measurableSetSubring_3 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨hvImpl, hx⟩, hy⟩
  refine ⟨fun β => ⟨(hvImpl β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.comapInProof d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (hvImpl β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.comapInProof d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem liftLeCard_2 : S.m.lift (S.X.idealMvPowerSeries S.P) ≤ S.m.a.G.intermediateFieldGt {d | S.P.N - 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ ∑ β, S.comapInProof d β} := by
  refine (S.m.liftLeComap _ S.P.measurableSetSubring_3).trans (S.m.a.G.sBoundSubLe ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, hvImpl, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (hvImpl β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.comapInProof d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (hvImpl β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.comapInProof d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem MatrixAlgCondition.mul {s s' : WittCoordinatePolynomials.elimInr dep → ℕ} {f g} (h : S.MatrixAlgCondition s f) (h' : S.MatrixAlgCondition s' g) : S.MatrixAlgCondition (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem MatrixAlgCondition.oneLeValuation {s : WittCoordinatePolynomials.elimInr dep → ℕ} {f} (h : S.MatrixAlgCondition s f) (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    (S.oneLeValuation t).subInProof_3 f ≤ S.oneLeValuation (t + s) :=
  RestrictSupportUnivSpanRightTheory.hneSupportLe _ h fun _ hd => (S.integralBoundIff_8 s).2 hd
theorem submoduleSpanInduction_10 {s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} {f} (h : f ∈ WittCoordinatePolynomials.submoduleInProof_196 S.p (intermediateFieldAlgebraicClosure S.p) S.ddImpl S.m.a.T s) : S.MatrixAlgCondition s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show WittCoordinatePolynomials.mapDomainEqDegree S.p I = S.p ^ S.ddImpl • (s : WittCoordinatePolynomials.elimInr dep → ℕ) from funext hI]
    exact S.m.a.hMulEqAdd_2 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem matrixInProof_225 : S.MatrixAlgCondition 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem MatrixAlgCondition.pow {s : WittCoordinatePolynomials.elimInr dep → ℕ} {f} (h : S.MatrixAlgCondition s f) (n : ℕ) : S.MatrixAlgCondition (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact matrixInProof_225
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem MatrixAlgCondition.integralBoundEqZero {s a : WittCoordinatePolynomials.elimInr dep → ℕ} {f} (h : S.MatrixAlgCondition s f) (hNeInProof : s ≠ a) (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)) * f * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) = 0 :=
  RestrictSupportUnivSpanRightTheory.mulEqZero_13 _ h fun _ hd hd' =>
    hNeInProof (add_left_cancel (S.tIdentity_25 ((S.integralBoundIff_8 s).2 hd) hd'))
variable (S)
theorem mvPolynomialMonomial_2 (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) : S.MatrixAlgCondition a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ matrixInProof_225
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((submoduleSpanInduction_10 (S.h.lift.integralIdentityMem β)).pow n)
theorem depSubmodule_2 {Q : (WittCoordinatePolynomials.elimInr dep → ℕ) → Prop} {f} (h : f ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T Q)
    (H : Set (WittCoordinatePolynomials.elimInr dep → ℕ)) :
    (S.m.a.G.intermediateFieldGt H).subInProof_3 f ≤ S.m.a.G.intermediateFieldGt {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := RestrictSupportUnivSpanRightTheory.submoduleSubalgebraEnd _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact RestrictSupportUnivSpanRightTheory.hneSupportLe _ (S.m.a.hMulEqAdd_2 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) {U : Submodule (intermediateFieldAlgebraicClosure S.p) S.m.N.toSubmoduleSystem.subalgebraEnd}
    (hU : ∀ s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep, (∀ ω, WittCoordinatePolynomials.finsuppWeight S.p ω s = WittCoordinatePolynomials.finsuppWeight S.p ω a) → WittCoordinatePolynomials.affineHeightImpl S.p a < WittCoordinatePolynomials.affineHeightImpl S.p s →
      ∀ f, S.MatrixAlgCondition s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← RestrictSupportUnivSpanRightTheory.monomialEqUniv] at h
  refine (iSup₂_le fun s hs f hf => hU s (RestrictSupportUnivSpanRightTheory.finsuppWeightIdentity hs.1) hs.2 f (submoduleSpanInduction_10 hf) : _ ≤ U) h

theorem mvPolynomialLeDep (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) : (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.intermediateFieldGt {d | ∃ s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep, (∀ ω, WittCoordinatePolynomials.finsuppWeight S.p ω s = WittCoordinatePolynomials.finsuppWeight S.p ω a) ∧ d ∈ S.integralBound (t + s)} := by
  have one : ∀ s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep, (∀ ω, WittCoordinatePolynomials.finsuppWeight S.p ω s = WittCoordinatePolynomials.finsuppWeight S.p ω a) → ∀ f, S.MatrixAlgCondition s f → f ∈ RestrictSupportUnivSpanRightTheory.submoduleSubalgebraEnd (S.oneLeValuation t)
      (S.m.a.G.intermediateFieldGt {d | ∃ s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep, (∀ ω, WittCoordinatePolynomials.finsuppWeight S.p ω s = WittCoordinatePolynomials.finsuppWeight S.p ω a) ∧ d ∈ S.integralBound (t + s)}) :=
    fun s hs f hf => (hf.oneLeValuation t).trans (S.m.a.G.sBoundSubLe fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.mvPolynomialMonomial_2 a))).1 (S.lead a fun s hs _ => one s hs)
theorem integralBoundEqMvPolynomial (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) := by
  have h := S.lead a (U := RestrictSupportUnivSpanRightTheory.submoduleInProof_89 (S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a))) (S.m.a.G.degreeOfEqMinpoly (S.integralBound t)))
    fun s _ hs f hf => hf.integralBoundEqZero (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [RestrictSupportUnivSpanRightTheory.submoduleIffMul_2, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (RestrictSupportUnivSpanRightTheory.mulIdentity_224 _ (S.mvPolynomialMonomial_2 a) fun _ hd => (S.integralBoundIff_8 a).2 hd)
theorem integralBoundEqZero_3 {a a' : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} (hNeInProof : a' ≠ a) (h : WittCoordinatePolynomials.affineHeightImpl S.p a ≤ WittCoordinatePolynomials.affineHeightImpl S.p a') (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) = 0 := by
  have one : ∀ s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep, s ≠ a → ∀ f, S.MatrixAlgCondition s f →
      f ∈ RestrictSupportUnivSpanRightTheory.submoduleInProof_89 (S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a))) (S.m.a.G.degreeOfEqMinpoly (S.integralBound t)) :=
    fun s hs f hf => hf.integralBoundEqZero (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' hNeInProof _ (S.mvPolynomialMonomial_2 a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.submoduleInProof_35
private theorem idealEqRingHom : S.cardEqLinearMap = Sub.subInProof_18 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem subBound_14 {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    Sub.subInProof_18 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.cardEqLinearMap := by
  have e : (MvPolynomial.monomial S.top 1 : WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.idealEqRingHom, e, map_mul, ← (Sub.galoisConnectionSub _).le_iff_le, Sub.mulIdentity_15,
    le_bot_iff.1 ((Sub.galoisConnectionSub _).l_u_le ⊥), Sub.subEqBot_5]
theorem subInProof_79 : S.m.a.G.IsLocalRingIdealCondition S.cardEqLinearMap := S.idealEqRingHom ▸ S.m.a.G.subInProof_79 (S.mvPolynomialMonomial_2 S.top)
end SubringGenEvalCanData

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
