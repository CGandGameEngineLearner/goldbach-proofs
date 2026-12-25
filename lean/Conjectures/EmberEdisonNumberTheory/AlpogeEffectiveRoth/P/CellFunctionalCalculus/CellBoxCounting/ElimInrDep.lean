module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellBoxCounting.Kernel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellBoxCounting.FramePre
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RPosPiUnivIccTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section Cube
variable {B : Type} [Fintype B]
def expIdentity (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y

omit [Fintype B] in
theorem subIff_14 {x y : ℝ} {v : B → ℝ} : v ∈ expIdentity B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [expIdentity, Set.mem_univ_pi, Set.mem_Icc]

theorem measurableSetExpIdentity (x y : ℝ) : MeasurableSet (expIdentity B x y) := .univ_pi fun _ => measurableSet_Icc

theorem volumeEqCard_2 {x y : ℝ} (h : x ≤ y) : volume.real (expIdentity B x y) = (y - x) ^ Fintype.card B := by
  rw [expIdentity, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep)

abbrev cellInProof (β : WittCoordinatePolynomials.elimInr dep) : ℝ := (S.p : ℝ) ^ β.1.2

theorem oneBound_81 (β : WittCoordinatePolynomials.elimInr dep) : 1 ≤ cellInProof S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem cardLeOne : 100 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.cardDepLe]

theorem cardNonneg : 0 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le

theorem cardDepLe : S.P.ε ≤ 1 / 100 := by linarith [cardLeOne S, cardNonneg S]

theorem mulBoundInProof_65 : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (cardDepLe S) S.valuePos_7.le
  linarith [S.ok.variableChangeEq]

theorem comapBound_5 {t d : WittCoordinatePolynomials.elimInr dep → ℕ} (h : d ∈ S.integralBound t) (β : WittCoordinatePolynomials.elimInr dep) :
    t β / cellInProof S β ≤ S.comapInProof d β ∧ S.comapInProof d β < t β / cellInProof S β + 1 := by
  obtain ⟨low, high⟩ := S.toCMemIntegralBound.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (oneBound_81 S β))).2 (oneBound_81 S β))

def elimInrDep_7 (a : ℝ) : Set (WittCoordinatePolynomials.elimInr dep → ℕ) := ⋃ t ∈ framePre (cellInProof S) a S.P.Δ, S.integralBound t

variable {S} {a : ℝ}

theorem powIff_35 {d : WittCoordinatePolynomials.elimInr dep → ℕ} : d ∈ elimInrDep_7 S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.ddImpl = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [elimInrDep_7, Set.mem_iUnion, framePreIffMul (oneBound_81 S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩

theorem aLeComap {d : WittCoordinatePolynomials.elimInr dep → ℕ} (h : d ∈ elimInrDep_7 S a) (β : WittCoordinatePolynomials.elimInr dep) :
    a ≤ S.comapInProof d β ∧ S.comapInProof d β < a + S.P.Δ + 1 := by
  simp only [elimInrDep_7, Set.mem_iUnion, framePreIffMul (oneBound_81 S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have isOpenMemTarget := comapBound_5 S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]

theorem dMembership {d : WittCoordinatePolynomials.elimInr dep → ℕ} (h : ∀ β, a + 1 ≤ S.comapInProof d β ∧ S.comapInProof d β < a + S.P.Δ) :
    d ∈ elimInrDep_7 S a := by
  have own : d ∈ S.integralBound fun β => d β / S.p ^ S.ddImpl := fun _ => rfl
  refine powIff_35.2 fun β => ⟨_, rfl, ?_⟩
  have isOpenMemTarget := comapBound_5 S own β
  constructor <;> linarith [(h β).1, (h β).2]

theorem framePreIdentity_4 {Z : S.m.N.Sub Unit} (h : S.m.a.G.IsLocalRingIdealCondition Z) :
    rank (Z ⊓ S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) = ∑ t ∈ framePre (cellInProof S) a S.P.Δ, rank (Z ⊓ S.oneLeValuation t) :=
  h.sumIdentity_93 _ _ fun _ _ _ _ hNeInProof => Set.disjoint_left.2 fun _ hd hd' =>
    hNeInProof (funext fun β => (hd β).symm.trans (hd' β))

theorem cellEqFIff {E : Set (subringInProof (WittCoordinatePolynomials.elimInr dep))} (hE : MeasurableSet E) :
    rank (S.X.C.cell E) = (existsCastSubmatrix (fIff dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.hCellEqReal E hE, subCardEq]

theorem liftBound_13 : S.m.a.G.intermediateFieldGt (elimInrDep_7 S a) ≤
    S.m.lift (S.X.C.cell (S.P.subringInProof_124 (expIdentity _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.coordLeWithZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  refine S.X.C.cellBound (S.P.measurableSetSubring_2.inter ?_) (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, subIff_14.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.measurableSubring).sub_const _).abs measurable_const
  · have isOpenMemTarget := abs_le.1 (hω.2 β)
    have hDep_3 := aLeComap hd β
    constructor <;> linarith

theorem liftBound_11 : S.m.lift (S.X.C.cell (S.P.subringInProof_124 (expIdentity _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.intermediateFieldGt (elimInrDep_7 S a) := by
  refine (S.m.liftLeComap _ (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _))).trans (S.m.a.G.sBoundSubLe ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine dMembership fun β => ?_
  have isOpenMemTarget := abs_le.1 (hd β)
  have hSubIffIdentity_2 := subIff_14.1 hω.1.2 β
  constructor <;> linarith

theorem subringInclusion_3 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.subringInProof_124 (expIdentity (WittCoordinatePolynomials.elimInr dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.subringPadicAlgCl := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have hSubIffIdentity_2 := subIff_14.1 hω.2 β
  simp only [IdealIndRenameBindData.y, morGt] at level hSubIffIdentity_2
  constructor <;> linarith [S.factorialBoundValuePosLe, S.ok.hMulBound_2, S.valuePos_7]

theorem depLeLift {E : Set (subringInProof (WittCoordinatePolynomials.elimInr dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.subringPadicAlgCl) :
    (existsCastSubmatrix (fIff dep) S.κ).real E ≤ rank (S.m.lift (S.X.C.cell E)) := by
  have matrixIdentityMass : E ∩ S.P.subringInProof_28 = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have hAlgebraicClosureIdentity_3 : E ∩ (S.P.subringInProof_28 \ S.P.subringPadicAlgCl) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.hLiftBound (S.X.C.cell E)
  rwa [MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.submoduleMatrix_5, ← S.X.C.hCellIdentity _ _ hE S.P.measurableSetSubring,
    ← S.X.C.hCellIdentity _ _ hE (S.P.measurableSetSubring.diff S.P.measurableSetSubring_2), matrixIdentityMass, hAlgebraicClosureIdentity_3, S.X.C.cellEqBot, FiniteMassSubmoduleSystem.rank_bot,
    sub_zero, cellEqFIff hE] at this

theorem liftLeDep {E : Set (subringInProof (WittCoordinatePolynomials.elimInr dep))} (hE : MeasurableSet E) : rank (S.m.lift (S.X.C.cell E)) ≤
    (existsCastSubmatrix (fIff dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  have h₁ := S.m.logLePow (S.X.C.cell E)
  have h₂ : rank (S.X.C.cell E ⊓ S.X.M S.P) ≤ rank (S.X.C.cell E) := powLePowLeftSuccLeSuccLe inf_le_left
  linarith [valueNonneg_5 (S.X.C.cell E ⊓ S.X.submoduleMatrix_5 S.P), cellEqFIff (S := S) hE]

theorem cardBound_60 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : rank (S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) ≤
    (1 + (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expIdentity _ (a - 2) (a + S.P.Δ + 3)) (measurableSetExpIdentity _ _) fun x hx β => by
    constructor <;> linarith [(subIff_14.1 hx β).1, (subIff_14.1 hx β).2, mulBoundInProof_65 S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ _ :=
    powBoundInProof_126 (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.factorialBound]) (by linarith)
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (powLePowLeftSuccLeSuccLe (liftBound_13 (a := a))).trans (liftLeDep (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) * (1 + 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

theorem cardBound_67 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) ≤
      rank (S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expIdentity _ (a + 3) (a + S.P.Δ - 3)) (measurableSetExpIdentity _ _) fun x hx β => by
    constructor <;> linarith [(subIff_14.1 hx β).1, (subIff_14.1 hx β).2, mulBoundInProof_65 S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) :=
    powBoundInProof_143 (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.factorialBound])
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (depLeLift (S.P.measurableSetSubring_5 (measurableSetExpIdentity _ _)) (subringInclusion_3 ha ha')).trans
    (powLePowLeftSuccLeSuccLe liftBound_11)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) * (1 - Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RPosPiUnivIccTheory
