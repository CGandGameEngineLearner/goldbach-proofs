import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.DepEx
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.AMemIntermediateField
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.GeneralPosition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

open scoped NNReal
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (CardSubMembershipCondition submoduleZMod_57 submoduleZMod_56 fIff natDegreeNeEval morGt subringInProof aevalIdentity_3 aevalEqZero_3 IdealIndRenameBindData MatrixMvPolynomialMatrixZeroLocus measurableMorGt)

namespace AtomsMeasurableSetBiInterTheory

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L) {F : B → Set Ω}

theorem cellEqInf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.hCellEqTop
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert,
      C.hCellIdentity _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih, Finset.inf_insert]

theorem cellEqSup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellEqBot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert,
      C.hCellIdentity_2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih, Finset.sup_insert]

variable [Fintype B]

theorem cellIff_5 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqInf C hF]
  simp

theorem cellIff_4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqSup C hF]
  simp
end Finite

section SubgroupCoreConditionCondition
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : subringInProof B)

theorem singleIdentity_37 : natDegreeNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  simp [natDegreeNeEval, morGt, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem singleIdentity_35 : natDegreeNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [natDegreeNeEval, Pi.single_apply, apply_ite NNReal.toReal]

theorem measurableSetBound_3 (a : ℝ) : MeasurableSet {ω : subringInProof B | a ≤ morGt ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurableMorGt)

theorem measurableSetBound_4 : MeasurableSet {ω : subringInProof B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end SubgroupCoreConditionCondition

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem depIdentity_3 (T : Finset ι) : subgroupEquivEval dep T = (aevalEqZero_3 dep T).card := by
  unfold subgroupEquivEval aevalEqZero_3 FamElimInrDepNilData.submatrixIdentity
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem sLeDep {L : Type} [Lattice L] (s : UltrafilterTendstoAtTopRepData) {V : Type} [Zero V] (f : DepTightData dep V → L)
    (hB : Nonempty (FamElimInrDepNilData dep)) (S : L) :
    S ≤ (UltrafilterTendstoAtTopRepData.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (UltrafilterTendstoAtTopRepData.depInProof_7 dep s β).eval f := by
  have hmem : ∀ β : FamElimInrDepNilData dep, β ∈ (Finset.univ : Finset (FamElimInrDepNilData dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold UltrafilterTendstoAtTopRepData.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [submoduleInProof_6.submoduleIffEval_2]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem depIdentity_6 (y : ι → ZMod (p ^ n)) (E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) :
    finrankIdentity dep y E = submoduleZMod_57 (fun β : FamElimInrDepNilData dep => ((y β.1.1).val : ℤ)) E := by
  funext ⟨β, b⟩
  cases b
  · change E (β, false) + y β.1.1 • E (β, true) =
      E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem finsuppEqSum (s t : FamElimInrDepNilData dep → ℝ≥0) : wt dep (n := n) s t = submoduleZMod_56 n (fIff dep) s t := rfl

variable {E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff dep) E) (σ : ℝ)

include d in
theorem mulIdentity_166 (x : DepTightData dep (ι → ZMod (p ^ n))) : prodGt_2 ζ E σ x =
    d.aMemIntermediateField.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold prodGt_2
  rw [depIdentity_6, finsuppEqSum]
  rfl

theorem cellIdentity_3 (s t : FamElimInrDepNilData dep → ℝ≥0) (c : ℝ) :
    prodGt_2 ζ E σ ⟨0, s, t, c⟩ = d.aMemIntermediateField.C.cell {ω | c * σ ≤ natDegreeNeEval s t ω} := by
  rw [mulIdentity_166 d, ← d.aMemIntermediateField.oneIdentity_7]
  congr 1
  funext β
  simp

theorem integralIdentityEqCell (β : FamElimInrDepNilData dep) (α : ℝ) :
    prodGt_2 ζ E σ (UltrafilterTendstoAtTopRepData.integralIdentity dep β α) = d.aMemIntermediateField.C.cell {ω | α * σ ≤ morGt ω β} := by
  simp only [UltrafilterTendstoAtTopRepData.integralIdentity, cellIdentity_3 d, singleIdentity_37]

theorem singleEqCell (β : FamElimInrDepNilData dep) :
    prodGt_2 ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.aMemIntermediateField.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [cellIdentity_3 d, singleIdentity_35, zero_mul]

variable {σ} {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData} (hB : Nonempty (FamElimInrDepNilData dep)) (hA : P.A = s.A * σ)
  (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem depInProof_25 : (UltrafilterTendstoAtTopRepData.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cellIff_5 d.aMemIntermediateField.C (S := S)
    fun β => (measurableSetBound_3 (B := FamElimInrDepNilData dep) β P.A).inter (measurableSetBound_4 β)
  simp only [d.aMemIntermediateField.C.hCellIdentity _ _ (measurableSetBound_3 _ _) (measurableSetBound_4 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [sLeDep s _ hB]
  simp only [UltrafilterTendstoAtTopRepData.depInProof_7, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, le_inf_iff, integralIdentityEqCell d, singleEqCell d, hA]

include hB hA hN hΔ
theorem depInProof_24 : (UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → ZMod (p ^ n))).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.idealMvPowerSeries P := by
  have hMeasurableSetEqBy : MeasurableSet {ω : subringInProof (FamElimInrDepNilData dep) | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSetBound_3 β _
  have hMeasurableSetIdentity_3 : MeasurableSet {ω : subringInProof (FamElimInrDepNilData dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : prodGt_2 ζ E σ (UltrafilterTendstoAtTopRepData.aevalEqRange dep s 1 1) = d.aMemIntermediateField.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [UltrafilterTendstoAtTopRepData.aevalEqRange, cellIdentity_3 d, one_mul, hN]
    congr 1
    ext ω
    simp [natDegreeNeEval]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.evalIdentity_20, depInProof_25 d hB hA, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, IdealIndRenameBindData.subringInProof_50,
    d.aMemIntermediateField.C.hCellIdentity _ _ P.measurableSetSubring (hMeasurableSetEqBy.union hMeasurableSetIdentity_3),
    d.aMemIntermediateField.C.hCellIdentity_2 _ _ hMeasurableSetEqBy hMeasurableSetIdentity_3]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right'
    (cellIff_4 d.aMemIntermediateField.C fun β => measurableSetBound_3 (B := FamElimInrDepNilData dep) β (P.A + P.Δ)).symm)
  simp only [submoduleInProof_6.submoduleIffEval, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
    forall_const, submoduleInProof_6.atomIdentity, integralIdentityEqCell d, cut, scale]

theorem depIdentity_7 (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (UltrafilterTendstoAtTopRepData.S dep s (.t z T θ)).eval (prodGt_2 ζ E σ) =
      d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y (fun β => ((z β.1.1).val : ℤ)) (aevalIdentity_3 (aevalEqZero_3 dep T)) 0
        ((aevalEqZero_3 dep T).card * P.A - θ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P := by
  have weight :
      (fun β : FamElimInrDepNilData dep => if FamElimInrDepNilData.submatrixIdentity β ∈ T then (1 : ℝ≥0) else 0) = aevalIdentity_3 (aevalEqZero_3 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [aevalIdentity_3, aevalEqZero_3, FamElimInrDepNilData.submatrixIdentity, h]
  have scale : (subgroupEquivEval dep T * s.A - θ * s.N) * σ = (aevalEqZero_3 dep T).card * P.A - θ * P.N := by
    rw [depIdentity_3, hA, hN]; ring
  simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, depInProof_25 d hB hA,
    depInProof_24 d hB hA hN hΔ, mulIdentity_166 d, UltrafilterTendstoAtTopRepData.isOpenMemTarget, weight, scale]

theorem valAlgebraMap (ω : ι → ℝ≥0) (γ : ℝ) :
    (UltrafilterTendstoAtTopRepData.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (prodGt_2 ζ E σ) =
      d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P := by
  simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, depInProof_25 d hB hA,
    depInProof_24 d hB hA hN hΔ, UltrafilterTendstoAtTopRepData.aevalEqRange, cellIdentity_3 d, d.aMemIntermediateField.oneIdentity_7, FamElimInrDepNilData.submatrixIdentity, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem zModZMOD {m : ℕ} (hm : m ≤ n) (y : ℤ) :
    ((y : ZMod (p ^ n)).val : ℤ) ≡ y [ZMOD (p : ℤ) ^ m] := by
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem depIdentity_15 (hDepPos_3 : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    PrimePowerModules.WittCoordinatePolynomials.submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
        (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) w θ =
      PrimePowerModules.WittCoordinatePolynomials.submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
        (PrimePowerModules.WittCoordinatePolynomials.wittVector_2 p (ResidueGeometry.PrimeFieldClosure p)
          fun l => ((y l : ZMod (p ^ n)).val : ℤ)) w θ :=
  PrimePowerModules.WittCoordinatePolynomials.depIdentity_11 fun l _ =>
    PrimePowerModules.WittCoordinatePolynomials.wittVectorIdentity_5 (zModZMOD (hDepPos_3 l) _).symm

variable (p dep) {V : Type} (N : ℝ)

end Mirror

end AtomsMeasurableSetBiInterTheory

theorem depDepIdentity : DepPrimeNeZeroDepData :=
  ⟨fun d => AtomsMeasurableSetBiInterTheory.depInProof_25 d, fun d => AtomsMeasurableSetBiInterTheory.depInProof_24 d, fun d => AtomsMeasurableSetBiInterTheory.depIdentity_7 d,
    fun d => AtomsMeasurableSetBiInterTheory.valAlgebraMap d, AtomsMeasurableSetBiInterTheory.depIdentity_15⟩

end Arithmetic.G
