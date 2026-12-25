module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.AMemIntermediateField
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.GeneralPosition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.IhAtom

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}

private def elimInr_62 (n : ℕ) : FamElimInrDepNilData n → PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)
  | none => PrimePowerModules.WittCoordinatePolynomials.elimInr_5 n
  | some q => PrimePowerModules.WittCoordinatePolynomials.elimInr_10 q

private theorem elimInrEqSubmatrixIdentity (β : FamElimInrDepNilData n) : (elimInr_62 n β).1 = (β.submatrixIdentity, β.matrixDep) := by cases β <;> rfl

private theorem bijectiveElimInr (n : ℕ) : Function.Bijective (elimInr_62 n) := by
  constructor
  · intro β β' h
    have h' : (β.submatrixIdentity, β.matrixDep) = (β'.submatrixIdentity, β'.matrixDep) := by rw [← elimInrEqSubmatrixIdentity, ← elimInrEqSubmatrixIdentity, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [PrimePowerModules.WittCoordinatePolynomials.depInProof_17] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [PrimePowerModules.WittCoordinatePolynomials.depInProof_17, hl] using hj⟩), rfl⟩

theorem isLeftIff (n : ℕ) : ∃ e : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) ≃ FamElimInrDepNilData n, ∀ β, (e β).submatrixIdentity = β.1.1 ∧ (e β).matrixDep = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijectiveElimInr n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bijectiveElimInr n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, elimInrEqSubmatrixIdentity]
  exact ⟨rfl, rfl⟩
def comapAlgebraMap_2 (n : ℕ) : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) ≃ FamElimInrDepNilData n := (isLeftIff n).choose
theorem eqvInProof_18 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) : (comapAlgebraMap_2 n β).submatrixIdentity = β.1.1 := ((isLeftIff n).choose_spec β).1
theorem matrixDepIdentity_5 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) : (comapAlgebraMap_2 n β).matrixDep = β.1.2 := ((isLeftIff n).choose_spec β).2
def elimInrSubmodule (E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)) : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) × Bool → MixedSampleSpace → ZMod (p ^ n) :=
  fun q => E (comapAlgebraMap_2 n q.1, q.2)
private def elimInrMatrix (n : ℕ) : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) × Bool ≃ matrixInProof_2 n := (comapAlgebraMap_2 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem arrowCongrEquivGt {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal fun ω α => E α ω) : IsUniformLocal fun ω α => E (i α) ω :=
  h.comp (uniqueApplySymmApply (i.symm.arrowCongr (Equiv.refl _)))
theorem elimInrFIffGt {E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal fun ω α => E α ω) : IsUniformLocal fun ω α => elimInrSubmodule E α ω :=
  arrowCongrEquivGt (elimInrMatrix n) h
theorem fIffLtN (hn : 0 < n) (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) : fIff _ β < n := by
  refine β.2.trans_le ?_
  unfold PrimePowerModules.WittCoordinatePolynomials.depInProof_17
  split_ifs
  exacts [hn, le_rfl]
theorem subLeRexp (hn : 0 < n) (l : Fin 7) : ∃ β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold PrimePowerModules.WittCoordinatePolynomials.depInProof_17
  split_ifs
  exacts [one_pos, hn]
theorem memFilterMemUniv (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (aevalEqZero_3 (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := subLeRexp hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem depIdentity_3 (T : Finset (Fin 7)) : subgroupEquivEval n T = (aevalEqZero_3 (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) T).card :=
  (Finset.card_equiv (comapAlgebraMap_2 n) fun β => by simp [aevalEqZero_3, eqvInProof_18]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L) {F : B → Set Ω}

private theorem cellEqInf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.hCellEqTop
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.hCellIdentity _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem cellEqSup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellEqBot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.hCellIdentity_2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem cellIff_5 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqInf C hF]
  simp

private theorem cellIff_4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqSup C hF]
  simp
end Finite

section SubgroupCoreConditionCondition
variable (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (ω : subringInProof (PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)))

private theorem singleIdentity_101 : (Pi.single (comapAlgebraMap_2 n β) 1 : FamElimInrDepNilData n → ℝ≥0) ∘ comapAlgebraMap_2 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem singleIdentity_37 : natDegreeNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  simp [natDegreeNeEval, morGt, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem singleIdentity_35 : natDegreeNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [natDegreeNeEval, Pi.single_apply, apply_ite NNReal.toReal]

private theorem mvPolynomialEqSum_4 : natDegreeNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [natDegreeNeEval]
end SubgroupCoreConditionCondition

variable {E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)} (d : CardSubMembershipCondition ζ κ (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (elimInrSubmodule E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem finrankIdentityIdentity_16 (y : Pt (ZMod (p ^ n))) (E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)) :
    finrankIdentity y E ∘ elimInrMatrix n = submoduleZMod_57 (fun β => ((y β.1.1).val : ℤ)) (elimInrSubmodule E) := by
  funext ⟨β, b⟩
  cases b
  · simp [elimInrMatrix, finrankIdentity, submoduleZMod_57, elimInrSubmodule, eqvInProof_18]
  · rfl
include d in
theorem mulIdentity_166 (x : DepTightData (Pt (ZMod (p ^ n))) n) : prodGt_2 ζ E σ x =
    d.aMemIntermediateField.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ comapAlgebraMap_2 n) (x.t ∘ comapAlgebraMap_2 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have valuationIdentity_2 : IsUniformLocal fun ω α => finrankIdentity x.y E α ω := by
    have h := arrowCongrEquivGt (elimInrMatrix n).symm (d.submoduleZModGt_8 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← finrankIdentityIdentity_16, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (finrankIdentity x.y E) (elimInrMatrix n).toEmbedding (wt x.s x.t) valuationIdentity_2
    fun q hq => absurd ((elimInrMatrix n).surjective q.1) hq
  have weights : (fun q : (PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) × Bool) × Fin n => wt x.s x.t (elimInrMatrix n q.1, q.2)) =
      submoduleZMod_56 n (fIff _) (x.s ∘ comapAlgebraMap_2 n) (x.t ∘ comapAlgebraMap_2 n) := by
    funext q
    simp [wt, submoduleZMod_56, elimInrMatrix, matrixDepIdentity_5]
  rw [Equiv.coe_toEmbedding, finrankIdentityIdentity_16, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem cellIdentity_3 (s t : FamElimInrDepNilData n → ℝ≥0) (c : ℝ) :
    prodGt_2 ζ E σ ⟨0, s, t, c⟩ = d.aMemIntermediateField.C.cell {ω | c * σ ≤ natDegreeNeEval (s ∘ comapAlgebraMap_2 n) (t ∘ comapAlgebraMap_2 n) ω} := by
  rw [mulIdentity_166 d, ← d.aMemIntermediateField.oneIdentity_7]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem integralIdentityEqCell (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (α : ℝ) :
    prodGt_2 ζ E σ (UltrafilterTendstoAtTopRepData.integralIdentity n (comapAlgebraMap_2 n β) α) = d.aMemIntermediateField.C.cell {ω | α * σ ≤ morGt ω β} := by
  simp only [UltrafilterTendstoAtTopRepData.integralIdentity, cellIdentity_3 d, singleIdentity_101, singleIdentity_37]
private theorem singleEqCell (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) :
    prodGt_2 ζ E σ ⟨0, 0, Pi.single (comapAlgebraMap_2 n β) 1, 0⟩ = d.aMemIntermediateField.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [cellIdentity_3 d, singleIdentity_101, Pi.zero_comp, singleIdentity_35, zero_mul]
private theorem measurableSetBound_3 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (a : ℝ) : MeasurableSet {ω : subringInProof _ | a ≤ morGt ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurableMorGt)
private theorem measurableSetBound_4 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) : MeasurableSet {ω : subringInProof _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem depInProof_25 : (s.M n).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cellIff_5 d.aMemIntermediateField.C (S := S) fun β => (measurableSetBound_3 (n := n) β P.A).inter (measurableSetBound_4 β)
  simp only [d.aMemIntermediateField.C.hCellIdentity _ _ (measurableSetBound_3 _ _) (measurableSetBound_4 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [UltrafilterTendstoAtTopRepData.M, submoduleInProof_6.submoduleIffEval_2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, le_inf_iff, (comapAlgebraMap_2 n).forall_congr_right.symm, integralIdentityEqCell d, singleEqCell d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (comapAlgebraMap_2 n).apply_symm_apply none, integralIdentityEqCell d]
  exact (h _).1
include hA hN hΔ
theorem depInProof_24 : (s.idealMvPowerSeries n).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.idealMvPowerSeries P := by
  have hMeasurableSetEqBy : MeasurableSet {ω : subringInProof (PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurableSetBound_3 β _
  have hMeasurableSetIdentity_3 : MeasurableSet {ω : subringInProof (PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : prodGt_2 ζ E σ (s.aevalEqRange n 1 1) = d.aMemIntermediateField.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [UltrafilterTendstoAtTopRepData.aevalEqRange, cellIdentity_3 d, ← mvPolynomialEqSum_4, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.evalIdentity_20, depInProof_25 d hA, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, IdealIndRenameBindData.subringInProof_50, d.aMemIntermediateField.C.hCellIdentity _ _ P.measurableSetSubring (hMeasurableSetEqBy.union hMeasurableSetIdentity_3),
    d.aMemIntermediateField.C.hCellIdentity_2 _ _ hMeasurableSetEqBy hMeasurableSetIdentity_3]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cellIff_4 d.aMemIntermediateField.C fun β => measurableSetBound_3 (n := n) β (P.A + P.Δ)).symm)
  simp only [submoduleInProof_6.submoduleIffEval, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, submoduleInProof_6.atomIdentity,
    (comapAlgebraMap_2 n).forall_congr_right.symm, integralIdentityEqCell d, cut, scale]
theorem depIdentity_7 (z : Pt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (prodGt_2 ζ E σ) =
    d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y (fun β => ((z β.1.1).val : ℤ)) (aevalIdentity_3 (aevalEqZero_3 _ T)) 0
      ((aevalEqZero_3 (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) T).card * P.A - θ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P := by
  have weight : (fun β : FamElimInrDepNilData n => if β.submatrixIdentity ∈ T then (1 : ℝ≥0) else 0) ∘ comapAlgebraMap_2 n = aevalIdentity_3 (aevalEqZero_3 _ T) := by
    funext β
    simp [aevalIdentity_3, aevalEqZero_3, eqvInProof_18]
  have scale : (subgroupEquivEval n T * s.A - θ * s.N) * σ = (aevalEqZero_3 (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) T).card * P.A - θ * P.N := by
    rw [depIdentity_3, hA, hN]; ring
  simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, depInProof_25 d hA, depInProof_24 d hA hN hΔ, mulIdentity_166 d, UltrafilterTendstoAtTopRepData.isOpenMemTarget,
    weight, scale, Pi.zero_comp]
theorem valAlgebraMap (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (prodGt_2 ζ E σ) =
    d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P := by
  have weight : (fun β : FamElimInrDepNilData n => ω β.submatrixIdentity) ∘ comapAlgebraMap_2 n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqvInProof_18 β)
  simp only [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, depInProof_25 d hA, depInProof_24 d hA hN hΔ, UltrafilterTendstoAtTopRepData.aevalEqRange, cellIdentity_3 d,
    d.aMemIntermediateField.oneIdentity_7, weight, Pi.zero_comp, hN, mul_assoc]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
