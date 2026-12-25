import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DepLeLam
set_option maxRecDepth 100000

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open Function

section Extend

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem extendEqSum_4 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem extendEqSum_3 [DecidableEq σ'] (S : RootAckPrimesLogSizesData d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    SubalgebraDifferentiableOnCondition.extIffInProof_2 S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [SubalgebraDifferentiableOnCondition.extIffInProof_2, mul_assoc, ← Finset.mul_sum]
  exact extendEqSum_4 (hf.prodMap injective_id) w _

private theorem extendIdentity_8 [DecidableEq σ] [DecidableEq σ'] (S : RootAckPrimesLogSizesData d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    SubalgebraDifferentiableOnCondition.extIffInProof S (extend (Prod.map f id) w 0) 0 = SubalgebraDifferentiableOnCondition.extIffInProof S w 0 := by
  simp only [SubalgebraDifferentiableOnCondition.extIffInProof, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [extendEqSum_3 S hf, SubalgebraDifferentiableOnCondition.extIffInProof_2]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (cardEqT σ' n S.κ _ _), extendEqSum_4 (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem levelIdentity_3 {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.logHeightFinrank_2 z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [LevelLevelData.logHeightFinrank_2, Ultralimits.eNNRealLeMetric, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem levelLeLevelLam_6 (h : K.AddBoundPowBoundLevelLamLevelData) {m z : ℝ} (hm : m ≤ K.Q)
    (hz0Impl : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.levelLam ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have hValueNonneg_22 := K.level.hValueNonneg_3
  have hκ : K.level.κ ≤ 2 / 5 * K.levelLam ^ 2 := h.toFunToLex.2.1.trans h.toFunToLex.2.2
  have hQ := h.starPos
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.levelLam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.levelLam ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.powIdentity_64 K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem depBound_25 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {ℓ : ℝ}
    (hℓ : K.levelInProof_2 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : FamElimInrDepNilData dep → ℝ≥0) (p : matrixInProof_2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * depInProof_35 K dep (matrixDep_6 K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, cardEqT (DepCarrierDepCarrier K dep) n K.level.κ
          (Prod.map (matrixDep_6 K dep τ) id p) y * (depInProof_32 K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.levelLam ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, cardEqT (DepCarrierDepCarrier K dep) n K.level.κ
    (Prod.map (matrixDep_6 K dep τ) id ((β, b), j)) y * (depInProof_32 K dep τ y : ℝ)
  have hκ := K.level.hValueNonneg_3
  have hJImpl := h.valuePos_3.le
  have transvectionInProof_6 : ∀ x y, 0 ≤ cardEqT (DepCarrierDepCarrier K dep) n K.level.κ x y := fun x y => by
    unfold cardEqT; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (transvectionInProof_6 _ _) (depInProof_32 K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.levelInProof_2 :=
    div_le_div_of_nonneg_left hJImpl (h.powStrictBound_3 13) (h.powBoundInProof_81 (by norm_num))
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.FamElimInrDepNilData.matrixDep β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * depInProof_35 K dep (matrixDep_6 K dep τ (β, b)) ≤
      ℓ * S + K.levelLam ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.addBoundPowPosLe_2
  obtain ⟨hClosedBallMembership, hP0, polynomialInProof_119, hPolynomialGtAlgebraMap, hW⟩ := h.powLeLog
  cases b with
  | true =>
    have hc := levelLeLevelLam_6 h hm hClosedBallMembership (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg hValueNonneg_25 hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := oneLePow_4 hs (G.FamElimInrDepNilData.submatrixIdentity β)
    have hr' : (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have htermImpl : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (transvectionInProof_6 _ y)
        (depInProof_32 K dep τ y).2) (Finset.mem_univ (matrixDep_6 K dep τ (β, false), j)))
      simp [depEqMatrixDep_2 hs, cardEqT, arithmeticAllDegreesForm_8, hj, r]
    have hz : K.realInProof_22 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hr2Impl : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.powBoundInProof_51 13]
      have hPowEqIterateSuccApply_2 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.powIdentity_64 K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hr2Impl (div_nonneg hJImpl (h.powStrictBound_3 60).le)
      linarith [h.powBoundInProof_113 hJImpl (i := 12) (j := 47) (by norm_num)]
    have hAlgebraMapIdentity_40 : 0 ≤ K.realInProof_22 := by linarith [div_nonneg hJImpl (h.powStrictBound_3 12).le]
    have hc := levelLeLevelLam_6 h hm (by positivity) hz
    have hMulLeMulIdentity_2 := mul_le_mul hℓ htermImpl (by positivity) hValueNonneg_25
    rw [show depInProof_35 K dep (matrixDep_6 K dep τ (β, false)) = K.realInProof_22 + r * K.levelInProof_2 from
      depEqAdd β hr]
    nlinarith

theorem levelIdentity (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (N : ℕ)
    (s t : FamElimInrDepNilData dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.levelInProof_2 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : DepCarrierDepCarrier K dep × Fin n → ℝ≥0,
      (∀ α j, a (matrixDep_6 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (matrixDep_6 K dep τ) → a x = 0) ∧
      SubalgebraDifferentiableOnCondition.extIffInProof K.level a 0 ≤ N * (K.Q * K.levelLam) ∧
      N * (K.logHeightFinrank_2 (depInProof_35 K dep ∘ matrixDep_6 K dep τ) (G.wt dep s t) -
          2 * K.logFinrank_3 10 * K.levelLam * K.J) ≤
        ℓ * SubalgebraDifferentiableOnCondition.extIffInProof_2 K.level
            (fun x => (a x : ℝ)) fun x => (depInProof_32 K dep τ x : ℝ) := by
  have hf := injectiveDep hs
  obtain ⟨hgd, hsum⟩ := depLeLam h hs N s t hst
  refine ⟨extend (Prod.map (matrixDep_6 K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : DepCarrierDepCarrier K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [extendIdentity_8 K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.starPos h.levelLamPos]
  · rw [extendEqSum_3 K.level hf, levelIdentity_3]
    have hc : K.levelLam ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.logFinrank_3 10 * K.levelLam * K.J := by
      have := h.starPos.ne'
      rw [K.logFinrankEqLevelLam]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => depBound_25 h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have hENNRealGt := mul_le_mul_of_nonneg_left hsum (by have := h.valuePos_3; positivity :
      0 ≤ K.levelLam ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left hENNRealGt N.cast_nonneg]

end ExplicitBounds.PrimeLevels
