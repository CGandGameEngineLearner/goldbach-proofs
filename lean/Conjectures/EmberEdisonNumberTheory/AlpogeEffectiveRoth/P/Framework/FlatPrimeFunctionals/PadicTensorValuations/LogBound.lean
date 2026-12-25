module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PolynomialLeCard
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogCard

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]

private theorem isCompactLeAdd (C : LiouvilleFlatCertificate) (L : List (LabelledTensor EuclideanPlane)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  have hclosed : IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le (Flat.continuousGt_2 l) continuous_const
  have he : {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} =
      C.K ∩ {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
    ext G
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  exact he.symm ▸ (C.closed.inter hclosed).isCompact

omit [DecidableEq V] in
private theorem sumPos_4 (y : V → EuclideanPlane) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem sumLeOne_9 (y : V → EuclideanPlane) (m : ℕ) (s : LeadInlCarrier V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • IntegralFlatTheory.flatInProof_3 y m s‖ ≤ 1 := by
  have hρ := sumPos_4 y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (normLeSum_3 y s.1).trans (by gcongr; linarith)

private theorem logBound_172 {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (extInProof_2 : M ≤ B) (hφ : φ * M ≤ D * B) (hConstantCoeffEqZero : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have realInProof_32 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans extInProof_2
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (extInProof_2.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg realInProof_32 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem mulLeMax_7 {A f completionIdentity ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (hMatrixBound : 8 * ε ≤ completionIdentity) (hf : completionIdentity ≤ f)
    (he : e ≤ ε * A) (heImpl : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - completionIdentity + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left hMatrixBound hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem logBound_135 (C : LiouvilleFlatCertificate) [Nonempty V] {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → EuclideanPlane) {ord : V → ℕ} {h : ℝ} (hh : OrdUpdateCondition T ord h) {specCommRingCat_9 c : ℝ} (hValueNonneg_4 : 0 < specCommRingCat_9)
    (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - specCommRingCat_9) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, EvalElimCondition v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (labelledTensor (U ℓ) y) ≤ C.F.val (labelledTensor T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.Vleft y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases hallImpl : ∀ ℓ ∈ S, U ℓ = 0
  · have := IntegralFlatTheory.logLeH hT h0 hh hS fun ℓ hℓ x => by simpa [hallImpl ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.Vleft y * Real.log 4 := mul_nonneg (vleftNonneg y) (Real.log_nonneg (by norm_num))
  have hValueNonneg_21 : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.Vleft y * Real.log 4 ≤ C.F.val (labelledTensor T y) := by
    obtain ⟨ℓ, hℓ, hNeInProof⟩ := by simpa only [not_forall] using hallImpl
    linarith [(hU ℓ hℓ).2.2 hNeInProof, C.F.valueNonneg_3 (labelledTensor (U ℓ) y), mul_le_of_le_one_left hValueNonneg_21.le hκ.2.le]
  obtain ⟨ε, hε, hPowIdentity_72, hMatrixBound⟩ : ∃ ε > 0, ε ≤ specCommRingCat_9 ∧ 8 * ε ≤ κ * η - Flat.Vleft y * Real.log 4 :=
    ⟨min specCommRingCat_9 ((κ * η - Flat.Vleft y * Real.log 4) / 8), lt_min hValueNonneg_4 (by linarith), min_le_left _ _,
      by linarith [min_le_right specCommRingCat_9 ((κ * η - Flat.Vleft y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.subBound_25 (labelledTensor T y) hε
  have hρ := sumPos_4 y
  have hn₁ := IntegralFlatTheory.oneLeLogCard (EvalElimCondition := EvalElimCondition) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * IntegralFlatTheory.logCard_10 EvalElimCondition Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * IntegralFlatTheory.logCard_10 EvalElimCondition Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, measureInProof_22, hDivPosIdentity_3, hcov⟩ := IntegralFlatTheory.spaceNeZero h0 y hR hc (isCompactLeAdd C L δ) (s := C.F.val (labelledTensor T y) - 2 * ε)
    (fun G hG => intermediateFieldAdjoin_53 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, differentiableOnEqExp⟩ := IntegralFlatTheory.logStrictBound (Flat.Vleft (IntegralFlatTheory.flatInProof_3 y m)) hε hDivPosIdentity_3 r
  obtain ⟨a, ha, hvalImpl⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := hvalImpl C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have extInProof_2 : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have onePoint_30 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (LeadInlCarrier V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast cardBound_42 (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (LeadInlCarrier V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have ht0Impl : 0 < t := by positivity
  obtain ⟨H, happ⟩ := IntegralFlatTheory.existsPolynomial_2 (C.homogeneous _ C.mem) hT h0 y hh hR hS hU hValueNonneg_21.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) ht0Impl.le differentiableOnEqExp (logBound_172 (C := C₀) hM extInProof_2 hφ (by positivity) (by positivity) onePoint_30 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (labelledTensor T y) - 2 * ε)) _ _ S
    (Integral.sumMemSubmodule fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ integralInProof_10 hT hθ)
    ((MaxCondition.subInProof_44 a i₀).finrankBound.lamNeZero (ha i₀).2) (sumLeOne_9 y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le onePoint_30 hn₁)) (IntegralFlatTheory.polynomialInProof_30 a hr _) hS
    (fun G hG logMax_19 => by
      obtain ⟨i, hi⟩ := hvalImpl G ⟨hG, logMax_19⟩
      refine le_trans ?_ (C.homogeneous G hG (labelledTensor (sumMemSubmodule a) (IntegralFlatTheory.flatInProof_3 y m)) t ht0Impl.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.isEmptyOrNonemptyFinrankBoundLe a _ i)) ht0Impl.le) happ
  refine mulLeMax_7 (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε hMatrixBound hf ?_
    (e' := t * (Flat.Vleft (IntegralFlatTheory.flatInProof_3 y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * IntegralFlatTheory.logCard_10 EvalElimCondition Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (vleftNonneg _)).trans (differentiableOnEqExp ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) extInProof_2)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) ht0Impl.le).trans_eq (by ring)

end ArithmeticProofFramework.FlatRealization
