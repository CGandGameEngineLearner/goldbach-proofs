module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction L2Filtration RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

structure BotAbsLeIioInsertData (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem StepCondition.botValBotGt {z : L2Filtration L} {R : ℝ} (hz : StepCondition z R) (hR : 0 ≤ R) : BotAbsLeIioInsertData R fun V => conePairing z (ofLatticeElement V) where
  bot := by simp [hz.matrixEqRange_2 hR, CompleteRankLattice.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (intervalIntegrableGtStep z W (-R) R).sub (intervalIntegrableGtStep z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (RealValuedLattice.strictMonotoneLe (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => subLeAdd (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (intervalIntegrableGtStep z W _ _)
      (intervalIntegrableGtStep z V _ _)] at h₁ h₂
    rw [hz.matrixEqRange_2 hR, hz.matrixEqRange_2 hR, abs_le]
    constructor <;> linarith

namespace BotAbsLeIioInsertData
variable {R : ℝ} {g : L → ℝ}

theorem subLeMul (hg : BotAbsLeIioInsertData R g) (V W : L) : |g V - g W| ≤ R * rankDistance V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [addIdentity_27, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def polynomialMvPolynomial_2 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem infEqRightRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    polynomialMvPolynomial_2 R g V S ≤ polynomialMvPolynomial_2 R g V T := by
  rw [polynomialMvPolynomial_2, polynomialMvPolynomial_2, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem infEqLeftRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    polynomialMvPolynomial_2 R g V T ≤ polynomialMvPolynomial_2 R g V S := by
  rw [polynomialMvPolynomial_2, polynomialMvPolynomial_2, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem botEqZero_4 (hg : BotAbsLeIioInsertData R g) (V : L) : polynomialMvPolynomial_2 R g V ⊥ = 0 := by
  simp [polynomialMvPolynomial_2, hg.bot, CompleteRankLattice.val_bot]

private theorem sumGe (hg : BotAbsLeIioInsertData R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * polynomialMvPolynomial_2 R g V ⊤ ≤ ∑ i, w i * polynomialMvPolynomial_2 R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, hminImpl⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => hminImpl m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ polynomialMvPolynomial_2 R g (S k) (S i) := fun i hi =>
      (hg.botEqZero_4 (S k)).ge.trans (hg.infEqRightRootLe bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → polynomialMvPolynomial_2 R g (S k) ⊤ ≤ polynomialMvPolynomial_2 R g (S k) (S i) := fun i hi =>
      hg.infEqLeftRootLe le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * polynomialMvPolynomial_2 R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * polynomialMvPolynomial_2 R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : polynomialMvPolynomial_2 R g ⊥ ⊤ ≤ 0 := (hg.infEqLeftRootLe le_top le_rfl).trans (hg.botEqZero_4 ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.infEqLeftRootLe le_top bot_le) (w i).coe_nonneg

theorem bound (hg : BotAbsLeIioInsertData R g) (hR : 0 ≤ R) (hm : totalRank L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2Filtration L) (hx : ∀ z, conePairing z x = ∑ i, w i * conePairing z (ofLatticeElement (S i)) - c * z.firstMoment) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * radius x := by
  obtain ⟨V, hV⟩ := hg.sumGe hS w c
  have valuationLePow : ∀ U : L, |conePairing (ofLatticeElement U) x| ≤ radius x := fun U => by
    refine (matrixLeMul _ _).trans (mul_le_of_le_one_left (valueNonneg x) ?_)
    rw [← sq_le_one_iff₀ (valueNonneg _), powIdentity_5, ← hm]
    exact leTopOrdNonnegLe U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (valuationLePow V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (valuationLePow ⊤)).1 hR
  simp only [hx, matrixIdentity_29, matrixIdentityEq, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [polynomialMvPolynomial_2, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem eqTopIffLeIInf_2 (hg : BotAbsLeIioInsertData R g) {h : L2Filtration L} (htop : g ⊤ ≤ conePairing (ofLatticeElement ⊤) h)
    (hstepImpl : ∀ a, conePairing (ofLatticeElement (h.step a)) h ≤ g (h.step a)) : StepCondition h R := by
  refine ⟨?_, fun a ha => CompleteRankLattice.aEqBot_2 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (CompleteRankLattice.aEqTop_2 ?_).ge
    have h₁ := matrixLeStep h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (totalRank L - val (h.step a)) := by
      rw [totalRank] at *
      linarith [hstepImpl a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := stepLeMatrix h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CompleteRankLattice.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [hstepImpl a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end BotAbsLeIioInsertData

end ArithmeticProofFramework.ResidueGeometry
