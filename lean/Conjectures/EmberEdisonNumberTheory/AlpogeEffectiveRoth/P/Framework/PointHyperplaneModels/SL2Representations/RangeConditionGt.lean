module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.UnivIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AppGtGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.EvenTwoMulStarGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem SpecialLinearGroupSubalgebraEndOne.evenTwoMulStarGt (S : SpecialLinearGroupSubalgebraEndOne M) {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → OneCoordFiltration M) (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((y (onePointEmbedding p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s) =
      onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) :=
  MatrixNumberFieldCondition.evenTwoMulStarGt p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendstoGtAtTop_94 {O : ℕ → OneCoordSub M} (hO : Tendsto (fun n => FiniteMassSubmoduleSystem.rank (O n)) atTop (𝓝 0)) {F : OneCoordSub M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, FiniteMassSubmoduleSystem.rank O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem SpecialLinearGroupSubalgebraEndOne.rangeConditionGt (S : SpecialLinearGroupSubalgebraEndOne M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → OneCoordFiltration M) (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((y (onePointEmbedding p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s) =
      onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) := by
  choose O m intermediateFieldAlgebraicNumbers short h₁ h₂ using fun n : ℕ => S.isFiniteMeasureIdentity (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => FiniteMassSubmoduleSystem.rank (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, frobeniusLimit p (C.map (onePointEmbedding p))
      (fun v => constantCoeffMemRange ⊤ (O n) le_top (w v • S.isWeightedHomogeneousIffFilter v) ⊞₂ constantCoeffMemRange ⊤ (O n) le_top (y v)) (onePointEmbedding p s) =
      constantCoeffMemRange ⊤ (O n) le_top x ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => constantCoeffMemRange ⊤ (O n) le_top (y v)) (onePointEmbedding p s) := fun n => by
    obtain ⟨S', bdd, isWeightedHomogeneousIffFilter, keep⟩ := S.aevalDistinct_4 (intermediateFieldAlgebraicNumbers n) (h₁ n) (h₂ n)
    simp only [hx, stepApplyIteEq, ← isWeightedHomogeneousIffFilter]
    exact S'.evenTwoMulStarGt p bdd C _ (fun v hvImpl a => keep _ (hy v hvImpl a)) ω w hw s
  rw [← hx]
  generalize C.map (onePointEmbedding (K := K) p) = N, onePointEmbedding (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendstoGtAtTop_94 hO (F := fun O => dist (frobeniusLimit p N z t) (x ⊞₂ frobeniusLimit p N y t) -
    dist (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N z t)) (constantCoeffMemRange ⊤ O le_top (x ⊞₂ frobeniusLimit p N y t)))
    (fun O => sub_nonneg.2 (distBound_96 _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using subLeDist_21 _ _ hε
  have e₁ := tendstoGtAtTop_94 hO (fun _ => dist_nonneg) (distBound_143 p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendstoGtAtTop_94 hO (fun _ => dist_nonneg) (subLeDist_22 (w v • S.isWeightedHomogeneousIffFilter v) (y v))
  have e₃ := tendstoGtAtTop_94 hO (fun _ => dist_nonneg) (distBound_143 p N y t)
  have e₄ := tendstoGtAtTop_94 hO (fun _ => dist_nonneg) (subLeDist_22 x (frobeniusLimit p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have evalBoundInProof := distBound_8 p N (fun v => constantCoeffMemRange ⊤ (O n) le_top (z v))
    (fun v => constantCoeffMemRange ⊤ (O n) le_top (w v • S.isWeightedHomogeneousIffFilter v) ⊞₂ constantCoeffMemRange ⊤ (O n) le_top (y v)) t
  have box := MatrixNumberFieldCondition.distBound_18 (constantCoeffMemRange ⊤ (O n) le_top x) (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ (O n) le_top (y v)) t)
    (constantCoeffMemRange ⊤ (O n) le_top (frobeniusLimit p N y t))
  rw [quot] at evalBoundInProof
  have t₁ := dist_triangle_left (constantCoeffMemRange ⊤ (O n) le_top (frobeniusLimit p N z t)) (constantCoeffMemRange ⊤ (O n) le_top (x ⊞₂ frobeniusLimit p N y t))
    (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ (O n) le_top (z v)) t)
    (constantCoeffMemRange ⊤ (O n) le_top (x ⊞₂ frobeniusLimit p N y t)) (constantCoeffMemRange ⊤ (O n) le_top x ⊞₂ constantCoeffMemRange ⊤ (O n) le_top (frobeniusLimit p N y t))
  have t₃ := dist_triangle (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ (O n) le_top (z v)) t)
    (constantCoeffMemRange ⊤ (O n) le_top x ⊞₂ frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ (O n) le_top (y v)) t)
    (constantCoeffMemRange ⊤ (O n) le_top x ⊞₂ constantCoeffMemRange ⊤ (O n) le_top (frobeniusLimit p N y t))
  subst hz
  linarith
end ArithmeticProofFramework.ResidueGeometry
