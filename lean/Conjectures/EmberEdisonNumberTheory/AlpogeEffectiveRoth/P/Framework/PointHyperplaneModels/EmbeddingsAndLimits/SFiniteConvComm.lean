module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DiracOneAddOneEqTwo

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory

def UnivFilterCondition (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem UnivFilterCondition.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : UnivFilterCondition ν g m) (le : g' ≤ g) : UnivFilterCondition ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem icoIdentity_7 (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem UnivFilterCondition.icoIdentityLintegralMono {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : UnivFilterCondition ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : UnivFilterCondition (μ ∗ ν) g m := fun a => by
  rw [icoIdentity_7]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem UnivFilterCondition.measureInProof_19 {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : UnivFilterCondition ν (2 * c) m) :
    UnivFilterCondition (ν ∗ measureInProof_8 (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, icoIdentity_7, measureInProof_8, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def measureInProof_15 (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => measureInProof_15 c n ∗ measureInProof_8 (c n * (1 / 2))

instance instIsProbabilityMeasureMeasure (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (measureInProof_15 c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := instIsProbabilityMeasureMeasure c n; inferInstanceAs (IsProbabilityMeasure (measureInProof_15 c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (sFiniteInProof : ∀ n, 2 * c (n + 1) ≤ c n)
include pos sFiniteInProof

theorem measureInProof_21 (n : ℕ) : UnivFilterCondition (measureInProof_15 c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.measureInProof_19 (pos n)).mono (sFiniteInProof n)

theorem measureInProof_13 {n m : ℕ} (h : n ≤ m) : UnivFilterCondition (measureInProof_15 c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact measureInProof_21 pos sFiniteInProof n
  | succ m _ ih => rw [measureInProof_15, Measure.conv_comm]; exact ih.icoIdentityLintegralMono _
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
