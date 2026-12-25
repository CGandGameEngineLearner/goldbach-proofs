module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.MeasureSubgroupEquivCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

def polynomialIdentity_2 (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem polynomialIdentity_35 {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : IntegralIdentityLogCondition n (polynomialIdentity_2 p t) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine .memLpOfBound (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold polynomialIdentity_2
  split_ifs <;> constructor <;> linarith

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : PointHyperplaneModel a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, IntegralIdentityLogCondition n φ → Compatible (J.I φ) X
  placeInProof : (J.I fun _ => 1).IsStarExtremal
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (polynomialIdentity_2 p t))
  upper : ∀ t, lo ≤ t → Le (J.I (polynomialIdentity_2 p t)) ((p * t).toNNReal • X)

theorem MeasureSubgroupEquivCondition.polynomialEqEval_8 [IsAlgClosed K] (hM : M.mass = 1) {X P₀ : PointHyperplaneModel a} {lo : ℝ} {D : Set ℝ}
    (R₀ : MeasureSubgroupEquivCondition X P₀ lo D) (hD : Dense D) (hP : P₀.IsStarExtremal) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.wittVectorIdentity_32 hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => pairing (R.E t) (R.E t), fun s t h => R.monoCompatLe trivial trivial h, hR⟩
  have hG : ∀ t, G t = pairing (R.E t) (R.E t) := fun _ => rfl
  have htop : ∀ t, p * lo ≤ t → G t = pairing P₀ P₀ := fun t h => eqvEqvEq (R.top t trivial h) (R.top t trivial h)
  have hb : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht : Tendsto G atTop (𝓝 (pairing P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p * lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁ : ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂ : ∀ᵐ x ∂G.measure, x ∉ Ioi (p * lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, hJImpl, hJcImpl⟩ := coeffEqMvPolynomial (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.supportIdentity s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (valueNonneg_76 _)]
  have a₁ : IntegralIdentityLogCondition G.measure fun _ => 1 := .const zero_le_one
  have aI : ∀ t, IntegralIdentityLogCondition G.measure ((Iic t).indicator 1) := fun t => a₁.indicatorInProof measurableSet_Iic
  have h₁ : Eqv (J.I fun _ => 1) P₀ := by
    refine eqvE (J.comapAlgebraMap_2 (aI (p * lo)) a₁ ?_) (eqvE (hJImpl _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hQ : ∀ t, Eqv (R.Q t) (J.I (polynomialIdentity_2 p t)) := fun t => by
    have h₂ := J.boxCondition_4 a₁ ((aI t).smul ((p : ℝ≥0) - 1)) (polynomialIdentity_35 (p := p) t) (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [polynomialIdentity_2, hx, NNReal.coe_sub hp])
    have h₃ := J.eqvSmul ((p : ℝ≥0) - 1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact eqvInProof_23 (R.sum t trivial) (boxCondition_2 h₂ h₁ (eqvE h₃ (eqvSmul (hJImpl t) _)) (eqvInProof_2 _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => hJcImpl X (fun t => R.base t trivial) _ hφ
           placeInProof := hP.congr hM (eqvInProof h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (eqvInProof_2 _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (eqvInProof_2 _) }⟩

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
