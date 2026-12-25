module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsLogCard
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open RadialMetricAction ArithmeticGaussianGeometry BinaryForms
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

theorem rangeIdentity_70 (hp : IsCoprime p.1 p.2) :
    d.D (E.saturatedFiltration.fiber (atTopElim p)) = ∑ j ∈ Finset.range (2 * E.sumR), -d.deg ((E.saturatedFiltration.fiber (atTopElim p)).step (E.sumR - j)) := by
  have ne := zModNeZero_3 ℚ hp
  have sum := d.iocIdentity_2 (CharZeroInjectiveCondition.triv A) (massInProof E.toData E.fin ne) (E.onePointInfty ne)
  simp only [d.trivIdentity, d.trivEqDeg] at sum
  rw [Finset.sum_neg_distrib, ← RedDisjointEmptyLeftTheory.iocEqRange _ fun a => d.deg ((E.saturatedFiltration.fiber (atTopElim p)).step a)]
  exact sum

theorem onePointLeCard (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : KillingFormToSubmoduleCondition E P) :
    dist (A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))) (E'.1.saturatedFiltration.fiber (p.1, p.2)) ^ 2 ≤ 4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR),
      RealValuedLattice.rankDistance (A.red P ((E.saturatedFiltration.fiber (atTopElim p)).step (E.sumR - j))) ((E'.1.saturatedFiltration.fiber (p.1, p.2)).step (E.sumR - j)) := by
  have ne : atTopElim p ≠ 0 := zModNeZero_3 ℚ hp
  have ne' := zModNeZero_3 (AlgebraicClosureZMod P) hp
  have hx : StepLogCondition (A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))) 1 E.sumR := resInProof_11 P (supportMonomialIff.2 (E.onePointInfty ne))
  have hy : StepLogCondition (E'.1.saturatedFiltration.fiber (p.1, p.2)) 1 E.sumR := supportMonomialIff.2 (dataEq E E' ▸ E'.1.onePointInfty ne')
  have mean : (A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))).firstMoment = (E'.1.saturatedFiltration.fiber (p.1, p.2)).firstMoment := by
    simp only [E.sumIdentity_3 ne, E'.1.sumIdentity_3 ne', E'.2.2.1, resIdentity_2]
  have law := (L2Filtration.distLeMeasure hx.existsComputableEffectiveCase hy.existsComputableEffectiveCase).1
  rw [L2Filtration.measureEqRel mean, integralEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => RealValuedLattice.relEqZero (by rw [hy.existsComputableEffectiveCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => RealValuedLattice.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [RedDisjointEmptyLeftTheory.iocEqRange _ fun a =>
    RealValuedLattice.rel ((A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))).step a) ((E'.1.saturatedFiltration.fiber (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact RealValuedLattice.relBound_10 _ _

theorem factorialBound_2 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.sumR * existsLogCard d E C₀ p) ≤ d.logInProof_14 C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valueNonneg_4 (E.fin v)
  have hh := valueNonneg_2 p
  have hL : 0 ≤ Real.log (2 * E.H * (E.sumR + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.sumR + 1))
  rw [ArakelovDegree.logInProof_14, existsLogCard, algebraMapIdentity]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (RedDisjointEmptyLeftTheory.oneBound_4 E hR)
  have hR' : (1 : ℝ) ≤ E.sumR := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.sumR) ≤ Real.log (2 * E.H * (E.sumR + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogNonneg_60 : 0 ≤ Real.log (2 * E.H * E.sumR) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.sumR) = L₀, Real.log (2 * E.H * (E.sumR + 1)) = L,
    ht p = h at *
  generalize (E.sumR : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem errBound {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.LogDegCondition C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.saturatedFiltration.fiber (atTopElim p)) ≤ d.logInProof_14 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.logInProof_14 C E p) ∧
      ∀ P (E' : Data (A.res P).M k), E.ResCondition P E' →
        dist (A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))) (E'.saturatedFiltration.fiber (p.1, p.2)) ^ 2 ≤ 4 * E.sumR * err P := by
  choose! ε placeForm using fun j (hj : j ∈ Finset.range (2 * E.sumR)) => stepGt_13 d E gam hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.sumR), f j ≤ existsLogCard d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.sumR), f j ≤ d.logInProof_14 C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [factorialBound_2 d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.sumR), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (placeForm j hj).nonneg P), fun s => ?_,
    fun P E' h => (onePointLeCard E hp ⟨E', h⟩).trans ?_⟩
  · have valuationDistinct_2 := total fun j hj => (placeForm j hj).degBoundInProof_11
    rw [← rangeIdentity_70 d E hp] at valuationDistinct_2
    linarith [d.valueNonneg_4 (massInProof E.toData E.fin (show atTopElim p ≠ 0 from zModNeZero_3 ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (placeForm j hj).infinitePlaceLeLogHeight s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (placeForm j hj).isOpenMemTarget P ⟨E', h⟩

end ResTrivTheory
end ArithmeticProofFramework
