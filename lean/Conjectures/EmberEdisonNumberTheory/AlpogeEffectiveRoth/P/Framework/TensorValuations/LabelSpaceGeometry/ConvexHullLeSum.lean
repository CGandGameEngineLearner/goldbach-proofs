module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MulLeRange
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SinTwoPiPos

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace Flat
open FlatRealization FlatRealization.SinCosTheory ForAllDataTranscendentalCondition.StarCondition Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem vleftEqRange_4 (y : V → EuclideanPlane) : Vleft y = sinInProof (Set.range y) := by
  simp only [Vleft, sinInProof, rangeEqCos]

private theorem rangeIdentity_237 (y : V → EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range fun v => -y v) θ = valueEqZero_7 (Set.range y) (θ + π) := by
  have h : ∀ v, cosSin θ (-y v) = cosSin (θ + π) (y v) := fun v => by
    rw [cosSinIdentity_2, ← zero_sub, cosSinIdentity, cosSinEqZero, zero_sub]
  exact le_antisymm (rangeLeC fun v => h v ▸ cosSinLeRange y v _)
    (rangeLeC fun v => h v ▸ cosSinLeRange (fun v => -y v) v θ)

theorem vleftIdentity_6 (y : V → EuclideanPlane) : Vleft (fun v => -y v) = Vleft y := by
  have h := mulEqIntegral_2 (isBoundedRange y) π
  have hc := continuousRange y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [vleftEqRange_4, vleftEqRange_4, sinInProof]
  simp only [rangeIdentity_237]
  rw [intervalIntegral.integral_comp_add_right (valueEqZero_7 (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def maximalIdealIdentity (y : V → EuclideanPlane) (δ : ℝ) (q : V × Bool × Bool) : EuclideanPlane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem addLeRange_2 (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    cosSin θ (y v) + δ ≤ valueEqZero_7 (Set.range (maximalIdealIdentity y δ)) θ := by
  refine le_trans ?_ (cosSinLeRange (maximalIdealIdentity y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have honeImpl : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [maximalIdealIdentity, cosSinIdentity_3, cosSinEqCos, habs, habs]
  linarith [mul_le_mul_of_nonneg_left honeImpl hδ]

private theorem rangeBound_33 (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    sinInProof (Set.range (maximalIdealIdentity y δ)) ≤ sinInProof (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine addBound_65 (isBoundedRange _) (isBoundedRange y) 0 _ fun θ => rangeLeC fun q => ?_
  rw [maximalIdealIdentity, cosSinIdentity_3, cosSinEqCos, cosSinEqZero]
  linarith [cosSinLeRange y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem rangeLeVleft (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (Vleft y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, hvar, valuationAlgebraMap_5⟩ := rangeIdentity_55 (maximalIdealIdentity y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine pMemConvexHull ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := valuationAlgebraMap_5 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [addLeRange_2 y hδ.le v θ]⟩
  · have h1 := rangeLeMul_4 (isBoundedRange _) hvar
    have h2 := rangeBound_33 y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, vleftEqRange_4]
    linarith

private theorem rangeEqMidpoint (y : V → EuclideanPlane) (θ : ℝ) : ∃ q : V × V,
    valueEqZero_7 (Set.range y) θ + valueEqZero_7 (Set.range y) (θ + π) = 2 * cosSin θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := atTopIdentity y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, hvImpl⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).posEqCosSin, (hP (θ + π)).posEqCosSin, ← hu, ← hvImpl, cosSinIdentity_2, midpoint_eq_smul_add, cosSinIdentity_4,
    ← sub_eq_add_neg (y u), cosSinIdentity, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem sumBound_109 {n : ℕ} (e : Fin n → EuclideanPlane) (b : Fin n → Bool) (θ : ℝ) :
    4 * cosSin θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |cosSin θ (e i)| := by
  have hsum : ∀ f : Fin n → EuclideanPlane, cosSin θ (∑ i, f i) = ∑ i, cosSin θ (f i) := fun f =>
    map_sum (⟨⟨cosSin θ, cosSinEqZero θ⟩, cosSinIdentity_3 θ⟩ : EuclideanPlane →+ ℝ) f univ
  rw [neg_add_eq_sub, cosSinIdentity, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [cosSinIdentity_4, cosSinIdentity_4]
    linarith [le_abs_self (cosSin θ (e i))]
  · rw [cosSinIdentity_4, cosSinEqZero]
    linarith [neg_le_abs (cosSin θ (e i))]

theorem convexHullLeSum (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : EuclideanPlane) (s : Fin n → EuclideanPlane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ Vleft y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, hvar, valuationAlgebraMap_5⟩ := rangeIdentity_55 y (div_pos hε pi_pos)
  let e : ℕ → EuclideanPlane := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine pMemConvexHull (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := rangeEqMidpoint y θ
    have h1 := sumBound_109 (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |cosSin θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [hvar θ]⟩
  · have hlen := mulLeRange_2 (isBoundedRange y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := valuationAlgebraMap_5 φ
      obtain ⟨j, hj, h2⟩ := valuationAlgebraMap_5 (φ + π)
      have h3 := mulLeRange (fun i => cosSin φ (p i)) (congrArg _ hclosed) hi hj
      rw [cosSinIdentity_2] at h2
      simp only [e, cosSinIdentity]
      linarith [le_abs_self (cosSin φ (p i) - cosSin φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), vleftEqRange_4]
    linarith

end Flat

end ArithmeticProofFramework
