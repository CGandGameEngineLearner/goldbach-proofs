module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.FlatIntegralEstimates.TelescopingBounds.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Range
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeLeMul

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem vleftEqRange (y : V → EuclideanPlane) : Vleft y = sinInProof (Set.range y) := by
  simp only [Vleft, sinInProof, SinCosTheory.rangeEqCos]

theorem rangeEqVleft (y : V → EuclideanPlane) : rangeInProof_19 y + rangeInProof_18 y = Vleft y := by
  have hc := SinCosTheory.continuousRange y
  rw [vleftEqRange, rangeInProof_19, rangeInProof_18, sinInProof, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set EuclideanPlane}

theorem continuousInProof_3 (hK : Bornology.IsBounded K) : Continuous (valueEqZero_7 K) := SinCosTheory.continuousInProof_3 hK

theorem valueEqZero_55 (p : EuclideanPlane) : sinInProof {p} = 0 := by
  simp only [sinInProof, SinCosTheory.cosSinIdentity_5, SinCosTheory.cosSinEqZero_2, zero_div]

private theorem sinEqZero : sinInProof ∅ = 0 := by simp [sinInProof, SinCosTheory.emptyIdentity_4]

private theorem addBoundHKLe (h : K ⊆ K') (hNeInProof : K.Nonempty) (hK' : Bornology.IsBounded K') :
    sinInProof K ≤ sinInProof K' := by
  simpa using SinCosTheory.addBound_65 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [SinCosTheory.cosSinEqZero] using SinCosTheory.cBoundHKLe h hNeInProof hK' θ

theorem valueNonneg_37 (hK : Bornology.IsBounded K) : 0 ≤ sinInProof K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact sinEqZero.ge
  · exact valueEqZero_55 p ▸ addBoundHKLe (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem eqEmptyOrNonemptyValueNonnegLe (h : K ⊆ K') (hK' : Bornology.IsBounded K') : sinInProof K ≤ sinInProof K' := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · exact sinEqZero ▸ valueNonneg_37 hK'
  · exact addBoundHKLe h hNeInProof hK'

theorem convexHullIdentity (hK : Bornology.IsBounded K) : sinInProof (convexHull ℝ K) = sinInProof K := by
  rw [sinInProof, sinInProof, SinCosTheory.convexHullIdentity_2 hK]

private theorem rangeEqDist (p q : EuclideanPlane) : sinInProof (Set.range ![p, q]) = dist p q := by
  simp only [sinInProof, SinCosTheory.rangeEqMax, SinCosTheory.maxEqDist]
  ring

theorem distBound_47 (hK : Bornology.IsBounded K) {p q : EuclideanPlane} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ sinInProof K := by
  rw [← rangeEqDist]
  refine eqEmptyOrNonemptyValueNonnegLe ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem addIdentity_94 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    sinInProof (K + K') = sinInProof K + sinInProof K' := by
  simp only [sinInProof, SinCosTheory.hasFiniteSupportGt hK hK' h h']
  rw [intervalIntegral.integral_add ((continuousInProof_3 hK).intervalIntegrable _ _)
    ((continuousInProof_3 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem mulIdentity_326 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : sinInProof (t • K) = t * sinInProof K := by
  have _ := hK
  simp only [sinInProof, SinCosTheory.mulIdentity_294 K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem addBound_43 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    sinInProof K ≤ sinInProof K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · exact sinEqZero ▸ add_nonneg (valueNonneg_37 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine SinCosTheory.addBound_65 hK hK' 0 δ fun θ => SinCosTheory.cBound_4 hNeInProof fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [SinCosTheory.cosSinEqZero]
  linarith [SinCosTheory.cosSinBound_3 θ p q, SinCosTheory.cosSinBound hK' hq θ]

theorem subBound_15 (hK : Bornology.IsBounded K) (hNeInProof : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧ sinInProof K - ε ≤ sinInProof S := by
  have htbImpl : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded htbImpl _ hδ
  have valuationAlgebraMap_5 : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset EuclideanPlane using hfin
  obtain ⟨p, hp⟩ := hNeInProof
  obtain ⟨q, hq, -⟩ := valuationAlgebraMap_5 p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := addBound_43 S.finite_toSet.isBounded hδ.le valuationAlgebraMap_5
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem vleftNonneg (y : V → EuclideanPlane) : 0 ≤ Vleft y := vleftEqRange y ▸ valueNonneg_37 (SinCosTheory.isBoundedRange y)

theorem vleftBound (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    Vleft y ≤ Vleft y' := by
  rw [vleftEqRange, vleftEqRange, ← convexHullIdentity (SinCosTheory.isBoundedRange y')]
  exact eqEmptyOrNonemptyValueNonnegLe (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (SinCosTheory.isBoundedRange y'))

theorem vleftIdentity_2 (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : Set.range y = Set.range y') : Vleft y = Vleft y' := by
  rw [vleftEqRange, vleftEqRange, h]

theorem vleftIdentity_4 (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : Vleft (fun v => t • y v) = t * Vleft y := by
  rw [vleftEqRange, vleftEqRange, ← mulIdentity_326 (SinCosTheory.isBoundedRange y) ht, Set.smul_set_range]

theorem vleftIdentity_3 (y : V → EuclideanPlane) (c : EuclideanPlane) : Vleft (fun v => y v + c) = Vleft y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact vleftIdentity_2 _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [vleftEqRange, sinInProof, SinCosTheory.rangeIdentity_62]
  rw [intervalIntegral.integral_add ((SinCosTheory.continuousRange y).intervalIntegrable _ _)
    ((SinCosTheory.continuousGtCosSin c).intervalIntegrable _ _), SinCosTheory.cosSinEqZero_2, add_zero]

theorem vleftEqZero (p : EuclideanPlane) : Vleft (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (vleftNonneg _)
  rw [vleftEqRange, ← valueEqZero_55 p]
  exact eqEmptyOrNonemptyValueNonnegLe Set.range_const_subset Bornology.isBounded_singleton

theorem vleftBound_2 (y y' : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    Vleft y ≤ Vleft y' + Real.pi * δ := by
  rw [vleftEqRange, vleftEqRange]
  refine addBound_43 (SinCosTheory.isBoundedRange y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem vleftEqDist (p q : EuclideanPlane) : Vleft ![p, q] = dist p q := by rw [vleftEqRange, rangeEqDist]

theorem vleftEqDist_2 (p q r : EuclideanPlane) : Vleft ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : EuclideanPlane, IntervalIntegrable (fun θ => |cosSin θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (SinCosTheory.continuousGtCosSin d).abs.intervalIntegrable _ _
  have h := SinCosTheory.mulEqIntegral (SinCosTheory.isBoundedRange ![p, q, r])
  simp only [SinCosTheory.rangeEqCosSin] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), SinCosTheory.cosSinEqNorm, SinCosTheory.cosSinEqNorm,
    SinCosTheory.cosSinEqNorm] at h
  rw [vleftEqRange, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem distIdentity_35 (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, SinCosTheory.normEqPow]
  congr 1
  simp; ring

theorem vleftEqPow {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    Vleft ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := SinCosTheory.mulEqIntegral_2 (SinCosTheory.isBoundedRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [SinCosTheory.integralIdentity_10 (by linarith) fun θ hθ => SinCosTheory.rangeEqMax_6 (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    SinCosTheory.integralIdentity_10 (by linarith) fun θ hθ => SinCosTheory.rangeEqMax_2 (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    SinCosTheory.maxEqSin, SinCosTheory.maxEqSin, distIdentity_35, distIdentity_35, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [vleftEqRange]
  linarith

theorem powBoundInProof_105 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have hdivImpl : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have hrestImpl : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have cardBaseChange : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, cardBaseChange]
  constructor <;> linarith

theorem rangeBound_15 (k : V → EuclideanPlane) (i : V) : k i 1 ≤ rangeInProof_19 k := by
  have h := SinCosTheory.integralBound_4 Real.pi_pos.le (SinCosTheory.continuousGtCosSin (k i)) (SinCosTheory.continuousRange k)
    fun θ _ => SinCosTheory.cosSinLeRange k i θ
  rw [SinCosTheory.cosSinEqMul] at h
  unfold rangeInProof_19
  linarith

theorem rangeBound_21 (k : V → EuclideanPlane) (i : V) : -k i 1 ≤ rangeInProof_18 k := by
  have h := SinCosTheory.integralBound_4 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (SinCosTheory.continuousGtCosSin (k i)) (SinCosTheory.continuousRange k) fun θ _ => SinCosTheory.cosSinLeRange k i θ
  rw [SinCosTheory.cosSinEqMul_2] at h
  unfold rangeInProof_18
  linarith

theorem rangeIdentity_64 [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) : rangeInProof_19 (fun v => k v + c) = rangeInProof_19 k + c 1 := by
  simp only [rangeInProof_19, SinCosTheory.rangeIdentity_62]
  rw [intervalIntegral.integral_add ((SinCosTheory.continuousRange k).intervalIntegrable _ _)
    ((SinCosTheory.continuousGtCosSin c).intervalIntegrable _ _), SinCosTheory.cosSinEqMul]
  ring

theorem vleftEqRange_2 (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    Vleft (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = rangeInProof_19 k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have haaImpl : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have hupImpl : rangeInProof_19 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = rangeInProof_19 k := by
    rw [rangeInProof_19, rangeInProof_19, SinCosTheory.integralIdentity_10 hπ.le fun θ hθ => SinCosTheory.rangeIdentity_68 k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have hlowImpl : rangeInProof_18 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have sinInProof_5 : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [rangeInProof_18, two_mul Real.pi, SinCosTheory.integralIdentity_10 (by linarith) fun θ hθ => SinCosTheory.rangeEqMax_3 k h (sinInProof_5 θ hθ),
      SinCosTheory.maxEqSin, distIdentity_35, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 haaImpl)]
    simp; ring
  rw [← rangeEqVleft, hupImpl, hlowImpl, add_assoc]

theorem vleftBound_4 (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    Vleft (fun o : Option V => o.elim !₂[0, H] base) + rangeInProof_19 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      Vleft (Sum.elim base fun i => !₂[0, H] + k i) := by
  have hNeInProof : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := SinCosTheory.rangeBound_19 base k !₂[0, H] h0
  set A : Option V → EuclideanPlane := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → EuclideanPlane := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => valueEqZero_7 (Set.range B) θ - valueEqZero_7 (Set.range A) θ - valueEqZero_7 (Set.range k) θ with hf
  have hCNotMemAdjoin := SinCosTheory.continuousRange A
  have hCBound_2 := SinCosTheory.continuousRange B
  have hTotalDegreeLePow := SinCosTheory.continuousRange k
  have hcf : Continuous f := (hCBound_2.fun_sub hCNotMemAdjoin).fun_sub hTotalDegreeLePow
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have hConstantCoeffEqZero : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have finsuppSingle_54 : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have hCoeffEqU : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have hContDiffAtIdentity_2 : ψ ≤ Real.pi / 2 := min_le_right _ _
  have hMulIdentity_388 := SinCosTheory.mulLeIntegral (c := -(δ * (Y / H))) hConstantCoeffEqZero hcf fun θ hθ => by
    linarith [hmono θ, SinCosTheory.rangeLeMul_5 hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have existsBall_2 := SinCosTheory.mulLeIntegral (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [SinCosTheory.rangeBound_20 base k !₂[0, H] fun v => SinCosTheory.cosSinBound_4 hH hϖ hY (hb v) hθ.1 hθ.2]
  have hSubIdentity_62 := SinCosTheory.mulLeIntegral (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, SinCosTheory.rangeBound_9 (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (rangeInProof_19 B - rangeInProof_19 A - rangeInProof_19 k) := by
    rw [intervalIntegral.integral_sub ((hCBound_2.fun_sub hCNotMemAdjoin).intervalIntegrable _ _) (hTotalDegreeLePow.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hCBound_2.intervalIntegrable _ _) (hCNotMemAdjoin.intervalIntegrable _ _), rangeInProof_19, rangeInProof_19, rangeInProof_19]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have hlowImpl : rangeInProof_18 A ≤ rangeInProof_18 B :=
    div_le_div_of_nonneg_right (SinCosTheory.integralBound_4 (by linarith) hCNotMemAdjoin hCBound_2 fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (hConstantCoeffEqZero.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right hCoeffEqU hδ
  have e3Impl : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg hConstantCoeffEqZero (mul_nonneg hδ (hConstantCoeffEqZero.trans hφ1))
  have e4 : 0 ≤ ψ * δ := mul_nonneg finsuppSingle_54 hδ
  rw [← rangeEqVleft, ← rangeEqVleft]
  linarith

theorem vleftIdentity_5 (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hvImpl : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    Vleft (fun o : Option V => o.elim b y) - Vleft y = Vleft ![0, !₂[0, H], b] - H := by
  have edgeInProof_7 : Vleft ![0, !₂[0, H]] = H := by
    rw [vleftEqDist, dist_zero_left, SinCosTheory.normEqPow]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := SinCosTheory.rangeIdentity_51 y hu hvImpl hy b hb
  conv_rhs => enter [2]; rw [← edgeInProof_7]
  simp only [vleftEqRange]
  exact le_antisymm
    (SinCosTheory.subBound_13 (SinCosTheory.isBoundedRange _) (SinCosTheory.isBoundedRange _) (SinCosTheory.isBoundedRange _)
      (SinCosTheory.isBoundedRange _) fun θ => (h θ).le)
    (SinCosTheory.subBound_13 (SinCosTheory.isBoundedRange _) (SinCosTheory.isBoundedRange _) (SinCosTheory.isBoundedRange _)
      (SinCosTheory.isBoundedRange _) fun θ => (h θ).ge)

theorem existsFlat_3 (F : Flat) (h : F.IsPositivelyHomogeneous) : ∃ G : Flat, G.IsPositivelyHomogeneous ∧
    ∀ x : LabelledTensor EuclideanPlane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : EuclideanPlane → EuclideanPlane := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [distIdentity_35, dist_eq_norm, SinCosTheory.normEqPow, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have hsmulImpl : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toTensorValuation.comapSubmodule σ, fun p q => by rw [TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← hsmulImpl] at hx
  exact hx

end ArithmeticProofFramework.FlatRealization
