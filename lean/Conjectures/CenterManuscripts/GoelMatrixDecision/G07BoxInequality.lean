import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G00AdelicBox
import Conjectures.CenterManuscripts.GoelMatrixDecision.G09IntegralSlopes

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/BoxInequality.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open MvPolynomial WittJet NumberField WittVanishing Module Size LogTangent
open WittVector (ghostComponent)
open Subring (logHouseBall)

noncomputable section

namespace Subspace

theorem AuxiliaryParameters.exists_inVanishingRange {F : Type} [Field F] [NumberField F]
    [HasSmallInterpolants F] {N q X f : ℕ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X)
    (hd : finrank ℚ F ≤ q) (hf : f ≤ q) {Λ J : ℝ} (field_le : logDegreeRootDiscr F ≤ Λ)
    (large : heightThreshold N q X f * Λ ≤ J) :
    ∃ par : AuxiliaryParameters N q X, par.chartSize * Λ ≤ J ∧
      InVanishingRange (.top F) (widthBound N f) 2 (par.lastCoord + 1) par.chartSize Λ (8 * J) := by

  obtain ⟨par, le_threshold⟩ := exists_chartSize_pow_le two_le eight_le q f
  have one_le : 1 ≤ Λ := (one_le_logDegreeRootDiscr F).trans field_le
  have q_pos : 0 < q := finrank_pos.trans_le hd

  have le_B : 64 * ((N + q + 1) * (par.lastCoord + 1)) ≤ par.degreeUnit := by
    lia [degreeUnit]
  have B_le : par.degreeUnit ≤ par.chartSize := par.degreeUnit_le_chartSize
  have depth_le : 256 * (par.lastCoord + 1) ≤ par.chartSize := by
    nlinarith only [le_B, B_le, two_le, q_pos]

  have width_le : widthBound N f ≤ par.chartSize :=
    calc 5 * (f + 1) * N ^ 2
      _ ≤ par.degreeUnit * par.degreeUnit ^ 2 := by gcongr <;> lia
      _ ≤ par.chartSize := by grw [← pow_succ', par.pow_le_chartSize le_rfl]
  have two_lt : 2 < widthBound N f := by nlinarith only [two_le]
  set a := widthBound N f
  set n := par.lastCoord + 1
  let Y : ℝ := par.chartSize
  let d := finrank ℚ F
  have d_le_Y : d ≤ Y := Nat.cast_le.2 (by lia)
  have one_le_Y : 1 ≤ Y := d_le_Y.trans' (mod_cast finrank_pos)
  have mul_le {k} (le : k ≤ 2 ^ 40 * a * n) : Y ^ k * Λ ≤ J := by
    grw [← large, ← le_threshold, pow_le_pow_right₀ one_le_Y le, Nat.cast_pow]
  have Λ_le : Y * Λ ≤ J := by simpa using mul_le (k := 1) (by lia)
  have J_nonneg : 0 ≤ J := Λ_le.trans' (by positivity)

  let M := (2 + 3) ^ 2 * a * n
  have exponent_le : 2 ^ 35 * M + 2 ^ 21 * n ≤ 2 ^ 40 * a * n := by
    have le_mul : n ≤ a * n := Nat.le_mul_of_pos_left n two_lt.pos
    lia
  have degree_le := calc Y ^ (2 ^ 35 * M) * (1 + Real.log d) ^ (2 ^ 21 * n)
    _ ≤ Y ^ (2 ^ 35 * M) * Y ^ (2 ^ 21 * n) := by grw [one_add_log_finrank_le, d_le_Y]
    _ ≤ Y ^ (2 ^ 35 * M + 2 ^ 21 * n) * Λ := by grw [← one_le, pow_add, mul_one]
    _ ≤ J := mul_le exponent_le
    _ ≤ 8 * J := by linarith
  have error_le := calc Y ^ (2 ^ 13 * M) * (Λ + logDegreeRootDiscr F)
    _ ≤ 2 * (Y ^ (2 ^ 13 * M) * Λ) := by grw [field_le, mul_add, two_mul]
    _ ≤ 2 * J := by grw [mul_le (exponent_le.trans' (by lia))]
    _ ≤ 8 * J := by linarith
  exact ⟨par, Λ_le, inVanishingRange_top par.lastCoord.succ_pos depth_le ⟨two_lt, width_le⟩
    (hΛ := by linarith) degree_le error_le⟩

structure ApproximateRootBox (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (Λ : ℝ) extends AdelicBox F ι φ Λ where

  E : φ → Matrix ι ι (𝓞 F)

  g : Polynomial (𝓞 F)

  β : φ → F

  irreducible : Irreducible (g.map (algebraMap _ F))

  det_eq : ∀ c {R : Type} [CommRing R] (σ : 𝓞 F →+* R) (α : R),
    ((A c).map σ + α • (E c).map σ).det = σ (A c).det

  E_mem : ∀ c i l, E c i l ∈ logHouseBall ⊤ Λ

  coeff_mem : ∀ n, g.coeff n ∈ logHouseBall ⊤ Λ

  abs_le : ∀ w : Place F, w.abs (β (chart w)) ≤ Real.exp (w.arch * Λ)

namespace ApproximateRootBox

variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {Λ : ℝ}
  (𝓑 : ApproximateRootBox F ι φ Λ) {R R' : Type} [CommRing R] [CommRing R']

def forms (σ : 𝓞 F →+* R) (c : φ) (β : R) : Bool → Matrix ι ι R
  | false => (𝓑.A c).map σ + β • (𝓑.E c).map σ
  | true => 𝓑.g.eval₂ σ β • (𝓑.E c).map σ

def IsShort (t : ι → ℝ) (Y : Matrix ι ι F) : Prop :=
  ∀ (w : Place F) b i a,
    w.abs ((𝓑.forms (algebraMap _ F) (𝓑.chart w) (𝓑.β (𝓑.chart w)) b * Y) i a) ≤
    Real.exp (𝓑.side w i + w.arch * t a)

structure HasGoodReduction {K : Type} [Field K] (ψ : 𝓞 F →+* K) : Prop where
  degree_pos : 0 < (𝓑.g.map ψ).degree
  separable : (𝓑.g.map ψ).Separable
  det_ne : ∀ c, ψ (𝓑.A c).det ≠ 0

theorem map_forms (f : R →+* R') (σ : 𝓞 F →+* R) (c : φ) (β : R) (b : Bool) :
    (𝓑.forms σ c β b).map f = 𝓑.forms (f.comp σ) c (f β) b := by
  ext
  cases b <;> simp [forms, Polynomial.hom_eval₂]

theorem degree_pos : 0 < 𝓑.g.degree :=
  (Polynomial.degree_pos_of_irreducible 𝓑.irreducible).trans_le Polynomial.degree_map_le

def clearingLogSize (r : ℕ) (i : ι) : ℝ := (r : ℝ)⁻¹ * placeAverage (𝓑.side · i) + 2 * Λ

open Real in

theorem exists_pow_clearing_side (r : ℕ) (i : ι) : ∃ u : F, u ≠ 0 ∧
    ∀ w : Place F, w.abs u ≤ exp (w.arch * 𝓑.clearingLogSize r i - (r : ℝ)⁻¹ * 𝓑.side w i) := by

  have finiteArch := Place.hasFiniteSupport_arch (K := F)
  have finiteSide := 𝓑.toAdelicBox.hasFiniteSupport_side
  obtain ⟨T, finite, primes_le, outside⟩ := 𝓑.primes_le
  refine exists_ne_zero_abs_le_of_truncatedCount_le finite (by simp +contextual [outside]) ?_
  calc truncatedCount T + logDegreeRootDiscr F ≤ 2 * Λ := by grw [primes_le, 𝓑.field_le, two_mul]
    _ = placeAverage _ := by
      rw [placeAverage_sub, placeAverage_arch_mul, placeAverage_const_mul, clearingLogSize, add_sub_cancel_left]

variable [Fintype φ]

variable (ι φ) in

private inductive Coord
  | clearing (i : ι)
  | near (c : φ)
  | entry (l a : ι)

private def coordEquiv : (ι ⊕ φ ⊕ ι × ι) ≃ Coord ι φ where
  toFun
    | .inl i => .clearing i
    | .inr (.inl c) => .near c
    | .inr (.inr (l,a)) => .entry l a
  invFun
    | .clearing i => .inl i
    | .near c => .inr (.inl c)
    | .entry l a => .inr (.inr (l,a))
  left_inv := by rintro (i|c|⟨l,a⟩) <;> rfl
  right_inv := by intro p; cases p <;> rfl

private instance : Fintype (Coord ι φ) := .ofEquiv _ (coordEquiv (ι := ι) (φ := φ))

open Coord AuxiliaryParameters

variable {q invMargin : ℕ} (par : AuxiliaryParameters (Fintype.card ι) q invMargin)
  (hq : Fintype.card φ * 𝓑.g.natDegree ≤ q)
  (j o : ι) (t : ι → ℝ) (γ J : ℝ)

include hq in
private theorem natDegree_le : 𝓑.g.natDegree ≤ q :=
  have : Nonempty φ := ⟨𝓑.chart (.infinite (Classical.arbitrary _))⟩
  (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hq

private abbrev basis (x : Coord ι φ → R) : Matrix ι ι R := .of fun l a ↦ x (entry l a)

private abbrev boxChartFamily : ChartFamily (𝓞 F) (Coord ι φ ⊕ Fin 2) where
  ChartIndex := φ
  CoordIndex := Option ι ⊕ Bool × ι × ι
  coord c
    | .inl none => X (.inl (near c))
    | .inl (some i) => X (.inl (clearing i))
    | .inr (b, i, a) => X (.inl (clearing i)) ^ par.degreeUnit *
        (𝓑.forms C c (X (.inl (near c))) b * basis (X ∘ .inl) : Matrix ι ι _) i a
  coordWeight
    | .inl none => Λ
    | .inl (some i) => 𝓑.clearingLogSize par.degreeUnit i
    | .inr (_, i, a) => par.degreeUnit * 𝓑.clearingLogSize par.degreeUnit i + t a
  multiplier _ := ∏ i, X (.inl (clearing i)) ^ par.clearingExponent
  γ := -J

private abbrev atlas : Atlas (𝓞 F) (Coord ι φ) (Fin 2) where
  J := Unit
  den := ![(basis X).det, X (entry o j)]
  chartFamily _ := 𝓑.boxChartFamily par t J

variable (F φ) in

private abbrev slope (l : ι) : MvPolynomial (Coord ι φ ⊕ Fin 2) (𝓞 F) :=
  X (.inl (entry l j)) * X (.inr 1)

section Eval
variable (σ : 𝓞 F →+* R) (x : Coord ι φ ⊕ Fin 2 → R)

private theorem isPoint_atlas_iff : (atlas 𝓑 par j o t J).IsPoint σ x ↔
    (basis (x ∘ .inl)).det * x (.inr 0) = 1 ∧ x (.inl (entry o j)) * x (.inr 1) = 1 := by
  simp [Atlas.IsPoint, basis, eval₂_det_X]

private theorem eval₂_coord_inr (c : φ) (b : Bool) (i a : ι) :
    eval₂ σ x ((𝓑.boxChartFamily par t J).coord c (.inr (b, i, a))) =
      x (.inl (clearing i)) ^ par.degreeUnit *
        (𝓑.forms σ c (x (.inl (near c))) b * basis (x ∘ .inl)) i a := by
  simp only [← coe_eval₂Hom, map_mul, ← Matrix.map_apply (f := eval₂Hom σ x), Matrix.map_mul,
    map_forms]
  simp [basis, Matrix.map, -coe_eval₂Hom]

end Eval

omit [Fintype φ] in

private theorem clearingExponent_mul_sum_le :
    par.clearingExponent * ∑ i, (𝓑.clearingLogSize par.degreeUnit i + Λ) ≤
      (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) := by

  have Λ_nonneg := 𝓑.bound_nonneg
  calc _ = (par.degreeUnit + par.lastCoord) * logSize 𝓑.side +
          3 * ((Fintype.card ι * par.clearingExponent : ℕ) * Λ) := by
        simp [clearingLogSize, clearingExponent, Finset.sum_add_distrib, ← Finset.mul_sum]
        field [par.degreeUnit_pos.ne']
    _ ≤ _ := by grw [par.mul_clearingExponent_le]

section Point

variable {𝓑 j o t J} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (AlgebraicClosure (ZMod p)) S]
  {x : Coord ι φ ⊕ Fin 2 → WittVector p S} {Q : JetRing (AlgebraicClosure (ZMod p)) ι (par.lastCoord + 1)}

variable (𝓑) in

private theorem eventually_hasGoodReduction : ∀ᶠ p in Filter.atTop,
    ∀ (K : Type) [Field K] [CharP K p] (ψ : 𝓞 F →+* K), 𝓑.HasGoodReduction ψ := by

  obtain ⟨δ, δ_ne, u, v, bezout⟩ :
      ∃ δ ≠ 0, ∃ u v, u * 𝓑.g + v * 𝓑.g.derivative = Polynomial.C δ :=
    𝓑.g.exists_mul_add_mul_eq_C_of_isCoprime
      (by simpa [Polynomial.Separable] using 𝓑.irreducible.separable)
  have pos := 𝓑.degree_pos
  have lead_ne : 𝓑.g.leadingCoeff ≠ 0 := by simpa using Polynomial.ne_zero_of_degree_gt pos
  have det_ne (c) : (𝓑.A c).det ≠ 0 :=
    ne_zero_of_map ((RingHom.map_det ..).trans_ne (𝓑.det_ne c))
  filter_upwards [eventually_map_ne_zero lead_ne, eventually_map_ne_zero δ_ne,
    Filter.eventually_all.2 fun c ↦ eventually_map_ne_zero (det_ne c)]
    with p lead_ne δ_ne det_ne K _ _ ψ
  have bezout_map : u.map ψ * 𝓑.g.map ψ + v.map ψ * 𝓑.g.derivative.map ψ = .C (ψ δ) := by
    simpa using congrArg (Polynomial.map ψ) bezout
  exact
    { degree_pos := pos.trans_eq (𝓑.g.degree_map_eq_of_leadingCoeff_ne_zero ψ (lead_ne K ψ)).symm

      separable := ⟨(ψ δ)⁻¹ • u.map ψ, (ψ δ)⁻¹ • v.map ψ, by
        simp [← smul_add, bezout_map, Polynomial.smul_C, δ_ne K ψ]⟩
      det_ne c := det_ne c K ψ }

variable [CharP S p] {σ : 𝓞 F →+* WittVector p (AlgebraicClosure (ZMod p))}
  (good : 𝓑.HasGoodReduction (WittVector.constantCoeff.comp σ))
include good

omit [Fintype φ] in

private theorem exists_wittSizeLE {v : Valuation S NNReal}
    (c : φ) {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {β : WittVector p S} (hβ : v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) s β) (Y : Matrix ι ι (WittVector p S)) :
    ∃ α : (𝓑.g.map σ).rootSet (WittVector p ((AlgebraicClosure (ZMod p)))), ∀ ⦃r u i a⦄,
      (∀ b, v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) r (u * (𝓑.forms (baseChange S σ) c β b * Y) i a)) →
      v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (r + m * (𝓑.g.natDegree * s))
        (u * ((𝓑.forms σ c α false).map (WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S)) * Y) i a) := by

  obtain ⟨α, nearest⟩ := exists_root_wittSizeLE_sub_mul (f := 𝓑.g.map σ)
    Polynomial.natDegree_map_le (by simpa only [Polynomial.map_map] using good.degree_pos.ne')
    (by simpa only [Polynomial.map_map] using good.separable) hs hβ
  refine ⟨α, fun r u i a le ↦ ?_⟩
  let z := u * ((𝓑.E c).map (baseChange S σ) * Y) i a
  have error_le : v.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (r + m * (𝓑.g.natDegree * s))
      ((β - WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S) α.1) * z) :=
    nearest r z (by simpa [forms, z, Polynomial.eval₂_map, mul_left_comm u] using le true)
  have entry_eq : u * ((𝓑.forms σ c α false).map (WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S)) * Y) i a =
      u * (𝓑.forms (baseChange S σ) c β false * Y) i a -
        (β - WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S) α.1) * z := by
    rw [map_forms]
    simp [forms, z, add_mul]
    ring
  rw [entry_eq]
  exact ((le false).mono (le_add_of_nonneg_right (by positivity))).sub error_le

include hq in

private theorem clearsPoles_coeff_frameExpansion {P : ℝ}
    (gain : (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) + P ≤ -J)
    (balanced : ∀ c (α : (𝓑.g.map σ).rootSet (WittVector p ((AlgebraicClosure (ZMod p))))),
      par.IsBalanced p (frameExpansion 0 (𝓑.forms σ c α false)⁻¹ Q))
    {I : _ →₀ ℕ} (light : I.weight (coordWeight p _ t) ≤ P * p ^ par.lastCoord)
    (w : Valuation S NNReal) :
    (𝓑.boxChartFamily par t J).ClearsPoles (par.lastCoord + 1) par.chartDegree σ x w
      ((frameExpansion 0 (basis (x ∘ .inl)) Q).coeff I) := by

  intro c τ hτ s hs sizes
  let B := par.degreeUnit
  let m := par.lastCoord
  let e := par.clearingExponent
  let θ := 𝓑.clearingLogSize B
  let d := 𝓑.g.natDegree
  let Y := basis (x ∘ .inl)
  let u (i : ι) := x (.inl (clearing i))
  let β := x (.inl (near c))

  suffices ghostComponent m (∏ i, u i ^ e) * (frameExpansion 0 Y Q).coeff I ∈
      w.ball ((AlgebraicClosure (ZMod p))) ((τ * -J + par.chartDegree * s) * p ^ m) by simpa

  have near_le : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (τ * Λ + s) β := by simpa using sizes (.inl none)
  have form_le (b i a) : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (τ * (B * θ i + t a) + s)
      (u i ^ B * (𝓑.forms (baseChange S σ) c β b * Y) i a) :=
    𝓑.eval₂_coord_inr par t J _ x c b i a ▸ sizes (.inr (b, i, a))
  have clearing_le (i) : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (τ * (θ i + Λ) + s) (u i) :=
    .mono (by simpa using sizes (.inl i)) (by grw [← 𝓑.bound_nonneg, add_zero])

  have nonneg : 0 ≤ τ * Λ + s := by positivity [𝓑.bound_nonneg]
  obtain ⟨α, nearest⟩ := exists_wittSizeLE good c nonneg near_le Y
  let M := 𝓑.forms σ c α false
  let G := M.map (WittVector.map (algebraMap ((AlgebraicClosure (ZMod p))) S)) * Y
  have degree_le : m * d + 1 ≤ B := by
    grw [show d ≤ q from 𝓑.natDegree_le hq]
    lia [AuxiliaryParameters.degreeUnit]
  have loss_le : m * (d * (τ * Λ + s)) + s ≤ B * (τ * Λ + s) :=
    calc _ ≤ (m * d + 1 : ℕ) * (τ * Λ + s) := by
          push_cast
          linarith [mul_nonneg hτ 𝓑.bound_nonneg]
      _ ≤ B * (τ * Λ + s) := by grw [degree_le]
  have value_le (i a) : w.WittSizeLE ((AlgebraicClosure (ZMod p))) (m + 1) (B * (τ * (θ i + Λ) + s) + τ * t a)
      (u i ^ B * G i a) :=
    (nearest (form_le · i a)).mono (by linarith only [loss_le])

  have unit : IsUnit M.det := WittVector.isUnit_of_coeff_zero_ne_zero _ <| by
    simpa only [M, forms, 𝓑.det_eq] using! good.det_ne c
  have expansion_eq : frameExpansion 0 Y Q = frameExpansion 0 G (frameExpansion 0 M⁻¹ Q) := by
    simp [G, frameExpansion_frameExpansion, ← Matrix.mul_assoc, ← Matrix.map_mul,
      M.nonsing_inv_mul unit]
  let multiplierSize := e * ∑ i, (τ * (θ i + Λ) + s)
  let cost := I.weight (coordWeight p _ fun a ↦ τ * t a)
  have cleared : ghostComponent m (∏ i, u i ^ e) * (frameExpansion 0 Y Q).coeff I ∈
      w.ball ((AlgebraicClosure (ZMod p))) (multiplierSize * p ^ m + cost) := by
    rw [expansion_eq]
    exact ghostComponent_mul_coeff_frameExpansion_mem par.degreeUnit_pos.ne' (balanced c α).le
      clearing_le value_le I

  have multiplier_le : multiplierSize ≤
      τ * ((B + m) * logSize 𝓑.side + 3 * (par.chartSize * Λ)) + par.chartDegree * s :=
    calc multiplierSize = τ * (e * ∑ i, (θ i + Λ)) + (Fintype.card ι * e : ℕ) * s := by
          simp [multiplierSize, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          grw [par.mul_clearingExponent_le, Nat.le_self_pow two_ne_zero par.chartSize,
            𝓑.clearingExponent_mul_sum_le]
  have cost_le : cost ≤ τ * (P * p ^ m) :=
    (weight_coordWeight_map (.mulLeft τ) t I).trans_le (mul_le_mul_of_nonneg_left light hτ)
  have size_le : multiplierSize * p ^ m + cost ≤ (τ * -J + par.chartDegree * s) * p ^ m := by
    linear_combination (p : ℝ) ^ m * multiplier_le + cost_le + (p : ℝ) ^ m * τ * gain
  exact Valuation.ball_mono size_le cleared

end Point

include hq in
variable {j o t γ J} in

private theorem exists_forall_slope_le_one (hγ : 0 ≤ γ) (t_le : |t j| ≤ J)
    (gap : ∀ b ≠ j, t j + γ ≤ t b)
    (gain : (par.degreeUnit + par.lastCoord) * logSize 𝓑.side + 3 * (par.chartSize * Λ) +
      par.lightCutoff (∑ a, t a) γ J ≤ -J) :
    ∃ p₀, ∀ 𝒯 : (atlas 𝓑 par j o t J).VanishingChain (par.lastCoord + 1) 2 par.chartDegree,
      p₀ < 𝒯.p → ∀ w ∈ 𝒯.T 1, ∀ l,
        w.v ((𝒯.value (slope F φ j l)).coeff 0) ≤ 1 := by

  obtain ⟨p₀, reduction⟩ := 𝓑.eventually_hasGoodReduction.exists_forall_of_atTop
  refine ⟨max p₀ par.chartDegree, fun 𝒯 large w hw l ↦ ?_⟩
  obtain ⟨p₀_lt, hp⟩ := max_lt_iff.1 large
  have good : 𝓑.HasGoodReduction (WittVector.constantCoeff.comp 𝒯.σ) :=
    reduction _ p₀_lt.le _ _

  let roots := (𝓑.g.map 𝒯.σ).rootSet (WittVector 𝒯.p (AlgebraicClosure (ZMod 𝒯.p)))
  have card_le : Fintype.card φ * roots.ncard ≤ q := by
    grw [Polynomial.ncard_rootSet_le, Polynomial.natDegree_map_le, hq]
  let frameInv : Option (φ × roots) → Matrix ι ι (WittVector 𝒯.p (AlgebraicClosure (ZMod 𝒯.p)))
    | none => 1
    | some (c, α) => (𝓑.forms 𝒯.σ c α false)⁻¹
  obtain ⟨Q, ne_zero, in_frames⟩ := par.exists_isBalanced (by simpa) frameInv
  have balanced : par.IsBalanced 𝒯.p Q := by
    simpa [frameInv, frameExpansion_one] using in_frames none
  let Y := basis (𝒯.x ∘ .inl)
  let QY := frameExpansion 0 Y Q

  have linear (i a) : (Y i a).IsIsobaricBelow (valuesWeightLE (par.lastCoord + 1) 𝒯.x) _ 1 :=
    isIsobaricBelow_valuesWeightLE _ 𝒯.x _
  let k := Fintype.card ι * (par.degreeUnit * 𝒯.p ^ par.lastCoord)
  have total : Q ∈ totalWeightLE 𝒯.p _ _ k := mem_totalWeightLE_of_multidegree_le balanced.le
  have k_le : k • 1 ≤ par.chartDegree * 𝒯.p ^ par.lastCoord := by
    grw [← par.eliminationDegree_add_mul_le]
    lia
  have bounded (I) : QY.coeff I ∈ valuesDegreeLE (par.lastCoord + 1) par.chartDegree 𝒯.x :=
    valuesWeightLE_mono k_le <|
      coeff_frameExpansion_mem valuesWeightLE_mono zero_le_one total (fun _ ↦ .zero) linear I

  have tiny (I) (light : I.weight (coordWeight 𝒯.p _ t) ≤
        par.lightCutoff (∑ a, t a) γ J * 𝒯.p ^ par.lastCoord) :
      QY.coeff I ∈ w.decayGE par.chartDegree :=
    (𝒯.cleared () 0 _ (bounded I) fun w' _ ↦ clearsPoles_coeff_frameExpansion par hq good gain
      (fun c α ↦ in_frames (some (c, α))) light w'.v).1 w hw

  let u := 𝒯.x (.inr 1)
  obtain ⟨det_inverse, entry_inverse⟩ : Y.det * 𝒯.x (.inr 0) = 1 ∧ Y o j * u = 1 :=
    (isPoint_atlas_iff ..).1 𝒯.isPoint
  have det_large : Real.exp (-w.bound) ≤ w.v (Y.det.coeff 0) :=
    (w.le _).exp_neg_le_of_mul_eq_one det_inverse
  have integral : w.v ((Y l j * u).coeff 0) ≤ 1 :=
    slope_le_one balanced hγ t_le gap w.bound.coe_nonneg (hV := fun _ _ ↦ w.le _) det_large tiny hp
      ne_zero entry_inverse (hu := w.le _) l
  simpa only [eval₂_mul, eval₂_X] using! integral

omit [Fintype φ] in

private theorem forms_mem {σ : Type} (c : φ) (β : σ) (b : Bool) (i l : ι) :
    𝓑.forms C c (X β) b i l ∈ smallPolysOver (1 + 2 * 𝓑.g.natDegree + 2) (logHouseBall ⊤ Λ) σ := by

  have const {a} (ha : a ∈ logHouseBall (⊤ : Subring (𝓞 F)) Λ) (s) :
      C a ∈ smallPolysOver (s + 1) (logHouseBall ⊤ Λ) σ :=
    C_mem_smallPolyValues (mem_smallPolyValues_self s.succ_pos ha)
  cases b with
  | false =>
    have term_mem : X β * C (𝓑.E c i l) ∈ smallPolysOver 2 (logHouseBall ⊤ Λ) σ :=
      mul_mem_smallPolyValues_add (X_mem_smallPolysOver β) (const (𝓑.E_mem ..) 0)
    exact add_mem_smallPolyValues_of_lt (const (𝓑.A_mem ..) 0) term_mem (by omega)
  | true =>
    have value_mem :
        𝓑.g.eval₂ C (X β) ∈ smallPolysOver (1 + 2 * 𝓑.g.natDegree) (logHouseBall ⊤ Λ) σ :=
      map_mem_smallPolyValues (Polynomial.eval₂RingHom C (X β)) (by simp +contextual [Set.MapsTo])
        (polynomial_mem_smallPolyValues_of_coeff le_rfl
          fun n => mem_smallPolyValues_self le_rfl (𝓑.coeff_mem n))
    exact mul_mem_smallPolyValues_add value_mem (const (𝓑.E_mem ..) 1)

private theorem width_atlas_add_le [Nontrivial ι] :
    (atlas 𝓑 par j o t J).width + 2 * Fintype.card ι + 3 ≤
      widthBound (Fintype.card ι) (Fintype.card φ) := by

  let N := Fintype.card ι
  let f := Fintype.card φ
  have two_le : 2 ≤ N := Fintype.one_lt_card
  calc _ = N ^ 2 + 3 * N + 8 + f * (2 * N ^ 2 + N + 4) := by
        simp [Atlas.width, ← Fintype.card_congr (coordEquiv (ι := ι) (φ := φ))]
        ring
    _ ≤ 5 * N ^ 2 + f * (5 * N ^ 2) := by gcongr <;> nlinarith
    _ = 5 * (f + 1) * N ^ 2 := by ring

include hq in

private theorem sizeLE_atlas :
    (atlas 𝓑 par j o t J).SizeLE par.chartSize (logHouseBall ⊤ Λ) := by

  let B := par.degreeUnit
  let N := Fintype.card ι
  let d := 𝓑.g.natDegree
  let e := par.clearingExponent
  let coeffs := (⊤ : Subring (𝓞 F)).logHouseBall Λ
  have det_mem : (atlas 𝓑 par j o t J).den 0 ∈
      smallPolysOver (N * (1 + N)) coeffs (Coord ι φ) :=
    det_mem_smallPolyValues_of_le (fun _ _ ↦ X_mem_smallPolysOver _) le_rfl

  have value_mem (c b i a) : (𝓑.boxChartFamily par t J).coord c (.inr (b, i, a)) ∈
      smallPolysOver (B + (1 + 2 * d + 2 + 1 + N)) coeffs (Coord ι φ ⊕ Fin 2) :=
    mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver _ B)
      (mul_apply_mem_smallPolyValues_add (𝓑.forms_mem c _ b)
        (fun _ _ ↦ X_mem_smallPolysOver _) i a)
  have mult_mem : ∏ i, X (.inl (clearing i)) ^ e ∈
      smallPolysOver (N * e) coeffs (Coord ι φ ⊕ Fin 2) :=
    prod_mem_smallPolyValues_mul fun _ _ ↦ X_pow_mem_smallPolysOver _ e

  have le_B : 64 * (N + d + 1) ≤ B := by lia [AuxiliaryParameters.degreeUnit, 𝓑.natDegree_le hq]
  have mem_of_le {σ : Type} {s f} (hf : f ∈ smallPolysOver s coeffs σ)
      (hs : s ≤ B ^ 2 := by nlinarith only [le_B]) :
      f ∈ smallPolysOver par.chartSize coeffs σ :=
    smallPolysOver_mono (hs.trans (par.pow_le_chartSize (by omega))) subset_rfl hf
  exact
    { den
        | 0 => mem_of_le det_mem
        | 1 => mem_of_le (X_mem_smallPolysOver _)
      coord
        | _, _, .inl none | _, _, .inl (some _) => mem_of_le (X_mem_smallPolysOver _)
        | _, c, .inr (b, i, a) => mem_of_le (value_mem c b i a)
      mult _ _ := smallPolysOver_mono par.mul_clearingExponent_le subset_rfl mult_mem }

variable {𝓑 t J} in

private theorem abs_coordWeight_le (t_le : ∀ a, |t a| ≤ J) (Λ_le : par.degreeUnit * Λ ≤ J)
    (side_le : logSize 𝓑.side ≤ 2 * J) (l) :
    |(𝓑.boxChartFamily par t J).coordWeight l| ≤ 8 * J := by

  let B : ℝ := par.degreeUnit
  let θ := 𝓑.clearingLogSize par.degreeUnit
  have one_le : 1 ≤ B := Nat.one_le_cast.2 par.degreeUnit_pos
  have Λ_nonneg := 𝓑.bound_nonneg
  have mean_nonneg (i) : 0 ≤ placeAverage (𝓑.side · i) := placeAverage_nonneg (𝓑.side_nonneg · i)
  have θ_nonneg (i) : 0 ≤ θ i := by
    unfold θ clearingLogSize
    positivity [mean_nonneg i]
  have θ_le (i) : B * θ i ≤ 4 * J :=
    calc _ = placeAverage (𝓑.side · i) + 2 * (B * Λ) := by
          unfold θ clearingLogSize B at *
          field
      _ ≤ _ := by linarith [Finset.single_le_sum (fun i _ ↦ mean_nonneg i) (Finset.mem_univ i)]
  have le_mul (i) : θ i ≤ B * θ i := le_mul_of_one_le_left (θ_nonneg i) one_le
  exact match l with
    | .inl none => show |Λ| ≤ 8 * J by grind [le_mul_of_one_le_left Λ_nonneg one_le]
    | .inl (some i) => show |θ i| ≤ 8 * J by grind [le_mul i, θ_le i]
    | .inr (_, i, a) => show |B * θ i + t a| ≤ 8 * J by grind [le_mul i, θ_le i, t_le a]

open Matrix

variable {𝓑 j o t γ J} {Y : Matrix ι ι F} (hY : Y.det ≠ 0)
    (β_le : ∀ c, absLogHeight₁ (𝓑.β c) ≤ 8 * J)
  (Y_le : ∀ l a, absLogHeight₁ (Y l a) ≤ 8 * J) (short : 𝓑.IsShort t Y)
include hY β_le Y_le short

private theorem exists_hasLargeMultipliers_atlas (ho : Y o j ≠ 0)
    (t_le : ∀ a, |t a| ≤ J) (Λ_le : par.degreeUnit * Λ ≤ J)
    (side_le : logSize 𝓑.side ≤ 2 * J) :
    ∃ x, basis (x ∘ .inl) = Y ∧ (atlas 𝓑 par j o t J).HasLargeMultipliers (.top F) (8 * J) J x := by
  choose u hu u_le using 𝓑.exists_pow_clearing_side par.degreeUnit
  let θ := 𝓑.clearingLogSize par.degreeUnit
  let x : Coord ι φ ⊕ Fin 2 → F
    | .inl (clearing i) => u i
    | .inl (near c) => 𝓑.β c
    | .inl (entry l a) => Y l a
    | .inr i => ![Y.det, Y o j]⁻¹ i
  have weight_le := abs_coordWeight_le par t_le Λ_le side_le

  have integral (i) (w : Place F) : w.abs (u i) ≤ Real.exp (w.arch * θ i) := by
    grw [u_le, ← 𝓑.side_nonneg, mul_zero, sub_zero]
  have height_le : ∀ c, absLogHeight₁ (x (.inl c)) ≤ 8 * J
    | clearing i => (absLogHeight₁_le_abs_of_abs_le (integral i)).trans (weight_le (.inl i))
    | near c => β_le c
    | entry l a => Y_le l a

  have coord_le (w : Place F) :
      ∀ l, w.abs (aeval x ((𝓑.boxChartFamily par t J).coord (𝓑.chart w) l)) ≤
        Real.exp (w.arch * (𝓑.boxChartFamily par t J).coordWeight l)
    | .inl none => by simpa using 𝓑.abs_le w
    | .inl (some i) => by simpa using integral i w
    | .inr (b, i, a) => by

      rw [aeval_def, eval₂_coord_inr, map_mul, map_pow]
      calc _ ≤ Real.exp (w.arch * θ i - (par.degreeUnit : ℝ)⁻¹ * 𝓑.side w i) ^ par.degreeUnit *
            Real.exp (𝓑.side w i + w.arch * t a) := by
            gcongr
            · exact u_le i w
            · exact short w b i a
        _ = _ := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            exact congrArg _ (by field [par.degreeUnit_pos.ne'])

  let μ (w) := aeval x ((𝓑.boxChartFamily par t J).multiplier (𝓑.chart w))
  have ne_zero (w) : μ w ≠ 0 := by simp [μ, x, Finset.prod_eq_zero_iff, hu]
  have le_mean : -J + J ≤ placeAverage fun w ↦ Real.log (w.abs (μ w)) := by
    dsimp only [μ]
    rw [placeAverage_log_abs, neg_add_cancel]
  exact ⟨x, rfl,
    { isPoint := (isPoint_atlas_iff ..).2 ⟨mul_inv_cancel₀ hY, mul_inv_cancel₀ ho⟩
      height_le
      abs_coordWeight_le _ := weight_le
      abs_γ_le _ := show |-J| ≤ 8 * J by grind [t_le j]
      exists_chart _ :=
        ⟨𝓑.chart, fun w l ↦ OrderWithModulus.isNear_top (coord_le w l), ne_zero, le_mean⟩ }⟩

include hq in

theorem height_col_le_of_gap [HasSmallInterpolants F] [Nontrivial ι] (hd : finrank ℚ F ≤ q)
    (eight_le : 8 ≤ invMargin)
    (t_le : ∀ a, |t a| ≤ J) (hγ : 0 ≤ γ) (gap : ∀ b ≠ j, t j + γ ≤ t b)
    (large : heightThreshold (Fintype.card ι) q invMargin (Fintype.card φ) * Λ ≤ J)
    (V_le : logSize 𝓑.side ≤ 2 * J)
    (volume : (2 * Fintype.card ι + 1 / 8) * J ≤
      (invMargin + 1) * (γ - logSize 𝓑.side - ∑ a, t a)) :
    q * invMargin * absLogHeight (Y.col j) ≤ J := by
  have Λ_nonneg := 𝓑.bound_nonneg

  have frames_le : Fintype.card φ ≤ q :=
    hq.trans' (Nat.le_mul_of_pos_right _ (𝓑.g.natDegree_pos_iff_degree_pos.2 𝓑.degree_pos))
  obtain ⟨par, Λ_le : par.chartSize * Λ ≤ J, range⟩ :=
    exists_inVanishingRange Fintype.one_lt_card eight_le hd frames_le 𝓑.field_le large

  obtain ⟨b, ne⟩ := exists_ne j
  have γ_le : γ ≤ 2 * J := by grind [gap b ne, t_le j, t_le b]
  have J_nonneg : 0 ≤ J := by linarith

  let multiplierSize := (par.degreeUnit + par.lastCoord) * logSize 𝓑.side
  let cutoff := par.lightCutoff (∑ a, t a) γ J
  have comparison : multiplierSize + cutoff ≤ -4 * J :=
    par.add_lightCutoff_le J_nonneg V_le γ_le volume
  have gain : multiplierSize + 3 * (par.chartSize * Λ) + cutoff ≤ -J := by linarith

  obtain ⟨o, ho⟩ : ∃ o, Y o j ≠ 0 := not_forall.1 (mt (det_eq_zero_of_column_eq_zero j) hY)
  obtain ⟨p₀, integral⟩ := 𝓑.exists_forall_slope_le_one par hq (o := o) hγ (t_le j) gap gain

  obtain ⟨x, rfl, gains : (atlas 𝓑 par j o t J).HasLargeMultipliers _ (8 * J) J x⟩ :=
    exists_hasLargeMultipliers_atlas par hY β_le Y_le short ho t_le
      (Λ_le := by grw [par.degreeUnit_le_chartSize, Λ_le]) V_le
  let g := 8 * J / par.chartSize ^ 2
  have add_le : q * invMargin * g + g ≤ J := by
    have le_sq : 8 * (q * invMargin + 1) ≤ par.chartSize ^ 2 := by
      grw [← Nat.le_self_pow two_ne_zero, ← par.degreeUnit_le_chartSize]
      lia [degreeUnit]
    unfold g
    grw [← Nat.cast_pow, ← le_sq]
    exact le_of_eq (by push_cast; field)
  have surplus_le : g ≤ J := le_of_add_le_of_nonneg_right add_le (by positivity)

  have slope_mem (l) : slope F φ j l ∈ smallPolysOver par.chartSize (logHouseBall ⊤ Λ) _ :=
    smallPolysOver_mono (show 1 + 1 ≤ _ by linarith [range.mul_depth_le]) subset_rfl
      (mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) (X_mem_smallPolysOver _))
  have slopes_lt : affineAbsLogHeight (fun l ↦ aeval x (slope F φ j l)) < g :=
    Atlas.affineAbsLogHeight_lt range (sizeLE_atlas 𝓑 par hq j o t J) (width_atlas_add_le ..)
      (gains.mono le_rfl surplus_le) slope_mem integral
  have ne_zero : x (.inr 1) ≠ 0 := right_ne_zero_of_mul_eq_one (gains.isPoint 1)
  have col_eq : absLogHeight ((basis (x ∘ .inl)).col j) =
      absLogHeight fun l ↦ aeval x (slope F φ j l) := by
    rw [← absLogHeight_const_mul _ ne_zero]
    simp [mul_comm]
  calc _ ≤ q * invMargin * g := by grw [col_eq, absLogHeight_le_affineAbsLogHeight, slopes_lt]
    _ ≤ J := le_of_add_le_of_nonneg_left add_le (by positivity)

end ApproximateRootBox

end Subspace
