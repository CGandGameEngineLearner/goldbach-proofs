import New.Congruences.FirstOrder.RitterWeissUnitRank
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! # Archimedean and finite coordinates on the smoothed S-unit group

Subtracting the mean at the infinite places makes the archimedean component
have sum zero, while retaining all finite valuations. On ordinary integral
units the centered logarithm equals the Dirichlet logarithm. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open IsDedekindDomain.HeightOneSpectrum WithZero LinearMap
open scoped TensorProduct Classical

variable {K : Type} [Field K] [NumberField K] (B : Finset (FinPlace K)) (T : Set (FinPlace K))
local notation "U" => New.BrumerStark.sUnits K B T
local notation "arch" => InfinitePlace K

private def unitArchLog : Additive Kˣ →+ (arch → ℝ) where
  toFun x v := (v.mult : ℝ) * Real.log (v (x.toMul : K))
  map_zero' := by ext; simp
  map_add' x y := by
    funext v
    simp only [toMul_add, Units.val_mul, map_mul, Pi.add_apply]
    rw [Real.log_mul (InfinitePlace.pos_iff.mpr x.toMul.ne_zero).ne' (InfinitePlace.pos_iff.mpr y.toMul.ne_zero).ne', mul_add]

private def unitArchCenter : (arch → ℝ) →ₗ[ℝ] (arch → ℝ) where
  toFun x v := x v - (∑ u, x u) / Fintype.card arch
  map_add' x y := by ext; simp [Finset.sum_add_distrib]; ring
  map_smul' c x := by ext; simp [← Finset.mul_sum]; ring

private def unitFiniteLogs : Additive Kˣ →+ (B → ℝ) where
  toFun x w := (log (w.val.valuation K (x.toMul : K)) : ℤ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [log_mul]

private def forgetSmoothed : U →+ Additive Kˣ :=
  ((New.BrumerStark.smoothUnits K T).subtype.toAdditive).comp (New.BrumerStark.sUnits K B T).subtype

/-- Full finite valuations and the centered archimedean logarithms in
Dirichlet's independent coordinates. -/
def smoothedUnitLog : U →ₗ[ℤ] ((B → ℝ) × logSpace K) :=
  let res : (arch → ℝ) →ₗ[ℝ] logSpace K := LinearMap.funLeft ℝ ℝ Subtype.val
  let archLog := ((res ∘ₗ unitArchCenter).toAddMonoidHom.comp unitArchLog).comp (forgetSmoothed B T)
  (((unitFiniteLogs B).comp (forgetSmoothed B T)).prod archLog).toIntLinearMap

private def integralSUnit (u : (𝓞 K)ˣ) : (B : Set (FinPlace K)).unit K :=
  ⟨Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u, fun v _ ↦ by
    rw [← valuationOfNeZero_eq, valuation_of_unit_eq, WithZero.coe_one]⟩

private theorem log_of_integral_power (u : (𝓞 K)ˣ) (n : ℕ) (y : U)
    (hy : y.val.toMul.val = (integralSUnit B u).val ^ n) :
    smoothedUnitLog B T y = (0, (n : ℝ) • logEmbedding K (Additive.ofMul u)) := by
  have hval (w : FinPlace K) : w.valuation K ((integralSUnit B u).val : K) = 1 := by
    change w.valuation K ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u : Kˣ) : K) = 1
    rw [← valuationOfNeZero_eq, valuation_of_unit_eq, WithZero.coe_one]
  have hlog : unitArchLog (Additive.ofMul ((integralSUnit B u).val ^ n)) =
      (n : ℝ) • unitArchLog (Additive.ofMul (integralSUnit B u).val) := by
    rw [ofMul_pow, map_nsmul, Nat.cast_smul_eq_nsmul]
  have hs : ∑ v, unitArchLog (Additive.ofMul (integralSUnit B u).val) v = 0 :=
    sum_mult_mul_log u
  apply Prod.ext
  · funext w
    change ((log (w.val.valuation K (y.val.toMul.val : K)) : ℤ) : ℝ) = 0
    rw [hy, Units.val_pow_eq_pow_val, map_pow, hval, one_pow, log_one, Int.cast_zero]
  · funext w
    change unitArchCenter (unitArchLog (Additive.ofMul y.val.toMul.val)) w.val = _
    rw [hy, hlog, map_smul]
    simp only [Pi.smul_apply, unitArchCenter, coe_mk, AddHom.coe_mk, hs, zero_div, sub_zero]
    rfl

/-- The integral units already span all the independent archimedean
directions inside the image after smoothing and extension to the reals. -/
theorem smoothedUnitLog_range_arch (hBT : Disjoint (B : Set (FinPlace K)) T) (hT : T.Finite)
    (a : logSpace K) :
    (0, a) ∈ range ((smoothedUnitLog B T).liftBaseChange ℝ) := by
  let f := (smoothedUnitLog B T).liftBaseChange ℝ
  let j := LinearMap.inr ℝ (B → ℝ) (logSpace K)
  suffices h : ⊤ ≤ f.range.comap j from h (Submodule.mem_top (x := a))
  rw [← unitLattice_span_eq_top K, Submodule.span_le]
  rintro _ ⟨x, -, rfl⟩
  obtain ⟨n, hn, hp⟩ := exists_smoothed_power B T hBT hT
  obtain ⟨y, hy⟩ := hp (integralSUnit B x.toMul)
  refine ⟨(n : ℝ)⁻¹ ⊗ₜ[ℤ] y, ?_⟩
  change (smoothedUnitLog B T).liftBaseChange ℝ _ = (0, logEmbedding K x)
  rw [liftBaseChange_tmul, log_of_integral_power B T x.toMul n y hy]
  simp [inv_smul_smul₀ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')]

private theorem smoothedUnitLog_finite_basis (hBT : Disjoint (B : Set (FinPlace K)) T) (hT : T.Finite)
    (i : B) : ∃ x : ℝ ⊗[ℤ] U, ((smoothedUnitLog B T).liftBaseChange ℝ x).1 = Pi.single i 1 := by
  obtain ⟨c, hc, lifts⟩ := New.exists_valuation_eq_exp_mul B.finite_toSet
  obtain ⟨u, hu⟩ := lifts (Pi.single i 1)
  obtain ⟨n, hn, powers⟩ := exists_smoothed_power B T hBT hT
  obtain ⟨y, hy⟩ := powers u
  have hnc : ((n : ℝ) * c) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hc)
  refine ⟨((n : ℝ) * c)⁻¹ ⊗ₜ[ℤ] y, ?_⟩
  funext w
  rw [liftBaseChange_tmul]
  change ((n : ℝ) * c)⁻¹ * (log (w.val.valuation K (y.val.toMul.val : K)) : ℤ) = _
  rw [hy, Units.val_pow_eq_pow_val, map_pow, log_pow, hu w, log_exp]
  by_cases h : w = i
  · subst w
    simp only [Pi.single_eq_same, mul_one, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact inv_mul_cancel₀ hnc
  · simp [Pi.single_eq_of_ne h]

/-- The actual real logarithm of the smoothed S-units covers every finite
valuation direction and every independent archimedean logarithm. -/
theorem smoothedUnitLog_surjective (hBT : Disjoint (B : Set (FinPlace K)) T) (hT : T.Finite) :
    Function.Surjective ((smoothedUnitLog B T).liftBaseChange ℝ) := by
  let f := (smoothedUnitLog B T).liftBaseChange ℝ
  let g := (LinearMap.fst ℝ (B → ℝ) (logSpace K)).comp f
  have hg : Function.Surjective g := by
    rw [← range_eq_top, eq_top_iff, ← (Pi.basisFun ℝ B).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact smoothedUnitLog_finite_basis B T hBT hT i
  rintro ⟨v, a⟩
  obtain ⟨x, hx⟩ := hg v
  obtain ⟨y, hy⟩ := smoothedUnitLog_range_arch B T hBT hT (a - (f x).2)
  refine ⟨x + y, ?_⟩
  change f (x + y) = _
  rw [map_add, show f y = _ from hy]
  exact Prod.ext (add_zero _ |>.trans hx) (add_sub_cancel _ _)


/-- The regulator is an isomorphism on real tensors whenever smoothing kills
torsion. Its domain is the Selmer caller's smoothed group. -/
def smoothedUnitLogEquiv (hBT : Disjoint (B : Set (FinPlace K)) T) (hT : T.Finite)
    (hfree : Module.Free ℤ U) :
    (ℝ ⊗[ℤ] U) ≃ₗ[ℝ] ((B → ℝ) × logSpace K) := by
  have := finite_smoothed_sUnits B T
  have hdim : Module.finrank ℝ (ℝ ⊗[ℤ] U) = Module.finrank ℝ ((B → ℝ) × logSpace K) := by
    rw [Module.finrank_baseChange, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      NumberField.Units.finrank_eq_rank, NumberField.Units.rank, Fintype.card_coe]
    have h := finrank_smoothed_sUnits B T hBT hT
    have hpos : 0 < Fintype.card arch := Fintype.card_pos
    omega
  have hs := smoothedUnitLog_surjective B T hBT hT
  exact LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩


end New.OddPart.RitterWeiss.Tate
