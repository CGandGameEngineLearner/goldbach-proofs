import Lib.GroupScheme.Tate.ScaledLogarithm
import Mathlib

/-!
# Integrality and reduction of the scaled logarithm, in norm form (node H1.C3b-2a)

Source: `h1-full-proof-audit.md`, §3, lines 114–131: "Multiplication by pi is pi0 times an
integral invertible companion matrix plus an integral nonlinear part. ... This proves integrality
of the scaled exponential and logarithm. Their exact reduced relation is (3) ... modulo the
maximal ideal".

The file `Lib.GroupScheme.Tate.ScaledLogarithm` proves these lines for a commutative ring `O`, an
element `π0` of its Jacobson radical and a ring homomorphism `φ : O →+* K`. This file restates
the result for a field `K` with an ultrametric norm, where `O` is the closed unit ball of `K`:
integrality becomes "norm `≤ 1`" and congruence modulo `π0` becomes "norm of the difference
`≤ ‖π0‖`".

## Main results

* `unitBall`: the closed unit ball of an ultrametric normed field, as a subring.
* `mem_jacobson_of_norm_lt_one`: an element of the unit ball of norm `< 1` is in the Jacobson
  radical of the unit ball.
* `liftScalar`, `liftSeries`, `liftMatrix`: an element, a power series, a matrix with entries of
  norm `≤ 1`, seen over the unit ball.
* `norm_coeff_logarithm`: if `M` is a matrix with entries of norm `≤ 1` that maps the vectors
  with entries of norm `≤ 1` onto themselves, `N'` is a family of series with coefficients of
  norm `≤ 1` and no terms of degree `≤ 1`, `0 < ‖π0‖ < 1`, and `L` is a logarithm of
  `P = π0 · (M X + N')`, then every coefficient of `L` has norm `≤ 1`, and in degree `≥ 2` the
  coefficient vector of `L` is within `‖π0‖` of the solution `v` of `M v = coeff N'`.
-/

open MvPowerSeries Matrix

namespace Tate.NormedLogarithm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! ### The closed unit ball -/

variable (K) in
/-- The closed unit ball `{x | ‖x‖ ≤ 1}` of a field with an ultrametric norm, as a subring. -/
def unitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx
  one_mem' := by
    change ‖(1 : K)‖ ≤ 1
    rw [norm_one]
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by
    change ‖(0 : K)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  neg_mem' {x} hx := by
    change ‖-x‖ ≤ 1
    rwa [norm_neg]

/-- An element of `K` is in the unit ball if and only if its norm is `≤ 1`. -/
theorem mem_unitBall {x : K} : x ∈ unitBall K ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- An element of the unit ball of norm `< 1` is in the Jacobson radical of the unit ball: for
every `y` in the ball, `x * y + 1` has norm `1`, so its inverse in `K` is in the ball. -/
theorem mem_jacobson_of_norm_lt_one {x : unitBall K} (hx : ‖(x : K)‖ < 1) :
    x ∈ Ideal.jacobson (⊥ : Ideal (unitBall K)) := by
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  intro y
  have hxy : ‖(x : K) * y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) y.2).trans_lt hx
  have hge : 1 ≤ ‖(x : K) * y + 1‖ := by
    by_contra hlt
    have h1 : ‖(1 : K)‖ ≤ max ‖(x : K) * y + 1‖ ‖-((x : K) * y)‖ := by
      have := IsUltrametricDist.norm_add_le_max ((x : K) * y + 1) (-((x : K) * y))
      rwa [add_neg_cancel_comm] at this
    rw [norm_one, norm_neg] at h1
    exact absurd h1 (not_le.mpr (max_lt (not_le.mp hlt) hxy))
  have hne : (x : K) * y + 1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hge
    exact absurd hge (by norm_num)
  have hinv : ((x : K) * y + 1)⁻¹ ∈ unitBall K := by
    rw [mem_unitBall, norm_inv]
    exact inv_le_one_of_one_le₀ hge
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩

/-! ### Lifts to the unit ball -/

/-- An element of `K` seen in the unit ball: itself if its norm is `≤ 1`, and `0` otherwise. -/
noncomputable def liftScalar (c : K) : unitBall K :=
  if h : ‖c‖ ≤ 1 then ⟨c, h⟩ else 0

/-- The image in `K` of the lift of an element of norm `≤ 1` is the element. -/
theorem subtype_liftScalar {c : K} (h : ‖c‖ ≤ 1) : (unitBall K).subtype (liftScalar c) = c := by
  unfold liftScalar
  split
  · rfl
  · contradiction

variable {σ : Type*}

/-- A power series over `K` seen over the unit ball, coefficient by coefficient (a coefficient of
norm `> 1` is replaced by `0`). -/
noncomputable def liftSeries (f : MvPowerSeries σ K) : MvPowerSeries σ (unitBall K) :=
  fun a ↦ liftScalar (coeff a f)

/-- The coefficients of the lift of a series are the lifts of the coefficients. -/
theorem coeff_liftSeries (f : MvPowerSeries σ K) (a : σ →₀ ℕ) :
    coeff a (liftSeries f) = liftScalar (coeff a f) := rfl

/-- The image over `K` of the lift of a series with coefficients of norm `≤ 1` is the series. -/
theorem map_liftSeries {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) :
    MvPowerSeries.map (unitBall K).subtype (liftSeries f) = f := by
  ext a
  rw [coeff_map, coeff_liftSeries, subtype_liftScalar (hf a)]

/-- A matrix over `K` seen over the unit ball, entry by entry (an entry of norm `> 1` is
replaced by `0`). -/
noncomputable def liftMatrix (M : Matrix σ σ K) : Matrix σ σ (unitBall K) :=
  fun i j ↦ liftScalar (M i j)

/-- The image in `K` of an entry of the lift of a matrix with entries of norm `≤ 1` is the entry
of the matrix. -/
theorem subtype_liftMatrix {M : Matrix σ σ K} (hM : ∀ i j, ‖M i j‖ ≤ 1) (i j : σ) :
    (unitBall K).subtype (liftMatrix M i j) = M i j :=
  subtype_liftScalar (hM i j)

/-- The image over `K` of the lift of a matrix with entries of norm `≤ 1` is the matrix. -/
theorem map_liftMatrix {M : Matrix σ σ K} (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    (liftMatrix M).map (unitBall K).subtype = M := by
  ext i j
  exact subtype_liftMatrix hM i j

/-! ### The main theorem -/

variable [Fintype σ] [DecidableEq σ]

/-- If a matrix `M` with entries of norm `≤ 1` maps the vectors with entries of norm `≤ 1` onto
themselves, then the determinant of its lift to the unit ball is a unit. -/
theorem isUnit_det_liftMatrix {M : Matrix σ σ K} (hMint : ∀ i j, ‖M i j‖ ≤ 1)
    (hMsurj : ∀ w : σ → K, (∀ j, ‖w j‖ ≤ 1) → ∃ v : σ → K, (∀ j, ‖v j‖ ≤ 1) ∧ M *ᵥ v = w) :
    IsUnit (liftMatrix M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  intro w
  obtain ⟨v, hv, hMv⟩ := hMsurj (fun j ↦ (unitBall K).subtype (w j)) (fun j ↦ (w j).2)
  refine ⟨fun j ↦ ⟨v j, hv j⟩, ?_⟩
  funext i
  apply (unitBall K).subtype_injective
  rw [RingHom.map_mulVec, map_liftMatrix hMint]
  exact congrFun hMv i

/-- Integrality and reduction of the scaled logarithm, in norm form (audit lines 114–131). Let
`K` be a field with an ultrametric norm, `π0` an element with `0 < ‖π0‖ < 1`, `M` a square matrix
with entries of norm `≤ 1` which maps the vectors with entries of norm `≤ 1` onto themselves,
and `N'` a family of series with coefficients of norm `≤ 1` and no terms of degree `≤ 1`. Let
`L` be a logarithm of `P = π0 · (M X + N')`: `L i ≡ X i` modulo degree 2 and
`L i ∘ P = π0 · ∑ j, M i j · L j`. Then every coefficient of every `L i` has norm `≤ 1`, and
for every exponent `a` of degree `≥ 2` there is a vector `v` with entries of norm `≤ 1` with
`M v = (coeff a (N' j))_j` and `‖coeff a (L i) - v i‖ ≤ ‖π0‖` for all `i`. -/
theorem norm_coeff_logarithm {π0 : K} (h0 : π0 ≠ 0) (h1 : ‖π0‖ < 1)
    (M : Matrix σ σ K) (hMint : ∀ i j, ‖M i j‖ ≤ 1)
    (hMsurj : ∀ w : σ → K, (∀ j, ‖w j‖ ≤ 1) → ∃ v : σ → K, (∀ j, ‖v j‖ ≤ 1) ∧ M *ᵥ v = w)
    (N' : σ → MvPowerSeries σ K) (hNint : ∀ i a, ‖coeff a (N' i)‖ ≤ 1)
    (hN : ∀ i a, a.degree ≤ 1 → coeff a (N' i) = 0)
    {L : σ → MvPowerSeries σ K} (hL0 : ∀ i, constantCoeff (L i) = 0)
    (hL1 : ∀ i j, coeff (Finsupp.single j 1) (L i) = if j = i then 1 else 0)
    (hfe : ∀ i, (L i).subst (fun j ↦ C π0 * ((∑ k, C (M j k) * X k) + N' j)) =
      C π0 * ∑ j, C (M i j) * L j) :
    (∀ i a, ‖coeff a (L i)‖ ≤ 1) ∧
    ∀ a : σ →₀ ℕ, 2 ≤ a.degree → ∃ v : σ → K, (∀ j, ‖v j‖ ≤ 1) ∧
      M *ᵥ v = (fun j ↦ coeff a (N' j)) ∧ ∀ i, ‖coeff a (L i) - v i‖ ≤ ‖π0‖ := by
  let φ : unitBall K →+* K := (unitBall K).subtype
  let p : unitBall K := ⟨π0, h1.le⟩
  let MO : Matrix σ σ (unitBall K) := liftMatrix M
  let NO : σ → MvPowerSeries σ (unitBall K) := fun i ↦ liftSeries (N' i)
  have hp : φ p = π0 := rfl
  have hMO : ∀ i j, φ (MO i j) = M i j := subtype_liftMatrix hMint
  have hNO : ∀ i, MvPowerSeries.map φ (NO i) = N' i := fun i ↦ map_liftSeries (hNint i)
  have hπ : p ∈ Ideal.jacobson (⊥ : Ideal (unitBall K)) := mem_jacobson_of_norm_lt_one h1
  have hdet : IsUnit MO.det := isUnit_det_liftMatrix hMint hMsurj
  have hNO0 : ∀ i d, d.degree ≤ 1 → coeff d (NO i) = 0 := by
    intro i d hd
    apply (unitBall K).subtype_injective
    rw [← coeff_map, hNO, hN i d hd, map_zero]
  have hnzd : ∀ a : K, φ p * a = 0 → a = 0 := fun a ha ↦
    (mul_eq_zero.mp ha).resolve_left h0
  have hP : (fun j ↦ MvPowerSeries.map φ (ScaledLogarithm.mulPi p MO NO j)) =
      fun j ↦ C π0 * ((∑ k, C (M j k) * X k) + N' j) := by
    funext j
    simp only [ScaledLogarithm.mulPi, ScaledLogarithm.companion, map_mul, map_add, map_sum,
      MvPowerSeries.map_C, MvPowerSeries.map_X, hNO, hMO, hp]
  have hfe' : ∀ i, (L i).subst (fun j ↦ MvPowerSeries.map φ (ScaledLogarithm.mulPi p MO NO j)) =
      C (φ p) * ∑ j, C (φ (MO i j)) * L j := by
    intro i
    rw [hP, hfe i, hp]
    simp only [hMO]
  have hint : ∀ i a, ∃ c : unitBall K, φ c = coeff a (L i) :=
    ScaledLogarithm.coeff_mem_range hπ hdet hNO0 φ hnzd hL0 hL1 hfe'
  refine ⟨fun i a ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hint i a
    rw [← hc]
    exact c.2
  · let u : σ → unitBall K := fun k ↦ coeff a (NO k)
    refine ⟨fun j ↦ φ ((MO⁻¹ *ᵥ u) j), fun j ↦ ((MO⁻¹ *ᵥ u) j).2, ?_, fun i ↦ ?_⟩
    · have h : MO *ᵥ (MO⁻¹ *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      funext j
      have hj := congrArg φ (congrFun h j)
      rw [RingHom.map_mulVec, map_liftMatrix hMint] at hj
      exact hj.trans (by rw [← coeff_map, hNO])
    · obtain ⟨c, hc⟩ := hint i a
      have hmem := ScaledLogarithm.coeff_sub_mem_span hπ hdet hNO0 φ
        (unitBall K).subtype_injective hnzd hL0 hL1 hfe' i a ha c hc
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
      have ht' := congrArg φ ht
      rw [map_mul, map_sub, hp, hc] at ht'
      have e : coeff a (L i) - φ ((MO⁻¹ *ᵥ u) i) = φ t * π0 := ht'.symm
      rw [e, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2
