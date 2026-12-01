import Lib.Adelic.Unitary.RationalPoints
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Transference, first minima and short bases of lattices of hermitian spaces

Minkowski's bound and weak transference in a Euclidean space `E` of dimension `m` give short vectors
and a covering radius for a subgroup `Λ` whose dual has no nonzero vectors shorter than `ρ > 0`. For
a hermitian space `V` with a point, the lattice of `V` defines a first minimum, cut off at `1`, and
a height on the adelic unitary group, against which growth and decay are measured.

## Main definitions and results

* `New.weak_transference`: if `m ≥ 1`, `Λ` has a nonzero vector of length at most
  `(4 / π) * Γ(m / 2 + 1) ^ (2 / m) / ρ ≤ m / ρ`.
* `New.weak_transference_covering_radius`: Banaszczyk's linear transference theorem — every vector
  is within `m / (2 * ρ)` of `Λ`.
* `New.Space.archCoords`, `New.Space.firstMinimum`, `New.Space.height`: the archimedean coordinates
  of a rational vector, the first minimum of the lattice cut off at `1`, and the inverse of the
  first minimum of the moved space `V.move g`, the height at `g`.
* `New.Space.IsModerate`, `New.Space.IsRapid`: moderate growth and rapid decay against the height.
* `New.Space.form_eq_zero_of_norm_mul_lt_one`, `New.Space.firstMinimum_move_eq_one`,
  `New.Space.firstMinimum_pos`: lattice vectors whose lengths have product below `1` are orthogonal;
  the minimum is `1` in a definite space, and positive in any space as the lattice is discrete. The
  comparison of heights on `Γ g Ξ` for compact `Ξ` is `New.Space.exists_height_le_mul` in
  `Lib.Adelic.AutomorphicForms.Basic`.
* `New.Space.exists_short_basis`: the lattice contains a basis of vectors of length at most a
  constant over the first minimum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over a CM field E (class
  `CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite
  places; `V.move g` is (J, xg).
* `New.G`: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space.vecAtPoint`: for a space (J, x), the adelic coordinates x⁻¹y of a vector y in E^n.
* `New.Space.baseLattice`: for a space (J, x), the lattice E^n ∩ x_f Ô^n, as an additive subgroup of
  E^n.
* `New.Space.sum`: for spaces V, W with signs s, t, the space with concatenated signs whose matrix
  and point are the block diagonal sums of those of V and W.

## Relation to the literature

Known result: Banaszczyk's linear transference theorem for the covering radius of a lattice against
its dual's first minimum (`m / (2 * ρ)` in dimension `m`), together with Euclidean-ball Minkowski
transference. Source: W. Banaszczyk, New bounds in some transference theorems in the geometry of
numbers, Math. Ann. 296 (1993), 625–635; J. Lagarias, H. Lenstra and C. Schnorr, Combinatorica 10
(1990).

See also `Lib.Adelic.AutomorphicForms.Cuspidality` and `Lib.Adelic.Reduction.FiniteVolume`.
-/

noncomputable section

/-!
## Weak transference: Minkowski's bound and the covering radius

Geometry of numbers in a Euclidean space `E` of dimension `m`, for a subgroup `Λ` whose dual has no
nonzero vectors shorter than `ρ > 0`. This hypothesis forces `Λ` to span `E`, but `Λ` need not be
discrete.
-/

section Transference

open Module Submodule MeasureTheory LinearMap.BilinForm Matrix

namespace New

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski's Euclidean-ball bound. If the nonzero vectors of the lattice spanned by a basis `b`
of a Euclidean space of dimension `m ≥ 1` have length at least `ρ > 0`, then its covolume `|det b|`,
in the coordinates of an orthonormal basis `o`, is at least
`π ^ (m / 2) / Γ (m / 2 + 1) * (ρ / 2) ^ m`. -/
lemma minkowski_pow_le_abs_det {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    {o : OrthonormalBasis (Fin m) ℝ E} {b : Basis (Fin m) ℝ E}
    (h_long : ∀ y ∈ span ℤ (Set.range b), y ≠ 0 → ρ ≤ ‖y‖) :
    Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ / 2) ^ m ≤
      |det (of fun i : Fin m ↦ o.repr (b i))| := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let c : Basis (Fin m) ℝ (Fin m → ℝ) := b.map o.toBasis.equivFun
  have : Countable (span ℤ (Set.range c)).toAddSubgroup := countable_of_Lindelof_of_discrete
  have hΓ_pos : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ_half : 2 * Real.Gamma (1 / (2 : ℝ) + 1) = Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpi_pow : (Real.sqrt Real.pi) ^ m = Real.pi ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]
  have h_le_of_lt (r : ℝ) (hr0 : 0 < r) (hr : r < ρ) :
      Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (r / 2) ^ m ≤
        |det (of fun i : Fin m ↦ o.repr (b i))| := by
    set S : Set (Fin m → ℝ) := {u | (∑ i : Fin m, |u i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ r}
    have hS_mem (u : Fin m → ℝ) : u ∈ S ↔ ‖WithLp.toLp 2 u‖ ≤ r := by
      simp [S, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    have hS_symm : ∀ u ∈ S, -u ∈ S := fun u hu ↦ by simpa [hS_mem] using hu
    have hS_conv : Convex ℝ S := by
      have hEq : S = (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ⁻¹'
          Metric.closedBall 0 r := by
        ext u
        simp [hS_mem]
      rw [hEq]
      exact (convex_closedBall 0 r).linear_preimage _
    have hS_closed : IsClosed S := isClosed_le (by fun_prop) continuous_const
    have hS_compact : IsCompact S := by
      refine Metric.isCompact_of_isClosed_isBounded hS_closed
        ((Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := r)).subset fun u hu ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr0.le]
      intro i
      exact (PiLp.norm_apply_le (WithLp.toLp 2 u) i).trans ((hS_mem u).1 hu)
    have no_point : ¬∃ x : (span ℤ (Set.range c)).toAddSubgroup, x ≠ 0 ∧ (x : Fin m → ℝ) ∈ S := by
      rintro ⟨⟨u, hu⟩, hu_ne, huS⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ span ℤ (Set.range b), (o.repr x).ofLp = u := by
        simpa [c, ← ZSpan.map] using hu
      have hx_ne : x ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext (by simp [h0]))
      have h_norm : ‖x‖ ≤ r := by simpa [hS_mem, o.repr.norm_map] using huS
      exact (h_long x hx hx_ne).not_gt (h_norm.trans_lt hr)
    have vol_lt : volume S < volume (ZSpan.fundamentalDomain c) * 2 ^ finrank ℝ (Fin m → ℝ) :=
      lt_of_not_ge fun h_le ↦ no_point <|
        exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
          (ZSpan.isAddFundamentalDomain' c volume) hS_symm hS_conv hS_compact h_le
    have vol_S : volume S =
        ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * r ^ m) := by
      rw [MeasureTheory.volume_sum_rpow_le (Fin m) (p := 2) one_le_two r, Fintype.card_fin,
        hΓ_half, hpi_pow, ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (by positivity),
        mul_comm]
    have covolume : volume (ZSpan.fundamentalDomain c) =
        ENNReal.ofReal |det (of fun i : Fin m ↦ o.repr (b i))| :=
      ZSpan.volume_fundamentalDomain c
    have h_mul : Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * r ^ m ≤
        |det (of fun i : Fin m ↦ o.repr (b i))| * 2 ^ m := by
      rw [vol_S, covolume, Module.finrank_fin_fun, show (2 : ENNReal) ^ m = ENNReal.ofReal (2 ^ m) by
        simp, ← ENNReal.ofReal_mul (abs_nonneg _)] at vol_lt
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 vol_lt.le
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    exact h_mul
  have h_tendsto : Filter.Tendsto
      (fun r : ℝ ↦ Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (r / 2) ^ m)
      (nhdsWithin ρ (Set.Ioo 0 ρ))
      (nhds (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ / 2) ^ m)) :=
    ((continuous_const.mul ((continuous_id.div_const 2).pow m)).tendsto ρ).mono_left nhdsWithin_le_nhds
  have : (nhdsWithin ρ (Set.Ioo 0 ρ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hρ.ne]; exact Set.right_mem_Icc.2 hρ.le)
  exact le_of_tendsto h_tendsto (eventually_nhdsWithin_of_forall fun r ⟨hr0, hr⟩ ↦ h_le_of_lt r hr0 hr)

/-- A subgroup `Λ` of a Euclidean space spans the space if the nonzero vectors of its dual (the `y`
with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`) have length at least `ρ > 0`. -/
lemma span_eq_top_of_le_norm_dual (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) :
    span ℝ (Λ : Set E) = ⊤ := by
  -- The orthogonal complement lies in the dual, so it is discrete; being connected, it is zero.
  have h_mem (u : (span ℝ (Λ : Set E))ᗮ) : (u : E) ∈ dualSubmodule (innerₗ E) Λ :=
    fun y hy ↦ by simp [real_inner_comm, u.2 y (subset_span hy)]
  have : DiscreteTopology (span ℝ (Λ : Set E))ᗮ :=
    .of_forall_le_norm hρ fun u hu ↦ h_dual u (h_mem u) (by simpa using hu)
  exact orthogonal_eq_bot_iff.1 (subsingleton_iff_eq_bot.1 PreconnectedSpace.trivial_of_discrete)

/-- Euclidean-ball dual Minkowski transference. Let `Λ` be a subgroup of a Euclidean space of
dimension `m ≥ 1`. If the nonzero vectors of its dual (the `y` with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`)
have length at least `ρ > 0`, then `Λ` has a nonzero vector of length at most
`(4 / π) * Γ(m / 2 + 1) ^ (2 / m) / ρ` (which is at most `(2 / π) * m / ρ` for `m ≥ 2`).

A consequence of Minkowski's convex body theorem applied to Euclidean balls. -/
lemma weak_transference (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (hm : 0 < finrank ℝ E) :
    ∃ b ∈ Λ, b ≠ 0 ∧
      ‖b‖ ≤ (4 / Real.pi) *
        Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) ^ ((2 : ℝ) / (finrank ℝ E : ℝ)) / ρ := by
  set m : ℕ := finrank ℝ E
  set R : ℝ := (4 / Real.pi) * Real.Gamma ((m : ℝ) / 2 + 1) ^ ((2 : ℝ) / (m : ℝ)) / ρ
  have hΓ_pos : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hR_pos : 0 < R := by positivity
  by_contra! h_gt
  have : DiscreteTopology Λ :=
    .of_forall_le_norm hR_pos fun u hu ↦ (h_gt u u.2 (by simpa using hu)).le
  have : IsZLattice ℝ Λ := ⟨span_eq_top_of_le_norm_dual Λ hρ h_dual⟩
  have h_exists_gap : ∃ ρ' : ℝ, R < ρ' ∧ ∀ x ∈ Λ, x ≠ 0 → ρ' ≤ ‖x‖ := by
    let S : Set Λ := {x : Λ | ‖(x : E)‖ ≤ R + 1 ∧ (x : E) ≠ 0}
    have hS_fin : Set.Finite S := by
      have h_closed_cpt : IsCompact ((↑) ⁻¹' Metric.closedBall (0 : E) (R + 1) : Set Λ) :=
        ((AddSubgroup.isClosed_of_discreteTopology (U := Λ.toAddSubgroup)).isClosedEmbedding_subtypeVal).isCompact_preimage
          (isCompact_closedBall (0 : E) (R + 1))
      exact h_closed_cpt.finite_of_discrete.subset fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    obtain h_empty | h_ne := S.eq_empty_or_nonempty
    · refine ⟨R + 1, by linarith, fun x hx hx_ne ↦ le_of_not_gt fun hlt ↦ ?_⟩
      have hmem : (⟨x, hx⟩ : Λ) ∈ S := ⟨hlt.le, hx_ne⟩
      rw [h_empty] at hmem
      exact hmem
    · obtain ⟨x₀, hx₀S, hx₀_min⟩ := Set.exists_min_image S (fun x : Λ ↦ ‖(x : E)‖) hS_fin h_ne
      refine ⟨‖(x₀ : E)‖, h_gt x₀ x₀.2 hx₀S.2, fun x hx hx_ne ↦ ?_⟩
      by_cases hle : ‖x‖ ≤ R + 1
      · exact hx₀_min ⟨x, hx⟩ ⟨hle, hx_ne⟩
      · exact hx₀S.1.trans (le_of_not_ge hle)
  obtain ⟨ρ', hR_lt, h_long⟩ := h_exists_gap
  have hρ'_pos : 0 < ρ' := hR_pos.trans hR_lt
  obtain ⟨b, rfl⟩ : ∃ b : Basis (Fin m) ℝ E, span ℤ (Set.range b) = Λ :=
    ⟨_, (finBasisOfFinrankEq ℤ Λ (ZLattice.rank ℝ Λ)).ofZLatticeBasis_span ℝ⟩
  have h_nondeg : LinearMap.BilinForm.Nondegenerate (innerₗ E) := by
    simp +contextual [nondegenerate_iff', isSymm_inner]
  let b' : Basis (Fin m) ℝ E := dualBasis (innerₗ E) h_nondeg b
  rw [dualSubmodule_span_of_basis _ h_nondeg] at h_dual
  let o : OrthonormalBasis (Fin m) ℝ E := stdOrthonormalBasis ℝ E
  let A : Matrix _ _ ℝ := of fun i j ↦ o.repr (b i) j
  let A' : Matrix _ _ ℝ := of fun i j ↦ o.repr (b' i) j
  have h_inverse : A * A'ᵀ = 1 := by
    ext i j
    calc (A * A'ᵀ) i j = innerₗ E (b' j) (b i) := by
          simp [A, A', Matrix.mul_apply, ← o.repr.inner_map_map (b' j), PiLp.inner_apply,
            -LinearIsometryEquiv.inner_map_map]
      _ = (1 : Matrix _ _ ℝ) i j := by
          rw [apply_dualBasis_left h_nondeg b j i, Matrix.one_apply]
  have det_mul_det : |det A'| * |det A| = 1 := by
    rw [← det_transpose, ← abs_mul, mul_comm, ← det_mul, h_inverse, det_one, abs_one]
  have h_prod_le :
      (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ / 2) ^ m) *
        (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ' / 2) ^ m) ≤ 1 := by
    grw [minkowski_pow_le_abs_det hρ hm (o := o) (b := b') h_dual,
      minkowski_pow_le_abs_det hρ'_pos hm (o := o) h_long, det_mul_det]
  have h_eq :
      (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ / 2) ^ m) *
        (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ' / 2) ^ m) =
        (ρ' / R) ^ m := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hΓ_pow : (Real.Gamma ((m : ℝ) / 2 + 1) ^ ((2 : ℝ) / (m : ℝ))) ^ m =
        Real.Gamma ((m : ℝ) / 2 + 1) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΓ_pos.le, div_mul_cancel₀ _ hm_ne, Real.rpow_two]
    have hpi_sq : Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) = Real.pi ^ m := by
      rw [← Real.rpow_add Real.pi_pos, add_halves, Real.rpow_natCast]
    have hR_pow : R ^ m = (4 / Real.pi) ^ m * Real.Gamma ((m : ℝ) / 2 + 1) ^ 2 / ρ ^ m := by
      simp [R, div_pow, mul_pow, hΓ_pow]
    rw [div_pow ρ' R, hR_pow]
    calc (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ / 2) ^ m) *
          (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) * (ρ' / 2) ^ m)
      _ = (Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2)) /
            Real.Gamma ((m : ℝ) / 2 + 1) ^ 2 * ((ρ * ρ') ^ m / 4 ^ m) := by
          rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
          simp [div_pow, mul_pow]
          ring
      _ = Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1) ^ 2 * ((ρ * ρ') ^ m / 4 ^ m) := by
          rw [hpi_sq]
      _ = ρ' ^ m / ((4 / Real.pi) ^ m * Real.Gamma ((m : ℝ) / 2 + 1) ^ 2 / ρ ^ m) := by
          rw [div_pow, mul_pow]
          field_simp [Real.pi_pos.ne', hΓ_pos.ne', hρ.ne']
  rw [h_eq] at h_prod_le
  exact h_prod_le.not_gt (one_lt_pow₀ ((one_lt_div hR_pos).2 hR_lt) hm.ne')

private lemma banaszczyk_summable_gauss {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] {a : ℝ} (ha : 0 < a)
    (w : V) : Summable fun z : L ↦ Real.exp (-a * ‖(z : V) + w‖ ^ 2) := by
  classical
  set N : ℕ := finrank ℤ L + 1
  have hr : (-(N : ℝ)) < -(finrank ℤ L : ℝ) := by push_cast [N]; linarith
  have hs := ZLattice.summable_norm_sub_rpow L (-(N : ℝ)) hr (-w)
  set C : ℝ := max 1 ((N.factorial : ℝ) / a ^ N)
  have key (u : ℝ) (hu : 0 < u) : Real.exp (-a * u ^ 2) ≤ C * u ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg hu.le, Real.rpow_natCast]
    rcases le_or_gt u 1 with h1 | h1
    · have h2 : 1 ≤ (u ^ N)⁻¹ := (one_le_inv₀ (pow_pos hu N)).2 (pow_le_one₀ hu.le h1)
      have h3 : Real.exp (-a * u ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
      calc Real.exp (-a * u ^ 2) ≤ 1 := h3
        _ ≤ 1 * (u ^ N)⁻¹ := by linarith
        _ ≤ C * (u ^ N)⁻¹ := by gcongr; exact le_max_left _ _
    · have h2 : (a * u) ^ N / (N.factorial : ℝ) ≤ Real.exp (a * u) :=
        Real.pow_div_factorial_le_exp _ (by positivity) N
      have h3 : Real.exp (a * u) ≤ Real.exp (a * u ^ 2) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by nlinarith) ha.le)
      rw [show -a * u ^ 2 = -(a * u ^ 2) by ring, Real.exp_neg]
      calc (Real.exp (a * u ^ 2))⁻¹ ≤ ((a * u) ^ N / (N.factorial : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) (h2.trans h3)
        _ = ((N.factorial : ℝ) / a ^ N) * (u ^ N)⁻¹ := by rw [mul_pow]; field_simp
        _ ≤ C * (u ^ N)⁻¹ := by gcongr; exact le_max_right _ _
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (f := fun z : L ↦ C * ‖(z : V) - -w‖ ^ (-(N : ℝ)) + (if (z : V) + w = 0 then 1 else 0)) ?_ ?_
  · intro z
    by_cases hz : (z : V) + w = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, add_zero, sub_neg_eq_add]
      exact key _ (norm_pos_iff.2 hz)
  · refine (hs.mul_left C).add (summable_of_hasFiniteSupport (Set.Subsingleton.finite fun z₁ h₁ z₂ h₂ ↦ ?_))
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h₁ h₂
    exact Subtype.ext (by rw [eq_neg_of_add_eq_zero_left h₁, eq_neg_of_add_eq_zero_left h₂])

private lemma banaszczyk_continuous_gauss {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] {a : ℝ} (ha : 0 < a) :
    Continuous fun v : V ↦ ∑' z : L, Real.exp (-a * ‖(z : V) + v‖ ^ 2) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  have hs := banaszczyk_summable_gauss L (a := a / 2) (by positivity) v₀
  have hon : ContinuousOn (fun v : V ↦ ∑' z : L, Real.exp (-a * ‖(z : V) + v‖ ^ 2))
      (Metric.ball v₀ 1) := by
    refine continuousOn_tsum (fun z ↦ by fun_prop) (hs.mul_left (Real.exp a)) ?_
    intro z v hv
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : ‖(z : V) + v₀‖ ≤ ‖(z : V) + v‖ + ‖v - v₀‖ := by
      have hzv : (z : V) + v₀ = ((z : V) + v) - (v - v₀) := by abel
      rw [hzv]
      exact norm_sub_le _ _
    have h2 : ‖v - v₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hv
    have h5 : ‖(z : V) + v₀‖ ^ 2 ≤ 2 * ‖(z : V) + v‖ ^ 2 + 2 := by
      nlinarith [sq_nonneg (‖(z : V) + v‖ - ‖v - v₀‖), norm_nonneg ((z : V) + v),
        norm_nonneg (v - v₀), norm_nonneg ((z : V) + v₀)]
    nlinarith [mul_le_mul_of_nonneg_left h5 ha.le]
  exact hon.continuousAt (Metric.ball_mem_nhds v₀ one_pos)

private lemma banaszczyk_poisson {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    [DiscreteTopology (dualSubmodule (innerₗ V) Λ)] :
    (∀ t : ℝ, 0 < t → ∀ v : V, Summable fun x : Λ ↦ Real.exp (-Real.pi * t * ‖(x : V) + v‖ ^ 2)) ∧
    (∀ t : ℝ, 0 < t →
      Summable fun y : dualSubmodule (innerₗ V) Λ ↦ Real.exp (-Real.pi * ‖(y : V)‖ ^ 2 / t)) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 < t → ∀ v : V,
      ∑' x : Λ, Real.exp (-Real.pi * t * ‖(x : V) + v‖ ^ 2) =
        κ * t ^ (-(finrank ℝ V : ℝ) / 2) *
          ∑' y : dualSubmodule (innerₗ V) Λ,
            Real.exp (-Real.pi * ‖(y : V)‖ ^ 2 / t) * Real.cos (2 * Real.pi * inner ℝ (y : V) v) := by
  classical
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  set m : ℕ := finrank ℝ V
  let b : Basis (Fin m) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ (ZLattice.rank ℝ Λ)
  let bR : Basis (Fin m) ℝ V := b.ofZLatticeBasis ℝ Λ
  let φ : V ≃L[ℝ] (Fin m → ℝ) := bR.equivFun.toContinuousLinearEquiv
  let h_nondeg : LinearMap.BilinForm.Nondegenerate (innerₗ V) := by
    simp +contextual [nondegenerate_iff', isSymm_inner]
  let bD : Basis (Fin m) ℝ V := dualBasis (innerₗ V) h_nondeg bR
  let B : (Fin m → ℤ) ≃ Λ := b.equivFun.symm.toEquiv
  have hB (k : Fin m → ℤ) : ((B k : Λ) : V) = φ.symm (fun i ↦ (k i : ℝ)) := by
    apply φ.injective
    rw [φ.apply_symm_apply]
    ext i
    change bR.repr ((B k : Λ) : V) i = (k i : ℝ)
    rw [Basis.ofZLatticeBasis_repr_apply]
    exact_mod_cast congr_fun (b.equivFun.apply_symm_apply k) i
  have h_dual_eq : dualSubmodule (innerₗ V) Λ = span ℤ (Set.range bD) := by
    have hΛ : Λ = span ℤ (Set.range bR) := (b.ofZLatticeBasis_span ℝ).symm
    conv_lhs => rw [hΛ]
    exact dualSubmodule_span_of_basis (innerₗ V) h_nondeg bR
  let yMap : (Fin m → ℤ) → V := fun n ↦ ∑ i, (n i : ℝ) • bD i
  have hyMap (n : Fin m → ℤ) (x : V) : inner ℝ (yMap n) x = ∑ i, (n i : ℝ) * φ x i := by
    have h_inner (i : Fin m) : inner ℝ (bD i) x = φ x i := by
      conv_rhs => rw [show φ x i = bR.repr x i from rfl]
      conv_lhs => rw [← bR.sum_repr x]
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right]
        have h1 : inner ℝ (bD i) (bR i) = 1 := by
          simpa [bD] using apply_dualBasis_left h_nondeg bR i i
        rw [h1, mul_one]
      · intro j _ hj
        rw [real_inner_smul_right]
        have h0 : inner ℝ (bD i) (bR j) = 0 := by
          simpa [bD, hj] using apply_dualBasis_left h_nondeg bR i j
        rw [h0, mul_zero]
      · simp
    simp [yMap, sum_inner, real_inner_smul_left, h_inner]
  have hyMap_mem (n : Fin m → ℤ) : yMap n ∈ dualSubmodule (innerₗ V) Λ := by
    rw [h_dual_eq]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hyMap_inj : Function.Injective yMap := by
    intro n₁ n₂ h
    ext j
    have h2 := congrArg (fun z ↦ inner ℝ z (bR j)) h
    have hφb : ∀ i, φ (bR j) i = if i = j then 1 else 0 := fun i ↦ by
      change bR.repr (bR j) i = _
      simp [Basis.repr_self, Finsupp.single_apply, eq_comm]
    simp only [hyMap, hφb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h2
    exact_mod_cast h2
  have hyMap_surj (z : V) (hz : z ∈ dualSubmodule (innerₗ V) Λ) : ∃ n, yMap n = z := by
    rw [h_dual_eq, Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨n, rfl⟩ := hz
    refine ⟨n, Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rw [Int.cast_smul_eq_zsmul ℝ]
  let D : (Fin m → ℤ) ≃ dualSubmodule (innerₗ V) Λ :=
    Equiv.ofBijective (fun n ↦ ⟨yMap n, hyMap_mem n⟩)
      ⟨fun _ _ h ↦ hyMap_inj (congrArg Subtype.val h),
       fun z ↦ let ⟨n, hn⟩ := hyMap_surj z.1 z.2; ⟨n, Subtype.ext hn⟩⟩
  have : (Measure.map φ.symm volume).IsAddHaarMeasure := φ.symm.isAddHaarMeasure_map _
  set ν : Measure V := Measure.map φ.symm volume
  have hν := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure V)
  set c := ν.addHaarScalarFactor volume
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hν; exact (NeZero.ne ν) hν
  have hInt (t : ℝ) (ht : 0 < t) :
      Integrable (fun s : Fin m → ℝ ↦ (Real.exp (-Real.pi * t * ‖φ.symm s‖ ^ 2) : ℂ)) := by
    have hg : Integrable (fun x : V ↦ (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) :=
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
        (b := ((Real.pi * t : ℝ) : ℂ)) (by simp; positivity) 0 (0 : V)).congr
        (.of_forall fun x ↦ by simp only [zero_mul, add_zero, Complex.ofReal_exp]; congr 1; push_cast; ring)
    have hgν : Integrable (fun x : V ↦ (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) ν := by
      rw [hν]
      exact hg.smul_measure_nnreal
    exact (integrable_map_equiv φ.symm.toHomeomorph.toMeasurableEquiv _).1 hgν
  have hGauss (t : ℝ) (ht : 0 < t) (y : V) :
      ∫ s : Fin m → ℝ, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ y (φ.symm s) : ℂ)) *
          (Real.exp (-Real.pi * t * ‖φ.symm s‖ ^ 2) : ℂ) =
        (((c : ℝ) * t ^ (-(m : ℝ) / 2) * Real.exp (-Real.pi * ‖y‖ ^ 2 / t) : ℝ) : ℂ) := by
    have step1 : ∫ s : Fin m → ℝ, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ y (φ.symm s) : ℂ)) *
          (Real.exp (-Real.pi * t * ‖φ.symm s‖ ^ 2) : ℂ) =
        ∫ x, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ y x : ℂ)) *
          (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ) ∂ν :=
      (integral_map_equiv (μ := (volume : Measure (Fin m → ℝ))) φ.symm.toHomeomorph.toMeasurableEquiv
        (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ y x : ℂ)) *
          (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ))).symm
    rw [step1, hν, integral_smul_nnreal_measure]
    have step2 (x : V) : Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ y x : ℂ)) *
        (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ) =
        Complex.exp (-((Real.pi * t : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
          (-2 * Real.pi * Complex.I) * (inner ℝ y x : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [step2]
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simp; positivity) _ y]
    have e1 : ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ ((finrank ℝ V : ℂ) / 2) =
        ((t ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) = ((t⁻¹ : ℝ) : ℂ) by
        push_cast; field_simp [Real.pi_ne_zero, ht.ne']]
      rw [show ((finrank ℝ V : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast [m]; rfl,
        ← Complex.ofReal_cpow (by positivity)]
      congr 1
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
      ring_nf
    have e2 : Complex.exp ((-2 * Real.pi * Complex.I) ^ 2 * (‖y‖ : ℂ) ^ 2 /
        (4 * ((Real.pi * t : ℝ) : ℂ))) = ((Real.exp (-Real.pi * ‖y‖ ^ 2 / t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    rw [e1, e2, NNReal.smul_def, Complex.real_smul]
    push_cast; ring
  have sum1 (t : ℝ) (ht : 0 < t) (v : V) :
      Summable fun x : Λ ↦ Real.exp (-Real.pi * t * ‖(x : V) + v‖ ^ 2) :=
    (banaszczyk_summable_gauss Λ (a := Real.pi * t) (by positivity) v).congr fun _ ↦ by ring_nf
  have sum2 (t : ℝ) (ht : 0 < t) :
      Summable fun y : dualSubmodule (innerₗ V) Λ ↦ Real.exp (-Real.pi * ‖(y : V)‖ ^ 2 / t) :=
    (banaszczyk_summable_gauss (dualSubmodule (innerₗ V) Λ) (a := Real.pi / t)
      (by positivity) 0).congr fun _ ↦ by rw [add_zero]; ring_nf
  refine ⟨sum1, sum2, (c : ℝ), NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc), fun t ht v ↦ ?_⟩
  set P : V → ℝ := fun w ↦ ∑' x : Λ, Real.exp (-Real.pi * t * ‖(x : V) + w‖ ^ 2)
  have hPcont : Continuous P :=
    (banaszczyk_continuous_gauss Λ (a := Real.pi * t) (by positivity)).congr fun w ↦ by
      simp only [P]; congr 1; funext x; ring_nf
  have hPper (w : V) (z : Λ) : P (w + z) = P w := by
    have e0 := (Equiv.addRight z).tsum_eq (fun x : Λ ↦ Real.exp (-Real.pi * t * ‖(x : V) + w‖ ^ 2))
    simp only [P]
    rw [← e0]
    refine tsum_congr fun x ↦ congrArg Real.exp (by
      congr 2; change ‖(x : V) + (w + (z : V))‖ = ‖((x + z : Λ) : V) + w‖; rw [Submodule.coe_add, add_comm w (z : V), ← add_assoc])
  set G : (Fin m → ℝ) → ℂ := fun s ↦ ((P (φ.symm s) : ℝ) : ℂ)
  have hGcont : Continuous G := Complex.continuous_ofReal.comp (hPcont.comp φ.symm.continuous)
  have hGper (s : Fin m → ℝ) (k : Fin m → ℤ) : G (s + fun i ↦ (k i : ℝ)) = G s := by
    simp only [G, map_add, ← hB k]
    rw [hPper]
  have hq : Topology.IsQuotientMap (fun (s : Fin m → ℝ) (i : Fin m) ↦ ((s i : ℝ) : UnitAddCircle)) := by
    have hopen : IsOpenMap (fun (s : Fin m → ℝ) (i : Fin m) ↦ ((s i : ℝ) : UnitAddCircle)) :=
      IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
        (.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)
    refine hopen.isQuotientMap (by fun_prop) fun θ ↦
      ⟨fun i ↦ Function.surjInv QuotientAddGroup.mk_surjective (θ i),
       funext fun i ↦ Function.surjInv_eq QuotientAddGroup.mk_surjective (θ i)⟩
  have hfib (x y : Fin m → ℝ)
      (hxy : (fun i ↦ ((x i : ℝ) : UnitAddCircle)) = fun i ↦ ((y i : ℝ) : UnitAddCircle)) :
      G x = G y := by
    have hk (i : Fin m) : ∃ k : ℤ, y i = x i + k := by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congr_fun hxy i))
      simp only [zsmul_eq_mul, mul_one] at hk
      exact ⟨k, by linarith⟩
    choose k hk using hk
    rw [show y = x + fun i ↦ (k i : ℝ) from funext hk, hGper]
  let F0 : UnitAddTorus (Fin m) → ℂ := fun θ ↦ G (Function.surjInv hq.surjective θ)
  have hF0 (s : Fin m → ℝ) : F0 (fun i ↦ ((s i : ℝ) : UnitAddCircle)) = G s :=
    hfib _ _ (Function.surjInv_eq hq.surjective _)
  let F : C(UnitAddTorus (Fin m), ℂ) :=
    ⟨F0, hq.continuous_iff.2 (by rwa [show F0 ∘ _ = G from funext hF0])⟩
  set h : (Fin m → ℝ) → ℂ := fun s ↦ (Real.exp (-Real.pi * t * ‖φ.symm s‖ ^ 2) : ℂ)
  have hhcont : Continuous h :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_norm.comp φ.symm.continuous).pow 2)))
  have hFh (s : Fin m → ℝ) :
      F (fun i ↦ ((s i : ℝ) : UnitAddCircle)) = ∑' k : Fin m → ℤ, h (s + fun i ↦ (k i : ℝ)) := by
    change F0 _ = _
    rw [hF0]
    simp only [G, P, Complex.ofReal_tsum, ← B.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    change (Real.exp (-Real.pi * t * ‖((B k : Λ) : V) + φ.symm s‖ ^ 2) : ℂ) =
      (Real.exp (-Real.pi * t * ‖φ.symm (s + fun i ↦ (k i : ℝ))‖ ^ 2) : ℂ)
    rw [map_add, ← hB k, add_comm]
  have hmFourier (n : Fin m → ℤ) (s : Fin m → ℝ) :
      UnitAddTorus.mFourier n (fun i ↦ ((s i : ℝ) : UnitAddCircle)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (s i : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hcoef (n : Fin m → ℤ) : UnitAddTorus.mFourierCoeff F n =
      (((c : ℝ) * t ^ (-(m : ℝ) / 2) *
        Real.exp (-Real.pi * ‖((D n : dualSubmodule (innerₗ V) Λ) : V)‖ ^ 2 / t) : ℝ) : ℂ) := by
    set ψ : (Fin m → ℝ) → ℂ :=
      fun s ↦ UnitAddTorus.mFourier (-n) (fun i ↦ ((s i : ℝ) : UnitAddCircle))
    have hqper (s : Fin m → ℝ) (k : Fin m → ℤ) :
        (fun i ↦ (((s + fun i ↦ (k i : ℝ)) i : ℝ) : UnitAddCircle)) =
          fun i ↦ ((s i : ℝ) : UnitAddCircle) := by
      ext i
      rw [QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨-k i, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Pi.add_apply]
      push_cast; ring
    have hψcont : Continuous ψ := (UnitAddTorus.mFourier (-n)).continuous.comp hq.continuous
    have hψle (s : Fin m → ℝ) : ‖ψ s‖ ≤ 1 := by
      have := (UnitAddTorus.mFourier (-n)).norm_coe_le_norm (fun i ↦ ((s i : ℝ) : UnitAddCircle))
      rwa [UnitAddTorus.mFourier_norm] at this
    set S : (Fin m → ℤ) → Set (Fin m → ℝ) :=
      fun k ↦ {s | ∀ i, s i ∈ Set.Ioc (k i : ℝ) (k i + 1)}
    have hSmeas (k : Fin m → ℤ) : MeasurableSet (S k) := by
      have : S k = ⋂ i, (fun s : Fin m → ℝ ↦ s i) ⁻¹' Set.Ioc (k i : ℝ) (k i + 1) := by
        ext s; simp [S]
      rw [this]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) measurableSet_Ioc
    have hSmem (k : Fin m → ℤ) (s : Fin m → ℝ) : s ∈ S k ↔ ∀ i, ⌈s i⌉ = k i + 1 := by
      simp only [S, Set.mem_ofPred_eq, Set.mem_Ioc]
      refine forall_congr' fun i ↦ ?_
      rw [Int.ceil_eq_iff]
      push_cast
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
    have hSdisj : Pairwise (Function.onFun Disjoint S) := by
      intro k k' hne
      rw [Function.onFun, Set.disjoint_left]
      intro s h1 h2
      apply hne; ext i
      have e1 := (hSmem k s).1 h1 i
      have e2 := (hSmem k' s).1 h2 i
      omega
    have hSunion : (⋃ k, S k) = Set.univ := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨fun i ↦ ⌈s i⌉ - 1, (hSmem _ s).2 fun i ↦ by ring⟩
    have hS0 : S 0 = {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin m → ℝ) i) ((0 : Fin m → ℝ) i + 1)} := by
      ext s; simp [S]
    have htrans (k : Fin m → ℤ) : (fun s ↦ s + fun i ↦ (k i : ℝ)) ⁻¹' S k = S 0 := by
      ext s
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.add_apply, Pi.zero_apply,
        Int.cast_zero, zero_add]
      exact ⟨fun hs i ↦ ⟨by linarith [(hs i).1], by linarith [(hs i).2]⟩,
        fun hs i ↦ ⟨by linarith [(hs i).1], by linarith [(hs i).2]⟩⟩
    have hfi : Integrable (fun s ↦ ψ s * h s) := by
      refine (hInt t ht).norm.mono' (hψcont.mul hhcont).aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [norm_mul]
      calc ‖ψ s‖ * ‖h s‖ ≤ 1 * ‖h s‖ := by gcongr; exact hψle s
        _ = ‖h s‖ := one_mul _
    have h_mfc : UnitAddTorus.mFourierCoeff F n = ∫ s, ψ s * h s := by
      rw [UnitAddTorus.mFourierCoeff_eq_integral F n 0, ← hS0]
      have hint (s : Fin m → ℝ) :
          UnitAddTorus.mFourier (-n) (fun i ↦ ((s i : ℝ) : UnitAddCircle)) •
            F (fun i ↦ ((s i : ℝ) : UnitAddCircle)) =
          ∑' k : Fin m → ℤ, ψ (s + fun i ↦ (k i : ℝ)) * h (s + fun i ↦ (k i : ℝ)) := by
        rw [hFh, smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have hψk : ψ (s + fun i ↦ (k i : ℝ)) = ψ s := congrArg (UnitAddTorus.mFourier (-n)) (hqper s k)
        rw [hψk]
      rw [integral_congr_ae (.of_forall hint), integral_tsum]
      · have hEach (k : Fin m → ℤ) :
            ∫ s in S 0, ψ (s + fun i ↦ (k i : ℝ)) * h (s + fun i ↦ (k i : ℝ)) =
              ∫ s in S k, ψ s * h s := by
          rw [← htrans k]
          exact (measurePreserving_add_right volume _).setIntegral_preimage_emb
            (Homeomorph.addRight _).measurableEmbedding (fun s ↦ ψ s * h s) (S k)
        simp_rw [hEach]
        have hsum := hasSum_integral_iUnion hSmeas hSdisj hfi.integrableOn
        rw [hSunion, Measure.restrict_univ] at hsum
        exact hsum.tsum_eq
      · intro k; exact ((hψcont.mul hhcont).comp (continuous_add_const _)).aestronglyMeasurable
      · have hEach (k : Fin m → ℤ) :
            ∫⁻ s in S 0, ‖ψ (s + fun i ↦ (k i : ℝ)) * h (s + fun i ↦ (k i : ℝ))‖ₑ =
              ∫⁻ s in S k, ‖ψ s * h s‖ₑ := by
          rw [← htrans k]
          exact (measurePreserving_add_right volume _).setLIntegral_comp_preimage_emb
            (Homeomorph.addRight _).measurableEmbedding (fun s ↦ ‖ψ s * h s‖ₑ) (S k)
        simp_rw [hEach]
        rw [← lintegral_iUnion hSmeas hSdisj, hSunion, Measure.restrict_univ]
        exact hfi.hasFiniteIntegral.ne
    rw [h_mfc, ← hGauss t ht (D n)]
    congr 1; funext s
    dsimp only [ψ, h]
    rw [hmFourier (-n) s]
    have hinner : inner ℝ ((D n : dualSubmodule (innerₗ V) Λ) : V) (φ.symm s) = ∑ i, (n i : ℝ) * s i := by
      change inner ℝ (yMap n) (φ.symm s) = _
      simpa [φ.apply_symm_apply] using hyMap n (φ.symm s)
    rw [hinner]
    congr 2
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  have hsumc : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [show UnitAddTorus.mFourierCoeff F = fun n ↦
      (((c : ℝ) * t ^ (-(m : ℝ) / 2) *
        Real.exp (-Real.pi * ‖((D n : dualSubmodule (innerₗ V) Λ) : V)‖ ^ 2 / t) : ℝ) : ℂ) from funext hcoef]
    exact Complex.summable_ofReal.2 (Summable.mul_left _
      ((D.summable_iff (f := fun y : dualSubmodule (innerₗ V) Λ ↦
        Real.exp (-Real.pi * ‖(y : V)‖ ^ 2 / t))).2 (sum2 t ht)))
  have hs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumc
    (fun i ↦ ((φ v i : ℝ) : UnitAddCircle))
  change HasSum _ (F0 _) at hs
  rw [hF0] at hs
  simp only [G, ContinuousLinearEquiv.symm_apply_apply] at hs
  have hre := Complex.reCLM.hasSum hs
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hterm (n : Fin m → ℤ) :
      (UnitAddTorus.mFourierCoeff F n •
        UnitAddTorus.mFourier n (fun i ↦ ((φ v i : ℝ) : UnitAddCircle))).re =
      (c : ℝ) * t ^ (-(m : ℝ) / 2) *
        (Real.exp (-Real.pi * ‖((D n : dualSubmodule (innerₗ V) Λ) : V)‖ ^ 2 / t) *
          Real.cos (2 * Real.pi * inner ℝ ((D n : dualSubmodule (innerₗ V) Λ) : V) v)) := by
    rw [hcoef, hmFourier n (φ v), smul_eq_mul, Complex.re_ofReal_mul]
    have e2 : (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (φ v i : ℂ)) =
        ((2 * Real.pi * inner ℝ ((D n : dualSubmodule (innerₗ V) Λ) : V) v : ℝ) : ℂ) * Complex.I := by
      change _ = ((2 * Real.pi * inner ℝ (yMap n) v : ℝ) : ℂ) * Complex.I
      rw [hyMap]
      push_cast; ring
    rw [e2, Complex.exp_ofReal_mul_I_re]; ring
  have hre2 : HasSum (fun y : dualSubmodule (innerₗ V) Λ ↦
      (c : ℝ) * t ^ (-(m : ℝ) / 2) *
        (Real.exp (-Real.pi * ‖(y : V)‖ ^ 2 / t) * Real.cos (2 * Real.pi * inner ℝ (y : V) v)))
      (P v) := by
    rw [← D.hasSum_iff]
    exact hre.congr_fun fun n ↦ (hterm n).symm
  rw [← tsum_mul_left]
  exact hre2.tsum_eq.symm

private lemma banaszczyk_gauss_ineq {X Y : Type} (a a0 : X → ℝ) (q θ : Y → ℝ) (n c : ℝ)
    (hq : ∀ y, 0 ≤ q y) (ha0 : ∀ x, 0 ≤ a0 x) (hθ : ∀ y, |θ y| ≤ 1) (hc : 0 < c) (y0 : Y)
    (sA : ∀ t : ℝ, 0 < t → Summable fun x ↦ Real.exp (-Real.pi * t * a x))
    (sA0 : ∀ t : ℝ, 0 < t → Summable fun x ↦ Real.exp (-Real.pi * t * a0 x))
    (sQ : ∀ t : ℝ, 0 < t → Summable fun y ↦ Real.exp (-Real.pi * q y / t))
    (Pu : ∀ t : ℝ, 0 < t → ∑' x, Real.exp (-Real.pi * t * a x) =
      c * t ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / t) * θ y)
    (P0 : ∀ t : ℝ, 0 < t → ∑' x, Real.exp (-Real.pi * t * a0 x) =
      c * t ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / t))
    (R2 l2 : ℝ) (hR : ∀ x, R2 ≤ a x) (hl : ∀ y, q y < l2 → θ y = 1)
    (s τ₁ τ₂ : ℝ) (hs : 0 < s) (h1 : 0 < τ₁) (h1' : τ₁ ≤ 1) (h2 : 0 < τ₂) (h2' : τ₂ ≤ 1) :
    1 ≤ Real.exp (-Real.pi * s * (1 - τ₁) * R2) * τ₁ ^ (-n / 2) +
      2 * (Real.exp (-Real.pi * (1 - τ₂) * l2 / s) * τ₂ ^ (-n / 2)) := by
  have summable_mul {e : Y → ℝ} (he : Summable e) (he0 : ∀ y, 0 ≤ e y) :
      Summable fun y ↦ e y * θ y := by
    have hsum : Summable fun y ↦ e y * θ y + e y :=
      Summable.of_nonneg_of_le
        (fun y ↦ by have := (abs_le.mp (hθ y)).1; nlinarith [mul_nonneg (he0 y) (by linarith : 0 ≤ θ y + 1)])
        (fun y ↦ by have := (abs_le.mp (hθ y)).2; nlinarith [mul_nonneg (he0 y) (by linarith : 0 ≤ 1 - θ y)])
        (he.mul_left 2)
    exact (hsum.sub he).congr fun _ ↦ by ring
  have hπ : 0 < Real.pi := Real.pi_pos
  have hst1 : 0 < s * τ₁ := mul_pos hs h1
  have hst2 : 0 < s / τ₂ := div_pos hs h2
  have hQs := sQ s hs
  have hQ1 := sQ _ hst1
  have hQ2 := sQ _ hst2
  have hK : 0 < c * s ^ (-n / 2) := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have hA : 0 < τ₁ ^ (-n / 2) := Real.rpow_pos_of_pos h1 _
  have hT : 0 < τ₂ ^ (-n / 2) := Real.rpow_pos_of_pos h2 _
  have hE1 : 0 < Real.exp (-Real.pi * s * (1 - τ₁) * R2) := Real.exp_pos _
  have hE2 : 0 < Real.exp (-Real.pi * (1 - τ₂) * l2 / s) := Real.exp_pos _
  have hS0pos : 0 < ∑' y, Real.exp (-Real.pi * q y / s) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_hasSum hQs.hasSum y0 fun _ _ ↦ (Real.exp_pos _).le)
  have up1 : ∑' x, Real.exp (-Real.pi * s * a x) ≤
      Real.exp (-Real.pi * s * (1 - τ₁) * R2) * ∑' x, Real.exp (-Real.pi * (s * τ₁) * a x) := by
    refine hasSum_le (fun x ↦ ?_) (sA s hs).hasSum ((sA _ hst1).hasSum.mul_left _)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h0 : 0 ≤ Real.pi * s * (1 - τ₁) := mul_nonneg (mul_nonneg hπ.le hs.le) (sub_nonneg.mpr h1')
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr (hR x))])
  have hle1 : ∑' y, Real.exp (-Real.pi * q y / (s * τ₁)) * θ y ≤
      ∑' y, Real.exp (-Real.pi * q y / s) := by
    refine hasSum_le (fun y ↦ ?_) (summable_mul hQ1 fun _ ↦ (Real.exp_pos _).le).hasSum hQs.hasSum
    have hθ1 := (abs_le.mp (hθ y)).2
    have he := Real.exp_pos (-Real.pi * q y / (s * τ₁))
    have hinv : 1 ≤ τ₁⁻¹ := (one_le_inv₀ h1).2 h1'
    have hmono : Real.exp (-Real.pi * q y / (s * τ₁)) ≤ Real.exp (-Real.pi * q y / s) := by
      apply Real.exp_le_exp.mpr
      have hw : 0 ≤ Real.pi * q y / s := div_nonneg (mul_nonneg hπ.le (hq y)) hs.le
      rw [show -Real.pi * q y / (s * τ₁) = -(Real.pi * q y / s) * τ₁⁻¹ by ring,
        show -Real.pi * q y / s = -(Real.pi * q y / s) by ring]
      nlinarith [mul_nonneg hw (sub_nonneg.mpr hinv)]
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hθ1)]
  have up2 : ∑' x, Real.exp (-Real.pi * (s * τ₁) * a x) ≤
      c * s ^ (-n / 2) * (τ₁ ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / s)) := by
    rw [Pu _ hst1, Real.mul_rpow hs.le h1.le]
    calc c * (s ^ (-n / 2) * τ₁ ^ (-n / 2)) * ∑' y, Real.exp (-Real.pi * q y / (s * τ₁)) * θ y
        ≤ c * (s ^ (-n / 2) * τ₁ ^ (-n / 2)) * ∑' y, Real.exp (-Real.pi * q y / s) :=
          mul_le_mul_of_nonneg_left hle1 (mul_pos hc (mul_pos (Real.rpow_pos_of_pos hs _) hA)).le
      _ = c * s ^ (-n / 2) * (τ₁ ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / s)) := by ring
  have hup : ∑' y, Real.exp (-Real.pi * q y / s) * θ y ≤
      Real.exp (-Real.pi * s * (1 - τ₁) * R2) * (τ₁ ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / s)) := by
    have h := (Pu s hs).symm.le.trans (up1.trans (mul_le_mul_of_nonneg_left up2 hE1.le))
    exact le_of_mul_le_mul_left (h.trans_eq (by ring)) hK
  have hlow : ∑' y, Real.exp (-Real.pi * q y / s) -
      2 * Real.exp (-Real.pi * (1 - τ₂) * l2 / s) * ∑' y, Real.exp (-Real.pi * q y / (s / τ₂)) ≤
      ∑' y, Real.exp (-Real.pi * q y / s) * θ y := by
    refine hasSum_le (fun y ↦ ?_) (hQs.hasSum.sub (hQ2.hasSum.mul_left _))
      (summable_mul hQs fun _ ↦ (Real.exp_pos _).le).hasSum
    have he := Real.exp_pos (-Real.pi * q y / s)
    have hf := Real.exp_pos (-Real.pi * q y / (s / τ₂))
    by_cases hql : q y < l2
    · rw [hl y hql, mul_one]; nlinarith [mul_pos (mul_pos two_pos hE2) hf]
    · have hql : l2 ≤ q y := not_lt.mp hql
      have hef : Real.exp (-Real.pi * q y / s) ≤
          Real.exp (-Real.pi * (1 - τ₂) * l2 / s) * Real.exp (-Real.pi * q y / (s / τ₂)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [div_div_eq_mul_div]
        have key : -Real.pi * q y / s - (-Real.pi * (1 - τ₂) * l2 / s + -Real.pi * q y * τ₂ / s) =
            -(Real.pi * (1 - τ₂) * (q y - l2) / s) := by ring
        have hnn : 0 ≤ Real.pi * (1 - τ₂) * (q y - l2) / s :=
          div_nonneg (mul_nonneg (mul_nonneg hπ.le (sub_nonneg.mpr h2')) (sub_nonneg.mpr hql)) hs.le
        linarith
      have hθ0 := (abs_le.mp (hθ y)).1
      nlinarith [mul_nonneg he.le (by linarith : 0 ≤ θ y + 1)]
  have hfB : ∑' y, Real.exp (-Real.pi * q y / (s / τ₂)) ≤
      τ₂ ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / s) := by
    have m : ∑' x, Real.exp (-Real.pi * (s / τ₂) * a0 x) ≤ ∑' x, Real.exp (-Real.pi * s * a0 x) := by
      refine hasSum_le (fun x ↦ ?_) (sA0 _ hst2).hasSum (sA0 s hs).hasSum
      apply Real.exp_le_exp.mpr
      have hinv : 1 ≤ τ₂⁻¹ := (one_le_inv₀ h2).2 h2'
      have hsle : s ≤ s / τ₂ := by rw [div_eq_mul_inv]; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hinv)]
      nlinarith [mul_nonneg (mul_nonneg hπ.le (ha0 x)) (sub_nonneg.mpr hsle)]
    rw [P0 _ hst2, P0 s hs, Real.div_rpow hs.le h2.le] at m
    have hPT : s ^ (-n / 2) / τ₂ ^ (-n / 2) * τ₂ ^ (-n / 2) = s ^ (-n / 2) := by field_simp [hT.ne']
    have m3 : c * s ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / (s / τ₂)) ≤
        c * s ^ (-n / 2) * (τ₂ ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / s)) := by
      calc c * s ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / (s / τ₂))
          = c * (s ^ (-n / 2) / τ₂ ^ (-n / 2) * τ₂ ^ (-n / 2)) *
              ∑' y, Real.exp (-Real.pi * q y / (s / τ₂)) := by rw [hPT]
        _ = (c * (s ^ (-n / 2) / τ₂ ^ (-n / 2)) * ∑' y, Real.exp (-Real.pi * q y / (s / τ₂))) *
              τ₂ ^ (-n / 2) := by ring
        _ ≤ (c * s ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / s)) * τ₂ ^ (-n / 2) :=
              mul_le_mul_of_nonneg_right m hT.le
        _ = c * s ^ (-n / 2) * (τ₂ ^ (-n / 2) * ∑' y, Real.exp (-Real.pi * q y / s)) := by ring
    exact le_of_mul_le_mul_left m3 hK
  have hfin : (∑' y, Real.exp (-Real.pi * q y / s)) * 1 ≤
      (∑' y, Real.exp (-Real.pi * q y / s)) * (Real.exp (-Real.pi * s * (1 - τ₁) * R2) * τ₁ ^ (-n / 2) +
        2 * (Real.exp (-Real.pi * (1 - τ₂) * l2 / s) * τ₂ ^ (-n / 2))) := by
    nlinarith [mul_le_mul_of_nonneg_left hfB (mul_pos two_pos hE2).le]
  exact le_of_mul_le_mul_left hfin hS0pos

private lemma banaszczyk_covering_radius_type0 {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ V) Λ, y ≠ 0 → ρ ≤ ‖y‖) (u : V) :
    ∃ x ∈ Λ, ‖u - x‖ ≤ finrank ℝ V / (2 * ρ) := by
  rcases Nat.lt_or_ge (finrank ℝ V) 2 with hlt | hge
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h0 | h1
    · have h0' : finrank ℝ V = 0 := Nat.lt_one_iff.1 h0
      exact ⟨0, zero_mem Λ, by simp [finrank_zero_iff_forall_zero.1 h0' u, h0']⟩
    · -- Dimension 1: `Λ = ℤ a` with `(‖a‖^2)⁻¹ • a ∈ Λ*`, so `‖a‖ ≤ 1 / ρ`.
      let b : Basis (Fin 1) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ ((ZLattice.rank ℝ Λ).trans h1)
      let a : V := b 0
      have ha_mem : a ∈ Λ := (b 0).2
      have ha_ne : a ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
      have ha_gen (x : V) (hx : x ∈ Λ) : ∃ k : ℤ, x = (k : ℝ) • a := by
        refine ⟨b.repr ⟨x, hx⟩ 0, ?_⟩
        have hs := b.sum_repr ⟨x, hx⟩
        rw [Fin.sum_univ_one] at hs
        rw [Int.cast_smul_eq_zsmul ℝ]
        exact (congrArg Subtype.val hs).symm
      have ha_norm : ‖a‖ ≤ 1 / ρ := by
        let y : V := (‖a‖ ^ 2)⁻¹ • a
        have hy_dual : y ∈ dualSubmodule (innerₗ V) Λ := by
          intro x hx
          obtain ⟨k, rfl⟩ := ha_gen x hx
          refine ⟨k, ?_⟩
          simp only [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one, y]
          change (k : ℝ) = inner ℝ ((‖a‖ ^ 2)⁻¹ • a) ((k : ℝ) • a)
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            mul_comm (k : ℝ), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 ha_ne)),
            one_mul]
        have hy_ne : y ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 ha_ne))) ha_ne
        have hy_ge : ρ ≤ ‖y‖ := h_dual y hy_dual hy_ne
        have hy_norm : ‖y‖ = ‖a‖⁻¹ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          field_simp [norm_ne_zero_iff.2 ha_ne]
        rw [hy_norm] at hy_ge
        have h1_le : ρ * ‖a‖ ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hy_ge (norm_nonneg a)
          rwa [inv_mul_cancel₀ (norm_ne_zero_iff.2 ha_ne)] at this
        exact (le_div_iff₀ hρ).2 (by linarith)
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, u = t • a := by
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' a ha_ne).mp h1 u
        exact ⟨c, hc.symm⟩
      refine ⟨(round t : ℤ) • a, smul_mem Λ _ ha_mem, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs, h1, Nat.cast_one]
      calc |t - round t| * ‖a‖ ≤ (1 / 2) * (1 / ρ) :=
            mul_le_mul (abs_sub_round t) ha_norm (norm_nonneg _) (by positivity)
        _ = 1 / (2 * ρ) := by ring
  · -- Dimension `n ≥ 2`: Banaszczyk's Gaussian Poisson-summation argument.
    have : DiscreteTopology (dualSubmodule (innerₗ V) Λ) :=
      .of_forall_le_norm hρ fun u hu ↦ h_dual u u.2 (by simpa using hu)
    obtain ⟨sA, sQ, c, hc, PE⟩ := banaszczyk_poisson Λ
    by_contra! hcon
    set n : ℝ := (finrank ℝ V : ℝ)
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hge
    set m : ℝ := n / 2
    have hm1 : 1 ≤ m := by dsimp only [m]; linarith
    have hm0 : 0 < m := by linarith
    set R2 : ℝ := (m / ρ) ^ 2
    set s : ℝ := 18 / 25 * ρ ^ 2 / m
    have hs : 0 < s := by positivity
    have hR (x : Λ) : R2 ≤ ‖(x : V) + -u‖ ^ 2 := by
      have h : m / ρ < ‖(x : V) + -u‖ := by
        rw [← sub_eq_add_neg, norm_sub_rev]
        have hx := hcon x x.2
        have : m / ρ = n / (2 * ρ) := by rw [div_div]
        linarith
      exact pow_le_pow_left₀ (by positivity) h.le 2
    have hl (y : dualSubmodule (innerₗ V) Λ) (hy : ‖(y : V)‖ ^ 2 < ρ ^ 2) :
        Real.cos (2 * Real.pi * inner ℝ (y : V) (-u)) = 1 := by
      have hy0 : (y : V) = 0 := by
        by_contra hy_ne
        have := h_dual y y.2 hy_ne
        nlinarith [norm_nonneg (y : V)]
      simp [hy0]
    have key := banaszczyk_gauss_ineq (X := Λ) (Y := dualSubmodule (innerₗ V) Λ)
      (fun x ↦ ‖(x : V) + -u‖ ^ 2) (fun x ↦ ‖(x : V) + 0‖ ^ 2) (fun y ↦ ‖(y : V)‖ ^ 2)
      (fun y ↦ Real.cos (2 * Real.pi * inner ℝ (y : V) (-u))) n c
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun _ ↦ Real.abs_cos_le_one _) hc 0
      (fun t ht ↦ sA t ht (-u)) (fun t ht ↦ sA t ht 0) sQ
      (fun t ht ↦ PE t ht (-u))
      (fun t ht ↦ by rw [PE t ht 0]; simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one])
      R2 (ρ ^ 2) hR hl s (4 / 9) (1 / 4) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e1 : -Real.pi * s * (1 - 4 / 9) * R2 = -(2 * Real.pi / 5) * m := by
      dsimp only [s, R2]; field_simp [hρ.ne', hm0.ne']; ring
    have e2 : -Real.pi * (1 - 1 / 4) * ρ ^ 2 / s = -(25 * Real.pi / 24) * m := by
      dsimp only [s]; field_simp [hρ.ne', hm0.ne']; ring
    have e3 : -n / 2 = -m := by dsimp only [m]; ring
    rw [e1, e2, e3] at key
    have h_num : 9 / 4 * Real.exp (-(2 * Real.pi / 5)) + 2 * (4 * Real.exp (-(25 * Real.pi / 24))) < 1 := by
      have hpi := Real.pi_gt_d2
      have e_one := Real.exp_one_gt_d9
      have q1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.256 by norm_num)
      have q2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.27 by norm_num)
      have hX : 3.5 < Real.exp (2 * Real.pi / 5) := by
        have h : Real.exp 1.256 ≤ Real.exp (2 * Real.pi / 5) := Real.exp_le_exp.mpr (by linarith)
        have h' : Real.exp 1.256 = Real.exp 1 * Real.exp 0.256 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 0.256]
      have hY : 26 < Real.exp (25 * Real.pi / 24) := by
        have h : Real.exp 3.27 ≤ Real.exp (25 * Real.pi / 24) := Real.exp_le_exp.mpr (by linarith)
        have h' : Real.exp 3.27 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.27 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
        have e3' : 20 < Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
        nlinarith [Real.exp_pos 0.27]
      rw [Real.exp_neg, Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
      have ha : 1 / Real.exp (2 * Real.pi / 5) < 2 / 7 := by
        rw [div_lt_iff₀ (Real.exp_pos _)]; linarith
      have hb : 1 / Real.exp (25 * Real.pi / 24) < 1 / 26 := by
        rw [div_lt_iff₀ (Real.exp_pos _)]; linarith
      linarith
    have factor_le (κ τ : ℝ) (hτ : 0 < τ) (hh : τ⁻¹ * Real.exp (-κ) ≤ 1) :
        Real.exp (-κ * m) * τ ^ (-m) ≤ τ⁻¹ * Real.exp (-κ) := by
      have hkey : Real.exp (-κ * m) * τ ^ (-m) = (τ⁻¹ * Real.exp (-κ)) ^ m := by
        rw [Real.mul_rpow (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le, Real.inv_rpow hτ.le,
          ← Real.rpow_neg hτ.le, ← Real.exp_mul]
        ring
      rw [hkey]
      calc (τ⁻¹ * Real.exp (-κ)) ^ m ≤ (τ⁻¹ * Real.exp (-κ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) hh hm1
        _ = τ⁻¹ * Real.exp (-κ) := Real.rpow_one _
    have hA : 0 < Real.exp (-(2 * Real.pi / 5)) := Real.exp_pos _
    have hB : 0 < Real.exp (-(25 * Real.pi / 24)) := Real.exp_pos _
    have f1 := factor_le (2 * Real.pi / 5) (4 / 9) (by norm_num) (by
      rw [show ((4 : ℝ) / 9)⁻¹ = 9 / 4 by norm_num]; linarith)
    have f2 := factor_le (25 * Real.pi / 24) (1 / 4) (by norm_num) (by
      rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num]; linarith)
    rw [show ((4 : ℝ) / 9)⁻¹ = 9 / 4 by norm_num] at f1
    rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num] at f2
    linarith

/-- Banaszczyk's linear transference theorem for the covering radius. Let `Λ` be a subgroup of a
Euclidean space of dimension `m`. If the nonzero vectors of its dual (the `y` with `⟪y, x⟫ ∈ ℤ` for
all `x ∈ Λ`) have length at least `ρ > 0`, then every vector `u` lies within distance `m / (2 * ρ)`
of some vector of `Λ`. -/
lemma weak_transference_covering_radius (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ}
    (hρ : 0 < ρ) (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (u : E) :
    ∃ x ∈ Λ, ‖u - x‖ ≤ finrank ℝ E / (2 * ρ) := by
  induction hn : finrank ℝ E generalizing E with
  | zero => exact ⟨0, zero_mem Λ, by simp [finrank_zero_iff_forall_zero.1 hn u]⟩
  | succ n ih =>
    by_cases h_disc : DiscreteTopology Λ
    · -- `Λ` is a full-rank lattice; transport to `EuclideanSpace ℝ (Fin (n + 1))` and apply Banaszczyk.
      have : IsZLattice ℝ Λ := ⟨span_eq_top_of_le_norm_dual Λ hρ h_dual⟩
      let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
      let Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
        Λ.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)
      have hmem (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : y ∈ Λ' ↔ e.symm y ∈ Λ :=
        ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
      have : DiscreteTopology Λ' := by
        rw [discreteTopology_iff_isOpen_singleton_zero]
        obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(0 : Λ)} : Set Λ))
        refine isOpen_induced_iff.mpr ⟨e.symm ⁻¹' U, hUopen.preimage e.symm.continuous, ?_⟩
        ext ⟨y, hy⟩
        have h1 : (⟨e.symm y, (hmem y).1 hy⟩ : Λ) ∈ Subtype.val ⁻¹' U ↔ e.symm y = 0 := by
          rw [hUeq]; simp [Subtype.ext_iff]
        simpa [Subtype.ext_iff] using h1
      have : IsZLattice ℝ Λ' := ⟨by
        rw [show (Λ' : Set _) = (e.toLinearEquiv.toLinearMap : E → _) '' (Λ : Set E) by ext y; simp [Λ']]
        rw [← Submodule.map_span, IsZLattice.span_top (K := ℝ), Submodule.map_top]
        exact LinearEquiv.range e.toLinearEquiv⟩
      have h_dual' (y : EuclideanSpace ℝ (Fin (finrank ℝ E)))
          (hy : y ∈ dualSubmodule (innerₗ _) Λ') (hy_ne : y ≠ 0) : ρ ≤ ‖y‖ := by
        have he_mem : e.symm y ∈ dualSubmodule (innerₗ E) Λ := by
          intro x hx
          obtain ⟨k, hk⟩ := hy (e x) ((hmem (e x)).2 (by simpa using hx))
          exact ⟨k, by simpa [e.inner_map_map, ← e.inner_map_map (e.symm y) x] using hk⟩
        simpa [e.symm.norm_map] using h_dual (e.symm y) he_mem (by simpa using hy_ne)
      obtain ⟨x', hx', hnorm⟩ := banaszczyk_covering_radius_type0 Λ' hρ h_dual' (e u)
      refine ⟨e.symm x', (hmem x').1 hx', ?_⟩
      simpa [hn, finrank_euclideanSpace_fin, ← e.norm_map, map_sub, e.apply_symm_apply] using hnorm
    · -- `Λ` is not discrete, so it contains a nonzero vector `b` of length `< 1 / ρ`; project along `b`.
      have h_short : ∃ b ∈ Λ, b ≠ 0 ∧ ‖b‖ < 1 / ρ := by
        by_contra! h_ge
        exact h_disc (.of_forall_le_norm (div_pos one_pos hρ) fun v hv ↦ h_ge v v.2 (by simpa using hv))
      obtain ⟨b, hb, hb_ne, norm_b⟩ := h_short
      let Λ' : Submodule ℤ (ℝ ∙ b)ᗮ :=
        Λ.map ((ℝ ∙ b)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
      have h_dual' (y : (ℝ ∙ b)ᗮ) (hy : y ∈ dualSubmodule (innerₗ _) Λ') (hy_ne : y ≠ 0) : ρ ≤ ‖y‖ :=
        h_dual y (fun z hz ↦ by simpa using hy _ ⟨z, hz, rfl⟩) (by simpa using hy_ne)
      have : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, norm_x⟩ :=
        ih Λ' h_dual' ((ℝ ∙ b)ᗮ.orthogonalProjectionOnto u) (finrank_orthogonal_span_singleton hb_ne)
      obtain ⟨t, ht⟩ : ∃ t : ℝ, ‖u - x - t • b‖ ≤ n / (2 * ρ) :=
        ⟨inner ℝ b u / ‖b‖ ^ 2 - inner ℝ b x / ‖b‖ ^ 2, by
          simpa [starProjection_singleton, sub_sub_sub_comm u, ← sub_smul] using norm_x⟩
      refine ⟨x + round t • b, add_mem hx (smul_mem _ _ hb), ?_⟩
      calc ‖u - (x + round t • b)‖
        _ ≤ ‖u - x - t • b‖ + |t - round t| * ‖b‖ := by
          grw [← sub_sub, norm_sub_le_norm_sub_add_norm_sub _ (t • b), ← Int.cast_smul_eq_zsmul ℝ,
            ← sub_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ n / (2 * ρ) + 1 / 2 * (1 / ρ) := by grw [ht, abs_sub_round, norm_b.le]
        _ = (n + 1 : ℕ) / (2 * ρ) := by push_cast; ring

/-- Short vectors span. If every vector of a finite-dimensional Euclidean space lies within distance
`r > 0` of a set `S`, then the vectors of `S` of length at most `3 r` span the space. -/
lemma span_norm_le_eq_top_of_covering [Module.Finite ℝ E] {S : Set E} {r : ℝ} (hr : 0 < r)
    (h_cover : ∀ u : E, ∃ x ∈ S, ‖u - x‖ ≤ r) :
    span ℝ {x ∈ S | ‖x‖ ≤ 3 * r} = ⊤ := by
  -- A vector `x` of `S` within `r` of a vector `u` of length `2 r` has length at most `3 r` and is
  -- not orthogonal to `u`. So no nonzero vector is orthogonal to all short vectors.
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  by_contra hy_ne
  let u : E := (2 * r / ‖y‖) • y
  have hu_norm : ‖u‖ = 2 * r := by simp [u, norm_smul, abs_of_pos hr, hy_ne]
  obtain ⟨x, hx_mem, hx_near⟩ := h_cover u
  have hx_norm : ‖x‖ ≤ 3 * r := by linarith [norm_sub_norm_le x u, norm_sub_rev x u]
  have hx_span : x ∈ span ℝ {x ∈ S | ‖x‖ ≤ 3 * r} := subset_span ⟨hx_mem, hx_norm⟩
  have h_orth : inner ℝ u x = 0 := inner_left_of_mem_orthogonal hx_span (smul_mem _ _ hy)
  have h_sq : ‖u - x‖ ^ 2 ≤ r ^ 2 := by gcongr
  rw [norm_sub_sq_real, h_orth, hu_norm] at h_sq
  nlinarith [sq_nonneg ‖x‖]

end New

end Transference

/-!
## Dilations, first minimum, height, moderate and rapid functions

* `New.dilationGroup`: pairs `(g, c)` of a unitary matrix `g` and a unit `c` such that `g` scales
  the columns of a matrix `A` by `c` and satisfies `wᴴ J (g v) = wᴴ J v` for `v`, `w` orthogonal to
  `A`, that is, acts trivially on the orthogonal complement modulo its radical.
-/

section Height

open NumberField Matrix

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {R : Type _} [CommRing R] [StarRing R] {m : Type _} (A : Matrix n m R)
  {E : Type*} [Field E] [CMType E]

/-- The dilations along the columns of `A` for the form `J` (implicit, read from the type of the
unitary group `U J`): the pairs `(g, c)` in `U J × Rˣ` such that `g` is the scalar `c` on the
columns of `A` and `wᴴ J g v = wᴴ J v` whenever `Aᴴ J v = 0` and `Aᴴ J w = 0`. The test objects `v`,
`w` are square matrices, standing for families of vectors orthogonal to the columns of `A`. -/
def dilationGroup {J : Matrix n n R} : Subgroup (U J × Rˣ) :=
  Subgroup.ofDiv
    {g : U J × Rˣ |
      ((g.1 : GL n R) : Matrix n n R) * A = g.2 • A ∧
      ∀ v w : Matrix n n R, Aᴴ * (J * v) = 0 → Aᴴ * (J * w) = 0 →
        wᴴ * (J * (((g.1 : GL n R) : Matrix n n R) * v)) = wᴴ * (J * v)}
    ⟨1, by simp⟩ <| by
      rintro ⟨g, c⟩ ⟨hg_scale, hg_form⟩ ⟨k, d⟩ ⟨hk_scale, hk_form⟩
      let M (u : U J) : Matrix n n R := (u : GL n R)
      have M_mul (u u' : U J) : M (u * u') = M u * M u' := rfl
      change M g * A = c • A at hg_scale
      change M k * A = d • A at hk_scale
      refine ⟨?_, fun v w hv hw ↦ ?_⟩
      · -- Multiply by the scalar `d` and use `k * A = d • A`.
        change M (g * k⁻¹) * A = (c * d⁻¹) • A
        rw [← smul_left_cancel_iff d, ← Matrix.mul_smul, ← hk_scale, ← Matrix.mul_assoc, ← M_mul,
          inv_mul_cancel_right, hg_scale, smul_smul, mul_comm c, mul_inv_cancel_left]
      · -- `k⁻¹ * v` is again orthogonal to `A`, because `k` preserves `J` and scales `A`.
        have h_cancel : M k * (M k⁻¹ * v) = v := by simp [M, ← mul_assoc]
        have h_orth : Aᴴ * (J * (M k⁻¹ * v)) = 0 := by
          -- Replace `Aᴴ * J` by `(k * A)ᴴ * J * k` and cancel.
          rw [← Matrix.mul_assoc, ← U.gram_invariant k A]
          simp [M, hk_scale, Matrix.mul_assoc, Units.smul_def, hv]
        -- So neither `k⁻¹` nor `g` changes the pairing with `w`.
        change wᴴ * (J * (M (g * k⁻¹) * v)) = wᴴ * (J * v)
        rw [M_mul, mul_assoc, hg_form _ w h_orth hw, ← hk_form _ w h_orth hw, h_cancel]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s)

/-- The additive map sending y ∈ E^n to the archimedean components of x⁻¹y (`V.vecAtPoint y`), with
x the point of V, as a vector in a Euclidean space indexed by the infinite places and `n`. Its norm
is the length of y. -/
def archCoords : (n → E) →+ EuclideanSpace ℂ (InfinitePlace E × n) :=
  AddMonoidHom.mk'
    (fun y : n → E ↦ WithLp.toLp 2 fun p : InfinitePlace E × n ↦ (V.vecAtPoint y p.2).1 p.1)
    (by aesop)

/-- The set of vectors `y` of the lattice `V.baseLattice` whose length `‖V.archCoords y‖` is at most
`r`. -/
abbrev latticeBall (r : ℝ) : Set (n → E) := {y ∈ V.baseLattice | ‖V.archCoords y‖ ≤ r}

/-- The first minimum cut off at 1: `λ = min(1, inf ‖y‖)`, where `y` runs over the nonzero vectors
of the lattice `V.baseLattice` and `‖y‖` is the norm of `V.archCoords y`. -/
def firstMinimum : ℝ :=
  sInf (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.baseLattice | y ≠ 0}))

/-- The height `ht(g) = 1 / λ`, with `λ` the first minimum cut off at 1 (`New.Space.firstMinimum`)
of the moved space `V.move g`. -/
def height (g : G E s) : ℝ := (V.move g).firstMinimum⁻¹

/-- A function `F` on the adelic unitary group has moderate growth: `|F g| ≤ C * ht(g) ^ B` for all
`g`, for some real `C` and natural number `B`, where `ht` is the height `V.height`. -/
def IsModerate (F : G E s → ℂ) : Prop :=
  ∃ (C : ℝ) (B : ℕ), ∀ g : G E s, ‖F g‖ ≤ C * V.height g ^ B

/-- A function `F` on the adelic unitary group has rapid decay: `|F g| * ht(g) ^ B` is bounded for
every natural number `B`, where `ht` is the height `V.height`. -/
def IsRapid (F : G E s → ℂ) : Prop := ∀ B : ℕ, ∃ C : ℝ, ∀ g : G E s, ‖F g‖ * V.height g ^ B ≤ C

end Space

end New

end Height

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open EuclideanSpace Matrix Finset ComplexOrder Norms.L2Operator Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

omit [CMType E] in
/-- At an infinite place `w`, the standard adelic form `stdForm E s` is the complex hermitian form
with the diagonal matrix `signMatrix s` of the signs `s`. Here `z.1 w` is the complex component at
`w` of an adele `z : 𝔸 E`. -/
lemma stdForm_dotProduct_fst [NumberField E] [NumberField.IsCMField E] (a b : n → 𝔸 E)
    (w : NumberField.InfinitePlace E) :
    (star a ⬝ᵥ stdForm E s *ᵥ b).1 w =
      star (fun i : n ↦ (a i).1 w) ⬝ᵥ signMatrix s *ᵥ fun i : n ↦ (b i).1 w := by
  simp [dotProduct, stdForm, mulVec_diagonal, fst_sum, signMatrix]

/-- A rational vector `a` is zero if its adelic coordinates `V.vecAtPoint a = x⁻¹ a` (`x` the point
of `V`) vanish at one infinite place `w`; `z.1 w` is the component at `w` of an adele `z`. -/
lemma eq_zero_of_vecAtPoint_fst_eq_zero {a : n → E} {w : NumberField.InfinitePlace E}
    (h : (fun i : n ↦ (V.vecAtPoint a i).1 w) = 0) :
    a = 0 := by
  -- Multiply by the point `V.x`, which takes `V.vecAtPoint a` back to the rational vector `a`.
  have h_vec : V.x.val *ᵥ V.vecAtPoint a = toAdele ∘ a := by simp [vecAtPoint]
  ext i
  have h_place := congrArg (fun v : n → 𝔸 E ↦ (v i).1 w) h_vec
  simpa [mulVec, dotProduct, fst_sum, fun j ↦ congrFun h j] using h_place.symm

/-- Moving the point `x` of `V` to `x g`, for `g` in the adelic unitary group, multiplies the adelic
coordinates `x⁻¹ ξ` of a rational vector `ξ` by the matrix of `g⁻¹`. -/
lemma vecAtPoint_move (g : G E s) (ξ : n → E) :
    (V.move g).vecAtPoint ξ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint ξ := by
  change (g⁻¹.adeleMatrix * V.x⁻¹.val) *ᵥ (toAdele ∘ ξ) = g⁻¹.adeleMatrix *ᵥ V.x⁻¹.val *ᵥ
    (toAdele ∘ ξ)
  rw [mulVec_mulVec]

/-- For a rational isometry `γ` of `V` and `g` in `G`, the coordinates of `γ y` at `γ g` are the
coordinates of `y` at `g`. Here `γ` enters `G` as x⁻¹γx, with x the point of `V`
(`New.Space.ratEmbed`), and the coordinates at `g` are those in the moved space `V.move g`. -/
lemma move_ratEmbed_mul_vecAtPoint_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y) =
      (V.move g).vecAtPoint y :=
  calc (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y)
    _ = (V.ratEmbed γ * g)⁻¹.adeleMatrix *ᵥ (V.ratEmbed γ).adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [vecAtPoint_move, ratEmbed_mulVec_vecAtPoint]
    _ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [mulVec_mulVec, ← G.adeleMatrix_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    _ = (V.move g).vecAtPoint y := (vecAtPoint_move g y).symm

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), and `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), we have L_{γg} = γ L_g. Here L_g = E^n ∩ x_f g_f Ô^n is the base lattice of the moved space
`V.move g`, and `γ` enters `G E s` as x⁻¹γx (`New.Space.ratEmbed`). -/
lemma baseLattice_move_ratEmbed_mul (γ : U V.J) (g : G E s) :
    ((V.move (V.ratEmbed γ * g)).baseLattice : Set (n → E)) =
      (fun y : n → E ↦ (γ : Matrix n n E) *ᵥ y) '' (V.move g).baseLattice := by
  -- Membership of `γ y` on the left and of `y` on the right read the same coordinates.
  have h_mem_iff (y : n → E) :
      (γ : Matrix n n E) *ᵥ y ∈ (V.move (V.ratEmbed γ * g)).baseLattice ↔
        y ∈ (V.move g).baseLattice := by
    simp [baseLattice, move_ratEmbed_mul_vecAtPoint_mulVec]
  ext z
  refine ⟨fun hz ↦ ⟨((γ⁻¹ : U V.J) : Matrix n n E) *ᵥ z, ?_, by simp [mulVec_mulVec]⟩, ?_⟩
  · exact (h_mem_iff _).1 (by simpa [mulVec_mulVec] using hz)
  · rintro ⟨y, hy, rfl⟩
    exact (h_mem_iff y).2 hy

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), and `y` in E^n, we have ‖γy‖_{γg} = ‖y‖_g. Here ‖y‖_g is the norm of the archimedean
coordinates of `y` in the moved space `V.move g`, and `γ` enters `G E s` as x⁻¹γx
(`New.Space.ratEmbed`), since x carries the form J to the standard one. -/
lemma norm_archCoords_move_ratEmbed_mul_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    ‖(V.move (V.ratEmbed γ * g)).archCoords ((γ : Matrix n n E) *ᵥ y)‖ =
      ‖(V.move g).archCoords y‖ := by
  simp [archCoords, move_ratEmbed_mul_vecAtPoint_mulVec]

/-- Every rational vector has a nonzero integer multiple in the lattice `V.baseLattice` of the
vectors whose adelic coordinates are integral at the finite places. -/
lemma exists_smul_mem_baseLattice (ξ : n → E) : ∃ N : ℕ, N ≠ 0 ∧ N • ξ ∈ V.baseLattice := by
  simpa [← nsmul_eq_mul, baseLattice] using
    exists_forall_mul_mem_Ô fun i : n ↦ (V.vecAtPoint ξ i).2

/-! ### The first minimum and comparison of lengths -/

/-- A number `l` is at most the first minimum of `V`, cut off at `1`, iff it is at most `1` and at
most the length `‖V.archCoords y‖` of every nonzero vector `y` of the lattice `V.baseLattice`. -/
lemma le_firstMinimum_iff {l : ℝ} :
    l ≤ V.firstMinimum ↔
      l ≤ 1 ∧ ∀ y : n → E, y ∈ V.baseLattice → y ≠ 0 → l ≤ ‖V.archCoords y‖ := by
  have h_bdd : BddBelow
      (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y | y ∈ V.baseLattice ∧ y ≠ 0})) :=
    BddBelow.insert 1 ⟨0, Set.forall_mem_image.2 fun _ _ ↦ norm_nonneg _⟩
  rw [firstMinimum, le_csInf_iff h_bdd (Set.insert_nonempty _ _)]
  simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_ofPred_eq, and_imp]

lemma firstMinimum_le {y : n → E} (hy : y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    V.firstMinimum ≤ ‖V.archCoords y‖ :=
  (le_firstMinimum_iff.mp le_rfl).2 y hy hy_ne

@[simp]
lemma firstMinimum_le_one : V.firstMinimum ≤ 1 := (le_firstMinimum_iff.mp le_rfl).1

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`. If `N * k` is integral at the finite places (`z.2` is the finite part of an adele `z`,
`Ô E` the ring of integral finite adeles) and `η` lies in the lattice of `W`, then `ξ` lies in the
lattice of `V`. -/
lemma mem_baseLattice_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ}
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η)
    (hk_int : ∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) (hη : η ∈ W.baseLattice) :
    ξ ∈ V.baseLattice := by
  -- A finite coordinate of `ξ` is a sum of products `(N * k i j) * (coordinate of η)` in `Ô E`.
  intro i
  have h_coord : (V.vecAtPoint ξ i).2 = ∑ j : m, N * (k i j).2 * (W.vecAtPoint η j).2 := by
    simp [h_crd, mulVec, dotProduct, mul_sum, mul_assoc, snd_sum]
  rw [h_coord]
  exact sum_mem fun j _ ↦ mul_mem (hk_int i j) (hη j)

/-- Let the adelic coordinates `V.vecAtPoint ξ` of `ξ` be `N • k` times those of `η` in a second
space `W`, with `k` of operator norm at most `c` at each infinite place `w` (`z.1 w` is the
component at `w` of an adele `z`). Then the length `‖V.archCoords ξ‖` is at most `N * c` times the
length of `η` in `W`. -/
lemma norm_archCoords_le_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ} {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hk_norm Classical.ofNonempty)
  -- At each infinite place, `‖k v‖ ≤ ‖k‖ * ‖v‖` for the operator norm.
  have h_place (w : NumberField.InfinitePlace E) :
      ∑ i, ‖(V.vecAtPoint ξ i).1 w‖ ^ 2 ≤ N ^ 2 * c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
    let A : Matrix n m ℂ := k.map fun a : 𝔸 E ↦ a.1 w
    let v : EuclideanSpace ℂ m := .toLp 2 fun j ↦ (W.vecAtPoint η j).1 w
    calc ∑ i, ‖(V.vecAtPoint ξ i).1 w‖ ^ 2
      _ = N ^ 2 * ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ ^ 2 := by
        simp [A, v, h_crd, mulVec, norm_sq_eq, ← mul_sum, mul_pow, dotProduct, fst_sum]
      _ ≤ N ^ 2 * (c * ‖v‖) ^ 2 := by
        grw [← hk_norm w]
        gcongr
        exact l2_opNorm_mulVec A v
      _ = N ^ 2 * c ^ 2 * ∑ j, ‖(W.vecAtPoint η j).1 w‖ ^ 2 := by
        rw [mul_pow, norm_sq_eq, mul_assoc]
  -- Square both sides and sum over the places.
  refine le_of_sq_le_sq ?_ (by positivity)
  simpa [mul_pow, norm_sq_eq, Fintype.sum_prod_type, ← mul_sum, archCoords] using
    sum_le_sum fun w (_ : w ∈ univ) ↦ h_place w

/-- If the coordinates of `ξ` in `V` are `N • k` times those of `η` in `W`, with `k` of operator
norm at most `c` at each infinite place, then `ξ` is a lattice vector if `η` is one and `N * k` is
integral at the finite places, and the length of `ξ` is at most `N * c` times that of `η`. -/
lemma mem_and_norm_le_of_vecAtPoint [DecidableEq m] (ξ : n → E)
    {t : m → ℤˣ} (W : Space E m t) (η : m → E) (k : Matrix n m (𝔸 E)) (N : ℕ) {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ((∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) → η ∈ W.baseLattice → ξ ∈ V.baseLattice) ∧
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ :=
  ⟨mem_baseLattice_of_vecAtPoint_eq h_crd, norm_archCoords_le_of_vecAtPoint_eq hk_norm h_crd⟩

/-- Let Ω be a compact subset of G_f, the finite part of the adelic unitary group. There is a
natural number c ≠ 0 with the following property. For γ in the rational unitary group, g and g' in G
and a real R, suppose that g⁻¹γg' (γ embedded by `V.ratEmbed`) has finite part in Ω and operator
norm at most R at every infinite place. If y lies in the lattice of `V.move g'`, then cγy lies in
the lattice of `V.move g` and its length there is at most cR times the length of y in
`V.move g'`. -/
lemma exists_smul_mulVec_mem_latticeBall {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≠ (0 : ℕ), ∀ {γ : U V.J} {g g' : G E s} {R : ℝ},
      (g⁻¹ * V.ratEmbed γ * g').2 ∈ Ω →
      (∀ w : NumberField.InfinitePlace E,
        ‖(((g⁻¹ * V.ratEmbed γ * g').1 w).val.val : Matrix n n ℂ)‖ ≤ R) →
      ∀ y : n → E, y ∈ (V.move g').baseLattice →
        (c : E) • γ *ᵥ y ∈ (V.move g).latticeBall (c * R * ‖(V.move g').archCoords y‖) := by
  -- One integer `c` clears the denominators of all matrices in `Ω`.
  obtain ⟨c, hc, h_integral⟩ := exists_natCast_smul_mem_of_isCompact E
    (hΩ.image_of_continuous fun k : Gf E n ↦ (k.val.val : Matrix n n (𝔸f E)))
    (isOpen_Ô.matrix.mem_nhds (Ô E).matrix.zero_mem)
  refine ⟨c, hc, fun {γ g g' R} h_mem h_norm y hy ↦ ?_⟩
  -- The matrix of `g⁻¹ γ g'` takes the coordinates of `y` at `g'` to those of `γ y` at `g`.
  have h_crd : (V.move g).vecAtPoint ((c : E) • γ *ᵥ y) =
      c • (g⁻¹ * V.ratEmbed γ * g').adeleMatrix *ᵥ (V.move g').vecAtPoint y := by
    simp [vecAtPoint_move, ← ratEmbed_mulVec_vecAtPoint, ← G.adeleMatrix_mul, funext_iff]
  have h_entries : ∀ i j : n, (c : 𝔸f E) * ((g⁻¹ * V.ratEmbed γ * g').adeleMatrix i j).2 ∈ Ô E :=
    h_integral _ ⟨_, h_mem, rfl⟩
  exact ⟨mem_baseLattice_of_vecAtPoint_eq h_crd h_entries hy,
    norm_archCoords_le_of_vecAtPoint_eq (k := (g⁻¹ * V.ratEmbed γ * g').adeleMatrix) h_norm h_crd⟩

variable (V) in
/-- The hermitian form `V.J` takes algebraic integer values on pairs of vectors of the lattice
`V.baseLattice`. -/
lemma isIntegral_form {a b : n → E} (ha : a ∈ V.baseLattice) (hb : b ∈ V.baseLattice) :
    IsIntegral ℤ (star a ⬝ᵥ V.J *ᵥ b) := by
  -- The finite adelic image of the value is a sum of products of integral coordinates.
  have h_fin : (toAdele (star a ⬝ᵥ V.J *ᵥ b)).2 =
      ∑ i : n, star (V.vecAtPoint a i).2 * (V.vecAtPoint b i).2 := by
    rw [← stdForm_vecAtPoint]
    simp [dotProduct, stdForm, mulVec_diagonal, snd_sum]
  rw [← algebraMap_mem_Ô, ← toAdele_apply_snd, h_fin]
  exact sum_mem fun i _ ↦ mul_mem (star_mem_Ô (ha i)) (hb i)

variable (V) in
/-- The coordinates of the rational vector `a` in the basis `V.x` at the infinite place `w`, as a
vector in the Euclidean space `ℂ^n`. -/
def coordsAt (w : NumberField.InfinitePlace E) (a : n → E) : EuclideanSpace ℂ n :=
  .toLp 2 fun i : n ↦ (V.vecAtPoint a i).1 w

variable (V) in
/-- The length of `a` at one infinite place, in the coordinates of `V`, is at most its length
`‖V.archCoords a‖` over all infinite places. -/
lemma norm_coordsAt_le (w : NumberField.InfinitePlace E) (a : n → E) :
    ‖V.coordsAt w a‖ ≤ ‖V.archCoords a‖ := by
  rw [norm_eq, norm_eq, Fintype.sum_prod_type]
  -- The summand at `w` is at most the sum over all infinite places.
  exact Real.sqrt_le_sqrt <| single_le_sum (f := fun v ↦ ∑ i : n, ‖V.archCoords a (v, i)‖ ^ 2)
    (fun v _ ↦ by positivity) (mem_univ w)

variable (V) in
/-- The Cauchy–Schwarz inequality for the form at one infinite place `w`: in the embedding `Φ w`,
the value of the hermitian form `V.J` on `a` and `b` has absolute value at most the product of the
lengths of `a` and `b` at `w`. -/
lemma norm_form_le (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by
  -- At `w` the value is `∑ ± star (a i) * b i` in coordinates.
  have h_place : Φ w (star a ⬝ᵥ V.J *ᵥ b) =
      ∑ i : n, star (V.coordsAt w a i) * (((s i : ℤ) : ℂ) * V.coordsAt w b i) := by
    rw [← toAdele_apply_fst, ← stdForm_vecAtPoint]
    simp [dotProduct, stdForm, mulVec_diagonal, fst_sum, coordsAt]
  calc ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖
    _ ≤ ∑ i : n, ‖V.coordsAt w a i‖ * ‖V.coordsAt w b i‖ := by
      rw [h_place]
      exact norm_sum_le_of_le _ fun i _ ↦ by simp [abs_unit_intCast]
    _ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by
      rw [norm_eq, norm_eq]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable (V) in
/-- At each infinite place `w`, the value of the hermitian form `V.J` on `a` and `b`, embedded by
`Φ w`, has absolute value at most the product of the lengths of `a` and `b` over all infinite
places. -/
lemma norm_form_le_norm_archCoords_mul (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.archCoords a‖ * ‖V.archCoords b‖ := by
  grw [V.norm_form_le w a b, V.norm_coordsAt_le w a, V.norm_coordsAt_le w b]

/-- Two vectors of the lattice of `V` whose lengths have product less than `1` are orthogonal for
the hermitian form `V.J`. -/
lemma form_eq_zero_of_norm_mul_lt_one {a b : n → E} (ha : a ∈ V.baseLattice)
    (hb : b ∈ V.baseLattice) (h_short : ‖V.archCoords a‖ * ‖V.archCoords b‖ < 1) :
    star a ⬝ᵥ V.J *ᵥ b = 0 := by
  -- The value of the form is an algebraic integer whose conjugates have norm less than `1`.
  exact eq_zero_of_forall_norm_lt_one (V.isIntegral_form ha hb) fun w ↦
    (V.norm_form_le_norm_archCoords_mul w a b).trans_lt h_short

/-- A definite space has no nonzero isotropic vector. Let `V` be a hermitian space with a point over
the CM field `E`: a matrix `J = V.J` over `E` and an invertible adelic matrix `x` with `xᴴJx` equal
to `diag(s)` at the infinite places and `1` at the finite places, for signs `s i = ±1` indexed by
the finite type `n`. If all signs are equal and `ξ ∈ E^n` has `ξᴴJξ = 0`, then `ξ = 0`. -/
lemma eq_zero_of_isotropic_of_definite {s : n → ℤˣ} {V : Space E n s}
    (h_definite : ∀ i j : n, s i = s j) (ξ : n → E) (h_iso : star ξ ⬝ᵥ V.J *ᵥ ξ = 0) :
    ξ = 0 := by
  -- Let `v` be the coordinates `x⁻¹ξ` at an infinite place `w`. There the value of the form is
  -- `vᴴ diag(s) v`, which is `± vᴴ v` as all signs are equal.
  ext i
  let w : NumberField.InfinitePlace E := Classical.ofNonempty
  let v : n → ℂ := fun j : n ↦ (V.vecAtPoint ξ j).1 w
  have h_form : star v ⬝ᵥ signMatrix s *ᵥ v = 0 := by
    rw [← stdForm_dotProduct_fst, V.stdForm_vecAtPoint, h_iso]
    simp
  have h_sign : signMatrix s *ᵥ v = ((s i : ℤ) : ℂ) • v := by
    ext j
    simp [signMatrix, mulVec_diagonal, h_definite j i]
  have h_norm : star v ⬝ᵥ v = 0 := by
    rw [h_sign, dotProduct_smul] at h_form
    simpa using h_form
  have h_vec : v = 0 := dotProduct_star_self_eq_zero.1 h_norm
  exact congrFun (eq_zero_of_vecAtPoint_fst_eq_zero h_vec) i

/-! ### Lower bounds for the first minimum -/

/-- If all signs are equal, so that `V` is definite, then its first minimum is at least `1`: every
nonzero lattice vector has length at least `1`. -/
lemma one_le_firstMinimum (h_definite : ∀ i j : n, s i = s j) : 1 ≤ V.firstMinimum := by
  -- A lattice vector of length less than `1` is isotropic, hence zero.
  refine le_firstMinimum_iff.2 ⟨le_rfl, fun y hy hy_ne ↦ le_of_not_gt fun h_short ↦ ?_⟩
  have h_iso : star y ⬝ᵥ V.J *ᵥ y = 0 := form_eq_zero_of_norm_mul_lt_one hy hy
    ((mul_le_of_le_one_right (norm_nonneg _) h_short.le).trans_lt h_short)
  exact hy_ne (eq_zero_of_isotropic_of_definite h_definite y h_iso)

/-- Let `V` be a hermitian space with a point over the CM field `E`: a matrix `J` and an adelic `x`
with `xᴴJx = diag(s)` at the infinite places and `1` at the finite places. If all signs `s i` are
equal, so that `V` is definite, then for every `g` in the adelic unitary group `G E s` the moved
space `V.move g`, with point `xg`, has `firstMinimum` equal to `1`. Here `firstMinimum` is
`min(1, inf ‖y‖)`, with `y` running over the nonzero vectors of `baseLattice` and `‖y‖` the norm of
`archCoords y`. -/
lemma firstMinimum_move_eq_one (h_definite : ∀ i j : n, s i = s j) (g : G E s) :
    (V.move g).firstMinimum = 1 :=
  le_antisymm firstMinimum_le_one (one_le_firstMinimum h_definite)

variable (V) in
/-- The lattice of `V` is discrete: only finitely many of its vectors have length at most `r`. -/
lemma finite_latticeBall (r : ℝ) : (V.latticeBall r).Finite := by
  -- The coordinates of these vectors lie in a compact box, and `E ^ n` is discrete in `𝔸 ^ n`.
  let box : Set (n → 𝔸 E) := Set.univ.pi fun _ ↦ Metric.closedBall 0 r ×ˢ Ô E
  have h_box : IsCompact box :=
    isCompact_univ_pi fun _ ↦ (isCompact_closedBall 0 r).prod isCompact_Ô
  have h_finite : (V.vecAtPoint ⁻¹' box).Finite :=
    isCovolOneLattice_ratVectors.finite_preimage (h_box.preimage_smul V.x⁻¹)
  refine h_finite.subset fun y ⟨h_mem, h_le⟩ i _ ↦ ⟨?_, h_mem i⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonempty]
  exact fun w ↦ (PiLp.norm_apply_le (V.archCoords y) (w, i)).trans h_le

/-- A nonzero rational vector has positive length. -/
lemma norm_archCoords_pos {y : n → E} (hy_ne : y ≠ 0) : 0 < ‖V.archCoords y‖ := by
  refine norm_pos_iff.2 fun h_zero ↦ hy_ne ?_
  exact eq_zero_of_vecAtPoint_fst_eq_zero (w := Classical.ofNonempty)
    (funext fun i ↦ show V.archCoords y (Classical.ofNonempty, i) = 0 by simp [h_zero])

/-- The first minimum of `V`, cut off at `1`, is positive. -/
lemma firstMinimum_pos : 0 < V.firstMinimum := by
  -- By discreteness only finitely many lengths are at most `1`. Let `l` be the least of `1` and
  -- the nonzero ones among them.
  let S : Set ℝ := insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.latticeBall 1 | y ≠ 0})
  have hS : S.Finite := (((V.finite_latticeBall 1).sep _).image _).insert 1
  obtain ⟨l, hl_mem, hl_least⟩ := Set.exists_min_image S id hS (Set.insert_nonempty _ _)
  have hl_pos : 0 < l := by
    obtain rfl | ⟨y, ⟨-, hy_ne⟩, rfl⟩ := hl_mem
    exacts [one_pos, norm_archCoords_pos hy_ne]
  have hl_one : l ≤ 1 := hl_least 1 (Set.mem_insert _ _)
  refine hl_pos.trans_le (le_firstMinimum_iff.2 ⟨hl_one, fun y hy hy_ne ↦ ?_⟩)
  obtain h_short | h_long := le_total ‖V.archCoords y‖ 1
  · exact hl_least _ (Set.mem_insert_of_mem _ ⟨y, ⟨⟨hy, h_short⟩, hy_ne⟩, rfl⟩)
  · exact hl_one.trans h_long

end New.Space

end FirstMinimum

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

section ShortBasis

open NumberField Matrix Submodule Fintype Finset RealInnerProductSpace Prod

namespace New.Space

variable {E n : Type*} [Field E] [CMType E]
variable [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {N : ℕ} [NeZero N]

/-- Let `V` be a hermitian space over the CM field `E`, given by a matrix `V.J` over `E` and a point
`x`, and let `V.baseLattice = E^n ∩ x_f Ô^n` be the `y` with `x⁻¹ y` integral at the finite places.
Let `d` be in the different of `E` and `a ∈ E ^ n`. If the trace from `E` to `ℚ` of `ξᴴ V.J a` is an
integer for every `ξ` in `V.baseLattice`, then `d • a` lies in `V.baseLattice`. -/
lemma smul_mem_baseLattice_of_trace_int {d : 𝓞 E} (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    {a : n → E} (h_trace : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, (Algebra.trace ℚ E (star ξ ⬝ᵥ V.J *ᵥ a) : ℝ) = k) :
    d.val • a ∈ V.baseLattice := by
  intro i
  change (V.vecAtPoint (d.val • a) i).2 ∈ Ô E
  -- The character `ψf` kills the pairing of `a` with every integral finite adelic vector `y`: the
  -- condition is closed, so the dense rational vectors suffice.
  have h_dense : DenseRange fun (ξ : n → E) (i : n) ↦ (V.vecAtPoint ξ i).2 := by
    have h_factor : (fun (ξ : n → E) (i : n) ↦ (V.vecAtPoint ξ i).2) =
        (fun y : n → 𝔸f E ↦ V.xFin⁻¹ • y) ∘ Pi.map fun _ : n ↦ algebraMap E (𝔸f E) := by
      funext ξ i
      -- `-coe_units_inv` keeps the inverse of the point in the form that `map_inv` produces.
      simp [-coe_units_inv, xFin, ← map_inv, mulVec, vecAtPoint, dotProduct, snd_sum,
        Units.smul_def]
    rw [h_factor]
    exact (MulAction.surjective V.xFin⁻¹).denseRange.comp
      (.piMap fun _ ↦ denseRange_algebraMap_finAdele) (by fun_prop)
  have h_char : ∀ y : n → 𝔸f E, (∀ i ∈ Set.univ, y i ∈ (Ô E : Set (𝔸f E))) →
      ψf E (star y ⬝ᵥ snd ∘ V.vecAtPoint a) = 1 := by
    refine isClosed_property h_dense
      (isClosed_imp (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ô)
        (isClosed_eq (by fun_prop) continuous_one)) fun ξ hξ ↦ ?_
    obtain ⟨k, hk⟩ := h_trace ξ fun j ↦ hξ j trivial
    have h_pair : (star fun j : n ↦ (V.vecAtPoint ξ j).2) ⬝ᵥ snd ∘ V.vecAtPoint a =
        algebraMap E (𝔸f E) (star ξ ⬝ᵥ V.J *ᵥ a) := by
      rw [← toAdele_apply_snd, ← stdForm_vecAtPoint]
      simp [dotProduct, stdForm, mulVec_diagonal, snd_sum]
    rw [h_pair, ψf_coe]
    exact fourierChar_eq_one_iff.2 ⟨k, hk⟩
  -- So the finite part of each coordinate of `V.vecAtPoint a` lies in the inverse different.
  have h_inv_diff (u : 𝔸f E) (hu : u ∈ Ô E) : ψf E (u * (V.vecAtPoint a i).2) = 1 := by
    simpa using h_char (Pi.single i (star u)) (by simp [star_mem_Ô, hu, Pi.single_apply, apply_ite])
  simpa [↓map_smulₛₗ] using forall_ψf_mul_eq_one_iff.1 h_inv_diff d h_diff

/-- For `d` in `E` and a vector `x` of the archimedean coordinate space, the real inner product of
`x` with the coordinates of `(2 / d) ξ`, written with the components `(V.vecAtPoint ξ i).1 w` at the
infinite places `w` and the embeddings `Φ w` of `E`: the factor `1 / d` moves onto `x` as division
by the conjugate of `Φ w d`. -/
lemma inner_archCoords_two_div_smul (d : E) (x : EuclideanSpace ℂ (InfinitePlace E × n))
    (ξ : n → E) : ⟪x, V.archCoords ((2 / d) • ξ)⟫ = ∑ w : InfinitePlace E,
      2 * (∑ i : n, star ((V.vecAtPoint ξ i).1 w) * (x ⟨w, i⟩ / star (Φ w d))).re := by
  have h_term (z v e : ℂ) : ⟪z, 2 / e * v⟫ = 2 * (star v * (z / star e)).re := by
    simp [inner, div_eq_mul_inv]
    ring
  have h_smul : V.archCoords ((2 / d) • ξ) =
      WithLp.toLp 2 fun p : InfinitePlace E × n ↦ 2 / Φ p.1 d * (V.vecAtPoint ξ p.2).1 p.1 := by
    simp [archCoords, map_ofNat]
  simp only [h_smul, PiLp.inner_apply, sum_prod_type, h_term, mul_sum, Complex.re_sum]

/-- Let `V` be a hermitian space with a point, `d` a nonzero element of the different of `E`, and
`x` a nonzero vector of the Euclidean space indexed by the infinite places and `n`. Suppose the
real inner product of `x` with `V.archCoords ((2 / d) ξ)` is an integer for every `ξ` in
`V.baseLattice = E^n ∩ x_f Ô^n`. Here `V.archCoords` sends a vector to the archimedean components of
its image under the inverse of the point. Then `‖x‖ ≥ V.firstMinimum`, which is
`min(1, least length of a nonzero lattice vector)`. -/
lemma firstMinimum_le_norm_of_inner_int {d : 𝓞 E} (hd : d ≠ 0)
    (h_diff : d ∈ differentIdeal ℤ (𝓞 E)) {x : EuclideanSpace ℂ (InfinitePlace E × n)}
    (hx_ne : x ≠ 0)
    (h_int : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ = k) :
    V.firstMinimum ≤ ‖x‖ := by
  -- With `t = (x_V⁻¹)ᴴ (x / star d)` at the infinite places (x_V the point of `V`), pairing with
  -- `x` becomes a dot product with `t`. It will turn out that `t = J a` at the infinite places,
  -- with `d • a` in the lattice and as long as `x`.
  let t : n → 𝔸 E := V.x⁻¹.1ᴴ *ᵥ fun i : n ↦
    (fun w : InfinitePlace E ↦ x ⟨w, i⟩ / star (Φ w d), 0)
  have h_pair (ξ : n → E) :
      ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ =
        ∑ w : InfinitePlace E, 2 * ((star (toAdele ∘ ξ) ⬝ᵥ t).1 w).re := by
    rw [inner_archCoords_two_div_smul]
    simp [t, ↓← star_mulVec_dotProduct, vecAtPoint, dotProduct, fst_sum]
  -- Every rational vector has a multiple in the lattice, so the coordinates of `t` pair rationally
  -- with `E`. Hence they come from `E`: `t` is `V.J *ᵥ a` at the infinite places.
  have h_rat (i : n) (b : E) : ∃ q : ℚ, ∑ w : InfinitePlace E, 2 * (Φ w b * (t i).1 w).re = q := by
    obtain ⟨M, hM, h_mem⟩ := V.exists_smul_mem_baseLattice (Pi.single i (star b))
    obtain ⟨k, hk⟩ := h_int _ h_mem
    have h_eq : (M : ℝ) * ∑ w : InfinitePlace E, 2 * (Φ w b * (t i).1 w).re = k := by
      rw [smul_comm, map_nsmul, inner_smul_right_eq_smul, h_pair, nsmul_eq_mul] at hk
      simpa [dotProduct, Pi.single_apply, apply_ite] using hk
    exact ⟨k / M, by simp [← h_eq, hM]⟩
  choose c hc using fun i : n ↦ exists_eq_Φ_of_forall_sum_re_rat (h_rat i)
  obtain ⟨a, rfl⟩ : ∃ a : n → E, V.J *ᵥ a = c := mulVec_surjective_iff_isUnit.2 V.isUnit_J c
  -- Apply `(x_V)ᴴ` to `t = J a` at `w`: by `map_J` the sides agree up to the factor `d` and the
  -- signs `s`.
  have h_abs (w : InfinitePlace E) (i : n) :
      ‖x ⟨w, i⟩‖ = ‖Φ w d.val * (V.vecAtPoint a i).1 w‖ := by
    have h_left : ((V.x.1ᴴ *ᵥ t) i).1 w = x ⟨w, i⟩ / star (Φ w d) := by
      simp [t, ← conjTranspose_mul]
    have h_right : ((V.x.1ᴴ *ᵥ t) i).1 w = (s i : ℤ) * (V.vecAtPoint a i).1 w := by
      trans ((V.x.1ᴴ *ᵥ V.J.map toAdele *ᵥ toAdele ∘ a) i).1 w
      · simp [mulVec, hc, dotProduct, fst_sum]
      · simp [map_J, ← mul_assoc, ← conjTranspose_mul, ← (diagonal _).mulVec_mulVec, vecAtPoint,
          stdForm, mulVec_diagonal]
    rw [h_left, div_eq_iff (by simp [hd])] at h_right
    simp [h_right, abs_unit_intCast, mul_comm]
  have h_norm : ‖x‖ = ‖V.archCoords (d.val • a)‖ := by
    simp [PiLp.norm_eq_of_L2, archCoords, h_abs, -algebraMap_smul]
  rw [h_norm]
  refine V.firstMinimum_le (fun i ↦ ?_) fun h0 ↦ hx_ne (by simpa [h0] using h_norm)
  -- It remains to see that `d • a` is in the lattice, which holds as ξᴴJa has integral trace for
  -- ξ in the lattice.
  refine V.smul_mem_baseLattice_of_trace_int h_diff (fun ξ hξ ↦ ?_) i
  obtain ⟨k, hk⟩ := h_int ξ hξ
  refine ⟨k, ?_⟩
  calc (Algebra.trace ℚ E (star ξ ⬝ᵥ V.J *ᵥ a) : ℝ)
    _ = ∑ w : InfinitePlace E, 2 * (Φ w (star ξ ⬝ᵥ V.J *ᵥ a)).re := trace_eq_sum_Φ _
    _ = ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ := by simp [h_pair, hc, dotProduct, fst_sum]
    _ = k := hk

/-- Approximation by lattice vectors. Let `d` be a nonzero element of the different of `E`. Every
point `u` of the archimedean coordinate space lies within `(2 f n)² / λ` of the archimedean
coordinates of `(2 / d) a` for some `a` in the lattice `V.baseLattice`. Here `n` in the bound means
`Fintype.card n`, and `f` is the number of infinite places. `λ` is the first minimum
`V.firstMinimum` of `V`, cut off at `1`. -/
lemma exists_norm_sub_archCoords_le {d : 𝓞 E} (hd : d ≠ 0) (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    (u : EuclideanSpace ℂ (InfinitePlace E × n)) :
    ∃ a ∈ V.baseLattice, ‖u - V.archCoords ((2 / d.val) • a)‖ ≤
      (Core.numInfPlaces E * Fintype.card n : ℝ) / V.firstMinimum := by
  -- Banaszczyk linear transference for `2 d⁻¹ L` in real dimension `2 f n`: `2 f n / (2 λ) = f n / λ`.
  let Λ : Submodule ℤ (EuclideanSpace ℂ (InfinitePlace E × n)) :=
    (V.baseLattice.map
      (.mk' (fun ξ : n → E ↦ V.archCoords ((2 / d.val) • ξ)) (by simp))).toIntSubmodule
  have h_dual (x : EuclideanSpace ℂ (InfinitePlace E × n))
      (hx : x ∈ LinearMap.BilinForm.dualSubmodule (innerₗ _) Λ) (hx_ne : x ≠ 0) :
      V.firstMinimum ≤ ‖x‖ :=
    V.firstMinimum_le_norm_of_inner_int hd h_diff hx_ne fun ξ hξ ↦
      let ⟨k, hk⟩ := hx _ ⟨ξ, hξ, rfl⟩
      ⟨k, by simpa using hk.symm⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, h_near⟩ :=
    weak_transference_covering_radius Λ V.firstMinimum_pos h_dual u
  refine ⟨a, ha, h_near.trans_eq ?_⟩
  simp only [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_prod, Core.numInfPlaces]
  push_cast
  field_simp [V.firstMinimum_pos.ne']

/-- A set `S` of rational vectors spans `E ^ n` over `E` if the archimedean coordinates
`V.archCoords ξ` (the components of `x⁻¹ ξ` at the infinite places, `x` the point of `V`) of its
members span their space over `ℝ`. -/
lemma span_eq_top_of_span_archCoords {S : Set (n → E)}
    (h_span : span ℝ (V.archCoords '' S) = ⊤) : span E S = ⊤ := by
  -- A linear form `φ` on `E ^ n` extends at a place `w` to a real linear map `ψ` on the
  -- coordinate space. If `φ` vanishes on `S`, then `ψ = 0`, so `φ = 0`.
  by_contra h_ne
  obtain ⟨φ, hφ_ne, hφ⟩ := (span E S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h_ne)
  let w : InfinitePlace E := Classical.arbitrary _
  let ψ : EuclideanSpace ℂ (InfinitePlace E × n) →ₗ[ℝ] ℂ :=
    { toFun u := ∑ i : n, (∑ j : n, (V.x.val i j).1 w * u (w, j)) * Φ w (φ (Pi.single i 1))
      map_add' u v := by simp [mul_add, add_mul, sum_add_distrib]
      map_smul' t u := by simp [mul_sum, sum_mul, mul_assoc, mul_left_comm] }
  have h_extend (ξ : n → E) : ψ (V.archCoords ξ) = Φ w (φ ξ) := by
    have h_frame (i : n) : ∑ j : n, (V.x.val i j).1 w * V.archCoords ξ (w, j) = Φ w (ξ i) := by
      simpa [mulVec, dotProduct, fst_sum, archCoords] using congrArg (fun v : n → 𝔸 E ↦ (v i).1 w)
        (show V.x.val *ᵥ V.vecAtPoint ξ = toAdele ∘ ξ by simp [vecAtPoint])
    have h_sum : φ ξ = ∑ i : n, ξ i * φ (Pi.single i 1) := by
      simpa using congrArg φ (pi_eq_sum_univ' ξ)
    simp [ψ, h_frame, h_sum]
  have hψ : ψ = 0 := LinearMap.ext_on h_span <| Set.forall_mem_image.2 fun ξ hξ ↦ by
    simp [h_extend, LinearMap.mem_ker.1 (hφ (subset_span hξ))]
  exact hφ_ne (LinearMap.ext fun ξ ↦ by simpa [hψ] using (h_extend ξ).symm)

section

variable {E n : Type*} [Field E] [NumberField E] [Fintype n]

instance : NeZero (differentIdeal ℤ (𝓞 E)).absNorm :=
  ⟨mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot⟩

variable (E n) in
/-- The constant `2 N (f n)` in the bound for short bases, where `f` is the number of infinite
places of `E` and `n` is the rank (from Banaszczyk linear transference). -/
noncomputable abbrev shortBasisConst (N : ℕ) : ℕ :=
  2 * N * (Core.numInfPlaces E * Fintype.card n)

end

/-- Short bases. `V` is a hermitian space with a point: a matrix `J` over `E` and `x ∈ GL_n(𝔸)` with
`xᴴJx` equal to `diag(s)` at the infinite places and `1` at the finite places. Let `N ≠ 0` be a
natural number in the different of `E`. The lattice `V.baseLattice` contains a basis of `E ^ n`, the
columns of `Y`, whose vectors `y` have length `‖V.archCoords y‖` at most `2 N (f n) / λ`. Here `n`
in the bound means `Fintype.card n`, `f` is the number of infinite places and `λ` the first minimum
of `V`, cut off at `1`. -/
lemma exists_short_basis (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ V.latticeBall (shortBasisConst E n N / V.firstMinimum) := by
  -- The vectors `(2 / N) a`, for `a` in the lattice, come within `r` of every point. So those of
  -- length at most `3 r` span, and then `a` has length at most `3 r N / 2 ≤ 2 N (f n) / λ`.
  suffices h_top : span E (V.latticeBall (shortBasisConst E n N / V.firstMinimum)) = ⊤ from
    exists_GL_col_mem_of_span _ h_top.ge
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  let r : ℝ := (Core.numInfPlaces E * card n : ℝ) / V.firstMinimum
  have hr : 0 < r := div_pos (by positivity) V.firstMinimum_pos
  have h_scale (a : n → E) :
      V.archCoords ((2 / (N : 𝓞 E).val) • a) = (2 / N : ℝ) • V.archCoords a := by
    simp [div_eq_inv_mul, mul_smul, map_inv_natCast_smul _ E ℝ, two_smul]
  have hN : (0 : ℝ) < N := mod_cast NeZero.pos N
  have h_span : span ℝ {x ∈ (fun a : n → E ↦ (2 / N : ℝ) • V.archCoords a) '' V.baseLattice |
      ‖x‖ ≤ 3 * r} = ⊤ :=
    span_norm_le_eq_top_of_covering hr fun u ↦
      let ⟨a, ha, h_near⟩ := V.exists_norm_sub_archCoords_le NeZero.out h_diff u
      ⟨_, ⟨a, ha, (h_scale a).symm⟩, h_near⟩
  refine V.span_eq_top_of_span_archCoords (top_unique (h_span.ge.trans (span_le.2 ?_)))
  rintro _ ⟨⟨a, ha, rfl⟩, h_short⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h_short
  refine smul_mem _ _ (subset_span ⟨a, ⟨ha, ?_⟩, rfl⟩)
  calc ‖V.archCoords a‖
    _ ≤ (2 / N : ℝ)⁻¹ * (3 * r) := (le_inv_mul_iff₀ (by positivity)).2 h_short
    _ ≤ shortBasisConst E n N / V.firstMinimum := by
      simp only [r, shortBasisConst, Nat.cast_mul, Nat.cast_ofNat]
      refine (le_div_iff₀ V.firstMinimum_pos).2 ?_
      have h_nonneg : (0 : ℝ) ≤ (N : ℝ) * ((Core.numInfPlaces E : ℝ) * (card n : ℝ)) := by positivity
      linarith [show (2 / (N : ℝ))⁻¹ * (3 * ((Core.numInfPlaces E : ℝ) * (card n : ℝ) / V.firstMinimum)) *
        V.firstMinimum = (3 / 2 : ℝ) * ((N : ℝ) * ((Core.numInfPlaces E : ℝ) * (card n : ℝ))) by
          field_simp [hN.ne', V.firstMinimum_pos.ne']]

/-- Short bases in the standard space `New.stdSpace`, which has all signs `1` and so is definite.
Let `N ≠ 0` be a natural number in the different of `E` and `g` a finite adelic unitary matrix. Some
`Y` in `GL n E` has `g⁻¹ Y` integral (all entries in `Ô E`, `New.IsIntMatrix`) and entries of
absolute value at most `6 N (f n)²` at every complex embedding, where `f` is the number of infinite
places. -/
lemma exists_short_basis_stdSpace (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : Gf E n) :
    ∃ Y : GL n E,
      IsIntMatrix (Ô E)
        ((g⁻¹.val.val : Matrix n n (𝔸f E)) * Y.val.map (algebraMap E (𝔸f E))) ∧
      ∀ (φ : E →+* ℂ) (i j : n), ‖φ (Y i j)‖ ≤ shortBasisConst E n N := by
  -- Take a short basis at the point `(1, g)` of the standard space, which is definite.
  let P : Space E n (fun _ : n ↦ 1) := (stdSpace E n).move (1, g)
  obtain ⟨Y, hY⟩ : ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ P.latticeBall (shortBasisConst E n N / P.firstMinimum) :=
    P.exists_short_basis h_diff
  choose h_mem h_norm using hY
  refine ⟨Y, fun i j ↦ ?_, fun φ i j ↦ ?_⟩
  · -- An entry of `g⁻¹ Y` is a finite coordinate of a column of `Y` at the point `(1, g)`.
    have h_entry : (g⁻¹.val.val * Y.val.map (algebraMap E (𝔸f E))) i j =
        (P.vecAtPoint (Y.val.col j) i).2 := by
      simp [P, ↓vecAtPoint_move, Matrix.mul_apply, Matrix.mulVec, dotProduct, vecAtPoint, snd_sum]
    rw [h_entry]
    exact h_mem j i
  -- Here `1 ≤ firstMinimum`, and the norm of a column bounds its coordinate at the place of `φ`.
  have h_min : 1 ≤ P.firstMinimum := one_le_firstMinimum fun _ _ ↦ rfl
  have h_abs : ‖φ (Y i j)‖ = ‖P.archCoords (Y.val.col j) (.mk φ, i)‖ := by
    simp [P, archCoords, ↓vecAtPoint_move, Matrix.mulVec, dotProduct, ← InfinitePlace.apply,
      vecAtPoint, fst_sum, Matrix.one_apply]
  calc ‖φ (Y i j)‖
    _ ≤ ‖P.archCoords (Y.val.col j)‖ := h_abs.trans_le (PiLp.norm_apply_le _ _)
    _ ≤ shortBasisConst E n N / P.firstMinimum := h_norm j
    _ ≤ shortBasisConst E n N := div_le_self (Nat.cast_nonneg _) h_min

end New.Space

end ShortBasis

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

section FirstMinimumSum

open Function New Space EuclideanSpace

/-- The shortest vector length, cut off at 1 (`New.Space.firstMinimum`), of the lattice of V ⊕ W
(`New.Space.sum`) moved by the block sum `G.sum (g, h)` is at least the minimum of those of V moved
by g and W moved by h. -/
lemma New.Rows.inf_le_firstMinimum_sum {E n n' : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {g : G E s}
    {h : G E s'} {V : Space E n s} {W : Space E n' s'} :
    (V.move g).firstMinimum ⊓ (W.move h).firstMinimum ≤
      ((V.sum W).move (G.sum (g, h))).firstMinimum := by
  refine le_firstMinimum_iff.2 ⟨by simp [firstMinimum_le_one], fun y hy hy₀ ↦ ?_⟩
  -- both components of `y` are lattice vectors, and their squared lengths add up
  obtain ⟨h_inl, h_inr⟩ :
      y ∘ .inl ∈ (V.move g).baseLattice ∧ y ∘ .inr ∈ (W.move h).baseLattice := by
    simpa [baseLattice, ↓vecAtPoint_move, vecAtPoint, sum, comp_def, ← map_inv,
      Matrix.fromBlocks_mulVec] using hy
  have h_sq : ‖((V.sum W).move (.sum (g, h))).archCoords y‖ ^ 2 =
      ‖(V.move g).archCoords (y ∘ .inl)‖ ^ 2 + ‖(W.move h).archCoords (y ∘ .inr)‖ ^ 2 := by
    simp [norm_sq_eq, archCoords, ↓vecAtPoint_move, vecAtPoint, sum, comp_def, ← map_inv,
      Fintype.sum_prod_type, Matrix.fromBlocks_mulVec, Finset.sum_add_distrib]
  -- one of the components is nonzero, and it is not longer than `y`
  obtain h_left | h_right := Sum.exists.1 (ne_iff.1 hy₀)
  · exact inf_le_left.trans <| (firstMinimum_le h_inl (ne_iff.2 h_left)).trans <|
      le_of_sq_le_sq (by simp [h_sq]) (norm_nonneg _)
  · exact inf_le_right.trans <| (firstMinimum_le h_inr (ne_iff.2 h_right)).trans <|
      le_of_sq_le_sq (by simp [h_sq]) (norm_nonneg _)

end FirstMinimumSum

end
