import Lib.General.Algebra.AdicCompletion

/-!
# Power series that are integral in a system of formal parameters

Let `K` be a commutative topological ring, `R` a subring, `σ` a finite set of variables and
`X : σ → MvPowerSeries σ K` a family of series without constant term (a *frame*: the formal
parameters, written as series in other coordinates, for instance the Lie coordinates of a formal
group).  A series `f` in the variables `σ` is *integral in the frame* if `f = g(X)` for a series
`g` with coefficients in `R`.

## Main definitions

* `Cubical.intHom R hX`: the ring homomorphism `g ↦ g(X)` from the series over `R`.
* `Cubical.IntUnits R hX`: the subgroup of the units of `MvPowerSeries σ K` formed by the series
  with constant coefficient `1` that are integral in the frame.

## Main results

* `Cubical.coeff_subst_eq_sum`: a coefficient of `f(a)` is a finite sum.
* `Cubical.tendsto_subst`: substitution is continuous, in the series and in the substituted
  family, for the topology of coefficientwise convergence.
* `Cubical.subst_mem_range_intHom`: an integral series stays integral under a substitution that
  carries the parameters of one frame to integral series of another.
* `Cubical.mem_range_intHom_of_tendsto`: if the frame has a right inverse and `R` is closed, a
  coefficientwise limit of integral series is integral.
* `Cubical.tendsto_pow_one`: over `ℂ_[p]`, `f ^ N n → 1` coefficientwise when `f` has constant
  coefficient `1` and `p ^ n ∣ N n`.
-/

open MvPowerSeries Filter Topology

open scoped MvPowerSeries.WithPiTopology

namespace Cubical

section FiniteSum

variable {σ τ K : Type*} [CommRing K]

/-- A monomial in series without constant term has no coefficient of degree less than its own
degree. -/
theorem coeff_prod_pow_eq_zero {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0)
    {d : σ →₀ ℕ} {e : τ →₀ ℕ} (h : e.degree < d.degree) :
    coeff e (d.prod fun s k ↦ a s ^ k) = 0 := by
  apply coeff_of_lt_order
  refine lt_of_lt_of_le (b := (d.degree : ℕ∞)) (by exact_mod_cast h) ?_
  rw [Finsupp.prod]
  refine le_trans ?_ (le_order_prod _ _)
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact Finset.sum_le_sum fun s _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (ha s)

variable [Finite σ]

/-- A coefficient of `f(a)`, for a family `a` without constant terms, is a finite sum over the
monomials of `f` of degree at most the degree of the coefficient. -/
theorem coeff_subst_eq_sum {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0)
    (f : MvPowerSeries σ K) (e : τ →₀ ℕ) :
    coeff e (f.subst a) = ∑ d ∈ (Finsupp.finite_of_degree_le (σ := σ) e.degree).toFinset,
      coeff d f * coeff e (d.prod fun s k ↦ a s ^ k) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha)]
  rw [finsum_eq_sum_of_support_subset _
    (s := (Finsupp.finite_of_degree_le (σ := σ) e.degree).toFinset)]
  · rfl
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    change d.degree ≤ e.degree
    by_contra hlt
    exact hd (by rw [coeff_prod_pow_eq_zero ha (not_le.1 hlt), smul_zero])

/-- The constant coefficient of `f(a)` is that of `f` when the family `a` has no constant
terms. -/
theorem constantCoeff_subst_of_zero {a : σ → MvPowerSeries τ K}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ K) :
    constantCoeff (f.subst a) = constantCoeff f := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum ha]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro d hd hd0
    rw [Set.Finite.mem_toFinset] at hd
    exact absurd ((Finsupp.degree_eq_zero_iff d).1 (Nat.le_zero.1 (by simpa using hd))) hd0
  · intro h
    exact absurd ((Set.Finite.mem_toFinset _).2
      (show (0 : σ →₀ ℕ).degree ≤ (0 : τ →₀ ℕ).degree by simp)) h

omit [Finite σ] in
/-- Substituting into a renamed series. -/
theorem subst_rename {γ : Type*} (e : γ → σ) [TendstoCofinite e] {a : σ → MvPowerSeries τ K}
    (ha : HasSubst a) (f : MvPowerSeries γ K) :
    (rename e f).subst a = f.subst (a ∘ e) := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp e) ha]
  congr 1
  funext s
  exact subst_X ha (e s)

/-- Renaming a substituted series. -/
theorem rename_subst {γ υ : Type*} [Finite γ] (e : τ → υ) [TendstoCofinite e]
    {a : γ → MvPowerSeries τ K} (ha : HasSubst a) (f : MvPowerSeries γ K) :
    rename e (f.subst a) = f.subst (fun s ↦ rename e (a s)) := by
  rw [rename_eq_subst, subst_comp_subst_apply ha (HasSubst.X_comp e)]
  congr 1
  funext s
  rw [rename_eq_subst]

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- Substitution is continuous for coefficientwise convergence, jointly in the series and in the
substituted family (all without constant terms). -/
theorem tendsto_subst {ι : Type*} {l : Filter ι} {F : ι → MvPowerSeries σ K}
    {f : MvPowerSeries σ K} {A : ι → σ → MvPowerSeries τ K} {a : σ → MvPowerSeries τ K}
    (hA0 : ∀ i s, constantCoeff (A i s) = 0) (ha0 : ∀ s, constantCoeff (a s) = 0)
    (hF : Tendsto F l (𝓝 f)) (hA : ∀ s, Tendsto (fun i ↦ A i s) l (𝓝 (a s))) :
    Tendsto (fun i ↦ (F i).subst (A i)) l (𝓝 (f.subst a)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  simp_rw [coeff_subst_eq_sum (hA0 _), coeff_subst_eq_sum ha0]
  refine tendsto_finsetSum _ fun d _ ↦ Tendsto.mul ?_ ?_
  · exact (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).1 hF d
  · refine ((WithPiTopology.continuous_coeff K e).tendsto _).comp ?_
    simp only [Finsupp.prod]
    exact tendsto_finsetProd _ fun s _ ↦ (hA s).pow _

end FiniteSum

section Frame

variable {σ σ' K : Type*} [CommRing K] [Finite σ] [Finite σ'] (R : Subring K)
  {X : σ → MvPowerSeries σ K} (hX : ∀ s, constantCoeff (X s) = 0)
  {X' : σ' → MvPowerSeries σ' K} (hX' : ∀ s, constantCoeff (X' s) = 0)

/-- The ring homomorphism `g ↦ g(X)` from the series with coefficients in the subring `R` to the
series over `K`, for a frame `X` (a family of series without constant term). -/
noncomputable def intHom : MvPowerSeries σ R →+* MvPowerSeries σ K :=
  ((substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hX) :
    MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K) : MvPowerSeries σ K →+* MvPowerSeries σ K).comp
    (MvPowerSeries.map R.subtype)

theorem intHom_apply (g : MvPowerSeries σ R) :
    intHom R hX g = (g.map R.subtype).subst X := by
  change (substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hX)) (g.map R.subtype) = _
  rw [coe_substAlgHom]

theorem constantCoeff_intHom (g : MvPowerSeries σ R) :
    constantCoeff (intHom R hX g) = R.subtype (constantCoeff g) := by
  rw [intHom_apply, constantCoeff_subst_of_zero hX, constantCoeff_map]

/-- The parameters themselves are integral in the frame. -/
theorem frame_mem_range_intHom (s : σ) : X s ∈ (intHom R hX).range :=
  ⟨MvPowerSeries.X s, by
    rw [intHom_apply, map_X, subst_X (hasSubst_of_constantCoeff_zero hX)]⟩

/-- **Substitution.** If a family `a` without constant terms carries each parameter of the frame
`X'` to a series integral in the frame `X`, it carries every series integral in `X'` to a series
integral in `X`. -/
theorem subst_mem_range_intHom {a : σ' → MvPowerSeries σ K}
    (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s, (X' s).subst a ∈ (intHom R hX).range)
    {f : MvPowerSeries σ' K} (hf : f ∈ (intHom R hX').range) :
    f.subst a ∈ (intHom R hX).range := by
  obtain ⟨g, rfl⟩ := hf
  choose h hh using ha
  have hsa := hasSubst_of_constantCoeff_zero ha0
  have hsX := hasSubst_of_constantCoeff_zero hX
  have hsX' := hasSubst_of_constantCoeff_zero hX'
  have h0 : ∀ s, constantCoeff (h s) = 0 := fun s ↦ by
    have h1 := constantCoeff_intHom R hX (h s)
    rw [hh s, constantCoeff_subst_of_zero ha0, hX' s] at h1
    exact R.subtype_injective (by rw [← h1, map_zero])
  have hsh := hasSubst_of_constantCoeff_zero h0
  have hsh' : HasSubst fun s ↦ (h s).map R.subtype :=
    hasSubst_of_constantCoeff_zero fun s ↦ by rw [constantCoeff_map, h0 s, map_zero]
  refine ⟨g.subst h, ?_⟩
  rw [intHom_apply, intHom_apply, subst_comp_subst_apply hsX' hsa, map_subst hsh,
    subst_comp_subst_apply hsh' hsX]
  congr 1
  funext s
  rw [← hh s, intHom_apply]

/-- The series with constant coefficient `1` that are integral in the frame `X`, as a subgroup of
the units of the ring of power series. -/
noncomputable def IntUnits : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {u | constantCoeff (u : MvPowerSeries σ K) = 1 ∧
    (u : MvPowerSeries σ K) ∈ (intHom R hX).range}
  one_mem' := ⟨by simp, one_mem _⟩
  mul_mem' := by
    rintro u v ⟨hu1, hu⟩ ⟨hv1, hv⟩
    exact ⟨by simp [hu1, hv1], by simpa using mul_mem hu hv⟩
  inv_mem' := by
    rintro u ⟨hu1, g, hg⟩
    have h1 : constantCoeff ((u⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 := by
      have := congrArg (constantCoeff (σ := σ) (R := K)) u.mul_inv
      rw [map_mul, hu1, one_mul, map_one] at this
      exact this
    refine ⟨h1, ?_⟩
    have hg1 : constantCoeff g = 1 := by
      have := constantCoeff_intHom R hX g
      rw [hg, hu1] at this
      exact R.subtype_injective (by rw [← this, map_one])
    have hgu : IsUnit g := by
      rw [isUnit_iff_constantCoeff, hg1]
      exact isUnit_one
    obtain ⟨g', hg'⟩ := hgu.exists_right_inv
    refine ⟨g', ?_⟩
    have h2 : (u : MvPowerSeries σ K) * intHom R hX g' = 1 := by
      rw [← hg, ← map_mul, hg', map_one]
    exact (Units.inv_eq_of_mul_eq_one_right h2).symm

theorem mem_intUnits_iff {u : (MvPowerSeries σ K)ˣ} :
    u ∈ IntUnits R hX ↔ constantCoeff (u : MvPowerSeries σ K) = 1 ∧
      (u : MvPowerSeries σ K) ∈ (intHom R hX).range := Iff.rfl

variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

/-- **Limits.** If the frame `X` has a right inverse `Y` (`X(Y) = identity`) and the subring `R`
is closed, a coefficientwise limit of series integral in the frame is integral in the frame. -/
theorem mem_range_intHom_of_tendsto (hR : IsClosed (R : Set K))
    {Y : σ → MvPowerSeries σ K} (hY : ∀ s, constantCoeff (Y s) = 0)
    (hXY : ∀ s, (X s).subst Y = MvPowerSeries.X s)
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → MvPowerSeries σ K} {f : MvPowerSeries σ K}
    (hF : ∀ i, F i ∈ (intHom R hX).range) (hf : Tendsto F l (𝓝 f)) :
    f ∈ (intHom R hX).range := by
  choose G hG using hF
  have hsX := hasSubst_of_constantCoeff_zero hX
  have hsY := hasSubst_of_constantCoeff_zero hY
  -- the preimages are recovered by the right inverse
  have hGY : ∀ i, (G i).map R.subtype = (F i).subst Y := fun i ↦ by
    rw [← hG i, intHom_apply, subst_comp_subst_apply hsX hsY]
    simp_rw [hXY]
    rw [subst_self]
    rfl
  have hlim : Tendsto (fun i ↦ (G i).map R.subtype) l (𝓝 (f.subst Y)) := by
    simp_rw [hGY]
    exact tendsto_subst (fun _ ↦ hY) hY hf fun s ↦ tendsto_const_nhds
  have hmem : ∀ d, coeff d (f.subst Y) ∈ R := fun d ↦ by
    refine hR.mem_of_tendsto ((WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).1 hlim d)
      (Eventually.of_forall fun i ↦ ?_)
    rw [coeff_map]
    exact (coeff d (G i)).2
  let g : MvPowerSeries σ R := fun d ↦ ⟨coeff d (f.subst Y), hmem d⟩
  have hg : g.map R.subtype = f.subst Y := by
    ext d
    rw [coeff_map]
    rfl
  refine ⟨g, ?_⟩
  rw [intHom_apply, hg]
  have h1 : Tendsto (fun i ↦ ((G i).map R.subtype).subst X) l (𝓝 ((f.subst Y).subst X)) :=
    tendsto_subst (fun _ ↦ hX) hX hlim fun s ↦ tendsto_const_nhds
  have h2 : Tendsto (fun i ↦ ((G i).map R.subtype).subst X) l (𝓝 f) := by
    have h3 : (fun i ↦ ((G i).map R.subtype).subst X) = F :=
      funext fun i ↦ by rw [← intHom_apply R hX, hG]
    rw [h3]
    exact hf
  exact tendsto_nhds_unique h1 h2

end Frame

section PowLimit

variable {σ K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]

/-- If the natural numbers `N n` tend to `0` in `K`, so do the binomial coefficients
`(N n).choose j` for `j ≠ 0`. -/
theorem tendsto_choose_zero {N : ℕ → ℕ} (hN : Tendsto (fun n ↦ (N n : K)) atTop (𝓝 0)) {j : ℕ}
    (hj : j ≠ 0) : Tendsto (fun n ↦ ((N n).choose j : K)) atTop (𝓝 0) := by
  simp_rw [Nat.cast_choose_eq_descPochhammer_div]
  have h := ((descPochhammer K j).continuous.tendsto 0).comp hN
  rw [descPochhammer_ne_zero_eval_zero K hj] at h
  have h2 := h.div_const (j.factorial : K)
  rw [zero_div] at h2
  exact h2

omit [CharZero K] [TopologicalSpace K] [IsTopologicalRing K] in
/-- The coefficient of `f ^ N`, for `f` with constant coefficient `1`, as a sum of binomial
coefficients over a range that does not depend on `N`. -/
theorem coeff_pow_eq_sum_choose {f : MvPowerSeries σ K} (hf : constantCoeff f = 1) (N : ℕ)
    (e : σ →₀ ℕ) :
    coeff e (f ^ N) = ∑ j ∈ Finset.range (e.degree + 1), coeff e ((f - 1) ^ j) * (N.choose j : K) := by
  have h0 : constantCoeff (f - 1) = 0 := by simp [hf]
  have hterm : ∀ j, coeff e ((f - 1) ^ j * 1 ^ (N - j) * (N.choose j : MvPowerSeries σ K)) =
      coeff e ((f - 1) ^ j) * (N.choose j : K) := fun j ↦ by
    rw [one_pow, mul_one, ← map_natCast (C (σ := σ) (R := K)), mul_comm, coeff_C_mul, mul_comm]
  conv_lhs => rw [show f = (f - 1) + 1 by ring, add_pow, map_sum]
  simp_rw [hterm]
  have hA : ∑ j ∈ Finset.range (N + 1), coeff e ((f - 1) ^ j) * (N.choose j : K) =
      ∑ j ∈ Finset.range (N + e.degree + 1), coeff e ((f - 1) ^ j) * (N.choose j : K) := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, mul_zero]
  have hB : ∑ j ∈ Finset.range (e.degree + 1), coeff e ((f - 1) ^ j) * (N.choose j : K) =
      ∑ j ∈ Finset.range (N + e.degree + 1), coeff e ((f - 1) ^ j) * (N.choose j : K) := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
    have hlt : e.degree < j := by simpa using hj
    rw [coeff_of_lt_order, zero_mul]
    exact lt_of_lt_of_le (by exact_mod_cast hlt) (le_order_pow_of_constantCoeff_eq_zero j h0)
  rw [hA, hB]

/-- **Powers tend to one.** If `f` has constant coefficient `1` and the exponents `N n` tend to
`0` in `K`, then `f ^ N n` tends to `1` coefficientwise. -/
theorem tendsto_pow_one {f : MvPowerSeries σ K} (hf : constantCoeff f = 1) {N : ℕ → ℕ}
    (hN : Tendsto (fun n ↦ (N n : K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ f ^ N n) atTop (𝓝 1) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  simp_rw [coeff_pow_eq_sum_choose hf]
  have h1 : coeff e (1 : MvPowerSeries σ K) = ∑ j ∈ Finset.range (e.degree + 1),
      coeff e ((f - 1) ^ j) * (if j = 0 then (1 : K) else 0) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h
  rw [h1]
  refine tendsto_finsetSum _ fun j _ ↦ Tendsto.const_mul _ ?_
  by_cases hj : j = 0
  · subst hj
    simp only [Nat.choose_zero_right, Nat.cast_one, ite_true]
    exact tendsto_const_nhds
  · simp only [hj, ↓reduceIte]
    exact tendsto_choose_zero hN hj

end PowLimit

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- Natural numbers divisible by growing powers of `p` tend to `0` in `ℂ_[p]`. -/
theorem tendsto_natCast_zero_of_pow_dvd {N : ℕ → ℕ} (hN : ∀ n, p ^ n ∣ N n) :
    Tendsto (fun n ↦ (N n : ℂ_[p])) atTop (𝓝 0) := by
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := New.norm_p_lt_one
  refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp1)
  obtain ⟨k, hk⟩ := hN n
  rw [hk, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
    (New.mem_valRingCp.1 (natCast_mem (New.valRingCp p) k))

end Padic

section Copies

variable {Φ κ K : Type*} [CommRing K] [Finite Φ] [Fintype κ]

/-- The frame on `κ` copies of the variables `Φ` given by a one-copy frame `x`: the parameter
`(τ, r)` is `x τ` written in the variables of the copy `r`. -/
noncomputable def copies (x : Φ → MvPowerSeries Φ K) (κ : Type*) (y : Φ × κ) :
    MvPowerSeries (Φ × κ) K :=
  rename (fun τ ↦ (τ, y.2)) (x y.1)

theorem constantCoeff_copies {x : Φ → MvPowerSeries Φ K} (hx : ∀ τ, constantCoeff (x τ) = 0)
    (κ : Type*) (y : Φ × κ) : constantCoeff (copies x κ y) = 0 := by
  rw [copies, constantCoeff_rename, hx]

/-- The linear form `∑ r, c r • z_r` in each variable `τ`: the family to substitute for the
variables of one copy in order to evaluate a one-copy series at `∑ r, c r • z_r`. -/
noncomputable def lin (c : κ → K) (τ : Φ) : MvPowerSeries (Φ × κ) K :=
  ∑ r, c r • MvPowerSeries.X (τ, r)

omit [Finite Φ] in
theorem constantCoeff_lin (c : κ → K) (τ : Φ) : constantCoeff (lin c τ) = 0 := by
  simp [lin, map_sum]

/-- The linear substitution with matrix `c` from `κ'` copies to `κ` copies. -/
noncomputable def linMap {κ' : Type*} (c : κ' → κ → K) (y : Φ × κ') : MvPowerSeries (Φ × κ) K :=
  lin (c y.2) y.1

omit [Finite Φ] in
theorem constantCoeff_linMap {κ' : Type*} (c : κ' → κ → K) (y : Φ × κ') :
    constantCoeff (linMap c y) = 0 :=
  constantCoeff_lin _ _

/-- A right inverse of the one-copy frame gives a right inverse of the frame on `κ` copies. -/
theorem copies_subst_copies {x y : Φ → MvPowerSeries Φ K} (hy : ∀ τ, constantCoeff (y τ) = 0)
    (hxy : ∀ τ, (x τ).subst y = MvPowerSeries.X τ) (s : Φ × κ) :
    (copies x κ s).subst (copies y κ) = MvPowerSeries.X s := by
  obtain ⟨τ, r⟩ := s
  have hsY := hasSubst_of_constantCoeff_zero (constantCoeff_copies hy κ)
  rw [copies, subst_rename _ hsY]
  change (x τ).subst (fun τ' ↦ rename (fun τ'' ↦ (τ'', r)) (y τ')) = _
  rw [← rename_subst _ (hasSubst_of_constantCoeff_zero hy), hxy, rename_X]

variable (R : Subring K) {x : Φ → MvPowerSeries Φ K} (hx : ∀ τ, constantCoeff (x τ) = 0)

/-- **Natural multiples.** If the sum `x(z₀ + z₁)` is integral in the parameters `x(z₀), x(z₁)`
(a formal group in the parameters), then `x(∑ r, c r • z_r)` is integral in the parameters of the
copies, for natural numbers `c r`. -/
theorem subst_lin_natCast_mem
    (hG : ∀ τ, (x τ).subst (fun τ' ↦ MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', 1)) ∈
      (intHom R (constantCoeff_copies hx (Fin 2))).range)
    (c : κ → ℕ) (τ : Φ) :
    (x τ).subst (lin fun r ↦ (c r : K)) ∈ (intHom R (constantCoeff_copies hx κ)).range := by
  classical
  induction hm : ∑ r, c r using Nat.strong_induction_on generalizing c τ with
  | _ m ih =>
  by_cases h0 : ∀ r, c r = 0
  · have : (lin (Φ := Φ) fun r ↦ (c r : K)) = 0 := by
      funext τ'
      simp [lin, h0]
    rw [this, subst_zero_of_constantCoeff_zero (hx τ)]
    exact zero_mem _
  · push Not at h0
    obtain ⟨r, hr⟩ := h0
    let c' : κ → ℕ := Function.update c r (c r - 1)
    have hc : ∀ s, (c s : K) = (c' s : K) + if s = r then 1 else 0 := by
      intro s
      by_cases hs : s = r
      · subst hs
        simp only [c', Function.update_self, ite_true]
        rw [← Nat.cast_one (R := K), ← Nat.cast_add, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hr)]
      · simp [c', hs]
    have hsum : ∑ s, c' s < m := by
      rw [← hm]
      refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨r, Finset.mem_univ r, ?_⟩
      · by_cases hs : s = r
        · subst hs
          simp [c']
        · simp [c', Function.update_of_ne hs]
      · simp only [c', Function.update_self]
        omega
    have hℓ : ∀ τ' : Φ, lin (fun s ↦ (c s : K)) τ' =
        lin (fun s ↦ (c' s : K)) τ' + MvPowerSeries.X (τ', r) := by
      intro τ'
      simp only [lin, hc, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let b : Φ × Fin 2 → MvPowerSeries (Φ × κ) K := fun y ↦
      if y.2 = 0 then lin (fun s ↦ (c' s : K)) y.1 else MvPowerSeries.X (y.1, r)
    have hb0 : ∀ y, constantCoeff (b y) = 0 := by
      intro y
      by_cases hy : y.2 = 0
      · simp only [b, hy, ↓reduceIte]
        exact constantCoeff_lin _ _
      · simp [b, hy]
    have hsb := hasSubst_of_constantCoeff_zero hb0
    have hs2 : HasSubst fun τ' : Φ ↦
        (MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', (1 : Fin 2)) :
          MvPowerSeries (Φ × Fin 2) K) :=
      hasSubst_of_constantCoeff_zero fun τ' ↦ by simp
    have key : (x τ).subst (lin fun s ↦ (c s : K)) =
        ((x τ).subst fun τ' ↦ (MvPowerSeries.X (τ', (0 : Fin 2)) +
          MvPowerSeries.X (τ', (1 : Fin 2)) : MvPowerSeries (Φ × Fin 2) K)).subst b := by
      rw [subst_comp_subst_apply hs2 hsb]
      congr 1
      funext τ'
      rw [subst_add hsb, subst_X hsb, subst_X hsb, hℓ]
      simp [b]
    rw [key]
    refine subst_mem_range_intHom R _ (constantCoeff_copies hx (Fin 2)) hb0 ?_ (hG τ)
    rintro ⟨τ₀, i⟩
    rw [copies, subst_rename _ hsb]
    by_cases hi : i = 0
    · subst hi
      have : (b ∘ fun τ' ↦ (τ', (0 : Fin 2))) = lin fun s ↦ (c' s : K) := by
        funext τ'
        simp [b]
      rw [this]
      exact ih _ hsum c' τ₀ rfl
    · have : (b ∘ fun τ' ↦ (τ', i)) = MvPowerSeries.X ∘ fun τ' ↦ (τ', r) := by
        funext τ'
        simp [b, hi]
      rw [this, ← rename_eq_subst]
      exact frame_mem_range_intHom R (constantCoeff_copies hx κ) (τ₀, r)

omit [Finite Φ] in
/-- Substituting into a linear form. -/
theorem lin_subst {υ : Type*} {a : Φ × κ → MvPowerSeries υ K} (ha : HasSubst a) (c : κ → K)
    (τ : Φ) : (lin c τ).subst a = ∑ r, c r • a (τ, r) := by
  rw [lin, ← coe_substAlgHom ha, map_sum]
  simp_rw [map_smul, coe_substAlgHom ha, subst_X ha]

/-- Composition of a linear form with a linear substitution. -/
theorem lin_subst_linMap {κ' : Type*} [Fintype κ'] (e : κ' → K) (c : κ' → κ → K) (τ : Φ) :
    (lin e τ).subst (linMap (Φ := Φ) c) = lin (fun r ↦ ∑ r', e r' * c r' r) τ := by
  have hs : HasSubst (linMap (Φ := Φ) c) := hasSubst_of_constantCoeff_zero (constantCoeff_linMap c)
  rw [lin, ← coe_substAlgHom hs, map_sum]
  simp_rw [map_smul, coe_substAlgHom hs, subst_X hs, linMap, lin, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]

/-- Evaluating a one-copy series at a linear form and then substituting linearly. -/
theorem subst_lin_subst_linMap {κ' : Type*} [Fintype κ'] (e : κ' → K) (c : κ' → κ → K)
    (f : MvPowerSeries Φ K) :
    (f.subst (lin e)).subst (linMap (Φ := Φ) c) = f.subst (lin fun r ↦ ∑ r', e r' * c r' r) := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_lin e))
    (hasSubst_of_constantCoeff_zero (constantCoeff_linMap c))]
  congr 1
  funext τ
  exact lin_subst_linMap e c τ

variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [FirstCountableTopology K]

/-- **Multiples by limits of natural numbers.** With a right inverse `y` of the frame and `R`
closed, `x(∑ r, c r • z_r)` is integral in the parameters of the copies as soon as every `c r` is
a limit of natural numbers (over `ℂ_[p]`: an element of `ℤ_p`). -/
theorem subst_lin_mem (hR : IsClosed (R : Set K))
    (hG : ∀ τ, (x τ).subst (fun τ' ↦ MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', 1)) ∈
      (intHom R (constantCoeff_copies hx (Fin 2))).range)
    {y : Φ → MvPowerSeries Φ K} (hy : ∀ τ, constantCoeff (y τ) = 0)
    (hxy : ∀ τ, (x τ).subst y = MvPowerSeries.X τ)
    (c : κ → K) (hc : ∀ r, c r ∈ closure (Set.range ((↑) : ℕ → K))) (τ : Φ) :
    (x τ).subst (lin c) ∈ (intHom R (constantCoeff_copies hx κ)).range := by
  have h := fun r ↦ mem_closure_iff_seq_limit.1 (hc r)
  choose u hu hlim using h
  choose v hv using hu
  refine mem_range_intHom_of_tendsto R _ hR (constantCoeff_copies hy κ)
    (copies_subst_copies hy hxy) (l := atTop) (F := fun n ↦ (x τ).subst (lin fun r ↦ (v r n : K)))
    (fun n ↦ subst_lin_natCast_mem R hx hG _ τ) ?_
  refine tendsto_subst (fun _ ↦ constantCoeff_lin _) (constantCoeff_lin c) tendsto_const_nhds
    fun τ' ↦ ?_
  refine tendsto_finsetSum _ fun r _ ↦ Tendsto.smul_const ?_ _
  simp_rw [hv]
  exact hlim r

/-- A linear substitution whose matrix has entries that are limits of natural numbers carries the
parameters of `κ'` copies to series integral in the parameters of `κ` copies. -/
theorem copies_subst_linMap_mem (hR : IsClosed (R : Set K))
    (hG : ∀ τ, (x τ).subst (fun τ' ↦ MvPowerSeries.X (τ', (0 : Fin 2)) + MvPowerSeries.X (τ', 1)) ∈
      (intHom R (constantCoeff_copies hx (Fin 2))).range)
    {y : Φ → MvPowerSeries Φ K} (hy : ∀ τ, constantCoeff (y τ) = 0)
    (hxy : ∀ τ, (x τ).subst y = MvPowerSeries.X τ) {κ' : Type*} [Finite κ']
    (c : κ' → κ → K) (hc : ∀ r' r, c r' r ∈ closure (Set.range ((↑) : ℕ → K))) (s : Φ × κ') :
    (copies x κ' s).subst (linMap c) ∈ (intHom R (constantCoeff_copies hx κ)).range := by
  rw [copies, subst_rename _ (hasSubst_of_constantCoeff_zero (constantCoeff_linMap c))]
  exact subst_lin_mem R hx hR hG hy hxy (c s.2) (hc s.2) s.1

end Copies

end Cubical
