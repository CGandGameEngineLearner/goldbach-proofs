import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import New.Congruences.FirstOrder.ArrangementCones

/-!
# Shintani's cone decomposition for a totally real field, on the points of the field

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`), on the
elementary route of Shintani and Cassou-Noguès
(`erh/designs/formalisation-split-odd-class-inputs-erh-27.md`, prerequisite DR-3; its consumer is
DR-4, the expression of a smoothed partial zeta function as a finite sum of cone series).

Let `K` be a totally real number field and `U` a subgroup of finite index of `(𝓞 K)ˣ` all of
whose elements are totally positive.

* `New.OddPart.Shintani.exists_shintani_decomposition`: there are finitely many finite sets `s` of
  totally positive elements of `K`, each linearly independent over `ℚ`, such that for every totally
  positive `x ∈ K` there is exactly one pair `(u, s)` with `u ∈ U` and `u * x` in the open cone
  `{∑ v ∈ s, c v • v | c v ∈ ℚ, c v > 0}`.

* `New.OddPart.Shintani.exists_shintani_decomposition_of_multiple`: the generators can be taken
  in any set that contains a positive integer multiple of every totally positive element (for
  instance a nonzero ideal), since an open cone does not change when its generators are rescaled.

Only points of `K` occur, and the cones are cones over `ℚ`: this is what the partial zeta
functions use, and it removes all topology from the statement.

## Proof

1. (`exists_unit_mul_ratio_le`) By Dirichlet's unit theorem in Mathlib's form (the logarithms of
   the units are a lattice of full rank in the space of the places but one) there is `R ≥ 1` such
   that every nonzero `x` has a multiple `u * x`, `u ∈ U`, with all ratios of absolute values at
   two places at most `R`. The subgroup `U` is reached through `uⁿ ∈ U`, `n` its index.
2. (`exists_forms`) Finitely many `ℚ`-linear forms `μ p : K → ℚ`, `p` a pair of places, with:
   all positive on the totally positive elements with ratios at most `R`; a nonzero element on
   which all are nonnegative is totally positive with ratios at most `4 R`. They approximate the
   real forms `2 R σ_j - σ_i`; the approximation (`exists_form_approx`) uses that the coordinates
   in an integral basis are bounded by the absolute values at the places (`exists_repr_bound`,
   from Mathlib's basis of the Minkowski space).
3. Let `C` be the set where all `μ p` are nonnegative. Only finitely many units move a nonzero
   point of `C` to a point of `C` (`finite_units_ratio_le`). The set `D` of the nonzero `x ∈ C`
   such that no `u ∈ U` with `u * x ∈ C` has first embedding less than `1` contains exactly one
   point of each orbit of `U` on the totally positive elements, and membership of `D` depends only
   on the signs of the finitely many forms `x ↦ μ p (u * x)`.
4. A set of that kind is a disjoint union of open simplicial cones
   (`New.OddPart.Arrangement.exists_simplicial_decomposition_of_union`).
-/

open NumberField InfinitePlace Finset

namespace New.OddPart.Shintani

variable {K : Type*} [Field K] [NumberField K]

section Units

open NumberField.Units NumberField.Units.dirichletUnitTheorem

open scoped Classical in
/-- The logarithmic images of the units are within a bounded distance of every point. -/
lemma exists_unit_logEmbedding_near :
    ∃ B : ℝ, ∀ y : logSpace K, ∃ u : (𝓞 K)ˣ, ‖y - logEmbedding K (Additive.ofMul u)‖ ≤ B := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  refine ⟨∑ i, ‖b i‖, fun y ↦ ?_⟩
  set z : logSpace K := (ZSpan.floor b y : logSpace K) with hz
  have hmem : z ∈ Submodule.span ℤ (Set.range b) := (ZSpan.floor b y).2
  rw [Module.Basis.ofZLatticeBasis_span] at hmem
  obtain ⟨u, -, hu⟩ := Submodule.mem_map.1 hmem
  refine ⟨Additive.toMul u, ?_⟩
  have hu' : logEmbedding K (Additive.ofMul (Additive.toMul u)) = z := hu
  rw [hu', hz, ← ZSpan.fract_apply]
  exact ZSpan.norm_fract_le b y

variable [IsTotallyReal K]

/-- For a unit, the logarithms of its absolute values at all places sum to zero. -/
lemma sum_log_unit (u : (𝓞 K)ˣ) : ∑ w : InfinitePlace K, Real.log (w (u : K)) = 0 := by
  rw [← Real.log_prod (fun w _ ↦ (pos_iff.2 (by simp)).ne')]
  have h := prod_eq_abs_norm (u : K)
  simp only [IsTotallyReal.mult_eq, pow_one] at h
  rw [h, Units.norm K u]
  simp

/-- **Bounded ratios after a unit of a subgroup of finite index.** There is `R ≥ 1` such that
every nonzero `x` has a multiple `u * x`, `u ∈ U`, whose absolute values at any two places differ
by a factor at most `R`. -/
lemma exists_unit_mul_ratio_le (U : Subgroup (𝓞 K)ˣ) [U.FiniteIndex] :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : K, x ≠ 0 → ∃ u ∈ U, ∀ w w' : InfinitePlace K,
      w ((u : K) * x) ≤ R * w' ((u : K) * x) := by
  classical
  obtain ⟨B, hB⟩ := exists_unit_logEmbedding_near (K := K)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).choose_spec
  set n : ℕ := U.index with hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  set r : ℕ := Fintype.card (InfinitePlace K) with hr
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Real.exp (2 * (r * (n * B))), Real.one_le_exp (by positivity), fun x hx ↦ ?_⟩
  set c : ℝ := (∑ w : InfinitePlace K, Real.log (w x)) / r with hc
  obtain ⟨v, hv⟩ := hB (fun w ↦ (c - Real.log (w.1 x)) / n)
  refine ⟨v ^ n, Subgroup.pow_index_mem U v, ?_⟩
  -- the deviations from the mean
  set d : InfinitePlace K → ℝ := fun w ↦ Real.log (w (((v ^ n : (𝓞 K)ˣ) : K) * x)) - c with hd
  have hlog : ∀ w : InfinitePlace K, d w = n * Real.log (w (v : K)) + Real.log (w x) - c := by
    intro w
    have h1 : (w (v : K)) ≠ 0 := (pos_iff.2 (by simp)).ne'
    have h2 : w x ≠ 0 := (pos_iff.2 hx).ne'
    simp only [hd]
    rw [map_mul, Real.log_mul (by simp [h1]) h2]
    simp [Real.log_pow]
  have hsmall : ∀ w : InfinitePlace K, w ≠ w₀ → |d w| ≤ n * B := by
    intro w hw
    have h1 := (pi_norm_le_iff_of_nonneg hB0).1 hv ⟨w, hw⟩
    rw [Pi.sub_apply, logEmbedding_component, IsTotallyReal.mult_eq, Real.norm_eq_abs] at h1
    rw [hlog w, ← abs_neg]
    have : -(n * Real.log (w (v : K)) + Real.log (w x) - c) =
        n * ((c - Real.log (w x)) / n - (1 : ℕ) * Real.log (w (v : K))) := by
      field_simp
      ring
    rw [this, abs_mul, abs_of_pos hn0]
    exact mul_le_mul_of_nonneg_left h1 hn0.le
  have hsum : ∑ w : InfinitePlace K, d w = 0 := by
    simp only [hlog, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_log_unit, mul_zero, zero_add,
      sum_const, card_univ, nsmul_eq_mul]
    rw [hc, ← hr]
    field_simp
    simp
  have hall : ∀ w : InfinitePlace K, |d w| ≤ r * (n * B) := by
    intro w
    by_cases hw : w = w₀
    · have h0 : d w₀ = -∑ w : {w : InfinitePlace K // w ≠ w₀}, d w := by
        have := Fintype.sum_eq_add_sum_subtype_ne d w₀
        rw [hsum] at this
        linarith
      rw [hw, h0, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun w _ ↦ hsmall w.1 w.2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((univ : Finset {w : InfinitePlace K // w ≠ w₀}).card : ℝ) ≤ r := by
        rw [hr, card_univ]
        exact_mod_cast Fintype.card_subtype_le _
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    · refine (hsmall w hw).trans ?_
      have : (1 : ℝ) ≤ r := by exact_mod_cast Fintype.card_pos
      nlinarith [mul_nonneg hn0.le hB0]
  intro w w'
  have hpos : ∀ w : InfinitePlace K, 0 < w (((v ^ n : (𝓞 K)ˣ) : K) * x) :=
    fun w ↦ pos_iff.2 (mul_ne_zero (by simp) hx)
  have h1 : w (((v ^ n : (𝓞 K)ˣ) : K) * x) = Real.exp (d w + c) := by
    rw [hd]
    simp only [sub_add_cancel]
    exact (Real.exp_log (hpos w)).symm
  have h2 : w' (((v ^ n : (𝓞 K)ˣ) : K) * x) = Real.exp (d w' + c) := by
    rw [hd]
    simp only [sub_add_cancel]
    exact (Real.exp_log (hpos w')).symm
  rw [h1, h2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := abs_le.1 (hall w)
  have := abs_le.1 (hall w')
  linarith

/-- Units whose absolute values at any two places differ by a bounded factor are finite in
number. -/
lemma finite_units_ratio_le (R : ℝ) :
    {u : (𝓞 K)ˣ | ∀ w w' : InfinitePlace K, w (u : K) ≤ R * w' (u : K)}.Finite := by
  classical
  have hfin := Embeddings.finite_of_norm_le K ℂ (max R 0)
  refine (hfin.preimage (f := fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K))
    ((Units.coe_injective K).injOn)).subset fun u hu ↦ ?_
  refine ⟨RingOfIntegers.isIntegral_coe _, fun φ ↦ ?_⟩
  rw [← InfinitePlace.apply]
  -- some place has absolute value at most one
  obtain ⟨w', hw'⟩ : ∃ w' : InfinitePlace K, w' (u : K) ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h := prod_eq_abs_norm (u : K)
    simp only [IsTotallyReal.mult_eq, pow_one] at h
    rw [Units.norm K u] at h
    have : ∏ _w : InfinitePlace K, (1 : ℝ) < ∏ w : InfinitePlace K, w (u : K) :=
      prod_lt_prod_of_nonempty₀ (fun _ _ ↦ zero_lt_one) (fun w _ ↦ hcon w) univ_nonempty
    rw [h] at this
    simp at this
  have hpos : 0 < (InfinitePlace.mk φ) (u : K) := pos_iff.2 (by simp)
  have h1 := hu (InfinitePlace.mk φ) w'
  have hR : 0 ≤ R := by
    by_contra hneg
    push Not at hneg
    have : R * w' (u : K) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le (apply_nonneg _ _)
    linarith
  exact (h1.trans (mul_le_of_le_one_right hR hw')).trans (le_max_left _ _)

end Units

section Forms

variable [IsTotallyReal K]

/-- The real embedding of a totally real field at a place. -/
noncomputable def sig (w : InfinitePlace K) : K →+* ℝ :=
  embedding_of_isReal (IsTotallyReal.isReal w)

omit [NumberField K] in
lemma abs_sig (w : InfinitePlace K) (x : K) : |sig w x| = w x := by
  rw [← Real.norm_eq_abs]
  exact norm_embedding_of_isReal _ x

/-- Total positivity: positive at every real place. -/
def TotPos (x : K) : Prop := ∀ w : InfinitePlace K, 0 < sig w x

omit [NumberField K] in
lemma sig_eq_re (w : InfinitePlace K) (x : K) : sig w x = (w.embedding x).re := by
  rw [← embedding_of_isReal_apply (IsTotallyReal.isReal w) x]
  rfl

omit [NumberField K] in
/-- Total positivity in terms of the complex embeddings (the form used in `New.Parameters`). -/
lemma totPos_iff {x : K} : TotPos x ↔ ∀ ψ : K →+* ℂ, 0 < (ψ x).re := by
  constructor
  · intro h ψ
    have := h (InfinitePlace.mk ψ)
    rwa [sig_eq_re, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal ψ)] at this
  · intro h w
    rw [sig_eq_re]
    exact h _

omit [IsTotallyReal K] in
/-- The coordinates in an integral basis are bounded by the absolute values at the places. -/
lemma exists_repr_bound : ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ (x : K) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 K)),
    |(((integralBasis K).repr x k : ℚ) : ℝ)| ≤ Γ * ∑ w : InfinitePlace K, w x := by
  classical
  let f : mixedEmbedding.mixedSpace K →ₗ[ℝ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) :=
    (mixedEmbedding.latticeBasis K).equivFun.toLinearMap
  let F := LinearMap.toContinuousLinearMap f
  refine ⟨‖F‖, norm_nonneg _, fun x k ↦ ?_⟩
  have h1 : (((integralBasis K).repr x k : ℚ) : ℝ) = F (mixedEmbedding K x) k := by
    simp [F, f, mixedEmbedding.latticeBasis_repr_apply]
  rw [h1]
  calc |F (mixedEmbedding K x) k| ≤ ‖F (mixedEmbedding K x)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm _ k
    _ ≤ ‖F‖ * ‖mixedEmbedding K x‖ := F.le_opNorm _
    _ ≤ ‖F‖ * ∑ w : InfinitePlace K, w x := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
        refine Finset.sup'_le _ _ fun w _ ↦ ?_
        rw [mixedEmbedding.normAtPlace_apply]
        exact single_le_sum (f := fun w : InfinitePlace K ↦ w x) (fun w _ ↦ apply_nonneg w x)
          (mem_univ w)

/-- **Rational linear forms approximate real ones.** Every real combination of the embeddings is
approximated on `K`, up to a small multiple of the sum of the absolute values, by a `ℚ`-linear
form with values in `ℚ`. -/
lemma exists_form_approx (t : InfinitePlace K → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ μ : K →ₗ[ℚ] ℚ, ∀ x : K,
      |((μ x : ℚ) : ℝ) - ∑ w, t w * sig w x| ≤ η * ∑ w : InfinitePlace K, w x := by
  classical
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_repr_bound (K := K)
  set b := integralBasis K with hb
  set N : ℝ := (Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  let c : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ := fun k ↦ ∑ w, t w * sig w (b k)
  set δ : ℝ := η / (Γ * N + 1) with hδdef
  have hδ : 0 < δ := by positivity
  choose q hq using fun k ↦ exists_rat_near (c k) hδ
  refine ⟨∑ k, q k • b.coord k, fun x ↦ ?_⟩
  have hsig : ∀ w : InfinitePlace K, sig w x = ∑ k, ((b.repr x k : ℚ) : ℝ) * sig w (b k) := by
    intro w
    conv_lhs => rw [← b.sum_repr x]
    simp [map_sum, Rat.smul_def]
  have hexp : ∑ w, t w * sig w x = ∑ k, ((b.repr x k : ℚ) : ℝ) * c k := by
    simp only [c, hsig, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun w _ ↦ by ring
  have hμ : (((∑ k, q k • b.coord k) x : ℚ) : ℝ) = ∑ k, ((b.repr x k : ℚ) : ℝ) * q k := by
    simp [LinearMap.sum_apply, Module.Basis.coord_apply, mul_comm]
  have hS : 0 ≤ ∑ w : InfinitePlace K, w x := sum_nonneg fun w _ ↦ apply_nonneg w x
  rw [hμ, hexp, ← sum_sub_distrib]
  calc |∑ k, (((b.repr x k : ℚ) : ℝ) * q k - ((b.repr x k : ℚ) : ℝ) * c k)|
      ≤ ∑ k, |((b.repr x k : ℚ) : ℝ) * q k - ((b.repr x k : ℚ) : ℝ) * c k| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Module.Free.ChooseBasisIndex ℤ (𝓞 K), (Γ * ∑ w : InfinitePlace K, w x) * δ := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [← mul_sub, abs_mul]
        refine mul_le_mul (hΓ x k) ?_ (abs_nonneg _) (mul_nonneg hΓ0 hS)
        rw [abs_sub_comm]
        exact (hq k).le
    _ = (Γ * N * δ) * ∑ w : InfinitePlace K, w x := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ η * ∑ w : InfinitePlace K, w x := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hΓ0 hN0]

/-- **The forms that cut out the cone.** For `R ≥ 1` there are finitely many `ℚ`-linear forms on
`K`, indexed by the pairs of places, that are all positive on the totally positive elements with
ratios of embeddings at most `R`, and such that a nonzero element on which all are nonnegative is
totally positive with ratios of embeddings at most `4 * R`. -/
theorem exists_forms {R : ℝ} (hR : 1 ≤ R) :
    ∃ μ : InfinitePlace K × InfinitePlace K → (K →ₗ[ℚ] ℚ),
      (∀ x : K, TotPos x → (∀ w w', sig w x ≤ R * sig w' x) → ∀ p, 0 < μ p x) ∧
      (∀ x : K, x ≠ 0 → (∀ p, 0 ≤ μ p x) → TotPos x ∧ ∀ w w', sig w x ≤ 4 * R * sig w' x) := by
  classical
  set r : ℝ := (Fintype.card (InfinitePlace K) : ℝ) with hr
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact_mod_cast Fintype.card_pos
  have hη : 0 < 1 / (2 * r) := by positivity
  let t : InfinitePlace K × InfinitePlace K → InfinitePlace K → ℝ :=
    fun p w ↦ (if w = p.2 then 2 * R else 0) - (if w = p.1 then 1 else 0)
  choose μ hμ using fun p ↦ exists_form_approx (K := K) (t p) hη
  have ht : ∀ (p : InfinitePlace K × InfinitePlace K) (x : K),
      ∑ w, t p w * sig w x = 2 * R * sig p.2 x - sig p.1 x := by
    intro p x
    simp [t, sub_mul, sum_sub_distrib]
  have hSle : ∀ (x : K) (M : ℝ), (∀ w : InfinitePlace K, w x ≤ M) →
      1 / (2 * r) * ∑ w : InfinitePlace K, w x ≤ M / 2 := by
    intro x M h
    have h1 : ∑ w : InfinitePlace K, w x ≤ r * M := by
      calc ∑ w : InfinitePlace K, w x ≤ ∑ _w : InfinitePlace K, M := sum_le_sum fun w _ ↦ h w
        _ = r * M := by rw [sum_const, card_univ, nsmul_eq_mul]
    calc 1 / (2 * r) * ∑ w : InfinitePlace K, w x ≤ 1 / (2 * r) * (r * M) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = M / 2 := by field_simp
  refine ⟨μ, fun x hx hrat p ↦ ?_, fun x hx0 hpos ↦ ?_⟩
  · have h1 := hμ p x
    rw [ht] at h1
    have h2 := hSle x (R * sig p.2 x) (fun w ↦ by
      rw [← abs_sig, abs_of_pos (hx w)]
      exact hrat w p.2)
    have h3 := (abs_le.1 h1).1
    have h4 := hrat p.1 p.2
    have h5 : 0 < R * sig p.2 x := mul_pos (lt_of_lt_of_le zero_lt_one hR) (hx p.2)
    have : (0 : ℝ) < μ p x := by linarith
    exact_mod_cast this
  · obtain ⟨m, -, hm⟩ := exists_max_image univ (fun w : InfinitePlace K ↦ w x) univ_nonempty
    have hM : 0 < m x := pos_iff.2 hx0
    have hS := hSle x (m x) (fun w ↦ hm w (mem_univ w))
    have hsm : 0 < sig m x := by
      by_contra hneg
      push Not at hneg
      have habs : sig m x = -(m x) := by rw [← abs_sig, abs_of_nonpos hneg, neg_neg]
      have h1 := hμ (m, m) x
      rw [ht] at h1
      have h3 := (abs_le.1 h1).2
      have h0 : (0 : ℝ) ≤ μ (m, m) x := by exact_mod_cast hpos (m, m)
      simp only [habs] at h3
      nlinarith [mul_nonneg (sub_nonneg.2 hR) hM.le]
    have hsm' : sig m x = m x := by rw [← abs_sig, abs_of_pos hsm]
    have hlow : ∀ j : InfinitePlace K, m x ≤ 4 * R * sig j x := by
      intro j
      have h1 := hμ (m, j) x
      rw [ht] at h1
      have h3 := (abs_le.1 h1).2
      have h0 : (0 : ℝ) ≤ μ (m, j) x := by exact_mod_cast hpos (m, j)
      simp only [hsm'] at h3
      linarith
    refine ⟨fun j ↦ ?_, fun w w' ↦ ?_⟩
    · have h := hlow j
      by_contra hneg
      push Not at hneg
      have : 4 * R * sig j x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      linarith
    · calc sig w x ≤ |sig w x| := le_abs_self _
        _ = w x := abs_sig w x
        _ ≤ m x := hm w (mem_univ w)
        _ ≤ 4 * R * sig w' x := hlow w'

end Forms

section Decomposition

variable [IsTotallyReal K]

open New.OddPart.Arrangement

lemma TotPos.ne_zero {x : K} (hx : TotPos x) : x ≠ 0 := by
  rintro rfl
  have := hx (Classical.arbitrary _)
  simp at this

omit [NumberField K] in
lemma TotPos.mul {x y : K} (hx : TotPos x) (hy : TotPos y) : TotPos (x * y) := fun w ↦ by
  rw [map_mul]
  exact mul_pos (hx w) (hy w)

lemma nonneg_of_sign_eq {a b : ℚ} (h : SignType.sign a = SignType.sign b ∨ a = 0) (hb : 0 ≤ b) :
    0 ≤ a := by
  rcases h with h | h
  · by_contra hneg
    push Not at hneg
    have := sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg hneg))
    linarith
  · exact h.ge

/-- **Shintani's cone decomposition, on the points of the field.** Let `K` be a totally real
number field and `U` a subgroup of finite index of its units consisting of totally positive units.
There are finitely many `ℚ`-linearly independent finite sets `s` of totally positive elements of
`K` such that every totally positive `x` has exactly one pair `(u, s)`, `u ∈ U`, with `u * x` in
the open cone `{∑ v ∈ s, c v • v | c v ∈ ℚ, c v > 0}`. -/
theorem exists_shintani_decomposition (U : Subgroup (𝓞 K)ˣ) [U.FiniteIndex]
    (hU : ∀ u ∈ U, TotPos ((u : 𝓞 K) : K)) :
    ∃ T : Finset (Finset K),
      (∀ s ∈ T, LinearIndepOn ℚ id (s : Set K)) ∧
      (∀ s ∈ T, ∀ v ∈ s, TotPos v) ∧
      (∀ s ∈ T, openCone ℚ s ⊆ {x | TotPos x}) ∧
      ∀ x : K, TotPos x → ∃! p : (𝓞 K)ˣ × Finset K,
        p.1 ∈ U ∧ p.2 ∈ T ∧ ((p.1 : 𝓞 K) : K) * x ∈ openCone ℚ p.2 := by
  classical
  obtain ⟨R, hR1, hcover⟩ := exists_unit_mul_ratio_le U
  obtain ⟨μ, hμpos, hμcone⟩ := exists_forms (K := K) hR1
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let w₁ : InfinitePlace K := Classical.arbitrary _
  let φ : (𝓞 K)ˣ →* K :=
    ((algebraMap (𝓞 K) K : 𝓞 K →+* K) : 𝓞 K →* K).comp (Units.coeHom (𝓞 K))
  let C : Set K := {x | ∀ p, 0 ≤ μ p x}
  have hCpos : ∀ x : K, x ≠ 0 → x ∈ C → TotPos x ∧ ∀ w w', sig w x ≤ 4 * R * sig w' x :=
    fun x hx hxC ↦ hμcone x hx hxC
  -- every totally positive element has a multiple in `C`
  have hC1 : ∀ x : K, TotPos x → ∃ u ∈ U, φ u * x ∈ C := by
    intro x hx
    obtain ⟨u, hu, hrat⟩ := hcover x hx.ne_zero
    have hux : TotPos (φ u * x) := (hU u hu).mul hx
    refine ⟨u, hu, fun p ↦ (hμpos _ hux (fun w w' ↦ ?_) p).le⟩
    have : w (φ u * x) ≤ R * w' (φ u * x) := hrat w w'
    rwa [← abs_sig, ← abs_sig, abs_of_pos (hux w), abs_of_pos (hux w')] at this
  -- the units that can move a point of `C` to a point of `C`
  have hΦ := finite_units_ratio_le (K := K) ((4 * R) ^ 2)
  have hΦmem : ∀ x : K, x ≠ 0 → x ∈ C → ∀ u ∈ U, φ u * x ∈ C → u ∈ hΦ.toFinset := by
    intro x hx hxC u hu huC
    have hupos : TotPos (φ u) := hU u hu
    obtain ⟨hxpos, hxrat⟩ := hCpos x hx hxC
    obtain ⟨-, huxrat⟩ := hCpos _ (mul_ne_zero hupos.ne_zero hx) huC
    rw [Set.Finite.mem_toFinset]
    intro w w'
    change w (φ u) ≤ (4 * R) ^ 2 * w' (φ u)
    rw [← abs_sig, ← abs_sig, abs_of_pos (hupos w), abs_of_pos (hupos w')]
    have h1 : sig w (φ u) * sig w x ≤ 4 * R * (sig w' (φ u) * sig w' x) := by
      have := huxrat w w'
      rwa [map_mul, map_mul] at this
    have h2 := hxrat w' w
    have h3 : sig w (φ u) * sig w x ≤ (4 * R) ^ 2 * sig w' (φ u) * sig w x := by
      calc sig w (φ u) * sig w x ≤ 4 * R * (sig w' (φ u) * sig w' x) := h1
        _ ≤ 4 * R * (sig w' (φ u) * (4 * R * sig w x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (hupos w').le) (by positivity)
        _ = (4 * R) ^ 2 * sig w' (φ u) * sig w x := by ring
    exact le_of_mul_le_mul_right h3 (hxpos w)
  have hone : (1 : (𝓞 K)ˣ) ∈ hΦ.toFinset := by
    rw [Set.Finite.mem_toFinset]
    intro w w'
    simp only [Units.val_one, map_one]
    nlinarith
  -- the forms: those of `C` and their translates by the finitely many units
  let l : hΦ.toFinset × (InfinitePlace K × InfinitePlace K) → K →ₗ[ℚ] ℚ :=
    fun i ↦ (μ i.2).comp (LinearMap.mulLeft ℚ (φ i.1.1))
  have hlapp : ∀ i x, l i x = μ i.2 (φ i.1.1 * x) := fun i x ↦ rfl
  have hl : ∀ x : K, (∀ i, l i x = 0) → x = 0 := by
    intro x h
    by_contra hx
    have h0 : ∀ p, μ p x = 0 := fun p ↦ by simpa [hlapp] using h (⟨1, hone⟩, p)
    have h1 := (hCpos x hx fun p ↦ (h0 p).ge).1 w₁
    have h2 := (hCpos (-x) (neg_ne_zero.2 hx) fun p ↦ by simp [h0 p]).1 w₁
    rw [map_neg] at h2
    linarith
  -- the fundamental domain: the point of an orbit in `C` with the least first embedding
  let D : Set K := {x | x ≠ 0 ∧ x ∈ C ∧ ∀ u ∈ U, φ u * x ∈ C → 1 ≤ sig w₁ (φ u)}
  have hD : ∀ x y : K, (∀ i, SignType.sign (l i x) = SignType.sign (l i y)) → x ∈ D → y ∈ D := by
    rintro x y h ⟨hx0, hxC, hxmin⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hx0 (hl x fun i ↦ sign_eq_zero_iff.1 ((h i).trans (by simp)))
    have hyC : y ∈ C := fun p ↦ by
      have := nonneg_of_sign_eq (Or.inl (h (⟨1, hone⟩, p)).symm) (by simpa [hlapp] using hxC p)
      simpa [hlapp] using this
    refine ⟨hy0, hyC, fun u hu huy ↦ hxmin u hu fun p ↦ ?_⟩
    have humem := hΦmem y hy0 hyC u hu huy
    exact nonneg_of_sign_eq (Or.inl (h (⟨u, humem⟩, p))) (huy p)
  obtain ⟨T, hTli, hTgen, hTsub, hTuniq⟩ := exists_simplicial_decomposition_of_union l hl D hD
  have hDpos : ∀ x ∈ D, TotPos x := fun x hx ↦ (hCpos x hx.1 hx.2.1).1
  -- `D` contains exactly one point of every orbit
  have hfund : ∀ x : K, TotPos x → ∃! u : (𝓞 K)ˣ, u ∈ U ∧ φ u * x ∈ D := by
    intro x hx
    obtain ⟨u₀, hu₀, hu₀C⟩ := hC1 x hx
    have hx0 := hx.ne_zero
    let A : Set (𝓞 K)ˣ := {u | u ∈ U ∧ φ u * x ∈ C}
    have hA : A.Finite := by
      refine (hΦ.toFinset.finite_toSet.image (· * u₀)).subset fun u hu ↦ ?_
      refine ⟨u * u₀⁻¹, ?_, by simp⟩
      refine hΦmem (φ u₀ * x) (mul_ne_zero (hU u₀ hu₀).ne_zero hx0) hu₀C _
        (U.mul_mem hu.1 (U.inv_mem hu₀)) ?_
      rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
      exact hu.2
    obtain ⟨u, hu, hmin⟩ := hA.toFinset.exists_min_image (fun u ↦ sig w₁ (φ u))
      ⟨u₀, by rw [Set.Finite.mem_toFinset]; exact ⟨hu₀, hu₀C⟩⟩
    rw [Set.Finite.mem_toFinset] at hu
    have hupos : TotPos (φ u) := hU u hu.1
    refine ⟨u, ⟨hu.1, mul_ne_zero hupos.ne_zero hx0, hu.2, fun v hv hvC ↦ ?_⟩, ?_⟩
    · have hvu : v * u ∈ A := ⟨U.mul_mem hv hu.1, by rw [map_mul, mul_assoc]; exact hvC⟩
      have := hmin (v * u) (by rwa [Set.Finite.mem_toFinset])
      rw [map_mul, map_mul] at this
      exact le_of_mul_le_mul_right (by simpa using this) (hupos w₁)
    · rintro u' ⟨hu', hu'D⟩
      have h1 : sig w₁ (φ u) ≤ sig w₁ (φ u') :=
        hmin u' (by rw [Set.Finite.mem_toFinset]; exact ⟨hu', hu'D.2.1⟩)
      have h2 : sig w₁ (φ u') ≤ sig w₁ (φ u) := by
        have h4 := hu'D.2.2 (u * u'⁻¹) (U.mul_mem hu.1 (U.inv_mem hu')) (by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
          exact hu.2)
        have h3 : sig w₁ (φ (u * u'⁻¹)) * sig w₁ (φ u') = sig w₁ (φ u) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel_right]
        have hu'pos : 0 ≤ sig w₁ (φ u') := (hU u' hu' w₁).le
        calc sig w₁ (φ u') = 1 * sig w₁ (φ u') := (one_mul _).symm
          _ ≤ sig w₁ (φ (u * u'⁻¹)) * sig w₁ (φ u') := mul_le_mul_of_nonneg_right h4 hu'pos
          _ = sig w₁ (φ u) := h3
      have h3 : φ u' = φ u := (sig w₁).injective (le_antisymm h2 h1)
      exact NumberField.Units.coe_injective K h3
  refine ⟨T, hTli, fun s hs v hv ↦ ?_, fun s hs x hx ↦ hDpos x (hTsub s hs hx), fun x hx ↦ ?_⟩
  · have hv0 : v ≠ 0 := (hTli s hs).ne_zero hv
    obtain ⟨x, hxD, hsign⟩ := hTgen s hs v hv
    refine (hCpos v hv0 fun p ↦ ?_).1
    have := nonneg_of_sign_eq (hsign (⟨1, hone⟩, p)) (by simpa [hlapp] using hxD.2.1 p)
    simpa [hlapp] using this
  · obtain ⟨u, ⟨huU, huD⟩, huniq⟩ := hfund x hx
    obtain ⟨s, ⟨hsT, hxs⟩, hsuniq⟩ := hTuniq _ huD
    refine ⟨(u, s), ⟨huU, hsT, hxs⟩, ?_⟩
    rintro ⟨u', s'⟩ ⟨hu', hs', hx'⟩
    have : u' = u := huniq u' ⟨hu', hTsub s' hs' hx'⟩
    subst this
    rw [hsuniq s' ⟨hs', hx'⟩]

lemma TotPos.rat_smul {x : K} (hx : TotPos x) {q : ℚ} (hq : 0 < q) : TotPos (q • x) := fun w ↦ by
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_pos (Rat.cast_pos.2 hq) (hx w)

/-- **Shintani's cone decomposition with generators in a prescribed set.** If every totally
positive element has a positive integer multiple with the property `P` (for instance: lying in a
given nonzero ideal), the generators of the cones of `exists_shintani_decomposition` can be taken
with the property `P`. -/
theorem exists_shintani_decomposition_of_multiple (U : Subgroup (𝓞 K)ˣ) [U.FiniteIndex]
    (hU : ∀ u ∈ U, TotPos ((u : 𝓞 K) : K)) (P : K → Prop)
    (hP : ∀ v : K, TotPos v → ∃ n : ℕ, 0 < n ∧ P ((n : ℚ) • v)) :
    ∃ T : Finset (Finset K),
      (∀ s ∈ T, LinearIndepOn ℚ id (s : Set K)) ∧
      (∀ s ∈ T, ∀ v ∈ s, TotPos v ∧ P v) ∧
      (∀ s ∈ T, openCone ℚ s ⊆ {x | TotPos x}) ∧
      ∀ x : K, TotPos x → ∃! p : (𝓞 K)ˣ × Finset K,
        p.1 ∈ U ∧ p.2 ∈ T ∧ ((p.1 : 𝓞 K) : K) * x ∈ openCone ℚ p.2 := by
  classical
  obtain ⟨T, hTli, hTpos, hTsub, hTuniq⟩ := exists_shintani_decomposition U hU
  have hn : ∀ v : K, ∃ n : ℚ, 0 < n ∧ (TotPos v → P (n • v)) := by
    intro v
    by_cases hv : TotPos v
    · obtain ⟨n, hn0, hn⟩ := hP v hv
      exact ⟨n, Nat.cast_pos.2 hn0, fun _ ↦ hn⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hv⟩
  choose n hn0 hnP using hn
  have hinj : ∀ s ∈ T, Set.InjOn (fun v ↦ n v • v) (s : Set K) :=
    fun s hs ↦ (linearIndepOn_image_smul (hTli s hs) fun v _ ↦ (hn0 v).ne').2
  have hcone : ∀ s ∈ T, openCone ℚ (s.image fun v ↦ n v • v) = openCone ℚ s :=
    fun s hs ↦ openCone_image_smul (fun v _ ↦ hn0 v) (hinj s hs)
  refine ⟨T.image fun s ↦ s.image fun v ↦ n v • v, fun s' hs' ↦ ?_, fun s' hs' v' hv' ↦ ?_,
    fun s' hs' ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    exact (linearIndepOn_image_smul (hTli s hs) fun v _ ↦ (hn0 v).ne').1
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
    exact ⟨(hTpos s hs v hv).rat_smul (hn0 v), hnP v (hTpos s hs v hv)⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    rw [hcone s hs]
    exact hTsub s hs
  · obtain ⟨⟨u, s⟩, ⟨huU, hsT, hxs⟩, huniq⟩ := hTuniq x hx
    refine ⟨(u, s.image fun v ↦ n v • v), ⟨huU, mem_image_of_mem _ hsT, ?_⟩, ?_⟩
    · rw [hcone s hsT]
      exact hxs
    · rintro ⟨u', s''⟩ ⟨hu', hs'', hx'⟩
      obtain ⟨s', hs', rfl⟩ := mem_image.1 hs''
      rw [hcone s' hs'] at hx'
      have := huniq (u', s') ⟨hu', hs', hx'⟩
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]

end Decomposition

end New.OddPart.Shintani
