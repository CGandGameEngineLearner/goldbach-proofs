import Mathlib

/-!
# The weighted Gauss norm of a power of a bounded power series

Let `K` be an ultrametric normed field, `σ` a finite type and `f` a power series in the variables
`σ` over `K` all of whose coefficients have norm at most one. For a real number `0 < r < 1` the
*weighted norm* of the coefficient at the exponent `a` is `wt r f a = ‖coeff a f‖ * r ^ |a|`, where
`|a|` is the total degree of `a`. Because the weights tend to zero with the degree, the supremum of
the weighted norms is attained, and at the least exponent (for a monomial order) at which it is
attained the weighted norm is multiplicative. Letting `r` tend to one gives an estimate for the
coefficients of `f` from an estimate for the coefficients of a power of `f`.

This is used to show `‖χ − 1‖ ≤ |ϖ|` in the scaled coordinates: there the `n`-th power of the
series is known to have every coefficient bounded by `c` times a coefficient of the series of no
larger degree, and the main theorem turns this into a bound for the series itself.

* `wt`: the weighted norm of a coefficient.
* `exists_norm_coeff_mul_le`, `norm_coeff_mul_le_one`, `norm_coeff_pow_le_one`: the ultrametric
  estimates for the coefficients of a product and of a power.
* `exists_max_wt`: the weighted norms have a maximum.
* `IsMinimalMaximiser`, `exists_minimal_maximiser`: the least exponent, for a monomial order, at
  which the maximum is attained.
* `IsMinimalMaximiser.mul`, `IsMinimalMaximiser.pow`, `IsMinimalMaximiser.norm_coeff_pow`:
  multiplicativity at the minimal maximisers.
* `norm_coeff_pow_le`: the main theorem.
-/

open Finset MvPowerSeries MonomialOrder

namespace Tate.WeightedNorm

universe u

variable {K : Type*} [NormedField K] {σ : Type u}

/-- The weighted norm of the coefficient of `f` at the exponent `a`: the norm of the coefficient
times `r` to the total degree of `a`. -/
noncomputable def wt (r : ℝ) (f : MvPowerSeries σ K) (a : σ →₀ ℕ) : ℝ :=
  ‖coeff a f‖ * r ^ a.degree

/-- The weighted norm is non-negative when `r` is. -/
lemma wt_nonneg {r : ℝ} (hr : 0 ≤ r) (f : MvPowerSeries σ K) (a : σ →₀ ℕ) : 0 ≤ wt r f a :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

/-- If the coefficients of `f` have norm at most one, the weighted norm at `a` is at most `r` to
the total degree of `a`. -/
lemma wt_le_pow {r : ℝ} (hr : 0 ≤ r) {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (a : σ →₀ ℕ) : wt r f a ≤ r ^ a.degree :=
  mul_le_of_le_one_left (pow_nonneg hr _) (hf a)

/-- The product of the weighted norms of `f` at `u` and of `g` at `v` is the norm of the product
of the two coefficients, weighted by the degree of `u + v`. -/
lemma wt_mul_wt (r : ℝ) (f g : MvPowerSeries σ K) (u v : σ →₀ ℕ) :
    wt r f u * wt r g v = ‖coeff u f * coeff v g‖ * r ^ (u + v).degree := by
  simp only [wt, norm_mul, map_add, pow_add]
  ring

variable [IsUltrametricDist K]

/-- The norm of a coefficient of a product is at most the norm of one of the terms of the sum
that defines it. -/
lemma exists_norm_coeff_mul_le_norm_mul (f g : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    ∃ u v, u + v = m ∧ ‖coeff m (f * g)‖ ≤ ‖coeff u f * coeff v g‖ := by
  classical
  rw [coeff_mul]
  obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := antidiagonal m) ⟨(m, 0), by simp⟩ (fun p => coeff p.1 f * coeff p.2 g)
  exact ⟨p.1, p.2, mem_antidiagonal.mp hp, hle⟩

/-- If the coefficients of `g` have norm at most one, every coefficient of `f * g` is bounded in
norm by a coefficient of `f` at an exponent of no larger degree. -/
theorem exists_norm_coeff_mul_le (f : MvPowerSeries σ K) {g : MvPowerSeries σ K}
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (m : σ →₀ ℕ) :
    ∃ e : σ →₀ ℕ, e.degree ≤ m.degree ∧ ‖coeff m (f * g)‖ ≤ ‖coeff e f‖ := by
  obtain ⟨u, v, huv, hle⟩ := exists_norm_coeff_mul_le_norm_mul f g m
  refine ⟨u, ?_, hle.trans ?_⟩
  · rw [← huv, map_add]
    exact Nat.le_add_right _ _
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg v)

/-- The product of two series with coefficients of norm at most one has coefficients of norm at
most one. -/
theorem norm_coeff_mul_le_one {f g : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (f * g)‖ ≤ 1 := by
  obtain ⟨e, -, hle⟩ := exists_norm_coeff_mul_le f hg a
  exact hle.trans (hf e)

/-- Every power of a series with coefficients of norm at most one has coefficients of norm at
most one. -/
theorem norm_coeff_pow_le_one {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) (n : ℕ)
    (a : σ →₀ ℕ) : ‖coeff a (f ^ n)‖ ≤ 1 := by
  induction n generalizing a with
  | zero =>
    classical
    rw [pow_zero, coeff_one]
    split_ifs
    · simp
    · simp
  | succ n ih =>
    rw [pow_succ]
    exact norm_coeff_mul_le_one ih hf a

omit [IsUltrametricDist K] in
/-- For `0 < r < 1` and a series in finitely many variables with coefficients of norm at most
one, the weighted norms of the coefficients attain their maximum. -/
theorem exists_max_wt [Finite σ] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) : ∃ a₀, ∀ a, wt r f a ≤ wt r f a₀ := by
  by_cases h : ∃ b, 0 < wt r f b
  · obtain ⟨b, hb⟩ := h
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hb hr1
    have hfin : {a : σ →₀ ℕ | wt r f b ≤ wt r f a}.Finite := by
      refine (Finsupp.finite_of_degree_le N).subset fun a ha => ?_
      by_contra hlt
      have hlt' : N ≤ a.degree := (not_le.mp hlt).le
      exact absurd ha (not_le.mpr (((wt_le_pow hr0.le hf a).trans
        (pow_le_pow_of_le_one hr0.le hr1.le hlt')).trans_lt hN))
    obtain ⟨a₀, ha₀, hmax⟩ := Set.exists_max_image _ (wt r f) hfin ⟨b, show wt r f b ≤ wt r f b from le_rfl⟩
    refine ⟨a₀, fun a => ?_⟩
    by_cases ha : wt r f b ≤ wt r f a
    · exact hmax a ha
    · exact (not_le.mp ha).le.trans (show wt r f b ≤ wt r f a₀ from ha₀)
  · push Not at h
    exact ⟨0, fun a => (h a).trans (wt_nonneg hr0.le f 0)⟩

/-- The exponent `a` is a *minimal maximiser* of `f` for `r` and the monomial order `m`: the
weighted norm of `f` is largest at `a`, and strictly smaller at every exponent below `a`. -/
structure IsMinimalMaximiser (m : MonomialOrder σ) (r : ℝ) (f : MvPowerSeries σ K)
    (a : σ →₀ ℕ) : Prop where
  /-- The weighted norm is largest at `a`. -/
  le : ∀ u, wt r f u ≤ wt r f a
  /-- The weighted norm is strictly smaller at every exponent below `a`. -/
  lt : ∀ u, u ≺[m] a → wt r f u < wt r f a

omit [IsUltrametricDist K] in
/-- For `0 < r < 1` and a series in finitely many variables with coefficients of norm at most
one, a minimal maximiser exists. -/
theorem exists_minimal_maximiser [Finite σ] (m : MonomialOrder σ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) :
    ∃ a, IsMinimalMaximiser m r f a := by
  obtain ⟨a₀, ha₀⟩ := exists_max_wt hr0 hr1 hf
  obtain ⟨a, ha, hmin⟩ := (InvImage.wf m.toSyn wellFounded_lt).has_min
    {a : σ →₀ ℕ | ∀ u, wt r f u ≤ wt r f a} ⟨a₀, ha₀⟩
  exact ⟨a, ha, fun u hu => lt_of_not_ge fun hge => hmin u (fun w => (ha w).trans hge) hu⟩

omit [IsUltrametricDist K] in
/-- The weighted norm of a non-zero series at a minimal maximiser is positive. -/
lemma IsMinimalMaximiser.pos {m : MonomialOrder σ} {r : ℝ} {f : MvPowerSeries σ K}
    {a : σ →₀ ℕ} (h : IsMinimalMaximiser m r f a) (hr : 0 < r) (hf0 : f ≠ 0) :
    0 < wt r f a := by
  obtain ⟨b, hb⟩ : ∃ b, coeff b f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf0 (MvPowerSeries.ext fun b => by simpa using hall b)
  have hpos : 0 < wt r f b := mul_pos (norm_pos_iff.mpr hb) (pow_pos hr _)
  exact hpos.trans_le (h.le b)

/-- If `u + v` is at most `a + b` in a monomial order and `(u, v)` is not `(a, b)`, then `u` is
below `a` or `v` is below `b`. -/
lemma lt_or_lt_of_add_le (m : MonomialOrder σ) {u v a b : σ →₀ ℕ} (h : u + v ≼[m] a + b)
    (hne : (u, v) ≠ (a, b)) : u ≺[m] a ∨ v ≺[m] b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hv⟩ := hcon
  rw [map_add, map_add] at h
  rcases hu.lt_or_eq with hu' | hu'
  · exact absurd h (not_le.mpr (add_lt_add_of_lt_of_le hu' hv))
  · rcases hv.lt_or_eq with hv' | hv'
    · exact absurd h (not_le.mpr (add_lt_add_of_le_of_lt hu hv'))
    · exact hne (Prod.ext (m.toSyn.injective hu'.symm) (m.toSyn.injective hv'.symm))

/-- If `a` is a minimal maximiser of `f` and `b` one of `g`, both series being non-zero, then
`a + b` is a minimal maximiser of `f * g`, and the weighted norm of `f * g` there is the product
of the weighted norms of `f` at `a` and of `g` at `b`. -/
theorem IsMinimalMaximiser.mul {m : MonomialOrder σ} {r : ℝ} (hr : 0 < r)
    {f g : MvPowerSeries σ K} {a b : σ →₀ ℕ} (hf : IsMinimalMaximiser m r f a)
    (hg : IsMinimalMaximiser m r g b) (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    IsMinimalMaximiser m r (f * g) (a + b) ∧
      wt r (f * g) (a + b) = wt r f a * wt r g b := by
  have hfa := hf.pos hr hf0
  have hgb := hg.pos hr hg0
  have hstrict : ∀ u v, (u ≺[m] a ∨ v ≺[m] b) →
      wt r f u * wt r g v < wt r f a * wt r g b := by
    rintro u v (h | h)
    · exact (mul_le_mul_of_nonneg_left (hg.le v) (wt_nonneg hr.le f u)).trans_lt
        (mul_lt_mul_of_pos_right (hf.lt u h) hgb)
    · exact (mul_le_mul_of_nonneg_right (hf.le u) (wt_nonneg hr.le g v)).trans_lt
        (mul_lt_mul_of_pos_left (hg.lt v h) hfa)
  have hle : ∀ c, wt r (f * g) c ≤ wt r f a * wt r g b := by
    intro c
    obtain ⟨u, v, huv, hle⟩ := exists_norm_coeff_mul_le_norm_mul f g c
    calc wt r (f * g) c ≤ ‖coeff u f * coeff v g‖ * r ^ c.degree :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le _)
      _ = wt r f u * wt r g v := by rw [wt_mul_wt, huv]
      _ ≤ wt r f a * wt r g b := mul_le_mul (hf.le u) (hg.le v) (wt_nonneg hr.le g v) hfa.le
  have hlt : ∀ c, c ≺[m] a + b → wt r (f * g) c < wt r f a * wt r g b := by
    intro c hc
    obtain ⟨u, v, huv, hle⟩ := exists_norm_coeff_mul_le_norm_mul f g c
    have hne : (u, v) ≠ (a, b) := by
      intro h
      rw [Prod.mk.injEq] at h
      rw [← huv, h.1, h.2] at hc
      exact lt_irrefl _ hc
    calc wt r (f * g) c ≤ ‖coeff u f * coeff v g‖ * r ^ c.degree :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le _)
      _ = wt r f u * wt r g v := by rw [wt_mul_wt, huv]
      _ < wt r f a * wt r g b :=
          hstrict u v (lt_or_lt_of_add_le m (by rw [huv]; exact hc.le) hne)
  have heq : wt r (f * g) (a + b) = wt r f a * wt r g b := by
    refine le_antisymm (hle _) ?_
    classical
    have hsplit : coeff a f * coeff b g = coeff (a + b) (f * g) +
        -∑ p ∈ (antidiagonal (a + b)).erase (a, b), coeff p.1 f * coeff p.2 g := by
      rw [coeff_mul, ← Finset.add_sum_erase (antidiagonal (a + b))
        (fun p => coeff p.1 f * coeff p.2 g) (a := (a, b)) (mem_antidiagonal.mpr rfl),
        add_neg_cancel_right]
    have hrest : ‖∑ p ∈ (antidiagonal (a + b)).erase (a, b), coeff p.1 f * coeff p.2 g‖ *
        r ^ (a + b).degree < wt r f a * wt r g b := by
      rcases ((antidiagonal (a + b)).erase (a, b)).eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty, norm_zero, zero_mul]
        exact mul_pos hfa hgb
      · obtain ⟨p, hp, hpl⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
          (fun p => coeff p.1 f * coeff p.2 g)
        obtain ⟨hpne, hpm⟩ := Finset.mem_erase.mp hp
        have hpm' := mem_antidiagonal.mp hpm
        calc _ ≤ ‖coeff p.1 f * coeff p.2 g‖ * r ^ (a + b).degree :=
              mul_le_mul_of_nonneg_right hpl (pow_nonneg hr.le _)
          _ = wt r f p.1 * wt r g p.2 := by rw [wt_mul_wt, hpm']
          _ < wt r f a * wt r g b :=
              hstrict p.1 p.2 (lt_or_lt_of_add_le m (by rw [hpm']) hpne)
    have hmax : ‖coeff a f * coeff b g‖ ≤ max ‖coeff (a + b) (f * g)‖
        ‖-∑ p ∈ (antidiagonal (a + b)).erase (a, b), coeff p.1 f * coeff p.2 g‖ :=
      calc ‖coeff a f * coeff b g‖ = _ := congrArg _ hsplit
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [wt_mul_wt] at hrest ⊢
    rcases le_max_iff.mp hmax with h1 | h1
    · exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le _)
    · rw [norm_neg] at h1
      exact absurd (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le _)) (not_le.mpr hrest)
  refine ⟨⟨fun c => ?_, fun c hc => ?_⟩, heq⟩
  · rw [heq]
    exact hle c
  · rw [heq]
    exact hlt c hc

/-- If `a` is a minimal maximiser of the non-zero series `f` and `n ≥ 1`, then `n • a` is a
minimal maximiser of `f ^ n`, and the weighted norm of `f ^ n` there is the `n`-th power of the
weighted norm of `f` at `a`. -/
theorem IsMinimalMaximiser.pow {m : MonomialOrder σ} {r : ℝ} (hr : 0 < r)
    {f : MvPowerSeries σ K} {a : σ →₀ ℕ} (hf : IsMinimalMaximiser m r f a) (hf0 : f ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    IsMinimalMaximiser m r (f ^ n) (n • a) ∧ wt r (f ^ n) (n • a) = wt r f a ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one, one_smul, pow_one]
    exact ⟨hf, rfl⟩
  | succ n hn ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [pow_succ, succ_nsmul]
    obtain ⟨h1, h2⟩ := ih1.mul hr hf (pow_ne_zero n hf0) hf0
    exact ⟨h1, by rw [h2, ih2, pow_succ]⟩

/-- If `a` is a minimal maximiser of the non-zero series `f` and `n ≥ 1`, the coefficient of
`f ^ n` at `n • a` has norm the `n`-th power of the norm of the coefficient of `f` at `a`. -/
theorem IsMinimalMaximiser.norm_coeff_pow {m : MonomialOrder σ} {r : ℝ} (hr : 0 < r)
    {f : MvPowerSeries σ K} {a : σ →₀ ℕ} (hf : IsMinimalMaximiser m r f a) (hf0 : f ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) : ‖coeff (n • a) (f ^ n)‖ = ‖coeff a f‖ ^ n := by
  have h := (hf.pow hr hf0 hn).2
  unfold wt at h
  rw [map_nsmul, smul_eq_mul, mul_pow, ← pow_mul, mul_comm a.degree n] at h
  exact mul_right_cancel₀ (pow_pos hr _).ne' h

/-- On a finite type of variables there is a monomial order. -/
lemma nonempty_monomialOrder [Finite σ] : Nonempty (MonomialOrder.{u, u} σ) := by
  classical
  let _ : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨MonomialOrder.lex⟩

/-- **The main theorem.** Let `f` be a power series in finitely many variables with coefficients
of norm at most one, `n ≥ 2` and `c ≥ 0`. If every coefficient of `f ^ n` is bounded in norm by
`c` times the norm of a coefficient of `f` at an exponent of no larger degree, then the
`(n - 1)`-st power of the norm of every coefficient of `f` is at most `c`. -/
theorem norm_coeff_pow_le [Finite σ] {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (hpow : ∀ m : σ →₀ ℕ, ∃ e : σ →₀ ℕ, e.degree ≤ m.degree ∧
      ‖coeff m (f ^ n)‖ ≤ c * ‖coeff e f‖) :
    ∀ a, ‖coeff a f‖ ^ (n - 1) ≤ c := by
  intro a
  by_cases hf0 : f = 0
  · rw [hf0, map_zero, norm_zero, zero_pow (by omega)]
    exact hc
  obtain ⟨m⟩ := nonempty_monomialOrder (σ := σ)
  have key : ∀ r : ℝ, 0 < r → r < 1 → (‖coeff a f‖ * r ^ a.degree) ^ (n - 1) ≤ c := by
    intro r hr0 hr1
    obtain ⟨s, hs⟩ := exists_minimal_maximiser m hr0 hr1 hf
    have hμ := hs.pos hr0 hf0
    have hp := (hs.pow hr0 hf0 (by omega : 1 ≤ n)).2
    obtain ⟨e, hed, hec⟩ := hpow (n • s)
    have h1 : wt r f s ^ n ≤ c * wt r f s := by
      calc wt r f s ^ n = ‖coeff (n • s) (f ^ n)‖ * r ^ (n • s).degree := hp.symm
        _ ≤ (c * ‖coeff e f‖) * r ^ e.degree :=
            mul_le_mul hec (pow_le_pow_of_le_one hr0.le hr1.le hed) (pow_nonneg hr0.le _)
              (mul_nonneg hc (norm_nonneg _))
        _ = c * wt r f e := mul_assoc _ _ _
        _ ≤ c * wt r f s := mul_le_mul_of_nonneg_left (hs.le e) hc
    have h2 : wt r f s ^ (n - 1) ≤ c := by
      have hsplit : wt r f s ^ n = wt r f s ^ (n - 1) * wt r f s := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hsplit] at h1
      exact le_of_mul_le_mul_right h1 hμ
    exact (pow_le_pow_left₀ (wt_nonneg hr0.le f a) (hs.le a) _).trans h2
  have hcont : Continuous fun r : ℝ => (‖coeff a f‖ * r ^ a.degree) ^ (n - 1) := by
    fun_prop
  have htend : Filter.Tendsto (fun r : ℝ => (‖coeff a f‖ * r ^ a.degree) ^ (n - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (‖coeff a f‖ ^ (n - 1))) := by
    have h := (hcont.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using h
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact key r hr.1 hr.2

end Tate.WeightedNorm
