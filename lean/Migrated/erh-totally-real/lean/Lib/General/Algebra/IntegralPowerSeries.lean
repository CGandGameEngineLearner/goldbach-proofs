import Lib.CM.Sigma.Basic
import Lib.GLn.SchurModule.Basic
import Lib.General.Algebra.AdicCompletion

/-!
# Integral power series over ℂ_p: jets, the chain rule and the exponential

A power series over `ℂ_[p]` is called integral if it comes, through `New.seriesToCp`, from a series
with coefficients in the ring of integers of `ℂ_[p]`.

## Main definitions and results

* `New.mem_range_seriesToCp`: a series in one variable is integral iff all its coefficients have
  norm at most one.
* `New.pderiv_subst`: the chain rule for partial derivatives of a substitution of power series.
* `New.jet_subst_linearSeries`: for a linear substitution `M`, the jet `P(∂) (F ∘ M) (0)` is the jet
  of `F` along the polynomial `New.linSubst M P` obtained from `P` by the transposed substitution.
* `New.expSubst`: the exponential `exp a` of a power series `a` in several variables without
  constant term; it turns finite sums into products (`New.expSubst_add`, `New.expSubst_sum`).
* `New.padicValNat_factorial_eq_div`: Legendre's exact formula
  `v_p(n!) = (n - s_p(n)) / (p - 1)`, where `s_p(n) = (p.digits n).sum`.
* `New.norm_factorial_eq_rpow`: the exact `p`-adic norm
  `‖n!‖ = p ^ (-((n - s_p(n)) / (p - 1)))`.

Notions from other files:
* `New.jet`: the bilinear pairing `P(∂)F(0)` of a polynomial `P` with a power series `F`, the sum
  over exponents `d` of `d!` times the product of the `d`-th coefficients of `P` and `F`.
* `New.linearSeries`: the linear form `∑ c_i z_i`, as a power series in the variables `z_i`.
* `New.linSubst`: for a matrix `M` over `R`, the `R`-algebra map of polynomial rings that sends
  `X_b` to `∑_t M_(t b) X_t`.

## Relation to the literature

Known results: the chain rule and the functional equation of the exponential for formal power
series, and Legendre's formula for the valuation of a factorial.
-/

/-! ## The inclusion of integral power series -/

section PadicSeriesDefs

variable {p : ℕ} [Fact p.Prime] {σ : Type}

/-- The inclusion of power series over the integers `valRingCp p` into power series over `ℂ_[p]`, as
a ring homomorphism. -/
noncomputable abbrev New.seriesToCp : MvPowerSeries σ (valRingCp p) →+* MvPowerSeries σ ℂ_[p] :=
  MvPowerSeries.map (σ := σ) (valRingCp p).subtype

@[simp]
lemma New.seriesToCp_smul (k : valRingCp p) (f : MvPowerSeries σ (valRingCp p)) :
    seriesToCp (p := p) (σ := σ) (k • f) = (k : ℂ_[p]) • seriesToCp f :=
  rfl

end PadicSeriesDefs

/-! ## Integral series, units, partial derivatives and linear forms -/

section IntegralSeries

open MvPowerSeries PowerSeries

namespace New

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]

/-- A power series `f` in one variable over `ℂ_[p]` comes from a series over the ring of integers
`valRingCp p` if and only if all its coefficients have norm at most one. -/
lemma mem_range_seriesToCp {f : ℂ_[p]⟦X⟧} :
    f ∈ seriesToCp.range ↔ ∀ n : ℕ, ‖f.coeff n‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact (g.coeff (Finsupp.single () n)).property
  · intro hf
    have h_mem (d : Unit →₀ ℕ) : f d ∈ valRingCp p := by
      rw [d.unique_single]
      exact hf (d ())
    exact ⟨fun d ↦ ⟨f d, h_mem d⟩, rfl⟩

lemma map_pderiv (Ψ : R →+* S) (i : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map Ψ (pderiv i f) = pderiv i (MvPowerSeries.map Ψ f) := by
  ext
  simp [coeff_pderiv]

@[simp]
lemma isUnit_integer_iff_norm_eq_one {c : valRingCp p} : IsUnit c ↔ ‖(c : ℂ_[p])‖ = 1 :=
  Valued.integer.isUnit_iff_norm_eq_one

@[simp]
lemma constantCoeff_linearSeries [Fintype σ] (c : σ → R) :
    MvPowerSeries.constantCoeff (linearSeries c) = 0 := by
  simp [linearSeries]

end New

end IntegralSeries

/-! ## The chain rule and jets of linear substitutions -/

section JetChainRule

open MvPowerSeries Finset WithPiTopology


/-- Partial derivatives of power series are continuous for the coefficientwise topology. -/
lemma New.continuous_pderiv_of_continuousMul {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [ContinuousMul R] (i : σ) : Continuous (pderiv (R := R) i) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun F : MvPowerSeries σ R ↦ coeff d (pderiv i F)
  simp only [coeff_pderiv]
  exact (continuous_coeff R _).mul continuous_const

variable {ι : Type _} {κ : Type _} {R : Type _} [CommRing R] [Fintype ι] in
/-- The chain rule for power series: if the family `a` can be substituted into series in the
variables `ι`, then `∂_k F(a) = ∑_i (∂_i F)(a) * ∂_k a_i`. -/
@[simp]
lemma New.pderiv_subst {a : ι → MvPowerSeries κ R} (ha : HasSubst a) (k : κ)
    (F : MvPowerSeries ι R) :
    pderiv k (subst a F) = ∑ i : ι, (pderiv i F).subst a * pderiv k (a i) := by
  classical
  -- With the discrete topology on `R` both sides are continuous in `F` and polynomials are dense,
  -- so it suffices to prove the chain rule for polynomials.
  let : UniformSpace R := ⊥
  have h_cont : Continuous (subst (R := R) a) := continuous_subst ha
  refine denseRange_toMvPowerSeries.induction_on F ?_ fun Q ↦ ?_
  · have h_pderiv (i : ι) : Continuous (pderiv (R := R) i) := continuous_pderiv_of_continuousMul i
    exact isClosed_eq ((continuous_pderiv_of_continuousMul k).comp h_cont) (by fun_prop)
  · simp only [subst_coe, pderiv_coe]
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp [hP, hQ, add_mul, sum_add_distrib]
    | mul_X P i hP =>
      -- the Leibniz rule on both sides
      simp [hP, add_mul, sum_add_distrib, mul_sum, apply_ite, mul_assoc, Pi.single_apply]

/-- Jets of a linear substitution. Let `M` be a matrix and substitute the linear forms
`(M z)_i = ∑_k M_(i k) z_k` into the series `F`. The jet `P(∂) F(M z) (0)` equals the jet of `F`
along `linSubst M P`, the polynomial `P(Mᵀ x)`. -/
lemma New.jet_subst_linearSeries {ι κ R : Type} [CommRing R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) (P : MvPolynomial κ R) :
    ∀ F : MvPowerSeries ι R,
      jet R P (subst (fun i : ι ↦ linearSeries (M i)) F) = jet R (linSubst M P) F := by
  classical
  have hM : HasSubst fun i : ι ↦ linearSeries (M i) :=
    hasSubst_of_constantCoeff_zero fun i ↦ constantCoeff_linearSeries (M i)
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro F
    have h_const : constantCoeff (subst (fun i : ι ↦ linearSeries (M i)) F) = constantCoeff F := by
      rw [constantCoeff_subst hM, finsum_eq_single _ 0 fun d hd ↦ ?_]
      · simp
      obtain ⟨i, hi⟩ : ∃ i : ι, d i ≠ 0 := Finsupp.ne_iff.1 hd
      simp [Finsupp.prod_fintype, prod_eq_zero (mem_univ i), hi]
    simp [jet_eq_sum, h_const]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k hP =>
    intro F
    -- A factor `X k` acts on the series as `∂_k`, and the chain rule moves the derivative inside.
    have h_chain : pderiv k (subst (fun i : ι ↦ linearSeries (M i)) F) =
        ∑ i : ι, M i k • subst (fun i : ι ↦ linearSeries (M i)) (pderiv i F) := by
      rw [pderiv_subst hM]
      simp [linearSeries, pderiv_X, Pi.single_apply]
    have h_lin : linSubst M (P * .X k) = ∑ i : ι, M i k • (linSubst M P * .X i) := by
      simp [linSubst, mul_sum]
    simp only [h_lin, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, jet_mul_X,
      h_chain, hP]

end JetChainRule

/-! ## The exponential of a series and p-adic norms of factorials -/

section PadicExp

open PowerSeries Nat List

namespace New

section GenericExp

variable {σ : Type*}

/-- The series `exp a`, obtained by substituting `a` into the exponential series over a field `K`
of characteristic `0`. It is meaningful when `a` has no constant term. -/
noncomputable abbrev expSubst {K : Type*} [Field K] [CharZero K] (a : MvPowerSeries σ K) :
    MvPowerSeries σ K :=
  (exp K).subst a

/-- Substituting a series `a` without constant term into `f` keeps the constant term of `f`. -/
@[simp]
lemma constantCoeff_subst_of_constantCoeff_eq_zero {R : Type*} [CommRing R]
    (a : MvPowerSeries σ R) (ha : a.constantCoeff = 0) (f : R⟦X⟧) :
    (subst a f).constantCoeff = constantCoeff f := by
  rw [constantCoeff_subst (.of_constantCoeff_zero ha),
    finsum_eq_single _ 0 fun d hd ↦ by simp [ha, hd]]
  simp

/-- The functional equation `exp (a + b) = exp a * exp b` for series `a`, `b` without constant
term over any field of characteristic `0`. -/
lemma expSubst_add {K : Type*} [Field K] [CharZero K] (a : MvPowerSeries σ K)
    {b : MvPowerSeries σ K} (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    expSubst (a + b) = expSubst a * expSubst b := by
  -- The universal case in two variables: `exp (X 0 + X 1) = exp (X 0) * exp (X 1)`.
  have h_univ : expSubst (.X 0 + .X 1 : MvPowerSeries (Fin 2) K) =
      expSubst (.X 0) * expSubst (.X 1) := by
    ext e
    -- The coefficients agree: `(m + n).choose m / (m + n)! = 1 / m! * (1 / n!)`.
    rw [coeff_subst_X_zero_add_X_one, coeff_subst_X_zero_subst_mul_X_one]
    simp [cast_add_choose]
    field [factorial_ne_zero]
  -- Substituting `a` for `X 0` and `b` for `X 1` commutes with the exponential.
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp [ha, hb])
  have h_comm (F : MvPowerSeries (Fin 2) K) (hF : F.constantCoeff = 0) :
      (expSubst F).subst ![a, b] = expSubst (F.subst ![a, b]) :=
    -- `PowerSeries.subst` is `MvPowerSeries.subst` for a family indexed by `Unit`
    MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hF).const hab _
  simpa [MvPowerSeries.subst_add hab, MvPowerSeries.subst_mul hab, h_comm,
    MvPowerSeries.subst_X hab] using congrArg (MvPowerSeries.subst ![a, b]) h_univ

/-- The exponential of a finite sum of series without constant term is the product of their
exponentials. -/
lemma expSubst_sum {K : Type*} [Field K] [CharZero K] {I : Type*} {t : Finset I}
    {a : I → MvPowerSeries σ K} (h_const : ∀ i : I, (a i).constantCoeff = 0) :
    expSubst (t.sum a) = ∏ i ∈ t, expSubst (a i) := by
  induction t using Finset.cons_induction with
  | empty => simp [subst_zero_eq_C_constantCoeff]
  | cons i t hi ih => simp [expSubst_add _ (h_const i), h_const, ih]

end GenericExp

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- The norm of a nonzero natural number `n` in `ℂ_[p]` is `p ^ (-v_p(n))`. -/
lemma norm_natCast_eq_inv_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ padicValNat p n := by
  simpa [Padic.norm_eq_zpow_neg_valuation, hn, Nat.padicValNat_def] using
    PadicComplex.norm_extends' p n

/-- Legendre's exact formula for the `p`-adic valuation of `n!`:
`v_p(n!) = (n - s_p(n)) / (p - 1)`, where `s_p(n) = (p.digits n).sum` is the base-`p` digit sum
of `n`. -/
lemma padicValNat_factorial_eq_div (n : ℕ) :
    (padicValNat p n ! : ℝ) = ((n : ℝ) - (p.digits n).sum) / (p - 1) := by
  have hp1 : 1 < p := hp.out.one_lt
  have legendre : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
    rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp.out,
      Nat.sub_add_cancel (digit_sum_le p n)]
  have h_ne : (p : ℝ) - 1 ≠ 0 := (sub_pos.2 (mod_cast hp1)).ne'
  rw [eq_div_iff h_ne]
  have h_real : ((p - 1 : ℕ) : ℝ) * padicValNat p n ! + ((p.digits n).sum : ℕ) = n := by
    exact_mod_cast legendre
  rw [cast_pred hp.out.pos] at h_real
  linarith

/-- For `p` prime and any `n : ℕ`, `v_p(n!) ≤ n / (p - 1)`. -/
lemma padicValNat_factorial_le_div (n : ℕ) : (padicValNat p n ! : ℝ) ≤ (n : ℝ) / (p - 1) := by
  rw [padicValNat_factorial_eq_div]
  have h_pos : (0 : ℝ) < p - 1 := sub_pos.2 (mod_cast hp.out.one_lt)
  exact div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) h_pos.le

/-- For `p` prime and `n < p ^ K`, the base-`p` digit-sum loss `s_p(n) / (p - 1)` is at most `K`. -/
lemma digits_sum_div_le_of_lt_pow {n K : ℕ} (hn : n < p ^ K) :
    ((p.digits n).sum : ℝ) / (p - 1) ≤ K := by
  have hp1 : 1 < p := hp.out.one_lt
  have digit_le : ∀ d ∈ p.digits n, d ≤ p - 1 :=
    fun d hd ↦ le_sub_one_of_lt (digits_lt_base hp1 hd)
  have sum_le : (p.digits n).sum ≤ K * (p - 1) :=
    calc (p.digits n).sum ≤ (p.digits n).length * (p - 1) := sum_le_length_nsmul _ _ digit_le
      _ ≤ K * (p - 1) := Nat.mul_le_mul_right _ ((digits_length_le_iff hp1 n).2 hn)
  have h_pos : (0 : ℝ) < (p - 1 : ℕ) := cast_pos.2 (Nat.sub_pos_of_lt hp1)
  rw [← cast_pred hp.out.pos, div_le_iff₀ h_pos]
  exact_mod_cast sum_le

/-- Exact `p`-adic norm of `n!` in `ℂ_[p]` from Legendre's formula:
`‖n!‖ = p ^ (-((n - s_p(n)) / (p - 1)))`. -/
lemma norm_factorial_eq_rpow (n : ℕ) :
    ‖(n ! : ℂ_[p])‖ = (p : ℝ) ^ (-(((n : ℝ) - (p.digits n).sum) / (p - 1))) := by
  rw [norm_natCast_eq_inv_pow_padicValNat n.factorial_ne_zero, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg p.cast_nonneg, padicValNat_factorial_eq_div]

/-- The exact Legendre base-`p` digit-sum loss `(∑ x ∈ d.support, s_p(d x)) / (p - 1)` of a
multi-index `d` (zero on empty coordinates `d x = 0`). -/
noncomputable def digitSumLoss (p : ℕ) {α : Type*} (d : α →₀ ℕ) : ℝ :=
  ((∑ x ∈ d.support, (p.digits (d x)).sum : ℕ) : ℝ) / (p - 1)

lemma digitSumLoss_nonneg {α : Type*} (d : α →₀ ℕ) : 0 ≤ digitSumLoss p d := by
  have hp : (1 : ℝ) < p := mod_cast hp.out.one_lt
  exact div_nonneg (Nat.cast_nonneg _) (sub_pos.2 hp).le

omit hp in
lemma digitSumLoss_eq_sum {α : Type*} [Fintype α] (d : α →₀ ℕ) :
    digitSumLoss p d = ∑ x : α, ((p.digits (d x)).sum : ℝ) / (p - 1) := by
  rw [digitSumLoss, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_subset (f := fun x : α ↦ ((p.digits (d x)).sum : ℝ) / (p - 1))
    (Finset.subset_univ d.support) fun x _ hx ↦ ?_
  rw [Finsupp.notMem_support_iff.1 hx]
  simp

/-- Substituting `a` into the rescaled series `f(c X)` is substituting `c • a` into `f`. -/
@[simp]
lemma subst_rescale_eq_subst_smul {R : Type*} [CommRing R] {c : R} (a : MvPowerSeries σ R)
    (ha : HasSubst a) (f : R⟦X⟧) :
    (rescale c f).subst a = f.subst (c • a) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' c) ha, subst_smul ha, subst_X ha]

end New

end PadicExp

/-! ## Renaming the variables of a jet -/

section JetRename

open MvPolynomial Finsupp

/-- The jet pairing `P(∂)F(0)` of a polynomial `P` with a power series `F` is unchanged when both
are renamed along an injective map `e` of variables; `Q` is the renamed polynomial. -/
lemma New.jet_rename {σ τ R : Type} (e : σ ↪ τ) [CommRing R] {P : MvPolynomial σ R}
    {Q : MvPolynomial τ R} (h : rename e P = Q) (F : MvPowerSeries σ R) :
    jet R Q (F.rename e) = jet R P F := by
  subst h
  induction P using MvPolynomial.induction_on' with
  | monomial d r => simp [rename_monomial, ← embDomain_eq_mapDomain, prod, jet_monomial]
  | add P Q hP hQ => simp [hP, hQ]

end JetRename
