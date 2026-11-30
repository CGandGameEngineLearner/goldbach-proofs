import New.Derivatives.Divisibility.NormalForm
import New.Derivatives.FormalGroup.Exponent
import New.Derivatives.FormalGroup.Resolution
import New.Derivatives.Vacuum.TightFrames

/-!
# The normal form of theta products at non-split primes

The file treats products of theta functions at a prime `p` that is not split in `K = ℚ(√-d)`. Here
`θ` is the theta function of the CM curve, `y` the parameter `C.translatedY` of the curve, composed
with the forms `u† z`, and `E` is `K` with a root of unity adjoined.

The vectors `u` of `Eⁿ` form a resolution of the identity and are integral above `p`. The partner of
an infinite place `τ` of `E` is `-p ^ e τ`, and `Γ_e` is the coupling of the places with their
partners. Congruences modulo `π_p` between powers at a place and conjugation at its partner lead to
a normal form for `∏ θ(u_j† z) ^ m j` times an integral series in the `y(u† z)`.

## Main definitions and results

* `New.Parameters.norm_pow_sub_conj_partner_le_of_isConjugatePartner`: for any totally real `k` and
  conjugate-return exponent `e`, modulo `π_p`, the `p ^ e`-th power at a place `τ` is complex
  conjugation at its partner `P.partner s p e τ`.
* `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling_of_isConjugatePartner`: for any
  totally real `k` and a resolution of the identity by vectors `u` integral above `p`, the sum
  `∑ m j * (u_j† z) ^ p ^ e * (u_j† z)` is the coupling `Γ_e` modulo `π_p`.
* `New.Parameters.exists_hasNormalForm`: at `k = ℚ` and a non-split prime `p`, for a resolution of
  the identity by vectors `u` integral above `p`, the product `∏ θ(u_j† z) ^ m j` times an integral
  series in the `y(u† z)` has the normal form.

Notions from other files:
* `New.piPrime`, `New.piPrimeInt`: the number `π_p`, which is `√-d` if `p = d` and `p` otherwise, in
  `ℂ` and in the valuation ring (through the embedding `ιₚ : ℂ → ℂ_p`).
* `New.chiK`, `New.partnerExponents`: the character `χ_K`, with `χ_K(p) ≠ 1` at non-split `p`, and
  the set `I_p°` of exponents `e`: the odd ones if `p` is inert, all if `p = d`, none if `p` splits.
* `New.IsResolution`: the vectors `u` with multiplicities `m` satisfy `z = ∑ m j (u_j† z) u_j`,
  where `u† z = ∑ conj (τ(u_c)) z_(τ,c)`.
* `New.coupling`, `New.HasNormalForm`: `Γ_e = ∑ z_(τ,c) ^ p ^ e * z_(τ',c)` with `τ'` the partner
  of `τ`, and `F(ϖ z) = W exp (c_ϖ ∑ λ_{e j} Γ_e ^ p ^ j)` with `W` integral.
-/

/-! ## Substitution of a linear form -/

section LinearForm

open Finset MvPowerSeries Nat Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

open MvPolynomial

/-- The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = |D|`, where
`c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. -/
@[simp] lemma coeff_subst_linearSeries {D : X →₀ ℕ} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    (g.subst (linearSeries c)).coeff D =
      (∏ x : X, c x ^ D x) * (D.degree ! * g.coeff D.degree) / ∏ x : X, ((D x)! : ℂ_[p]) := by
  -- Apply the chain rule to the jet along the monomial `z ^ D`, and evaluate both jets.
  have h_monomial : linSubst (fun _ : Unit ↦ c) (monomial D 1) =
      (∏ x : X, c x ^ D x) • MvPolynomial.X () ^ D.degree := by
    simp only [linSubst, aeval_monomial]
    simp [prod_fintype, smul_pow, prod_smul, prod_pow_eq_pow_sum, degree_eq_sum]
  have h_chain : jet ℂ_[p] (monomial D 1) (g.subst (linearSeries c)) =
      jet ℂ_[p] (linSubst (fun _ : Unit ↦ c) (monomial D 1)) g :=
    jet_subst_linearSeries (fun _ : Unit ↦ c) (monomial D 1) g
  rw [h_monomial, X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jet_monomial,
    jet_monomial] at h_chain
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun x _ ↦ mod_cast factorial_ne_zero (D x)), mul_comm]
  simpa [prod_fintype, PowerSeries.coeff] using h_chain

/-- Scaling all variables of `g(∑ c_x z_x)` by `a` is scaling the variable of `g` by `a`. -/
@[simp] lemma rescale_subst_linearSeries {a : ℂ_[p]} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = (g.rescale a).subst (linearSeries c) := by
  ext D
  simp [coeff_subst_linearSeries, prod_pow_eq_pow_sum, degree_eq_sum, field,
    -subst_rescale_eq_subst_smul]

end New

end LinearForm

/-!
## Partners of places and couplings

The congruence for powers at partners compares two ring maps on generators of `𝓞 E`. It turns the
identity `∑ m_j τ(u_{j,c}) (u_j† z) = z_(τ,c)` into the congruence for the coupling.
-/

section Partner

open MvPowerSeries ComplexConjugate NumberField Finset

namespace New

/-- An element of the valuation ring of `ℂ_p` is divisible by `π_p` (`√-d` if `p = d`, else `p`)
exactly when its norm is at most that of `π_p`. -/
lemma piPrimeInt_dvd_iff {d p : ℕ} [Fact d.Prime] [Fact p.Prime] [PadicPlace p]
    {x : valRingCp p} : piPrimeInt d ∣ x ↔ ‖(x : ℂ_[p])‖ ≤ ‖ιₚ (piPrime d p)‖ :=
  dvd_iff_norm_le

namespace Parameters

/-- If `x ∈ PadicAlgCl p` has `‖x‖ < 1` and is fixed by the inertia group `inertiaGroup (Gp p)
(intQpBar p)`, then `‖x‖ ≤ p⁻¹`. -/
private lemma norm_le_inv_of_norm_lt_one_of_inertia_fixed {p : ℕ} [Fact p.Prime]
    {x : PadicAlgCl p} (hx : ‖x‖ < 1)
    (hfix : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), g x = x) :
    ‖x‖ ≤ (p : ℝ)⁻¹ := by
  by_cases hx_ne : x = 0
  · simp [hx_ne]
  have h_p_pos : 0 < valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val := by
    simp [valuationVia, Valuation.pos_iff, NeZero.ne]
  have h_p_lt : valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val < 1 :=
    Selmer.isUniformiser_ell.valuationVia_lt_one
  obtain ⟨n, hn⟩ := isLocalGalois_padic.exists_ordRat_eq_intCast
    (x := Additive.ofMul (Units.mk0 x hx_ne)) fun g hg ↦ DiscreteUnits.ext (hfix g hg)
  have h_val : (intQpBar p).valuation x =
      valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ n := by
    simpa using (Selmer.isUniformiser_ell.valuation_pow_eq_zpow_iff_mul_ordRat_eq isLocalGalois_padic
      (x := Additive.ofMul (Units.mk0 x hx_ne)) 1 n).mpr (by simpa using hn)
  have h_lt : (intQpBar p).valuation x < 1 := Selmer.valuation_intQpBar_lt_one_iff.2 hx
  have hn_pos : 1 ≤ n := by
    by_contra h_le
    push Not at h_le
    have hn0 : n ≤ 0 := by omega
    have h_ge : 1 ≤ valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ n := by
      rcases eq_or_lt_of_le hn0 with rfl | hlt
      · simp
      · exact ((one_lt_zpow_iff_right_of_lt_one₀ h_p_pos h_p_lt).2 hlt).le
    exact not_lt_of_ge h_ge (h_val ▸ h_lt)
  have h_le : (intQpBar p).valuation x ≤
      valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val := by
    rw [h_val]
    calc valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ n
        ≤ valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ (1 : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ h_p_pos h_p_lt.le hn_pos
      _ = _ := zpow_one _
  have h_norm : ‖x‖ ≤ ‖(p : PadicAlgCl p)‖ :=
    (Selmer.valuation_intQpBar_le_iff x (p : PadicAlgCl p)).1 (by simpa [valuationVia] using h_le)
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends] at h_norm
  simpa using h_norm

/-- Special to `k = ℚ`: let `p` be non-split in `P.F = ℚ(√-d)`
(`P.quadChar (primeBelow P.basePlace).asIdeal ≠ 1`) and let `ϖ` have valuation
`ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if
`p = d`. Then `c_ϖ π_p` has valuation `1 / (p - 1)`, where `c_ϖ = ϖ ^ (p + 1) / p` and `π_p` is
`√-d` if `p = d` and `p` otherwise. -/
lemma norm_pow_succ_div_mul_piPrimeInt (P : Parameters ℚ) {p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] (hp : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1) {ϖ : ℂ_[p]}
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p)) :
    ‖ϖ ^ (p + 1) / p * (piPrimeInt P.d : valRingCp p)‖ = p ^ (-(1 / (p - 1)) : ℝ) := by
  have hp_chi : chiK P.d p ≠ 1 := fun h1 ↦ hp <| by
    have hq_norm : (primeBelow (P.basePlace (k := ℚ)) (p := p)).q = p :=
      (New.splitsCompletely_rat hp_fact.out _ (natCast_mem_primeBelow P.basePlace)).1
    rw [P.quadChar_rat, hq_norm, h1]; simp
  -- The valuations of `ϖ ^ (p + 1)`, `1 / p` and `π_p` add up to `1 / (p - 1)`.
  have hp_gt : (1 : ℝ) < p := mod_cast hp_fact.out.one_lt
  have h_exponent :
      -varpiValuation P.d p * (p + 1) + 1 + -piPrimeValuation P.d p = -(1 / (p - 1)) := by
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
    obtain ⟨rfl, -⟩ | ⟨h_ne, h_split | h_inert⟩ := chiK_cases P.d p
    · grind [varpiValuation_self, piPrimeValuation_self]
    · exact absurd h_split hp_chi
    · have hp_sq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [varpiValuation_of_inert h_inert, piPrimeValuation_of_ne h_ne]
      field
  rw [norm_mul, norm_div, norm_pow, hϖ, norm_p_eq_inv, norm_piPrimeInt, ← h_exponent,
    Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one, div_inv_eq_mul,
    ← Real.rpow_mul_natCast (by positivity), Nat.cast_add, Nat.cast_one]

/-- Intrinsic Frobenius conjugate-return predicate on `F = k(√−δ)` (`conjugate-datum-repair.md`
§8 eq. (14)): `p ∤ P.q₁ s`, `p ∤ discr k`, and at `τ : P.Φ s` either `τ` lies above the unique
ramified prime `(δ)` (`p = P.d ∧ ‖ιₚ (Φ τ (P.rE s))‖ < 1`), or `τ` is locally unramified in
`F/k` (`‖ιₚ (Φ τ (P.rE s))‖ = 1`, covering all unramified primes `q_τ ≠ (δ)` including inert primes
above `p = P.d` when `[k : ℚ] ≥ 2`) and `frobAtGal (galoisClosureC (P.E s)) ^ e` sends
`Φ τ (P.rE s)` into the lower half-plane (`(emb (P.rE s)).im < 0`, i.e., `c g_w^e τ ∈ Φ`).
At `f(q_τ) ∣ e` this holds iff `P.quadChar q_τ = 0 ∨ (P.quadChar q_τ = -1 ∧ Odd (e / f(q_τ)))`
(`isConjugatePartner_iff_of_inertiaDeg_dvd`); at `k = ℚ` it specializes to `e ∈ partnerExponents P.d p`
(`isConjugatePartner_rat`). -/
def IsConjugatePartner {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (e : ℕ) (τ : P.Φ s) : Prop :=
  ¬p ∣ P.q₁ s ∧ ¬(p : ℤ) ∣ NumberField.discr k ∧
    ((p = P.d ∧ ‖ιₚ (Φ τ (P.rE s))‖ < 1) ∨
     (‖ιₚ (Φ τ (P.rE s))‖ = 1 ∧
       ((galoisClosureC (P.E s)).val ((frobAtGal (galoisClosureC (P.E s)) ^ e)
         (toGaloisClosureC (P.E s) (Φ τ) (P.rE s)))).im < 0))

/-- **Unramified-branch Frobenius congruence (all primes `p`, including inert `q_τ ≠ (δ)` above
`p = P.d`):** whenever `p ∤ P.q₁ s`, `p ∤ discr k`, `‖ιₚ (Φ τ (P.rE s))‖ = 1`, and
`(frobAtGal ^ e (Φ τ (P.rE s))).im < 0`, `τ(α) ^ p ^ e ≡ conj (τ'(α))` modulo `p` (`≤ p⁻¹`) for
every `α ∈ 𝓞 (P.E s)`. -/
private lemma norm_pow_sub_conj_partner_le_inv_of_unramified {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s}
    (hp_not_dvd_q₁ : ¬p ∣ P.q₁ s) (hp_not_dvd_discr_k : ¬(p : ℤ) ∣ NumberField.discr k)
    (hrE_norm : ‖ιₚ (Φ τ (P.rE s))‖ = 1)
    (him_neg : ((galoisClosureC (P.E s)).val ((frobAtGal (galoisClosureC (P.E s)) ^ e)
      (toGaloisClosureC (P.E s) (Φ τ) (P.rE s)))).im < 0)
    (α : 𝓞 (P.E s)) :
    ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ ≤ (p : ℝ)⁻¹ := by
  have hcop : p.Coprime (P.q₁ s) := hp_fact.out.coprime_iff_not_dvd.2 hp_not_dvd_q₁
  let L := galoisClosureC (P.E s)
  let φ : Gal(L / ℚ) := frobAtGal L ^ e
  let emb : P.E s →+* ℂ :=
    L.val.toRingHom.comp (φ.toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom)
  let w₁ : P.Φ s := InfinitePlace.mk emb
  let rE : P.E s := (P.rEInt s : P.E s)
  have hrE_eq : rE = P.rE s := P.coe_rEInt
  have hrE_sq_δ : rE ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
    rw [hrE_eq, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
      ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
  have hw₁_dichotomy : Φ w₁ = emb ∨ Φ w₁ = (starRingEnd ℂ).comp emb := by
    rcases InfinitePlace.mk_eq_iff.1 (P.mk_embOfPlace s w₁) with h | h
    · exact .inl h
    · refine .inr (RingHom.ext fun y ↦ ?_)
      have hy := congrArg (starRingEnd ℂ) (RingHom.congr_fun h y)
      change (P.embOfPlace s w₁) y = (starRingEnd ℂ) (emb y)
      simpa [ComplexEmbedding.conjugate] using hy
  have h_emb_frob (x : 𝓞 (P.E s)) : ‖ιₚ (Φ τ x) ^ p ^ e - ιₚ (emb x)‖ < 1 := by
    let xL : 𝓞 L := ⟨toGaloisClosureC (P.E s) (Φ τ) (x : P.E s),
      x.2.map (toGaloisClosureC (P.E s) (Φ τ)).toRingHom.toIntAlgHom⟩
    have h1 := frobAtGal_pow_spec L e xL
    have h_eq : (((frobAtGal L ^ e) (xL : L) : ℂ) - (xL : ℂ) ^ (p ^ e)) =
        emb x - (Φ τ x) ^ (p ^ e) := rfl
    rw [h_eq, map_sub, map_pow, norm_sub_rev] at h1
    exact h1
  let e₁ : P.E s →+* PadicAlgCl p :=
    (padicEmbOfPlace L).toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom
  let e₂ : P.E s →+* PadicAlgCl p :=
    (padicEmbOfPlace L).toRingHom.comp
      (toGaloisClosureC (P.E s) ((starRingEnd ℂ).comp (Φ (P.partner s p e τ)))).toRingHom
  have he₁ (y : P.E s) : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ y) = ιₚ (Φ τ y) :=
    algebraMap_padicEmbOfPlace L _
  have he₂ (y : P.E s) :
      algebraMap (PadicAlgCl p) ℂ_[p] (e₂ y) = ιₚ (conj (Φ (P.partner s p e τ) y)) :=
    algebraMap_padicEmbOfPlace L _
  let z : PadicAlgCl p := e₁ α ^ p ^ e - e₂ α
  have hz_norm : ‖z‖ = ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ := by
    rw [← norm_algebraMap' ℂ_[p] z]
    simp [z, map_sub, map_pow, he₁, he₂]
  rw [← hz_norm]
  have h_conj_partner : ∀ y : P.E s, conj (Φ (P.partner s p e τ) y) = emb y := by
    have hnot : ¬0 < (emb (P.rE s)).im := not_lt_of_gt him_neg
    have h_part : P.partner s p e τ = w₁ := by
      unfold Parameters.partner
      rw [dite_eq_left hcop]
      exact ite_eq_right hnot
    have hw₁_eq : Φ w₁ = (starRingEnd ℂ).comp emb :=
      hw₁_dichotomy.resolve_left fun h_eq ↦ hnot (h_eq ▸ P.phi_rE_im_pos s w₁)
    intro y
    rw [h_part, hw₁_eq]
    simp
  have hz_lt : ‖z‖ < 1 := by
    rw [hz_norm, h_conj_partner]
    exact h_emb_frob α
  have hp_ne_two : p ≠ 2 := fun h2 ↦
    hp_not_dvd_q₁ (h2 ▸ (((by norm_num : 2 ∣ 18480).trans P.dvd_18480).trans
      (P.q₀.dvd_mul_right _)))
  have h_norm_2 : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← norm_algebraMap' ℂ_[p], map_ofNat]
    exact ((p.coprime_primes hp_fact.out Nat.prime_two).2 hp_ne_two).norm_natCast_eq_one ℂ_[p]
  have h_inertia_fix (e₀ : P.E s →+* PadicAlgCl p) (he₀_norm : ‖e₀ rE‖ = 1)
      (g : Gp p) (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) :
      ∀ y : P.E s, g (e₀ y) = e₀ y := by
    have hg_k (a : k) : g (e₀ (algebraMap k (P.E s) a)) = e₀ (algebraMap k (P.E s) a) :=
      Selmer.apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hp_not_dvd_discr_k
        (e₀.comp (algebraMap k (P.E s))) hg a
    have _ : ThePrime p := ⟨⟩
    have hg_zeta : g (e₀ (P.ζ s)) = e₀ (P.ζ s) :=
      Selmer.apply_eq_self_of_mem_inertiaGroup hp_not_dvd_q₁ hg (e₀ (P.ζ s))
        (by rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one])
    have hg_rE_sq : (g (e₀ rE)) ^ 2 = (e₀ rE) ^ 2 := by
      rw [← map_pow, ← map_pow e₀, hrE_sq_δ, map_neg, map_neg, hg_k (P.δ : k)]
    have hg_rE : g (e₀ rE) = e₀ rE := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hg_rE_sq with hplus | hminus
      · exact hplus
      · exfalso
        have hmem : e₀ rE ∈ intQpBar p := by change ‖e₀ rE‖ ≤ 1; exact he₀_norm.le
        have hval_lt : (intQpBar p).valuation (g (e₀ rE) - e₀ rE) < 1 := by
          simpa [pow_one] using
            hg.valuation_sub_pow_lt_one ((ValuationSubring.valuation_le_one_iff (intQpBar p) _).2 hmem)
        have hsub : g (e₀ rE) - e₀ rE = -(2 * e₀ rE) := by rw [hminus]; ring
        have hnorm_sub : ‖g (e₀ rE) - e₀ rE‖ = 1 := by
          rw [hsub, norm_neg, norm_mul, h_norm_2, he₀_norm, mul_one]
        have h_inv_mem : (g (e₀ rE) - e₀ rE)⁻¹ ∈ intQpBar p := by
          change ‖(g (e₀ rE) - e₀ rE)⁻¹‖ ≤ 1; rw [norm_inv, hnorm_sub, inv_one]
        have h_ge : 1 ≤ (intQpBar p).valuation (g (e₀ rE) - e₀ rE) := by
          have h1 := (ValuationSubring.valuation_le_one_iff (intQpBar p) _).2 h_inv_mem
          rw [map_inv₀] at h1
          have hne : (intQpBar p).valuation (g (e₀ rE) - e₀ rE) ≠ 0 := by
            rw [Valuation.ne_zero_iff]
            exact norm_ne_zero_iff.1 (by rw [hnorm_sub]; exact one_ne_zero)
          exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h1
        exact not_lt_of_ge h_ge hval_lt
    exact P.ringHom_ext_of_k_sqrt_root s isPrimitiveRoot_zeta
      (h₁ := g.toRingHom.comp e₀) (h₂ := e₀) hg_k hg_rE hg_zeta
  have he₁_norm : ‖e₁ rE‖ = 1 := by rw [← norm_algebraMap' ℂ_[p], he₁, hrE_eq]; exact hrE_norm
  have he₂_norm : ‖e₂ rE‖ = 1 := by
    rw [← norm_algebraMap' ℂ_[p], he₂, h_conj_partner rE]
    have h_pow_norm : ‖ιₚ (Φ τ rE) ^ p ^ e‖ = 1 := by rw [norm_pow, hrE_eq, hrE_norm, one_pow]
    have h_lt : ‖ιₚ (Φ τ rE) ^ p ^ e - ιₚ (emb rE)‖ < 1 := h_emb_frob (P.rEInt s)
    have h_le : ‖ιₚ (emb rE)‖ ≤ 1 := by
      have hsplit : ιₚ (emb rE) = ιₚ (Φ τ rE) ^ p ^ e + -(ιₚ (Φ τ rE) ^ p ^ e - ιₚ (emb rE)) := by
        ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le h_pow_norm.le (by rw [norm_neg]; exact h_lt.le))
    have h_ge : 1 ≤ ‖ιₚ (emb rE)‖ := by
      by_contra hlt
      push Not at hlt
      have h1 : ‖ιₚ (Φ τ rE) ^ p ^ e‖ < 1 := by
        have hsplit : ιₚ (Φ τ rE) ^ p ^ e =
            (ιₚ (Φ τ rE) ^ p ^ e - ιₚ (emb rE)) + ιₚ (emb rE) := by ring
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h_lt hlt)
      linarith
    exact le_antisymm h_le h_ge
  have hz_fix : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), g z = z := fun g hg ↦ by
    simp only [z, map_sub, map_pow, h_inertia_fix e₁ he₁_norm g hg α,
      h_inertia_fix e₂ he₂_norm g hg α]
  exact norm_le_inv_of_norm_lt_one_of_inertia_fixed hz_lt hz_fix

/-- **Intrinsic Roadmap Lemma `lem:partner` for every totally real `k` on `F = k(√−δ)`:**
whenever `P.IsConjugatePartner s p e τ` holds, `τ(α) ^ p ^ e ≡ conj (τ'(α))` modulo `π_p` for all
`α ∈ 𝓞 (P.E s)`, where `τ' = P.partner s p e τ`. -/
lemma norm_pow_sub_conj_partner_le_of_isConjugatePartner {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s} (hcp : P.IsConjugatePartner s p e τ) (α : 𝓞 (P.E s)) :
    ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  obtain ⟨hp_not_dvd_q₁, hp_not_dvd_discr_k, h_case⟩ := hcp
  have hcop : p.Coprime (P.q₁ s) := hp_fact.out.coprime_iff_not_dvd.2 hp_not_dvd_q₁
  let L := galoisClosureC (P.E s)
  let φ : Gal(L / ℚ) := frobAtGal L ^ e
  let emb : P.E s →+* ℂ :=
    L.val.toRingHom.comp (φ.toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom)
  let w₁ : P.Φ s := InfinitePlace.mk emb
  let rE : P.E s := (P.rEInt s : P.E s)
  have hrE_eq : rE = P.rE s := P.coe_rEInt
  have hrE_sq_δ : rE ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
    rw [hrE_eq, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
      ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
  have hrE_star : star rE = -rE := by
    rw [← coe_star_ringOfIntegers, P.star_rEInt]; simp [rE]
  have hw₁_dichotomy : Φ w₁ = emb ∨ Φ w₁ = (starRingEnd ℂ).comp emb := by
    rcases InfinitePlace.mk_eq_iff.1 (P.mk_embOfPlace s w₁) with h | h
    · exact .inl h
    · refine .inr (RingHom.ext fun y ↦ ?_)
      have hy := congrArg (starRingEnd ℂ) (RingHom.congr_fun h y)
      change (P.embOfPlace s w₁) y = (starRingEnd ℂ) (emb y)
      simpa [ComplexEmbedding.conjugate] using hy
  have h_emb_frob (x : 𝓞 (P.E s)) : ‖ιₚ (Φ τ x) ^ p ^ e - ιₚ (emb x)‖ < 1 := by
    let xL : 𝓞 L := ⟨toGaloisClosureC (P.E s) (Φ τ) (x : P.E s),
      x.2.map (toGaloisClosureC (P.E s) (Φ τ)).toRingHom.toIntAlgHom⟩
    have h1 := frobAtGal_pow_spec L e xL
    have h_eq : (((frobAtGal L ^ e) (xL : L) : ℂ) - (xL : ℂ) ^ (p ^ e)) =
        emb x - (Φ τ x) ^ (p ^ e) := rfl
    rw [h_eq, map_sub, map_pow, norm_sub_rev] at h1
    exact h1
  let e₁ : P.E s →+* PadicAlgCl p :=
    (padicEmbOfPlace L).toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom
  let e₂ : P.E s →+* PadicAlgCl p :=
    (padicEmbOfPlace L).toRingHom.comp
      (toGaloisClosureC (P.E s) ((starRingEnd ℂ).comp (Φ (P.partner s p e τ)))).toRingHom
  have he₁ (y : P.E s) : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ y) = ιₚ (Φ τ y) :=
    algebraMap_padicEmbOfPlace L _
  have he₂ (y : P.E s) :
      algebraMap (PadicAlgCl p) ℂ_[p] (e₂ y) = ιₚ (conj (Φ (P.partner s p e τ) y)) :=
    algebraMap_padicEmbOfPlace L _
  let z : PadicAlgCl p := e₁ α ^ p ^ e - e₂ α
  have hz_norm : ‖z‖ = ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ := by
    rw [← norm_algebraMap' ℂ_[p] z]
    simp [z, map_sub, map_pow, he₁, he₂]
  rw [← hz_norm]
  have h_conj_partner_of_not_pos (hnot : ¬0 < (emb (P.rE s)).im) :
      ∀ y : P.E s, conj (Φ (P.partner s p e τ) y) = emb y := by
    have h_part : P.partner s p e τ = w₁ := by
      unfold Parameters.partner
      rw [dite_eq_left hcop]
      exact ite_eq_right hnot
    have hw₁_eq : Φ w₁ = (starRingEnd ℂ).comp emb :=
      hw₁_dichotomy.resolve_left fun h_eq ↦ hnot (h_eq ▸ P.phi_rE_im_pos s w₁)
    intro y
    rw [h_part, hw₁_eq]
    simp
  rcases h_case with ⟨rfl, hrE_lt⟩ | ⟨hrE_norm, him_neg⟩
  · -- Case `p = P.d` with `‖ιₚ (Φ τ (P.rE s))‖ < 1` (`τ` above the ramified prime `(δ)`).
    have h_norm_pi_sq : ‖ιₚ (piPrime P.d P.d)‖ ^ 2 = (P.d : ℝ)⁻¹ := by
      rw [norm_piPrime, piPrimeValuation_self, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
      rw [Real.rpow_neg_one]
    -- Show `P.placeRow s τ` induces `Ideal.span {P.δ}` of inertia degree 1, so `frobPlace` fixes it.
    have h_row_eq : P.placeRow s (P.partner s P.d e τ) = P.placeRow s τ := by
      rw [P.placeRow_partner s hcop e τ]
      refine (frobPlace_eq_self_iff (P.placeRow s τ) hp_not_dvd_discr_k e).2 ?_
      set q : FinPlace k := primeBelow (P.placeRow s τ) (p := P.d)
      have hδ_mem : P.δ ∈ q.asIdeal := by
        show ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ < 1
        have h_sq : (Φ τ (P.rE s)) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := by
          rw [← map_pow, ← hrE_eq, hrE_sq_δ, map_neg]
          have h_emb : (Φ τ).comp (algebraMap k (P.E s)) = (P.placeRow s τ).embedding := by
            have h_mk : InfinitePlace.mk ((Φ τ).comp (algebraMap k (P.E s))) = P.placeRow s τ := by
              conv_rhs => rw [Parameters.placeRow, ← mk_Φ τ, InfinitePlace.comap_mk]
            have h_isReal :=
              NumberField.IsTotallyReal.complexEmbedding_isReal ((Φ τ).comp (algebraMap k (P.E s)))
            rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans (InfinitePlace.mk_embedding _).symm) with
              h | h
            · exact h
            · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
          exact congrArg Neg.neg (RingHom.congr_fun h_emb (P.δ : k))
        have h_nsq : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 := by
          rw [← norm_pow, ← map_pow, h_sq, map_neg, norm_neg]
        rw [h_nsq]
        nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s)))]
      have hq_eq : q.asIdeal = Ideal.span {P.δ} :=
        ((P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1).eq_of_le q.isPrime.ne_top
          ((Ideal.span_singleton_le_iff_mem _).2 hδ_mem)).symm
      have h_q_card : q.q = P.d := by
        show q.asIdeal.absNorm = P.d
        rw [hq_eq]
        rfl
      have h_pow : P.d ^ q.asIdeal.inertiaDeg ℤ = P.d ^ 1 := by
        rw [pow_one, ← q.q_eq_pow_inertiaDeg (natCast_mem_primeBelow (P.placeRow s τ)), h_q_card]
      have h_f1 : q.asIdeal.inertiaDeg ℤ = 1 :=
        Nat.pow_right_injective P.d_prime.two_le h_pow
      rw [h_f1]
      exact one_dvd e
    have h_row_w₁ : P.placeRow s w₁ = P.placeRow s τ := by
      have h_part : P.placeRow s (P.partner s P.d e τ) = P.placeRow s w₁ := by
        unfold Parameters.partner
        rw [dite_eq_left hcop]
        dsimp only
        split_ifs
        · exact P.placeRow_smul s ⟨-1, P.neg_one_mem_galSubgroup s⟩ w₁
        · rfl
      exact h_part.symm.trans h_row_eq
    have h_emb_k (a : k) : emb (algebraMap k (P.E s) a) = Φ τ (algebraMap k (P.E s) a) := by
      have h_emb_v (v : P.Φ s) : (Φ v).comp (algebraMap k (P.E s)) = (P.placeRow s v).embedding := by
        have h_mk : InfinitePlace.mk ((Φ v).comp (algebraMap k (P.E s))) = P.placeRow s v := by
          conv_rhs => rw [Parameters.placeRow, ← mk_Φ v, InfinitePlace.comap_mk]
        have h_isReal :=
          NumberField.IsTotallyReal.complexEmbedding_isReal ((Φ v).comp (algebraMap k (P.E s)))
        rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans (InfinitePlace.mk_embedding _).symm) with h | h
        · exact h
        · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
      have h_w₁_k : emb (algebraMap k (P.E s) a) = Φ w₁ (algebraMap k (P.E s) a) := by
        rcases hw₁_dichotomy with h | h
        · rw [h]
        · have h_real := NumberField.IsTotallyReal.complexEmbedding_isReal
            (emb.comp (algebraMap k (P.E s)))
          have h_conj : (starRingEnd ℂ) (emb (algebraMap k (P.E s) a)) =
              emb (algebraMap k (P.E s) a) :=
            congrArg (fun f : k →+* ℂ ↦ f a) (ComplexEmbedding.isReal_iff.1 h_real)
          rw [h]
          exact h_conj.symm
      rw [h_w₁_k]
      change ((Φ w₁).comp (algebraMap k (P.E s))) a = ((Φ τ).comp (algebraMap k (P.E s))) a
      rw [h_emb_v w₁, h_emb_v τ, h_row_w₁]
    have h_norm_rE_sq : ‖ιₚ (Φ τ rE)‖ ^ 2 = (P.d : ℝ)⁻¹ := by
      have h_sq : (Φ τ rE) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := by
        rw [← map_pow, hrE_sq_δ, map_neg]
        have h_emb : (Φ τ).comp (algebraMap k (P.E s)) = (P.placeRow s τ).embedding := by
          have h_mk : InfinitePlace.mk ((Φ τ).comp (algebraMap k (P.E s))) = P.placeRow s τ := by
            conv_rhs => rw [Parameters.placeRow, ← mk_Φ τ, InfinitePlace.comap_mk]
          have h_isReal :=
            NumberField.IsTotallyReal.complexEmbedding_isReal ((Φ τ).comp (algebraMap k (P.E s)))
          rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans (InfinitePlace.mk_embedding _).symm) with
            h | h
          · exact h
          · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
        exact congrArg Neg.neg (RingHom.congr_fun h_emb (P.δ : k))
      rw [← norm_pow, ← map_pow, h_sq, map_neg, norm_neg]
      let φk : k →+* ℂ_[P.d] := ιₚ.comp (P.placeRow s τ).embedding
      let q : FinPlace k := placeOfEmb φk
      have hδ_mem : P.δ ∈ q.asIdeal := by
        rw [mem_placeOfEmb]
        change ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ < 1
        have h1 : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = ‖ιₚ (Φ τ rE)‖ ^ 2 := by
          rw [← norm_pow, ← map_pow, h_sq, map_neg, norm_neg]
        rw [h1, hrE_eq]
        nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s))), hrE_lt]
      have hq_eq : q.asIdeal = Ideal.span {P.δ} :=
        ((P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1).eq_of_le q.isPrime.ne_top
          ((Ideal.span_singleton_le_iff_mem _).2 hδ_mem)).symm
      have h_val_eq : q.intValuation P.δ = q.intValuation (P.d : 𝓞 k) := by
        have hδ_not_sq : P.δ ∉ q.asIdeal ^ 2 := hq_eq ▸ P.isPrime_span_δ.2.2.1
        have hd_mem : (P.d : 𝓞 k) ∈ q.asIdeal := natCast_mem_placeOfEmb φk
        have hd_not_sq : (P.d : 𝓞 k) ∉ q.asIdeal ^ 2 := hq_eq ▸ P.isPrime_span_δ.2.2.2.2
        have h1 : q.intValuation P.δ = WithZero.exp (-1 : ℤ) :=
          le_antisymm
            ((q.intValuation_le_pow_iff_mem P.δ 1).2 (by simpa using hδ_mem))
            (by
              by_contra hlt
              push Not at hlt
              have hle2 : q.intValuation P.δ ≤ WithZero.exp (-(2 : ℤ)) := by
                have hne : P.δ ≠ 0 := fun h0 ↦ by
                  have := P.norm_δ_prime
                  rw [h0, Ideal.span_singleton_zero, Ideal.absNorm_bot] at this
                  exact this.ne_zero rfl
                rw [q.intValuation_eq_exp_neg_multiplicity hne] at hlt ⊢
                rw [WithZero.exp_lt_exp] at hlt
                rw [WithZero.exp_le_exp]; omega
              exact hδ_not_sq ((q.intValuation_le_pow_iff_mem P.δ 2).1 hle2))
        have h2 : q.intValuation (P.d : 𝓞 k) = WithZero.exp (-1 : ℤ) :=
          le_antisymm
            ((q.intValuation_le_pow_iff_mem (P.d : 𝓞 k) 1).2 (by simpa using hd_mem))
            (by
              by_contra hlt
              push Not at hlt
              have hle2 : q.intValuation (P.d : 𝓞 k) ≤ WithZero.exp (-(2 : ℤ)) := by
                have hne : (P.d : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 P.d_prime.ne_zero
                rw [q.intValuation_eq_exp_neg_multiplicity hne] at hlt ⊢
                rw [WithZero.exp_lt_exp] at hlt
                rw [WithZero.exp_le_exp]; omega
              exact hd_not_sq ((q.intValuation_le_pow_iff_mem (P.d : 𝓞 k) 2).1 hle2))
        exact h1.trans h2.symm
      have h_nn : ‖φk (P.δ : k)‖₊ = ‖φk (P.d : k)‖₊ := by
        have h_val_k : Valued.v (algebraMap k (LocField q) (P.δ : k)) =
            Valued.v (algebraMap k (LocField q) (P.d : k)) := by
          rw [v_algebraMap_eq_valuation, v_algebraMap_eq_valuation,
            show (P.δ : k) = algebraMap (𝓞 k) k P.δ from rfl, q.valuation_of_algebraMap,
            show (P.d : k) = algebraMap (𝓞 k) k (P.d : 𝓞 k) by simp, q.valuation_of_algebraMap]
          exact h_val_eq
        have := (valuation_comap_placeOfEmbExtension_isEquiv φk).eq_iff.2 h_val_k
        simpa [q, placeOfEmbExtension_algebraMap] using this
      have h_real : ‖φk (P.δ : k)‖ = ‖φk (P.d : k)‖ := congrArg NNReal.toReal h_nn
      change ‖φk (P.δ : k)‖ = (P.d : ℝ)⁻¹
      rw [h_real]
      simp [φk, norm_p_eq_inv]
    -- Involution `σ = star ∘ galOfSubgroup neg1` of `P.E s` fixing `k` and `ζ` and negating `r_E`.
    let neg1 : P.galSubgroup s := ⟨-1, P.neg_one_mem_galSubgroup s⟩
    let σ : P.E s ≃+* P.E s := (P.galOfSubgroup s neg1).toRingEquiv.trans (starRingAut (R := P.E s))
    have hσ_inv : ∀ y : P.E s, σ (σ y) = y := by
      have h_sq : neg1 * neg1 = 1 := Subtype.ext (by simp [neg1])
      have h_comm : ∀ y : P.E s,
          P.galOfSubgroup s neg1 (star y) = star (P.galOfSubgroup s neg1 y) :=
        map_star_CM (P.galOfSubgroup s neg1).toRingHom
      intro y
      change star (P.galOfSubgroup s neg1 (star (P.galOfSubgroup s neg1 y))) = y
      rw [h_comm, star_star, ← AlgEquiv.mul_apply, ← map_mul, h_sq, map_one, AlgEquiv.one_apply]
    have hσ_k (a : k) : σ (algebraMap k (P.E s) a) = algebraMap k (P.E s) a := by
      change star (P.galOfSubgroup s neg1 (algebraMap k (P.E s) a)) = algebraMap k (P.E s) a
      rw [P.galOfSubgroup_algebraMap_k s neg1 a, P.star_algebraMap_k s a]
    have hσ_zeta : σ (P.ζ s) = P.ζ s := by
      change star (P.galOfSubgroup s neg1 (P.ζ s)) = P.ζ s
      rw [P.galOfSubgroup_zeta s neg1]
      have hq₁_gt : 1 < P.q₁ s := by
        have h18 : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
        omega
      change star (P.ζ s ^ ((-1 : ZMod (P.q₁ s)).val)) = P.ζ s
      have hval : (-1 : ZMod (P.q₁ s)).val = P.q₁ s - 1 := by
        have hq : P.q₁ s ≠ 0 := NeZero.ne _
        cases hn : P.q₁ s with
        | zero => exact absurd hn hq
        | succ m => exact ZMod.val_neg_one m
      rw [hval, star_pow, P.star_zeta]
      have hpow : (P.ζ s) ^ P.q₁ s = 1 := isPrimitiveRoot_zeta.pow_eq_one
      have hmul : (P.ζ s) ^ (P.q₁ s - 1) * P.ζ s = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow]
      rw [inv_pow, eq_inv_of_mul_eq_one_left hmul, inv_inv]
    have hσ_sqrt : σ rE = -rE := by
      change star (P.galOfSubgroup s neg1 rE) = -rE
      rw [P.galOfSubgroup_rEInt s neg1, hrE_star]
    have h_inertia_act (e₀ : P.E s →+* PadicAlgCl P.d) {g : Gp P.d}
        (hg : g ∈ inertiaGroup (Gp P.d) (intQpBar P.d)) :
        (g (e₀ rE) = e₀ rE → ∀ y : P.E s, g (e₀ y) = e₀ y) ∧
        (g (e₀ rE) = -e₀ rE → ∀ y : P.E s, g (e₀ y) = e₀ (σ y)) := by
      have hg_k (a : k) : g (e₀ (algebraMap k (P.E s) a)) = e₀ (algebraMap k (P.E s) a) :=
        Selmer.apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hp_not_dvd_discr_k
          (e₀.comp (algebraMap k (P.E s))) hg a
      have _ : ThePrime P.d := {}
      have hg_zeta : g (e₀ (P.ζ s)) = e₀ (P.ζ s) :=
        Selmer.apply_eq_self_of_mem_inertiaGroup hp_not_dvd_q₁ hg (e₀ (P.ζ s))
          (by rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one])
      refine ⟨fun hplus ↦ P.ringHom_ext_of_k_sqrt_root s isPrimitiveRoot_zeta
          (h₁ := g.toRingHom.comp e₀) (h₂ := e₀) hg_k hplus hg_zeta,
        fun hminus ↦ P.ringHom_ext_of_k_sqrt_root s isPrimitiveRoot_zeta
          (h₁ := g.toRingHom.comp e₀) (h₂ := e₀.comp σ.toRingHom)
          (fun a ↦ by simpa [hσ_k] using hg_k a)
          (by
            change g (e₀ rE) = e₀ (σ rE)
            rw [hσ_sqrt, map_neg]
            exact hminus)
          (by simpa [hσ_zeta] using hg_zeta)⟩
    have he₁₂_sqrt : e₂ rE = -e₁ rE := by
      apply (algebraMap (PadicAlgCl P.d) ℂ_[P.d]).injective
      rw [map_neg, he₁, he₂, hrE_eq, P.phi_rE, P.phi_rE, h_row_eq]
      simp [Complex.conj_I, Complex.conj_ofReal]
    have h_emb_rE_sq : (emb rE) ^ 2 = (Φ τ rE) ^ 2 := by
      rw [← map_pow emb rE 2, ← map_pow (Φ τ) rE 2, hrE_sq_δ, map_neg, map_neg]
      exact congrArg Neg.neg (h_emb_k (P.δ : k))
    have h_lt_one (x : 𝓞 (P.E s)) : ‖e₁ x ^ P.d ^ e - e₂ x‖ < 1 := by
      rw [← norm_algebraMap' ℂ_[P.d], map_sub, map_pow, he₁, he₂]
      by_cases hpos : 0 < (emb (P.rE s)).im
      · have h_part : P.partner s P.d e τ = neg1 • w₁ := by
          unfold Parameters.partner
          rw [dite_eq_left hcop]
          exact ite_eq_left hpos
        have hw₁_eq : Φ w₁ = emb :=
          hw₁_dichotomy.resolve_right fun h_eq ↦ by
            have h_im := P.phi_rE_im_pos s w₁
            rw [h_eq, RingHom.comp_apply, Complex.conj_im] at h_im
            linarith
        have h_conj_eq : conj (Φ (P.partner s P.d e τ) x) = emb (σ x) := by
          rw [h_part, P.phi_smul s neg1 w₁, hw₁_eq]
          exact (map_star_complex emb (P.galOfSubgroup s neg1 x)).symm
        rw [h_conj_eq]
        have h_diff_lt : ‖ιₚ (emb x) - ιₚ (emb (σ x))‖ < 1 := by
          let eEmb : P.E s →+* PadicAlgCl P.d :=
            (padicEmbOfPlace L).toRingHom.comp (toGaloisClosureC (P.E s) emb).toRingHom
          have heEmb (y : P.E s) : algebraMap (PadicAlgCl P.d) ℂ_[P.d] (eEmb y) = ιₚ (emb y) :=
            algebraMap_padicEmbOfPlace L _
          let w : PadicAlgCl P.d := eEmb (x - σ x)
          have hw_norm : ‖w‖ = ‖ιₚ (emb x) - ιₚ (emb (σ x))‖ := by
            rw [← norm_algebraMap' ℂ_[P.d] w, heEmb, map_sub, map_sub]
          rw [← hw_norm]
          have hw_le_one : ‖w‖ ≤ 1 := by
            rw [hw_norm]
            have hx1 : ‖ιₚ (emb x)‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp emb) x
            have hx2 : ‖ιₚ (emb (σ x))‖ ≤ 1 := by
              have hσ_int : IsIntegral ℤ (σ x) := x.2.map σ.toRingHom.toIntAlgHom
              exact norm_le_one_of_isIntegral (ιₚ.comp emb) hσ_int
            rw [sub_eq_add_neg]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (by rw [norm_neg]; exact max_le hx1 hx2)
          by_contra h_ge
          push Not at h_ge
          have h_eq_one : ‖w‖ = 1 := le_antisymm hw_le_one h_ge
          let s_d : PadicAlgCl P.d := eEmb rE
          have hs_norm : ‖s_d‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← norm_algebraMap' ℂ_[P.d] s_d, heEmb]
            have h_nsq : ‖ιₚ (emb rE)‖ ^ 2 = (P.d : ℝ)⁻¹ := by
              rw [← norm_pow, ← map_pow, h_emb_rE_sq, map_pow, norm_pow, h_norm_rE_sq]
            have h_pos : (0 : ℝ) < P.d := mod_cast P.d_prime.pos
            refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
            rw [h_nsq, ← Real.rpow_mul_natCast h_pos.le]
            norm_num
            rw [Real.rpow_neg_one]
          let c_inv : PadicAlgCl P.d := s_d / w
          have hc_inv_fix : ∀ g ∈ inertiaGroup (Gp P.d) (intQpBar P.d), g c_inv = c_inv := by
            intro g hg
            have hsq : (g s_d) ^ 2 = s_d ^ 2 := by
              have hg_δ : g (eEmb (algebraMap k (P.E s) (P.δ : k))) =
                  eEmb (algebraMap k (P.E s) (P.δ : k)) :=
                Selmer.apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hp_not_dvd_discr_k
                  (eEmb.comp (algebraMap k (P.E s))) hg (P.δ : k)
              have hs_sq : s_d ^ 2 = -eEmb (algebraMap k (P.E s) (P.δ : k)) := by
                simp only [s_d, rE, ← map_pow, P.rEInt_sq, map_neg]
                rfl
              rw [← map_pow, hs_sq, map_neg, hg_δ]
            rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hplus | hminus
            · rw [map_div₀, hplus, (h_inertia_act eEmb hg).1 hplus]
            · have hσw : σ (x - σ x) = -(x - σ x) := by rw [map_sub, hσ_inv, neg_sub]
              rw [map_div₀, hminus, (h_inertia_act eEmb hg).2 hminus, hσw, map_neg, neg_div_neg_eq]
          have hd_gt : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
          have hc_inv_norm : ‖c_inv‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [norm_div, hs_norm, h_eq_one, div_one]
          have hc_inv_lt : ‖c_inv‖ < 1 := by
            rw [hc_inv_norm]
            exact Real.rpow_lt_one_of_one_lt_of_neg hd_gt (by norm_num)
          have hc_inv_le := norm_le_inv_of_norm_lt_one_of_inertia_fixed hc_inv_lt hc_inv_fix
          rw [hc_inv_norm] at hc_inv_le
          have h_contra : (P.d : ℝ)⁻¹ < (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_lt_rpow_of_exponent_lt hd_gt (by norm_num)
          linarith
        have h_split : ιₚ (Φ τ x) ^ P.d ^ e - ιₚ (emb (σ x)) =
            (ιₚ (Φ τ x) ^ P.d ^ e - ιₚ (emb x)) + (ιₚ (emb x) - ιₚ (emb (σ x))) := by ring
        rw [h_split]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h_emb_frob x) h_diff_lt)
      · rw [h_conj_partner_of_not_pos hpos]
        exact h_emb_frob x
    have hz_lt : ‖z‖ < 1 := h_lt_one α
    have h_g_sq (g : Gp P.d) (hg : g ∈ inertiaGroup (Gp P.d) (intQpBar P.d)) :
        (g (e₁ rE)) ^ 2 = (e₁ rE) ^ 2 := by
      have hg_δ : g (e₁ (algebraMap k (P.E s) (P.δ : k))) =
          e₁ (algebraMap k (P.E s) (P.δ : k)) :=
        Selmer.apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hp_not_dvd_discr_k
          (e₁.comp (algebraMap k (P.E s))) hg (P.δ : k)
      have hr_sq : (e₁ rE) ^ 2 = -e₁ (algebraMap k (P.E s) (P.δ : k)) := by
        simp only [rE, ← map_pow, P.rEInt_sq, map_neg]; rfl
      rw [← map_pow, hr_sq, map_neg, hg_δ]
    by_cases h_all_fix : ∀ g ∈ inertiaGroup (Gp P.d) (intQpBar P.d), g (e₁ rE) = e₁ rE
    · have hz_fix : ∀ g ∈ inertiaGroup (Gp P.d) (intQpBar P.d), g z = z := fun g hg ↦ by
        have h1 := h_all_fix g hg
        have h2 : g (e₂ rE) = e₂ rE := by rw [he₁₂_sqrt, map_neg, h1]
        simp only [z, map_sub, map_pow, (h_inertia_act e₁ hg).1 h1, (h_inertia_act e₂ hg).1 h2]
      have hz_le := norm_le_inv_of_norm_lt_one_of_inertia_fixed hz_lt hz_fix
      have h_le_sqrt : (P.d : ℝ)⁻¹ ≤ ‖ιₚ (piPrime P.d P.d)‖ := by
        rw [norm_piPrime, piPrimeValuation_self, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (mod_cast P.d_prime.one_lt.le) (by norm_num)
      exact hz_le.trans h_le_sqrt
    · push Not at h_all_fix
      obtain ⟨g₀, hg₀, hg₀_ne⟩ := h_all_fix
      let σα : 𝓞 (P.E s) := ⟨σ α, α.2.map σ.toRingHom.toIntAlgHom⟩
      let z' : PadicAlgCl P.d := e₁ σα ^ P.d ^ e - e₂ σα
      have h_act_z (g : Gp P.d) (hg : g ∈ inertiaGroup (Gp P.d) (intQpBar P.d)) :
          (g z = z ∧ g z' = z') ∨ (g z = z' ∧ g z' = z) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h_g_sq g hg) with hplus | hminus
        · have hplus2 : g (e₂ rE) = e₂ rE := by rw [he₁₂_sqrt, map_neg, hplus]
          exact .inl ⟨by simp only [z, map_sub, map_pow, (h_inertia_act e₁ hg).1 hplus,
            (h_inertia_act e₂ hg).1 hplus2],
            by simp only [z', map_sub, map_pow, (h_inertia_act e₁ hg).1 hplus,
            (h_inertia_act e₂ hg).1 hplus2]⟩
        · have hminus2 : g (e₂ rE) = -e₂ rE := by rw [he₁₂_sqrt, map_neg, hminus, neg_neg]
          refine .inr ⟨?_, ?_⟩
          · show g (e₁ α ^ P.d ^ e - e₂ α) = e₁ (σ α) ^ P.d ^ e - e₂ (σ α)
            rw [map_sub, map_pow, (h_inertia_act e₁ hg).2 hminus, (h_inertia_act e₂ hg).2 hminus2]
          · show g (e₁ (σ α) ^ P.d ^ e - e₂ (σ α)) = e₁ α ^ P.d ^ e - e₂ α
            rw [map_sub, map_pow, (h_inertia_act e₁ hg).2 hminus, (h_inertia_act e₂ hg).2 hminus2,
              hσ_inv]
      have h_g0_z : g₀ z = z' := by
        have hminus := (sq_eq_sq_iff_eq_or_eq_neg.1 (h_g_sq g₀ hg₀)).resolve_left hg₀_ne
        have hminus2 : g₀ (e₂ rE) = -e₂ rE := by rw [he₁₂_sqrt, map_neg, hminus, neg_neg]
        show g₀ (e₁ α ^ P.d ^ e - e₂ α) = e₁ (σ α) ^ P.d ^ e - e₂ (σ α)
        rw [map_sub, map_pow, (h_inertia_act e₁ hg₀).2 hminus, (h_inertia_act e₂ hg₀).2 hminus2]
      have hz'_norm : ‖z'‖ = ‖z‖ := by
        rw [← h_g0_z]
        have h_iso : nndist (g₀ z) 0 = nndist z 0 := by simpa using nndist_smul g₀ z 0
        simpa [nndist_zero_right] using congrArg ((↑) : NNReal → ℝ) h_iso
      have hprod_fix : ∀ g ∈ inertiaGroup (Gp P.d) (intQpBar P.d), g (z * z') = z * z' := by
        intro g hg
        rcases h_act_z g hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [map_mul, h1, h2]
        · rw [map_mul, h1, h2, mul_comm]
      have hprod_norm : ‖z * z'‖ = ‖z‖ ^ 2 := by rw [norm_mul, hz'_norm, sq]
      have hprod_lt : ‖z * z'‖ < 1 := by rw [hprod_norm]; nlinarith [norm_nonneg z]
      have hprod_le := norm_le_inv_of_norm_lt_one_of_inertia_fixed hprod_lt hprod_fix
      rw [hprod_norm, ← h_norm_pi_sq] at hprod_le
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hprod_le
  · -- Case `‖ιₚ (Φ τ (P.rE s))‖ = 1` with `(emb (P.rE s)).im < 0`: locally unramified at `q_τ ≠ (δ)`.
    have hz_le : ‖z‖ ≤ (p : ℝ)⁻¹ := by
      rw [hz_norm]
      exact norm_pow_sub_conj_partner_le_inv_of_unramified hp_not_dvd_q₁ hp_not_dvd_discr_k
        hrE_norm him_neg α
    have h_inv_le_pi : (p : ℝ)⁻¹ ≤ ‖ιₚ (piPrime P.d p)‖ := by
      by_cases hpd : p = P.d
      · subst hpd
        rw [norm_piPrime, piPrimeValuation_self, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (mod_cast P.d_prime.one_lt.le) (by norm_num)
      · rw [piPrime, ite_eq_right hpd, map_natCast, norm_p_eq_inv]
    exact hz_le.trans h_inv_le_pi

private lemma pow_half_eq_neg_one_of_not_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} (hx0 : x ≠ 0) (hnsq : ¬IsSquare x) (hodd : Odd (Fintype.card F)) :
    x ^ ((Fintype.card F - 1) / 2) = -1 := by
  have h_half_mul : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by
    obtain ⟨r, hr⟩ := hodd; omega
  let xu : Fˣ := Units.mk0 x hx0
  have hcard_u : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hsq1 : (x ^ ((Fintype.card F - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h_half_mul, ← hcard_u]
    have h1 : (xu ^ Fintype.card Fˣ : Fˣ) = 1 := pow_card_eq_one
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, xu, Units.val_mk0] using congrArg Units.val h1
  rcases sq_eq_one_iff.1 hsq1 with hpos | hneg
  · exfalso
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.1 (hg xu)
    have hord_g : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
    have hxu_pow : xu ^ ((Fintype.card F - 1) / 2) = 1 := Units.ext (by simpa [xu] using hpos)
    have h_gr : g ^ (r * (((Fintype.card F - 1) / 2 : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hr, zpow_natCast, hxu_pow]
    have hdvd_z : (2 * ((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣
        r * (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
      have h1 : (orderOf g : ℤ) ∣ r * (((Fintype.card F - 1) / 2 : ℕ) : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.2 h_gr
      have h2 : (orderOf g : ℤ) = 2 * (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
        conv_lhs => rw [hord_g, ← h_half_mul]
        push_cast; rfl
      rwa [h2] at h1
    have h_half_pos : (0 : ℤ) < (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
      have hge2 : 1 < Fintype.card F := Fintype.one_lt_card
      obtain ⟨k, hk⟩ := hodd
      omega
    have h2_dvd_r : (2 : ℤ) ∣ r := by
      obtain ⟨t, ht⟩ := hdvd_z
      refine ⟨t, ?_⟩
      have : r * (((Fintype.card F - 1) / 2 : ℕ) : ℤ) =
          (2 * t) * (((Fintype.card F - 1) / 2 : ℕ) : ℤ) := by
        linear_combination ht
      exact mul_right_cancel₀ h_half_pos.ne' this
    obtain ⟨r₀, rfl⟩ := h2_dvd_r
    apply hnsq
    refine ⟨((g ^ r₀ : Fˣ) : F), ?_⟩
    have h1 : (g ^ r₀) * (g ^ r₀) = xu := by
      rw [← zpow_add, ← two_mul, hr]
    exact (congrArg Units.val h1).symm
  · exact hneg

/-- **Intrinsic ramified conjugate-return theorem (all totally real `k`):** if `τ : P.Φ s` lies
above the unique ramified prime `(P.δ)` of `P.F = k(√−δ) / k` (`P.quadChar q_τ = 0`), then
`P.IsConjugatePartner s p e τ` holds unconditionally for every exponent `e : ℕ`. -/
lemma isConjugatePartner_of_quadChar_eq_zero {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s}
    (hq : P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = 0) :
    P.IsConjugatePartner s p e τ := by
  set q : FinPlace k := primeBelow (P.placeRow s τ) (p := p)
  have hq_mem : q ∈ finPlacesAbove k p :=
    (mem_finPlacesAbove_iff hp_fact.out).2 (natCast_mem_primeBelow (P.placeRow s τ))
  have hq_ne : P.quadChar q.asIdeal ≠ 1 := by rw [hq]; norm_num
  have hp_not_dvd_q₁ : ¬p ∣ P.q₁ s := P.not_dvd_q₁_of_quadChar_ne_one hp_fact.out hq_mem hq_ne
  have hp_not_dvd_discr : ¬(p : ℤ) ∣ NumberField.discr k :=
    P.not_dvd_discr_of_quadChar_ne_one hp_fact.out hq_mem hq_ne
  have hq_span : q.asIdeal = Ideal.span {P.δ} := (P.quadChar_prime_eq_zero_iff q).1 hq
  have hp_eq_d : p = P.d := by
    have hq_pow := q.q_eq_pow_inertiaDeg (natCast_mem_primeBelow (P.placeRow s τ))
    have hq_d : q.q = P.d := by change q.asIdeal.absNorm = P.d; rw [hq_span]; rfl
    have h_dvd : p ∣ P.d := by
      rw [← hq_d, hq_pow]
      exact dvd_pow_self p (q.asIdeal.inertiaDeg_pos ℤ).ne'
    exact (Nat.prime_dvd_prime_iff_eq hp_fact.out P.d_prime).1 h_dvd
  have hδ_lt : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ < 1 := by
    change P.δ ∈ q.asIdeal
    rw [hq_span]
    exact Ideal.subset_span rfl
  have h_emb : (Φ τ).comp (algebraMap k (P.E s)) = (P.placeRow s τ).embedding := by
    have h_mk : InfinitePlace.mk ((Φ τ).comp (algebraMap k (P.E s))) = P.placeRow s τ := by
      conv_rhs => rw [Parameters.placeRow, ← mk_Φ τ, InfinitePlace.comap_mk]
    have h_isReal :=
      NumberField.IsTotallyReal.complexEmbedding_isReal ((Φ τ).comp (algebraMap k (P.E s)))
    rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans (InfinitePlace.mk_embedding _).symm) with h | h
    · exact h
    · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
  have h_sq : (Φ τ (P.rE s)) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := by
    rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
      ← IsScalarTower.algebraMap_apply k P.F (P.E s), map_neg]
    exact congrArg Neg.neg (RingHom.congr_fun h_emb (P.δ : k))
  have hrE_lt : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
    have h_nsq : ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 = ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ := by
      rw [← norm_pow, ← map_pow, h_sq, map_neg, norm_neg]
    nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s)))]
  exact ⟨hp_not_dvd_q₁, hp_not_dvd_discr, .inl ⟨hp_eq_d, hrE_lt⟩⟩

/-- Core intrinsic Frobenius sign flip for every totally real `k` (including `p = P.d` at any
unramified inert prime `q ≠ (δ)`): if `q_τ = primeBelow (P.placeRow s τ)` is inert in
`P.F = k(√−δ) / k` (`P.quadChar q_τ = -1`), `f(q_τ) ∣ e`, and `Odd (e / f(q_τ))`, then
`frobAtGal ^ e` negates the image of `P.rE s` in `galoisClosureC (P.E s)`. -/
private lemma frobAtGal_pow_rE_eq_neg_of_quadChar_eq_neg_one {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s}
    (hq : P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = -1)
    (hf_dvd : (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ ∣ e)
    (hodd : Odd (e / (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ)) :
    (frobAtGal (galoisClosureC (P.E s)) ^ e) (toGaloisClosureC (P.E s) (Φ τ) (P.rE s)) =
      -(toGaloisClosureC (P.E s) (Φ τ) (P.rE s)) := by
  set q : FinPlace k := primeBelow (P.placeRow s τ) (p := p)
  set f : ℕ := q.asIdeal.inertiaDeg ℤ
  have hq_mem : q ∈ finPlacesAbove k p :=
    (mem_finPlacesAbove_iff hp_fact.out).2 (natCast_mem_primeBelow (P.placeRow s τ))
  have hq_ne : P.quadChar q.asIdeal ≠ 1 := by rw [hq]; norm_num
  have hp_not_dvd_q₁ : ¬p ∣ P.q₁ s := P.not_dvd_q₁_of_quadChar_ne_one hp_fact.out hq_mem hq_ne
  have hp_not_dvd_discr : ¬(p : ℤ) ∣ NumberField.discr k :=
    P.not_dvd_discr_of_quadChar_ne_one hp_fact.out hq_mem hq_ne
  have hp_ge_13 : 13 ≤ p := P.thirteen_le_of_quadChar_ne_one hp_fact.out hq_mem hq_ne
  have hp_ne_two : p ≠ 2 := by omega
  have h_odd_p : Odd p := hp_fact.out.odd_of_ne_two hp_ne_two
  have hcop : p.Coprime (P.q₁ s) := hp_fact.out.coprime_iff_not_dvd.2 hp_not_dvd_q₁
  let L := galoisClosureC (P.E s)
  let φ : Gal(L / ℚ) := frobAtGal L ^ e
  let emb : P.E s →+* ℂ :=
    L.val.toRingHom.comp (φ.toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom)
  let α : L := toGaloisClosureC (P.E s) (Φ τ) (P.rE s)
  have h_emb_v (v : P.Φ s) : (Φ v).comp (algebraMap k (P.E s)) = (P.placeRow s v).embedding := by
    have h_mk : InfinitePlace.mk ((Φ v).comp (algebraMap k (P.E s))) = P.placeRow s v := by
      conv_rhs => rw [Parameters.placeRow, ← mk_Φ v, InfinitePlace.comap_mk]
    have h_isReal :=
      NumberField.IsTotallyReal.complexEmbedding_isReal ((Φ v).comp (algebraMap k (P.E s)))
    rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans (InfinitePlace.mk_embedding _).symm) with h | h
    · exact h
    · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
  have hα_sq_c : (α : ℂ) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := by
    change (Φ τ (P.rE s)) ^ 2 = _
    rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
      ← IsScalarTower.algebraMap_apply k P.F (P.E s), map_neg]
    exact congrArg Neg.neg (RingHom.congr_fun (h_emb_v τ) (P.δ : k))
  have hδ_not_mem : P.δ ∉ q.asIdeal := by
    intro hmem
    have h0 : P.quadChar q.asIdeal = 0 := by
      rw [P.quadChar_apply_prime]
      exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hmem
    rw [hq] at h0; norm_num at h0
  have h_norm_δ : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = 1 := by
    have hle : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ ≤ 1 :=
      norm_le_one_of_isIntegral (ιₚ.comp (P.placeRow s τ).embedding) P.δ.prop
    have hge : 1 ≤ ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ := not_lt.1 hδ_not_mem
    exact le_antisymm hle hge
  have h_norm_α : ‖ιₚ (α : ℂ)‖ = 1 := by
    have hnsq : ‖ιₚ (α : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow, hα_sq_c, map_neg, norm_neg, h_norm_δ]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hnsq
  -- Since `f ∣ e`, Frobenius fixes the base row `P.placeRow s τ`, so `φ (α ^ 2) = α ^ 2`.
  have h_row_eq : P.placeRow s (P.partner s p e τ) = P.placeRow s τ := by
    rw [P.placeRow_partner s hcop e τ]
    exact (frobPlace_eq_self_iff (P.placeRow s τ) hp_not_dvd_discr e).2 hf_dvd
  let w₁ : P.Φ s := InfinitePlace.mk emb
  have h_row_w₁ : P.placeRow s w₁ = P.placeRow s τ := by
    have h_part : P.placeRow s (P.partner s p e τ) = P.placeRow s w₁ := by
      unfold Parameters.partner
      rw [dite_eq_left hcop]
      dsimp only
      split_ifs
      · exact P.placeRow_smul s ⟨-1, P.neg_one_mem_galSubgroup s⟩ w₁
      · rfl
    exact h_part.symm.trans h_row_eq
  have hw₁_dichotomy : Φ w₁ = emb ∨ Φ w₁ = (starRingEnd ℂ).comp emb := by
    rcases InfinitePlace.mk_eq_iff.1 (P.mk_embOfPlace s w₁) with h | h
    · exact .inl h
    · refine .inr (RingHom.ext fun y ↦ ?_)
      have hy := congrArg (starRingEnd ℂ) (RingHom.congr_fun h y)
      change (P.embOfPlace s w₁) y = (starRingEnd ℂ) (emb y)
      simpa [ComplexEmbedding.conjugate] using hy
  have h_emb_k (a : k) : emb (algebraMap k (P.E s) a) = (P.placeRow s τ).embedding a := by
    have h_w₁_k : emb (algebraMap k (P.E s) a) = Φ w₁ (algebraMap k (P.E s) a) := by
      rcases hw₁_dichotomy with h | h
      · rw [h]
      · have h_real := NumberField.IsTotallyReal.complexEmbedding_isReal
          (emb.comp (algebraMap k (P.E s)))
        have h_conj : (starRingEnd ℂ) (emb (algebraMap k (P.E s) a)) =
            emb (algebraMap k (P.E s) a) :=
          congrArg (fun g : k →+* ℂ ↦ g a) (ComplexEmbedding.isReal_iff.1 h_real)
        rw [h]
        exact h_conj.symm
    rw [h_w₁_k]
    change ((Φ w₁).comp (algebraMap k (P.E s))) a = _
    rw [h_emb_v w₁, h_row_w₁]
  have hφα_sq : (φ α) ^ 2 = α ^ 2 := by
    apply Subtype.ext
    change (L.val (φ α)) ^ 2 = (α : ℂ) ^ 2
    have h1 : (L.val (φ α)) ^ 2 = emb ((P.rE s) ^ 2) := by
      change (emb (P.rE s)) ^ 2 = emb ((P.rE s) ^ 2)
      rw [map_pow]
    rw [h1, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
      ← IsScalarTower.algebraMap_apply k P.F (P.E s), map_neg, h_emb_k (P.δ : k), ← hα_sq_c]
  have hφ_cases : φ α = α ∨ φ α = -α := sq_eq_sq_iff_eq_or_eq_neg.1 hφα_sq
  have hφ_ne : φ α ≠ α := by
    intro hfix
    have hα_int : IsIntegral ℤ α := by
      have h1 := (P.rEInt s).2.map (toGaloisClosureC (P.E s) (Φ τ)).toRingHom.toIntAlgHom
      change IsIntegral ℤ ((toGaloisClosureC (P.E s) (Φ τ)) (P.rEInt s : P.E s)) at h1
      rwa [P.coe_rEInt] at h1
    let α_int : 𝓞 L := ⟨α, hα_int⟩
    have hfrob_α : ‖ιₚ ((α : ℂ) - (α : ℂ) ^ (p ^ e))‖ < 1 := by
      have h1 := frobAtGal_pow_spec L e α_int
      change ‖ιₚ ((φ α : ℂ) - (α : ℂ) ^ (p ^ e))‖ < 1 at h1
      rwa [hfix] at h1
    set m : ℕ := (p ^ e - 1) / 2
    have h_pe_eq : p ^ e = 2 * m + 1 := by
      obtain ⟨r, hr⟩ := h_odd_p.pow (n := e); omega
    have h_pow_eq : (α : ℂ) ^ (p ^ e) =
        (-(P.placeRow s τ).embedding (P.δ : k)) ^ m * (α : ℂ) := by
      conv_lhs => rw [h_pe_eq, pow_succ, pow_mul, hα_sq_c]
    have h_sub_eq : (α : ℂ) - (α : ℂ) ^ (p ^ e) =
        (1 - (-(P.placeRow s τ).embedding (P.δ : k)) ^ m) * (α : ℂ) := by
      rw [h_pow_eq]; ring
    have h_one_sub_lt : ‖ιₚ ((P.placeRow s τ).embedding (((1 - (-P.δ) ^ m : 𝓞 k) : k)))‖ < 1 := by
      have hcoe : (P.placeRow s τ).embedding (((1 - (-P.δ) ^ m : 𝓞 k) : k)) =
          1 - (-(P.placeRow s τ).embedding (P.δ : k)) ^ m := by
        simp [map_sub, map_pow, map_neg]
      rw [hcoe]
      rw [h_sub_eq, map_mul, norm_mul, h_norm_α, mul_one] at hfrob_α
      exact hfrob_α
    have h_mem_q : (1 : 𝓞 k) - (-P.δ) ^ m ∈ q.asIdeal := h_one_sub_lt
    -- Work in the finite residue field `F_q = 𝓞 k ⧸ q.asIdeal` of cardinality `p ^ f`.
    have : q.asIdeal.IsMaximal := q.isMaximal
    let : Field (𝓞 k ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
    have hfin : Finite (𝓞 k ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
    let : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
    let : DecidableEq (𝓞 k ⧸ q.asIdeal) := Classical.decEq _
    let mkq : 𝓞 k →+* (𝓞 k ⧸ q.asIdeal) := Ideal.Quotient.mk q.asIdeal
    have hcard_Fq : Fintype.card (𝓞 k ⧸ q.asIdeal) = p ^ f := by
      have h1 : q.asIdeal.absNorm = p ^ f :=
        q.q_eq_pow_inertiaDeg (natCast_mem_primeBelow (P.placeRow s τ))
      rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card] at h1
      change Nat.card (𝓞 k ⧸ q.asIdeal) = p ^ f at h1
      rwa [Nat.card_eq_fintype_card] at h1
    have h2_ne_zero : (2 : 𝓞 k ⧸ q.asIdeal) ≠ 0 := by
      intro h20
      have h2_mem : (2 : 𝓞 k) ∈ q.asIdeal :=
        (Ideal.Quotient.eq_zero_iff_mem).1 (by rwa [map_ofNat])
      have hp_mem : (p : 𝓞 k) ∈ q.asIdeal := natCast_mem_primeBelow (P.placeRow s τ)
      obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) 2 :=
        Nat.isCoprime_iff_coprime.2 (hp_fact.out.coprime_iff_not_dvd.2 fun h2 ↦
          hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp_fact.out Nat.prime_two).1 h2))
      have h1_mem : (1 : 𝓞 k) ∈ q.asIdeal := by
        have huv' : (u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 2 = 1 := by exact_mod_cast huv
        rw [← huv']
        exact q.asIdeal.add_mem (q.asIdeal.mul_mem_left _ hp_mem) (q.asIdeal.mul_mem_left _ h2_mem)
      exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1_mem)
    let x : 𝓞 k ⧸ q.asIdeal := mkq (-P.δ)
    have hx_ne : x ≠ 0 := fun hx0 ↦
      hδ_not_mem (by simpa using q.asIdeal.neg_mem ((Ideal.Quotient.eq_zero_iff_mem).1 hx0))
    have hx_pow_m : x ^ m = 1 := by
      have h0 : mkq (1 - (-P.δ) ^ m) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 h_mem_q
      rw [map_sub, map_one, map_pow] at h0
      exact (sub_eq_zero.1 h0).symm
    -- Show `¬IsSquare x` in `𝓞 k ⧸ q.asIdeal` from `P.quadChar q.asIdeal = -1`.
    have hx_not_sq : ¬IsSquare x := by
      rintro ⟨y, hy⟩
      let z : 𝓞 k ⧸ q.asIdeal := (y + 1) * (2 : 𝓞 k ⧸ q.asIdeal)⁻¹
      obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective z
      have h4_ne : (4 : 𝓞 k ⧸ q.asIdeal) ≠ 0 := by
        rw [show (4 : 𝓞 k ⧸ q.asIdeal) = 2 * 2 by norm_num]
        exact mul_ne_zero h2_ne_zero h2_ne_zero
      have hroot_Fq : mkq (z₀ ^ 2 - z₀ + P.four_dvd_one_add_δ.choose) = 0 := by
        apply mul_left_cancel₀ h4_ne
        rw [mul_zero, map_add, map_sub, map_pow, hz₀]
        have h4c : (4 : 𝓞 k ⧸ q.asIdeal) * mkq P.four_dvd_one_add_δ.choose = 1 - x := by
          have h1 := congrArg mkq P.four_dvd_one_add_δ.choose_spec
          simp only [map_add, map_one, map_mul, map_ofNat] at h1
          have hx_neg : x = -mkq P.δ := by simp [x]
          rw [hx_neg, sub_neg_eq_add, h1]
        have h2z : (2 : 𝓞 k ⧸ q.asIdeal) * z = y + 1 := by
          dsimp only [z]; rw [mul_left_comm, mul_inv_cancel₀ h2_ne_zero, mul_one]
        calc (4 : 𝓞 k ⧸ q.asIdeal) * (z ^ 2 - z + mkq P.four_dvd_one_add_δ.choose)
            = (2 * z - 1) ^ 2 - 1 + 4 * mkq P.four_dvd_one_add_δ.choose := by ring
          _ = y ^ 2 - 1 + (1 - x) := by rw [h2z, h4c]; ring
          _ = 0 := by rw [sq, ← hy]; ring
      have hroot : z₀ ^ 2 - z₀ + P.four_dvd_one_add_δ.choose ∈ q.asIdeal :=
        (Ideal.Quotient.eq_zero_iff_mem).1 hroot_Fq
      have h1 : P.quadChar q.asIdeal = 1 := by
        rw [P.quadChar_apply_prime, New.quadCharPrime, ite_eq_right hδ_not_mem,
          dite_eq_left P.four_dvd_one_add_δ, ite_eq_left ⟨z₀, hroot⟩]
      rw [hq] at h1; norm_num at h1
    -- Euler's criterion in `𝓞 k ⧸ q.asIdeal`: `x ^ ((p ^ f - 1) / 2) = -1`.
    have h_odd_pf : Odd (p ^ f) := h_odd_p.pow
    have hx_euler : x ^ ((p ^ f - 1) / 2) = -1 := by
      have h := pow_half_eq_neg_one_of_not_isSquare hx_ne hx_not_sq (hcard_Fq.symm ▸ h_odd_pf)
      rwa [hcard_Fq] at h
    -- Write `e = f * t` (`Odd t`); then `m = ((p ^ f - 1) / 2) * ∑_{j < t} (p ^ f)^j` with odd second factor.
    set t : ℕ := e / f
    have he_eq : e = f * t := (Nat.mul_div_cancel' hf_dvd).symm
    have h_decomp : m = (p ^ f - 1) / 2 * (∑ j ∈ Finset.range t, (p ^ f) ^ j) := by
      have h1 : p ^ e - 1 = (p ^ f - 1) * ∑ j ∈ Finset.range t, (p ^ f) ^ j := by
        have h_geom : (∑ j ∈ Finset.range t, ((p ^ f : ℕ) : ℤ) ^ j) * (((p ^ f : ℕ) : ℤ) - 1) =
            ((p ^ f : ℕ) : ℤ) ^ t - 1 := geom_sum_mul _ t
        have hge_pf : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp_fact.out.pos
        have hge_pe : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp_fact.out.pos
        zify [hge_pe, hge_pf]
        rw [he_eq, pow_mul]
        push_cast at h_geom
        linarith
      have h2 : 2 ∣ p ^ f - 1 := by obtain ⟨r, hr⟩ := h_odd_pf; exact ⟨r, by omega⟩
      dsimp only [m]
      rw [h1, Nat.mul_div_right_comm h2]
    have h_sum_odd : Odd (∑ j ∈ Finset.range t, (p ^ f) ^ j) := by
      have h_mod2 : (∑ j ∈ Finset.range t, (p ^ f) ^ j) % 2 = t % 2 := by
        rw [Finset.sum_nat_mod]
        have h1 : ∀ j ∈ Finset.range t, (p ^ f) ^ j % 2 = 1 := fun j _ ↦ by
          rw [Nat.pow_mod, Nat.odd_iff.1 h_odd_pf, one_pow]; norm_num
        rw [Finset.sum_congr rfl h1]; simp
      exact Nat.odd_iff.2 (h_mod2.trans (Nat.odd_iff.1 hodd))
    have hx_neg1 : x ^ m = -1 := by
      rw [h_decomp, pow_mul, hx_euler, h_sum_odd.neg_one_pow]
    have h2_zero : (2 : 𝓞 k ⧸ q.asIdeal) = 0 := by
      have h1 : (-1 : 𝓞 k ⧸ q.asIdeal) = 1 := hx_neg1.symm.trans hx_pow_m
      linear_combination -h1
    exact h2_ne_zero h2_zero
  exact hφ_cases.resolve_left hφ_ne

/-- **Intrinsic inert conjugate-return theorem (all totally real `k`, ALL primes `p` including
inert primes `q_τ ≠ (δ)` above `p = P.d`):** for every totally real number field `k`, every prime
`p`, and every place `τ : P.Φ s` whose base prime `q_τ = primeBelow (P.placeRow s τ)` is inert in
`P.F = k(√−δ) / k` (`P.quadChar q_τ = -1`), `P.IsConjugatePartner s p e τ` holds unconditionally
for every exponent `e` divisible by `f = q_τ.asIdeal.inertiaDeg ℤ` with `Odd (e / f)`. -/
lemma isConjugatePartner_of_quadChar_eq_neg_one {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s}
    (hq : P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = -1)
    (hf_dvd : (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ ∣ e)
    (hodd : Odd (e / (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ)) :
    P.IsConjugatePartner s p e τ := by
  set q : FinPlace k := primeBelow (P.placeRow s τ) (p := p)
  have hq_mem : q ∈ finPlacesAbove k p :=
    (mem_finPlacesAbove_iff hp_fact.out).2 (natCast_mem_primeBelow (P.placeRow s τ))
  have hq_ne : P.quadChar q.asIdeal ≠ 1 := by rw [hq]; norm_num
  have hδ_not_mem : P.δ ∉ q.asIdeal := by
    intro hmem
    have h0 : P.quadChar q.asIdeal = 0 := by
      rw [P.quadChar_apply_prime]
      exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hmem
    rw [hq] at h0; norm_num at h0
  have h_norm_δ : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = 1 := by
    have hle : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ ≤ 1 :=
      norm_le_one_of_isIntegral (ιₚ.comp (P.placeRow s τ).embedding) P.δ.prop
    exact le_antisymm hle (not_lt.1 hδ_not_mem)
  have h_norm_rE : ‖ιₚ (Φ τ (P.rE s))‖ = 1 := by
    have h_sq : (Φ τ (P.rE s)) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := by
      rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
        ← IsScalarTower.algebraMap_apply k P.F (P.E s), map_neg,
        ← RingHom.comp_apply, (P.placeRow_embedding s τ).symm]
    have hnsq : ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow, h_sq, map_neg, norm_neg, h_norm_δ]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hnsq
  refine ⟨P.not_dvd_q₁_of_quadChar_ne_one hp_fact.out hq_mem hq_ne,
    P.not_dvd_discr_of_quadChar_ne_one hp_fact.out hq_mem hq_ne, .inr ⟨h_norm_rE, ?_⟩⟩
  rw [frobAtGal_pow_rE_eq_neg_of_quadChar_eq_neg_one hq hf_dvd hodd, map_neg, Complex.neg_im]
  change -(Φ τ (P.rE s)).im < 0
  linarith [P.phi_rE_im_pos s τ]

/-- **Unconditional all-totally-real-`k` inert Frobenius congruence (INCLUDING `p = P.d` at any
unramified inert prime `q ≠ (δ)`):**
whenever `q = primeBelow (P.placeRow s τ)` is inert in `P.F / k` (`P.quadChar q.asIdeal = -1`),
`f(q) ∣ e`, and `Odd (e / f(q))`, `τ(α) ^ p ^ e ≡ conj (τ'(α))` modulo `p` (norm `≤ p⁻¹`) for all
`α ∈ 𝓞 (P.E s)`. -/
lemma norm_pow_sub_conj_partner_le_of_quadChar_eq_neg_one {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s}
    (hq_neg : P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = -1)
    (hf_dvd : (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ ∣ e)
    (h_odd : Odd (e / (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ))
    (α : 𝓞 (P.E s)) :
    ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨hp_q₁, hp_discr, h_case⟩ := isConjugatePartner_of_quadChar_eq_neg_one hq_neg hf_dvd h_odd
  rcases h_case with ⟨-, hlt⟩ | ⟨hrE_norm, him_neg⟩
  · exfalso
    set q : FinPlace k := primeBelow (P.placeRow s τ) (p := p)
    have hδ_mem : P.δ ∈ q.asIdeal := by
      show ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ < 1
      have h_sq : (Φ τ (P.rE s)) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := by
        rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
          ← IsScalarTower.algebraMap_apply k P.F (P.E s), map_neg,
          ← RingHom.comp_apply, (P.placeRow_embedding s τ).symm]
      have h_nsq : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 := by
        rw [← norm_pow, ← map_pow, h_sq, map_neg, norm_neg]
      rw [h_nsq]; nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s)))]
    have h0 : P.quadChar q.asIdeal = 0 := by
      rw [P.quadChar_apply_prime]; exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hδ_mem
    rw [hq_neg] at h0; norm_num at h0
  · exact norm_pow_sub_conj_partner_le_inv_of_unramified hp_q₁ hp_discr hrE_norm him_neg α

/-- Characterises the exact `P.localWeight q e = 1` case on `P : Parameters k`:
`P.localWeight q e = 1` implies `q` is unramified over `ℚ`, inert in `P.F / k`
(`P.quadChar q.asIdeal = -1`), and `e` is an odd multiple of `q.asIdeal.inertiaDeg ℤ`. -/
lemma quadChar_eq_neg_one_of_localWeight_eq_one {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {q : FinPlace k} {e : ℕ}
    (hw : P.localWeight q e = 1) :
    P.quadChar q.asIdeal = -1 ∧ q.asIdeal.inertiaDeg ℤ ∣ e ∧
      Odd (e / q.asIdeal.inertiaDeg ℤ) ∧ q.asIdeal.ramificationIdx ℤ = 1 := by
  rw [Parameters.localWeight] at hw
  have he : e ≠ 0 := fun h0 ↦ by simp [h0] at hw
  rw [ite_eq_right he] at hw
  have hdvd : q.asIdeal.inertiaDeg ℤ ∣ e := by
    by_contra hnd
    rw [ite_eq_right hnd] at hw
    norm_num at hw
  rw [ite_eq_left hdvd] at hw
  have hdiv : (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re /
      (q.asIdeal.ramificationIdx ℤ : ℝ) = -1 := by linarith
  have he_pos : (1 : ℝ) ≤ (q.asIdeal.ramificationIdx ℤ : ℝ) := by
    exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ
  have hre_ge : -1 ≤ (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re := by
    have hnorm : ‖P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (P.norm_quadChar_le_one q.asIdeal)
    linarith [neg_abs_le (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re,
      Complex.abs_re_le_norm (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ))]
  have hre_eq : (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re =
      -(q.asIdeal.ramificationIdx ℤ : ℝ) := by
    have hne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 := by linarith
    field_simp [hne] at hdiv
    linarith
  have hram : q.asIdeal.ramificationIdx ℤ = 1 := by
    have h1 : (q.asIdeal.ramificationIdx ℤ : ℝ) ≤ 1 := by linarith
    have h2 : q.asIdeal.ramificationIdx ℤ ≤ 1 := by exact_mod_cast h1
    have h3 : 1 ≤ q.asIdeal.ramificationIdx ℤ := q.asIdeal.ramificationIdx_pos ℤ
    omega
  have hre_neg1 : (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re = -1 := by
    rw [hre_eq, hram]; norm_num
  rcases P.quadChar_prime_values q with h0 | h1 | hneg
  · have hm_pos : 0 < e / q.asIdeal.inertiaDeg ℤ :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hdvd) (q.asIdeal.inertiaDeg_pos ℤ)
    rw [h0, zero_pow hm_pos.ne'] at hre_neg1; norm_num at hre_neg1
  · rw [h1, one_pow] at hre_neg1; norm_num at hre_neg1
  · refine ⟨hneg, hdvd, ?_, hram⟩
    rcases Nat.even_or_odd (e / q.asIdeal.inertiaDeg ℤ) with hev | hodd
    · rw [hneg, hev.neg_one_pow] at hre_neg1; norm_num at hre_neg1
    · exact hodd

/-- **Intrinsic `P.localWeight`-driven conjugate-partner congruence (all totally real `k`):**
whenever `P.localWeight (primeBelow (P.placeRow s τ)) e = 1`, `τ(α) ^ p ^ e ≡ conj (τ'(α))` modulo
`p` (`≤ p⁻¹`) for all `α ∈ 𝓞 (P.E s)` unconditionally for every totally real `k` (including `p = P.d`
at unramified inert primes `q ≠ (δ)`). -/
lemma norm_pow_sub_conj_partner_le_of_localWeight_eq_one {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s}
    (hw : P.localWeight (primeBelow (P.placeRow s τ) (p := p)) e = 1)
    (α : 𝓞 (P.E s)) :
    ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨hq_neg, hf_dvd, h_odd, -⟩ := quadChar_eq_neg_one_of_localWeight_eq_one hw
  exact norm_pow_sub_conj_partner_le_of_quadChar_eq_neg_one hq_neg hf_dvd h_odd α

/-- **Exact intrinsic Frobenius-return biconditional at row-returning exponents (`f(q_τ) ∣ e`,
`conjugate-datum-repair.md` §8 eq. (14)):** for every totally real `k`, every prime `p` with
`p ∤ P.q₁ s` and `p ∤ discr k` (including `p = P.d` at mixed primes `q_τ | P.d`), every `τ : P.Φ s`,
and every `e` divisible by `f = (primeBelow (P.placeRow s τ)).asIdeal.inertiaDeg ℤ`, the literal
Frobenius-pattern predicate `P.IsConjugatePartner s p e τ` holds if and only if either `q_τ = (δ)`
(`P.quadChar q_τ = 0`) or `q_τ` is inert in `P.F / k` (`P.quadChar q_τ = -1`) and `Odd (e / f)`.
(Together with `isConjugatePartner_of_quadChar_eq_neg_one` and
`quadChar_eq_neg_one_of_localWeight_eq_one`, strictly supersedes the retired all-inert wrapper
`isConjugatePartner_of_forall_localWeight_one`.) -/
lemma isConjugatePartner_iff_of_inertiaDeg_dvd {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} {τ : P.Φ s}
    (hf_dvd : (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ ∣ e) :
    P.IsConjugatePartner s p e τ ↔
      P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = 0 ∨
        (P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = -1 ∧
          Odd (e / (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ)) := by
  set q : FinPlace k := primeBelow (P.placeRow s τ) (p := p)
  set f : ℕ := q.asIdeal.inertiaDeg ℤ
  refine ⟨fun hcp ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hp_not_dvd_q₁, hp_not_dvd_discr, h_case⟩ := hcp
    have h_emb_v (v : P.Φ s) : (Φ v).comp (algebraMap k (P.E s)) = (P.placeRow s v).embedding := by
      have h_mk : InfinitePlace.mk ((Φ v).comp (algebraMap k (P.E s))) = P.placeRow s v := by
        conv_rhs => rw [Parameters.placeRow, ← mk_Φ v, InfinitePlace.comap_mk]
      have h_isReal :=
        NumberField.IsTotallyReal.complexEmbedding_isReal ((Φ v).comp (algebraMap k (P.E s)))
      rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans (InfinitePlace.mk_embedding _).symm) with h | h
      · exact h
      · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
    have h_rE_sq_c : (Φ τ (P.rE s)) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := by
      rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
        ← IsScalarTower.algebraMap_apply k P.F (P.E s), map_neg]
      exact congrArg Neg.neg (RingHom.congr_fun (h_emb_v τ) (P.δ : k))
    rcases h_case with ⟨_, hrE_lt⟩ | ⟨hrE_norm, him_neg⟩
    · refine .inl ?_
      have hδ_mem : P.δ ∈ q.asIdeal := by
        show ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ < 1
        have h_nsq : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 := by
          rw [← norm_pow, ← map_pow, h_rE_sq_c, map_neg, norm_neg]
        rw [h_nsq]
        nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s)))]
      rw [P.quadChar_apply_prime]
      exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hδ_mem
    · refine .inr ?_
      have hδ_not_mem : P.δ ∉ q.asIdeal := by
        intro hmem
        have h_nsq : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = 1 := by
          rw [show ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ = ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 by
            rw [← norm_pow, ← map_pow, h_rE_sq_c, map_neg, norm_neg], hrE_norm, one_pow]
        have hlt : ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ < 1 := hmem
        linarith
      have hcop : p.Coprime (P.q₁ s) := hp_fact.out.coprime_iff_not_dvd.2 hp_not_dvd_q₁
      have hp_ne_two : p ≠ 2 := fun h2 ↦
        hp_not_dvd_q₁ (h2 ▸ (((by norm_num : 2 ∣ 18480).trans P.dvd_18480).trans
          (P.q₀.dvd_mul_right _)))
      have h_odd_p : Odd p := hp_fact.out.odd_of_ne_two hp_ne_two
      let L := galoisClosureC (P.E s)
      let φ : Gal(L / ℚ) := frobAtGal L ^ e
      let emb : P.E s →+* ℂ :=
        L.val.toRingHom.comp (φ.toRingHom.comp (toGaloisClosureC (P.E s) (Φ τ)).toRingHom)
      let α : L := toGaloisClosureC (P.E s) (Φ τ) (P.rE s)
      have h_row_eq : P.placeRow s (P.partner s p e τ) = P.placeRow s τ := by
        rw [P.placeRow_partner s hcop e τ]
        exact (frobPlace_eq_self_iff (P.placeRow s τ) hp_not_dvd_discr e).2 hf_dvd
      let w₁ : P.Φ s := InfinitePlace.mk emb
      have h_row_w₁ : P.placeRow s w₁ = P.placeRow s τ := by
        have h_part : P.placeRow s (P.partner s p e τ) = P.placeRow s w₁ := by
          unfold Parameters.partner
          rw [dite_eq_left hcop]
          dsimp only
          split_ifs
          · exact P.placeRow_smul s ⟨-1, P.neg_one_mem_galSubgroup s⟩ w₁
          · rfl
        exact h_part.symm.trans h_row_eq
      have hw₁_dichotomy : Φ w₁ = emb ∨ Φ w₁ = (starRingEnd ℂ).comp emb := by
        rcases InfinitePlace.mk_eq_iff.1 (P.mk_embOfPlace s w₁) with h | h
        · exact .inl h
        · refine .inr (RingHom.ext fun y ↦ ?_)
          have hy := congrArg (starRingEnd ℂ) (RingHom.congr_fun h y)
          change (P.embOfPlace s w₁) y = (starRingEnd ℂ) (emb y)
          simpa [ComplexEmbedding.conjugate] using hy
      have h_emb_k (a : k) : emb (algebraMap k (P.E s) a) = (P.placeRow s τ).embedding a := by
        have h_w₁_k : emb (algebraMap k (P.E s) a) = Φ w₁ (algebraMap k (P.E s) a) := by
          rcases hw₁_dichotomy with h | h
          · rw [h]
          · have h_real := NumberField.IsTotallyReal.complexEmbedding_isReal
              (emb.comp (algebraMap k (P.E s)))
            have h_conj : (starRingEnd ℂ) (emb (algebraMap k (P.E s) a)) =
                emb (algebraMap k (P.E s) a) :=
              congrArg (fun g : k →+* ℂ ↦ g a) (ComplexEmbedding.isReal_iff.1 h_real)
            rw [h]
            exact h_conj.symm
        rw [h_w₁_k]
        change ((Φ w₁).comp (algebraMap k (P.E s))) a = _
        rw [h_emb_v w₁, h_row_w₁]
      have hφα_sq : (φ α) ^ 2 = α ^ 2 := by
        apply Subtype.ext
        change (L.val (φ α)) ^ 2 = (α : ℂ) ^ 2
        have h1 : (L.val (φ α)) ^ 2 = emb ((P.rE s) ^ 2) := by
          change (emb (P.rE s)) ^ 2 = emb ((P.rE s) ^ 2)
          rw [map_pow]
        rw [h1, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
          ← IsScalarTower.algebraMap_apply k P.F (P.E s), map_neg, h_emb_k (P.δ : k)]
        exact h_rE_sq_c.symm
      have hφ_neg : φ α = -α := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hφα_sq with hpos | hneg
        · exfalso
          have h1 : (L.val (φ α)).im = (Φ τ (P.rE s)).im := congrArg Complex.im (congrArg L.val hpos)
          linarith [P.phi_rE_im_pos s τ]
        · exact hneg
      have hα_int : IsIntegral ℤ α := by
        have h1 := (P.rEInt s).2.map (toGaloisClosureC (P.E s) (Φ τ)).toRingHom.toIntAlgHom
        change IsIntegral ℤ ((toGaloisClosureC (P.E s) (Φ τ)) (P.rEInt s : P.E s)) at h1
        rwa [P.coe_rEInt] at h1
      let α_int : 𝓞 L := ⟨α, hα_int⟩
      have hfrob_α : ‖ιₚ (-(α : ℂ) - (α : ℂ) ^ (p ^ e))‖ < 1 := by
        have h1 := frobAtGal_pow_spec L e α_int
        change ‖ιₚ ((φ α : ℂ) - (α : ℂ) ^ (p ^ e))‖ < 1 at h1
        simpa [hφ_neg] using h1
      set m : ℕ := (p ^ e - 1) / 2
      have h_pe_eq : p ^ e = 2 * m + 1 := by
        obtain ⟨r, hr⟩ := h_odd_p.pow (n := e); omega
      have h_pow_eq : (α : ℂ) ^ (p ^ e) =
          (-(P.placeRow s τ).embedding (P.δ : k)) ^ m * (α : ℂ) := by
        have hα2 : (α : ℂ) ^ 2 = -(P.placeRow s τ).embedding (P.δ : k) := h_rE_sq_c
        conv_lhs => rw [h_pe_eq, pow_succ, pow_mul, hα2]
      have h_sub_eq : -(α : ℂ) - (α : ℂ) ^ (p ^ e) =
          -(1 + (-(P.placeRow s τ).embedding (P.δ : k)) ^ m) * (α : ℂ) := by
        rw [h_pow_eq]; ring
      have h_mem_q : (1 : 𝓞 k) + (-P.δ) ^ m ∈ q.asIdeal := by
        show ‖ιₚ ((P.placeRow s τ).embedding (((1 + (-P.δ) ^ m : 𝓞 k) : k)))‖ < 1
        have hcoe : (P.placeRow s τ).embedding (((1 + (-P.δ) ^ m : 𝓞 k) : k)) =
            1 + (-(P.placeRow s τ).embedding (P.δ : k)) ^ m := by
          simp [map_add, map_pow, map_neg]
        rw [hcoe]
        have hnorm_α : ‖ιₚ (α : ℂ)‖ = 1 := hrE_norm
        rw [h_sub_eq, map_mul, norm_mul, hnorm_α, mul_one, map_neg, norm_neg] at hfrob_α
        exact hfrob_α
      have : q.asIdeal.IsMaximal := q.isMaximal
      let : Field (𝓞 k ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
      have hfin : Finite (𝓞 k ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
      let : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
      let : DecidableEq (𝓞 k ⧸ q.asIdeal) := Classical.decEq _
      let mkq : 𝓞 k →+* (𝓞 k ⧸ q.asIdeal) := Ideal.Quotient.mk q.asIdeal
      have hcard_Fq : Fintype.card (𝓞 k ⧸ q.asIdeal) = p ^ f := by
        have h1 : q.asIdeal.absNorm = p ^ f :=
          q.q_eq_pow_inertiaDeg (natCast_mem_primeBelow (P.placeRow s τ))
        rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card] at h1
        change Nat.card (𝓞 k ⧸ q.asIdeal) = p ^ f at h1
        rwa [Nat.card_eq_fintype_card] at h1
      have h2_ne_zero : (2 : 𝓞 k ⧸ q.asIdeal) ≠ 0 := by
        intro h20
        have h2_mem : (2 : 𝓞 k) ∈ q.asIdeal :=
          (Ideal.Quotient.eq_zero_iff_mem).1 (by rwa [map_ofNat])
        have hp_mem : (p : 𝓞 k) ∈ q.asIdeal := natCast_mem_primeBelow (P.placeRow s τ)
        obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) 2 :=
          Nat.isCoprime_iff_coprime.2 (hp_fact.out.coprime_iff_not_dvd.2 fun h2 ↦
            hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp_fact.out Nat.prime_two).1 h2))
        have h1_mem : (1 : 𝓞 k) ∈ q.asIdeal := by
          have huv' : (u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 2 = 1 := by exact_mod_cast huv
          rw [← huv']
          exact q.asIdeal.add_mem (q.asIdeal.mul_mem_left _ hp_mem) (q.asIdeal.mul_mem_left _ h2_mem)
        exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1_mem)
      let x : 𝓞 k ⧸ q.asIdeal := mkq (-P.δ)
      have hx_ne : x ≠ 0 := fun hx0 ↦
        hδ_not_mem (by simpa using q.asIdeal.neg_mem ((Ideal.Quotient.eq_zero_iff_mem).1 hx0))
      have hx_pow_m : x ^ m = -1 := by
        have h0 : mkq (1 + (-P.δ) ^ m) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 h_mem_q
        rw [map_add, map_one, map_pow] at h0
        exact eq_neg_of_add_eq_zero_right h0
      have h_odd_pf : Odd (p ^ f) := h_odd_p.pow
      set t : ℕ := e / f
      have he_eq : e = f * t := (Nat.mul_div_cancel' hf_dvd).symm
      have h_decomp : m = (p ^ f - 1) / 2 * (∑ j ∈ Finset.range t, (p ^ f) ^ j) := by
        have h1 : p ^ e - 1 = (p ^ f - 1) * ∑ j ∈ Finset.range t, (p ^ f) ^ j := by
          have h_geom : (∑ j ∈ Finset.range t, ((p ^ f : ℕ) : ℤ) ^ j) * (((p ^ f : ℕ) : ℤ) - 1) =
              ((p ^ f : ℕ) : ℤ) ^ t - 1 := geom_sum_mul _ t
          have hge_pf : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp_fact.out.pos
          have hge_pe : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp_fact.out.pos
          zify [hge_pe, hge_pf]
          rw [he_eq, pow_mul]
          push_cast at h_geom
          linarith
        have h2 : 2 ∣ p ^ f - 1 := by obtain ⟨r, hr⟩ := h_odd_pf; exact ⟨r, by omega⟩
        dsimp only [m]
        rw [h1, Nat.mul_div_right_comm h2]
      have hx_not_sq : ¬IsSquare x := by
        rintro ⟨y, hy⟩
        have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne (by simp [hy, hy0])
        have h_half_mul : 2 * ((p ^ f - 1) / 2) = p ^ f - 1 := by
          obtain ⟨r, hr⟩ := h_odd_pf; omega
        have hx_one : x ^ ((p ^ f - 1) / 2) = 1 := by
          rw [hy, ← sq, ← pow_mul, h_half_mul, ← hcard_Fq]
          have hu : (Units.mk0 y hy_ne) ^ (Fintype.card (𝓞 k ⧸ q.asIdeal) - 1) = 1 := by
            rw [← Fintype.card_units]; exact pow_card_eq_one
          simpa using congrArg Units.val hu
        have h_one : x ^ m = 1 := by rw [h_decomp, pow_mul, hx_one, one_pow]
        have h20 : (2 : 𝓞 k ⧸ q.asIdeal) = 0 := by
          have h1 : (-1 : 𝓞 k ⧸ q.asIdeal) = 1 := hx_pow_m.symm.trans h_one
          linear_combination -h1
        exact h2_ne_zero h20
      have h_no_root : ¬∃ z₀ : 𝓞 k, z₀ ^ 2 - z₀ + P.four_dvd_one_add_δ.choose ∈ q.asIdeal := by
        rintro ⟨z₀, hz₀⟩
        apply hx_not_sq
        refine ⟨2 * mkq z₀ - 1, ?_⟩
        have h4c : (4 : 𝓞 k ⧸ q.asIdeal) * mkq P.four_dvd_one_add_δ.choose = 1 - x := by
          have h1 := congrArg mkq P.four_dvd_one_add_δ.choose_spec
          simp only [map_add, map_one, map_mul, map_ofNat] at h1
          have hx_neg : x = -mkq P.δ := by simp [x]
          rw [hx_neg, sub_neg_eq_add, h1]
        have h0 : mkq z₀ ^ 2 - mkq z₀ + mkq P.four_dvd_one_add_δ.choose = 0 := by
          simpa only [map_add, map_sub, map_pow] using (Ideal.Quotient.eq_zero_iff_mem).2 hz₀
        linear_combination -4 * h0 + h4c
      have hq_neg : P.quadChar q.asIdeal = -1 := by
        rw [P.quadChar_apply_prime, New.quadCharPrime, ite_eq_right hδ_not_mem,
          dite_eq_left P.four_dvd_one_add_δ, ite_eq_right h_no_root]
      have ht_odd : Odd t := by
        by_contra hnot
        have h_even_t : Even t := Nat.not_odd_iff_even.1 hnot
        have h_sum_even : Even (∑ j ∈ Finset.range t, (p ^ f) ^ j) := by
          have h_mod2 : (∑ j ∈ Finset.range t, (p ^ f) ^ j) % 2 = t % 2 := by
            rw [Finset.sum_nat_mod]
            have h1 : ∀ j ∈ Finset.range t, (p ^ f) ^ j % 2 = 1 := fun j _ ↦ by
              rw [Nat.pow_mod, Nat.odd_iff.1 h_odd_pf, one_pow]; norm_num
            rw [Finset.sum_congr rfl h1]; simp
          exact Nat.even_iff.2 (h_mod2.trans (Nat.even_iff.1 h_even_t))
        have hx_euler : x ^ ((p ^ f - 1) / 2) = -1 := by
          have h := pow_half_eq_neg_one_of_not_isSquare hx_ne hx_not_sq (hcard_Fq.symm ▸ h_odd_pf)
          rwa [hcard_Fq] at h
        have h_one : x ^ m = 1 := by
          rw [h_decomp, pow_mul, hx_euler, h_sum_even.neg_one_pow]
        have h20 : (2 : 𝓞 k ⧸ q.asIdeal) = 0 := by
          have h1 : (-1 : 𝓞 k ⧸ q.asIdeal) = 1 := hx_pow_m.symm.trans h_one
          linear_combination -h1
        exact h2_ne_zero h20
      exact ⟨hq_neg, ht_odd⟩
  · rcases h with h0 | ⟨hneg, hodd⟩
    · exact P.isConjugatePartner_of_quadChar_eq_zero h0
    · exact P.isConjugatePartner_of_quadChar_eq_neg_one hneg hf_dvd hodd

/-- At `k = ℚ`, `P.IsConjugatePartner s p e τ` holds if and only if `e ∈ partnerExponents P.d p`
(biconditional strengthening of `isConjugatePartner_rat`). -/
lemma isConjugatePartner_rat_iff {P : Parameters ℚ} {s p : ℕ} [hp_fact : Fact p.Prime]
    [PadicPlace p] {e : ℕ} (τ : P.Φ s) :
    P.IsConjugatePartner s p e τ ↔ e ∈ partnerExponents P.d p := by
  set q : FinPlace ℚ := primeBelow (P.placeRow s τ) (p := p)
  have hp_mem : (p : 𝓞 ℚ) ∈ q.asIdeal := natCast_mem_primeBelow (P.placeRow s τ)
  have hq_eq : q.q = p := (New.splitsCompletely_rat hp_fact.out q hp_mem).1
  have hf1 : q.asIdeal.inertiaDeg ℤ = 1 :=
    Nat.pow_right_injective hp_fact.out.two_le (by simpa [pow_one, hq_eq] using (q.q_eq_pow_inertiaDeg hp_mem).symm)
  have hqc : P.quadChar q.asIdeal = ((chiK P.d p : ℤ) : ℂ) := by
    rw [P.quadChar_rat q, hq_eq]
  rw [P.isConjugatePartner_iff_of_inertiaDeg_dvd (hf_dvd := by rw [hf1]; exact one_dvd e),
    hf1, Nat.div_one, mem_partnerExponents, hqc]
  constructor
  · rintro (h0 | ⟨hm1, hodd⟩)
    · have hchi0 : chiK P.d p = 0 := Int.cast_injective (α := ℂ) (by simpa using h0)
      rcases chiK_cases P.d p with ⟨hpd, -⟩ | ⟨-, h1 | hm1⟩
      · exact .inl hpd
      · rw [h1] at hchi0; norm_num at hchi0
      · rw [hm1] at hchi0; norm_num at hchi0
    · exact .inr ⟨Int.cast_injective (α := ℂ) (by simpa using hm1), hodd⟩
  · rintro (rfl | ⟨hm1, hodd⟩)
    · exact .inl (by simp [chiK, ZMod.natCast_self])
    · exact .inr ⟨by rw [hm1]; simp, hodd⟩

/-- At `k = ℚ`, every exponent `e ∈ partnerExponents P.d p` satisfies the intrinsic Frobenius
conjugate-return predicate `P.IsConjugatePartner s p e τ` for every place `τ : P.Φ s`. -/
lemma isConjugatePartner_rat {P : Parameters ℚ} {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] {e : ℕ} (he : e ∈ partnerExponents P.d p) (τ : P.Φ s) :
    P.IsConjugatePartner s p e τ :=
  (isConjugatePartner_rat_iff τ).2 he

/-- Intrinsic all-`k` Frobenius congruence on `y ∈ P.E s` integral above `p`: whenever
`P.IsConjugatePartner s p e τ` holds, `conj (τ(y)) ^ p ^ e ≡ τ'(y)` modulo `π_p`. -/
lemma norm_conj_pow_sub_partner_le_of_isConjugatePartner {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {e : ℕ} {τ : P.Φ s} (hcp : P.IsConjugatePartner s p e τ) {y : P.E s}
    (hy : IsIntegralAbove p y) :
    ‖ιₚ (conj (Φ τ y)) ^ p ^ e - ιₚ (Φ (P.partner s p e τ) y)‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  obtain ⟨N, α, hN, hα⟩ : ∃ (N : ℕ) (α : 𝓞 (P.E s)), p.Coprime N ∧ N * y = α := hy.exists_mul_eq
  let a : valRingCp p := ⟨ιₚ (conj (Φ τ y)), hy.norm_conj_le_one _⟩
  let b : valRingCp p := ⟨ιₚ (Φ (P.partner s p e τ) y), hy.norm_le_one (ιₚ.comp _)⟩
  have h_int : piPrimeInt P.d ∣ (N * a) ^ p ^ e - N * b := by
    simpa [piPrimeInt_dvd_iff, a, b, ← hα, coe_star_ringOfIntegers, map_star_complex] using
      norm_pow_sub_conj_partner_le_of_isConjugatePartner hcp (star α)
  have h_fermat : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e - N := by
    have h_mod : (p : ℤ) ∣ (N : ℤ) ^ p ^ e - N :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp [ZMod.pow_card_pow])
    have h_dvd : (p : valRingCp p) ∣ (N : valRingCp p) ^ p ^ e - N := by
      simpa only [eq_intCast, Int.cast_sub, Int.cast_pow, Int.cast_natCast] using
        map_dvd (Int.castRingHom (valRingCp p)) h_mod
    exact (piPrimeInt_dvd_natCast P.d).trans h_dvd
  have h_unit : IsUnit ((N : valRingCp p) ^ p ^ e) :=
    (isUnit_integer_iff_norm_eq_one.2 (hN.norm_natCast_eq_one ℂ_[p])).pow _
  have h_mul : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) := by
    have h_split : (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) =
        (N * a) ^ p ^ e - N * b - (N ^ p ^ e - N) * b := by ring
    rw [h_split]
    exact h_int.sub (h_fermat.mul_right b)
  exact (piPrimeInt_dvd_iff (x := a ^ p ^ e - b)).1 (h_unit.dvd_mul_left.1 h_mul)

/-- Intrinsic all-`k` Frobenius power congruence for `linearSeries μ` modulo `π_p`. -/
lemma dvd_pow_sub_sum_partner_of_isConjugatePartner {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {e : ℕ} {n : Type} [Fintype n] (hcp : ∀ τ : P.Φ s, P.IsConjugatePartner s p e τ)
    {y : n → P.E s} (hy : ∀ i : n, IsIntegralAbove p (y i))
    {μ ν : P.Φ s × n → valRingCp p} (hμ : ∀ x : P.Φ s × n, (μ x : ℂ_[p]) = ιₚ (dagger y x))
    (hν : ∀ x : P.Φ s × n, (ν x : ℂ_[p]) = ιₚ (Φ (P.partner s p e x.1) (y x.2))) :
    C (piPrimeInt P.d) ∣ linearSeries μ ^ p ^ e - ∑ x : P.Φ s × n, ν x • X x ^ p ^ e := by
  have h_add : C (piPrimeInt P.d) ∣ linearSeries μ ^ p ^ e - ∑ x, (μ x • X x) ^ p ^ e :=
    dvd_sum_pow_sub_sum (mod_cast map_dvd C (piPrimeInt_dvd_natCast P.d)) _ _ e
  have h_coeff (x : P.Φ s × n) : piPrimeInt P.d ∣ μ x ^ p ^ e - ν x := by
    rw [piPrimeInt_dvd_iff, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, hμ, hν]
    exact norm_conj_pow_sub_partner_le_of_isConjugatePartner (hcp x.1) (hy x.2)
  rw [← sub_add_sub_cancel _ (∑ x, (μ x • X x) ^ p ^ e), ← sum_sub_distrib]
  refine h_add.add (dvd_sum fun x _ ↦ ?_)
  rw [smul_pow, ← sub_smul, smul_eq_C_mul]
  exact (map_dvd C (h_coeff x)).mul_right _

/-- For vectors `u_j` over `E = P.E s` integral above `p`, the linear forms `u_j† z`, whose
coefficient at `z_(τ,c)` is `conj (τ(u_{j,c}))` read in `ℂ_p` through the embedding `ιₚ` of `ℂ`,
have integral coefficients. -/
lemma norm_daggerForms_le_one {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n J : Type} {u : J → n → P.E s}
    (hu : ∀ (j : J) (i : n), IsIntegralAbove p (u j i)) (j : J) (x : P.Φ s × n) :
    ‖(daggerForms u j x : ℂ_[p])‖ ≤ 1 :=
  (hu j x.2).norm_conj_le_one _

/-- Intrinsic all-`k` coupling congruence: `∑ m_j (u_j† z) ^ p ^ e * (u_j† z) ≡ Γ_e` modulo `π_p`. -/
lemma piPrimeInt_dvd_sum_linearSeries_sub_coupling_of_isConjugatePartner {k : Type} [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p]
    {n J : Type} [Fintype n] [Fintype J] {u : J → n → P.E s} {m : J → ℕ} [DecidableEq n]
    {e : ℕ} (hcp : ∀ τ : P.Φ s, P.IsConjugatePartner s p e τ)
    (h_res : IsResolution u m) (hu : ∀ (j : J) (i : n), IsIntegralAbove p (u j i))
    {μ : J → P.Φ s × n → valRingCp p}
    (hμ : ∀ (j : J) (x : P.Φ s × n), (μ j x : ℂ_[p]) = daggerForms u j x) :
    C (piPrimeInt P.d) ∣
      ∑ j : J, m j * (linearSeries (μ j) ^ p ^ e * linearSeries (μ j)) -
        coupling (P.partner s p) e := by
  let ν (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨ιₚ (Φ (P.partner s p e x.1) (u j x.2)), (hu j x.2).norm_le_one (ιₚ.comp _)⟩
  have h_pow (j : J) :
      C (piPrimeInt P.d) ∣ linearSeries (μ j) ^ p ^ e - ∑ x, ν j x • X x ^ p ^ e :=
    dvd_pow_sub_sum_partner_of_isConjugatePartner hcp (hu j) (hμ j) fun _ ↦ rfl
  have h_identity (x : P.Φ s × n) :
      ∑ j, (m j * ν j x) • linearSeries (μ j) = X (P.partner s p e x.1, x.2) :=
    h_res.sum_smul_linearSeries (P.partner s p e x.1, x.2) (fun _ ↦ rfl) hμ
  have h_coupling : coupling (P.partner s p) e =
      ∑ j, (m j : MvPowerSeries (P.Φ s × n) (valRingCp p)) *
        ((∑ x, ν j x • X x ^ p ^ e) * linearSeries (μ j)) := by
    simp only [coupling, ← h_identity, mul_sum, sum_mul, smul_eq_C_mul, map_mul, map_natCast]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun x _ ↦ by ring
  rw [h_coupling, ← sum_sub_distrib]
  refine dvd_sum fun j _ ↦ ?_
  rw [← mul_sub, ← sub_mul]
  exact ((h_pow j).mul_right _).mul_left _

end Parameters

end New

end Partner

/-!
## The normal form of products of theta functions

Each theta factor at `ϖ z` is an integral series times `exp (c_ϖ Ξ(u† z))`. Modulo `π_p` the
`p`-th power is additive, so the exponents add up to a combination of powers of the couplings.
-/

section NormalForm

open MvPowerSeries WithPiTopology

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- Let `π ∣ p`, let `Ξ` be a series in one variable congruent to
`∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with
`λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with
`Γ_e = coupling partner e = ∑ z_(τ,c) ^ p ^ e * z_(partner e τ,c)` summed over `(τ, c)` in `Φ × n`.
If series `L_i` without constant term are such that `∑ m_i L_i ^ p ^ e * L_i` is `Γ_e` modulo `π`
for `e ∈ S`, then the `Ξ(L_i)`, each taken `m_i` times, add up to
`couplingSum S partner l = ∑ λ_{e j} Γ_e ^ p ^ j` modulo `π`. -/
lemma dvd_sum_subst_sub_couplingSum {Φ n J : Type} [Fintype Φ] [Fintype n] [Fintype J]
    {S : Set ℕ} {partner : ℕ → Φ → Φ} {l : ℕ → ℕ → valRingCp p} {π : valRingCp p} (hπ : π ∣ p)
    {Ξ : PowerSeries (valRingCp p)}
    (hΞ : C π ∣ Ξ -
      ∑' x : S × ℕ, l x.1 x.2 • (PowerSeries.X ^ p ^ (x.1 : ℕ) * PowerSeries.X) ^ p ^ x.2)
    {L : J → MvPowerSeries (Φ × n) (valRingCp p)} (hL : ∀ i : J, constantCoeff (L i) = 0)
    {m : J → ℕ} (hΓ : ∀ e ∈ S, C π ∣ ∑ i : J, m i * (L i ^ p ^ e * L i) - coupling partner e) :
    C π ∣ ∑ i : J, m i • Ξ.subst (L i) - couplingSum S partner l := by
  classical
  have h_subst (i : J) : PowerSeries.HasSubst (L i) := .of_constantCoeff_zero (hL i)
  set T : PowerSeries (valRingCp p) :=
    ∑' x : S × ℕ, l x.1 x.2 • (PowerSeries.X ^ p ^ (x.1 : ℕ) * PowerSeries.X) ^ p ^ x.2
  have h_replace (i : J) : C π ∣ Ξ.subst (L i) - T.subst (L i) := by
    obtain ⟨G, hG⟩ : C π ∣ Ξ - T := hΞ
    exact ⟨PowerSeries.subst (L i) G, by rw [← PowerSeries.subst_sub (h_subst i), hG,
      ← smul_eq_C_mul, ← smul_eq_C_mul, PowerSeries.subst_smul (h_subst i)]⟩
  have h_sum (i : J) :
      HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (L i ^ p ^ (x.1 : ℕ) * L i) ^ p ^ x.2)
        (T.subst (L i)) := by
    -- Substitution is continuous, so it maps the sum `T` term by term.
    have h_cont : Continuous (PowerSeries.substAlgHom (R := valRingCp p) (h_subst i)) := by
      rw [PowerSeries.coe_substAlgHom]
      exact continuous_subst_of_constantCoeff_eq_zero fun _ ↦ hL i
    rw [← PowerSeries.coe_substAlgHom (h_subst i)]
    simpa only [Function.comp_def, map_smul, map_pow, map_mul, PowerSeries.substAlgHom_X] using
      (summable_smul_X_pow_mul_X_pow S l).hasSum.map _ h_cont
  -- Term by term: `p ^ j`-th powers are additive modulo `π`.
  have h_tsum_congr : C π ∣ ∑ i, m i * T.subst (L i) - couplingSum S partner l := by
    refine C_dvd_of_hasSum ((hasSum_sum fun i _ ↦ (h_sum i).mul_left _).sub hasSum_couplingSum) ?_
    rintro ⟨⟨e, he⟩, j⟩
    -- A sum with multiplicities is a sum over the pairs `(i, k)` with `k < m i`.
    have h_add : C π ∣
        (∑ i, m i * (L i ^ p ^ e * L i)) ^ p ^ j - ∑ i, m i * (L i ^ p ^ e * L i) ^ p ^ j := by
      simpa [Fintype.sum_sigma] using dvd_sum_pow_sub_sum (mod_cast map_dvd C hπ) .univ
        (fun x : Σ i, Fin (m i) ↦ L x.1 ^ p ^ e * L x.1) j
    have h_diff : C π ∣ ∑ i, m i * (L i ^ p ^ e * L i) ^ p ^ j - coupling partner e ^ p ^ j := by
      simpa only [sub_sub_sub_cancel_left] using
        ((hΓ e he).trans (sub_dvd_pow_sub_pow _ _ (p ^ j))).sub h_add
    -- The common factor `λ_{e j}` comes out of the sum.
    simp only [smul_eq_C_mul, mul_left_comm _ (C (l e j)), ← Finset.mul_sum, ← mul_sub]
    exact h_diff.mul_left _
  have h_sum_replace : C π ∣
      ∑ i, (m i : MvPowerSeries (Φ × n) (valRingCp p)) * (Ξ.subst (L i) - T.subst (L i)) :=
    Finset.dvd_sum fun i _ ↦ (h_replace i).mul_left _
  simpa only [nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] using
    h_sum_replace.add h_tsum_congr

/-- For a series `g` without constant term, `exp (n g) = exp(g) ^ n`. -/
lemma expSubst_nsmul {σ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) (n : ℕ) :
    expSubst (n • g) = expSubst g ^ n := by
  simpa using expSubst_sum (t := Finset.range n) (a := fun _ ↦ g) fun _ ↦ hg

/-- For a linear form `L = ∑ ν_x z_x` with integral coefficients, `g(L)` at `ϖ z` is the series
`g(ϖ t)` at `t = L`. -/
lemma rescale_subst_linearSeries_coe {X : Type} [Fintype X] (ϖ : ℂ_[p]) (g : PowerSeries ℂ_[p])
    (ν : X → valRingCp p) :
    (g.subst (linearSeries fun x : X ↦ (ν x : ℂ_[p]))).rescale (fun _ : X ↦ ϖ) =
      (g.rescale ϖ).subst (seriesToCp (linearSeries ν)) := by
  rw [rescale_subst_linearSeries]
  simp [linearSeries]

/-- The inclusion `seriesToCp` of integral series commutes with substituting a series `L` without
constant term into a series `G` in one variable. -/
lemma seriesToCp_subst {X : Type} {L : MvPowerSeries X (valRingCp p)} (hL : constantCoeff L = 0)
    (G : PowerSeries (valRingCp p)) :
    seriesToCp (G.subst L) = PowerSeries.subst (seriesToCp L) (seriesToCp G) :=
  PowerSeries.map_subst (.of_constantCoeff_zero hL) G

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p] {I X : Type} [Fintype I]
  [Fintype X] {μ : I → X → valRingCp p} {ϖ : ℂ_[p]}

/-- Let `d ≡ 7 mod 8` be prime, `C` a lattice with complex multiplication by the integers of
`ℚ(√-d)` and a point `t` of order two with `a₁² = 12 ℘(t)`, and `y` the Taylor series at `0`, read
in `ℂ_p` by `ιₚ`, of `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`. Let `μ_i` be
integral linear forms and `v(ϖ) ≥ ρ_p = varpiValuation d p`. Then a series `H` in
`C.multiSeriesRing`, the ring of integral series in the `y(μ_i z)`, is integral at `ϖ z`: `H(ϖ z)`
is in the range of `seriesToCp`, the inclusion of series over the integers of `ℂ_p`. -/
lemma rescale_mem_range_of_mem_multiSeriesRing [PrimeSevenModEight d]
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  -- `y(ϖ w) = Y(w)` with `Y` integral, so `G(y(μ z))` at `ϖ z` is `G(Y(μ z))`.
  obtain ⟨G, rfl⟩ := hH
  obtain ⟨Y, hY⟩ : PowerSeries.rescale ϖ (taylorVia ιₚ C.translatedY) ∈ seriesToCp.range :=
    C.rescale_mem_range_seriesToCp hϖ C.isSeriesGenerator_translatedY.generator_mem
  have hY_zero : constantCoeff Y = 0 := by simpa using congrArg constantCoeff hY
  let Z (i : I) : MvPowerSeries X (valRingCp p) := PowerSeries.subst (linearSeries (μ i)) Y
  have hZ (i : I) : seriesToCp (Z i) = rescale (fun _ ↦ ϖ)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))) := by
    rw [rescale_subst_linearSeries_coe, ← hY, seriesToCp_subst (constantCoeff_linearSeries _)]
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) Y hY_zero
  refine ⟨G.subst Z, ?_⟩
  -- Scaling is a substitution, and substitutions compose.
  simp only [map_subst h_subst, hZ, rescale_eq_subst]
  rw [← subst_comp_subst_apply (C.hasSubst_translatedY_subst _) (HasSubst.smul_X _)]
  simp [Function.comp_def]

/-- Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of
order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the
embedding `ιₚ` of `ℂ`. Let `θ(ϖ z) = W exp (κ Ξ)` with integral series `W`, `Ξ` and `Ξ(0) = 0`. Then
`C.thetaProd`, the product `∏ θ(μ_i z) ^ m_i` for integral linear forms `μ_i`, is at `ϖ z` the
integral series `∏ W(μ_i z) ^ m_i` times `exp (κ ∑ m_i Ξ(μ_i z))`. -/
lemma rescale_thetaProd_eq_mul_expSubst {κ : ℂ_[p]} {W Ξ : PowerSeries (valRingCp p)}
    (hΞ : PowerSeries.constantCoeff Ξ = 0)
    (h_theta : (taylorVia ιₚ C.θ).rescale ϖ = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    (m : I → ℕ) :
    (C.thetaProd (fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) m).rescale (fun _ : X ↦ ϖ) =
      seriesToCp (∏ i : I, W.subst (linearSeries (μ i)) ^ m i) *
        expSubst (κ • seriesToCp (∑ i : I, m i • Ξ.subst (linearSeries (μ i)))) := by
  have hL (i : I) : constantCoeff (linearSeries (μ i)) = 0 := constantCoeff_linearSeries _
  have h_zero (i : I) : constantCoeff (κ • seriesToCp (Ξ.subst (linearSeries (μ i)))) = 0 := by
    simp [PowerSeries.constantCoeff_subst_eq_zero (hL i) Ξ hΞ]
  have h_factor (i : I) :
      ((taylorVia ιₚ C.θ).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))).rescale (fun _ ↦ ϖ) =
        seriesToCp (W.subst (linearSeries (μ i))) *
          expSubst (κ • seriesToCp (Ξ.subst (linearSeries (μ i)))) := by
    have h_subst : PowerSeries.HasSubst (seriesToCp (linearSeries (μ i))) :=
      .of_constantCoeff_zero (by simp [hL])
    rw [rescale_subst_linearSeries_coe, h_theta, PowerSeries.subst_mul h_subst,
      seriesToCp_subst (hL i), seriesToCp_subst (hL i), ← PowerSeries.subst_smul h_subst]
    -- It remains that substitution into an exponential is substitution into the exponent.
    exact congrArg _ (subst_expSubst (by simpa using .inr hΞ) h_subst.const)
  rw [thetaProd, map_prod, map_prod, map_sum, Finset.smul_sum, expSubst_sum fun i ↦ ?_,
    ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, h_factor, mul_pow, map_pow, map_nsmul, smul_comm κ, expSubst_nsmul (h_zero i)]
  · rw [map_nsmul, smul_comm κ, map_nsmul, h_zero i, smul_zero]

end CMLattice

namespace Parameters

/-- Special to `k = ℚ` (1-dimensional CM curve `P.cmCurve`): for a prime `p` not split in
`P.F = ℚ(√-d)` (`P.quadChar (primeBelow P.basePlace).asIdeal ≠ 1`), there exist `ϖ` of valuation
`ρ_p` and `λ_{e j}` (units at `j = 0`, odd `e` when `P.quadChar (primeBelow P.basePlace) = -1`)
such that every product `∏ θ(u_j† z) ^ m_j * H` along an integral resolution of the identity has
the normal form `HasNormalForm`. -/
lemma exists_hasNormalForm (P : Parameters ℚ) (s : ℕ) [PadicPlace p]
    (hp : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p),
    ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
    (P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0)) ∧
    ∀ {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m → (∀ (j : J) (i : n), IsIntegralAbove p (u j i)) →
        ∀ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
          HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
            (P.cmCurve.thetaProd (daggerForms u) m * H) := by
  have hq_norm : (primeBelow (P.basePlace (k := ℚ)) (p := p)).q = p :=
    (New.splitsCompletely_rat Fact.out _ (natCast_mem_primeBelow P.basePlace)).1
  have hqc : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = ((chiK P.d p : ℤ) : ℂ) := by
    rw [P.quadChar_rat, hq_norm]
  have hp_chi : chiK P.d p ≠ 1 := fun h1 ↦ hp (by rw [hqc, h1]; simp)
  -- On one curve: `θ(ϖ z) = W exp (c_ϖ Ξ)` with `Ξ ≡ ∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j`.
  obtain ⟨ϖ, Ξ, W, l, hϖ, hΞ_zero, h_theta, hΞ, h_unit⟩ := P.cmCurve.exists_exponent_tsum hp_chi
  refine ⟨ϖ, l, hϖ, fun hm1 ↦ h_unit (Int.cast_injective (α := ℂ) (by simpa [hqc] using hm1)), ?_⟩
  intro n J _ _ _ u m h_res hu H hH
  -- The linear forms `u† z` are integral, so at `ϖ z` the series is an integral series times
  -- the exponential of `c_ϖ ∑ m_j Ξ(u_j† z)`.
  let μ (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨daggerForms u j x, P.norm_daggerForms_le_one s hu j x⟩
  have hL (j : J) : constantCoeff (linearSeries (μ j)) = 0 := constantCoeff_linearSeries _
  obtain ⟨V, hV⟩ : H.rescale (fun _ : P.Φ s × n ↦ ϖ) ∈ seriesToCp.range :=
    P.cmCurve.rescale_mem_range_of_mem_multiSeriesRing (μ := μ) hϖ.le hH
  have h_prod : (P.cmCurve.thetaProd (daggerForms u) m * H).rescale (fun _ ↦ ϖ) =
      seriesToCp ((∏ j, W.subst (linearSeries (μ j)) ^ m j) * V) *
        expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (∑ j, m j • Ξ.subst (linearSeries (μ j)))) := by
    rw [map_mul, map_mul, hV, mul_right_comm,
      ← P.cmCurve.rescale_thetaProd_eq_mul_expSubst hΞ_zero h_theta m]
  have h_congr : C (piPrimeInt P.d) ∣ ∑ j, m j • Ξ.subst (linearSeries (μ j)) -
      couplingSum (partnerExponents P.d p) (P.partner s p) l :=
    dvd_sum_subst_sub_couplingSum (piPrimeInt_dvd_natCast P.d) hΞ hL fun e he ↦
      P.piPrimeInt_dvd_sum_linearSeries_sub_coupling_of_isConjugatePartner s
        (fun τ ↦ isConjugatePartner_rat he τ) h_res hu fun _ _ ↦ rfl
  refine .of_dvd_sub (P.norm_pow_succ_div_mul_piPrimeInt hp hϖ).le ?_ h_congr h_prod
  simp [PowerSeries.constantCoeff_subst_eq_zero (hL _) Ξ hΞ_zero]

end Parameters

end New

end NormalForm

/-!
## Multi-variable theta products for pair patterns and Frobenius-twisted Gram matrices

At a prime ramified in the host CM field (in particular the auxiliary radicand prime `P = Norm(δ)`
in R13 / Contract 5, and `p ∣ d_k` in M5), a place can have several partners in the Frobenius-twisted
Gram matrix `G(x, y) = ∑ m_j μ_j(x) ^ p ^ e * μ_j(y)`. This section provides the multi-variable
theta-product normal form directly for `PairPattern` (`NormalForm.lean`) — supporting `e = 0`,
multiple partners per place, and arbitrary integral coefficients — and derives the partner-function
(`CouplingPattern`) specialization as a corollary via `CouplingPattern.toPair`.
-/

section PairThetaProducts

open MvPowerSeries WithPiTopology Finset

namespace New

variable {p : ℕ} [Fact p.Prime] {R Φ n J : Type} [Fintype R] [Fintype Φ] [Fintype n] [Fintype J]

/-- The part with label `r` of the model exponent on a multi-variable CM abelian variety:
`∑_{e,j} λ_{r e j} (z_r ^ p ^ e * z_{ptn r e}) ^ p ^ j`. -/
noncomputable def varietyLabelSum (ptn : R → ℕ → R) (l : R → ℕ → ℕ → valRingCp p) (r : R) :
    MvPowerSeries R (valRingCp p) :=
  ∑' x : ℕ × ℕ, l r x.1 x.2 • (X r ^ p ^ x.1 * X (ptn r x.1)) ^ p ^ x.2

/-- The model exponent on a multi-variable CM abelian variety:
`∑_r ∑_{e,j} λ_{r e j} (z_r ^ p ^ e * z_{ptn r e}) ^ p ^ j`. -/
noncomputable def varietySum (ptn : R → ℕ → R) (l : R → ℕ → ℕ → valRingCp p) :
    MvPowerSeries R (valRingCp p) :=
  ∑ r : R, varietyLabelSum ptn l r

omit [Fintype R] in
/-- The sum defining `varietyLabelSum ptn l r` converges. -/
lemma hasSum_varietyLabelSum (ptn : R → ℕ → R) (l : R → ℕ → ℕ → valRingCp p) (r : R) :
    HasSum (fun x : ℕ × ℕ ↦ l r x.1 x.2 • (X r ^ p ^ x.1 * X (ptn r x.1)) ^ p ^ x.2)
      (varietyLabelSum ptn l r) := by
  have h_order (e : ℕ) : ((p ^ e + 1 : ℕ) : ℕ∞) ≤
      (X r ^ p ^ e * X (ptn r e) : MvPowerSeries R (valRingCp p)).order := by
    grw [← le_order_mul, ← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X r),
      ← one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _), Nat.cast_succ]
  have h := summable_smul_pow_pow (Fact.out : p.Prime).one_lt h_order Set.univ (l r)
  exact ((((Equiv.Set.univ ℕ).prodCongr (Equiv.refl ℕ)).summable_iff
    (f := fun x : ℕ × ℕ ↦ l r x.1 x.2 •
      (X r ^ p ^ x.1 * X (ptn r x.1) : MvPowerSeries R (valRingCp p)) ^ p ^ x.2)).1 h).hasSum

omit [Fintype Φ] in
/-- Let `π ∣ p`, let `Ξ` be congruent modulo `π` to `varietySum ptn l`, and let `𝔓` be a pair
pattern on `Φ` with labels `R`. If series `Lf i r` without constant term satisfy
`∑ m_i Lf_{i,r} ^ p ^ e * Lf_{i, ptn r e} ≡ 𝔓.coupling r e (mod π)` whenever `l r e j ≠ 0`, then
`∑ m_i • Ξ(Lf i) ≡ 𝔓.couplingSum l (mod π)`. -/
lemma dvd_sum_subst_sub_pairSum {π : valRingCp p} (hπ : π ∣ p) {ptn : R → ℕ → R}
    {l : R → ℕ → ℕ → valRingCp p} {Ξ : MvPowerSeries R (valRingCp p)}
    (hΞ : C π ∣ Ξ - varietySum ptn l)
    {Lf : J → R → MvPowerSeries (Φ × n) (valRingCp p)}
    (hL : ∀ (i : J) (r : R), constantCoeff (Lf i r) = 0) {m : J → ℕ} {𝔓 : PairPattern p R Φ}
    (hΓ : ∀ (r : R) (e j : ℕ), l r e j ≠ 0 →
      C π ∣ ∑ i : J, m i * (Lf i r ^ p ^ e * Lf i (ptn r e)) - 𝔓.coupling r e) :
    C π ∣ ∑ i : J, m i • Ξ.subst (Lf i) - 𝔓.couplingSum l := by
  classical
  have h_subst (i : J) : HasSubst (Lf i) := hasSubst_of_constantCoeff_zero (hL i)
  set T : MvPowerSeries R (valRingCp p) := varietySum ptn l with hT
  have h_replace (i : J) : C π ∣ Ξ.subst (Lf i) - T.subst (Lf i) := by
    obtain ⟨G, hG⟩ : C π ∣ Ξ - T := hΞ
    refine ⟨G.subst (Lf i), ?_⟩
    have h_map := congrArg (substAlgHom (h_subst i)) hG
    rw [map_sub, ← smul_eq_C_mul, coe_substAlgHom, subst_smul (h_subst i)] at h_map
    rw [h_map, smul_eq_C_mul]
  have h_sum (i : J) (r : R) :
      HasSum (fun x : ℕ × ℕ ↦ l r x.1 x.2 • (Lf i r ^ p ^ x.1 * Lf i (ptn r x.1)) ^ p ^ x.2)
        ((varietyLabelSum ptn l r).subst (Lf i)) := by
    simpa only [Function.comp_def, coe_substAlgHom, subst_smul (h_subst i), subst_pow (h_subst i),
      subst_mul (h_subst i), subst_X (h_subst i)] using
      (hasSum_varietyLabelSum ptn l r).map (substAlgHom (h_subst i))
        (by simpa only [coe_substAlgHom] using continuous_subst_of_constantCoeff_eq_zero (hL i))
  have h_T (i : J) : T.subst (Lf i) = ∑ r : R, (varietyLabelSum ptn l r).subst (Lf i) := by
    simp only [hT, varietySum, ← coe_substAlgHom (h_subst i), map_sum]
  have h_tsum_congr : C π ∣ ∑ i, m i * T.subst (Lf i) - 𝔓.couplingSum l := by
    simp only [h_T, PairPattern.couplingSum, mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine dvd_sum fun r _ ↦ ?_
    refine C_dvd_of_hasSum ((hasSum_sum fun i _ ↦ (h_sum i r).mul_left _).sub
      (PairPattern.hasSum_labelSum r)) ?_
    rintro ⟨e, j⟩
    by_cases hl : l r e j = 0
    · simp [hl]
    have h_add : C π ∣ (∑ i, m i * (Lf i r ^ p ^ e * Lf i (ptn r e))) ^ p ^ j -
        ∑ i, m i * (Lf i r ^ p ^ e * Lf i (ptn r e)) ^ p ^ j := by
      simpa [Fintype.sum_sigma] using dvd_sum_pow_sub_sum (mod_cast map_dvd C hπ) .univ
        (fun x : Σ i, Fin (m i) ↦ Lf x.1 r ^ p ^ e * Lf x.1 (ptn r e)) j
    have h_diff : C π ∣ ∑ i, m i * (Lf i r ^ p ^ e * Lf i (ptn r e)) ^ p ^ j -
        𝔓.coupling r e ^ p ^ j := by
      simpa only [sub_sub_sub_cancel_left] using
        ((hΓ r e j hl).trans (sub_dvd_pow_sub_pow _ _ (p ^ j))).sub h_add
    simp only [smul_eq_C_mul, mul_left_comm _ (C (l r e j)), ← Finset.mul_sum, ← mul_sub]
    exact h_diff.mul_left _
  have h_sum_replace : C π ∣
      ∑ i, (m i : MvPowerSeries (Φ × n) (valRingCp p)) * (Ξ.subst (Lf i) - T.subst (Lf i)) :=
    Finset.dvd_sum fun i _ ↦ (h_replace i).mul_left _
  simpa only [nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] using
    h_sum_replace.add h_tsum_congr

section Rows

variable [DecidableEq R]

/-- The component `r` of a linear form with coefficients `μ`: the part `∑ μ_x z_x` over variables
`x = (τ, i)` whose place `τ` lies in row `r`. -/
noncomputable def rowForm {A : Type} [CommSemiring A] (row : Φ → R) (μ : Φ × n → A) (r : R) :
    MvPowerSeries (Φ × n) A :=
  linearSeries fun x : Φ × n ↦ if row x.1 = r then μ x else 0

open Classical in
/-- The pattern of all nonzero pairs of places between row `r` and row `ptn r e`, with coefficient
`U r e (τ, σ)` for each pair (for primes ramified in the host where a place has several partners). -/
noncomputable def PairPattern.ofGram (row : Φ → R) (ptn : R → ℕ → R)
    (U : R → ℕ → Φ × Φ → valRingCp p) : PairPattern p R Φ where
  pairs r e := univ.filter fun x : Φ × Φ ↦ row x.1 = r ∧ row x.2 = ptn r e ∧ U r e x ≠ 0
  coef := U

omit [Fintype R] in
/-- The coupling of `PairPattern.ofGram` written as a sum over all pairs of variables. -/
lemma PairPattern.coupling_ofGram [DecidableEq n] (row : Φ → R) (ptn : R → ℕ → R)
    (U : R → ℕ → Φ × Φ → valRingCp p) (r : R) (e : ℕ) :
    ((PairPattern.ofGram row ptn U).coupling r e : MvPowerSeries (Φ × n) (valRingCp p)) =
      ∑ x : Φ × n, ∑ y : Φ × n,
        (if (row x.1 = r ∧ row y.1 = ptn r e) ∧ x.2 = y.2 then U r e (x.1, y.1) else 0) •
          (X x ^ p ^ e * X y) := by
  classical
  simp only [PairPattern.coupling, PairPattern.ofGram, Finset.sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  by_cases hc : row τ = r ∧ row σ = ptn r e
  · by_cases hU : U r e (τ, σ) = 0 <;> simp [hc, hU]
  · simp [hc]
    intro h1 h2
    exact absurd ⟨h1, h2⟩ hc

omit [Fintype R] in
/-- **Frobenius-twisted Gram matrix congruence.** For any `π ∣ p` and any integral linear forms
`μ_j` (no partner rule, no resolution of the identity), `∑ m_j (μ_j z)_r ^ p ^ e * (μ_j z)_{r'}`
is congruent modulo `π` to `∑ G(x, y) z_x ^ p ^ e * z_y` over `x` in row `r` and `y` in row `r'`,
with `G(x, y) = ∑ m_j μ_j(x) ^ p ^ e * μ_j(y)`. -/
lemma dvd_sum_rowForm_sub_gram {π : valRingCp p} (hπ : π ∣ p) (row : Φ → R) (r r' : R) (e : ℕ)
    (μ : J → Φ × n → valRingCp p) (m : J → ℕ) :
    C π ∣ ∑ j : J, m j * (rowForm row (μ j) r ^ p ^ e * rowForm row (μ j) r') -
      ∑ x : Φ × n, ∑ y : Φ × n,
        (if row x.1 = r ∧ row y.1 = r' then ∑ j : J, m j * (μ j x ^ p ^ e * μ j y) else 0) •
          (X x ^ p ^ e * X y) := by
  classical
  have h_j (j : J) : C π ∣ rowForm row (μ j) r ^ p ^ e * rowForm row (μ j) r' -
      ∑ x : Φ × n, ∑ y : Φ × n,
        (if row x.1 = r ∧ row y.1 = r' then μ j x ^ p ^ e * μ j y else 0) •
          (X x ^ p ^ e * X y) := by
    have h_add : C π ∣ rowForm row (μ j) r ^ p ^ e -
        ∑ x : Φ × n, ((if row x.1 = r then μ j x else 0) • X x) ^ p ^ e :=
      dvd_sum_pow_sub_sum (mod_cast map_dvd C hπ) _ _ e
    have h_eq : (∑ x : Φ × n, ((if row x.1 = r then μ j x else 0) • X x) ^ p ^ e) *
        rowForm row (μ j) r' =
        ∑ x : Φ × n, ∑ y : Φ × n,
          (if row x.1 = r ∧ row y.1 = r' then μ j x ^ p ^ e * μ j y else 0) •
            (X x ^ p ^ e * X y) := by
      simp only [rowForm, linearSeries, Finset.sum_mul_sum, smul_pow, smul_mul_smul_comm]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      by_cases hx : row x.1 = r <;> by_cases hy : row y.1 = r' <;>
        simp [hx, hy, (Fact.out : p.Prime).ne_zero]
    rw [← h_eq, ← sub_mul]
    exact h_add.mul_right _
  have h_term (x y : Φ × n) :
      (if row x.1 = r ∧ row y.1 = r' then ∑ j : J, m j * (μ j x ^ p ^ e * μ j y) else 0) •
          (X x ^ p ^ e * X y : MvPowerSeries (Φ × n) (valRingCp p)) =
        ∑ j : J, (m j : MvPowerSeries (Φ × n) (valRingCp p)) *
          ((if row x.1 = r ∧ row y.1 = r' then μ j x ^ p ^ e * μ j y else 0) •
            (X x ^ p ^ e * X y)) := by
    split_ifs with hc
    · simp only [sum_smul, smul_eq_C_mul, map_mul, map_natCast, mul_assoc]
    · simp
  have h_sum : ∑ x : Φ × n, ∑ y : Φ × n,
      (if row x.1 = r ∧ row y.1 = r' then ∑ j : J, m j * (μ j x ^ p ^ e * μ j y) else 0) •
        (X x ^ p ^ e * X y : MvPowerSeries (Φ × n) (valRingCp p)) =
      ∑ j : J, (m j : MvPowerSeries (Φ × n) (valRingCp p)) * ∑ x : Φ × n, ∑ y : Φ × n,
        (if row x.1 = r ∧ row y.1 = r' then μ j x ^ p ^ e * μ j y else 0) •
          (X x ^ p ^ e * X y) := by
    simp only [h_term, mul_sum]
    exact (sum_congr rfl fun x _ ↦ sum_comm).trans sum_comm
  rw [h_sum, ← sum_sub_distrib]
  refine dvd_sum fun j _ ↦ ?_
  rw [← mul_sub]
  exact (h_j j).mul_left _

/-- **Multi-variable theta-product normal form for a general `PairPattern`.** Supports `e = 0`,
multi-partner ramified primes (`P = Norm(δ)` and `p ∣ d_k`), and arbitrary integral coefficients. -/
theorem hasPairForm_thetaProd {π : valRingCp p} (hπ : π ∣ p) {κc : ℂ_[p]}
    (hκ : ‖κc * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (row : Φ → R) {ϖ₀ : R → ℂ_[p]}
    {θ : MvPowerSeries R ℂ_[p]} {W Ξ : MvPowerSeries R (valRingCp p)}
    (hΞ_zero : constantCoeff Ξ = 0)
    (h_theta : θ.rescale ϖ₀ = seriesToCp W * expSubst (κc • seriesToCp Ξ))
    {ptn : R → ℕ → R} {l : R → ℕ → ℕ → valRingCp p} (hΞ : C π ∣ Ξ - varietySum ptn l)
    {𝔓 : PairPattern p R Φ} {μ : J → Φ × n → valRingCp p} {m : J → ℕ}
    (hΓ : ∀ (r : R) (e j : ℕ), l r e j ≠ 0 →
      C π ∣ ∑ i : J, m i * (rowForm row (μ i) r ^ p ^ e * rowForm row (μ i) (ptn r e)) -
        𝔓.coupling r e)
    {H : MvPowerSeries (Φ × n) ℂ_[p]}
    (hH : H.rescale (fun x : Φ × n ↦ ϖ₀ (row x.1)) ∈ seriesToCp.range) :
    HasPairForm 𝔓 (fun τ : Φ ↦ ϖ₀ (row τ)) κc l
      ((∏ i : J, θ.subst (fun r : R ↦ seriesToCp (rowForm row (μ i) r)) ^ m i) * H) := by
  classical
  let Lf (i : J) (r : R) : MvPowerSeries (Φ × n) (valRingCp p) := rowForm row (μ i) r
  have hL (i : J) (r : R) : constantCoeff (Lf i r) = 0 := constantCoeff_linearSeries _
  have h_subst (i : J) : HasSubst (Lf i) := hasSubst_of_constantCoeff_zero (hL i)
  have h_substC (i : J) : HasSubst fun r : R ↦ seriesToCp (Lf i r) := (h_subst i).map _
  let a : Φ × n → ℂ_[p] := fun x ↦ ϖ₀ (row x.1)
  have h_lin (i : J) (r : R) :
      (seriesToCp (Lf i r)).subst (a • (X : Φ × n → MvPowerSeries (Φ × n) ℂ_[p])) =
        ϖ₀ r • seriesToCp (Lf i r) := by
    have hLc : seriesToCp (Lf i r) =
        ∑ x : Φ × n, ((if row x.1 = r then μ i x else 0 : valRingCp p) : ℂ_[p]) • X x := by
      simp only [Lf, rowForm, linearSeries, map_sum, seriesToCp_smul, MvPowerSeries.map_X]
    rw [hLc, ← coe_substAlgHom (HasSubst.smul_X a), map_sum, Finset.smul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, substAlgHom_X, Pi.smul_apply', smul_smul, smul_smul]
    by_cases hx : row x.1 = r
    · simp [hx, a, mul_comm]
    · simp [hx]
  have h_factor (i : J) :
      (θ.subst fun r : R ↦ seriesToCp (Lf i r)).rescale a =
        seriesToCp (W.subst (Lf i)) * expSubst (κc • seriesToCp (Ξ.subst (Lf i))) := by
    have h_fun : (fun r : R ↦ (seriesToCp (Lf i r)).subst
        (a • (X : Φ × n → MvPowerSeries (Φ × n) ℂ_[p]))) =
        fun r : R ↦ ((ϖ₀ • (X : R → MvPowerSeries R ℂ_[p])) r).subst
          fun r : R ↦ seriesToCp (Lf i r) :=
      funext fun r ↦ by rw [h_lin, Pi.smul_apply', subst_smul (h_substC i), subst_X (h_substC i)]
    rw [rescale_eq_subst, subst_comp_subst_apply (h_substC i) (HasSubst.smul_X a), h_fun,
      ← subst_comp_subst_apply (HasSubst.smul_X ϖ₀) (h_substC i), ← rescale_eq_subst, h_theta,
      subst_mul (h_substC i), subst_expSubst (by simp [hΞ_zero]) (h_substC i),
      subst_smul (h_substC i), map_subst (h_subst i), map_subst (h_subst i)]
  have h_zero (i : J) : constantCoeff (κc • seriesToCp (Ξ.subst (Lf i))) = 0 := by
    simp [constantCoeff_subst_eq_zero (h_subst i) (hL i) hΞ_zero]
  have h_prodθ : (∏ i : J, θ.subst (fun r : R ↦ seriesToCp (Lf i r)) ^ m i).rescale a =
      seriesToCp (∏ i : J, W.subst (Lf i) ^ m i) *
        expSubst (κc • seriesToCp (∑ i : J, m i • Ξ.subst (Lf i))) := by
    rw [map_prod, map_prod, map_sum, Finset.smul_sum, expSubst_sum fun i ↦ ?_,
      ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, h_factor, mul_pow, map_pow, map_nsmul, smul_comm κc, expSubst_nsmul (h_zero i)]
    · rw [map_nsmul, smul_comm κc, map_nsmul, h_zero i, smul_zero]
  obtain ⟨V, hV⟩ := hH
  have h_congr : C π ∣ ∑ i : J, m i • Ξ.subst (Lf i) - 𝔓.couplingSum l :=
    dvd_sum_subst_sub_pairSum hπ hΞ hL hΓ
  refine .of_dvd_sub hκ (W := (∏ i : J, W.subst (Lf i) ^ m i) * V) ?_ h_congr ?_
  · simp [constantCoeff_subst_eq_zero (h_subst _) (hL _) hΞ_zero]
  · rw [map_mul, map_mul, hV, mul_right_comm, ← h_prodθ]

/-- **Multi-variable theta-product normal form from the Frobenius-twisted Gram matrix of a frame.**
For any integral forms `μ_i` whose twisted Gram matrix satisfies
`∑ m_i μ_i(x) ^ p ^ e * μ_i(y) ≡ δ_{x.2, y.2} U r e (x.1, y.1) (mod π)` on rows `r` and
`ptn r e`, `∏ θ(μ_i z) ^ m_i * H` has `HasPairForm` for `PairPattern.ofGram row ptn U`. -/
theorem hasPairForm_thetaProd_gram [DecidableEq n] {π : valRingCp p} (hπ : π ∣ p) {κc : ℂ_[p]}
    (hκ : ‖κc * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (row : Φ → R) {ϖ₀ : R → ℂ_[p]}
    {θ : MvPowerSeries R ℂ_[p]} {W Ξ : MvPowerSeries R (valRingCp p)}
    (hΞ_zero : constantCoeff Ξ = 0)
    (h_theta : θ.rescale ϖ₀ = seriesToCp W * expSubst (κc • seriesToCp Ξ))
    {ptn : R → ℕ → R} {l : R → ℕ → ℕ → valRingCp p} (hΞ : C π ∣ Ξ - varietySum ptn l)
    {μ : J → Φ × n → valRingCp p} {m : J → ℕ} (U : R → ℕ → Φ × Φ → valRingCp p)
    (h_gram : ∀ (r : R) (e j : ℕ), l r e j ≠ 0 → ∀ x y : Φ × n, row x.1 = r → row y.1 = ptn r e →
      π ∣ ∑ i : J, m i * (μ i x ^ p ^ e * μ i y) - if x.2 = y.2 then U r e (x.1, y.1) else 0)
    {H : MvPowerSeries (Φ × n) ℂ_[p]}
    (hH : H.rescale (fun x : Φ × n ↦ ϖ₀ (row x.1)) ∈ seriesToCp.range) :
    HasPairForm (PairPattern.ofGram row ptn U) (fun τ : Φ ↦ ϖ₀ (row τ)) κc l
      ((∏ i : J, θ.subst (fun r : R ↦ seriesToCp (rowForm row (μ i) r)) ^ m i) * H) := by
  classical
  refine hasPairForm_thetaProd hπ hκ row hΞ_zero h_theta hΞ (fun r e j h_ne ↦ ?_) hH
  have h1 := dvd_sum_rowForm_sub_gram hπ row r (ptn r e) e μ m
  have h2 : C π ∣ ∑ x : Φ × n, ∑ y : Φ × n,
      (if row x.1 = r ∧ row y.1 = ptn r e then ∑ i : J, m i * (μ i x ^ p ^ e * μ i y) else 0) •
        (X x ^ p ^ e * X y : MvPowerSeries (Φ × n) (valRingCp p)) -
      (PairPattern.ofGram row ptn U).coupling r e := by
    rw [PairPattern.coupling_ofGram, ← sum_sub_distrib]
    refine dvd_sum fun x _ ↦ ?_
    rw [← sum_sub_distrib]
    refine dvd_sum fun y _ ↦ ?_
    rw [← sub_smul, smul_eq_C_mul]
    refine (map_dvd C ?_).mul_right _
    by_cases hc : row x.1 = r ∧ row y.1 = ptn r e
    · simpa only [hc, and_self, true_and, ite_true] using h_gram r e j h_ne x y hc.1 hc.2
    · simp [hc]
  simpa only [sub_add_sub_cancel] using h1.add h2

end Rows

end New

end PairThetaProducts
