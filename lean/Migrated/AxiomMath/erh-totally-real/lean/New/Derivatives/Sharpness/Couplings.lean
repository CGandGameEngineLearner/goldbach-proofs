import New.Derivatives.Sharpness.LeastValuation

/-!
# Least valuations along couplings

Throughout, `v` is the valuation of `ℂ_[p]` with `‖x‖ = p ^ (-v x)`, a series is integral if its
coefficients lie in the valuation ring `valRingCp p`, and `seriesToCp` views an integral series as a
series over `ℂ_[p]`.

## Main definitions and results

* `New.IsCouplingFamily`: each selected coupling `z_τ ^ p ^ e τ * z_(τ⁺)` has `e τ` odd and has
  strictly the lowest exponent among such couplings of selected places with the same partner.
* `New.powerDegree`, `New.partnerDegree`: the degrees `ν'` and `ν''` of the two parts of a product
  of couplings, with their values at a place and their total degrees.
* `New.pairExponent`, `New.couplingSubst`: the exponent of `z' ^ ν' * z'' ^ ν''`, and the
  substitution `z_0 = δ_0 z' + z''`, `z_c = δ_c z'`.
* `New.IsCouplingFamily.norm_coeff_pairExponent`: the valuation of the coefficient of
  `z' ^ ν' * z'' ^ ν''` in `F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` for `F = W exp (κ Ξ)`, where `κ` is a
  scalar of negative valuation.
* `New.CMLattice.leastValLE_six_of_isCouplingFamily`: at an inert prime `p > 2` the least valuation
  `val₆` on six copies satisfies `val₆(ν) ≤ -|j|` and `v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where
  `ν = ν' + ν''` and `γ_p = gammaPrime d p = 1 / (p - 1) - varpiValuation d p`.

The variable `z'` that is raised to the power `p ^ e` is separated from the variable `z''` that
occurs linearly; the term in which every derivative in `z''` brings down `κ` dominates.

Notions from other files:
* `couplingSum S pr l` is the series `Ξ = ∑ l a b • Γ_a ^ p ^ b` over `a ∈ S` and `b : ℕ`, where
  `Γ_a` is the sum of the couplings `z_τ ^ p ^ a * z_(pr a τ)` over all `τ`.
* `copySubst a` substitutes `z ↦ ∑ a_k z_k` in copies `z_k` of the variables.
* `C : CMLattice d` is a lattice with multiplication by the integers of `ℚ(√-d)` and a chosen point
  `t` of order two; `C.θ` is the twisted translate by `t` of its sigma function, normalized to `1`
  at `0`, and `C.thetaProd μ m = ∏ θ(μ_i z) ^ m i`, read over `ℂ_[p]` through the embedding of `ℂ`
  that `PadicPlace p` fixes.
* `C.LeastValLE μ m n ν r` says `val_n(ν) ≤ r` for the least valuation `val_n(ν)` of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies, where `Θ = C.thetaProd μ m` and the
  `H_c` run through the ring `C.multiSeriesRing μ`.
-/

/-! ## Families of couplings -/

namespace New

section families

variable {Φ : Type}

/-- A noncompeting varying-rate coupling family (`sharpness-all-primes-analysis.md` §4 eq. (4a)):
each selected place `τ ∈ Φ₀` has an allowed positive exit exponent `e τ ∈ S τ`, and for any
`τ, τ₁ ∈ Φ₀` and `e' ∈ S τ₁` with `e' ≤ e τ` and `pr e' τ₁ = pr (e τ) τ`, we have `τ₁ = τ` and
`e' = e τ`. In particular `τ ↦ pr (e τ) τ` is injective on `Φ₀`. -/
structure IsPatternCouplingFamily (S : Φ → Set ℕ) (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ)
    (e : Φ → ℕ) : Prop where
  /-- Each selected exponent lies in the exit set `S τ`. -/
  mem : ∀ τ ∈ Φ₀, e τ ∈ S τ
  /-- For `τ, τ₁ ∈ Φ₀` and `e' ∈ S τ₁` with `e' ≤ e τ`, `pr e' τ₁ = pr (e τ) τ` forces
  `τ₁ = τ` and `e' = e τ`. -/
  eq_of_partner_eq : ∀ τ ∈ Φ₀, ∀ τ₁ ∈ Φ₀, ∀ e' ≤ e τ, e' ∈ S τ₁ →
    pr e' τ₁ = pr (e τ) τ → τ₁ = τ ∧ e' = e τ

lemma IsPatternCouplingFamily.injOn_partner {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ}
    {e : Φ → ℕ} (he : IsPatternCouplingFamily S pr Φ₀ e) :
    Set.InjOn (fun τ : Φ ↦ pr (e τ) τ) Φ₀ := by
  intro τ₁ hτ₁ τ₂ hτ₂ h_eq
  rcases le_total (e τ₁) (e τ₂) with hle | hle
  · exact (he.eq_of_partner_eq τ₂ hτ₂ τ₁ hτ₁ (e τ₁) hle (he.mem τ₁ hτ₁) h_eq).1
  · exact (he.eq_of_partner_eq τ₁ hτ₁ τ₂ hτ₂ (e τ₂) hle (he.mem τ₂ hτ₂) h_eq.symm).1.symm

/-- The couplings `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`, `τ⁺ = pr (e τ) τ`, have `e τ` odd, and each
has strictly the lowest exponent among the couplings `z_τ₁ ^ p ^ e' * z_(τ⁺)` with `τ₁ ∈ Φ₀`,
`e'` odd and `pr e' τ₁ = τ⁺`. Here `pr e τ` is the partner of the place `τ` for the exponent `e`. -/
structure IsCouplingFamily (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ) (e : Φ → ℕ) : Prop where
  /-- The exponents are odd. -/
  odd : ∀ τ ∈ Φ₀, Odd (e τ)
  /-- For `τ, τ₁ ∈ Φ₀` and odd `e' ≤ e τ`, the equation `pr e' τ₁ = τ⁺` holds only for `τ₁ = τ`,
  `e' = e τ`. -/
  eq_of_partner_eq : ∀ τ ∈ Φ₀, ∀ τ₁ ∈ Φ₀, ∀ e' ≤ e τ, Odd e' →
    pr e' τ₁ = pr (e τ) τ → τ₁ = τ ∧ e' = e τ

/-- The degree `ν'` of the monomial `∏ z_τ ^ (p ^ e τ * j τ)` over `τ ∈ Φ₀`. -/
noncomputable def powerDegree (p : ℕ) (Φ₀ : Finset Φ) (e j : Φ → ℕ) : Φ × Unit →₀ ℕ :=
  ∑ τ ∈ Φ₀, .single (τ, ()) (p ^ e τ * j τ)

/-- The degree `ν''` of the monomial `∏ z_(τ⁺) ^ j τ` over `τ ∈ Φ₀`, where `τ⁺ = pr (e τ) τ`. -/
noncomputable def partnerDegree (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ) (e j : Φ → ℕ) :
    Φ × Unit →₀ ℕ :=
  ∑ τ ∈ Φ₀, .single (pr (e τ) τ, ()) (j τ)

lemma powerDegree_apply_of_mem {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} {τ : Φ} (hτ : τ ∈ Φ₀) :
    powerDegree p Φ₀ e j (τ, ()) = p ^ e τ * j τ := by
  classical simp [powerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, hτ]

lemma powerDegree_apply_of_notMem {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} {τ : Φ} (hτ : τ ∉ Φ₀) :
    powerDegree p Φ₀ e j (τ, ()) = 0 := by
  classical simp [powerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, hτ]

lemma partnerDegree_apply {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} [DecidableEq Φ] (t : Φ) :
    partnerDegree pr Φ₀ e j (t, ()) = ∑ τ ∈ Φ₀ with pr (e τ) τ = t, j τ := by
  simp [partnerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_filter]

lemma degree_powerDegree {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (powerDegree p Φ₀ e j).degree = ∑ τ ∈ Φ₀, p ^ e τ * j τ := by
  simp only [powerDegree, map_sum, Finsupp.degree_single]

lemma degree_partnerDegree {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (partnerDegree pr Φ₀ e j).degree = ∑ τ ∈ Φ₀, j τ := by
  simp only [partnerDegree, map_sum, Finsupp.degree_single]

end families

end New

/-! ## The coefficient of a product of couplings in a product of copies -/

open MvPowerSeries Finset Nat

namespace New

section steps
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X Y : Type}

/-- For integral series `W`, `Ξ` with `W` a unit and `Ξ(0) = 0`, and for any scalar `κ ∈ ℂ_[p]`, the
logarithmic derivative of `W exp (κ Ξ)` in the variable `x` is `κ ∂Ξ + B` with `B = ∂W / W`
integral. Here `expSubst a` is the series `exp a` and `seriesToCp` views an integral series as a
series over `ℂ_[p]`. -/
lemma exists_pderiv_mul_expSubst {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W)
    (hΞ : Ξ.constantCoeff = 0) (κ : ℂ_[p]) (x : X) : ∃ B : MvPowerSeries X (valRingCp p),
    pderiv x (seriesToCp W * expSubst (κ • seriesToCp Ξ)) =
      (κ • seriesToCp (pderiv x Ξ) + seriesToCp B) *
        (seriesToCp W * expSubst (κ • seriesToCp Ξ)) := by
  obtain ⟨B, hB⟩ : W ∣ pderiv x W := hW.dvd
  -- the chain rule for the exponential series
  have h_exp : pderiv x (expSubst (κ • seriesToCp Ξ)) =
      expSubst (κ • seriesToCp Ξ) * κ • seriesToCp (pderiv x Ξ) := by
    simp [hΞ, PowerSeries.subst, pderiv_subst, hasSubst_of_constantCoeff_zero, ← map_pderiv,
      ← PowerSeries.derivative.eq_def, PowerSeries.derivative_exp, smul_eq_C_mul]
  refine ⟨B, ?_⟩
  rw [Derivation.leibniz, h_exp, ← map_pderiv, hB, map_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`, and let `∂` be the derivative in the variable `y`.
If `∂G = (κ A + B) G` with `A`, `B` integral, then for integral `g` we have `∂(g G) = κ g' G` with
`g'` integral and congruent to `g A` modulo the maximal ideal. -/
lemma exists_pderiv_mul_eq_smul {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]}
    {A B : MvPowerSeries Y (valRingCp p)} {y : Y}
    (hG : pderiv y G = (κ • seriesToCp A + seriesToCp B) * G)
    (g : MvPowerSeries Y (valRingCp p)) : ∃ g' : MvPowerSeries Y (valRingCp p),
    pderiv y (seriesToCp g * G) = κ • (seriesToCp g' * G) ∧
      g'.map (residue (valRingCp p)) =
        g.map (residue (valRingCp p)) * A.map (residue (valRingCp p)) := by
  -- `g' = g A + κ⁻¹ (∂g + g B)`, and `κ⁻¹` lies in the maximal ideal
  let κInv : valRingCp p := ⟨κ⁻¹, (norm_inv κ).trans_le (inv_le_one_of_one_le₀ hκ.le)⟩
  have h_residue : residue (valRingCp p) κInv = 0 := by
    simp [residue_eq_zero_iff, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one, κInv, hκ.ne']
  have h_cancel : C κ * seriesToCp (C κInv) = (1 : MvPowerSeries Y ℂ_[p]) := by
    simp [κInv, ← map_mul, norm_pos_iff.1 (one_pos.trans hκ)]
  refine ⟨g * A + C κInv * (pderiv y g + g * B), ?_, by simp [h_residue]⟩
  simp only [Derivation.leibniz, hG, smul_eq_mul, smul_eq_C_mul, map_add, map_mul, map_pderiv]
  linear_combination
    -(pderiv y (seriesToCp g) + seriesToCp g * seriesToCp B) * G * h_cancel

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`. If `∂_(t i) G = (κ A_i + B_i) G` with `A_i`, `B_i`
integral, then `(∏_(i ∈ T) ∂_(t i)) G = κ ^ #T g G` with `g` integral and congruent to `∏ A_i`
modulo the maximal ideal. The identity is stated after applying each differential operator `f(∂)`
and evaluating at `0`: `jet ℂ_[p] f G` is `f(∂) G (0)`. -/
lemma exists_jet_mul_prod_X {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]} {ι : Type}
    {t : ι → Y} {A : ι → MvPowerSeries Y (valRingCp p)}
    (hG : ∀ i : ι, ∃ B : MvPowerSeries Y (valRingCp p),
      pderiv (t i) G = (κ • seriesToCp (A i) + seriesToCp B) * G)
    (T : Finset ι) :
    ∃ g : MvPowerSeries Y (valRingCp p),
      g.map (residue (valRingCp p)) = ∏ i ∈ T, (A i).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial Y ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by
  induction T using cons_induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons i T hi ih =>
    obtain ⟨g, hg_res, hg_jet⟩ := ih
    obtain ⟨B, hB⟩ := hG i
    obtain ⟨g', hg'_deriv, hg'_res⟩ := exists_pderiv_mul_eq_smul hκ hB g
    refine ⟨g', by rw [hg'_res, hg_res, prod_cons, mul_comm], fun f ↦ ?_⟩
    rw [prod_cons, ← mul_assoc, hg_jet, jet_mul_X, hg'_deriv, map_smul, card_cons, pow_succ,
      smul_eq_mul, mul_assoc]

/-- The exponent of the monomial `z' ^ ν' * z'' ^ ν''` in two copies of the variables. -/
noncomputable def pairExponent (ν' ν'' : X →₀ ℕ) : X × Fin 2 →₀ ℕ :=
  ν'.mapDomain (fun x : X ↦ (x, 0)) + ν''.mapDomain fun x : X ↦ (x, 1)

/-- Identifying the two copies of the variables sends `z' ^ ν' * z'' ^ ν''` to `z ^ (ν' + ν'')`. -/
lemma mapDomain_fst_pairExponent (ν' ν'' : X →₀ ℕ) :
    (pairExponent ν' ν'').mapDomain Prod.fst = ν' + ν'' := by
  simp [pairExponent, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]

/-- The product of the factorials of the entries of `pairExponent ν' ν''`, the exponent of
`z' ^ ν' * z'' ^ ν''`, is `(∏_x (ν' x)!) * (∏_x (ν'' x)!)`, computed in `ℂ_[p]`. -/
lemma prod_factorial_pairExponent [Fintype X] (ν' ν'' : X →₀ ℕ) :
    ((pairExponent ν' ν'').prod fun (_ : X × Fin 2) (n : ℕ) ↦ (n ! : ℂ_[p])) =
      (∏ x : X, ((ν' x)! : ℂ_[p])) * ∏ x : X, ((ν'' x)! : ℂ_[p]) := by
  have h_apply (ν : X →₀ ℕ) (k k' : Fin 2) (x : X) :
      ν.mapDomain (fun y : X ↦ (y, k)) (x, k') = if k = k' then ν x else 0 := by
    rcases eq_or_ne k k' with rfl | hk
    · simp [ Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective k)]
    · simp [Finsupp.mapDomain_of_notMem_range, hk]
  simp [Finsupp.prod_fintype, Fintype.prod_prod_type, pairExponent, h_apply, prod_mul_distrib]

end steps

section couplings
open IsLocalRing WithPiTopology

variable {p : ℕ} [Fact p.Prime] {Φ : Type} [Fintype Φ]

omit [Fintype Φ] in
open Classical in
/-- For `e ≠ 0`, only the linear factor of `(ofSourceExits S pr).coupling τ e` survives
differentiation modulo `p`. -/
lemma dvd_pderiv_ofSourceExits_coupling_sub {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {e : ℕ}
    (he : e ≠ 0) (τ : Φ) (y : Φ × Unit) :
    C (p : valRingCp p) ∣
      pderiv y ((CouplingPattern.ofSourceExits S pr).coupling (c := Unit) τ e) -
        if e ∈ S τ ∧ (pr e τ, ()) = y then X (τ, ()) ^ p ^ e else 0 := by
  by_cases hS : e ∈ S τ
  · have h_cpl : ((CouplingPattern.ofSourceExits S pr).coupling (c := Unit) τ e :
        MvPowerSeries (Φ × Unit) (valRingCp p)) = X (τ, ()) ^ p ^ e * X (pr e τ, ()) := by
      simp [CouplingPattern.coupling, CouplingPattern.ofSourceExits, hS]
    have h_lin : X (τ, ()) ^ p ^ e * pderiv y (X (pr e τ, ())) =
        if (pr e τ, ()) = y then X (R := valRingCp p) (τ, ()) ^ p ^ e else 0 := by
      simp [pderiv_X, Pi.single_apply]
    rw [h_cpl, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_lin, if_pos_and_eq_if hS]
    · rw [add_sub_cancel_left]
      exact (dvd_pderiv_pow_pow (X (τ, ())) he y).mul_left _
  · simp [CouplingPattern.coupling, CouplingPattern.ofSourceExits, hS]
where
  if_pos_and_eq_if {P Q : Prop} [Decidable P] [Decidable Q] (hP : P) {α : Type} (a b : α) :
      (if P ∧ Q then a else b) = if Q then a else b := by simp [hP]

omit [Fintype Φ] in
private lemma summable_pderiv_ofSourceExits_term {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ}
    (l : Φ → ℕ → ℕ → valRingCp p) (τ : Φ) (y : Φ × Unit) :
    open Classical in
    Summable fun e : ℕ ↦
      if e ∈ S τ ∧ (pr e τ, ()) = y then
        l τ e 0 • (X (τ, ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ e
      else 0 := by
  classical
  have hp : p.Prime := Fact.out
  refine summable_of_finite_order_le fun n ↦ (Set.finite_Iic n).subset fun e he ↦ ?_
  change (if e ∈ S τ ∧ (pr e τ, ()) = y then l τ e 0 • (X (τ, ()) : MvPowerSeries (Φ × Unit)
    (valRingCp p)) ^ p ^ e else 0).order ≤ n at he
  by_cases h : e ∈ S τ ∧ (pr e τ, ()) = y
  · rw [ite_eq_left h] at he
    have h1 : (1 : ℕ∞) ≤ (X (R := valRingCp p) (τ, ())).order :=
      one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _)
    have h_ord : ((p ^ e : ℕ) : ℕ∞) ≤
        (l τ e 0 • (X (τ, ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ e).order :=
      calc ((p ^ e : ℕ) : ℕ∞) = p ^ e • (1 : ℕ∞) := by simp
        _ ≤ p ^ e • (X (R := valRingCp p) (τ, ())).order := nsmul_le_nsmul_right h1 _
        _ ≤ ((X (R := valRingCp p) (τ, ())) ^ p ^ e).order := le_order_pow _
        _ ≤ _ := le_order_smul
    exact (Nat.lt_pow_self hp.one_lt).le.trans (Nat.cast_le.1 (h_ord.trans he))
  · rw [ite_eq_right h] at he
    simp at he

omit [Fintype Φ] in
open Classical in
/-- For `0 ∉ S τ`, modulo `p` the derivative of `(ofSourceExits S pr).labelSum l τ` keeps only
the `j = 0` linear-factor terms `l τ e 0 • X (τ, ()) ^ p ^ e`. -/
lemma dvd_pderiv_ofSourceExits_labelSum_sub {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ}
    {l : Φ → ℕ → ℕ → valRingCp p} {τ : Φ} (hS : 0 ∉ S τ) (y : Φ × Unit) :
    C (p : valRingCp p) ∣
      pderiv y ((CouplingPattern.ofSourceExits S pr).labelSum (c := Unit) l τ) -
        ∑' e : ℕ, if e ∈ S τ ∧ (pr e τ, ()) = y then l τ e 0 • X (τ, ()) ^ p ^ e else 0 := by
  have h_summ := summable_pderiv_ofSourceExits_term (S := S) (pr := pr) l τ y
  have h_deriv : HasSum (fun x : ℕ × ℕ ↦
      pderiv y (l τ x.1 x.2 •
        ((CouplingPattern.ofSourceExits S pr).coupling (c := Unit) τ x.1) ^ p ^ x.2))
      (pderiv y ((CouplingPattern.ofSourceExits S pr).labelSum (c := Unit) l τ)) :=
    (CouplingPattern.hasSum_labelSum τ).map (pderiv y).toLinearMap (continuous_pderiv y)
  have h_main : HasSum (fun x : ℕ × ℕ ↦
      if x.2 = 0 then
        if x.1 ∈ S τ ∧ (pr x.1 τ, ()) = y then
          l τ x.1 0 • (X (τ, ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ x.1
        else 0
      else (0 : MvPowerSeries (Φ × Unit) (valRingCp p)))
      (∑' e : ℕ, if e ∈ S τ ∧ (pr e τ, ()) = y then l τ e 0 • X (τ, ()) ^ p ^ e else 0) := by
    refine ((Prod.mk_left_injective 0).hasSum_iff fun x hx ↦ ite_eq_right fun hj : x.2 = 0 ↦
      hx ⟨x.1, Prod.ext rfl hj.symm⟩).1 ?_
    simpa [Function.comp_def] using h_summ.hasSum
  refine C_dvd_of_hasSum (h_deriv.sub h_main) ?_
  rintro ⟨e, _ | j⟩
  · by_cases he0 : e = 0
    · subst he0
      simp [CouplingPattern.coupling, CouplingPattern.ofSourceExits, hS]
    · simpa [← smul_sub, smul_eq_C_mul, mul_sub, mul_ite] using
        (dvd_pderiv_ofSourceExits_coupling_sub (S := S) (pr := pr) he0 τ y).mul_left (C (l τ e 0))
  · rw [ite_eq_right j.succ_ne_zero, sub_zero, Derivation.map_smul, smul_eq_C_mul]
    exact (dvd_pderiv_pow_pow _ j.succ_ne_zero y).mul_left _

open Classical in
/-- Modulo the maximal ideal, the coefficients of `∂((ofSourceExits S pr).couplingSum l) / ∂z_y`
are those of `∑_τ ∑_{e ∈ S τ, (pr e τ, ()) = y} l τ e 0 • X (τ, ()) ^ p ^ e`. -/
lemma residue_coeff_pderiv_ofSourceExits_couplingSum_eq {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ}
    {l : Φ → ℕ → ℕ → valRingCp p} (hS : ∀ τ : Φ, 0 ∉ S τ) (y : Φ × Unit)
    (d : Φ × Unit →₀ ℕ) :
    residue (valRingCp p)
        (coeff d (pderiv y ((CouplingPattern.ofSourceExits S pr).couplingSum (c := Unit) l))) =
      residue (valRingCp p) (∑ τ : Φ, ∑' e : ℕ,
        if e ∈ S τ ∧ (pr e τ, ()) = y then
          l τ e 0 * coeff d ((X (τ, ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ e)
        else 0) := by
  have h_sum (τ : Φ) :
      (∑' e : ℕ, if e ∈ S τ ∧ (pr e τ, ()) = y then
          l τ e 0 * coeff d ((X (τ, ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ e)
        else 0) =
      coeff d (∑' e : ℕ,
        if e ∈ S τ ∧ (pr e τ, ()) = y then l τ e 0 • X (τ, ()) ^ p ^ e else 0) := by
    have := (hasSum_iff_hasSum_coeff.1
      (summable_pderiv_ofSourceExits_term (S := S) (pr := pr) l τ y).hasSum d).tsum_eq
    simpa [apply_ite (coeff d), coeff_smul] using this
  have h_dvd : C (p : valRingCp p) ∣
      pderiv y ((CouplingPattern.ofSourceExits S pr).couplingSum (c := Unit) l) -
        ∑ τ : Φ, ∑' e : ℕ,
          if e ∈ S τ ∧ (pr e τ, ()) = y then l τ e 0 • X (τ, ()) ^ p ^ e else 0 := by
    rw [CouplingPattern.couplingSum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun τ _ ↦ dvd_pderiv_ofSourceExits_labelSum_sub (hS τ) y
  obtain ⟨a, ha⟩ : (p : valRingCp p) ∣
      coeff d (pderiv y ((CouplingPattern.ofSourceExits S pr).couplingSum (c := Unit) l)) -
        ∑ τ : Φ, ∑' e : ℕ, if e ∈ S τ ∧ (pr e τ, ()) = y then
          l τ e 0 * coeff d ((X (τ, ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ e)
        else 0 := by
    have h_c := C_dvd_iff_forall_dvd_coeff.1 h_dvd d
    rw [map_sub, map_sum] at h_c
    simpa only [h_sum] using h_c
  rw [sub_eq_iff_eq_add'] at ha
  simp only [ha, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]

open Classical in
/-- Modulo the maximal ideal, the coefficient of `z_τ ^ p ^ e` in
`∂((ofSourceExits S pr).couplingSum l) / ∂z_(pr e τ)` is `l τ e 0`. -/
lemma residue_coeff_pderiv_ofSourceExits_couplingSum {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ}
    {l : Φ → ℕ → ℕ → valRingCp p} (hS : ∀ τ : Φ, 0 ∉ S τ) {τ : Φ} {e : ℕ} (he : e ∈ S τ) :
    residue (valRingCp p) (coeff (.single (τ, ()) (p ^ e))
        (pderiv (pr e τ, ()) ((CouplingPattern.ofSourceExits S pr).couplingSum (c := Unit) l))) =
      residue (valRingCp p) (l τ e 0) := by
  have hp : p.Prime := Fact.out
  rw [residue_coeff_pderiv_ofSourceExits_couplingSum_eq hS]
  congr 1
  rw [Finset.sum_eq_single τ]
  · rw [tsum_eq_single e]
    · simp [he, coeff_X_pow]
    · intro e' he'
      split_ifs with h
      · have h_ne : Finsupp.single (τ, ()) (p ^ e) ≠ Finsupp.single (τ, ()) (p ^ e') := by
          intro h_eq
          have h_pow : p ^ e = p ^ e' := by
            simpa using congrArg (fun f : Φ × Unit →₀ ℕ ↦ f (τ, ())) h_eq
          exact he' (Nat.pow_right_injective hp.two_le h_pow).symm
        simp [coeff_X_pow, h_ne]
      · rfl
  · intro τ' _ hτ'
    have h_zero (e' : ℕ) :
        (if e' ∈ S τ' ∧ (pr e' τ', ()) = (pr e τ, ()) then
          l τ' e' 0 * coeff (.single (τ, ()) (p ^ e))
            ((X (τ', ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ e')
        else 0) = 0 := by
      split_ifs with h
      · have h_ne : Finsupp.single (τ, ()) (p ^ e) ≠ Finsupp.single (τ', ()) (p ^ e') := by
          intro h_eq
          have h0 := congrArg (fun f : Φ × Unit →₀ ℕ ↦ f (τ, ())) h_eq
          simp [hτ'.symm, hp.ne_zero] at h0
        simp [coeff_X_pow, h_ne]
      · rfl
    simp only [h_zero, tsum_zero]
  · simp

open Classical in
/-- Modulo the maximal ideal, every nonzero monomial of
`∂((ofSourceExits S pr).couplingSum l) / ∂z_y` is `z_τ ^ p ^ e` with `e ∈ S τ` and
`(pr e τ, ()) = y`. -/
lemma exists_eq_single_of_residue_coeff_pderiv_ofSourceExits_ne_zero {S : Φ → Set ℕ}
    {pr : ℕ → Φ → Φ} {l : Φ → ℕ → ℕ → valRingCp p} (hS : ∀ τ : Φ, 0 ∉ S τ) {y : Φ × Unit}
    {d : Φ × Unit →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv y
      ((CouplingPattern.ofSourceExits S pr).couplingSum (c := Unit) l))) ≠ 0) :
    ∃ τ : Φ, ∃ e ∈ S τ, (pr e τ, ()) = y ∧ d = .single (τ, ()) (p ^ e) := by
  by_contra h_none
  have h_zero (τ : Φ) (e : ℕ) :
      (if e ∈ S τ ∧ (pr e τ, ()) = y then
        l τ e 0 * coeff d ((X (τ, ()) : MvPowerSeries (Φ × Unit) (valRingCp p)) ^ p ^ e)
      else 0) = 0 := by
    split_ifs with h
    · have hd : d ≠ .single (τ, ()) (p ^ e) := fun hd_eq ↦ h_none ⟨τ, e, h.1, h.2, hd_eq⟩
      simp [coeff_X_pow, hd]
    · rfl
  rw [residue_coeff_pderiv_ofSourceExits_couplingSum_eq hS] at h_ne
  simp [h_zero] at h_ne

open Classical in
/-- For a noncompeting pattern coupling family (`sharpness-all-primes-analysis.md` §4 eq. (4a)),
putting `z_τ₁ = 0` for `τ₁ ∉ Φ₀` and reducing modulo the maximal ideal makes
`∂((ofSourceExits S pr).couplingSum l) / ∂z_(pr (e τ) τ)` agree with
`l τ (e τ) 0 • z_τ ^ p ^ e τ` in all total degrees up to `p ^ e τ`. -/
lemma IsPatternCouplingFamily.isLowestTerm_pderiv_ofSourceExits_couplingSum {S : Φ → Set ℕ}
    {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ} {l : Φ → ℕ → ℕ → valRingCp p}
    (hS : ∀ τ : Φ, 0 ∉ S τ) (he : IsPatternCouplingFamily S pr Φ₀ e) {τ : Φ} (hτ : τ ∈ Φ₀) :
    IsLowestTerm 1 (rescale (fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0)
        ((pderiv (pr (e τ) τ, ())
          ((CouplingPattern.ofSourceExits S pr).couplingSum (c := Unit) l)).map
          (residue (valRingCp p))))
      (.single (τ, ()) (p ^ e τ)) (residue (valRingCp p) (l τ (e τ) 0)) := by
  have hp : 1 < p := Fact.out (p := p.Prime).one_lt
  intro d hd
  rw [coeff_rescale, coeff_map]
  by_cases hd_eq : d = .single (τ, ()) (p ^ e τ)
  · simp [hd_eq, residue_coeff_pderiv_ofSourceExits_couplingSum hS (he.mem τ hτ), hτ]
  rw [coeff_monomial_ne hd_eq]
  by_contra h_ne
  obtain ⟨τ₁, a, ha, h_pair, rfl⟩ :=
    exists_eq_single_of_residue_coeff_pderiv_ofSourceExits_ne_zero hS (right_ne_zero_of_mul h_ne)
  have h_le : a ≤ e τ := by simpa [Finsupp.weight_single, pow_le_pow_iff_right₀ hp] using hd
  have hτ₁ : τ₁ ∈ Φ₀ := by_contra fun h ↦ by simp [h, (one_pos.trans hp).ne'] at h_ne
  obtain ⟨rfl, rfl⟩ := he.eq_of_partner_eq τ hτ τ₁ hτ₁ a h_le ha (congrArg Prod.fst h_pair)
  exact hd_eq rfl

open Classical in
/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`. Let `τ ∈ Φ₀` for a coupling
family (`e τ₁` is odd on `Φ₀`, and no other pair of an odd `a ≤ e τ` and `τ₁ ∈ Φ₀` has
`pr a τ₁ = τ⁺ = pr (e τ) τ`). Put `z_τ₁ = 0` for `τ₁ ∉ Φ₀` and reduce modulo the maximal ideal. Then
`Ξ_τ = ∂Ξ / ∂z_(τ⁺)` agrees with `l (e τ) 0 • z_τ ^ p ^ e τ` in all total degrees up to
`p ^ e τ`. -/
lemma IsCouplingFamily.isLowestTerm_pderiv_couplingSum {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ}
    {e : Φ → ℕ} {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e) {τ : Φ} (hτ : τ ∈ Φ₀) :
    IsLowestTerm 1 (rescale (fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0)
        ((pderiv (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
          (residue (valRingCp p))))
      (.single (τ, ()) (p ^ e τ)) (residue (valRingCp p) (l (e τ) 0)) := by
  have hp : 1 < p := Fact.out (p := p.Prime).one_lt
  have h_zero : 0 ∉ {a : ℕ | Odd a} := by simp
  intro d hd
  rw [coeff_rescale, coeff_map]
  by_cases hd_eq : d = .single (τ, ()) (p ^ e τ)
  · simp [hd_eq, residue_coeff_pderiv_couplingSum h_zero (he.odd τ hτ) (τ, ()), hτ]
  -- Any other term is `z_τ₁ ^ p ^ a` with `a ≤ e τ` and the same partner, so `τ₁ ∉ Φ₀`.
  rw [coeff_monomial_ne hd_eq]
  by_contra h_ne
  obtain ⟨a, ha_odd, ⟨τ₁, ⟨⟩⟩, h_pair, rfl⟩ : ∃ a : ℕ, Odd a ∧ ∃ x : Φ × Unit,
      (pr a x.1, x.2) = (pr (e τ) τ, ()) ∧ d = .single x (p ^ a) :=
    exists_eq_single_of_residue_coeff_pderiv_ne_zero h_zero (right_ne_zero_of_mul h_ne)
  have h_le : a ≤ e τ := by simpa [Finsupp.weight_single, pow_le_pow_iff_right₀ hp] using hd
  have hτ₁ : τ₁ ∈ Φ₀ := by_contra fun h ↦ by simp [h, (one_pos.trans hp).ne'] at h_ne
  obtain ⟨rfl, rfl⟩ : τ₁ = τ ∧ a = e τ :=
    he.eq_of_partner_eq τ hτ τ₁ hτ₁ a h_le ha_odd (congrArg Prod.fst h_pair)
  exact hd_eq rfl

/-- A series with constant term `1` has lowest term `1 = 1 z ^ 0` for the total degree:
`IsLowestTerm w f m c` says that, in `w`-weight at most that of `m`, the coefficients of `f` are
those of `c z ^ m`, here with all weights `1`, `m = 0` and `c = 1`. -/
lemma isLowestTerm_zero_one {X R : Type} [CommRing R] {f : MvPowerSeries X R}
    (hf : f.constantCoeff = 1) : IsLowestTerm 1 f 0 1 := by
  intro d hd
  obtain rfl : d = 0 := by
    simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def, ← Finsupp.degree_eq_zero_iff] using hd
  simp [hf]

omit [Fintype Φ] in
open Classical in
/-- Generic lowest-term unit extraction for any integral series `Ξ` whose reduced derivatives
`∂Ξ / ∂z_(pr (e τ) τ)` restricted to `Φ₀` have unit leading terms `lead τ • z_τ ^ p ^ e τ`. -/
lemma norm_coeff_powerDegree_of_pderiv {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {Ξ : MvPowerSeries (Φ × Unit) (valRingCp p)} {lead : Φ → valRingCp p}
    (h_low : ∀ τ ∈ Φ₀,
      IsLowestTerm 1 (rescale (fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0)
        ((pderiv (pr (e τ) τ, ()) Ξ).map (residue (valRingCp p))))
        (.single (τ, ()) (p ^ e τ)) (residue (valRingCp p) (lead τ)))
    (h_unit : ∀ τ ∈ Φ₀, IsUnit (lead τ)) {j : Φ → ℕ}
    {g U : MvPowerSeries (Φ × Unit) (valRingCp p)}
    (hg : g.map (residue (valRingCp p)) = ∏ τ ∈ Φ₀,
      (pderiv (pr (e τ) τ, ()) Ξ).map (residue (valRingCp p)) ^ j τ)
    (hU : U.constantCoeff = 1) :
    ‖coeff (powerDegree p Φ₀ e j) (seriesToCp (g * U))‖ = 1 := by
  classical
  let Z := rescale (R := ResidueField (valRingCp p)) fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0
  let c₀ : ResidueField (valRingCp p) := ∏ τ ∈ Φ₀, residue (valRingCp p) (lead τ) ^ j τ
  have hc₀ : c₀ ≠ 0 := prod_ne_zero_iff.2 fun τ hτ ↦
    pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).2 (h_unit τ hτ))
  have hg_low :
      IsLowestTerm 1 (Z (g.map (residue (valRingCp p)))) (powerDegree p Φ₀ e j) c₀ := by
    rw [hg, map_prod]
    refine IsLowestTerm.prod fun τ hτ ↦ ?_
    simpa [Z, mul_comm] using (h_low τ hτ).pow (j τ)
  have h_coeff :
      coeff (powerDegree p Φ₀ e j) (Z ((g * U).map (residue (valRingCp p)))) = c₀ := by
    have hU_low : IsLowestTerm 1 (Z (U.map (residue (valRingCp p)))) 0 1 :=
      isLowestTerm_zero_one (by simp [← coeff_zero_eq_constantCoeff_apply, Z, hU])
    rw [map_mul, map_mul, hg_low.mul hU_low _ (by simp), add_zero, mul_one, coeff_monomial_same]
  rw [coeff_rescale, coeff_map] at h_coeff
  rw [coeff_map, Subring.coe_subtype, ← isUnit_integer_iff_norm_eq_one]
  exact (residue_ne_zero_iff_isUnit _).1 (right_ne_zero_of_mul (h_coeff.trans_ne hc₀))

/-- The coefficients of the substitution `z_0 = δ_0 z' + z''`, `z_c = δ_c z'` for `c ≠ 0`, in two
copies `z'`, `z''` of the variables. -/
noncomputable def couplingSubst {R : Type} [CommRing R] {n : ℕ} (δ : Fin (n + 1) → R)
    (c : Fin (n + 1)) : Fin 2 → R :=
  ![δ c, if c = 0 then 1 else 0]

/-- The coefficients of `couplingSubst δ` are integral if the `δ_c` are. -/
lemma norm_couplingSubst_le_one {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]}
    (hδ : ∀ c : Fin (n + 1), ‖δ c‖ ≤ 1) (c : Fin (n + 1)) (k : Fin 2) :
    ‖couplingSubst δ c k‖ ≤ 1 := by
  fin_cases k <;> simp [couplingSubst, hδ, apply_ite (‖·‖), ite_le_one]

/-- Let `δ 0 = 1` and let `G = ∏_c copySubst (couplingSubst δ c) F`, that is,
`G(z', z'') = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` in two copies `z'`, `z''` of the variables. Only the
first factor involves `z''`, so if `∂_x F = L F`, then the derivative of `G` in `z''_x` is
`L(z' + z'') G`. -/
lemma pderiv_prod_copySubst_couplingSubst {X R : Type} [Fintype X] [CommRing R] {n : ℕ}
    {δ : Fin (n + 1) → R} (hδ : δ 0 = 1) {F L : MvPowerSeries X R} {x : X}
    (hF : pderiv x F = L * F) :
    pderiv (x, 1) (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) =
      copySubst 1 L * ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F := by
  have h_first : couplingSubst δ 0 = 1 := by
    simp [funext_iff, Fin.forall_fin_two, couplingSubst, hδ]
  have h_rest : pderiv (x, 1) (∏ c : Fin n, copySubst (couplingSubst δ c.succ) F) = 0 :=
    prod_induction _ (pderiv (x, 1) · = 0)
      (fun G G' hG hG' ↦ by simp [Derivation.leibniz, hG, hG']) (by simp)
      fun c _ ↦ by simp [pderiv_copySubst, couplingSubst]
  have h_deriv : pderiv (x, (1 : Fin 2)) (copySubst 1 F) = copySubst 1 L * copySubst 1 F := by
    simp [pderiv_copySubst, hF]
  rw [Fin.prod_univ_succ, Derivation.leibniz, h_rest, h_first, h_deriv, smul_zero, zero_add,
    smul_eq_mul, mul_comm, mul_assoc]

/-- Per-variable scaling by `ϖ : X → R` in each factor of `∏ F(∑ A c k z_k)` multiplies the
coefficient of `z ^ γ` by `∏ x, ϖ x ^ (γ.mapDomain Prod.fst x)`. -/
lemma coeff_prod_copySubst_rescale_pi {X K I R : Type} [Fintype X] [Fintype K] [Fintype I]
    [CommRing R] (A : I → K → R) (F : MvPowerSeries X R) (ϖ : X → R) (γ : X × K →₀ ℕ) :
    coeff γ (∏ c : I, copySubst (A c) (F.rescale ϖ)) =
      (∏ x : X, ϖ x ^ γ.mapDomain Prod.fst x) * coeff γ (∏ c : I, copySubst (A c) F) := by
  simp only [← rescale_copySubst_pi, ← map_prod, coeff_rescale]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [mapDomain_fst_apply, prod_pow_eq_pow_sum]

/-- Scaling the variables by `ϖ` in each factor of `∏ F(∑ A c k z_k)` (product over `c`) multiplies
the coefficient of `z ^ γ` by `ϖ ^ γ.degree`, the total degree of `γ`. -/
lemma coeff_prod_copySubst_rescale {X K I R : Type} [Fintype X] [Fintype K] [Fintype I]
    [CommRing R] (A : I → K → R) (F : MvPowerSeries X R) (ϖ : R) (γ : X × K →₀ ℕ) :
    coeff γ (∏ c : I, copySubst (A c) (F.rescale fun _ : X ↦ ϖ)) =
      ϖ ^ γ.degree * coeff γ (∏ c : I, copySubst (A c) F) := by
  rw [coeff_prod_copySubst_rescale_pi, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum,
    Finsupp.degree_mapDomain]

omit [Fintype Φ] in
/-- The monomial `z' ^ ν'` times the product, over `τ ∈ Φ₀`, of `j τ` copies of `z''_(τ⁺)`, where
`τ⁺ = pr (e τ) τ`, is `z' ^ ν' * z'' ^ ν''` with `ν'' = partnerDegree pr Φ₀ e j`. -/
lemma monomial_mul_prod_X_partner {R : Type} [CommRing R] (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ)
    (e j : Φ → ℕ) (ν' : Φ × Unit →₀ ℕ) :
    MvPolynomial.monomial (ν'.mapDomain fun x : Φ × Unit ↦ (x, 0)) (1 : R) *
        ∏ i ∈ Φ₀.sigma fun τ : Φ ↦ range (j τ), .X ((pr (e i.1) i.1, ()), (1 : Fin 2)) =
      .monomial (pairExponent ν' (partnerDegree pr Φ₀ e j)) 1 := by
  simp [pairExponent, partnerDegree, prod_sigma, MvPolynomial.X_pow_eq_monomial,
    Finsupp.mapDomain_finsetSum, ← MvPolynomial.monomial_sum_one]

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`, let `F = W exp (κ Ξ)` with `W`, `Ξ` integral, `W` a
unit and `Ξ(0) = 0`, let `δ 0 = 1` and let `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` in two copies `z'`,
`z''` of the variables. Differentiating `G` in the variables `z''_(t i)`, `i ∈ T`, gives
`κ ^ #T g G` with `g` integral and `g(z', 0) ≡ ∏ ∂_(t i) Ξ` modulo the maximal ideal. -/
lemma exists_jet_prod_copySubst_couplingSubst {X ι : Type} [Fintype X] {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W) (hΞ : Ξ.constantCoeff = 0)
    {F : MvPowerSeries X ℂ_[p]} (hF : F = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1) {G : MvPowerSeries (X × Fin 2) ℂ_[p]}
    (hG : G = ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) (t : ι → X) (T : Finset ι) :
    ∃ g : MvPowerSeries (X × Fin 2) (valRingCp p),
      (killCompl (Function.Embedding.sectL X 0) g).map (residue (valRingCp p)) =
        ∏ i ∈ T, (pderiv (t i) Ξ).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial (X × Fin 2) ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i, 1)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by
  have h_log (i : ι) : ∃ B : MvPowerSeries (X × Fin 2) (valRingCp p), pderiv (t i, 1) G =
      (κ • seriesToCp (copySubst 1 (pderiv (t i) Ξ)) + seriesToCp B) * G := by
    obtain ⟨B, hB⟩ := exists_pderiv_mul_expSubst hW hΞ κ (t i)
    rw [← hF] at hB
    refine ⟨copySubst 1 B, ?_⟩
    simp [hG, pderiv_prod_copySubst_couplingSubst hδ hB, map_copySubst, Pi.one_def]
  obtain ⟨g, hg_res, hg_jet⟩ := exists_jet_mul_prod_X hκ h_log T
  exact ⟨g, by simp [← killCompl_map, hg_res, map_copySubst, killCompl_copySubst, ← Pi.one_def],
    hg_jet⟩

open Classical in
/-- Generic normalized coefficient norm for `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` where
`F = W exp (κ Ξ)` has integral unit `W`, `Ξ(0) = 0`, `1 < ‖κ‖`, `∏_c F(δ_c z) = U` with `U(0) = 1`,
and the reduced derivatives `∂Ξ / ∂z_(pr (e τ) τ)` restricted to `Φ₀` have unit leading terms
`lead τ • z_τ ^ p ^ e τ` (`sharpness-all-primes-analysis.md` §4 eq. (4c)). -/
lemma norm_coeff_pairExponent_of_pderiv {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {Ξ : MvPowerSeries (Φ × Unit) (valRingCp p)} (hΞ : Ξ.constantCoeff = 0)
    {lead : Φ → valRingCp p}
    (h_low : ∀ τ ∈ Φ₀,
      IsLowestTerm 1 (rescale (fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0)
        ((pderiv (pr (e τ) τ, ()) Ξ).map (residue (valRingCp p))))
        (.single (τ, ()) (p ^ e τ)) (residue (valRingCp p) (lead τ)))
    (h_lead : ∀ τ ∈ Φ₀, IsUnit (lead τ)) {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hF : F = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1)
    (h_prod : ∏ c : Fin (n + 1), F.rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U) (j : Φ → ℕ) :
    ‖∏ x : Φ × Unit, ((partnerDegree pr Φ₀ e j x)! : ℂ_[p])‖ *
        ‖coeff (pairExponent (powerDegree p Φ₀ e j) (partnerDegree pr Φ₀ e j))
          (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖ =
      ‖κ‖ ^ ∑ τ ∈ Φ₀, j τ := by
  classical
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set G : MvPowerSeries ((Φ × Unit) × Fin 2) ℂ_[p] :=
    ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F with hG
  set ν'₀ : (Φ × Unit) × Fin 2 →₀ ℕ := ν'.mapDomain fun x : Φ × Unit ↦ (x, 0) with hν'₀
  obtain ⟨g, hg_res, hg_jet⟩ := exists_jet_prod_copySubst_couplingSubst hκ hW
    hΞ hF hδ hG (fun i : Σ _ : Φ, ℕ ↦ (pr (e i.1) i.1, ()))
    (Φ₀.sigma fun τ : Φ ↦ range (j τ))
  have h_jet : jet ℂ_[p] (.monomial (pairExponent ν' ν'') 1) G =
      κ ^ (∑ τ ∈ Φ₀, j τ) * jet ℂ_[p] (.monomial ν'₀ 1) (seriesToCp g * G) := by
    simp only [← monomial_mul_prod_X_partner pr Φ₀ e j ν', hg_jet, card_sigma, card_range, ν'',
      hν'₀]
  let ι : Φ × Unit ↪ (Φ × Unit) × Fin 2 := Function.Embedding.sectL (Φ × Unit) 0
  have hG_zero : killCompl ι G = seriesToCp U := by
    simp [G, ι, killCompl_copySubst, couplingSubst, ← h_prod]
  have hg_zero : (killCompl ι g).map (residue (valRingCp p)) = ∏ τ ∈ Φ₀,
      (pderiv (pr (e τ) τ, ()) Ξ).map (residue (valRingCp p)) ^ j τ := by
    simp only [ι, hg_res, prod_sigma, prod_const, card_range]
  have h_unit : ‖coeff ν'₀ (seriesToCp g * G)‖ = 1 := by
    rw [show ν'₀ = ν'.embDomain ι from (Finsupp.embDomain_eq_mapDomain ι ν').symm,
      ← coeff_killCompl, map_mul, hG_zero, killCompl_map, ← map_mul,
      norm_coeff_powerDegree_of_pderiv h_low h_lead hg_zero hU]
  have h_fact : (ν'₀.prod fun (_ : (Φ × Unit) × Fin 2) (n : ℕ) ↦ (n ! : ℂ_[p])) =
      ∏ x : Φ × Unit, ((ν' x)! : ℂ_[p]) := by
    simp [hν'₀, Finsupp.prod_mapDomain_index_inj (Prod.mk_left_injective _), Finsupp.prod_fintype]
  rw [jet_monomial, jet_monomial, prod_factorial_pairExponent, h_fact] at h_jet
  have h_div : (∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])) * coeff (pairExponent ν' ν'') G =
      κ ^ (∑ τ ∈ Φ₀, j τ) * coeff ν'₀ (seriesToCp g * G) :=
    mul_left_cancel₀ (prod_ne_zero_iff.2 fun x _ ↦ cast_ne_zero.2 (factorial_ne_zero (ν' x)))
      (by linear_combination h_jet)
  rw [← norm_mul, h_div, norm_mul, h_unit, mul_one, norm_pow]

/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a` and `Φ₀` a coupling family.
Then the coefficient of `z' ^ ν' * z'' ^ ν''` in `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` has
valuation `|j| v(κ) - v(ν''!)`. -/
lemma IsCouplingFamily.norm_coeff_pairExponent {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e)
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0)) {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hF : F = seriesToCp W * expSubst (κ • seriesToCp (couplingSum {a : ℕ | Odd a} pr l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1)
    (h_prod : ∏ c : Fin (n + 1), F.rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U) (j : Φ → ℕ) :
    ‖∏ x : Φ × Unit, ((partnerDegree pr Φ₀ e j x)! : ℂ_[p])‖ *
        ‖coeff (pairExponent (powerDegree p Φ₀ e j) (partnerDegree pr Φ₀ e j))
          (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖ =
      ‖κ‖ ^ ∑ τ ∈ Φ₀, j τ :=
  norm_coeff_pairExponent_of_pderiv constantCoeff_couplingSum
    (fun _ hτ ↦ he.isLowestTerm_pderiv_couplingSum hτ) (fun τ hτ ↦ hl (e τ) (he.odd τ hτ))
    hκ hW hU hF hδ h_prod j

/-- **Varying-rate normalized pattern coupling extraction** (`sharpness-all-primes-analysis.md` §4
eq. (4c)): for a noncompeting pattern coupling family `(Φ₀, e)` in `ofSourceExits S pr` (`0 ∉ S τ`),
unit primitive coefficients `l τ (e τ) 0`, `1 < ‖κ‖`, integral unit `W`, and `n + 1` copies
(`n = 2` gives 3 copies at odd primes) with `∏_c F(δ_c z) = U` (`U(0) = 1`), the coefficient of
`z' ^ ν' * z'' ^ ν''` in `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` satisfies
`‖ν''!‖ * ‖[z' ^ ν' z'' ^ ν''] G‖ = ‖κ‖ ^ ∑ j τ`. -/
lemma IsPatternCouplingFamily.norm_coeff_pairExponent {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ}
    {Φ₀ : Finset Φ} {e : Φ → ℕ} {l : Φ → ℕ → ℕ → valRingCp p} (hS : ∀ τ : Φ, 0 ∉ S τ)
    (he : IsPatternCouplingFamily S pr Φ₀ e) (hl : ∀ τ ∈ Φ₀, IsUnit (l τ (e τ) 0)) {κ : ℂ_[p]}
    (hκ : 1 < ‖κ‖) {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W)
    (hU : U.constantCoeff = 1) {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hF : F = seriesToCp W *
      expSubst (κ • seriesToCp ((CouplingPattern.ofSourceExits S pr).couplingSum l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1)
    (h_prod : ∏ c : Fin (n + 1), F.rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U) (j : Φ → ℕ) :
    ‖∏ x : Φ × Unit, ((partnerDegree pr Φ₀ e j x)! : ℂ_[p])‖ *
        ‖coeff (pairExponent (powerDegree p Φ₀ e j) (partnerDegree pr Φ₀ e j))
          (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖ =
      ‖κ‖ ^ ∑ τ ∈ Φ₀, j τ :=
  norm_coeff_pairExponent_of_pderiv CouplingPattern.constantCoeff_couplingSum
    (fun _ hτ ↦ he.isLowestTerm_pderiv_ofSourceExits_couplingSum hS hτ) hl hκ hW hU hF hδ h_prod j

/-- **Varying-rate unscaled pattern coupling theorem** (`sharpness-all-primes-analysis.md` §4
eqs. (4) & (4c)): let `F : MvPowerSeries (Φ × Unit) ℂ_[p]` have the varying-rate pattern normal
form `F(ϖ_τ z_τ) = W exp (κ Ξ)` for `ofSourceExits S pr` (`0 ∉ S τ`), with integral unit `W`,
per-place scales `‖ϖ τ‖ = p ^ (-ρ τ)`, `1 < ‖κ‖`, unit primitive coefficients `l τ (e τ) 0` on a
noncompeting coupling family `(Φ₀, e)`, and `n + 1` integral scales `δ` (`δ 0 = 1`) such that
`∏_c F(δ_c ϖ_τ z_τ) = U` is integral with `U(0) = 1`. Then there exists an `(n + 1)`-copy
multidegree allocation `α : Fin (n + 1) → Φ × Unit →₀ ℕ` with `∑ c, α c = ν' + ν''` satisfying the
exact unscaled norm bound (undoes `ϖ_τ` place-by-place without any common-rate assumption). -/
lemma IsPatternCouplingFamily.exists_norm_coeff_of_hasPatternForm_raw {S : Φ → Set ℕ}
    {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ} {ϖ : Φ → ℂ_[p]} {ρ : Φ → ℝ} {κ : ℂ_[p]}
    {l : Φ → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hS : ∀ τ : Φ, 0 ∉ S τ) (he : IsPatternCouplingFamily S pr Φ₀ e)
    (hl : ∀ τ ∈ Φ₀, IsUnit (l τ (e τ) 0)) (hκ : 1 < ‖κ‖)
    (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = (p : ℝ) ^ (-ρ τ))
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    (hF : F.rescale (fun x : Φ × Unit ↦ ϖ x.1) = seriesToCp W *
      expSubst (κ • seriesToCp ((CouplingPattern.ofSourceExits S pr).couplingSum l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ0 : δ 0 = 1) (hδ : ∀ c : Fin (n + 1), ‖δ c‖ ≤ 1)
    (h_prod : ∏ c : Fin (n + 1),
      (F.rescale fun x : Φ × Unit ↦ ϖ x.1).rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U)
    (j : Φ → ℕ) :
    ∃ α : Fin (n + 1) → Φ × Unit →₀ ℕ,
      ∑ c : Fin (n + 1), α c = powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j ∧
      ‖κ‖ ^ (∑ τ ∈ Φ₀, j τ) *
        (∏ τ : Φ, (p : ℝ) ^ (ρ τ * ((powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j) (τ, ()) : ℝ))) *
        (p : ℝ) ^ (∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) ≤
        ∏ c : Fin (n + 1), ‖coeff (α c) F‖ := by
  classical
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set γ : (Φ × Unit) × Fin 2 →₀ ℕ := pairExponent ν' ν''
  have hp_pos : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  have h_scaled := he.norm_coeff_pairExponent hS hl hκ hW hU hF hδ0 h_prod j
  change ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ *
      ‖coeff γ (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) (F.rescale fun x ↦ ϖ x.1))‖ =
    ‖κ‖ ^ ∑ τ ∈ Φ₀, j τ at h_scaled
  rw [coeff_prod_copySubst_rescale_pi (ϖ := fun x : Φ × Unit ↦ ϖ x.1), norm_mul] at h_scaled
  have h_map : γ.mapDomain Prod.fst = ν' + ν'' := mapDomain_fst_pairExponent ν' ν''
  have h_scale_norm :
      ‖∏ x : Φ × Unit, ϖ x.1 ^ γ.mapDomain Prod.fst x‖ =
        ∏ τ : Φ, (p : ℝ) ^ (-ρ τ * ((ν' + ν'') (τ, ()) : ℝ)) := by
    rw [norm_prod, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    simp only [Fintype.prod_unique, PUnit.default_eq_unit, h_map, norm_pow, hϖ,
      ← Real.rpow_mul_natCast hp_pos.le]
  have h_fact_norm :
      ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ =
        (p : ℝ) ^ (-(∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ))) := by
    simp [norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero, Real.rpow_neg hp_pos.le,
      ← cast_sum, prod_pow_eq_pow_sum]
  rw [h_scale_norm, h_fact_norm] at h_scaled
  have h_coeff_eq :
      ‖coeff γ (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖ =
        ‖κ‖ ^ (∑ τ ∈ Φ₀, j τ) *
          (∏ τ : Φ, (p : ℝ) ^ (ρ τ * ((ν' + ν'') (τ, ()) : ℝ))) *
          (p : ℝ) ^ (∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) := by
    have h_pos1 : (0 : ℝ) < (p : ℝ) ^ (-(∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ))) :=
      Real.rpow_pos_of_pos hp_pos _
    have h_pos2 : (0 : ℝ) < ∏ τ : Φ, (p : ℝ) ^ (-ρ τ * ((ν' + ν'') (τ, ()) : ℝ)) :=
      Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos hp_pos _
    have h_inv1 :
        ((p : ℝ) ^ (-(∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ))))⁻¹ =
          (p : ℝ) ^ (∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) := by
      rw [Real.rpow_neg hp_pos.le, inv_inv]
    have h_inv2 :
        (∏ τ : Φ, (p : ℝ) ^ (-ρ τ * ((ν' + ν'') (τ, ()) : ℝ)))⁻¹ =
          ∏ τ : Φ, (p : ℝ) ^ (ρ τ * ((ν' + ν'') (τ, ()) : ℝ)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [← Real.rpow_neg hp_pos.le, neg_mul, neg_neg]
    calc ‖coeff γ (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖
        = ‖κ‖ ^ (∑ τ ∈ Φ₀, j τ) *
            ((p : ℝ) ^ (-(∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ))))⁻¹ *
            (∏ τ : Φ, (p : ℝ) ^ (-ρ τ * ((ν' + ν'') (τ, ()) : ℝ)))⁻¹ := by
          have := h_scaled
          field_simp [h_pos1.ne', h_pos2.ne'] at this ⊢
          linarith
      _ = _ := by rw [h_inv1, h_inv2]; ring
  -- Extract one `(n + 1)`-copy allocation via ultrametricity and `norm_coeff_copySubst_le`.
  have h_pos_rhs : (0 : ℝ) <
      ‖κ‖ ^ (∑ τ ∈ Φ₀, j τ) *
        (∏ τ : Φ, (p : ℝ) ^ (ρ τ * ((ν' + ν'') (τ, ()) : ℝ))) *
        (p : ℝ) ^ (∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) := by
    refine mul_pos (mul_pos (pow_pos (zero_lt_one.trans hκ) _)
      (Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos hp_pos _)) (Real.rpow_pos_of_pos hp_pos _)
  let term (β : Fin (n + 1) → (Φ × Unit) × Fin 2 →₀ ℕ) : ℂ_[p] :=
    ∏ c : Fin (n + 1), coeff (β c) (copySubst (couplingSubst δ c) F)
  have h_sum_ge :
      ‖κ‖ ^ (∑ τ ∈ Φ₀, j τ) *
        (∏ τ : Φ, (p : ℝ) ^ (ρ τ * ((ν' + ν'') (τ, ()) : ℝ))) *
        (p : ℝ) ^ (∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) ≤
        ‖∑ β ∈ finsuppAntidiag univ γ, term β‖ := by
    rw [← coeff_prod, h_coeff_eq]
  obtain h_empty | h_nonempty := (finsuppAntidiag (univ : Finset (Fin (n + 1))) γ).eq_empty_or_nonempty
  · rw [h_empty, sum_empty, norm_zero] at h_sum_ge
    exact absurd h_sum_ge h_pos_rhs.not_ge
  obtain ⟨β, hβ, h_max⟩ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h_nonempty fun b ↦ term b
  refine ⟨fun c ↦ (β c).mapDomain Prod.fst, ?_, (h_sum_ge.trans h_max).trans ?_⟩
  · obtain ⟨h_sum_β, -⟩ := mem_finsuppAntidiag.1 hβ
    rw [← Finsupp.mapDomain_finsetSum, h_sum_β, h_map]
  · simp only [term, norm_prod]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦
      norm_coeff_copySubst_le (norm_couplingSubst_le_one hδ c) F (β c)

/-- **Varying-rate pattern coupling bound (eq. (4) of `sharpness-all-primes-analysis.md` §4):**
at any odd prime `p > 2` with `‖κ‖ = p ^ (1 - 1 / (p - 1))`, for an `(n + 1)`-copy scalar
cancellation `∏_c F(δ_c ϖ_τ z_τ) = U` (`n = 2` for 3 copies), some `(n + 1)`-copy allocation
`α` summing to `ν = ν' + ν''` satisfies
`v(ν'! ν''!) + ∑_c v([z ^ α c] F) ≤ ∑_τ (1 / (p - 1) - ρ τ) * ν_τ - ∑_{τ ∈ Φ₀} j τ`. -/
theorem IsPatternCouplingFamily.exists_norm_coeff_of_hasPatternForm {S : Φ → Set ℕ}
    {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ} {ϖ : Φ → ℂ_[p]} {ρ : Φ → ℝ} {κ : ℂ_[p]}
    {l : Φ → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hp : 2 < p) (hS : ∀ τ : Φ, 0 ∉ S τ) (he : IsPatternCouplingFamily S pr Φ₀ e)
    (hl : ∀ τ ∈ Φ₀, IsUnit (l τ (e τ) 0))
    (hκ_norm : ‖κ‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = (p : ℝ) ^ (-ρ τ))
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    (hF : F.rescale (fun x : Φ × Unit ↦ ϖ x.1) = seriesToCp W *
      expSubst (κ • seriesToCp ((CouplingPattern.ofSourceExits S pr).couplingSum l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ0 : δ 0 = 1) (hδ : ∀ c : Fin (n + 1), ‖δ c‖ ≤ 1)
    (h_prod : ∏ c : Fin (n + 1),
      (F.rescale fun x : Φ × Unit ↦ ϖ x.1).rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U)
    (j : Φ → ℕ) :
    ∃ α : Fin (n + 1) → Φ × Unit →₀ ℕ,
      ∑ c : Fin (n + 1), α c = powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j ∧
      (p : ℝ) ^ (-(∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) *
            ((powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j) (τ, ()) : ℝ) -
          ∑ τ ∈ Φ₀, (j τ : ℝ) -
          ∑ x : Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
          ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ))) ≤
        ∏ c : Fin (n + 1), ‖coeff (α c) F‖ := by
  have hp_two : (2 : ℝ) < p := mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hκ : 1 < ‖κ‖ := by
    rw [hκ_norm]
    refine Real.one_lt_rpow (by linarith) (sub_pos.2 ?_)
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨α, hα, h_raw⟩ :=
    he.exists_norm_coeff_of_hasPatternForm_raw hS hl hκ hϖ hW hU hF hδ0 hδ h_prod j
  refine ⟨α, hα, le_trans ?_ h_raw⟩
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  have h_sum_deg :
      ∑ τ : Φ, ((ν' + ν'') (τ, ()) : ℝ) = (ν'.degree : ℝ) + ∑ τ ∈ Φ₀, (j τ : ℝ) := by
    have h1 : (∑ τ : Φ, ((ν' + ν'') (τ, ()) : ℝ)) = ((ν' + ν'').degree : ℝ) := by
      rw [Finsupp.degree_eq_sum, cast_sum, Fintype.sum_prod_type]
      simp
    rw [h1, map_add, cast_add, degree_partnerDegree, cast_sum]
  have h_legendre :
      ∑ x : Φ × Unit, (padicValNat p (ν' x)! : ℝ) ≤ (ν'.degree : ℝ) / ((p : ℝ) - 1) := by
    rw [Finsupp.degree_eq_sum, cast_sum, Finset.sum_div]
    exact sum_le_sum fun x _ ↦ padicValNat_factorial_le_div (ν' x)
  rw [hκ_norm, ← Real.rpow_mul_natCast hp_pos.le, ← Real.rpow_sum_of_pos hp_pos,
    ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h_split :
      ∑ τ : Φ, (1 / ((p : ℝ) - 1) - ρ τ) * ((ν' + ν'') (τ, ()) : ℝ) =
        ((ν'.degree : ℝ) + ∑ τ ∈ Φ₀, (j τ : ℝ)) / ((p : ℝ) - 1) -
          ∑ τ : Φ, ρ τ * ((ν' + ν'') (τ, ()) : ℝ) := by
    simp only [sub_mul, Finset.sum_sub_distrib, one_div_mul_eq_div, ← Finset.sum_div, h_sum_deg]
  rw [h_split, add_div, cast_sum]
  ring_nf at h_legendre ⊢
  linarith

/-- **Exact first-exit cancellation (eq. (5) of `sharpness-all-primes-analysis.md` §4):**
under the same hypotheses as `exists_norm_coeff_of_hasPatternForm`, if every selected `(τ, e τ)`
satisfies the first-exit radius identity
`p ^ (e τ) * ρ τ + ρ (pr (e τ) τ) = 1 / (p - 1) + (p ^ (e τ) - p) / (p - 1)`,
then the raw `(n + 1)`-copy coefficient valuation is at most `-∑_{τ ∈ Φ₀} v_p((p ^ (e τ) * j τ)!)`,
cancelling the source factorial through the first exit with zero loss. -/
theorem IsPatternCouplingFamily.exists_norm_coeff_firstExit_of_hasPatternForm {S : Φ → Set ℕ}
    {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ} {ϖ : Φ → ℂ_[p]} {ρ : Φ → ℝ} {κ : ℂ_[p]}
    {l : Φ → ℕ → ℕ → valRingCp p} {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hp : 2 < p) (hS : ∀ τ : Φ, 0 ∉ S τ) (he : IsPatternCouplingFamily S pr Φ₀ e)
    (hl : ∀ τ ∈ Φ₀, IsUnit (l τ (e τ) 0))
    (hκ_norm : ‖κ‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    (hϖ : ∀ τ : Φ, ‖ϖ τ‖ = (p : ℝ) ^ (-ρ τ))
    (h_rad : ∀ τ ∈ Φ₀,
      (p : ℝ) ^ e τ * ρ τ + ρ (pr (e τ) τ) =
        1 / ((p : ℝ) - 1) + ((p : ℝ) ^ e τ - p) / ((p : ℝ) - 1))
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    (hF : F.rescale (fun x : Φ × Unit ↦ ϖ x.1) = seriesToCp W *
      expSubst (κ • seriesToCp ((CouplingPattern.ofSourceExits S pr).couplingSum l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ0 : δ 0 = 1) (hδ : ∀ c : Fin (n + 1), ‖δ c‖ ≤ 1)
    (h_prod : ∏ c : Fin (n + 1),
      (F.rescale fun x : Φ × Unit ↦ ϖ x.1).rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U)
    (j : Φ → ℕ) :
    ∃ α : Fin (n + 1) → Φ × Unit →₀ ℕ,
      ∑ c : Fin (n + 1), α c = powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j ∧
      (p : ℝ) ^ (∑ τ ∈ Φ₀, (padicValNat p (p ^ e τ * j τ)! : ℝ)) ≤
        ∏ c : Fin (n + 1), ‖coeff (α c) F‖ := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_two : (2 : ℝ) < p := mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp_sub_ne : ((p : ℝ) - 1) ≠ 0 := by linarith
  have hκ : 1 < ‖κ‖ := by
    rw [hκ_norm]
    refine Real.one_lt_rpow (by linarith) (sub_pos.2 ?_)
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨α, hα, h_raw⟩ :=
    he.exists_norm_coeff_of_hasPatternForm_raw hS hl hκ hϖ hW hU hF hδ0 hδ h_prod j
  refine ⟨α, hα, le_trans ?_ h_raw⟩
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  have h_sum_rho :
      ∑ τ : Φ, ρ τ * ((ν' + ν'') (τ, ()) : ℝ) =
        ∑ τ ∈ Φ₀, ((p : ℝ) ^ e τ * ρ τ + ρ (pr (e τ) τ)) * (j τ : ℝ) := by
    have h_ν' : ∑ τ : Φ, ρ τ * (ν' (τ, ()) : ℝ) =
        ∑ τ ∈ Φ₀, (p : ℝ) ^ e τ * ρ τ * (j τ : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ Φ₀)]
      · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        rw [powerDegree_apply_of_mem hτ, cast_mul, cast_pow]
        ring
      · intro τ _ hτ
        simp [ν', powerDegree_apply_of_notMem hτ]
    have h_ν'' : ∑ τ : Φ, ρ τ * (ν'' (τ, ()) : ℝ) =
        ∑ τ ∈ Φ₀, ρ (pr (e τ) τ) * (j τ : ℝ) := by
      have h_app (t : Φ) :
          (ν'' (t, ()) : ℝ) = ∑ τ ∈ Φ₀, if pr (e τ) τ = t then (j τ : ℝ) else 0 := by
        rw [partnerDegree_apply, cast_sum, Finset.sum_filter]
      simp_rw [h_app, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp
    simp only [Finsupp.add_apply, cast_add, mul_add, Finset.sum_add_distrib, h_ν', h_ν'', add_mul]
  have h_sum_fact :
      ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) =
        ∑ τ ∈ Φ₀, (padicValNat p (j τ)! : ℝ) := by
    have h_inj : Set.InjOn (fun τ : Φ ↦ pr (e τ) τ) Φ₀ := he.injOn_partner
    have h_at (τ : Φ) (hτ : τ ∈ Φ₀) : ν'' (pr (e τ) τ, ()) = j τ := by
      rw [partnerDegree_apply, Finset.sum_filter, Finset.sum_eq_single τ]
      · simp
      · intro τ' hτ' hne
        exact ite_eq_right fun h_eq ↦ absurd (h_inj hτ' hτ h_eq) hne
      · intro h; exact absurd hτ h
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rw [← Finset.sum_subset (Finset.subset_univ (Φ₀.image fun τ ↦ pr (e τ) τ))]
    · rw [Finset.sum_image (fun a ha b hb h ↦ h_inj ha hb h)]
      exact Finset.sum_congr rfl fun τ hτ ↦ by rw [h_at τ hτ]
    · intro t _ ht
      have h0 : ν'' (t, ()) = 0 := by
        rw [partnerDegree_apply, Finset.sum_filter]
        exact Finset.sum_eq_zero fun τ hτ ↦
          ite_eq_right fun h_eq ↦ absurd (Finset.mem_image.2 ⟨τ, hτ, h_eq⟩) ht
      rw [h0, Nat.factorial_zero, Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd hp_prime.not_dvd_one]
      rfl
  -- Exact Legendre identity: `v_p((p ^ a * m)!) = ((p ^ a - 1) / (p - 1)) * m + v_p(m!)`.
  have h_leg_pow (a m : ℕ) :
      (padicValNat p (p ^ a * m)! : ℝ) =
        (((p : ℝ) ^ a - 1) / ((p : ℝ) - 1)) * m + (padicValNat p m ! : ℝ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      have h_step : padicValNat p (p ^ (a + 1) * m)! =
          p ^ a * m + padicValNat p (p ^ a * m)! := by
        have h_mul : p ^ (a + 1) * m = p * (p ^ a * m) := by ring
        rw [h_mul]
        simp only [Nat.padicValNat_def]
        rw [← multiplicity_mul_div_factorial, multiplicity_factorial_mul,
          Nat.mul_div_right _ hp_prime.pos, add_comm]
      rw [h_step, cast_add, cast_mul, cast_pow, ih]
      field_simp [hp_sub_ne]
      ring
  rw [hκ_norm, ← Real.rpow_mul_natCast hp_pos.le, ← Real.rpow_sum_of_pos hp_pos,
    ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, h_sum_rho, h_sum_fact, cast_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine le_of_eq (congrArg (fun r : ℝ ↦ (p : ℝ) ^ r) (Finset.sum_congr rfl fun τ hτ ↦ ?_))
  rw [h_leg_pow (e τ) (j τ), h_rad τ hτ]
  field_simp [hp_sub_ne]
  ring

end couplings

namespace CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime]

/-- Let `d` be a prime `≡ 7 mod 8` (the class `PrimeSevenModEight d`). At a prime `p` inert in
`ℚ(√-d)` (that is, `(p / d) = -1`), `ρ_p (p + 1) = 1 / (p - 1)` for
`ρ_p = varpiValuation d p = 1 / (p² - 1)`. -/
lemma varpiValuation_mul_add_one_of_inert (h_inert : chiK d p = -1) :
    varpiValuation d p * (p + 1) = 1 / (p - 1) := by
  have hp : (1 : ℝ) < p := mod_cast Fact.out (p := p.Prime).one_lt
  rw [varpiValuation_of_inert h_inert, show (p : ℝ) ^ 2 - 1 = (p - 1) * (p + 1) by ring]
  field_simp [sub_ne_zero.2 hp.ne']

/-- Let `d` be a prime `≡ 7 mod 8` and let the prime `p` be inert in `ℚ(√-d)`, that is, the Legendre
symbol `chiK d p = (p / d)` is `-1`. If `v(ϖ) = ρ_p = varpiValuation d p = 1 / (p² - 1)`, then
`ϖ ^ (p + 1) / p` has valuation `1 / (p - 1) - 1`. -/
lemma norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) :
    ‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1) : ℝ) := by
  have hp_pos : (0 : ℝ) < p := cast_pos.2 (Fact.out : p.Prime).pos
  have h_exponent : -varpiValuation d p * (p + 1 : ℕ) = -(1 / (p - 1) : ℝ) := by
    rw [neg_mul, cast_add_one, varpiValuation_mul_add_one_of_inert h_inert]
  calc ‖ϖ ^ (p + 1) / p‖ = (p : ℝ) ^ (-varpiValuation d p * (p + 1 : ℕ)) * p := by
        rw [norm_div, norm_pow, hϖ, norm_p_eq_inv, div_inv_eq_mul, Real.rpow_mul_natCast hp_pos.le]
    _ = p ^ (1 - 1 / (p - 1) : ℝ) := by
        rw [h_exponent, ← Real.rpow_add_one hp_pos.ne', neg_add_eq_sub]

/-- Let `d` be a prime `≡ 7 mod 8` and let the prime `p > 2` be inert in `ℚ(√-d)`. If `ϖ ∈ ℂ_[p]`
has valuation `ρ_p = varpiValuation d p = 1 / (p² - 1)`, then `ϖ ^ (p + 1) / p` has negative
valuation, that is, norm greater than `1`. -/
lemma one_lt_norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hp : 2 < p) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) : 1 < ‖ϖ ^ (p + 1) / p‖ := by
  have hp_two : (2 : ℝ) < p := mod_cast hp
  rw [norm_pow_div_of_inert h_inert hϖ]
  refine Real.one_lt_rpow (by linarith) (sub_pos.2 ?_)
  rw [div_lt_one (by linarith)]
  linarith

omit [PrimeSevenModEight d] in
/-- Let `C : CMLattice d` be a CM lattice, let `θ` be the series over `ℂ_[p]` of its normalized
theta function `C.θ`, and suppose that `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` has the exponential
factorization `Θ(ϖ z) = W exp (κ Ξ)` with scalars `ϖ`, `κ ∈ ℂ_[p]`, integral series `W`, `Ξ` and
`Ξ(0) = 0`. Then `W` is a unit, since its constant term is `Θ(0) = 1`. -/
lemma isUnit_of_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J] [Fintype X]
    {μ : J → X → ℂ_[p]} {m : J → ℕ} {ϖ κ : ℂ_[p]} {W Ξ : MvPowerSeries X (valRingCp p)}
    (hΞ : Ξ.constantCoeff = 0)
    (hW : (C.thetaProd μ m).rescale (fun _ : X ↦ ϖ) = seriesToCp W * expSubst (κ • seriesToCp Ξ)) :
    IsUnit W := by
  have h_const : (W.constantCoeff : ℂ_[p]) = 1 := by
    simpa [constantCoeff_thetaProd, constantCoeff_subst_of_constantCoeff_eq_zero, hΞ] using
      (congrArg (coeff 0) hW).symm
  rw [isUnit_iff_constantCoeff, isUnit_integer_iff_norm_eq_one, h_const, norm_one]

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, let the linear forms `μ` be integral, let
`Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i`, where `θ` is the series over `ℂ_[p]` of the normalized
theta function `C.θ` (`PadicPlace p` fixes an embedding of `ℂ` in `ℂ_[p]`), and let `v(ϖ) ≥ ρ_p`,
where `ρ_p = varpiValuation d p` is `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)` for `p` split,
inert, ramified in `ℚ(√-d)`. There are six integral `δ_c` with `δ 0 = 1` such that `∏ Θ(δ_c ϖ z)`
is integral with constant term `1`. -/
lemma exists_prod_rescale_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J]
    [Fintype X] {μ : J → X → ℂ_[p]} (m : J → ℕ) {ϖ : ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    ∃ (δ : Fin 6 → ℂ_[p]) (U : MvPowerSeries X (valRingCp p)),
      δ 0 = 1 ∧ (∀ c : Fin 6, ‖δ c‖ ≤ 1) ∧ U.constantCoeff = 1 ∧
      ∏ c : Fin 6, ((C.thetaProd μ m).rescale fun _ : X ↦ ϖ).rescale (fun _ : X ↦ δ c) =
        seriesToCp U := by
  -- the product lies in `C.multiSeriesRing μ`, whose rescaled series are integral
  obtain ⟨δ, hδ, h_mem, -, h_const⟩ : ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧
      C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ ∧
      (∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1) ∧
      constantCoeff (C.scaledThetaProd μ m δ) = 1 := C.exists_scaledThetaProd_mem_mul_eq_one μ m
  obtain ⟨U, hU : seriesToCp U = (C.scaledThetaProd μ m δ).rescale fun _ : X ↦ ϖ⟩ :=
    C.rescale_mem_range_seriesToCp_of_mem_multiSeriesRing hμ hϖ h_mem
  have hU_const : (U.constantCoeff : ℂ_[p]) = 1 := by simpa [h_const] using congrArg (coeff 0) hU
  refine ⟨fun c ↦ algebraMap ℚ_[p] ℂ_[p] (δ c), U, by simp [hδ], fun c ↦ ?_,
    Subtype.ext hU_const, ?_⟩
  · simpa using (δ c).norm_le_one
  · simp only [hU, scaledThetaProd, map_prod, rescale_rescale, mul_comm]

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]`
of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at
`z + t`. Let `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` for integral linear forms `μ_i`. The ring
`C.multiSeriesRing μ` consists of the integral series in the `y(μ_i z)`.

Let `p > 2` be inert, and let `Θ` have the normal form `Θ(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑ l a b •
Γ_a ^ p ^ b)` with `W` integral, `a` odd in the sum, `Γ_a` the sum of all
`z_τ ^ p ^ a * z_(pr a τ)`, `v(ϖ) = ρ_p = varpiValuation d p` and with `l a 0` a unit for odd `a`.
For a coupling family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`,
`τ⁺ = pr (e τ) τ`, of strictly lowest degree among the `z_τ₁ ^ p ^ a * z_(τ⁺)` with `τ₁ ∈ Φ₀`, `a`
odd and `pr a τ₁ = τ⁺`) let `ν = ν' + ν''` be the degree of `∏ (z_τ ^ p ^ e τ * z_(τ⁺)) ^ j τ`, with
`ν' = powerDegree p Φ₀ e j` and `ν'' = partnerDegree pr Φ₀ e j`. Let `val₆(ν)` be the least
valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over six copies, with
`H_c ∈ C.multiSeriesRing μ`. Then `v(ν''!) + val₆(ν) ≤ |j| / (p - 1) - |j| - ρ_p |ν|` with
`|j| = ∑ j τ` and `ν''! = ∏ (ν'' x)!`. -/
lemma leastValLE_partnerDegree_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      ((∑ τ ∈ Φ₀, (j τ : ℝ)) / (p - 1) - ∑ τ ∈ Φ₀, (j τ : ℝ) -
        varpiValuation d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by
  classical
  -- Substitute `z_0 = z' + z''` and `z_c = δ_c z'` in `∏ Θ(z_c)` and scale by `ϖ`; the coefficient
  -- of `z' ^ ν' * z'' ^ ν''` is given by `norm_coeff_pairExponent`.
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set ρ : ℝ := varpiValuation d p
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [partnerExponents_of_inert h_inert] at hΘ
  obtain ⟨W, hW : (C.thetaProd μ m).rescale (fun _ : Φ × Unit ↦ ϖ) = seriesToCp W *
      expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum {a : ℕ | Odd a} pr l))⟩ := hΘ
  have hW_unit : IsUnit W := C.isUnit_of_rescale_thetaProd_eq constantCoeff_couplingSum hW
  have h_norm : ‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1) : ℝ) :=
    norm_pow_div_of_inert h_inert hϖ
  -- The coefficient for the scaled series `Θ(ϖ z)`, with `∏ Θ(δ_c ϖ z) = U` integral.
  obtain ⟨δ, U, hδ_zero, hδ_le, hU_const, h_prod⟩ :
      ∃ (δ : Fin 6 → ℂ_[p]) (U : MvPowerSeries (Φ × Unit) (valRingCp p)),
        δ 0 = 1 ∧ (∀ c : Fin 6, ‖δ c‖ ≤ 1) ∧ U.constantCoeff = 1 ∧
        ∏ c : Fin 6, ((C.thetaProd μ m).rescale fun _ ↦ ϖ).rescale (fun _ ↦ δ c) = seriesToCp U :=
    C.exists_prod_rescale_rescale_thetaProd_eq m hμ hϖ.le
  have h_scaled : ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ * ‖coeff (pairExponent ν' ν'')
      (∏ c : Fin 6, copySubst (couplingSubst δ c) ((C.thetaProd μ m).rescale fun _ ↦ ϖ))‖ =
        ‖ϖ ^ (p + 1) / p‖ ^ ∑ τ ∈ Φ₀, j τ :=
    he.norm_coeff_pairExponent hl (one_lt_norm_pow_div_of_inert h_inert hp hϖ)
      hW_unit hU_const hW hδ_zero h_prod j
  -- Undoing the scaling by `ϖ` lowers the valuation by `ρ_p |ν|`.
  set G : MvPowerSeries ((Φ × Unit) × Fin 2) ℂ_[p] :=
    ∏ c : Fin 6, copySubst (couplingSubst δ c) (C.thetaProd μ m) with hG
  set valFact : ℝ := ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) with h_valFact
  set sumJ : ℝ := ∑ τ ∈ Φ₀, (j τ : ℝ) with h_sumJ
  have h_degree : (pairExponent ν' ν'').degree = (ν' + ν'').degree := by
    rw [← mapDomain_fst_pairExponent, Finsupp.degree_mapDomain]
  have h_fact : ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ = p ^ (-valFact) := by
    simp [h_valFact, norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero,
      Real.rpow_neg hp_pos.le, ← cast_sum, prod_pow_eq_pow_sum]
  have h_rpow : p ^ (-valFact + -ρ * (ν' + ν'').degree) * ‖coeff (pairExponent ν' ν'') G‖ =
      p ^ ((1 - 1 / (p - 1)) * sumJ) := by
    rw [coeff_prod_copySubst_rescale, norm_mul, norm_pow, h_degree, h_fact, hϖ, h_norm] at h_scaled
    rw [Real.rpow_add hp_pos, Real.rpow_mul_natCast hp_pos.le, mul_assoc, h_scaled, h_sumJ,
      ← cast_sum, Real.rpow_mul_natCast hp_pos.le]
  -- Solve for the norm of the coefficient.
  rw [mul_comm, ← eq_div_iff (by positivity), ← Real.rpow_sub hp_pos] at h_rpow
  -- The substitution is integral, so this coefficient bounds `val₆(ν)`.
  have h_le : (p : ℝ) ^ (-(sumJ / (p - 1) - sumJ - ρ * (ν' + ν'').degree - valFact)) ≤
      ‖coeff (pairExponent ν' ν'') (∏ c, copySubst (couplingSubst δ c) (1 * C.thetaProd μ m))‖ := by
    simp only [one_mul, ← hG, h_rpow]
    exact le_of_eq (by ring_nf)
  simpa only [mapDomain_fst_pairExponent] using
    leastValLE_of_copySubst (norm_couplingSubst_le_one hδ_le) (fun _ ↦ one_mem _) h_le

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Couplings. Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, let `θ` be the series over `ℂ_[p]`
of its normalized theta function `C.θ`, let `p > 2` be inert in `ℚ(√-d)`, let the linear forms `μ`
be integral, and let the theta product `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` have the normal form
`Θ(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑ l a b • Γ_a ^ p ^ b)` with `W` integral, `a` odd in the sum,
`Γ_a` the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, `v(ϖ) = ρ_p = varpiValuation d p` and `l a 0` a
unit for odd `a`. For a coupling family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`,
`τ ∈ Φ₀`, `τ⁺ = pr (e τ) τ`, of strictly lowest degree among those with the partner `τ⁺`) let `ν'`
and `ν''` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and `∏ z_(τ⁺) ^ j τ`, and `ν = ν' + ν''`. Let
`val₆(ν)` be the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over
six copies, with `H_c` in the ring `C.multiSeriesRing μ` of integral series in the `y(μ_i z)`, where
`y` is the series of `C.translatedY`. Then `val₆(ν) ≤ -|j|` and
`v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where `|j| = ∑ j τ` and
`γ_p = gammaPrime d p = 1 / (p - 1) - ρ_p = p / (p² - 1)`. -/
lemma leastValLE_six_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j) (-∑ τ ∈ Φ₀, (j τ : ℝ)) ∧
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      (gammaPrime d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set ρ : ℝ := varpiValuation d p
  set sumJ : ℝ := ∑ τ ∈ Φ₀, (j τ : ℝ) with h_sumJ
  have h_val : C.LeastValLE μ m 6 (ν' + ν'') (sumJ / (p - 1) - sumJ - ρ * (ν' + ν'').degree -
      ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) :=
    C.leastValLE_partnerDegree_of_isCouplingFamily h_inert hp hμ hϖ hl hΘ he j
  have h_degree : ((ν' + ν'').degree : ℝ) = ν'.degree + sumJ := by
    simp [ν'', sumJ, degree_partnerDegree]
  refine ⟨h_val.mono ?_, h_val.mono ?_⟩
  · -- `|ν| ≥ (p + 1) |j|` and `ρ_p (p + 1) = 1 / (p - 1)`
    have h_power : p * sumJ ≤ ν'.degree := by
      rw [degree_powerDegree, cast_sum, h_sumJ, mul_sum]
      exact sum_le_sum fun τ hτ ↦
        mod_cast Nat.mul_le_mul_right (j τ) (le_self_pow (he.odd τ hτ).pos.ne' p)
    have h_scale : sumJ / (p - 1) ≤ ρ * (ν' + ν'').degree := by
      rw [h_degree, ← one_div_mul_eq_div, ← varpiValuation_mul_add_one_of_inert h_inert, mul_assoc,
        _root_.add_one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left h_power _) (varpiValuation_nonneg d p)
    linarith [show 0 ≤ ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) by positivity]
  · -- `v(ν'!) ≤ |ν'| / (p - 1)` and `|ν| = |ν'| + |j|`
    have h_legendre : ∑ x : Φ × Unit, (padicValNat p (ν' x)! : ℝ) ≤ ν'.degree / (p - 1) := by
      rw [Finsupp.degree_eq_sum, cast_sum, Finset.sum_div]
      exact sum_le_sum fun x _ ↦ padicValNat_factorial_le_div (ν' x)
    rw [gammaPrime, sub_mul, one_div_mul_eq_div, h_degree, add_div]
    linarith

end CMLattice

end New
