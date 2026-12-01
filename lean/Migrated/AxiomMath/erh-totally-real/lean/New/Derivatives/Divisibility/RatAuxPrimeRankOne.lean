import New.Derivatives.Divisibility.AuxPrimePhysicalFrame
import New.Derivatives.Vacuum.StandardDataProducts

/-!
# Unconditional `k = ℚ` Discharge of `ERH.AuxPrimeRankOneForm`

Proves `ERH.auxPrimeRankOneForm_rat`: for every `P : New.Parameters ℚ`, every tower stage `s : ℕ`,
every `[New.PadicPlace P.d]`, and every `ERH.ThetaModel P s` with `M.a = P.vacuumScale s`, the
rank-one auxiliary-prime geometric input `ERH.AuxPrimeRankOneForm M (fun _ ↦ P.jetScale s)` holds
unconditionally from `P.exists_hasNormalForm` (`ThetaProducts.lean`),
`New.Parameters.exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul` (`StandardDataProducts.lean`),
and `New.CMLattice.rescale_mem_range_of_mem_multiSeriesRing`.
-/

noncomputable section

open New NumberField ComplexConjugate Finset Fintype MvPowerSeries

namespace ERH

section RatAuxPrimeHelpers

private lemma dvd_add_pow_sub_pow_add_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a b : R) : (p : R) ∣ (a + b) ^ p - (a ^ p + b ^ p) := by
  rw [add_pow]
  have h_split :
      ∑ m ∈ range (p + 1), a ^ m * b ^ (p - m) * (p.choose m : R) =
        b ^ p + (∑ m ∈ Ioo 0 p, a ^ m * b ^ (p - m) * (p.choose m : R)) + a ^ p := by
    have h1 : range (p + 1) = insert p (range p) := range_add_one
    have h2 : p ∉ range p := by simp
    have h3 : range p = insert 0 (Ioo 0 p) := by
      have hp0 : 0 < p := hp.pos
      ext m
      simp only [mem_range, mem_insert, mem_Ioo]
      omega
    have h4 : (0 : ℕ) ∉ Ioo 0 p := by simp
    rw [h1, sum_insert h2, h3, sum_insert h4]
    simp [add_comm]
  rw [h_split]
  have h_sub :
      b ^ p + (∑ m ∈ Ioo 0 p, a ^ m * b ^ (p - m) * (p.choose m : R)) + a ^ p - (a ^ p + b ^ p) =
        ∑ m ∈ Ioo 0 p, a ^ m * b ^ (p - m) * (p.choose m : R) := by ring
  rw [h_sub]
  refine dvd_sum fun m hm ↦ ?_
  obtain ⟨h0, hlt⟩ := mem_Ioo.1 hm
  obtain ⟨k, hk⟩ := hp.dvd_choose_self h0.ne' hlt
  refine ⟨a ^ m * b ^ (p - m) * (k : R), ?_⟩
  rw [hk, Nat.cast_mul]
  ring

private lemma dvd_pow_sub_pow_of_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {x y : R} (h : (p : R) ∣ x - y) : (p : R) ∣ x ^ p - y ^ p := by
  obtain ⟨k, hk⟩ := h
  have hx : x = y + (p : R) * k := eq_add_of_sub_eq' hk
  rw [hx]
  have h1 := dvd_add_pow_sub_pow_add_pow hp y ((p : R) * k)
  have h2 : (p : R) ∣ ((p : R) * k) ^ p := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (dvd_pow_self (p : R) hp.ne_zero) _
  have h3 : (y + (p : R) * k) ^ p - y ^ p =
      ((y + (p : R) * k) ^ p - (y ^ p + ((p : R) * k) ^ p)) + ((p : R) * k) ^ p := by ring
  rw [h3]
  exact dvd_add h1 h2

private lemma dvd_sum_pow_prime_sub_sum_pow {R ι : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → R) :
    (p : R) ∣ (∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h1 := dvd_add_pow_sub_pow_add_pow hp (f a) (∑ i ∈ s, f i)
    have h_eq : (f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + ∑ i ∈ s, f i ^ p) =
        ((f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + (∑ i ∈ s, f i) ^ p)) +
          ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) := by ring
    rw [h_eq]
    exact dvd_add h1 ih

private lemma dvd_sum_pow_prime_pow_sub_sum_pow {R ι : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → R) :
    ∀ j : ℕ, (p : R) ∣ (∑ i ∈ s, f i) ^ p ^ j - ∑ i ∈ s, f i ^ p ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := dvd_sum_pow_prime_pow_sub_sum_pow hp s f j
    have h1 := dvd_pow_sub_pow_of_dvd hp ih
    have h2 := dvd_sum_pow_prime_sub_sum_pow hp s (fun i ↦ f i ^ p ^ j)
    have h_eq : (∑ i ∈ s, f i) ^ p ^ (j + 1) - ∑ i ∈ s, f i ^ p ^ (j + 1) =
        (((∑ i ∈ s, f i) ^ p ^ j) ^ p - (∑ i ∈ s, f i ^ p ^ j) ^ p) +
          ((∑ i ∈ s, f i ^ p ^ j) ^ p - ∑ i ∈ s, (f i ^ p ^ j) ^ p) := by
      simp only [pow_succ, pow_mul]
      ring
    rw [h_eq]
    exact dvd_add h1 h2

private lemma norm_iota_phi_rE_lt_one_rat (P : Parameters ℚ) (s : ℕ) [PadicPlace P.d]
    (τ : P.Φ s) : ‖(ιₚ (Φ τ (P.rE s)) : ℂ_[P.d])‖ < 1 := by
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  have hsq : Φ τ (P.rE s) ^ 2 = -(P.d : ℂ) := by
    rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg, map_neg]
    have hδ : (P.δ : ℚ) = (P.d : ℚ) := by
      have h1 := congrArg ((↑) : 𝓞 ℚ → ℚ) P.δ_eq_d_rat
      simpa using h1
    rw [hδ]
    simp
  have hnorm_sq : ‖(ιₚ (Φ τ (P.rE s)) : ℂ_[P.d])‖ ^ 2 = (P.d : ℝ)⁻¹ := by
    rw [← norm_pow, ← map_pow, hsq, map_neg, norm_neg, map_natCast]
    have h1 := PadicComplex.norm_extends' P.d (P.d : ℚ_[P.d])
    simpa [Padic.norm_p] using h1
  have hd_gt1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hlt1 : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd_gt1
  nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s)) : ℂ_[P.d])]

private lemma auxPrimeMarked_numer_div_denom_eq_varpiValuation_rat (P : Parameters ℚ) (s : ℕ)
    [PadicPlace P.d] (τ : P.Φ s) :
    (AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s = varpiValuation P.d P.d := by
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  have h_rate := AuxPrimeMarked.rate P s τ
  have h_sum := (hasSum_div_pow_positivePartnerExponents P.d P.d 1).tsum_eq
  have h_eq1 :
      (∑' e : ℕ, if 0 < e then P.frobPatternWeight s P.d τ e * (P.d : ℝ)⁻¹ ^ e else 0) =
        piPrimeValuation P.d P.d *
          ∑' e : ℕ, if e ∈ positivePartnerExponents P.d P.d then (1 / (P.d : ℝ) ^ e : ℝ) else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    rw [P.frobPatternWeight_rat s P.d τ e]
    by_cases hpos : 0 < e
    · by_cases he : e ∈ partnerExponents P.d P.d
      · have hm : e ∈ positivePartnerExponents P.d P.d := by
          simpa [mem_positivePartnerExponents] using ⟨hpos, he⟩
        simp [hpos, he, hm, inv_pow, one_div]
      · have hm : e ∉ positivePartnerExponents P.d P.d := by
          simpa [mem_positivePartnerExponents] using fun _ h ↦ he h
        simp [hpos, he, hm]
    · have hm : e ∉ positivePartnerExponents P.d P.d := by
        simpa [mem_positivePartnerExponents] using fun h _ ↦ hpos h
      simp [hpos, hm]
  have h_rate2 :
      1 / ((P.d : ℝ) - 1) - varpiValuation P.d P.d =
        piPrimeValuation P.d P.d *
          ∑' e : ℕ, if e ∈ positivePartnerExponents P.d P.d then (1 / (P.d : ℝ) ^ e : ℝ) else 0 := by
    rw [h_sum, one_mul, mul_div_cancel₀ _ (piPrimeValuation_pos P.d P.d).ne', gammaPrime]
  linarith [h_rate, h_eq1, h_rate2]

private lemma rename_map_powerSeries_subst_linearSeries {Φ R S : Type} [Fintype Φ]
    [CommRing R] [CommRing S] (φ : R →+* S) (g : PowerSeries R) (c : Φ → R) :
    MvPowerSeries.rename (fun τ : Φ ↦ (τ, ())) (((g.subst (linearSeries c)).map φ)) =
      (g.map φ).subst (linearSeries fun x : Φ × Unit ↦ φ (c x.1)) := by
  have h_map_lin : (linearSeries c).map φ = linearSeries (fun τ ↦ φ (c τ)) := by
    simp [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
      MvPowerSeries.map_X]
  have h_ren_lin :
      MvPowerSeries.rename (fun τ : Φ ↦ (τ, ())) (linearSeries fun τ ↦ φ (c τ)) =
        linearSeries fun x : Φ × Unit ↦ φ (c x.1) := by
    simp only [linearSeries, map_sum, map_smul, MvPowerSeries.rename_X]
    exact Fintype.sum_equiv (Equiv.prodPUnit Φ).symm _ _ fun _ ↦ rfl
  have h1 : (g.subst (linearSeries c)).map φ = (g.map φ).subst (linearSeries fun τ ↦ φ (c τ)) := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.map_subst (hasSubst_linearSeries c).const]
    congr 1
    funext _
    exact h_map_lin
  rw [h1, PowerSeries.subst_def, PowerSeries.subst_def, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const (HasSubst.X_comp _)]
  congr 1
  funext _
  rw [← MvPowerSeries.rename_eq_subst]
  exact h_ren_lin

private lemma ratUnitSeries_eq_rescale_thetaProd (P : Parameters ℚ) (s : ℕ) [PadicPlace P.d] :
    let u_std : Fin (P.q₁ s) → Unit → P.E s := fun j _ ↦ ((P.q₁ s : P.E s)⁻¹) * P.ζ s ^ j.val
    MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((P.ratUnitSeries s).map ιₚ) =
      (P.cmCurve.thetaProd (daggerForms u_std) (fun _ ↦ P.q₁ s) * 1).rescale
        (fun _ ↦ ιₚ (P.periodFactor s)) := by
  intro u_std
  rw [mul_one, CMLattice.rescale_thetaProd, CMLattice.thetaProd, Parameters.ratUnitSeries,
    map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_pow]
  congr 1
  rw [rename_map_powerSeries_subst_linearSeries ιₚ (taylorAtZero P.cmCurve.θ)]
  change (taylorVia ιₚ P.cmCurve.θ).subst (linearSeries _) =
    (taylorVia ιₚ P.cmCurve.θ).subst (linearSeries _)
  congr 2
  ext x
  simp only [Pi.mul_apply, daggerForms, dagger, u_std, map_mul, map_div₀, map_inv₀, map_natCast,
    starRingEnd_apply]
  rw [div_eq_mul_inv]
  ring

private lemma isResolution_u_std (P : Parameters ℚ) (s : ℕ) :
    IsResolution (fun (j : Fin (P.q₁ s)) (_ : Unit) ↦ ((P.q₁ s : P.E s)⁻¹) * P.ζ s ^ j.val)
      (fun _ ↦ P.q₁ s) := by
  have h1 := Parameters.isTightFrame_pow (P := P) (s := s) (P.isPrimitiveRoot_zeta (s := s))
  have hq_ne : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne (P.q₁ s))
  intro x y
  dsimp only [dagger]
  have h_unit : x.2 = y.2 := Subsingleton.elim _ _
  have hsum := h1.sum_mul_conj x.1 y.1
  simp only [Pi.one_apply, Nat.cast_one, one_mul] at hsum
  have h_lhs :
      ∑ j : Fin (P.q₁ s),
          (P.q₁ s : ℂ) * (Φ x.1 ((P.q₁ s : P.E s)⁻¹ * P.ζ s ^ j.val) *
            conj (Φ y.1 ((P.q₁ s : P.E s)⁻¹ * P.ζ s ^ j.val))) =
        (P.q₁ s : ℂ)⁻¹ * ∑ j : Fin (P.q₁ s), Φ x.1 (P.ζ s ^ j.val) * conj (Φ y.1 (P.ζ s ^ j.val)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_inv₀, map_natCast]
    field_simp [hq_ne]
  rw [h_lhs, hsum]
  by_cases hxy : x.1 = y.1
  · have hxy_eq : x = y := Prod.ext hxy h_unit
    rw [ite_eq_left hxy, ite_eq_left hxy_eq, inv_mul_cancel₀ hq_ne]
  · have hxy_ne : x ≠ y := fun h ↦ hxy (congrArg Prod.fst h)
    rw [ite_eq_right hxy, ite_eq_right hxy_ne, mul_zero]

end RatAuxPrimeHelpers

/-- **Unconditional `k = ℚ` discharge of `ERH.AuxPrimeRankOneForm`:**
for every `P : Parameters ℚ`, every stage `s : ℕ`, every `[PadicPlace P.d]`, and every
`M : ERH.ThetaModel P s` with `M.a = P.vacuumScale s` (in particular
`Parameters.ratThetaModel_of_primeToP_level_surj` / `ERH.thetaModel_rat`), proves
`ERH.AuxPrimeRankOneForm M (fun _ ↦ P.jetScale s)` with zero extra hypotheses. -/
theorem auxPrimeRankOneForm_rat (P : Parameters ℚ) (s : ℕ) [PadicPlace P.d]
    (M : ERH.ThetaModel P s) (ha : M.a = P.vacuumScale s) :
    ERH.AuxPrimeRankOneForm M (fun _ ↦ P.jetScale s) := by
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  have hp_not_dvd : ¬P.d ∣ P.q₁ s := fun h_dvd ↦
    P.not_dvd_d_of_dvd_q₁ P.d_prime h_dvd dvd_rfl
  have hp_quad : P.quadChar (primeBelow (P.basePlace (k := ℚ)) (p := P.d)).asIdeal ≠ 1 := by
    have hq_norm : (primeBelow (P.basePlace (k := ℚ)) (p := P.d)).q = P.d :=
      (New.splitsCompletely_rat P.d_prime _ (natCast_mem_primeBelow P.basePlace)).1
    rw [P.quadChar_rat, hq_norm, chiK_eq_zero_of_ramified rfl]
    norm_num
  obtain ⟨ϖ, l_raw, hϖ, -, h_nf⟩ := P.exists_hasNormalForm (p := P.d) s hp_quad
  let u_std : Fin (P.q₁ s) → Unit → P.E s := fun j _ ↦ ((P.q₁ s : P.E s)⁻¹) * P.ζ s ^ j.val
  have h_res : IsResolution u_std (fun _ ↦ P.q₁ s) := isResolution_u_std P s
  have hu_int : ∀ (j : Fin (P.q₁ s)) (i : Unit), IsIntegralAbove P.d (u_std j i) := by
    intro j _ w hw
    dsimp only [u_std]
    rw [map_mul, map_inv₀]
    have hq_unit : w.valuation (P.E s) (P.q₁ s : P.E s) = 1 := by
      have hcop : Nat.Coprime P.d (P.q₁ s) := P.d_prime.coprime_iff_not_dvd.2 hp_not_dvd
      have hnot : (P.q₁ s : 𝓞 (P.E s)) ∉ w.asIdeal := by
        intro hmem
        have h1 : ((Nat.gcd P.d (P.q₁ s) : ℕ) : 𝓞 (P.E s)) ∈ w.asIdeal := by
          obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (P.d : ℤ) * a + (P.q₁ s : ℤ) * b = 1 := by
            refine ⟨Nat.gcdA P.d (P.q₁ s), Nat.gcdB P.d (P.q₁ s), ?_⟩
            have hbez := Nat.gcd_eq_gcd_ab P.d (P.q₁ s)
            rw [hcop.gcd_eq_one] at hbez
            simpa using hbez.symm
          have h1' : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by
            have hcast := congrArg (algebraMap ℤ (𝓞 (P.E s))) hab
            simp only [map_add, map_mul, map_natCast, map_one] at hcast
            rw [← hcast]
            exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw) (w.asIdeal.mul_mem_right _ hmem)
          simpa [hcop.gcd_eq_one] using h1'
        rw [hcop.gcd_eq_one, Nat.cast_one] at h1
        exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
      change w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) (P.q₁ s : 𝓞 (P.E s))) = 1
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact hnot
    have hζ_le : w.valuation (P.E s) (P.ζ s ^ j.val) ≤ 1 := by
      have hint : IsIntegral ℤ (P.ζ s ^ j.val) :=
        ((P.isPrimitiveRoot_zeta (s := s)).isIntegral (NeZero.pos (P.q₁ s))).pow j.val
      let z : 𝓞 (P.E s) := ⟨P.ζ s ^ j.val, hint⟩
      have h_eq : P.ζ s ^ j.val = (z : P.E s) := rfl
      rw [h_eq, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact w.intValuation_le_one z
    rw [hq_unit, inv_one, one_mul]
    exact hζ_le
  let u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d] :=
    MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((P.ratUnitSeries s).map ιₚ)
  have h_u_nf0 :
      HasNormalForm (partnerExponents P.d P.d) (P.partner s P.d) ϖ l_raw
        (P.cmCurve.thetaProd (daggerForms u_std) (fun _ ↦ P.q₁ s) * 1) :=
    h_nf u_std (fun _ ↦ P.q₁ s) h_res hu_int 1 (one_mem _)
  have h_pf_norm : ‖(ιₚ (P.periodFactor s) : ℂ_[P.d])‖ = 1 :=
    P.norm_iota_periodFactor_eq_one s hp_not_dvd
  have h_u_nf :
      HasNormalForm (partnerExponents P.d P.d) (P.partner s P.d) ϖ
        (fun e j ↦ (⟨ιₚ (P.periodFactor s), h_pf_norm.le⟩ : valRingCp P.d) ^ ((P.d ^ e + 1) * P.d ^ j) *
          l_raw e j) u := by
    rw [show u = (P.cmCurve.thetaProd (daggerForms u_std) (fun _ ↦ P.q₁ s) * 1).rescale
        (fun _ ↦ ιₚ (P.periodFactor s)) from ratUnitSeries_eq_rescale_thetaProd P s]
    exact h_u_nf0.rescale ⟨ιₚ (P.periodFactor s), h_pf_norm.le⟩
  set l_res : ℕ → ℕ → valRingCp P.d :=
    fun e j ↦ (⟨ιₚ (P.periodFactor s), h_pf_norm.le⟩ : valRingCp P.d) ^ ((P.d ^ e + 1) * P.d ^ j) *
      l_raw e j
  -- Ratio of normal-form scale `ϖ ^ (P.d + 1) / P.d` to `auxPrimeCommonKappa P.d * auxPrimePiRam P.d`
  let c_num : ℂ_[P.d] := ϖ ^ (P.d + 1) / (P.d : ℂ_[P.d])
  let c_den : ℂ_[P.d] := auxPrimeCommonKappa P.d * (auxPrimePiRam P.d : ℂ_[P.d])
  have hc_den_ne : c_den ≠ 0 := by
    have h1 := norm_auxPrimeClassScale_mul_kappa_mul_localMod P.d true
    have hpos : 0 < (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1)) : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.2 P.d_prime.pos) _
    intro h0
    have hmul0 : ((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
        (auxPrimeLocalMod P.d true : ℂ_[P.d]) = 0 := by
      have : (auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d = c_den := by
        simp [c_den, auxPrimeClassScale, mul_comm]
      rw [this, h0, zero_mul]
    rw [hmul0, norm_zero] at h1
    linarith
  have h_ratio_norm : ‖c_num / c_den‖ = 1 := by
    have h_pi_norm : ‖(piPrimeInt P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-((1 : ℝ) / 2)) := by
      have h1 : ‖(piPrimeInt P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-piPrimeValuation P.d P.d) :=
        norm_piPrimeInt P.d
      simpa [piPrimeValuation, primeNorm, chiK_eq_zero_of_ramified rfl] using h1
    have h_piram_norm : ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-((1 : ℝ) / 2)) := by
      have hsq : ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ ^ 2 = (P.d : ℝ)⁻¹ := by
        have h1 : ((auxPrimePiRam P.d : ℂ_[P.d]) ^ 2) = (P.d : ℂ_[P.d]) := by
          exact_mod_cast auxPrimePiRam_sq P.d
        rw [← norm_pow, h1]
        simpa [Padic.norm_p] using PadicComplex.norm_extends' P.d (P.d : ℚ_[P.d])
      have hpos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
      have hrhs : ((P.d : ℝ) ^ (-((1 : ℝ) / 2))) ^ 2 = (P.d : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
        exact Real.rpow_neg_one (P.d : ℝ)
      nlinarith [norm_nonneg (auxPrimePiRam P.d : ℂ_[P.d]), Real.rpow_nonneg hpos.le (-((1 : ℝ) / 2))]
    have h_lhs := P.norm_pow_succ_div_mul_piPrimeInt hp_quad hϖ
    have h_rhs := norm_auxPrimeClassScale_mul_kappa_mul_localMod P.d true
    have h_lhs' : ‖c_num‖ * ‖(piPrimeInt P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1)) : ℝ) := by
      simpa [c_num, norm_mul] using h_lhs
    have h_rhs' : ‖c_den‖ * ‖(auxPrimePiRam P.d : ℂ_[P.d])‖ = (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1)) : ℝ) := by
      have heq : (auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d = c_den := by
        simp [c_den, auxPrimeClassScale, mul_comm]
      rw [heq] at h_rhs
      simpa [auxPrimeLocalMod, norm_mul] using h_rhs
    have h_pi_pos : 0 < (P.d : ℝ) ^ (-((1 : ℝ) / 2)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.2 P.d_prime.pos) _
    rw [h_pi_norm] at h_lhs'
    rw [h_piram_norm] at h_rhs'
    have h_eq_norm : ‖c_num‖ = ‖c_den‖ := mul_right_cancel₀ h_pi_pos.ne' (h_lhs'.trans h_rhs'.symm)
    rw [norm_div, h_eq_norm, div_self (norm_ne_zero_iff.2 hc_den_ne)]
  let u_κ : valRingCp P.d := ⟨c_num / c_den, h_ratio_norm.le⟩
  let l_pat : P.Φ s → ℕ → ℕ → valRingCp P.d := fun _ e j ↦ u_κ * l_res e j
  refine ⟨fun _ ↦ ϖ, fun _ ↦ 1, u, l_pat, fun τ ↦ ?_, fun _ ↦ norm_one, ?_, ?_⟩
  · rw [auxPrimeMarked_numer_div_denom_eq_varpiValuation_rat P s τ]
    exact hϖ
  · -- `HasPatternForm`
    obtain ⟨W_nf, hW_nf⟩ := h_u_nf
    let 𝔓 := CouplingPattern.ofSourceExits (P.frobExitSet s P.d) (P.partner s P.d)
    let lp : P.Φ s → ℕ → ℕ → valRingCp P.d :=
      fun τ e j ↦ auxPrimeClassScale P.d (decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)) * l_pat τ e j
    let Ξ_src : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d) :=
      (auxPrimePiRam P.d * u_κ) • couplingSum (partnerExponents P.d P.d) (P.partner s P.d) l_res
    have h_cnum_eq : c_num = auxPrimeCommonKappa P.d * ((auxPrimePiRam P.d * u_κ : valRingCp P.d) : ℂ_[P.d]) := by
      change c_num = auxPrimeCommonKappa P.d * ((auxPrimePiRam P.d : ℂ_[P.d]) * (c_num / c_den))
      have : auxPrimeCommonKappa P.d * ((auxPrimePiRam P.d : ℂ_[P.d]) * (c_num / c_den)) =
          c_den * (c_num / c_den) := by simp [c_den, mul_assoc]
      rw [this, mul_div_cancel₀ _ hc_den_ne]
    have h_rescale_eq :
        u.rescale (fun _ : P.Φ s × Unit ↦ ϖ) =
          seriesToCp W_nf * expSubst (auxPrimeCommonKappa P.d • seriesToCp Ξ_src) := by
      rw [hW_nf]
      congr 2
      change c_num • seriesToCp (couplingSum (partnerExponents P.d P.d) (P.partner s P.d) l_res) =
        auxPrimeCommonKappa P.d • seriesToCp ((auxPrimePiRam P.d * u_κ) •
          couplingSum (partnerExponents P.d P.d) (P.partner s P.d) l_res)
      rw [seriesToCp_smul, smul_smul, ← h_cnum_eq]
    have hΞ_zero : constantCoeff Ξ_src = 0 := by
      simp only [Ξ_src, constantCoeff_smul, smul_eq_mul, mul_eq_zero]
      right
      exact constantCoeff_couplingSum
    have h_dvd_sub : C (P.d : valRingCp P.d) ∣ Ξ_src - 𝔓.couplingSum lp := by
      rw [C_dvd_iff_forall_dvd_coeff]
      intro d
      have h_pe_univ : ∀ e : ℕ, e ∈ partnerExponents P.d P.d := fun e ↦ by
        simp [partnerExponents, chiK_eq_zero_of_ramified rfl]
      have h_exit_univ (τ : P.Φ s) (e : ℕ) : e ∈ P.frobExitSet s P.d τ := by
        rw [P.frobExitSet_rat s P.d τ]
        exact h_pe_univ e
      have h_lp_eq (τ : P.Φ s) (e j : ℕ) : lp τ e j = (auxPrimePiRam P.d * u_κ) * l_res e j := by
        simp only [lp, l_pat, norm_iota_phi_rE_lt_one_rat P s τ, decide_true, auxPrimeClassScale,
          mul_assoc]
      have h_coup_eq (e : ℕ) :
          (coupling (P.partner s P.d) e : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)) =
            ∑ τ : P.Φ s, 𝔓.coupling τ e := by
        rw [coupling, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp [𝔓, CouplingPattern.coupling, CouplingPattern.ofSourceExits, h_exit_univ τ e]
      -- Compare coefficients via `HasSum` term-by-term.
      have h_hs1 : HasSum (fun x : ℕ × ℕ ↦
            coeff d (((auxPrimePiRam P.d * u_κ) * l_res x.1 x.2) •
              (coupling (P.partner s P.d) x.1 : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)) ^
                P.d ^ x.2))
            (coeff d Ξ_src) := by
        have h_base := hasSum_couplingSum (p := P.d) (c := Unit)
          (S := partnerExponents P.d P.d) (pr := P.partner s P.d) (l := l_res)
        have h_coeff := (WithPiTopology.hasSum_iff_hasSum_coeff.1 h_base) d
        have h_sm := h_coeff.mul_left (auxPrimePiRam P.d * u_κ)
        let eEquiv : (ℕ × ℕ) ≃ ((partnerExponents P.d P.d) × ℕ) :=
          { toFun x := (⟨x.1, h_pe_univ x.1⟩, x.2)
            invFun x := (x.1.1, x.2)
            left_inv _ := rfl
            right_inv _ := rfl }
        have h_eq := (eEquiv.hasSum_iff).2 h_sm
        refine h_eq.congr_fun fun x ↦ ?_
        simp [eEquiv, smul_eq_mul, mul_assoc]
      have h_hs2 : HasSum (fun x : ℕ × ℕ ↦
            coeff d (((auxPrimePiRam P.d * u_κ) * l_res x.1 x.2) •
              ∑ τ : P.Φ s, (𝔓.coupling τ x.1 : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)) ^
                P.d ^ x.2))
            (coeff d (𝔓.couplingSum lp)) := by
        have h_sum_r : ∀ τ : P.Φ s,
            HasSum (fun x : ℕ × ℕ ↦
              coeff d (lp τ x.1 x.2 • (𝔓.coupling τ x.1 :
                MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)) ^ P.d ^ x.2))
              (coeff d (𝔓.labelSum lp τ)) :=
          fun τ ↦ (WithPiTopology.hasSum_iff_hasSum_coeff.1 (CouplingPattern.hasSum_labelSum τ)) d
        have h_tot := hasSum_sum fun τ (_ : τ ∈ (Finset.univ : Finset (P.Φ s))) ↦ h_sum_r τ
        rw [← map_sum] at h_tot
        refine h_tot.congr_fun fun x ↦ ?_
        simp only [h_lp_eq, coeff_smul, map_sum, Finset.mul_sum]
      have h_diff := h_hs1.sub h_hs2
      rw [← map_sub] at h_diff
      refine dvd_of_hasSum h_diff fun x ↦ ?_
      rw [← map_sub, ← smul_sub, coeff_smul, h_coup_eq x.1]
      have h_frob := dvd_sum_pow_prime_pow_sub_sum_pow P.d_prime Finset.univ
        (fun τ : P.Φ s ↦ (𝔓.coupling τ x.1 : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d))) x.2
      have h_frob_C : C (P.d : valRingCp P.d) ∣
          (∑ τ : P.Φ s, (𝔓.coupling τ x.1 : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d))) ^ P.d ^ x.2 -
            ∑ τ : P.Φ s, (𝔓.coupling τ x.1 : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)) ^ P.d ^ x.2 := by
        simpa [map_natCast] using h_frob
      exact dvd_mul_of_dvd_right (C_dvd_iff_forall_dvd_coeff.1 h_frob_C d) _
    exact HasPatternForm.of_dvd_sub (π := (P.d : valRingCp P.d))
      (norm_auxPrimeCommonKappa_mul_p P.d).le hΞ_zero h_dvd_sub h_rescale_eq
  · -- `HasClearedTorsionFactors`
    intro γ m hm hlat
    let W : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
    have hm_ne : m ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.coprime_zero_right] at hm
      exact P.d_prime.ne_one hm
    have hM_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
    have hδM : (m : 𝓞 P.F) * star (m : 𝓞 P.F) = ((m ^ 2 : ℕ) : 𝓞 P.F) := by
      simp [sq]
    have hx : ∀ (i : Unit) (w : FinPlace (P.E s)), ↑P.d ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
          (algebraMap P.F (P.E s) ((m : 𝓞 P.F) : P.F)) * finiteImage γ i)) ≤ 1 := by
      intro i w _
      have h_std : finiteImage (m • γ) ∈ stdLattice (P.E s) Unit := mem_idealLattice.1 hlat
      have h_eq :
          algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) ((m : 𝓞 P.F) : P.F)) *
            finiteImage γ i = finiteImage (m • γ) i := by
        simp [finiteImage, nsmul_eq_mul, map_mul, mul_left_comm]
      rw [h_eq]
      have h_int : finiteImage (m • γ) i ∈ Ô (P.E s) := h_std i
      exact (mem_Ô.1 h_int) w
    obtain ⟨H, hH⟩ := Parameters.exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul W (p := P.d)
      (δ := (m : 𝓞 P.F)) (M := m ^ 2) hM_ne hδM hp_not_dvd hx
    obtain ⟨ζc, hζc_fin, h_fin⟩ := W.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (finiteImage γ)
    obtain ⟨k_ord, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.1 hζc_fin
    have hζc_ne : ζc ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hk_pos.ne'] at hk_pow
      exact zero_ne_one hk_pow
    have hζc_norm : ‖(ιₚ ζc : ℂ_[P.d])‖ = 1 := (ιₚ.isOfFinOrder hζc_fin).norm_eq_one
    have hζc_inv_norm : ‖(ιₚ ζc⁻¹ : ℂ_[P.d])‖ = 1 := by
      rw [map_inv₀, norm_inv, hζc_norm, inv_one]
    let c_inv : valRingCp P.d := ⟨ιₚ ζc⁻¹, hζc_inv_norm.le⟩
    let H_tot : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d] :=
      (c_inv : ℂ_[P.d]) •
        (H.map (valRingCp P.d).subtype).subst
          (fun y : P.Φ s × Unit ↦ MvPowerSeries.rename (fun τ' ↦ (τ', ()))
            ((P.ratCoordSeries s y.1).map ιₚ))
    refine ⟨H_tot, ?_, ?_⟩
    · -- `H_tot.rescale (fun _ ↦ ϖ) ∈ seriesToCp.range`
      let μ_coord : P.Φ s × Unit → P.Φ s × Unit → valRingCp P.d := fun y x ↦
        ⟨ιₚ (P.periodFactor s * conj (Φ x.1 (P.ζ s ^ (Fintype.equivFin (P.Φ s) y.1).val))), by
          change ‖(ιₚ (P.periodFactor s *
            conj (Φ x.1 (P.ζ s ^ (Fintype.equivFin (P.Φ s) y.1).val))) : ℂ_[P.d])‖ ≤ 1
          rw [map_mul, norm_mul, h_pf_norm, one_mul]
          have h_fin_z : IsOfFinOrder (conj (Φ x.1 (P.ζ s ^ (Fintype.equivFin (P.Φ s) y.1).val))) :=
            isOfFinOrder_iff_pow_eq_one.2 ⟨P.q₁ s, NeZero.pos (P.q₁ s), by
              rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul,
                (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, one_pow, map_one, map_one]⟩
          exact (ιₚ.isOfFinOrder h_fin_z).norm_eq_one.le⟩
      have h_coord_eq (y : P.Φ s × Unit) :
          MvPowerSeries.rename (fun τ' : P.Φ s ↦ (τ', ())) ((P.ratCoordSeries s y.1).map ιₚ) =
            (taylorVia ιₚ P.cmCurve.translatedY).subst
              (linearSeries fun x : P.Φ s × Unit ↦ (μ_coord y x : ℂ_[P.d])) := by
        rw [Parameters.ratCoordSeries,
          rename_map_powerSeries_subst_linearSeries ιₚ (taylorAtZero P.cmCurve.translatedY)]
      have h_mem_ring :
          H_tot ∈ P.cmCurve.multiSeriesRing (fun y x ↦ (μ_coord y x : ℂ_[P.d])) := by
        refine P.cmCurve.mem_multiSeriesRing_iff.2 ⟨c_inv • H, ?_⟩
        simp only [H_tot, h_coord_eq]
        rw [seriesToCp_smul, MvPowerSeries.subst_smul (P.cmCurve.hasSubst_translatedY_subst _)]
      exact P.cmCurve.rescale_mem_range_of_mem_multiSeriesRing hϖ.le h_mem_ring
    · -- Factorization identity
      have h_rho_eq :
          W.ϱ (finVec (finiteImage γ)) (M.a • W.vacElem) =
            ζc⁻¹ • (P.vacuumScale s • W.finHeisenbergOp (finiteImage γ) W.vacElem) := by
        have h1 : W.finHeisenbergOp (finiteImage γ) W.vacElem =
            ζc • W.ϱ (finVec (finiteImage γ)) W.vacElem := by
          simp only [h_fin, _root_.smul_apply]
        rw [ha, map_smul, h1, smul_smul, smul_smul, mul_comm ζc⁻¹, mul_assoc,
          inv_mul_cancel₀ hζc_ne, mul_one]
      have h_scale_eq :
          (fun τ : P.Φ s ↦
            Φ τ (algebraMap P.F (P.E s) ((star (m : 𝓞 P.F) : 𝓞 P.F) : P.F)) * P.jetScale s) =
          fun _ ↦ (m : ℂ) * P.jetScale s := by
        ext τ; simp
      rw [h_scale_eq, Fintype.card_unit, pow_one, Fintype.prod_unique] at hH
      have h_rescale_one (F : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]) :
          F.rescale (fun _ : P.Φ s × Unit ↦ (1 : ℂ_[P.d])) = F := by
        ext α; simp [MvPowerSeries.coeff_rescale]
      have h_map_smul (c : ℂ) (F : MvPowerSeries (P.Φ s × Unit) ℂ) :
          (c • F).map ιₚ = (ιₚ c : ℂ_[P.d]) • F.map ιₚ := by
        rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C]
      dsimp only
      rw [h_rescale_one, h_rho_eq, map_smul, h_map_smul, map_smul, hH]
      simp only [H_tot, u, c_inv, PUnit.default_eq_unit, mul_smul_comm]

end ERH

end
