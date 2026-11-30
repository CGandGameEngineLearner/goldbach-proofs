import New.Reduction.PhysicalAuxiliaryRamifiedMultiplication
import Lib.GroupScheme.Tate.DefectWeight

/-! # The quadratic coefficients of the ramified multiplication quotient -/

noncomputable section

open New New.MarkedFrame New.Variety NumberField MvPowerSeries
open scoped Classical

namespace ERH.JointStageRealization

section Jets

variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]

omit [Fintype I] in
theorem deriv_exp_series {f : MvPowerSeries I ℂ_[p]} (h : constantCoeff f = 0) (i : I) :
    pderiv i (expSubst f) = expSubst f * pderiv i f := by
  have hs : PowerSeries.HasSubst f := .of_constantCoeff_zero h
  have chain : pderiv i ((PowerSeries.exp ℂ_[p]).subst f) =
      (PowerSeries.derivative (PowerSeries.exp ℂ_[p])).subst f * pderiv i f := by
    simp [PowerSeries.subst, New.pderiv_subst, hs.const, ← PowerSeries.derivative.eq_def]
  simpa only [PowerSeries.derivative_exp] using chain

private theorem first_jet_subst {T : I → MvPowerSeries I ℂ_[p]}
    (t₀ : ∀ j, constantCoeff (T j) = 0)
    (t₁ : ∀ i j, constantCoeff (pderiv i (T j)) = if j = i then 1 else 0)
    (G : MvPowerSeries I ℂ_[p]) (i : I) :
    constantCoeff (pderiv i (G.subst T)) = constantCoeff (pderiv i G) := by
  rw [New.pderiv_subst (hasSubst_of_constantCoeff_zero t₀), map_sum]
  simp [map_mul, Cubical.constantCoeff_subst_of_zero t₀, t₁]

/-- At a critical point the second differential is invariant under any strict formal change
of variables, including one whose higher coefficients have denominators. -/
private theorem second_jet_subst {T : I → MvPowerSeries I ℂ_[p]}
    (t₀ : ∀ j, constantCoeff (T j) = 0)
    (t₁ : ∀ i j, constantCoeff (pderiv i (T j)) = if j = i then 1 else 0)
    (G : MvPowerSeries I ℂ_[p]) (hG : ∀ i, constantCoeff (pderiv i G) = 0) (i j : I) :
    constantCoeff (pderiv j (pderiv i (G.subst T))) = constantCoeff (pderiv j (pderiv i G)) := by
  rw [New.pderiv_subst (hasSubst_of_constantCoeff_zero t₀), map_sum, map_sum]
  simp [Derivation.leibniz, map_add, map_mul, Cubical.constantCoeff_subst_of_zero t₀,
    first_jet_subst t₀ t₁, hG, t₁]

private theorem norm_second_jet_of_integral_exp
    {T Z : I → MvPowerSeries I ℂ_[p]}
    (t₀ : ∀ j, constantCoeff (T j) = 0) (z₀ : ∀ j, constantCoeff (Z j) = 0)
    (strict : ∀ j (d : I →₀ ℕ), d.degree ≤ 1 → coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[p]))
    (zt : ∀ j, (Z j).subst T = MvPowerSeries.X j)
    {G : MvPowerSeries I ℂ_[p]} (hG : constantCoeff G = 0)
    (h₁ : ∀ i, constantCoeff (pderiv i G) = 0)
    (hint : (expSubst G).subst Z ∈ seriesToCp.range) (i j : I) :
    ‖constantCoeff (pderiv j (pderiv i G))‖ ≤ 1 := by
  obtain ⟨H, hH⟩ := hint
  have rep : (seriesToCp H).subst T = expSubst G := by
    rw [hH, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero z₀) (hasSubst_of_constantCoeff_zero t₀),
      show (fun j ↦ (Z j).subst T) = MvPowerSeries.X from funext zt, MvPowerSeries.subst_self, id_eq]
  have jac (i j : I) : constantCoeff (pderiv i (T j)) = if j = i then 1 else 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add]
    rw [strict _ _ (by simp), coeff_X]
    simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), eq_comm]
  have exp₀ : constantCoeff (expSubst G) = 1 := by
    rw [expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hG]
    simp
  have hH₁ (i) : constantCoeff (pderiv i (seriesToCp H)) = 0 := by
    rw [← first_jet_subst t₀ jac, rep, deriv_exp_series hG, map_mul, h₁, mul_zero]
  have h2 := second_jet_subst t₀ jac (seriesToCp H) hH₁ i j
  rw [rep, deriv_exp_series hG, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h₁ i, exp₀] at h2
  simp only [zero_mul, one_mul, add_zero] at h2
  rw [h2]
  change ‖constantCoeff (pderiv j (pderiv i ((MvPowerSeries.map _) H)))‖ ≤ 1
  rw [← New.map_pderiv, ← New.map_pderiv, constantCoeff_map]
  exact (constantCoeff (pderiv j (pderiv i H))).property

end Jets

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The diagonal Rosati comparison tested on the degree-two differential of the normalized
physical frame. Adding the comparisons for b and −b removes the first differential before
the change of formal coordinates. -/
theorem physicalAuxiliaryRosatiQuadratic (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (b : 𝓞 (P.E s)) (i j : P.Φ s) :
    let R := (JointStageRealization.exists_physical P s).choose
    let L := mvLogOf (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let χ (i : P.Φ s) (b : 𝓞 (P.E s)) := ιₚ (Φ i (b : P.E s))
    let δ := b * star b
    ‖(2 * χ i b * χ j b - χ i δ - χ j δ) * constantCoeff (pderiv j (pderiv i L))‖ ≤ 1 := by
  intro R L χ δ
  obtain ⟨T,Z,J,t₀,z₀,t₁,_,zt,_,_,_,U₁,cmp,_⟩ := physicalAuxiliaryCMComparison P s
  have hL : constantCoeff L = 0 := constantCoeff_mvLogOf U₁
  let A (b : 𝓞 (P.E s)) := rescale (fun l ↦ χ l b) L
  let G (b : 𝓞 (P.E s)) := (2 : ℂ_[P.d]) • A b - (A (b * star b + 1) - A (b * star b) - L)
  have G₀ (b) : constantCoeff (G b) = 0 := by simp [G,A,New.Raynaud.constantCoeff_rescale_mv,hL]
  have χadd (i : P.Φ s) (c d : 𝓞 (P.E s)) : χ i (c + d) = χ i c + χ i d := by simp [χ]
  have χneg (i : P.Φ s) (c : 𝓞 (P.E s)) : χ i (-c) = -χ i c := by simp [χ]
  have χone (i : P.Φ s) : χ i 1 = 1 := by simp [χ]
  have first (r : P.Φ s) : constantCoeff (pderiv r (G b + G (-b))) = 0 := by
    simp only [G,A,map_add,map_sub,Derivation.map_smul,constantCoeff_smul,pderiv_rescale,
      New.Raynaud.constantCoeff_rescale_mv,star_neg,neg_mul_neg, χadd, χneg, χone, smul_eq_mul]
    ring
  have both : (expSubst (G b + G (-b))).subst Z ∈ seriesToCp.range := by
    rw [expSubst_add _ (G₀ b) (G₀ (-b)), ← coe_substAlgHom (hasSubst_of_constantCoeff_zero z₀), map_mul]
    simpa only [coe_substAlgHom] using mul_mem (cmp b) (cmp (-b))
  have Q := norm_second_jet_of_integral_exp t₀ z₀ t₁ zt (by simp [G₀]) first both i j
  have h2 : constantCoeff (pderiv j (pderiv i (G b + G (-b)))) =
      2 * ((2 * χ i b * χ j b - χ i δ - χ j δ) * constantCoeff (pderiv j (pderiv i L))) := by
    simp only [G,A,δ,map_add,map_sub,Derivation.map_smul,constantCoeff_smul,pderiv_rescale,
      New.Raynaud.constantCoeff_rescale_mv,star_neg,neg_mul_neg, χadd, χneg, χone, smul_eq_mul]
    ring
  have hp : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
    (by have := AuxPrimeRamified.three_le_d P; omega)
  have hnorm : ‖(2 : ℂ_[P.d])‖ = 1 := hp.norm_natCast_eq_one _
  rwa [h2, norm_mul, hnorm, one_mul] at Q

private theorem norm_ramified_pair_zeta (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (i j : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true)
    (hne : j ≠ AuxPrimeMarked.ramBlockPermM P s i) :
    ‖ιₚ (Φ i.val (P.ζ s)) * ιₚ (Φ j.val (P.ζ s)) - 1‖ = 1 := by
  let a := (P.placeCoord s i.val : ZMod (P.q₁ s))
  let b := (P.placeCoord s j.val : ZMod (P.q₁ s))
  let ζ : ℂ_[P.d] := ιₚ (P.zetaC s)
  have hz : IsPrimitiveRoot ζ (P.q₁ s) := (P.isPrimitiveRoot_zetaC s).map_of_injective ιₚ.injective
  have hr (l : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
      ‖ιₚ (Φ l.val (P.rE s))‖ < 1 := by simpa only [AuxPrimeMarked.ramBlock, decide_eq_true_eq] using l.property
  have cop := (P.coprime_q₁_d s).symm
  have hne' : ζ ^ (a.val + b.val) ≠ 1 := by
    intro h
    have hd := hz.dvd_of_pow_eq_one _ h
    have hab : a + b = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
    apply hne
    apply Subtype.ext
    apply P.placeRow_placeCoord_injective s
    apply Prod.ext
    · exact AuxPrimeRamified.placeRow_eq_of_ram P s (hr j) (hr (AuxPrimeMarked.ramBlockPermM P s i))
    · apply Units.ext
      rw [AuxPrimeMarked.ramBlockPermM_val, P.placeCoord_partner s cop]
      change b = -(P.d : ZMod (P.q₁ s)) ^ 0 * a
      simpa using (eq_neg_of_add_eq_zero_right hab)
  have hu := Tate.DefectWeight.norm_one_sub_pow_eq_one hz (cop.norm_natCast_eq_one _) hne'
  rw [P.phi_zeta_eq_zetaC_pow s, P.phi_zeta_eq_zetaC_pow s, map_pow, map_pow, ← pow_add, norm_sub_rev]
  exact hu

/-- For every ramified pair the Hessian of the physical log frame has denominator at most π.
Away from the conjugate partner its coefficients are already integral. -/
theorem physicalRamifiedHessian (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (i j : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
    let R := (JointStageRealization.exists_physical P s).choose
    let L := mvLogOf (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let h := constantCoeff (pderiv j.val (pderiv i.val L))
    ‖AuxPrimeRamified.ramPi P s * h‖ ≤ 1 ∧ (j ≠ AuxPrimeMarked.ramBlockPermM P s i → ‖h‖ ≤ 1) := by
  intro R L h
  let π := AuxPrimeRamified.ramPi P s
  let χ (l : P.Φ s) : 𝓞 (P.E s) →+* ℂ_[P.d] :=
    (ιₚ.comp (Φ l)).comp (algebraMap (𝓞 (P.E s)) (P.E s))
  have hcmp (b : 𝓞 (P.E s)) :
      ‖(2 * χ i.val b * χ j.val b - χ i.val (b * star b) - χ j.val (b * star b)) * h‖ ≤ 1 :=
    physicalAuxiliaryRosatiQuadratic P s b i.val j.val
  have hb (x : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) : χ x.val (P.rEInt s) = π := by
    change ιₚ (Φ x.val (P.rEInt s : P.E s)) = _
    rw [P.coe_rEInt]
    exact (AuxPrimeRamified.ramPi_eq P s ⟨x.val, by simpa only [AuxPrimeMarked.ramBlock,decide_eq_true_eq] using x.property⟩).symm
  have hp : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
    (by have := AuxPrimeRamified.three_le_d P; omega)
  have two : ‖(2 : ℂ_[P.d])‖ = 1 := hp.norm_natCast_eq_one _
  constructor
  · have he := hcmp (1 + P.rEInt s)
    simp only [star_add,star_one,P.star_rEInt,map_mul,map_add,map_one,map_neg,hb] at he
    have comb : (2 * (1 + π) * (1 + π) - (1 + π) * (1 + -π) - (1 + π) * (1 + -π)) * h =
        (2 : ℂ_[P.d]) * 2 * (1 + π) * (π * h) := by ring
    have lt₁ : ‖π‖ < 1 := by
      rw [AuxPrimeRamified.norm_ramPi]
      exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast P.d_prime.one_lt) (by norm_num)
    have plus : ‖1 + π‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using lt₁.ne'), norm_one, max_eq_left lt₁.le]
    rwa [comb, norm_mul, norm_mul, norm_mul, two,plus, one_mul,one_mul,one_mul] at he
  · intro hne
    have he := hcmp (P.zetaInt s)
    have normζ : P.zetaInt s * star (P.zetaInt s) = 1 := by
      simpa [mul_comm] using P.star_zetaInt_pow_mul_zetaInt_pow_eq_one (s := s) 1
    rw [normζ,map_one,map_one] at he
    have factor (x y : ℂ_[P.d]) : 2 * x * y - 1 - 1 = 2 * (x*y-1) := by ring
    have sep : ‖χ i.val (P.zetaInt s) * χ j.val (P.zetaInt s) - 1‖ = 1 := by
      change ‖ιₚ (Φ i.val (P.zetaInt s : P.E s)) * ιₚ (Φ j.val (P.zetaInt s : P.E s)) - 1‖ = 1
      simpa using norm_ramified_pair_zeta P s i j hne
    rwa [factor, norm_mul, norm_mul, two,sep, one_mul,one_mul] at he

private theorem strictJacobian {I : Type} {p : ℕ} [Fact p.Prime]
    {T : I → MvPowerSeries I ℂ_[p]}
    (strict : ∀ j (d : I →₀ ℕ), d.degree ≤ 1 →
      coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries I ℂ_[p])) (i j : I) :
    constantCoeff (pderiv i (T j)) = if j = i then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add]
  rw [strict _ _ (by simp), coeff_X]
  simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), eq_comm]

/-- The inverse strict chart also has the identity as its tangent map. -/
theorem strictInverseJacobian {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    {T Z : I → MvPowerSeries I ℂ_[p]} (t₀ : ∀ j, constantCoeff (T j) = 0)
    (t₁ : ∀ j (d : I →₀ ℕ), d.degree ≤ 1 →
      coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries I ℂ_[p]))
    (zt : ∀ j, (Z j).subst T = MvPowerSeries.X j) (i j : I) :
    constantCoeff (pderiv i (Z j)) = if j = i then 1 else 0 := by
  rw [← first_jet_subst t₀ (strictJacobian t₁),zt]
  simp [pderiv_X,Pi.single_apply,eq_comm]

/-- Doubling bounds the first differential of the same normalized physical unit at the
auxiliary prime. The factor on this differential is −4, a unit. -/
theorem physicalAuxiliaryLogLinear (P : Parameters k) (s : ℕ) [PadicPlace P.d] (i : P.Φ s) :
    let R := (JointStageRealization.exists_physical P s).choose
    let L := mvLogOf (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    ‖constantCoeff (pderiv i L)‖ ≤ 1 := by
  intro R L
  obtain ⟨T,Z,J,t₀,z₀,t₁,_,zt,_,_,_,U₁,_,nat⟩ := physicalAuxiliaryCMComparison P s
  let D := (2 : ℂ_[P.d]) • (rescale (fun _ : P.Φ s ↦ (2 : ℂ_[P.d])) L - (2 : ℂ_[P.d])^2 • L)
  obtain ⟨H,hH⟩ := nat 2
  have scal (j : P.Φ s) (n : ℕ) :
      ιₚ (Φ j ((n : 𝓞 (P.E s)) : P.E s)) = (n : ℂ_[P.d]) := by simp
  have twoImage (j : P.Φ s) : ιₚ (Φ j ((2 : 𝓞 (P.E s)) : P.E s)) = (2 : ℂ_[P.d]) := scal j 2
  have hH' : seriesToCp H = (expSubst D).subst Z := by
    simpa only [D, L, R, Nat.cast_pow, Nat.cast_ofNat, twoImage] using hH
  have rep : (seriesToCp H).subst T = expSubst D := by
    rw [hH', subst_comp_subst_apply (hasSubst_of_constantCoeff_zero z₀) (hasSubst_of_constantCoeff_zero t₀),
      show (fun j ↦ (Z j).subst T) = MvPowerSeries.X from funext zt, MvPowerSeries.subst_self, id_eq]
  have hL : constantCoeff L = 0 := constantCoeff_mvLogOf U₁
  have hD : constantCoeff D = 0 := by simp [D,New.Raynaud.constantCoeff_rescale_mv,hL]
  have exp₀ : constantCoeff (expSubst D) = 1 := by
    rw [expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hD]
    simp
  have bound : ‖constantCoeff (pderiv i ((seriesToCp H).subst T))‖ ≤ 1 := by
    rw [first_jet_subst t₀ (strictJacobian t₁)]
    change ‖constantCoeff (pderiv i (MvPowerSeries.map _ H))‖ ≤ 1
    rw [← New.map_pderiv, constantCoeff_map]
    exact (constantCoeff (pderiv i H)).property
  rw [rep, deriv_exp_series hD, map_mul, exp₀, one_mul] at bound
  have heq : constantCoeff (pderiv i D) = -(2 : ℂ_[P.d])^2 * constantCoeff (pderiv i L) := by
    simp only [D, Derivation.map_smul, map_sub, pderiv_rescale, constantCoeff_smul,
      New.Raynaud.constantCoeff_rescale_mv, smul_eq_mul]
    ring
  have hp : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
    (by have := AuxPrimeRamified.three_le_d P; omega)
  rwa [heq,norm_mul,norm_neg,norm_pow,show ‖(2 : ℂ_[P.d])‖ = 1 from hp.norm_natCast_eq_one _,
    one_pow,one_mul] at bound

/-- The first and second differentials of the ramified multiplication unit in Lie coordinates.
At a nonpartner the quadratic coefficient is divisible by π². At the partner it is divisible
by π. These bounds use the actual sign, π² = −q, and the actual axis readings. -/
theorem physicalRamifiedMultiplicationJets (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (i j : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
    let R := (JointStageRealization.exists_physical P s).choose
    let L := mvLogOf (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let F := rescale (fun l ↦ if ‖ιₚ (Φ l (P.rE s))‖ < 1 then 1 else 0) L
    let π := AuxPrimeRamified.ramPi P s
    let q := AuxPrimeRamified.ramQ P s
    let E := expSubst (q • F - rescale (fun _ ↦ π) F)
    ‖constantCoeff (pderiv i.val E)‖ ≤ ‖π‖ ∧
      ‖constantCoeff (pderiv j.val (pderiv i.val E))‖ ≤ ‖π‖ ∧
      (j ≠ AuxPrimeMarked.ramBlockPermM P s i →
        ‖constantCoeff (pderiv j.val (pderiv i.val E))‖ ≤ ‖q‖) := by
  intro R L F π q E
  let V := q • F - rescale (fun _ ↦ π) F
  have hL : constantCoeff L = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,one,_,_⟩ := physicalAuxiliaryCMComparison P s
    exact constantCoeff_mvLogOf one
  have hV : constantCoeff V = 0 := by simp [V,F,hL,New.Raynaud.constantCoeff_rescale_mv]
  have exp₀ : constantCoeff E = 1 := by
    rw [show E = expSubst V from rfl, expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hV]
    simp
  have ram (a : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
      ‖ιₚ (Φ a.val (P.rE s))‖ < 1 := by simpa [AuxPrimeMarked.ramBlock] using a.property
  have lin (a : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
      constantCoeff (pderiv a.val V) = (q - π) * constantCoeff (pderiv a.val L) := by
    simp only [V,F,map_sub,Derivation.map_smul,pderiv_rescale,constantCoeff_smul,
      New.Raynaud.constantCoeff_rescale_mv,ite_eq_left (ram a),one_smul,smul_eq_mul]
    ring
  have sq : π ^ 2 = -q := AuxPrimeRamified.ramPi_sq P s
  have hq : ‖q‖ = ‖π‖ * ‖π‖ := by rw [← norm_neg q, ← sq, norm_pow, pow_two]
  have lt₁ : ‖π‖ ≤ 1 := by
    rw [AuxPrimeRamified.norm_ramPi]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast P.d_prime.one_le) (by norm_num)
  have diff : ‖q - π‖ ≤ ‖π‖ := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq ▸ mul_le_of_le_one_right (norm_nonneg _) lt₁) (norm_neg π).le)
  have coef1 (a : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
      ‖constantCoeff (pderiv a.val V)‖ ≤ ‖π‖ := by
    rw [lin,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (physicalAuxiliaryLogLinear P s a.val)).trans diff
  have jet₁ (a : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
      constantCoeff (pderiv a.val E) = constantCoeff (pderiv a.val V) := by
    change constantCoeff (pderiv a.val (expSubst V)) = _
    rw [deriv_exp_series hV,map_mul,show constantCoeff (expSubst V) = 1 from exp₀,one_mul]
  let H := constantCoeff (pderiv j.val (pderiv i.val L))
  have quad : constantCoeff (pderiv j.val (pderiv i.val V)) = (2*q) * H := by
    simp only [V,F,H,map_sub,Derivation.map_smul,pderiv_rescale,constantCoeff_smul,
      New.Raynaud.constantCoeff_rescale_mv,ite_eq_left (ram i),ite_eq_left (ram j),one_smul,smul_eq_mul]
    linear_combination -H * sq
  have jet₂ : constantCoeff (pderiv j.val (pderiv i.val E)) =
      constantCoeff (pderiv i.val V) * constantCoeff (pderiv j.val V) + (2*q) * H := by
    change constantCoeff (pderiv j.val (pderiv i.val (expSubst V))) = _
    rw [deriv_exp_series hV, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      show constantCoeff (expSubst V) = 1 from exp₀,one_mul,quad,
      show constantCoeff (pderiv j.val (expSubst V)) = _ from jet₁ j]
    ring
  have cross : ‖constantCoeff (pderiv i.val V) * constantCoeff (pderiv j.val V)‖ ≤ ‖q‖ := by
    rw [norm_mul,hq]
    exact mul_le_mul (coef1 i) (coef1 j) (norm_nonneg _) (norm_nonneg _)
  have two : ‖(2 : ℂ_[P.d])‖ ≤ 1 := by exact (show ‖((2 : valRingCp P.d) : ℂ_[P.d])‖ ≤ 1 from (2 : valRingCp P.d).property)
  obtain ⟨all,off⟩ := physicalRamifiedHessian P s i j
  rw [jet₁,jet₂]
  refine ⟨coef1 i, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (cross.trans (hq ▸ mul_le_of_le_one_right (norm_nonneg _) lt₁)) ?_), fun hne ↦
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le cross ?_)⟩
  · rw [norm_mul,norm_mul,hq,mul_assoc, mul_assoc, ← norm_mul π H]
    exact (mul_le_of_le_one_left (by positivity) two).trans
      (mul_le_of_le_one_right (norm_nonneg _) all)
  · rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (off hne)).trans
      (mul_le_of_le_one_left (norm_nonneg _) two)


/-- An odd strict change of formal parameters does not change the Hessian at the origin,
even for a function with nonzero first differential. -/
theorem secondJet_subst_of_odd {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    {T : I → MvPowerSeries I ℂ_[p]} (t₀ : ∀ j, constantCoeff (T j) = 0)
    (t₁ : ∀ j (d : I →₀ ℕ), d.degree ≤ 1 →
      coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries I ℂ_[p]))
    (neg : ∀ j, rescale (fun _ ↦ (-1 : ℂ_[p])) (T j) = -(T j))
    (H : MvPowerSeries I ℂ_[p]) (i j : I) :
    constantCoeff (pderiv j (pderiv i (H.subst T))) = constantCoeff (pderiv j (pderiv i H)) := by
  have t₂ (r) : constantCoeff (pderiv j (pderiv i (T r))) = 0 := by
    have h := congrArg (fun f ↦ constantCoeff (pderiv j (pderiv i f))) (neg r)
    simp only [pderiv_rescale,
      New.Raynaud.constantCoeff_rescale_mv,map_neg,neg_one_smul,neg_neg] at h
    linear_combination h / 2
  rw [New.pderiv_subst (hasSubst_of_constantCoeff_zero t₀),map_sum,map_sum]
  simp [Derivation.leibniz,map_add,map_mul,Cubical.constantCoeff_subst_of_zero t₀,
    first_jet_subst t₀ (strictJacobian t₁),t₂,strictJacobian t₁]

/-- In an odd strict separation of the ramified chart the unscaled multiplication unit
has norm at most the norm of q on every quadratic coefficient away from the partner. -/
theorem physicalRamifiedNonpartnerCoefficient (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    {T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]} (t₀ : ∀ j, constantCoeff (T j) = 0)
    (t₁ : ∀ j (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T j) = coeff d (MvPowerSeries.X j : MvPowerSeries _ ℂ_[P.d]))
    (neg : ∀ j, rescale (fun _ ↦ (-1 : ℂ_[P.d])) (T j) = -(T j))
    {H : MvPowerSeries (P.Φ s) ℂ_[P.d]} :
    let R := (JointStageRealization.exists_physical P s).choose
    let L := mvLogOf (R.model.U.map (ιₚ.comp R.model.K.val.toRingHom))
    let F := rescale (fun l ↦ if ‖ιₚ (Φ l (P.rE s))‖ < 1 then 1 else 0) L
    let E := expSubst (AuxPrimeRamified.ramQ P s • F - rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) F)
    H.subst T = E → ∀ i j : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
      j ≠ AuxPrimeMarked.ramBlockPermM P s i →
      ‖coeff (Finsupp.single i.val 1 + Finsupp.single j.val 1) H‖ ≤ ‖AuxPrimeRamified.ramQ P s‖ := by
  intro R L F E h i j ne
  have bound := (physicalRamifiedMultiplicationJets P s i j).2.2 ne
  change ‖constantCoeff (pderiv j.val (pderiv i.val E))‖ ≤ _ at bound
  rw [← h,secondJet_subst_of_odd t₀ t₁ neg,← coeff_zero_eq_constantCoeff_apply,coeff_pderiv] at bound
  simp only [Finsupp.coe_zero,Pi.zero_apply,Nat.cast_zero,zero_add,mul_one] at bound
  rw [coeff_pderiv,norm_mul,add_comm (Finsupp.single j.val 1)] at bound
  have fac : ‖(Finsupp.single j.val 1 i.val : ℕ) + (1 : ℂ_[P.d])‖ = 1 := by
    by_cases hj : i.val = j.val
    · rw [hj,Finsupp.single_eq_same]
      have odd : P.d.Coprime 2 := (Nat.coprime_primes P.d_prime Nat.prime_two).2
        (by have := AuxPrimeRamified.three_le_d P; omega)
      convert odd.norm_natCast_eq_one ℂ_[P.d] using 2
      norm_num
    · simp [hj]
  simpa only [fac,mul_one] using bound

end ERH.JointStageRealization
