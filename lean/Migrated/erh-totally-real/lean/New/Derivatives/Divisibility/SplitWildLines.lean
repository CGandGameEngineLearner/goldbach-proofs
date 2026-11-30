import New.Derivatives.Divisibility.SplitWildExitFraction
import New.Derivatives.Vacuum.RankOneMarkedTranslates
import New.UpperBound.Kernels.ThetaLiftGauge

/-! # Fixed-support Cartier radii and the translated marked line -/

noncomputable section

open New NumberField InfinitePlace Fintype Space MvPowerSeries

namespace ERH

/-- The physical Cartier radius at `M.s_upper`, divided by the shrinking factor `a` before the
certificate shrinks the disc. -/
noncomputable def ThetaModel.splitWildUpperRadius
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (_M : ThetaModel P s) (a : ℂ_[p]) (τ : P.Φ s) :
    ℂ_[p] :=
  (P.exists_splitWildPartnerScale s p τ).choose / a

/-- The normalized unit of the given theta model, at the radii dictated by the endpoint
weights. Only the geometric certificate at those radii is required to form the model. -/
noncomputable def ThetaModel.splitWildEndpointModel
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (a : ℂ_[p]) (ha : a ≠ 0) (ha₁ : ‖a‖ ≤ 1)
    (cert : SplitWildCert p
      (((MvPowerSeries.constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom)) (M.splitWildUpperRadius a)
      (-Real.logb p ‖a‖)) : SplitWildThetaModel (P.E s) p := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let G (τ : P.Φ s) : ℝ := P.splitWildPartnerGain s p τ - Real.logb p ‖a‖
  refine M.splitWildModel p (M.splitWildUpperRadius a) G (fun τ ↦ ?_)
    (-Real.logb p ‖a‖) (neg_nonneg.2 ?_) cert
  · have he : -(1 / ((p : ℝ) - 1) - G τ) =
        (-(1 / ((p : ℝ) - 1) - P.splitWildPartnerGain s p τ)) - Real.logb p ‖a‖ := by
      dsimp only [G]
      ring
    rw [he, Real.rpow_sub (zero_lt_one.trans hp₁),
      Real.rpow_logb (zero_lt_one.trans hp₁) hp₁.ne' (norm_pos_iff.2 ha)]
    simp only [splitWildUpperRadius, norm_div,
      (P.exists_splitWildPartnerScale s p τ).choose_spec]
  · rw [Real.logb]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) ha₁)
      (Real.log_nonneg hp₁.le)

/-- Divide the actual translated normalized line section by the normalized formal theta
unit. Its constant coefficient is one, so this prefactor is defined at every reading. -/
noncomputable def ThetaModel.splitWildLinePrefactor
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (M : ThetaModel P s) (x : 𝔸f (P.E s)) :
    MvPowerSeries (P.Φ s × Unit) ℂ_[p] :=
  let V := stdSpace (P.E s) Unit
  let θ := (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)
  (V.jetSeriesPi M.s_upper (V.ϱ (finVec fun _ : Unit ↦ x) (M.a • V.vacElem))).map ιₚ *
    (rename (fun τ ↦ (τ, ())) θ).invOfUnit 1

/-- Test the prefactors of the translated marked line on the physical Cartier polydisc
at prime-to-`p` rational torsion points `γ : P.E s` (`m * γ ∈ Ô (P.E s)`, `p.Coprime m`).
Finite adelic translates follow unconditionally via
`Parameters.exists_rho_finiteImage_eq_and_coprime_mul_mem`. -/
def ThetaModel.HasSplitWildLines
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (M : ThetaModel P s) (a : ℂ_[p]) : Prop :=
  ∀ (γ : P.E s) (m : ℕ), p.Coprime m →
    finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s) →
    SplitWildPrefactorCert p (fun z ↦ M.splitWildUpperRadius a z.1)
      (M.splitWildLinePrefactor (finiteImage id γ))

private theorem rescale_rename_cell {X I : Type} [Fintype X] [Fintype I] {A : Type} [CommRing A]
    (r : X → A) (i : I) (H : MvPowerSeries (X × Unit) A) :
    rescale (fun z : X × I ↦ r z.1) (rename (fun q : X × Unit ↦ (q.1, i)) H) =
      rename (fun q : X × Unit ↦ (q.1, i)) (rescale (fun z ↦ r z.1) H) := by
  simp only [rescale_eq_subst, rename_eq_subst]
  rw [subst_comp_subst_apply (.X_comp _) (.smul_X _), subst_comp_subst_apply (.smul_X _) (.X_comp _)]
  congr 1
  funext z
  simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
    MvPowerSeries.subst_X (.X_comp _)]

/-- Integrality of the actual rank-one translated series on a marked disk
extends to every matrix standard-data generator on that disk. -/
theorem ThetaModel.generatorJet_integral_of_translatedLines
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (t : P.Φ s → ℂ_[p])
    (hline : ∀ (γ : P.E s) (m : ℕ), p.Coprime m → finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s) →
      let V := stdSpace (P.E s) Unit
      WildThetaDisc.IntegralCoeffs (((V.jetSeriesPi M.s_upper
        (V.ϱ (finVec fun _ : Unit ↦ finiteImage id γ) (M.a • V.vacElem))).map ιₚ).rescale
        (fun z ↦ t z.1)))
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    ∀ f ∈ thetaModelGenSet (p := p) P V M 1,
      WildThetaDisc.IntegralCoeffs (((V.jetSeriesPi M.s_upper f).map ιₚ).rescale (fun z ↦ t z.1)) := by
  classical
  intro V
  rintro _ ⟨x, hx, rfl⟩
  let W := stdSpace (P.E s) Unit
  let F (i : n' × n) := W.jetSeriesPi M.s_upper (W.ϱ (finVec fun _ : Unit ↦ x i) (M.a • W.vacElem))
  have hF (i : n' × n) : ((F i).map ιₚ).rescale (fun z ↦ t z.1) ∈ seriesToCp.range := by
    have hx' : (fun _ : Unit ↦ x i) ∈ Parameters.integralAfter (1 : 𝓞 (P.E s))
        (fun w : FinPlace (P.E s) ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) := fun _ w hw ↦ hx i w hw
    obtain ⟨γ, m, he, hm, hγ⟩ := Parameters.exists_rho_finiteImage_eq_and_coprime_mul_mem
      (W.finitePart.smul_mem M.a W.vacElem_mem_finitePart) hx'
    have hg := hline (γ ()) m hm (by simpa [one_mul] using hγ ())
    have he' : (fun _ : Unit ↦ finiteImage id (γ ())) = finiteImage γ := funext fun ⟨⟩ ↦ rfl
    dsimp only at hg
    rw [he', he] at hg
    exact (SplitWildPrefactorCert.direct hg).mem_range
  obtain ⟨ζ, hζ, hop⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  have heq : M.a ^ card (n' × n) • V.finHeisenbergOp x V.vacElem =
      ζ • V.ϱ (finVec x) (M.a ^ card (n' × n) • V.vacElem) := by
    rw [hop, map_smul, _root_.smul_apply, smul_comm]
  change WildThetaDisc.IntegralCoeffs (((V.jetSeriesPi M.s_upper
    (M.a ^ card (n' × n) • V.finHeisenbergOp x V.vacElem)).map ιₚ).rescale _)
  rw [heq, map_smul, MvPowerSeries.smul_eq_C_mul, map_mul, map_C, jetSeriesPi_rho_finVec_vacuum_prod,
    map_prod, map_mul, map_prod]
  have hmem : (rescale (fun z : P.Φ s × n' × n ↦ t z.1) (C (ιₚ ζ)) *
      ∏ i : n' × n, rescale (fun z ↦ t z.1) ((rename (fun z : P.Φ s × Unit ↦ (z.1,i)) (F i)).map ιₚ))
      ∈ seriesToCp.range := by
    apply seriesToCp.range.mul_mem
    · refine ⟨C (⟨ιₚ ζ, (ιₚ.isOfFinOrder hζ).norm_eq_one.le⟩ : valRingCp p), ?_⟩
      simp [seriesToCp, rescale_eq_subst]
    · apply seriesToCp.range.prod_mem
      intro i _
      rw [← rename_map, rescale_rename_cell]
      obtain ⟨L, hL⟩ := hF i
      exact ⟨rename (fun z : P.Φ s × Unit ↦ (z.1,i)) L, by rw [← hL]; exact (rename_map ..).symm⟩
  obtain ⟨G, hG⟩ := hmem
  intro d
  exact (show ‖coeff d (seriesToCp G)‖ ≤ 1 from (coeff d G).property) |> fun h ↦ hG ▸ h

/-- Assemble the row-product expansion in every matrix rank from translations of the
single marked line. The finite Heisenberg phase is a unit and is absorbed in the prefactor. -/
theorem ThetaModel.hasRowProducts_of_linePrefactors
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    (t : P.Φ s → ℂ_[p]) (gain : P.Φ s → ℝ)
    (ht : ∀ τ, ‖t τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - gain τ)))
    (Δ : ℝ) (hΔ : 0 ≤ Δ) {cert}
    (hline : ∀ (γ : P.E s) (m : ℕ), p.Coprime m →
      finiteImage id ((m : P.E s) * γ) ∈ Ô (P.E s) →
      SplitWildPrefactorCert p (fun z ↦ t z.1) (M.splitWildLinePrefactor (finiteImage id γ)))
    (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] :
    (M.splitWildModel p t gain ht Δ hΔ cert).HasRowProducts (n := n) (n' := n') M.s_upper
      (thetaModelGenSet (p := p) P ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M 1) := by
  classical
  rintro f ⟨x, hx, rfl⟩
  let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  let V₁ := stdSpace (P.E s) Unit
  let F (i : n' × n) := V₁.jetSeriesPi M.s_upper
    (V₁.ϱ (finVec fun _ : Unit ↦ x i) (M.a • V₁.vacElem))
  let θ := ((constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom)
  let cell (i : n' × n) (q : P.Φ s × Unit) := (q.1, i)
  let e := (Fintype.equivFin (n' × n)).symm
  let H (i : n' × n) := M.splitWildLinePrefactor (p := p) (x i)
  have hH (i : n' × n) :
      SplitWildPrefactorCert p (fun z ↦ t z.1) (H i) := by
    have hx_i : (fun _ : Unit ↦ x i) ∈
        Parameters.integralAfter (1 : 𝓞 (P.E s))
          (fun w : FinPlace (P.E s) ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) :=
      fun _ w hw ↦ hx i w hw
    obtain ⟨γ, m, h_rho, hm_cop, h_clear⟩ :=
      Parameters.exists_rho_finiteImage_eq_and_coprime_mul_mem
        (V₁.finitePart.smul_mem M.a V₁.vacElem_mem_finitePart) hx_i
    have h_pref_eq : H i = M.splitWildLinePrefactor (p := p) (finiteImage id (γ ())) := by
      simp only [H, splitWildLinePrefactor]
      have h_fin : (fun _ : Unit ↦ finiteImage id (γ ())) = finiteImage γ := funext fun ⟨⟩ ↦ rfl
      rw [h_fin, h_rho]
    rw [h_pref_eq]
    exact hline (γ ()) m hm_cop (by simpa [one_mul] using h_clear ())
  have hθ₀ : constantCoeff (rename (fun τ ↦ (τ, ())) θ) = 1 := by
    rw [constantCoeff_rename, show θ = (thetaModelNormU P M).map _ by rw [thetaModelNormU_eq_smul],
      constantCoeff_map, constantCoeff_thetaModelNormU, map_one]
  have hF (i : n' × n) : (F i).map ιₚ = rename (fun τ ↦ (τ, ())) θ * H i := by
    dsimp only [H, splitWildLinePrefactor]
    rw [thetaModelNormU_eq_smul]
    change _ = _ * ((F i).map ιₚ * _)
    rw [mul_left_comm, mul_invOfUnit _ 1 hθ₀, mul_one]
  obtain ⟨ζ, hζ, hop⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  let μ (j : Fin (card (n' × n))) (z : P.Φ s × n' × n) : valRingCp p :=
    if z.2 = e j then 1 else 0
  let pref := C (ιₚ ζ) * ∏ i : n' × n, rename (cell i) (H i)
  refine ⟨card (n' × n), μ, fun _ ↦ 1, pref, .direct ?_, ?_⟩
  · have hmem : pref.rescale (fun z ↦ t z.1) ∈ seriesToCp.range := by
      unfold pref
      rw [map_mul, map_prod,
        show rescale (fun z : P.Φ s × n' × n ↦ t z.1) (C (ιₚ ζ)) = C (ιₚ ζ) by
          rw [rescale_eq_subst, subst_C]]
      apply seriesToCp.range.mul_mem
      · exact ⟨C (⟨ιₚ ζ, (ιₚ.isOfFinOrder hζ).norm_eq_one.le⟩ : valRingCp p), by simp [seriesToCp]⟩
      · refine seriesToCp.range.prod_mem fun i _ ↦ ?_
        rw [show rescale (fun z : P.Φ s × n' × n ↦ t z.1)
              (rename (cell i) (H i)) = _ from rescale_rename_cell _ _ _]
        obtain ⟨L, hL⟩ := (hH i).mem_range
        refine ⟨rename (cell i) L, ?_⟩
        rw [← hL]
        exact (MvPowerSeries.rename_map ..).symm
    obtain ⟨L, hL⟩ := hmem
    intro d
    change ‖coeff d (pref.rescale (fun z ↦ t z.1))‖ ≤ 1
    rw [← hL]
    exact (L.coeff d).property
  · have hsum (j : Fin (card (n' × n))) (r : P.Φ s) :
        (∑ z : P.Φ s × n' × n with z.1 = r, μ j z • MvPowerSeries.X z) =
          (MvPowerSeries.X (r, e j) : MvPowerSeries (P.Φ s × n' × n) (valRingCp p)) := by
      rw [Finset.sum_eq_single_of_mem (r, e j) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
      · simp [μ]
      · intro z hz hne
        obtain ⟨τ, i⟩ := z
        have hτ : τ = r := (Finset.mem_filter.1 hz).2
        subst τ
        have hi : i ≠ e j := fun hi ↦ hne (Prod.ext rfl hi)
        simp only [μ, hi, ite_false, zero_smul]
    change (V.jetSeriesPi M.s_upper (M.a ^ card (n' × n) • V.finHeisenbergOp x V.vacElem)).map ιₚ =
      (∏ j, θ.subst (fun r ↦ seriesToCp (∑ z : P.Φ s × n' × n with z.1 = r, μ j z • MvPowerSeries.X z)) ^ 1) * pref
    have hsingle (j : Fin (card (n' × n))) :
        θ.subst (fun r ↦ seriesToCp
          (∑ z : P.Φ s × n' × n with z.1 = r, μ j z • MvPowerSeries.X z)) ^ 1 =
          rename (fun r : P.Φ s ↦ (r, e j)) θ := by
      rw [pow_one, rename_eq_subst]
      congr 1
      funext r
      rw [hsum]
      exact MvPowerSeries.map_X _ _
    simp_rw [hsingle]
    have hrow (i : n' × n) :
        (rename (cell i) (F i)).map ιₚ = rename (fun r : P.Φ s ↦ (r, i)) θ * rename (cell i) (H i) := by
      rw [← rename_map, show (F i).map ιₚ = _ from hF i, map_mul, rename_rename]
      rfl
    rw [show M.a ^ card (n' × n) • V.finHeisenbergOp x V.vacElem =
      ζ • V.ϱ (finVec x) (M.a ^ card (n' × n) • V.vacElem) by
        rw [hop, map_smul, _root_.smul_apply, smul_comm]]
    rw [map_smul, MvPowerSeries.smul_eq_C_mul, map_mul, map_C, jetSeriesPi_rho_finVec_vacuum_prod, map_prod]
    change C (ιₚ ζ) * ∏ i, (rename (cell i) (F i)).map ιₚ = _
    simp_rw [hrow]
    rw [Finset.prod_mul_distrib, e.prod_comp (fun i ↦ rename (fun r : P.Φ s ↦ (r, i)) θ)]
    unfold pref
    ring

theorem ThetaModel.hasRowProducts_of_splitWildLines
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] (M : ThetaModel P s)
    {a : ℂ_[p]} {ha : a ≠ 0} {ha₁ : ‖a‖ ≤ 1} {cert}
    (hline : M.HasSplitWildLines a) (n n' : Type) [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] :
    (M.splitWildEndpointModel a ha ha₁ cert).HasRowProducts (n := n) (n' := n') M.s_upper
      (thetaModelGenSet (p := p) P ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M 1) := by
  unfold splitWildEndpointModel
  exact M.hasRowProducts_of_linePrefactors _ _ _ _ _ hline n n'

/-- Legacy uniform-radius positive-weight fixed-support line predicate (kept for the proved
obstruction `SplitWildCMCartier.not_hasSplitWildEndpointLine_of_ordinary_coord` and pending
`SplitWildCubicalDisk` cleanup; superseded at the endpoint by `HasSplitWildAsymmetricLine` and
`ThetaModel.norm_schurJet_le_of_dvd_q₁_asymmetric` in `SplitWildCubicalDisk.lean`). -/
def ThetaModel.HasSplitWildEndpointLine
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
    {s : ℕ} (M : ThetaModel P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ a : ℂ_[p], a ≠ 0 ∧ ‖a‖ ≤ 1 ∧
    SplitWildCert p (((constantCoeff M.U)⁻¹ • M.U).map (ιₚ.comp M.K.val.toRingHom))
      (M.splitWildUpperRadius a) (-Real.logb p ‖a‖) ∧ M.HasSplitWildLines a

/-! ### Non-vacuity / satisfiability of the reading-dependent & asymmetric split-wild field -/

/-- **No ordinary-mark obstruction after the `exitFractionAt` unification:**
whenever `P.splitWildExitGain s p τ₀ = 0` (in particular at every `F`-ordinary reading, or at any
ordinary `k`-row of a mixed reading), any `p`-integral tangent `‖c (τ₀, ())‖ ≤ 1` CANNOT satisfy
the strict inequality `hc_gt : p ^ (-splitWildPartnerGain s p τ₀) < ‖c (τ₀, ())‖` of
`SplitWildCMCartier.not_hasSplitWildEndpointLine_of_ordinary_coord`. -/
theorem not_hc_gt_of_splitWildExitGain_eq_zero
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) {s p : ℕ} [Fact p.Prime] [PadicPlace p] {τ₀ : P.Φ s}
    (h0 : P.splitWildExitGain s p τ₀ = 0) {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) :
    ¬ ((p : ℝ) ^ (-(P.splitWildPartnerGain s p τ₀ : ℝ)) < ‖c‖) := by
  have h0' : P.splitWildPartnerGain s p τ₀ = 0 := h0
  rw [h0', Rat.cast_zero, neg_zero, Real.rpow_zero]
  exact not_lt.2 hc

/-- **Strict sub-exponentiality on every light row of the asymmetric JR-002 polydisc:**
for EVERY prime `p` (including `p = 2` and `p ∣ discr k`), EVERY `[PadicPlace p]`, and EVERY mark
`τ : P.Φ s`, the effective light-row gain `(P.splitWildPartnerGain s p τ : ℝ) - P.splitWildLightRowDebit p`
is strictly negative, so `p ^ (-(1/(p-1) - (gain - debit))) < p ^ (-1/(p-1))`.
Hence no `p`-integral multiplicative coordinate (`‖c‖ ≤ 1`) on any light row can ever obstruct
`HasSplitWildAsymmetricLine p`, even when `P.splitWildPartnerGain s p τ > 0`. -/
theorem splitWildPartnerGain_sub_lightRowDebit_lt_zero
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    (P.splitWildPartnerGain s p τ : ℝ) - P.splitWildLightRowDebit p < 0 := by
  classical
  have hpos_exp : (0 : ℚ) < 1 / ((p : ℚ) - 1) - P.splitWildExitGain s p τ := by
    have hlb := P.inv_frobCoset_le_splitWildExitExponent s p τ
    let φ : galoisClosureC P.F →ₐ[ℚ] PadicAlgCl p := padicEmbOfPlace (galoisClosureC P.F)
    have hI : (0 : ℚ) < (Fintype.card (inertiaSubgroup φ) : ℚ) := by
      exact_mod_cast Fintype.card_pos (α := inertiaSubgroup φ)
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
    have hh : 0 < orderOf (frobAtEmb φ) := orderOf_pos _
    have hph : (1 : ℚ) < (p : ℚ) ^ orderOf (frobAtEmb φ) := one_lt_pow₀ hp1 hh.ne'
    have hden : (0 : ℚ) < (Fintype.card (inertiaSubgroup φ) : ℚ) * ((p : ℚ) ^ orderOf (frobAtEmb φ) - 1) :=
      mul_pos hI (sub_pos.2 hph)
    exact lt_of_lt_of_le (one_div_pos.2 hden) hlb
  have hgain_lt : (P.splitWildPartnerGain s p τ : ℝ) < 1 / ((p : ℝ) - 1) := by
    have hq : P.splitWildPartnerGain s p τ < 1 / ((p : ℚ) - 1) := sub_pos.1 hpos_exp
    exact_mod_cast hq
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hdeb : 1 ≤ P.splitWildLightRowDebit p := P.one_le_splitWildLightRowDebit p
  linarith

end ERH
