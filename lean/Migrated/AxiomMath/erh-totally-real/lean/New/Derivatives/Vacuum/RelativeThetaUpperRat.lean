import New.Derivatives.Vacuum.HostThetaVacuum
import New.Derivatives.Vacuum.RelativeThetaUpper

/-!
# The host theta function at `k = ℚ`: the theta function of the CM curve

For `P : Parameters ℚ` the Taylor series of the function `θ` of the curve `P.cmCurve`, with the
profile `areaScale / cmPeriod` and the coordinate `translatedY`, is a frame of the host field in the
sense of `ERH.HostTheta` (`ratHostTheta`), `θ` itself is a theta function for the lattice of
`𝓞 P.F` (`ratHostSection`, with `b₀ = 1`), and the frame is integral at every `p`-adic place
(`ERH.HostTheta.IsIntegralAt`). So the records of `RelativeThetaUpper.lean` are inhabited at
`k = ℚ`, and `ERH.HostTheta.upper` gives the field `upper` there.
-/

open NumberField ComplexConjugate

noncomputable section

namespace New

open MvPowerSeries

section OneVariable

variable {R : Type} [Fintype R]

omit [Fintype R] in
/-- A power series in one variable, read in the variable `ρ₀`, at a substitution. -/
lemma subst_subst_X {A τ : Type} [CommRing A] (ρ₀ : R) (f : PowerSeries A)
    {b : R → MvPowerSeries τ A} (hb : HasSubst b) :
    (PowerSeries.subst (MvPowerSeries.X ρ₀ : MvPowerSeries R A) f).subst b =
      PowerSeries.subst (b ρ₀) f := by
  rw [PowerSeries.subst_def, PowerSeries.subst_def,
    subst_comp_subst_apply (PowerSeries.HasSubst.X ρ₀).const hb, subst_X hb]

/-- The Taylor series of `u ↦ g (u ρ₀)` is the Taylor series of `g` in the variable `ρ₀`. -/
lemma isLineTaylor_comp_eval (ρ₀ : R) (g : ℂ → ℂ) :
    IsLineTaylor (fun u : R → ℂ ↦ g (u ρ₀))
      (PowerSeries.subst (MvPowerSeries.X ρ₀ : MvPowerSeries R ℂ) (taylorAtZero g)) := by
  intro v
  have h : (fun t : ℂ ↦ g ((t • v) ρ₀)) = fun t ↦ g (v ρ₀ * t) := by
    funext t
    simp [mul_comm]
  rw [h, taylorAtZero_comp_mul, subst_subst_X ρ₀ _
    (hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X]),
    PowerSeries.rescale_eq_subst]

omit [Fintype R] in
/-- Reading the coefficients through a ring homomorphism commutes with reading a series of one
variable in the variable `ρ₀`. -/
lemma map_subst_X {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (ρ₀ : R)
    (f : PowerSeries A) :
    (PowerSeries.subst (MvPowerSeries.X ρ₀ : MvPowerSeries R A) f).map φ =
      PowerSeries.subst (MvPowerSeries.X ρ₀ : MvPowerSeries R B) (f.map φ) := by
  rw [PowerSeries.map_subst (.X ρ₀), map_X]

/-- Reading the coefficients through a ring homomorphism commutes with scaling the variable. -/
lemma map_rescale_powerSeries {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A)
    (f : PowerSeries A) :
    (PowerSeries.rescale a f).map φ = PowerSeries.rescale (φ a) (f.map φ) := by
  ext n
  simp [PowerSeries.coeff_rescale]

omit [Fintype R] in
/-- A series of one variable scaled by `a`, read in the variable `ρ₀`, is the series at
`a • X ρ₀`. -/
lemma subst_X_rescale {A : Type} [CommRing A] (ρ₀ : R) (a : A) (f : PowerSeries A) :
    PowerSeries.subst (MvPowerSeries.X ρ₀ : MvPowerSeries R A) (PowerSeries.rescale a f) =
      PowerSeries.subst (a • (MvPowerSeries.X ρ₀ : MvPowerSeries R A)) f := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
    (.of_constantCoeff_zero' (by simp)) (PowerSeries.HasSubst.X ρ₀)]
  congr 1
  rw [PowerSeries.subst_smul (PowerSeries.HasSubst.X ρ₀),
    PowerSeries.subst_X (PowerSeries.HasSubst.X ρ₀)]

/-- A power series of one variable at a series, then at a substitution. -/
lemma powerSeries_subst_subst {A σ τ : Type} [CommRing A] (f : PowerSeries A)
    {a : MvPowerSeries σ A} (ha : PowerSeries.HasSubst a) {b : σ → MvPowerSeries τ A}
    (hb : HasSubst b) :
    (PowerSeries.subst a f).subst b = PowerSeries.subst (a.subst b) f := by
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply ha.const hb]

end OneVariable

namespace Parameters

open Complex Finset Space WeilData ThetaTori CMLattice

variable (P : Parameters ℚ)

lemma subsingleton_infinitePlace_rat : Subsingleton (InfinitePlace ℚ) := by
  have h : Fintype.card (InfinitePlace ℚ) = 1 := by
    have h1 : Module.finrank ℚ ℚ = Fintype.card (InfinitePlace ℚ) := by
      rw [← InfinitePlace.sum_mult_eq]
      simp [InfinitePlace.mult, IsTotallyReal.isReal]
    rw [← h1, Module.finrank_self]
  exact Fintype.card_le_one_iff_subsingleton.1 h.le

/-- At `k = ℚ` the embedding of the host field at the real place is the inclusion in `ℂ`. -/
lemma hostEmb_rat (ρ : InfinitePlace ℚ) (x : P.F) : P.hostEmb ρ x = (x : ℂ) := by
  have h : P.hostEmb ρ = P.F.val.toRingHom := by
    refine P.ringHom_ext_F (fun a ↦ ?_) ?_
    · rw [P.hostEmb_algebraMap]
      simp
    · rw [P.hostEmb_rF]
      change _ = P.sqrtNegDeltaC
      rw [sqrtNegDeltaC, Subsingleton.elim ρ.embedding P.baseEmb]
  exact RingHom.congr_fun h x

lemma hostScale_rat (ρ : InfinitePlace ℚ) : P.hostScale ρ = (P.areaScale : ℂ) := by
  simp [hostScale, areaScale, P.δ_eq_d_rat, div_eq_mul_inv]

lemma hostImage_rat (x : P.F) (ρ : InfinitePlace ℚ) :
    P.hostImage x ρ = (P.areaScale : ℂ) * (x : ℂ) := by
  rw [hostImage, hostScale_rat, hostEmb_rat]

/-- The linear form `u ↦ (cmPeriod / areaScale) * u ρ₀` from Fock's coordinate to the coordinate of
the curve. -/
def curveCoord : (InfinitePlace ℚ → ℂ) →L[ℂ] ℂ :=
  ((P.cmPeriod : ℂ) / (P.areaScale : ℂ)) • ContinuousLinearMap.proj P.basePlace

lemma curveCoord_apply (u : InfinitePlace ℚ → ℂ) :
    P.curveCoord u = (P.cmPeriod : ℂ) / (P.areaScale : ℂ) * u P.basePlace := rfl

lemma curveCoord_hostImage (x : P.F) :
    P.curveCoord (P.hostImage x) = (P.cmPeriod : ℂ) * (x : ℂ) := by
  rw [curveCoord_apply, hostImage_rat]
  field_simp

/-- The scale of Fock's coordinates: `areaScale * conj areaScale = (π / area) * |cmPeriod|²`. -/
lemma pi_div_area_mul :
    (Real.pi / P.cmCurve.area : ℂ) * ((P.cmPeriod : ℂ) / (P.areaScale : ℂ) *
      conj ((P.cmPeriod : ℂ) / (P.areaScale : ℂ))) = 1 := by
  have hd : (0 : ℝ) < √(P.d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos P.d))
  have hΩ : (‖(P.cmPeriod : ℂ)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 P.cmPeriod.ne_zero
  have hA : ((P.areaScale : ℂ)) = ((√(2 * Real.pi / √(P.d : ℝ)) : ℝ) : ℂ) := rfl
  have hA_pos : (0 : ℝ) < √(2 * Real.pi / √(P.d : ℝ)) :=
    Real.sqrt_pos.2 (div_pos (by positivity) hd)
  have hA_sq : (√(2 * Real.pi / √(P.d : ℝ))) ^ 2 = 2 * Real.pi / √(P.d : ℝ) :=
    Real.sq_sqrt (div_pos (by positivity) hd).le
  rw [map_div₀, hA, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj', area_cmCurve]
  have h_real : (Real.pi / (‖(P.cmPeriod : ℂ)‖ ^ 2 * √(P.d : ℝ) / 2)) *
      (‖(P.cmPeriod : ℂ)‖ ^ 2 / (√(2 * Real.pi / √(P.d : ℝ)) * √(2 * Real.pi / √(P.d : ℝ)))) =
      1 := by
    rw [← sq, hA_sq]
    field_simp
  exact_mod_cast h_real

/-- The standard hermitian form of `ℂ ^ InfinitePlace ℚ` is the pull-back of the form of the
curve. -/
lemma fockForm_eq_pullForm :
    fockForm (InfinitePlace ℚ) =
      RealComplexForm.pullForm P.curveCoord P.cmCurve.hermitianForm := by
  have : Subsingleton (InfinitePlace ℚ) := subsingleton_infinitePlace_rat
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [RealComplexForm.pullForm_apply_apply, fockForm_apply, dotProduct,
    Fintype.sum_subsingleton _ P.basePlace, hermitianForm_apply, curveCoord_apply,
    curveCoord_apply, Pi.star_apply, RCLike.star_def]
  have h := P.pi_div_area_mul
  rw [map_mul]
  linear_combination (-(conj (u P.basePlace) * v P.basePlace)) * h

/-- **A theta function of the host field at `k = ℚ`**: the function `θ` of the CM curve in Fock's
coordinate; it is a theta function for the whole lattice of `𝓞 P.F` (`b₀ = 1`), normalised at the
origin. -/
def ratHostSection : ERH.HostSection P 1 where
  Θ := P.cmCurve.θ ∘ P.curveCoord
  differentiable := P.cmCurve.differentiable_theta.comp P.curveCoord.differentiable
  apply_zero := by simp
  normalizedShift_eq x := by
    rw [Nat.cast_one, one_mul]
    have hl : (P.cmPeriod : ℂ) * ((x : P.F) : ℂ) ∈ P.cmCurve.Λ := by
      rw [mul_comm]
      exact P.cmCurve.mul_mem_of_quadInt (P.mem_quadInt_of_rat x) cmPeriod_mem_cmCurve_lattice
    have hθ : P.cmCurve.hermitianForm.thetaShift ((P.cmPeriod : ℂ) * ((x : P.F) : ℂ))
        P.cmCurve.θ = P.cmCurve.multiplier ((P.cmPeriod : ℂ) * ((x : P.F) : ℂ)) • P.cmCurve.θ := by
      have h := thetaShift_of_mem P.cmCurve.theta_mem hl
      simpa only [one_smul, pow_one] using h
    have h_shift : (fockForm (InfinitePlace ℚ)).thetaShift (P.hostImage x)
        (P.cmCurve.θ ∘ P.curveCoord) =
        P.cmCurve.multiplier ((P.cmPeriod : ℂ) * ((x : P.F) : ℂ)) •
          (P.cmCurve.θ ∘ P.curveCoord) := by
      ext z
      rw [P.fockForm_eq_pullForm, thetaShift_apply_apply,
        RealComplexForm.pullForm_apply_apply, RealComplexForm.pullForm_apply_apply,
        Function.comp_apply, map_add, curveCoord_hostImage]
      have h := congrFun hθ (P.curveCoord z)
      rw [thetaShift_apply_apply] at h
      simpa using h
    have h_mult : canonicalMultiplier (fockForm (InfinitePlace ℚ)) P.hostTwist (P.hostImage x) =
        P.cmCurve.multiplier ((P.cmPeriod : ℂ) * ((x : P.F) : ℂ)) := by
      rw [P.cmCurve.multiplier_eq_canonicalMultiplier hl]
      simp only [canonicalMultiplier]
      congr 3
      have h_tw : P.curveCoord (P.hostTwist (P.hostImage x)) =
          conj (quadGen P.d) * ((P.cmPeriod : ℂ) * ((x : P.F) : ℂ)) := by
        have h_emb : P.baseEmb ((P.d : 𝓞 ℚ) : ℚ) = (P.d : ℂ) := by
          rw [show ((P.d : 𝓞 ℚ) : ℚ) = (P.d : ℚ) from rfl, map_natCast]
        have h2 : (P.rF : ℂ) = Complex.I * √(P.d : ℝ) := by
          change P.sqrtNegDeltaC = _
          rw [sqrtNegDeltaC, P.δ_eq_d_rat, h_emb, Complex.natCast_re]
        have hβ : ((P.betaF : P.F) : ℂ) = quadGen P.d := by
          have h1 : ((P.betaF : P.F) : ℂ) = (1 + (P.rF : ℂ)) / 2 := by
            change (((1 + P.rF) / 2 : P.F) : ℂ) = _
            push_cast
            rfl
          rw [h1, h2, quadGen]
        rw [curveCoord_apply, hostTwist_apply, hostEmb_rat, hostImage_rat, hβ]
        have hA := P.areaScale.ne_zero
        field_simp
      rw [P.fockForm_eq_pullForm, riemannForm_pullForm, h_tw, curveCoord_hostImage]
      simp
    have hχ : canonicalMultiplier (fockForm (InfinitePlace ℚ)) P.hostTwist (P.hostImage x) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [normalizedShift, LinearMap.smul_apply, h_shift, ← h_mult, smul_smul, inv_mul_cancel₀ hχ,
      one_smul]

/-- **The frame of the host field at `k = ℚ`**: the Taylor series of the function `θ` of the CM
curve, the profile `areaScale / cmPeriod` and the coordinate `translatedY`. -/
def ratHostTheta : ERH.HostTheta P where
  σ _ := (P.areaScale : ℂ) / (P.cmPeriod : ℂ)
  σ_ne _ := div_ne_zero P.areaScale.ne_zero P.cmPeriod.ne_zero
  U := PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorAtZero P.cmCurve.θ)
  constantCoeff_U := by
    rw [PowerSeries.subst_def, constantCoeff_subst_of_constantCoeff_zero
      (PowerSeries.HasSubst.X P.basePlace).const (fun _ ↦ by simp)]
    have h : MvPowerSeries.constantCoeff (taylorAtZero P.cmCurve.θ) = 1 :=
      constantCoeff_taylorAtZero.trans P.cmCurve.theta_zero
    rw [h]
    exact one_ne_zero
  Y _ := PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorAtZero P.cmCurve.translatedY)
  constantCoeff_Y _ := by
    rw [PowerSeries.subst_def, constantCoeff_subst_of_constantCoeff_zero
      (PowerSeries.HasSubst.X P.basePlace).const (fun _ ↦ by simp)]
    exact constantCoeff_taylorAtZero.trans P.cmCurve.translatedY_zero

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

lemma ratHostTheta_U_map :
    (P.ratHostTheta.U).map (ιₚ : ℂ →+* ℂ_[p]) =
      PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorVia ιₚ P.cmCurve.θ) :=
  map_subst_X ιₚ P.basePlace _

lemma ratHostTheta_Y_map (ρ : InfinitePlace ℚ) :
    (P.ratHostTheta.Y ρ).map (ιₚ : ℂ →+* ℂ_[p]) =
      PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorVia ιₚ P.cmCurve.translatedY) :=
  map_subst_X ιₚ P.basePlace _

/-- An element `g (y)` of the ring of integral series in the coordinate of the curve, read in the
variable `ρ₀`, is an integral series in the coordinates of the host. -/
lemma subst_X_integralSeries (g : PowerSeries (valRingCp p)) :
    PowerSeries.subst (MvPowerSeries.X P.basePlace : MvPowerSeries (InfinitePlace ℚ) ℂ_[p])
        (PowerSeries.subst (taylorVia ιₚ P.cmCurve.translatedY) (seriesToCp g)) =
      (seriesToCp (PowerSeries.subst
        (MvPowerSeries.X P.basePlace : MvPowerSeries (InfinitePlace ℚ) (valRingCp p)) g)).subst
        fun ρ ↦ (P.ratHostTheta.Y ρ).map ιₚ := by
  have h_map : seriesToCp (PowerSeries.subst
      (MvPowerSeries.X P.basePlace : MvPowerSeries (InfinitePlace ℚ) (valRingCp p)) g) =
      PowerSeries.subst (MvPowerSeries.X P.basePlace : MvPowerSeries (InfinitePlace ℚ) ℂ_[p])
        (seriesToCp g) := map_subst_X _ P.basePlace g
  have hY : HasSubst fun ρ : InfinitePlace ℚ ↦ (P.ratHostTheta.Y ρ).map (ιₚ : ℂ →+* ℂ_[p]) :=
    hasSubst_of_constantCoeff_zero fun ρ ↦ by
      rw [constantCoeff_map, P.ratHostTheta.constantCoeff_Y, map_zero]
  rw [h_map, subst_subst_X P.basePlace _ hY, ratHostTheta_Y_map,
    PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' (by simp))
      (PowerSeries.HasSubst.X P.basePlace)]

/-- The clause `shift` at `k = ℚ`: the integrality of the translates of `θ` at isogenies of the
curve. -/
lemma ratHostTheta_shift : P.ratHostTheta.HasShiftAt p P.ratHostSection := by
  intro δ N hδN hN_cop y hy
  have hN : N ≠ 0 := by
    rintro rfl
    simp [(Fact.out : p.Prime).ne_one] at hN_cop
  set δc : ℂ := ((δ : P.F) : ℂ) with hδc
  have hδ_mem : δc ∈ quadInt P.d := P.mem_quadInt_of_rat δ
  have h_star_coe : (((star δ : 𝓞 P.F) : P.F) : ℂ) = conj δc :=
    map_star_complex P.F.val.toRingHom (δ : P.F)
  have hN_c : δc * conj δc = (N : ℂ) := by
    have h1 := congrArg (fun z : 𝓞 P.F ↦ ((z : P.F) : ℂ)) hδN
    change δc * (((star δ : 𝓞 P.F) : P.F) : ℂ) = (N : ℂ) at h1
    rwa [h_star_coe] at h1
  have hδ_ne : δc ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN_c
    exact hN (Nat.cast_eq_zero.1 hN_c.symm)
  let Tfun : ℂ → ℂ :=
    P.cmCurve.twistedTranslate 1 ((P.cmPeriod : ℂ) * (y : ℂ)) P.cmCurve.θ
  let g : ℂ → ℂ := fun w ↦ Tfun (conj δc * w)
  -- The function of the clause is `u ↦ g (u ρ₀)`.
  have h_fun : (fun u : InfinitePlace ℚ → ℂ ↦
      (fockForm (InfinitePlace ℚ)).thetaShift (P.hostImage y) P.ratHostSection.Θ
        fun ρ ↦ P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) * (P.ratHostTheta.σ ρ * u ρ)) =
      fun u ↦ g (u P.basePlace) := by
    funext u
    have h_arg : P.curveCoord (fun ρ ↦ P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) *
        (P.ratHostTheta.σ ρ * u ρ)) = conj δc * u P.basePlace := by
      rw [curveCoord_apply, hostEmb_rat, h_star_coe]
      change (P.cmPeriod : ℂ) / (P.areaScale : ℂ) *
        (conj δc * ((P.areaScale : ℂ) / (P.cmPeriod : ℂ) * u P.basePlace)) = _
      have h1 := P.areaScale.ne_zero
      have h2 := P.cmPeriod.ne_zero
      field_simp
    change (fockForm (InfinitePlace ℚ)).thetaShift (P.hostImage y)
      (P.cmCurve.θ ∘ P.curveCoord) _ = (1 • P.cmCurve.hermitianForm).thetaShift _ P.cmCurve.θ _
    rw [P.fockForm_eq_pullForm, thetaShift_apply_apply, thetaShift_apply_apply,
      RealComplexForm.pullForm_apply_apply, RealComplexForm.pullForm_apply_apply,
      Function.comp_apply, map_add, curveCoord_hostImage, h_arg, one_smul]
  refine ⟨PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorAtZero g), ?_, ?_⟩
  · rw [h_fun]
    exact isLineTaylor_comp_eval P.basePlace g
  · have h_isog : P.cmCurve.IsIsogeny P.cmCurve.periodPair (conj δc) N :=
      ⟨fun _ hx ↦ P.cmCurve.mul_mem_of_quadInt (conj_mem_quadInt hδ_mem) hx, by
        simp [← hN_c, mul_comm]⟩
    have hv : δc * ((P.cmPeriod : ℂ) * (y : ℂ)) ∈ P.cmCurve.Λ := by
      obtain ⟨c, hc⟩ := hy
      have h1 : δc * ((P.cmPeriod : ℂ) * (y : ℂ)) = ((c : P.F) : ℂ) * (P.cmPeriod : ℂ) := by
        rw [hc]
        push_cast
        ring
      rw [h1]
      exact P.cmCurve.mul_mem_of_quadInt (P.mem_quadInt_of_rat c) cmPeriod_mem_cmCurve_lattice
    obtain ⟨Rr, hR_mem, hR⟩ :=
      P.cmCurve.exists_rescale_twistedTranslate_eq_theta_pow_mul (p := p) h_isog hδ_ne hv
    obtain ⟨g₁, rfl⟩ := P.cmCurve.mem_integralSeriesRing.1 hR_mem
    refine ⟨PowerSeries.subst (MvPowerSeries.X P.basePlace) g₁, ?_⟩
    have h_taylor : (taylorAtZero g).map (ιₚ : ℂ →+* ℂ_[p]) =
        taylorVia ιₚ P.cmCurve.θ ^ N *
          PowerSeries.subst (taylorVia ιₚ P.cmCurve.translatedY) (seriesToCp g₁) := by
      rw [← hR]
      change (taylorAtZero fun w ↦ Tfun (conj δc * w)).map (ιₚ : ℂ →+* ℂ_[p]) = _
      rw [taylorAtZero_comp_mul, map_rescale_powerSeries]
    rw [map_subst_X, h_taylor, ratHostTheta_U_map, ← subst_X_integralSeries,
      ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X P.basePlace), map_mul, map_pow]

/-- The clause `add` at `k = ℚ`: the group law of the curve is integral in `translatedY`. -/
lemma ratHostTheta_add (ρ : InfinitePlace ℚ) :
    ∃ G : MvPowerSeries (Fin 2 × InfinitePlace ℚ) (valRingCp p),
      ((P.ratHostTheta.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace ℚ ↦
        (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
          MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p])) =
        (seriesToCp G).subst fun x : Fin 2 × InfinitePlace ℚ ↦
          MvPowerSeries.rename (fun ρ' : InfinitePlace ℚ ↦ (x.1, ρ'))
            ((P.ratHostTheta.Y x.2).map ιₚ) := by
  obtain ⟨G₂, hG₂⟩ := P.cmCurve.mem_multiSeriesRing_iff.1
    (P.cmCurve.translatedY_add_mem_multiSeriesRing (p := p))
  let e : Fin 2 → Fin 2 × InfinitePlace ℚ := fun i ↦ (i, P.basePlace)
  have he : HasSubst (MvPowerSeries.X ∘ e :
      Fin 2 → MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p]) := .X_comp _
  have h_lin (c : Fin 2 → ℂ_[p]) :
      (linearSeries c).subst (MvPowerSeries.X ∘ e :
        Fin 2 → MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p]) =
        c 0 • MvPowerSeries.X (e 0) + c 1 • MvPowerSeries.X (e 1) := by
    rw [linearSeries, ← coe_substAlgHom he, map_sum, Fin.sum_univ_two, map_smul, map_smul,
      substAlgHom_X, substAlgHom_X]
    rfl
  have h_gens : HasSubst fun i : Fin 2 ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst
      (linearSeries ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ_[p]) i)) :=
    P.cmCurve.hasSubst_translatedY_subst _
  -- Both sides of the addition formula of the curve, read in the variables `(i, ρ₀)`.
  have h_L : ((seriesToCp G₂).subst fun i : Fin 2 ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst
      (linearSeries ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ_[p]) i))).subst
        (MvPowerSeries.X ∘ e : Fin 2 → MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p]) =
      (seriesToCp G₂).subst fun i : Fin 2 ↦
        PowerSeries.subst (MvPowerSeries.X (e i)) (taylorVia ιₚ P.cmCurve.translatedY) := by
    rw [subst_comp_subst_apply h_gens he]
    congr 1
    funext i
    rw [powerSeries_subst_subst _ (hasSubst_linearSeries _) he, h_lin]
    fin_cases i <;> simp
  have h_R : ((taylorVia ιₚ P.cmCurve.translatedY).subst
      (linearSeries (1 : Fin 2 → ℂ_[p]))).subst
        (MvPowerSeries.X ∘ e : Fin 2 → MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p]) =
      PowerSeries.subst (MvPowerSeries.X (e 0) + MvPowerSeries.X (e 1))
        (taylorVia ιₚ P.cmCurve.translatedY) := by
    rw [powerSeries_subst_subst _ (hasSubst_linearSeries _) he, h_lin]
    simp
  have h_both : ((seriesToCp G₂).subst fun i : Fin 2 ↦
      PowerSeries.subst (MvPowerSeries.X (e i) : MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p])
        (taylorVia ιₚ P.cmCurve.translatedY)) =
      PowerSeries.subst (MvPowerSeries.X (e 0) + MvPowerSeries.X (e 1) :
        MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p])
        (taylorVia ιₚ P.cmCurve.translatedY) := by
    rw [← h_L, ← h_R, hG₂]
  have h_tgt : HasSubst fun x : Fin 2 × InfinitePlace ℚ ↦
      MvPowerSeries.rename (fun ρ' : InfinitePlace ℚ ↦ (x.1, ρ'))
        ((P.ratHostTheta.Y x.2).map (ιₚ : ℂ →+* ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun x ↦ by
      rw [constantCoeff_rename, constantCoeff_map, P.ratHostTheta.constantCoeff_Y, map_zero]
  have h_rhs (i : Fin 2) :
      ((MvPowerSeries.X ∘ e) i : MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p]).subst
        (fun x : Fin 2 × InfinitePlace ℚ ↦
          MvPowerSeries.rename (fun ρ' : InfinitePlace ℚ ↦ (x.1, ρ'))
            ((P.ratHostTheta.Y x.2).map (ιₚ : ℂ →+* ℂ_[p]))) =
        PowerSeries.subst (MvPowerSeries.X (e i)) (taylorVia ιₚ P.cmCurve.translatedY) := by
    rw [Function.comp_apply, subst_X h_tgt, ratHostTheta_Y_map, rename_eq_subst,
      subst_subst_X P.basePlace _ (.X_comp _)]
    rfl
  have h_sum : HasSubst (fun ρ' : InfinitePlace ℚ ↦
      (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
        MvPowerSeries (Fin 2 × InfinitePlace ℚ) ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun ρ' ↦ by simp
  have h_map : seriesToCp (rename e G₂) = rename e (seriesToCp G₂) := by
    ext d
    simp [coeff_rename]
  refine ⟨rename e G₂, ?_⟩
  rw [ratHostTheta_Y_map, subst_subst_X P.basePlace _ h_sum, h_map, rename_eq_subst,
    subst_comp_subst_apply he h_tgt]
  simp only [h_rhs]
  exact h_both.symm

omit [PadicPlace p] in
/-- A sequence of natural numbers tending `p`-adically to the inverse of `N`, for `N` prime to
`p`. -/
lemma exists_natCast_tendsto_inv {N : ℕ} (hN : p.Coprime N) :
    ∃ a : ℕ → ℕ, Filter.Tendsto (fun n : ℕ ↦ (a n : ℂ_[p])) Filter.atTop
      (nhds ((N : ℂ_[p])⁻¹)) := by
  have hp : p.Prime := Fact.out
  have hN_norm : ‖(N : ℂ_[p])‖ = 1 := hN.norm_natCast_eq_one ℂ_[p]
  have hN_ne : (N : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (by linarith)
  let a : ℕ → ℕ := fun n ↦
    (((ZMod.unitOfCoprime N (hN.pow_left n).symm : (ZMod (p ^ n))ˣ)⁻¹ : ZMod (p ^ n))).val
  refine ⟨a, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp_lt : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one
  have h_pow_tendsto : Filter.Tendsto (fun n : ℕ ↦ ‖(p : ℂ_[p])‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_lt
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 h_pow_tendsto) ε hε
  refine ⟨max M 1, fun n hn ↦ ?_⟩
  have hM_le : M ≤ n := le_trans (le_max_left M 1) hn
  have hzmod : ((a n * N : ℕ) : ZMod (p ^ n)) = 1 := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    let u : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime N (hN.pow_left n).symm
    have h1 : ((a n : ZMod (p ^ n)) * (N : ZMod (p ^ n))) = 1 := by
      simp only [a, ZMod.natCast_zmod_val]
      change (u⁻¹ : (ZMod (p ^ n))ˣ).val * (N : ZMod (p ^ n)) = 1
      rw [← ZMod.coe_unitOfCoprime N (hN.pow_left n).symm]
      exact_mod_cast Units.inv_mul u
    simpa [Nat.cast_mul] using h1
  have h_dvd : ((p ^ n : ℕ) : ℤ) ∣ (a n : ℤ) * (N : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa [Nat.cast_mul] using sub_eq_zero.2 hzmod
  obtain ⟨k, hk⟩ := h_dvd
  have h_diff : (a n : ℂ_[p]) * (N : ℂ_[p]) - 1 = (p : ℂ_[p]) ^ n * (k : ℂ_[p]) := by
    have hk' := congrArg (Int.cast (R := ℂ_[p])) hk
    simpa [Nat.cast_pow] using hk'
  have h_norm_sub : ‖(a n : ℂ_[p]) * (N : ℂ_[p]) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
    rw [h_diff, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) (intCast_mem (valRingCp p) k)
  have h_dist : dist (a n : ℂ_[p]) (N : ℂ_[p])⁻¹ ≤ ‖(p : ℂ_[p])‖ ^ n := by
    rw [dist_eq_norm]
    have h_eq : (a n : ℂ_[p]) - (N : ℂ_[p])⁻¹ =
        ((a n : ℂ_[p]) * (N : ℂ_[p]) - 1) * (N : ℂ_[p])⁻¹ := by
      field_simp [hN_ne]
    rw [h_eq, norm_mul, norm_inv, hN_norm, inv_one, mul_one]
    exact h_norm_sub
  have h_lt := hM n hM_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) n)] at h_lt
  exact h_dist.trans_lt h_lt

/-- For an integer `x` of `ℚ(√-d)` and `N` prime to `p`, the pair of `x / N` and its norm lies in
the closure of the pairs of the integers and their norms. -/
lemma mem_normPairClosure_div_natCast {d : ℕ} {x : ℂ} (hx : x ∈ quadInt d) {N : ℕ}
    (hN : p.Coprime N) :
    ((ιₚ x / (N : ℂ_[p]), ιₚ (x * conj x) / (N : ℂ_[p]) ^ 2) : ℂ_[p] × ℂ_[p]) ∈
      normPairClosure d := by
  obtain ⟨a, ha⟩ := exists_natCast_tendsto_inv (p := p) hN
  refine mem_closure_iff_seq_limit.2
    ⟨fun n ↦ (ιₚ (x * (a n : ℂ)), ιₚ ((x * (a n : ℂ)) * conj (x * (a n : ℂ)))),
      fun n ↦ ⟨x * (a n : ℂ), mul_mem hx (natCast_mem _ (a n)), rfl⟩, ?_⟩
  have h_eq : (fun n ↦ ((ιₚ (x * (a n : ℂ)), ιₚ ((x * (a n : ℂ)) * conj (x * (a n : ℂ)))) :
      ℂ_[p] × ℂ_[p])) =
      fun n ↦ (ιₚ x * (a n : ℂ_[p]), ιₚ (x * conj x) * (a n : ℂ_[p]) ^ 2) := by
    funext n
    simp only [map_mul, map_natCast]
    refine Prod.ext rfl ?_
    change ιₚ x * (a n : ℂ_[p]) * (ιₚ (conj x) * (a n : ℂ_[p])) = _
    ring
  rw [h_eq, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact (ha.const_mul _).prodMk_nhds ((ha.pow 2).const_mul _)

/-- The clause `smul` at `k = ℚ`: multiplication by `c / N` is integral in `translatedY`. -/
lemma ratHostTheta_smul (c : 𝓞 P.F) (N : ℕ) (hN : p.Coprime N) (ρ : InfinitePlace ℚ) :
    ∃ G : MvPowerSeries (InfinitePlace ℚ) (valRingCp p),
      ((P.ratHostTheta.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace ℚ ↦
        (MvPowerSeries.C (ιₚ (P.hostEmb ρ' (c : P.F)) / (N : ℂ_[p])) * MvPowerSeries.X ρ' :
          MvPowerSeries (InfinitePlace ℚ) ℂ_[p])) =
        (seriesToCp G).subst fun ρ' ↦ (P.ratHostTheta.Y ρ').map ιₚ := by
  have h_pair := mem_normPairClosure_div_natCast (p := p) (P.mem_quadInt_of_rat c) hN
  obtain ⟨g, hg⟩ := P.cmCurve.mem_integralSeriesRing.1
    (P.cmCurve.rescale_translatedY_mem_of_mem_normPairClosure h_pair)
  refine ⟨PowerSeries.subst (MvPowerSeries.X P.basePlace) g, ?_⟩
  have h_sub : HasSubst (fun ρ' : InfinitePlace ℚ ↦
      (MvPowerSeries.C (ιₚ (P.hostEmb ρ' (c : P.F)) / (N : ℂ_[p])) * MvPowerSeries.X ρ' :
        MvPowerSeries (InfinitePlace ℚ) ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun ρ' ↦ by simp
  rw [ratHostTheta_Y_map, subst_subst_X P.basePlace _ h_sub, ← subst_X_integralSeries, ← hg,
    subst_X_rescale, hostEmb_rat, smul_eq_C_mul]

/-- The clause `frame` at `k = ℚ`: `θ (K z) = θ (z) ^ K² · v (y)` with `v` integral. -/
lemma ratHostTheta_frame (K : ℕ) :
    ∃ H : MvPowerSeries (InfinitePlace ℚ) (valRingCp p),
      MvPowerSeries.rescale (fun _ : InfinitePlace ℚ ↦ (K : ℂ_[p])) (P.ratHostTheta.U.map ιₚ) =
        (P.ratHostTheta.U.map ιₚ) ^ (K * K) *
          (seriesToCp H).subst fun ρ ↦ (P.ratHostTheta.Y ρ).map ιₚ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, P.cmCurve.IsIsogeny P.cmCurve.periodPair (K : ℂ) N :=
    exists_isIsogeny_of_mul_mem_lattice (P.cmCurve.mul_mem_of_quadInt (natCast_mem _ K))
  have hN_eq : N = K * K := by
    have h_area := hN.2
    have h_norm : (K : ℂ) * conj (K : ℂ) = ((K * K : ℕ) : ℂ) := by simp
    rw [h_norm] at h_area
    have h_cast : ((K * K : ℕ) : ℂ) = (N : ℂ) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos P.cmCurve.periodPair).ne') h_area
    exact_mod_cast h_cast.symm
  subst hN_eq
  obtain ⟨v, hv_mem, hv_eq⟩ := P.cmCurve.exists_rescale_theta_eq_theta_pow_mul (p := p) hN
  obtain ⟨g, rfl⟩ := P.cmCurve.mem_integralSeriesRing.1 hv_mem
  refine ⟨PowerSeries.subst (MvPowerSeries.X P.basePlace) g, ?_⟩
  have h_resc : MvPowerSeries.rescale (fun _ : InfinitePlace ℚ ↦ (K : ℂ_[p]))
      (PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorVia ιₚ P.cmCurve.θ)) =
      PowerSeries.subst (MvPowerSeries.X P.basePlace)
        (PowerSeries.rescale (K : ℂ_[p]) (taylorVia ιₚ P.cmCurve.θ)) := by
    rw [rescale_eq_subst, subst_subst_X P.basePlace _ (.smul_X _), subst_X_rescale]
    rfl
  rw [ratHostTheta_U_map, h_resc, ← subst_X_integralSeries,
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X P.basePlace), ← map_pow, ← map_mul]
  congr 1
  rw [← hv_eq, map_natCast]

/-- **The frame of the host field of `k = ℚ` is integral at every `p`-adic place.** -/
theorem ratHostTheta_isIntegralAt : P.ratHostTheta.IsIntegralAt p where
  unit := by
    have h : MvPowerSeries.constantCoeff P.ratHostTheta.U = 1 := by
      change MvPowerSeries.constantCoeff
        (PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorAtZero P.cmCurve.θ)) = 1
      rw [PowerSeries.subst_def, constantCoeff_subst_of_constantCoeff_zero
        (PowerSeries.HasSubst.X P.basePlace).const (fun _ ↦ by simp)]
      exact constantCoeff_taylorAtZero.trans P.cmCurve.theta_zero
    rw [h, map_one, norm_one]
  frame K _ := P.ratHostTheta_frame K
  add := P.ratHostTheta_add
  smul := P.ratHostTheta_smul
  exists_section := ⟨1, P.ratHostSection, Nat.coprime_one_right p, P.ratHostTheta_shift⟩

/-- **The field `upper` at `k = ℚ` through the host theta function**: `ERH.HostTheta.upper` applied
to the theta function of the CM curve. It is the statement of
`New.Parameters.exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul` for every scalar `a` with
`p`-integral readings and every stage profile `t`, with the unit and coordinate series of the
tower. -/
theorem exists_jetSeriesPi_map_eq_towerUnit_pow_mul_rat {s : ℕ} (t : P.Φ s → ℂ) {a : ℂ}
    (ha : ∀ x : Unit → 𝔸f (P.E s),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    {δ : 𝓞 P.F} {M : ℕ} (hδM : δ * star δ = (M : 𝓞 P.F)) (hpM : ¬ p ∣ M)
    (hp_q₁ : ¬ p ∣ P.q₁ s) {x : n → 𝔸f (P.E s)}
    (hx : ∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
      Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
        (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) :
    ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
      ((a ^ Fintype.card n • V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
            (t τ * P.ratHostTheta.σ (P.placeRow s τ)))
          (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
        (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i))
          ((P.ratHostTheta.towerUnit s t).map ιₚ)) ^ M) *
        (H.map (valRingCp p).subtype).subst
          (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
            ((P.ratHostTheta.towerCoord s t y.1).map ιₚ)) := by
  have hp_disc : ¬ (p : ℤ) ∣ NumberField.discr ℚ := by
    rw [Rat.numberField_discr]
    exact fun h ↦ (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  exact P.ratHostTheta.upper P.ratHostTheta_isIntegralAt t ha V hδM hpM hp_q₁ hp_disc hx

/-! ## `k = ℚ` regression for `HostThetaVacuum`: `P.ratHostSection` satisfies `h_int`, `h_arch`,
and reproves `P.HasIntegralVacuum` directly via `hasIntegralVacuum_of_hostSection_and_coprime_frames` -/

/-- Exact identification of the host reading `P.ratHostSection.reading y` with the CM-curve
twisted translate `P.cmCurve.twistedTranslate 1 (y * P.cmPeriod) P.cmCurve.θ 0`. -/
theorem ratHostSection_reading_eq (y : P.F) :
    P.ratHostSection.reading y =
      P.cmCurve.twistedTranslate 1 ((y : ℂ) * (P.cmPeriod : ℂ)) P.cmCurve.θ 0 := by
  change (fockForm (InfinitePlace ℚ)).thetaShift (P.hostImage y)
    (P.cmCurve.θ ∘ P.curveCoord) 0 = (1 • P.cmCurve.hermitianForm).thetaShift _ P.cmCurve.θ 0
  rw [P.fockForm_eq_pullForm, thetaShift_apply_apply, thetaShift_apply_apply,
    RealComplexForm.pullForm_apply_apply, RealComplexForm.pullForm_apply_apply,
    Function.comp_apply, map_add, map_zero, P.curveCoord_hostImage, one_smul,
    mul_comm (P.cmPeriod : ℂ) (y : ℂ)]

/-- Every host reading `P.ratHostSection.reading y` (`y : P.F`) is `p`-integral at every finite
place `(p, ιₚ)`. -/
theorem ratHostSection_reading_norm_padic_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F) :
    ‖ιₚ (P.ratHostSection.reading y)‖ ≤ 1 := by
  rw [P.ratHostSection_reading_eq y]
  obtain ⟨a, d₀, hd₀, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 P.F) y
  have hd₀_ne : (d₀ : 𝓞 P.F) ≠ 0 := nonZeroDivisors.ne_zero hd₀
  have hd₀_F : (algebraMap (𝓞 P.F) P.F d₀) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 P.F) P.F)).2 hd₀_ne
  let N : ℕ := Ideal.absNorm (Ideal.span ({d₀} : Set (𝓞 P.F)))
  have hN : N ≠ 0 := by
    have hbot : Ideal.span ({d₀} : Set (𝓞 P.F)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hd₀_ne
    exact mt Ideal.absNorm_eq_zero_iff.1 hbot
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span ({d₀} : Set (𝓞 P.F))))
  have h_tors : (N : ℂ) * ((((algebraMap (𝓞 P.F) P.F a / algebraMap (𝓞 P.F) P.F d₀ : P.F) : ℂ)) *
      (P.cmPeriod : ℂ)) ∈ P.cmCurve.Λ := by
    have hNF : (N : P.F) * (algebraMap (𝓞 P.F) P.F a / algebraMap (𝓞 P.F) P.F d₀) =
        algebraMap (𝓞 P.F) P.F (c * a) := by
      have hcF : (N : P.F) = algebraMap (𝓞 P.F) P.F d₀ * algebraMap (𝓞 P.F) P.F c := by
        have := congrArg (algebraMap (𝓞 P.F) P.F) hc
        simpa [N, map_natCast, map_mul] using this
      rw [hcF, map_mul]
      field_simp [hd₀_F]
    have h_eq : (N : ℂ) * (((algebraMap (𝓞 P.F) P.F a / algebraMap (𝓞 P.F) P.F d₀ : P.F) : ℂ) *
        (P.cmPeriod : ℂ)) = (((c * a : 𝓞 P.F) : P.F) : ℂ) * (P.cmPeriod : ℂ) := by
      have hNC : (N : ℂ) * ((algebraMap (𝓞 P.F) P.F a / algebraMap (𝓞 P.F) P.F d₀ : P.F) : ℂ) =
          (((c * a : 𝓞 P.F) : P.F) : ℂ) := by
        have := congrArg (fun u : P.F ↦ (u : ℂ)) hNF
        simpa using this
      rw [← mul_assoc, hNC]
    rw [h_eq]
    exact P.cmCurve.mul_mem_of_quadInt (P.mem_quadInt_of_rat (c * a))
      P.cmPeriod_mem_cmCurve_lattice
  exact P.cmCurve.hasIntegralValues_theta _ ⟨N, hN, h_tors⟩

/-- Every `Aut(ℂ)`-conjugate of every host reading `P.ratHostSection.reading y` (`y : P.F`) is
uniformly bounded by a single constant `M : ℝ`. -/
theorem exists_ratHostSection_reading_norm_gal_le :
    ∃ M : ℝ, ∀ (σ : ℂ ≃+* ℂ) (y : P.F), ‖σ (P.ratHostSection.reading y)‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_gal_torsion_value_le P
  refine ⟨M, fun σ y ↦ ?_⟩
  rw [P.ratHostSection_reading_eq y]
  have hsq_val : (Complex.I * (Real.sqrt (P.d : ℝ) : ℂ)) ^ 2 = -((P.d : ℕ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg P.d)]
    simp
  have hsq : (σ (Complex.I * (Real.sqrt (P.d : ℝ) : ℂ))) ^ 2 =
      (Complex.I * (Real.sqrt (P.d : ℝ) : ℂ)) ^ 2 := by
    rw [← map_pow, hsq_val, map_neg, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · exact hM σ hpos y
  · let σ' : ℂ ≃+* ℂ := starRingAut.trans σ.symm |>.symm
    have hσ'_apply (z : ℂ) : σ' z = starRingEnd ℂ (σ z) := rfl
    have hfix : σ' (Complex.I * (Real.sqrt (P.d : ℝ) : ℂ)) =
        Complex.I * (Real.sqrt (P.d : ℝ) : ℂ) := by
      rw [hσ'_apply, hneg, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hnorm : ‖σ (P.cmCurve.twistedTranslate 1 ((y : ℂ) * (P.cmPeriod : ℂ)) P.cmCurve.θ 0)‖ =
        ‖σ' (P.cmCurve.twistedTranslate 1 ((y : ℂ) * (P.cmPeriod : ℂ)) P.cmCurve.θ 0)‖ := by
      rw [hσ'_apply, RCLike.norm_conj]
    rw [hnorm]
    exact hM σ' hfix y

/-- **Unconditional `k = ℚ` instantiation of `HostThetaVacuum`:**
reproves `P.HasIntegralVacuum` for `P : Parameters ℚ` directly through our general-`k`
`hasIntegralVacuum_of_hostSection_and_coprime_frames` using `P.ratHostSection` and
`P.exists_coprime_tightFrame_pair`. -/
theorem hasIntegralVacuum_rat_of_hostSection : P.HasIntegralVacuum := by
  obtain ⟨M, hM⟩ := P.exists_ratHostSection_reading_norm_gal_le
  have hdk : (NumberField.discr ℚ).natAbs * 1 = 1 := by simp [Rat.numberField_discr]
  refine hasIntegralVacuum_of_hostSection_and_coprime_frames P.ratHostSection hdk
    (fun p _ _ y ↦ P.ratHostSection_reading_norm_padic_le_one p y) hM fun s ↦ ?_
  obtain ⟨h, I, _, v, hv, -, hcop, -⟩ := P.exists_isTightFrame_coprime s
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_left] at hcop
    have := P.one_lt_q₁ (s := s)
    omega
  refine ⟨h, I × Fin h, inferInstance, fun i ↦ v i.1, hh_ne, hcop, ?_, fun i ↦ hv.1 i.1⟩
  intro σ τ _
  have h2 := hv.2 σ τ
  simp only [Int.cast_one, one_mul, Pi.one_apply, Nat.cast_one] at h2 ⊢
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2]
  split_ifs <;> simp

end Parameters

end New
