import New.Derivatives.Divisibility.MarkedDiskTranslation
import New.Derivatives.Divisibility.AuxPrimeBlockRows

/-! # Cubical comparison of the physical translated section on a marked disk -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.stdLattice

namespace ERH.VacuumDescent.CubicalFibreModel

open MvPowerSeries Filter Topology

variable {K E X : Type} [Field K] [Field E] [CMType E] [WeilData E] [Fintype X]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M E)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- An integral marked disk at the origin and its translated multiple evaluate the
two cubical frames and the regular section. Their common image under multiplication
lets us use one target chart for both frames. -/
theorem SignedCharts.integral_factor_on_disk (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (m : ℕ) (hm : p.Coprime m) (γ : Unit → E) (hl : (m : E) • γ ∈ idealLattice E Unit)
    (x : (X → ℂ) → V₁) (hx : Continuous x)
    (D : IntegralMarkedDisk p (fun z ↦ C.point (x z)))
    (T : IntegralMarkedDisk p (fun z ↦ C.point (m • x z + realImage γ)))
    (hDT : T.point ≫ M.multiple m = D.point ≫ M.multiple (m ^ 2))
    {i : M.chart} (hi : LandsIn D.point (M.line.opens i))
    {B J : MvPowerSeries X ℂ} (hB : ReadsTaylor B (fun z ↦ C.basis (x z) i))
    (d : embValRing (p := p))
    (hJ : ReadsTaylor J (fun z ↦ (d : ℂ) * ratShift γ (C.sectionFunction S) (m • x z))) :
    ∃ H : MvPowerSeries X (valRingCp p), J.map ιₚ = (B.map ιₚ) ^ (m ^ 2) * seriesToCp H := by
  classical
  obtain ⟨j, hj⟩ := M.line.exists_landsIn T.point
  obtain ⟨k, hk⟩ := M.line.exists_landsIn (D.point ≫ M.multiple (m ^ 2))
  obtain ⟨U, hT⟩ := T.frame (M := M) m j k hj (hDT ▸ hk)
  obtain ⟨V, hD⟩ := D.frame (M := M) (m ^ 2) i k hi hk
  have hsec := (readsTaylor_C (X := X) (d : ℂ)).mul (T.reads (S j) (hS.1 j) hj)
  obtain ⟨c, hc, hcub⟩ := C.ratShift_power_frame S hS m p γ hl
  have h₀ := (hJ.pow (m ^ 2)).mul hT
  have h₃ := ((readsTaylor_C (X := X) c).mul (((hB.pow (m ^ 2)).mul hsec).pow (m ^ 2))).mul hD
  have heq := h₀.eq_of_germ h₃ (by
    have hmul (z : V₁) (N : ℕ) : C.point z ≫ M.multiple N = C.point (N • z) := by
      change (C.expMap z ≫ (N • 𝟙 M.group)).left = _
      simp only [comp_nsmul, Category.comp_id, SignedCharts.point, map_nsmul]
    have hi0 := D.lands_center hi
    have hj0 := T.lands_center hj
    have hk0 := D.lands_center (V := (M.multiple (m ^ 2)) ⁻¹ᵁ M.line.opens k) (landsIn_preimage.mpr hk)
    have hh (v : (X → ℂ) → V₁) (hv : Continuous v) (q : M.chart)
        (hvq : LandsIn (C.point (v 0)) (M.line.opens q)) :
        ∀ᶠ z : X → ℂ in 𝓝 0, LandsIn (C.point (v z)) (M.line.opens q) :=
      (hv.tendsto 0).eventually ((C.holomorphic _ (PointFn.isRegularOn_ofSection 0) hvq).1)
    filter_upwards [hh _ hx i hi0, hh (fun z ↦ m • x z + realImage γ) (hx.const_smul m |>.add continuous_const) j hj0,
      hh (fun z ↦ (m ^ 2) • x z) (hx.const_smul (m ^ 2)) k (hmul _ _ ▸ landsIn_preimage.mp hk0)]
      with z hzi hzj hzk
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [mul_pow, mul_assoc, hcub (x z) i j k hzi hzj hzk]
    simp only [mul_pow]
    ring)
  simpa only [map_pow] using ERH.exists_integral_factor_of_chart_units (hm.pow_right 2)
    J (B ^ (m ^ 2)) (MvPowerSeries.C d * S j _ T.point) U V c hc (by
      rw [map_mul, map_C, show embValRing.subtype d = (d : ℂ) from rfl]
      exact heq)

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent.CubicalFibreModel

open MvPowerSeries New.Parameters

variable {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M (P.E s))

local notation "Z₁" => P.Φ s × Unit

private theorem readsTaylor_jet (W : Space (P.E s) Unit 1) {f : 𝒮 W} (hf : f ∈ W.finitePart)
    (a : P.Φ s → ℂ) :
    ReadsTaylor (W.jetSeriesPi a f) (fun z ↦ entireTheta f (fun q ↦ a q.1 * z q)) := by
  intro v
  constructor
  · exact ((differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart hf)).comp
      (differentiable_pi.2 fun q ↦ (differentiable_id.mul_const (v q)).const_mul _)).analyticAt 0
  · have hv (G : MvPowerSeries (P.Φ s × Unit) ℂ) :
        rename (fun _ ↦ ()) (rescale v G) = G.subst (fun i ↦ v i • (PowerSeries.X : PowerSeries ℂ)) := by
      simp [PowerSeries.X, subst_comp_subst_apply, rename_eq_subst, rescale_eq_subst,
        subst_smul, subst_X, hasSubst_of_constantCoeff_zero]
    rw [hv]
    simp [Space.taylor_line_eq_subst_jetSeriesPi hf, linearSeries, PowerSeries.X,
      Pi.smul_apply, smul_eq_mul]

/-- A primitive reading of the signed integral section bounds the scalar which converts
it to the physical Weil vacuum. Its value is determined at that single torsion point. -/
theorem SignedCharts.exists_integral_vacuum_multiple (T : ThetaModel P s)
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1) :
    ∃ d : embValRing (p := p), let W := stdSpace (P.E s) Unit
      entireTheta (T.a • W.vacElem) = (d : ℂ) • C.sectionFunction S := by
  obtain ⟨γ, hγ⟩ := hunit
  have hn : C.sectionFunction S ≠ 0 := by intro h; simp [h] at hγ
  obtain ⟨b, ⟨hb, hF⟩, -⟩ := VacuumDescent.existsUnique_vacuumScalar_of_isThetaFunction hn (C.isThetaFunction hS)
  let W := stdSpace (P.E s) Unit
  have hmul : T.F_vac = (T.a / b) • C.sectionFunction S := by
    rw [← hF, smul_smul, div_mul_cancel₀ _ hb]
    rfl
  have hu : ‖ιₚ (ratShift γ T.F_vac 0)‖ ≤ 1 := T.torsion_readings p γ
  rw [hmul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, hγ, mul_one] at hu
  refine ⟨⟨T.a / b, hu⟩, ?_⟩
  change W.entireThetaHom (T.a • W.vacElem) = _
  rw [map_smul]
  exact hmul

/-- The rank-one section factor used by the Schur endpoint, obtained from integral
formal disks and a Taylor reading of the unshifted frame. The compatibilities are on
scheme points and regular germs, independent of whether the theta section vanishes. -/
theorem SignedCharts.clearedTorsionFactors (T : ThetaModel P s) (a r : P.Φ s → ℂ)
    (hr : ∀ τ, r τ ≠ 0) (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1)
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk p (fun z : Z₁ → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    {i : M.chart} (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := p)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * a q.1) * z q) i)) :
    HasClearedTorsionFactors T a 1 (fun τ ↦ ιₚ (r τ)) (B.map ιₚ) := by
  obtain ⟨d, hsect⟩ := C.exists_integral_vacuum_multiple T S hS hunit
  intro γ m hm hγ
  let W := stdSpace (P.E s) Unit
  let f := W.ϱ (finVec (finiteImage γ)) (T.a • W.vacElem)
  have hf : f ∈ W.finitePart := W.rho_finVec_mem_finitePart _
    (W.finitePart.smul_mem _ W.vacElem_mem_finitePart)
  have ht : m • (-γ) ∈ idealLattice (P.E s) Unit := by simpa only [smul_neg] using neg_mem hγ
  let J := W.jetSeriesPi (fun τ ↦ m * a τ) f
  let x (z : Z₁ → ℂ) (q : Z₁) := (r q.1 * a q.1) * z q
  have hl : (m : P.E s) • (-γ) ∈ idealLattice (P.E s) Unit := by
    simpa only [Nat.cast_smul_eq_nsmul] using ht
  obtain ⟨D', hD'⟩ := C.translated_disk hS x D m (-γ) hl
  have hJ : ReadsTaylor (J.rescale (fun q ↦ r q.1))
      (fun z ↦ (d : ℂ) * ratShift (-γ) (C.sectionFunction S) (m • x z)) := by
    have he : J.rescale (fun q ↦ r q.1) = W.jetSeriesPi (fun τ ↦ r τ * (m * a τ)) f :=
      (W.jetSeriesPi_mul_eq_rescale r _ f).symm
    have hcoords (z : Z₁ → ℂ) :
        (fun q : Z₁ ↦ r q.1 * ((m : ℂ) * a q.1) * z q) = m • x z := by
      funext q
      change _ = m • ((r q.1 * a q.1) * z q)
      rw [nsmul_eq_mul]
      ring
    have htheta : entireTheta f = ratShift (-γ) ((d : ℂ) • C.sectionFunction S) := (W.entireTheta_rho γ _).trans
      (congrArg (ratShift (-γ)) hsect)
    have hread := readsTaylor_jet (P := P) W hf (fun τ ↦ r τ * (m * a τ))
    rw [htheta] at hread
    simp only [hcoords, map_smul, Pi.smul_apply, smul_eq_mul] at hread
    rw [he]
    exact hread
  obtain ⟨H, hH⟩ := C.integral_factor_on_disk S hS m hm (-γ) hl
    x (by dsimp [x]; fun_prop) (C.originDisk x D) D' hD' hi hB d hJ
  let t (q : Z₁) := ιₚ (r q.1)
  have ht0 (q : Z₁) : t q ≠ 0 := (map_ne_zero _).2 (hr q.1)
  have htr : t * t⁻¹ = 1 := funext (fun q ↦ mul_inv_cancel₀ (ht0 q))
  have hrt : t⁻¹ * t = 1 := by rw [mul_comm, htr]
  refine ⟨(seriesToCp H).rescale t⁻¹, ⟨H, by rw [rescale_rescale, hrt, rescale_one]; rfl⟩, ?_⟩
  simp only [map_rescale] at hH
  change rescale t (J.map ιₚ) = rescale t (B.map ιₚ) ^ (m ^ 2) * seriesToCp H at hH
  have h := congrArg (rescale t⁻¹) hH
  change rescale (1 : Z₁ → ℂ_[p]) (J.map ιₚ) = _
  rw [rescale_one, RingHom.id_apply]
  simpa only [map_mul, map_pow, rescale_rescale, htr, rescale_one, RingHom.id_apply] using h

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.AuxPrimeMarked

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- Choose complex algebraic radii with the prescribed marked valuations. The
same complex scales enter the analytic Taylor disk and its finite reading. -/
theorem exists_complex_scales : ∃ r : P.Φ s → ℂ, ∀ τ,
    r τ ^ denom P s = (P.d : ℂ) ^ numer P s τ ∧
    ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((numer P s τ : ℝ) / denom P s)) := by
  obtain ⟨t, ht⟩ := exists_scales P s
  choose r hr using fun τ ↦ IsAlgClosed.exists_pow_nat_eq ((P.d : ℂ) ^ numer P s τ) (denom_pos P s)
  refine ⟨r, fun τ ↦ ⟨hr τ, ?_⟩⟩
  rw [← (ht τ).2]
  have H : ‖ιₚ (r τ)‖ ^ denom P s = ‖(t τ : ℂ_[P.d])‖ ^ denom P s := by
    rw [← norm_pow, ← norm_pow, ← map_pow, hr, map_pow, map_natCast, (ht τ).1]
  exact le_antisymm (le_of_pow_le_pow_left₀ (denom_pos P s).ne' (norm_nonneg _) H.le)
    (le_of_pow_le_pow_left₀ (denom_pos P s).ne' (norm_nonneg _) H.ge)

end ERH.AuxPrimeMarked

namespace ERH.VacuumDescent.CubicalFibreModel

open MvPowerSeries New.Parameters

variable {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M (P.E s))

local notation "Z₁" => P.Φ s × Unit

/-- The remaining local geometry of the unshifted basis at the auxiliary prime.
The disk and the source-labelled expansion refer to the same chart at the origin. -/
def SignedCharts.HasMarkedAuxBasis (a : P.Φ s → ℂ) : Prop :=
  ∃ (r : P.Φ s → ℂ) (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk P.d (fun z : Z₁ → ℂ ↦
      (C.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart),
    (∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
    LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := P.d)).left) (M.line.opens i) ∧
    ReadsTaylor (B.rescale (fun q ↦ r q.1)) (fun z ↦ C.basis (fun q ↦ (r q.1 * a q.1) * z q) i) ∧
    Nonempty (AuxPrimeMarked.BlockFactors P s (fun τ ↦ ιₚ (r τ)) (B.map ιₚ))

/-- The marked basis on a primitive signed section supplies the exact endpoint input.
Only one unit reading is required to calibrate the physical vacuum. -/
theorem SignedCharts.HasMarkedAuxBasis.rankOneForm {a : P.Φ s → ℂ} (h : C.HasMarkedAuxBasis a)
    (T : ThetaModel P s) (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (C.sectionFunction S) 0)‖ = 1) : AuxPrimeRankOneForm T a := by
  obtain ⟨r, B, D, i, hr, hi, hB, ⟨G⟩⟩ := h
  obtain ⟨l, hpat⟩ := G.patternForm
  refine ⟨_, 1, _, l, hr, by simp, hpat, C.clearedTorsionFactors T a r ?_ S hS hunit B D hi hB⟩
  intro τ h
  have hpos : 0 < ‖ιₚ (r τ)‖ := (hr τ).symm ▸ Real.rpow_pos_of_pos (Nat.cast_pos.mpr P.d_prime.pos) _
  simp [h] at hpos

end ERH.VacuumDescent.CubicalFibreModel
