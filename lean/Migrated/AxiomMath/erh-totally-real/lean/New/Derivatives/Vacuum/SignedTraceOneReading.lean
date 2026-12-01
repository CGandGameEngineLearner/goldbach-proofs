import New.Derivatives.Vacuum.GeometricCMJetConjugation

/-! # The normalized unsquared trace-one reading -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space Filter Topology

namespace ERH.VacuumDescent.CubicalFibreModel

variable {S : Scheme.{0}} (M : CubicalFibreModel S)

/-- The two copies of a trace-one frame give the four factors of the square
bundle in their original order. -/
private def halfIndex {I : Type} (j : ((Fin 4 → I) × (Fin 2 → I)) × (Fin 2 → I))
    (u : Fin 2) : ((Fin 2 → I) × I) × I :=
  ((fun a ↦ j.1.1 (![![0, 1], ![2, 3]] u a), j.1.2 u), j.2 u)

private theorem square_traceOneFrame {b c : M.X ⟶ M.X}
    {w : ((Fin 2 → M.chart) × M.chart) × M.chart → PointFn M.X}
    (hw : (((M.line.pow 2).mul (M.line.pull b)).mul (M.line.pull c).inv).IsFrame w) :
    (M.traceOneSquareBundle b c).IsFrame
      (fun j R t ↦ w (halfIndex j 0) R t * w (halfIndex j 1) R t) := by
  let N := ((M.line.pow 2).mul (M.line.pull b)).mul (M.line.pull c).inv
  have land j (R : CommRingCat) (t : Spec R ⟶ M.X)
      (h : LandsIn t ((M.traceOneSquareBundle b c).opens j)) (u : Fin 2) :
      LandsIn t (N.opens (halfIndex j u)) := by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (landsIn_inf.mp h).imp_left landsIn_inf.mp
    exact landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨(landsIn_iInf _).mpr (fun _ ↦ (landsIn_iInf _).mp h₁ _),
      (landsIn_iInf _).mp h₂ u⟩, (landsIn_iInf _).mp h₃ u⟩
  refine ⟨⟨fun j R T f t ht ↦ ?_, fun j k R t hj hk ↦ ?_⟩,
    fun j R t hj ↦ (hw.2 _ _ _ (land j R t hj 0)).mul (hw.2 _ _ _ (land j R t hj 1))⟩
  · exact (congrArg₂ (· * ·) (hw.1.1 _ f t (land j R t ht 0))
      (hw.1.1 _ f t (land j R t ht 1))).trans (map_mul f.hom _ _).symm
  · change w (halfIndex j 0) R t * w (halfIndex j 1) R t = _
    rw [hw.1.2 _ _ R t (land j R t hj 0) (land k R t hk 0),
        hw.1.2 _ _ R t (land j R t hj 1) (land k R t hk 1)]
    simp only [halfIndex, traceOneSquareBundle, LineBundle.mul_transition, LineBundle.inv_transition,
      LineBundle.pow, LineBundle.pi_transition, LineBundle.pull_transition, PointFn.pull,
      Pi.mul_apply, Finset.prod_apply, Fin.prod_univ_four, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {ι : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- A frame of the unsquared line realizes the analytic reading itself.
Both sides have value one at the origin, fixing the sign of their square roots. -/
theorem SignedCharts.traceOneFrame_normalized (C : SignedCharts ι M E)
    (b : 𝓞 E) (tr : b + star b = 1) {f g : M.X ⟶ M.X}
    (hf : ∀ z, C.point z ≫ f = C.point (cmActionFock E Unit b z))
    (hg : ∀ z, C.point z ≫ g = C.point (z + cmActionFock E Unit b z))
    {w : ((Fin 2 → M.chart) × M.chart) × M.chart → PointFn M.X}
    (hw : (((M.line.pow 2).mul (M.line.pull f)).mul (M.line.pull g).inv).IsFrame w)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) :
    ∀ᶠ z in 𝓝 0,
      let h := fun v ↦ C.basis v i / C.basis 0 i
      h z ^ 2 * h (cmActionFock E Unit b z) / h (z + cmActionFock E Unit b z) =
        w ((fun _ ↦ i, i), i) (.of ℂ) (C.point 0) / w ((fun _ ↦ i, i), i) (.of ℂ) (C.point z) := by
  let B := cmActionFock E Unit b
  let j : ((Fin 2 → M.chart) × M.chart) × M.chart := ((fun _ ↦ i, i), i)
  let h := fun z ↦ C.basis z i / C.basis 0 i
  let W := fun z ↦ w j (.of ℂ) (C.point z)
  have land : LandsIn (C.point 0) ((((M.line.pow 2).mul (M.line.pull f)).mul (M.line.pull g).inv).opens j) :=
    landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨(landsIn_iInf _).mpr (fun _ ↦ hi),
      landsIn_preimage.mpr (by simpa only [hf, map_zero] using hi)⟩,
      landsIn_preimage.mpr (by simpa only [hg, map_zero, add_zero] using hi)⟩
  have hw0 : W 0 ≠ 0 := (hw.2 j _ _ land).ne_zero
  have hW : ContinuousAt W 0 := (C.holomorphic 0 (hw.1.1 j) land).2.continuousAt
  have hh : ContinuousAt h 0 := (C.analytic 0 i hi).continuousAt.div_const _
  have hB : ContinuousAt B 0 := B.continuous.continuousAt
  have h0 : h 0 = 1 := div_self (C.nonzero 0 i hi)
  have plus : ContinuousAt (fun z ↦ h z ^ 2 * h (B z) / h (z + B z) + W 0 / W z) 0 := by
    apply ContinuousAt.add _ (continuousAt_const.div hW hw0)
    apply ContinuousAt.div ((hh.pow 2).mul (hh.comp_of_eq hB (map_zero B)))
    · exact hh.comp_of_eq (continuousAt_id.add hB) (by simp)
    · simp [h0]
  have pos := plus.eventually_ne (show h 0 ^ 2 * h (B 0) / h (0 + B 0) + W 0 / W 0 ≠ 0 by
    simp [h0, hw0])
  filter_upwards [C.traceOneSquare_normalized_eq b tr hf hg (square_traceOneFrame M hw) hi, pos] with z hz hn
  change (h z ^ 2 * h (B z) / h (z + B z)) ^ 2 = W 0 * W 0 / (W z * W z) at hz
  rw [← sq, ← sq, ← div_pow] at hz
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ hz).resolve_right (fun he ↦ hn (by rw [he]; ring))

open ERH.IntrinsicWeil ERH.PhysicalTransport New.MarkedFrame MvPowerSeries

private theorem origin_alongLine [NumberField K] (C : SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) (v : InfinitePlace E × Unit → ℂ) :
    alongLine v (originFrameSeries C a hi) =
      taylorAtZero (fun r : ℂ ↦ C.basis (r • ((fun p ↦ a p.1) * v)) i) := by
  let z := fun p : InfinitePlace E × Unit ↦ a p.1
  have analytic : AnalyticAt ℂ (fun w ↦ C.basis (z * w) i) 0 :=
    (C.analytic 0 i hi).comp_of_eq ((analyticAt_const (v := z)).mul analyticAt_id) (mul_zero z)
  refine ((exists_lineTaylor analytic).choose_spec v).trans (congrArg taylorAtZero (funext fun r ↦ ?_))
  apply congrArg (fun q ↦ C.basis q i)
  ext q
  simp [Pi.mul_apply, Pi.smul_apply]
  ring

/-- The normalized marked frame has constant coefficient one at every scale. -/
theorem SignedCharts.normalizedOriginFrameUnit_constantCoeff [NumberField K]
    (C : SignedCharts ι M E) (a : InfinitePlace E → ℂ) {i : M.chart}
    (hi : LandsIn (C.point 0) (M.line.opens i)) :
    constantCoeff (normalizedOriginFrameUnit C a hi).val = 1 := by
  unfold normalizedOriginFrameUnit
  exact (show ∀ (H : MvPowerSeries (InfinitePlace E × Unit) ℂ) (h : constantCoeff H = 1),
    constantCoeff (unitOfConstantCoeffOne H h).val = 1 from fun H h ↦
      (congrArg constantCoeff (show (unitOfConstantCoeffOne H h).val = H from IsUnit.unit_spec _)).trans h) _ _

/-- On the canonical Taylor point the unsquared ratio is the inverse of the
origin-normalized arithmetic frame coefficient. The scale in each marked
direction is arbitrary. -/
theorem SignedCharts.traceOneRatio_on_originTaylorPoint [NumberField K] (C : SignedCharts ι M E)
    (b : 𝓞 E) (tr : b + star b = 1) {f g : M.X ⟶ M.X}
    (hf : ∀ z, C.point z ≫ f = C.point (cmActionFock E Unit b z))
    (hg : ∀ z, C.point z ≫ g = C.point (z + cmActionFock E Unit b z))
    {w : ((Fin 2 → M.chart) × M.chart) × M.chart → PointFn M.X}
    (hw : (((M.line.pow 2).mul (M.line.pull f)).mul (M.line.pull g).inv).IsFrame w)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) (a : InfinitePlace E → ℂ) :
    let R := w ((fun _ ↦ i, i), i) _ (originTaylorPoint C a)
    (traceOneRatioPow 1 (normalizedOriginFrameUnit C a hi) (fun p ↦ Φ p.1 (b : E))).val *
      ((constantCoeff R)⁻¹ • R) = 1 := by
  let j : ((Fin 2 → M.chart) × M.chart) × M.chart := ((fun _ ↦ i, i), i)
  let x := originTaylorPoint C a
  let z := fun p : InfinitePlace E × Unit ↦ a p.1
  let β := fun p : InfinitePlace E × Unit ↦ Φ p.1 (b : E)
  let F := normalizedOriginFrameUnit C a hi
  let R := w j _ x
  have hT := isTaylorPoint_originTaylorPoint C a
  have hi₀ : LandsIn (C.point 0) (M.line.opens i) := hi
  have hi₁ : LandsIn (C.point 0) ((M.line.pull f).opens i) :=
    landsIn_preimage.mpr (by simpa only [hf, map_zero] using hi)
  have hi₂ : LandsIn (C.point 0) ((M.line.pull g).opens i) :=
    landsIn_preimage.mpr (by simpa only [hg, map_zero, add_zero] using hi)
  have land {U : M.X.Opens} (h : LandsIn (C.point 0) U) : LandsIn x U :=
    (hT (by simpa only [mul_zero] using h)).1
  have hr : constantCoeff R ≠ 0 := (isUnit_iff_constantCoeff.mp (hw.2 j _ x (land
    (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨(landsIn_iInf _).mpr (fun _ ↦ hi₀), hi₁⟩, hi₂⟩)))).ne_zero
  have val (H : MvPowerSeries (InfinitePlace E × Unit) ℂ) (h : constantCoeff H = 1) :
      (unitOfConstantCoeffOne H h).val = H := IsUnit.unit_spec _
  have norm (v : InfinitePlace E × Unit → ℂ) : alongLine v F.val = taylorAtZero (fun r : ℂ ↦ C.basis (r • (z * v)) i / C.basis 0 i) := by
    simp only [F, normalizedOriginFrameUnit, val, smul_eq_C_mul,
      map_mul, New.MarkedFrame.alongLine_C, origin_alongLine C a hi]
    ext n
    simp only [PowerSeries.coeff_C_mul, coeff_taylorAtZero, div_eq_mul_inv]
    rw [show (fun r : ℂ ↦ C.basis (r • (z * v)) i * (C.basis 0 i)⁻¹) =
        (C.basis 0 i)⁻¹ • fun r : ℂ ↦ C.basis (r • (z * v)) i by funext r; exact mul_comm ..,
      iteratedDeriv_const_smul_field, smul_eq_mul]
    ring
  have square := C.traceOneRatioPow_two_series_eq b tr hf hg (square_traceOneFrame M hw) hi a F norm x
    (land (landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨(landsIn_iInf _).mpr (fun _ ↦ hi₀),
      (landsIn_iInf _).mpr (fun _ ↦ hi₁)⟩, (landsIn_iInf _).mpr (fun _ ↦ hi₂)⟩))
    (IsTaylorPoint.readsMarkedGerms z hT)
  let Q := (traceOneRatioPow 1 F β).val
  have eq : Q ^ 2 * ((constantCoeff (R * R))⁻¹ • (R * R)) = 1 := by
    change (traceOneRatioPow 2 F β).val * ((constantCoeff (R * R))⁻¹ • (R * R)) = 1 at square
    simpa only [Q, traceOneRatioPow, pow_one, Units.val_pow_eq_pow_val] using square
  let U := (constantCoeff R)⁻¹ • R
  have sqU : U ^ 2 = (constantCoeff (R * R))⁻¹ • (R * R) := by
    simp only [U, smul_eq_C_mul, map_mul, mul_inv_rev, sq]
    ring
  have ok : (Q * U) ^ 2 = 1 ^ 2 := by rw [mul_pow, sqU, eq, one_pow]
  refine (eq_or_eq_neg_of_sq_eq_sq _ _ ok).resolve_right ?_
  intro bad
  have hF₀ := C.normalizedOriginFrameUnit_constantCoeff a hi
  have hcc := congrArg constantCoeff bad
  rw [map_mul, show constantCoeff Q = 1 from constantCoeff_traceOneRatioPow 1 F hF₀ β,
    show constantCoeff U = 1 by simp [U, smul_eq_C_mul, hr], map_neg, map_one] at hcc
  norm_num at hcc

/-- The trace-one chart containing the origin also contains the canonical
formal point for every scale. -/
private theorem traceOneTaylorLands [NumberField K] (C : SignedCharts ι M E)
    (b : 𝓞 E) {f g : M.X ⟶ M.X}
    (hf : ∀ z, C.point z ≫ f = C.point (cmActionFock E Unit b z))
    (hg : ∀ z, C.point z ≫ g = C.point (z + cmActionFock E Unit b z))
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) (a : InfinitePlace E → ℂ) :
    LandsIn (originTaylorPoint C a) ((((M.line.pow 2).mul (M.line.pull f)).mul (M.line.pull g).inv).opens
      ((fun _ ↦ i, i), i)) := by
  refine ((isTaylorPoint_originTaylorPoint C a) ?_).1
  simp only [mul_zero]
  exact landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨(landsIn_iInf _).mpr (fun _ ↦ hi),
    landsIn_preimage.mpr (by simpa only [hf, map_zero] using hi)⟩,
    landsIn_preimage.mpr (by simpa only [hg, map_zero, add_zero] using hi)⟩

private theorem transport_inverse_reading {X Y : Type} [Fintype X] [Fintype Y] {S : Scheme.{0}}
    (σ : ℂ ≃+* ℂ) (e : X ≃ Y) {g : PointFn S} {U : S.Opens} (reg : g.IsRegularOn U)
    {x : Spec (.of (MvPowerSeries X ℂ)) ⟶ S} {x' : Spec (.of (MvPowerSeries Y ℂ)) ⟶ S}
    (hx : LandsIn x U) (hx' : LandsIn x' U)
    (matched : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ x')
    {q : MvPowerSeries X ℂ} {q' : MvPowerSeries Y ℂ}
    (h₁ : q * ((constantCoeff (g _ x))⁻¹ • g _ x) = 1)
    (h₂ : q' * ((constantCoeff (g _ x'))⁻¹ • g _ x') = 1) :
    q.map (σ : ℂ →+* ℂ) = q'.rename e.symm := by
  let r := g _ x
  let r' := g _ x'
  have raw : r.map (σ : ℂ →+* ℂ) = r'.rename e.symm := by
    have h := reg (CommRingCat.ofHom (MvPowerSeries.map (σ : ℂ →+* ℂ))) x hx
    have h' := reg (CommRingCat.ofHom (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom) x' hx'
    exact h.symm.trans ((congrArg (g _) matched).trans h')
  have hc : σ (constantCoeff r) = constantCoeff r' := by
    simpa only [constantCoeff_map, constantCoeff_rename, RingEquiv.coe_toRingHom] using congrArg constantCoeff raw
  have normal : ((constantCoeff r)⁻¹ • r).map (σ : ℂ →+* ℂ) = ((constantCoeff r')⁻¹ • r').rename e.symm := by
    simp only [smul_eq_C_mul, map_mul, map_C, rename_C, raw, map_inv₀]
    change MvPowerSeries.C (σ (constantCoeff r))⁻¹ * _ = _
    rw [hc]
  have h := congrArg (MvPowerSeries.map (σ : ℂ →+* ℂ)) h₁
  have h' := congrArg (MvPowerSeries.rename (R := ℂ) e.symm) h₂
  rw [map_mul, map_one, normal] at h
  rw [map_mul, map_one] at h'
  exact left_inv_eq_right_inv h ((mul_comm _ _).trans h')

/-- A matched pair of origin Taylor points carries the unsquared chart ratio
to its conjugate, coefficient by coefficient. The two charts use the same
arithmetic frame. -/
theorem SignedCharts.traceOneRatio_transport [NumberField K]
    {E' : Type} [Field E'] [CMType E'] [WeilData E'] {ι' : K →+* ℂ}
    (C : SignedCharts ι M E) (C' : SignedCharts ι' M E')
    (b : 𝓞 E) (b' : 𝓞 E') (tr : b + star b = 1) (tr' : b' + star b' = 1)
    {f g : M.X ⟶ M.X}
    (hf : ∀ z, C.point z ≫ f = C.point (cmActionFock E Unit b z))
    (hg : ∀ z, C.point z ≫ g = C.point (z + cmActionFock E Unit b z))
    (hf' : ∀ z, C'.point z ≫ f = C'.point (cmActionFock E' Unit b' z))
    (hg' : ∀ z, C'.point z ≫ g = C'.point (z + cmActionFock E' Unit b' z))
    {w : ((Fin 2 → M.chart) × M.chart) × M.chart → PointFn M.X}
    (hw : (((M.line.pow 2).mul (M.line.pull f)).mul (M.line.pull g).inv).IsFrame w)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i))
    (hi' : LandsIn (C'.point 0) (M.line.opens i)) (a : InfinitePlace E → ℂ) (a' : InfinitePlace E' → ℂ)
    (σ : ℂ ≃+* ℂ) (e : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit)
    (matched : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ originTaylorPoint C a =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ originTaylorPoint C' a') :
    (traceOneRatioPow 1 (normalizedOriginFrameUnit C a hi) (fun p ↦ Φ p.1 (b : E))).val.map (σ : ℂ →+* ℂ) =
      (traceOneRatioPow 1 (normalizedOriginFrameUnit C' a' hi') (fun p ↦ Φ p.1 (b' : E'))).val.rename e.symm := by
  let j : ((Fin 2 → M.chart) × M.chart) × M.chart := ((fun _ ↦ i, i), i)
  have h₁ := C.traceOneRatio_on_originTaylorPoint b tr hf hg hw hi a
  have h₂ := C'.traceOneRatio_on_originTaylorPoint b' tr' hf' hg' hw hi' a'
  exact transport_inverse_reading σ e (hw.1.1 j) (traceOneTaylorLands C b hf hg hi a)
    (traceOneTaylorLands C' b' hf' hg' hi' a') matched h₁ h₂

private theorem doubling_origin [NumberField K] (C : SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) :
    let x := originTaylorPoint C a
    let V := ((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)
    let R := M.frame 2 (fun _ ↦ i, i) _ x
    let F := (normalizedOriginFrameUnit C a hi).val
    LandsIn x V ∧ ∃ d : MvPowerSeries (InfinitePlace E × Unit) ℂ,
      d * ((constantCoeff R)⁻¹ • R) = 1 ∧ F ^ 4 = d * rescale (fun _ ↦ (2 : ℂ)) F := by
  intro x V R F
  have hT := isTaylorPoint_originTaylorPoint C a
  have hi₀ : LandsIn (C.point 0) V := C.frame_lands (N := 2) hi (by simpa only [nsmul_zero] using hi)
  have hx : LandsIn x V := (hT (by simpa only [mul_zero] using hi₀)).1
  refine ⟨hx, ?_⟩
  have shift : shiftedBasis C 0 i = fun w ↦ C.basis w i := by
    funext w
    change Complex.exp (-(fockForm _ (realImage (-0)) w + fockForm _ (realImage (-0)) (realImage (-0)) / 2)) *
      C.basis (w + realImage (-0)) i = _
    simp [realImage_zero]
  have hread : ReadsMarkedGerms C.point (fun p ↦ a p.1) x := IsTaylorPoint.readsMarkedGerms _ hT
  obtain ⟨_, hu, hpow⟩ := signedCharts_normalized_shiftedBasis_power_series_eq C 0 (N := 2) (by decide)
    (by simp) (by simpa only [neg_zero, realImage_zero] using hi) hi a _ _ (origin_alongLine C a hi)
    (by simpa only [shift] using origin_alongLine C a hi) x hx
    (by intro U; simpa only [neg_zero, realImage_zero, add_zero] using hread (U := U))
    (isUnit_iff_constantCoeff.mp ((M.cubical 2).2 _ _ x hx)).ne_zero
  let d := (hu.unit⁻¹).val
  have inv : d * ((constantCoeff R)⁻¹ • R) = 1 := by rw [← hu.unit_spec]; exact Units.inv_mul _
  refine ⟨d, inv, ?_⟩
  have val : F = (C.basis 0 i)⁻¹ • originFrameSeries C a hi := IsUnit.unit_spec _
  rw [val, show (4 : ℕ) = 2 ^ 2 by decide]
  simp only [shift, Nat.cast_ofNat] at hpow
  rw [← hpow, mul_left_comm, inv, mul_one]

/-- The doubling frame fixes the higher terms once the trace-one ratios
match. All coefficients of the normalized complex basis then conjugate. -/
theorem SignedCharts.originFrame_transport [NumberField K]
    {E' : Type} [Field E'] [CMType E'] [WeilData E'] {ι' : K →+* ℂ}
    (C : SignedCharts ι M E) (C' : SignedCharts ι' M E')
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i))
    (hi' : LandsIn (C'.point 0) (M.line.opens i)) (a : InfinitePlace E → ℂ) (a' : InfinitePlace E' → ℂ)
    (σ : ℂ ≃+* ℂ) (e : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit)
    (matched : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ originTaylorPoint C a =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ originTaylorPoint C' a')
    {β : InfinitePlace E × Unit → ℂ} {β' : InfinitePlace E' × Unit → ℂ}
    (compat : ∀ j, σ (β j) = β' (e j)) (nonres : ∀ j l, β j + β l ≠ 1)
    (trace : (traceOneRatioPow 1 (normalizedOriginFrameUnit C a hi) β).val.map (σ : ℂ →+* ℂ) =
      (traceOneRatioPow 1 (normalizedOriginFrameUnit C' a' hi') β').val.rename e.symm) :
    (normalizedOriginFrameUnit C a hi).val.map (σ : ℂ →+* ℂ) =
      (normalizedOriginFrameUnit C' a' hi').val.rename e.symm := by
  obtain ⟨hx, d, inv, cub⟩ := doubling_origin C a hi
  obtain ⟨hx', d', inv', cub'⟩ := doubling_origin C' a' hi'
  exact frameSeries_map_eq_rename_of_cubical_and_traceOneRatioPow σ e 1 one_ne_zero _ _
    (C.normalizedOriginFrameUnit_constantCoeff a hi) (C'.normalizedOriginFrameUnit_constantCoeff a' hi')
    cub cub' (transport_inverse_reading σ e ((M.cubical 2).1.1 _) hx hx' matched inv inv') compat nonres trace

end ERH.VacuumDescent.CubicalFibreModel
