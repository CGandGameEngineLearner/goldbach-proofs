import New.Derivatives.Divisibility.CubicalMultiplication
import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Sharpness.OneCurve

/-! # The Cartier predecessor term on a CM field -/

noncomputable section

open New New.Raynaud NumberField MvPowerSeries
open scoped Classical

namespace ERH

variable (E : Type) [Field E] [CMType E] (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
  (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)

private abbrev W := cmFieldTorusWord E p hu

/-- Extend the Teichmüller character to the unmarked positions as well. -/
private def posWeight (γ : cmSimilitudeTorus E p hu) :
    TorusPos (W E p hu).m (W E p hu).h → ℂ_[p]ˣ
  | .inl ⟨i, x⟩ => teichmullerInert E p hu i (γ.1.1 i) ^ p ^ x.val
  | .inr ⟨j, x, false⟩ => teichmullerSplit E p hu j (γ.1.2.1 j).1 ^ p ^ x.val
  | .inr ⟨j, x, true⟩ => teichmullerSplit E p hu j (γ.1.2.1 j).2 ^ p ^ x.val

private theorem posWeight_mark (γ : cmSimilitudeTorus E p hu)
    (r : (W E p hu).toNativeCMWord.Mark) :
    cmTorusWeight E p hu (cmFieldTorus_markEquiv E p hu r) γ = posWeight E p hu γ r.1 := by
  unfold cmTorusWeight
  rw [Equiv.symm_apply_apply]
  rcases r with ⟨⟨i,x⟩ | ⟨j,x,o⟩, hr⟩
  · rfl
  · dsimp only [TorusCMWord.markEquiv, Equiv.coe_fn_mk, New.Raynaud.markData]
    have h : (W E p hu).bZ' j x.val = 1 ↔ o = false := hr
    cases o with
    | false => rw [ite_eq_left (h.mpr rfl)]; rfl
    | true => rw [ite_eq_right (fun hb ↦ (by simpa using h.mp hb))]; rfl

omit [PadicPlace p] in
private lemma frobPow_succ {K : Type} [Field K] [Fintype K] {L : ℕ}
    (hc : Fintype.card K = p ^ L) (χ : Kˣ →* ℂ_[p]ˣ) (v : Kˣ) (x : Fin L) :
    χ v ^ p ^ ((x.val + 1) % L) = (χ v ^ p ^ x.val) ^ p := by
  rw [← pow_mul, ← pow_succ]
  by_cases hh : x.val + 1 < L
  · rw [Nat.mod_eq_of_lt hh]
  · have he : x.val + 1 = L := by omega
    rw [he, Nat.mod_self, pow_zero, pow_one, ← hc, ← map_pow]
    congr 1
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using (FiniteField.pow_card (v : K)).symm

private theorem posWeight_g (γ : cmSimilitudeTorus E p hu)
    (r : TorusPos (W E p hu).m (W E p hu).h) :
    posWeight E p hu γ ((W E p hu).toNativeCMWord.g r) = (posWeight E p hu γ r) ^ p := by
  rcases r with ⟨i,x⟩ | ⟨j,x,o⟩
  · exact frobPow_succ p (K := CMResFieldInert E p i)
      (@card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i)) (teichmullerInert E p hu i) _ x
  · cases o <;> exact frobPow_succ p (K := CMResFieldSplit E p j)
      (@card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j)) (teichmullerSplit E p hu j) _ x

/-- The scalar minus identity is a norm-one similitude at odd unramified primes. -/
theorem exists_neg_similitude (hp3 : 3 ≤ p) :
    ∃ γ : cmSimilitudeTorus E p hu, cmTorusNorm E p hu γ = 1 ∧
      ∀ τ, cmTorusWeight E p hu τ γ = -1 := by
  have ho : Odd p := hp.out.odd_of_ne_two (by omega)
  have neg (K : Type) [Field K] [CharP K p] (f : Kˣ →* ℂ_[p]ˣ) (hf : Function.Injective f) :
      f (-1) = -1 := by
    have hsq : ((f (-1) : ℂ_[p]ˣ) : ℂ_[p]) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      simp
    apply Units.ext
    apply (sq_eq_one_iff.mp hsq).resolve_left
    intro h
    have hu' : (-1 : Kˣ) = 1 := hf ((Units.ext h).trans f.map_one.symm)
    have : Fact (2 < p) := ⟨hp3⟩
    exact CharP.neg_one_ne_one K p (congrArg Units.val hu')
  let γ : cmSimilitudeTorus E p hu := ⟨⟨fun _ ↦ -1, fun _ ↦ (-1,-1), 1⟩, by
    constructor
    · intro i
      change (-1 : (CMResFieldInert E p i)ˣ) ^ (p ^ (W E p hu).m i + 1) = _
      rw [pow_succ, ho.pow.neg_one_pow]
      simp
    · intro j
      change (-1 : (CMResFieldSplit E p j)ˣ) * (-1) = _
      simp⟩
  refine ⟨γ, (teichmullerZMod p).map_one, fun τ ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (cmFieldTorus_markEquiv E p hu).surjective τ
  rw [posWeight_mark]
  rcases r with ⟨⟨i,x⟩ | ⟨j,x,o⟩, hr⟩
  · change teichmullerInert E p hu i (-1) ^ p ^ x.val = -1
    rw [neg _ _ (teichmullerInert_injective E p hu i), ho.pow.neg_one_pow]
  · cases o <;> change teichmullerSplit E p hu j (-1) ^ p ^ x.val = -1 <;>
      rw [neg _ _ (teichmullerSplit_injective E p hu j), ho.pow.neg_one_pow]

/-- The native predecessor term has the Teichmüller character of its target at every
mark, also when the two sides of a split prime have different words. -/
theorem cmTorusWeight_pred_pow (γ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E) :
    let V := cmFieldWord E p
    let m := (cmFieldWord_markEquiv E p).symm τ
    cmTorusWeight E p hu (cmFieldWord_markEquiv E p (V.predMark m)) γ ^ p ^ V.predExp m =
      cmTorusWeight E p hu τ γ := by
  intro V m
  let T := (W E p hu).toNativeCMWord
  let r := (cmFieldTorus_markEquiv E p hu).symm τ
  rw [← cmFieldTorus_predExp_eq E p hu τ, ← cmFieldTorus_predMark_eq E p hu τ,
    posWeight_mark]
  conv_rhs => rw [← (cmFieldTorus_markEquiv E p hu).apply_symm_apply τ, posWeight_mark]
  have hback (j : ℕ) (v : TorusPos (W E p hu).m (W E p hu).h) :
      posWeight E p hu γ (T.g.symm^[j] v) ^ p ^ j = posWeight E p hu γ v := by
    induction j generalizing v with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply, pow_succ, pow_mul, ih,
        ← posWeight_g E p hu γ (T.g.symm v), T.g.apply_symm_apply]
  let n := T.predExp r
  have hpred : (T.predMark r).1 = T.g.symm^[n] r.1 :=
    (Function.iterate_succ_apply T.g.symm _ _).symm
  change posWeight E p hu γ (T.predMark r).1 ^ p ^ n = _
  rw [hpred, hback]

/-- Coefficients of the higher terms of the multiplication law in torus eigenparameters.
The unit factor allows the radius parameter in each coordinate to have its physical value. -/
structure CMCartierParameters where
  scaleUnit : InfinitePlace E → (valRingCp p)ˣ
  correction (τ : InfinitePlace E) :
    {d : InfinitePlace E →₀ ℕ // 2 ≤ d.degree ∧
      monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ} → valRingCp p

namespace CMCartierParameters

variable {E p hu} (C : CMCartierParameters E p hu)

/-- Full Cartier parameter, including its unit part. -/
def scale (τ : InfinitePlace E) : valRingCp p :=
  (C.scaleUnit τ : valRingCp p) * (W E p hu).varpi p ^
    (W E p hu).radiusExp p ((cmFieldTorus_markEquiv E p hu).symm τ)

theorem norm_scale (τ : InfinitePlace E) :
    ‖(C.scale τ : ℂ_[p])‖ = (p : ℝ) ^ (-(cmFieldWord E p).radius p
      ((cmFieldWord_markEquiv E p).symm τ)) := by
  change ‖((C.scaleUnit τ : valRingCp p) : ℂ_[p]) *
    (((W E p hu).varpi p ^ _ : valRingCp p) : ℂ_[p])‖ = _
  rw [norm_mul, isUnit_integer_iff_norm_eq_one.mp (C.scaleUnit τ).isUnit, one_mul,
    TorusCMWord.norm_varpi_pow_radiusExp, cmFieldTorus_radius_eq]

/-- Extend the higher coefficients by zero off their character and degree. -/
def remainder (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) (valRingCp p) :=
  fun d ↦ if h : 2 ≤ d.degree ∧
    monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ
    then C.correction τ ⟨d, h⟩ else 0

theorem remainder_low (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree < 2) :
    coeff d (C.remainder τ) = 0 := by
  change (if h : _ then _ else _) = _
  rw [dite_eq_right (fun h ↦ (Nat.not_le_of_lt hd) h.1)]

/-- Nonlinear part of the multiplication series in the strict chart. -/
def nonlinear (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) (valRingCp p) :=
  let m := (cmFieldWord_markEquiv E p).symm τ
  (-(X (cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark m)) ^ p ^ (cmFieldWord E p).predExp m)) +
    (p : valRingCp p) • C.remainder τ

theorem nonlinear_low (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree < 2) :
    coeff d (seriesToCp (C.nonlinear τ)) = 0 := by
  have hq : 2 ≤ p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ) :=
    hp.out.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) p)
  change ((coeff d (C.nonlinear τ) : valRingCp p) : ℂ_[p]) = 0
  rw [nonlinear, map_add, map_neg, coeff_X_pow, coeff_smul, C.remainder_low τ d hd,
    ite_eq_right, neg_zero, mul_zero, add_zero]
  · rfl
  · rintro rfl
    rw [Finsupp.degree_single] at hd
    omega

theorem nonlinear_equivariant (γ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E) :
    rescale (fun σ ↦ (cmTorusWeight E p hu σ γ : ℂ_[p])) (seriesToCp (C.nonlinear τ)) =
      (cmTorusWeight E p hu τ γ : ℂ_[p]) • seriesToCp (C.nonlinear τ) := by
  ext d
  rw [coeff_rescale, coeff_smul]
  by_cases h : monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ
  · have he := congrArg (fun χ : cmSimilitudeTorus E p hu →* ℂ_[p]ˣ ↦ (χ γ : ℂ_[p])) h
    simpa [monomialCharacter, Finsupp.prod, MonoidHom.finsetProd_apply] using
      congrArg (fun z : ℂ_[p] ↦ z * coeff d (seriesToCp (C.nonlinear τ))) he
  · have hz : coeff d (C.remainder τ) = 0 := by
      change (if h : _ then _ else _) = _
      rw [dite_eq_right (fun ht ↦ h ht.2)]
    have hn : coeff d (C.nonlinear τ) = 0 := by
      rw [nonlinear, map_add, map_neg, coeff_X_pow, coeff_smul, hz, mul_zero, add_zero,
        ite_eq_right, neg_zero]
      rintro rfl
      apply h
      ext γ
      simpa only [monomialCharacter, Finsupp.prod_single_index (h := fun i n ↦ cmTorusWeight E p hu i ^ n) (pow_zero _),
        MonoidHom.pow_apply] using congrArg Units.val (cmTorusWeight_pred_pow E p hu γ τ)
    have hc : coeff d (seriesToCp (C.nonlinear τ)) = 0 := by
      change ((coeff d (C.nonlinear τ) : valRingCp p) : ℂ_[p]) = 0
      rw [hn]; rfl
    simp only [hc, mul_zero]

theorem hasChart :
    ∃ Y : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p],
      (∀ τ, constantCoeff (Y τ) = 0) ∧
      (∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
        coeff d (Y τ) = coeff d (X τ : MvPowerSeries (InfinitePlace E) ℂ_[p])) ∧
      ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (Y τ) =
        (p : ℂ_[p]) • (Y τ + (seriesToCp (C.nonlinear τ)).subst Y) :=
  exists_chart _ C.nonlinear_low

/-- Unique strict chart for the chosen multiplication coefficients. -/
def chart := C.hasChart.choose

theorem strictRightInverse {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (Y : ι → MvPowerSeries ι R)
    (h : ∀ i (d : ι →₀ ℕ), d.degree ≤ 1 → coeff d (Y i) = coeff d (X i : MvPowerSeries ι R)) :
    ∃ Z : ι → MvPowerSeries ι R,
      (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ i (d : ι →₀ ℕ), d.degree ≤ 1 → coeff d (Z i) = coeff d (X i : MvPowerSeries ι R)) ∧
      ∀ i, (Y i).subst Z = X i := by
  let H i := Y i - X i
  have hH (i) (d) (hd : d.degree ≤ 1) : coeff d (H i) = 0 := by
    rw [show H i = _ from rfl, map_sub, h i d hd, sub_self]
  refine ⟨CyclicCarries.formalInverse H, CyclicCarries.constantCoeff_formalInverse hH, ?_, ?_⟩
  · intro i d hd
    exact CyclicCarries.coeff_formalInverse_eq_approx hH (n := 0) hd i
  · intro i
    simpa only [H, add_sub_cancel] using CyclicCarries.subst_formalInverse hH i

private theorem hasInverse :
    ∃ Z : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p],
      (∀ τ, constantCoeff (Z τ) = 0) ∧ ∀ τ, (Z τ).subst C.chart = X τ := by
  obtain ⟨Z, hZ₀, hZ₁, hYZ⟩ := strictRightInverse C.chart C.hasChart.choose_spec.2.1
  obtain ⟨T, hT₀, _, hZT⟩ := strictRightInverse Z hZ₁
  have hZ := hasSubst_of_constantCoeff_zero hZ₀
  have hT := hasSubst_of_constantCoeff_zero hT₀
  have hTY : T = C.chart := by
    funext τ
    have h := congrArg (fun f : MvPowerSeries (InfinitePlace E) ℂ_[p] ↦ f.subst T) (hYZ τ)
    rw [subst_comp_subst_apply hZ hT, show (fun i ↦ (Z i).subst T) = X from funext hZT,
      subst_X hT] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  exact ⟨Z, hZ₀, hTY ▸ hZT⟩

/-- The given physical frame expressed in Cartier coordinates. -/
def frame (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
  (rescale (fun τ ↦ (C.scale τ : ℂ_[p])) u).subst C.hasInverse.choose

theorem frame_one {u : MvPowerSeries (InfinitePlace E) ℂ_[p]} (h : constantCoeff u = 1) :
    constantCoeff (C.frame u) = 1 :=
  constantCoeff_subst_of_one ((constantCoeff_rescale_mv _ u).trans h) C.hasInverse.choose_spec.1

theorem subst_frame (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    (C.frame u).subst C.chart = u.rescale (fun τ ↦ (C.scale τ : ℂ_[p])) := by
  have hy : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  rw [frame, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero C.hasInverse.choose_spec.1) hy,
    show (fun τ ↦ (C.hasInverse.choose τ).subst C.chart) = X from funext C.hasInverse.choose_spec.2]
  exact congrFun MvPowerSeries.subst_self _

/-- Undo the Cartier rescaling in the quotient of the pulled-back frame by its
`p²`-th power. The inverse of a series with constant coefficient one is formal. -/
def mulQuotient (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) :=
  let F := C.frame u
  rescale (fun τ ↦ (C.scale τ : ℂ_[p])⁻¹)
    (((rescale (fun _ ↦ (p : ℂ_[p])) F).subst (fun τ ↦ seriesToCp (X τ + C.nonlinear τ))) *
      (F.invOfUnit 1) ^ p ^ 2)

/-- Exponentiated difference of the two logarithms in the similitude law. -/
def simQuotient (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (γ : cmSimilitudeTorus E p hu) :=
  let L := mvLogOf (C.frame u)
  expSubst (rescale (fun τ ↦ (cmTorusWeight E p hu τ γ : ℂ_[p])) L -
    (cmTorusNorm E p hu γ : ℂ_[p]) • L)

theorem scale_ne (τ : InfinitePlace E) : (C.scale τ : ℂ_[p]) ≠ 0 :=
  norm_ne_zero_iff.mp ((C.norm_scale τ).trans_gt (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _)).ne'

private theorem mulQuotient_spec {u : MvPowerSeries (InfinitePlace E) ℂ_[p]}
    (h : constantCoeff u = 1) :
    (rescale (fun _ ↦ (p : ℂ_[p])) (C.frame u)).subst (fun τ ↦ seriesToCp (X τ + C.nonlinear τ)) =
      C.frame u ^ p ^ 2 * rescale (fun τ ↦ (C.scale τ : ℂ_[p])) (C.mulQuotient u) := by
  have cancel (a : InfinitePlace E → ℂ_[p]) (ha : ∀ τ, a τ = 1)
      (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) : rescale a F = F := by
    rw [show a = 1 from funext ha, rescale_one, RingHom.id_apply]
  let t (τ : InfinitePlace E) : ℂ_[p] := C.scale τ
  rw [mulQuotient, rescale_rescale, cancel ((fun τ ↦ (t τ)⁻¹) * t)
    (fun τ ↦ inv_mul_cancel₀ (C.scale_ne τ))]
  rw [mul_left_comm, ← mul_pow, mul_invOfUnit _ 1 (C.frame_one h), one_pow, mul_one]

/-- The Lie logarithm of the unscaled integral Cartier chart. -/
def chartLog (i : InfinitePlace E) : MvPowerSeries (InfinitePlace E) ℂ_[p] :=
  (C.scale i : ℂ_[p]) • rescale (fun j ↦ (C.scale j : ℂ_[p])⁻¹) (C.hasInverse.choose i)

theorem chartLog_zero (i : InfinitePlace E) : constantCoeff (C.chartLog i) = 0 := by
  simp [chartLog, constantCoeff_rescale_mv, C.hasInverse.choose_spec.1]

private theorem multipleFrame_eq (u : (MvPowerSeries (InfinitePlace E) ℂ_[p])ˣ) (n : ℕ) :
    (CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero u n).val =
      rescale (fun i ↦ (C.scale i : ℂ_[p])⁻¹) (C.frame (rescale (fun _ ↦ (n : ℂ_[p])) u.val)) := by
  let t (i : InfinitePlace E) : ℂ_[p] := C.scale i
  let a (i : InfinitePlace E) := (t i)⁻¹
  have hZ := hasSubst_of_constantCoeff_zero C.hasInverse.choose_spec.1
  have hA : HasSubst fun i ↦ rescale a (C.hasInverse.choose i) := hasSubst_of_constantCoeff_zero
    (fun i ↦ (constantCoeff_rescale_mv a _).trans (C.hasInverse.choose_spec.1 i))
  rw [CubicalMultiplication.multipleFrame_val, frame, rescale_subst_eq a hZ, rescale_rescale,
    subst_rescale_eq _ hA]
  congr 1
  funext i
  simp only [chartLog, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, Pi.mul_apply]
  rfl

private theorem subst_chart_injective :
    Function.Injective (fun g : MvPowerSeries (InfinitePlace E) ℂ_[p] ↦ g.subst C.chart) := by
  obtain ⟨T, hT₀, _, hYT⟩ := strictRightInverse C.chart C.hasChart.choose_spec.2.1
  have hY : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  have hT := hasSubst_of_constantCoeff_zero hT₀
  intro f g he
  simpa only [subst_comp_subst_apply hY hT, show (fun i ↦ (C.chart i).subst T) = X from funext hYT,
    MvPowerSeries.subst_self, id_eq] using congrArg (fun F ↦ MvPowerSeries.subst T F) he

/-- Every Teichmüller similitude acts diagonally on the logarithm of the
unscaled Cartier chart, as it does on the strict chart. -/
theorem chartLog_equivariant (γ : cmSimilitudeTorus E p hu) (i : InfinitePlace E) :
    let a (j : InfinitePlace E) := (cmTorusWeight E p hu j γ : ℂ_[p])
    rescale a (C.chartLog i) = a i • C.chartLog i := by
  let a (j : InfinitePlace E) := (cmTorusWeight E p hu j γ : ℂ_[p])
  have hY : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  have hy (j) : rescale a (C.chart j) = a j • C.chart j :=
    rescale_eq_smul_of_functionalEquation _ C.nonlinear_low _ C.hasChart.choose_spec.1
      C.hasChart.choose_spec.2.1 C.hasChart.choose_spec.2.2 a (fun j ↦ Units.ne_zero _) (C.nonlinear_equivariant γ) j
  have hz : rescale a (C.hasInverse.choose i) = a i • C.hasInverse.choose i := by
    apply C.subst_chart_injective
    change (rescale a _).subst C.chart = (a i • C.hasInverse.choose i).subst C.chart
    rw [← rescale_subst_of_equivariant a hY hy, subst_smul hY, C.hasInverse.choose_spec.2, rescale_eq_subst, subst_X (HasSubst.smul_X a)]
    rfl
  intro a'
  change rescale a (C.chartLog i) = a i • C.chartLog i
  ext d
  have hd := congrArg (coeff d) hz
  rw [coeff_rescale, coeff_smul] at hd
  simp only [chartLog, coeff_rescale, coeff_smul]
  linear_combination (norm := ring) ((C.scale i : ℂ_[p]) * d.prod (fun j e ↦ (C.scale j : ℂ_[p])⁻¹ ^ e)) * hd

private theorem frame_rescale_prime (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    C.frame (rescale (fun _ ↦ (p : ℂ_[p])) u) =
      (rescale (fun _ ↦ (p : ℂ_[p])) (C.frame u)).subst (fun i ↦ seriesToCp (X i + C.nonlinear i)) := by
  let M (i : InfinitePlace E) := seriesToCp (X i + C.nonlinear i)
  have hY : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  have hM : HasSubst M := hasSubst_of_constantCoeff_zero fun i ↦ by
    have hN : constantCoeff (C.nonlinear i) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact Subtype.ext (C.nonlinear_low i 0 (by simp))
    simp [M, seriesToCp, hN]
  have hMY (i) : (p : ℂ_[p]) • (M i).subst C.chart = rescale (fun _ ↦ (p : ℂ_[p])) (C.chart i) := by
    rw [show rescale (fun _ ↦ (p : ℂ_[p])) (C.chart i) = _ from C.hasChart.choose_spec.2.2 i]
    change (p : ℂ_[p]) • (seriesToCp (X i + C.nonlinear i)).subst C.chart =
      (p : ℂ_[p]) • (C.chart i + (seriesToCp (C.nonlinear i)).subst C.chart)
    rw [map_add, seriesToCp, map_X, subst_add hY, subst_X hY]
  have hMY' : HasSubst (fun i ↦ (M i).subst C.chart) := by simpa only [substAlgHom_apply] using hM.comp hY
  have he : (C.frame (rescale (fun _ ↦ (p : ℂ_[p])) u)).subst C.chart =
      ((rescale (fun _ ↦ (p : ℂ_[p])) (C.frame u)).subst M).subst C.chart := by
    rw [C.subst_frame, subst_comp_subst_apply hM hY, subst_rescale_eq _ hMY', funext hMY,
      ← rescale_subst_eq _ hY, C.subst_frame, rescale_rescale, rescale_rescale, mul_comm]
  exact C.subst_chart_injective he

theorem multipleQuotient_eq (u : (MvPowerSeries (InfinitePlace E) ℂ_[p])ˣ)
    (h : constantCoeff u.val = 1) :
    (CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero u p /
      CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero u 1 ^ p ^ 2).val = C.mulQuotient u.val := by
  let v := CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero u
  let a (i : InfinitePlace E) := (C.scale i : ℂ_[p])⁻¹
  have h1 : (v 1).val = rescale a (C.frame u.val) := by
    change (CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero u 1).val = _
    rw [C.multipleFrame_eq]
    simp [← Pi.one_def, a]
  apply (v 1 ^ p ^ 2).isUnit.mul_right_inj.mp
  change (v 1 ^ p ^ 2).val * (v p / v 1 ^ p ^ 2).val = (v 1 ^ p ^ 2).val * C.mulQuotient u.val
  rw [← Units.val_mul, mul_div_cancel, Units.val_pow_eq_pow_val, h1, C.multipleFrame_eq,
    C.frame_rescale_prime, C.mulQuotient_spec h, map_mul, map_pow, rescale_rescale]
  have ht : (fun i ↦ (C.scale i : ℂ_[p])) * a = 1 := funext fun i ↦ mul_inv_cancel₀ (C.scale_ne i)
  rw [ht, rescale_one, RingHom.id_apply]

end CMCartierParameters

/-- Over the valuation ring of `ℂ_p`, an integral series is a `p`-th power modulo `p`
if its reduction is supported on the indices divisible by `p`. This uses the quotient
by `(p)`, including its nilpotents. -/
theorem exists_pow_add_prime_smul_of_support {ι : Type} {p : ℕ} [hp : Fact p.Prime]
    (Q : MvPowerSeries ι (valRingCp p))
    (hs : ∀ d : ι →₀ ℕ, (¬∃ e, d = p • e) → (p : valRingCp p) ∣ coeff d Q) :
    ∃ D H : MvPowerSeries ι (valRingCp p), Q = D ^ p + (p : valRingCp p) • H := by
  let J := Ideal.span {(p : valRingCp p)}
  let red := Ideal.Quotient.mk J
  let : CharP (valRingCp p ⧸ J) p := charP_valRingCp_mod_prime
  have root (d : ι →₀ ℕ) : ∃ x : valRingCp p, x ^ p = coeff (p • d) Q := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((coeff (p • d) Q : valRingCp p) : ℂ_[p]) hp.out.pos
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change ‖x‖ ≤ 1
    by_contra! h
    have ha := one_lt_pow₀ h hp.out.ne_zero
    rw [← norm_pow, hx] at ha
    exact ha.not_ge (coeff (p • d) Q).property
  let D : MvPowerSeries ι (valRingCp p) := fun d ↦ (root d).choose
  have hpow : Q.map red = (D ^ p).map red := by
    rw [map_pow, ← map_frobenius_expand p hp.out.ne_zero]
    ext d
    rw [coeff_map, coeff_map]
    by_cases h : ∃ e, d = p • e
    · obtain ⟨e, rfl⟩ := h
      rw [coeff_expand_smul, coeff_map, frobenius_def, ← map_pow]
      exact congrArg red (root e).choose_spec.symm
    · have hz : coeff d (expand p hp.out.ne_zero (D.map red)) = 0 := by
        by_contra hn
        obtain ⟨e, _, he⟩ := support_expand_subset p hp.out.ne_zero (D.map red) hn
        exact h ⟨e, he.symm⟩
      rw [hz, frobenius_def, zero_pow hp.out.ne_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hs d h))
  have hdiv : MvPowerSeries.C (p : valRingCp p) ∣ Q - D ^ p :=
    C_dvd_iff_forall_dvd_coeff.mpr fun d ↦ Ideal.mem_span_singleton.mp <|
      Ideal.Quotient.eq_zero_iff_mem.mp <| by
        change red (coeff d (Q - D ^ p)) = 0
        rw [map_sub, map_sub, sub_eq_zero]
        exact congrArg (coeff d) hpow
  obtain ⟨H, hH⟩ := hdiv
  exact ⟨D, H, by rw [smul_eq_C_mul, ← hH]; abel⟩

namespace CMCartierParameters

variable {E p hu} (C : CMCartierParameters E p hu)

/-- The two arithmetic coefficient tests on the actual frame. On indices outside
`p • (Φ →₀ ℕ)` its multiplication quotient must be divisible by `p`. -/
def HasFrameBounds (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) : Prop :=
  (∀ d, ‖coeff d (C.mulQuotient u)‖ ≤ 1) ∧
  (∀ d : InfinitePlace E →₀ ℕ, (¬∃ e, d = p • e) →
    ‖coeff d (C.mulQuotient u)‖ ≤ ‖(p : ℂ_[p])‖) ∧
  ∀ γ d, ‖coeff d (C.simQuotient u γ)‖ ≤ 1

/-- Construct the pattern for a specified normalized frame, with every multiplication
and similitude witness obtained from the coefficients of that same frame. -/
theorem exists_pattern {hp3 : 3 ≤ p} {u : MvPowerSeries (InfinitePlace E) ℂ_[p]}
    (h : constantCoeff u = 1) (hb : C.HasFrameBounds u) :
    ∃ G : CMFieldPatternInputs E p hu hp3 (rename (Equiv.prodPUnit _).symm u), G.t = C.scale := by
  obtain ⟨Q, hQ⟩ := mem_range_seriesToCp_iff.mpr hb.1
  obtain ⟨D, H, hDH⟩ := exists_pow_add_prime_smul_of_support Q fun d hd ↦ by
    rw [valRingCp.dvd_iff_norm_le]
    change ‖coeff d (seriesToCp Q)‖ ≤ ‖(p : ℂ_[p])‖
    rw [hQ]
    exact hb.2.1 d hd
  have hmul := C.mulQuotient_spec h
  rw [← hQ, hDH] at hmul
  refine ⟨{ t := C.scale, ht_norm := C.norm_scale, Fc := C.frame u, hFc1 := C.frame_one h,
            Nl := C.nonlinear, hNl := fun τ ↦ ⟨C.remainder τ, C.remainder_low τ, rfl⟩,
            hNeq := C.nonlinear_equivariant, hu_eq := ?_, hFmul := ⟨D, H, hmul⟩, hFsim := ?_ }, rfl⟩
  · intro Y hY₀ hY₁ hYp
    have hY := C.hasChart.choose_spec
    have he : Y = C.chart := eq_of_functionalEquation _ C.nonlinear_low Y C.chart hY₀ hY.1
      (fun τ d hd ↦ (hY₁ τ d hd).trans (hY.2.1 τ d hd).symm) hYp hY.2.2
    rw [he, C.subst_frame, rename_rescale]
    rfl
  · intro γ
    let L := mvLogOf (C.frame u)
    let A := rescale (fun τ ↦ (cmTorusWeight E p hu τ γ : ℂ_[p])) L
    let B := (cmTorusNorm E p hu γ : ℂ_[p]) • L
    have hL : constantCoeff L = 0 := constantCoeff_mvLogOf (C.frame_one h)
    have hdiff : constantCoeff (A - B) = 0 := by
      simp [A, B, constantCoeff_rescale_mv, smul_eq_C_mul, hL]
    obtain ⟨V, hV⟩ := mem_range_seriesToCp_iff.mpr (hb.2.2 γ)
    change seriesToCp V = expSubst (A - B) at hV
    refine ⟨V, Subtype.ext ?_, ?_⟩
    · change constantCoeff (seriesToCp V) = 1
      rw [hV, expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hdiff]
      simp
    · change A = B + mvLogOf (seriesToCp V)
      rw [hV, mvLogOf_expSubst hdiff]
      abel

end CMCartierParameters

namespace CMFieldPatternInputs

variable {E p hu} {hp3 : 3 ≤ p} {u : MvPowerSeries (InfinitePlace E) ℂ_[p]}
    (G : CMFieldPatternInputs E p hu hp3 (rename (Equiv.prodPUnit _).symm u))

/-- The coefficient description retains every admissible multiplication law and
its original physical scale, including the unit part. -/
private theorem exists_parameters :
    ∃ C : CMCartierParameters E p hu, C.scale = G.t ∧ C.nonlinear = G.Nl := by
  let T := W E p hu
  let e := cmFieldTorus_markEquiv E p hu
  let t r := G.t (e r)
  have ht r : ‖(t r : ℂ_[p])‖ = (p : ℝ) ^ (-T.toNativeCMWord.radius p r) := by
    have h := cmFieldTorus_radius_eq E p hu (e r)
    change T.toNativeCMWord.radius p (e.symm (e r)) = _ at h
    rw [e.symm_apply_apply] at h
    exact (G.ht_norm _).trans (by rw [h])
  have hunit r : IsUnit (T.scaleUnit t ht r) :=
    isUnit_integer_iff_norm_eq_one.mpr (T.scaleUnit_norm t ht r)
  let C : CMCartierParameters E p hu :=
    { scaleUnit := fun τ ↦ (hunit (e.symm τ)).unit
      correction := fun τ d ↦ coeff d.1 ((G.hNl τ).choose) }
  refine ⟨C, ?_, ?_⟩
  · funext τ
    change (T.scaleUnit t ht (e.symm τ)) * T.varpi p ^ T.radiusExp p (e.symm τ) = G.t τ
    rw [T.scaleUnit_mul_varpi_pow]
    exact congrArg G.t (e.apply_symm_apply τ)
  · funext τ
    let N' := (G.hNl τ).choose
    obtain ⟨hlo, hn⟩ := (G.hNl τ).choose_spec
    suffices C.remainder τ = N' by
      rw [CMCartierParameters.nonlinear, this, hn]
    apply MvPowerSeries.ext
    intro d
    by_cases hok : 2 ≤ d.degree ∧ monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ
    · change (if h : _ then _ else _) = _
      rw [dite_eq_left hok]
    change (if h : _ then _ else _) = _
    rw [dite_eq_right hok]
    by_cases hdeg : d.degree < 2
    · exact (hlo d hdeg).symm
    have hchar := fun he ↦ hok ⟨by omega, he⟩
    let m := (cmFieldWord_markEquiv E p).symm τ
    let a := cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark m)
    let q := p ^ (cmFieldWord E p).predExp m
    have hindex : d ≠ Finsupp.single a q := by
      rintro rfl
      apply hchar
      ext γ
      simpa only [monomialCharacter,
        Finsupp.prod_single_index (h := fun i n ↦ cmTorusWeight E p hu i ^ n) (pow_zero _),
        MonoidHom.pow_apply] using congrArg Units.val (cmTorusWeight_pred_pow E p hu γ τ)
    have hz : coeff d (seriesToCp (G.Nl τ)) = 0 := by
      by_contra h
      apply hchar
      ext γ
      have hh := congrArg (coeff d) (G.hNeq γ τ)
      rw [coeff_rescale, coeff_smul] at hh
      simpa [monomialCharacter, Finsupp.prod, MonoidHom.finsetProd_apply] using mul_right_cancel₀ h hh
    have hz' : coeff d (G.Nl τ) = 0 := Subtype.ext hz
    rw [hn, map_add, map_neg, coeff_X_pow, ite_eq_right hindex, neg_zero, zero_add,
      coeff_smul] at hz'
    exact ((mul_eq_zero.mp hz').resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm

/-- From an existing geometric pattern recover the same Cartier data and all three
coefficient bounds. Thus the endpoint coefficient tests impose no extra restrictions. -/
theorem exists_parameters_with_bounds (h : constantCoeff u = 1) :
    ∃ C : CMCartierParameters E p hu, C.scale = G.t ∧ C.HasFrameBounds u := by
  obtain ⟨C, ht, hN⟩ := G.exists_parameters
  have hY := C.hasChart.choose_spec
  have hF : C.frame u = G.Fc := by
    have hy := G.hu_eq C.chart hY.1 hY.2.1 (by rw [← hN]; exact hY.2.2)
    have hren := congrArg (rename (Equiv.prodPUnit (InfinitePlace E))) hy
    have he (f : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
        rename (Equiv.prodPUnit (InfinitePlace E)) (rename (Equiv.prodPUnit _).symm f) = f := by
      rw [← AlgHom.comp_apply, rename_comp_rename]
      simp
    rw [← ht] at hren
    have hs : (C.frame u).subst C.chart = G.Fc.subst C.chart := by
      rw [C.subst_frame]
      rw [rename_rescale, he] at hren
      rw [he] at hren
      exact hren
    obtain ⟨Z, hz, _, hYZ⟩ := CMCartierParameters.strictRightInverse C.chart hY.2.1
    have hyS : HasSubst C.chart := hasSubst_of_constantCoeff_zero hY.1
    have hzS := hasSubst_of_constantCoeff_zero hz
    have hh := congrArg (fun f : MvPowerSeries (InfinitePlace E) ℂ_[p] ↦ f.subst Z) hs
    simpa only [subst_comp_subst_apply hyS hzS, show (fun i ↦ (C.chart i).subst Z) = X from funext hYZ,
      MvPowerSeries.subst_self, id_eq] using hh
  obtain ⟨D, H, hmul⟩ := G.hFmul
  let Q := D ^ p + (p : valRingCp p) • H
  have hQ : C.mulQuotient u = seriesToCp Q := by
    have he := (C.mulQuotient_spec h).symm
    rw [hF, hN, ht, hmul] at he
    have hFu : IsUnit G.Fc := isUnit_iff_constantCoeff.mpr (G.hFc1 ▸ isUnit_one)
    have he' := (hFu.pow (p ^ 2)).mul_right_inj.mp he
    ext d
    have hh := congrArg (coeff d) he'
    rw [coeff_rescale, coeff_rescale] at hh
    apply mul_left_cancel₀ _ hh
    exact Finset.prod_ne_zero_iff.mpr fun τ _ ↦ pow_ne_zero _ (ht ▸ C.scale_ne τ)
  refine ⟨C, ht, ?_, ?_, ?_⟩
  · intro d
    rw [hQ]
    exact (coeff d Q).property
  · intro d hd
    let J := Ideal.span {(p : valRingCp p)}
    let red := Ideal.Quotient.mk J
    let : CharP (valRingCp p ⧸ J) p := charP_valRingCp_mod_prime
    have hp0 : red p = 0 := (map_natCast red p).trans (CharP.cast_eq_zero _ p)
    have hmod : Q.map red = (D.map red) ^ p := by
      rw [← map_pow]
      apply MvPowerSeries.ext
      intro e
      rw [coeff_map, coeff_map]
      change red (coeff e (D ^ p + (p : valRingCp p) • H)) = _
      rw [map_add (coeff e), coeff_smul, map_add red, map_mul red, hp0, zero_mul, add_zero]
    have hz : coeff d (expand p hp.out.ne_zero (D.map red)) = 0 := by
      by_contra hn
      obtain ⟨m, _, he⟩ := support_expand_subset p hp.out.ne_zero (D.map red) hn
      exact hd ⟨m, he.symm⟩
    have hh := congrArg (coeff d) hmod
    rw [coeff_map, ← map_frobenius_expand p hp.out.ne_zero, coeff_map, hz, frobenius_def,
      zero_pow hp.out.ne_zero] at hh
    rw [hQ]
    exact (valRingCp.dvd_iff_norm_le _ _).mp
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh))
  · intro γ
    obtain ⟨V, hV, hv⟩ := G.hFsim γ
    apply mem_range_seriesToCp_iff.mp
    refine ⟨V, ?_⟩
    rw [CMCartierParameters.simQuotient, hF, hv, add_sub_cancel_left,
      expSubst_mvLogOf (show constantCoeff (seriesToCp V) = 1 from congrArg Subtype.val hV)]

end CMFieldPatternInputs

/-- The similitude discrepancy of the normalized series in its original Lie coordinates. -/
def cmLieSimQuotient (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (γ : cmSimilitudeTorus E p hu) :=
  let L := mvLogOf u
  expSubst (rescale (fun τ ↦ (cmTorusWeight E p hu τ γ : ℂ_[p])) L -
    (cmTorusNorm E p hu γ : ℂ_[p]) • L)

namespace CMCartierParameters

variable {E p hu} (C : CMCartierParameters E p hu)

theorem chart_integral (j : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) :
    ‖coeff d (C.chart j)‖ ≤ 1 := by
  apply norm_coeff_le_one_of_functionalEquation C.nonlinear (fun i e he ↦ Subtype.ext (C.nonlinear_low i e he))
    C.chart C.hasChart.choose_spec.1 _ C.hasChart.choose_spec.2.2
  intro i e he
  rw [chart, C.hasChart.choose_spec.2.1 i e he, coeff_X]
  split <;> simp

private theorem integral_subst_chart_iff (f : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    f.subst C.chart ∈ seriesToCp.range ↔ f ∈ seriesToCp.range := by
  let Y (j : InfinitePlace E) : MvPowerSeries (InfinitePlace E) (valRingCp p) :=
    fun d ↦ ⟨coeff d (C.chart j), C.chart_integral j d⟩
  have hY₀ (j) : constantCoeff (Y j) = 0 := Subtype.ext (C.hasChart.choose_spec.1 j)
  have hY₁ (j) (d : InfinitePlace E →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Y j) = coeff d (X j : MvPowerSeries (InfinitePlace E) (valRingCp p)) := by
    apply Subtype.ext
    change coeff d (C.chart j) = _
    rw [chart, C.hasChart.choose_spec.2.1 j d hd, coeff_X, coeff_X]
    split <;> rfl
  have lift (g : MvPowerSeries (InfinitePlace E) ℂ_[p]) (hg : g ∈ seriesToCp.range)
      (T : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
      (hT : ∀ j, constantCoeff (T j) = 0) :
      g.subst (fun j ↦ seriesToCp (T j)) ∈ seriesToCp.range := by
    obtain ⟨G, rfl⟩ := hg
    exact ⟨G.subst T, map_subst (hasSubst_of_constantCoeff_zero hT) _⟩
  refine ⟨fun hf ↦ ?_, fun hf ↦ lift f hf Y hY₀⟩
  obtain ⟨T, hT, _, hYT⟩ := strictRightInverse Y hY₁
  have hT' : HasSubst (fun j ↦ seriesToCp (T j)) := hasSubst_of_constantCoeff_zero
    (fun j ↦ congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) (hT j))
  have hYT' (j) : (C.chart j).subst (fun i ↦ seriesToCp (T i)) = X j := by
    change (seriesToCp (Y j)).subst _ = _
    rw [← map_subst (hasSubst_of_constantCoeff_zero hT), hYT]
    exact MvPowerSeries.map_X _ _
  have ht := lift _ hf T hT
  have hy : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  rw [subst_comp_subst_apply hy hT',
    funext hYT', MvPowerSeries.subst_self] at ht
  exact ht

private theorem simQuotient_subst_chart (u : MvPowerSeries (InfinitePlace E) ℂ_[p])
    (h : constantCoeff u = 1) (γ : cmSimilitudeTorus E p hu) :
    (C.simQuotient u γ).subst C.chart =
      rescale (fun τ ↦ (C.scale τ : ℂ_[p])) (cmLieSimQuotient E p hu u γ) := by
  let a (τ : InfinitePlace E) := (cmTorusWeight E p hu τ γ : ℂ_[p])
  let r := (cmTorusNorm E p hu γ : ℂ_[p])
  let t (τ : InfinitePlace E) := (C.scale τ : ℂ_[p])
  have hy : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  have heq (j) : rescale a (C.chart j) = a j • C.chart j :=
    rescale_eq_smul_of_functionalEquation _ C.nonlinear_low _ C.hasChart.choose_spec.1
      C.hasChart.choose_spec.2.1 C.hasChart.choose_spec.2.2 a (fun j ↦ Units.ne_zero _) (C.nonlinear_equivariant γ) j
  have h₀ (f : MvPowerSeries (InfinitePlace E) ℂ_[p]) (hf : constantCoeff f = 1) :
      constantCoeff (rescale a (mvLogOf f) - r • mvLogOf f) = 0 := by
    simp [constantCoeff_rescale_mv, smul_eq_C_mul, constantCoeff_mvLogOf hf]
  change (expSubst (rescale a (mvLogOf (C.frame u)) - r • mvLogOf (C.frame u))).subst _ =
    rescale t (expSubst (rescale a (mvLogOf u) - r • mvLogOf u))
  rw [show ∀ (g : MvPowerSeries (InfinitePlace E) ℂ_[p]), constantCoeff g = 0 →
    (expSubst g).subst C.chart = expSubst (g.subst C.chart) from fun g hg ↦
      subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg).const hy _]
  · rw [rescale_expSubst _ (h₀ u h)]
    apply congrArg expSubst
    rw [← coe_substAlgHom hy, map_sub, coe_substAlgHom hy, subst_smul hy,
      ← rescale_subst_of_equivariant a hy heq, ← mvLogOf_subst (C.frame_one h) hy,
      C.subst_frame, mvLogOf_rescale _ h, map_sub]
    change rescale a (rescale t _) - r • rescale t _ = rescale t (rescale a _) - rescale t (r • _)
    ext d
    simp only [map_sub, coeff_rescale, coeff_smul]
    ring
  · exact h₀ _ (C.frame_one h)

/-- The similitude estimate can be tested directly in the physical Lie coordinates. Its
weight depends only on the native radii, even when the multiplication coefficients vary. -/
theorem simQuotient_integral_iff (u : MvPowerSeries (InfinitePlace E) ℂ_[p])
    (h : constantCoeff u = 1) (γ : cmSimilitudeTorus E p hu) :
    (∀ d, ‖coeff d (C.simQuotient u γ)‖ ≤ 1) ↔ ∀ d : InfinitePlace E →₀ ℕ,
      d.prod (fun σ j ↦ ((p : ℝ) ^ (-(cmFieldWord E p).radius p
        ((cmFieldWord_markEquiv E p).symm σ))) ^ j) *
        ‖coeff d (cmLieSimQuotient E p hu u γ)‖ ≤ 1 := by
  rw [← mem_range_seriesToCp_iff, ← C.integral_subst_chart_iff, C.simQuotient_subst_chart u h,
    mem_range_seriesToCp_iff]
  simp only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow, C.norm_scale]

end CMCartierParameters

/-- The good-prime pattern and physical coordinate condition are equivalent to
coefficient tests on the model series. The coordinate test is independent of the
Cartier unit factors, since the norm of each scale is fixed. -/
theorem exists_cmFieldPatternInputs_iff (hodd : 3 ≤ p)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h : constantCoeff u = 1)
    (Z : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    (∃ G : CMFieldPatternInputs E p hu hodd (rename (Equiv.prodPUnit _).symm u),
      ∀ τ, (Z τ).rescale (fun σ ↦ (G.t σ : ℂ_[p])) ∈ seriesToCp.range) ↔
    (∃ C : CMCartierParameters E p hu, C.HasFrameBounds u) ∧
      ∀ (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ),
        d.prod (fun σ j ↦ ((p : ℝ) ^ (-(cmFieldWord E p).radius p
          ((cmFieldWord_markEquiv E p).symm σ))) ^ j) * ‖coeff d (Z τ)‖ ≤ 1 := by
  have hZ (G : CMFieldPatternInputs E p hu hodd (rename (Equiv.prodPUnit _).symm u)) (τ) :
      (Z τ).rescale (fun σ ↦ (G.t σ : ℂ_[p])) ∈ seriesToCp.range ↔ ∀ d : InfinitePlace E →₀ ℕ,
        d.prod (fun σ j ↦ ((p : ℝ) ^ (-(cmFieldWord E p).radius p
          ((cmFieldWord_markEquiv E p).symm σ))) ^ j) * ‖coeff d (Z τ)‖ ≤ 1 := by
    rw [mem_range_seriesToCp_iff]
    simp only [coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow, G.ht_norm]
  constructor
  · rintro ⟨G, h_int⟩
    obtain ⟨C, _, hb⟩ := G.exists_parameters_with_bounds h
    exact ⟨⟨C, hb⟩, fun τ ↦ (hZ G τ).mp (h_int τ)⟩
  · rintro ⟨⟨C, hb⟩, h_int⟩
    obtain ⟨G, _⟩ := C.exists_pattern (hp3 := hodd) h hb
    exact ⟨G, fun τ ↦ (hZ G τ).mpr (h_int τ)⟩

/-- The norm of a series on the native CM polydisc is at most one. -/
def CMRadiusIntegral (A : MvPowerSeries (InfinitePlace E) ℂ_[p]) : Prop :=
  ∀ d : InfinitePlace E →₀ ℕ,
    d.prod (fun σ j ↦ ((p : ℝ) ^ (-(cmFieldWord E p).radius p
      ((cmFieldWord_markEquiv E p).symm σ))) ^ j) * ‖coeff d A‖ ≤ 1

section

variable {E p hu}

/-- The multiplication quotient is integral and its reduction modulo `(p)` has
support on the multiples of `p`. These two tests use the chosen multiplication law. -/
def CMCartierParameters.HasMultiplicationBounds (C : CMCartierParameters E p hu)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) : Prop :=
  (∀ d, ‖coeff d (C.mulQuotient u)‖ ≤ 1) ∧
  ∀ d : InfinitePlace E →₀ ℕ, (¬∃ e, d = p • e) →
    ‖coeff d (C.mulQuotient u)‖ ≤ ‖(p : ℂ_[p])‖

/-- A regular germ on the unscaled Cartier chart satisfies the native Lie-radius
bound. This applies both to point coordinates and to line comparisons. -/
theorem CMCartierParameters.radiusIntegral_of_regular (C : CMCartierParameters E p hu)
    (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) (hF : F.subst C.chartLog ∈ seriesToCp.range) :
    CMRadiusIntegral E p F := by
  let t (i : InfinitePlace E) : ℂ_[p] := C.scale i
  have hscale (i) : rescale t (C.chartLog i) = t i • C.hasInverse.choose i := by
    have hc : rescale t (MvPowerSeries.C (t i)) = MvPowerSeries.C (t i) := by
      ext d
      by_cases hd : d = 0 <;> simp [coeff_rescale, coeff_C, hd]
    rw [chartLog, smul_eq_C_mul, map_mul, hc, rescale_rescale,
      show (fun j ↦ (C.scale j : ℂ_[p])⁻¹) * t = 1 from funext fun j ↦ inv_mul_cancel₀ (C.scale_ne j),
      rescale_one, RingHom.id_apply, smul_eq_C_mul]
  have he : rescale t (F.subst C.chartLog) = C.frame F := by
    rw [rescale_subst_eq t (hasSubst_of_constantCoeff_zero C.chartLog_zero), frame,
      subst_rescale_eq _ (hasSubst_of_constantCoeff_zero C.hasInverse.choose_spec.1), funext hscale]
  obtain ⟨G, hG⟩ := hF
  have hf : C.frame F ∈ seriesToCp.range := by
    rw [← he, ← hG]
    exact ⟨rescale C.scale G, map_rescale _ _ _⟩
  have h := (C.integral_subst_chart_iff _).mpr hf
  rw [C.subst_frame, mem_range_seriesToCp_iff] at h
  simpa only [CMRadiusIntegral, coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow, C.norm_scale] using h

/-- Specializing the similitude comparison to minus identity supplies the symmetric
doubling isomorphism by the ternary cube, on the very same unscaled Cartier chart. -/
theorem CMCartierParameters.doubling_of_similitudes (C : CMCartierParameters E p hu)
    (hp3 : 3 ≤ p) (u : (MvPowerSeries (InfinitePlace E) ℂ_[p])ˣ) (h : constantCoeff u.val = 1)
    (hc : CubicalMultiplication.HasIntegralCube C.chartLog C.chartLog_zero u)
    (hsim : ∀ γ, (cmLieSimQuotient E p hu u.val γ).subst C.chartLog ∈ seriesToCp.range) :
    CubicalMultiplication.HasIntegralDoubling C.chartLog C.chartLog_zero u := by
  obtain ⟨γ, hn, hw⟩ := exists_neg_similitude E p hu hp3
  let a (_ : InfinitePlace E) : ℂ_[p] := -1
  have ha : (fun j ↦ (cmTorusWeight E p hu j γ : ℂ_[p])) = a :=
    funext fun j ↦ congrArg Units.val (hw j)
  have hneg (i) : rescale a (C.chartLog i) = -C.chartLog i := by
    have hh := C.chartLog_equivariant γ i
    dsimp only at hh
    rw [ha, hw, Units.val_neg, Units.val_one, neg_one_smul] at hh
    exact hh
  apply CubicalMultiplication.doubling_of_cube_symmetry C.chartLog C.chartLog_zero u h hneg hc
  let L := mvLogOf u.val
  have hL : constantCoeff L = 0 := constantCoeff_mvLogOf h
  have hD : constantCoeff (rescale a L - L) = 0 := by rw [map_sub, constantCoeff_rescale_mv, sub_self]
  have hprod : u.val * cmLieSimQuotient E p hu u.val γ = rescale a u.val := by
    rw [cmLieSimQuotient, ha, hn, Units.val_one, one_smul]
    change u.val * expSubst (rescale a L - L) = _
    conv_lhs => lhs; rw [← expSubst_mvLogOf h]
    rw [← expSubst_add _ hL hD, add_sub_cancel, ← rescale_expSubst _ hL, expSubst_mvLogOf h]
  let Z := C.chartLog
  have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero C.chartLog_zero
  let f := CubicalMultiplication.multipleFrame Z C.chartLog_zero u 1
  let g := CubicalMultiplication.scalarFrame Z C.chartLog_zero u (-1)
  have hf : f.val = u.val.subst Z := by
    change (CubicalMultiplication.multipleFrame Z C.chartLog_zero u 1).val = _
    rw [CubicalMultiplication.multipleFrame_val]
    simp only [one_smul]
  have hg : g.val = (rescale a u.val).subst Z := by
    rw [subst_rescale_eq _ hZ]
    exact CubicalMultiplication.scalarFrame_val Z C.chartLog_zero u (-1)
  have hq : (g / f).val = (cmLieSimQuotient E p hu u.val γ).subst Z := by
    apply f.isUnit.mul_right_inj.mp
    rw [← Units.val_mul, mul_div_cancel, hf, hg, ← hprod, subst_mul hZ]
  rw [hq]
  exact hsim γ

/-- The two multiplication estimates follow from the geometric cube and symmetric
doubling comparisons on the unscaled integral Cartier formal group. -/
theorem CMCartierParameters.hasMultiplicationBounds_of_cube (C : CMCartierParameters E p hu)
    (hodd : 3 ≤ p) (u : (MvPowerSeries (InfinitePlace E) ℂ_[p])ˣ) (h : constantCoeff u.val = 1)
    (hadd : CubicalMultiplication.HasIntegralAddition C.chartLog)
    (hc : CubicalMultiplication.HasIntegralCube C.chartLog C.chartLog_zero u)
    (h₂ : CubicalMultiplication.HasIntegralDoubling C.chartLog C.chartLog_zero u) :
    C.HasMultiplicationBounds u.val := by
  obtain ⟨Q, hQ, hd⟩ := CubicalMultiplication.multiplication_of_cube C.chartLog C.chartLog_zero
    hodd hadd u h hc h₂
  rw [C.multipleQuotient_eq u h] at hQ
  unfold HasMultiplicationBounds
  rw [← hQ]
  exact ⟨fun d ↦ (coeff d Q).property, fun d he ↦ (valRingCp.dvd_iff_norm_le _ _).mp (hd d he)⟩

end

/-- In the endpoint criterion only the multiplication quotient depends on the choice
of Cartier parameters. The similitude and coordinate bounds use the given physical series. -/
theorem exists_cmFieldPatternInputs_iff_lie (hodd : 3 ≤ p)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h : constantCoeff u = 1)
    (Z : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    (∃ G : CMFieldPatternInputs E p hu hodd (rename (Equiv.prodPUnit _).symm u),
      ∀ τ, (Z τ).rescale (fun σ ↦ (G.t σ : ℂ_[p])) ∈ seriesToCp.range) ↔
    (∃ C : CMCartierParameters E p hu, C.HasMultiplicationBounds u) ∧
      (∀ γ, CMRadiusIntegral E p (cmLieSimQuotient E p hu u γ)) ∧
      ∀ τ, CMRadiusIntegral E p (Z τ) := by
  rw [exists_cmFieldPatternInputs_iff E p hu hodd u h Z]
  constructor
  · rintro ⟨⟨C, hmul, hsupp, hsim⟩, hZ⟩
    exact ⟨⟨C, hmul, hsupp⟩, fun γ ↦ (C.simQuotient_integral_iff u h γ).mp (hsim γ), hZ⟩
  · rintro ⟨⟨C, hmul, hsupp⟩, hsim, hZ⟩
    exact ⟨⟨C, hmul, hsupp, fun γ ↦ (C.simQuotient_integral_iff u h γ).mpr (hsim γ)⟩, hZ⟩

omit [PadicPlace p] in
private theorem neg_teichmullerZMod_mem_closure_nat (hp3 : 3 ≤ p) (z : (ZMod p)ˣ) :
    -(teichmullerZMod p z : ℂ_[p]) ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p])) := by
  let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p))
  let v : valRingCp p := ⟨(teichmullerZMod p z : ℂ_[p]), teichmullerLift_mem φ z⟩
  let n := (-(z : ZMod p)).val
  have hred : IsLocalRing.residue (valRingCp p) (n : valRingCp p) =
      IsLocalRing.residue (valRingCp p) (-v) := by
    rw [map_natCast, map_neg, show IsLocalRing.residue (valRingCp p) v = φ (z : ZMod p) from
      teichmullerLift_residue φ z, ← map_neg, ← ZMod.natCast_zmod_val (-(z : ZMod p)), map_natCast]
  have hpow : (v : ℂ_[p]) ^ (p - 1) = 1 := by
    simpa only [v, teichmullerZMod, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val (teichmullerLift_pow_card_sub_one φ z)
  have hunit : ‖(v : ℂ_[p])‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : p - 1 ≠ 0)).1
      ((norm_pow _ _).symm.trans (by rw [hpow, norm_one]))
  have hfixed : (-v : ℂ_[p]) ^ p = -v := by
    rw [(hp.out.odd_of_ne_two (by omega)).neg_pow]
    apply congrArg Neg.neg
    calc
      (v : ℂ_[p]) ^ p = v ^ ((p - 1) + 1) := congrArg ((v : ℂ_[p]) ^ ·) (by omega)
      _ = v := by rw [pow_succ, hpow, one_mul]
  have hlim := New.tendsto_pow_pow_of_residue_eq (x := (n : valRingCp p)) (y := -v)
    (dvd_refl p) hred (by simpa using hunit)
    (fun i ↦ by simpa using Function.iterate_fixed (f := fun w : ℂ_[p] ↦ w ^ p) hfixed i)
  apply mem_closure_iff_seq_limit.2
  refine ⟨fun i ↦ ((n ^ p ^ i : ℕ) : ℂ_[p]), fun i ↦ ⟨_, rfl⟩, ?_⟩
  simpa [v] using hlim

/-- Exponentiating the part of the physical logarithm outside the similitude norm
character produces a single series on the original Lie coordinates. -/
def cmOffCharacterFrame (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) :=
  let L := mvLogOf u
  expSubst (L - characterProjection (cmTorusWeight E p hu) (cmTorusNorm E p hu) L)

theorem CMCartierParameters.radiusIntegral_iff (C : CMCartierParameters E p hu)
    (A : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    CMRadiusIntegral E p A ↔ rescale (fun i ↦ (C.scale i : ℂ_[p])) A ∈ seriesToCp.range := by
  rw [mem_range_seriesToCp_iff]
  simp only [CMRadiusIntegral, coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow, C.norm_scale]

private theorem rescale_cmLieSimQuotient (t : InfinitePlace E → ℂ_[p])
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h : constantCoeff u = 1) (γ : cmSimilitudeTorus E p hu) :
    rescale t (cmLieSimQuotient E p hu u γ) =
      expSubst (rescale (fun i ↦ (cmTorusWeight E p hu i γ : ℂ_[p])) (rescale t (mvLogOf u)) -
        (cmTorusNorm E p hu γ : ℂ_[p]) • rescale t (mvLogOf u)) := by
  let w := cmTorusWeight E p hu
  let ν := cmTorusNorm E p hu
  let L := mvLogOf u
  have hL : constantCoeff L = 0 := constantCoeff_mvLogOf h
  have h₀ : constantCoeff (rescale (fun i ↦ (w i γ : ℂ_[p])) L - (ν γ : ℂ_[p]) • L) = 0 := by
    simp [constantCoeff_rescale_mv, smul_eq_C_mul, hL]
  rw [cmLieSimQuotient, rescale_expSubst _ h₀]
  apply congrArg expSubst
  ext d
  simp only [coeff_rescale, map_sub, coeff_smul]
  ring

/-- Every similitude test on the normalized physical frame is equivalent to a single
radius bound on the off-character part. -/
theorem cmLieSimQuotient_integral_iff_offCharacter (hp3 : 3 ≤ p)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h : constantCoeff u = 1) :
    (∀ γ, CMRadiusIntegral E p (cmLieSimQuotient E p hu u γ)) ↔
      CMRadiusIntegral E p (cmOffCharacterFrame E p hu u) := by
  let C : CMCartierParameters E p hu := ⟨1, fun _ _ ↦ 0⟩
  let t (i : InfinitePlace E) := (C.scale i : ℂ_[p])
  let w := cmTorusWeight E p hu
  let ν := cmTorusNorm E p hu
  let L := mvLogOf u
  let g := rescale t L
  have hL : constantCoeff L = 0 := constantCoeff_mvLogOf h
  have hg : constantCoeff g = 0 := (constantCoeff_rescale_mv _ _).trans hL
  have hB : constantCoeff (characterProjection w ν L) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_characterProjection, coeff_zero_eq_constantCoeff_apply, hL]
    simp
  have off : rescale t (cmOffCharacterFrame E p hu u) =
      expSubst (g - characterProjection w ν g) := by
    rw [cmOffCharacterFrame, rescale_expSubst _ (show constantCoeff (L - characterProjection w ν L) = 0 by
      rw [map_sub, hL, hB, sub_zero])]
    apply congrArg expSubst
    ext d
    simp only [g, coeff_rescale, map_sub, coeff_characterProjection]
    split_ifs <;> ring
  have hc : (Nat.card (cmSimilitudeTorus E p hu)).Coprime p :=
    card_similitudeTorus_coprime p _ _ _ (W E p hu).hm (W E p hu).hh
      (fun i ↦ @card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i))
      (fun j ↦ @card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j))
  simp only [C.radiusIntegral_iff E p hu, show (fun i ↦ (C.scale i : ℂ_[p])) = t from rfl,
    rescale_cmLieSimQuotient E p hu _ u h, off]
  exact similitude_integral_iff_offCharacter w ν hc (fun γ ↦ neg_teichmullerZMod_mem_closure_nat p hp3 γ.1.2.2) hg

/-- A normalized physical series that is integral on the native polydisc automatically
satisfies the projected similitude bound on that same polydisc. -/
theorem cmOffCharacterFrame_integral_of_radius (hp3 : 3 ≤ p)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h : constantCoeff u = 1)
    (hint : CMRadiusIntegral E p u) : CMRadiusIntegral E p (cmOffCharacterFrame E p hu u) := by
  let C : CMCartierParameters E p hu := ⟨1, fun _ _ ↦ 0⟩
  let t i := (C.scale i : ℂ_[p])
  have hL := constantCoeff_mvLogOf h
  have hg := (constantCoeff_rescale_mv t (mvLogOf u)).trans hL
  have hres : expSubst (rescale t (mvLogOf u)) ∈ seriesToCp.range := by
    rw [← rescale_expSubst _ hL, expSubst_mvLogOf h]
    exact (C.radiusIntegral_iff E p hu u).mp hint
  apply (cmLieSimQuotient_integral_iff_offCharacter E p hu hp3 u h).mp
  intro γ
  apply (C.radiusIntegral_iff E p hu _).mpr
  rw [rescale_cmLieSimQuotient E p hu _ u h]
  exact similitude_integral_of_integral _ _ γ (neg_teichmullerZMod_mem_closure_nat p hp3 γ.1.2.2) hg hres

/-- On a good odd prime the physical pattern and the full coordinate condition amount to
one choice of multiplication law and two radius tests on the given series. -/
theorem exists_cmFieldPatternInputs_iff_offCharacter (hodd : 3 ≤ p)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h : constantCoeff u = 1)
    (Z : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    (∃ G : CMFieldPatternInputs E p hu hodd (rename (Equiv.prodPUnit _).symm u),
      ∀ τ, (Z τ).rescale (fun σ ↦ (G.t σ : ℂ_[p])) ∈ seriesToCp.range) ↔
    (∃ C : CMCartierParameters E p hu, C.HasMultiplicationBounds u) ∧
      CMRadiusIntegral E p (cmOffCharacterFrame E p hu u) ∧
      ∀ τ, CMRadiusIntegral E p (Z τ) := by
  rw [exists_cmFieldPatternInputs_iff_lie E p hu hodd u h Z,
    cmLieSimQuotient_integral_iff_offCharacter E p hu hodd u h]

namespace CMCartierParameters

variable {E p hu}

/-- The strict Cartier chart in the unscaled physical Lie coordinates. -/
def unscaledChart (C : CMCartierParameters E p hu) (i : InfinitePlace E) :=
  (C.scale i : ℂ_[p]) • rescale (fun j ↦ (C.scale j : ℂ_[p])⁻¹) (C.chart i)

theorem unscaledChart_zero (C : CMCartierParameters E p hu) (i : InfinitePlace E) :
    constantCoeff (C.unscaledChart i) = 0 := by
  simp only [unscaledChart, smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_rescale_mv,
    C.hasChart.choose_spec.1, mul_zero, chart]

theorem rescale_unscaledChart (C : CMCartierParameters E p hu) (i : InfinitePlace E) :
    rescale (fun j ↦ (C.scale j : ℂ_[p])) (C.unscaledChart i) = (C.scale i : ℂ_[p]) • C.chart i := by
  have hc : rescale (fun j ↦ (C.scale j : ℂ_[p]))
      (MvPowerSeries.C (C.scale i : ℂ_[p])) = MvPowerSeries.C (C.scale i : ℂ_[p]) := by
    ext d
    by_cases hd : d = 0 <;> simp [coeff_rescale, coeff_C, hd]
  rw [unscaledChart, smul_eq_C_mul, map_mul, hc, rescale_rescale]
  have one' : (fun j ↦ (C.scale j : ℂ_[p])⁻¹) * (fun j ↦ (C.scale j : ℂ_[p])) = 1 :=
    funext fun j ↦ inv_mul_cancel₀ (C.scale_ne j)
  rw [one', rescale_one, RingHom.id_apply, smul_eq_C_mul]

private theorem rescale_subst_unscaledChart (C : CMCartierParameters E p hu)
    (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    rescale (fun j ↦ (C.scale j : ℂ_[p])) (F.subst C.unscaledChart) =
      (rescale (fun j ↦ (C.scale j : ℂ_[p])) F).subst C.chart := by
  have hy : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  rw [rescale_subst_eq _ (hasSubst_of_constantCoeff_zero C.unscaledChart_zero), subst_rescale_eq _ hy]
  exact congrArg (fun z ↦ F.subst z) (funext C.rescale_unscaledChart)

theorem radiusIntegral_subst_unscaledChart (C : CMCartierParameters E p hu)
    (F : MvPowerSeries (InfinitePlace E) (valRingCp p)) :
    CMRadiusIntegral E p ((seriesToCp F).subst C.unscaledChart) := by
  rw [C.radiusIntegral_iff E p hu, C.rescale_subst_unscaledChart, C.integral_subst_chart_iff]
  exact ⟨rescale C.scale F, map_rescale _ _ _⟩

theorem frame_subst_unscaledChart (C : CMCartierParameters E p hu) (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) :
    C.frame (F.subst C.unscaledChart) = rescale (fun j ↦ (C.scale j : ℂ_[p])) F := by
  have he := (C.subst_frame (F.subst C.unscaledChart)).trans (C.rescale_subst_unscaledChart F)
  obtain ⟨Z, hZ₀, _, hYZ⟩ := strictRightInverse C.chart C.hasChart.choose_spec.2.1
  have h := congrArg (fun f ↦ MvPowerSeries.subst Z f) he
  have hy : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  have hz := hasSubst_of_constantCoeff_zero hZ₀
  simpa only [subst_comp_subst_apply hy hz, funext hYZ, subst_self, id_eq] using h

private abbrev modP (p : ℕ) [Fact p.Prime] :=
  Ideal.Quotient.mk (Ideal.span {(p : valRingCp p)})

omit [PadicPlace p] in
/-- If each coordinate of multiplication reduces to a series in the pth powers,
the pulled-back section divided by its p²-th power has the same support modulo (p).
All coefficients are computed in the valuation ring before reduction. -/
private theorem reduction_of_pullback {σ : Type} [Finite σ]
    (F : MvPowerSeries σ (valRingCp p))
    (L : σ → MvPowerSeries σ (valRingCp p)) (hL : ∀ i, constantCoeff (L i) = 0)
    (V : σ → MvPowerSeries σ (valRingCp p ⧸ Ideal.span {(p : valRingCp p)}))
    (hV : ∀ i, constantCoeff (V i) = 0)
    (hred : ∀ i, (L i).map (modP p) = expand p hp.out.ne_zero (V i)) :
    ∀ d : σ →₀ ℕ, (¬∃ e, d = p • e) →
      (p : valRingCp p) ∣ coeff d (F.subst L * (F.invOfUnit 1) ^ p ^ 2) := by
  let R := valRingCp p ⧸ Ideal.span {(p : valRingCp p)}
  let : CharP R p := charP_valRingCp_mod_prime
  let red := modP p
  let B := ((F.invOfUnit 1).map red) ^ p
  have he : (F.subst L * (F.invOfUnit 1) ^ p ^ 2).map red =
      expand p hp.out.ne_zero (((F.map red).subst V) * B.map (frobenius R p)) := by
    rw [map_mul, map_pow, map_subst (hasSubst_of_constantCoeff_zero hL),
      show (fun i ↦ (L i).map red) = (fun i ↦ expand p hp.out.ne_zero (V i)) from funext hred,
      ← expand_subst p hp.out.ne_zero (hasSubst_of_constantCoeff_zero hV), map_mul]
    congr 1
    rw [← map_expand, map_frobenius_expand]
    simp [B, sq, pow_mul]
  intro d hd
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change red (coeff d _) = 0
  rw [← coeff_map, he]
  by_contra hn
  obtain ⟨e, _, he'⟩ := support_expand_subset p hp.out.ne_zero _ hn
  exact hd ⟨e, he'.symm⟩

/-- The centered integral multiplication map in the unscaled coordinates. -/
def HasIntegralMultiplication (C : CMCartierParameters E p hu) : Prop :=
  ∃ L : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p),
    (∀ i, constantCoeff (L i) = 0) ∧
    (∀ i, rescale (fun j ↦ (C.scale j : ℂ_[p])) (seriesToCp (L i)) =
      ((p : ℂ_[p]) * (C.scale i : ℂ_[p])) • seriesToCp (X i + C.nonlinear i)) ∧
    ∃ V : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p ⧸ Ideal.span {(p : valRingCp p)}),
      (∀ i, constantCoeff (V i) = 0) ∧
      ∀ i, (L i).map (modP p) = expand p hp.out.ne_zero (V i)

/-- A rigidified integral frame in the unscaled Cartier chart satisfies both arithmetic
multiplication tests when the special-fibre multiplication factors through Frobenius. -/
theorem hasMultiplicationBounds_of_integralFrame (C : CMCartierParameters E p hu)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h₀ : constantCoeff u = 1)
    (F : MvPowerSeries (InfinitePlace E) (valRingCp p)) (hF₀ : constantCoeff F = 1)
    (hF : C.frame u = rescale (fun i ↦ (C.scale i : ℂ_[p])) (seriesToCp F))
    (hm : C.HasIntegralMultiplication) : C.HasMultiplicationBounds u := by
  obtain ⟨L, hL₀, hL, V, hV, hred⟩ := hm
  let t i := (C.scale i : ℂ_[p])
  let N i := seriesToCp (X i + C.nonlinear i)
  let Q := F.subst L * (F.invOfUnit 1) ^ p ^ 2
  have hN₀ i : constantCoeff (N i) = 0 := by
    change constantCoeff ((seriesToCp (X i) : MvPowerSeries (InfinitePlace E) ℂ_[p]) + seriesToCp (C.nonlinear i)) = 0
    rw [map_add, show (seriesToCp (X i) : MvPowerSeries (InfinitePlace E) ℂ_[p]) = X i from map_X _ _,
      constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff_apply]
    exact C.nonlinear_low i 0 (by simp)
  have hLc i : constantCoeff (seriesToCp (L i)) = 0 := congrArg (fun z : valRingCp p ↦ (z : ℂ_[p])) (hL₀ i)
  have hres : (rescale (fun _ ↦ (p : ℂ_[p])) (C.frame u)).subst N =
      rescale t (seriesToCp (F.subst L)) := by
    rw [hF, rescale_rescale, subst_rescale_eq _ (hasSubst_of_constantCoeff_zero hN₀),
      map_subst (hasSubst_of_constantCoeff_zero hL₀), rescale_subst_eq _ (hasSubst_of_constantCoeff_zero hLc)]
    congr 1
    funext i
    simpa only [Pi.mul_apply, t, N, mul_comm] using (hL i).symm
  have hcancel : F ^ p ^ 2 * Q = F.subst L := by
    rw [show Q = _ from rfl, mul_left_comm, ← mul_pow, mul_invOfUnit _ 1 hF₀, one_pow, mul_one]
  have he : C.mulQuotient u = seriesToCp Q := by
    have hs := C.mulQuotient_spec h₀
    change (rescale _ _).subst N = _ at hs
    have hrhs : C.frame u ^ p ^ 2 * rescale t (seriesToCp Q) = rescale t (seriesToCp (F.subst L)) := by
      rw [hF, ← map_pow, ← map_mul, ← map_pow, ← map_mul, hcancel]
    have hFu : IsUnit (C.frame u) := isUnit_iff_constantCoeff.mpr ((C.frame_one h₀) ▸ isUnit_one)
    have hq := (hFu.pow (p ^ 2)).mul_right_inj.mp (hs.symm.trans (hres.trans hrhs.symm))
    ext d
    have hh := congrArg (coeff d) hq
    rw [coeff_rescale, coeff_rescale] at hh
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (C.scale_ne i))) hh
  refine ⟨fun d ↦ ?_, fun d hd ↦ ?_⟩
  · rw [he]
    exact (coeff d Q).property
  · rw [he]
    exact (valRingCp.dvd_iff_norm_le _ _).mp (reduction_of_pullback F L hL₀ V hV hred d hd)

/-- Unscaled chart and chart logarithm are mutual formal inverses:
`(C.unscaledChart i).subst C.chartLog = X i`. -/
theorem unscaledChart_subst_chartLog (C : CMCartierParameters E p hu) (i : InfinitePlace E) :
    (C.unscaledChart i).subst C.chartLog = X i := by
  let t (j : InfinitePlace E) : ℂ_[p] := C.scale j
  let a (j : InfinitePlace E) : ℂ_[p] := (t j)⁻¹
  have hZ := hasSubst_of_constantCoeff_zero C.hasInverse.choose_spec.1
  have hA : HasSubst fun j ↦ rescale a (C.hasInverse.choose j) :=
    hasSubst_of_constantCoeff_zero fun j ↦ (constantCoeff_rescale_mv a _).trans (C.hasInverse.choose_spec.1 j)
  have hY : HasSubst C.chart := hasSubst_of_constantCoeff_zero C.hasChart.choose_spec.1
  have hYZ (j : InfinitePlace E) : (C.chart j).subst C.hasInverse.choose = X j := by
    apply C.subst_chart_injective
    dsimp only
    rw [subst_comp_subst_apply hZ hY, show (fun k ↦ (C.hasInverse.choose k).subst C.chart) = X from
      funext C.hasInverse.choose_spec.2, subst_self, id_eq, subst_X hY]
  have hscale (j : InfinitePlace E) :
      a j • C.chartLog j = rescale a (C.hasInverse.choose j) := by
    simp [chartLog, a, t, smul_smul, inv_mul_cancel₀ (C.scale_ne j)]
  rw [unscaledChart, subst_smul (hasSubst_of_constantCoeff_zero C.chartLog_zero),
    subst_rescale_eq _ (hasSubst_of_constantCoeff_zero C.chartLog_zero)]
  have hfun : (fun j ↦ a j • C.chartLog j) = fun j ↦ rescale a (C.hasInverse.choose j) :=
    funext hscale
  rw [hfun, ← rescale_subst_eq a hZ, hYZ i]
  ext d
  by_cases hd : d = Finsupp.single i 1
  · subst hd
    simp [coeff_rescale, a, t, mul_inv_cancel₀ (C.scale_ne i)]
  · simp [coeff_rescale, coeff_X, hd]

/-- If `u(p z) = u(z) ^ p² * Q(z)` and `Q(C.chartLog) = 1 + p • seriesToCp R` for an integral
series `R`, then `C.HasMultiplicationBounds u`. -/
theorem hasMultiplicationBounds_of_one_add_prime_mul (C : CMCartierParameters E p hu)
    (u : MvPowerSeries (InfinitePlace E) ℂ_[p]) (h₀ : constantCoeff u = 1)
    (Q : MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hQ : rescale (fun _ ↦ (p : ℂ_[p])) u = u ^ p ^ 2 * Q)
    (R : MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hR : Q.subst C.chartLog = 1 + (p : ℂ_[p]) • seriesToCp R) :
    C.HasMultiplicationBounds u := by
  let uU : (MvPowerSeries (InfinitePlace E) ℂ_[p])ˣ :=
    (isUnit_iff_constantCoeff.mpr (h₀ ▸ isUnit_one)).unit
  have huU : uU.val = u := IsUnit.unit_spec _
  have hZ : HasSubst C.chartLog := hasSubst_of_constantCoeff_zero C.chartLog_zero
  have hmul : C.mulQuotient u = Q.subst C.chartLog := by
    have hq := C.multipleQuotient_eq uU (by rwa [huU])
    rw [huU] at hq
    rw [← hq]
    let v := CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero uU
    apply (v 1 ^ p ^ 2).isUnit.mul_right_inj.mp
    rw [← Units.val_mul, mul_div_cancel, Units.val_pow_eq_pow_val]
    have hv1 : (v 1).val = u.subst C.chartLog := by
      change (CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero uU 1).val = _
      rw [CubicalMultiplication.multipleFrame_val, huU]
      simp only [one_smul]
    have hvp : (v p).val = (rescale (fun _ ↦ (p : ℂ_[p])) u).subst C.chartLog := by
      change (CubicalMultiplication.multipleFrame C.chartLog C.chartLog_zero uU p).val = _
      rw [CubicalMultiplication.multipleFrame_val, huU, subst_rescale_eq _ hZ]
      congr 1; funext i; simp only [Nat.cast_smul_eq_nsmul]
    rw [hv1, hvp, hQ, subst_mul hZ, subst_pow hZ]
  rw [HasMultiplicationBounds, hmul, hR]
  have hR_eq : (1 : MvPowerSeries (InfinitePlace E) ℂ_[p]) + (p : ℂ_[p]) • seriesToCp R =
      seriesToCp (1 + (p : valRingCp p) • R) := by
    rw [map_add, map_one, seriesToCp_smul]; rfl
  refine ⟨fun d ↦ ?_, fun d hd ↦ ?_⟩
  · rw [hR_eq]
    exact (coeff d (1 + (p : valRingCp p) • R)).property
  · have hd0 : d ≠ 0 := by
      rintro rfl
      exact hd ⟨0, by simp⟩
    rw [map_add, coeff_one, ite_eq_right hd0, zero_add, coeff_smul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (coeff d R).property

/-- Unit in `valRingCp p` representing a Teichmüller similitude weight. -/
def torusWeightVal (τ : InfinitePlace E) (γ : cmSimilitudeTorus E p hu) : (valRingCp p)ˣ :=
  (isUnit_integer_iff_norm_eq_one (p := p).mpr (by
    let : Nonempty (cmSimilitudeTorus E p hu) := ⟨γ⟩
    have hpow : (cmTorusWeight E p hu τ γ) ^ Fintype.card (cmSimilitudeTorus E p hu) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      (Fintype.card_ne_zero (α := cmSimilitudeTorus E p hu))).mp
    exact (norm_pow _ _).symm.trans
      (by rw [show (cmTorusWeight E p hu τ γ : ℂ_[p]) ^ _ = 1 from congrArg Units.val hpow, norm_one]))
    : IsUnit (⟨(cmTorusWeight E p hu τ γ : ℂ_[p]), by
      let : Nonempty (cmSimilitudeTorus E p hu) := ⟨γ⟩
      have hpow : (cmTorusWeight E p hu τ γ) ^ Fintype.card (cmSimilitudeTorus E p hu) = 1 := by
        rw [← map_pow, pow_card_eq_one, map_one]
      have h1 : ‖(cmTorusWeight E p hu τ γ : ℂ_[p])‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _)
          (Fintype.card_ne_zero (α := cmSimilitudeTorus E p hu))).mp
          ((norm_pow _ _).symm.trans
            (by rw [show (cmTorusWeight E p hu τ γ : ℂ_[p]) ^ _ = 1 from congrArg Units.val hpow, norm_one]))
      exact h1.le⟩ : valRingCp p)).unit

theorem torusWeightVal_coe (τ : InfinitePlace E) (γ : cmSimilitudeTorus E p hu) :
    ((torusWeightVal (E := E) (p := p) (hu := hu) τ γ : valRingCp p) : ℂ_[p]) =
      (cmTorusWeight E p hu τ γ : ℂ_[p]) :=
  congrArg Subtype.val (IsUnit.unit_spec _)

theorem torusWeightVal_mul (τ : InfinitePlace E) (γ₁ γ₂ : cmSimilitudeTorus E p hu) :
    torusWeightVal (E := E) (p := p) (hu := hu) τ (γ₁ * γ₂) =
      torusWeightVal τ γ₁ * torusWeightVal τ γ₂ := by
  apply Units.ext; apply Subtype.ext
  change ((torusWeightVal τ (γ₁ * γ₂) : valRingCp p) : ℂ_[p]) =
    ((torusWeightVal τ γ₁ : valRingCp p) : ℂ_[p]) * ((torusWeightVal τ γ₂ : valRingCp p) : ℂ_[p])
  simp only [torusWeightVal_coe, map_mul, Units.val_mul]

private theorem torusCard_isUnit (E : Type) [Field E] [CMType E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    IsUnit (Fintype.card (cmSimilitudeTorus E p hu) : valRingCp p) := by
  have hc : (Nat.card (cmSimilitudeTorus E p hu)).Coprime p :=
    card_similitudeTorus_coprime p _ _ _ (W E p hu).hm (W E p hu).hh
      (fun i ↦ @card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i))
      (fun j ↦ @card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j))
  exact isUnit_integer_iff_norm_eq_one.mpr
    (by rw [← Nat.card_eq_fintype_card]; exact hc.symm.norm_natCast_eq_one ℂ_[p])

/-- The inverse of `|cmSimilitudeTorus E p hu|` in `valRingCp p`. -/
def torusCardInv (E : Type) [Field E] [CMType E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hu : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1) :
    valRingCp p :=
  ((torusCard_isUnit E p hu).unit⁻¹ : (valRingCp p)ˣ)

theorem torusCardInv_mul_card :
    torusCardInv E p hu * (Fintype.card (cmSimilitudeTorus E p hu) : valRingCp p) = 1 := by
  simp [torusCardInv]

private theorem constantCoeff_rescale_ring {σ R : Type} [CommRing R]
    (a : σ → R) (f : MvPowerSeries σ R) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
    coeff_zero_eq_constantCoeff_apply]

private theorem rescale_smul_ring {σ R : Type} [CommRing R]
    (a : σ → R) (r : R) (f : MvPowerSeries σ R) :
    rescale a (r • f) = r • rescale a f := by
  apply MvPowerSeries.ext
  intro d
  simp [coeff_rescale, mul_left_comm]

omit [PadicPlace p] in
private theorem seriesToCp_injective {σ : Type} :
    Function.Injective (seriesToCp (p := p) (σ := σ)) := by
  intro f g h
  apply MvPowerSeries.ext
  intro d
  exact Subtype.ext (congrArg (coeff d) h)

omit [PadicPlace p] in
private theorem rescale_subst_valRing {σ : Type} [Fintype σ]
    (a : σ → valRingCp p) {f : σ → MvPowerSeries σ (valRingCp p)}
    (hf : ∀ i, constantCoeff (f i) = 0) (g : MvPowerSeries σ (valRingCp p)) :
    rescale a (g.subst f) = g.subst (fun i ↦ rescale a (f i)) := by
  apply seriesToCp_injective (p := p)
  have hf_cp : ∀ i, constantCoeff (seriesToCp (f i)) = 0 := fun i ↦ by
    rw [seriesToCp, constantCoeff_map, hf i, map_zero]
  rw [seriesToCp, map_rescale, map_subst (hasSubst_of_constantCoeff_zero hf),
    rescale_subst_eq _ (hasSubst_of_constantCoeff_zero hf_cp),
    map_subst (hasSubst_of_constantCoeff_zero fun i ↦ (constantCoeff_rescale_ring a _).trans (hf i))]
  congr 1; funext i; exact (map_rescale _ _ _).symm

omit [PadicPlace p] in
private theorem subst_rescale_valRing {σ : Type} [Fintype σ]
    (a : σ → valRingCp p) {f : σ → MvPowerSeries σ (valRingCp p)}
    (hf : ∀ i, constantCoeff (f i) = 0) (g : MvPowerSeries σ (valRingCp p)) :
    (rescale a g).subst f = g.subst (fun i ↦ a i • f i) := by
  apply seriesToCp_injective (p := p)
  have hf_cp : ∀ i, constantCoeff (seriesToCp (f i)) = 0 := fun i ↦ by
    rw [seriesToCp, constantCoeff_map, hf i, map_zero]
  have haf : ∀ i, constantCoeff (a i • f i) = 0 := fun i ↦ by
    rw [smul_eq_C_mul, map_mul, hf i, mul_zero]
  rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hf), map_rescale,
    subst_rescale_eq _ (hasSubst_of_constantCoeff_zero hf_cp),
    map_subst (hasSubst_of_constantCoeff_zero haf)]
  simp only [seriesToCp_smul]
  rfl

private theorem map_smul_ringHom {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : R) (f : MvPowerSeries σ R) :
    (r • f).map φ = φ r • f.map φ := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

/-- Equivariant `cmSimilitudeTorus`-average of an integral chart `Y` over `valRingCp p`. -/
def torusAverageChart
    (Y : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) (valRingCp p) :=
  torusCardInv E p hu • ∑ γ : cmSimilitudeTorus E p hu,
    ((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val •
      rescale (fun σ ↦ (torusWeightVal σ γ : valRingCp p)) (Y τ)

private theorem torusAverageChart_constantCoeff
    (Y : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY₀ : ∀ τ, constantCoeff (Y τ) = 0) (τ : InfinitePlace E) :
    constantCoeff (torusAverageChart (E := E) (p := p) (hu := hu) Y τ) = 0 := by
  simp [torusAverageChart, constantCoeff_rescale_ring, hY₀]

private theorem torusAverageChart_linear
    (Y : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY₁ : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
      coeff d (Y τ) = coeff d (X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)))
    (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree ≤ 1) :
    coeff d (torusAverageChart (E := E) (p := p) (hu := hu) Y τ) =
      coeff d (X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)) := by
  simp only [torusAverageChart, coeff_smul, map_sum, coeff_rescale]
  have hterm (γ : cmSimilitudeTorus E p hu) :
      ((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val *
        (d.prod (fun σ k ↦ (torusWeightVal σ γ : valRingCp p) ^ k) * coeff d (Y τ)) =
        coeff d (X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)) := by
    rw [hY₁ τ d hd]
    by_cases hdx : d = Finsupp.single τ 1
    · subst hdx
      simp [coeff_X, Finsupp.prod_single_index]
    · simp [coeff_X, hdx]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    torusCardInv_mul_card, one_mul]

private theorem torusAverageChart_equivariant
    (Y : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (γ₀ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E) :
    rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p))
        (torusAverageChart (E := E) (p := p) (hu := hu) Y τ) =
      (torusWeightVal τ γ₀ : valRingCp p) • torusAverageChart (E := E) (p := p) (hu := hu) Y τ := by
  simp only [torusAverageChart, rescale_smul_ring, map_sum, rescale_rescale]
  rw [smul_comm (torusWeightVal (E := E) (p := p) (hu := hu) τ γ₀ : valRingCp p) (torusCardInv E p hu)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight γ₀) _ _ fun γ ↦ ?_
  change ((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val • _ =
    (torusWeightVal τ γ₀ : valRingCp p) •
      ((torusWeightVal τ (γ * γ₀))⁻¹ : (valRingCp p)ˣ).val • _
  rw [smul_smul]
  have hw_prod : (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ : valRingCp p)) *
      (fun σ ↦ (torusWeightVal σ γ₀ : valRingCp p)) =
      fun σ ↦ (torusWeightVal σ (γ * γ₀) : valRingCp p) := funext fun σ ↦ by
    simp [torusWeightVal_mul]
  rw [hw_prod]
  congr 1
  have hw_inv : (torusWeightVal (E := E) (p := p) (hu := hu) τ (γ * γ₀))⁻¹ =
      (torusWeightVal τ γ)⁻¹ * (torusWeightVal τ γ₀)⁻¹ := by
    rw [torusWeightVal_mul τ γ γ₀, mul_inv_rev, mul_comm]
  calc ((torusWeightVal τ γ)⁻¹ : (valRingCp p)ˣ).val
      = (torusWeightVal τ γ₀ : valRingCp p) *
          (((torusWeightVal τ γ)⁻¹ : (valRingCp p)ˣ).val *
            ((torusWeightVal τ γ₀)⁻¹ : (valRingCp p)ˣ).val) := by
        rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (torusWeightVal τ γ₀ : valRingCp p) *
          ((torusWeightVal τ (γ * γ₀))⁻¹ : (valRingCp p)ˣ).val := by
        rw [hw_inv, Units.val_mul]

private theorem torusAverageChart_mod_prime
    (Y : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY_equiv_mod : ∀ (γ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E),
      C (p : valRingCp p) ∣
        rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ) -
          (torusWeightVal τ γ : valRingCp p) • Y τ)
    (τ : InfinitePlace E) :
    C (p : valRingCp p) ∣ torusAverageChart (E := E) (p := p) (hu := hu) Y τ - Y τ := by
  have hsub : torusAverageChart (E := E) (p := p) (hu := hu) Y τ - Y τ =
      torusCardInv E p hu • ∑ γ : cmSimilitudeTorus E p hu,
        ((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val •
          (rescale (fun σ ↦ (torusWeightVal σ γ : valRingCp p)) (Y τ) -
            (torusWeightVal τ γ : valRingCp p) • Y τ) := by
    simp only [torusAverageChart, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul (valRingCp p), smul_smul, torusCardInv_mul_card, one_smul]
  rw [hsub, smul_eq_C_mul]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun γ _ ↦ ?_) _
  rw [smul_eq_C_mul]
  exact dvd_mul_of_dvd_right (hY_equiv_mod γ τ) _

private theorem coeff_subst_low_deg_zero {ι R : Type} [Fintype ι] [CommRing R]
    (N : MvPowerSeries ι R) (hN : ∀ d : ι →₀ ℕ, d.degree < 2 → coeff d N = 0)
    (f : ι → MvPowerSeries ι R) (hf : ∀ i, constantCoeff (f i) = 0)
    (d : ι →₀ ℕ) (hd : d.degree < 2) :
    coeff d (N.subst f) = 0 := by
  have hpow0 : ∀ (g : MvPowerSeries ι R), constantCoeff g = 0 →
      ∀ (m : ℕ) (b : ι →₀ ℕ), b.degree < m → coeff b (g ^ m) = 0 := by
    intro g hg m
    induction m with
    | zero => intro b hb; omega
    | succ m ihm =>
      intro b hb
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hydeg : y.1.degree + y.2.degree = b.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
      by_cases hy2 : y.2 = 0
      · rw [hy2, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
      · have hy2pos : 1 ≤ y.2.degree := by
          obtain ⟨i, hi⟩ : ∃ i, y.2 i ≠ 0 := by
            by_contra! h0
            exact hy2 (Finsupp.ext h0)
          have hmem : i ∈ y.2.support := Finsupp.mem_support_iff.mpr hi
          have hle : y.2 i ≤ y.2.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
          omega
        rw [ihm y.1 (by omega), zero_mul]
  have hord : ∀ (e b : ι →₀ ℕ), b.degree < e.degree →
      coeff b (e.prod fun σ k ↦ (f σ) ^ k) = 0 := by
    intro e
    induction e using Finsupp.induction with
    | zero => intro b hb; simp at hb
    | single_add σ k e hσ hk ih =>
      intro b hb
      rw [map_add Finsupp.degree, Finsupp.degree_single] at hb
      rw [Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _),
        Finsupp.prod_single_index (h := fun σ k ↦ (f σ) ^ k) (pow_zero _), coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hdeg : x.1.degree + x.2.degree = b.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      by_cases hx1 : x.1.degree < k
      · rw [hpow0 (f σ) (hf σ) k x.1 hx1, zero_mul]
      · rw [ih x.2 (by omega), mul_zero]
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hf)]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  by_cases he : e.degree < 2
  · rw [hN e he, zero_smul]
  · rw [hord e d (by omega), smul_zero]

private theorem strictInverse_equivariant
    (Yavg Zavg : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hYavg₀ : ∀ τ, constantCoeff (Yavg τ) = 0)
    (hZavg₀ : ∀ τ, constantCoeff (Zavg τ) = 0)
    (hYZ : ∀ τ, (Yavg τ).subst Zavg = X τ)
    (hZY : ∀ τ, (Zavg τ).subst Yavg = X τ)
    (hYavg_eq : ∀ (γ₀ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E),
      rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p)) (Yavg τ) =
        (torusWeightVal τ γ₀ : valRingCp p) • Yavg τ)
    (γ₀ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E) :
    rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p)) (Zavg τ) =
      (torusWeightVal τ γ₀ : valRingCp p) • Zavg τ := by
  let a (σ : InfinitePlace E) : valRingCp p := (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p)
  let b (σ : InfinitePlace E) : valRingCp p := ((torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀)⁻¹ : (valRingCp p)ˣ).val
  have hab (σ : InfinitePlace E) : a σ * b σ = 1 := by simp [a, b, ← Units.val_mul]
  have hba (σ : InfinitePlace E) : b σ * a σ = 1 := by simp [a, b, ← Units.val_mul]
  have hYavg_subst : HasSubst Yavg := hasSubst_of_constantCoeff_zero hYavg₀
  have hZavg_subst : HasSubst Zavg := hasSubst_of_constantCoeff_zero hZavg₀
  have harg_subst : HasSubst (fun ρ ↦ b ρ • rescale a (Zavg ρ)) :=
    hasSubst_of_constantCoeff_zero fun ρ ↦ by simp [smul_eq_C_mul, constantCoeff_rescale_ring, hZavg₀]
  have hres_Z (σ : InfinitePlace E) :
      (Yavg σ).subst (fun ρ ↦ b ρ • rescale a (Zavg ρ)) = X σ := by
    rw [← subst_rescale_valRing b (fun ρ ↦ (constantCoeff_rescale_ring a _).trans (hZavg₀ ρ)) (Yavg σ),
      ← rescale_subst_valRing a hZavg₀ (rescale b (Yavg σ))]
    have hYb : rescale b (Yavg σ) = b σ • Yavg σ := by
      have h := congrArg (rescale b) (hYavg_eq γ₀ σ)
      rw [rescale_rescale, show a * b = 1 from funext hab, rescale_one, RingHom.id_apply,
        rescale_smul_ring] at h
      have h2 := congrArg (b σ • ·) h
      rw [smul_smul, hba σ, one_smul] at h2
      exact h2.symm
    rw [hYb, subst_smul hZavg_subst, hYZ σ, rescale_smul_ring]
    ext d
    by_cases hd : d = Finsupp.single σ 1
    · subst hd; simp [coeff_rescale, hba σ]
    · simp [coeff_rescale, coeff_X, hd]
  have hsub := congrArg (fun f : MvPowerSeries (InfinitePlace E) (valRingCp p) ↦
    f.subst (fun ρ ↦ b ρ • rescale a (Zavg ρ))) (hZY τ)
  rw [subst_comp_subst_apply hYavg_subst harg_subst,
    show (fun σ ↦ (Yavg σ).subst (fun ρ ↦ b ρ • rescale a (Zavg ρ))) = X from funext hres_Z,
    subst_self, id_eq, subst_X harg_subst] at hsub
  have h2 := congrArg (a τ • ·) hsub.symm
  rw [smul_smul, hab τ, one_smul] at h2
  exact h2

private def navgSeries
    (Y N Zavg : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (τ : InfinitePlace E) : MvPowerSeries (InfinitePlace E) (valRingCp p) :=
  torusCardInv E p hu • ∑ γ : cmSimilitudeTorus E p hu,
    ((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val •
      (N τ).subst (fun σ ↦ (rescale (fun ρ ↦ (torusWeightVal ρ γ : valRingCp p)) (Y σ)).subst Zavg)

private theorem navgSeries_low
    (Y N Zavg : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY₀ : ∀ τ, constantCoeff (Y τ) = 0) (hZavg₀ : ∀ τ, constantCoeff (Zavg τ) = 0)
    (hN_low : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree < 2 → coeff d (N τ) = 0)
    (τ : InfinitePlace E) (d : InfinitePlace E →₀ ℕ) (hd : d.degree < 2) :
    coeff d (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ) = 0 := by
  have hZavg_subst : HasSubst Zavg := hasSubst_of_constantCoeff_zero hZavg₀
  simp only [navgSeries, coeff_smul, map_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun γ _ ↦ mul_eq_zero_of_right _ ?_)
  exact coeff_subst_low_deg_zero (N τ) (hN_low τ) _
    (fun σ ↦ constantCoeff_subst_eq_zero hZavg_subst hZavg₀ (by rw [constantCoeff_rescale_ring, hY₀])) d hd

private theorem navgSeries_equivariant
    (Y N Zavg : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY₀ : ∀ τ, constantCoeff (Y τ) = 0) (hZavg₀ : ∀ τ, constantCoeff (Zavg τ) = 0)
    (hZavg_eq : ∀ (γ₀ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E),
      rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p)) (Zavg τ) =
        (torusWeightVal τ γ₀ : valRingCp p) • Zavg τ)
    (γ₀ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E) :
    rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p))
        (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ) =
      (torusWeightVal τ γ₀ : valRingCp p) • navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ := by
  have hZavg_subst : HasSubst Zavg := hasSubst_of_constantCoeff_zero hZavg₀
  simp only [navgSeries, rescale_smul_ring, map_sum]
  rw [smul_comm (torusWeightVal (E := E) (p := p) (hu := hu) τ γ₀ : valRingCp p) (torusCardInv E p hu)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight γ₀) _ _ fun γ ↦ ?_
  change ((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val • _ =
    (torusWeightVal τ γ₀ : valRingCp p) •
      ((torusWeightVal τ (γ * γ₀))⁻¹ : (valRingCp p)ˣ).val • _
  rw [smul_smul]
  have hsub0 (σ : InfinitePlace E) :
      constantCoeff ((rescale (fun ρ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) ρ γ : valRingCp p))
        (Y σ)).subst Zavg) = 0 :=
    constantCoeff_subst_eq_zero hZavg_subst hZavg₀ (by rw [constantCoeff_rescale_ring, hY₀])
  have hres_sub :
      rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p))
        ((N τ).subst (fun σ ↦ (rescale (fun ρ ↦ (torusWeightVal ρ γ : valRingCp p)) (Y σ)).subst Zavg)) =
      (N τ).subst (fun σ ↦ (rescale (fun ρ ↦ (torusWeightVal ρ (γ * γ₀) : valRingCp p)) (Y σ)).subst Zavg) := by
    rw [rescale_subst_valRing _ hsub0]
    congr 1; funext σ
    rw [rescale_subst_valRing _ hZavg₀]
    have harg : (fun ρ ↦ rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ₀ : valRingCp p))
        (Zavg ρ)) = fun ρ ↦ (torusWeightVal ρ γ₀ : valRingCp p) • Zavg ρ := funext (hZavg_eq γ₀)
    rw [harg, ← subst_rescale_valRing _ hZavg₀, rescale_rescale]
    congr 3; funext ρ; simp [torusWeightVal_mul]
  rw [hres_sub]
  congr 1
  have hw_inv : (torusWeightVal (E := E) (p := p) (hu := hu) τ (γ * γ₀))⁻¹ =
      (torusWeightVal τ γ)⁻¹ * (torusWeightVal τ γ₀)⁻¹ := by
    rw [torusWeightVal_mul τ γ γ₀, mul_inv_rev, mul_comm]
  calc ((torusWeightVal τ γ)⁻¹ : (valRingCp p)ˣ).val
      = (torusWeightVal τ γ₀ : valRingCp p) *
          (((torusWeightVal τ γ)⁻¹ : (valRingCp p)ˣ).val *
            ((torusWeightVal τ γ₀)⁻¹ : (valRingCp p)ˣ).val) := by
        rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (torusWeightVal τ γ₀ : valRingCp p) *
          ((torusWeightVal τ (γ * γ₀))⁻¹ : (valRingCp p)ˣ).val := by
        rw [hw_inv, Units.val_mul]

omit [PadicPlace p] in
private theorem map_modP_eq_zero_of_C_p_dvd {σ : Type} {f : MvPowerSeries σ (valRingCp p)}
    (h : C (p : valRingCp p) ∣ f) : f.map (modP p) = 0 := by
  obtain ⟨D, rfl⟩ := h
  apply MvPowerSeries.ext
  intro d
  rw [coeff_map, coeff_C_mul, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul, map_zero]

private theorem navgSeries_mod_prime
    (Y N Zavg : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY₀ : ∀ τ, constantCoeff (Y τ) = 0) (hZavg₀ : ∀ τ, constantCoeff (Zavg τ) = 0)
    (hYZavg : ∀ τ, (torusAverageChart (E := E) (p := p) (hu := hu) Y τ).subst Zavg = X τ)
    (hN_mod : ∀ τ, C (p : valRingCp p) ∣
      N τ + X (cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ))) ^
        p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ))
    (hY_equiv_mod : ∀ (γ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E),
      C (p : valRingCp p) ∣
        rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ) -
          (torusWeightVal τ γ : valRingCp p) • Y τ)
    (τ : InfinitePlace E) :
    C (p : valRingCp p) ∣
      navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ +
        X (cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ))) ^
          p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ) := by
  let red := modP p
  let τp := cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ))
  let q := p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ)
  have hZavg_subst : HasSubst Zavg := hasSubst_of_constantCoeff_zero hZavg₀
  have hYavg_mod := torusAverageChart_mod_prime (E := E) (p := p) (hu := hu) Y hY_equiv_mod
  have hNred : (N τ).map red = -(X τp ^ q) := by
    have h0 : (N τ + X τp ^ q).map red = 0 := map_modP_eq_zero_of_C_p_dvd (hN_mod τ)
    rw [map_add, map_pow, map_X] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have harg_red (γ : cmSimilitudeTorus E p hu) (σ : InfinitePlace E) :
      ((rescale (fun ρ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) ρ γ : valRingCp p))
        (Y σ)).subst Zavg).map red = red (torusWeightVal σ γ : valRingCp p) • X σ := by
    have hY_red : (Y σ).map red = (torusAverageChart (E := E) (p := p) (hu := hu) Y σ).map red := by
      have h0 : (torusAverageChart (E := E) (p := p) (hu := hu) Y σ - Y σ).map red = 0 :=
        map_modP_eq_zero_of_C_p_dvd (hYavg_mod σ)
      rw [map_sub] at h0
      exact (sub_eq_zero.mp h0).symm
    have hY_eq_red : (rescale (fun ρ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) ρ γ : valRingCp p))
        (Y σ)).map red = red (torusWeightVal σ γ : valRingCp p) •
          (torusAverageChart (E := E) (p := p) (hu := hu) Y σ).map red := by
      have h0 : (rescale (fun ρ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) ρ γ : valRingCp p))
          (Y σ) - (torusWeightVal σ γ : valRingCp p) • Y σ).map red = 0 :=
        map_modP_eq_zero_of_C_p_dvd (hY_equiv_mod γ σ)
      rw [map_sub, map_smul_ringHom, hY_red] at h0
      exact sub_eq_zero.mp h0
    have hZred_sub : HasSubst (fun ρ ↦ (Zavg ρ).map red) :=
      hasSubst_of_constantCoeff_zero fun ρ ↦ by rw [constantCoeff_map, hZavg₀, map_zero]
    rw [map_subst hZavg_subst, hY_eq_red, subst_smul hZred_sub, ← map_subst hZavg_subst, hYZavg σ, map_X]
  have hterm_red (γ : cmSimilitudeTorus E p hu) :
      (((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val •
        (N τ).subst (fun σ ↦ (rescale (fun ρ ↦ (torusWeightVal ρ γ : valRingCp p))
          (Y σ)).subst Zavg)).map red = -(X τp ^ q) := by
    have hsub0 (σ : InfinitePlace E) :
        constantCoeff ((rescale (fun ρ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) ρ γ : valRingCp p))
          (Y σ)).subst Zavg) = 0 :=
      constantCoeff_subst_eq_zero hZavg_subst hZavg₀ (by rw [constantCoeff_rescale_ring, hY₀])
    rw [map_smul_ringHom, map_subst (hasSubst_of_constantCoeff_zero hsub0), hNred]
    simp_rw [harg_red γ]
    have hsubX : HasSubst (fun σ ↦ red (torusWeightVal (E := E) (p := p) (hu := hu) σ γ : valRingCp p) •
        (X σ : MvPowerSeries (InfinitePlace E) _)) :=
      hasSubst_of_constantCoeff_zero fun σ ↦ by rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
    rw [← coe_substAlgHom hsubX, map_neg, map_pow, coe_substAlgHom, subst_X hsubX,
      smul_pow, smul_neg, smul_smul]
    have hpow_w : (torusWeightVal (E := E) (p := p) (hu := hu) τp γ : valRingCp p) ^ q =
        (torusWeightVal τ γ : valRingCp p) := by
      apply Subtype.ext
      change ((torusWeightVal τp γ : valRingCp p) : ℂ_[p]) ^ q = ((torusWeightVal τ γ : valRingCp p) : ℂ_[p])
      simp only [torusWeightVal_coe, τp, q]
      exact congrArg Units.val (cmTorusWeight_pred_pow E p hu γ τ)
    rw [← map_pow, hpow_w, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_smul]
  have hmap_eq : (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ + X τp ^ q).map red = 0 := by
    have hnavg_red : (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ).map red =
        red (torusCardInv E p hu) • ∑ γ : cmSimilitudeTorus E p hu,
          (((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val •
            (N τ).subst (fun σ ↦ (rescale (fun ρ ↦ (torusWeightVal ρ γ : valRingCp p))
              (Y σ)).subst Zavg)).map red := by
      rw [navgSeries, map_smul_ringHom, map_sum]
    rw [map_add, hnavg_red]
    simp_rw [hterm_red]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (valRingCp p ⧸ Ideal.span {(p : valRingCp p)}),
      smul_smul, ← map_natCast red, ← map_mul, torusCardInv_mul_card, map_one, one_smul, map_pow,
      map_X, neg_add_cancel]
  have hcoeff_dvd (d : InfinitePlace E →₀ ℕ) :
      (p : valRingCp p) ∣ coeff d (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ + X τp ^ q) := by
    have h0 : red (coeff d (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ + X τp ^ q)) = 0 := by
      rw [← coeff_map, hmap_eq, map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let Q : MvPowerSeries (InfinitePlace E) (valRingCp p) := fun d ↦ (hcoeff_dvd d).choose
  refine ⟨Q, ?_⟩
  apply MvPowerSeries.ext
  intro d
  rw [coeff_C_mul]
  exact (hcoeff_dvd d).choose_spec

private theorem navgSeries_functional_eq
    (Y N Zavg : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY₀ : ∀ τ, constantCoeff (Y τ) = 0) (hZavg₀ : ∀ τ, constantCoeff (Zavg τ) = 0)
    (hZYavg : ∀ τ, (Zavg τ).subst (torusAverageChart (E := E) (p := p) (hu := hu) Y) = X τ)
    (hY_mul : ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (seriesToCp (Y τ)) =
      (p : ℂ_[p]) • (seriesToCp (Y τ) + (seriesToCp (N τ)).subst (fun i ↦ seriesToCp (Y i))))
    (τ : InfinitePlace E) :
    rescale (fun _ ↦ (p : ℂ_[p]))
        (seriesToCp (torusAverageChart (E := E) (p := p) (hu := hu) Y τ)) =
      (p : ℂ_[p]) •
        (seriesToCp (torusAverageChart (E := E) (p := p) (hu := hu) Y τ) +
          (seriesToCp (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ)).subst
            (fun i ↦ seriesToCp (torusAverageChart (E := E) (p := p) (hu := hu) Y i))) := by
  let Yavg := torusAverageChart (E := E) (p := p) (hu := hu) Y
  have hYavg₀ := torusAverageChart_constantCoeff (E := E) (p := p) (hu := hu) Y hY₀
  have hYavg_subst : HasSubst Yavg := hasSubst_of_constantCoeff_zero hYavg₀
  have hZavg_subst : HasSubst Zavg := hasSubst_of_constantCoeff_zero hZavg₀
  have hYavg_cp : seriesToCp (Yavg τ) =
      (torusCardInv E p hu : ℂ_[p]) • ∑ γ : cmSimilitudeTorus E p hu,
        ((((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val : valRingCp p) : ℂ_[p]) •
          rescale (fun σ ↦ ((torusWeightVal σ γ : valRingCp p) : ℂ_[p])) (seriesToCp (Y τ)) := by
    simp only [Yavg, torusAverageChart, seriesToCp_smul, map_sum, seriesToCp, map_rescale]
    rfl
  have hNavg_sub : (seriesToCp (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ)).subst
      (fun i ↦ seriesToCp (Yavg i)) =
      (torusCardInv E p hu : ℂ_[p]) • ∑ γ : cmSimilitudeTorus E p hu,
        ((((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val : valRingCp p) : ℂ_[p]) •
          (seriesToCp (N τ)).subst (fun σ ↦ rescale (fun ρ ↦ ((torusWeightVal ρ γ : valRingCp p) : ℂ_[p]))
            (seriesToCp (Y σ))) := by
    have hYavg_cp_sub : HasSubst (fun i ↦ seriesToCp (Yavg i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hYavg₀]; rfl
    have hN_cp : seriesToCp (navgSeries (E := E) (p := p) (hu := hu) Y N Zavg τ) =
        (torusCardInv E p hu : ℂ_[p]) • ∑ γ : cmSimilitudeTorus E p hu,
          ((((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val : valRingCp p) : ℂ_[p]) •
            seriesToCp ((N τ).subst (fun σ ↦ (rescale (fun ρ ↦ (torusWeightVal ρ γ : valRingCp p))
              (Y σ)).subst Zavg)) := by
      simp only [navgSeries, seriesToCp_smul, map_sum]
    rw [hN_cp, subst_smul hYavg_cp_sub, ← coe_substAlgHom hYavg_cp_sub, map_sum]
    congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [coe_substAlgHom hYavg_cp_sub, subst_smul hYavg_cp_sub]
    congr 1
    have hsub0 (σ : InfinitePlace E) :
        constantCoeff ((rescale (fun ρ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) ρ γ : valRingCp p))
          (Y σ)).subst Zavg) = 0 :=
      constantCoeff_subst_eq_zero hZavg_subst hZavg₀ (by rw [constantCoeff_rescale_ring, hY₀])
    rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hsub0),
      subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun σ ↦ by rw [constantCoeff_map, hsub0]; rfl) hYavg_cp_sub]
    congr 1; funext σ
    rw [map_subst hZavg_subst,
      subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun ρ ↦ by rw [constantCoeff_map, hZavg₀]; rfl) hYavg_cp_sub]
    have hZY_cp : (fun ρ ↦ (seriesToCp (Zavg ρ)).subst (fun i ↦ seriesToCp (Yavg i))) = X := by
      funext ρ
      rw [seriesToCp, ← map_subst hYavg_subst, hZYavg ρ, map_X]
    change ((rescale _ (Y σ)).map (valRingCp p).subtype).subst
        (fun ρ ↦ (seriesToCp (Zavg ρ)).subst (fun i ↦ seriesToCp (Yavg i))) = _
    rw [hZY_cp, subst_self, id_eq, map_rescale]
    rfl
  change rescale _ (seriesToCp (Yavg τ)) = _
  rw [hYavg_cp, hNavg_sub, rescale_smul_ring, map_sum, ← smul_add, ← Finset.sum_add_distrib,
    smul_comm (p : ℂ_[p]) (torusCardInv E p hu : ℂ_[p])]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [rescale_smul_ring, ← smul_add,
    smul_comm (p : ℂ_[p]) ((((torusWeightVal (E := E) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val : valRingCp p) : ℂ_[p])]
  congr 1
  rw [rescale_rescale, show (fun σ ↦ ((torusWeightVal (E := E) (p := p) (hu := hu) σ γ : valRingCp p) : ℂ_[p])) *
    (fun _ ↦ (p : ℂ_[p])) =
    (fun _ ↦ (p : ℂ_[p])) * (fun σ ↦ ((torusWeightVal σ γ : valRingCp p) : ℂ_[p])) from mul_comm _ _,
    ← rescale_rescale, hY_mul τ, rescale_smul_ring, map_add,
    rescale_subst_eq _ (hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hY₀]; rfl)]

/-- **General-`E` equivariant-averaging Cartier chart constructor:**
Given ANY integral strict chart `Y` over `valRingCp p` whose `p`-multiplication has the CM Dieudonné
form modulo `(p)` and which is `cmSimilitudeTorus`-equivariant modulo `(p)`, its
`cmSimilitudeTorus`-average `torusAverageChart Y` is the exact strict chart `C.chart` of a
`CMCartierParameters` structure `C` with the chosen `scaleUnit`. -/
theorem exists_of_integralChart_mod_prime
    (scaleUnit : InfinitePlace E → (valRingCp p)ˣ)
    (Y : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hY₀ : ∀ τ, constantCoeff (Y τ) = 0)
    (hY₁ : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree ≤ 1 →
      coeff d (Y τ) = coeff d (X τ : MvPowerSeries (InfinitePlace E) (valRingCp p)))
    (N : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hN_low : ∀ τ (d : InfinitePlace E →₀ ℕ), d.degree < 2 → coeff d (N τ) = 0)
    (hN_mod : ∀ τ, C (p : valRingCp p) ∣
      N τ + X (cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ))) ^
        p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ))
    (hY_mul : ∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (seriesToCp (Y τ)) =
      (p : ℂ_[p]) • (seriesToCp (Y τ) + (seriesToCp (N τ)).subst (fun i ↦ seriesToCp (Y i))))
    (hY_equiv_mod : ∀ (γ : cmSimilitudeTorus E p hu) (τ : InfinitePlace E),
      C (p : valRingCp p) ∣
        rescale (fun σ ↦ (torusWeightVal (E := E) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ) -
          (torusWeightVal τ γ : valRingCp p) • Y τ) :
    ∃ C : CMCartierParameters E p hu,
      C.scaleUnit = scaleUnit ∧
      ∀ τ, C.chart τ = seriesToCp (torusAverageChart (E := E) (p := p) (hu := hu) Y τ) := by
  let Yavg := torusAverageChart (E := E) (p := p) (hu := hu) Y
  have hYavg₀ := torusAverageChart_constantCoeff (E := E) (p := p) (hu := hu) Y hY₀
  have hYavg₁ := torusAverageChart_linear (E := E) (p := p) (hu := hu) Y hY₁
  have hYavg_eq := torusAverageChart_equivariant (E := E) (p := p) (hu := hu) Y
  obtain ⟨Zavg, hZavg₀, hZavg₁, hYZavg⟩ := strictRightInverse Yavg hYavg₁
  obtain ⟨Tavg, hTavg₀, _, hZTavg⟩ := strictRightInverse Zavg hZavg₁
  have hT_eq_Y : Tavg = Yavg := by
    funext τ
    have h := congrArg (fun f : MvPowerSeries (InfinitePlace E) (valRingCp p) ↦ f.subst Tavg) (hYZavg τ)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZavg₀) (hasSubst_of_constantCoeff_zero hTavg₀),
      show (fun i ↦ (Zavg i).subst Tavg) = X from funext hZTavg,
      subst_X (hasSubst_of_constantCoeff_zero hTavg₀)] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  have hZYavg (τ : InfinitePlace E) : (Zavg τ).subst Yavg = X τ := hT_eq_Y ▸ hZTavg τ
  have hZavg_eq := strictInverse_equivariant Yavg Zavg hYavg₀ hZavg₀ hYZavg hZYavg hYavg_eq
  let Navg := navgSeries (E := E) (p := p) (hu := hu) Y N Zavg
  have hNavg_low := navgSeries_low (E := E) (p := p) (hu := hu) Y N Zavg hY₀ hZavg₀ hN_low
  have hNavg_eq := navgSeries_equivariant (E := E) (p := p) (hu := hu) Y N Zavg hY₀ hZavg₀ hZavg_eq
  have hNavg_mod := navgSeries_mod_prime (E := E) (p := p) (hu := hu) Y N Zavg hY₀ hZavg₀ hYZavg hN_mod hY_equiv_mod
  choose Ravg hRavg using hNavg_mod
  let C : CMCartierParameters E p hu := ⟨scaleUnit, fun τ ⟨d, _⟩ ↦ coeff d (Ravg τ)⟩
  have hC_nl (τ : InfinitePlace E) : C.nonlinear τ = Navg τ := by
    let τp := cmFieldWord_markEquiv E p ((cmFieldWord E p).predMark ((cmFieldWord_markEquiv E p).symm τ))
    let q := p ^ (cmFieldWord E p).predExp ((cmFieldWord_markEquiv E p).symm τ)
    apply MvPowerSeries.ext
    intro d
    by_cases hd2 : d.degree < 2
    · exact (Subtype.ext (C.nonlinear_low τ d hd2) : coeff d (C.nonlinear τ) = 0).trans (hNavg_low τ d hd2).symm
    · push Not at hd2
      by_cases hχ : monomialCharacter (cmTorusWeight E p hu) d = cmTorusWeight E p hu τ
      · have hrem : coeff d (C.remainder τ) = coeff d (Ravg τ) := by
          change (if h : _ then _ else _) = _
          rw [dite_eq_left ⟨hd2, hχ⟩]
        have hR := congrArg (coeff d) (hRavg τ)
        rw [map_add, coeff_C_mul] at hR
        rw [CMCartierParameters.nonlinear, map_add, map_neg, coeff_smul, hrem]
        change -(coeff d (X τp ^ q)) + (p : valRingCp p) * coeff d (Ravg τ) = coeff d (Navg τ)
        rw [← hR, add_comm (coeff d (Navg τ)), neg_add_cancel_left]
      · have h1 : coeff d (C.nonlinear τ) = 0 := by
          have hrem : coeff d (C.remainder τ) = 0 := by
            change (if h : _ then _ else _) = _
            rw [dite_eq_right (fun h ↦ hχ h.2)]
          rw [CMCartierParameters.nonlinear, map_add, map_neg, coeff_smul, hrem, mul_zero, add_zero,
            coeff_X_pow, ite_eq_right, neg_zero]
          rintro rfl
          apply hχ
          ext γ
          simpa only [monomialCharacter,
            Finsupp.prod_single_index (h := fun i n ↦ cmTorusWeight E p hu i ^ n) (pow_zero _),
            MonoidHom.pow_apply] using congrArg Units.val (cmTorusWeight_pred_pow E p hu γ τ)
        have h2 : coeff d (Navg τ) = 0 := by
          obtain ⟨γ, hγ⟩ : ∃ γ : cmSimilitudeTorus E p hu,
              monomialCharacter (cmTorusWeight E p hu) d γ ≠ cmTorusWeight E p hu τ γ := by
            by_contra! hall; exact hχ (MonoidHom.ext hall)
          have heq := congrArg (coeff d) (hNavg_eq γ τ)
          rw [coeff_rescale, coeff_smul] at heq
          have hcoe : (monomialCharacter (cmTorusWeight E p hu) d γ : ℂ_[p]) *
              ((coeff d (Navg τ) : valRingCp p) : ℂ_[p]) =
              (cmTorusWeight E p hu τ γ : ℂ_[p]) * ((coeff d (Navg τ) : valRingCp p) : ℂ_[p]) := by
            have h := congrArg (valRingCp p).subtype heq
            rw [map_mul, map_mul, Finsupp.prod, map_prod] at h
            have hprod : (∏ x ∈ d.support, (valRingCp p).subtype ((torusWeightVal (E := E) (p := p) (hu := hu) x γ : valRingCp p) ^ d x)) =
                (monomialCharacter (cmTorusWeight E p hu) d γ : ℂ_[p]) := by
              rw [monomialCharacter, Finsupp.prod, MonoidHom.finsetProd_apply,
                ← Units.coeHom_apply, map_prod]
              refine Finset.prod_congr rfl fun x _ ↦ ?_
              rw [map_pow, MonoidHom.pow_apply, map_pow, Units.coeHom_apply,
                show (valRingCp p).subtype (torusWeightVal (E := E) (p := p) (hu := hu) x γ : valRingCp p) =
                  (cmTorusWeight E p hu x γ : ℂ_[p]) from torusWeightVal_coe x γ]
            rw [hprod, show (valRingCp p).subtype (torusWeightVal (E := E) (p := p) (hu := hu) τ γ : valRingCp p) =
              (cmTorusWeight E p hu τ γ : ℂ_[p]) from torusWeightVal_coe τ γ] at h
            exact h
          have hdiff_ne : (monomialCharacter (cmTorusWeight E p hu) d γ : ℂ_[p]) -
              (cmTorusWeight E p hu τ γ : ℂ_[p]) ≠ 0 :=
            sub_ne_zero.mpr fun heq' ↦ hγ (Units.ext heq')
          have hmul0 : ((monomialCharacter (cmTorusWeight E p hu) d γ : ℂ_[p]) -
              (cmTorusWeight E p hu τ γ : ℂ_[p])) * ((coeff d (Navg τ) : valRingCp p) : ℂ_[p]) = 0 := by
            rw [sub_mul, sub_eq_zero]; exact hcoe
          exact Subtype.ext ((mul_eq_zero.mp hmul0).resolve_left hdiff_ne)
        rw [h1, h2]
  have hYavg_fe (τ : InfinitePlace E) :
      rescale (fun _ ↦ (p : ℂ_[p])) (seriesToCp (Yavg τ)) =
        (p : ℂ_[p]) • (seriesToCp (Yavg τ) + (seriesToCp (C.nonlinear τ)).subst (fun i ↦ seriesToCp (Yavg i))) := by
    rw [hC_nl τ]
    exact navgSeries_functional_eq Y N Zavg hY₀ hZavg₀ hZYavg hY_mul τ
  refine ⟨C, rfl, fun τ ↦ ?_⟩
  have hY := C.hasChart.choose_spec
  have he : (fun i ↦ seriesToCp (Yavg i)) = C.chart :=
    eq_of_functionalEquation _ C.nonlinear_low (fun i ↦ seriesToCp (Yavg i)) C.chart
      (fun i ↦ by rw [seriesToCp, constantCoeff_map, hYavg₀]; rfl) hY.1
      (fun i d hd ↦ by
        change coeff d (seriesToCp (Yavg i)) = coeff d (C.hasChart.choose i)
        rw [hY.2.1 i d hd]
        change ((coeff d (Yavg i) : valRingCp p) : ℂ_[p]) = _
        rw [hYavg₁ i d hd]
        by_cases hdx : d = Finsupp.single i 1 <;> simp [coeff_X, hdx])
      hYavg_fe hY.2.2
  exact (congrFun he τ).symm

/-- If `C.chart` equals `seriesToCp ∘ Yavg` and `Zavg` is a formal left inverse of `Yavg`,
then `C.hasInverse.choose` equals `seriesToCp ∘ Zavg`. -/
theorem hasInverse_eq_of_chart_eq (C : CMCartierParameters E p hu)
    (Yavg Zavg : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (hYavg₀ : ∀ τ, constantCoeff (Yavg τ) = 0)
    (hchart : ∀ τ, C.chart τ = seriesToCp (Yavg τ))
    (hZY : ∀ τ, (Zavg τ).subst Yavg = X τ) (τ : InfinitePlace E) :
    C.hasInverse.choose τ = seriesToCp (Zavg τ) := by
  apply C.subst_chart_injective
  dsimp only
  rw [C.hasInverse.choose_spec.2 τ, funext hchart, seriesToCp,
    ← map_subst (hasSubst_of_constantCoeff_zero hYavg₀), hZY τ, map_X]

end CMCartierParameters

end ERH
