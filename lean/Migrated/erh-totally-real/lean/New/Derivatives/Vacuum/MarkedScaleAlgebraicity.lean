import New.Derivatives.Vacuum.ConjugateJetReduction

/-! # Algebraic detection of each marked scale by translated theta jets -/

noncomputable section
open NumberField New New.Space Complex
open scoped Classical ComplexConjugate
namespace ERH.VacuumDescent

set_option maxHeartbeats 140000 in
private theorem not_complex_differentiable_conj : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) 0 := by
  intro diff
  have eqn := (diff.hasFDerivAt.restrictScalars ℝ).unique (conjCLE.toContinuousLinearMap.hasFDerivAt (x := 0))
  have one := congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f 1) eqn
  have ii := congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f I) eqn
  change fderiv ℂ conj 0 1 = conj 1 at one
  change fderiv ℂ conj 0 I = conj I at ii
  have lin := (fderiv ℂ conj 0).map_smul I (1 : ℂ)
  simp only [smul_eq_mul,mul_one,one,map_one] at lin
  rw [lin,conj_I] at ii
  exact I_ne_zero (by linear_combination (norm := ring_nf) ii / 2)

private theorem dense_realImage {E : Type} [Field E] [CMType E] [WeilData E] :
    DenseRange (realImage (E := E) (n := Unit)) := by
  let read (x : InfinitePlace E → ℂ) (j : InfinitePlace E × Unit) :=
    x j.1 / (WeilData.scaleIdele E : 𝔸 E).1 j.1
  have cover : Function.Surjective read := by
    intro z
    refine ⟨fun j ↦ z (j,()) * (WeilData.scaleIdele E : 𝔸 E).1 j,?_⟩
    funext p; obtain ⟨j,⟨⟩⟩ := p
    simp [read, scaleIdele_fst_ne_zero]
  apply (cover.denseRange.comp (denseRange_Φ (E := E)) (by unfold read; fun_prop)).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨fun _ ↦ x, funext fun p ↦ by rw [realImage_apply]; rfl⟩

set_option maxHeartbeats 180000 in
/-- The rational translates of a nonzero holomorphic Fock function separate
every tangent direction projectively at the origin. The chosen translate
is nonvanishing there and its logarithmic derivative avoids any prescribed value. -/
theorem exists_ratShift_logDeriv_ne {E : Type} [Field E] [CMType E] [WeilData E]
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} (diff : Differentiable ℂ F) (ne : F ≠ 0)
    {v : InfinitePlace E × Unit → ℂ} (hv : v ≠ 0) (c : ℂ) :
    ∃ γ : Unit → E, ratShift γ F 0 ≠ 0 ∧
      deriv (fun t : ℂ ↦ ratShift γ F (t • v)) 0 ≠ c * ratShift γ F 0 := by
  by_contra! same
  let V := InfinitePlace E × Unit → ℂ
  let H := fockForm (InfinitePlace E × Unit)
  let D (y : V) := fderiv ℂ F y v
  have analytic (x : V) : AnalyticAt ℂ F x := analyticAt_of_eventually_differentiableAt (.of_forall diff)
  have hd : Differentiable ℂ D := fun x ↦ (analytic x).fderiv.differentiableAt.clm_apply (differentiableAt_const v)
  have vanish (y : V) : F y * (D y - (H y v + c) * F y) = 0 := by
    have contH : Continuous (fun z : V ↦ H z v + c) := (H.continuous.clm_apply continuous_const).add continuous_const
    refine (dense_realImage (E := E)).eq (f := fun z : V ↦ F z * (D z - (H z v + c) * F z)) (g := fun _ ↦ (0 : ℂ))
      (fun γ ↦ ?_) (diff.continuous.mul (hd.continuous.sub (contH.mul diff.continuous))) continuous_const y
    let b := realImage γ
    by_cases nz : F b = 0
    · change F b * _ = 0; rw [nz,zero_mul]
    let e := exp (-(H b b / 2))
    have val : ratShift γ F 0 = e * F b := by
      change exp (-(H b 0 + H b b / 2)) * F (0 + b) = _
      simp [e]
    have along : HasDerivAt (fun t : ℂ ↦ t • v + b) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const b
    have out : HasFDerivAt F (fderiv ℂ F b) ((0 : ℂ) • v + b) := by simpa using (diff b).hasFDerivAt
    have dF := out.comp_hasDerivAt 0 along
    have factor : HasDerivAt (fun t : ℂ ↦ exp (-(t * H b v + H b b / 2))) (e * (-H b v)) 0 := by
      simpa [e] using (((hasDerivAt_id (0 : ℂ)).mul_const (H b v)).add_const (H b b / 2)).neg.cexp
    have dshift := factor.mul dF
    have h := same γ (val ▸ mul_ne_zero (exp_ne_zero _) nz)
    have fmla : deriv (fun t : ℂ ↦ ratShift γ F (t • v)) 0 = e * (D b - H b v * F b) := by
      change deriv (fun t : ℂ ↦ exp (-(H b (t • v) + H b b / 2)) * F (t • v + b)) 0 = _
      simp_rw [map_smul, smul_eq_mul]
      exact dshift.deriv.trans (by simp [D,e]; ring)
    rw [fmla,val] at h
    have eq := mul_left_cancel₀ (show e ≠ 0 from exp_ne_zero _)
      (show e * (D b - H b v * F b) = e * (c * F b) by linear_combination h)
    change F b * (D b - (H b v + c) * F b) = 0
    linear_combination F b * eq
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change F x ≠ 0 at hx
  change v i ≠ 0 at hi
  let b (t : ℂ) : V := t • Pi.single i 1 + x
  have db : Differentiable ℂ b := by unfold b; fun_prop
  have b0 : b 0 = x := by simp [b]
  have at0 : (F ∘ b) 0 ≠ 0 := by simpa only [Function.comp_apply,b0] using hx
  have ratio : DifferentiableAt ℂ (fun t ↦ (D (b t) / F (b t) - (H x v + c)) / v i) 0 :=
    (((hd.comp db).differentiableAt.div (diff.comp db).differentiableAt at0).sub_const _).div_const _
  apply not_complex_differentiable_conj
  apply ratio.congr_of_eventuallyEq
  filter_upwards [((diff.comp db).continuous.continuousAt (x := 0)).eventually_ne at0] with t ht
  change F (b t) ≠ 0 at ht
  have eqn := sub_eq_zero.mp ((mul_eq_zero.mp (vanish (b t))).resolve_left ht)
  have form : H (b t) v = conj t * v i + H x v := by
    simp [H,b,fockForm_apply,dotProduct,Pi.single_apply,apply_ite,ite_mul]
  rw [eqn,mul_div_cancel_right₀ _ ht,form]
  field_simp
  ring

/-- Two directions with the same projective first jets on every rational
translate of a nonzero holomorphic section coincide. A constant change of
logarithmic derivative accounts for a change of local frame. -/
theorem eq_of_translated_logDeriv_offset {E : Type} [Field E] [CMType E] [WeilData E]
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} (diff : Differentiable ℂ F) (ne : F ≠ 0)
    {v w : InfinitePlace E × Unit → ℂ} {d : ℂ}
    (offset : ∀ γ : Unit → E, ratShift γ F 0 ≠ 0 →
      let f := ratShift γ F
      deriv (fun t : ℂ ↦ f (t • v)) 0 / f 0 - deriv (fun t : ℂ ↦ f (t • w)) 0 / f 0 = d) :
    v = w := by
  by_contra h
  obtain ⟨γ,nz,detect⟩ := exists_ratShift_logDeriv_ne diff ne (sub_ne_zero.mpr h) d
  let f := ratShift γ F
  have hd : Differentiable ℂ f := by
    change Differentiable ℂ (fun y ↦ exp _ * F (y + realImage γ))
    fun_prop
  have along (u : InfinitePlace E × Unit → ℂ) :
      deriv (fun t : ℂ ↦ f (t • u)) 0 = fderiv ℂ f 0 u := by
    let l := ContinuousLinearMap.toSpanSingleton ℂ u
    have df : HasFDerivAt f (fderiv ℂ f 0) (l 0) := by simpa using (hd 0).hasFDerivAt
    simpa [l, Function.comp_def] using (df.comp_hasDerivAt 0 l.hasDerivAt).deriv
  have eqn := offset γ nz
  change _ / f 0 - _ / f 0 = d at eqn
  rw [along v, along w, ← sub_div, div_eq_iff (show f 0 ≠ 0 from nz)] at eqn
  exact detect ((along (v-w)).trans ((map_sub ..).trans eqn))

/-- The first jets alone determine the algebraic ratio of two scaled
coordinates of the same physical section. -/
theorem isAlgebraic_scale_ratio_of_translated_axes {E : Type} [Field E] [CMType E] [WeilData E]
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} (diff : Differentiable ℂ F) (ne : F ≠ 0)
    (s t : InfinitePlace E → ℂ)
    (hs_alg : ∀ (γ : Unit → E) (i : InfinitePlace E), IsAlgebraic ℚ (PowerSeries.coeff 1
      (taylorAtZero (fun z : ℂ ↦ ratShift γ F ((s i * z) • Pi.single (i, ()) 1)))))
    (ht_alg : ∀ (γ : Unit → E) (i : InfinitePlace E), IsAlgebraic ℚ (PowerSeries.coeff 1
      (taylorAtZero (fun z : ℂ ↦ ratShift γ F ((t i * z) • Pi.single (i, ()) 1))))) (i : InfinitePlace E) :
    IsAlgebraic ℚ (s i / t i) := by
  obtain ⟨γ,_,h⟩ := exists_ratShift_logDeriv_ne diff ne (v := Pi.single (i,()) 1) (by simp) 0
  let f (z : ℂ) := ratShift γ F (z • Pi.single (i,()) 1)
  let c := PowerSeries.coeff 1 (taylorAtZero f)
  have nc : c ≠ 0 := by simpa [c,f,coeff_taylorAtZero] using h
  have read (a : ℂ) : PowerSeries.coeff 1 (taylorAtZero (fun z ↦ f (a*z))) = a*c := by
    rw [taylorAtZero_comp_mul,PowerSeries.coeff_rescale,pow_one]
  have sa := hs_alg γ i
  have ta := ht_alg γ i
  change IsAlgebraic ℚ (PowerSeries.coeff 1 (taylorAtZero (fun z ↦ f (s i*z)))) at sa
  change IsAlgebraic ℚ (PowerSeries.coeff 1 (taylorAtZero (fun z ↦ f (t i*z)))) at ta
  rw [read] at sa ta
  rw [← mul_div_mul_right _ _ nc,div_eq_mul_inv]
  exact sa.mul ta.inv

open MvPowerSeries

/-- Restricting a series with algebraic coefficients to a rational coordinate
axis preserves algebraicity, in every order. -/
private theorem algebraic_along_axis {X : Type} [Fintype X] [DecidableEq X]
    (G : MvPowerSeries X ℂ) (alg : ∀ d, IsAlgebraic ℚ (coeff d G)) (i : X) (n : ℕ) :
    IsAlgebraic ℚ (PowerSeries.coeff n (MarkedFrame.alongLine (Pi.single i 1) G)) := by
  let L := algebraicClosure ℚ ℂ
  let F : MvPowerSeries X L := fun d ↦ ⟨coeff d G,mem_algebraicClosure_iff.mpr (alg d)⟩
  let v := (Pi.single i 1 : X → L)
  let h := L.val.toRingHom
  have mapF : F.map h = G := by ext d; rfl
  have vec (x : X) : h (v x) = (Pi.single i 1 : X → ℂ) x := by
    by_cases eq : x = i <;> simp [v,eq]
  let A := rename (fun _ : X ↦ ()) (rescale v F)
  have eqn : A.map h = MarkedFrame.alongLine (Pi.single i 1) G := by
    change (rename _ (rescale v F)).map h = rename _ (rescale _ G)
    rw [← rename_map,map_rescale,mapF]
    exact congrArg (fun b : X → ℂ ↦ rename (fun _ : X ↦ ()) (rescale b G)) (funext vec)
  rw [← eqn]
  change IsAlgebraic ℚ (h (PowerSeries.coeff n A))
  exact mem_algebraicClosure_iff.mp (PowerSeries.coeff n A).property

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}

/-- The model's finite-translate frame field gives algebraic Taylor coefficients
of its actual signed vacuum along each scaled coordinate ray, including all
powers at a translated point where the vacuum itself vanishes. -/
theorem _root_.ERH.ThetaModel.isAlgebraic_translated_axis (TM : ERH.ThetaModel P s)
    (γ : Unit → P.E s) (i : P.Φ s) (n : ℕ) : IsAlgebraic ℚ (PowerSeries.coeff n
    (taylorAtZero (fun z : ℂ ↦ ratShift γ TM.F_vac ((TM.s_upper i * z) • Pi.single (i,()) 1)))) := by
  let V := stdSpace (P.E s) Unit
  let y := finiteImage (-γ)
  let ζ := stdLattice.semichar y
  let F := TM.a • V.finHeisenbergOp y V.vacElem
  let J := V.jetSeriesPi TM.s_upper F
  have mem : F ∈ V.finitePart := V.finitePart.smul_mem TM.a (V.finHeisenbergOp_mem_finitePart y V.vacElem_mem_finitePart)
  have coeffs (d) : IsAlgebraic ℚ (coeff d J) := by
    have h := TM.frame.2.2 V y d
    simpa only [Fintype.card_unit,pow_one,J,F,map_smul] using h
  have alpha := algebraic_along_axis J coeffs (i,()) n
  have ray (z : ℂ) (p : P.Φ s × Unit) : TM.s_upper p.1 * (z * (Pi.single (i,()) 1 : P.Φ s × Unit → ℂ) p) =
      (((TM.s_upper i * z) • (Pi.single (i,()) 1 : P.Φ s × Unit → ℂ)) p) := by
    by_cases h : p = (i,()) <;> simp [h,Pi.single_eq_of_ne]
  have series : MarkedFrame.alongLine (Pi.single (i,()) 1) J =
      taylorAtZero (fun z : ℂ ↦ entireTheta F ((TM.s_upper i * z) • Pi.single (i,()) 1)) := by
    rw [MarkedFrame.alongLine_eq_subst]
    have h := Space.taylor_line_eq_subst_jetSeriesPi mem TM.s_upper (Pi.single (i,()) 1)
    exact h.symm.trans (congrArg taylorAtZero (funext fun z ↦ congrArg (entireTheta F) (funext (ray z))))
  have shift : entireTheta F = ζ • ratShift γ TM.F_vac := by
    change V.entireThetaHom (TM.a • V.finHeisenbergOp y V.vacElem) = _
    simp only [map_smul, Space.finHeisenbergOp,_root_.smul_apply]
    rw [V.entireThetaHom_apply,V.entireTheta_rho,neg_neg]
    change TM.a • (ζ • _) = ζ • ratShift γ (TM.a • entireTheta V.vacElem)
    rw [map_smul,smul_comm]
  let f (z : ℂ) := ratShift γ TM.F_vac ((TM.s_upper i * z) • Pi.single (i,()) 1)
  have scalar : PowerSeries.coeff n (taylorAtZero (fun z ↦ ζ * f z)) =
      ζ * PowerSeries.coeff n (taylorAtZero f) := by
    simp [coeff_taylorAtZero, iteratedDeriv_const_mul_field, mul_div_assoc]
  rw [series,shift] at alpha
  change IsAlgebraic ℚ (PowerSeries.coeff n (taylorAtZero (fun z ↦ ζ * f z))) at alpha
  rw [scalar] at alpha
  obtain ⟨m,hm,hζ⟩ := (stdLattice.isOfFinOrder_semichar y).exists_pow_eq_one
  have nonzero : ζ ≠ 0 := by intro hz; change ζ^m = 1 at hζ; simp [hz,hm.ne'] at hζ
  have res := (ThetaTori.isAlgebraic_of_pow_eq_one hm.ne' hζ).inv.mul alpha
  change IsAlgebraic ℚ (ζ⁻¹ * (ζ * _)) at res
  rwa [inv_mul_cancel_left₀ nonzero] at res

/-- Every axis of the model's upper profile is algebraic relative to any
nonvanishing profile with algebraic translated rays of the same physical section. -/
theorem _root_.ERH.ThetaModel.isAlgebraic_upper_div_of_translated_axes (TM : ERH.ThetaModel P s)
    (t : P.Φ s → ℂ)
    (alg : ∀ (γ : Unit → P.E s) (i : P.Φ s) n, IsAlgebraic ℚ (PowerSeries.coeff n
      (taylorAtZero (fun z : ℂ ↦ ratShift γ TM.F_vac ((t i * z) • Pi.single (i, ()) 1))))) (i : P.Φ s) :
    IsAlgebraic ℚ (TM.s_upper i / t i) := by
  have diff : Differentiable ℂ TM.F_vac := by
    unfold ThetaModel.F_vac; fun_prop (disch := simp [Space.vacElem_mem_finitePart])
  have ne : TM.F_vac ≠ 0 := smul_ne_zero TM.ha_ne (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
  exact isAlgebraic_scale_ratio_of_translated_axes diff ne TM.s_upper t (fun γ j ↦ TM.isAlgebraic_translated_axis γ j 1) (fun γ j ↦ alg γ j 1) i

end ERH.VacuumDescent
