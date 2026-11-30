import New.Derivatives.Vacuum.MarkedEtalePresentation
import New.Derivatives.Vacuum.MarkedFrameComparisons

/-! # Multiplication in the étale coordinates of the marked abelian scheme -/

noncomputable section
set_option maxHeartbeats 200000
namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry CommRingCat PointFn MvPowerSeries
open scoped MonoidalCategory

variable {X : Type} [Fintype X] {O : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]

open TrivSqZeroExt in
/-- An étale chart detects every tangent direction of the physical
uniformisation, via uniqueness of lifts over the dual numbers. -/
theorem etaleCoordinateDifferential_injective {Y : Type} (U : Uniformisation A (X → ℂ))
    {V : A.left.Opens} {z : Y → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    (ho : LandsIn (atGeneric U.expMap 0) V) :
    Function.Injective (LinearMap.pi (fun j ↦
      (fderiv ℂ (fun v : X → ℂ ↦ ofSection (z j) _ (atGeneric U.expMap v)) 0).toLinearMap)) := by
  let F := atGeneric U.expMap
  let x := F 0
  let R := TrivSqZeroExt ℂ ℂ
  let b := specMap (algebraMap ℂ R)
  let ψ := ofHom (fstHom ℂ ℂ ℂ).toRingHom
  let t := b ≫ x ≫ A.hom
  have hreduce : Spec.map ψ ≫ b = 𝟙 _ := by simp [ψ,b,← Spec.map_comp,← ofHom_comp]
  let y₀ : Over.mk t ⟶ A := Over.homMk (b ≫ x) (by simp [t])
  let l (j : Y) := ofSection (z j) (of R) y₀.left
  have hl (j : Y) : l j = inl (ofSection (z j) (of ℂ) x) := by
    change ofSection (z j) (of R) (b ≫ x) = _
    rw [isRegularOn_ofSection (z j) (ofHom (algebraMap ℂ R)) x ho]
    rfl
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨τ,hτ⟩ := (U.immersive 0).1.exists_isJet (M := ℂ) (.applyₗ v)
  have hbase (w : X → ℂ) : F w ≫ A.hom = x ≫ A.hom := by
    simp [F,x,atGeneric]
  have hOver : τ ≫ A.hom = t := by
    simpa [t,b] using hτ.comp_base_eq hbase
  let y : Over.mk t ⟶ A := Over.homMk τ hOver
  have hred : Spec.map ψ ≫ y₀.left = x := by
    change Spec.map ψ ≫ b ≫ x = x
    rw [← Category.assoc,hreduce,Category.id_comp]
  have hcenter : x ≫ A.hom = Spec.map ψ ≫ t := by
    simp only [t,← Category.assoc,hreduce,Category.id_comp]
  have hlt : ψ ∘ l = (fun s ↦ ofSection s (of ℂ) x) ∘ z := by
    funext j
    simp [hl,ψ]
  have hcoords : (fun s ↦ ofSection s (of R) y.left) ∘ z = l := by
    funext j
    have hj := congrFun hv j
    change fderiv ℂ (fun w : X → ℂ ↦ ofSection (z j) _ (F w)) 0 v = 0 at hj
    change ofSection (z j) (of R) τ = l j
    rw [hτ.ofSection_eq ho (z j),hl]
    change inl _ + inr (fderiv ℂ (fun w : X → ℂ ↦ ofSection (z j) _ (F w)) 0 v) = _
    rw [hj,inr_zero,add_zero]
  have he := (hz (ψ := ψ) (t := t) x l ho hcenter hlt).unique
    (show Spec.map ψ ≫ y.left = x ∧ _ from ⟨hτ.fst_comp,hcoords⟩)
    (show Spec.map ψ ≫ y₀.left = x ∧ _ from ⟨hred,rfl⟩)
  have he' : τ = b ≫ x := congrArg CommaMorphism.left he
  apply (U.immersive 0).2 v
  change IsJet _ _ _ (b ≫ x)
  rwa [← he']

/-- In a diagonal marked uniformisation a group endomorphism acts on the
formal Taylor point by the very same diagonal substitution. -/
theorem taylorPoint_rescale_end (U : Uniformisation A (X → ℂ)) (t c : X → ℂ)
    (f : A ⟶ A) (h : ∀ w, atGeneric U.expMap (t * w) ≫ f.left =
      atGeneric U.expMap (t * (c * w)))
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    specMap (rescale c) ≫ x = x ≫ f.left := by
  have hf := hx.comp_hom f.left
  simp_rw [h] at hf
  apply IsTaylorPoint.unique _ hf
  intro V hV
  obtain ⟨hxV, hread⟩ := hx (by simpa using hV)
  refine ⟨hxV.comp _, fun g hg v ↦ ?_⟩
  rw [hg (ofHom (rescale c)) x hxV]
  change alongLine v (rescale c (g _ x)) = _
  have line : alongLine v (rescale c (g _ x)) = alongLine (c * v) (g _ x) := by
    simp only [alongLine, RingHom.coe_comp, Function.comp_apply, rescale_rescale]
  rw [line, hread g hg]
  congr 1
  funext b
  have eq : b • (c * v) = c * (b • v) := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [eq]

/-- Dilation of the Lie variables is the multiplication morphism on the very same
Taylor point, including at the primes of bad reduction of the CM order. -/
theorem taylorPoint_nsmul (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) (n : ℕ) :
    specMap (rescale fun _ : X ↦ (n : ℂ)) ≫ x = x ≫ (n • 𝟙 A).left := by
  have mult (w : X → ℂ) :
      atGeneric U.expMap (t * w) ≫ (n • 𝟙 A).left =
      atGeneric U.expMap (t * (n • w)) := by
    have h : t * (n • w) = n • (t * w) := by
      ext i
      simp [Pi.smul_apply, nsmul_eq_mul, mul_left_comm]
    rw [h, atGeneric, atGeneric, map_nsmul, ← Over.comp_left, comp_nsmul, comp_nsmul]
    simp
  exact taylorPoint_rescale_end U t (fun _ ↦ (n : ℂ)) _ (fun w ↦ by
    simpa only [← Nat.cast_smul_eq_nsmul ℂ, Pi.smul_def, Pi.mul_def, smul_eq_mul] using mult w) hx

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Y : Type} [Fintype Y] {V : A.left.Opens} {z : Y → Γ(A.left, V)}
    {β : O →+* valRingCp p}

open Matrix in
/-- The first derivatives of the marked étale parameters form a basis
after passage to the fraction field. The chart need only be étale over
the valuation ring. Its marked derivatives may have nonunit determinant. -/
theorem chartParam_det_ne_zero [DecidableEq X] (U : Uniformisation A (X → ℂ))
    {V : A.left.Opens} {z : X → Γ(A.left,V)} (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ _ ⟶ A).left V) (β : O →+* valRingCp p)
    (t : X → ℂ) (ht : ∀ i, t i ≠ 0)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    (Matrix.of (fun j i : X ↦ constantCoeff (pderiv i (chartParam z β x j)))).det ≠ 0 := by
  classical
  have ho : LandsIn (atGeneric U.expMap 0) V := by rw [atGeneric_expMap_zero]; exact h₀.comp _
  let F (j : X) (w : X → ℂ) := ofSection (z j) (of ℂ) (atGeneric U.expMap w)
  let D := LinearMap.pi (fun j ↦ (fderiv ℂ (F j) 0).toLinearMap)
  have hD : Function.Injective D := etaleCoordinateDifferential_injective U hz ho
  have hd : (LinearMap.toMatrix' D).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 (by
      intro v w heq
      apply hD
      simpa only [LinearMap.toMatrix'_mulVec] using heq))).ne_zero
  have hid : Matrix.of (fun j i : X ↦ constantCoeff (pderiv i (chartParam z β x j))) =
      ((LinearMap.toMatrix' D) * diagonal t).map ιₚ := by
    ext j i
    rw [Matrix.of_apply,constantCoeff_pderiv_chartParam_eq_deriv (U := U) (t := t) β h₀ hx]
    simp only [Matrix.map_apply, Matrix.mul_diagonal,LinearMap.toMatrix'_apply]
    have hf : DifferentiableAt ℂ (F j) 0 := ((U.immersive 0).1 (isRegularOn_ofSection (z j)) ho).2.differentiableAt
    let v : X → ℂ := Pi.single i (t i)
    have hv : HasDerivAt (fun c : ℂ ↦ c • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have hdv := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (zero_smul ℂ v).symm
    have hsv : v = t i • Pi.single i (1 : ℂ) := by
      ext k
      by_cases hk : k = i <;> simp [v,hk]
    change ιₚ (deriv (F j ∘ fun c : ℂ ↦ c • v) 0) = _
    rw [hdv.deriv,hsv,map_smul]
    simp [D,mul_comm]
  rw [hid]
  change (ιₚ.mapMatrix ((LinearMap.toMatrix' D) * diagonal t)).det ≠ 0
  rw [← RingHom.map_det,Matrix.det_mul,Matrix.det_diagonal]
  exact (map_ne_zero ιₚ).mpr (mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ht i))

omit [PadicPlace p] in
open Matrix in
/-- Linearizing the integral endomorphism equation in a marked basis
identifies the actual characteristic determinant with the marked product. -/
theorem det_etaleEnd_eq_markedProduct [DecidableEq X]
    (T : X → MvPowerSeries X ℂ_[p]) (hT : ∀ j, constantCoeff (T j) = 0)
    (H : X → MvPowerSeries X (valRingCp p)) (c : X → ℂ_[p])
    (hcm : ∀ j, rescale c (T j) = coordinatePullback T hT (H j))
    (hJ : (Matrix.of (fun j i : X ↦ constantCoeff (pderiv i (T j)))).det ≠ 0)
    (ell : valRingCp p) :
    ((diagonal (fun _ : X ↦ ell) -
      Matrix.of (fun u j ↦ coeff (Finsupp.single j 1) (H u))).det : ℂ_[p]) =
        ∏ j : X, ((ell : ℂ_[p]) - c j) := by
  classical
  let J := Matrix.of (fun j i : X ↦ constantCoeff (pderiv i (T j)))
  let D := Matrix.of (fun u j : X ↦ coeff (Finsupp.single j 1) (H u))
  let φ := (valRingCp p).subtype
  have hpd (j : X) (F : MvPowerSeries X (valRingCp p)) :
      constantCoeff (pderiv j F) = coeff (Finsupp.single j 1) F := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv]
    simp
  have hlin : J * diagonal c = D.map φ * J := by
    ext u i
    rw [Matrix.mul_diagonal,Matrix.mul_apply]
    simp only [Matrix.map_apply]
    have h := congrArg (fun B ↦ constantCoeff (pderiv i B)) (hcm u)
    simp only [coordinatePullback,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,substAlgHom_apply] at h
    rw [pderiv_rescale,constantCoeff_smul,origin_rescale,smul_eq_mul,
      New.pderiv_subst (hasSubst_of_constantCoeff_zero hT),map_sum] at h
    simp only [map_mul,constantCoeff_subst_centered hT,seriesToCp,← New.map_pderiv,
      constantCoeff_map,hpd] at h
    simpa only [J,D,Matrix.of_apply,mul_comm (c i)] using h
  let l := (ell : ℂ_[p])
  have hcomm : diagonal (fun _ : X ↦ l) * J = J * diagonal (fun _ : X ↦ l) := by
    ext i j
    simp [mul_comm]
  have hconj : (diagonal (fun _ : X ↦ l) - D.map φ) * J = J * diagonal (fun j ↦ l - c j) := by
    rw [← Matrix.diagonal_sub,Matrix.sub_mul,Matrix.mul_sub,hcomm,hlin]
  have hd := congrArg Matrix.det hconj
  rw [det_mul,det_mul,det_diagonal,mul_comm J.det] at hd
  have hdet := mul_right_cancel₀ hJ hd
  change φ ((diagonal (fun _ : X ↦ ell) - D).det) = _
  rw [RingHom.map_det]
  convert hdet using 2
  ext j i
  by_cases he : j = i <;> simp [φ,l,he]

/-- The integral coordinate of the multiple of the universal formal point, with
its value at the zero section removed. -/
def etaleMultiple (z : Y → Γ(A.left, V)) (β : O →+* valRingCp p)
    (I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ A.left) (n : ℕ) (y : Y) :
    MvPowerSeries Y (valRingCp p) :=
  ofSection (z y) _ (I ≫ (n • 𝟙 A).left) - C (ofSection (z y) _ (integralZero (A := A) β))

omit [ValuativeArc O] [PadicPlace p] in
theorem integralZero_nsmul (n : ℕ) :
    integralZero (A := A) β ≫ (n • 𝟙 A).left = integralZero β := by
  unfold integralZero
  rw [Category.assoc, ← Over.comp_left, comp_nsmul, Category.comp_id, smul_zero]

/-- Integral coordinates of the image of the universal formal point. -/
def etaleEnd (z : Y → Γ(A.left, V)) (β : O →+* valRingCp p)
    (I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ A.left) (f : A ⟶ A) (y : Y) :
    MvPowerSeries Y (valRingCp p) :=
  ofSection (z y) _ (I ≫ f.left) - C (ofSection (z y) _ (integralZero (A := A) β))

omit [Fintype X] [ValuativeArc O] in
/-- The equation of a diagonal endomorphism in the formal parameters of
this particular compared pair of points. The same pair works for every
endomorphism covered by the marked action. -/
theorem chartParam_end (c : X → ℂ) (f : A ⟶ A)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    {I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ A.left}
    (hxV : LandsIn x V) (hin : LandsIn (I ≫ f.left) V)
    (hT : ∀ y, constantCoeff (chartParam z β x y) = 0)
    (hcmp : specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ x =
      specMap (coordinatePullback (chartParam z β x) hT) ≫ I)
    (hfx : specMap (rescale c) ≫ x = x ≫ f.left) (y : Y) :
    rescale (ιₚ ∘ c) (chartParam z β x y) =
      coordinatePullback (chartParam z β x) hT (etaleEnd z β I f y) := by
  let ρ := coordinatePullback (chartParam z β x) hT
  have hstar : specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ (specMap (rescale c) ≫ x) =
      specMap ρ ≫ (I ≫ f.left) := by
    rw [hfx, ← Category.assoc, hcmp, Category.assoc]
  have hcoordn :
      ρ (ofSection (z y) _ (I ≫ f.left)) =
      MvPowerSeries.map ιₚ (rescale c (ofSection (z y) _ x)) :=
    ((isRegularOn_ofSection (z y) (ofHom ρ) _ hin).symm.trans
      (congrArg (ofSection (z y) _) hstar.symm)).trans
      ((isRegularOn_ofSection (z y) (ofHom (MvPowerSeries.map (σ := X) ιₚ)) _ (hxV.comp _)).trans
       (congrArg (MvPowerSeries.map ιₚ)
         (isRegularOn_ofSection (z y) (ofHom (rescale c)) _ hxV)))
  change _ = ρ (_ - _)
  rw [map_sub, hcoordn, chartParam, map_sub, map_rescale, coordinatePullback_C]
  simp only [rescale_eq_subst, subst_C]

/-- Simultaneous equations for every integer multiple on one chart. The Taylor point,
the integral point, and the coordinates used to evaluate the multiplier are the same
for all integers. No estimate on the marked tangents is needed for this identity. -/
theorem exists_chartParam_multiplication (U : Uniformisation A (X → ℂ)) (t : X → ℂ)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a)) :
    ∃ (x : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left)
      (I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ A.left),
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x ∧
      I ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β) ∧
      LandsIn I V ∧
      (∀ y, ofSection (z y) _ I = C (ofSection (z y) _ (integralZero β)) + MvPowerSeries.X y) ∧
      specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I = integralZero β ∧
      ∃ hT : ∀ y, constantCoeff (chartParam z β x y) = 0,
        specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ x =
          specMap (coordinatePullback (chartParam z β x) hT) ≫ I ∧
        ∀ (n : ℕ) y, rescale (fun _ : X ↦ (n : ℂ_[p])) (chartParam z β x y) =
          coordinatePullback (chartParam z β x) hT (etaleMultiple z β I n y) := by
  obtain ⟨x, hx⟩ := exists_isTaylorPoint _ (holomorphicAt_expMap_mul U t)
  have hbase : integralZero (A := A) β ≫ A.hom = Spec.map (ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]
    exact Category.comp_id _
  obtain ⟨I, ⟨hI, hiV, hcoord, hi0⟩, -⟩ :=
    existsUnique_formalPoint (ι := Y) hV hz hbase (h₀.comp _)
  obtain ⟨hT, hcmp⟩ := exists_compare_chartParam hV hz h₀ hβ hx hI hiV hcoord hi0
  refine ⟨x, I, hx, hI, hiV, hcoord, hi0, hT, hcmp, fun n y ↦ ?_⟩
  have hx₀ : LandsIn (atGeneric U.expMap (t * 0)) V := by
    rw [mul_zero, atGeneric_expMap_zero]
    exact h₀.comp _
  have hxV : LandsIn x V := (hx hx₀).1
  have hin : LandsIn (I ≫ (n • 𝟙 A).left) V := by
    apply landsIn_of_constantCoeff
    rw [← Category.assoc, hi0, integralZero_nsmul]
    exact h₀.comp _
  have hnx := taylorPoint_nsmul U t hx n
  simpa only [Function.comp_def, map_natCast, etaleEnd, etaleMultiple] using chartParam_end (fun _ : X ↦ (n : ℂ)) (n • 𝟙 A) hxV hin hT hcmp hnx y

end New.MarkedFrame
