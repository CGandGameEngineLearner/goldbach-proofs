import New.Derivatives.Sharpness.PrincipalLevelAnalyticReading
import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Reduction.PhysicalCMWildLevelLine

/-! # Evaluation of the given integral line on the marked uniformisation -/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Space ThetaTori Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.GeometricSuppliers

section Evaluation

variable {R Z I : Type} [CommRing R] [ValuativeArc R] [FinComplexSpace Z]
    {A : Over (Spec (CommRingCat.of R))} [IsAbelianScheme A]
    (U : Uniformisation A Z) {L : LineBundle A.left I}
    {B : RealComplexForm Z} {χ : Z → ℂ}

/-- Evaluate in a local analytic trivialization on the given cover. The
trivialization can come from a signed basis even for a line with a base point. -/
theorem exists_framedSectionReading
    (F : AnalyticPowerFrame L (atGeneric U.expMap) 1)
    (shift : ∀ l ∈ U.lattice, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z + l) i = χ l * Complex.exp (B l z + B l l / 2) * F.value z i) :
    ∃ T : L.H0 R →ₛₗ[algebraMap R ℂ] (RealComplexForm.thetaSpace (L := U.lattice) χ B),
      Function.Injective T ∧ ∀ v z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
        (T v).val z = F.value z i * v.val i _ (atGeneric U.expMap z) := by
  classical
  let pt := atGeneric U.expMap
  choose j hj using fun z ↦ L.exists_landsIn (pt z)
  let read (v : L.H0 R) (z : Z) := F.value z (j z) * v.val (j z) (.of ℂ) (pt z)
  have val (v : L.H0 R) (z : Z) (i : I) (hi : LandsIn (pt z) (L.opens i)) :
      read v z = F.value z i * v.val i (.of ℂ) (pt z) := by
    have hf := F.changeChart z (j z) i (hj z) hi
    rw [pow_one] at hf
    dsimp only [read]
    rw [v.property.1.2 _ _ _ _ (hj z) hi, ← mul_assoc, hf]
  have mem (v : L.H0 R) : read v ∈ RealComplexForm.thetaSpace (L := U.lattice) χ B := by
    constructor
    · intro z
      let i := j z
      obtain ⟨near, ha⟩ := U.holomorphicAt z (v.property.1.1 i) (hj z)
      exact ((F.analytic z i (hj z)).mul ha).differentiableAt.congr_of_eventuallyEq
        (near.mono fun w hw ↦ val v w i hw)
    · intro l hl z
      let i := j z
      have hp : pt (z + l) = pt z := U.atGeneric_add_of_mem l hl z
      rw [val v (z + l) i (hp ▸ hj z), val v z i (hj z), shift l hl z i (hj z), hp, mul_assoc]
  let T : L.H0 R →ₛₗ[algebraMap R ℂ] (RealComplexForm.thetaSpace (L := U.lattice) χ B) :=
    { toFun v := ⟨read v, mem v⟩
      map_add' v w := Subtype.ext (funext fun z ↦ mul_add _ _ _)
      map_smul' c v := Subtype.ext (funext fun z ↦ by
        change F.value z (j z) * (c • v).val (j z) (.of ℂ) (pt z) = _
        simp [H0_smul, pt, atGeneric, ValuativeArc.genericPt_eq, read, Algebra.smul_def, mul_left_comm]) }
  refine ⟨T, ?_, val⟩
  intro v w h
  apply H0_ext
  intro i hv hw
  apply (isSeparatingFamily_atGeneric_of_surjective U.surjective).pointFn_ext hv hw
  intro z hz
  apply mul_left_cancel₀ (F.unit z i hz)
  exact (val v z i hz).symm.trans ((congrFun (congrArg Subtype.val h) z).trans (val w z i hz))

/-- On a signed analytic frame, an integral torsion lift acts by the theta shift
times a unit of the valuation ring, even when its order is divisible by the residue
characteristic. One nonzero section suffices. -/
theorem framedSectionReading_translation (F : AnalyticPowerFrame L (atGeneric U.expMap) 1)
    (T : L.H0 R →ₛₗ[algebraMap R ℂ] (RealComplexForm.thetaSpace (L := U.lattice) χ B))
    (read : ∀ v z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      (T v).val z = F.value z i * v.val i _ (atGeneric U.expMap z))
    (nonzero : ∃ v z, (T v).val z ≠ 0)
    (data : IsAppellHumbert (L := U.lattice) B χ)
    (period : ∀ l ∈ U.lattice, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z+l) i = χ l * Complex.exp (B l z + B l l / 2) * F.value z i)
    (a : Z) {n : ℕ} (hn : n ≠ 0) (ha : n • a ∈ U.lattice) (finite : IsOfFinOrder (χ (n • a)))
    {φ : Module.End R (L.H0 R)} (lift : IsTranslationLift L (U.expMap a) φ) :
    ∃ d : Rˣ, ∀ v, (T (φ v)).val = algebraMap R ℂ (d : R) • B.thetaShift a (T v).val := by
  obtain ⟨w, frame, coords⟩ := lift
  obtain ⟨c, _, coeff⟩ := translationFrame_coefficient U F data period a frame
  let b := c * Complex.exp (B a a / 2)
  have acts (v : L.H0 R) : (T (φ v)).val = b • B.thetaShift a (T v).val := by
    funext z
    obtain ⟨i, hi⟩ := L.exists_landsIn (atGeneric U.expMap z)
    obtain ⟨j, hj⟩ := L.exists_landsIn (atGeneric U.expMap (z+a))
    have hit := (U.atGeneric_add a z) ▸ hj
    rw [read _ z i hi, coords _ i j _ _ hi hit, coeff z i j hi hj, ← U.atGeneric_add]
    change _ = b * (Complex.exp (-(B a z + B a a / 2)) * (T v).val (z+a))
    rw [read _ _ j hj, neg_add, Complex.exp_add, Complex.exp_neg (B a a / 2)]
    dsimp only [b]
    field_simp [F.unit z i hi, Complex.exp_ne_zero]
  have powers (m : ℕ) (v : L.H0 R) :
      (T ((φ ^ m) v)).val = b ^ m • B.thetaShift (m • a) (T v).val := by
    induction m generalizing v with
    | zero => simp [thetaShift_zero]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, acts, ih, map_smul, data.thetaShift_thetaShift]
      simp [succ_nsmul', pow_succ', smul_smul]
  have killed : n • U.expMap a = 0 :=
    (U.expMap.map_nsmul n a).symm.trans ((U.eq_zero_iff _).mp ha)
  have iter := (show IsTranslationLift L (U.expMap a) φ from ⟨w,frame,coords⟩).pow n
  rw [killed] at iter
  obtain ⟨u, hu, eqn⟩ := iter
  obtain ⟨v, z, nz⟩ := nonzero
  obtain ⟨i, hi⟩ := L.exists_landsIn (U.expMap z).left
  have hit : LandsIn (atGeneric U.expMap z) (L.opens i) := hi.comp _
  have here : LandsIn (U.expMap z).left ((L.mul (L.pull (translation 0).left).inv).opens (i,i)) := by
    simpa using hi
  let d := (hu.2 (i,i) _ (U.expMap z).left here).unit
  have hbase := hu.1.1 (i,i) (CommRingCat.ofHom (algebraMap R ℂ)) (U.expMap z).left here
  have value : u (i,i) (.of ℂ) (atGeneric U.expMap z) = algebraMap R ℂ (d : R) := by
    simpa [d, atGeneric, ValuativeArc.genericPt_eq] using hbase
  have geom := eqn v i i (.of ℂ) (atGeneric U.expMap z) hit (by simpa using hit)
  have ev := congrFun (powers n v) z
  rw [thetaShift_of_mem (T v).property ha] at ev
  change (T ((φ ^ n) v)).val z = b^n * (χ (n • a) * (T v).val z) at ev
  have equality : algebraMap R ℂ (d : R) = b^n * χ (n • a) := by
    apply mul_right_cancel₀ nz
    rw [mul_assoc, ← ev, read _ _ i hit, read _ _ i hit, geom, value]
    simp [mul_left_comm]
  obtain ⟨m, hm, hperiod⟩ := finite.exists_pow_eq_one
  have hm' := Nat.mul_ne_zero hn hm.ne'
  have power : b ^ (n*m) = algebraMap R ℂ ((d : R)^m) := by
    rw [map_pow, equality, mul_pow (b^n) (χ (n • a)), hperiod, mul_one, pow_mul]
  have integral : IsIntegral R b :=
    ⟨Polynomial.X ^ (n*m) - Polynomial.C ((d : R)^m), Polynomial.monic_X_pow_sub_C _ hm', by simp [power]⟩
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  have hrpow : r^(n*m) = (d : R)^m := IsFractionRing.injective R ℂ (by simp [hr, power])
  have unit : IsUnit r := (isUnit_pow_iff hm').mp (hrpow ▸ d.isUnit.pow m)
  exact ⟨unit.unit, by simpa [hr] using acts⟩

end Evaluation

open New.GeneralLevelSurj in
/-- Each canonical CRT weight has a unique integral Fourier numerator whenever
the vacuum translates lie in a faithful section reading. The scalar is exactly
the order of the dual wild factor. -/
theorem existsUnique_crtWeightNumerator {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {𝔪 : Modulus E}
    {M : Type*} [AddCommGroup M] [Module (embValRing (p := p)) M]
    (generic : M →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪)
    (faithful : Function.Injective generic)
    (orbit : ∀ e : 𝔪.ResidueRing, ∃ v, (generic v).val =
      (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ e))
        (rankOneModel (E := E)).vacElem)
    {A C B : Type} [CommRing A] [CommRing C] [CommRing B]
    [Fintype A] [Fintype C] [Fintype B] [DecidableEq A] [DecidableEq C] [DecidableEq B]
    {e : 𝔪.ResidueRing ≃+* (A × C) × B} (D : CRTWeilLevelBundle (p := p) 𝔪 e)
    (w : (Multiplicative A × Multiplicative C) × Multiplicative B) :
    ∃! v, generic v = (Fintype.card (Multiplicative B) : ℂ) • D.basis w := by
  classical
  obtain ⟨x,z⟩ := w
  let R := embValRing (p := p)
  have lifted (h : Multiplicative B) : ∃ v, generic v =
      D.action (x,h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) := by
    obtain ⟨v,hv⟩ := orbit (e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd))
    exact ⟨v, Subtype.ext (hv.trans (D.action_vac (x,h)).symm)⟩
  choose v hv using lifted
  have integral (h : Multiplicative B) : (((D.η z h)⁻¹ : ℂˣ) : ℂ) ∈ R := by
    have fin := (D.η z).isOfFinOrder (isOfFinOrder_of_finite h)
    exact ((ιₚ (p := p) : ℂ →* ℂ_[p]).isOfFinOrder
      ((Units.coeHom ℂ).isOfFinOrder fin.inv)).norm_eq_one.le
  let c (h : Multiplicative B) : R := ⟨_,integral h⟩
  have value : generic (∑ h, c h • v h) =
      (Fintype.card (Multiplicative B) : ℂ) • D.basis (x,z) := by
    rw [map_sum, D.basis_eq_mean_action, smul_inv_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [map_smulₛₗ, hv]; rfl
  exact ⟨_,value,fun _ h ↦ faithful (h.trans value.symm)⟩

end New.LevelPrimeJetImage

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Variety
open New.LevelPrimeJetImage New.GeneralLevelSurj New.ThetaTori ERH.GeometricSuppliers
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K)


open New.Raynaud CartesianMonoidalCategory in
/-- Integral lifts of the norm line at every local test point of one finite flat ideal kernel. -/
def MarkedPrincipalCMStage.HasLocalIdealThetaLifts
    {F : IntermediateField ℚ ℂ} [NumberField F] (H : MarkedPrincipalCMStage P s F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (J : Ideal (𝓞 (P.E s))) (N : ℕ) : Prop :=
    let R := embValRing (p := p)
    let σ := F.val.toRingHom
    let host := H.principal.model H.parallelogram
    let A := placeModel σ host p
    let L := placeLine σ host p N
    letI : ModuleObj (𝓞 (P.E s)) H.principal.group := H.action
    letI : ModuleObj (𝓞 (P.E s)) A :=
      instModuleObjObjOverSchemePullback (A := H.principal.group) (integralBase σ p)
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧ RepresentsIdealKernel J j ∧
      ∀ (C : Type) [CommRing C] [IsLocalRing C] (r : R →+* C),
        let b := specMap r
        let A' := (Over.pullback b).obj A
        let π : A'.left ⟶ A.left := pullback.fst A.hom b
        let E := (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) b).pointEquiv (T := 𝟙_ _)
        ∀ t : (Over.map b).obj (𝟙_ _) ⟶ specOver R B,
          ∃ ψ : Module.End C ((L.pull π).H0 (X := A'.left) C), IsTranslationLift (X := A') (L.pull π) (E.symm (t ≫ j)) ψ

open New.Raynaud CartesianMonoidalCategory in
/-- The norm power has a geometric theta lift at every local test point of
the entire finite flat ideal kernel when its defining ideal contains the norm. -/
theorem MarkedPrincipalCMStage.placeLine_idealKernelLifts
    {F : IntermediateField ℚ ℂ} [NumberField F] (H : MarkedPrincipalCMStage P s F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (J : Ideal (𝓞 (P.E s))) (hJ : J ≠ ⊥)
    (N : ℕ) (ann : (N : 𝓞 (P.E s)) ∈ J) : H.HasLocalIdealThetaLifts p J N := by
  unfold MarkedPrincipalCMStage.HasLocalIdealThetaLifts
  intro R σ host A L
  let : ModuleObj (𝓞 (P.E s)) H.principal.group := H.action
  let : ModuleObj (𝓞 (P.E s)) A :=
    instModuleObjObjOverSchemePullback (A := H.principal.group) (integralBase σ p)
  obtain ⟨B,j,finite,flat,closed,rep⟩ := exists_idealKernel (A := A) J hJ (isIsogeny_globalOrderScalar A)
  refine ⟨B,j,finite,flat,closed,rep,?_⟩
  intro C _ _ r b A' π E t
  have mem := (rep (t ≫ j)).mp ⟨t,rfl⟩
  have scalar := (Submodule.mem_torsionBySet_iff _ _).mp mem ⟨(N : 𝓞 (P.E s)),ann⟩
  have killed : N • (t ≫ j) = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using scalar
  have zero : N • E.symm (t ≫ j) = 0 := by rw [← map_nsmul, killed, map_zero]
  let π₀ := pullback.fst host.group.hom (integralBase σ p)
  let M : LineBundle A.left _ := host.line.pull π₀
  have par := parallelogram_baseChange b M (parallelogram_baseChange (integralBase σ p) host.line H.parallelogram)
  have power : L.picClass = N • M.picClass := by
    change (placeLine σ host p N).picClass = N • (host.line.pull π₀).picClass
    rw [placeLine, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, Pic.pull_picClass]
  have cls : (L.pull π).picClass = N • (M.pull π).picClass := by
    rw [← Pic.pull_picClass, power, map_nsmul, Pic.pull_picClass]
  apply exists_isTranslationLift_iff.mpr
  rw [cls, par.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, zero, AddMonObj.comp_zero]
  simp [Pic.pairing]

/-- On the actual place model the integral CM pullback has a faithful reading
in the full complex indicator span. Its chart frame is the signed basis divided by the integral
transition taking the source generator to its given pullback. -/
theorem IntegralCMStage.exists_levelSectionReading_atDisplacements {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let D := G.principal
    let σ := K.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ host p
    let U := placeModelUniformisation σ host p G.uniformisation
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left
    ∀ {I : Type} (L : LineBundle A.left I) (pull : D.line.H0 (𝓞 K) → L.H0 R),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∃ generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪,
        Function.Injective generic ∧
        generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        (∀ e : 𝔪.ResidueRing, let t := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ e)
          let y := U.expMap (realImage ((β : P.E s)⁻¹ • (-t)))
          ∃ (ψ : Module.End R (L.H0 R)) (u : Rˣ),
            IsTranslationLift L y ψ ∧
            ValuativeArc.genericPt (O := R) ≫ y.left ≫ g =
              (markedExpMap (M := host) G.uniformisation (realImage (fun _ : Unit ↦ -t ((),())))).left ∧ (generic ((u : R) • ψ (pull (D.basis ())))).val =
            (rankOneModel (E := P.E s)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ e))
              (rankOneModel (E := P.E s)).vacElem) ∧
        ∃ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
          (∀ v z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
            levelEntire 𝔪 β G.signedScalar.val (generic v) z =
              F.value z i * v.val i _ (atGeneric U.expMap z)) ∧
          ∃ u : I × D.chart → PointFn A.left, IsPullbackVia L D.line g pull u ∧
            (∀ z, atGeneric U.expMap z ≫ g = G.chart.point
              (fun j ↦ cmActionFock (P.E s) (Unit × Unit) β z (j.1, ((), ())))) ∧
            ∀ z i j, LandsIn (atGeneric U.expMap z) (L.opens i) →
              LandsIn (atGeneric U.expMap z ≫ g) (D.line.opens j) →
              F.value z i * u (i,j) (.of ℂ) (atGeneric U.expMap z) =
                G.chart.basis (fun y ↦ cmActionFock (P.E s) (Unit × Unit) β z (y.1, ((), ()))) j := by
  intro D_mod σ host R A unif
  let : ModuleObj (𝓞 (P.E s)) D_mod.group := G.action
  intro π_sec I L pull lift
  obtain ⟨cmp, hcmp, pullval⟩ := lift
  let chart := G.chart
  let Q := cmActionFock (P.E s) (Unit × Unit) β
  let Q₁ (z : P.Φ s × (Unit × Unit) → ℂ) : P.Φ s × Unit → ℂ := fun x ↦ Q z (x.1, ((), ()))
  have hgen (z : P.Φ s × (Unit × Unit) → ℂ) : atGeneric unif.expMap z ≫ π_sec = chart.point (Q₁ z) := by
    have h := placeModelUniformisation_atGeneric_comp_fst σ host p G.uniformisation z
    have hc := G.cm_marked β (fun x : P.Φ s × Unit ↦ z (x.1, ((), ())))
    let π : A.left ⟶ D_mod.group.left := pullback.fst D_mod.group.hom (integralBase σ p)
    change atGeneric unif.expMap z ≫ (π ≫ (β • 𝟙 D_mod.group).left) = _
    calc
      _ = (atGeneric unif.expMap z ≫ π) ≫ (β • 𝟙 D_mod.group).left := (Category.assoc ..).symm
      _ = (markedExpMap (M := host) G.uniformisation _).left ≫ (β • 𝟙 D_mod.group).left :=
        congrArg (· ≫ (β • 𝟙 D_mod.group).left) h
      _ = _ := by
        let x : Over.mk (complexBase σ) ⟶ D_mod.group :=
          markedExpMap (M := host) G.uniformisation (fun j : P.Φ s × Unit ↦ z (j.1, ((), ())))
        have hx : x ≫ (β • 𝟙 D_mod.group) = β • x := by rw [ModuleObj.comp_smul, Category.comp_id]
        exact (congrArg CommaMorphism.left hx).trans (congrArg CommaMorphism.left hc).symm
  let B : RealComplexForm (P.Φ s × (Unit × Unit) → ℂ) :=
    pullForm Q (fockForm (P.Φ s × (Unit × Unit)))
  let χ : (P.Φ s × (Unit × Unit) → ℂ) → ℂ :=
    canonicalMultiplier (fockForm (P.Φ s × (Unit × Unit)))
      (cmActionFock (P.E s) (Unit × Unit) (traceOneStarInt (P.E s))) ^ N
  have hlat : unif.lattice = realLattice (P.E s) (Unit × Unit) :=
    placeModelUniformisation_lattice σ host p G.uniformisation G.lattice
  have hnE : (β : P.E s) * star (β : P.E s) = (N : P.E s) := by exact_mod_cast hN
  have hχ_gamma (γ : Unit × Unit → P.E s) :
      χ (realImage γ) = (stdLattice.semichar (finiteImage ((β : P.E s) • γ)))⁻¹ := by
    simp only [χ, Pi.pow_apply, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) (Unit × Unit)),
      inv_pow, semichar_finiteImage_smul_eq_pow hnE γ]
  have hQ : ∀ z : P.Φ s × (Unit × Unit) → ℂ, Q z = cmDiag (β : P.E s) z := fun _ ↦ rfl
  have hB_eq : B = N • fockForm (P.Φ s × (Unit × Unit)) := by
    ext u v
    change fockForm _ (Q u) (Q v) = _
    rw [hQ, hQ, fockForm_cmDiag_eq_mul hnE]
    simp [nsmul_eq_mul]
  choose J_pt hJ_pt using fun z : (P.Φ s × (Unit × Unit)) → ℂ ↦
    D_mod.line.exists_landsIn (chart.point (Q₁ z))
  have hland (z : (P.Φ s × (Unit × Unit)) → ℂ) (i : I) (j : D_mod.chart)
      (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (Q₁ z)) (D_mod.line.opens j)) :
      LandsIn (New.atGeneric unif.expMap z) ((L.mul (D_mod.line.pull π_sec).inv).opens (i, j)) :=
    landsIn_inf.2 ⟨hi, landsIn_preimage.2 ((hgen z).symm ▸ hj)⟩
  have tr (z j j') : (D_mod.line.pull π_sec).transition j j' (.of ℂ) (atGeneric unif.expMap z) =
      D_mod.line.transition j j' (.of ℂ) (chart.point (Q₁ z)) :=
    congrArg (D_mod.line.transition j j' (.of ℂ)) (hgen z)
  let val (z : (P.Φ s × (Unit × Unit)) → ℂ) (i : I) : ℂ :=
    chart.basis (Q₁ z) (J_pt z) /
      cmp (i, J_pt z) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z)
  have hcmp_ne (z i j) (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (Q₁ z)) (D_mod.line.opens j)) :
      cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) ≠ 0 :=
    (hcmp.2 (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) (hland z i j hi hj)).ne_zero
  have hval_eq (z i j) (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (Q₁ z)) (D_mod.line.opens j)) :
      val z i = chart.basis (Q₁ z) j / cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) := by
    have hfr := hcmp.1.2 (i, J_pt z) (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z)
      (hland z i (J_pt z) hi (hJ_pt z)) (hland z i j hi hj)
    have htr_L := L.transition_self i (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) hi
    have htr_M : chart.basis (Q₁ z) j * D_mod.line.transition j (J_pt z) (CommRingCat.of ℂ)
        (chart.point (Q₁ z)) = chart.basis (Q₁ z) (J_pt z) :=
      chart.transition (Q₁ z) j (J_pt z) hj (hJ_pt z)
    simp only [LineBundle.mul_transition, LineBundle.inv_transition, Pi.mul_apply, htr_L, one_mul] at hfr
    replace hfr := hfr.trans (congrArg (· * cmp (i,j) (.of ℂ) (atGeneric unif.expMap z))
      (tr z j (J_pt z)))
    dsimp only [val]
    rw [div_eq_div_iff (hcmp_ne z i (J_pt z) hi (hJ_pt z)) (hcmp_ne z i j hi hj), hfr, ← htr_M]
    ring
  let F_L : AnalyticPowerFrame L (New.atGeneric unif.expMap) 1 :=
    { value := val
      unit := fun z i hi ↦ div_ne_zero (chart.nonzero (Q₁ z) (J_pt z) (hJ_pt z))
        (hcmp_ne z i (J_pt z) hi (hJ_pt z))
      analytic := fun z i hi ↦ by
        let j := J_pt z
        have hij := hland z i j hi (hJ_pt z)
        obtain ⟨hnear, ha_cmp⟩ := unif.holomorphicAt z (hcmp.1.1 (i, j)) hij
        let Q₁L : ((P.Φ s × (Unit × Unit)) → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
          ContinuousLinearMap.pi fun x ↦
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s × (Unit × Unit) ↦ ℂ) (x.1, ((), ()))).comp
              (Q)
        have ha_b : AnalyticAt ℂ (fun w ↦ chart.basis (Q₁ w) j) z :=
          (chart.analytic (Q₁L z) j (hJ_pt z)).comp (Q₁L.analyticAt z)
        exact (ha_b.div ha_cmp (hcmp_ne z i j hi (hJ_pt z))).congr
          (hnear.mono fun w hw ↦ by
            obtain ⟨hiw, hjw⟩ := landsIn_inf.1 hw
            exact (hval_eq w i j hiw ((hgen w) ▸ landsIn_preimage.1 hjw)).symm)
      changeChart := fun z i i' hi hi' ↦ by
        simp only [pow_one]
        let j := J_pt z
        have hfr := hcmp.1.2 (i, j) (i', j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z)
          (hland z i j hi (hJ_pt z)) (hland z i' j hi' (hJ_pt z))
        have htr_M := D_mod.line.transition_self j (CommRingCat.of ℂ) (chart.point (Q₁ z)) (hJ_pt z)
        simp only [LineBundle.mul_transition, LineBundle.inv_transition, Pi.mul_apply] at hfr
        have ht : (D_mod.line.pull π_sec).transition j j (.of ℂ) (atGeneric unif.expMap z) = 1 :=
          (tr z j j).trans htr_M
        have hr := congrArg (fun c : ℂ ↦ L.transition i i' (.of ℂ) (atGeneric unif.expMap z) * c *
          cmp (i',j) (.of ℂ) (atGeneric unif.expMap z)) ht
        replace hfr := hfr.trans (hr.trans (by rw [mul_one]))
        dsimp only [val, j] at hfr ⊢
        rw [div_mul_eq_mul_div, div_eq_div_iff (hcmp_ne z i (J_pt z) hi (hJ_pt z)) (hcmp_ne z i' (J_pt z) hi' (hJ_pt z)),
          hfr]
        ring }
  have hper (l) (hl : l ∈ unif.lattice) (z) :
      New.atGeneric unif.expMap (z + l) = New.atGeneric unif.expMap z := by
    rw [New.atGeneric, New.atGeneric, unif.expMap.map_add, (unif.eq_zero_iff l).1 hl, add_zero]
  have hshift (l) (hl : l ∈ unif.lattice) (z) (i)
      (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i)) :
      F_L.value (z + l) i = χ l * Complex.exp (B l z + B l l / 2) * F_L.value z i := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 (hlat ▸ hl)
    let j := J_pt z
    let γ₁ : Unit → (P.E s) := fun _ ↦ (((β : 𝓞 (P.E s)) : (P.E s)) • γ) ((), ())
    have hγ₁_mem : γ₁ ∈ idealLattice (P.E s) Unit := fun _ ↦
      (smul_mem_idealLattice (coe_mem_Ô β) hγ) ((), ())
    have hQ₁_shift : Q₁ (z + realImage γ) = Q₁ z + realImage γ₁ := by
      ext ⟨τ, u⟩; cases u
      change Q (z + realImage γ) (τ, ((), ())) =
        Q z (τ, ((), ())) + realImage γ₁ (τ, ())
      rw [map_add, show Q (realImage γ) = realImage ((β : P.E s) • γ) from cmActionFock_realImage ..]
      rfl
    have hpt_M : chart.point (Q₁ (z + realImage γ)) = chart.point (Q₁ z) := by
      rw [hQ₁_shift, SignedCharts.point, SignedCharts.point, chart.expMap.map_add,
        chart.period γ₁ hγ₁_mem, add_zero]
    change val (z + realImage γ) i = _ * val z i
    rw [hval_eq (z + realImage γ) i j ((hper _ hl z).symm ▸ hi) (hpt_M.symm ▸ hJ_pt z),
      hval_eq z i j hi (hJ_pt z), hper _ hl z, hQ₁_shift,
      chart.automorphy γ₁ hγ₁_mem (Q₁ z) j (hJ_pt z), mul_div_assoc]
    refine congrArg (· * (chart.basis (Q₁ z) j /
      cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z))) ?_
    rw [ahMultiplier, hχ_gamma γ]
    have hsemi : stdLattice.semichar (finiteImage γ₁) =
        stdLattice.semichar (finiteImage (((β : 𝓞 (P.E s)) : (P.E s)) • γ)) := rfl
    have hfock1 : fockForm (P.Φ s × Unit) (realImage γ₁) (Q₁ z) = B (realImage γ) z := by
      change ∑ x : P.Φ s × Unit, star (realImage γ₁ x) * Q₁ z x =
        ∑ x : P.Φ s × (Unit × Unit), star (Q (realImage γ) x) * Q z x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single () (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ((), ()) (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Q₁, hQ, cmDiag_realImage]; rfl
    have hfock2 : fockForm (P.Φ s × Unit) (realImage γ₁) (realImage γ₁) =
        B (realImage γ) (realImage γ) := by
      change ∑ x : P.Φ s × Unit, star (realImage γ₁ x) * realImage γ₁ x =
        ∑ x : P.Φ s × (Unit × Unit),
          star (Q (realImage γ) x) * Q (realImage γ) x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single () (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ((), ()) (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [hQ, cmDiag_realImage]; rfl
    rw [hsemi, hfock1, hfock2]
  obtain ⟨T, hT, read⟩ := New.LevelPrimeJetImage.exists_framedSectionReading unif F_L hshift
  have hβ : β ≠ 0 := fun h ↦ hn (Nat.cast_eq_zero.mp (by simpa [h] using hN.symm : (N : 𝓞 (P.E s)) = 0))
  let a := G.signedScalar.val
  have ha := G.signedScalar.property.1
  let eval := levelEntire 𝔪 β a
  have inj := levelEntire_injective 𝔪 hβ ha
  have eqr : eval.range = RealComplexForm.thetaSpace (L := unif.lattice) χ B := by
    rw [hlat, hB_eq]
    exact levelEntire_range 𝔪 h𝔪 hN hn ha
  let e := (LinearEquiv.ofInjective eval inj).trans (LinearEquiv.ofEq _ _ eqr)
  let generic := e.symm.toLinearMap.comp T
  have entire (v : L.H0 R) : eval (generic v) = (T v).val :=
    congrArg Subtype.val (e.apply_symm_apply (T v))
  have hv : (rankOneModel (E := P.E s)).vacElem ∈ levelIndicatorSpan 𝔪 := by
    rw [vacElem_eq_sum_levelIndicator 𝔪]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.subset_span ⟨t, rfl⟩
  have hproj : (levelProjection 𝔪 rankOneModel.vacElem).val = rankOneModel.vacElem :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left
      (levelIndicatorSpan 𝔪).exists_isCompl.choose_spec ⟨_, hv⟩)
  have vac : generic (pull (D_mod.basis ())) = levelProjection 𝔪 rankOneModel.vacElem := by
    apply inj
    rw [entire]
    funext z
    obtain ⟨i, hi⟩ := L.exists_landsIn (atGeneric unif.expMap z)
    obtain ⟨j, hj⟩ := D_mod.line.exists_landsIn (chart.point (Q₁ z))
    have ratio := hval_eq z i j hi hj
    have ev := pullval (D_mod.basis ()) i j (.of ℂ) (atGeneric unif.expMap z) hi ((hgen z).symm ▸ hj)
    rw [read _ z i hi]
    change val z i * _ = a * entireTheta (levelProjection 𝔪 rankOneModel.vacElem).val (Q z)
    rw [ratio, ev, hgen z, hproj, ← mul_assoc, div_mul_cancel₀ _ (hcmp_ne z i j hi hj)]
    trans chart.sectionFunction D_mod.section (Q₁ z)
    · exact (chart.sectionFunction_eq D_mod.isSection hj).symm
    trans a * entireTheta (stdSpace (P.E s) Unit).vacElem (Q₁ z)
    · exact (congrFun G.signedScalar.property.2 (Q₁ z)).symm
    have hz : (fun _ : Unit ↦ (0 : 𝔸f (P.E s))) = 0 := rfl
    have hpr := entireTheta_rho_finVec_vacuum_prod (rankOneModel (E := P.E s)) a 0 (Q z)
    rw [Finset.prod_eq_single ((), ()) (fun b _ hb ↦ absurd (by cases b; rfl) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hpr
    simpa [← Space.entireThetaHom_apply, hz, Fintype.card_prod, Fintype.card_unique, Q₁, a] using hpr.symm
  refine ⟨generic, e.symm.injective.comp hT, vac, ?_, F_L, fun v z i hi ↦
    (congrFun (entire v) z).trans (read v z i hi),cmp,⟨hcmp,pullval⟩,hgen,?_⟩
  swap
  · intro z i j hi hj
    have inside := (hgen z) ▸ hj
    exact (congrArg (· * cmp (i,j) (.of ℂ) (atGeneric unif.expMap z)) (hval_eq z i j hi inside)).trans
      (div_mul_cancel₀ _ (hcmp_ne z i j hi inside))

  intro label
  let W := rankOneModel (E := P.E s)
  let t := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ label)
  let γ := (β : P.E s)⁻¹ • (-t)
  let y := realImage γ
  have nzβ : (β : P.E s) ≠ 0 := by exact_mod_cast hβ
  have image : Q y = realImage (-t) := by
    change cmActionFock (P.E s) (Unit × Unit) β (realImage γ) = _
    rw [cmActionFock_realImage, show (β : P.E s) • γ = -t from smul_inv_smul₀ nzβ _]
  have cleared : N • γ ∈ idealLattice (P.E s) (Unit × Unit) := by
    have ht := tameRepresentative_cleared (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 β h𝔪 (fun _ ↦ label)
    have eq : N • γ = -((star (β : P.E s)) • t) := by
      ext x
      change N • ((β : P.E s)⁻¹ * -t x) = -(star (β : P.E s) * t x)
      rw [nsmul_eq_mul, ← hnE]
      field_simp
    rw [eq]
    exact (idealLattice (P.E s) (Unit × Unit)).neg_mem ht
  have tors : N • y ∈ unif.lattice := by
    rw [hlat]
    exact mem_realLattice.mpr ⟨N • γ, cleared, realImageHom.map_nsmul N γ⟩
  have killed : N • unif.expMap y = 0 := (unif.expMap.map_nsmul N y).symm.trans ((unif.eq_zero_iff _).mp tors)
  let π := pullback.fst host.group.hom (integralBase σ p)
  obtain ⟨_,_,_,_,_, pullN, liftN, _⟩ := G.integralLevelIsogeny β hβ hN p
  have cls : L.picClass = (placeLine σ host p N).picClass :=
    (IsSectionLift.picClass_eq ⟨cmp,hcmp,pullval⟩).trans liftN.picClass_eq.symm
  have powcls : L.picClass = N • (host.line.pull π).picClass := by
    rw [cls, placeLine, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, Pic.pull_picClass]
  have par := parallelogram_baseChange (integralBase σ p) host.line G.parallelogram
  obtain ⟨ψ,hψ⟩ := (exists_isTranslationLift_iff (L := L) (z := unif.expMap y)).mpr (by
    rw [powcls, par.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, killed]
    change (host.line.pull π).picClass.pairing (CartesianMonoidalCategory.toUnit A ≫ (0 : 𝟙_ _ ⟶ A)) (𝟙 A) = 0
    rw [AddMonObj.comp_zero, Pic.pairing, zero_add]
    abel)
  have ah : IsAppellHumbert (L := unif.lattice) B χ := by
    rw [hlat, hB_eq]
    exact (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) (Unit × Unit))).nsmul N
  have finite : IsOfFinOrder (χ (N • y)) := by
    change IsOfFinOrder ((canonicalMultiplier _ _ (N • y)) ^ N)
    exact (isOfFinOrder_canonicalMultiplier_of_mem_realLattice (cmActionFock_traceOneStarInt (P.E s) (Unit × Unit)) (hlat ▸ tors)).pow
  let v := pull (D_mod.basis ())
  have base : (T v).val = eval (levelProjection 𝔪 W.vacElem) := (entire v).symm.trans (congrArg eval vac)
  have nz : ∃ w z, (T w).val z ≠ 0 := by
    refine ⟨v,Function.ne_iff.mp ?_⟩
    rw [base]
    apply fun h ↦ W.entireTheta_vacElem_ne_zero ?_
    have eq := inj ((show eval (levelProjection 𝔪 W.vacElem) = eval 0 by rw [map_zero]; exact h))
    have hz := congrArg Subtype.val eq
    rw [hproj] at hz
    change W.vacElem = 0 at hz
    exact (congrArg W.entireThetaHom hz).trans (map_zero _)
  obtain ⟨u, hu⟩ := framedSectionReading_translation unif F_L T read nz ah hshift y hn tors finite hψ
  let q := tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ label)
  let w := (↑u⁻¹ : R) • ψ v
  refine ⟨ψ,u⁻¹,hψ,?_,?_⟩
  · change atGeneric unif.expMap y ≫ π_sec = _
    rw [hgen]
    change (markedExpMap (M := host) G.uniformisation (fun j ↦ Q y (j.1,((),())))).left = _
    rw [image]
    rfl
  have translated : (T w).val = B.thetaShift y (T v).val := by
    change (T ((↑u⁻¹ : R) • ψ v)).val = _
    rw [map_smulₛₗ]
    change algebraMap R ℂ (↑u⁻¹ : R) • (T (ψ v)).val = _
    rw [hu, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
  have mem : W.finHeisenbergOp q W.vacElem ∈ levelIndicatorSpan 𝔪 := by
    change (rankOneModel (E := P.E s)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ label)) _ ∈ _
    rw [tameVacuumTranslate_eq_modDatum, modDatum_eq_sum]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)
  let target : levelIndicatorSpan 𝔪 := ⟨_,mem⟩
  suffices generic w = target from congrArg Subtype.val this
  apply inj
  rw [entire, translated, base]
  funext z
  change B.thetaShift y (levelEntire 𝔪 β a (levelProjection 𝔪 W.vacElem)) z =
    a * entireTheta (W.finHeisenbergOp q W.vacElem) (Q z)
  rw [tameVacuumTranslate_eq_rho (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ label),
    Space.entireTheta_rho]
  change B.thetaShift y (fun z ↦ a * entireTheta (levelProjection 𝔪 W.vacElem).val (Q z)) z =
    a * (fockForm _).thetaShift (realImage (-t)) (entireTheta W.vacElem) (Q z)
  have proj : (levelProjection 𝔪 W.vacElem).val = W.vacElem := hproj
  simp only [thetaShift_apply_apply, B, pullForm_apply_apply, map_add, image, proj]
  exact mul_left_comm _ _ _

/-- On the actual place model the integral CM pullback has a faithful reading
in the full complex indicator span. Its chart frame is the signed basis divided by the integral
transition taking the source generator to its given pullback. -/
theorem IntegralCMStage.exists_levelSectionReading_withFrame {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let D := G.principal
    let σ := K.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ host p
    let U := placeModelUniformisation σ host p G.uniformisation
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left
    ∀ {I : Type} (L : LineBundle A.left I) (pull : D.line.H0 (𝓞 K) → L.H0 R),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∃ generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪,
        Function.Injective generic ∧
        generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        (∀ e : 𝔪.ResidueRing, ∃ (f : A ≅ A) (ψ : Module.End R (L.H0 R)) (u : Rˣ),
          IsSectionLift L L f.hom.left ψ ∧ (generic ((u : R) • ψ (pull (D.basis ())))).val =
            (rankOneModel (E := P.E s)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ e))
              (rankOneModel (E := P.E s)).vacElem) ∧
        ∃ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
          (∀ v z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
            levelEntire 𝔪 β G.signedScalar.val (generic v) z =
              F.value z i * v.val i _ (atGeneric U.expMap z)) ∧
          ∃ u : I × D.chart → PointFn A.left, IsPullbackVia L D.line g pull u ∧
            (∀ z, atGeneric U.expMap z ≫ g = G.chart.point
              (fun j ↦ cmActionFock (P.E s) (Unit × Unit) β z (j.1, ((), ())))) ∧
            ∀ z i j, LandsIn (atGeneric U.expMap z) (L.opens i) →
              LandsIn (atGeneric U.expMap z ≫ g) (D.line.opens j) →
              F.value z i * u (i,j) (.of ℂ) (atGeneric U.expMap z) =
                G.chart.basis (fun y ↦ cmActionFock (P.E s) (Unit × Unit) β z (y.1, ((), ()))) j := by
  intro D σ host R A U
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro g I L pull lift
  obtain ⟨generic,inj,vac,rows,frame⟩ := G.exists_levelSectionReading_atDisplacements (p := p) 𝔪 h𝔪 hN hn L pull lift
  refine ⟨generic,inj,vac,fun e ↦ ?_,frame⟩
  obtain ⟨ψ,u,hψ,_,read⟩ := rows e
  exact ⟨asIso (translation _),ψ,u,hψ,read⟩

/-- On the actual place model the integral CM pullback has a faithful reading
in the full complex indicator span. It sends the supplied pullback of the
signed generator exactly to the projected vacuum. -/
theorem IntegralCMStage.exists_levelSectionReading {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let D := G.principal
    let σ := K.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ host p
    let U := placeModelUniformisation σ host p G.uniformisation
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left
    ∀ {I : Type} (L : LineBundle A.left I) (pull : D.line.H0 (𝓞 K) → L.H0 R),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∃ generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪,
        Function.Injective generic ∧
        generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        ∃ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
          ∀ v z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
            levelEntire 𝔪 β G.signedScalar.val (generic v) z =
              F.value z i * v.val i _ (atGeneric U.expMap z) := by
  intro D σ host R A U
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro g I L pull lift
  obtain ⟨generic,inj,vac,_,F,read,_⟩ := G.exists_levelSectionReading_withFrame (p := p) 𝔪 h𝔪 hN hn L pull lift
  exact ⟨generic,inj,vac,F,read⟩

/-- At any residue characteristic, the same pullback map on the selected global
model supplies both the primitive residual generator and its exact original-indicator reading. -/
theorem physicalIntegralModel_levelSectionReading (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)}
    (h𝔪 : 𝔪.ideal = Ideal.span {β}) {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let σ := M.F.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ host p
    let U := placeModelUniformisation σ host p G.uniformisation
    let L : LineBundle A.left _ := placeLine σ host p N
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left
    ∃ (pull : D.line.H0 (𝓞 M.F) → L.H0 R)
      (generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧
      Function.Injective generic ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      pullSections (X := A) (X' := specialFibre σ host p) (L := L) (IsLocalRing.residue R) (fibreToPlace_isPullback σ host p).w rfl (pull (D.basis ())) ≠ 0 ∧
      ∃ F : AnalyticPowerFrame L (atGeneric U.expMap) 1, ∀ v z i,
        LandsIn (atGeneric U.expMap z) (L.opens i) →
          levelEntire 𝔪 β G.signedScalar.val (generic v) z = F.value z i * v.val i _ (atGeneric U.expMap z) := by
  intro M G D σ host R A U L
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro g
  have hβ : β ≠ 0 := fun h ↦ hn (Nat.cast_eq_zero.mp (by simpa [h] using hN.symm : (N : 𝓞 (P.E s)) = 0))
  obtain ⟨_, _, _, _, _, pull, lift, survives⟩ := G.integralLevelIsogeny β hβ hN p
  obtain ⟨generic, inj, vac, frame⟩ := G.exists_levelSectionReading 𝔪 h𝔪 hN hn L pull lift
  exact ⟨pull, generic, lift, inj, vac, survives, frame⟩

end ERH.VacuumDescent.CubicalFibreModel
