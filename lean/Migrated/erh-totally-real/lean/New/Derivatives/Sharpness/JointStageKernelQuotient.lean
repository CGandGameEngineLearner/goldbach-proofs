import Lib.GroupScheme.Tate.EigenbasisFacts
import New.Derivatives.Sharpness.JointStageScalarChart
import New.Derivatives.Vacuum.MarkedKernelSectionTower
import New.Derivatives.Vacuum.RaynaudFirstExitQuotient
import Lib.GroupScheme.Tate.MulSeriesJacobian
import Lib.CM.Colmez.FaltingsHeightReindex

/-! # The marked tangent and quotient on the fixed joint-stage coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix MvPowerSeries
open New New.Space New.Variety New.Raynaud
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel CharacterChartAlgebra
open Tate.FormalInverse
open scoped Classical MonoidalCategory

namespace ERH.JointStageRealization

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  {P : Parameters k} {s : ℕ} (J : JointStageRealization P s) (p : ℕ) [Fact p.Prime] [PadicPlace p]

attribute [local instance] geometricChartAlgebra

/-- Normalize the columns of the *given* complex Jacobian separately over the valuation
ring. Every order scalar acts on each normalized column through the specified embedding.
No integral inverse to the whole matrix is required. -/
theorem orderChart_markedTangents :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    let Xc := fun i ↦ (J.model.X i).map J.model.K.val.toRingHom
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (_ : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      ∃ (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) R)
        (D : (P.Φ s × Unit → ℂ) ≃ₗ[ℂ] (P.Φ s → ℂ)) (v : P.Φ s → P.Φ s → R),
        IsLieChart A (𝟙 _) (π.left ⁻¹ᵁ J.originOpen) z m ∧
        (∀ l c i, D (Pi.single (l,()) c) i = jac Xc i l * c) ∧
        ∀ l : P.Φ s, ∃ (i : P.Φ s) (c : ℂ), v l i = 1 ∧ c ≠ 0 ∧
          D (Pi.single (l,()) c) = (algebraMap R ℂ) ∘ v l ∧
          ∀ a, m a *ᵥ v l = integralCMEmbedding p (Φ l) a • v l := by
  intro G
  let := G.action
  intro R b A π z Xc Y hY
  let I := P.Φ s
  let V := valRingCp p
  let e := Fintype.equivFin I
  have et : IsEtaleChart A.hom (π.left ⁻¹ᵁ J.originOpen) z :=
    StageModelFromPrincipal.isEtaleChart_pullback b (Equiv.refl I) J.originCoords_isEtale
  have land : LandsIn (0 : specOver R R ⟶ A).left (π.left ⁻¹ᵁ J.originOpen) := by
    rw [← hY.2.1]
    exact hY.1.comp _
  have origin : LandsIn (0 : Over.mk (𝟙 (Spec (of R))) ⟶ A).left (π.left ⁻¹ᵁ J.originOpen) := by
    let u : Over.mk (𝟙 (Spec (of R))) ⟶ specOver R R := Over.homMk (𝟙 _) (by simp [specOver])
    rw [← comp_zero u]
    exact land.comp _
  obtain ⟨m₀,hm₀⟩ := (et.reindex e.symm).exists_isLieChart_on_base (O := 𝓞 (P.E s)) (𝟙 _) origin
  have h₀ : IsLieChart A (𝟙 _) (π.left ⁻¹ᵁ J.originOpen) (z ∘ e.symm) m₀ := by
    simpa using hm₀ (φ := 𝟙 _) (by simp : Spec.map (𝟙 (of R)) ≫ 𝟙 _ = 𝟙 _)
  let m (a : 𝓞 (P.E s)) := (m₀ a).submatrix e e
  have chart : IsLieChart A (𝟙 _) (π.left ⁻¹ᵁ J.originOpen) z m := by simpa [Function.comp_def] using h₀.reindex e
  let M := jac Xc
  have det : IsUnit M.det := by
    have h := J.model.hX_lin.map J.model.K.val.toRingHom
    rw [RingHom.map_det] at h
    convert h using 2
    ext i l
    simp [M,Xc,jac,coeff_map]
  let idx := (Equiv.prodUnique I Unit).symm
  let D := (LinearEquiv.funCongrLeft ℂ ℂ idx).trans
    (M.toLinearEquiv' (M.isUnit_iff_isUnit_det.mpr det).invertible)
  have column (l : I) (c : ℂ) (i : I) : D (Pi.single (l,()) c) i = M i l * c := by
    change (M *ᵥ (fun j : I ↦ Pi.single (M := fun _ : I × Unit ↦ ℂ) (l,()) c (j,()))) i = _
    have single : (fun j : I ↦ Pi.single (M := fun _ : I × Unit ↦ ℂ) (l,()) c (j,())) = Pi.single l c := by
      funext j
      by_cases eq : j = l <;> simp [eq]
    rw [single,Matrix.mulVec_single]
    rfl
  have nonzero (l : I) : (fun i ↦ M i l) ≠ 0 := by
    intro hz
    have killed : D (Pi.single (l,()) (1 : ℂ)) = 0 := by
      funext i
      rw [column,mul_one]
      exact congrFun hz i
    have eq := D.injective (killed.trans D.map_zero.symm)
    simpa using congrFun eq (l,())
  choose i v unit nz read using fun l ↦ exists_valuation_chart_column (R := R) _ (nonzero l)
  refine ⟨m,D,v,chart,column,fun l ↦
    ⟨i l,(M (i l) l)⁻¹,unit l,inv_ne_zero (nz l),?_,?_⟩⟩
  · funext j
    rw [column]
    rw [← div_eq_mul_inv]
    exact ((eq_div_iff (nz l)).mpr (read l j)).symm
  intro a
  let Xe := fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)
  let S := coordinates (formalOrderPullback hY V a)
  have law : jac S * jac Xe = jac Xe * diagonal (fun j ↦ ιₚ (Φ j (a : P.E s))) :=
    Tate.MulSeriesJacobian.jac_of_subst_eq_rescale
      (fun i ↦ (constantCoeff_map ..).trans (J.model.hX₀ i ▸ map_zero _))
      (fun i ↦ (constantCoeff_map ..).trans ((formalOrderPullback_center hY V a i) ▸ map_zero _))
      (J.orderChart_dilates_modelX p Y hY a)
  have jacMap : M.map ιₚ = jac Xe := by ext j t; simp [M,Xc,Xe,jac,coeff_map]
  rw [scalar_jac_coordinates chart hY,← jacMap] at law
  let φ := (ιₚ (p := p)).comp embValRing.subtype
  have acting : (m a).map φ = (m a).map (V.subtype.comp (algebraMap R V)) := rfl
  rw [← acting] at law
  let q := ιₚ (M (i l) l)
  have scale (j) : φ (v l j) * q = ιₚ (M j l) := (map_mul ιₚ _ _).symm.trans (congrArg ιₚ (read l j))
  funext j
  apply (ιₚ.injective.comp Subtype.val_injective : Function.Injective φ)
  apply mul_right_cancel₀ (show q ≠ 0 from (map_ne_zero ιₚ).mpr (nz l))
  have col := congrFun (congrFun law j) l
  rw [Matrix.mul_apply,Matrix.mul_diagonal] at col
  change φ (∑ t, m a j t * v l t) * q = φ (integralCMEmbedding p (Φ l) a * v l j) * q
  rw [map_sum,Finset.sum_mul,map_mul,mul_assoc,scale]
  simp only [map_mul,mul_assoc,scale]
  exact col.trans (mul_comm _ _)

/-- The tangent, uniformizer, quotient and radius tests for specified Raynaud
generators and their lifts on the given finite-flat immersion. -/
def IsMarkedFirstExitPresentation {A : Over (Spec (of (embValRing (p := p))))} [AddObj A]
    [ModuleObj (𝓞 (P.E s)) A] {U : A.left.Opens} {z : P.Φ s → Γ(A.left,U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries (P.Φ s) (embValRing (p := p))) ⟶ A}
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (σ : P.E s →+* ℂ) (ξ : P.Φ s → ℂ_[p])
    {B : CommAlgCat (embValRing (p := p))} (j : specOver (embValRing (p := p)) B ⟶ A)
    [AddObj (specOver (embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal) (specOver (embValRing (p := p)) B)]
    {r : ℕ+} (χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal) (embValRing (p := p)))
    (t : Fin r → B) (δ : Fin r → embValRing (p := p))
    (T : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal) →ₙ*
      (MvPowerSeries (P.Φ s) (valRingCp p) →ₐ[valRingCp p] MvPowerSeries (P.Φ s) (valRingCp p)))
    (H : Fin r → MvPowerSeries (P.Φ s) (valRingCp p)) : Prop :=
  let R := embValRing (p := p)
  let V := valRingCp p
  let w := placeOfEmb (ιₚ.comp σ)
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  ∃ (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) R)
    (v : P.Φ s → P.Φ s → R) (a : 𝓞 (P.E s)),
    let b := Ideal.Quotient.mk w.asIdeal a
    let π := a ^ Fintype.card Fˣ - 1
    let ζ := ιₚ (χ b : ℂ)
    let Sε := coordinates (T b)
    let Sπ := coordinates (formalOrderPullback hY V π)
    IsRaynaudPrimeKernel A w p (cmPrimeResidue p σ) B j ∧ IsFundamentalCoordinateSystem p χ t δ ∧
    Fintype.card F = p ^ (r : ℕ) ∧ (∀ u, IsLocalRing.residue R (χ u) = cmPrimeResidue p σ u) ∧
    (∀ v : FinPlace (P.E s), v ≠ w → (p : 𝓞 (P.E s)) ∈ v.asIdeal → a ∈ v.asIdeal) ∧ IsLieChart A (𝟙 _) U z m ∧
    IsTameKernelLiftFamily σ χ t j hY T H ∧ HasMarkedEigenbasis σ χ m T v r ∧
    (∀ l : P.Φ s, ∃ c : ℂ_[p], c ≠ 0 ∧ ∀ j, ιₚ (v l j : ℂ) =
      jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)) j l * c) ∧
    π ∈ w.asIdeal ∧ π ∉ w.asIdeal ^ 2 ∧ IsPrimitiveRoot ζ (p ^ (r : ℕ) - 1) ∧
    Tate.LimitEndomorphism.iter Sε (p ^ (r : ℕ)) = Sε ∧
    (∀ N m : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ i, Tate.LimitEndomorphism.CongrBelow (‖(p : ℂ_[p])‖ ^ N) m
      (Sε i) (Tate.LimitEndomorphism.iter (coordinates (formalOrderPullback hY V a)) ((p ^ (r : ℕ)) ^ n) i)) ∧
    RaynaudFirstExitQuotient p r (fun i ↦ (H i).map V.subtype) Sε Sπ ζ ∧
    (∀ l : P.Φ s, ∃ i, v l i = 1 ∧ IsMarkedKernelColumn w.asIdeal j (𝟙 _) z m
      (integralCMEmbedding p (Φ l)) (v l) (Pi.single i 1) ∧ ∀ n : Fin r,
      (∀ c, reducedCMEmbedding p (Φ l) c = reducedCMEmbedding p σ c ^ p ^ n.val) →
      IsUnit (∑ k, coeff (Finsupp.single k 1) (H n) * algebraMap R V (v l k))) ∧
    (∀ i, Tate.Evaluation.eval ξ (Sπ i) = 0) ∧
    (∀ i, Tate.Evaluation.eval ξ (Tate.LimitEndomorphism.iter Sε (p ^ (r : ℕ) - 1) i) = ξ i) ∧
    ∀ i : Fin r, ‖Tate.Evaluation.eval ξ ((H i).map V.subtype)‖ =
      (p : ℝ) ^ (-(CarryWeight.radius p r (fun n ↦
        ((Finset.univ.filter fun l : P.Φ s ↦ ∀ c : 𝓞 (P.E s), reducedCMEmbedding p (Φ l) c =
          reducedCMEmbedding p σ c ^ p ^ (n % (r : ℕ))).card : ℚ) /
            (w.asIdeal.ramificationIdx ℤ : ℚ)) i.val : ℝ))

/-- The finite flat prime kernel, its primitive tangent columns, and both quotient
tests at a specified tuple of the prescribed chart. The Frobenius indexing is given
by the residue embedding `σ`, including on the conjugate side of an exit. -/
def HasMarkedFirstExitReading {A : Over (Spec (of (embValRing (p := p))))} [AddObj A]
    [ModuleObj (𝓞 (P.E s)) A] {U : A.left.Opens} {z : P.Φ s → Γ(A.left,U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries (P.Φ s) (embValRing (p := p))) ⟶ A}
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (σ : P.E s →+* ℂ) (ξ : P.Φ s → ℂ_[p]) : Prop :=
  let R := embValRing (p := p)
  let V := valRingCp p
  let w := placeOfEmb (ιₚ.comp σ)
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
    (_ : ModuleObj F (specOver R B)) (r : ℕ+) (χ : MulChar F R) (t : Fin r → B) (δ : Fin r → R)
    (T : F →ₙ* (MvPowerSeries (P.Φ s) V →ₐ[V] MvPowerSeries (P.Φ s) V))
    (H : Fin r → MvPowerSeries (P.Φ s) V),
    J.IsMarkedFirstExitPresentation p hY σ ξ j χ t δ T H

/-- The same finite-flat immersion supplies the complete first-exit presentation
for every compatible choice of fundamental generators and ambient tame lifts. -/
theorem orderChart_primeKernelAtSection_with_lifts :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
      (τ : P.Φ s) (σ : P.E s →+* ℂ), placeOfEmb (ιₚ.comp (Φ τ)) = placeOfEmb (ιₚ.comp σ) →
      let w := placeOfEmb (ιₚ.comp σ)
      let F := 𝓞 (P.E s) ⧸ w.asIdeal
      let S := MvPowerSeries (P.Φ s) V
      ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
        (_ : ModuleObj F (specOver R B)) (r : ℕ+) (χ : MulChar F R)
        (t : Fin r → B) (δ : Fin r → R) (T : F →ₙ* (S →ₐ[V] S)) (H : Fin r → S),
        IsRaynaudPrimeKernel A w p (cmPrimeResidue p σ) B j ∧ Fintype.card F = p ^ (r : ℕ) ∧
        (∀ u, IsLocalRing.residue R (χ u) = cmPrimeResidue p σ u) ∧
        IsFundamentalCoordinateSystem p χ t δ ∧ IsTameKernelLiftFamily σ χ t j hY T H ∧
        ReadsTameKernelJets t j Y H ∧ ReadsFundamentalGeneratorChanges (σ := σ) p χ t j hY T H ∧
        ∀ x : specOver R R ⟶ A, (∀ a ∈ (placeOfEmb (ιₚ.comp σ)).asIdeal, a • x = 0) → x ≠ 0 →
          let ξ := fun i ↦ ((PointFn.ofSection (z i) _
            (specOver.map (Algebra.ofId R V) ≫ x).left -
            PointFn.ofSection (z i) _ (0 : specOver R V ⟶ A).left : V) : ℂ_[p])
          ReadsIndependentKernelLiftsAtSection (σ := σ) p χ t j hY H ξ ∧
          ∀ (t' : Fin r → B) (δ' : Fin r → R) (T' : F →ₙ* (S →ₐ[V] S)) (H' : Fin r → S),
            IsFundamentalCoordinateSystem p χ t' δ' → IsTameKernelLiftFamily σ χ t' j hY T' H' →
            ReadsTameKernelJets t' j Y H' →
            T' = T ∧ J.IsMarkedFirstExitPresentation p hY σ ξ j χ t' δ' T' H' := by
  intro G
  let := G.action
  intro R V b A π z Y hY τ σ atPrime
  obtain ⟨m,D,v,chart,column,cols⟩ := J.orderChart_markedTangents p Y hY
  obtain ⟨B,j,grp,act,r,χ,t₀,δ₀,T₀,H₀,ker,fund₀,family₀,jets₀,changes,card,lift,sections⟩ :=
    G.kernelSectionReadingsAtReference p τ σ atPrime _ _ z chart.isEtaleChart Y hY
  let := grp
  let := act
  have dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (.of_hasPullback G.principal.group.hom b) G.relativeDimension
  refine ⟨B,j,grp,act,r,χ,t₀,δ₀,T₀,H₀,ker,card,lift,fund₀,family₀,jets₀,changes,?_⟩
  intro x ann nz
  obtain ⟨y,_,_,coords,_,kill,fix,compare,baseRadii⟩ := sections x ann nz
  dsimp only
  rw [← funext coords]
  refine ⟨compare,?_⟩
  intro t δ T H fund family jets
  obtain ⟨units,_,sectionRead⟩ := compare t δ T H fund family jets
  have sameAction : T = T₀ := by
    let := valuationRingAdicComplete p
    let w := placeOfEmb (ιₚ.comp σ)
    let I := Ideal.span {(p : V)}
    ext u : 1
    apply AlgHom.ext
    intro f
    let firstJet (n : ℕ) := Ideal.Quotient.mk (CartierTorsionTower.jetIdeal I n) (T₀ u f)
    refine (CartierTorsionTower.existsUnique_series_of_mixedJets I firstJet (fun {_ _} _ ↦ rfl)).unique ?_ (fun _ ↦ rfl)
    intro m
    obtain ⟨a, ha, away, _⟩ := family.1.2 0 u
    have away' : ∀ v : FinPlace (P.E s), v ≠ w → (p : 𝓞 (P.E s)) ∈ v.asIdeal → a ∈ v.asIdeal :=
      fun v hv hp ↦ Ideal.Quotient.eq_zero_iff_mem.mp (away v hv hp)
    obtain ⟨n,hn⟩ := family.1.supported_powers_on_jet hY p w dim r.pos
      (Nat.card_eq_fintype_card.trans card) a away' m
    obtain ⟨n₀,hn₀⟩ := family₀.1.supported_powers_on_jet hY p w dim r.pos
      (Nat.card_eq_fintype_card.trans card) a away' m
    change Ideal.Quotient.mk (CartierTorsionTower.jetIdeal I m) (T u f) =
      Ideal.Quotient.mk (CartierTorsionTower.jetIdeal I m) (T₀ u f)
    rw [← ha]
    exact (hn (max n n₀) (le_max_left ..) f).trans (hn₀ (max n n₀) (le_max_right ..) f).symm
  refine ⟨sameAction,?_⟩
  subst T
  have sep := jets.separates family.2.1 ker.2.2.2.2.1 chart hY
  have tests := sep.hasUniformizerTangentTests chart hY family card lift
  obtain ⟨a,away,mem,first,root,period,proj,quot⟩ := tests.exists_firstExitQuotient chart hY family.1 card lift
  choose i c vi cnz read eig using cols
  have tame l := markedTameLinearPart chart hY T₀ family.1 card lift (Φ l) (v l) (eig l)
  have basis := hasMarkedEigenbasis card lift D v c cnz read eig tame
  have modelColumn (l : P.Φ s) : ∃ d : ℂ_[p], d ≠ 0 ∧ ∀ j, ιₚ (v l j : ℂ) =
      jac (fun k ↦ (J.model.X k).map (ιₚ.comp J.model.K.val.toRingHom)) j l * d := by
    refine ⟨ιₚ (c l), (map_ne_zero ιₚ).mpr (cnz l), fun j ↦ ?_⟩
    have eq := (congrFun (read l) j).symm.trans (column l (c l) j)
    change (v l j : ℂ) = jac (fun k ↦ (J.model.X k).map J.model.K.val.toRingHom) j l * c l at eq
    rw [eq, map_mul]
    simp only [jac, Matrix.of_apply, coeff_map, RingHom.comp_apply]
  refine ⟨m,v,a,ker,fund,card,lift,away,chart,family,basis,modelColumn,mem,first,root,period,
    supported_scalar_iter_limit hY family.1 dim card a away,quot,fun l ↦ ⟨i l,vi l,?_,family.unit_marked_gradient sep card lift (Φ l) (v l) (vi l) (eig l) (tame l)⟩,
    kill _ mem,by rw [proj]; exact fix,?_⟩
  · apply RepresentsIdealKernel.isMarkedKernelColumn ker.2.2.2.2.1 chart (integralCMEmbedding p (Φ l)) ?_ ?_ (eig l)
    · apply (MarkedCotangent.mem_dual_range_iff _ _ _).mpr
      intro a f
      change f (m a *ᵥ v l) = _
      rw [eig,map_smul]
      rfl
    · simp [single_dotProduct,vi l]
  · intro n
    have unit : ‖((algebraMap R V (units n : R) : V) : ℂ_[p])‖ = 1 :=
      New.isUnit_integer_iff_norm_eq_one.mp ((units n).isUnit.map (algebraMap R V))
    let value (F : MvPowerSeries (P.Φ s) V) := Tate.Evaluation.eval (y 1) (F.map V.subtype)
    let u : ℂ_[p] := algebraMap R V (units n : R)
    calc
      ‖value (H n)‖ = ‖u * value (H₀ n)‖ := congrArg norm (sectionRead n).1
      _ = ‖u‖ * ‖value (H₀ n)‖ := norm_mul ..
      _ = 1 * ‖value (H₀ n)‖ := congrArg (· * _) unit
      _ = _ := (one_mul _).trans (baseRadii n)

/-- At every specified nonzero section of the marked kernel, the fundamental generators
used by the quotient and tangent tests attain their exact radii on its centred tuple. -/
theorem orderChart_primeKernelAtSection :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
      (τ : P.Φ s) (σ : P.E s →+* ℂ), placeOfEmb (ιₚ.comp (Φ τ)) = placeOfEmb (ιₚ.comp σ) →
      ∀ x : specOver R R ⟶ A, (∀ a ∈ (placeOfEmb (ιₚ.comp σ)).asIdeal, a • x = 0) → x ≠ 0 →
        J.HasMarkedFirstExitReading p hY σ (fun i ↦ ((PointFn.ofSection (z i) _
          (specOver.map (Algebra.ofId R V) ≫ x).left -
          PointFn.ofSection (z i) _ (0 : specOver R V ⟶ A).left : V) : ℂ_[p])) := by
  intro G
  let := G.action
  intro R V b A π z Y hY τ σ atPrime x ann nz
  obtain ⟨B,j,grp,act,r,χ,t,δ,T,H,_,_,_,fund,family,jets,_,sections⟩ :=
    J.orderChart_primeKernelAtSection_with_lifts p Y hY τ σ atPrime
  obtain ⟨_,present⟩ := sections x ann nz
  exact ⟨B,j,grp,act,r,χ,t,δ,T,H,(present t δ T H fund family jets).2⟩

/-- Apply the integral section calculation to the specified first tuple of a period.
The reference embedding can be chosen after the pair of periods has been fixed. -/
theorem orderChart_primeKernelAtPeriod :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
      (τ : P.Φ s) (w : P.Φ s × Unit → ℂ), w ∉ realLattice (P.E s) Unit →
      (∀ a ∈ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal, cmActionFock (P.E s) Unit a w ∈ realLattice (P.E s) Unit) →
      ∀ (ξ : P.Φ s → ℂ_[p]), (∀ i, ξ i =
        ((PointFn.ofSection (z i) _ (specMap (algebraMap R V) ≫ ((G.overPlace p).choose.expMap w).left) -
          PointFn.ofSection (z i) _ (0 : specOver R V ⟶ A).left : V) : ℂ_[p])) →
      ∀ σ : P.E s →+* ℂ, placeOfEmb (ιₚ.comp (Φ τ)) = placeOfEmb (ιₚ.comp σ) →
        J.HasMarkedFirstExitReading p hY σ ξ := by
  intro G
  let := G.action
  intro R V b A π z Y hY τ w nz ann ξ coords σ atPrime
  let L := (G.overPlace p).choose
  let base : specOver R R ≅ 𝟙_ (Over (Spec (of R))) := Over.isoMk (Iso.refl _) (by simp [specOver])
  let x := base.hom ≫ L.expMap w
  have nonzero : x ≠ 0 := by
    intro hx
    change base.hom ≫ L.expMap w = 0 at hx
    have zero : L.expMap w = 0 := by
      rw [← Category.id_comp (L.expMap w), ← base.inv_hom_id, Category.assoc, hx, comp_zero]
    exact nz ((G.overPlace p).choose_spec.1 ▸ (L.eq_zero_iff w).mpr zero)
  have killed (a : 𝓞 (P.E s)) (ha : a ∈ (placeOfEmb (ιₚ.comp σ)).asIdeal) : a • x = 0 := by
    have hw := ann a (atPrime.symm ▸ ha)
    rw [← (G.overPlace p).choose_spec.1] at hw
    have eq := (L.eq_zero_iff _).mp hw
    change a • (base.hom ≫ L.expMap w) = 0
    rw [← ModuleObj.comp_smul, ← (G.overPlace p).choose_spec.2.2.1 a w, eq, comp_zero]
  rw [funext coords]
  exact J.orderChart_primeKernelAtSection p Y hY τ σ atPrime x killed nonzero

/-- A single nonzero integer clears the linear coefficients and the determinant in
both directions. It works for every reading of every prime coprime to it. -/
theorem exists_modelJacobian_clearer :
    ∃ N : ℕ, 0 < N ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p.Coprime N →
      let M := jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))
      (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = 1 := by
  let A := jac J.model.X
  let entries : Finset J.model.K := Finset.univ.image (fun ij : P.Φ s × P.Φ s ↦ A ij.1 ij.2)
  let S := insert A.det (insert A.det⁻¹ entries)
  obtain ⟨d,nz,clear⟩ := exists_integral_multiples ℤ ℚ S
  refine ⟨d.natAbs, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr nz), ?_⟩
  intro p _ _ cop M
  let φ := (ιₚ (p := p)).comp J.model.K.val.toRingHom
  have bound (x : J.model.K) (hx : x ∈ S) : ‖φ x‖ ≤ 1 := by
    have hn : ‖(d : ℂ_[p])‖ = 1 := by
      calc
        ‖(d : ℂ_[p])‖ = ‖(d.natAbs : ℂ_[p])‖ := by
          rcases Int.natAbs_eq d with pos | neg
          · exact (congrArg (fun t : ℤ ↦ ‖(t : ℂ_[p])‖) pos).trans (by rw [Int.cast_natCast])
          · exact (congrArg (fun t : ℤ ↦ ‖(t : ℂ_[p])‖) neg).trans (by rw [Int.cast_neg, norm_neg, Int.cast_natCast])
        _ = 1 := cop.norm_natCast_eq_one ℂ_[p]
    have h := norm_le_one_of_isIntegral φ (clear x hx)
    simpa only [zsmul_eq_mul, map_mul, map_intCast, norm_mul, hn, one_mul] using h
  have mat : φ.mapMatrix A = M := by
    ext i j
    simp [M,A,jac,φ,coeff_map]
  have hu : φ A.det ≠ 0 := (map_ne_zero _).mpr J.model.hX_lin.ne_zero
  rw [← mat,← RingHom.map_det]
  refine ⟨fun i j ↦ bound (A i j) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j))))), le_antisymm (bound _ (by simp [S])) ?_⟩
  have inv := bound A.det⁻¹ (by simp [S])
  rwa [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.mpr hu)] at inv

omit [PadicPlace p] in
/-- Integrality and unit determinant give a unit entry in every specified column. -/
private theorem exists_unit_column_entry {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ_[p]) (integral : ∀ i j, ‖M i j‖ ≤ 1) (det : ‖M.det‖ = 1) (l : I) :
    ∃ j, ‖M j l‖ = 1 := by
  let D : Matrix I I (valRingCp p) := fun i j ↦ ⟨M i j, integral i j⟩
  have unit : IsUnit D.det := by
    apply New.isUnit_integer_iff_norm_eq_one.mpr
    change ‖(valRingCp p).subtype D.det‖ = 1
    rw [RingHom.map_det]
    exact det
  let ρ := IsLocalRing.residue (valRingCp p)
  have nonzero : (D.map ρ).det ≠ 0 := by
    change (ρ.mapMatrix D).det ≠ 0
    rw [← RingHom.map_det]
    exact (unit.map ρ).ne_zero
  by_contra! small
  apply nonzero (Matrix.det_eq_zero_of_column_eq_zero l (fun j ↦ ?_))
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr
    (fun h ↦ small j (New.isUnit_integer_iff_norm_eq_one.mp h)))

omit [PadicPlace p] in
private theorem cancel_column_factors {I : Type} [Fintype I] [DecidableEq I]
    (A U V : Matrix I I ℂ_[p]) (d c : I → ℂ_[p]) (nz : ∀ l, c l ≠ 0)
    (scale : ∀ l j, V j l = U j l * c l) (eigen : A * V = V * diagonal d) :
    A * U = U * diagonal d := by
  ext i l
  apply mul_right_cancel₀ (nz l)
  have eq := congrFun (congrFun eigen i) l
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at eq ⊢
  rw [Finset.sum_mul]
  simpa only [scale, mul_assoc, mul_comm (d l) (c l)] using eq

omit [PadicPlace p] in
/-- A unit pivot on each integral column transfers mixed-jet convergence to
uniform convergence of all marked eigenvalues. Only the linear jet is used. -/
private theorem eigenvalues_of_iter_limit {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℂ_[p]) (integral : ∀ i l, ‖V i l‖ ≤ 1) (det : ‖V.det‖ = 1)
    {T S : I → MvPowerSeries I ℂ_[p]} {u b : I → ℂ_[p]} {q : ℕ}
    (center : ∀ i, constantCoeff (S i) = 0) (tame : jac T * V = V * diagonal u)
    (order : jac S * V = V * diagonal b)
    (limit : ∀ N m : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ i, Tate.LimitEndomorphism.CongrBelow
      (‖(p : ℂ_[p])‖ ^ N) m (T i) (Tate.LimitEndomorphism.iter S (q ^ n) i)) :
    ∀ N : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ l, ‖u l - b l ^ q ^ n‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
  intro N
  obtain ⟨n₀,near⟩ := limit N 2
  refine ⟨n₀,fun n hn l ↦ ?_⟩
  obtain ⟨i,pivot⟩ := exists_unit_column_entry p V integral det l
  let U := Tate.LimitEndomorphism.iter S (q ^ n)
  have iter : jac U * V = V * diagonal (fun l ↦ b l ^ q ^ n) := by
    rw [show jac U = jac S ^ (q ^ n) from Tate.ParamsJacobian.jac_iter center _]
    exact Tate.EigenbasisFacts.pow_mul_basis order _
  have t := congrFun (congrFun tame i) l
  have s := congrFun (congrFun iter i) l
  rw [Matrix.mul_apply,Matrix.mul_diagonal] at t s
  have eq : ∑ k, (jac T i k - jac U i k) * V k l = V i l * (u l - b l ^ q ^ n) := by
    simp only [sub_mul,Finset.sum_sub_distrib,t,s,mul_sub]
  rw [← one_mul ‖u l - b l ^ q ^ n‖, ← pivot, ← norm_mul, ← eq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg _) N)
  intro k _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (integral k l)).trans
    (near n hn i (Finsupp.single k 1) (by simp [Finsupp.degree_single]))

/-- Both first-exit quotient tests and their eigenbasis in the literal model Jacobian. -/
def HasModelJacobianQuotient
    {A : Over (Spec (of (embValRing (p := p))))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {U : A.left.Opens} {z : P.Φ s → Γ(A.left,U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries (P.Φ s) (embValRing (p := p))) ⟶ A}
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (σ : P.E s →+* ℂ) (ξ : P.Φ s → ℂ_[p]) : Prop :=
    let X := jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))
    let w := placeOfEmb (ιₚ.comp σ)
    ∃ (r : ℕ+) (H : Fin r → MvPowerSeries (P.Φ s) ℂ_[p])
      (Sε : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]) (ζ : ℂ_[p]) (lab : P.Φ s → Option (Fin r))
      (a : 𝓞 (P.E s)),
      let π := a ^ Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ - 1
      let order := fun c : 𝓞 (P.E s) ↦ coordinates (formalOrderPullback hY (valRingCp p) c)
      let Sπ := order π
      RaynaudGeneratorAction p r H Sε Sπ (order (p : 𝓞 (P.E s))) ζ ∧
      (∀ N m : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ i, Tate.LimitEndomorphism.CongrBelow (‖(p : ℂ_[p])‖ ^ N) m
        (Sε i) (Tate.LimitEndomorphism.iter (order a) ((p ^ (r : ℕ)) ^ n) i)) ∧
      (∀ N : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ l,
        ‖(lab l).elim 0 (fun j ↦ ζ ^ p ^ j.val) - ιₚ (Φ l (a : P.E s)) ^ (p ^ (r : ℕ)) ^ n‖ ≤ ‖(p : ℂ_[p])‖ ^ N) ∧
      (∀ (φ : P.E s →+* ℂ) (x : 𝓞 (P.E s)) (j : ℕ),
        reducedCMEmbedding p φ x = reducedCMEmbedding p σ a ^ p ^ j →
        ∀ N : ℕ, ∃ n₀, ∀ n ≥ n₀,
          ‖ζ ^ p ^ j - ιₚ (φ (x : P.E s)) ^ (p ^ (r : ℕ)) ^ n‖ ≤ ‖(p : ℂ_[p])‖ ^ N) ∧
      (∀ c : 𝓞 (P.E s), jac (order c) * X = X * diagonal (fun l ↦ ιₚ (Φ l (c : P.E s)))) ∧
      (∀ l, lab l ≠ none → ‖ιₚ (Φ l (π : P.E s))‖ =
        (p : ℝ) ^ (-(1 / (w.asIdeal.ramificationIdx ℤ : ℝ)))) ∧
      π ∈ w.asIdeal ∧ π ∉ w.asIdeal ^ 2 ∧
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      IsPrimitiveRoot ζ (p ^ (r : ℕ) - 1) ∧
      X * X⁻¹ = 1 ∧ X⁻¹ * X = 1 ∧
      jac Sε * X = X * diagonal (fun l ↦ (lab l).elim 0 (fun n ↦ ζ ^ p ^ n.val)) ∧
      jac Sπ * X = X * diagonal (fun l ↦ ιₚ (Φ l (π : P.E s))) ∧
      (∀ l n, lab l = some n ↔ ∀ a, reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p σ a ^ p ^ n.val) ∧
      (∀ l n, lab l = some n → ‖∑ j, coeff (Finsupp.single j 1) (H n) * X j l‖ = 1) ∧
      RaynaudFirstExitQuotient p r H Sε Sπ ζ ∧
      (∀ i, Tate.Evaluation.eval ξ (Sπ i) = 0) ∧
      (∀ i, Tate.Evaluation.eval ξ (Tate.LimitEndomorphism.iter Sε (p ^ (r : ℕ) - 1) i) = ξ i) ∧
      ∀ n : Fin r, ‖Tate.Evaluation.eval ξ (H n)‖ =
        (p : ℝ) ^ (-(CarryWeight.radius p r (fun m ↦
          ((Finset.univ.filter fun l : P.Φ s ↦ ∀ b : 𝓞 (P.E s), reducedCMEmbedding p (Φ l) b =
            reducedCMEmbedding p σ b ^ p ^ (m % (r : ℕ))).card : ℚ) /
              (w.asIdeal.ramificationIdx ℤ : ℚ)) n.val : ℝ))

/-- On the receiver's integral unit-Jacobian chart the eigenmatrix can be the literal
Jacobian of the theta coordinates. The gradient of every occupied Raynaud generator
is primitive on its actual model column. Both quotient tests and the value at the
specified point use those same generators. -/
theorem HasMarkedFirstExitReading.modelJacobianQuotient
    {A : Over (Spec (of (embValRing (p := p))))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {U : A.left.Opens} {z : P.Φ s → Γ(A.left,U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries (P.Φ s) (embValRing (p := p))) ⟶ A}
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y} {σ : P.E s →+* ℂ} {ξ : P.Φ s → ℂ_[p]}
    (h : J.HasMarkedFirstExitReading p hY σ ξ) :
    let X := jac (fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom))
    (∀ i j, ‖X i j‖ ≤ 1) → ‖X.det‖ = 1 → J.HasModelJacobianQuotient p hY σ ξ := by
  intro X int det
  let w := placeOfEmb (ιₚ.comp σ)
  obtain ⟨B,j,grp,act,r,χ,t,δ,T,H,m,v,a,_,_,card,lift,_,chart,family,basis,cols,mem,first,root,period,lim,quot,
    grad,kill,fix,radii⟩ := h
  let := grp
  let := act
  let V : Matrix (P.Φ s) (P.Φ s) ℂ_[p] := fun j l ↦ ιₚ (v l j : ℂ)
  choose c cnz scale using cols
  obtain ⟨_,lab,_,_,row,order,tame,valπ⟩ := basis
  let b := Ideal.Quotient.mk w.asIdeal a
  let π := a ^ Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ - 1
  let d := fun l : P.Φ s ↦ (lab l).elim 0 (fun n ↦ ιₚ (χ b : ℂ) ^ p ^ n.val)
  have eε : jac (coordinates (T b)) * V = V * diagonal d := by
    rw [jac_coordinates]
    exact tame b
  have global (c : 𝓞 (P.E s)) : jac (coordinates (formalOrderPullback hY (valRingCp p) c)) * V =
      V * diagonal (fun l : P.Φ s ↦ ιₚ (Φ l (c : P.E s))) := by
    rw [scalar_jac_coordinates chart hY]
    exact order c
  have detUnit : IsUnit X.det := isUnit_iff_ne_zero.mpr (fun eq ↦ by simp [eq] at det)
  have globalX (t : 𝓞 (P.E s)) := cancel_column_factors p _ X V _ c cnz scale (global t)
  have tameX := cancel_column_factors p _ X V d c cnz scale eε
  have center i : constantCoeff (coordinates (formalOrderPullback hY (valRingCp p) a) i) = 0 := by
    rw [coordinates,constantCoeff_map,formalOrderPullback_center,map_zero]
  let V₀ := valRingCp p
  let pull := formalOrderPullback hY V₀
  have scalarSub (c : 𝓞 (P.E s)) (G : MvPowerSeries (P.Φ s) V₀) :
      pull c G = G.subst (fun i ↦ pull c (MvPowerSeries.X i)) := by
    simp only [pull,formalOrderPullback_X]
    exact substAlgHom_apply ((hY.2.2.2 c).choose.map (algebraMap _ V₀)) G
  let := valuationRingAdicComplete p
  let hT := family.1
  have centerT := hT.center (hY := hY) (p := p) (w := w) b
  have substT := hT.substitution (hY := hY) (p := p) (w := w) b
  have comm (c : 𝓞 (P.E s)) := extended_commuting (pull c) (T b)
    (formalOrderPullback_center hY V₀ c) centerT (scalarSub c) substT (hT.1 b c)
  have actions : RaynaudGeneratorAction p r (fun i ↦ (H i).map V₀.subtype)
      (coordinates (T b)) (coordinates (pull π)) (coordinates (pull (p : 𝓞 (P.E s)))) (ιₚ (χ b : ℂ)) := by
    refine ⟨fun i ↦ Tate.CpCharacterValuation.norm_coeff_map_le_one _,fun i ↦ ?_,
      fun i ↦ Tate.CpCharacterValuation.norm_coeff_map_le_one _,fun i ↦ ?_,period,comm π,comm _,
      extended_commuting _ _ (formalOrderPullback_center hY V₀ _) (formalOrderPullback_center hY V₀ _)
        (scalarSub _) (scalarSub _) ((Commute.all π (p : 𝓞 (P.E s))).map pull),
      fun i ↦ Tate.CpCharacterValuation.norm_coeff_map_le_one _,fun i ↦ ?_,fun j ↦ ?_⟩
    · rw [coordinates,constantCoeff_map,centerT,map_zero]
    · rw [coordinates,constantCoeff_map,formalOrderPullback_center,map_zero]
    · rw [constantCoeff_map,family.2.1,map_zero]
    · rw [extended_subst _ centerT substT,family.2.2.1,MulChar.pow_apply' χ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        Algebra.smul_def,← c_eq_algebraMap,map_mul,map_C]
      exact congrArg (fun x ↦ C x * (H j).map V₀.subtype) (map_pow ιₚ (χ b : ℂ) _)
  refine ⟨r,_,_,_,lab,a,actions,lim,eigenvalues_of_iter_limit p X int det center tameX (globalX a) lim,
    tame_row_scalar_limit a lift root,
    globalX,valπ π mem first,
    mem,first,card,root,Matrix.mul_nonsing_inv _ detUnit,
    Matrix.nonsing_inv_mul _ detUnit,tameX,globalX π,row,?_,quot,kill,fix,radii⟩
  intro l n label
  obtain ⟨i,vi,_,primitive⟩ := grad l
  obtain ⟨k,hk⟩ := exists_unit_column_entry p X int det l
  have normScale (j) : ‖V j l‖ = ‖X j l‖ * ‖c l‖ := by rw [show V j l = _ from scale l j, norm_mul]
  have upper : ‖c l‖ ≤ 1 := by
    have bound : ‖V k l‖ ≤ 1 := (v l k).property
    simpa only [normScale,hk,one_mul] using bound
  have pivot : V i l = 1 := by change ιₚ (v l i : ℂ) = 1; rw [vi]; exact map_one _
  have lower : 1 ≤ ‖c l‖ := by
    calc 1 = ‖X i l‖ * ‖c l‖ := by rw [← normScale, pivot, norm_one]
         _ ≤ 1 * ‖c l‖ := mul_le_mul_of_nonneg_right (int i l) (norm_nonneg _)
         _ = _ := one_mul _
  let g := ∑ j, coeff (Finsupp.single j 1) (H n) * algebraMap (embValRing (p := p)) (valRingCp p) (v l j)
  have normG : ‖(g : ℂ_[p])‖ = 1 := New.isUnit_integer_iff_norm_eq_one.mp
    (primitive n ((row l n).mp label))
  have eq : (g : ℂ_[p]) = (∑ j, coeff (Finsupp.single j 1) ((H n).map (valRingCp p).subtype) * X j l) * c l := by
    change (valRingCp p).subtype (∑ j, _ * _) = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, coeff_map, mul_assoc]
    exact congrArg ((valRingCp p).subtype (coeff (Finsupp.single j 1) (H n)) * ·) (scale l j)
  rwa [eq, norm_mul, le_antisymm upper lower, mul_one] at normG

end ERH.JointStageRealization
