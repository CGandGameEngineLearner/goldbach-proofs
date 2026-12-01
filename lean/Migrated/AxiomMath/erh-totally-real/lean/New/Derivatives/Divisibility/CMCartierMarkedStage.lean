import New.Derivatives.Divisibility.CMCartierDieudonne
import New.Derivatives.Divisibility.GeometricCartierLaw
import New.Derivatives.Divisibility.MarkedTorsionSpecialization
import New.Derivatives.Vacuum.CanonicalStageChart
import New.Derivatives.Vacuum.CubicalChartReading
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageNormalization
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedFibreDimension
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.MarkedStageEtalePresentation
import New.Derivatives.Vacuum.MarkedStageRosati
import New.Derivatives.Vacuum.MarkedThetaPowersCube

/-!
# General-`k` `cmField_bounds` on the Flagship `MarkedPrincipalCMStage` (Cubical + `p`-adic Néron–Severi)

Connects `CMCartierDieudonne.ThetaModel.HasCMCartierBounds.of_formalGroup_and_kernel_finrank` and
`CubicalChartReading.SignedCharts.hasIntegralCube_of_markedPoints` directly to the flagship
`MarkedPrincipalCMStage P s M.K`, proving `ERH.ThetaModel.HasCMCartierBounds` (all four clauses
`C/END-12..15` of `cmField_bounds`) for an **arbitrary totally real number field `k`**, arbitrary
stage `s`, and **every good unramified odd non-split prime `p` (`3 ≤ p`, `hu`) of every residue
degree `f_w ≥ 1`** (inert and split places alike).

Crucially (resolving `erh-31` Record 90): this construction **NEVER** assumes regularity of the
Hermitian frame `M.U` at non-split primes (where `M.U` genuinely has poles starting at degree
`p + 2`). Instead, it combines:
1. **Geometric Cartier–Dieudonné formal group on `MarkedPrincipalCMStage`**
   (`exists_formalGroup_and_cartier_on_markedStage`): from ANY tangent-normalized affine étale
   chart `(V, z, t, x)` at `0` on `A = S.principal.group_{𝒪_p}` (with ZERO weight/equivariance
   condition on `z`), extracts integral `𝓞 (P.E s)`-endomorphisms (`chartParam_rescale_of_endomorphism`),
   exact special-fibre `[p]`-kernel finrank bound `≤ p ^ (∑ cmPredExp)` (`unmarked_torsion_points`
   + `exists_primeLaw_degree_of_specialFibre` + `markedOrbitHeight_eq_sum_cmPredExp`), integral
   addition law `HasIntegralAddition`, exact `C : CMCartierParameters (P.E s) p hu`, and integral
   Taylor readings of every regular function on `V`.
2. **Cubical + `p`-adic Néron–Severi `cmField_bounds` (`HasCMCartierBounds.of_markedStage_cubical_and_endo`
   and `HasCMCartierBounds.of_markedStage_signedCharts`)**: discharges all four clauses of
   `cmField_bounds` from ONLY the genuinely regular algebraic comparison units:
   - the squared ternary cube frame on `A ⊗ A ⊗ A` from `SignedCharts` + `Pic.ParallelogramLaw`
     (which also fixes `constantCoeff M.U = 1` automatically),
   - regular algebraic `𝓞 (P.E s)`-endomorphism Picard comparison units on `V` (whose line bundles
     have zero Chern class and trivial `2`-torsion character), and
   - regular algebraic coordinates `gX` on `V` for `M.X`.
-/

noncomputable section

open New New.MarkedFrame New.Variety New.Raynaud NumberField MvPowerSeries AlgebraicGeometry
  CategoryTheory PointFn ERH.CMCartierParameters ERH.CMDieudonne ERH.VacuumDescent
  ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory Topology

namespace ERH.ThetaModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1}

/-- Pullback of the complex uniformisation of a principal CM stage to the valuative model over
`embValRing (p := p)`. -/
def principalCartierUniformisation {K : IntermediateField ℚ ℂ} [NumberField K]
    (D : PrincipalThetaModel K) {I : Type} [Fintype I]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group) (I × Unit → ℂ))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Uniformisation ((Over.pullback (integralBase K.val.toRingHom p)).obj D.group) (I → ℂ) :=
  let i := integralBase K.val.toRingHom p
  let c := complexBase K.val.toRingHom
  let H := Variety.isGroupBaseChange_counit (O := ℤ) i (A := D.group)
  let proj := IsGroupBaseChange.exists_factorThrough H
    (Variety.isGroupBaseChange_counit (O := ℤ) c (A := D.group))
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫ i = c)
  let u' := u.ofLinearEquiv (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodPUnit I)).toContinuousLinearEquiv
  Variety.uniformisationOfComplexFibre proj.choose_spec.1 u'

/-- Identification of the generic exponential of `principalCartierUniformisation` with `u.expMap`. -/
theorem principalCartierUniformisation_generic {K : IntermediateField ℚ ℂ} [NumberField K]
    (D : PrincipalThetaModel K) {I : Type} [Fintype I]
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group) (I × Unit → ℂ))
    {j : (Over.map (ValuativeArc.genericPt (O := embValRing (p := p)))).obj
        ((Over.pullback (complexBase K.val.toRingHom)).obj D.group) ⟶
      (Over.pullback (integralBase K.val.toRingHom p)).obj D.group}
    (hj : j.left ≫ ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D.group).left =
      ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left)
    (v : I → ℂ) :
    atGeneric (principalCartierUniformisation D u p).expMap v =
      (u.expMap (fun i ↦ v i.1)).left ≫ j.left := by
  let i := integralBase K.val.toRingHom p
  let c := complexBase K.val.toRingHom
  have H := Variety.isGroupBaseChange_counit (O := ℤ) i (A := D.group)
  have proj := IsGroupBaseChange.exists_factorThrough H
    (Variety.isGroupBaseChange_counit (O := ℤ) c (A := D.group))
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫ i = c)
  have he : proj.choose.left = j.left :=
    H.isPullback.hom_ext (proj.choose_spec.2.trans hj.symm) (proj.choose.w.trans j.w.symm)
  let u' := u.ofLinearEquiv (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodPUnit I)).toContinuousLinearEquiv
  exact (Variety.uniformisationOfComplexFibre_generic proj.choose_spec.1 u' v).trans
    (congrArg ((u.expMap (fun i ↦ v i.1)).left ≫ ·) he)

private lemma landsIn_atGeneric_zero_of_integralZero
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (P.Φ s → ℂ))
    {W : A.left.Opens}
    (hW : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) W) :
    LandsIn (atGeneric U.expMap 0) W := by
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  have hspec_eq : specMap (ιₚ (p := p)) ≫ atGeneric U.expMap 0 =
      specMap (valRingCp p).subtype ≫ integralZero (A := A) β := by
    rw [atGeneric_expMap_zero, integralZero, ← Category.assoc, ← Category.assoc]
    congr 1
    change Spec.map (CommRingCat.ofHom (ιₚ (p := p))) ≫ Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) =
      Spec.map (CommRingCat.ofHom (valRingCp p).subtype) ≫ Spec.map (CommRingCat.ofHom β)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (hβ a).symm))
  have hlands_cp : LandsIn (specMap (ιₚ (p := p)) ≫ atGeneric U.expMap 0) W := hspec_eq ▸ hW.comp _
  rw [landsIn_iff_mem] at hlands_cp ⊢
  have hpt : (specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p]) = IsLocalRing.closedPoint ℂ :=
    Subsingleton.elim _ _
  change (atGeneric U.expMap 0) ((specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p])) ∈ W at hlands_cp
  rwa [hpt] at hlands_cp

private lemma chartParam_cm_endomorphism
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (S : MarkedPrincipalCMStage P s K₀) (t : P.Φ s → ℂ)
    {V : ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left V)
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (a : 𝓞 (P.E s)) (τ : P.Φ s) :
    ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
      rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x τ) =
        (seriesToCp G).subst (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x) := by
  let D₀ := S.principal
  let : ModuleObj (𝓞 (P.E s)) D₀.group := S.action
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj D₀.group
  let U := principalCartierUniformisation D₀ S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback
    (R := 𝓞 (P.E s)) (A := D₀.group) (integralBase K₀.val.toRingHom p)
  have H := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase K₀.val.toRingHom) (A := D₀.group)
  obtain ⟨j, hj, hproj⟩ := IsGroupBaseChange.exists_factorThrough
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase K₀.val.toRingHom p) (A := D₀.group)) H
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase K₀.val.toRingHom p = complexBase K₀.val.toRingHom)
  have cm (v : P.Φ s × Unit → ℂ) :
      S.uniformisation.expMap (fun i ↦ Φ i.1 (a : P.E s) * v i) = a • S.uniformisation.expMap v := by
    apply H.pointEquiv.injective
    apply (cancel_epi (complexBaseIso K₀.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact S.cm_marked a v
  have action (v : P.Φ s → ℂ) :
      atGeneric U.expMap (t * ((fun i ↦ Φ i (a : P.E s)) * v)) =
      atGeneric U.expMap (t * v) ≫ (a • 𝟙 A).left := by
    rw [principalCartierUniformisation_generic D₀ S.uniformisation hproj,
      principalCartierUniformisation_generic D₀ S.uniformisation hproj]
    have hcoords : (fun i : P.Φ s × Unit ↦ (t * ((fun i ↦ Φ i (a : P.E s)) * v)) i.1) =
        fun i ↦ Φ i.1 (a : P.E s) * (t * v) i.1 := by ext i; simp [mul_left_comm]
    rw [hcoords, cm]
    simpa only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc] using
      congrArg CommaMorphism.left ((hj.pointEquiv.map_smul a (S.uniformisation.expMap (fun i ↦ (t * v) i.1))).trans
        (by rw [ModuleObj.comp_smul, Category.comp_id] :
          a • hj.pointEquiv (S.uniformisation.expMap (fun i ↦ (t * v) i.1)) =
            hj.pointEquiv (S.uniformisation.expMap (fun i ↦ (t * v) i.1)) ≫ (a • 𝟙 A)))
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨_, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (hzero.comp _)
  refine ⟨_, chartParam_rescale_of_endomorphism U t β hV hz hzero hβ hx hJb hJV hJz hJ₀
    (a • 𝟙 A).left _ ?_ action τ⟩
  rw [integralZero, Category.assoc, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero]

omit [PadicPlace p] in
/-- Helper: strict two-sided formal inverse of a strict power-series map over `ℂ_[p]`. -/
private lemma exists_strict_inverse_cp {σ : Type} [Fintype σ] [DecidableEq σ]
    (T : σ → MvPowerSeries σ ℂ_[p])
    (hT₁ : ∀ i (d : σ →₀ ℕ), d.degree ≤ 1 →
      coeff d (T i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ ℂ_[p])) :
    ∃ Z : σ → MvPowerSeries σ ℂ_[p],
      (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ i, (T i).subst Z = MvPowerSeries.X i) ∧
      (∀ i, (Z i).subst T = MvPowerSeries.X i) := by
  obtain ⟨Z, hZ₀, hZ₁, hTZ⟩ := CMCartierParameters.strictRightInverse T hT₁
  obtain ⟨T', hT'₀, _, hZT'⟩ := CMCartierParameters.strictRightInverse Z hZ₁
  have hT'T : T' = T := by
    funext i
    have h := congrArg (fun f : MvPowerSeries σ ℂ_[p] ↦ f.subst T') (hTZ i)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ₀) (hasSubst_of_constantCoeff_zero hT'₀),
      show (fun j ↦ (Z j).subst T') = MvPowerSeries.X from funext hZT',
      subst_X (hasSubst_of_constantCoeff_zero hT'₀)] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  exact ⟨Z, hZ₀, hTZ, hT'T ▸ hZT'⟩

/-- Helper: extract `CubicalMultiplication.HasIntegralAddition` for the strict formal inverse `Z`
of `pt.param` directly from `MatchedFormalPoint.addition`. -/
private lemma hasIntegralAddition_of_matchedFormalPoint
    {S : Scheme.{0}} {I : Type} [Fintype I] [DecidableEq I]
    {e : (I → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {t : I → ℂ}
    (pt : MatchedFormalPoint e t p I)
    (Z : I → MvPowerSeries I ℂ_[p])
    (hZ₀ : ∀ i, constantCoeff (Z i) = 0)
    (hTZ : ∀ i, (pt.param i).subst Z = MvPowerSeries.X i)
    (hZT : ∀ i, (Z i).subst pt.param = MvPowerSeries.X i) :
    CubicalMultiplication.HasIntegralAddition (p := p) Z := by
  have hblock_eq_rename (F : I → MvPowerSeries I ℂ_[p]) (v : Fin 2 × I) :
      block F v = rename (Prod.mk v.1) (F v.2) := by
    dsimp only [block, MarkedFrame.pull]
    rw [substAlgHom_apply, rename_eq_subst]
    congr 1; funext j
    rw [Finset.sum_eq_single v.1 (fun a _ hne ↦ by rw [ite_eq_right hne, zero_smul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl, one_smul]; rfl
  have hlaw₀ (i : I) : constantCoeff (pt.law i) = 0 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp (pt.law i)) = 0
    have h1 := congrArg constantCoeff (pt.addition i)
    have hblock₀ (v : Fin 2 × I) : constantCoeff (block pt.param v) = 0 := by
      rw [hblock_eq_rename, constantCoeff_rename, pt.centered]
    have hlhs : constantCoeff (MarkedFrame.pull (fun (_ : Fin 2) (_ : I) ↦ (1 : ℂ_[p])) (pt.param i)) = 0 := by
      rw [MarkedFrame.pull, substAlgHom_apply]
      exact constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero fun j ↦ by
          rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp)
        (fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp)
        (pt.centered i)
    rw [hlhs] at h1
    have hsub := hasSubst_of_constantCoeff_zero hblock₀
    have hrhs : constantCoeff ((seriesToCp (pt.law i)).subst (block pt.param)) =
        constantCoeff (seriesToCp (pt.law i)) := by
      have h0 := constantCoeff_subst_eq_zero hsub hblock₀ (by
        rw [map_sub, constantCoeff_C, sub_self] :
          constantCoeff (seriesToCp (pt.law i) - C (constantCoeff (seriesToCp (pt.law i)))) = 0)
      rw [← coe_substAlgHom hsub, map_sub, coe_substAlgHom hsub, subst_C,
        map_sub, constantCoeff_C, sub_eq_zero] at h0
      exact h0
    exact hrhs.symm.trans h1.symm
  refine ⟨pt.law, hlaw₀, fun i ↦ ?_⟩
  have hZblock₀ (v : Fin 2 × I) : constantCoeff (block Z v) = 0 := by
    rw [hblock_eq_rename, constantCoeff_rename, hZ₀]
  have hZblock_sub : HasSubst (block Z) := hasSubst_of_constantCoeff_zero hZblock₀
  have hTblock₀ (v : Fin 2 × I) : constantCoeff (block pt.param v) = 0 := by
    rw [hblock_eq_rename, constantCoeff_rename, pt.centered]
  have hTblock_sub : HasSubst (block pt.param) := hasSubst_of_constantCoeff_zero hTblock₀
  have hblock_TZ (v : Fin 2 × I) : (block pt.param v).subst (block Z) = MvPowerSeries.X v := by
    rw [hblock_eq_rename, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp (Prod.mk v.1)) hZblock_sub]
    have hfun : (fun j : I ↦ ((MvPowerSeries.X ∘ Prod.mk v.1) j : MvPowerSeries (Fin 2 × I) ℂ_[p]).subst (block Z)) =
        fun j : I ↦ rename (Prod.mk v.1) (Z j) := by
      funext j; change (MvPowerSeries.X (v.1, j)).subst (block Z) = _; rw [subst_X hZblock_sub, hblock_eq_rename]
    rw [hfun]
    have hren : (pt.param v.2).subst (fun j ↦ rename (Prod.mk v.1) (Z j)) =
        rename (Prod.mk v.1) ((pt.param v.2).subst Z) := by
      rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ₀)
        (HasSubst.X_comp (Prod.mk v.1))]
      congr 1; funext j; exact rename_eq_subst (Prod.mk v.1) (Z j)
    rw [hren, hTZ v.2, rename_X]
  have hlaw_eq (y : I) :
      seriesToCp (pt.law y) = (pt.param y).subst (CubicalMultiplication.blockLog Z Finset.univ) := by
    have hsub := congrArg (fun f : MvPowerSeries (Fin 2 × I) ℂ_[p] ↦ f.subst (block Z)) (pt.addition y)
    rw [subst_comp_subst_apply hTblock_sub hZblock_sub,
      show (fun v ↦ (block pt.param v).subst (block Z)) = MvPowerSeries.X from funext hblock_TZ,
      MvPowerSeries.subst_self, id_eq] at hsub
    have hpull_sub : HasSubst (fun j : I ↦ ∑ a : Fin 2, (1 : ℂ_[p]) • (MvPowerSeries.X (a, j) : MvPowerSeries (Fin 2 × I) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp
    rw [← hsub, MarkedFrame.pull, substAlgHom_apply, subst_comp_subst_apply hpull_sub hZblock_sub]
    congr 1; funext j
    rw [← coe_substAlgHom hZblock_sub, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [one_smul, coe_substAlgHom hZblock_sub, subst_X hZblock_sub, hblock_eq_rename]
  have hblog₀ (j : I) : constantCoeff (CubicalMultiplication.blockLog Z (Finset.univ : Finset (Fin 2)) j) = 0 := by
    simp [CubicalMultiplication.blockLog, constantCoeff_rename, hZ₀]
  rw [show (fun j ↦ seriesToCp (pt.law j)) =
      fun j ↦ (pt.param j).subst (CubicalMultiplication.blockLog Z Finset.univ) from funext hlaw_eq,
    ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero pt.centered)
      (hasSubst_of_constantCoeff_zero hblog₀),
    hZT i, subst_X (hasSubst_of_constantCoeff_zero hblog₀)]

/-- Pure power-series linear normalization of a formal coordinate system `T₀` with integral
first derivatives and unit Jacobian determinant in `GL_g(valRingCp p)`. -/
private theorem exists_gl_normalized_formal_inverse {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (T₀ : ι → MvPowerSeries ι ℂ_[p])
    (hT₀_zero : ∀ τ, constantCoeff (T₀ τ) = 0)
    (htan : ∀ i j : ι, ‖coeff (Finsupp.single j 1) (T₀ i)‖ ≤ 1)
    (hdet : ‖(Matrix.of fun i j : ι ↦ coeff (Finsupp.single j 1) (T₀ i)).det‖ = 1) :
    ∃ (T Z_T Z₀ : ι → MvPowerSeries ι ℂ_[p])
      (L_J L_Jinv : ι → MvPowerSeries ι (valRingCp p)),
      (∀ τ, constantCoeff (T τ) = 0) ∧
      (∀ τ (d : ι →₀ ℕ), d.degree ≤ 1 →
        coeff d (T τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries _ ℂ_[p])) ∧
      (∀ τ, constantCoeff (Z_T τ) = 0) ∧
      (∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ) ∧
      (∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ) ∧
      (∀ τ, constantCoeff (Z₀ τ) = 0) ∧
      (∀ τ, (T₀ τ).subst Z₀ = MvPowerSeries.X τ) ∧
      (∀ τ, (Z₀ τ).subst T₀ = MvPowerSeries.X τ) ∧
      (∀ τ, constantCoeff (L_J τ) = 0) ∧
      (∀ τ, constantCoeff (L_Jinv τ) = 0) ∧
      (∀ τ, L_J τ = ∑ k : ι, C (⟨coeff (Finsupp.single k 1) (T₀ τ), htan τ k⟩ : valRingCp p) *
        MvPowerSeries.X k) ∧
      (∀ τ, (L_J τ).subst L_Jinv = MvPowerSeries.X τ) ∧
      (∀ τ, (L_Jinv τ).subst L_J = MvPowerSeries.X τ) ∧
      (∀ τ, T₀ τ = (seriesToCp (L_J τ)).subst T) ∧
      (∀ τ, Z_T τ = (Z₀ τ).subst (fun j ↦ seriesToCp (L_J j))) ∧
      (∀ (c : ι → ℂ_[p]) (G₀ : ι → MvPowerSeries ι (valRingCp p)),
        (∀ τ, rescale c (T₀ τ) = (seriesToCp (G₀ τ)).subst T₀) →
        (∀ τ, constantCoeff (G₀ τ) = 0) ∧
        ∀ τ, rescale c (T τ) =
          (seriesToCp ((L_Jinv τ).subst (fun k ↦ (G₀ k).subst L_J))).subst T) := by
  let M_lin : Matrix ι ι (valRingCp p) :=
    Matrix.of fun i k ↦ ⟨coeff (Finsupp.single k 1) (T₀ i), htan i k⟩
  have hM_det_val : ((M_lin.det : valRingCp p) : ℂ_[p]) =
      (Matrix.of fun i k : ι ↦ coeff (Finsupp.single k 1) (T₀ i)).det :=
    RingHom.map_det (valRingCp p).subtype M_lin
  have hM_unit : IsUnit M_lin.det := isUnit_integer_iff_norm_eq_one.mpr (hM_det_val.symm ▸ hdet)
  let M_inv : Matrix ι ι (valRingCp p) := M_lin⁻¹
  have hM_mul : M_lin * M_inv = 1 := Matrix.mul_nonsing_inv M_lin hM_unit
  have hMinv_mul : M_inv * M_lin = 1 := Matrix.nonsing_inv_mul M_lin hM_unit
  let L_J (i : ι) : MvPowerSeries ι (valRingCp p) :=
    ∑ k : ι, C (M_lin i k) * MvPowerSeries.X k
  let L_Jinv (i : ι) : MvPowerSeries ι (valRingCp p) :=
    ∑ k : ι, C (M_inv i k) * MvPowerSeries.X k
  have hLJ₀ (i : ι) : constantCoeff (L_J i) = 0 := by
    simp [L_J, map_sum, constantCoeff_C, constantCoeff_X]
  have hLJinv₀ (i : ι) : constantCoeff (L_Jinv i) = 0 := by
    simp [L_Jinv, map_sum, constantCoeff_C, constantCoeff_X]
  have hlin_comp (A B : Matrix ι ι (valRingCp p)) (hAB : A * B = 1) (i : ι) :
      (∑ k : ι, C (A i k) * MvPowerSeries.X k).subst (fun k ↦ ∑ m : ι, C (B k m) * MvPowerSeries.X m) =
        MvPowerSeries.X i := by
    have hB0 (k : ι) : constantCoeff (∑ m : ι, C (B k m) * MvPowerSeries.X m) = 0 := by
      simp [map_sum, constantCoeff_C, constantCoeff_X]
    have hsub := hasSubst_of_constantCoeff_zero hB0
    rw [← coe_substAlgHom hsub, map_sum]
    simp_rw [map_mul, coe_substAlgHom hsub, subst_C, subst_X hsub, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (m : ι) :
        (∑ k : ι, C (A i k) * (C (B k m) * MvPowerSeries.X m)) =
          C ((A * B) i m) * MvPowerSeries.X m := by
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rfl
    simp_rw [hterm, hAB, Matrix.one_apply]
    simp
  have hLJ_inv (i : ι) : (L_J i).subst L_Jinv = MvPowerSeries.X i := hlin_comp M_lin M_inv hM_mul i
  have hLJinv_J (i : ι) : (L_Jinv i).subst L_J = MvPowerSeries.X i := hlin_comp M_inv M_lin hMinv_mul i
  let T (i : ι) : MvPowerSeries ι ℂ_[p] := (seriesToCp (L_Jinv i)).subst T₀
  have hT_eq_sum (i : ι) : T i = ∑ k : ι, C ((M_inv i k : valRingCp p) : ℂ_[p]) * T₀ k := by
    have hsub := hasSubst_of_constantCoeff_zero hT₀_zero
    change (seriesToCp (∑ k, C (M_inv i k) * MvPowerSeries.X k)).subst T₀ = _
    rw [map_sum, ← coe_substAlgHom hsub, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, seriesToCp, map_C, map_X, map_mul, coe_substAlgHom hsub, subst_C, subst_X hsub]
    rfl
  have hT₀ (i : ι) : constantCoeff (T i) = 0 := by
    rw [hT_eq_sum, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_mul, hT₀_zero k, mul_zero]
  have hT₁ (i : ι) (d : ι →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (T i) = coeff d (MvPowerSeries.X i : MvPowerSeries _ ℂ_[p]) := by
    by_cases hd0 : d = 0
    · subst hd0; rw [coeff_zero_eq_constantCoeff_apply, hT₀ i, coeff_zero_X]
    · have hdeg1 : d.degree = 1 := le_antisymm hd (Nat.pos_of_ne_zero fun h ↦ hd0 (Finsupp.ext fun k ↦ by
        by_contra hk
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hk
        have hle : d k ≤ d.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
        omega))
      obtain ⟨m, hm⟩ : ∃ m : ι, d = Finsupp.single m 1 := by
        obtain ⟨m, hm⟩ : ∃ m, d m ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
        have hle : d m ≤ d.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hm)
        have hdm1 : d m = 1 := by omega
        refine ⟨m, Finsupp.ext fun k ↦ ?_⟩
        by_cases hkm : k = m
        · subst hkm; simp [hdm1]
        · rw [Finsupp.single_eq_of_ne hkm]
          by_contra hk0
          have hsum : d m + d k ≤ d.degree := by
            rw [Finsupp.degree_apply]
            have hpair : ({m, k} : Finset ι) ⊆ d.support := by
              intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hpair (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hkm)] at this
          omega
      subst hm
      rw [hT_eq_sum, map_sum]
      have hterm (k : ι) :
          coeff (Finsupp.single m 1) (C ((M_inv i k : valRingCp p) : ℂ_[p]) * T₀ k) =
            ((M_inv i k * M_lin k m : valRingCp p) : ℂ_[p]) := by
        rw [coeff_C_mul]; rfl
      have hsum : (∑ k : ι, ((M_inv i k * M_lin k m : valRingCp p) : ℂ_[p])) =
          (((M_inv * M_lin) i m : valRingCp p) : ℂ_[p]) := by
        rw [Matrix.mul_apply]
        exact (map_sum (valRingCp p).subtype (fun k ↦ M_inv i k * M_lin k m) Finset.univ).symm
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hsum]
      rw [hMinv_mul, Matrix.one_apply, coeff_X]
      by_cases him : i = m
      · subst him; rw [ite_eq_left rfl, ite_eq_left rfl, OneMemClass.coe_one]
      · rw [ite_eq_right him, ite_eq_right (by intro h; exact him (Finsupp.single_left_injective one_ne_zero h.symm)),
          ZeroMemClass.coe_zero]
  have hLJ_cp_sub : HasSubst (fun k ↦ seriesToCp (L_J k)) :=
    hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJ₀ k]; rfl
  have hLJinv_cp_sub : HasSubst (fun k ↦ seriesToCp (L_Jinv k)) :=
    hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl
  have hT₀_from_T (i : ι) : T₀ i = (seriesToCp (L_J i)).subst T := by
    change T₀ i = (seriesToCp (L_J i)).subst (fun k ↦ (seriesToCp (L_Jinv k)).subst T₀)
    rw [← subst_comp_subst_apply hLJinv_cp_sub (hasSubst_of_constantCoeff_zero hT₀_zero),
      show (seriesToCp (L_J i)).subst (fun k ↦ seriesToCp (L_Jinv k)) = seriesToCp ((L_J i).subst L_Jinv) by
        rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hLJinv₀)],
      hLJ_inv i, seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hT₀_zero)]
  obtain ⟨Z_T, hZ_T₀, hTZ, hZT⟩ := exists_strict_inverse_cp T hT₁
  let Z₀ (i : ι) : MvPowerSeries ι ℂ_[p] := (Z_T i).subst (fun k ↦ seriesToCp (L_Jinv k))
  have hZ₀_zero (i : ι) : constantCoeff (Z₀ i) = 0 :=
    constantCoeff_subst_eq_zero hLJinv_cp_sub
      (fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl) (hZ_T₀ i)
  have hZ_T_from_Z₀ (i : ι) : Z_T i = (Z₀ i).subst (fun k ↦ seriesToCp (L_J k)) := by
    dsimp only [Z₀]
    rw [subst_comp_subst_apply hLJinv_cp_sub hLJ_cp_sub,
      show (fun k ↦ (seriesToCp (L_Jinv k)).subst (fun m ↦ seriesToCp (L_J m))) = MvPowerSeries.X from
        funext fun k ↦ by
          rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hLJ₀), hLJinv_J k, map_X],
      MvPowerSeries.subst_self, id_eq]
  have hT₀Z₀ (i : ι) : (T₀ i).subst Z₀ = MvPowerSeries.X i := by
    rw [hT₀_from_T i, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
      (hasSubst_of_constantCoeff_zero hZ₀_zero)]
    have hsub : (fun k ↦ (T k).subst Z₀) = fun k ↦ seriesToCp (L_Jinv k) := funext fun k ↦ by
      dsimp only [Z₀]
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ_T₀) hLJinv_cp_sub,
        hTZ k, subst_X hLJinv_cp_sub]
    rw [hsub, seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hLJinv₀), hLJ_inv i, map_X]
  have hZ₀T₀ (i : ι) : (Z₀ i).subst T₀ = MvPowerSeries.X i := by
    dsimp only [Z₀]
    rw [subst_comp_subst_apply hLJinv_cp_sub (hasSubst_of_constantCoeff_zero hT₀_zero)]
    exact hZT i
  have hconj_endo (c : ι → ℂ_[p]) (G₀ : ι → MvPowerSeries ι (valRingCp p))
      (hG₀ : ∀ τ, rescale c (T₀ τ) = (seriesToCp (G₀ τ)).subst T₀) :
      (∀ τ, constantCoeff (G₀ τ) = 0) ∧
      ∀ τ, rescale c (T τ) = (seriesToCp ((L_Jinv τ).subst (fun k ↦ (G₀ k).subst L_J))).subst T := by
    have hG₀_zero (τ : ι) : constantCoeff (G₀ τ) = 0 := by
      apply Subtype.ext; change constantCoeff (seriesToCp (G₀ τ)) = 0
      have h1 := congrArg constantCoeff (hG₀ τ)
      rw [constantCoeff_rescale_mv, hT₀_zero τ] at h1
      have h2 : constantCoeff ((seriesToCp (G₀ τ)).subst T₀) = constantCoeff (seriesToCp (G₀ τ)) := by
        have hs := hasSubst_of_constantCoeff_zero hT₀_zero
        have h0 := constantCoeff_subst_eq_zero hs hT₀_zero (by
          rw [map_sub, constantCoeff_C, sub_self] :
            constantCoeff (seriesToCp (G₀ τ) - C (constantCoeff (seriesToCp (G₀ τ)))) = 0)
        rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C,
          map_sub, constantCoeff_C, sub_eq_zero] at h0
        exact h0
      exact h2.symm.trans h1.symm
    refine ⟨hG₀_zero, fun τ ↦ ?_⟩
    have hsub_G₀ : HasSubst (fun k ↦ (G₀ k).subst L_J) :=
      hasSubst_of_constantCoeff_zero fun k ↦
        constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hLJ₀) hLJ₀ (hG₀_zero k)
    have hres_T : rescale c (T τ) = (seriesToCp (L_Jinv τ)).subst (fun k ↦ rescale c (T₀ k)) := by
      have hres_sub : HasSubst (fun k ↦ rescale c (T₀ k)) :=
        hasSubst_of_constantCoeff_zero fun k ↦ by rw [constantCoeff_rescale_mv, hT₀_zero k]
      rw [hT_eq_sum, map_sum]
      dsimp only [L_Jinv]
      rw [map_sum, ← coe_substAlgHom hres_sub, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, seriesToCp, map_C, map_X, show rescale c (C ((M_inv τ k : valRingCp p) : ℂ_[p])) =
        C ((M_inv τ k : valRingCp p) : ℂ_[p]) by rw [rescale_eq_subst, subst_C], map_mul,
        coe_substAlgHom hres_sub, subst_C, subst_X hres_sub]
      rfl
    rw [hres_T, show (fun k ↦ rescale c (T₀ k)) = fun k ↦ (seriesToCp (G₀ k)).subst T₀ from funext hG₀,
      seriesToCp, map_subst hsub_G₀,
      subst_comp_subst_apply (hsub_G₀.map _) (hasSubst_of_constantCoeff_zero hT₀)]
    congr 1; funext k
    rw [← seriesToCp, show seriesToCp ((G₀ k).subst L_J) =
        (seriesToCp (G₀ k)).subst (fun m ↦ seriesToCp (L_J m)) by
        rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hLJ₀)],
      subst_comp_subst_apply hLJ_cp_sub (hasSubst_of_constantCoeff_zero hT₀),
      show (fun m ↦ (seriesToCp (L_J m)).subst T) = T₀ from funext fun m ↦ (hT₀_from_T m).symm]
  exact ⟨T, Z_T, Z₀, L_J, L_Jinv, hT₀, hT₁, hZ_T₀, hTZ, hZT, hZ₀_zero, hT₀Z₀, hZ₀T₀,
    hLJ₀, hLJinv₀, fun _ ↦ rfl, hLJ_inv, hLJinv_J, hT₀_from_T, hZ_T_from_Z₀, hconj_endo⟩

/-- **Geometric CM Cartier–Dieudonné formal group on `MarkedPrincipalCMStage` for ANY `GL_g(valRingCp p)`
affine étale chart `(V, z, t, x)`** (no `h₁` identity-Jacobian normalization required!):
given `S : MarkedPrincipalCMStage P s K`, any affine étale chart `(V, z)` at `0` on
`A = S.principal.group_{𝒪_p}`, Taylor point `x` at scale `t`, integral first derivatives `htan`,
and unit Jacobian determinant `hdet`, produces:
- the linearly normalized strict formal coordinates `T` (with `hT₁ : coeff d (T i) = coeff d (X i)` for
  `d.degree ≤ 1`) and two-sided formal inverse `Z_T`,
- the invertible integral matrix `J : Matrix (P.Φ s) (P.Φ s) (valRingCp p)` with
  `T i = ∑ j, (J⁻¹ i j : ℂ_[p]) • chartParam z β x j` and `chartParam z β x i = ∑ j, (J i j : ℂ_[p]) • T j`,
- `HasIntegralAddition Z_T`, integral `𝓞 (P.E s)`-endomorphisms `hend` on `T`, integral `[p]`-multiplication
  `G_p` with special-fibre quotient finrank `≤ p ^ ∑ cmPredExp`, and
- integral Taylor readings `hread` in `Z_T` of every regular function on ANY open `W` containing
  `integralZero β` (plus the unnormalized inverse `Z₀` of `chartParam z β x` related by `L_J`). -/
theorem exists_formalGroup_and_cartier_of_gl_etaleChart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (S : MarkedPrincipalCMStage P s K) :
    let A := (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let β := New.Parameters.embValRingToValRingCp (p := p)
    ∀ (t : P.Φ s → ℂ) {V : A.left.Opens} {z : P.Φ s → Γ(A.left, V)},
    IsAffineOpen V → IsEtaleChart A.hom V z →
    LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V →
    ∀ (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left),
    IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
    ∀ (htan : ∀ i j : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1),
    ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 →
    ∃ (T Z_T Z₀ : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
      (L_J L_Jinv : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
      (G_p : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p)),
      (∀ τ, constantCoeff (T τ) = 0) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (T τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries _ ℂ_[p])) ∧
      (∀ τ, constantCoeff (Z_T τ) = 0) ∧
      (∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ) ∧
      (∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ) ∧
      (∀ τ, constantCoeff (Z₀ τ) = 0) ∧
      (∀ τ, (chartParam z β x τ).subst Z₀ = MvPowerSeries.X τ) ∧
      (∀ τ, (Z₀ τ).subst (chartParam z β x) = MvPowerSeries.X τ) ∧
      (∀ τ, constantCoeff (L_J τ) = 0) ∧
      (∀ τ, constantCoeff (L_Jinv τ) = 0) ∧
      (∀ τ, L_J τ = ∑ k : P.Φ s, C (⟨coeff (Finsupp.single k 1) (chartParam z β x τ), htan τ k⟩ : valRingCp p) *
        MvPowerSeries.X k) ∧
      (∀ τ, chartParam z β x τ = (seriesToCp (L_J τ)).subst T) ∧
      (∀ τ, Z_T τ = (Z₀ τ).subst (fun j ↦ seriesToCp (L_J j))) ∧
      CubicalMultiplication.HasIntegralAddition (p := p) Z_T ∧
      (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
        ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
          rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) =
            (seriesToCp G).subst T) ∧
      (∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (T τ) =
        (seriesToCp (G_p τ)).subst T) ∧
      (let κ := IsLocalRing.ResidueField (valRingCp p)
       let res := IsLocalRing.residue (valRingCp p)
       FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ∧
       Module.finrank κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ≤
         p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ)) ∧
      (∀ (W : A.left.Opens), LandsIn (integralZero (A := A) β) W →
        ∀ (g : PointFn A.left), g.IsRegularOn W →
        ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
          ((g _ x).map ιₚ).subst Z_T = seriesToCp h ∧
            constantCoeff h = g _ (integralZero (A := A) β)) := by
  let D₀ := S.principal
  let u := S.uniformisation
  let : ModuleObj (𝓞 (P.E s)) D₀.group := S.action
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D₀.group
  let : ModuleObj ℤ A := New.instModuleObjInt
  let U := principalCartierUniformisation D₀ u p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  intro _ _ _ t V z hV hz h₀ x hx htan hdet
  let b := specMap ((IsLocalRing.residue (valRingCp p)).comp β)
  let : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback
    (R := 𝓞 (P.E s)) (A := D₀.group) (integralBase K.val.toRingHom p)
  have H := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase K.val.toRingHom) (A := D₀.group)
  obtain ⟨j, hj, hproj⟩ := IsGroupBaseChange.exists_factorThrough
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase K.val.toRingHom p) (A := D₀.group)) H
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase K.val.toRingHom p = complexBase K.val.toRingHom)
  have cm (a : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ) :
      u.expMap (fun i ↦ Φ i.1 (a : P.E s) * v i) = a • u.expMap v := by
    apply H.pointEquiv.injective
    apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact S.cm_marked a v
  have action (a : 𝓞 (P.E s)) (v : P.Φ s → ℂ) :
      atGeneric U.expMap (t * ((fun i ↦ Φ i (a : P.E s)) * v)) =
      atGeneric U.expMap (t * v) ≫ (a • 𝟙 A).left := by
    rw [principalCartierUniformisation_generic D₀ u hproj, principalCartierUniformisation_generic D₀ u hproj]
    have hcoords : (fun i : P.Φ s × Unit ↦ (t * ((fun i ↦ Φ i (a : P.E s)) * v)) i.1) =
        fun i ↦ Φ i.1 (a : P.E s) * (t * v) i.1 := by
      ext i; simp [mul_left_comm]
    rw [hcoords, cm]
    simpa only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc] using
      congrArg CommaMorphism.left ((hj.pointEquiv.map_smul a (u.expMap (fun i ↦ (t * v) i.1))).trans
        (by rw [ModuleObj.comp_smul, Category.comp_id] : a • hj.pointEquiv (u.expMap (fun i ↦ (t * v) i.1)) =
          hj.pointEquiv (u.expMap (fun i ↦ (t * v) i.1)) ≫ (a • 𝟙 A)))
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨J_pt, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (h₀.comp _)
  obtain ⟨hT₀_zero, hcmp⟩ := exists_compare_chartParam (U := U) (t := t) hV hz h₀ hβ hx hJb hJV hJz hJ₀
  let T₀ := chartParam z β x
  have hend₀ (a : 𝓞 (P.E s)) (τ : P.Φ s) :
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T₀ τ) = (seriesToCp G).subst T₀ := by
    refine ⟨_, chartParam_rescale_of_endomorphism U t β hV hz h₀ hβ hx hJb hJV hJz hJ₀
      (a • 𝟙 A).left _ ?_ (action a) τ⟩
    rw [integralZero, Category.assoc, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero]
  obtain ⟨T, Z_T, Z₀, L_J, L_Jinv, hT₀, hT₁, hZ_T₀, hTZ, hZT, hZ₀_zero, hT₀Z₀, hZ₀T₀,
    hLJ₀, hLJinv₀, hLJ_eq, hLJ_inv, hLJinv_J, hT₀_from_T, hZ_T_from_Z₀, hconj_endo⟩ :=
    exists_gl_normalized_formal_inverse T₀ hT₀_zero htan hdet
  -- Integral addition law on `Z₀`, transported to `Z_T` via `hasIntegralAddition_of_integralEquiv`.
  have htan' (y : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (hy : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) y) (i τ : P.Φ s) :
      ‖constantCoeff (pderiv i (chartParam z β y τ))‖ ≤ 1 := by
    rw [IsTaylorPoint.unique hy hx, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
    simpa only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] using htan τ i
  obtain ⟨pt, hpt_taylor, hpt_param⟩ := exists_matchedFormalPoint U t hV hz h₀ hβ htan'
  have hpt_eq : pt.complexPoint = x := IsTaylorPoint.unique hpt_taylor hx
  have hpt_param_eq : pt.param = T₀ := hpt_param.trans (congrArg (chartParam z β) hpt_eq)
  have hadd₀ : CubicalMultiplication.HasIntegralAddition (p := p) Z₀ :=
    hasIntegralAddition_of_matchedFormalPoint pt Z₀ hZ₀_zero
      (fun τ ↦ by rw [hpt_param_eq]; exact hT₀Z₀ τ)
      (fun τ ↦ by rw [hpt_param_eq]; exact hZ₀T₀ τ)
  have hadd : CubicalMultiplication.HasIntegralAddition (p := p) Z_T :=
    ERH.hasIntegralAddition_of_integralEquiv Z₀ Z_T L_J L_Jinv hLJ₀ hLJinv₀ hLJ_inv hZ_T_from_Z₀ hadd₀
  have hend (a : 𝓞 (P.E s)) (τ : P.Φ s) :
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp G).subst T := by
    choose G₀ hG₀ using hend₀ a
    exact ⟨_, (hconj_endo _ G₀ hG₀).2 τ⟩
  -- Special-fibre `[p]`-kernel finrank bound on `T₀`, transported to `T` via `algEquiv_quotient_of_strictEquiv`.
  obtain ⟨y_tor⟩ := unmarked_torsion_points (E := P.E s) (p := p) hu hj u S.lattice cm hz h₀
    ((IsLocalRing.residue (valRingCp p)).comp β)
  let : ModuleObj ℤ A := New.instModuleObjInt
  let : ModuleObj ℤ ((Over.pullback b).obj A) := New.instModuleObjObjOverSchemePullback (R := ℤ) (A := A) b
  obtain ⟨G_p0, hGp0, hfin_fd0, hfin_le0⟩ :=
    exists_primeLaw_degree_of_specialFibre (E := P.E s) U t β hV hz h₀ hβ hx
      (Variety.isGroupBaseChange_counit (O := ℤ) b (A := A))
      (by rw [Module.finrank_fintype_fun_eq_card, finrank_eq_two_mul_card_infinitePlace, Nat.mul_comm])
      (fun a ↦ (y_tor a).val) (Subtype.val_injective.comp y_tor.injective)
      (fun a ↦ (y_tor a).property) (by rw [Fintype.card_fin])
  rw [markedOrbitHeight_eq_sum_cmPredExp (E := P.E s) (p := p)] at hfin_le0
  obtain ⟨hGp0_zero, hGp_conj⟩ := hconj_endo (fun _ ↦ (p : ℂ_[p])) G_p0 hGp0
  let G_p (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) :=
    (L_Jinv τ).subst (fun k ↦ (G_p0 k).subst L_J)
  let κ := IsLocalRing.ResidueField (valRingCp p)
  let res := IsLocalRing.residue (valRingCp p)
  let hquot_equiv :
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p0 τ).map res)) ≃ₐ[κ]
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) := by
    refine algEquiv_quotient_of_strictEquiv
      (fun τ ↦ (L_Jinv τ).map res) (fun τ ↦ (L_J τ).map res)
      (fun τ ↦ (G_p0 τ).map res) (fun τ ↦ (G_p τ).map res)
      (fun τ ↦ by rw [constantCoeff_map, hLJinv₀ τ, map_zero])
      (fun τ ↦ by rw [constantCoeff_map, hLJ₀ τ, map_zero])
      (fun τ ↦ by rw [constantCoeff_map, hGp0_zero τ, map_zero])
      (fun τ ↦ by rw [← map_subst (hasSubst_of_constantCoeff_zero hLJ₀), hLJinv_J τ, map_X])
      (fun τ ↦ by rw [← map_subst (hasSubst_of_constantCoeff_zero hLJinv₀), hLJ_inv τ, map_X])
      (fun τ ↦ ?_)
    have hsub_G : HasSubst (fun k ↦ (G_p0 k).subst L_J) :=
      hasSubst_of_constantCoeff_zero fun k ↦
        constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hLJ₀) hLJ₀ (hGp0_zero k)
    dsimp only [G_p]
    rw [map_subst hsub_G]
    congr 1; funext k
    rw [map_subst (hasSubst_of_constantCoeff_zero hLJ₀)]
  have hfin_fd : FiniteDimensional κ
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) :=
    Module.Finite.equiv hquot_equiv.toLinearEquiv
  have hfin_le : Module.finrank κ
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ≤
      p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ) := by
    rw [← LinearEquiv.finrank_eq hquot_equiv.toLinearEquiv]
    exact hfin_le0
  -- Regular function readings in `Z_T` on ANY open `W` containing `integralZero β`.
  have hread (W : A.left.Opens) (hW : LandsIn (integralZero (A := A) β) W)
      (g : PointFn A.left) (hg : g.IsRegularOn W) :
      ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
        ((g _ x).map ιₚ).subst Z_T = seriesToCp h ∧
          constantCoeff h = g _ (integralZero (A := A) β) := by
    have hJW : LandsIn J_pt W := New.MarkedFrame.landsIn_of_constantCoeff (by rw [hJ₀]; exact hW)
    have hxW : LandsIn x W := by
      apply New.MarkedFrame.landsIn_of_constantCoeff
      have hx0 : specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := ℂ)) ≫ x = atGeneric U.expMap 0 := by
        simpa only [mul_zero] using hx.constantCoeff_comp
      rw [hx0]
      have hspec_eq : specMap (ιₚ (p := p)) ≫ atGeneric U.expMap 0 =
          specMap (valRingCp p).subtype ≫ integralZero (A := A) β := by
        rw [atGeneric_expMap_zero, integralZero, ← Category.assoc, ← Category.assoc]
        congr 1
        change Spec.map (CommRingCat.ofHom (ιₚ (p := p))) ≫ Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) =
          Spec.map (CommRingCat.ofHom (valRingCp p).subtype) ≫ Spec.map (CommRingCat.ofHom β)
        rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (hβ a).symm))
      have hlands_cp : LandsIn (specMap (ιₚ (p := p)) ≫ atGeneric U.expMap 0) W :=
        hspec_eq ▸ hW.comp _
      rw [landsIn_iff_mem] at hlands_cp ⊢
      have hpt : (specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p]) = IsLocalRing.closedPoint ℂ :=
        Subsingleton.elim _ _
      change (atGeneric U.expMap 0) ((specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p])) ∈ W at hlands_cp
      rwa [hpt] at hlands_cp
    refine ⟨(g _ J_pt).subst L_J, ?_, ?_⟩
    · have hbase : (g _ x).map ιₚ = (seriesToCp (g _ J_pt)).subst T₀ := by
        have h1 := hg (CommRingCat.ofHom (MvPowerSeries.map (σ := P.Φ s) (ιₚ (p := p)))) x hxW
        have h2 := hg (CommRingCat.ofHom (coordinatePullback T₀ hT₀_zero)) J_pt hJW
        have hcoord : coordinatePullback T₀ hT₀_zero (g _ J_pt) = (seriesToCp (g _ J_pt)).subst T₀ :=
          substAlgHom_apply (hasSubst_of_constantCoeff_zero hT₀_zero) (seriesToCp (g _ J_pt))
        rw [← hcoord]
        exact h1.symm.trans ((congrArg (g _) hcmp).trans h2)
      rw [hbase, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀_zero)
        (hasSubst_of_constantCoeff_zero hZ_T₀)]
      have hT₀Z : (fun σ ↦ (T₀ σ).subst Z_T) = fun σ ↦ seriesToCp (L_J σ) := funext fun σ ↦ by
        rw [hT₀_from_T σ, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
          (hasSubst_of_constantCoeff_zero hZ_T₀),
          show (fun k ↦ (T k).subst Z_T) = MvPowerSeries.X from funext hTZ, MvPowerSeries.subst_self, id_eq]
      rw [hT₀Z, seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hLJ₀)]
    · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.constantCoeff : MvPowerSeries (P.Φ s) (valRingCp p) →+* valRingCp p)) J_pt hJW
      have hcc : constantCoeff ((g _ J_pt).subst L_J) = constantCoeff (g _ J_pt) := by
        have hs := hasSubst_of_constantCoeff_zero hLJ₀
        have h0 := constantCoeff_subst_eq_zero hs hLJ₀ (by
          rw [map_sub, constantCoeff_C, sub_self] :
            constantCoeff (g _ J_pt - C (constantCoeff (g _ J_pt))) = 0)
        rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C,
          map_sub, constantCoeff_C, sub_eq_zero] at h0
        exact h0
      exact hcc.trans (h1.symm.trans (congrArg (g _) hJ₀))
  exact ⟨T, Z_T, Z₀, L_J, L_Jinv, G_p, hT₀, hT₁, hZ_T₀, hTZ, hZT, hZ₀_zero, hT₀Z₀, hZ₀T₀,
    hLJ₀, hLJinv₀, hLJ_eq, hT₀_from_T, hZ_T_from_Z₀, hadd, hend, hGp_conj, ⟨hfin_fd, hfin_le⟩, hread⟩

/-- **Geometric CM Cartier–Dieudonné formal group on the flagship `MarkedPrincipalCMStage`:**
given `S : MarkedPrincipalCMStage P s K` and ANY tangent-normalized affine étale chart
`(V, z, t, x)` at `0` on `A = S.principal.group_{𝒪_p}` (ZERO weight/equivariance condition on `z`),
constructs the strict formal inverse `Z_T` of `T := chartParam z β x`, `HasIntegralAddition Z_T`,
`hend`, `G_p` with special-fibre quotient finrank `≤ p ^ ∑ cmPredExp`, and integral Taylor readings
on ANY open `W` containing `integralZero β`. -/
theorem exists_formalGroup_and_cartier_on_markedStage
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (S : MarkedPrincipalCMStage P s K) :
    let A := (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let β := New.Parameters.embValRingToValRingCp (p := p)
    ∀ (t : P.Φ s → ℂ) {V : A.left.Opens} {z : P.Φ s → Γ(A.left, V)},
    IsAffineOpen V → IsEtaleChart A.hom V z →
    LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V →
    ∀ (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left),
    IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
    (∀ i (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → coeff d (chartParam z β x i) =
      coeff d (MvPowerSeries.X i : MvPowerSeries _ ℂ_[p])) →
    ∃ (Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
      (G_p : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p)),
      (∀ τ, constantCoeff (Z_T τ) = 0) ∧
      (∀ τ, (chartParam z β x τ).subst Z_T = MvPowerSeries.X τ) ∧
      (∀ τ, (Z_T τ).subst (chartParam z β x) = MvPowerSeries.X τ) ∧
      CubicalMultiplication.HasIntegralAddition (p := p) Z_T ∧
      (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
        ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
          rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (chartParam z β x τ) =
            (seriesToCp G).subst (chartParam z β x)) ∧
      (∀ τ, rescale (fun _ ↦ (p : ℂ_[p])) (chartParam z β x τ) =
        (seriesToCp (G_p τ)).subst (chartParam z β x)) ∧
      (let κ := IsLocalRing.ResidueField (valRingCp p)
       let res := IsLocalRing.residue (valRingCp p)
       FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ∧
       Module.finrank κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ≤
         p ^ (∑ τ : P.Φ s, cmPredExp (P.E s) p τ)) ∧
      (∀ (W : A.left.Opens), LandsIn (integralZero (A := A) β) W →
        ∀ (g : PointFn A.left), g.IsRegularOn W →
        ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
          ((g _ x).map ιₚ).subst Z_T = seriesToCp h ∧
            constantCoeff h = g _ (integralZero (A := A) β)) := by
  let β := New.Parameters.embValRingToValRingCp (p := p)
  intro A U _ t V z hV hz h₀ x hx h₁
  have hmat : (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)) = 1 := by
    ext i j
    rw [Matrix.of_apply, h₁ i (Finsupp.single j 1) (by simp), coeff_X, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (by intro h; exact hij (Finsupp.single_left_injective one_ne_zero h.symm))]
  have htan (i j : P.Φ s) : ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    have h := congrFun (congrFun hmat i) j
    rw [Matrix.of_apply, Matrix.one_apply] at h; rw [h]; split_ifs <;> simp
  have hdet : ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 := by
    rw [hmat, Matrix.det_one, norm_one]
  obtain ⟨T, Z_T, _, L_J, _, G_p, hT₀, _, hZ_T₀, hTZ, hZT, _, _, _,
    _, _, hLJ_def, hT₀_from_T, _, hadd, hend, hGp, hfin, hread⟩ :=
    exists_formalGroup_and_cartier_of_gl_etaleChart hu S t hV hz h₀ x hx htan hdet
  have hLJ_eq_X (τ : P.Φ s) : L_J τ = MvPowerSeries.X τ := by
    rw [hLJ_def τ]
    have hterm (k : P.Φ s) :
        (⟨coeff (Finsupp.single k 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x τ),
            htan τ k⟩ : valRingCp p) =
          if τ = k then 1 else 0 := by
      apply Subtype.ext
      have h := congrFun (congrFun hmat τ) k
      rw [Matrix.of_apply, Matrix.one_apply] at h
      simpa only [β, apply_ite Subtype.val, OneMemClass.coe_one, ZeroMemClass.coe_zero] using h
    rw [Finset.sum_congr rfl fun k _ ↦ congrArg (fun c ↦ C c * MvPowerSeries.X k) (hterm k)]
    rw [Finset.sum_eq_single τ (fun k _ hne ↦ by rw [ite_eq_right hne.symm, map_zero, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ τ) hnot), ite_eq_left rfl, map_one, one_mul]
  have hT_eq : T = chartParam z β x := funext fun τ ↦ by
    rw [hT₀_from_T τ, hLJ_eq_X τ, seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hT₀)]
  rw [hT_eq] at hTZ hZT hend hGp
  exact ⟨Z_T, G_p, hZ_T₀, hTZ, hZT, hadd, hend, hGp, hfin, hread⟩

/-! ### Unconditional `𝓞 E`-endomorphism Picard comparisons from cube + symmetry + diagonal Rosati -/

/-- **Pure power-series biadditivity + symmetry + diagonal Rosati theorem** (resolving the fixed-`V`
pole obstruction completely): given ANY strict formal coordinates `(T, Z_T)` with integral
`𝓞 (P.E s)`-endomorphisms `hend`, a normalized frame `u` with `HasIntegralCube Z_T u`, the single
symmetry unit `expSubst (L_of 1 - L_of (-1))`, and the diagonal Rosati units
`expSubst (B 1 (star α * α) - B α α)` (where `B a c = L_of (a + c) - L_of a - L_of c`),
proves ALL algebraic `𝓞 (P.E s)`-endomorphism Picard comparisons
`expSubst (2 • (L_of α - ν • L) - p^N • ∑ m_i • (L_of (b_i + 1) - L_of (b_i) - L)) ∈ seriesToCp.range`! -/
theorem exists_endomorphism_comparison_of_cube_sym_rosati
    (T Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (hT₀ : ∀ τ, constantCoeff (T τ) = 0)
    (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0)
    (hTZ : ∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ)
    (hend : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp G).subst T)
    (u : (MvPowerSeries (P.Φ s) ℂ_[p])ˣ) (hu₀ : constantCoeff u.val = 1)
    (hcube : CubicalMultiplication.HasIntegralCube Z_T hZ_T₀ u)
    (hsym :
      let L := mvLogOf u.val
      let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
      ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
        constantCoeff h = 1 ∧ (expSubst (L_of 1 - L_of (-1))).subst Z_T = seriesToCp h)
    (hros : ∀ α : 𝓞 (P.E s),
      let L := mvLogOf u.val
      let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
      let B (a c : 𝓞 (P.E s)) := L_of (a + c) - L_of a - L_of c
      ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
        constantCoeff h = 1 ∧ (expSubst (B 1 (star α * α) - B α α)).subst Z_T = seriesToCp h) :
    let L := mvLogOf u.val
    let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
    ∀ {r : ℕ} (b : Fin r → 𝓞 (P.E s)) (α : 𝓞 (P.E s)) (ν N_p : ℕ) (m : Fin r → ℤ),
      α * star α - (ν : 𝓞 (P.E s)) = (p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i →
      (expSubst ((2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
        ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • (L_of (b i + 1) - L_of (b i) - L))).subst Z_T ∈
          seriesToCp.range := by
  let L := mvLogOf u.val
  let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
  let B (a c : 𝓞 (P.E s)) := L_of (a + c) - L_of a - L_of c
  have hL₀ : constantCoeff L = 0 := constantCoeff_mvLogOf hu₀
  have hL_of₀ (a : 𝓞 (P.E s)) : constantCoeff (L_of a) = 0 := by
    rw [constantCoeff_rescale_mv, hL₀]
  have hL_one : L_of 1 = L := by
    change rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) L = L
    have h1 : (fun τ : P.Φ s ↦ ιₚ (Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) = 1 := by
      ext τ; simp
    rw [h1, rescale_one]; rfl
  have hL_zero : L_of 0 = 0 := by
    ext d
    change coeff d (rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ ((0 : 𝓞 (P.E s)) : P.E s))) L) = 0
    rw [coeff_rescale]
    by_cases hd0 : d = 0
    · subst hd0; rw [coeff_zero_eq_constantCoeff_apply, hL₀, mul_zero]
    · obtain ⟨τ, hτ⟩ : ∃ τ, d τ ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
      have hprod0 : (d.prod fun σ n ↦ ιₚ (Φ σ ((0 : 𝓞 (P.E s)) : P.E s)) ^ n) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hτ) (by simp [zero_pow hτ])
      rw [hprod0, zero_mul]
  have hB₀ (a c : 𝓞 (P.E s)) : constantCoeff (B a c) = 0 := by
    simp [B, hL_of₀]
  have hB_comm (a c : 𝓞 (P.E s)) : B a c = B c a := by
    simp only [B, add_comm a c]; abel
  have hB_zero_right (a : 𝓞 (P.E s)) : B a 0 = 0 := by
    simp [B, hL_zero]
  have hB_zero_left (a : 𝓞 (P.E s)) : B 0 a = 0 := by
    simp [B, hL_zero]
  have hZ_sub : HasSubst Z_T := hasSubst_of_constantCoeff_zero hZ_T₀
  have hT_sub : HasSubst T := hasSubst_of_constantCoeff_zero hT₀
  -- Additive subgroup predicate `P_int f : constantCoeff f = 0 ∧ (expSubst f).subst Z_T = seriesToCp h` (`h(0)=1`).
  let P_int (f : MvPowerSeries (P.Φ s) ℂ_[p]) : Prop :=
    constantCoeff f = 0 ∧ ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
      constantCoeff h = 1 ∧ (expSubst f).subst Z_T = seriesToCp h
  have hexp0 : expSubst (0 : MvPowerSeries (P.Φ s) ℂ_[p]) = 1 := by
    rw [expSubst, PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one, map_one]
  have hP_zero : P_int 0 := by
    refine ⟨map_zero _, 1, map_one _, ?_⟩
    rw [hexp0, ← coe_substAlgHom hZ_sub, map_one, map_one]
  have hP_add {f g : MvPowerSeries (P.Φ s) ℂ_[p]} (hf : P_int f) (hg : P_int g) : P_int (f + g) := by
    obtain ⟨hf₀, h₁, hh₁₀, hh₁⟩ := hf
    obtain ⟨hg₀, h₂, hh₂₀, hh₂⟩ := hg
    refine ⟨by rw [map_add, hf₀, hg₀, add_zero], h₁ * h₂, by rw [map_mul, hh₁₀, hh₂₀, mul_one], ?_⟩
    rw [New.expSubst_add f hf₀ hg₀, ← coe_substAlgHom hZ_sub, map_mul,
      coe_substAlgHom hZ_sub, hh₁, hh₂, map_mul]
  have hP_neg {f : MvPowerSeries (P.Φ s) ℂ_[p]} (hf : P_int f) : P_int (-f) := by
    obtain ⟨hf₀, h₁, hh₁₀, hh₁⟩ := hf
    have hu_h : IsUnit h₁ := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hh₁₀]; exact isUnit_one)
    refine ⟨by rw [map_neg, hf₀, neg_zero], hu_h.unit⁻¹.val, ?_, ?_⟩
    · have h1 := congrArg constantCoeff (Units.mul_inv hu_h.unit)
      rw [map_mul, map_one, show hu_h.unit.val = h₁ from IsUnit.unit_spec _, hh₁₀, one_mul] at h1
      exact h1
    · have hprod : (expSubst (-f)).subst Z_T * seriesToCp h₁ = 1 := by
        rw [← hh₁, ← coe_substAlgHom hZ_sub, ← map_mul, coe_substAlgHom hZ_sub,
          ← New.expSubst_add (-f) (by rw [map_neg, hf₀, neg_zero]) hf₀, neg_add_cancel, hexp0,
          ← coe_substAlgHom hZ_sub, map_one]
      have hmul := congrArg (· * seriesToCp hu_h.unit⁻¹.val) hprod
      rw [mul_assoc, ← map_mul, show h₁ * hu_h.unit⁻¹.val = (hu_h.unit * hu_h.unit⁻¹).val from rfl,
        mul_inv_cancel, Units.val_one, map_one, mul_one, one_mul] at hmul
      exact hmul
  have hP_sub {f g : MvPowerSeries (P.Φ s) ℂ_[p]} (hf : P_int f) (hg : P_int g) : P_int (f - g) := by
    rw [sub_eq_add_neg]; exact hP_add hf (hP_neg hg)
  have hP_nsmul {f : MvPowerSeries (P.Φ s) ℂ_[p]} (hf : P_int f) (n : ℕ) :
      P_int ((n : ℂ_[p]) • f) := by
    induction n with
    | zero => simpa using hP_zero
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul]; exact hP_add ih hf
  have hP_zsmul {f : MvPowerSeries (P.Φ s) ℂ_[p]} (hf : P_int f) (n : ℤ) :
      P_int ((n : ℂ_[p]) • f) := by
    cases n with
    | ofNat k => simpa using hP_nsmul hf k
    | negSucc k =>
      have hcast : ((Int.negSucc k : ℤ) : ℂ_[p]) • f = -(((k + 1 : ℕ) : ℂ_[p]) • f) := by
        rw [← neg_smul, Int.cast_negSucc]
      rw [hcast]; exact hP_neg (hP_nsmul hf (k + 1))
  have hP_sum {ι : Type} (S : Finset ι) (F : ι → MvPowerSeries (P.Φ s) ℂ_[p])
      (hF : ∀ i ∈ S, P_int (F i)) : P_int (∑ i ∈ S, F i) := by
    induction S using Finset.induction_on with
    | empty => simpa using hP_zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact hP_add (hF i (Finset.mem_insert_self i S))
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
  -- Pullback closure under `a : 𝓞 (P.E s)` via `hend`.
  have hG_zero (a : 𝓞 (P.E s)) (G : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
      (hG : ∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp (G τ)).subst T)
      (τ : P.Φ s) : constantCoeff (G τ) = 0 := by
    apply Subtype.ext; change constantCoeff (seriesToCp (G τ)) = 0
    have h1 := congrArg constantCoeff (hG τ)
    rw [constantCoeff_rescale_mv, hT₀ τ] at h1
    have h2 : constantCoeff ((seriesToCp (G τ)).subst T) = constantCoeff (seriesToCp (G τ)) := by
      have h0 := constantCoeff_subst_eq_zero hT_sub hT₀ (by
        rw [map_sub, constantCoeff_C, sub_self] :
          constantCoeff (seriesToCp (G τ) - C (constantCoeff (seriesToCp (G τ)))) = 0)
      rw [← coe_substAlgHom hT_sub, map_sub, coe_substAlgHom hT_sub, subst_C,
        map_sub, constantCoeff_C, sub_eq_zero] at h0
      exact h0
    exact h2.symm.trans h1.symm
  have hP_rescale (a : 𝓞 (P.E s)) {f : MvPowerSeries (P.Φ s) ℂ_[p]} (hf : P_int f) :
      P_int (rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) f) := by
    obtain ⟨hf₀, h₁, hh₁₀, hh₁⟩ := hf
    choose G hG using hend a
    have hG₀ := hG_zero a G hG
    have hG_sub : HasSubst G := hasSubst_of_constantCoeff_zero hG₀
    refine ⟨by rw [constantCoeff_rescale_mv, hf₀], h₁.subst G, ?_, ?_⟩
    · have h0 := constantCoeff_subst_eq_zero hG_sub hG₀ (by
        rw [map_sub, constantCoeff_C, sub_self] : constantCoeff (h₁ - C (constantCoeff h₁)) = 0)
      rw [← coe_substAlgHom hG_sub, map_sub, coe_substAlgHom hG_sub, subst_C,
        map_sub, constantCoeff_C, sub_eq_zero] at h0
      exact h0.trans hh₁₀
    · have hexp_f : expSubst f = (seriesToCp h₁).subst T := by
        have hsub := congrArg (fun g : MvPowerSeries (P.Φ s) ℂ_[p] ↦ g.subst T) hh₁
        rw [subst_comp_subst_apply hZ_sub hT_sub,
          show (fun τ ↦ (Z_T τ).subst T) = MvPowerSeries.X from funext hZT,
          MvPowerSeries.subst_self, id_eq] at hsub
        exact hsub
      have hres : expSubst (rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) f) =
          (seriesToCp (h₁.subst G)).subst T := by
        rw [← rescale_expSubst _ hf₀, hexp_f, rescale_eq_subst,
          subst_comp_subst_apply hT_sub (HasSubst.smul_X _)]
        have hT_res : (fun τ ↦ (T τ).subst ((fun σ ↦ ιₚ (Φ σ (a : P.E s))) • MvPowerSeries.X)) =
            fun τ ↦ (seriesToCp (G τ)).subst T := funext fun τ ↦ by
          rw [← rescale_eq_subst, hG τ]
        rw [hT_res, ← subst_comp_subst_apply (hG_sub.map _) hT_sub,
          seriesToCp, ← map_subst hG_sub]
      rw [hres, subst_comp_subst_apply hT_sub hZ_sub,
        show (fun τ ↦ (T τ).subst Z_T) = MvPowerSeries.X from funext hTZ,
        MvPowerSeries.subst_self, id_eq]
  -- 1. Cube gives biadditivity: `P_int (B (a + c) d - B a d - B c d)` for ALL `a, c, d : 𝓞 (P.E s)`.
  have hP_biadd (a c d : 𝓞 (P.E s)) : P_int (B (a + c) d - B a d - B c d) := by
    obtain ⟨H_cube, hH_cube⟩ := hcube
    let v : Fin 3 → 𝓞 (P.E s) := ![a, c, d]
    choose G_all hG_all using fun k : Fin 3 ↦ hend (v k)
    have hG_all₀ (k : Fin 3) (τ : P.Φ s) : constantCoeff (G_all k τ) = 0 :=
      hG_zero (v k) (G_all k) (hG_all k) τ
    let φ : Fin 3 × P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p) := fun x ↦ G_all x.1 x.2
    have hφ₀ (x : Fin 3 × P.Φ s) : constantCoeff (φ x) = 0 := hG_all₀ x.1 x.2
    have hφ_sub : HasSubst φ := hasSubst_of_constantCoeff_zero hφ₀
    have hH_cube₀ : constantCoeff H_cube.val = 1 := by
      apply Subtype.ext; change constantCoeff (seriesToCp H_cube.val) = 1
      have h1 : seriesToCp H_cube.val =
          (CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z_T hZ_T₀ u)).val :=
        congrArg Units.val hH_cube
      rw [h1]
      exact CubicalMultiplication.ternaryQuotient_origin Z_T hZ_T₀ u hu₀
    have hH_sub₀ : constantCoeff (H_cube.val.subst φ) = 1 := by
      have h0 := constantCoeff_subst_eq_zero hφ_sub hφ₀ (by
        rw [map_sub, constantCoeff_C, sub_self] : constantCoeff (H_cube.val - C (constantCoeff H_cube.val)) = 0)
      rw [← coe_substAlgHom hφ_sub, map_sub, coe_substAlgHom hφ_sub, subst_C,
        map_sub, constantCoeff_C, sub_eq_zero] at h0
      exact h0.trans hH_cube₀
    -- Evaluate `ternaryQuotient (blockFrame Z_T u)` at `ψ (k, τ) := rescale (Φ(v k)) (T τ)`.
    let ψ : Fin 3 × P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p] :=
      fun x ↦ rescale (fun σ ↦ ιₚ (Φ σ (v x.1 : P.E s))) (T x.2)
    have hψ₀ (x : Fin 3 × P.Φ s) : constantCoeff (ψ x) = 0 := by
      rw [constantCoeff_rescale_mv, hT₀]
    have hψ_sub : HasSubst ψ := hasSubst_of_constantCoeff_zero hψ₀
    have hψ_eq : ψ = fun x ↦ (seriesToCp (φ x)).subst T := funext fun x ↦ hG_all x.1 x.2
    have hface_eval (S : Finset (Fin 3)) :
        Units.map (substAlgHom hψ_sub).toMonoidHom (CubicalMultiplication.blockFrame Z_T hZ_T₀ u S) =
          Units.map (rescale (fun σ ↦ ιₚ (Φ σ ((∑ k ∈ S, v k : 𝓞 (P.E s)) : P.E s)))).toMonoidHom u := by
      apply Units.ext
      change substAlgHom hψ_sub (CubicalMultiplication.blockFrame Z_T hZ_T₀ u S).val =
        rescale (fun σ ↦ ιₚ (Φ σ ((∑ k ∈ S, v k : 𝓞 (P.E s)) : P.E s))) u.val
      rw [CubicalMultiplication.blockFrame_val, substAlgHom_apply,
        subst_comp_subst_apply
          (hasSubst_of_constantCoeff_zero fun τ ↦ by simp [CubicalMultiplication.blockLog, constantCoeff_rename, hZ_T₀])
          hψ_sub,
        rescale_eq_subst]
      congr 1; funext τ
      rw [CubicalMultiplication.blockLog, ← coe_substAlgHom hψ_sub, map_sum]
      have hterm (k : Fin 3) :
          (rename (Prod.mk k) (Z_T τ)).subst ψ = ιₚ (Φ τ (v k : P.E s)) • MvPowerSeries.X τ := by
        rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp (Prod.mk k)) hψ_sub]
        have harg : (fun σ : P.Φ s ↦ ((MvPowerSeries.X ∘ Prod.mk k) σ : MvPowerSeries (Fin 3 × P.Φ s) ℂ_[p]).subst ψ) =
            fun σ ↦ rescale (fun r ↦ ιₚ (Φ r (v k : P.E s))) (T σ) := by
          funext σ; change (MvPowerSeries.X (k, σ)).subst ψ = _; rw [subst_X hψ_sub]
        rw [harg]
        have hcomm : (Z_T τ).subst (fun σ ↦ rescale (fun r ↦ ιₚ (Φ r (v k : P.E s))) (T σ)) =
            rescale (fun r ↦ ιₚ (Φ r (v k : P.E s))) ((Z_T τ).subst T) := by
          rw [rescale_eq_subst, subst_comp_subst_apply hT_sub (HasSubst.smul_X _)]
          congr 1; funext σ; exact rescale_eq_subst _ (T σ)
        have hresX : rescale (fun r ↦ ιₚ (Φ r (v k : P.E s))) (MvPowerSeries.X τ) =
            ιₚ (Φ τ (v k : P.E s)) • MvPowerSeries.X τ := by
          rw [rescale_eq_subst, subst_X (HasSubst.smul_X _)]; rfl
        rw [hcomm, hZT τ, hresX]
      simp_rw [coe_substAlgHom hψ_sub, hterm]
      rw [← Finset.sum_smul, ← map_sum, ← map_sum, ← map_sum (algebraMap (𝓞 (P.E s)) (P.E s))]
      rfl
    have htern_eval :
        (seriesToCp (H_cube.val.subst φ)).subst T =
          expSubst (B (a + c) d - B a d - B c d) := by
      have hlhs : (seriesToCp (H_cube.val.subst φ)).subst T =
          (CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z_T hZ_T₀ u)).val.subst ψ := by
        rw [seriesToCp, map_subst hφ_sub, subst_comp_subst_apply (hφ_sub.map _) hT_sub, ← hψ_eq]
        exact congrArg (fun g : MvPowerSeries (Fin 3 × P.Φ s) ℂ_[p] ↦ g.subst ψ) (congrArg Units.val hH_cube)
      rw [hlhs, ← substAlgHom_apply hψ_sub]
      change (Units.map (substAlgHom hψ_sub).toMonoidHom
        (CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z_T hZ_T₀ u))).val = _
      simp only [CubicalMultiplication.ternaryQuotient, map_div, map_mul, hface_eval]
      have hunit_exp (x : 𝓞 (P.E s)) :
          (Units.map (rescale (fun σ ↦ ιₚ (Φ σ (x : P.E s)))).toMonoidHom u).val = expSubst (L_of x) := by
        change rescale (fun σ ↦ ιₚ (Φ σ (x : P.E s))) u.val = expSubst (rescale _ (mvLogOf u.val))
        rw [← rescale_expSubst _ hL₀, expSubst_mvLogOf hu₀]
      have hdiv_exp (x y : MvPowerSeries (P.Φ s) ℂ_[p]) (hx₀ : constantCoeff x = 0) (hy₀ : constantCoeff y = 0)
          (ux uy : (MvPowerSeries (P.Φ s) ℂ_[p])ˣ) (hux : ux.val = expSubst x) (huy : uy.val = expSubst y) :
          (ux / uy).val = expSubst (x - y) := by
        apply uy.isUnit.mul_left_inj.mp
        calc (ux / uy).val * uy.val = ux.val := congrArg Units.val (div_mul_cancel ux uy)
          _ = expSubst x := hux
          _ = expSubst ((x - y) + y) := by rw [sub_add_cancel]
          _ = expSubst (x - y) * expSubst y := New.expSubst_add _ (by simp [hx₀, hy₀]) hy₀
          _ = expSubst (x - y) * uy.val := by rw [huy]
      have hmul_exp (x y : MvPowerSeries (P.Φ s) ℂ_[p]) (hx₀ : constantCoeff x = 0) (hy₀ : constantCoeff y = 0)
          (ux uy : (MvPowerSeries (P.Φ s) ℂ_[p])ˣ) (hux : ux.val = expSubst x) (huy : uy.val = expSubst y) :
          (ux * uy).val = expSubst (x + y) := by
        change ux.val * uy.val = _
        rw [hux, huy, New.expSubst_add _ hx₀ hy₀]
      have hsum_univ : (∑ k ∈ (Finset.univ : Finset (Fin 3)), v k) = a + c + d := by
        simp [Fin.sum_univ_three, v]
      have hsum0 : (∑ k ∈ ({0} : Finset (Fin 3)), v k) = a := by simp [v]
      have hsum1 : (∑ k ∈ ({1} : Finset (Fin 3)), v k) = c := by simp [v]
      have hsum2 : (∑ k ∈ ({2} : Finset (Fin 3)), v k) = d := by simp [v]
      have hsum01 : (∑ k ∈ ({0, 1} : Finset (Fin 3)), v k) = a + c := by simp [v]
      have hsum02 : (∑ k ∈ ({0, 2} : Finset (Fin 3)), v k) = a + d := by simp [v]
      have hsum12 : (∑ k ∈ ({1, 2} : Finset (Fin 3)), v k) = c + d := by simp [v]
      rw [hsum_univ, hsum0, hsum1, hsum2, hsum01, hsum02, hsum12]
      have hnum := hmul_exp _ _ (by simp [hL_of₀]) (hL_of₀ d) _ _
        (hmul_exp _ _ (by simp [hL_of₀]) (hL_of₀ c) _ _
          (hmul_exp _ _ (hL_of₀ _) (hL_of₀ a) _ _ (hunit_exp (a + c + d)) (hunit_exp a))
          (hunit_exp c))
        (hunit_exp d)
      have hden := hmul_exp _ _ (by simp [hL_of₀]) (hL_of₀ (c + d)) _ _
        (hmul_exp _ _ (hL_of₀ _) (hL_of₀ _) _ _ (hunit_exp (a + c)) (hunit_exp (a + d)))
        (hunit_exp (c + d))
      rw [hdiv_exp _ _ (by simp [hL_of₀]) (by simp [hL_of₀]) _ _ hnum hden]
      congr 1; simp only [B]; abel
    refine ⟨by simp [hB₀], H_cube.val.subst φ, hH_sub₀, ?_⟩
    rw [← htern_eval, subst_comp_subst_apply hT_sub hZ_sub,
      show (fun τ ↦ (T τ).subst Z_T) = MvPowerSeries.X from funext hTZ,
      MvPowerSeries.subst_self, id_eq]
  -- 2. Symmetry + biadditivity give `P_int (B a a - 2 • L_of a)` for ALL `a : 𝓞 (P.E s)`.
  have hP_sym1 : P_int (L_of 1 - L_of (-1)) := ⟨by simp [hL_of₀], hsym⟩
  have hP_sym (a : 𝓞 (P.E s)) : P_int (L_of a - L_of (-a)) := by
    have h := hP_rescale a hP_sym1
    have hres (x : 𝓞 (P.E s)) : rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (L_of x) = L_of (a * x) := by
      ext d; simp only [L_of, coeff_rescale, ← mul_assoc]
      congr 1; rw [← Finsupp.prod_mul]
      refine Finsupp.prod_congr fun σ _ ↦ ?_
      rw [← mul_pow, ← map_mul, ← map_mul]
      rfl
    rw [map_sub, hres 1, hres (-1), mul_one, mul_neg, mul_one] at h
    exact h
  have hP_two (a : 𝓞 (P.E s)) : P_int (B a a - (2 : ℂ_[p]) • L_of a) := by
    have hbi := hP_biadd a (-a) a
    have h0 : a + -a = 0 := add_neg_cancel a
    have hB_neg : B (-a) a = -L_of (-a) - L_of a := by
      simp only [B, neg_add_cancel, hL_zero]; abel
    rw [h0, hB_zero_left, hB_neg] at hbi
    have heq : B a a - (2 : ℂ_[p]) • L_of a = -(0 - B a a - (-L_of (-a) - L_of a)) - (L_of a - L_of (-a)) := by
      rw [two_smul]; abel
    rw [heq]
    exact hP_sub (hP_neg hbi) (hP_sym a)
  -- 3. Additivity of `B 1 (·)` modulo `P_int`!
  have hP_B1_add (x y : 𝓞 (P.E s)) : P_int (B 1 (x + y) - B 1 x - B 1 y) := by
    have h := hP_biadd x y 1
    rwa [hB_comm (x + y) 1, hB_comm x 1, hB_comm y 1] at h
  have hP_B1_neg (x : 𝓞 (P.E s)) : P_int (B 1 (-x) + B 1 x) := by
    have h := hP_B1_add x (-x)
    rw [add_neg_cancel, hB_zero_right] at h
    have heq : B 1 (-x) + B 1 x = -(0 - B 1 x - B 1 (-x)) := by abel
    rw [heq]; exact hP_neg h
  have hP_B1_nsmul (n : ℕ) (x : 𝓞 (P.E s)) : P_int (B 1 ((n : 𝓞 (P.E s)) * x) - (n : ℂ_[p]) • B 1 x) := by
    induction n with
    | zero => simpa [hB_zero_right] using hP_zero
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Nat.cast_succ, add_smul, one_smul]
      have heq : B 1 ((n : 𝓞 (P.E s)) * x + x) - ((n : ℂ_[p]) • B 1 x + B 1 x) =
          (B 1 ((n : 𝓞 (P.E s)) * x + x) - B 1 ((n : 𝓞 (P.E s)) * x) - B 1 x) +
            (B 1 ((n : 𝓞 (P.E s)) * x) - (n : ℂ_[p]) • B 1 x) := by abel
      rw [heq]; exact hP_add (hP_B1_add _ _) ih
  have hP_B1_zsmul (n : ℤ) (x : 𝓞 (P.E s)) : P_int (B 1 ((n : 𝓞 (P.E s)) * x) - (n : ℂ_[p]) • B 1 x) := by
    cases n with
    | ofNat k => simpa using hP_B1_nsmul k x
    | negSucc k =>
      have hcastO : ((Int.negSucc k : ℤ) : 𝓞 (P.E s)) * x = -(((k + 1 : ℕ) : 𝓞 (P.E s)) * x) := by
        rw [← neg_mul, Int.cast_negSucc]
      have hcastC : ((Int.negSucc k : ℤ) : ℂ_[p]) • B 1 x = -(((k + 1 : ℕ) : ℂ_[p]) • B 1 x) := by
        rw [← neg_smul, Int.cast_negSucc]
      rw [hcastO, hcastC]
      have heq : B 1 (-(((k + 1 : ℕ) : 𝓞 (P.E s)) * x)) - -(((k + 1 : ℕ) : ℂ_[p]) • B 1 x) =
          (B 1 (-(((k + 1 : ℕ) : 𝓞 (P.E s)) * x)) + B 1 (((k + 1 : ℕ) : 𝓞 (P.E s)) * x)) -
            (B 1 (((k + 1 : ℕ) : 𝓞 (P.E s)) * x) - ((k + 1 : ℕ) : ℂ_[p]) • B 1 x) := by abel
      rw [heq]; exact hP_sub (hP_B1_neg _) (hP_B1_nsmul (k + 1) x)
  have hP_B1_sum {ι : Type} (S : Finset ι) (F : ι → 𝓞 (P.E s)) :
      P_int (B 1 (∑ i ∈ S, F i) - ∑ i ∈ S, B 1 (F i)) := by
    induction S using Finset.induction_on with
    | empty => simpa [hB_zero_right] using hP_zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have heq' : B 1 (F i + ∑ j ∈ S, F j) - (B 1 (F i) + ∑ j ∈ S, B 1 (F j)) =
          (B 1 (F i + ∑ j ∈ S, F j) - B 1 (F i) - B 1 (∑ j ∈ S, F j)) +
            (B 1 (∑ j ∈ S, F j) - ∑ j ∈ S, B 1 (F j)) := by abel
      rw [heq']; exact hP_add (hP_B1_add _ _) ih
  -- 4. Combine with diagonal Rosati `hros α` for ANY relation `α * star α - ν = p^N_p * ∑ m_i b_i`!
  intro _ _ r b α ν N_p m hrel
  have hstar_eq : star α * α = (ν : 𝓞 (P.E s)) + (p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i := by
    rw [mul_comm, eq_add_of_sub_eq' hrel]
  have hP_ros_α : P_int (B 1 (star α * α) - B α α) := ⟨by simp [hB₀], hros α⟩
  have hP_split : P_int (B 1 (star α * α) - B 1 (ν : 𝓞 (P.E s)) -
      B 1 ((p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i)) := by
    rw [hstar_eq]; exact hP_B1_add _ _
  have hP_nu : P_int (B 1 (ν : 𝓞 (P.E s)) - (ν : ℂ_[p]) • B 1 1) := by
    simpa only [mul_one] using hP_B1_nsmul ν 1
  have hP_pN : P_int (B 1 ((p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i) -
      ((p ^ N_p : ℕ) : ℂ_[p]) • B 1 (∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i)) := by
    simpa only [Nat.cast_pow] using hP_B1_nsmul (p ^ N_p) (∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i)
  have hP_sum_b : P_int (B 1 (∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i) -
      ∑ i : Fin r, (m i : ℂ_[p]) • B 1 (b i)) := by
    have h1 := hP_B1_sum Finset.univ (fun i : Fin r ↦ (m i : 𝓞 (P.E s)) * b i)
    have h2 : P_int (∑ i : Fin r, (B 1 ((m i : 𝓞 (P.E s)) * b i) - (m i : ℂ_[p]) • B 1 (b i))) :=
      hP_sum Finset.univ _ fun i _ ↦ hP_B1_zsmul (m i) (b i)
    rw [Finset.sum_sub_distrib] at h2
    have heq : B 1 (∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i) - ∑ i : Fin r, (m i : ℂ_[p]) • B 1 (b i) =
        (B 1 (∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i) - ∑ i : Fin r, B 1 ((m i : 𝓞 (P.E s)) * b i)) +
          ((∑ i : Fin r, B 1 ((m i : 𝓞 (P.E s)) * b i)) - ∑ i : Fin r, (m i : ℂ_[p]) • B 1 (b i)) := by abel
    rw [heq]; exact hP_add h1 h2
  have hP_pN_sum : P_int (B 1 ((p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i) -
      ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • B 1 (b i)) := by
    have h := hP_add hP_pN (hP_nsmul hP_sum_b (p ^ N_p))
    have hstep (x y z : MvPowerSeries (P.Φ s) ℂ_[p]) (c : ℂ_[p]) :
        x - c • z = (x - c • y) + c • (y - z) := by rw [smul_sub]; abel
    rw [hstep _ (B 1 (∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i))]
    exact h
  have hP_total : P_int ((2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
      ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • (L_of (b i + 1) - L_of (b i) - L)) := by
    have hB_bi (i : Fin r) : L_of (b i + 1) - L_of (b i) - L = B 1 (b i) := by
      simp only [B, add_comm (b i) 1, hL_one]; abel
    simp_rw [hB_bi]
    have h1 := hP_neg (hP_two α)
    have h2 := hP_neg hP_ros_α
    have h3 := hP_split
    have h4 := hP_nu
    have h5 := hP_nsmul (hP_two 1) ν
    have h6 := hP_pN_sum
    have hcomb := hP_add (hP_add (hP_add h1 h2) (hP_add h3 h4)) (hP_add h5 h6)
    have heq :
        (2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
            ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • B 1 (b i) =
          (-(B α α - (2 : ℂ_[p]) • L_of α) + -(B 1 (star α * α) - B α α)) +
            ((B 1 (star α * α) - B 1 (ν : 𝓞 (P.E s)) -
                B 1 ((p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i)) +
              (B 1 (ν : 𝓞 (P.E s)) - (ν : ℂ_[p]) • B 1 1)) +
            ((ν : ℂ_[p]) • (B 1 1 - (2 : ℂ_[p]) • L_of 1) +
              (B 1 ((p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i) -
                ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • B 1 (b i))) := by
      rw [hL_one, smul_sub, smul_sub, smul_comm (2 : ℂ_[p]) (ν : ℂ_[p]) L]
      module
    rw [heq]; exact hcomb
  obtain ⟨-, h_out, -, hh_out⟩ := hP_total
  exact ⟨h_out, hh_out.symm⟩

/-- **Sound, zero-obstruction `cmField_bounds` on the flagship `MarkedPrincipalCMStage`**
(resolving `erh-31` Record 90: ZERO regularity assumed for `M.U` at non-split primes!):
from ANY tangent-normalized affine étale chart `(V, z, t, x)` at `0` on `A = S.principal.group_{𝒪_p}`,
together with:
- `h₀ : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1`,
- ternary cube integrality `hcube` on `Z_T` (the formal inverse of `chartParam z β x`),
- regular algebraic `𝓞 (P.E s)`-endomorphism Picard comparison units `hcomp` on `V`, and
- regular algebraic coordinates `gX` on `V` reading `M.X`,
proves **`M.HasCMCartierBounds hu`** (ALL FOUR CLAUSES `C/END-12..15` of `cmField_bounds`)
for EVERY totally real field `k`, EVERY stage `s`, and EVERY good unramified odd prime `p`
of EVERY residue degree `f_w ≥ 1`! -/
theorem HasCMCartierBounds.of_markedStage_cubical_and_endo
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s M.K)
    (h₀ : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1)
    (t : P.Φ s → ℂ)
    {V : ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (h₁ : ∀ i (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i) =
        coeff d (MvPowerSeries.X i : MvPowerSeries _ ℂ_[p]))
    -- 1. Ternary cube integrality on the formal inverse of `chartParam z β x`.
    (hcube : ∀ (Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
      (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0),
      (∀ τ, (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x τ).subst Z_T = MvPowerSeries.X τ) →
      CubicalMultiplication.HasIntegralCube Z_T hZ_T₀ (M.goodPrimeFrame p))
    -- 2. Regular algebraic `𝓞 (P.E s)`-endomorphism Picard comparison units on per-relation opens
    -- containing `integralZero β` (ZERO `gU` regularity and ZERO fixed-open pole obstruction!).
    {r : ℕ} (b : Fin r → 𝓞 (P.E s))
    (hb_span : ∀ β : 𝓞 (P.E s), star β = β → ∃ m : Fin r → ℤ, β = ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i)
    (hcomp : ∀ (α : 𝓞 (P.E s)) (ν N_p : ℕ) (m : Fin r → ℤ),
      α * star α - (ν : 𝓞 (P.E s)) = (p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i →
      ∃ (W : ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens)
        (g_comp : PointFn ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left),
        LandsIn (integralZero (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
          (New.Parameters.embValRingToValRingCp (p := p))) W ∧
        g_comp.IsRegularOn W ∧
        let u := (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)
        let L := mvLogOf u
        let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
        (g_comp _ x).map ιₚ = expSubst ((2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
          ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • (L_of (b i + 1) - L_of (b i) - L)))
    -- 3. Regular algebraic coordinates on opens containing `integralZero β` reading `M.X`.
    (W_X : P.Φ s → ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens)
    (hW_X : ∀ τ, LandsIn (integralZero (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
      (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → PointFn ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn (W_X τ))
    (hgX_eq : ∀ τ, (M.X τ).map M.K.val.toRingHom = gX τ _ x) :
    M.HasCMCartierBounds hu := by
  let β := New.Parameters.embValRingToValRingCp (p := p)
  obtain ⟨Z_T, G_p, hZ_T₀, hTZ, hZT, hadd, hend, hGp, ⟨hfin_fd, hfin_le⟩, hread⟩ :=
    exists_formalGroup_and_cartier_on_markedStage hu S t hV hz hzero x hx h₁
  have hT₀ (τ : P.Φ s) : constantCoeff (chartParam z β x τ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, h₁ τ 0 (by simp), coeff_zero_X]
  have hres_ker (y : valRingCp p) :
      IsLocalRing.residue (valRingCp p) y = 0 ↔ ‖(y : ℂ_[p])‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one]
    exact ⟨fun hne ↦ lt_of_le_of_ne y.property hne, fun hlt ↦ hlt.ne⟩
  have : FiniteDimensional (IsLocalRing.ResidueField (valRingCp p))
      (MvPowerSeries (P.Φ s) (IsLocalRing.ResidueField (valRingCp p)) ⧸
        Ideal.span (Set.range fun τ ↦ (G_p τ).map (IsLocalRing.residue (valRingCp p)))) := hfin_fd
  refine ERH.CMDieudonne.ThetaModel.HasCMCartierBounds.of_formalGroup_and_kernel_finrank M hp3 h₀
    (chartParam z β x) Z_T hT₀ h₁ hZ_T₀ hTZ hZT hadd hend G_p hGp
    (IsLocalRing.residue (valRingCp p)) hres_ker hfin_le
    (hcube Z_T hZ_T₀ hTZ) b hb_span (fun α ν N_p m hrel ↦ ?_) (fun τ ↦ ?_)
  · obtain ⟨W, g_comp, hW, hg_reg, hg_eq⟩ := hcomp α ν N_p m hrel
    obtain ⟨h, hh, -⟩ := hread W hW g_comp hg_reg
    exact ⟨h, hh.symm.trans (congrArg (·.subst Z_T) hg_eq)⟩
  · obtain ⟨h, hh, -⟩ := hread (W_X τ) (hW_X τ) (gX τ) (hgX_reg τ)
    refine ⟨h, ?_⟩
    rw [← hh, ← hgX_eq τ, MvPowerSeries.map_map]

/-- Pure ring/scheme factorization matching `cubeLogPullback Z_T` on one `Fin 3` factor with
`seriesToCp` on the corresponding integral formal point `J`. -/
private theorem cubeLogPullback_comp_rename_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {X : Scheme.{0}}
    (T₀ Z_T : ι → MvPowerSeries ι ℂ_[p])
    (hT₀ : ∀ τ, constantCoeff (T₀ τ) = 0)
    (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0)
    (hTZ : ∀ τ, (T₀ τ).subst Z_T = MvPowerSeries.X τ)
    (x : Spec (CommRingCat.of (MvPowerSeries ι ℂ)) ⟶ X)
    (J : Spec (CommRingCat.of (MvPowerSeries ι (valRingCp p))) ⟶ X)
    (hcmp : specMap (MvPowerSeries.map (σ := ι) (ιₚ (p := p))) ≫ x =
      specMap (coordinatePullback T₀ hT₀) ≫ J)
    (a : Fin 3) :
    specMap (cubeLogPullback Z_T hZ_T₀) ≫ specMap (MvPowerSeries.rename (Prod.mk a)).toRingHom ≫ x =
      specMap seriesToCp ≫ specMap (MvPowerSeries.rename (Prod.mk a)).toRingHom ≫ J := by
  have hspec_comp {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]
      (f : R₁ →+* R₂) (g : R₂ →+* R₃) :
      specMap (g.comp f) = specMap g ≫ specMap f :=
    Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
  let rC : MvPowerSeries ι ℂ →+* MvPowerSeries (Fin 3 × ι) ℂ :=
    (MvPowerSeries.rename (Prod.mk a)).toRingHom
  let rZ : MvPowerSeries ι (valRingCp p) →+* MvPowerSeries (Fin 3 × ι) (valRingCp p) :=
    (MvPowerSeries.rename (Prod.mk a)).toRingHom
  let rCp : MvPowerSeries ι ℂ_[p] →+* MvPowerSeries (Fin 3 × ι) ℂ_[p] :=
    (MvPowerSeries.rename (Prod.mk a)).toRingHom
  let subZ : MvPowerSeries ι ℂ_[p] →+* MvPowerSeries ι ℂ_[p] :=
    (substAlgHom (hasSubst_of_constantCoeff_zero hZ_T₀)).toRingHom
  have hring_L : (cubeLogPullback Z_T hZ_T₀).comp rC =
      (rCp.comp subZ).comp (MvPowerSeries.map ιₚ) :=
    RingHom.ext fun f ↦ by
      simp only [RingHom.comp_apply, rC, rCp, subZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substAlgHom_apply]
      exact cubeLogPullback_rename Z_T hZ_T₀ a f
  have hring_R : subZ.comp (coordinatePullback T₀ hT₀) = seriesToCp :=
    RingHom.ext fun f ↦ by
      simp only [RingHom.comp_apply, subZ, coordinatePullback, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, substAlgHom_apply]
      refine (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
        (hasSubst_of_constantCoeff_zero hZ_T₀) (seriesToCp f)).trans ?_
      rw [show (fun τ ↦ (T₀ τ).subst Z_T) = MvPowerSeries.X from funext hTZ,
        MvPowerSeries.subst_self, id_eq]
  have hring_ser : (seriesToCp (p := p) (σ := Fin 3 × ι)).comp rZ =
      rCp.comp (seriesToCp (p := p) (σ := ι)) := by
    ext f; simp [seriesToCp, rZ, rCp, MvPowerSeries.rename_map]
  calc specMap (cubeLogPullback Z_T hZ_T₀) ≫ specMap rC ≫ x
      = specMap ((cubeLogPullback Z_T hZ_T₀).comp rC) ≫ x := by
          rw [← Category.assoc, hspec_comp]
    _ = specMap rCp ≫ specMap subZ ≫ (specMap (MvPowerSeries.map ιₚ) ≫ x) := by
          rw [hring_L, hspec_comp, hspec_comp]
          simp only [Category.assoc]
    _ = specMap rCp ≫ specMap (subZ.comp (coordinatePullback T₀ hT₀)) ≫ J := by
          rw [hcmp, hspec_comp]
          simp only [Category.assoc]
    _ = specMap seriesToCp ≫ specMap rZ ≫ J := by
          rw [hring_R, ← Category.assoc, ← hspec_comp, ← hring_ser, hspec_comp, Category.assoc]

/-- **Canonical matched triple point `(q, t₃)` on `G.group ⊗ (G.group ⊗ G.group)` constructed from
the single-copy affine étale chart `(V, z, t, x)` on `A = S.principal.group_{𝒪_p}`:**
eliminates ALL six triple-point hypotheses `(q, hq, hqj, t₃, ht₃, hmatch)` and `hi₀`! -/
theorem exists_matchedTriplePoint_of_etaleChart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    {V : ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (integralZero (A := (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀)) :
    let G := S.principal.model par
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
      (M := G) S.uniformisation S.lattice S.principal.isSection (powers.signedDivisor S.lattice par)
    let A_lin : (P.Φ s → ℂ) →ₗ[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
      { toFun := fun v j ↦ t j.1 * v j.1
        map_add' := fun v w ↦ by ext j; simp [mul_add]
        map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
    LandsIn (C_sc.point 0) (G.line.opens i₀) ∧
    ∃ (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) ℂ)) ⟶ (G.group ⊗ (G.group ⊗ G.group)).left)
      (t₃ : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) (valRingCp p))) ⟶ (G.group ⊗ (G.group ⊗ G.group)).left),
      ReadsMarkedGerms (C_sc.cubePoint A_lin) 1 q ∧
      LandsIn q (G.tripleLine.opens (diagonalCubeIndex i₀)) ∧
      LandsIn t₃ (G.tripleLine.opens (diagonalCubeIndex i₀)) ∧
      ∀ (Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
        (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0),
        (∀ τ, (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x τ).subst Z_T = MvPowerSeries.X τ) →
        specMap (cubeLogPullback Z_T hZ_T₀) ≫ q = specMap seriesToCp ≫ t₃ := by
  let D₀ := S.principal
  let G := D₀.model par
  let : ModuleObj ℤ D₀.group := New.instModuleObjInt
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D₀.group
  let U := principalCartierUniformisation D₀ S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let π_int : A.left ⟶ G.group.left :=
    ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).left
  let α_K : 𝓞 K →+* embValRing (p := p) :=
    (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict embValRing.toSubring
      (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom))
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
    (M := G) S.uniformisation S.lattice D₀.isSection (powers.signedDivisor S.lattice par)
  let A_lin : (P.Φ s → ℂ) →ₗ[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
    { toFun := fun v j ↦ t j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  -- Step 1: Identify `atGeneric U.expMap (t * w) ≫ π_int = C_sc.point (A_lin w)`.
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K.val.toRingHom p) (A := D₀.group)
  obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase K.val.toRingHom p = complexBase K.val.toRingHom)
  have hpt_eq (w : P.Φ s → ℂ) : atGeneric U.expMap (t * w) ≫ π_int = C_sc.point (A_lin w) := by
    rw [principalCartierUniformisation_generic D₀ S.uniformisation hj_fc, Category.assoc]
    change (S.uniformisation.expMap fun i ↦ (t * w) i.1).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).left) = _
    rw [hj_fc]
    rfl
  -- Step 2: Derive `hi₀ : LandsIn (C_sc.point 0) (G.line.opens i₀)` from `hi₀_int`.
  have hi₀ : LandsIn (C_sc.point 0) (G.line.opens i₀) := by
    have h0_eq : C_sc.point 0 = atGeneric U.expMap 0 ≫ π_int := by
      have h := hpt_eq 0; simpa only [mul_zero, map_zero] using h.symm
    have hspec_eq : specMap (ιₚ (p := p)) ≫ C_sc.point 0 =
        specMap (valRingCp p).subtype ≫ (integralZero (A := A) β ≫ π_int) := by
      rw [h0_eq, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [atGeneric_expMap_zero, integralZero, ← Category.assoc, ← Category.assoc]
      congr 1
      change Spec.map (CommRingCat.ofHom (ιₚ (p := p))) ≫ Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) =
        Spec.map (CommRingCat.ofHom (valRingCp p).subtype) ≫ Spec.map (CommRingCat.ofHom β)
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (hβ a).symm))
    have hlands_cp : LandsIn (specMap (ιₚ (p := p)) ≫ C_sc.point 0) (G.line.opens i₀) :=
      hspec_eq ▸ hi₀_int.comp _
    rw [landsIn_iff_mem] at hlands_cp ⊢
    have hpt : (specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p]) = IsLocalRing.closedPoint ℂ :=
      Subsingleton.elim _ _
    change (C_sc.point 0) ((specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p])) ∈ G.line.opens i₀ at hlands_cp
    rwa [hpt] at hlands_cp
  -- Step 3: Build the integral formal point `J` on `A` and the triple formal points `(q, t₃)` on `G.group^(⊗3)`.
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨J, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (hzero.comp _)
  obtain ⟨hT₀, hcmp⟩ := exists_compare_chartParam (U := U) (t := t) hV hz hzero hβ hx hJb hJV hJz hJ₀
  let rC (a : Fin 3) : MvPowerSeries (P.Φ s) ℂ →+* MvPowerSeries (Fin 3 × P.Φ s) ℂ :=
    (MvPowerSeries.rename (Prod.mk a)).toRingHom
  let rZ (a : Fin 3) : MvPowerSeries (P.Φ s) (valRingCp p) →+* MvPowerSeries (Fin 3 × P.Φ s) (valRingCp p) :=
    (MvPowerSeries.rename (Prod.mk a)).toRingHom
  have hx_hom : x ≫ π_int ≫ G.group.hom =
      specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) := by
    have h1 : x ≫ A.hom = specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) := by
      have hx_comp := hx.comp_hom A.hom
      have hconst (w : P.Φ s → ℂ) :
          atGeneric U.expMap (t * w) ≫ A.hom = ValuativeArc.genericPt (O := embValRing (p := p)) :=
        Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap (t * w))
      have htriv : IsTaylorPoint (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t * w) ≫ A.hom)
          (specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ))) := by
        intro U' hU'
        refine ⟨?_, fun g hg v ↦ ?_⟩
        · apply New.MarkedFrame.landsIn_of_constantCoeff
          have hc : specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := ℂ)) ≫
              specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) =
              ValuativeArc.genericPt (O := embValRing (p := p)) := by
            change Spec.map _ ≫ Spec.map _ = Spec.map _
            rw [← Spec.map_comp]
            exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp))
          rw [hc]; exact (hconst 0) ▸ hU'
        · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.C (σ := P.Φ s) (R := ℂ)))
            (ValuativeArc.genericPt (O := embValRing (p := p))) ((hconst 0) ▸ hU')
          have heq_m : specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) =
              specMap (MvPowerSeries.C (σ := P.Φ s) (R := ℂ)) ≫ ValuativeArc.genericPt (O := embValRing (p := p)) := by
            change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp]; rfl
          rw [heq_m, h1]
          simp_rw [hconst]
          change alongLine v (MvPowerSeries.C _) = taylorAtZero (fun _ ↦ _)
          rw [taylorAtZero_const]
          simp [alongLine, rescale_eq_subst, subst_C]
          rfl
      exact hx_comp.unique htriv
    have hsq : π_int ≫ G.group.hom = A.hom ≫ integralBase K.val.toRingHom p :=
      ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).w
    rw [hsq, ← Category.assoc, h1]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ rfl))
  have hJ_hom : J ≫ π_int ≫ G.group.hom =
      specMap ((MvPowerSeries.C (σ := P.Φ s) (R := valRingCp p)).comp (β.comp α_K)) := by
    have hsq : π_int ≫ G.group.hom = A.hom ≫ integralBase K.val.toRingHom p :=
      ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).w
    rw [hsq, ← Category.assoc, hJb]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ rfl))
  have hq_compat (a b : Fin 3) :
      (specMap (rC a) ≫ x ≫ π_int) ≫ G.group.hom = (specMap (rC b) ≫ x ≫ π_int) ≫ G.group.hom := by
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hx_hom]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y ↦ by simp [rC]))
  have ht_compat (a b : Fin 3) :
      (specMap (rZ a) ≫ J ≫ π_int) ≫ G.group.hom = (specMap (rZ b) ≫ J ≫ π_int) ≫ G.group.hom := by
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hJ_hom]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y ↦ by simp [rZ]))
  let q₁₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) ℂ)) ⟶ (G.group ⊗ G.group).left :=
    Limits.pullback.lift (specMap (rC 1) ≫ x ≫ π_int) (specMap (rC 2) ≫ x ≫ π_int) (hq_compat 1 2)
  have hq012 : (specMap (rC 0) ≫ x ≫ π_int) ≫ G.group.hom = q₁₂ ≫ (G.group ⊗ G.group).hom := by
    change _ = Limits.pullback.lift (specMap (rC 1) ≫ x ≫ π_int) (specMap (rC 2) ≫ x ≫ π_int) (hq_compat 1 2) ≫
      Limits.pullback.fst G.group.hom G.group.hom ≫ G.group.hom
    rw [← Category.assoc (Limits.pullback.lift _ _ _), Limits.pullback.lift_fst]
    exact hq_compat 0 1
  let q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) ℂ)) ⟶ (G.group ⊗ (G.group ⊗ G.group)).left :=
    Limits.pullback.lift (specMap (rC 0) ≫ x ≫ π_int) q₁₂ hq012
  let t₁₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) (valRingCp p))) ⟶ (G.group ⊗ G.group).left :=
    Limits.pullback.lift (specMap (rZ 1) ≫ J ≫ π_int) (specMap (rZ 2) ≫ J ≫ π_int) (ht_compat 1 2)
  have ht012 : (specMap (rZ 0) ≫ J ≫ π_int) ≫ G.group.hom = t₁₂ ≫ (G.group ⊗ G.group).hom := by
    change _ = Limits.pullback.lift (specMap (rZ 1) ≫ J ≫ π_int) (specMap (rZ 2) ≫ J ≫ π_int) (ht_compat 1 2) ≫
      Limits.pullback.fst G.group.hom G.group.hom ≫ G.group.hom
    rw [← Category.assoc (Limits.pullback.lift _ _ _), Limits.pullback.lift_fst]
    exact ht_compat 0 1
  let t₃ : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) (valRingCp p))) ⟶ (G.group ⊗ (G.group ⊗ G.group)).left :=
    Limits.pullback.lift (specMap (rZ 0) ≫ J ≫ π_int) t₁₂ ht012
  -- Step 4: Prove `IsTaylorPoint (C_sc.cubePoint A_lin) q` via `exists_isTaylorPoint` + `IsTaylorPoint.unique` + `pullback.hom_ext`.
  have hcube_hol : HolomorphicAt (C_sc.cubePoint A_lin) 0 := by
    let lin₃ : (Fin 3 × P.Φ s → ℂ) →L[ℂ] (Fin 3 → InfinitePlace (P.E s) × Unit → ℂ) :=
      ContinuousLinearMap.pi fun a ↦
        A_lin.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun τ ↦ ContinuousLinearMap.proj (R := ℂ) (a, τ))
    have hfun : C_sc.cubePoint A_lin = fun v ↦ (C_sc.lift₃ (lin₃ v)).left := rfl
    rw [hfun]
    have h0 : lin₃ 0 = 0 := map_zero lin₃
    have hhol0 : HolomorphicAt (fun w ↦ (C_sc.lift₃ w).left) (lin₃ 0) := by
      rw [h0]; exact C_sc.holomorphic_lift₃ 0
    exact hhol0.comp (lin₃.analyticAt 0)
  obtain ⟨q', hq'⟩ := exists_isTaylorPoint (C_sc.cubePoint A_lin) hcube_hol
  have hproj_taylor (a : Fin 3) :
      IsTaylorPoint (fun v : Fin 3 × P.Φ s → ℂ ↦ C_sc.point (A_lin fun τ ↦ v (a, τ)))
        (specMap (rC a) ≫ x ≫ π_int) := by
    have hxπ : IsTaylorPoint (fun w : P.Φ s → ℂ ↦ C_sc.point (A_lin w)) (x ≫ π_int) := by
      have h1 := hx.comp_hom π_int
      have hfn : (fun w ↦ atGeneric U.expMap (t * w) ≫ π_int) = fun w ↦ C_sc.point (A_lin w) :=
        funext hpt_eq
      rwa [hfn] at h1
    intro W hW
    have h0W : LandsIn (C_sc.point (A_lin 0)) W := hW
    obtain ⟨hxW, hxRead⟩ := hxπ h0W
    refine ⟨hxW.comp _, fun g hg v ↦ ?_⟩
    rw [hg (CommRingCat.ofHom (rC a)) (x ≫ π_int) hxW]
    have halong : alongLine v (rC a (g _ (x ≫ π_int))) = alongLine (fun τ ↦ v (a, τ)) (g _ (x ≫ π_int)) := by
      rw [alongLine_eq_subst, alongLine_eq_subst]
      change ((MvPowerSeries.rename (Prod.mk a)) (g _ (x ≫ π_int))).subst _ = _
      rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp (Prod.mk a))
        (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries])]
      congr 1; funext τ; rw [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries])]
    change alongLine v (rC a (g _ (x ≫ π_int))) = _
    rw [halong, hxRead g hg (fun τ ↦ v (a, τ))]
    rfl
  have hq_eq : q' = q := by
    have hproj_eq (a : Fin 3) : q' ≫ (proj₃ G a).left = specMap (rC a) ≫ x ≫ π_int := by
      have h1 := hq'.comp_hom (proj₃ G a).left
      have h2 : (fun v ↦ C_sc.cubePoint A_lin v ≫ (proj₃ G a).left) =
          fun v ↦ C_sc.point (A_lin fun τ ↦ v (a, τ)) := by
        funext v
        change (C_sc.lift₃ (fun j ↦ A_lin fun τ ↦ v (j, τ)) ≫ proj₃ G a).left = _
        have hlp : C_sc.lift₃ (fun j ↦ A_lin fun τ ↦ v (j, τ)) ≫ proj₃ G a =
            C_sc.expMap (A_lin fun τ ↦ v (a, τ)) := by
          fin_cases a <;> simp [SignedCharts.lift₃, proj₃]
        rw [hlp]
      rw [h2] at h1
      exact h1.unique (hproj_taylor a)
    apply Limits.pullback.hom_ext
    · rw [Limits.pullback.lift_fst]; exact hproj_eq 0
    · rw [Limits.pullback.lift_snd]
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, Category.assoc]; exact hproj_eq 1
      · rw [Limits.pullback.lift_snd, Category.assoc]; exact hproj_eq 2
  have hq_taylor : IsTaylorPoint (C_sc.cubePoint A_lin) q := hq_eq ▸ hq'
  have hq_reads : ReadsMarkedGerms (C_sc.cubePoint A_lin) 1 q := by
    intro W g hg h0 _ v
    simpa only [one_mul] using (hq_taylor h0).2 g hg v
  -- Step 5: `hqj` and `ht₃` (landing in `tripleLine.opens (diagonalCubeIndex i₀)`).
  have hqj : LandsIn q (G.tripleLine.opens (diagonalCubeIndex i₀)) := by
    have h0_eq : C_sc.cubePoint A_lin 0 = (C_sc.lift₃ 0).left := by
      change (C_sc.lift₃ fun _ ↦ A_lin 0).left = _; rw [map_zero]; rfl
    exact (hq_taylor (h0_eq.symm ▸ C_sc.lands_diagonal_zero i₀ hi₀)).1
  have ht₃ : LandsIn t₃ (G.tripleLine.opens (diagonalCubeIndex i₀)) := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    let z₀ : Spec (CommRingCat.of (valRingCp p)) ⟶ (G.group ⊗ (G.group ⊗ G.group)).left :=
      specMap (MvPowerSeries.constantCoeff (σ := Fin 3 × P.Φ s) (R := valRingCp p)) ≫ t₃
    have hz₀_proj (a : Fin 3) : z₀ ≫ (proj₃ G a).left = integralZero (A := A) β ≫ π_int := by
      have ht_a : t₃ ≫ (proj₃ G a).left = specMap (rZ a) ≫ J ≫ π_int := by
        fin_cases a
        · exact Limits.pullback.lift_fst _ _ _
        · change (t₃ ≫ Limits.pullback.snd _ _) ≫ Limits.pullback.fst _ _ = _
          rw [Limits.pullback.lift_snd, Limits.pullback.lift_fst]
        · change (t₃ ≫ Limits.pullback.snd _ _) ≫ Limits.pullback.snd _ _ = _
          rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]
      rw [show z₀ = specMap (MvPowerSeries.constantCoeff (σ := Fin 3 × P.Φ s) (R := valRingCp p)) ≫ t₃ from rfl,
        Category.assoc, ht_a, ← Category.assoc, ← Category.assoc]
      have hcc : specMap (MvPowerSeries.constantCoeff (σ := Fin 3 × P.Φ s) (R := valRingCp p)) ≫ specMap (rZ a) =
          specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := valRingCp p)) := by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f ↦ constantCoeff_rename _ f))
      rw [hcc, hJ₀]
    let b_int : Spec (CommRingCat.of (valRingCp p)) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
      specMap (β.comp α_K)
    have hz₀_over : z₀ ≫ (G.group ⊗ (G.group ⊗ G.group)).hom = b_int := by
      have h1 : (G.group ⊗ (G.group ⊗ G.group)).hom = (proj₃ G 0).left ≫ G.group.hom := (proj₃ G 0).w.symm
      rw [h1, ← Category.assoc, hz₀_proj 0, Category.assoc]
      have hsq : π_int ≫ G.group.hom = A.hom ≫ integralBase K.val.toRingHom p :=
        ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).w
      rw [hsq, ← Category.assoc, base0]
      change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]; rfl
    let z₀_ov : Over.mk b_int ⟶ G.group ⊗ (G.group ⊗ G.group) := Over.homMk z₀ hz₀_over
    have hz₀_proj_ov (a : Fin 3) : z₀_ov ≫ proj₃ G a = (0 : Over.mk b_int ⟶ G.group) := by
      apply Over.OverMorphism.ext
      change z₀ ≫ (proj₃ G a).left = b_int ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.group).left
      rw [hz₀_proj a, integralZero, Category.assoc]
      have hzero_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ π_int =
          integralBase K.val.toRingHom p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.group).left := by
        have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ D₀.group)
        rw [map_zero] at h
        exact h
      rw [hzero_pi, ← Category.assoc]
      congr 1; change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]; rfl
    have hzero_eq : (0 : Over.mk b_int ⟶ G.group).left = integralZero (A := A) β ≫ π_int := by
      rw [← hz₀_proj 0]; exact congrArg CommaMorphism.left (hz₀_proj_ov 0).symm
    exact landsIn_tripleLine_diagonal_of_zero z₀_ov hz₀_proj_ov i₀ (hzero_eq.symm ▸ hi₀_int)
  -- Step 6: Prove `hmatch` for ANY formal right inverse `Z_T` of `chartParam z β x`.
  refine ⟨hi₀, q, t₃, hq_reads, hqj, ht₃, fun Z_T hZ_T₀ hTZ ↦ ?_⟩
  have hcomp_a (a : Fin 3) :
      specMap (cubeLogPullback Z_T hZ_T₀) ≫ specMap (rC a) ≫ x ≫ π_int =
        specMap seriesToCp ≫ specMap (rZ a) ≫ J ≫ π_int := by
    have h := cubeLogPullback_comp_rename_eq (chartParam z β x) Z_T hT₀ hZ_T₀ hTZ x J hcmp a
    simpa only [Category.assoc] using congrArg (· ≫ π_int) h
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]; exact hcomp_a 0
  · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst]; exact hcomp_a 1
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]; exact hcomp_a 2

/-- **Symmetry and diagonal Rosati integral-unit readings on the flagship `MarkedPrincipalCMStage`:**
from `par`, `powers`, an affine étale chart `(V, z, t, x)` at `0` on `A = S.principal.group_{𝒪_p}`,
and a chart `i₀` covering `integralZero β ≫ π_int` on which `uC` reads `SignedCharts.basis`,
proves BOTH:
- `hsym : (expSubst (L_of 1 - L_of (-1))).subst Z_T = seriesToCp h_sym` (`h_sym(0) = 1`), AND
- `hros : ∀ α : 𝓞 (P.E s), (expSubst (B 1 (star α * α) - B α α)).subst Z_T = seriesToCp h_ros` (`h_ros(0) = 1`),
for ANY `Z_T` satisfying `hread` (e.g. from `exists_formalGroup_and_cartier_of_gl_etaleChart`),
using `exists_symmetryFrame`, `SignedCharts.symmetryFrame_taylor`, `exists_rosatiDiagFrame`,
`SignedCharts.rosatiDiagFrame_taylor`, and `PrincipalThetaModel.rosati_of_markedThetaPowers`! -/
theorem exists_sym_and_rosati_of_markedStage
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (integralZero (A := (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (uC : (MvPowerSeries (P.Φ s) ℂ)ˣ)
    (hU : ∀ v, alongLine v uC.val =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (t j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0)
    (hread :
      let A := (Over.pullback (integralBase K.val.toRingHom p)).obj S.principal.group
      let β := New.Parameters.embValRingToValRingCp (p := p)
      ∀ (W : A.left.Opens), LandsIn (integralZero (A := A) β) W →
        ∀ (g : PointFn A.left), g.IsRegularOn W →
        ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
          ((g _ x).map ιₚ).subst Z_T = seriesToCp h ∧
            constantCoeff h = g _ (integralZero (A := A) β)) :
    let u := Units.map (MvPowerSeries.map ιₚ).toMonoidHom uC
    let L := mvLogOf u.val
    let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
    let B (a c : 𝓞 (P.E s)) := L_of (a + c) - L_of a - L_of c
    constantCoeff u.val = 1 ∧
    (∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
      constantCoeff h = 1 ∧ (expSubst (L_of 1 - L_of (-1))).subst Z_T = seriesToCp h) ∧
    (∀ α : 𝓞 (P.E s), ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
      constantCoeff h = 1 ∧ (expSubst (B 1 (star α * α) - B α α)).subst Z_T = seriesToCp h) := by
  let D₀ := S.principal
  let G := D₀.model par
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D₀.group
  let U := principalCartierUniformisation D₀ S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let π_int : A.left ⟶ G.group.left :=
    ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).left
  let α_K : 𝓞 K →+* embValRing (p := p) :=
    (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict embValRing.toSubring
      (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom))
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
    (M := G) S.uniformisation S.lattice D₀.isSection (powers.signedDivisor S.lattice par)
  let A_lin : (P.Φ s → ℂ) →ₗ[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
    { toFun := fun v j ↦ t j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  have hA_cm (a : P.E s) (v : P.Φ s → ℂ) :
      cmDiag a (A_lin v) = A_lin (fun τ ↦ Φ τ a * v τ) := by
    ext j; simp [cmDiag_apply, A_lin, mul_left_comm]
  let : ModuleObj ℤ D₀.group := New.instModuleObjInt
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K.val.toRingHom p) (A := D₀.group)
  have hzero_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ π_int =
      integralBase K.val.toRingHom p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.group).left := by
    have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ D₀.group)
    rw [map_zero] at h
    exact h
  obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase K.val.toRingHom p = complexBase K.val.toRingHom)
  let instCM_D : ModuleObj (𝓞 (P.E s)) D₀.group := S.action
  let instCM_G : ModuleObj (𝓞 (P.E s)) G.group := S.action
  have hpt_eq (w : P.Φ s → ℂ) : atGeneric U.expMap (t * w) ≫ π_int = C_sc.point (A_lin w) := by
    rw [principalCartierUniformisation_generic D₀ S.uniformisation hj_fc, Category.assoc]
    change (S.uniformisation.expMap fun i ↦ (t * w) i.1).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).left) = _
    rw [hj_fc]; rfl
  have hi₀ : LandsIn (C_sc.point 0) (G.line.opens i₀) := by
    have h0_eq : C_sc.point 0 = atGeneric U.expMap 0 ≫ π_int := by
      have h := hpt_eq 0; simpa only [mul_zero, map_zero] using h.symm
    have hspec_eq : specMap (ιₚ (p := p)) ≫ C_sc.point 0 =
        specMap (valRingCp p).subtype ≫ (integralZero (A := A) β ≫ π_int) := by
      rw [h0_eq, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [atGeneric_expMap_zero, integralZero, ← Category.assoc, ← Category.assoc]
      congr 1
      change Spec.map (CommRingCat.ofHom (ιₚ (p := p))) ≫ Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) =
        Spec.map (CommRingCat.ofHom (valRingCp p).subtype) ≫ Spec.map (CommRingCat.ofHom β)
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (hβ a).symm))
    have hlands_cp : LandsIn (specMap (ιₚ (p := p)) ≫ C_sc.point 0) (G.line.opens i₀) :=
      hspec_eq ▸ hi₀_int.comp _
    rw [landsIn_iff_mem] at hlands_cp ⊢
    have hpt : (specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p]) = IsLocalRing.closedPoint ℂ :=
      Subsingleton.elim _ _
    change (C_sc.point 0) ((specMap (ιₚ (p := p))) (IsLocalRing.closedPoint ℂ_[p])) ∈ G.line.opens i₀ at hlands_cp
    rwa [hpt] at hlands_cp
  have hU' : ∀ v, alongLine v uC.val = taylorAtZero (fun c : ℂ ↦ C_sc.basis (c • A_lin v) i₀ / C_sc.basis 0 i₀) := hU
  have huC₀ : constantCoeff uC.val = 1 := by
    have h2 : PowerSeries.constantCoeff (alongLine (0 : P.Φ s → ℂ) uC.val) = constantCoeff uC.val := by
      simp [alongLine, PowerSeries.constantCoeff]
    have he' := congrArg PowerSeries.constantCoeff (hU' 0)
    rw [h2] at he'; simp only [map_zero, smul_zero] at he'
    have hnz : C_sc.basis 0 i₀ ≠ 0 := C_sc.nonzero 0 i₀ hi₀
    rw [he']
    change PowerSeries.constantCoeff (taylorAtZero (fun _ : ℂ ↦ C_sc.basis 0 i₀ / C_sc.basis 0 i₀)) = 1
    rw [div_self hnz, taylorAtZero_const, PowerSeries.constantCoeff_C]
  let u := Units.map (MvPowerSeries.map ιₚ).toMonoidHom uC
  have hu₀ : constantCoeff u.val = 1 := by
    change constantCoeff ((MvPowerSeries.map ιₚ) uC.val) = 1
    rw [constantCoeff_map, huC₀, map_one]
  let L := mvLogOf u.val
  let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
  let B (a c : 𝓞 (P.E s)) := L_of (a + c) - L_of a - L_of c
  have hL₀ : constantCoeff L = 0 := constantCoeff_mvLogOf hu₀
  have hL_of₀ (a : 𝓞 (P.E s)) : constantCoeff (L_of a) = 0 := by
    rw [constantCoeff_rescale_mv, hL₀]
  have hL_one : L_of 1 = L := by
    change rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) L = L
    have h1 : (fun τ : P.Φ s ↦ ιₚ (Φ τ ((1 : 𝓞 (P.E s)) : P.E s))) = 1 := by ext τ; simp
    rw [h1, rescale_one]; rfl
  have hZ_sub : HasSubst Z_T := hasSubst_of_constantCoeff_zero hZ_T₀
  -- `x ≫ π_int` reads marked germs along `C_sc.point ∘ A_lin`.
  have hxπ : IsTaylorPoint (fun w : P.Φ s → ℂ ↦ C_sc.point (A_lin w)) (x ≫ π_int) := by
    have h1 := hx.comp_hom π_int
    have hfn : (fun w ↦ atGeneric U.expMap (t * w) ≫ π_int) = fun w ↦ C_sc.point (A_lin w) :=
      funext hpt_eq
    rwa [hfn] at h1
  have hq_reads : ReadsMarkedGerms (fun w ↦ C_sc.point (A_lin w)) 1 (x ≫ π_int) := by
    intro W g hg h0 _ v
    simpa only [one_mul] using (hxπ h0).2 g hg v
  -- Zero section on `G.group` matching `integralZero β ≫ π_int` is fixed by every endomorphism `a • 𝟙 G.group` and `-𝟙 G.group`.
  let b_int : Spec (CommRingCat.of (valRingCp p)) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap (β.comp α_K)
  have hzero_eq : (integralZero (A := A) β ≫ π_int) =
      (0 : Over.mk b_int ⟶ G.group).left := by
    rw [integralZero, Category.assoc, hzero_pi, ← Category.assoc]
    change (Spec.map _ ≫ Spec.map _) ≫ _ = b_int ≫ _
    rw [← Spec.map_comp]; rfl
  have hzero_neg : (integralZero (A := A) β ≫ π_int) ≫ (-𝟙 G.group).left =
      integralZero (A := A) β ≫ π_int := by
    rw [hzero_eq, ← Over.comp_left, AddMonObj.zero_comp]
  have hzero_smul (a : 𝓞 (P.E s)) : (integralZero (A := A) β ≫ π_int) ≫ (a • 𝟙 G.group).left =
      integralZero (A := A) β ≫ π_int := by
    rw [hzero_eq, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero]
  -- Helper: from ANY line-bundle frame `f` on `G.group`, open index `j` covering `integralZero β ≫ π_int`,
  -- and Taylor reading `f j _ (x ≫ π_int) = C (f j _ (C_sc.point 0)) * F` with `constantCoeff (F.map ιₚ) = 1`,
  -- extract `h : MvPowerSeries (P.Φ s) (valRingCp p)` with `constantCoeff h = 1` and `(F.map ιₚ).subst Z_T = seriesToCp h`.
  have hframe_to_unit {J : Type} (N : New.LineBundle G.group.left J) (j : J)
      {f} (hf : N.IsFrame f) (hzero_j : LandsIn (integralZero (A := A) β ≫ π_int) (N.opens j))
      (F : MvPowerSeries (P.Φ s) ℂ) (hF₀ : constantCoeff (F.map ιₚ) = 1)
      (htay : f j _ (x ≫ π_int) = MvPowerSeries.C (f j _ (C_sc.point 0)) * F) :
      ∃ h : MvPowerSeries (P.Φ s) (valRingCp p),
        constantCoeff h = 1 ∧ (F.map ιₚ).subst Z_T = seriesToCp h := by
    let g_pull : PointFn A.left := (f j).pull π_int
    have hW_zero : LandsIn (integralZero (A := A) β) (π_int ⁻¹ᵁ N.opens j) :=
      landsIn_preimage.mpr hzero_j
    have hg_reg : g_pull.IsRegularOn (π_int ⁻¹ᵁ N.opens j) := (hf.1.1 j).pull π_int
    obtain ⟨h_raw, hh_raw, hh_cc⟩ := hread (π_int ⁻¹ᵁ N.opens j) hW_zero g_pull hg_reg
    have hunit_cc : IsUnit (constantCoeff h_raw) := by
      rw [hh_cc]; exact hf.2 j _ (integralZero (A := A) β ≫ π_int) hzero_j
    let c_u : (valRingCp p)ˣ := hunit_cc.unit
    have hc_u_val : c_u.val = constantCoeff h_raw := IsUnit.unit_spec _
    have hsub_eq : seriesToCp h_raw =
        MvPowerSeries.C (ιₚ (f j _ (C_sc.point 0))) * (F.map ιₚ).subst Z_T := by
      rw [← hh_raw]
      change ((f j _ (x ≫ π_int)).map ιₚ).subst Z_T = _
      rw [htay, map_mul, map_C, ← coe_substAlgHom hZ_sub, map_mul, coe_substAlgHom hZ_sub, subst_C]
    have hcc_eq : ((c_u.val : valRingCp p) : ℂ_[p]) = ιₚ (f j _ (C_sc.point 0)) := by
      have h1 := congrArg constantCoeff hsub_eq
      rw [seriesToCp, constantCoeff_map, map_mul, constantCoeff_C] at h1
      have hFZ₀ : constantCoeff ((F.map ιₚ).subst Z_T) = 1 := by
        have h0 := constantCoeff_subst_eq_zero hZ_sub hZ_T₀ (by
          rw [map_sub, constantCoeff_C, sub_self] : constantCoeff (F.map ιₚ - C (constantCoeff (F.map ιₚ))) = 0)
        rw [← coe_substAlgHom hZ_sub, map_sub, coe_substAlgHom hZ_sub, subst_C,
          map_sub, constantCoeff_C, sub_eq_zero] at h0
        exact h0.trans hF₀
      rw [hFZ₀, mul_one] at h1
      exact hc_u_val.symm ▸ h1
    refine ⟨MvPowerSeries.C c_u⁻¹.val * h_raw, ?_, ?_⟩
    · rw [map_mul, constantCoeff_C, ← hc_u_val, show c_u⁻¹.val * c_u.val = (c_u⁻¹ * c_u).val from rfl,
        inv_mul_cancel, Units.val_one]
    · rw [map_mul, seriesToCp, map_C, ← seriesToCp, hsub_eq, ← mul_assoc, ← map_mul, ← hcc_eq]
      change _ = MvPowerSeries.C ((c_u⁻¹ * c_u).val : ℂ_[p]) * (F.map ιₚ).subst Z_T
      rw [inv_mul_cancel, Units.val_one, OneMemClass.coe_one, map_one, one_mul]
  -- Helper: `expSubst` for ratios of `u_of a`.
  have hunit_exp (a : 𝓞 (P.E s)) :
      (Units.map (MvPowerSeries.map ιₚ).toMonoidHom
        (Units.map (rescale (fun τ : P.Φ s ↦ Φ τ (a : P.E s))).toMonoidHom uC)).val = expSubst (L_of a) := by
    change (MvPowerSeries.map ιₚ) (rescale (fun τ : P.Φ s ↦ Φ τ (a : P.E s)) uC.val) =
      expSubst (rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) (mvLogOf u.val))
    have hmap_res : (MvPowerSeries.map ιₚ) (rescale (fun τ : P.Φ s ↦ Φ τ (a : P.E s)) uC.val) =
        rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) u.val := by
      ext d; simp [u, coeff_rescale, Finsupp.prod]
    rw [hmap_res, ← rescale_expSubst _ hL₀, expSubst_mvLogOf hu₀]
  have hdiv_exp (x y : MvPowerSeries (P.Φ s) ℂ_[p]) (hx₀ : constantCoeff x = 0) (hy₀ : constantCoeff y = 0)
      (ux uy : (MvPowerSeries (P.Φ s) ℂ_[p])ˣ) (hux : ux.val = expSubst x) (huy : uy.val = expSubst y) :
      (ux / uy).val = expSubst (x - y) := by
    apply uy.isUnit.mul_left_inj.mp
    calc (ux / uy).val * uy.val = ux.val := congrArg Units.val (div_mul_cancel ux uy)
      _ = expSubst x := hux
      _ = expSubst ((x - y) + y) := by rw [sub_add_cancel]
      _ = expSubst (x - y) * expSubst y := New.expSubst_add _ (by simp [hx₀, hy₀]) hy₀
      _ = expSubst (x - y) * uy.val := by rw [huy]
  have hmul_exp (x y : MvPowerSeries (P.Φ s) ℂ_[p]) (hx₀ : constantCoeff x = 0) (hy₀ : constantCoeff y = 0)
      (ux uy : (MvPowerSeries (P.Φ s) ℂ_[p])ˣ) (hux : ux.val = expSubst x) (huy : uy.val = expSubst y) :
      (ux * uy).val = expSubst (x + y) := by
    change ux.val * uy.val = _
    rw [hux, huy, New.expSubst_add _ hx₀ hy₀]
  refine ⟨hu₀, ?_, ?_⟩
  · -- Part 1: Symmetry unit `expSubst (L_of 1 - L_of (-1))` from `exists_symmetryFrame` + `symmetryFrame_taylor`.
    obtain ⟨f_sym, hf_sym⟩ := exists_symmetryFrame G par
    have hzero_sym : LandsIn (integralZero (A := A) β ≫ π_int) ((symmetryLine G).opens (i₀, i₀)) := by
      simp only [symmetryLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
        New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hzero_neg]
      exact ⟨hi₀_int, hi₀_int⟩
    have hx_sym : LandsIn (x ≫ π_int) ((symmetryLine G).opens (i₀, i₀)) := by
      have hz0 : LandsIn (C_sc.point 0) ((symmetryLine G).opens (i₀, i₀)) := by
        have hneg_pt (w : InfinitePlace (P.E s) × Unit → ℂ) : C_sc.point w ≫ (-𝟙 G.group).left = C_sc.point (-w) := by
          have hcomp : C_sc.expMap w ≫ (-𝟙 G.group) = -C_sc.expMap w := by
            apply eq_neg_of_add_eq_zero_left
            calc C_sc.expMap w ≫ (-𝟙 G.group) + C_sc.expMap w
                = C_sc.expMap w ≫ (-𝟙 G.group) + C_sc.expMap w ≫ 𝟙 G.group := by rw [Category.comp_id]
              _ = C_sc.expMap w ≫ (-𝟙 G.group + 𝟙 G.group) := (comp_add _ _ _).symm
              _ = 0 := by rw [neg_add_cancel, comp_zero]
          change (C_sc.expMap w ≫ (-𝟙 G.group)).left = (C_sc.expMap (-w)).left
          rw [hcomp, map_neg]
        simp only [symmetryLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
          New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hneg_pt, neg_zero]
        exact ⟨hi₀, hi₀⟩
      exact (hxπ (by simpa only [map_zero] using hz0)).1
    have htay := C_sc.symmetryFrame_taylor hf_sym i₀ hi₀ A_lin uC hU' (x ≫ π_int) hq_reads hx_sym
    let F_sym := (uC / Units.map (rescale (fun _ : P.Φ s ↦ (-1 : ℂ))).toMonoidHom uC).val
    have hF_sym_map : F_sym.map ιₚ = expSubst (L_of 1 - L_of (-1)) := by
      have hneg1 : (fun _ : P.Φ s ↦ (-1 : ℂ)) = fun τ : P.Φ s ↦ Φ τ ((-1 : 𝓞 (P.E s)) : P.E s) := by
        ext τ; simp
      change (Units.map (MvPowerSeries.map ιₚ).toMonoidHom
        (uC / Units.map (rescale (fun _ : P.Φ s ↦ (-1 : ℂ))).toMonoidHom uC)).val = _
      rw [map_div, hneg1]
      exact hdiv_exp (L_of 1) (L_of (-1)) (hL_of₀ 1) (hL_of₀ (-1)) _ _
        (by rw [hL_one, expSubst_mvLogOf hu₀]) (hunit_exp (-1))
    have hF_sym₀ : constantCoeff (F_sym.map ιₚ) = 1 := by
      rw [hF_sym_map, constantCoeff_subst_of_constantCoeff_eq_zero _ (by simp [hL_of₀])]; simp
    obtain ⟨h_sym, hh_sym₀, hh_sym⟩ := hframe_to_unit (symmetryLine G) (i₀, i₀) hf_sym hzero_sym F_sym hF_sym₀ htay
    exact ⟨h_sym, hh_sym₀, hF_sym_map ▸ hh_sym⟩
  · -- Part 2: Diagonal Rosati unit `expSubst (B 1 (star α * α) - B α α)` from
    -- `PrincipalThetaModel.rosati_of_markedThetaPowers` + `exists_rosatiDiagFrame` + `rosatiDiagFrame_taylor`.
    intro α
    have hcm_u (a : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ) :
        S.uniformisation.expMap (New.Space.cmActionFock (P.E s) Unit a v) = a • S.uniformisation.expMap v := by
      have H_cm := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase K.val.toRingHom) (A := D₀.group)
      apply H_cm.pointEquiv.injective
      apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
      rw [map_smul, ModuleObj.comp_smul]
      exact S.cm_marked a v
    have hros_pic : G.line.picClass.pairing (α • 𝟙 G.group) (α • 𝟙 G.group) =
        G.line.picClass.pairing (𝟙 G.group) (star α • (α • 𝟙 G.group)) := by
      change D₀.line.picClass.pairing (α • 𝟙 D₀.group) (α • 𝟙 D₀.group) =
        D₀.line.picClass.pairing (𝟙 D₀.group) (star α • (α • 𝟙 D₀.group))
      exact D₀.rosati_of_markedThetaPowers P s S.uniformisation S.lattice powers hcm_u α (𝟙 D₀.group) (α • 𝟙 D₀.group)
    obtain ⟨f_ros, hf_ros⟩ := exists_rosatiDiagFrame (E := P.E s) G α hros_pic
    let j₀ := ((i₀, (i₀, i₀)), (i₀, (i₀, i₀)))
    have hzero_ros : LandsIn (integralZero (A := A) β ≫ π_int) ((rosatiDiagLine (E := P.E s) G α).opens j₀) := by
      simp only [rosatiDiagLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
        New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hzero_smul, j₀]
      exact ⟨⟨hi₀_int, hi₀_int, hi₀_int⟩, ⟨hi₀_int, hi₀_int, hi₀_int⟩⟩
    have hcm_C (a : 𝓞 (P.E s)) (w : InfinitePlace (P.E s) × Unit → ℂ) :
        C_sc.expMap (cmDiag (a : P.E s) w) = a • C_sc.expMap w := S.cm_marked a w
    have hx_ros : LandsIn (x ≫ π_int) ((rosatiDiagLine (E := P.E s) G α).opens j₀) := by
      have hpt (a : 𝓞 (P.E s)) (w : InfinitePlace (P.E s) × Unit → ℂ) :
          C_sc.point w ≫ (a • 𝟙 G.group).left = C_sc.point (cmDiag (a : P.E s) w) := by
        change (C_sc.expMap w ≫ (a • 𝟙 G.group)).left = (C_sc.expMap (cmDiag (a : P.E s) w)).left
        rw [ModuleObj.comp_smul, Category.comp_id, hcm_C]
      have hz0 : LandsIn (C_sc.point 0) ((rosatiDiagLine (E := P.E s) G α).opens j₀) := by
        simp only [rosatiDiagLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
          New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hpt, map_zero, j₀]
        exact ⟨⟨hi₀, hi₀, hi₀⟩, ⟨hi₀, hi₀, hi₀⟩⟩
      exact (hxπ (by simpa only [map_zero] using hz0)).1
    have htay := C_sc.rosatiDiagFrame_taylor hcm_C α hf_ros i₀ hi₀ A_lin hA_cm uC hU' (x ≫ π_int) hq_reads hx_ros
    let uC_of (a : 𝓞 (P.E s)) := Units.map (rescale (fun τ : P.Φ s ↦ Φ τ (a : P.E s))).toMonoidHom uC
    let F_ros := ((uC_of (1 + star α * α) / (uC * uC_of (star α * α))) /
      (uC_of (2 * α) / (uC_of α * uC_of α))).val
    have hF_ros_map : F_ros.map ιₚ = expSubst (B 1 (star α * α) - B α α) := by
      change (Units.map (MvPowerSeries.map ιₚ).toMonoidHom
        ((uC_of (1 + star α * α) / (uC * uC_of (star α * α))) /
          (uC_of (2 * α) / (uC_of α * uC_of α)))).val = _
      simp only [map_div, map_mul]
      have h1 := hdiv_exp (L_of (1 + star α * α)) (L_of 1 + L_of (star α * α))
        (hL_of₀ _) (by simp [hL_of₀]) _ _ (hunit_exp (1 + star α * α))
        (hmul_exp (L_of 1) (L_of (star α * α)) (hL_of₀ 1) (hL_of₀ _) _ _
          (by rw [hL_one, expSubst_mvLogOf hu₀]) (hunit_exp (star α * α)))
      have h2 := hdiv_exp (L_of (2 * α)) (L_of α + L_of α)
        (hL_of₀ _) (by simp [hL_of₀]) _ _ (hunit_exp (2 * α))
        (hmul_exp (L_of α) (L_of α) (hL_of₀ α) (hL_of₀ α) _ _ (hunit_exp α) (hunit_exp α))
      rw [hdiv_exp _ _ (by simp [hL_of₀]) (by simp [hL_of₀]) _ _ h1 h2]
      congr 1; simp only [B, two_mul]; abel
    have hF_ros₀ : constantCoeff (F_ros.map ιₚ) = 1 := by
      rw [hF_ros_map, constantCoeff_subst_of_constantCoeff_eq_zero _ (by simp [B, hL_of₀])]; simp
    obtain ⟨h_ros, hh_ros₀, hh_ros⟩ := hframe_to_unit (rosatiDiagLine (E := P.E s) G α) j₀ hf_ros hzero_ros F_ros hF_ros₀ htay
    exact ⟨h_ros, hh_ros₀, hF_ros_map ▸ hh_ros⟩

/-- Backwards-compatible `SignedCharts` + `MarkedPrincipalCMStage` `cmField_bounds` theorem
(superseded by `of_markedStage_etaleChart`, which eliminates `A_lin`, the triple point `(q, t₃)`,
`(r, b, hb_span, hcomp)`, `h₁`, and fixed-`V` regularity for `gX`). -/
theorem HasCMCartierBounds.of_markedStage_signedCharts
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s M.K)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    {V : ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (h₁ : ∀ i (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i) =
        coeff d (MvPowerSeries.X i : MvPowerSeries _ ℂ_[p]))
    (i₀ : (S.principal.model par).chart)
    (hi₀ : LandsIn ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)).point 0) ((S.principal.model par).line.opens i₀))
    (A_lin : (P.Φ s → ℂ) →ₗ[ℂ] (InfinitePlace (P.E s) × Unit → ℂ))
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (c • A_lin v) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) ℂ)) ⟶
      ((S.principal.model par).group ⊗ ((S.principal.model par).group ⊗ (S.principal.model par).group)).left)
    (hq : ReadsMarkedGerms ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)).cubePoint A_lin) 1 q)
    (hqj : LandsIn q ((S.principal.model par).tripleLine.opens (VacuumDescent.CubicalFibreModel.diagonalCubeIndex i₀)))
    (t₃ : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) (valRingCp p))) ⟶
      ((S.principal.model par).group ⊗ ((S.principal.model par).group ⊗ (S.principal.model par).group)).left)
    (ht₃ : LandsIn t₃ ((S.principal.model par).tripleLine.opens (VacuumDescent.CubicalFibreModel.diagonalCubeIndex i₀)))
    (hmatch : ∀ (Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
      (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0),
      (∀ τ, (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x τ).subst Z_T = MvPowerSeries.X τ) →
      specMap (VacuumDescent.CubicalFibreModel.cubeLogPullback Z_T hZ_T₀) ≫ q = specMap seriesToCp ≫ t₃)
    {r : ℕ} (b : Fin r → 𝓞 (P.E s))
    (hb_span : ∀ β : 𝓞 (P.E s), star β = β → ∃ m : Fin r → ℤ, β = ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i)
    (hcomp : ∀ (α : 𝓞 (P.E s)) (ν N_p : ℕ) (m : Fin r → ℤ),
      α * star α - (ν : 𝓞 (P.E s)) = (p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i →
      ∃ g_comp : PointFn ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left,
        g_comp.IsRegularOn V ∧
        let u := (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom)
        let L := mvLogOf u
        let L_of (a : 𝓞 (P.E s)) := rescale (fun τ : P.Φ s ↦ ιₚ (Φ τ (a : P.E s))) L
        (g_comp _ x).map ιₚ = expSubst ((2 : ℂ_[p]) • (L_of α - (ν : ℂ_[p]) • L) -
          ((p ^ N_p : ℕ) : ℂ_[p]) • ∑ i : Fin r, (m i : ℂ_[p]) • (L_of (b i + 1) - L_of (b i) - L)))
    (gX : P.Φ s → PointFn ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn V)
    (hgX_eq : ∀ τ, (M.X τ).map M.K.val.toRingHom = gX τ _ x) :
    M.HasCMCartierBounds hu := by
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
    (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
    (powers.signedDivisor S.lattice par)
  have hU₀C : M.K.val (constantCoeff M.U) = 1 := by
    have h2 : PowerSeries.constantCoeff (alongLine (0 : P.Φ s → ℂ) (M.U.map M.K.val.toRingHom)) =
        constantCoeff (M.U.map M.K.val.toRingHom) := by
      simp [alongLine, PowerSeries.constantCoeff]
    have he' := congrArg PowerSeries.constantCoeff (hU 0)
    rw [h2, constantCoeff_map] at he'
    simp only [map_zero, smul_zero] at he'
    have hnz : C_sc.basis 0 i₀ ≠ 0 := C_sc.nonzero 0 i₀ hi₀
    change M.K.val.toRingHom (constantCoeff M.U) = 1
    rw [he']
    change PowerSeries.constantCoeff (taylorAtZero (fun _ : ℂ ↦ C_sc.basis 0 i₀ / C_sc.basis 0 i₀)) = 1
    rw [div_self hnz, taylorAtZero_const, PowerSeries.constantCoeff_C]
  have hU₀ : constantCoeff M.U = 1 := M.K.val.injective (hU₀C.trans (map_one _).symm)
  have h₀ : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1 := by simp [hU₀]
  have hnorm_eq : thetaModelNormU P M = M.U := by simp [thetaModelNormU, hU₀]
  let uC : (MvPowerSeries (P.Φ s) ℂ)ˣ :=
    (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [constantCoeff_map, hU₀, map_one]; exact isUnit_one) :
      IsUnit (M.U.map M.K.val.toRingHom)).unit
  have huC_val : uC.val = M.U.map M.K.val.toRingHom := IsUnit.unit_spec _
  have huC_map : Units.map (MvPowerSeries.map ιₚ).toMonoidHom uC = M.goodPrimeFrame p := by
    apply Units.ext
    change (MvPowerSeries.map ιₚ) uC.val = (M.goodPrimeFrame p).val
    rw [huC_val, show (M.goodPrimeFrame p).val = (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom) from
      IsUnit.unit_spec _, hnorm_eq, MvPowerSeries.map_map]
  refine HasCMCartierBounds.of_markedStage_cubical_and_endo (hu := hu) M hp3 S h₀ t hV hz hzero x hx h₁
    (fun Z_T hZ_T₀ hTZ ↦ ?_) b hb_span
    (fun α ν N_p m hrel ↦ by
      obtain ⟨g_comp, hg_reg, hg_eq⟩ := hcomp α ν N_p m hrel
      exact ⟨V, g_comp, hzero.comp _, hg_reg, hg_eq⟩)
    (fun _ ↦ V) (fun _ ↦ hzero.comp _) gX hgX_reg hgX_eq
  rw [← huC_map]
  exact C_sc.hasIntegralCube_of_markedPoints Z_T hZ_T₀ hp3 par i₀ hi₀ A_lin uC
    (by simpa only [huC_val] using hU) q hq hqj t₃ ht₃ (hmatch Z_T hZ_T₀ hTZ)

/-- **FLAGSHIP ZERO-`hcomp`, ZERO-TRIPLE-POINT, ZERO-`h₁` `cmField_bounds` ON `MarkedPrincipalCMStage`:**
discharges ALL FOUR CLAUSES `C/END-12..15` of `M.HasCMCartierBounds hu` for EVERY totally real
field `k`, EVERY stage `s`, and EVERY good unramified odd prime `p` (`3 ≤ p`, `hu`) of EVERY
residue degree `f_w ≥ 1`, from ONLY:
1. ANY affine étale chart `(V, z, t, x)` at `0` on `A = S.principal.group_{𝒪_p}` whose tangent matrix
   at `t` lies in `GL_g(valRingCp p)` (`htan` + `hdet`, ZERO identity-Jacobian `h₁` required!),
2. single-chart Taylor reading `hU` of `M.U` along `SignedCharts.basis` at ANY chart `i₀` covering
   `integralZero β ≫ π_int`, and
3. regular algebraic coordinate germs `gX τ` on per-`τ` opens `W_X τ` containing `integralZero β`
   reading `M.X τ`!

Automatically proves `h₀`, `HasIntegralAddition`, `HasIntegralCube`, the matched triple point `(q, t₃)`,
the symmetry & diagonal Rosati frames, ALL `𝓞 (P.E s)`-endomorphism Picard comparisons (100% resolving
the fixed-`V` pole obstruction!), exact Cartier parameters, and all `p`-adic similitude bounds! -/
theorem HasCMCartierBounds.of_markedStage_etaleChart
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s K₀)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    {V : ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (htan : ∀ i j : P.Φ s,
      ‖coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)‖ ≤ 1)
    (hdet : ‖(Matrix.of fun i j : P.Φ s ↦
      coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (integralZero (A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (t j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (W_X : P.Φ s → ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens)
    (hW_X : ∀ τ, LandsIn (integralZero (A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group)
      (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → PointFn ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn (W_X τ))
    (hgX_eq : ∀ τ, (M.X τ).map M.K.val.toRingHom = gX τ _ x) :
    M.HasCMCartierBounds hu := by
  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
    (powers.signedDivisor S.lattice par)
  let A_lin : (P.Φ s → ℂ) →ₗ[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
    { toFun := fun v j ↦ t j.1 * v j.1
      map_add' := fun v w ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp [mul_left_comm] }
  -- Step 1: Formal group, Cartier special-fibre finrank, and integral readings on `(T, Z_T)` from `GL_g` chart.
  obtain ⟨T, Z_T, Z₀, L_J, _, G_p, hT₀, hT₁, hZ_T₀, hTZ, hZT, hZ₀_zero, hT₀Z₀, _,
    hLJ₀, _, _, _, hZ_T_from_Z₀, hadd, hend, hGp, ⟨hfin_fd, hfin_le⟩, hread⟩ :=
    exists_formalGroup_and_cartier_of_gl_etaleChart hu S t hV hz hzero x hx htan hdet
  -- Step 2: Matched triple point `(q, t₃)` + `constantCoeff M.U = 1` + `HasIntegralCube Z_T`.
  obtain ⟨hi₀, q, t₃, hq, hqj, ht₃, hmatch⟩ :=
    exists_matchedTriplePoint_of_etaleChart S par powers t hV hz hzero x hx i₀ hi₀_int
  have hU' : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦ C_sc.basis (c • A_lin v) i₀ / C_sc.basis 0 i₀) := hU
  have hU₀C : M.K.val (constantCoeff M.U) = 1 := by
    have h2 : PowerSeries.constantCoeff (alongLine (0 : P.Φ s → ℂ) (M.U.map M.K.val.toRingHom)) =
        constantCoeff (M.U.map M.K.val.toRingHom) := by
      simp [alongLine, PowerSeries.constantCoeff]
    have he' := congrArg PowerSeries.constantCoeff (hU' 0)
    rw [h2, constantCoeff_map] at he'
    simp only [map_zero, smul_zero] at he'
    have hnz : C_sc.basis 0 i₀ ≠ 0 := C_sc.nonzero 0 i₀ hi₀
    change M.K.val.toRingHom (constantCoeff M.U) = 1
    rw [he']
    change PowerSeries.constantCoeff (taylorAtZero (fun _ : ℂ ↦ C_sc.basis 0 i₀ / C_sc.basis 0 i₀)) = 1
    rw [div_self hnz, taylorAtZero_const, PowerSeries.constantCoeff_C]
  have hU₀ : constantCoeff M.U = 1 := M.K.val.injective (hU₀C.trans (map_one _).symm)
  have h₀ : ‖ιₚ (M.K.val (constantCoeff M.U))‖ ≤ 1 := by simp [hU₀]
  have hnorm_eq : thetaModelNormU P M = M.U := by simp [thetaModelNormU, hU₀]
  let uC : (MvPowerSeries (P.Φ s) ℂ)ˣ :=
    (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [constantCoeff_map, hU₀, map_one]; exact isUnit_one) :
      IsUnit (M.U.map M.K.val.toRingHom)).unit
  have huC_val : uC.val = M.U.map M.K.val.toRingHom := IsUnit.unit_spec _
  have huC_map : Units.map (MvPowerSeries.map ιₚ).toMonoidHom uC = M.goodPrimeFrame p := by
    apply Units.ext
    change (MvPowerSeries.map ιₚ) uC.val = (M.goodPrimeFrame p).val
    rw [huC_val, show (M.goodPrimeFrame p).val = (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom) from
      IsUnit.unit_spec _, hnorm_eq, MvPowerSeries.map_map]
  have hcube₀ : CubicalMultiplication.HasIntegralCube Z₀ hZ₀_zero (M.goodPrimeFrame p) := by
    rw [← huC_map]
    exact C_sc.hasIntegralCube_of_markedPoints Z₀ hZ₀_zero hp3 par i₀ hi₀ A_lin uC
      (by simpa only [huC_val] using hU') q hq hqj t₃ ht₃ (hmatch Z₀ hZ₀_zero hT₀Z₀)
  have hcube : CubicalMultiplication.HasIntegralCube Z_T hZ_T₀ (M.goodPrimeFrame p) :=
    ERH.hasIntegralCube_of_integralEquiv Z₀ Z_T hZ₀_zero hZ_T₀ L_J hLJ₀ hZ_T_from_Z₀ _ hcube₀
  -- Step 3: Unconditional symmetry + diagonal Rosati units + ALL `𝓞 (P.E s)`-endomorphism comparisons!
  obtain ⟨hu₀, hsym, hros⟩ := exists_sym_and_rosati_of_markedStage S par powers t x hx i₀ hi₀_int uC
    (by simpa only [huC_val] using hU) Z_T hZ_T₀ hread
  obtain ⟨r, b, -, hb_span⟩ := ERH.exists_fin_span_selfAdjoint (P.E s)
  have hcomp_all (α : 𝓞 (P.E s)) (ν N_p : ℕ) (m : Fin r → ℤ)
      (hrel : α * star α - (ν : 𝓞 (P.E s)) = (p ^ N_p : 𝓞 (P.E s)) * ∑ i : Fin r, (m i : 𝓞 (P.E s)) * b i) :=
    exists_endomorphism_comparison_of_cube_sym_rosati T Z_T hT₀ hZ_T₀ hTZ hZT hend
      (M.goodPrimeFrame p) (huC_map ▸ hu₀) hcube (huC_map ▸ hsym) (huC_map ▸ hros) b α ν N_p m hrel
  -- Step 4: Invoke `CMCartierDieudonne.of_formalGroup_and_kernel_finrank`.
  have hres_ker (y : valRingCp p) :
      IsLocalRing.residue (valRingCp p) y = 0 ↔ ‖(y : ℂ_[p])‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one]
    exact ⟨fun hne ↦ lt_of_le_of_ne y.property hne, fun hlt ↦ hlt.ne⟩
  have : FiniteDimensional (IsLocalRing.ResidueField (valRingCp p))
      (MvPowerSeries (P.Φ s) (IsLocalRing.ResidueField (valRingCp p)) ⧸
        Ideal.span (Set.range fun τ ↦ (G_p τ).map (IsLocalRing.residue (valRingCp p)))) := hfin_fd
  refine ERH.CMDieudonne.ThetaModel.HasCMCartierBounds.of_formalGroup_and_kernel_finrank M hp3 h₀
    T Z_T hT₀ hT₁ hZ_T₀ hTZ hZT hadd hend G_p hGp
    (IsLocalRing.residue (valRingCp p)) hres_ker hfin_le hcube b hb_span
    (fun α ν N_p m hrel ↦ ?_) (fun τ ↦ ?_)
  · have hframe_val : (M.goodPrimeFrame p).val = (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom) :=
      IsUnit.unit_spec _
    simpa only [hframe_val] using hcomp_all α ν N_p m hrel
  · obtain ⟨h, hh, -⟩ := hread (W_X τ) (hW_X τ) (gX τ) (hgX_reg τ)
    refine ⟨h, ?_⟩
    rw [← hh, ← hgX_eq τ, MvPowerSeries.map_map]

private lemma coeff_single_one_eq_alongLine {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : ι) (F : MvPowerSeries ι ℂ) :
    coeff (Finsupp.single τ 1) F = PowerSeries.coeff 1 (alongLine (Pi.single τ 1) F) := by
  rw [alongLine_eq_subst]
  let f_lin : ι → MvPowerSeries Unit ℂ := fun k ↦ if k = τ then MvPowerSeries.X () else 0
  have hlin (k : ι) : linearSeries (fun _ : Unit ↦ (Pi.single τ 1 : ι → ℂ) k) = f_lin k := by
    dsimp only [f_lin]
    by_cases hkj : k = τ
    · subst hkj; ext d; simp [linearSeries]
    · ext d; simp [linearSeries, hkj]
  have hsub_lin : HasSubst f_lin := hasSubst_of_constantCoeff_zero fun k ↦ by
    dsimp only [f_lin]; split_ifs <;> simp
  simp_rw [hlin]
  change coeff (Finsupp.single τ 1) F = coeff (Finsupp.single () 1) (F.subst f_lin)
  have hprod_single (n : ℕ) : ((Finsupp.single τ n).prod fun a e ↦ f_lin a ^ e) = f_lin τ ^ n :=
    Finsupp.prod_single_index (pow_zero (f_lin τ))
  rw [MvPowerSeries.coeff_subst hsub_lin, finsum_eq_single _ (a := Finsupp.single τ 1) (fun d hd ↦ ?_)]
  · rw [hprod_single 1, show f_lin τ = MvPowerSeries.X () from ite_eq_left rfl,
      pow_one, coeff_X, ite_eq_left rfl, smul_eq_mul, mul_one]
  · by_cases hsupp : ∀ k ∈ d.support, k = τ
    · have hd_eq : d = Finsupp.single τ (d τ) := by
        ext k
        by_cases hkj : k = τ
        · subst hkj; simp
        · rw [Finsupp.single_eq_of_ne hkj]
          by_contra hdk; exact hkj (hsupp k (Finsupp.mem_support_iff.mpr hdk))
      have hdj_ne : d τ ≠ 1 := fun h1 ↦ hd (by rw [hd_eq, h1])
      rw [hd_eq, hprod_single (d τ), show f_lin τ = MvPowerSeries.X () from ite_eq_left rfl,
        show coeff (Finsupp.single () 1) ((MvPowerSeries.X () : MvPowerSeries Unit ℂ) ^ d τ) = 0 by
          rw [coeff_X_pow]; exact ite_eq_right (fun h ↦ hdj_ne (by
            have h1 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) h; simpa using h1.symm)),
        smul_zero]
    · push Not at hsupp
      obtain ⟨k, hk, hkj⟩ := hsupp
      have hdk : d k ≠ 0 := Finsupp.mem_support_iff.mp hk
      have hprod0 : (d.prod fun m n ↦ f_lin m ^ n) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hk (by rw [show f_lin k = 0 from ite_eq_right hkj, zero_pow hdk])
      rw [hprod0, map_zero, smul_zero]

private lemma coeff_single_one_subst_valRingCp {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [Fact q.Prime]
    (G : MvPowerSeries ι (valRingCp q)) (T₀ : ι → MvPowerSeries ι ℂ_[q])
    (hT₀_zero : ∀ i, constantCoeff (T₀ i) = 0) (τ : ι) :
    coeff (Finsupp.single τ 1) ((seriesToCp G).subst T₀) =
      ∑ i : ι, ((coeff (Finsupp.single i 1) G : valRingCp q) : ℂ_[q]) *
        coeff (Finsupp.single τ 1) (T₀ i) := by
  rw [MvPowerSeries.coeff_subst (hasSubst_of_constantCoeff_zero hT₀_zero)]
  have hsupp_zero (d : ι →₀ ℕ)
      (hd : d ∉ (Finset.univ.image (fun k : ι ↦ Finsupp.single k 1) : Finset (ι →₀ ℕ))) :
      coeff d (seriesToCp G) • coeff (Finsupp.single τ 1) (d.prod fun k n ↦ T₀ k ^ n) = 0 := by
    suffices h0 : coeff (Finsupp.single τ 1) (d.prod fun k n ↦ T₀ k ^ n) = 0 by rw [h0, smul_zero]
    by_cases hd0 : d = 0
    · subst hd0; simp [coeff_one]
    · have hdeg2 : 2 ≤ d.degree := by
        by_contra hlt
        have hdeg1 : d.degree = 1 := le_antisymm (by omega) (Nat.pos_of_ne_zero fun h ↦ hd0 (Finsupp.ext fun k ↦ by
          by_contra hk; simp only [Finsupp.coe_zero, Pi.zero_apply] at hk
          have hle : d k ≤ d.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
          omega))
        obtain ⟨m, hm⟩ : ∃ m, d m ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
        have hle : d m ≤ d.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hm)
        have hdm1 : d m = 1 := by omega
        have hd_eq : d = Finsupp.single m 1 := Finsupp.ext fun k ↦ by
          by_cases hkm : k = m
          · subst hkm; simp [hdm1]
          · rw [Finsupp.single_eq_of_ne hkm]
            by_contra hk0
            have hpair : ({m, k} : Finset ι) ⊆ d.support := by
              intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hpair (fun _ _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hkm)] at hsum
            have : d.degree = ∑ x ∈ d.support, d x := Finsupp.degree_apply d
            omega
        exact hd (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hd_eq.symm⟩)
      have hprod_deg (e : ι →₀ ℕ) : ∀ (b : ι →₀ ℕ), b.degree < e.degree →
          coeff b (e.prod fun k n ↦ T₀ k ^ n) = 0 := by
        induction e using Finsupp.induction_linear with
        | zero => intro b hb; simp at hb
        | single k n =>
          intro b hb
          have hps_kn : ((Finsupp.single k n).prod fun j m ↦ T₀ j ^ m) = T₀ k ^ n :=
            Finsupp.prod_single_index (pow_zero (T₀ k))
          rw [hps_kn]; rw [Finsupp.degree_single] at hb
          clear hps_kn hd hd0 hdeg2
          induction n generalizing b with
          | zero => omega
          | succ n ihn =>
            rw [pow_succ, coeff_mul]
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            have hydeg : y.1.degree + y.2.degree = b.degree := by
              rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
            by_cases hy2 : y.2 = 0
            · rw [hy2, coeff_zero_eq_constantCoeff_apply, hT₀_zero k, mul_zero]
            · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hy2
              have hj' : y.2 j ≠ 0 := by simpa using hj
              have hge1 : 1 ≤ y.2.degree := by
                rw [Finsupp.degree_apply]
                have := Finset.single_le_sum (f := fun x ↦ y.2 x) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj')
                omega
              rw [ihn y.1 (by omega), zero_mul]
        | add e₁ e₂ ih₁ ih₂ =>
          intro b hb
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), coeff_mul]
          rw [map_add Finsupp.degree] at hb
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hydeg : y.1.degree + y.2.degree = b.degree := by
            rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
          by_cases h1 : y.1.degree < e₁.degree
          · rw [ih₁ y.1 h1, zero_mul]
          · rw [ih₂ y.2 (by omega), mul_zero]
      exact hprod_deg d (Finsupp.single τ 1) (by rw [Finsupp.degree_single]; omega)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (fun k : ι ↦ Finsupp.single k 1))
    fun d hd ↦ by by_contra hnot; exact hd (hsupp_zero d hnot)]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hps : ((Finsupp.single k 1).prod fun j n ↦ T₀ j ^ n) = T₀ k := by
    simp [Finsupp.prod]
  rw [hps, seriesToCp, coeff_map, smul_eq_mul]; rfl

private lemma isIntegralLieVector_of_integralJets
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K) (t : P.Φ s → ℂ)
    (htan : ∀ j : P.Φ s × Unit,
      let v := (Pi.single j (t j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ S.principal.group,
        New.Arakelov.IsIntegralTangent S.principal.group x ∧
        New.IsJet (fun a ↦ (S.chart.expMap a).left) 0 (LinearMap.applyₗ v)
          (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left))
    (q : ℕ) [Fact q.Prime] [PadicPlace q] (τ : P.Φ s) :
    New.MarkedFrame.IsIntegralLieVector
      (principalCartierUniformisation S.principal S.uniformisation q) (Pi.single τ (t τ)) := by
  let D₀ := S.principal
  let U_q := principalCartierUniformisation D₀ S.uniformisation q
  let π_int := ((Over.mapPullbackAdj (integralBase K.val.toRingHom q)).counit.app D₀.group).left
  let _ : ModuleObj ℤ D₀.group := New.instModuleObjInt
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K.val.toRingHom q) (A := D₀.group)
  obtain ⟨j_fc, hj_fc_bc, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := q)) ≫
      integralBase K.val.toRingHom q = complexBase K.val.toRingHom)
  let U₀ : Uniformisation ((Over.pullback (integralBase K.val.toRingHom q)).obj D₀.group)
      (P.Φ s × Unit → ℂ) := Variety.uniformisationOfComplexFibre hj_fc_bc S.uniformisation
  have hU_eq (v : P.Φ s → ℂ) : atGeneric U_q.expMap v = atGeneric U₀.expMap (fun a ↦ v a.1) := by
    rw [principalCartierUniformisation_generic D₀ S.uniformisation hj_fc,
      Variety.uniformisationOfComplexFibre_generic hj_fc_bc S.uniformisation]
  have hproj_exp₀ (v : P.Φ s × Unit → ℂ) :
      atGeneric U₀.expMap v ≫ π_int = (S.chart.expMap v).left := by
    rw [Variety.uniformisationOfComplexFibre_generic hj_fc_bc S.uniformisation, Category.assoc]
    change (S.uniformisation.expMap v).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase K.val.toRingHom q)).counit.app D₀.group).left) = _
    rw [hj_fc]; rfl
  obtain ⟨y, hy, hjet⟩ := htan (τ, ())
  have hjet₀ : IsJet (fun v : P.Φ s × Unit → ℂ ↦ atGeneric U₀.expMap v ≫ π_int) 0
      (LinearMap.applyₗ (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ))
      (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ y.left) := by
    simp_rw [hproj_exp₀]; exact hjet
  obtain ⟨v_t, hv_inf, hv_t⟩ :=
    integralLieVector_of_integral_tangent K.val.toRingHom U₀ (Pi.single (τ, ()) (t τ)) y hy hjet₀
  refine ⟨v_t, hv_inf, fun W hW g ↦ (hv_t W hW g).trans
    (congrArg (deriv · 0) (funext fun c ↦ congrArg (PointFn.ofSection g (CommRingCat.of ℂ)) ?_))⟩
  rw [hU_eq]; congr 1; ext ⟨k, ⟨⟩⟩; by_cases hkt : k = τ <;> simp [hkt]

private lemma norm_coeff_chartParam_le_one_of_isIntegralLieVector
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (P.Φ s → ℂ)) (t : P.Φ s → ℂ)
    {V : A.left.Opens} (z : P.Φ s → Γ(A.left, V))
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    (hinteg_at : ∀ τ : P.Φ s, New.MarkedFrame.IsIntegralLieVector U (Pi.single τ (t τ)))
    (i j : P.Φ s) :
    ‖coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)‖ ≤ 1 := by
  obtain ⟨v_t, -, hv_t⟩ := hinteg_at j
  have hderiv_le :
      ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
        (atGeneric U.expMap (c • (Pi.single j (t j) : P.Φ s → ℂ)))) 0)‖ ≤ 1 := by
    rw [← hv_t V hzero (z i)]
    exact (PointFn.ofSection (z i) _ v_t.left).snd.property
  have h0V : LandsIn (atGeneric U.expMap (t * 0)) V := by
    rw [mul_zero, atGeneric_expMap_zero]; exact hzero.comp _
  have hline := (hx h0V).2 (PointFn.ofSection (z i)) (PointFn.isRegularOn_ofSection (z i)) (Pi.single j 1)
  have hchart_c1 : coeff (Finsupp.single j 1)
      (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i) =
      ιₚ (coeff (Finsupp.single j 1) (PointFn.ofSection (z i) _ x)) := by
    dsimp only [chartParam]
    rw [map_sub, coeff_map, coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
  have hsmul_eq (c : ℂ) : t * (c • (Pi.single j 1 : P.Φ s → ℂ)) =
      c • (Pi.single j (t j) : P.Φ s → ℂ) := by
    ext k; by_cases hkj : k = j <;> simp [hkj, mul_comm]
  rw [hchart_c1, coeff_single_one_eq_alongLine j, hline]
  simp_rw [hsmul_eq]
  rw [coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  exact hderiv_le

private lemma exists_norm_coeff_chartParam_eq_one_of_primitive
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (P.Φ s → ℂ)) (t : P.Φ s → ℂ)
    {V : A.left.Opens} {z : P.Φ s → Γ(A.left, V)}
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    (htan : ∀ i j : P.Φ s,
      ‖coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)‖ ≤ 1)
    (hprim_axis : ∀ τ : P.Φ s, ∃ (W : A.left.Opens) (f : PointFn A.left),
      LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) W ∧
      f.IsRegularOn W ∧
      ‖ιₚ (deriv (fun c : ℂ ↦ f (CommRingCat.of ℂ)
        (atGeneric U.expMap (c • (Pi.single τ (t τ) : P.Φ s → ℂ)))) 0)‖ = 1)
    (τ : P.Φ s) :
    ∃ i : P.Φ s,
      ‖coeff (Finsupp.single τ 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)‖ = 1 := by
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨J_pt, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (hzero.comp _)
  obtain ⟨hT₀_zero, hcmp⟩ := exists_compare_chartParam (U := U) (t := t) hV hz hzero hβ hx hJb hJV hJz hJ₀
  obtain ⟨W, f, hW, hf_reg, hf_deriv⟩ := hprim_axis τ
  have hJW : LandsIn J_pt W := New.MarkedFrame.landsIn_of_constantCoeff (by rw [hJ₀]; exact hW)
  have h0W : LandsIn (atGeneric U.expMap (t * 0)) W := by
    rw [mul_zero]; exact landsIn_atGeneric_zero_of_integralZero U hW
  have hxW : LandsIn x W := (hx h0W).1
  have hbase : (f _ x).map ιₚ = (seriesToCp (f _ J_pt)).subst (chartParam z β x) := by
    have h1 := hf_reg (CommRingCat.ofHom (MvPowerSeries.map (σ := P.Φ s) (ιₚ (p := p)))) x hxW
    have h2 := hf_reg (CommRingCat.ofHom (coordinatePullback (chartParam z β x) hT₀_zero)) J_pt hJW
    have hcoord : coordinatePullback (chartParam z β x) hT₀_zero (f _ J_pt) =
        (seriesToCp (f _ J_pt)).subst (chartParam z β x) :=
      substAlgHom_apply (hasSubst_of_constantCoeff_zero hT₀_zero) (seriesToCp (f _ J_pt))
    rw [← hcoord]
    exact h1.symm.trans ((congrArg (f _) hcmp).trans h2)
  have hflin : coeff (Finsupp.single τ 1) ((f _ x).map ιₚ) =
      ιₚ (deriv (fun c : ℂ ↦ f (CommRingCat.of ℂ)
        (atGeneric U.expMap (c • (Pi.single τ (t τ) : P.Φ s → ℂ)))) 0) := by
    have hline := (hx h0W).2 f hf_reg (Pi.single τ 1)
    have hsmul_eq (c : ℂ) : t * (c • (Pi.single τ 1 : P.Φ s → ℂ)) =
        c • (Pi.single τ (t τ) : P.Φ s → ℂ) := by
      ext k; by_cases hkt : k = τ <;> simp [hkt, mul_comm]
    rw [coeff_map, coeff_single_one_eq_alongLine τ, hline]
    simp_rw [hsmul_eq]
    rw [coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hsubst1 := coeff_single_one_subst_valRingCp (f _ J_pt) (chartParam z β x) hT₀_zero τ
  by_contra hno
  push Not at hno
  have hlt_all (i : P.Φ s) : ‖coeff (Finsupp.single τ 1) (chartParam z β x i)‖ < 1 :=
    lt_of_le_of_ne (htan i τ) (hno i)
  have hsum_lt : ∀ S_fin : Finset (P.Φ s),
      ‖∑ i ∈ S_fin, ((coeff (Finsupp.single i 1) (f _ J_pt) : valRingCp p) : ℂ_[p]) *
        coeff (Finsupp.single τ 1) (chartParam z β x i)‖ < 1 := fun S_fin ↦ by
    induction S_fin using Finset.induction_on with
    | empty => simp
    | @insert i S_fin hi ih =>
      rw [Finset.sum_insert hi]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ih)
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (coeff (Finsupp.single i 1) (f _ J_pt)).property)
        (hlt_all i)
  have heq := congrArg (fun g : MvPowerSeries (P.Φ s) ℂ_[p] ↦ ‖coeff (Finsupp.single τ 1) g‖) hbase
  rw [hflin, hf_deriv, hsubst1] at heq
  linarith [hsum_lt Finset.univ]

/-- **Corollary on the flagship `MarkedPrincipalCMStage` with `S.HasIntegralMarkedTangents`:**
at `t = M.s_upper`, `S.HasIntegralMarkedTangents (T := M)` (already carried by
`DivisibilityAssembly.MarkedStageDivisibilityInputs` for `markedSections`) ALSO discharges `htan`
automatically — leaving ONLY the unimodularity `hdet`, single-chart `hU`, and regular coordinates `gX`! -/
theorem HasCMCartierBounds.of_markedStage_integralTangents
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s M.K)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hinteg : S.HasIntegralMarkedTangents (T := M))
    {V : ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap
      (M.s_upper * w)) x)
    (hdet : ‖(Matrix.of fun i j : P.Φ s ↦
      coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (integralZero (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase M.K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (W_X : P.Φ s → ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens)
    (hW_X : ∀ τ, LandsIn (integralZero (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
      (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → PointFn ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn (W_X τ))
    (hgX_eq : ∀ τ, (M.X τ).map M.K.val.toRingHom = gX τ _ x) :
    M.HasCMCartierBounds hu :=
  HasCMCartierBounds.of_markedStage_etaleChart (hu := hu) M hp3 S par powers M.s_upper
    hV hz hzero x hx
    (norm_coeff_chartParam_le_one_of_isIntegralLieVector
      (principalCartierUniformisation S.principal S.uniformisation p) M.s_upper z hzero hx
      (isIntegralLieVector_of_integralJets S M.s_upper hinteg p))
    hdet i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_eq

private lemma isEtaleChart_baseChange {X S S' : Scheme.{0}} {f : X ⟶ S} (b : S' ⟶ S)
    {ι : Type} {V : X.Opens} {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) :
    let π := Limits.pullback.fst f b
    let f' := Limits.pullback.snd f b
    IsEtaleChart f' (π ⁻¹ᵁ V) (fun y : ι ↦ π.app V (z y)) := by
  intro π f' C D ψ hψ t x l hxV hxf hl
  have hsec_eq (R : CommRingCat) (u : Spec R ⟶ Limits.pullback f b) (y : ι) :
      PointFn.ofSection (π.app V (z y)) R u = PointFn.ofSection (z y) R (u ≫ π) := by
    by_cases hu : LandsIn u (π ⁻¹ᵁ V)
    · rw [Scheme.Hom.app_eq_appLE]; exact PointFn.ofSection_appLE π le_rfl (z y) hu
    · have hu' : ¬ LandsIn (u ≫ π) V := fun h ↦ hu (landsIn_preimage.mpr h)
      rw [PointFn.ofSection_eq_zero hu, PointFn.ofSection_eq_zero hu']
  have hl' : ψ ∘ l = (fun s ↦ PointFn.ofSection s D (x ≫ π)) ∘ z := by
    funext i
    have hi := congrFun hl i
    simp only [Function.comp_apply] at hi ⊢
    rw [hi, hsec_eq D x i]
  obtain ⟨y₀, ⟨hy₀_red, hy₀_z⟩, hy₀_uniq⟩ :=
    hz (x ≫ π) l (landsIn_preimage.mp hxV)
      (by rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hxf, Category.assoc]) hl'
  let y_left : Spec C ⟶ Limits.pullback f b := Limits.pullback.lift y₀.left t y₀.w
  let y : Over.mk t ⟶ Over.mk f' := Over.homMk y_left (Limits.pullback.lift_snd ..)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · apply Limits.pullback.hom_ext
    · change (Spec.map ψ ≫ y_left) ≫ π = x ≫ π
      rw [Category.assoc, Limits.pullback.lift_fst]; exact hy₀_red
    · change (Spec.map ψ ≫ y_left) ≫ f' = x ≫ f'
      rw [Category.assoc, Limits.pullback.lift_snd, hxf]
  · funext j
    simp only [Function.comp_apply]
    rw [hsec_eq C y.left j]
    change PointFn.ofSection (z j) C (y_left ≫ π) = l j
    rw [Limits.pullback.lift_fst]
    exact congrFun hy₀_z j
  · rintro y' ⟨hy'_red, hy'_z⟩
    let y'₀ : Over.mk (t ≫ b) ⟶ Over.mk f :=
      Over.homMk (y'.left ≫ π) (by
        change (y'.left ≫ Limits.pullback.fst f b) ≫ f = t ≫ b
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ b) y'.w)
    have hy'₀_eq : y'₀ = y₀ := hy₀_uniq y'₀ ⟨by
      change Spec.map ψ ≫ y'.left ≫ π = x ≫ π
      rw [← Category.assoc, hy'_red], by
      funext j
      simpa only [Function.comp_apply, y'₀, Over.homMk_left, hsec_eq C y'.left j] using congrFun hy'_z j⟩
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · change y'.left ≫ π = y_left ≫ π
      rw [Limits.pullback.lift_fst]
      exact congrArg CommaMorphism.left hy'₀_eq
    · change y'.left ≫ f' = y_left ≫ f'
      rw [Limits.pullback.lift_snd]
      exact y'.w

private lemma constSection_eval
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    {V : A.left.Opens} (c : embValRing (p := p))
    {R' : CommRingCat} (q : Spec R' ⟶ A.left) (hq : LandsIn q V)
    (φ : embValRing (p := p) →+* R') (hφ : q ≫ A.hom = Spec.map (CommRingCat.ofHom φ)) :
    PointFn.ofSection
      (A.hom.appLE ⊤ V (fun _ _ ↦ trivial)
        ((Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv c))
      R' q = φ c := by
  have hle : V ≤ A.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  rw [PointFn.ofSection_appLE A.hom hle _ hq, hφ]
  simp only [PointFn.ofSection, landsIn_top, ↓reduceDIte]
  exact congrArg (fun f : CommRingCat.of (embValRing (p := p)) ⟶ R' ↦ f c)
    (by simp :
      (Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv ≫
        (Spec.map (CommRingCat.ofHom φ)).appTop ≫ (Scheme.ΓSpecIso R').hom = CommRingCat.ofHom φ)

private lemma taylorPoint_comp_hom
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (P.Φ s → ℂ)) (t : P.Φ s → ℂ)
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    x ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) := by
  have hx_comp := hx.comp_hom A.hom
  have hconst (w : P.Φ s → ℂ) :
      atGeneric U.expMap (t * w) ≫ A.hom = ValuativeArc.genericPt (O := embValRing (p := p)) :=
    Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap (t * w))
  have htriv : IsTaylorPoint (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t * w) ≫ A.hom)
      (specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ))) := by
    intro U' hU'
    refine ⟨?_, fun g hg v ↦ ?_⟩
    · apply New.MarkedFrame.landsIn_of_constantCoeff
      have hc : specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := ℂ)) ≫
          specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) =
          ValuativeArc.genericPt (O := embValRing (p := p)) := by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp))
      rw [hc]; exact (hconst 0) ▸ hU'
    · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.C (σ := P.Φ s) (R := ℂ)))
        (ValuativeArc.genericPt (O := embValRing (p := p))) ((hconst 0) ▸ hU')
      have hcomp_eq : Spec.map (CommRingCat.ofHom (MvPowerSeries.C (σ := P.Φ s) (R := ℂ))) ≫
          ValuativeArc.genericPt (O := embValRing (p := p)) =
          specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) := by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]; rfl
      rw [hcomp_eq] at h1
      rw [h1]
      change alongLine v (MvPowerSeries.C (g (CommRingCat.of ℂ) ValuativeArc.genericPt)) = _
      rw [alongLine_C]
      simp_rw [hconst]
      exact (taylorAtZero_const _).symm
  exact hx_comp.unique htriv

private lemma exists_pullback_globalEtaleChart_data
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (M : ERH.ThetaModel P s)
    (S : MarkedPrincipalCMStage P s K₀)
    (V₀ : S.principal.group.left.Opens) (hV₀ : IsAffineOpen V₀)
    (z₀ : P.Φ s → Γ(S.principal.group.left, V₀)) (hz₀ : IsEtaleChart S.principal.group.hom V₀ z₀)
    (h0_V₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ S.principal.group).left V₀)
    (hX : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      alongLine v ((M.X j).map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z₀ j) (CommRingCat.of ℂ)
              (S.chart.point (fun y ↦ c * (M.s_upper y.1 * v y.1))) -
            PointFn.ofSection (z₀ j) (CommRingCat.of ℂ) (S.chart.point 0))) :
    let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let β := New.Parameters.embValRingToValRingCp (p := p)
    let π_int : A.left ⟶ S.principal.group.left :=
      Limits.pullback.fst S.principal.group.hom (integralBase K₀.val.toRingHom p)
    let V : A.left.Opens := π_int ⁻¹ᵁ V₀
    let z : P.Φ s → Γ(A.left, V) := fun j ↦ π_int.app V₀ (z₀ j)
    IsAffineOpen V ∧ IsEtaleChart A.hom V z ∧
      LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V ∧
      ∃ (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
        (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (M.s_upper * w)) x)
        (gX : P.Φ s → PointFn A.left)
        (_ : ∀ τ, (gX τ).IsRegularOn V),
        (∀ τ, (M.X τ).map M.K.val.toRingHom = gX τ _ x) ∧
        (∀ τ, chartParam z β x τ = (M.X τ).map (ιₚ.comp M.K.val.toRingHom)) := by
  intro A U β π_int V z
  let D₀ := S.principal
  let : ModuleObj ℤ D₀.group := New.instModuleObjInt
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  have hπ_aff : IsAffineHom π_int :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback D₀.group.hom (integralBase K₀.val.toRingHom p)).flip
      inferInstance
  have hV : IsAffineOpen V := hV₀.preimage π_int
  have hz : IsEtaleChart A.hom V z := isEtaleChart_baseChange (integralBase K₀.val.toRingHom p) hz₀
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K₀.val.toRingHom) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K₀.val.toRingHom p) (A := D₀.group)
  have hzero_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ π_int =
      integralBase K₀.val.toRingHom p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D₀.group).left := by
    have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ D₀.group)
    rw [map_zero] at h; exact h
  have hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V :=
    landsIn_preimage.mpr (hzero_pi ▸ h0_V₀.comp _)
  let lin_s : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    ContinuousLinearMap.pi fun τ ↦ M.s_upper τ • ContinuousLinearMap.proj (R := ℂ) τ
  have hhol_s : HolomorphicAt (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) 0 := by
    have hfun : (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (M.s_upper * w)) =
        fun w ↦ atGeneric U.expMap (lin_s w) := funext fun _ ↦ rfl
    rw [hfun]
    have h0 : lin_s 0 = 0 := map_zero lin_s
    have hU0 : HolomorphicAt (fun w ↦ atGeneric U.expMap w) (lin_s 0) := by rw [h0]; exact U.holomorphicAt 0
    exact hU0.comp (lin_s.analyticAt 0)
  obtain ⟨x, hx⟩ := exists_isTaylorPoint (fun w ↦ atGeneric U.expMap (M.s_upper * w)) hhol_s
  let c₀ (τ : P.Φ s) : embValRing (p := p) :=
    PointFn.ofSection (z τ) (CommRingCat.of (embValRing (p := p)))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left
  have hle_top : V ≤ A.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  let s_const (τ : P.Φ s) : Γ(A.left, V) :=
    A.hom.appLE ⊤ V hle_top
      ((Scheme.ΓSpecIso (CommRingCat.of (embValRing (p := p)))).inv (c₀ τ))
  let gX (τ : P.Φ s) : PointFn A.left := PointFn.ofSection (z τ - s_const τ)
  have hgX_reg (τ : P.Φ s) : (gX τ).IsRegularOn V := PointFn.isRegularOn_ofSection (z τ - s_const τ)
  have hofSec_sub {R : CommRingCat} (s₁ s₂ : Γ(A.left, V)) {q : Spec R ⟶ A.left} (hq : LandsIn q V) :
      PointFn.ofSection (s₁ - s₂) R q = PointFn.ofSection s₁ R q - PointFn.ofSection s₂ R q := by
    have _ := hq; simp [PointFn.ofSection]
  obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase K₀.val.toRingHom p = complexBase K₀.val.toRingHom)
  have hpt_eq (w : P.Φ s → ℂ) : atGeneric U.expMap w ≫ π_int = S.chart.point (fun y ↦ w y.1) := by
    rw [principalCartierUniformisation_generic D₀ S.uniformisation hj_fc, Category.assoc]
    change (S.uniformisation.expMap fun i ↦ w i.1).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app D₀.group).left) = _
    rw [hj_fc]; rfl
  have h0V_at0 : LandsIn (atGeneric U.expMap 0) V := by rw [atGeneric_expMap_zero]; exact hzero.comp _
  have hsec_at0 (τ : P.Φ s) :
      algebraMap (embValRing (p := p)) ℂ (c₀ τ) =
        PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (S.chart.point 0) := by
    have h1 := PointFn.isRegularOn_ofSection (z τ)
      (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ))
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left hzero
    have h0_eq : Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left =
        atGeneric U.expMap 0 := (atGeneric_expMap_zero U).symm
    rw [h0_eq] at h1
    rw [show algebraMap (embValRing (p := p)) ℂ (c₀ τ) = PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap 0) from h1.symm]
    dsimp only [z]
    rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE π_int le_rfl (z₀ τ) h0V_at0, hpt_eq 0]; rfl
  have hgX_eval (τ : P.Φ s) (w : P.Φ s → ℂ) (hw : LandsIn (atGeneric U.expMap w) V) :
      gX τ (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (S.chart.point (fun y ↦ w y.1)) -
          PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (S.chart.point 0) := by
    change PointFn.ofSection (z τ - s_const τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) = _
    rw [hofSec_sub (z τ) (s_const τ) hw]
    have hz_w : PointFn.ofSection (z τ) (CommRingCat.of ℂ) (atGeneric U.expMap w) =
        PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ) (S.chart.point (fun y ↦ w y.1)) := by
      dsimp only [z]
      rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE π_int le_rfl (z₀ τ) hw, hpt_eq w]
    have hbase_w : atGeneric U.expMap w ≫ A.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) :=
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap w)
    rw [hz_w, constSection_eval (c₀ τ) (atGeneric U.expMap w) hw (algebraMap (embValRing (p := p)) ℂ) hbase_w, hsec_at0]
  have h0V' : LandsIn (atGeneric U.expMap (M.s_upper * 0)) V := by rw [mul_zero]; exact h0V_at0
  have hgX_eq (τ : P.Φ s) : (M.X τ).map M.K.val.toRingHom = gX τ _ x := by
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v ((M.X τ).map M.K.val.toRingHom) = alongLine v (gX τ _ x)
    rw [hX τ v, (hx h0V').2 (gX τ) (hgX_reg τ) v]
    apply taylorAtZero_eq_of_germ
    have hnear := (hhol_s (hgX_reg τ) h0V').1
    have hcont : Continuous (fun c : ℂ ↦ c • v) := continuous_id.smul continuous_const
    have ht : Filter.Tendsto (fun c : ℂ ↦ c • v) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hnear] with c hc
    rw [hgX_eval τ _ hc]
    congr 1
    exact congrArg (PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ))
      (congrArg S.chart.point (funext fun ⟨y, ⟨⟩⟩ ↦ by simp [mul_left_comm]))
  have hx_hom : x ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) :=
    taylorPoint_comp_hom U M.s_upper hx
  have hchart_eq_X (τ : P.Φ s) :
      chartParam z β x τ = (M.X τ).map (ιₚ.comp M.K.val.toRingHom) := by
    have hxV : LandsIn x V := (hx h0V').1
    have hgX_x : gX τ _ x = PointFn.ofSection (z τ) _ x -
        MvPowerSeries.C (algebraMap (embValRing (p := p)) ℂ (c₀ τ)) := by
      change PointFn.ofSection (z τ - s_const τ) _ x = _
      rw [hofSec_sub (z τ) (s_const τ) hxV,
        constSection_eval (c₀ τ) x hxV ((MvPowerSeries.C (σ := P.Φ s) (R := ℂ)).comp (algebraMap (embValRing (p := p)) ℂ)) hx_hom]
      rfl
    have hc_beta : PointFn.ofSection (z τ) _ (integralZero (A := A) β) = β (c₀ τ) :=
      PointFn.isRegularOn_ofSection (z τ) (CommRingCat.ofHom β) _ hzero
    rw [← MvPowerSeries.map_map, hgX_eq τ, hgX_x, map_sub, map_C, ← hβ (c₀ τ)]
    dsimp only [chartParam]; rw [hc_beta]
  exact ⟨hV, hz, hzero, x, hx, gX, hgX_reg, hgX_eq, hchart_eq_X⟩

/-- **GLOBAL-CHART `cmField_bounds` ON `MarkedPrincipalCMStage P s K₀` (1-to-1 with
`StageModelFromPrincipal` & `TM`-independent `ERH.physicalCMStage`!):**
for ANY coefficient field `K₀ : IntermediateField ℚ ℂ` (ZERO `K₀ = M.K` required!), ANY
`S : MarkedPrincipalCMStage P s K₀`, ANY `M : ERH.ThetaModel P s`, and ONE global affine étale
chart `(i₀, V₀, z₀)` around `0` on `S.principal.group` over `Spec (𝓞 K₀)` (with `V₀ ≤ S.principal.line.opens i₀`,
`hU` reading `M.U`, `hX` reading `M.X` via `z₀ - z₀(0)`, `htan`, and the single unimodularity
condition `hdet : ‖ιₚ (M.K.val (det J))‖ = 1` at `p`), discharges **`M.HasCMCartierBounds hu`**
(ALL FOUR CLAUSES `C/END-12..15` of `cmField_bounds`) for every good unramified odd prime `p`
(`3 ≤ p`) of every residue degree `f_w ≥ 1` — with **ZERO per-prime chart/point/open/regular-function
hypotheses (`V_p, z_p, x, hx, hi₀_int, W_X, gX`), ZERO `h₁`, ZERO triple point, ZERO `hcomp`**! -/
theorem HasCMCartierBounds.of_markedStage_globalEtaleChart
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s K₀)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (i₀ : S.principal.chart)
    (V₀ : S.principal.group.left.Opens) (hV₀ : IsAffineOpen V₀) (hV₀_le : V₀ ≤ S.principal.line.opens i₀)
    (z₀ : P.Φ s → Γ(S.principal.group.left, V₀)) (hz₀ : IsEtaleChart S.principal.group.hom V₀ z₀)
    (h0_V₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ S.principal.group).left V₀)
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (hX : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      alongLine v ((M.X j).map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z₀ j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
                (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                (powers.signedDivisor S.lattice par)).point (fun y ↦ c * (M.s_upper y.1 * v y.1))) -
            PointFn.ofSection (z₀ j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
                (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                (powers.signedDivisor S.lattice par)).point 0)))
    (htan : ∀ τ τ' : P.Φ s, ‖ιₚ (M.K.val (coeff (Finsupp.single τ' 1) (M.X τ)))‖ ≤ 1)
    (hdet : ‖ιₚ (M.K.val (Matrix.of fun τ τ' : P.Φ s ↦
      coeff (Finsupp.single τ' 1) (M.X τ)).det)‖ = 1) :
    M.HasCMCartierBounds hu := by
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
  let π_int : A.left ⟶ S.principal.group.left :=
    Limits.pullback.fst S.principal.group.hom (integralBase K₀.val.toRingHom p)
  let V : A.left.Opens := π_int ⁻¹ᵁ V₀
  let z : P.Φ s → Γ(A.left, V) := fun j ↦ π_int.app V₀ (z₀ j)
  let β := New.Parameters.embValRingToValRingCp (p := p)
  obtain ⟨hV, hz, hzero, x, hx, gX, hgX_reg, hgX_eq, hchart_eq_X⟩ :=
    exists_pullback_globalEtaleChart_data (p := p) M S V₀ hV₀ z₀ hz₀ h0_V₀ hX
  have hi₀_int : LandsIn (integralZero (A := A) β ≫
      ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀) :=
    (landsIn_preimage.mp (hzero.comp _)).mono hV₀_le
  have htan' (i j : P.Φ s) :
      ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    rw [hchart_eq_X i, coeff_map]; exact htan i j
  have hdet' : ‖(Matrix.of fun i j : P.Φ s ↦
      coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 := by
    have hmat_eq : (Matrix.of fun i j : P.Φ s ↦
        coeff (Finsupp.single j 1) (chartParam z β x i)) =
        (ιₚ.comp M.K.val.toRingHom).mapMatrix (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (M.X i)) := by
      ext i j
      change coeff (Finsupp.single j 1) (chartParam z β x i) =
        (ιₚ.comp M.K.val.toRingHom) (coeff (Finsupp.single j 1) (M.X i))
      rw [hchart_eq_X i, coeff_map]
    rw [hmat_eq, ← RingHom.map_det]
    exact hdet
  exact HasCMCartierBounds.of_markedStage_etaleChart (hu := hu) M hp3 S par powers M.s_upper
    hV hz hzero x hx htan' hdet' i₀ hi₀_int hU (fun _ ↦ V) (fun _ ↦ hzero.comp _) gX hgX_reg hgX_eq

/-- **Global-chart `cmField_bounds` with `S.HasIntegralMarkedTangents` (ZERO `htan` too!):**
on `S : MarkedPrincipalCMStage P s M.K` carrying `S.HasIntegralMarkedTangents (T := M)`,
combines `of_markedStage_globalEtaleChart` with `of_markedStage_integralTangents` so ONLY
the global affine étale chart `(i₀, V₀, z₀)`, `hU`, `hX`, and the single unimodularity scalar
`hdet : ‖ιₚ (M.K.val (det J))‖ = 1` are needed! -/
theorem HasCMCartierBounds.of_markedStage_globalEtaleChart_of_integralTangents
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s M.K)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hinteg : S.HasIntegralMarkedTangents (T := M))
    (i₀ : S.principal.chart)
    (V₀ : S.principal.group.left.Opens) (hV₀ : IsAffineOpen V₀) (hV₀_le : V₀ ≤ S.principal.line.opens i₀)
    (z₀ : P.Φ s → Γ(S.principal.group.left, V₀)) (hz₀ : IsEtaleChart S.principal.group.hom V₀ z₀)
    (h0_V₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 M.K)))) ⟶ S.principal.group).left V₀)
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (hX : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      alongLine v ((M.X j).map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z₀ j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
                (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                (powers.signedDivisor S.lattice par)).point (fun y ↦ c * (M.s_upper y.1 * v y.1))) -
            PointFn.ofSection (z₀ j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
                (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                (powers.signedDivisor S.lattice par)).point 0)))
    (hdet : ‖ιₚ (M.K.val (Matrix.of fun τ τ' : P.Φ s ↦
      coeff (Finsupp.single τ' 1) (M.X τ)).det)‖ = 1) :
    M.HasCMCartierBounds hu := by
  let A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group
  let π_int : A.left ⟶ S.principal.group.left :=
    Limits.pullback.fst S.principal.group.hom (integralBase M.K.val.toRingHom p)
  let V : A.left.Opens := π_int ⁻¹ᵁ V₀
  let z : P.Φ s → Γ(A.left, V) := fun j ↦ π_int.app V₀ (z₀ j)
  let β := New.Parameters.embValRingToValRingCp (p := p)
  obtain ⟨hV, hz, hzero, x, hx, gX, hgX_reg, hgX_eq, hchart_eq_X⟩ :=
    exists_pullback_globalEtaleChart_data (p := p) M S V₀ hV₀ z₀ hz₀ h0_V₀ hX
  have hi₀_int : LandsIn (integralZero (A := A) β ≫
      ((Over.mapPullbackAdj (integralBase M.K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀) :=
    (landsIn_preimage.mp (hzero.comp _)).mono hV₀_le
  have hdet' : ‖(Matrix.of fun i j : P.Φ s ↦
      coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 := by
    have hmat_eq : (Matrix.of fun i j : P.Φ s ↦
        coeff (Finsupp.single j 1) (chartParam z β x i)) =
        (ιₚ.comp M.K.val.toRingHom).mapMatrix (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (M.X i)) := by
      ext i j
      change coeff (Finsupp.single j 1) (chartParam z β x i) =
        (ιₚ.comp M.K.val.toRingHom) (coeff (Finsupp.single j 1) (M.X i))
      rw [hchart_eq_X i, coeff_map]
    rw [hmat_eq, ← RingHom.map_det]
    exact hdet
  exact HasCMCartierBounds.of_markedStage_integralTangents (hu := hu) M hp3 S par powers hinteg
    hV hz hzero x hx hdet' i₀ hi₀_int hU (fun _ ↦ V) (fun _ ↦ hzero.comp _) gX hgX_reg hgX_eq

/-! ### Eliminating the global `g × g` determinant `hdet` via 1-dimensional per-mark primitivity -/

omit [PadicPlace p] in
private lemma norm_sub_eq_one_of_rootOfUnity_ne {N : ℕ} (hN_cop : p.Coprime N)
    {u₁ u₂ : ℂ_[p]ˣ} (hu₁ : u₁ ^ N = 1) (hu₂ : u₂ ^ N = 1) (hne : u₁ ≠ u₂) :
    ‖(u₁ : ℂ_[p]) - (u₂ : ℂ_[p])‖ = 1 := by
  have hN_ne : N ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hN_cop)
  have hnorm_unit (u : ℂ_[p]ˣ) (hu : u ^ N = 1) : ‖(u : ℂ_[p])‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN_ne).mp
      ((norm_pow _ _).symm.trans (by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one, norm_one]))
  have h1 : ‖(u₁ : ℂ_[p])‖ = 1 := hnorm_unit u₁ hu₁
  have h2 : ‖(u₂ : ℂ_[p])‖ = 1 := hnorm_unit u₂ hu₂
  have hle : ‖(u₁ : ℂ_[p]) - (u₂ : ℂ_[p])‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, h1, h2]; simp)
  by_contra hne1
  have hlt : ‖(u₁ : ℂ_[p]) - (u₂ : ℂ_[p])‖ < 1 := lt_of_le_of_ne hle hne1
  let ζ : ℂ_[p] := (u₁ : ℂ_[p]) * ((u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p])
  have hζ_ne1 : ζ ≠ 1 := fun h ↦ hne (Units.ext (by
    have hmul := congrArg (· * (u₂ : ℂ_[p])) h
    simpa [ζ, mul_assoc] using hmul))
  have hζ_pow : ζ ^ N = 1 := by
    change ((u₁ * u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ N = 1
    rw [← Units.val_pow_eq_pow_val, mul_pow, hu₁, inv_pow, hu₂, inv_one, mul_one, Units.val_one]
  have hζ_sub_lt : ‖ζ - 1‖ < 1 := by
    have hrew : ζ - 1 = ((u₁ : ℂ_[p]) - (u₂ : ℂ_[p])) * ((u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) := by
      dsimp only [ζ]; rw [sub_mul]; simp
    have hu₂_inv : ‖((u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 := by
      have hprod := congrArg (fun x : ℂ_[p] ↦ ‖x‖) (show (u₂ : ℂ_[p]) * ((u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = 1 by simp)
      rw [norm_mul, h2, one_mul, norm_one] at hprod; exact hprod
    rw [hrew, norm_mul, hu₂_inv, mul_one]; exact hlt
  have hsum0 : ∑ k ∈ Finset.range N, ζ ^ k = 0 := by
    have hgeom := geom_sum_mul ζ N
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hζ_norm : ‖ζ‖ = 1 := by
    change ‖(u₁ : ℂ_[p]) * ((u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p])‖ = 1
    have hu₂_inv : ‖((u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 := by
      have hprod := congrArg (fun x : ℂ_[p] ↦ ‖x‖) (show (u₂ : ℂ_[p]) * ((u₂⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = 1 by simp)
      rw [norm_mul, h2, one_mul, norm_one] at hprod; exact hprod
    rw [norm_mul, h1, hu₂_inv, mul_one]
  have hterm_lt (k : ℕ) : ‖ζ ^ k - 1‖ < 1 := by
    rw [← geom_sum_mul ζ k, norm_mul]
    have hsum_le : ‖∑ j ∈ Finset.range k, ζ ^ j‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_)
      rw [norm_pow, hζ_norm, one_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hsum_le) hζ_sub_lt
  have hdiff_lt : ‖(∑ k ∈ Finset.range N, ζ ^ k) - (N : ℂ_[p])‖ < 1 := by
    have hN_sum : (N : ℂ_[p]) = ∑ _k ∈ Finset.range N, (1 : ℂ_[p]) := by simp
    rw [hN_sum, ← Finset.sum_sub_distrib]
    have hsum_lt : ∀ S : Finset ℕ, ‖∑ k ∈ S, (ζ ^ k - 1)‖ < 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hk ih =>
        rw [Finset.sum_insert hk]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hterm_lt k) ih)
    exact hsum_lt (Finset.range N)
  rw [hsum0, zero_sub, norm_neg] at hdiff_lt
  have hN_norm : ‖(N : ℂ_[p])‖ = 1 := hN_cop.norm_natCast_eq_one ℂ_[p]
  linarith

omit [Fact p.Prime] [PadicPlace p] in
private lemma exists_frob_sep_unit {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (hp3 : 3 ≤ p) (hd : 0 < d) (hcard : Fintype.card K = p ^ d) :
    ∃ g : Kˣ, g ≠ 1 ∧ ∀ x₁ x₂ : Fin d, x₁ ≠ x₂ → g ^ p ^ x₁.1 ≠ g ^ p ^ x₂.1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ d - 1 := by
    have h1 : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hp_ge2 : 2 ≤ p ^ d - 1 := by
    have hpow : p ≤ p ^ d := Nat.le_self_pow hd.ne' p
    omega
  refine ⟨g, fun h1 ↦ by rw [h1, orderOf_one] at hord; omega, fun x₁ x₂ hne heq ↦ ?_⟩
  have hcase (a b : Fin d) (hab : a.1 < b.1) (he : g ^ p ^ a.1 = g ^ p ^ b.1) : False := by
    have hp_lt : p ^ a.1 < p ^ b.1 := Nat.pow_lt_pow_right (by omega) hab
    have hpow1 : g ^ (p ^ b.1 - p ^ a.1) = 1 := by
      apply mul_right_cancel (b := g ^ p ^ a.1)
      rw [← pow_add, Nat.sub_add_cancel hp_lt.le, one_mul, he]
    have hdvd : p ^ d - 1 ∣ p ^ b.1 - p ^ a.1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
    have hle : p ^ d - 1 ≤ p ^ b.1 - p ^ a.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_lt) hdvd
    have hb_le : p ^ b.1 ≤ p ^ (d - 1) := Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt b.2)
    have hpa_pos : 1 ≤ p ^ a.1 := Nat.one_le_pow _ _ (by omega)
    have hstrict : p ^ (d - 1) < p ^ d := Nat.pow_lt_pow_right (by omega) (Nat.sub_lt hd zero_lt_one)
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hcase x₁ x₂ hlt heq
  · exact hcase x₂ x₁ hgt heq.symm

/-- **Unramified residue separation for CM embeddings:** at every unramified odd prime `p` (`3 ≤ p`,
`hu`), any two distinct marks `τ₁ ≠ τ₂ : P.Φ s` are separated modulo the maximal ideal of `valRingCp p`
by an algebraic integer `a : 𝓞 (P.E s)` (`‖ιₚ (Φ τ₁ a) - ιₚ (Φ τ₂ a)‖ = 1`). -/
theorem exists_sep_norm_eq_one_of_unramified
    (hp3 : 3 ≤ p)
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    {τ₁ τ₂ : P.Φ s} (hne : τ₁ ≠ τ₂) :
    ∃ a : 𝓞 (P.E s), ‖ιₚ (Φ τ₁ (a : P.E s)) - ιₚ (Φ τ₂ (a : P.E s))‖ = 1 := by
  let E := P.E s
  let W := cmFieldTorusWord E p hu
  let e := cmFieldTorusEquiv E p hu
  have hphi_ne : Φ τ₁ ≠ Φ τ₂ := fun h ↦ hne (by
    have h1 := congrArg InfinitePlace.mk h
    simpa [InfinitePlace.mk_embedding] using h1)
  have he_ne : e (Φ τ₁) ≠ e (Φ τ₂) := fun h ↦ hphi_ne (e.injective h)
  let f₀ : ℕ := (∏ i : CMInertPlace E p, (2 * W.m i)) * (∏ j : CMSplitPair E p, W.h j)
  have hf₀_pos : 0 < f₀ :=
    Nat.mul_pos (Finset.prod_pos fun i _ ↦ by have := W.hm i; omega)
      (Finset.prod_pos fun j _ ↦ W.hh j)
  have hN_cop : p.Coprime (p ^ f₀ - 1) := by
    have hp_ge : 1 ≤ p ^ f₀ := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd p (p ^ f₀ - 1) ∣ p ^ f₀ :=
      (Nat.gcd_dvd_left p (p ^ f₀ - 1)).trans (dvd_pow_self p hf₀_pos.ne')
    have h2 : Nat.gcd p (p ^ f₀ - 1) ∣ p ^ f₀ - 1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd p (p ^ f₀ - 1) ∣ p ^ f₀ - (p ^ f₀ - 1) := Nat.dvd_sub h1 h2
    rw [Nat.sub_sub_self hp_ge] at h3
    exact Nat.dvd_one.mp h3
  have hemb_inl (σ : E →+* ℂ) (η : cmFullTorus E p) (i : CMInertPlace E p) (x : Fin (2 * W.m i))
      (h : e σ = Sum.inl ⟨i, x⟩) :
      embFullTorusWeight hu σ η = teichmullerInert E p hu i (η.1 i) ^ p ^ x.1 := by
    unfold embFullTorusWeight
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [show cmFieldTorusEquiv E p hu σ = Sum.inl ⟨i, x⟩ from h]
  have hemb_inr_false (σ : E →+* ℂ) (η : cmFullTorus E p) (j : CMSplitPair E p) (x : Fin (W.h j))
      (h : e σ = Sum.inr ⟨j, x, false⟩) :
      embFullTorusWeight hu σ η = teichmullerSplit E p hu j (η.2 j).1 ^ p ^ x.1 := by
    unfold embFullTorusWeight
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [show cmFieldTorusEquiv E p hu σ = Sum.inr ⟨j, x, false⟩ from h]
  have hemb_inr_true (σ : E →+* ℂ) (η : cmFullTorus E p) (j : CMSplitPair E p) (x : Fin (W.h j))
      (h : e σ = Sum.inr ⟨j, x, true⟩) :
      embFullTorusWeight hu σ η = teichmullerSplit E p hu j (η.2 j).2 ^ p ^ x.1 := by
    unfold embFullTorusWeight
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [show cmFieldTorusEquiv E p hu σ = Sum.inr ⟨j, x, true⟩ from h]
  -- Construct `η : cmFullTorus E p` separating `e (Φ τ₁)` and `e (Φ τ₂)`.
  have hex_eta : ∃ η : cmFullTorus E p,
      embFullTorusWeight hu (Φ τ₁) η ≠ embFullTorusWeight hu (Φ τ₂) η := by
    have h_inert (i : CMInertPlace E p) :
        ∃ g : (CMResFieldInert E p i)ˣ, g ≠ 1 ∧ ∀ x₁ x₂ : Fin (2 * W.m i), x₁ ≠ x₂ → g ^ p ^ x₁.1 ≠ g ^ p ^ x₂.1 := by
      let _ : Fintype (CMResFieldInert E p i) := instFintypeCMResFieldInert i
      exact exists_frob_sep_unit (K := CMResFieldInert E p i) hp3 (by have := W.hm i; omega)
        (@card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i))
    have h_split (j : CMSplitPair E p) :
        ∃ g : (CMResFieldSplit E p j)ˣ, g ≠ 1 ∧ ∀ x₁ x₂ : Fin (W.h j), x₁ ≠ x₂ → g ^ p ^ x₁.1 ≠ g ^ p ^ x₂.1 := by
      let _ : Fintype (CMResFieldSplit E p j) := instFintypeCMResFieldSplit j
      exact exists_frob_sep_unit (K := CMResFieldSplit E p j) hp3 (W.hh j)
        (@card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j))
    cases h1 : e (Φ τ₁) with
    | inl p1 =>
      rcases p1 with ⟨i₁, x₁⟩
      obtain ⟨g, hg_ne1, hg_sep⟩ := h_inert i₁
      let η : cmFullTorus E p := (fun i ↦ if hi : i = i₁ then hi ▸ g else 1, fun _ ↦ (1, 1))
      have hpow_ne1_i : g ^ p ^ x₁.1 ≠ 1 := by
        let _ : Fintype (CMResFieldInert E p i₁) := instFintypeCMResFieldInert i₁
        intro hpow1
        have hord_dvd : orderOf g ∣ p ^ x₁.1 := orderOf_dvd_of_pow_eq_one hpow1
        have hcop : (orderOf g).Coprime (p ^ x₁.1) := by
          have hcard_u : Fintype.card (CMResFieldInert E p i₁)ˣ = p ^ (2 * W.m i₁) - 1 := by
            rw [Fintype.card_units]
            exact congrArg (· - 1) (@card_resField_inert E _ _ p _ _ hu i₁ (instFintypeCMResFieldInert i₁))
          have hdvd_c : orderOf g ∣ p ^ (2 * W.m i₁) - 1 := hcard_u ▸ orderOf_dvd_card
          have hcop_p : p.Coprime (p ^ (2 * W.m i₁) - 1) := by
            have hpos : 0 < 2 * W.m i₁ := by have := W.hm i₁; omega
            have hge : 1 ≤ p ^ (2 * W.m i₁) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
            rw [Nat.coprime_iff_gcd_eq_one]
            have h1' : Nat.gcd p (p ^ (2 * W.m i₁) - 1) ∣ p ^ (2 * W.m i₁) :=
              (Nat.gcd_dvd_left p (p ^ (2 * W.m i₁) - 1)).trans (dvd_pow_self p hpos.ne')
            have h3 := Nat.dvd_sub h1' (Nat.gcd_dvd_right p _)
            rw [Nat.sub_sub_self hge] at h3; exact Nat.dvd_one.mp h3
          exact (hcop_p.symm.coprime_dvd_left hdvd_c).pow_right x₁.1
        exact hg_ne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simp [hord_dvd]))))
      refine ⟨η, ?_⟩
      rw [hemb_inl _ η i₁ x₁ h1]
      cases h2 : e (Φ τ₂) with
      | inl p2 =>
        rcases p2 with ⟨i₂, x₂⟩
        rw [hemb_inl _ η i₂ x₂ h2]
        by_cases hi : i₂ = i₁
        · subst hi
          have hx_ne : x₁ ≠ x₂ := fun hx ↦ he_ne (by rw [h1, h2, hx])
          simp only [η, ↓reduceDIte, ← map_pow]
          exact fun h ↦ hg_sep x₁ x₂ hx_ne (teichmullerInert_injective E p hu i₂ h)
        · simp only [η, ↓reduceDIte, dite_eq_right hi, map_one, one_pow, ← map_pow]
          exact fun h ↦ hpow_ne1_i (teichmullerInert_injective E p hu i₁ (h.trans (map_one _).symm))
      | inr p2 =>
        rcases p2 with ⟨j₂, x₂, o₂⟩
        cases o₂ with
        | false =>
          rw [hemb_inr_false _ η j₂ x₂ h2]
          simp only [η, ↓reduceDIte, map_one, one_pow, ← map_pow]
          exact fun h ↦ hpow_ne1_i (teichmullerInert_injective E p hu i₁ (h.trans (map_one _).symm))
        | true =>
          rw [hemb_inr_true _ η j₂ x₂ h2]
          simp only [η, ↓reduceDIte, map_one, one_pow, ← map_pow]
          exact fun h ↦ hpow_ne1_i (teichmullerInert_injective E p hu i₁ (h.trans (map_one _).symm))
    | inr p1 =>
      rcases p1 with ⟨j₁, x₁, o₁⟩
      obtain ⟨g, hg_ne1, hg_sep⟩ := h_split j₁
      let η : cmFullTorus E p :=
        (fun _ ↦ 1, fun j ↦ if hj : j = j₁ then hj ▸ (if o₁ then (1, g) else (g, 1)) else (1, 1))
      have hpow_ne1 : g ^ p ^ x₁.1 ≠ 1 := by
        let _ : Fintype (CMResFieldSplit E p j₁) := instFintypeCMResFieldSplit j₁
        intro hpow1
        have hord_dvd : orderOf g ∣ p ^ x₁.1 := orderOf_dvd_of_pow_eq_one hpow1
        have hcop : (orderOf g).Coprime (p ^ x₁.1) := by
          have hcard_u : Fintype.card (CMResFieldSplit E p j₁)ˣ = p ^ W.h j₁ - 1 := by
            rw [Fintype.card_units]
            exact congrArg (· - 1) (@card_resField_split E _ _ p _ _ hu j₁ (instFintypeCMResFieldSplit j₁))
          have hdvd_c : orderOf g ∣ p ^ W.h j₁ - 1 := hcard_u ▸ orderOf_dvd_card
          have hcop_p : p.Coprime (p ^ W.h j₁ - 1) := by
            have hpos : 0 < W.h j₁ := W.hh j₁
            have hge : 1 ≤ p ^ W.h j₁ := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
            rw [Nat.coprime_iff_gcd_eq_one]
            have h1' : Nat.gcd p (p ^ W.h j₁ - 1) ∣ p ^ W.h j₁ :=
              (Nat.gcd_dvd_left p (p ^ W.h j₁ - 1)).trans (dvd_pow_self p hpos.ne')
            have h3 := Nat.dvd_sub h1' (Nat.gcd_dvd_right p _)
            rw [Nat.sub_sub_self hge] at h3; exact Nat.dvd_one.mp h3
          exact (hcop_p.symm.coprime_dvd_left hdvd_c).pow_right x₁.1
        exact hg_ne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simp [hord_dvd]))))
      have h1_val : embFullTorusWeight hu (Φ τ₁) η = teichmullerSplit E p hu j₁ g ^ p ^ x₁.1 := by
        cases o₁ with
        | false => rw [hemb_inr_false _ η j₁ x₁ h1]; simp [η]
        | true => rw [hemb_inr_true _ η j₁ x₁ h1]; simp [η]
      refine ⟨η, ?_⟩
      rw [h1_val]
      cases h2 : e (Φ τ₂) with
      | inl p2 =>
        rcases p2 with ⟨i₂, x₂⟩
        rw [hemb_inl _ η i₂ x₂ h2]
        simp only [η, map_one, one_pow, ← map_pow]
        exact fun h ↦ hpow_ne1 (teichmullerSplit_injective E p hu j₁ (h.trans (map_one _).symm))
      | inr p2 =>
        rcases p2 with ⟨j₂, x₂, o₂⟩
        by_cases hj : j₂ = j₁
        · subst hj
          by_cases ho : o₂ = o₁
          · subst ho
            have hx_ne : x₁ ≠ x₂ := fun hx ↦ he_ne (by rw [h1, h2, hx])
            have h2_val : embFullTorusWeight hu (Φ τ₂) η = teichmullerSplit E p hu j₂ g ^ p ^ x₂.1 := by
              cases o₂ with
              | false => rw [hemb_inr_false _ η j₂ x₂ h2]; simp [η]
              | true => rw [hemb_inr_true _ η j₂ x₂ h2]; simp [η]
            rw [h2_val, ← map_pow, ← map_pow]
            exact fun h ↦ hg_sep x₁ x₂ hx_ne (teichmullerSplit_injective E p hu j₂ h)
          · have h2_val : embFullTorusWeight hu (Φ τ₂) η = 1 := by
              cases o₁ <;> cases o₂
              · exact absurd rfl ho
              · rw [hemb_inr_true _ η j₂ x₂ h2]; simp [η]
              · rw [hemb_inr_false _ η j₂ x₂ h2]; simp [η]
              · exact absurd rfl ho
            rw [h2_val, ← map_pow]
            exact fun h ↦ hpow_ne1 (teichmullerSplit_injective E p hu j₂ (h.trans (map_one _).symm))
        · have h2_val : embFullTorusWeight hu (Φ τ₂) η = 1 := by
            cases o₂ with
            | false => rw [hemb_inr_false _ η j₂ x₂ h2]; simp [η, hj]
            | true => rw [hemb_inr_true _ η j₂ x₂ h2]; simp [η, hj]
          rw [h2_val, ← map_pow]
          exact fun h ↦ hpow_ne1 (teichmullerSplit_injective E p hu j₁ (h.trans (map_one _).symm))
  obtain ⟨η, hη_ne⟩ := hex_eta
  -- Both `u₁, u₂` satisfy `u ^ (p ^ f₀ - 1) = 1`, hence `‖u₁ - u₂‖ = 1`!
  have hpow_f0 (σ : E →+* ℂ) : embFullTorusWeight hu σ η ^ (p ^ f₀ - 1) = 1 := by
    have hfix : embFullTorusWeight hu σ η ^ p ^ f₀ = embFullTorusWeight hu σ η := by
      have hdvd_pow (a b : ℕ) (hab : a ∣ b) (u : ℂ_[p]ˣ) (h1 : u ^ p ^ a = u) : u ^ p ^ b = u := by
        obtain ⟨k, rfl⟩ := hab
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h1]
      cases he : e σ with
      | inl p_in =>
        rcases p_in with ⟨i, x⟩
        rw [hemb_inl σ η i x he]
        let _ : Fintype (CMResFieldInert E p i) := instFintypeCMResFieldInert i
        have hdvd : 2 * W.m i ∣ f₀ :=
          (Finset.dvd_prod_of_mem (fun i ↦ 2 * W.m i) (Finset.mem_univ i)).trans (dvd_mul_right _ _)
        refine hdvd_pow (2 * W.m i) f₀ hdvd _ ?_
        rw [← pow_mul, mul_comm (p ^ x.1), pow_mul]
        congr 1
        have h1 : (η.1 i) ^ (p ^ (2 * W.m i) - 1) = 1 := by
          have hcard_u : Fintype.card (CMResFieldInert E p i)ˣ = p ^ (2 * W.m i) - 1 := by
            rw [Fintype.card_units]
            exact congrArg (· - 1) (@card_resField_inert E _ _ p _ _ hu i (instFintypeCMResFieldInert i))
          rw [← hcard_u]; exact pow_card_eq_one
        have hge : 1 ≤ p ^ (2 * W.m i) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        have h2 : (η.1 i) ^ p ^ (2 * W.m i) = η.1 i := by
          have hm := congrArg (· * η.1 i) h1
          rwa [one_mul, ← pow_succ, Nat.sub_add_cancel hge] at hm
        rw [← map_pow, h2]
      | inr p_sp =>
        rcases p_sp with ⟨j, x, o⟩
        let _ : Fintype (CMResFieldSplit E p j) := instFintypeCMResFieldSplit j
        have hdvd : W.h j ∣ f₀ :=
          (Finset.dvd_prod_of_mem (fun j ↦ W.h j) (Finset.mem_univ j)).trans (dvd_mul_left _ _)
        have hfix_s (u_s : (CMResFieldSplit E p j)ˣ) :
            teichmullerSplit E p hu j u_s ^ p ^ W.h j = teichmullerSplit E p hu j u_s := by
          have h1 : u_s ^ (p ^ W.h j - 1) = 1 := by
            have hcard_u : Fintype.card (CMResFieldSplit E p j)ˣ = p ^ W.h j - 1 := by
              rw [Fintype.card_units]
              exact congrArg (· - 1) (@card_resField_split E _ _ p _ _ hu j (instFintypeCMResFieldSplit j))
            rw [← hcard_u]; exact pow_card_eq_one
          have hge : 1 ≤ p ^ W.h j := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          have h2 : u_s ^ p ^ W.h j = u_s := by
            have hm := congrArg (· * u_s) h1
            rwa [one_mul, ← pow_succ, Nat.sub_add_cancel hge] at hm
          rw [← map_pow, h2]
        cases o with
        | false =>
          rw [hemb_inr_false σ η j x he]
          refine hdvd_pow (W.h j) f₀ hdvd _ ?_
          rw [← pow_mul, mul_comm (p ^ x.1), pow_mul]
          congr 1; exact hfix_s _
        | true =>
          rw [hemb_inr_true σ η j x he]
          refine hdvd_pow (W.h j) f₀ hdvd _ ?_
          rw [← pow_mul, mul_comm (p ^ x.1), pow_mul]
          congr 1; exact hfix_s _
    have hge : 1 ≤ p ^ f₀ := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    apply mul_right_cancel (b := embFullTorusWeight hu σ η)
    rw [← pow_succ, Nat.sub_add_cancel hge, one_mul, hfix]
  have hu_diff : ‖((embFullTorusWeight hu (Φ τ₁) η : ℂ_[p]ˣ) : ℂ_[p]) -
      ((embFullTorusWeight hu (Φ τ₂) η : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 :=
    norm_sub_eq_one_of_rootOfUnity_ne hN_cop (hpow_f0 (Φ τ₁)) (hpow_f0 (Φ τ₂)) hη_ne
  obtain ⟨x, hx⟩ := exists_fullTorus_seq_tendsto hu η
  have h1 := Metric.tendsto_atTop.mp (hx (Φ τ₁)) (1 / 2) (by norm_num)
  have h2 := Metric.tendsto_atTop.mp (hx (Φ τ₂)) (1 / 2) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  let N := max N₁ N₂
  refine ⟨x N, ?_⟩
  have hd1 : ‖ιₚ (Φ τ₁ (x N : E)) - ((embFullTorusWeight hu (Φ τ₁) η : ℂ_[p]ˣ) : ℂ_[p])‖ < 1 := by
    have := hN₁ N (le_max_left _ _); rw [dist_eq_norm] at this; linarith
  have hd2 : ‖ιₚ (Φ τ₂ (x N : E)) - ((embFullTorusWeight hu (Φ τ₂) η : ℂ_[p]ˣ) : ℂ_[p])‖ < 1 := by
    have := hN₂ N (le_max_right _ _); rw [dist_eq_norm] at this; linarith
  have hrew : ιₚ (Φ τ₁ (x N : E)) - ιₚ (Φ τ₂ (x N : E)) =
      (((embFullTorusWeight hu (Φ τ₁) η : ℂ_[p]ˣ) : ℂ_[p]) -
        ((embFullTorusWeight hu (Φ τ₂) η : ℂ_[p]ˣ) : ℂ_[p])) +
      ((ιₚ (Φ τ₁ (x N : E)) - ((embFullTorusWeight hu (Φ τ₁) η : ℂ_[p]ˣ) : ℂ_[p])) -
        (ιₚ (Φ τ₂ (x N : E)) - ((embFullTorusWeight hu (Φ τ₂) η : ℂ_[p]ˣ) : ℂ_[p]))) := by ring
  have herr_lt : ‖(ιₚ (Φ τ₁ (x N : E)) - ((embFullTorusWeight hu (Φ τ₁) η : ℂ_[p]ˣ) : ℂ_[p])) -
      (ιₚ (Φ τ₂ (x N : E)) - ((embFullTorusWeight hu (Φ τ₂) η : ℂ_[p]ˣ) : ℂ_[p]))‖ < 1 := by
    rw [sub_eq_add_neg]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hd1 (by rwa [norm_neg]))
  rw [hrew, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu_diff]; exact herr_lt.ne'),
    hu_diff, max_eq_left herr_lt.le]

/-- **Per-mark primitivity implies global `g × g` unimodularity (`hdet` elimination!):**
at ANY good unramified odd prime `p` (`3 ≤ p`, `hu`), if `T₀` has `constantCoeff = 0`, integral
`𝓞 (P.E s)`-endomorphisms `hend₀`, integral first derivatives `htan`, and EACH column of the
Jacobian `D T₀` is nonzero mod `p` (`∀ τ, ∃ i, ‖coeff (single τ 1) (T₀ i)‖ = 1`), then the
columns are simultaneous eigenvectors of the mod-`p` `𝓞 (P.E s)`-action with pairwise distinct
eigencharacters, hence `κ`-linearly independent, forcing `‖det (D T₀)‖ = 1`! -/
theorem norm_det_eq_one_of_primitive_eigenvectors
    (hp3 : 3 ≤ p)
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (T₀ : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
    (hT₀ : ∀ τ, constantCoeff (T₀ τ) = 0)
    (hend₀ : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp p),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T₀ τ) = (seriesToCp G).subst T₀)
    (htan : ∀ i j : P.Φ s, ‖coeff (Finsupp.single j 1) (T₀ i)‖ ≤ 1)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖coeff (Finsupp.single τ 1) (T₀ i)‖ = 1) :
    ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (T₀ i)).det‖ = 1 := by
  let κ := IsLocalRing.ResidueField (valRingCp p)
  let res : valRingCp p →+* κ := IsLocalRing.residue (valRingCp p)
  have hres_ker (y : valRingCp p) : res y = 0 ↔ ‖(y : ℂ_[p])‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one]
    exact ⟨fun hne ↦ lt_of_le_of_ne y.property hne, fun hlt ↦ hlt.ne⟩
  let M_lin : Matrix (P.Φ s) (P.Φ s) (valRingCp p) :=
    Matrix.of fun i j ↦ ⟨coeff (Finsupp.single j 1) (T₀ i), htan i j⟩
  have hM_det_val : ((M_lin.det : valRingCp p) : ℂ_[p]) =
      (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (T₀ i)).det :=
    RingHom.map_det (valRingCp p).subtype M_lin
  -- Linear term of `(seriesToCp G).subst T₀` at `Finsupp.single τ 1`.
  have hcoeff1_subst (G : MvPowerSeries (P.Φ s) (valRingCp p)) (τ : P.Φ s) :
      coeff (Finsupp.single τ 1) ((seriesToCp G).subst T₀) =
        ∑ k : P.Φ s, ((coeff (Finsupp.single k 1) G : valRingCp p) : ℂ_[p]) *
          coeff (Finsupp.single τ 1) (T₀ k) :=
    coeff_single_one_subst_valRingCp G T₀ hT₀ τ
  -- Mod-`𝔪` eigenvector identity for every `a : 𝓞 (P.E s)`!
  let χ (τ : P.Φ s) (a : 𝓞 (P.E s)) : κ :=
    res ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩
  have heig (a : 𝓞 (P.E s)) :
      ∃ D : Matrix (P.Φ s) (P.Φ s) κ, ∀ i τ : P.Φ s,
        ∑ k : P.Φ s, D i k * res (M_lin k τ) = χ τ a * res (M_lin i τ) := by
    choose G hG using hend₀ a
    refine ⟨Matrix.of fun i k ↦ res (coeff (Finsupp.single k 1) (G i)), fun i τ ↦ ?_⟩
    have h1 := congrArg (coeff (Finsupp.single τ 1)) (hG i)
    have hps_a : ((Finsupp.single τ 1).prod fun σ n ↦ ιₚ (Φ σ (a : P.E s)) ^ n) = ιₚ (Φ τ (a : P.E s)) := by
      have h : ((Finsupp.single τ 1).prod fun σ n ↦ ιₚ (Φ σ (a : P.E s)) ^ n) = ιₚ (Φ τ (a : P.E s)) ^ 1 :=
        Finsupp.prod_single_index (pow_zero _)
      rw [h, pow_one]
    rw [coeff_rescale, hps_a, hcoeff1_subst (G i) τ] at h1
    have hval : (∑ k : P.Φ s, coeff (Finsupp.single k 1) (G i) * M_lin k τ) =
        ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩ * M_lin i τ := by
      apply Subtype.ext
      exact (map_sum (valRingCp p).subtype (fun k ↦ coeff (Finsupp.single k 1) (G i) * M_lin k τ) Finset.univ).trans h1.symm
    simpa [Matrix.of_apply, χ, map_sum, map_mul] using congrArg res hval
  -- Columns of `M_lin.map res` are `κ`-linearly independent by minimal-support strong induction!
  have hcol_indep : ∀ (n : ℕ) (c : P.Φ s → κ),
      (Finset.univ.filter (fun τ ↦ c τ ≠ 0)).card = n →
      (∀ i : P.Φ s, ∑ τ : P.Φ s, res (M_lin i τ) * c τ = 0) →
      c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hcard hrel
      by_contra hc_ne
      let S := Finset.univ.filter (fun τ ↦ c τ ≠ 0)
      have hS_ne : S.Nonempty := by
        obtain ⟨τ, hτ⟩ : ∃ τ, c τ ≠ 0 := by by_contra! h; exact hc_ne (funext h)
        exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
      obtain ⟨τ₁, hτ₁⟩ := hS_ne
      have hc₁ : c τ₁ ≠ 0 := (Finset.mem_filter.mp hτ₁).2
      by_cases hex2 : ∃ τ₂ ∈ S, τ₂ ≠ τ₁
      · obtain ⟨τ₂, hτ₂, hne⟩ := hex2
        have hc₂ : c τ₂ ≠ 0 := (Finset.mem_filter.mp hτ₂).2
        obtain ⟨a, ha_norm⟩ := exists_sep_norm_eq_one_of_unramified hp3 hu hne
        have hχ_ne : χ τ₂ a ≠ χ τ₁ a := by
          intro heq
          have hsub0 : res (⟨ιₚ (Φ τ₂ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ₂)) a⟩ -
              ⟨ιₚ (Φ τ₁ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ₁)) a⟩) = 0 := by
            rw [map_sub, sub_eq_zero]; exact heq
          have hlt := (hres_ker _).mp hsub0
          change ‖ιₚ (Φ τ₂ (a : P.E s)) - ιₚ (Φ τ₁ (a : P.E s))‖ < 1 at hlt
          linarith
        obtain ⟨D, hD⟩ := heig a
        let c' : P.Φ s → κ := fun τ ↦ (χ τ a - χ τ₁ a) * c τ
        have hS'_ssub : Finset.univ.filter (fun τ ↦ c' τ ≠ 0) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hτ ⊢
            exact ⟨Finset.mem_univ _, fun h0 ↦ hτ.2 (by simp [c', h0])⟩
          · have hmem : τ₁ ∈ Finset.univ.filter (fun τ ↦ c' τ ≠ 0) := heq.symm ▸ hτ₁
            rw [Finset.mem_filter] at hmem
            exact hmem.2 (by simp [c'])
        have hrel' (i : P.Φ s) : ∑ τ : P.Φ s, res (M_lin i τ) * c' τ = 0 := by
          have hsplit : ∑ τ : P.Φ s, res (M_lin i τ) * c' τ =
              (∑ τ : P.Φ s, (χ τ a * res (M_lin i τ)) * c τ) -
                χ τ₁ a * (∑ τ : P.Φ s, res (M_lin i τ) * c τ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun τ _ ↦ by dsimp only [c']; ring
          rw [hsplit, hrel i, mul_zero, sub_zero]
          simp_rw [← hD i, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hfac : ∑ τ : P.Φ s, D i k * res (M_lin k τ) * c τ =
              D i k * ∑ τ : P.Φ s, res (M_lin k τ) * c τ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ by ring
          rw [hfac, hrel k, mul_zero]
        have hc'_zero : c' = 0 := ih _ (hcard ▸ Finset.card_lt_card hS'_ssub) c' rfl hrel'
        have hc'₂ : c' τ₂ = 0 := congrFun hc'_zero τ₂
        exact mul_ne_zero (sub_ne_zero.mpr hχ_ne) hc₂ hc'₂
      · push Not at hex2
        obtain ⟨i, hi_norm⟩ := hprim τ₁
        have hsum_single : ∑ τ : P.Φ s, res (M_lin i τ) * c τ = res (M_lin i τ₁) * c τ₁ := by
          refine Finset.sum_eq_single τ₁ (fun τ _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
          have h0 : c τ = 0 := by
            by_contra hne0
            exact hne (hex2 τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩))
          rw [h0, mul_zero]
        have h0 := hrel i
        rw [hsum_single] at h0
        have hres0 : res (M_lin i τ₁) = 0 := (mul_eq_zero.mp h0).resolve_right hc₁
        have hlt := (hres_ker (M_lin i τ₁)).mp hres0
        change ‖coeff (Finsupp.single τ₁ 1) (T₀ i)‖ < 1 at hlt
        linarith
  have hdet_res_ne : (res.mapMatrix M_lin).det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    apply hc_ne
    refine hcol_indep _ c rfl fun i ↦ ?_
    simpa [Matrix.mulVec, dotProduct] using congrFun hc_ker i
  have hres_det_ne : res M_lin.det ≠ 0 := by
    rw [RingHom.map_det]; exact hdet_res_ne
  rw [← hM_det_val]
  exact le_antisymm M_lin.det.property (not_lt.mp fun hlt ↦ hres_det_ne ((hres_ker _).mpr hlt))

/-- **Primitive-tangent `cmField_bounds` reduction on `MarkedPrincipalCMStage P s K₀` (ZERO `hdet`!):**
replaces the global `g × g` determinant condition `hdet` in `of_markedStage_etaleChart` by 1-dimensional
per-mark nonvanishing mod `p` (`∀ τ, ∃ i, ‖coeff (single τ 1) (chartParam z β x i)‖ = 1`),
using `norm_det_eq_one_of_primitive_eigenvectors` at every unramified odd prime `p` (`3 ≤ p`, `hu`). -/
theorem HasCMCartierBounds.of_markedStage_primitiveEtaleChart
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s K₀)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    {V : ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens}
    {z : P.Φ s → Γ(((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left, V)}
    (hV : IsAffineOpen V)
    (hz : IsEtaleChart ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left V)
    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left)
    (hx : IsTaylorPoint (fun w ↦ atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap (t * w)) x)
    (htan : ∀ i j : P.Φ s,
      ‖coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)‖ ≤ 1)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s,
      ‖coeff (Finsupp.single τ 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)‖ = 1)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (integralZero (A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (t j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (W_X : P.Φ s → ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens)
    (hW_X : ∀ τ, LandsIn (integralZero (A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group)
      (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → PointFn ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn (W_X τ))
    (hgX_eq : ∀ τ, (M.X τ).map M.K.val.toRingHom = gX τ _ x) :
    M.HasCMCartierBounds hu := by
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
  let U := principalCartierUniformisation S.principal S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨_, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (hzero.comp _)
  obtain ⟨hT₀_zero, -⟩ := exists_compare_chartParam (U := U) (t := t) hV hz hzero hβ hx hJb hJV hJz hJ₀
  have hdet : ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 :=
    norm_det_eq_one_of_primitive_eigenvectors hp3 hu (chartParam z β x) hT₀_zero
      (chartParam_cm_endomorphism S t hV hz hzero hx) htan hprim
  exact HasCMCartierBounds.of_markedStage_etaleChart (hu := hu) M hp3 S par powers t
    hV hz hzero x hx htan hdet i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_eq

/-- **Global-chart primitive-tangent `cmField_bounds` reduction on `MarkedPrincipalCMStage P s K₀`
(ZERO per-prime chart/point/open/regular-function hypotheses AND ZERO global `g × g` determinant `hdet`!):**
reduces all four clauses `C/END-12..15` at every unramified odd prime `p` (`3 ≤ p`, `hu`) to ONE
global affine étale chart `(i₀, V₀, z₀)` over `Spec (𝓞 K₀)` + `hU` + `hX` + `htan` + 1-dimensional
per-mark nonvanishing mod `p` (`∀ τ, ∃ i, ‖ιₚ (M.K.val (coeff (single τ 1) (M.X i)))‖ = 1`)! -/
theorem HasCMCartierBounds.of_markedStage_primitiveGlobalEtaleChart
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s K₀)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (i₀ : S.principal.chart)
    (V₀ : S.principal.group.left.Opens) (hV₀ : IsAffineOpen V₀) (hV₀_le : V₀ ≤ S.principal.line.opens i₀)
    (z₀ : P.Φ s → Γ(S.principal.group.left, V₀)) (hz₀ : IsEtaleChart S.principal.group.hom V₀ z₀)
    (h0_V₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ S.principal.group).left V₀)
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (hX : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      alongLine v ((M.X j).map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z₀ j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
                (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                (powers.signedDivisor S.lattice par)).point (fun y ↦ c * (M.s_upper y.1 * v y.1))) -
            PointFn.ofSection (z₀ j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
                (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                (powers.signedDivisor S.lattice par)).point 0)))
    (htan : ∀ τ τ' : P.Φ s, ‖ιₚ (M.K.val (coeff (Finsupp.single τ' 1) (M.X τ)))‖ ≤ 1)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ (M.K.val (coeff (Finsupp.single τ 1) (M.X i)))‖ = 1) :
    M.HasCMCartierBounds hu := by
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
  let π_int : A.left ⟶ S.principal.group.left :=
    Limits.pullback.fst S.principal.group.hom (integralBase K₀.val.toRingHom p)
  let V : A.left.Opens := π_int ⁻¹ᵁ V₀
  let z : P.Φ s → Γ(A.left, V) := fun j ↦ π_int.app V₀ (z₀ j)
  let β := New.Parameters.embValRingToValRingCp (p := p)
  obtain ⟨hV, hz, hzero, x, hx, gX, hgX_reg, hgX_eq, hchart_eq_X⟩ :=
    exists_pullback_globalEtaleChart_data (p := p) M S V₀ hV₀ z₀ hz₀ h0_V₀ hX
  have hi₀_int : LandsIn (integralZero (A := A) β ≫
      ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀) :=
    (landsIn_preimage.mp (hzero.comp _)).mono hV₀_le
  have htan' (i j : P.Φ s) :
      ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    rw [hchart_eq_X i, coeff_map]; exact htan i j
  have hprim' (τ : P.Φ s) :
      ∃ i : P.Φ s, ‖coeff (Finsupp.single τ 1) (chartParam z β x i)‖ = 1 := by
    obtain ⟨i, hi⟩ := hprim τ
    exact ⟨i, by rw [hchart_eq_X i, coeff_map]; exact hi⟩
  exact HasCMCartierBounds.of_markedStage_primitiveEtaleChart (hu := hu) M hp3 S par powers M.s_upper
    hV hz hzero x hx htan' hprim' i₀ hi₀_int hU (fun _ ↦ V) (fun _ ↦ hzero.comp _) gX hgX_reg hgX_eq

/-! ### Actual origin étale chart, unit Jacobian, and `M0` `canonicalCMStageOver` good-prime data constructor (`EF-PLAN-002 · C-DIV-GOOD`) -/

private lemma isEtaleChart_reindex {X S : Scheme.{0}} {f : X ⟶ S} {ι Y : Type} (e : Y ≃ ι)
    {V : X.Opens} {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) :
    IsEtaleChart f V (fun y : Y ↦ z (e y)) := by
  intro C D ψ hψ t x l hxV hxf hl
  have hl' : ψ ∘ (fun i ↦ l (e.symm i)) = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    funext i
    have hi := congrFun hl (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi ⊢
    exact hi
  obtain ⟨y₀, ⟨hy₀_red, hy₀_z⟩, hy₀_uniq⟩ := hz x (fun i ↦ l (e.symm i)) hxV hxf hl'
  refine ⟨y₀, ⟨hy₀_red, funext fun j ↦ ?_⟩, fun y' ⟨hy'_red, hy'_z⟩ ↦ hy₀_uniq y' ⟨hy'_red, funext fun i ↦ ?_⟩⟩
  · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hy₀_z (e j)
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hy'_z (e.symm i)

/-- **Chart-free primitive-axis condition at `(S, t, p)` (`M-TANGENT`, assigned to `carbon-8`):**
for every mark `τ : P.Φ s`, there exists a regular germ `f` on an open `W` containing the integral
zero section `integralZero β` of `A = S.principal.group_{𝒪_p}` whose derivative along `t τ • e_τ`
is a `p`-adic unit (`‖ιₚ (deriv (f ∘ exp(c • t τ • e_τ)) 0)‖ = 1`). Equivalently, `t τ • e_τ` is
nonzero modulo `p` in `Lie(A_{𝒪_p})`. -/
def IsPrimitiveMarkedTangentAt
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (S : MarkedPrincipalCMStage P s K₀) (t : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
  let U := principalCartierUniformisation S.principal S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  ∀ τ : P.Φ s, ∃ (W : A.left.Opens) (f : PointFn A.left),
    LandsIn (integralZero (A := A) β) W ∧ f.IsRegularOn W ∧
    ‖ιₚ (deriv (fun c : ℂ ↦ f (CommRingCat.of ℂ)
      (atGeneric U.expMap (c • (Pi.single τ (t τ) : P.Φ s → ℂ)))) 0)‖ = 1

private lemma exists_originEtaleChart_and_taylorPoint_of_markedTangents
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (S : MarkedPrincipalCMStage P s K₀)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    (hinteg_at : ∀ τ : P.Φ s, New.MarkedFrame.IsIntegralLieVector
      (principalCartierUniformisation S.principal S.uniformisation p) (Pi.single τ (t τ)))
    (hprim_axis : IsPrimitiveMarkedTangentAt S t p) :
    let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let β := New.Parameters.embValRingToValRingCp (p := p)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V)),
      IsAffineOpen V ∧ IsEtaleChart A.hom V z ∧
      LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V ∧
      ∃ (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left),
        IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x ∧
        (∀ i j : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1) ∧
        (∀ τ : P.Φ s, ∃ i : P.Φ s, ‖coeff (Finsupp.single τ 1) (chartParam z β x i)‖ = 1) := by
  let D₀ := S.principal
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj D₀.group
  let U := principalCartierUniformisation D₀ S.uniformisation p
  have hsmooth_D : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) D₀.group.hom :=
    powers.relativeDimension
  have hsmooth_A : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (Fintype.card (P.Φ s))
      (Limits.pullback.snd D₀.group.hom (integralBase K₀.val.toRingHom p)))
  obtain ⟨V, z_fin, hV, hz_fin, hzero⟩ := exists_isAffineOpen_isEtaleChart_zero hsmooth_A
  let e_Φ : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  let z : P.Φ s → Γ(A.left, V) := fun τ ↦ z_fin (e_Φ τ)
  have hz : IsEtaleChart A.hom V z := isEtaleChart_reindex e_Φ hz_fin
  let lin_s : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    ContinuousLinearMap.pi fun τ ↦ t τ • ContinuousLinearMap.proj (R := ℂ) τ
  have hhol_s : HolomorphicAt (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t * w)) 0 := by
    have hfun : (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t * w)) =
        fun w ↦ atGeneric U.expMap (lin_s w) := funext fun _ ↦ rfl
    rw [hfun]
    have h0 : lin_s 0 = 0 := map_zero lin_s
    have hU0 : HolomorphicAt (fun w ↦ atGeneric U.expMap w) (lin_s 0) := by rw [h0]; exact U.holomorphicAt 0
    exact hU0.comp (lin_s.analyticAt 0)
  obtain ⟨x, hx⟩ := exists_isTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) hhol_s
  have htan := norm_coeff_chartParam_le_one_of_isIntegralLieVector U t z hzero hx hinteg_at
  have hprim := exists_norm_coeff_chartParam_eq_one_of_primitive U t hV hz hzero hx htan hprim_axis
  exact ⟨V, z, hV, hz, hzero, x, hx, htan, hprim⟩

/-- **Actual origin étale chart, Taylor point, and unit Jacobian constructor on `MarkedPrincipalCMStage`
(`EF-PLAN-002 · C-DIV-GOOD`):**
for ANY `S : MarkedPrincipalCMStage P s M.K`, `powers : HasMarkedThetaPowers S.principal S.uniformisation`,
and any unramified odd prime `p` (`3 ≤ p`, `hu`), constructs:
1. the actual affine étale chart `(V, z, hV, hz, hzero)` at `0` on `A = S.principal.group_{𝒪_p}`
   (via `powers.relativeDimension` + `exists_isAffineOpen_isEtaleChart_zero`),
2. the actual Taylor point `(x, hx)` at `0` at scale `M.s_upper` (via `exists_isTaylorPoint`), AND
3. the unit Jacobian `‖det (D (chartParam z β x))‖ = 1` (via `norm_det_eq_one_of_primitive_eigenvectors`),
from ONLY `S.HasIntegralMarkedTangents (T := M)` and the chart-free primitive-axis premise
`IsPrimitiveMarkedTangentAt S M.s_upper p` (`M-TANGENT`)! -/
theorem exists_originEtaleChart_unitJacobian_of_primitiveAxes
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (S : MarkedPrincipalCMStage P s M.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hinteg : S.HasIntegralMarkedTangents (T := M))
    (hprim_axis : IsPrimitiveMarkedTangentAt S M.s_upper p) :
    let A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let β := New.Parameters.embValRingToValRingCp (p := p)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V)),
      IsAffineOpen V ∧ IsEtaleChart A.hom V z ∧
      LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V ∧
      ∃ (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left),
        IsTaylorPoint (fun w ↦ atGeneric U.expMap (M.s_upper * w)) x ∧
        ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 := by
  let A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group
  let U := principalCartierUniformisation S.principal S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  obtain ⟨V, z, hV, hz, hzero, x, hx, htan, hprim⟩ :=
    exists_originEtaleChart_and_taylorPoint_of_markedTangents S powers M.s_upper
      (isIntegralLieVector_of_integralJets S M.s_upper hinteg p) hprim_axis
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨_, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (hzero.comp _)
  obtain ⟨hT₀_zero, -⟩ := exists_compare_chartParam (U := U) (t := M.s_upper) hV hz hzero hβ hx hJb hJV hJz hJ₀
  have hdet : ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 :=
    norm_det_eq_one_of_primitive_eigenvectors hp3 hu (chartParam z β x) hT₀_zero
      (chartParam_cm_endomorphism S M.s_upper hV hz hzero hx) htan hprim
  exact ⟨V, z, hV, hz, hzero, x, hx, hdet⟩

/-- **Complete chart-free good-prime data constructor on `MarkedPrincipalCMStage`
(`EF-PLAN-002 · C-DIV-GOOD`, receiver `carbon-6`):**
outputs the EXACT existential witness of `DivisibilityAssembly.HasGoodPrimeMarkedStageData`
AND `M.HasCMCartierBounds hu` from ONLY:
1. `hinteg : S.HasIntegralMarkedTangents (T := M)` (`D2`, already in `CanonicalStageDivisibilityInputs`),
2. `hprim_axis : IsPrimitiveMarkedTangentAt S M.s_upper p` (`M-TANGENT`, assigned to `carbon-8`),
3. `(i₀, hi₀_int, hU)` (`M-JOINT` U-reading on `S`),
4. `(W_X, hW_X, gX, hgX_reg, hgX_line)` (`M-JOINT` chart-free `alongLine` X-reading on `S`)!
ZERO origin chart `(V, z)`, ZERO Taylor point `x`, ZERO `hdet`, ZERO `htan`, ZERO `h₁`, ZERO `hcomp`! -/
theorem exists_goodPrimeData_of_primitiveAxes
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (S : MarkedPrincipalCMStage P s M.K)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hinteg : S.HasIntegralMarkedTangents (T := M))
    (hprim_axis : IsPrimitiveMarkedTangentAt S M.s_upper p)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (integralZero (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase M.K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (W_X : P.Φ s → ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left.Opens)
    (hW_X : ∀ τ, LandsIn (integralZero (A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group)
      (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → PointFn ((Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn (W_X τ))
    (hgX_line : ∀ (τ : P.Φ s) (v : P.Φ s → ℂ),
      alongLine v ((M.X τ).map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
          (atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap
            (M.s_upper * (c • v))))) :
    let A := (Over.pullback (integralBase M.K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := M.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (M.s_upper * w)) x)
      (_ : ‖(Matrix.of fun i j : P.Φ s ↦
        coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
      (i₀' : (S.principal.model par).chart)
      (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase M.K.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀'))
      (_ : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀' /
          C_sc.basis 0 i₀'))
      (W_X' : P.Φ s → A.left.Opens)
      (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X' τ))
      (gX' : P.Φ s → PointFn A.left)
      (_ : ∀ τ, (gX' τ).IsRegularOn (W_X' τ)),
      ∀ τ, (M.X τ).map M.K.val.toRingHom = gX' τ _ x := by
  let U := principalCartierUniformisation S.principal S.uniformisation p
  obtain ⟨V, z, hV, hz, hzero, x, hx, hdet⟩ :=
    exists_originEtaleChart_unitJacobian_of_primitiveAxes M hp3 hu S powers hinteg hprim_axis
  refine ⟨V, z, hV, hz, hzero, x, hx, hdet, i₀, hi₀_int, hU, W_X, hW_X, gX, hgX_reg, fun τ ↦ ?_⟩
  have h0W : LandsIn (atGeneric U.expMap (M.s_upper * 0)) (W_X τ) := by
    rw [mul_zero]; exact landsIn_atGeneric_zero_of_integralZero U (hW_X τ)
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change alongLine v ((M.X τ).map M.K.val.toRingHom) = alongLine v (gX τ _ x)
  rw [hgX_line τ v, (hx h0W).2 (gX τ) (hgX_reg τ) v]

/-- **`M0` `ERH.canonicalCMStageOver` good-prime data constructor (`EF-PLAN-002 · C-DIV-GOOD`):**
specializes `exists_goodPrimeData_of_primitiveAxes` directly onto the flagship canonical stage
`G := ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ TM.K) le_sup_left` and
`TM_ext := TM.extendField_of_v_eq_one hv _ le_sup_right` consumed live by
`ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean`), automatically discharging the
origin étale chart `(V, z, x)`, `hdet`, `htan`, `h₁`, triple point, and `hcomp` for every good
unramified odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`)! -/
theorem exists_canonicalCMStageOver_goodPrimeData
    (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (hF_st : ERH.canonicalCMStageField P s ≤ F) (hF_TM : TM.K ≤ F)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    let G := ERH.canonicalCMStageOver P s F hF_st
    let M := TM.extendField_of_v_eq_one hv F hF_TM
    let par := G.parallelogram
    let powers := ERH.canonicalCMStageOver_powers P s F hF_st
    let A := (Over.pullback (integralBase F.val.toRingHom p)).obj G.principal.group
    let U := principalCartierUniformisation G.principal G.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
      (M := G.principal.model par) G.uniformisation G.lattice G.principal.isSection
      (powers.signedDivisor G.lattice par)
    G.HasIntegralMarkedTangents (T := M) →
    IsPrimitiveMarkedTangentAt G M.s_upper p →
    ∀ (i₀ : (G.principal.model par).chart),
      LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app G.principal.group).left)
        ((G.principal.model par).line.opens i₀) →
      (∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀)) →
      ∀ (W_X : P.Φ s → A.left.Opens),
        (∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ)) →
        ∀ (gX : P.Φ s → PointFn A.left),
          (∀ τ, (gX τ).IsRegularOn (W_X τ)) →
          (∀ (τ : P.Φ s) (v : P.Φ s → ℂ),
            alongLine v ((M.X τ).map M.K.val.toRingHom) =
              taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
                (atGeneric U.expMap (M.s_upper * (c • v))))) →
          ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
            (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
            (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
            (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
            (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (M.s_upper * w)) x)
            (_ : ‖(Matrix.of fun i j : P.Φ s ↦
              coeff (Finsupp.single j 1) (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
            (i₀' : (G.principal.model par).chart)
            (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
                ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app G.principal.group).left)
              ((G.principal.model par).line.opens i₀'))
            (_ : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
              taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀' /
                C_sc.basis 0 i₀'))
            (W_X' : P.Φ s → A.left.Opens)
            (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X' τ))
            (gX' : P.Φ s → PointFn A.left)
            (_ : ∀ τ, (gX' τ).IsRegularOn (W_X' τ)),
            ∀ τ, (M.X τ).map M.K.val.toRingHom = gX' τ _ x := by
  intro G M par powers A U C_sc hinteg hprim_axis i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line
  exact exists_goodPrimeData_of_primitiveAxes M
    (ERH.three_le_of_not_dvd_q₁ P hp_q1)
    (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
    G par powers hinteg hprim_axis i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line

/-- **Chart-free integral-tangent condition at `(S, t, p)` (independent of `M.K`!):**
every marked tangent vector `t τ • e_τ` is an integral Lie vector of the valuative model
`A = S.principal.group_{𝒪_p}` (`IsIntegralLieVector U (Pi.single τ (t τ))`). -/
def IsIntegralMarkedTangentAt
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (S : MarkedPrincipalCMStage P s K₀) (t : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let U := principalCartierUniformisation S.principal S.uniformisation p
  ∀ τ : P.Φ s, New.MarkedFrame.IsIntegralLieVector U (Pi.single τ (t τ))

/-- **Bridge from `MarkedTangentCoordinates` / `StageMarkedTangentDescent` to `IsPrimitiveMarkedTangentAt`:**
on ANY open `V ∋ 0` of `A = S.principal.group_{𝒪_p}` and coordinates `z : P.Φ s → Γ(A.left, V)`,
if each marked axis `t τ • e_τ` has at least one unit coordinate derivative `‖ιₚ (deriv (z j ∘ exp(c • t τ • e_τ)) 0)‖ = 1`
(such as `v j = 1` from `MarkedTangentCoordinates.exists_valuation_chart_column`), then
`IsPrimitiveMarkedTangentAt S t p` holds immediately! -/
theorem IsPrimitiveMarkedTangentAt.of_chart_norm_eq_one
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (S : MarkedPrincipalCMStage P s K₀) (t : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {V : ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens}
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left V)
    (z : P.Φ s → Γ(((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left, V))
    (hunit : ∀ τ : P.Φ s, ∃ j : P.Φ s,
      ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap
          (c • (Pi.single τ (t τ) : P.Φ s → ℂ)))) 0)‖ = 1) :
    IsPrimitiveMarkedTangentAt S t p := by
  intro τ
  obtain ⟨j, hj⟩ := hunit τ
  exact ⟨V, PointFn.ofSection (z j), hzero.comp _, PointFn.isRegularOn_ofSection (z j), hj⟩

/-- **Chart-free, `K₀`-independent `cmField_bounds` on ANY `MarkedPrincipalCMStage P s K₀`
(100% bypassing `erh-31` Record 122 Finding (3b)!):**
constructs the actual origin affine étale chart `(V, z)` (`powers.relativeDimension` +
`exists_isAffineOpen_isEtaleChart_zero`), Taylor point `x` (`exists_isTaylorPoint`), and unit
Jacobian `‖det J‖ = 1` (`norm_det_eq_one_of_primitive_eigenvectors`), discharging all 4 clauses
`C/END-12..15` of `M.HasCMCartierBounds hu` for EVERY good unramified odd prime `p` (`3 ≤ p`, `hu`)
of EVERY residue degree `f_w ≥ 1` directly on `S : MarkedPrincipalCMStage P s K₀` (ZERO `K₀ = M.K`
required!) from ONLY `IsIntegralMarkedTangentAt`, `IsPrimitiveMarkedTangentAt`, `hU`, and
chart-free `alongLine` `X`-readings `hgX_line`! -/
theorem HasCMCartierBounds.of_markedStage_chartFree_primitiveAxes
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (M : ERH.ThetaModel P s) (hp3 : 3 ≤ p)
    (S : MarkedPrincipalCMStage P s K₀)
    (par : S.principal.line.picClass.ParallelogramLaw)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hinteg_at : IsIntegralMarkedTangentAt S M.s_upper p)
    (hprim_axis : IsPrimitiveMarkedTangentAt S M.s_upper p)
    (i₀ : (S.principal.model par).chart)
    (hi₀_int : LandsIn (integralZero (A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group)
        (New.Parameters.embValRingToValRingCp (p := p)) ≫
        ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀))
    (hU : ∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
          (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
          (powers.signedDivisor S.lattice par)).basis 0 i₀))
    (W_X : P.Φ s → ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens)
    (hW_X : ∀ τ, LandsIn (integralZero (A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group)
      (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
    (gX : P.Φ s → PointFn ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left)
    (hgX_reg : ∀ τ, (gX τ).IsRegularOn (W_X τ))
    (hgX_line : ∀ (τ : P.Φ s) (v : P.Φ s → ℂ),
      alongLine v ((M.X τ).map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
          (atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap
            (M.s_upper * (c • v))))) :
    M.HasCMCartierBounds hu := by
  let U := principalCartierUniformisation S.principal S.uniformisation p
  obtain ⟨V, z, hV, hz, hzero, x, hx, htan, hprim⟩ :=
    exists_originEtaleChart_and_taylorPoint_of_markedTangents S powers M.s_upper hinteg_at hprim_axis
  have hgX_eq (τ : P.Φ s) : (M.X τ).map M.K.val.toRingHom = gX τ _ x := by
    have h0W : LandsIn (atGeneric U.expMap (M.s_upper * 0)) (W_X τ) := by
      rw [mul_zero]; exact landsIn_atGeneric_zero_of_integralZero U (hW_X τ)
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v ((M.X τ).map M.K.val.toRingHom) = alongLine v (gX τ _ x)
    rw [hgX_line τ v, (hx h0W).2 (gX τ) (hgX_reg τ) v]
  exact HasCMCartierBounds.of_markedStage_primitiveEtaleChart (hu := hu) M hp3 S par powers M.s_upper
    hV hz hzero x hx htan hprim i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_eq

/-- **Direct `M0` `TM`-independent `ERH.canonicalCMStage P s` `cmField_bounds` constructor
(100% BYPASSES `erh-31` Record 122 Finding (3b) — ZERO `canonicalCMStageOver`, ZERO `M.K` matching,
ZERO origin chart `(V, z, x)`, ZERO `hdet`, ZERO `htan`, ZERO `h₁`, ZERO `hcomp`!):**
for ANY `M : ERH.ThetaModel P s` and ANY good unramified odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`),
discharges ALL FOUR CLAUSES `C/END-12..15` of `M.HasCMCartierBounds` directly on the `TM`-independent
canonical stage `S := ERH.canonicalCMStage P s` over `ERH.canonicalCMStageField P s`! -/
theorem HasCMCartierBounds.of_canonicalCMStage_primitiveAxes
    (M : ERH.ThetaModel P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
     :
    let K₀ := ERH.canonicalCMStageField P s
    let S := ERH.canonicalCMStage P s
    let par := S.parallelogram
    let powers := ERH.canonicalCMStage_powers P s
    let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    IsIntegralMarkedTangentAt S M.s_upper p →
    IsPrimitiveMarkedTangentAt S M.s_upper p →
    ∀ (i₀ : (S.principal.model par).chart),
      LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀) →
      (∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀)) →
      ∀ (W_X : P.Φ s → A.left.Opens),
        (∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ)) →
        ∀ (gX : P.Φ s → PointFn A.left),
          (∀ τ, (gX τ).IsRegularOn (W_X τ)) →
          (∀ (τ : P.Φ s) (v : P.Φ s → ℂ),
            alongLine v ((M.X τ).map M.K.val.toRingHom) =
              taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
                (atGeneric U.expMap (M.s_upper * (c • v))))) →
          M.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  intro K₀ S par powers A U C_sc hinteg_at hprim_axis i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line
  exact HasCMCartierBounds.of_markedStage_chartFree_primitiveAxes M
    (ERH.three_le_of_not_dvd_q₁ P hp_q1) S par powers hinteg_at hprim_axis
    i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line

/-- **Bridge from `MarkedPrincipalCMStage.HasIntegralMarkedTangents` to `IsIntegralMarkedTangentAt`:**
when `K₀ = M.K`, global integral marked tangents on `S` immediately yield `IsIntegralMarkedTangentAt`
at every prime `p`. -/
private lemma isIntegralMarkedTangentAt_of_integralJets
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K) (t : P.Φ s → ℂ)
    (htan : ∀ j : P.Φ s × Unit,
      let v := (Pi.single j (t j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ S.principal.group,
        New.Arakelov.IsIntegralTangent S.principal.group x ∧
        New.IsJet (fun a ↦ (S.chart.expMap a).left) 0 (LinearMap.applyₗ v)
          (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left))
    (q : ℕ) [Fact q.Prime] [PadicPlace q] :
    IsIntegralMarkedTangentAt S t q :=
  isIntegralLieVector_of_integralJets S t htan q

theorem IsIntegralMarkedTangentAt.of_hasIntegralMarkedTangents
    (M : ERH.ThetaModel P s) (S : MarkedPrincipalCMStage P s M.K)
    (hinteg : S.HasIntegralMarkedTangents (T := M))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    IsIntegralMarkedTangentAt S M.s_upper p :=
  isIntegralMarkedTangentAt_of_integralJets S M.s_upper hinteg p

/-- **Bridge from ANY `p`-local étale chart `(V, z)` with `‖deriv‖ ≤ 1` to `IsIntegralMarkedTangentAt`:**
ZERO `K₀`-rationality of derivatives, ZERO global `V`, ZERO `IsAffineOpen V`!
On `A = S.principal.group_{𝒪_p}`, if `(V, z)` is an étale chart around `0` and every coordinate
derivative along `t τ • e_τ` has `p`-adic norm `≤ 1` (hence lies in `embValRing p`), then
`t τ • e_τ` is an integral Lie vector of `A` (`IsIntegralMarkedTangentAt S t p`). -/
theorem IsIntegralMarkedTangentAt.of_etaleChart_norm_le_one
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (S : MarkedPrincipalCMStage P s K₀) (t : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {V : ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left.Opens}
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
      (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left V)
    (z : P.Φ s → Γ(((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).left, V))
    (hz : IsEtaleChart ((Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group).hom V z)
    (hle : ∀ τ j : P.Φ s,
      ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (atGeneric (principalCartierUniformisation S.principal S.uniformisation p).expMap
          (c • (Pi.single τ (t τ) : P.Φ s → ℂ)))) 0)‖ ≤ 1) :
    IsIntegralMarkedTangentAt S t p := by
  intro τ
  let R := embValRing (p := p)
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
  let U := principalCartierUniformisation S.principal S.uniformisation p
  let w : P.Φ s → ℂ := Pi.single τ (t τ)
  let d : P.Φ s → ℂ := fun j ↦ deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
    (atGeneric U.expMap (c • w))) 0
  let d_int : P.Φ s → R := fun j ↦ ⟨d j, hle τ j⟩
  let b := specMap (TrivSqZeroExt.inlHom R R)
  have hzero_mk {X : Scheme.{0}} (s₀ : X ⟶ Spec (CommRingCat.of R)) :
      (0 : Over.mk s₀ ⟶ A).left = s₀ ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A).left := by
    have h := (comp_zero (M := A) (Over.homMk s₀ : Over.mk s₀ ⟶ 𝟙_ (Over (Spec (CommRingCat.of R))))).symm
    exact congrArg CommaMorphism.left h
  have h0b : LandsIn (0 : Over.mk b ⟶ A).left V := by
    rw [hzero_mk b]; exact hzero.comp _
  obtain ⟨y, ⟨hy_inf, hy_coords⟩, -⟩ :=
    hz.existsUnique_tangentCoords_eq h0b isSqZeroExt_fstHom (fun j ↦ TrivSqZeroExt.inr (d_int j)) (by simp)
  obtain ⟨jet, hjet⟩ := (U.immersive 0).1.exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  have hjet_base : jet ≫ A.hom = specMap (TrivSqZeroExt.inlHom ℂ ℂ) ≫ ValuativeArc.genericPt (O := R) :=
    hjet.comp_base_eq (s := A.hom) (b := ValuativeArc.genericPt (O := R)) fun v ↦
      Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap v)
  let bℂ := specMap (TrivSqZeroExt.inlHom ℂ ℂ) ≫ ValuativeArc.genericPt (O := R)
  have hbℂ_eq : specMap (New.Arakelov.dualMap R.subtype) ≫ b = bℂ := by
    dsimp only [b, bℂ, ValuativeArc.genericPt]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (New.Arakelov.dualMap_comp_inlHom R.subtype))
  let y_jet : Over.mk bℂ ⟶ A := Over.homMk jet hjet_base
  let a_res : Over.mk bℂ ⟶ Over.mk b := Over.homMk (specMap (New.Arakelov.dualMap R.subtype)) hbℂ_eq
  let y_ℂ : Over.mk bℂ ⟶ A := a_res ≫ y
  have hy_jet_inf : IsInfinitesimal (New.Arakelov.dualFst ℂ) y_jet := by
    have h_fst : Spec.map (New.Arakelov.dualFst ℂ) ≫ jet = atGeneric U.expMap 0 := hjet.fst_comp
    rw [atGeneric_expMap_zero] at h_fst
    apply Over.OverMorphism.ext
    have h_red : specMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ specMap (TrivSqZeroExt.inlHom ℂ ℂ) =
        𝟙 (Spec (CommRingCat.of ℂ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp))).trans (Spec.map_id _)
    have h_zero_left : (0 : Over.mk (Spec.map (New.Arakelov.dualFst ℂ) ≫ bℂ) ⟶ A).left =
        atGeneric U.expMap 0 := by
      rw [atGeneric_expMap_zero, hzero_mk]
      dsimp only [bℂ]
      rw [← Category.assoc, h_red, Category.id_comp]
    change Spec.map (New.Arakelov.dualFst ℂ) ≫ jet = _
    rw [h_zero_left, atGeneric_expMap_zero]
    exact h_fst
  have hy_ℂ_inf : IsInfinitesimal (New.Arakelov.dualFst ℂ) y_ℂ :=
    hy_inf.precomp a_res rfl (CommRingCat.ofHom R.subtype)
      (CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp [New.Arakelov.dualMap, New.Arakelov.dualFst]))
  have h0bℂ : LandsIn (0 : Over.mk bℂ ⟶ A).left V := by
    rw [hzero_mk bℂ]; exact hzero.comp _
  have h0_at0 : LandsIn (atGeneric U.expMap 0) V := by
    rw [atGeneric_expMap_zero]; exact hzero.comp _
  have hjet_eq : y_jet = y_ℂ := by
    refine (hz.existsUnique_tangentCoords_eq h0bℂ isSqZeroExt_fstHom (fun j ↦ TrivSqZeroExt.inr (d j)) (by simp)).unique
      ⟨hy_jet_inf, ?_⟩ ⟨hy_ℂ_inf, ?_⟩
    · funext j
      have h_val := hjet.ofSection_eq h0_at0 (z j)
      have h_zero_val : PointFn.ofSection (z j) (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) (0 : Over.mk bℂ ⟶ A).left =
          algebraMap ℂ (TrivSqZeroExt ℂ ℂ)
            (PointFn.ofSection (z j) (CommRingCat.of ℂ) (atGeneric U.expMap 0)) := by
        have h_left : (0 : Over.mk bℂ ⟶ A).left =
            specMap (TrivSqZeroExt.inlHom ℂ ℂ) ≫ atGeneric U.expMap 0 := by
          rw [atGeneric_expMap_zero, hzero_mk bℂ]; exact Category.assoc _ _ _
        rw [h_left]
        exact PointFn.isRegularOn_ofSection (z j) _ _ h0_at0
      have dv : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (atGeneric U.expMap v)) 0 :=
        ((U.immersive 0).1 (PointFn.isRegularOn_ofSection (z j)) h0_at0).2.differentiableAt
      have hline : HasDerivAt (fun c : ℂ ↦ c • w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
      have houter : HasFDerivAt (fun v ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (atGeneric U.expMap v))
          (fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (atGeneric U.expMap v)) 0) ((0 : ℂ) • w) := by
        simpa only [zero_smul] using dv.hasFDerivAt
      have hd_eq : fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (atGeneric U.expMap v)) 0 w = d j :=
        (houter.comp_hasDerivAt (0 : ℂ) hline).deriv.symm
      change PointFn.ofSection (z j) (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) jet -
          PointFn.ofSection (z j) (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) (0 : Over.mk bℂ ⟶ A).left =
        TrivSqZeroExt.inr (d j)
      rw [h_val, h_zero_val]
      apply TrivSqZeroExt.ext
      · simp [TrivSqZeroExt.algebraMap_eq_inl]
      · simp [TrivSqZeroExt.algebraMap_eq_inl]
        exact hd_eq
    · have : IsSqZeroExt (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) := isSqZeroExt_fstHom
      rw [IsEtaleChart.tangentCoords_comp h0b hy_inf a_res rfl, hy_coords]
      funext j
      simp [New.Arakelov.dualMap, d_int]
  have hjet_left : jet = specMap (New.Arakelov.dualMap R.subtype) ≫ y.left :=
    congrArg CommaMorphism.left hjet_eq
  refine ⟨y, hy_inf, fun W hW f ↦ ?_⟩
  have lands : LandsIn y.left W := by
    apply (isSqZeroExt_fstHom (R := R) (M := R)).landsIn_of_comp
    rw [hy_inf.map_comp_left]
    exact hW.comp _
  have zero : LandsIn (atGeneric U.expMap 0) W := by
    rw [atGeneric_expMap_zero]; exact hW.comp _
  let F (v : P.Φ s → ℂ) := PointFn.ofSection f (CommRingCat.of ℂ) (atGeneric U.expMap v)
  have dv : DifferentiableAt ℂ F 0 := ((U.immersive 0).1 (PointFn.isRegularOn_ofSection f) zero).2.differentiableAt
  have line : HasDerivAt (fun c : ℂ ↦ c • w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  have dline : deriv (fun c : ℂ ↦ F (c • w)) 0 = fderiv ℂ F 0 w := by
    have outer : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • w) := by
      simpa only [zero_smul] using dv.hasFDerivAt
    exact (outer.comp_hasDerivAt (0 : ℂ) line).deriv
  have r := hjet.ofSection_eq zero f
  rw [hjet_left, PointFn.isRegularOn_ofSection f (CommRingCat.ofHom (New.Arakelov.dualMap R.subtype)) y.left lands] at r
  have val : (PointFn.ofSection f _ y.left).snd.val = fderiv ℂ F 0 w := by
    simpa [F, New.Arakelov.snd_dualMap] using congrArg TrivSqZeroExt.snd r
  exact val.trans dline.symm

/-- **Bridge from `MarkedTangentCoordinates` (`IsUnit` in `embValRing p`, e.g. `v j = 1` from
`IsLieChart.exists_valuation_marked_point`) to `IsPrimitiveMarkedTangentAt`:**
if each marked axis `t τ • e_τ` is realized by an integral dual-number point `y` (`IsIntegralLieVector`)
whose `.snd` coordinate on some regular section `f` near `0` is a unit of `embValRing p`, then
`IsPrimitiveMarkedTangentAt S t p` holds! -/
theorem IsPrimitiveMarkedTangentAt.of_isIntegralLieVector_unit
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (S : MarkedPrincipalCMStage P s K₀) (t : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hunit : ∀ τ : P.Φ s,
      let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj S.principal.group
      let U := principalCartierUniformisation S.principal S.uniformisation p
      ∃ (y : Over.mk (specMap (TrivSqZeroExt.inlHom (embValRing (p := p)) (embValRing (p := p)))) ⟶ A)
        (_ : IsInfinitesimal (New.Arakelov.dualFst (embValRing (p := p))) y)
        (V : A.left.Opens) (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
        (f : Γ(A.left, V)),
        (PointFn.ofSection f _ y.left).snd.val =
          deriv (fun c : ℂ ↦ PointFn.ofSection f (CommRingCat.of ℂ)
            (atGeneric U.expMap (c • (Pi.single τ (t τ) : P.Φ s → ℂ)))) 0 ∧
        IsUnit (PointFn.ofSection f _ y.left).snd) :
    IsPrimitiveMarkedTangentAt S t p := by
  intro τ
  obtain ⟨y, -, V, hzero, f, hderiv, hu⟩ := hunit τ
  refine ⟨V, PointFn.ofSection f, hzero.comp _, PointFn.isRegularOn_ofSection f, ?_⟩
  rw [← hderiv]
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq]
  have hle1 : ‖ιₚ (u : embValRing (p := p)).val‖ ≤ 1 := (u : embValRing (p := p)).property
  have hle2 : ‖ιₚ (↑u⁻¹ : embValRing (p := p)).val‖ ≤ 1 := (↑u⁻¹ : embValRing (p := p)).property
  have hmul : ‖ιₚ (u : embValRing (p := p)).val‖ * ‖ιₚ (↑u⁻¹ : embValRing (p := p)).val‖ = 1 := by
    rw [← norm_mul, ← map_mul]
    have h1 : ((u : embValRing (p := p)).val : ℂ) * (↑u⁻¹ : embValRing (p := p)).val = 1 :=
      congrArg Subtype.val u.mul_inv
    rw [h1, map_one, norm_one]
  nlinarith [norm_nonneg (ιₚ (u : embValRing (p := p)).val), norm_nonneg (ιₚ (↑u⁻¹ : embValRing (p := p)).val)]

/-- **Direct `M0` `ERH.canonicalCMStageOver P s F hF` chart-free `cmField_bounds` constructor
(100% COMPATIBLE WITH `erh-31` Record 122 Finding (3a) AND 100% BYPASSING Finding (3b)!):**
works for ANY finite extension `F ≥ ERH.canonicalCMStageField P s` (e.g. `F` where the cotangent
module is free over `𝓞_F`) and ANY `M : ERH.ThetaModel P s` with **ZERO** requirement that
`M.K ≤ F` or `F = M.K`! Discharges ALL FOUR CLAUSES `C/END-12..15` of `M.HasCMCartierBounds` for
every good unramified odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`) of every residue degree `f_w ≥ 1`! -/
theorem HasCMCartierBounds.of_canonicalCMStageOver_chartFree_primitiveAxes
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (hF : ERH.canonicalCMStageField P s ≤ F)
    (M : ERH.ThetaModel P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
     :
    let S := ERH.canonicalCMStageOver P s F hF
    let par := S.parallelogram
    let powers := ERH.canonicalCMStageOver_powers P s F hF
    let A := (Over.pullback (integralBase F.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    IsIntegralMarkedTangentAt S M.s_upper p →
    IsPrimitiveMarkedTangentAt S M.s_upper p →
    ∀ (i₀ : (S.principal.model par).chart),
      LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀) →
      (∀ v, alongLine v (M.U.map M.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (M.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀)) →
      ∀ (W_X : P.Φ s → A.left.Opens),
        (∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ)) →
        ∀ (gX : P.Φ s → PointFn A.left),
          (∀ τ, (gX τ).IsRegularOn (W_X τ)) →
          (∀ (τ : P.Φ s) (v : P.Φ s → ℂ),
            alongLine v ((M.X τ).map M.K.val.toRingHom) =
              taylorAtZero (fun c : ℂ ↦ gX τ (CommRingCat.of ℂ)
                (atGeneric U.expMap (M.s_upper * (c • v))))) →
          M.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  intro S par powers A U C_sc hinteg_at hprim_axis i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line
  exact HasCMCartierBounds.of_markedStage_chartFree_primitiveAxes M
    (ERH.three_le_of_not_dvd_q₁ P hp_q1) S par powers hinteg_at hprim_axis
    i₀ hi₀_int hU W_X hW_X gX hgX_reg hgX_line

/-! ## §8. Direct `ERH.JointStageRealization` (`EF-PLAN-002 · M1`) `C-DIV-GOOD` Constructors

Directly consumes `carbon-24`'s frozen `ERH.JointStageRealization P s` (`JointStageRealization.lean`)
on `R.chartStage = ERH.canonicalCMStageOver P s R.chartField R.le_chartField` — **100% bypassing**
`erh-31` Record 122 Finding `(3b)` (ZERO base-change of `R.chartStage` to `R.model.K`, ZERO `hdet`,
ZERO `hcomp`, ZERO `V/z/x` reconstruction): every good unramified odd prime `p` (`¬ p ∣ P.q₁ s`,
`p ≠ P.d`) of every residue degree `f_w ≥ 1` discharges all four clauses `C/END-12..15` of
`R.model.HasCMCartierBounds` from ONLY 1st-order tangent integrality `htan` (already supplied by
`JointStageTangentData.goodPrime_tangent_int` via `ERH.not_dvd_discr_of_not_dvd_q₁`) + 1-dimensional
per-mark nonvanishing mod `p` (`hprim` / `IsPrimitiveMarkedTangentAt`)! -/

/-- **Direct `ERH.JointStageRealization P s` (`M1`) `C-DIV-GOOD` constructor (100% eliminates
`erh-31` Record 122 Finding (3b)!):**
from ANY `R : ERH.JointStageRealization P s` and ANY good unramified odd prime `p`
(`¬ p ∣ P.q₁ s`, `p ≠ P.d`) of ANY residue degree `f_w ≥ 1`, discharges ALL FOUR CLAUSES
`C/END-12..15` of `R.model.HasCMCartierBounds` directly on `R.chartStage` from ONLY:
- `htan`: 1st-order tangent integrality `‖ιₚ (R.model.K.val (coeff (single τ' 1) (R.model.X τ)))‖ ≤ 1`,
- `hprim`: 1-dimensional per-mark nonvanishing mod `p` `∀ τ, ∃ i, ‖ιₚ (R.model.K.val (coeff (single τ 1) (R.model.X i)))‖ = 1`
(ZERO `‖det‖ = 1`, ZERO `hcomp`, ZERO `V/z/x`, ZERO `canonicalCMStageOver` base change to `R.model.K`!). -/
theorem HasCMCartierBounds.of_jointStageRealization
    (R : ERH.JointStageRealization P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (htan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ' 1) (R.model.X τ)))‖ ≤ 1)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) :
    R.model.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  have hU : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.chartField.val.toRingHom)
          (M := R.chartStage.principal.model R.chartStage.parallelogram)
          R.chartStage.uniformisation R.chartStage.lattice R.chartStage.principal.isSection
          (R.chartStage_powers.signedDivisor R.chartStage.lattice R.chartStage.parallelogram)).basis
            (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) R.originChartIdx /
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.chartField.val.toRingHom)
          (M := R.chartStage.principal.model R.chartStage.parallelogram)
          R.chartStage.uniformisation R.chartStage.lattice R.chartStage.principal.isSection
          (R.chartStage_powers.signedDivisor R.chartStage.lattice R.chartStage.parallelogram)).basis
            0 R.originChartIdx) := by
    intro v
    have h1 := R.U_reads v
    have hmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        (fun j : P.Φ s × Unit ↦ c * (R.model.s_upper j.1 * v j.1)) :=
      funext fun y ↦ mul_left_comm _ _ _
    simp_rw [hmul] at h1
    exact h1
  have hX : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      alongLine v ((R.model.X j).map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.chartField.val.toRingHom)
                (M := R.chartStage.principal.model R.chartStage.parallelogram)
                R.chartStage.uniformisation R.chartStage.lattice R.chartStage.principal.isSection
                (R.chartStage_powers.signedDivisor R.chartStage.lattice R.chartStage.parallelogram)).point
                  (fun y ↦ c * (R.model.s_upper y.1 * v y.1))) -
            PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
              ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.chartField.val.toRingHom)
                (M := R.chartStage.principal.model R.chartStage.parallelogram)
                R.chartStage.uniformisation R.chartStage.lattice R.chartStage.principal.isSection
                (R.chartStage_powers.signedDivisor R.chartStage.lattice R.chartStage.parallelogram)).point 0)) := by
    intro j v
    have h1 := R.X_reads j v
    have hmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        (fun y : P.Φ s × Unit ↦ c * (R.model.s_upper y.1 * v y.1)) :=
      funext fun y ↦ mul_left_comm _ _ _
    simp_rw [hmul] at h1
    exact h1
  exact HasCMCartierBounds.of_markedStage_primitiveGlobalEtaleChart R.model
    (ERH.three_le_of_not_dvd_q₁ P hp_q1) R.chartStage R.chartStage.parallelogram R.chartStage_powers
    R.originChartIdx R.originOpen R.originOpen_isAffine R.originOpen_le_line
    R.originCoords R.originCoords_isEtale R.origin_landsIn hU hX htan hprim

/-- **Direct `ERH.JointStageRealization.ofFactory` (`M6`) `C-DIV-GOOD` constructor:**
on `R := ERH.JointStageRealization.ofFactory C T L`, `T.goodPrime_tangent_int` +
`ERH.not_dvd_discr_of_not_dvd_q₁` AUTOMATICALLY discharge `htan` for every good odd prime
(`¬ p ∣ P.q₁ s`, `p ≠ P.d`), leaving ONLY the 1-dimensional per-mark nonvanishing mod `p`
(`∀ τ, ∃ i, ‖ιₚ (C.chartField.val (coeff (single τ 1) (C.X₀ i)))‖ = 1`)! -/
theorem HasCMCartierBounds.of_jointStageFactory
    (C : ERH.JointStageChartData P s)
    (T : ERH.JointStageTangentData P s C)
    (L : ERH.JointStageSplitLevelData P s C)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s,
      ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1) :
    (ERH.JointStageRealization.ofFactory C T L).model.HasCMCartierBounds
      (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  have hspec := (ERH.JointStageRealization.exists_ofFactory C T L).choose_spec
  have hX_coeff (τ τ' : P.Φ s) :
      (ERH.JointStageRealization.ofFactory C T L).model.K.val
          (coeff (Finsupp.single τ' 1) ((ERH.JointStageRealization.ofFactory C T L).model.X τ)) =
        C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)) := by
    have h := congrArg (coeff (Finsupp.single τ' 1)) (hspec.2.2.2.2 τ)
    exact (coeff_map _ _ _).symm.trans (h.trans (coeff_map _ _ _))
  refine HasCMCartierBounds.of_jointStageRealization
    (ERH.JointStageRealization.ofFactory C T L) hp_q1 hp_d (fun τ τ' ↦ ?_) (fun τ ↦ ?_)
  · rw [hX_coeff]
    exact T.goodPrime_tangent_int p ⟨hp_q1, hp_d, ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1⟩ τ τ'
  · obtain ⟨i, hi⟩ := hprim τ
    exact ⟨i, by rw [hX_coeff]; exact hi⟩

/-- **Chart-free `M-TANGENT` variant on `R : ERH.JointStageRealization P s`:**
takes chart-free `IsIntegralMarkedTangentAt` + `IsPrimitiveMarkedTangentAt` directly on
`R.chartStage` (eliminating `htan`/`hprim` on `R.model.X` in favor of intrinsic `A = R.chartStage_{𝒪_p}`
Lie-vector primitivity)! -/
theorem HasCMCartierBounds.of_jointStageRealization_primitiveAxes
    (R : ERH.JointStageRealization P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hinteg_at : IsIntegralMarkedTangentAt R.chartStage R.model.s_upper p)
    (hprim_axis : IsPrimitiveMarkedTangentAt R.chartStage R.model.s_upper p) :
    R.model.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  let S := R.chartStage
  let A := (Over.pullback (integralBase R.chartField.val.toRingHom p)).obj S.principal.group
  let U := principalCartierUniformisation S.principal S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  let π_int : A.left ⟶ S.principal.group.left :=
    Limits.pullback.fst S.principal.group.hom (integralBase R.chartField.val.toRingHom p)
  let z : P.Φ s → Γ(A.left, π_int ⁻¹ᵁ R.originOpen) := fun j ↦ π_int.app R.originOpen (R.originCoords j)
  have hX (j : P.Φ s) (v : P.Φ s → ℂ) :
      alongLine v ((R.model.X j).map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
              (S.chart.point (fun y ↦ c * (R.model.s_upper y.1 * v y.1))) -
            PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ) (S.chart.point 0)) := by
    have h1 := R.X_reads j v
    have hmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        (fun y : P.Φ s × Unit ↦ c * (R.model.s_upper y.1 * v y.1)) :=
      funext fun y ↦ mul_left_comm _ _ _
    simp_rw [hmul] at h1
    exact h1
  obtain ⟨hV, hz, hzero, x, hx, _, _, _, hchart_eq⟩ :=
    exists_pullback_globalEtaleChart_data (p := p) R.model S R.originOpen
      R.originOpen_isAffine R.originCoords R.originCoords_isEtale R.origin_landsIn hX
  have htan_chart := norm_coeff_chartParam_le_one_of_isIntegralLieVector U R.model.s_upper z hzero hx hinteg_at
  have hprim_chart :=
    exists_norm_coeff_chartParam_eq_one_of_primitive U R.model.s_upper hV hz hzero hx htan_chart hprim_axis
  have htan (i τ : P.Φ s) : ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1 := by
    have h := htan_chart i τ
    rw [hchart_eq i, coeff_map] at h
    exact h
  have hprim (τ : P.Φ s) : ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1 := by
    obtain ⟨i, hi⟩ := hprim_chart τ
    rw [hchart_eq i, coeff_map] at hi
    exact ⟨i, hi⟩
  exact HasCMCartierBounds.of_jointStageRealization R hp_q1 hp_d htan hprim

/-- **Direct `ERH.JointStageRealization` -> `DivisibilityAssembly` / `hasStandardDataDivisibility_of_thetaModel`
good-prime `cmField_inputs` supplier (`C/END-12..15`):**
for ANY `R : ERH.JointStageRealization P s` and ANY good unramified odd prime `p`
(`¬ p ∣ P.q₁ s`, `p ≠ P.d`) of ANY residue degree `f_w ≥ 1`, delivers the EXACT good-prime
conjunction consumed by `New.Parameters.hasStandardDataDivisibility_of_thetaModel` directly from
`htan` + 1-dimensional `hprim` (ZERO `HasGoodPrimeMarkedStageData`, ZERO `M6 → D1` Record 122
Finding (3b) gap!). -/
theorem HasCMCartierBounds.cmField_inputs_of_jointStageRealization
    (R : ERH.JointStageRealization P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (htan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ' 1) (R.model.X τ)))‖ ≤ 1)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) :
    ‖ιₚ (R.model.K.val (constantCoeff R.model.U))‖ ≤ 1 ∧
      ∃ G_pat : ERH.CMFieldPatternInputs (P.E s) p
          (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
          (ERH.three_le_of_not_dvd_q₁ P hp_q1)
          (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm
            ((ERH.thetaModelNormU P R.model).map (ιₚ.comp R.model.K.val.toRingHom))),
        ∀ τ : P.Φ s,
          ((R.model.X τ).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
            (fun τ' : P.Φ s ↦ (G_pat.t τ' : ℂ_[p])) ∈ New.seriesToCp.range :=
  (HasCMCartierBounds.of_jointStageRealization R hp_q1 hp_d htan hprim).cmField_inputs
    (ERH.three_le_of_not_dvd_q₁ P hp_q1)

private lemma exists_inv_padicPrime_not_int
    (F : IntermediateField ℚ ℂ) [NumberField F] (q : ℕ) [Fact q.Prime] [PadicPlace q] :
    ∃ y : F, y ∉ (algebraMap (𝓞 F) F).range ∧
      ∀ a : 𝓞 F, ‖ιₚ (p := q) (F.val (a : F))‖ < 1 →
        ∃ b : 𝓞 F, algebraMap (𝓞 F) F b = y * algebraMap (𝓞 F) F a := by
  let 𝔭 : Ideal (𝓞 F) :=
    { carrier := {a : 𝓞 F | ‖ιₚ (p := q) (F.val (a : F))‖ < 1}
      add_mem' := fun {a b} ha hb ↦ by
        change ‖ιₚ (p := q) (F.val (algebraMap (𝓞 F) F (a + b)))‖ < 1
        rw [map_add, map_add, map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by change ‖ιₚ (p := q) (F.val (algebraMap (𝓞 F) F 0))‖ < 1; simp
      smul_mem' := fun r {a} ha ↦ by
        change ‖ιₚ (p := q) (F.val (algebraMap (𝓞 F) F (r * a)))‖ < 1
        rw [map_mul, map_mul, map_mul, norm_mul]
        have hr : ‖ιₚ (p := q) (F.val (r : F))‖ ≤ 1 :=
          New.norm_iota_le_one_of_isIntegral
            ((RingOfIntegers.isIntegral_coe r).map (F.val.restrictScalars ℤ)) q
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr) ha }
  have h𝔭_ne_top : 𝔭 ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 F) ∈ 𝔭 := htop ▸ Submodule.mem_top
    change ‖ιₚ (p := q) (F.val ((1 : 𝓞 F) : F))‖ < 1 at h1; simp at h1
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have hq_mem : (q : 𝓞 F) ∈ 𝔭 := by
      change ‖ιₚ (p := q) (F.val ((q : 𝓞 F) : F))‖ < 1
      have hcast : ιₚ (p := q) (F.val ((q : 𝓞 F) : F)) = (q : ℂ_[q]) := by simp
      rw [hcast, norm_p_eq_inv]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).two_le
      have hpos : (0 : ℝ) < (q : ℝ) := by linarith
      rw [inv_lt_one_iff₀]; right; linarith
    rw [hbot, Ideal.mem_bot] at hq_mem
    exact (Fact.out : q.Prime).ne_zero (Nat.cast_eq_zero.mp hq_mem)
  have h𝔭_frac_ne : (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := fun h0 ↦
    h𝔭_ne_bot (FractionalIdeal.coeIdeal_eq_zero.mp h0)
  have hnot_le : ¬ ((𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹ ≤ 1) := by
    intro hle
    have h1_le : (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤ 𝔭 := by
      calc (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
          = (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) *
              (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹ := (mul_inv_cancel₀ h𝔭_frac_ne).symm
        _ ≤ (𝔭 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) * 1 := by gcongr
        _ = 𝔭 := mul_one _
    have htop : (⊤ : Ideal (𝓞 F)) ≤ 𝔭 := by
      rw [← FractionalIdeal.coeIdeal_le_coeIdeal (K := F), FractionalIdeal.coeIdeal_top]
      exact h1_le
    exact h𝔭_ne_top (top_le_iff.mp htop)
  obtain ⟨y, hy_inv, hy_not_one⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  refine ⟨y, fun hy_int ↦ hy_not_one (by simpa [FractionalIdeal.mem_one_iff] using hy_int), fun a ha ↦ ?_⟩
  have hprod : y * algebraMap (𝓞 F) F a ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [← inv_mul_cancel₀ h𝔭_frac_ne]
    exact FractionalIdeal.mul_mem_mul hy_inv
      ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 F))).mpr ⟨a, ha, rfl⟩)
  exact (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 F))).1 hprod

private lemma padicColumns_of_integralEigenlines
    (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      (∀ i : P.Φ s,
        y * IntermediateField.inclusion hKF (coeff (Finsupp.single τ 1) (R.model.X i)) ∈
          (algebraMap (𝓞 F) F).range) ↔
        y ∈ (algebraMap (𝓞 F) F).range) :
    (∀ i τ : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
    (∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) := by
  have hint_coeff (τ i : P.Φ s) :
      ∃ a : 𝓞 F, algebraMap (𝓞 F) F a =
        IntermediateField.inclusion hKF (coeff (Finsupp.single τ 1) (R.model.X i)) := by
    have h1 := (h_eig τ 1).mpr ⟨1, map_one _⟩ i
    rwa [one_mul] at h1
  have hval_eq (x : R.model.K) : R.model.K.val x = F.val (IntermediateField.inclusion hKF x) := rfl
  have htan (i τ : P.Φ s) :
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1 := by
    obtain ⟨a, ha⟩ := hint_coeff τ i
    rw [hval_eq, ← ha]
    exact New.norm_iota_le_one_of_isIntegral
      ((RingOfIntegers.isIntegral_coe a).map (F.val.restrictScalars ℤ)) p
  refine ⟨htan, fun τ ↦ ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨y, hy_not_int, hy_mul⟩ := exists_inv_padicPrime_not_int F p
  refine hy_not_int ((h_eig τ y).mp fun i ↦ ?_)
  obtain ⟨a, ha⟩ := hint_coeff τ i
  have ha_lt : ‖ιₚ (F.val (a : F))‖ < 1 := by
    rw [show (a : F) = algebraMap (𝓞 F) F a from rfl, ha, ← hval_eq]
    exact lt_of_le_of_ne (htan i τ) (hno i)
  obtain ⟨b, hb⟩ := hy_mul a ha_lt
  exact ⟨b, ha ▸ hb⟩

/-- **Prime-free integral-eigenline `C-DIV-GOOD` theorem on `ERH.JointStageRealization P s`:**
for ANY `R : ERH.JointStageRealization P s`, ANY finite extension `F ≥ R.model.K` (including
`F = R.model.K` or `F = R_rec.field` from `canonicalScaledReciprocity`), and ANY good unramified
odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`) of ANY residue degree `f_w ≥ 1`, discharges ALL FOUR
CLAUSES `C/END-12..15` of `R.model.HasCMCartierBounds` from ONLY the SINGLE prime-free algebraic
eigenline primitivity condition over `F`:
`∀ τ y, (∀ i, y * coeff (single τ 1) (R.model.X i) ∈ 𝓞 F) ↔ y ∈ 𝓞 F`
(ZERO `∀ p`, ZERO `htan`, ZERO `hprim`, ZERO `hdet`, ZERO `hcomp`, ZERO `V/z/x`)! -/
theorem HasCMCartierBounds.of_jointStageRealization_of_integralEigenlines
    (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      (∀ i : P.Φ s,
        y * IntermediateField.inclusion hKF (coeff (Finsupp.single τ 1) (R.model.X i)) ∈
          (algebraMap (𝓞 F) F).range) ↔
        y ∈ (algebraMap (𝓞 F) F).range)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    R.model.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  obtain ⟨htan, hprim⟩ := padicColumns_of_integralEigenlines (p := p) R F hKF h_eig
  exact HasCMCartierBounds.of_jointStageRealization R hp_q1 hp_d htan hprim

/-- **Direct `DivisibilityAssembly` / `hasStandardDataDivisibility_of_thetaModel` good-prime
`cmField_inputs` from `ERH.JointStageRealization` + prime-free `h_eig` (`C/END-12..15`):** -/
theorem HasCMCartierBounds.cmField_inputs_of_jointStageRealization_of_integralEigenlines
    (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      (∀ i : P.Φ s,
        y * IntermediateField.inclusion hKF (coeff (Finsupp.single τ 1) (R.model.X i)) ∈
          (algebraMap (𝓞 F) F).range) ↔
        y ∈ (algebraMap (𝓞 F) F).range)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    ‖ιₚ (R.model.K.val (constantCoeff R.model.U))‖ ≤ 1 ∧
      ∃ G_pat : ERH.CMFieldPatternInputs (P.E s) p
          (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
          (ERH.three_le_of_not_dvd_q₁ P hp_q1)
          (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm
            ((ERH.thetaModelNormU P R.model).map (ιₚ.comp R.model.K.val.toRingHom))),
        ∀ τ : P.Φ s,
          ((R.model.X τ).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
            (fun τ' : P.Φ s ↦ (G_pat.t τ' : ℂ_[p])) ∈ New.seriesToCp.range :=
  (HasCMCartierBounds.of_jointStageRealization_of_integralEigenlines R F hKF h_eig hp_q1 hp_d).cmField_inputs
    (ERH.three_le_of_not_dvd_q₁ P hp_q1)

/-- Any global étale chart `(V, z)` containing the zero section over `Spec (𝓞 K₀)` induces a
generic `IsLieChart` over `genericBase K₀` whose `lieLattice` is literally `(𝓞 K₀)^ι`. -/
private theorem exists_isLieChart_and_mem_lieLattice_of_globalEtaleChart
    {K₀ : Type} [Field K₀] [NumberField K₀]
    {O : Type} [Ring O] {A : Over (Spec (CommRingCat.of (𝓞 K₀)))} [AddObj A] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} (z : ι → Γ(A.left, V)) (hz : IsEtaleChart A.hom V z)
    (h0 : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A).left V) :
    ∃ m : O → Matrix ι ι (CommRingCat.of K₀),
      IsLieChart A (New.Arakelov.genericBase K₀) V z m ∧
      ∀ c : ι → K₀,
        c ∈ New.Arakelov.lieLattice A z ↔ ∀ i : ι, c i ∈ (algebraMap (𝓞 K₀) K₀).range := by
  let e_ι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let z_fin : Fin (Fintype.card ι) → Γ(A.left, V) := fun j ↦ z (e_ι.symm j)
  have hz_fin : IsEtaleChart A.hom V z_fin := isEtaleChart_reindex e_ι.symm hz
  obtain ⟨m_fin, hm_fin⟩ :=
    hz_fin.exists_isLieChart_on_base (O := O) (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) h0
  have hz_lie_fin : IsLieChart A (New.Arakelov.genericBase K₀) V z_fin
      (fun a ↦ (m_fin a).map (CommRingCat.ofHom (algebraMap (𝓞 K₀) K₀))) :=
    hm_fin (by simp [New.Arakelov.genericBase])
  let m : O → Matrix ι ι (CommRingCat.of K₀) :=
    fun a ↦ Matrix.of fun i j ↦ (m_fin a).map (CommRingCat.ofHom (algebraMap (𝓞 K₀) K₀)) (e_ι i) (e_ι j)
  have hz_orig : IsLieChart A (New.Arakelov.genericBase K₀) V z m := by
    refine IsLieChart.of_isEtaleChart hz
      (fun C φ t ht ↦ hz_lie_fin.zero_landsIn ht)
      (fun C φ t ht D ψ _ y hy a ↦ ?_)
      (fun C φ t ht D ψ _ y x hy hx ↦ ?_)
    · funext i
      have h1 := congrFun (hz_lie_fin.tangentCoords_smul ht hy a) (e_ι i)
      have htc (k : ι) : tangentCoords z_fin y (e_ι k) = tangentCoords z y k := by
        simp only [tangentCoords, z_fin, e_ι.symm_apply_apply]
      have htc_a (k : ι) : tangentCoords z_fin (a • y) (e_ι k) = tangentCoords z (a • y) k := by
        simp only [tangentCoords, z_fin, e_ι.symm_apply_apply]
      refine (htc_a i).symm.trans (h1.trans ?_)
      change ∑ j : Fin (Fintype.card ι), _ * tangentCoords z_fin y j =
        ∑ k : ι, _ * tangentCoords z y k
      rw [← e_ι.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [htc k]; rfl
    · funext i
      have h1 := congrFun (hz_lie_fin.tangentCoords_add ht hy hx) (e_ι i)
      simp only [tangentCoords, z_fin, Pi.add_apply, e_ι.symm_apply_apply] at h1 ⊢
      exact h1
  have h0_int : LandsIn (0 : Over.mk (New.Arakelov.intDualBase K₀) ⟶ A).left V := by
    have h0_eq : (0 : Over.mk (New.Arakelov.intDualBase K₀) ⟶ A).left =
        New.Arakelov.intDualBase K₀ ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A).left := by
      have h := (comp_zero (M := A) (Over.homMk (New.Arakelov.intDualBase K₀) :
        Over.mk (New.Arakelov.intDualBase K₀) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))))).symm
      exact congrArg CommaMorphism.left h
    rw [h0_eq]; exact h0.comp _
  refine ⟨m, hz_orig, fun c ↦ ?_⟩
  rw [New.Arakelov.mem_lieLattice_iff A z hz_orig]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hy_coords :=
      New.Arakelov.tangentCoords_dualRestrict (z := z) (algebraMap (𝓞 K₀) K₀) rfl h0_int hy
    have hres := congrFun hy_coords i
    refine ⟨(tangentCoords z y i).snd, ?_⟩
    change algebraMap (𝓞 K₀) K₀ (tangentCoords z y i).snd =
      (tangentCoords z (New.Arakelov.dualRestrict (algebraMap (𝓞 K₀) K₀) rfl y) i).snd
    have hsnd := congrArg TrivSqZeroExt.snd hres
    simpa only [Function.comp_apply, New.Arakelov.snd_dualMap] using hsnd.symm
  · intro hc
    choose a ha using hc
    obtain ⟨y, ⟨hy_inf, hy_coords⟩, -⟩ :=
      hz.existsUnique_tangentCoords_eq h0_int isSqZeroExt_fstHom
        (fun i ↦ TrivSqZeroExt.inr (a i)) (by simp)
    refine ⟨y, hy_inf, ?_⟩
    funext i
    have hres := congrFun (New.Arakelov.tangentCoords_dualRestrict (z := z)
      (algebraMap (𝓞 K₀) K₀) rfl h0_int hy_inf) i
    have hsnd := congrArg TrivSqZeroExt.snd hres
    rw [Function.comp_apply, congrFun hy_coords i, New.Arakelov.snd_dualMap,
      TrivSqZeroExt.snd_inr, ha i] at hsnd
    exact hsnd

/-- **Unified Lane D (`C-DIV-GOOD`) × Lane H/R (`h_eig`) bridge on `ERH.JointStageRealization P s`:**
for ANY generic Lie chart `(U_w, w, m_w, hw)` on `R.chartStage.principal.group` over
`genericBase R.chartField`, ANY extension `F ≥ R.model.K`, and ANY matrix
`B : Matrix (P.Φ s) (P.Φ s) F` recording the marked-axis derivatives of `w` along
`R.model.s_upper τ • e_τ`:
from ONLY Lane H/R's marked-axis primitivity `h_eig` on the extended Lie lattice
`Submodule.span (𝓞 F) (incl ∘ · '' lieLattice R.chartStage.principal.group w)` (equivalent to
`Pi.single τ y ∈ markedAxisLattice ↔ y ∈ 𝓞 F`!), proves ALL FOUR CLAUSES `C/END-12..15` of
`R.model.HasCMCartierBounds` at EVERY good unramified odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`)
of EVERY residue degree `f_w ≥ 1`! -/
theorem HasCMCartierBounds.of_jointStageRealization_of_lieChart_h_eig
    (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    {O : Type} [Ring O] [ModuleObj O R.chartStage.principal.group]
    {U_w : R.chartStage.principal.group.left.Opens}
    (w : P.Φ s → Γ(R.chartStage.principal.group.left, U_w))
    {m_w : O → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of R.chartField)}
    (hw : IsLieChart R.chartStage.principal.group (New.Arakelov.genericBase R.chartField) U_w w m_w)
    (B : Matrix (P.Φ s) (P.Φ s) F)
    (hB : ∀ (i τ : P.Φ s),
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (w i) (CommRingCat.of ℂ)
          ((markedExpMap (M := R.chartStage.principal.model R.chartStage.parallelogram)
            R.chartStage.uniformisation) v).left) 0 (Pi.single (τ, ()) (R.model.s_upper τ)) =
      F.val (B i τ))
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      B.mulVec (Pi.single τ y) ∈
        Submodule.span (𝓞 F)
          ((fun c : P.Φ s → R.chartField ↦ IntermediateField.inclusion (R.chartField_le_modelK.trans hKF) ∘ c) ''
            (New.Arakelov.lieLattice R.chartStage.principal.group w : Set (P.Φ s → R.chartField))) ↔
        y ∈ (algebraMap (𝓞 F) F).range)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    R.model.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  let K₀ := R.chartField
  let A := R.chartStage.principal.group
  let le₀ : K₀ ≤ F := R.chartField_le_modelK.trans hKF
  let incl₀ : K₀ →+* F := (IntermediateField.inclusion le₀).toRingHom
  obtain ⟨m_orig, hz_orig, hlie_orig⟩ :=
    exists_isLieChart_and_mem_lieLattice_of_globalEtaleChart (O := O) (A := A)
      R.originCoords R.originCoords_isEtale R.origin_landsIn
  -- Step 3: Relate `w` and `R.originCoords` via `chartChangeEquiv` (`G : Matrix (P.Φ s) (P.Φ s) K₀`).
  let φ_ch : (P.Φ s → K₀) ≃ₗ[K₀] (P.Φ s → K₀) :=
    New.Arakelov.chartChangeEquiv w hz_orig hw (New.Arakelov.genDualBase_eq K₀)
  let G : Matrix (P.Φ s) (P.Φ s) K₀ := LinearMap.toMatrix' (φ_ch : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀))
  let G_inv : Matrix (P.Φ s) (P.Φ s) K₀ := LinearMap.toMatrix' (φ_ch.symm : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀))
  have hGG_inv : G_inv * G = 1 := by
    change LinearMap.toMatrix' (φ_ch.symm : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) *
      LinearMap.toMatrix' (φ_ch : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) = 1
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (φ_ch.symm : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)).comp (φ_ch : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) =
        LinearMap.id := by ext v i; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hG_invG : G * G_inv = 1 := by
    change LinearMap.toMatrix' (φ_ch : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) *
      LinearMap.toMatrix' (φ_ch.symm : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) = 1
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (φ_ch : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)).comp (φ_ch.symm : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) =
        LinearMap.id := by ext v i; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  -- Step 4: Chain rule identifies `B = G.map incl₀ * B_orig` where `B_orig i τ = incl(coeff (single τ 1) (R.model.X i))`.
  let B_orig : Matrix (P.Φ s) (P.Φ s) F :=
    Matrix.of fun i τ ↦ IntermediateField.inclusion hKF (coeff (Finsupp.single τ 1) (R.model.X i))
  have hB_orig_deriv (i τ : P.Φ s) :
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ)
          ((markedExpMap (M := R.chartStage.principal.model R.chartStage.parallelogram)
            R.chartStage.uniformisation) v).left) 0 (Pi.single (τ, ()) (R.model.s_upper τ)) =
      F.val (B_orig i τ) := by
    let e_m := markedExpMap (M := R.chartStage.principal.model R.chartStage.parallelogram)
      R.chartStage.uniformisation
    have hX_line := R.X_reads i (Pi.single τ 1)
    have hcoeff1 : coeff (Finsupp.single τ 1) ((R.model.X i).map R.model.K.val.toRingHom) =
        PowerSeries.coeff 1 (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ 1)
          ((R.model.X i).map R.model.K.val.toRingHom))) :=
      coeff_single_one_eq_alongLine τ _
    rw [hX_line, coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, coeff_map] at hcoeff1
    have hsmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)) =
        c • (Pi.single (τ, ()) (R.model.s_upper τ) : P.Φ s × Unit → ℂ) := by
      ext ⟨k, ⟨⟩⟩
      by_cases hkt : k = τ
      · subst hkt; simp [mul_comm]
      · simp [hkt]
    simp_rw [hsmul] at hcoeff1
    have h0V : LandsIn (e_m 0).left R.originOpen := by
      rw [map_zero]
      have h0_eq : (0 : Over.mk (New.Arakelov.complexBase K₀.val.toRingHom) ⟶ A).left =
          New.Arakelov.complexBase K₀.val.toRingHom ≫
            (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A).left := by
        have h := (comp_zero (M := A) (Over.homMk (New.Arakelov.complexBase K₀.val.toRingHom) :
          Over.mk (New.Arakelov.complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))))).symm
        exact congrArg CommaMorphism.left h
      change LandsIn (0 : Over.mk (New.Arakelov.complexBase K₀.val.toRingHom) ⟶ A).left R.originOpen
      rw [h0_eq]; exact R.origin_landsIn.comp _
    have hhol : HolomorphicAt (fun v : P.Φ s × Unit → ℂ ↦ (e_m v).left) 0 :=
      R.chartStage.chart.holomorphic 0
    have dv : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ) (e_m v).left) 0 :=
      (hhol (PointFn.isRegularOn_ofSection (R.originCoords i)) h0V).2.differentiableAt
    have hline : HasDerivAt (fun c : ℂ ↦ c • (Pi.single (τ, ()) (R.model.s_upper τ) : P.Φ s × Unit → ℂ))
        (Pi.single (τ, ()) (R.model.s_upper τ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (τ, ()) (R.model.s_upper τ) : P.Φ s × Unit → ℂ)
    have houter : HasFDerivAt (fun v ↦ PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ) (e_m v).left)
        (fderiv ℂ (fun v ↦ PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ) (e_m v).left) 0)
        ((0 : ℂ) • (Pi.single (τ, ()) (R.model.s_upper τ) : P.Φ s × Unit → ℂ)) := by
      simpa only [zero_smul] using dv.hasFDerivAt
    have hd_eq : deriv (fun c : ℂ ↦
        PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ)
          (e_m (c • (Pi.single (τ, ()) (R.model.s_upper τ) : P.Φ s × Unit → ℂ))).left -
        PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ) (e_m 0).left) 0 =
        fderiv ℂ (fun v ↦ PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ) (e_m v).left) 0
          (Pi.single (τ, ()) (R.model.s_upper τ)) := by
      have hd1 := (houter.comp_hasDerivAt (0 : ℂ) hline).sub_const
        (PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ) (e_m 0).left)
      exact hd1.deriv
    change _ = R.model.K.val.toRingHom (coeff (Finsupp.single τ 1) (R.model.X i))
    rw [hcoeff1]
    exact hd_eq.symm
  have hB_eq : B = G.map incl₀ * B_orig := by
    ext i τ
    change F.val (B i τ) = F.val ((G.map incl₀ * B_orig) i τ)
    have hchain := congrFun (New.Arakelov.fderiv_chart_eq_mulVec (O := O) hz_orig hw K₀.val.toRingHom
      (markedExpMap (M := R.chartStage.principal.model R.chartStage.parallelogram) R.chartStage.uniformisation)
      (R.chartStage.chart.holomorphic 0) (Pi.single (τ, ()) (R.model.s_upper τ))) i
    have hchain' := (hB i τ).symm.trans hchain
    rw [hchain']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change K₀.val (G i j) * fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
          ((markedExpMap (M := R.chartStage.principal.model R.chartStage.parallelogram)
            R.chartStage.uniformisation) v).left) 0 (Pi.single (τ, ()) (R.model.s_upper τ)) =
      F.val (incl₀ (G i j)) * F.val (B_orig j τ)
    rw [hB_orig_deriv j τ]; rfl
  -- Step 5: Translate `h_eig` on `lieLattice A w` into `h_eig` on `B_orig` (via `G⁻¹`), then apply `of_jointStageRealization_of_integralEigenlines`!
  have h_eig_orig (τ : P.Φ s) (y : F) :
      (∀ i : P.Φ s, y * B_orig i τ ∈ (algebraMap (𝓞 F) F).range) ↔
        y ∈ (algebraMap (𝓞 F) F).range := by
    rw [← h_eig τ y]
    have hBw : B.mulVec (Pi.single τ y) = (G.map incl₀).mulVec (B_orig.mulVec (Pi.single τ y)) := by
      rw [hB_eq, Matrix.mulVec_mulVec]
    rw [hBw]
    have hlat_w : New.Arakelov.lieLattice A w =
        (New.Arakelov.lieLattice A R.originCoords).map (φ_ch.toLinearMap.restrictScalars (𝓞 K₀)) :=
      (New.Arakelov.map_chartChangeEquiv_lieLattice w hz_orig hw).symm
    let span_w := Submodule.span (𝓞 F)
      ((fun c : P.Φ s → K₀ ↦ incl₀ ∘ c) '' (New.Arakelov.lieLattice A w : Set (P.Φ s → K₀)))
    have hspan_iff (v : P.Φ s → F) :
        (G.map incl₀).mulVec v ∈ span_w ↔ ∀ i : P.Φ s, v i ∈ (algebraMap (𝓞 F) F).range := by
      constructor
      · intro hv
        let intSub : Submodule (𝓞 F) (P.Φ s → F) :=
          { carrier := {u | ∀ i, u i ∈ (algebraMap (𝓞 F) F).range}
            add_mem' := fun {u₁ u₂} h₁ h₂ i ↦ by
              obtain ⟨a₁, ha₁⟩ := h₁ i; obtain ⟨a₂, ha₂⟩ := h₂ i
              exact ⟨a₁ + a₂, by simp [ha₁, ha₂]⟩
            zero_mem' := fun i ↦ ⟨0, by simp⟩
            smul_mem' := fun r {u} hu i ↦ by
              obtain ⟨a, ha⟩ := hu i
              exact ⟨r * a, by simp [Algebra.smul_def, ha]⟩ }
        have hsub : span_w ≤
            intSub.comap ((Matrix.toLin' (G_inv.map incl₀)).restrictScalars (𝓞 F)) := by
          rw [Submodule.span_le]
          rintro _ ⟨c_w, hc_w, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap]
          rw [SetLike.mem_coe, hlat_w] at hc_w
          obtain ⟨c_0, hc_0, rfl⟩ := hc_w
          have hc_0_int := (hlie_orig c_0).mp hc_0
          intro i
          change ((G_inv.map incl₀).mulVec (incl₀ ∘ φ_ch c_0)) i ∈ (algebraMap (𝓞 F) F).range
          have hmul_eq : (G_inv.map incl₀).mulVec (incl₀ ∘ φ_ch c_0) = incl₀ ∘ c_0 := by
            have h1 : φ_ch c_0 = G.mulVec c_0 :=
              (LinearMap.toMatrix'_mulVec (φ_ch : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) c_0).symm
            rw [h1]
            have h2 : incl₀ ∘ (G.mulVec c_0) = (G.map incl₀).mulVec (incl₀ ∘ c_0) := by
              funext k; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
            rw [h2, Matrix.mulVec_mulVec, ← Matrix.map_mul, hGG_inv, Matrix.map_one incl₀ (map_zero _) (map_one _),
              Matrix.one_mulVec]
          rw [hmul_eq]
          obtain ⟨a, ha⟩ := hc_0_int i
          refine ⟨ringOfIntegersIncl le₀ a, ?_⟩
          exact congrArg incl₀ ha
        have hv' := hsub hv
        have hcancel : (G_inv.map incl₀).mulVec ((G.map incl₀).mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hGG_inv, Matrix.map_one incl₀ (map_zero _) (map_one _),
            Matrix.one_mulVec]
        change ∀ i, ((G_inv.map incl₀).mulVec ((G.map incl₀).mulVec v)) i ∈ (algebraMap (𝓞 F) F).range at hv'
        rwa [hcancel] at hv'
      · intro hv
        choose a ha using hv
        have hv_eq : (G.map incl₀).mulVec v = ∑ j : P.Φ s, a j • (incl₀ ∘ (G.mulVec (Pi.single j 1))) := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Algebra.smul_def,
            Function.comp_apply, Matrix.map_apply, map_sum, map_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp), Pi.single_eq_same,
            map_one, mul_one, ha j, mul_comm]
        rw [hv_eq]
        refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (a j) (Submodule.subset_span ?_)
        refine ⟨G.mulVec (Pi.single j 1), ?_, rfl⟩
        rw [SetLike.mem_coe, hlat_w]
        refine ⟨Pi.single j 1, (hlie_orig _).mpr fun k ↦ ?_, ?_⟩
        · by_cases hkj : k = j
          · subst hkj; exact ⟨1, by simp⟩
          · exact ⟨0, by simp [hkj]⟩
        · exact (LinearMap.toMatrix'_mulVec (φ_ch : (P.Φ s → K₀) →ₗ[K₀] (P.Φ s → K₀)) (Pi.single j 1)).symm
    have hcol (i : P.Φ s) : (B_orig.mulVec (Pi.single τ y)) i = y * B_orig i τ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single τ (fun k _ hk ↦ by simp [hk]) (by simp),
        Pi.single_eq_same, mul_comm]
    exact (forall_congr' fun i ↦ by rw [← hcol i]).trans (hspan_iff (B_orig.mulVec (Pi.single τ y))).symm
  exact HasCMCartierBounds.of_jointStageRealization_of_integralEigenlines R F hKF h_eig_orig hp_q1 hp_d

/-- At each finite place `p` (including ramified primes such as `p = P.d`), one affine étale origin
chart and one Taylor point on `R.modelStage` read the normalized signed frame and all model
coordinates, and the integral `𝓞 (P.E s)`-CM action is represented by power series over
`valRingCp p`. -/
theorem exists_modelStage_signedChart_of_jointStageRealization
    (R : ERH.JointStageRealization P s) :
    let S := R.modelStage
    let par := S.parallelogram
    let powers := R.modelStage_powers
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x)
      (_ : ∀ j, chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x j =
        (R.model.X j).map (ιₚ.comp R.model.K.val.toRingHom))
      (_ : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
        ∃ g : MvPowerSeries (P.Φ s) (valRingCp p),
          rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s)))
            (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x τ) =
              (seriesToCp g).subst (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x))
      (i₀ : (S.principal.model par).chart)
      (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀))
      (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀))
      (W_X : P.Φ s → A.left.Opens)
      (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
      (gX : P.Φ s → PointFn A.left)
      (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
      ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x := by
  intro S par powers A U C_sc
  let SF := R.chartStage
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStageOver P s R.chartField R.le_chartField).principal.group := SF.action
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStageOver P s R.model.K R.le_modelK).principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  obtain ⟨π_FM, indices, cart_FM, opens_FM, hmark_FM, frame⟩ :=
    ERH.chartFrame_of_signedStagePullback P s (ERH.canonicalCMStageOver P s R.chartField R.le_chartField)
      (ERH.canonicalCMStageOver P s R.model.K R.le_modelK)
      (ERH.canonicalCMStageOver_signedPullback_between P s R.le_chartField R.chartField_le_modelK)
      ((ERH.canonicalCMStageOver_sectionFunction_eq P s R.chartField R.le_chartField).symm.trans
        (ERH.canonicalCMStageOver_sectionFunction_eq P s R.model.K R.le_modelK))
  change ∀ z, S.chart.point z ≫ π_FM.left = SF.chart.point z at hmark_FM
  -- Pull `(R.originOpen, R.originCoords)` along `π_FM` to `S.principal.group`.
  have hπ_FM_aff : IsAffineHom π_FM.left :=
    MorphismProperty.of_isPullback cart_FM.isPullback.flip inferInstance
  let V_M : S.principal.group.left.Opens := π_FM.left ⁻¹ᵁ R.originOpen
  have hV_M : IsAffineOpen V_M := R.originOpen_isAffine.preimage π_FM.left
  let z_M : P.Φ s → Γ(S.principal.group.left, V_M) := fun j ↦ π_FM.left.app R.originOpen (R.originCoords j)
  have hz_M : IsEtaleChart S.principal.group.hom V_M z_M :=
    New.IsEtaleChart.baseChange cart_FM R.originCoords_isEtale
  have hzero_FM : (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ S.principal.group).left ≫ π_FM.left =
      specMap (ringOfIntegersIncl R.chartField_le_modelK) ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ SF.principal.group).left := by
    have h1 : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ S.principal.group).left ≫ π_FM.left =
        (0 : Over.mk (specMap (ringOfIntegersIncl R.chartField_le_modelK)) ⟶ SF.principal.group).left :=
      congrArg CommaMorphism.left (cart_FM.push_zero (u := 𝟙 _) (Category.id_comp _))
    have h2 := (comp_zero (M := SF.principal.group)
      (Over.homMk (specMap (ringOfIntegersIncl R.chartField_le_modelK)) :
        Over.mk (specMap (ringOfIntegersIncl R.chartField_le_modelK)) ⟶
          Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))))).symm
    exact h1.trans (congrArg CommaMorphism.left h2)
  have h0_VM : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ S.principal.group).left V_M :=
    landsIn_preimage.mpr (hzero_FM ▸ R.origin_landsIn.comp _)
  -- Pull `(V_M, z_M)` from `S.principal.group` to `A = S.principal.group_{𝒪_p}` via `exists_pullback_globalEtaleChart_data`.
  let β := New.Parameters.embValRingToValRingCp (p := p)
  let π_int : A.left ⟶ S.principal.group.left :=
    Limits.pullback.fst S.principal.group.hom (integralBase R.model.K.val.toRingHom p)
  let V : A.left.Opens := π_int ⁻¹ᵁ V_M
  let z : P.Φ s → Γ(A.left, V) := fun j ↦ π_int.app V_M (z_M j)
  have hX_M (j : P.Φ s) (v : P.Φ s → ℂ) :
      alongLine v ((R.model.X j).map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z_M j) (CommRingCat.of ℂ) (S.chart.point (fun y ↦ c * (R.model.s_upper y.1 * v y.1))) -
          PointFn.ofSection (z_M j) (CommRingCat.of ℂ) (S.chart.point 0)) := by
    have h1 := R.X_reads j v
    have hmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        (fun y : P.Φ s × Unit ↦ c * (R.model.s_upper y.1 * v y.1)) :=
      funext fun y ↦ mul_left_comm _ _ _
    simp_rw [hmul] at h1
    refine h1.trans (taylorAtZero_eq_of_germ ?_)
    have h0_VM_C : LandsIn (S.chart.point 0) V_M := by
      have h0_eq : S.chart.point 0 =
          New.Arakelov.complexBase R.model.K.val.toRingHom ≫
            (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ S.principal.group).left := by
        have h := (comp_zero (M := S.principal.group)
          (Over.homMk (New.Arakelov.complexBase R.model.K.val.toRingHom) :
            Over.mk (New.Arakelov.complexBase R.model.K.val.toRingHom) ⟶
              Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))))).symm
        change ((markedExpMap (M := S.principal.model S.parallelogram) S.uniformisation) 0).left = _
        rw [map_zero]
        exact congrArg CommaMorphism.left h
      rw [h0_eq]; exact h0_VM.comp _
    have hopen := (S.chart.holomorphic 0 (PointFn.isRegularOn_ofSection (z_M j)) h0_VM_C).1
    have hcont : Continuous (fun c : ℂ ↦ (fun y : P.Φ s × Unit ↦ c * (R.model.s_upper y.1 * v y.1))) :=
      continuous_pi fun y ↦ continuous_id.mul continuous_const
    have ht : Filter.Tendsto (fun c : ℂ ↦ (fun y : P.Φ s × Unit ↦ c * (R.model.s_upper y.1 * v y.1)))
        (𝓝 0) (𝓝 0) := by
      have h0 : (fun y : P.Φ s × Unit ↦ (0 : ℂ) * (R.model.s_upper y.1 * v y.1)) = 0 := by ext; simp
      exact h0 ▸ hcont.tendsto 0
    have hzM_eval (w : P.Φ s × Unit → ℂ) (hw : LandsIn (S.chart.point w) V_M) :
        PointFn.ofSection (z_M j) (CommRingCat.of ℂ) (S.chart.point w) =
          PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ) (SF.chart.point w) := by
      dsimp only [z_M]
      rw [Scheme.Hom.app_eq_appLE]
      exact (PointFn.ofSection_appLE π_FM.left le_rfl (R.originCoords j)
        (hw : LandsIn (S.chart.point w) (π_FM.left ⁻¹ᵁ R.originOpen))).trans
        (congrArg (PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)) (hmark_FM w))
    filter_upwards [ht.eventually hopen] with c hc
    rw [hzM_eval _ hc, hzM_eval 0 h0_VM_C]; rfl
  obtain ⟨hV, hz, hzero, x, hx, gX, hgX_reg, hgX_eq, hchart_eq⟩ :=
    exists_pullback_globalEtaleChart_data (p := p) R.model S V_M hV_M z_M hz_M h0_VM hX_M
  -- Use the integral chart matched by this same projection.
  let i₀ : S.principal.chart := indices.symm R.originChartIdx
  have h0_i₀_SF : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ SF.principal.group).left
      (SF.principal.line.opens R.originChartIdx) := R.origin_landsIn.mono R.originOpen_le_line
  have h0_i₀_SM : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ S.principal.group).left
      (S.principal.line.opens i₀) := by
    have op : S.principal.line.opens i₀ = π_FM.left ⁻¹ᵁ SF.principal.line.opens R.originChartIdx :=
      (opens_FM i₀).trans (congrArg (fun i ↦ π_FM.left ⁻¹ᵁ SF.principal.line.opens i)
        (indices.apply_symm_apply R.originChartIdx))
    rw [op]
    exact landsIn_preimage.mpr (hzero_FM ▸ h0_i₀_SF.comp _)
  have hi₀_int : LandsIn (integralZero (A := A) β ≫
      ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app S.principal.group).left)
      ((S.principal.model par).line.opens i₀) := by
    let _ : ModuleObj ℤ S.principal.group := New.instModuleObjInt
    have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase R.model.K.val.toRingHom p) (A := S.principal.group)
    have hzero_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ π_int =
        integralBase R.model.K.val.toRingHom p ≫
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ S.principal.group).left := by
      have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ S.principal.group)
      rw [map_zero] at h; exact h
    change LandsIn ((specMap β ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ π_int) (S.principal.line.opens i₀)
    rw [Category.assoc, hzero_pi, ← Category.assoc]
    exact h0_i₀_SM.comp _
  have h0_SF_ℂ : LandsIn (SF.chart.point 0) (SF.principal.line.opens R.originChartIdx) := by
    have h0_eq : SF.chart.point 0 =
        New.Arakelov.complexBase R.chartField.val.toRingHom ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ SF.principal.group).left := by
      have h := (comp_zero (M := SF.principal.group)
        (Over.homMk (New.Arakelov.complexBase R.chartField.val.toRingHom) :
          Over.mk (New.Arakelov.complexBase R.chartField.val.toRingHom) ⟶
            Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))))).symm
      change ((markedExpMap (M := SF.principal.model SF.parallelogram) SF.uniformisation) 0).left = _
      rw [map_zero]
      exact congrArg CommaMorphism.left h
    rw [h0_eq]; exact h0_i₀_SF.comp _
  have hU : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
        C_sc.basis 0 i₀) := by
    intro v
    have h1 := R.U_reads v
    have hmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        (fun j : P.Φ s × Unit ↦ c * (R.model.s_upper j.1 * v j.1)) :=
      funext fun y ↦ mul_left_comm _ _ _
    simp_rw [hmul] at h1
    have matched : indices i₀ = R.originChartIdx := indices.apply_symm_apply _
    have ht := ((frame i₀ (matched.symm ▸ h0_SF_ℂ)).2 R.model.s_upper v).symm
    rw [matched] at ht
    exact h1.trans ht
  exact ⟨V, z, hV, hz, hzero, x, hx, hchart_eq,
    chartParam_cm_endomorphism S R.model.s_upper hV hz hzero hx,
    i₀, hi₀_int, hU, fun _ ↦ V, fun _ ↦ hzero.comp _, gX, hgX_reg, hgX_eq⟩

/-- **Direct `ERH.JointStageRealization` → `DivisibilityAssembly.HasGoodPrimeMarkedStageData` on
`R.modelStage` (`ERH.canonicalCMStageOver P s R.model.K R.le_modelK`)!**
Consumes `carbon-27`'s `ERH.canonicalCMStageOver_chartFrame` & `canonicalCMStageOver_chartFrame_between_zero`
to transport `(R.originChartIdx, R.originOpen, R.originCoords, R.U_reads, R.X_reads)` from
`R.chartStage` (over `R.chartField`) to `R.modelStage` (over `R.model.K`), constructing the exact
`HasGoodPrimeMarkedStageData` existential witness `(V, z, hV, hz, hzero, x, hx, hdet, i₀, hi₀_int,
hU, W_X, hW_X, gX, hgX_reg, hgX_eq)` on `R.modelStage` from ONLY `htan` + 1D `hprim`
(ZERO `R.modelStage.HasIntegralMarkedTangents`, ZERO `hdet`, ZERO `hcomp`, ZERO `V/z/x`)! -/
theorem exists_modelStage_goodPrimeData_of_jointStageRealization
    (R : ERH.JointStageRealization P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (htan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ' 1) (R.model.X τ)))‖ ≤ 1)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) :
    let S := R.modelStage
    let par := S.parallelogram
    let powers := R.modelStage_powers
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x)
      (_ : ‖(Matrix.of fun i j : P.Φ s ↦
        coeff (Finsupp.single j 1)
          (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
      (i₀ : (S.principal.model par).chart)
      (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀))
      (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀))
      (W_X : P.Φ s → A.left.Opens)
      (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
      (gX : P.Φ s → PointFn A.left)
      (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
      ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x := by
  intro S par powers A U C_sc
  have hp3 : 3 ≤ p := ERH.three_le_of_not_dvd_q₁ P hp_q1
  have hu : ∀ w : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1 :=
    ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  let β := New.Parameters.embValRingToValRingCp (p := p)
  obtain ⟨V, z, hV, hz, hzero, x, hx, hchart_eq, hend₀, i₀, hi₀_int, hU,
    W_X, hW_X, gX, hgX_reg, hgX_eq⟩ := exists_modelStage_signedChart_of_jointStageRealization (p := p) R
  have hT₀_zero (j : P.Φ s) : constantCoeff (chartParam z β x j) = 0 := by
    rw [hchart_eq j, constantCoeff_map, R.model.hX₀, map_zero]
  have htan' (i j : P.Φ s) : ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1 := by
    rw [hchart_eq i, coeff_map]; exact htan i j
  have hprim' (τ : P.Φ s) : ∃ i : P.Φ s, ‖coeff (Finsupp.single τ 1) (chartParam z β x i)‖ = 1 := by
    obtain ⟨i, hi⟩ := hprim τ; exact ⟨i, by rw [hchart_eq i, coeff_map]; exact hi⟩
  have hdet : ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (chartParam z β x i)).det‖ = 1 :=
    norm_det_eq_one_of_primitive_eigenvectors hp3 hu (chartParam z β x) hT₀_zero hend₀ htan' hprim'
  exact ⟨V, z, hV, hz, hzero, x, hx, hdet, i₀, hi₀_int, hU, W_X, hW_X, gX, hgX_reg, hgX_eq⟩

/-- **Prime-free `h_eig` → `DivisibilityAssembly.HasGoodPrimeMarkedStageData` on `R.modelStage`!**
From `R : ERH.JointStageRealization P s` and ONLY prime-free algebraic eigenline primitivity
`h_eig` over ANY extension `F ≥ R.model.K`, constructs the exact `HasGoodPrimeMarkedStageData`
witness on `R.modelStage = ERH.canonicalCMStageOver P s R.model.K R.le_modelK` at every good
unramified odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`)! -/
theorem exists_modelStage_goodPrimeData_of_jointStageRealization_of_integralEigenlines
    (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      (∀ i : P.Φ s,
        y * IntermediateField.inclusion hKF (coeff (Finsupp.single τ 1) (R.model.X i)) ∈
          (algebraMap (𝓞 F) F).range) ↔
        y ∈ (algebraMap (𝓞 F) F).range)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    let S := R.modelStage
    let par := S.parallelogram
    let powers := R.modelStage_powers
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x)
      (_ : ‖(Matrix.of fun i j : P.Φ s ↦
        coeff (Finsupp.single j 1)
          (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
      (i₀ : (S.principal.model par).chart)
      (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀))
      (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀))
      (W_X : P.Φ s → A.left.Opens)
      (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
      (gX : P.Φ s → PointFn A.left)
      (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
      ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x := by
  obtain ⟨htan, hprim⟩ := padicColumns_of_integralEigenlines (p := p) R F hKF h_eig
  exact exists_modelStage_goodPrimeData_of_jointStageRealization R hp_q1 hp_d htan hprim

/-! ## §9. Direct Unconditional `C-DIV-GOOD` Discharge on `carbon-17`'s `CanonicalStageChart`

Combines our `[HasProjEmbedding]`-free `C-DIV-GOOD` engine (`HasCMCartierBounds.of_jointStageRealization`,
`exists_modelStage_goodPrimeData_of_jointStageRealization`) with `carbon-17`'s landed
`CanonicalStageChart.exists_jointStageChartData_of_affineOpen` (`CanonicalStageChart.lean:4199`,
which ALREADY proves all-prime tangent integrality `htan` AND unramified unit Jacobian `‖det‖ = 1`
for every `¬ (p : ℤ) ∣ NumberField.discr (P.E s)`!): since every good prime `p` (`¬ p ∣ P.q₁ s`,
`p ≠ P.d`) is unramified in `P.E s` (`not_dvd_discr_E_of_not_dvd_q₁_ne_d`), ALL good-prime
`C/END-12..15` clauses (`HasCMCartierBounds` AND `HasGoodPrimeMarkedStageData` on `R.modelStage`)
discharge **100% automatically** on `CanonicalStageChart`'s realization with **ZERO `M-TANGENT`**,
**ZERO `hprim`**, **ZERO `h_eig`**, **ZERO `htan`**, **ZERO `hdet`**, **ZERO `[HasProjEmbedding]`**,
and **ZERO `HasIntegralMarkedTangents`**! -/

/-- Every good prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`) does not divide `NumberField.discr (P.E s)`. -/
theorem not_dvd_discr_E_of_not_dvd_q₁_ne_d
    (P : Parameters k) {s p : ℕ} [hp : Fact p.Prime] (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    ¬ ((p : ℕ) : ℤ) ∣ NumberField.discr (P.E s) := by
  have hpr := Nat.prime_iff_prime_int.mp hp.out
  refine (not_dvd_discr_iff_forall_mem (P.E s) (𝓞 (P.E s)) hpr).mpr ?_
  intro Q hQ hpQ
  have hpQ' : (p : 𝓞 (P.E s)) ∈ Q := by simpa using hpQ
  let w : FinPlace (P.E s) := ⟨Q, hQ, fun he ↦ by
    rw [he, Ideal.mem_bot] at hpQ'
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp hpQ')⟩
  apply Ideal.ramificationIdx_eq_one_iff.mp
  exact ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d w hpQ'

omit [PadicPlace p] in
/-- **Ultrametric column primitivity from unit determinant:** if an integral matrix `M` over `ℂ_[p]`
(`∀ i j, ‖M i j‖ ≤ 1`) has unit determinant `‖M.det‖ = 1`, then every column has a unit entry
`∃ i, ‖M i j‖ = 1`. -/
theorem exists_norm_eq_one_col_of_norm_det_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ_[p]) (hle : ∀ i j : ι, ‖M i j‖ ≤ 1) (hdet : ‖M.det‖ = 1) (j : ι) :
    ∃ i : ι, ‖M i j‖ = 1 := by
  by_contra hno
  push Not at hno
  have hlt (i : ι) : ‖M i j‖ < 1 := lt_of_le_of_ne (hle i j) (hno i)
  have hterm (σ : Equiv.Perm ι) : ‖(Equiv.Perm.sign σ : ℤ) • ∏ k : ι, M (σ k) k‖ < 1 := by
    rw [zsmul_eq_mul, norm_mul,
      show ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ = 1 from by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1],
      one_mul, norm_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖M (σ k) k‖) (Finset.mem_univ j)]
    have hprod_le : ∏ k ∈ Finset.univ.erase j, ‖M (σ k) k‖ ≤ 1 := by
      have hgen : ∀ S_fin : Finset ι, ∏ k ∈ S_fin, ‖M (σ k) k‖ ≤ 1 := fun S_fin ↦ by
        induction S_fin using Finset.induction_on with
        | empty => simp
        | @insert k S_fin hk ih =>
          rw [Finset.prod_insert hk]
          exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hle (σ k) k)).trans ih
      exact hgen _
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hprod_le) (hlt (σ j))
  have hsum_lt : ∀ S_fin : Finset (Equiv.Perm ι),
      ‖∑ σ ∈ S_fin, (Equiv.Perm.sign σ : ℤ) • ∏ k : ι, M (σ k) k‖ < 1 := by
    intro S_fin
    induction S_fin using Finset.induction_on with
    | empty => simp
    | @insert σ S_fin hσ ih =>
      rw [Finset.sum_insert hσ]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hterm σ) ih)
  have hlt1 : ‖M.det‖ < 1 := by
    rw [Matrix.det_apply]
    exact hsum_lt Finset.univ
  linarith

/-- **Unit-determinant `C-DIV-GOOD` on `ERH.JointStageRealization P s`:**
discharges ALL FOUR CLAUSES `C/END-12..15` of `R.model.HasCMCartierBounds` from `htan` + `hdet = 1`
(ZERO `[HasProjEmbedding]`). -/
theorem HasCMCartierBounds.of_jointStageRealization_of_norm_det_eq_one
    (R : ERH.JointStageRealization P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (htan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ' 1) (R.model.X τ)))‖ ≤ 1)
    (hdet : ‖ιₚ (R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
      coeff (Finsupp.single τ' 1) (R.model.X τ)).det)‖ = 1) :
    R.model.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  let M : Matrix (P.Φ s) (P.Φ s) ℂ_[p] := Matrix.of fun i j ↦
    ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))
  have hM_det : ‖M.det‖ = 1 := by
    have hmap : M.det = ιₚ (R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
        coeff (Finsupp.single τ' 1) (R.model.X τ)).det) :=
      (RingHom.map_det (ιₚ.comp R.model.K.val.toRingHom)
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (R.model.X τ))).symm
    rw [hmap]; exact hdet
  have hprim (τ : P.Φ s) : ∃ i : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1 :=
    exists_norm_eq_one_col_of_norm_det_eq_one M htan hM_det τ
  exact HasCMCartierBounds.of_jointStageRealization R hp_q1 hp_d htan hprim

/-- **Unit-determinant `HasGoodPrimeMarkedStageData` on Wave-32/33 `R.modelStage`:**
directly supplies the exact `DivisibilityAssembly.HasGoodPrimeMarkedStageData` witness on
`R.modelStage` from `htan` + `hdet = 1` (ZERO `[HasProjEmbedding]`, ZERO `HasIntegralMarkedTangents`). -/
theorem exists_modelStage_goodPrimeData_of_jointStageRealization_of_norm_det_eq_one
    (R : ERH.JointStageRealization P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (htan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ' 1) (R.model.X τ)))‖ ≤ 1)
    (hdet : ‖ιₚ (R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
      coeff (Finsupp.single τ' 1) (R.model.X τ)).det)‖ = 1) :
    let S := R.modelStage
    let par := S.parallelogram
    let powers := R.modelStage_powers
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x)
      (_ : ‖(Matrix.of fun i j : P.Φ s ↦
        coeff (Finsupp.single j 1)
          (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
      (i₀ : (S.principal.model par).chart)
      (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀))
      (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀))
      (W_X : P.Φ s → A.left.Opens)
      (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
      (gX : P.Φ s → PointFn A.left)
      (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
      ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x := by
  let M : Matrix (P.Φ s) (P.Φ s) ℂ_[p] := Matrix.of fun i j ↦
    ιₚ (R.model.K.val (coeff (Finsupp.single j 1) (R.model.X i)))
  have hM_det : ‖M.det‖ = 1 := by
    have hmap : M.det = ιₚ (R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
        coeff (Finsupp.single τ' 1) (R.model.X τ)).det) :=
      (RingHom.map_det (ιₚ.comp R.model.K.val.toRingHom)
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (R.model.X τ))).symm
    rw [hmap]; exact hdet
  have hprim (τ : P.Φ s) : ∃ i : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1 :=
    exists_norm_eq_one_col_of_norm_det_eq_one M htan hM_det τ
  exact exists_modelStage_goodPrimeData_of_jointStageRealization R hp_q1 hp_d htan hprim

/-- **End-to-end `M-CHART` (`CanonicalStageChart`) + `C-DIV-GOOD` integration theorem:**
from ONLY ONE bare affine open `(W₀, hW₀, h0_W₀)` containing `0 : Spec (𝓞 K) ⟶ G.principal.group`
and `L : ERH.JointStageSplitLevelData P s C` (`M-SPLIT-LEVEL`), constructs
`R : ERH.JointStageRealization P s` TOGETHER WITH **100% UNCONDITIONAL** good-prime
`R.model.HasCMCartierBounds` (`C/END-12..15`) AND the exact `DivisibilityAssembly.HasGoodPrimeMarkedStageData`
witness on `R.modelStage` for EVERY good unramified odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`) of
EVERY residue degree `f_w ≥ 1` (**ZERO `M-TANGENT`, ZERO `hprim`, ZERO `h_eig`, ZERO `htan`,
ZERO `hdet`, ZERO `[HasProjEmbedding]`, ZERO `HasIntegralMarkedTangents`**)! -/
theorem exists_jointStageRealization_with_goodPrimeData_of_affineOpen
    (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            (ERH.JointStageSplitLevelData P s C →
              ∃ R : ERH.JointStageRealization P s,
                R.chartField = K ∧
                R.model.a = C.principalScalar ∧
                R.model.s_upper = s_upper ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d),
                  R.model.HasCMCartierBounds
                    (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)) ∧
                (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (_ : ¬p ∣ P.q₁ s) (_ : p ≠ P.d),
                  let S := R.modelStage
                  let par := S.parallelogram
                  let powers := R.modelStage_powers
                  let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj S.principal.group
                  let U := principalCartierUniformisation S.principal S.uniformisation p
                  let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
                    (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                    (powers.signedDivisor S.lattice par)
                  ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
                    (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
                    (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
                    (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
                    (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x)
                    (_ : ‖(Matrix.of fun i j : P.Φ s ↦
                      coeff (Finsupp.single j 1)
                        (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
                    (i₀ : (S.principal.model par).chart)
                    (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
                        ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app S.principal.group).left)
                      ((S.principal.model par).line.opens i₀))
                    (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
                      taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
                        C_sc.basis 0 i₀))
                    (W_X : P.Φ s → A.left.Opens)
                    (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
                    (gX : P.Φ s → PointFn A.left)
                    (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
                    ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hbuild⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_jointStageChartData_of_affineOpen P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K W₀ hW₀ h0_W₀ ↦ ?_⟩
  obtain ⟨C, hCK, hCs, T, htan_C, hdet_C⟩ := hbuild K hK₀K W₀ hW₀ h0_W₀
  refine ⟨C, hCK, hCs, fun L ↦ ?_⟩
  obtain ⟨R, selected⟩ := ERH.JointStageRealization.exists_ofFactory C T L
  obtain ⟨hRa, hRs, _, hRX⟩ := selected.readings
  have hX_coeff (τ τ' : P.Φ s) :
      R.model.K.val (coeff (Finsupp.single τ' 1) (R.model.X τ)) =
        C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)) := by
    have h := congrArg (coeff (Finsupp.single τ' 1)) (hRX τ)
    exact (coeff_map _ _ _).symm.trans (h.trans (coeff_map _ _ _))
  have hdet_R (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
      ‖ιₚ (R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
        coeff (Finsupp.single τ' 1) (R.model.X τ)).det)‖ = 1 := by
    have hmat : (Matrix.of fun τ τ' : P.Φ s ↦
        coeff (Finsupp.single τ' 1) (R.model.X τ)).map R.model.K.val.toRingHom =
        (Matrix.of fun τ τ' : P.Φ s ↦
          coeff (Finsupp.single τ' 1) (C.X₀ τ)).map C.chartField.val.toRingHom := by
      ext τ τ'; exact hX_coeff τ τ'
    have hdet_eq : R.model.K.val (Matrix.of fun τ τ' : P.Φ s ↦
        coeff (Finsupp.single τ' 1) (R.model.X τ)).det =
        C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
          coeff (Finsupp.single τ' 1) (C.X₀ τ)).det := by
      change R.model.K.val.toRingHom _ = C.chartField.val.toRingHom _
      rw [RingHom.map_det, RingHom.map_det]
      exact congrArg Matrix.det hmat
    rw [hdet_eq]
    exact hdet_C p (not_dvd_discr_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
  have htan_R (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ τ' : P.Φ s) :
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ' 1) (R.model.X τ)))‖ ≤ 1 := by
    rw [hX_coeff]; exact htan_C p τ τ'
  exact ⟨R, selected.chartField_eq.trans hCK, hRa, hRs.trans hCs,
    fun p _ _ hp_q1 hp_d ↦
      HasCMCartierBounds.of_jointStageRealization_of_norm_det_eq_one R hp_q1 hp_d
        (htan_R p) (hdet_R p hp_q1 hp_d),
    fun p _ _ hp_q1 hp_d ↦
      exists_modelStage_goodPrimeData_of_jointStageRealization_of_norm_det_eq_one R hp_q1 hp_d
        (htan_R p) (hdet_R p hp_q1 hp_d)⟩

/-! ## §10. Unconditional All-Prime `M-TANGENT` (`IsPrimitiveMarkedTangentAt`) and `D2` (`HasIntegralMarkedTangents`) via `IsChartCover`

Proves that ANY diagonal CM eigen-Lie-chart `(V_e, z_e, t_e, c_eig)` matching `t τ = K.val (c_eig τ) * t_e τ`
with exact `𝓞 K`-eigenlines `Pi.single τ x ∈ lieLattice S.principal.group z_e ↔ ∃ a : 𝓞 K, x = a * c_eig τ`
**unconditionally** implies (with **ZERO `W₀`**, **ZERO `JointStageSplitLevelData`**, **ZERO `JointStageRealization`**,
**ZERO `[HasProjEmbedding]`**):
1. global integral marked tangents (`D2`) on `S` at `t`, AND
2. chart-free `M-TANGENT` (`IsPrimitiveMarkedTangentAt S t p`) at **EVERY prime `p`** (including `p = 2` and
   ALL ramified primes!) via a finite `Spec (𝓞 K)` chart cover (`New.Arakelov.exists_isChartCover`) and
   Dedekind-domain fractional-ideal inversion (`𝔭⁻¹ ⊄ 1`)!

Combined with `isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over` and
`CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis`, this discharges:
- **100% unconditional all-prime `IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) s_upper p`**
  on the single fixed `TM`-independent `ERH.canonicalCMStage P s` itself,
- **100% unconditional `D2` (`HasIntegralMarkedTangents`)** on `ERH.canonicalCMStageOver P s K _` for all `K ≥ K₀`, AND
- **100% automatic `D2` + all-prime `M-TANGENT` + good-prime `C/END-12..15` `HasCMCartierBounds`**
  on **EVERY** `R : ERH.JointStageRealization P s` matching `(K₀, s_upper)` (no `W₀` or `L` required)! -/

/-- **Unconditional `D2` (integral marked tangents) + all-prime `M-TANGENT` (`IsPrimitiveMarkedTangentAt`)
from any diagonal CM eigen-Lie-chart:** using only a finite `Spec (𝓞 K)` chart cover
(`New.Arakelov.exists_isChartCover`) and Dedekind-domain fractional-ideal inversion (`𝔭⁻¹ ⊄ 1`),
proves BOTH global integral marked tangents on `S` at `t` AND `IsPrimitiveMarkedTangentAt S t p`
at **every** prime `p` (including `p = 2` and ramified primes!) — with ZERO global affine open `W₀`! -/
theorem exists_integral_and_primitiveMarkedTangentAt_of_eigenLieChart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    {V_e : S.principal.group.left.Opens}
    {z_e : P.Φ s → Γ(S.principal.group.left, V_e)}
    {m_e : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of K)}
    (hz_e : letI := S.action
      New.IsLieChart S.principal.group (New.Arakelov.genericBase K) V_e z_e m_e)
    {t_e : P.Φ s → ℂ} {c_eig : P.Φ s → K}
    (ht_e : ∀ τ : P.Φ s, t_e τ ≠ 0)
    (hc_eig : ∀ τ : P.Φ s, c_eig τ ≠ 0)
    (ht_eq : ∀ τ : P.Φ s, t τ = K.val (c_eig τ) * t_e τ)
    (hder_e : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0)
    (heig_e : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ New.Arakelov.lieLattice S.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ) :
    (∀ j : P.Φ s × Unit,
      let v := (Pi.single j (t j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ S.principal.group,
        New.Arakelov.IsIntegralTangent S.principal.group x ∧
        New.IsJet (fun a ↦ (S.chart.expMap a).left) 0 (LinearMap.applyₗ v)
          (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left)) ∧
    ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q], IsPrimitiveMarkedTangentAt S t q := by
  let D₀ := S.principal
  let _ : ModuleObj (𝓞 (P.E s)) D₀.group := S.action
  -- Part 1: Global integral marked tangents at `t` directly from `heig_e` + `exists_integral_tangent_of_jet_coords`,
  -- together with the universal Lie-chart directional-derivative formula `fderiv (z' i ∘ exp) 0 v = K.val (lieCoords z' x i)`.
  have hjet_all (τ : P.Φ s) :
      ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ S.principal.group,
        New.Arakelov.IsIntegralTangent S.principal.group x ∧
        New.Arakelov.lieCoords S.principal.group z_e x = Pi.single τ (c_eig τ) ∧
        New.IsJet (fun a ↦ (S.chart.expMap a).left) 0
          (LinearMap.applyₗ (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ))
          (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left) ∧
        ∀ {ι' : Type} [Fintype ι'] {V' : S.principal.group.left.Opens}
          {z' : ι' → Γ(S.principal.group.left, V')}
          {m' : 𝓞 (P.E s) → Matrix ι' ι' (CommRingCat.of K)},
          New.IsLieChart S.principal.group (New.Arakelov.genericBase K) V' z' m' →
          ∀ i : ι',
            fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
              PointFn.ofSection (z' i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0
              (Pi.single (τ, ()) (t τ)) =
              K.val (New.Arakelov.lieCoords S.principal.group z' x i) := by
    have hc_mem : (Pi.single τ (c_eig τ) : P.Φ s → K) ∈ New.Arakelov.lieLattice S.principal.group z_e :=
      (heig_e τ (c_eig τ)).2 ⟨1, by simp⟩
    have hw (i : P.Φ s) :
        fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
            PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0
          (Pi.single (τ, ()) (t τ)) = K.val.toRingHom ((Pi.single τ (c_eig τ) : P.Φ s → K) i) := by
      have hsm : (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ) =
          t τ • (Pi.single (τ, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) := by
        ext ⟨j, ⟨⟩⟩; by_cases hj : j = τ <;> simp [hj]
      rw [hsm, map_smul, smul_eq_mul, hder_e i τ, ht_eq τ]
      by_cases hi : i = τ
      · subst hi
        simp only [↓reduceIte, Pi.single_eq_same]
        change K.val (c_eig i) * t_e i * (t_e i)⁻¹ = K.val (c_eig i)
        rw [mul_assoc, mul_inv_cancel₀ (ht_e i), mul_one]
      · simp [hi]
    obtain ⟨x, hx_int, hjet⟩ := New.Arakelov.exists_integral_tangent_of_jet_coords hz_e
      K.val.toRingHom S.chart.expMap (S.chart.holomorphic 0) (Pi.single (τ, ()) (t τ))
      (Pi.single τ (c_eig τ)) hc_mem hw
    obtain ⟨tb, htb, j_tan, jet_tan, _, coords_tan⟩ :=
      New.Arakelov.exists_tangent_of_jet (A := S.principal.group) (O := 𝓞 (P.E s))
        K.val.toRingHom S.chart.expMap (S.chart.holomorphic 0) (Pi.single (τ, ()) (t τ))
    have hbase_tan : specMap (New.Arakelov.dualMap K.val.toRingHom) ≫ New.Arakelov.genDualBase K = tb := by
      rw [← htb, ← New.Arakelov.inlHom_comp_genericBase K, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp, New.Arakelov.dualMap_comp_inlHom, CommRingCat.ofHom_comp,
        Spec.map_comp, Category.assoc]
    let u_tan := New.Arakelov.dualRestrict K.val.toRingHom hbase_tan
      (New.Arakelov.genericTangent S.principal.group x)
    have hju : j_tan = u_tan := by
      apply Over.OverMorphism.ext
      have hjet' : New.IsJet (fun v ↦ (S.chart.expMap v).left) 0
          (LinearMap.applyₗ (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ)) u_tan.left := by
        have hcomp : specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left =
            u_tan.left := by
          rw [New.Arakelov.dualMap_comp]
          change Spec.map (CommRingCat.ofHom (New.Arakelov.dualIncl K) ≫
              CommRingCat.ofHom (New.Arakelov.dualMap K.val.toRingHom)) ≫ x.left = _
          rw [Spec.map_comp, Category.assoc]
          rfl
        rwa [← hcomp]
      exact jet_tan.unique hjet'
    have hderiv_chart : ∀ {ι' : Type} [Fintype ι'] {V' : S.principal.group.left.Opens}
        {z' : ι' → Γ(S.principal.group.left, V')}
        {m' : 𝓞 (P.E s) → Matrix ι' ι' (CommRingCat.of K)},
        New.IsLieChart S.principal.group (New.Arakelov.genericBase K) V' z' m' →
        ∀ i : ι',
          fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
            PointFn.ofSection (z' i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0
            (Pi.single (τ, ()) (t τ)) =
            K.val (New.Arakelov.lieCoords S.principal.group z' x i) := by
      intro ι' _ V' z' m' hz' i
      refine (coords_tan z' hz' i).symm.trans ?_
      rw [hju]
      change (New.tangentCoords z' (New.Arakelov.dualRestrict K.val.toRingHom hbase_tan _) i).snd = _
      rw [New.Arakelov.tangentCoords_dualRestrict K.val.toRingHom hbase_tan
        (hz'.zero_landsIn (New.Arakelov.inlHom_comp_genericBase K))
        hx_int.isInfinitesimal_genericTangent]
      simp [New.Arakelov.snd_dualMap, New.Arakelov.lieCoords]
    have hcoords : New.Arakelov.lieCoords S.principal.group z_e x = Pi.single τ (c_eig τ) := by
      funext i
      exact K.val.injective ((hderiv_chart hz_e i).symm.trans (hw i))
    exact ⟨x, hx_int, hcoords, hjet, hderiv_chart⟩
  refine ⟨fun ⟨τ, ⟨⟩⟩ ↦ ?_, fun q _ _ τ ↦ ?_⟩
  · obtain ⟨x, hx_int, -, hjet, -⟩ := hjet_all τ
    exact ⟨x, hx_int, hjet⟩
  -- Part 2: All-prime `IsPrimitiveMarkedTangentAt S t q` via finite `Spec (𝓞 K)` chart cover!
  · let A_q := (Over.pullback (integralBase K.val.toRingHom q)).obj D₀.group
    let U_q := principalCartierUniformisation D₀ S.uniformisation q
    let β_q := New.Parameters.embValRingToValRingCp (p := q)
    let π_int : A_q.left ⟶ D₀.group.left :=
      Limits.pullback.fst D₀.group.hom (integralBase K.val.toRingHom q)
    let _ : ModuleObj ℤ D₀.group := New.instModuleObjInt
    have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := D₀.group)
    have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K.val.toRingHom q) (A := D₀.group)
    obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
      ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := q)) ≫
        integralBase K.val.toRingHom q = complexBase K.val.toRingHom)
    have hzero_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := q))))) ⟶ A_q).left ≫ π_int =
        integralBase K.val.toRingHom q ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ D₀.group).left := by
      have h := hH_i.pullSection_comp (0 : 𝟙_ _ ⟶ D₀.group)
      rw [map_zero] at h
      exact h
    have hpt_pi (w : P.Φ s → ℂ) :
        atGeneric U_q.expMap w ≫ π_int = (S.chart.expMap (fun a ↦ w a.1)).left := by
      rw [principalCartierUniformisation_generic D₀ S.uniformisation hj_fc, Category.assoc]
      change (S.uniformisation.expMap fun i ↦ w i.1).left ≫
        (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase K.val.toRingHom q)).counit.app D₀.group).left) = _
      rw [hj_fc]; rfl
    obtain ⟨x, hx_int, hcoords_x, -, hderiv_chart⟩ := hjet_all τ
    let _ : ModuleObj (𝓞 (P.E s)) D₀.group := S.action
    obtain ⟨J, _, g, ρ, W, w, m', hc⟩ :=
      New.Arakelov.exists_isChartCover (O := 𝓞 (P.E s)) (A := D₀.group) powers.relativeDimension
    obtain ⟨y, hy_not_int, hy_mul_mem_int⟩ := exists_inv_padicPrime_not_int K q
    have hgj_ne_zero (j : J) : g j ≠ 0 := by
      intro hg0
      have hunitK : IsUnit (ρ j (algebraMap (𝓞 K) (Localization.Away (g j)) (g j))) :=
        (IsLocalization.Away.algebraMap_isUnit (g j)).map (ρ j)
      have hcomp : ρ j (algebraMap (𝓞 K) (Localization.Away (g j)) (g j)) = algebraMap (𝓞 K) K (g j) :=
        RingHom.congr_fun (hc.comp_algebraMap j) (g j)
      rw [hcomp, hg0, map_zero] at hunitK
      exact not_isUnit_zero hunitK
    have hρ_alg (j : J) (a : 𝓞 K) :
        ρ j (algebraMap (𝓞 K) (Localization.Away (g j)) a) = algebraMap (𝓞 K) K a :=
      RingHom.congr_fun (hc.comp_algebraMap j) a
    have hρ_mk' (j : J) (a : 𝓞 K) (u : Submonoid.powers (g j)) :
        ρ j (IsLocalization.mk' (Localization.Away (g j)) a u) *
          algebraMap (𝓞 K) K u.1 = algebraMap (𝓞 K) K a := by
      rw [← hρ_alg j u.1, ← map_mul, IsLocalization.mk'_spec, hρ_alg j a]
    -- Suppose for contradiction that no regular germ at `integralZero β_q` has unit derivative along `t τ • e_τ`.
    by_contra hno
    push Not at hno
    let c_vec : P.Φ s → K := Pi.single τ (c_eig τ)
    have hc_mem : c_vec ∈ New.Arakelov.lieLattice D₀.group z_e := (heig_e τ (c_eig τ)).2 ⟨1, by simp⟩
    have hc_cov := (New.Arakelov.mem_lieLattice_iff_of_isChartCover hc hz_e).1 hc_mem
    -- Show `y • c_vec` has coordinates in `Set.range (ρ j)` for EVERY `j : J`!
    have hyc_cov (j : J) (i : Fin (Fintype.card (P.Φ s))) :
        New.Arakelov.chartChange (w j) hz_e (New.Arakelov.genDualBase_eq K) (y • c_vec) i ∈
          Set.range (ρ j) := by
      rw [New.Arakelov.chartChange_smul (w j) hz_e (hc.isLieChart j) (New.Arakelov.genDualBase_eq K),
        Pi.smul_apply, smul_eq_mul]
      obtain ⟨s_loc, hs_loc⟩ := hc_cov j i
      rw [← hs_loc]
      by_cases hgj : ‖ιₚ (p := q) (K.val (g j : K))‖ < 1
      · obtain ⟨b, hb⟩ := hy_mul_mem_int (g j) hgj
        have hgjK : algebraMap (𝓞 K) K (g j) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hgj_ne_zero j)
        refine ⟨IsLocalization.mk' (Localization.Away (g j)) b
            (⟨g j, 1, pow_one (g j)⟩ : Submonoid.powers (g j)) * s_loc, ?_⟩
        rw [map_mul]
        congr 1
        have hm := hρ_mk' j b ⟨g j, 1, pow_one (g j)⟩
        rw [hb] at hm
        exact mul_right_cancel₀ hgjK hm
      · -- `g j ∉ 𝔭`: `‖ι_q (K.val (g j))‖ = 1`, so `π_int ⁻¹ᵁ W j` covers `0` on `A_q`!
        have hgj_le : ‖ιₚ (p := q) (K.val (g j : K))‖ ≤ 1 :=
          New.norm_iota_le_one_of_isIntegral
            ((RingOfIntegers.isIntegral_coe (g j)).map (K.val.restrictScalars ℤ)) q
        have hgj_norm : ‖ιₚ (p := q) (K.val (g j : K))‖ = 1 :=
          le_antisymm hgj_le (not_lt.1 hgj)
        have hgjC_ne : K.val (g j : K) ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, norm_zero] at hgj_norm; exact zero_ne_one hgj_norm
        let φ₁ : 𝓞 K →+* embValRing (p := q) :=
          (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict embValRing.toSubring
            (New.norm_ringOfIntegers_le (ιₚ (p := q).comp K.val.toRingHom))
        have hφ₁_unit : IsUnit (φ₁ (g j)) :=
          ⟨⟨φ₁ (g j), ⟨(K.val (g j : K))⁻¹, by
              change ‖ιₚ (p := q) (K.val (g j : K))⁻¹‖ ≤ 1
              rw [map_inv₀, norm_inv, hgj_norm, inv_one]⟩,
            Subtype.ext (mul_inv_cancel₀ hgjC_ne), Subtype.ext (inv_mul_cancel₀ hgjC_ne)⟩, rfl⟩
        let φ₂ : Localization.Away (g j) →+* embValRing (p := q) :=
          IsLocalization.Away.lift (g j) hφ₁_unit
        let φ₃ : TrivSqZeroExt (Localization.Away (g j)) (Localization.Away (g j)) →+* embValRing (p := q) :=
          φ₂.comp (TrivSqZeroExt.fstHom (Localization.Away (g j)) (Localization.Away (g j))
            (Localization.Away (g j))).toRingHom
        have hφ₃_base : Spec.map (CommRingCat.ofHom φ₃) ≫
            New.Arakelov.algDualBase K (Localization.Away (g j)) = integralBase K.val.toRingHom q := by
          dsimp only [New.Arakelov.algDualBase, New.Arakelov.intDualBase, integralBase, specMap]
          rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
          refine congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun a ↦ ?_)
          change φ₂ ((TrivSqZeroExt.fstHom _ _ _)
            (New.Arakelov.dualMap (algebraMap (𝓞 K) (Localization.Away (g j)))
              (TrivSqZeroExt.inl a))) = φ₁ a
          have hfst : (TrivSqZeroExt.fstHom (Localization.Away (g j)) (Localization.Away (g j))
                (Localization.Away (g j)))
              (New.Arakelov.dualMap (algebraMap (𝓞 K) (Localization.Away (g j)))
                (TrivSqZeroExt.inl a)) = algebraMap (𝓞 K) (Localization.Away (g j)) a := by
            simp [New.Arakelov.dualMap]
          rw [hfst]
          exact RingHom.congr_fun (IsLocalization.Away.lift_comp (g j) hφ₁_unit) a
        have h0_Wj : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := q))))) ⟶ A_q).left
            (π_int ⁻¹ᵁ W j) := by
          apply landsIn_preimage.mpr
          rw [hzero_pi, ← hφ₃_base, Category.assoc, New.Arakelov.comp_zeroSection]
          exact (hc.zero_landsIn j).comp _
        have h0_at0 : LandsIn (atGeneric U_q.expMap 0) (π_int ⁻¹ᵁ W j) := by
          rw [atGeneric_expMap_zero]; exact h0_Wj.comp _
        -- Compute derivative of `f_{j,i} := PointFn.ofSection (π_int.app (W j) (w j i))` along `c • t τ • e_τ`!
        let f_ji : PointFn A_q.left := PointFn.ofSection (π_int.app (W j) (w j i))
        have hderiv_eq :
            deriv (fun c_ℂ : ℂ ↦ f_ji (CommRingCat.of ℂ)
              (atGeneric U_q.expMap (c_ℂ • (Pi.single τ (t τ) : P.Φ s → ℂ)))) 0 =
              K.val (ρ j s_loc) := by
          have hnear := (U_q.holomorphicAt 0 (PointFn.isRegularOn_ofSection (π_int.app (W j) (w j i))) h0_at0).1
          have hcont : Continuous (fun c_ℂ : ℂ ↦ c_ℂ • (Pi.single τ (t τ) : P.Φ s → ℂ)) :=
            continuous_id.smul continuous_const
          have htend : Filter.Tendsto (fun c_ℂ : ℂ ↦ c_ℂ • (Pi.single τ (t τ) : P.Φ s → ℂ)) (𝓝 0) (𝓝 0) := by
            simpa using hcont.tendsto 0
          have hev : (fun c_ℂ : ℂ ↦ f_ji (CommRingCat.of ℂ)
                (atGeneric U_q.expMap (c_ℂ • (Pi.single τ (t τ) : P.Φ s → ℂ)))) =ᶠ[𝓝 0]
              (fun c_ℂ : ℂ ↦ PointFn.ofSection (w j i) (CommRingCat.of ℂ)
                (S.chart.expMap (c_ℂ • (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ))).left) := by
            filter_upwards [htend.eventually hnear] with c_ℂ hc_ℂ
            dsimp only [f_ji]
            rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE π_int le_rfl (w j i) hc_ℂ, hpt_pi]
            refine congrArg (PointFn.ofSection (w j i) (CommRingCat.of ℂ)) (congrArg CommaMorphism.left (congrArg S.chart.expMap ?_))
            ext ⟨a, ⟨⟩⟩; by_cases ha : a = τ <;> simp [ha]
          rw [hev.deriv_eq]
          -- Identify `deriv (w j i ∘ exp(c • t τ • e_τ)) 0` with `K.val (lieCoords (w j) x i) = K.val (ρ j s_loc)`!
          have h0_WjC : LandsIn (S.chart.point 0) (W j) := by
            have hcomp : S.chart.point 0 =
                Spec.map (CommRingCat.ofHom K.val.toRingHom) ≫
                  (0 : Over.mk (New.Arakelov.genericBase K) ⟶ D₀.group).left := by
              have hbase : Spec.map (CommRingCat.ofHom K.val.toRingHom) ≫ New.Arakelov.genericBase K =
                  New.Arakelov.complexBase K.val.toRingHom := by
                simp only [New.Arakelov.genericBase, New.Arakelov.complexBase, ← Spec.map_comp,
                  ← CommRingCat.ofHom_comp]
              have h0_c : S.chart.point 0 =
                  (0 : Over.mk (New.Arakelov.complexBase K.val.toRingHom) ⟶ D₀.group).left :=
                congrArg CommaMorphism.left (map_zero S.chart.expMap)
              rw [h0_c]
              exact (New.Arakelov.comp_zero_left (A := D₀.group) _ hbase).symm
            rw [hcomp]
            exact ((hc.isLieChart j).zero_landsIn (φ := 𝟙 _) (by rw [Spec.map_id, Category.id_comp])).comp _
          have hdv : DifferentiableAt ℂ (fun v : P.Φ s × Unit → ℂ ↦
              PointFn.ofSection (w j i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0 :=
            (S.chart.holomorphic 0 (PointFn.isRegularOn_ofSection (w j i)) h0_WjC).2.differentiableAt
          have hline : HasDerivAt (fun c_ℂ : ℂ ↦ c_ℂ • (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ))
              (Pi.single (τ, ()) (t τ)) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ)
          have hdline : deriv (fun c_ℂ : ℂ ↦ PointFn.ofSection (w j i) (CommRingCat.of ℂ)
                (S.chart.expMap (c_ℂ • (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ))).left) 0 =
              fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
                PointFn.ofSection (w j i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0
                (Pi.single (τ, ()) (t τ)) := by
            have houter : HasFDerivAt (fun v : P.Φ s × Unit → ℂ ↦
                PointFn.ofSection (w j i) (CommRingCat.of ℂ) (S.chart.expMap v).left)
                (fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
                  PointFn.ofSection (w j i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0)
                ((0 : ℂ) • (Pi.single (τ, ()) (t τ) : P.Φ s × Unit → ℂ)) := by
              simpa only [zero_smul] using hdv.hasFDerivAt
            exact (houter.comp_hasDerivAt (0 : ℂ) hline).deriv
          rw [hdline, hderiv_chart (hc.isLieChart j) i]
          have hcc := congrFun (New.Arakelov.lieCoords_eq_chartChange (w j) hz_e hx_int) i
          rw [hcoords_x] at hcc
          exact congrArg K.val (hcc.trans hs_loc.symm)
        -- Write `s_loc = a / (g j)^m`, deduce `‖ι_q (K.val a)‖ < 1` (`a ∈ 𝔭`), hence `y * ρ j s_loc ∈ range (ρ j)`!
        obtain ⟨⟨a, ⟨gm, m, rfl⟩⟩, hs_mk⟩ :=
          IsLocalization.mk'_surjective (Submonoid.powers (g j)) s_loc
        have hmul_a : ρ j s_loc * algebraMap (𝓞 K) K (g j ^ m) = algebraMap (𝓞 K) K a := by
          rw [← hs_mk]; exact hρ_mk' j a ⟨g j ^ m, m, rfl⟩
        have hgm_norm : ‖ιₚ (p := q) (K.val (algebraMap (𝓞 K) K (g j ^ m)))‖ = 1 := by
          rw [map_pow, map_pow, map_pow, norm_pow, hgj_norm, one_pow]
        have ha_le : ‖ιₚ (p := q) (K.val (a : K))‖ ≤ 1 :=
          New.norm_iota_le_one_of_isIntegral
            ((RingOfIntegers.isIntegral_coe a).map (K.val.restrictScalars ℤ)) q
        have hs_norm_eq : ‖ιₚ (p := q) (K.val (ρ j s_loc))‖ = ‖ιₚ (p := q) (K.val (a : K))‖ := by
          have h1 := congrArg (fun z : K ↦ ‖ιₚ (p := q) (K.val z)‖) hmul_a
          simp only [map_mul, norm_mul, hgm_norm, mul_one] at h1
          exact h1
        have hs_ne1 : ‖ιₚ (p := q) (K.val (ρ j s_loc))‖ ≠ 1 := by
          rw [← hderiv_eq]
          exact hno (π_int ⁻¹ᵁ W j) f_ji (h0_Wj.comp _) (PointFn.isRegularOn_ofSection _)
        have ha_mem : ‖ιₚ (p := q) (K.val (a : K))‖ < 1 := by
          rw [← hs_norm_eq]
          exact lt_of_le_of_ne (hs_norm_eq.symm ▸ ha_le) hs_ne1
        obtain ⟨b, hb⟩ := hy_mul_mem_int a ha_mem
        have hgmK_ne : algebraMap (𝓞 K) K (g j ^ m) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (pow_ne_zero m (hgj_ne_zero j))
        refine ⟨IsLocalization.mk' (Localization.Away (g j)) b
            (⟨g j ^ m, m, rfl⟩ : Submonoid.powers (g j)), ?_⟩
        apply mul_right_cancel₀ hgmK_ne
        rw [hρ_mk' j b ⟨g j ^ m, m, rfl⟩, mul_assoc, hmul_a, hb]
    have hyc_mem : y • c_vec ∈ New.Arakelov.lieLattice D₀.group z_e :=
      (New.Arakelov.mem_lieLattice_iff_of_isChartCover hc hz_e).2 hyc_cov
    have hyc_single : y • c_vec = Pi.single τ (y * c_eig τ) := by
      ext j; by_cases hj : j = τ <;> simp [c_vec, hj]
    rw [hyc_single] at hyc_mem
    obtain ⟨a, ha⟩ := (heig_e τ (y * c_eig τ)).1 hyc_mem
    exact hy_not_int ⟨a, (mul_right_cancel₀ (hc_eig τ) ha).symm⟩

/-- **Two-way field-extension invariance of `IsPrimitiveMarkedTangentAt` and `IsIntegralMarkedTangentAt`
on `M0` `ERH.canonicalCMStage` ↔ `ERH.canonicalCMStageOver`:** because both stages pull back to
canonically isomorphic valuative models over `Spec (embValRing p)` preserving the complex exponential,
BOTH `IsIntegralMarkedTangentAt` AND `IsPrimitiveMarkedTangentAt` are invariant in BOTH directions! -/
theorem isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over
    (P : Parameters k) (s q : ℕ) [Fact q.Prime] [PadicPlace q]
    (M : IntermediateField ℚ ℂ) [NumberField M] (hFM : ERH.canonicalCMStageField P s ≤ M)
    (t : P.Φ s → ℂ) :
    (IsIntegralMarkedTangentAt (ERH.canonicalCMStage P s) t q ↔
      IsIntegralMarkedTangentAt (ERH.canonicalCMStageOver P s M hFM) t q) ∧
    (IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) t q ↔
      IsPrimitiveMarkedTangentAt (ERH.canonicalCMStageOver P s M hFM) t q) := by
  let G := ERH.canonicalCMStage P s
  let B := ERH.canonicalCMStageOver P s M hFM
  let A_G := (Over.pullback (integralBase (ERH.canonicalCMStageField P s).val.toRingHom q)).obj G.principal.group
  let A_B := (Over.pullback (integralBase M.val.toRingHom q)).obj B.principal.group
  let U_G := principalCartierUniformisation G.principal G.uniformisation q
  let U_B := principalCartierUniformisation B.principal B.uniformisation q
  let β_q := New.Parameters.embValRingToValRingCp (p := q)
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) B.principal.group := B.action
  obtain ⟨π, _, cart_π, _, mark, _⟩ := ERH.canonicalCMStageOver_chartFrame P s M hFM
  have hb_eq : integralBase M.val.toRingHom q ≫ specMap (ringOfIntegersIncl hFM) =
      integralBase (ERH.canonicalCMStageField P s).val.toRingHom q := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; rfl
  have hAG := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (integralBase (ERH.canonicalCMStageField P s).val.toRingHom q) (A := G.principal.group)
  have hAB := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (integralBase M.val.toRingHom q) (A := B.principal.group)
  obtain ⟨p_comp, hp_comp, hp_comp_left⟩ := New.ModelDescent.compose_linear_base_changes hb_eq hAB cart_π
  obtain ⟨e_p, he_lin, he_eq⟩ := New.ModelDescent.exists_linearIso_over_model hp_comp hAG
  have he_left : e_p.hom.left ≫ ((Over.mapPullbackAdj
      (integralBase (ERH.canonicalCMStageField P s).val.toRingHom q)).counit.app G.principal.group).left =
      ((Over.mapPullbackAdj (integralBase M.val.toRingHom q)).counit.app B.principal.group).left ≫ π.left :=
    (congrArg Over.Hom.left he_eq).trans hp_comp_left
  have h0_hom : (0 : 𝟙_ _ ⟶ A_B) ≫ e_p.hom = (0 : 𝟙_ _ ⟶ A_G) := by
    let _ := he_lin
    exact (IsAddMonHom.addMonoidHom e_p.hom _).map_zero
  have h0_inv : (0 : 𝟙_ _ ⟶ A_G) ≫ e_p.inv = (0 : 𝟙_ _ ⟶ A_B) := by
    rw [← h0_hom, Category.assoc, e_p.hom_inv_id, Category.comp_id]
  have he_zero : integralZero (A := A_B) β_q ≫ e_p.hom.left = integralZero (A := A_G) β_q := by
    calc integralZero (A := A_B) β_q ≫ e_p.hom.left
        = specMap β_q ≫ (0 : 𝟙_ _ ⟶ A_B).left ≫ e_p.hom.left := Category.assoc ..
      _ = specMap β_q ≫ (0 : 𝟙_ _ ⟶ A_G).left := congrArg _ (congrArg Over.Hom.left h0_hom)
  have he_zero_inv : integralZero (A := A_G) β_q ≫ e_p.inv.left = integralZero (A := A_B) β_q := by
    rw [← he_zero, Category.assoc, show e_p.hom.left ≫ e_p.inv.left = 𝟙 _ from congrArg Over.Hom.left e_p.hom_inv_id,
      Category.comp_id]
  have h_pt_U (w : P.Φ s → ℂ) : atGeneric U_B.expMap w ≫ e_p.hom.left = atGeneric U_G.expMap w := by
    apply Limits.pullback.hom_ext
    · have h1 : atGeneric U_B.expMap w ≫ ((Over.mapPullbackAdj (integralBase M.val.toRingHom q)).counit.app
          B.principal.group).left = B.chart.point (fun y ↦ w y.1) := by
        let : ModuleObj ℤ B.principal.group := New.instModuleObjInt
        have hHc := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase M.val.toRingHom) (A := B.principal.group)
        have hHi := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase M.val.toRingHom q) (A := B.principal.group)
        obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hHi hHc
          ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := q)) ≫
            integralBase M.val.toRingHom q = complexBase M.val.toRingHom)
        rw [principalCartierUniformisation_generic B.principal B.uniformisation hj_fc, Category.assoc]
        change (B.uniformisation.expMap fun i ↦ w i.1).left ≫ (j_fc.left ≫ _) = _
        rw [hj_fc]; rfl
      have h2 : atGeneric U_G.expMap w ≫
          ((Over.mapPullbackAdj (integralBase (ERH.canonicalCMStageField P s).val.toRingHom q)).counit.app
            G.principal.group).left = G.chart.point (fun y ↦ w y.1) := by
        let : ModuleObj ℤ G.principal.group := New.instModuleObjInt
        have hHc := Variety.isGroupBaseChange_counit (O := ℤ)
          (complexBase (ERH.canonicalCMStageField P s).val.toRingHom) (A := G.principal.group)
        have hHi := Variety.isGroupBaseChange_counit (O := ℤ)
          (integralBase (ERH.canonicalCMStageField P s).val.toRingHom q) (A := G.principal.group)
        obtain ⟨j_fc, _, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hHi hHc
          ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := q)) ≫
            integralBase (ERH.canonicalCMStageField P s).val.toRingHom q =
            complexBase (ERH.canonicalCMStageField P s).val.toRingHom)
        rw [principalCartierUniformisation_generic G.principal G.uniformisation hj_fc, Category.assoc]
        change (G.uniformisation.expMap fun i ↦ w i.1).left ≫ (j_fc.left ≫ _) = _
        rw [hj_fc]; rfl
      have hstep1 : (atGeneric U_B.expMap w ≫ e_p.hom.left) ≫
            Limits.pullback.fst G.principal.group.hom (integralBase (ERH.canonicalCMStageField P s).val.toRingHom q) =
          B.chart.point (fun y ↦ w y.1) ≫ π.left :=
        (Category.assoc _ _ _).trans <|
          (congrArg (atGeneric U_B.expMap w ≫ ·) he_left).trans <|
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ π.left) h1)
      exact hstep1.trans ((mark _).trans h2.symm)
    · have hbB : atGeneric U_B.expMap w ≫ A_B.hom = ValuativeArc.genericPt (O := embValRing (p := q)) :=
        Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U_B.expMap w)
      have hbG : atGeneric U_G.expMap w ≫ A_G.hom = ValuativeArc.genericPt (O := embValRing (p := q)) :=
        Over.w (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U_G.expMap w)
      change (atGeneric U_B.expMap w ≫ e_p.hom.left) ≫ A_G.hom = atGeneric U_G.expMap w ≫ A_G.hom
      rw [Category.assoc, Over.w e_p.hom, hbB, hbG]
  have h_pt_U_inv (w : P.Φ s → ℂ) : atGeneric U_G.expMap w ≫ e_p.inv.left = atGeneric U_B.expMap w := by
    rw [← h_pt_U w, Category.assoc,
      show e_p.hom.left ≫ e_p.inv.left = 𝟙 _ from congrArg Over.Hom.left e_p.hom_inv_id, Category.comp_id]
  have hlie_push : ∀ {X₁ X₂ : Over (Spec (CommRingCat.of (embValRing (p := q))))} [IsAbelianScheme X₁]
      [IsAbelianScheme X₂] {U₁ : Uniformisation X₁ (P.Φ s → ℂ)} {U₂ : Uniformisation X₂ (P.Φ s → ℂ)}
      (iso : X₁ ≅ X₂) (_ : (0 : 𝟙_ _ ⟶ X₁) ≫ iso.hom = 0)
      (_ : ∀ w, atGeneric U₁.expMap w ≫ iso.hom.left = atGeneric U₂.expMap w) {w : P.Φ s → ℂ},
      IsIntegralLieVector U₁ w → IsIntegralLieVector U₂ w := by
    intro X₁ X₂ _ _ U₁ U₂ iso h0_iso hpt_iso w ⟨v, hv_inf, hv_deriv⟩
    refine ⟨v ≫ iso.hom, ?_, fun V hV sec ↦ ?_⟩
    · change _ ≫ (v ≫ iso.hom) = 0
      rw [← Category.assoc, hv_inf]
      let f0 : Over.mk (Spec.map (CommRingCat.ofHom
            (TrivSqZeroExt.fstHom (embValRing (p := q)) (embValRing (p := q)) (embValRing (p := q))).toRingHom) ≫
            specMap (TrivSqZeroExt.inlHom (embValRing (p := q)) (embValRing (p := q)))) ⟶ 𝟙_ _ :=
        Over.homMk (Spec.map (CommRingCat.ofHom
            (TrivSqZeroExt.fstHom (embValRing (p := q)) (embValRing (p := q)) (embValRing (p := q))).toRingHom) ≫
            specMap (TrivSqZeroExt.inlHom (embValRing (p := q)) (embValRing (p := q)))) (Category.comp_id _)
      have h0T : (0 : Over.mk (Spec.map (CommRingCat.ofHom
            (TrivSqZeroExt.fstHom (embValRing (p := q)) (embValRing (p := q)) (embValRing (p := q))).toRingHom) ≫
            specMap (TrivSqZeroExt.inlHom (embValRing (p := q)) (embValRing (p := q)))) ⟶ X₁) =
          f0 ≫ (0 : 𝟙_ _ ⟶ X₁) := (AddMonObj.comp_zero f0).symm
      calc (0 : Over.mk _ ⟶ X₁) ≫ iso.hom
          = (f0 ≫ (0 : 𝟙_ _ ⟶ X₁)) ≫ iso.hom := congrArg (· ≫ iso.hom) h0T
        _ = f0 ≫ ((0 : 𝟙_ _ ⟶ X₁) ≫ iso.hom) := Category.assoc ..
        _ = f0 ≫ (0 : 𝟙_ _ ⟶ X₂) := congrArg (f0 ≫ ·) h0_iso
        _ = 0 := AddMonObj.comp_zero f0
    · have h0_pre : LandsIn (0 : 𝟙_ _ ⟶ X₁).left (iso.hom.left ⁻¹ᵁ V) :=
        landsIn_preimage.mpr (by rwa [show (0 : 𝟙_ _ ⟶ X₁).left ≫ iso.hom.left = (0 : 𝟙_ _ ⟶ X₂).left from
          congrArg Over.Hom.left h0_iso])
      have hv_pre : LandsIn v.left (iso.hom.left ⁻¹ᵁ V) := by
        apply (isSqZeroExt_fstHom (R := embValRing (p := q)) (M := embValRing (p := q))).landsIn_of_comp
        rw [hv_inf.map_comp_left]
        exact h0_pre.comp _
      have hsec_eq : PointFn.ofSection sec _ (v ≫ iso.hom).left =
          PointFn.ofSection (iso.hom.left.app V sec) _ v.left := by
        change PointFn.ofSection sec _ (v.left ≫ iso.hom.left) = _
        rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE iso.hom.left le_rfl sec hv_pre]
      rw [hsec_eq, hv_deriv (iso.hom.left ⁻¹ᵁ V) h0_pre (iso.hom.left.app V sec)]
      apply Filter.EventuallyEq.deriv_eq
      have h0_at0 : LandsIn (atGeneric U₁.expMap 0) (iso.hom.left ⁻¹ᵁ V) := by
        rw [atGeneric_expMap_zero]; exact h0_pre.comp _
      have hnear := (U₁.holomorphicAt 0 (PointFn.isRegularOn_ofSection (iso.hom.left.app V sec)) h0_at0).1
      have hcont : Continuous (fun c : ℂ ↦ c • w) := continuous_id.smul continuous_const
      have htend : Filter.Tendsto (fun c : ℂ ↦ c • w) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
      filter_upwards [htend.eventually hnear] with c hc
      rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE iso.hom.left le_rfl sec hc, hpt_iso]
  refine ⟨⟨fun h τ ↦ hlie_push e_p.symm h0_inv h_pt_U_inv (h τ),
      fun h τ ↦ hlie_push e_p h0_hom h_pt_U (h τ)⟩,
    ⟨fun h τ ↦ ?_, fun h τ ↦ ?_⟩⟩
  · obtain ⟨W, f, hW0, hf_reg, hderiv⟩ := h τ
    refine ⟨e_p.hom.left ⁻¹ᵁ W, f.pull e_p.hom.left, landsIn_preimage.mpr (he_zero.symm ▸ hW0),
      hf_reg.pull e_p.hom.left, ?_⟩
    change ‖ιₚ (p := q) (deriv (fun c : ℂ ↦ f (CommRingCat.of ℂ)
      (atGeneric U_B.expMap (c • (Pi.single τ (t τ) : P.Φ s → ℂ)) ≫ e_p.hom.left)) 0)‖ = 1
    simp_rw [h_pt_U]
    exact hderiv
  · obtain ⟨W, f, hW0, hf_reg, hderiv⟩ := h τ
    refine ⟨e_p.inv.left ⁻¹ᵁ W, f.pull e_p.inv.left, landsIn_preimage.mpr (he_zero_inv.symm ▸ hW0),
      hf_reg.pull e_p.inv.left, ?_⟩
    change ‖ιₚ (p := q) (deriv (fun c : ℂ ↦ f (CommRingCat.of ℂ)
      (atGeneric U_G.expMap (c • (Pi.single τ (t τ) : P.Φ s → ℂ)) ≫ e_p.inv.left)) 0)‖ = 1
    simp_rw [h_pt_U_inv]
    exact hderiv

/-- **UNCONDITIONAL ALL-PRIME `M-TANGENT` ON `ERH.canonicalCMStage P s` + `D2` (`HasIntegralMarkedTangents`)
ON `ERH.canonicalCMStageOver` + AUTOMATIC `C-DIV-GOOD` ON ANY MATCHING `ERH.JointStageRealization`:**
directly from `CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s`
with **ZERO `W₀`**, **ZERO `JointStageSplitLevelData`**, **ZERO `[HasProjEmbedding]`**, proves:
1. **Unconditional all-prime `M-TANGENT` on `TM`-independent `ERH.canonicalCMStage P s` itself:**
   `∀ q [Fact q.Prime] [PadicPlace q], IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) s_upper q`
   AND `IsIntegralMarkedTangentAt (ERH.canonicalCMStage P s) s_upper q`;
2. **Unconditional `D2` + all-prime `M-TANGENT` on `ERH.canonicalCMStageOver P s K _` for EVERY `K ≥ K₀`**;
3. **Automatic `D2` + all-prime `M-TANGENT` + ALL good-prime `C/END-12..15` `HasCMCartierBounds`**
   on **EVERY** `R : ERH.JointStageRealization P s` with `K₀ ≤ R.model.K` and `R.model.s_upper = s_upper`! -/
theorem exists_canonicalProfile_unconditional_primitiveMarkedTangents (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
        IsIntegralMarkedTangentAt (ERH.canonicalCMStage P s) s_upper q ∧
        IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) s_upper q) ∧
      (∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        (∀ j : P.Φ s × Unit,
          let v := (Pi.single j (s_upper j.1) : P.Φ s × Unit → ℂ)
          ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ G.principal.group,
            New.Arakelov.IsIntegralTangent G.principal.group x ∧
            New.IsJet (fun a ↦ (G.chart.expMap a).left) 0 (LinearMap.applyₗ v)
              (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left)) ∧
        ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          IsIntegralMarkedTangentAt G s_upper q ∧
          IsPrimitiveMarkedTangentAt G s_upper q) ∧
      (∀ (R : ERH.JointStageRealization P s),
        K₀ ≤ R.model.K → R.model.s_upper = s_upper →
        R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
        (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) R.model.s_upper q ∧
          IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper q) ∧
        ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (hq_q1 : ¬q ∣ P.q₁ s) (hq_d : q ≠ P.d),
          R.model.HasCMCartierBounds
            (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq_q1 hq_d)) := by
  obtain ⟨K₀, _, hK₀, s_upper, _, hs_upper, _, hfree⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  have hK_all (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K) :
      let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
      (∀ j : P.Φ s × Unit,
        let v := (Pi.single j (s_upper j.1) : P.Φ s × Unit → ℂ)
        ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ G.principal.group,
          New.Arakelov.IsIntegralTangent G.principal.group x ∧
          New.IsJet (fun a ↦ (G.chart.expMap a).left) 0 (LinearMap.applyₗ v)
            (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left)) ∧
      ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
        IsIntegralMarkedTangentAt G s_upper q ∧
        IsPrimitiveMarkedTangentAt G s_upper q := by
    obtain ⟨V_e, z_e, t_e, _, c_eig, ht_e, hc_eig, hs_eq, hz_e, hder_e, heig_e⟩ := hfree K hK₀K
    obtain ⟨htan, hprim⟩ := exists_integral_and_primitiveMarkedTangentAt_of_eigenLieChart
      (ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K))
      (ERH.canonicalCMStageOver_powers P s K (hK₀.trans hK₀K))
      s_upper hz_e ht_e hc_eig hs_eq hder_e heig_e
    exact ⟨htan, fun q _ _ ↦ ⟨isIntegralMarkedTangentAt_of_integralJets
      (ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)) s_upper htan q, hprim q⟩⟩
  have hbase (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      IsIntegralMarkedTangentAt (ERH.canonicalCMStage P s) s_upper q ∧
      IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) s_upper q := by
    have hiff := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q K₀ hK₀ s_upper
    have h0 := (hK_all K₀ le_rfl).2 q
    exact ⟨hiff.1.2 h0.1, hiff.2.2 h0.2⟩
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, hbase, hK_all, fun R hK₀R hsR ↦ ?_⟩
  have hR := hK_all R.model.K hK₀R
  have hinteg : R.modelStage.HasIntegralMarkedTangents (T := R.model) := by
    intro j
    dsimp only [MarkedPrincipalCMStage.HasIntegralMarkedTangents, MarkedPrincipalCMStage.geometricChart]
    rw [hsR]
    exact hR.1 j
  refine ⟨hinteg, fun q _ _ ↦ ?_, fun q _ _ hq_q1 hq_d ↦ ?_⟩
  · rw [hsR]
    exact ⟨(hbase q).2, (hR.2 q).2⟩
  · have hiff_ch := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q R.chartField R.le_chartField
      R.model.s_upper
    have hbase_R : IsIntegralMarkedTangentAt (ERH.canonicalCMStage P s) R.model.s_upper q ∧
        IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) R.model.s_upper q :=
      hsR ▸ hbase q
    exact HasCMCartierBounds.of_jointStageRealization_primitiveAxes R hq_q1 hq_d
      (hiff_ch.1.1 hbase_R.1) (hiff_ch.2.1 hbase_R.2)

/-! ## §11. Dual-Lie-Chart (`ERH.HasPrimitiveMarkedAxes`) & All-Prime `JointStageRealization` Jacobian Bridge

Directly consumes the unpacked fields of `carbon-8`'s `ERH.HasPrimitiveMarkedAxes`
(ZERO new imports!) to prove:
1. `exists_integral_and_primitiveMarkedTangentAt_of_dualLieChart`: global `D2` integral tangents
   plus all-prime `IsIntegralMarkedTangentAt` and `IsPrimitiveMarkedTangentAt` at every prime `q`
   (including `q = 2` and ramified primes);
2. `padicIntegral_and_primitiveColumns_of_jointStageRealization_of_markedTangents`: on ANY
   `R : ERH.JointStageRealization P s` and ANY prime `q` (including `q = 2` and ramified primes),
   chart-free `IsIntegralMarkedTangentAt` + `IsPrimitiveMarkedTangentAt` imply all-prime `q`-adic
   entry integrality AND 1D column primitivity of the linear part of `R.model.X`;
3. `exists_modelStage_goodPrimeData_of_jointStageRealization_of_dualLieChart`: on ANY
   `R : ERH.JointStageRealization P s` carrying a dual Lie chart on `R.modelStage`, discharges
   `D2`, all-prime entry integrality & 1D column primitivity, all-prime `M-TANGENT` on both
   `ERH.canonicalCMStage P s` and `R.modelStage`, ALL good-prime `C/END-12..15` `HasCMCartierBounds`,
   AND the exact `DivisibilityAssembly.HasGoodPrimeMarkedStageData` witness on `R.modelStage`! -/

/-- **Unconditional `D2` + all-prime `M-TANGENT` from any dual Lie chart (exact unpacked fields of
`ERH.HasPrimitiveMarkedAxes`, ZERO `t_e`, ZERO `c_eig`, ZERO `t τ ≠ 0`):** delegates cleanly to
`exists_integral_and_primitiveMarkedTangentAt_of_eigenLieChart` at `c_eig = 1`, `t_e = t`. -/
theorem exists_integral_and_primitiveMarkedTangentAt_of_dualLieChart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    {U : S.principal.group.left.Opens}
    {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of K)}
    (hw : letI := S.action
      New.IsLieChart S.principal.group (New.Arakelov.genericBase K) U w m)
    (hdual : ∀ x : P.Φ s → ℂ, S.chart.coordinateDeriv w (fun j ↦ t j.1 * x j.1) = x)
    (heig : ∀ (τ : P.Φ s) (y : K),
      Pi.single τ y ∈ New.Arakelov.lieLattice S.principal.group w ↔
        y ∈ (algebraMap (𝓞 K) K).range) :
    (∀ j : P.Φ s × Unit,
      let v := (Pi.single j (t j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ S.principal.group,
        New.Arakelov.IsIntegralTangent S.principal.group x ∧
        New.IsJet (fun a ↦ (S.chart.expMap a).left) 0 (LinearMap.applyₗ v)
          (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left)) ∧
    ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      IsIntegralMarkedTangentAt S t q ∧ IsPrimitiveMarkedTangentAt S t q := by
  have hsingle_deriv (i j : P.Φ s) :
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (w i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0
        (Pi.single (j, ()) (t j)) = if i = j then 1 else 0 := by
    have h1 := congrFun (hdual (Pi.single j 1)) i
    have hvec : (fun a : P.Φ s × Unit ↦ t a.1 * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) a.1) =
        Pi.single (j, ()) (t j) := by
      ext ⟨a, ⟨⟩⟩; by_cases ha : a = j <;> simp [ha]
    rw [hvec] at h1
    change (fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (w i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0)
      (Pi.single (j, ()) (t j)) = (Pi.single j (1 : ℂ) : P.Φ s → ℂ) i at h1
    simpa [Pi.single_apply] using h1
  have ht_ne (j : P.Φ s) : t j ≠ 0 := by
    intro h0
    have h1 := hsingle_deriv j j
    rw [h0, Pi.single_zero, map_zero, ite_eq_left rfl] at h1
    exact zero_ne_one h1
  have hder_e (i j : P.Φ s) :
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (w i) (CommRingCat.of ℂ) (S.chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t j)⁻¹ else 0 := by
    have hsm : (Pi.single (j, ()) (t j) : P.Φ s × Unit → ℂ) =
        t j • (Pi.single (j, ()) (1 : ℂ) : P.Φ s × Unit → ℂ) := by
      ext ⟨a, ⟨⟩⟩; by_cases ha : a = j <;> simp [ha]
    have h1 := hsingle_deriv i j
    rw [hsm, map_smul, smul_eq_mul] at h1
    apply mul_left_cancel₀ (ht_ne j)
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (ht_ne i)]
    · simp [hij]
  obtain ⟨htan, hprim⟩ := exists_integral_and_primitiveMarkedTangentAt_of_eigenLieChart
    S powers t hw ht_ne (fun _ ↦ (one_ne_zero : (1 : K) ≠ 0))
    (fun τ ↦ by simp) hder_e
    (fun τ y ↦ (heig τ y).trans (by simp [mul_one, eq_comm]))
  exact ⟨htan, fun q _ _ ↦ ⟨isIntegralMarkedTangentAt_of_integralJets S t htan q, hprim q⟩⟩

private lemma exists_chartParam_eq_X_map_of_jointStageRealization
    (R : ERH.JointStageRealization P s) :
    let S := R.chartStage
    let A := (Over.pullback (integralBase R.chartField.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let β := New.Parameters.embValRingToValRingCp (p := p)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x),
      ∀ τ : P.Φ s, chartParam z β x τ = (R.model.X τ).map (ιₚ.comp R.model.K.val.toRingHom) := by
  have hX (j : P.Φ s) (v : P.Φ s → ℂ) :
      alongLine v ((R.model.X j).map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
              (R.chartStage.chart.point (fun y ↦ c * (R.model.s_upper y.1 * v y.1))) -
            PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ) (R.chartStage.chart.point 0)) := by
    have h1 := R.X_reads j v
    have hmul (c : ℂ) : (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (c * v y.1)) =
        (fun y : P.Φ s × Unit ↦ c * (R.model.s_upper y.1 * v y.1)) :=
      funext fun y ↦ mul_left_comm _ _ _
    simp_rw [hmul] at h1
    exact h1
  obtain ⟨hV, hz, hzero, x, hx, _, _, _, hchart⟩ :=
    exists_pullback_globalEtaleChart_data (p := p) R.model R.chartStage R.originOpen
      R.originOpen_isAffine R.originCoords R.originCoords_isEtale R.origin_landsIn hX
  exact ⟨_, _, hV, hz, hzero, x, hx, hchart⟩

/-- **All-prime `M-TANGENT` → `p`-adic entry integrality & 1D column primitivity of `R.model.X` on
ANY `R : ERH.JointStageRealization P s` (including `p = 2` and ALL ramified primes!):**
pulls back `R.originOpen`/`R.originCoords` to `A = R.chartStage_{𝒪_p}`, identifies `chartParam`
with `(R.model.X).map`, and extracts both `‖ιₚ (coeff_τ (R.model.X i))‖ ≤ 1` and
`∃ i, ‖ιₚ (coeff_τ (R.model.X i))‖ = 1` via formal-point chain rule + ultrametric triangle inequality! -/
theorem padicIntegral_and_primitiveColumns_of_jointStageRealization_of_markedTangents
    (R : ERH.JointStageRealization P s)
    (hinteg_at : IsIntegralMarkedTangentAt R.chartStage R.model.s_upper p)
    (hprim_axis : IsPrimitiveMarkedTangentAt R.chartStage R.model.s_upper p) :
    (∀ i τ : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
    (∀ τ : P.Φ s, ∃ i : P.Φ s,
      ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) := by
  let U := principalCartierUniformisation R.chartStage.principal R.chartStage.uniformisation p
  obtain ⟨_, z, hV, hz, hzero, x, hx, hchart_eq⟩ := exists_chartParam_eq_X_map_of_jointStageRealization R
  have htan_chart := norm_coeff_chartParam_le_one_of_isIntegralLieVector U R.model.s_upper z hzero hx hinteg_at
  have hprim_chart :=
    exists_norm_coeff_chartParam_eq_one_of_primitive U R.model.s_upper hV hz hzero hx htan_chart hprim_axis
  refine ⟨fun i τ ↦ ?_, fun τ ↦ ?_⟩
  · have h := htan_chart i τ
    rw [hchart_eq i, coeff_map] at h
    exact h
  · obtain ⟨i, hi⟩ := hprim_chart τ
    rw [hchart_eq i, coeff_map] at hi
    exact ⟨i, hi⟩

/-- **ONE-SCALE `ERH.HasPrimitiveMarkedAxes` → complete `D1` + `D2` + all-prime `M-TANGENT` +
all-prime 1D column primitivity on `ERH.JointStageRealization P s`:**
given ANY `R : ERH.JointStageRealization P s` whose `R.modelStage` carries a dual Lie chart
`(U, w, m, hw, hdual, heig)` (exact unpacked fields of `carbon-8`'s `ERH.HasPrimitiveMarkedAxes`!),
discharges ALL SIX simultaneously with ZERO new imports:
1. `D2`: `R.modelStage.HasIntegralMarkedTangents (T := R.model)`,
2. all-prime `q`-adic entry integrality `∀ q i τ, ‖ι_q (coeff_τ (R.model.X i))‖ ≤ 1`,
3. all-prime 1D `q`-adic column primitivity `∀ q τ, ∃ i, ‖ι_q (coeff_τ (R.model.X i))‖ = 1` (incl. `q = 2` & ramified primes),
4. all-prime `M-TANGENT` on BOTH `ERH.canonicalCMStage P s` and `R.modelStage`,
5. ALL good-prime `C/END-12..15` `R.model.HasCMCartierBounds`, AND
6. the EXACT `DivisibilityAssembly.HasGoodPrimeMarkedStageData` witness on `R.modelStage`! -/
theorem exists_modelStage_goodPrimeData_of_jointStageRealization_of_dualLieChart
    (R : ERH.JointStageRealization P s)
    {U : R.modelStage.principal.group.left.Opens}
    {w : P.Φ s → Γ(R.modelStage.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of R.model.K)}
    (hw : letI := R.modelStage.action
      New.IsLieChart R.modelStage.principal.group (New.Arakelov.genericBase R.model.K) U w m)
    (hdual : ∀ x : P.Φ s → ℂ, R.modelStage.chart.coordinateDeriv w (fun j ↦ R.model.s_upper j.1 * x j.1) = x)
    (heig : ∀ (τ : P.Φ s) (y : R.model.K),
      Pi.single τ y ∈ New.Arakelov.lieLattice R.modelStage.principal.group w ↔
        y ∈ (algebraMap (𝓞 R.model.K) R.model.K).range) :
    R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (i τ : P.Φ s),
      ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) R.model.s_upper q ∧
      IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper q) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (hq_q1 : ¬q ∣ P.q₁ s) (hq_d : q ≠ P.d),
      R.model.HasCMCartierBounds
        (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq_q1 hq_d)) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (_ : ¬q ∣ P.q₁ s) (_ : q ≠ P.d),
      let S := R.modelStage
      let par := S.parallelogram
      let powers := R.modelStage_powers
      let A := (Over.pullback (integralBase R.model.K.val.toRingHom q)).obj S.principal.group
      let Uq := principalCartierUniformisation S.principal S.uniformisation q
      let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
        (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
        (powers.signedDivisor S.lattice par)
      ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
        (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
        (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := q))))) ⟶ A).left V)
        (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
        (_ : IsTaylorPoint (fun v ↦ atGeneric Uq.expMap (R.model.s_upper * v)) x)
        (_ : ‖(Matrix.of fun i j : P.Φ s ↦
          coeff (Finsupp.single j 1)
            (chartParam z (New.Parameters.embValRingToValRingCp (p := q)) x i)).det‖ = 1)
        (i₀ : (S.principal.model par).chart)
        (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q)) ≫
            ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom q)).counit.app S.principal.group).left)
          ((S.principal.model par).line.opens i₀))
        (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
          taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
            C_sc.basis 0 i₀))
        (W_X : P.Φ s → A.left.Opens)
        (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q))) (W_X τ))
        (gX : P.Φ s → PointFn A.left)
        (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
        ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x) := by
  obtain ⟨htan_m, hmt⟩ := exists_integral_and_primitiveMarkedTangentAt_of_dualLieChart
    R.modelStage R.modelStage_powers R.model.s_upper hw hdual heig
  have hinteg : R.modelStage.HasIntegralMarkedTangents (T := R.model) := fun j ↦ htan_m j
  have hcol (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      (∀ i τ : P.Φ s,
        ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) := by
    have hiff_m := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q R.model.K R.le_modelK R.model.s_upper
    have hiff_c := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q R.chartField R.le_chartField R.model.s_upper
    exact padicIntegral_and_primitiveColumns_of_jointStageRealization_of_markedTangents R
      (hiff_c.1.1 (hiff_m.1.2 (hmt q).1)) (hiff_c.2.1 (hiff_m.2.2 (hmt q).2))
  refine ⟨hinteg, fun q _ _ ↦ (hcol q).1, fun q _ _ ↦ (hcol q).2, fun q _ _ ↦ ?_,
    fun q _ _ hq_q1 hq_d ↦
      HasCMCartierBounds.of_jointStageRealization R hq_q1 hq_d (hcol q).1 (hcol q).2,
    fun q _ _ hq_q1 hq_d ↦
      exists_modelStage_goodPrimeData_of_jointStageRealization R hq_q1 hq_d (hcol q).1 (hcol q).2⟩
  have hiff_m := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q R.model.K R.le_modelK R.model.s_upper
  exact ⟨hiff_m.2.2 (hmt q).2, (hmt q).2⟩

/-- **Complete 2-way `↔` characterization on `ERH.JointStageRealization` at EVERY prime `p` (including
`p = 2` and ALL ramified primes!):** chart-free `IsIntegralMarkedTangentAt ∧ IsPrimitiveMarkedTangentAt`
on `R.chartStage` (equivalently `ERH.canonicalCMStage P s` or `R.modelStage`) holds if and only if
the linear Jacobian of `R.model.X` is `p`-adically integral and 1D column-primitive! -/
theorem isIntegral_and_primitiveMarkedTangentAt_iff_padicColumns_of_jointStageRealization
    (R : ERH.JointStageRealization P s) :
    (IsIntegralMarkedTangentAt R.chartStage R.model.s_upper p ∧
      IsPrimitiveMarkedTangentAt R.chartStage R.model.s_upper p) ↔
      ((∀ i τ : P.Φ s,
        ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1)) := by
  refine ⟨fun ⟨hi, hp⟩ ↦ padicIntegral_and_primitiveColumns_of_jointStageRealization_of_markedTangents R hi hp,
    fun ⟨htan, hprim⟩ ↦ ?_⟩
  let S := R.chartStage
  let U := principalCartierUniformisation S.principal S.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  obtain ⟨V, z, _, hz, hzero, x, hx, hchart_eq⟩ := exists_chartParam_eq_X_map_of_jointStageRealization R
  have h0V' : LandsIn (atGeneric U.expMap (R.model.s_upper * 0)) V := by
    rw [mul_zero, atGeneric_expMap_zero]; exact hzero.comp _
  have hderiv_eq (i τ : P.Φ s) :
      ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
        (atGeneric U.expMap (c • (Pi.single τ (R.model.s_upper τ) : P.Φ s → ℂ)))) 0) =
        ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i))) := by
    have hcoeff_eq : ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i))) =
        coeff (Finsupp.single τ 1) (chartParam z β x i) := by
      rw [hchart_eq i, coeff_map]; rfl
    have hline := (hx h0V').2 (PointFn.ofSection (z i)) (PointFn.isRegularOn_ofSection (z i)) (Pi.single τ 1)
    have hchart_c1 : coeff (Finsupp.single τ 1) (chartParam z β x i) =
        ιₚ (coeff (Finsupp.single τ 1) (PointFn.ofSection (z i) _ x)) := by
      dsimp only [chartParam]
      rw [map_sub, coeff_map, coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
    have hsmul_eq (c : ℂ) : R.model.s_upper * (c • (Pi.single τ 1 : P.Φ s → ℂ)) =
        c • (Pi.single τ (R.model.s_upper τ) : P.Φ s → ℂ) := by
      ext k; by_cases hkt : k = τ <;> simp [hkt, mul_comm]
    rw [hcoeff_eq, hchart_c1, coeff_single_one_eq_alongLine τ, hline]
    simp_rw [hsmul_eq]
    rw [coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  refine ⟨IsIntegralMarkedTangentAt.of_etaleChart_norm_le_one S R.model.s_upper p hzero z hz
      (fun τ j ↦ by rw [hderiv_eq j τ]; exact htan j τ),
    IsPrimitiveMarkedTangentAt.of_chart_norm_eq_one S R.model.s_upper p hzero z (fun τ ↦ ?_)⟩
  obtain ⟨i, hi⟩ := hprim τ
  exact ⟨i, by rw [hderiv_eq i τ]; exact hi⟩

/-- **Chart-free `M-TANGENT` → exact `DivisibilityAssembly.HasGoodPrimeMarkedStageData` on `R.modelStage`
(ZERO global `R.modelStage.HasIntegralMarkedTangents` required!):**
for ANY `R : ERH.JointStageRealization P s` and any good odd prime `p` (`¬ p ∣ P.q₁ s`, `p ≠ P.d`),
single-prime `IsIntegralMarkedTangentAt` + `IsPrimitiveMarkedTangentAt` on `R.chartStage` directly
construct the complete `HasGoodPrimeMarkedStageData` witness on Wave-33 `R.modelStage`! -/
theorem exists_modelStage_goodPrimeData_of_jointStageRealization_primitiveAxes
    (R : ERH.JointStageRealization P s) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hinteg_at : IsIntegralMarkedTangentAt R.chartStage R.model.s_upper p)
    (hprim_axis : IsPrimitiveMarkedTangentAt R.chartStage R.model.s_upper p) :
    let S := R.modelStage
    let par := S.parallelogram
    let powers := R.modelStage_powers
    let A := (Over.pullback (integralBase R.model.K.val.toRingHom p)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation p
    let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
      (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
      (powers.signedDivisor S.lattice par)
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
      (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
      (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left V)
      (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (_ : IsTaylorPoint (fun w ↦ atGeneric U.expMap (R.model.s_upper * w)) x)
      (_ : ‖(Matrix.of fun i j : P.Φ s ↦
        coeff (Finsupp.single j 1)
          (chartParam z (New.Parameters.embValRingToValRingCp (p := p)) x i)).det‖ = 1)
      (i₀ : (S.principal.model par).chart)
      (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p)) ≫
          ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom p)).counit.app S.principal.group).left)
        ((S.principal.model par).line.opens i₀))
      (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
        taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
          C_sc.basis 0 i₀))
      (W_X : P.Φ s → A.left.Opens)
      (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := p))) (W_X τ))
      (gX : P.Φ s → PointFn A.left)
      (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
      ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x := by
  obtain ⟨htan, hprim⟩ :=
    padicIntegral_and_primitiveColumns_of_jointStageRealization_of_markedTangents R hinteg_at hprim_axis
  exact exists_modelStage_goodPrimeData_of_jointStageRealization R hp_q1 hp_d htan hprim

/-- **Direct `ERH.HasPrimitiveMarkedAxes` → global `D2` + all-prime `M-TANGENT` (incl. `q = 2` and
`q = P.d` and ALL ramified primes!):** zero unpacking required. -/
theorem exists_integral_and_primitiveMarkedTangentAt_of_hasPrimitiveMarkedAxes
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (t : P.Φ s → ℂ)
    (hprim : ERH.HasPrimitiveMarkedAxes S t) :
    (∀ j : P.Φ s × Unit,
      let v := (Pi.single j (t j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (New.Arakelov.intDualBase K) ⟶ S.principal.group,
        New.Arakelov.IsIntegralTangent S.principal.group x ∧
        New.IsJet (fun a ↦ (S.chart.expMap a).left) 0 (LinearMap.applyₗ v)
          (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left)) ∧
    ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      IsIntegralMarkedTangentAt S t q ∧ IsPrimitiveMarkedTangentAt S t q := by
  obtain ⟨_, _, _, hw, hdual, heig⟩ := hprim
  exact exists_integral_and_primitiveMarkedTangentAt_of_dualLieChart S powers t hw hdual heig

/-- **Direct ONE-SCALE `ERH.HasPrimitiveMarkedAxes` on `R.modelStage` → ALL SIX simultaneously
(`D2`, all-prime `q`-adic entry integrality & 1D column primitivity incl. `q = 2` and `q = P.d`,
all-prime `M-TANGENT`, ALL good-prime `C/END-12..15` `HasCMCartierBounds`, AND the exact
`DivisibilityAssembly.HasGoodPrimeMarkedStageData` witness on Wave-33 `R.modelStage`!):** -/
theorem exists_modelStage_goodPrimeData_of_jointStageRealization_of_hasPrimitiveMarkedAxes
    (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper) :
    R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (i τ : P.Φ s),
      ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) R.model.s_upper q ∧
      IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper q) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (hq_q1 : ¬q ∣ P.q₁ s) (hq_d : q ≠ P.d),
      R.model.HasCMCartierBounds
        (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq_q1 hq_d)) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (_ : ¬q ∣ P.q₁ s) (_ : q ≠ P.d),
      let S := R.modelStage
      let par := S.parallelogram
      let powers := R.modelStage_powers
      let A := (Over.pullback (integralBase R.model.K.val.toRingHom q)).obj S.principal.group
      let Uq := principalCartierUniformisation S.principal S.uniformisation q
      let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
        (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
        (powers.signedDivisor S.lattice par)
      ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
        (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
        (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := q))))) ⟶ A).left V)
        (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
        (_ : IsTaylorPoint (fun v ↦ atGeneric Uq.expMap (R.model.s_upper * v)) x)
        (_ : ‖(Matrix.of fun i j : P.Φ s ↦
          coeff (Finsupp.single j 1)
            (chartParam z (New.Parameters.embValRingToValRingCp (p := q)) x i)).det‖ = 1)
        (i₀ : (S.principal.model par).chart)
        (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q)) ≫
            ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom q)).counit.app S.principal.group).left)
          ((S.principal.model par).line.opens i₀))
        (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
          taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
            C_sc.basis 0 i₀))
        (W_X : P.Φ s → A.left.Opens)
        (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q))) (W_X τ))
        (gX : P.Φ s → PointFn A.left)
        (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
        ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x) := by
  obtain ⟨_, _, _, hw, hdual, heig⟩ := hprim
  exact exists_modelStage_goodPrimeData_of_jointStageRealization_of_dualLieChart R hw hdual heig

/-- **Direct ONE-SCALE `ERH.HasPrimitiveMarkedAxes` on `R.chartStage` → ALL SIX simultaneously:**
transports `hprim` automatically from `R.chartStage` to `R.modelStage` via
`ERH.HasPrimitiveMarkedAxes.of_canonicalCMStageOver_le`! -/
theorem exists_modelStage_goodPrimeData_of_jointStageRealization_of_chartStage_hasPrimitiveMarkedAxes
    (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper) :
    R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (i τ : P.Φ s),
      ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) R.model.s_upper q ∧
      IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper q) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (hq_q1 : ¬q ∣ P.q₁ s) (hq_d : q ≠ P.d),
      R.model.HasCMCartierBounds
        (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq_q1 hq_d)) ∧
    (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (_ : ¬q ∣ P.q₁ s) (_ : q ≠ P.d),
      let S := R.modelStage
      let par := S.parallelogram
      let powers := R.modelStage_powers
      let A := (Over.pullback (integralBase R.model.K.val.toRingHom q)).obj S.principal.group
      let Uq := principalCartierUniformisation S.principal S.uniformisation q
      let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
        (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
        (powers.signedDivisor S.lattice par)
      ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
        (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
        (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := q))))) ⟶ A).left V)
        (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
        (_ : IsTaylorPoint (fun v ↦ atGeneric Uq.expMap (R.model.s_upper * v)) x)
        (_ : ‖(Matrix.of fun i j : P.Φ s ↦
          coeff (Finsupp.single j 1)
            (chartParam z (New.Parameters.embValRingToValRingCp (p := q)) x i)).det‖ = 1)
        (i₀ : (S.principal.model par).chart)
        (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q)) ≫
            ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom q)).counit.app S.principal.group).left)
          ((S.principal.model par).line.opens i₀))
        (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
          taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
            C_sc.basis 0 i₀))
        (W_X : P.Φ s → A.left.Opens)
        (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q))) (W_X τ))
        (gX : P.Φ s → PointFn A.left)
        (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
        ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x) :=
  exists_modelStage_goodPrimeData_of_jointStageRealization_of_hasPrimitiveMarkedAxes R
    (ERH.HasPrimitiveMarkedAxes.of_canonicalCMStageOver_le R.le_chartField R.chartField_le_modelK hprim)

/-- **Direct ONE-SCALE `ERH.HasPrimitiveMarkedAxes` → `R.model.HasCMCartierBounds` (`C/END-12..15`):** -/
theorem HasCMCartierBounds.of_jointStageRealization_of_hasPrimitiveMarkedAxes
    (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    R.model.HasCMCartierBounds (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) :=
  (exists_modelStage_goodPrimeData_of_jointStageRealization_of_hasPrimitiveMarkedAxes R hprim).2.2.2.2.1 p hp_q1 hp_d

/-- **Direct ONE-SCALE `ERH.HasPrimitiveMarkedAxes` → `cmField_inputs` (`C/END-12..15`):** -/
theorem HasCMCartierBounds.cmField_inputs_of_jointStageRealization_of_hasPrimitiveMarkedAxes
    (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper)
    (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    ‖ιₚ (R.model.K.val (constantCoeff R.model.U))‖ ≤ 1 ∧
      ∃ G_pat : ERH.CMFieldPatternInputs (P.E s) p
          (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
          (ERH.three_le_of_not_dvd_q₁ P hp_q1)
          (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm
            ((ERH.thetaModelNormU P R.model).map (ιₚ.comp R.model.K.val.toRingHom))),
        ∀ τ : P.Φ s,
          ((R.model.X τ).map (ιₚ.comp R.model.K.val.toRingHom)).rescale
            (fun τ' : P.Φ s ↦ (G_pat.t τ' : ℂ_[p])) ∈ New.seriesToCp.range :=
  (HasCMCartierBounds.of_jointStageRealization_of_hasPrimitiveMarkedAxes R hprim hp_q1 hp_d).cmField_inputs
    (ERH.three_le_of_not_dvd_q₁ P hp_q1)

/-! ## §12. ZERO-`W₀` End-to-End `C-DIV-GOOD` + `D2` + All-Prime `M-TANGENT` on `ERH.canonicalCMStageOver`

Consumes `carbon-22`'s newly landed unconditional `ERH.canonicalCMStageOver_exists_affineOriginOpen`
(`JointStageNormalization.lean:2371`), `carbon-17`'s `CanonicalStageChart` (`exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis`,
`exists_global_affine_etale_originChart`, `exists_integral_tangentMatrix_of_free_lieLattice`), and our
§§9–11 engines to eliminate `(W₀, hW₀, h0_W₀)` completely: from **ONLY `L : ERH.JointStageSplitLevelData P s C`**,
constructs `R : ERH.JointStageRealization P s` together with **ALL SIX** simultaneously (`D2`
`HasIntegralMarkedTangents`, all-prime entry integrality, all-prime 1D column primitivity, all-prime
`M-TANGENT` on both `ERH.canonicalCMStage P s` and `R.modelStage`, ALL good-prime `C/END-12..15`
`HasCMCartierBounds`, and the exact `DivisibilityAssembly.HasGoodPrimeMarkedStageData` witness on
Wave-33 `R.modelStage`)! -/

/-- **ZERO-`W₀` End-to-End `C-DIV-GOOD` + `D2` + All-Prime `M-TANGENT` Integration Theorem:**
eliminates `(W₀, hW₀, h0_W₀)` completely via `ERH.canonicalCMStageOver_exists_affineOriginOpen`!
Unconditionally constructs `(K₀, hK₀, s_upper)` and, for EVERY finite extension `K ≥ K₀`,
constructs `C : ERH.JointStageChartData P s` (`C.chartField = K`, `C.s_upper = s_upper`) and
`T : ERH.JointStageTangentData P s C` with ZERO geometric premises — such that from **ONLY
`L : ERH.JointStageSplitLevelData P s C`**, there exists `R : ERH.JointStageRealization P s`
carrying ALL SIX simultaneously (ZERO `W₀`, ZERO `M-TANGENT`, ZERO `hprim`, ZERO `h_eig`, ZERO
`htan`, ZERO `hdet`, ZERO `[HasProjEmbedding]`, ZERO `HasIntegralMarkedTangents`)! -/
theorem exists_jointStageRealization_with_goodPrimeData (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (_ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (_ : K₀ ≤ K),
        ∃ C : ERH.JointStageChartData P s,
          C.chartField = K ∧
          C.s_upper = s_upper ∧
          ERH.JointStageTangentData P s C ∧
          (ERH.JointStageSplitLevelData P s C →
            ∃ R : ERH.JointStageRealization P s,
              R.chartField = K ∧
              R.model.a = C.principalScalar ∧
              R.model.s_upper = s_upper ∧
              R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
              (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (i τ : P.Φ s),
                ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
              (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (τ : P.Φ s),
                ∃ i : P.Φ s, ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) ∧
              (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
                IsPrimitiveMarkedTangentAt (ERH.canonicalCMStage P s) R.model.s_upper q ∧
                IsPrimitiveMarkedTangentAt R.modelStage R.model.s_upper q) ∧
              (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (hq_q1 : ¬q ∣ P.q₁ s) (hq_d : q ≠ P.d),
                R.model.HasCMCartierBounds
                  (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hq_q1 hq_d)) ∧
              (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (_ : ¬q ∣ P.q₁ s) (_ : q ≠ P.d),
                let S := R.modelStage
                let par := S.parallelogram
                let powers := R.modelStage_powers
                let A := (Over.pullback (integralBase R.model.K.val.toRingHom q)).obj S.principal.group
                let Uq := principalCartierUniformisation S.principal S.uniformisation q
                let C_sc := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := R.model.K.val.toRingHom)
                  (M := S.principal.model par) S.uniformisation S.lattice S.principal.isSection
                  (powers.signedDivisor S.lattice par)
                ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left, V))
                  (_ : IsAffineOpen V) (_ : IsEtaleChart A.hom V z)
                  (_ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := q))))) ⟶ A).left V)
                  (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
                  (_ : IsTaylorPoint (fun v ↦ atGeneric Uq.expMap (R.model.s_upper * v)) x)
                  (_ : ‖(Matrix.of fun i j : P.Φ s ↦
                    coeff (Finsupp.single j 1)
                      (chartParam z (New.Parameters.embValRingToValRingCp (p := q)) x i)).det‖ = 1)
                  (i₀ : (S.principal.model par).chart)
                  (_ : LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q)) ≫
                      ((Over.mapPullbackAdj (integralBase R.model.K.val.toRingHom q)).counit.app S.principal.group).left)
                    ((S.principal.model par).line.opens i₀))
                  (_ : ∀ v, alongLine v (R.model.U.map R.model.K.val.toRingHom) =
                    taylorAtZero (fun c : ℂ ↦ C_sc.basis (fun j ↦ c * (R.model.s_upper j.1 * v j.1)) i₀ /
                      C_sc.basis 0 i₀))
                  (W_X : P.Φ s → A.left.Opens)
                  (_ : ∀ τ, LandsIn (integralZero (A := A) (New.Parameters.embValRingToValRingCp (p := q))) (W_X τ))
                  (gX : P.Φ s → PointFn A.left)
                  (_ : ∀ τ, (gX τ).IsRegularOn (W_X τ)),
                  ∀ τ, (R.model.X τ).map R.model.K.val.toRingHom = gX τ _ x)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, hK₀_rF, hfree⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K ↦ ?_⟩
  let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
  let i₀ := ERH.canonicalCMStageOver_originIdx P s K (hK₀.trans hK₀K)
  have h0_i₀ := ERH.canonicalCMStageOver_originIdx_landsIn P s K (hK₀.trans hK₀K)
  obtain ⟨W₀, hW₀, -, h0_W₀⟩ := ERH.canonicalCMStageOver_exists_affineOriginOpen P s K (hK₀.trans hK₀K)
  obtain ⟨V_e, z_e, t_e, b_lat, c_eig, ht_e, hc_eig_ne, hs_eq, hz_e, hder_e, hc_eig_iff⟩ := hfree K hK₀K
  obtain ⟨V, z, hV, hV_le, hz, h0_V⟩ :=
    G.exists_global_affine_etale_originChart (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e hz_e b_lat c_eig hc_eig_ne hc_eig_iff i₀ h0_i₀ W₀ hW₀ h0_W₀
  have hs_fun : s_upper = fun τ ↦ K.val (c_eig τ) * t_e τ := funext hs_eq
  obtain ⟨M_tan, hM_det_ne, hM_deriv, -⟩ :=
    G.exists_integral_tangentMatrix_of_free_lieLattice (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e t_e ht_e hz_e hder_e b_lat c_eig hc_eig_ne hc_eig_iff V z hz h0_V
  have h_tan (τ j : P.Φ s) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K := by
    rw [hs_fun, hM_deriv τ j]
    exact (algebraMap (𝓞 K) K (M_tan j τ)).2
  have h_rF_K (ρ : InfinitePlace k) : P.hostEmb ρ P.rF ∈ K := hK₀K (hK₀_rF ρ)
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀, hX₀_reads, hX₀_lin_eq⟩ :=
    G.exists_descended_U₀_and_X₀_of_firstOrderTangent s_upper i₀ hV hV_le z hz (h0_V.comp _)
      h_tan h_rF_K
  have hX₀_coeff (τ τ' : P.Φ s) :
      coeff (Finsupp.single τ' 1) (X₀ τ) = algebraMap (𝓞 K) K (M_tan τ τ') := by
    apply K.val.injective
    change K.val (coeff (Finsupp.single τ' 1) (X₀ τ)) = K.val (algebraMap (𝓞 K) K (M_tan τ τ'))
    rw [hX₀_lin_eq τ τ', hs_fun, hM_deriv τ' τ]
  have hX_mat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)) =
      M_tan.map (algebraMap (𝓞 K) K) :=
    Matrix.ext fun τ τ' ↦ hX₀_coeff τ τ'
  have hX_det_eq : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det =
      algebraMap (𝓞 K) K M_tan.det := by
    rw [hX_mat]
    exact (RingHom.map_det (algebraMap (𝓞 K) K) M_tan).symm
  have hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    rw [hX_det_eq]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hM_det_ne)
  let C : ERH.JointStageChartData P s :=
    { chartField := K
      chartField_nf := inferInstance
      le_chartField := hK₀.trans hK₀K
      s_upper := s_upper
      hs_upper := hs_upper
      i₀ := i₀
      V := V
      hV := hV
      hV_le := hV_le
      z := z
      hz := hz
      h0_V := h0_V
      U₀ := U₀
      hU₀_one := hU₀_one
      hU₀_reads := hU₀_reads
      X₀ := X₀
      hX₀ := hX₀
      hX_lin := hX_lin
      hX₀_reads := hX₀_reads }
  have hT : ERH.JointStageTangentData P s C := ⟨fun q _ _ _ τ τ' ↦ by
    change ‖ιₚ (p := q) (K.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1
    rw [hX₀_coeff τ τ']
    exact New.norm_ringOfIntegers_le (ιₚ (p := q).comp K.val.toRingHom) (M_tan τ τ')⟩
  refine ⟨C, rfl, rfl, hT, fun hL ↦ ?_⟩
  obtain ⟨R, selected⟩ := ERH.JointStageRealization.exists_ofFactory C hT hL
  obtain ⟨hRa, hRs, _, _⟩ := selected.readings
  have hRK := selected.chartField_eq
  have hK₀R : K₀ ≤ R.model.K :=
    hK₀K.trans (by change C.chartField ≤ R.model.K; rw [← hRK]; exact R.chartField_le_modelK)
  obtain ⟨V_e', z_e', t_e', _, c_eig', ht_e', hc_eig', hs_eq', hz_e', hder_e', heig_e'⟩ :=
    hfree R.model.K hK₀R
  obtain ⟨htan_m, hprim_m⟩ := exists_integral_and_primitiveMarkedTangentAt_of_eigenLieChart
    R.modelStage R.modelStage_powers R.model.s_upper hz_e' ht_e' hc_eig'
    (fun τ ↦ hRs.symm ▸ hs_eq' τ) hder_e' heig_e'
  have hinteg : R.modelStage.HasIntegralMarkedTangents (T := R.model) := fun j ↦ htan_m j
  have hcol (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      (∀ i τ : P.Φ s,
        ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
      (∀ τ : P.Φ s, ∃ i : P.Φ s,
        ‖ιₚ (p := q) (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) := by
    have hint_m : IsIntegralMarkedTangentAt R.modelStage R.model.s_upper q :=
      isIntegralMarkedTangentAt_of_integralJets R.modelStage R.model.s_upper htan_m q
    have hiff_m := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q R.model.K R.le_modelK R.model.s_upper
    have hiff_c := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q R.chartField R.le_chartField R.model.s_upper
    exact padicIntegral_and_primitiveColumns_of_jointStageRealization_of_markedTangents R
      (hiff_c.1.1 (hiff_m.1.2 hint_m)) (hiff_c.2.1 (hiff_m.2.2 (hprim_m q)))
  refine ⟨R, hRK, hRa, hRs, hinteg, fun q _ _ ↦ (hcol q).1, fun q _ _ ↦ (hcol q).2, fun q _ _ ↦ ?_,
    fun q _ _ hq_q1 hq_d ↦ HasCMCartierBounds.of_jointStageRealization R hq_q1 hq_d (hcol q).1 (hcol q).2,
    fun q _ _ hq_q1 hq_d ↦ exists_modelStage_goodPrimeData_of_jointStageRealization R hq_q1 hq_d (hcol q).1 (hcol q).2⟩
  have hiff_m := isPrimitiveMarkedTangentAt_canonicalCMStage_iff_over P s q R.model.K R.le_modelK R.model.s_upper
  exact ⟨hiff_m.2.2 (hprim_m q), hprim_m q⟩

end ERH.ThetaModel
