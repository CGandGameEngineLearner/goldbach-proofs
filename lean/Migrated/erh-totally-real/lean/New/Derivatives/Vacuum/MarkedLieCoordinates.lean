import Lib.Weil.DualPair.GaloisLawTo
import New.Derivatives.Vacuum.MarkedFormalTangent

/-! # First-order parameters of the conjugate CM chart -/

noncomputable section
open New NumberField CategoryTheory AlgebraicGeometry CommRingCat PowerSeries
open scoped Classical

namespace ERH.VacuumDescent.FormalRay
private abbrev R := PowerSeries ℂ

private def atZero : Trunc 2 →+* ℂ :=
  Ideal.Quotient.lift _ constantCoeff fun a ha ↦ by
    simpa only [coeff_zero_eq_constantCoeff_apply] using (mk_zero.mp (show trunc 2 a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha)) 0 (by decide)

private instance : IsSqZeroExt (ofHom atZero) where
  coe_surjective x := ⟨trunc 2 (C x), constantCoeff_C _⟩
  mul_eq_zero := by
    intro a b ha hb
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change constantCoeff a = 0 at ha
    change constantCoeff b = 0 at hb
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [pow_two]
    exact mul_dvd_mul (X_dvd_iff.mpr ha) (X_dvd_iff.mpr hb)

/-- In étale coordinates a ray through a given point is determined modulo
`X²` by the first coefficients of the coordinate functions. -/
theorem first_eq_of_etale {S Y : Scheme.{0}} {f : Y ⟶ S} {I : Type} {U : Y.Opens}
    {z : I → Γ(Y,U)} (hU : IsEtaleChart f U z) {a b : Spec (of R) ⟶ Y}
    (hbase : a ≫ f = b ≫ f) (centre : specMap constantCoeff ≫ a = specMap constantCoeff ≫ b)
    (ha : LandsIn a U) (hb : LandsIn b U)
    (first : ∀ i, coeff 1 (PointFn.ofSection (z i) _ a) = coeff 1 (PointFn.ofSection (z i) _ b)) :
    specMap (trunc 2) ≫ a = specMap (trunc 2) ≫ b := by
  let A := specMap (trunc 2) ≫ a
  let B := specMap (trunc 2) ≫ b
  let x := specMap constantCoeff ≫ a
  let T := A ≫ f
  have at_zero : specMap atZero ≫ specMap (trunc 2) = specMap constantCoeff := by
    rw [← Spec.map_comp]; rfl
  have ra : specMap atZero ≫ A = x := by dsimp only [A,x]; rw [← Category.assoc, at_zero]
  have rb : specMap atZero ≫ B = x := by dsimp only [B,x]; rw [← Category.assoc, at_zero, centre]
  let l (i : I) := PointFn.ofSection (z i) _ A
  have lift := hU (ψ := ofHom atZero) (t := T) x l (ha.comp _)
    (by rw [← ra]; exact Category.assoc ..) (funext fun i ↦
      ((PointFn.isRegularOn_ofSection (z i) (ofHom atZero) A (ha.comp _)).symm.trans
        (congrArg (PointFn.ofSection (z i) _) ra)))
  have lB (i : I) : PointFn.ofSection (z i) _ B = l i := by
    dsimp only [l,A,B]
    rw [PointFn.isRegularOn_ofSection _ (ofHom (trunc 2)) b hb,
      PointFn.isRegularOn_ofSection _ (ofHom (trunc 2)) a ha]
    change trunc 2 _ = trunc 2 _
    rw [← sub_eq_zero, ← map_sub, mk_zero]
    intro j hj
    rw [map_sub, sub_eq_zero]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
      have h := congrArg (PointFn.ofSection (z i) _) centre
      rw [PointFn.isRegularOn_ofSection (z i) (ofHom constantCoeff) a ha,
        PointFn.isRegularOn_ofSection (z i) (ofHom constantCoeff) b hb] at h
      exact h.symm
    · exact (first i).symm
  let a' : Over.mk T ⟶ Over.mk f := Over.homMk A rfl
  let b' : Over.mk T ⟶ Over.mk f := Over.homMk B (by change (specMap (trunc 2) ≫ b) ≫ f = (specMap (trunc 2) ≫ a) ≫ f; simp only [Category.assoc, hbase])
  exact congrArg CommaMorphism.left (lift.unique (y₁ := a') ⟨ra,rfl⟩ (y₂ := b') ⟨rb,funext lB⟩)

end ERH.VacuumDescent.FormalRay

namespace ERH.VacuumDescent.CubicalFibreModel

open Over OverMorphism TrivSqZeroExt PointFn Matrix

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
local notation "V" => InfinitePlace E × Unit → ℂ

private theorem signedCharts_point_zero {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (of (𝓞 L)))}
    (C : SignedCharts σ N F) : C.point 0 = complexBase σ ≫ N.origin := by
  let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

/-- Differentials of algebraic local coordinates read in the signed analytic chart. -/
def SignedCharts.coordinateDeriv (C : SignedCharts ι M E) {I : Type} {U : M.X.Opens}
    (z : I → Γ(M.X,U)) : V →ₗ[ℂ] I → ℂ :=
  LinearMap.pi fun j ↦ (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (C.point w)) 0).toLinearMap

/-- In an immersive CM chart the derivative is an isomorphism onto the chosen
Lie coordinates; the CM action is represented by the algebraic Lie matrices. -/
theorem SignedCharts.exists_coordinateEquiv (C : SignedCharts ι M E)
    (imm : IsHolomorphicImmersionAt C.point 0) {O : Type} [Ring O] [ModuleObj O M.group]
    {A : O → V →L[ℂ] V} (hA : ∀ a w, C.expMap (A a w) = a • C.expMap w)
    {J : Type} [Fintype J] (hd : Module.finrank ℂ V = Fintype.card J) {U : M.X.Opens}
    {z : J → Γ(M.X,U)} {m : O → Matrix J J ℂ}
    (chart : IsLieChart M.group (complexBase ι) U z m) :
    ∃ D : V ≃ₗ[ℂ] J → ℂ, (∀ w, D w = C.coordinateDeriv z w) ∧
      ∀ a w, D (A a w) = m a *ᵥ D w := by
  let T := TrivSqZeroExt ℂ ℂ
  let base := specMap (algebraMap ℂ T) ≫ complexBase ι
  choose t ht using (fun w : V ↦ imm.1.exists_isJet (M := ℂ) (.applyₗ w))
  have hb (w) : t w ≫ M.group.hom = base := by
    exact (ht w).comp_base_eq (fun w ↦ (C.expMap w).w)
  let y (w) : Over.mk base ⟶ M.group := Over.homMk (t w) (hb w)
  have hc := chart.2 (t := complexBase ι) (φ := 𝟙 _) (by simp)
  have hU : LandsIn (C.point 0) U := by simpa only [SignedCharts.point, map_zero] using hc.1
  have hi (w) : IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) (y w) := by
    apply Over.OverMorphism.ext
    change specMap (fstHom ℂ ℂ ℂ).toRingHom ≫ t w = _
    rw [(ht w).fst_comp]
    simp [SignedCharts.point, Hom.zero_def, base, ← Spec.map_comp_assoc, ← ofHom_comp, specMap]
  have hC := chart.2 (t := base) (φ := ofHom (algebraMap ℂ T)) rfl
  have rd (w) : tangentCoords z (y w) = inr ∘ C.coordinateDeriv z w := by
    funext i
    change PointFn.ofSection (z i) _ (t w) - PointFn.ofSection (z i) _ (0 : Over.mk base ⟶ M.group).left = _
    rw [((ht w) U (z i) hU).2]
    have he : (0 : Over.mk base ⟶ M.group).left = specMap (algebraMap ℂ T) ≫ C.point 0 := by
      rw [signedCharts_point_zero C]; exact Category.assoc ..
    rw [he, PointFn.isRegularOn_ofSection _ _ _ hU]
    simp [T, algebraMap_eq_inl, add_sub_cancel_left, SignedCharts.coordinateDeriv]
  have inj : Function.Injective (C.coordinateDeriv z) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ imm.2 w ?_
    have hzero := chart.1.eq_zero_of_tangentCoords_eq_zero hC.1 (hi w) (by simp [rd, hw])
    have eqt : t w = specMap (algebraMap ℂ T) ≫ C.point 0 := by
      rw [signedCharts_point_zero C]
      exact (congrArg CommaMorphism.left hzero).trans (Category.assoc ..)
    have jet := ht w
    rw [eqt] at jet
    exact jet
  let D := (C.coordinateDeriv z).linearEquivOfInjective inj (by simpa using hd)
  refine ⟨D, fun _ ↦ rfl, fun a w ↦ ?_⟩
  have he : y (A a w) = a • y w := by
    have htA : IsJet (M := ℂ) C.point (A a 0) (.applyₗ (A a w)) (t (A a w)) := by simpa using ht (A a w)
    have hcomp := (isJet_comp_iff (A a).hasFDerivAt (C.holomorphic (A a 0))).mpr htA
    apply Over.OverMorphism.ext
    apply hcomp.unique
    have hfun : (fun v ↦ C.point (A a v)) = (C.point · ≫ (a • 𝟙 M.group).left) := by
      funext v
      simp [SignedCharts.point, hA, ← Over.comp_left, ModuleObj.comp_smul]
    rw [hfun]
    have h := (ht w).comp_hom (a • 𝟙 M.group).left
    change IsJet _ _ _ (y w ≫ (a • 𝟙 M.group)).left at h
    simpa only [ModuleObj.comp_smul, Category.comp_id] using h
  have act := (hC.2 (hi w)).1 a
  change C.coordinateDeriv z (A a w) = m a *ᵥ C.coordinateDeriv z w
  simpa [T, rd, Matrix.mulVec_eq_sum, snd_sum, ← map_smul, ← he, funext_iff, algebraMap_eq_inl] using
    congrArg (fun v ↦ snd ∘ v) act

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent.FormalRay
open Matrix

/-- A semilinear change between two multiplicity-one systems of Lie
coordinates is diagonal on the transported characters, with nonzero entries. -/
theorem exists_conjugate_scales {I J B O : Type} [Fintype I] [Fintype B]
    (σ : ℂ ≃+* ℂ) (e : I ≃ J) (χ : O → I → ℂ) (χ' : O → J → ℂ)
    (separate : ∀ i j, e i ≠ j → ∃ a, σ (χ a i) ≠ χ' a j)
    (D : (I → ℂ) ≃ₗ[ℂ] B → ℂ) (D' : (J → ℂ) ≃ₗ[ℂ] B → ℂ)
    (m : O → Matrix B B ℂ)
    (act : ∀ a v, D (χ a * v) = m a *ᵥ D v)
    (act' : ∀ a v, D' (χ' a * v) = (m a).map σ *ᵥ D' v) :
    ∃ c : I → ℂ, (∀ i, c i ≠ 0) ∧
      ∀ v : I → ℂ, D' (fun j ↦ σ (v (e.symm j)) * c (e.symm j)) = σ ∘ D v := by
  classical
  let T : (I → ℂ) →+ (J → ℂ) := D'.symm.toLinearMap.toAddMonoidHom.comp
    ((AddMonoidHom.pi fun i : B ↦ σ.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)).comp
      D.toLinearMap.toAddMonoidHom)
  have applyT (v) : D' (T v) = σ ∘ D v := D'.apply_symm_apply _
  have smulT (a : ℂ) (v : I → ℂ) : T (a • v) = σ a • T v := by
    apply D'.injective
    ext j
    simp [applyT, map_smul]
  have acts (a : O) (v : I → ℂ) : T (χ a * v) = χ' a * T v := by
    apply D'.injective
    rw [act', applyT, applyT, act]
    ext j
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  let u (i : I) : I → ℂ := Pi.single i 1
  have off (i j) (h : e i ≠ j) : T (u i) j = 0 := by
    obtain ⟨a,ha⟩ := separate i j h
    have ei : χ a * u i = χ a i • u i := by
      ext k
      by_cases he : k = i <;> simp [u, he]
    have eqn := congrFun (acts a (u i)) j
    rw [ei, smulT] at eqn
    exact (mul_eq_zero.mp (show (σ (χ a i) - χ' a j) * T (u i) j = 0 by
      rw [sub_mul, sub_eq_zero]; exact eqn)).resolve_left (sub_ne_zero.mpr ha)
  refine ⟨fun i ↦ T (u i) (e i), fun i h ↦ ?_, fun v ↦ ?_⟩
  · have zero : T (u i) = 0 := by
      ext j
      by_cases hj : e i = j
      · exact hj ▸ h
      · exact off i j hj
    have hD := applyT (u i)
    rw [zero, map_zero] at hD
    have hu : u i = 0 := D.injective (by
      rw [map_zero]
      ext j
      exact σ.injective (by simpa using (congrFun hD j).symm))
    simpa [u] using congrFun hu i
  · rw [← applyT]
    congr 1
    ext j
    have he := congrArg (fun z ↦ T z j) (pi_eq_sum_univ' v)
    rw [map_sum, Finset.sum_apply] at he
    rw [he]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp [smulT, u]
    · intro i _ hi
      rw [smulT]
      change σ (v i) * T (u i) j = 0
      rw [off i j (fun h ↦ hi ((e.eq_symm_apply).mpr h)), mul_zero]
    · simp

end ERH.VacuumDescent.FormalRay

namespace ERH.VacuumDescent.CubicalFibreModel
open PointFn
variable {K E E' : Type} [Field K] [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
local notation "V" => InfinitePlace E × Unit → ℂ

private theorem SignedCharts.first_linearRay (C : SignedCharts ι M E)
    {I : Type} {U : M.X.Opens} (z : I → Γ(M.X,U)) (hU : LandsIn (C.point 0) U)
    (v : V) {t} (ht : IsTaylorArc (fun c : ℂ ↦ C.point (c • v)) t) (i : I) :
    coeff 1 (PointFn.ofSection (z i) _ t) = C.coordinateDeriv z v i := by
  let f (w : V) := PointFn.ofSection (z i) _ (C.point w)
  let g := ContinuousLinearMap.toSpanSingleton ℂ v
  have hf : AnalyticAt ℂ f 0 := ((C.holomorphic 0) (isRegularOn_ofSection (z i)) hU).2
  have hf' : HasFDerivAt f (fderiv ℂ f 0) (g 0) := by simpa using hf.differentiableAt.hasFDerivAt
  have der := hf'.comp_hasDerivAt (x := 0) g.hasDerivAt
  rw [(ht _ _ (isRegularOn_ofSection (z i)) (by simpa using hU)).2, coeff_taylorAtZero]
  simpa [SignedCharts.coordinateDeriv, g, f, Function.comp_def] using der.deriv

/-- The finite vector of first derivatives in one étale chart gives the
conjugation test for the complete first neighbourhood of the origin. -/
theorem SignedCharts.first_eq_of_coordinateDeriv (C : SignedCharts ι M E) (σ : ℂ →+* ℂ)
    (D : SignedCharts (σ.comp ι) M E') {I : Type} {U : M.X.Opens} {z : I → Γ(M.X,U)}
    (chart : IsEtaleChart M.group.hom U z) (hU : LandsIn (C.point 0) U)
    (w : V) (v : InfinitePlace E' × Unit → ℂ)
    (hD : σ ∘ C.coordinateDeriv z w = D.coordinateDeriv z v) {t u}
    (ht : IsTaylorArc (fun c : ℂ ↦ C.point (c • w)) t)
    (hu : IsTaylorArc (fun c : ℂ ↦ D.point (c • v)) u) :
    specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ) ≫ t = specMap (FormalRay.trunc 2) ≫ u := by
  let F := specMap (PowerSeries.map σ)
  have base : specMap σ ≫ complexBase ι = complexBase (σ.comp ι) := (Spec.map_comp _ _).symm
  have origin : specMap σ ≫ C.point 0 = D.point 0 := by
    rw [signedCharts_point_zero C, signedCharts_point_zero D, ← Category.assoc, base]
  have hU' := origin ▸ hU.comp (specMap σ)
  have htU := (ht _ _ (isRegularOn_ofSection 0) (by simpa using hU)).1
  have huU := (hu _ _ (isRegularOn_ofSection 0) (by simpa using hU')).1
  apply FormalRay.first_eq_of_etale chart _ _ (htU.comp F) huU
  · intro i
    rw [isRegularOn_ofSection _ _ _ htU]
    change coeff 1 (PowerSeries.map σ _) = _
    rw [coeff_map, C.first_linearRay z hU w ht i, D.first_linearRay z hU' v hu i]
    exact congrFun hD i
  · rw [Category.assoc, C.ray_base ht, D.ray_base hu, ← Category.assoc]
    have mapC : F ≫ specMap (PowerSeries.C (R := ℂ)) =
        specMap (PowerSeries.C (R := ℂ)) ≫ specMap σ := by
      rw [show F ≫ _ = _ from (Spec.map_comp _ _).symm, ← Spec.map_comp]
      apply congrArg Spec.map
      ext x n
      exact congrArg (coeff n) (PowerSeries.map_C σ x)
    rw [mapC, Category.assoc, base]
  · have map0 : specMap (constantCoeff (R := ℂ)) ≫ F = specMap σ ≫ specMap constantCoeff := by
      rw [show _ ≫ F = _ from (Spec.map_comp _ _).symm, ← Spec.map_comp]
      apply congrArg Spec.map
      ext x
      change constantCoeff (PowerSeries.map σ x) = σ (constantCoeff x)
      simpa only [coeff_zero_eq_constantCoeff_apply] using (PowerSeries.coeff_map σ 0 x)
    rw [← Category.assoc, map0, Category.assoc, ht.at_zero, hu.at_zero]
    simpa only [zero_smul] using origin

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent.CubicalFibreModel
open New.Space PointFn
variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
local notation "V" => InfinitePlace E × Unit → ℂ

/-- The CM action on the common integral group determines a nonzero comparison
scale for every marked eigendirection of two immersive uniformizations. -/
theorem SignedCharts.exists_cm_tangent_scales (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    [ModuleObj (𝓞 E) M.group] (imm : IsHolomorphicImmersionAt C.point 0)
    (imm' : IsHolomorphicImmersionAt D.point 0)
    (act : ∀ a w, C.expMap (cmActionFock E Unit a w) = a • C.expMap w)
    (act' : ∀ (a : 𝓞 E) w, D.expMap (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit a w) = a • D.expMap w)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) M.group.hom) :
    let e := placeEquivOfRingEquiv E σ
    ∃ c : InfinitePlace E → ℂ, (∀ p, c p ≠ 0) ∧ ∀ w : V,
      let v := fun j : InfinitePlace E × Unit ↦ σ (w (e.symm j.1,j.2)) * c (e.symm j.1)
      ∀ t u, IsTaylorArc (fun x : ℂ ↦ C.point (x • w)) t →
        IsTaylorArc (fun x : ℂ ↦ D.point (x • v)) u →
        specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t = specMap (FormalRay.trunc 2) ≫ u := by
  classical
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e := placeEquivOfRingEquiv E σ
  let e₁ := e.prodCongr (Equiv.refl Unit)
  let base := specMap (algebraMap (𝓞 K) K)
  obtain ⟨U,z,m,lie⟩ := exists_isLieChart (O := 𝓞 E) dim base
  have hbase : specMap ι ≫ base = complexBase ι := (Spec.map_comp _ _).symm
  have hbase' : specMap (σ.toRingHom.comp ι) ≫ base = complexBase (σ.toRingHom.comp ι) := (Spec.map_comp _ _).symm
  have hL := lie hbase
  have hL' := lie hbase'
  obtain ⟨B,hB,hact⟩ := C.exists_coordinateEquiv imm act (by simp) hL
  obtain ⟨B',hB',hact'⟩ := D.exists_coordinateEquiv imm' act' (by simp; rfl) hL'
  let χ (a : 𝓞 E) (i : InfinitePlace E × Unit) := Φ i.1 (a : E)
  let Φ' := (CMType.conjBy (E := E) σ).toPlaceEmbedding.Φ
  let χ' (a : 𝓞 E) (j : InfinitePlace E × Unit) := Φ' j.1 (a : E)
  have sep (i j) (h : e₁ i ≠ j) : ∃ a, σ (χ a i) ≠ χ' a j := by
    by_contra! he
    have same : Φ' (e i.1) = Φ' j.1 := by
      refine IsFractionRing.ringHom_ext (A := 𝓞 E) ?_
      intro a
      exact ((CMType.conjBy_Phi σ i.1 (a : E)).symm.trans (he a))
    apply h
    have mk := (CMType.conjBy (E := E) σ).toPlaceEmbedding.mk_Φ
    exact Prod.ext ((mk _).symm.trans ((congrArg InfinitePlace.mk same).trans (mk _))) (Subsingleton.elim _ _)
  obtain ⟨c,hc,eqn⟩ := FormalRay.exists_conjugate_scales σ e₁ χ χ' sep B B' _ hact (fun a w ↦ by
    calc
      _ = B' (cmActionFock E' Unit a w) := congrArg B' (funext fun j ↦ rfl)
      _ = _ := hact' a w)
  refine ⟨fun i ↦ c (i,()), fun i ↦ hc _, fun w t u ht hu ↦ ?_⟩
  have hU := (hL.2 (φ := 𝟙 _) (t := complexBase ι) (by simp)).1
  apply C.first_eq_of_coordinateDeriv σ.toRingHom D hL.1 (by simpa [SignedCharts.point] using hU) w _ _ ht hu
  exact (congrArg (fun f ↦ σ.toRingHom ∘ f) (hB w)).symm.trans ((eqn w).symm.trans (hB' _))

end ERH.VacuumDescent.CubicalFibreModel
namespace ERH.VacuumDescent.CubicalFibreModel
open PointFn
variable {K E E' : Type} [Field K] [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}

/-- Every regular coordinate reads the first-order comparison on a matched
pair of tangent directions. -/
theorem SignedCharts.map_coordinateDeriv_of_first (C : SignedCharts ι M E) (σ : ℂ →+* ℂ)
    (D : SignedCharts (σ.comp ι) M E') {I : Type} {U : M.X.Opens} (z : I → Γ(M.X,U))
    (hU : LandsIn (C.point 0) U) (w : InfinitePlace E × Unit → ℂ) (v : InfinitePlace E' × Unit → ℂ)
    (first : ∀ t u, IsTaylorArc (fun x : ℂ ↦ C.point (x • w)) t → IsTaylorArc (fun x : ℂ ↦ D.point (x • v)) u →
      specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ) ≫ t = specMap (FormalRay.trunc 2) ≫ u) :
    σ ∘ C.coordinateDeriv z w = D.coordinateDeriv z v := by
  have lin (w : InfinitePlace E × Unit → ℂ) : AnalyticAt ℂ (fun c : ℂ ↦ c • w) 0 := analyticAt_id.smul analyticAt_const
  have lin' (v : InfinitePlace E' × Unit → ℂ) : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0 := analyticAt_id.smul analyticAt_const
  obtain ⟨t,ht⟩ := exists_taylorArc ((C.holomorphic (0 • w)).comp (g := fun c : ℂ ↦ c • w) (lin w))
  obtain ⟨u,hu⟩ := exists_taylorArc ((D.holomorphic (0 • v)).comp (g := fun c : ℂ ↦ c • v) (lin' v))
  have base : specMap σ ≫ complexBase ι = complexBase (σ.comp ι) := (Spec.map_comp _ _).symm
  have origin : specMap σ ≫ C.point 0 = D.point 0 := by rw [signedCharts_point_zero C, signedCharts_point_zero D, ← Category.assoc, base]
  have hU' := origin ▸ hU.comp (specMap σ)
  have htU := (ht U _ (isRegularOn_ofSection 0) (by change LandsIn (C.point ((0 : ℂ) • w)) U; simpa only [zero_smul] using hU)).1
  have huU := (hu U _ (isRegularOn_ofSection 0) (by change LandsIn (D.point ((0 : ℂ) • v)) U; simpa only [zero_smul] using hU')).1
  funext i
  have h := congrArg (PointFn.ofSection (z i) _) (first t u ht hu)
  rw [isRegularOn_ofSection _ (ofHom (FormalRay.trunc 2)) _ (htU.comp _),
    isRegularOn_ofSection _ (ofHom (PowerSeries.map σ)) _ htU,
    isRegularOn_ofSection _ (ofHom (FormalRay.trunc 2)) _ huU] at h
  have hdiff := (FormalRay.mk_zero.mp ((map_sub (FormalRay.trunc 2) _ _).trans (sub_eq_zero.mpr h))) 1 (by decide)
  rw [map_sub, sub_eq_zero] at hdiff
  change coeff 1 (PowerSeries.map σ _) = coeff 1 _ at hdiff
  rw [PowerSeries.coeff_map, C.first_linearRay z hU w ht, D.first_linearRay z hU' v hu] at hdiff
  exact hdiff

end ERH.VacuumDescent.CubicalFibreModel
