import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import Lib.Shimura.AbelianScheme.NumberRingDimension
import New.Derivatives.Vacuum.MarkedEndpointSections
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.MarkedProjectiveReadings
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent

/-!
# Integral Marked Frames & `markedSections` on the Shared `PrincipalThetaModel`

Connects the shared physical CM model `(D, par, u, lat, powers)` already carried by the single
flagship endpoint `ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean`) directly to
`MarkedEtalePresentation.{HasEtalePresentation, HasIntegralLiePresentation}` and
`MarkedEndpointSections.lean`, discharging the live divisibility endpoint field
`M.HasMarkedEndpointSections (p := p) (algebraMap δ)` (`C/END-11`) for **every nonzero
`δ : 𝓞 P.F`** from global CM action + complex-fibre Rosati pairing + local tame marked charts
(or chart-free `SmoothOfRelativeDimension` + `IsIntegralLieVector`) on the valuative base change
of `D.group`.

Integrates Team E `erh-22` (`erh-22-stage-etale-divisibility.patch`) cleanly on top of
`MarkedGenericFibre.lean` (strict-superset `erh-7` version) and `MarkedEndpointSections.lean`.

Next consumers: `grh/src/New/Derivatives/Divisibility/All.lean` and
`grh/src/New/Reduction/EndpointInputs.lean`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField New New.Variety New.MarkedFrame
  New.Space MvPowerSeries New.PointFn
open scoped MonoidalCategory Classical

namespace New.Pic

open CartesianMonoidalCategory

/-- Test an adjoint pair on the single generic fibre of the universal pair of points. Its
difference is rigidified on the integral zero section, so Dedekind-base uniqueness descends the
identity on the whole square. -/
theorem pairing_adjoint_of_fibre {R K O : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Ring O] (j : R →+* K) (hj : Function.Injective j)
    {A : Over (Spec ⟨R⟩)} [IsAbelianScheme A] [ModuleObj O A]
    (c : Pic A.left) (a b : O)
    (hf : let π := ((Over.mapPullbackAdj (specMap j)).counit.app (A ⊗ A)).left
      (c.pairing (a • fst A A) (snd A A)).pull π = (c.pairing (fst A A) (b • snd A A)).pull π)
    {T : Over (Spec ⟨R⟩)} (x y : T ⟶ A) :
    c.pairing (a • x) y = c.pairing x (b • y) := by
  let diff {B : Over (Spec ⟨R⟩)} (v w : B ⟶ A) := c.pairing (a • v) w - c.pairing v (b • w)
  have natural {B U : Over (Spec ⟨R⟩)} (v w : B ⟶ A) (f : U ⟶ B) :
      (diff v w).pull f.left = diff (f ≫ v) (f ≫ w) := by
    simp only [diff, pairing, atPoint, map_sub, map_add, ← Pic.pull_comp,
      ← Over.comp_left, comp_add, comp_zero, ModuleObj.comp_smul]
  let W := A ⊗ A
  let d := diff (fst A A) (snd A A)
  have rigid : d.pull (0 : 𝟙_ (Over (Spec ⟨R⟩)) ⟶ W).left = 0 := by
    rw [natural]
    simp only [diff, AddMonObj.zero_comp, smul_zero, sub_self]
  have vanish : d = 0 := eq_zero_of_pull_abelian_fibre_eq_zero j hj W
    (IsPullback.of_hasPullback W.hom (specMap j)) rigid
    ((map_sub _ _ _).trans (sub_eq_zero.mpr hf))
  apply sub_eq_zero.mp
  have down := congrArg (fun v : Pic W.left ↦ v.pull (lift x y).left) vanish
  simpa only [d, natural, lift_fst, lift_snd, map_zero] using down

end New.Pic

namespace ERH.VacuumDescent.PrincipalThetaModel

open CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (D : PrincipalThetaModel K)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))

/-- A tame projective embedding of the given line and an affine étale chart at the upper scales on
its integral reading over `Spec ⟨embValRing (p := p)⟩`. -/
def HasTameMarkedChart [hM : ModuleObj (𝓞 (P.E s)) D.group] (par : D.line.picClass.ParallelogramLaw)
    (t : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let : ModuleObj (𝓞 (P.E s)) (D.model par).group := hM
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D.group
  let π := ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D.group).left
  ∃ (ι Y : Type) (_ : Finite ι) (_ : Fintype Y) (q : ℕ) (_ : p.Coprime q)
    (N : LineBundle A.left ι) (_ : N.IsProjEmbedding A.hom)
    (_ : N.picClass = ((D.line.pull π).pull (q • 𝟙 A).left).picClass)
    (V : A.left.Opens) (_ : IsAffineOpen V) (z : Y → Γ(A.left, V))
    (_ : IsEtaleChart A.hom V z)
    (_ : LandsIn (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left V),
    let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K.val.toRingHom
      (D.model par) p).choose_spec.1
    let U : Uniformisation A (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
    ∀ (j : P.Φ s × Unit) (y : Y), ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (z y) ⟨ℂ⟩
      (atGeneric U.expMap (c • (Pi.single j (t j.1) : P.Φ s × Unit → ℂ)))) 0)‖ ≤ 1

/-- Chart-free version of `HasTameMarkedChart`: replaces the affine étale chart `(V, z)` with
`IsIntegralLieVector` along each marked direction (relative smoothness over `Spec (𝓞 K)` is
discharged automatically by `IsAbelianScheme.exists_relativeDimension_numberRing`). -/
def HasTameIntegralLie [hM : ModuleObj (𝓞 (P.E s)) D.group] (par : D.line.picClass.ParallelogramLaw)
    (t : P.Φ s → ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let : ModuleObj (𝓞 (P.E s)) (D.model par).group := hM
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D.group
  let π := ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D.group).left
  ∃ (ι : Type) (_ : Finite ι) (q : ℕ) (_ : p.Coprime q)
    (N : LineBundle A.left ι) (_ : N.IsProjEmbedding A.hom)
    (_ : N.picClass = ((D.line.pull π).pull (q • 𝟙 A).left).picClass),
    let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K.val.toRingHom
      (D.model par) p).choose_spec.1
    let U : Uniformisation A (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
    ∀ j : P.Φ s × Unit, IsIntegralLieVector U (Pi.single j (t j.1))

/-- Any chart-free `HasTameIntegralLie` automatically produces a `HasTameMarkedChart` via
`IsAbelianScheme.exists_relativeDimension_numberRing` and `New.exists_isAffineOpen_isEtaleChart_zero`. -/
theorem HasTameIntegralLie.hasTameMarkedChart [ModuleObj (𝓞 (P.E s)) D.group]
    {par : D.line.picClass.ParallelogramLaw} {t : P.Φ s → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.HasTameIntegralLie (P := P) (s := s) u par t p) :
    D.HasTameMarkedChart (P := P) (s := s) u par t p := by
  obtain ⟨ι, _, q, hq, N, hemb, hpull, hlie⟩ := h
  obtain ⟨d, hsmooth_D⟩ := IsAbelianScheme.exists_relativeDimension_numberRing D.group
  have : SmoothOfRelativeDimension d D.group.hom := hsmooth_D
  have hsmooth : SmoothOfRelativeDimension d
      ((Over.pullback (integralBase K.val.toRingHom p)).obj D.group).hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (Limits.pullback.snd D.group.hom _))
  obtain ⟨V, z, hV, hz, h₀⟩ := exists_isAffineOpen_isEtaleChart_zero hsmooth
  refine ⟨ι, Fin d, inferInstance, inferInstance, q, hq, N, hemb, hpull, V, hV, z, hz, h₀,
    fun j y ↦ ?_⟩
  obtain ⟨v, -, hv⟩ := hlie j
  rw [← hv V h₀ (z y)]
  exact (ofSection (z y) _ v.left).snd.property

/-- Global CM action + local tame marked étale charts at each finite reading `(p, ιₚ)`
(Rosati adjunction is discharged unconditionally from `(D, u, lat, powers, cm)` via
`MarkedThetaPowersCube.rosati_of_markedThetaPowers`). -/
def HasIntegralReadings (par : D.line.picClass.ParallelogramLaw) (t : P.Φ s → ℂ) : Prop :=
  ∃ _ : ModuleObj (𝓞 (P.E s)) D.group,
    (∀ (b : 𝓞 (P.E s)) v, u.expMap (cmActionFock (P.E s) Unit b v) = b • u.expMap v) ∧
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], D.HasTameMarkedChart (P := P) (s := s) u par t p

/-- Chart-free version of `HasIntegralReadings`: uses `HasTameIntegralLie` (`IsIntegralLieVector`
on a tame projective pullback) at each finite reading `(p, ιₚ)`, with zero Rosati assumption. -/
def HasIntegralLieReadings (par : D.line.picClass.ParallelogramLaw) (t : P.Φ s → ℂ) : Prop :=
  ∃ _ : ModuleObj (𝓞 (P.E s)) D.group,
    (∀ (b : 𝓞 (P.E s)) v, u.expMap (cmActionFock (P.E s) Unit b v) = b • u.expMap v) ∧
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], D.HasTameIntegralLie (P := P) (s := s) u par t p

theorem HasIntegralLieReadings.hasIntegralReadings {par : D.line.picClass.ParallelogramLaw}
    {t : P.Φ s → ℂ} (h : D.HasIntegralLieReadings (P := P) (s := s) u par t) :
    D.HasIntegralReadings (P := P) (s := s) u par t := by
  obtain ⟨act, cm, hlie⟩ := h
  exact ⟨act, cm, fun p _ _ ↦ (hlie p).hasTameMarkedChart⟩

/-- **Global-model integral-Lie readings:** replaces ALL per-prime `(d, hsmooth, ι, q, hq, N, hemb,
hpull, V, z, hV, hz, h₀)` with TWO global coprime projective embeddings `(q₁, N₁)` and `(q₂, N₂)` of
`(D.line.pull (qᵢ • 𝟙 D.group).left)` over `Spec (𝓞 K)` (e.g. `q₁ = 2, q₂ = 3`); global relative
smoothness is discharged automatically by `IsAbelianScheme.exists_relativeDimension_numberRing`.
Only the single chart-free condition `IsIntegralLieVector` at `(p, ιₚ)` remains per reading
(zero Rosati assumption). -/
def HasGlobalIntegralLieReadings (par : D.line.picClass.ParallelogramLaw) (t : P.Φ s → ℂ) : Prop :=
  ∃ (hM : ModuleObj (𝓞 (P.E s)) D.group)
    (ι₁ ι₂ : Type) (_ : Finite ι₁) (_ : Finite ι₂)
    (q₁ q₂ : ℕ) (_ : q₁.Coprime q₂)
    (N₁ : LineBundle D.group.left ι₁) (_ : N₁.IsProjEmbedding D.group.hom)
    (_ : N₁.picClass = (D.line.pull (q₁ • 𝟙 D.group).left).picClass)
    (N₂ : LineBundle D.group.left ι₂) (_ : N₂.IsProjEmbedding D.group.hom)
    (_ : N₂.picClass = (D.line.pull (q₂ • 𝟙 D.group).left).picClass),
    let : ModuleObj (𝓞 (P.E s)) D.group := hM
    let : ModuleObj (𝓞 (P.E s)) (D.model par).group := hM
    (∀ (b : 𝓞 (P.E s)) v, u.expMap (cmActionFock (P.E s) Unit b v) = b • u.expMap v) ∧
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K.val.toRingHom
        (D.model par) p).choose_spec.1
      let U : Uniformisation ((Over.pullback (integralBase K.val.toRingHom p)).obj D.group)
          (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
      ∀ j : P.Φ s × Unit, IsIntegralLieVector U (Pi.single j (t j.1))

private lemma pull_nsmul_eq_counit {O : Type} [Ring O] {S S' : Scheme.{0}} (f : S' ⟶ S)
    (A : Over S) [IsAbelianScheme A] [ModuleObj O A] (q : ℕ) :
    let A' := (Over.pullback f).obj A
    let π := ((Over.mapPullbackAdj f).counit.app A).left
    (q • 𝟙 A').left ≫ π = π ≫ (q • 𝟙 A).left := by
  intro A' π
  let h := isGroupBaseChange_counit (O := O) (A := A) f
  have h1 : h.pointEquiv (q • 𝟙 A') = q • h.pointEquiv (𝟙 A') :=
    map_nsmul h.pointEquiv q (𝟙 A')
  have h2 : (h.pointEquiv (𝟙 A')) ≫ (q • 𝟙 A) = q • h.pointEquiv (𝟙 A') := by
    rw [comp_nsmul, Category.comp_id]
  have h3 := congrArg Over.Hom.left (h1.trans h2.symm)
  simpa only [h.pointEquiv_apply, Over.map_obj_left, Over.map_map_left, Over.comp_left,
    Over.id_left, Category.id_comp] using h3

/-- Pulling back two global coprime projective embeddings along `integralBase` automatically
supplies `HasIntegralLieReadings` at every prime `p`. -/
theorem HasGlobalIntegralLieReadings.hasIntegralLieReadings
    {par : D.line.picClass.ParallelogramLaw} {t : P.Φ s → ℂ}
    (h : D.HasGlobalIntegralLieReadings (P := P) (s := s) u par t) :
    D.HasIntegralLieReadings (P := P) (s := s) u par t := by
  obtain ⟨hM, ι₁, ι₂, _, _, q₁, q₂, hcop, N₁, hemb₁, hpull₁, N₂, hemb₂, hpull₂,
    cm, hlie⟩ := h
  refine ⟨hM, cm, fun p hp _ ↦ ?_⟩
  let f := integralBase K.val.toRingHom p
  let A := (Over.pullback f).obj D.group
  let π := ((Over.mapPullbackAdj f).counit.app D.group).left
  have hsq : IsPullback π A.hom D.group.hom f :=
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) f).isPullback
  have hpick : ∀ {ι : Type} [Finite ι] {q : ℕ} (hq : p.Coprime q)
      (N : LineBundle D.group.left ι) (_ : N.IsProjEmbedding D.group.hom)
      (_ : N.picClass = (D.line.pull (q • 𝟙 D.group).left).picClass),
      D.HasTameIntegralLie (P := P) (s := s) u par t p := by
    intro ι _ q hq N hemb hpull
    refine ⟨ι, inferInstance, q, hq, N.pull π, hemb.of_isPullback hsq, ?_, hlie p⟩
    rw [← Pic.pull_picClass, hpull, ← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_picClass,
      ← Pic.pull_comp, ← Pic.pull_comp, pull_nsmul_eq_counit (O := 𝓞 (P.E s)) f D.group q]
  by_cases hdvd : p ∣ q₁
  · have hq₂ : p.Coprime q₂ :=
      hp.out.coprime_iff_not_dvd.2 fun hdvd₂ ↦ hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdvd₂)
    exact hpick hq₂ N₂ hemb₂ hpull₂
  · exact hpick (hp.out.coprime_iff_not_dvd.2 hdvd) N₁ hemb₁ hpull₁

end ERH.VacuumDescent.PrincipalThetaModel

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p] {M : ERH.ThetaModel P s}
    (G : MarkedPrincipalCMStage P s M.K)

local notation "nativeModel" => G.principal.model G.parallelogram
local notation "stageField" => P.E s
local notation "nativeEmb" => M.K.val.toRingHom
local notation "intGroup" => CategoryTheory.Functor.obj
  (Over.pullback (integralBase M.K.val.toRingHom p)) G.principal.group
local instance : ModuleObj (𝓞 stageField) G.principal.group := G.action
local instance : ModuleObj (𝓞 stageField) (G.principal.model G.parallelogram).group := G.action

/-- On the signed principal stage, a tame projective presentation + affine étale chart at the
marked scales constructs `M.HasEtalePresentation p` directly on the valuative base change of
`G.principal.group`. -/
theorem hasEtalePresentation {ι Y : Type} [Finite ι] [Fintype Y]
    {q : ℕ} (hq : p.Coprime q) {N : LineBundle (intGroup).left ι}
    (hemb : N.IsProjEmbedding (intGroup).hom)
    (hpull : N.picClass = ((G.principal.line.pull
      ((Over.mapPullbackAdj (integralBase nativeEmb p)).counit G.principal.group).left).pull
      (q • 𝟙 intGroup).left).picClass)
    (rosati : ∀ {B : Over (Spec ⟨𝓞 M.K⟩)} (b : 𝓞 stageField) (x y : B ⟶ G.principal.group),
      G.principal.line.picClass.pairing (b • x) y = G.principal.line.picClass.pairing x (star b • y))
    {V : (intGroup).left.Opens} {z : Y → Γ((intGroup).left, V)}
    (hV : IsAffineOpen V) (hz : IsEtaleChart (intGroup).hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ intGroup).left V)
    (htan :
      let U := uniformisationOfComplexFibre
        (exists_integralReadingProjection (R := 𝓞 stageField) nativeEmb nativeModel p).choose_spec.1
        G.uniformisation
      ∀ (j : P.Φ s × Unit) (y : Y), ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (z y) ⟨ℂ⟩
        (atGeneric U.expMap (c • Pi.single j (M.s_upper j.1)))) 0)‖ ≤ 1) :
    M.HasEtalePresentation p := by
  let proj := (exists_integralReadingProjection (R := 𝓞 stageField) nativeEmb nativeModel p).choose_spec.1
  let U := uniformisationOfComplexFibre proj G.uniformisation
  let π : (intGroup).left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj (integralBase nativeEmb p)).counit G.principal.group).left
  let L := G.principal.line.pull π
  let g := isGroupBaseChange_counit (O := 𝓞 stageField) (A := G.principal.group) (complexBase nativeEmb)
  let C := signedChartsOfMarkedUniformisation (P := P) (n := s) (M := nativeModel) (σ := nativeEmb)
    G.uniformisation G.lattice G.principal.isSection G.divisor
  have point (w) : atGeneric U.expMap w ≫ π = C.point w := by
    have hproj :=
      (exists_integralReadingProjection (R := 𝓞 stageField) nativeEmb nativeModel p).choose_spec.2
    have hstep : atGeneric U.expMap w ≫ π =
        atGeneric G.uniformisation.expMap w ≫
          ((Over.mapPullbackAdj (complexBase nativeEmb)).counit (nativeModel).group).left := by
      rw [uniformisationOfComplexFibre_generic proj G.uniformisation]
      exact (Category.assoc (atGeneric G.uniformisation.expMap w) _ _).trans
        (congrArg (atGeneric G.uniformisation.expMap w ≫ ·) hproj)
    rw [hstep]
    exact (Category.id_comp _).symm
  have lands (w : P.Φ s × Unit → ℂ) (i : G.principal.chart) : LandsIn (atGeneric U.expMap w) (L.opens i) ↔
      LandsIn (C.point w) (G.principal.line.opens i) :=
    landsIn_preimage.trans (point w ▸ Iff.rfl)
  let F : AppellHumbertLine.CoverFrame (atGeneric U.expMap) L := {
    value := C.basis
    nonzero := fun w i hi ↦ C.nonzero w i ((lands w i).mp hi)
    analytic := fun w i hi ↦ C.analytic w i ((lands w i).mp hi)
    transition := fun w i j hi hj ↦ by
      change C.basis w i * G.principal.line.transition i j _ (atGeneric U.expMap w ≫ π) = _
      rw [point]
      exact C.transition w i j ((lands w i).mp hi) ((lands w j).mp hj) }
  obtain ⟨θ, χ, ⟨H⟩, hχ⟩ := F.exists_markedThetaCoords U G.lattice
    (fun γ hγ w i hi ↦ C.automorphy γ hγ w i ((lands w i).mp hi)) hemb.isLinearSystem q hpull
  obtain ⟨i, hi⟩ := N.exists_landsIn (atGeneric U.expMap 0)
  obtain ⟨η, ⟨⟨normalized⟩, _⟩, _⟩ := H.existsUnique_normalizedAt U.holomorphicAt U.atGeneric_add_of_mem hi
  have cm (a : 𝓞 stageField) (v) : G.uniformisation.expMap (cmActionFock stageField Unit a v) =
      a • G.uniformisation.expMap v := by
    apply g.pointEquiv.injective
    apply (cancel_epi (complexBaseIso nativeEmb).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G.cm_marked a v
  let f := isGroupBaseChange_counit (O := 𝓞 stageField) (A := G.principal.group) (integralBase nativeEmb p)
  refine ⟨intGroup, inferInstance, inferInstance, U, G.principal.chart, ι, Y, L,
    inferInstance, inferInstance, q, N, η, χ, normalized, G.lattice, hq, hemb, hpull,
    f.parallelogram_pull _ G.parallelogram, hχ,
    uniformisationOfComplexFibre_smul proj G.uniformisation _ cm, ?_, V, hV, z, hz, h₀, htan⟩
  intro T a x y
  rw [← Pic.pull_picClass, f.pairing_pull, f.pairing_pull, map_smul, map_smul, rosati]

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

namespace ERH.VacuumDescent.PrincipalThetaModel

open CubicalFibreModel

/-- **Direct discharge of live `markedSections` (`C/END-11`) on the flagship's shared
`PrincipalThetaModel`:** from `(D, par, u, lat, powers)` and `D.HasIntegralReadings u par M.s_upper`,
discharges `M.HasMarkedEndpointSections (p := p) (algebraMap δ)` for EVERY nonzero `δ : 𝓞 P.F`
via `MarkedPrincipalCMStage.hasEtalePresentation` + `HasEtalePresentation.hasMarkedEndpointSections`. -/
theorem markedEndpointSections_of_powers {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s) (D : PrincipalThetaModel M.K)
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase M.K.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (readings : D.HasIntegralReadings (P := P) u par M.s_upper)
    (hVac : P.HasIntegralVacuum) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) := by
  obtain ⟨act, cm, localChart⟩ := readings
  let : ModuleObj (𝓞 (P.E s)) (D.model par).group := act
  let G : MarkedPrincipalCMStage P s M.K :=
    ⟨D, act, par, u, lat, markedExpMap_cm (M := D.model par) u cm, powers.signedDivisor lat par⟩
  obtain ⟨ι, Y, _, _, q, hq, N, emb, cls, V, hV, z, hz, h₀, htan⟩ := localChart p
  have rosati {B : Over (Spec ⟨𝓞 M.K⟩)} (b : 𝓞 (P.E s)) (x y : B ⟶ D.group) :
      D.line.picClass.pairing (b • x) y = D.line.picClass.pairing x (star b • y) :=
    D.rosati_of_markedThetaPowers P s u lat powers cm b x y
  have pres := G.hasEtalePresentation (M := M) (N := N) hq emb cls rosati hV hz h₀ htan
  exact pres.hasMarkedEndpointSections hVac
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 P.F) (𝓞 (P.E s)))).mpr hδ)

/-- **Chart-free discharge of live `markedSections` (`C/END-11`) on the flagship's shared
`PrincipalThetaModel`:** replaces the affine étale chart `(V, z)` with `SmoothOfRelativeDimension`
and `IsIntegralLieVector`. -/
theorem markedEndpointSections_of_integralLieReadings {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (D : PrincipalThetaModel M.K) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase M.K.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (readings : D.HasIntegralLieReadings (P := P) u par M.s_upper)
    (hVac : P.HasIntegralVacuum) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) :=
  markedEndpointSections_of_powers M D par u lat powers readings.hasIntegralReadings hVac hδ

/-- **Global-model discharge of live `markedSections` (`C/END-11`) on the flagship's shared
`PrincipalThetaModel`:** eliminates ALL per-prime `(d, hsmooth, ι, q, N, hemb, hpull, V, z)` —
only global `SmoothOfRelativeDimension` + two global coprime projective embeddings over `Spec (𝓞 M.K)`
and per-reading `IsIntegralLieVector` remain! -/
theorem markedEndpointSections_of_globalIntegralLie {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (D : PrincipalThetaModel M.K) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase M.K.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (readings : D.HasGlobalIntegralLieReadings (P := P) u par M.s_upper)
    (hVac : P.HasIntegralVacuum) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) :=
  markedEndpointSections_of_integralLieReadings M D par u lat powers
    readings.hasIntegralLieReadings hVac hδ

end ERH.VacuumDescent.PrincipalThetaModel
