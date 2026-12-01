import Lib.General.Geometry.FrameModelCoefficients
import Lib.Shimura.AbelianScheme.CMIsogenyModel
import Lib.Shimura.AbelianScheme.CMTypeSpecialization
import New.Derivatives.Vacuum.CanonicalStageHeightSum
import New.Derivatives.Vacuum.ConjugateHostEndpoint
import New.Derivatives.Vacuum.GeometricThetaCube
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedPeriodSymmetries
import New.Derivatives.Vacuum.MarkedScaledGenericTwist
import New.Derivatives.Vacuum.StageMarkedTangentDescent
import New.Derivatives.Vacuum.UnconditionalCMScaleConstancy

/-!
# Unconditional Within-Row & Full Cross-Row Constancy of Scaled Reciprocity Log-Scales + M1 `JointStageRealization` `h_conj_yz` Constructors

Owned by `carbon-21` (`EF-PLAN-002 · C-HEIGHT-SCALE`, receiver `carbon-5`; §§1–5 originally
authored for within-row constancy by `carbon-15`, transferred to `carbon-21` per `FILE-OWNERS-C.json`;
§6 authored by `carbon-21` consuming `UnconditionalCMScaleConstancy` and unique `ScaledReciprocity`
observations handed off by `carbon-5`/`carbon-15`).

Proves **COMPLETELY UNCONDITIONALLY** (ZERO `dual`, ZERO `HasAxisComparisons`, ZERO `[k : ℚ]`
row-representative isogenies, ZERO `h_cyc`, ZERO `M_bot`!) that on any
`MarkedPrincipalCMStage P s TM.K` equipped with `HasMarkedThetaPowers`, ANY algebraic Lie chart
`w` over `TM.K`, and `R := S.scaledReciprocity powers hvac hw`, **ALL** infinite places
`τ₁, τ₂ : P.Φ s` (both within-row and cross-row, for **EVERY** totally real number field `k`!)
have **IDENTICAL** averaged log-scales whenever `markedAxisLattice` has primitive marked axes
(`h_eig`):

`avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₁‖ ^ 2)) =
  avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₂‖ ^ 2))`.

On the frozen M1 joint realization `J : ∀ s, ERH.JointStageRealization P s` (`JointStageRealization.lean`,
whose `modelStage = ERH.canonicalCMStageOver P s (J s).model.K (J s).le_modelK` never re-chooses
the stage!), this supplies the **exact 3-part `h_conj_yz` payload** of
`ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:311–324`) for arbitrary totally
real `k` from ONLY `M-TANGENT` marked-axis primitivity `h_eig`
(`conj_yz_of_jointStageRealization_primitiveAxes` and chart-independent
`conj_yz_of_jointStageRealization_exists_primitiveChart`).

## Proof summary
1. **Row Galois element (`exists_gal_of_placeRow_eq`):** `P.placeRow s i₁ = P.placeRow s i₂` gives
   `g : Gal(P.E s / P.F)` with `Φ i₂ (g x) = Φ i₁ x` for all `x : P.E s`.
2. **Complex polarized Galois automorphism (`exists_galois_automorphism_complex`):**
   `MarkedPeriodSymmetries.exists_period_endomorphism` (for `g` and `g⁻¹`) produces an additive
   automorphism `φ_ℂ : A_ℂ ≅ A_ℂ` that is `g`-semilinear for `𝓞 (P.E s)` and preserves
   `(2 * d) • L_ℂ.picClass` (`d ≠ 0`, via `GeometricThetaCube.picClass_eq_of_matching_factors`).
3. **Descent of `(φ_ℂ, ψ_ℂ)` and the polarization frame to a number field `L ≥ R.field`
   (`exists_numberField_polarized_galois_automorphism`):**
   * `New.ModelDescent.exists_linear_comparison_coefficients` spreads `(φ_ℂ, ψ_ℂ)` to a finitely
     generated `R.field`-subalgebra `R₁ ⊆ ℂ`;
   * taking a finite subcover of `L` (`exists_fintype_picClass_eq`), `New.ModelDescent.exists_frame_coefficients`
     spreads the `(2 * d)`-polarization frame to a finitely generated `R₁`-subalgebra `R₀ ⊆ ℂ`;
   * `ERH.CMReduction.exists_specialization_fixing_algebraic_values` specializes `R₀` to a number
     field `L ≥ R.field`, producing a `g`-semilinear `(2 * d)`-polarized automorphism `φ_L` of the
     generic fibre `(A_L)_gen` over `Spec (of L)`!
4. **Averaged log-scale equality (`scaledReciprocity_avg_log_scale_eq_of_placeRow_eq`):**
   Feeds `φ_L` directly into `MarkedScaledGenericTwist.scaledReciprocity_avg_log_scale_eq_of_genericFibre_nsmul_cmTwist`
   (with `α = AlgEquiv.refl` and `B_L = A_L`), yielding `a ∈ (𝓞 L)ˣ` (`|Nm(a)| = 1`) and
   `avg_ρ log ‖R.scale ρ i₂‖² = avg_ρ log ‖R.scale ρ i₁‖²`!

## Consequences
* **Arbitrary totally real `k` (`eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_rowReps`):**
  reduces `∀ j : P.Φ s, R.HasAxisComparisons i₀ j` (`[P.E s : P.F] * [k : ℚ]` comparisons) to ONLY
  `[k : ℚ]` row representatives (`∀ v : InfinitePlace k, ∃ j, P.placeRow s j = v ∧ R.HasAxisComparisons i₀ j`).
* **`k = ℚ` (`eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_rat`):**
  eliminates `HasAxisComparisons` / `hμ_const` **100% UNCONDITIONALLY** (since `InfinitePlace ℚ`
  has only one row)!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat NumberField Matrix
  New New.Variety New.Arakelov New.Space New.ThetaTori
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open ERH.MarkedPolarizedGenericTwist ERH.MarkedScaledGenericTwist ERH.TateReciprocity
open scoped Classical MonoidalCategory

namespace ERH.MarkedScaledRowConstancy

/-! ## §1. Row Galois transitivity, finite line-bundle subcovers, and twisted `ModuleObj` -/

section BasicHelpers

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- If `i₁, i₂ : P.Φ s` lie in the same row over `k`, there exists `g : Gal(P.E s / P.F)` such that
`Φ i₂ (g x) = Φ i₁ x` for all `x : P.E s`. -/
theorem exists_gal_of_placeRow_eq (P : Parameters k) (s : ℕ) {i₁ i₂ : P.Φ s}
    (hrow : P.placeRow s i₁ = P.placeRow s i₂) :
    ∃ g : Gal(P.E s / P.F), ∀ x : P.E s, Φ i₂ (g x) = Φ i₁ x := by
  have hF (c : P.F) : Φ i₁ (algebraMap P.F (P.E s) c) = Φ i₂ (algebraMap P.F (P.E s) c) := by
    have hc : c ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
    · rintro _ rfl
      change Φ i₁ (P.rE s) = Φ i₂ (P.rE s)
      rw [P.phi_rE s i₁, P.phi_rE s i₂, hrow]
    · intro a
      rw [← IsScalarTower.algebraMap_apply k P.F (P.E s)]
      have h1 := RingHom.congr_fun (P.placeRow_embedding s i₁) a
      have h2 := RingHom.congr_fun (P.placeRow_embedding s i₂) a
      rw [hrow] at h1
      exact h1.symm.trans h2
    · intro a b _ _ ha hb; simp [map_add, ha, hb]
    · intro a b _ _ ha hb; simp [map_mul, ha, hb]
  let : Algebra P.F ℂ := ((Φ i₂).comp (algebraMap P.F (P.E s))).toAlgebra
  let e₁ : P.E s →ₐ[P.F] ℂ := { Φ i₁ with commutes' := hF }
  let e₂ : P.E s →ₐ[P.F] ℂ := { Φ i₂ with commutes' := fun _ ↦ rfl }
  have hmem_range (f₁ f₂ : P.E s →ₐ[P.F] ℂ)
      (hζ : f₁ (P.ζ s) ∈ f₂.range) : f₁.range ≤ f₂.range := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (Parameters.isPrimitiveRoot_zeta (P := P) (s := s))]
      trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ rfl; exact hζ
    · intro c
      change f₁ (algebraMap P.F (P.E s) c) ∈ f₂.range
      rw [f₁.commutes]
      exact f₂.range.algebraMap_mem c
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
  have hpow (v w : P.Φ s) :
      Φ v (P.ζ s) = (Φ w (P.ζ s)) ^ ((P.placeCoord s v * (P.placeCoord s w)⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val := by
    rw [P.phi_zeta_eq_zetaC_pow s v, P.phi_zeta_eq_zetaC_pow s w, ← pow_mul]
    refine Parameters.pow_eq_pow_of_modEq (P.isPrimitiveRoot_zetaC s) ?_
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [mul_left_comm, mul_comm]
  have hrange : e₁.range = e₂.range := le_antisymm
    (hmem_range e₁ e₂ ⟨P.ζ s ^ ((P.placeCoord s i₁ * (P.placeCoord s i₂)⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val,
      by rw [map_pow]; exact (hpow i₁ i₂).symm⟩)
    (hmem_range e₂ e₁ ⟨P.ζ s ^ ((P.placeCoord s i₂ * (P.placeCoord s i₁)⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val,
      by rw [map_pow]; exact (hpow i₂ i₁).symm⟩)
  let eq₁ : P.E s ≃ₐ[P.F] e₁.range := AlgEquiv.ofInjective e₁ e₁.injective
  let eq₂ : P.E s ≃ₐ[P.F] e₂.range := AlgEquiv.ofInjective e₂ e₂.injective
  let g : Gal(P.E s / P.F) := (eq₁.trans (Subalgebra.equivOfEq _ _ hrange)).trans eq₂.symm
  refine ⟨g, fun x ↦ ?_⟩
  have h1 : e₂ (g x) = (eq₂ (g x) : ℂ) := rfl
  change e₂ (g x) = e₁ x
  rw [h1]
  simp [g, eq₁, eq₂]

/-- On any quasi-compact scheme `X`, every `LineBundle X ι` has the same Picard class as a
`LineBundle X T` indexed by a finite subcover `T : Finset ι`. -/
theorem exists_fintype_picClass_eq {X : Scheme.{0}} [CompactSpace X] {ι : Type}
    (L : LineBundle X ι) :
    ∃ (T : Finset ι) (L_fin : LineBundle X T), L_fin.picClass = L.picClass := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ i : ι, (L.opens i : Set X) := by
    intro x _
    have hx : x ∈ (⨆ i : ι, L.opens i : X.Opens) := by rw [L.cover]; trivial
    exact Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp hx)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (L.opens i : Set X))
    (fun i ↦ (L.opens i).isOpen) hcov
  have hT_top : (⨆ i : T, L.opens i.1) = ⊤ := by
    ext x
    change x ∈ (⨆ i : T, L.opens i.1) ↔ True
    rw [iff_true, TopologicalSpace.Opens.mem_iSup]
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hxi⟩
  let L_fin : LineBundle X T :=
    { opens := fun i ↦ L.opens i.1
      transition := fun i j ↦ L.transition i.1 j.1
      cover := hT_top
      regular := fun i j ↦ L.regular i.1 j.1
      transition_self := fun i A t ht ↦ L.transition_self i.1 A t ht
      transition_trans := fun i j l A t hi hj hl ↦ L.transition_trans i.1 j.1 l.1 A t hi hj hl }
  refine ⟨T, L_fin, LineBundle.picClass_eq_iff.mpr ⟨fun p ↦ L.transition p.1.1 p.2, ⟨?_, ?_⟩, ?_⟩⟩
  · intro p
    exact L.regular p.1.1 p.2
  · intro p q A t hp hq
    obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
    obtain ⟨hq1, hq2⟩ := landsIn_inf.mp hq
    change L.transition p.1.1 p.2 A t =
      (L.transition p.1.1 q.1.1 A t * L.transition q.2 p.2 A t) * L.transition q.1.1 q.2 A t
    calc L.transition p.1.1 p.2 A t
        = L.transition p.1.1 q.1.1 A t * L.transition q.1.1 p.2 A t :=
          (L.transition_trans p.1.1 q.1.1 p.2 A t hp1 hq1 hp2).symm
      _ = L.transition p.1.1 q.1.1 A t * (L.transition q.1.1 q.2 A t * L.transition q.2 p.2 A t) := by
          rw [L.transition_trans q.1.1 q.2 p.2 A t hq1 hq2 hp2]
      _ = (L.transition p.1.1 q.1.1 A t * L.transition q.2 p.2 A t) * L.transition q.1.1 q.2 A t := by
          ring
  · intro p A t hp
    obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
    exact IsUnit.of_mul_eq_one (L.transition p.2 p.1.1 A t)
      ((L.transition_trans p.1.1 p.2 p.1.1 A t hp1 hp2 hp1).trans (L.transition_self p.1.1 A t hp1))

/-- Twist a `ModuleObj O A` along a ring homomorphism `σ : O →+* O` (`c •_tw x := σ c • x`). -/
@[instance_reducible]
def twistModuleObj {S : Scheme.{0}} {A : Over S} [AddObj A] {O : Type} [Ring O]
    (hMod : ModuleObj O A) (σ : O →+* O) : ModuleObj O A where
  homModule T := letI := hMod.homModule T; Module.compHom (T ⟶ A) σ
  comp_smul a c x := hMod.comp_smul a (σ c) x

/-- Constructor for `IsLinear` with a `σ`-twisted target `ModuleObj`. -/
lemma isLinear_twist_mk {S : Scheme.{0}} {A : Over S} [AddObj A] {O : Type} [Ring O]
    (hMod : ModuleObj O A) (σ : O →+* O) {f : A ⟶ A}
    (hadd : IsAdditive f)
    (hsmul : ∀ a : O, (letI := hMod; (a • 𝟙 A) ≫ f = (σ a) • f)) :
    @IsLinear S A A _ _ O _ hMod (twistModuleObj hMod σ) f :=
  letI : ModuleObj O A := hMod
  @IsLinear.mk S A A _ _ O _ hMod (twistModuleObj hMod σ) f hadd hsmul

/-- Twisting a `ModuleObj` preserves `IsGroupBaseChange`. -/
lemma isGroupBaseChange_twist {S S' : Scheme.{0}} {b : S' ⟶ S} {O : Type} [Ring O]
    {A : Over S} [AddObj A] {B : Over S'} [AddObj B]
    (hModA : ModuleObj O A) (hModB : ModuleObj O B)
    {p : (Over.map b).obj B ⟶ A}
    (hp : letI := hModA; letI := hModB; IsGroupBaseChange (R := O) b p)
    (σ : O →+* O) :
    letI := twistModuleObj hModA σ; letI := twistModuleObj hModB σ
    IsGroupBaseChange (R := O) b p := by
  have hpb := hp.isPullback
  have hadd {U : Over S'} (x y : U ⟶ B) :
      (Over.map b).map (x + y) ≫ p = (Over.map b).map x ≫ p + (Over.map b).map y ≫ p :=
    (hp.linear (U := U)).map_add x y
  have hsmul {U : Over S'} (c : O) (x : U ⟶ B) :
      (Over.map b).map ((hModB.homModule U).smul c x) ≫ p =
        (hModA.homModule ((Over.map b).obj U)).smul c ((Over.map b).map x ≫ p) :=
    (hp.linear (U := U)).map_smul c x
  let : ModuleObj O A := twistModuleObj hModA σ
  let : ModuleObj O B := twistModuleObj hModB σ
  exact ⟨hpb, fun {U} ↦ ⟨fun x y ↦ hadd x y, fun c x ↦ hsmul (σ c) x⟩⟩

/-- Precomposing an `IsGroupBaseChange` with a `σ`-twisted isomorphism `e : B ≅ B` yields an
`IsGroupBaseChange` with the `σ`-twisted `ModuleObj` on the target. -/
lemma isGroupBaseChange_precomp_twist {S S' : Scheme.{0}} {b : S' ⟶ S} {O : Type} [Ring O]
    {A : Over S} [AddObj A] {B : Over S'} [AddObj B]
    (hModA : ModuleObj O A) (hModB : ModuleObj O B)
    {p : (Over.map b).obj B ⟶ A}
    (hp : letI := hModA; letI := hModB; IsGroupBaseChange (R := O) b p)
    (σ : O →+* O) (e : B ≅ B)
    (he : @IsLinear S' B B _ _ O _ hModB (twistModuleObj hModB σ) e.hom) :
    @IsGroupBaseChange S S' b A _ O _ (twistModuleObj hModA σ) B _ hModB ((Over.map b).map e.hom ≫ p) := by
  have hpb := hp.isPullback
  have hadd_p {U : Over S'} (x y : U ⟶ B) :
      (Over.map b).map (x + y) ≫ p = (Over.map b).map x ≫ p + (Over.map b).map y ≫ p :=
    (hp.linear (U := U)).map_add x y
  have hsmul_p {U : Over S'} (c : O) (x : U ⟶ B) :
      (Over.map b).map ((hModB.homModule U).smul c x) ≫ p =
        (hModA.homModule ((Over.map b).obj U)).smul c ((Over.map b).map x ≫ p) :=
    (hp.linear (U := U)).map_smul c x
  have hadd : IsAdditive e.hom := he.toIsAddMonHom
  have hsmul_e {U : Over S'} (a : O) (x : U ⟶ B) :
      ((hModB.homModule U).smul a x) ≫ e.hom = (hModB.homModule U).smul (σ a) (x ≫ e.hom) := by
    let : ModuleObj O B := hModB
    have hid : (a • 𝟙 B) ≫ e.hom = (σ a) • e.hom := he.smul_id_comp a
    change (a • x) ≫ e.hom = (σ a) • (x ≫ e.hom)
    calc (a • x) ≫ e.hom = (a • (x ≫ 𝟙 B)) ≫ e.hom := by rw [Category.comp_id]
      _ = (x ≫ (a • 𝟙 B)) ≫ e.hom := by rw [ModuleObj.comp_smul]
      _ = x ≫ ((a • 𝟙 B) ≫ e.hom) := Category.assoc _ _ _
      _ = x ≫ ((σ a) • e.hom) := by rw [hid]
      _ = (σ a) • (x ≫ e.hom) := ModuleObj.comp_smul x (σ a) e.hom
  let : ModuleObj O A := twistModuleObj hModA σ
  let : ModuleObj O B := hModB
  refine ⟨?_, fun {U} ↦ ⟨fun x y ↦ ?_, fun a x ↦ ?_⟩⟩
  · change IsPullback (e.hom.left ≫ p.left) B.hom A.hom b
    have hsq : IsPullback e.hom.left B.hom B.hom (𝟙 S') :=
      IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
    simpa only [Category.id_comp] using hsq.paste_horiz hpb
  · have h1 (z : U ⟶ B) : (Over.map b).map z ≫ (Over.map b).map e.hom ≫ p =
        (Over.map b).map (z ≫ e.hom) ≫ p := by
      rw [← Category.assoc, ← Functor.map_comp]
    rw [h1 (x + y), h1 x, h1 y, add_comp]
    exact hadd_p (x ≫ e.hom) (y ≫ e.hom)
  · have h1 (z : U ⟶ B) : (Over.map b).map z ≫ (Over.map b).map e.hom ≫ p =
        (Over.map b).map (z ≫ e.hom) ≫ p := by
      rw [← Category.assoc, ← Functor.map_comp]
    rw [h1 (a • x), h1 x]
    change (Over.map b).map (((hModB.homModule U).smul a x) ≫ e.hom) ≫ p =
      (hModA.homModule ((Over.map b).obj U)).smul (σ a) ((Over.map b).map (x ≫ e.hom) ≫ p)
    rw [hsmul_e a x]
    exact hsmul_p (σ a) (x ≫ e.hom)

/-- Twisting a `ModuleObj` by `σ` transforms an `IsLieChart` with matrices `m` into one with
matrices `fun c ↦ m (σ c)`. -/
lemma isLieChart_twist {S : Scheme.{0}} {A : Over S} [AddObj A] {O : Type} [Ring O]
    (hMod : ModuleObj O A) {B : CommRingCat} {s : Spec B ⟶ S}
    {ι : Type} [Fintype ι] {U : A.left.Opens} {z : ι → Γ(A.left, U)} {m : O → Matrix ι ι B}
    (hz : letI := hMod; IsLieChart A s U z m) (σ : O →+* O) :
    letI := twistModuleObj hMod σ
    IsLieChart A s U z (fun c ↦ m (σ c)) := by
  have het := hz.isEtaleChart
  have hzero {C : CommRingCat} {φ : B ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t) :=
    hz.zero_landsIn ht
  have hadd {C : CommRingCat} {φ : B ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t)
      {D : CommRingCat} {ψ : C ⟶ D} [IsSqZeroExt ψ] {y x : Over.mk t ⟶ A}
      (hy : IsInfinitesimal ψ y) (hx : IsInfinitesimal ψ x) :=
    hz.tangentCoords_add ht hy hx
  have hsmul {C : CommRingCat} {φ : B ⟶ C} {t : Spec C ⟶ S} (ht : Spec.map φ ≫ s = t)
      {D : CommRingCat} {ψ : C ⟶ D} [IsSqZeroExt ψ] {y : Over.mk t ⟶ A}
      (hy : IsInfinitesimal ψ y) (a : O) :=
    hz.tangentCoords_smul ht hy (σ a)
  let : ModuleObj O A := twistModuleObj hMod σ
  exact ⟨het, fun {C φ t} ht ↦ ⟨hzero ht, fun {D ψ _ y} hy ↦
    ⟨fun a ↦ hsmul ht hy a, fun {x} hx ↦ hadd ht hy hx⟩⟩⟩

/-- Ring endomorphism of `𝓞 E` induced by `g : Gal(E / F)`. -/
def ringOfIntegersHom {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    (g : Gal(E / F)) : 𝓞 E →+* 𝓞 E :=
  New.Arakelov.ringOfIntegersMap g.toRingHom

end BasicHelpers

/-! ## §2. Complex-Fibre Polarized Galois Automorphism on `MarkedPrincipalCMStage` -/

section ComplexGaloisAut

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma exists_galois_automorphism_complex_aux
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (g : Gal(P.E s / P.F)) :
    let A_ℂ := (Over.pullback (Arakelov.complexBase TM.K.val.toRingHom)).obj S.principal.group
    let π := ((Over.mapPullbackAdj (Arakelov.complexBase TM.K.val.toRingHom)).counit.app S.principal.group).left
    let L_ℂ := S.principal.line.pull π
    let a := (P.galOfSubgroup s).symm g
    let perm : Equiv.Perm (P.Φ s × Unit) := (MulAction.toPerm a).prodCongr (Equiv.refl Unit)
    let Q : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
      (LinearMap.pi (fun i ↦ LinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s × Unit ↦ ℂ) (perm i))).toContinuousLinearMap
    ∃ (φ : A_ℂ ⟶ A_ℂ) (m_pol : ℕ),
      IsAdditive φ ∧ m_pol ≠ 0 ∧
      (∀ z, S.uniformisation.expMap z ≫ φ = S.uniformisation.expMap (Q z)) ∧
      m_pol • Pic.pull φ.left L_ℂ.picClass = m_pol • L_ℂ.picClass := by
  intro A_ℂ π L_ℂ a perm Q
  obtain ⟨_, d, J, _, N, hN, emb, upper⟩ := powers
  let base := New.Variety.isGroupBaseChange_counit (Arakelov.complexBase TM.K.val.toRingHom)
    (A := S.principal.group) (O := ℤ)
  have fibrePar : Pic.ParallelogramLaw (A := A_ℂ) L_ℂ.picClass := by
    intro T x y
    have hpoint (z : T ⟶ A_ℂ) :
        Pic.atPoint (A := A_ℂ) (T := T) L_ℂ.picClass z =
          Pic.atPoint (A := S.principal.group)
            (T := (Over.map (Arakelov.complexBase TM.K.val.toRingHom)).obj T)
            S.principal.line.picClass (base.pointEquiv z) :=
      base.atPoint_picClass_pull z
    simp only [hpoint, map_add, map_sub, map_zero]
    exact S.parallelogram (base.pointEquiv x) (base.pointEquiv y)
  have parN : Pic.ParallelogramLaw (A := A_ℂ) N.picClass := by
    intro T x y
    rw [hN]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d] using
      congrArg (d • ·) (fibrePar x y)
  obtain ⟨B, χ, θ, H, pos⟩ := S.uniformisation.appell_humbert emb parN
  let : IsPosRiemann B := pos
  obtain ⟨_, L_up, _, T_up, _, hL_up, ⟨HL⟩, hRT⟩ := upper
  have comp : (N.pow (d + 1)).picClass = (L_up.pow d).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hN, hL_up, smul_smul, smul_smul,
      Nat.mul_comm]
  have Hlat : HasThetaCoords (realLattice (P.E s) Unit)
      (atGeneric (O := ℂ) S.uniformisation.expMap) N B χ θ := S.lattice ▸ H
  have periods := S.uniformisation.atGeneric_add_of_mem
  rw [S.lattice] at periods
  have forms := ((Hlat.pow (d + 1)).riemannForm_eq_of_isFrame (HL.pow d)
    (LineBundle.picClass_eq_iff.mp comp).choose_spec S.uniformisation.holomorphicAt periods).1
  have polarized : B.riemannForm = d • (fockForm (P.Φ s × Unit)).riemannForm := by
    have hm : (d + 1) • B.riemannForm = (d + 1) • (d • (fockForm (P.Φ s × Unit)).riemannForm) := by
      simpa only [map_nsmul, hRT, smul_smul, Nat.mul_comm d (d + 1)] using forms
    apply LinearMap.ext₂
    intro x y
    have he := congrArg (fun R : LinearMap.BilinForm ℝ (P.Φ s × Unit → ℂ) ↦ R x y) hm
    simp only [LinearMap.smul_apply, nsmul_eq_mul] at he ⊢
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) he
  have hd_ne : d ≠ 0 := by
    intro hd0
    let v : P.Φ s × Unit → ℂ := Pi.single (P.basePlaceE s, ()) (1 : ℂ)
    have hv : v ≠ 0 := fun h ↦ (one_ne_zero (α := ℂ)) (by simpa [v] using congrFun h (P.basePlaceE s, ()))
    have hpos : 0 < B.riemannForm v (Complex.I • v) := pos.riemannForm_pos v hv
    rw [polarized, hd0, zero_smul] at hpos
    simp at hpos
  have ha : P.galOfSubgroup s a = g := (P.galOfSubgroup s).apply_symm_apply g
  have image (r : Unit → P.E s) : Q (realImage r) = realImage (fun i ↦ g (r i)) := by
    funext i
    change realImage r (a • i.1, i.2) = realImage (fun i ↦ g (r i)) _
    simp only [realImage_apply, WeilData.val_scaleIdele_fst, P.phi_smul, ha,
      Parameters.weilData_j_eq, g.commutes]
  have lattice (l) (hl : l ∈ S.uniformisation.lattice) : Q l ∈ S.uniformisation.lattice := by
    rw [S.lattice] at hl ⊢
    obtain ⟨r, hr, rfl⟩ := mem_realLattice.mp hl
    refine mem_realLattice.mpr ⟨_, ?_, (image r).symm⟩
    intro i
    exact ha ▸ P.finiteImage_galOfSubgroup_mem (s := s) a (hr i)
  have iso (x y : P.Φ s × Unit → ℂ) : fockForm _ (Q x) (Q y) = fockForm _ x y :=
    Equiv.sum_comp perm (fun i ↦ star (x i) * y i)
  have form (x y) : B.riemannForm (Q x) (Q y) = B.riemannForm x y := by
    rw [polarized]
    simp only [LinearMap.smul_apply, riemannForm_def, iso]
  obtain ⟨φ, hφ, hQ⟩ := exists_period_endomorphism S.uniformisation H emb parN Q lattice form
  -- Show `(N.pow 2).pull φ.left` has the exact same `(2 • B, χ ^ 2)` theta coordinates as `N.pow 2`.
  have hsq_char (l : P.Φ s × Unit → ℂ) (hl : l ∈ S.uniformisation.lattice) : χ l ^ 2 = 1 := by
    let minus := -ContinuousLinearMap.id ℂ (P.Φ s × Unit → ℂ)
    have hbase (z) : atGeneric S.uniformisation.expMap (minus z) =
        atGeneric S.uniformisation.expMap z ≫ (-𝟙 A_ℂ).left := by
      change (SemiCartesianMonoidalCategory.toUnit _ ≫ S.uniformisation.expMap (-z)).left =
        (SemiCartesianMonoidalCategory.toUnit _ ≫ S.uniformisation.expMap z).left ≫ (-𝟙 A_ℂ).left
      rw [map_neg, ← Over.comp_left, Category.assoc]
      refine congrArg CommaMorphism.left ?_
      rw [AddGrpObj.comp_neg (S.uniformisation.expMap z) (𝟙 A_ℂ), Category.comp_id]
    have heq : (N.pull (-𝟙 A_ℂ).left).picClass = N.picClass := by
      have h := parN.isSymmetric (𝟙 A_ℂ)
      rw [← Pic.pull_picClass]
      simpa only [Pic.atPoint, Over.id_left, Pic.pull_id] using h
    have G := H.pull minus hbase (fun l h ↦ S.uniformisation.lattice.neg_mem h)
    have he := (G.riemannForm_eq_of_isFrame H (LineBundle.picClass_eq_iff.mp heq).choose_spec
      S.uniformisation.holomorphicAt S.uniformisation.atGeneric_add_of_mem).2.1 l hl
    change χ (-l) = χ l at he
    have h0 := H.isAppellHumbert.semicharacter 0 S.uniformisation.lattice.zero_mem 0
      S.uniformisation.lattice.zero_mem
    have hz : χ 0 = 1 := by
      simp at h0
      exact mul_left_cancel₀ (H.isAppellHumbert.ne_zero S.uniformisation.lattice.zero_mem)
        (h0.symm.trans (mul_one _).symm)
    have hi := H.isAppellHumbert.semicharacter l hl (-l) (S.uniformisation.lattice.neg_mem hl)
    simpa [hz, he, sq] using hi.symm
  have hH2 := H.pow 2
  let B' : RealComplexForm (P.Φ s × Unit → ℂ) := (2 : ℕ) • B
  let ξ := χ ^ 2
  have hbase_Q (z : P.Φ s × Unit → ℂ) :
      atGeneric S.uniformisation.expMap (Q z) = atGeneric S.uniformisation.expMap z ≫ φ.left := by
    change (SemiCartesianMonoidalCategory.toUnit _ ≫ S.uniformisation.expMap (Q z)).left =
      (SemiCartesianMonoidalCategory.toUnit _ ≫ S.uniformisation.expMap z).left ≫ φ.left
    rw [← hQ z, Over.comp_left, Over.comp_left, Over.comp_left, Category.assoc]
  have hH2_pulled := hH2.pull Q hbase_Q lattice
  have form' : RealComplexForm.riemannForm (B'.pullForm Q) = B'.riemannForm := by
    apply LinearMap.ext₂; intro x y; simp [B', riemannForm_pullForm, form]
  have hchar (l : P.Φ s × Unit → ℂ) (hl : l ∈ S.uniformisation.lattice) : (ξ ∘ Q) l = ξ l := by
    simp only [ξ, Function.comp_apply, Pi.pow_apply, hsq_char l hl, hsq_char (Q l) (lattice l hl)]
  have hH2_match : HasThetaCoords S.uniformisation.lattice
      (atGeneric (O := ℂ) S.uniformisation.expMap) ((N.pow 2).pull φ.left) B' ξ _ :=
    ⟨hH2_pulled.isLinearSystem, hH2.isAppellHumbert,
      fun i ↦ hH2_pulled.isAppellHumbert.exp_mul_mem_thetaSpace hH2.isAppellHumbert form' hchar
        (hH2_pulled.mem_thetaSpace i),
      fun z ↦ (hH2_pulled.hasFieldCoords z).smul (by simp)⟩
  have hpicN2 : ((N.pow 2).pull φ.left).picClass = (N.pow 2).picClass :=
    picClass_eq_of_matching_factors S.uniformisation emb parN hH2_match hH2 (fun _ _ ↦ rfl)
  refine ⟨φ, 2 * d, hφ, mul_ne_zero two_ne_zero hd_ne, hQ, ?_⟩
  rw [← Pic.pull_picClass, LineBundle.picClass_pow, hN, smul_smul, map_nsmul] at hpicN2
  exact hpicN2

/-- **Complex-fibre `g`-semilinear polarized Galois automorphism on `MarkedPrincipalCMStage`:**
Produces an additive isomorphism `e_ℂ : A_ℂ ≅ A_ℂ` (`IsLinear (R := 𝓞 (P.E s))` with `g`-twisted
target!) preserving `m_pol • L_ℂ.picClass` for an explicit `m_pol ≠ 0`. -/
theorem exists_galois_automorphism_complex
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (g : Gal(P.E s / P.F)) :
    let A_ℂ := (Over.pullback (Arakelov.complexBase TM.K.val.toRingHom)).obj S.principal.group
    let π := ((Over.mapPullbackAdj (Arakelov.complexBase TM.K.val.toRingHom)).counit.app S.principal.group).left
    let L_ℂ := S.principal.line.pull π
    letI : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
    ∃ (e : A_ℂ ≅ A_ℂ) (m_pol : ℕ),
      @IsLinear _ _ _ _ _ _ _ (inferInstance : ModuleObj (𝓞 (P.E s)) A_ℂ)
        (twistModuleObj (inferInstance : ModuleObj (𝓞 (P.E s)) A_ℂ) (ringOfIntegersHom g)) e.hom ∧
      m_pol ≠ 0 ∧
      m_pol • Pic.pull e.hom.left L_ℂ.picClass = m_pol • L_ℂ.picClass := by
  intro A_ℂ π L_ℂ
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  obtain ⟨φ, m_pol, hφ_add, hm_ne, hφ_Q, hφ_pol⟩ := exists_galois_automorphism_complex_aux S powers g
  obtain ⟨ψ, -, -, -, hψ_Q, -⟩ := exists_galois_automorphism_complex_aux S powers g.symm
  have hsep : IsSeparatingFamily (fun z ↦ (S.uniformisation.expMap z).left) :=
    isSeparatingFamily_atGeneric_of_surjective (O := ℂ) S.uniformisation.surjective
  have hperm_inv :
      ((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g)).prodCongr (Equiv.refl Unit)) ∘
      ((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g.symm)).prodCongr (Equiv.refl Unit)) = id := by
    funext ⟨i, ⟨⟩⟩
    apply Prod.ext
    · simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, MulAction.toPerm_apply,
        id_eq]
      rw [← mul_smul, ← map_mul, show g * g.symm = 1 from AlgEquiv.ext fun x ↦ g.apply_symm_apply x,
        map_one, one_smul]
    · rfl
  have hperm_inv' :
      ((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g.symm)).prodCongr (Equiv.refl Unit)) ∘
      ((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g)).prodCongr (Equiv.refl Unit)) = id := by
    funext ⟨i, ⟨⟩⟩
    apply Prod.ext
    · simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, MulAction.toPerm_apply,
        id_eq]
      rw [← mul_smul, ← map_mul, show g.symm * g = 1 from AlgEquiv.ext fun x ↦ g.symm_apply_apply x,
        map_one, one_smul]
    · rfl
  have hφψ : φ ≫ ψ = 𝟙 A_ℂ := by
    apply hsep.hom_ext
    intro z
    rw [← Category.assoc, hφ_Q, hψ_Q, Category.comp_id]
    congr 1
    funext ⟨i, ⟨⟩⟩
    change z (((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g)).prodCongr (Equiv.refl Unit))
      (((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g.symm)).prodCongr (Equiv.refl Unit)) (i, ()))) = z (i, ())
    exact congrArg z (congrFun hperm_inv (i, ()))
  have hψφ : ψ ≫ φ = 𝟙 A_ℂ := by
    apply hsep.hom_ext
    intro z
    rw [← Category.assoc, hψ_Q, hφ_Q, Category.comp_id]
    congr 1
    funext ⟨i, ⟨⟩⟩
    change z (((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g.symm)).prodCongr (Equiv.refl Unit))
      (((MulAction.toPerm (β := P.Φ s) ((P.galOfSubgroup s).symm g)).prodCongr (Equiv.refl Unit)) (i, ()))) = z (i, ())
    exact congrArg z (congrFun hperm_inv' (i, ()))
  let e : A_ℂ ≅ A_ℂ := ⟨φ, ψ, hφψ, hψφ⟩
  -- Prove `g`-semilinearity of `φ` on `S.uniformisation.expMap z` via `S.cm_marked`.
  have hcmℂ (b : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ) :
      S.uniformisation.expMap (cmActionFock (P.E s) Unit b z) = b • S.uniformisation.expMap z := by
    let g_bc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group)
      (Arakelov.complexBase TM.K.val.toRingHom)
    apply g_bc.pointEquiv.injective
    apply (cancel_epi (complexBaseIso TM.K.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact S.cm_marked b z
  have hlin : @IsLinear _ _ _ _ _ _ _ (inferInstance : ModuleObj (𝓞 (P.E s)) A_ℂ)
      (twistModuleObj (inferInstance : ModuleObj (𝓞 (P.E s)) A_ℂ) (ringOfIntegersHom g)) e.hom := by
    refine isLinear_twist_mk inferInstance (ringOfIntegersHom g) hφ_add fun b ↦ ?_
    apply hsep.hom_ext
    intro z
    change S.uniformisation.expMap z ≫ (b • 𝟙 A_ℂ) ≫ φ =
      S.uniformisation.expMap z ≫ ((ringOfIntegersHom g b) • φ)
    have hL : S.uniformisation.expMap z ≫ (b • 𝟙 A_ℂ) ≫ φ =
        (b • S.uniformisation.expMap z) ≫ φ := by
      rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id]
    have hR : S.uniformisation.expMap z ≫ ((ringOfIntegersHom g b) • φ) =
        (ringOfIntegersHom g b) • (S.uniformisation.expMap z ≫ φ) := by
      rw [ModuleObj.comp_smul]
    rw [hL, hR, ← hcmℂ b z, hφ_Q, hφ_Q, ← hcmℂ (ringOfIntegersHom g b)]
    congr 1
    funext ⟨i, ⟨⟩⟩
    change Φ ((P.galOfSubgroup s).symm g • i) (b : P.E s) * z ((P.galOfSubgroup s).symm g • i, ()) =
      Φ i (g (b : P.E s)) * z ((P.galOfSubgroup s).symm g • i, ())
    rw [P.phi_smul, (P.galOfSubgroup s).apply_symm_apply g]
  exact ⟨e, m_pol, hlin, hm_ne, hφ_pol⟩

end ComplexGaloisAut

/-! ## §3. Number-Field Descent of the Polarized Galois Automorphism & Unconditional Within-Row Constancy -/

section RowConstancy

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Number-field descent of the complex `(2 * d)`-polarized Galois automorphism:**
Spreads `(e_ℂ, e_ℂ⁻¹)` via `exists_linear_comparison_coefficients` and the `m_pol`-polarization
frame via `exists_frame_coefficients`, then specializes to a number field `L ≥ R.field` via
`exists_specialization_fixing_algebraic_values`, producing a generic-fibre `m_pol`-polarized
`g`-semilinear comparison `(X, p_X, q_X)` over `Spec (of L)` ready for `MarkedScaledGenericTwist`! -/
theorem exists_numberField_polarized_galois_automorphism
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (g : Gal(P.E s / P.F)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
      (A_L : Over (Spec (of (𝓞 L)))) (_ : AddObj A_L) (_ : UniversallyClosed A_L.hom)
      (d : ℕ) (_ : SmoothOfRelativeDimension d A_L.hom)
      (hModA : ModuleObj (𝓞 (P.E s)) A_L)
      (p_ext : (Over.map (letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra;
        intBase TM.K L)).obj A_L ⟶ S.principal.group)
      (_ : letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra
        letI := S.action; letI := hModA
        IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
      (X : Over (Spec (of L))) (_ : AddObj X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p_X : (Over.map (genericBase L)).obj X ⟶ A_L)
      (q_X : (Over.map (genericBase L)).obj X ⟶ A_L)
      (m_pol : ℕ),
      m_pol ≠ 0 ∧
      (letI := hModA; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X) ∧
      (letI := twistModuleObj hModA (ringOfIntegersHom g);
        IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q_X) ∧
      m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
        m_pol • (S.principal.line.pull (p_X.left ≫ p_ext.left)).picClass := by
  let : NumberField R.field := R.numberField
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  -- Step 1: Generic fibre `A_gen` of `S.principal.group` over `Spec (of R.field)`.
  let incKF : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let b_genF : Spec (of R.field) ⟶ Spec (of (𝓞 TM.K)) :=
    specMap (incKF.comp (algebraMap (𝓞 TM.K) TM.K))
  let A_gen : Over (Spec (of R.field)) := (Over.pullback b_genF).obj S.principal.group
  let hbc_gen := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) b_genF
  let c_gen : (Over.map b_genF).obj A_gen ⟶ S.principal.group :=
    (Over.mapPullbackAdj b_genF).counit.app S.principal.group
  -- Step 2: Complex fibre `A_ℂ` and polarized `g`-semilinear automorphism `e_ℂ : A_ℂ ≅ A_ℂ`.
  let A_ℂ := (Over.pullback (Arakelov.complexBase TM.K.val.toRingHom)).obj S.principal.group
  let c_ℂ : (Over.map (Arakelov.complexBase TM.K.val.toRingHom)).obj A_ℂ ⟶ S.principal.group :=
    (Over.mapPullbackAdj (Arakelov.complexBase TM.K.val.toRingHom)).counit.app S.principal.group
  let hbc_ℂ := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group)
    (Arakelov.complexBase TM.K.val.toRingHom)
  obtain ⟨e_ℂ, m_pol, he_ℂ_lin, hm_pol, he_ℂ_pol⟩ := exists_galois_automorphism_complex S powers g
  -- Factor `A_ℂ ⟶ S.principal.group` through `A_gen` along `specMap R.field.val.toRingHom`.
  have hcomp_F : specMap R.field.val.toRingHom ≫ b_genF = Arakelov.complexBase TM.K.val.toRingHom := by
    change Spec.map (ofHom R.field.val.toRingHom) ≫
        Spec.map (ofHom (incKF.comp (algebraMap (𝓞 TM.K) TM.K))) =
      Spec.map (ofHom (TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x; rfl
  obtain ⟨p_ℂ, hp_ℂ, hp_ℂ_fac⟩ :=
    ModelDescent.factor_linear_base_change (specMap R.field.val.toRingHom) b_genF hcomp_F hbc_ℂ
  -- Build `q_ℂ : (Over.map (specMap R.field.val.toRingHom)).obj A_ℂ ⟶ A_gen_tw` from `e_ℂ`.
  let q_ℂ : (Over.map (specMap R.field.val.toRingHom)).obj A_ℂ ⟶ A_gen :=
    (Over.map (specMap R.field.val.toRingHom)).map e_ℂ.hom ≫ p_ℂ
  have hq_ℂ : letI := twistModuleObj (inferInstance : ModuleObj (𝓞 (P.E s)) A_gen) (ringOfIntegersHom g)
      IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap R.field.val.toRingHom) q_ℂ :=
    isGroupBaseChange_precomp_twist inferInstance inferInstance hp_ℂ (ringOfIntegersHom g) e_ℂ he_ℂ_lin
  -- Step 3: Spread `(p_ℂ, q_ℂ)` to a finitely generated `R.field`-subalgebra `R₁ ⊆ ℂ` via
  -- `exists_linear_comparison_coefficients`!
  obtain ⟨s₁, hs₁⟩ :=
    @ModelDescent.exists_linear_comparison_coefficients R.field R.field ℂ (𝓞 (P.E s)) _ _ _ _
      R.field.val.toRingHom R.field.val.toRingHom A_gen A_gen inferInstance inferInstance inferInstance
      (twistModuleObj (inferInstance : ModuleObj (𝓞 (P.E s)) A_gen) (ringOfIntegersHom g))
      A_ℂ inferInstance inferInstance p_ℂ q_ℂ hp_ℂ hq_ℂ
  let R₁ : Subalgebra R.field ℂ := Algebra.adjoin R.field (s₁ : Set ℂ)
  have hR₁_fg : R₁.FG := Subalgebra.fg_adjoin_finset s₁
  have hR₁_ft_F : Algebra.FiniteType R.field R₁ := (Subalgebra.fg_iff_finiteType R₁).mp hR₁_fg
  have hR₁_noeth : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing R.field R₁
  let i₁ : R₁ →+* ℂ := R₁.val.toRingHom
  let a₁ : R.field →+* R₁ := algebraMap R.field R₁
  have hi₁_comp : i₁.comp a₁ = R.field.val.toRingHom := R₁.val.comp_algebraMap
  have hmem₁ : ∀ x ∈ s₁, x ∈ i₁.range := fun x hx ↦
    ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  obtain ⟨e₁, he₁_lin, u₁, hu₁, hu₁_p, hu₁_q⟩ :=
    hs₁ R₁ i₁ a₁ a₁ Subtype.val_injective hi₁_comp hi₁_comp hmem₁
  let H₁ : Over (Spec (of R₁)) := (Over.pullback (specMap a₁)).obj A_gen
  let π₁ : H₁.left ⟶ A_gen.left := pullback.fst A_gen.hom (specMap a₁)
  -- Step 4: Spread the `m_pol`-polarization frame to a finitely generated `R₁`-subalgebra `R₀ ⊆ ℂ`!
  have : IsLocallyNoetherian H₁.left := LocallyOfFiniteType.isLocallyNoetherian H₁.hom
  have : CompactSpace H₁.left := QuasiCompact.compactSpace_of_compactSpace H₁.hom
  have : IsNoetherian H₁.left := ⟨⟩
  let L_H1 := (S.principal.line.pull (π₁ ≫ c_gen.left)).pow m_pol
  obtain ⟨T_fin, L_fin, hL_fin_pic⟩ := exists_fintype_picClass_eq L_H1
  let M₁ : LineBundle H₁.left (T_fin × T_fin) := (L_fin.pull e₁.hom.left).mul L_fin.inv
  have hM₁_ℂ_pic : (M₁.pull u₁.left).picClass = 0 := by
    have hp_ℂ_c : p_ℂ.left ≫ c_gen.left = c_ℂ.left := hp_ℂ_fac
    have hu₁_c : u₁.left ≫ π₁ ≫ c_gen.left = c_ℂ.left := by
      rw [← Category.assoc, hu₁_p, hp_ℂ_c]
    have hu₁_ec : u₁.left ≫ e₁.hom.left ≫ π₁ ≫ c_gen.left = e_ℂ.hom.left ≫ c_ℂ.left := by
      rw [← Category.assoc e₁.hom.left, ← Category.assoc u₁.left, hu₁_q]
      change (e_ℂ.hom.left ≫ p_ℂ.left) ≫ c_gen.left = _
      rw [Category.assoc, hp_ℂ_c]
    have hL_pull_pic (f : A_ℂ.left ⟶ H₁.left) :
        (L_fin.pull f).picClass = m_pol • (S.principal.line.pull (f ≫ π₁ ≫ c_gen.left)).picClass := by
      rw [← Pic.pull_picClass, hL_fin_pic, LineBundle.picClass_pow, map_nsmul,
        ← Pic.pull_picClass, ← Pic.pull_comp, Pic.pull_picClass]
    have h1 : (M₁.pull u₁.left).picClass =
        (L_fin.pull (u₁.left ≫ e₁.hom.left)).picClass - (L_fin.pull u₁.left).picClass := by
      change ((L_fin.pull e₁.hom.left).pull u₁.left).picClass - (L_fin.pull u₁.left).picClass = _
      rw [LineBundle.pull_comp]
    rw [h1, hL_pull_pic (u₁.left ≫ e₁.hom.left), hL_pull_pic u₁.left,
      Category.assoc u₁.left, hu₁_ec, hu₁_c]
    have hcomp_pic : (S.principal.line.pull (e_ℂ.hom.left ≫ c_ℂ.left)).picClass =
        Pic.pull e_ℂ.hom.left (S.principal.line.pull c_ℂ.left).picClass := by
      rw [← Pic.pull_picClass, Pic.pull_comp, Pic.pull_picClass]
    rw [hcomp_pic, he_ℂ_pol, sub_self]
  obtain ⟨f_ℂ, hf_ℂ⟩ := LineBundle.picClass_eq_iff.mp
    (hM₁_ℂ_pic.trans (LineBundle.picClass_one (X := A_ℂ.left)).symm)
  have hf_ℂ' : (M₁.pull u₁.left).IsFrame (fun p ↦ f_ℂ (p, ())) := by
    refine ⟨⟨fun p ↦ (hf_ℂ.1.1 (p, ())).mono (by simp), fun p q A t hp hq ↦ ?_⟩,
      fun p A t hp ↦ hf_ℂ.2 (p, ()) A t (by simpa using hp)⟩
    simpa using hf_ℂ.1.2 (p, ()) (q, ()) A t (by simpa using hp) (by simpa using hq)
  let : Algebra R₁ ℂ := i₁.toAlgebra
  have hcart₁ : IsPullback u₁.left A_ℂ.hom H₁.hom (specMap (algebraMap R₁ ℂ)) := hu₁.isPullback
  obtain ⟨R₀, hR₀_fg, g₀, hg₀, -⟩ :=
    ModelDescent.exists_frame_coefficients H₁.hom M₁ A_ℂ.hom u₁.left hcart₁ _ hf_ℂ'
  -- Step 5: Specialize `R₀` to a number field `L ≥ R.field` fixing `R.field`!
  have hR₁_ft_Q : Algebra.FiniteType ℚ R₁ :=
    (Module.Finite.finiteType (R := ℚ) (A := R.field)).trans hR₁_ft_F
  have hR₀_ft_Q : Algebra.FiniteType ℚ R₀ :=
    hR₁_ft_Q.trans ((Subalgebra.fg_iff_finiteType R₀).mp hR₀_fg)
  let f₀ : R₀ →ₐ[ℚ] ℂ := R₀.val.restrictScalars ℚ
  obtain ⟨L, hL_fd, σ₀, hσ₀_fix⟩ := ERH.CMReduction.exists_specialization_fixing_algebraic_values f₀
  let : NumberField L := { to_finiteDimensional := hL_fd }
  have le : R.field ≤ L := by
    intro x hx
    let x₀ : R₀ := algebraMap R₁ R₀ (a₁ ⟨x, hx⟩)
    have hx₀_val : f₀ x₀ = x := rfl
    have hx_alg : IsAlgebraic ℚ (f₀ x₀) := by
      rw [hx₀_val]
      exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨x, hx⟩ : R.field)).algHom R.field.val
    have hfix := hσ₀_fix x₀ hx_alg
    rw [hx₀_val] at hfix
    rw [← hfix]
    exact (σ₀ x₀).property
  have hσ₀_F : σ₀.comp ((algebraMap R₁ R₀).comp a₁) = (IntermediateField.inclusion le).toRingHom := by
    ext x
    have hx_alg : IsAlgebraic ℚ (f₀ (algebraMap R₁ R₀ (a₁ x))) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom R.field.val
    exact hσ₀_fix (algebraMap R₁ R₀ (a₁ x)) hx_alg
  -- Step 6: Base-change `S.toIntegralCMStage powers` to `L` to get `A_L / Spec (𝓞 L)`, and pull back
  -- `(e₁, g₀)` along `specMap σ₀ : Spec (of L) ⟶ Spec (of R₀)`!
  let extK : TM.K ≤ L := R.extendsModel.trans le
  let : Algebra TM.K L := (IntermediateField.inclusion extK).toAlgebra
  let M_stage := toIntegralCMStage S powers
  obtain ⟨M_L, hbc_ML, -, -⟩ := M_stage.exists_overfield_with_same_section_over extK
  let A_L := M_L.principal.group
  let hModA : ModuleObj (𝓞 (P.E s)) A_L := M_L.action
  obtain ⟨j_L, π_L, hπ_L⟩ := hbc_ML
  have hbase_L : specMap (ringOfIntegersIncl j_L) = intBase TM.K L := rfl
  let p_ext : (Over.map (intBase TM.K L)).obj A_L ⟶ S.principal.group :=
    Over.homMk π_L.left (hbase_L ▸ Over.w π_L)
  have hp_ext : letI := hModA; IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext := by
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA
    cases hbase_L
    have : p_ext = π_L := Over.OverMorphism.ext rfl
    rwa [this]
  have hsmA : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_L.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hp_ext.isPullback
      powers.relativeDimension
  -- Generic fibre `X := (Over.pullback (genericBase L)).obj A_L` over `Spec (of L)`.
  let : ModuleObj (𝓞 (P.E s)) A_L := hModA
  let X : Over (Spec (of L)) := (Over.pullback (genericBase L)).obj A_L
  let p_X : (Over.map (genericBase L)).obj X ⟶ A_L :=
    (Over.mapPullbackAdj (genericBase L)).counit.app A_L
  have hp_X : IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X :=
    Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_L) (genericBase L)
  -- Identify `X` with `(Over.pullback (specMap σ₀)).obj H₀` (`H₀ := pullback H₁ (Spec R₀)`).
  let b₀ : Spec (of R₀) ⟶ Spec (of R₁) := specMap (algebraMap R₁ R₀)
  let b_σ : Spec (of L) ⟶ Spec (of R₁) := specMap (σ₀.comp (algebraMap R₁ R₀))
  have hb_σ_eq : specMap σ₀ ≫ b₀ = b_σ := (Spec.map_comp _ _).symm
  have hb_base : b_σ ≫ specMap a₁ ≫ b_genF = genericBase L ≫ intBase TM.K L := by
    change Spec.map (ofHom (σ₀.comp (algebraMap R₁ R₀))) ≫
        Spec.map (ofHom a₁) ≫ Spec.map (ofHom (incKF.comp (algebraMap (𝓞 TM.K) TM.K))) =
      Spec.map (ofHom (algebraMap (𝓞 L) L)) ≫ Spec.map (ofHom (algebraMap (𝓞 TM.K) (𝓞 L)))
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    have h1 := RingHom.congr_fun hσ₀_F (incKF (algebraMap (𝓞 TM.K) TM.K x))
    exact congrArg L.val h1
  -- Pull `e₁` from `H₁` along `b_σ : Spec L ⟶ Spec R₁` to obtain `e_L : X ≅ X_tw`!
  let X_R1 : Over (Spec (of L)) := (Over.pullback b_σ).obj H₁
  let c_R1 : (Over.map b_σ).obj X_R1 ⟶ H₁ := (Over.mapPullbackAdj b_σ).counit.app H₁
  let hc_R1 := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := H₁) b_σ
  let hH1_bc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_gen) (specMap a₁)
  -- Compose `X_R1 → H₁ → A_gen → S.principal.group` and compare with `X → A_L → S.principal.group`.
  obtain ⟨r_X1, hr_X1, hr_X1_left⟩ :=
    ModelDescent.compose_linear_base_changes (d := b_σ ≫ specMap a₁) rfl hc_R1 hH1_bc
  obtain ⟨r_X1S, hr_X1S, hr_X1S_left⟩ :=
    ModelDescent.compose_linear_base_changes (d := genericBase L ≫ intBase TM.K L)
      (by rw [Category.assoc, hb_base]) hr_X1 hbc_gen
  obtain ⟨r_XS, hr_XS, hr_XS_left⟩ :=
    letI := hModA
    ModelDescent.compose_linear_base_changes (d := genericBase L ≫ intBase TM.K L) rfl hp_X hp_ext
  obtain ⟨iso_X, hiso_X_lin, hiso_X_left⟩ := ModelDescent.exists_linearIso_over_model hr_XS hr_X1S
  -- Pull `e₁ : H₁ ≅ J₁` along `b_σ` to `e_R1 : X_R1 ≅ X_R1_tw`.
  let e_R1 : X_R1 ≅ X_R1 := (Over.pullback b_σ).mapIso e₁
  have he_R1_lin : @IsLinear _ _ _ _ _ _ _ (inferInstance : ModuleObj (𝓞 (P.E s)) X_R1)
      (twistModuleObj (inferInstance : ModuleObj (𝓞 (P.E s)) X_R1) (ringOfIntegersHom g)) e_R1.hom := by
    have hnat : c_R1.left ≫ e₁.hom.left = e_R1.hom.left ≫ c_R1.left :=
      (congrArg CommaMorphism.left ((Over.mapPullbackAdj b_σ).counit.naturality e₁.hom)).symm
    have hpt {T : Over (Spec (of L))} (y : T ⟶ X_R1) :
        hc_R1.pointEquiv (y ≫ e_R1.hom) = hc_R1.pointEquiv y ≫ e₁.hom := by
      apply Over.OverMorphism.ext
      change (y.left ≫ e_R1.hom.left) ≫ c_R1.left = (y.left ≫ c_R1.left) ≫ e₁.hom.left
      rw [Category.assoc, Category.assoc, hnat]
    have hadd_pt {T : Over (Spec (of L))} (x y : T ⟶ X_R1) :
        (x + y) ≫ e_R1.hom = x ≫ e_R1.hom + y ≫ e_R1.hom := by
      have : IsAdditive e₁.hom := he₁_lin.toIsAddMonHom
      apply hc_R1.pointEquiv.injective
      rw [hpt (x + y), map_add, map_add, add_comp, hpt x, hpt y]
    have hzero_pt {T : Over (Spec (of L))} : (0 : T ⟶ X_R1) ≫ e_R1.hom = 0 := by
      have h := hadd_pt (0 : T ⟶ X_R1) 0
      rw [add_zero] at h
      exact left_eq_add.mp h
    have hadd : IsAdditive e_R1.hom := ⟨by simpa [Hom.zero_def] using hzero_pt (T := 𝟙_ _), by
      have h := hadd_pt (T := X_R1 ⊗ X_R1) (CartesianMonoidalCategory.fst _ _)
        (CartesianMonoidalCategory.snd _ _)
      simpa [Hom.add_def, Category.assoc, CartesianMonoidalCategory.lift_map] using h⟩
    refine isLinear_twist_mk inferInstance (ringOfIntegersHom g) hadd fun a ↦ ?_
    apply hc_R1.pointEquiv.injective
    have h1 := hpt (a • 𝟙 X_R1)
    have h2 := hpt (𝟙 X_R1)
    have hsm1 : hc_R1.pointEquiv (a • 𝟙 X_R1) = a • hc_R1.pointEquiv (𝟙 X_R1) :=
      (hc_R1.linear (U := X_R1)).map_smul a (𝟙 X_R1)
    have hsm2 : hc_R1.pointEquiv ((ringOfIntegersHom g a) • e_R1.hom) =
        (ringOfIntegersHom g a) • hc_R1.pointEquiv e_R1.hom :=
      (hc_R1.linear (U := X_R1)).map_smul (ringOfIntegersHom g a) e_R1.hom
    rw [h1, hsm1, hsm2]
    have he1_id : (a • 𝟙 H₁) ≫ e₁.hom = (ringOfIntegersHom g a) • e₁.hom := he₁_lin.smul_id_comp a
    have he1_smul : (a • hc_R1.pointEquiv (𝟙 X_R1)) ≫ e₁.hom =
        (ringOfIntegersHom g a) • (hc_R1.pointEquiv (𝟙 X_R1) ≫ e₁.hom) := by
      calc (a • hc_R1.pointEquiv (𝟙 X_R1)) ≫ e₁.hom
          = (a • (hc_R1.pointEquiv (𝟙 X_R1) ≫ 𝟙 H₁)) ≫ e₁.hom := by rw [Category.comp_id]
        _ = (hc_R1.pointEquiv (𝟙 X_R1) ≫ (a • 𝟙 H₁)) ≫ e₁.hom := by rw [ModuleObj.comp_smul]
        _ = hc_R1.pointEquiv (𝟙 X_R1) ≫ ((a • 𝟙 H₁) ≫ e₁.hom) := Category.assoc _ _ _
        _ = hc_R1.pointEquiv (𝟙 X_R1) ≫ ((ringOfIntegersHom g a) • e₁.hom) := by rw [he1_id]
        _ = (ringOfIntegersHom g a) • (hc_R1.pointEquiv (𝟙 X_R1) ≫ e₁.hom) :=
            ModuleObj.comp_smul _ _ _
    rw [he1_smul, ← h2, Category.id_comp]
  -- Conjugate `e_R1` by `iso_X : X ≅ X_R1` to get `φ_L : X ≅ X_tw`, and set `q_X := φ_L.hom ≫ p_X`!
  let φ_L : X ≅ X := iso_X ≪≫ e_R1 ≪≫ iso_X.symm
  have hφ_L_lin : @IsLinear _ _ _ _ _ _ _ (inferInstance : ModuleObj (𝓞 (P.E s)) X)
      (twistModuleObj (inferInstance : ModuleObj (𝓞 (P.E s)) X) (ringOfIntegersHom g)) φ_L.hom := by
    have hiso_inv_add : IsAdditive iso_X.inv := inferInstance
    have hiso_id (a : 𝓞 (P.E s)) : (a • 𝟙 X) ≫ iso_X.hom = a • iso_X.hom :=
      hiso_X_lin.smul_id_comp a
    have hiso_inv_smul (a : 𝓞 (P.E s)) : (a • 𝟙 X_R1) ≫ iso_X.inv = a • iso_X.inv := by
      rw [← cancel_mono iso_X.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      calc a • 𝟙 X_R1 = a • (iso_X.inv ≫ iso_X.hom) := by rw [Iso.inv_hom_id]
        _ = iso_X.inv ≫ (a • iso_X.hom) := (ModuleObj.comp_smul iso_X.inv a iso_X.hom).symm
        _ = iso_X.inv ≫ ((a • 𝟙 X) ≫ iso_X.hom) := by rw [hiso_id]
        _ = (iso_X.inv ≫ (a • 𝟙 X)) ≫ iso_X.hom := (Category.assoc _ _ _).symm
        _ = (a • iso_X.inv) ≫ iso_X.hom := by rw [ModuleObj.comp_smul, Category.comp_id]
    have hadd_φ : IsAdditive φ_L.hom := by
      have : IsAdditive iso_X.hom := hiso_X_lin.toIsAddMonHom
      have : IsAdditive e_R1.hom := he_R1_lin.toIsAddMonHom
      change IsAdditive (iso_X.hom ≫ e_R1.hom ≫ iso_X.inv)
      infer_instance
    refine isLinear_twist_mk inferInstance (ringOfIntegersHom g) hadd_φ fun a ↦ ?_
    change (a • 𝟙 X) ≫ iso_X.hom ≫ e_R1.hom ≫ iso_X.inv =
      (ringOfIntegersHom g a) • (iso_X.hom ≫ e_R1.hom ≫ iso_X.inv)
    have heR1_id : (a • 𝟙 X_R1) ≫ e_R1.hom = (ringOfIntegersHom g a) • e_R1.hom :=
      he_R1_lin.smul_id_comp a
    calc (a • 𝟙 X) ≫ iso_X.hom ≫ e_R1.hom ≫ iso_X.inv
        = ((a • 𝟙 X) ≫ iso_X.hom) ≫ e_R1.hom ≫ iso_X.inv := by rw [Category.assoc]
      _ = (a • iso_X.hom) ≫ e_R1.hom ≫ iso_X.inv := by rw [hiso_id]
      _ = (iso_X.hom ≫ (a • 𝟙 X_R1)) ≫ e_R1.hom ≫ iso_X.inv := by
          rw [ModuleObj.comp_smul, Category.comp_id]
      _ = iso_X.hom ≫ ((a • 𝟙 X_R1) ≫ e_R1.hom) ≫ iso_X.inv := by
          rw [Category.assoc, Category.assoc]
      _ = iso_X.hom ≫ ((ringOfIntegersHom g a) • e_R1.hom) ≫ iso_X.inv := by rw [heR1_id]
      _ = iso_X.hom ≫ (e_R1.hom ≫ ((ringOfIntegersHom g a) • 𝟙 X_R1)) ≫ iso_X.inv := by
          rw [ModuleObj.comp_smul, Category.comp_id]
      _ = iso_X.hom ≫ e_R1.hom ≫ ((ringOfIntegersHom g a) • 𝟙 X_R1) ≫ iso_X.inv := by
          rw [Category.assoc]
      _ = iso_X.hom ≫ e_R1.hom ≫ ((ringOfIntegersHom g a) • iso_X.inv) := by rw [hiso_inv_smul]
      _ = (ringOfIntegersHom g a) • (iso_X.hom ≫ e_R1.hom ≫ iso_X.inv) := by
          rw [ModuleObj.comp_smul, ModuleObj.comp_smul]
  let q_X : (Over.map (genericBase L)).obj X ⟶ A_L :=
    (Over.map (genericBase L)).map φ_L.hom ≫ p_X
  have hq_X : @IsGroupBaseChange _ _ (genericBase L) A_L _ (𝓞 (P.E s)) _
      (twistModuleObj hModA (ringOfIntegersHom g)) X _ inferInstance q_X :=
    isGroupBaseChange_precomp_twist hModA inferInstance hp_X (ringOfIntegersHom g) φ_L hφ_L_lin
  -- Step 7: Pull back the frame `g₀` of `M₁` along `X → H₀` to prove
  -- `m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass = m_pol • (S.principal.line.pull (p_X.left ≫ p_ext.left)).picClass`!
  have hpol : m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      m_pol • (S.principal.line.pull (p_X.left ≫ p_ext.left)).picClass := by
    let v₀ : pullback H₁.hom b₀ ⟶ H₁.left := pullback.fst H₁.hom b₀
    let lift_H0 : X_R1.left ⟶ pullback H₁.hom b₀ :=
      pullback.lift c_R1.left (X_R1.hom ≫ specMap σ₀) (by
        rw [Category.assoc, hb_σ_eq]
        exact Over.w c_R1)
    have hlift_v₀ : lift_H0 ≫ v₀ = c_R1.left := pullback.lift_fst _ _ _
    have hM₁_XR1 : (M₁.pull c_R1.left).picClass = 0 := by
      have hfr : ((M₁.pull v₀).pull lift_H0).IsFrame (fun p ↦ (g₀ p).pull lift_H0) :=
        hg₀.pull lift_H0
      have hfr' : (M₁.pull c_R1.left).IsFrame (fun p ↦ (g₀ p).pull lift_H0) := by
        rwa [← LineBundle.pull_comp, hlift_v₀] at hfr
      have hiso : (M₁.pull c_R1.left).IsIsomorphic LineBundle.one := by
        refine ⟨fun p ↦ (g₀ p.1).pull lift_H0, ⟨⟨fun p ↦ (hfr'.1.1 p.1).mono (by simp),
          fun p q A t hp hq ↦ ?_⟩, fun p A t hp ↦ hfr'.2 p.1 A t (by simpa using hp)⟩⟩
        simpa using hfr'.1.2 p.1 q.1 A t (by simpa using hp) (by simpa using hq)
      simpa only [LineBundle.picClass_one] using LineBundle.picClass_eq_iff.mpr hiso
    have hM₁_X : (M₁.pull (iso_X.hom.left ≫ c_R1.left)).picClass = 0 := by
      rw [← Pic.pull_picClass, Pic.pull_comp, Pic.pull_picClass, hM₁_XR1, map_zero]
    -- Compute `(M₁.pull (iso_X.hom.left ≫ c_R1.left)).picClass` in terms of `p_X` and `q_X`!
    have hp_id : iso_X.hom.left ≫ c_R1.left ≫ π₁ ≫ c_gen.left = p_X.left ≫ p_ext.left := by
      have h1 : iso_X.hom.left ≫ r_X1S.left = r_XS.left := congrArg CommaMorphism.left hiso_X_left
      have h2 : r_X1S.left = c_R1.left ≫ π₁ ≫ c_gen.left := by
        rw [hr_X1S_left, hr_X1_left, Category.assoc]
        rfl
      rw [← h2, h1, hr_XS_left]
    have hq_id : iso_X.hom.left ≫ c_R1.left ≫ e₁.hom.left ≫ π₁ ≫ c_gen.left =
        q_X.left ≫ p_ext.left := by
      have hnat : c_R1.left ≫ e₁.hom.left = e_R1.hom.left ≫ c_R1.left :=
        (congrArg CommaMorphism.left ((Over.mapPullbackAdj b_σ).counit.naturality e₁.hom)).symm
      change iso_X.hom.left ≫ c_R1.left ≫ e₁.hom.left ≫ π₁ ≫ c_gen.left =
        ((iso_X.hom.left ≫ e_R1.hom.left ≫ iso_X.inv.left) ≫ p_X.left) ≫ p_ext.left
      rw [← Category.assoc c_R1.left e₁.hom.left, hnat, Category.assoc e_R1.hom.left,
        Category.assoc iso_X.hom.left, Category.assoc, Category.assoc, ← hp_id,
        Category.assoc e_R1.hom.left iso_X.inv.left, ← Category.assoc iso_X.inv.left iso_X.hom.left]
      have hinv : iso_X.inv.left ≫ iso_X.hom.left = 𝟙 X_R1.left :=
        congrArg CommaMorphism.left iso_X.inv_hom_id
      rw [hinv, Category.id_comp]
    have hL_pull_pic (f : X.left ⟶ H₁.left) :
        (L_fin.pull f).picClass = m_pol • (S.principal.line.pull (f ≫ π₁ ≫ c_gen.left)).picClass := by
      rw [← Pic.pull_picClass, hL_fin_pic, LineBundle.picClass_pow, map_nsmul,
        ← Pic.pull_picClass, ← Pic.pull_comp, Pic.pull_picClass]
    have hdiff : (M₁.pull (iso_X.hom.left ≫ c_R1.left)).picClass =
        m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass -
          m_pol • (S.principal.line.pull (p_X.left ≫ p_ext.left)).picClass := by
      change ((L_fin.pull e₁.hom.left).pull (iso_X.hom.left ≫ c_R1.left)).picClass -
        (L_fin.pull (iso_X.hom.left ≫ c_R1.left)).picClass = _
      rw [← LineBundle.pull_comp, hL_pull_pic, hL_pull_pic, Category.assoc, Category.assoc,
        Category.assoc, hq_id, hp_id]
    exact sub_eq_zero.mp (hdiff.symm.trans hM₁_X)
  exact ⟨L, inferInstance, le, A_L, inferInstance, inferInstance, Fintype.card (P.Φ s), hsmA,
    hModA, p_ext, hp_ext, X, inferInstance, (inferInstance : ModuleObj (𝓞 (P.E s)) X),
    p_X, q_X, m_pol, hm_pol, hp_X, hq_X, hpol⟩

/-- **Within-row constancy on `ScaledReciprocity` (given marked-axis primitivity at `i₁, i₂`):**
For any totally real number field `k`, `P : Parameters k`, stage `s`,
`MarkedPrincipalCMStage P s TM.K` with `powers : HasMarkedThetaPowers`, algebraic Lie chart
`w` over `TM.K`, and `R : S.ScaledReciprocity w`:
for any two places `i₁, i₂ : P.Φ s` in the same row (`P.placeRow s i₁ = P.placeRow s i₂`) whose
marked axes are primitive in `markedAxisLattice` (`h_eig₁`, `h_eig₂`),
`avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i₂‖ ^ 2)) =
  avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i₁‖ ^ 2))`
(no cross-row comparison-map or isogeny hypothesis required). -/
theorem scaledReciprocity_avg_log_scale_eq_of_placeRow_eq
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (i₁ i₂ : P.Φ s)
    (hrow : P.placeRow s i₁ = P.placeRow s i₂)
    (h_eig₁ : ∀ y : R.field,
      Pi.single i₁ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_eig₂ : ∀ y : R.field,
      Pi.single i₂ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i₂‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i₁‖ ^ 2)) := by
  obtain ⟨g, hg⟩ := exists_gal_of_placeRow_eq P s hrow
  obtain ⟨L, _, le, A_L, _, _, d, hsmA, hModA, p_ext, hp_ext, X, _, _, p_X, q_X, m_pol, hm_pol,
    hp_X, hq_X, hpol⟩ := exists_numberField_polarized_galois_automorphism S powers R g
  let extK : TM.K ≤ L := R.extendsModel.trans le
  let : Algebra TM.K L := (IntermediateField.inclusion extK).toAlgebra
  let hModA_tw : ModuleObj (𝓞 (P.E s)) A_L := twistModuleObj hModA (ringOfIntegersHom g)
  have hz_A : letI := hModA
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m a).map (ofHom (IntermediateField.inclusion extK).toRingHom)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom TM.K L _ _ _ _
      S.principal.group A_L _ _ (𝓞 (P.E s)) _ S.action hModA (P.Φ s) _ _ U w m
      (IntermediateField.inclusion extK).toRingHom p_ext hp_ext hw
  have hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion extK).toRingHom)) :=
    isLieChart_twist hModA hz_A (ringOfIntegersHom g)
  have hbc_id_eq : intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom =
      𝟙 (Spec (of (𝓞 L))) := by
    change Spec.map (ofHom (ringOfIntegersMap (RingHom.id L))) = 𝟙 _
    have hid : ofHom (ringOfIntegersMap (RingHom.id L)) = 𝟙 (of (𝓞 L)) := by
      apply CommRingCat.hom_ext; ext x; rfl
    rw [hid, Spec.map_id]
  let p_bc : (Over.map (intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom)).obj A_L ⟶ A_L :=
    Over.homMk (𝟙 A_L.left) (by
      change 𝟙 A_L.left ≫ A_L.hom = A_L.hom ≫ intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom
      rw [hbc_id_eq, Category.id_comp, Category.comp_id])
  have hp_bc : letI := hModA;
      IsGroupBaseChange (intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom)
        (R := 𝓞 (P.E s)) p_bc := by
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA
    have hp_iso : IsIso p_bc.left := inferInstanceAs (IsIso (𝟙 A_L.left))
    have hb_iso : IsIso (intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom) := by
      rw [hbc_id_eq]; infer_instance
    refine ⟨IsPullback.of_horiz_isIso ⟨Over.w p_bc⟩, fun {T} ↦ ?_⟩
    let e_T : (Over.map (intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom)).obj T ⟶ T :=
      Over.homMk (𝟙 T.left) (by
        change 𝟙 T.left ≫ T.hom = T.hom ≫ intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom
        rw [hbc_id_eq, Category.id_comp, Category.comp_id])
    have heq (x : T ⟶ A_L) :
        (Over.map (intBaseOfRingHom (AlgEquiv.refl (R := ℚ) (A₁ := L)).toRingHom)).map x ≫ p_bc =
          e_T ≫ x := by
      apply Over.OverMorphism.ext
      change x.left ≫ 𝟙 A_L.left = 𝟙 T.left ≫ x.left
      simp
    refine ⟨fun x y ↦ ?_, fun a x ↦ ?_⟩
    · rw [heq (x + y), heq x, heq y, comp_add]
    · rw [heq (a • x), heq x, ModuleObj.comp_smul]
  have hpol' : m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      m_pol • (S.principal.line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass := by
    change m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      m_pol • (S.principal.line.pull (p_X.left ≫ 𝟙 A_L.left ≫ p_ext.left)).picClass
    rw [Category.id_comp]
    exact hpol
  have hΦ_eq (a : 𝓞 (P.E s)) :
      (AlgEquiv.refl (R := ℚ) (A₁ := L))
          ((IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₁ (a : P.E s))) =
        (IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₂ (g (a : P.E s))) := by
    apply L.val.injective
    exact (hg (a : P.E s)).symm
  exact scaledReciprocity_avg_log_scale_eq_of_genericFibre_nsmul_cmTwist S powers hw R le
    (AlgEquiv.refl) g hsmA hsmA hModA hModA hModA_tw hp_ext hp_bc hp_X hq_X hz_tw m_pol hm_pol
    hpol' i₁ i₂ h_eig₁ h_eig₂ hΦ_eq

end RowConstancy

/-! ## §4. Row-Representative & Zero-Comparison (`k = ℚ`) Eventual-Stage Callers -/

section RowRepresentativeEndpoints

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Row-representative dual-chart-free, `cube_fib`-free, `h_cyc`-free, `hostVariety`-free
eventual-stage `ERH.HasOneSidedConjugateDatum` caller:**
Using unconditional within-row constancy (`scaledReciprocity_avg_log_scale_eq_of_placeRow_eq`),
reduces `∀ j : P.Φ s, R.HasAxisComparisons i₀ j` (`[P.E s : P.F] * [k : ℚ]` comparisons!) to ONLY
**`[k : ℚ]` row representatives**: `∀ v : InfinitePlace k, ∃ j, P.placeRow s j = v ∧ R.HasAxisComparisons i₀ j`! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_rowReps
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (Arakelov.complexBase σ_bot)).obj (ERH.BottomCMModel.bottomCMVariety P) ⟶
      M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt
      (ERH.BottomCMModel.bottomCMVariety P) _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          (∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
          ∃ i₀ : P.Φ s, ∀ v : InfinitePlace k,
            ∃ j : P.Φ s, P.placeRow s j = v ∧ R.HasAxisComparisons i₀ j) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ i, avgOverComplexEmbs F (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, h_eig, i₀, hrows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let R := S.scaledReciprocity (powers s) (hvac s) hw
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) i := Real.log (‖R.scale η i‖ ^ 2)
      have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
        S (powers s) hw R h_eig
      have hstage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety
        M_bot σ_bot hp_0 S (powers s)
      have hdet := R.detHeight (powers s) hw
      have hcombined : ∑ i, avgOverComplexEmbs R.field (fun η ↦ μ η i) =
          2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
        refine hdet.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)
      have hconst (a : P.Φ s) :
          avgOverComplexEmbs R.field (fun η ↦ μ η a) =
            avgOverComplexEmbs R.field (fun η ↦ μ η i₀) := by
        obtain ⟨j, hj_row, hj_comp⟩ := hrows (P.placeRow s a)
        have hwithin := scaledReciprocity_avg_log_scale_eq_of_placeRow_eq S (powers s) hw R
          j a hj_row (h_eig j) (h_eig a)
        exact hwithin.trans (R.equal_average (powers s) hj_comp)
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨fun i ↦ ?_, R.raw⟩⟩
      exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
        P s M_bot hAvg μ (fun a b ↦ (hconst a).trans (hconst b).symm) hcombined i
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-- **ZERO-COMPARISON `k = ℚ` Corollary (ZERO `HasAxisComparisons`, ZERO `hμ_const`, ZERO `h_cyc`,
ZERO `dual`, ZERO `cube_fib`, ZERO `hostVariety`, ZERO `IsLieChart`!):**
When `k = ℚ` (one row!), unconditional within-row constancy proves FULL `hμ_const` with **ZERO**
axis comparison hypotheses, leaving ONLY `action/cm` + marked-axis primitivity `h_eig`! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_rat
    (P : Parameters ℚ)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (Arakelov.complexBase σ_bot)).obj (ERH.BottomCMModel.bottomCMVariety P) ⟶
      M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt
      (ERH.BottomCMModel.bottomCMVariety P) _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          ∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ i, avgOverComplexEmbs F (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, h_eig⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let R := S.scaledReciprocity (powers s) (hvac s) hw
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) i := Real.log (‖R.scale η i‖ ^ 2)
      have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
        S (powers s) hw R h_eig
      have hstage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety
        M_bot σ_bot hp_0 S (powers s)
      have hdet := R.detHeight (powers s) hw
      have hcombined : ∑ i, avgOverComplexEmbs R.field (fun η ↦ μ η i) =
          2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
        refine hdet.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)
      have hrow_rat (a b : P.Φ s) : P.placeRow s a = P.placeRow s b := Subsingleton.elim _ _
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨fun i ↦ ?_, R.raw⟩⟩
      exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
        P s M_bot hAvg μ
        (fun a b ↦ (scaledReciprocity_avg_log_scale_eq_of_placeRow_eq S (powers s) hw R
          b a (hrow_rat b a) (h_eig b) (h_eig a)))
        hcombined i
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end RowRepresentativeEndpoints

/-! ## §5. Direct Wave-30 Flagship `h_conj_yz` Discharge on `canonicalScaledReciprocity` (Row Reps & `k = ℚ` Zero-Comparison) -/

section FlagshipCanonicalRowReps

open ERH.ConjugateHostEndpoint

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Direct Wave-30 flagship `EndpointInputs.lean:354–367` (`h_conj_yz`) discharge with ONLY `[k : ℚ]`
row representatives:**
Upgrades `ConjugateHostEndpoint.conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity` using
our unconditional dual-chart-free within-row constancy (`scaledReciprocity_avg_log_scale_eq_of_placeRow_eq`),
eliminating ALL `[P.E s : P.F]` within-row comparisons! Takes ZERO `M_bot`, ZERO `p_0`, ZERO
`(U, w, m, hw)`, ZERO `dual`, ZERO `cube_fib`, ZERO `h_cyc`, ZERO `stageDiscrCorrection`, and ZERO
`|Nm(a)|^2 = q^[L:ℚ]` — leaving ONLY `h_eig` on `canonicalMarkedAxisLattice` + ONE comparison per
infinite place `v : InfinitePlace k`! -/
theorem conj_yz_of_canonicalScaledReciprocity_rowReps
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (G s).principal.model par) (G s).uniformisation (G s).lattice
        (G s).principal.isSection ((powers s).signedDivisor (G s).lattice par)).sectionFunction
        (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_stage : ∀ s : ℕ, s₁ ≤ s →
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      let R := canonicalScaledReciprocity (TM := TM s) S (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      (∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) S (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
      ∃ i₀ : P.Φ s, ∀ v : InfinitePlace k,
        ∃ j : P.Φ s, P.placeRow s j = v ∧
          ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
            (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
            π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
            (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
            ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
              let ρ := emb.comp (IntermediateField.inclusion le)
              let ρ' := (r emb).comp (IntermediateField.inclusion le)
              let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
              let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
              ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
                  (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
                ∃ hadd : IsAdditive f,
                  letI := hadd
                  Pic.pull f.left (S.principal.line.pull
                    ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app
                      S.principal.group).left).picClass =
                    q • (S.principal.line.pull
                      ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app
                        S.principal.group).left).picClass ∧
                  (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  let par (s : ℕ) := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
    (G s).uniformisation (G s).lattice (powers s)
  let S (s : ℕ) : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨(G s).principal, (G s).action, par s, (G s).uniformisation, (G s).lattice,
      (G s).cm_marked, (powers s).signedDivisor (G s).lattice (par s)⟩
  let R (s : ℕ) := canonicalScaledReciprocity (TM := TM s) (S s) (powers s) (hvac s)
  let F (s : ℕ) : IntermediateField ℚ ℂ := (R s).field
  have hNF (s : ℕ) : NumberField (F s) := (R s).numberField
  let μ_emb (s : ℕ) (η : F s →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖(R s).scale η τ‖ ^ 2)
  refine ⟨F, hNF, μ_emb, fun s hs τ₁ τ₂ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ (R s).raw⟩
  · obtain ⟨h_eig, i₀, hrows⟩ := h_stage s hs
    have hconst (a : P.Φ s) :
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb a) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb i₀) := by
      obtain ⟨j, hj_row, L, _, le, r, π, q, a_eig, hπj, hq, ha, hnorm_orb, hgeom⟩ :=
        hrows (P.placeRow s a)
      have hcomp : (R s).HasAxisComparisons i₀ j := by
        simpa [hπj] using scaledReciprocity_hasAxisComparisons_of_perm (R s) (powers s) le r π q hq
          a_eig ha hnorm_orb hgeom i₀
      have hwithin := scaledReciprocity_avg_log_scale_eq_of_placeRow_eq (S s) (powers s)
        (canonicalChart_isLieChart (S s) (powers s)) (R s) j a hj_row (h_eig j) (h_eig a)
      exact hwithin.trans ((R s).equal_average (powers s) hcomp)
    exact (hconst τ₁).trans (hconst τ₂).symm
  · obtain ⟨h_eig, _, _⟩ := h_stage s hs
    have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
      (S s) (powers s) (canonicalChart_isLieChart (S s) (powers s)) (R s) h_eig
    have hstage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
      (S s) (powers s)
    have hdet := (R s).detHeight (powers s) (canonicalChart_isLieChart (S s) (powers s))
    refine hdet.trans ((add_assoc _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)

/-- **ZERO-COMPARISON Wave-30 flagship `h_conj_yz` discharge for `k = ℚ`:**
Outputs the exact 3-part `h_conj_yz P` payload of `ERH.main_of_thetaModel_cubicalSections`
(`EndpointInputs.lean:354–367`) for `k = ℚ` from ONLY marked-axis primitivity `h_eig` on
`canonicalMarkedAxisLattice` (**ZERO `HasAxisComparisons`, ZERO `hμ_const`, ZERO `hμ_det`, ZERO
`RawOneSidedCMThetaConjugation`, ZERO `M_bot`, ZERO `p_0`, ZERO `dual`, ZERO `IsLieChart`, ZERO
`h_cyc`, ZERO `cube_fib`!**)! -/
theorem conj_yz_of_canonicalScaledReciprocity_rat
    (P : Parameters ℚ)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (G s).principal.model par) (G s).uniformisation (G s).lattice
        (G s).principal.isSection ((powers s).signedDivisor (G s).lattice par)).sectionFunction
        (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_stage : ∀ s : ℕ, s₁ ≤ s →
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      let R := canonicalScaledReciprocity (TM := TM s) S (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) S (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  let par (s : ℕ) := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
    (G s).uniformisation (G s).lattice (powers s)
  let S (s : ℕ) : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨(G s).principal, (G s).action, par s, (G s).uniformisation, (G s).lattice,
      (G s).cm_marked, (powers s).signedDivisor (G s).lattice (par s)⟩
  let R (s : ℕ) := canonicalScaledReciprocity (TM := TM s) (S s) (powers s) (hvac s)
  let F (s : ℕ) : IntermediateField ℚ ℂ := (R s).field
  have hNF (s : ℕ) : NumberField (F s) := (R s).numberField
  let μ_emb (s : ℕ) (η : F s →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖(R s).scale η τ‖ ^ 2)
  refine ⟨F, hNF, μ_emb, fun s hs τ₁ τ₂ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ (R s).raw⟩
  · have h_eig := h_stage s hs
    exact scaledReciprocity_avg_log_scale_eq_of_placeRow_eq (S s) (powers s)
      (canonicalChart_isLieChart (S s) (powers s)) (R s) τ₂ τ₁ (Subsingleton.elim _ _)
      (h_eig τ₂) (h_eig τ₁)
  · have h_eig := h_stage s hs
    have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
      (S s) (powers s) (canonicalChart_isLieChart (S s) (powers s)) (R s) h_eig
    have hstage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
      (S s) (powers s)
    have hdet := (R s).detHeight (powers s) (canonicalChart_isLieChart (S s) (powers s))
    refine hdet.trans ((add_assoc _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)

end FlagshipCanonicalRowReps

/-! ## §6. Unconditional Full All-`k` `hμ_const` on Dual-Chart-Free `ScaledReciprocity` & Post-M0 `ERH.canonicalCMStageOver` `h_conj_yz` Constructors -/

section UnconditionalFullScaledConstancy

open ERH.ConjugateHostEndpoint ERH.UnconditionalCMScaleConstancy

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Automatic agreement of `(R.reading ρ).lift` with `ρ ∘ scaledReciprocity_cmEmbedding`:**
For EVERY `R : S.ScaledReciprocity w`, EVERY `ρ : R.field →ₐ[ℚ] ℂ`, EVERY `τ : P.Φ s`, and EVERY
`x : P.E s`, the complex lift `(R.reading ρ).lift` acts on `Φ τ x` identically to
`ρ (scaledReciprocity_cmEmbedding hw R τ x)` (deduced directly from `T.deriv` + `T.cm` +
`fderiv_chart_of_equivariant`, ZERO `dual` chart needed!). -/
theorem scaledReciprocity_reading_lift_phi_eq
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (ρ : R.field →ₐ[ℚ] ℂ) (τ : P.Φ s) (x : P.E s) :
    (R.reading ρ).lift (Φ τ x) = ρ (scaledReciprocity_cmEmbedding hw R τ x) := by
  let : NumberField R.field := R.numberField
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let incKF : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let η : TM.K →+* ℂ := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  let T := (R.reading ρ).periods
  let e := markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation
  have he_hol : HolomorphicAt (fun z ↦ (e z).left) 0 := by
    have hfun : (fun z ↦ (e z).left) =
        fun z ↦ atGeneric T.uniformisation.expMap z ≫
          ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left := by
      funext z
      let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
      have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
        (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η))
        (T.uniformisation.expMap z)
      have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by simp [ValuativeArc.genericPt]
      refine h2.trans ?_
      change _ = (ValuativeArc.genericPt ≫ (T.uniformisation.expMap z).left) ≫ _
      rw [hgp, Category.id_comp]
    rw [hfun]
    exact (T.uniformisation.holomorphicAt 0).comp_hom _
  have hm_conj_F (a : 𝓞 (P.E s)) :
      R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val =
        Matrix.diagonal (fun j ↦ scaledReciprocity_cmEmbedding hw R j (a : P.E s)) := by
    ext i j
    have hact := S.scaledTangent_action hw R.native a (Pi.single j 1)
    have hL : (fun q : P.Φ s ↦ Φ q (a : P.E s) * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) q) =
        Pi.single j (Φ j (a : P.E s)) := by
      ext q; by_cases h : q = j <;> simp [h]
    rw [hL] at hact
    have hmul := congrArg (R.matrix⁻¹.val.map R.field.val *ᵥ ·) hact
    have hBinv : R.matrix⁻¹.val.map R.field.val * R.matrix.val.map R.field.val = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec] at hmul
    have hm_eq : (m a).map TM.K.val = ((m a).map (ofHom incKF)).map R.field.val := by ext r c; rfl
    rw [hm_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    have h_entry := congrFun hmul i
    have hRHS : ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val).map R.field.val *ᵥ
        Pi.single j 1) i = R.field.val ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val) i j) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hRHS] at h_entry
    change R.field.val _ = R.field.val _
    rw [← h_entry]
    by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same, Matrix.diagonal_apply_eq]; rfl
    · simp [Pi.single_eq_of_ne hij, Matrix.diagonal_apply_ne _ hij]
  have h_int (a : 𝓞 (P.E s)) :
      (R.reading ρ).lift (Φ τ (a : P.E s)) = ρ (scaledReciprocity_cmEmbedding hw R τ (a : P.E s)) := by
    let L_a : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
      (LinearMap.pi fun j : P.Φ s ↦ ((R.reading ρ).lift (Φ j (a : P.E s))) • LinearMap.proj j).toContinuousLinearMap
    have hcomm := fderiv_chart_of_equivariant hw η e he_hol a L_a (fun z ↦ T.cm a z) (Pi.single τ 1)
    change chartDeriv w η e (L_a (Pi.single τ 1)) = ((m a).map η) *ᵥ chartDeriv w η e (Pi.single τ 1) at hcomm
    rw [T.deriv, T.deriv] at hcomm
    have hmul := congrArg (R.matrix⁻¹.val.map ρ *ᵥ ·) hcomm
    have hBinv : R.matrix⁻¹.val.map ρ * R.matrix.val.map ρ = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hmη : (m a).map η = ((m a).map (ofHom incKF)).map ρ := by ext r c; rfl
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec, hmη, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, ← Matrix.map_mul, hm_conj_F a] at hmul
    have hτ := congrFun hmul τ
    have hLHS : L_a (Pi.single τ (1 : ℂ)) τ = (R.reading ρ).lift (Φ τ (a : P.E s)) := by
      simp [L_a]
    have hRHS : ((Matrix.diagonal (fun j ↦ scaledReciprocity_cmEmbedding hw R j (a : P.E s))).map ρ *ᵥ
        Pi.single τ 1) τ = ρ (scaledReciprocity_cmEmbedding hw R τ (a : P.E s)) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact hLHS.symm.trans (hτ.trans hRHS)
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
  rw [map_div₀, map_div₀, map_div₀, map_div₀, h_int a, h_int b]

/-- **Dual-chart-free `PolarizedReading` scale ratio under a CM-similitude polarization pairing
identity (`L_{η'}.pairing f f = L_η.pairing (r • 𝟙) (𝟙)` for arbitrary totally positive
`r : 𝓞 (P.E s)`):** -/
theorem scaledReciprocity_scaleRatio_of_pairing_cmSimilitude
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (ρ ρ' : R.field →ₐ[ℚ] ℂ)
    (f : (Over.pullback (Arakelov.complexBase
        (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom)).obj S.principal.group ⟶
      (Over.pullback (Arakelov.complexBase
        (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom)).obj S.principal.group)
    [IsAdditive f]
    (r : 𝓞 (P.E s))
    (hr_pos : ∀ w_p : P.Φ s, 0 < (Φ w_p (r : P.E s)).re ∧ (Φ w_p (r : P.E s)).im = 0)
    (hpair :
      letI : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      (S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app
        S.principal.group).left).picClass.pairing
        (A := (Over.pullback (Arakelov.complexBase η')).obj S.principal.group) f f =
      (S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app
        S.principal.group).left).picClass.pairing
        (A := (Over.pullback (Arakelov.complexBase η)).obj S.principal.group) (r • 𝟙 _) (𝟙 _))
    (i j : P.Φ s) (a : ℂ)
    (axis : (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) = Pi.single j a) :
    ‖a‖ ^ 2 * ‖R.scale ρ' j‖ ^ 2 =
      ‖ρ (scaledReciprocity_cmEmbedding hw R i (r : P.E s))‖ * ‖R.scale ρ i‖ ^ 2 := by
  let : NumberField R.field := R.numberField
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  let PR := R.reading ρ
  let PR' := R.reading ρ'
  let T := PR.periods
  let T' := PR'.periods
  let W := PR.weil
  let W' := PR'.weil
  let u := T.uniformisation
  let v := T'.uniformisation
  let Q := PR.tangentMap PR' f
  have expQ (z : P.Φ s → ℂ) : v.expMap (Q z) = u.expMap z ≫ f := PR.exp_tangentMap PR' f z
  have hlatQ (l : P.Φ s → ℂ) (hl : l ∈ u.lattice) : Q l ∈ v.lattice := by
    apply (v.eq_zero_iff _).mpr
    rw [expQ, (u.eq_zero_iff _).mp hl, AddMonObj.zero_comp]
  let σ_ρ := PR.lift
  let M_r : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    (LinearMap.pi fun p : P.Φ s ↦ (σ_ρ (Φ p (r : P.E s))) • LinearMap.proj p).toContinuousLinearMap
  have hM_r_exp (z : P.Φ s → ℂ) : u.expMap (M_r z) = r • u.expMap z := by
    let h := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (Arakelov.complexBase η) (A := S.principal.group)
    apply h.pointEquiv.injective
    apply (cancel_epi (complexBaseIso η).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    have hMr : M_r z = fun p ↦ σ_ρ (Φ p (r : P.E s)) * z p := funext fun _ ↦ rfl
    rw [hMr]
    exact T.cm r z
  have hlat_Mr (l : P.Φ s → ℂ) (hl : l ∈ u.lattice) : M_r l ∈ u.lattice := by
    rw [u.eq_zero_iff, hM_r_exp, (u.eq_zero_iff _).1 hl, smul_zero]
  let Y_η := (Over.pullback (Arakelov.complexBase η)).obj S.principal.group
  let Y_η' := (Over.pullback (Arakelov.complexBase η')).obj S.principal.group
  obtain ⟨d₁, J₁, N₁, cls₁, gen₁⟩ := powers.conjugateGeneratedPower S.parallelogram η
  obtain ⟨d₂, J₂, N₂, cls₂, gen₂⟩ := powers.conjugateGeneratedPower S.parallelogram η'
  obtain ⟨χ₁, θ₁, ⟨C₁⟩⟩ := W.thetaCoords_lieForm PR.calibrated gen₁ cls₁
  obtain ⟨χ₂, θ₂, ⟨C₂⟩⟩ := W'.thetaCoords_lieForm PR'.calibrated gen₂ cls₂
  let D : ℕ := (d₁ + 1) * (d₂ + 1)
  have hD_pos : 0 < D := Nat.mul_pos (Nat.succ_pos d₁) (Nat.succ_pos d₂)
  let N := N₁.pow (d₂ + 1)
  let N' := N₂.pow (d₁ + 1)
  have hsm₁ : (d₂ + 1) • ((d₁ + 1) • W.lieForm) = D • W.lieForm := by rw [smul_smul, mul_comm]
  have hsm₂ : (d₁ + 1) • ((d₂ + 1) • W'.lieForm) = D • W'.lieForm := by rw [smul_smul]
  let C := C₁.pow (d₂ + 1)
  let C' := C₂.pow (d₁ + 1)
  have hcls : N.picClass = D • (S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app
      S.principal.group).left).picClass := by
    rw [LineBundle.picClass_pow, cls₁, smul_smul, mul_comm]
  have hcls' : N'.picClass = D • (S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app
      S.principal.group).left).picClass := by
    rw [LineBundle.picClass_pow, cls₂, smul_smul]
  let f2 : Y_η ⟶ Y_η' := f + f
  let z0₂ : Y_η ⟶ Y_η' := 0
  let z0₁ : Y_η ⟶ Y_η := 0
  let fr : Y_η ⟶ Y_η := r • 𝟙 Y_η
  let fr1 : Y_η ⟶ Y_η := (r + 1) • 𝟙 Y_η
  let M_L := (N'.pull f2.left).mul ((N'.pull z0₂.left).mul ((N.pull fr.left).mul N))
  let M_R := (N.pull fr1.left).mul ((N.pull z0₁.left).mul ((N'.pull f.left).mul (N'.pull f.left)))
  have hM_pic : M_L.picClass = M_R.picClass := by
    simp only [M_L, M_R, LineBundle.picClass_mul, ← Pic.pull_picClass]
    rw [hcls, hcls']
    simp only [map_nsmul]
    have hD_eq := congrArg (D • ·) hpair
    have hr1 : r • 𝟙 Y_η + 𝟙 Y_η = fr1 := by dsimp only [fr1]; rw [add_smul, one_smul]
    simp only [Pic.pairing, Pic.atPoint] at hD_eq
    change D • ((S.principal.line.pull _).picClass.pull f2.left - (S.principal.line.pull _).picClass.pull f.left -
      (S.principal.line.pull _).picClass.pull f.left + (S.principal.line.pull _).picClass.pull z0₂.left) =
      D • ((S.principal.line.pull _).picClass.pull (r • 𝟙 Y_η + 𝟙 Y_η).left -
        (S.principal.line.pull _).picClass.pull fr.left - (S.principal.line.pull _).picClass.pull (𝟙 Y_η : Y_η ⟶ Y_η).left +
        (S.principal.line.pull _).picClass.pull z0₁.left) at hD_eq
    rw [hr1, Over.id_left, Pic.pull_id] at hD_eq
    simp only [smul_add, smul_sub] at hD_eq
    linear_combination (norm := module) hD_eq
  have hC_2f := C'.pull (Q + Q) (f := f2.left)
    (fun z ↦ congrArg Over.Hom.left
      (show v.expMap ((Q + Q) z) = u.expMap z ≫ f2 by
        dsimp only [f2]; rw [comp_add, _root_.add_apply, map_add, expQ]))
    (fun l hl ↦ v.lattice.add_mem (hlatQ l hl) (hlatQ l hl))
  have hC_0₂ := C'.pull (L' := u.lattice) (0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) (f := z0₂.left)
    (fun z ↦ congrArg Over.Hom.left
      (show v.expMap ((0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) z) = u.expMap z ≫ z0₂ by
        dsimp only [z0₂]; rw [AddMonObj.comp_zero, _root_.zero_apply, map_zero]))
    (fun _ _ ↦ v.lattice.zero_mem)
  have hC_r := C.pull (L' := u.lattice) M_r (f := fr.left)
    (fun z ↦ congrArg Over.Hom.left
      (show u.expMap (M_r z) = u.expMap z ≫ fr by
        dsimp only [fr]; rw [ModuleObj.comp_smul, Category.comp_id, hM_r_exp])) hlat_Mr
  let idP : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) := ContinuousLinearMap.id ℂ (P.Φ s → ℂ)
  have hC_r1 := C.pull (L' := u.lattice) (M_r + idP) (f := fr1.left)
    (fun z ↦ congrArg Over.Hom.left
      (show u.expMap ((M_r + idP) z) = u.expMap z ≫ fr1 by
        dsimp only [fr1, idP]
        rw [ModuleObj.comp_smul, Category.comp_id, add_smul, one_smul, ← hM_r_exp,
          _root_.add_apply, ContinuousLinearMap.id_apply, map_add]))
    (fun l hl ↦ u.lattice.add_mem (hlat_Mr l hl) hl)
  have hC_0₁ := C.pull (L' := u.lattice) (0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) (f := z0₁.left)
    (fun z ↦ congrArg Over.Hom.left
      (show u.expMap ((0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) z) = u.expMap z ≫ z0₁ by
        dsimp only [z0₁]; rw [AddMonObj.comp_zero, _root_.zero_apply, map_zero]))
    (fun _ _ ↦ u.lattice.zero_mem)
  have hC_f := C'.pull Q (f := f.left) (fun z ↦ congrArg Over.Hom.left (expQ z)) hlatQ
  have hCL := hC_2f.mul (hC_0₂.mul (hC_r.mul C))
  have hCR := hC_r1.mul (hC_0₁.mul (hC_f.mul hC_f))
  have hforms := (hCL.riemannForm_eq_of_isFrame hCR (LineBundle.picClass_eq_iff.1 hM_pic).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).1
  have hσ_eq : σ_ρ (Φ i (r : P.E s)) = ρ (scaledReciprocity_cmEmbedding hw R i (r : P.E s)) :=
    scaledReciprocity_reading_lift_phi_eq S hw R ρ i (r : P.E s)
  have hlam_pos : 0 < (σ_ρ (Φ i (r : P.E s))).re ∧ (σ_ρ (Φ i (r : P.E s))).im = 0 := by
    let ψ : P.E s →+* ℂ := σ_ρ.toRingHom.comp (Φ i)
    let w_p : InfinitePlace (P.E s) := InfinitePlace.mk ψ
    rcases (show ψ = Φ w_p ∨ ψ = (starRingEnd ℂ).comp (Φ w_p) from by
      have hmk : InfinitePlace.mk (Φ w_p) = InfinitePlace.mk ψ := mk_Φ w_p
      rcases InfinitePlace.mk_eq_iff.1 hmk with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by
          ext x
          have hx := RingHom.congr_fun h x
          simpa [ComplexEmbedding.conjugate] using hx.symm)) with h | h
    · rw [show σ_ρ (Φ i (r : P.E s)) = ψ (r : P.E s) from rfl, h]
      exact hr_pos w_p
    · rw [show σ_ρ (Φ i (r : P.E s)) = ψ (r : P.E s) from rfl, h]
      simp [hr_pos w_p]
  let lam : ℝ := (σ_ρ (Φ i (r : P.E s))).re
  have hlam_eq : σ_ρ (Φ i (r : P.E s)) = (lam : ℂ) := Complex.ext rfl (by simp [hlam_pos.2])
  have hlam_norm : ‖ρ (scaledReciprocity_cmEmbedding hw R i (r : P.E s))‖ = lam := by
    rw [← hσ_eq, hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.1.le]
  let x : P.Φ s → ℂ := Pi.single i 1
  have hMr_x : M_r x = lam • x := by
    ext q
    change σ_ρ (Φ q (r : P.E s)) * x q = (lam : ℂ) * x q
    by_cases hqi : q = i
    · subst hqi; rw [hlam_eq]
    · simp [x, Pi.single_eq_of_ne hqi]
  have hMr_Ix : M_r (Complex.I • x) = lam • (Complex.I • x) := by
    rw [map_smul, hMr_x, smul_comm]
  have hriem_pull (B : RealComplexForm (P.Φ s → ℂ)) (L : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ))
      (u₁ v₁ : P.Φ s → ℂ) :
      RealComplexForm.riemannForm (B.pullForm L) u₁ v₁ = B.riemannForm (L u₁) (L v₁) := rfl
  have heqn := congrArg (fun B : LinearMap.BilinForm ℝ (P.Φ s → ℂ) ↦ B x (Complex.I • x)) hforms
  rw [hsm₁, hsm₂] at heqn
  dsimp only [idP] at heqn
  simp only [map_add, LinearMap.add_apply, hriem_pull, _root_.add_apply, _root_.zero_apply,
    ContinuousLinearMap.id_apply, map_zero, LinearMap.zero_apply, map_nsmul, LinearMap.smul_apply,
    nsmul_eq_mul, hMr_x, hMr_Ix, smul_add, smul_comm Complex.I lam x, map_smul, smul_eq_mul] at heqn
  have h2D : (2 * (D : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hD_pos.ne')
  have hriem : W'.lieForm.riemannForm (Q x) (Complex.I • Q x) =
      lam * W.lieForm.riemannForm x (Complex.I • x) := by
    have hmul : (2 * (D : ℝ)) * W'.lieForm.riemannForm (Q x) (Complex.I • Q x) =
        (2 * (D : ℝ)) * (lam * W.lieForm.riemannForm x (Complex.I • x)) := by
      linear_combination heqn
    exact mul_left_cancel₀ h2D hmul
  rw [show Q x = Pi.single j a from axis] at hriem
  have hpi := congrArg (Real.pi * ·) hriem
  rw [W'.lieForm_axis, mul_left_comm Real.pi lam, W.lieForm_axis, PR.scale_eq, PR'.scale_eq,
    ← hlam_norm] at hpi
  simpa using hpi

/-- Right-multiply an invertible matrix `M : GL I T` by a nonzero diagonal matrix `Matrix.diagonal β`. -/
def mulDiagGL {T : Type} [Field T] {I : Type} [Fintype I] [DecidableEq I]
    (M : GL I T) (β : I → T) (hβ : ∀ i, β i ≠ 0) : GL I T where
  val := M.val * Matrix.diagonal β
  inv := Matrix.diagonal (fun i ↦ (β i)⁻¹) * M.inv
  val_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal β), Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun i ↦ β i * (β i)⁻¹) = (1 : Matrix I I T) := by
      ext i j; by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hβ i)]
      · simp [h]
    rw [hd, Matrix.one_mul, M.val_inv]
  inv_val := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M.inv, M.inv_val, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (hβ i)]
    · simp [h]

/-- **GENERALIZED UNCONDITIONAL AXIS-RESCALED FULL ALL-`k` `hμ_const` ON `ScaledReciprocity`:**
For EVERY totally real number field `k`, EVERY `S : MarkedPrincipalCMStage P s TM.K` with
`powers : HasMarkedThetaPowers`, EVERY algebraic Lie chart `(U, w, m, hw)` over `TM.K`,
`R : S.ScaledReciprocity (TM := TM) w`, and ANY finite extension `hRF : R.field ≤ T` with nonzero
axis generators `β : P.Φ s → T` (`∀ τ, β τ ≠ 0`) making the rescaled marked-axis lattice
`markedAxisLattice (R.extendsModel.trans hRF) (mulDiagGL (R.matrix.map incFT) β hβ0) (lieLattice w)`
primitive (`h_eig_T`), proves **UNCONDITIONALLY** for **ALL** `τ₁, τ₂ : P.Φ s` (within-row AND
cross-row!):

`avgOverComplexEmbs T (fun ρ_T ↦ Real.log (‖ρ_T (β τ₁) * R.scale (ρ_T|_R.field) τ₁‖ ^ 2)) =
  avgOverComplexEmbs T (fun ρ_T ↦ Real.log (‖ρ_T (β τ₂) * R.scale (ρ_T|_R.field) τ₂‖ ^ 2))`! -/
theorem scaledReciprocity_avg_log_scale_mul_axisGenerator_const
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    {T : IntermediateField ℚ ℂ} [NumberField T] (hRF : R.field ≤ T)
    (β : P.Φ s → T) (hβ0 : ∀ τ, β τ ≠ 0)
    (h_eig_T :
      letI : NumberField R.field := R.numberField
      let incFT : R.field →+* T := (IntermediateField.inclusion hRF).toRingHom
      let B_T : GL (P.Φ s) T := mulDiagGL (Matrix.GeneralLinearGroup.map incFT R.matrix) β hβ0
      ∀ (τ : P.Φ s) (y : T),
        Pi.single τ y ∈ markedAxisLattice (R.extendsModel.trans hRF) B_T (lieLattice S.principal.group w) ↔
          y ∈ (algebraMap (𝓞 T) T).range)
    (τ₁ τ₂ : P.Φ s) :
    avgOverComplexEmbs T (fun ρ_T ↦
        Real.log (‖ρ_T (β τ₁) * R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ₁‖ ^ 2)) =
      avgOverComplexEmbs T (fun ρ_T ↦
        Real.log (‖ρ_T (β τ₂) * R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ₂‖ ^ 2)) := by
  let : NumberField R.field := R.numberField
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let K_R := T
  let hKT : TM.K ≤ K_R := R.extendsModel.trans hRF
  let incKF : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let incFT : R.field →+* K_R := (IntermediateField.inclusion hRF).toRingHom
  let incKT : TM.K →+* K_R := (IntermediateField.inclusion hKT).toRingHom
  let cmEmb0 := scaledReciprocity_cmEmbedding hw R
  let cmEmb (τ : P.Φ s) : P.E s →+* K_R := incFT.comp (cmEmb0 τ)
  let B_T : GL (P.Φ s) K_R := mulDiagGL (Matrix.GeneralLinearGroup.map incFT R.matrix) β hβ0
  -- Step 0: Base-change `S.principal.group` to `A_R / Spec (𝓞 K_R)` and diagonalize `w` by `B_T`!
  let : Algebra TM.K K_R := (IntermediateField.inclusion hKT).toAlgebra
  let bKR : Spec (of (𝓞 K_R)) ⟶ Spec (of (𝓞 TM.K)) := intBase TM.K K_R
  let A_R : Over (Spec (of (𝓞 K_R))) := (Over.pullback bKR).obj S.principal.group
  let p_R : (Over.map bKR).obj A_R ⟶ S.principal.group :=
    (Over.mapPullbackAdj bKR).counit.app S.principal.group
  have hbc_R : IsGroupBaseChange (R := 𝓞 (P.E s)) bKR p_R :=
    Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bKR (A := S.principal.group)
  have hsm_R : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_R.hom :=
    MorphismProperty.of_isPullback hbc_R.isPullback powers.relativeDimension
  have hw_R_raw : IsLieChart A_R (genericBase K_R) (p_R.left ⁻¹ᵁ U) (pullChart p_R w)
      (fun a ↦ (m a).map (ofHom incKT)) :=
    isLieChart_pullChart hbc_R hw
  obtain ⟨V_R, hV_R, w_sec, hz_R_lin, _, hlat_R_gl, hder_R, _⟩ :=
    exists_linearChart_of_gl hw_R_raw B_T
  let z_R : P.Φ s → Γ(A_R.left, V_R) := linearChart hV_R w_sec (pullChart p_R w)
  have hm_conj_R0 (a : 𝓞 (P.E s)) :
      R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val =
        Matrix.diagonal (fun j ↦ cmEmb0 j (a : P.E s)) := by
    ext i j
    have hact := S.scaledTangent_action hw R.native a (Pi.single j 1)
    have hL : (fun q : P.Φ s ↦ Φ q (a : P.E s) * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) q) =
        Pi.single j (Φ j (a : P.E s)) := by
      ext q; by_cases h : q = j <;> simp [h]
    rw [hL] at hact
    have hmul := congrArg (R.matrix⁻¹.val.map R.field.val *ᵥ ·) hact
    have hBinv : R.matrix⁻¹.val.map R.field.val * R.matrix.val.map R.field.val = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec] at hmul
    have hm_eq : (m a).map TM.K.val = ((m a).map (ofHom incKF)).map R.field.val := by ext r c; rfl
    rw [hm_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    have h_entry := congrFun hmul i
    have hRHS : ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val).map R.field.val *ᵥ
        Pi.single j 1) i = R.field.val ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val) i j) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hRHS] at h_entry
    change R.field.val _ = R.field.val _
    rw [← h_entry]
    by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same, Matrix.diagonal_apply_eq]; rfl
    · simp [Pi.single_eq_of_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hm_conj_F (a : 𝓞 (P.E s)) :
      B_T⁻¹.val * (m a).map (ofHom incKT) * B_T.val =
        Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s)) := by
    have hmap0 : R.matrix⁻¹.val.map incFT * (m a).map (ofHom incKT) * R.matrix.val.map incFT =
        Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s)) := by
      have hm_eq : (m a).map (ofHom incKT) = ((m a).map (ofHom incKF)).map incFT := by ext r c; rfl
      rw [hm_eq, ← Matrix.map_mul, ← Matrix.map_mul, hm_conj_R0 a]
      ext i j; by_cases hij : i = j <;> simp [hij, cmEmb]
    change (Matrix.diagonal (fun j ↦ (β j)⁻¹) * R.matrix⁻¹.val.map incFT) * (m a).map (ofHom incKT) *
        (R.matrix.val.map incFT * Matrix.diagonal β) = _
    calc (Matrix.diagonal (fun j ↦ (β j)⁻¹) * R.matrix⁻¹.val.map incFT) * (m a).map (ofHom incKT) *
          (R.matrix.val.map incFT * Matrix.diagonal β)
        = Matrix.diagonal (fun j ↦ (β j)⁻¹) *
            (R.matrix⁻¹.val.map incFT * (m a).map (ofHom incKT) * R.matrix.val.map incFT) *
            Matrix.diagonal β := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (β j)⁻¹) * Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s)) *
            Matrix.diagonal β := by rw [hmap0]
      _ = Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s)) := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; funext j; field_simp [hβ0 j]
  have hz_R : IsLieChart A_R (genericBase K_R) V_R z_R
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s))) := by
    have hfn : (fun a : 𝓞 (P.E s) ↦ B_T⁻¹.val * (m a).map (ofHom incKT) * B_T.val) =
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s))) := funext hm_conj_F
    exact hfn ▸ hz_R_lin
  have hlat_R : lieLattice A_R z_R =
      markedAxisLattice hKT B_T (lieLattice S.principal.group w) := by
    rw [hlat_R_gl, lieLattice_baseChange hbc_R powers.relativeDimension hw]
    rfl
  have h_eig_R (τ : P.Φ s) (y : K_R) :
      Pi.single τ y ∈ lieLattice A_R z_R ↔ y ∈ (algebraMap (𝓞 K_R) K_R).range := by
    rw [hlat_R]; exact h_eig_T τ y
  -- Step 1: Reflex-fixing `σ : ℂ ≃+* ℂ` mapping `Φ τ₁ ↦ Φ τ₂` and fixing the CM type `Φ`!
  obtain ⟨σ, hpe_σ, hperm_σ, hσΦ⟩ := ERH.MarkedCotangent.exists_reflexFixing_placeEquiv_eq P s τ₁ τ₂
  let ρ₀ : K_R →ₐ[ℚ] ℂ := K_R.val
  let ρ₁ : K_R →ₐ[ℚ] ℂ :=
    { toRingHom := σ.toRingHom.comp K_R.val.toRingHom
      commutes' := fun q ↦ by simp }
  let ρ₁_F : R.field →ₐ[ℚ] ℂ := ρ₁.comp (IntermediateField.inclusion hRF)
  let η₀ : TM.K →+* ℂ := TM.K.val.toRingHom
  let η₁ : TM.K →+* ℂ := σ.toRingHom.comp η₀
  have hρ₀_K : (ρ₀.comp (IntermediateField.inclusion hKT)).toRingHom = η₀ := rfl
  have hρ₁_K : (ρ₁.comp (IntermediateField.inclusion hKT)).toRingHom = η₁ := rfl
  -- Step 2: Normal closure `K₀ ≥ K_R`, base varieties `A₀, B₀ / Spec K₀`, and complex fibres `X₁, X₂`!
  obtain ⟨K₀, _, hNormK₀, hKRK₀⟩ := exists_normal_sup K_R
  let σ₀ : K₀ ≃ₐ[ℚ] K₀ := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal K₀ σ
  let inc₀ : K_R →+* K₀ := (IntermediateField.inclusion hKRK₀).toRingHom
  let inc₁ : K_R →+* K₀ := σ₀.toRingHom.comp inc₀
  have hK₀_inc₀ : K₀.val.toRingHom.comp inc₀ = ρ₀.toRingHom := rfl
  have hK₀_inc₁ : K₀.val.toRingHom.comp inc₁ = ρ₁.toRingHom := RingHom.ext fun _ ↦ rfl
  let A_R_gen := (Over.pullback (genericBase K_R)).obj A_R
  let A₀ := (Over.pullback (New.specMap inc₀)).obj A_R_gen
  let B₀ := (Over.pullback (New.specMap inc₁)).obj A_R_gen
  let X₁ := (Over.pullback (CubicalFibreModel.complexBase η₀)).obj S.principal.group
  let X₂ := (Over.pullback (CubicalFibreModel.complexBase η₁)).obj S.principal.group
  let A₀_ℂ := (Over.pullback (New.specMap K₀.val.toRingHom)).obj A₀
  let B₀_ℂ := (Over.pullback (New.specMap K₀.val.toRingHom)).obj B₀
  -- Base-change compositions `Spec ℂ → Spec K₀ → Spec K_R → Spec (𝓞 K_R) → Spec (𝓞 TM.K)`.
  have hcb_R₀ : CubicalFibreModel.complexBase ρ₀.toRingHom ≫ bKR = CubicalFibreModel.complexBase η₀ := by
    simp only [CubicalFibreModel.complexBase, bKR, intBase, New.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hcb_R₁ : CubicalFibreModel.complexBase ρ₁.toRingHom ≫ bKR = CubicalFibreModel.complexBase η₁ := by
    simp only [CubicalFibreModel.complexBase, bKR, intBase, New.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hbase_A₀ : New.specMap K₀.val.toRingHom ≫ New.specMap inc₀ ≫ genericBase K_R =
      CubicalFibreModel.complexBase ρ₀.toRingHom := by
    rw [← Category.assoc, spMap_comp_eq' hK₀_inc₀]; exact specMap_comp_genericBase ρ₀.toRingHom
  have hbase_B₀ : New.specMap K₀.val.toRingHom ≫ New.specMap inc₁ ≫ genericBase K_R =
      CubicalFibreModel.complexBase ρ₁.toRingHom := by
    rw [← Category.assoc, spMap_comp_eq' hK₀_inc₁]; exact specMap_comp_genericBase ρ₁.toRingHom
  obtain ⟨pA₀_comp, hpA₀_comp, hpA₀_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_R_gen) (New.specMap inc₀))
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_R) (genericBase K_R))
  obtain ⟨pB₀_comp, hpB₀_comp, hpB₀_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_R_gen) (New.specMap inc₁))
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_R) (genericBase K_R))
  obtain ⟨pA₀ℂ, hpA₀ℂ, hpA₀ℂ_fst⟩ := New.ModelDescent.compose_linear_base_changes hbase_A₀
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A₀) (New.specMap K₀.val.toRingHom)) hpA₀_comp
  obtain ⟨pB₀ℂ, hpB₀ℂ, hpB₀ℂ_fst⟩ := New.ModelDescent.compose_linear_base_changes hbase_B₀
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B₀) (New.specMap K₀.val.toRingHom)) hpB₀_comp
  obtain ⟨pA₀ℂ_S, hpA₀ℂ_S, hpA₀ℂ_S_fst⟩ := New.ModelDescent.compose_linear_base_changes hcb_R₀ hpA₀ℂ hbc_R
  obtain ⟨pB₀ℂ_S, hpB₀ℂ_S, hpB₀ℂ_S_fst⟩ := New.ModelDescent.compose_linear_base_changes hcb_R₁ hpB₀ℂ hbc_R
  obtain ⟨eX₁, heX₁_lin, heX₁_eq⟩ := New.ModelDescent.exists_linearIso_over_model
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (CubicalFibreModel.complexBase η₀))
    hpA₀ℂ_S
  obtain ⟨eX₂, heX₂_lin, heX₂_eq⟩ := New.ModelDescent.exists_linearIso_over_model
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (CubicalFibreModel.complexBase η₁))
    hpB₀ℂ_S
  have : IsLinear (R := 𝓞 (P.E s)) eX₁.hom := heX₁_lin
  have : IsLinear (R := 𝓞 (P.E s)) eX₂.hom := heX₂_lin
  -- Step 3: Set up `W₂ : WeilData (P.E s)`, `u₂`, projective embeddings, and `CoverFrame`s on `X₁, X₂`!
  let PR₁ := R.reading ρ₁_F
  let T₁ := PR₁.periods
  let W₁_rec := PR₁.weil
  let σ₁ := PR₁.lift
  have hσ₁_eq (i : P.Φ s) (a : P.E s) : σ₁ (Φ i a) = σ (Φ i a) := by
    rw [scaledReciprocity_reading_lift_phi_eq S hw R ρ₁_F i a]
    change σ (R.field.val (cmEmb0 i a)) = σ (Φ i a)
    rfl
  have hpe₁ : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding =
      (inferInstance : CMType (P.E s)).toPlaceEmbedding := by
    have hee : placeEquivOfRingEquiv (P.E s) σ₁ = placeEquivOfRingEquiv (P.E s) σ := by
      ext1 i; exact congrArg InfinitePlace.mk (RingHom.ext (hσ₁_eq i))
    have eqΦ : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.Φ =
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ := by
      funext i
      obtain ⟨j, rfl⟩ := (placeEquivOfRingEquiv (P.E s) σ₁).surjective i
      ext a
      rw [← CMType.conjBy_Phi, hee, ← CMType.conjBy_Phi]
      exact hσ₁_eq j a
    have hconj_eq : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding =
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding := by
      cases h₁ : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding
      cases h₂ : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
      rw [h₁, h₂] at eqΦ
      cases eqΦ
      rfl
    exact hconj_eq.trans hpe_σ
  let W₂_box : PLift (WeilData (P.E s)) := ⟨transportWeilData hpe₁ W₁_rec.weil⟩
  let u₁ : Uniformisation X₁ (InfinitePlace (P.E s) × Unit → ℂ) := S.uniformisation
  let u₂ : Uniformisation X₂ (InfinitePlace (P.E s) × Unit → ℂ) :=
    letI := W₁_rec.weil
    T₁.uniformisation.ofLinearEquiv (T₁.fockCoordinates W₁_rec.correction)
  have hlat₁ : u₁.lattice = (letI := (inferInstance : WeilData (P.E s)); realLattice (P.E s) Unit) := S.lattice
  have hlat₂ : u₂.lattice = (letI := W₂_box.down; realLattice (P.E s) Unit) := by
    rw [transportWeilData_realLattice hpe₁ W₁_rec.weil]
    let := W₁_rec.weil
    exact T₁.fockLattice W₁_rec.correction W₁_rec.ideal
  have hcm₁ : ∀ (a : 𝓞 (P.E s)) z, u₁.expMap (cmActionFock (P.E s) Unit a z) = a • u₁.expMap z :=
    S.uniformisation_cm
  have hcm₂ : ∀ (a : 𝓞 (P.E s)) z, u₂.expMap (cmActionFock (P.E s) Unit a z) = a • u₂.expMap z := by
    intro a z
    let := W₁_rec.weil
    have hΦ : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.Φ = Φ :=
      congrArg (fun p : PlaceEmbedding (P.E s) ↦ p.Φ) hpe₁
    have hact_eq : cmActionFock (P.E s) Unit a z =
        cmActionFock (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) Unit a z := by
      ext ⟨w_p, u_p⟩
      change Φ w_p (a : P.E s) * z (w_p, u_p) =
        (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.Φ w_p (a : P.E s) * z (w_p, u_p)
      rw [hΦ]
    rw [hact_eq]
    let h := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₁)
      (A := S.principal.group)
    apply h.pointEquiv.injective
    apply (cancel_epi (complexBaseIso η₁).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact T₁.fockCM W₁_rec.correction a z
  let π₁ : X₁.left ⟶ S.principal.group.left :=
    ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η₀)).counit.app S.principal.group).left
  let π₂ : X₂.left ⟶ S.principal.group.left :=
    ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η₁)).counit.app S.principal.group).left
  let L₁ := S.principal.line.pull π₁
  let L₂ := S.principal.line.pull π₂
  have hparL₁ : L₁.picClass.ParallelogramLaw (A := X₁) := by
    rw [← Pic.pull_picClass]
    exact (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₀)
      (A := S.principal.group)).parallelogram_pull _ S.parallelogram
  have hparL₂ : L₂.picClass.ParallelogramLaw (A := X₂) := by
    rw [← Pic.pull_picClass]
    exact (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₁)
      (A := S.principal.group)).parallelogram_pull _ S.parallelogram
  obtain ⟨_, d_pow, J_pow, _, N₁, hN₁_cls, emb₁, _⟩ := id powers
  have hparN₁ : N₁.picClass.ParallelogramLaw (A := X₁) := by
    intro T x y
    rw [hN₁_cls]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d_pow] using
      congrArg (d_pow • ·) (hparL₁ x y)
  obtain ⟨f_conj, hH_conj, -⟩ :=
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₀)
      (A := S.principal.group)).exists_comparison
      (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₁)
        (A := S.principal.group))
      (New.specMap σ.toRingHom) (Spec.map_comp _ _).symm
  let N₂ := N₁.pull f_conj.left
  have emb₂ : N₂.IsProjEmbedding X₂.hom := emb₁.of_isPullback hH_conj.isPullback
  have hparN₂ : N₂.picClass.ParallelogramLaw (A := X₂) := by
    dsimp only [N₂]
    rw [← Pic.pull_picClass]
    exact hH_conj.parallelogram_pull _ hparN₁
  -- Build `CoverFrame`s `F₁` for `L₁` and `F₂` for `L₂`!
  let C₁ := S.geometricChart.chart
  have hpt₁ (z : InfinitePlace (P.E s) × Unit → ℂ) : atGeneric (O := ℂ) u₁.expMap z ≫ π₁ = C₁.point z := by
    let : ModuleObj ℤ (S.principal.model S.parallelogram).group := New.instModuleObjInt
    exact (complexPointEquiv_left (M := S.principal.model S.parallelogram)
      (Variety.isGroupBaseChange_counit (O := ℤ) (CubicalFibreModel.complexBase η₀)) (u₁.expMap z)).symm
  have hlands₁ (z) (i : S.principal.chart) :
      LandsIn (atGeneric (O := ℂ) u₁.expMap z) (L₁.opens i) ↔ LandsIn (C₁.point z) (S.principal.line.opens i) :=
    landsIn_preimage.trans (hpt₁ z ▸ Iff.rfl)
  let F₁ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₁.expMap) L₁ :=
    { value := C₁.basis
      nonzero := fun z i hi ↦ C₁.nonzero z i ((hlands₁ z i).1 hi)
      analytic := fun z i hi ↦ C₁.analytic z i ((hlands₁ z i).1 hi)
      transition := fun z i j hi hj ↦ by
        change C₁.basis z i * S.principal.line.transition i j _ (atGeneric (O := ℂ) u₁.expMap z ≫ π₁) = _
        rw [hpt₁]; exact C₁.transition z i j ((hlands₁ z i).1 hi) ((hlands₁ z j).1 hj) }
  have hχ₁_ah : IsAppellHumbert (L := u₁.lattice) (New.fockForm (InfinitePlace (P.E s) × Unit))
      (fun l ↦ if hl : l ∈ realLattice (P.E s) Unit then
        ((stdLattice.semichar (finiteImage (mem_realLattice.1 hl).choose) : ℂ)⁻¹) else 1) := by
    have hstd := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) Unit)
    have hlat_rw : u₁.lattice = realLattice (P.E s) Unit := hlat₁
    rw [hlat_rw]
    refine ⟨hstd.re_symm, fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩
    · obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
      have hch : (mem_realLattice.1 hl).choose = γ := injective_realImageHom (mem_realLattice.1 hl).choose_spec.2
      simp only [hl, ↓reduceDIte, hch]
      simpa [canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit)] using
        hstd.norm_eq_one (realImage γ) hl
    · obtain ⟨γ₁, hγ₁, rfl⟩ := mem_realLattice.1 hl
      obtain ⟨γ₂, hγ₂, rfl⟩ := mem_realLattice.1 hm
      have hsum_mem : realImage γ₁ + realImage γ₂ ∈ realLattice (P.E s) Unit :=
        (realLattice (P.E s) Unit).add_mem hl hm
      have hch1 : (mem_realLattice.1 hl).choose = γ₁ := injective_realImageHom (mem_realLattice.1 hl).choose_spec.2
      have hch2 : (mem_realLattice.1 hm).choose = γ₂ := injective_realImageHom (mem_realLattice.1 hm).choose_spec.2
      have hch3 : (mem_realLattice.1 hsum_mem).choose = γ₁ + γ₂ :=
        injective_realImageHom ((mem_realLattice.1 hsum_mem).choose_spec.2.trans (map_add realImageHom γ₁ γ₂).symm)
      simp only [hl, hm, hsum_mem, ↓reduceDIte, hch1, hch2, hch3]
      have hsc := hstd.semicharacter (realImage γ₁) hl (realImage γ₂) hm
      have hsum_eq : realImage γ₁ + realImage γ₂ = realImage (γ₁ + γ₂) := (map_add realImageHom γ₁ γ₂).symm
      rw [hsum_eq, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit)] at hsc
      simpa [canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit)] using hsc
  have hF₁ : ∀ l ∈ u₁.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₁.expMap z) (L₁.opens i) →
      F₁.value (z + l) i =
        (if hl : l ∈ realLattice (P.E s) Unit then
          ((stdLattice.semichar (finiteImage (mem_realLattice.1 hl).choose) : ℂ)⁻¹) else 1) *
        Complex.exp ((New.fockForm _) l z + (New.fockForm _) l l / 2) * F₁.value z i := by
    intro l hl z i hi
    have hl' : l ∈ realLattice (P.E s) Unit := hlat₁ ▸ hl
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl'
    have hch : (mem_realLattice.1 hl').choose = γ := injective_realImageHom (mem_realLattice.1 hl').choose_spec.2
    simp only [hl', ↓reduceDIte, hch]
    exact C₁.automorphy γ hγ z i ((hlands₁ z i).1 hi)
  obtain ⟨χ₂, F₂_pow, hχ₂_raw, hF₂_raw⟩ := by
    let := W₁_rec.weil
    exact exists_referenceFrame_of_fibrePairing
      (E := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)
      u₂ (T₁.fockLattice W₁_rec.correction W₁_rec.ideal)
      hparL₂ (W₁_rec.fibrePairing PR₁.calibrated)
  let F₂ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₂.expMap) L₂ :=
    { value := F₂_pow.value
      nonzero := F₂_pow.unit
      analytic := F₂_pow.analytic
      transition := fun z i j hi hj ↦ by
        have h := F₂_pow.changeChart z i j hi hj
        rwa [pow_one] at h }
  have hχ₂_ah : IsAppellHumbert (L := u₂.lattice) (New.fockForm (InfinitePlace (P.E s) × Unit)) χ₂ := by
    let := W₁_rec.weil
    have hlat_eq : u₂.lattice = realLattice (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) Unit :=
      T₁.fockLattice W₁_rec.correction W₁_rec.ideal
    rw [hlat_eq]
    exact hχ₂_raw
  have hF₂ : ∀ l ∈ u₂.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₂.expMap z) (L₂.opens i) →
      F₂.value (z + l) i = χ₂ l * Complex.exp ((New.fockForm _) l z + (New.fockForm _) l l / 2) * F₂.value z i := by
    intro l hl z i hi
    let := W₁_rec.weil
    have hl' : l ∈ realLattice (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) Unit := by
      rwa [← T₁.fockLattice W₁_rec.correction W₁_rec.ideal]
    exact hF₂_raw l hl' z i hi
  -- Step 4: Complex `𝓞 (P.E s)`-linear isogeny `φ_X : X₁ ⟶ X₂` and complements!
  obtain ⟨𝔨, h𝔨_ne, r, φ_X, hφ_X_lin, g_X, hg_X_lin, L_φ, hr_star, hr_pos, hr_span,
    hφ_exp, hfock, hφg_X, hgφ_X, hcomp_X⟩ :=
    exists_cm_complex_isogeny_of_same_cmType (inferInstance : WeilData (P.E s)) W₂_box.down
      u₁ u₂ hlat₁ hlat₂ hcm₁ hcm₂ emb₁ hparN₁ emb₂ hparN₂
  have : IsLinear (R := 𝓞 (P.E s)) φ_X := hφ_X_lin
  have : IsLinear (R := 𝓞 (P.E s)) g_X := hg_X_lin
  have h𝔨_pos : 0 < 𝔨.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h𝔨_ne)
  let φ_ℂ : A₀_ℂ ⟶ B₀_ℂ := eX₁.inv ≫ φ_X ≫ eX₂.hom
  let g_ℂ : B₀_ℂ ⟶ A₀_ℂ := eX₂.inv ≫ g_X ≫ eX₁.hom
  have heX₁_inv_lin : IsLinear (R := 𝓞 (P.E s)) eX₁.inv := ⟨fun a ↦ by
    apply (cancel_mono eX₁.hom).1
    rw [Category.assoc, eX₁.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eX₁.inv_hom_id]⟩
  have heX₂_inv_lin : IsLinear (R := 𝓞 (P.E s)) eX₂.inv := ⟨fun a ↦ by
    apply (cancel_mono eX₂.hom).1
    rw [Category.assoc, eX₂.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eX₂.inv_hom_id]⟩
  have hφ_ℂ_lin : IsLinear (R := 𝓞 (P.E s)) φ_ℂ := ⟨fun a ↦ by
    dsimp only [φ_ℂ]
    rw [← Category.assoc, ← Category.assoc, heX₁_inv_lin.smul_comp, Category.id_comp,
      hφ_X_lin.smul_comp, heX₂_lin.smul_comp, Category.assoc]⟩
  have hg_ℂ_lin : IsLinear (R := 𝓞 (P.E s)) g_ℂ := ⟨fun a ↦ by
    dsimp only [g_ℂ]
    rw [← Category.assoc, ← Category.assoc, heX₂_inv_lin.smul_comp, Category.id_comp,
      hg_X_lin.smul_comp, heX₁_lin.smul_comp, Category.assoc]⟩
  have hφg_ℂ : φ_ℂ ≫ g_ℂ = 𝔨.absNorm • 𝟙 A₀_ℂ := by
    simp only [φ_ℂ, g_ℂ, Category.assoc, eX₂.hom_inv_id_assoc]
    rw [← Category.assoc φ_X g_X, hφg_X, nsmul_comp, Category.id_comp, comp_nsmul, eX₁.inv_hom_id]
  have hgφ_ℂ : g_ℂ ≫ φ_ℂ = 𝔨.absNorm • 𝟙 B₀_ℂ := by
    simp only [φ_ℂ, g_ℂ, Category.assoc, eX₁.hom_inv_id_assoc]
    rw [← Category.assoc g_X φ_X, hgφ_X, nsmul_comp, Category.id_comp, comp_nsmul, eX₂.inv_hom_id]
  -- Step 5: Descend `φ_ℂ` to a normal number field `F ≥ K₀ ≥ K_R` with `σ_F : F ≃ₐ[ℚ] F`!
  have hsmA₀ : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A₀.hom := by
    have h1 : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_R_gen.hom :=
      MorphismProperty.of_isPullback
        (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (genericBase K_R) (A := A_R)).isPullback hsm_R
    exact MorphismProperty.of_isPullback
      (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (New.specMap inc₀) (A := A_R_gen)).isPullback h1
  obtain ⟨F, _, hNormF, hK₀F, φ_F, hφ_F_lin, g_F, hg_F_lin, e_aut, he_aut_lin,
    u_A, u_B, hu_A, hu_B, hu_A_fst, hu_B_fst, hφg_F, hgφ_F, hφ_F_ℂ⟩ :=
    exists_normal_field_isogeny_same_kernel A₀ B₀ hsmA₀ φ_ℂ g_ℂ h𝔨_pos hφg_ℂ hgφ_ℂ
  have : IsLinear (R := 𝓞 (P.E s)) φ_F := hφ_F_lin
  have : IsLinear (R := 𝓞 (P.E s)) g_F := hg_F_lin
  have : IsLinear (R := 𝓞 (P.E s)) e_aut.hom := he_aut_lin
  let σ_F : F ≃ₐ[ℚ] F := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal F σ
  have hKRF : K_R ≤ F := hKRK₀.trans hK₀F
  let inc_K₀F : K₀ →+* F := (IntermediateField.inclusion hK₀F).toRingHom
  let inc_A : K_R →+* F := (IntermediateField.inclusion hKRF).toRingHom
  let inc_B : K_R →+* F := σ_F.toRingHom.comp inc_A
  have hinc_A_eq : inc_K₀F.comp inc₀ = inc_A := rfl
  have hinc_B_eq : inc_K₀F.comp inc₁ = inc_B := by
    ext x; rfl
  let emb_F (τ : P.Φ s) : P.E s →+* F := inc_A.comp (cmEmb τ)
  -- Identify `e_aut` with a CM unit `u_unit : (𝓞 (P.E s))ˣ` on `X₂`!
  let e_X₂ : X₂ ≅ X₂ := eX₂ ≪≫ e_aut ≪≫ eX₂.symm
  have he_X₂_add : IsAddMonHom e_X₂.hom :=
    show IsAddMonHom (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv) from inferInstance
  have he_X₂_lin : IsLinear (R := 𝓞 (P.E s)) e_X₂.hom := ⟨fun a ↦ by
    change (a • 𝟙 X₂) ≫ (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv) = a • (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv)
    rw [← Category.assoc, ← Category.assoc, IsLinear.smul_comp, Category.id_comp,
      IsLinear.smul_comp, IsLinear.smul_comp, Category.assoc]⟩
  obtain ⟨u_unit, hu_unit_eq⟩ := by
    let := W₂_box.down
    exact exists_unit_of_cm_aut u₂ hlat₂ hcm₂ e_X₂
  have he_aut_eq : e_aut.hom = (u_unit : 𝓞 (P.E s)) • 𝟙 B₀_ℂ := by
    have h1 : eX₂.hom ≫ e_aut.hom ≫ eX₂.inv = (u_unit : 𝓞 (P.E s)) • 𝟙 X₂ := hu_unit_eq
    calc e_aut.hom = eX₂.inv ≫ (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv) ≫ eX₂.hom := by
          simp only [Category.assoc, eX₂.inv_hom_id_assoc, eX₂.inv_hom_id, Category.comp_id]
      _ = eX₂.inv ≫ ((u_unit : 𝓞 (P.E s)) • 𝟙 X₂) ≫ eX₂.hom := by rw [h1]
      _ = (u_unit : 𝓞 (P.E s)) • 𝟙 B₀_ℂ := by
          rw [IsLinear.smul_comp, Category.id_comp, ModuleObj.comp_smul, eX₂.inv_hom_id]
  -- Step 6: Adjust `r' := u_unit * star u_unit * r` and descend `L_BF.pairing φ_F φ_F = L_AF.pairing (r' • 𝟙) 𝟙`!
  let r' : 𝓞 (P.E s) := (u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s)) * r
  have hr'_star : star r' = r' := by
    simp only [r', star_mul', star_star, hr_star]; ring
  have hr'_pos (w_p : P.Φ s) : 0 < (Φ w_p (r' : P.E s)).re ∧ (Φ w_p (r' : P.E s)).im = 0 := by
    have hu_ne : Φ w_p ((u_unit : 𝓞 (P.E s)) : P.E s) ≠ 0 :=
      (map_ne_zero (Φ w_p)).2
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 (P.E s)) (P.E s))).2 u_unit.ne_zero)
    have hr_re : Φ w_p (r : P.E s) = ((Φ w_p (r : P.E s)).re : ℂ) :=
      Complex.ext rfl (by simp [(hr_pos w_p).2])
    have hprod : Φ w_p (r' : P.E s) =
        (((‖Φ w_p ((u_unit : 𝓞 (P.E s)) : P.E s)‖ ^ 2 * (Φ w_p (r : P.E s)).re) : ℝ) : ℂ) := by
      change Φ w_p (((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s) * (r : P.E s)) = _
      rw [map_mul, map_mul, map_star_complex (Φ w_p), Complex.star_def,
        Complex.mul_conj', ← Complex.ofReal_pow, hr_re]
      push_cast; rfl
    rw [hprod, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos (pow_pos (norm_pos_iff.2 hu_ne) 2) (hr_pos w_p).1, rfl⟩
  have hr'_span : Ideal.span ({r'} : Set (𝓞 (P.E s))) =
      𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 := by
    have hunit : IsUnit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) :=
      u_unit.isUnit.mul (u_unit.isUnit.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom)
    rw [← hr_span, show r' = r * ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) by ring]
    exact Ideal.span_singleton_mul_right_unit hunit r
  let A_F := (Over.pullback (New.specMap inc_K₀F)).obj A₀
  let B_F := (Over.pullback (New.specMap inc_K₀F)).obj B₀
  let π_AF_R : A_F.left ⟶ A_R.left := pullback.fst A₀.hom (New.specMap inc_K₀F) ≫ pA₀_comp.left
  let π_BF_R : B_F.left ⟶ A_R.left := pullback.fst B₀.hom (New.specMap inc_K₀F) ≫ pB₀_comp.left
  let π_AF : A_F.left ⟶ S.principal.group.left := π_AF_R ≫ p_R.left
  let π_BF : B_F.left ⟶ S.principal.group.left := π_BF_R ≫ p_R.left
  let L_AF := S.principal.line.pull π_AF
  let L_BF := S.principal.line.pull π_BF
  have hπ_AF_ℂ : eX₁.hom.left ≫ u_A.left ≫ π_AF = π₁ := by
    dsimp only [π_AF, π_AF_R]
    rw [← Category.assoc u_A.left, ← Category.assoc u_A.left, hu_A_fst]
    have h1 : pullback.fst A₀.hom (New.specMap K₀.val.toRingHom) ≫ pA₀_comp.left = pA₀ℂ.left := hpA₀ℂ_fst.symm
    rw [h1]
    have h2 : pA₀ℂ.left ≫ p_R.left = pA₀ℂ_S.left := hpA₀ℂ_S_fst.symm
    rw [h2]
    exact congrArg CommaMorphism.left heX₁_eq
  have hπ_BF_ℂ : eX₂.hom.left ≫ u_B.left ≫ π_BF = π₂ := by
    dsimp only [π_BF, π_BF_R]
    rw [← Category.assoc u_B.left, ← Category.assoc u_B.left, hu_B_fst]
    have h1 : pullback.fst B₀.hom (New.specMap K₀.val.toRingHom) ≫ pB₀_comp.left = pB₀ℂ.left := hpB₀ℂ_fst.symm
    rw [h1]
    have h2 : pB₀ℂ.left ≫ p_R.left = pB₀ℂ_S.left := hpB₀ℂ_S_fst.symm
    rw [h2]
    exact congrArg CommaMorphism.left heX₂_eq
  let u_X₁ : (Over.map (New.specMap F.val.toRingHom)).obj X₁ ⟶ A_F :=
    (Over.map (New.specMap F.val.toRingHom)).map eX₁.hom ≫ u_A
  let u_X₂ : (Over.map (New.specMap F.val.toRingHom)).obj X₂ ⟶ B_F :=
    (Over.map (New.specMap F.val.toRingHom)).map eX₂.hom ≫ u_B
  have hu_X₁ : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_X₁ := by
    refine ⟨?_, fun {Z} ↦ ?_⟩
    · have hsq : IsPullback eX₁.hom.left X₁.hom A₀_ℂ.hom (𝟙 _) :=
        .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
      simpa only [u_X₁, Over.comp_left, Over.map_map_left, Category.id_comp] using hsq.paste_horiz hu_A.isPullback
    · have hpe (x : Z ⟶ X₁) : (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₁ =
          hu_A.pointEquiv (x ≫ eX₁.hom) := by
        change (Over.map (New.specMap F.val.toRingHom)).map x ≫
            (Over.map (New.specMap F.val.toRingHom)).map eX₁.hom ≫ u_A =
          (Over.map (New.specMap F.val.toRingHom)).map (x ≫ eX₁.hom) ≫ u_A
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
      exact ⟨fun x y ↦ by simp only [hpe, add_comp, map_add],
        fun c x ↦ by simp only [hpe, IsLinear.smul_comp, map_smul]⟩
  have hu_X₂ : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_X₂ := by
    refine ⟨?_, fun {Z} ↦ ?_⟩
    · have hsq : IsPullback eX₂.hom.left X₂.hom B₀_ℂ.hom (𝟙 _) :=
        .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
      simpa only [u_X₂, Over.comp_left, Over.map_map_left, Category.id_comp] using hsq.paste_horiz hu_B.isPullback
    · have hpe (x : Z ⟶ X₂) : (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₂ =
          hu_B.pointEquiv (x ≫ eX₂.hom) := by
        change (Over.map (New.specMap F.val.toRingHom)).map x ≫
            (Over.map (New.specMap F.val.toRingHom)).map eX₂.hom ≫ u_B =
          (Over.map (New.specMap F.val.toRingHom)).map (x ≫ eX₂.hom) ≫ u_B
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
      exact ⟨fun x y ↦ by simp only [hpe, add_comp, map_add],
        fun c x ↦ by simp only [hpe, IsLinear.smul_comp, map_smul]⟩
  let φ_X' : X₁ ⟶ X₂ := (u_unit : 𝓞 (P.E s)) • φ_X
  have hφ_X'_lin : IsLinear (R := 𝓞 (P.E s)) φ_X' := ⟨fun a ↦ by
    dsimp only [φ_X']
    rw [ModuleObj.comp_smul, IsLinear.smul_comp, Category.id_comp, smul_comm]⟩
  have hφ_X'_bc : u_X₁ ≫ φ_F = (Over.map (New.specMap F.val.toRingHom)).map φ_X' ≫ u_X₂ := by
    dsimp only [u_X₁, u_X₂, φ_X']
    rw [Category.assoc, hφ_F_ℂ, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← Category.assoc ((Over.map (New.specMap F.val.toRingHom)).map _),
      ← CategoryTheory.Functor.map_comp]
    congr 2
    dsimp only [φ_ℂ]
    rw [he_aut_eq, Category.assoc, Category.assoc, eX₁.hom_inv_id_assoc,
      ModuleObj.comp_smul, Category.comp_id, IsLinear.smul_comp, ModuleObj.comp_smul]
  have hpair_F :
      L_BF.picClass.pairing (A := B_F) (T := A_F) φ_F φ_F =
      L_AF.picClass.pairing (A := A_F) (T := A_F) (r' • 𝟙 A_F) (𝟙 A_F) := by
    refine picClass_pairing_descend_field φ_F r' hu_X₁ hu_X₂ φ_X' hφ_X'_bc ?_
    have hL₁_eq : L_AF.pull u_X₁.left = L₁ := by
      dsimp only [L_AF, u_X₁, L₁]
      rw [← LineBundle.pull_comp, ← hπ_AF_ℂ]; rfl
    have hL₂_eq : L_BF.pull u_X₂.left = L₂ := by
      dsimp only [L_BF, u_X₂, L₂]
      rw [← LineBundle.pull_comp, ← hπ_BF_ℂ]; rfl
    rw [hL₁_eq, hL₂_eq]
    let L' : (InfinitePlace (P.E s) × Unit → ℂ) →L[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
      (cmActionFock (P.E s) Unit u_unit).comp L_φ
    refine picClass_pairing_eq_of_fockForm_pull u₁ u₂ hcm₁ emb₁ hparN₁ hparL₁ hparL₂
      hχ₁_ah hχ₂_ah F₁ F₂ hF₁ hF₂ r' hr'_star φ_X' L' ?_ ?_
    · intro z
      change u₁.expMap z ≫ ((u_unit : 𝓞 (P.E s)) • φ_X) = u₂.expMap (cmActionFock (P.E s) Unit u_unit (L_φ z))
      rw [ModuleObj.comp_smul, hφ_exp, hcm₂]
    · intro x y
      have h1 : (New.fockForm (InfinitePlace (P.E s) × Unit))
          (cmActionFock (P.E s) Unit u_unit (L_φ x)) (cmActionFock (P.E s) Unit u_unit (L_φ y)) =
          (New.fockForm (InfinitePlace (P.E s) × Unit))
          (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ x)) (L_φ y) := by
        simp only [New.fockForm_apply, dotProduct, Pi.star_apply, cmActionFock_apply]
        refine Finset.sum_congr rfl fun ⟨w_p, i_p⟩ _ ↦ ?_
        rw [show (((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s)) : 𝓞 (P.E s)) : P.E s) =
          ((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s) from rfl,
          map_mul, map_star_complex (Φ w_p), star_mul, star_mul, star_mul, star_star]
        ring
      change (New.fockForm _) (cmActionFock (P.E s) Unit u_unit (L_φ x))
          (cmActionFock (P.E s) Unit u_unit (L_φ y)) = _
      rw [h1]
      have hcomm : cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ x) =
          L_φ (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) x) := by
        have hdiff (z : InfinitePlace (P.E s) × Unit → ℂ) :
            (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ z) -
              L_φ (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) z)) ∈ u₂.lattice := by
          rw [u₂.eq_zero_iff, map_sub, sub_eq_zero, hcm₂, ← hφ_exp, ← hφ_exp, hcm₁, IsLinear.smul_comp]
        have hcont : Continuous (fun z ↦ (⟨cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ z) -
            L_φ (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) z), hdiff z⟩ : u₂.lattice)) :=
          (((cmActionFock (P.E s) Unit _).comp L_φ) - (L_φ.comp (cmActionFock (P.E s) Unit _))).continuous.subtype_mk hdiff
        let S₀ : Set (InfinitePlace (P.E s) × Unit → ℂ) :=
          (fun z ↦ (⟨_, hdiff z⟩ : u₂.lattice)) ⁻¹' {⟨0, u₂.lattice.zero_mem⟩}
        have huniv : S₀ = Set.univ := (isClopen_iff.1 ((isClopen_discrete _).preimage hcont)).resolve_left
          (Set.Nonempty.ne_empty ⟨0, by change (⟨_, hdiff 0⟩ : u₂.lattice) = ⟨0, u₂.lattice.zero_mem⟩; simp⟩)
        exact sub_eq_zero.1 (congrArg Subtype.val (huniv ▸ Set.mem_univ x))
      rw [hcomm, hfock]
      congr 2
      ext ⟨w_p, i_p⟩
      rw [cmActionFock_apply, cmActionFock_apply, cmActionFock_apply]
      change Φ w_p (r : P.E s) * (Φ w_p ((((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s)) : 𝓞 (P.E s)) : P.E s)) * x (w_p, i_p)) =
        Φ w_p (r' : P.E s) * x (w_p, i_p)
      have hr'_coe : (r' : P.E s) = ((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s) * (r : P.E s) := rfl
      have hu_coe : ((((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s)) : 𝓞 (P.E s)) : P.E s)) =
          ((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s) := rfl
      rw [hr'_coe, hu_coe, map_mul, map_mul, map_mul]
      ring
  -- Step 7: Integral models `A_int, B_int / Spec (𝓞 F)` pulled back from `(A_R, z_R)`!
  let A_int := (Over.pullback (intBaseOfRingHom inc_A)).obj A_R
  let B_int := (Over.pullback (intBaseOfRingHom inc_B)).obj A_R
  let pA_int : (Over.map (intBaseOfRingHom inc_A)).obj A_int ⟶ A_R :=
    (Over.mapPullbackAdj (intBaseOfRingHom inc_A)).counit.app A_R
  let pB_int : (Over.map (intBaseOfRingHom inc_B)).obj B_int ⟶ A_R :=
    (Over.mapPullbackAdj (intBaseOfRingHom inc_B)).counit.app A_R
  have hbcA_int : IsGroupBaseChange (intBaseOfRingHom inc_A) (R := 𝓞 (P.E s)) pA_int :=
    Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_R) (intBaseOfRingHom inc_A)
  have hbcB_int : IsGroupBaseChange (intBaseOfRingHom inc_B) (R := 𝓞 (P.E s)) pB_int :=
    Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_R) (intBaseOfRingHom inc_B)
  have hsmA_int : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_int.hom :=
    MorphismProperty.of_isPullback hbcA_int.isPullback hsm_R
  have hsmB_int : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) B_int.hom :=
    MorphismProperty.of_isPullback hbcB_int.isPullback hsm_R
  let zA := pullChart pA_int z_R
  let zB := pullChart pB_int z_R
  have hzA : IsLieChart A_int (genericBase F) (pA_int.left ⁻¹ᵁ V_R) zA
      (fun a : 𝓞 (P.E s) ↦ (Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s))).map (ofHom inc_A)) :=
    ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom inc_A hbcA_int hz_R
  have hzB : IsLieChart B_int (genericBase F) (pB_int.left ⁻¹ᵁ V_R) zB
      (fun a : 𝓞 (P.E s) ↦ (Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s))).map (ofHom inc_B)) :=
    ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom inc_B hbcB_int hz_R
  have heigA : ∀ c : F, Pi.single τ₂ c ∈ lieLattice A_int zA ↔ c ∈ Set.range (algebraMap (𝓞 F) F) :=
    exact_integral_eigenline_lieLattice_baseChange inc_A hbcA_int hsm_R hz_R (h_eig_R τ₂)
  have heigB : ∀ c : F, Pi.single τ₁ c ∈ lieLattice B_int zB ↔ c ∈ Set.range (algebraMap (𝓞 F) F) :=
    exact_integral_eigenline_lieLattice_baseChange inc_B hbcB_int hsm_R hz_R (h_eig_R τ₁)
  have hgenA : genericBase F ≫ intBaseOfRingHom inc_A = New.specMap inc_K₀F ≫ New.specMap inc₀ ≫ genericBase K_R := by
    let : Algebra K_R F := inc_A.toAlgebra
    have hmap : ringOfIntegersMap inc_A = algebraMap (𝓞 K_R) (𝓞 F) := by ext x; rfl
    have h1 : genericBase F ≫ intBaseOfRingHom inc_A = New.specMap inc_A ≫ genericBase K_R := by
      simpa only [intBaseOfRingHom, intBase, hmap] using genericBase_comp_intBase K_R F
    rw [h1, ← Category.assoc, spMap_comp_eq' hinc_A_eq]
  have hgenB : genericBase F ≫ intBaseOfRingHom inc_B = New.specMap inc_K₀F ≫ New.specMap inc₁ ≫ genericBase K_R := by
    let : Algebra K_R F := inc_B.toAlgebra
    have hmap : ringOfIntegersMap inc_B = algebraMap (𝓞 K_R) (𝓞 F) := by ext x; rfl
    have h1 : genericBase F ≫ intBaseOfRingHom inc_B = New.specMap inc_B ≫ genericBase K_R := by
      simpa only [intBaseOfRingHom, intBase, hmap] using genericBase_comp_intBase K_R F
    rw [h1, ← Category.assoc, spMap_comp_eq' hinc_B_eq]
  obtain ⟨qAi, hqAi, hqAi_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_int) (genericBase F)) hbcA_int
  obtain ⟨qBi, hqBi, hqBi_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B_int) (genericBase F)) hbcB_int
  obtain ⟨qAF, hqAF, hqAF_fst⟩ := New.ModelDescent.compose_linear_base_changes hgenA.symm
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A₀) (New.specMap inc_K₀F)) hpA₀_comp
  obtain ⟨qBF, hqBF, hqBF_fst⟩ := New.ModelDescent.compose_linear_base_changes hgenB.symm
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B₀) (New.specMap inc_K₀F)) hpB₀_comp
  obtain ⟨eA_int, heA_int_lin, heA_int_eq⟩ := New.ModelDescent.exists_linearIso_over_model hqAi hqAF
  obtain ⟨eB_int, heB_int_lin, heB_int_eq⟩ := New.ModelDescent.exists_linearIso_over_model hqBi hqBF
  have : IsLinear (R := 𝓞 (P.E s)) eA_int.hom := heA_int_lin
  have : IsLinear (R := 𝓞 (P.E s)) eB_int.hom := heB_int_lin
  have heA_inv_lin : IsLinear (R := 𝓞 (P.E s)) eA_int.inv := ⟨fun a ↦ by
    apply (cancel_mono eA_int.hom).1
    rw [Category.assoc, eA_int.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eA_int.inv_hom_id]⟩
  have heB_inv_lin : IsLinear (R := 𝓞 (P.E s)) eB_int.inv := ⟨fun a ↦ by
    apply (cancel_mono eB_int.hom).1
    rw [Category.assoc, eB_int.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eB_int.inv_hom_id]⟩
  let φ_int : (Over.pullback (genericBase F)).obj A_int ⟶ (Over.pullback (genericBase F)).obj B_int :=
    eA_int.hom ≫ φ_F ≫ eB_int.inv
  let g_int : (Over.pullback (genericBase F)).obj B_int ⟶ (Over.pullback (genericBase F)).obj A_int :=
    eB_int.hom ≫ g_F ≫ eA_int.inv
  have hφ_int_lin : IsLinear (R := 𝓞 (P.E s)) φ_int := ⟨fun a ↦ by
    dsimp only [φ_int]
    rw [← Category.assoc, ← Category.assoc, heA_int_lin.smul_comp, Category.id_comp,
      hφ_F_lin.smul_comp, heB_inv_lin.smul_comp, Category.assoc]⟩
  have hg_int_lin : IsLinear (R := 𝓞 (P.E s)) g_int := ⟨fun a ↦ by
    dsimp only [g_int]
    rw [← Category.assoc, ← Category.assoc, heB_int_lin.smul_comp, Category.id_comp,
      hg_F_lin.smul_comp, heA_inv_lin.smul_comp, Category.assoc]⟩
  have hφg_int : φ_int ≫ g_int = 𝔨.absNorm • 𝟙 _ := by
    simp only [φ_int, g_int, Category.assoc, eB_int.inv_hom_id_assoc]
    rw [← Category.assoc φ_F g_F, hφg_F, nsmul_comp, Category.id_comp, comp_nsmul, eA_int.hom_inv_id]
  have hinc_B_τ₁ (a : P.E s) : inc_B (cmEmb τ₁ a) = emb_F τ₂ a := by
    apply F.val.injective
    change σ (Φ τ₁ a) = Φ τ₂ a
    exact hσΦ a
  have hmA_diag (a : 𝓞 (P.E s)) : ∃ χA : P.Φ s → F,
      (Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s))).map (ofHom inc_A) = Matrix.diagonal χA ∧
        χA τ₂ = emb_F τ₂ (a : P.E s) :=
    ⟨fun i ↦ inc_A (cmEmb i (a : P.E s)),
      by ext i j; by_cases h : i = j <;> simp [h], rfl⟩
  have hmB_diag (a : 𝓞 (P.E s)) : ∃ χB : P.Φ s → F,
      (Matrix.diagonal (fun j ↦ cmEmb j (a : P.E s))).map (ofHom inc_B) = Matrix.diagonal χB ∧
        χB τ₁ = emb_F τ₂ (a : P.E s) :=
    ⟨fun i ↦ inc_B (cmEmb i (a : P.E s)),
      by ext i j; by_cases h : i = j <;> simp [h], hinc_B_τ₁ (a : P.E s)⟩
  have hsepA (j : P.Φ s) (hj : j ≠ τ₂) : ∃ a : 𝓞 (P.E s),
      ((Matrix.diagonal (fun q ↦ cmEmb q (a : P.E s))).map (ofHom inc_A)) j j ≠ emb_F τ₂ (a : P.E s) := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)) (j, ()) (τ₂, ())
      (fun h ↦ hj (congrArg Prod.fst h))
    refine ⟨a, fun heq ↦ ha ?_⟩
    rw [Matrix.map_apply, Matrix.diagonal_apply_eq] at heq
    exact congrArg F.val heq
  have hsepB (j : P.Φ s) (hj : j ≠ τ₁) : ∃ a : 𝓞 (P.E s),
      ((Matrix.diagonal (fun q ↦ cmEmb q (a : P.E s))).map (ofHom inc_B)) j j ≠ emb_F τ₂ (a : P.E s) := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)) (j, ()) (τ₁, ())
      (fun h ↦ hj (congrArg Prod.fst h))
    refine ⟨a, fun heq ↦ ha ?_⟩
    rw [Matrix.map_apply, Matrix.diagonal_apply_eq] at heq
    have hval := congrArg F.val heq
    have hval' : σ (Φ j (a : P.E s)) = σ (Φ τ₁ (a : P.E s)) := by
      rw [hσΦ]
      exact hval
    exact σ.injective hval'
  -- Extract diagonal eigenline multiplier `c_φ : F` (`c_φ ≠ 0`) of `φ_int`!
  let hpAi := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_int) (genericBase F)
  let hpBi := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B_int) (genericBase F)
  let v_φ := genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F) (Pi.single τ₂ 1)
  let c_φ : F := v_φ τ₁
  have hφ_tan : genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F) (Pi.single τ₂ 1) =
      Pi.single τ₁ c_φ := by
    funext j
    by_cases hj : j = τ₁
    · subst hj; simp [c_φ, v_φ]
    · simp only [Pi.single_eq_of_ne hj]
      obtain ⟨a, ha⟩ := hsepB j hj
      obtain ⟨χA, hχA_eq, hχA_τ₂⟩ := hmA_diag a
      obtain ⟨χB, hχB_eq, _⟩ := hmB_diag a
      have hmul := genHomTangentMap_mulVec_of_isLinear hpAi hpBi φ_int hzA hzB a (Pi.single τ₂ 1)
      have hL : ((Matrix.diagonal (fun q ↦ cmEmb q (a : P.E s))).map (ofHom inc_A)).mulVec (Pi.single τ₂ (1 : F)) =
          emb_F τ₂ (a : P.E s) • Pi.single τ₂ 1 := by
        ext q; rw [hχA_eq, Matrix.mulVec_diagonal]
        by_cases hqt : q = τ₂
        · subst hqt; simp [hχA_τ₂]
        · simp [Pi.single_eq_of_ne hqt]
      have h_eq := congrFun hmul j
      rw [hL, show genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F)
          (emb_F τ₂ (a : P.E s) • Pi.single τ₂ 1) = emb_F τ₂ (a : P.E s) • v_φ from
          genHomTangentMap_smul hpAi hpBi φ_int hzA hzB (genDualBase_eq F) _ _,
        hχB_eq, Matrix.mulVec_diagonal] at h_eq
      have hne : χB j ≠ emb_F τ₂ (a : P.E s) := fun heq ↦ ha (by rw [hχB_eq, Matrix.diagonal_apply_eq]; exact heq)
      have h_eq' : emb_F τ₂ (a : P.E s) * v_φ j = χB j * v_φ j := h_eq
      have hsub : (χB j - emb_F τ₂ (a : P.E s)) * v_φ j = 0 := by linear_combination -h_eq'
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
  have hc_φ_ne : c_φ ≠ 0 := by
    intro h0
    have hcomp := genHomTangentMap_comp hpAi hpBi hpAi (z'' := zA) φ_int g_int hzA hzB (Pi.single τ₂ 1)
    have hsm_eq : φ_int ≫ g_int = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 _ := by
      rw [Nat.cast_smul_eq_nsmul]; exact hφg_int
    rw [genHomTangentMap_congr hpAi hpAi hsm_eq zA hzA (genDualBase_eq F) (Pi.single τ₂ 1),
      genHomTangentMap_smul_id hpAi (𝔨.absNorm : 𝓞 (P.E s)) hzA, hφ_tan, h0, Pi.single_zero] at hcomp
    have h0' : genHomTangentMap hpBi hpAi g_int zA hzB (genDualBase_eq F) 0 = 0 :=
      (genHomTangentMapₗ hpBi hpAi g_int zA hzB hzA (genDualBase_eq F)).map_zero
    rw [h0'] at hcomp
    obtain ⟨χA, hχA_eq, hχA_τ₂⟩ := hmA_diag (𝔨.absNorm : 𝓞 (P.E s))
    have hi₂ := congrFun hcomp τ₂
    rw [hχA_eq, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one, hχA_τ₂,
      show ((𝔨.absNorm : 𝓞 (P.E s)) : P.E s) = (𝔨.absNorm : P.E s) from map_natCast _ _,
      map_natCast] at hi₂
    exact (Nat.cast_ne_zero.2 h𝔨_pos.ne') hi₂
  have h_comp_int : ∀ p : ℕ, p.Prime →
      ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s)) (F' : IntermediateField ℚ ℂ) (_ : NumberField F') (hFF' : F ≤ F'),
        let inc := (IntermediateField.inclusion hFF').toRingHom
        let A_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj A_int)
        let B_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj B_int)
        ∃ (φ' : A_F' ⟶ B_F') (_ : IsLinear (R := 𝓞 (P.E s)) φ')
          (ψ' : B_F' ⟶ A_F') (_ : IsLinear (R := 𝓞 (P.E s)) ψ')
          (ψ'' : A_F' ⟶ B_F') (_ : IsLinear (R := 𝓞 (P.E s)) ψ''),
          p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
          (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := (Over.pullback (genericBase F)).obj A_int)
            (New.specMap inc)).pointEquiv.toFun (𝟙 A_F') ≫ φ_int =
            (Over.map (New.specMap inc)).map φ' ≫
              (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := (Over.pullback (genericBase F)).obj B_int)
                (New.specMap inc)).pointEquiv.toFun (𝟙 B_F') ∧
          φ' ≫ ψ' = α • 𝟙 A_F' ∧ ψ' ≫ ψ'' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 B_F' := by
    intro p hp
    obtain ⟨𝔮, α, ψ_X, hψ_X_lin, ψ'_X, hψ'_X_lin, hcop, hα_ne, h𝔨𝔮, hφψ_X, hψψ'_X⟩ := hcomp_X p hp
    have : IsLinear (R := 𝓞 (P.E s)) ψ_X := hψ_X_lin
    have : IsLinear (R := 𝓞 (P.E s)) ψ'_X := hψ'_X_lin
    let ψ_X' : X₂ ⟶ X₁ := ((u_unit⁻¹ : (𝓞 (P.E s))ˣ) : 𝓞 (P.E s)) • ψ_X
    let ψ'_X' : X₁ ⟶ X₂ := (u_unit : 𝓞 (P.E s)) • ψ'_X
    have hψ_X'_lin : IsLinear (R := 𝓞 (P.E s)) ψ_X' := ⟨fun a ↦ by
      dsimp only [ψ_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, Category.id_comp, smul_comm]⟩
    have hψ'_X'_lin : IsLinear (R := 𝓞 (P.E s)) ψ'_X' := ⟨fun a ↦ by
      dsimp only [ψ'_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, Category.id_comp, smul_comm]⟩
    have hφψ_X' : φ_X' ≫ ψ_X' = α • 𝟙 X₁ := by
      dsimp only [φ_X', ψ_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, smul_smul, Units.inv_mul, one_smul, hφψ_X]
    have hψψ'_X' : ψ_X' ≫ ψ'_X' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 X₂ := by
      dsimp only [ψ_X', ψ'_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, smul_smul, Units.mul_inv, one_smul, hψψ'_X]
    let u_Ai : (Over.map (New.specMap F.val.toRingHom)).obj X₁ ⟶ (Over.pullback (genericBase F)).obj A_int :=
      u_X₁ ≫ eA_int.inv
    let u_Bi : (Over.map (New.specMap F.val.toRingHom)).obj X₂ ⟶ (Over.pullback (genericBase F)).obj B_int :=
      u_X₂ ≫ eB_int.inv
    have hu_Ai : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_Ai := by
      refine ⟨?_, fun {Z} ↦ ?_⟩
      · have hsq : IsPullback eA_int.inv.left A_F.hom ((Over.pullback (genericBase F)).obj A_int).hom (𝟙 _) :=
          .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
        simpa only [u_Ai, Over.comp_left, Category.comp_id] using hu_X₁.isPullback.paste_horiz hsq
      · have hpe (x : Z ⟶ X₁) : (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_Ai =
            hu_X₁.pointEquiv x ≫ eA_int.inv := by
          change (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₁ ≫ eA_int.inv =
            ((Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₁) ≫ eA_int.inv
          rw [← Category.assoc]
        exact ⟨fun x y ↦ by simp only [hpe, map_add, add_comp],
          fun c x ↦ by simp only [hpe, map_smul, IsLinear.smul_comp]⟩
    have hu_Bi : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_Bi := by
      refine ⟨?_, fun {Z} ↦ ?_⟩
      · have hsq : IsPullback eB_int.inv.left B_F.hom ((Over.pullback (genericBase F)).obj B_int).hom (𝟙 _) :=
          .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
        simpa only [u_Bi, Over.comp_left, Category.comp_id] using hu_X₂.isPullback.paste_horiz hsq
      · have hpe (x : Z ⟶ X₂) : (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_Bi =
            hu_X₂.pointEquiv x ≫ eB_int.inv := by
          change (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₂ ≫ eB_int.inv =
            ((Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₂) ≫ eB_int.inv
          rw [← Category.assoc]
        exact ⟨fun x y ↦ by simp only [hpe, map_add, add_comp],
          fun c x ↦ by simp only [hpe, map_smul, IsLinear.smul_comp]⟩
    have hφ_int_bc : u_Ai ≫ φ_int = (Over.map (New.specMap F.val.toRingHom)).map φ_X' ≫ u_Bi := by
      dsimp only [u_Ai, u_Bi, φ_int]
      rw [Category.assoc, eA_int.inv_hom_id_assoc, ← Category.assoc, hφ_X'_bc, Category.assoc]
    obtain ⟨F', _, hFF', φ', hφ'_lin, ψ', hψ'_lin, ψ'', hψ''_lin, hφ'_base, hφψ', hψψ''⟩ :=
      exists_field_complementary_isogenies _ _ φ_int hu_Ai hu_Bi φ_X' hφ_int_bc ψ_X' ψ'_X' hφψ_X' hψψ'_X'
    exact ⟨𝔮, α, F', inferInstance, hFF', φ', hφ'_lin, ψ', hψ'_lin, ψ'', hψ''_lin,
      hcop, hα_ne, h𝔨𝔮, hφ'_base, hφψ', hψψ''⟩
  obtain ⟨cO, hcO, hcO_span⟩ := span_genHomTangent_eq_map_kernelIdeal hsmA_int hsmB_int hzA hzB
    τ₂ τ₁ (emb_F τ₂) hmA_diag hmB_diag hsepA hsepB heigA heigB φ_int c_φ hc_φ_ne hφ_tan h𝔨_ne h_comp_int
  -- Step 8: Pull back `φ_F` and `hpair_F` to EVERY `emb : F →ₐ[ℚ] ℂ`, extract `β * R.scale` ratio, and average!
  have hscale_emb (emb : F →ₐ[ℚ] ℂ) :
      let ρ_T : T →ₐ[ℚ] ℂ := emb.comp (IntermediateField.inclusion hKRF)
      let ρ_T' : T →ₐ[ℚ] ℂ := (emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKRF)
      ‖emb (cO : F)‖ ^ 2 *
          ‖ρ_T' (β τ₁) * R.scale (ρ_T'.comp (IntermediateField.inclusion hRF)) τ₁‖ ^ 2 =
        ‖emb (emb_F τ₂ (r' : P.E s))‖ *
          ‖ρ_T (β τ₂) * R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ₂‖ ^ 2 := by
    let ρ : K_R →ₐ[ℚ] ℂ := emb.comp (IntermediateField.inclusion hKRF)
    let ρ' : K_R →ₐ[ℚ] ℂ := (emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKRF)
    let ρ_F : R.field →ₐ[ℚ] ℂ := ρ.comp (IntermediateField.inclusion hRF)
    let ρ'_F : R.field →ₐ[ℚ] ℂ := ρ'.comp (IntermediateField.inclusion hRF)
    let η : TM.K →+* ℂ := (ρ_F.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
    let η' : TM.K →+* ℂ := (ρ'_F.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
    let Y_η := (Over.pullback (CubicalFibreModel.complexBase η)).obj S.principal.group
    let Y_η' := (Over.pullback (CubicalFibreModel.complexBase η')).obj S.principal.group
    have hbc_η : CubicalFibreModel.complexBase emb.toRingHom ≫ intBaseOfRingHom inc_A ≫ bKR =
        CubicalFibreModel.complexBase η := by
      simp only [CubicalFibreModel.complexBase, intBaseOfRingHom, bKR, intBase, New.specMap,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    have hbc_η' : CubicalFibreModel.complexBase emb.toRingHom ≫ intBaseOfRingHom inc_B ≫ bKR =
        CubicalFibreModel.complexBase η' := by
      simp only [CubicalFibreModel.complexBase, intBaseOfRingHom, bKR, intBase, New.specMap,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    have hbc_ρ : CubicalFibreModel.complexBase emb.toRingHom ≫ intBaseOfRingHom inc_A =
        CubicalFibreModel.complexBase ρ.toRingHom := by
      simp only [CubicalFibreModel.complexBase, intBaseOfRingHom, New.specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      rfl
    have hbc_ρ' : CubicalFibreModel.complexBase emb.toRingHom ≫ intBaseOfRingHom inc_B =
        CubicalFibreModel.complexBase ρ'.toRingHom := by
      simp only [CubicalFibreModel.complexBase, intBaseOfRingHom, New.specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      rfl
    have hcb_ρ_bKR : CubicalFibreModel.complexBase ρ.toRingHom ≫ bKR = CubicalFibreModel.complexBase η := by
      simp only [CubicalFibreModel.complexBase, bKR, intBase, New.specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      rfl
    have hcb_ρ'_bKR : CubicalFibreModel.complexBase ρ'.toRingHom ≫ bKR = CubicalFibreModel.complexBase η' := by
      simp only [CubicalFibreModel.complexBase, bKR, intBase, New.specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      rfl
    obtain ⟨p_ρ, hp_ρ, hp_ρ_fst⟩ := New.ModelDescent.factor_linear_base_change
      (CubicalFibreModel.complexBase ρ.toRingHom) bKR hcb_ρ_bKR
      (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η) (A := S.principal.group))
    obtain ⟨p_ρ', hp_ρ', hp_ρ'_fst⟩ := New.ModelDescent.factor_linear_base_change
      (CubicalFibreModel.complexBase ρ'.toRingHom) bKR hcb_ρ'_bKR
      (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η') (A := S.principal.group))
    obtain ⟨p_η, hp_η, hp_η_fst⟩ := New.ModelDescent.factor_linear_base_change
      (CubicalFibreModel.complexBase emb.toRingHom) (intBaseOfRingHom inc_A) hbc_ρ hp_ρ
    obtain ⟨p_η', hp_η', hp_η'_fst⟩ := New.ModelDescent.factor_linear_base_change
      (CubicalFibreModel.complexBase emb.toRingHom) (intBaseOfRingHom inc_B) hbc_ρ' hp_ρ'
    obtain ⟨p_η_gen, hp_η_gen, hp_η_gen_fst⟩ := New.ModelDescent.factor_linear_base_change
      (New.specMap emb.toRingHom) (genericBase F) (specMap_comp_genericBase emb.toRingHom) hp_η
    obtain ⟨p_η'_gen, hp_η'_gen, hp_η'_gen_fst⟩ := New.ModelDescent.factor_linear_base_change
      (New.specMap emb.toRingHom) (genericBase F) (specMap_comp_genericBase emb.toRingHom) hp_η'
    obtain ⟨f_emb, hf_emb_lin, hf_emb_eq⟩ := pullback_single_hom hp_η_gen hp_η'_gen φ_int
    have : IsLinear (R := 𝓞 (P.E s)) f_emb := hf_emb_lin
    -- Compute `(R.reading ρ_F).tangentMap (R.reading ρ'_F) f_emb (Pi.single τ₂ 1) = Pi.single τ₁ (emb cO * ρ' (β τ₁) / ρ (β τ₂))`!
    have haxis : (R.reading ρ_F).tangentMap (R.reading ρ'_F) f_emb (Pi.single τ₂ 1) =
        Pi.single τ₁ (emb (cO : F) * ρ' (β τ₁) / ρ (β τ₂)) := by
      let T_ρ := (R.reading ρ_F).periods
      let T_ρ' := (R.reading ρ'_F).periods
      let Q := (R.reading ρ_F).tangentMap (R.reading ρ'_F) f_emb
      let e_A : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb.toRingHom) ⟶ A_int) :=
        (hp_η.pushAddEquiv rfl).toAddMonoidHom.comp T_ρ.uniformisation.expMap
      have he_A_hol : HolomorphicAt (fun v ↦ (e_A v).left) 0 := by
        have hcomp : (fun v ↦ (e_A v).left) = fun v ↦ atGeneric T_ρ.uniformisation.expMap v ≫ p_η.left :=
          funext fun _ ↦ rfl
        rw [hcomp]
        exact (T_ρ.uniformisation.holomorphicAt 0).comp_hom p_η.left
      have hchain := fderiv_chart_genHomPush_eq_mulVec hpAi hpBi φ_int hzA hzB emb.toRingHom e_A he_A_hol
        (Pi.single τ₂ 1)
      let e_A_R : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase ρ.toRingHom) ⟶ A_R) :=
        (hp_ρ.pushAddEquiv rfl).toAddMonoidHom.comp T_ρ.uniformisation.expMap
      have he_A_R_left (v : P.Φ s → ℂ) : (e_A v).left ≫ pA_int.left = (e_A_R v).left := by
        change ((T_ρ.uniformisation.expMap v).left ≫ p_η.left) ≫ pA_int.left =
          (T_ρ.uniformisation.expMap v).left ≫ p_ρ.left
        have h1 : p_η.left ≫ pA_int.left = p_ρ.left := hp_η_fst
        rw [Category.assoc, h1]
      have he_A_R_hol : HolomorphicAt (fun v ↦ (e_A_R v).left) 0 := by
        have hcomp : (fun v ↦ (e_A_R v).left) = fun v ↦ atGeneric T_ρ.uniformisation.expMap v ≫ p_ρ.left :=
          funext fun _ ↦ rfl
        rw [hcomp]
        exact (T_ρ.uniformisation.holomorphicAt 0).comp_hom p_ρ.left
      have hsrc (q : P.Φ s) :
          fderiv ℂ (fun v ↦ PointFn.ofSection (zA q) (of ℂ) (e_A v).left) 0 (Pi.single τ₂ 1) =
            (ρ (β τ₂))⁻¹ * (Pi.single τ₂ (1 : ℂ) : P.Φ s → ℂ) q := by
        have hfun : (fun v ↦ PointFn.ofSection (zA q) (of ℂ) (e_A v).left) =
            fun v ↦ PointFn.ofSection (z_R q) (of ℂ) (e_A_R v).left := by
          funext v; rw [ofSection_pull (p := pA_int) (z_R q), he_A_R_left v]
        rw [hfun, hder_R ρ.toRingHom e_A_R he_A_R_hol q (Pi.single τ₂ 1)]
        have hchart : chartDeriv (pullChart p_R w) ρ.toRingHom e_A_R (Pi.single τ₂ 1) =
            R.matrix.val.map ρ_F *ᵥ Pi.single τ₂ 1 := by
          funext l
          have hfl : (fun v ↦ PointFn.ofSection (pullChart p_R w l) (of ℂ) (e_A_R v).left) =
              fun v ↦ PointFn.ofSection (w l) (of ℂ)
                ((markedExpMap (M := S.principal.model S.parallelogram) T_ρ.uniformisation v).left) := by
            funext v
            rw [ofSection_pull (p := p_R) (w l)]
            let : ModuleObj ℤ (S.principal.model S.parallelogram).group := New.instModuleObjInt
            have h3 : p_ρ.left ≫ p_R.left =
                ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left :=
              hp_ρ_fst
            change PointFn.ofSection (w l) (of ℂ) (((T_ρ.uniformisation.expMap v).left ≫ p_ρ.left) ≫ p_R.left) = _
            rw [Category.assoc, h3]
            exact congrArg (PointFn.ofSection (w l) (of ℂ))
              (complexPointEquiv_left (M := S.principal.model S.parallelogram)
                (Variety.isGroupBaseChange_counit (O := ℤ) (CubicalFibreModel.complexBase η)) _).symm
          change fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart p_R w l) (of ℂ) (e_A_R v).left) 0
            (Pi.single τ₂ 1) = _
          rw [hfl]
          exact congrFun (T_ρ.deriv (Pi.single τ₂ 1)) l
        rw [hchart, Matrix.mulVec_mulVec]
        have hcancel : B_T⁻¹.val.map ρ.toRingHom * R.matrix.val.map ρ_F =
            Matrix.diagonal (fun l ↦ (ρ (β l))⁻¹) := by
          have hmap_inv : B_T⁻¹.val.map ρ.toRingHom =
              Matrix.diagonal (fun l ↦ (ρ (β l))⁻¹) * R.matrix⁻¹.val.map ρ_F.toRingHom := by
            change (Matrix.diagonal (fun l ↦ (β l)⁻¹) * R.matrix⁻¹.val.map incFT).map ρ.toRingHom = _
            rw [Matrix.map_mul]
            congr 1
            ext a b; by_cases hab : a = b <;> simp [hab]
          rw [hmap_inv, Matrix.mul_assoc]
          have h1 : R.matrix⁻¹.val.map ρ_F.toRingHom * R.matrix.val.map ρ_F = 1 := by
            change R.matrix⁻¹.val.map ρ_F.toRingHom * R.matrix.val.map ρ_F.toRingHom = 1
            rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
              Matrix.map_one _ (map_zero _) (map_one _)]
          rw [h1, Matrix.mul_one]
        rw [hcancel, Matrix.mulVec_diagonal]
        by_cases hq : q = τ₂
        · subst hq; simp
        · simp [hq]
      let e_B_R : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase ρ'.toRingHom) ⟶ A_R) :=
        ((hp_ρ'.pushAddEquiv rfl).toAddMonoidHom.comp T_ρ'.uniformisation.expMap).comp Q.toAddMonoidHom
      have hgen_push_R (v : P.Φ s → ℂ) :
          (genHomPush hpAi hpBi φ_int (specMap_comp_genericBase emb.toRingHom) (e_A v)).left ≫ pB_int.left =
            (e_B_R v).left := by
        have hl : (hpAi.pushAddEquiv (specMap_comp_genericBase emb.toRingHom)).symm (e_A v) =
            pushPoint p_η_gen rfl (T_ρ.uniformisation.expMap v) := by
          apply (hpAi.pushAddEquiv (specMap_comp_genericBase emb.toRingHom)).injective
          rw [AddEquiv.apply_symm_apply]
          ext1
          change (T_ρ.uniformisation.expMap v).left ≫ p_η.left =
            ((T_ρ.uniformisation.expMap v).left ≫ p_η_gen.left) ≫
              ((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left
          rw [Category.assoc]; exact (congrArg ((T_ρ.uniformisation.expMap v).left ≫ ·) hp_η_gen_fst).symm
        change (((hpAi.pushAddEquiv _).symm (e_A v) ≫ φ_int).left ≫
            ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left) ≫ pB_int.left =
          (T_ρ'.uniformisation.expMap (Q v)).left ≫ p_ρ'.left
        rw [hl]
        have h1 : (pushPoint p_η_gen rfl (T_ρ.uniformisation.expMap v) ≫ φ_int).left =
            (T_ρ.uniformisation.expMap v ≫ f_emb).left ≫ p_η'_gen.left := by
          have heq : p_η_gen.left ≫ φ_int.left = f_emb.left ≫ p_η'_gen.left :=
            congrArg CommaMorphism.left hf_emb_eq
          change ((T_ρ.uniformisation.expMap v).left ≫ p_η_gen.left) ≫ φ_int.left =
            ((T_ρ.uniformisation.expMap v).left ≫ f_emb.left) ≫ p_η'_gen.left
          rw [Category.assoc, heq, ← Category.assoc]
        change ((pushPoint p_η_gen rfl (T_ρ.uniformisation.expMap v) ≫ φ_int).left ≫
            ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left) ≫ pB_int.left = _
        rw [h1, Category.assoc, Category.assoc, ← Category.assoc p_η'_gen.left]
        have h2 : p_η'_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left = p_η'.left :=
          hp_η'_gen_fst
        have h3 : p_η'.left ≫ pB_int.left = p_ρ'.left := hp_η'_fst
        rw [h2, h3, ← (R.reading ρ_F).exp_tangentMap (R.reading ρ'_F) f_emb v]
      have he_B_R_hol : HolomorphicAt (fun v ↦ (e_B_R v).left) 0 := by
        have hcomp : (fun v ↦ (e_B_R v).left) =
            fun v ↦ atGeneric T_ρ.uniformisation.expMap v ≫ (f_emb.left ≫ p_ρ'.left) := by
          funext v
          change (T_ρ'.uniformisation.expMap (Q v)).left ≫ p_ρ'.left = _
          rw [(R.reading ρ_F).exp_tangentMap (R.reading ρ'_F) f_emb v]
          change ((T_ρ.uniformisation.expMap v).left ≫ f_emb.left) ≫ p_ρ'.left =
            (ValuativeArc.genericPt ≫ (T_ρ.uniformisation.expMap v).left) ≫ f_emb.left ≫ p_ρ'.left
          have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by simp [ValuativeArc.genericPt]
          rw [hgp, Category.id_comp, Category.assoc]
        rw [hcomp]
        exact (T_ρ.uniformisation.holomorphicAt 0).comp_hom (f_emb.left ≫ p_ρ'.left)
      have hLHS (j : P.Φ s) :
          fderiv ℂ (fun v ↦ PointFn.ofSection (zB j) (of ℂ)
            (genHomPush hpAi hpBi φ_int (specMap_comp_genericBase emb.toRingHom) (e_A v)).left) 0 (Pi.single τ₂ 1) =
          (ρ' (β j))⁻¹ * Q (Pi.single τ₂ 1) j := by
        have hfun : (fun v ↦ PointFn.ofSection (zB j) (of ℂ)
              (genHomPush hpAi hpBi φ_int (specMap_comp_genericBase emb.toRingHom) (e_A v)).left) =
            fun v ↦ PointFn.ofSection (z_R j) (of ℂ) (e_B_R v).left := by
          funext v; rw [ofSection_pull (p := pB_int) (z_R j), hgen_push_R v]
        rw [hfun, hder_R ρ'.toRingHom e_B_R he_B_R_hol j (Pi.single τ₂ 1)]
        have hchart : chartDeriv (pullChart p_R w) ρ'.toRingHom e_B_R (Pi.single τ₂ 1) =
            R.matrix.val.map ρ'_F *ᵥ Q (Pi.single τ₂ 1) := by
          funext l
          have hfl : (fun v ↦ PointFn.ofSection (pullChart p_R w l) (of ℂ) (e_B_R v).left) =
              (fun y ↦ PointFn.ofSection (w l) (of ℂ)
                ((markedExpMap (M := S.principal.model S.parallelogram) T_ρ'.uniformisation y).left)) ∘ Q := by
            funext v
            rw [ofSection_pull (p := p_R) (w l)]
            let : ModuleObj ℤ (S.principal.model S.parallelogram).group := New.instModuleObjInt
            have h3 : p_ρ'.left ≫ p_R.left =
                ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left :=
              hp_ρ'_fst
            change PointFn.ofSection (w l) (of ℂ)
              (((T_ρ'.uniformisation.expMap (Q v)).left ≫ p_ρ'.left) ≫ p_R.left) = _
            rw [Category.assoc, h3]
            exact congrArg (PointFn.ofSection (w l) (of ℂ))
              (complexPointEquiv_left (M := S.principal.model S.parallelogram)
                (Variety.isGroupBaseChange_counit (O := ℤ) (CubicalFibreModel.complexBase η')) _).symm
          have hhol_T' : HolomorphicAt (fun y ↦
              (markedExpMap (M := S.principal.model S.parallelogram) T_ρ'.uniformisation y).left) 0 := by
            have hfun' : (fun y ↦
                (markedExpMap (M := S.principal.model S.parallelogram) T_ρ'.uniformisation y).left) =
                fun y ↦ atGeneric T_ρ'.uniformisation.expMap y ≫
                  ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left := by
              funext y
              let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
              have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
                (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η'))
                (T_ρ'.uniformisation.expMap y)
              have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by simp [ValuativeArc.genericPt]
              refine h2.trans ?_
              change _ = (ValuativeArc.genericPt ≫ (T_ρ'.uniformisation.expMap y).left) ≫ _
              rw [hgp, Category.id_comp]
            rw [hfun']
            exact (T_ρ'.uniformisation.holomorphicAt 0).comp_hom _
          have h0U' : LandsIn (markedExpMap (M := S.principal.model S.parallelogram) T_ρ'.uniformisation 0).left U := by
            rw [map_zero]; exact hw.zero_landsIn (specMap_comp_genericBase η')
          have hdiff_g : DifferentiableAt ℂ (fun y ↦ PointFn.ofSection (w l) (of ℂ)
              ((markedExpMap (M := S.principal.model S.parallelogram) T_ρ'.uniformisation y).left)) (Q 0) := by
            rw [map_zero]
            exact ((hhol_T' (PointFn.isRegularOn_ofSection (w l)) h0U').2).differentiableAt
          have hcomp_fd := (hdiff_g.hasFDerivAt.comp 0 Q.hasFDerivAt).fderiv
          change fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart p_R w l) (of ℂ) (e_B_R v).left) 0
            (Pi.single τ₂ 1) = _
          rw [hfl, hcomp_fd, ContinuousLinearMap.comp_apply, map_zero]
          exact congrFun (T_ρ'.deriv (Q (Pi.single τ₂ 1))) l
        rw [hchart, Matrix.mulVec_mulVec]
        have hcancel : B_T⁻¹.val.map ρ'.toRingHom * R.matrix.val.map ρ'_F =
            Matrix.diagonal (fun l ↦ (ρ' (β l))⁻¹) := by
          have hmap_inv : B_T⁻¹.val.map ρ'.toRingHom =
              Matrix.diagonal (fun l ↦ (ρ' (β l))⁻¹) * R.matrix⁻¹.val.map ρ'_F.toRingHom := by
            change (Matrix.diagonal (fun l ↦ (β l)⁻¹) * R.matrix⁻¹.val.map incFT).map ρ'.toRingHom = _
            rw [Matrix.map_mul]
            congr 1
            ext a b; by_cases hab : a = b <;> simp [hab]
          rw [hmap_inv, Matrix.mul_assoc]
          have h1 : R.matrix⁻¹.val.map ρ'_F.toRingHom * R.matrix.val.map ρ'_F = 1 := by
            change R.matrix⁻¹.val.map ρ'_F.toRingHom * R.matrix.val.map ρ'_F.toRingHom = 1
            rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
              Matrix.map_one _ (map_zero _) (map_one _)]
          rw [h1, Matrix.mul_one]
        rw [hcancel, Matrix.mulVec_diagonal]
      funext j
      have hEq : (ρ' (β j))⁻¹ * Q (Pi.single τ₂ 1) j =
          (ρ (β τ₂))⁻¹ * (Pi.single (M := fun _ : P.Φ s ↦ ℂ) τ₁ (emb (cO : F))) j := by
        rw [← hLHS j, congrFun hchain j]
        simp only [hsrc, Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
        rw [Finset.sum_eq_single τ₂]
        · simp only [Pi.single_eq_same, mul_one]
          change emb (genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F) (Pi.single τ₂ 1) j) *
              (ρ (β τ₂))⁻¹ = _
          rw [hφ_tan, ← hcO, mul_comm]
          by_cases hj : j = τ₁ <;> simp [hj]
        · intro q _ hqt; simp [Pi.single_eq_of_ne hqt]
        · intro h; exact absurd (Finset.mem_univ τ₂) h
      have hβj_ne : ρ' (β j) ≠ 0 := (map_ne_zero ρ').2 (hβ0 j)
      have hmul := congrArg (ρ' (β j) * ·) hEq
      rw [← mul_assoc, mul_inv_cancel₀ hβj_ne, one_mul] at hmul
      rw [hmul]
      by_cases hj : j = τ₁
      · subst hj; simp [div_eq_mul_inv]; ring
      · simp [hj]
    -- Pull `hpair_F` along `emb` to `Y_η`!
    have hpair_emb :
        (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app
          S.principal.group).left).picClass.pairing (A := Y_η') f_emb f_emb =
        (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app
          S.principal.group).left).picClass.pairing (A := Y_η) (r' • 𝟙 Y_η) (𝟙 Y_η) := by
      let v_A : (Over.map (New.specMap emb.toRingHom)).obj Y_η ⟶ A_F := p_η_gen ≫ eA_int.hom
      let v_B : (Over.map (New.specMap emb.toRingHom)).obj Y_η' ⟶ B_F := p_η'_gen ≫ eB_int.hom
      have hv_A_bc : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap emb.toRingHom) v_A := by
        refine ⟨?_, fun {Z} ↦ ?_⟩
        · have hsq : IsPullback eA_int.hom.left ((Over.pullback (genericBase F)).obj A_int).hom A_F.hom (𝟙 _) :=
            .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
          simpa only [v_A, Over.comp_left, Category.comp_id] using hp_η_gen.isPullback.paste_horiz hsq
        · have hpe (x : Z ⟶ Y_η) : (Over.map (New.specMap emb.toRingHom)).map x ≫ v_A =
              hp_η_gen.pointEquiv x ≫ eA_int.hom := by
            change (Over.map (New.specMap emb.toRingHom)).map x ≫ p_η_gen ≫ eA_int.hom =
              ((Over.map (New.specMap emb.toRingHom)).map x ≫ p_η_gen) ≫ eA_int.hom
            rw [Category.assoc]
          exact ⟨fun x y ↦ by simp only [hpe, map_add, add_comp],
            fun c x ↦ by simp only [hpe, map_smul, IsLinear.smul_comp]⟩
      have hv_B_bc : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap emb.toRingHom) v_B := by
        refine ⟨?_, fun {Z} ↦ ?_⟩
        · have hsq : IsPullback eB_int.hom.left ((Over.pullback (genericBase F)).obj B_int).hom B_F.hom (𝟙 _) :=
            .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
          simpa only [v_B, Over.comp_left, Category.comp_id] using hp_η'_gen.isPullback.paste_horiz hsq
        · have hpe (x : Z ⟶ Y_η') : (Over.map (New.specMap emb.toRingHom)).map x ≫ v_B =
              hp_η'_gen.pointEquiv x ≫ eB_int.hom := by
            change (Over.map (New.specMap emb.toRingHom)).map x ≫ p_η'_gen ≫ eB_int.hom =
              ((Over.map (New.specMap emb.toRingHom)).map x ≫ p_η'_gen) ≫ eB_int.hom
            rw [Category.assoc]
          exact ⟨fun x y ↦ by simp only [hpe, map_add, add_comp],
            fun c x ↦ by simp only [hpe, map_smul, IsLinear.smul_comp]⟩
      have hf_v_eq : v_A ≫ φ_F = (Over.map (New.specMap emb.toRingHom)).map f_emb ≫ v_B := by
        dsimp only [v_A, v_B]
        have h1 : p_η_gen ≫ φ_int = (Over.map (New.specMap emb.toRingHom)).map f_emb ≫ p_η'_gen := hf_emb_eq
        calc (p_η_gen ≫ eA_int.hom) ≫ φ_F
            = (p_η_gen ≫ φ_int) ≫ eB_int.hom := by
              dsimp only [φ_int]
              simp only [Category.assoc, eB_int.inv_hom_id, Category.comp_id]
          _ = ((Over.map (New.specMap emb.toRingHom)).map f_emb ≫ p_η'_gen) ≫ eB_int.hom := by rw [h1]
          _ = _ := by rw [Category.assoc]
      have hπA_eq : v_A.left ≫ π_AF =
          ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left := by
        dsimp only [v_A, π_AF, π_AF_R]
        have h1 : eA_int.hom.left ≫ (pullback.fst A₀.hom (New.specMap inc_K₀F) ≫ pA₀_comp.left) =
            ((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left ≫ pA_int.left := by
          have h2 : eA_int.hom.left ≫ qAF.left = qAi.left := congrArg CommaMorphism.left heA_int_eq
          rw [hqAF_fst, hqAi_fst] at h2; exact h2
        have h2 : p_η_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left = p_η.left :=
          hp_η_gen_fst
        have h3 : p_η.left ≫ pA_int.left = p_ρ.left := hp_η_fst
        have h4 : p_ρ.left ≫ p_R.left =
            ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left :=
          hp_ρ_fst
        calc (p_η_gen ≫ eA_int.hom).left ≫
              ((pullback.fst A₀.hom (New.specMap inc_K₀F) ≫ pA₀_comp.left) ≫ p_R.left)
            = p_η_gen.left ≫ (eA_int.hom.left ≫ (pullback.fst A₀.hom (New.specMap inc_K₀F) ≫ pA₀_comp.left)) ≫
                p_R.left := by simp only [Over.comp_left, Category.assoc]
          _ = p_η_gen.left ≫ (((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left ≫ pA_int.left) ≫
                p_R.left := by rw [h1]
          _ = ((p_η_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left) ≫ pA_int.left) ≫
                p_R.left := by simp only [Category.assoc]
          _ = (p_η.left ≫ pA_int.left) ≫ p_R.left := by rw [h2]
          _ = p_ρ.left ≫ p_R.left := by rw [h3]
          _ = _ := h4
      have hπB_eq : v_B.left ≫ π_BF =
          ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left := by
        dsimp only [v_B, π_BF, π_BF_R]
        have h1 : eB_int.hom.left ≫ (pullback.fst B₀.hom (New.specMap inc_K₀F) ≫ pB₀_comp.left) =
            ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left ≫ pB_int.left := by
          have h2 : eB_int.hom.left ≫ qBF.left = qBi.left := congrArg CommaMorphism.left heB_int_eq
          rw [hqBF_fst, hqBi_fst] at h2; exact h2
        have h2 : p_η'_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left = p_η'.left :=
          hp_η'_gen_fst
        have h3 : p_η'.left ≫ pB_int.left = p_ρ'.left := hp_η'_fst
        have h4 : p_ρ'.left ≫ p_R.left =
            ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left :=
          hp_ρ'_fst
        calc (p_η'_gen ≫ eB_int.hom).left ≫
              ((pullback.fst B₀.hom (New.specMap inc_K₀F) ≫ pB₀_comp.left) ≫ p_R.left)
            = p_η'_gen.left ≫ (eB_int.hom.left ≫ (pullback.fst B₀.hom (New.specMap inc_K₀F) ≫ pB₀_comp.left)) ≫
                p_R.left := by simp only [Over.comp_left, Category.assoc]
          _ = p_η'_gen.left ≫ (((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left ≫ pB_int.left) ≫
                p_R.left := by rw [h1]
          _ = ((p_η'_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left) ≫ pB_int.left) ≫
                p_R.left := by simp only [Category.assoc]
          _ = (p_η'.left ≫ pB_int.left) ≫ p_R.left := by rw [h2]
          _ = p_ρ'.left ≫ p_R.left := by rw [h3]
          _ = _ := h4
      have hpull := congrArg (Pic.pull v_A.left) hpair_F
      have hLHS_p : (L_BF.picClass.pairing (A := B_F) (T := A_F) φ_F φ_F).pull v_A.left =
          (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app
            S.principal.group).left).picClass.pairing (A := Y_η') f_emb f_emb := by
        have h2φ : v_A.left ≫ (φ_F + φ_F).left = (f_emb + f_emb).left ≫ v_B.left := by
          have ha : (Over.map (New.specMap emb.toRingHom)).map (f_emb + f_emb) ≫ v_B =
              (Over.map (New.specMap emb.toRingHom)).map f_emb ≫ v_B +
                (Over.map (New.specMap emb.toRingHom)).map f_emb ≫ v_B :=
            map_add hv_B_bc.pointEquiv f_emb f_emb
          have h : v_A ≫ (φ_F + φ_F) = (Over.map (New.specMap emb.toRingHom)).map (f_emb + f_emb) ≫ v_B := by
            rw [comp_add, hf_v_eq, ha]
          exact congrArg CommaMorphism.left h
        have h0 : v_A.left ≫ (0 : A_F ⟶ B_F).left = (0 : Y_η ⟶ Y_η').left ≫ v_B.left := by
          have h : v_A ≫ (0 : A_F ⟶ B_F) = (Over.map (New.specMap emb.toRingHom)).map (0 : Y_η ⟶ Y_η') ≫ v_B := by
            rw [AddMonObj.comp_zero]; exact (map_zero hv_B_bc.pointEquiv).symm
          exact congrArg CommaMorphism.left h
        have hfl : v_A.left ≫ φ_F.left = f_emb.left ≫ v_B.left := congrArg CommaMorphism.left hf_v_eq
        simp only [L_BF, Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_picClass, ← Pic.pull_comp]
        rw [← Category.assoc, h2φ, Category.assoc, hπB_eq,
          ← Category.assoc, hfl, Category.assoc, hπB_eq,
          ← Category.assoc, h0, Category.assoc, hπB_eq]
      have hRHS_p : (L_AF.picClass.pairing (A := A_F) (T := A_F) (r' • 𝟙 A_F) (𝟙 A_F)).pull v_A.left =
          (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app
            S.principal.group).left).picClass.pairing (A := Y_η) (r' • 𝟙 Y_η) (𝟙 Y_η) := by
        have hsm (c : 𝓞 (P.E s)) : v_A.left ≫ (c • 𝟙 A_F).left = (c • 𝟙 Y_η).left ≫ v_A.left := by
          have hs := map_smul hv_A_bc.pointEquiv c (𝟙 Y_η)
          change (Over.map (New.specMap emb.toRingHom)).map (c • 𝟙 Y_η) ≫ v_A =
            c • ((Over.map (New.specMap emb.toRingHom)).map (𝟙 Y_η) ≫ v_A) at hs
          rw [CategoryTheory.Functor.map_id, Category.id_comp] at hs
          have h : v_A ≫ (c • 𝟙 A_F) = (Over.map (New.specMap emb.toRingHom)).map (c • 𝟙 Y_η) ≫ v_A := by
            rw [hs, ModuleObj.comp_smul, Category.comp_id]
          exact congrArg CommaMorphism.left h
        have h0 : v_A.left ≫ (0 : A_F ⟶ A_F).left = (0 : Y_η ⟶ Y_η).left ≫ v_A.left := by
          have h : v_A ≫ (0 : A_F ⟶ A_F) = (Over.map (New.specMap emb.toRingHom)).map (0 : Y_η ⟶ Y_η) ≫ v_A := by
            rw [AddMonObj.comp_zero]; exact (map_zero hv_A_bc.pointEquiv).symm
          exact congrArg CommaMorphism.left h
        have hr1 : r' • 𝟙 A_F + 𝟙 A_F = (r' + 1) • 𝟙 A_F := by rw [add_smul, one_smul]
        have hr1' : r' • 𝟙 Y_η + 𝟙 Y_η = (r' + 1) • 𝟙 Y_η := by rw [add_smul, one_smul]
        simp only [L_AF, Pic.pairing, Pic.atPoint, hr1, hr1', map_add, map_sub, ← Pic.pull_picClass,
          ← Pic.pull_comp]
        rw [← Category.assoc, hsm (r' + 1), Category.assoc, hπA_eq,
          ← Category.assoc, hsm r', Category.assoc, hπA_eq,
          Over.id_left, Over.id_left, Category.id_comp, Category.id_comp, hπA_eq,
          ← Category.assoc, h0, Category.assoc, hπA_eq]
      rw [← hLHS_p, ← hRHS_p, hpull]
    have hraw_ratio := scaledReciprocity_scaleRatio_of_pairing_cmSimilitude S powers hw R ρ_F ρ'_F f_emb
      r' hr'_pos hpair_emb τ₂ τ₁ (emb (cO : F) * ρ' (β τ₁) / ρ (β τ₂)) haxis
    have hβ₂_ne' : ‖ρ (β τ₂)‖ ≠ 0 := _root_.norm_ne_zero_iff.2 ((map_ne_zero ρ).2 (hβ0 τ₂))
    have hmul_β := congrArg (· * ‖ρ (β τ₂)‖ ^ 2) hraw_ratio
    have hL_eq : ‖emb (cO : F) * ρ' (β τ₁) / ρ (β τ₂)‖ ^ 2 * ‖R.scale ρ'_F τ₁‖ ^ 2 * ‖ρ (β τ₂)‖ ^ 2 =
        ‖emb (cO : F)‖ ^ 2 * ‖ρ' (β τ₁) * R.scale ρ'_F τ₁‖ ^ 2 := by
      rw [norm_div, norm_mul, div_pow, mul_pow, norm_mul, mul_pow]
      field_simp [hβ₂_ne']
    have hR_eq : ‖ρ_F (cmEmb0 τ₂ (r' : P.E s))‖ * ‖R.scale ρ_F τ₂‖ ^ 2 * ‖ρ (β τ₂)‖ ^ 2 =
        ‖emb (emb_F τ₂ (r' : P.E s))‖ * ‖ρ (β τ₂) * R.scale ρ_F τ₂‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have hemb_eq : ρ_F (cmEmb0 τ₂ (r' : P.E s)) = emb (emb_F τ₂ (r' : P.E s)) := rfl
      rw [hemb_eq]
      ring
    exact hL_eq.symm.trans (hmul_β.trans hR_eq)
  -- Final step: take `Real.log` and average over `emb : F →ₐ[ℚ] ℂ`!
  obtain ⟨hr'_ne, hr'_norm⟩ :=
    ERH.MarkedCMScaleConstancy.abs_norm_eq_absNorm_sq_of_span_eq_mul_star h𝔨_ne hr'_span
  have hcO_ne : (cO : F) ≠ 0 := by rwa [hcO]
  let gT (τ : P.Φ s) (ρ_T : T →ₐ[ℚ] ℂ) : ℝ :=
    Real.log (‖ρ_T (β τ) * R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)
  have hstep (emb : F →ₐ[ℚ] ℂ) :
      gT τ₁ ((emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKRF)) =
        Real.log ‖emb (emb_F τ₂ (r' : P.E s))‖ - Real.log (‖emb (cO : F)‖ ^ 2) +
          gT τ₂ (emb.comp (IntermediateField.inclusion hKRF)) := by
    let ρ_T : T →ₐ[ℚ] ℂ := emb.comp (IntermediateField.inclusion hKRF)
    let ρ_T' : T →ₐ[ℚ] ℂ := (emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKRF)
    have hr_pos_n : 0 < ‖emb (emb_F τ₂ (r' : P.E s))‖ :=
      norm_pos_iff.2 ((map_ne_zero emb).2 ((map_ne_zero (emb_F τ₂)).2 hr'_ne))
    have hc_pos : 0 < ‖emb (cO : F)‖ ^ 2 := pow_pos (norm_pos_iff.2 ((map_ne_zero emb).2 hcO_ne)) 2
    have ht1_pos : 0 < ‖ρ_T' (β τ₁) * R.scale (ρ_T'.comp (IntermediateField.inclusion hRF)) τ₁‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (mul_ne_zero ((map_ne_zero ρ_T').2 (hβ0 τ₁)) (R.nonzero _ τ₁))) 2
    have ht2_pos : 0 < ‖ρ_T (β τ₂) * R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ₂‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (mul_ne_zero ((map_ne_zero ρ_T).2 (hβ0 τ₂)) (R.nonzero _ τ₂))) 2
    have hlog := congrArg Real.log (hscale_emb emb)
    rw [Real.log_mul hc_pos.ne' ht1_pos.ne', Real.log_mul hr_pos_n.ne' ht2_pos.ne'] at hlog
    dsimp only [gT]
    linarith
  have hcancel := ERH.MarkedCMScaleConstancy.avgOverComplexEmbs_log_norm_emb_eq_log_sq_norm_of_polarized_kernel
    (emb_F τ₂) h𝔨_ne hr'_ne hr'_norm hcO_span
  have havg_eq :
      avgOverComplexEmbs F (fun emb ↦ gT τ₁ ((emb.comp σ_F.toAlgHom).comp
        (IntermediateField.inclusion hKRF))) =
      avgOverComplexEmbs F (fun emb ↦ gT τ₂ (emb.comp (IntermediateField.inclusion hKRF))) := by
    have hfun : (fun emb : F →ₐ[ℚ] ℂ ↦ gT τ₁ ((emb.comp σ_F.toAlgHom).comp
          (IntermediateField.inclusion hKRF))) =
        ((fun emb ↦ Real.log ‖emb (emb_F τ₂ (r' : P.E s))‖) +
          (fun emb ↦ -Real.log (‖emb (cO : F)‖ ^ 2))) +
          (fun emb ↦ gT τ₂ (emb.comp (IntermediateField.inclusion hKRF))) := by
      ext emb; simp only [Pi.add_apply, ← sub_eq_add_neg]; exact hstep emb
    rw [hfun, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_add,
      show avgOverComplexEmbs F (fun emb ↦ -Real.log (‖emb (cO : F)‖ ^ 2)) =
        -avgOverComplexEmbs F (fun emb ↦ Real.log (‖emb (cO : F)‖ ^ 2)) by
        simp [avgOverComplexEmbs, Finset.sum_neg_distrib, neg_div],
      hcancel, add_neg_cancel, zero_add]
  have hright := ERH.ConjugateDatum.avgOverComplexEmbs_comp_algEquiv_eq σ_F
    (fun emb : F →ₐ[ℚ] ℂ ↦ gT τ₁ (emb.comp (IntermediateField.inclusion hKRF)))
  rw [← New.avgOverComplexEmbs_comap hKRF (gT τ₁),
    ← New.avgOverComplexEmbs_comap hKRF (gT τ₂), ← hright]
  exact havg_eq

/-- **Full all-`k` `hμ_const` (`C/END-21`) on dual-chart-free `ScaledReciprocity` (given `h_eig`):**
Immediate `T = R.field, β = 1` specialization of `scaledReciprocity_avg_log_scale_mul_axisGenerator_const`
(no cross-row comparison maps, isogenies, or dual chart assumed; marked-axis primitivity `h_eig`
remains explicit). -/
theorem scaledReciprocity_avg_log_scale_const_unconditional
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (h_eig :
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (τ₁ τ₂ : P.Φ s) :
    letI : NumberField R.field := R.numberField
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₁‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₂‖ ^ 2)) := by
  let : NumberField R.field := R.numberField
  have hB_eq : mulDiagGL (Matrix.GeneralLinearGroup.map
      (IntermediateField.inclusion (le_refl R.field)).toRingHom R.matrix)
      (fun _ : P.Φ s ↦ (1 : R.field)) (fun _ ↦ one_ne_zero) = R.matrix := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (R.matrix.val.map (IntermediateField.inclusion (le_refl R.field)).toRingHom *
      Matrix.diagonal (fun _ : P.Φ s ↦ (1 : R.field))) i j = R.matrix.val i j
    simp [Matrix.diagonal_one]
  have h := scaledReciprocity_avg_log_scale_mul_axisGenerator_const S powers hw R
    (le_refl R.field) (fun _ ↦ (1 : R.field)) (fun _ ↦ one_ne_zero)
    (fun τ y ↦ by rw [hB_eq]; exact h_eig τ y) τ₁ τ₂
  simpa using h

/-- **ZERO-COMPARISON general-`k` flagship `h_conj_yz` constructor on `canonicalScaledReciprocity`:**
Upgrades `conj_yz_of_canonicalScaledReciprocity_rowReps` by **DELETING ALL `[k : ℚ]` cross-row
comparison hypotheses unconditionally for EVERY totally real number field `k`**, leaving ONLY
marked-axis primitivity `h_eig` on `canonicalMarkedAxisLattice`! -/
theorem conj_yz_of_canonicalScaledReciprocity
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (G s).principal.model par) (G s).uniformisation (G s).lattice
        (G s).principal.isSection ((powers s).signedDivisor (G s).lattice par)).sectionFunction
        (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let par := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
        (G s).uniformisation (G s).lattice (powers s)
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨(G s).principal, (G s).action, par, (G s).uniformisation, (G s).lattice,
          (G s).cm_marked, (powers s).signedDivisor (G s).lattice par⟩
      let R := canonicalScaledReciprocity (TM := TM s) S (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) S (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  let par (s : ℕ) := (G s).principal.parallelogramLaw_of_markedThetaPowers P s
    (G s).uniformisation (G s).lattice (powers s)
  let S (s : ℕ) : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨(G s).principal, (G s).action, par s, (G s).uniformisation, (G s).lattice,
      (G s).cm_marked, (powers s).signedDivisor (G s).lattice (par s)⟩
  let R (s : ℕ) := canonicalScaledReciprocity (TM := TM s) (S s) (powers s) (hvac s)
  let F (s : ℕ) : IntermediateField ℚ ℂ := (R s).field
  have hNF (s : ℕ) : NumberField (F s) := (R s).numberField
  let μ_emb (s : ℕ) (η : F s →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖(R s).scale η τ‖ ^ 2)
  refine ⟨F, hNF, μ_emb, fun s hs τ₁ τ₂ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ (R s).raw⟩
  · exact scaledReciprocity_avg_log_scale_const_unconditional (S s) (powers s)
      (canonicalChart_isLieChart (S s) (powers s)) (R s) (h_eig s hs) τ₁ τ₂
  · have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
      (S s) (powers s) (canonicalChart_isLieChart (S s) (powers s)) (R s) (h_eig s hs)
    have hstage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
      (S s) (powers s)
    have hdet := (R s).detHeight (powers s) (canonicalChart_isLieChart (S s) (powers s))
    refine hdet.trans ((add_assoc _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)

/-- **FROZEN M1 `JointStageRealization` `h_conj_yz` CONSTRUCTOR (`EF-PLAN-002 · C-HEIGHT-SCALE`):**
Takes the frozen M1 joint realization `J : ∀ s, ERH.JointStageRealization P s`
(`JointStageRealization.lean`, NEVER re-choosing the stage: `(J s).modelStage =
ERH.canonicalCMStageOver P s (J s).model.K (J s).le_modelK`) plus **ONLY** `M-TANGENT`
marked-axis primitivity `h_eig` on `canonicalMarkedAxisLattice`, and outputs the **EXACT 3-part
`h_conj_yz P` conjunction** of `ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean:311–324`)
for **ARBITRARY TOTALLY REAL NUMBER FIELDS `k`** (ZERO free scale table, ZERO cross-row isogenies,
ZERO `[k : ℚ]` row reps, ZERO `dual`, ZERO `IsLieChart`, ZERO `h_cyc`, ZERO `M_bot`, ZERO `e_F`,
ZERO `RawOneSidedCMThetaConjugation`!)! -/
theorem conj_yz_of_jointStageRealization_primitiveAxes
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model) (J s).modelStage
        (J s).modelStage_powers (J s).hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := (J s).model) (J s).modelStage
            (J s).modelStage_powers (J s).hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₀ : ℕ),
      (∀ s : ℕ, s₀ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) := by
  let R (s : ℕ) := canonicalScaledReciprocity (TM := (J s).model) (J s).modelStage
    (J s).modelStage_powers (J s).hvac_modelStage
  let F (s : ℕ) : IntermediateField ℚ ℂ := (R s).field
  have hNF (s : ℕ) : NumberField (F s) := (R s).numberField
  let μ_emb (s : ℕ) (η : F s →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖(R s).scale η τ‖ ^ 2)
  refine ⟨F, hNF, μ_emb, s₁, fun s hs τ₁ τ₂ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ (R s).raw⟩
  · exact scaledReciprocity_avg_log_scale_const_unconditional (J s).modelStage
      (J s).modelStage_powers (canonicalChart_isLieChart (J s).modelStage (J s).modelStage_powers)
      (R s) (h_eig s hs) τ₁ τ₂
  · have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
      (J s).modelStage (J s).modelStage_powers
      (canonicalChart_isLieChart (J s).modelStage (J s).modelStage_powers) (R s) (h_eig s hs)
    have hstage := (J s).modelStage_faltingsHeight
    have hdet := (R s).detHeight (J s).modelStage_powers
      (canonicalChart_isLieChart (J s).modelStage (J s).modelStage_powers)
    refine hdet.trans ((add_assoc _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)

/-- **Chart-independent M1 `JointStageRealization` `h_conj_yz` constructor (`M-TANGENT` interface
for `carbon-8`):** accepts marked-axis primitivity `h_eig` on **ANY** algebraic Lie chart
`(U, w, m, hw)` of `(J s).modelStage = ERH.canonicalCMStageOver P s (J s).model.K (J s).le_modelK`
and outputs the exact 3-part `h_conj_yz P` conjunction of `ERH.main_of_thetaModel_cubicalSections`! -/
theorem conj_yz_of_jointStageRealization_exists_primitiveChart
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_chart : ∀ s : ℕ, s₁ ≤ s →
      ∃ (U : (J s).modelStage.principal.group.left.Opens)
        (w : P.Φ s → Γ((J s).modelStage.principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (J s).model.K))
        (hw : letI := (J s).modelStage.action
          IsLieChart (J s).modelStage.principal.group (genericBase (J s).model.K) U w m),
        let R := (J s).modelStage.scaledReciprocity (TM := (J s).model)
          (J s).modelStage_powers (J s).hvac_modelStage hw
        letI : NumberField R.field := R.numberField
        ∀ (τ : P.Φ s) (y : R.field),
          Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix
              (lieLattice (J s).modelStage.principal.group w) ↔
            y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₀ : ℕ),
      (∀ s : ℕ, s₀ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) := by
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs F (fun emb ↦ μ emb τ₁) = avgOverComplexEmbs F (fun emb ↦ μ emb τ₂)) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs F (fun emb ↦ μ emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨U, w, m, hw, h_eig⟩ := h_chart s hs
      let R := (J s).modelStage.scaledReciprocity (TM := (J s).model)
        (J s).modelStage_powers (J s).hvac_modelStage hw
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖R.scale η τ‖ ^ 2)
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨?_, ?_, R.raw⟩⟩
      · exact fun τ₁ τ₂ ↦ scaledReciprocity_avg_log_scale_const_unconditional (J s).modelStage
          (J s).modelStage_powers hw R h_eig τ₁ τ₂
      · have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
          (J s).modelStage (J s).modelStage_powers hw R h_eig
        have hstage := (J s).modelStage_faltingsHeight
        have hdet := R.detHeight (J s).modelStage_powers hw
        refine hdet.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)
    · exact ⟨(J s).model.K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ⟨F, hNF, μ, s₁, fun s hs ↦ (hμ s hs).1, fun s hs ↦ (hμ s hs).2.1, fun s hs ↦ (hμ s hs).2.2⟩

/-- **Direct M1 `JointStageRealization` `ERH.HasOneSidedConjugateDatum` discharge (`carbon-5` consumer):**
Combines `conj_yz_of_jointStageRealization_primitiveAxes` with `FirstMapVacuumBound` + `hAvg`,
discharging `∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper` for arbitrary
totally real `k` from ONLY `(J, hAvg, h_eig)`! -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := (J s).model) (J s).modelStage
        (J s).modelStage_powers (J s).hvac_modelStage
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := (J s).model) (J s).modelStage
            (J s).modelStage_powers (J s).hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper := by
  obtain ⟨F, _, μ_emb, s₀, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_jointStageRealization_primitiveAxes P J h_eig
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (J s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **Direct post-M0 `ERH.canonicalCMStageOver` `h_conj_yz` constructor (lightweight helper
avoiding repeated `sup` instance synthesis):**
for any `(TM, hv, hvac)` with `hK : ∀ s, ERH.canonicalCMStageField P s ≤ (TM s).K` (satisfied
automatically by `JointStageRealization.le_modelK` or after extending `TM` to
`canonicalCMStageField P s ⊔ (TM s).K`), supplies the exact 3-part `h_conj_yz P` conjunction from
ONLY `h_eig` on `canonicalMarkedAxisLattice`! -/
theorem conj_yz_of_canonicalCMStage_primitiveAxes
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hK : ∀ s : ℕ, ERH.canonicalCMStageField P s ≤ (TM s).K)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let G := ERH.canonicalCMStageOver P s (TM s).K (hK s)
      let powers := ERH.canonicalCMStageOver_powers P s (TM s).K (hK s)
      let hvac_ext : G.geometricChart.chart.sectionFunction G.principal.section = (TM s).F_vac :=
        (ERH.canonicalCMStageOver_sectionFunction_eq P s (TM s).K (hK s)).symm.trans (hvac s)
      let R := canonicalScaledReciprocity (TM := TM s) G powers hvac_ext
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) G powers hvac_ext ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₀ : ℕ),
      (∀ s : ℕ, s₀ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  let G (s : ℕ) := ERH.canonicalCMStageOver P s (TM s).K (hK s)
  let powers (s : ℕ) := ERH.canonicalCMStageOver_powers P s (TM s).K (hK s)
  let hvac_ext (s : ℕ) : (G s).geometricChart.chart.sectionFunction (G s).principal.section =
      (TM s).F_vac :=
    (ERH.canonicalCMStageOver_sectionFunction_eq P s (TM s).K (hK s)).symm.trans (hvac s)
  let R (s : ℕ) := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac_ext s)
  let F (s : ℕ) : IntermediateField ℚ ℂ := (R s).field
  have hNF (s : ℕ) : NumberField (F s) := (R s).numberField
  let μ_emb (s : ℕ) (η : F s →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖(R s).scale η τ‖ ^ 2)
  refine ⟨F, hNF, μ_emb, s₁, fun s hs τ₁ τ₂ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ (R s).raw⟩
  · exact scaledReciprocity_avg_log_scale_const_unconditional (G s) (powers s)
      (canonicalChart_isLieChart (G s) (powers s)) (R s) (h_eig s hs) τ₁ τ₂
  · have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
      (G s) (powers s) (canonicalChart_isLieChart (G s) (powers s)) (R s) (h_eig s hs)
    have hstage := ERH.canonicalCMStageOver_faltingsHeight P s (TM s).K (hK s)
    have hdet := (R s).detHeight (powers s) (canonicalChart_isLieChart (G s) (powers s))
    refine hdet.trans ((add_assoc _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)

end UnconditionalFullScaledConstancy

/-! ## §7. Unconditional `h_eig`-Free Exact Axis-Norm Constancy Formula, Pointwise `-log Ω_s` Identity, & Zero-`h_const` `CanonicalStageHeightSum` M1 Constructors -/

section UnconditionalAxisNormConstancy

open ERH.ConjugateHostEndpoint ERH.CanonicalHeightSum
open scoped nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **100% `h_eig`-FREE UNCONDITIONAL AXIS-NORM CONSTANCY FORMULA FOR ALL TOTALLY REAL `k`:**
For EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, EVERY
`TM : ERH.ThetaModel P s`, EVERY `S : MarkedPrincipalCMStage P s TM.K` with `powers` and `hvac`,
and **ALL `τ₁, τ₂ : P.Φ s`** (within-row AND cross-row — **ZERO `h_eig`, ZERO `dual`, ZERO `h_cyc`,
ZERO `rows`, ZERO `M_bot`!**):
```
avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₁‖ ^ 2)) +
    (2 / [R.field : ℚ]) * Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₁) : ℝ) =
  avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₂‖ ^ 2)) +
    (2 / [R.field : ℚ]) * Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₂) : ℝ)
``` -/
theorem markedPrincipalCMStage_avg_log_scale_add_axisIdeal_const_unconditional
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    (τ₁ τ₂ : P.Φ s) :
    let R := canonicalScaledReciprocity (TM := TM) S powers hvac
    letI : NumberField R.field := R.numberField
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₁‖ ^ 2)) +
        (2 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₁) : ℝ) =
      avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₂‖ ^ 2)) +
        (2 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₂) : ℝ) := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  let hw := canonicalChart_isLieChart S powers
  let w := canonicalChartCoords S powers
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  -- Principalize the axis fractional ideals over a finite extension `T ≥ R.field`!
  let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  let incKF : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let M : IntegralCMStage P s TM.K := ERH.MarkedScaledGenericTwist.toIntegralCMStage S powers
  obtain ⟨M_F, hbc_raw, -, -⟩ := M.exists_overfield_with_same_section_over R.extendsModel
  let : ModuleObj (𝓞 (P.E s)) M_F.principal.group := M_F.action
  obtain ⟨j_eq, π_raw, hπ_raw⟩ := hbc_raw
  have hbase : specMap (ringOfIntegersIncl j_eq) = intBase TM.K R.field := rfl
  let p_F : (Over.map (intBase TM.K R.field)).obj M_F.principal.group ⟶ S.principal.group :=
    Over.homMk π_raw.left (hbase ▸ Over.w π_raw)
  have hp_F : IsGroupBaseChange (R := 𝓞 (P.E s)) (intBase TM.K R.field) p_F := by
    cases hbase
    have : p_F = π_raw := Over.OverMorphism.ext rfl
    rwa [this]
  have hw_F : IsLieChart M_F.principal.group (genericBase R.field) (p_F.left ⁻¹ᵁ canonicalChartOpen S powers)
      (pullChart p_F w) (fun a ↦ (canonicalChartMatrices S powers a).map (ofHom incKF)) :=
    isLieChart_pullChart hp_F hw
  obtain ⟨V_ax, hV_ax, w_ax, hz_ax, -, hlat_ax, -, -⟩ :=
    ERH.MarkedScaledGenericTwist.exists_linearChart_of_gl hw_F R.matrix
  let z_ax := linearChart hV_ax w_ax (pullChart p_F w)
  have hlat_eq :
      lieLattice M_F.principal.group z_ax =
        ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) := by
    rw [hlat_ax, lieLattice_baseChange hp_F powers.relativeDimension hw]
    rfl
  obtain ⟨T, hNFT, hRF, hT_gen⟩ := ERH.exists_lieLattice_line_generators M_F.relativeDimension hz_ax
  let : Algebra R.field T := (IntermediateField.inclusion hRF).toAlgebra
  obtain ⟨β, hβ0, hβ_span⟩ := hT_gen T le_rfl
  let hKT : TM.K ≤ T := R.extendsModel.trans hRF
  let incFT : R.field →+* T := (IntermediateField.inclusion hRF).toRingHom
  let B_T : GL (P.Φ s) T := mulDiagGL (Matrix.GeneralLinearGroup.map incFT R.matrix) β hβ0
  let A_T : Over (Spec (of (𝓞 T))) := (Over.pullback (intBase R.field T)).obj M_F.principal.group
  let p_T : (Over.map (intBase R.field T)).obj A_T ⟶ M_F.principal.group :=
    (Over.mapPullbackAdj (intBase R.field T)).counit.app M_F.principal.group
  have hp_T : IsGroupBaseChange (intBase R.field T) (R := 𝓞 (P.E s)) p_T :=
    Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := M_F.principal.group) (intBase R.field T)
  have h_ext_ax :
      lieLattice A_T (pullChart p_T z_ax) =
        Submodule.span (𝓞 T) ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
          (ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
            (lieLattice S.principal.group w) : Set _)) := by
    rw [lieLattice_baseChange hp_T M_F.relativeDimension hz_ax, hlat_eq]
  -- Exact unconditional primitivity `h_eig_T` of `markedAxisLattice hKT B_T` over `T`!
  have h_eig_T (τ : P.Φ s) (y : T) :
      Pi.single τ y ∈ markedAxisLattice hKT B_T (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 T) T).range := by
    let : Algebra TM.K T := (IntermediateField.inclusion hKT).toAlgebra
    have hmem_B' :
        Pi.single τ y ∈ markedAxisLattice hKT B_T (lieLattice S.principal.group w) ↔
          Pi.single τ (β τ * y) ∈ lieLattice A_T (pullChart p_T z_ax) := by
      rw [ERH.TateReciprocity.mem_markedAxisLattice_iff, h_ext_ax]
      have hpt : (fun i ↦ β i * (Pi.single τ y : P.Φ s → T) i) = Pi.single τ (β τ * y) := by
        ext i; by_cases h : i = τ
        · subst h; simp
        · simp [h]
      have hmul : B_T.val *ᵥ Pi.single τ y = (R.matrix.val.map incFT) *ᵥ Pi.single τ (β τ * y) := by
        change (R.matrix.val.map incFT * Matrix.diagonal β) *ᵥ Pi.single τ y = _
        rw [← Matrix.mulVec_mulVec, ← hpt]
        congr 1; funext i; rw [Matrix.mulVec_diagonal]
      rw [hmul]
      have h_lin : ∀ c : P.Φ s → R.field,
          (R.matrix.val.map incFT) *ᵥ (algebraMap R.field T ∘ c) =
            algebraMap R.field T ∘ (R.matrix.val *ᵥ c) := fun c ↦ by
        funext i
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, map_sum, map_mul]
        rfl
      have h_inv_lin : ∀ c : P.Φ s → R.field,
          (R.matrix⁻¹.val.map incFT) *ᵥ (algebraMap R.field T ∘ c) =
            algebraMap R.field T ∘ (R.matrix⁻¹.val *ᵥ c) := fun c ↦ by
        funext i
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, map_sum, map_mul]
        rfl
      have h_ext_trans :
          extLattice (K' := T) (coordMap TM.K T (P.Φ s)) (lieLattice S.principal.group w) =
            Submodule.span (𝓞 T) ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
              (extLattice (K' := R.field) (coordMap TM.K R.field (P.Φ s))
                (lieLattice S.principal.group w) : Set _)) := by
        apply le_antisymm
        · refine Submodule.span_le.2 ?_
          rintro _ ⟨v, hv, rfl⟩
          exact Submodule.subset_span ⟨coordMap TM.K R.field (P.Φ s) v,
            Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩
        · refine Submodule.span_le.2 ?_
          rintro _ ⟨c, hc, rfl⟩
          refine Submodule.span_induction (p := fun c _ ↦
            (algebraMap R.field T ∘ c) ∈
              extLattice (K' := T) (coordMap TM.K T (P.Φ s)) (lieLattice S.principal.group w))
            ?_ ?_ ?_ ?_ hc
          · rintro _ ⟨v, hv, rfl⟩; exact Submodule.subset_span ⟨v, hv, rfl⟩
          · have : (algebraMap R.field T ∘ (0 : P.Φ s → R.field)) = 0 := by funext i; simp
            rw [this]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv
            have : (algebraMap R.field T ∘ (u + v)) =
                (algebraMap R.field T ∘ u) + (algebraMap R.field T ∘ v) := by funext i; simp [map_add]
            rw [this]; exact Submodule.add_mem _ hu hv
          · intro r u _ hu
            have : (algebraMap R.field T ∘ (r • u)) =
                (ringOfIntegersIncl hRF r) • (algebraMap R.field T ∘ u) := by
              funext i
              change algebraMap R.field T ((r : R.field) * u i) =
                ((ringOfIntegersIncl hRF r : T) * algebraMap R.field T (u i))
              rw [map_mul]; rfl
            rw [this]; exact Submodule.smul_mem _ _ hu
      rw [h_ext_trans]
      constructor
      · intro hy
        have hy' : Pi.single τ (β τ * y) =
            (R.matrix⁻¹.val.map incFT) *ᵥ ((R.matrix.val.map incFT) *ᵥ Pi.single τ (β τ * y)) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
        rw [hy']
        refine Submodule.span_induction (p := fun z _ ↦
          (R.matrix⁻¹.val.map incFT) *ᵥ z ∈ Submodule.span (𝓞 T)
            ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
              (ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
                (lieLattice S.principal.group w) : Set _))) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨c, hc, rfl⟩
          rw [h_inv_lin c]
          exact Submodule.subset_span ⟨R.matrix⁻¹.val *ᵥ c, ⟨c, hc, rfl⟩, rfl⟩
        · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          have : (R.matrix⁻¹.val.map incFT) *ᵥ (r • u) = r • ((R.matrix⁻¹.val.map incFT) *ᵥ u) := by
            funext i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; exact Submodule.smul_mem _ r hu
      · intro hy
        refine Submodule.span_induction (p := fun z _ ↦
          (R.matrix.val.map incFT) *ᵥ z ∈ Submodule.span (𝓞 T)
            ((fun c : P.Φ s → R.field ↦ algebraMap R.field T ∘ c) ''
              (extLattice (K' := R.field) (coordMap TM.K R.field (P.Φ s))
                (lieLattice S.principal.group w) : Set _))) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨c, hc, rfl⟩
          rw [h_lin c]
          exact Submodule.subset_span ⟨R.matrix.val *ᵥ c,
            (ERH.TateReciprocity.mem_markedAxisLattice_iff R.extendsModel R.matrix _ c).1 hc, rfl⟩
        · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          have : (R.matrix.val.map incFT) *ᵥ (r • u) = r • ((R.matrix.val.map incFT) *ᵥ u) := by
            funext i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this]; exact Submodule.smul_mem _ r hu
    rw [hmem_B', single_mem_lieLattice_baseChange_iff hp_T M_F.relativeDimension hz_ax τ (β τ * y),
      hβ_span τ, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [Algebra.smul_def, mul_comm] at hr
      exact mul_left_cancel₀ (hβ0 τ) hr
    · rintro ⟨r, rfl⟩
      exact ⟨r, by rw [Algebra.smul_def, mul_comm]⟩
  -- Apply our unconditional axis-rescaled constancy theorem over `T`!
  have hconst_T := scaledReciprocity_avg_log_scale_mul_axisGenerator_const S powers hw R
    hRF β hβ0 h_eig_T τ₁ τ₂
  -- Rewrite each side `avg_T log ‖ρ_T (β τ) * R.scale ρ τ‖²` using `log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm`!
  have hsplit (τ : P.Φ s) :
      avgOverComplexEmbs T (fun ρ_T ↦
          Real.log (‖ρ_T (β τ) * R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
        avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) +
          (2 / (Module.finrank ℚ R.field : ℝ)) *
            Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) := by
    have hfun : (fun ρ_T : T →ₐ[ℚ] ℂ ↦
        Real.log (‖ρ_T (β τ) * R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2)) =
        (fun ρ_T ↦ Real.log (‖ρ_T (β τ)‖ ^ 2)) +
          fun ρ_T ↦ Real.log (‖R.scale (ρ_T.comp (IntermediateField.inclusion hRF)) τ‖ ^ 2) := by
      ext ρ_T
      simp only [Pi.add_apply, norm_mul, mul_pow]
      exact Real.log_mul (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 ((map_ne_zero ρ_T).2 (hβ0 τ))))
        (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (R.nonzero _ τ)))
    rw [hfun, New.avgOverComplexEmbs_add, ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq (hβ0 τ),
      New.avgOverComplexEmbs_comap hRF (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)), add_comm]
    congr 1
    have hspan_I : Submodule.span (𝓞 T)
        ((IntermediateField.inclusion hRF) '' (markedAxisFractionalIdeal S powers hvac τ : Set R.field)) =
        Submodule.span (𝓞 T) {β τ} := by
      have hset : (markedAxisFractionalIdeal S powers hvac τ : Set R.field) =
          { c : R.field | Pi.single τ c ∈ lieLattice M_F.principal.group z_ax } := by
        ext c
        rw [hlat_eq]
        rfl
      rw [hset]
      exact hβ_span τ
    have hnorm_eq := log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm hRF
      (markedAxisFractionalIdeal_ne_zero S powers hvac τ) (hβ0 τ) hspan_I
    have hL : (2 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (β τ) : ℝ)| =
        2 * ((1 / (Module.finrank ℚ T : ℝ)) * Real.log |(Algebra.norm ℚ (β τ) : ℝ)|) := by ring
    have hR : (2 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) =
        2 * ((1 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ)) := by ring
    rw [hL, hR, hnorm_eq]
  rw [hsplit τ₁, hsplit τ₂] at hconst_T
  exact hconst_T

/-- **EXACT `↔` CHARACTERIZATION OF `hμ_const` (`C/END-21`) FOR EVERY TOTALLY REAL NUMBER FIELD `k`:**
`avgOverComplexEmbs R.field (log ‖R.scale · τ₁‖²) = avgOverComplexEmbs R.field (log ‖R.scale · τ₂‖²)`
**IF AND ONLY IF** `FractionalIdeal.absNorm (markedAxisFractionalIdeal τ₁) = FractionalIdeal.absNorm (markedAxisFractionalIdeal τ₂)`! -/
theorem markedPrincipalCMStage_avg_log_scale_const_iff_axisIdeal_absNorm_eq
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    (τ₁ τ₂ : P.Φ s) :
    let R := canonicalScaledReciprocity (TM := TM) S powers hvac
    letI : NumberField R.field := R.numberField
    (avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₁‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ₂‖ ^ 2))) ↔
      FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₁) =
        FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₂) := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  have hconst := markedPrincipalCMStage_avg_log_scale_add_axisIdeal_const_unconditional S powers hvac τ₁ τ₂
  have hdeg_pos : (0 : ℝ) < 2 / (Module.finrank ℚ R.field : ℝ) :=
    div_pos two_pos (Nat.cast_pos.2 Module.finrank_pos)
  have hpos₁ : (0 : ℝ) < (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₁) : ℝ) :=
    absNorm_pos_of_ne_zero (markedAxisFractionalIdeal_ne_zero S powers hvac τ₁)
  have hpos₂ : (0 : ℝ) < (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₂) : ℝ) :=
    absNorm_pos_of_ne_zero (markedAxisFractionalIdeal_ne_zero S powers hvac τ₂)
  constructor
  · intro hEq
    have hmul : (2 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₁) : ℝ) =
        (2 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₂) : ℝ) := by
      linarith
    have hlog : Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₁) : ℝ) =
        Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₂) : ℝ) :=
      mul_left_cancel₀ hdeg_pos.ne' hmul
    have hreal : (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₁) : ℝ) =
        (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ₂) : ℝ) := by
      have hexp := congrArg Real.exp hlog
      rwa [Real.exp_log hpos₁, Real.exp_log hpos₂] at hexp
    exact Rat.cast_injective hreal
  · intro hnorm
    dsimp only at hconst
    rw [hnorm] at hconst
    linarith

/-- **`h_eig`-free pointwise `-log Ω_s` defect formula at every `τ : P.Φ s` (assuming `hAvg`):**
Combines `markedPrincipalCMStage_avg_log_scale_add_axisIdeal_const_unconditional` with
`CanonicalStageHeightSum.markedPrincipalCMStage_heightSum_eq_sub_axisNorm` and `YuanZhangMarkedBridge`:
given `(S, powers, hvac)` and `hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height`
(with no `h_eig`, `h_const`, `hμ_det`, or `dual` premise):
```
avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) +
    (2 / [R.field : ℚ]) * Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) =
  -Real.log (P.bigOmega s)
``` -/
theorem markedPrincipalCMStage_avg_log_scale_add_axisIdeal_eq_neg_log_bigOmega
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (τ : P.Φ s) :
    let R := canonicalScaledReciprocity (TM := TM) S powers hvac
    letI : NumberField R.field := R.numberField
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ τ‖ ^ 2)) +
        (2 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac τ) : ℝ) =
      -Real.log (P.bigOmega s) := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  let μ_adj (ρ : R.field →ₐ[ℚ] ℂ) (v : P.Φ s) : ℝ :=
    Real.log (‖R.scale ρ v‖ ^ 2) +
      (2 / (Module.finrank ℚ R.field : ℝ)) *
        Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac v) : ℝ)
  have havg_adj (v : P.Φ s) :
      avgOverComplexEmbs R.field (fun ρ ↦ μ_adj ρ v) =
        avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ v‖ ^ 2)) +
          (2 / (Module.finrank ℚ R.field : ℝ)) *
            Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac v) : ℝ) := by
    have hfun : (fun ρ : R.field →ₐ[ℚ] ℂ ↦ μ_adj ρ v) =
        (fun ρ ↦ Real.log (‖R.scale ρ v‖ ^ 2)) +
          fun _ ↦ (2 / (Module.finrank ℚ R.field : ℝ)) *
            Real.log (FractionalIdeal.absNorm (markedAxisFractionalIdeal S powers hvac v) : ℝ) := rfl
    rw [hfun, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_const]
  have hconst_adj (v₁ v₂ : P.Φ s) :
      avgOverComplexEmbs R.field (fun ρ ↦ μ_adj ρ v₁) =
        avgOverComplexEmbs R.field (fun ρ ↦ μ_adj ρ v₂) := by
    rw [havg_adj v₁, havg_adj v₂]
    exact markedPrincipalCMStage_avg_log_scale_add_axisIdeal_const_unconditional S powers hvac v₁ v₂
  have hsum_adj :
      ∑ v : P.Φ s, avgOverComplexEmbs R.field (fun ρ ↦ μ_adj ρ v) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s := by
    simp_rw [havg_adj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      markedPrincipalCMStage_heightSum_eq_sub_axisNorm S powers hvac]
    ring
  dsimp only
  rw [← havg_adj τ]
  exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
    P s (ERH.bottomCMModelFamily P) hAvg μ_adj hconst_adj hsum_adj τ

/-- **M1 `JointStageRealization` `h_conj_yz` constructor from ONLY `∀ τ, absNorm (axisIdeal τ) = 1`
(STRICTLY WEAKER than `h_eig`, ZERO `h_const`!):** -/
theorem conj_yz_of_jointStageRealization_of_axisIdeal_absNorm_eq_one
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_norm_one : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field := (modelStageReciprocity (JR s)).numberField
      ∀ τ : P.Φ s,
        FractionalIdeal.absNorm (markedAxisFractionalIdeal (JR s).modelStage
          (JR s).modelStage_powers (JR s).hvac_modelStage τ) = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) := by
  refine conj_yz_of_jointStageRealization_modelStage_of_axisProdNorm_and_constancy P JR (s₁ := s₁)
    (fun s hs ↦ ?_) (fun s hs τ₁ τ₂ ↦ ?_)
  · let : NumberField (modelStageReciprocity (JR s)).field := (modelStageReciprocity (JR s)).numberField
    exact Finset.prod_eq_one fun τ _ ↦ by
      have h1 := h_norm_one s hs τ
      change (FractionalIdeal.absNorm (markedAxisFractionalIdeal (JR s).modelStage
        (JR s).modelStage_powers (JR s).hvac_modelStage τ) : ℝ) = 1
      rw [h1, Rat.cast_one]
  · exact (markedPrincipalCMStage_avg_log_scale_const_iff_axisIdeal_absNorm_eq
      (JR s).modelStage (JR s).modelStage_powers (JR s).hvac_modelStage τ₁ τ₂).2
      ((h_norm_one s hs τ₁).trans (h_norm_one s hs τ₂).symm)

/-- **M1 `JointStageRealization` `h_conj_yz` constructor from integral axes (`1 ∈ I τ`) +
`carbon-29`'s single scalar product-norm equation `∏ τ, absNorm (I τ) = 1` (ZERO `h_const`!):** -/
theorem conj_yz_of_jointStageRealization_of_integralAxes_and_prodNorm_eq_one
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field := (modelStageReciprocity (JR s)).numberField
      ∀ τ : P.Φ s,
        (Pi.single τ (1 : (modelStageReciprocity (JR s)).field) :
          P.Φ s → (modelStageReciprocity (JR s)).field) ∈
          canonicalMarkedAxisLattice (TM := (JR s).model) (JR s).modelStage
            (JR s).modelStage_powers (JR s).hvac_modelStage)
    (h_prod_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (modelStageReciprocity (JR s)).field := (modelStageReciprocity (JR s)).numberField
      ∏ τ : P.Φ s,
        (FractionalIdeal.absNorm (markedAxisFractionalIdeal (JR s).modelStage
          (JR s).modelStage_powers (JR s).hvac_modelStage τ) : ℝ) = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) := by
  refine conj_yz_of_jointStageRealization_of_axisIdeal_absNorm_eq_one P JR (s₁ := s₁) fun s hs τ ↦ ?_
  let : NumberField (modelStageReciprocity (JR s)).field := (modelStageReciprocity (JR s)).numberField
  have hle_one (v : P.Φ s) :
      (FractionalIdeal.absNorm (markedAxisFractionalIdeal (JR s).modelStage
        (JR s).modelStage_powers (JR s).hvac_modelStage v) : ℝ) ≤ 1 := by
    have h1le : (1 : FractionalIdeal (𝓞 (modelStageReciprocity (JR s)).field)⁰
        (modelStageReciprocity (JR s)).field) ≤
        markedAxisFractionalIdeal (JR s).modelStage
          (JR s).modelStage_powers (JR s).hvac_modelStage v := by
      intro x hx
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hx
      have hsm := (canonicalMarkedAxisLattice (TM := (JR s).model) (JR s).modelStage
        (JR s).modelStage_powers (JR s).hvac_modelStage).smul_mem r (h_int s hs v)
      have hpt : r • (Pi.single v (1 : (modelStageReciprocity (JR s)).field) :
          P.Φ s → (modelStageReciprocity (JR s)).field) =
          Pi.single v (algebraMap (𝓞 (modelStageReciprocity (JR s)).field)
            (modelStageReciprocity (JR s)).field r) := by
        ext j; by_cases hj : j = v <;> simp [hj, Algebra.smul_def]
      change Pi.single v (algebraMap (𝓞 (modelStageReciprocity (JR s)).field)
          (modelStageReciprocity (JR s)).field r) ∈
        canonicalMarkedAxisLattice (TM := (JR s).model) (JR s).modelStage
          (JR s).modelStage_powers (JR s).hvac_modelStage
      rw [← hpt]
      exact hsm
    exact absNorm_le_one_of_one_le h1le
  have hpos (v : P.Φ s) :
      (0 : ℝ) < (FractionalIdeal.absNorm (markedAxisFractionalIdeal (JR s).modelStage
        (JR s).modelStage_powers (JR s).hvac_modelStage v) : ℝ) :=
    absNorm_pos_of_ne_zero (markedAxisFractionalIdeal_ne_zero _ _ _ v)
  let fNorm (v : P.Φ s) : ℝ :=
    (FractionalIdeal.absNorm (markedAxisFractionalIdeal (JR s).modelStage
      (JR s).modelStage_powers (JR s).hvac_modelStage v) : ℝ)
  have hprod_erase : (∏ v ∈ Finset.univ.erase τ, fNorm v) ≤ 1 := by
    have hgen : ∀ S : Finset (P.Φ s), (∏ v ∈ S, fNorm v) ≤ 1 := fun S ↦ by
      induction S using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        calc fNorm a * ∏ v ∈ t, fNorm v
            ≤ 1 * 1 := mul_le_mul (hle_one a) ih (Finset.prod_nonneg fun v _ ↦ (hpos v).le) zero_le_one
          _ = 1 := mul_one 1
    exact hgen (Finset.univ.erase τ)
  have hmul_eq : fNorm τ * (∏ v ∈ Finset.univ.erase τ, fNorm v) = 1 := by
    rw [Finset.mul_prod_erase Finset.univ fNorm (Finset.mem_univ τ)]
    exact h_prod_norm s hs
  have hge_one : (1 : ℝ) ≤ fNorm τ := by
    nlinarith [hpos τ]
  exact Rat.cast_injective (le_antisymm (hle_one τ) hge_one)

/-- **ZERO-`h_const`, ZERO-DETERMINANT-BOUND 1D `p`-ADIC COLUMN-PRIMITIVITY M1 `h_conj_yz` SUPPLIER
(`C-HEIGHT-SCALE` + `C-HEIGHT-SUM` → `carbon-5` `C-CONJ-ASSEMBLE`):**
Eliminates `h_const` completely from `CanonicalStageHeightSum.conj_yz_of_jointStageRealization_of_padicPrimitiveColumns_and_constancy`,
producing the **EXACT 3-part `h_conj_yz P` conjunction** of `ERH.main_of_thetaModel_cubicalSections`
(`EndpointInputs.lean` Wave 32) for **ARBITRARY TOTALLY REAL `k`** from **ONLY** 1-dimensional
`p`-adic column primitivity of `(JR s).model.X`! -/
theorem conj_yz_of_jointStageRealization_of_padicPrimitiveColumns
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦
    (h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns (JR s) (h_int_p s hs) (h_prim_p s hs)).2.1

/-- **End-to-end M1 `ERH.HasOneSidedConjugateDatum` discharge for arbitrary totally real `k` from
ONLY `hAvg` + 1D `p`-adic column primitivity of `(JR s).model.X` (ZERO `h_const`, ZERO `hμ_det`,
ZERO `RawOneSided`, ZERO determinant bound!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_padicPrimitiveColumns
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper := by
  obtain ⟨F, _, μ_emb, s₀, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_jointStageRealization_of_padicPrimitiveColumns P JR h_int_p h_prim_p
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (JR s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

end UnconditionalAxisNormConstancy

/-! ### Section 8: `xColumnContentIdeal`-Explicit Unconditional Pointwise Scale Formula, 7-Way `TFAE`, and Zero-`h_const` Hybrid / `HasIntegralMarkedTangents` M1 Constructors

Eliminates `R.field` completely from the Section 7 axis-norm constancy and pointwise `-log Ω_s`
identities on frozen M1 `ERH.JointStageRealization`, expressing EVERY column mean directly in terms
of `carbon-29`'s `JR.model.K`-ideal `xColumnContentIdeal JR τ`:

1. **`modelStage_log_axisIdeal_eq_neg_log_xColumnContentIdeal`**: unconditionally on EVERY
   `JR : ERH.JointStageRealization P s` and EVERY `τ : P.Φ s`,
   `(2 / [R.field : ℚ]) * log (absNorm (modelStageAxisIdeal JR τ)) = -(2 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ))`.
2. **`jointStageRealization_avg_log_scale_sub_xColumnContentNorm_const`** &
   **`jointStageRealization_avg_log_scale_const_iff_xColumnContentNorm_eq`**: `h_eig`-free, `R.field`-free
   exact `↔` characterization of `hμ_const` directly in terms of `xColumnContentIdeal JR τ`.
3. **`jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_add_xColumnContentNorm`** &
   **`jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_iff_xColumnContentNorm_eq_one`**:
   unconditional pointwise formula
   `avg_ρ log ‖R.scale ρ τ‖² = -log (P.bigOmega s) + (2 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ))`
   (assuming ONLY `hAvg`, ZERO `h_eig`, ZERO `h_const`, ZERO `HasIntegralMarkedTangents`), characterizing
   the exact column-mean normalization consumed by `JointStageRealization.eventually_hasOneSidedConjugateDatum`.
4. **`jointStageRealization_scaleMeans_tfae_of_hasIntegralMarkedTangents`**: complete **7-way `TFAE`**
   under `D2` (`HasIntegralMarkedTangents`) + `hAvg` uniting pointwise `-log Ω_s` column means with all
   6 conditions of `CanonicalStageHeightSum.modelStage_detHeight_tfae_of_hasIntegralMarkedTangents`.
5. **Zero-`h_const` M1 `h_conj_yz` constructors** upgrading `carbon-29`'s hybrid-padic and
   `HasIntegralMarkedTangents` + `det(linearPartX)` / `xColumnContentIdeal` suppliers with ZERO
   constancy premise and ZERO vacuous unit-determinant hypothesis at ramified primes. -/

section XColumnContentConstancy

open ERH.CanonicalHeightSum ERH.ConjugateHostEndpoint
open scoped nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma coeToSubmodule_finset_sup_spanSingleton_row {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (f : ι → K) :
    (Finset.univ.sup fun i : ι ↦ FractionalIdeal.spanSingleton (𝓞 K)⁰ (f i)).coeToSubmodule =
      Submodule.span (𝓞 K) (Set.range f) := by
  have hgen : ∀ S : Finset ι,
      (S.sup fun i : ι ↦ FractionalIdeal.spanSingleton (𝓞 K)⁰ (f i)).coeToSubmodule =
        Submodule.span (𝓞 K) (f '' (S : Set ι)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sup_insert, FractionalIdeal.coeToSubmodule_sup, ih, Finset.coe_insert,
        Set.image_insert_eq, Submodule.span_insert]
      rfl
  simpa using hgen Finset.univ

/-- **Unconditional termwise norm identity between `modelStageAxisIdeal JR τ` (over `R.field`) and
`xColumnContentIdeal JR τ` (over `JR.model.K`) on EVERY `JR : ERH.JointStageRealization P s`:**
`(2 / [R.field : ℚ]) * log (absNorm (modelStageAxisIdeal JR τ)) = -(2 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ))`
(ZERO integrality, primitivity, or constancy hypotheses!). -/
theorem modelStage_log_axisIdeal_eq_neg_log_xColumnContentIdeal
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) (τ : P.Φ s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (2 / (Module.finrank ℚ (modelStageReciprocity JR).field : ℝ)) *
        Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) =
      -(2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
  let R := modelStageReciprocity JR
  let : NumberField R.field := R.numberField
  obtain ⟨hdet_ne, hmem_iff⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦
          FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ)) (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  let inc := IntermediateField.inclusion R.extendsModel
  let cR : FractionalIdeal (𝓞 R.field)⁰ R.field :=
    Finset.univ.sup fun i : P.Φ s ↦ FractionalIdeal.spanSingleton (𝓞 R.field)⁰ (inc (xLinearMatrix JR i τ))
  have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
      Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
    coeToSubmodule_finset_sup_spanSingleton_row (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
  have hsup_R : cR.coeToSubmodule =
      Submodule.span (𝓞 R.field) (Set.range fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ)) :=
    coeToSubmodule_finset_sup_spanSingleton_row (fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ))
  have hcR_span : cR.coeToSubmodule =
      Submodule.span (𝓞 R.field) (inc '' (xColumnContentIdeal JR τ : Set JR.model.K)) := by
    rw [hsup_R]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨xLinearMatrix JR i τ, ?_, rfl⟩
      change xLinearMatrix JR i τ ∈ (xColumnContentIdeal JR τ).coeToSubmodule
      rw [hsup_K]
      exact Submodule.subset_span ⟨i, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
        hsup_K ▸ hx
      refine Submodule.span_induction (p := fun x _ ↦
          inc x ∈ Submodule.span (𝓞 R.field) (Set.range fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ)))
        ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu
        have hsm : inc (r • u) = (ringOfIntegersIncl R.extendsModel r) • inc u := by
          change inc (algebraMap (𝓞 JR.model.K) JR.model.K r * u) =
            algebraMap (𝓞 R.field) R.field (ringOfIntegersIncl R.extendsModel r) * inc u
          rw [map_mul]; rfl
        rw [hsm]; exact Submodule.smul_mem _ _ hu
  obtain ⟨hcR_ne, hnorm_cR⟩ :=
    log_fractionalIdeal_absNorm_baseChange R.extendsModel hcol_ne hcR_span
  have haxis_inv : modelStageAxisIdeal JR τ = cR⁻¹ := by
    have hmem_axis (y : R.field) : y ∈ modelStageAxisIdeal JR τ ↔
        ∀ i : P.Φ s, inc (xLinearMatrix JR i τ) * y ∈ (algebraMap (𝓞 R.field) R.field).range := by
      change Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
        JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔ _
      rw [hmem_iff (Pi.single τ y)]
      refine forall_congr' fun i ↦ ?_
      have hmv : ((xLinearMatrix JR).map inc.toRingHom *ᵥ Pi.single τ y) i =
          inc (xLinearMatrix JR i τ) * y := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmv]
    ext y
    rw [hmem_axis y]
    have hmem_inv : y ∈ cR⁻¹ ↔ ∀ a ∈ cR, a * y ∈ (1 : FractionalIdeal (𝓞 R.field)⁰ R.field) := by
      constructor
      · intro hy a ha
        have hm := FractionalIdeal.mul_mem_mul ha hy
        rwa [mul_inv_cancel₀ hcR_ne] at hm
      · intro h
        have hle : cR * FractionalIdeal.spanSingleton (𝓞 R.field)⁰ y ≤ 1 := by
          rw [FractionalIdeal.mul_le]
          intro a ha b hb
          rw [FractionalIdeal.mem_spanSingleton] at hb
          obtain ⟨r, rfl⟩ := hb
          have h1 : a * y ∈ (1 : FractionalIdeal (𝓞 R.field)⁰ R.field) := h a ha
          have h2 := (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).coeToSubmodule.smul_mem r h1
          have h3 : a * (r • y) = r • (a * y) := by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          exact h3.symm ▸ h2
        have hmul : cR⁻¹ * (cR * FractionalIdeal.spanSingleton (𝓞 R.field)⁰ y) ≤ cR⁻¹ * 1 :=
          mul_le_mul_right hle cR⁻¹
        rw [← mul_assoc, inv_mul_cancel₀ hcR_ne, one_mul, mul_one] at hmul
        exact hmul (FractionalIdeal.mem_spanSingleton_self (𝓞 R.field)⁰ y)
    rw [hmem_inv]
    constructor
    · intro hall a ha
      have ha' : a ∈ Submodule.span (𝓞 R.field) (Set.range fun i : P.Φ s ↦ inc (xLinearMatrix JR i τ)) :=
        hsup_R ▸ ha
      refine Submodule.span_induction (p := fun a _ ↦
          a * y ∈ (1 : FractionalIdeal (𝓞 R.field)⁰ R.field)) ?_ ?_ ?_ ?_ ha'
      · rintro _ ⟨i, rfl⟩
        exact (FractionalIdeal.mem_one_iff (𝓞 R.field)⁰).2 (hall i)
      · rw [zero_mul]; exact (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).zero_mem
      · intro u v _ _ hu hv
        rw [add_mul]; exact (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).coeToSubmodule.add_mem hu hv
      · intro r u _ hu
        have hsm : (r • u) * y = r • (u * y) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [hsm]; exact (1 : FractionalIdeal (𝓞 R.field)⁰ R.field).coeToSubmodule.smul_mem r hu
    · intro h i
      have hi : inc (xLinearMatrix JR i τ) ∈ cR :=
        (Finset.le_sup (f := fun j : P.Φ s ↦
          FractionalIdeal.spanSingleton (𝓞 R.field)⁰ (inc (xLinearMatrix JR j τ)))
          (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 R.field)⁰ _)
      exact (FractionalIdeal.mem_one_iff (𝓞 R.field)⁰).1 (h _ hi)
  have h1 :
      (1 / (Module.finrank ℚ R.field : ℝ)) *
          Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) =
        -(1 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
    rw [haxis_inv, map_inv₀, Rat.cast_inv, Real.log_inv]
    linarith [hnorm_cR]
  have hL : (2 / (Module.finrank ℚ R.field : ℝ)) *
      Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ) =
      2 * ((1 / (Module.finrank ℚ R.field : ℝ)) *
        Real.log (FractionalIdeal.absNorm (modelStageAxisIdeal JR τ) : ℝ)) := by ring
  have hR : -(2 / (Module.finrank ℚ JR.model.K : ℝ)) *
      Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
      2 * (-(1 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) := by ring
  rw [hL, hR, h1]

/-- **UNCONDITIONAL `h_eig`-FREE, `R.field`-FREE `xColumnContentIdeal`-CORRECTED SCALE CONSTANCY
ON FROZEN M1 `ERH.JointStageRealization`:**
for EVERY totally real number field `k`, EVERY `JR : ERH.JointStageRealization P s`, and ALL
`τ₁, τ₂ : P.Φ s` (ZERO `h_eig`, ZERO `h_const`, ZERO `HasIntegralMarkedTangents`!):
```
avg_ρ log ‖R.scale ρ τ₁‖² - (2 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ₁))
  = avg_ρ log ‖R.scale ρ τ₂‖² - (2 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ₂)).
```
-/
theorem jointStageRealization_avg_log_scale_sub_xColumnContentNorm_const
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) (τ₁ τ₂ : P.Φ s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ₁) -
        (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₁) : ℝ) =
      avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ₂) -
        (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₂) : ℝ) := by
  have hconst := markedPrincipalCMStage_avg_log_scale_add_axisIdeal_const_unconditional
    JR.modelStage JR.modelStage_powers JR.hvac_modelStage τ₁ τ₂
  have h1 := modelStage_log_axisIdeal_eq_neg_log_xColumnContentIdeal JR τ₁
  have h2 := modelStage_log_axisIdeal_eq_neg_log_xColumnContentIdeal JR τ₂
  dsimp only [modelStageReciprocity, modelStageLogScale, modelStageAxisIdeal] at h1 h2 ⊢
  linarith

/-- **EXACT `R.field`-FREE `↔` CHARACTERIZATION OF `hμ_const` DIRECTLY IN TERMS OF `JR.model.X`:**
unconditionally on EVERY `JR : ERH.JointStageRealization P s`, two CM types `τ₁, τ₂` have equal
averaged log-scales **if and only if** the corresponding columns of `xLinearMatrix JR` have equal
column-content ideal norms! -/
theorem jointStageRealization_avg_log_scale_const_iff_xColumnContentNorm_eq
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) (τ₁ τ₂ : P.Φ s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ₁) =
      avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ₂)) ↔
      FractionalIdeal.absNorm (xColumnContentIdeal JR τ₁) =
        FractionalIdeal.absNorm (xColumnContentIdeal JR τ₂) := by
  have hconst := jointStageRealization_avg_log_scale_sub_xColumnContentNorm_const JR τ₁ τ₂
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne (τ : P.Φ s) : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦
          FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ)) (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hpos1 : (0 : ℝ) < (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₁) : ℝ) :=
    absNorm_pos_of_ne_zero (hcol_ne τ₁)
  have hpos2 : (0 : ℝ) < (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₂) : ℝ) :=
    absNorm_pos_of_ne_zero (hcol_ne τ₂)
  have hdeg_pos : (0 : ℝ) < 2 / (Module.finrank ℚ JR.model.K : ℝ) :=
    div_pos two_pos (Nat.cast_pos.2 Module.finrank_pos)
  constructor
  · intro heq
    have hmul :
        (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₁) : ℝ) =
          (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₂) : ℝ) := by
      linarith
    have hlog := mul_left_cancel₀ hdeg_pos.ne' hmul
    have hreal : (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₁) : ℝ) =
        (FractionalIdeal.absNorm (xColumnContentIdeal JR τ₂) : ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.2 hpos1) (Set.mem_Ioi.2 hpos2) hlog
    exact Rat.cast_injective hreal
  · intro hnorm
    rw [hnorm] at hconst
    linarith

/-- **UNCONDITIONAL POINTWISE COLUMN-MEAN FORMULA ON FROZEN M1 `ERH.JointStageRealization`
(ASSUMING ONLY `hAvg`, ZERO `h_eig`, ZERO `h_const`, ZERO `HasIntegralMarkedTangents`!):**
for EVERY totally real number field `k`, EVERY `JR : ERH.JointStageRealization P s`, and EVERY
`τ : P.Φ s`,
```
avg_ρ log ‖R.scale ρ τ‖² = -log (P.bigOmega s) + (2 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ)).
```
Under `HasIntegralMarkedTangents` (`xColumnContentIdeal JR τ ≤ 1`, `absNorm ≥ 1`), every column mean
is automatically `≥ -log (P.bigOmega s)`, with equality at `τ` iff `xColumnContentIdeal JR τ = 1`. -/
theorem jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_add_xColumnContentNorm
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (τ : P.Φ s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ) =
      -Real.log (P.bigOmega s) +
        (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) := by
  have hpt := markedPrincipalCMStage_avg_log_scale_add_axisIdeal_eq_neg_log_bigOmega
    JR.modelStage JR.modelStage_powers JR.hvac_modelStage hAvg τ
  have h1 := modelStage_log_axisIdeal_eq_neg_log_xColumnContentIdeal JR τ
  dsimp only [modelStageReciprocity, modelStageLogScale, modelStageAxisIdeal] at h1 ⊢
  linarith

/-- **EXACT `↔` CHARACTERIZATION OF POINTWISE `-log Ω_s` COLUMN MEANS (`JointStageCMReciprocity`):**
assuming ONLY `hAvg`, the column mean at `τ` equals `-Real.log (P.bigOmega s)` **if and only if**
`FractionalIdeal.absNorm (xColumnContentIdeal JR τ) = 1`. -/
theorem jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_iff_xColumnContentNorm_eq_one
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (τ : P.Φ s) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    (avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ) =
      -Real.log (P.bigOmega s)) ↔
      FractionalIdeal.absNorm (xColumnContentIdeal JR τ) = 1 := by
  have hpt := jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_add_xColumnContentNorm JR hAvg τ
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hcol_ne : xColumnContentIdeal JR τ ≠ 0 := by
    intro h0
    have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
        h0 ▸ Finset.le_sup (f := fun j ↦
          FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ)) (Finset.mem_univ i)
      exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
        (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
    exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
  have hpos : (0 : ℝ) < (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) :=
    absNorm_pos_of_ne_zero hcol_ne
  have hdeg_pos : (0 : ℝ) < 2 / (Module.finrank ℚ JR.model.K : ℝ) :=
    div_pos two_pos (Nat.cast_pos.2 Module.finrank_pos)
  constructor
  · intro heq
    have hzero : (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 0 := by
      linarith
    have hlog0 : Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 0 :=
      (mul_eq_zero.1 hzero).resolve_left hdeg_pos.ne'
    have hreal : (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1 :=
      ((Real.log_eq_zero.1 hlog0).resolve_left hpos.ne').resolve_right (by linarith)
    exact Rat.cast_injective (by simpa using hreal)
  · intro h1
    rw [hpt, h1, Rat.cast_one, Real.log_one, mul_zero, add_zero]

/-- **COMPLETE 7-WAY `TFAE` ON FROZEN M1 `ERH.JointStageRealization` UNDER `D2`
(`HasIntegralMarkedTangents`) + `hAvg` (`C-HEIGHT-SCALE` + `C-HEIGHT-SUM` + `C-HEIGHT-BRIDGE` +
`JointStageCMReciprocity` + `M-TANGENT`):**
under `HasIntegralMarkedTangents` + `hAvg`, the exact pointwise column-mean normalization
`∀ τ, avg_ρ log ‖R.scale ρ τ‖² = -log (P.bigOmega s)` required by
`JointStageRealization.eventually_hasOneSidedConjugateDatum` is strictly equivalent to ALL SIX
conditions of `CanonicalStageHeightSum.modelStage_detHeight_tfae_of_hasIntegralMarkedTangents`! -/
theorem jointStageRealization_scaleMeans_tfae_of_hasIntegralMarkedTangents
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (h_int : JR.modelStage.HasIntegralMarkedTangents (T := JR.model)) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    List.TFAE
      [ (∀ τ : P.Φ s,
          avgOverComplexEmbs (modelStageReciprocity JR).field
            (fun emb ↦ modelStageLogScale JR emb τ) = -Real.log (P.bigOmega s)),
        (∑ τ : P.Φ s,
            avgOverComplexEmbs (modelStageReciprocity JR).field
              (fun emb ↦ modelStageLogScale JR emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s),
        ((2 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log |(Algebra.norm ℚ JR.linearPartX.val.det : ℝ)| =
          ERH.MarkedCotangent.stageDiscrCorrection P s),
        (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1),
        (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1),
        (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range),
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
          ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ] := by
  have h6 := modelStage_detHeight_tfae_of_hasIntegralMarkedTangents JR h_int
  have h04 : (∀ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) = -Real.log (P.bigOmega s)) →
      (∏ τ : P.Φ s, (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) = 1) := fun hmeans ↦
    Finset.prod_eq_one fun τ _ ↦ by
      have h1 := (jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_iff_xColumnContentNorm_eq_one
        JR hAvg τ).1 (hmeans τ)
      rw [h1, Rat.cast_one]
  have h50 : (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) →
      (∀ τ : P.Φ s,
        avgOverComplexEmbs (modelStageReciprocity JR).field
          (fun emb ↦ modelStageLogScale JR emb τ) = -Real.log (P.bigOmega s)) := fun hcol τ ↦
    (jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_iff_xColumnContentNorm_eq_one
      JR hAvg τ).2 (by rw [hcol τ, FractionalIdeal.absNorm_one])
  tfae_have 1 → 4 := h04
  tfae_have 4 ↔ 2 := h6.out 3 1
  tfae_have 2 ↔ 3 := h6.out 1 2
  tfae_have 3 ↔ 5 := h6.out 2 4
  tfae_have 5 → 1 := h50
  tfae_have 5 ↔ 6 := h6.out 4 5
  tfae_have 6 ↔ 7 := h6.out 5 6
  tfae_finish

/-- **ZERO-`h_const`, ZERO-`R.field` M1 `h_conj_yz` constructor from `∀ τ, absNorm (xColumnContentIdeal τ) = 1`
(strictly weaker than `HasPrimitiveJointAxesAt`, ZERO `HasIntegralMarkedTangents` required!):** -/
theorem conj_yz_of_jointStageRealization_of_xColumnContentNorm_eq_one
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_norm_one : ∀ s : ℕ, s₁ ≤ s →
      ∀ τ : P.Φ s, FractionalIdeal.absNorm (xColumnContentIdeal (JR s) τ) = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  ⟨fun s ↦ (modelStageReciprocity (JR s)).field,
   fun s ↦ (modelStageReciprocity (JR s)).numberField,
   fun s ↦ modelStageLogScale (JR s),
   s₁,
   fun s hs τ₁ τ₂ ↦
     (jointStageRealization_avg_log_scale_const_iff_xColumnContentNorm_eq (JR s) τ₁ τ₂).2
       ((h_norm_one s hs τ₁).trans (h_norm_one s hs τ₂).symm),
   fun s hs ↦ (modelStage_detHeight_iff_xColumnContentNorm (JR s)).2
     (Finset.prod_eq_one fun τ _ ↦ by rw [h_norm_one s hs τ, Rat.cast_one]),
   fun s _ ↦ (modelStageReciprocity (JR s)).raw⟩

/-- **ZERO-`h_const` HYBRID PRIME-BY-PRIME M1 `h_conj_yz` SUPPLIER (upgrades
`CanonicalStageHeightSum.conj_yz_of_jointStageRealization_of_hybrid_padic_and_constancy` by
eliminating `h_const` completely!):**
accepts unit Jacobian at good primes (`p ∤ discr (P.E s)`) OR 1D column primitivity at ramified
primes (`p ∣ discr (P.E s)`), with ZERO constancy hypothesis and ZERO vacuous global unit-det! -/
theorem conj_yz_of_jointStageRealization_of_hybrid_padic
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_hybrid : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ‖ιₚ (((xLinearMatrix (JR s)).det : (JR s).model.K) : ℂ)‖ = 1 ∨
          ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦
    (h_eig_and_detHeight_of_xLinearMatrix_hybrid_padic (JR s) (h_int_p s hs) (h_hybrid s hs)).2.1

/-- **End-to-end M1 `ERH.HasOneSidedConjugateDatum` discharge from `hAvg` + hybrid prime-by-prime
integrality & unit-det-at-good / 1D-column-primitivity-at-ramified (ZERO `h_const`!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_hybrid_padic
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_hybrid : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ‖ιₚ (((xLinearMatrix (JR s)).det : (JR s).model.K) : ℂ)‖ = 1 ∨
          ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper := by
  obtain ⟨F, _, μ_emb, s₀, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_jointStageRealization_of_hybrid_padic P JR h_int_p h_hybrid
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (JR s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **ZERO-`h_const` `D2` (`HasIntegralMarkedTangents`) + SINGLE SCALAR `det(linearPartX)` M1
`h_conj_yz` SUPPLIER (`C-HEIGHT-SCALE` + `C-HEIGHT-SUM` + `C-HEIGHT-BRIDGE`):**
from ONLY `D2` (`HasIntegralMarkedTangents`) and `carbon-4`'s single scalar discriminant-norm
equation `(2 / [K : ℚ]) * log |Nm (det JR.linearPartX)| = stageDiscrCorrection P s`, derives ALL
THREE clauses of `h_conj_yz` (with ZERO `h_const`, ZERO `h_eig`, ZERO prime-by-prime check!). -/
theorem conj_yz_of_jointStageRealization_of_hasIntegralMarkedTangents_and_detHeight_log
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int : ∀ s : ℕ, s₁ ≤ s → (JR s).modelStage.HasIntegralMarkedTangents (T := (JR s).model))
    (h_det : ∀ s : ℕ, s₁ ≤ s →
      (2 / (Module.finrank ℚ (JR s).model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ (JR s).linearPartX.val.det : ℝ)| =
        ERH.MarkedCotangent.stageDiscrCorrection P s) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦
    ((modelStage_detHeight_tfae_of_hasIntegralMarkedTangents (JR s) (h_int s hs)).out 2 5).1 (h_det s hs)

end XColumnContentConstancy

/-! ### Section 9: Automatic `D2` from `h_eig`, Eigen-Lie-Chart Zero-`h_const` Suppliers, & Unconditional Normalized M1 `h_conj_yz`

Unites `carbon-21` (`C-HEIGHT-SCALE`), `carbon-1` (`ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization`),
and `carbon-29` (`CanonicalStageHeightSum.all_properties_of_eigenChart_and_scale_eq`):

1. **`hasIntegralMarkedTangents_and_xColumnContentIdeal_eq_one_of_primitiveAxes`**: proves that on ANY
   `JR : ERH.JointStageRealization P s`, marked-axis primitivity `h_eig` (`HasPrimitiveJointAxesAt JR`)
   automatically implies `D2` (`JR.modelStage.HasIntegralMarkedTangents`), `∀ τ, xColumnContentIdeal JR τ = 1`,
   all-prime 1D `p`-adic column primitivity, and automatic unramified unit Jacobian (`p ∤ discr (P.E s)`).
2. **`conj_yz_of_eigenChart_and_scale_eq`** & **`eventually_hasOneSidedConjugateDatum_of_eigenChart_and_scale_eq`**:
   ZERO-`h_const` M1 `h_conj_yz` and `HasOneSidedConjugateDatum` constructors pairing `carbon-29`'s §6
   `all_properties_of_eigenChart_and_scale_eq` with `carbon-21` scale constancy.
3. **`exists_unconditional_conj_yz_of_jointStageRealization`**: for EVERY totally real number field `k`
   and ANY `JR : ∀ s, ERH.JointStageRealization P s` (**ZERO `h_eig`, ZERO `h_conj_axes`, ZERO `h_const`,
   ZERO `HasIntegralMarkedTangents`!**), produces an axis-normalized `JR' : ∀ s, ERH.JointStageRealization P s`
   on the EXACT SAME canonical stage (`chartField`, `F_vac`, `v = 1`, `hvac` unchanged) satisfying
   SIMULTANEOUSLY for EVERY `s : ℕ`: `HasPrimitiveJointAxesAt (JR' s)`, `D2` (`HasIntegralMarkedTangents`),
   `∀ τ, xColumnContentIdeal (JR' s) τ = 1`, ALL THREE clauses of `h_conj_yz P` on `(JR' s).model.s_upper`,
   and (given `hAvg`) BOTH exact pointwise `-log Ω_s` column means AND `HasOneSidedConjugateDatum`! -/

section UnconditionalNormalizedM1

open ERH.CanonicalHeightSum ERH.ConjugateHostEndpoint

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Automatic `D2` (`HasIntegralMarkedTangents`), unit column-content ideals, 1D `p`-adic column
primitivity, and unramified unit Jacobian from `h_eig` (`HasPrimitiveJointAxesAt JR`):**
on ANY `JR : ERH.JointStageRealization P s`, marked-axis primitivity `h_eig` alone implies ALL FIVE! -/
theorem hasIntegralMarkedTangents_and_xColumnContentIdeal_eq_one_of_primitiveAxes
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_eig :
      letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
      ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
            (modelStageReciprocity JR).field).range) :
    JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ∧
    (∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
        ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1) := by
  let R := modelStageReciprocity JR
  let : NumberField R.field := R.numberField
  obtain ⟨-, hmem_iff⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  let inc := IntermediateField.inclusion R.extendsModel
  have h_int : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
    intro i τ
    have h1_mem : (Pi.single τ (1 : R.field) : P.Φ s → R.field) ∈
        canonicalMarkedAxisLattice (TM := JR.model) JR.modelStage JR.modelStage_powers JR.hvac_modelStage :=
      (h_eig τ 1).2 ⟨1, map_one _⟩
    have hcol := (hmem_iff (Pi.single τ 1)).1 h1_mem i
    have hmv : ((xLinearMatrix JR).map inc.toRingHom *ᵥ Pi.single τ (1 : R.field)) i =
        inc (xLinearMatrix JR i τ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmv] at hcol
    obtain ⟨a, ha⟩ := hcol
    have hint_R : IsIntegral ℤ (inc (xLinearMatrix JR i τ)) := ha ▸ a.2
    have hint_K : IsIntegral ℤ (xLinearMatrix JR i τ) :=
      (isIntegral_algHom_iff inc.toRingHom.toIntAlgHom inc.injective).1 hint_R
    exact ⟨⟨xLinearMatrix JR i τ, hint_K⟩, rfl⟩
  have hD2 : JR.modelStage.HasIntegralMarkedTangents (T := JR.model) :=
    (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral JR).2 h_int
  have h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1 :=
    (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR).1 hD2
  have htfae := modelStage_detHeight_tfae_of_hasIntegralMarkedTangents JR hD2
  have hcol1 : ∀ τ : P.Φ s, xColumnContentIdeal JR τ = 1 := (htfae.out 5 4).1 h_eig
  have hprim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1 := (htfae.out 5 6).1 h_eig
  have hunr : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
        ‖ιₚ (((xLinearMatrix JR).det : JR.model.K) : ℂ)‖ = 1 :=
    (h_eig_and_detHeight_of_hasIntegralMarkedTangents_and_padicPrimitiveColumns JR hD2 hprim).2.2.2.2
  exact ⟨hD2, hcol1, h_int_p, hprim, hunr⟩

/-- **ZERO-`h_const` M1 `h_conj_yz` constructor from a diagonal eigen-Lie-chart matching
`(JR s).model.s_upper` (`carbon-29` §6 `all_properties_of_eigenChart_and_scale_eq` + `carbon-21`):** -/
theorem conj_yz_of_eigenChart_and_scale_eq
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_eigen : ∀ s : ℕ, s₁ ≤ s →
      ∃ (V_e : (JR s).modelStage.principal.group.left.Opens)
        (z_e : P.Φ s → Γ((JR s).modelStage.principal.group.left, V_e))
        (m_e : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of (JR s).model.K))
        (_ : letI := (JR s).modelStage.action
          IsLieChart (JR s).modelStage.principal.group (genericBase (JR s).model.K) V_e z_e m_e)
        (t_e : P.Φ s → ℂ) (c_eig : P.Φ s → (JR s).model.K),
        (∀ τ : P.Φ s, t_e τ ≠ 0) ∧
        (∀ τ : P.Φ s, c_eig τ ≠ 0) ∧
        (∀ τ : P.Φ s, (JR s).model.s_upper τ = (JR s).model.K.val (c_eig τ) * t_e τ) ∧
        (∀ i j : P.Φ s,
          fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
              PointFn.ofSection (z_e i) (CommRingCat.of ℂ) ((JR s).modelStage.chart.expMap v).left) 0
            (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0) ∧
        (∀ (τ : P.Φ s) (x : (JR s).model.K),
          Pi.single τ x ∈ lieLattice (JR s).modelStage.principal.group z_e ↔
            ∃ a : 𝓞 (JR s).model.K, x = algebraMap (𝓞 (JR s).model.K) (JR s).model.K a * c_eig τ)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦ by
    obtain ⟨V_e, z_e, m_e, hz_e, t_e, c_eig, ht_e, hc_eig, hs_eq, hder_e, heig_e⟩ := h_eigen s hs
    exact (all_properties_of_eigenChart_and_scale_eq (JR s) hz_e ht_e hc_eig hs_eq hder_e heig_e).2.2.2.2.1

/-- **End-to-end M1 `ERH.HasOneSidedConjugateDatum` discharge from `hAvg` + diagonal eigen-Lie-chart
matching `(JR s).model.s_upper` (ZERO `h_const`, ZERO `h_eig`, ZERO `D2` premise!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_eigenChart_and_scale_eq
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_eigen : ∀ s : ℕ, s₁ ≤ s →
      ∃ (V_e : (JR s).modelStage.principal.group.left.Opens)
        (z_e : P.Φ s → Γ((JR s).modelStage.principal.group.left, V_e))
        (m_e : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of (JR s).model.K))
        (_ : letI := (JR s).modelStage.action
          IsLieChart (JR s).modelStage.principal.group (genericBase (JR s).model.K) V_e z_e m_e)
        (t_e : P.Φ s → ℂ) (c_eig : P.Φ s → (JR s).model.K),
        (∀ τ : P.Φ s, t_e τ ≠ 0) ∧
        (∀ τ : P.Φ s, c_eig τ ≠ 0) ∧
        (∀ τ : P.Φ s, (JR s).model.s_upper τ = (JR s).model.K.val (c_eig τ) * t_e τ) ∧
        (∀ i j : P.Φ s,
          fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
              PointFn.ofSection (z_e i) (CommRingCat.of ℂ) ((JR s).modelStage.chart.expMap v).left) 0
            (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0) ∧
        (∀ (τ : P.Φ s) (x : (JR s).model.K),
          Pi.single τ x ∈ lieLattice (JR s).modelStage.principal.group z_e ↔
            ∃ a : 𝓞 (JR s).model.K, x = algebraMap (𝓞 (JR s).model.K) (JR s).model.K a * c_eig τ)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper := by
  obtain ⟨F, _, μ_emb, s₀, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_eigenChart_and_scale_eq P JR h_eigen
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (JR s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **Axis-normalized M1 `h_conj_yz` + `D2` + pointwise `-log Ω_s` + `HasOneSidedConjugateDatum`
from an arbitrary `JR : ∀ s, ERH.JointStageRealization P s` (rescaling helper):**
combines `exists_primitiveAxes_jointStageRealization` with `C-HEIGHT-SCALE` and `C-HEIGHT-SUM` to
produce an axis-rescaled `JR' : ∀ s, ERH.JointStageRealization P s` (`chartField`, `F_vac`, `v = 1`,
`hvac` preserved, `s_upper` rescaled) satisfying `HasPrimitiveJointAxesAt`, `D2`, `xColumnContentIdeal = 1`,
all three clauses of `h_conj_yz P` on `(JR' s).model.s_upper`, and (assuming `hAvg`) pointwise
`-log Ω_s` column means and `HasOneSidedConjugateDatum`.
*(Note: rescaling `JR` to `JR'` changes `s_upper` and does not transport external divisibility,
finite-jet, or `H.1` inputs; for the ONE-SCALE fixed-realization route on the endpoint's single
realization `JR`, use §§10–11.)* -/
theorem exists_unconditional_conj_yz_of_jointStageRealization
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s) :
    ∃ JR' : ∀ s : ℕ, ERH.JointStageRealization P s,
      (∀ s : ℕ, (JR' s).chartField = (JR s).chartField) ∧
      (∀ s : ℕ, (JR s).model.K ≤ (JR' s).model.K) ∧
      (∀ s : ℕ, (JR' s).model.F_vac = (JR s).model.F_vac) ∧
      (∀ s : ℕ, (JR' s).modelStage.HasIntegralMarkedTangents (T := (JR' s).model)) ∧
      (∀ s : ℕ, ∀ τ : P.Φ s, xColumnContentIdeal (JR' s) τ = 1) ∧
      (∀ s : ℕ,
        letI : NumberField (modelStageReciprocity (JR' s)).field :=
          (modelStageReciprocity (JR' s)).numberField
        ∀ (τ : P.Φ s) (y : (modelStageReciprocity (JR' s)).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := (JR' s).model)
            (JR' s).modelStage (JR' s).modelStage_powers (JR' s).hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity (JR' s)).field)
              (modelStageReciprocity (JR' s)).field).range) ∧
      (∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
        (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
        (s₁' : ℕ),
        (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
            avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
        (∀ s : ℕ, s₁' ≤ s →
          ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
            2 * (Module.finrank P.F (P.E s) : ℝ) *
                (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
              ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
        (∀ s : ℕ, s₁' ≤ s →
          ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR' s).model.s_upper (F s) (μ_emb s))) ∧
      (ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height →
        (∀ s : ℕ,
          letI : NumberField (modelStageReciprocity (JR' s)).field :=
            (modelStageReciprocity (JR' s)).numberField
          ∀ τ : P.Φ s,
            avgOverComplexEmbs (modelStageReciprocity (JR' s)).field
              (fun emb ↦ modelStageLogScale (JR' s) emb τ) = -Real.log (P.bigOmega s)) ∧
        (∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR' s).model.s_upper)) := by
  choose JR' hchart hle hvac h_eig using fun s ↦ exists_primitiveAxes_jointStageRealization (JR s)
  have hD2 (s : ℕ) : (JR' s).modelStage.HasIntegralMarkedTangents (T := (JR' s).model) :=
    (hasIntegralMarkedTangents_and_xColumnContentIdeal_eq_one_of_primitiveAxes (JR' s) (h_eig s)).1
  have hcol1 (s : ℕ) (τ : P.Φ s) : xColumnContentIdeal (JR' s) τ = 1 :=
    (hasIntegralMarkedTangents_and_xColumnContentIdeal_eq_one_of_primitiveAxes (JR' s) (h_eig s)).2.1 τ
  refine ⟨JR', hchart, hle, hvac, hD2, hcol1, h_eig,
    conj_yz_of_jointStageRealization_primitiveAxes P JR' (s₁ := 0) (fun s _ ↦ h_eig s),
    fun hAvg ↦ ⟨fun s τ ↦
      (jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_iff_xColumnContentNorm_eq_one
        (JR' s) hAvg τ).2 (by rw [hcol1 s τ, FractionalIdeal.absNorm_one]),
      eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes
        P JR' hAvg (s₁ := 0) (fun s _ ↦ h_eig s)⟩⟩

end UnconditionalNormalizedM1

/-! ### Section 10: Fixed-`JR` Non-Split Prime-by-Prime Zero-`h_const` Suppliers (Zero Rescaling!)

Works directly on a **FIXED** `JR : ∀ s, ERH.JointStageRealization P s` (ZERO axis rescaling, so
`s_upper`, `F_vac`, `chartStage`, `h_div_stage`, `hFJ_proj`, and `hH1_charts` remain literally
unchanged on the SAME realization `JR`!), discharging every completely split prime `p`
(`SplitsCompletely (P.E s) p`) automatically from `JR.split_unit` and eliminating `h_const`
completely from `ConjugateHostEndpoint.conj_yz_of_jointStageRealization_modelStage_nonSplit_padic_and_constancy`:

1. **`conj_yz_of_jointStageRealization_of_nonSplit_padicPrimitiveColumns`** &
   **`eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_nonSplit_padicPrimitiveColumns`**:
   from ONLY non-split `p`-adic entry integrality + 1D column primitivity on `JR`, derives ALL THREE
   clauses of `h_conj_yz P` on `(JR s).model.s_upper` (ZERO `h_const`) and `HasOneSidedConjugateDatum`!
2. **`conj_yz_of_jointStageRealization_of_nonSplit_hybrid_padic`** &
   **`eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_nonSplit_hybrid_padic`**:
   at each non-split prime `p`, accepts EITHER unit Jacobian `‖ιₚ (det (xLinearMatrix JR))‖ = 1`
   (at good unramified primes) OR 1D column primitivity `∀ τ, ∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1`
   (at ramified primes / `p = 2`), with ZERO `h_const` and ZERO rescaling of `JR`! -/

section FixedNonSplitZeroConstancy

open ERH.CanonicalHeightSum ERH.ConjugateHostEndpoint

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Fixed-`JR` non-split 1D `p`-adic column-primitivity M1 `h_conj_yz` supplier (ZERO rescaling,
ZERO split-prime check, ZERO `h_const`, ZERO unit-det at ramified primes):**
upgrades `ConjugateHostEndpoint.conj_yz_of_jointStageRealization_modelStage_nonSplit_padic_and_constancy`
by eliminating `h_const` completely via `C-HEIGHT-SCALE`! -/
theorem conj_yz_of_jointStageRealization_of_nonSplit_padicPrimitiveColumns
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ i τ : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦
    (h_eig_modelStage_iff_nonSplit_padic_primitive_X_columns (JR s)).2 fun p _ _ hns ↦
      ⟨fun i τ ↦ h_int_p s hs p hns i τ, fun τ ↦ h_prim_p s hs p hns τ⟩

/-- **End-to-end fixed-`JR` `ERH.HasOneSidedConjugateDatum` discharge from `hAvg` + non-split 1D
`p`-adic column primitivity (ZERO rescaling, ZERO split-prime check, ZERO `h_const`!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_nonSplit_padicPrimitiveColumns
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ i τ : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper := by
  obtain ⟨F, _, μ_emb, s₀, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_jointStageRealization_of_nonSplit_padicPrimitiveColumns P JR h_int_p h_prim_p
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (JR s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **Fixed-`JR` non-split HYBRID prime-by-prime M1 `h_conj_yz` supplier (ZERO rescaling, ZERO
split-prime check, ZERO `h_const`, ZERO unit-det at ramified primes):**
at every non-split prime `p`, accepts EITHER unit Jacobian `‖ιₚ (det (xLinearMatrix (JR s)))‖ = 1`
(at good unramified primes) OR 1D column primitivity (at ramified primes / `p = 2`)! -/
theorem conj_yz_of_jointStageRealization_of_nonSplit_hybrid_padic
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ i τ : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_hybrid : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ‖ιₚ (((xLinearMatrix (JR s)).det : (JR s).model.K) : ℂ)‖ = 1 ∨
          ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_of_nonSplit_padicPrimitiveColumns P JR (s₁ := s₁) h_int_p
    fun s hs p _ _ hns τ ↦ by
      rcases h_hybrid s hs p hns with hdet | hcol
      · let A : Matrix (P.Φ s) (P.Φ s) ℂ_[p] :=
          Matrix.of fun i j ↦ ιₚ (((xLinearMatrix (JR s) i j : (JR s).model.K) : ℂ))
        have hdetA : ‖A.det‖ = 1 := by
          have hmap : A = (ιₚ.comp (JR s).model.K.val.toRingHom).mapMatrix (xLinearMatrix (JR s)) := rfl
          rw [hmap, ← RingHom.map_det]
          exact hdet
        exact exists_norm_col_eq_one_of_norm_entries_le_one_and_norm_det_eq_one A
          (fun i j ↦ h_int_p s hs p hns i j) hdetA τ
      · exact hcol τ

/-- **End-to-end fixed-`JR` `ERH.HasOneSidedConjugateDatum` discharge from `hAvg` + non-split hybrid
prime-by-prime integrality & unit-det / 1D column primitivity (ZERO rescaling, ZERO `h_const`!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_nonSplit_hybrid_padic
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ i τ : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ ≤ 1)
    (h_hybrid : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ‖ιₚ (((xLinearMatrix (JR s)).det : (JR s).model.K) : ℂ)‖ = 1 ∨
          ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix (JR s) i τ : (JR s).model.K) : ℂ)‖ = 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper := by
  obtain ⟨F, _, μ_emb, s₀, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_jointStageRealization_of_nonSplit_hybrid_padic P JR h_int_p h_hybrid
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (JR s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

end FixedNonSplitZeroConstancy

/-! ### Section 11: ONE-SCALE Exact `HasPrimitiveMarkedAxes ↔ HasPrimitiveJointAxesAt`, Scale-Ratio Characterization, & Direct M1 `h_conj_yz` Suppliers

Directly coordinates `C-HEIGHT-SCALE` (`carbon-21`), `M-TANGENT` (`carbon-8`), `M-JOINT` (`carbon-24`),
and `C-CONJ-ASSEMBLE` (`carbon-5`) on the ONE canonical stage `ERH.canonicalCMStageOver` (with
ZERO rescaling of `JR`, and ZERO duplication of `carbon-8`'s `HasPrimitiveMarkedAxes` unit-orbit
API):

1. **`hasPrimitiveMarkedAxes_modelStage_iff_hasPrimitiveJointAxesAt`**:
   exact bi-implication on any `JR : ERH.JointStageRealization P s` between `carbon-8`'s
   `ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper` and `carbon-5`/`carbon-21`'s
   `HasPrimitiveJointAxesAt JR` (plus forward implication from `JR.chartStage`).
2. **`exists_scale_ratio_of_hasPrimitiveMarkedAxes`**:
   comparing ANY `JR : ERH.JointStageRealization P s` against ANY reference primitive scale `s₀`
   on `ERH.canonicalCMStageOver P s L hFL` over `M := JR.model.K ⊔ L` produces the exact ratio
   `ρ : P.Φ s → M` (`JR.model.s_upper τ = M.val (ρ τ) * s₀ τ`, `ρ τ ≠ 0`) with:
   - exact `p`-adic norm equivalence at every prime `p` (`‖ιₚ (ρ τ)‖ ≤ 1 ↔ ∀ i, ‖ιₚ (X_M i τ)‖ ≤ 1`,
     `‖ιₚ (ρ τ)‖ = 1 ↔` integral + 1D column-primitive),
   - `(1 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ)) = (1 / [M : ℚ]) * log |Nm_{M/ℚ}(ρ τ)|`,
   - `JR.modelStage.HasIntegralMarkedTangents ↔ ∀ τ, ∃ a : 𝓞 M, JR.model.s_upper τ = M.val a * s₀ τ`,
   - `HasPrimitiveJointAxesAt JR ↔ ∀ τ, ∃ u : (𝓞 M)ˣ, JR.model.s_upper τ = M.val u * s₀ τ`, and
   - assuming `hAvg`, the exact pointwise formula
     `avg_ρ log ‖(modelStageReciprocity JR).scale ρ τ‖² = -log (P.bigOmega s) + (2 / [M : ℚ]) * log |Nm_{M/ℚ}(ρ τ)|`.
3. **Direct ONE-SCALE M1 `h_conj_yz` & `ERH.HasOneSidedConjugateDatum` constructors** from
   `ERH.HasPrimitiveMarkedAxes` (on `JR.chartStage` or `JR.modelStage`) and from unit-multiple
   agreement with any reference primitive scale `s₀` (zero rescaling!). -/

section OneScalePrimitiveUniqueness

open ERH.CanonicalHeightSum ERH.ConjugateHostEndpoint New.StageMarkedDescent
open scoped nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma hasPrimitiveMarkedAxes_ne_zero
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : MarkedPrincipalCMStage P s K} {s_upper : P.Φ s → ℂ}
    (hprim : ERH.HasPrimitiveMarkedAxes G s_upper) (τ : P.Φ s) :
    s_upper τ ≠ 0 := by
  obtain ⟨U, w, m, _, hdual, _⟩ := hprim
  intro h0
  have harg : (fun p : P.Φ s × Unit ↦ s_upper p.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) p.1) = 0 := by
    ext ⟨σ, ⟨⟩⟩
    by_cases hστ : σ = τ
    · subst hστ; simp [h0]
    · simp [hστ]
  have h1 := congrFun (hdual (Pi.single τ 1)) τ
  rw [harg] at h1
  have hzero : G.chart.coordinateDeriv w 0 τ = 0 := by
    change fderiv ℂ (fun v ↦ PointFn.ofSection (w τ) (of ℂ) (G.chart.expMap v).left) 0 0 = 0
    exact map_zero _
  rw [hzero, Pi.single_eq_same] at h1
  exact zero_ne_one h1

/-- **Forward M-TANGENT → H4 bridge on `JR.modelStage`:**
`ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper` implies `HasPrimitiveJointAxesAt JR`. -/
theorem hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_modelStage
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range := by
  obtain ⟨U, w, m, hw, hdual, heig⟩ := hprim
  exact h_eig_canonicalMarkedAxisLattice_of_dualChart JR.modelStage
    JR.modelStage_powers JR.hvac_modelStage hw hdual heig

/-- **Forward M-TANGENT → H4 bridge on `JR.chartStage` (matching `carbon-8`'s
`JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes` verbatim!):**
`ERH.HasPrimitiveMarkedAxes JR.chartStage JR.model.s_upper` implies `HasPrimitiveJointAxesAt JR`. -/
theorem hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_chartStage
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes JR.chartStage JR.model.s_upper) :
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
      Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
          JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
        y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
          (modelStageReciprocity JR).field).range :=
  hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_modelStage JR
    (hprim.of_canonicalCMStageOver_le JR.le_chartField JR.chartField_le_modelK)

/-- Private helper: pull back `(JR.originOpen, JR.originCoords)` from `JR.chartStage` to any
canonical overfield stage `G_M := ERH.canonicalCMStageOver P s M (JR.le_modelK.trans hKM)` for
`M ≥ JR.model.K`, yielding a global integral étale Lie chart `(V_M, z_M, m_M)` containing the
entire integral zero section and whose derivative along `JR.model.s_upper · v` equals
`((xLinearMatrix JR).map (inc_KM)).map M.val *ᵥ v`. -/
private lemma exists_overStage_originLieChart_xLinearMatrix
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hKM : JR.model.K ≤ M) :
    let G_M := ERH.canonicalCMStageOver P s M (JR.le_modelK.trans hKM)
    letI := G_M.action
    ∃ (V_M : G_M.principal.group.left.Opens)
      (z_M : P.Φ s → Γ(G_M.principal.group.left, V_M))
      (m_M : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of M)),
      IsEtaleChart G_M.principal.group.hom V_M z_M ∧
      IsLieChart G_M.principal.group (genericBase M) V_M z_M m_M ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 M)))) ⟶ G_M.principal.group).left V_M ∧
      ∀ v : P.Φ s → ℂ,
        G_M.chart.coordinateDeriv z_M (fun y ↦ JR.model.s_upper y.1 * v y.1) =
          ((xLinearMatrix JR).map (IntermediateField.inclusion hKM).toRingHom).map M.val.toRingHom *ᵥ v := by
  intro G_M
  let := (ERH.canonicalCMStage P s).action
  let := (ERH.canonicalCMStageOver P s JR.chartField JR.le_chartField).action
  let := G_M.action
  let hCM : JR.chartField ≤ M := JR.chartField_le_modelK.trans hKM
  let bCM := specMap (ringOfIntegersIncl hCM)
  obtain ⟨π₁, _, hπ₁, -, hpt₁, -⟩ := ERH.canonicalCMStageOver_chartFrame P s JR.chartField JR.le_chartField
  obtain ⟨π₂, _, hπ₂, -, hpt₂, -⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s M (JR.le_modelK.trans hKM)
  have hbase : bCM ≫ specMap (ringOfIntegersIncl JR.le_chartField) =
      specMap (ringOfIntegersIncl (JR.le_modelK.trans hKM)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
  obtain ⟨p, hp, hp_comp⟩ := IsGroupBaseChange.exists_factorThrough hπ₁ hπ₂ hbase
  have hpt (z : P.Φ s × Unit → ℂ) : G_M.chart.point z ≫ p.left = JR.chartStage.chart.point z := by
    let pt₁ : Spec (of ℂ) ⟶ JR.chartStage.principal.group.left := JR.chartStage.chart.point z
    let pt₂ : Spec (of ℂ) ⟶ G_M.principal.group.left := G_M.chart.point z
    let p' : G_M.principal.group.left ⟶ JR.chartStage.principal.group.left := p.left
    let π₁' : JR.chartStage.principal.group.left ⟶ (ERH.canonicalCMStage P s).principal.group.left :=
      π₁.left
    have hp_comp_l : p' ≫ π₁' = π₂.left := hp_comp
    have h1 : (pt₂ ≫ p') ≫ π₁' = pt₁ ≫ π₁' :=
      (Category.assoc pt₂ p' π₁').trans ((congrArg (pt₂ ≫ ·) hp_comp_l).trans ((hpt₂ z).trans (hpt₁ z).symm))
    have h2 : (pt₂ ≫ p') ≫ JR.chartStage.principal.group.hom = pt₁ ≫ JR.chartStage.principal.group.hom := by
      have hw₁ : pt₁ ≫ JR.chartStage.principal.group.hom =
          CubicalFibreModel.complexBase JR.chartField.val.toRingHom :=
        Over.w (JR.chartStage.chart.expMap z)
      have hw₂ : pt₂ ≫ G_M.principal.group.hom =
          CubicalFibreModel.complexBase M.val.toRingHom :=
        Over.w (G_M.chart.expMap z)
      have hwp : p' ≫ JR.chartStage.principal.group.hom = G_M.principal.group.hom ≫ bCM := Over.w p
      calc (pt₂ ≫ p') ≫ JR.chartStage.principal.group.hom
          = pt₂ ≫ (p' ≫ JR.chartStage.principal.group.hom) := Category.assoc _ _ _
        _ = pt₂ ≫ (G_M.principal.group.hom ≫ bCM) := by rw [hwp]
        _ = (pt₂ ≫ G_M.principal.group.hom) ≫ bCM := (Category.assoc _ _ _).symm
        _ = CubicalFibreModel.complexBase M.val.toRingHom ≫ bCM := by rw [hw₂]
        _ = CubicalFibreModel.complexBase JR.chartField.val.toRingHom := by
            change Spec.map _ ≫ Spec.map _ = Spec.map _
            rw [← Spec.map_comp]
            congr 1
        _ = pt₁ ≫ JR.chartStage.principal.group.hom := hw₁.symm
    exact hπ₁.isPullback.hom_ext h1 h2
  let V_M : G_M.principal.group.left.Opens := p.left ⁻¹ᵁ JR.originOpen
  let z_M : P.Φ s → Γ(G_M.principal.group.left, V_M) := pullChart p JR.originCoords
  have hz_M_etale : IsEtaleChart G_M.principal.group.hom V_M z_M :=
    JR.originCoords_isEtale.baseChange hp
  have h0_M : LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 M)))) ⟶ G_M.principal.group).left V_M := by
    have h0_comp : (0 : Over.mk (𝟙 (Spec (of (𝓞 M)))) ⟶ G_M.principal.group).left ≫ p.left =
        bCM ≫ (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.chartField)))) ⟶ JR.chartStage.principal.group).left := by
      have h1 : (Over.map bCM).map
          (0 : Over.mk (𝟙 (Spec (of (𝓞 M)))) ⟶ G_M.principal.group) ≫ p =
          (0 : (Over.map bCM).obj
            (Over.mk (𝟙 (Spec (of (𝓞 M))))) ⟶ JR.chartStage.principal.group) :=
        (hp.linear (U := Over.mk (𝟙 (Spec (of (𝓞 M)))))).map_zero
      have h2 : (Over.homMk bCM (by simp) :
          (Over.map bCM).obj (Over.mk (𝟙 (Spec (of (𝓞 M))))) ⟶
            Over.mk (𝟙 (Spec (of (𝓞 JR.chartField))))) ≫
            (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.chartField)))) ⟶ JR.chartStage.principal.group) = 0 :=
        AddMonObj.comp_zero _
      exact congrArg CommaMorphism.left (h1.trans h2.symm)
    exact landsIn_preimage.2 (h0_comp ▸ JR.origin_landsIn.comp _)
  let eFin : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  have hz_fin : IsEtaleChart G_M.principal.group.hom V_M (z_M ∘ eFin.symm) :=
    hz_M_etale.reindex eFin.symm
  obtain ⟨m_fin, hm_fin⟩ := hz_fin.exists_isLieChart_on_base (O := 𝓞 (P.E s))
    (𝟙 (Spec (of (𝓞 M)))) h0_M
  have hz_fin_gen : IsLieChart G_M.principal.group (genericBase M) V_M (z_M ∘ eFin.symm)
      (fun a ↦ (m_fin a).map (ofHom (algebraMap (𝓞 M) M))) :=
    hm_fin (Category.comp_id _)
  have hz_M_lie : IsLieChart G_M.principal.group (genericBase M) V_M z_M
      (fun a ↦ ((m_fin a).map (ofHom (algebraMap (𝓞 M) M))).submatrix eFin eFin) := by
    have hre := hz_fin_gen.reindex eFin
    have hcomp_eq : (z_M ∘ eFin.symm) ∘ eFin = z_M := by ext i; simp
    simpa only [hcomp_eq] using hre
  refine ⟨V_M, z_M, _, hz_M_etale, hz_M_lie, h0_M, fun v ↦ ?_⟩
  funext i
  have hfun : (fun w : P.Φ s × Unit → ℂ ↦ PointFn.ofSection (z_M i) (of ℂ) (G_M.chart.expMap w).left) =
      fun w ↦ PointFn.ofSection (JR.originCoords i) (of ℂ) (JR.chartStage.chart.expMap w).left := by
    funext w
    exact (New.ofSection_pull (p := p) (JR.originCoords i) (of ℂ) (G_M.chart.point w)).trans
      (congrArg (PointFn.ofSection (JR.originCoords i) (of ℂ)) (hpt w))
  have hvec : (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * v y.1) =
      ∑ τ : P.Φ s, v τ • (fun y : P.Φ s × Unit ↦
        JR.model.s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
    ext ⟨σ, ⟨⟩⟩
    rw [Finset.sum_apply, Finset.sum_eq_single σ
      (fun τ _ hτ ↦ by simp [Ne.symm hτ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mul_comm]
  change fderiv ℂ (fun w ↦ PointFn.ofSection (z_M i) (of ℂ) (G_M.chart.expMap w).left) 0
    (fun y ↦ JR.model.s_upper y.1 * v y.1) = _
  rw [hfun, hvec, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h0V : LandsIn (JR.chartStage.chart.expMap 0).left JR.originOpen := by
    have h0eq : (JR.chartStage.chart.expMap 0).left =
        New.Arakelov.complexBase JR.chartField.val.toRingHom ≫
          (0 : Over.mk (𝟙 (Spec (of (𝓞 JR.chartField)))) ⟶ JR.chartStage.principal.group).left := by
      change (JR.chartStage.chart.expMap 0).left =
        ((Over.homMk (New.Arakelov.complexBase JR.chartField.val.toRingHom) (Category.comp_id _) :
          Over.mk (New.Arakelov.complexBase JR.chartField.val.toRingHom) ⟶ Over.mk (𝟙 _)) ≫
          (0 : Over.mk (𝟙 _) ⟶ JR.chartStage.principal.group)).left
      rw [map_zero, AddMonObj.comp_zero]; rfl
    rw [h0eq]; exact JR.origin_landsIn.comp _
  have hdiff : DifferentiableAt ℂ (fun w ↦ PointFn.ofSection (JR.originCoords i) (of ℂ)
      (JR.chartStage.chart.expMap w).left) 0 :=
    ((JR.chartStage.chart.holomorphic 0) (PointFn.isRegularOn_ofSection _) h0V).2.differentiableAt
  let v_τ : P.Φ s × Unit → ℂ := fun y ↦ JR.model.s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1
  have hline : HasDerivAt (fun c : ℂ ↦ c • v_τ) v_τ 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v_τ
  have hd_line : deriv (fun c : ℂ ↦ PointFn.ofSection (JR.originCoords i) (of ℂ)
      (JR.chartStage.chart.expMap (c • v_τ)).left) 0 =
      fderiv ℂ (fun w ↦ PointFn.ofSection (JR.originCoords i) (of ℂ)
        (JR.chartStage.chart.expMap w).left) 0 v_τ := by
    have hcomp := (show HasFDerivAt (fun w ↦ PointFn.ofSection (JR.originCoords i) (of ℂ)
        (JR.chartStage.chart.expMap w).left) _ ((0 : ℂ) • v_τ) by
      simpa only [zero_smul] using hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hline
    exact hcomp.deriv
  have harg (c : ℂ) : c • v_τ = fun y : P.Φ s × Unit ↦
      JR.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
    ext y; simp [v_τ, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [harg] at hd_line
  rw [← hd_line, ← JR.coeff_linear_X_eq_deriv i τ]
  change v τ * JR.model.K.val (xLinearMatrix JR i τ) = M.val (IntermediateField.inclusion hKM (xLinearMatrix JR i τ)) * v τ
  rw [mul_comm]; rfl

/-- **Backward H4 → M-TANGENT bridge on `JR.modelStage`:**
`HasPrimitiveJointAxesAt JR` implies `ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper`! -/
theorem hasPrimitiveMarkedAxes_modelStage_of_hasPrimitiveJointAxesAt
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    (h_eig :
      letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
      ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
            (modelStageReciprocity JR).field).range) :
    ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper := by
  let G_M := ERH.canonicalCMStageOver P s JR.model.K (JR.le_modelK.trans le_rfl)
  change ERH.HasPrimitiveMarkedAxes G_M JR.model.s_upper
  let := G_M.action
  obtain ⟨hD2, hcol1, -, -, -⟩ :=
    hasIntegralMarkedTangents_and_xColumnContentIdeal_eq_one_of_primitiveAxes JR h_eig
  obtain ⟨hdet_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hint_mat : ∀ i τ : P.Φ s, xLinearMatrix JR i τ ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range :=
    (hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral JR).1 hD2
  choose A_ent hA_ent using hint_mat
  let A : Matrix (P.Φ s) (P.Φ s) (𝓞 JR.model.K) := Matrix.of A_ent
  have hA_map : A.map (algebraMap (𝓞 JR.model.K) JR.model.K) = xLinearMatrix JR :=
    Matrix.ext fun i τ ↦ hA_ent i τ
  let d : 𝓞 JR.model.K := A.det
  have hd_K : algebraMap (𝓞 JR.model.K) JR.model.K d = (xLinearMatrix JR).det := by
    rw [← hA_map]
    exact RingHom.map_det (algebraMap (𝓞 JR.model.K) JR.model.K) A
  have hd_ne : algebraMap (𝓞 JR.model.K) JR.model.K d ≠ 0 := hd_K ▸ hdet_ne
  obtain ⟨V_M, z_M, m_M, hz_M_etale, hz_M_lie, h0_M, hX_deriv⟩ :=
    exists_overStage_originLieChart_xLinearMatrix JR JR.model.K le_rfl
  have hX_deriv' (v : P.Φ s → ℂ) :
      G_M.chart.coordinateDeriv z_M (fun y ↦ JR.model.s_upper y.1 * v y.1) =
        (xLinearMatrix JR).map JR.model.K.val.toRingHom *ᵥ v :=
    hX_deriv v
  let A_adj : Matrix (P.Φ s) (P.Φ s) (𝓞 JR.model.K) := A.adjugate
  have h1_mat : ∀ i i' : P.Φ s,
      ∑ j : P.Φ s, A_adj i j * (d * A j i') = if i = i' then d * d else 0 := by
    intro i i'
    have hm := congrFun (congrFun (Matrix.adjugate_mul A) i) i'
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
    calc ∑ j : P.Φ s, A_adj i j * (d * A j i')
        = d * ∑ j : P.Φ s, A_adj i j * A j i' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = d * (d * (if i = i' then 1 else 0)) := by rw [hm]
      _ = if i = i' then d * d else 0 := by split_ifs <;> ring
  have h2_mat : ∀ j j' : P.Φ s,
      ∑ i : P.Φ s, (d * A j i) * A_adj i j' = if j = j' then d * d else 0 := by
    intro j j'
    have hm := congrFun (congrFun (Matrix.mul_adjugate A) j) j'
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
    calc ∑ i : P.Φ s, (d * A j i) * A_adj i j'
        = d * ∑ i : P.Φ s, A j i * A_adj i j' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = d * (d * (if j = j' then 1 else 0)) := by rw [hm]
      _ = if j = j' then d * d else 0 := by split_ifs <;> ring
  obtain ⟨V', hV', W, W', hW_const, hland, hW_val, hWW', hW'W⟩ :=
    New.exists_matrix_sections (A := G_M.principal.group) V_M
      (fun i j ↦ A_adj i j) (fun j i ↦ d * A j i) d h1_mat h2_mat
  have h0_V' : ∀ ⦃C : CommRingCat⦄ ⦃φ : of JR.model.K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 JR.model.K))⦄,
      Spec.map φ ≫ genericBase JR.model.K = t →
      LandsIn (0 : Over.mk t ⟶ G_M.principal.group).left V' := by
    intro C φ t ht
    have ht_eq : t = Spec.map (ofHom (algebraMap (𝓞 JR.model.K) JR.model.K) ≫ φ) := by
      rw [← ht, genericBase, ← Spec.map_comp]
    have h0V : LandsIn (0 : Over.mk t ⟶ G_M.principal.group).left V_M := hz_M_lie.zero_landsIn ht
    have hd_u : IsUnit ((ofHom (algebraMap (𝓞 JR.model.K) JR.model.K) ≫ φ) d) :=
      (isUnit_iff_ne_zero.2 hd_ne).map φ.hom
    exact hland (0 : Over.mk t ⟶ G_M.principal.group).left
      (ofHom (algebraMap (𝓞 JR.model.K) JR.model.K) ≫ φ)
      ((Over.w (0 : Over.mk t ⟶ G_M.principal.group)).trans ht_eq) h0V hd_u
  let W₀ : Matrix (P.Φ s) (P.Φ s) JR.model.K := Matrix.of fun i j ↦
    PointFn.ofSection (W i j) (of JR.model.K) (0 : Over.mk (genericBase JR.model.K) ⟶ G_M.principal.group).left
  have hW_entry (i j : P.Φ s) : W₀ i j * algebraMap (𝓞 JR.model.K) JR.model.K d =
      algebraMap (𝓞 JR.model.K) JR.model.K (A_adj i j) :=
    hW_val i j (0 : Over.mk (genericBase JR.model.K) ⟶ G_M.principal.group).left
      (ofHom (algebraMap (𝓞 JR.model.K) JR.model.K)) (Over.w _)
      (h0_V' (φ := 𝟙 (of JR.model.K)) (by rw [Spec.map_id, Category.id_comp]))
  have hW₀_mul_X : W₀ * xLinearMatrix JR = 1 := by
    refine Matrix.ext fun i i' ↦ mul_right_cancel₀ hd_ne ?_
    simp only [Matrix.mul_apply, Matrix.one_apply, Finset.sum_mul]
    calc ∑ j : P.Φ s, W₀ i j * xLinearMatrix JR j i' * algebraMap (𝓞 JR.model.K) JR.model.K d
        = ∑ j : P.Φ s, (W₀ i j * algebraMap (𝓞 JR.model.K) JR.model.K d) *
            algebraMap (𝓞 JR.model.K) JR.model.K (A j i') := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show A j i' = A_ent j i' from rfl, hA_ent j i']; ring
      _ = ∑ j : P.Φ s, algebraMap (𝓞 JR.model.K) JR.model.K (A_adj i j * A j i') := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hW_entry i j, map_mul]
      _ = algebraMap (𝓞 JR.model.K) JR.model.K (∑ j : P.Φ s, A_adj i j * A j i') :=
          (map_sum _ _ _).symm
      _ = algebraMap (𝓞 JR.model.K) JR.model.K (d * (if i = i' then 1 else 0)) := by
          have hm := congrFun (congrFun (Matrix.adjugate_mul A) i) i'
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
          rw [hm]
      _ = (if i = i' then 1 else 0) * algebraMap (𝓞 JR.model.K) JR.model.K d := by
          split_ifs <;> simp
  have hX_mul_W₀ : xLinearMatrix JR * W₀ = 1 := by
    refine Matrix.ext fun i i' ↦ mul_right_cancel₀ hd_ne ?_
    simp only [Matrix.mul_apply, Matrix.one_apply, Finset.sum_mul]
    calc ∑ j : P.Φ s, xLinearMatrix JR i j * W₀ j i' * algebraMap (𝓞 JR.model.K) JR.model.K d
        = ∑ j : P.Φ s, algebraMap (𝓞 JR.model.K) JR.model.K (A i j) *
            (W₀ j i' * algebraMap (𝓞 JR.model.K) JR.model.K d) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show A i j = A_ent i j from rfl, hA_ent i j]; ring
      _ = ∑ j : P.Φ s, algebraMap (𝓞 JR.model.K) JR.model.K (A i j * A_adj j i') := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hW_entry j i', map_mul]
      _ = algebraMap (𝓞 JR.model.K) JR.model.K (∑ j : P.Φ s, A i j * A_adj j i') :=
          (map_sum _ _ _).symm
      _ = algebraMap (𝓞 JR.model.K) JR.model.K (d * (if i = i' then 1 else 0)) := by
          have hm := congrFun (congrFun (Matrix.mul_adjugate A) i) i'
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
          rw [hm]
      _ = (if i = i' then 1 else 0) * algebraMap (𝓞 JR.model.K) JR.model.K d := by
          split_ifs <;> simp
  let m' : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of JR.model.K) :=
    fun a ↦ W₀ * m_M a * xLinearMatrix JR
  have hm' (a : 𝓞 (P.E s)) : m' a * W₀ = W₀ * m_M a := by
    simp only [m', Matrix.mul_assoc, hX_mul_W₀, Matrix.mul_one]
  let w : P.Φ s → Γ(G_M.principal.group.left, V') := New.linearChart hV' W z_M
  have hw_lie : IsLieChart G_M.principal.group (genericBase JR.model.K) V' w m' :=
    hz_M_lie.linear hV' hW_const hWW' hW'W h0_V' hm'
  let E : (P.Φ s → JR.model.K) ≃ₗ[JR.model.K] (P.Φ s → JR.model.K) :=
    New.Arakelov.chartChangeEquiv w hz_M_lie hw_lie (New.Arakelov.genDualBase_eq JR.model.K)
  have hE_eq (c : P.Φ s → JR.model.K) : E c = W₀ *ᵥ c := by
    funext i
    have h1 := New.Arakelov.snd_tangentCoords_tangentOf hz_M_lie (New.Arakelov.genDualBase_eq JR.model.K) c
    change (New.tangentCoords w (New.Arakelov.tangentOf hz_M_lie (New.Arakelov.genDualBase_eq JR.model.K) c) i).snd = _
    rw [New.tangentCoords_linearChart hV' hW_const h0_V' (New.Arakelov.genDualBase_eq JR.model.K)
      (New.Arakelov.isInfinitesimal_tangentOf hz_M_lie (New.Arakelov.genDualBase_eq JR.model.K) c) i]
    have hsnd : ∀ (f : P.Φ s → TrivSqZeroExt JR.model.K JR.model.K),
        (∑ j : P.Φ s, f j).snd = ∑ j : P.Φ s, (f j).snd := fun f ↦
      map_sum (TrivSqZeroExt.sndHom JR.model.K JR.model.K) f Finset.univ
    rw [hsnd]
    simp [Matrix.mulVec, dotProduct, W₀, h1]
  have hE_mat : LinearMap.toMatrix' (E : (P.Φ s → JR.model.K) →ₗ[JR.model.K] (P.Φ s → JR.model.K)) = W₀ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix'_apply, show (E : (P.Φ s → JR.model.K) →ₗ[JR.model.K] (P.Φ s → JR.model.K)) (Pi.single j 1) =
        W₀ *ᵥ Pi.single j 1 from hE_eq (Pi.single j 1)]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hE_lat (c : P.Φ s → JR.model.K) :
      c ∈ lieLattice G_M.principal.group z_M ↔
        W₀ *ᵥ c ∈ lieLattice G_M.principal.group w := by
    have hmap := New.Arakelov.map_chartChangeEquiv_lieLattice w hz_M_lie hw_lie
    rw [← hmap, Submodule.mem_map]
    constructor
    · intro hc; exact ⟨c, hc, hE_eq c⟩
    · rintro ⟨c', hc', heq⟩
      have hc_eq : c' = c := E.injective (heq.trans (hE_eq c).symm)
      exact hc_eq ▸ hc'
  refine ⟨V', w, m', hw_lie, ?_, ?_⟩
  · intro x
    have hch := New.Arakelov.fderiv_chart_eq_mulVec hz_M_lie hw_lie JR.model.K.val.toRingHom
      G_M.chart.expMap (G_M.chart.holomorphic 0)
      (fun p ↦ JR.model.s_upper p.1 * x p.1)
    change G_M.chart.coordinateDeriv w (fun p ↦ JR.model.s_upper p.1 * x p.1) = x
    have hch' : G_M.chart.coordinateDeriv w (fun p ↦ JR.model.s_upper p.1 * x p.1) =
        (W₀.map JR.model.K.val.toRingHom).mulVec
          (G_M.chart.coordinateDeriv z_M (fun p ↦ JR.model.s_upper p.1 * x p.1)) := by
      rw [← hE_mat]
      exact hch
    rw [hch', hX_deriv' x, Matrix.mulVec_mulVec, ← Matrix.map_mul, hW₀_mul_X,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  · intro τ y
    have hlat_z : ∀ c : P.Φ s → JR.model.K, c ∈ lieLattice G_M.principal.group z_M ↔
        ∀ i : P.Φ s, c i ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range :=
      lieLattice_eq_range_of_globalEtaleChart hz_M_etale h0_M hz_M_lie
    have hsingle : Pi.single τ y = W₀ *ᵥ (xLinearMatrix JR *ᵥ Pi.single τ y) := by
      rw [Matrix.mulVec_mulVec, hW₀_mul_X, Matrix.one_mulVec]
    rw [hsingle, ← hE_lat, hlat_z]
    have hcol_vec (i : P.Φ s) : (xLinearMatrix JR *ᵥ Pi.single τ y) i = xLinearMatrix JR i τ * y := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp_rw [hcol_vec]
    have hsup : (xColumnContentIdeal JR τ).coeToSubmodule =
        Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
      coeToSubmodule_finset_sup_spanSingleton_row (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
    constructor
    · intro hall
      have h1_mem : (1 : JR.model.K) ∈ (xColumnContentIdeal JR τ).coeToSubmodule := by
        rw [hcol1 τ]; exact (FractionalIdeal.mem_one_iff (𝓞 JR.model.K)⁰).2 ⟨1, map_one _⟩
      rw [hsup] at h1_mem
      have hprod : (1 : JR.model.K) * y ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range := by
        refine Submodule.span_induction (p := fun a _ ↦
            a * y ∈ (algebraMap (𝓞 JR.model.K) JR.model.K).range) ?_ ?_ ?_ ?_ h1_mem
        · rintro _ ⟨i, rfl⟩; exact hall i
        · rw [zero_mul]; exact ⟨0, map_zero _⟩
        · rintro u v _ _ ⟨au, hau⟩ ⟨av, hav⟩
          exact ⟨au + av, by rw [map_add, add_mul, hau, hav]⟩
        · rintro r u _ ⟨au, hau⟩
          exact ⟨r * au, by rw [map_mul, hau, Algebra.smul_def, mul_assoc]⟩
      rwa [one_mul] at hprod
    · rintro ⟨a, rfl⟩ i
      exact ⟨A i τ * a, by rw [map_mul]; exact congrArg (· * algebraMap (𝓞 JR.model.K) JR.model.K a) (hA_ent i τ)⟩

/-- **EXACT BI-IMPLICATION (`M-TANGENT` ↔ `H4`) on `ERH.JointStageRealization P s`:**
`ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper` holds **if and only if**
`HasPrimitiveJointAxesAt JR` holds! -/
theorem hasPrimitiveMarkedAxes_modelStage_iff_hasPrimitiveJointAxesAt
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper ↔
      (letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
      ∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
            JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
          y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
            (modelStageReciprocity JR).field).range) :=
  ⟨hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_modelStage JR,
    hasPrimitiveMarkedAxes_modelStage_of_hasPrimitiveJointAxesAt JR⟩

/-- **ONE-SCALE MASTER COMPARISON THEOREM (`carbon-8` ↔ `carbon-24` ↔ `carbon-21` ↔ `carbon-5`):**
for ANY `JR : ERH.JointStageRealization P s`, ANY overfield `L ≥ ERH.canonicalCMStageField P s`,
and ANY reference primitive marked scale `s₀ : P.Φ s → ℂ` satisfying
`ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s L hFL) s₀` (which exists unconditionally
by `ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s`!), over the compositum
`M := JR.model.K ⊔ L` there exists a unique nonzero ratio `ρ : P.Φ s → M` with
`JR.model.s_upper τ = M.val (ρ τ) * s₀ τ` satisfying SIMULTANEOUSLY:
1. **Exact `p`-adic entry integrality:** `‖ιₚ (M.val (ρ τ))‖ ≤ 1 ↔ ∀ i, ‖ιₚ (xLinearMatrix JR i τ)‖ ≤ 1`;
2. **Exact `p`-adic column primitivity:** `‖ιₚ (M.val (ρ τ))‖ = 1 ↔ (∀ i, ‖ιₚ (xLinearMatrix JR i τ)‖ ≤ 1) ∧ (∃ i, ‖ιₚ (xLinearMatrix JR i τ)‖ = 1)`;
3. **Exact `xColumnContentIdeal` norm:** `(1 / [JR.model.K : ℚ]) * log (absNorm (xColumnContentIdeal JR τ)) = (1 / [M : ℚ]) * log |Nm_{M/ℚ}(ρ τ)|`;
4. **Exact `D2` (`HasIntegralMarkedTangents`) classification:**
   `JR.modelStage.HasIntegralMarkedTangents ↔ ∀ τ, ∃ a : 𝓞 M, JR.model.s_upper τ = M.val a * s₀ τ`;
5. **Exact `HasPrimitiveJointAxesAt` classification:**
   `HasPrimitiveJointAxesAt JR ↔ ∀ τ, ∃ u : (𝓞 M)ˣ, JR.model.s_upper τ = M.val u * s₀ τ`;
6. **Exact pointwise `-log Ω_s` formula (assuming ONLY `hAvg`):**
   `avg_ρ log ‖(modelStageReciprocity JR).scale ρ τ‖² = -log (P.bigOmega s) + (2 / [M : ℚ]) * log |Nm_{M/ℚ}(ρ τ)|`! -/
theorem exists_scale_ratio_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s)
    {L : IntermediateField ℚ ℂ} [NumberField L] (hFL : ERH.canonicalCMStageField P s ≤ L)
    {s₀ : P.Φ s → ℂ}
    (hprim₀ : ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s L hFL) s₀) :
    letI : NumberField ↥(JR.model.K ⊔ L) :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup JR.model.K L }
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∃ ρ : P.Φ s → ↥(JR.model.K ⊔ L),
      (∀ τ : P.Φ s, ρ τ ≠ 0) ∧
      (∀ τ : P.Φ s, JR.model.s_upper τ = (JR.model.K ⊔ L).val (ρ τ) * s₀ τ) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ‖ιₚ ((JR.model.K ⊔ L).val (ρ τ))‖ ≤ 1 ↔
          ∀ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ‖ιₚ ((JR.model.K ⊔ L).val (ρ τ))‖ = 1 ↔
          (∀ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
          (∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1)) ∧
      (∀ τ : P.Φ s,
        (1 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
          (1 / (Module.finrank ℚ ↥(JR.model.K ⊔ L) : ℝ)) *
            Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)|) ∧
      (JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ↔
        ∀ τ : P.Φ s, ∃ a : 𝓞 ↥(JR.model.K ⊔ L),
          JR.model.s_upper τ = (JR.model.K ⊔ L).val (algebraMap (𝓞 ↥(JR.model.K ⊔ L)) ↥(JR.model.K ⊔ L) a) * s₀ τ) ∧
      ((∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
              JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range) ↔
        ∀ τ : P.Φ s, ∃ u : (𝓞 ↥(JR.model.K ⊔ L))ˣ,
          JR.model.s_upper τ = (JR.model.K ⊔ L).val (algebraMap (𝓞 ↥(JR.model.K ⊔ L)) ↥(JR.model.K ⊔ L) u) * s₀ τ) ∧
      (ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height →
        ∀ τ : P.Φ s,
          avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ) =
            -Real.log (P.bigOmega s) +
              (2 / (Module.finrank ℚ ↥(JR.model.K ⊔ L) : ℝ)) *
                Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)|) := by
  let M : IntermediateField ℚ ℂ := JR.model.K ⊔ L
  let : NumberField M :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup JR.model.K L }
  let : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
  let G_M := ERH.canonicalCMStageOver P s M (JR.le_modelK.trans le_sup_left)
  have hprimM : ERH.HasPrimitiveMarkedAxes G_M s₀ :=
    hprim₀.of_canonicalCMStageOver_le hFL le_sup_right
  have hs₀_ne : ∀ τ : P.Φ s, s₀ τ ≠ 0 := hasPrimitiveMarkedAxes_ne_zero hprimM
  obtain ⟨V_M, z_M, m_M, hz_M_etale, hz_M_lie, h0_M, hX_deriv⟩ :=
    exists_overStage_originLieChart_xLinearMatrix JR M le_sup_left
  obtain ⟨N_int, hN_eq, hN_det_u, hN_col_prim, -⟩ :=
    hprimM.exists_integral_jacobian_and_unit_det hz_M_etale h0_M
  let N : Matrix (P.Φ s) (P.Φ s) M := N_int.map (algebraMap (𝓞 M) M)
  let X_M : Matrix (P.Φ s) (P.Φ s) M :=
    (xLinearMatrix JR).map (IntermediateField.inclusion (le_sup_left : JR.model.K ≤ M)).toRingHom
  have hN_deriv (v : P.Φ s → ℂ) :
      G_M.chart.coordinateDeriv z_M (fun y ↦ s₀ y.1 * v y.1) = N.map M.val.toRingHom *ᵥ v := by
    funext i
    have hvec : (fun y : P.Φ s × Unit ↦ s₀ y.1 * v y.1) =
        ∑ τ : P.Φ s, v τ • (fun y : P.Φ s × Unit ↦ s₀ y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
      ext ⟨σ, ⟨⟩⟩
      rw [Finset.sum_apply, Finset.sum_eq_single σ
        (fun τ _ hτ ↦ by simp [Ne.symm hτ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [mul_comm]
    change fderiv ℂ (fun w ↦ PointFn.ofSection (z_M i) (of ℂ) (G_M.chart.expMap w).left) 0
      (fun y ↦ s₀ y.1 * v y.1) = _
    rw [hvec, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have h0V : LandsIn (G_M.chart.expMap 0).left V_M := by
      have h0eq : (G_M.chart.expMap 0).left =
          New.Arakelov.complexBase M.val.toRingHom ≫
            (0 : Over.mk (𝟙 (Spec (of (𝓞 M)))) ⟶ G_M.principal.group).left := by
        change (G_M.chart.expMap 0).left =
          ((Over.homMk (New.Arakelov.complexBase M.val.toRingHom) (Category.comp_id _) :
            Over.mk (New.Arakelov.complexBase M.val.toRingHom) ⟶ Over.mk (𝟙 _)) ≫
            (0 : Over.mk (𝟙 _) ⟶ G_M.principal.group)).left
        rw [map_zero, AddMonObj.comp_zero]; rfl
      rw [h0eq]; exact h0_M.comp _
    have hdiff : DifferentiableAt ℂ (fun w ↦ PointFn.ofSection (z_M i) (of ℂ) (G_M.chart.expMap w).left) 0 :=
      ((G_M.chart.holomorphic 0) (PointFn.isRegularOn_ofSection _) h0V).2.differentiableAt
    let v_τ : P.Φ s × Unit → ℂ := fun y ↦ s₀ y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1
    have hline : HasDerivAt (fun c : ℂ ↦ c • v_τ) v_τ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v_τ
    have hd_line : deriv (fun c : ℂ ↦ PointFn.ofSection (z_M i) (of ℂ)
        (G_M.chart.expMap (c • v_τ)).left) 0 =
        fderiv ℂ (fun w ↦ PointFn.ofSection (z_M i) (of ℂ) (G_M.chart.expMap w).left) 0 v_τ := by
      have hcomp := (show HasFDerivAt (fun w ↦ PointFn.ofSection (z_M i) (of ℂ) (G_M.chart.expMap w).left) _
          ((0 : ℂ) • v_τ) by
        simpa only [zero_smul] using hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hline
      exact hcomp.deriv
    have harg (c : ℂ) : c • v_τ = fun y : P.Φ s × Unit ↦
        s₀ y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
      ext y; simp [v_τ, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [harg] at hd_line
    rw [← hd_line]
    have hN_i : M.val (N i τ) = deriv (fun c : ℂ ↦ PointFn.ofSection (z_M i) (of ℂ)
        (G_M.chart.expMap (fun y ↦ s₀ y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1))).left) 0 :=
      hN_eq i τ
    change v τ * deriv (fun c : ℂ ↦ PointFn.ofSection (z_M i) (of ℂ)
        (G_M.chart.expMap (fun y ↦ s₀ y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1))).left) 0 =
      M.val (N i τ) * v τ
    rw [← hN_i, mul_comm]
  let N_inv : Matrix (P.Φ s) (P.Φ s) M := N⁻¹
  have hN_mul_inv : N_inv * N = 1 := Matrix.nonsing_inv_mul N hN_det_u
  have hN_inv_mul : N * N_inv = 1 := Matrix.mul_nonsing_inv N hN_det_u
  let ρ : P.Φ s → M := fun τ ↦ (N_inv * X_M) τ τ
  have hNX_entry (i τ : P.Φ s) :
      M.val ((N_inv * X_M) i τ) = if i = τ then JR.model.s_upper τ / s₀ τ else 0 := by
    have hv_eq : (fun y : P.Φ s × Unit ↦ JR.model.s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) =
        fun y : P.Φ s × Unit ↦ s₀ y.1 * (Pi.single τ (JR.model.s_upper τ / s₀ τ) : P.Φ s → ℂ) y.1 := by
      ext ⟨σ, ⟨⟩⟩
      by_cases hστ : σ = τ
      · subst hστ; simp only [Pi.single_eq_same, mul_one]; exact (mul_div_cancel₀ _ (hs₀_ne σ)).symm
      · simp [hστ]
    have hder_eq : X_M.map M.val.toRingHom *ᵥ Pi.single τ (1 : ℂ) =
        N.map M.val.toRingHom *ᵥ Pi.single τ (JR.model.s_upper τ / s₀ τ) := by
      rw [← hX_deriv (Pi.single τ 1), hv_eq, hN_deriv]
    have hmul_inv := congrArg (fun u ↦ N_inv.map M.val.toRingHom *ᵥ u) hder_eq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
      hN_mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at hmul_inv
    have hi := congrFun hmul_inv i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hρ_val (τ : P.Φ s) : M.val (ρ τ) = JR.model.s_upper τ / s₀ τ := by
    simpa [ρ] using hNX_entry τ τ
  have hρ_mul (τ : P.Φ s) : JR.model.s_upper τ = M.val (ρ τ) * s₀ τ := by
    rw [hρ_val τ, div_mul_cancel₀ _ (hs₀_ne τ)]
  have hX_eq_N_mul_ρ (i τ : P.Φ s) : X_M i τ = N i τ * ρ τ := by
    have hdiag : N_inv * X_M = Matrix.diagonal ρ := by
      ext r c
      change M.val ((N_inv * X_M) r c) = M.val (Matrix.diagonal ρ r c)
      rw [hNX_entry r c]
      by_cases hrc : r = c
      · subst hrc; simp [hρ_val r]
      · simp [hrc]
    have hX_eq : X_M = N * Matrix.diagonal ρ := by
      calc X_M = (1 : Matrix (P.Φ s) (P.Φ s) M) * X_M := (Matrix.one_mul _).symm
        _ = (N * N_inv) * X_M := by rw [hN_inv_mul]
        _ = N * (N_inv * X_M) := Matrix.mul_assoc _ _ _
        _ = N * Matrix.diagonal ρ := by rw [hdiag]
    have h1 := congrFun (congrFun hX_eq i) τ
    simpa [Matrix.mul_diagonal] using h1
  obtain ⟨hdet_X_ne, -⟩ := mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix JR
  have hρ_ne (τ : P.Φ s) : ρ τ ≠ 0 := by
    intro h0
    have hcol0 (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
      apply (IntermediateField.inclusion (le_sup_left : JR.model.K ≤ M)).injective
      change X_M i τ = IntermediateField.inclusion (le_sup_left : JR.model.K ≤ M) 0
      rw [map_zero, hX_eq_N_mul_ρ i τ, h0, mul_zero]
    exact hdet_X_ne (Matrix.det_eq_zero_of_column_eq_zero τ hcol0)
  have hN_int_p (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s) :
      ‖ιₚ (M.val (N i τ))‖ ≤ 1 :=
    norm_ringOfIntegers_le (ιₚ.comp M.val.toRingHom) (N_int i τ)
  have hN_prim_p (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
      ∃ i : P.Φ s, ‖ιₚ (M.val (N i τ))‖ = 1 := by
    obtain ⟨i, hi⟩ := hN_col_prim p τ
    exact ⟨i, by rw [show M.val (N i τ) = _ from hN_eq i τ]; exact hi⟩
  have hX_norm (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s) :
      ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ =
        ‖ιₚ (M.val (N i τ))‖ * ‖ιₚ (M.val (ρ τ))‖ := by
    have hval : ((xLinearMatrix JR i τ : JR.model.K) : ℂ) = M.val (X_M i τ) := rfl
    rw [hval, hX_eq_N_mul_ρ i τ, map_mul, map_mul, norm_mul]
  -- (1) Exact p-adic entry integrality
  have hp_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
      ‖ιₚ (M.val (ρ τ))‖ ≤ 1 ↔ ∀ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1 := by
    constructor
    · intro hρ i
      rw [hX_norm p i τ]
      nlinarith [hN_int_p p i τ, norm_nonneg (ιₚ (M.val (ρ τ)))]
    · intro hall
      obtain ⟨i, hi⟩ := hN_prim_p p τ
      have h1 := hall i
      rw [hX_norm p i τ, hi, one_mul] at h1
      exact h1
  -- (2) Exact p-adic column primitivity
  have hp_unit (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
      ‖ιₚ (M.val (ρ τ))‖ = 1 ↔
        (∀ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
        (∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1) := by
    constructor
    · intro hρ
      refine ⟨(hp_int p τ).1 hρ.le, ?_⟩
      obtain ⟨i, hi⟩ := hN_prim_p p τ
      exact ⟨i, by rw [hX_norm p i τ, hi, hρ, mul_one]⟩
    · rintro ⟨hall, i, hi⟩
      have hle : ‖ιₚ (M.val (ρ τ))‖ ≤ 1 := (hp_int p τ).2 hall
      have hge : 1 ≤ ‖ιₚ (M.val (ρ τ))‖ := by
        rw [hX_norm p i τ] at hi
        nlinarith [hN_int_p p i τ, norm_nonneg (ιₚ (M.val (ρ τ)))]
      exact le_antisymm hle hge
  -- (3) Exact xColumnContentIdeal norm identity
  have hnorm_ideal (τ : P.Φ s) :
      (1 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
        (1 / (Module.finrank ℚ M : ℝ)) * Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)| := by
    let incKM := IntermediateField.inclusion (le_sup_left : JR.model.K ≤ M)
    have hcol_ne : xColumnContentIdeal JR τ ≠ 0 := by
      intro h0
      have hzero_col (i : P.Φ s) : xLinearMatrix JR i τ = 0 := by
        have hle : FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR i τ) ≤ 0 :=
          h0 ▸ Finset.le_sup (f := fun j ↦
            FractionalIdeal.spanSingleton (𝓞 JR.model.K)⁰ (xLinearMatrix JR j τ)) (Finset.mem_univ i)
        exact (FractionalIdeal.mem_zero_iff (𝓞 JR.model.K)⁰).1
          (hle (FractionalIdeal.mem_spanSingleton_self (𝓞 JR.model.K)⁰ _))
      exact hdet_X_ne (Matrix.det_eq_zero_of_column_eq_zero τ hzero_col)
    -- Show `Submodule.span (𝓞 M) (incKM '' xColumnContentIdeal JR τ) = Submodule.span (𝓞 M) {ρ τ}`!
    have hN_top : Ideal.span (Set.range fun i : P.Φ s ↦ N_int i τ) = ⊤ :=
      ideal_span_eq_top_of_forall_padicPlace_exists_norm_eq_one (fun i ↦ N_int i τ) fun p _ _ ↦ by
        obtain ⟨i, hi⟩ := hN_prim_p p τ
        exact ⟨i, hi⟩
    have hsup_K : (xColumnContentIdeal JR τ).coeToSubmodule =
        Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
      coeToSubmodule_finset_sup_spanSingleton_row (fun i : P.Φ s ↦ xLinearMatrix JR i τ)
    have hspan_eq : Submodule.span (𝓞 M) (incKM '' (xColumnContentIdeal JR τ : Set JR.model.K)) =
        Submodule.span (𝓞 M) {ρ τ} := by
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ Submodule.span (𝓞 JR.model.K) (Set.range fun i : P.Φ s ↦ xLinearMatrix JR i τ) :=
          hsup_K ▸ hx
        refine Submodule.span_induction (p := fun x _ ↦
            incKM x ∈ Submodule.span (𝓞 M) {ρ τ}) ?_ ?_ ?_ ?_ hx'
        · rintro _ ⟨i, rfl⟩
          rw [Submodule.mem_span_singleton]
          exact ⟨N_int i τ, by
            change algebraMap (𝓞 M) M (N_int i τ) * ρ τ = X_M i τ
            exact (hX_eq_N_mul_ρ i τ).symm⟩
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu
          have hsm : incKM (r • u) = (ringOfIntegersIncl (le_sup_left : JR.model.K ≤ M) r) • incKM u := by
            change incKM (algebraMap (𝓞 JR.model.K) JR.model.K r * u) =
              algebraMap (𝓞 M) M (ringOfIntegersIncl (le_sup_left : JR.model.K ≤ M) r) * incKM u
            rw [map_mul]; rfl
          rw [hsm]; exact Submodule.smul_mem _ _ hu
      · refine Submodule.span_le.2 ?_
        rintro _ rfl
        have h1_mem : (1 : 𝓞 M) ∈ Ideal.span (Set.range fun i : P.Φ s ↦ N_int i τ) := by
          rw [hN_top]; exact Submodule.mem_top
        have hρ_mem : algebraMap (𝓞 M) M (1 : 𝓞 M) * ρ τ ∈
            Submodule.span (𝓞 M) (incKM '' (xColumnContentIdeal JR τ : Set JR.model.K)) := by
          refine Submodule.span_induction (p := fun a _ ↦
              algebraMap (𝓞 M) M a * ρ τ ∈
                Submodule.span (𝓞 M) (incKM '' (xColumnContentIdeal JR τ : Set JR.model.K)))
            ?_ ?_ ?_ ?_ h1_mem
          · rintro _ ⟨i, rfl⟩
            have heq : algebraMap (𝓞 M) M (N_int i τ) * ρ τ = incKM (xLinearMatrix JR i τ) :=
              (hX_eq_N_mul_ρ i τ).symm
            rw [heq]
            refine Submodule.subset_span ⟨xLinearMatrix JR i τ, ?_, rfl⟩
            change xLinearMatrix JR i τ ∈ (xColumnContentIdeal JR τ).coeToSubmodule
            rw [hsup_K]
            exact Submodule.subset_span ⟨i, rfl⟩
          · rw [map_zero, zero_mul]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv
            rw [map_add, add_mul]; exact Submodule.add_mem _ hu hv
          · intro r u _ hu
            have hsm : algebraMap (𝓞 M) M (r • u) * ρ τ = r • (algebraMap (𝓞 M) M u * ρ τ) := by
              rw [smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]
            rw [hsm]; exact Submodule.smul_mem _ r hu
        rw [map_one, one_mul] at hρ_mem
        exact hρ_mem
    exact (log_absNorm_gen_div_finrank_eq_log_fractionalIdeal_absNorm
      (le_sup_left : JR.model.K ≤ M) hcol_ne (hρ_ne τ) hspan_eq).symm
  -- (4) Exact D2 (`HasIntegralMarkedTangents`) classification
  have hD2_iff : JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ↔
      ∀ τ : P.Φ s, ∃ a : 𝓞 M,
        JR.model.s_upper τ = M.val (algebraMap (𝓞 M) M a) * s₀ τ := by
    rw [hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral JR]
    constructor
    · intro hint τ
      have hρ_int_C : IsIntegral ℤ (M.val (ρ τ)) :=
        New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦
          (hp_int p τ).2 (fun i ↦ hint p i τ)
      have hρ_int : IsIntegral ℤ (ρ τ) :=
        (isIntegral_algHom_iff M.val.toRingHom.toIntAlgHom M.val.injective).1 hρ_int_C
      exact ⟨⟨ρ τ, hρ_int⟩, hρ_mul τ⟩
    · intro h p _ _ i τ
      obtain ⟨a, ha⟩ := h τ
      have hρ_eq : ρ τ = algebraMap (𝓞 M) M a := by
        apply Subtype.ext
        exact mul_right_cancel₀ (hs₀_ne τ) ((hρ_mul τ).symm.trans ha)
      exact (hp_int p τ).1 (hρ_eq ▸ norm_ringOfIntegers_le (ιₚ.comp M.val.toRingHom) a) i
  -- (5) Exact `HasPrimitiveJointAxesAt` classification
  have hprim_iff :
      (∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
              JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range) ↔
        ∀ τ : P.Φ s, ∃ u : (𝓞 M)ˣ,
          JR.model.s_upper τ = M.val (algebraMap (𝓞 M) M u) * s₀ τ := by
    constructor
    · intro h_eig
      have hprim_model : ERH.HasPrimitiveMarkedAxes JR.modelStage JR.model.s_upper :=
        hasPrimitiveMarkedAxes_modelStage_of_hasPrimitiveJointAxesAt JR h_eig
      have hprim_M : ERH.HasPrimitiveMarkedAxes G_M JR.model.s_upper :=
        hprim_model.of_canonicalCMStageOver_le JR.le_modelK (le_sup_left : JR.model.K ≤ M)
      obtain ⟨u, hu⟩ := hprim_M.unique_up_to_unit (hasPrimitiveMarkedAxes_ne_zero hprim_M) hs₀_ne hprimM
      exact fun τ ↦ ⟨u τ, hu τ⟩
    · intro hu
      have hunit_p (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
          ‖ιₚ (M.val (ρ τ))‖ = 1 := by
        obtain ⟨u, hsu⟩ := hu τ
        have hρ_eq : ρ τ = algebraMap (𝓞 M) M (u : 𝓞 M) := by
          apply Subtype.ext
          exact mul_right_cancel₀ (hs₀_ne τ) ((hρ_mul τ).symm.trans hsu)
        have hle : ‖ιₚ (M.val (ρ τ))‖ ≤ 1 :=
          hρ_eq ▸ norm_ringOfIntegers_le (ιₚ.comp M.val.toRingHom) (u : 𝓞 M)
        have hinv : ‖ιₚ (M.val (algebraMap (𝓞 M) M ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M)))‖ ≤ 1 :=
          norm_ringOfIntegers_le (ιₚ.comp M.val.toRingHom) ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M)
        have hmul1 : ‖ιₚ (M.val (ρ τ))‖ * ‖ιₚ (M.val (algebraMap (𝓞 M) M ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M)))‖ = 1 := by
          rw [← norm_mul, ← map_mul, ← map_mul, hρ_eq, ← map_mul, u.mul_inv,
            map_one, map_one, map_one, norm_one]
        nlinarith [norm_nonneg (ιₚ (M.val (ρ τ))), norm_nonneg (ιₚ (M.val (algebraMap (𝓞 M) M ((u⁻¹ : (𝓞 M)ˣ) : 𝓞 M))))]
      exact (h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns JR
        (fun p _ _ i τ ↦ ((hp_unit p τ).1 (hunit_p p τ)).1 i)
        (fun p _ _ τ ↦ ((hp_unit p τ).1 (hunit_p p τ)).2)).2.1
  -- (6) Exact pointwise `-log Ω_s` formula assuming `hAvg`
  refine ⟨ρ, hρ_ne, hρ_mul, hp_int, hp_unit, hnorm_ideal, hD2_iff, hprim_iff, fun hAvg τ ↦ ?_⟩
  rw [jointStageRealization_avg_log_scale_eq_neg_log_bigOmega_add_xColumnContentNorm JR hAvg τ]
  have h2 : (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
        Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
      (2 / (Module.finrank ℚ M : ℝ)) * Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)| := by
    have hL : (2 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
        2 * ((1 / (Module.finrank ℚ JR.model.K : ℝ)) *
          Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ)) := by ring
    have hR : (2 / (Module.finrank ℚ M : ℝ)) * Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)| =
        2 * ((1 / (Module.finrank ℚ M : ℝ)) * Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)|) := by ring
    rw [hL, hR, hnorm_ideal τ]
  rw [h2]

/-- **Direct ONE-SCALE M1 `h_conj_yz` constructor from `ERH.HasPrimitiveMarkedAxes JR.modelStage`
(ZERO `h_const`, ZERO rescaling!):** -/
theorem conj_yz_of_jointStageRealization_of_hasPrimitiveMarkedAxes_modelStage
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hprim : ∀ s : ℕ, s₁ ≤ s →
      ERH.HasPrimitiveMarkedAxes (JR s).modelStage (JR s).model.s_upper) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦
    hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_modelStage (JR s) (hprim s hs)

/-- **Direct ONE-SCALE M1 `h_conj_yz` constructor from `ERH.HasPrimitiveMarkedAxes JR.chartStage`
(matches `carbon-8`'s `JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes` verbatim!):** -/
theorem conj_yz_of_jointStageRealization_of_hasPrimitiveMarkedAxes_chartStage
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (hprim : ∀ s : ℕ, s₁ ≤ s →
      ERH.HasPrimitiveMarkedAxes (JR s).chartStage (JR s).model.s_upper) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦
    hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_chartStage (JR s) (hprim s hs)

/-- **End-to-end ONE-SCALE M1 `ERH.HasOneSidedConjugateDatum` discharge from `hAvg` +
`ERH.HasPrimitiveMarkedAxes (JR s).modelStage (JR s).model.s_upper` (ZERO `h_const`, ZERO rescaling!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_hasPrimitiveMarkedAxes_modelStage
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (hprim : ∀ s : ℕ, s₁ ≤ s →
      ERH.HasPrimitiveMarkedAxes (JR s).modelStage (JR s).model.s_upper) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P JR hAvg (s₁ := s₁)
    fun s hs ↦ hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_modelStage (JR s) (hprim s hs)

/-- **End-to-end ONE-SCALE M1 `ERH.HasOneSidedConjugateDatum` discharge from `hAvg` +
`ERH.HasPrimitiveMarkedAxes (JR s).chartStage (JR s).model.s_upper` (matches `carbon-8`'s
`JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes` verbatim!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_hasPrimitiveMarkedAxes_chartStage
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (hprim : ∀ s : ℕ, s₁ ≤ s →
      ERH.HasPrimitiveMarkedAxes (JR s).chartStage (JR s).model.s_upper) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P JR hAvg (s₁ := s₁)
    fun s hs ↦ hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes_chartStage (JR s) (hprim s hs)

/-- **Direct ONE-SCALE M1 `h_conj_yz` constructor when `(JR s).model.s_upper` agrees up to global
units `(𝓞 (JR.model.K ⊔ L))ˣ` with ANY reference primitive scale `s₀` on
`ERH.canonicalCMStageOver P s L hFL` (ZERO `h_const`, ZERO rescaling!):** -/
theorem conj_yz_of_jointStageRealization_of_unit_mul_primitiveScale
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_unit : ∀ s : ℕ, s₁ ≤ s →
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
        (hFL : ERH.canonicalCMStageField P s ≤ L) (s₀ : P.Φ s → ℂ),
        ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s L hFL) s₀ ∧
        letI : NumberField ↥((JR s).model.K ⊔ L) :=
          { to_finiteDimensional := IntermediateField.finiteDimensional_sup (JR s).model.K L }
        ∀ τ : P.Φ s, ∃ u : (𝓞 ↥((JR s).model.K ⊔ L))ˣ,
          (JR s).model.s_upper τ =
            ((JR s).model.K ⊔ L).val
              (algebraMap (𝓞 ↥((JR s).model.K ⊔ L)) ↥((JR s).model.K ⊔ L) u) * s₀ τ) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_primitiveAxes P JR (s₁ := s₁) fun s hs ↦ by
    obtain ⟨L, _, hFL, s₀, hprim₀, hu⟩ := h_unit s hs
    obtain ⟨-, -, -, -, -, -, -, hprim_iff, -⟩ :=
      exists_scale_ratio_of_hasPrimitiveMarkedAxes (JR s) hFL hprim₀
    exact hprim_iff.2 hu

/-- **End-to-end ONE-SCALE M1 `ERH.HasOneSidedConjugateDatum` discharge when `(JR s).model.s_upper`
agrees up to global units `(𝓞 (JR.model.K ⊔ L))ˣ` with ANY reference primitive scale `s₀` (ZERO
`h_const`, ZERO rescaling!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_unit_mul_primitiveScale
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_unit : ∀ s : ℕ, s₁ ≤ s →
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
        (hFL : ERH.canonicalCMStageField P s ≤ L) (s₀ : P.Φ s → ℂ),
        ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s L hFL) s₀ ∧
        letI : NumberField ↥((JR s).model.K ⊔ L) :=
          { to_finiteDimensional := IntermediateField.finiteDimensional_sup (JR s).model.K L }
        ∀ τ : P.Φ s, ∃ u : (𝓞 ↥((JR s).model.K ⊔ L))ˣ,
          (JR s).model.s_upper τ =
            ((JR s).model.K ⊔ L).val
              (algebraMap (𝓞 ↥((JR s).model.K ⊔ L)) ↥((JR s).model.K ⊔ L) u) * s₀ τ) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P JR hAvg (s₁ := s₁)
    fun s hs ↦ by
      obtain ⟨L, _, hFL, s₀, hprim₀, hu⟩ := h_unit s hs
      obtain ⟨-, -, -, -, -, -, -, hprim_iff, -⟩ :=
        exists_scale_ratio_of_hasPrimitiveMarkedAxes (JR s) hFL hprim₀
      exact hprim_iff.2 hu

/-- **PARAMETER-FREE CANONICAL `ONE SCALE` COMPARISON AGAINST `carbon-8`'S LANDED
`ERH.primitiveMarkedAxesField` / `ERH.primitiveMarkedAxesScale` (`StageMarkedTangentDescent.lean`):**
for ANY `JR : ERH.JointStageRealization P s`, compares `JR.model.s_upper` directly to the canonical
primitive scale `s₀ := ERH.primitiveMarkedAxesScale P s (ERH.primitiveMarkedAxesField P s) le_rfl`
over `M := JR.model.K ⊔ ERH.primitiveMarkedAxesField P s`, yielding the unique nonzero ratio
`ρ : P.Φ s → M` with exact `p`-adic norm integrality/primitivity, exact `xColumnContentIdeal` norm,
exact `D2` (`HasIntegralMarkedTangents`) ↔ `ρ τ ∈ 𝓞 M`, exact `HasPrimitiveJointAxesAt JR` ↔
`ρ τ ∈ (𝓞 M)ˣ`, and (assuming `hAvg`) exact pointwise
`avg_ρ log ‖(modelStageReciprocity JR).scale ρ τ‖² = -log (P.bigOmega s) + (2 / [M : ℚ]) * log |Nm_{M/ℚ}(ρ τ)|`! -/
theorem exists_canonicalPrimitiveScaleRatio
    {P : Parameters k} {s : ℕ} (JR : ERH.JointStageRealization P s) :
    let L := ERH.primitiveMarkedAxesField P s
    let s₀ := ERH.primitiveMarkedAxesScale P s L le_rfl
    letI : NumberField ↥(JR.model.K ⊔ L) :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup JR.model.K L }
    letI : NumberField (modelStageReciprocity JR).field := (modelStageReciprocity JR).numberField
    ∃ ρ : P.Φ s → ↥(JR.model.K ⊔ L),
      (∀ τ : P.Φ s, ρ τ ≠ 0) ∧
      (∀ τ : P.Φ s, JR.model.s_upper τ = (JR.model.K ⊔ L).val (ρ τ) * s₀ τ) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ‖ιₚ ((JR.model.K ⊔ L).val (ρ τ))‖ ≤ 1 ↔
          ∀ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ‖ιₚ ((JR.model.K ⊔ L).val (ρ τ))‖ = 1 ↔
          (∀ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ ≤ 1) ∧
          (∃ i : P.Φ s, ‖ιₚ ((xLinearMatrix JR i τ : JR.model.K) : ℂ)‖ = 1)) ∧
      (∀ τ : P.Φ s,
        (1 / (Module.finrank ℚ JR.model.K : ℝ)) *
            Real.log (FractionalIdeal.absNorm (xColumnContentIdeal JR τ) : ℝ) =
          (1 / (Module.finrank ℚ ↥(JR.model.K ⊔ L) : ℝ)) *
            Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)|) ∧
      (JR.modelStage.HasIntegralMarkedTangents (T := JR.model) ↔
        ∀ τ : P.Φ s, ∃ a : 𝓞 ↥(JR.model.K ⊔ L),
          JR.model.s_upper τ =
            (JR.model.K ⊔ L).val (algebraMap (𝓞 ↥(JR.model.K ⊔ L)) ↥(JR.model.K ⊔ L) a) * s₀ τ) ∧
      ((∀ (τ : P.Φ s) (y : (modelStageReciprocity JR).field),
          Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := JR.model)
              JR.modelStage JR.modelStage_powers JR.hvac_modelStage ↔
            y ∈ (algebraMap (𝓞 (modelStageReciprocity JR).field)
              (modelStageReciprocity JR).field).range) ↔
        ∀ τ : P.Φ s, ∃ u : (𝓞 ↥(JR.model.K ⊔ L))ˣ,
          JR.model.s_upper τ =
            (JR.model.K ⊔ L).val (algebraMap (𝓞 ↥(JR.model.K ⊔ L)) ↥(JR.model.K ⊔ L) u) * s₀ τ) ∧
      (ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height →
        ∀ τ : P.Φ s,
          avgOverComplexEmbs (modelStageReciprocity JR).field (fun emb ↦ modelStageLogScale JR emb τ) =
            -Real.log (P.bigOmega s) +
              (2 / (Module.finrank ℚ ↥(JR.model.K ⊔ L) : ℝ)) *
                Real.log |(Algebra.norm ℚ (ρ τ) : ℝ)|) :=
  exists_scale_ratio_of_hasPrimitiveMarkedAxes JR (ERH.le_primitiveMarkedAxesField P s)
    (ERH.primitiveMarkedAxesScale_isPrimitive P s (ERH.primitiveMarkedAxesField P s) le_rfl)

/-- **Direct ONE-SCALE M1 `h_conj_yz` constructor when `(JR s).model.s_upper` equals `carbon-8`'s
canonical `ERH.primitiveMarkedAxesScale` (ZERO `h_conj_axes`, ZERO `h_const`, ZERO rescaling!):** -/
theorem conj_yz_of_jointStageRealization_of_s_upper_eq_primitiveMarkedAxesScale
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    {s₁ : ℕ}
    (h_eq : ∀ s : ℕ, s₁ ≤ s →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
        (hLK : ERH.primitiveMarkedAxesField P s ≤ K),
        (JR s).model.s_upper = ERH.primitiveMarkedAxesScale P s K hLK) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (JR s).model.s_upper (F s) (μ_emb s)) :=
  conj_yz_of_jointStageRealization_of_unit_mul_primitiveScale P JR (s₁ := s₁) fun s hs ↦ by
    obtain ⟨K, _, hLK, hsu⟩ := h_eq s hs
    let : NumberField ↥((JR s).model.K ⊔ K) :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup (JR s).model.K K }
    refine ⟨K, inferInstance, (ERH.le_primitiveMarkedAxesField P s).trans hLK,
      ERH.primitiveMarkedAxesScale P s K hLK,
      ERH.primitiveMarkedAxesScale_isPrimitive P s K hLK, fun τ ↦ ⟨1, ?_⟩⟩
    rw [hsu, Units.val_one, map_one, map_one, one_mul]

/-- **End-to-end ONE-SCALE M1 `ERH.HasOneSidedConjugateDatum` discharge when `(JR s).model.s_upper`
equals `carbon-8`'s canonical `ERH.primitiveMarkedAxesScale` (ZERO `h_conj_axes`, ZERO `h_const`,
ZERO rescaling!):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_s_upper_eq_primitiveMarkedAxesScale
    (P : Parameters k)
    (JR : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_eq : ∀ s : ℕ, s₁ ≤ s →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
        (hLK : ERH.primitiveMarkedAxesField P s ≤ K),
        (JR s).model.s_upper = ERH.primitiveMarkedAxesScale P s K hLK) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (JR s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_of_unit_mul_primitiveScale P JR hAvg
    (s₁ := s₁) fun s hs ↦ by
      obtain ⟨K, _, hLK, hsu⟩ := h_eq s hs
      let : NumberField ↥((JR s).model.K ⊔ K) :=
        { to_finiteDimensional := IntermediateField.finiteDimensional_sup (JR s).model.K K }
      refine ⟨K, inferInstance, (ERH.le_primitiveMarkedAxesField P s).trans hLK,
        ERH.primitiveMarkedAxesScale P s K hLK,
        ERH.primitiveMarkedAxesScale_isPrimitive P s K hLK, fun τ ↦ ⟨1, ?_⟩⟩
      rw [hsu, Units.val_one, map_one, map_one, one_mul]

end OneScalePrimitiveUniqueness

end ERH.MarkedScaledRowConstancy

end
