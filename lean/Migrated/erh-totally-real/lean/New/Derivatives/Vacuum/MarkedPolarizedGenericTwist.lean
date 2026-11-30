import Lib.CM.Colmez.PrimitiveChart
import New.Derivatives.Vacuum.ComplexFibreHeight
import New.Derivatives.Vacuum.MarkedCoefficientEmbeddings
import New.Derivatives.Vacuum.MarkedPolarizedAverage
import New.Derivatives.Vacuum.MarkedScaleEquivariance

/-!
# Generic-fibre polarized CM twists → `MarkedPolarizedAverage` (`homTangent` & `hμ_const`)

Connects `carbon-5`'s algebraic generic-fibre eigenline-unit engine
(`MarkedScaleEquivariance.exists_unit_genTangentEquiv_single_of_diagonal_primitive` +
`GenericFibreHeight.fderiv_chart_genPush_eq_mulVec`) directly into `erh-23`'s polarized tangent
average (`MarkedPolarizedAverage.avg_log_scale_sub_of_polarizedHom`), eliminating ALL of:

* the embedding-wise quantifier `∀ emb : L →ₐ[ℚ] ℂ, ∃ f, ...` on complex fibres,
* the analytic uniformization-intertwining hypothesis `h_inter` / `R_emb` of `MarkedScaleEquivariance`,
* the `homTangent` computation `(S.reciprocityPeriods ...).val.homTangent η' f (Pi.single i₁ 1) = Pi.single i₂ (emb a)`, and
* the norm-one algebraic scalar hypothesis `∃ a : L, a ≠ 0 ∧ |Nm_{L/ℚ}(a)|² = 1`!

Given ONE single `q = 1` polarized `g`-twisted generic-fibre comparison `(X, p_X, q_X)` over a
number field `L ≥ TM.K` (with `α : L ≃ₐ[ℚ] L` matching `α (cmEmb i₁ b) = cmEmb i₂ (g b)`),
we prove:

1. `primitive_eigenline_baseChange_of_ext`: `h_eig` on `S.principal.group` over `TM.K`
   automatically propagates to `A_L` over `L` (`PrimitiveChart.single_mem_lieLattice_baseChange_iff`).
2. `exists_polarizedHom_rows_of_genericFibre_cmTwist`: constructs the integral unit `a ∈ (𝓞 L)ˣ`
   (`|Nm_{L/ℚ}(a)|² = 1`) AND, for every `emb : L →ₐ[ℚ] ℂ`, the additive polarized isomorphism
   `f_emb : M_η ⟶ M_{η'}` satisfying `homTangent η' f_emb (Pi.single i₁ 1) = Pi.single i₂ (emb a)`.
3. `avg_log_scale_eq_of_genericFibre_polarized_cmTwist`: deduces
   `avgOverComplexEmbs TM.K (log ‖scale · i₂‖²) = avgOverComplexEmbs TM.K (log ‖scale · i₁‖²)`
   directly via `MarkedPolarizedAverage.avg_log_scale_sub_of_polarizedHom`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Arakelov
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory

namespace ERH.MarkedPolarizedGenericTwist

/-! ## §1. General group-base-change pasting and additive uniqueness -/

section BaseChangeHelpers

/-- Composition of two `ℤ`-linear group base changes along `b₁ ≫ b₂`. -/
private theorem isGroupBaseChange_comp_int {S₀ S₁ S₂ : Scheme.{0}}
    {b₁ : S₂ ⟶ S₁} {b₂ : S₁ ⟶ S₀}
    {A₀ : Over S₀} [AddObj A₀] {A₁ : Over S₁} [AddObj A₁] {A₂ : Over S₂} [AddObj A₂]
    {p₁ : (Over.map b₁).obj A₂ ⟶ A₁} {p₂ : (Over.map b₂).obj A₁ ⟶ A₀}
    (h₁ : IsGroupBaseChange (R := ℤ) b₁ p₁) (h₂ : IsGroupBaseChange (R := ℤ) b₂ p₂)
    (p₁₂ : (Over.map (b₁ ≫ b₂)).obj A₂ ⟶ A₀) (hp₁₂ : p₁₂.left = p₁.left ≫ p₂.left) :
    IsGroupBaseChange (R := ℤ) (b₁ ≫ b₂) p₁₂ := by
  refine ⟨?_, fun {U} ↦ ?_⟩
  · rw [hp₁₂]
    exact h₁.isPullback.paste_horiz h₂.isPullback
  · obtain ⟨h₁_add, -⟩ := h₁.linear (U := U)
    obtain ⟨h₂_add, -⟩ := h₂.linear (U := (Over.map b₁).obj U)
    have h_add (x y : U ⟶ A₂) :
        (Over.map (b₁ ≫ b₂)).map (x + y) ≫ p₁₂ =
          (Over.map (b₁ ≫ b₂)).map x ≫ p₁₂ + (Over.map (b₁ ≫ b₂)).map y ≫ p₁₂ := by
      have hstep (z : U ⟶ A₂) :
          (Over.map (b₁ ≫ b₂)).map z ≫ p₁₂ =
            (Over.map b₂).map ((Over.map b₁).map z ≫ p₁) ≫ p₂ := by
        apply Over.OverMorphism.ext
        simp [hp₁₂, Category.assoc]
      rw [hstep (x + y), hstep x, hstep y, h₁_add x y, h₂_add]
      rfl
    exact (AddMonoidHom.mk' (fun x : U ⟶ A₂ ↦ (Over.map (b₁ ≫ b₂)).map x ≫ p₁₂)
      h_add).toIntLinearMap.isLinear

/-- Transport a `ℤ`-linear group base change along an equality of base morphisms `b = b'`. -/
private theorem isGroupBaseChange_eq_base_int {S S' : Scheme.{0}} {b b' : S' ⟶ S} (hb : b = b')
    {A : Over S} [AddObj A] {X : Over S'} [AddObj X]
    {p : (Over.map b).obj X ⟶ A} (h : IsGroupBaseChange (R := ℤ) b p)
    (p' : (Over.map b').obj X ⟶ A) (hp' : p'.left = p.left) :
    IsGroupBaseChange (R := ℤ) b' p' := by
  subst hb
  have heq : p' = p := Over.OverMorphism.ext hp'
  rwa [heq]

/-- Any two `ℤ`-linear group base changes of `A` along the same base morphism `b : S' ⟶ S`
are canonically additively isomorphic, compatibly with their projections to `A`. -/
private theorem exists_additive_iso_of_isGroupBaseChange_int {S S' : Scheme.{0}} {b : S' ⟶ S}
    {A : Over S} [AddObj A] {X Y : Over S'} [AddObj X] [AddObj Y]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ A}
    (hp : IsGroupBaseChange (R := ℤ) b p) (hq : IsGroupBaseChange (R := ℤ) b q) :
    ∃ e : X ≅ Y, IsAdditive e.hom ∧ e.hom.left ≫ q.left = p.left := by
  let v : X ⟶ Y := hq.pointEquiv.symm (hp.pointEquiv (𝟙 X))
  have hv_eq : (Over.map b).map v ≫ q = p := by
    have h := hq.pointEquiv.apply_symm_apply (hp.pointEquiv (𝟙 X))
    rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
      CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  have hv_left : v.left ≫ q.left = p.left := congrArg CommaMorphism.left hv_eq
  have hv_nat {U : Over S'} (x : U ⟶ X) :
      hq.pointEquiv (x ≫ v) = hp.pointEquiv x := by
    apply Over.OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, Category.assoc] using congrArg (x.left ≫ ·) hv_left
  let w : Y ⟶ X := hp.pointEquiv.symm (hq.pointEquiv (𝟙 Y))
  have hw_eq : (Over.map b).map w ≫ p = q := by
    have h := hp.pointEquiv.apply_symm_apply (hq.pointEquiv (𝟙 Y))
    rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
      CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  have hw_left : w.left ≫ p.left = q.left := congrArg CommaMorphism.left hw_eq
  have hvw : v ≫ w = 𝟙 X := by
    apply Over.OverMorphism.ext
    apply hp.isPullback.hom_ext
    · simp [Category.assoc, hw_left, hv_left]
    · simp [Over.w]
  have hwv : w ≫ v = 𝟙 Y := by
    apply Over.OverMorphism.ext
    apply hq.isPullback.hom_ext
    · simp [Category.assoc, hv_left, hw_left]
    · simp [Over.w]
  have hv_add_pt {U : Over S'} (x y : U ⟶ X) : (x + y) ≫ v = x ≫ v + y ≫ v := by
    apply hq.pointEquiv.injective
    rw [hv_nat (x + y), map_add, map_add, hv_nat x, hv_nat y]
  have hv_zero_pt {U : Over S'} : (0 : U ⟶ X) ≫ v = 0 := by
    apply hq.pointEquiv.injective
    rw [hv_nat 0, map_zero, map_zero]
  have hv_add : IsAdditive v := by
    refine ⟨?_, ?_⟩
    · simpa [Hom.zero_def] using hv_zero_pt (U := 𝟙_ (Over S'))
    · have h := hv_add_pt (U := X ⊗ X)
        (CartesianMonoidalCategory.fst X X) (CartesianMonoidalCategory.snd X X)
      simpa [Hom.add_def, Category.assoc, CartesianMonoidalCategory.lift_map] using h
  exact ⟨⟨v, w, hvw, hwv⟩, hv_add, hv_left⟩

/-- Pure base-change construction of the complex-fibre additive isomorphisms `e₁ : M_η ≅ X_ℂ` and
`e₂ : X_ℂ ≅ M_{η'}` together with the `X_ℂ → B_L` group base change. Extracted to keep the local
typeclass context small. -/
theorem exists_complexFibre_isos_of_genericFibre
    {S_K S_L S_gen : Scheme.{0}}
    {b_ext : S_L ⟶ S_K} {b_bc : S_L ⟶ S_L} {b_gen : S_gen ⟶ S_L} {b_emb : Spec (of ℂ) ⟶ S_gen}
    {b_η b_η' : Spec (of ℂ) ⟶ S_K} {b_B : Spec (of ℂ) ⟶ S_L}
    (hb_p : b_emb ≫ b_gen ≫ b_bc ≫ b_ext = b_η)
    (hb_q : b_emb ≫ b_gen ≫ b_ext = b_η')
    (hb_B : b_emb ≫ b_gen = b_B)
    {G : Over S_K} [AddObj G]
    {A_L B_L : Over S_L} [AddObj A_L] [AddObj B_L]
    {X : Over S_gen} [AddObj X]
    {p_ext : (Over.map b_ext).obj A_L ⟶ G}
    {p_bc : (Over.map b_bc).obj B_L ⟶ A_L}
    {p_X : (Over.map b_gen).obj X ⟶ B_L}
    {q_X : (Over.map b_gen).obj X ⟶ A_L}
    (hp_ext : IsGroupBaseChange (R := ℤ) b_ext p_ext)
    (hp_bc : IsGroupBaseChange (R := ℤ) b_bc p_bc)
    (hp_X : IsGroupBaseChange (R := ℤ) b_gen p_X)
    (hq_X : IsGroupBaseChange (R := ℤ) b_gen q_X) :
    let X_ℂ := (Over.pullback b_emb).obj X
    let c_X := (Over.mapPullbackAdj b_emb).counit.app X
    ∃ (e₁ : (Over.pullback b_η).obj G ≅ X_ℂ)
      (e₂ : X_ℂ ≅ (Over.pullback b_η').obj G)
      (hX_to_B : ComplexPoint X_ℂ →+ (Over.mk b_B ⟶ B_L)),
      IsAdditive e₁.hom ∧ IsAdditive e₂.hom ∧
      e₁.hom.left ≫ c_X.left ≫ p_X.left ≫ p_bc.left ≫ p_ext.left =
        ((Over.mapPullbackAdj b_η).counit.app G).left ∧
      e₂.hom.left ≫ ((Over.mapPullbackAdj b_η').counit.app G).left =
        c_X.left ≫ q_X.left ≫ p_ext.left ∧
      ∀ y : ComplexPoint X_ℂ, (hX_to_B y).left = y.left ≫ c_X.left ≫ p_X.left := by
  intro X_ℂ c_X
  let : ModuleObj ℤ X := New.instModuleObjInt
  let : ModuleObj ℤ G := New.instModuleObjInt
  let : ModuleObj ℤ B_L := New.instModuleObjInt
  have hc_X := IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ) b_emb (A := X))
  have hc_η := IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ) b_η (A := G))
  have hc_η' := IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ) b_η' (A := G))
  have hw_cX : c_X.left ≫ X.hom = X_ℂ.hom ≫ b_emb := Over.w c_X
  let p_be : (Over.map (b_bc ≫ b_ext)).obj B_L ⟶ G :=
    Over.homMk (p_bc.left ≫ p_ext.left) (by
      change (p_bc.left ≫ p_ext.left) ≫ G.hom = B_L.hom ≫ b_bc ≫ b_ext
      rw [Category.assoc, Over.w p_ext]
      change p_bc.left ≫ A_L.hom ≫ b_ext = _
      rw [← Category.assoc, Over.w p_bc]
      exact Category.assoc B_L.hom b_bc b_ext)
  have h_be := isGroupBaseChange_comp_int hp_bc hp_ext p_be rfl
  let p_Xbe : (Over.map (b_gen ≫ b_bc ≫ b_ext)).obj X ⟶ G :=
    Over.homMk (p_X.left ≫ p_be.left) (by
      change (p_X.left ≫ p_be.left) ≫ G.hom = X.hom ≫ b_gen ≫ b_bc ≫ b_ext
      rw [Category.assoc, Over.w p_be]
      change p_X.left ≫ B_L.hom ≫ b_bc ≫ b_ext = _
      rw [← Category.assoc, Over.w p_X]
      exact Category.assoc X.hom b_gen (b_bc ≫ b_ext))
  have h_Xbe := isGroupBaseChange_comp_int hp_X h_be p_Xbe rfl
  let p_tot_raw : (Over.map (b_emb ≫ b_gen ≫ b_bc ≫ b_ext)).obj X_ℂ ⟶ G :=
    Over.homMk (c_X.left ≫ p_Xbe.left) (by
      change (c_X.left ≫ p_Xbe.left) ≫ G.hom = X_ℂ.hom ≫ b_emb ≫ b_gen ≫ b_bc ≫ b_ext
      rw [Category.assoc, Over.w p_Xbe]
      change c_X.left ≫ X.hom ≫ b_gen ≫ b_bc ≫ b_ext = _
      rw [← Category.assoc, hw_cX]
      exact Category.assoc X_ℂ.hom b_emb (b_gen ≫ b_bc ≫ b_ext))
  have h_tot_p := isGroupBaseChange_comp_int hc_X h_Xbe p_tot_raw rfl
  let p_η : (Over.map b_η).obj X_ℂ ⟶ G := Over.homMk p_tot_raw.left (hb_p ▸ Over.w p_tot_raw)
  have hp_η := isGroupBaseChange_eq_base_int hb_p h_tot_p p_η rfl
  let q_Xe : (Over.map (b_gen ≫ b_ext)).obj X ⟶ G :=
    Over.homMk (q_X.left ≫ p_ext.left) (by
      change (q_X.left ≫ p_ext.left) ≫ G.hom = X.hom ≫ b_gen ≫ b_ext
      rw [Category.assoc, Over.w p_ext]
      change q_X.left ≫ A_L.hom ≫ b_ext = _
      rw [← Category.assoc, Over.w q_X]
      exact Category.assoc X.hom b_gen b_ext)
  have h_Xe := isGroupBaseChange_comp_int hq_X hp_ext q_Xe rfl
  let q_tot_raw : (Over.map (b_emb ≫ b_gen ≫ b_ext)).obj X_ℂ ⟶ G :=
    Over.homMk (c_X.left ≫ q_Xe.left) (by
      change (c_X.left ≫ q_Xe.left) ≫ G.hom = X_ℂ.hom ≫ b_emb ≫ b_gen ≫ b_ext
      rw [Category.assoc, Over.w q_Xe]
      change c_X.left ≫ X.hom ≫ b_gen ≫ b_ext = _
      rw [← Category.assoc, hw_cX]
      exact Category.assoc X_ℂ.hom b_emb (b_gen ≫ b_ext))
  have h_tot_q := isGroupBaseChange_comp_int hc_X h_Xe q_tot_raw rfl
  let q_η' : (Over.map b_η').obj X_ℂ ⟶ G := Over.homMk q_tot_raw.left (hb_q ▸ Over.w q_tot_raw)
  have hq_η' := isGroupBaseChange_eq_base_int hb_q h_tot_q q_η' rfl
  let p_XB_raw : (Over.map (b_emb ≫ b_gen)).obj X_ℂ ⟶ B_L :=
    Over.homMk (c_X.left ≫ p_X.left) (by
      change (c_X.left ≫ p_X.left) ≫ B_L.hom = X_ℂ.hom ≫ b_emb ≫ b_gen
      rw [Category.assoc, Over.w p_X]
      change c_X.left ≫ X.hom ≫ b_gen = _
      rw [← Category.assoc, hw_cX]
      exact Category.assoc X_ℂ.hom b_emb b_gen)
  have h_XB_raw := isGroupBaseChange_comp_int hc_X hp_X p_XB_raw rfl
  let p_XB : (Over.map b_B).obj X_ℂ ⟶ B_L := Over.homMk p_XB_raw.left (hb_B ▸ Over.w p_XB_raw)
  have hp_XB := isGroupBaseChange_eq_base_int hb_B h_XB_raw p_XB rfl
  obtain ⟨e₁, he₁_add, he₁_left⟩ := exists_additive_iso_of_isGroupBaseChange_int hc_η hp_η
  obtain ⟨e₂, he₂_add, he₂_left⟩ := exists_additive_iso_of_isGroupBaseChange_int hq_η' hc_η'
  let : ModuleObj ℤ X_ℂ := New.instModuleObjInt
  let uIso : Over.mk b_B ≅ (Over.map b_B).obj (𝟙_ (Over (Spec (of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let hX_to_B : ComplexPoint X_ℂ →+ (Over.mk b_B ⟶ B_L) :=
    AddMonoidHom.mk' (fun y ↦ uIso.hom ≫ hp_XB.pointEquiv y)
      (fun y₁ y₂ ↦ by rw [map_add, comp_add])
  refine ⟨e₁, e₂, hX_to_B, he₁_add, he₂_add, he₁_left, he₂_left, fun y ↦ ?_⟩
  simp [hX_to_B, uIso, IsGroupBaseChange.pointEquiv_apply, p_XB, p_XB_raw]

/-- Propagates integral eigenline primitivity `h_eig` from `A / Spec (𝓞 K)` to its base change
`A_L / Spec (𝓞 L)` along `K ≤ L` (`PrimitiveChart.single_mem_lieLattice_baseChange_iff`). -/
theorem primitive_eigenline_baseChange_of_ext
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] (extK : K ≤ L)
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A_L : Over (Spec (of (𝓞 L)))} [AddObj A_L]
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A_L]
    {p : (Over.map (letI := (IntermediateField.inclusion extK).toAlgebra; intBase K L)).obj A_L ⟶ A}
    (hp : letI := (IntermediateField.inclusion extK).toAlgebra
      IsGroupBaseChange (intBase K L) (R := O) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (i : ι)
    (h_eig : ∀ y : K, Pi.single i y ∈ lieLattice A z ↔ y ∈ (algebraMap (𝓞 K) K).range)
    (c : L) :
    c • Pi.single i (1 : L) ∈ lieLattice A_L (pullChart p z) ↔ IsIntegral ℤ c := by
  let : Algebra K L := (IntermediateField.inclusion extK).toAlgebra
  have hsingle : c • Pi.single i (1 : L) = Pi.single (M := fun _ : ι ↦ L) i c := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hsingle, single_mem_lieLattice_baseChange_iff hp hsm hz i c]
  have hset : {y : K | Pi.single i y ∈ lieLattice A z} = (algebraMap (𝓞 K) K).range :=
    Set.ext h_eig
  rw [hset]
  constructor
  · intro hc
    refine Submodule.span_induction
      (p := fun x _ ↦ IsIntegral ℤ x) ?_ isIntegral_zero (fun _ _ _ _ hx hy ↦ hx.add hy)
      (fun r x _ hx ↦ ?_) hc
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact IsIntegral.map (IntermediateField.inclusion extK) y.2
    · change IsIntegral ℤ ((r : L) * x)
      exact r.2.mul hx
  · intro hc
    have h1 : (1 : L) ∈ algebraMap K L '' (algebraMap (𝓞 K) K).range :=
      ⟨1, ⟨1, map_one _⟩, map_one _⟩
    have hmem : (⟨c, hc⟩ : 𝓞 L) • (1 : L) ∈
        Submodule.span (𝓞 L) (algebraMap K L '' (algebraMap (𝓞 K) K).range) :=
      Submodule.smul_mem _ (⟨c, hc⟩ : 𝓞 L) (Submodule.subset_span h1)
    have hce : (⟨c, hc⟩ : 𝓞 L) • (1 : L) = c := mul_one c
    rwa [hce] at hmem

end BaseChangeHelpers

/-! ## §2. Generic-fibre polarized CM twist → `MarkedPolarizedAverage` -/

section GenericPolarizedTwist

lemma complexBase_comp_ext_eq
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (extK : K ≤ L) (emb : L →ₐ[ℚ] ℂ) :
    let : Algebra K L := (IntermediateField.inclusion extK).toAlgebra
    specMap emb.toRingHom ≫ genericBase L ≫ intBase K L =
      Arakelov.complexBase (emb.comp (IntermediateField.inclusion extK)).toRingHom := by
  let : Algebra K L := (IntermediateField.inclusion extK).toAlgebra
  change Spec.map (ofHom emb.toRingHom) ≫
      Spec.map (ofHom (algebraMap (𝓞 L) L)) ≫
        Spec.map (ofHom (ringOfIntegersMap (algebraMap K L))) =
    Spec.map (ofHom (((emb.comp (IntermediateField.inclusion extK)).toRingHom).comp
      (algebraMap (𝓞 K) K)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x
  rfl

lemma complexBase_comp_alpha_ext_eq
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (extK : K ≤ L) (α : L ≃ₐ[ℚ] L) (emb : L →ₐ[ℚ] ℂ) :
    let : Algebra K L := (IntermediateField.inclusion extK).toAlgebra
    specMap emb.toRingHom ≫ genericBase L ≫ intBaseOfRingHom α.toRingHom ≫ intBase K L =
      Arakelov.complexBase ((emb.comp α.toAlgHom).comp (IntermediateField.inclusion extK)).toRingHom := by
  let : Algebra K L := (IntermediateField.inclusion extK).toAlgebra
  change Spec.map (ofHom emb.toRingHom) ≫
      Spec.map (ofHom (algebraMap (𝓞 L) L)) ≫
        Spec.map (ofHom (ringOfIntegersMap α.toRingHom)) ≫
          Spec.map (ofHom (ringOfIntegersMap (algebraMap K L))) =
    Spec.map (ofHom ((((emb.comp α.toAlgHom).comp (IntermediateField.inclusion extK)).toRingHom).comp
      (algebraMap (𝓞 K) K)))
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x
  rfl

/-- **Main generic-fibre polarized CM-twist bridge (`carbon-15 → carbon-30 / carbon-5`):**
From ONE single `q = 1` polarized `g`-twisted generic-fibre comparison `(X, p_X, q_X)` over a
number field `L ≥ TM.K` (with `α : L ≃ₐ[ℚ] L` matching `α (cmEmb i₁ b) = cmEmb i₂ (g b)`),
produces:
1. an integral unit `a ∈ (𝓞 L)ˣ` (`a ≠ 0`, `|Nm_{L/ℚ}(a)|² = 1`), and
2. for EVERY `emb : L →ₐ[ℚ] ℂ`, an additive `1`-polarized isomorphism `f : M_η ⟶ M_{η'}`
   (where `η = emb|_K`, `η' = (emb ∘ α⁻¹)|_K`) whose tangent on the calibrated period space
   satisfies `(S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₁ 1) = Pi.single i₂ (emb a)` —
matching the exact `geom` hypothesis of `MarkedPolarizedAverage.avg_log_scale_sub_of_polarizedHom`
with ZERO `R_emb`, ZERO `∀ emb`, and ZERO `homTangent` hypotheses! -/
theorem exists_polarizedHom_rows_of_genericFibre_cmTwist
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (extK : TM.K ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    [UniversallyClosed A_L.hom] [UniversallyClosed B_L.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hsmB : SmoothOfRelativeDimension d B_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion extK).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion extK).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    {X : Over (Spec (of L))} [AddObj X] [ModuleObj (𝓞 (P.E s)) X]
    {p_X : (Over.map (genericBase L)).obj X ⟶ B_L}
    {q_X : (Over.map (genericBase L)).obj X ⟶ A_L}
    (hp_X : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X)
    (hq_X : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q_X)
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion extK).toRingHom)))
    (hpol : (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      (S.principal.line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : TM.K, Pi.single i₁ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (h_eig₂ : ∀ y : TM.K, Pi.single i₂ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      let emb (τ : P.Φ s) : P.E s →+* TM.K :=
        letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
        RingHom.codRestrict (Φ τ) TM.K.toSubring
          (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual τ)
      α ((IntermediateField.inclusion extK) (emb i₁ (a : P.E s))) =
        (IntermediateField.inclusion extK) (emb i₂ (g (a : P.E s)))) :
    ∃ a : L, a ≠ 0 ∧ |(Algebra.norm ℚ a : ℝ)| ^ 2 = (1 : ℝ) ^ Module.finrank ℚ L ∧
      ∀ emb : L →ₐ[ℚ] ℂ,
        let η := (emb.comp (IntermediateField.inclusion extK)).toRingHom
        let η' := ((emb.comp α.symm.toAlgHom).comp (IntermediateField.inclusion extK)).toRingHom
        ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
            (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
          IsAdditive f ∧
          Pic.pull f.left (S.principal.line.pull
            ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
            1 • (S.principal.line.pull
              ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass ∧
          (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₁ 1) =
            Pi.single i₂ (emb a) := by
  let : Algebra TM.K L := (IntermediateField.inclusion extK).toAlgebra
  let inc : TM.K →+* L := (IntermediateField.inclusion extK).toRingHom
  let cmEmb (τ : P.Φ s) : P.E s →+* TM.K :=
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    RingHom.codRestrict (Φ τ) TM.K.toSubring
      (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual τ)
  have hm_diag (a : 𝓞 (P.E s)) :
      m a = Matrix.diagonal (fun τ ↦ cmEmb τ (a : P.E s)) := by
    let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ext j i
    have hcol := S.geometricChart.markedCMColumn S.cm_marked TM.s_upper hw dual a i j
    by_cases hji : j = i
    · subst hji
      simp only [Matrix.diagonal_apply_eq]
      simpa [cmEmb] using hcol
    · simp only [Matrix.diagonal_apply_ne _ hji, ZeroMemClass.coe_zero]
      simpa [hji] using hcol
  -- Step 1: Pull the diagonal Lie chart `w` to `A_L` and `B_L`, and propagate primitivity.
  have hz_A : letI := hModA
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m a).map (ofHom inc)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom TM.K L _ _ _ _
      S.principal.group A_L _ _ (𝓞 (P.E s)) _ S.action hModA (P.Φ s) _ _ U w m inc p_ext hp_ext hw
  have hz_B : letI := hModB
      IsLieChart B_L (genericBase L) (p_bc.left ⁻¹ᵁ (p_ext.left ⁻¹ᵁ U))
        (pullChart p_bc (pullChart p_ext w))
        (fun a ↦ ((m a).map (ofHom inc)).map (ofHom α.toRingHom)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
      (fun a ↦ (m a).map (ofHom inc)) α.toRingHom p_bc hp_bc hz_A
  let χB : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ α (inc (cmEmb τ (a : P.E s)))
  let χtw : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ inc (cmEmb τ (g (a : P.E s)))
  have hmB (a : 𝓞 (P.E s)) :
      ((m a).map (ofHom inc)).map (ofHom α.toRingHom) = Matrix.diagonal (χB a) := by
    rw [hm_diag a]
    ext j i
    by_cases hji : j = i
    · subst hji; simp [χB]
    · simp [hji]
  have hmtw (a : 𝓞 (P.E s)) :
      (m (ringOfIntegersMap g.toRingHom a)).map (ofHom inc) = Matrix.diagonal (χtw a) := by
    rw [hm_diag (ringOfIntegersMap g.toRingHom a)]
    ext j i
    by_cases hji : j = i
    · subst hji; simp [χtw]; rfl
    · simp [hji]
  have hχ_sep : ∀ j : P.Φ s, j ≠ i₂ → ∃ a : 𝓞 (P.E s), χtw a j ≠ χtw a i₂ := by
    intro j hj
    obtain ⟨b, hb⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (E := P.E s)
      (Equiv.refl (P.Φ s)) (j, ()) (i₂, ()) (fun h ↦ hj (congrArg Prod.fst h))
    let a : 𝓞 (P.E s) := ringOfIntegersMap g.symm.toRingHom b
    refine ⟨a, fun heq ↦ hb ?_⟩
    have hval : (χtw a j : ℂ) = (χtw a i₂ : ℂ) := congrArg L.val heq
    have hga : (g (a : P.E s) : P.E s) = (b : P.E s) := by
      change g (g.symm (b : P.E s)) = (b : P.E s)
      exact g.apply_symm_apply _
    simpa [χtw, inc, cmEmb, hga] using hval
  have hprim₁_A : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice A_L (pullChart p_ext w) ↔
      IsIntegral ℤ c :=
    @primitive_eigenline_baseChange_of_ext TM.K L _ _ extK S.principal.group _ A_L _ (𝓞 (P.E s)) _
      S.action hModA p_ext hp_ext _ powers.relativeDimension (P.Φ s) _ _ U w m hw i₁ h_eig₁
  have hprim₂_A : ∀ c : L, c • Pi.single i₂ (1 : L) ∈ lieLattice A_L (pullChart p_ext w) ↔
      IsIntegral ℤ c :=
    @primitive_eigenline_baseChange_of_ext TM.K L _ _ extK S.principal.group _ A_L _ (𝓞 (P.E s)) _
      S.action hModA p_ext hp_ext _ powers.relativeDimension (P.Φ s) _ _ U w m hw i₂ h_eig₂
  have hprim_B : ∀ c : L,
      c • Pi.single i₁ (1 : L) ∈ lieLattice B_L (pullChart p_bc (pullChart p_ext w)) ↔
        IsIntegral ℤ c :=
    @ERH.MarkedScaleEquivariance.primitive_eigenline_baseChange_of_ringEquiv L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
      (fun a ↦ (m a).map (ofHom inc)) α.toRingEquiv p_bc hp_bc d hsmA hz_A i₁ hprim₁_A
  -- Step 2: Obtain the integral unit `u : (𝓞 L)ˣ` on the generic-fibre tangent equivalence.
  obtain ⟨u, hu_eq⟩ :=
    @ERH.MarkedScaleEquivariance.exists_unit_genTangentEquiv_single_of_diagonal_primitive L _ _
      B_L A_L _ _ X _ (𝓞 (P.E s)) _ hModB hModA_tw _ p_X q_X (P.Φ s) (P.Φ s) _ _ _ _
      (p_bc.left ⁻¹ᵁ (p_ext.left ⁻¹ᵁ U)) (pullChart p_bc (pullChart p_ext w))
      (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
      (fun a ↦ ((m a).map (ofHom inc)).map (ofHom α.toRingHom))
      (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map (ofHom inc))
      _ _ hp_X hq_X d d hsmB hsmA hz_B hz_tw χB χtw hmB hmtw i₁ i₂ hΦ_eq hχ_sep hprim_B hprim₂_A
  -- Transport `u` along `α.symm` to match `emb₀ := emb.comp α.symm`.
  let u_symm : (𝓞 L)ˣ := Units.map (ringOfIntegersMap α.symm.toRingHom).toMonoidHom u
  let a : L := (u_symm : 𝓞 L)
  have ha_eq : a = α.symm ((u : 𝓞 L) : L) := rfl
  have ha_ne : a ≠ 0 := by
    rw [ha_eq]
    exact (map_ne_zero α.symm).2 (by
      intro h0
      exact u.ne_zero (Subtype.ext h0))
  have ha_norm : |(Algebra.norm ℚ a : ℝ)| ^ 2 = (1 : ℝ) ^ Module.finrank ℚ L := by
    rw [ERH.MarkedScaleEquivariance.abs_ratNorm_unit_eq_one u_symm, one_pow, one_pow]
  refine ⟨a, ha_ne, ha_norm, fun emb ↦ ?_⟩
  -- Step 3: Base change `(X, p_X, q_X)` along `emb₀ := emb.comp α.symm` to obtain `f : M_η ⟶ M_{η'}`.
  let emb₀ : L →ₐ[ℚ] ℂ := emb.comp α.symm.toAlgHom
  let η : TM.K →+* ℂ := (emb.comp (IntermediateField.inclusion extK)).toRingHom
  let η' : TM.K →+* ℂ := (emb₀.comp (IntermediateField.inclusion extK)).toRingHom
  have hα_comp : (emb₀.comp α.toAlgHom).comp (IntermediateField.inclusion extK) =
      emb.comp (IntermediateField.inclusion extK) := by
    ext x
    simp [emb₀]
  have hbase_p :
      specMap emb₀.toRingHom ≫ genericBase L ≫ intBaseOfRingHom α.toRingHom ≫ intBase TM.K L =
        Arakelov.complexBase η := by
    rw [complexBase_comp_alpha_ext_eq extK α emb₀, hα_comp]
  have hbase_q :
      specMap emb₀.toRingHom ≫ genericBase L ≫ intBase TM.K L = Arakelov.complexBase η' :=
    complexBase_comp_ext_eq extK emb₀
  have hbase_X_B : specMap emb₀.toRingHom ≫ genericBase L = Arakelov.complexBase emb₀.toRingHom :=
    specMap_comp_genericBase emb₀.toRingHom
  let X_ℂ := (Over.pullback (specMap emb₀.toRingHom)).obj X
  let c_X := (Over.mapPullbackAdj (specMap emb₀.toRingHom)).counit.app X
  have hw_cX : c_X.left ≫ X.hom = X_ℂ.hom ≫ specMap emb₀.toRingHom := Over.w c_X
  obtain ⟨e₁, e₂, hX_to_B, he₁_add, he₂_add, he₁_left, he₂_left, hhX_left⟩ :=
    exists_complexFibre_isos_of_genericFibre hbase_p hbase_q hbase_X_B
      (IsGroupBaseChange.toInt hp_ext) (IsGroupBaseChange.toInt hp_bc)
      (IsGroupBaseChange.toInt hp_X) (IsGroupBaseChange.toInt hq_X)
  let f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
      (Over.pullback (Arakelov.complexBase η')).obj S.principal.group := e₁.hom ≫ e₂.hom
  have hf_add : IsAdditive f := inferInstance
  have hf_polar :
      Pic.pull f.left (S.principal.line.pull
        ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
        1 • (S.principal.line.pull
          ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass := by
    rw [one_smul, ← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_comp]
    have hL : f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left =
        (e₁.hom.left ≫ c_X.left) ≫ (q_X.left ≫ p_ext.left) := by
      change (e₁.hom.left ≫ e₂.hom.left) ≫ _ = _
      rw [Category.assoc, he₂_left, Category.assoc]
    have hR : ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left =
        (e₁.hom.left ≫ c_X.left) ≫ (p_X.left ≫ p_bc.left ≫ p_ext.left) := by
      rw [← he₁_left, Category.assoc]
    calc Pic.pull (f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left)
          S.principal.line.picClass
        = Pic.pull (e₁.hom.left ≫ c_X.left)
            (Pic.pull (q_X.left ≫ p_ext.left) S.principal.line.picClass) := by
          rw [hL, Pic.pull_comp]
      _ = Pic.pull (e₁.hom.left ≫ c_X.left)
            (Pic.pull (p_X.left ≫ p_bc.left ≫ p_ext.left) S.principal.line.picClass) :=
          congrArg (Pic.pull (e₁.hom.left ≫ c_X.left))
            ((Pic.pull_picClass _ _).trans (hpol.trans (Pic.pull_picClass _ _).symm))
      _ = Pic.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left
            S.principal.line.picClass := by
          rw [← Pic.pull_comp, ← hR]
  -- Step 4: Evaluate `(S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₁ 1)`.
  refine ⟨f, hf_add, hf_polar, ?_⟩
  let T := (S.reciprocityPeriods powers hw dual η).val
  let e_B : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb₀.toRingHom) ⟶ B_L) :=
    hX_to_B.comp ((IsAddMonHom.addMonoidHom e₁.hom (𝟙_ _)).comp T.uniformisation.expMap)
  have he_B_left (z : P.Φ s → ℂ) :
      (e_B z).left = (T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left ≫ p_X.left :=
    hhX_left (T.uniformisation.expMap z ≫ e₁.hom)
  have he_B_hol : HolomorphicAt (fun z ↦ (e_B z).left) 0 := by
    have hfun : (fun z ↦ (e_B z).left) =
        fun z ↦ atGeneric T.uniformisation.expMap z ≫ (e₁.hom.left ≫ c_X.left ≫ p_X.left) := by
      funext z
      rw [he_B_left]
      change ((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_X.left ≫ p_X.left =
        (ValuativeArc.genericPt ≫ (T.uniformisation.expMap z).left) ≫
          e₁.hom.left ≫ c_X.left ≫ p_X.left
      have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by
        simp [ValuativeArc.genericPt]
      rw [hgp, Category.id_comp, Category.assoc]
    rw [hfun]
    exact (T.uniformisation.holomorphicAt 0).comp_hom _
  have hpush_left (z : P.Φ s → ℂ) :
      (letI := hModB; letI := hModA_tw
        complexPush hp_X hq_X emb₀.toRingHom (e_B z)).left ≫ p_ext.left =
        ((T.uniformisation.expMap z ≫ f).left ≫
          ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left) := by
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    let yX : Over.mk (Spec.map (ofHom emb₀.toRingHom)) ⟶ X :=
      Over.homMk ((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) (by
        change ((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) ≫ X.hom = _
        rw [Category.assoc, hw_cX]
        change (T.uniformisation.expMap z ≫ e₁.hom).left ≫ X_ℂ.hom ≫ specMap emb₀.toRingHom = _
        rw [← Category.assoc, Over.w (T.uniformisation.expMap z ≫ e₁.hom)]
        change 𝟙 (Spec (of ℂ)) ≫ specMap emb₀.toRingHom = _
        rw [Category.id_comp]
        rfl)
    have hlift : complexLift hp_X emb₀.toRingHom (e_B z) = yX := by
      have huniq := hp_X.existsUnique_push_eq (specMap_comp_genericBase emb₀.toRingHom) (e_B z)
      refine huniq.unique (hp_X.pushPoint_pushAddEquiv_symm _ _) ?_
      apply Over.OverMorphism.ext
      change yX.left ≫ p_X.left = (e_B z).left
      rw [he_B_left]
      exact Category.assoc _ _ _
    rw [complexPush_left, hlift]
    change (((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) ≫ q_X.left) ≫ p_ext.left = _
    have hf_eq : (T.uniformisation.expMap z ≫ f).left ≫
        ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left =
        (T.uniformisation.expMap z ≫ e₁.hom).left ≫ (e₂.hom.left ≫
          ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left) := by
      change ((T.uniformisation.expMap z).left ≫ e₁.hom.left ≫ e₂.hom.left) ≫ _ = _
      rw [Category.assoc, Category.assoc]
      rfl
    rw [hf_eq, he₂_left, Category.assoc, Category.assoc]
  have hder_B (k : P.Φ s) :
      fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_bc (pullChart p_ext w) k) (of ℂ) (e_B z).left)
          0 (Pi.single i₁ 1) =
        if k = i₁ then 1 else 0 := by
    have hfun :
        (fun z ↦ PointFn.ofSection (pullChart p_bc (pullChart p_ext w) k) (of ℂ) (e_B z).left) =
        fun z ↦ PointFn.ofSection (w k) (of ℂ)
          ((markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation z).left) := by
      funext z
      rw [ofSection_pull (p := p_bc) (pullChart p_ext w k),
        ofSection_pull (p := p_ext) (w k)]
      have h1 : (e_B z).left ≫ p_bc.left ≫ p_ext.left =
          (T.uniformisation.expMap z).left ≫
            ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left := by
        rw [he_B_left]
        change (((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_X.left ≫ p_X.left) ≫
            p_bc.left ≫ p_ext.left = _
        rw [Category.assoc, Category.assoc, Category.assoc]
        exact congrArg ((T.uniformisation.expMap z).left ≫ ·) he₁_left
      have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
        (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η))
        (T.uniformisation.expMap z)
      rw [Category.assoc, h1]
      exact congrArg (PointFn.ofSection (w k) (of ℂ)) h2.symm
    rw [hfun]
    have hd := congrFun (T.deriv (Pi.single i₁ 1)) k
    simp only [chartDeriv, Matrix.one_mulVec, Pi.single_apply] at hd
    exact hd
  let : ModuleObj (𝓞 (P.E s)) B_L := hModB
  let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
  have hchain := fderiv_chart_genPush_eq_mulVec hp_X hq_X hz_B hz_tw emb₀.toRingHom e_B he_B_hol
    (Pi.single i₁ 1)
  funext j
  have hchain_j := congrFun hchain j
  have hLHS :
      fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_ext w j) (of ℂ)
          (complexPush hp_X hq_X emb₀.toRingHom (e_B z)).left) 0 (Pi.single i₁ 1) =
        T.homTangent η' f (Pi.single i₁ 1) j := by
    have hfun :
        (fun z ↦ PointFn.ofSection (pullChart p_ext w j) (of ℂ)
          (complexPush hp_X hq_X emb₀.toRingHom (e_B z)).left) =
        fun z ↦ PointFn.ofSection (w j) (of ℂ)
          ((T.uniformisation.expMap z ≫ f).left ≫
            ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left) := by
      funext z
      rw [ofSection_pull (p := p_ext) (w j)]
      exact congrArg (PointFn.ofSection (w j) (of ℂ)) (hpush_left z)
    rw [hfun]
    rfl
  rw [← hLHS, hchain_j]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hder_B]
  rw [Finset.sum_eq_single i₁]
  · simp only [↓reduceIte, mul_one, LinearMap.toMatrix'_apply]
    change emb₀ ((genTangentEquiv hp_X hq_X hz_B hz_tw (genDualBase_eq L) (Pi.single i₁ 1)) j) =
      (Pi.single i₂ (emb a) : P.Φ s → ℂ) j
    rw [hu_eq]
    by_cases hji : j = i₂
    · subst hji
      simp [emb₀, ha_eq]
    · simp [Pi.single_eq_of_ne hji]
  · intro k _ hki; simp [hki]
  · intro h; exact absurd (Finset.mem_univ i₁) h

/-- **Direct `hμ_const` discharge from ONE generic-fibre polarized CM twist (ZERO `R_emb`,
ZERO `∀ emb`, ZERO `homTangent`, ZERO `a` / `|Nm(a)| = 1`):**
deduces `avgOverComplexEmbs TM.K (log ‖scale · i₂‖²) = avgOverComplexEmbs TM.K (log ‖scale · i₁‖²)`
by feeding `exists_polarizedHom_rows_of_genericFibre_cmTwist` straight into
`MarkedPolarizedAverage.avg_log_scale_sub_of_polarizedHom`. -/
theorem avg_log_scale_eq_of_genericFibre_polarized_cmTwist
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (extK : TM.K ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    [UniversallyClosed A_L.hom] [UniversallyClosed B_L.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hsmB : SmoothOfRelativeDimension d B_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion extK).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion extK).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    {X : Over (Spec (of L))} [AddObj X] [ModuleObj (𝓞 (P.E s)) X]
    {p_X : (Over.map (genericBase L)).obj X ⟶ B_L}
    {q_X : (Over.map (genericBase L)).obj X ⟶ A_L}
    (hp_X : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X)
    (hq_X : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q_X)
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion extK).toRingHom)))
    (hpol : (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      (S.principal.line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : TM.K, Pi.single i₁ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (h_eig₂ : ∀ y : TM.K, Pi.single i₂ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      let emb (τ : P.Φ s) : P.E s →+* TM.K :=
        letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
        RingHom.codRestrict (Φ τ) TM.K.toSubring
          (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual τ)
      α ((IntermediateField.inclusion extK) (emb i₁ (a : P.E s))) =
        (IntermediateField.inclusion extK) (emb i₂ (g (a : P.E s)))) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (r : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale r‖ ^ 2)
    avgOverComplexEmbs TM.K (fun η ↦ μ η i₂) = avgOverComplexEmbs TM.K (fun η ↦ μ η i₁) := by
  intro μ
  obtain ⟨a, ha_ne, ha_norm, hgeom⟩ :=
    exists_polarizedHom_rows_of_genericFibre_cmTwist S powers hw dual extK α g hsmA hsmB
      hModA hModB hModA_tw hp_ext hp_bc hp_X hq_X hz_tw hpol i₁ i₂ h_eig₁ h_eig₂ hΦ_eq
  let perm : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ emb.comp α.symm.toAlgHom
      invFun := fun emb ↦ emb.comp α.toAlgHom
      left_inv := fun emb ↦ by ext x; simp
      right_inv := fun emb ↦ by ext x; simp }
  have hsub := S.avg_log_scale_sub_of_polarizedHom powers hw dual extK perm 1 one_ne_zero a ha_ne
    i₁ i₂ hgeom
  have hnorm1 : |(Algebra.norm ℚ a : ℝ)| = 1 := by
    have hsq : |(Algebra.norm ℚ a : ℝ)| ^ 2 = 1 := by simpa using ha_norm
    nlinarith [abs_nonneg (Algebra.norm ℚ a : ℝ)]
  rw [hnorm1, Nat.cast_one, Real.log_one, mul_zero, sub_zero] at hsub
  exact sub_eq_zero.mp hsub

end GenericPolarizedTwist

/-! ## §3. Arbitrary-degree `q ≥ 1` integral polarized CM isogenies → `MarkedPolarizedAverage` -/

section IntegralPolarizedIsogeny

/-- Pure base-change construction of `e₁ : M_η ≅ B_ℂ`, `e₂ : A_ℂ ≅ M_{η'}`, and `hB_to_B :
ComplexPoint B_ℂ →+ (Over.mk b_B ⟶ B_L)` for an integral morphism `f₀ : B_L ⟶ A_L`. -/
theorem exists_complexFibre_isos_of_integral_hom
    {S_K S_L : Scheme.{0}}
    {b_ext : S_L ⟶ S_K} {b_bc : S_L ⟶ S_L} {b_B : Spec (of ℂ) ⟶ S_L}
    {b_η b_η' : Spec (of ℂ) ⟶ S_K}
    (hb_p : b_B ≫ b_bc ≫ b_ext = b_η)
    (hb_q : b_B ≫ b_ext = b_η')
    {G : Over S_K} [AddObj G]
    {A_L B_L : Over S_L} [AddObj A_L] [AddObj B_L]
    {p_ext : (Over.map b_ext).obj A_L ⟶ G}
    {p_bc : (Over.map b_bc).obj B_L ⟶ A_L}
    (hp_ext : IsGroupBaseChange (R := ℤ) b_ext p_ext)
    (hp_bc : IsGroupBaseChange (R := ℤ) b_bc p_bc) :
    let B_ℂ := (Over.pullback b_B).obj B_L
    let A_ℂ := (Over.pullback b_B).obj A_L
    let c_B := (Over.mapPullbackAdj b_B).counit.app B_L
    let c_A := (Over.mapPullbackAdj b_B).counit.app A_L
    ∃ (e₁ : (Over.pullback b_η).obj G ≅ B_ℂ)
      (e₂ : A_ℂ ≅ (Over.pullback b_η').obj G)
      (hB_to_B : ComplexPoint B_ℂ →+ (Over.mk b_B ⟶ B_L)),
      IsAdditive e₁.hom ∧ IsAdditive e₂.hom ∧
      e₁.hom.left ≫ c_B.left ≫ p_bc.left ≫ p_ext.left =
        ((Over.mapPullbackAdj b_η).counit.app G).left ∧
      e₂.hom.left ≫ ((Over.mapPullbackAdj b_η').counit.app G).left =
        c_A.left ≫ p_ext.left ∧
      ∀ y : ComplexPoint B_ℂ, (hB_to_B y).left = y.left ≫ c_B.left := by
  intro B_ℂ A_ℂ c_B c_A
  let : ModuleObj ℤ A_L := New.instModuleObjInt
  let : ModuleObj ℤ B_L := New.instModuleObjInt
  let : ModuleObj ℤ G := New.instModuleObjInt
  have hc_B := IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ) b_B (A := B_L))
  have hc_A := IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ) b_B (A := A_L))
  have hc_η := IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ) b_η (A := G))
  have hc_η' := IsGroupBaseChange.toInt (Variety.isGroupBaseChange_counit (O := ℤ) b_η' (A := G))
  have hw_cB : c_B.left ≫ B_L.hom = B_ℂ.hom ≫ b_B := Over.w c_B
  have hw_cA : c_A.left ≫ A_L.hom = A_ℂ.hom ≫ b_B := Over.w c_A
  let p_be : (Over.map (b_bc ≫ b_ext)).obj B_L ⟶ G :=
    Over.homMk (p_bc.left ≫ p_ext.left) (by
      change (p_bc.left ≫ p_ext.left) ≫ G.hom = B_L.hom ≫ b_bc ≫ b_ext
      rw [Category.assoc, Over.w p_ext]
      change p_bc.left ≫ A_L.hom ≫ b_ext = _
      rw [← Category.assoc, Over.w p_bc]
      exact Category.assoc B_L.hom b_bc b_ext)
  have h_be := isGroupBaseChange_comp_int hp_bc hp_ext p_be rfl
  let p_tot_raw : (Over.map (b_B ≫ b_bc ≫ b_ext)).obj B_ℂ ⟶ G :=
    Over.homMk (c_B.left ≫ p_be.left) (by
      change (c_B.left ≫ p_be.left) ≫ G.hom = B_ℂ.hom ≫ b_B ≫ b_bc ≫ b_ext
      rw [Category.assoc, Over.w p_be]
      change c_B.left ≫ B_L.hom ≫ b_bc ≫ b_ext = _
      rw [← Category.assoc, hw_cB]
      exact Category.assoc B_ℂ.hom b_B (b_bc ≫ b_ext))
  have h_tot_p := isGroupBaseChange_comp_int hc_B h_be p_tot_raw rfl
  let p_η : (Over.map b_η).obj B_ℂ ⟶ G := Over.homMk p_tot_raw.left (hb_p ▸ Over.w p_tot_raw)
  have hp_η := isGroupBaseChange_eq_base_int hb_p h_tot_p p_η rfl
  let q_tot_raw : (Over.map (b_B ≫ b_ext)).obj A_ℂ ⟶ G :=
    Over.homMk (c_A.left ≫ p_ext.left) (by
      change (c_A.left ≫ p_ext.left) ≫ G.hom = A_ℂ.hom ≫ b_B ≫ b_ext
      rw [Category.assoc, Over.w p_ext]
      change c_A.left ≫ A_L.hom ≫ b_ext = _
      rw [← Category.assoc, hw_cA]
      exact Category.assoc A_ℂ.hom b_B b_ext)
  have h_tot_q := isGroupBaseChange_comp_int hc_A hp_ext q_tot_raw rfl
  let q_η' : (Over.map b_η').obj A_ℂ ⟶ G := Over.homMk q_tot_raw.left (hb_q ▸ Over.w q_tot_raw)
  have hq_η' := isGroupBaseChange_eq_base_int hb_q h_tot_q q_η' rfl
  obtain ⟨e₁, he₁_add, he₁_left⟩ := exists_additive_iso_of_isGroupBaseChange_int hc_η hp_η
  obtain ⟨e₂, he₂_add, he₂_left⟩ := exists_additive_iso_of_isGroupBaseChange_int hq_η' hc_η'
  let : ModuleObj ℤ B_ℂ := New.instModuleObjInt
  let uIso : Over.mk b_B ≅ (Over.map b_B).obj (𝟙_ (Over (Spec (of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let hB_to_B : ComplexPoint B_ℂ →+ (Over.mk b_B ⟶ B_L) :=
    AddMonoidHom.mk' (fun y ↦ uIso.hom ≫ hc_B.pointEquiv y)
      (fun y₁ y₂ ↦ by rw [map_add, comp_add])
  refine ⟨e₁, e₂, hB_to_B, he₁_add, he₂_add, he₁_left, he₂_left, fun y ↦ ?_⟩
  simp [hB_to_B, uIso, IsGroupBaseChange.pointEquiv_apply, c_B]

/-- **Arbitrary-degree `q ≥ 1` integral polarized CM isogeny → `MarkedPolarizedAverage` rows
(ZERO `R_emb`, ZERO `∀ emb`, ZERO `homTangent`, ZERO `a₀ ≠ 0` hypothesis!):**
From ONE single `q`-polarized `g`-twisted integral homomorphism `f₀ : B_L ⟶ A_L` over `Spec (𝓞 L)`
(`q ≠ 0`), constructs:
1. a nonzero algebraic integer `a : 𝓞 L` (`a ≠ 0` AUTOMATIC from `q ≠ 0` + `scaleRatio_of_polarizedHom`!), and
2. for EVERY `emb : L →ₐ[ℚ] ℂ`, an additive `q`-polarized complex-fibre morphism `f : M_η ⟶ M_{η'}`
   satisfying `(S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₁ 1) = Pi.single i₂ (emb (a : L))`. -/
theorem exists_polarizedHom_rows_of_integral_cmIsogeny
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (extK : TM.K ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion extK).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion extK).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    (f₀ : B_L ⟶ A_L) [IsAdditive f₀]
    (hf₀_smul : letI := hModB; letI := hModA_tw
      ∀ {T : Over (Spec (of (𝓞 L)))} (a : 𝓞 (P.E s)) (y : T ⟶ B_L), (a • y) ≫ f₀ = a • (y ≫ f₀))
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion extK).toRingHom)))
    (q : ℕ) (hq : q ≠ 0)
    (hpol : (S.principal.line.pull (f₀.left ≫ p_ext.left)).picClass =
      q • (S.principal.line.pull (p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : TM.K, Pi.single i₁ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (h_eig₂ : ∀ y : TM.K, Pi.single i₂ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      let emb (τ : P.Φ s) : P.E s →+* TM.K :=
        letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
        RingHom.codRestrict (Φ τ) TM.K.toSubring
          (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual τ)
      α ((IntermediateField.inclusion extK) (emb i₁ (a : P.E s))) =
        (IntermediateField.inclusion extK) (emb i₂ (g (a : P.E s)))) :
    ∃ a : 𝓞 L, (a : L) ≠ 0 ∧
      ∀ emb : L →ₐ[ℚ] ℂ,
        let η := (emb.comp (IntermediateField.inclusion extK)).toRingHom
        let η' := ((emb.comp α.symm.toAlgHom).comp (IntermediateField.inclusion extK)).toRingHom
        ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
            (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
          IsAdditive f ∧
          Pic.pull f.left (S.principal.line.pull
            ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
            q • (S.principal.line.pull
              ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass ∧
          (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₁ 1) =
            Pi.single i₂ (emb (a : L)) := by
  let : Algebra TM.K L := (IntermediateField.inclusion extK).toAlgebra
  let inc : TM.K →+* L := (IntermediateField.inclusion extK).toRingHom
  let cmEmb (τ : P.Φ s) : P.E s →+* TM.K :=
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    RingHom.codRestrict (Φ τ) TM.K.toSubring
      (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual τ)
  have hm_diag (a : 𝓞 (P.E s)) :
      m a = Matrix.diagonal (fun τ ↦ cmEmb τ (a : P.E s)) := by
    let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ext j i
    have hcol := S.geometricChart.markedCMColumn S.cm_marked TM.s_upper hw dual a i j
    by_cases hji : j = i
    · subst hji
      simp only [Matrix.diagonal_apply_eq]
      simpa [cmEmb] using hcol
    · simp only [Matrix.diagonal_apply_ne _ hji, ZeroMemClass.coe_zero]
      simpa [hji] using hcol
  have hz_A : letI := hModA
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m a).map (ofHom inc)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom TM.K L _ _ _ _
      S.principal.group A_L _ _ (𝓞 (P.E s)) _ S.action hModA (P.Φ s) _ _ U w m inc p_ext hp_ext hw
  have hz_B : letI := hModB
      IsLieChart B_L (genericBase L) (p_bc.left ⁻¹ᵁ (p_ext.left ⁻¹ᵁ U))
        (pullChart p_bc (pullChart p_ext w))
        (fun a ↦ ((m a).map (ofHom inc)).map (ofHom α.toRingHom)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
      (fun a ↦ (m a).map (ofHom inc)) α.toRingHom p_bc hp_bc hz_A
  let χB : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ α (inc (cmEmb τ (a : P.E s)))
  let χtw : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ inc (cmEmb τ (g (a : P.E s)))
  have hmB (a : 𝓞 (P.E s)) :
      ((m a).map (ofHom inc)).map (ofHom α.toRingHom) = Matrix.diagonal (χB a) := by
    rw [hm_diag a]
    ext j i
    by_cases hji : j = i
    · subst hji; simp [χB]
    · simp [hji]
  have hmtw (a : 𝓞 (P.E s)) :
      (m (ringOfIntegersMap g.toRingHom a)).map (ofHom inc) = Matrix.diagonal (χtw a) := by
    rw [hm_diag (ringOfIntegersMap g.toRingHom a)]
    ext j i
    by_cases hji : j = i
    · subst hji; simp [χtw]; rfl
    · simp [hji]
  have hχ_sep : ∀ j : P.Φ s, j ≠ i₂ → ∃ a : 𝓞 (P.E s), χtw a j ≠ χtw a i₂ := by
    intro j hj
    obtain ⟨b, hb⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (E := P.E s)
      (Equiv.refl (P.Φ s)) (j, ()) (i₂, ()) (fun h ↦ hj (congrArg Prod.fst h))
    let a : 𝓞 (P.E s) := ringOfIntegersMap g.symm.toRingHom b
    refine ⟨a, fun heq ↦ hb ?_⟩
    have hval : (χtw a j : ℂ) = (χtw a i₂ : ℂ) := congrArg L.val heq
    have hga : (g (a : P.E s) : P.E s) = (b : P.E s) := by
      change g (g.symm (b : P.E s)) = (b : P.E s)
      exact g.apply_symm_apply _
    simpa [χtw, inc, cmEmb, hga] using hval
  have hprim₁_A : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice A_L (pullChart p_ext w) ↔
      IsIntegral ℤ c :=
    @primitive_eigenline_baseChange_of_ext TM.K L _ _ extK S.principal.group _ A_L _ (𝓞 (P.E s)) _
      S.action hModA p_ext hp_ext _ powers.relativeDimension (P.Φ s) _ _ U w m hw i₁ h_eig₁
  have hprim₂_A : ∀ c : L, c • Pi.single i₂ (1 : L) ∈ lieLattice A_L (pullChart p_ext w) ↔
      IsIntegral ℤ c :=
    @primitive_eigenline_baseChange_of_ext TM.K L _ _ extK S.principal.group _ A_L _ (𝓞 (P.E s)) _
      S.action hModA p_ext hp_ext _ powers.relativeDimension (P.Φ s) _ _ U w m hw i₂ h_eig₂
  have hprim_B : ∀ c : L,
      c • Pi.single i₁ (1 : L) ∈ lieLattice B_L (pullChart p_bc (pullChart p_ext w)) ↔
        IsIntegral ℤ c :=
    @ERH.MarkedScaleEquivariance.primitive_eigenline_baseChange_of_ringEquiv L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
      (fun a ↦ (m a).map (ofHom inc)) α.toRingEquiv p_bc hp_bc d hsmA hz_A i₁ hprim₁_A
  -- Compute the integral tangent eigenvalue `a₀ : 𝓞 L` of `f₀` on `Pi.single i₁ 1`.
  let Tmap : (P.Φ s → L) →ₗ[L] (P.Φ s → L) :=
    letI := hModB; letI := hModA_tw
    tangentMapₗ f₀ (pullChart p_ext w) hz_B hz_tw (genDualBase_eq L)
  have hT_zero (j : P.Φ s) (hj : j ≠ i₂) : Tmap (Pi.single i₁ 1) j = 0 := by
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    obtain ⟨b, hb⟩ := hχ_sep j hj
    have hmul := ERH.MarkedScaleEquivariance.tangentMap_mulVec_of_smul f₀ hf₀_smul hz_B hz_tw b
      (Pi.single i₁ 1)
    have hL : (((m b).map (ofHom inc)).map (ofHom α.toRingHom)).mulVec (Pi.single i₁ (1 : L)) =
        χB b i₁ • Pi.single i₁ 1 := by
      rw [hmB b]
      ext r
      by_cases hri : r = i₁
      · subst hri; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hri]
    have h_eq : χB b i₁ • Tmap (Pi.single i₁ 1) =
        ((m (ringOfIntegersMap g.toRingHom b)).map (ofHom inc)).mulVec (Tmap (Pi.single i₁ 1)) := by
      calc χB b i₁ • Tmap (Pi.single i₁ 1)
          = Tmap (χB b i₁ • Pi.single i₁ 1) := (Tmap.map_smul _ _).symm
        _ = Tmap ((((m b).map (ofHom inc)).map (ofHom α.toRingHom)).mulVec (Pi.single i₁ 1)) := by
            rw [← hL]
        _ = ((m (ringOfIntegersMap g.toRingHom b)).map (ofHom inc)).mulVec (Tmap (Pi.single i₁ 1)) :=
            hmul
    have hj_eq := congrFun h_eq j
    rw [hmtw b, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj_eq
    have hχ_b : χB b i₁ = χtw b i₂ := hΦ_eq b
    rw [hχ_b] at hj_eq
    have hsub : (χtw b j - χtw b i₂) * Tmap (Pi.single i₁ 1) j = 0 := by linear_combination -hj_eq
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hb)
  let a₀ : L := Tmap (Pi.single i₁ 1) i₂
  have hT_single : Tmap (Pi.single i₁ 1) = a₀ • Pi.single i₂ 1 := by
    ext j
    by_cases hji : j = i₂
    · subst hji; simp [a₀]
    · simp [hT_zero j hji, Pi.single_eq_of_ne hji]
  have ha₀_int : IsIntegral ℤ a₀ := by
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    have h1 : Pi.single i₁ (1 : L) ∈ lieLattice B_L (pullChart p_bc (pullChart p_ext w)) := by
      simpa using (hprim_B 1).2 isIntegral_one
    have h2 : a₀ • Pi.single i₂ (1 : L) ∈ lieLattice A_L (pullChart p_ext w) := by
      rw [← hT_single]
      exact map_tangentMap_lieLattice_le f₀ hz_B hz_tw ⟨Pi.single i₁ 1, h1, rfl⟩
    exact (hprim₂_A a₀).1 h2
  let a_O : 𝓞 L := ringOfIntegersMap α.symm.toRingHom ⟨a₀, ha₀_int⟩
  have ha_val : (a_O : L) = α.symm a₀ := rfl
  -- Base-change `f₀` along every `emb₀ := emb.comp α.symm`.
  have hgeom (emb : L →ₐ[ℚ] ℂ) :
      let η := (emb.comp (IntermediateField.inclusion extK)).toRingHom
      let η' := ((emb.comp α.symm.toAlgHom).comp (IntermediateField.inclusion extK)).toRingHom
      ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
          (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
        IsAdditive f ∧
        Pic.pull f.left (S.principal.line.pull
          ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
          q • (S.principal.line.pull
            ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass ∧
        (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i₁ 1) =
          Pi.single i₂ (emb (a_O : L)) := by
    let emb₀ : L →ₐ[ℚ] ℂ := emb.comp α.symm.toAlgHom
    let η : TM.K →+* ℂ := (emb.comp (IntermediateField.inclusion extK)).toRingHom
    let η' : TM.K →+* ℂ := (emb₀.comp (IntermediateField.inclusion extK)).toRingHom
    have hα_comp : (emb₀.comp α.toAlgHom).comp (IntermediateField.inclusion extK) =
        emb.comp (IntermediateField.inclusion extK) := by
      ext x; simp [emb₀]
    have hbase_p :
        Arakelov.complexBase emb₀.toRingHom ≫ intBaseOfRingHom α.toRingHom ≫ intBase TM.K L =
          Arakelov.complexBase η := by
      rw [← specMap_comp_genericBase emb₀.toRingHom, Category.assoc,
        complexBase_comp_alpha_ext_eq extK α emb₀, hα_comp]
    have hbase_q :
        Arakelov.complexBase emb₀.toRingHom ≫ intBase TM.K L = Arakelov.complexBase η' := by
      rw [← specMap_comp_genericBase emb₀.toRingHom, Category.assoc,
        complexBase_comp_ext_eq extK emb₀]
    let B_ℂ := (Over.pullback (Arakelov.complexBase emb₀.toRingHom)).obj B_L
    let A_ℂ := (Over.pullback (Arakelov.complexBase emb₀.toRingHom)).obj A_L
    let c_B := (Over.mapPullbackAdj (Arakelov.complexBase emb₀.toRingHom)).counit.app B_L
    let c_A := (Over.mapPullbackAdj (Arakelov.complexBase emb₀.toRingHom)).counit.app A_L
    obtain ⟨e₁, e₂, hB_to_B, he₁_add, he₂_add, he₁_left, he₂_left, hhB_left⟩ :=
      exists_complexFibre_isos_of_integral_hom hbase_p hbase_q
        (IsGroupBaseChange.toInt hp_ext) (IsGroupBaseChange.toInt hp_bc)
    let f_ℂ : B_ℂ ⟶ A_ℂ := (Over.pullback (Arakelov.complexBase emb₀.toRingHom)).map f₀
    have hf_ℂ_counit : f_ℂ.left ≫ c_A.left = c_B.left ≫ f₀.left := by
      have hnat := (Over.mapPullbackAdj (Arakelov.complexBase emb₀.toRingHom)).counit.naturality f₀
      exact congrArg CommaMorphism.left hnat
    have hf_ℂ_add : IsAdditive f_ℂ := by
      let : ModuleObj ℤ A_L := New.instModuleObjInt
      let : ModuleObj ℤ B_L := New.instModuleObjInt
      have hc_B := IsGroupBaseChange.toInt
        (Variety.isGroupBaseChange_counit (O := ℤ) (Arakelov.complexBase emb₀.toRingHom) (A := B_L))
      have hc_A := IsGroupBaseChange.toInt
        (Variety.isGroupBaseChange_counit (O := ℤ) (Arakelov.complexBase emb₀.toRingHom) (A := A_L))
      let : ModuleObj ℤ B_ℂ := New.instModuleObjInt
      let : ModuleObj ℤ A_ℂ := New.instModuleObjInt
      have hnat_pt {U : Over (Spec (of ℂ))} (x : U ⟶ B_ℂ) :
          hc_A.pointEquiv (x ≫ f_ℂ) = hc_B.pointEquiv x ≫ f₀ := by
        apply Over.OverMorphism.ext
        rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply]
        change (x.left ≫ f_ℂ.left) ≫ c_A.left = (x.left ≫ c_B.left) ≫ f₀.left
        rw [Category.assoc, Category.assoc, hf_ℂ_counit]
      have hadd_pt {U : Over (Spec (of ℂ))} (x y : U ⟶ B_ℂ) :
          (x + y) ≫ f_ℂ = x ≫ f_ℂ + y ≫ f_ℂ := by
        apply hc_A.pointEquiv.injective
        rw [hnat_pt (x + y), map_add, map_add, AddMonObj.add_comp, hnat_pt x, hnat_pt y]
      have hzero_pt {U : Over (Spec (of ℂ))} : (0 : U ⟶ B_ℂ) ≫ f_ℂ = 0 := by
        apply hc_A.pointEquiv.injective
        rw [hnat_pt 0, map_zero, map_zero, AddMonObj.zero_comp]
      refine ⟨?_, ?_⟩
      · simpa [Hom.zero_def] using hzero_pt (U := 𝟙_ (Over (Spec (of ℂ))))
      · have h := hadd_pt (U := B_ℂ ⊗ B_ℂ)
          (CartesianMonoidalCategory.fst B_ℂ B_ℂ) (CartesianMonoidalCategory.snd B_ℂ B_ℂ)
        simpa [Hom.add_def, Category.assoc, CartesianMonoidalCategory.lift_map] using h
    let f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
        (Over.pullback (Arakelov.complexBase η')).obj S.principal.group := e₁.hom ≫ f_ℂ ≫ e₂.hom
    have hf_add : IsAdditive f := inferInstance
    have hf_polar :
        Pic.pull f.left (S.principal.line.pull
          ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
          q • (S.principal.line.pull
            ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass := by
      rw [← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_comp]
      have hL : f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left =
          (e₁.hom.left ≫ c_B.left) ≫ (f₀.left ≫ p_ext.left) := by
        change (e₁.hom.left ≫ f_ℂ.left ≫ e₂.hom.left) ≫ _ = _
        rw [Category.assoc, Category.assoc, he₂_left, ← Category.assoc f_ℂ.left, hf_ℂ_counit,
          Category.assoc, Category.assoc]
      have hR : ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left =
          (e₁.hom.left ≫ c_B.left) ≫ (p_bc.left ≫ p_ext.left) := by
        rw [← he₁_left, Category.assoc]
      calc Pic.pull (f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left)
            S.principal.line.picClass
          = Pic.pull (e₁.hom.left ≫ c_B.left)
              (Pic.pull (f₀.left ≫ p_ext.left) S.principal.line.picClass) := by
            rw [hL, Pic.pull_comp]
        _ = Pic.pull (e₁.hom.left ≫ c_B.left)
              (q • Pic.pull (p_bc.left ≫ p_ext.left) S.principal.line.picClass) :=
            congrArg (Pic.pull (e₁.hom.left ≫ c_B.left))
              ((Pic.pull_picClass _ _).trans (hpol.trans (congrArg (q • ·) (Pic.pull_picClass _ _).symm)))
        _ = q • Pic.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left
              S.principal.line.picClass := by
            rw [map_nsmul, ← Pic.pull_comp, ← hR]
    refine ⟨f, hf_add, hf_polar, ?_⟩
    let T := (S.reciprocityPeriods powers hw dual η).val
    let e_B : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb₀.toRingHom) ⟶ B_L) :=
      hB_to_B.comp ((IsAddMonHom.addMonoidHom e₁.hom (𝟙_ _)).comp T.uniformisation.expMap)
    have he_B_left (z : P.Φ s → ℂ) :
        (e_B z).left = (T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_B.left :=
      hhB_left (T.uniformisation.expMap z ≫ e₁.hom)
    have he_B_hol : HolomorphicAt (fun z ↦ (e_B z).left) 0 := by
      have hfun : (fun z ↦ (e_B z).left) =
          fun z ↦ atGeneric T.uniformisation.expMap z ≫ (e₁.hom.left ≫ c_B.left) := by
        funext z
        rw [he_B_left]
        change ((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_B.left =
          (ValuativeArc.genericPt ≫ (T.uniformisation.expMap z).left) ≫ e₁.hom.left ≫ c_B.left
        have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by
          simp [ValuativeArc.genericPt]
        rw [hgp, Category.id_comp, Category.assoc]
      rw [hfun]
      exact (T.uniformisation.holomorphicAt 0).comp_hom _
    have hcomp_left (z : P.Φ s → ℂ) :
        (e_B z ≫ f₀).left ≫ p_ext.left =
          (T.uniformisation.expMap z ≫ f).left ≫
            ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left := by
      change (e_B z).left ≫ f₀.left ≫ p_ext.left = _
      rw [he_B_left]
      change ((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_B.left ≫ f₀.left ≫ p_ext.left =
        ((T.uniformisation.expMap z).left ≫ e₁.hom.left ≫ f_ℂ.left ≫ e₂.hom.left) ≫ _
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, he₂_left,
        ← Category.assoc f_ℂ.left, hf_ℂ_counit, Category.assoc]
    have hder_B (k : P.Φ s) :
        fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_bc (pullChart p_ext w) k) (of ℂ) (e_B z).left)
            0 (Pi.single i₁ 1) =
          if k = i₁ then 1 else 0 := by
      have hfun :
          (fun z ↦ PointFn.ofSection (pullChart p_bc (pullChart p_ext w) k) (of ℂ) (e_B z).left) =
          fun z ↦ PointFn.ofSection (w k) (of ℂ)
            ((markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation z).left) := by
        funext z
        rw [ofSection_pull (p := p_bc) (pullChart p_ext w k),
          ofSection_pull (p := p_ext) (w k)]
        have h1 : (e_B z).left ≫ p_bc.left ≫ p_ext.left =
            (T.uniformisation.expMap z).left ≫
              ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left := by
          rw [he_B_left]
          change (((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_B.left) ≫
              p_bc.left ≫ p_ext.left = _
          rw [Category.assoc, Category.assoc]
          exact congrArg ((T.uniformisation.expMap z).left ≫ ·) he₁_left
        have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
          (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η))
          (T.uniformisation.expMap z)
        rw [Category.assoc, h1]
        exact congrArg (PointFn.ofSection (w k) (of ℂ)) h2.symm
      rw [hfun]
      have hd := congrFun (T.deriv (Pi.single i₁ 1)) k
      simp only [chartDeriv, Matrix.one_mulVec, Pi.single_apply] at hd
      exact hd
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    have hchain := fderiv_chart_comp_hom_eq_mulVec f₀ hz_B hz_tw emb₀.toRingHom e_B he_B_hol
      (Pi.single i₁ 1)
    funext j
    have hchain_j := congrFun hchain j
    have hLHS :
        fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_ext w j) (of ℂ)
            (e_B z ≫ f₀).left) 0 (Pi.single i₁ 1) =
          T.homTangent η' f (Pi.single i₁ 1) j := by
      have hfun :
          (fun z ↦ PointFn.ofSection (pullChart p_ext w j) (of ℂ) (e_B z ≫ f₀).left) =
          fun z ↦ PointFn.ofSection (w j) (of ℂ)
            ((T.uniformisation.expMap z ≫ f).left ≫
              ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left) := by
        funext z
        rw [ofSection_pull (p := p_ext) (w j)]
        exact congrArg (PointFn.ofSection (w j) (of ℂ)) (hcomp_left z)
      rw [hfun]
      rfl
    rw [← hLHS, hchain_j]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hder_B]
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, mul_one, LinearMap.toMatrix'_apply]
      change emb₀ (Tmap (Pi.single i₁ 1) j) = (Pi.single i₂ (emb (a_O : L)) : P.Φ s → ℂ) j
      rw [hT_single]
      by_cases hji : j = i₂
      · subst hji; simp [emb₀, ha_val]
      · simp [Pi.single_eq_of_ne hji]
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  -- Deduce `(a_O : L) ≠ 0` automatically from `q ≠ 0` and `scaleRatio_of_polarizedHom` at `emb = L.val`!
  have ha_ne : (a_O : L) ≠ 0 := by
    intro h0
    let emb1 : L →ₐ[ℚ] ℂ := L.val
    obtain ⟨f, hf_add, hf_pol, hf_tan⟩ := hgeom emb1
    have hratio := S.scaleRatio_of_polarizedHom powers hw dual _ _ f q hf_pol i₁ i₂
      (emb1 (a_O : L)) hf_tan
    rw [h0, map_zero, norm_zero, zero_pow (by norm_num), zero_mul] at hratio
    have hscale_ne : (S.reciprocityWeil powers hw dual
        (emb1.comp (IntermediateField.inclusion extK)).toRingHom).scale i₁ ≠ 0 := by
      let W := S.reciprocityWeil powers hw dual (emb1.comp (IntermediateField.inclusion extK)).toRingHom
      let := W.weil
      exact inv_ne_zero (mul_ne_zero (mul_ne_zero
        ((S.reciprocityPeriods powers hw dual _).val.vector_ne i₁)
        ((map_ne_zero _).mpr ((map_ne_zero _).mpr W.correction.ne_zero)))
        (New.scaleIdele_fst_ne_zero _))
    have hrhs_ne : (q : ℝ) * ‖(S.reciprocityWeil powers hw dual
        (emb1.comp (IntermediateField.inclusion extK)).toRingHom).scale i₁‖ ^ 2 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hq) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hscale_ne))
    exact hrhs_ne hratio.symm
  exact ⟨a_O, ha_ne, hgeom⟩

/-- **Exact component-average difference for ANY degree-`q` (`q ≠ 0`) integral polarized CM isogeny
`f₀ : B_L ⟶ A_L` over `Spec (𝓞 L)`:**
produces `a : 𝓞 L`, `(a : L) ≠ 0`, with
`avgOverComplexEmbs TM.K (log ‖scale · i₂‖²) - avgOverComplexEmbs TM.K (log ‖scale · i₁‖²) =
  Real.log q - 2 / [L : ℚ] * Real.log |Nm_{L/ℚ}(a)|`
(ZERO `R_emb`, ZERO `∀ emb`, ZERO `homTangent`, ZERO `a ≠ 0` hypothesis!). -/
theorem avg_log_scale_sub_of_integral_polarized_cmIsogeny
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (extK : TM.K ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion extK).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion extK).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    (f₀ : B_L ⟶ A_L) [IsAdditive f₀]
    (hf₀_smul : letI := hModB; letI := hModA_tw
      ∀ {T : Over (Spec (of (𝓞 L)))} (a : 𝓞 (P.E s)) (y : T ⟶ B_L), (a • y) ≫ f₀ = a • (y ≫ f₀))
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion extK).toRingHom)))
    (q : ℕ) (hq : q ≠ 0)
    (hpol : (S.principal.line.pull (f₀.left ≫ p_ext.left)).picClass =
      q • (S.principal.line.pull (p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : TM.K, Pi.single i₁ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (h_eig₂ : ∀ y : TM.K, Pi.single i₂ y ∈ lieLattice S.principal.group w ↔
      y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      let emb (τ : P.Φ s) : P.E s →+* TM.K :=
        letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
        RingHom.codRestrict (Φ τ) TM.K.toSubring
          (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual τ)
      α ((IntermediateField.inclusion extK) (emb i₁ (a : P.E s))) =
        (IntermediateField.inclusion extK) (emb i₂ (g (a : P.E s)))) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (r : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale r‖ ^ 2)
    ∃ a : 𝓞 L, (a : L) ≠ 0 ∧
      avgOverComplexEmbs TM.K (fun η ↦ μ η i₂) - avgOverComplexEmbs TM.K (fun η ↦ μ η i₁) =
        Real.log q - 2 / Module.finrank ℚ L * Real.log |(Algebra.norm ℚ (a : L) : ℝ)| := by
  intro μ
  obtain ⟨a, ha_ne, hgeom⟩ :=
    exists_polarizedHom_rows_of_integral_cmIsogeny S powers hw dual extK α g hsmA
      hModA hModB hModA_tw hp_ext hp_bc f₀ hf₀_smul hz_tw q hq hpol i₁ i₂ h_eig₁ h_eig₂ hΦ_eq
  let perm : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ emb.comp α.symm.toAlgHom
      invFun := fun emb ↦ emb.comp α.toAlgHom
      left_inv := fun emb ↦ by ext x; simp
      right_inv := fun emb ↦ by ext x; simp }
  exact ⟨a, ha_ne,
    S.avg_log_scale_sub_of_polarizedHom powers hw dual extK perm q hq (a : L) ha_ne i₁ i₂ hgeom⟩

end IntegralPolarizedIsogeny

end ERH.MarkedPolarizedGenericTwist
