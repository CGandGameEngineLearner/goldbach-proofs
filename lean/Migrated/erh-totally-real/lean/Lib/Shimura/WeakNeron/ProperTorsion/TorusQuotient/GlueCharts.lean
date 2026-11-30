import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient.InvariantLocalization

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion.ThickGlue
noncomputable def specDiagram {B₀ : Scheme.{0}} (𝒰 : Set B₀.Opens)
    (𝒜 : B₀.Opensᵒᵖ ⥤ CommRingCat.{0}) : 𝒰 ⥤ Scheme.{0} where
  obj U := Spec (𝒜.obj (Opposite.op U.1))
  map {U V} f := Spec.map (𝒜.map (homOfLE (show U.1 ≤ V.1 from f.le)).op)
  map_id U := by
    rw [← Spec.map_id, ← 𝒜.map_id]; rfl
  map_comp f g := by
    rw [← Spec.map_comp, ← 𝒜.map_comp]; rfl

noncomputable def toSpec {B₀ : Scheme.{0}} {𝒜 : B₀.Opensᵒᵖ ⥤ CommRingCat.{0}}
    (p : 𝒜 ⟶ B₀.presheaf) (U : B₀.Opens) : U.toScheme ⟶ Spec (𝒜.obj (Opposite.op U)) :=
  U.toSpecΓ ≫ Spec.map (p.app (Opposite.op U))

theorem toSpec_naturality {B₀ : Scheme.{0}} {𝒜 : B₀.Opensᵒᵖ ⥤ CommRingCat.{0}}
    (p : 𝒜 ⟶ B₀.presheaf) {U V : B₀.Opens} (h : U ≤ V) :
    B₀.homOfLE h ≫ toSpec p V = toSpec p U ≫ Spec.map (𝒜.map (homOfLE h).op) := by
  simp only [toSpec, Category.assoc]
  rw [← Spec.map_comp, p.naturality, Spec.map_comp,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
end New.WeakNeron.ProperTorsion.ThickGlue

noncomputable section
namespace New.WeakNeron.ProperTorsion.TorusQuotientGlue

set_option backward.isDefEq.respectTransparency false in
theorem exists_glue (Y : Scheme.{0}) (𝒰 : Set Y.Opens)
    (hbas : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ x : Y, x ∈ U → x ∈ V → ∃ W ∈ 𝒰, x ∈ W ∧ W ≤ U ∧ W ≤ V)
    (hc : ∀ x : Y, ∃ U : 𝒰, x ∈ U.1) (F : 𝒰 ⥤ Scheme.{0})
    (hF : ∀ {U V : 𝒰} (f : U ⟶ V), IsOpenImmersion (F.map f))
    (e : ∀ U : 𝒰, U.1.toScheme ⟶ F.obj U) (hs : ∀ U, Surjective (e U))
    (hnat : ∀ {U V : 𝒰} (h : U.1 ≤ V.1),
      Y.homOfLE h ≫ e V = e U ≫ F.map (homOfLE (show U ≤ V from h)))
    (hsat : ∀ {U V : 𝒰} (f : U ⟶ V) (x : V.1.toScheme) (z : F.obj U), F.map f z = e V x → x.1 ∈ U.1)
    {S : Scheme.{0}} (g : Y ⟶ S) (s : ∀ U, F.obj U ⟶ S) (hs₁ : ∀ {U V : 𝒰} (f : U ⟶ V), F.map f ≫ s V = s U)
    (hs₂ : ∀ U, e U ≫ s U = U.1.ι ≫ g) :
    ∃ (B : Scheme.{0}) (j : Y ⟶ B) (σ : B ⟶ S) (κ : ∀ U, F.obj U ⟶ B) (_ : ∀ U, IsOpenImmersion (κ U)),
      j ≫ σ = g ∧ (∀ U, U.1.ι ≫ j = e U ≫ κ U) ∧ (∀ U, j ⁻¹ᵁ (κ U).opensRange = U.1) ∧
      ∀ b : B, ∃ U, b ∈ (κ U).opensRange := by
  have hnat' : ∀ {U V : 𝒰} (f : U ⟶ V) (x : U.1.toScheme),
      F.map f (e U x) = e V (Y.homOfLE (show U.1 ≤ V.1 from f.le) x) := by
    intro U V f x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hnat]
    rfl
  have hnat'' : ∀ {U V : 𝒰} (f : U ⟶ V) (x : Y) (h : x ∈ U.1) (h' : x ∈ V.1),
      F.map f (e U ⟨x, h⟩) = e V ⟨x, h'⟩ := by
    intro U V f x h h'
    rw [hnat']; congr 1; apply Subtype.ext; simp
  have : (F ⋙ Scheme.forget).IsLocallyDirected := by
    constructor
    intro U V W f g x y h
    obtain ⟨⟨x, hx⟩, rfl⟩ := (e U).surjective x
    have h' : F.map f (e U ⟨x, hx⟩) = F.map g y := h
    rw [hnat'' f x hx (f.le hx)] at h'
    have hxV : x ∈ V.1 := hsat g _ y h'.symm
    obtain ⟨T, hT, hxT, h1, h2⟩ := hbas U.1 U.2 V.1 V.2 x hx hxV
    refine ⟨⟨T, hT⟩, homOfLE h1, homOfLE h2, e ⟨T, hT⟩ ⟨x, hxT⟩, hnat'' _ x hxT hx, ?_⟩
    refine (hnat'' (homOfLE (show (⟨T, hT⟩ : 𝒰) ≤ V from h2)) x hxT hxV).trans ?_
    exact (F.map g).isOpenEmbedding.injective ((hnat'' g x hxV _).trans h')
  have key2 : ∀ {U V : 𝒰} (x : U.1.toScheme) (y : F.obj V),
      colimit.ι F U (e U x) = colimit.ι F V y → x.1 ∈ V.1 := by
    intro U V x y h
    obtain ⟨W, f, g, z, h1, h2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp h
    exact g.le (hsat f x z h1)
  have hcov : TopologicalSpace.IsOpenCover (fun U : 𝒰 ↦ U.1) :=
    eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 (hc x)
  let 𝒱 : Y.OpenCover := Y.openCoverOfIsOpenCover (fun U : 𝒰 ↦ U.1) hcov
  let j : Y ⟶ colimit F := 𝒱.glueMorphisms (fun U ↦ e U ≫ colimit.ι F U) (by
    intro U V
    apply Scheme.hom_ext_of_forall
    intro x
    have hx : (pullback.fst (𝒱.f U) (𝒱.f V) x).1 = (pullback.snd (𝒱.f U) (𝒱.f V) x).1 :=
      congr($(pullback.condition (f := 𝒱.f U) (g := 𝒱.f V)) x)
    obtain ⟨W, hW, hxW, h1, h2⟩ := hbas U.1 U.2 V.1 V.2 _ (pullback.fst (𝒱.f U) (𝒱.f V) x).2
      (hx ▸ (pullback.snd (𝒱.f U) (𝒱.f V) x).2)
    let α : W.toScheme ⟶ pullback (𝒱.f U) (𝒱.f V) :=
      pullback.lift (Y.homOfLE h1) (Y.homOfLE h2) ((Y.homOfLE_ι h1).trans (Y.homOfLE_ι h2).symm)
    have hα1 : α ≫ pullback.fst _ _ = Y.homOfLE h1 := pullback.lift_fst _ _ _
    have hα2 : α ≫ pullback.snd _ _ = Y.homOfLE h2 := pullback.lift_snd _ _ _
    have : IsOpenImmersion (α ≫ pullback.fst _ _) := by rw [hα1]; infer_instance
    have : IsOpenImmersion α := .of_comp _ (pullback.fst _ _)
    refine ⟨α.opensRange, ⟨⟨_, hxW⟩, ?_⟩, ?_⟩
    · apply (pullback.fst (𝒱.f U) (𝒱.f V)).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hα1]
      exact Subtype.ext (Scheme.homOfLE_apply _ _)
    · rw [← cancel_epi α.isoOpensRange.hom]
      simp only [Scheme.Hom.isoOpensRange_hom_ι_assoc]
      rw [reassoc_of% hα1, reassoc_of% hα2, reassoc_of% (hnat (U := ⟨W, hW⟩) (V := U) h1),
        reassoc_of% (hnat (U := ⟨W, hW⟩) (V := V) h2), colimit.w, colimit.w])
  have hj : ∀ U : 𝒰, U.1.ι ≫ j = e U ≫ colimit.ι F U := fun U ↦ 𝒱.ι_glueMorphisms _ _ U
  have hj' : ∀ (U : 𝒰) (x : U.1.toScheme), j x.1 = colimit.ι F U (e U x) := fun U x ↦
    congr($(hj U) x)
  let c : Cocone F := ⟨S, ⟨s, fun U V f => (hs₁ f).trans (Category.comp_id _).symm⟩⟩
  refine ⟨colimit F, j, colimit.desc F c, colimit.ι F, inferInstance, ?_, hj, fun U => ?_, fun b => ?_⟩
  · refine 𝒱.hom_ext _ _ fun U => ?_
    change U.1.ι ≫ _ = U.1.ι ≫ _
    rw [reassoc_of% (hj U), colimit.ι_desc, hs₂]
  · ext x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨V, hV⟩ := hc x
      exact key2 ⟨x, hV⟩ y (hy.trans (hj' V ⟨x, hV⟩)).symm
    · intro hx
      exact ⟨_, (hj' U ⟨x, hx⟩).symm⟩
  · obtain ⟨U, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F b
    exact ⟨U, x, rfl⟩

open ThickGlue in
set_option backward.isDefEq.respectTransparency false in
theorem exists_scheme (Y : Scheme.{0}) (𝒰 : Set Y.Opens) (hc : ∀ x : Y, ∃ U : 𝒰, x ∈ U.1)
    (𝒜 : Y.Opensᵒᵖ ⥤ CommRingCat.{0}) (p : 𝒜 ⟶ Y.presheaf)
    (hbo : ∀ U ∈ 𝒰, ∀ a : 𝒜.obj (op U), Y.basicOpen ((p.app (op U)).hom a) ∈ 𝒰)
    (hbas : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ x : Y, x ∈ U → x ∈ V → ∃ a : 𝒜.obj (op U),
      x ∈ Y.basicOpen ((p.app (op U)).hom a) ∧ Y.basicOpen ((p.app (op U)).hom a) ≤ V)
    (hsu : ∀ U ∈ 𝒰, Surjective (toSpec p U))
    (hloc : ∀ U ∈ 𝒰, ∀ (a : 𝒜.obj (op U)) (W : Y.Opens) (_ : W = Y.basicOpen ((p.app (op U)).hom a)) (h : W ≤ U),
      IsOpenImmersion (Spec.map (𝒜.map (homOfLE h).op)))
    {S : Scheme.{0}} [IsAffine S] (g : Y ⟶ S) (β : ∀ U, Γ(S, ⊤) ⟶ 𝒜.obj (op U))
    (hβ : ∀ (U V : Y.Opens) (h : U ≤ V), β V ≫ 𝒜.map (homOfLE h).op = β U)
    (hβ' : ∀ U, β U ≫ p.app (op U) = g.appLE ⊤ U le_top) :
    ∃ (B : Scheme.{0}) (j : Y ⟶ B) (σ : B ⟶ S), j ≫ σ = g ∧ ∀ b : B, ∃ (V : B.Opens), b ∈ V ∧ IsAffineOpen V ∧
      j ⁻¹ᵁ V ∈ 𝒰 ∧ ∃ φ : Γ(B, V) ≅ 𝒜.obj (op (j ⁻¹ᵁ V)), φ.hom ≫ p.app _ = j.app V := by
  have hnat : ∀ {U V : Y.Opens} (h : U ≤ V) (x : Y) (hx : x ∈ U) (hx' : x ∈ V),
      Spec.map (𝒜.map (homOfLE h).op) (toSpec p U ⟨x, hx⟩) = toSpec p V ⟨x, hx'⟩ := fun {U V} h x hx hx' => by
    refine Eq.trans congr($(toSpec_naturality p h) ⟨x, hx⟩).symm ?_
    rw [Scheme.Hom.comp_apply]
    congr 1
    exact Subtype.ext (Scheme.homOfLE_apply _ _)
  have hfib : ∀ (V : Y.Opens) (a : 𝒜.obj (op V)) (x : V.toScheme),
      x.1 ∈ Y.basicOpen ((p.app (op V)).hom a) ↔ toSpec p V x ∈ PrimeSpectrum.basicOpen a := fun V a x =>
    (SetLike.ext_iff.1 (Scheme.Opens.toSpecΓ_preimage_basicOpen V ((p.app (op V)).hom a)) x).symm
  have hres : ∀ {U V : Y.Opens} (h : U ≤ V) (a : 𝒜.obj (op V)), Y.basicOpen ((p.app (op V)).hom a) ≤ U →
      Y.basicOpen ((p.app (op V)).hom a) = Y.basicOpen ((p.app (op U)).hom ((𝒜.map (homOfLE h).op).hom a)) :=
    fun {U V} h a hf => by
      have := congr($(p.naturality (homOfLE h).op).hom a)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      rw [this, Scheme.basicOpen_res]
      exact (inf_eq_right.mpr hf).symm
  have hopen : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ h : U ≤ V,
      IsOpenImmersion (Spec.map (𝒜.map (homOfLE h).op)) := by
    intro U hU V hV h
    have := hsu U hU
    apply IsOpenImmersion.of_forall_source_exists
    · intro x y hxy
      obtain ⟨⟨x, hx⟩, rfl⟩ := (toSpec p U).surjective x
      obtain ⟨⟨y, hy⟩, rfl⟩ := (toSpec p U).surjective y
      rw [hnat h x hx (h hx), hnat h y hy (h hy)] at hxy
      obtain ⟨a, hxa, ha⟩ := hbas V hV U hU x (h hx) hx
      have hya : y ∈ Y.basicOpen ((p.app (op V)).hom a) :=
        (hfib V a ⟨y, h hy⟩).2 (hxy ▸ (hfib V a ⟨x, h hx⟩).1 hxa)
      have := hloc V hV a _ rfl (ha.trans h)
      rw [← hnat (ha.trans h) x hxa, ← hnat (ha.trans h) y hya] at hxy
      rw [← hnat ha x hxa, ← hnat ha y hya, (Spec.map _).isOpenEmbedding.injective hxy]
    · intro x
      obtain ⟨⟨x, hx⟩, rfl⟩ := (toSpec p U).surjective x
      obtain ⟨a, hxa, ha⟩ := hbas V hV U hU x (h hx) hx
      refine ⟨_, _, hloc U hU _ _ (hres h a ha) ha, ⟨toSpec p _ ⟨x, hxa⟩, hnat _ _ _ _⟩, ?_⟩
      rw [← Spec.map_comp, ← 𝒜.map_comp]
      exact hloc V hV a _ rfl (ha.trans h)
  obtain ⟨B, j, σ, κ, hκ, h0, h1, h2, h3⟩ := exists_glue Y 𝒰
    (fun U hU V hV x hxU hxV ↦ by
      obtain ⟨a, hxa, ha⟩ := hbas U hU V hV x hxU hxV
      exact ⟨_, hbo U hU a, hxa, Y.basicOpen_le _, ha⟩) hc (specDiagram 𝒰 𝒜)
    (fun {U V} f ↦ hopen _ U.2 _ V.2 f.le) (fun U ↦ toSpec p U.1)
    (fun U ↦ hsu _ U.2) (fun h ↦ toSpec_naturality p h)
    (fun {U V} f x z hz => by
      have := hsu _ U.2
      obtain ⟨⟨y, hy⟩, rfl⟩ := (toSpec p U.1).surjective z
      have e := (hnat f.le y hy (f.le hy)).symm.trans hz
      obtain ⟨a, hya, ha⟩ := hbas _ V.2 _ U.2 y (f.le hy) hy
      exact ha ((hfib _ a x).2 (e ▸ (hfib _ a ⟨y, f.le hy⟩).1 hya)))
    g (fun U => Spec.map (β U.1) ≫ (isAffineOpen_top S).fromSpec)
    (fun {U V} f => by
      change Spec.map _ ≫ _ = _
      rw [← Spec.map_comp_assoc, hβ])
    (fun U => by
      rw [toSpec, Category.assoc, ← Spec.map_comp_assoc, hβ', Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
        IsAffineOpen.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι])
  refine ⟨B, j, σ, h0, fun b => ?_⟩
  obtain ⟨⟨U, h⟩, hb⟩ := h3 b
  have : IsAffine ((specDiagram 𝒰 𝒜).obj ⟨U, h⟩) := inferInstanceAs (IsAffine (Spec _))
  have hU : j ⁻¹ᵁ (κ ⟨U, h⟩).opensRange = U := h2 ⟨U, h⟩
  refine ⟨_, hb, isAffineOpen_opensRange _, hU.symm ▸ h, ?_⟩
  generalize hV : (κ ⟨U, h⟩).opensRange = V at hU
  subst hU
  have hle : ⊤ ≤ (κ ⟨_, h⟩) ⁻¹ᵁ V := by
    intro x _
    have : κ ⟨_, h⟩ x ∈ (κ ⟨_, h⟩).opensRange := ⟨x, rfl⟩
    rwa [hV] at this
  have hiso : IsIso ((κ ⟨_, h⟩).appLE V ⊤ hle) := by
    have := (κ ⟨_, h⟩).isIso_app V hV.ge
    have : IsIso (homOfLE hle) := homOfLE_isIso_of_eq _ (top_le_iff.mp hle).symm
    rw [Scheme.Hom.appLE]
    infer_instance
  refine ⟨asIso ((κ ⟨_, h⟩).appLE V ⊤ hle) ≪≫ Scheme.ΓSpecIso _, ?_⟩
  have e1 : (j ⁻¹ᵁ V).ι ≫ j = (j ⁻¹ᵁ V).toSpecΓ ≫ Spec.map (p.app _) ≫ κ ⟨_, h⟩ := by
    simpa [toSpec] using h1 ⟨_, h⟩
  have hle' : ⊤ ≤ ((j ⁻¹ᵁ V).ι ≫ j) ⁻¹ᵁ V := fun x _ ↦ x.2
  have e2 : ((j ⁻¹ᵁ V).ι ≫ j).appLE V ⊤ hle' =
    ((j ⁻¹ᵁ V).toSpecΓ ≫ Spec.map (p.app _) ≫ κ ⟨_, h⟩).appLE V ⊤ (e1 ▸ hle') := by
    congr 1
  rw [← cancel_mono (j ⁻¹ᵁ V).topIso.inv]
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [← Scheme.ΓSpecIso_naturality_assoc, ← Scheme.Opens.toSpecΓ_appTop]
  refine Eq.trans ?_ (e2.symm.trans ?_)
  · simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  · rw [← Scheme.Hom.appLE_comp_appLE (j ⁻¹ᵁ V).ι j V (j ⁻¹ᵁ V) ⊤ le_rfl (fun x _ ↦ x.2),
      ← Scheme.Hom.app_eq_appLE]
    congr 1
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
    congr 1

end New.WeakNeron.ProperTorsion.TorusQuotientGlue
