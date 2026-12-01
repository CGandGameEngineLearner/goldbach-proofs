import Lib.Shimura.WeakNeron.Group.TranslationUnion
import Lib.Shimura.AbelianScheme.SmoothGroupModel
import Lib.Shimura.AbelianScheme.CubeAbelianGeometry

/-! # A smooth connected additive model from a strict birational law -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AddMonObj AddGrpObj AlgebraicGeometry
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
section
namespace New.WeakNeron.StrictGrp
open LocalPoints

section Basic
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K] {A A' A'' : Over (Spec (.of K))}

theorem isPullback_j (M : Model R A) : IsPullback M.j A.hom M.Y.hom (specMap (algebraMap R K)) := by
  have : IsIso M.e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map M.e.inv))
  have h : IsPullback M.e.inv.left A.hom (pullback.snd M.Y.hom (specMap (algebraMap R K))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w M.e.inv).trans (Category.comp_id _).symm⟩
  simpa [Model.j] using h.paste_horiz (IsPullback.of_hasPullback M.Y.hom (specMap (algebraMap R K)))

theorem j_comm (M : Model R A) (N : Model R A') (f : A ⟶ A') (g : M.Y ⟶ N.Y)
    (h : M.e.inv ≫ (Over.pullback (specMap (algebraMap R K))).map g = f ≫ N.e.inv) : M.j ≫ g.left = f.left ≫ N.j := by
  have h2 := congrArg (fun q => q.left ≫ pullback.fst N.Y.hom (specMap (algebraMap R K))) h
  have h4 : ((Over.pullback (specMap (algebraMap R K))).map g).left ≫ pullback.fst N.Y.hom (specMap (algebraMap R K))
      = pullback.fst M.Y.hom (specMap (algebraMap R K)) ≫ g.left := pullback.lift_fst _ _ _
  simp only [Over.comp_left, Category.assoc] at h2
  unfold Model.j
  rw [Category.assoc]
  exact (congrArg (fun q => M.e.inv.left ≫ q) h4).symm.trans h2

theorem prod_j_fst (M : Model R A) (N : Model R A') :
    (M.prod N).j ≫ (fst M.Y N.Y).left = (fst A A').left ≫ M.j :=
  j_comm (M.prod N) M (fst A A') (fst M.Y N.Y) (by simp [Model.prod])

theorem prod_j_snd (M : Model R A) (N : Model R A') :
    (M.prod N).j ≫ (snd M.Y N.Y).left = (snd A A').left ≫ N.j :=
  j_comm (M.prod N) N (snd A A') (snd M.Y N.Y) (by simp [Model.prod])

theorem twist_j (M : Model R A) (f : A ≅ A') : (M.twist f).j = f.inv.left ≫ M.j := by simp [Model.twist, Model.j]

theorem twist_comm {M : Model R A} {N : Model R A'} {f : A ≅ A'} {g : M.Y.left ⟶ N.Y.left}
    (h : (M.twist f).j ≫ g = N.j) : M.j ≫ g = f.hom.left ≫ N.j := by
  rw [← h, twist_j, Category.assoc, ← Category.assoc f.hom.left, ← Over.comp_left, f.hom_inv_id, Over.id_left,
    Category.id_comp]

theorem prod_comm {B B' : Over (Spec (.of K))} {M : Model R A} {N : Model R A'} {P : Model R B} {Q : Model R B'}
    {f : A ⟶ B} {f' : A' ⟶ B'} {g : M.Y ⟶ P.Y} {g' : N.Y ⟶ Q.Y} (h : M.j ≫ g.left = f.left ≫ P.j)
    (h' : N.j ≫ g'.left = f'.left ≫ Q.j) :
    (M.prod N).j ≫ (g ⊗ₘ g').left = (f ⊗ₘ f').left ≫ (P.prod Q).j := by
  apply Over.tensorObj_ext
  · change (_ ≫ _) ≫ (fst P.Y Q.Y).left = (_ ≫ _) ≫ (fst P.Y Q.Y).left
    rw [Category.assoc, Category.assoc, prod_j_fst, ← Over.comp_left, tensorHom_fst, Over.comp_left,
      ← Category.assoc, prod_j_fst, Category.assoc, h, ← Category.assoc, ← Category.assoc, ← Over.comp_left,
      ← Over.comp_left, tensorHom_fst]
  · change (_ ≫ _) ≫ (snd P.Y Q.Y).left = (_ ≫ _) ≫ (snd P.Y Q.Y).left
    rw [Category.assoc, Category.assoc, prod_j_snd, ← Over.comp_left, tensorHom_snd, Over.comp_left,
      ← Category.assoc, prod_j_snd, Category.assoc, h', ← Category.assoc, ← Category.assoc, ← Over.comp_left,
      ← Over.comp_left, tensorHom_snd]

theorem defAt_of_chart {G : Model R A} {N : Model R A'} {φ : A ⟶ A'} {W V : Scheme.{0}} (w : W ⟶ G.Y.left)
    [IsOpenImmersion w] {v : V ⟶ W} {u : V ⟶ A.left} (hp : IsPullback v u w G.j) (h : W ⟶ N.Y.left)
    (h₁ : h ≫ N.Y.hom = w ≫ G.Y.hom) (h₂ : v ≫ h = u ≫ φ.left ≫ N.j) {y : G.Y.left} (hy : y ∈ Set.range w) :
    DefAt G N φ y := by
  refine ⟨w.opensRange, w.isoOpensRange.inv ≫ h, hy, ?_, ?_⟩
  · rw [Category.assoc, h₁, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  · have e : (G.j ∣_ w.opensRange ≫ w.isoOpensRange.inv) ≫ w = (G.j ⁻¹ᵁ w.opensRange).ι ≫ G.j := by
      rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι]
    rw [← Category.assoc, ← hp.lift_fst _ _ e, Category.assoc, h₂, ← Category.assoc, hp.lift_snd]

theorem isPullback_of_comm {M : Model R A} {G : Model R A'} {f : A ≅ A'} {g : M.Y ⟶ G.Y}
    (h : M.j ≫ g.left = f.hom.left ≫ G.j) : IsPullback M.j f.hom.left g.left G.j := by
  have h₁ := isPullback_j M
  rw [← Over.w f.hom, ← Over.w g] at h₁
  exact IsPullback.of_bot h₁ h (isPullback_j G)

theorem defAt_transport {M : Model R A} {G : Model R A'} {N N' : Model R A''} {f : A ≅ A'} {g : M.Y ⟶ G.Y}
    [IsOpenImmersion g.left] (h : M.j ≫ g.left = f.hom.left ≫ G.j) {ψ : A ⟶ A''} {φ : A' ⟶ A''} {t : A'' ⟶ A''}
    {T : N.Y ⟶ N'.Y} (hT : N.j ≫ T.left = t.left ≫ N'.j) (e : ψ ≫ t = f.hom ≫ φ) {x : M.Y.left}
    (hx : DefAt M N ψ x) : DefAt G N' φ (g.left x) := by
  obtain ⟨U, k, hU, h₁, h₂⟩ := hx
  refine defAt_of_chart (U.ι ≫ g.left) (v := M.j ∣_ U) (u := (M.j ⁻¹ᵁ U).ι ≫ f.hom.left)
    ((isPullback_morphismRestrict M.j U).paste_vert (isPullback_of_comm h)) (k ≫ T.left) ?_ ?_ ⟨⟨x, hU⟩, rfl⟩
  · rw [Category.assoc, Over.w T, h₁, Category.assoc, Over.w g]
  · rw [← Category.assoc, h₂, Category.assoc, Category.assoc, hT, ← Category.assoc ψ.left, ← Over.comp_left, e]
    simp

theorem isOpen_defAt (M : Model R A) (N : Model R A') (f : A ⟶ A') : IsOpen {x | DefAt M N f x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, g, hx, h⟩
  exact ⟨U, fun y hy => ⟨U, g, hy, h⟩, U.isOpen, hx⟩

variable [IsDomain R]

theorem mem_range_generic [IsDiscreteValuationRing R] [IsFractionRing R K] (p : Spec (.of R))
    (hp : p ≠ IsLocalRing.closedPoint R) : p ∈ Set.range (specMap (algebraMap R K)) := by
  refine ⟨(⊥ : PrimeSpectrum K), PrimeSpectrum.ext ?_⟩
  have h : p.asIdeal = ⊥ := by
    by_contra h
    exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal h)))
  rw [h]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)

theorem defAt_generic [IsDiscreteValuationRing R] [IsFractionRing R K] (M : Model R A) (N : Model R A') (f : A ⟶ A')
    {x : M.Y.left} (hx : x ∉ M.sp) : DefAt M N f x := by
  have := isOpenImmersion_spMap_of_isDiscreteValuationRing R K
  have : IsOpenImmersion M.j := MorphismProperty.of_isPullback (isPullback_j M).flip this
  refine defAt_of_chart M.j (v := 𝟙 _) (u := 𝟙 _) (IsKernelPair.id_of_mono _) (f.left ≫ N.j) ?_ (by simp) ?_
  · rw [Category.assoc, N.j_hom, M.j_hom, ← Category.assoc, Over.w f]
  · obtain ⟨q, hq⟩ := mem_range_generic (K := K) (M.Y.hom x) hx
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_j M) x q hq.symm
    exact ⟨z, hz⟩

omit [IsDomain R] in
theorem ext_section [IsFractionRing R K] {Y : Over (Spec (.of R))} [IsSeparated Y.hom] {f g : 𝟙_ (Over (Spec (.of R))) ⟶ Y}
    (h : specMap (algebraMap R K) ≫ f.left = specMap (algebraMap R K) ≫ g.left) : f = g := by
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap R K)) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap (CommRingCat.ofHom (algebraMap R K)) (IsFractionRing.injective R K)
  exact Over.OverMorphism.ext (ModelDescent.hom_ext_of_dominant Y.hom (by rw [Over.w, Over.w]) _ h)

end Basic

section Transl
variable {K : Type} [Field K] {A : Over (Spec (.of K))} [AddObj A]

theorem comp_transl {T : Over (Spec (.of K))} (x : T ⟶ A) (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    x ≫ (transl a).hom = (toUnit T ≫ a) + x := by simp [transl, comp_add, _root_.add_comm, ← Category.assoc, toUnit_unique (x ≫ toUnit A) (toUnit T)]

theorem transl_hom (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) : (transl a).hom = (toUnit A ≫ a) + 𝟙 A := _root_.add_comm ..

theorem transl_mul (a b : 𝟙_ (Over (Spec (.of K))) ⟶ A) : (transl a).hom ≫ (transl b).hom = (transl (a + b)).hom := by rw [comp_transl, transl_hom, transl_hom, comp_add, ← _root_.add_assoc, _root_.add_comm (toUnit A ≫ b)]

theorem transl_one : (transl (0 : 𝟙_ (Over (Spec (.of K))) ⟶ A)).hom = 𝟙 A := by rw [transl_hom, AddMonObj.comp_zero, _root_.zero_add]

theorem transl_inv (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) : (transl a).inv = (transl (-a)).hom := rfl

theorem pt_transl (a b : 𝟙_ (Over (Spec (.of K))) ⟶ A) : a ≫ (transl b).hom = b + a := by rw [comp_transl, toUnit_unit, Category.id_comp]

theorem mul_transl (a b : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    σ[A] ≫ (transl (a + b)).hom = (tensorIso (transl a) (transl b)).hom ≫ σ[A] := by
  have h : (tensorIso (transl a) (transl b)).hom = lift (fst A A ≫ (transl a).hom) (snd A A ≫ (transl b).hom) := by
    ext <;> simp
  have h' : σ[A] = fst A A + snd A A := by rw [Hom.add_def, lift_fst_snd, Category.id_comp]
  rw [h, ← Hom.add_def, comp_transl, comp_transl, comp_transl, h', comp_add]
  abel

theorem inv_transl (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) : (-𝟙 A) ≫ (transl (-a)).hom = (transl a).hom ≫ (-𝟙 A) := by
  rw [comp_transl, comp_neg, transl_hom, comp_neg, Category.comp_id, neg_add_rev]
  exact _root_.add_comm ..


end Transl

section Special
variable {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K] {A : Over (Spec (.of K))}

theorem exists_section (h : SH R K) (M : Model R A) {S : Set M.Y.left} (hS : IsLocallyClosed S)
    (hne : (S ∩ M.sp).Nonempty) : ∃ s : 𝟙_ (Over (Spec (.of R))) ⟶ M.Y, s.left (IsLocalRing.closedPoint R) ∈ S := by
  obtain ⟨-, hH, hk, -⟩ := h
  have := M.smooth
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  obtain ⟨x, hxS, hx⟩ := hne
  obtain ⟨z, rfl⟩ := (range_fst_residue M.Y.hom).ge hx
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd M.Y.hom r)
  obtain ⟨c, hcS, hc⟩ := nonempty_inter_closedPoints (Z := pullback.fst M.Y.hom r ⁻¹' S) ⟨z, hxS⟩
    (hS.preimage (pullback.fst M.Y.hom r).continuous)
  obtain ⟨⟨s, hs⟩, e⟩ := reducePoint_residue_surjective M.Y.hom R (𝟙 _)
    ⟨pointOfClosedPoint (pullback.snd M.Y.hom r) c hc ≫ pullback.fst M.Y.hom r, by
      rw [Category.assoc, pullback.condition, pointOfClosedPoint_comp_assoc, Category.comp_id]⟩
  refine ⟨Over.homMk s hs, ?_⟩
  have e₁ : r ≫ s = pointOfClosedPoint (pullback.snd M.Y.hom r) c hc ≫ pullback.fst M.Y.hom r := congrArg Subtype.val e
  have e₂ : s (r (IsLocalRing.closedPoint _)) = pullback.fst M.Y.hom r c := by
    rw [← Scheme.Hom.comp_apply, e₁, Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
  have e₃ : r (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint R := IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  rw [e₃] at e₂
  change s _ ∈ S
  rw [e₂]; exact hcS

theorem connectedSpace_of_factor {X S S' P Z : Scheme.{0}} {f : X ⟶ S} {i : S' ⟶ S} {p : P ⟶ X} {q : P ⟶ S'}
    (hP : IsPullback p q f i) [hq : GeometricallyConnected q] {L : Type} [Field L] (y : Spec (.of L) ⟶ S') {a : Z ⟶ X}
    {b : Z ⟶ Spec (.of L)} (hZ : IsPullback a b f (y ≫ i)) : ConnectedSpace Z :=
  hq.geometrically_connectedSpace y _ _
    (IsPullback.of_right (by rw [hP.lift_fst]; exact hZ) (hP.lift_snd _ _ (by simpa using hZ.w)) hP)

theorem geometricallyConnected (h : SH R K) (M : Model R A) (hM : M.Irr) [GeometricallyConnected A.hom] :
    GeometricallyConnected M.Y.hom := by
  obtain ⟨hD, -, hk, hF⟩ := h
  have := M.smooth
  refine ⟨fun L _ y Z a b hZ => ?_⟩
  by_cases hy : y (IsLocalRing.closedPoint L) = IsLocalRing.closedPoint R
  · let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    have hr : IsClosedImmersion r := .spec_of_surjective _ IsLocalRing.residue_surjective
    have : IrreducibleSpace ↥(pullback M.Y.hom r) := by
      have he := (pullback.fst M.Y.hom r).isClosedEmbedding.isEmbedding
      have h₁ : IsIrreducible (Set.range (pullback.fst M.Y.hom r)) := by
        rw [range_fst_residue]; exact hM
      have := Subtype.irreducibleSpace h₁
      exact he.toHomeomorph.irreducibleSpace_iff.2 this
    have h₂ := geometricallyIrreducible_of_isAlgClosed (pullback.snd M.Y.hom r)
    have : GeometricallyConnected (pullback.snd M.Y.hom r) := ⟨fun L _ y Z a b hZ => by
      have : IrreducibleSpace Z := h₂.geometrically_irreducibleSpace y a b hZ
      infer_instance⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective y
    have hl : IsLocalHom φ.hom := (IsLocalRing.isLocalHom_iff_comap_closedPoint _).2 hy
    have e : Spec.map φ = specMap (IsLocalRing.ResidueField.lift φ.hom) ≫ r := by
      rw [← Spec.map_comp]; congr 1
    rw [e] at hZ
    exact connectedSpace_of_factor (IsPullback.of_hasPullback _ _) _ hZ
  · have := isOpenImmersion_spMap_of_isDiscreteValuationRing R K
    have hr : Set.range y ⊆ Set.range (specMap (algebraMap R K)) := by
      rintro _ ⟨q, rfl⟩
      rw [Subsingleton.elim q (IsLocalRing.closedPoint L)]
      exact mem_range_generic _ hy
    rw [← IsOpenImmersion.lift_fac _ _ hr] at hZ
    exact connectedSpace_of_factor (isPullback_j M) _ hZ

end Special

theorem isOpenImmersion_tensor {S : Scheme.{0}} {X Y X' Y' : Over S} (f : X ⟶ X') (g : Y ⟶ Y')
    [IsOpenImmersion f.left] [IsOpenImmersion g.left] : IsOpenImmersion (f ⊗ₘ g).left := by rw [Over.tensorHom_left]; infer_instance

theorem mem_range_tensor {S : Scheme.{0}} {X Y X' Y' : Over S} (f : X ⟶ X') (g : Y ⟶ Y') (z : (X' ⊗ Y').left)
    (h₁ : (fst X' Y').left z ∈ Set.range f.left) (h₂ : (snd X' Y').left z ∈ Set.range g.left) :
    z ∈ Set.range (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]
  exact (Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _).ge ⟨h₁, h₂⟩

end New.WeakNeron.StrictGrp

open New.WeakNeron.StrictGrp in
/-- Globalize a strict birational law and extend its admissible translations to sections. -/
theorem New.WeakNeron.exists_group_of_strict (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] (hSH : SH R K) (A : Over (Spec (.of K))) [hA : IsAbelianScheme A]
    (M : Model R A) (hM : Strict M) :
    ∃ (G : Model R A) (_ : AddObj G.Y) (π : (Over.map (specMap (algebraMap R K))).obj A ⟶ G.Y),
      π.left = G.j ∧ ModelDescent.AdditiveModelChange (specMap (algebraMap R K)) π ∧
      GeometricallyConnected G.Y.hom ∧ ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ A, GenIso M M (transl a).hom →
        ∃ s : 𝟙_ (Over (Spec (.of R))) ⟶ G.Y, specMap (algebraMap R K) ≫ s.left = a.left ≫ G.j := by
  have := IsAbelianScheme.isIntegral_over_field A
  obtain ⟨G, hGI, hLe, hcov, hmu⟩ := New.WeakNeron.exists_union_translates R K hSH A M hM
  have hD := hSH.1
  have hF := hSH.2.2.2
  have hMI : M.Irr := hM.1.1
  have hGs := G.smooth
  have hGp := G.sep
  have hsec := New.WeakNeron.SectionTranslation.translation_by_section R K hSH A M hM
  obtain ⟨-, hcomp, hinv, -⟩ := New.WeakNeron.GI.genIso_calculus R K hSH
  let H : (𝟙_ (Over (Spec (.of K))) ⟶ A) → Prop := fun a => GenIso M M (transl a).hom
  have H1 : H 0 := by
    obtain ⟨y, hy⟩ := hMI.nonempty
    exact ⟨y, hy, transl_one (A := A) ▸ isoAt_id M y⟩
  have Hmul : ∀ a b, H a → H b → H (a + b) := fun a b ha hb => by
    have := hcomp _ _ _ M M M _ _ hMI ha hb
    rwa [transl_mul] at this
  have Hinv : ∀ a, H a → H (-a) := fun a ha => by
    have := (hinv _ _ M M (transl a)).1 ha
    rwa [transl_inv] at this
  have hg : ∀ a, H a → ∃ g : M.Y ⟶ G.Y, IsOpenImmersion g.left ∧ M.j ≫ g.left = (transl a).hom.left ≫ G.j :=
    fun a ha => by
      obtain ⟨g, h₁, h₂⟩ := hLe a ha
      exact ⟨g, h₁, twist_comm h₂⟩
  have hc : ∀ y : G.Y.left, ∃ (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) (g : M.Y ⟶ G.Y) (x : M.Y.left), H a ∧
      IsOpenImmersion g.left ∧ M.j ≫ g.left = (transl a).hom.left ≫ G.j ∧ g.left x = y := fun y => by
    obtain ⟨a, g, ha, h₁, h₂, x, hx⟩ := hcov y
    exact ⟨a, g, x, ha, h₁, twist_comm h₂, hx⟩
  have hT : ∀ c, H c → ∃ T : G.Y ⟶ G.Y, G.j ≫ T.left = (transl c).hom.left ≫ G.j := fun c hc' => by
    refine (New.WeakNeron.existsUnique_extension_of_forall_defAt G G _ fun y => ?_).exists
    obtain ⟨a, g, x, ha, _, h, rfl⟩ := hc y
    obtain ⟨g', -, h'⟩ := hg _ (Hmul a c ha hc')
    exact defAt_transport h h' (by rw [Category.id_comp, transl_mul]) (isoAt_id M x).defAt
  obtain ⟨m, hm⟩ : ∃ m : (G.prod G).Y ⟶ G.Y, (G.prod G).j ≫ m.left = (σ[A]).left ≫ G.j := by
    refine (New.WeakNeron.existsUnique_extension_of_forall_defAt (G.prod G) G _ fun z => ?_).exists
    obtain ⟨a, g, x, ha, _, h, hx⟩ := hc ((fst G.Y G.Y).left z)
    obtain ⟨b, g', x', hb, _, h', hx'⟩ := hc ((snd G.Y G.Y).left z)
    obtain ⟨w, rfl⟩ := mem_range_tensor g g' z ⟨x, hx⟩ ⟨x', hx'⟩
    obtain ⟨T, hT⟩ := hT _ (Hmul a b ha hb)
    have := isOpenImmersion_tensor g g'
    exact defAt_transport (M := M.prod M) (G := G.prod G) (f := tensorIso (transl a) (transl b)) (g := g ⊗ₘ g')
      (prod_comm h h') hT (mul_transl a b) (hmu w)
  have hmove : ∀ (s : 𝟙_ (Over (Spec (.of R))) ⟶ M.Y) (c a : 𝟙_ (Over (Spec (.of K))) ⟶ A) (g : M.Y ⟶ G.Y),
      c.left ≫ M.j = specMap (algebraMap R K) ≫ s.left → M.j ≫ g.left = (transl a).hom.left ≫ G.j →
      specMap (algebraMap R K) ≫ (s ≫ g).left = (a + c).left ≫ G.j := fun s c a g h₁ h₂ => by
    rw [Over.comp_left, ← Category.assoc, ← h₁, Category.assoc, h₂, ← Category.assoc, ← Over.comp_left, pt_transl]
  have hsecG : ∀ a, H a → ∃ s : 𝟙_ (Over (Spec (.of R))) ⟶ G.Y, specMap (algebraMap R K) ≫ s.left = a.left ≫ G.j :=
    fun a ha => by
      obtain ⟨s, -⟩ := exists_section hSH M isOpen_univ.isLocallyClosed (by simpa using hMI.nonempty)
      obtain ⟨c, h₁, h₂, -⟩ := hsec s
      obtain ⟨g, -, h₃⟩ := hg _ (Hmul _ _ ha (Hinv _ h₂))
      exact ⟨s ≫ g, by rw [hmove s c _ g h₁ h₃, neg_add_cancel_right]⟩
  obtain ⟨i, hi⟩ : ∃ i : G.Y ⟶ G.Y, G.j ≫ i.left = ((-𝟙 A)).left ≫ G.j := by
    refine (New.WeakNeron.existsUnique_extension_of_forall_defAt G G _ fun y => ?_).exists
    by_contra hy
    have hys : y ∈ G.sp := by_contra fun h => hy (defAt_generic G G _ h)
    obtain ⟨a, g, x, ha, _, h, rfl⟩ := hc y
    have hxs : x ∈ M.sp := by
      have e : G.Y.hom (g.left x) = M.Y.hom x := by rw [← Scheme.Hom.comp_apply, Over.w g]
      exact e.symm.trans hys
    obtain ⟨s, hs⟩ := exists_section hSH M (S := g.left ⁻¹' {y | DefAt G G ((-𝟙 A)) y}ᶜ)
      ((isOpen_defAt G G _).isClosed_compl.preimage g.left.continuous).isLocallyClosed ⟨x, hy, hxs⟩
    obtain ⟨x', hx', hx''⟩ := hM.1.2.2
    obtain ⟨u, hu⟩ := exists_section hSH M (isOpen_defAt M M ((-𝟙 A))).isLocallyClosed ⟨x', hx''.defAt, hx'⟩
    obtain ⟨c, hc₁, hc₂, -⟩ := hsec s
    obtain ⟨d, hd₁, hd₂, -⟩ := hsec u
    have He := Hmul _ _ (Hmul _ _ ha hc₂) (Hinv _ hd₂)
    obtain ⟨g₁, _, h₁⟩ := hg _ He
    obtain ⟨g₂, -, h₂⟩ := hg _ (Hinv _ He)
    have e : u ≫ g₁ = s ≫ g := ext_section (K := K) (by
      rw [hmove u d _ g₁ hd₁ h₁, hmove s c _ g hc₁ h, neg_add_cancel_right])
    have e' : g₁.left (u.left (IsLocalRing.closedPoint R)) = g.left (s.left (IsLocalRing.closedPoint R)) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left, e]
    exact hs (e' ▸ defAt_transport h₁ h₂ (inv_transl _) hu)
  obtain ⟨e, he⟩ := hsecG 0 H1
  have := LocalPoints.isOpenImmersion_spMap_of_isDiscreteValuationRing R K
  let j := specMap (algebraMap R K)
  have : IsSchemeTheoreticallyDominant j :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap (CommRingCat.ofHom (algebraMap R K)) (IsFractionRing.injective R K)
  have heq := ModelDescent.GroupCoefficients.eq_sq (isPullback_j G).w
    (φ₂ := (G.prod G).j) ⟨G.prod_j_fst G, G.prod_j_snd G⟩
  obtain ⟨inst, π, hπ, hchange⟩ := ModelDescent.GroupCoefficients.descend_group_laws j
    (isPullback_j G) m i e (heq ▸ hm) (by simpa only [Hom.neg_def, Category.id_comp] using hi) (by simpa [Hom.zero_def] using he)
  exact ⟨G, inst, π, hπ, hchange, geometricallyConnected hSH G hGI, hsecG⟩
end
