import Lib.Shimura.WeakNeron.ProperTorsion.DivisiblePart

/-! # Finite kernel of a surjective endomorphism of a connected algebraic group -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

universe u

theorem ringKrullDim_eq_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro P Q hPQ
    have : P.asIdeal < Q.asIdeal := hPQ
    exact Ideal.IsIntegral.under_lt_under this
  · refine iSup_le fun l ↦ ?_
    obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective R S l.head
    have : P.asIdeal.LiesOver l.head.asIdeal := ⟨by rw [← hP]; rfl⟩
    obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

theorem trdeg_eq_of_isAlgebraic_top (R S A : Type u) [CommRing R] [Nontrivial R] [CommRing S]
    [CommRing A] [NoZeroDivisors A] [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [FaithfulSMul R S] [FaithfulSMul S A] [Algebra.IsAlgebraic S A] :
    Algebra.trdeg R A = Algebra.trdeg R S := by
  have : Nontrivial S := (FaithfulSMul.algebraMap_injective R S).nontrivial
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := S) (A := A), add_zero]

theorem exists_ringKrullDim_eq_and_trdeg_eq (k B : Type u) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] :
    ∃ d : ℕ, ringKrullDim B = d ∧ Algebra.trdeg k B = d := by
  obtain ⟨s, g, hg, hint⟩ := exists_finite_inj_algHom_of_fg k B
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨hint.to_isIntegral⟩
  refine ⟨s, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) k) B,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  · rw [trdeg_eq_of_isAlgebraic_top k (MvPolynomial (Fin s) k) B, MvPolynomial.trdeg_of_isDomain]
    simp

theorem trdeg_eq_of_locally_isStandardSmoothOfRelativeDimension {K B : Type} [Field K]
    [CommRing B] [IsDomain B] [Algebra K B] {g : ℕ}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap K B)) :
    Algebra.trdeg K B = g := by
  obtain ⟨s, hs, hP⟩ := h
  obtain ⟨t, hts, ht⟩ : ∃ t ∈ s, t ≠ 0 := by
    by_contra! hz
    have hbot : Ideal.span s = ⊥ := Ideal.span_eq_bot.mpr hz
    exact top_ne_bot (hs.symm.trans hbot)
  have hPt := hP t hts
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hPt
  have hle : Submonoid.powers t ≤ nonZeroDivisors B :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ht
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization hle
  have : Algebra.IsStandardSmooth K (Localization.Away t) := hPt.isStandardSmooth
  have hdim : ringKrullDim (Localization.Away t) = g :=
    ringKrullDim_of_isStandardSmooth (Field.toIsField K) ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr hPt)
  obtain ⟨d, hd1, hd2⟩ := exists_ringKrullDim_eq_and_trdeg_eq K (Localization.Away t)
  have hdg : d = g := by
    rw [hdim] at hd1
    exact_mod_cast hd1.symm
  have : FaithfulSMul B (Localization.Away t) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective _ hle)
  have : Algebra.IsAlgebraic B (Localization.Away t) :=
    IsLocalization.isAlgebraic _ (Submonoid.powers t)
  have : FaithfulSMul K B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K B).injective
  rw [← trdeg_eq_of_isAlgebraic_top K B (Localization.Away t), hd2, hdg]

theorem trdeg_eq_of_smoothOfRelativeDimension :
    ∀ (K : Type) [Field K] (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K)) (g : ℕ), SmoothOfRelativeDimension g f → ∀ (B : Type) [CommRing B] [Nontrivial B] [Algebra K B] (j : Spec (CommRingCat.of B) ⟶ X), IsOpenImmersion j → j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K B)) → Algebra.trdeg K B = g := by
  intro K _ X _ f g hf B _ _ _ j hj hjf
  have : IsIntegral (Spec (CommRingCat.of B)) := isIntegral_of_isOpenImmersion j
  have : IsDomain B := (affine_isIntegral_iff (CommRingCat.of B)).mp this
  have h0 : SmoothOfRelativeDimension (0 + g) (j ≫ f) := inferInstance
  rw [Nat.zero_add, hjf] at h0
  have hloc := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension g)).mp h0
  exact trdeg_eq_of_locally_isStandardSmoothOfRelativeDimension hloc

theorem eq_genericPoint {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (CommRingCat.of K)) (f : X ⟶ Y) (g : ℕ) (hX : SmoothOfRelativeDimension g (f ≫ p))
    (hY : SmoothOfRelativeDimension g p) (x : X) (hx : f x = genericPoint Y) : x = genericPoint X := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := f x) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := f ⁻¹ᵁ U) (x := x) hxU
  have hVU : V ≤ f ⁻¹ᵁ U := hVU
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  obtain ⟨α, hα⟩ := Spec.map_surjective (hU.fromSpec ≫ p)
  let φ := f.appLE U V hVU
  have sq : Spec.map φ ≫ hU.fromSpec = hV.fromSpec ≫ f := hU.SpecMap_appLE_fromSpec f hV hVU
  algebraize [α.hom, φ.hom, φ.hom.comp α.hom]
  have t₁ : Algebra.trdeg K Γ(Y, U) = g :=
    trdeg_eq_of_smoothOfRelativeDimension K Y p g hY Γ(Y, U) hU.fromSpec inferInstance hα.symm
  have t₂ : Algebra.trdeg K Γ(X, V) = g :=
    trdeg_eq_of_smoothOfRelativeDimension K X (f ≫ p) g hX Γ(X, V) hV.fromSpec inferInstance (by
      rw [← Category.assoc, ← sq, Category.assoc, ← hα, ← Spec.map_comp]; rfl)
  obtain ⟨q, rfl⟩ : x ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  have gU : hU.fromSpec (genericPoint (Spec Γ(Y, U))) = genericPoint Y := genericPoint_eq_of_isOpenImmersion _
  have gV : hV.fromSpec (genericPoint (Spec Γ(X, V))) = genericPoint X := genericPoint_eq_of_isOpenImmersion _
  have e : Spec.map φ q = genericPoint (Spec Γ(Y, U)) := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [gU, ← hx, ← Scheme.Hom.comp_apply, sq, Scheme.Hom.comp_apply]
  rw [genericPoint_eq_bot_of_affine] at e
  have e' : q.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, V)) = ⊥ := congrArg PrimeSpectrum.asIdeal e
  have : FaithfulSMul Γ(Y, U) Γ(X, V) := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← e']
    exact Ideal.ker_le_comap _
  have : FaithfulSMul K Γ(Y, U) := by
    rw [faithfulSMul_iff_algebraMap_injective]; exact RingHom.injective _
  have h := trdeg_add_eq K Γ(Y, U) (A := Γ(X, V))
  rw [t₁, t₂] at h
  have h0 : Algebra.trdeg Γ(Y, U) Γ(X, V) = 0 :=
    Cardinal.eq_of_add_eq_add_left (h.trans (add_zero _).symm) (Cardinal.natCast_lt_aleph0)
  have halg : Algebra.IsAlgebraic Γ(Y, U) Γ(X, V) := trdeg_eq_zero_iff.1 h0
  have hq : q.asIdeal = ⊥ := by
    by_contra hne
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact Ideal.under_ne_bot_of_algebraic_mem ha0 ha (halg.isAlgebraic a) e'
  rw [← gV, genericPoint_eq_bot_of_affine]
  exact congrArg _ (PrimeSpectrum.ext hq)

theorem quasiFiniteAt_genericPoint {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (CommRingCat.of K)) (f : X ⟶ Y) [LocallyOfFiniteType f] [Surjective f] (g : ℕ)
    (hX : SmoothOfRelativeDimension g (f ≫ p)) (hY : SmoothOfRelativeDimension g p) :
    f.QuasiFiniteAt (genericPoint X) := by
  obtain ⟨x, hx⟩ := f.surjective (genericPoint Y)
  obtain rfl := eq_genericPoint p f g hX hY x hx
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  have : Subsingleton (f.fiber (f (genericPoint X))) := by
    refine (f.fiberHomeo _).toEquiv.subsingleton_congr.2 ⟨fun a b => Subtype.ext ?_⟩
    exact (eq_genericPoint p f g hX hY a.1 (a.2.trans hx)).trans
      (eq_genericPoint p f g hX hY b.1 (b.2.trans hx)).symm
  exact isOpen_discrete _

theorem isIso_transl {S : Scheme.{0}} {A : Over S} [GrpObj A] (x : 𝟙_ (Over S) ⟶ A) :
    IsIso ((toUnit A ≫ x) * 𝟙 A).left := by
  have hu (t : A ⟶ A) : t ≫ toUnit A = toUnit A := toUnit_unique _ _
  suffices IsIso ((toUnit A ≫ x) * 𝟙 A) from inferInstanceAs (IsIso ((Over.forget S).map ((toUnit A ≫ x) * 𝟙 A)))
  refine ⟨(toUnit A ≫ x)⁻¹ * 𝟙 A, ?_, ?_⟩ <;>
    simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hu, Category.comp_id, inv_mul_cancel_left,
      mul_inv_cancel_left]

theorem locallyQuasiFinite_of_quasiFiniteAt {K : Type} [Field K] [IsAlgClosed K]
    {A B : Over (Spec (CommRingCat.of K))} [GrpObj A] [GrpObj B] [LocallyOfFiniteType A.hom]
    (f : A ⟶ B) [IsMonHom f] [LocallyOfFiniteType f.left] (x : A.left) (hx : f.left.QuasiFiniteAt x) :
    LocallyQuasiFinite f.left := by
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace A.hom
  let pt : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hpt (y : A.left) (hy : IsClosed ({y} : Set A.left)) : ∃ u : 𝟙_ _ ⟶ A, u.left pt = y :=
    ⟨Over.homMk (pointOfClosedPoint (K := K) A.hom y hy) (pointOfClosedPoint_comp (K := K) A.hom y hy),
      pointOfClosedPoint_apply (K := K) A.hom y hy pt⟩
  obtain ⟨a, ha, hac⟩ := nonempty_inter_closedPoints (Z := (f.left.quasiFiniteLocus : Set A.left)) ⟨x, hx⟩
    f.left.quasiFiniteLocus.isOpen.isLocallyClosed
  obtain ⟨u, rfl⟩ := hpt a hac
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  obtain ⟨b, hb, hbc⟩ := nonempty_inter_closedPoints (Z := (f.left.quasiFiniteLocus : Set A.left)ᶜ)
    (Set.nonempty_compl.2 fun h => hne (SetLike.coe_injective h))
    f.left.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨v, rfl⟩ := hpt b hbc
  have := isIso_transl (v * u⁻¹)
  have := isIso_transl ((v * u⁻¹) ≫ f)
  have e : ((toUnit A ≫ (v * u⁻¹)) * 𝟙 A) ≫ f = f ≫ ((toUnit B ≫ (v * u⁻¹) ≫ f) * 𝟙 B) := by
    rw [MonObj.mul_comp, MonObj.comp_mul f, ← Category.assoc f, toUnit_unique (f ≫ toUnit B) (toUnit A)]
    simp only [Category.assoc, Category.id_comp, Category.comp_id]
  have e₂ : u ≫ ((toUnit A ≫ (v * u⁻¹)) * 𝟙 A) = v := by
    rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (u ≫ toUnit A) (𝟙 _)]
    simp
  apply hb
  have h₁ : (f.left ≫ ((toUnit B ≫ (v * u⁻¹) ≫ f) * 𝟙 B).left).QuasiFiniteAt (u.left pt) :=
    Scheme.Hom.quasiFiniteAt_comp_iff.2 ha
  rw [← Over.comp_left, ← e, Over.comp_left, Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion,
    ← Scheme.Hom.comp_apply, ← Over.comp_left, e₂] at h₁
  exact h₁

theorem isIntegral_of_smooth_field_of_connectedSpace {k : Type} [Field k] {G : Scheme.{0}}
    (f : G ⟶ Spec (.of k)) [Smooth f] [QuasiCompact f] [ConnectedSpace G] : IsIntegral G := by
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian G := {}
  have : ∀ x : G, _root_.IsReduced (G.presheaf.stalk x) := fun x => by
    have := RegularLocal.isDomain_stalk_of_smooth_field f x
    infer_instance
  have : IsReduced G := isReduced_of_isReduced_stalk G
  have : IrreducibleSpace G := irreducibleSpace_of_isDomain_stalk _ (RegularLocal.isDomain_stalk_of_smooth_field f)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem isFinite_pullback_unit_of_surjective_on_points (k : Type) [Field k] [IsAlgClosed k]
    (G G' : Over (Spec (.of k))) [GrpObj G] [GrpObj G'] (g : ℕ) (hG : SmConn G)
    (hG' : SmConn G') (hgG : SmoothOfRelativeDimension g G.hom)
    (hgG' : SmoothOfRelativeDimension g G'.hom) (i : G ⟶ G') [IsMonHom i]
    (hpts : ∀ y : (𝟙_ (Over (Spec (.of k))) ⟶ G'), ∃ x : (𝟙_ (Over (Spec (.of k))) ⟶ G), x ≫ i = y) :
    IsFinite (pullback.snd i (η[G'] : 𝟙_ _ ⟶ G')).left := by
  unfold SmConn at hG hG'
  obtain ⟨-, hsm, hsep, hqc, hgc⟩ := hG
  obtain ⟨-, hsm', hsep', hqc', hgc'⟩ := hG'
  have hw : i.left ≫ G'.hom = G.hom := Over.w i
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  have : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))
  have : ConnectedSpace G.left := GeometricallyConnected.connectedSpace_of_subsingleton G.hom
  have : ConnectedSpace G'.left := GeometricallyConnected.connectedSpace_of_subsingleton G'.hom
  have : IsIntegral G.left := isIntegral_of_smooth_field_of_connectedSpace (k := k) G.hom
  have : IsIntegral G'.left := isIntegral_of_smooth_field_of_connectedSpace (k := k) G'.hom
  have : LocallyOfFiniteType (i.left ≫ G'.hom) := by rw [hw]; infer_instance
  have : LocallyOfFiniteType i.left := locallyOfFiniteType_of_comp i.left G'.hom
  have : Surjective i.left := surjective_of_rationalPoints i hpts
  have hq := quasiFiniteAt_genericPoint G'.hom i.left g (hw ▸ hgG) hgG'
  have : LocallyQuasiFinite i.left :=
    locallyQuasiFinite_of_quasiFiniteAt (K := k) i _ hq
  have hpb : IsPullback (pullback.fst i (η[G'] : 𝟙_ _ ⟶ G')).left
      (pullback.snd i (η[G'] : 𝟙_ _ ⟶ G')).left i.left (η[G'] : 𝟙_ _ ⟶ G').left :=
    IsPullback.map (Over.forget _) (IsPullback.of_hasPullback _ _)
  have : LocallyQuasiFinite (pullback.snd i (η[G'] : 𝟙_ _ ⟶ G')).left :=
    MorphismProperty.of_isPullback hpb ‹_›
  have hsec : (η[G'] : 𝟙_ _ ⟶ G').left ≫ G'.hom = 𝟙 _ := Over.w _
  have : IsClosedImmersion ((η[G'] : 𝟙_ _ ⟶ G').left ≫ G'.hom) := by rw [hsec]; infer_instance
  have : IsClosedImmersion (η[G'] : 𝟙_ _ ⟶ G').left := IsClosedImmersion.of_comp _ G'.hom
  have : IsClosedImmersion (pullback.fst i (η[G'] : 𝟙_ _ ⟶ G')).left :=
    MorphismProperty.of_isPullback hpb.flip ‹_›
  have hw2 : (pullback.snd i (η[G'] : 𝟙_ _ ⟶ G')).left ≫ 𝟙 _ =
      (pullback.fst i (η[G'] : 𝟙_ _ ⟶ G')).left ≫ G.hom := by
    exact (Over.w (pullback.snd i (η[G'] : 𝟙_ _ ⟶ G'))).trans
      (Over.w (pullback.fst i (η[G'] : 𝟙_ _ ⟶ G'))).symm
  have : QuasiCompact (pullback.snd i (η[G'] : 𝟙_ _ ⟶ G')).left := by
    have h2 : QuasiCompact ((pullback.fst i (η[G'] : 𝟙_ _ ⟶ G')).left ≫ G.hom) := inferInstance
    rwa [← hw2, Category.comp_id] at h2
  have : IsLocallyArtinian (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (IsLocallyArtinian (Spec (CommRingCat.of k)))
  exact IsFinite.of_locallyQuasiFinite _

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry in
open scoped CategoryTheory.Obj in
theorem finite_ker_of_surjective_points : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (G : Over (Spec (.of k))) [GrpObj G], SmConn G → ∀ f : G ⟶ G, IsMonHom f →
    (∀ y : (𝟙_ (Over (Spec (.of k))) ⟶ G), ∃ x : (𝟙_ (Over (Spec (.of k))) ⟶ G), x ≫ f = y) →
    Finite {x : (𝟙_ (Over (Spec (.of k))) ⟶ G) // x ≫ f = 1} := by
  intro k _ _ G _ hG f _ hpts
  have hG0 := hG
  unfold SmConn at hG0
  obtain ⟨-, hsm, -, -, hgc⟩ := hG0
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  have : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (Spec (CommRingCat.of k)))
  have : ConnectedSpace G.left := GeometricallyConnected.connectedSpace_of_subsingleton G.hom
  obtain ⟨g, hg⟩ := exists_dim_of_preconnected G.hom ((η[G] : 𝟙_ _ ⟶ G).left (IsLocalRing.closedPoint k))
  have hK := isFinite_pullback_unit_of_surjective_on_points k G G g hG hG hg hg f hpts
  have hKhom : (pullback f (η[G] : 𝟙_ _ ⟶ G)).hom = (pullback.snd f (η[G] : 𝟙_ _ ⟶ G)).left := by
    rw [← Over.w (pullback.snd f (η[G] : 𝟙_ _ ⟶ G))]; rfl
  have : IsFinite (pullback f (η[G] : 𝟙_ _ ⟶ G)).hom := hKhom ▸ hK
  have hfin : Finite (pullback f (η[G] : 𝟙_ _ ⟶ G)).left := by
    have h := (pullback f (η[G] : 𝟙_ _ ⟶ G)).hom.finite_preimage_singleton
      (IsLocalRing.closedPoint k : Spec (CommRingCat.of k))
    exact Set.finite_univ_iff.mp
      (h.subset fun p _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))
  have hone : ∀ x : {x : (𝟙_ (Over (Spec (.of k))) ⟶ G) // x ≫ f = 1},
      x.1 ≫ f = 𝟙 _ ≫ (η[G] : 𝟙_ _ ⟶ G) := fun x => by
    rw [x.2, Category.id_comp]; rfl
  refine Finite.of_injective (fun x => (pullback.lift x.1 (𝟙 _) (hone x)).left
    (IsLocalRing.closedPoint k : Spec (CommRingCat.of k))) ?_
  intro x y hxy
  have hl' : pullback.lift x.1 (𝟙 _) (hone x) = pullback.lift y.1 (𝟙 _) (hone y) :=
    RationalPoint.pt_injective hxy
  apply Subtype.ext
  have := congrArg (· ≫ pullback.fst f (η[G] : 𝟙_ _ ⟶ G)) hl'
  rwa [pullback.lift_fst, pullback.lift_fst] at this

end New.WeakNeron.ProperTorsion
