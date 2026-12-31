import Mathlib

theorem KummerCoverGluing.etale_alg (R : Type) [CommRing R] (a : R) (h2 : IsUnit (2 : R)) (ha : IsUnit a) :
    Algebra.Etale R (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) := by
  obtain ⟨c, hc⟩ := h2.exists_right_inv
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  let P : StandardEtalePair R :=
    { f := Polynomial.X ^ 2 - Polynomial.C a
      monic_f := Polynomial.monic_X_pow_sub_C a two_ne_zero
      g := 1
      cond := by
        refine ⟨Polynomial.X * Polynomial.C (c * b), -Polynomial.C b, 1, ?_⟩
        have e1 : (2 : Polynomial R) * Polynomial.C c = 1 := by
          have : (2 : Polynomial R) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
          rw [this, ← Polynomial.C_mul, hc, Polynomial.C_1]
        have e2 : Polynomial.C a * Polynomial.C b = (1 : Polynomial R) := by
          rw [← Polynomial.C_mul, hb, Polynomial.C_1]
        simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          Polynomial.C_mul]
        push_cast
        simp only [Polynomial.C_ofNat]
        linear_combination (Polynomial.X ^ 2 * Polynomial.C b) * e1 + e2 }
  have hloc : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (AdjoinRoot P.f) :=
    IsLocalization.away_of_isUnit_of_bijective _ (by simp [P]) Function.bijective_id
  let e : P.Ring ≃ₐ[R] AdjoinRoot P.f := P.equivAwayAdjoinRoot.trans
    ((IsLocalization.algEquiv (.powers (AdjoinRoot.mk P.f P.g))
      (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot P.f)).restrictScalars R)
  exact Algebra.Etale.of_equiv e

theorem KummerCoverGluing.loc (S : AlgebraicGeometry.Scheme.{0}) (a : S.presheaf.obj (Opposite.op ⊤))
    (h2 : IsUnit (2 : S.presheaf.obj (Opposite.op ⊤))) (ha : IsUnit a) :
    ∃ (Z : AlgebraicGeometry.Scheme.{0}) (q : Quiver.Hom Z S) (t : Z.presheaf.obj (Opposite.op ⊤)),
      AlgebraicGeometry.IsFinite q ∧ AlgebraicGeometry.Etale q ∧ t ^ 2 = q.appTop a ∧
      ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T S) (x : T.presheaf.obj (Opposite.op ⊤)),
        x ^ 2 = f.appTop a →
        ∃! g : Quiver.Hom T Z, CategoryTheory.CategoryStruct.comp g q = f ∧ g.appTop t = x := by
  open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
  let R : CommRingCat.{0} := S.presheaf.obj (Opposite.op ⊤)
  let F : Polynomial R := Polynomial.X ^ 2 - Polynomial.C a
  let B : CommRingCat.{0} := CommRingCat.of (AdjoinRoot F)
  let φ : R ⟶ B := CommRingCat.ofHom (AdjoinRoot.of F)
  have hfin : IsFinite (Spec.map φ) := by
    rw [IsFinite.SpecMap_iff]
    have := (Polynomial.monic_X_pow_sub_C a two_ne_zero).finite_adjoinRoot
    exact (RingHom.finite_algebraMap (A := R) (B := AdjoinRoot F)).2 this
  have het : Etale (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    have := KummerCoverGluing.etale_alg R a h2 ha
    exact (RingHom.etale_algebraMap (R := R) (S := AdjoinRoot F)).2 this
  have hroot : (AdjoinRoot.root F) ^ 2 = φ a := by
    have := AdjoinRoot.eval₂_root F
    simp only [F, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at this
    exact sub_eq_zero.1 this
  let Z := pullback S.toSpecΓ (Spec.map φ)
  let q : Z ⟶ S := pullback.fst _ _
  let r : Z ⟶ Spec B := pullback.snd _ _
  let β (T : Scheme.{0}) (g : T ⟶ Spec B) : B ⟶ T.presheaf.obj (Opposite.op ⊤) :=
    (Scheme.ΓSpecIso B).inv ≫ g.appTop
  have hβ : ∀ (T : Scheme.{0}) (g : T ⟶ Spec B), T.toSpecΓ ≫ Spec.map (β T g) = g := by
    intro T g
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
    simp [β]
  have hβ' : ∀ (T : Scheme.{0}) (ψ : B ⟶ T.presheaf.obj (Opposite.op ⊤)),
      β T (T.toSpecΓ ≫ Spec.map ψ) = ψ := by
    intro T ψ
    simp only [β]
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality]
    simp
  have hcomm : ∀ (T : Scheme.{0}) (f : T ⟶ S) (ψ : B ⟶ T.presheaf.obj (Opposite.op ⊤)),
      f ≫ S.toSpecΓ = (T.toSpecΓ ≫ Spec.map ψ) ≫ Spec.map φ ↔ f.appTop = φ ≫ ψ := by
    intro T f ψ
    rw [Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
    constructor
    · intro h
      have := congrArg Scheme.Hom.appTop h
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, cancel_mono] at this
      have h2 := congrArg (fun z => (Scheme.ΓSpecIso _).inv ≫ z) this
      simp only [← Scheme.ΓSpecIso_inv_naturality] at h2
      exact (cancel_mono _).1 h2
    · intro h; rw [h]
  refine ⟨Z, q, β Z r (AdjoinRoot.root F), inferInstance, inferInstance, ?_, ?_⟩
  · have h1 := (hcomm Z q (β Z r)).1 (by rw [hβ]; exact pullback.condition)
    rw [h1, ← map_pow, hroot]; rfl
  · intro T f x hx
    have hF : F.eval₂ f.appTop.hom x = 0 := by simp [F, hx]
    let ψ : B ⟶ T.presheaf.obj (Opposite.op ⊤) := CommRingCat.ofHom
      (AdjoinRoot.lift f.appTop.hom x hF)
    have hψ : f.appTop = φ ≫ ψ := by
      ext z
      exact (AdjoinRoot.lift_of (f := F) hF).symm
    have hψx : ψ (AdjoinRoot.root F) = x := AdjoinRoot.lift_root (f := F) hF
    have hbr : ∀ g : T ⟶ Z, β T (g ≫ r) = β Z r ≫ g.appTop := by
      intro g; simp [β]
    let g : T ⟶ Z := pullback.lift f (T.toSpecΓ ≫ Spec.map ψ) ((hcomm T f ψ).2 hψ)
    refine ⟨g, ⟨pullback.lift_fst _ _ _, ?_⟩, ?_⟩
    · have h1 := hbr g
      have h2 : g ≫ r = T.toSpecΓ ≫ Spec.map ψ := pullback.lift_snd _ _ _
      rw [h2, hβ'] at h1
      rw [← hψx, h1]; rfl
    · rintro g' ⟨h1, h2⟩
      apply pullback.hom_ext
      · rw [h1]; exact (pullback.lift_fst _ _ _).symm
      · have h3 : g ≫ r = T.toSpecΓ ≫ Spec.map ψ := pullback.lift_snd _ _ _
        change g' ≫ r = g ≫ r
        rw [h3, ← hβ T (g' ≫ r)]
        congr 2
        have h4 : φ ≫ β T (g' ≫ r) = φ ≫ ψ := by
          rw [← hψ]
          refine ((hcomm T f _).1 ?_).symm
          rw [hβ, ← h1, Category.assoc, Category.assoc]
          congr 1
          exact pullback.condition
        apply CommRingCat.hom_ext
        apply AdjoinRoot.ringHom_ext
        · exact congrArg CommRingCat.Hom.hom h4
        · change β T (g' ≫ r) (AdjoinRoot.root F) = ψ (AdjoinRoot.root F)
          rw [hbr, hψx, ← h2]; rfl

theorem KummerCoverGluing.lp (P : CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{0}) [P.RespectsIso]
    {A B C D : AlgebraicGeometry.Scheme.{0}} (a : Quiver.Hom A B) (b : Quiver.Hom A C)
    (c : Quiver.Hom B D) (e : Quiver.Hom C D) (h : CategoryTheory.IsPullback a b c e) (ha : P a) :
    P (CategoryTheory.Limits.pullback.snd e c) := by
  rw [← h.flip.isoPullback_inv_snd]
  exact (P.cancel_left_of_respectsIso _ _).2 ha

theorem KummerCoverGluing.finLoc : AlgebraicGeometry.IsZariskiLocalAtTarget @AlgebraicGeometry.IsFinite.{0} := by
  exact @AlgebraicGeometry.HasAffineProperty.instIsZariskiLocalAtTarget _ _ AlgebraicGeometry.IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop

theorem KummerCoverGluing.finIso : CategoryTheory.MorphismProperty.RespectsIso @AlgebraicGeometry.IsFinite.{0} := by
  exact @AlgebraicGeometry.HasAffineProperty.instRespectsIsoScheme _ _ AlgebraicGeometry.IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop

theorem KummerCoverGluing.etaLoc : AlgebraicGeometry.IsZariskiLocalAtTarget @AlgebraicGeometry.Etale.{0} := by
  exact @AlgebraicGeometry.HasAffineProperty.instIsZariskiLocalAtTarget _ _ (AlgebraicGeometry.HasRingHomProperty.HasAffineProperty @AlgebraicGeometry.Etale)

theorem KummerCoverGluing.etaIso : CategoryTheory.MorphismProperty.RespectsIso @AlgebraicGeometry.Etale.{0} := by
  exact @AlgebraicGeometry.HasAffineProperty.instRespectsIsoScheme _ _ (AlgebraicGeometry.HasRingHomProperty.HasAffineProperty @AlgebraicGeometry.Etale)

theorem KummerCoverGluing.lf {X Y : AlgebraicGeometry.Scheme.{0}} (f : Quiver.Hom X Y) (𝒰 : Y.OpenCover)
    (h : ∀ i, AlgebraicGeometry.IsFinite (𝒰.pullbackHom f i)) : AlgebraicGeometry.IsFinite f :=
  have := KummerCoverGluing.finLoc
  (AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_openCover (P := @AlgebraicGeometry.IsFinite) 𝒰).2 h

theorem KummerCoverGluing.le {X Y : AlgebraicGeometry.Scheme.{0}} (f : Quiver.Hom X Y) (𝒰 : Y.OpenCover)
    (h : ∀ i, AlgebraicGeometry.Etale (𝒰.pullbackHom f i)) : AlgebraicGeometry.Etale f :=
  have := KummerCoverGluing.etaLoc
  (AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_openCover (P := @AlgebraicGeometry.Etale) 𝒰).2 h

theorem KummerCoverGluing.stage (X : AlgebraicGeometry.Scheme.{0}) (I : Type) (U : I → X.Opens)
    (a : ∀ i, X.presheaf.obj (Opposite.op (U i)))
    (d : ∀ i j, X.presheaf.obj (Opposite.op (U i ⊓ U j)))
    (hU : (⨆ i, U i) = ⊤) (h2 : ∀ i, IsUnit (2 : X.presheaf.obj (Opposite.op (U i))))
    (ha : ∀ i, IsUnit (a i))
    (hd : ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X) i j
      (hi : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U i))
      (hj : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U j)),
      f.appLE (U i) ⊤ hi (a i) = (f.appLE (U i ⊓ U j) ⊤ (le_inf hi hj) (d i j)) ^ 2 *
        f.appLE (U j) ⊤ hj (a j))
    (hc : ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X) i j k
      (hi : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U i))
      (hj : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U j))
      (hk : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U k)),
      f.appLE (U i ⊓ U j) ⊤ (le_inf hi hj) (d i j) * f.appLE (U j ⊓ U k) ⊤ (le_inf hj hk) (d j k)
        = f.appLE (U i ⊓ U k) ⊤ (le_inf hi hk) (d i k))
    (h1 : ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X) i
      (hi : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U i)),
      f.appLE (U i ⊓ U i) ⊤ (le_inf hi hi) (d i i) = 1) :
    ∃ (Z : {k : I × X.Opens // k.2 ≤ U k.1} → AlgebraicGeometry.Scheme.{0})
      (r : ∀ k, Quiver.Hom (Z k) X)
      (hr : ∀ k, ⊤ ≤ (TopologicalSpace.Opens.map (r k).base).obj k.1.2)
      (t : ∀ k, (Z k).presheaf.obj (Opposite.op ⊤))
      (Y : AlgebraicGeometry.Scheme.{0}) (p : Quiver.Hom Y X) (e : ∀ k, Quiver.Hom (Z k) Y),
      AlgebraicGeometry.IsFinite p ∧ AlgebraicGeometry.Etale p ∧
      (∀ k, (t k) ^ 2 = (r k).appLE (U k.1.1) ⊤ ((hr k).trans fun _ hx => k.2 hx) (a k.1.1)) ∧
      (∀ k (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X)
        (hf : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj k.1.2)
        (x : T.presheaf.obj (Opposite.op ⊤)),
        x ^ 2 = f.appLE (U k.1.1) ⊤ (hf.trans fun _ hx => k.2 hx) (a k.1.1) →
        ∃! g : Quiver.Hom T (Z k), CategoryTheory.CategoryStruct.comp g (r k) = f ∧
          g.appTop (t k) = x) ∧
      (∀ k, ∃ _ : AlgebraicGeometry.IsOpenImmersion (e k), (e k).opensRange = (TopologicalSpace.Opens.map p.base).obj k.1.2) ∧
      (∀ k, CategoryTheory.CategoryStruct.comp (e k) p = r k) ∧
      (∀ k l (h : k.1.2 ≤ l.1.2), ∃ m : Quiver.Hom (Z k) (Z l),
        CategoryTheory.CategoryStruct.comp m (e l) = e k ∧
        m.appTop (t l) = (r k).appLE (U l.1.1 ⊓ U k.1.1) ⊤
          (le_inf
            ((hr k).trans ((TopologicalSpace.Opens.map (r k).base).map (CategoryTheory.homOfLE (h.trans l.2))).le)
            ((hr k).trans ((TopologicalSpace.Opens.map (r k).base).map (CategoryTheory.homOfLE k.2)).le))
          (d l.1.1 k.1.1) * t k) := by
  open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
  classical
  let K := {k : I × X.Opens // k.2 ≤ U k.1}
  have pb : ∀ {T T' : Scheme.{0}} (g : T' ⟶ T) (f : T ⟶ X) (V : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ V)
      (h' : ⊤ ≤ (g ≫ f) ⁻¹ᵁ V) (s : X.presheaf.obj (Opposite.op V)),
      (g ≫ f).appLE V ⊤ h' s = g.appTop (f.appLE V ⊤ h s) := by
    intro T T' g f V h h' s
    have := Scheme.Hom.appLE_comp_appLE g f V ⊤ ⊤ h le_top
    rw [← this]
    have h3 : g.appTop = g.appLE ⊤ ⊤ le_top := g.app_eq_appLE
    rw [h3]; rfl
  have hιV : ∀ V : X.Opens, ⊤ ≤ V.ι ⁻¹ᵁ V := fun V x _ => x.2
  have L := fun k : K => KummerCoverGluing.loc (k.1.2 : Scheme.{0})
    (k.1.2.ι.appLE (U k.1.1) ⊤ ((hιV _).trans fun _ hx => k.2 hx) (a k.1.1))
    (by
      have := (h2 k.1.1).map (k.1.2.ι.appLE (U k.1.1) ⊤ ((hιV _).trans fun _ hx => k.2 hx)).hom
      rwa [map_ofNat] at this)
    ((ha k.1.1).map (k.1.2.ι.appLE (U k.1.1) ⊤ ((hιV _).trans fun _ hx => k.2 hx)).hom)
  choose Z q t hfin het ht hun0 using L
  let r : ∀ k, Z k ⟶ X := fun k => q k ≫ k.1.2.ι
  have hr : ∀ k : K, ⊤ ≤ (r k) ⁻¹ᵁ k.1.2 := fun k x _ => (q k x).2
  have hrU : ∀ k : K, ⊤ ≤ (r k) ⁻¹ᵁ (U k.1.1) := fun k => (hr k).trans fun _ hx => k.2 hx
  have ht' : ∀ k, (t k) ^ 2 = (r k).appLE (U k.1.1) ⊤ (hrU k) (a k.1.1) := by
    intro k
    rw [ht]
    exact (pb (q k) k.1.2.ι _ _ _ _).symm
  have hun : ∀ (k : K) (T : Scheme.{0}) (f : T ⟶ X) (hf : ⊤ ≤ f ⁻¹ᵁ k.1.2)
      (x : T.presheaf.obj (Opposite.op ⊤)),
      x ^ 2 = f.appLE (U k.1.1) ⊤ (hf.trans fun _ hx => k.2 hx) (a k.1.1) →
      ∃! g : T ⟶ Z k, g ≫ r k = f ∧ g.appTop (t k) = x := by
    intro k T f hf x hx
    let f0 : T ⟶ (k.1.2 : Scheme.{0}) := IsOpenImmersion.lift k.1.2.ι f (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hf (show y ∈ (⊤ : T.Opens) from trivial))
    have hf0 : f0 ≫ k.1.2.ι = f := IsOpenImmersion.lift_fac _ _ _
    obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := hun0 k T f0 x (by
      rw [hx, ← pb f0 k.1.2.ι _ _ (by rw [hf0]; exact hf.trans fun _ hx => k.2 hx)]
      congr! 3
      exact hf0.symm)
    refine ⟨g, ⟨by simp only [r]; rw [← Category.assoc, hg1, hf0], hg2⟩, ?_⟩
    rintro g' ⟨h1, h2⟩
    refine hg3 g' ⟨?_, h2⟩
    rw [← cancel_mono k.1.2.ι, hf0, ← h1, Category.assoc]
  -- transition maps
  have hrl : ∀ k l : K, k.1.2 ≤ l.1.2 → ⊤ ≤ (r k) ⁻¹ᵁ (U l.1.1) := fun k l h =>
    (hr k).trans fun _ hx => l.2 (h hx)
  have hm : ∀ (k l : K) (h : k.1.2 ≤ l.1.2), ∃! m : Z k ⟶ Z l, m ≫ r l = r k ∧
      m.appTop (t l) = (r k).appLE (U l.1.1 ⊓ U k.1.1) ⊤ (le_inf (hrl k l h) (hrU k))
        (d l.1.1 k.1.1) * t k := by
    intro k l h
    apply hun l (Z k) (r k) ((hr k).trans fun _ hx => h hx)
    rw [mul_pow, ht']
    exact (hd _ (r k) _ _ (hrl k l h) (hrU k)).symm
  choose m hm1 hm2 using hm
  have pbe : ∀ {T T' : Scheme.{0}} (g : T' ⟶ T) (f : T ⟶ X) (f' : T' ⟶ X) (_ : g ≫ f = f')
      (V : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ V)
      (h' : ⊤ ≤ f' ⁻¹ᵁ V) (s : X.presheaf.obj (Opposite.op V)),
      g.appTop (f.appLE V ⊤ h s) = f'.appLE V ⊤ h' s := by
    intro T T' g f f' e V h h' s
    subst e
    exact (pb g f V h h' s).symm
  have mid : ∀ k : K, 𝟙 (Z k) = m k k le_rfl := by
    intro k
    refine hm2 k k le_rfl _ ⟨Category.id_comp _, ?_⟩
    rw [h1 _ (r k) _ (hrU k), one_mul]
    simp
  have mcomp : ∀ (k l n : K) (hkl : k.1.2 ≤ l.1.2) (hln : l.1.2 ≤ n.1.2),
      m k l hkl ≫ m l n hln = m k n (hkl.trans hln) := by
    intro k l n hkl hln
    refine hm2 k n (hkl.trans hln) _ ⟨?_, ?_⟩
    · rw [Category.assoc, (hm1 l n hln).1, (hm1 k l hkl).1]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, (hm1 l n hln).2, map_mul,
        (hm1 k l hkl).2, ← mul_assoc, ← hc _ (r k) n.1.1 l.1.1 k.1.1
          (hrl k n (hkl.trans hln)) (hrl k l hkl) (hrU k)]
      congr 2
      exact pbe _ _ _ (hm1 k l hkl).1 _ _ _ _
  have mpb : ∀ (k l : K) (hkl : k.1.2 ≤ l.1.2) (τ : (k.1.2 : Scheme.{0}) ⟶ (l.1.2 : Scheme.{0})),
      τ ≫ l.1.2.ι = k.1.2.ι → IsPullback (m k l hkl) (q k) (q l) τ := by
    intro k l hkl τ hτ
    have w : m k l hkl ≫ q l = q k ≫ τ := by
      rw [← cancel_mono l.1.2.ι, Category.assoc, Category.assoc, hτ]
      exact (hm1 k l hkl).1
    have key : ∀ (T : Scheme.{0}) (u : T ⟶ Z l) (v : T ⟶ (k.1.2 : Scheme.{0})),
        u ≫ q l = v ≫ τ → ∃! g : T ⟶ Z k, g ≫ m k l hkl = u ∧ g ≫ q k = v := by
      intro T u v huv
      obtain ⟨f, hf⟩ : ∃ f : T ⟶ X, u ≫ r l = f := ⟨_, rfl⟩
      have huv' : v ≫ k.1.2.ι = f := by
        rw [← hf, ← hτ, ← Category.assoc, ← huv, Category.assoc]
      have hV : ⊤ ≤ f ⁻¹ᵁ k.1.2 := by
        rw [← huv']; exact fun x _ => (v x).2
      have hk : ⊤ ≤ f ⁻¹ᵁ (U k.1.1) := hV.trans fun _ hx => k.2 hx
      have hl : ⊤ ≤ f ⁻¹ᵁ (U l.1.1) := hV.trans fun _ hx => l.2 (hkl hx)
      obtain ⟨c1, hc1⟩ : ∃ z, f.appLE (U l.1.1 ⊓ U k.1.1) ⊤ (le_inf hl hk) (d l.1.1 k.1.1) = z :=
        ⟨_, rfl⟩
      obtain ⟨c2, hc2⟩ : ∃ z, f.appLE (U k.1.1 ⊓ U l.1.1) ⊤ (le_inf hk hl) (d k.1.1 l.1.1) = z :=
        ⟨_, rfl⟩
      have hinv : c1 * c2 = 1 := by
        rw [← hc1, ← hc2, hc _ _ _ _ _ hl hk hl, h1]
        exact hl
      have hul : (u.appTop (t l)) ^ 2 = f.appLE (U l.1.1) ⊤ hl (a l.1.1) := by
        rw [← map_pow, ht']
        exact pbe _ _ _ hf _ _ _ _
      obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := hun k T f hV (c2 * u.appTop (t l)) (by
          rw [mul_pow, hul, hd _ f _ _ hk hl, hc2])
      have hbase : ∀ g : T ⟶ Z k, g ≫ r k = f →
          (g ≫ m k l hkl).appTop (t l) = c1 * g.appTop (t k) := by
        intro g hg
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, (hm1 k l hkl).2, map_mul, ← hc1]
        congr 1
        exact pbe _ _ _ hg _ _ _ _
      refine ⟨g, ⟨?_, ?_⟩, ?_⟩
      · refine (hun l T f (hV.trans fun _ hx => hkl hx) (u.appTop (t l)) hul).unique
          ⟨?_, ?_⟩ ⟨hf, rfl⟩
        · rw [Category.assoc, (hm1 k l hkl).1, hg1]
        · rw [hbase g hg1, hg2, ← mul_assoc, hinv, one_mul]
      · rw [← cancel_mono k.1.2.ι, huv', ← hg1, Category.assoc]
      · rintro g' ⟨h1', h2'⟩
        have e1 : g' ≫ r k = f := by
          rw [← huv', ← h2', Category.assoc]
        refine hg3 g' ⟨e1, ?_⟩
        rw [← h1', hbase g' e1, ← mul_assoc, mul_comm c2, hinv, one_mul]
    exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (key _ s.fst s.snd s.condition).choose)
      (fun s => (key _ s.fst s.snd s.condition).choose_spec.1.1)
      (fun s => (key _ s.fst s.snd s.condition).choose_spec.1.2)
      (fun s g h1 h2 => (key _ s.fst s.snd s.condition).choose_spec.2 g ⟨h1, h2⟩)⟩⟩
  have hb : TopologicalSpace.Opens.IsBasis (Set.range fun k : K => k.1.2) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro W x hx
    have : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    exact ⟨W ⊓ U i, ⟨⟨(i, W ⊓ U i), inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  have hcov : TopologicalSpace.IsOpenCover (fun k : K => k.1.2) := by
    apply eq_top_iff.2
    rw [← hU]
    exact iSup_le fun i => le_iSup (fun k : K => k.1.2) ⟨(i, U i), le_rfl⟩
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover (fun k : K => k.1.2) hcov
  let : Preorder 𝒰.I₀ := Preorder.lift (fun k : K => k.1.2)
  let : 𝒰.LocallyDirected := Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
    (by
      intro i j
      change i.1.2 ≤ j.1.2 ↔ (i.1.2.ι).opensRange ≤ (j.1.2.ι).opensRange
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι])
    (by
      have : (fun i : 𝒰.I₀ => (𝒰.f i).opensRange) = fun k : K => k.1.2 :=
        funext fun k => Scheme.Opens.opensRange_ι _
      rw [this]; exact hb)
  let F : 𝒰.I₀ ⥤ Scheme.{0} :=
    { obj := Z
      map := fun {k l} h => m k l (leOfHom h)
      map_id := fun k => (mid k).symm
      map_comp := fun {k l n} f g => (mcomp k l n (leOfHom f) (leOfHom g)).symm }
  let α : F ⟶ 𝒰.functorOfLocallyDirected :=
    { app := fun k => q k
      naturality := fun k l f => (mpb k l (leOfHom f) (𝒰.trans f) (𝒰.trans_map f)).w }
  have hα : α.Equifibered := fun k l f =>
    mpb k l (leOfHom f) (𝒰.trans f) (𝒰.trans_map f)
  let D : 𝒰.RelativeGluingData := ⟨F, α, hα⟩
  have hpb : ∀ k : K, IsPullback (q k) (D.cover.f k) (𝒰.f k) D.toBase :=
    fun k => D.isPullback_natTrans_ι_toBase k
  have := KummerCoverGluing.finIso
  have := KummerCoverGluing.etaIso
  refine ⟨Z, r, hr, t, D.glued, D.toBase, fun k => D.cover.f k, 
    KummerCoverGluing.lf _ 𝒰 (fun k => KummerCoverGluing.lp @IsFinite _ _ _ _ (hpb k) (hfin k)),
    KummerCoverGluing.le _ 𝒰 (fun k => KummerCoverGluing.lp @Etale _ _ _ _ (hpb k) (het k)), ht', hun,
    ?_, ?_, ?_⟩
  · intro k
    refine ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hpb k) (inferInstanceAs (IsOpenImmersion k.1.2.ι)), ?_⟩
    have := D.toBase_preimage_eq_opensRange_ι k
    exact this.symm.trans (congrArg (fun W => D.toBase ⁻¹ᵁ W) (Scheme.Opens.opensRange_ι k.1.2))
  · intro k
    exact (hpb k).w.symm
  · intro k l h
    exact ⟨m k l h, D.cover.trans_map (i := k) (j := l) (@homOfLE 𝒰.I₀ _ k l h), (hm1 k l h).2⟩

theorem KummerCoverGluing.bij {A B : AlgebraicGeometry.Scheme.{0}} (g : Quiver.Hom A B)
    [AlgebraicGeometry.IsOpenImmersion g] (V : B.Opens) (hV : g.opensRange = V)
    (h : ⊤ ≤ (TopologicalSpace.Opens.map g.base).obj V) : Function.Bijective (g.appLE V ⊤ h) := by
  open AlgebraicGeometry CategoryTheory in
  obtain rfl : V = g ''ᵁ ⊤ := by rw [g.image_top_eq_opensRange, hV]
  have h4 := g.appIso_inv_appLE (U := ⊤) (V := ⊤) h
  have h5 : IsIso ((g.appIso ⊤).inv ≫ g.appLE (g ''ᵁ ⊤) ⊤ h) := by
    rw [h4]
    exact inferInstanceAs (IsIso (A.presheaf.map (𝟙 (Opposite.op ⊤))))
  have : IsIso (g.appLE (g ''ᵁ ⊤) ⊤ h) := IsIso.of_isIso_comp_left (g.appIso ⊤).inv _
  exact ConcreteCategory.bijective_of_isIso _

theorem KummerCoverGluing.glue (X : AlgebraicGeometry.Scheme.{0}) (I : Type) (U : I → X.Opens)
    (a : ∀ i, X.presheaf.obj (Opposite.op (U i)))
    (d : ∀ i j, X.presheaf.obj (Opposite.op (U i ⊓ U j)))
    (hU : (⨆ i, U i) = ⊤) (h2 : ∀ i, IsUnit (2 : X.presheaf.obj (Opposite.op (U i))))
    (ha : ∀ i, IsUnit (a i))
    (hd : ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X) i j
      (hi : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U i))
      (hj : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U j)),
      f.appLE (U i) ⊤ hi (a i) = (f.appLE (U i ⊓ U j) ⊤ (le_inf hi hj) (d i j)) ^ 2 *
        f.appLE (U j) ⊤ hj (a j))
    (hc : ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X) i j k
      (hi : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U i))
      (hj : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U j))
      (hk : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U k)),
      f.appLE (U i ⊓ U j) ⊤ (le_inf hi hj) (d i j) * f.appLE (U j ⊓ U k) ⊤ (le_inf hj hk) (d j k)
        = f.appLE (U i ⊓ U k) ⊤ (le_inf hi hk) (d i k))
    (h1 : ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X) i
      (hi : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U i)),
      f.appLE (U i ⊓ U i) ⊤ (le_inf hi hi) (d i i) = 1) :
    ∃ (Y : AlgebraicGeometry.Scheme.{0}) (p : Quiver.Hom Y X)
      (t : ∀ i, Y.presheaf.obj (Opposite.op ((TopologicalSpace.Opens.map p.base).obj (U i)))),
      AlgebraicGeometry.IsFinite p ∧ AlgebraicGeometry.Etale p ∧
      (∀ i, t i ^ 2 = p.app (U i) (a i)) ∧
      (∀ i j, Y.presheaf.map (CategoryTheory.homOfLE
          (show (TopologicalSpace.Opens.map p.base).obj (U i ⊓ U j) ≤ (TopologicalSpace.Opens.map p.base).obj (U i) from fun _ hx => hx.1)).op (t i)
        = p.app _ (d i j) * Y.presheaf.map (CategoryTheory.homOfLE
          (show (TopologicalSpace.Opens.map p.base).obj (U i ⊓ U j) ≤ (TopologicalSpace.Opens.map p.base).obj (U j) from fun _ hx => hx.2)).op (t j)) ∧
      ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X)
        (x : ∀ i, T.presheaf.obj (Opposite.op ((TopologicalSpace.Opens.map f.base).obj (U i)))),
        (∀ i, x i ^ 2 = f.app (U i) (a i)) →
        (∀ i j, T.presheaf.map (CategoryTheory.homOfLE
          (show (TopologicalSpace.Opens.map f.base).obj (U i ⊓ U j) ≤ (TopologicalSpace.Opens.map f.base).obj (U i) from fun _ hx => hx.1)).op (x i)
        = f.app _ (d i j) * T.presheaf.map (CategoryTheory.homOfLE
          (show (TopologicalSpace.Opens.map f.base).obj (U i ⊓ U j) ≤ (TopologicalSpace.Opens.map f.base).obj (U j) from fun _ hx => hx.2)).op (x j)) →
        ∃! g : Quiver.Hom T Y, CategoryTheory.CategoryStruct.comp g p = f ∧
          ∀ i (S : AlgebraicGeometry.Scheme.{0}) (w : Quiver.Hom S T)
            (h1 : ⊤ ≤ (TopologicalSpace.Opens.map w.base).obj
              ((TopologicalSpace.Opens.map f.base).obj (U i)))
            (h2 : ⊤ ≤ (TopologicalSpace.Opens.map (CategoryTheory.CategoryStruct.comp w g).base).obj
              ((TopologicalSpace.Opens.map p.base).obj (U i))),
            (CategoryTheory.CategoryStruct.comp w g).appLE _ ⊤ h2 (t i) = w.appLE _ ⊤ h1 (x i) := by
  open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
  classical
  obtain ⟨Z, r, hr, s, Y, p, e, hfin, het, hs, hun, hoi, hep, htr⟩ :=
    KummerCoverGluing.stage X I U a d hU h2 ha hd hc h1
  choose hop hrg using hoi
  have LL : ∀ {A B C : Scheme.{0}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (_ : g ≫ f = gf)
      (V : C.Opens) (W : B.Opens) (h : W ≤ f ⁻¹ᵁ V) (h' : ⊤ ≤ g ⁻¹ᵁ W) (h'' : ⊤ ≤ gf ⁻¹ᵁ V)
      (z : C.presheaf.obj (Opposite.op V)),
      g.appLE W ⊤ h' (f.appLE V W h z) = gf.appLE V ⊤ h'' z := by
    intro A B C g f gf hg V W h h' h'' z
    subst hg
    have := Scheme.Hom.appLE_comp_appLE g f V W ⊤ h h'
    rw [← this]; rfl
  have LA : ∀ {A B C : Scheme.{0}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (_ : g ≫ f = gf)
      (V : C.Opens) (h' : ⊤ ≤ g ⁻¹ᵁ (f ⁻¹ᵁ V)) (h'' : ⊤ ≤ gf ⁻¹ᵁ V)
      (z : C.presheaf.obj (Opposite.op V)),
      g.appLE (f ⁻¹ᵁ V) ⊤ h' (f.app V z) = gf.appLE V ⊤ h'' z := by
    intro A B C g f gf hg V h' h'' z
    have := LL g f gf hg V _ le_rfl h' h'' z
    rwa [Scheme.Hom.appLE_eq_app] at this
  have LT : ∀ {A B C : Scheme.{0}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (_ : g ≫ f = gf)
      (V : C.Opens) (h : ⊤ ≤ f ⁻¹ᵁ V) (h'' : ⊤ ≤ gf ⁻¹ᵁ V)
      (z : C.presheaf.obj (Opposite.op V)),
      g.appTop (f.appLE V ⊤ h z) = gf.appLE V ⊤ h'' z := by
    intro A B C g f gf hg V h h'' z
    have := LL g f gf hg V ⊤ h le_top h'' z
    have h3 : g.appTop = g.appLE ⊤ ⊤ le_top := g.app_eq_appLE
    rw [h3]; exact this
  have LR : ∀ {A B : Scheme.{0}} (g : A ⟶ B) (V W : B.Opens) (hVW : V ≤ W) (h : ⊤ ≤ g ⁻¹ᵁ V)
      (h' : ⊤ ≤ g ⁻¹ᵁ W) (z : B.presheaf.obj (Opposite.op W)),
      g.appLE V ⊤ h (B.presheaf.map (homOfLE hVW).op z) = g.appLE W ⊤ h' z := by
    intro A B g V W hVW h h' z
    have := g.map_appLE h (homOfLE hVW).op
    rw [← this]; rfl
  have hbij := @KummerCoverGluing.bij
  let κ : I → {k : I × X.Opens // k.2 ≤ U k.1} := fun i => ⟨(i, U i), le_rfl⟩
  have heU : ∀ i, ⊤ ≤ (e (κ i)) ⁻¹ᵁ (p ⁻¹ᵁ (U i)) := by
    intro i z _
    have : e (κ i) z ∈ (e (κ i)).opensRange := ⟨z, rfl⟩
    rwa [hrg] at this
  have ht0 : ∀ i, ∃ t, (e (κ i)).appLE (p ⁻¹ᵁ (U i)) ⊤ (heU i) t = s (κ i) := fun i =>
    (hbij (e (κ i)) _ (hrg (κ i)) (heU i)).2 _
  choose t ht using ht0
  -- pullback of t i to an arbitrary chart
  have hts : ∀ (k : {k : I × X.Opens // k.2 ≤ U k.1}) i (hi : k.1.2 ≤ U i)
      (h : ⊤ ≤ (e k) ⁻¹ᵁ (p ⁻¹ᵁ (U i))) (h' : ⊤ ≤ (r k) ⁻¹ᵁ (U i ⊓ U k.1.1)),
      (e k).appLE (p ⁻¹ᵁ (U i)) ⊤ h (t i) = (r k).appLE (U i ⊓ U k.1.1) ⊤ h' (d i k.1.1) * s k := by
    intro k i hi h h'
    obtain ⟨m, hm1, hm2⟩ := htr k (κ i) hi
    rw [← LT m (e (κ i)) (e k) hm1 _ (heU i) h, ht, hm2]
  have hsep : ∀ (S : Scheme.{0}) (g g' : S ⟶ Y) i (h : ⊤ ≤ g ⁻¹ᵁ (p ⁻¹ᵁ (U i)))
      (h' : ⊤ ≤ g' ⁻¹ᵁ (p ⁻¹ᵁ (U i))), g ≫ p = g' ≫ p →
      g.appLE _ ⊤ h (t i) = g'.appLE _ ⊤ h' (t i) → g = g' := by
    intro S g g' i h h' hgp hgt
    have hl : ∀ g : S ⟶ Y, ⊤ ≤ g ⁻¹ᵁ (p ⁻¹ᵁ (U i)) → ∃ l : S ⟶ Z (κ i), l ≫ e (κ i) = g := by
      intro g h
      refine ⟨IsOpenImmersion.lift (e (κ i)) g ?_, IsOpenImmersion.lift_fac _ _ _⟩
      rintro _ ⟨y, rfl⟩
      have : g y ∈ (e (κ i)).opensRange := by
        rw [hrg]; exact h (show y ∈ (⊤ : S.Opens) from trivial)
      exact this
    obtain ⟨l, hl1⟩ := hl g h
    obtain ⟨l', hl2⟩ := hl g' h'
    have e1 : ∀ (l : S ⟶ Z (κ i)) (g : S ⟶ Y) (h : ⊤ ≤ g ⁻¹ᵁ (p ⁻¹ᵁ (U i))),
        l ≫ e (κ i) = g → l.appTop (s (κ i)) = g.appLE _ ⊤ h (t i) := by
      intro l g h hlg
      rw [← ht, LT l _ g hlg _ _ h]
    have hUi : ⊤ ≤ (g ≫ p) ⁻¹ᵁ (U i) := h
    have : l = l' := by
      refine (hun (κ i) S (g ≫ p) hUi (g.appLE _ ⊤ h (t i)) ?_).unique
        ⟨?_, e1 l g h hl1⟩ ⟨?_, ?_⟩
      · rw [← e1 l g h hl1, ← map_pow, hs]
        exact LT l (r (κ i)) (g ≫ p) (by rw [← hep, ← Category.assoc, hl1]) _ _ _ _
      · rw [← hep, ← Category.assoc, hl1]
      · rw [← hep, ← Category.assoc, hl2, hgp]
      · rw [e1 l' g' h' hl2, hgt]
    rw [← hl1, ← hl2, this]
  have hrel : ∀ i j, Y.presheaf.map (homOfLE
          (show p ⁻¹ᵁ (U i ⊓ U j) ≤ p ⁻¹ᵁ (U i) from fun _ hx => hx.1)).op (t i)
        = p.app _ (d i j) * Y.presheaf.map (homOfLE
          (show p ⁻¹ᵁ (U i ⊓ U j) ≤ p ⁻¹ᵁ (U j) from fun _ hx => hx.2)).op (t j) := by
    intro i j
    let k : {k : I × X.Opens // k.2 ≤ U k.1} := ⟨(i, U i ⊓ U j), inf_le_left⟩
    have hk : ⊤ ≤ (e k) ⁻¹ᵁ (p ⁻¹ᵁ (U i ⊓ U j)) := by
      intro z _
      have : e k z ∈ (e k).opensRange := ⟨z, rfl⟩
      rwa [hrg] at this
    have hki : ⊤ ≤ (r k) ⁻¹ᵁ (U i) := (hr k).trans fun _ hx => hx.1
    have hkj : ⊤ ≤ (r k) ⁻¹ᵁ (U j) := (hr k).trans fun _ hx => hx.2
    have hki' : ⊤ ≤ (e k) ⁻¹ᵁ (p ⁻¹ᵁ (U i)) := fun _ hz => (hk hz).1
    have hkj' : ⊤ ≤ (e k) ⁻¹ᵁ (p ⁻¹ᵁ (U j)) := fun _ hz => (hk hz).2
    apply (hbij (e k) _ (hrg k) hk).1
    rw [map_mul, LR (e k) _ _ _ hk hki',
      LR (e k) _ _ _ hk hkj',
      hts k i inf_le_left _ (le_inf hki hki), hts k j inf_le_right _ (le_inf hkj hki),
      LA (e k) p (r k) (hep _) _ hk (le_inf hki hkj), ← mul_assoc, hc _ (r k) i j i hki hkj hki]
  refine ⟨Y, p, t, hfin, het, ?_, hrel, ?_⟩
  · intro i
    apply (hbij (e (κ i)) _ (hrg (κ i)) (heU i)).1
    rw [map_pow, ht, hs]
    exact (LA (e (κ i)) p (r (κ i)) (hep _) _ _ _ _).symm
  · intro T f x hx hxx
    have hWc : TopologicalSpace.IsOpenCover (fun i => f ⁻¹ᵁ (U i)) := by
      apply eq_top_iff.2
      intro z _
      have : f z ∈ ⨆ i, U i := by rw [hU]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
    let 𝒲 : T.OpenCover := T.openCoverOfIsOpenCover (fun i => f ⁻¹ᵁ (U i)) hWc
    have hι : ∀ i, ⊤ ≤ (f ⁻¹ᵁ (U i)).ι ⁻¹ᵁ (f ⁻¹ᵁ (U i)) := fun i z _ => z.2
    have hg0 : ∀ i, ∃ g : ((f ⁻¹ᵁ (U i) : T.Opens) : Scheme.{0}) ⟶ Y,
        g ≫ p = (f ⁻¹ᵁ (U i)).ι ≫ f ∧ ∀ h : ⊤ ≤ g ⁻¹ᵁ (p ⁻¹ᵁ (U i)),
          g.appLE _ ⊤ h (t i) = (f ⁻¹ᵁ (U i)).ι.appLE _ ⊤ (hι i) (x i) := by
      intro i
      obtain ⟨l, ⟨hl1, hl2⟩, -⟩ := hun (κ i) _ ((f ⁻¹ᵁ (U i)).ι ≫ f) (hι i)
        ((f ⁻¹ᵁ (U i)).ι.appLE _ ⊤ (hι i) (x i)) (by
          rw [← map_pow, hx]
          exact LA _ _ _ rfl _ _ _ _)
      refine ⟨l ≫ e (κ i), by rw [Category.assoc, hep, hl1], fun h => ?_⟩
      rw [← LT l (e (κ i)) _ rfl _ (heU i) h, ht, hl2]
    choose g hg1 hg2 using hg0
    -- compatibility on every test scheme
    have hcompat : ∀ (S : Scheme.{0}) i j (u : S ⟶ ((f ⁻¹ᵁ (U i) : T.Opens) : Scheme.{0}))
        (v : S ⟶ ((f ⁻¹ᵁ (U j) : T.Opens) : Scheme.{0})),
        u ≫ (f ⁻¹ᵁ (U i)).ι = v ≫ (f ⁻¹ᵁ (U j)).ι → u ≫ g i = v ≫ g j := by
      intro S i j u v huv
      obtain ⟨w, hw⟩ : ∃ w : S ⟶ T, v ≫ (f ⁻¹ᵁ (U j)).ι = w := ⟨_, rfl⟩
      have hw' : u ≫ (f ⁻¹ᵁ (U i)).ι = w := huv.trans hw
      have hwi : ⊤ ≤ w ⁻¹ᵁ (f ⁻¹ᵁ (U i)) := by rw [← hw']; exact fun z _ => (u z).2
      have hwj : ⊤ ≤ w ⁻¹ᵁ (f ⁻¹ᵁ (U j)) := by rw [← hw]; exact fun z _ => (v z).2
      have hu : (u ≫ g i) ≫ p = w ≫ f := by
        rw [Category.assoc, hg1, ← Category.assoc, hw']
      have hv : (v ≫ g j) ≫ p = w ≫ f := by
        rw [Category.assoc, hg1, ← Category.assoc, hw]
      have hui : ⊤ ≤ (u ≫ g i) ⁻¹ᵁ (p ⁻¹ᵁ (U i)) := by
        have : ⊤ ≤ ((u ≫ g i) ≫ p) ⁻¹ᵁ (U i) := by rw [hu]; exact hwi
        exact this
      have hvi : ⊤ ≤ (v ≫ g j) ⁻¹ᵁ (p ⁻¹ᵁ (U i)) := by
        have : ⊤ ≤ ((v ≫ g j) ≫ p) ⁻¹ᵁ (U i) := by rw [hv]; exact hwi
        exact this
      have hvj : ⊤ ≤ (v ≫ g j) ⁻¹ᵁ (p ⁻¹ᵁ (U j)) := by
        have : ⊤ ≤ ((v ≫ g j) ≫ p) ⁻¹ᵁ (U j) := by rw [hv]; exact hwj
        exact this
      have hgi : ∀ i, ⊤ ≤ (g i) ⁻¹ᵁ (p ⁻¹ᵁ (U i)) := by
        intro i
        have : ⊤ ≤ (g i ≫ p) ⁻¹ᵁ (U i) := by rw [hg1]; exact hι i
        exact this
      refine hsep S _ _ i hui hvi (hu.trans hv.symm) ?_
      have A1 : (u ≫ g i).appLE _ ⊤ hui (t i) = w.appLE _ ⊤ hwi (x i) := by
        rw [← LT u (g i) _ rfl _ (hgi i) hui, hg2 i (hgi i), LT u _ w hw' _ _ hwi]
      have A2 : (v ≫ g j).appLE _ ⊤ hvj (t j) = w.appLE _ ⊤ hwj (x j) := by
        rw [← LT v (g j) _ rfl _ (hgi j) hvj, hg2 j (hgi j), LT v _ w hw _ _ hwj]
      have hwij : ⊤ ≤ w ⁻¹ᵁ (f ⁻¹ᵁ (U i ⊓ U j)) := le_inf hwi hwj
      have hvij : ⊤ ≤ (v ≫ g j) ⁻¹ᵁ (p ⁻¹ᵁ (U i ⊓ U j)) := le_inf hvi hvj
      have B1 := congrArg (w.appLE _ ⊤ hwij) (hxx i j)
      rw [map_mul, LR w _ _ _ hwij hwi, LR w _ _ _ hwij hwj, LA w f (w ≫ f) rfl _ hwij hwij] at B1
      rw [A1, B1, ← A2]
      have B2 := congrArg ((v ≫ g j).appLE _ ⊤ hvij) (hrel i j)
      rw [map_mul, LR (v ≫ g j) _ _ _ hvij hvi, LR (v ≫ g j) _ _ _ hvij hvj,
        LA (v ≫ g j) p (w ≫ f) hv _ hvij hwij] at B2
      exact B2.symm
    let g0 : T ⟶ Y := 𝒲.glueMorphisms g fun i j =>
      hcompat _ i j (pullback.fst (𝒲.f i) (𝒲.f j)) (pullback.snd (𝒲.f i) (𝒲.f j)) pullback.condition
    have hg0 : ∀ i, (f ⁻¹ᵁ (U i)).ι ≫ g0 = g i := fun i => 𝒲.ι_glueMorphisms _ _ i
    have hgi : ∀ i, ⊤ ≤ (g i) ⁻¹ᵁ (p ⁻¹ᵁ (U i)) := by
      intro i
      have : ⊤ ≤ (g i ≫ p) ⁻¹ᵁ (U i) := by rw [hg1]; exact hι i
      exact this
    refine ⟨g0, ⟨?_, ?_⟩, ?_⟩
    · have : ∀ i : I, (f ⁻¹ᵁ (U i)).ι ≫ g0 ≫ p = (f ⁻¹ᵁ (U i)).ι ≫ f := fun i => by
        rw [← Category.assoc, hg0, hg1]
      exact 𝒲.hom_ext _ _ this
    · intro i S w h1 h2
      let w' : S ⟶ ((f ⁻¹ᵁ (U i) : T.Opens) : Scheme.{0}) := IsOpenImmersion.lift (f ⁻¹ᵁ (U i)).ι w (by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact h1 (show y ∈ (⊤ : S.Opens) from trivial))
      have hw' : w' ≫ (f ⁻¹ᵁ (U i)).ι = w := IsOpenImmersion.lift_fac _ _ _
      have e1 : w' ≫ g i = w ≫ g0 := by rw [← hg0, ← Category.assoc, hw']
      rw [← LT w' (g i) (w ≫ g0) e1 _ (hgi i) h2, hg2 i (hgi i)]
      exact LT w' _ w hw' _ _ h1 _
    · rintro g' ⟨h1', h2'⟩
      suffices H : ∀ i : I, (f ⁻¹ᵁ (U i)).ι ≫ g' = (f ⁻¹ᵁ (U i)).ι ≫ g0 from 𝒲.hom_ext _ _ H
      intro i
      rw [hg0]
      have e1 : ((f ⁻¹ᵁ (U i)).ι ≫ g') ≫ p = g i ≫ p := by rw [Category.assoc, h1', hg1]
      have h3 : ⊤ ≤ ((f ⁻¹ᵁ (U i)).ι ≫ g') ⁻¹ᵁ (p ⁻¹ᵁ (U i)) := by
        have : ⊤ ≤ (((f ⁻¹ᵁ (U i)).ι ≫ g') ≫ p) ⁻¹ᵁ (U i) := by rw [e1]; exact hgi i
        exact this
      refine hsep _ _ _ i h3 (hgi i) e1 ?_
      rw [h2' i _ _ (hι i) h3, hg2 i (hgi i)]


theorem Conjectures.LanglandsBridges.BridgeKummerCoverGluing : (by
  classical
  exact
    ∀ (X : AlgebraicGeometry.Scheme.{0}) (I : Type) (U : I → X.Opens),
      let O := fun (Y : AlgebraicGeometry.Scheme.{0}) (V : Y.Opens) =>
        ↥(Y.presheaf.obj (Opposite.op V))
      let res := fun (Y : AlgebraicGeometry.Scheme.{0}) {V W : Y.Opens} (h : V ≤ W) (x : O Y W) =>
        Y.presheaf.map (CategoryTheory.homOfLE h).op x
      ∀ (a : ∀ i, O X (U i)) (d : ∀ i j, O X (U i ⊓ U j)),
      (⨆ i, U i) = ⊤ →
      (∀ i, IsUnit (2 : O X (U i)) ∧ IsUnit (a i)) →
      (∀ i j, IsUnit (d i j) ∧
        res X inf_le_left (a i) = (d i j)^2 * res X inf_le_right (a j)) →
      (∀ i j k (V : X.Opens) (h : V ≤ U i ⊓ U j) (l : V ≤ U j ⊓ U k) (m : V ≤ U i ⊓ U k),
        res X h (d i j) * res X l (d j k) = res X m (d i k)) →
      let pre := fun {Y : AlgebraicGeometry.Scheme.{0}} (p : Quiver.Hom Y X) (V : X.Opens) =>
        (TopologicalSpace.Opens.map p.base).obj V
      let root := fun {Y : AlgebraicGeometry.Scheme.{0}} (p : Quiver.Hom Y X)
          (t : ∀ i, O Y (pre p (U i))) =>
        (∀ i, t i ^ 2 = p.app (U i) (a i)) ∧
        ∀ i j, res Y (V := pre p (U i ⊓ U j)) (fun _ hx => hx.1) (t i) =
          p.app _ (d i j) * res Y (V := pre p (U i ⊓ U j)) (fun _ hx => hx.2) (t j)
      ∃ (Y : AlgebraicGeometry.Scheme.{0}) (p : Quiver.Hom Y X)
        (t : ∀ i, O Y (pre p (U i))),
        AlgebraicGeometry.IsFinite p ∧ AlgebraicGeometry.Etale p ∧ root p t ∧
        ∀ (T : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom T X)
          (x : ∀ i, O T (pre f (U i))), root f x →
          ∃! g : Quiver.Hom T Y, CategoryTheory.CategoryStruct.comp g p = f ∧
            ∀ i, HEq (g.app (pre p (U i)) (t i)) (x i)) := by
  classical
  intro X I U O res a d hU hua hd hc pre root
  have resLE : ∀ {T : AlgebraicGeometry.Scheme.{0}} (f : Quiver.Hom T X) (V W : X.Opens) (hVW : V ≤ W)
      (h : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj V)
      (h' : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj W) (z : O X W),
      f.appLE V ⊤ h (res X hVW z) = f.appLE W ⊤ h' z := by
    intro T f V W hVW h h' z
    have := f.map_appLE h (CategoryTheory.homOfLE hVW).op
    rw [← this]; rfl
  have hdd : ∀ i, d i i * d i i = d i i := by
    intro i
    have h := hc i i i (U i ⊓ U i) le_rfl le_rfl le_rfl
    have e : ∀ z : O X (U i ⊓ U i), res X le_rfl z = z := by
      intro z
      have : X.presheaf.map (CategoryTheory.homOfLE (le_refl (U i ⊓ U i))).op
        = CategoryTheory.CategoryStruct.id _ := X.presheaf.map_id _
      change X.presheaf.map _ z = z
      rw [this]; rfl
    rwa [e] at h
  have hd1 : ∀ i, d i i = 1 := fun i => (hd i i).1.mul_left_cancel (by rw [hdd, mul_one])
  obtain ⟨Y, p, t, hf, he, ht1, ht2, huniv⟩ := KummerCoverGluing.glue X I U a d hU
    (fun i => (hua i).1) (fun i => (hua i).2)
    (by
      intro T f i j hi hj
      have h := congrArg (f.appLE (U i ⊓ U j) ⊤ (le_inf hi hj)) (hd i j).2
      rw [map_mul, map_pow] at h
      exact (resLE f _ _ inf_le_left (le_inf hi hj) hi (a i)).symm.trans
        (h.trans (congrArg₂ (· * ·) rfl (resLE f _ _ inf_le_right (le_inf hi hj) hj (a j)))))
    (by
      intro T f i j k hi hj hk
      have l1 : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j := inf_le_left
      have l2 : U i ⊓ U j ⊓ U k ≤ U j ⊓ U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have l3 : U i ⊓ U j ⊓ U k ≤ U i ⊓ U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      have hh : ⊤ ≤ (TopologicalSpace.Opens.map f.base).obj (U i ⊓ U j ⊓ U k) :=
        le_inf (le_inf hi hj) hk
      have h := congrArg (f.appLE (U i ⊓ U j ⊓ U k) ⊤ hh) (hc i j k (U i ⊓ U j ⊓ U k) l1 l2 l3)
      rw [map_mul] at h
      exact (congrArg₂ (· * ·) (resLE f _ _ l1 hh (le_inf hi hj) (d i j))
        (resLE f _ _ l2 hh (le_inf hj hk) (d j k))).symm.trans
          (h.trans (resLE f _ _ l3 hh (le_inf hi hk) (d i k))))
    (by
      intro T f i hi
      rw [hd1, map_one])
  refine ⟨Y, p, t, hf, he, ⟨ht1, ht2⟩, ?_⟩
  intro T f x hx
  obtain ⟨g, ⟨hg1, hg2⟩, hg3⟩ := huniv T f x hx.1 hx.2
  refine ⟨g, ⟨hg1, ?_⟩, ?_⟩
  · intro i
    subst hg1
    apply heq_of_eq
    let W : T.Opens := (TopologicalSpace.Opens.map g.base).obj (pre p (U i))
    have hW : ⊤ ≤ (TopologicalSpace.Opens.map W.ι.base).obj W := fun z _ => z.2
    apply (KummerCoverGluing.bij W.ι W (AlgebraicGeometry.Scheme.Opens.opensRange_ι W) hW).1
    have h3 := hg2 i _ W.ι hW hW
    refine Eq.trans ?_ h3
    have := AlgebraicGeometry.Scheme.Hom.comp_appLE W.ι g (pre p (U i)) ⊤ hW
    rw [this]; rfl
  · rintro g' ⟨h1, h2⟩
    refine hg3 g' ⟨h1, ?_⟩
    intro i S w e1 e2
    subst h1
    have h3 := eq_of_heq (h2 i)
    rw [← h3]
    have := AlgebraicGeometry.Scheme.Hom.comp_appLE w g' (pre p (U i)) ⊤ e2
    rw [this]; rfl
