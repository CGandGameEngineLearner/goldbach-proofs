import Mathlib
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.EtaleTopologicalInvariance

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

private theorem etExt (Z : AlgebraicGeometry.Scheme.{0}) :
    HasExt.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1}) := by
  let _ : IsGrothendieckAbelian.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1,1,0,2,1} Z.smallEtaleTopology AddCommGrpCat.{1}
  exact IsGrothendieckAbelian.hasExt.{1} _

private theorem etEquiv {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [HasExt.{1} C] [HasExt.{1} D]
    (E : C ≌ D) (X : C) (Y : D) (a : E.functor.obj X ≅ Y) (n : ℕ) :
    ∃ e : ∀ A : D, Ext Y A n ≃+ Ext X (E.inverse.obj A) n,
      ∀ (A B : D) (f : A ⟶ B) (x : Ext Y A n),
      e B (x.comp (Ext.mk₀ f) (add_zero n)) =
        (e A x).comp (Ext.mk₀ (E.inverse.map f)) (add_zero n) := by
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
  let e (A : D) : Ext Y A n ≃+ Ext (E.functor.obj X) A n :=
    { toFun := fun t => (Ext.mk₀ a.hom).comp t (zero_add n)
      invFun := fun t => (Ext.mk₀ a.inv).comp t (zero_add n)
      left_inv := by intro t; simp
      right_inv := by intro t; simp
      map_add' := by intros; exact Ext.comp_add .. }
  refine ⟨fun A => (e A).trans E.toAdjunction.extEquiv, ?_⟩
  intro A B f x
  change E.toAdjunction.extEquiv ((Ext.mk₀ a.hom).comp (x.comp (Ext.mk₀ f) (add_zero n)) (zero_add n)) = _
  rw [← Ext.comp_assoc_of_third_deg_zero,E.toAdjunction.extEquiv_naturality_right₀]
  rfl

private theorem etaleCoh (X Y : AlgebraicGeometry.Scheme.{0})
    (B : CategoryTheory.Equivalence Y.Etale X.Etale)
    [B.functor.IsDenseSubsite Y.smallEtaleTopology X.smallEtaleTopology] :
  (by
    classical
    exact (
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun Z : AlgebraicGeometry.Scheme.{0} => CategoryTheory.Sheaf (J Z) AddCommGrpCat.{1}
      ∃ S : CategoryTheory.Equivalence (Sh X) (Sh Y),
        (∃ α : ∀ A : Sh X, CategoryTheory.Iso (S.functor.obj A).obj (B.functor.op.comp A.obj),
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (U : Y.Etale),
          CategoryTheory.CategoryStruct.comp
            ((S.functor.map h).hom.app (Opposite.op U)) ((α C).hom.app (Opposite.op U)) =
          CategoryTheory.CategoryStruct.comp ((α A).hom.app (Opposite.op U))
            (h.hom.app (Opposite.op (B.functor.obj U)))) ∧
        ∃ (_ : CategoryTheory.HasExt.{1} (Sh X)) (_ : CategoryTheory.HasExt.{1} (Sh Y)),
        ∀ n : ℕ, ∃ e : ∀ A : Sh X, CategoryTheory.Sheaf.H A n ≃+
          CategoryTheory.Sheaf.H (S.functor.obj A) n,
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (x : CategoryTheory.Sheaf.H A n),
            e C (CategoryTheory.Sheaf.H.map h n x) =
              CategoryTheory.Sheaf.H.map (S.functor.map h) n (e A x))) := by
  intro J Sh
  let hx : HasExt.{1} (Sh X) := etExt X
  let hy : HasExt.{1} (Sh Y) := etExt Y
  let S := Functor.IsDenseSubsite.sheafEquiv (J Y) (J X) B.functor AddCommGrpCat.{1}
  refine ⟨S.symm,⟨fun A => Iso.refl _,?_⟩,hx,hy,?_⟩
  · intro A C h U
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro n
    let e := equivCommuteConstant (J Y) AddCommGrpCat.{1} (J X) B.functor
      (terminalIsTerminal (C := Y.Etale)) (IsTerminal.isTerminalObj B.functor _ terminalIsTerminal)
    exact etEquiv S _ _ (e.app (AddCommGrpCat.of (ULift ℤ))) n

private theorem chartEt : (by
  classical
  exact
    ∀ (X Y : AlgebraicGeometry.Scheme.{0}) (f : Quiver.Hom X Y),
    AlgebraicGeometry.IsIntegralHom f → AlgebraicGeometry.Surjective f →
    AlgebraicGeometry.UniversallyInjective f →
    let J := AlgebraicGeometry.Scheme.smallEtaleTopology
    let Sh := fun Z : AlgebraicGeometry.Scheme.{0} => CategoryTheory.Sheaf (J Z) AddCommGrpCat.{1}
    ∃ (B : CategoryTheory.Equivalence Y.Etale X.Etale)
      (p : ∀ U : Y.Etale, Quiver.Hom (B.functor.obj U).left U.left),
      (∀ U, CategoryTheory.IsPullback (p U) (B.functor.obj U).hom U.hom f) ∧
      (∀ (U V : Y.Etale) (g : Quiver.Hom U V),
        CategoryTheory.CategoryStruct.comp (p U) g.left =
        CategoryTheory.CategoryStruct.comp (B.functor.map g).left (p V)) ∧
      (∀ (U : Y.Etale) (ι : Type 1) (V : ι → Y.Etale)
          (g : ∀ i, Quiver.Hom (V i) U),
        CategoryTheory.Sieve.ofArrows V g ∈ J Y U ↔
          CategoryTheory.Sieve.ofArrows (fun i => B.functor.obj (V i))
            (fun i => B.functor.map (g i)) ∈ J X (B.functor.obj U)) ∧
      ∃ S : CategoryTheory.Equivalence (Sh X) (Sh Y),
        (∃ α : ∀ A : Sh X, CategoryTheory.Iso (S.functor.obj A).obj (B.functor.op.comp A.obj),
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (U : Y.Etale),
          CategoryTheory.CategoryStruct.comp
            ((S.functor.map h).hom.app (Opposite.op U)) ((α C).hom.app (Opposite.op U)) =
          CategoryTheory.CategoryStruct.comp ((α A).hom.app (Opposite.op U))
            (h.hom.app (Opposite.op (B.functor.obj U)))) ∧
        ∃ (_ : CategoryTheory.HasExt.{1} (Sh X)) (_ : CategoryTheory.HasExt.{1} (Sh Y)),
        ∀ n : ℕ, ∃ e : ∀ A : Sh X, CategoryTheory.Sheaf.H A n ≃+
          CategoryTheory.Sheaf.H (S.functor.obj A) n,
          ∀ (A C : Sh X) (h : Quiver.Hom A C) (x : CategoryTheory.Sheaf.H A n),
            e C (CategoryTheory.Sheaf.H.map h n x) =
              CategoryTheory.Sheaf.H.map (S.functor.map h) n (e A x)) := by
  classical
  intro X Y f hi hs hu J Sh
  let : AlgebraicGeometry.IsUniversalHomeomorphism f := ⟨⟩
  refine ⟨f.etaleEquivalence, fun U => CategoryTheory.Limits.pullback.fst U.hom f,
    fun U => CategoryTheory.IsPullback.of_hasPullback U.hom f,
    fun U V g => (f.etale_map_left_comp_fst g).symm, ?_, ?_⟩
  · intro U ι V g
    have h := f.functorPushforward_mem_smallEtaleTopology_iff (CategoryTheory.Sieve.ofArrows V g)
    rw [CategoryTheory.Sieve.functorPushforward_ofArrows] at h
    exact h.symm
  · let : f.etaleEquivalence.functor.IsDenseSubsite Y.smallEtaleTopology X.smallEtaleTopology :=
      AlgebraicGeometry.Scheme.Hom.isDenseSubsite_etale f
    exact etaleCoh X Y f.etaleEquivalence 

open scoped TensorProduct in
private theorem chartTensor (k B C : Type) [Field k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] [Algebra.FiniteType k B] [Algebra.FiniteType k C] :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra k W) (b : B →ₐ[k] W) (c : C →ₐ[k] W),
      Algebra.FiniteType k W ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (x : B →ₐ[k] R) (y : C →ₐ[k] R), ∃! z : W →ₐ[k] R, z.comp b = x ∧ z.comp c = y := by
  refine ⟨B ⊗[k] C, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight, ?_, ?_⟩
  · exact Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  intro R _ _ x y
  let z := Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)
  have hz : z.comp Algebra.TensorProduct.includeLeft = x ∧
      z.comp Algebra.TensorProduct.includeRight = y :=
    ⟨Algebra.TensorProduct.lift_comp_includeLeft ..,
      Algebra.TensorProduct.lift_comp_includeRight' ..⟩
  refine ⟨z,hz,fun w hw => ?_⟩
  exact Algebra.TensorProduct.ext (hw.1.trans hz.1.symm) (hw.2.trans hz.2.symm)

private theorem chartP : (by
  classical
  exact
    ∀ (k : Type) [Field k] [Fintype k]
      (A B C L : Type) [CommRing L] [Algebra k L] [Algebra.FiniteType k L] [CommRing A] [CommRing B] [CommRing C]
      [Algebra k A] [Algebra k B] [Algebra k C]
      [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra.FiniteType k C]
      (src dst : A →ₐ[k] L) (s t : A →ₐ[k] B) (u v : A →ₐ[k] C),
    let q := Fintype.card k
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra k P) (b : B →ₐ[k] P) (c : C →ₐ[k] P)
      (i j : L →ₐ[k] P), Algebra.FiniteType k P ∧
      (∀ a, i (src a) = b (t a) ∧ i (dst a) = c (u a) ∧
        j (src a) = c (v a) ∧ j (dst a) = b (s a) ^ q) ∧
      (∀ (R : Type) [CommRing R] [Algebra k R] (l m : L →ₐ[k] R) (x : B →ₐ[k] R) (y : C →ₐ[k] R),
        (∀ a, l (src a) = x (t a) ∧ l (dst a) = y (u a) ∧
          m (src a) = y (v a) ∧ m (dst a) = x (s a) ^ q) →
        ∃! z : P →ₐ[k] R, z.comp b = x ∧ z.comp c = y ∧ z.comp i = l ∧ z.comp j = m)) := by
  classical
  intro k _ _ A B C L _ _ _ _ _ _ _ _ _ _ _ _ src dst s t u v q
  obtain ⟨X,_,_,b,c,ftX,hX⟩ := chartTensor k B C
  obtain ⟨Y,_,_,i,j,ftY,hY⟩ := chartTensor k L L
  obtain ⟨Z,_,_,δ,ε,ftZ,hZ⟩ := chartTensor k X Y
  let E : Set Z := {z | ∃ a, z = ε (i (src a)) - δ (b (t a)) ∨
    z = ε (i (dst a)) - δ (c (u a)) ∨ z = ε (j (src a)) - δ (c (v a)) ∨
    z = ε (j (dst a)) - δ (b (s a)) ^ q}
  let I := Ideal.span E
  let π := Ideal.Quotient.mkₐ k I
  have he (x y : Z) (h : x-y ∈ E) : π x = π y := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span h)
  refine ⟨Z ⧸ I, inferInstance, inferInstance, π.comp (δ.comp b), π.comp (δ.comp c),
    π.comp (ε.comp i), π.comp (ε.comp j), inferInstance, ?_, ?_⟩
  · intro a
    simp only [AlgHom.comp_apply]
    rw [← map_pow π]
    exact ⟨he _ _ ⟨a,Or.inl rfl⟩,he _ _ ⟨a,Or.inr (Or.inl rfl)⟩,
      he _ _ ⟨a,Or.inr (Or.inr (Or.inl rfl))⟩,he _ _ ⟨a,Or.inr (Or.inr (Or.inr rfl))⟩⟩
  intro R _ _ l m x y h
  obtain ⟨f,⟨fb,fc⟩,uf⟩ := hX R x y
  obtain ⟨g,⟨gi,gj⟩,ug⟩ := hY R l m
  obtain ⟨r,⟨rd,re⟩,ur⟩ := hZ R f g
  have hb (a) : r (δ (b a)) = x a := AlgHom.congr_fun (show (r.comp δ).comp b = x by rw [rd,fb]) a
  have hc (a) : r (δ (c a)) = y a := AlgHom.congr_fun (show (r.comp δ).comp c = y by rw [rd,fc]) a
  have hi (a) : r (ε (i a)) = l a := AlgHom.congr_fun (show (r.comp ε).comp i = l by rw [re,gi]) a
  have hj (a) : r (ε (j a)) = m a := AlgHom.congr_fun (show (r.comp ε).comp j = m by rw [re,gj]) a
  have hr : I ≤ RingHom.ker r := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl|rfl|rfl|rfl⟩ <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;>
      simp only [map_sub,map_pow,hb,hc,hi,hj,sub_eq_zero] <;> exact (by obtain ⟨e,d,f,g⟩ := h a; assumption)
  refine ⟨Ideal.Quotient.liftₐ I r (fun _ h => hr h),
    ⟨AlgHom.ext hb, AlgHom.ext hc, AlgHom.ext hi, AlgHom.ext hj⟩, ?_⟩
  rintro z ⟨hx,hy,hl,hm⟩
  apply Ideal.Quotient.algHom_ext
  change z.comp π = r
  exact ur (z.comp π) ⟨uf ((z.comp π).comp δ) ⟨hx,hy⟩,ug ((z.comp π).comp ε) ⟨hl,hm⟩⟩

open AlgebraicGeometry CategoryTheory

private theorem chartOne {k : Type} [Field k] [Fintype k] {P Q : Type}
    [CommRing P] [CommRing Q] [Algebra k P] [Algebra k Q] [Algebra.FiniteType k P]
    (r : Q →ₐ[k] P) (h : P →ₐ[k] Q)
    (hr : ∀ x, r (h x) = x ^ Fintype.card k)
    (hh : ∀ x, h (r x) = x ^ Fintype.card k) :
    let f := AlgebraicGeometry.Spec.map (CommRingCat.ofHom r.toRingHom)
    AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f ∧
    AlgebraicGeometry.UniversallyInjective f := by
  intro f
  refine ⟨?_,?_,?_⟩
  · apply (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr
    change r.toRingHom.Finite
    apply RingHom.finite_iff_isIntegral_and_finiteType.mpr
    constructor
    · intro x
      let _ : Algebra Q P := r.toRingHom.toAlgebra
      change IsIntegral Q x
      apply IsIntegral.of_pow (Fintype.card_pos (α := k))
      rw [← hr]
      exact isIntegral_algebraMap
    · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k Q)
      rw [show r.toRingHom.comp (algebraMap k Q) = algebraMap k P from r.comp_algebraMap]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
  · rw [AlgebraicGeometry.surjective_iff]
    intro z
    change PrimeSpectrum Q at z
    refine ⟨PrimeSpectrum.comap h.toRingHom z, ?_⟩
    change PrimeSpectrum.comap r.toRingHom (PrimeSpectrum.comap h.toRingHom z) = z
    ext x
    change h (r x) ∈ z.asIdeal ↔ x ∈ z.asIdeal
    rw [hh]
    exact ⟨z.isPrime.mem_of_pow_mem _,fun hx => z.asIdeal.pow_mem_of_mem hx _ Fintype.card_pos⟩
  · apply ((tfae_universallyInjective f).out 1 2).mpr
    intro K _ a b hab
    obtain ⟨u,rfl⟩ := Spec.map_surjective a
    obtain ⟨v,rfl⟩ := Spec.map_surjective b
    change Spec.map u ≫ Spec.map (CommRingCat.ofHom r.toRingHom) =
      Spec.map v ≫ Spec.map (CommRingCat.ofHom r.toRingHom) at hab
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff] at hab
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    let _ : Algebra k K := (u.hom.comp (algebraMap k P)).toAlgebra
    apply (FiniteField.frobeniusAlgHom k K).injective
    change u.hom x ^ Fintype.card k = v.hom x ^ Fintype.card k
    rw [← map_pow, ← map_pow, ← hr]
    exact congrArg (fun w => CommRingCat.Hom.hom w (h x)) hab

private theorem chartSpec {k : Type} [Field k] [Fintype k] {P Q : Type}
    [CommRing P] [CommRing Q] [Algebra k P] [Algebra k Q]
    [Algebra.FiniteType k P] [Algebra.FiniteType k Q]
    (r : Q →ₐ[k] P) (h : P →ₐ[k] Q)
    (hr : ∀ x, r (h x) = x ^ Fintype.card k)
    (hh : ∀ x, h (r x) = x ^ Fintype.card k) :
    let X := AlgebraicGeometry.Spec (CommRingCat.of P)
    let Y := AlgebraicGeometry.Spec (CommRingCat.of Q)
    let f : Quiver.Hom X Y := AlgebraicGeometry.Spec.map (CommRingCat.ofHom r.toRingHom)
    let g : Quiver.Hom Y X := AlgebraicGeometry.Spec.map (CommRingCat.ofHom h.toRingHom)
    AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f ∧
    AlgebraicGeometry.UniversallyInjective f ∧
    AlgebraicGeometry.IsFinite g ∧ AlgebraicGeometry.Surjective g ∧
    AlgebraicGeometry.UniversallyInjective g := by
  obtain ⟨hf,hs,hi⟩ := chartOne r h hr hh
  exact ⟨hf,hs,hi,chartOne h r hh hr⟩

theorem Conjectures.LanglandsBridges.BridgeOrderedShtukaFrobeniusCharts : (by
  classical
  exact
    ∀ (k : Type) [Field k] [Fintype k]
      (A B C L : Type) [CommRing L] [Algebra k L] [Algebra.FiniteType k L] [CommRing A] [CommRing B] [CommRing C]
      [Algebra k A] [Algebra k B] [Algebra k C]
      [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra.FiniteType k C]
      (src dst : A →ₐ[k] L) (s t : A →ₐ[k] B) (u v : A →ₐ[k] C),
    let q := Fintype.card k
    ∃ (P Q : Type) (_ : CommRing P) (_ : CommRing Q) (_ : Algebra k P) (_ : Algebra k Q)
      (b : B →ₐ[k] P) (c : C →ₐ[k] P) (d : C →ₐ[k] Q) (e : B →ₐ[k] Q)
      (i j : L →ₐ[k] P) (w z : L →ₐ[k] Q)
      (r : Q →ₐ[k] P) (h : P →ₐ[k] Q),
      Algebra.FiniteType k P ∧ Algebra.FiniteType k Q ∧
      (∀ a, i (src a) = b (t a) ∧ i (dst a) = c (u a) ∧
        j (src a) = c (v a) ∧ j (dst a) = b (s a) ^ q) ∧
      (∀ a, w (src a) = d (v a) ∧ w (dst a) = e (s a) ∧
        z (src a) = e (t a) ∧ z (dst a) = d (u a) ^ q) ∧
      (∀ (R : Type) [CommRing R] [Algebra k R] (l m : L →ₐ[k] R) (x : B →ₐ[k] R) (y : C →ₐ[k] R),
        (∀ a, l (src a) = x (t a) ∧ l (dst a) = y (u a) ∧
          m (src a) = y (v a) ∧ m (dst a) = x (s a) ^ q) →
        ∃! z : P →ₐ[k] R, z.comp b = x ∧ z.comp c = y ∧ z.comp i = l ∧ z.comp j = m) ∧
      (∀ (R : Type) [CommRing R] [Algebra k R] (l m : L →ₐ[k] R) (y : C →ₐ[k] R) (x : B →ₐ[k] R),
        (∀ a, l (src a) = y (v a) ∧ l (dst a) = x (s a) ∧
          m (src a) = x (t a) ∧ m (dst a) = y (u a) ^ q) →
        ∃! a : Q →ₐ[k] R, a.comp d = y ∧ a.comp e = x ∧ a.comp w = l ∧ a.comp z = m) ∧
      (∀ x, r (d x) = c x) ∧ (∀ x, r (e x) = b x ^ q) ∧
      (∀ x, h (b x) = e x) ∧ (∀ x, h (c x) = d x ^ q) ∧
      (∀ x, r (w x) = j x) ∧ (∀ x, r (z x) = i x ^ q) ∧
      (∀ x, h (i x) = z x) ∧ (∀ x, h (j x) = w x ^ q) ∧
      (∀ x, r (h x) = x ^ q) ∧ (∀ x, h (r x) = x ^ q) ∧
      let X := AlgebraicGeometry.Spec (CommRingCat.of P)
      let Y := AlgebraicGeometry.Spec (CommRingCat.of Q)
      let f : Quiver.Hom X Y := AlgebraicGeometry.Spec.map (CommRingCat.ofHom r.toRingHom)
      let g : Quiver.Hom Y X := AlgebraicGeometry.Spec.map (CommRingCat.ofHom h.toRingHom)
      AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f ∧
      AlgebraicGeometry.UniversallyInjective f ∧
      AlgebraicGeometry.IsFinite g ∧ AlgebraicGeometry.Surjective g ∧
      AlgebraicGeometry.UniversallyInjective g ∧
      let J := AlgebraicGeometry.Scheme.smallEtaleTopology
      let Sh := fun Z : AlgebraicGeometry.Scheme.{0} => CategoryTheory.Sheaf (J Z) AddCommGrpCat.{1}
      ∃ (D : CategoryTheory.Equivalence Y.Etale X.Etale)
        (p : ∀ U : Y.Etale, Quiver.Hom (D.functor.obj U).left U.left)
        (S : CategoryTheory.Equivalence (Sh X) (Sh Y)),
        (∀ U, CategoryTheory.IsPullback (p U) (D.functor.obj U).hom U.hom f) ∧
        (∀ (U V : Y.Etale) (a : Quiver.Hom U V),
          CategoryTheory.CategoryStruct.comp (p U) a.left =
          CategoryTheory.CategoryStruct.comp (D.functor.map a).left (p V)) ∧
        (∀ F : Sh X, Nonempty (CategoryTheory.Iso (S.functor.obj F).obj
          (D.functor.op.comp F.obj))) ∧
        ∃ (_ : CategoryTheory.HasExt.{1} (Sh X)) (_ : CategoryTheory.HasExt.{1} (Sh Y)),
        ∀ n : ℕ, ∃ E : ∀ F : Sh X, CategoryTheory.Sheaf.H F n ≃+
          CategoryTheory.Sheaf.H (S.functor.obj F) n,
          ∀ (F G : Sh X) (a : Quiver.Hom F G) (x : CategoryTheory.Sheaf.H F n),
            E G (CategoryTheory.Sheaf.H.map a n x) =
              CategoryTheory.Sheaf.H.map (S.functor.map a) n (E F x)) := by
  classical
  intro k _ _ A B C L _ _ _ _ _ _ _ _ _ _ _ _ src dst s t u v q
  obtain ⟨P,cp,ap,b,c,i,j,fp,eqp,up⟩ := chartP k A B C L src dst s t u v
  obtain ⟨Q,cq,aq,d,e,w,z,fq,eqq,uq⟩ := chartP k A C B L src dst u v s t
  let F := FiniteField.frobeniusAlgHom k P
  let G := FiniteField.frobeniusAlgHom k Q
  have Fp (x : P) : F x = x ^ q := rfl
  have Gp (x : Q) : G x = x ^ q := rfl
  obtain ⟨r,⟨rd,re,rw',rz⟩,_⟩ := uq P j (F.comp i) c (F.comp b) (by
    intro a
    obtain ⟨a1,a2,a3,a4⟩ := eqp a
    exact ⟨a3,a4,congrArg F a1,congrArg F a2⟩)
  obtain ⟨h,⟨hb,hc,hi,hj⟩,_⟩ := up Q z (G.comp w) e (G.comp d) (by
    intro a
    obtain ⟨a1,a2,a3,a4⟩ := eqq a
    exact ⟨a3,a4,congrArg G a1,congrArg G a2⟩)
  have rd' (x) : r (d x) = c x := DFunLike.congr_fun rd x
  have re' (x) : r (e x) = b x ^ q := DFunLike.congr_fun re x
  have hb' (x) : h (b x) = e x := DFunLike.congr_fun hb x
  have hc' (x) : h (c x) = d x ^ q := DFunLike.congr_fun hc x
  have rw1 (x) : r (w x) = j x := DFunLike.congr_fun rw' x
  have rz' (x) : r (z x) = i x ^ q := DFunLike.congr_fun rz x
  have hi' (x) : h (i x) = z x := DFunLike.congr_fun hi x
  have hj' (x) : h (j x) = w x ^ q := DFunLike.congr_fun hj x
  have rp : r.comp h = F := by
    apply (up P (F.comp i) (F.comp j) (F.comp b) (F.comp c) (by
      intro a
      obtain ⟨a1,a2,a3,a4⟩ := eqp a
      simp only [AlgHom.comp_apply,a1,a2,a3,a4,map_pow,and_self])).unique _ ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,?_⟩ <;> apply AlgHom.ext <;> intro x <;>
      simp only [AlgHom.comp_apply,hb',hc',hi',hj',map_pow,rd',re',rw1,rz',Fp]
  have rq : h.comp r = G := by
    apply (uq Q (G.comp w) (G.comp z) (G.comp d) (G.comp e) (by
      intro a
      obtain ⟨a1,a2,a3,a4⟩ := eqq a
      simp only [AlgHom.comp_apply,a1,a2,a3,a4,map_pow,and_self])).unique _ ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,?_⟩ <;> apply AlgHom.ext <;> intro x <;>
      simp only [AlgHom.comp_apply,rd',re',rw1,rz',map_pow,hb',hc',hi',hj',Gp]
  have rp' (x) : r (h x) = x ^ q := DFunLike.congr_fun rp x
  have rq' (x) : h (r x) = x ^ q := DFunLike.congr_fun rq x
  refine ⟨P,Q,cp,cq,ap,aq,b,c,d,e,i,j,w,z,r,h,fp,fq,eqp,eqq,up,uq,rd',re',hb',hc',rw1,rz',hi',hj',rp',rq',?_⟩
  intro X Y f g
  obtain ⟨hf,hs,hu,hg⟩ := chartSpec r h rp' rq'
  refine ⟨hf,hs,hu,hg.1,hg.2.1,hg.2.2,?_⟩
  intro J Sh
  obtain ⟨D,p,hp,hc0,_,S,⟨α,_⟩,he⟩ := chartEt X Y f (by infer_instance) hs hu
  exact ⟨D,p,S,hp,hc0,fun F => ⟨α F⟩,he⟩
