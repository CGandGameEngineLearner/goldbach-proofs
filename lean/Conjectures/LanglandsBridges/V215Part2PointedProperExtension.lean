import Mathlib
import Conjectures.LanglandsBridges.V215Part2ProperFiberSectionSpread
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private lemma geom {S : Scheme.{0}} (x : S) : ∃ (K : Type) (_ : Field K) (_ : IsSepClosed K) (s : Spec (.of K) ⟶ S), s default = x := by
  let K := AlgebraicClosure (S.residueField x)
  refine ⟨K, inferInstance, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) K)) ≫ S.fromSpecResidueField x, ?_⟩
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

private lemma eff {S : Scheme.{0}} {I : Type} (U : I → Scheme.{0}) (g : ∀ i, U i ⟶ S)
    (hg : ∀ i, Etale (g i)) (cov : ∀ x : S, ∃ i y, g i y = x) : EffectiveEpiFamily U g := by
  have hm : Presieve.ofArrows U g ∈ Scheme.fppfPrecoverage S :=
    (Scheme.Cover.mkOfCovers (P := @Flat ⊓ @LocallyOfFinitePresentation) I U g cov
      (fun i => by have := hg i; exact ⟨inferInstance, inferInstance⟩)).mem₀
  rw [← Sieve.effectiveEpimorphic_family, Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Z
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology) _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hm)

private lemma diag {T X Y D : Scheme.{0}} (p : Y ⟶ X) [Etale p] (a b : T ⟶ Y)
    (w : a ≫ p = b ≫ p) (u : D ⟶ T) :
    u ≫ a = u ≫ b ↔ Set.range (u ≫ pullback.lift a b w) ⊆ Set.range (pullback.diagonal p) := by
  let d := pullback.lift a b w
  constructor
  · intro h
    have e : u ≫ d = (u ≫ a) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · simp [d]
      · simpa [d] using h.symm
    change Set.range (u ≫ d) ⊆ _
    rw [e]
    exact fun _ ⟨x, hx⟩ => ⟨(u ≫ a) x, hx⟩
  · intro h
    have he := IsOpenImmersion.lift_fac _ _ h
    calc
      u ≫ a = (u ≫ pullback.lift a b w) ≫ pullback.fst p p := by simp
      _ = (u ≫ pullback.lift a b w) ≫ pullback.snd p p := by rw [← he, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
      _ = u ≫ b := by simp

section
variable {S X Y : Scheme.{0}} (f : X ⟶ S) (p : Y ⟶ X) (b : S ⟶ X) (z : S ⟶ Y)

private def MarkedLocal {U : Scheme.{0}} (g : U ⟶ S) (a : pullback f g ⟶ Y) : Prop :=
  a ≫ p = pullback.fst f g ∧ ∀ {D : Scheme.{0}} (v : D ⟶ pullback f g),
    v ≫ pullback.fst f g = v ≫ pullback.snd f g ≫ g ≫ b →
    v ≫ a = v ≫ pullback.snd f g ≫ g ≫ z

private lemma agree [IsFinite p] [Etale p] (hb : b ≫ f = 𝟙 S)
    (hc : ∀ (K : Type) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), PreconnectedSpace ↥(pullback f s))
    {U V T : Scheme.{0}} {g : U ⟶ S} {h : V ⟶ S} {a : pullback f g ⟶ Y} {d : pullback f h ⟶ Y}
    (ha : MarkedLocal f p b z g a) (hd : MarkedLocal f p b z h d)
    (r : T ⟶ pullback f g) (q : T ⟶ pullback f h)
    (e : r ≫ pullback.fst f g = q ≫ pullback.fst f h) : r ≫ a = q ≫ d := by
  have w : (r ≫ a) ≫ p = (q ≫ d) ≫ p := by rw [Category.assoc, ha.1, Category.assoc, hd.1, e]
  let l := pullback.lift (r ≫ a) (q ≫ d) w
  suffices hr : Set.range l ⊆ Set.range (pullback.diagonal p) by
    simpa only [Category.id_comp] using (diag p _ _ w (𝟙 T)).2 (by rw [Category.id_comp]; exact hr)
  rintro _ ⟨x, rfl⟩
  obtain ⟨K, _, _, k, hk⟩ := geom x
  let i := k ≫ r ≫ pullback.fst f g
  let s := i ≫ f
  let u := k ≫ r ≫ pullback.snd f g
  let v := k ≫ q ≫ pullback.snd f h
  have hu : u ≫ g = s := by simp only [u, s, i, Category.assoc, pullback.condition]
  have hv : v ≫ h = s := by simp only [v, s, i, e, Category.assoc, pullback.condition]
  let m := pullback.lift (pullback.fst f s) (pullback.snd f s ≫ u) (by rw [Category.assoc, hu, pullback.condition] : _ ≫ f = _ ≫ g)
  let n := pullback.lift (pullback.fst f s) (pullback.snd f s ≫ v) (by rw [Category.assoc, hv, pullback.condition] : _ ≫ f = _ ≫ h)
  let t := pullback.lift (s ≫ b) (𝟙 _) (by rw [Category.assoc, hb, Category.comp_id, Category.id_comp] : (s ≫ b) ≫ f = 𝟙 _ ≫ s)
  have em : t ≫ m ≫ a = s ≫ z := by
    rw [← Category.assoc, ha.2]
    · simp only [Category.assoc, m, t, pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp]; rw [← Category.assoc u, hu]
    · simp only [Category.assoc, m, t, pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp]; rw [← Category.assoc u, hu]
  have en : t ≫ n ≫ d = s ≫ z := by
    rw [← Category.assoc, hd.2]
    · simp only [Category.assoc, n, t, pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp]; rw [← Category.assoc v, hv]
    · simp only [Category.assoc, n, t, pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp]; rw [← Category.assoc v, hv]
  have w' : (m ≫ a) ≫ p = (n ≫ d) ≫ p := by simp [m, n, ha.1, hd.1]
  let L := pullback.lift (m ≫ a) (n ≫ d) w'
  have H : IsClopen (Set.range (pullback.diagonal p)) :=
    ⟨(pullback.diagonal p).isClosedEmbedding.isClosed_range, (pullback.diagonal p).isOpenEmbedding.isOpen_range⟩
  have := hc K s
  have hall : L ⁻¹' Set.range (pullback.diagonal p) = Set.univ :=
    (H.preimage L.continuous).eq_univ ⟨t default, (diag p _ _ w' t).1 (em.trans en.symm) ⟨default, rfl⟩⟩
  let j := pullback.lift i (𝟙 _) (by rw [Category.id_comp] : i ≫ f = 𝟙 _ ≫ s)
  have jm : j ≫ m = k ≫ r := by apply pullback.hom_ext <;> simp [m, j, i, u]
  have jn : j ≫ n = k ≫ q := by apply pullback.hom_ext <;> simp [n, j, i, v, e]
  have eq : k ≫ l = j ≫ L := by
    apply pullback.hom_ext
    · unfold l L; rw [Category.assoc, pullback.lift_fst, Category.assoc j, pullback.lift_fst, ← Category.assoc j, jm, Category.assoc]
    · unfold l L; rw [Category.assoc, pullback.lift_snd, Category.assoc j, pullback.lift_snd, ← Category.assoc j, jn, Category.assoc]
  change l x ∈ Set.range (pullback.diagonal p)
  rw [← hk, ← Scheme.Hom.comp_apply, eq, Scheme.Hom.comp_apply]
  exact show j default ∈ L ⁻¹' Set.range (pullback.diagonal p) from hall.symm ▸ Set.mem_univ _
end

section
variable {S X Y : Scheme.{0}} (f : X ⟶ S) (p : Y ⟶ X) (b : S ⟶ X) (z : S ⟶ Y)

private lemma shrinkMarked [Etale p] (hb : b ≫ f = 𝟙 S) (hz : z ≫ p = b)
    {U D : Scheme.{0}} (g : U ⟶ S) [Etale g] (u : D ⟶ U) (a : pullback f g ⟶ Y)
    (ha : a ≫ p = pullback.fst f g) (t : D ⟶ pullback f g)
    (ht : t ≫ pullback.fst f g = u ≫ g ≫ b) (ht' : t ≫ pullback.snd f g = u)
    (he : t ≫ a = u ≫ g ≫ z) (x : D) :
    ∃ (V : Scheme.{0}) (h : V ⟶ S) (_ : Etale h) (d : pullback f h ⟶ Y),
      MarkedLocal f p b z h d ∧ g (u x) ∈ Set.range h := by
  let r := pullback.lift (g ≫ b) (𝟙 U) (by rw [Category.assoc, hb, Category.comp_id, Category.id_comp] : (g ≫ b) ≫ f = 𝟙 U ≫ g)
  have ur : u ≫ r = t := by apply pullback.hom_ext <;> simp [r, ht, ht']
  have w : (r ≫ a) ≫ p = (g ≫ z) ≫ p := by simp [ha, hz, r]
  let l := pullback.lift (r ≫ a) (g ≫ z) w
  let O := l ⁻¹ᵁ (pullback.diagonal p).opensRange
  have hx : u x ∈ O := (diag p _ _ w u).1 (by rw [← Category.assoc, ur, he]) ⟨x, rfl⟩
  have eo : O.ι ≫ r ≫ a = O.ι ≫ g ≫ z := by
    apply (diag p _ _ w O.ι).2
    rintro _ ⟨y, rfl⟩
    exact y.property
  let h := O.ι ≫ g
  let m := pullback.lift (pullback.fst f h) (pullback.snd f h ≫ O.ι)
    (by rw [Category.assoc, pullback.condition] : _ ≫ f = _ ≫ g)
  refine ⟨O, h, inferInstance, m ≫ a, ⟨by simp [m, ha], ?_⟩, ⟨⟨u x, hx⟩, rfl⟩⟩
  intro T v hv
  have vm : v ≫ m = (v ≫ pullback.snd f h ≫ O.ι) ≫ r := by
    apply pullback.hom_ext
    · simp [m, r, hv, h]
    · simp [m, r]
  rw [← Category.assoc, vm, Category.assoc, Category.assoc, Category.assoc, eo]
  simp [h]

private lemma glueMarked [IsFinite p] [Etale p] (hb : b ≫ f = 𝟙 S)
    (hc : ∀ (K : Type) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), PreconnectedSpace ↥(pullback f s))
    (loc : ∀ x : S, ∃ (U : Scheme.{0}) (g : U ⟶ S) (_ : Etale g) (a : pullback f g ⟶ Y),
      MarkedLocal f p b z g a ∧ x ∈ Set.range g) :
    ∃! a : X ⟶ Y, a ≫ p = 𝟙 X ∧ b ≫ a = z := by
  choose U g hg a ha using loc
  let P := fun i => pullback f (g i)
  let π : ∀ i, P i ⟶ X := fun i => pullback.fst f (g i)
  have := eff U g hg (fun x => ⟨x, (ha x).2⟩)
  have : EffectiveEpiFamily P π := by
    apply eff P π (fun i => by have := hg i; unfold π; infer_instance)
    intro x
    obtain ⟨y, hy⟩ := (ha (f x)).2
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    exact ⟨f x, w, hw⟩
  have compat : ∀ {T : Scheme.{0}} (i j : S) (r : T ⟶ P i) (q : T ⟶ P j),
      r ≫ π i = q ≫ π j → r ≫ a i = q ≫ a j :=
    fun i j => agree f p b z hb hc (ha i).1 (ha j).1
  let A := EffectiveEpiFamily.desc P π a compat
  have fac : ∀ i, π i ≫ A = a i := EffectiveEpiFamily.fac P π a compat
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · apply EffectiveEpiFamily.hom_ext P π
    intro i
    rw [← Category.assoc, fac, Category.comp_id]
    exact (ha i).1.1
  · apply EffectiveEpiFamily.hom_ext U g
    intro i
    let r := pullback.lift (g i ≫ b) (𝟙 _) (by simp [hb] : (g i ≫ b) ≫ f = 𝟙 _ ≫ g i)
    have er : r ≫ π i = g i ≫ b := pullback.lift_fst ..
    rw [← Category.assoc, ← er, Category.assoc, fac, (ha i).1.2 r (by simp [r])]
    simp [r]
  · rintro B ⟨hp, hz⟩
    apply EffectiveEpiFamily.uniq P π a compat
    intro i
    have hB : MarkedLocal f p b z (g i) (π i ≫ B) := by
      refine ⟨by rw [Category.assoc, hp, Category.comp_id], ?_⟩
      intro D v hv
      unfold π
      rw [← Category.assoc, hv, Category.assoc, Category.assoc, Category.assoc, hz]
    simpa only [Category.id_comp] using agree f p b z hb hc hB (ha i).1 (𝟙 _) (𝟙 _) rfl
end

theorem Conjectures.LanglandsBridges.V215Part2PointedProperExtension : (by
  classical
  exact
    ∀ (S X Y : AlgebraicGeometry.Scheme.{0})
      (f : Quiver.Hom X S) [AlgebraicGeometry.IsProper f]
      (p : Quiver.Hom Y X) [AlgebraicGeometry.IsFinite p] [AlgebraicGeometry.Etale p]
      (b : Quiver.Hom S X) (z : Quiver.Hom S Y),
      let c := fun {A B C : AlgebraicGeometry.Scheme.{0}} (u : Quiver.Hom A B) (v : Quiver.Hom B C) =>
        CategoryTheory.CategoryStruct.comp u v
      c b f = CategoryTheory.CategoryStruct.id S →
      c z p = b →
      (∀ (K : Type) [Field K] [IsSepClosed K]
        (s : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) S),
        PreconnectedSpace ↥(CategoryTheory.Limits.pullback f s) ∧
        ∀ t : Quiver.Hom (AlgebraicGeometry.Spec (.of K)) (CategoryTheory.Limits.pullback f s),
          c t (CategoryTheory.Limits.pullback.fst f s) = c s b →
          c t (CategoryTheory.Limits.pullback.snd f s) =
            CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (.of K)) →
          ∃ a : Quiver.Hom (CategoryTheory.Limits.pullback f s) Y,
            c a p = CategoryTheory.Limits.pullback.fst f s ∧ c t a = c s z) →
      ∃! a : Quiver.Hom X Y,
        c a p = CategoryTheory.CategoryStruct.id X ∧ c b a = z) := by
  classical
  intro S X Y f hf p hp he b z c hb hz H
  change b ≫ f = 𝟙 S at hb
  change z ≫ p = b at hz
  apply glueMarked f p b z hb (fun K _ _ s => (H K s).1)
  intro x
  obtain ⟨K, _, _, s, hx⟩ := geom x
  let t := pullback.lift (s ≫ b) (𝟙 _) (by simp [hb] : (s ≫ b) ≫ f = 𝟙 _ ≫ s)
  obtain ⟨a, ha, ht⟩ := (H K s).2 t (pullback.lift_fst ..) (pullback.lift_snd ..)
  change t ≫ a = s ≫ z at ht
  obtain ⟨U, g, hg, u, hu, d, hd, hm⟩ := Conjectures.LanglandsBridges.V215Part2ProperFiberSectionSpread S X Y f p K s a ha
  let m := pullback.lift (pullback.fst f s) (pullback.snd f s ≫ u)
    (by rw [Category.assoc, hu, pullback.condition] : _ ≫ f = _ ≫ g)
  change m ≫ d = a at hm
  rw [← hx, ← hu, Scheme.Hom.comp_apply]
  apply shrinkMarked f p b z hb hz g u d hd (t ≫ m) _ _ _ default
  · simp [t, m, ← Category.assoc u, hu]
  · simp [t, m]
  · rw [Category.assoc, hm, ht, ← Category.assoc, hu]

