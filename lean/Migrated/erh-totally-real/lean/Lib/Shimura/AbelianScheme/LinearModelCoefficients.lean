import Lib.General.Geometry.MorphismCoefficients
import Lib.Shimura.AbelianScheme.DenseLinearComparison

/-! # Spreading the comparison of two abelian schemes with order action

The isomorphism comes from the specified common fibre. A single finite set
of coefficients descends both directions. Linearity on the entire order is
detected on that same fibre after the injective base change. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
namespace New.ModelDescent

/-- Factor the linear comparison with a given fibre through an intermediate
base. The result carries the given group law and the full order action. -/
theorem factor_linear_base_change {S T U : Scheme.{0}} (b : S ⟶ T) (c : T ⟶ U)
    {d : S ⟶ U} (e : b ≫ c = d) {O : Type} [Ring O]
    {A : Over U} [AddObj A] [ModuleObj O A] {X : Over S} [AddObj X] [ModuleObj O X]
    {p : (Over.map d).obj X ⟶ A} (hp : IsGroupBaseChange (R := O) d p) :
    ∃ u : (Over.map b).obj X ⟶ (Over.pullback c).obj A,
      IsGroupBaseChange (R := O) b u ∧ u.left ≫ pullback.fst A.hom c = p.left := by
  subst d
  let u₀ : X.left ⟶ pullback A.hom c := pullback.lift p.left (X.hom ≫ b)
    (p.w.trans (Category.assoc X.hom b c).symm)
  let u : (Over.map b).obj X ⟶ (Over.pullback c).obj A := Over.homMk u₀ (pullback.lift_snd _ _ _)
  have uf : u.left ≫ pullback.fst A.hom c = p.left := pullback.lift_fst _ _ _
  have us : u.left ≫ pullback.snd A.hom c = X.hom ≫ b := pullback.lift_snd _ _ _
  have hc := Variety.isGroupBaseChange_counit (O := O) (A := A) c
  let j (Y : Over S) : (Over.map c).obj ((Over.map b).obj Y) ⟶ (Over.map (b ≫ c)).obj Y :=
    Over.homMk (𝟙 _) (by simp [Over.map])
  have compare {Y : Over S} (x : Y ⟶ X) :
      hc.pointEquiv ((Over.map b).map x ≫ u) = j Y ≫ hp.pointEquiv x := by
    ext1
    change (x.left ≫ u.left) ≫ pullback.fst A.hom c = 𝟙 _ ≫ x.left ≫ p.left
    rw [Category.assoc, uf, Category.id_comp]
  refine ⟨u, ⟨?_, ?_⟩, uf⟩
  · apply IsPullback.of_right (h₁₂ := pullback.fst A.hom c) (v₁₃ := A.hom) (h₂₂ := c) _ us
      (IsPullback.of_hasPullback A.hom c)
    simpa only [uf] using hp.isPullback
  · intro Y
    constructor
    · intro x y
      apply hc.pointEquiv.injective
      rw [compare, hp.pointEquiv.map_add, comp_add, hc.pointEquiv.map_add, compare, compare]
    · intro a x
      apply hc.pointEquiv.injective
      rw [compare, hp.pointEquiv.map_smul, ModuleObj.comp_smul, hc.pointEquiv.map_smul, compare]

/-- Compose two linear cartesian squares along a specified composite. -/
theorem compose_linear_base_changes {S T U : Scheme.{0}} {b : S ⟶ T} {c : T ⟶ U}
    {d : S ⟶ U} (eq : b ≫ c = d) {O : Type} [Ring O]
    {X : Over S} [AddObj X] [ModuleObj O X] {A : Over T} [AddObj A] [ModuleObj O A]
    {B : Over U} [AddObj B] [ModuleObj O B] {p : (Over.map b).obj X ⟶ A}
    {q : (Over.map c).obj A ⟶ B} (hp : IsGroupBaseChange (R := O) b p)
    (hq : IsGroupBaseChange (R := O) c q) :
    ∃ r : (Over.map d).obj X ⟶ B, IsGroupBaseChange (R := O) d r ∧ r.left = p.left ≫ q.left := by
  subst d
  let r : (Over.map (b ≫ c)).obj X ⟶ B := Over.homMk (p.left ≫ q.left) (by
    rw [Category.assoc, q.w]; change p.left ≫ A.hom ≫ c = X.hom ≫ b ≫ c
    rw [← Category.assoc, p.w]; exact Category.assoc _ _ _)
  let j (Y : Over S) : (Over.map (b ≫ c)).obj Y ⟶ (Over.map c).obj ((Over.map b).obj Y) :=
    Over.homMk (𝟙 _) (by simp [Over.map])
  have comp {Y : Over S} (x : Y ⟶ X) :
      (Over.map (b ≫ c)).map x ≫ r = j Y ≫ hq.pointEquiv (hp.pointEquiv x) := by
    ext1
    change x.left ≫ p.left ≫ q.left = 𝟙 _ ≫ (x.left ≫ p.left) ≫ q.left
    rw [Category.id_comp, Category.assoc]
  refine ⟨r, ⟨hp.isPullback.paste_horiz hq.isPullback, ?_⟩, rfl⟩
  intro Y
  constructor
  · intro x y
    simp only [comp, map_add, comp_add]
  · intro a x
    simp only [comp, map_smul, ModuleObj.comp_smul]

/-- Changing the target model by a linear isomorphism preserves a linear cartesian square. -/
theorem transport_linear_base_change {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {X : Over S} [AddObj X] [ModuleObj O X] {A B : Over T}
    [AddObj A] [ModuleObj O A] [AddObj B] [ModuleObj O B]
    {p : (Over.map b).obj X ⟶ A} (h : IsGroupBaseChange (R := O) b p)
    (e : A ≅ B) [IsLinear (R := O) e.hom] : IsGroupBaseChange (R := O) b (p ≫ e.hom) := by
  have sq : IsPullback e.hom.left A.hom B.hom (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Over.w]⟩
  refine ⟨?_, ?_⟩
  · simpa only [Over.comp_left, Category.comp_id] using h.isPullback.paste_horiz sq
  · intro Y
    have comp (x : Y ⟶ X) : (Over.map b).map x ≫ p ≫ e.hom = h.pointEquiv x ≫ e.hom :=
      (Category.assoc _ _ _).symm
    constructor
    · intro x y
      simp only [comp, map_add, add_comp]
    · intro a x
      simp only [comp, map_smul, IsLinear.smul_comp]

/-- Spread a comparison of finitely presented schemes with its specified pullback to the original fibre. -/
theorem comparison_map {D E Ω : Type} [CommRing D] [CommRing E] [CommRing Ω]
    {a : D →+* Ω} {b : E →+* Ω} (G : Over ((Spec (.of D)))) (B : Over ((Spec (.of E))))
    [QuasiCompact G.hom] [QuasiSeparated G.hom] [LocallyOfFinitePresentation B.hom]
    (X : Over (Spec (.of Ω))) (p : X.left ⟶ G.left) (q : X.left ⟶ B.left)
    (hp : IsPullback p X.hom G.hom (specMap a)) (hq : q ≫ B.hom = X.hom ≫ specMap b) :
    ∃ s : Finset Ω, ∀ (R : Type) [CommRing R] (i : R →+* Ω) (a' : D →+* R) (b' : E →+* R),
      Function.Injective i → i.comp a' = a → i.comp b' = b → (∀ x ∈ s, x ∈ i.range) →
      ∀ (H J : Over ((Spec (.of R)))) (π : H.left ⟶ G.left) (ρ : J.left ⟶ B.left)
        (u : X.left ⟶ H.left) (v : X.left ⟶ J.left),
        IsPullback π H.hom G.hom (specMap a') → IsPullback ρ J.hom B.hom (specMap b') →
        u ≫ π = p → v ≫ ρ = q → u ≫ H.hom = X.hom ≫ specMap i → v ≫ J.hom = X.hom ≫ specMap i →
        ∃ f : H ⟶ J, u ≫ f.left = v := by
  obtain ⟨s,hs⟩ := ModelDescent.exists_hom_descent a b X.hom G.hom B.hom p q hp hq
  refine ⟨s, fun R _ i a' b' hi ha hb mem H J π ρ u v Gcart Bcart uπ vρ uS vS ↦ ?_⟩
  obtain ⟨m,um,ms⟩ := hs R i a' b' hi ha hb mem H.left H.hom π u Gcart.w uπ uS
  let f : H ⟶ J := Over.homMk (Bcart.lift m H.hom ms) (Bcart.lift_snd _ _ _)
  refine ⟨f,Bcart.hom_ext ?_ ?_⟩
  · rw [Category.assoc, show f.left ≫ ρ = m from Bcart.lift_fst _ _ _, um, vρ]
  · rw [Category.assoc, Over.w, uS, vS]

/-- Both directions of the specified generic comparison spread over one
finite coefficient set. The isomorphism commutes with every scalar of the
order, and its pullback to the original common fibre gives the given maps. -/
theorem exists_linear_comparison_coefficients {D E Ω O : Type} [CommRing D] [CommRing E]
    [Field Ω] [Ring O] (a : D →+* Ω) (b : E →+* Ω)
    (A : Over (Spec (.of D))) (B : Over (Spec (.of E)))
    [IsAbelianScheme A] [ModuleObj O A] [IsAbelianScheme B] [ModuleObj O B]
    {X : Over (Spec (.of Ω))} [AddObj X] [ModuleObj O X]
    {p : (Over.map (specMap a)).obj X ⟶ A} {q : (Over.map (specMap b)).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := O) _ p) (hq : IsGroupBaseChange (R := O) _ q) :
    ∃ s : Finset Ω, ∀ (R : Type) [CommRing R] (i : R →+* Ω) (a' : D →+* R) (b' : E →+* R),
      Function.Injective i → i.comp a' = a → i.comp b' = b → (∀ x ∈ s, x ∈ i.range) →
      let H := (Over.pullback (specMap a')).obj A
      let J := (Over.pullback (specMap b')).obj B
      ∃ e : H ≅ J, IsLinear (R := O) e.hom ∧
      ∃ u : (Over.map (specMap i)).obj X ⟶ H, IsGroupBaseChange (R := O) _ u ∧
        u.left ≫ pullback.fst A.hom (specMap a') = p.left ∧
        u.left ≫ e.hom.left ≫ pullback.fst B.hom (specMap b') = q.left := by
  classical
  obtain ⟨s, hs⟩ := comparison_map A B X p.left q.left hp.isPullback hq.isPullback.w
  obtain ⟨t, ht⟩ := comparison_map B A X q.left p.left hq.isPullback hp.isPullback.w
  refine ⟨s ∪ t, fun R _ i a' b' hi ha hb mem ↦ ?_⟩
  dsimp only
  let H := (Over.pullback (specMap a')).obj A
  let J := (Over.pullback (specMap b')).obj B
  let π := pullback.fst A.hom (specMap a')
  let ρ := pullback.fst B.hom (specMap b')
  obtain ⟨u, hu, uπ⟩ := factor_linear_base_change (specMap i) (specMap a') (spMap_comp_eq ha) hp
  obtain ⟨v, hv, vρ⟩ := factor_linear_base_change (specMap i) (specMap b') (spMap_comp_eq hb) hq
  obtain ⟨f, uf⟩ := hs R i a' b' hi ha hb (fun x hx ↦ mem x (Finset.mem_union_left _ hx))
    H J π ρ u.left v.left (.of_hasPullback _ _) (.of_hasPullback _ _) uπ vρ u.w v.w
  obtain ⟨g, vg⟩ := ht R i b' a' hi hb ha (fun x hx ↦ mem x (Finset.mem_union_right _ hx))
    J H ρ π v.left u.left (.of_hasPullback _ _) (.of_hasPullback _ _) vρ uπ v.w u.w
  have : IsSchemeTheoreticallyDominant (specMap i) := isSchemeTheoreticallyDominant_specMap _ hi
  have : Flat H.hom := inferInstanceAs (Flat (pullback.snd A.hom _))
  have : Flat J.hom := inferInstanceAs (Flat (pullback.snd B.hom _))
  have : IsSeparated H.hom := inferInstanceAs (IsSeparated (pullback.snd A.hom _))
  have : IsSeparated J.hom := inferInstanceAs (IsSeparated (pullback.snd B.hom _))
  have : IsSchemeTheoreticallyDominant u.left := .of_isPullback hu.isPullback.flip
  have : IsSchemeTheoreticallyDominant v.left := .of_isPullback hv.isPullback.flip
  let e : H ≅ J := {
    hom := f
    inv := g
    hom_inv_id := Over.OverMorphism.ext (hom_ext_of_dominant H.hom
      ((Over.w (f ≫ g)).trans (Over.w (𝟙 H)).symm) u.left (by
        change u.left ≫ f.left ≫ g.left = u.left ≫ 𝟙 _
        rw [← Category.assoc, uf, vg, Category.comp_id]))
    inv_hom_id := Over.OverMorphism.ext (hom_ext_of_dominant J.hom
      ((Over.w (g ≫ f)).trans (Over.w (𝟙 J)).symm) v.left (by
        change v.left ≫ g.left ≫ f.left = v.left ≫ 𝟙 _
        rw [← Category.assoc, vg, uf, Category.comp_id])) }
  exact ⟨e, isLinear_of_common_fibre hu hv f (Over.OverMorphism.ext uf), u, hu, uπ,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ) uf).trans vρ)⟩

end New.ModelDescent
