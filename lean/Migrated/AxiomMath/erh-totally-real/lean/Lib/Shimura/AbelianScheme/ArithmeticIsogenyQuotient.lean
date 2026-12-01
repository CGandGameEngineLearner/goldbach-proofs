import Lib.Shimura.AbelianScheme.CMIsogenyModel
import Lib.Shimura.AbelianScheme.CMIsogenyKernelComparison
import Lib.Shimura.AbelianScheme.CMKernelSpecialization
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints

/-! # Number-field descent of a complex isogeny quotient

Keep the source fixed over its field of definition. After adjoining every
division point for a common denominator of an isogeny and its opposite,
specialize the two maps preserving vanishing on that finite list. The
specialized complex quotient has exactly the original geometric kernel.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
namespace New.ModelDescent

private theorem pullback_pair {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {H A : Over T} [AddObj H] [ModuleObj O H] [AddObj A] [ModuleObj O A]
    {G Y : Over S} [AddObj G] [ModuleObj O G] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj G ⟶ H} {v : (Over.map b).obj Y ⟶ A}
    (hu : IsGroupBaseChange (R := O) b u) (hv : IsGroupBaseChange (R := O) b v)
    (a : H ⟶ A) (d : A ⟶ H) [IsLinear (R := O) a] [IsLinear (R := O) d]
    {m : ℕ} (ad : a ≫ d = m • 𝟙 H) (da : d ≫ a = m • 𝟙 A) :
    ∃ (q : G ⟶ Y) (r : Y ⟶ G), IsLinear (R := O) q ∧ IsLinear (R := O) r ∧
      q ≫ r = m • 𝟙 G ∧ r ≫ q = m • 𝟙 Y ∧ u ≫ a = (Over.map b).map q ≫ v := by
  obtain ⟨q, hq, lq, _⟩ := hu.exists_hom_baseChange hv (𝟙 _) a
  obtain ⟨r, hr, lr, _⟩ := hv.exists_hom_baseChange hu (𝟙 _) d
  have idH : hu.pointEquiv (𝟙 G) = u := by change (Over.map b).map (𝟙 G) ≫ u = u; simp
  have idA : hv.pointEquiv (𝟙 Y) = v := by change (Over.map b).map (𝟙 Y) ≫ v = v; simp
  have eqQ : hv.pointEquiv q = u ≫ a := by simpa only [Category.id_comp, NatTrans.id_app, idH] using hq (𝟙 G)
  have eqR : hu.pointEquiv r = v ≫ d := by simpa only [Category.id_comp, NatTrans.id_app, idA] using hr (𝟙 Y)
  have qr : q ≫ r = m • 𝟙 G := by
    apply hu.pointEquiv.injective
    rw [hr, NatTrans.id_app, Category.id_comp, eqQ, Category.assoc, ad]
    exact Over.OverMorphism.ext (hu.nsmul_id_comp m).symm
  have rq : r ≫ q = m • 𝟙 Y := by
    apply hv.pointEquiv.injective
    rw [hq, NatTrans.id_app, Category.id_comp, eqR, Category.assoc, da]
    exact Over.OverMorphism.ext (hv.nsmul_id_comp m).symm
  exact ⟨q,r,lq,lr,qr,rq,eqQ.symm⟩

private theorem section_kernel_test {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {H A : Over T} [AddObj H] [ModuleObj O H] [AddObj A] [ModuleObj O A]
    {G Y : Over S} [AddObj G] [ModuleObj O G] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj G ⟶ H} {v : (Over.map b).obj Y ⟶ A}
    (hv : IsGroupBaseChange (R := O) b v)
    {a : H ⟶ A} {q : G ⟶ Y} (comm : u ≫ a = (Over.map b).map q ≫ v)
    (x : 𝟙_ (Over S) ⟶ G) (z : 𝟙_ (Over T) ⟶ H) (xz : x.left ≫ u.left = b ≫ z.left) :
    x ≫ q = 0 ↔ b ≫ (z ≫ a).left = b ≫ (0 : 𝟙_ (Over T) ⟶ A).left := by
  have eqn : (x ≫ q).left ≫ v.left = b ≫ (z ≫ a).left := by
    change (x.left ≫ q.left) ≫ v.left = b ≫ z.left ≫ a.left
    have e : u.left ≫ a.left = q.left ≫ v.left := congrArg CommaMorphism.left comm
    rw [Category.assoc, ← e, ← Category.assoc, xz, Category.assoc]
  have zero : (0 : 𝟙_ (Over S) ⟶ Y).left ≫ v.left = b ≫ (0 : 𝟙_ (Over T) ⟶ A).left := by
    simpa only [map_zero] using hv.pullSection_comp (0 : 𝟙_ (Over T) ⟶ A)
  rw [← eqn, ← zero]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hv.pointEquiv.injective (Over.OverMorphism.ext h)⟩

private theorem section_on_fixed_source {T F K : Scheme.{0}}
    (t : T ⟶ F) (k : F ⟶ K) (α : T ⟶ K) (tk : t ≫ k = α)
    (B : Over K) (y : Over.mk k ⟶ B) :
    ∃ z : 𝟙_ (Over T) ⟶ (Over.pullback α).obj B, z.left ≫ pullback.fst B.hom α = t ≫ y.left := by
  let f : T ⟶ pullback B.hom α := pullback.lift (t ≫ y.left) (𝟙 T) (by rw [Category.assoc, y.w, Category.id_comp]; exact tk)
  exact ⟨Over.homMk f (pullback.lift_snd ..), pullback.lift_fst ..⟩

/-- The specialized isogeny and its opposite over one number field, with the
two commuting squares identifying their complex fibres with the given maps. -/
theorem exists_numberField_isogeny_pair {K : IntermediateField ℚ ℂ} [NumberField K]
    {O I : Type} [CommRing O] [Fintype I] (basis : Module.Basis I ℤ O)
    (B : Over (Spec (.of K))) [IsAbelianScheme B] [ModuleObj O B]
    {n : ℕ} (dim : SmoothOfRelativeDimension n B.hom)
    (X : Over (Spec (.of ℂ))) [IsAbelianScheme X] [ModuleObj O X]
    (f : (Over.pullback (specMap K.val.toRingHom)).obj B ⟶ X) [IsLinear (R := O) f]
    (g : X ⟶ (Over.pullback (specMap K.val.toRingHom)).obj B) [IsLinear (R := O) g]
    {m : ℕ} (hm : 0 < m) (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (incl : K ≤ F) (Y : Over (Spec (.of F)))
      (_ : IsAbelianScheme Y) (_ : ModuleObj O Y) (e : X ≅ (Over.pullback (specMap F.val.toRingHom)).obj Y),
      IsLinear (R := O) e.hom ∧
      let j := specMap F.val.toRingHom
      let s := specMap (IntermediateField.inclusion incl).toRingHom
      let H := (Over.pullback s).obj B
      ∃ (a : H ⟶ Y) (d : Y ⟶ H)
        (w : (Over.map j).obj ((Over.pullback (specMap K.val.toRingHom)).obj B) ⟶ H),
        IsGroupBaseChange (R := O) j w ∧
        w.left ≫ pullback.fst B.hom s = pullback.fst B.hom (specMap K.val.toRingHom) ∧
        IsLinear (R := O) a ∧ IsLinear (R := O) d ∧ a ≫ d = m • 𝟙 H ∧ d ≫ a = m • 𝟙 Y ∧
        w.left ≫ a.left = f.left ≫ e.hom.left ≫ pullback.fst Y.hom j ∧
        (e.hom.left ≫ pullback.fst Y.hom j) ≫ d.left = g.left ≫ w.left := by
  classical
  obtain ⟨T, incl, fin, finite, pts⟩ := Variety.exists_field_for_division_points B dim m hm
  let _ : NumberField T := ⟨⟩
  let k := (IntermediateField.inclusion incl).toRingHom
  let ι := specMap K.val.toRingHom
  let G := (Over.pullback ι).obj B
  let hB := Variety.isGroupBaseChange_counit (O := O) (A := B) ι
  let J := {x : Over.mk ι ⟶ B // m • x = 0}
  let _ : Fintype J := @Fintype.ofFinite J finite
  choose rep _ hrep using fun x : J ↦ pts x.1 x.2
  obtain ⟨R, finR, A, _, _, a, d, la, ld, ad, da, u, v, hu, hv, ut, ea⟩ :=
    exists_isogeny_pair_spread incl basis B X f g fg gf
  let t := algebraMap T R
  let α := t.comp k
  let H := (Over.pullback (specMap α)).obj B
  let i := R.val.toRingHom
  choose z hz using fun l : J ↦ section_on_fixed_source (specMap t) (specMap k)
    (specMap α) (spMap_comp_eq rfl) B (rep l)
  have : Algebra.FiniteType T R := (Subalgebra.fg_iff_finiteType _).mp finR
  have : Algebra.FiniteType ℚ R := (inferInstance : Algebra.FiniteType ℚ T).trans this
  have : A.left.IsSeparated := by
    rw [A.left.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  obtain ⟨F, _, σ, fixed, checks⟩ := ERH.CMReduction.exists_specialization_preserving_point_equations
    i.toRatAlgHom Subtype.val_injective (fun l ↦ (z l ≫ a).left) (fun _ ↦ (0 : 𝟙_ _ ⟶ A).left)
  let β := F.val.toRingHom.comp σ
  have base : β.comp t = T.val.toRingHom := RingHom.ext fun b ↦ fixed (t b)
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b).algHom T.val)
  have kb : β.comp α = K.val.toRingHom := congrArg (fun r : T →+* ℂ ↦ r.comp k) base
  let Y := (Over.pullback (specMap σ)).obj A
  let Yc := (Over.pullback (specMap F.val.toRingHom)).obj Y
  obtain ⟨w, hw, wt⟩ := factor_linear_base_change (specMap β) (specMap α) (spMap_comp_eq kb) hB
  obtain ⟨p, hp, pval⟩ := compose_linear_base_changes (spMap_comp_eq (f := σ) (g := F.val.toRingHom) rfl)
    (Variety.isGroupBaseChange_counit (O := O) (A := Y) (specMap F.val.toRingHom))
    (Variety.isGroupBaseChange_counit (O := O) (A := A) (specMap σ))
  obtain ⟨q, r, lq, lr, qr, rq, eqn⟩ := pullback_pair hw hp a d ad da
  obtain ⟨_, _⟩ := Variety.finiteEtale_of_isogeny_pair f g hm fg gf
  obtain ⟨_, _⟩ := Variety.finiteEtale_of_isogeny_pair q r hm qr rq
  have same (x : ComplexPoint G) : x ≫ f = 0 ↔ x ≫ q = 0 := by
    by_cases kill : m • x = 0
    · let geo : Over.mk ι ⟶ B := Over.homMk (x.left ≫ pullback.fst B.hom ι) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        change (x.left ≫ G.hom) ≫ ι = ι
        rw [x.w]; exact Category.id_comp _)
      have hgeo : m • geo = 0 := by
        let j : Over.mk ι ⟶ (Over.map ι).obj (𝟙_ (Over (Spec (.of ℂ)))) :=
          Over.homMk (𝟙 _) (by simp)
        have val : geo = j ≫ hB.pointEquiv x := by ext1; exact (Category.id_comp _).symm
        rw [val, ← comp_nsmul, ← map_nsmul, kill, map_zero, comp_zero]
      let l : J := ⟨geo,hgeo⟩
      have point {b : R →+* ℂ} (bt : b.comp t = T.val.toRingHom)
          {π : (Over.map (specMap b)).obj G ⟶ H} (hπ : π.left ≫ pullback.fst B.hom (specMap α) = pullback.fst B.hom ι) :
          x.left ≫ π.left = specMap b ≫ (z l).left := by
        apply pullback.hom_ext
        · rw [Category.assoc, hπ, Category.assoc, hz, ← Category.assoc, spMap_comp_eq bt]
          exact (hrep l).symm
        · change (x.left ≫ π.left) ≫ H.hom = (specMap b ≫ (z l).left) ≫ H.hom
          rw [Category.assoc, π.w, Category.assoc, (z l).w]
          change x.left ≫ G.hom ≫ specMap b = specMap b ≫ 𝟙 _
          rw [← Category.assoc, x.w, Category.comp_id]; exact Category.id_comp _
      exact (section_kernel_test hv ea x (z l) (point (b := i) rfl ut)).trans
        ((checks l).symm.trans (section_kernel_test hp eqn x (z l) (point base wt)).symm)
    · have ne {Z : Over (Spec (.of ℂ))} [AddObj Z] (j : G ⟶ Z) (k : Z ⟶ G)
          [IsAdditive k] (jk : j ≫ k = m • 𝟙 G) : x ≫ j ≠ 0 := by
        intro h
        apply kill
        rw [← Category.comp_id x, ← comp_nsmul, ← jk, ← Category.assoc, h, AddMonObj.zero_comp]
      exact iff_of_false (ne f g fg) (ne q r qr)
  obtain ⟨e, le, fe⟩ := Variety.iso_of_same_complex_kernel (O := O) f q same
  have inclF : T ≤ F := by
    intro x hx
    have h : β (t ⟨x,hx⟩) = x := RingHom.congr_fun base ⟨x,hx⟩
    exact h ▸ (σ (t ⟨x,hx⟩)).property
  let iKF := (IntermediateField.inclusion (incl.trans inclF)).toRingHom
  let j := specMap F.val.toRingHom
  let C := (Over.pullback (specMap iKF)).obj B
  have fixedBase : σ.comp α = iKF := RingHom.ext fun x ↦ F.val.injective (RingHom.congr_fun kb x)
  obtain ⟨vF, hvF, vFst⟩ := factor_linear_base_change (specMap σ) (specMap α)
    (spMap_comp_eq fixedBase) (Variety.isGroupBaseChange_counit (O := O) (A := B) (specMap iKF))
  obtain ⟨aF,dF,laF,ldF,adF,daF,commF⟩ := pullback_pair hvF
    (Variety.isGroupBaseChange_counit (O := O) (A := A) (specMap σ)) a d ad da
  obtain ⟨wF,hwF,wFst⟩ := factor_linear_base_change j (specMap iKF) (spMap_comp_eq rfl) hB
  have ww : wF.left ≫ vF.left = w.left := by
    apply pullback.hom_ext
    · rw [Category.assoc,vFst,wt]
      exact wFst
    · change (wF.left ≫ vF.left) ≫ H.hom = w.left ≫ H.hom
      rw [Category.assoc,vF.w,w.w]
      change wF.left ≫ C.hom ≫ specMap σ = G.hom ≫ specMap β
      rw [← Category.assoc,wF.w]
      change (G.hom ≫ j) ≫ specMap σ = G.hom ≫ specMap β
      rw [Category.assoc,spMap_comp_eq (show F.val.toRingHom.comp σ = β from rfl)]
  have forward : wF.left ≫ aF.left = f.left ≫ e.hom.left ≫ pullback.fst Y.hom j := by
    apply pullback.hom_ext
    · have h := congrArg CommaMorphism.left commF
      change vF.left ≫ a.left = aF.left ≫ pullback.fst A.hom (specMap σ) at h
      have ec := congrArg CommaMorphism.left eqn
      change w.left ≫ a.left = q.left ≫ p.left at ec
      rw [Category.assoc,← h,← Category.assoc,ww,ec,← fe,pval]
      simp only [Over.comp_left,Category.assoc]
      rfl
    · change (wF.left ≫ aF.left) ≫ Y.hom = (f.left ≫ e.hom.left ≫ pullback.fst Y.hom j) ≫ Y.hom
      rw [Category.assoc,aF.w,wF.w,Category.assoc,Category.assoc,pullback.condition,← Category.assoc,
        ← Category.assoc]
      change G.hom ≫ j = ((f.left ≫ e.hom.left) ≫ Yc.hom) ≫ j
      exact congrArg (fun t ↦ t ≫ j) (f ≫ e.hom).w.symm
  have : Epi f.left := Flat.epi_of_flat_of_surjective _
  have backward : (e.hom.left ≫ pullback.fst Y.hom j) ≫ dF.left = g.left ≫ wF.left := by
    apply (cancel_epi f.left).mp
    rw [← Category.assoc,← forward,Category.assoc]
    have H1 : aF.left ≫ dF.left = (m • 𝟙 C).left := congrArg CommaMorphism.left adF
    have H2 : f.left ≫ g.left = (m • 𝟙 G).left := congrArg CommaMorphism.left fg
    rw [H1,← Category.assoc f.left,H2]
    exact (hwF.nsmul_id_comp m).symm
  exact ⟨F,inferInstance,incl.trans inclF,Y,inferInstance,inferInstance,e,le,
    aF,dF,wF,hwF,wFst,laF,ldF,adF,daF,forward,backward⟩

/-- A complex abelian variety linearly isogenous to a number-field abelian
variety descends with the full order action. The ratio is witnessed by two
algebraic maps whose composites are multiplication by a positive integer. -/
theorem exists_numberField_of_isogeny {K : IntermediateField ℚ ℂ} [NumberField K]
    {O I : Type} [CommRing O] [Fintype I] (basis : Module.Basis I ℤ O)
    (B : Over (Spec (.of K))) [IsAbelianScheme B] [ModuleObj O B]
    {n : ℕ} (dim : SmoothOfRelativeDimension n B.hom)
    (X : Over (Spec (.of ℂ))) [IsAbelianScheme X] [ModuleObj O X]
    (f : (Over.pullback (specMap K.val.toRingHom)).obj B ⟶ X) [IsLinear (R := O) f]
    (g : X ⟶ (Over.pullback (specMap K.val.toRingHom)).obj B) [IsLinear (R := O) g]
    {m : ℕ} (hm : 0 < m) (fg : f ≫ g = m • 𝟙 _) (gf : g ≫ f = m • 𝟙 _) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F) (Y : Over (Spec (.of F)))
      (_ : IsAbelianScheme Y) (_ : ModuleObj O Y) (e : X ≅ (Over.pullback (specMap F.val.toRingHom)).obj Y),
      IsLinear (R := O) e.hom := by
  obtain ⟨F,_,h,Y,_,_,e,he,_⟩ := exists_numberField_isogeny_pair basis B dim X f g hm fg gf
  exact ⟨F,inferInstance,h,Y,inferInstance,inferInstance,e,he⟩

end New.ModelDescent
