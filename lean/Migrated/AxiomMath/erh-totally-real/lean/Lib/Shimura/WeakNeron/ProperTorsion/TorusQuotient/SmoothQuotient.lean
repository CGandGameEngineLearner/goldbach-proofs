import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient.GlueCharts
import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient.CosetGroup
import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient.LocalCosets
import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion.TorusQuotientGlue
open New.WeakNeron.ProperTorsion.TorusGrading New.WeakNeron.ProperTorsion.TorusQuotientLift New.WeakNeron.ProperTorsion.AffineThickening

variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {i : splitTorus S X ⟶ G}

theorem mem_of_act_mem [IsMonHom i] {W : G.left.Opens}
    (hW : (snd (splitTorus S X) G).left ⁻¹ᵁ W ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ W)
    {Z : Over S} (t : Z ⟶ splitTorus S X) (g : Z ⟶ G) {z : Z.left} (hz : z ∈ ((t ≫ i) * g).left ⁻¹ᵁ W) :
    z ∈ g.left ⁻¹ᵁ W := by
  let O := ((t ≫ i) * g).left ⁻¹ᵁ W
  let c : Over.mk (O.ι ≫ Z.hom) ⟶ Z := Over.homMk O.ι rfl
  have h := top_le_act hW (c ≫ t)⁻¹ (g := c ≫ ((t ≫ i) * g)) (fun y _ => y.2)
  rw [GrpObj.inv_comp, MonObj.comp_mul, Category.assoc, inv_mul_cancel_left] at h
  exact h (x := ⟨z, hz⟩) trivial

theorem basicOpen_le_of_sum [Module.Free ℤ X] [Module.Finite ℤ X] [IsMonHom i] {V W : G.left.Opens}
    (hV : (snd (splitTorus S X) G).left ⁻¹ᵁ V ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ V)
    (hW : (snd (splitTorus S X) G).left ⁻¹ᵁ W ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ W)
    {s : Finset X} {a : X → Γ(G.left, V)} (ha : ∀ χ, Wt i V (a χ) χ)
    (hs : G.left.basicOpen (∑ χ ∈ s, a χ) ≤ W) {χ : X} (hχ : χ ∈ s) : G.left.basicOpen (a χ) ≤ W := by
  intro y hy
  by_contra hyW
  let Z : Over S := Over.mk (G.left.fromSpecResidueField y ≫ G.hom)
  let g₀ : Z ⟶ G := Over.homMk (G.left.fromSpecResidueField y) rfl
  have hg : ∀ z, g₀.left z = y := fun z => G.left.fromSpecResidueField_apply y z
  have h₀ : ⊤ ≤ g₀.left ⁻¹ᵁ V := fun z _ => by
    change g₀.left z ∈ V
    rw [hg]; exact G.left.basicOpen_le _ hy
  have hr : IsReduced (splitTorus S X ⊗ Z).left := by
    have : IsReduced Z.left := inferInstanceAs (IsReduced (Spec _))
    have : Smooth (snd (splitTorus S X) Z).left :=
      smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) (torus_dim S X).smooth
    exact isReduced_of_smooth_field (k := G.left.residueField y) (snd (splitTorus S X) Z).left
  have key : (g₀.left.appLE V ⊤ h₀).hom (a χ) = 0 := by
    refine eq_zero_of_sum_chV Z s (fun χ => (g₀.left.appLE V ⊤ h₀).hom (a χ)) ?_ χ hχ
    generalize fst (splitTorus S X) Z = p
    generalize snd (splitTorus S X) Z = q
    have k := top_le_comp_left q h₀
    have : (((p ≫ i) * (q ≫ g₀)).left.appLE V ⊤ (top_le_act hV p k)).hom (∑ χ ∈ s, a χ) = 0 := by
      rw [← basicOpen_eq_bot_iff, eq_bot_iff, Scheme.basicOpen_appLE]
      intro z hz
      have h₁ : (q ≫ g₀).left z ∈ W := mem_of_act_mem hW p (q ≫ g₀) (hs hz.2)
      rw [Over.comp_left, Scheme.Hom.comp_apply, hg] at h₁
      exact hyW h₁
    set_option synthInstance.maxHeartbeats 100000 in
      rw [map_sum] at this
    refine Eq.trans (Finset.sum_congr rfl fun χ _ => ?_) this
    rw [ha χ _ p (q ≫ g₀) _ k, ← chV_val, val_comp q h₀ k]
  have h₂ := congrArg Z.left.basicOpen key
  rw [Scheme.basicOpen_appLE, Scheme.basicOpen_zero] at h₂
  obtain ⟨z⟩ : Nonempty Z.left := inferInstanceAs (Nonempty (Spec _))
  exact h₂.le (x := z) ⟨trivial, by
    change g₀.left z ∈ G.left.basicOpen (a χ)
    rw [hg]; exact hy⟩

theorem exists_invariant [Module.Free ℤ X] [Module.Finite ℤ X] [hi : IsMonHom i] {V W : G.left.Opens}
    (hV : GoodOpen i V)
    (hW : (snd (splitTorus S X) G).left ⁻¹ᵁ W ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ W)
    {x : G.left} (hxV : x ∈ V) (hxW : x ∈ W) :
    ∃ a : wtZero i V, x ∈ G.left.basicOpen a.1 ∧ G.left.basicOpen a.1 ≤ W := by
  obtain ⟨h₁, h₂, u, hu⟩ := hV
  obtain ⟨f, hf, hx⟩ := h₁.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hxV
  obtain ⟨d, hd, rfl⟩ := (functions_graded_by_weights S G X i hi V h₁ h₂).1 f
  have hx' := (G.left.mem_basicOpen _ x hxV).1 hx
  set_option synthInstance.maxHeartbeats 100000 in
    rw [Finsupp.sum, map_sum] at hx'
  obtain ⟨χ, hχ, h⟩ := IsLocalRing.exists_of_isUnit_sum hx'
  have hw : Wt i V (d χ * ((u (Multiplicative.ofAdd χ))⁻¹).val) 0 := by
    simpa only [add_neg_cancel] using (hd χ).mul (Wt.inv (hu χ))
  have e : G.left.basicOpen (d χ * ((u (Multiplicative.ofAdd χ))⁻¹).val) = G.left.basicOpen (d χ) := by
    rw [Scheme.basicOpen_mul, G.left.basicOpen_of_isUnit (Units.isUnit _), inf_eq_left]
    exact G.left.basicOpen_le _
  exact ⟨⟨_, hw⟩, e.ge ((G.left.mem_basicOpen _ x hxV).2 h), e.le.trans (basicOpen_le_of_sum h₂ hW hd hf hχ)⟩

theorem goodOpen_basicOpen {V : G.left.Opens} (hV : GoodOpen i V) {a : Γ(G.left, V)} (ha : Wt i V a 0) :
    GoodOpen i (G.left.basicOpen a) := by
  obtain ⟨h₁, h₂, u, hu⟩ := hV
  refine ⟨h₁.basicOpen a, ?_, (Units.map (AffineThickening.rs (G.left.basicOpen_le a)).toMonoidHom).comp u,
    fun χ => Wt.res (hu χ) _⟩
  let U := (snd (splitTorus S X) G).left ⁻¹ᵁ G.left.basicOpen a
  let c : Over.mk (U.ι ≫ (splitTorus S X ⊗ G).hom) ⟶ splitTorus S X ⊗ G := Over.homMk U.ι rfl
  have h : ⊤ ≤ (c ≫ snd _ _).left ⁻¹ᵁ G.left.basicOpen a := fun y _ => y.2
  have k := h.trans ((c ≫ snd _ _).left.preimage_mono (G.left.basicOpen_le a))
  have e := congrArg (Scheme.basicOpen _) (ha _ (c ≫ fst _ _) (c ≫ snd _ _) (top_le_act h₂ _ k) k)
  rw [← chV_val, chV_zero, Units.val_one, _root_.one_mul, Scheme.basicOpen_appLE, Scheme.basicOpen_appLE] at e
  have h' := ((le_inf le_rfl h).trans e.ge).trans inf_le_right
  rw [Category.assoc, ← MonObj.comp_mul] at h'
  exact fun y hy => h' (x := ⟨y, hy⟩) trivial

def invPresheaf (i : splitTorus S X ⟶ G) : G.left.Opensᵒᵖ ⥤ CommRingCat.{0} :=
  subPresheaf (wtZero i) (fun _ _ h _ ha => Wt.res ha h) id monotone_id

def invIncl (i : splitTorus S X ⟶ G) : invPresheaf i ⟶ G.left.presheaf where
  app U := CommRingCat.ofHom (wtZero i U.unop).subtype
  naturality _ _ _ := rfl

theorem graded_of_goodOpen [hi : IsMonHom i] {V : G.left.Opens} (hV : GoodOpen i V) : Graded i V :=
  functions_graded_by_weights S G X i hi V hV.1 hV.2.1

theorem surjective_toSpec [IsMonHom i] {U : G.left.Opens} (hU : GoodOpen i U) :
    Surjective (ThickGlue.toSpec (invIncl i) U) := by
  have h : Function.Surjective (PrimeSpectrum.comap (wtZero i U).subtype) := fun x => by
    refine (PrimeSpectrum.mem_range_comap_iff (wtZero i U).subtype (p := x)).2
      (le_antisymm (fun a ha => ?_) Ideal.le_comap_map)
    have := (graded_of_goodOpen hU).mem_map (A := wtZero i U) x.asIdeal (RingHom.id _) a ha
    rwa [Ideal.map_id] at this
  have : Surjective (Spec.map ((invIncl i).app (op U))) := ⟨h⟩
  rw [ThickGlue.toSpec, ← hU.1.isoSpec_hom]
  infer_instance

theorem isOpenImmersion_basicOpen [IsMonHom i] {U : G.left.Opens} (hU : GoodOpen i U) (a : wtZero i U)
    (W : G.left.Opens) (e : W = G.left.basicOpen a.1) (h : W ≤ U) :
    IsOpenImmersion (Spec.map ((invPresheaf i).map (homOfLE h).op)) := by
  have hW : GoodOpen i W := by
    rw [e]
    exact goodOpen_basicOpen hU a.2
  have key : ∀ {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (r : R),
      (letI := f.toAlgebra; IsLocalization.Away r T) → IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) :=
    fun {R T} _ _ f r hr => by
      let := f.toAlgebra
      exact IsOpenImmersion.of_isLocalization (S := T) r
  exact key _ a ((graded_of_goodOpen hU).isLocalization hU.1 a W h e (graded_of_goodOpen hW))

def invConst (i : splitTorus S X ⟶ G) (U : G.left.Opens) : Γ(S, ⊤) ⟶ (invPresheaf i).obj (op U) :=
  CommRingCat.ofHom (R := Γ(S, ⊤)) (S := wtZero i U) ((G.hom.appLE ⊤ U le_top).hom.codRestrict _ fun c =>
    isWt_appLE_of_invariant G.hom (fun Z t g => by rw [Over.w, Over.w]) ⊤ le_top c)

theorem invConst_map (U V : G.left.Opens) (h : U ≤ V) :
    invConst i V ≫ (invPresheaf i).map (homOfLE h).op = invConst i U :=
  CommRingCat.hom_ext (RingHom.ext fun c =>
    Subtype.ext congr($(G.hom.appLE_map (U := ⊤) le_top (homOfLE h).op).hom c))

theorem exists_quotient [IsAffine S] [Module.Free ℤ X] [Module.Finite ℤ X] [hi : IsMonHom i]
    (hc : ∀ x : G.left, ∃ V, x ∈ V ∧ GoodOpen i V) :
    ∃ (B : Over S) (q : G ⟶ B), ∀ b : B.left, ∃ V : B.left.Opens, b ∈ V ∧ IsAffineOpen V ∧
      GoodOpen i (q.left ⁻¹ᵁ V) ∧ (∀ a : Γ(G.left, q.left ⁻¹ᵁ V), Wt i _ a 0 ↔ ∃ c, (q.left.app V).hom c = a) ∧
      Function.Injective (q.left.app V).hom := by
  obtain ⟨B, j, σ, h, H⟩ := exists_scheme G.left {V | GoodOpen i V}
    (fun x => by obtain ⟨V, h, h'⟩ := hc x; exact ⟨⟨V, h'⟩, h⟩) (invPresheaf i) (invIncl i)
    (fun U hU a => goodOpen_basicOpen hU a.2)
    (fun U hU V hV x hx hx' => exists_invariant hU hV.2.1 hx hx')
    (fun U hU => surjective_toSpec hU) (fun U hU => isOpenImmersion_basicOpen hU)
    G.hom (invConst i) invConst_map (fun U => rfl)
  refine ⟨Over.mk σ, Over.homMk j h, fun b => ?_⟩
  obtain ⟨V, hb, hV, hg, φ, hφ⟩ := H b
  have hb' := ConcreteCategory.bijective_of_isIso φ.hom
  have e : ∀ c, (j.app V).hom c = (show wtZero i (j ⁻¹ᵁ V) from φ.hom.hom c).1 := fun c => congr($(hφ).hom c).symm
  refine ⟨V, hb, hV, hg, ?_⟩
  change (∀ a : Γ(G.left, j ⁻¹ᵁ V), Wt i _ a 0 ↔ ∃ c, (j.app V).hom c = a) ∧ Function.Injective (j.app V).hom
  refine ⟨fun a => ⟨fun ha => ?_, ?_⟩, fun c c' hc => hb'.1 (Subtype.ext ((e c).symm.trans (hc.trans (e c'))))⟩
  · obtain ⟨c, hc⟩ := hb'.2 (⟨a, ha⟩ : wtZero i _)
    exact ⟨c, (e c).trans (congrArg Subtype.val hc)⟩
  · rintro ⟨c, rfl⟩
    rw [e]
    exact (φ.hom.hom c).2

theorem isSeparated_of_unit (B : Over S) [GrpObj B] [IsClosedImmersion (η[B]).left] : IsSeparated B.hom := by
  have h : IsPullback (lift (𝟙 B) (𝟙 B)) (toUnit B) ((fst B B)⁻¹ * snd B B) η[B] := by
    refine IsPullback.of_isLimit' ⟨by
      rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, inv_mul_cancel]; rfl⟩
      (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ fst _ _) (fun s => ?_) (fun s => toUnit_unique _ _)
        (fun s m h₁ _ => by rw [← h₁, Category.assoc, lift_fst, Category.comp_id]))
    have e := s.condition
    rw [MonObj.comp_mul, GrpObj.comp_inv, toUnit_unique s.snd (toUnit _), ← Hom.one_def, inv_mul_eq_one] at e
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using e
  have h' : IsClosedImmersion (lift (𝟙 B) (𝟙 B)).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (h.map (Over.forget S)).flip ‹_›
  exact ⟨h'⟩

theorem geometricallyConnected_of_comp {Y Z : Scheme.{0}} (p : Y ⟶ Z) (f : Z ⟶ S)
    [Surjective p] [h : GeometricallyConnected (p ≫ f)] : GeometricallyConnected f := by
  refine ⟨fun K _ y W a b hW => ?_⟩
  have : ConnectedSpace ↥(pullback p a) :=
    h.geometrically_connectedSpace y _ _ ((IsPullback.of_hasPullback p a).paste_vert hW)
  exact (pullback.snd p a).surjective.connectedSpace (pullback.snd p a).continuous

theorem main : ∀ (k : Type) [Field k] (G : Over (Spec (.of k))) [GrpObj G], SmConn G → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (i : splitTorus (Spec (.of k)) X ⟶ G), IsMonHom i → (∀ x : G.left, ∃ V, x ∈ V ∧ GoodOpen i V) → ∃ (B : Over (Spec (.of k))) (_ : GrpObj B) (q : G ⟶ B), IsQuot i q := by
  intro k _ G _ ⟨hcomm, hsm, _, hqc, hgc⟩ X _ _ _ i hi hc
  obtain ⟨B, q, H⟩ := exists_quotient hc
  have haff : IsAffineHom q.left := isAffineHom_of_forall_exists_isAffineOpen _ fun b => by
    obtain ⟨V, hb, hV, hg, -⟩ := H b
    exact ⟨V, hb, hV, hg.1⟩
  obtain ⟨hm, hf, hs, hsB, hfib⟩ := New.WeakNeron.ProperTorsion.LocTriv.main _ X G B i q hi haff fun b => by
    obtain ⟨V, hb, hV, hg, h₁, h₂⟩ := H b
    exact ⟨V, hb, hV, h₁, h₂, hg.2⟩
  obtain ⟨_, hcB, hq, hker⟩ := New.WeakNeron.ProperTorsion.grpObj_of_flat_coset_quotient _ G _ B i q hi hm hf hs inferInstance hfib
  have hsB := hsB hsm
  have hw : q.left ≫ B.hom = G.hom := Over.w q
  have : IsClosedImmersion (η[B]).left := isClosedImmersion_of_comp_eq_id (Y := Spec (.of k)) B.hom _ (Over.w _)
  have hgB : GeometricallyConnected B.hom := by
    have : GeometricallyConnected (q.left ≫ B.hom) := hw ▸ hgc
    exact geometricallyConnected_of_comp q.left B.hom
  have hqB : QuasiCompact B.hom := by
    have : CompactSpace G.left := (quasiCompact_iff_compactSpace G.hom).1 hqc
    have : CompactSpace B.left := q.left.surjective.compactSpace q.left.continuous
    exact (quasiCompact_iff_compactSpace B.hom).2 this
  exact ⟨B, _, q, hi, hq, hf, hs, haff, hker, hcB, hsB, isSeparated_of_unit B, hqB, hgB⟩
end New.WeakNeron.ProperTorsion.TorusQuotientGlue
