import Lib.Shimura.AbelianScheme.CubeKuenneth
import Lib.Shimura.AbelianScheme.CubeFrameTest

/-!
# Small-extension lifting and openness of the fibre-trivial locus

Ports square-zero small-extension lifting (`exists_frame_of_small_extension`) and openness of the
fibre-trivial locus (`hasFrame_basicOpen_of_hasFrame_fibre`) natively onto `New.LineBundle` and
`New.IsAbelianScheme`.

## Main results

* `New.IsAbelianScheme.prod`: the fibre product `A ⊗ B` of two abelian schemes over `S` is an
  abelian scheme.
* `New.CubePerf.exists_frame_of_small_extension`: over a local ring `R` with square-zero socle
  element `ε`, a line bundle `L` on `A ⊗ A` that is trivial on `A × {0}`, `{0} × A`, and modulo
  `ε` is trivial on `A ⊗ A`.
* `New.CubePerf.hasFrame_basicOpen_of_hasFrame_fibre`: given `Perf (A ⊗ A).hom L`, triviality on
  `A × {0}`, `{0} × A`, and on one field fibre `g₀ : R →+* K`, `L` is trivial over a basic open
  `D(r)` containing `g₀`.

## Next consumer

Consumed by `CubeFromPerf.lean` (`triv_of_faces` → `theoremOfTheCube_of_perfAll` → `CubeLaw.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry TopologicalSpace

namespace New.CubePerf

/-- Global functions on an abelian scheme over an arbitrary base equal the global functions on the
base. -/
def GlobalFns : Prop :=
  ∀ (S : Scheme.{0}) (A : Over S) [IsAbelianScheme A], Function.Bijective A.hom.appTop.hom

/-- The fibre product of two abelian schemes over `S` is an abelian scheme. -/
instance isAbelianScheme_tensor {S : Scheme.{0}} (A B : Over S)
    [iA : IsAbelianScheme A] [iB : IsAbelianScheme B] : IsAbelianScheme (A ⊗ B) where
  toAddObj := inferInstance
  toSmooth := by
    change Smooth (pullback.fst A.hom B.hom ≫ A.hom)
    infer_instance
  toIsProper := by
    change IsProper (pullback.fst A.hom B.hom ≫ A.hom)
    infer_instance
  nsmul_surjective m hm := by
    have hA : Surjective (m • 𝟙 A).left := iA.nsmul_surjective m hm
    have hB : Surjective (m • 𝟙 B).left := iB.nsmul_surjective m hm
    have h_eq : (m • 𝟙 (A ⊗ B)).left = pullback.map A.hom B.hom A.hom B.hom
        (m • 𝟙 A).left (m • 𝟙 B).left (𝟙 S)
        (by rw [Category.comp_id, Over.w]) (by rw [Category.comp_id, Over.w]) := by
      have h1 : (m • 𝟙 (A ⊗ B)) ≫ fst A B = fst A B ≫ (m • 𝟙 A) := by
        simp [AddMonObj.comp_nsmul, AddMonObj.nsmul_comp]
      have h2 : (m • 𝟙 (A ⊗ B)) ≫ snd A B = snd A B ≫ (m • 𝟙 B) := by
        simp [AddMonObj.comp_nsmul, AddMonObj.nsmul_comp]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact congrArg CommaMorphism.left h1
      · rw [pullback.lift_snd]
        exact congrArg CommaMorphism.left h2
    rw [h_eq]
    -- Factor `pullback.map f g (𝟙 S)` as `(f ×_S id) ≫ (id ×_S g)`, each a base change of a
    -- surjective morphism.
    let mid : pullback A.hom B.hom ⟶ pullback A.hom B.hom :=
      pullback.lift (pullback.fst A.hom B.hom ≫ (m • 𝟙 A).left) (pullback.snd A.hom B.hom)
        (by rw [Category.assoc, Over.w, pullback.condition])
    let step2 : pullback A.hom B.hom ⟶ pullback A.hom B.hom :=
      pullback.lift (pullback.fst A.hom B.hom) (pullback.snd A.hom B.hom ≫ (m • 𝟙 B).left)
        (by rw [Category.assoc, Over.w, ← pullback.condition])
    have hfac : pullback.map A.hom B.hom A.hom B.hom (m • 𝟙 A).left (m • 𝟙 B).left (𝟙 S)
        (by rw [Category.comp_id, Over.w]) (by rw [Category.comp_id, Over.w]) = mid ≫ step2 := by
      apply pullback.hom_ext <;> simp [mid, step2]
    rw [hfac]
    have hpb1 : IsPullback mid (pullback.fst A.hom B.hom) (pullback.fst A.hom B.hom) (m • 𝟙 A).left := by
      have rect : IsPullback (mid ≫ pullback.snd A.hom B.hom) (pullback.fst A.hom B.hom) B.hom
          ((m • 𝟙 A).left ≫ A.hom) := by
        rw [pullback.lift_snd, Over.w]
        exact (IsPullback.of_hasPullback A.hom B.hom).flip
      exact IsPullback.of_right rect (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback A.hom B.hom).flip
    have hpb2 : IsPullback step2 (pullback.snd A.hom B.hom) (pullback.snd A.hom B.hom) (m • 𝟙 B).left := by
      have rect : IsPullback (step2 ≫ pullback.fst A.hom B.hom) (pullback.snd A.hom B.hom) A.hom
          ((m • 𝟙 B).left ≫ B.hom) := by
        rw [pullback.lift_fst, Over.w]
        exact IsPullback.of_hasPullback A.hom B.hom
      exact IsPullback.of_right rect (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback A.hom B.hom)
    have : Surjective mid := MorphismProperty.of_isPullback hpb1.flip hA
    have : Surjective step2 := MorphismProperty.of_isPullback hpb2.flip hB
    infer_instance

/-! ## Stalk germ calculus and square-zero small-extension lifting -/

namespace SmallExtLift

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{0}}

private def gr (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) : Γ(X, U) →+* Y.presheaf.stalk y :=
  (Y.presheaf.germ (f ⁻¹ᵁ U) y h).hom.comp (f.app U).hom

private lemma gr_res (f : Y ⟶ X) (y : Y) {U V : X.Opens} (hle : V ≤ U) (h : f y ∈ V) (a : Γ(X, U)) :
    gr f y V h (rs X hle a) = gr f y U (hle h) a := by
  have e := congrArg (fun q ↦ q.hom a) (f.naturality (homOfLE hle).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact (congrArg (Y.presheaf.germ (f ⁻¹ᵁ V) y h).hom e).trans
    (TopCat.Presheaf.germ_res_apply Y.presheaf _ y h _)

private lemma gr_app (f : Z ⟶ Y) (g : Y ⟶ X) (z : Z) (U : X.Opens) (h : f z ∈ g ⁻¹ᵁ U) (a : Γ(X, U)) :
    gr f z (g ⁻¹ᵁ U) h ((g.app U).hom a) = gr (f ≫ g) z U h a := rfl

private lemma gr_appLE (f : Z ⟶ Y) (g : Y ⟶ X) (z : Z) (U : X.Opens) (V : Y.Opens) (e : V ≤ g ⁻¹ᵁ U)
    (h : f z ∈ V) (a : Γ(X, U)) :
    gr f z V h ((g.appLE U V e).hom a) = gr (f ≫ g) z U (e h) a :=
  gr_res f z e h _

private lemma gr_congr {f g : Y ⟶ X} (e : f = g) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)) :
    gr f y U h a = gr g y U (e ▸ h) a := by subst e; rfl

private lemma gr_ext {V : X.Opens} {a b : Γ(X, V)}
    (h : ∀ x (hx : (𝟙 X : X ⟶ X) x ∈ V), gr (𝟙 X) x V hx a = gr (𝟙 X) x V hx b) : a = b :=
  TopCat.Presheaf.section_ext X.sheaf V _ _ h

private lemma isUnit_of_gr {V : X.Opens} {a : Γ(X, V)}
    (h : ∀ x (hx : (𝟙 X : X ⟶ X) x ∈ V), IsUnit (gr (𝟙 X) x V hx a)) : IsUnit a :=
  X.toRingedSpace.isUnit_of_isUnit_germ _ _ h

variable {R : Type} [CommRing R]

private def cstS (p : X ⟶ Spec (CommRingCat.of R)) (x : X) : R →+* X.presheaf.stalk x :=
  (gr p x ⊤ trivial).comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

private lemma gr_cst (f : Z ⟶ X) (p : X ⟶ Spec (CommRingCat.of R)) (z : Z) (V : X.Opens)
    (h : f z ∈ V) (r : R) : gr f z V h (cst p V r) = cstS (f ≫ p) z r := by
  change gr f z V h (rs X le_top ((p.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))) = _
  rw [gr_res f z le_top h]
  rfl

private lemma cstS_comp {R' : Type} [CommRing R'] (φ : R →+* R') (p : X ⟶ Spec (CommRingCat.of R'))
    (x : X) (r : R) :
    cstS (p ≫ Spec.map (CommRingCat.ofHom φ)) x r = cstS p x (φ r) := by
  have e := congrArg (fun q ↦ q.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e
  exact congrArg (gr p x ⊤ trivial) e.symm

section Quot

variable {R' : Type} [CommRing R'] {φ : R →+* R'} {p : X ⟶ Spec (CommRingCat.of R)}
  {π : Y ⟶ X} {f' : Y ⟶ Spec (CommRingCat.of R')}

private lemma app_surj (hφ : Function.Surjective φ)
    (H : IsPullback π f' p (Spec.map (CommRingCat.ofHom φ))) {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Surjective (π.app V).hom := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _ hφ
  have : IsClosedImmersion π := MorphismProperty.of_isPullback H.flip this
  exact π.app_surjective V hV

private lemma mem_of_app_eq_zero (hφ : Function.Surjective φ)
    (H : IsPullback π f' p (Spec.map (CommRingCat.ofHom φ))) {V : X.Opens} (hV : IsAffineOpen V)
    (a : Γ(X, V)) (ha : (π.app V).hom a = 0) : a ∈ (RingHom.ker φ).map (cst p V) := by
  have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := V) (UY := π ⁻¹ᵁ V) le_top
    le_top (by simp)).mp (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _)
      (isAffineOpen_top _) hV)
  set J := (RingHom.ker φ).map (cst p V)
  let l : R' →+* Γ(X, V) ⧸ J := φ.liftOfSurjective hφ ⟨(Ideal.Quotient.mk J).comp (cst p V),
    fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)⟩
  have hl : ∀ r, l (φ r) = Ideal.Quotient.mk J (cst p V r) := fun r ↦
    φ.liftOfSurjective_comp_apply hφ _ r
  have w : p.appLE ⊤ V le_top ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) =
      (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top ≫
        (Scheme.ΓSpecIso (CommRingCat.of R')).hom ≫ CommRingCat.ofHom l := by
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R)).inv]
    have : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom φ)).appTop := Scheme.Hom.appLE_eq_app _
    rw [this, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]
    ext r
    exact (hl r).symm
  have e := congrArg (fun q ↦ q.hom a) (po.inl_desc _ _ w)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Scheme.Hom.appLE_eq_app, ha, map_zero] at e
  exact Ideal.Quotient.eq_zero_iff_mem.1 e.symm

end Quot

private lemma mem_of_flat [IsLocalRing R] {ε : R} (hε : ε ≠ 0) {B : Type} [CommRing B]
    (c : R →+* B) (hf : c.Flat) (a : B) (ha : c ε * a = 0) :
    a ∈ (IsLocalRing.maximalIdeal R).map c := by
  let := c.toAlgebra
  have : Module.Flat R B := hf
  obtain ⟨l, d, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := B)
    (f := fun _ : Unit ↦ ε) (x := fun _ ↦ a)
    (by rw [Fintype.sum_unique, Algebra.smul_def]; exact ha)
  have : a = ∑ j, d () j • y j := hy ()
  rw [this]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem c ?_)
  have h := hc j
  rw [Fintype.sum_unique] at h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact hε (hu.mul_left_eq_zero.1 h)

private lemma cst_flat (p : X ⟶ Spec (CommRingCat.of R)) [Flat p] {V : X.Opens}
    (hV : IsAffineOpen V) : (cst p V).Flat := by
  have h_eq : cst p V = (p.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    ext r
    rfl
  rw [h_eq]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv))
    (p.flat_appLE (isAffineOpen_top _) hV le_top)

private lemma mul_eq_zero_of_mem {B : Type*} [CommRing B] (c : R →+* B) {I : Ideal R} {ε : R}
    (h : ∀ a ∈ I, a * ε = 0) {b : B} (hb : b ∈ I.map c) : c ε * b = 0 := by
  have : I.map c ≤ RingHom.ker (RingHom.id B) ⊔ (Ideal.span {c ε}).annihilator := by
    refine le_sup_of_le_right (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
    rw [Ideal.mem_comap, Ideal.span, Submodule.mem_annihilator_span_singleton, smul_eq_mul,
      ← map_mul, h a ha, map_zero]
  have h2 := this hb
  rw [(RingHom.injective_iff_ker_eq_bot _).1 (fun _ _ e ↦ e), bot_sup_eq, Ideal.span,
    Submodule.mem_annihilator_span_singleton, smul_eq_mul] at h2
  rw [mul_comm, h2]

private lemma gr_cocycle {ι : Type} (L : LineBundle X ι) (f : Z ⟶ X) (z : Z) {i j k : ι}
    (hi : f z ∈ L.opens i) (hj : f z ∈ L.opens j) (hk : f z ∈ L.opens k) :
    gr f z (L.opens i ⊓ L.opens j) ⟨hi, hj⟩ (transUnit L i j).val *
      gr f z (L.opens j ⊓ L.opens k) ⟨hj, hk⟩ (transUnit L j k).val =
    gr f z (L.opens i ⊓ L.opens k) ⟨hi, hk⟩ (transUnit L i k).val := by
  have hm : f z ∈ L.opens i ⊓ L.opens j ⊓ L.opens k := ⟨⟨hi, hj⟩, hk⟩
  have hcoc : rs X (inf_le_left : L.opens i ⊓ L.opens j ⊓ L.opens k ≤ L.opens i ⊓ L.opens j)
        (transUnit L i j).val *
      rs X (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        L.opens i ⊓ L.opens j ⊓ L.opens k ≤ L.opens j ⊓ L.opens k) (transUnit L j k).val =
      rs X (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        L.opens i ⊓ L.opens j ⊓ L.opens k ≤ L.opens i ⊓ L.opens k) (transUnit L i k).val := by
    refine eq_of_ofSection_eq fun A t ht ↦ ?_
    obtain ⟨h1, htk⟩ := landsIn_inf.1 ht
    obtain ⟨hti, htj⟩ := landsIn_inf.1 h1
    dsimp only [rs]
    rw [map_mul, Pi.mul_apply, Pi.mul_apply,
      PointFn.ofSection_map _ (homOfLE inf_le_left).op ht,
      PointFn.ofSection_map _ (homOfLE _).op ht,
      PointFn.ofSection_map _ (homOfLE _).op ht,
      ofSection_transUnit L i j (landsIn_inf.2 ⟨hti, htj⟩),
      ofSection_transUnit L j k (landsIn_inf.2 ⟨htj, htk⟩),
      ofSection_transUnit L i k (landsIn_inf.2 ⟨hti, htk⟩)]
    exact L.transition_trans i j k A t hti htj htk
  have := congrArg (gr f z _ hm) hcoc
  rw [map_mul, gr_res, gr_res, gr_res] at this
  exact this

private lemma transUnit_pull_val {ι : Type} (L : LineBundle X ι) (F : Y ⟶ X) (i j : ι) :
    (transUnit (L.pull F) i j).val =
      (F.appLE (L.opens i ⊓ L.opens j) ((L.pull F).opens i ⊓ (L.pull F).opens j)
        (by rw [F.preimage_inf]; rfl)).hom (transUnit L i j).val := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  rw [ofSection_transUnit (L.pull F) i j ht, PointFn.ofSection_appLE F _ _ ht]
  have ht' : LandsIn (t ≫ F) (L.opens i ⊓ L.opens j) := by
    obtain ⟨hi, hj⟩ := landsIn_inf.1 ht
    exact landsIn_inf.2 ⟨landsIn_preimage.1 hi, landsIn_preimage.1 hj⟩
  exact (ofSection_transUnit L i j ht').symm

private lemma gr_unitSec {ι : Type} {L : LineBundle X ι} {F : Y ⟶ X}
    {t : ∀ i : ι, Γ(Y, (L.pull F).opens i)ˣ}
    (ht : ∀ i j, rs Y inf_le_left (t i).val =
      (transUnit (L.pull F) i j).val * rs Y inf_le_right (t j).val)
    (r : Z ⟶ Y) (z : Z) {i j : ι} (hi : F (r z) ∈ L.opens i) (hj : F (r z) ∈ L.opens j) :
    gr r z ((L.pull F).opens i) hi (t i).val =
      gr (r ≫ F) z (L.opens i ⊓ L.opens j) ⟨hi, hj⟩ (transUnit L i j).val *
        gr r z ((L.pull F).opens j) hj (t j).val := by
  have hm : r z ∈ (L.pull F).opens i ⊓ (L.pull F).opens j := ⟨hi, hj⟩
  have := congrArg (gr r z _ hm) (ht i j)
  rw [map_mul, gr_res, gr_res, transUnit_pull_val, gr_appLE] at this
  exact this

private lemma hasFrame_of_refine {ι : Type} (L : LineBundle X ι) {I : Type} (V : I → X.Opens)
    (hV : ⨆ a, V a = ⊤) (j : I → ι) (hj : ∀ a, V a ≤ L.opens (j a)) (w : ∀ a, Γ(X, V a))
    (hw : ∀ a, IsUnit (w a))
    (H : ∀ a b x (ha : (𝟙 X : X ⟶ X) x ∈ V a) (hb : (𝟙 X : X ⟶ X) x ∈ V b),
      gr (𝟙 X) x _ ha (w a) = gr (𝟙 X) x (L.opens (j a) ⊓ L.opens (j b)) ⟨hj a ha, hj b hb⟩
        (transUnit L (j a) (j b)).val * gr (𝟙 X) x _ hb (w b)) :
    HasFrame L := by
  rw [hasFrame_iff_exists_unitSec]
  have cov : ∀ x : X, ∃ a, x ∈ V a := fun x ↦
    Opens.mem_iSup.1 (show x ∈ ⨆ a, V a by rw [hV]; trivial)
  have glue : ∀ i : ι, ∃ s : Γ(X, L.opens i), ∀ a x (hi : (𝟙 X : X ⟶ X) x ∈ L.opens i)
      (ha : (𝟙 X : X ⟶ X) x ∈ V a), gr (𝟙 X) x _ hi s =
        gr (𝟙 X) x (L.opens i ⊓ L.opens (j a)) ⟨hi, hj a ha⟩ (transUnit L i (j a)).val *
          gr (𝟙 X) x _ ha (w a) := by
    intro i
    let u : ∀ a, Γ(X, L.opens i ⊓ V a) := fun a ↦
      rs X (inf_le_inf_left _ (hj a)) (transUnit L i (j a)).val * rs X inf_le_right (w a)
    have hu : ∀ a x (h : (𝟙 X : X ⟶ X) x ∈ L.opens i ⊓ V a), gr (𝟙 X) x _ h (u a) =
        gr (𝟙 X) x (L.opens i ⊓ L.opens (j a)) ⟨h.1, hj a h.2⟩ (transUnit L i (j a)).val *
          gr (𝟙 X) x _ h.2 (w a) := fun a x h ↦
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (gr_res _ x _ h _) (gr_res _ x _ h _))
    obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' (fun a ↦ L.opens i ⊓ V a) (L.opens i)
      (fun _ ↦ homOfLE inf_le_left) (fun x hx ↦ by
        obtain ⟨a, ha⟩ := cov x
        exact Opens.mem_iSup.2 ⟨a, hx, ha⟩) u
      (fun a b ↦ gr_ext (V := (L.opens i ⊓ V a) ⊓ (L.opens i ⊓ V b)) fun x hx ↦ by
        refine (gr_res _ x inf_le_left hx _).trans
          (Eq.trans ?_ (gr_res _ x inf_le_right hx _).symm)
        refine (hu a x hx.1).trans (Eq.trans ?_ (hu b x hx.2).symm)
        rw [H a b x hx.1.2 hx.2.2, ← mul_assoc,
          gr_cocycle L _ x hx.1.1 (hj a hx.1.2) (hj b hx.2.2)])
    refine ⟨s, fun a x hi ha ↦ ?_⟩
    have hm : (𝟙 X : X ⟶ X) x ∈ L.opens i ⊓ V a := ⟨hi, ha⟩
    exact (gr_res _ x inf_le_left hm s).symm.trans ((congrArg (gr _ x _ hm) (hs a)).trans (hu a x hm))
  choose s hs using glue
  have hu : ∀ i, IsUnit (s i) := fun i ↦ isUnit_of_gr fun x hx ↦ by
    obtain ⟨a, ha⟩ := cov x
    rw [hs i a x hx ha]
    exact ((Units.isUnit _).map _).mul ((hw a).map _)
  refine ⟨fun i ↦ (hu i).unit, fun i k ↦ gr_ext fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := cov x
  refine (gr_res _ x inf_le_left hx (s i)).trans (Eq.trans ?_ ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) rfl (gr_res _ x inf_le_right hx (s k)))).symm)
  rw [hs i a x hx.1 ha, hs k a x hx.2 ha, ← mul_assoc, ← gr_cocycle L _ x hx.1 hx.2 (hj a ha)]

private lemma isUnit_one_add {B : Type*} [CommRing B] {e : B} (he : e * e = 0) (b : B) :
    IsUnit (1 + e * b) :=
  IsUnit.of_mul_eq_one (1 - e * b) (by linear_combination (-(b * b)) * he)

section Eps

variable {ε : R} {p : X ⟶ Spec (CommRingCat.of R)}
  {π : Y ⟶ X} {f' : Y ⟶ Spec (CommRingCat.of (R ⧸ Ideal.span {ε}))}

private lemma exists_eq_mul
    (H : IsPullback π f' p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {ε})))))
    {V : X.Opens} (hV : IsAffineOpen V) (a : Γ(X, V)) (ha : (π.app V).hom a = 0) :
    ∃ b, a = cst p V ε * b := by
  have := mem_of_app_eq_zero Ideal.Quotient.mk_surjective H hV a ha
  rwa [Ideal.mk_ker, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this

private lemma isUnit_of_app (hε : ε * ε = 0)
    (H : IsPullback π f' p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {ε})))))
    {V : X.Opens} (hV : IsAffineOpen V) (a : Γ(X, V)) (ha : IsUnit ((π.app V).hom a)) :
    IsUnit a := by
  obtain ⟨v', hv'⟩ := ha.exists_right_inv
  obtain ⟨v, rfl⟩ := app_surj Ideal.Quotient.mk_surjective H hV v'
  obtain ⟨b, hb⟩ := exists_eq_mul H hV (a * v - 1) (by rw [map_sub, map_mul, hv', map_one, sub_self])
  have := isUnit_one_add (e := cst p V ε) (by rw [← map_mul, hε, map_zero]) b
  rw [← hb, add_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this

end Eps

private def Rel {ι : Type} (p : X ⟶ Spec (CommRingCat.of R)) (ε : R) (L : LineBundle X ι)
    {I : Type} (V : I → X.Opens) (j : I → ι) (hj : ∀ a, V a ≤ L.opens (j a))
    (u : ∀ a, Γ(X, V a)) (α : ∀ a b, Γ(X, V a ⊓ V b)) : Prop :=
  ∀ a b (Z : Scheme.{0}) (f : Z ⟶ X) (z : Z) (ha : f z ∈ V a) (hb : f z ∈ V b),
    gr f z _ ha (u a) = gr f z (L.opens (j a) ⊓ L.opens (j b)) ⟨hj a ha, hj b hb⟩
      (transUnit L (j a) (j b)).val *
      gr f z _ hb (u b) * (1 + cstS (f ≫ p) z ε * gr f z (V a ⊓ V b) ⟨ha, hb⟩ (α a b))

private lemma exists_lift {ι : Type} {ε : R} (hε : ε * ε = 0) {p : X ⟶ Spec (CommRingCat.of R)}
    [X.IsSeparated] {π : Y ⟶ X} {f' : Y ⟶ Spec (CommRingCat.of (R ⧸ Ideal.span {ε}))}
    (H : IsPullback π f' p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {ε})))))
    (L : LineBundle X ι) (ht : HasFrame (L.pull π)) :
    ∃ (I : Type) (V : I → X.Opens) (j : I → ι) (hj : ∀ a, V a ≤ L.opens (j a))
      (u : ∀ a, Γ(X, V a)) (α : ∀ a b, Γ(X, V a ⊓ V b)),
      ⨆ a, V a = ⊤ ∧ (∀ a, IsAffineOpen (V a)) ∧ (∀ a, IsUnit (u a)) ∧ Rel p ε L V j hj u α := by
  obtain ⟨t, ht⟩ := (hasFrame_iff_exists_unitSec (L.pull π)).1 ht
  let I := {q : ι × X.Opens // IsAffineOpen q.2 ∧ q.2 ≤ L.opens q.1}
  let V : I → X.Opens := fun a ↦ a.1.2
  let j : I → ι := fun a ↦ a.1.1
  have hj : ∀ a, V a ≤ L.opens (j a) := fun a ↦ a.2.2
  have hV : ∀ a, IsAffineOpen (V a) := fun a ↦ a.2.1
  choose u hu using fun a ↦ app_surj Ideal.Quotient.mk_surjective H (hV a)
    (rs Y (π.preimage_mono (hj a)) (t (j a)).val)
  have uu : ∀ a, IsUnit (u a) := fun a ↦ isUnit_of_app hε H (hV a) _ (by
    rw [hu]; exact (t _).isUnit.map _)
  have key : ∀ a b, ∃ α : Γ(X, V a ⊓ V b), rs X inf_le_left (u a) =
      rs X (inf_le_inf (hj a) (hj b)) (transUnit L (j a) (j b)).val *
        rs X inf_le_right (u b) * (1 + cst p _ ε * α) := by
    intro a b
    obtain ⟨c, hc⟩ := exists_eq_mul H ((hV a).inf (hV b))
      (rs X inf_le_left (u a) -
        rs X (inf_le_inf (hj a) (hj b)) (transUnit L (j a) (j b)).val *
          rs X inf_le_right (u b)) (gr_ext fun y hy ↦ by
        have e : ∀ c (h : (𝟙 Y ≫ π) y ∈ V c), gr (𝟙 Y ≫ π) y (V c) h (u c) =
            gr (𝟙 Y) y ((L.pull π).opens (j c)) (hj c h) (t (j c)).val := fun c h ↦
          (gr_app (𝟙 Y) π y (V c) h (u c)).symm.trans ((congrArg _ (hu c)).trans (gr_res (𝟙 Y) y _ h _))
        refine (gr_app _ _ _ _ _ _).trans ?_
        rw [map_zero, map_sub, map_mul, gr_res _ _ inf_le_left, gr_res _ _ (inf_le_inf (hj a) (hj b)),
          gr_res _ _ inf_le_right, e, e, sub_eq_zero]
        exact gr_unitSec ht (𝟙 Y) y (hj a hy.1) (hj b hy.2))
    obtain ⟨v, hv⟩ := (((Units.isUnit (transUnit L (j a) (j b))).map
      (rs X (inf_le_inf (hj a) (hj b)))).mul ((uu b).map
      (rs X (inf_le_right : V a ⊓ V b ≤ _)))).exists_right_inv
    exact ⟨v * c, by linear_combination hc - (cst p _ ε * c) * hv⟩
  choose α hα using key
  refine ⟨I, V, j, hj, u, α, eq_top_iff.2 fun x _ ↦ ?_, hV, uu, fun a b Z f z ha hb ↦ ?_⟩
  · have hx : x ∈ ⨆ i, L.opens i := by rw [L.cover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hi
    exact Opens.mem_iSup.2 ⟨⟨(i, W), hW, hle⟩, hxW⟩
  · have := congrArg (gr f z (V a ⊓ V b) ⟨ha, hb⟩) (hα a b)
    rwa [map_mul, map_mul, map_add, map_one, map_mul, gr_res _ _ inf_le_left,
      gr_res _ _ (inf_le_inf (hj a) (hj b)), gr_res _ _ inf_le_right, gr_cst] at this

section RelLemmas

variable {ι : Type} {p : X ⟶ Spec (CommRingCat.of R)} {ε : R} {L : LineBundle X ι} {I : Type}
  {V : I → X.Opens} {j : I → ι} {hj : ∀ a, V a ≤ L.opens (j a)} {u : ∀ a, Γ(X, V a)}
  {α : ∀ a b, Γ(X, V a ⊓ V b)}

private lemma Rel.cocycle (H : Rel p ε L V j hj u α) (hε : ε * ε = 0)
    (hu : ∀ a, IsUnit (u a)) (a b d : I) (f : Z ⟶ X) (z : Z) (ha : f z ∈ V a) (hb : f z ∈ V b)
    (hd : f z ∈ V d) :
    cstS (f ≫ p) z ε * (gr f z (V a ⊓ V b) ⟨ha, hb⟩ (α a b) + gr f z (V b ⊓ V d) ⟨hb, hd⟩ (α b d) -
      gr f z (V a ⊓ V d) ⟨ha, hd⟩ (α a d)) = 0 := by
  have h1 := H a b _ f z ha hb
  have h2 := H b d _ f z hb hd
  have h3 := H a d _ f z ha hd
  have hc := gr_cocycle L f z (hj a ha) (hj b hb) (hj d hd)
  have he : cstS (f ≫ p) z ε * cstS (f ≫ p) z ε = 0 := by rw [← map_mul, hε, map_zero]
  have un := ((Units.isUnit (transUnit L (j a) (j d))).map
    (gr f z (L.opens (j a) ⊓ L.opens (j d)) ⟨hj a ha, hj d hd⟩)).mul ((hu d).map (gr f z _ hd))
  refine un.mul_right_eq_zero.1 ?_
  rw [h1, h2] at h3
  generalize gr f z (V a ⊓ V b) ⟨ha, hb⟩ (α a b) = x₁ at *
  generalize gr f z (V b ⊓ V d) ⟨hb, hd⟩ (α b d) = x₂ at *
  generalize gr f z (V a ⊓ V d) ⟨ha, hd⟩ (α a d) = x₃ at *
  generalize cstS (f ≫ p) z ε = e at *
  generalize gr f z _ hd (u d) = v at *
  rw [← hc] at h3 ⊢
  generalize gr f z (L.opens (j a) ⊓ L.opens (j b)) _ _ = g₁ at *
  generalize gr f z (L.opens (j b) ⊓ L.opens (j d)) _ _ = g₂ at *
  linear_combination h3 - (g₁ * g₂ * v * x₁ * x₂) * he

private lemma Rel.gen (H : Rel p ε L V j hj u α) (hε : ε * ε = 0) (hV : ⨆ a, V a = ⊤)
    (hu : ∀ a, IsUnit (u a)) (β : ∀ a, Γ(X, V a))
    (hβ : ∀ a b x (ha : (𝟙 X : X ⟶ X) x ∈ V a) (hb : (𝟙 X : X ⟶ X) x ∈ V b),
      cstS (𝟙 X ≫ p) x ε * (gr (𝟙 X) x (V a ⊓ V b) ⟨ha, hb⟩ (α a b) -
        (gr (𝟙 X) x _ ha (β a) - gr (𝟙 X) x _ hb (β b))) = 0) :
    HasFrame L := by
  refine hasFrame_of_refine L V hV j hj (fun a ↦ u a * (1 + cst p _ ε * (-β a)))
    (fun a ↦ (hu a).mul (isUnit_one_add (by rw [← map_mul, hε, map_zero]) _))
    fun a b x ha hb ↦ ?_
  have he : cstS (𝟙 X ≫ p) x ε * cstS (𝟙 X ≫ p) x ε = 0 := by rw [← map_mul, hε, map_zero]
  have h := hβ a b x ha hb
  simp only [map_mul, map_add (f := _), map_one, map_neg, gr_cst]
  rw [H a b _ _ x ha hb]
  generalize gr (𝟙 X) x (V a ⊓ V b) ⟨ha, hb⟩ (α a b) = x₁ at *
  generalize gr (𝟙 X) x _ ha (β a) = x₂ at *
  generalize gr (𝟙 X) x _ hb (β b) = x₃ at *
  generalize cstS (𝟙 X ≫ p) x ε = e at *
  generalize gr (𝟙 X) x _ hb (u b) = v at *
  generalize gr (𝟙 X) x (L.opens (j a) ⊓ L.opens (j b)) _ _ = g₁ at *
  linear_combination (g₁ * v) * h - (g₁ * v * x₁ * x₂) * he

private lemma Rel.slice (H : Rel p ε L V j hj u α) (hε : ε * ε = 0) (hV : ⨆ a, V a = ⊤)
    (hA : ∀ a, IsAffineOpen (V a)) {A A' : Scheme.{0}} (s : A ⟶ X) [IsAffineHom s]
    {π : A' ⟶ A} {f' : A' ⟶ Spec (CommRingCat.of (R ⧸ Ideal.span {ε}))}
    (P : IsPullback π f' (s ≫ p)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {ε})))))
    (hf : Function.Surjective f'.appTop.hom) (hu : ∀ a, IsUnit (u a))
    (ht : HasFrame (L.pull s)) :
    ∃ β : ∀ a, Γ(A, s ⁻¹ᵁ V a), ∀ a b x (ha : s ((𝟙 A : A ⟶ A) x) ∈ V a)
      (hb : s ((𝟙 A : A ⟶ A) x) ∈ V b),
      cstS ((𝟙 A ≫ s) ≫ p) x ε * (gr (𝟙 A ≫ s) x (V a ⊓ V b) ⟨ha, hb⟩ (α a b) -
        (gr (𝟙 A) x (s ⁻¹ᵁ V a) ha (β a) - gr (𝟙 A) x (s ⁻¹ᵁ V b) hb (β b))) = 0 := by
  obtain ⟨t, ht⟩ := (hasFrame_iff_exists_unitSec (L.pull s)).1 ht
  let r : ∀ a, Γ(A, s ⁻¹ᵁ V a) := fun a ↦ (s.app (V a)).hom (u a) *
    rs A (s.preimage_mono (hj a)) (t (j a))⁻¹.val
  have ru : ∀ a, IsUnit (r a) := fun a ↦ ((hu a).map _).mul ((t _ )⁻¹.isUnit.map _)
  have hr : ∀ a b (Z : Scheme.{0}) (f : Z ⟶ A) (z : Z) (ha : s (f z) ∈ V a) (hb : s (f z) ∈ V b),
      gr f z (s ⁻¹ᵁ V a) ha (r a) = gr f z (s ⁻¹ᵁ V b) hb (r b) *
        (1 + cstS ((f ≫ s) ≫ p) z ε * gr (f ≫ s) z (V a ⊓ V b) ⟨ha, hb⟩ (α a b)) := by
    intro a b Z f z ha hb
    have h1 := H a b _ (f ≫ s) z ha hb
    have h2 : gr f z (s ⁻¹ᵁ L.opens (j a)) (hj a ha) (t (j a)).val =
        gr (f ≫ s) z (L.opens (j a) ⊓ L.opens (j b)) ⟨hj a ha, hj b hb⟩
          (transUnit L (j a) (j b)).val *
        gr f z (s ⁻¹ᵁ L.opens (j b)) (hj b hb) (t (j b)).val :=
      gr_unitSec ht f z (hj a ha) (hj b hb)
    have i1 := congrArg (gr f z (s ⁻¹ᵁ L.opens (j a)) (hj a ha)) (t (j a)).mul_inv
    have i2 := congrArg (gr f z (s ⁻¹ᵁ L.opens (j b)) (hj b hb)) (t (j b)).mul_inv
    rw [map_mul, map_one] at i1 i2
    simp only [r, map_mul]
    rw [gr_res, gr_res, gr_app, gr_app, h1]
    rw [h2] at i1
    generalize gr f z (s ⁻¹ᵁ L.opens (j a)) (hj a ha) (t (j a))⁻¹.val = ta at *
    generalize gr f z (s ⁻¹ᵁ L.opens (j b)) (hj b hb) (t (j b))⁻¹.val = tb at *
    generalize gr f z (s ⁻¹ᵁ L.opens (j b)) (hj b hb) (t (j b)).val = sb at *
    generalize gr (f ≫ s) z (L.opens (j a) ⊓ L.opens (j b)) _ _ = g at *
    generalize (1 + cstS ((f ≫ s) ≫ p) z ε * gr (f ≫ s) z (V a ⊓ V b) ⟨ha, hb⟩ (α a b)) = w at *
    generalize gr (f ≫ s) z (V b) _ (u b) = v at *
    linear_combination (v * w * tb) * i1 - (g * v * w * ta) * i2
  have cov : ⨆ a, π ⁻¹ᵁ s ⁻¹ᵁ V a = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, ← Scheme.Hom.preimage_iSup, hV]; rfl
  obtain ⟨c', hc', -⟩ := A'.sheaf.existsUnique_gluing' (fun a ↦ π ⁻¹ᵁ s ⁻¹ᵁ V a) ⊤
    (fun _ ↦ homOfLE le_top) cov.ge (fun a ↦ (π.app _).hom (r a))
    (fun a b ↦ gr_ext fun y hy ↦ by
      change gr (𝟙 A') y _ hy (rs A' inf_le_left _) = gr (𝟙 A') y _ hy (rs A' inf_le_right _)
      rw [gr_res, gr_res, gr_app, gr_app, hr a b _ (𝟙 _ ≫ π) y hy.1 hy.2]
      have : ((𝟙 A' ≫ π) ≫ s) ≫ p = f' ≫ Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span {ε}))) := by rw [← P.w]; simp
      rw [this, cstS_comp, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ε),
        map_zero, zero_mul, add_zero, mul_one])
  obtain ⟨c₁, rfl⟩ := hf c'
  obtain ⟨c₂, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ Ideal.span {ε}))).inv).2 c₁
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c₂
  have key : ∀ a, ∃ β : Γ(A, s ⁻¹ᵁ V a), cst (s ≫ p) (s ⁻¹ᵁ V a) c =
      r a * (1 + cst (s ≫ p) (s ⁻¹ᵁ V a) ε * -β) := fun a ↦ by
    obtain ⟨b, hb⟩ := exists_eq_mul P ((hA a).preimage s) (r a - cst (s ≫ p) _ c) (by
      rw [map_sub, app_cst P.w, ← hc' a, sub_eq_zero]; rfl)
    obtain ⟨v, hv⟩ := (ru a).exists_right_inv
    refine ⟨v * b, ?_⟩
    generalize cst (s ≫ p) (s ⁻¹ᵁ V a) c = c₀ at *
    generalize cst (s ≫ p) (s ⁻¹ᵁ V a) ε = e at *
    generalize r a = ρ at *
    linear_combination (e * b) * hv - hb
  choose β hβ using key
  refine ⟨β, fun a b x ha hb ↦ ?_⟩
  have h1 := hr a b _ (𝟙 A) x ha hb
  have h2 := congrArg (gr (𝟙 A) x (s ⁻¹ᵁ V a) ha) (hβ a)
  have h3 := congrArg (gr (𝟙 A) x (s ⁻¹ᵁ V b) hb) (hβ b)
  simp only [map_mul, map_add (f := _), map_one, map_neg, gr_cst, ← Category.assoc] at h2 h3
  have he : cstS ((𝟙 A ≫ s) ≫ p) x ε * cstS ((𝟙 A ≫ s) ≫ p) x ε = 0 := by
    rw [← map_mul, hε, map_zero]
  refine ((ru b).map (gr (𝟙 A) x (s ⁻¹ᵁ V b) hb)).mul_right_eq_zero.1 ?_
  rw [h2, h1] at h3
  generalize gr (𝟙 A ≫ s) x (V a ⊓ V b) _ (α a b) = x₁ at *
  generalize gr (𝟙 A) x (s ⁻¹ᵁ V a) ha (β a) = x₂ at *
  generalize gr (𝟙 A) x (s ⁻¹ᵁ V b) hb (β b) = x₃ at *
  generalize gr (𝟙 A) x (s ⁻¹ᵁ V b) hb (r b) = v at *
  generalize cstS ((𝟙 A ≫ s) ≫ p) x ε = e at *
  linear_combination h3 + (v * x₁ * x₂) * he

end RelLemmas

section Residue

variable [IsLocalRing R] {ε : R} {p : X ⟶ Spec (CommRingCat.of R)} {i : Y ⟶ X}
  {f : Y ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField R))}

private lemma app_eq_zero_of_mul (hε : ε ≠ 0) [Flat p]
    (w : i ≫ p = f ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    {V : X.Opens} (hV : IsAffineOpen V) (a : Γ(X, V)) (ha : cst p V ε * a = 0) :
    (i.app V).hom a = 0 := by
  have h := mem_of_flat hε _ (cst_flat p hV) a ha
  refine (show _ ≤ RingHom.ker (i.app V).hom from Ideal.map_le_iff_le_comap.2 fun r hr ↦ ?_) h
  rw [Ideal.mem_comap, RingHom.mem_ker, app_cst w, (IsLocalRing.residue_eq_zero_iff r).2 hr,
    map_zero]

private lemma mul_eq_zero_of_app (hm : ∀ a ∈ IsLocalRing.maximalIdeal R, a * ε = 0)
    (P : IsPullback i f p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    {V : X.Opens} (hV : IsAffineOpen V) (a : Γ(X, V)) (ha : (i.app V).hom a = 0) :
    cst p V ε * a = 0 := by
  have h := mem_of_app_eq_zero IsLocalRing.residue_surjective P hV a ha
  rw [IsLocalRing.ker_residue] at h
  exact mul_eq_zero_of_mem _ hm h

variable {ι : Type} {L : LineBundle X ι} {I : Type} {V : I → X.Opens}
  {j : I → ι} {hj : ∀ a, V a ≤ L.opens (j a)} {u : ∀ a, Γ(X, V a)} {α : ∀ a b, Γ(X, V a ⊓ V b)}

private lemma Rel.cocycle_fibre (H : Rel p ε L V j hj u α) (hε : ε * ε = 0) (h0 : ε ≠ 0) [Flat p]
    [X.IsSeparated] (hA : ∀ a, IsAffineOpen (V a)) (hu : ∀ a, IsUnit (u a))
    (w : i ≫ p = f ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (a b d : I) (y : Y)
    (ha : (𝟙 Y ≫ i) y ∈ V a) (hb : (𝟙 Y ≫ i) y ∈ V b) (hd : (𝟙 Y ≫ i) y ∈ V d) :
    gr (𝟙 Y ≫ i) y (V a ⊓ V b) ⟨ha, hb⟩ (α a b) + gr (𝟙 Y ≫ i) y (V b ⊓ V d) ⟨hb, hd⟩ (α b d) =
      gr (𝟙 Y ≫ i) y (V a ⊓ V d) ⟨ha, hd⟩ (α a d) := by
  have h := app_eq_zero_of_mul h0 w (((hA a).inf (hA b)).inf (hA d))
    (rs X inf_le_left (α a b) +
      rs X (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (α b d) -
      rs X (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (α a d)) (gr_ext fun x hx ↦ by
      rw [map_mul, map_sub, map_add (f := _), gr_res, gr_res, gr_res, gr_cst, map_zero]
      exact H.cocycle hε hu a b d _ x hx.1.1 hx.1.2 hx.2)
  have h' := congrArg (gr (𝟙 Y) y (i ⁻¹ᵁ (V a ⊓ V b ⊓ V d)) ⟨⟨ha, hb⟩, hd⟩) h
  rw [gr_app (𝟙 Y) i y (V a ⊓ V b ⊓ V d) ⟨⟨ha, hb⟩, hd⟩, map_sub, map_add (f := _),
    gr_res (𝟙 Y ≫ i) y inf_le_left,
    gr_res (𝟙 Y ≫ i) y (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
    gr_res (𝟙 Y ≫ i) y (le_inf (inf_le_left.trans inf_le_left) inf_le_right), map_zero] at h'
  exact sub_eq_zero.1 h'

private lemma Rel.slice_fibre (H : Rel p ε L V j hj u α) (hε : ε * ε = 0) (h0 : ε ≠ 0)
    [X.IsSeparated] (hV : ⨆ a, V a = ⊤) (hA : ∀ a, IsAffineOpen (V a))
    {A A' Ak : Scheme.{0}} (s : A ⟶ X) [IsAffineHom s] [Flat (s ≫ p)]
    {π : A' ⟶ A} {f' : A' ⟶ Spec (CommRingCat.of (R ⧸ Ideal.span {ε}))}
    (P : IsPullback π f' (s ≫ p)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {ε})))))
    (hf : Function.Surjective f'.appTop.hom) (hu : ∀ a, IsUnit (u a))
    (ht : HasFrame (L.pull s)) {iA : Ak ⟶ A}
    {fk : Ak ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField R))}
    (w : iA ≫ s ≫ p = fk ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (sk : Ak ⟶ Y) (e : sk ≫ i = iA ≫ s) :
    ∃ ψ : ∀ a, Γ(Ak, sk ⁻¹ᵁ i ⁻¹ᵁ V a), ∀ a b,
      (sk.app (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b)).hom
          ((i.appLE (V a ⊓ V b) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) (fun _ h ↦ h)).hom (α a b)) =
        rs Ak (show sk ⁻¹ᵁ (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) ≤ sk ⁻¹ᵁ i ⁻¹ᵁ V a from fun _ h ↦ h.1) (ψ a) -
        rs Ak (show sk ⁻¹ᵁ (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) ≤ sk ⁻¹ᵁ i ⁻¹ᵁ V b from fun _ h ↦ h.2) (ψ b) := by
  obtain ⟨β, hβ⟩ := H.slice hε hV hA s P hf hu ht
  have le : ∀ a, sk ⁻¹ᵁ i ⁻¹ᵁ V a ≤ iA ⁻¹ᵁ s ⁻¹ᵁ V a := fun a ↦ by
    rw [← Scheme.Hom.comp_preimage, e, Scheme.Hom.comp_preimage]
  refine ⟨fun a ↦ (iA.appLE _ _ (le a)).hom (β a), fun a b ↦ gr_ext fun y hy ↦ ?_⟩
  have h := app_eq_zero_of_mul h0 w (((hA a).inf (hA b)).preimage s)
    ((s.app _).hom (α a b) -
      (rs A (show s ⁻¹ᵁ (V a ⊓ V b) ≤ s ⁻¹ᵁ V a from fun _ h ↦ h.1) (β a) -
      rs A (show s ⁻¹ᵁ (V a ⊓ V b) ≤ s ⁻¹ᵁ V b from fun _ h ↦ h.2) (β b))) (gr_ext fun x hx ↦ by
      rw [map_mul, map_sub, map_sub, gr_res, gr_res, gr_app, gr_cst, map_zero, ← Category.assoc]
      exact hβ a b x hx.1 hx.2)
  have h' := congrArg (gr (𝟙 Ak) y (iA ⁻¹ᵁ s ⁻¹ᵁ (V a ⊓ V b)) ⟨le a hy.1, le b hy.2⟩) h
  rw [gr_app (𝟙 Ak) iA y (s ⁻¹ᵁ (V a ⊓ V b)) ⟨le a hy.1, le b hy.2⟩, map_sub, map_sub,
    gr_res (𝟙 Ak ≫ iA) y (show s ⁻¹ᵁ (V a ⊓ V b) ≤ s ⁻¹ᵁ V a from fun _ h ↦ h.1),
    gr_res (𝟙 Ak ≫ iA) y (show s ⁻¹ᵁ (V a ⊓ V b) ≤ s ⁻¹ᵁ V b from fun _ h ↦ h.2),
    gr_app (𝟙 Ak ≫ iA) s y (V a ⊓ V b), map_zero] at h'
  rw [map_sub, gr_res (𝟙 Ak) y (show sk ⁻¹ᵁ (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) ≤ sk ⁻¹ᵁ i ⁻¹ᵁ V a from fun _ h ↦ h.1),
    gr_res (𝟙 Ak) y (show sk ⁻¹ᵁ (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) ≤ sk ⁻¹ᵁ i ⁻¹ᵁ V b from fun _ h ↦ h.2),
    gr_app (𝟙 Ak) sk y (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b),
    gr_appLE (𝟙 Ak ≫ sk) i y (V a ⊓ V b) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) (fun _ h ↦ h),
    gr_appLE (𝟙 Ak) iA y (s ⁻¹ᵁ V a) (sk ⁻¹ᵁ i ⁻¹ᵁ V a) (le a),
    gr_appLE (𝟙 Ak) iA y (s ⁻¹ᵁ V b) (sk ⁻¹ᵁ i ⁻¹ᵁ V b) (le b)]
  refine Eq.trans (gr_congr ?_ _ _ _ _) (sub_eq_zero.1 h')
  simp [e]

private lemma Rel.gen_fibre (H : Rel p ε L V j hj u α) (hε : ε * ε = 0)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal R, a * ε = 0) [X.IsSeparated]
    (hV : ⨆ a, V a = ⊤) (hA : ∀ a, IsAffineOpen (V a)) (hu : ∀ a, IsUnit (u a))
    (P : IsPullback i f p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (ψ : ∀ a, Γ(Y, i ⁻¹ᵁ V a))
    (hψ : ∀ a b, (i.appLE (V a ⊓ V b) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) (fun _ h ↦ h)).hom (α a b) =
      rs Y inf_le_left (ψ a) - rs Y inf_le_right (ψ b)) :
    HasFrame L := by
  choose β hβ using fun a ↦ app_surj IsLocalRing.residue_surjective P (hA a) (ψ a)
  refine H.gen hε hV hu β fun a b x ha hb ↦ ?_
  have h := mul_eq_zero_of_app hm P ((hA a).inf (hA b)) (α a b -
    (rs X inf_le_left (β a) - rs X inf_le_right (β b))) (gr_ext fun y hy ↦ by
      have h' := congrArg (gr (𝟙 Y) y (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) hy) (hψ a b)
      rw [gr_appLE (𝟙 Y) i y (V a ⊓ V b) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) (fun _ h ↦ h), map_sub,
        gr_res (𝟙 Y) y inf_le_left, gr_res (𝟙 Y) y inf_le_right, ← hβ, ← hβ,
        gr_app (𝟙 Y) i y (V a), gr_app (𝟙 Y) i y (V b)] at h'
      rw [gr_app (𝟙 Y) i y (V a ⊓ V b), map_sub, map_sub,
        gr_res (𝟙 Y ≫ i) y inf_le_left, gr_res (𝟙 Y ≫ i) y inf_le_right, map_zero]
      exact sub_eq_zero.2 h')
  have h' := congrArg (gr (𝟙 X) x (V a ⊓ V b) ⟨ha, hb⟩) h
  rwa [map_mul, map_sub, map_sub, gr_res (𝟙 X) x inf_le_left, gr_res (𝟙 X) x inf_le_right,
    gr_cst, map_zero] at h'

end Residue

end SmallExtLift

private lemma map_zero_pullback {S S' : Scheme.{0}} (φ : S' ⟶ S) (A : Over S) [AddObj A] :
    (Over.pullback φ).map (0 : A ⟶ A) = 0 := by
  apply (Variety.isGroupBaseChange_counit (O := ℤ) (A := A) φ).pointEquiv
    (T := (Over.pullback φ).obj A) |>.injective
  have h1 := ((Variety.isGroupBaseChange_counit (O := ℤ) (A := A) φ).pointEquiv
    (T := (Over.pullback φ).obj A)).map_zero
  have hnat : ((Over.map φ).map ((Over.pullback φ).map (0 : A ⟶ A)) ≫
      (Over.mapPullbackAdj φ).counit.app A : (Over.map φ).obj ((Over.pullback φ).obj A) ⟶ A) =
      (Over.mapPullbackAdj φ).counit.app A ≫ (0 : A ⟶ A) :=
    (Over.mapPullbackAdj φ).counit.naturality (0 : A ⟶ A)
  have h2 : ((Over.map φ).map ((Over.pullback φ).map (0 : A ⟶ A)) ≫
      (Over.mapPullbackAdj φ).counit.app A : (Over.map φ).obj ((Over.pullback φ).obj A) ⟶ A) = 0 :=
    hnat.trans (AddMonObj.comp_zero _)
  exact h2.trans h1.symm

set_option backward.isDefEq.respectTransparency false in
/-- **Small-extension lifting on `A ⊗ A`:** over a local ring `R` with socle element `ε ∈ 𝔪_R`
(`𝔪_R · ε = 0`), a line bundle `L` on `A ⊗ A` that is trivial on `A × {0}`, `{0} × A`, and after
reduction modulo `ε` is trivial on `A ⊗ A`. -/
theorem exists_frame_of_small_extension (hG : GlobalFns) {R : Type} [CommRing R] [IsLocalRing R]
    (ε : R) (hm : ∀ a ∈ IsLocalRing.maximalIdeal R, a * ε = 0) (hε : ε ∈ IsLocalRing.maximalIdeal R)
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A]
    {ι : Type} (L : LineBundle (A ⊗ A).left ι)
    (ht₁ : HasFrame (L.pull (lift (𝟙 A) (0 : A ⟶ A)).left))
    (ht₂ : HasFrame (L.pull (lift (0 : A ⟶ A) (𝟙 A)).left))
    {X' : Scheme.{0}} {π : X' ⟶ (A ⊗ A).left}
    {f' : X' ⟶ Spec (CommRingCat.of (R ⧸ Ideal.span {ε}))}
    (P : IsPullback π f' (A ⊗ A).hom
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {ε})))))
    (ht : HasFrame (L.pull π)) : HasFrame L := by
  have hεε : ε * ε = 0 := hm ε hε
  have : (A ⊗ A).left.IsSeparated := ⟨by
    rw [← terminal.comp_from (A ⊗ A).hom]; infer_instance⟩
  obtain ⟨I, V, j, hj, u, α, hV, haff, hu, H⟩ := SmallExtLift.exists_lift hεε P L ht
  by_cases h0 : ε = 0
  · exact H.gen hεε hV hu (fun _ ↦ 0) fun a b x ha hb ↦ by rw [h0, map_zero, zero_mul]
  let φ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {ε})))
  let F := Over.pullback φ
  let i : (F.obj A ⊗ F.obj A).left ⟶ (A ⊗ A).left :=
    (Functor.Monoidal.μIso F A A).hom.left ≫ pullback.fst (A ⊗ A).hom φ
  have Pk : IsPullback i (F.obj A ⊗ F.obj A).hom (A ⊗ A).hom φ := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback (A ⊗ A).hom φ)
      ((Over.forget _).mapIso (Functor.Monoidal.μIso F A A).symm) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · change _ ≫ 𝟙 _ = (Functor.Monoidal.μIso F A A).inv.left ≫ i
      rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id]
      simp
    · exact (Category.comp_id _).trans (Over.w (Functor.Monoidal.μIso F A A).inv).symm
  have slice : ∀ (s : A ⟶ A ⊗ A) (r : A ⊗ A ⟶ A) [IsSeparated r.left], s ≫ r = 𝟙 A →
      HasFrame (L.pull s.left) → ∀ sk : F.obj A ⟶ F.obj A ⊗ F.obj A,
      sk ≫ (Functor.Monoidal.μIso F A A).hom = F.map s →
      ∃ ψ : ∀ a, Γ((F.obj A).left, sk.left ⁻¹ᵁ i ⁻¹ᵁ V a), ∀ a b,
        (sk.left.app (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b)).hom
          ((i.appLE (V a ⊓ V b) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) (fun _ h ↦ h)).hom (α a b)) =
          rs (F.obj A).left (show sk.left ⁻¹ᵁ (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) ≤ sk.left ⁻¹ᵁ i ⁻¹ᵁ V a from
            fun _ h ↦ h.1) (ψ a) -
          rs (F.obj A).left (show sk.left ⁻¹ᵁ (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) ≤ sk.left ⁻¹ᵁ i ⁻¹ᵁ V b from
            fun _ h ↦ h.2) (ψ b) := fun s r _ hs hts sk e ↦ by
    have h1 : s.left ≫ r.left = 𝟙 _ := congrArg (fun q ↦ q.left) hs
    have : IsClosedImmersion (s.left ≫ r.left) := by rw [h1]; infer_instance
    have : IsClosedImmersion s.left := IsClosedImmersion.of_comp s.left r.left
    have : Flat (s.left ≫ (A ⊗ A).hom) := by rw [Over.w]; infer_instance
    exact H.slice_fibre (i := i) hεε h0 hV haff s.left (π := pullback.fst A.hom q)
      (f' := pullback.snd A.hom q) (by rw [Over.w]; exact IsPullback.of_hasPullback _ _)
      (hG _ ((Over.pullback q).obj A)).2 hu hts (iA := pullback.fst A.hom φ)
      (fk := pullback.snd A.hom φ) (by rw [Over.w]; exact pullback.condition) sk.left (by
        rw [← Category.assoc, ← Over.comp_left, e]
        exact pullback.lift_fst _ _ _)
  have hzero : toUnit (F.obj A) ≫ (0 : 𝟙_ _ ⟶ F.obj A) = F.map (0 : A ⟶ A) := by
    rw [AddMonObj.comp_zero, map_zero_pullback]
  obtain ⟨ψ, hψ⟩ := kuenneth_injective (F.obj A) (F.obj A)
    (0 : 𝟙_ _ ⟶ F.obj A) (0 : 𝟙_ _ ⟶ F.obj A)
    (IsAbelianScheme.bijective_appTop_over_field (F.obj A))
    (IsAbelianScheme.bijective_appTop_over_field (F.obj A))
    (fun a ↦ i ⁻¹ᵁ V a) (by rw [← Scheme.Hom.preimage_iSup, hV]; rfl)
    (fun a b ↦ (i.appLE (V a ⊓ V b) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) (fun _ h ↦ h)).hom (α a b))
    (fun a b d ↦ SmallExtLift.gr_ext fun y hy ↦ by
      rw [map_add (f := _),
        SmallExtLift.gr_res (𝟙 _) y inf_le_left,
        SmallExtLift.gr_res (𝟙 _) y (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
        SmallExtLift.gr_res (𝟙 _) y (le_inf (inf_le_left.trans inf_le_left) inf_le_right),
        SmallExtLift.gr_appLE (𝟙 _) i y (V a ⊓ V b) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V b) (fun _ h ↦ h),
        SmallExtLift.gr_appLE (𝟙 _) i y (V b ⊓ V d) (i ⁻¹ᵁ V b ⊓ i ⁻¹ᵁ V d) (fun _ h ↦ h),
        SmallExtLift.gr_appLE (𝟙 _) i y (V a ⊓ V d) (i ⁻¹ᵁ V a ⊓ i ⁻¹ᵁ V d) (fun _ h ↦ h)]
      exact H.cocycle_fibre hεε h0 haff hu Pk.w a b d y hy.1.1 hy.1.2 hy.2)
    (@slice _ (fst A A) (by change IsSeparated (pullback.fst A.hom A.hom); infer_instance)
      (by simp) ht₁ _ (by
        rw [hzero, ← F.map_id]; exact Functor.Monoidal.lift_μ F _ _))
    (@slice _ (snd A A) (by change IsSeparated (pullback.snd A.hom A.hom); infer_instance)
      (by simp) ht₂ _ (by
        rw [hzero, ← F.map_id]; exact Functor.Monoidal.lift_μ F _ _))
  exact H.gen_fibre hεε hm hV haff hu Pk ψ hψ

/-! ## Openness of the fibre-trivial locus (`hasFrame_basicOpen_of_hasFrame_fibre`) -/

section Openness

private lemma hasFrame_comp {X Y Z : Scheme.{0}} {ι : Type} {L : LineBundle X ι} {f : Y ⟶ X}
    (h : Z ⟶ Y) {k : Z ⟶ X} (hk : h ≫ f = k) (ht : HasFrame (L.pull f)) :
    HasFrame (L.pull k) := by
  subst hk
  obtain ⟨u, hu⟩ := ht
  exact ⟨fun i ↦ (u i).pull h, ⟨fun i ↦ (hu.1.1 i).pull h, fun i j A x hi hj ↦
    hu.1.2 i j A (x ≫ h) hi hj⟩, fun i A x hi ↦ hu.2 i A (x ≫ h) hi⟩

private lemma hasFrame_pull_pull {X Y Z : Scheme.{0}} {ι : Type} {L : LineBundle X ι}
    (f : Y ⟶ X) (h : Z ⟶ Y) (ht : HasFrame (L.pull (h ≫ f))) :
    HasFrame ((L.pull f).pull h) := by
  obtain ⟨u, hu⟩ := ht
  refine ⟨u, ⟨fun i ↦ ?_, fun i j A x hi hj ↦ ?_⟩, fun i A x hi ↦ ?_⟩
  · simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hu.1.1 i
  · exact hu.1.2 i j A x (by simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hi)
      (by simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hj)
  · exact hu.2 i A x (by simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hi)

private lemma eq_bot_of_small {S : Type} [CommRing S] [IsLocalRing S] (J : Ideal S) (hJ : J.FG)
    (H : ∀ (I' : Ideal S) (e : S), e ∈ J → IsLocalRing.maximalIdeal S * J ≤ I' → I' ≤ J →
      J ≤ I' ⊔ Ideal.span {e} → J ≤ I') : J = ⊥ := by
  classical
  have key : ∀ s : Finset S, (s : Set S) ⊆ J →
      J ≤ IsLocalRing.maximalIdeal S * J ⊔ Ideal.span (s : Set S) →
      J ≤ IsLocalRing.maximalIdeal S * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ h; simpa using h
    | insert a s _ ih =>
      intro hs h
      rw [Finset.coe_insert] at hs h
      have hs' : (s : Set S) ⊆ J := (Set.subset_insert _ _).trans hs
      refine ih hs' (H _ a (hs (Set.mem_insert _ _)) le_sup_left
        (sup_le Ideal.mul_le_right (Ideal.span_le.2 hs')) ?_)
      rwa [Ideal.span_insert, sup_comm (Ideal.span {a}), ← sup_assoc] at h
  obtain ⟨s, hs⟩ := id hJ
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal S) J hJ ?_
    (le_sInf fun I hI ↦ (IsLocalRing.eq_maximalIdeal ⟨hI⟩).ge)
  exact key s (hs ▸ Ideal.subset_span) (hs.ge.trans le_sup_right)

private lemma exists_ann {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] (I : Ideal R) (hI : I.FG)
    (hIp : I ≤ p)
    (H : ∀ (T : Type) [CommRing T] [IsLocalRing T] (g : R →+* T) (e : T),
      (∀ r ∉ p, IsUnit (g r)) →
      (∀ a ∈ IsLocalRing.maximalIdeal T, a * e = 0) → e ∈ IsLocalRing.maximalIdeal T →
      I ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {e})).comp g) → I ≤ RingHom.ker g) :
    ∃ c ∉ p, ∀ x ∈ I, c * x = 0 := by
  let S := Localization.AtPrime p
  have hJm : I.map (algebraMap R S) ≤ IsLocalRing.maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hIp
  have hbot : I.map (algebraMap R S) = ⊥ := by
    refine eq_bot_of_small _ (hI.map _) fun I' e he h₁ h₂ h₃ ↦ ?_
    have hne : I' ≠ ⊤ := fun h ↦
      (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique (h ▸ h₂.trans hJm))
    have : Nontrivial (S ⧸ I') := Ideal.Quotient.nontrivial_iff.2 hne
    have : IsLocalRing (S ⧸ I') :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I') Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk I') :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have := H (S ⧸ I') ((Ideal.Quotient.mk I').comp (algebraMap R S)) (Ideal.Quotient.mk I' e)
      (fun r hr ↦ (IsLocalization.map_units S (⟨r, hr⟩ : p.primeCompl)).map (Ideal.Quotient.mk I'))
      ?_ ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact (Ideal.Quotient.eq_zero_iff_mem (I := I')).1 (this hx)
    · intro a ha
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact h₁ (Ideal.mul_mem_mul (fun hb ↦ ha (hb.map _)) he)
    · exact fun hu ↦ hJm he (IsUnit.of_map _ _ hu)
    · intro x hx
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (h₃ (Ideal.mem_map_of_mem _ hx))
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, ← hyz, map_add (f := _),
        Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add, Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hx : ∀ x ∈ I, ∃ c ∉ p, c * x = 0 := fun x hx ↦ by
    have h0 : algebraMap R S x = 0 := by
      have := Ideal.mem_map_of_mem (algebraMap R S) hx
      rwa [hbot, Ideal.mem_bot] at this
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl S x).1 h0
    exact ⟨c, c.2, hc⟩
  obtain ⟨s, rfl⟩ := hI
  choose! c hc using hx
  refine ⟨∏ y ∈ s, c y, ?_, ?_⟩
  · exact Submonoid.prod_mem p.primeCompl fun y hy ↦ (hc y (Ideal.subset_span hy)).1
  · intro x hx
    have : Ideal.span (s : Set R) ≤ LinearMap.ker (LinearMap.mulLeft R (∏ y ∈ s, c y)) := by
      refine Ideal.span_le.2 fun y hy ↦ ?_
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem c (show y ∈ s from hy)
      change (∏ y ∈ s, c y) * y = 0
      rw [hd, mul_comm (c y), mul_assoc, (hc y (Ideal.subset_span hy)).2, mul_zero]
    exact this hx

private def sqMap {S S' : Scheme.{0}} (φ : S' ⟶ S) (A : Over S) :
    ((Over.pullback φ).obj A ⊗ (Over.pullback φ).obj A).left ⟶ (A ⊗ A).left :=
  (Functor.LaxMonoidal.μ (Over.pullback φ) A A).left ≫ pullback.fst (A ⊗ A).hom φ

private lemma isPullback_sqMap {S S' : Scheme.{0}} (φ : S' ⟶ S) (A : Over S) :
    IsPullback (sqMap φ A) ((Over.pullback φ).obj A ⊗ (Over.pullback φ).obj A).hom
      (A ⊗ A).hom φ := by
  have h := IsPullback.of_hasPullback (A ⊗ A).hom φ
  have hw := Over.w (Functor.LaxMonoidal.μ (Over.pullback φ) A A)
  have : IsIso (Functor.LaxMonoidal.μ (Over.pullback φ) A A).left :=
    (Over.forget S').map_isIso (Functor.LaxMonoidal.μ (Over.pullback φ) A A)
  rw [← hw]
  exact h.of_iso (asIso (Functor.LaxMonoidal.μ (Over.pullback φ) A A).left).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [sqMap]) (by simp) (by simp) (by simp)

private lemma lift_sqMap {S S' : Scheme.{0}} (φ : S' ⟶ S) (A : Over S) (a b : A ⟶ A) :
    (lift ((Over.pullback φ).map a) ((Over.pullback φ).map b)).left ≫ sqMap φ A =
      pullback.fst A.hom φ ≫ (lift a b).left := by
  rw [sqMap, ← Category.assoc, ← Over.comp_left, Functor.Monoidal.lift_μ]
  exact pullback.lift_fst _ _ _

private lemma hasFrame_lift (hG : GlobalFns) {S : Scheme.{0}} (A : Over S) [IsAbelianScheme A]
    {ι : Type} (L : LineBundle (A ⊗ A).left ι)
    (h₁ : HasFrame (L.pull (lift (𝟙 A) (0 : A ⟶ A)).left))
    (h₂ : HasFrame (L.pull (lift (0 : A ⟶ A) (𝟙 A)).left))
    (T : Type) [CommRing T] [IsLocalRing T] (φ : Spec (CommRingCat.of T) ⟶ S) (e : T)
    (he : ∀ a ∈ IsLocalRing.maximalIdeal T, a * e = 0) (he' : e ∈ IsLocalRing.maximalIdeal T)
    (H : ∀ (X' : Scheme.{0}) (π : X' ⟶ (A ⊗ A).left)
      (f' : X' ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {e}))),
      IsPullback π f' (A ⊗ A).hom
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {e}))) ≫ φ) →
      HasFrame (L.pull π)) :
    HasFrame (L.pull (sqMap φ A)) := by
  have hp := IsPullback.of_hasPullback ((Over.pullback φ).obj A ⊗ (Over.pullback φ).obj A).hom
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {e}))))
  refine exists_frame_of_small_extension hG e he he' ((Over.pullback φ).obj A)
    (L.pull (sqMap φ A)) ?_ ?_ hp ?_
  · refine hasFrame_pull_pull _ _ (hasFrame_comp (pullback.fst A.hom φ) ?_ h₁)
    rw [← lift_sqMap, map_zero_pullback, CategoryTheory.Functor.map_id]
  · refine hasFrame_pull_pull _ _ (hasFrame_comp (pullback.fst A.hom φ) ?_ h₂)
    rw [← lift_sqMap, map_zero_pullback, CategoryTheory.Functor.map_id]
  · exact hasFrame_pull_pull _ _ (H _ _ _ (hp.paste_horiz (isPullback_sqMap φ A)))

/-- The seesaw ideal and the infinitesimal lifting property of the group give openness of
the fibre-trivial locus. -/
theorem hasFrame_basicOpen_of_seesaw (hG : GlobalFns) {R : Type} [CommRing R]
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A]
    {ι : Type} (L : LineBundle (A ⊗ A).left ι) (hT : HasSeesawIdeal (A ⊗ A).hom L)
    (h₁ : HasFrame (L.pull (lift (𝟙 A) (0 : A ⟶ A)).left))
    (h₂ : HasFrame (L.pull (lift (0 : A ⟶ A) (𝟙 A)).left))
    {K : Type} [Field K] (g₀ : R →+* K) {X₀ : Scheme.{0}} {π₀ : X₀ ⟶ (A ⊗ A).left}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of K)}
    (h₀ : IsPullback π₀ f₀ (A ⊗ A).hom (Spec.map (CommRingCat.ofHom g₀)))
    (ht₀ : HasFrame (L.pull π₀)) :
    ∃ r : R, g₀ r ≠ 0 ∧ HasFrame (L.pull ((A ⊗ A).hom ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι) := by
  have hb₀ : Function.Bijective f₀.appTop.hom := by
    have h₁' : Function.Bijective
        (pullback.snd (A ⊗ A).hom (Spec.map (CommRingCat.ofHom g₀))).appTop.hom :=
      IsAbelianScheme.bijective_appTop_over_field
        ((Over.pullback (Spec.map (CommRingCat.ofHom g₀))).obj (A ⊗ A))
    have h₂' : Function.Bijective h₀.isoPullback.hom.appTop.hom :=
      ConcreteCategory.bijective_of_isIso (h₀.isoPullback.hom.app ⊤)
    rw [← h₀.isoPullback_hom_snd, Scheme.Hom.comp_appTop]
    exact h₂'.comp h₁'
  obtain ⟨r, I, hr, hI, H⟩ := hT g₀ h₀ hb₀ ht₀
  have : (RingHom.ker g₀).IsPrime := RingHom.ker_isPrime g₀
  obtain ⟨c, hc, hcI⟩ := exists_ann (RingHom.ker g₀) I hI
    ((H K g₀ X₀ π₀ f₀ h₀ (Ne.isUnit hr)).1 ht₀) (fun T _ _ g e hu he he' hle ↦ by
      refine (H T g _ _ _ (isPullback_sqMap (Spec.map (CommRingCat.ofHom g)) A) (hu r hr)).1 ?_
      refine hasFrame_lift hG A L h₁ h₂ T _ e he he' fun X' π f' hp ↦ ?_
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hp
      exact (H _ _ X' π f' hp ((hu r hr).map (Ideal.Quotient.mk (Ideal.span {e})))).2 hle)
  refine ⟨r * c, by rw [map_mul]; exact mul_ne_zero hr hc, ?_⟩
  let S := Localization.Away (r * c)
  have hu : IsUnit (algebraMap R S (r * c)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hu
  have hp := IsPullback.of_hasPullback (A ⊗ A).hom (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  have ht := (H S (algebraMap R S) _ _ _ hp hu.1).2 fun x hx ↦ by
    rw [RingHom.mem_ker, ← hu.2.mul_right_eq_zero, ← map_mul, hcI x hx, map_zero]
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    IsOpenImmersion.of_isLocalization (r * c)
  have hsub : Set.range (((A ⊗ A).hom ⁻¹ᵁ (PrimeSpectrum.basicOpen (r * c))).ι ≫ (A ⊗ A).hom) ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    rintro _ ⟨y, rfl⟩
    have := PrimeSpectrum.localization_away_comap_range S (r * c)
    change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap R S))
    rw [this]
    exact y.2
  exact hasFrame_comp (hp.lift _ _ (IsOpenImmersion.lift_fac _ _ hsub).symm)
    (hp.lift_fst _ _ _) ht

/-- **Openness of the fibre-trivial locus:** if `L` on `A ⊗ A` over `Spec R` admits `Perf`, is
trivial on `A × {0}` and `{0} × A`, and is trivial on the fibre over a field point `g₀ : R →+* K`,
then `L` is trivial over a basic open `D(r)` containing `g₀`. -/
theorem hasFrame_basicOpen_of_hasFrame_fibre (hG : GlobalFns) {R : Type} [CommRing R]
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A]
    {ι : Type} (L : LineBundle (A ⊗ A).left ι) (hP : Nonempty (Perf (A ⊗ A).hom L))
    (h₁ : HasFrame (L.pull (lift (𝟙 A) (0 : A ⟶ A)).left))
    (h₂ : HasFrame (L.pull (lift (0 : A ⟶ A) (𝟙 A)).left))
    {K : Type} [Field K] (g₀ : R →+* K) {X₀ : Scheme.{0}} {π₀ : X₀ ⟶ (A ⊗ A).left}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of K)}
    (h₀ : IsPullback π₀ f₀ (A ⊗ A).hom (Spec.map (CommRingCat.ofHom g₀)))
    (ht₀ : HasFrame (L.pull π₀)) :
    ∃ r : R, g₀ r ≠ 0 ∧ HasFrame (L.pull ((A ⊗ A).hom ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι) :=
  hasFrame_basicOpen_of_seesaw hG A L (fun {_} _ g {_ _ _} h hb ht ↦ seesaw _ L hP g h hb ht)
    h₁ h₂ g₀ h₀ ht₀

end Openness

end New.CubePerf
