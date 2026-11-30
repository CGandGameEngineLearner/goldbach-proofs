import Lib.Shimura.AbelianScheme.CubeDvrExtension
import Lib.Shimura.AbelianScheme.CubeGlobalFns
import Lib.Shimura.AbelianScheme.CubeLaw

/-!
# Rigidified Picard uniqueness over Dedekind domains and field extensions

Ports field-extension triviality descent (`hasFrame_of_field_extension`) and Dedekind-base
rigidified Picard uniqueness (`hasFrame_of_generic_fibre`) natively onto `New.LineBundle`,
`New.Pic`, and `New.IsAbelianScheme`.

## Main results

* `New.CubePerf.hasFrame_of_field_extension`: for a proper, geometrically integral morphism
  `f : X ⟶ Spec k` over a field `k` and any field extension `β : k →+* k'`, a line bundle on `X`
  trivial on `X_{k'}` is trivial on `X`.
* `New.CubePerf.hasFrame_of_generic_fibre`: for a Dedekind domain `R`, an injective ring map
  `j : R →+* k` into a field `k` (e.g. `𝓞 K ↪ ℂ` or `𝓞 K ↪ K`), a smooth, proper, geometrically
  integral morphism `f : X ⟶ Spec R` with section `e : Spec R ⟶ X`, and a line bundle `L` on `X`,
  if `L.pull e` and `L.pull π` (on `X_k`) both admit frames, then `L` admits a frame.
* `New.Pic.eq_zero_of_pull_generic_eq_zero_of_pull_section_eq_zero`: the `New.Pic` corollary for
  any smooth, proper, geometrically integral morphism `f : X ⟶ Spec R` over a Dedekind domain `R`.
* `New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero`: specialized directly to any abelian scheme `A`
  over `Spec R` (including `A ⊗ A` and `A ⊗ (A ⊗ A)` via `isAbelianScheme_tensor`) and its zero
  section `0 : 𝟙_ (Over (Spec R)) ⟶ A`.

## Next consumer

Directly discharges the arithmetic uniqueness obligation of Route A (`erh-6`'s universal cube on
`A ⊗ (A ⊗ A)` over `Spec (𝓞 K)` → `D.line.picClass.CubeLaw` and `ParallelogramLaw` for `carbon-17`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry TopologicalSpace Opposite TensorProduct

namespace New.CubePerf

namespace DedekindUniq

set_option backward.isDefEq.respectTransparency false

/-! ## Stalk germ calculus for sections and unit cocycles -/

section Germs

variable {X Y Z : Scheme.{0}}

private def gr (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) : Γ(X, U) →+* Y.presheaf.stalk y :=
  (Y.presheaf.germ (f ⁻¹ᵁ U) y h).hom.comp (f.app U).hom

private lemma gr_res (f : Y ⟶ X) (y : Y) {U V : X.Opens} (hle : V ≤ U) (h : f y ∈ V) (a : Γ(X, U)) :
    gr f y V h (rs X hle a) = gr f y U (hle h) a := by
  have e := congrArg (fun q ↦ q.hom a) (f.naturality (homOfLE hle).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact (congrArg (Y.presheaf.germ (f ⁻¹ᵁ V) y h).hom e).trans
    (TopCat.Presheaf.germ_res_apply Y.presheaf _ y h _)

private lemma gr_app (f : Z ⟶ Y) (g : Y ⟶ X) (z : Z) (U : X.Opens) (h : f z ∈ g ⁻¹ᵁ U)
    (a : Γ(X, U)) : gr f z (g ⁻¹ᵁ U) h ((g.app U).hom a) = gr (f ≫ g) z U h a := rfl

private lemma gr_appLE (f : Z ⟶ Y) (g : Y ⟶ X) (z : Z) (U : X.Opens) (V : Y.Opens)
    (e : V ≤ g ⁻¹ᵁ U) (h : f z ∈ V) (a : Γ(X, U)) :
    gr f z V h ((g.appLE U V e).hom a) = gr (f ≫ g) z U (e h) a :=
  gr_res f z e h _

private lemma gr_congr {f g : Y ⟶ X} (e : f = g) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)) :
    gr f y U h a = gr g y U (e ▸ h) a := by subst e; rfl

private lemma gr_id_comp (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : (𝟙 Y ≫ f) y ∈ U) (a : Γ(X, U)) :
    gr (𝟙 Y ≫ f) y U h a = gr f y U h a := rfl

private lemma gr_ext {V : X.Opens} {a b : Γ(X, V)}
    (h : ∀ x (hx : (𝟙 X : X ⟶ X) x ∈ V), gr (𝟙 X) x V hx a = gr (𝟙 X) x V hx b) : a = b :=
  TopCat.Presheaf.section_ext X.sheaf V _ _ h

private lemma gr_stalkMap (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) (a : Γ(X, U)) :
    gr f y U h a = (f.stalkMap y).hom (gr (𝟙 X) (f y) U h a) := by
  change (Y.presheaf.germ (f ⁻¹ᵁ U) y h).hom ((f.app U).hom a) =
    (f.stalkMap y).hom ((X.presheaf.germ U (f y) h).hom a)
  exact (congrArg (fun q ↦ q.hom a) (Scheme.Hom.germ_stalkMap f U y h)).symm

private lemma isUnit_of_gr {V : X.Opens} {a : Γ(X, V)}
    (h : ∀ x (hx : (𝟙 X : X ⟶ X) x ∈ V), IsUnit (gr (𝟙 X) x V hx a)) : IsUnit a :=
  X.toRingedSpace.isUnit_of_isUnit_germ _ _ h

private def cstS {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R)) (x : X) :
    R →+* X.presheaf.stalk x :=
  (gr p x ⊤ trivial).comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

private lemma cstS_id_comp {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R)) (x : X)
    (r : R) : cstS (𝟙 X ≫ p) x r = cstS p x r := rfl

private lemma gr_cst {R : Type} [CommRing R] (f : Z ⟶ X) (p : X ⟶ Spec (CommRingCat.of R)) (z : Z)
    (V : X.Opens) (h : f z ∈ V) (r : R) : gr f z V h (cst p V r) = cstS (f ≫ p) z r := by
  change gr f z V h (rs X le_top ((p.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))) = _
  rw [gr_res f z le_top h]
  rfl

private lemma cstS_comp {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (p : X ⟶ Spec (CommRingCat.of R')) (x : X) (r : R) :
    cstS (p ≫ Spec.map (CommRingCat.ofHom φ)) x r = cstS p x (φ r) := by
  have e := congrArg (fun q ↦ q.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e
  exact congrArg (gr p x ⊤ trivial) e.symm

private lemma gr_cocycle {ι : Type} (L : LineBundle X ι) (f : Y ⟶ X) (y : Y) {i j k : ι}
    (hi : f y ∈ L.opens i) (hj : f y ∈ L.opens j) (hk : f y ∈ L.opens k) :
    gr f y (L.opens i ⊓ L.opens j) ⟨hi, hj⟩ (transUnit L i j).val *
      gr f y (L.opens j ⊓ L.opens k) ⟨hj, hk⟩ (transUnit L j k).val =
      gr f y (L.opens i ⊓ L.opens k) ⟨hi, hk⟩ (transUnit L i k).val := by
  have hm : f y ∈ (L.opens i ⊓ L.opens j) ⊓ L.opens k := ⟨⟨hi, hj⟩, hk⟩
  have hcoc : rs X (inf_le_left : (L.opens i ⊓ L.opens j) ⊓ L.opens k ≤ L.opens i ⊓ L.opens j)
        (transUnit L i j).val *
      rs X (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (transUnit L j k).val =
      rs X (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (transUnit L i k).val := by
    refine eq_of_ofSection_eq fun A t ht ↦ ?_
    have hti : LandsIn t (L.opens i) := (landsIn_inf.1 (landsIn_inf.1 ht).1).1
    have htj : LandsIn t (L.opens j) := (landsIn_inf.1 (landsIn_inf.1 ht).1).2
    have htk : LandsIn t (L.opens k) := (landsIn_inf.1 ht).2
    simp only [map_mul, Pi.mul_apply,
      PointFn.ofSection_map _ (homOfLE _).op ht,
      ofSection_transUnit L i j (landsIn_inf.2 ⟨hti, htj⟩),
      ofSection_transUnit L j k (landsIn_inf.2 ⟨htj, htk⟩),
      ofSection_transUnit L i k (landsIn_inf.2 ⟨hti, htk⟩)]
    exact L.transition_trans i j k A t hti htj htk
  have := congrArg (gr f y _ hm) hcoc
  rw [map_mul, gr_res, gr_res, gr_res] at this
  exact this

private lemma transUnit_self_val {ι : Type} (L : LineBundle X ι) (i : ι) :
    (transUnit L i i).val = (1 : Γ(X, L.opens i ⊓ L.opens i)) := by
  refine eq_of_ofSection_eq fun A t ht ↦ ?_
  have hti : LandsIn t (L.opens i) := (landsIn_inf.1 ht).1
  rw [ofSection_transUnit L i i ht, L.transition_self i A t hti, PointFn.ofSection_eq ht, map_one]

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

private lemma gr_sec_trans {ι : Type} {L : LineBundle X ι} (σ : Sec L) (f : Y ⟶ X) (y : Y)
    {i j : ι} (hi : f y ∈ L.opens i) (hj : f y ∈ L.opens j) :
    gr f y (L.opens i) hi (σ.f i) =
      gr f y (L.opens i ⊓ L.opens j) ⟨hi, hj⟩ (transUnit L i j).val *
        gr f y (L.opens j) hj (σ.f j) := by
  have := congrArg (gr f y (L.opens i ⊓ L.opens j) ⟨hi, hj⟩) (σ.compat i j)
  rw [map_mul, gr_res, gr_res] at this
  exact this

private lemma gr_pull_sec_trans {ι : Type} {L : LineBundle X ι} {F : Y ⟶ X}
    (σ : Sec (L.pull F)) (r : Z ⟶ Y) (z : Z) {i j : ι}
    (hi : F (r z) ∈ L.opens i) (hj : F (r z) ∈ L.opens j) :
    gr r z ((L.pull F).opens i) hi (σ.f i) =
      gr (r ≫ F) z (L.opens i ⊓ L.opens j) ⟨hi, hj⟩ (transUnit L i j).val *
        gr r z ((L.pull F).opens j) hj (σ.f j) := by
  have := gr_sec_trans σ r z hi hj
  rw [transUnit_pull_val, gr_appLE] at this
  exact this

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

private lemma exists_chart {ι : Type} (L : LineBundle X ι) (x : X) : ∃ i, x ∈ L.opens i :=
  Opens.mem_iSup.1 (show x ∈ ⨆ i, L.opens i by rw [L.cover]; trivial)

private lemma exists_sec_of_refinement {ι : Type} (L : LineBundle X ι) {α : Type}
    (W : α → X.Opens) (j : α → ι) (hW : ∀ a, W a ≤ L.opens (j a))
    (hc : ∀ x : X, ∃ a, x ∈ W a) (v : ∀ a, Γ(X, W a))
    (hv : ∀ y a b (ha : (𝟙 X : X ⟶ X) y ∈ W a) (hb : (𝟙 X : X ⟶ X) y ∈ W b),
      gr (𝟙 X) y (W a) ha (v a) =
        gr (𝟙 X) y (L.opens (j a) ⊓ L.opens (j b)) ⟨hW a ha, hW b hb⟩
          (transUnit L (j a) (j b)).val * gr (𝟙 X) y (W b) hb (v b)) :
    ∃ s : Sec L, ∀ y i a (hi : (𝟙 X : X ⟶ X) y ∈ L.opens i) (ha : (𝟙 X : X ⟶ X) y ∈ W a),
      gr (𝟙 X) y (L.opens i) hi (s.f i) =
        gr (𝟙 X) y (L.opens i ⊓ L.opens (j a)) ⟨hi, hW a ha⟩ (transUnit L i (j a)).val *
          gr (𝟙 X) y (W a) ha (v a) := by
  have glue : ∀ i : ι, ∃ s : Γ(X, L.opens i),
      ∀ y a (hi : (𝟙 X : X ⟶ X) y ∈ L.opens i) (ha : (𝟙 X : X ⟶ X) y ∈ W a),
        gr (𝟙 X) y (L.opens i) hi s =
          gr (𝟙 X) y (L.opens i ⊓ L.opens (j a)) ⟨hi, hW a ha⟩ (transUnit L i (j a)).val *
            gr (𝟙 X) y (W a) ha (v a) := fun i ↦ by
    obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' (fun a ↦ L.opens i ⊓ W a) (L.opens i)
      (fun _ ↦ homOfLE inf_le_left)
      (fun x hx ↦ Opens.mem_iSup.2 <| (hc x).imp fun a ha ↦ ⟨hx, ha⟩)
      (fun a ↦ rs X (inf_le_inf_left _ (hW a)) (transUnit L i (j a)).val * rs X inf_le_right (v a))
      fun a b ↦ gr_ext fun y hy ↦ by
        change gr (𝟙 X) y _ hy (rs X inf_le_left _) = gr (𝟙 X) y _ hy (rs X inf_le_right _)
        rw [gr_res, gr_res, map_mul, map_mul, gr_res, gr_res, gr_res, gr_res,
          hv y a b hy.1.2 hy.2.2, ← mul_assoc, gr_cocycle L (𝟙 X) y hy.1.1 (hW a hy.1.2) (hW b hy.2.2)]
    refine ⟨s, fun y a hi ha ↦ ?_⟩
    have h1 := congrArg (gr (𝟙 X) y (L.opens i ⊓ W a) ⟨hi, ha⟩) (hs a)
    change gr (𝟙 X) y (L.opens i ⊓ W a) ⟨hi, ha⟩ (rs X inf_le_left s) = _ at h1
    rw [gr_res, map_mul, gr_res, gr_res] at h1
    exact h1
  choose s hs using glue
  refine ⟨⟨s, fun i k ↦ gr_ext fun y hy ↦ ?_⟩, fun y i a hi ha ↦ hs i y a hi ha⟩
  obtain ⟨a, ha⟩ := hc y
  rw [map_mul, gr_res, gr_res, hs i y a hy.1 ha, hs k y a hy.2 ha, ← mul_assoc,
    gr_cocycle L (𝟙 X) y hy.1 hy.2 (hW a ha)]

end Germs

/-! ## Flat base change of global sections (`exists_comb_of_flat`) -/

section FlatSec

private lemma exists_equiv_of_isPushout {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    {A A' : CommRingCat.{0}} [Algebra R A] (p : A ⟶ A') (s' : R' →+* A')
    (H : IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R R')) p
      (CommRingCat.ofHom s')) :
    ∃ e : R' ⊗[R] A ≃+ A', ∀ c v, e (c ⊗ₜ v) = s' c * p.hom v := by
  let _ : Algebra A A' := p.hom.toAlgebra
  let _ : Algebra R' A' := s'.toAlgebra
  let _ : Algebra R A' := (s'.comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' A' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A A' := .of_algebraMap_eq fun r ↦ (congrArg (fun q ↦ q.hom r) H.w).symm
  have h : Algebra.IsPushout R R' A A' := (CommRingCat.isPushout_iff_isPushout.mp H).symm
  exact ⟨h.out.equiv.toAddEquiv, fun c v ↦ (h.out.equiv_tmul c v).trans (Algebra.smul_def _ _)⟩

private lemma exists_comb_ker {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    [Module.Flat R R'] {I J : Type} [Fintype I] [Fintype J] {A : I → Type} {B : J → Type}
    {A' : I → Type} {B' : J → Type} [∀ a, AddCommGroup (A a)] [∀ a, Module R (A a)]
    [∀ b, AddCommGroup (B b)] [∀ b, Module R (B b)] [∀ a, AddCommGroup (A' a)]
    [∀ b, AddCommGroup (B' b)] (e : ∀ a, R' ⊗[R] A a ≃+ A' a) (e' : ∀ b, R' ⊗[R] B b ≃+ B' b)
    (d : (∀ a, A a) →ₗ[R] (∀ b, B b)) (x : ∀ a, A' a)
    (hx : ∀ (n : ℕ) (c : Fin n → R') (v : Fin n → ∀ a, A a), (∀ a, x a = ∑ i, e a (c i ⊗ₜ v i a)) →
      ∀ b, ∑ i, e' b (c i ⊗ₜ d (v i) b) = 0) :
    ∃ (n : ℕ) (c : Fin n → R') (v : Fin n → ∀ a, A a),
      (∀ a, x a = ∑ i, e a (c i ⊗ₜ v i a)) ∧ ∀ i, d (v i) = 0 := by
  classical
  obtain ⟨t, ht⟩ := (TensorProduct.piRight R R R' A).surjective fun a ↦ (e a).symm (x a)
  have key : ∀ (n : ℕ) (c : Fin n → R') (v : Fin n → ∀ a, A a), t = ∑ i, c i ⊗ₜ v i →
      ∀ a, x a = ∑ i, e a (c i ⊗ₜ v i a) := fun n c v h a ↦ by
    have := congrFun ht a
    set_option synthInstance.maxHeartbeats 100000 in
      rw [h, map_sum, Finset.sum_apply, AddEquiv.eq_symm_apply, map_sum] at this
    rw [← this]
    rfl
  have h0 : d.lTensor R' t = 0 := by
    obtain ⟨n, c, v, h⟩ := TensorProduct.exists_sum_tmul_eq t
    apply (TensorProduct.piRight R R R' B).injective
    funext b
    apply (e' b).injective
    set_option synthInstance.maxHeartbeats 100000 in
      rw [map_zero, Pi.zero_apply, map_zero, ← hx n c v (key n c v h) b, h, map_sum, map_sum,
        Finset.sum_apply, map_sum]
    rfl
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact R' (LinearMap.exact_subtype_ker_map d) t).1 h0
  obtain ⟨n, c, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq w
  refine ⟨n, c, fun i ↦ (v i).1, key n c _ ?_, fun i ↦ (v i).2⟩
  set_option synthInstance.maxHeartbeats 100000 in
    rw [← hw, map_sum]
  rfl

private lemma isPushout_app {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}}
    {g : R →+* R'} (hg : g.Flat) {f : X ⟶ Spec (CommRingCat.of R)} {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of R')} (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
    {U : X.Opens} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) :
    IsPushout (CommRingCat.ofHom (cst f U)) (CommRingCat.ofHom g) (π.app U)
      (CommRingCat.ofHom (cst f' (π ⁻¹ᵁ U))) := by
  have : Flat (Spec.map (CommRingCat.ofHom g)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact hg
  have po := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) (UY := π ⁻¹ᵁ U) le_top
    le_top (by simp)).mp (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H _ _ _
      (isAffineOpen_top _) (isAffineOpen_top _) hU hU')
  refine po.of_iso (Scheme.ΓSpecIso (.of R)) (Iso.refl _) (Scheme.ΓSpecIso (.of R')) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · ext x; simp [cst, Scheme.Hom.appLE]
  · rw [← Scheme.ΓSpecIso_naturality, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  · simp [Scheme.Hom.app_eq_appLE]
  · ext x; simp [cst, Scheme.Hom.appLE]

private lemma exists_comb_of_flat {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R')
    (hg : g.Flat) {X X' : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (CommRingCat.of R)) (π : X' ⟶ X) (f' : X' ⟶ Spec (CommRingCat.of R'))
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) {ι : Type} (L : LineBundle X ι)
    (σ : Sec (L.pull π)) :
    ∃ (n : ℕ) (c : Fin n → R') (u : Fin n → Sec L),
      ∀ (z : X') (k : ι) (hk : π z ∈ L.opens k),
        gr (𝟙 X') z ((L.pull π).opens k) hk (σ.f k) =
          ∑ i, cstS f' z (c i) * gr π z (L.opens k) hk ((u i).f k) := by
  classical
  have hloc : ∀ x : X, ∃ (i : ι) (W : X.Opens), IsAffineOpen W ∧ x ∈ W ∧ W ≤ L.opens i := fun x ↦ by
    obtain ⟨i, hi⟩ := exists_chart L x
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hi
    exact ⟨i, W, hW, hxW, hle⟩
  choose j0 W0 hA0 hx0 hW0 using hloc
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (W0 x : Set X))
    (fun x ↦ (W0 x).isOpen) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx0 x⟩
  let α := {x // x ∈ S}
  let W : α → X.Opens := fun a ↦ W0 a.1
  let j : α → ι := fun a ↦ j0 a.1
  have hA : ∀ a, IsAffineOpen (W a) := fun a ↦ hA0 a.1
  have hW : ∀ a, W a ≤ L.opens (j a) := fun a ↦ hW0 a.1
  have hc : ∀ x : X, ∃ a : α, x ∈ W a := fun x ↦ by
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ x))
    exact ⟨⟨y, hyS⟩, hxy⟩
  let _ : Algebra R R' := g.toAlgebra
  have : Module.Flat R R' := hg
  let _ : ∀ U : X.Opens, Algebra R Γ(X, U) := fun U ↦ (cst f U).toAlgebra
  choose e he using fun a ↦ exists_equiv_of_isPushout (R := R) (π.app (W a)) (cst f' (π ⁻¹ᵁ W a))
    (isPushout_app hg H (hA a).isCompact (hA a).isQuasiSeparated)
  choose e' he' using fun p : α × α ↦ exists_equiv_of_isPushout (R := R) (π.app (W p.1 ⊓ W p.2))
    (cst f' (π ⁻¹ᵁ (W p.1 ⊓ W p.2))) (isPushout_app hg H
      (QuasiSeparatedSpace.inter_isCompact _ _ (W p.1).isOpen (hA p.1).isCompact
        (W p.2).isOpen (hA p.2).isCompact)
      (IsQuasiSeparated.of_quasiSeparatedSpace _))
  let d : (∀ a, Γ(X, W a)) →ₗ[R] (∀ p : α × α, Γ(X, W p.1 ⊓ W p.2)) :=
    { toFun := fun v p ↦ rs X inf_le_left (v p.1) -
        rs X (inf_le_inf (hW p.1) (hW p.2)) (transUnit L (j p.1) (j p.2)).val *
          rs X inf_le_right (v p.2)
      map_add' := fun v w ↦ funext fun p ↦ by simp only [Pi.add_apply, map_add (f := _)]; ring
      map_smul' := fun r v ↦ funext fun p ↦ by
        simp only [Pi.smul_apply, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra,
          rs_cst, RingHom.id_apply]
        ring }
  have gr_comb : ∀ (U : X.Opens) (z : X') (hz : π z ∈ U) {n : ℕ} (c : Fin n → R')
      (v : Fin n → Γ(X, U)),
      gr (𝟙 X') z (π ⁻¹ᵁ U) hz (∑ i, cst f' (π ⁻¹ᵁ U) (c i) * (π.app U).hom (v i)) =
        ∑ i, cstS f' z (c i) * gr π z U hz (v i) := fun U z hz n c v ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, gr_cst, gr_app, cstS_id_comp, gr_id_comp]
  have hx : ∀ {n : ℕ} {c : Fin n → R'} {v : Fin n → ∀ a, Γ(X, W a)},
      (∀ a, rs X' (π.preimage_mono (hW a)) (σ.f (j a)) = ∑ i, e a (c i ⊗ₜ v i a)) →
      ∀ a z (hz : π z ∈ W a),
        gr (𝟙 X') z ((L.pull π).opens (j a)) (hW a hz) (σ.f (j a)) =
          ∑ i, cstS f' z (c i) * gr π z (W a) hz (v i a) := fun h a z hz ↦ by
    have h' := congrArg (gr (𝟙 X') z (π ⁻¹ᵁ W a) hz) (h a)
    simp only [he] at h'
    rw [gr_comb (W a) z hz] at h'
    exact (gr_res (𝟙 X') z (π.preimage_mono (hW a)) hz _).symm.trans h'
  obtain ⟨n, c, v, hv, hd⟩ := exists_comb_ker e e' d
    (fun a ↦ rs X' (π.preimage_mono (hW a)) (σ.f (j a)))
    fun n c v h p ↦ gr_ext fun z hz ↦ by
      have hz' : π z ∈ W p.1 ⊓ W p.2 := hz
      simp only [he']
      rw [gr_comb (W p.1 ⊓ W p.2) z hz', map_zero]
      have h₁ := gr_pull_sec_trans σ (𝟙 X') z (hW p.1 hz'.1) (hW p.2 hz'.2)
      rw [gr_id_comp, hx h p.1 z hz'.1, hx h p.2 z hz'.2, Finset.mul_sum, ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at h₁
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h₁
      have hd_i : gr π z (W p.1 ⊓ W p.2) hz' (d (v i) p) =
          gr π z (W p.1) hz'.1 (v i p.1) -
            gr π z (L.opens (j p.1) ⊓ L.opens (j p.2)) ⟨hW p.1 hz'.1, hW p.2 hz'.2⟩
              (transUnit L (j p.1) (j p.2)).val * gr π z (W p.2) hz'.2 (v i p.2) := by
        change gr π z (W p.1 ⊓ W p.2) hz' (rs X inf_le_left (v i p.1) -
          rs X (inf_le_inf (hW p.1) (hW p.2)) (transUnit L (j p.1) (j p.2)).val *
            rs X inf_le_right (v i p.2)) = _
        rw [map_sub, map_mul, gr_res, gr_res, gr_res]
      rw [hd_i]
      ring
  choose u hu using fun i ↦ exists_sec_of_refinement L W j hW hc (v i) fun y a b ha hb ↦ by
    have hab : (𝟙 X : X ⟶ X) y ∈ W a ⊓ W b := ⟨ha, hb⟩
    have h := congrArg (gr (𝟙 X) y (W a ⊓ W b) hab) (congrFun (hd i) (a, b))
    have hd_i : gr (𝟙 X) y (W a ⊓ W b) hab (d (v i) (a, b)) =
        gr (𝟙 X) y (W a) ha (v i a) -
          gr (𝟙 X) y (L.opens (j a) ⊓ L.opens (j b)) ⟨hW a ha, hW b hb⟩
            (transUnit L (j a) (j b)).val * gr (𝟙 X) y (W b) hb (v i b) := by
      change gr (𝟙 X) y (W a ⊓ W b) hab (rs X inf_le_left (v i a) -
        rs X (inf_le_inf (hW a) (hW b)) (transUnit L (j a) (j b)).val *
          rs X inf_le_right (v i b)) = _
      rw [map_sub, map_mul, gr_res, gr_res, gr_res]
    rw [hd_i, Pi.zero_apply, map_zero] at h
    exact sub_eq_zero.1 h
  have hu' : ∀ i a, rs X (hW a) ((u i).f (j a)) = v i a := fun i a ↦ gr_ext fun y hy ↦ by
    rw [gr_res (𝟙 X) y (hW a) hy, hu i y (j a) a (hW a hy) hy, transUnit_self_val, map_one, one_mul]
  refine ⟨n, c, u, fun z k hk ↦ ?_⟩
  obtain ⟨a, ha⟩ := hc (π z)
  rw [gr_pull_sec_trans σ (𝟙 X') z hk (hW a ha), gr_id_comp, hx hv a z ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := gr_sec_trans (u i) π z hk (hW a ha)
  rw [← hu' i a, gr_res π z (hW a) ha]
  rw [h1]
  ring

/-- On a quasi-compact quasi-separated scheme, sections after flat scalar
extension are finite scalar combinations of pulled-back sections. The same
combination evaluates on every test algebra and every occupied chart. -/
theorem exists_sum_sections_of_flat {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (hg : g.Flat) (X : Over (Spec (.of R))) (Y : Over (Spec (.of S)))
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] (π : Y.left ⟶ X.left)
    (H : IsPullback π Y.hom X.hom (specMap g)) {ι : Type} (L : LineBundle X.left ι)
    (t : (L.pull π).H0 S) :
    ∃ (n : ℕ) (c : Fin n → S) (u : Fin n → L.H0 R),
      ∀ i (A : CommRingCat) (x : Spec A ⟶ Y.left), LandsIn x ((L.pull π).opens i) →
        t.val i A x = ∑ j, (Spec.preimage (x ≫ Y.hom)).hom (c j) * (u j).val i A (x ≫ π) := by
  classical
  choose v hv using fun i ↦ (t.property.1.1 i).exists_ofSection
  let T : Sec (L.pull π) := ⟨v, fun i j ↦ eq_of_ofSection_eq fun A x h ↦ by
    obtain ⟨hi,hj⟩ := landsIn_inf.mp h
    simp only [rs, PointFn.ofSection_map _ _ h, map_mul, Pi.mul_apply, ofSection_transUnit _ _ _ h,
      hv i A x hi, hv j A x hj]
    exact t.property.1.2 i j A x hi hj⟩
  obtain ⟨n,c,u,hu⟩ := exists_comb_of_flat g hg X.hom π Y.hom H L T
  let toH0 (s : Sec L) : L.H0 R := by
    refine ⟨fun i ↦ PointFn.ofSection (s.f i), ⟨fun i ↦ PointFn.isRegularOn_ofSection _, ?_⟩,
      fun i A x hx ↦ PointFn.ofSection_eq_zero hx _⟩
    intro i j A x hi hj
    have h := landsIn_inf.mpr ⟨hi,hj⟩
    have e := congrArg (fun a ↦ PointFn.ofSection a A x) (s.compat i j)
    simpa only [rs, PointFn.ofSection_map _ _ h, map_mul, Pi.mul_apply, ofSection_transUnit L i j h] using e
  refine ⟨n,c,fun j ↦ toH0 (u j),?_⟩
  intro i A x hit
  let W := π ⁻¹ᵁ L.opens i
  have eqn : v i = ∑ j, cst Y.hom W (c j) * π.appLE (L.opens i) W le_rfl ((u j).f i) := by
    refine gr_ext fun z hz ↦ ?_
    rw [map_sum]
    refine (hu z i hz).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_mul]
    exact congrArg₂ (· * ·) (gr_cst (𝟙 Y.left) Y.hom z W hz (c j)).symm
      (gr_appLE (𝟙 Y.left) π z (L.opens i) W le_rfl hz ((u j).f i)).symm
  have evalC (r : S) : PointFn.ofSection (cst Y.hom W r) A x = (Spec.preimage (x ≫ Y.hom)).hom r := by
    calc
      _ = PointFn.ofSection (Y.hom.appTop ((Scheme.ΓSpecIso (.of S)).inv r)) A x :=
        PointFn.ofSection_map _ _ hit
      _ = PointFn.ofSection ((Scheme.ΓSpecIso (.of S)).inv r) A (x ≫ Y.hom) :=
        PointFn.ofSection_appTop ..
      _ = _ := by
        conv_lhs => rw [← Spec.map_preimage (x ≫ Y.hom)]
        exact PointFn.ofSection_ΓSpecIso_inv _ _
  have evalU (j : Fin n) : PointFn.ofSection (π.appLE (L.opens i) W le_rfl ((u j).f i)) A x =
      (toH0 (u j)).val i A (x ≫ π) :=
    PointFn.ofSection_appLE π le_rfl ((u j).f i) hit
  rw [← hv i A x hit,eqn,map_sum]
  simp only [Finset.sum_apply,map_mul,Pi.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) (evalC _) (evalU j)

/-- A section generating the rigidified fibre at every maximal ideal can be
chosen to restrict to the prescribed frame on the whole affine base. -/
theorem exists_section_extending_frame {R : Type} [CommRing R]
    (X : Over (Spec (.of R))) (o : Spec (.of R) ⟶ X.left) (ho : o ≫ X.hom = 𝟙 _)
    {ι : Type} (L : LineBundle X.left ι) {v : ι → PointFn (Spec (.of R))}
    (hv : (L.pull o).IsFrame v)
    (localGen : ∀ (Q : Ideal R) [Q.IsMaximal], ∃ (k : Type) (_ : Field k) (a : R →+* k),
      RingHom.ker a = Q ∧ ∃ (s : L.H0 R) (i : ι),
        LandsIn (specMap a ≫ o) (L.opens i) ∧ s.val i (.of k) (specMap a ≫ o) ≠ 0) :
    ∃ t : L.H0 R, ∀ i (B : CommRingCat) (a : R →+* B), LandsIn (specMap a ≫ o) (L.opens i) →
      t.val i B (specMap a ≫ o) = v i B (specMap a) := by
  classical
  let reads (r : R) (s : L.H0 R) := ∀ i (B : CommRingCat) (a : R →+* B),
    LandsIn (specMap a ≫ o) (L.opens i) → s.val i B (specMap a ≫ o) = a r * v i B (specMap a)
  let I : Ideal R := {
    carrier := {r | ∃ s, reads r s}
    zero_mem' := ⟨0,fun i B a _ ↦ by simp⟩
    add_mem' := by
      rintro r t ⟨s,hs⟩ ⟨u,hu⟩
      refine ⟨s+u,fun i B a h ↦ ?_⟩
      change s.val i B _ + u.val i B _ = _
      rw [hs i B a h,hu i B a h,map_add,add_mul]
    smul_mem' := by
      rintro c r ⟨s,hs⟩
      refine ⟨c • s,fun i B a h ↦ ?_⟩
      have base : (specMap a ≫ o) ≫ X.hom = Spec.map (CommRingCat.ofHom a) := by rw [Category.assoc,ho,Category.comp_id]
      change (Spec.preimage ((specMap a ≫ o) ≫ X.hom)).hom c * s.val i B (specMap a ≫ o) = _
      rw [base,Spec.preimage_map,hs i B a h]
      change a c * (a r * _) = a (c*r) * _
      rw [map_mul,mul_assoc] }
  have attainable (s : L.H0 R) : ∃ r, reads r s := by
    obtain ⟨b,hb⟩ := hv.exists_eq_mul (s.property.1.pull o)
    let r := (Scheme.ΓSpecIso (.of R)).hom b
    refine ⟨r,fun i B a hi ↦ ?_⟩
    have h := hb i B (specMap a) (landsIn_preimage.mpr hi)
    change s.val i B (specMap a ≫ o) = PointFn.ofSection b B (specMap a) * v i B (specMap a) at h
    have e : (Scheme.ΓSpecIso (.of R)).inv r = b := Iso.hom_inv_id_apply _ _
    exact h.trans (congrArg (· * v i B (specMap a)) (e ▸ PointFn.ofSection_ΓSpecIso_inv (CommRingCat.ofHom a) r))
  have one : (1 : R) ∈ I := by
    by_contra hn
    obtain ⟨Q,max,leQ⟩ := Ideal.exists_le_maximal I (fun e ↦ hn (e ▸ Submodule.mem_top))
    let := max
    obtain ⟨k,inst,a,ker,s,i,hit,ne⟩ := localGen Q
    obtain ⟨r,hr⟩ := attainable s
    have zero : a r = 0 := RingHom.mem_ker.mp (ker ▸ leQ (show r ∈ I from ⟨s,hr⟩))
    exact ne (by rw [hr i (.of k) a hit,zero,zero_mul])
  obtain ⟨s,hs⟩ := one
  exact ⟨s,fun i B a h ↦ by simpa only [map_one,one_mul] using hs i B a h⟩

end FlatSec

/-! ## Field-extension descent and Dedekind-base rigidified uniqueness -/

section Uniqueness

private lemma exists_ratio {X Y : Scheme.{0}} {ι : Type} {L : LineBundle X ι} (σ : Sec L)
    (π : Y ⟶ X) {t : ∀ i : ι, Γ(Y, (L.pull π).opens i)ˣ}
    (ht : ∀ i j, rs Y inf_le_left (t i).val =
      (transUnit (L.pull π) i j).val * rs Y inf_le_right (t j).val) :
    ∃ c : Γ(Y, ⊤), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : ι) (hi : π (r z) ∈ L.opens i),
      gr (r ≫ π) z (L.opens i) hi (σ.f i) =
        gr r z ⊤ trivial c * gr r z ((L.pull π).opens i) hi (t i).val := by
  let W : ι → Y.Opens := fun i ↦ (L.pull π).opens i
  let u : ∀ i, Γ(Y, W i) := fun i ↦ (π.appLE (L.opens i) (W i) le_rfl).hom (σ.f i) * (t i)⁻¹.val
  have hu : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : ι) (hz : π (r z) ∈ L.opens i),
      gr r z (W i) hz (u i) =
        gr (r ≫ π) z (L.opens i) hz (σ.f i) * gr r z (W i) hz (t i)⁻¹.val := fun Z r z i hz ↦ by
    dsimp only [u]
    rw [map_mul, gr_appLE]
  obtain ⟨c, hc, -⟩ := Y.sheaf.existsUnique_gluing' W ⊤ (fun _ ↦ homOfLE le_top)
    (fun y _ ↦ Opens.mem_iSup.2 <| (exists_chart L (π y)).imp fun i hi ↦ hi) u fun i j ↦
      gr_ext fun y hy ↦ by
        change gr (𝟙 Y) y _ hy (rs Y inf_le_left (u i)) =
          gr (𝟙 Y) y _ hy (rs Y inf_le_right (u j))
        rw [gr_res, gr_res, hu _ _ y i hy.1, hu _ _ y j hy.2,
          gr_sec_trans σ (𝟙 Y ≫ π) y hy.1 hy.2]
        have he := gr_unitSec ht (𝟙 Y) y hy.1 hy.2
        have hi1 : gr (𝟙 Y) y (W i) hy.1 (t i).val * gr (𝟙 Y) y (W i) hy.1 (t i)⁻¹.val = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        have hj1 : gr (𝟙 Y) y (W j) hy.2 (t j).val * gr (𝟙 Y) y (W j) hy.2 (t j)⁻¹.val = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        rw [he] at hi1
        generalize gr (𝟙 Y ≫ π) y (L.opens i ⊓ L.opens j) ⟨hy.1, hy.2⟩ (transUnit L i j).val = g at *
        generalize gr (𝟙 Y ≫ π) y (L.opens j) hy.2 (σ.f j) = s at *
        generalize gr (𝟙 Y) y (W i) hy.1 (t i)⁻¹.val = ai at *
        generalize gr (𝟙 Y) y (W j) hy.2 (t j)⁻¹.val = aj at *
        generalize gr (𝟙 Y) y (W j) hy.2 (t j).val = tj at *
        linear_combination (s * aj) * hi1 - (g * s * ai) * hj1
  refine ⟨c, fun Z r z i hi ↦ ?_⟩
  have h1 := congrArg (gr r z (W i) hi) (hc i)
  change gr r z (W i) hi (rs Y le_top c) = gr r z (W i) hi (u i) at h1
  rw [gr_res, hu Z r z i hi] at h1
  have hinv : gr r z (W i) hi (t i)⁻¹.val * gr r z (W i) hi (t i).val = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [h1, mul_assoc, hinv, mul_one]

private lemma exists_sec_isUnit {R k : Type} [CommRing R] [Field k] (j : R →+* k) (hj : j.Flat)
    {X Y : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (CommRingCat.of R)) (π : Y ⟶ X) (f' : Y ⟶ Spec (CommRingCat.of k))
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom j))) [Nonempty Y]
    (hs : Function.Surjective f'.appTop.hom) {ι : Type} (L : LineBundle X ι)
    (ht : HasFrame (L.pull π)) :
    ∃ σ : Sec L, ∀ y i (hi : π y ∈ L.opens i), IsUnit (gr π y (L.opens i) hi (σ.f i)) := by
  obtain ⟨t, ht⟩ := (hasFrame_iff_exists_unitSec (L.pull π)).1 ht
  let tSec : Sec (L.pull π) := ⟨fun i ↦ (t i).val, ht⟩
  obtain ⟨n, c, u, hu⟩ := exists_comb_of_flat j hj f π f' H L tSec
  choose d hd using fun a ↦ exists_ratio (u a) π ht
  have hd' : ∀ a, ∃ κ : k, ∀ y i (hi : π y ∈ L.opens i),
      gr π y (L.opens i) hi ((u a).f i) =
        cstS f' y κ * gr (𝟙 Y) y ((L.pull π).opens i) hi (t i).val := fun a ↦ by
    obtain ⟨κ, hκ⟩ := hs (d a)
    obtain ⟨κ, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2 κ
    refine ⟨κ, fun y i hi ↦ ?_⟩
    have := hd a Y (𝟙 Y) y i hi
    rw [gr_id_comp, ← hκ] at this
    exact this
  choose κ hκ using hd'
  obtain ⟨a, ha⟩ : ∃ a, κ a ≠ 0 := by
    by_contra! h0
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨i, hi⟩ := exists_chart L (π y)
    have h1 := hu y i hi
    rw [Finset.sum_eq_zero fun a _ ↦ by
      rw [hκ a y i hi, h0 a, map_zero, zero_mul, mul_zero]] at h1
    have hu0 : IsUnit (gr (𝟙 Y) y ((L.pull π).opens i) hi (t i).val) := (t i).isUnit.map _
    rw [show tSec.f i = (t i).val from rfl] at h1
    exact not_isUnit_zero (h1 ▸ hu0)
  exact ⟨u a, fun y i hi ↦ by
    rw [hκ a y i hi]
    exact (ha.isUnit.map (cstS f' y)).mul ((t i).isUnit.map _)⟩

private lemma le_preimage_top {X S : Scheme.{0}} (p : X ⟶ S) (U : X.Opens) : U ≤ p ⁻¹ᵁ ⊤ := le_top

private lemma appLE_top_top {X S : Scheme.{0}} (p : X ⟶ S) (h : (⊤ : X.Opens) ≤ p ⁻¹ᵁ ⊤) :
    p.appLE ⊤ ⊤ h = p.appTop :=
  (Scheme.Hom.app_eq_appLE p (U := ⊤)).symm

private lemma isIso_appTop_of_field {k' : Type} [Field k'] {X' : Scheme.{0}}
    (p : X' ⟶ Spec (.of k')) [IsProper p] [GeometricallyIntegral p] : IsIso p.appTop := by
  have : UniversallyClosed p := inferInstance
  let f' : Spec (.of (AlgebraicClosure k')) ⟶ Spec (.of k') :=
    Spec.map (CommRingCat.ofHom (algebraMap k' (AlgebraicClosure k')))
  have : IsIntegral (pullback p f') :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback p f')
  have h_alg : IsIso (pullback.snd p f').appTop := by
    let F := (Scheme.ΓSpecIso (.of (AlgebraicClosure k'))).inv ≫ (pullback.snd p f').appTop
    have hF : F.hom.IsIntegral := by
      apply RingHom.isIntegral_respectsIso.2
        (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
      exact isIntegral_appTop_of_universallyClosed (pullback.snd p f')
    have : IsIso F := by
      algebraize [F.hom]
      exact (ConcreteCategory.isIso_iff_bijective F).mpr
        (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicClosure k')
          (K := Γ(pullback p f', ⊤)))
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of (AlgebraicClosure k'))).inv
      (pullback.snd p f').appTop
  have : Surjective f' := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace p
  have hUY : (⊤ : (pullback p f').Opens) =
      (pullback.fst p f') ⁻¹ᵁ ⊤ ⊓ (pullback.snd p f') ⁻¹ᵁ ⊤ := by simp
  let σ := pushoutSection (.of_hasPullback p f') (le_preimage_top f' ⊤) (le_preimage_top p ⊤) hUY
  have : Mono σ := mono_pushoutSection_of_isCompact_of_flat_right (.of_hasPullback p f') _ _ hUY
    (isAffineOpen_top _) (isAffineOpen_top _) (by simpa using isCompact_univ)
  have hq : IsIso ((pullback.snd p f').appLE ⊤ ⊤ (le_preimage_top _ ⊤)) := by
    rw [appLE_top_top]; exact h_alg
  have h1 : pushout.inr _ _ ≫ σ = (pullback.snd p f').appLE ⊤ ⊤ (le_preimage_top _ ⊤) :=
    pushout.inr_desc _ _ _
  have : IsSplitEpi σ :=
    ⟨⟨inv ((pullback.snd p f').appLE ⊤ ⊤ (le_preimage_top _ ⊤)) ≫ pushout.inr _ _,
      by rw [Category.assoc, h1, IsIso.inv_hom_id]⟩⟩
  have : IsIso σ := isIso_of_mono_of_isSplitEpi σ
  have hpo : IsPushout p.appTop f'.appTop (pullback.fst p f').appTop (pullback.snd p f').appTop := by
    have := (isIso_pushoutSection_iff (.of_hasPullback p f') (le_preimage_top f' ⊤)
      (le_preimage_top p ⊤) hUY).mp this
    simpa only [appLE_top_top] using this
  have hff : f'.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f').mp ⟨inferInstance, inferInstance⟩
  have hb : Function.Bijective (pullback.snd p f').appTop.hom :=
    ConcreteCategory.bijective_of_isIso _
  algebraize [p.appTop.hom, f'.appTop.hom, (pullback.fst p f').appTop.hom,
    (pullback.snd p f').appTop.hom, (p.appTop ≫ (pullback.fst p f').appTop).hom]
  have : IsScalarTower Γ(Spec (.of k'), ⊤) Γ(X', ⊤) Γ(pullback p f', ⊤) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Spec (.of k'), ⊤) Γ(Spec (.of (AlgebraicClosure k')), ⊤)
      Γ(pullback p f', ⊤) := .of_algebraMap_eq' congr($(hpo.w).hom)
  have : Algebra.IsPushout Γ(Spec (.of k'), ⊤) Γ(X', ⊤) Γ(Spec (.of (AlgebraicClosure k')), ⊤)
      Γ(pullback p f', ⊤) := CommRingCat.isPushout_iff_isPushout.mp hpo
  exact (ConcreteCategory.isIso_iff_bijective p.appTop).mpr
    (RingHom.FaithfullyFlat.codescendsAlong_bijective hff hb)

private lemma isIso_appTop_baseChange_of_field {k k' : Type} [Field k] [Field k'] (β : k →+* k')
    {X X' : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f] [GeometricallyIntegral f]
    {π : X' ⟶ X} {p : X' ⟶ Spec (.of k')} (H : IsPullback π p f (Spec.map (CommRingCat.ofHom β))) :
    IsIso p.appTop := by
  have : GeometricallyIntegral p := MorphismProperty.of_isPullback H ‹_›
  have : IsProper p := MorphismProperty.of_isPullback H ‹_›
  exact isIso_appTop_of_field p

/-- **Field-extension descent for triviality of a line bundle:** for a proper, geometrically
integral morphism `f : X ⟶ Spec k` over a field `k` and any field extension `β : k →+* k'`, if
`L.pull π` admits a frame on `X_{k'}`, then `L` admits a frame on `X`. -/
theorem hasFrame_of_field_extension {k k' : Type} [Field k] [Field k'] (β : k →+* k')
    {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] [GeometricallyIntegral f]
    (π : X' ⟶ X) (p : X' ⟶ Spec (CommRingCat.of k'))
    (H : IsPullback π p f (Spec.map (CommRingCat.ofHom β))) {ι : Type} (L : LineBundle X ι)
    (ht : HasFrame (L.pull π)) : HasFrame L := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace f).mp inferInstance
  have : IsIntegral X' := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  have : IsIso p.appTop := isIso_appTop_baseChange_of_field β f H
  have hflat : β.Flat := by
    let _ := β.toAlgebra
    exact inferInstanceAs (Module.Flat k k')
  have lift : ∀ x : X, ∃ y, π y = x := fun x ↦ by
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback H x (⊥ : PrimeSpectrum k')
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    exact ⟨y, hy⟩
  obtain ⟨σ, hσ⟩ := exists_sec_isUnit β hflat f π p H
    (ConcreteCategory.bijective_of_isIso p.appTop).2 L ht
  rw [hasFrame_iff_exists_unitSec]
  have hu : ∀ i, IsUnit (σ.f i) := fun i ↦ isUnit_of_gr fun x hx ↦ by
    obtain ⟨y, rfl⟩ := lift x
    have := hσ y i hx
    rwa [gr_stalkMap π y (L.opens i) hx, isUnit_map_iff] at this
  exact ⟨fun i ↦ (hu i).unit, σ.compat⟩

private lemma dvd_descend {X Y : Scheme.{0}} (g : Y ⟶ X) [Flat g] (y : Y)
    {a b : X.presheaf.stalk (g y)} (h : (g.stalkMap y).hom a ∣ (g.stalkMap y).hom b) : a ∣ b := by
  let _ : Algebra (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) := (g.stalkMap y).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) := Flat.stalkMap g y
  have : IsLocalHom (algebraMap (X.presheaf.stalk (g y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap y).hom)
  have : Module.FaithfullyFlat (X.presheaf.stalk (g y)) (Y.presheaf.stalk y) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← Ideal.mem_span_singleton] at h ⊢
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := Y.presheaf.stalk y) (Ideal.span {a}),
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton]
  exact h

private lemma cst_regular {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] (x : X) {a : R} (ha : a ≠ 0) :
    IsSMulRegular (X.presheaf.stalk x) (cstS f x a) := by
  have hfl : (cstS f x).Flat := by
    have h1 : (f.stalkMap x).hom.Flat := Flat.stalkMap f x
    have h2 : ((Spec (CommRingCat.of R)).presheaf.germ ⊤ (f x) trivial).hom.Flat := by
      let y : (⊤ : (Spec (CommRingCat.of R)).Opens) := ⟨f x, trivial⟩
      let _ : Algebra Γ(Spec (CommRingCat.of R), ⊤) ((Spec (CommRingCat.of R)).presheaf.stalk (f x)) :=
        TopCat.Presheaf.algebra_section_stalk (Spec (CommRingCat.of R)).presheaf y
      have := (isAffineOpen_top (Spec (CommRingCat.of R))).isLocalization_stalk y
      exact RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat ((Spec (CommRingCat.of R)).presheaf.stalk (f x))
          ((isAffineOpen_top (Spec (CommRingCat.of R))).primeIdealOf y).asIdeal.primeCompl)
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
    have heq : cstS f x = (f.stalkMap x).hom.comp
        (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (f x) trivial).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) := by
      ext r
      change gr f x ⊤ trivial ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) = _
      rw [gr_stalkMap]
      rfl
    rw [heq]
    exact (h3.comp h2).comp h1
  let _ := (cstS f x).toAlgebra
  have : Module.Flat R (X.presheaf.stalk x) := hfl
  have hreg : IsSMulRegular (X.presheaf.stalk x) a :=
    IsSMulRegular.of_flat (IsSMulRegular.of_ne_zero ha)
  intro u v huv
  exact hreg (by change cstS f x a * u = cstS f x a * v; exact huv)

private lemma exists_div_sec {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] {a : R} (ha : a ≠ 0) {ι : Type}
    {L : LineBundle X ι} (σ : Sec L)
    (hdvd : ∀ i x (hx : (𝟙 X : X ⟶ X) x ∈ L.opens i),
      cstS f x a ∣ gr (𝟙 X) x (L.opens i) hx (σ.f i)) :
    ∃ s : Sec L, ∀ i, σ.f i = cst f (L.opens i) a * s.f i := by
  have hdiv : ∀ i, ∃ si : Γ(X, L.opens i), σ.f i = cst f (L.opens i) a * si := fun i ↦ by
    have hloc : ∀ x : L.opens i, ∃ (V : X.Opens) (_ : V ≤ L.opens i) (_ : x.1 ∈ V)
        (sx : Γ(X, V)), rs X ‹V ≤ L.opens i› (σ.f i) = cst f V a * sx := fun x ↦ by
      obtain ⟨w, hw⟩ := hdvd i x.1 x.2
      obtain ⟨U, hxU, sU, hsU⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf w
      have hgerm : X.presheaf.germ (L.opens i ⊓ U) x.1 ⟨x.2, hxU⟩
          (rs X inf_le_left (σ.f i)) =
          X.presheaf.germ (L.opens i ⊓ U) x.1 ⟨x.2, hxU⟩
            (cst f (L.opens i ⊓ U) a * rs X inf_le_right sU) := by
        rw [map_mul]
        change gr (𝟙 X) x.1 _ _ (rs X inf_le_left (σ.f i)) =
          gr (𝟙 X) x.1 _ _ (cst f _ a) * gr (𝟙 X) x.1 _ _ (rs X inf_le_right sU)
        rw [gr_res, gr_cst, gr_res, cstS_id_comp, hw]
        exact congrArg (cstS f x.1 a * ·) hsU.symm
      obtain ⟨V, hxV, i1, i2, heq⟩ := TopCat.Presheaf.germ_eq X.presheaf (U := L.opens i ⊓ U)
        (V := L.opens i ⊓ U) x.1 ⟨x.2, hxU⟩ ⟨x.2, hxU⟩ _ _ hgerm
      have hVle : V ≤ L.opens i ⊓ U := leOfHom i1
      refine ⟨V, hVle.trans inf_le_left, hxV, rs X (hVle.trans inf_le_right) sU, ?_⟩
      change rs X hVle (rs X inf_le_left (σ.f i)) =
        rs X hVle (cst f (L.opens i ⊓ U) a * rs X inf_le_right sU) at heq
      rw [rs_rs, map_mul, rs_cst, rs_rs] at heq
      exact heq
    choose V hV hxV sx hsx using hloc
    obtain ⟨si, hsi, -⟩ := X.sheaf.existsUnique_gluing' V (L.opens i) (fun x ↦ homOfLE (hV x))
      (fun y hy ↦ Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩) sx fun x y ↦ gr_ext fun z hz ↦ by
        apply cst_regular f z ha
        change cstS f z a * gr (𝟙 X) z (V x ⊓ V y) hz (rs X inf_le_left (sx x)) =
          cstS f z a * gr (𝟙 X) z (V x ⊓ V y) hz (rs X inf_le_right (sx y))
        rw [gr_res, gr_res]
        have h1 : cstS f z a * gr (𝟙 X) z (V x) hz.1 (sx x) =
            gr (𝟙 X) z (L.opens i) (hV x hz.1) (σ.f i) := by
          rw [← cstS_id_comp f z a, ← gr_cst (𝟙 X) f z (V x) hz.1, ← map_mul, ← hsx x, gr_res]
        have h2 : cstS f z a * gr (𝟙 X) z (V y) hz.2 (sx y) =
            gr (𝟙 X) z (L.opens i) (hV y hz.2) (σ.f i) := by
          rw [← cstS_id_comp f z a, ← gr_cst (𝟙 X) f z (V y) hz.2, ← map_mul, ← hsx y, gr_res]
        exact h1.trans h2.symm
    refine ⟨si, gr_ext fun z hz ↦ ?_⟩
    have h1 := congrArg (gr (𝟙 X) z (V ⟨z, hz⟩) (hxV ⟨z, hz⟩)) (hsi ⟨z, hz⟩)
    change gr (𝟙 X) z (V ⟨z, hz⟩) (hxV ⟨z, hz⟩) (rs X (hV ⟨z, hz⟩) si) = _ at h1
    rw [gr_res] at h1
    rw [map_mul, gr_cst, h1, ← gr_cst (𝟙 X) f z (V ⟨z, hz⟩) (hxV ⟨z, hz⟩), ← map_mul,
      ← hsx ⟨z, hz⟩, gr_res]
  choose s hs using hdiv
  refine ⟨⟨s, fun i j ↦ gr_ext fun z hz ↦ ?_⟩, hs⟩
  apply cst_regular f z ha
  change cstS f z a * gr (𝟙 X) z (L.opens i ⊓ L.opens j) hz (rs X inf_le_left (s i)) =
    cstS f z a * gr (𝟙 X) z (L.opens i ⊓ L.opens j) hz
      ((transUnit L i j).val * rs X inf_le_right (s j))
  rw [map_mul, gr_res, gr_res]
  have h1 : cstS f z a * gr (𝟙 X) z (L.opens i) hz.1 (s i) =
      gr (𝟙 X) z (L.opens i) hz.1 (σ.f i) := by
    rw [← cstS_id_comp f z a, ← gr_cst (𝟙 X) f z (L.opens i) hz.1, ← map_mul, ← hs i]
  have h2 : cstS f z a * gr (𝟙 X) z (L.opens j) hz.2 (s j) =
      gr (𝟙 X) z (L.opens j) hz.2 (σ.f j) := by
    rw [← cstS_id_comp f z a, ← gr_cst (𝟙 X) f z (L.opens j) hz.2, ← map_mul, ← hs j]
  rw [h1, mul_left_comm, h2]
  exact gr_sec_trans σ (𝟙 X) z hz.1 hz.2

private lemma ext_generic_dvr {V K : Type} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] {X X' : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of V)} {φ : X' ⟶ X}
    {π : X' ⟶ Spec (CommRingCat.of K)} (H : IsPullback φ π p (Spec.map (CommRingCat.ofHom
      (algebraMap V K)))) [Flat p] {W : X.Opens} {a b : Γ(X, W)}
    (h : ∀ z (hz : φ z ∈ W), gr φ z W hz a = gr φ z W hz b) : a = b := by
  have hf : Function.Injective (Spec.map (CommRingCat.ofHom (algebraMap V K))).appTop.hom := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of V)).inv).2 x
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of V)).inv).2 y
    have h1 := congrArg (fun q ↦ q.hom x)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap V K)))
    have h2 := congrArg (fun q ↦ q.hom y)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap V K)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1 h2
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (algebraMap V K x) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (algebraMap V K y) :=
      h1.trans (hxy.trans h2.symm)
    rw [IsFractionRing.injective V K
      ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1 h3)]
  refine gr_ext fun x hx ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  have hle : U ≤ W := hUW
  have e : (φ.app U).hom (rs X hle a) = (φ.app U).hom (rs X hle b) := gr_ext fun z hz ↦ by
    rw [gr_app, gr_app, gr_id_comp, gr_id_comp, gr_res, gr_res, h z (hle hz)]
  have hUY : φ ⁻¹ᵁ U = φ ⁻¹ᵁ U ⊓ π ⁻¹ᵁ ⊤ := by simp
  have hpo := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) (UY := φ ⁻¹ᵁ U)
    (le_preimage_top _ ⊤) (le_preimage_top p U) hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (UX := U) (UY := φ ⁻¹ᵁ U)
      (le_preimage_top _ ⊤) (le_preimage_top p U) hUY
      (isAffineOpen_top _) (isAffineOpen_top _) hU)
  rw [appLE_top_top, Scheme.Hom.appLE_eq_app] at hpo
  have h0 : rs X hle a - rs X hle b = 0 := by
    have hsub : (φ.app U).hom (rs X hle a - rs X hle b) = 0 := (map_sub _ _ _).trans (sub_eq_zero.2 e)
    have hfl : (p.appLE ⊤ U (le_preimage_top p U)).hom.Flat :=
      p.flat_appLE (isAffineOpen_top _) hU (le_preimage_top p U)
    let _ : Algebra Γ(Spec (CommRingCat.of V), ⊤) Γ(X, U) :=
      (p.appLE ⊤ U (le_preimage_top p U)).hom.toAlgebra
    let _ : Algebra Γ(Spec (CommRingCat.of V), ⊤) Γ(Spec (CommRingCat.of K), ⊤) :=
      (Spec.map (CommRingCat.ofHom (algebraMap V K))).appTop.hom.toAlgebra
    let _ : Algebra Γ(X, U) Γ(X', φ ⁻¹ᵁ U) := (φ.app U).hom.toAlgebra
    let _ : Algebra Γ(Spec (CommRingCat.of K), ⊤) Γ(X', φ ⁻¹ᵁ U) :=
      (π.appLE ⊤ (φ ⁻¹ᵁ U) (le_preimage_top π _)).hom.toAlgebra
    let _ : Algebra Γ(Spec (CommRingCat.of V), ⊤) Γ(X', φ ⁻¹ᵁ U) :=
      ((p.appLE ⊤ U (le_preimage_top p U)) ≫ φ.app U).hom.toAlgebra
    have : IsScalarTower Γ(Spec (CommRingCat.of V), ⊤) Γ(X, U) Γ(X', φ ⁻¹ᵁ U) :=
      .of_algebraMap_eq' rfl
    have : IsScalarTower Γ(Spec (CommRingCat.of V), ⊤) Γ(Spec (CommRingCat.of K), ⊤)
        Γ(X', φ ⁻¹ᵁ U) := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hpo.w)
    have halg : Algebra.IsPushout Γ(Spec (CommRingCat.of V), ⊤) Γ(X, U)
        Γ(Spec (CommRingCat.of K), ⊤) Γ(X', φ ⁻¹ᵁ U) :=
      CommRingCat.isPushout_iff_isPushout.mp hpo
    have htmul : (rs X hle a - rs X hle b) ⊗ₜ[Γ(Spec (CommRingCat.of V), ⊤)]
        (1 : Γ(Spec (CommRingCat.of K), ⊤)) = 0 := by
      apply halg.out.equiv.injective
      rw [map_zero, halg.out.equiv_tmul, Algebra.smul_def, AlgHom.toLinearMap_apply, map_one,
        mul_one]
      exact hsub
    have : Module.Flat Γ(Spec (CommRingCat.of V), ⊤) Γ(X, U) := hfl
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := Γ(X, U))
      (Algebra.linearMap Γ(Spec (CommRingCat.of V), ⊤) Γ(Spec (CommRingCat.of K), ⊤)) hf
    have h1 : (Algebra.linearMap Γ(Spec (CommRingCat.of V), ⊤)
        Γ(Spec (CommRingCat.of K), ⊤)).lTensor Γ(X, U)
        ((rs X hle a - rs X hle b) ⊗ₜ (1 : Γ(Spec (CommRingCat.of V), ⊤))) = 0 := by
      simpa using htmul
    have h2 : (rs X hle a - rs X hle b) ⊗ₜ[Γ(Spec (CommRingCat.of V), ⊤)]
        (1 : Γ(Spec (CommRingCat.of V), ⊤)) = 0 := hinj (h1.trans (map_zero _).symm)
    simpa using congrArg (TensorProduct.rid Γ(Spec (CommRingCat.of V), ⊤) Γ(X, U)) h2
  rw [← gr_res (𝟙 X) x hle hxU a, ← gr_res (𝟙 X) x hle hxU b, sub_eq_zero.1 h0]

private lemma exists_unit_dvr {R V : Type} [CommRing R] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (g : R →+* V) (hg : Function.Injective g) {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) (π : Y ⟶ X) (p : Y ⟶ Spec (CommRingCat.of V))
    [Smooth p] [GeometricallyIntegral p] (hw : π ≫ f = p ≫ Spec.map (CommRingCat.ofHom g))
    (e : Spec (CommRingCat.of R) ⟶ X) (e' : Spec (CommRingCat.of V) ⟶ Y) (he : e' ≫ p = 𝟙 _)
    (he' : e' ≫ π = Spec.map (CommRingCat.ofHom g) ≫ e) {ι : Type} (L : LineBundle X ι)
    (σ : Sec L) {a : R} (ha : a ≠ 0) {ρ : ∀ i, Γ(Spec (CommRingCat.of R), (L.pull e).opens i)ˣ}
    (hρ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of R)) (z : Z) (i : ι)
      (hi : e (r z) ∈ L.opens i),
      gr (r ≫ e) z (L.opens i) hi (σ.f i) =
        cstS r z a * gr r z ((L.pull e).opens i) hi (ρ i).val)
    (hσ : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (i : ι) (hi : r z ∈ L.opens i),
      (f (r z)).asIdeal = ⊥ → IsUnit (gr r z (L.opens i) hi (σ.f i)))
    (y : Y) (i : ι) (hy : π y ∈ L.opens i) :
    ∃ u, IsUnit u ∧ gr π y (L.opens i) hy (σ.f i) = cstS (π ≫ f) y a * u := by
  let K := FractionRing V
  let ξ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of V) :=
    Spec.map (CommRingCat.ofHom (algebraMap V K))
  let Y' := pullback p ξ
  let j : Y' ⟶ Y := pullback.fst p ξ
  let q : Y' ⟶ Spec (CommRingCat.of K) := pullback.snd p ξ
  have hK : IsPullback j q p ξ := .of_hasPullback p ξ
  have hs := IsPullback.of_hasPullback p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)))
  have : IsIntegral Y' := GeometricallyIntegral.geometrically_isIntegral _ _ _ hK
  have : IsIntegral (pullback p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)))) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ hs
  let eK : Spec (CommRingCat.of K) ⟶ Y' :=
    hK.lift (ξ ≫ e') (𝟙 _) (by rw [Category.assoc, he]; simp)
  have h₁ : eK ≫ j = ξ ≫ e' := hK.lift_fst _ _ _
  have h₂ : eK ≫ q = 𝟙 _ := hK.lift_snd _ _ _
  have ha' : algebraMap V K (g a) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective V K), map_ne_zero_iff _ hg]; exact ha
  have hinv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of K)) (z : Z),
      cstS r z (algebraMap V K (g a)) * cstS r z (algebraMap V K (g a))⁻¹ = 1 := fun Z r z ↦ by
    rw [← map_mul, mul_inv_cancel₀ ha', map_one]
  let U : ι → Y.Opens := fun k ↦ π ⁻¹ᵁ L.opens k
  let t : ∀ k, Γ(Y', j ⁻¹ᵁ U k) := fun k ↦
    cst q (j ⁻¹ᵁ U k) (algebraMap V K (g a))⁻¹ * (j.app (U k)).hom ((π.app (L.opens k)).hom (σ.f k))
  have ht : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (k : ι) (hz : π (j (r z)) ∈ L.opens k),
      gr r z (j ⁻¹ᵁ U k) hz (t k) =
        cstS (r ≫ q) z (algebraMap V K (g a))⁻¹ *
          gr ((r ≫ j) ≫ π) z (L.opens k) hz (σ.f k) := fun Z r z k hz ↦ by
    rw [map_mul, gr_cst, gr_app, gr_app]
  obtain ⟨i₀, h₀⟩ := exists_chart L (e (Spec.map (CommRingCat.ofHom g) (IsLocalRing.closedPoint V)))
  let A : (Spec (CommRingCat.of V)).Opens := Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ (L.pull e).opens i₀
  have hA : A ≤ e' ⁻¹ᵁ U i₀ := fun v hv ↦
    (congrArg (fun m : Spec (CommRingCat.of V) ⟶ X ↦ m v ∈ L.opens i₀) he').mpr hv
  have hA' : ξ ⁻¹ᵁ A ≤ eK ⁻¹ᵁ j ⁻¹ᵁ U i₀ := fun v hv ↦
    (congrArg (fun m : Spec (CommRingCat.of K) ⟶ Y ↦ m v ∈ U i₀) h₁).mpr (hA hv)
  have c₁ : ∀ b c, Y'.presheaf.map (homOfLE inf_le_left).op (t b) =
      j.appLE (U b ⊓ U c) (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c) (by rw [j.preimage_inf])
        ((π.app (L.opens b ⊓ L.opens c)).hom (transUnit L b c).val) *
        Y'.presheaf.map (homOfLE inf_le_right).op (t c) := fun b c ↦ gr_ext fun z hz ↦ by
    have hm : ((𝟙 Y' ≫ j) ≫ π) z ∈ L.opens b ⊓ L.opens c := hz
    have e₁ := gr_sec_trans σ ((𝟙 Y' ≫ j) ≫ π) z hm.1 hm.2
    have h1 := gr_res (𝟙 Y') z (inf_le_left : j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c ≤ j ⁻¹ᵁ U b) hz (t b)
    have h2 := gr_res (𝟙 Y') z (inf_le_right : j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c ≤ j ⁻¹ᵁ U c) hz (t c)
    have h3 : gr (𝟙 Y') z (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c) hz
        ((j.appLE (U b ⊓ U c) (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c) (by rw [j.preimage_inf])).hom
          ((π.app (L.opens b ⊓ L.opens c)).hom (transUnit L b c).val)) =
        gr ((𝟙 Y' ≫ j) ≫ π) z (L.opens b ⊓ L.opens c) hm (transUnit L b c).val :=
      (gr_appLE (𝟙 Y') j z (π ⁻¹ᵁ (L.opens b ⊓ L.opens c)) (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c)
        (fun _ h ↦ h) hz _).trans
        (gr_app (𝟙 Y' ≫ j) π z (L.opens b ⊓ L.opens c) hm (transUnit L b c).val)
    calc gr (𝟙 Y') z (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c) hz (rs Y' inf_le_left (t b))
        = gr (𝟙 Y') z (j ⁻¹ᵁ U b) hz.1 (t b) := h1
      _ = cstS (𝟙 Y' ≫ q) z (algebraMap V K (g a))⁻¹ *
            gr ((𝟙 Y' ≫ j) ≫ π) z (L.opens b) hm.1 (σ.f b) := ht _ (𝟙 Y') z b hz.1
      _ = gr ((𝟙 Y' ≫ j) ≫ π) z (L.opens b ⊓ L.opens c) hm (transUnit L b c).val *
            (cstS (𝟙 Y' ≫ q) z (algebraMap V K (g a))⁻¹ *
              gr ((𝟙 Y' ≫ j) ≫ π) z (L.opens c) hm.2 (σ.f c)) := by rw [e₁, mul_left_comm]
      _ = gr (𝟙 Y') z (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c) hz
            ((j.appLE (U b ⊓ U c) (j ⁻¹ᵁ U b ⊓ j ⁻¹ᵁ U c) (by rw [j.preimage_inf])).hom
              ((π.app (L.opens b ⊓ L.opens c)).hom (transUnit L b c).val) *
            rs Y' inf_le_right (t c)) := by
          rw [map_mul, h3, h2, ht _ (𝟙 Y') z c hz.2]
  have c₂ : ∀ b, IsUnit (t b) := fun b ↦ isUnit_of_gr fun z hz ↦ by
    rw [ht _ (𝟙 Y') z b hz]
    refine ((inv_ne_zero ha').isUnit.map _).mul
      (hσ _ ((𝟙 Y' ≫ j) ≫ π) z b hz ?_)
    have w : ((𝟙 Y' ≫ j) ≫ π) ≫ f = (q ≫ ξ) ≫ Spec.map (CommRingCat.ofHom g) := by
      rw [Category.id_comp, Category.assoc, hw, ← Category.assoc, hK.w]
    refine (congrArg (fun m : Y' ⟶ Spec (CommRingCat.of R) ↦ (m z).asIdeal) w).trans ?_
    show Ideal.comap g (Ideal.comap (algebraMap V K) (q z).asIdeal) = ⊥
    rw [Ideal.eq_bot_of_prime (q z).asIdeal,
      Ideal.comap_bot_of_injective _ (IsFractionRing.injective V K),
      Ideal.comap_bot_of_injective _ hg]
  let u : Γ(Spec (CommRingCat.of V), A) :=
    ((Spec.map (CommRingCat.ofHom g)).app ((L.pull e).opens i₀)).hom (ρ i₀).val
  have c₃ : (ξ.appLE A (ξ ⁻¹ᵁ A) le_rfl).hom u =
      (eK.appLE (j ⁻¹ᵁ U i₀) (ξ ⁻¹ᵁ A) hA').hom (t i₀) := gr_ext fun z hz ↦ by
    have hm : ((𝟙 (Spec (CommRingCat.of K)) ≫ ξ) ≫ Spec.map (CommRingCat.ofHom g)) z ∈
        (L.pull e).opens i₀ := hz
    rw [gr_appLE, gr_app, gr_appLE, ht _ (𝟙 _ ≫ eK) z i₀ (hA' hz)]
    have w : (((𝟙 (Spec (CommRingCat.of K)) ≫ eK) ≫ j) ≫ π) =
        ((𝟙 (Spec (CommRingCat.of K)) ≫ ξ) ≫ Spec.map (CommRingCat.ofHom g)) ≫ e := by
      simp only [Category.id_comp, Category.assoc]
      rw [← Category.assoc, h₁, Category.assoc, he']
    rw [gr_congr w z (L.opens i₀), hρ _ ((𝟙 _ ≫ ξ) ≫ Spec.map (CommRingCat.ofHom g)) z i₀ hm,
      cstS_comp, cstS_comp, Category.assoc (𝟙 _) eK q, h₂, Category.comp_id, ← mul_assoc,
      (mul_comm _ _).trans (hinv _ (𝟙 _) z), one_mul]
  have c₄ : IsUnit u := (ρ i₀).isUnit.map _
  have c₅ : IsLocalRing.closedPoint V ∈ A := h₀
  obtain ⟨s, ⟨hsu, -, hsr⟩, -⟩ := DvrExt.existsUnique_isUnit_appLE_eq hK hs
    (U := U) (g := fun a b ↦ (π.app (L.opens a ⊓ L.opens b)).hom (transUnit L a b).val)
    (W := fun k ↦ j ⁻¹ᵁ U k) (fun _ ↦ rfl) (fun x ↦ exists_chart L (π x))
    (fun a b ↦ (transUnit L a b).isUnit.map _) (r := t) c₁ c₂ he h₁ (a₀ := i₀) (A := A) c₅ hA
    (A' := ξ ⁻¹ᵁ A) rfl hA' c₄ c₃
  have key : (π.app (L.opens i)).hom (σ.f i) = cst p (U i) (g a) * s i :=
    ext_generic_dvr hK (W := U i) fun z hz ↦ by
      have e₁ : gr j z (U i) hz (s i) =
          cstS q z (algebraMap V K (g a))⁻¹ *
            gr (j ≫ π) z (L.opens i) hz (σ.f i) := by
        have h1 := congrArg (gr (𝟙 Y') z (j ⁻¹ᵁ U i) hz) (hsr i)
        rw [gr_appLE, gr_id_comp] at h1
        have h2 := h1.trans (ht _ (𝟙 Y') z i hz)
        rw [cstS_id_comp] at h2
        exact h2.trans (congrArg _ (gr_congr (show (𝟙 Y' ≫ j) ≫ π = j ≫ π by simp) z
          (L.opens i) hz (σ.f i)))
      rw [map_mul, gr_cst, e₁, show j ≫ p = q ≫ ξ from hK.w, cstS_comp, ← mul_assoc, hinv,
        one_mul, gr_app]
  refine ⟨gr (𝟙 Y) y (U i) hy (s i), (hsu i).map _, ?_⟩
  have h1 := congrArg (gr (𝟙 Y) y (U i) hy) key
  rw [gr_app, gr_id_comp, map_mul, gr_cst, cstS_id_comp] at h1
  rw [h1, ← cstS_comp g p y a, ← hw]

/-- **Dedekind-base rigidified line-bundle triviality:** over a Dedekind domain `R`, if
`f : X ⟶ Spec R` is smooth, proper, and geometrically integral with section `e : Spec R ⟶ X`,
and `j : R →+* k` is an injective ring map into a field `k` with pullback `X_k ⟶ X`, then any
line bundle `L` on `X` admitting frames on `e` and on `X_k` admits a frame on `X`. -/
theorem hasFrame_of_generic_fibre {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    (j : R →+* k) (hj : Function.Injective j) {X Y : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsProper f] [GeometricallyIntegral f] (e : Spec (CommRingCat.of R) ⟶ X)
    (he : e ≫ f = 𝟙 _) (π : Y ⟶ X) (f' : Y ⟶ Spec (CommRingCat.of k))
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom j))) {ι : Type} (L : LineBundle X ι)
    (hρ : HasFrame (L.pull e)) (ht : HasFrame (L.pull π)) : HasFrame L := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace f).mp inferInstance
  have : GeometricallyIntegral f' := MorphismProperty.of_isPullback H ‹_›
  have : IsProper f' := MorphismProperty.of_isPullback H ‹_›
  have hf'_iso : IsIso f'.appTop := isIso_appTop_of_field f'
  have hs : Function.Surjective f'.appTop.hom := (ConcreteCategory.bijective_of_isIso f'.appTop).2
  have hef : ∀ v, f (e v) = v := fun v ↦ congrArg (fun m : Spec (CommRingCat.of R) ⟶ _ ↦ m v) he
  have lift : ∀ x : X, (f x).asIdeal = ⊥ → ∃ y, π y = x := fun x hx ↦ by
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback H x (⊥ : PrimeSpectrum k)
      (PrimeSpectrum.ext (hx.trans (Ideal.comap_bot_of_injective j hj).symm))
    exact ⟨y, hy⟩
  let ξ : Spec (CommRingCat.of R) := (⊥ : PrimeSpectrum R)
  have hξ : (f (e ξ)).asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal (hef ξ)
  have : Nonempty Y := ⟨(lift _ hξ).choose⟩
  have hflat : j.Flat := by
    let _ := j.toAlgebra
    have : FaithfulSMul R k := (faithfulSMul_iff_algebraMap_injective R k).2 hj
    exact inferInstanceAs (Module.Flat R k)
  obtain ⟨σ, hσ⟩ := exists_sec_isUnit j hflat f π f' H hs L ht
  have hσ₁ : ∀ x i (hi : x ∈ L.opens i), (f x).asIdeal = ⊥ →
      IsUnit (gr (𝟙 X) x (L.opens i) hi (σ.f i)) := fun x i hi hx ↦ by
    obtain ⟨y, rfl⟩ := lift x hx
    have := hσ y i hi
    rwa [gr_stalkMap π y (L.opens i) hi, isUnit_map_iff] at this
  have hσ₂ : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (i : ι) (hi : r z ∈ L.opens i),
      (f (r z)).asIdeal = ⊥ → IsUnit (gr r z (L.opens i) hi (σ.f i)) := fun Z r z i hi hz ↦ by
    rw [gr_stalkMap r z (L.opens i) hi]
    exact (hσ₁ _ i hi hz).map _
  obtain ⟨ρ, hρ_u⟩ := (hasFrame_iff_exists_unitSec (L.pull e)).1 hρ
  obtain ⟨c, hc⟩ := exists_ratio σ e hρ_u
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2 c
  have hc' : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of R)) (z : Z) (i : ι)
      (hi : e (r z) ∈ L.opens i),
      gr (r ≫ e) z (L.opens i) hi (σ.f i) =
        cstS r z a * gr r z ((L.pull e).opens i) hi (ρ i).val := fun Z r z i hi ↦ hc Z r z i hi
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := exists_chart L (e ξ)
    have h := hσ₂ _ (𝟙 _ ≫ e) ξ i hi hξ
    rw [hc' _ (𝟙 _) ξ i hi, map_zero, zero_mul] at h
    exact not_isUnit_zero h
  have dvd : ∀ i x (hx : (𝟙 X : X ⟶ X) x ∈ L.opens i),
      cstS f x a ∣ gr (𝟙 X) x (L.opens i) hx (σ.f i) ∧
        gr (𝟙 X) x (L.opens i) hx (σ.f i) ∣ cstS f x a := by
    intro i x hx
    by_cases h0 : (f x).asIdeal = ⊥
    · refine ⟨IsUnit.dvd ?_, (hσ₁ x i hx h0).dvd⟩
      obtain ⟨y, rfl⟩ := lift x h0
      have h : IsUnit (cstS (π ≫ f) y a) := by
        rw [H.w, cstS_comp]
        exact ((map_ne_zero_iff j hj).2 ha).isUnit.map _
      change IsUnit (gr (π ≫ f) y ⊤ trivial _) at h
      rw [← gr_app π f y ⊤ trivial, gr_stalkMap π y (f ⁻¹ᵁ ⊤) trivial, isUnit_map_iff] at h
      exact h
    · let V := Localization.AtPrime (f x).asIdeal
      have : IsDiscreteValuationRing V :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h0 V
      have hg : Function.Injective (algebraMap R V) :=
        IsLocalization.injective V (f x).asIdeal.primeCompl_le_nonZeroDivisors
      have H' := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap R V)))
      have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R V))) :=
        Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
      obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback H' x (IsLocalRing.closedPoint V)
        (PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := (f x).asIdeal)).symm)
      let πV := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R V)))
      have hy' : πV y ∈ L.opens i := hy.symm ▸ hx
      obtain ⟨u, hu, h⟩ := exists_unit_dvr (algebraMap R V) hg f πV _ H'.w e
        (H'.lift (Spec.map (CommRingCat.ofHom (algebraMap R V)) ≫ e) (𝟙 _)
          (by rw [Category.assoc, he]; simp))
        (H'.lift_snd _ _ _) (H'.lift_fst _ _ _) L σ ha hc' hσ₂ y i hy'
      have h' : (πV.stalkMap y).hom (gr (𝟙 X) (πV y) (L.opens i) hy' (σ.f i)) =
          (πV.stalkMap y).hom (cstS f (πV y) a) * u := by
        rw [← gr_stalkMap πV y (L.opens i) hy', h]
        congr 1
        change gr (πV ≫ f) y ⊤ trivial _ = _
        rw [← gr_app πV f y ⊤ trivial, gr_stalkMap πV y (f ⁻¹ᵁ ⊤) trivial]
        rfl
      have d₁ : cstS f (πV y) a ∣ gr (𝟙 X) (πV y) (L.opens i) hy' (σ.f i) :=
        dvd_descend πV y (Dvd.intro _ h'.symm)
      have d₂ : gr (𝟙 X) (πV y) (L.opens i) hy' (σ.f i) ∣ cstS f (πV y) a :=
        dvd_descend πV y ((dvd_of_eq h').trans (hu.mul_right_dvd.2 dvd_rfl))
      have tr : ∀ (x' : X) (hx' : x' ∈ L.opens i), x' = x →
          (cstS f x' a ∣ gr (𝟙 X) x' (L.opens i) hx' (σ.f i) ∧
            gr (𝟙 X) x' (L.opens i) hx' (σ.f i) ∣ cstS f x' a) →
          (cstS f x a ∣ gr (𝟙 X) x (L.opens i) hx (σ.f i) ∧
            gr (𝟙 X) x (L.opens i) hx (σ.f i) ∣ cstS f x a) := by
        rintro _ _ rfl h; exact h
      exact tr (πV y) hy' hy ⟨d₁, d₂⟩
  obtain ⟨s, hs'⟩ := exists_div_sec f ha σ fun i x hx ↦ (dvd i x hx).1
  rw [hasFrame_iff_exists_unitSec]
  have hu : ∀ i, IsUnit (s.f i) := fun i ↦ isUnit_of_gr fun x hx ↦ by
    obtain ⟨w, hw⟩ := (dvd i x hx).2
    rw [hs' i, map_mul, gr_cst, Category.id_comp, mul_assoc] at hw
    have h1 := cst_regular f x ha ((mul_one _).trans hw)
    exact IsUnit.of_mul_eq_one w h1.symm
  exact ⟨fun i ↦ (hu i).unit, s.compat⟩

end Uniqueness

end DedekindUniq

/-- **Field-extension triviality descent:** for a proper, geometrically integral morphism
`f : X ⟶ Spec k` over a field `k` and any field extension `β : k →+* k'`, a line bundle trivial
after base change to `k'` is trivial over `k`. -/
theorem hasFrame_of_field_extension {k k' : Type} [Field k] [Field k'] (β : k →+* k')
    {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] [GeometricallyIntegral f]
    (π : X' ⟶ X) (p : X' ⟶ Spec (CommRingCat.of k'))
    (H : IsPullback π p f (Spec.map (CommRingCat.ofHom β))) {ι : Type} (L : LineBundle X ι)
    (ht : HasFrame (L.pull π)) : HasFrame L :=
  DedekindUniq.hasFrame_of_field_extension β f π p H L ht

/-- **Dedekind-base rigidified line-bundle triviality:** over a Dedekind domain `R`, if
`f : X ⟶ Spec R` is smooth, proper, and geometrically integral with section `e : Spec R ⟶ X`,
and `j : R →+* k` is an injective ring map into a field `k` with pullback `X_k ⟶ X`, then any
line bundle `L` trivial along `e` and on `X_k` is trivial on `X`. -/
theorem hasFrame_of_generic_fibre {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    (j : R →+* k) (hj : Function.Injective j) {X Y : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsProper f] [GeometricallyIntegral f] (e : Spec (CommRingCat.of R) ⟶ X)
    (he : e ≫ f = 𝟙 _) (π : Y ⟶ X) (f' : Y ⟶ Spec (CommRingCat.of k))
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom j))) {ι : Type} (L : LineBundle X ι)
    (hρ : HasFrame (L.pull e)) (ht : HasFrame (L.pull π)) : HasFrame L :=
  DedekindUniq.hasFrame_of_generic_fibre j hj f e he π f' H L hρ ht

end New.CubePerf

namespace New.Pic

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry New.CubePerf

private lemma picClass_eq_zero_of_hasFrame {X : Scheme.{0}} {ι : Type} {L : LineBundle X ι}
    (h : HasFrame L) : L.picClass = 0 := by
  obtain ⟨u, hu⟩ := h
  have h1 : (LineBundle.one : LineBundle X Unit).IsFrame 1 := by
    simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
  rw [← LineBundle.picClass_one]
  exact LineBundle.picClass_eq_iff.2 ⟨_, hu.mul h1.inv⟩

/-- **Field-extension descent for `New.Pic`:** for a proper, geometrically integral morphism
`f : X ⟶ Spec k` over a field `k` and any field extension `β : k →+* k'`, `Pic.pull π` is
injective on `Pic X`. -/
theorem eq_zero_of_pull_field_eq_zero {k k' : Type} [Field k] [Field k'] (β : k →+* k')
    {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] [GeometricallyIntegral f]
    {π : X' ⟶ X} {p : X' ⟶ Spec (CommRingCat.of k')}
    (H : IsPullback π p f (Spec.map (CommRingCat.ofHom β))) {c : Pic X} (hc : c.pull π = 0) :
    c = 0 := by
  obtain ⟨ι, L, rfl⟩ := c.exists_picClass_eq
  exact picClass_eq_zero_of_hasFrame
    (hasFrame_of_field_extension β f π p H L
      (LineBundle.exists_isFrame_of_picClass_eq_zero (by simpa [Pic.pull_picClass] using hc)))

/-- **Dedekind-base rigidified Picard uniqueness:** over a Dedekind domain `R`, if `f : X ⟶ Spec R`
is smooth, proper, and geometrically integral with section `e : Spec R ⟶ X`, and `j : R →+* k` is
an injective ring map into a field `k` with pullback `π : Y ⟶ X`, then any class `c : Pic X`
vanishing along `e` and on `Y` is zero. -/
theorem eq_zero_of_pull_generic_eq_zero_of_pull_section_eq_zero {R k : Type} [CommRing R]
    [IsDedekindDomain R] [Field k] (j : R →+* k) (hj : Function.Injective j) {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f] [GeometricallyIntegral f]
    {e : Spec (CommRingCat.of R) ⟶ X} (he : e ≫ f = 𝟙 _) {π : Y ⟶ X}
    {f' : Y ⟶ Spec (CommRingCat.of k)} (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom j)))
    {c : Pic X} (h_sec : c.pull e = 0) (h_fib : c.pull π = 0) : c = 0 := by
  obtain ⟨ι, L, rfl⟩ := c.exists_picClass_eq
  exact picClass_eq_zero_of_hasFrame
    (hasFrame_of_generic_fibre j hj f e he π f' H L
      (LineBundle.exists_isFrame_of_picClass_eq_zero (by simpa [Pic.pull_picClass] using h_sec))
      (LineBundle.exists_isFrame_of_picClass_eq_zero (by simpa [Pic.pull_picClass] using h_fib)))

/-- **Rigidified Picard uniqueness on any abelian scheme over a Dedekind domain** (including
`A ⊗ A` and `(A ⊗ A) ⊗ A` via `isAbelianScheme_tensor`): if `c : Pic A.left` vanishes on the zero
section `0 : 𝟙_ (Over (Spec R)) ⟶ A` and on the fibre over an injective field map `j : R →+* k`
(for instance `𝓞 K ↪ ℂ`), then `c = 0`. -/
theorem eq_zero_of_pull_abelian_fibre_eq_zero {R k : Type} [CommRing R] [IsDedekindDomain R]
    [Field k] (j : R →+* k) (hj : Function.Injective j) (A : Over (Spec (CommRingCat.of R)))
    [IsAbelianScheme A] {Y : Scheme.{0}} {π : Y ⟶ A.left} {f' : Y ⟶ Spec (CommRingCat.of k)}
    (H : IsPullback π f' A.hom (Spec.map (CommRingCat.ofHom j))) {c : Pic A.left}
    (h_zero : c.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A).left = 0)
    (h_fib : c.pull π = 0) : c = 0 := by
  have : GeometricallyIntegral A.hom := IsAbelianScheme.geometricallyIntegral A
  exact eq_zero_of_pull_generic_eq_zero_of_pull_section_eq_zero j hj A.hom
    (Over.w (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)) H h_zero h_fib

/-- **Dedekind-base Cube Law from fibre Cube Law:** over a Dedekind domain `R` with an injective
ring map `j : R →+* k` into a field `k` (such as `𝓞 K ↪ ℂ` or `𝓞 K ↪ K`), for any abelian scheme
`A` over `Spec R` and any class `c : Pic A.left`, if the pullback of `c` to the `k`-fibre
`(Over.pullback (Spec.map (CommRingCat.ofHom j))).obj A` satisfies `Pic.CubeLaw`, then `c`
satisfies `Pic.CubeLaw` over `Spec R`. -/
theorem CubeLaw.of_pull_fibre {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    (j : R →+* k) (hj : Function.Injective j) {A : Over (Spec (CommRingCat.of R))}
    [IsAbelianScheme A] {c : Pic A.left}
    (h_fib : Pic.CubeLaw (A := (Over.pullback (Spec.map (CommRingCat.ofHom j))).obj A)
      (c.pull ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom j))).counit.app A).left)) :
    c.CubeLaw := by
  let b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom j)
  let P : Over (Spec (CommRingCat.of R)) := (A ⊗ A) ⊗ A
  let x : P ⟶ A := fst (A ⊗ A) A ≫ fst A A
  let y : P ⟶ A := fst (A ⊗ A) A ≫ snd A A
  let z : P ⟶ A := snd (A ⊗ A) A
  let diff {T : Over (Spec (CommRingCat.of R))} (u v w : T ⟶ A) : Pic T.left :=
    c.atPoint (u + v + w) + c.atPoint u + c.atPoint v + c.atPoint w -
      (c.atPoint (u + v) + c.atPoint (u + w) + c.atPoint (v + w) + c.atPoint 0)
  have pull_diff : ∀ {T X : Over (Spec (CommRingCat.of R))} (u v w : T ⟶ A) (p : X ⟶ T),
      (diff u v w).pull p.left = diff (p ≫ u) (p ≫ v) (p ≫ w) := fun u v w p ↦ by
    simp only [diff, Pic.atPoint, map_sub, map_add, ← Pic.pull_comp, ← Over.comp_left,
      comp_add, comp_zero]
  let uCube : Pic P.left := diff x y z
  have h_zero : uCube.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ P).left = 0 := by
    rw [pull_diff]
    simp only [diff, AddMonObj.zero_comp, add_zero, sub_self]
  have h_pb_zero : uCube.pull ((Over.mapPullbackAdj b).counit.app P).left = 0 := by
    let X := (Over.pullback b).obj P
    let t : (Over.map b).obj X ⟶ P := (Over.mapPullbackAdj b).counit.app P
    let g := Variety.isGroupBaseChange_counit (O := ℤ) (A := A) b
    let f (v : P ⟶ A) : X ⟶ (Over.pullback b).obj A := g.pointEquiv.symm (t ≫ v)
    have atp (v : (Over.map b).obj X ⟶ A) :
        Pic.atPoint (A := (Over.pullback (Spec.map (CommRingCat.ofHom j))).obj A)
          (c.pull ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom j))).counit.app A).left)
          (g.pointEquiv.symm v) = c.atPoint v := by
      rw [Pic.atPoint, ← Pic.pull_comp]
      exact congrArg (fun p ↦ c.pull p)
        (congrArg CommaMorphism.left (g.pointEquiv.apply_symm_apply v))
    change (diff x y z).pull t.left = 0
    rw [pull_diff, sub_eq_zero]
    have law := h_fib (f x) (f y) (f z)
    simp only [f, ← map_add, ← g.pointEquiv.symm.map_zero, atp] at law
    exact law
  have h_uCube : uCube = 0 :=
    eq_zero_of_pull_abelian_fibre_eq_zero j hj P (IsPullback.of_hasPullback P.hom b) h_zero h_pb_zero
  intro T u v w
  apply sub_eq_zero.mp
  change diff u v w = 0
  have hpull : uCube.pull (lift (lift u v) w).left = diff u v w := by
    dsimp only [uCube]
    rw [pull_diff]
    simp only [x, y, z, lift_fst_assoc, lift_fst, lift_snd]
  rw [← hpull, h_uCube, map_zero]

/-- **Dedekind-base Parallelogram Law from fibre Cube Law and symmetry:** if `c : Pic A.left` is
symmetric on an abelian scheme `A` over a Dedekind domain `R` and its pullback to the fibre over an
injective field map `j : R →+* k` satisfies `Pic.CubeLaw`, then `c` satisfies `Pic.ParallelogramLaw`
over `Spec R`. -/
theorem ParallelogramLaw.of_pull_fibre_cubeLaw {R k : Type} [CommRing R] [IsDedekindDomain R]
    [Field k] (j : R →+* k) (hj : Function.Injective j) {A : Over (Spec (CommRingCat.of R))}
    [IsAbelianScheme A] {c : Pic A.left} (hsym : c.IsSymmetric)
    (h_fib : Pic.CubeLaw (A := (Over.pullback (Spec.map (CommRingCat.ofHom j))).obj A)
      (c.pull ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom j))).counit.app A).left)) :
    c.ParallelogramLaw :=
  ParallelogramLaw.of_cubeLaw_of_isSymmetric (CubeLaw.of_pull_fibre j hj h_fib) hsym

end New.Pic
