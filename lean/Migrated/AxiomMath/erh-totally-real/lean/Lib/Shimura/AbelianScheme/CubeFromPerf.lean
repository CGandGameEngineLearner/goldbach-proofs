import Lib.Shimura.AbelianScheme.CubeSmallExt
import Lib.Shimura.AbelianScheme.CubeLaw

/-!
# Theorem of the Cube from `PerfAll` and `GlobalFns`

Ports `fibTriv_clopen`, `triv_of_local`, `triv_of_faces`, and `theoremOfTheCube_of_perfAll`
natively onto `New.LineBundle`, `New.Pic`, and `New.IsAbelianScheme`.

## Main definitions and results

* `New.CubePerf.PerfAll`: existence of `Perf f L` for every smooth proper `f : Y ⟶ Spec R` and
  every `New.LineBundle Y ι`.
* `New.CubePerf.triv_of_faces`: any line bundle on `A ⊗ (A ⊗ A)` trivial on the three faces
  `{x_i = 0}` is trivial.
* `New.CubePerf.theoremOfTheCube_of_perfAll`: derives `∀ S, New.TheoremOfTheCube S` from
  `PerfAll` and `GlobalFns`.

## Next consumer

Consumed by `CubeGlobalFns.lean` + `CubeNoetherianPerf.lean` + `CubeSpreading.lean` → `CubeLaw.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry TopologicalSpace

namespace New.CubePerf

/-- Existence of a universal 2-step finite free matrix complex `Perf f L` for every smooth proper
scheme over an affine base and every line bundle. -/
def PerfAll : Prop :=
  ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsProper f] {ι : Type} (L : LineBundle Y ι), Nonempty (Perf f L)

/-! ## Fibre-trivial and locally trivial loci -/

section Fibres

variable {X Y T : Scheme.{0}} {ι : Type}

/-- The set of points `t ∈ T` over which `L` is trivial on some field fibre through `t`. -/
def fibTriv (L : LineBundle Y ι) (p : Y ⟶ T) : Set T :=
  {t : T | ∃ (K : Type) (_ : Field K) (g : Spec (CommRingCat.of K) ⟶ T) (Z : Scheme.{0})
    (π : Z ⟶ Y) (f' : Z ⟶ Spec (CommRingCat.of K)),
    t ∈ Set.range g ∧ IsPullback π f' p g ∧ HasFrame (L.pull π)}

/-- The set of points `t ∈ T` admitting an open neighbourhood `U ∋ t` over which `L` is trivial. -/
def locTriv (L : LineBundle Y ι) (p : Y ⟶ T) : Set T :=
  {t : T | ∃ U : T.Opens, t ∈ U ∧ HasFrame (L.pull (p ⁻¹ᵁ U).ι)}

private lemma isOpen_locTriv (L : LineBundle Y ι) (p : Y ⟶ T) : IsOpen (locTriv L p) := by
  refine isOpen_iff_forall_mem_open.2 fun t ⟨U, htU, hU⟩ ↦
    ⟨U, fun s hs ↦ ⟨U, hs, hU⟩, U.isOpen, htU⟩

private lemma hasFrame_comp' {A B C : Scheme.{0}} {L : LineBundle C ι} {f : B ⟶ C}
    (h : A ⟶ B) {k : A ⟶ C} (hk : h ≫ f = k) (ht : HasFrame (L.pull f)) :
    HasFrame (L.pull k) := by
  subst hk
  obtain ⟨u, hu⟩ := ht
  exact ⟨fun i ↦ (u i).pull h, ⟨fun i ↦ (hu.1.1 i).pull h, fun i j R x hi hj ↦
    hu.1.2 i j R (x ≫ h) hi hj⟩, fun i R x hi ↦ hu.2 i R (x ≫ h) hi⟩

private lemma hasFrame_pull_pull' {A B C : Scheme.{0}} {L : LineBundle C ι}
    (f : B ⟶ C) (h : A ⟶ B) :
    HasFrame ((L.pull f).pull h) ↔ HasFrame (L.pull (h ≫ f)) := by
  constructor <;> rintro ⟨u, hu⟩ <;> refine ⟨u, ⟨fun i ↦ ?_, fun i j R x hi hj ↦ ?_⟩, fun i R x hi ↦ ?_⟩
  · simpa only [LineBundle.pull_opens, Scheme.Hom.comp_preimage] using hu.1.1 i
  · exact hu.1.2 i j R x (by simpa only [LineBundle.pull_opens, Scheme.Hom.comp_preimage] using hi)
      (by simpa only [LineBundle.pull_opens, Scheme.Hom.comp_preimage] using hj)
  · exact hu.2 i R x (by simpa only [LineBundle.pull_opens, Scheme.Hom.comp_preimage] using hi)
  · simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hu.1.1 i
  · exact hu.1.2 i j R x (by simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hi)
      (by simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hj)
  · exact hu.2 i R x (by simpa only [LineBundle.pull_opens, ← Scheme.Hom.comp_preimage] using hi)

private lemma locTriv_subset (L : LineBundle Y ι) (p : Y ⟶ T) :
    locTriv L p ⊆ fibTriv L p := by
  rintro t ⟨U, htU, hU⟩
  let g := T.fromSpecResidueField t
  have hg : Set.range g ⊆ Set.range U.ι := by
    rw [Scheme.range_fromSpecResidueField, U.range_ι]
    exact Set.singleton_subset_iff.2 htU
  let l := IsOpenImmersion.lift U.ι g hg
  have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g hg
  have hp := IsPullback.of_hasPullback p g
  have hsub : Set.range (pullback.fst p g) ⊆ Set.range (p ⁻¹ᵁ U).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change p (pullback.fst p g z) ∈ U
    have h1 : p (pullback.fst p g z) = g (pullback.snd p g z) :=
      congrArg (fun m : pullback p g ⟶ T ↦ m z) pullback.condition
    have h2 : g (pullback.snd p g z) = U.ι (l (pullback.snd p g z)) :=
      (congrArg (fun m : Spec (T.residueField t) ⟶ T ↦ m (pullback.snd p g z)) hl).symm
    rw [h1, h2]
    exact (l (pullback.snd p g z)).2
  refine ⟨T.residueField t, inferInstance, g, _, _, _, ?_, hp,
    hasFrame_comp' (IsOpenImmersion.lift (p ⁻¹ᵁ U).ι (pullback.fst p g) hsub)
      (IsOpenImmersion.lift_fac _ _ hsub) hU⟩
  rw [Scheme.range_fromSpecResidueField]
  rfl

private lemma mem_fibTriv_iff {L : LineBundle Y ι} {p : Y ⟶ T} {R : Type} [CommRing R]
    {j : Spec (CommRingCat.of R) ⟶ T} [IsOpenImmersion j] {W : Scheme.{0}} {q : W ⟶ Y}
    {f : W ⟶ Spec (CommRingCat.of R)} (H : IsPullback q f p j) (x : PrimeSpectrum R) :
    j x ∈ fibTriv L p ↔
      ∃ (F : Type) (_ : Field F) (g : R →+* F) (Z : Scheme.{0}) (π : Z ⟶ W)
        (f' : Z ⟶ Spec (CommRingCat.of F)),
        RingHom.ker g = x.asIdeal ∧
        IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) ∧
        HasFrame ((L.pull q).pull π) := by
  constructor
  · rintro ⟨F, _, gT, Z, πY, f', ⟨z, hz⟩, hp, ht⟩
    have hrg : Set.range gT ⊆ Set.range j := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w z, hz]
      exact Set.mem_range_self x
    let gS : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of R) := IsOpenImmersion.lift j gT hrg
    have hgS : gS ≫ j = gT := IsOpenImmersion.lift_fac j gT hrg
    let g : R →+* F := (Spec.preimage gS).hom
    have hgm : Spec.map (CommRingCat.ofHom g) = gS := Spec.map_preimage gS
    have hker : RingHom.ker g = x.asIdeal := by
      have hx : gS z = x := j.isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hgS, hz])
      rw [← hx, ← hgm]
      have hz0 : z = (⊥ : PrimeSpectrum F) := Subsingleton.elim _ _
      rw [hz0]
      ext r
      change r ∈ RingHom.ker g ↔ g r ∈ (⊥ : Ideal F)
      simp
    let πW : Z ⟶ W := H.lift πY (f' ≫ gS) (by rw [Category.assoc, hgS, hp.w])
    have hπW : πW ≫ q = πY := H.lift_fst _ _ _
    have hfW : πW ≫ f = f' ≫ Spec.map (CommRingCat.ofHom g) := by
      rw [hgm]; exact H.lift_snd _ _ _
    have hpb : IsPullback πW f' f (Spec.map (CommRingCat.ofHom g)) :=
      IsPullback.of_right (by rw [hπW, hgm, hgS]; exact hp) hfW H
    refine ⟨F, inferInstance, g, Z, πW, f', hker, hpb, ?_⟩
    rw [hasFrame_pull_pull', hπW]
    exact ht
  · rintro ⟨F, _, g, Z, π, f', hker, hp, ht⟩
    have hgx : Spec.map (CommRingCat.ofHom g) (⊥ : PrimeSpectrum F) = x := by
      apply PrimeSpectrum.ext
      ext r
      change g r ∈ (⊥ : Ideal F) ↔ r ∈ x.asIdeal
      rw [← hker]
      simp
    refine ⟨F, inferInstance, Spec.map (CommRingCat.ofHom g) ≫ j, Z, π ≫ q, f',
      ⟨(⊥ : PrimeSpectrum F), by
        change j (Spec.map (CommRingCat.ofHom g) (⊥ : PrimeSpectrum F)) = j x; rw [hgx]⟩,
      hp.paste_horiz H, ?_⟩
    exact (hasFrame_pull_pull' q π).1 ht

/-- If on every affine chart `Spec R ⟶ T`, the fibre-trivial locus is closed and every
fibre-trivial point has a trivializing basic open `D(r)`, then `fibTriv L p` is clopen and
contained in `locTriv L p`. -/
theorem fibTriv_clopen (L : LineBundle Y ι) (p : Y ⟶ T)
    (h : ∀ (R : Type) [CommRing R] (j : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion j],
      ∃ (W : Scheme.{0}) (q : W ⟶ Y) (f : W ⟶ Spec (CommRingCat.of R)),
        IsPullback q f p j ∧
        IsClosed {x : PrimeSpectrum R |
          ∃ (F : Type) (_ : Field F) (g : R →+* F) (Z : Scheme.{0}) (π : Z ⟶ W)
            (f' : Z ⟶ Spec (CommRingCat.of F)),
            RingHom.ker g = x.asIdeal ∧
            IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) ∧
            HasFrame ((L.pull q).pull π)} ∧
        ∀ (F : Type) [Field F] (g : R →+* F) (Z : Scheme.{0}) (π : Z ⟶ W)
          (f' : Z ⟶ Spec (CommRingCat.of F)),
          IsPullback π f' f (Spec.map (CommRingCat.ofHom g)) →
          HasFrame ((L.pull q).pull π) →
          ∃ r : R, g r ≠ 0 ∧
            HasFrame ((L.pull q).pull (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι)) :
    fibTriv L p ⊆ locTriv L p ∧ IsClosed (fibTriv L p) := by
  have chart : ∀ t : T, ∃ (R : Type) (_ : CommRing R)
      (j : Spec (CommRingCat.of R) ⟶ T) (_ : IsOpenImmersion j)
      (x : PrimeSpectrum R), j x = t := fun t ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, ht, -⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
    obtain ⟨x, hx⟩ := hU.range_fromSpec.ge ht
    exact ⟨Γ(T, U), inferInstance, hU.fromSpec, hU.isOpenImmersion_fromSpec, x, hx⟩
  constructor
  · intro t ht
    obtain ⟨R, _, j, _, x, rfl⟩ := chart t
    obtain ⟨W, q, f, H, -, ho⟩ := h R j
    obtain ⟨F, _, g, Z, π, f', hk, hp, ht⟩ := (mem_fibTriv_iff H x).1 ht
    obtain ⟨r, hr, hT⟩ := ho F g Z π f' hp ht
    rw [hasFrame_pull_pull'] at hT
    have : IsOpenImmersion q := MorphismProperty.of_isPullback H.flip ‹_›
    refine ⟨j ''ᵁ (PrimeSpectrum.basicOpen r), ⟨x, ?_, rfl⟩, ?_⟩
    · show r ∉ x.asIdeal
      rw [← hk]
      exact hr
    · exact hasFrame_comp' (IsOpenImmersion.lift ((f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι ≫ q)
        (p ⁻¹ᵁ (j ''ᵁ (PrimeSpectrum.basicOpen r))).ι (by
          rintro _ ⟨y, rfl⟩
          obtain ⟨x', hx', e⟩ := y.2
          obtain ⟨w, h₁, h₂⟩ := Scheme.exists_preimage_of_isPullback H y.1 x' e.symm
          exact ⟨⟨w, (congrArg (· ∈ PrimeSpectrum.basicOpen r) h₂).mpr hx'⟩, h₁⟩))
        (IsOpenImmersion.lift_fac _ _ _) hT
  · refine ⟨isOpen_iff_forall_mem_open.2 fun t ht ↦ ?_⟩
    obtain ⟨R, _, j, _, x, rfl⟩ := chart t
    obtain ⟨W, q, f, H, hc, -⟩ := h R j
    refine ⟨j '' _, ?_, j.isOpenEmbedding.isOpenMap _ hc.isOpen_compl, x,
      fun hx ↦ ht ((mem_fibTriv_iff H x).2 hx), rfl⟩
    rintro _ ⟨y, hy, rfl⟩ hy'
    exact hy ((mem_fibTriv_iff H y).1 hy')

private lemma ofSection_rs {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U))
    {R : CommRingCat.{0}} {x : Spec R ⟶ X} (hx : LandsIn x V) :
    PointFn.ofSection (rs X h s) R x = PointFn.ofSection s R x :=
  PointFn.ofSection_map s (homOfLE h).op hx

set_option backward.isDefEq.respectTransparency false in
/-- **Gluing a locally trivial line bundle trivial along a section:** if `p : Y ⟶ T` has a
section `e : T ⟶ Y` (`e ≫ p = 𝟙 T`) along which `L` is trivial, `L` is locally trivial over `T`,
and `(p.app V).hom` is surjective for every open `V ⊆ T`, then `L` is globally trivial on `Y`. -/
theorem hasFrame_of_local (L : LineBundle Y ι) (p : Y ⟶ T) (e : T ⟶ Y) (he : e ≫ p = 𝟙 T)
    (he_triv : HasFrame (L.pull e))
    (hsurj : ∀ V : T.Opens, Function.Surjective (p.app V).hom)
    (hloc : ∀ t : T, t ∈ locTriv L p) : HasFrame L := by
  obtain ⟨v, hv⟩ := (hasFrame_iff_exists_unitSec (L.pull e)).1 he_triv
  choose U htU hU using hloc
  have hcov : ⨆ t : T, U t = ⊤ := eq_top_iff.2 fun t _ ↦ Opens.mem_iSup.2 ⟨t, htU t⟩
  have hunit (t : T) : ∃ u : ∀ i : ι, Γ(Y, p ⁻¹ᵁ U t ⊓ L.opens i)ˣ,
      (∀ i j, rs Y (inf_le_left : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j) ≤ _) (u i).val =
        rs Y (by
          refine le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
          (transUnit L i j).val *
          rs Y inf_le_right (u j).val) ∧
      (∀ i, (e.appLE (p ⁻¹ᵁ U t ⊓ L.opens i) (U t ⊓ (L.pull e).opens i) (by
        rw [LineBundle.pull_opens, e.preimage_inf, ← Scheme.Hom.comp_preimage, he]; exact le_rfl)).hom (u i).val =
        rs T inf_le_right (v i).val) := by
    obtain ⟨w, hw⟩ := (hasFrame_iff_exists_unitSec (L.pull (p ⁻¹ᵁ U t).ι)).1 (hU t)
    -- Transport `w i` along `iso` from `(p ⁻¹ᵁ U t).ι ⁻¹ᵁ L.opens i` to `p ⁻¹ᵁ U t ⊓ L.opens i`,
    -- then normalize by pulling back `e^* w / v` along `p`.
    let q := (p ⁻¹ᵁ U t).ι
    have himg (i : ι) : q ''ᵁ (q ⁻¹ᵁ L.opens i) = p ⁻¹ᵁ U t ⊓ L.opens i := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    let e_op (i : ι) : Γ(Y, p ⁻¹ᵁ U t ⊓ L.opens i) ≃+* Γ((p ⁻¹ᵁ U t).toScheme, q ⁻¹ᵁ L.opens i) :=
      ((Y.presheaf.mapIso (eqToIso (himg i)).op).trans
        (q.appIso (q ⁻¹ᵁ L.opens i))).commRingCatIsoToRingEquiv
    have hle_q (k : ι) : q ⁻¹ᵁ L.opens k ≤ q ⁻¹ᵁ (p ⁻¹ᵁ U t ⊓ L.opens k) := by
      rw [q.preimage_inf, (p ⁻¹ᵁ U t).ι_preimage_self, top_inf_eq]
    have he_op_eq (k : ι) (a : Γ(Y, p ⁻¹ᵁ U t ⊓ L.opens k)) :
        e_op k a = (q.appLE (p ⁻¹ᵁ U t ⊓ L.opens k) (q ⁻¹ᵁ L.opens k) (hle_q k)).hom a := by
      have h : (Y.presheaf.mapIso (eqToIso (himg k)).op).hom ≫ (q.appIso (q ⁻¹ᵁ L.opens k)).hom =
          q.appLE (p ⁻¹ᵁ U t ⊓ L.opens k) (q ⁻¹ᵁ L.opens k) (hle_q k) := by
        rw [Scheme.Hom.appIso_hom']
        change Y.presheaf.map (homOfLE (himg k).le).op ≫ q.appLE _ _ _ = _
        rw [Scheme.Hom.map_appLE]
      exact congrArg (fun f ↦ f.hom a) h
    let w' (i : ι) : Γ(Y, p ⁻¹ᵁ U t ⊓ L.opens i)ˣ :=
      Units.map (e_op i).symm.toRingHom.toMonoidHom (w i)
    -- Ratio `(e^* w') / v` glues to a unit `c ∈ Γ(T, U t)ˣ`.
    have hcomp_w' : ∀ i j,
        rs Y (inf_le_left : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j) ≤ _) (w' i).val =
          rs Y (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
            (transUnit L i j).val *
            rs Y inf_le_right (w' j).val := by
      intro i j
      -- Test via `ofSection` (every ring-valued point landing in `p ⁻¹ᵁ U t ⊓ L.opens i ⊓ ...`
      -- lifts to `(p ⁻¹ᵁ U t).toScheme`).
      refine eq_of_ofSection_eq fun A x hx ↦ ?_
      have hxU : LandsIn x (p ⁻¹ᵁ U t) := (landsIn_inf.1 (landsIn_inf.1 hx).1).1
      have hsub : Set.range x ⊆ Set.range q := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        exact hxU (Opens.mem_top z)
      let x' : Spec A ⟶ (p ⁻¹ᵁ U t).toScheme := IsOpenImmersion.lift q x hsub
      have hx' : x' ≫ q = x := IsOpenImmersion.lift_fac q x hsub
      have hi : LandsIn x' ((L.pull q).opens i) := by
        rw [LineBundle.pull_opens, landsIn_preimage, hx']
        exact (landsIn_inf.1 (landsIn_inf.1 hx).1).2
      have hj : LandsIn x' ((L.pull q).opens j) := by
        rw [LineBundle.pull_opens, landsIn_preimage, hx']
        exact (landsIn_inf.1 (landsIn_inf.1 hx).2).2
      have h_w' (k : ι) (hk : LandsIn x' ((L.pull q).opens k)) :
          PointFn.ofSection (w' k).val A x = PointFn.ofSection (w k).val A x' := by
        have h1 : PointFn.ofSection
            ((q.appLE (p ⁻¹ᵁ U t ⊓ L.opens k) (q ⁻¹ᵁ L.opens k) (hle_q k)).hom (w' k).val) A x' =
            PointFn.ofSection (w' k).val A (x' ≫ q) :=
          PointFn.ofSection_appLE q (hle_q k) (w' k).val hk
        have h2 : (q.appLE (p ⁻¹ᵁ U t ⊓ L.opens k) (q ⁻¹ᵁ L.opens k) (hle_q k)).hom (w' k).val =
            (w k).val :=
          (he_op_eq k _).symm.trans ((e_op k).apply_symm_apply (w k).val)
        rw [h2, hx'] at h1
        exact h1.symm
      have hval := congrArg (fun s ↦ PointFn.ofSection s A x') (hw i j)
      have htr : PointFn.ofSection (transUnit (L.pull q) i j).val A x' =
          PointFn.ofSection (transUnit L i j).val A x := by
        rw [ofSection_transUnit (L.pull q) i j (landsIn_inf.2 ⟨hi, hj⟩),
          ofSection_transUnit L i j (landsIn_inf.2 ⟨hx' ▸ landsIn_preimage.1 hi,
            hx' ▸ landsIn_preimage.1 hj⟩)]
        simp [LineBundle.pull, hx']
      rw [ofSection_rs _ _ hx, map_mul, Pi.mul_apply, Pi.mul_apply,
        ofSection_rs _ _ hx, ofSection_rs _ _ hx, h_w' i hi, h_w' j hj]
      rw [ofSection_rs _ _ (landsIn_inf.2 ⟨hi, hj⟩),
        map_mul, Pi.mul_apply, Pi.mul_apply,
        ofSection_rs _ _ (landsIn_inf.2 ⟨hi, hj⟩), htr] at hval
      exact hval
    have hle_e (i : ι) : U t ⊓ (L.pull e).opens i ≤ e ⁻¹ᵁ (p ⁻¹ᵁ U t ⊓ L.opens i) := by
      rw [LineBundle.pull_opens, e.preimage_inf, ← Scheme.Hom.comp_preimage, he]; exact le_rfl
    let ratio (i : ι) : Γ(T, U t ⊓ (L.pull e).opens i) :=
      (e.appLE _ _ (hle_e i)).hom (w' i).val * rs T inf_le_right (v i)⁻¹.val
    obtain ⟨c, hc, -⟩ := T.sheaf.existsUnique_gluing' (fun i ↦ U t ⊓ (L.pull e).opens i) (U t)
      (fun _ ↦ homOfLE inf_le_left)
      (by rw [← inf_iSup_eq, (L.pull e).cover]; simp) ratio (fun i j ↦ by
        refine eq_of_ofSection_eq fun A z hz ↦ ?_
        have hzi : LandsIn z (U t ⊓ (L.pull e).opens i) := (landsIn_inf.1 hz).1
        have hzj : LandsIn z (U t ⊓ (L.pull e).opens j) := (landsIn_inf.1 hz).2
        have hze : LandsIn (z ≫ e) ((p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j)) := by
          refine landsIn_inf.2 ⟨landsIn_inf.2 ⟨?_, landsIn_preimage.1 (landsIn_inf.1 hzi).2⟩,
            landsIn_inf.2 ⟨?_, landsIn_preimage.1 (landsIn_inf.1 hzj).2⟩⟩
          · rw [landsIn_preimage, Category.assoc, he, Category.comp_id]
            exact (landsIn_inf.1 hzi).1
          · rw [landsIn_preimage, Category.assoc, he, Category.comp_id]
            exact (landsIn_inf.1 hzj).1
        have h1 := congrArg (fun s ↦ PointFn.ofSection s A (z ≫ e)) (hcomp_w' i j)
        have h2 := congrArg (fun s ↦ PointFn.ofSection s A z) (hv i j)
        have hv_inv (k : ι) (hk : LandsIn z ((L.pull e).opens k)) :
            PointFn.ofSection (v k).val A z * PointFn.ofSection (v k)⁻¹.val A z = 1 := by
          have hm : PointFn.ofSection ((v k).val * (v k)⁻¹.val) A z =
              PointFn.ofSection (1 : Γ(T, (L.pull e).opens k)) A z :=
            congrArg (fun s ↦ PointFn.ofSection s A z)
              (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
          rw [PointFn.ofSection_eq hk, PointFn.ofSection_eq hk, map_mul, map_one] at hm
          simpa only [PointFn.ofSection_eq hk] using hm
        have htr_e : PointFn.ofSection (transUnit (L.pull e) i j).val A z =
            PointFn.ofSection (transUnit L i j).val A (z ≫ e) := by
          rw [ofSection_transUnit (L.pull e) i j
              (landsIn_inf.2 ⟨(landsIn_inf.1 hzi).2, (landsIn_inf.1 hzj).2⟩),
            ofSection_transUnit L i j
              (landsIn_inf.2 ⟨landsIn_preimage.1 (landsIn_inf.1 hzi).2,
                landsIn_preimage.1 (landsIn_inf.1 hzj).2⟩)]
          rfl
        have hzij' : LandsIn z ((L.pull e).opens i ⊓ (L.pull e).opens j) :=
          landsIn_inf.2 ⟨(landsIn_inf.1 hzi).2, (landsIn_inf.1 hzj).2⟩
        change PointFn.ofSection (rs T inf_le_left (ratio i)) A z =
          PointFn.ofSection (rs T inf_le_right (ratio j)) A z
        dsimp only [ratio]
        rw [ofSection_rs _ _ hz, ofSection_rs _ _ hz,
          map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
          PointFn.ofSection_appLE e _ _ hzi, PointFn.ofSection_appLE e _ _ hzj,
          ofSection_rs _ _ hzi, ofSection_rs _ _ hzj]
        rw [ofSection_rs _ _ hze, map_mul, Pi.mul_apply, Pi.mul_apply,
          ofSection_rs _ _ hze, ofSection_rs _ _ hze] at h1
        rw [ofSection_rs _ _ hzij', map_mul, Pi.mul_apply, Pi.mul_apply,
          ofSection_rs _ _ hzij', htr_e] at h2
        have hvi := hv_inv i (landsIn_inf.1 hzi).2
        have hvj := hv_inv j (landsIn_inf.1 hzj).2
        rw [h1]
        linear_combination
          -(PointFn.ofSection (w' j).val A (z ≫ e) * PointFn.ofSection (v i)⁻¹.val A z *
            PointFn.ofSection (v j)⁻¹.val A z) * h2 +
          (PointFn.ofSection (w' j).val A (z ≫ e) * PointFn.ofSection (v j)⁻¹.val A z) * hvi -
          (PointFn.ofSection (transUnit L i j).val A (z ≫ e) *
            PointFn.ofSection (w' j).val A (z ≫ e) * PointFn.ofSection (v i)⁻¹.val A z) * hvj)
    have hc_unit : IsUnit c := isUnit_of_basicOpen c fun z hz ↦ by
      have hz' : z ∈ ⨆ i, (L.pull e).opens i := by rw [(L.pull e).cover]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hz'
      have hci : rs T (inf_le_left : U t ⊓ (L.pull e).opens i ≤ U t) c = ratio i := hc i
      have hru : IsUnit (ratio i) :=
        ((w' i).isUnit.map _).mul ((v i)⁻¹.isUnit.map _)
      exact (mem_basicOpen_rs (inf_le_left : U t ⊓ (L.pull e).opens i ≤ U t) c ⟨hz, hi⟩).1
        (hci ▸ mem_of_isUnit hru ⟨hz, hi⟩)
    let cu : Γ(T, U t)ˣ := hc_unit.unit
    let u (i : ι) : Γ(Y, p ⁻¹ᵁ U t ⊓ L.opens i)ˣ :=
      Units.map (p.appLE (U t) (p ⁻¹ᵁ U t ⊓ L.opens i) inf_le_left).hom.toMonoidHom cu⁻¹ * w' i
    refine ⟨u, fun i j ↦ ?_, fun i ↦ ?_⟩
    · have hcu : rs Y (inf_le_left : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j) ≤ _)
          ((p.appLE (U t) (p ⁻¹ᵁ U t ⊓ L.opens i) inf_le_left).hom cu⁻¹.val) =
          rs Y (inf_le_right : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j) ≤ _)
            ((p.appLE (U t) (p ⁻¹ᵁ U t ⊓ L.opens j) inf_le_left).hom cu⁻¹.val) := by
        change (p.appLE _ _ _ ≫ Y.presheaf.map _).hom cu⁻¹.val =
          (p.appLE _ _ _ ≫ Y.presheaf.map _).hom cu⁻¹.val
        rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]
      have hu_val (k : ι) : (u k).val =
          (p.appLE (U t) (p ⁻¹ᵁ U t ⊓ L.opens k) inf_le_left).hom cu⁻¹.val * (w' k).val := rfl
      rw [hu_val i, hu_val j, map_mul, map_mul, hcomp_w' i j, hcu]
      ring
    · have hu_val : (u i).val =
          (p.appLE (U t) (p ⁻¹ᵁ U t ⊓ L.opens i) inf_le_left).hom cu⁻¹.val * (w' i).val := rfl
      rw [hu_val, map_mul]
      have hpe : (e.appLE (p ⁻¹ᵁ U t ⊓ L.opens i) (U t ⊓ (L.pull e).opens i) (hle_e i)).hom
          ((p.appLE (U t) (p ⁻¹ᵁ U t ⊓ L.opens i) inf_le_left).hom cu⁻¹.val) =
          rs T inf_le_left cu⁻¹.val := by
        have hpe_hom : p.appLE (U t) (p ⁻¹ᵁ U t ⊓ L.opens i) inf_le_left ≫
            e.appLE (p ⁻¹ᵁ U t ⊓ L.opens i) (U t ⊓ (L.pull e).opens i) (hle_e i) =
            T.presheaf.map (homOfLE (inf_le_left : U t ⊓ (L.pull e).opens i ≤ U t)).op := by
          rw [Scheme.Hom.appLE_comp_appLE]
          have key : ∀ (f : T ⟶ T) (hf : f = 𝟙 T) (h : U t ⊓ (L.pull e).opens i ≤ f ⁻¹ᵁ U t),
              f.appLE (U t) (U t ⊓ (L.pull e).opens i) h =
                T.presheaf.map (homOfLE (inf_le_left : U t ⊓ (L.pull e).opens i ≤ U t)).op := by
            rintro _ rfl _; simp [Scheme.Hom.appLE]
          exact key (e ≫ p) he _
        exact congrArg (fun f ↦ f.hom cu⁻¹.val) hpe_hom
      have hci : rs T (inf_le_left : U t ⊓ (L.pull e).opens i ≤ U t) cu.val = ratio i := hc i
      have hmul_c : rs T (inf_le_left : U t ⊓ (L.pull e).opens i ≤ U t) cu⁻¹.val *
          rs T inf_le_left cu.val = 1 := by
        rw [← RingHom.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have hmul_v : rs T (inf_le_right : U t ⊓ (L.pull e).opens i ≤ (L.pull e).opens i) (v i)⁻¹.val *
          rs T (inf_le_right : U t ⊓ (L.pull e).opens i ≤ (L.pull e).opens i) (v i).val = 1 := by
        rw [← RingHom.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [hpe]
      rw [hci] at hmul_c
      dsimp only [ratio] at hmul_c
      linear_combination
        rs T (inf_le_right : U t ⊓ (L.pull e).opens i ≤ (L.pull e).opens i) (v i).val * hmul_c -
        (rs T (inf_le_left : U t ⊓ (L.pull e).opens i ≤ U t) cu⁻¹.val *
          (e.appLE _ _ (hle_e i)).hom (w' i).val) * hmul_v
  choose u hu_coc hu_e using hunit
  -- On overlaps `p ⁻¹ᵁ (U t ⊓ U s)`, `u t / u s` is a global function pulled back from `T` whose
  -- restriction along `e` is `1`, hence `u t = u s`.
  have hagree : ∀ t s i,
      rs Y (inf_le_left : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens i) ≤ _) (u t i).val =
      rs Y inf_le_right (u s i).val := by
    intro t s
    have hcov_ts : p ⁻¹ᵁ (U t ⊓ U s) ≤ ⨆ i, (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens i) := by
      intro y hy
      have hy' : y ∈ ⨆ i, L.opens i := by rw [L.cover]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy'
      exact Opens.mem_iSup.2 ⟨i, ⟨hy.1, hi⟩, ⟨hy.2, hi⟩⟩
    obtain ⟨g, hg, -⟩ := Y.sheaf.existsUnique_gluing'
      (fun i ↦ (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens i)) (p ⁻¹ᵁ (U t ⊓ U s))
      (fun i ↦ homOfLE (by
        rw [p.preimage_inf]; exact inf_le_inf inf_le_left inf_le_left))
      hcov_ts
      (fun i ↦ rs Y inf_le_left (u t i).val * rs Y inf_le_right (u s i)⁻¹.val)
      (fun i j ↦ by
        refine eq_of_ofSection_eq fun A x hx ↦ ?_
        have hti := congrArg (fun a ↦ PointFn.ofSection a A x) (hu_coc t i j)
        have hsi := congrArg (fun a ↦ PointFn.ofSection a A x) (hu_coc s i j)
        have h1 : LandsIn x ((p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j)) :=
          landsIn_inf.2 ⟨(landsIn_inf.1 (landsIn_inf.1 hx).1).1,
            (landsIn_inf.1 (landsIn_inf.1 hx).2).1⟩
        have h2 : LandsIn x ((p ⁻¹ᵁ U s ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens j)) :=
          landsIn_inf.2 ⟨(landsIn_inf.1 (landsIn_inf.1 hx).1).2,
            (landsIn_inf.1 (landsIn_inf.1 hx).2).2⟩
        have hsi_inv (k : ι) (hk : LandsIn x (p ⁻¹ᵁ U s ⊓ L.opens k)) :
            PointFn.ofSection (u s k).val A x * PointFn.ofSection (u s k)⁻¹.val A x = 1 := by
          have hm : PointFn.ofSection ((u s k).val * (u s k)⁻¹.val) A x =
              PointFn.ofSection (1 : Γ(Y, p ⁻¹ᵁ U s ⊓ L.opens k)) A x :=
            congrArg (fun q ↦ PointFn.ofSection q A x)
              (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
          rw [PointFn.ofSection_eq hk, PointFn.ofSection_eq hk, map_mul, map_one] at hm
          simpa only [PointFn.ofSection_eq hk] using hm
        change PointFn.ofSection (rs Y inf_le_left _) A x =
          PointFn.ofSection (rs Y inf_le_right _) A x
        rw [ofSection_rs _ _ hx, ofSection_rs _ _ hx,
          map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
          ofSection_rs _ _ (landsIn_inf.1 hx).1, ofSection_rs _ _ (landsIn_inf.1 hx).1,
          ofSection_rs _ _ (landsIn_inf.1 hx).2, ofSection_rs _ _ (landsIn_inf.1 hx).2]
        rw [ofSection_rs _ _ h1, map_mul, Pi.mul_apply, Pi.mul_apply,
          ofSection_rs _ _ h1, ofSection_rs _ _ h1] at hti
        rw [ofSection_rs _ _ h2, map_mul, Pi.mul_apply, Pi.mul_apply,
          ofSection_rs _ _ h2, ofSection_rs _ _ h2] at hsi
        have hi_inv := hsi_inv i (landsIn_inf.1 (landsIn_inf.1 hx).1).2
        have hj_inv := hsi_inv j (landsIn_inf.1 (landsIn_inf.1 hx).2).2
        rw [hti]
        linear_combination
          -(PointFn.ofSection (u t j).val A x * PointFn.ofSection (u s i)⁻¹.val A x *
            PointFn.ofSection (u s j)⁻¹.val A x) * hsi +
          (PointFn.ofSection (u t j).val A x * PointFn.ofSection (u s j)⁻¹.val A x) * hi_inv -
          (PointFn.ofSection (transUnit L i j).val A x * PointFn.ofSection (u t j).val A x *
            PointFn.ofSection (u s i)⁻¹.val A x) * hj_inv)
    obtain ⟨c, hc⟩ := hsurj (U t ⊓ U s) g
    have hc1 : c = 1 := by
      refine T.sheaf.eq_of_locally_eq' (fun i ↦ (U t ⊓ U s) ⊓ (L.pull e).opens i) (U t ⊓ U s)
        (fun _ ↦ homOfLE inf_le_left)
        (by rw [← inf_iSup_eq, (L.pull e).cover]; simp) c 1 fun i ↦ ?_
      have hle_i : (U t ⊓ U s) ⊓ (L.pull e).opens i ≤
          e ⁻¹ᵁ ((p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens i)) := by
        rw [LineBundle.pull_opens, e.preimage_inf, e.preimage_inf, e.preimage_inf,
          ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, he]
        exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      have hle_g : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens i) ≤ p ⁻¹ᵁ (U t ⊓ U s) := by
        rw [p.preimage_inf]; exact inf_le_inf inf_le_left inf_le_left
      have h1 : (e.appLE _ _ hle_i).hom (rs Y hle_g g) =
          (e.appLE _ _ hle_i).hom (rs Y inf_le_left (u t i).val * rs Y inf_le_right (u s i)⁻¹.val) :=
        congrArg (e.appLE _ _ hle_i).hom (hg i)
      have h2 : (e.appLE _ _ hle_i).hom (rs Y hle_g g) =
          rs T (inf_le_left : (U t ⊓ U s) ⊓ (L.pull e).opens i ≤ U t ⊓ U s) c := by
        rw [← hc]
        have hpe_hom : p.app (U t ⊓ U s) ≫ Y.presheaf.map (homOfLE hle_g).op ≫ e.appLE _ _ hle_i =
            T.presheaf.map (homOfLE (inf_le_left : (U t ⊓ U s) ⊓ (L.pull e).opens i ≤ U t ⊓ U s)).op := by
          rw [Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
          have key : ∀ (f : T ⟶ T) (hf : f = 𝟙 T)
              (h : (U t ⊓ U s) ⊓ (L.pull e).opens i ≤ f ⁻¹ᵁ (U t ⊓ U s)),
              f.appLE (U t ⊓ U s) ((U t ⊓ U s) ⊓ (L.pull e).opens i) h =
                T.presheaf.map (homOfLE (inf_le_left : (U t ⊓ U s) ⊓ (L.pull e).opens i ≤ U t ⊓ U s)).op := by
            rintro _ rfl _; simp [Scheme.Hom.appLE]
          exact key (e ≫ p) he _
        exact congrArg (fun f ↦ f.hom c) hpe_hom
      rw [h2, map_mul] at h1
      have hut : (e.appLE _ _ hle_i).hom (rs Y inf_le_left (u t i).val) =
          rs T inf_le_right (v i).val := by
        change (Y.presheaf.map _ ≫ e.appLE _ _ hle_i).hom (u t i).val = _
        rw [Scheme.Hom.map_appLE]
        have h1 := congrArg (rs T (show (U t ⊓ U s) ⊓ (L.pull e).opens i ≤ U t ⊓ (L.pull e).opens i
          from inf_le_inf_right _ inf_le_left)) (hu_e t i)
        rw [rs_rs] at h1
        change (e.appLE _ _ _ ≫ T.presheaf.map _).hom (u t i).val = _ at h1
        rwa [Scheme.Hom.appLE_map] at h1
      have hus : (e.appLE _ _ hle_i).hom (rs Y inf_le_right (u s i)⁻¹.val) *
          rs T inf_le_right (v i).val = 1 := by
        have hus' : (e.appLE _ _ hle_i).hom (rs Y inf_le_right (u s i).val) =
            rs T inf_le_right (v i).val := by
          change (Y.presheaf.map _ ≫ e.appLE _ _ hle_i).hom (u s i).val = _
          rw [Scheme.Hom.map_appLE]
          have h1 := congrArg (rs T (show (U t ⊓ U s) ⊓ (L.pull e).opens i ≤ U s ⊓ (L.pull e).opens i
            from inf_le_inf_right _ inf_le_right)) (hu_e s i)
          rw [rs_rs] at h1
          change (e.appLE _ _ _ ≫ T.presheaf.map _).hom (u s i).val = _ at h1
          rwa [Scheme.Hom.appLE_map] at h1
        rw [← hus', ← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          map_one, map_one]
      change rs T (inf_le_left : (U t ⊓ U s) ⊓ (L.pull e).opens i ≤ U t ⊓ U s) c = rs T _ 1
      rw [h1, hut, mul_comm, hus, map_one]
    intro i
    have hgi : rs Y (inf_le_left : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens i) ≤ _)
        (u t i).val * rs Y inf_le_right (u s i)⁻¹.val = 1 := by
      have := hg i
      rw [← hc, hc1, map_one, map_one] at this
      exact this.symm
    have hmul : rs Y (inf_le_right : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U s ⊓ L.opens i) ≤ _)
        (u s i)⁻¹.val * rs Y inf_le_right (u s i).val = 1 := by
      rw [← RingHom.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    linear_combination rs Y inf_le_right (u s i).val * hgi - rs Y inf_le_left (u t i).val * hmul
  -- Glue `u t i` across `t : T` to obtain a global unit section of `L` on `L.opens i`.
  rw [hasFrame_iff_exists_unitSec]
  have hglue (i : ι) : ∃ w : Γ(Y, L.opens i), ∀ t : T,
      rs Y inf_le_right w = (u t i).val := by
    obtain ⟨w, hw, -⟩ := Y.sheaf.existsUnique_gluing' (fun t : T ↦ p ⁻¹ᵁ U t ⊓ L.opens i)
      (L.opens i) (fun _ ↦ homOfLE inf_le_right)
      (by rw [← iSup_inf_eq, ← p.preimage_iSup, hcov]; simp)
      (fun t ↦ (u t i).val) (fun t s ↦ hagree t s i)
    exact ⟨w, hw⟩
  choose w hw using hglue
  have hw_unit (i : ι) : IsUnit (w i) := isUnit_of_basicOpen (w i) fun y hy ↦ by
    have ht : p y ∈ U (p y) := htU (p y)
    have h1 := hw i (p y)
    exact (mem_basicOpen_rs (inf_le_right : p ⁻¹ᵁ U (p y) ⊓ L.opens i ≤ L.opens i) (w i)
      ⟨ht, hy⟩).1 (h1 ▸ mem_of_isUnit (u (p y) i).isUnit ⟨ht, hy⟩)
  refine ⟨fun i ↦ (hw_unit i).unit, fun i j ↦ ?_⟩
  refine Y.sheaf.eq_of_locally_eq' (fun t : T ↦ (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j))
    (L.opens i ⊓ L.opens j)
    (fun _ ↦ homOfLE (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
    (fun y hy ↦ Opens.mem_iSup.2 ⟨p y, ⟨htU (p y), hy.1⟩, ⟨htU (p y), hy.2⟩⟩) _ _ fun t ↦ ?_
  have hle_t : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j) ≤ L.opens i ⊓ L.opens j :=
    le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  change rs Y hle_t (rs Y inf_le_left (w i)) =
    rs Y hle_t ((transUnit L i j).val * rs Y inf_le_right (w j))
  rw [map_mul, rs_rs, rs_rs]
  have hi : rs Y (hle_t.trans inf_le_left) (w i) =
      rs Y (inf_le_left : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j) ≤ _) (u t i).val := by
    rw [← hw i t, rs_rs]
  have hj : rs Y (hle_t.trans inf_le_right) (w j) =
      rs Y (inf_le_right : (p ⁻¹ᵁ U t ⊓ L.opens i) ⊓ (p ⁻¹ᵁ U t ⊓ L.opens j) ≤ _) (u t j).val := by
    rw [← hw j t, rs_rs]
  exact hi.trans ((hu_coc t i j).trans (congrArg _ hj.symm))

end Fibres

/-! ## Triple product `A ⊗ (A ⊗ A)`, `triv_of_faces`, and `theoremOfTheCube_of_perfAll` -/

section Cube

variable {S : Scheme.{0}} (A : Over S)

private abbrev G3 : Over S := A ⊗ (A ⊗ A)

private def x3 : Fin 3 → (G3 A ⟶ A)
  | ⟨0, _⟩ => fst A (A ⊗ A)
  | ⟨1, _⟩ => snd A (A ⊗ A) ≫ fst A A
  | ⟨2, _⟩ => snd A (A ⊗ A) ≫ snd A A

private lemma exists_cube_chart {T : Scheme.{0}} (j : T ⟶ A.left) :
    let B := (Over.pullback (j ≫ A.hom)).obj A
    ∃ q : (B ⊗ B).left ⟶ (G3 A).left,
      IsPullback q (B ⊗ B).hom (x3 A 2).left j ∧
      q ≫ (x3 A 0).left = (fst B B).left ≫ pullback.fst A.hom (j ≫ A.hom) ∧
      q ≫ (x3 A 1).left = (snd B B).left ≫ pullback.fst A.hom (j ≫ A.hom) := by
  intro B
  let pB : B.left ⟶ A.left := pullback.fst A.hom (j ≫ A.hom)
  let b : T ⟶ S := j ≫ A.hom
  have hpB : pB ≫ A.hom = B.hom ≫ b := pullback.condition
  let g0 : (B ⊗ B).left ⟶ A.left := (fst B B).left ≫ pB
  let g1 : (B ⊗ B).left ⟶ A.left := (snd B B).left ≫ pB
  let g2 : (B ⊗ B).left ⟶ A.left := (B ⊗ B).hom ≫ j
  have h12 : g1 ≫ A.hom = g2 ≫ A.hom := by
    simp only [g1, g2, Category.assoc, hpB, b, Over.w_assoc]
  let g12 : (B ⊗ B).left ⟶ (A ⊗ A).left := pullback.lift g1 g2 h12
  have h012 : g0 ≫ A.hom = g12 ≫ (A ⊗ A).hom := by
    change g0 ≫ A.hom = g12 ≫ pullback.fst A.hom A.hom ≫ A.hom
    rw [← Category.assoc, pullback.lift_fst]
    simp only [g0, g1, Category.assoc, hpB, Over.w_assoc]
  let q : (B ⊗ B).left ⟶ (G3 A).left := pullback.lift g0 g12 h012
  have hq0 : q ≫ (x3 A 0).left = g0 := pullback.lift_fst _ _ _
  have hq1 : q ≫ (x3 A 1).left = g1 := by
    change q ≫ pullback.snd _ _ ≫ pullback.fst _ _ = g1
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have hq2 : q ≫ (x3 A 2).left = g2 := by
    change q ≫ pullback.snd _ _ ≫ pullback.snd _ _ = g2
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  refine ⟨q, ⟨⟨hq2⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m hm1 hm2 ↦ ?_)⟩⟩, hq0, hq1⟩
  · have h0 : (s.fst ≫ (x3 A 0).left) ≫ A.hom = s.snd ≫ b := by
      rw [Category.assoc, Over.w, ← Over.w (x3 A 2), ← Category.assoc, s.condition, Category.assoc]
    have h1 : (s.fst ≫ (x3 A 1).left) ≫ A.hom = s.snd ≫ b := by
      rw [Category.assoc, Over.w, ← Over.w (x3 A 2), ← Category.assoc, s.condition, Category.assoc]
    let m0 : s.pt ⟶ B.left := pullback.lift (s.fst ≫ (x3 A 0).left) s.snd h0
    let m1 : s.pt ⟶ B.left := pullback.lift (s.fst ≫ (x3 A 1).left) s.snd h1
    exact pullback.lift m0 m1 (by
      change m0 ≫ pullback.snd A.hom b = m1 ≫ pullback.snd A.hom b
      rw [pullback.lift_snd, pullback.lift_snd])
  · apply pullback.hom_ext
    · rw [Category.assoc]
      change _ ≫ q ≫ (x3 A 0).left = s.fst ≫ (x3 A 0).left
      rw [hq0]
      change pullback.lift _ _ _ ≫ pullback.fst B.hom B.hom ≫ pB = _
      rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc]
        change _ ≫ q ≫ (x3 A 1).left = s.fst ≫ (x3 A 1).left
        rw [hq1]
        change pullback.lift _ _ _ ≫ pullback.snd B.hom B.hom ≫ pB = _
        rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
      · rw [Category.assoc, Category.assoc]
        change _ ≫ q ≫ (x3 A 2).left = s.fst ≫ (x3 A 2).left
        rw [hq2]
        change (pullback.lift _ _ _ ≫ pullback.fst B.hom B.hom ≫ pullback.snd A.hom b) ≫ j = _
        rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.assoc,
          ← Category.assoc, pullback.lift_snd, s.condition]
  · change pullback.lift _ _ _ ≫ pullback.fst B.hom B.hom ≫ pullback.snd A.hom b = s.snd
    rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
  · apply pullback.hom_ext <;> apply pullback.hom_ext
    · change m ≫ g0 = _
      rw [← hq0, ← Category.assoc, hm1, pullback.lift_fst, pullback.lift_fst]
    · change m ≫ (fst B B).left ≫ B.hom = _
      rw [Over.w (fst B B), hm2, pullback.lift_fst, pullback.lift_snd]
    · change m ≫ g1 = _
      rw [← hq1, ← Category.assoc, hm1, pullback.lift_snd, pullback.lift_fst]
    · change m ≫ (snd B B).left ≫ B.hom = _
      rw [Over.w (snd B B), hm2, pullback.lift_snd, pullback.lift_snd]

/-- Three trivial faces give a global frame when fibrewise triviality on the squares over
affine charts has closed field locus and a local seesaw ideal. -/
theorem triv_of_faces_of_frameLocusTest
    (hT : ∀ (R : Type) [CommRing R] (j : Spec (CommRingCat.of R) ⟶ A.left) [IsOpenImmersion j]
      {κ : Type} (N : LineBundle (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).left κ),
      FrameLocusTest (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).hom N)
    (hG : GlobalFns) [IsAbelianScheme A] {ι : Type}
    (L : LineBundle (G3 A).left ι)
    (face : ∀ {Z : Scheme.{0}} (r : Z ⟶ (G3 A).left) (i : Fin 3) (b : Z ⟶ S),
      r ≫ (x3 A i).left = b ≫ (0 : 𝟙_ (Over S) ⟶ A).left → HasFrame (L.pull r)) :
    HasFrame L := by
  have H := fibTriv_clopen L (x3 A 2).left fun R _ j _ ↦ by
    obtain ⟨q, hq, q₀, q₁⟩ := exists_cube_chart A j
    let b := j ≫ A.hom
    let B := (Over.pullback b).obj A
    have hgb := Variety.isGroupBaseChange_counit (O := ℤ) (A := A) b
    have hone : (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ B).left ≫
        pullback.fst A.hom b = b ≫ (0 : 𝟙_ (Over S) ⟶ A).left := by
      have h := hgb.pullSection_comp (0 : 𝟙_ (Over S) ⟶ A)
      rw [map_zero] at h
      exact h
    refine ⟨(B ⊗ B).left, q, (B ⊗ B).hom, hq,
      (hT R j (L.pull q)).closed,
      fun F _ g Z π f' hp ht ↦
        hasFrame_basicOpen_of_seesaw hG B (L.pull q) (hT R j (L.pull q)).seesaw
          ?_ ?_ g hp ht⟩
    · rw [hasFrame_pull_pull']
      refine face _ 1 (B.hom ≫ b) ?_
      rw [Category.assoc, q₁, ← Category.assoc, ← Over.comp_left, lift_snd,
        ← AddMonObj.comp_zero (toUnit B), Over.comp_left, Category.assoc]
      change (toUnit B).left ≫ (0 : 𝟙_ _ ⟶ B).left ≫ pullback.fst A.hom b = _
      rw [hone, ← Category.assoc]
      rfl
    · rw [hasFrame_pull_pull']
      refine face _ 0 (B.hom ≫ b) ?_
      rw [Category.assoc, q₀, ← Category.assoc, ← Over.comp_left, lift_fst,
        ← AddMonObj.comp_zero (toUnit B), Over.comp_left, Category.assoc]
      change (toUnit B).left ≫ (0 : 𝟙_ _ ⟶ B).left ≫ pullback.fst A.hom b = _
      rw [hone, ← Category.assoc]
      rfl
  have hclopen : IsClopen (fibTriv L (x3 A 2).left) :=
    ⟨H.2, by rw [H.1.antisymm (locTriv_subset _ _)]; exact isOpen_locTriv _ _⟩
  have all : ∀ t, t ∈ fibTriv L (x3 A 2).left := fun t ↦ by
    have hr : Set.range (S.fromSpecResidueField (A.hom t)) = {A.hom t} :=
      Scheme.range_fromSpecResidueField _
    obtain ⟨y, hy⟩ := hr.ge rfl
    let g := S.fromSpecResidueField (A.hom t) ≫ (0 : 𝟙_ (Over S) ⟶ A).left
    have gw : g ≫ A.hom = S.fromSpecResidueField (A.hom t) := by
      rw [Category.assoc, Over.w]; exact Category.comp_id _
    refine (A.hom.isConnected_preimage_singleton (A.hom t)).isPreconnected.subset_isClopen hclopen
      ⟨g y, (congrArg (fun m : Spec (S.residueField (A.hom t)) ⟶ S ↦ m y) gw).trans hy, ?_⟩ rfl
    exact ⟨S.residueField (A.hom t), inferInstance, g, _, _, _, ⟨y, rfl⟩,
      IsPullback.of_hasPullback (x3 A 2).left g,
      face _ 2 (pullback.snd _ g ≫ S.fromSpecResidueField (A.hom t))
        (pullback.condition.trans (Category.assoc _ _ _).symm)⟩
  let e : A ⟶ G3 A := lift (0 : A ⟶ A) (lift (0 : A ⟶ A) (𝟙 A))
  have e₀ : e ≫ x3 A 0 = 0 := by simp [e, x3]
  have e₂ : e ≫ x3 A 2 = 𝟙 A := by simp [e, x3]
  refine hasFrame_of_local L (x3 A 2).left e.left (congrArg CommaMorphism.left e₂)
    (face e.left 0 A.hom (by
      rw [← Over.comp_left, e₀, ← AddMonObj.comp_zero (toUnit A), Over.comp_left]; rfl))
    (fun V ↦ ?_) (fun s ↦ H.1 (all s))
  -- For any open `V ⊆ A`, `(x3 A 2) ∣_ V` is the base change of `A ⊗ A ⟶ S` along `V.ι ≫ A.hom`,
  -- so `GlobalFns` gives surjectivity on global sections.
  obtain ⟨pV, hpV, -, -⟩ := exists_cube_chart A V.ι
  let B := (Over.pullback (V.ι ≫ A.hom)).obj A
  have hpb : IsPullback ((x3 A 2).left ⁻¹ᵁ V).ι ((x3 A 2).left ∣_ V) (x3 A 2).left V.ι :=
    (isPullback_morphismRestrict (x3 A 2).left V).flip
  have hsurjB : Function.Surjective (B ⊗ B).hom.appTop.hom := (hG V.toScheme (B ⊗ B)).2
  let isoV := hpV.isoIsPullback _ _ hpb
  have hsurjR : Function.Surjective ((x3 A 2).left ∣_ V).appTop.hom := by
    have hcomp : isoV.hom ≫ ((x3 A 2).left ∣_ V) = (B ⊗ B).hom :=
      IsPullback.isoIsPullback_hom_snd _ _ _ _
    have : IsIso isoV.hom.appTop := inferInstanceAs (IsIso (isoV.hom.app ⊤))
    have hbi : Function.Bijective isoV.hom.appTop.hom :=
      ConcreteCategory.bijective_of_isIso isoV.hom.appTop
    intro s
    obtain ⟨r, hr⟩ := hsurjB (isoV.hom.appTop.hom s)
    refine ⟨r, hbi.1 ?_⟩
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hcomp]
    exact hr
  -- Convert `((x3 A 2).left ∣_ V).appTop` surjectivity to `((x3 A 2).left.app V)` surjectivity.
  intro s
  have htop : V.topIso.inv ≫ ((x3 A 2).left ∣_ V).appTop =
      (x3 A 2).left.app V ≫ ((x3 A 2).left ⁻¹ᵁ V).topIso.inv := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
      Iso.inv_hom_id_assoc, Scheme.Hom.appLE_eq_app]
  obtain ⟨r, hr⟩ := hsurjR (((x3 A 2).left ⁻¹ᵁ V).topIso.inv.hom s)
  refine ⟨V.topIso.hom.hom r, ?_⟩
  have h1 := congrArg (fun q ↦ q.hom (V.topIso.hom.hom r)) htop
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  have h2 : V.topIso.inv.hom (V.topIso.hom.hom r) = r := Iso.hom_inv_id_apply V.topIso r
  rw [h2, hr] at h1
  exact (ConcreteCategory.bijective_of_isIso ((x3 A 2).left ⁻¹ᵁ V).topIso.inv).1 h1.symm

/-- **Theorem of the cube on `G3 A` from triviality on the three faces** given `Perf` on the
pullback squares `(B ⊗ B) ⟶ Spec R` over affine open charts `j : Spec R ↪ A.left`. -/
theorem triv_of_faces_local
    (hP : ∀ (R : Type) [CommRing R] (j : Spec (CommRingCat.of R) ⟶ A.left) [IsOpenImmersion j]
      {κ : Type} (N : LineBundle (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).left κ),
      Nonempty (Perf (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).hom N))
    (hG : GlobalFns) [IsAbelianScheme A] {ι : Type}
    (L : LineBundle (G3 A).left ι)
    (face : ∀ {Z : Scheme.{0}} (r : Z ⟶ (G3 A).left) (i : Fin 3) (b : Z ⟶ S),
      r ≫ (x3 A i).left = b ≫ (0 : 𝟙_ (Over S) ⟶ A).left → HasFrame (L.pull r)) :
    HasFrame L :=
  triv_of_faces_of_frameLocusTest A (fun R _ j _ _ N ↦
    FrameLocusTest.of_perf _ N (hP R j N) (hP R j N.inv)) hG L face

/-- **Theorem of the cube on `G3 A` from triviality on the three faces:** if `L` on `A ⊗ (A ⊗ A)`
is trivial on `{x₀ = 0}`, `{x₁ = 0}`, and `{x₂ = 0}`, then `L` is trivial on `A ⊗ (A ⊗ A)`. -/
theorem triv_of_faces (hP : PerfAll) (hG : GlobalFns) [IsAbelianScheme A] {ι : Type}
    (L : LineBundle (G3 A).left ι)
    (face : ∀ {Z : Scheme.{0}} (r : Z ⟶ (G3 A).left) (i : Fin 3) (b : Z ⟶ S),
      r ≫ (x3 A i).left = b ≫ (0 : 𝟙_ (Over S) ⟶ A).left → HasFrame (L.pull r)) :
    HasFrame L :=
  triv_of_faces_local A (fun R _ _ _ _ N ↦ hP R _ _ N) hG L face

/-- A chartwise frame locus and its seesaw ideal imply the cube law on the group. -/
theorem cubeLaw_of_frameLocusTest {S : Scheme.{0}} (A : Over S) [IsAbelianScheme A]
    (hT : ∀ (R : Type) [CommRing R] (j : Spec (CommRingCat.of R) ⟶ A.left) [IsOpenImmersion j]
      {κ : Type} (N : LineBundle (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).left κ),
      FrameLocusTest (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).hom N)
    (hG : GlobalFns) (c : Pic A.left) : c.CubeLaw := by
  intro T x y z
  obtain ⟨κ, L, rfl⟩ := c.exists_picClass_eq
  let x0 := x3 A 0
  let x1 := x3 A 1
  let x2 := x3 A 2
  let P_pos := ((L.pull (x0 + x1 + x2).left).mul (L.pull x0.left)).mul
    ((L.pull x1.left).mul (L.pull x2.left))
  let P_neg := ((L.pull (x0 + x1).left).mul (L.pull (x0 + x2).left)).mul
    ((L.pull (x1 + x2).left).mul (L.pull (0 : G3 A ⟶ A).left))
  let M := P_pos.mul P_neg.inv
  have hM_pic : ∀ {Z : Scheme.{0}} (r : Z ⟶ (G3 A).left),
      (M.pull r).picClass =
        (L.picClass.pull (r ≫ (x0 + x1 + x2).left) + L.picClass.pull (r ≫ x0.left) +
          L.picClass.pull (r ≫ x1.left) + L.picClass.pull (r ≫ x2.left)) -
        (L.picClass.pull (r ≫ (x0 + x1).left) + L.picClass.pull (r ≫ (x0 + x2).left) +
          L.picClass.pull (r ≫ (x1 + x2).left) + L.picClass.pull (r ≫ (0 : G3 A ⟶ A).left)) := by
    intro Z r
    have hinv : P_neg.inv.picClass = -P_neg.picClass := rfl
    simp only [M, ← Pic.pull_picClass, LineBundle.picClass_mul, hinv, P_pos, P_neg,
      map_add, map_neg, Pic.pull_comp]
    abel
  have hface : ∀ {Z : Scheme.{0}} (r : Z ⟶ (G3 A).left) (i : Fin 3) (b : Z ⟶ S),
      r ≫ (x3 A i).left = b ≫ (0 : 𝟙_ (Over S) ⟶ A).left → HasFrame (M.pull r) := by
    intro Z r i b hr
    have h0 : (M.pull r).picClass = 0 := by
      let Z' : Over S := Over.mk (r ≫ (G3 A).hom)
      let r' : Z' ⟶ G3 A := Over.homMk r rfl
      have hrb : r ≫ (G3 A).hom = b := by
        have h1 := congrArg (· ≫ A.hom) hr
        rw [Category.assoc, Over.w, Category.assoc, Over.w] at h1
        change r ≫ (G3 A).hom = b ≫ 𝟙 S at h1
        rwa [Category.comp_id] at h1
      have hri : r' ≫ x3 A i = 0 := by
        apply Over.OverMorphism.ext
        rw [Over.comp_left, ← AddMonObj.comp_zero (toUnit Z'), Over.comp_left]
        change r ≫ (x3 A i).left = (r ≫ (G3 A).hom) ≫ (0 : 𝟙_ (Over S) ⟶ A).left
        rw [hrb, hr]
      have hcomp (u : G3 A ⟶ A) : r ≫ u.left = (r' ≫ u).left := rfl
      rw [hM_pic r]
      simp only [hcomp, AddMonObj.comp_add, AddMonObj.comp_zero]
      fin_cases i
      · change r' ≫ x0 = 0 at hri
        simp only [hri, zero_add]
        abel
      · change r' ≫ x1 = 0 at hri
        simp only [hri, zero_add, add_zero]
        abel
      · change r' ≫ x2 = 0 at hri
        simp only [hri, add_zero]
        abel
    exact LineBundle.exists_isFrame_of_picClass_eq_zero h0
  have htriv : HasFrame M := triv_of_faces_of_frameLocusTest A hT hG M hface
  let p : T ⟶ G3 A := lift x (lift y z)
  have hp0 : p ≫ x0 = x := by simp [p, x0, x3]
  have hp1 : p ≫ x1 = y := by simp [p, x1, x3]
  have hp2 : p ≫ x2 = z := by simp [p, x2, x3]
  have hpull_triv : HasFrame (M.pull p.left) := by
    obtain ⟨u, hu⟩ := htriv
    exact ⟨fun i ↦ (u i).pull p.left, ⟨fun i ↦ (hu.1.1 i).pull p.left,
      fun i j R t hi hj ↦ hu.1.2 i j R (t ≫ p.left) hi hj⟩,
      fun i R t hi ↦ hu.2 i R (t ≫ p.left) hi⟩
  have hzero : (M.pull p.left).picClass = 0 := by
    obtain ⟨u, hu⟩ := hpull_triv
    have h1 : (LineBundle.one : LineBundle T.left Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]
    rw [← LineBundle.picClass_one]
    exact LineBundle.picClass_eq_iff.2 ⟨_, hu.mul h1.inv⟩
  rw [hM_pic p.left] at hzero
  have hcomp (u : G3 A ⟶ A) : p.left ≫ u.left = (p ≫ u).left := rfl
  simp only [hcomp, AddMonObj.comp_add, AddMonObj.comp_zero, hp0, hp1, hp2] at hzero
  exact sub_eq_zero.1 hzero

/-- **Cube law for a single abelian scheme `A`** given `Perf` on the pullback squares
`(B ⊗ B) ⟶ Spec R` over affine open charts `j : Spec R ↪ A.left`. -/
theorem cubeLaw_of_localPerf {S : Scheme.{0}} (A : Over S) [IsAbelianScheme A]
    (hP : ∀ (R : Type) [CommRing R] (j : Spec (CommRingCat.of R) ⟶ A.left) [IsOpenImmersion j]
      {κ : Type} (N : LineBundle (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).left κ),
      Nonempty (Perf (((Over.pullback (j ≫ A.hom)).obj A) ⊗
        ((Over.pullback (j ≫ A.hom)).obj A)).hom N))
    (hG : GlobalFns) (c : Pic A.left) : c.CubeLaw :=
  cubeLaw_of_frameLocusTest A (fun R _ j _ _ N ↦
    FrameLocusTest.of_perf _ N (hP R j N) (hP R j N.inv)) hG c

/-- **Theorem of the Cube from `PerfAll` and `GlobalFns`:** proves `New.TheoremOfTheCube S` for
every base scheme `S : Scheme.{0}`. -/
theorem theoremOfTheCube_of_perfAll (hP : PerfAll) (hG : GlobalFns) (S : Scheme.{0}) :
    TheoremOfTheCube S := fun A _ c ↦
  cubeLaw_of_localPerf A (fun R _ _ _ _ N ↦ hP R _ _ N) hG c

end Cube

end New.CubePerf
