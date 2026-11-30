import Lib.General.Geometry.MorphismCoefficients
import Lib.Shimura.AbelianScheme.DenseLinearComparison
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Descent of a trivialization to finite coefficients

A frame of a line bundle on a flat, finite type scheme over a domain uses
only finitely many coefficients of an extension ring. This is applied to the
parallelogram identity on the physical projective embedding before specialization.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open New.PointFn
namespace New.ModelDescent

/-- Coefficients sufficient to descend a regular function on the inverse image of an open.
The same coefficients work after further enlargement of the intermediate ring. -/
private theorem regular_coefficients {D C : Type} [CommRing D] [CommRing C] (a : D →+* C)
    {X Y : Scheme.{0}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of C)) (π : Y ⟶ X)
    (cart : IsPullback π q p (specMap a)) (U : X.Opens) [QuasiCompact (U.ι ≫ p)]
    [QuasiSeparated (U.ι ≫ p)] (f : PointFn Y) (reg : f.IsRegularOn (π ⁻¹ᵁ U)) :
    ∃ s : Finset C, ∀ (L : Type) [CommRing L] (i : L →+* C) (b : D →+* L),
      Function.Injective i → i.comp b = a → (∀ x ∈ s, x ∈ i.range) →
      ∀ {Z : Scheme.{0}} (r : Z ⟶ Spec (.of L)) (v : Z ⟶ X) (j : Y ⟶ Z),
        v ≫ p = r ≫ specMap b → j ≫ v = π → j ≫ r = q ≫ specMap i →
        ∃ g : PointFn Z, g.IsRegularOn (v ⁻¹ᵁ U) ∧ ∀ A (t : Spec A ⟶ Y),
          LandsIn t (π ⁻¹ᵁ U) → g A (t ≫ j) = f A t := by
  classical
  obtain ⟨h, hh⟩ := reg.exists_ofSection
  let W := π ⁻¹ᵁ U
  let base := Spec (.of D)
  let m := AffineSpace.homOfVector (W.ι ≫ q ≫ specMap a) (fun _ : Unit ↦ W.topIso.inv h)
  have restricted : IsPullback (π ∣_ U) (W.ι ≫ q) (U.ι ≫ p) (specMap a) :=
    (isPullback_morphismRestrict π U).paste_vert cart
  obtain ⟨s, hs⟩ := exists_hom_descent a a (W.ι ≫ q) (U.ι ≫ p) (𝔸(Unit; base) ↘ base) (π ∣_ U) m
    restricted ((AffineSpace.homOfVector_over ..).trans (Category.assoc ..).symm)
  refine ⟨s, fun L _ i b inj eqn mem Z r v j hv hj he ↦ ?_⟩
  let V := v ⁻¹ᵁ U
  have le : W ≤ j ⁻¹ᵁ V := by change π ⁻¹ᵁ U ≤ (j ≫ v) ⁻¹ᵁ U; rw [hj]
  let j' := j.resLE V W le
  have jinc : j' ≫ V.ι = W.ι ≫ j := j.resLE_comp_ι le
  obtain ⟨n, hn, _⟩ := hs L i b b inj eqn eqn mem V (V.ι ≫ r) (v ∣_ U) j'
    (by rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hv, Category.assoc])
    (by apply (cancel_mono U.ι).mp; simp only [Category.assoc, morphismRestrict_ι]; rw [← Category.assoc, jinc, Category.assoc, hj])
    (by rw [← Category.assoc, jinc, Category.assoc, he, Category.assoc])
  let y := n.appTop (AffineSpace.coord base ())
  refine ⟨ofSection (V.topIso.hom y), isRegularOn_ofSection _, fun A t ht ↦ ?_⟩
  let x := IsOpenImmersion.lift W.ι t (by rw [W.range_ι]; rintro _ ⟨z, rfl⟩; exact ht (TopologicalSpace.Opens.mem_top z))
  have xt : x ≫ W.ι = t := IsOpenImmersion.lift_fac ..
  have eqval : j'.appTop y = W.topIso.inv h := by
    change (j' ≫ n).appTop (AffineSpace.coord base ()) = _
    rw [hn, AffineSpace.homOfVector_appTop_coord]
  have xj : t ≫ j = (x ≫ j') ≫ V.ι := by rw [Category.assoc, jinc, ← Category.assoc, xt]
  rw [xj, ofSection_topIso_hom, ← ofSection_appTop j' y A x, eqval, ← hh A t ht, ← xt]
  simpa only [Iso.inv_hom_id_apply] using (ofSection_topIso_hom (W.topIso.inv h) x).symm


/-- A specified frame after extension of scalars descends on a single finite
coefficient ring. Both its entries and their inverses descend. Scheme-theoretic
dominance then detects the transition equations and the unit equations. -/
theorem exists_frame_coefficients {D C ι : Type} [CommRing D] [CommRing C] [Algebra D C]
    [Fintype ι] {X : Scheme.{0}} (p : X ⟶ Spec (.of D)) [IsNoetherian X] [Flat p] [IsSeparated p]
    (N : LineBundle X ι) {Y : Scheme.{0}} (q : Y ⟶ Spec (.of C)) (π : Y ⟶ X)
    (cart : IsPullback π q p (specMap (algebraMap D C))) (f : ι → PointFn Y) (hf : (N.pull π).IsFrame f) :
    ∃ (R : Subalgebra D C) (_ : R.FG),
      let b := specMap (algebraMap D R)
      let v := pullback.fst p b
      let j := pullback.lift π (q ≫ specMap R.val.toRingHom) (by rw [Category.assoc, spMap_algHom_comp]; exact cart.w)
      ∃ g : ι → PointFn (pullback p b), (N.pull v).IsFrame g ∧
        ∀ i A (t : Spec A ⟶ Y), LandsIn t (π ⁻¹ᵁ N.opens i) → g i A (t ≫ j) = f i A t := by
  classical
  let invf (i : ι) : PointFn Y := fun A t ↦ Ring.inverse (f i A t)
  have hinv (i : ι) : (invf i).IsRegularOn (π ⁻¹ᵁ N.opens i) := by
    intro A B φ t ht
    change Ring.inverse (f i B (Spec.map φ ≫ t)) = φ (Ring.inverse (f i A t))
    rw [hf.1.1 i φ t ht, (hf.2 i A t ht).map_ringInverse φ.hom]
  have subspace (i : ι) : TopologicalSpace.NoetherianSpace (N.opens i).toScheme :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (N.opens i : Set X))
  have qc (i : ι) : QuasiCompact ((N.opens i).ι ≫ p) := quasiCompact_of_noetherianSpace_source _
  choose s hs using fun i ↦ regular_coefficients _ p q π cart (N.opens i) (f i) (hf.1.1 i)
  choose u hu using fun i ↦ regular_coefficients _ p q π cart (N.opens i) (invf i) (hinv i)
  let a := Finset.univ.biUnion fun i ↦ s i ∪ u i
  let R := Algebra.adjoin D (a : Set C)
  let b := specMap (algebraMap D R)
  let r := pullback.snd p b
  let v := pullback.fst p b
  have eqn : specMap R.val.toRingHom ≫ b = specMap (algebraMap D C) := spMap_algHom_comp R.val
  let j := pullback.lift π (q ≫ specMap R.val.toRingHom) (by rw [Category.assoc, eqn]; exact cart.w)
  have hv : j ≫ v = π := pullback.lift_fst ..
  have hr : j ≫ r = q ≫ specMap R.val.toRingHom := pullback.lift_snd ..
  have hj : IsPullback j q r (specMap R.val.toRingHom) := by
    apply IsPullback.of_right (h₁₂ := v) (h₂₂ := b) (v₁₃ := p) _ hr (.of_hasPullback _ _)
    rw [hv, eqn]
    exact cart
  have : IsSchemeTheoreticallyDominant (specMap R.val.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  have : IsSchemeTheoreticallyDominant j := .of_isPullback hj.flip
  have : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) hj.flip inferInstance
  have mem (i : ι) (c : C) (h : c ∈ s i ∪ u i) : c ∈ R.val.toRingHom.range :=
    ⟨⟨c, Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)⟩, rfl⟩
  choose g hg eg using fun i ↦ hs i R R.val.toRingHom (algebraMap D R) Subtype.val_injective R.val.comp_algebraMap
    (fun x hx ↦ mem i x (Finset.mem_union_left _ hx)) r v j pullback.condition hv hr
  choose d hd ed using fun i ↦ hu i R R.val.toRingHom (algebraMap D R) Subtype.val_injective R.val.comp_algebraMap
    (fun x hx ↦ mem i x (Finset.mem_union_right _ hx)) r v j pullback.condition hv hr
  refine ⟨R, Subalgebra.fg_adjoin_finset _, g, ⟨⟨hg, ?_⟩, ?_⟩, eg⟩
  · intro i l A t ht ht'
    have left := (hg i).mono (inf_le_left (b := v ⁻¹ᵁ N.opens l))
    have tr := (N.pull v).regular i l
    have right := tr.mul ((hg l).mono (inf_le_right (a := v ⁻¹ᵁ N.opens i)))
    simp only [LineBundle.pull_opens, inf_idem] at right
    apply left.ext_of_dominant j right LineBundle.one _ A t (landsIn_inf.mpr ⟨ht, ht'⟩)
    intro _ B z hz _
    obtain ⟨hi, hl⟩ := landsIn_inf.mp hz
    have at' {i : ι} (h : LandsIn (z ≫ j) (v ⁻¹ᵁ N.opens i)) : LandsIn z (π ⁻¹ᵁ N.opens i) := by
      rw [landsIn_preimage, ← hv, ← Category.assoc]; exact h
    change g i B (z ≫ j) = N.transition i l B ((z ≫ j) ≫ v) * g l B (z ≫ j)
    rw [eg i B z (at' hi), eg l B z (at' hl), Category.assoc, hv]
    exact hf.1.2 i l B z (at' hi) (at' hl)
  · intro i A t ht
    apply IsUnit.of_mul_eq_one (d i A t)
    have reg := (hg i).mul (hd i)
    rw [inf_idem] at reg
    have one : (1 : PointFn (pullback p b)).IsRegularOn (v ⁻¹ᵁ N.opens i) := fun _ _ φ _ _ ↦ (map_one φ.hom).symm
    apply reg.ext_of_dominant j one LineBundle.one _ A t ht
    intro _ B z hz _
    have hz' : LandsIn z (π ⁻¹ᵁ N.opens i) := by
      rw [landsIn_preimage, ← hv, ← Category.assoc]; exact hz
    change g i B (z ≫ j) * d i B (z ≫ j) = 1
    rw [eg i B z hz', ed i B z hz']
    exact Ring.mul_inverse_cancel _ (hf.2 i B z hz')

end New.ModelDescent
