import Lib.Shimura.WeakNeron.TorsionPolarization.AffineSection
import Lib.Shimura.AbelianScheme.CubeLaw
import Lib.Shimura.WeakNeron.ProperTorsion.FiniteKernel
import Lib.General.Algebra.RegularLocal.RegularUFD

/-! A symmetric line bundle with a nonempty affine section locus on a smooth proper connected
commutative group over a field. Its trivializations and its symmetry refer to the same bundle. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace New.WeakNeron.TorsionPolarization

private theorem exists_symmetric_section {R : Type} [CommRing R] {S : Scheme.{0}} (B : Over S)
    [B.left.Over (Spec ⟨R⟩)] [AddObj B] [IsIntegral B.left] [B.left.IsSeparated]
    {ι : Type} (L : LineBundle B.left ι) (s : L.H0 R) (U : B.left.Opens)
    (hU : IsAffineOpen U) (hne : (U : Set B.left).Nonempty) (hs : NonvanishingOn L s.1 U)
    (hcharts : ∀ i, IsAffineOpen (L.opens i)) :
    ∃ (M : LineBundle B.left (ι × ι)) (s₀ : M.H0 R) (V : B.left.Opens),
      M.picClass.IsSymmetric ∧ IsAffineOpen V ∧ (V : Set B.left).Nonempty ∧
        NonvanishingOn M s₀.1 V ∧ ∀ i, IsAffineOpen (M.opens i) := by
  let e : B ≅ B := {
    hom := -𝟙 B
    inv := -𝟙 B
    hom_inv_id := by simp [AddGrpObj.comp_neg]
    inv_hom_id := by simp [AddGrpObj.comp_neg] }
  let f := e.hom.left
  have : IsIso f := ((Over.forget S).mapIso e).isIso_hom
  let M := L.mul (L.pull f)
  let sf (i : ι × ι) : PointFn B.left := s.1 i.1 * (s.1 i.2).pull f
  have hsf : sf ∈ M.H0 R := by
    refine ⟨⟨fun i ↦ (s.2.1.1 i.1).mul ((s.2.1.1 i.2).pull f), fun i j A t hi hj ↦ ?_⟩,
      fun i A t ht ↦ ?_⟩
    · obtain ⟨hi₁,hi₂⟩ := landsIn_inf.1 hi
      obtain ⟨hj₁,hj₂⟩ := landsIn_inf.1 hj
      change s.1 i.1 A t * s.1 i.2 A (t ≫ f) = _ * _
      rw [s.2.1.2 _ _ _ t hi₁ hj₁, s.2.1.2 _ _ _ (t ≫ f) hi₂ hj₂]
      change _ = (L.transition i.1 j.1 A t * L.transition i.2 j.2 A (t ≫ f)) *
        (s.1 j.1 A t * s.1 j.2 A (t ≫ f))
      ring
    · change s.1 i.1 A t * s.1 i.2 A (t ≫ f) = 0
      by_cases h : LandsIn t (L.opens i.1)
      · exact mul_eq_zero_of_right _ (s.2.2 _ _ _ (fun h' ↦ ht (landsIn_inf.2 ⟨h,h'⟩)))
      · exact mul_eq_zero_of_left (s.2.2 _ _ _ h) _
  let V := U ⊓ f ⁻¹ᵁ U
  refine ⟨M, ⟨sf,hsf⟩, V, Pic.isSymmetric_of_pull_neg ?_, hU.inf (hU.preimage f), ?_, ?_,
    fun i ↦ (hcharts i.1).inf ((hcharts i.2).preimage f)⟩
  · have hff : f ≫ f = 𝟙 _ := congrArg (fun g : B ⟶ B ↦ g.left) e.hom_inv_id
    change (L.picClass + L.picClass.pull f).pull f = L.picClass + L.picClass.pull f
    rw [map_add, ← Pic.pull_comp, hff, Pic.pull_id, add_comm]
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy⟩ := f.surjective x
    have hp : y ∈ f ⁻¹ᵁ U := by change f y ∈ U; rwa [hy]
    exact ⟨genericPoint B.left, RationalUnits.genericPoint_mem hx, RationalUnits.genericPoint_mem hp⟩
  · intro i A t ht
    obtain ⟨hu,hv⟩ := landsIn_inf.1 ht
    change LandsIn t (U ⊓ f ⁻¹ᵁ U) ↔ IsUnit (s.1 i.1 A t * s.1 i.2 A (t ≫ f))
    rw [landsIn_inf, landsIn_preimage, IsUnit.mul_iff, hs _ _ _ hu, hs _ _ _ hv]

/-- Every smooth proper geometrically connected group in additive notation admits a symmetric
line bundle with a section having a nonempty affine nonvanishing locus. -/
theorem exists_symmetric_affine_section {k : Type} [Field k] (B : Over (Spec (.of k))) [AddObj B]
    [Smooth B.hom] [IsProper B.hom] [GeometricallyConnected B.hom] :
    letI : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
    ∃ (L : LineBundle B.left (B.left × B.left)) (s : L.H0 k) (U : B.left.Opens),
      L.picClass.IsSymmetric ∧ IsAffineOpen U ∧ (U : Set B.left).Nonempty ∧
        NonvanishingOn L s.1 U ∧ ∃ F : Finset (B.left × B.left),
          (∀ i ∈ F, IsAffineOpen (L.opens i)) ∧ ∀ x : B.left, ∃ i ∈ F, x ∈ L.opens i := by
  let : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  have : B.left.IsSeparated := by
    rw [B.left.isSeparated_iff, ← terminal.comp_from B.hom]
    infer_instance
  have : ConnectedSpace B.left := GeometricallyConnected.connectedSpace_of_subsingleton B.hom
  have : IsIntegral B.left := ProperTorsion.isIntegral_of_smooth_field_of_connectedSpace B.hom
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  let x := genericPoint B.left
  obtain ⟨_, ⟨U,hU,rfl⟩, hx, -⟩ :=
    B.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hne : (U : Set B.left).Nonempty := ⟨x,hx⟩
  obtain ⟨L,s,hs,hcharts⟩ := exists_affine_section k U hU hne fun x ↦ by
    have := RegularLocal.isRegularLocalRing_stalk_of_smooth B.hom x
    exact RegularLocal.IsRegularLocalRing.uniqueFactorizationMonoid _
  obtain ⟨M,t,V,hsym,haff,hn,ht,hMf⟩ := exists_symmetric_section B L s U hU hne hs hcharts
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (M.opens i : Set B.left))
    (fun i ↦ (M.opens i).isOpen) fun x _ ↦ Set.mem_iUnion.2 (M.isOpenCover.exists_mem x)
  refine ⟨M,t,V,hsym,haff,hn,ht,F, fun i _ ↦ hMf i, fun x ↦ ?_⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ x))
  exact ⟨i, hi, hx⟩

end New.WeakNeron.TorsionPolarization
