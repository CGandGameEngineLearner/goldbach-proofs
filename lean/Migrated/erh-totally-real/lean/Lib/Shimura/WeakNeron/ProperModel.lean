import Lib.Shimura.WeakNeron.FibreConnected.IntegralCover
import Lib.Shimura.WeakNeron.ProperModelPrereqs

/-! # Properness over a noetherian local ring from properness of its special fibre

An integral proper modification immerses into a proper ambient. The image
meets the ambient closure in an open. Its intersection with the connected
closed fibre of that closure is both open and closed. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
namespace New.WeakNeron
open Variety

private theorem range_residue (O : Type) [CommRing O] [IsLocalRing O] :
    Set.range (specMap (residue O)) = {closedPoint O} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rw [Subsingleton.elim y (closedPoint _)]
    exact comap_closedPoint (residue O)
  · rintro rfl
    exact ⟨closedPoint _,comap_closedPoint (residue O)⟩

/-- The image of an irreducible closed subset in a proper ambient is closed
if the source's special fibre is proper and the subset meets it. -/
private theorem isClosed_image_closure {O W : Type} [CommRing O] [IsLocalRing O] [CommRing W]
    [IsAbsIntegrallyClosedLocal W] [PreValuationRing W] (a : O →+* W) [IsLocalHom a]
    (ha : Function.Injective a) (integral : a.IsIntegral) (Y P : Scheme.{0}) (q : Y ⟶ P)
    (s : P ⟶ Spec (.of O)) (C : Set Y) [IsProper s] [IsImmersion q]
    [IsProper (pullback.snd (q ≫ s) (specMap (residue O)))] (hC : IsIrreducible C)
    (hy : ∃ y ∈ closure C, (q ≫ s) y = closedPoint O) : IsClosed (q '' closure C) := by
  set U : Set P := coborder (Set.range q) with hUdef
  have hUo : IsOpen U := q.isLocallyClosed_range.isOpen_coborder
  have hqU : Set.range q = U ∩ closure (Set.range q) := (coborder_inter_closure).symm
  have hZsub : closure (q '' C) ⊆ closure (Set.range q) := closure_mono (Set.image_subset_range _ _)
  have himg : q '' closure C = closure (q '' C) ∩ U := by
    rw [q.isEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_preimage_eq_inter_range, hqU]
    ext x
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hZsub h1⟩
  have hZc : IsClosed (closure (q '' C)) := isClosed_closure
  have hZirr : IsIrreducible (closure (q '' C)) := (hC.image q q.continuous.continuousOn).closure

  have hZk : _root_.IsPreconnected (closure (q '' C) ∩ s ⁻¹' {IsLocalRing.closedPoint O}) := by
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨closure (q '' C), hZc⟩ : TopologicalSpace.Closeds P)
    have hrange : Set.range I.subschemeι = closure (q '' C) := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
    have : IsProper (I.subschemeι ≫ s) := inferInstance
    have : IsIntegral I.subscheme := ModelDescent.isIntegral_subscheme_vanishingIdeal _ hZirr
    have hconn := FibreConnected.isConnected_special_of_integral_cover a ha integral (I.subschemeι ≫ s)
    have himage := hconn.isPreconnected.image I.subschemeι I.subschemeι.continuous.continuousOn
    convert himage using 1
    change closure (q '' C) ∩ s ⁻¹' {closedPoint O} =
      I.subschemeι '' (I.subschemeι ⁻¹' (s ⁻¹' {closedPoint O}))
    rw [Set.image_preimage_eq_inter_range,hrange,Set.inter_comm]
  have hkU : IsClosed ((closure (q '' C) ∩ s ⁻¹' {IsLocalRing.closedPoint O}) ∩ U) := by
    let res := Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))
    have : IsClosedImmersion res :=
      IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
    have : IsProper (pullback.snd (q ≫ s) res ≫ res) := inferInstance
    have : IsProper ((pullback.fst (q ≫ s) res ≫ q) ≫ s) := by
      rw [Category.assoc, pullback.condition]; infer_instance
    have : IsProper (pullback.fst (q ≫ s) res ≫ q) := IsProper.of_comp _ s
    have hF : Set.range (pullback.fst (q ≫ s) res) = (q ≫ s) ⁻¹' {IsLocalRing.closedPoint O} := by
      have h := Scheme.Pullback.range_fst (q ≫ s) res
      rw [range_residue] at h; exact h
    have hcl := (pullback.fst (q ≫ s) res ≫ q).isClosedMap _
      ((isClosed_closure (s := C)).preimage (pullback.fst (q ≫ s) res).continuous)
    have e : (pullback.fst (q ≫ s) res ≫ q) '' (pullback.fst (q ≫ s) res ⁻¹' closure C) =
        (closure (q '' C) ∩ s ⁻¹' {IsLocalRing.closedPoint O}) ∩ U := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.image_comp, Set.image_preimage_eq_inter_range, hF]
      change q '' (closure C ∩ q ⁻¹' (s ⁻¹' {IsLocalRing.closedPoint O})) = _; rw [Set.image_inter_preimage, himg]
      ext x; simp only [Set.mem_inter_iff]; tauto
    rw [← e]; exact hcl
  have hne : ((closure (q '' C) ∩ s ⁻¹' {IsLocalRing.closedPoint O}) ∩ U).Nonempty := by
    obtain ⟨y, hyC, hy⟩ := hy
    have h1 : q y ∈ closure (q '' C) ∩ U := himg ▸ ⟨y, hyC, rfl⟩; exact ⟨q y, ⟨h1.1, hy⟩, h1.2⟩
  have hZkU : closure (q '' C) ∩ s ⁻¹' {IsLocalRing.closedPoint O} ⊆ U := by
    intro z hz
    by_contra hzU
    obtain ⟨w, hw, hw1, hw2⟩ := hZk U _ hUo hkU.isOpen_compl
        (fun x _ => by
          by_cases h : x ∈ U
          · exact Or.inl h
          · exact Or.inr fun h' => h h'.2)
        (by obtain ⟨x, hx1, hx2⟩ := hne; exact ⟨x, hx1, hx2⟩) ⟨z, hz, fun h => hzU h.2⟩
    exact hw2 ⟨hw, hw1⟩
  have hZU : closure (q '' C) ⊆ U := by
    intro z hz
    by_contra hzU
    have hcl : IsClosed (s '' (closure (q '' C) \ U)) := s.isClosedMap _ (hZc.sdiff hUo)
    have hsp : s z ⤳ IsLocalRing.closedPoint O :=
      (PrimeSpectrum.le_iff_specializes _ _).1 (IsLocalRing.le_maximalIdeal (s z).2.ne_top)
    obtain ⟨z', ⟨hz'Z, hz'U⟩, hz'⟩ := hsp.mem_closed hcl ⟨z, ⟨hz, hzU⟩, rfl⟩; exact hz'U (hZkU ⟨hz'Z, hz'⟩)
  rw [himg, Set.inter_eq_left.2 hZU]; exact hZc

/-- If the base admits an integral local embedding into an absolutely
integrally closed valuation ring, a nonempty proper special fibre forces
properness of the entire separated finite-type integral scheme. -/
theorem isProper_of_specialFibre {O W : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing W] [IsAbsIntegrallyClosedLocal W] [PreValuationRing W] (a : O →+* W) [IsLocalHom a]
    (ha : Function.Injective a) (integral : a.IsIntegral) {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of O)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (ne : ∃ x : X, f x = closedPoint O) (sp : IsProper (pullback.snd f (specMap (residue O)))) :
    IsProper f := by
  obtain ⟨Y,_,π,pr,sur,P,s,q,_,_,eqn⟩ := Prereqs.exists_integral_proper_modification X f
  let r := specMap (residue O)
  have : IsProper (pullback.snd (q ≫ s) r) := by
    rw [eqn, (Iso.eq_inv_comp (pullbackRightPullbackFstIso f r π)).2
      (pullbackRightPullbackFstIso_hom_snd (f := f) (g := r) (f' := π))]
    infer_instance
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := π.surjective x
  have meet : (q ≫ s) y = closedPoint O := by rw [eqn,Scheme.Hom.comp_apply,hy,hx]
  have cl := isClosed_image_closure a ha integral Y P q s Set.univ (IrreducibleSpace.isIrreducible_univ Y)
    ⟨y,by simp,meet⟩
  have : IsClosedImmersion q := .of_isPreimmersion q (by simpa using cl)
  have : IsProper (π ≫ f) := eqn ▸ inferInstanceAs (IsProper (q ≫ s))
  have : UniversallyClosed f := .of_comp_surjective π f
  exact ⟨⟩

end New.WeakNeron
