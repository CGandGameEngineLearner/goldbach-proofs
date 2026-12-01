import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-! # Pairing holomorphic families over an affine base -/

noncomputable section

open CategoryTheory AlgebraicGeometry New PointFn Topology Filter CartesianMonoidalCategory
  MonoidalCategory

namespace New

/-- Two holomorphic families give a holomorphic family on the fibre product.
On products of affine charts the two rings of sections generate the ring
of the product, and evaluation of both subrings is analytic. -/
theorem HolomorphicAt.pair_over_spec {V : Type} [FinComplexSpace V] {R : CommRingCat}
    {X Y : Over (Spec R)} {b : Spec (CommRingCat.of ℂ) ⟶ Spec R}
    {φ : V → (Over.mk b ⟶ X)} {ψ : V → (Over.mk b ⟶ Y)} {z : V}
    (hφ : HolomorphicAt (fun w ↦ (φ w).left) z) (hψ : HolomorphicAt (fun w ↦ (ψ w).left) z) :
    HolomorphicAt (fun w ↦ (lift (φ w) (ψ w)).left) z := by
  obtain ⟨U, hU, hx⟩ : ∃ U : X.left.Opens, IsAffineOpen U ∧ LandsIn (φ z).left U := by
    simpa [landsIn_iff_mem] using
      exists_isAffineOpen_mem_and_subset (x := (φ z).left (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  obtain ⟨W, hW, hy⟩ : ∃ W : Y.left.Opens, IsAffineOpen W ∧ LandsIn (ψ z).left W := by
    simpa [landsIn_iff_mem] using
      exists_isAffineOpen_mem_and_subset (x := (ψ z).left (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  let p := (fst X Y).left
  let q := (snd X Y).left
  let D := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ W
  let e (w : V) := (lift (φ w) (ψ w)).left
  have px (w) : e w ≫ p = (φ w).left := by simp [e, p]
  have qy (w) : e w ≫ q = (ψ w).left := by simp [e, q]
  have near : ∀ᶠ w in 𝓝 z, LandsIn (e w) D := by
    filter_upwards [(hφ (isRegularOn_ofSection 0) hx).1, (hψ (isRegularOn_ofSection 0) hy).1] with w h k
    exact landsIn_inf.mpr ⟨landsIn_preimage.mpr ((px w).symm ▸ h), landsIn_preimage.mpr ((qy w).symm ▸ k)⟩
  have sq : IsPullback p q X.hom Y.hom := IsPullback.of_hasPullback ..
  let T : (Spec R).Opens := ⊤
  have hu : U ≤ X.hom ⁻¹ᵁ T := by simp [T]
  have hw : W ≤ Y.hom ⁻¹ᵁ T := by simp [T]
  have ht : IsAffineOpen T := isAffineOpen_top _
  have : IsAffine U := hU
  have : IsAffine W := hW
  have : IsAffine T := ht
  have aff : IsAffineOpen D := .of_isIso (Scheme.Hom.isPullback_resLE sq hw hu (show D = _ from rfl)).isoPullback.hom
  have iso := isIso_pushoutSection_of_isAffineOpen sq hw hu (show D = _ from rfl) ht hW hU
  have gen := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    ((isIso_pushoutSection_iff sq hw hu (show D = _ from rfl)).mp iso)
  let eval (s : Γ((X ⊗ Y).left, D)) (w : V) := ofSection s (.of ℂ) (e w)
  let B : Subring Γ((X ⊗ Y).left, D) := {
    carrier := {s | AnalyticAt ℂ (eval s) z}
    one_mem' := (analyticAt_const (v := (1 : ℂ))).congr (near.mono fun w h ↦ by simp [eval, ofSection_eq h])
    zero_mem' := (analyticAt_const (v := (0 : ℂ))).congr (near.mono fun w h ↦ by simp [eval, ofSection_eq h])
    add_mem' := fun {s t} hs ht ↦ (hs.add ht).congr (near.mono fun w h ↦ by simp [eval, ofSection_eq h])
    mul_mem' := fun {s t} hs ht ↦ (hs.mul ht).congr (near.mono fun w h ↦ by simp [eval, ofSection_eq h])
    neg_mem' := fun {s} hs ↦ hs.neg.congr (near.mono fun w h ↦ by simp [eval, ofSection_eq h]) }
  have top : B = ⊤ := by
    apply top_unique
    rw [← gen, Subring.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s,rfl⟩)
    · exact (hφ (isRegularOn_ofSection s) hx).2.congr (near.mono fun w h ↦ by
        simp only [eval, ofSection_appLE p _ _ h, px])
    · exact (hψ (isRegularOn_ofSection s) hy).2.congr (near.mono fun w h ↦ by
        simp only [eval, ofSection_appLE q _ _ h, qy])
  exact HasGermAt.of_affine aff near (fun s ↦ show s ∈ B from top ▸ Subring.mem_top s)

/-- Pair holomorphic families of complex points. -/
theorem HolomorphicAt.pair {V : Type} [FinComplexSpace V]
    {X Y : Over (Spec (CommRingCat.of ℂ))} {φ : V → ComplexPoint X} {ψ : V → ComplexPoint Y} {z : V}
    (hφ : HolomorphicAt (fun w ↦ (φ w).left) z) (hψ : HolomorphicAt (fun w ↦ (ψ w).left) z) :
    HolomorphicAt (fun w ↦ (lift (φ w) (ψ w)).left) z :=
  HolomorphicAt.pair_over_spec hφ hψ

end New
