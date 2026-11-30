import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Flat base change for the structure sheaf of a modification

If a quasi-compact, quasi-separated morphism has `π_* 𝒪 = 𝒪`, so does its
pullback by a flat morphism. The flat affine section pushout computes this on
an affine basis of the new base.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
namespace New.WeakNeron.TorsionPolarization

theorem isIso_app_of_flat_baseChange {X Y Z T : Scheme.{0}} {π : X ⟶ Y} {b : Z ⟶ Y}
    {a : T ⟶ X} {q : T ⟶ Z} (h : IsPullback a q π b) [QuasiCompact π] [QuasiSeparated π]
    [Flat b] (hπ : ∀ U, IsIso (π.app U)) (V : Z.Opens) : IsIso (q.app V) := by
  let I := {W : Z.Opens // IsAffineOpen W ∧ ∃ U : Y.Opens, IsAffineOpen U ∧ W ≤ b ⁻¹ᵁ U}
  have basis : Opens.IsBasis (Set.range (fun i : I ↦ i.1)) := by
    refine Opens.isBasis_iff_nbhd.mpr fun {O x} hx ↦ ?_
    obtain ⟨U,hU,hbU,-⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (Opens.mem_top (b x))
    obtain ⟨W,hW,hxW,hle⟩ := Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
      (show x ∈ O ⊓ b ⁻¹ᵁ U from ⟨hx,hbU⟩)
    exact ⟨W,⟨⟨W,hW,U,hU,hle.trans inf_le_right⟩,rfl⟩,hxW,hle.trans inf_le_left⟩
  have onBasis (i : I) : IsIso (q.app i.1) := by
    obtain ⟨W,hW,U,hU,hWU⟩ := i
    have eqn : q ⁻¹ᵁ W = a ⁻¹ᵁ π ⁻¹ᵁ U ⊓ q ⁻¹ᵁ W := by
      rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage,
        inf_eq_right.mpr (q.preimage_mono hWU)]
    have po := (isIso_pushoutSection_iff h hWU le_rfl eqn).mp
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right h hWU le_rfl eqn hU hW
        (π.isCompact_preimage hU.isCompact) (π.isQuasiSeparated_preimage hU.isQuasiSeparated))
    rw [q.app_eq_appLE]
    exact po.isIso_inr_of_isIso (π.app_eq_appLE ▸ hπ U)
  let φ : Z.sheaf ⟶ (TopCat.Sheaf.pushforward _ q.base).obj T.sheaf := ⟨q.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis basis onBasis
  have : IsIso q.c := (TopCat.Sheaf.forget _ _).map_isIso φ
  exact inferInstanceAs (IsIso (q.c.app (op V)))

end New.WeakNeron.TorsionPolarization
