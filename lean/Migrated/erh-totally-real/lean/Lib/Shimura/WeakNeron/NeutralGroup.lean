import Lib.Shimura.WeakNeron.Birational.PermutedMembers
import Lib.Shimura.WeakNeron.Group.StrictGroup
import Lib.Shimura.WeakNeron.StrictModel.Strictification

/-! # The neutral smooth group model of a projective abelian variety -/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
namespace New.WeakNeron

/-- Globalize the birational law on a weak Néron family. The resulting smooth
separated group contains a fixed positive multiple of every rational point. -/
theorem exists_neutral_group_model (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
    [Algebra R K] (hS : SH R K) (A : Over (Spec (.of K))) [IsAbelianScheme A]
    (n : ℕ) (M : Fin n → Model R A) (irr : ∀ i, (M i).Irr) (lifts : HasWeakNeronLifting M) :
    ∃ (G : Model R A) (_ : AddObj G.Y) (π : (Over.map (specMap (algebraMap R K))).obj A ⟶ G.Y),
      π.left = G.j ∧ ModelDescent.AdditiveModelChange _ π ∧ GeometricallyConnected G.Y.hom ∧
      ∃ c : ℕ, 1 ≤ c ∧ ∀ a : 𝟙_ _ ⟶ A, ∃ t : 𝟙_ _ ⟶ G.Y,
        specMap (algebraMap R K) ≫ t.left = (c • a).left ≫ π.left := by
  obtain ⟨N,hN,c,hc,moves⟩ := exists_weakNeronModel_birational_groupLaw R K hS A n M irr lifts
  obtain ⟨N',hN',le⟩ := exists_strict_le R K hS A N hN
  obtain ⟨G,_,π,e,hπ,conn,h⟩ := exists_group_of_strict R K hS A N' hN'
  refine ⟨G,inferInstance,π,e,hπ,conn,c,hc,fun a ↦ ?_⟩
  rw [e]
  apply h
  have f := GI.genIso_of_le hN'.1.1.1 le
  have i := GI.genIso_inv (f := Iso.refl A) f
  simpa using GI.genIso_comp hN.1 (GI.genIso_comp hN.1 f (moves a)) i

end New.WeakNeron
