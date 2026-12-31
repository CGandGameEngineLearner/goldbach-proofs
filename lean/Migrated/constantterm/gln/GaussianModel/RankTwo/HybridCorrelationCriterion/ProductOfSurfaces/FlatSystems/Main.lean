-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.FlatProducts
import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.ApproximateIsomorphism

namespace RankTwoForms.Hybrid.Multi
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {A B B' : Multi} {n : ℕ} {ι α : Type} [Finite ι] [Finite α] {R : Set Site} {ε : ℝ}

namespace Hom
variable (f : A.Hom B) (f' : A.Hom B')

theorem fieldOver_eq (n : ℕ) : MultiSurfaceFunctions.fieldOver (A.field n) f.emb = B.field n := by
  have c ⦃ι : Type⦄ [Finite ι] (X : B.k.Sub ι) := MultiSurfaceFunctions.fieldOver_const (F := A.field n) (f := f.emb) X
  refine le_antisymm (MultiSurfaceFunctions.fieldOver_le (fun _ _ => field_const) (field_le (F := (B.field n).preimage (MultiSurfaceFunctions.map n f.emb)) (fun _ _ X => ?_) fun j _ _ Y y => ?_))
    (field_le c fun j => (f.change j).field_eq.trans_le ((A.S j).fieldOver_le (F := (MultiSurfaceFunctions.fieldOver (A.field n) f.emb).preimage (Fun.value B.k j))
      (fun _ _ X => ?_) fun _ _ Y y => ?_)) <;> rw [SubField.preimage_apply]
  · rw [MultiSurfaceFunctions.map_const]; exact field_const _
  · rw [MultiSurfaceFunctions.map_value]; exact field_value ((f.change j).field_eq.ge (Surf.fieldOver_map y))
  · rw [Fun.value_const]; exact c X
  · rw [← MultiSurfaceFunctions.map_value]; exact MultiSurfaceFunctions.fieldOver_map (field_value y)

theorem exists_presents {Y : α → (MultiSurfaceFunctions n B.k).Sub ι} (y : ∀ a, B.field n (Y a)) (c : R.Countable) (e : 0 < ε) :
    ∃ (X : _) (P : Set Site), A.field n X ∧ MultiSurfaceFunctions.Flat ε X ∧ P.Countable ∧ Disjoint R P ∧ On P X ∧
      ∀ a, ∃ C, MultiSurfaceFunctions.Presents ε (MultiSurfaceFunctions.map n f.emb X) C (Y a) ∧ ∀ U, On U (Y a) → On (U ∪ P) C :=
  (A.isFunctions n).exists_presents (f.fieldOver_eq n ▸ y) c e

end Hom

variable (A) {y : (Fin n → ℕ) → A.k.Sub ι}

end RankTwoForms.Hybrid.Multi
