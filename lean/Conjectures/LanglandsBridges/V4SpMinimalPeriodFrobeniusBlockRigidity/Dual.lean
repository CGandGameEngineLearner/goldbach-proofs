import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Defs
namespace MF
open Matrix
theorem ssDual {k H L : Type} [Field k] [Group H] [Fintype L] [DecidableEq L]
    (r : H →* Matrix L L k) (h : SS r) : SS (fun g : H => (r g⁻¹).transpose) := by
  let B : LinearMap.BilinForm k (L → k) := dotProductBilin k k
  have bn : B.Nondegenerate := by
    constructor
    · intro x hx
      funext i
      have e : dotProduct x (Pi.single i 1) = 0 := hx _
      simpa using e
    · intro x hx
      funext i
      have e : dotProduct (Pi.single i 1) x = 0 := hx _
      simpa using e
  have br : B.IsRefl := by
    intro x y h
    exact (dotProduct_comm y x).trans h
  have inv := LinearMap.BilinForm.orthogonal_orthogonal bn br
  have anti {U V : Submodule k (L → k)} (hle : U ≤ V) : B.orthogonal V ≤ B.orthogonal U :=
    fun _ hv x hx => hv x (hle hx)
  let e : Submodule k (L → k) ≃o (Submodule k (L → k))ᵒᵈ :=
    { toFun := fun U => OrderDual.toDual (B.orthogonal U)
      invFun := fun U => B.orthogonal (OrderDual.ofDual U)
      left_inv := fun U => inv U
      right_inv := fun U => congrArg OrderDual.toDual (inv (OrderDual.ofDual U))
      map_rel_iff' := by
        intro U V
        change B.orthogonal V ≤ B.orthogonal U ↔ U ≤ V
        exact ⟨fun h => by simpa only [inv] using anti h, anti⟩ }
  intro W hw
  have hW (g : H) (x : L → k) (hx : x ∈ B.orthogonal W) :
      (r g).mulVec x ∈ B.orthogonal W := by
    intro y hy
    change dotProduct y ((r g).mulVec x) = 0
    rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    exact hx _ (by simpa only [inv_inv] using hw g⁻¹ y hy)
  obtain ⟨U,hu,hc⟩ := h _ hW
  refine ⟨B.orthogonal U,?_,?_⟩
  · intro g x hx y hy
    change dotProduct y ((r g⁻¹).transpose.mulVec x) = 0
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    exact hx _ (hu g⁻¹ y hy)
  · have h' : IsCompl (B.orthogonal (B.orthogonal W)) (B.orthogonal U) :=
      (e.isCompl_iff.mp hc).ofDual
    rwa [inv] at h'
end MF
