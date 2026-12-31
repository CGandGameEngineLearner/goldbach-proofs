-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.RichFields.Cancellation
import GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Cancel
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {κ : Type} [Finite κ] {S T : Set Site} {E' E G' G : Ω.Sub Unit} {X : Ω.Sub κ} {k F : SubField Ω}
  (c : Cancel S E' E)

section
variable (σ : PartialFieldEmb k Ω') (h : c.In k.toClass) (e' : k E') (e : k E)

def pmap : Cancel S (σ E') (σ E) := c.transport σ.toPHom 1 h e' e (fun x o => by simpa using σ.toPPoint.on x o) (by simp) rfl rfl

@[simp] theorem pmap_new : (c.pmap σ h e' e).new = c.new := Set.image_id _
theorem pmap_down (x : k X) : σ (c.down X) = (c.pmap σ h e' e).down (σ X) := (c.transport_down σ.toPHom _ _ _ _ _ _ _ _ x).symm

variable {σ}

theorem point_down {y : PPoint F Ω'} (ext : y.Extends σ) (x : F X) (o : On c.newᶜ X) (lo : E'.pow κ ≤ X) (hi : X ≤ E.pow κ) :
    y (c.down X) = (c.pmap σ h e' e).down (y X) := by
  have m : k.HasMap c.ψ := h.1
  have lo' : (σ E').pow κ ≤ y X := by rw [← ext.eq e', ← y.map_pow (ext.le e')]; exact y.mono (F.pow (ext.le e')) x lo
  have hi' : y X ≤ (σ E).pow κ := by rw [← ext.eq e, ← y.map_pow (ext.le e)]; exact y.mono x (F.pow (ext.le e)) hi
  apply eq_of_le_of_rk_le
  · have := ext.preimage_le (h.along (κ := κ)) (F.left x)
    rw [along, σ.onMap_comp m.right (.ofMat _), σ.onMap_right m, σ.onMap_ofMat, y.map_left x] at this
    rwa [down, down, sup_eq_left.2 lo, sup_eq_left.2 lo']
  · rw [y.rk_eq ((h.mono (P' := F.toClass) ext.le).down (ext.le e') x), c.rk_down_of_le o lo hi,
      rk_down_of_le _ (by simpa using y.on x o) lo' hi', y.rk_eq x, σ.rk_eq e, σ.rk_eq e']

include h e' e in
theorem fixes_down {y : PPoint F Ω} (fix : y.Fixes k) (x : F X) (o : On c.newᶜ X) (lo : E'.pow κ ≤ X) (hi : X ≤ E.pow κ) :
    y (c.down X) = c.down (y X) := by
  rw [c.point_down h e' e fix.extends x o lo hi]; ext; simp only [mem_down]
  rw [show (c.pmap ((SitedFieldEmbedding.id Ω).toPartialFieldEmb k) h e' e).ψ = c.ψ from PHom.onMap_eq_self _ h.1 rfl]; rfl

end

end Maass.Cancel
