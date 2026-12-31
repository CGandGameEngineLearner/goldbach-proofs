-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Length.Matrix.ChangeOfField

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}

namespace MatrixLaw
variable {A B H : Type} [Ring A] [Ring B] [FunLike H A B] [RingHomClass H A B]

def col : RIdeal A ≃o Submodule Aᵐᵒᵖ (Unit → A) := Submodule.orderIsoMapComap (LinearEquiv.funUnique Unit Aᵐᵒᵖ A).symm

theorem gauge_col (G : Gauge Aᵐᵒᵖ) (I J : RIdeal A) : G (col I) (col J) = G I J := G.map_eq (LinearEquiv.injective _) ..
theorem share_col (I J : RIdeal (𝒪 E)) : share (col I) (col J) = share I J := MatrixLaw.share_map (LinearEquiv.injective _) ..
theorem push_col (φ : H) (I : RIdeal A) : push φ (col I) = col (I.push φ) := by
  refine Eq.trans ?_ (Submodule.map_span ..).symm
  exact congrArg _ ((Set.image_image ..).trans (Set.image_image (fun b (_ : Unit) => b) φ I).symm)

theorem copy_eq_push [MulSemiringAction 𝔖 A] (g : 𝔖) (I : RIdeal A) : I.push (MulSemiringAction.toRingHom 𝔖 A g) = g • I :=
  le_antisymm ((RIdeal.push_le _).2 (by simp)) fun a m => by simpa using RIdeal.mem_push (MulSemiringAction.toRingHom 𝔖 A g) (RIdeal.mem_copy.1 m)

end MatrixLaw
end Mx

open GaussianFoundations.Laurent Mx.MatrixLaw
open scoped ENNReal

variable {E E' K : Type} [VField E] [VField E'] [OpField K] {s t : ℝ} (x : 𝒪 E →ᵣ 𝒪 E') (φ : E →ᵥ E') (j : K →ᵣ 𝒪 E) {I J : RIdeal (𝒪 E)}

namespace RIdeal

theorem Len_push (h : x.depth = .ofReal t) (p : 0 < t) : Len (I.push x) (J.push x) = .ofReal t * Len I J := by
  simpa only [push_col, gauge_col] using Mx.Len_push (X := col I) (Y := col J) x h p

theorem share_push (h : x.depth = .ofReal t) (p : 0 < t) : share (I.push x) (J.push x) = share I J := by
  simpa only [push_col, share_col] using Mx.share_push (X := col I) (Y := col J) x h p

@[simp] theorem Len_push_int : Len (I.push φ.int) (J.push φ.int) = Len I J := by simpa using Len_push φ.int (by simp) one_pos
@[simp] theorem share_push_int : share (I.push φ.int) (J.push φ.int) = share I J := share_push φ.int (by simp) one_pos

@[simp] theorem Len_copy (g : 𝔖) : Len (g • I) (g • J) = Len I J := by
  simpa only [push_col, gauge_col, Mx.MatrixLaw.copy_eq_push] using Mx.Len_push_copy (X := col I) (Y := col J) g

@[simp] theorem share_copy (g : 𝔖) : share (g • I) (g • J) = share I J := by
  simpa only [push_col, share_col, Mx.MatrixLaw.copy_eq_push] using Mx.share_push_copy (X := col I) (Y := col J) g

end RIdeal

end QuaternionForms
