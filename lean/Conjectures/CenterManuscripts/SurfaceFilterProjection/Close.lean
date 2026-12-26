import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Family

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

def Close (t z : A.R) :=
  ∀ d : A.I → ℤ, A.B (A.z d) →
    ∃ x ∈ A.J, t - z = A.zz (fun i => (((d i).natAbs^3).factorial:ℤ)) * x

lemma close_res {t z : A.R} (h : A.Close t z) : A.res t = A.res z := by
  obtain ⟨x,hx,he⟩ := h (fun _ => 0) A.b0
  rw [A.eqJ,he]; exact Ideal.mul_mem_left _ _ hx

lemma close_dvd {t z a b : A.R} (h : A.Close t z) (hd : t-z ∣ a-b) : A.Close a b := by
  obtain ⟨y,hy⟩ := hd
  intro d hd
  obtain ⟨x,hx,he⟩ := h d hd
  exact ⟨x*y,Ideal.mul_mem_right _ _ hx,by rw [hy,he,mul_assoc]⟩


end Frame

end
end SFP
