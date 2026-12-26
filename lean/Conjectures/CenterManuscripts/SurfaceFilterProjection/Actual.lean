import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Observe
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Recover

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

lemma op_actual (z : A.I → ℤ) (i j : Fin 3) (a : A.R[X]) (n : A.I → ℕ)
    (hn : A.π S.G z (a.eval (A.zz z)) = A.π S.G z (A.natZ n)) :
    (A.π S.G z).mapMatrix ((evalRingHom (A.zz z)).mapMatrix (op S.G.m (S.cyc A.R i j) a)) =
      (A.π S.G z).mapMatrix (A.mw S.G z (fun k => alt i j (2*n k))) := by
  let φ := evalRingHom (A.zz z)
  have h1 : (A.π S.G z).mapMatrix (φ.mapMatrix 1) =
      (A.π S.G z).mapMatrix (A.mw S.G z (fun _ => [])) := by rw [A.mw_nil,map_one]
  have hc : φ.mapMatrix (S.cyc A.R i j) = (atP (A.zz z)).mapMatrix (loopM S.G i j) := by
    rw [cyc,loopM,map_cycle,map_cycle];rfl
  have h := A.observe S ℚ z _ _ i j n φ _ hn _ _ _ h1 h1 hc
  simp only [List.nil_append,List.append_nil] at h
  rw [← h]
  apply congrArg (A.π S.G z).mapMatrix
  apply Matrix.ext;intro r s
  exact (eval₂_at_apply φ a (p:=windowR ℚ S.G.m 1 (S.cyc A.R i j) 1 r s)).symm

lemma action_actual (z : A.I → ℤ) (a c : A.R[X]) (n r : A.I → ℕ)
    (hn : A.π S.G z (a.eval (A.zz z)) = A.π S.G z (A.natZ n))
    (hr : A.π S.G z (c.eval (A.zz z)) = A.π S.G z (A.natZ r))
    (w : A.I → Word) (B : WMat A.R) (hb : A.Tracks S.G w B) (k : Fin 3) :
    A.π S.G z ((action S.G.m (S.cyc A.R 0 2) (S.cyc A.R 1 2) a c (fun j => B j 2) k).eval (A.zz z)) =
    A.π S.G z (A.nu S.G z (fun l => alt 0 2 (2*n l) ++ alt 1 2 (2*r l) ++ w l) k) := by
  rw [← A.nu_mw S, A.mw_mul,A.mw_mul]
  let U := op S.G.m (S.cyc A.R 0 2) a
  let V := op S.G.m (S.cyc A.R 1 2) c
  change (A.π S.G z).mapMatrix ((evalRingHom (A.zz z)).mapMatrix (U*V*B)) k 2 =
    (A.π S.G z).mapMatrix (_ * _ * A.mw S.G z w) k 2
  have ha := A.op_actual S z 0 2 a n hn
  have hc := A.op_actual S z 1 2 c r hr
  simp only [U,V,map_mul,ha,hc,A.πtracks S.G z w B hb]


end Frame

end
end SFP
