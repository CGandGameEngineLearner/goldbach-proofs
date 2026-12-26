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

abbrev φK (t : A.I → ℤ) := (aeval (A.zz t) : A.K[X] →ₐ[A.K] A.R).toRingHom

lemma trackK (t : A.I → ℤ) (w : A.I → Word) (B : WMat A.K)
    (hb : A.Tracks S.G w (A.embedP.mapMatrix B)) :
    (A.π S.G t).mapMatrix ((A.φK t).mapMatrix B) = (A.π S.G t).mapMatrix (A.mw S.G t w) := by
  rw [← A.πtracks S.G t w _ hb]
  apply congrArg (A.π S.G t).mapMatrix
  apply Matrix.ext;intro r s
  change aeval (A.zz t) (B r s) = (A.embedP (B r s)).eval (A.zz t)
  rw [A.embedP_map,eval_map];rfl

lemma repeat_actual (t : A.I → ℤ) (a u : A.I → Word) (i j : Fin 3) (n : A.I → ℕ)
    (x : A.R) (hx : A.π S.G t x = A.π S.G t (A.natZ n))
    (U V : WMat A.K) (hu : A.Tracks S.G a (A.embedP.mapMatrix U))
    (hv : A.Tracks S.G u (A.embedP.mapMatrix V)) (k : Fin 3) :
    A.π S.G t (SFD.Alt.val (A.zz t) x (window S.G.m U (S.cyc A.K i j) V k 2)) =
    A.π S.G t (A.nu S.G t (fun l => a l ++ alt i j (2*n l) ++ u l) k) := by
  have hc : (A.φK t).mapMatrix (S.cyc A.K i j) = (atP (A.zz t)).mapMatrix (loopM S.G i j) := by
    rw [cyc,loopM,map_cycle,map_cycle]
    simp only [φK,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,baseAt]
  have h := A.observe S A.K t a u i j n (A.φK t) x hx _ _ _
    (A.trackK S t a U hu) (A.trackK S t u V hv) hc
  rw [← A.nu_mw S]
  exact congrFun (congrFun h k) 2


end Frame

end
end SFP
