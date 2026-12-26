import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Input

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial hiding map_dvd
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

lemma reprNat (d a : A.Z) (hd : A.iZ d ≠ 0) :
    ∃ n : A.I → ℕ, A.iZ d ∣ A.iZ a - A.natZ n := by
  induction d,a using Germ.inductionOn₂ with | _ d a =>
  have hh : ∀ᶠ i in A.U.toFilter, d i ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    have he : A.z d = 0 := A.zeq.mpr h
    exact hd ((congrArg A.iZ he).trans A.iZ.map_zero)
  let n := fun i => (a i % d i).toNat
  refine ⟨n,?_⟩
  change A.iZ (A.z d) ∣ A.iZ (A.z a) - A.iZ (A.z fun i => (n i:ℤ))
  rw [← map_sub]
  apply map_dvd
  change A.z d ∣ A.z (fun i => a i - n i)
  apply A.zdvd.mpr
  filter_upwards [hh] with i hi
  rw [show (n i:ℤ) = a i % d i by exact Int.toNat_of_nonneg (Int.emod_nonneg _ hi)]
  exact ⟨a i / d i,by have := Int.emod_add_mul_ediv (a i) (d i);omega⟩

lemma realize {t z : A.I → ℤ} (ht : A.Close (A.zz t) (A.zz z)) (hne : A.zz t ≠ A.zz z)
    {p : A.R[X]} {n : A.I → ℕ} (hp : p.eval (A.zz t) = A.natZ n) :
    ∃ r : A.I → ℕ, A.Close (A.natZ n) (A.natZ r) ∧ A.π S.G z (p.eval (A.zz z)) = A.π S.G z (A.natZ r) := by
  have h := A.eval_res (A.close_res ht).symm p
  rw [hp] at h
  obtain ⟨a,ha⟩ := A.pick (y:=A.z fun i => (n i:ℤ)) h
  let d := (A.z t - A.z z) * A.z (fun i => S.G.F.eval (z i))^S.G.m
  have hd : A.iZ d = (A.zz t-A.zz z)*atP (A.zz z) S.G.F^S.G.m := by
    unfold d;rw [map_mul,map_sub,map_pow,A.at_family];rfl
  obtain ⟨r,hr⟩ := A.reprNat d a (by rw [hd];exact mul_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero _ (A.nz S z)))
  rw [hd,ha] at hr
  refine ⟨r,A.close_dvd ht ?_,(A.πeq _ _ _ _).mpr ((dvd_mul_left _ _).trans hr)⟩
  rw [← hp]
  convert dvd_add (SFD.Alt.eval_dvd (x:=A.zz t) (y:=A.zz z) p)
    ((dvd_mul_right _ _).trans hr) using 1;ring


end Frame

end
end SFP
