import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Realize
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Rotation

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

lemma family_res (x y : A.I → ℤ) : A.res (A.familyZ x) = A.res (A.familyZ y) ↔
    ∀ d : A.I → ℤ, A.B (A.z d) → A.z d ≠ 0 →
      ∀ᶠ i in A.U.toFilter, x i ≡ y i [ZMOD d i] := by
  rw [eq_comm,A.eqJ]
  change A.iZ (A.z y) - A.iZ (A.z x) ∈ A.J ↔ _
  rw [← map_sub]
  simp only [Int.modEq_iff_dvd]
  constructor
  · intro h d hd he
    exact (A.zdvd (x:=d) (y:=fun i => y i - x i)).mp (A.dvdJ h hd he)
  intro h d hd he
  induction d using Germ.inductionOn with | _ d =>
  obtain ⟨a,ha⟩ := A.zdvd.mpr (h d hd he)
  exact ⟨a,congrArg A.iZ ha⟩

lemma change_t {t z : A.I → ℤ} (ht : A.Close (A.zz t) (A.zz z)) (w : A.I → Word) (k : Fin 3) :
    A.res (A.nu S.G t w k) = A.res (A.nu S.G z w k) := by
  apply (A.family_res _ _).mpr
  intro d hd he
  filter_upwards [(A.family_res t z).mp (A.close_res ht) d hd he] with i hi
  exact SFB.Setup.eval_mod hi _

lemma change_n (t : A.I → ℤ) (a u : A.I → Word) (i j : Fin 3) {n r : A.I → ℕ}
    (hr : A.Close (A.natZ n) (A.natZ r)) (k : Fin 3) :
    A.res (A.nu S.G t (fun l => a l ++ alt i j (2*n l) ++ u l) k) =
      A.res (A.nu S.G t (fun l => a l ++ alt i j (2*r l) ++ u l) k) := by
  apply (A.family_res _ _).mpr
  intro d hd he
  obtain ⟨x,hx,h⟩ := hr d hd
  obtain ⟨b,hb⟩ := A.intJ hx
  let f := fun l => (((d l).natAbs ^ 3).factorial:ℤ)
  change A.iZ (A.z fun l => (n l:ℤ)) - A.iZ (A.z fun l => (r l:ℤ)) = A.iZ (A.z f)*x at h
  rw [hb,← map_mul,← map_sub] at h
  have hh : A.z f ∣ A.z (fun l => (n l:ℤ) - r l) := ⟨b,A.iZ_inj h⟩
  have hp : ∀ᶠ l in A.U.toFilter, d l ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun h => he (A.zeq.mpr h))
  filter_upwards [A.zdvd.mp hh,hp] with l hl hp
  have hs := rotation S.G S.ok (a l) (u l) i j (n l) (r l) (t l) (d l).natAbs
    (Int.natAbs_pos.mpr hp) (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hl)) k
  rw [Int.modEq_iff_dvd,Int.natCast_natAbs,abs_dvd] at hs
  exact Int.modEq_iff_dvd.mpr hs


end Frame

end
end SFP
