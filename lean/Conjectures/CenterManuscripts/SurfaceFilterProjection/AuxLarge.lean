import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxTilt

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

def old : Aux R.D := Classical.choice (aux_exists R.D R.good)
def V0 := R.W0 - R.gx * R.D.α - R.gy * R.D.β
def Vg := R.V0 - (R.M : ℤ[X]) * (R.D.γ + R.D.S)
def d := R.V0.natDegree + R.We.natDegree + R.gx.natDegree + R.gy.natDegree + R.Vg.natDegree + 2
def lenCost := R.Wz.natDegree + 1

structure Large (T : ℤ) : Prop where
  base : Big R.D R.old T
  seed : Sg R.D T < KS R.D T
  cα : (R.M:ℤ) * R.D.α.eval T < R.D.S.eval T
  cβ : (R.M:ℤ) * R.D.β.eval T < R.D.S.eval T
  cγ : (R.M:ℤ) * R.D.γ.eval T < R.D.S.eval T
  pZ : 0 < R.Wz.eval T
  uZ : R.Wz.eval T ≤ T ^ R.lenCost
  s0 : 2 * |R.V0.eval T| ≤ T ^ R.d * R.Wz.eval T
  se : 2 * |R.We.eval T| ≤ T ^ R.d * R.Wz.eval T
  sx : 2 * |R.gx.eval T| ≤ T ^ R.d * R.Wz.eval T
  sy : 2 * |R.gy.eval T| ≤ T ^ R.d * R.Wz.eval T
  rZ : RatioC R.D R.Wz 0 T
  f0 : FB R.V0 R.Wz R.d T
  fe : FB R.We R.Wz R.d T
  fx : FB R.gx R.Wz R.d T
  fy : FB R.gy R.Wz R.d T
  fg : FB R.Vg R.Wz R.d T

-- Specialization of the asymptotic bounds in SurfaceDigitLength.Big.
lemma large : Ev R.Large := by
  let D := R.D
  have hD := R.good
  have e1 := ev_big hD ⟨hD.cX_lc,hD.cY_lc,hD.wz_lc,hD.wz_lt⟩ R.old
  obtain ⟨_,g1,g2,g3,g4⟩ := degs hD
  have e2 := ev_lt (lo_KS hD) (ob_Sg hD) (by omega)
  have lS := lo_poly R.D.S (by rw [hD.S_monic.leadingCoeff];exact one_pos)
  have e3 : Ev (fun T => (R.M:ℤ) * R.D.α.eval T < R.D.S.eval T) :=
    ev_lt lS (ob_mul (ob_const _) (ob_poly R.D.α)) (by have := hD.α_lt;omega)
  have e4 : Ev (fun T => (R.M:ℤ) * R.D.β.eval T < R.D.S.eval T) :=
    ev_lt lS (ob_mul (ob_const _) (ob_poly R.D.β)) (by have := hD.β_lt;omega)
  have e5 : Ev (fun T => (R.M:ℤ) * R.D.γ.eval T < R.D.S.eval T) :=
    ev_lt lS (ob_mul (ob_const _) (ob_poly R.D.γ)) (by have := hD.γ_lt;omega)
  have lz : 0 < R.Wz.leadingCoeff := by
    rw [Wz,(hD.S_monic.mul R.H_monic).leadingCoeff];exact one_pos
  have e6 := lo_pos (lo_poly R.Wz lz)
  have e7 := ev_le_pow (ob_poly R.Wz)
  have hd : R.d = R.V0.natDegree + R.We.natDegree + R.gx.natDegree + R.gy.natDegree +
    R.Vg.natDegree + 2 := rfl
  have e8 := ev_small R.V0 R.Wz lz R.d (by omega)
  have e9 := ev_small R.We R.Wz lz R.d (by omega)
  have e10 := ev_small R.gx R.Wz lz R.d (by omega)
  have e11 := ev_small R.gy R.Wz lz R.d (by omega)
  have e12 : Ev (RatioC R.D R.Wz 0) :=
    ev_ratio R.D.K R.Wz 0 (AE R.D) (KS R.D) R.D.c.natDegree (lcK hD) lz R.H_lt
      (ob_AE hD) (by omega) (lo_KS hD) (by rw [natDegree_zero];omega)
  have e13 : Ev (FB R.V0 R.Wz R.d) := ev_fB R.V0 R.Wz lz R.d (by omega)
  have e14 : Ev (FB R.We R.Wz R.d) := ev_fB R.We R.Wz lz R.d (by omega)
  have e15 : Ev (FB R.gx R.Wz R.d) := ev_fB R.gx R.Wz lz R.d (by omega)
  have e16 : Ev (FB R.gy R.Wz R.d) := ev_fB R.gy R.Wz lz R.d (by omega)
  have e17 : Ev (FB R.Vg R.Wz R.d) := ev_fB R.Vg R.Wz lz R.d (by omega)
  obtain ⟨t,ht⟩ := ev_and e1 (ev_and e2 (ev_and e3 (ev_and e4 (ev_and e5 (ev_and e6
    (ev_and e7 (ev_and e8 (ev_and e9 (ev_and e10 (ev_and e11 (ev_and e12
    (ev_and e13 (ev_and e14 (ev_and e15 (ev_and e16 e17)))))))))))))))
  refine ⟨t,fun T hT => ?_⟩
  obtain ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17⟩ := ht T hT
  exact ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17⟩

def t0 := (max R.large.choose 2).toNat
lemma t2 : 2 ≤ R.t0 := by unfold t0;omega
lemma big {T : ℤ} (hT : (R.t0:ℤ) ≤ T) : R.Large T :=
  R.large.choose_spec T (by unfold t0 at hT;omega)

end Tilt

end
end SFD
