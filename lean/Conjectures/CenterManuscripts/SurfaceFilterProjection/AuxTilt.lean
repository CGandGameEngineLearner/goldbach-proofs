import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxSystem

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial

structure Tilt where
  D : Data
  good : D.Good (fun _ => True)
  L : ℤ[X]
  g0 : ℤ[X]
  ge : ℤ[X]
  gx : ℤ[X]
  gy : ℤ[X]
  H : ℤ[X]
  M : ℕ
  Mpos : 0 < M
  H_monic : H.Monic
  H_ne : ∀ t : ℤ, H.eval t ≠ 0
  H_lt : (D.S * H).natDegree < D.K.natDegree

namespace Tilt
variable (R : Tilt)
def B1 := R.D.cX * R.L
def W0 := R.M * R.D.γ + R.D.S * R.g0
def We := R.D.S * R.ge
def Wx := R.D.cX * (R.gx + R.gy*R.L)
def Wy := R.D.cY * R.gy
def Wz := R.D.S * R.H
def raw (T : ℤ) (e : ℕ) (w : Word) (p : Pt) :=
  R.D.α.eval T + R.D.cX.eval T * p 0 = orbAt R.D w T 0 ∧
  R.D.β.eval T + R.B1.eval T * p 0 + R.D.cY.eval T * p 1 = orbAt R.D w T 1 ∧
  R.W0.eval T + R.We.eval T * e + R.Wx.eval T * p 0 + R.Wy.eval T * p 1 + R.Wz.eval T * p 2 =
    (R.M : ℤ) * orbAt R.D w T 2

def Sound (W : ℕ → Prop) (c r : ℕ) := ∀ {e : ℕ} {w : Word} {T : ℤ} {p : Pt},
  Reduced w → (c:ℤ)*(1+e+(w.length:ℤ))^r < T → R.raw T e w p → W e
def Complete (W : ℕ → Prop) := ∀ e, W e → ∀ n : ℕ, ∃ (w : Word) (f : I → ℤ[X]),
  Reduced w ∧ n ≤ w.length ∧ ∀ T : ℤ, R.raw T e w (fun i => (f i).eval T)
def Lifts (c r : ℕ) := ∀ {e : ℕ} {w : Word} {T : ℤ} {p : Pt},
  Reduced w → (c:ℤ)*(1+e+(w.length:ℤ))^r < T → R.raw T e w p →
  ∃ f : I → ℤ[X], ∀ t : ℤ, R.raw t e w (fun i => (f i).eval t)

end Tilt

end
end SFD
