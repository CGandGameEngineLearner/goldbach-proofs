import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxTilt
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxMoves

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

variable (S : Sys)

def General (b e : ℕ) (L : Tests) (t z : ℕ) :=
  ∀ {w : Word} {p : Pt}, Reduced w → Tall (S.B b e L) (w.drop (S.h b e L)) →
    R.raw (S.T b e t) e w p →
    ∃ v q, R.raw (S.T b e z) e v q ∧ ∀ i, p i ≡ q i [ZMOD modulus L]

def Alternating (b e : ℕ) (L : Tests) (t z : ℕ) :=
  ∀ {a u : Word} {i j : I} {n : ℕ} {p : Pt}, a.length ≤ S.h b e L →
    u.length ≤ S.B b e L + 1 → i ≠ j → S.Q b e L ≤ n →
    Reduced (tailWord a i j n u) → R.raw (S.T b e t) e (tailWord a i j n u) p →
    ∃ r q, R.raw (S.T b e z) e (tailWord a i j r u) q ∧ ∀ i, p i ≡ q i [ZMOD modulus L]

structure Moves where
  cut : Input → ℕ
  step : Input → ℕ
  pc : Primrec cut
  ps : Primrec step
  step_pos : ∀ x, 0 < step x
  move : ∀ {b e : ℕ} {L : Tests} {t z : ℕ}, 2 ≤ b →
    cut (e,b,L) ≤ t → cut (e,b,L) ≤ z → (t:ℤ) ≡ z [ZMOD step (e,b,L)] →
    R.General S b e L t z ∧ R.Alternating S b e L t z

end Tilt

end
end SFD
