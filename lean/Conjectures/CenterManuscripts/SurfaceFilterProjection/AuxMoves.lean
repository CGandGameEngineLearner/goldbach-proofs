import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxScale
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxRead

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

def h (b e : ℕ) (L : Tests) := 2*depth (S.timeCost b e) L + 1
def B (b e : ℕ) (L : Tests) := width S.J (depth (S.timeCost b e) L)
def Q (b e : ℕ) (L : Tests) := altMin (S.timeCost b e) L (S.h b e L) (S.B b e L + 1)

def General (b e : ℕ) (L : Tests) (t z : ℕ) :=
  ∀ {w : Word} {p : Pt}, Reduced w → Tall (S.B b e L) (w.drop (S.h b e L)) →
    S.link (S.T b e t) e w p →
    ∃ v q, S.link (S.T b e z) e v q ∧ ∀ i, p i ≡ q i [ZMOD modulus L]

def Alternating (b e : ℕ) (L : Tests) (t z : ℕ) :=
  ∀ {a u : Word} {i j : I} {n : ℕ} {p : Pt}, a.length ≤ S.h b e L →
    u.length ≤ S.B b e L + 1 → i ≠ j → S.Q b e L ≤ n →
    Reduced (tailWord a i j n u) → S.link (S.T b e t) e (tailWord a i j n u) p →
    ∃ r q, S.link (S.T b e z) e (tailWord a i j r u) q ∧ ∀ i, p i ≡ q i [ZMOD modulus L]

structure Moves where
  cut : Input → ℕ
  step : Input → ℕ
  pc : Primrec cut
  ps : Primrec step
  step_pos : ∀ x, 0 < step x
  move : ∀ {b e : ℕ} {L : Tests} {t z : ℕ}, 2 ≤ b →
    cut (e,b,L) ≤ t → cut (e,b,L) ≤ z → (t:ℤ) ≡ z [ZMOD step (e,b,L)] →
    S.General b e L t z ∧ S.Alternating b e L t z

end Sys

end
end SFD
