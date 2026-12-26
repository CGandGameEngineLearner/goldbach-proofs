import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxSystem

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Sys
variable (S : Sys)

variable {b e : ℕ} {t : ℤ} {w v : Word} {p : Pt} {L : Tests}

def point (T : ℤ) (e : ℕ) (w : Word) : Pt :=
  let u := orbAt S.D w T
  let x := (u 0 - S.A0.eval T) / S.B0.eval T
  let y := (u 1 - (S.A1.eval T + S.B1.eval T*x)) / S.B2.eval T
  let z := ((S.M:ℤ)*u 2 - (S.W0.eval T + S.We.eval T * e + S.Wx.eval T * x + S.Wy.eval T * y))
    / S.Wz.eval T
  ![x,y,z]

lemma point_eq (h : S.link (S.T b e t) e w p) : S.point (S.T b e t) e w = p := by
  have h1 : (orbAt S.D w (S.T b e t) 0-S.A0.eval (S.T b e t))/S.B0.eval (S.T b e t) = p 0 := by
    rw [← h.1,add_sub_cancel_left,Int.mul_ediv_cancel_left _ (show S.B0.eval (S.T b e t) ≠ 0 from (S.B0pos b e t).ne')]
  have h2 : (orbAt S.D w (S.T b e t) 1-(S.A1.eval (S.T b e t)+S.B1.eval (S.T b e t)*p 0))/S.B2.eval (S.T b e t) = p 1 := by
    rw [← h.2.1,add_sub_cancel_left,Int.mul_ediv_cancel_left _ (show S.B2.eval (S.T b e t) ≠ 0 from (S.B2pos b e t).ne')]
  funext i
  unfold point
  simp only [h1,h2,← h.2.2,add_sub_cancel_left,Int.mul_ediv_cancel_left _ (show S.Wz.eval (S.T b e t) ≠ 0 from (S.Wzpos b e t).ne')]
  fin_cases i <;> rfl

def group (b e : ℕ) (t : ℤ) (L : Tests) :=
  let T := S.T b e t
  modulus L * (S.B0.eval T).natAbs * (S.B2.eval T).natAbs * (S.Wz.eval T).natAbs

lemma group_pos (b e : ℕ) (t : ℤ) (L : Tests) : 0 < S.group b e t L := by
  have h1 : 0 < S.B0.eval (S.T b e t) := S.B0pos b e t
  have h2 : 0 < S.B2.eval (S.T b e t) := S.B2pos b e t
  have h3 : 0 < S.Wz.eval (S.T b e t) := S.Wzpos b e t
  have := modulus_pos L
  simp only [group];positivity

-- Triangular analogue of SurfaceFilterBarrier.Read.link.move.
set_option maxHeartbeats 1200000 in
lemma move (hp : S.link (S.T b e t) e w p)
    (h : modPt (S.group b e t L) (orbAt S.D v (S.T b e t)) =
         modPt (S.group b e t L) (orbAt S.D w (S.T b e t))) :
    ∃ q, S.link (S.T b e t) e v q ∧ ∀ i, p i ≡ q i [ZMOD modulus L] := by
  let T := S.T b e t
  let M := modulus L
  let cx := S.B0.eval T
  let cy := S.B2.eval T
  let cz := S.Wz.eval T
  have h1 : 0 < S.B0.eval T := S.B0pos b e t
  have h2 : 0 < S.B2.eval T := S.B2pos b e t
  have h3 : 0 < S.Wz.eval T := S.Wzpos b e t
  have hper : (S.group b e t L : ℤ) = M*cx*cy*cz := by
    unfold T at h1 h2 h3
    simp [group,cx,cy,cz,T,M,abs_of_pos h1,abs_of_pos h2,abs_of_pos h3]
  have hd (i : I) : (M:ℤ)*cx*cy*cz ∣ orbAt S.D v T i - orbAt S.D w T i := by
    rw [← hper,← Int.modEq_iff_dvd]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h.symm i)
  obtain ⟨a,ha⟩ := hd 0
  obtain ⟨d,hb⟩ := hd 1
  obtain ⟨c,hc⟩ := hd 2
  let x := cy*a
  let y := cx*d-S.B1.eval T*a
  let z := S.M*cx*cy*c - S.Wx.eval T*x - S.Wy.eval T*y
  let q : Pt := ![p 0 + M*cz*x,p 1 + M*cz*y,p 2 + M*z]
  refine ⟨q,⟨?_,?_,?_⟩,?_⟩
  · change S.A0.eval T + cx * (p 0 + M*cz*(cy*a)) = orbAt S.D v T 0
    have hx : S.A0.eval T + cx*p 0 = orbAt S.D w T 0 := hp.1
    linear_combination hx - ha
  · change S.A1.eval T + S.B1.eval T*(p 0 + M*cz*(cy*a)) + cy * (p 1 + M*cz*y) =
      orbAt S.D v T 1
    have hy : S.A1.eval T + S.B1.eval T*p 0 + cy*p 1 = orbAt S.D w T 1 := hp.2.1
    unfold y
    linear_combination hy - hb
  · have hz := hp.2.2
    simp only [q,z,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] at hz ⊢
    unfold cz T at hc ⊢
    linear_combination hz - (S.M:ℤ)*hc
  · intro i;rw [Int.modEq_iff_dvd]
    fin_cases i <;> simp [q,M,mul_assoc]

end Sys

end
end SFD
