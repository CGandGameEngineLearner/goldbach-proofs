import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Transfer
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.States

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength
variable {D : Data} {X : Aux D} {T : ℤ} {e : ℕ} {w v : Word} {p q : Pt}

def fromOrbit (X : Aux D) (T : ℤ) (e : ℕ) (u : Pt) : Pt :=
  let x := (u 0-D.α.eval T)/D.cX.eval T
  let y := (u 1-D.β.eval T)/D.cY.eval T
  let z := ((X.M:ℤ)*u 2 - (X.W0.eval T + X.We.eval T * e + X.Wx.eval T * x + X.Wy.eval T * y))
    / X.Wz.eval T + T^X.d*(1+e+x+y)
  ![x,y,z]

def point (X : Aux D) (T : ℤ) (e : ℕ) (w : Word) : Pt := fromOrbit X T e (orbAt D w T)

lemma link.eq (h : link X T e w p) (hB : Big D X T) : point X T e w = p := by
  have h1 : (orbAt D w T 0-D.α.eval T)/D.cX.eval T = p 0 := by
    rw [← h.1,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hB.pX.ne']
  have h2 : (orbAt D w T 1-D.β.eval T)/D.cY.eval T = p 1 := by
    rw [← h.2.1,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hB.pY.ne']
  funext i
  unfold point fromOrbit
  simp only [h1,h2,← h.2.2,wnum,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hB.pZ.ne',sub_add_cancel]
  fin_cases i <;> rfl

lemma link.det (h : link X T e w p) (h' : link X T e v p) : orbAt D w T = orbAt D v T := by
  funext i
  fin_cases i
  · exact h.1.symm.trans h'.1
  · exact h.2.1.symm.trans h'.2.1
  · exact mul_left_cancel₀ (show (X.M:ℤ) ≠ 0 by exact_mod_cast X.Mpos.ne') (h.2.2.symm.trans h'.2.2)

def period (X : Aux D) (T : ℤ) (M : ℕ) :=
  M * (D.cX.eval T).natAbs * (D.cY.eval T).natAbs * (X.Wz.eval T).natAbs

lemma period_pos (hB : Big D X T) {M : ℕ} (hm : 0 < M) : 0 < period X T M := by
  have := hB.pX;have := hB.pY;have := hB.pZ
  unfold period; positivity

set_option maxHeartbeats 1200000 in
lemma link.move {M : ℕ} (hp : link X T e w p) (hB : Big D X T)
    (h : modPt (period X T M) (orbAt D v T) = modPt (period X T M) (orbAt D w T)) :
    ∃ q, link X T e v q ∧ ∀ i, p i ≡ q i [ZMOD M] := by
  let cx := D.cX.eval T
  let cy := D.cY.eval T
  let cz := X.Wz.eval T
  have hper : (period X T M : ℤ) = M*cx*cy*cz := by
    simp [period,cx,cy,cz,abs_of_pos hB.pX,abs_of_pos hB.pY,abs_of_pos hB.pZ]
  have hd (i : I) : (M:ℤ)*cx*cy*cz ∣ orbAt D v T i - orbAt D w T i := by
    rw [← hper,← Int.modEq_iff_dvd]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h.symm i)
  obtain ⟨a,ha⟩ := hd 0
  obtain ⟨b,hb⟩ := hd 1
  obtain ⟨c,hc⟩ := hd 2
  let x := cy*a
  let y := cx*b
  let z := X.M*cx*cy*c - X.Wx.eval T*x - X.Wy.eval T*y + T^X.d*cz*(x+y)
  let q : Pt := ![p 0 + M*cz*x,p 1 + M*cz*y,p 2 + M*z]
  refine ⟨q,⟨?_,?_,?_⟩,?_⟩
  · change D.α.eval T + cx * (p 0 + M*cz*(cy*a)) = _
    have hx : D.α.eval T + cx*p 0 = orbAt D w T 0 := hp.1
    linear_combination hx - ha
  · change D.β.eval T + cy * (p 1 + M*cz*(cx*b)) = _
    have hy : D.β.eval T + cy*p 1 = orbAt D w T 1 := hp.2.1
    linear_combination hy - hb
  · have hz := hp.2.2
    simp only [q,z,wnum,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at hz ⊢
    unfold cz at hc ⊢
    linear_combination hz - (X.M:ℤ)*hc
  · intro i;rw [Int.modEq_iff_dvd]
    fin_cases i <;> simp [q,mul_assoc]

end
end SFB
