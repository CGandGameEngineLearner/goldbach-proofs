import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Count

/-!
Clear rational denominators and the inverse affine substitution in a fixed polynomial test.
Its numerator is integral on all orbits, including those without integral affine preimages.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}
variable {W : ℕ → Prop} {S : Setup W} {e b : ℕ} {s t : ℤ} {p : Pt}

open Polynomial
inductive Form where
  | time
  | coord : I → Form
  | pol : Polynomial ℤ → Form
  | plus : Form → Form → Form
  | times : Form → Form → Form

def Form.val (t T : ℤ) (p : Pt) : Form → ℤ
  | time => t
  | coord i => p i
  | pol P => P.eval T
  | plus f g => val t T p f + val t T p g
  | times f g => val t T p f * val t T p g

def run (S : Setup W) (b e : ℕ) (w : Word) (t : ℤ) :=
  Form.val t (S.T b e t) (orbAt S.D w (S.T b e t))

lemma form_poly (S : Setup W) (b e : ℕ) (w : Word) (f : Form) :
    ∃ P : Polynomial ℤ, ∀ t, run S b e w t f = P.eval t := by
  let R : Polynomial ℤ := C (b:ℤ) + C (S.C:ℤ)*(1+C (e:ℤ)+X^2)^S.A
  have hr (t : ℤ) : R.eval t = S.T b e t := by simp [R,Setup.T,Tv]
  induction f with
  | time => exact ⟨X,by simp [run,Form.val]⟩
  | coord i =>
    refine ⟨(S.D.orb w i).comp R,fun t => ?_⟩
    rw [eval_comp,hr,SurfaceDigitLength.orb_eval]; rfl
  | pol P => exact ⟨P.comp R,by intro t;rw [eval_comp,hr];rfl⟩
  | plus f g ih ig =>
    obtain ⟨P,hP⟩ := ih;obtain ⟨Q,hQ⟩ := ig
    exact ⟨P+Q,fun t => by rw [eval_add,← hP,← hQ];rfl⟩
  | times f g ih ig =>
    obtain ⟨P,hP⟩ := ih;obtain ⟨Q,hQ⟩ := ig
    exact ⟨P*Q,fun t => by rw [eval_mul,← hP,← hQ];rfl⟩

lemma form_mod (f : Form) (t T : ℤ) (p q : Pt) (h : modPt M p = modPt M q) :
    (Form.val t T p f:ZMod M) = (Form.val t T q f:ZMod M) := by
  induction f with
  | time | pol => rfl
  | coord i => exact congrFun h i
  | plus f g ih ig => rw [Form.val,Form.val,Int.cast_add,Int.cast_add,ih,ig]
  | times f g ih ig => rw [Form.val,Form.val,Int.cast_mul,Int.cast_mul,ih,ig]

open Form SIO
lemma coord_form (S : Setup W) (b e : ℕ) (i : Fin 4) :
    ∃ f g : Form, ∀ (w : Word) (t : ℤ) (p : Pt), link S.X (S.T b e t) e w p →
      run S b e w t g ≠ 0 ∧ run S b e w t f = run S b e w t g * extend t p i := by
  fin_cases i
  · exact ⟨time,pol 1,by intro w t p _;simp [run,Form.val,extend]⟩
  · refine ⟨plus (coord 0) (pol (-S.D.α)),pol S.D.cX,fun w t p h => ⟨S.good.cX_ne _,?_⟩⟩
    change orbAt S.D w (S.T b e t) 0 + (-S.D.α).eval _ = S.D.cX.eval (S.T b e t) * p 0
    rw [← h.1,eval_neg];ring
  · refine ⟨plus (coord 1) (pol (-S.D.β)),pol S.D.cY,fun w t p h => ⟨S.good.cY_ne _,?_⟩⟩
    change orbAt S.D w (S.T b e t) 1 + (-S.D.β).eval _ = S.D.cY.eval (S.T b e t) * p 1
    rw [← h.2.1,eval_neg];ring
  let A := S.X
  refine ⟨plus (times (pol (pc1 A)) (coord 0))
    (plus (plus (times (pol (pc2 A)) (coord 1)) (times (pol (pc3 A)) (coord 2)))
      (plus (pol (pc4a A)) (times (pol (C (e:ℤ))) (pol (pc4b A))))),
      pol (pden A),?_⟩
  intro w t p h
  constructor
  · change (pden S.X).eval (S.T b e t) ≠ 0
    simp only [pden,eval_mul]
    have B := S.size b e t
    exact (mul_pos (mul_pos B.pX B.pY) B.pZ).ne'
  · have h1 := identity_z h
    change _ = _ * p 2
    simp only [run,Form.val,eval_C,A,pc1,eval_mul,eval_sub,eval_pow,eval_X]
    linear_combination -h1

def readQ (g : MvPolynomial (Fin 4) ℚ) (v : QuadPt) := MvPolynomial.eval (fun i => (v i:ℚ)) g
lemma clear_form (S : Setup W) (b e : ℕ) (g : MvPolynomial (Fin 4) ℚ) :
    ∃ f d : Form, ∀ (w : Word) (t : ℤ) (p : Pt), link S.X (S.T b e t) e w p →
      run S b e w t d ≠ 0 ∧ (run S b e w t f:ℚ) = run S b e w t d * readQ g (extend t p) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    refine ⟨pol (C a.num),pol (C (a.den:ℤ)),fun w t p h => ?_⟩
    have hd := a.den_ne_zero
    simp only [run,Form.val,eval_C,readQ,MvPolynomial.eval_C,Int.cast_natCast]
    exact ⟨by exact_mod_cast hd,by rw [mul_comm];exact (div_eq_iff (by positivity)).mp a.num_div_den⟩
  | add g h ih ih' =>
    obtain ⟨f,d,hf⟩ := ih
    obtain ⟨f',d',hf'⟩ := ih'
    refine ⟨plus (times f d') (times f' d),times d d',?_⟩
    intro w t p hp
    obtain ⟨h1,h2⟩ := hf w t p hp
    obtain ⟨h3,h4⟩ := hf' w t p hp
    refine ⟨mul_ne_zero h1 h3,?_⟩
    change ((run S b e w t f * run S b e w t d' + run S b e w t f' * run S b e w t d:ℤ):ℚ) =
      ((run S b e w t d * run S b e w t d':ℤ):ℚ) * _
    push_cast;rw [h2,h4];simp only [readQ,map_add]; ring
  | mul_X g i ih =>
    obtain ⟨f,d,hf⟩ := ih
    obtain ⟨f',d',hf'⟩ := coord_form S b e i
    refine ⟨times f f',times d d',?_⟩
    intro w t p hp
    obtain ⟨h1,h2⟩ := hf w t p hp
    obtain ⟨h3,h4⟩ := hf' w t p hp
    refine ⟨mul_ne_zero h1 h3,?_⟩
    change ((run S b e w t f * run S b e w t f':ℤ):ℚ) =
      ((run S b e w t d * run S b e w t d':ℤ):ℚ) * _
    rw [h4];push_cast;rw [h2];simp only [readQ,map_mul,MvPolynomial.eval_X];ring

end
end SDR
