import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.TestPR

namespace SFB
noncomputable section

namespace PR
open Primrec
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {x y : α → ℕ} {f g : α → ℤ}

open SurfaceCore SurfaceDigitLength Polynomial
variable {D : Data} {w : α → Word} {p : α → Pt} {i : α → I}
lemma poly (hf : Primrec f) (p : ℤ[X]) : Primrec fun a => p.eval (f a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add];exact plus hp hq
  | monomial j b => simp only [eval_monomial];exact times (const b) (ipow hf (const j))

lemma triple {h : α → ℤ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => (![f a,g a,h a] : Pt) := by
  apply build
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

lemma step (D : Data) (hf : Primrec f) (hi : Primrec i) (hp : Primrec p) :
    Primrec fun a => vieta (D.K.eval (f a)) (D.a.eval (f a)) (D.b.eval (f a)) (D.c.eval (f a))
      (i a) (p a) := by
  have hv := atFin hp
  have hK := poly hf D.K
  apply build
  intro j
  unfold vieta
  exact Primrec.ite (Primrec.eq.comp (const j) hi)
    (Primrec.ite (Primrec.eq.comp hi (const 0))
      (sub (plus (times (times hK (hv 1)) (hv 2)) (poly hf D.a)) (hv 0))
      (Primrec.ite (Primrec.eq.comp hi (const 1))
        (sub (plus (times (times hK (hv 0)) (hv 2)) (poly hf D.b)) (hv 1))
        (sub (plus (times (times hK (hv 0)) (hv 1)) (poly hf D.c)) (hv 2)))) (hv j)

lemma orb (D : Data) (hf : Primrec f) (hw : Primrec w) : Primrec fun a => orbAt D (w a) (f a) := by
  have hs : Primrec fun a => seedAt D (f a) := by
    simp only [seedAt_val]
    exact triple (poly hf D.α) (poly hf D.β) (poly hf (D.γ+D.S))
  exact list_foldr (h:=fun a (q : I × Pt) => vieta (D.K.eval (f a)) (D.a.eval (f a))
    (D.b.eval (f a)) (D.c.eval (f a)) q.1 q.2) hw hs
      (to₂ (step D (hf.comp fst) (fst.comp snd) (snd.comp snd)))

lemma read (X : Aux D) (hf : Primrec f) (hx : Primrec x) (hp : Primrec p) :
    Primrec fun a => fromOrbit X (f a) (x a) (p a) := by
  have hu := div (sub (atFin hp 0) (poly hf D.α)) (poly hf D.cX)
  have hv := div (sub (atFin hp 1) (poly hf D.β)) (poly hf D.cY)
  have hc := plus (plus (plus (poly hf X.W0) (times (poly hf X.We) (cast hx)))
    (times (poly hf X.Wx) hu)) (times (poly hf X.Wy) hv)
  exact triple hu hv (plus
    (div (sub (times (const (X.M:ℤ)) (atFin hp 2)) hc) (poly hf X.Wz))
    (times (ipow hf (const X.d)) (plus (plus (plus (const 1) (cast hx)) hu) hv)))

lemma toPoint (X : Aux D) (hf : Primrec f) (hx : Primrec x) (hw : Primrec w) :
    Primrec fun a => point X (f a) (x a) (w a) := read X hf hx (orb D hf hw)

lemma linked (X : Aux D) (hf : Primrec f) (hx : Primrec x) (hw : Primrec w) (hp : Primrec p) :
    PrimrecPred fun a => link X (f a) (x a) (w a) (p a) := by
  have hr := atFin (orb D hf hw)
  have hu := atFin hp 0
  have hv := atFin hp 1
  have hc := plus (plus (plus (poly hf X.W0) (times (poly hf X.We) (cast hx)))
    (times (poly hf X.Wx) hu)) (times (poly hf X.Wy) hv)
  have hd := times (ipow hf (const X.d)) (plus (plus (plus (const 1) (cast hx)) hu) hv)
  exact (Primrec.eq.comp (plus (poly hf D.α) (times (poly hf D.cX) hu)) (hr 0)).and
    ((Primrec.eq.comp (plus (poly hf D.β) (times (poly hf D.cY) hv)) (hr 1)).and
      (Primrec.eq.comp (plus hc (times (poly hf X.Wz) (sub (atFin hp 2) hd)))
        (times (const (X.M:ℤ)) (hr 2))))

lemma ext (hf : Primrec f) (hp : Primrec p) : Primrec fun a => extend (f a) (p a) := by
  apply build;intro j
  fin_cases j
  · exact hf
  · exact atFin hp 0
  · exact atFin hp 1
  · exact atFin hp 2

end PR

end
end SFB

