import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxBounded

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy

namespace Sys
variable (S : Sys)

section PR
open Primrec SFB.PR PRHelpers
variable {α : Type} [Primcodable α] {b e n J A B M : α → ℕ} {L : α → Tests}
  {t : α → ℤ} {w : α → Word} {p : α → Pt}

lemma pr_time (hb : Primrec b) (he : Primrec e) (ht : Primrec t) :
    Primrec fun a => S.T (b a) (e a) (t a) :=
  plus (cast hb) (SFB.PR.times (const (S.C:ℤ))
    (ipow (plus (plus (const 1) (cast he)) (ipow ht (const 2))) (const S.A)))

lemma pr_point (ht : Primrec t) (he : Primrec e) (hw : Primrec w) :
    Primrec fun a => S.point (t a) (e a) (w a) := by
  have hv := atFin (orb S.D ht hw)
  have hx := div (sub (hv 0) (poly ht S.A0)) (poly ht S.B0)
  have hy := div (sub (hv 1) (plus (poly ht S.A1) (SFB.PR.times (poly ht S.B1) hx))) (poly ht S.B2)
  have hc := plus (plus (plus (poly ht S.W0) (SFB.PR.times (poly ht S.We) (cast he)))
    (SFB.PR.times (poly ht S.Wx) hx)) (SFB.PR.times (poly ht S.Wy) hy)
  exact triple hx hy (div (sub (SFB.PR.times (const (S.M:ℤ)) (hv 2)) hc) (poly ht S.Wz))

lemma pr_link (ht : Primrec t) (he : Primrec e) (hw : Primrec w) (hp : Primrec p) :
    PrimrecPred fun a => S.link (t a) (e a) (w a) (p a) := by
  have hv := atFin (orb S.D ht hw)
  have hx := atFin hp 0
  have hy := atFin hp 1
  have hc := plus (plus (plus (poly ht S.W0) (SFB.PR.times (poly ht S.We) (cast he)))
    (SFB.PR.times (poly ht S.Wx) hx)) (SFB.PR.times (poly ht S.Wy) hy)
  exact (Primrec.eq.comp (plus (poly ht S.A0) (SFB.PR.times (poly ht S.B0) hx)) (hv 0)).and
    ((Primrec.eq.comp (plus (plus (poly ht S.A1) (SFB.PR.times (poly ht S.B1) hx))
      (SFB.PR.times (poly ht S.B2) hy)) (hv 1)).and
      (Primrec.eq.comp (plus hc (SFB.PR.times (poly ht S.Wz) (atFin hp 2)))
        (SFB.PR.times (const (S.M:ℤ)) (hv 2))))

lemma pr_pass (hb : Primrec b) (he : Primrec e) (ht : Primrec t) (hL : Primrec L) (hw : Primrec w) :
    PrimrecPred fun a => S.pass (b a) (e a) (t a) (L a) (w a) := by
  have h := S.pr_time hb he ht
  have hp := S.pr_point h he hw
  exact (reduced hw).and ((S.pr_link h he hw hp).and (filterPR hL (ext ht hp)))

lemma pr_gain (hn : Primrec n) : Primrec fun a => gain (n a) :=
  mul (add hn (const 1)) (add hn (const 1))
lemma pr_depth (hn : Primrec n) (hL : Primrec L) : Primrec fun a => depth (n a) (L a) :=
  pr_cap (add (add (add (add hn (const 6)) (const 24)) (measure hL)) (const 4))
lemma pr_width (hJ : Primrec J) (hn : Primrec n) : Primrec fun a => width (J a) (n a) :=
  mul (const 2) hn |> fun h => add (pr_gain hn) (mul (mul h h) hJ)
lemma pr_tailDepth (hn : Primrec n) (hL : Primrec L) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun a => tailDepth (n a) (L a) (A a) (B a) :=
  pr_cap (add (add (add (add (add (add hn (mul (const 5) hB)) (const 6)) (mul (const 13) hA))
    (const 24)) (measure hL)) (const 4))
lemma pr_altMin (hn : Primrec n) (hL : Primrec L) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun a => altMin (n a) (L a) (A a) (B a) :=
  add (pr_gain (pr_tailDepth hn hL hA hB)) (const 3)

lemma pr_bound (hn : Primrec n) (hJ : Primrec J) (hM : Primrec M) (hL : Primrec L) :
    Primrec fun a => bound (n a) (J a) (M a) (L a) := by
  have hm := pr_depth hn hL
  have hh := add (mul (const 2) hm) (const 1)
  have hB := pr_width hJ hm
  have hk := pr_altMin hn hL hh (add hB (const 1))
  exact add (add (add hh (pr_span hB hM)) (mul (const 2) (add hk (pow hM (const 3))))) (add hB (const 1))

lemma pr_limit (hb : Primrec b) (he : Primrec e) (ht : Primrec t) (hL : Primrec L) :
    Primrec fun a => S.limit (b a) (e a) (t a) (L a) := by
  have h := S.pr_time hb he ht
  have hn := add (add (add (add (add (SFB.PR.abs h) (const S.evalCost))
    (const S.M)) he) (SFB.PR.abs ht)) (const 2)
  have hJ := SFB.PR.abs (SFB.PR.times (const 2) (poly h S.D.K))
  have hM := mul (mul (mul (mod hL) (SFB.PR.abs (poly h S.B0))) (SFB.PR.abs (poly h S.B2)))
    (SFB.PR.abs (poly h S.Wz))
  exact pr_bound hn hJ hM hL

lemma pr_check (hb : Primrec b) (he : Primrec e) (ht : Primrec t) (hL : Primrec L) :
    PrimrecPred fun a => S.check (b a) (e a) (t a) (L a) :=
  anyW (p:=fun a w => S.pass (b a) (e a) (t a) (L a) w) (S.pr_limit hb he ht hL)
    (S.pr_pass (hb.comp fst) (he.comp fst) (ht.comp fst) (hL.comp fst) snd)

def fiber (x : Input) (t : ℤ) : Bool := by
  classical
  exact if S.check x.2.1 x.1 t x.2.2 then true else false
lemma pr_fiber : Primrec₂ S.fiber := by
  classical
  exact to₂ (Primrec.ite (S.pr_check (fst.comp (snd.comp fst)) (fst.comp fst) snd
    (snd.comp (snd.comp fst))) (const true) (const false))

lemma fiber_iff (x : Input) (t : ℤ) :
    S.fiber x t = true ↔ ∃ p, S.ok x.2.1 x.1 x.2.2 t p := by
  simp [fiber,check_iff]
end PR

end Sys

end
end SFD
