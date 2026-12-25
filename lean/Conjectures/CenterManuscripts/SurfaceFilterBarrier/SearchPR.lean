import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.OrbitPR

namespace SFB
noncomputable section

namespace PR
open Primrec
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {x y : α → ℕ} {f g : α → ℤ}

open SurfaceCore SurfaceDigitLength
variable {W : ℕ → Prop} (S : Setup W) (b : ℕ) {L : α → Tests} {w : α → Word}

lemma valid (hx : Primrec x) (hf : Primrec f) (hw : Primrec w) :
    PrimrecPred fun a => S.valid (x a) (f a) (w a) :=
  linked S.X hf hx hw (toPoint S.X hf hx hw)

lemma checkT (hx : Primrec x) (hw : Primrec w) :
    Primrec fun a => S.checkT (x a) (w a) :=
  plus (times (const (S.c:ℤ)) (ipow (plus (plus (const 1) (cast hx))
    (cast (list_length.comp hw))) (const S.r))) (const (S.t0:ℤ))

lemma T (hx : Primrec x) (hy : Primrec y) : Primrec fun a => S.T b (x a) (y a) :=
  plus (const (b:ℤ)) (times (const (S.C:ℤ))
    (ipow (plus (plus (const 1) (cast hx)) (ipow (cast hy) (const 2))) (const S.A)))

lemma m (hx : Primrec x) (hL : Primrec L) : Primrec fun a => S.m b (x a) (L a) := by
  have hv := add hx (const (fixed S.X S.C S.A b))
  exact pow (const 2) (pow (const 2) (add (add (add (add hv (const 6)) (const 24)) (measure hL)) (const 4)))

lemma depth (hx : Primrec x) (hL : Primrec L) : Primrec fun a => S.h b (x a) (L a) :=
  add (mul (const 2) (m S b hx hL)) (const 1)
lemma B (hx : Primrec x) (hL : Primrec L) : Primrec fun a => S.B b (x a) (L a) := by
  have hm := m S b hx hL
  have h := mul (const 2) hm
  exact add (add hm (const 1)) (mul (mul h h) (const S.J))

lemma start (hx : Primrec x) (hL : Primrec L) : Primrec fun a => S.start b (x a) (L a) :=
  add (add (add (m S b hx hL) (const 2)) (const (2*cB S.D.K).natAbs))
    (add (const b) (mul (const S.C) (pow (add (const 1) hx) (const S.A))))

lemma group (hx : Primrec x) (hL : Primrec L) (hy : Primrec y) :
    Primrec fun a => S.group b (x a) (L a) (y a) := by
  have ht := T S b hx hy
  exact mul (mul (mul (mod hL) (abs (poly ht S.D.cX))) (abs (poly ht S.D.cY))) (abs (poly ht S.X.Wz))

lemma bound (hx : Primrec x) (hL : Primrec L) : Primrec fun a => S.bound b (x a) (L a) := by
  have hd := add (add (depth S b hx hL) (B S b hx hL)) (const 3)
  exact add (add (const S.X.C3) (start S b hx hL))
    (add hd (mul (const 4) (mul (const S.d) (pow (add (add (const 1) hx) hd) (const S.s)))))

lemma limit (hx : Primrec x) (hL : Primrec L) (hy : Primrec y) :
    Primrec fun a => S.limit b (x a) (L a) (y a) := by
  have hm := pow (group S b hx hL hy) (const 3)
  exact add (depth S b hx hL) (add (mul (const 6) (mul hm (add (B S b hx hL) (const 1)))) hm)

lemma pass (hx : Primrec x) (hL : Primrec L) (hy : Primrec y) (hw : Primrec w) :
    PrimrecPred fun a => S.pass b (x a) (L a) (y a) (w a) := by
  have ht := T S b hx hy
  exact (reduced hw).and ((tall (list_drop.comp (depth S b hx hL) hw) (B S b hx hL)).and
    ((valid S hx ht hw).and (filterPR hL (ext (cast hy) (toPoint S.X ht hx hw)))))

lemma search (hx : Primrec x) (hL : Primrec L) :
    PrimrecPred fun a => S.search b (x a) (L a) := by
  unfold Setup.search
  apply PrimrecPred.or
  · exact anyW (p:=fun a w => S.valid (x a) (S.checkT (x a) w) w) (bound S b hx hL)
      (valid S (hx.comp fst) (checkT S (hx.comp fst) snd) snd)
  refine anyL (p:=fun a t => S.start b (x a) (L a) ≤ t ∧ ∃ w : Word,
      w.length ≤ S.limit b (x a) (L a) t ∧ S.pass b (x a) (L a) t w)
    (list_range.comp (add (start S b hx hL) (mod hL))) ?_
  refine ((nat_le.comp ((start S b hx hL).comp fst) snd)).and ?_
  have ht : Primrec (fun p : α × ℕ => S.limit b (x p.1) (L p.1) p.2) :=
    limit S b (hx.comp fst) (hL.comp fst) snd
  have hh : PrimrecPred (fun p : (α × ℕ) × Word => S.pass b (x p.1.1) (L p.1.1) p.1.2 p.2) :=
    pass S b (hx.comp (fst.comp fst)) (hL.comp (fst.comp fst)) (snd.comp fst) snd
  exact anyW (p:=fun (r : α × ℕ) w => S.pass b (x r.1) (L r.1) r.2 w) ht hh

end PR

end
end SFB
