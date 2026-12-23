import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Regular

/- Modified from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Explicit use of the braid replaces strict commutation with shifts. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {L : W.C.Ob → ℝ} {s : ℝ} {f : W.C.Arr}

theorem degree_iso (a : f.On A B) (i : f.Iso) : W.d A = W.d B := by
  have e := W.charge.obj_iso i
  rw [a.src,a.tgt] at e
  exact e

theorem epi_iso (a : f.On A B) (e : f.Epi) (h : v.Local A) (d : W.d A = W.d B) :
    f.Iso := by
  have z := degree_add (epi_seq a e)
  have k : W.d (A.sub f.ker) = 0 := by linarith
  have t := local_tor (local_mono (A.incl_on f.ker) (A.mono_incl _) h)
  have b : (A.sub f.ker).full = ⊥ := by
    by_contra ne
    exact k.not_gt (W.tor_pos t ne)
  have le : f.ker ≤ A.full := by rw [← a.src];exact f.ker_le_full
  refine ⟨?_,e⟩
  change f.ker = ⊥
  rw [← Ob.im_incl le,Arr.im,Ob.src_incl,b,Arr.map_bot]

theorem double_tail (hs : 0 ≤ s) (k : v.Killed (s+s) Y)
    (d : W.d Y = W.d (v.red s Y) + W.d (v.red s Y)) :
    ∃ g : W.C.Arr, g.On (v.shift (-s) (v.red s Y)) (tail v s Y) ∧ g.Iso := by
  obtain ⟨q,hq,eq,_⟩ := tail_cover v s Y
  have kt := killed_tail hs hs k
  have kr := killed_red v hs Y
  have u := pair_on (braid_on (v.line (-s)) (v.tape s)) (id_on Y)
  rw [mul_assoc,mul_assoc] at u
  have w := pair_on (id_on (v.tape s)) hq
  rw [show v.tape s * tail v s Y = tail v s Y from red_eq kt] at w
  have mid := u.tgt.trans w.src.symm
  have a := u
  let g := ((v.tape s).id*q).comp ((v.line (-s)).swap (v.tape s) * Y.id)
  have hg : g.On (v.shift (-s) (v.red s Y)) (tail v s Y) := ⟨a.src,w.tgt⟩
  have eg : g.Epi := (tensor_epi (Ob.epi_id _) eq).comp
    (tensor_epi (braid_iso _ _).2 Y.epi_id) mid
  refine ⟨g,hg,epi_iso hg eg (localL (killedLocal kr) _) ?_⟩
  rw [Coh.Place.shift,W.d_mul (v.isLine _).bundle,rank_line,
    show W.r (v.red s Y) = 0 from local_tor (killedLocal kr),mul_zero,add_zero,one_mul]
  linarith [degree_add (reduction v s Y)]

def FlatValue (v : W.Place) (L : W.C.Ob → ℝ) (s : ℝ) (A : W.C.Ob) :=
  v.Killed s A ∧ ∀ ⦃X⦄, v.Killed s X → L (A*X) = L A * L X / s

theorem flat_transport (h : IsState v L) (k : FlatValue v L s A) (a : f.On A B) (i : f.Iso) :
    FlatValue v L s B := by
  refine ⟨killed_epi a i.2 k.1,?_⟩
  intro X hx
  have la := killedLocal k.1
  rw [← semi_iso h.toSemilength (pair_on a (id_on X)) (tensor_iso_right i X) (localR la X),
      ← semi_iso h.toSemilength a i la,k.2 hx]

theorem flat_double (h : IsState v L) (c : v.Crosses L) (hs : 0 < s)
    (k : v.Killed (s+s) Y) (d : W.d Y = W.d (v.red s Y) + W.d (v.red s Y)) :
    FlatValue v L s (v.red s Y) := by
  have kr := killed_red v hs.le Y
  have lr := killedLocal kr
  obtain ⟨g,a,i⟩ := double_tail hs.le k d
  refine ⟨kr,?_⟩
  intro X kx
  have e := semi_iso h.toSemilength a i (localL lr _)
  rw [shift_val h.toRay lr] at e
  have sr := shift_right h.toRay (localL lr X) (-s)
  have m := semi_iso h.toSemilength (pair_on (id_on X) a) (tensor_iso_left i X) sr.1
  rw [sr.2] at m
  have p : L (X * v.red s Y) = L (X*Y) := by
    rw [semi_iso h.toSemilength (braid_on X (v.red s Y)) (braid_iso ..) (localL lr X),
        semi_iso h.toSemilength (braid_on X Y) (braid_iso ..) (localR (killedLocal kx) Y),
        Coh.Place.red,mul_assoc,show v.tape s * (Y*X) = Y*X from red_eq (killed_left kx Y)]
  have lo : s * L (X * tail v s Y) ≤ L X * L (v.red s Y) := (c hs kx (killedLocal k)).1
  have hi : L X * L (v.red s (tail v s Y)) ≤ s * L (X*Y) := (c hs kx (killedLocal k)).2
  rw [← m] at lo
  rw [red_eq (killed_tail hs.le hs.le k),← e,← p] at hi
  rw [semi_iso h.toSemilength (braid_on (v.red s Y) X) (braid_iso ..) (localR lr X),
    eq_div_iff hs.ne',mul_comm _ s,mul_comm (L (v.red s Y))]
  exact lo.antisymm hi

theorem flat_red (h : IsState v L) (hs : 0 < s) (b : W.Bundle A) :
    FlatValue v L s (v.red s A) := by
  letI := layers v
  refine ⟨killed_red v hs.le A,?_⟩
  intro X kx
  rw [h.red hs.le b,Coh.Place.red,mul_assoc,show v.tape s * (A*X) = A*X from red_eq (killed_left kx A),
    h.bundle b (killedLocal kx),eq_div_iff hs.ne']
  ring

end EvalReduction.Core
