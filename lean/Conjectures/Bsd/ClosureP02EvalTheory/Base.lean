import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Reduction

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/State.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Tape addition by the quotient associated to a composite of inclusions. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core

theorem quotient_seq {C : Sheet} [C.Ab] {A B D X E : C.Ob} {i p j q : C.Arr}
    (hi : i.On A B) (hp : p.On B D) (h : ShortExact i p)
    (hj : j.On B X) (hq : q.On X E) (h' : ShortExact j q) :
    SES D (X.quot (j.comp i).im) E := by
  let r := X.proj (j.comp i).im
  have kr : r.ker = (j.comp i).im := Ob.ker_proj (by rw [← hj.tgt];exact (j.comp i).im_le_full)
  have t : i.tgt = j.src := hi.tgt.trans hj.src.symm
  have krj : (r.comp j).ker = p.ker := by
    rw [Arr.ker_comp (hj.tgt.trans (X.src_proj _).symm),kr,Arr.im_comp,
      h'.mono.comap_map (by rw [← t];exact i.im_le_full),h.eq]
  have le : r.ker ≤ q.ker := kr.le.trans ((Arr.im_comp_le_im ..).trans h'.eq.le)
  obtain ⟨u,hu,_,iu,ku⟩ := factor_epi (f := r.comp j) h.epi (hj.src.trans hp.src.symm) krj.ge
  obtain ⟨z,hz,_,iz,kz⟩ := factor_epi (p := r) (X.epi_proj _) (f := q)
    (hq.src.trans (X.src_proj _).symm) le
  refine ⟨u,z,⟨hu.src.trans hp.tgt,hu.tgt⟩,⟨hz.src,hz.tgt.trans hq.tgt⟩,
      ⟨⟨hu.tgt.trans hz.src.symm,?_⟩,?_,?_⟩⟩
  · rw [iu,kz,Arr.im_comp,h'.eq]
  · exact ku.trans (by rw [krj,Arr.map_ker])
  · exact iz.trans (by rw [hz.tgt];exact h'.epi)


variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
    {f g : W.C.Arr} {s t : ℝ} {L : W.C.Ob → ℝ}

theorem tape_add_seq (v : W.Place) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    SES (v.shift (-t) (v.tape s)) (v.tape (s+t)) (v.tape t) := by
  let T := v.line (-t)
  have a := pair_on (Arr.on_self T.id) (step_on v s)
  have b := pair_on (Arr.on_self T.id) (tape_on v s)
  rw [Ob.src_id,Ob.tgt_id,mul_one] at a b
  have z := quotient_seq a b (tensor_seq_l (v.isLine (-t)).bundle.flat (tape_seq v hs))
    (step_on v t) (tape_on v t) (tape_seq v ht)
  have eq : (stepOne v t).comp (T.id * stepOne v s) = stepOne v (s+t) := by
    rw [add_comm,step_add v ht hs,tensor_factor (stepOne v t) (stepOne v s),
      (step_on v t).src,(step_on v s).tgt,Tensor.id_one,mul_one]
  rw [eq] at z
  exact z

theorem semi_zero (h : Semilength v L) : L 0 = 0 := by
  have a := h.add (SES.identity 0) (killedLocal ((killed_zero v 0).mpr rfl))
  linarith

theorem semi_epi (h : Semilength v L) (a : f.On A B) (e : f.Epi) (ha : v.Local A) :
    L B ≤ L A := by
  rw [← h.add (epi_seq a e) ha]
  exact le_add_of_nonneg_left (h.nonneg _)

theorem semi_iso (h : Semilength v L) (a : f.On A B) (i : f.Iso) (ha : v.Local A) :
    L A = L B := by
  rw [← h.add (epi_seq a i.2) ha,i.1,sub_bot,semi_zero h,zero_add]

theorem shift_val (h : Ray v L) (hx : v.Local X) (t : ℝ) : L (v.shift t X) = L X := by
  rw [Coh.Place.shift,h.bundle (v.isLine _).bundle hx,rank_line,one_mul]

theorem basics (v : W.Place) : Basics v where
  tor := local_tor
  left := by
    rintro A X B ⟨i,p,hi,hp,e⟩ hx
    exact local_mono hi e.mono hx
  right := by
    rintro A X B ⟨i,p,hi,hp,e⟩ hx
    exact local_epi hp e.epi hx
  mulL := localL
  mulR := localR
  kt := killed_tape v
  tapeAdd := by
    intro L h s t hs ht
    rw [← h.add (tape_add_seq v hs ht) (killedLocal (killed_tape v (add_nonneg hs ht))),
      shift_val h (killedLocal (killed_tape v hs))]
  swap := fun h X Y hx => semi_iso h (braid_on X Y) (braid_iso X Y) hx
  redEpi := by
    intro A X f L h a e s hs
    exact semi_epi h (pair_on (Arr.on_self (v.tape s).id) a)
      (tensor_epi (Ob.epi_id _) e) (killedLocal (killed_red v hs A))
  redEq := red_eq

theorem exact_value (h : Semilength v L) (a : g.On X Y) (e : Exact f g)
    (ep : g.Epi) (hx : v.Local X) : L (X.sub f.im) + L Y = L X := by
  rw [e.eq]
  exact h.add (epi_seq a ep) hx

theorem image_le (h : Semilength v L) (a : f.On X Y) (hx : v.Local X) :
    L (Y.sub f.im) ≤ L X := by
  have e := h.add (seq_im f) (show v.Local f.src by rw [a.src];exact hx)
  rw [a.tgt,a.src] at e
  exact (le_add_of_nonneg_left (h.nonneg _)).trans e.le

theorem subadd (h : Semilength v L) (ses : SES A X B) (hx : v.Local X) (Y : W.C.Ob) :
    L (X*Y) ≤ L (A*Y) + L (B*Y) := by
  obtain ⟨i,p,hi,hp,e⟩ := ses
  have a := exact_value h (pair_on hp (show Y.id.On Y Y from ⟨rfl,rfl⟩))
    (RightExact.exact Y e.toExact e.epi) (RightExact.epi Y e.epi) (localR hx Y)
  rw [← a]
  exact add_le_add_left (image_le h (pair_on hi (show Y.id.On Y Y from ⟨rfl,rfl⟩))
    (localR (local_mono hi e.mono hx) Y)) _

end EvalReduction.Core
