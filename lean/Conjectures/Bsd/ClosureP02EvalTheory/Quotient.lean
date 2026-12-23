import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Double

/- Modified from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   A nonzero cut determines its ambient object uniquely. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {L : W.C.Ob → ℝ} {s t : ℝ} {f : W.C.Arr}

def Q (v : W.Place) (s : ℝ) (A : W.C.Ob) (R : W.G.Cut) := (v.red s A).quot (v.spec s A R)

theorem killed_Q (v : W.Place) (hs : 0 ≤ s) (A : W.C.Ob) (R : W.G.Cut) :
    v.Killed s (Q v s A R) :=
  killed_epi (Ob.proj_on ..) (Ob.epi_proj ..) (killed_red v hs A)

theorem red_degree (v : W.Place) (hs : 0 ≤ s) (b : W.Bundle A) :
    W.d (v.red s A) = v.weight * s * W.r A := by
  have t : W.d (v.tape s) = v.weight*s := ClosureP02DomChargeSpecAux.tape_d v hs
  have r : W.r (v.tape s) = 0 := ClosureP02DomChargeSpecAux.tape_r v hs
  rw [Coh.Place.red,degree_iso (braid_on (v.tape s) A) (braid_iso ..),
    W.d_mul b,t,r,mul_zero,add_zero,mul_comm]

theorem Q_degree (e : v.Extended) (hs : 0 ≤ s) (a : W.Host A R) :
    W.d (Q v s A R) = v.weight * s * (W.r A - len R) := by
  have z : W.d (Q v s A R) = W.d (v.red s A) - W.charge (v.spec s A R) :=
    W.charge.obj_quot _ _ (e.spec_le hs a)
  rw [z,red_degree v hs a.bundle,e.charge_spec hs a,mul_sub]

theorem Q_lift (e : v.Extended) (hs : 0 ≤ s) (st : s ≤ t) (a : W.Host A R)
    (ne : v.spec s A R ≠ ⊥) :
    ∃ g : W.C.Arr, g.On (v.red s (Q v t A R)) (Q v s A R) ∧ g.Iso := by
  let p := (v.tape s).id * (v.red t A).proj (v.spec t A R)
  let q := (v.red s A).proj (v.spec s A R)
  have ep : p.Epi := tensor_epi (Ob.epi_id _) (Ob.epi_proj ..)
  have eq : q.Epi := Ob.epi_proj ..
  have b : v.red s (v.red t A) = v.red s A := by
    by_contra hn
    have u : v.spec s A R ≤ (v.red s (v.red t A)).full := by
      rw [← e.down_spec hs st a]
      exact (Arr.map_le_full ..).trans (congrArg Ob.full (reduce_on v s (v.red t A)).tgt).le
    exact ne (bot_unique (Ob.full_disjoint hn u (e.spec_le hs a)))
  have hp : p.On (v.red s A) (v.red s (Q v t A R)) := by
    have h := pair_on (id_on (v.tape s)) ((v.red t A).proj_on (v.spec t A R))
    rw [show v.tape s * v.red t A = v.red s A from b] at h
    exact h
  have hq : q.On (v.red s A) (Q v s A R) := Ob.proj_on ..
  have k : p.ker = q.ker := by
    unfold p q
    rw [ker_tensor_l (Ob.epi_proj ..),Ob.ker_proj (e.spec_le (hs.trans st) a),
      Ob.ker_proj (e.spec_le hs a),← map_reduce v s (e.spec_le (hs.trans st) a)]
    exact e.down_spec hs st a
  obtain ⟨g,hg,_,ig,kg⟩ := factor_epi ep (f := q) (hq.src.trans hp.src.symm) k.le
  refine ⟨g,⟨hg.src.trans hp.tgt,hg.tgt.trans hq.tgt⟩,?_,?_⟩
  · exact kg.trans (by rw [← k,Arr.map_ker])
  · exact ig.trans (by rw [hg.tgt];exact eq)

theorem flat_Q (h : IsState v L) (c : v.Crosses L) (e : v.Extended)
    (hs : 0 < s) (a : W.Host A R) (ne : v.spec s A R ≠ ⊥) : FlatValue v L s (Q v s A R) := by
  obtain ⟨g,hg,i⟩ := Q_lift e hs.le (show s ≤ s+s by linarith) a ne
  refine flat_transport h (flat_double h c hs (killed_Q v (add_nonneg hs.le hs.le) A R) ?_) hg i
  rw [degree_iso hg i,Q_degree e (add_nonneg hs.le hs.le) a,Q_degree e hs.le a]
  ring

end EvalReduction.Core
