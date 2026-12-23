import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Base

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/Envelope.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Use the right transition on the bundle instead of centrality of the shift. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core
variable {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob}

theorem unit_swap (X : C.Ob) : (1 : C.Ob).swap X = X.id := by
  let f := (1 : C.Ob).swap X
  have a : f.On X X := by simpa using braid_on (1 : C.Ob) X
  have e : ((1 : C.Ob)*1).swap X =
      (((1 : C.Ob).swap X) * (1 : C.Ob).id).comp ((1 : C.Ob).id * ((1 : C.Ob).swap X)) :=
    Tensor.braid_mul 1 1 X
  rw [one_mul,Tensor.id_one,mul_one,one_mul] at e
  exact (braid_iso (1 : C.Ob) X).1.cancel (a.tgt.trans a.src.symm) a.src.symm
    (e.symm.trans (Arr.comp_id a.src).symm)

theorem unit_comm {U V : C.Cut} (u : U ≤ (1 : C.Ob).full) (w : V ≤ X.full) : V*U = U*V := by
  have e := Rectangle.map_swap u w
  change ((1 : C.Ob).swap X).map (U*V) = V*U at e
  have le := ClosureP02DomChargeSpecAux.mul_le_mul_cut u w
  rw [Rectangle.full_one,one_mul] at le
  rw [unit_swap,Ob.map_id,inf_eq_left.mpr le] at e
  exact e.symm

section
variable [C.Ab] [C.RightExact] {i j p q : C.Arr}
theorem pullback_kernel (ep : p.Epi) (eq : q.Epi) (jp : j.tgt = p.src) (qi : q.tgt = i.src)
    (jq : j.src = q.src) (comm : p.comp j = i.comp q) (ker : j.map q.ker = p.ker) (T : C.Ob) :
    (i*T.id).ker = (q*T.id).map (j*T.id).ker := by
  have mk : (j*T.id).map (q*T.id).ker = (p*T.id).ker := by
    rw [ker_tensor_r eq,ker_tensor_r ep,Rectangle.map_mul (by rw [jq];exact q.ker_le_full)
      (show T.full ≤ T.id.src.full from le_rfl),Ob.map_id,inf_idem,ker]
  have a : (q*T.id).tgt = (i*T.id).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,qi,Ob.src_id,Ob.tgt_id]
  have b : (j*T.id).tgt = (p*T.id).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,jp,Ob.src_id,Ob.tgt_id]
  have c : (q*T.id).ker ≤ (j*T.id).src.full := by
    rw [Tensor.src_mul,jq,← Tensor.src_mul]; exact Arr.ker_le_full _
  have l : (i*T.id).ker ≤ (q*T.id).tgt.full := by rw [a];exact Arr.ker_le_full _
  rw [← (tensor_epi eq T.epi_id).map_comap l,← Arr.ker_comp a,← mul_comp_right qi,
    ← comm,mul_comp_right jp,Arr.ker_comp b,← mk,Arr.comap_map,inf_eq_left.mpr c,
    Arr.map_sup,Arr.map_ker,sup_bot_eq]
end

section
variable {W : Coh} {v : W.Place} {s : ℝ} {A B D E : W.C.Ob} {i j p q d : W.C.Arr}

theorem tail_cover (v : W.Place) (s : ℝ) (Y : W.C.Ob) :
    ∃ d : W.C.Arr, d.On (v.shift (-s) Y) (tail v s Y) ∧ d.Epi ∧
      (Y.incl (v.power s Y)).comp d = v.incoming s Y := by
  have eq : (v.incoming s Y).im = (Y.incl (v.power s Y)).im := (Ob.im_incl (pow_le ..)).symm
  obtain ⟨d,a,e,_,im⟩ := factor_mono (Y.mono_incl _) ((in_on v s Y).tgt.trans
    (Y.tgt_incl _).symm) eq.le
  exact ⟨d,⟨a.src.trans (in_on v s Y).src,a.tgt⟩,
    im.trans (by rw [eq,Arr.comap_im,a.tgt]),e⟩

theorem source_bundle (m : j.Mono) (b : W.Bundle j.tgt) : W.Bundle j.src := by
  apply (W.bundle_iff j.src).mpr
  intro U u z
  have h : W.η.cut (j.map U) = ⊥ := by
    rw [W.η.cut_map j U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) u,z,Arr.map_bot]
  have e := (W.bundle_iff j.tgt).mp b (j.map_le_full U) h
  exact bot_unique (((Arr.map_eq_bot_iff u).mp e).trans m.le)

theorem bundle_defect (mj : j.Mono) (hc : W.Bundle j.src) (pow : v.power s j.tgt ≤ j.im)
    (hd : d.On (v.shift (-s) D) (tail v s D))
    (comp : (D.incl (v.power s D)).comp d = v.incoming s D) :
    (j * (v.shift (-s) D).id).ker ≤ (j.src.id * d).ker := by
  let l := stepOne v s
  have t : (j.tgt.id*l).tgt = j.tgt := by rw [Tensor.tgt_mul,Ob.tgt_id,(step_on v s).tgt,mul_one]
  have b : (j.tgt.id*l).im ≤ j.im := by
    rw [tensor_im,Ob.im_id,unit_comm (step_le v s) (le_refl j.tgt.full)]
    exact (power_formula v s j.tgt).ge.trans pow
  obtain ⟨g,hg,cg,_,_⟩ := factor_mono mj t b
  have h : j.src.id*l = g.comp (j*l.src.id) := by
    refine mj.cancel ?_ ?_ ?_
    · rw [Tensor.tgt_mul,Ob.tgt_id,show l.tgt = 1 from (step_on v s).tgt,mul_one]
    · exact hg.tgt
    rw [← Arr.comp_assoc,cg,← tensor_factor' j l]
    have e := tensor_factor j l
    rw [show l.tgt = 1 from (step_on v s).tgt,Tensor.id_one,mul_one] at e
    exact e.symm
  have eq : (j.src.id * v.incoming s D).ker = (j.src.id * d).ker := by
    have mid : d.tgt = (D.incl (v.power s D)).src := hd.tgt
    rw [← comp,mul_comp_left mid]
    exact (tensor_flat_left hc.flat (D.mono_incl _)).ker_comp
      (by rw [Tensor.tgt_mul,Tensor.src_mul,mid,Ob.tgt_id,Ob.src_id])
  have mid : (j*l.src.id).tgt = g.src := by rw [Tensor.tgt_mul,Ob.tgt_id,hg.src,Tensor.src_mul,Ob.src_id]
  rw [← eq,show v.incoming s D = l * D.id from rfl,← mul_assoc,h,mul_comp_right mid,
    mul_assoc,← Tensor.id_mul,show l.src = v.line (-s) from (step_on v s).src]
  exact Arr.ker_le_ker_comp _ _

theorem defect_ker (a : i.On A B) (m : i.Mono) (k : v.Killed s B)
    (hd : d.On (v.shift (-s) D) (tail v s D)) (ed : d.Epi)
    (comp : (D.incl (v.power s D)).comp d = v.incoming s D) :
    (i * (v.shift (-s) D).id).ker ≤ (A.id*d).ker := by
  obtain ⟨p,t,b,ep⟩ := W.exists_cover B
  let j := p.src.incl (p.comap i.im)
  have mj : j.Mono := Ob.mono_incl ..
  have jt : j.tgt = p.src := Ob.tgt_incl ..
  have ij : j.im = p.comap i.im := Ob.im_incl (p.comap_le_full _)
  have le : p.ker ≤ j.im := (p.ker_le_comap _).trans ij.ge
  have pow : v.power s j.tgt ≤ j.im := by
    rw [jt]
    apply le_trans _ le
    apply (Arr.map_eq_bot_iff (pow_le ..)).mp
    apply bot_unique
    exact (power_mono_arrow v s p).trans (by rw [t,k.power])
  have pj : (p.comp j).im = i.im := by
    rw [Arr.im_comp,ij,ep.map_comap (by rw [t,← a.tgt];exact i.im_le_full)]
  obtain ⟨q,hq,cq,kq,iq⟩ := factor_mono (f := p.comp j) m (t.trans a.tgt.symm) pj.le
  have eq : q.Epi := iq.trans (by rw [pj,Arr.comap_im,hq.tgt])
  have ker : j.map q.ker = p.ker := by rw [kq,Arr.ker_comp jt,Arr.map_comap_of_le le]
  rw [pullback_kernel ep eq jt hq.tgt hq.src.symm cq.symm ker]
  have e := bundle_defect mj (source_bundle mj (by rw [jt];exact b)) pow hd comp
  refine ((q * (v.shift (-s) D).id).map_mono e).trans ?_
  have l : d.ker ≤ (v.shift (-s) D).full := by rw [← hd.src];exact d.ker_le_full
  rw [ker_tensor_l ed,ker_tensor_l ed,Rectangle.map_mul
    (show j.src.full ≤ q.src.full by rw [hq.src];exact le_rfl)
    (show d.ker ≤ (v.shift (-s) D).id.src.full from l),Ob.map_id,inf_eq_left.mpr l,
    Arr.map_full (show q.src = j.src from hq.src),eq,hq.tgt,a.src]
end
end EvalReduction.Core
