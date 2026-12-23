import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Length

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/State.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   This version uses existential factorizations and explicit endpoints. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core
variable {C : Sheet} {A B D E X : C.Ob} {i p : C.Arr}

theorem SES.identity (X : C.Ob) : SES X X 0 := by
  refine ⟨X.id,X.zero 0,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨⟨rfl,?_⟩,X.mono_id,?_⟩⟩
  · rw [Ob.im_id,Ob.ker_zero]
  · exact (Ob.im_zero X 0).trans Ob.full_zero.symm

variable [C.Ab]
theorem half_diamond (hi : i.On A X) (hp : p.On X B) (mi : i.Mono) (ep : p.Epi) :
    ∃ S, SES (X.sub (i.im ⊓ p.ker)) A S ∧ SES S B (X.quot (i.im ⊔ p.ker)) := by
  let j := X.incl (i.im ⊓ p.ker)
  let q := X.proj (i.im ⊔ p.ker)
  let k := B.incl (p.comp i).im
  have a : i.im ≤ X.full := by rw [← hi.tgt]; exact i.im_le_full
  have b : p.ker ≤ X.full := by rw [← hp.src]; exact p.ker_le_full
  have ij : j.im = i.im ⊓ p.ker := Ob.im_incl (inf_le_left.trans a)
  have kq : q.ker = i.im ⊔ p.ker := Ob.ker_proj (sup_le a b)
  have ik : k.im = (p.comp i).im := Ob.im_incl (by rw [← hp.tgt];exact (p.comp i).im_le_full)
  obtain ⟨u,hu,_,ku,iu⟩ := factor_mono (f := j) mi ((X.tgt_incl _).trans hi.tgt.symm)
    (ij.le.trans inf_le_left)
  obtain ⟨w,hw,_,kw,iw⟩ := factor_mono (f := p.comp i) (i := k) (B.mono_incl _)
    (hp.tgt.trans (B.tgt_incl _).symm) ik.ge
  obtain ⟨z,hz,_,iz,kz⟩ := factor_epi (f := q) ep ((X.src_proj _).trans hp.src.symm)
    (le_sup_right.trans kq.ge)
  refine ⟨B.sub (p.comp i).im,⟨u,w,⟨hu.src,hu.tgt.trans hi.src⟩,⟨hw.src.trans hi.src,hw.tgt⟩,
    ⟨⟨hu.tgt.trans hw.src.symm,?_⟩,ku.trans (X.mono_incl _),?_⟩⟩,
    ⟨k,z,B.incl_on _,⟨hz.src.trans hp.tgt,hz.tgt⟩,⟨⟨(B.tgt_incl _).trans
      (hz.src.trans hp.tgt).symm,?_⟩,B.mono_incl _,?_⟩⟩⟩
  · rw [iu,kw,ij,Arr.ker_comp (hi.tgt.trans hp.src.symm),Arr.comap_inf,Arr.comap_im,
      inf_eq_right.mpr (Arr.comap_le_full ..)]
  · exact iw.trans (by rw [← ik,Arr.comap_im,hw.tgt])
  · rw [kz,kq,Arr.map_sup,Arr.map_ker,sup_bot_eq,ik,Arr.im_comp]
  · exact iz.trans (by rw [hz.tgt];exact X.epi_proj _)

theorem SES.diamond (h : SES A X B) (h' : SES D X E) :
    ∃ R S T U, SES R A S ∧ SES T B U ∧ SES R D T ∧ SES S E U := by
  obtain ⟨i,p,hi,hp,h⟩ := h
  obtain ⟨j,q,hj,hq,h'⟩ := h'
  have s := half_diamond hi hq h.mono h'.epi
  have t := half_diamond hj hp h'.mono h.epi
  rw [inf_comm, sup_comm, ← h.eq, h'.eq] at t
  obtain ⟨S,s₁,s₂⟩ := s
  obtain ⟨T,t₁,t₂⟩ := t
  exact ⟨_,S,T,_,s₁,t₂,t₁,s₂⟩

theorem SES.assoc (h : SES A B D) (h' : SES B X E) :
    ∃ Z, SES A X Z ∧ SES D Z E := by
  obtain ⟨i,p,hi,hp,h⟩ := h
  obtain ⟨j,q,hj,hq,h'⟩ := h'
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
  refine ⟨_,mono_seq (i := j.comp i) ⟨hi.src,hj.tgt⟩ (h'.mono.comp h.mono t),
    ⟨u,z,⟨hu.src.trans hp.tgt,hu.tgt⟩,⟨hz.src,hz.tgt.trans hq.tgt⟩,
      ⟨⟨hu.tgt.trans hz.src.symm,?_⟩,?_,?_⟩⟩⟩
  · rw [iu,kz,Arr.im_comp,h'.eq]
  · exact ku.trans (by rw [krj,Arr.map_ker])
  · exact iz.trans (by rw [hz.tgt];exact h'.epi)

end EvalReduction.Core
