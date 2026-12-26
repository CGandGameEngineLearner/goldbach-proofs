import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosList
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosField
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosDenom

namespace SelOrder.Pos
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness PRank.Build NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable


abbrev Question := Input × ℕ × Cert × Code.Word
abbrev Evidence := ℕ × Cert × A × List Entry

def postest (T : Ops) (p : Question) (e : Evidence) : Bool :=
  let x := p.1
  let t := p.2.2.1
  let w := p.2.2.2
  let D := e.1
  let j := e.2.1
  let u := e.2.2.1
  denom T t.h (need T x t) D && fieldCheck T x t j u && listCheck T x t w j u D e.2.2.2

set_option maxHeartbeats 1000000 in
lemma postestC (T : Ops) : Computable₂ (postest T) := by
  have hx : Computable (fun p : Question × Evidence => p.1.1) := fst.comp fst
  have ht : Computable (fun p : Question × Evidence => p.1.2.2.1) :=
    fst.comp (snd.comp (snd.comp fst))
  have hw : Computable (fun p : Question × Evidence => p.1.2.2.2) :=
    snd.comp (snd.comp (snd.comp fst))
  have hd : Computable (fun p : Question × Evidence => p.2.1) := fst.comp snd
  have hj : Computable (fun p : Question × Evidence => p.2.2.1) := fst.comp (snd.comp snd)
  have hu : Computable (fun p : Question × Evidence => p.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  have hp : Computable (fun p : Question × Evidence => p.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  have h1 := denomC T (fst.comp ht) (needC T hx ht) hd
  have h2 := fieldCheckC T hx ht hj hu
  have h3 := listCheckC T hx ht hw hj hu hd hp
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).to₂

set_option maxHeartbeats 1000000 in
theorem positive (tags : Places.TagsSpec) : PosSpec := by
  obtain ⟨T⟩ := ops
  refine ⟨_,existsRE (postestC T),?_⟩
  intro K _ _ E _ M H _ _ _ a x m t w β c ha he hm s hi hβ ht hw hc hk
  have hb : valid β t.h := ht.pres
  constructor
  · rintro ⟨⟨D,j,u,ps⟩,hp⟩
    simp only [postest,Bool.and_eq_true] at hp
    obtain ⟨⟨hd,hf⟩,hl⟩ := hp
    obtain ⟨hd0,d⟩ := denom_sound ht hi hd
    apply (tags hm s d hd0 hc hk).mp
    obtain ⟨J,hJ,hn,hn',δ,i,hδ,h0,hu⟩ := field_sound ha hb hβ hf
    have hcs := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hf).1).1).2
    have hj := ext_setup ha he hδ h0 hcs
    exact ⟨J,hJ,hn,hn',i,(listCheck_iff T ht hj hw hu D).mp ⟨ps,hl⟩⟩
  · intro h
    obtain ⟨D,hd⟩ := denom_exists T hb (need T x t)
    obtain ⟨hd0,d⟩ := denom_sound ht hi hd
    obtain ⟨J,hJ,hn,hn',i,hl⟩ := (tags hm s d hd0 hc hk).mpr h
    obtain ⟨j,u,δ,hf,hδ,h0,hu⟩ := field_complete T ha hb hβ i
    have hcs := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hf).1).1).2
    have hj := ext_setup ha he hδ h0 hcs
    obtain ⟨ps,hp⟩ := (listCheck_iff T ht hj hw hu D).mpr hl
    exact ⟨(D,j,u,ps),(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hd,hf⟩,hp⟩⟩

end
end SelOrder.Pos
