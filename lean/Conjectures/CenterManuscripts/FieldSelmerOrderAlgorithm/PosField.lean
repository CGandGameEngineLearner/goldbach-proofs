import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosSpec

namespace SelOrder.Pos
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness PRank.Build NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
  {m q D : ℕ} {β : H}

variable {J : IntermediateField K (L K)} [NumberField J]
  {a : K} {x : Input} {t j : Cert} {w : Code.Word} {u : A} {δ : J}
  {i : H →ₐ[K] J} {c : Cand E H q} {T : Ops}

def fieldCheck (T : Ops) (x : Input) (t j : Cert) (u : A) :=
  baseCheck T x.1 j.h j.a0 && table T j.h j.h j.conj &&
    eqA j.h (subA u t.h) [] && eqA j.h (subA u t.a0) j.a0

lemma fieldCheckC (T : Ops) {X : Type} [Primcodable X] {x : X → Input} {t j : X → Cert}
    {u : X → A} (hx : Computable x) (ht : Computable t) (hj : Computable j) (hu : Computable u) :
    Computable fun a => fieldCheck T (x a) (t a) (j a) (u a) := by
  have h := fst.comp hj
  have a := fst.comp (snd.comp hj)
  have b := baseCheckC T (fst.comp hx) h a
  have d := tableC T h h (fst.comp (snd.comp (snd.comp hj)))
  have e := eqAC.comp (h.pair ((subAC.comp hu (fst.comp ht)).pair (const [])))
  have f := eqAC.comp (h.pair ((subAC.comp hu (fst.comp (snd.comp ht))).pair a))
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp b d) e) f

lemma lift_alg (ha : valid a x.1) (hb : valid β t.h)
    (hβ : val β t.a0 = algebraMap K H a)
    (hz : val (val δ u) t.h = 0) (he : val (val δ u) t.a0 = algebraMap K J a) :
    ∃ i : H →ₐ[K] J, val δ u = i β := by
  let b := RankPlane.genBasis β hb
  have h0 : Polynomial.aeval (val δ u) (minpoly ℚ b.gen) = 0 := by
    rw [show b.gen = β by rfl,hb.1];exact hz
  let ψ := b.lift _ h0
  have hψ : ψ β = val δ u := b.lift_gen _ h0
  have hc : ψ (algebraMap K H a) = algebraMap K J a := by
    rw [← hβ]
    exact (Code.val_map ψ.toRingHom β _).trans (by change val (ψ β) _ = _;rw [hψ,he])
  have hK (k : K) : ψ (algebraMap K H k) = algebraMap K J k := by
    obtain ⟨z,rfl⟩ := (show Function.Surjective (val a) from FieldRect.val_onto a ha.2) k
    rw [Code.val_map,Code.val_map]
    exact (Code.val_map ψ.toRingHom _ z).trans (congrArg (fun y => val y z) hc)
  exact ⟨{ψ.toRingHom with commutes' := hK},hψ.symm⟩

lemma field_sound (ha : valid a x.1) (hb : valid β t.h)
    (hβ : val β t.a0 = algebraMap K H a) (h : fieldCheck T x t j u = true) :
    ∃ J : IntermediateField K (L K), ∃ (_ : NumberField J) (_ : Normal K J) (_ : Normal ℚ J),
    ∃ (δ : J) (i : H →ₐ[K] J), valid δ j.h ∧ val δ j.a0 = algebraMap K J a ∧
      val δ u = i β := by
  simp only [fieldCheck,Bool.and_eq_true] at h
  obtain ⟨F,hF,nF,b,hb',hx⟩ := base_realize h.1.1.1
  obtain ⟨φ,hφ⟩ := chooseImage ha hx
  obtain ⟨J,hJ,δ,hd,hd0,_⟩ := Build.image ha hb' φ j.a0 hφ
  have hm : (pol j.h).Monic := (RankPlane.legal_of hd).1
  have hn := (normal_iff hd).mpr (holds_of_table hd hm h.1.1.2)
  have hz := (eqA_iff δ hd.1 _ _).mp h.1.2
  have he := (eqA_iff δ hd.1 _ _).mp h.2
  rw [val_subA,val_nil] at hz
  rw [val_subA,hd0] at he
  obtain ⟨i,hi⟩ := lift_alg ha hb hβ hz he
  exact ⟨J,hJ,Normal.tower_top_of_normal ℚ K J,hn,δ,i,hd,hd0,hi⟩

lemma field_complete [Normal ℚ J] (T : Ops) (ha : valid a x.1) (hb : valid β t.h)
    (hβ : val β t.a0 = algebraMap K H a) (i : H →ₐ[K] J) :
    ∃ (j : Cert) (u : A) (δ : J), fieldCheck T x t j u = true ∧ valid δ j.h ∧
      val δ j.a0 = algebraMap K J a ∧ val δ u = i β := by
  obtain ⟨δ,l,hd,hi⟩ := presentation J
  have onto : Function.Surjective (val δ) := FieldRect.val_onto δ hd.2
  obtain ⟨u,hu⟩ := onto (i β)
  obtain ⟨a0,ha0⟩ := onto (algebraMap K J a)
  have hm : (pol l).Monic := (RankPlane.legal_of hd).1
  obtain ⟨cs,hc⟩ := table_exists T hd hm ((normal_iff hd).mp inferInstance)
  refine ⟨(l,a0,cs,[]),u,δ,?_,hd,ha0,hu⟩
  simp only [fieldCheck,Cert.h,Cert.a0,Cert.conj,Bool.and_eq_true,base_complete T ha hd hi ha0,
    hc,eqA_iff δ hd.1,val_subA,val_nil,hu,ha0]
  have hv (z : A) : val (i β) z = i (val β z) := (Code.val_map i.toRingHom β z).symm
  refine ⟨⟨⟨by trivial,by trivial⟩,?_⟩,?_⟩
  · change val (i β) t.h = 0
    rw [hv,val,← hb.1,minpoly.aeval,map_zero]
  · change val (i β) t.a0 = _
    rw [hv,hβ];exact i.commutes a

end
end SelOrder.Pos
