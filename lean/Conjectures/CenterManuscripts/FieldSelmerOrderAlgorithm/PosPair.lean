import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosPoint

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
variable {X : Type} [Primcodable X]

abbrev Entry := A × PtCode

def intDiv (T : Ops) (h : A) (D : ℕ) (z : A) :=
  T.integral h (mulA z (T.inv h (numA D)))

lemma intDivC (T : Ops) {h z : X → A} {d : X → ℕ} (hh : Computable h) (hd : Computable d)
    (hz : Computable z) : Computable fun a => intDiv T (h a) (d a) (z a) :=
  T.integralC.comp hh (mulAC.comp hz (T.invC.comp hh (numAC.comp hd)))

lemma intDiv_iff (T : Ops) {h : A} (hd : valid δ h) (D : ℕ) (z : A) :
    intDiv T h D z = true ↔ IsIntegral ℤ (val δ z / (D:J)) := by
  rw [intDiv,T.integral_iff δ hd,val_mulA,T.inv_spec δ hd,numA,val_single,div_eq_mul_inv]
  have hq : ((D:ℚ) : J) = (D:J) := by simp
  rw [hq]
  rfl

def pairCheck (T : Ops) (x : Input) (t : Cert) (w : Code.Word) (j : Cert) (u : A)
    (D : ℕ) (p : Entry) (g r : A) :=
  !(eqA j.h (subA g u) (subA u r)) ||
    (eqPt j.h (Code.subPt T (tr x j) (recode g p.2) p.2)
      (recode u (Code.fetch (tr x t) (Code.autos t) w r)) ||
    intDiv T j.h D (mulA p.1 (subA g p.1)))

lemma pairCheckC (T : Ops) {x : X → Input} {t j : X → Cert} {w : X → Code.Word}
    {u g r : X → A} {d : X → ℕ} {p : X → Entry}
    (hx : Computable x) (ht : Computable t) (hw : Computable w) (hj : Computable j)
    (hu : Computable u) (hd : Computable d) (hp : Computable p) (hg : Computable g)
    (hr : Computable r) :
    Computable fun a => pairCheck T (x a) (t a) (w a) (j a) (u a) (d a) (p a) (g a) (r a) := by
  have h := fst.comp hj
  have h1 := eqAC.comp (h.pair ((subAC.comp hg hu).pair (subAC.comp hu hr)))
  have hs := translateC h (fst.comp (snd.comp hj)) hx
  have hl := Code.subPtC T hs (recodeC.comp hg (snd.comp hp)) (snd.comp hp)
  have hs' := translateC (fst.comp ht) (fst.comp (snd.comp ht)) hx
  have hz := recodeC.comp hu (Code.fetchC hs' (Code.autosC.comp ht) hw hr)
  have h2 := eqPtC.comp (h.pair (hl.pair hz))
  have h3 := intDivC T h hd (mulAC.comp (fst.comp hp) (subAC.comp hg (fst.comp hp)))
  exact Primrec.or.to_comp.comp (Primrec.not.to_comp.comp h1) (Primrec.or.to_comp.comp h2 h3)

lemma pairCheck_iff (T : Ops) (hj : extSetup δ E x j)
    (hw : Code.read β (tr x t) (Code.autos t) w c) (hi : val δ u = i β)
    {p : Entry} {P : Pts E J} (hp : Code.Dec δ p.2 P)
    {g r : A} {γ : GalH K J} {ρ : GalH K H} (hg : Code.Key δ g γ) (hr : Code.Key β r ρ) :
    pairCheck T x t w j u D p g r = true ↔
      (γ (i β) = i (ρ β) → Witness.Action E γ P - P = embed E i (c ρ).val ∨
      IsIntegral ℤ (val δ p.1 * γ (val δ p.1) / (D:J))) := by
  have hδ : valid δ j.h := hj.pres
  have e1 := Code.dec_sub T hj (Code.dec_acted hg hp) hp
  have e2 := recode_dec hi (hw r ρ hr)
  have e3 := Code.dec_eq hj e1 e2
  have he : val δ (subA u r) = i (ρ β) := by
    rw [val_subA,hi]
    exact (Code.val_map i.toRingHom β r).symm.trans (congrArg i hr)
  have hq : eqA j.h (subA g u) (subA u r) = true ↔ γ (i β) = i (ρ β) := by
    rw [eqA_iff δ hδ.1,he,Code.transform hg,hi]
  unfold pairCheck
  change eqPt j.h _ _ = true ↔ _ at e3
  rw [Bool.or_eq_true,Bool.or_eq_true,e3,intDiv_iff T hδ,val_mulA,Code.transform hg,
    Bool.not_eq_true',← Bool.not_eq_true,hq]
  tauto

end
end SelOrder.Pos
