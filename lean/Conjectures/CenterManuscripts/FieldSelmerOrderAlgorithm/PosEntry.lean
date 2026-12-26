import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosPair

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

def entryCheck (T : Ops) (x : Input) (t : Cert) (w : Code.Word) (j : Cert) (u : A)
    (D : ℕ) (p : Entry) : Bool :=
  T.integral j.h p.1 && Ops.onCurve (tr x j) p.2 &&
  (Code.autos j).all fun g => (Code.autos t).all fun r => pairCheck T x t w j u D p g r

set_option maxHeartbeats 1000000 in
lemma entryCheckC (T : Ops) {x : X → Input} {t j : X → Cert} {w : X → Code.Word}
    {u : X → A} {d : X → ℕ} {p : X → Entry}
    (hx : Computable x) (ht : Computable t) (hw : Computable w) (hj : Computable j)
    (hu : Computable u) (hd : Computable d) (hp : Computable p) :
    Computable fun a => entryCheck T (x a) (t a) (w a) (j a) (u a) (d a) (p a) := by
  have h := fst.comp hj
  have h1 := T.integralC.comp h (fst.comp hp)
  have h2 := Ops.onCurveC (translateC h (fst.comp (snd.comp hj)) hx) (snd.comp hp)
  have h3 : Computable (fun a : (X × A) × A =>
      pairCheck T (x a.1.1) (t a.1.1) (w a.1.1) (j a.1.1) (u a.1.1) (d a.1.1)
        (p a.1.1) a.1.2 a.2) :=
    pairCheckC T (hx.comp (fst.comp fst)) (ht.comp (fst.comp fst))
      (hw.comp (fst.comp fst)) (hj.comp (fst.comp fst)) (hu.comp (fst.comp fst))
      (hd.comp (fst.comp fst)) (hp.comp (fst.comp fst)) (snd.comp fst) snd
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2)
    (allC (Code.autosC.comp hj) (allC (Code.autosC.comp (ht.comp fst)) h3.to₂).to₂)

def Honest (β : H) (c : Cand E H q) (D : ℕ) (i : H →ₐ[K] J) (p : J × Pts E J) : Prop :=
  IsIntegral ℤ p.1 ∧
    ∀ (γ : GalH K J) (ρ : GalH K H), γ (i β) = i (ρ β) →
      Witness.Action E γ p.2 - p.2 = embed E i (c ρ).val ∨
      IsIntegral ℤ (p.1 * γ p.1 / (D:J))

lemma entryCheck_iff [E.IsElliptic] (T : Ops) (ht : baseSetup β E q x t)
    (hj : extSetup δ E x j) (hw : Code.read β (tr x t) (Code.autos t) w c)
    (hi : val δ u = i β) (p : Entry) :
    entryCheck T x t w j u D p = true ↔
      ∃ P : Pts E J, Code.Dec δ p.2 P ∧ Honest β c D i (val δ p.1,P) := by
  unfold entryCheck
  rw [Bool.and_eq_true,Bool.and_eq_true,T.integral_iff δ (show valid δ j.h from hj.pres),
    curve_pt hj]
  constructor
  · rintro ⟨⟨hint,⟨P,hp⟩⟩,h⟩
    exact ⟨P,hp,hint,(hj.keys.all (fun _ _ hg => ht.keys.all
      (fun _ _ hr => pairCheck_iff T hj hw hi hp hg hr))).mp h⟩
  · rintro ⟨P,hp,hint,h⟩
    exact ⟨⟨hint,P,hp⟩,(hj.keys.all (fun _ _ hg => ht.keys.all
      (fun _ _ hr => pairCheck_iff T hj hw hi hp hg hr))).mpr h⟩

end
end SelOrder.Pos
