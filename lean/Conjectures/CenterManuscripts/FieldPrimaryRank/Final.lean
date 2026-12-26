import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.PackCode
import Conjectures.CenterManuscripts.FieldPrimaryRank.UpperSearch
import Conjectures.CenterManuscripts.FieldPrimaryRank.Residue

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X : Type} [Primcodable X]

abbrev Problem := Input × ℕ × ℕ
abbrev ProofData := Cert × ℕ × List A
abbrev GTest := (Input × ℕ) × Cert → Prop
abbrev LTest := A × ℕ × List A → Prop

def reject (T : Ops) (x : Problem) (w : ProofData) :=
  !pack T (translate w.1.h w.1.a0 x.1) (autos w.1) w.1.points x.2.1 x.2.2 w.2.1 w.2.2

lemma rejectC (T : Ops) : Computable₂ (reject T) := by
  have x := fst (α:=Problem) (β:=ProofData)
  have y := snd (α:=Problem) (β:=ProofData)
  have t := fst.comp y
  have s := translateC (fst.comp t) (fst.comp (snd.comp t)) (fst.comp x)
  have p := snd.comp (snd.comp (snd.comp t))
  exact (Primrec.not.to_comp.comp (packC T s (autosC.comp t) p (fst.comp (snd.comp x))
    (snd.comp (snd.comp x)) (fst.comp (snd.comp y)) (snd.comp (snd.comp y)))).to₂

def upper (T : Ops) (g : GTest) (l : LTest) (x : Problem) : Prop :=
  ∃ w : ProofData, g ((x.1,2*x.2.1),w.1) ∧ l (w.1.h,w.2) ∧ reject T x w = true

lemma upper_re (T : Ops) {g : GTest} {l : LTest} (hg : REPred g) (hl : REPred l) :
    REPred (upper T g l) := by
  obtain ⟨G,cG,eG⟩ := Upper.robust hg
  obtain ⟨L,cL,eL⟩ := Upper.robust hl
  let b (x : Problem) (t : ProofData × ℕ × ℕ) :=
    G (((x.1,2*x.2.1),t.1.1),t.2.1) && L ((t.1.1.h,t.1.2),t.2.2) && reject T x t.1
  have hb : Computable₂ b := by
    have x := fst (α:=Problem) (β:=ProofData × ℕ × ℕ)
    have y := snd (α:=Problem) (β:=ProofData × ℕ × ℕ)
    have w := fst.comp y
    have h := Primrec.nat_mul.to_comp.comp (const 2) (fst.comp (snd.comp x))
    have a := cG.to_comp.comp ((((fst.comp x).pair h).pair (fst.comp w)).pair (fst.comp (snd.comp y)))
    have d := cL.to_comp.comp (((fst.comp (fst.comp w)).pair (snd.comp w)).pair (snd.comp (snd.comp y)))
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp a d) ((rejectC T).comp x w)).to₂
  apply (existsRE hb).of_eq
  intro x
  simp only [upper,b,Bool.and_eq_true,eG,eL]
  constructor
  · rintro ⟨⟨w,i,j⟩,⟨a,b⟩,c⟩;exact ⟨w,⟨i,a⟩,⟨j,b⟩,c⟩
  rintro ⟨w,⟨i,a⟩,⟨j,b⟩,c⟩;exact ⟨(w,i,j),⟨a,b⟩,c⟩

lemma achieved : UpperSpec := by
  obtain ⟨T⟩ := ops
  obtain ⟨g,hg,gOK⟩ := build
  obtain ⟨R,hR,rOK⟩ := residue
  refine ⟨upper T g R,upper_re T hg hR,?_⟩
  intro K _ _ a l ha b c d e f E hE m hm N
  let y : Input := (l,b,c,d,e,f)
  obtain ⟨hex,hs⟩ := @gOK K _ _ a l ha b c d e f hE (2*m) (by omega)
  have checkH (t : Cert) (ht : g ((y,2*m),t)) :
      ∃ M H : IntermediateField K (L K), ∃ (_ : NumberField M) (_ : NumberField H)
        (_ : Normal K H) (β : H), Nonempty (SplitData E (2*m) M H) ∧ valid β t.h ∧
          Setup β E (2*m) (translate t.h t.a0 y) (autos t) t.points := by
    obtain ⟨M,H,hM,hH,β,⟨data⟩,hn,hn',_,hβ,h0,hc,hp⟩ := hs t ht
    exact ⟨M,H,hM,hH,hn,β,⟨data⟩,hβ,hβ,val_curve h0 _ _ _ _ _ _,
      keys_total ha hβ h0 hc,pts_total data hp⟩
  constructor
  · rintro ⟨⟨t,r,l'⟩,ht,hR',hr⟩
    obtain ⟨M,H,hM,hH,hn,β,⟨data⟩,hβ,h⟩ := checkH t ht
    have cover := ((rOK β hβ r).2 l' hR').2
    by_contra! hle
    have yes := (pack_spec T h).mpr (attain E data hm hle cover)
    change (!pack T (translate t.h t.a0 y) (autos t) t.points m N r l') = true at hr
    rw [yes] at hr;contradiction
  intro hlt
  obtain ⟨t,ht⟩ := hex
  obtain ⟨M,H,hM,hH,hn,β,⟨data⟩,hβ,h⟩ := checkH t ht
  obtain ⟨r,hr⟩ := blocked E data hm hlt
  obtain ⟨⟨l',hl⟩,hsound⟩ := rOK β hβ r
  refine ⟨(t,r,l'),ht,hl,?_⟩
  change (!pack T (translate t.h t.a0 y) (autos t) t.points m N r l') = true
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,pack_spec T h]
  exact fun yes => hr (monotone_pack E (hsound l' hl).1 yes)

theorem done : Target := upper_search achieved
end Code
end Witness
end
end PRank
