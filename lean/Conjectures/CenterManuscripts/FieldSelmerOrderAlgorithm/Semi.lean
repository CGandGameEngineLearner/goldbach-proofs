import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.EligibleSpec

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable Build

variable {X Y : Type} [Primcodable X] [Primcodable Y] {p q : X → Prop}
lemma pullRE (hp : REPred p) {f : Y → X} (hf : Computable f) : REPred fun y => p (f y) := by
  unfold REPred at hp
  exact hp.comp hf

lemma boolRE {f : X → Bool} (hf : Computable f) : REPred fun x => f x = true :=
  (ComputablePred.computable_iff.mpr ⟨_,hf,rfl⟩).to_re

lemma noRE {f : X → Bool} (hf : Computable f) : REPred fun x => ¬ f x = true := by
  apply (boolRE (Primrec.not.to_comp.comp hf)).of_eq;intro x
  simp

lemma bothRE (hp : REPred p) (hq : REPred q) : REPred fun x => p x ∧ q x := by
  obtain ⟨a,ha,ea⟩ := Upper.robust hp
  obtain ⟨b,hb,eb⟩ := Upper.robust hq
  let f (x : X) (n : ℕ × ℕ) := a (x,n.1) && b (x,n.2)
  have hf : Computable₂ f := (Primrec.and.to_comp.comp
    (ha.to_comp.comp (fst.pair (fst.comp snd))) (hb.to_comp.comp (fst.pair (snd.comp snd)))).to₂
  apply (existsRE hf).of_eq;intro x
  simp only [f,ea,eb,Bool.and_eq_true,Prod.exists]
  grind

lemma eitherRE (hp : REPred p) (hq : REPred q) : REPred fun x => p x ∨ q x := by
  obtain ⟨a,ha,ea⟩ := Upper.robust hp
  obtain ⟨b,hb,eb⟩ := Upper.robust hq
  let f (x : X) (n : ℕ) := a (x,n) || b (x,n)
  have hf : Computable₂ f := (Primrec.or.to_comp.comp ha.to_comp hb.to_comp).to₂
  apply (existsRE hf).of_eq;intro x
  simp [f,ea,eb,exists_or]

lemma quantRE [Inhabited Y] {r : X × Y → Prop} (h : REPred r) :
    REPred fun x => ∃ y, r (x,y) := by
  obtain ⟨a,ha,ea⟩ := Upper.robust h
  let f (x : X) (n : Y × ℕ) := a ((x,n.1),n.2)
  have hf : Computable₂ f :=
    (ha.to_comp.comp ((fst.pair (fst.comp snd)).pair (snd.comp snd))).to₂
  apply (existsRE hf).of_eq;intro x
  simp [f,ea]

end
end SelOrder
