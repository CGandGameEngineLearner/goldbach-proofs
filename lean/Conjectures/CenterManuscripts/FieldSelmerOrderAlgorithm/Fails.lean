import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Meets
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Reject
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Semi

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable Build Witness.Code
open IntegralOrbit (Place)
namespace Judge

abbrev Args := Input × List A × List PtCode × Word
def fails (T : Ops) (test : LTest) (x : Args) : Prop :=
  ∃ t : ℕ × List A, test (x.1.1,t) ∧
    ¬ testAll T x.1 x.2.1 x.2.2.1 t.1 t.2 x.2.2.2 = true

lemma failsRE (T : Ops) {test : LTest} (h : REPred test) : REPred (fails T test) := by
  let X := Args × ℕ × List A
  have x := fst (α:=Args) (β:=ℕ × List A)
  have y := snd (α:=Args) (β:=ℕ × List A)
  have a := fst.comp x
  have b := snd.comp x
  have c := snd.comp b
  have l := pullRE h ((fst.comp a).pair y)
  have t := testAllC T a (fst.comp b) (fst.comp c) (fst.comp y) (snd.comp y) (snd.comp c)
  exact quantRE (bothRE l (noRE t))

def FailSpec : Prop :=
  ∃ no : Args → Prop, REPred no ∧
  ∀ {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
    {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
    {q : ℕ} {β : H} {s : Input} {gs : List A} {ps : List PtCode}
    {w : Word} {c : Cand E H q}, 4 ≤ q → SplitData E q M H →
    Setup β E q s gs ps → read β s gs w c → coc E c →
    (no (s,gs,ps,w) ↔ ¬ ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K))

lemma negative : FailSpec := by
  obtain ⟨T⟩ := ops
  obtain ⟨R,hR,rOK⟩ := residue
  refine ⟨fails T R,failsRE T hR,?_⟩
  intro K _ _ E _ M H _ _ _ q β s gs ps w c hq d h hw hc
  constructor
  · rintro ⟨⟨n,l⟩,hr,hn⟩ hf
    exact hn ((testAll_spec T h hw n l).mpr (Places.meets hc hf (((rOK β h.pres n).2 l hr).2)))
  intro hn
  obtain ⟨n,l,hr,ht⟩ := Places.reject (β:=β) (test:=R) (l:=s.1) d hq
    (fun n => ⟨(rOK β h.pres n).1,fun t ht => ((rOK β h.pres n).2 t ht).1⟩) hn
  exact ⟨(n,l),hr,fun e => ht ((testAll_spec T h hw n l).mp e)⟩
end Judge

end
end SelOrder
