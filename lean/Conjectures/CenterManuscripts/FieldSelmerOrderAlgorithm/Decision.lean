import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Screen
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Fails
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosSpec
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealCodeDone

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable Build Witness.Code
open IntegralOrbit (Place)
namespace Judge

abbrev Positive := Input × ℕ × Cert × Word → Prop
abbrev Negative := Args → Prop
abbrev Arch := RealSel.Args → Prop
def ready (T : Ops) (x : Request) := screen T (stage x) (keys x) (level x) (word x)
def posIn (x : Request) := (x.1.1,level x,x.1.2.2,word x)
def negIn (x : Request) := (stage x,keys x,points x,word x)
def realIn (b : Bool) (x : Request) := (stage x,level x,keys x,points x,word x,b)

def decision (T : Ops) (p : Positive) (n : Negative) (a : Arch) (x : Request) : Prop :=
  (x.2.2 = true ∧ ready T x = true ∧ a (realIn true x) ∧ p (posIn x)) ∨
  (¬ x.2.2 = true) ∧ ((¬ ready T x = true) ∨ a (realIn false x) ∨ n (negIn x))

lemma decisionRE (T : Ops) {p : Positive} {n : Negative} {a : Arch}
    (hp : REPred p) (hn : REPred n) (ha : REPred a) : REPred (decision T p n a) := by
  have hp' := pullRE hp (show Computable posIn from
    (fst.comp fst).pair (levelC.pair ((snd.comp (snd.comp fst)).pair wordC)))
  have hn' := pullRE hn (show Computable negIn from
    stageC.pair (keysC.pair (pointsC.pair wordC)))
  have ha' (b : Bool) := pullRE ha (show Computable (realIn b) from
    stageC.pair (levelC.pair (keysC.pair (pointsC.pair (wordC.pair (const b))))))
  have hb : Computable (fun x : Request => x.2.2) := snd.comp snd
  have ht : Computable (ready T) := screenC T stageC keysC levelC wordC
  exact eitherRE (bothRE (boolRE hb) (bothRE (boolRE ht) (bothRE (ha' true) hp')))
    (bothRE (noRE hb) (eitherRE (noRE ht) (eitherRE (ha' false) hn')))

theorem classify (pos : Pos.PosSpec) : EligibleSpec := by
  obtain ⟨p,hp,hp'⟩ := pos
  obtain ⟨n,hn,hn'⟩ := negative
  obtain ⟨a,ha,ha'⟩ := RealSel.code_done
  obtain ⟨T⟩ := ops
  refine ⟨decision T p n a,decisionRE T hp hn ha,?_⟩
  intro K _ _ E _ M H _ _ _ _ α x m t w β c hα he hm d hi hβ h hw b
  let u : Request := ((x,m,t),w,b)
  have hr : ready T u = true ↔ coc E c ∧ ∀ σ, m • (c σ).val = 0 := screen_iff T h hw
  change decision T p n a u ↔ _
  rw [decision,hr]
  by_cases hg : coc E c ∧ ∀ σ, m • (c σ).val = 0
  · have ar (j : Bool) : a (realIn j u) ↔ (j = true ↔
        ∀ v : InfinitePlace K, localSolution E (rise E c) v.Completion) :=
      (ha' d h hw j).trans (iff_congr Iff.rfl ((RealSel.done d).2 c hg.1 hg.2))
    have pa : p (posIn u) ↔ ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K) :=
      hp' (x:=x) (t:=t) hα he hm d hi hβ h hw hg.1 hg.2
    have na : n (negIn u) ↔ ¬ ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K) :=
      hn' (by omega) d h hw hg.1
    rw [ar,ar,pa,na,Count.Eligible]
    have hbu : u.2.2 = b := rfl
    simp only [hbu,hg.1,hg.2,true_and,not_true_eq_false,false_or, Bool.false_eq_true,
      false_iff, true_iff]
    tauto
  have bad : ¬ Count.Eligible E m c := fun t => hg ⟨t.1,t.2.1⟩
  have hbu : u.2.2 = b := rfl
  simp [hg,bad,hbu]
end Judge

end
end SelOrder
