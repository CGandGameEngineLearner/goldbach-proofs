import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealDone

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

open Conjectures.CenterManuscripts FieldSysCommon Computable PRank.Build

abbrev Args := Input × ℕ × List A × List PtCode × Code.Word × Bool

def CodeSpec : Prop :=
    ∃ test : Args → Prop, REPred test ∧
      ∀ {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
        [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
        {E : WeierstrassCurve K} [E.IsElliptic]
        {β : H} {s : Input} {gs : List A} {ps : List PtCode} {w : Code.Word}
        {c : Cand E H (4*m)},
        SplitData E (4*m) M H → Code.Setup β E (4*m) s gs ps →
        Code.read β s gs w c → ∀ b : Bool, test (s,m,gs,ps,w,b) ↔ (b = true ↔ Test E c)

end RealSel
end
