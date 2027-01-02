import Conjectures.LanglandsBridgesLiu.Assembly.RootStep923
import Conjectures.LanglandsBridgesLiu.Assembly.TorusSourceTransfer
namespace LiuGlobalTransfer
set_option maxHeartbeats 50000000
set_option maxRecDepth 42000

theorem sourceOnNonempty (c : RootedCuspTrace) (s : ActiveStep) : DeskCurrent3 :=
  windowsByStep (cuspByRooted c) (stepByActive s)

theorem jointOnNonempty (c : RootedCuspTrace) (s : ActiveStep)
    (t : Published.Target ∨ Published.LocalCases) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  Published.directOfEither (.inl (sourceOnNonempty c s)) (t.imp_right Published.byCases)

theorem publishedOnNonempty (c : RootedCuspTrace) (s : ActiveStep)
    (t : Published.Target ∨ Published.LocalCases) :
    Published.PSharpTransferV4 ∧ Published.PSharpReciprocityV4 :=
  directIffBoth.mp (jointOnNonempty c s t).1

#print axioms sourceOnNonempty
#print axioms jointOnNonempty
#print axioms publishedOnNonempty
end LiuGlobalTransfer
