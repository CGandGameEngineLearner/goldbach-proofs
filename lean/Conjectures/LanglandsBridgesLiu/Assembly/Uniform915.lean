import Conjectures.LanglandsBridgesLiu.Assembly.Uniform914
import Conjectures.LanglandsBridgesLiu.Assembly.Split913
namespace LiuGlobalTransfer
set_option maxHeartbeats 300000000
set_option maxRecDepth 64000
open Lean Elab Command in
run_cmd liftCoreM do
  let mut subst : List (Name × Name) :=
    [(``RootedTask, ``UniformReciprocity), (``uniformByRooted, ``keepUniform),
     (``byRootedTask, ``monodromyOfUniform)]
  for n in [``reciprocityAnyDual, ``reciprocityTwo, ``reciprocityContinuous,
      ``sharpReciprocity, ``sharpReciprocityV4] do
    let .thmInfo th ← getConstInfo n | throwError "missing {n}"
    let change := fun (e : Expr) => e.replace fun t => do
      let .const nm us := t | none
      return mkConst (← subst.lookup nm) us
    let newName := n.appendAfter "ViaUniform"
    let decl := Declaration.thmDecl { th with name := newName, type := change th.type, value := change th.value }
    addDecl decl
    subst := (n,newName) :: subst

theorem reciprocityViaUniform (h : UniformReciprocity) : Published.PSharpReciprocityV4 :=
  sharpReciprocityV4ViaUniform recoveredChevalley h
theorem reciprocityByDescent (s : Trivial913) (d : Descent913) : Published.PSharpReciprocityV4 :=
  reciprocityViaUniform (uniform913 s d)

theorem bothByDescent (source : Published.Source) (s : Trivial913) (d : Descent913) :
    Published.PSharpTransferV4 ∧ Published.PSharpReciprocityV4 :=
  sharpTransferIffBoth.mp (sharpTransferV4ViaUniform recoveredChevalley provedLevels
    (traceIff.mpr (Published.sourceWindows source)) (uniform913 s d))

#print axioms reciprocityViaUniform
#print axioms reciprocityByDescent
#print axioms bothByDescent
end LiuGlobalTransfer
