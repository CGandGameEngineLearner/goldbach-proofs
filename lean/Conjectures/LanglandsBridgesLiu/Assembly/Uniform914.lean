import Conjectures.LanglandsBridgesLiu.Assembly.Published913
namespace LiuGlobalTransfer
set_option maxHeartbeats 600000000
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 300000
theorem monodromyOfUniform (hr : UniformReciprocity) : FullMonodromyReciprocity := by
  classical
  unfold FullMonodromyReciprocity
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff red elliptic hv fin
  refine hr p l n r F k ι S w u D h G L ρ V σ τ hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff ?_ hv fin
  intro Y hy
  let _ : CharZero k := ⟨by
    intro a b hab
    have h := congrArg ι hab
    simpa using h⟩
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have hred : ReductiveClosure (fun g => g ∈ W₀) (fun g => (ρ g).val * TJ.perm k τ g) := by
    change ReductiveClosure (fun g => g ∈ (W₀ : Set Γ)) _
    rw [hw]
    exact red
  obtain ⟨Z,hz,co⟩ := complementOnKernel W₀ τ (fun g => (ρ g).val)
    (fun g hg a ha => coc g ((ew _).mp hg) a ((ew _).mp ha)) hred Y
    (fun g hg e => hy g ((ew _).mp hg) ((equiv g).1.mpr e))
  exact ⟨Z,fun g hg e => hz g ((ew _).mpr hg) ((equiv g).1.mp e),co⟩

theorem keepUniform (h : UniformReciprocity) : UniformReciprocity := h

open Lean Elab Command in
run_cmd liftCoreM do
  let mut subst : List (Name × Name) :=
    [(``RootedTask, ``UniformReciprocity), (``uniformByRooted, ``keepUniform),
     (``byRootedTask, ``monodromyOfUniform)]
  for n in [``crossTransfer, ``fullTargets, ``transferByCoordinatesDirect,
      ``bothForRootDatumDirect, ``givenBothModels, ``givenSix, ``givenAdelic,
      ``givenOriginal, ``givenTrace, ``givenFive, ``givenContinuous, ``givenMarked,
      ``givenFour, ``sharpGiven, ``sharpTransferV4] do
    let .thmInfo th ← getConstInfo n | throwError "missing {n}"
    let change := fun (e : Expr) => e.replace fun t => do
      let .const nm us := t | none
      return mkConst (← subst.lookup nm) us
    let newName := n.appendAfter "ViaUniform"
    let decl := Declaration.thmDecl { th with name := newName, type := change th.type, value := change th.value }
    addDecl decl
    subst := (n,newName) :: subst

theorem bothViaUniform (source : Published.Source) (target : UniformReciprocity) :
    DirectTransferV4 ∧ SharpReciprocityV4 := by
  rw [← directTransferEq]
  exact sharpTransferIffBoth.mp (sharpTransferV4ViaUniform recoveredChevalley provedLevels
    (traceIff.mpr (Published.sourceWindows source)) target)

#print axioms monodromyOfUniform
#print axioms sharpTransferV4ViaUniform
#print axioms bothViaUniform
end LiuGlobalTransfer
