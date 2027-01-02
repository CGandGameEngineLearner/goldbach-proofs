import Conjectures.LanglandsBridgesLiu.Assembly.NoncommutativeSharpReciprocityV4
import Conjectures.LanglandsBridgesLiu.Assembly.NoncommutativeSharpTransferV4
namespace LiuGlobalTransfer
set_option maxHeartbeats 300000000
set_option maxRecDepth 65000
set_option synthInstance.maxHeartbeats 400000
theorem reciprocityFromNoncommutativeTransfer (all : NoncommutativeSharpTransferV4) : Published.PSharpReciprocityV4 := by
  classical
  apply noncommutativeReciprocity
  unfold NoncommutativeSharpReciprocityV4
  intro p l hp hl F k hf halg hff hk hnorm hka hcl ι hpl B Γ P q c geom W
    M Z coord pt A cr hopf Pts eval cls con unip noncomm sm conn red
  obtain ⟨m,U,H,E,hm,sur,mul,evU,kerU,closed,prime,reductive,overF,points,
    r,D,h,α,β,two,unique,reflD,reduced,reg,dual,stable,fixed,finite,op,
    n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,par,
    e,d,ef,ei,dc,twist,ds,dg,rational,tensor,chart,native,other⟩ :=
    all p l F k ι hpl A noncomm sm conn red
  refine ⟨m,U,H,E,hm,sur,mul,evU,kerU,closed,prime,reductive,overF,points,
    r,D,h,α,β,two,unique,reflD,reduced,reg,dual,stable,fixed,finite,op,
    n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,par,
    e,d,ef,ei,dc,twist,ds,dg,rational,tensor,chart,?_,?_⟩
  · obtain ⟨η,pol,inv,act,_,realize⟩ := native
    exact ⟨η,pol,inv,act,realize⟩
  · intro m₀ L₀ u₀ τ₀ hm₀ based ke
    obtain ⟨η,pol,inv,act,_,realize⟩ := other m₀ L₀ u₀ τ₀ hm₀ based ke
    exact ⟨η,pol,inv,act,realize⟩


theorem bothOnNoncommutative (source : NoncommutativeSharpTransferV4)
    (target : Published.Target ∨ Published.LocalCases) :
    DirectTransferV4 ∧ SharpReciprocityV4 := by
  have u : UniformReciprocity := target.elim
    (fun h => uniformByRooted (Published.targetRealization h))
    (fun h => Published.ofPlaces (Published.byCases h))
  exact ⟨directIffBoth.mpr (noncommutativeTransfer u source),
    reciprocityFromNoncommutativeTransfer source⟩

#print axioms reciprocityFromNoncommutativeTransfer
#print axioms bothOnNoncommutative
end LiuGlobalTransfer
