import Conjectures.LanglandsBridges.Assembly.LiuV4.SharpBoth
namespace LiuGlobalTransfer
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 35000
set_option synthInstance.maxHeartbeats 300000

theorem reciprocityOfSharpTransfer (all : SharpTransferV4) : SharpReciprocityV4 := by
  classical
  unfold SharpReciprocityV4
  intro p l hp hl F k hf halg hff hk hnorm hka hcl ι hpl B Γ P q c geom W
    M Z coord pt A cr hopf Pts eval cls con unip sm conn red
  obtain ⟨m,U,H,E,hm,sur,mul,evU,kerU,closed,prime,reductive,overF,points,
    r,D,h,α,β,two,unique,reflD,reduced,reg,dual,stable,fixed,finite,op,
    n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,par,
    e,d,ef,ei,dc,twist,ds,dg,rational,tensor,chart,native,other⟩ :=
    all p l F k ι hpl A sm conn red
  refine ⟨m,U,H,E,hm,sur,mul,evU,kerU,closed,prime,reductive,overF,points,
    r,D,h,α,β,two,unique,reflD,reduced,reg,dual,stable,fixed,finite,op,
    n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,par,
    e,d,ef,ei,dc,twist,ds,dg,rational,tensor,chart,?_,?_⟩
  · obtain ⟨η,pol,inv,act,_,realize⟩ := native
    exact ⟨η,pol,inv,act,realize⟩
  · intro m₀ L₀ u₀ τ₀ hm₀ based ke
    obtain ⟨η,pol,inv,act,_,realize⟩ := other m₀ L₀ u₀ τ₀ hm₀ based ke
    exact ⟨η,pol,inv,act,realize⟩

theorem sharpTransferIffBoth :
    SharpTransferV4 ↔ SharpTransferV4 ∧ SharpReciprocityV4 :=
  ⟨fun h => ⟨h,reciprocityOfSharpTransfer h⟩,And.left⟩
#print axioms reciprocityOfSharpTransfer
#print axioms sharpTransferIffBoth
end LiuGlobalTransfer
