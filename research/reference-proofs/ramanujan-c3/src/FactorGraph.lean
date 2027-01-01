import LocalPeriod
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
    {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
    {C : PinnedAction D} {p : PlaceLift v}
    {V W X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {π : G.group.adelic →* End ℂ V}
    {τ : G.group.localPoints v →* End ℂ W} {σ : G.group.localPoints v →* End ℂ X}
    {legs : LeviLegFamily C p} {o : NormalizedOrders F}
    {Q : LocalWD p.frame (localDual B p)}

theorem factor_surjection (hi : SmoothIrreducible π)
    (ht : LocalFactor G π v τ) (hs : LocalFactor G π v σ) :
    ∃ f : W →ₗ[ℂ] X, Function.Surjective f ∧ ∀ a x, f (τ a x) = σ a (f x) := by
  classical
  obtain ⟨f,hf,e⟩ := factor_link G.group.level v hi hs.1.1 ht.1.1 hs.2 ht.2
  have hb := UnitaryTransport.intertwiner_bijective ht.1 hs.1 (ContinuousMulEquiv.refl _) f hf e
  exact ⟨f,hb.2,e⟩

theorem transfer_graph (hi : SmoothIrreducible π) (ht : LocalFactor G π v τ)
    (hs : LocalFactor G π v σ) (h : LocalInductionGraph legs o τ Q) :
    LocalInductionGraph legs o σ Q := by
  obtain ⟨f,hf,e⟩ := factor_surjection hi ht hs
  obtain ⟨S,R,L,K,N,b,U,Y,u₁,u₂,y₁,y₂,ρ,η,P,hp,⟨hd,χ,hχ,hq⟩,hR⟩ := h
  obtain ⟨_,_,hρ,δ,hδ,q,sq,eq⟩ := hq
  refine ⟨S,R,L,K,N,b,U,Y,u₁,u₂,y₁,y₂,ρ,η,P,hp,⟨hd,χ,hχ,hs.1.1,hs.1.2.1,hρ,
    δ,hδ,f.comp q,hf.comp sq,?_⟩,hR⟩
  intro a x
  rw [LinearMap.comp_apply,eq,e]
  rfl
