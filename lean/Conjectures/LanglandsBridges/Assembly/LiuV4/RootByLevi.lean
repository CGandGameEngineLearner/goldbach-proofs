import Conjectures.LanglandsBridges.Assembly.LiuV4.RootedComplete
namespace LiuGlobalTransfer
set_option maxHeartbeats 34000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 200000

theorem rootFromComplete (main : RootedComplete) : RootedTask := by
  classical
  unfold RootedTask
  intro p l n r hp hl F k hF hRat hFun hk hPad hAlg hak ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hD hpl hn heq hG hL hr ho hh hd hpL hpG hco hcon field elliptic hv hu
  by_cases hs : ∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y'
  · exact main p l n r F k ι S w u D h G L ρ V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
      hco hcon field hv hu hs
  have op : IsOpen (τ.ker : Set Γ) := by
    rwa [show (τ.ker : Set Γ) = (σ.ker : Set Γ) from Set.ext fun g => (hd g).1.symm]
  obtain ⟨ψ,co,ct,fd,cr,ker,same⟩ :=
    Conjectures.LanglandsBridges.V4TwistedWeilCompleteSemisimplification l n k Γ
      (Trace.group p F) geom L τ ρ hn (fun _ x => LB4.geometric_in_weil x) op
      hL.1 hL.2.1 hL.2.2.1 (fun g => (hd g).2.2.1) hco hcon field
  let U' := {v : P | ∀ g∈(V v).inertiaSubgroup F,C g.val ∧ ψ g.val=1}
  have sub : U ⊆ U' := by
    intro v hv' g hg
    obtain ⟨c₁,c₂⟩ := hv' g hg
    exact ⟨c₁,(ker _ (LB4.geometric_in_weil (LB4.inertia_geometric p _ g hg)) ((hd _).1.mp c₁)).1 c₂⟩
  obtain ⟨H,K,mem,cut,f,N,le,nz,inv,left,level,smooth,adm,_,spec⟩ :=
    main p l n r F k ι S w u D h G L ψ V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
      co ct fd hv (hu.subset (Set.compl_subset_compl.mpr sub)) (by
        intro Y hy
        obtain ⟨Z,hz,cp⟩ := cr Y (fun g hg e => hy g hg ((hd g).1.mpr e))
        exact ⟨Z,fun g hg e => hz g hg ((hd g).1.mp e),cp⟩)
  refine ⟨H,K,mem,cut,f,N,le,nz,inv,left,?_,smooth,adm,fun h => (hs h).elim,?_⟩
  · intro a ha hb
    apply level a
    · intro v _
      by_cases h : v ∈ U
      · exact ha v h
      rw [hb v h]
      exact (K v).one_mem
    · exact fun v h => hb v (fun e => h (sub e))
  intro v h fr base unif
  obtain ⟨gf,uf,all⟩ := spec v (sub h)
  refine ⟨gf,uf,?_⟩
  intro g hg
  obtain ⟨hw,each⟩ := all g hg
  refine ⟨hw,?_⟩
  intro t ht upper
  obtain ⟨iw,z,φ,ss,evφ,sp⟩ := each t ht
  exact ⟨iw,z,φ,((same g.val hw).2.2 (fun i => (ev z (u i)).val)).2.mpr ss,evφ,sp⟩

theorem rootedByLevi (ell : EllipticTask) (lift : InductionTask) : RootedTask :=
  rootFromComplete (rootedComplete ell lift)
#print axioms rootFromComplete
#print axioms rootedByLevi
end LiuGlobalTransfer
