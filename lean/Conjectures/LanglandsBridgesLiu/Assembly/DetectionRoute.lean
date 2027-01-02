import Conjectures.LanglandsBridgesLiu.Assembly.ModelComparisonRoute
import Conjectures.LanglandsBridges.Assembly.FiniteTransfer

namespace LiuGlobalTransfer
set_option maxHeartbeats 52000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 32000

-- Adapted from FiniteTransfer.uniformFromDetection, retaining the equality on the generator.
-- L-langlands-bridges-v4-finite-hecke-spectral-detection 1ad75282f8303891076bde6a2cfd11af9a521fb83f2835ae2605d87a4aad0b1a
theorem completeByDetection (hd : FiniteDetection) : RootedComplete := by
  classical
  unfold RootedComplete
  unfold FiniteDetection at hd
  have hs : ShortSums := Conjectures.LanglandsBridges.V4SphericalShortSumsGlobalConstituent
  unfold ShortSums at hs
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hD hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff elliptic hv fin ss
  obtain ⟨H,K,hH,hK,Z₀,Q,Λ,hq,fd,st,sm,adm,good,comm,ell,test,places⟩ :=
    hd p l n r F k ι S w u D h G L ρ V σ τ hpl hn eq gm lm reg op fx equiv pinL pinG
      coc cont coeff ss hv fin
  refine ⟨H,K,?_⟩
  intro A rat tr span rad
  refine ⟨hH,hK,?_⟩
  let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
  let ok := fun a : A => (∀ v∈U, a v∈K v) ∧ (∀ v ∉ U, a v=1)
  let _ : FiniteDimensional ℂ Q := fd
  obtain ⟨_,f,N,_,_,_,_,_,sub,ne,inv,left,right,smooth,ad,cusp,eigen,_⟩ :=
    hs A Λ B₁ rat ok (fun b => rad b.val) elliptic Z₀ Q
      (fun i => i.val.1) (fun i => i.val.2) hq st adm sm
      (fun f hf a ha => good f hf a ha.1 ha.2)
      (fun i f hf => ⟨(comm _ i.property f hf).1,fun j => (comm _ i.property f hf).2 _ j.property⟩)
      (fun he => ⟨fun f hf b => (ell he).2 f hf b.val b.property.1 b.property.2,(ell he).1⟩) test
  refine ⟨f,N,sub,ne,inv,left,fun a ha hb => right a ⟨ha,hb⟩,smooth,ad,?_,?_⟩
  · intro _ he
    have hf : f ∈ span f := Submodule.subset_span ⟨1, by simp [tr]⟩
    exact ⟨(cusp he).1,fun b hb hD => (cusp he).2 f hf ⟨b,hb,hD⟩⟩
  intro v h fr base unif
  obtain ⟨fr₀,t₀,pg⟩ := places v h
  refine ⟨fr₀,t₀,?_⟩
  intro g hg
  refine ⟨(pg g hg).1,?_⟩
  intro t ht upper
  obtain ⟨iwa,z,φ,cls,norm,reps⟩ := (pg g hg).2 t ht
  refine ⟨iwa,z,φ,cls,norm,?_⟩
  intro b rep
  refine ⟨(reps b).1,?_⟩
  intro R hr
  have inj := RestrictedProduct.mulSingle_injective K v
  have e : (∑ a ∈ R.image (RestrictedProduct.mulSingle K v), tr a f) = (∑ y∈R, φ y) • f :=
    eigen ⟨_,(reps b).2 R hr⟩
  rw [Finset.sum_image inj.injOn] at e
  exact e

theorem rootedFromDetection (hd : FiniteDetection) : DeskRootedTask :=
  rootFromComplete (completeByDetection hd)

theorem reciprocityFromDetection (hd : FiniteDetection) : SharpReciprocityV4 :=
  reciprocityFromPublished (rootedFromDetection hd)

theorem bothFromDetection (lev : DeskCurrent1) (tr : DeskCurrent3) (hd : FiniteDetection) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished lev tr (rootedFromDetection hd)

#print axioms completeByDetection
#print axioms rootedFromDetection
#print axioms reciprocityFromDetection
#print axioms bothFromDetection
end LiuGlobalTransfer
