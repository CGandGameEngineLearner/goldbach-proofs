import Conjectures.LanglandsBridges.Assembly.SpectralTransfer
namespace LiuGlobalTransfer

theorem restrictRadicals {A I B B' : Type} [Group A] [TopologicalSpace A]
    {rat good : A → Prop} {rad : B → A → Prop} {rad' : B' → A → Prop}
    {elliptic : Prop} {R : I → Finset A} {eigen : I → ℂ}
    (ι : B → B') (hi : ∀ b, rad' (ι b) = rad b)
    (input : PointwiseData rat good rad' elliptic R eigen) :
    PointwiseData rat good rad elliptic R eigen := by
  classical
  obtain ⟨Ω,hΩ,D,J,lab,x₀,pt,C,c,d,reps,S,m,b,hc,hD,hg,hl,hJ,hL,hp,hr,hS,hs⟩ := input
  refine ⟨Ω,hΩ,D,J,lab,x₀,pt,C,c,d,reps,(fun p => S (ι p)),m,b,hc,hD,hg,hl,hJ,hL,hp,hr,?_,?_⟩
  · intro he p W
    rw [← hi p]
    exact hS he (ι p) W
  intro D₀ L T N P Y
  obtain ⟨k,hk,σ,f,z,hσ,hf,h₁,h₂,h₃,h₄⟩ := hs D₀ L T N (P.image ι) Y
  refine ⟨k,hk,σ,f,z,hσ,hf,h₁,h₂,h₃,fun he => ⟨?_,(h₄ he).2⟩⟩
  intro p hp'
  rw [← hi p]
  exact (h₄ he).1 (ι p) (Finset.mem_image_of_mem ι hp')

theorem cuspByConjugates {A I B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (rat good : A → Prop) (rad : B → A → Prop) (R : I → Finset A) (eigen : I → ℂ)
    (Γ : Subgroup A)
    (input : CuspData rat good (fun p : B × Γ => fun u => rad p.1 (p.2.val*u*p.2.val⁻¹)) R eigen) :
    PointwiseData rat good rad True R eigen := by
  apply restrictRadicals (fun b => (b,(1 : Γ))) _ (cuspToData cuspRecovery _ _ _ _ _ input)
  intro b
  funext u
  simp

#print axioms cuspByConjugates
end LiuGlobalTransfer
