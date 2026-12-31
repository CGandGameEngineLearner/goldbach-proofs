import Conjectures.LanglandsBridges.Assembly.Core.ExcursionCopy
noncomputable section
namespace ExcLabel
variable {Γ J P : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group J] [Group P]

structure Spectrum (p : J →* P) (δ : Γ →* P) where
  k : Type
  [field : Field k]
  [closed : IsAlgClosed k]
  [top : TopologicalSpace k]
  [haus : T2Space k]
  [ring : IsTopologicalRing k]
  ι : k ≃+* ℂ
  n : ℕ
  r : J →* Matrix (Fin n) (Fin n) k
  faithful : Function.Injective r
  R : Type
  [ringR : CommRing R]
  [algR : Algebra k R]
  V : Type
  Z : Type
  [addV : AddCommGroup V]
  [modV : Module k V]
  [fdV : FiniteDimensional k V]
  [addZ : AddCommGroup Z]
  [modZ : Module k Z]
  [fdZ : FiniteDimensional k Z]
  I : Type
  A : I → Module.End k Z
  T : I → Module.End k V
  S : R →ₐ[k] Module.End k V
  block : IsoBlock A T S
  D : ExcursionSystem r p δ R
  fields : Set (Subfield k)
  cover : ∀ x : k, ∃ L ∈ fields, x ∈ L
  directed : ∀ L ∈ fields, ∀ M ∈ fields, ∃ N ∈ fields, L ≤ N ∧ M ≤ N
  regular : ∀ (v : V) (f : Module.Dual k V),
    Continuous (fun g => f (S (D.τ g) v)) ∧ ∃ L ∈ fields, ∀ g, f (S (D.τ g) v) ∈ L

attribute [instance] Spectrum.field Spectrum.closed Spectrum.top Spectrum.haus Spectrum.ring
  Spectrum.ringR Spectrum.algR Spectrum.addV Spectrum.modV Spectrum.fdV
  Spectrum.addZ Spectrum.modZ Spectrum.fdZ
namespace Spectrum
variable {p : J →* P} {δ : Γ →* P} (B : Spectrum p δ)

def Realizes (χ : B.R →ₐ[B.k] B.k) (σ : Γ →* J) : Prop :=
  (∀ γ, p (σ γ) = δ γ) ∧ red B.n (alg J B.n B.r (Set.range σ)) ∧
  Continuous (fun g => B.r (σ g)) ∧ (∃ L ∈ B.fields, ∀ γ, coeff B.n L (B.r (σ γ))) ∧
  (∀ l (y : Fin l → Γ), ∀ u ∈ B.D.inv l, u (fun j => σ (y j)) = χ (B.D.ev l y u)) ∧
  (∃ f : B.Z →ₗ[B.k] B.V, f ≠ 0 ∧ Function.Injective f ∧
    (∀ i z, f (B.A i z) = B.T i (f z)) ∧ ∀ a z, B.S a (f z) = χ a • f z) ∧
  ∀ i a, B.T i = B.S a → ∀ z, B.A i z = χ a • z

theorem exists_parameter : ∃ χ σ, B.Realizes χ σ := by
  obtain ⟨χ,f,hf,hi,inter,eig⟩ := B.block.eigenCopy
  obtain ⟨σ,proj,rd,trace,ev⟩ := B.D.parameter B.faithful χ
  obtain ⟨z,hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one B.k hz
  have reg := B.regular (f z) l
  simp only [eig,map_smul,hl,smul_eq_mul,mul_one] at reg
  obtain ⟨ht,E,hE,hmem⟩ := reg
  let : TopologicalSpace J := TopologicalSpace.induced B.r inferInstance
  have emb : Topology.IsEmbedding B.r := B.faithful.isEmbedding_induced
  obtain ⟨cont,L,hL,_,co⟩ := realize B.n B.r B.fields E (fun g => χ (B.D.τ g)) σ
    emb ht hmem hE B.cover B.directed rd trace
  refine ⟨χ,σ,proj,rd,emb.continuous.comp cont,⟨L,hL,co⟩,ev,⟨f,hf,hi,inter,eig⟩,?_⟩
  intro i a ha u
  apply hi
  rw [inter,ha,eig,map_smul]
end Spectrum
end ExcLabel
#print axioms ExcLabel.Spectrum.exists_parameter
