import Conjectures.LanglandsBridges.Assembly.SpectralInput
import Conjectures.LanglandsBridges.BridgeV2SphericalPeterssonSemisimplicity
namespace V1Assembly
open ExcLabel Conjectures.LanglandsBridges
def PeterssonModel {k W J : Type} [Field k] [AddCommGroup W] [Module k W]
    (B : J → Module.End k W) : Prop :=
    ∃ (G V I : Type) (_ : Group G) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : k ≃+* ℂ) (e : W → V) (ρ : Representation ℂ G V)
      (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V) (b : G →* ℂˣ)
      (K : Subgroup G) (g : I → G) (d : I → I) (n : I → ℕ)
      (r : ∀ i, Fin (n i) → G) (A : I → Module.End k W),
      Function.Injective e ∧ (∀ x y, e (x+y) = e x + e y) ∧
      (∀ a : k, ∀ x, e (a • x) = σ a • e x) ∧
      (∀ x, x ≠ 0 → 0 < (P x x).re) ∧
      (∀ x y, P x y = star (P y x)) ∧
      (∀ h x y, P (ρ h x) (ρ h y) = ((‖(b h : ℂ)‖ ^ 2 : ℝ) : ℂ) * P x y) ∧
      (∀ h ∈ K, ‖(b h : ℂ)‖ = 1) ∧
      (∀ h ∈ K, ∀ x, ρ h (e x) = e x) ∧
      (∀ i, g (d i) = (g i)⁻¹) ∧
      (∀ i, 0 < n i) ∧
      (∀ i j, ∃ u ∈ K, ∃ v ∈ K, r i j = u * g i * v) ∧
      (∀ i x, e (A i x) = ∑ j, ρ (r i j) (e x)) ∧
      (∀ i j, Commute (A i) (A j)) ∧
      ∀ j, ∃ (s : Finset I) (a : I → k), B j = ∑ i ∈ s, a i • A i

theorem PeterssonModel.semi {k W J : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {B : J → Module.End k W}
    (h : PeterssonModel B) (j : J) : (B j).IsSemisimple := by
  obtain ⟨G,V,I,_,_,_,σ,e,ρ,P,b,K,g,d,n,r,A,inj,add,sm,pos,sym,scale,unit,fix,
    inv,hn,coset,act,comm,span⟩ := h
  obtain ⟨s,a,eq⟩ := span j
  rw [eq]
  exact (BridgeV2SphericalPeterssonSemisimplicity G V W k I σ e ρ P b K g d n r A
    inj add sm pos sym scale unit fix inv hn coset act comm).2.2 s a
variable {Γ B k P I V : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group B] [TopologicalSpace B] [Field k] [IsAlgClosed k] [TopologicalSpace k]
    [T2Space k] [IsTopologicalRing k] [AddCommGroup V] [Module k V]

def PeterssonSpectrum (fr : P → Γ) (v : P) (Iv : Subgroup Γ) (s : Γ →* B)
    (reg : I → B → k) (T : P → I → Module.End k V) (f : V) (S : Finset P) : Prop :=
  ∃ (Δ : Type) (_ : Group Δ) (p : B →* Δ)
    (n : ℕ) (r : B →* Matrix (Fin n) (Fin n) k)
    (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (D : ExcursionSystem r p (p.comp s) R)
    (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
    (e : W →ₗ[k] V) (L : R →ₐ[k] Module.End k W),
    let U := {w : P // w = v ∨ w ∉ S}
    let A := fun j : U × I =>
      L (D.ev 1 (fun _ => fr j.1.val) (fun y => reg j.2 (y 0)))
    Topology.IsEmbedding r ∧ Continuous s ∧ red n (alg B n r (Set.range s)) ∧
    Dense {x : Γ | ∃ w, w ∉ S ∧ ∃ g : Γ, x = g * fr w * g⁻¹} ∧
    (∀ i, Continuous (reg i)) ∧
    (∀ a b, p a = p b → (∀ i, reg i a = reg i b) →
      (r a).trace = (r b).trace ∧ ∀ g h, p g = p h → ∀ i,
        reg i (g*a*g⁻¹) = reg i (h*b*h⁻¹)) ∧
    (∀ (x : W) (l : Module.Dual k W), Continuous (fun g => l (L (D.τ g) x))) ∧
    (∀ g ∈ Iv, ∀ h, L (D.τ (g*h)) = L (D.τ h)) ∧
    (∀ i, (fun y : Fin 1 → B => reg i (y 0)) ∈ D.inv 1) ∧
    Function.Injective e ∧ f ∈ LinearMap.range e ∧
    (∀ j : U × I, ∀ x, T j.1.val j.2 (e x) = e (A j x)) ∧
    PeterssonModel A

theorem PeterssonSpectrum.spectral {fr : P → Γ} {v : P} {Iv : Subgroup Γ} {s : Γ →* B}
    {reg : I → B → k} {T : P → I → Module.End k V} {f : V} {S : Finset P}
    (h : PeterssonSpectrum fr v Iv s reg T f S) : SpectralInput fr v Iv s reg T f S := by
  obtain ⟨Δ,_,p,n,r,R,_,_,D,W,_,_,_,e,L,h⟩ := h
  refine ⟨Δ,‹_›,p,n,r,R,‹_›,‹_›,D,W,‹_›,‹_›,‹_›,e,L,?_⟩
  dsimp only at h ⊢
  obtain ⟨a,b,c,d,i,j,l,m,u,w,y,z,q⟩ := h
  exact ⟨a,b,c,d,i,j,l,m,u,w,y,z,q.semi⟩
#print axioms PeterssonSpectrum.spectral
end V1Assembly
