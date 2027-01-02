import Conjectures.LanglandsBridges.Assembly.LiuV4.DualBased
namespace LiuGlobalTransfer.Dual
open PinnedJet PinBundle PinHeight PinEquivariant
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  {F k : Type} [Field F] [Algebra (RatFunc (ZMod p)) F]
  [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
  {n m r : ℕ} {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {w : Fin n → Xr r} {u : Fin m → Xr r}
  {D : Finset (Xr r × Xr r)} {h : Xr r}
  {α β : TMA.G F →* LAut r}
  {σ : TMA.G F →* Equiv.Perm (Fin n)} {τ : TMA.G F →* Equiv.Perm (Fin m)}

theorem weilTransport (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    [Algebra (RatFunc (ZMod p)) F] [NormedAlgebra (Padic l) k]
    [Algebra.IsAlgebraic (Padic l) k] (ι : k ≃+* ℂ)
    (reg : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0)
    (pair : ∀ g x y, PinCheck.dot (α g x) (β g y) = PinCheck.dot x y)
    (fixed : ∀ g, β g h = h)
    (st : ∀ g, ∀ d ∈ D, (α g d.1,β g d.2) ∈ D)
    (hn : 0 < n) (hm : 0 < m) (a : Based D h β G w σ) (b : Based D h β H u τ)
    (hs : ∀ g, α g = 1 ↔ σ g = 1) (ht : ∀ g, α g = 1 ↔ τ g = 1) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    ∃ e : G ≃* H, Poly e ∧ Poly e.symm ∧ Equivariance σ τ e ∧
      (∀ z, ∀ x : G, x.val.val = tor w z → (e x).val.val = tor u z) ∧
      (∀ g x y z, Jord σ g x y z ↔ Jord τ g (e x) (e y) (e z)) ∧
      ∀ ρ : Γ → G,
      (Param (Padic l) W geom σ ρ ↔ Param (Padic l) W geom τ (e ∘ ρ)) ∧
      (Ell W σ ρ ↔ Ell W τ (e ∘ ρ)) ∧
      (∀ g z, Sat σ g (ρ g) (tor w z) ↔ Sat τ g (e (ρ g)) (tor u z)) ∧
      ∀ V : P → ValuationSubring B,
        {v : P | ∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1 ∧ ρ g.val = 1} =
        {v : P | ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1 ∧ e (ρ g.val) = 1} := by
  classical
  intro B Γ c geom W P
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  have hk (g) := (hs g).symm.trans (ht g)
  obtain ⟨e,fw,bw,eq,t,j,pr⟩ := basedTransport reg pair fixed st hn hm a b hk
  refine ⟨e,fw,bw,eq,t,j,?_⟩
  intro ρ
  obtain ⟨_,el,sat,param⟩ := pr ρ W
  refine ⟨param (Padic l) ι geom (AC.weilGroup p F),el,sat,?_⟩
  intro V
  ext v
  change (∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1 ∧ ρ g.val = 1) ↔ _
  simp only [Set.mem_setOf_eq,hk,map_eq_one_iff e e.injective]
#print axioms weilTransport
end LiuGlobalTransfer.Dual
