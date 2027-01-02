import Conjectures.LanglandsBridges.Assembly.LiuV4.AnyDual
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


theorem pairedIO (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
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
    let rot := fun g : Γ => fun x : M k m => Matrix.of fun i j => x (τ g⁻¹ i) (τ g⁻¹ j)
    ∃ e : G ≃* H, Poly e ∧ Poly e.symm ∧ Equivariance σ τ e ∧
      (∀ ψ : Γ → H,
        (∀ g ∈ W, ∀ z ∈ W, (ψ (g*z)).val.val = (ψ g).val.val * rot g (ψ z).val.val) →
        Geom geom ψ → Defined (Padic l) W ψ → Complete W τ ψ →
        Param (Padic l) W geom σ (e.symm ∘ ψ) ∧
        (∀ g, (e.symm ∘ ψ) g = 1 ↔ ψ g = 1) ∧
        ∀ g z, Sat σ g ((e.symm ∘ ψ) g) (tor w z) ↔
          ∃ a b : H, let s := a.val.val * tor u z * rot g a.val.inv
                     (b.val.val-1)^m = 0 ∧ b.val.val*s=s*rot g b.val.val ∧ (ψ g).val.val=b.val.val*s) ∧
      (∀ ρ : Γ → G, Cocy W σ ρ → Geom geom ρ → Defined (Padic l) W ρ →
      (Complete W σ ρ ∨ ReductiveClosure (fun g => g ∈ W) (fun g => (ρ g).val * TJ.perm k σ g)) →
      let ψ := e ∘ ρ
      (∀ g ∈ W, ∀ z ∈ W, (ψ (g*z)).val.val = (ψ g).val.val * rot g (ψ z).val.val) ∧
      Geom geom ψ ∧ Defined (Padic l) W ψ ∧ Complete W τ ψ ∧
      (∀ g, ψ g = 1 ↔ ρ g = 1) ∧
      (Ell W σ ρ ↔ ∃ R : Finset H, ∀ b : H,
        (∀ g ∈ W, b.val.val * (ψ g).val.val = (ψ g).val.val * rot g b.val.val) →
        ∃ a ∈ R, b*a⁻¹ ∈ Subgroup.center H ∧ ∀ g, rot g (b*a⁻¹).val.val = (b*a⁻¹).val.val) ∧
      ∀ g z, Sat σ g (ρ g) (tor w z) ↔
        ∃ a b : H, let s := a.val.val * tor u z * rot g a.val.inv
                   (b.val.val-1)^m = 0 ∧ b.val.val*s=s*rot g b.val.val ∧ (ψ g).val.val=b.val.val*s) := by
  classical
  intro B Γ c geom W rot
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  obtain ⟨e,ef,ei,eq,torEq,_,tr⟩ := weilTransport p l ι reg pair fixed st hn hm a b hs ht
  have actEq : rot = fun g => act (τ g) := by
    funext g x
    unfold rot
    rw [map_inv]
    rfl
  refine ⟨e,ef,ei,eq,?_,?_⟩
  · rw [actEq]
    intro ψ coc cont field complete
    obtain ⟨pr,_,sat,_⟩ := tr (e.symm ∘ ψ)
    have he : e ∘ (e.symm ∘ ψ) = ψ := funext fun _ => e.apply_symm_apply _
    rw [he] at pr
    refine ⟨pr.mpr ⟨coc,cont,field,complete⟩,fun g => map_eq_one_iff e.symm e.symm.injective,?_⟩
    intro g z
    have t := sat g z
    rw [Function.comp_apply,e.apply_symm_apply] at t
    exact t
  intro ρ coc cont field red
  have complete := red.elim id (completeOfClosure (AC.weilGroup p F) ρ coc)
  obtain ⟨pr,el,sat,_⟩ := tr ρ
  obtain ⟨mul,geo,coeff,cr⟩ := pr.mp ⟨coc,cont,field,complete⟩
  rw [actEq]
  exact ⟨mul,geo,coeff,cr,fun g => map_eq_one_iff e e.injective,el,sat⟩
#print axioms pairedIO
end LiuGlobalTransfer.Dual
