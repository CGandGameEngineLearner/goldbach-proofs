import Conjectures.LanglandsBridges.Assembly.LiuV4.DualChamber
namespace LiuGlobalTransfer.Dual
open Orbit4 PinnedJet PinBundle PinHeight PinEquivariant
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
variable {k Γ : Type} [Field k] [Group Γ] {n m r : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {w : Fin n → Xr r} {u : Fin m → Xr r}
  {D : Finset (Xr r × Xr r)} {h : Xr r} {α β : Γ →* LAut r}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}

def Based (D : Finset (Xr r × Xr r)) (h : Xr r) (β : Γ →* LAut r)
    (G : Subgroup (M k n)ˣ) (w : Fin n → Xr r) (σ : Γ →* Equiv.Perm (Fin n)) :=
  Model G w (D.image Prod.swap) ∧ (∀ g i, w (σ g i) = β g (w i)) ∧ Stable G σ ∧
    (∀ d ∈ chosen D h, ∀ t, pinning G w d.2 t → ∀ g, β g d.2 = d.2 → act (σ g) t = t)

theorem basedOfPair {n₀ : ℕ} (a : Fin n₀ → Xr r) (s : Γ →* Equiv.Perm (Fin n₀))
    (p : ∀ g x y, PinCheck.dot (α g x) (β g y) = PinCheck.dot x y)
    (wa : ∀ g i, a (s g i) = α g (a i))
    (mg : Model G w (D.image Prod.swap)) (wt : ∀ g i, w (σ g i) = β g (w i)) (st : Stable G σ)
    (pin : ∀ d ∈ chosen D h, ∀ t, pinning G w d.2 t → ∀ g,
      (∀ i, PinCheck.dot (a (s g i)) d.2 = PinCheck.dot (a i) d.2) → act (σ g) t = t) :
    Based D h β G w σ := by
  refine ⟨mg,wt,st,?_⟩
  intro d hd t ht g hg
  apply pin d hd t ht g
  intro i
  rw [wa]
  simpa only [hg] using p g (a i) d.2

variable [IsAlgClosed k] [CharZero k] [TopologicalSpace Γ] [TopologicalSpace k]
  [IsTopologicalDivisionRing k]
theorem basedTransport
    (reg : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0)
    (pair : ∀ g x y, PinCheck.dot (α g x) (β g y) = PinCheck.dot x y)
    (fixed : ∀ g, β g h = h)
    (st : ∀ g, ∀ d ∈ D, (α g d.1,β g d.2) ∈ D)
    (hn : 0 < n) (hm : 0 < m) (a : Based D h β G w σ) (b : Based D h β H u τ)
    (hk : ∀ g, σ g = 1 ↔ τ g = 1) :
    ∃ e : G ≃* H, Poly e ∧ Poly e.symm ∧ Equivariance σ τ e ∧
      (∀ z, ∀ x : G, x.val.val = tor w z → (e x).val.val = tor u z) ∧
      (∀ g x y z, Jord σ g x y z ↔ Jord τ g (e x) (e y) (e z)) ∧
      ∀ (ρ : Γ → G) (W : Set Γ),
      (Cocy W σ ρ ↔ Cocy W τ (e ∘ ρ)) ∧
      (Ell W σ ρ ↔ Ell W τ (e ∘ ρ)) ∧
      (∀ g z, Sat σ g (ρ g) (tor w z) ↔ Sat τ g (e (ρ g)) (tor u z)) ∧
      (∀ (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
        (_ι : k ≃+* ℂ) (geom : Set Γ), (∃ A : Subgroup Γ, (A : Set Γ) = W) →
        (Param K W geom σ ρ ↔ Param K W geom τ (e ∘ ρ))) := by
  classical
  obtain ⟨hr,eq⟩ := dualChamber a.1 reg
  have hi := dualInvariant α β pair fixed st
  have pin {l : ℕ} {L : Subgroup (M k l)ˣ} {v : Fin l → Xr r} {δ : Γ →* Equiv.Perm (Fin l)}
      (hl : Based D h β L v δ) (d : Xr r × Xr r)
      (hd : d ∈ chosen (D.image Prod.swap) (dualHeight D h)) :
      ∀ t, pinning L v d.1 t → ∀ g, β g d.1 = d.1 → act (δ g) t = t := by
    have mem : d.1 ∈ (chosen D h).image Prod.snd := eq ▸ Finset.mem_image.mpr ⟨d,hd,rfl⟩
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp mem
    rw [←he]
    exact hl.2.2.2 z hz
  have data := dualModels r k Γ (D.image Prod.swap) (dualHeight D h) β hr n m G H w u σ τ hn hm

  have pa := pin a
  have pb := pin b
  obtain ⟨⟨ir,cl,ng,gw,gt,gc,gd⟩,aw,ag,_⟩ := a
  obtain ⟨⟨ih,ch,nh,hu,ht,hc,hd⟩,bu,bg,_⟩ := b
  obtain ⟨e,te,he,fw,bw,pr⟩ := data
    ⟨cl,ir,ng,gw,gt,gc,gd,aw,fun g i => by rw [aw];exact hi g _,ag,
      fun d h => pa d (Finset.mem_filter.mpr h)⟩
    ⟨ch,ih,nh,hu,ht,hc,hd,bu,fun g i => by rw [bu];exact hi g _,bg,
      fun d h => pb d (Finset.mem_filter.mpr h)⟩
  refine ⟨e,fw,bw,he,te,((pr (fun _ => 1) ∅).2.2.2.2 hk).1,?_⟩
  intro ρ W
  obtain ⟨hc',he',hs',_,hl⟩ := pr ρ W
  exact ⟨hc',he',hs',(hl hk).2⟩
#print axioms basedTransport
end LiuGlobalTransfer.Dual
