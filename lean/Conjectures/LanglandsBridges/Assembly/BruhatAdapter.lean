import Conjectures.LanglandsBridges.BridgeV1BruhatDominantCocharacters
import Conjectures.LanglandsBridges.Assembly.StandardTransfer
namespace V1Assembly
open LiuJordan
variable {H Δ : Type} [Group H] [Group Δ] {α : Δ →* MulAut H}
    (Y : Realization (SemidirectProduct H Δ α))

def BruhatInput : Prop := by
  classical
  exact
    let n := Y.n
    let ρ : H →* (Matrix (Fin n) (Fin n) ℂ)ˣ := Y.ι.comp SemidirectProduct.inl
    ∃ (Λ W I R : Type) (_ : AddCommGroup Λ) (_ : Group W) (_ : Fintype W)
      (_ : Fintype R) (σ : W →* Equiv.Perm Λ) (T : Λ → ℂˣ →* H)
      (wt : Fin n → Λ →+ ℤ) (root : R → Λ →+ ℤ) (simple : I → R) (s : I → W),
      let alg := fun a : ℂˣ →* H =>
        ∃ (J : Type) (_ : Fintype J) (d : J → ℤ) (C : J → Matrix (Fin n) (Fin n) ℂ),
          Function.Injective d ∧ ∀ t, (ρ (a t)).val = ∑ j, ((t ^ d j : ℂˣ) : ℂ) • C j
      let dom := fun m => ∀ r, 0 ≤ root r m
      let upper := fun x : H => ∀ i j, j < i → (ρ x).val i j = 0
      (∀ a, alg a → ∃ g : H, ∃ m : Λ, ∀ t, T m t = g * a t * g⁻¹) ∧
      (∀ m t i j, (ρ (T m t)).val i j =
        if i = j then ((t ^ wt i m : ℂˣ) : ℂ) else 0) ∧
      (∀ x y, (∀ i, wt i x = wt i y) → x = y) ∧
      (∀ w, ∃ g : H, ∀ m t, T (σ w m) t = g * T m t * g⁻¹) ∧
      (∀ g : H, ∃ u p v : H, ∃ w : W,
        g = u * p * v ∧ upper u ∧ upper u⁻¹ ∧ upper v ∧ upper v⁻¹ ∧
        (∀ i, ∃ j, (ρ p).val i j ≠ 0) ∧
        ∀ i j, (ρ p).val i j ≠ 0 → ∀ m, wt i (σ w m) = wt j m) ∧
      (∀ m, (∀ i, 0 ≤ root (simple i) m) → dom m) ∧
      (∀ r, ∃ m, 0 < root r m) ∧
      (∀ i, (∀ m, root (simple i) (σ (s i) m) = -root (simple i) m) ∧
        (∀ m, root (simple i) m = 0 → σ (s i) m = m) ∧
        ∃ e : Equiv.Perm R, e (simple i) = simple i ∧
          ∀ r, r ≠ simple i → ∀ m, root r (σ (s i) m) = root (e r) m) ∧
      (∀ w, (∀ m, σ w m = m) ∨ ∃ i r, ∀ m, root (simple i) (σ w m) = -root r m) ∧
      (∀ δ m, ∃ l, T l = (α δ).toMonoidHom.comp (T m) ∧
        ∃ e : Equiv.Perm R, ∀ r, root r l = root (e r) m)
#print axioms Conjectures.LanglandsBridges.BridgeV1BruhatDominantCocharacters
theorem chamberFromBruhat
    (h : BruhatInput Y) : Nonempty (DominantChamber Y) := by
  classical
  obtain ⟨Λ,W,I,R,_,_,_,_,σ,T,wt,root,simple,s,ht,hd,hw,hl,hb,hs,hp,hr,hdec,ha⟩ := h
  obtain ⟨_,_,rep,stable,uniq⟩ :=
    Conjectures.LanglandsBridges.BridgeV1BruhatDominantCocharacters H Δ Λ W I R α σ T Y.n (Y.ι.comp SemidirectProduct.inl)
      wt root simple s ht hd hw hl hb hs hp hr hdec ha
  exact ⟨⟨{a | ∃ m, (∀ r, 0 ≤ root r m) ∧ a = T m},rep,stable,uniq⟩⟩
#print axioms chamberFromBruhat
end V1Assembly
