import Conjectures.LanglandsBridges.Assembly.LiuV4.DualAction
namespace LiuGlobalTransfer.Dual
open AC AC.Poly
set_option maxHeartbeats 3000000
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}
theorem crMap {Ω : Type} [Group Ω] (ι : k ≃+* ℂ) (r : Ω →* G) (e : G ≃* H) (he : Poly e)
    (hr : cr (G.subtype.comp r)) : cr (H.subtype.comp (e.toMonoidHom.comp r)) := by
  let a := G.subtype.comp r
  let b := H.subtype.comp (e.toMonoidHom.comp r)
  apply cr_push ι.symm (liftR ι b) b (fun _ _ _ => (ι.symm_apply_apply _).symm)
  have ha := cr_push ι a (liftR ι a) (fun _ _ _ => rfl) hr
  have one : cr (1 : Ω →* (M ℂ 1)ˣ) := by
    intro Y _
    obtain ⟨Z,hz⟩ := Submodule.exists_isCompl Y
    exact ⟨Z,fun _ x hx => by simpa using hx,hz⟩
  have ho : Realized (fun _ : Ω => (1 : ℂ)) := by
    have hh := realized_val _ one 0 0
    simpa using hh
  let z := fun g : Ω => ICv.coord (liftR ι a g)
  have hz : ∀ i, Realized (fun g => z g i) := by
    rintro ⟨(_|_),i,j⟩
    · exact realized_inv _ ha i j
    · exact realized_val _ ha i j
  apply cr_of_nice
  intro i j
  obtain ⟨P,hP⟩ := he (true,i,j)
  have eq : (fun g => (liftR ι b g).val i j) =
      fun g => MvPolynomial.eval (z g) (MvPolynomial.map ι.toRingHom P) * (1 : ℂ) := by
    funext g
    change ι.toRingHom (ICv.coord (e (r g)).val (true,i,j)) = _
    have h : ι.toRingHom ∘ ICv.coord (r g).val = z g := by
      funext ⟨s,u,v⟩
      cases s <;> rfl
    rw [hP,MvPolynomial.map_eval,h,mul_one]
  rw [eq]
  exact poly_nice z hz _ _ ho

def Complete (W : Set Γ) (σ : Γ →* Equiv.Perm (Fin n)) (ρ : Γ → G) :=
  let stable := fun Y : Submodule k (Fin n → k) =>
    ∀ g ∈ W, σ g = 1 → ∀ x∈Y, (ρ g).val.val.mulVec x ∈ Y
  ∀ Y, stable Y → ∃ Z, stable Z ∧ IsCompl Y Z

theorem completeMap (ι : k ≃+* ℂ) (W : Subgroup Γ) (e : G ≃* H) (he : Poly e)
    (hk : ∀ g, σ g = 1 ↔ τ g = 1) (ρ : Γ → G) (hc : Cocy W σ ρ)
    (h : Complete W σ ρ) : Complete W τ (e ∘ ρ) := by
  let N := W ⊓ σ.ker
  let r : N →* G := MonoidHom.mk' (fun g => ρ g.val) (by
    intro g a
    apply ext
    have hs : σ g.val = 1 := g.property.2
    have heq := hc g.val g.property.1 a.val a.property.1
    rw [hs] at heq
    exact heq)
  have hr : cr (G.subtype.comp r) := by
    intro Y hy
    obtain ⟨Z,hz,hd⟩ := h Y (fun g hg hσ => hy ⟨g,hg,hσ⟩)
    exact ⟨Z,fun g => hz g.val g.property.1 g.property.2,hd⟩
  intro Y hy
  obtain ⟨Z,hz,hd⟩ := crMap ι r e he hr Y (fun g => hy g.val g.property.1 ((hk _).mp g.property.2))
  exact ⟨Z,fun g hg hτ => hz ⟨g,hg,(hk _).mpr hτ⟩,hd⟩
#print axioms completeMap
end LiuGlobalTransfer.Dual
