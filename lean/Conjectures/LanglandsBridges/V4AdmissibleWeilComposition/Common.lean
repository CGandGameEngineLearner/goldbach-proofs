import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Normal

namespace AC
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

def onSub (r : Γ → (Matrix (Fin n) (Fin n) k)ˣ) (S : Subgroup Γ) : Prop :=
  let stable := fun Y : Submodule k (Fin n → k) =>
    ∀ g ∈ S, ∀ x ∈ Y, (r g).val.mulVec x ∈ Y
  ∀ Y, stable Y → ∃ Z, stable Z ∧ IsCompl Y Z

theorem via {Ω : Type} [Group Ω] (r : Γ → (Matrix (Fin n) (Fin n) k)ˣ)
    (S : Subgroup Γ) (b : Ω → Γ) (hb : ∀ g, b g ∈ S) (he : ∀ g ∈ S, ∃ h, b h = g)
    (R : Ω →* (Matrix (Fin n) (Fin n) k)ˣ) (hr : ∀ t, R t = r (b t)) :
    onSub r S ↔ cr R := by
  have eq (Y : Submodule k (Fin n → k)) :
      (∀ g ∈ S, ∀ x ∈ Y, (r g).val.mulVec x ∈ Y) ↔
      (∀ t, ∀ x ∈ Y, (R t).val.mulVec x ∈ Y) := by
    constructor
    · intro h t; rw [hr]; exact h _ (hb t)
    · intro h g hg
      obtain ⟨t,rfl⟩ := he g hg
      rw [← hr]; exact h t
  constructor
  · intro h Y hy
    obtain ⟨Z,hz,hc⟩ := h Y ((eq Y).mpr hy)
    exact ⟨Z,(eq Z).mp hz,hc⟩
  · intro h Y hy
    obtain ⟨Z,hz,hc⟩ := h Y ((eq Y).mp hy)
    exact ⟨Z,(eq Z).mpr hz,hc⟩

theorem subCr (r : Γ → (Matrix (Fin n) (Fin n) k)ˣ) (S : Subgroup Γ)
    (R : S →* (Matrix (Fin n) (Fin n) k)ˣ) (hr : ∀ g : S, R g = r g.val) :
    onSub r S ↔ cr R := via r S Subtype.val (fun t => t.property)
      (fun g hg => ⟨⟨g,hg⟩,rfl⟩) R hr

theorem common [CharZero k] (r : Γ → (Matrix (Fin n) (Fin n) k)ˣ)
    (S : Subgroup Γ) (d : Γ →* Equiv.Perm (Fin n))
    (hm : ∀ g ∈ S, ∀ h ∈ S, r (g*h) = r g * r h) :
    onSub r S ↔ onSub r (S ⊓ d.ker) := by
  let R := MonoidHom.mk' (fun g : S => r g.val) (fun g h => hm g g.property h h.property)
  let N := (d.comp S.subtype).ker
  rw [subCr r S R (fun _ => rfl),restrictExtend R N]
  exact (via r (S ⊓ d.ker) (fun t : N => t.val.val)
    (fun t => ⟨t.val.property,t.property⟩)
    (fun g hg => ⟨⟨⟨g,hg.1⟩,hg.2⟩,rfl⟩) (R.comp N.subtype) (fun _ => rfl)).symm

end AC
