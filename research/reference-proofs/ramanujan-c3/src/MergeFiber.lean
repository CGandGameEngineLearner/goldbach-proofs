import GlueFiber
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ K : Subgroup A)

variable (L : Subgroup A) {d : ℕ} (t : Fin d → A)
  (hl : L ≤ K) (ht : ∀ i, t i ∈ K)
  (hi : ∀ i j, (t i)⁻¹*t j ∈ L → i = j)
  (he : ∀ u ∈ K, ∃ i, (t i)⁻¹*u ∈ L)

def mergeFiber (hl : L ≤ K) (ht : ∀ i, t i ∈ K) (x g : A)
    (p : Σ i, glueFiber Γ Ξ L (x*t i) g) : glueFiber Γ Ξ K x g := by
  obtain ⟨i,a,h⟩ := p
  refine ⟨a,?_⟩
  rw [mul_inv_rev,mul_assoc] at h
  simpa using K.mul_mem (ht i) (hl h)

include hl ht hi he in
theorem merge_bijective (x g : A) : Function.Bijective (mergeFiber Γ Ξ K L t hl ht x g) := by
  constructor
  · rintro ⟨i,⟨a,ha⟩⟩ ⟨j,⟨b,hb⟩⟩ e
    have eq : a = b := congrArg Subtype.val e
    subst b
    rw [mul_inv_rev,mul_assoc] at ha hb
    have h : i = j := (rep_relation L t hi _ _ _ _ ha hb).mpr (by simp)
    subst j
    rfl
  · rintro ⟨a,ha⟩
    obtain ⟨i,h⟩ := he _ ha
    exact ⟨⟨i,a,by rw [mul_inv_rev,mul_assoc];exact h⟩,rfl⟩
