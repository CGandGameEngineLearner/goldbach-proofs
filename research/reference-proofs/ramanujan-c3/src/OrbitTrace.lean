import StabilizerCard
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ : Subgroup A)

variable [TopologicalSpace A]

theorem orbit_trace (hz : Ξ ≤ Subgroup.center A) (K L : BundleLevel A) (hl : L.group ≤ K.group)
    {d : ℕ} (t : Fin d → A) (ht : ∀ i, t i ∈ K.group)
    (hi : ∀ i j, (t i)⁻¹*t j ∈ L.group → i = j)
    (he : ∀ u ∈ K.group, ∃ i, (t i)⁻¹*u ∈ L.group)
    (hp : ∀ u ∈ K.group, ∃ p : Equiv.Perm (Fin d), ∀ i, (t (p i))⁻¹*(u*t i) ∈ L.group) (g : A) :
    (∑ i, (Nat.card (orbitFiber Γ Ξ L.group (g*t i)) : ℂ)) =
      (Nat.card (orbitFiber Γ Ξ K.group g) : ℂ) := by
  simp_rw [fiber_formula Γ Ξ _ hz]
  rw [← Finset.mul_sum,trace_cell Γ Ξ K.group L.group t hz hl ht hp,
    fiber_index Γ Ξ K.group L.group t hz hl ht hi he,← mul_assoc,← Nat.cast_mul,
    stabilizer_card Γ Ξ K.group L.group hl]

theorem orbit_deep (hz : Ξ ≤ Subgroup.center A) (L : BundleLevel A)
    (h : ∀ g ∈ Γ, ∀ b ∈ Ξ, g*b ∈ L.group → g = 1 ∧ b = 1) (x : A) :
    (Nat.card (orbitFiber Γ Ξ L.group x) : ℂ) = deltaCell Γ Ξ L.group 1 x := by
  let : Ξ.Normal := Subgroup.normal_of_le_center hz
  have e : cellStab Γ Ξ L.group = ⊥ := by
    apply bot_unique
    intro a ha
    obtain ⟨g,hg,b,hb,eq⟩ := Subgroup.mem_sup_of_normal_right.mp ha.1
    obtain ⟨eg,eb⟩ := h g hg b hb (eq.symm ▸ ha.2)
    exact show a = 1 by rw [← eq,eg,eb,mul_one]
  rw [fiber_formula Γ Ξ _ hz,e,Nat.card_unique,Nat.cast_one,one_mul]
