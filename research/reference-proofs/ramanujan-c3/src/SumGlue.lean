import MergeFiber
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ : Subgroup A)

variable [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

theorem glue_finite (hd : DiscreteTopology ↥(Γ ⊔ Ξ)) (U : BundleLevel A) (x g : A) :
    Finite (glueFiber Γ Ξ U.group x g) := by
  have e (a : ↥(Γ ⊔ Ξ)) : x⁻¹ * (a.val*g) ∈ U.group ↔
      a.val * (g*x⁻¹) ∈ (moveLevel U x).group := by
    change _ ↔ x⁻¹*(a.val*(g*x⁻¹))*(x⁻¹)⁻¹ ∈ U.group
    simp [mul_assoc]
  let := orbit_finite Γ Ξ hd (moveLevel U x) (g*x⁻¹)
  exact Finite.of_equiv (orbitFiber Γ Ξ (moveLevel U x).group (g*x⁻¹))
    (Equiv.subtypeEquivRight e).symm

theorem sum_glue (hd : DiscreteTopology ↥(Γ ⊔ Ξ)) (K L : BundleLevel A)
    (hl : L.group ≤ K.group) {d : ℕ} (t : Fin d → A)
    (ht : ∀ i, t i ∈ K.group) (hi : ∀ i j, (t i)⁻¹*t j ∈ L.group → i = j)
    (he : ∀ u ∈ K.group, ∃ i, (t i)⁻¹*u ∈ L.group) (x g : A) :
    (∑ i, Nat.card (glueFiber Γ Ξ L.group (x*t i) g)) =
      Nat.card (glueFiber Γ Ξ K.group x g) := by
  let : ∀ i, Finite (glueFiber Γ Ξ L.group (x*t i) g) :=
    fun i => glue_finite Γ Ξ hd L _ _
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.ofBijective _ (merge_bijective Γ Ξ _ _ t hl ht hi he x g))
