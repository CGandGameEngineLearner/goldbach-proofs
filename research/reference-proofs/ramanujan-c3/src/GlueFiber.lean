import OrbitTrace
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ K : Subgroup A)

def glueFiber (x g : A) := {a : ↥(Γ ⊔ Ξ) // x⁻¹ * (a.val * g) ∈ K}

variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem glue_fiber_card (U : BundleLevel A) (x g : A) :
    Nat.card (glueFiber Γ Ξ U.group x g) =
      Nat.card (orbitFiber Γ Ξ (moveLevel U x).group (g*x⁻¹)) := by
  have e (a : ↥(Γ ⊔ Ξ)) : x⁻¹ * (a.val*g) ∈ U.group ↔
      a.val * (g*x⁻¹) ∈ (moveLevel U x).group := by
    change _ ↔ x⁻¹*(a.val*(g*x⁻¹))*(x⁻¹)⁻¹ ∈ U.group
    simp [mul_assoc]
  exact Nat.card_congr (Equiv.subtypeEquivRight e)

theorem glue_fiber_formula (hz : Ξ ≤ Subgroup.center A) (U : BundleLevel A) (x g : A) :
    (Nat.card (glueFiber Γ Ξ U.group x g) : ℂ) =
      (Nat.card (cellStab Γ Ξ (moveLevel U x).group) : ℂ) * deltaCell Γ Ξ U.group x g := by
  rw [glue_fiber_card,fiber_formula Γ Ξ _ hz,delta_move]

theorem glue_deep (hz : Ξ ≤ Subgroup.center A) (U : BundleLevel A) (x g : A)
    (h : ∀ a ∈ Γ, ∀ b ∈ Ξ, x⁻¹*(a*b)*x ∈ U.group → a = 1 ∧ b = 1) :
    (Nat.card (glueFiber Γ Ξ U.group x g) : ℂ) = deltaCell Γ Ξ U.group x g := by
  rw [glue_fiber_card,orbit_deep Γ Ξ hz,delta_move]
  intro a ha b hb he
  change x⁻¹*(a*b)*(x⁻¹)⁻¹ ∈ U.group at he
  exact h a ha b hb (by simpa using he)
