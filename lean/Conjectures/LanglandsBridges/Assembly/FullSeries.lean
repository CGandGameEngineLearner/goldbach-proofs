import Conjectures.LanglandsBridges.Assembly.FiberTransferOpen

namespace LiuEisenstein
noncomputable section
variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ} {D : Chart n}

/-- When the inducing subgroup contains all rational points, the quotient has one term.
This includes the full parabolic; it asserts no cuspidality on its own. -/
theorem LeviSection.fullSeries (S : LeviSection D Γ M Q) (h : Γ ≤ Q) :
    (∀ x g, Summable (fun y : Cosets Γ Q => S.induce x (y.out.val⁻¹ * g))) ∧
    (∀ x, series Γ Q (S.induce x) = S.induce x) ∧
    (∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧ W ⊆ D.Ω ∧
      ∀ x : D.Ω, x.val ∈ W → ∃ g, series Γ Q (S.induce x) g ≠ 0) := by
  classical
  let y₀ : Cosets Γ Q := QuotientGroup.mk (1 : Γ)
  have uniq (y : Cosets Γ Q) : y = y₀ := by
    induction y using Quotient.inductionOn with
    | _ a =>
      apply QuotientGroup.eq.mpr
      exact h (a⁻¹ * 1 : Γ).property
  have single (x : D.Ω) (g : G) :
      HasSum (fun y : Cosets Γ Q => S.induce x (y.out.val⁻¹ * g)) (S.induce x g) := by
    have e := S.invariant_left x y₀.out.val⁻¹ (Γ.inv_mem y₀.out.property)
      (h (Γ.inv_mem y₀.out.property)) g
    exact e ▸ hasSum_single y₀ (fun y hy => (hy (uniq y)).elim)
  have eq (x : D.Ω) : series Γ Q (S.induce x) = S.induce x := funext fun g => (single x g).tsum_eq
  refine ⟨fun x g => (single x g).summable, eq, D.Ω, D.op, D.ne, Set.Subset.rfl, ?_⟩
  intro x _
  rw [eq]
  exact Function.ne_iff.mp (S.nonzero x)

#print axioms LeviSection.fullSeries
end
end LiuEisenstein
