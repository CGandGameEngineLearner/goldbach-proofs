import Lib.Shimura.AbelianScheme.TangentCoordinates

/-!
# A chart at the origin is a chart for the integers

Let `z` be étale coordinates on an open `V` of a commutative group scheme `A`, with the zero
section in `V`, additive on infinitesimal points (`dz (y + x) = dz y + dz x`). Then `z` is a chart
at the origin for the canonical action of `ℤ`, in which `n` acts by the scalar matrix `n`
(`isLieChart_int`).

The three hypotheses are the clauses of `IsLieChart A s V z m` that do not mention the ring of
operators (`IsLieChart.isEtaleChart`, `IsLieChart.zero_landsIn`, `IsLieChart.tangentCoords_add`),
so a chart for the action of any ring `O` — for instance the order of a CM field — gives a chart
for `ℤ` with the same coordinates. This is how statements made for the canonical `ℤ`-module
structures (the duality at every embedding) are applied to group schemes with complex
multiplication.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat Spec Over Matrix

namespace New

variable {S : Scheme} {A : Over S} [AddObj A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {B : CommRingCat} {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}

/-- **Étale coordinates at the origin that are additive on infinitesimal points are a chart for
the integers.** -/
theorem isLieChart_int (h_chart : IsEtaleChart A.hom V z)
    (h_zero : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : mk t ⟶ A).left V)
    (h_add : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y x : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      IsInfinitesimal ψ x → tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x) :
    IsLieChart A s V z (fun n : ℤ ↦ (n : B) • (1 : Matrix ι ι B)) := by
  refine IsLieChart.of_isEtaleChart h_chart h_zero (fun C φ t ht D ψ _ y hy a ↦ ?_) h_add
  have hmat : ((a : B) • (1 : Matrix ι ι B)).map φ *ᵥ tangentCoords z y =
      (a : C) • tangentCoords z y := by
    have h1 : ((a : B) • (1 : Matrix ι ι B)).map φ = (a : C) • (1 : Matrix ι ι C) := by
      ext j k
      by_cases hjk : j = k
      · simp [Matrix.map_apply, Matrix.smul_apply, hjk]
      · simp [Matrix.map_apply, Matrix.smul_apply, hjk]
    rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmat]
  have hneg (x : mk t ⟶ A) (hx : IsInfinitesimal ψ x) :
      tangentCoords z (-x) = -tangentCoords z x := by
    have hx' : IsInfinitesimal ψ (-x) := by simpa using hx.smul (-1 : ℤ)
    have h := h_add ht hx hx'
    rw [add_neg_cancel, tangentCoords_zero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hnat (n : ℕ) : tangentCoords z ((n : ℤ) • y) = ((n : ℤ) : C) • tangentCoords z y := by
    induction n with
    | zero => simp [tangentCoords_zero]
    | succ k ih =>
      have hk : IsInfinitesimal ψ ((k : ℤ) • y) := hy.smul (k : ℤ)
      rw [Nat.cast_succ, add_smul, one_smul, h_add ht hk hy, ih]
      push_cast
      rw [add_smul, one_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact hnat n
  · rw [neg_smul, hneg _ (hy.smul (n : ℤ)), hnat n]
    push_cast
    rw [neg_smul]

end New
