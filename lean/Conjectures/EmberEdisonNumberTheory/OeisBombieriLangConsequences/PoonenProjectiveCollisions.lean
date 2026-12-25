import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PoonenHomogeneousDirection

/-! Finite projective collisions suffice for a polynomial injection over `ℚ`. -/

namespace PolynomialMapsFromAlpoge

open MvPolynomial

private theorem eq_of_collision_on_axis
    {G : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hG : G.IsHomogeneous d) (hd : Odd d) (haxis : G.eval ![1, 0] ≠ 0)
    {x y : Fin 2 → ℚ} (hx : x 1 = 0) (hy : y 1 = 0)
    (hvalue : G.eval x = G.eval y) : x = y := by
  have on_axis (z : Fin 2 → ℚ) (hz : z 1 = 0) : z = z 0 • ![1, 0] := by
    funext i
    fin_cases i <;> simp [hz, Pi.smul_apply]
  have hpow : x 0 ^ d = y 0 ^ d := by
    apply mul_right_cancel₀ haxis
    calc
      x 0 ^ d * G.eval ![1, 0] = G.eval (x 0 • ![1, 0]) := (hG.eval_smul _ _).symm
      _ = G.eval x := congrArg (fun u : Fin 2 → ℚ => G.eval u) (on_axis x hx).symm
      _ = G.eval y := hvalue
      _ = G.eval (y 0 • ![1, 0]) := congrArg (fun u : Fin 2 → ℚ => G.eval u) (on_axis y hy)
      _ = y 0 ^ d * G.eval ![1, 0] := hG.eval_smul _ _
  have h0 := hd.pow_injective hpow
  funext i
  fin_cases i
  · exact h0
  · exact hx.trans hy.symm

/-- If every off-diagonal collision is one of finitely many pairs up to common
scaling, a polynomial pullback of the form induces an injection on `ℚ²`. -/
theorem exists_injective_polynomial_of_finite_projective_collisions
    (G : MvPolynomial (Fin 2) ℚ) {d : ℕ}
    (hG : G.IsHomogeneous d) (hd : Odd d) (haxis : G.eval ![1, 0] ≠ 0)
    (representatives : Finset ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
    (hfinite : ∀ x y : Fin 2 → ℚ, x ≠ y → G.eval x = G.eval y →
      ∃ z ∈ representatives, ∃ c : ℚ, c ≠ 0 ∧ x = c • z.1 ∧ y = c • z.2) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ => f.eval x := by
  let leftSlope := fun z : (Fin 2 → ℚ) × (Fin 2 → ℚ) => z.1 0 / z.1 1
  let rightSlope := fun z : (Fin 2 → ℚ) × (Fin 2 → ℚ) => z.2 0 / z.2 1
  let directions := representatives.image leftSlope ∪ representatives.image rightSlope
  refine exists_injective_polynomial_of_finite_collision_directions G directions ?_
  intro x y hne hvalue
  obtain ⟨z, hz, c, hc, rfl, rfl⟩ := hfinite x y hne hvalue
  have slope (u : Fin 2 → ℚ) (hu : u 1 ≠ 0) :
      (c • u) 1 ≠ 0 ∧ (c • u) 0 / (c • u) 1 = u 0 / u 1 := by
    change c * u 1 ≠ 0 ∧ c * u 0 / (c * u 1) = u 0 / u 1
    exact ⟨mul_ne_zero hc hu, mul_div_mul_left _ _ hc⟩
  by_cases hx : z.1 1 = 0
  · by_cases hy : z.2 1 = 0
    · exact False.elim (hne (eq_of_collision_on_axis hG hd haxis
        (by simp [Pi.smul_apply, hx]) (by simp [Pi.smul_apply, hy]) hvalue))
    · obtain ⟨h1, hs⟩ := slope z.2 hy
      refine Or.inr ⟨h1, ?_⟩
      rw [hs]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem rightSlope hz)
  · obtain ⟨h1, hs⟩ := slope z.1 hx
    refine Or.inl ⟨h1, ?_⟩
    rw [hs]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem leftSlope hz)

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.exists_injective_polynomial_of_finite_projective_collisions
