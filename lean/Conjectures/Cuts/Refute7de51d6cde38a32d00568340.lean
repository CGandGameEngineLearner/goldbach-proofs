import Conjectures.Cuts.Refute1d818f86e9cef0553f91c067

/-! Cover the full dyadic interval by three upper slices, contracting the left parameter twice by a factor of 3/4 and rounding upwards.
The full-interval arithmetic obstruction is the verified proof by bz7777777 (PR #4621). -/

open Finset

namespace DyadicHalfEnergy
noncomputable section

private def full (X : ℕ) := (Icc X (2*X)).filter Even
private def upper (X : ℕ) := (full X).filter (fun n => ¬ 2*n ≤ 3*X)

private lemma union_mass (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (A B : Finset ℕ) :
    ∑ n ∈ A ∪ B, g n ≤ (∑ n ∈ A, g n) + ∑ n ∈ B, g n := by
  have id := sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  linarith [sum_nonneg (s := A ∩ B) (fun n _ => hg n)]

private lemma from_upper (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {s C : ℝ} (hs : 0 ≤ s)
    (hC : 0 < C) {T : ℕ} (h : ∀ X ≥ T, ∑ n ∈ upper X, g n ≤ C*(X:ℝ)^s) :
    ∃ (D : ℝ) (S : ℕ), 0 < D ∧ ∀ X ≥ S, ∑ n ∈ full X, g n ≤ D*(X:ℝ)^s := by
  refine ⟨3*C, 2*T+100, by positivity, ?_⟩
  intro X hX
  let Y := (3*X+3)/4
  let Z := (3*((3*X+3)/4)+3)/4
  have sub : full X ⊆ (upper X ∪ upper Y) ∪ upper Z := by
    intro n hn
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    simp only [upper, full, mem_union, mem_filter, mem_Icc, Y, Z]
    by_cases a : 3*X < 2*n
    · exact Or.inl (Or.inl ⟨⟨⟨h1,h2⟩,he⟩,by omega⟩)
    by_cases b : 3*((3*X+3)/4) < 2*n
    · exact Or.inl (Or.inr ⟨⟨⟨by omega, by omega⟩,he⟩,by omega⟩)
    · exact Or.inr ⟨⟨⟨by omega, by omega⟩,he⟩,by omega⟩
  have bound (U : ℕ) (hU : T ≤ U) (hu : U ≤ X) : ∑ n ∈ upper U, g n ≤ C*(X:ℝ)^s :=
    (h U hU).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu) hs) hC.le)
  have a := bound X (by omega) le_rfl
  have b := bound Y (by dsimp [Y]; omega) (by dsimp [Y]; omega)
  have c := bound Z (by dsimp [Z]; omega) (by dsimp [Z]; omega)
  have d := sum_le_sum_of_subset_of_nonneg (f:=g) sub (fun _ _ _ => hg _)
  linarith [union_mass g hg (upper X ∪ upper Y) (upper Z), union_mass g hg (upper X) (upper Y)]

end
end DyadicHalfEnergy

open DyadicHalfEnergy

theorem Conjectures.Cuts.Refute7de51d6cde38a32d00568340 : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∑ x7 ∈ Finset.filter Even (Finset.Icc x5 ((2 : ℕ) * x5)) with ¬(2 : ℕ) * x7 ≤ (3 : ℕ) * x5, Max.max (0 : ℝ) (-(∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ Nat.log (2 : ℕ) (x7 + (2 : ℕ)) ^ (2 : ℕ) ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - ↑x11 / ↑x10| ≤ ↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x10 * ↑x7)}ᶜ.indicator (fun (x9 : ℝ) => (∑ x10 ∈ Finset.range (x7 + (1 : ℕ)), ↑(if Nat.Prime x10 then Real.log ↑x10 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x10 * x9)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x7 * x9)) * Complex.I)) x8).re) ^ (2 : ℕ) ≤ x3 * ↑x5 ^ ((18 / 7 : ℝ) + x1)) := by
  intro assumed
  let g := fun n : ℕ => (max 0 (-GoldbachDyadicCoefficient.minor n))^2
  have closed : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (T : ℕ), 0 < C ∧
      ∀ X ≥ T, ∑ n ∈ full X, g n ≤ C*(X:ℝ)^(18/7+e) := by
    intro e he
    obtain ⟨C,T,hC,h⟩ := assumed e he
    have hb : ∀ X ≥ T, ∑ n ∈ upper X, g n ≤ C*(X:ℝ)^(18/7+e) := h
    exact from_upper g (fun n => sq_nonneg _) (by linarith) hC hb
  exact Conjectures.Cuts.Refute1d818f86e9cef0553f91c067 closed
