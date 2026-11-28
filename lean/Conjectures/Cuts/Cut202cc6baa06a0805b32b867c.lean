import Mathlib

open scoped BigOperators Classical

namespace CubicCollisionCut

/-- Number of distinct indices across both sides of an ordered collision. -/
def distinctIndexCount {k : ℕ} (p : (Fin k → ℕ) × (Fin k → ℕ)) : ℕ :=
  ((Finset.univ.image p.1) ∪ (Finset.univ.image p.2)).card

/-- Two internally injective quadruples with disjoint images use eight indices. -/
theorem distinctIndexCount_eq_eight
    (p : (Fin 4 → ℕ) × (Fin 4 → ℕ))
    (hcross : ∀ i j, p.1 i ≠ p.2 j)
    (hx : Function.Injective p.1) (hy : Function.Injective p.2) :
    distinctIndexCount p = 8 := by
  have hd : Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2) := by
    rw [Finset.disjoint_left]
    intro n hn hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact hcross i j (hi.trans hj.symm)
  rw [distinctIndexCount, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hx, Finset.card_image_of_injective _ hy]
  simp

open scoped Classical in
/-- Transfer the seven-or-more case to the union of the repeated-index
case and the eight-distinct case. All other collision restrictions stay
in the candidate finset. -/
theorem seven_or_more_card_le_repeated_add_eight
    (candidates : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)))
    (hcross : ∀ p ∈ candidates, ∀ i j, p.1 i ≠ p.2 j) :
    (candidates.filter fun p => 7 ≤ distinctIndexCount p).card ≤
      (candidates.filter fun p => ¬ Function.Injective p.1 ∨
        ¬ Function.Injective p.2).card +
      (candidates.filter fun p => distinctIndexCount p = 8).card := by
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  have hmem := (Finset.mem_filter.mp hp).1
  rw [Finset.mem_union]
  by_cases hx : Function.Injective p.1
  · by_cases hy : Function.Injective p.2
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨hmem, distinctIndexCount_eq_eight p (hcross p hmem) hx hy⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, Or.inr hy⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hmem, Or.inl hx⟩)

end CubicCollisionCut

-- child 1 zh: 复用已核验的重复下标碰撞估计（L-goldbach-cut-de749f1787d3544386eed2a9）。
-- child 1 en: Reuse the verified repeated-coordinate collision estimate.
-- child 2 zh: 控制八个下标全互异且没有匹配两项普通和或平方和的三次四元组碰撞。
-- child 2 en: Bound cubic quadruple collisions with all eight indices distinct and no matching pair sum or square sum.

theorem Conjectures.Cuts.Cut202cc6baa06a0805b32b867c
  (hRepeated : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   let x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => if x1.natDegree = (3 : ℕ) then ¬Function.Injective x14.1 ∨ ¬Function.Injective x14.2 else ¬Function.Injective x14.1 ∧ ¬Function.Injective x14.2;                   (↑(Finset.filter x14 x13).card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ))
  (hEight : ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ;                   (↑{x15 ∈ x13 | (x14 x15).card = (8 : ℕ)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ;                   (↑{x15 ∈ x13 | (7 : ℕ) ≤ (x14 x15).card}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := hRepeated P (by omega) ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := hEight P hdeg ε hε
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro M hM A hA
  have hRepeat := h₁ M hM A hA
  have hDistinct := h₂ M hM A hA
  dsimp only at hRepeat hDistinct ⊢
  simp only [hdeg, ↓reduceIte] at hRepeat
  let T := Fintype.piFinset (fun _ : Fin 4 => A)
  let w := fun u : Fin 4 → ℕ => ∑ j : Fin 4, P.eval (u j : ℤ)
  let D := (T.product T).filter (fun z => w z.1 = w z.2 ∧
    ∀ q : Fin 4 × Fin 4, z.1 q.1 ≠ z.2 q.2)
  let R := D.filter (fun z => ∀ p₁ p₂ : Fin 4 × Fin 4, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
    z.1 p₁.1 + z.1 p₁.2 ≠ z.2 p₂.1 + z.2 p₂.2 ∧
    z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 ≠ z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
  have hcross : ∀ z ∈ R, ∀ i j, z.1 i ≠ z.2 j := by
    intro z hz i j
    have hzD : z ∈ D := (Finset.mem_filter.mp hz).1
    exact (Finset.mem_filter.mp hzD).2.2 (i, j)
  have hcount := CubicCollisionCut.seven_or_more_card_le_repeated_add_eight R hcross
  have hcast : ((R.filter fun z => 7 ≤ CubicCollisionCut.distinctIndexCount z).card : ℝ) ≤
      ((R.filter fun z => ¬ Function.Injective z.1 ∨ ¬ Function.Injective z.2).card : ℝ) +
      ((R.filter fun z => CubicCollisionCut.distinctIndexCount z = 8).card : ℝ) := by
    exact_mod_cast hcount
  refine le_trans hcast ?_
  calc
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 +
        C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := add_le_add hRepeat hDistinct
    _ = _ := by ring
