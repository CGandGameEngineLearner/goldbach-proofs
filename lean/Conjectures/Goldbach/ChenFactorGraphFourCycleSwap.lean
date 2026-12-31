import Mathlib

theorem Conjectures.Goldbach.ChenFactorGraphFourCycleSwap : (∀ (G : ℕ → Finset ℕ) (E : ℕ → ℕ → Prop) [∀ r s : ℕ, Decidable (E r s)] (i j : ℕ),
  (∀ r s : ℕ, E r s → E s r) →
  ((((G i).product (G i)).product ((G j).product (G j))).filter
    (fun x : (ℕ × ℕ) × (ℕ × ℕ) => E x.1.1 x.2.1 ∧ E x.1.1 x.2.2 ∧
              E x.1.2 x.2.1 ∧ E x.1.2 x.2.2)).card =
  ((((G j).product (G j)).product ((G i).product (G i))).filter
    (fun x : (ℕ × ℕ) × (ℕ × ℕ) => E x.1.1 x.2.1 ∧ E x.1.1 x.2.2 ∧
              E x.1.2 x.2.1 ∧ E x.1.2 x.2.2)).card) := by
  intro G E _ i j hE
  apply Finset.card_nbij'
    (fun x : (ℕ × ℕ) × (ℕ × ℕ) => ((x.2.1, x.2.2), (x.1.1, x.1.2)))
    (fun x : (ℕ × ℕ) × (ℕ × ℕ) => ((x.2.1, x.2.2), (x.1.1, x.1.2)))
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    obtain ⟨hxprod, he1, he2, he3, he4⟩ := hx
    simp only [Finset.product_eq_sprod, Finset.mem_product] at hxprod
    obtain ⟨hx1, hx2⟩ := hxprod
    obtain ⟨h1, h2⟩ := hx1
    obtain ⟨h3, h4⟩ := hx2
    refine ⟨?_, hE _ _ he1, hE _ _ he3, hE _ _ he2, hE _ _ he4⟩
    simp only [Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    obtain ⟨hxprod, he1, he2, he3, he4⟩ := hx
    simp only [Finset.product_eq_sprod, Finset.mem_product] at hxprod
    obtain ⟨hx1, hx2⟩ := hxprod
    obtain ⟨h1, h2⟩ := hx1
    obtain ⟨h3, h4⟩ := hx2
    refine ⟨?_, hE _ _ he1, hE _ _ he3, hE _ _ he2, hE _ _ he4⟩
    simp only [Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩
  · intro x _
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    rfl
  · intro x _
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    rfl
