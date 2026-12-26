import Mathlib

theorem Conjectures.MolsTen.ShamirPolynomialInterpolation : ∀ (F : Type) [Field F] [DecidableEq F] (n : ℕ), 0 < n → ∀ x y : Fin n → F, Function.Injective x → ∃! p : Polynomial F, p.natDegree < n ∧ ∀ i, p.eval (x i) = y i := by
  intro F _ _ n hn x y hx
  classical
  have hinj : Set.InjOn x ↑(Finset.univ : Finset (Fin n)) := by
    intro i _ j _ h
    exact hx h
  refine ⟨Lagrange.interpolate Finset.univ x y, ⟨?_, ?_⟩, ?_⟩
  · by_cases hzero : Lagrange.interpolate Finset.univ x y = 0
    · rw [hzero]
      simp [hn]
    · have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := x) (r := y) hinj
      simp only [Finset.card_univ, Fintype.card_fin] at hdeg
      rw [Polynomial.degree_eq_natDegree hzero] at hdeg
      exact_mod_cast hdeg
  · intro i
    exact Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i)
  · intro p hp
    obtain ⟨hpdeg, hpeval⟩ := hp
    by_contra hne
    have hsub_ne : p - Lagrange.interpolate Finset.univ x y ≠ 0 := by
      intro h
      apply hne
      exact sub_eq_zero.mp h
    have hroots_card : (Finset.univ.image x).card
        ≤ (p - Lagrange.interpolate Finset.univ x y).roots.toFinset.card := by
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      simp only [Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hsub_ne]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub]
      rw [hpeval i, Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i),
        sub_self]
    have himage_card : (Finset.univ.image x).card = n := by
      rw [Finset.card_image_of_injective _ hx]
      simp
    have htoFinset : (p - Lagrange.interpolate Finset.univ x y).roots.toFinset.card
        ≤ (p - Lagrange.interpolate Finset.univ x y).roots.card :=
      Multiset.toFinset_card_le _
    have hcard_roots := Polynomial.card_roots' (p - Lagrange.interpolate Finset.univ x y)
    have hnatdeg_sub : (p - Lagrange.interpolate Finset.univ x y).natDegree < n := by
      calc (p - Lagrange.interpolate Finset.univ x y).natDegree
          ≤ max p.natDegree (Lagrange.interpolate Finset.univ x y).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ < n := by
            apply max_lt hpdeg
            by_cases hzero : Lagrange.interpolate Finset.univ x y = 0
            · rw [hzero]; simp [hn]
            · have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := x)
                (r := y) hinj
              simp only [Finset.card_univ, Fintype.card_fin] at hdeg
              rw [Polynomial.degree_eq_natDegree hzero] at hdeg
              exact_mod_cast hdeg
    omega
