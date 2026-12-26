import Mathlib

theorem Conjectures.MolsTen.GriesmerDimensionTwo : ∀ (n d : ℕ) (u v : Fin n → Bool), d ≤ (Finset.univ.filter (fun i => u i = true)).card → d ≤ (Finset.univ.filter (fun i => v i = true)).card → d ≤ (Finset.univ.filter (fun i => (u i != v i) = true)).card → d + (d + 1) / 2 ≤ n := by
  intro n d u v hu hv hxor
  classical
  have hwt : ∀ w : Fin n → Bool,
      (Finset.univ.filter (fun i => w i = true)).card
        = ∑ i : Fin n, (if w i = true then 1 else 0) := by
    intro w
    rw [Finset.card_filter]
  have hpoint : ∀ i : Fin n,
      (if u i = true then 1 else 0) + (if v i = true then 1 else 0)
        + (if (u i != v i) = true then 1 else 0) ≤ 2 := by
    intro i
    cases hu' : u i <;> cases hv' : v i <;> simp [hu', hv']
  have hsum : (Finset.univ.filter (fun i => u i = true)).card
      + (Finset.univ.filter (fun i => v i = true)).card
      + (Finset.univ.filter (fun i => (u i != v i) = true)).card ≤ 2 * n := by
    rw [hwt u, hwt v, hwt (fun i => u i != v i)]
    calc (∑ i : Fin n, (if u i = true then 1 else 0))
          + (∑ i : Fin n, (if v i = true then 1 else 0))
          + (∑ i : Fin n, (if (u i != v i) = true then 1 else 0))
        = ∑ i : Fin n, ((if u i = true then 1 else 0)
            + (if v i = true then 1 else 0)
            + (if (u i != v i) = true then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum (fun i _ => hpoint i)
      _ = 2 * n := by simp [Finset.sum_const, Finset.card_univ, mul_comm]
  omega
