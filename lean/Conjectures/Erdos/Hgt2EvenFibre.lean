import Mathlib

theorem HgefAux.sqOne {G : Type} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0)
    (ψ : AddChar G ℂ) (x : G) : ψ x = 1 ∨ ψ x = -1 := by
  have h : ψ x * ψ x = 1 := by rw [← AddChar.map_add_eq_mul, h2, AddChar.map_zero_eq_one]
  have h' : (ψ x - 1) * (ψ x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h | h
  · left; linear_combination h
  · right; linear_combination h

theorem HgefAux.mapSum {V G : Type} [DecidableEq V] [AddCommGroup G] (ψ : AddChar G ℂ)
    (f : V → G) (X : Finset V) : ψ (∑ v ∈ X, f v) = ∏ v ∈ X, ψ (f v) := by
  refine Finset.induction_on X (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem HgefAux.sumW {V G : Type} [DecidableEq V] [Fintype G] [DecidableEq G] [AddCommGroup G]
    (W : Finset V) (f : V → G)
    (hf : ∀ x z : G, (W.filter (fun v => f v=x)).card = (W.filter (fun v => f v=z)).card)
    (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) : ∑ v ∈ W, ψ (f v) = 0 := by
  rw [← Finset.sum_fiberwise W f (fun v => ψ (f v))]
  have e : ∀ x : G, ∑ v ∈ W with f v = x, ψ (f v)
      = ((W.filter (fun v => f v = 0)).card : ℂ) * ψ x := by
    intro x
    rw [Finset.sum_congr rfl (g := fun _ => ψ x), Finset.sum_const, nsmul_eq_mul, hf x 0]
    intro v hv
    rw [(Finset.mem_filter.1 hv).2]
  rw [Finset.sum_congr rfl (fun x _ => e x), ← Finset.mul_sum,
    (AddChar.sum_eq_zero_iff_ne_zero).2 hψ, mul_zero]

theorem HgefAux.key {V G : Type} [DecidableEq V] [Fintype G] [DecidableEq G] [AddCommGroup G]
    (W : Finset V) (f : V → G) (M l : ℕ) (hW : W.card = 2*M) (h2 : ∀ x : G, x+x=0)
    (hf : ∀ x z : G, (W.filter (fun v => f v=x)).card = (W.filter (fun v => f v=z)).card)
    (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) :
    ∑ X ∈ W.powersetCard (2*l), ∏ v ∈ X, ψ (f v) = (-1:ℂ)^l * (M.choose l : ℂ) := by
  classical
  have hs := HgefAux.sumW W f hf ψ hψ
  rw [← Finset.sum_filter_add_sum_filter_not W (fun v => ψ (f v) = 1)] at hs
  have hneg : ∀ v ∈ W.filter (fun v => ¬ ψ (f v) = 1), ψ (f v) = -1 := by
    intro v hv
    rcases HgefAux.sqOne h2 ψ (f v) with h | h
    · exact absurd h (Finset.mem_filter.1 hv).2
    · exact h
  have e1 : ∑ v ∈ W.filter (fun v => ψ (f v) = 1), ψ (f v)
      = ((W.filter (fun v => ψ (f v) = 1)).card : ℂ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ)), Finset.sum_const, nsmul_eq_mul, mul_one]
    intro v hv; exact (Finset.mem_filter.1 hv).2
  have e2 : ∑ v ∈ W.filter (fun v => ¬ ψ (f v) = 1), ψ (f v)
      = -((W.filter (fun v => ¬ ψ (f v) = 1)).card : ℂ) := by
    rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [e1, e2] at hs
  have hc := Finset.card_filter_add_card_filter_not (s := W) (fun v => ψ (f v) = 1)
  have hs' : ((W.filter (fun v => ψ (f v) = 1)).card : ℂ)
      = ((W.filter (fun v => ¬ ψ (f v) = 1)).card : ℂ) := by linear_combination hs
  have hs'' : (W.filter (fun v => ψ (f v) = 1)).card
      = (W.filter (fun v => ¬ ψ (f v) = 1)).card := by exact_mod_cast hs'
  have hA : (W.filter (fun v => ψ (f v) = 1)).card = M := by omega
  have hB : (W.filter (fun v => ¬ ψ (f v) = 1)).card = M := by omega
  rcases lt_or_ge M l with hl | hl
  · rw [Finset.powersetCard_eq_empty.2 (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt hl]
    simp
  have hk : 2*M - 2*l ≤ W.card := by omega
  have hco := Finset.prod_X_add_C_coeff W (fun v => ψ (f v)) hk
  rw [show W.card - (2*M - 2*l) = 2*l by omega] at hco
  rw [← hco]
  have hp : ∏ v ∈ W, (Polynomial.X + Polynomial.C (ψ (f v)))
      = Polynomial.expand ℂ 2 ((Polynomial.X + Polynomial.C (-1:ℂ))^M) := by
    rw [← Finset.prod_filter_mul_prod_filter_not W (fun v => ψ (f v) = 1)]
    have q1 : ∀ v ∈ W.filter (fun v => ψ (f v) = 1),
        Polynomial.X + Polynomial.C (ψ (f v)) = Polynomial.X + Polynomial.C (1:ℂ) := by
      intro v hv; rw [(Finset.mem_filter.1 hv).2]
    have q2 : ∀ v ∈ W.filter (fun v => ¬ ψ (f v) = 1),
        Polynomial.X + Polynomial.C (ψ (f v)) = Polynomial.X + Polynomial.C (-1:ℂ) := by
      intro v hv; rw [hneg v hv]
    rw [Finset.prod_congr rfl q1, Finset.prod_congr rfl q2, Finset.prod_const, Finset.prod_const,
      hA, hB, ← mul_pow, map_pow]
    congr 1
    simp only [map_add, Polynomial.expand_X, Polynomial.expand_C, map_neg, map_one]
    ring
  rw [hp, Polynomial.coeff_expand (by norm_num), if_pos ⟨M - l, by omega⟩,
    show (2*M - 2*l)/2 = M - l by omega, Polynomial.coeff_X_add_C_pow, Nat.choose_symm hl,
    show M - (M - l) = l by omega]

theorem Conjectures.Erdos.Hgt2EvenFibre : (∀ (V G : Type) [DecidableEq V] [Fintype G] [DecidableEq G] [AddCommGroup G]
  (W : Finset V) (f : V → G) (M l : ℕ) (y : G), W.card = 2*M →
  (∀ x : G, x+x=0) →
  (∀ x z : G, (W.filter (fun v => f v=x)).card = (W.filter (fun v => f v=z)).card) →
  let D := (W.powersetCard (2*l)).filter fun X => (∑ v ∈ X, f v) = y
  (Fintype.card G : ℤ) * D.card = ((2*M).choose (2*l) : ℤ) +
    (-1:ℤ)^l * M.choose l * (if y=0 then (Fintype.card G : ℤ)-1 else -1)) := by
  intro V G _ _ _ _ W f M l y hW h2 hf D
  have hy : ∀ ψ : AddChar G ℂ, ψ (-y) = ψ y := fun ψ => by
    rw [neg_eq_of_add_eq_zero_left (h2 y)]
  have e1 : ∀ X : Finset V, (if (∑ v ∈ X, f v) = y then (Fintype.card G : ℂ) else 0)
      = ∑ ψ : AddChar G ℂ, ψ y * ∏ v ∈ X, ψ (f v) := by
    intro X
    have hX := AddChar.sum_apply_eq_ite ((∑ v ∈ X, f v) - y)
    have e3 : ∀ ψ : AddChar G ℂ, ψ ((∑ v ∈ X, f v) - y) = ψ y * ∏ v ∈ X, ψ (f v) := by
      intro ψ
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hy, HgefAux.mapSum, mul_comm]
    rw [Finset.sum_congr rfl (fun ψ _ => e3 ψ)] at hX
    rw [hX]
    by_cases h : (∑ v ∈ X, f v) = y
    · rw [if_pos h, if_pos (sub_eq_zero.2 h)]
    · rw [if_neg h, if_neg (sub_ne_zero.2 h)]
  have e2 : (Fintype.card G : ℂ) * (D.card : ℂ) = ∑ X ∈ W.powersetCard (2*l),
      (if (∑ v ∈ X, f v) = y then (Fintype.card G : ℂ) else 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have main : (Fintype.card G : ℂ) * (D.card : ℂ)
      = ∑ ψ : AddChar G ℂ, ψ y * ∑ X ∈ W.powersetCard (2*l), ∏ v ∈ X, ψ (f v) := by
    rw [e2, Finset.sum_congr rfl (fun X _ => e1 X), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun ψ _ => (Finset.mul_sum _ _ _).symm)
  have hzero : ∑ X ∈ W.powersetCard (2*l), ∏ v ∈ X, (0 : AddChar G ℂ) (f v)
      = ((2*M).choose (2*l) : ℂ) := by
    simp only [AddChar.zero_apply, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_powersetCard, hW]
  have hk : ∀ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
      ψ y * ∑ X ∈ W.powersetCard (2*l), ∏ v ∈ X, ψ (f v)
        = ψ y * ((-1:ℂ)^l * (M.choose l : ℂ)) := by
    intro ψ hψ
    rw [HgefAux.key W f M l hW h2 hf ψ (Finset.ne_of_mem_erase hψ)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ)), hzero,
    AddChar.zero_apply, one_mul, Finset.sum_congr rfl hk, ← Finset.sum_mul,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), AddChar.sum_apply_eq_ite,
    AddChar.zero_apply] at main
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [main]
  split_ifs <;> ring
