import Mathlib

theorem Conjectures.MolsTen.HadamardOrderDivisibleFour : ∀ (n : ℕ) (a b c : Fin n → ℤ), (∀ i : Fin n, a i = 1 ∨ a i = -1) → (∀ i : Fin n, b i = 1 ∨ b i = -1) → (∀ i : Fin n, c i = 1 ∨ c i = -1) → (∑ i : Fin n, a i * b i) = 0 → (∑ i : Fin n, a i * c i) = 0 → (∑ i : Fin n, b i * c i) = 0 → 4 ∣ n := by
  intro n a b c ha hb hc hab hac hbc
  classical
  have hterm : ∀ i : Fin n, (1 + a i * b i) * (1 + a i * c i) =
      if a i = b i ∧ a i = c i then 4 else 0 := by
    intro i
    rcases ha i with h1 | h1 <;> rcases hb i with h2 | h2 <;>
      rcases hc i with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
  have hexpand : ∀ i : Fin n, (1 + a i * b i) * (1 + a i * c i) =
      1 + a i * c i + a i * b i + b i * c i := by
    intro i
    rcases ha i with h | h <;> rw [h] <;> ring
  have hsum1 : (∑ i : Fin n, (1 + a i * b i) * (1 + a i * c i)) = (n : ℤ) := by
    have hcong : (∑ i : Fin n, (1 + a i * b i) * (1 + a i * c i)) =
        ∑ i : Fin n, (1 + a i * c i + a i * b i + b i * c i) :=
      Finset.sum_congr rfl (fun i _ => hexpand i)
    rw [hcong, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hab, hac, hbc]
    simp
  have hsum2 : (∑ i : Fin n, (1 + a i * b i) * (1 + a i * c i)) =
      4 * ((Finset.univ.filter (fun i : Fin n => a i = b i ∧ a i = c i)).card : ℤ) := by
    calc (∑ i : Fin n, (1 + a i * b i) * (1 + a i * c i))
        = ∑ i : Fin n, (if a i = b i ∧ a i = c i then (4 : ℤ) else 0) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => a i = b i ∧ a i = c i), (4 : ℤ) :=
          (Finset.sum_filter _ _).symm
      _ = 4 * ((Finset.univ.filter (fun i : Fin n => a i = b i ∧ a i = c i)).card : ℤ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨(Finset.univ.filter (fun i : Fin n => a i = b i ∧ a i = c i)).card, ?_⟩
  have hcast : (n : ℤ) =
      4 * ((Finset.univ.filter (fun i : Fin n => a i = b i ∧ a i = c i)).card : ℤ) :=
    hsum1.symm.trans hsum2
  exact_mod_cast hcast
