import Mathlib

theorem Conjectures.EhMomentFrontier.YounglogfreeFareyWindow : (∀ (n A : ℕ) (t : Fin n → ℤ) (a : Fin n → ℕ) (u v : ℝ),
  0 < A → u ≤ v → (∀ i, A ≤ a i ∧ a i < 2*A) →
  (∀ i, u ≤ (t i : ℝ) / a i ∧ (t i : ℝ) / a i ≤ v) →
  Function.Injective (fun i => (t i : ℝ) / a i) →
  (n : ℝ) ≤ 1 + 4 * (A : ℝ)^2 * (v-u)) := by
  intro n A t a u v hA huv ha ht hi
  let c : ℝ := 4 * (A : ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  let r (i : Fin n) := (t i : ℝ) / a i
  let z (i : Fin n) := (r i - u) * c
  have hz (i) : 0 ≤ z i := mul_nonneg (sub_nonneg.mpr (ht i).1) hc.le
  have hz' (i) : z i ≤ (v-u) * c := mul_le_mul_of_nonneg_right (sub_le_sub_right (ht i).2 _) hc.le
  let f : Fin n → Fin (⌊(v-u)*c⌋₊+1) := fun i => ⟨⌊z i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hz' i))⟩
  have sep (i j : Fin n) (h : r i < r j) : ⌊z i⌋₊ < ⌊z j⌋₊ := by
    have ai : (0 : ℝ) < a i := by exact_mod_cast hA.trans_le (ha i).1
    have aj : (0 : ℝ) < a j := by exact_mod_cast hA.trans_le (ha j).1
    have h1 : t i * (a j : ℤ) < t j * (a i : ℤ) := by
      exact_mod_cast (div_lt_div_iff₀ ai aj).mp h
    have h2 : (t i : ℝ) * a j + 1 ≤ t j * a i := by
      exact_mod_cast Int.add_one_le_of_lt h1
    have h3 : 1 ≤ (r j - r i) * ((a i : ℝ) * a j) := by
      unfold r
      field_simp
      linarith
    have h4 : (a i : ℝ) * a j ≤ c := by
      unfold c
      have e := Nat.mul_le_mul (ha i).2.le (ha j).2.le
      have e' : (a i : ℝ) * a j ≤ 2 * A * (2 * A : ℝ) := by exact_mod_cast e
      linarith
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h.le))
    apply Nat.le_floor
    push_cast
    have hh := Nat.floor_le (hz i)
    unfold z at *
    linarith only [hh,h5]
  have inj : Function.Injective f := by
    intro i j e
    have h : ⌊z i⌋₊ = ⌊z j⌋₊ := congrArg Fin.val e
    rcases lt_trichotomy (r i) (r j) with hlt | he | hgt
    · exact False.elim ((sep i j hlt).ne h)
    · exact hi he
    · exact False.elim ((sep j i hgt).ne h.symm)
  have hn := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at hn
  have hn' : (n : ℝ) ≤ (⌊(v-u)*c⌋₊ : ℝ) + 1 := by exact_mod_cast hn
  have hf := Nat.floor_le (mul_nonneg (sub_nonneg.mpr huv) hc.le)
  unfold c at *
  linarith
