import Mathlib

theorem Conjectures.MolsTen.WalshParsevalIdentity : ∀ (n : ℕ) (f : (Fin n → Bool) → ℤ), (∑ a : Fin n → Bool, (∑ x : Fin n → Bool, f x * ∏ i : Fin n, (if a i = true ∧ x i = true then (-1 : ℤ) else 1)) ^ 2) = (2 : ℤ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 := by
  intro n f
  classical
  set χ : (Fin n → Bool) → (Fin n → Bool) → ℤ :=
    fun a x => ∏ i : Fin n, (if a i = true ∧ x i = true then (-1 : ℤ) else 1)
    with hχ
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have horth : ∀ x y : Fin n → Bool,
      ∑ a : Fin n → Bool, χ a x * χ a y
        = if x = y then (2 : ℤ) ^ n else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hterm : ∀ a : Fin n → Bool, χ a x * χ a x = 1 := by
        intro a
        rw [hχ]
        simp only []
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro i _
        by_cases h : a i = true ∧ x i = true <;> simp [h]
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_const, hcard,
        nsmul_eq_mul, mul_one]
      norm_num
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      set e : (Fin n → Bool) → (Fin n → Bool) :=
        fun a => Function.update a i (!(a i)) with he
      have heinv : Function.Involutive e := by
        intro a
        funext j
        by_cases hji : j = i
        · subst hji
          simp [he, Function.update_self]
        · simp [he, Function.update_of_ne hji]
      have hflip : ∀ a : Fin n → Bool, χ (e a) x * χ (e a) y
          = - (χ a x * χ a y) := by
        intro a
        have hsplit : ∀ b : Fin n → Bool, ∀ z : Fin n → Bool,
            χ b z = (if b i = true ∧ z i = true then (-1 : ℤ) else 1)
              * ∏ j ∈ Finset.univ.erase i,
                  (if b j = true ∧ z j = true then (-1 : ℤ) else 1) := by
          intro b z
          rw [hχ]
          simp only []
          exact (Finset.mul_prod_erase Finset.univ
            (fun j => if b j = true ∧ z j = true then (-1 : ℤ) else 1)
            (Finset.mem_univ i)).symm
        have herase : ∀ z : Fin n → Bool,
            ∏ j ∈ Finset.univ.erase i,
                (if e a j = true ∧ z j = true then (-1 : ℤ) else 1)
              = ∏ j ∈ Finset.univ.erase i,
                  (if a j = true ∧ z j = true then (-1 : ℤ) else 1) := by
          intro z
          apply Finset.prod_congr rfl
          intro j hj
          rw [Finset.mem_erase] at hj
          have hja : e a j = a j := by
            rw [he]
            simp only []
            exact Function.update_of_ne hj.1 _ _
          rw [hja]
        have hei : e a i = !(a i) := by
          rw [he]
          simp only []
          exact Function.update_self i _ a
        rw [hsplit (e a) x, hsplit (e a) y, hsplit a x, hsplit a y,
          herase x, herase y, hei]
        cases hai : a i <;> cases hxi : x i <;> cases hyi : y i <;>
          simp_all
      have hS : (∑ a : Fin n → Bool, χ a x * χ a y)
          = - ∑ a : Fin n → Bool, χ a x * χ a y := by
        calc (∑ a : Fin n → Bool, χ a x * χ a y)
            = ∑ a : Fin n → Bool, χ (e a) x * χ (e a) y := by
              exact (Equiv.sum_comp heinv.toPerm
                (fun a => χ a x * χ a y)).symm
          _ = ∑ a : Fin n → Bool, - (χ a x * χ a y) := by
              apply Finset.sum_congr rfl
              intro a _
              exact hflip a
          _ = - ∑ a : Fin n → Bool, χ a x * χ a y := by
              rw [Finset.sum_neg_distrib]
      linarith [hS]
  calc (∑ a : Fin n → Bool, (∑ x : Fin n → Bool, f x * χ a x) ^ 2)
      = ∑ a : Fin n → Bool, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f x * f y * (χ a x * χ a y) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ a : Fin n → Bool,
          f x * f y * (χ a x * χ a y) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f x * f y * (if x = y then (2 : ℤ) ^ n else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum, horth x y]
    _ = ∑ x : Fin n → Bool, f x * f x * (2 : ℤ) ^ n := by
        apply Finset.sum_congr rfl
        intro x _
        have hterm : ∀ y : Fin n → Bool,
            f x * f y * (if x = y then (2 : ℤ) ^ n else 0)
              = if x = y then f x * f x * (2 : ℤ) ^ n else 0 := by
          intro y
          by_cases hxy : x = y
          · subst hxy
            rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hxy, if_neg hxy, mul_zero]
        rw [Finset.sum_congr rfl (fun y _ => hterm y),
          Finset.sum_ite_eq Finset.univ x (fun _ => f x * f x * (2 : ℤ) ^ n),
          if_pos (Finset.mem_univ x)]
    _ = (2 : ℤ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
