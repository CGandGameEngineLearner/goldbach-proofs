import Mathlib

theorem Conjectures.MolsTen.MaioranaMcfarlandBent : ∀ (m : ℕ) (π : Equiv.Perm (Fin m → Bool)) (g : (Fin m → Bool) → Bool) (a b : Fin m → Bool), |(∑ x : Fin m → Bool, ∑ y : Fin m → Bool, (∏ i : Fin m, (if (π y) i = true ∧ x i = true then (-1 : ℤ) else 1)) * (if g y = true then (-1 : ℤ) else 1) * (∏ i : Fin m, (if a i = true ∧ x i = true then (-1 : ℤ) else 1)) * (∏ i : Fin m, (if b i = true ∧ y i = true then (-1 : ℤ) else 1)))| = 2 ^ m := by
  intro m π g a b
  classical
  set χ : (Fin m → Bool) → (Fin m → Bool) → ℤ :=
    fun u x => ∏ i : Fin m, (if u i = true ∧ x i = true then (-1 : ℤ) else 1)
    with hχ
  have hχsq : ∀ u x : Fin m → Bool, χ u x = 1 ∨ χ u x = -1 := by
    intro u x
    have h2 : (χ u x) ^ 2 = 1 := by
      rw [hχ]
      simp only []
      rw [sq, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      by_cases hc : u i = true ∧ x i = true <;> simp [hc]
    exact sq_eq_one_iff.mp h2
  have hχabs : ∀ u x : Fin m → Bool, |χ u x| = 1 := by
    intro u x
    rcases hχsq u x with h | h <;> rw [h] <;> simp
  -- Orthogonality of characters in the x variable.
  have horth : ∀ u : Fin m → Bool,
      (∑ x : Fin m → Bool, χ u x * χ a x)
        = if u = a then (2 : ℤ) ^ m else 0 := by
    intro u
    by_cases hua : u = a
    · subst hua
      rw [if_pos rfl]
      have hterm : ∀ x : Fin m → Bool, χ u x * χ u x = 1 := by
        intro x
        rcases hχsq u x with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    · rw [if_neg hua]
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ a i := by
        by_contra hcon
        push_neg at hcon
        exact hua (funext hcon)
      -- Flipping coordinate i negates the summand.
      set flip : (Fin m → Bool) → (Fin m → Bool) :=
        fun x => Function.update x i (!(x i)) with hflip
      have hflip_invol : Function.Involutive flip := by
        intro x
        funext j
        by_cases hji : j = i
        · subst hji
          simp [hflip, Function.update_self]
        · simp [hflip, Function.update_of_ne hji]
      have hneg : ∀ x : Fin m → Bool,
          χ u (flip x) * χ a (flip x) = -(χ u x * χ a x) := by
        intro x
        have hfactor : ∀ w : Fin m → Bool,
            χ w (flip x)
              = (if w i = true ∧ (!(x i)) = true then (-1 : ℤ) else 1)
                * ∏ j ∈ Finset.univ.erase i,
                    (if w j = true ∧ x j = true then (-1 : ℤ) else 1) := by
          intro w
          rw [hχ]
          simp only []
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if w j = true ∧ flip x j = true then (-1 : ℤ) else 1)
            (Finset.mem_univ i)]
          congr 1
          · simp [hflip, Function.update_self]
          · apply Finset.prod_congr rfl
            intro j hj
            rw [Finset.mem_erase] at hj
            simp [hflip, Function.update_of_ne hj.1]
        have hfactorx : ∀ w : Fin m → Bool,
            χ w x
              = (if w i = true ∧ x i = true then (-1 : ℤ) else 1)
                * ∏ j ∈ Finset.univ.erase i,
                    (if w j = true ∧ x j = true then (-1 : ℤ) else 1) := by
          intro w
          rw [hχ]
          simp only []
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => if w j = true ∧ x j = true then (-1 : ℤ) else 1)
            (Finset.mem_univ i)]
        rw [hfactor u, hfactor a, hfactorx u, hfactorx a]
        cases hui : u i <;> cases hai : a i <;> cases hxi : x i <;>
          simp_all <;> ring
      have hsum_flip : (∑ x : Fin m → Bool, χ u (flip x) * χ a (flip x))
          = ∑ x : Fin m → Bool, χ u x * χ a x := by
        have hcomp := Equiv.sum_comp (hflip_invol.toPerm)
          (fun x => χ u x * χ a x)
        simpa [Function.Involutive.toPerm] using hcomp
      rw [Finset.sum_congr rfl (fun x _ => hneg x),
        Finset.sum_neg_distrib] at hsum_flip
      omega
  -- Swap sums and evaluate the inner character sum.
  have hswap : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
        χ (π y) x * (if g y = true then (-1 : ℤ) else 1)
          * χ a x * χ b y)
      = ∑ y : Fin m → Bool, (if g y = true then (-1 : ℤ) else 1)
          * χ b y * (∑ x : Fin m → Bool, χ (π y) x * χ a x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hgoal_eq : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
        (∏ i : Fin m, (if (π y) i = true ∧ x i = true then (-1 : ℤ) else 1))
          * (if g y = true then (-1 : ℤ) else 1)
          * (∏ i : Fin m, (if a i = true ∧ x i = true then (-1 : ℤ) else 1))
          * (∏ i : Fin m, (if b i = true ∧ y i = true then (-1 : ℤ) else 1)))
      = (if g (π.symm a) = true then (-1 : ℤ) else 1)
          * χ b (π.symm a) * (2 : ℤ) ^ m := by
    rw [show (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
          (∏ i : Fin m, (if (π y) i = true ∧ x i = true then (-1 : ℤ) else 1))
            * (if g y = true then (-1 : ℤ) else 1)
            * (∏ i : Fin m, (if a i = true ∧ x i = true then (-1 : ℤ) else 1))
            * (∏ i : Fin m, (if b i = true ∧ y i = true then (-1 : ℤ) else 1)))
        = ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
            χ (π y) x * (if g y = true then (-1 : ℤ) else 1)
              * χ a x * χ b y from rfl]
    rw [hswap]
    rw [Finset.sum_eq_single (π.symm a)]
    · rw [horth (π (π.symm a))]
      simp
    · intro y _ hy
      rw [horth (π y)]
      have hne : π y ≠ a := by
        intro h
        apply hy
        have : y = π.symm a := by
          rw [← h]
          simp
        exact this
      rw [if_neg hne]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hgoal_eq]
  have hsign : |(if g (π.symm a) = true then (-1 : ℤ) else 1)| = 1 := by
    by_cases h : g (π.symm a) = true <;> simp [h]
  rw [abs_mul, abs_mul, hsign, hχabs]
  simp [abs_pow]
