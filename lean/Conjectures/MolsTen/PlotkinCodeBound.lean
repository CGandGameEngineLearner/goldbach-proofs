import Mathlib

theorem Conjectures.MolsTen.PlotkinCodeBound : ∀ (n : ℕ) (C : Finset (Fin n → Bool)) (d : ℕ), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card) → (C.card : ℤ) * (2 * d - n) ≤ 2 * d := by
  intro n C d hd
  classical
  set M := C.card with hM
  by_cases hM0 : M = 0
  · simp [hM0]
  -- S = sum over ordered pairs of Hamming distance
  set S : ℤ := ∑ x ∈ C, ∑ y ∈ C,
    ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) with hS
  -- lower bound: each row contributes at least (M-1) * d
  have hlower : (M : ℤ) * (M - 1) * d ≤ S := by
    rw [hS]
    have hrow : ∀ x ∈ C, ((M : ℤ) - 1) * d ≤
        ∑ y ∈ C, ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) := by
      intro x hx
      have hsplit := Finset.add_sum_erase C
        (fun y => ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ)) hx
      have hxx : (Finset.univ.filter (fun i => x i ≠ x i)).card = 0 := by
        simp
      rw [hxx] at hsplit
      simp only [Nat.cast_zero, zero_add] at hsplit
      rw [← hsplit]
      have hcard : (C.erase x).card = M - 1 := by
        rw [Finset.card_erase_of_mem hx, hM]
      have hge : ∑ _y ∈ C.erase x, (d : ℤ) ≤
          ∑ y ∈ C.erase x,
            ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [Finset.mem_erase] at hy
        exact_mod_cast hd x hx y hy.2 (Ne.symm hy.1)
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hge
      have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      have hcast : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
        rw [Nat.cast_sub hMpos, Nat.cast_one]
      rw [hcast] at hge
      exact hge
    calc (M : ℤ) * (M - 1) * d
        = ∑ _x ∈ C, ((M : ℤ) - 1) * d := by
          rw [Finset.sum_const, hM, nsmul_eq_mul]
          ring
      _ ≤ ∑ x ∈ C, ∑ y ∈ C,
            ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ) :=
          Finset.sum_le_sum hrow
  -- upper bound: per coordinate at most M^2 / 2 differing ordered pairs
  have hupper : 2 * S ≤ n * (M : ℤ) ^ 2 := by
    have hcoord : ∀ i : Fin n,
        ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℤ) else 0)
          = 2 * (C.filter (fun x => x i = true)).card *
              (C.filter (fun x => ¬ x i = true)).card := by
      intro i
      set A := C.filter (fun x => x i = true) with hA
      set B := C.filter (fun x => ¬ x i = true) with hB
      have hinner : ∀ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℤ) else 0)
          = if x i = true then (B.card : ℤ) else (A.card : ℤ) := by
        intro x _
        by_cases hx : x i = true
        · rw [if_pos hx]
          rw [← Finset.sum_filter]
          have : C.filter (fun y => x i ≠ y i) = B := by
            ext y
            simp only [Finset.mem_filter, hB]
            constructor
            · rintro ⟨hyC, hne⟩
              refine ⟨hyC, ?_⟩
              intro hytrue
              exact hne (by rw [hx, hytrue])
            · rintro ⟨hyC, hynot⟩
              refine ⟨hyC, ?_⟩
              rw [hx]
              exact fun h => hynot h.symm
          rw [this]
          simp
        · rw [if_neg hx]
          rw [← Finset.sum_filter]
          have : C.filter (fun y => x i ≠ y i) = A := by
            ext y
            simp only [Finset.mem_filter, hA]
            constructor
            · rintro ⟨hyC, hne⟩
              refine ⟨hyC, ?_⟩
              cases hyi : y i with
              | false =>
                exfalso
                apply hne
                cases hxi : x i with
                | false => rw [hyi]
                | true => exact absurd hxi hx
              | true => rfl
            · rintro ⟨hyC, hytrue⟩
              refine ⟨hyC, ?_⟩
              rw [hytrue]
              exact hx
          rw [this]
          simp
      rw [Finset.sum_congr rfl hinner]
      rw [← Finset.sum_filter_add_sum_filter_not C (fun x => x i = true)
        (fun x => if x i = true then (B.card : ℤ) else (A.card : ℤ))]
      have hA' : ∑ x ∈ A, (if x i = true then (B.card : ℤ) else (A.card : ℤ))
          = A.card * B.card := by
        rw [Finset.sum_congr rfl (g := fun _ => (B.card : ℤ))]
        · simp [Finset.sum_const, nsmul_eq_mul]
        · intro x hx
          rw [hA, Finset.mem_filter] at hx
          rw [if_pos hx.2]
      have hB' : ∑ x ∈ B, (if x i = true then (B.card : ℤ) else (A.card : ℤ))
          = B.card * A.card := by
        rw [Finset.sum_congr rfl (g := fun _ => (A.card : ℤ))]
        · simp [Finset.sum_const, nsmul_eq_mul]
        · intro x hx
          rw [hB, Finset.mem_filter] at hx
          rw [if_neg hx.2]
      rw [hA, hB] at hA' hB' ⊢
      rw [hA', hB']
      push_cast
      ring
    have hSeq : S = ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C,
        (if x i ≠ y i then (1 : ℤ) else 0) := by
      rw [hS]
      have hexpand : (∑ x ∈ C, ∑ y ∈ C,
            ((Finset.univ.filter (fun i => x i ≠ y i)).card : ℤ))
          = ∑ x ∈ C, ∑ y ∈ C, ∑ i : Fin n,
            (if x i ≠ y i then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : x i ≠ y i <;> simp [h]
      rw [hexpand]
      have hswap1 : (∑ x ∈ C, ∑ y ∈ C, ∑ i : Fin n,
            (if x i ≠ y i then (1 : ℤ) else 0))
          = ∑ x ∈ C, ∑ i : Fin n, ∑ y ∈ C,
            (if x i ≠ y i then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      rw [hswap1]
      exact Finset.sum_comm
    rw [hSeq]
    calc 2 * ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C,
            (if x i ≠ y i then (1 : ℤ) else 0)
        = ∑ i : Fin n, 2 * (∑ x ∈ C, ∑ y ∈ C,
            (if x i ≠ y i then (1 : ℤ) else 0)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _i : Fin n, (M : ℤ) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [hcoord i]
          set t := (C.filter (fun x => x i = true)).card with ht
          set s := (C.filter (fun x => ¬ x i = true)).card with hs
          have hts : t + s = M := by
            rw [ht, hs, hM, Finset.card_filter_add_card_filter_not]
          have hcast : (t : ℤ) + s = M := by exact_mod_cast hts
          nlinarith [sq_nonneg ((t : ℤ) - s)]
      _ = n * (M : ℤ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- combine and cancel M
  have hMpos : (0 : ℤ) < M := by
    exact_mod_cast Nat.pos_of_ne_zero hM0
  have key : (M : ℤ) * (M * (2 * d - n)) ≤ M * (2 * d) := by
    push_cast
    nlinarith [hlower, hupper]
  have := le_of_mul_le_mul_left key hMpos
  push_cast
  push_cast at this
  exact this
