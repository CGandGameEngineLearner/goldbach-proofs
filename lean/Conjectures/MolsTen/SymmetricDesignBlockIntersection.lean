import Mathlib

theorem Conjectures.MolsTen.SymmetricDesignBlockIntersection : ∀ (v k lam b : ℕ) (B : Fin b → Finset (Fin v)), b = v → (∀ i : Fin b, (B i).card = k) → (∀ x : Fin v, (Finset.univ.filter (fun i => x ∈ B i)).card = k) → (∀ x y : Fin v, x ≠ y → (Finset.univ.filter (fun i => x ∈ B i ∧ y ∈ B i)).card = lam) → lam * (v - 1) = k * (k - 1) → ∀ i j : Fin b, i ≠ j → (B i ∩ B j).card = lam := by
  intro v k lam b B hb hcard hrep hpair hparam i j hij
  classical
  -- Fix block j; show every other block meets it in lam points by second moment.
  set ind : Fin b → Fin v → ℤ :=
    fun i x => if x ∈ B i then 1 else 0 with hind
  set X : Fin b → ℤ := fun i => ((B i ∩ B j).card : ℤ) with hXdef
  have hsum_ind : ∀ i : Fin b, ∑ x : Fin v, ind i x = k := by
    intro i
    rw [hind]
    simp only []
    rw [Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun x => x ∈ B i) = B i := by
      ext x; simp
    rw [hfilter, hcard i]
  have hX : ∀ i : Fin b, X i = ∑ x : Fin v, ind i x * ind j x := by
    intro i
    rw [hXdef]
    simp only []
    have hcong : ∀ x : Fin v, ind i x * ind j x
        = if x ∈ B i ∩ B j then (1 : ℤ) else 0 := by
      intro x
      rw [hind]
      simp only []
      by_cases h1 : x ∈ B i <;> by_cases h2 : x ∈ B j <;>
        simp [h1, h2, Finset.mem_inter]
    rw [Finset.sum_congr rfl (fun x _ => hcong x), Finset.sum_boole]
    have hfilter : Finset.univ.filter (fun x => x ∈ B i ∩ B j) = B i ∩ B j := by
      ext x
      simp
    rw [hfilter]
  have hcount : ∀ x y : Fin v,
      ∑ i : Fin b, ind i x * ind i y = if x = y then (k : ℤ) else lam := by
    intro x y
    have hcong : ∀ i : Fin b, ind i x * ind i y
        = if x ∈ B i ∧ y ∈ B i then (1 : ℤ) else 0 := by
      intro i
      rw [hind]
      simp only []
      by_cases h1 : x ∈ B i <;> by_cases h2 : y ∈ B i <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun i _ => hcong i), Finset.sum_boole]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hfilter : Finset.univ.filter (fun i => x ∈ B i ∧ x ∈ B i)
          = Finset.univ.filter (fun i => x ∈ B i) := by
        ext i; simp
      rw [hfilter, hrep x]
    · rw [if_neg hxy, hpair x y hxy]
  have hfirst : ∑ i : Fin b, X i = (k : ℤ) * k := by
    rw [Finset.sum_congr rfl (fun i _ => hX i), Finset.sum_comm]
    have hinner : ∀ x : Fin v,
        ∑ i : Fin b, ind i x * ind j x = k * ind j x := by
      intro x
      rw [← Finset.sum_mul]
      have h := hcount x x
      rw [if_pos rfl] at h
      have hsq : ∀ i : Fin b, ind i x * ind i x = ind i x := by
        intro i
        rw [hind]
        simp only []
        by_cases h1 : x ∈ B i <;> simp [h1]
      rw [Finset.sum_congr rfl (fun i _ => hsq i)] at h
      rw [h]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum,
      hsum_ind j]
  have hsecond : ∑ i : Fin b, (X i) ^ 2 = lam * k * (k - 1) + k ^ 2 := by
    have hexp : ∀ i : Fin b, (X i) ^ 2
        = ∑ x : Fin v, ∑ y : Fin v, ind j x * ind j y * (ind i x * ind i y) := by
      intro i
      rw [hX i, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [Finset.sum_congr rfl (fun i _ => hexp i)]
    rw [Finset.sum_comm]
    have hswap : ∀ x : Fin v,
        ∑ i : Fin b, ∑ y : Fin v, ind j x * ind j y * (ind i x * ind i y)
          = ∑ y : Fin v, ∑ i : Fin b, ind j x * ind j y * (ind i x * ind i y) := by
      intro x
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl (fun x _ => hswap x)]
    have hinner : ∀ x y : Fin v,
        ∑ i : Fin b, ind j x * ind j y * (ind i x * ind i y)
          = ind j x * ind j y * (if x = y then (k : ℤ) else lam) := by
      intro x y
      rw [← Finset.mul_sum, hcount x y]
    have hcong2 : ∀ x : Fin v,
        ∑ y : Fin v, ∑ i : Fin b, ind j x * ind j y * (ind i x * ind i y)
          = ∑ y : Fin v, ind j x * ind j y * (if x = y then (k : ℤ) else lam) := by
      intro x
      apply Finset.sum_congr rfl
      intro y _
      exact hinner x y
    rw [Finset.sum_congr rfl (fun x _ => hcong2 x)]
    have hterm : ∀ x y : Fin v,
        ind j x * ind j y * (if x = y then (k : ℤ) else lam)
          = lam * (ind j x * ind j y)
            + if x = y then ((k : ℤ) - lam) * ind j x else 0 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        rw [hind]
        simp only []
        by_cases h1 : x ∈ B j <;> simp [h1] <;> ring
      · simp [hxy]
        ring
    have hcong3 : ∀ x : Fin v,
        ∑ y : Fin v, ind j x * ind j y * (if x = y then (k : ℤ) else lam)
          = ∑ y : Fin v, (lam * (ind j x * ind j y)
              + if x = y then ((k : ℤ) - lam) * ind j x else 0) := by
      intro x
      apply Finset.sum_congr rfl
      intro y _
      exact hterm x y
    rw [Finset.sum_congr rfl (fun x _ => hcong3 x)]
    have hsplit : ∀ x : Fin v,
        ∑ y : Fin v, (lam * (ind j x * ind j y)
            + if x = y then ((k : ℤ) - lam) * ind j x else 0)
          = (∑ y : Fin v, lam * (ind j x * ind j y))
            + ((k : ℤ) - lam) * ind j x := by
      intro x
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ x
        (fun _ => ((k : ℤ) - lam) * ind j x)]
      simp
    rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib]
    have hpart1 : ∑ x : Fin v, ∑ y : Fin v, lam * (ind j x * ind j y)
        = lam * k * k := by
      have h1 : ∀ x : Fin v, ∑ y : Fin v, lam * (ind j x * ind j y)
          = lam * ind j x * k := by
        intro x
        have heq : ∑ y : Fin v, lam * (ind j x * ind j y)
            = (lam * ind j x) * ∑ y : Fin v, ind j y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
        rw [heq, hsum_ind j]
      rw [Finset.sum_congr rfl (fun x _ => h1 x)]
      have heq2 : ∑ x : Fin v, lam * ind j x * k
          = (lam * k) * ∑ x : Fin v, ind j x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [heq2, hsum_ind j]
    have hpart2 : ∑ x : Fin v, ((k : ℤ) - lam) * ind j x
        = (k - lam) * k := by
      rw [← Finset.mul_sum, hsum_ind j]
    rw [hpart1, hpart2]
    ring
  have hvar : ∑ i' : Fin b, (X i' - lam) ^ 2 = ((k : ℤ) - lam) ^ 2 := by
    have hexp : ∀ i' : Fin b, (X i' - lam) ^ 2
        = (X i') ^ 2 - 2 * lam * X i' + lam ^ 2 := by
      intro i'; ring
    rw [Finset.sum_congr rfl (fun i' _ => hexp i'),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hsecond,
      ← Finset.mul_sum, hfirst]
    have hconst : ∑ _i' : Fin b, (lam : ℤ) ^ 2 = b * lam ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, hb]
    have hparam' : (lam : ℤ) * (v - 1) = k * (k - 1) := by
      by_cases hv : v = 0
      · subst hv
        rw [hb] at i
        exact absurd i.2 (by simp)
      · have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr hv
        have hcast : ((lam * (v - 1) : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by
          rw [hparam]
        rw [Nat.cast_mul, Nat.cast_sub hv1, Nat.cast_one] at hcast
        have hkcast : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
        rw [hkcast] at hcast
        exact hcast
    nlinarith [hparam']
  have hXj : X j = k := by
    rw [hXdef]
    simp only []
    rw [Finset.inter_self, hcard j]
  have herase : ∑ i' ∈ Finset.univ.erase j, (X i' - lam) ^ 2 = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i' => (X i' - lam) ^ 2) (Finset.mem_univ j)
    rw [hvar, hXj] at hsplit
    linarith
  have hterm0 : (X i - lam) ^ 2 = 0 := by
    have hnonneg : ∀ i' ∈ Finset.univ.erase j, 0 ≤ (X i' - lam) ^ 2 := by
      intro i' _
      positivity
    have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase
    apply h
    rw [Finset.mem_erase]
    exact ⟨hij, Finset.mem_univ i⟩
  have hXi : X i = lam := by
    have h : X i - lam = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hterm0
    linarith
  rw [hXdef] at hXi
  simp only [] at hXi
  exact_mod_cast hXi
