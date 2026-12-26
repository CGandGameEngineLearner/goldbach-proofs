import Mathlib

theorem Conjectures.MolsTen.LoomisWhitneyThreeDimensional : ∀ (α β γ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] (A : Finset (α × β × γ)), A.card ^ 2 ≤ (A.image (fun p => (p.1, p.2.1))).card * (A.image (fun p => (p.1, p.2.2))).card * (A.image (fun p => (p.2.1, p.2.2))).card := by
  intro α β γ _ _ _ A
  classical
  set Pxy := A.image (fun p => (p.1, p.2.1)) with hPxy
  set Pxz := A.image (fun p => (p.1, p.2.2)) with hPxz
  set Pyz := A.image (fun p => (p.2.1, p.2.2)) with hPyz
  set r : α × β → ℕ := fun q => (A.filter (fun p => (p.1, p.2.1) = q)).card with hr
  have hsumr : ∑ q ∈ Pxy, r q = A.card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := A) (t := Pxy)
      (f := fun p : α × β × γ => (p.1, p.2.1))
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [← h]
  have hsumsq : ∑ q ∈ Pxy, r q ^ 2 ≤ Pxz.card * Pyz.card := by
    have hsigma : ((Pxy.sigma fun q =>
        (A.filter (fun p => (p.1, p.2.1) = q)) ×ˢ
          (A.filter (fun p => (p.1, p.2.1) = q)))).card =
        ∑ q ∈ Pxy, r q ^ 2 := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.card_product, ← pow_two]
    have hle : ((Pxy.sigma fun q =>
        (A.filter (fun p => (p.1, p.2.1) = q)) ×ˢ
          (A.filter (fun p => (p.1, p.2.1) = q)))).card ≤
        (Pxz ×ˢ Pyz).card := by
      apply Finset.card_le_card_of_injOn
        (fun x => ((x.2.1.1, x.2.1.2.2), (x.2.2.2.1, x.2.2.2.2)))
      · intro x hx
        obtain ⟨q, ⟨p, p'⟩⟩ := x
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx
        obtain ⟨-, ⟨hp, -⟩, ⟨hp', -⟩⟩ := hx
        simp only [Finset.mem_coe, Finset.mem_product]
        constructor
        · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
        · exact Finset.mem_image.mpr ⟨p', hp', rfl⟩
      · intro x hx y hy hxy
        obtain ⟨q, ⟨⟨a, b, c⟩, ⟨a2, b2, c2⟩⟩⟩ := x
        obtain ⟨q', ⟨⟨a', b', c'⟩, ⟨a2', b2', c2'⟩⟩⟩ := y
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx hy
        obtain ⟨-, ⟨-, h1⟩, ⟨-, h2⟩⟩ := hx
        obtain ⟨-, ⟨-, h3⟩, ⟨-, h4⟩⟩ := hy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨⟨ha, hc⟩, hb2, hc2⟩ := hxy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h2.trans h1.symm)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h4.trans h3.symm)
        subst h1
        subst h3
        subst ha
        subst hc
        subst hb2
        subst hc2
        rfl
    rw [Finset.card_product] at hle
    omega
  have hcauchy : (∑ q ∈ Pxy, (r q : ℝ)) ^ 2 ≤
      Pxy.card * ∑ q ∈ Pxy, (r q : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Pxy (fun _ => (1 : ℝ)) (fun q => (r q : ℝ))
    simpa using h
  have hreal : (A.card : ℝ) ^ 2 ≤ Pxy.card * (Pxz.card * Pyz.card) := by
    have h1 : (∑ q ∈ Pxy, (r q : ℝ)) = A.card := by
      rw [← Nat.cast_sum, hsumr]
    have h2 : ∑ q ∈ Pxy, (r q : ℝ) ^ 2 ≤ Pxz.card * Pyz.card := by
      have hcast : ((∑ q ∈ Pxy, r q ^ 2 : ℕ) : ℝ) ≤ ((Pxz.card * Pyz.card : ℕ) : ℝ) := by
        exact_mod_cast hsumsq
      push_cast at hcast
      convert hcast using 2
    calc (A.card : ℝ) ^ 2 = (∑ q ∈ Pxy, (r q : ℝ)) ^ 2 := by rw [h1]
      _ ≤ Pxy.card * ∑ q ∈ Pxy, (r q : ℝ) ^ 2 := hcauchy
      _ ≤ Pxy.card * (Pxz.card * Pyz.card) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hcast : ((A.card ^ 2 : ℕ) : ℝ) ≤
      ((Pxy.card * Pxz.card * Pyz.card : ℕ) : ℝ) := by
    push_cast
    push_cast at hreal
    linarith [hreal]
  exact_mod_cast hcast
