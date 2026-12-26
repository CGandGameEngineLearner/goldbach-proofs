import Mathlib

theorem Conjectures.MolsTen.AdditiveEnergyLowerBound : ∀ A : Finset ℤ, A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card * ((A ×ˢ A ×ˢ A ×ˢ A).filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card := by
  intro A
  set S := (A ×ˢ A).image (fun p => p.1 + p.2) with hS
  set E := (A ×ˢ A ×ˢ A ×ˢ A).filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2) with hE
  set r : ℤ → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card with hr
  have hsumr : ∑ s ∈ S, r s = A.card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := A ×ˢ A) (t := S)
      (f := fun p : ℤ × ℤ => p.1 + p.2)
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [Finset.card_product, ← pow_two] at h
    rw [← h]
  have hsumsq : ∑ s ∈ S, r s ^ 2 = E.card := by
    have hsigma : ((S.sigma fun s =>
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)))).card =
        ∑ s ∈ S, r s ^ 2 := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.card_product, ← pow_two]
    rw [← hsigma]
    apply Finset.card_nbij'
      (fun x : Σ _s : ℤ, (ℤ × ℤ) × (ℤ × ℤ) => (x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2))
      (fun q : ℤ × ℤ × ℤ × ℤ =>
        (⟨q.1 + q.2.1, (q.1, q.2.1), (q.2.2.1, q.2.2.2)⟩ :
          Σ _s : ℤ, (ℤ × ℤ) × (ℤ × ℤ)))
    · intro x hx
      obtain ⟨s, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩ := x
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx
      obtain ⟨-, ⟨⟨ha, hb⟩, hab⟩, ⟨⟨hc, hd⟩, hcd⟩⟩ := hx
      simp only [hE, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb, hc, hd⟩, by rw [hab, hcd]⟩
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [hE, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨ha, hb, hc, hd⟩, habcd⟩ := hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter]
      refine ⟨?_, ⟨⟨ha, hb⟩, trivial⟩, ⟨⟨hc, hd⟩, habcd.symm⟩⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro x hx
      obtain ⟨s, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩ := x
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hx
      obtain ⟨-, ⟨-, hab⟩, -⟩ := hx
      simp [hab]
    · intro q _
      obtain ⟨a, b, c, d⟩ := q
      rfl
  have hcauchy : (∑ s ∈ S, (r s : ℝ)) ^ 2 ≤ S.card * ∑ s ∈ S, (r s : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (r s : ℝ))
    simpa using h
  have hreal : (A.card : ℝ) ^ 4 ≤ S.card * E.card := by
    have h1 : (∑ s ∈ S, (r s : ℝ)) = (A.card : ℝ) ^ 2 := by
      rw [← Nat.cast_sum, hsumr]
      push_cast
      ring
    have h2 : ∑ s ∈ S, (r s : ℝ) ^ 2 = E.card := by
      have hcast : ((∑ s ∈ S, r s ^ 2 : ℕ) : ℝ) = (E.card : ℝ) := by
        rw [hsumsq]
      push_cast at hcast
      convert hcast using 1
    calc (A.card : ℝ) ^ 4 = ((A.card : ℝ) ^ 2) ^ 2 := by ring
      _ = (∑ s ∈ S, (r s : ℝ)) ^ 2 := by rw [h1]
      _ ≤ S.card * ∑ s ∈ S, (r s : ℝ) ^ 2 := hcauchy
      _ = S.card * E.card := by rw [h2]
  have hcast : ((A.card ^ 4 : ℕ) : ℝ) ≤ ((S.card * E.card : ℕ) : ℝ) := by
    push_cast
    push_cast at hreal
    linarith [hreal]
  exact_mod_cast hcast
