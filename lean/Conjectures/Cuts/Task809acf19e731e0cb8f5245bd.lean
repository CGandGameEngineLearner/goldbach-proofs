import Mathlib

private lemma inv_of_mem {n d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d := by
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hq : n / d * d = n := Nat.div_mul_cancel hdvd
  have hqd : n / d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hq
    exact hn hq.symm
  calc n / (n / d) = (n / d * d) / (n / d) := by rw [hq]
    _ = (d * (n / d)) / (n / d) := by rw [mul_comm]
    _ = d := Nat.mul_div_cancel d (Nat.pos_of_ne_zero hqd)

private lemma quot_mem {n d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), Nat.ne_zero_of_mem_divisors hd⟩

theorem Conjectures.Cuts.Task809acf19e731e0cb8f5245bd :
    ∀ (x1 : ℕ), ∑ x2 ∈ x1.divisors with Nat.Prime x2 ∧ Nat.Prime (x1 / x2) ∧ x2 ≠ x1 / x2, Real.log ↑x2 * Real.log ↑(x1 / x2) = (2 : ℝ) * ∑ x2 ∈ x1.divisors with Nat.Prime x2 ∧ Nat.Prime (x1 / x2) ∧ x2 < x1 / x2, Real.log ↑x2 * Real.log ↑(x1 / x2) := by
  intro x1
  classical
  let g : ℕ → ℝ := fun d => Real.log (d : ℝ) * Real.log ((x1 / d : ℕ) : ℝ)
  let A : Finset ℕ := x1.divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (x1 / d) ∧ d < x1 / d)
  let B : Finset ℕ := x1.divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (x1 / d) ∧ x1 / d < d)
  let F : Finset ℕ := x1.divisors.filter (fun d => Nat.Prime d ∧ Nat.Prime (x1 / d) ∧ d ≠ x1 / d)
  have hsym : ∀ d ∈ x1.divisors, g (x1 / d) = g d := by
    intro d hd
    have hinv := inv_of_mem hd
    simp only [g, hinv, mul_comm]
  have hBA : B.image (fun d => x1 / d) = A := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, A, B]
    constructor
    · rintro ⟨d, ⟨hd, hp1, hp2, hlt⟩, heq⟩
      rw [← heq]
      refine ⟨quot_mem hd, hp2, ?_, ?_⟩
      · rw [inv_of_mem hd]; exact hp1
      · rw [inv_of_mem hd]; exact hlt
    · rintro ⟨he, hp1, hp2, hlt⟩
      refine ⟨x1 / e, ⟨quot_mem he, hp2, ?_, ?_⟩, ?_⟩
      · rw [inv_of_mem he]; exact hp1
      · rw [inv_of_mem he]; exact hlt
      · rw [inv_of_mem he]
  have hinj : Set.InjOn (fun d => x1 / d) (B : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a ∈ x1.divisors := (Finset.mem_filter.mp ha).1
    have hb' : b ∈ x1.divisors := (Finset.mem_filter.mp hb).1
    have hab' : x1 / a = x1 / b := hab
    calc a = x1 / (x1 / a) := (inv_of_mem ha').symm
      _ = x1 / (x1 / b) := by rw [hab']
      _ = b := inv_of_mem hb'
  have hsumB : (∑ d ∈ B, g d) = ∑ d ∈ A, g d := by
    rw [← hBA, Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun d hd => (hsym d (Finset.mem_filter.mp hd).1).symm)
  have hFA : F.filter (fun d => d < x1 / d) = A := by
    ext d
    simp only [Finset.mem_filter, F, A]
    constructor
    · rintro ⟨⟨hd, hp1, hp2, hne⟩, hlt⟩
      exact ⟨hd, hp1, hp2, hlt⟩
    · rintro ⟨hd, hp1, hp2, hlt⟩
      exact ⟨⟨hd, hp1, hp2, by omega⟩, hlt⟩
  have hFB : F.filter (fun d => ¬ d < x1 / d) = B := by
    ext d
    simp only [Finset.mem_filter, F, B]
    constructor
    · rintro ⟨⟨hd, hp1, hp2, hne⟩, hnlt⟩
      exact ⟨hd, hp1, hp2, by omega⟩
    · rintro ⟨hd, hp1, hp2, hlt⟩
      exact ⟨⟨hd, hp1, hp2, by omega⟩, by omega⟩
  have hsplit : (∑ d ∈ F, g d) = (∑ d ∈ A, g d) + ∑ d ∈ B, g d := by
    have h := Finset.sum_filter_add_sum_filter_not (s := F) (p := fun d => d < x1 / d) (f := g)
    rw [hFA, hFB] at h
    linarith
  change (∑ d ∈ F, g d) = 2 * ∑ d ∈ A, g d
  rw [hsplit, hsumB]
  ring
