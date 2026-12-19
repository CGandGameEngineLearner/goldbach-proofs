import Mathlib

theorem Conjectures.Goldbach.EulerSubproduct :
    ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Finset.range m → (1/2:ℝ) ≤ Finset.prod A (fun j => 1-1/((j:ℝ)+2)^2) := by
  intro m A hA
  have hpos : ∀ j : ℕ, 0 < ((j:ℝ)+2)^2 := by intro j; positivity
  have hge : ∀ j : ℕ, (1:ℝ) ≤ ((j:ℝ)+2)^2 := by
    intro j
    have h0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    nlinarith [sq_nonneg ((j:ℝ)+2)]
  have hnonneg : ∀ j : ℕ, 0 ≤ 1 - 1/((j:ℝ)+2)^2 := by
    intro j
    have h1 : 1/((j:ℝ)+2)^2 ≤ 1 := by
      rw [div_le_one (hpos j)]
      exact hge j
    linarith
  have hle1 : ∀ j : ℕ, 1 - 1/((j:ℝ)+2)^2 ≤ 1 := by
    intro j
    have h1 : 0 ≤ 1/((j:ℝ)+2)^2 := by positivity
    linarith
  have hstep : ∀ n : ℕ, ((n:ℝ)+2)/(2*((n:ℝ)+1)) * (1 - 1/(((n:ℝ)+2)^2)) = ((n:ℝ)+3)/(2*((n:ℝ)+2)) := by
    intro n
    have h1 : ((n:ℝ) + 2) ≠ 0 := by positivity
    have h2 : (2*((n:ℝ)+1)) ≠ 0 := by positivity
    field_simp
    ring
  have hT : ∀ m : ℕ, Finset.prod (Finset.range m)
      (fun j => 1-1/((j:ℝ)+2)^2) = ((m:ℝ)+2)/(2*((m:ℝ)+1)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      rw [hstep n]
      ring
  have hTge : (1/2:ℝ) ≤ ((m:ℝ)+2)/(2*((m:ℝ)+1)) := by
    have h2 : (0:ℝ) < 2*((m:ℝ)+1) := by positivity
    rw [le_div_iff₀ h2]
    ring_nf
    linarith
  have hsplit : Finset.prod (Finset.range m) (fun j => 1-1/((j:ℝ)+2)^2)
      = Finset.prod (Finset.range m \ A) (fun j => 1-1/((j:ℝ)+2)^2)
        * Finset.prod A (fun j => 1-1/((j:ℝ)+2)^2) := by
    rw [Finset.prod_sdiff hA]
  have hmain : (1/2:ℝ) ≤ Finset.prod (Finset.range m) (fun j => 1-1/((j:ℝ)+2)^2) := by
    rw [hT m]; exact hTge
  set D := Finset.range m \ A with hD
  have hD1 : Finset.prod D (fun j => 1-1/((j:ℝ)+2)^2) ≤ 1 := by
    classical
    induction D using Finset.induction with
    | empty => norm_num
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ 1 - 1/((a:ℝ)+2)^2 := hnonneg a
      have ha1 : 1 - 1/((a:ℝ)+2)^2 ≤ 1 := hle1 a
      have hs0 : 0 ≤ Finset.prod s (fun j => 1-1/((j:ℝ)+2)^2) :=
        Finset.prod_nonneg (fun x hx => hnonneg x)
      nlinarith
  have hD0 : 0 ≤ Finset.prod D (fun j => 1-1/((j:ℝ)+2)^2) :=
    Finset.prod_nonneg (fun x hx => hnonneg x)
  have hDP : (1/2:ℝ) ≤ Finset.prod D (fun j => 1-1/((j:ℝ)+2)^2)
      * Finset.prod A (fun j => 1-1/((j:ℝ)+2)^2) := by
    rw [← hsplit]; exact hmain
  have hP0 : 0 ≤ Finset.prod A (fun j => 1-1/((j:ℝ)+2)^2) :=
    Finset.prod_nonneg (fun x hx => hnonneg x)
  nlinarith [hDP, hD1, hD0, hP0]
