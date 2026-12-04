import Mathlib

theorem Conjectures.Cuts.Refute8eeeb48531990856b8b85297 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := Nat.sqrt; have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => {x8 ∈ x1 x6 | x8.Coprime x6 ∧ (x8 * (x6 - x8)).minFac = x7}.card; ∀ (x7 : ℕ), (64 : ℕ) ≤ x7 → ∀ (x9 : ℕ), x7 ≤ x9 → Even x9 → ∑ x12 ∈ x2 (x5 x9) with x4 x9 < x12, Max.max (0 : ℝ) ((↑(x6 x9 x12) : ℝ) - (x3 x9 (x12 - (1 : ℕ)) - x3 x9 x12)) ≤ (9 / 20 : ℝ) * x3 x9 (x5 x9)) := by
  intro h
  have bad := h 64 (by decide) 86 (by decide) ⟨43, rfl⟩
  let ps : ℕ → Finset ℕ := fun k => (Finset.Icc 2 k).filter Nat.Prime
  let hits : ℕ → ℕ := fun p => ((Finset.Icc ((86+2)/3) (2*86/3)).filter
    (fun x : ℕ => x.Coprime 86 ∧ (x*(86-x)).minFac = p)).card
  let v : ℕ → ℝ := fun k => (((Finset.Icc ((86+2)/3) (2*86/3) : Finset ℕ).card : ℝ) *
    (Nat.totient 86 : ℝ) / 86) * ∏ p ∈ (ps k).filter (fun p => ¬ p ∣ 86), (1 - 2/(p:ℝ))
  change (∑ p ∈ (ps (Nat.sqrt 86)).filter (fun p => ⌊(86:ℝ)^(1/3:ℝ)⌋₊ < p),
    max 0 ((hits p : ℝ) - (v (p-1) - v p))) ≤ 9/20 * v (Nat.sqrt 86) at bad
  have hfloor : ⌊(86:ℝ)^(1/3:ℝ)⌋₊ = 4 := by
    apply (Nat.floor_eq_iff' (by decide)).2
    constructor
    · rw [one_div]
      apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2
      norm_num
    · rw [one_div]
      apply (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2
      norm_num
  rw [hfloor, show Nat.sqrt 86 = 9 by norm_num,
    show (ps 9).filter (fun p => 4 < p) = {5,7} by decide] at bad
  have hI : Finset.Icc ((86+2)/3) (2*86/3) = ({29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57} : Finset ℕ) := by decide
  have hh5 : hits 5 = 2 := by norm_num [hits, hI, Finset.filter_insert, Nat.Coprime]
  have hh7 : hits 7 = 2 := by norm_num [hits, hI, Finset.filter_insert, Nat.Coprime]
  have card : (Finset.Icc ((86+2)/3) (2*86/3) : Finset ℕ).card = 29 := by decide
  have phi : Nat.totient 86 = 42 := by decide
  have p4 : (ps 4).filter (fun p => ¬p ∣ 86) = {3} := by decide
  have p5 : (ps 5).filter (fun p => ¬p ∣ 86) = {3,5} := by decide
  have p6 : (ps 6).filter (fun p => ¬p ∣ 86) = {3,5} := by decide
  have p7 : (ps 7).filter (fun p => ¬p ∣ 86) = {3,5,7} := by decide
  have p9 : (ps 9).filter (fun p => ¬p ∣ 86) = {3,5,7} := by decide
  norm_num [Finset.sum_insert, hh5, hh7, v, card, phi, p4, p5, p6, p7, p9, max_def] at bad
