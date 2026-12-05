module

public import Mathlib

/-!
# A finite grid certificate and the prime endpoint

This file counts all unordered triples of distinct collinear points. It proves
that the minimum for twelve points in the five-by-five grid is four triples,
verifies an explicit endpoint certificate, and classifies prime side lengths
admitting that endpoint. The endpoint necessity follows the observation of
hy-jaw in upstream Discussion #7150.
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7150
-/

@[expose] public section

namespace GridPrimeEndpoint

section AxisCounts

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def degreeRow (T : Finset (α × β)) (i : α) : ℕ :=
  (T.filter (fun p => p.1 = i)).card

def degreeCol (T : Finset (α × β)) (j : β) : ℕ :=
  (T.filter (fun p => p.2 = j)).card

def lineTriples (T : Finset (α × β)) : ℕ :=
  (∑ i : α, (degreeRow T i).choose 3) + ∑ j : β, (degreeCol T j).choose 3

omit [Fintype β] [DecidableEq β] in
@[simp] private theorem sum_degreeRow (T : Finset (α × β)) :
    ∑ i : α, degreeRow T i = T.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (by simp)

omit [Fintype α] [DecidableEq α] in
@[simp] private theorem sum_degreeCol (T : Finset (α × β)) :
    ∑ j : β, degreeCol T j = T.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (by simp)

private theorem six_mul_choose_three (d : ℕ) :
    6 * (d.choose 3 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
  by_cases hd : 2 ≤ d
  · have h₁ := Nat.choose_succ_right_eq d 2
    have h₂ := Nat.choose_succ_right_eq d 1
    have h₁' : (d.choose 3 : ℝ) * 3 = (d.choose 2 : ℝ) * ((d : ℝ) - 2) := by
      exact_mod_cast h₁
    have h₂' : (d.choose 2 : ℝ) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
      simpa only [Nat.reduceAdd, Nat.choose_one_right, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_ofNat, Nat.cast_one]
        using congrArg (fun x : ℕ => (x : ℝ)) h₂
    nlinarith [congrArg (fun x : ℝ => x * ((d : ℝ) - 2)) h₂']
  · interval_cases d <;> norm_num [Nat.choose]

private theorem choose_three_linear (d : ℕ) : (d : ℝ) - 2 ≤ (d.choose 3 : ℝ) := by
  have h := six_mul_choose_three d
  by_cases hd : 3 ≤ d
  · have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
    have hp : 0 ≤ ((d : ℝ) - 3) * ((d : ℝ) + 2) * ((d : ℝ) - 2) := by
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
    nlinarith
  · interval_cases d <;> norm_num [Nat.choose]

private theorem lineTriples_linear (T : Finset (α × β)) :
    2 * (T.card : ℝ) - 2 * (Fintype.card α : ℝ) - 2 * (Fintype.card β : ℝ) ≤
      (lineTriples T : ℝ) := by
  have rows := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => choose_three_linear (degreeRow T i))
  have cols := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => choose_three_linear (degreeCol T j))
  have hrows : (∑ i : α, (degreeRow T i : ℝ)) = (T.card : ℝ) := by exact_mod_cast sum_degreeRow T
  have hcols : (∑ j : β, (degreeCol T j : ℝ)) = (T.card : ℝ) := by exact_mod_cast sum_degreeCol T
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hrows, hcols] at rows cols
  simp only [lineTriples, Nat.cast_add, Nat.cast_sum]
  linarith

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
private theorem sum_choose_three_cubic (d : α → ℕ)
    (hd : 2 * (Fintype.card α : ℝ) ≤ ∑ i, (d i : ℝ)) :
    (∑ i, (d i : ℝ)) * ((∑ i, (d i : ℝ)) - Fintype.card α) *
        ((∑ i, (d i : ℝ)) - 2 * Fintype.card α) ≤
      6 * (Fintype.card α : ℝ) ^ 2 * ∑ i, (Nat.choose (d i) 3 : ℝ) := by
  classical
  by_cases hq : Fintype.card α = 0
  · let : IsEmpty α := Fintype.card_eq_zero_iff.mp hq
    simp
  let q : ℝ := Fintype.card α
  let m : ℝ := ∑ i, (d i : ℝ)
  let slope : ℝ := 3 * m ^ 2 - 6 * m * q + 2 * q ^ 2
  have hqpos : 0 < q := by dsimp [q]; exact_mod_cast (Nat.pos_of_ne_zero hq)
  have hd' : 2 * q ≤ m := hd
  -- Sum the tangent inequality for z(z−1)(z−2) at the mean degree m/q.
  have pointwise (i : α) :
      m * (m - q) * (m - 2 * q) + slope * (q * (d i : ℝ) - m) ≤
        6 * q ^ 3 * (Nat.choose (d i) 3 : ℝ) := by
    have hnonneg : 0 ≤ (q * (d i : ℝ) - m) ^ 2 *
        (q * (d i : ℝ) + 2 * m - 3 * q) := by
      apply mul_nonneg (sq_nonneg _)
      have hdegree : 0 ≤ q * (d i : ℝ) := mul_nonneg hqpos.le (Nat.cast_nonneg _)
      linarith
    have hformula := six_mul_choose_three (d i)
    have hscaled := congrArg (fun x : ℝ => q ^ 3 * x) hformula
    dsimp only [slope]
    nlinarith only [hnonneg, hscaled]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)
  have hsum : (∑ i : α, (q * (d i : ℝ) - m)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change q * m - q * m = 0
    ring
  rw [Finset.sum_add_distrib,
    ← Finset.mul_sum Finset.univ (fun i => q * (d i : ℝ) - m) slope,
    hsum, mul_zero, add_zero,
    ← Finset.mul_sum Finset.univ (fun i => (Nat.choose (d i) 3 : ℝ)) (6 * q ^ 3)] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  change q * (m * (m - q) * (m - 2 * q)) ≤
    6 * q ^ 3 * ∑ i, (Nat.choose (d i) 3 : ℝ) at hs
  change m * (m - q) * (m - 2 * q) ≤
    6 * q ^ 2 * ∑ i, (Nat.choose (d i) 3 : ℝ)
  apply (mul_le_mul_iff_right₀ hqpos).mp
  convert hs using 1
  ring

private theorem lineTriples_cubic (T : Finset (α × α))
    (hd : 2 * (Fintype.card α : ℝ) ≤ (T.card : ℝ)) :
    (T.card : ℝ) * ((T.card : ℝ) - Fintype.card α) *
        ((T.card : ℝ) - 2 * Fintype.card α) ≤
      3 * (Fintype.card α : ℝ) ^ 2 * (lineTriples T : ℝ) := by
  have hrows : (∑ i : α, (degreeRow T i : ℝ)) = (T.card : ℝ) := by
    exact_mod_cast sum_degreeRow T
  have hcols : (∑ i : α, (degreeCol T i : ℝ)) = (T.card : ℝ) := by
    exact_mod_cast sum_degreeCol T
  have rows := sum_choose_three_cubic (degreeRow T) (by simpa only [hrows] using hd)
  have cols := sum_choose_three_cubic (degreeCol T) (by simpa only [hcols] using hd)
  rw [hrows] at rows
  rw [hcols] at cols
  simp only [lineTriples, Nat.cast_add, Nat.cast_sum]
  nlinarith only [rows, cols]

end AxisCounts

section CollinearTriples

variable {q : ℕ}

/-- Integer grid points lie on one line with a nonzero integer normal. -/
def collinear (U : Finset (Fin q × Fin q)) : Prop :=
  ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ p ∈ U, a * (p.1.val : ℤ) + b * (p.2.val : ℤ) = c

/-- Each element is an unordered set of exactly three distinct collinear points. -/
noncomputable def collinearTriples (T : Finset (Fin q × Fin q)) :
    Finset (Finset (Fin q × Fin q)) := by
  classical
  exact (T.powersetCard 3).filter collinear

noncomputable def totalCollinearTriples (T : Finset (Fin q × Fin q)) : ℕ :=
  (collinearTriples T).card

@[simp] private theorem mem_collinearTriples (T U : Finset (Fin q × Fin q)) :
    U ∈ collinearTriples T ↔ U ⊆ T ∧ U.card = 3 ∧ collinear U := by
  classical
  simp only [collinearTriples, Finset.mem_filter, Finset.mem_powersetCard]
  tauto

def rowTriples (T : Finset (Fin q × Fin q)) : Finset (Finset (Fin q × Fin q)) :=
  Finset.univ.biUnion (fun i => (T.filter (fun p => p.1 = i)).powersetCard 3)

def colTriples (T : Finset (Fin q × Fin q)) : Finset (Finset (Fin q × Fin q)) :=
  Finset.univ.biUnion (fun j => (T.filter (fun p => p.2 = j)).powersetCard 3)

private theorem card_rowTriples (T : Finset (Fin q × Fin q)) :
    (rowTriples T).card = ∑ i : Fin q, (degreeRow T i).choose 3 := by
  have disjoint_rows : (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      (fun i => (T.filter (fun p => p.1 = i)).powersetCard 3) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro U hUi hUj
    obtain ⟨hUi, hcard⟩ := Finset.mem_powersetCard.mp hUi
    obtain ⟨hUj, _⟩ := Finset.mem_powersetCard.mp hUj
    have hnonempty : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hnonempty
    exact hij ((Finset.mem_filter.mp (hUi hp)).2.symm.trans
      (Finset.mem_filter.mp (hUj hp)).2)
  rw [rowTriples, Finset.card_biUnion disjoint_rows]
  simp only [Finset.card_powersetCard, degreeRow]

private theorem card_colTriples (T : Finset (Fin q × Fin q)) :
    (colTriples T).card = ∑ j : Fin q, (degreeCol T j).choose 3 := by
  have disjoint_cols : (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      (fun j => (T.filter (fun p => p.2 = j)).powersetCard 3) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro U hUi hUj
    obtain ⟨hUi, hcard⟩ := Finset.mem_powersetCard.mp hUi
    obtain ⟨hUj, _⟩ := Finset.mem_powersetCard.mp hUj
    have hnonempty : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hnonempty
    exact hij ((Finset.mem_filter.mp (hUi hp)).2.symm.trans
      (Finset.mem_filter.mp (hUj hp)).2)
  rw [colTriples, Finset.card_biUnion disjoint_cols]
  simp only [Finset.card_powersetCard, degreeCol]

private theorem rowTriples_disjoint_colTriples (T : Finset (Fin q × Fin q)) :
    Disjoint (rowTriples T) (colTriples T) := by
  apply Finset.disjoint_left.mpr
  intro U hrow hcol
  obtain ⟨i, _, hrow⟩ := Finset.mem_biUnion.mp hrow
  obtain ⟨j, _, hcol⟩ := Finset.mem_biUnion.mp hcol
  obtain ⟨hrow, hcard⟩ := Finset.mem_powersetCard.mp hrow
  obtain ⟨hcol, _⟩ := Finset.mem_powersetCard.mp hcol
  have hsingle : U ⊆ {(i, j)} := by
    intro p hp
    have hfst := (Finset.mem_filter.mp (hrow hp)).2
    have hsnd := (Finset.mem_filter.mp (hcol hp)).2
    simp only [Finset.mem_singleton]
    exact Prod.ext hfst hsnd
  have hle := Finset.card_le_card hsingle
  simp only [Finset.card_singleton] at hle
  omega

private theorem rowTriples_subset_collinearTriples (T : Finset (Fin q × Fin q)) :
    rowTriples T ⊆ collinearTriples T := by
  classical
  intro U hU
  obtain ⟨i, _, hU⟩ := Finset.mem_biUnion.mp hU
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, ?_⟩
  · exact hsub.trans (Finset.filter_subset _ _)
  · refine ⟨1, 0, (i.val : ℤ), Or.inl (by norm_num), ?_⟩
    intro p hp
    have hfst := (Finset.mem_filter.mp (hsub hp)).2
    simp [hfst]

private theorem colTriples_subset_collinearTriples (T : Finset (Fin q × Fin q)) :
    colTriples T ⊆ collinearTriples T := by
  classical
  intro U hU
  obtain ⟨j, _, hU⟩ := Finset.mem_biUnion.mp hU
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, ?_⟩
  · exact hsub.trans (Finset.filter_subset _ _)
  · refine ⟨0, 1, (j.val : ℤ), Or.inr (by norm_num), ?_⟩
    intro p hp
    have hsnd := (Finset.mem_filter.mp (hsub hp)).2
    simp [hsnd]

private theorem lineTriples_le_totalCollinearTriples (T : Finset (Fin q × Fin q)) :
    lineTriples T ≤ totalCollinearTriples T := by
  have hsub : rowTriples T ∪ colTriples T ⊆ collinearTriples T :=
    Finset.union_subset (rowTriples_subset_collinearTriples T)
      (colTriples_subset_collinearTriples T)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (rowTriples_disjoint_colTriples T),
    card_rowTriples, card_colTriples] at h
  exact h

end CollinearTriples

section EndpointInequalities

/-- At the extremal density both the sample size and the line cost are forced. -/
private theorem oversampling_endpoint_normalized
    (s e : ℝ) (size : (12 / 5 : ℝ) ≤ s)
    (budget : 27 * e * (8 / 5 : ℝ) ^ 2 ≤ 4 * s ^ 3)
    (line : 2 * (s - 2) ≤ e)
    (cubic : s * (s - 1) * (s - 2) ≤ 3 * e) :
    s = 12 / 5 ∧ e = 4 / 5 := by
  have spos : 0 < s := by linarith
  have cap : 432 * e ≤ 25 * s ^ 3 := by nlinarith only [budget]
  have s_lt_three : s < 3 := by
    by_contra hn
    have hthree : 3 ≤ s := le_of_not_gt hn
    have product : 0 ≤ s * (s - 3) * (7 * s - 6) :=
      mul_nonneg (mul_nonneg spos.le (sub_nonneg.mpr hthree)) (by linarith)
    have third : 2 * s ^ 3 ≤ 27 * e := by nlinarith only [cubic, product]
    nlinarith [pow_pos spos 3]
  have s_le : s ≤ 12 / 5 := by
    by_contra hn
    have hs : (12 / 5 : ℝ) < s := lt_of_not_ge hn
    have square : s ^ 2 < 9 := by nlinarith
    have quadratic : 0 < 720 - 60 * s - 25 * s ^ 2 := by linarith
    have product : 0 < (s - 12 / 5) * (720 - 60 * s - 25 * s ^ 2) :=
      mul_pos (sub_pos.mpr hs) quadratic
    nlinarith only [cap, line, product]
  have hs : s = 12 / 5 := le_antisymm s_le size
  refine ⟨hs, ?_⟩
  rw [hs] at budget line
  norm_num at budget line
  linarith

/-- The dimensional form of the endpoint constraints. -/
private theorem oversampling_endpoint
    (q m e : ℝ) (hq : 0 < q)
    (size : 3 * (8 / 5 : ℝ) * q ≤ 2 * m)
    (budget : 27 * e * ((8 / 5 : ℝ) * q) ^ 2 ≤ 4 * m ^ 3)
    (lineBound : 2 * (m - 2 * q) ≤ e)
    (cubic : m * (m - q) * (m - 2 * q) ≤ 3 * q ^ 2 * e) :
    m = (12 / 5 : ℝ) * q ∧ e = (4 / 5 : ℝ) * q := by
  have size' : (12 / 5 : ℝ) ≤ m / q := (le_div_iff₀ hq).mpr (by linarith only [size])
  have budget' : 27 * (e / q) * (8 / 5 : ℝ) ^ 2 ≤ 4 * (m / q) ^ 3 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hq 3)).mp
    convert budget using 1 <;> field_simp
  have line' : 2 * (m / q - 2) ≤ e / q := by
    apply (mul_le_mul_iff_of_pos_right hq).mp
    convert lineBound using 1 <;> field_simp
  have cubic' : (m / q) * (m / q - 1) * (m / q - 2) ≤ 3 * (e / q) := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hq 3)).mp
    convert cubic using 1 <;> field_simp
  obtain ⟨hm, he⟩ := oversampling_endpoint_normalized (m / q) (e / q)
    size' budget' line' cubic'
  exact ⟨(div_eq_iff hq.ne').mp hm, (div_eq_iff hq.ne').mp he⟩

end EndpointInequalities

section FiveByFive

/-- A twelve-point configuration with four collinear triples in all directions. -/
def fiveExample : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (1, 1), (1, 3), (2, 0), (2, 4),
    (3, 0), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3)}

/-- The signed area determinant, with integer grid coordinates. -/
def gridDeterminant {q : ℕ} (p r s : Fin q × Fin q) : ℤ :=
  ((p.1.val : ℤ) - s.1.val) * ((r.2.val : ℤ) - s.2.val) -
    ((r.1.val : ℤ) - s.1.val) * ((p.2.val : ℤ) - s.2.val)

private theorem collinear_determinant {q : ℕ} {U : Finset (Fin q × Fin q)}
    (hU : collinear U) {p r s : Fin q × Fin q}
    (hp : p ∈ U) (hr : r ∈ U) (hs : s ∈ U) : gridDeterminant p r s = 0 := by
  obtain ⟨a, b, c, hab, hline⟩ := hU
  have ep := hline p hp
  have er := hline r hr
  have es := hline s hs
  rcases hab with ha | hb
  · have hz : a * gridDeterminant p r s = 0 := by
      unfold gridDeterminant
      linear_combination ((r.2.val : ℤ) - s.2.val) * (ep - es) -
        ((p.2.val : ℤ) - s.2.val) * (er - es)
    exact (mul_eq_zero.mp hz).resolve_left ha
  · have hz : b * gridDeterminant p r s = 0 := by
      unfold gridDeterminant
      linear_combination ((p.1.val : ℤ) - s.1.val) * (er - es) -
        ((r.1.val : ℤ) - s.1.val) * (ep - es)
    exact (mul_eq_zero.mp hz).resolve_left hb

private def determinantTriples {q : ℕ} (T : Finset (Fin q × Fin q)) :
    Finset (Finset (Fin q × Fin q)) :=
  (T.powersetCard 3).filter (fun U =>
    ∀ p ∈ U, ∀ r ∈ U, ∀ s ∈ U, gridDeterminant p r s = 0)

private theorem determinantTriples_card : (determinantTriples fiveExample).card = 4 := by
  decide

private theorem fiveExample_card : fiveExample.card = 12 := by decide

private theorem fiveExample_lineTriples : lineTriples fiveExample = 4 := by decide

private theorem fiveExample_totalCollinearTriples : totalCollinearTriples fiveExample = 4 := by
  classical
  have upper : collinearTriples fiveExample ⊆ determinantTriples fiveExample := by
    intro U hU
    obtain ⟨hsub, hcard, hline⟩ := (mem_collinearTriples _ _).mp hU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    intro p hp r hr s hs
    exact collinear_determinant hline hp hr hs
  have lower := lineTriples_le_totalCollinearTriples fiveExample
  have bound := Finset.card_le_card upper
  rw [determinantTriples_card] at bound
  rw [fiveExample_lineTriples] at lower
  exact le_antisymm bound lower

private theorem exists_five_example : ∃ T : Finset (Fin 5 × Fin 5),
    T.card = 12 ∧ totalCollinearTriples T = 4 :=
  ⟨fiveExample, fiveExample_card, fiveExample_totalCollinearTriples⟩

/-- Among twelve-point subsets of the five-by-five grid, four collinear triples is the minimum. -/
theorem minimum_triples_twelve_of_five :
    IsLeast {e : ℕ | ∃ T : Finset (Fin 5 × Fin 5),
      T.card = 12 ∧ totalCollinearTriples T = e} 4 := by
  refine ⟨exists_five_example, ?_⟩
  rintro e ⟨T, hm, rfl⟩
  have hl := lineTriples_linear T
  norm_num [hm] at hl
  have hax : 4 ≤ lineTriples T := by exact_mod_cast hl
  exact hax.trans (lineTriples_le_totalCollinearTriples T)

end FiveByFive

section PrimeEndpoint

/-- The two size and triple-count inequalities in the grid oversampling problem. -/
def SamplingBudget (q m e : ℕ) (a : ℝ) : Prop :=
  3 * a * q ≤ 2 * (m : ℝ) ∧ 27 * (e : ℝ) * (a * q) ^ 2 ≤ 4 * (m : ℝ) ^ 3

variable {q e : ℕ}

private theorem triple_bounds (T : Finset (Fin q × Fin q)) (he : lineTriples T ≤ e)
    (hm : 2 * (q : ℝ) ≤ T.card) :
    2 * ((T.card : ℝ) - 2 * q) ≤ e ∧
    (T.card : ℝ) * (T.card - (q : ℝ)) * (T.card - 2 * (q : ℝ)) ≤ 3 * (q : ℝ) ^ 2 * e := by
  have he' : (lineTriples T : ℝ) ≤ e := by exact_mod_cast he
  have linear := lineTriples_linear T
  have cubic := lineTriples_cubic T (by simpa only [Fintype.card_fin] using hm)
  simp only [Fintype.card_fin] at linear cubic
  exact ⟨by linarith, cubic.trans (mul_le_mul_of_nonneg_left he' (by positivity))⟩

/-- The endpoint determines the number of points and triples, and requires a multiple of five. -/
private theorem collinear_sampling_endpoint (hq : 0 < q) (T : Finset (Fin q × Fin q))
    (h : SamplingBudget q T.card (totalCollinearTriples T) (8 / 5)) :
    5 * T.card = 12 * q ∧ 5 * totalCollinearTriples T = 4 * q ∧ 5 ∣ q := by
  obtain ⟨size, budget⟩ := h
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hm : 2 * (q : ℝ) ≤ T.card := by linarith only [size, hqr]
  obtain ⟨linear, cubic⟩ := triple_bounds T (lineTriples_le_totalCollinearTriples T) hm
  obtain ⟨hm', he'⟩ := oversampling_endpoint q T.card (totalCollinearTriples T)
    hqr size budget linear cubic
  have hpoints : (5 : ℝ) * T.card = 12 * q := by linarith only [hm']
  have htriples : (5 : ℝ) * totalCollinearTriples T = 4 * q := by linarith only [he']
  have hnat : 5 * totalCollinearTriples T = 4 * q := by exact_mod_cast htriples
  exact ⟨by exact_mod_cast hpoints, hnat, by omega⟩

/-- The twelve-point example attains the universal bound with all directions present. -/
theorem five_attains_sampling_bound :
    SamplingBudget 5 fiveExample.card (totalCollinearTriples fiveExample) (8 / 5) := by
  rw [fiveExample_card, fiveExample_totalCollinearTriples]
  norm_num [SamplingBudget]

/-- Of all prime side lengths, exactly five admits a sample at the endpoint. -/
theorem prime_sampling_endpoint_iff (hq : q.Prime) :
    (∃ T : Finset (Fin q × Fin q),
      SamplingBudget q T.card (totalCollinearTriples T) (8 / 5)) ↔ q = 5 := by
  constructor
  · rintro ⟨T, h⟩
    have hdvd := (collinear_sampling_endpoint hq.pos T h).2.2
    exact ((Nat.dvd_prime_two_le hq (by decide : 2 ≤ 5)).mp hdvd).symm
  · rintro rfl
    exact ⟨fiveExample, five_attains_sampling_bound⟩

end PrimeEndpoint

end GridPrimeEndpoint

#print axioms GridPrimeEndpoint.minimum_triples_twelve_of_five
#print axioms GridPrimeEndpoint.five_attains_sampling_bound
#print axioms GridPrimeEndpoint.prime_sampling_endpoint_iff
