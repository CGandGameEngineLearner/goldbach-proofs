import Mathlib

/-!
# Tail domination and the excess of a list of weights

Jihao Liu, Global Langlands functoriality over function fields,
liuxiv 2612.0205v1, proof of Theorem 10.1, p. 271.
https://jihaoliu.org/abs/2612.0205v1/

This implements the combinatorial and numerical steps in the specification
by whyself, liuxiv/T000079 (proposal #15904). The geometric argument supplies
the tail inequalities and a strict threshold. All sums count repeated weights.
-/

namespace Liuxiv.WeightTailDomination

open Finset

universe u
variable {ι : Type u} [Fintype ι]

/-- Number of entries of weight at least `j`. -/
def tail (a : ι → ℕ) (j : ℕ) : ℕ :=
  (univ.filter fun i => j ≤ a i).card

theorem tail_eq_sum_ite (a : ι → ℕ) (j : ℕ) :
    tail a j = ∑ i, (if j ≤ a i then (1 : ℕ) else 0) := by
  rw [tail, card_filter]

theorem tail_zero (a : ι → ℕ) : tail a 0 = Fintype.card ι := by
  simp [tail]

theorem tail_antitone (a : ι → ℕ) : Antitone (tail a) := by
  intro j k hjk
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, hjk.trans (mem_filter.mp hi).2⟩

theorem tail_eq_zero {a : ι → ℕ} {j : ℕ} (hj : ∀ i, a i < j) : tail a j = 0 := by
  rw [tail_eq_sum_ite]
  exact sum_eq_zero fun i _ => by simp [not_le.mpr (hj i)]

theorem tail_le_of_le {a b : ι → ℕ} (hab : ∀ i, a i ≤ b i) (j : ℕ) :
    tail a j ≤ tail b j := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (hab i)⟩

theorem tail_const (c : ℕ) (j : ℕ) :
    tail (fun _ : ι => c) j = if j ≤ c then Fintype.card ι else 0 := by
  by_cases h : j ≤ c <;> simp [tail, h]

/-- A common cutoff, defined even on the empty index type. -/
def bound (h d : ι → ℕ) : ℕ := ∑ i, max (h i) (d i)

theorem h_le_bound (h d : ι → ℕ) (i : ι) : h i ≤ bound h d :=
  (le_max_left _ _).trans (single_le_sum (f := fun k => max (h k) (d k))
    (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem d_le_bound (h d : ι → ℕ) (i : ι) : d i ≤ bound h d :=
  (le_max_right _ _).trans (single_le_sum (f := fun k => max (h k) (d k))
    (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- Count pairs `(i, j)` with `j < a i`, first by entry, then by level. -/
theorem sum_eq_sum_tail (a : ι → ℕ) (N : ℕ) (hN : ∀ i, a i ≤ N) :
    (∑ i, a i) = ∑ j ∈ range N, tail a (j + 1) := by
  simp_rw [tail_eq_sum_ite]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have cut : (range N).filter (fun j => j + 1 ≤ a i) = range (a i) := by
    ext j
    simp only [mem_filter, mem_range]
    have := hN i
    omega
  rw [← card_filter, cut, card_range]

theorem sum_le_of_tail_le {h d : ι → ℕ} (hdom : ∀ j : ℕ, tail h j ≤ tail d j) :
    ∑ i, h i ≤ ∑ i, d i := by
  rw [sum_eq_sum_tail h _ (h_le_bound h d), sum_eq_sum_tail d _ (d_le_bound h d)]
  exact sum_le_sum fun j _ => hdom (j + 1)

theorem sum_lt_of_exists_tail_lt {h d : ι → ℕ} (hdom : ∀ j : ℕ, tail h j ≤ tail d j)
    {j : ℕ} (hj : tail h j < tail d j) : ∑ i, h i < ∑ i, d i := by
  cases j with
  | zero => simp [tail_zero] at hj
  | succ k =>
    have hk : k < bound h d := by
      by_contra! hle
      have hz := tail_eq_zero (a := d) (j := k + 1)
        (fun i => Nat.lt_succ_of_le ((d_le_bound h d i).trans hle))
      omega
    rw [sum_eq_sum_tail h _ (h_le_bound h d), sum_eq_sum_tail d _ (d_le_bound h d)]
    exact sum_lt_sum (fun j _ => hdom (j + 1)) ⟨k, mem_range.mpr hk, hj⟩

theorem excess_pos {h d : ι → ℕ} (hdom : ∀ j : ℕ, tail h j ≤ tail d j)
    (hex : ∃ j : ℕ, tail h j < tail d j) : 1 ≤ ∑ i, ((d i : ℤ) - h i) := by
  obtain ⟨_, hj⟩ := hex
  have hlt := sum_lt_of_exists_tail_lt hdom hj
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

theorem tails_agree_of_sum_eq {h d : ι → ℕ} (hdom : ∀ j : ℕ, tail h j ≤ tail d j)
    (heq : ∑ i, h i = ∑ i, d i) : ∀ j : ℕ, tail h j = tail d j := by
  intro j
  exact (hdom j).eq_or_lt.resolve_right fun hj =>
    heq.not_lt (sum_lt_of_exists_tail_lt hdom hj)

theorem tails_agree_or_excess_pos {h d : ι → ℕ} (hdom : ∀ j : ℕ, tail h j ≤ tail d j) :
    (∀ j : ℕ, tail h j = tail d j) ∨ 1 ≤ ∑ i, ((d i : ℤ) - h i) := by
  by_cases he : ∀ j, tail h j = tail d j
  · exact Or.inl he
  · obtain ⟨j, hj⟩ := not_forall.mp he
    exact Or.inr (excess_pos hdom ⟨j, lt_of_le_of_ne (hdom j) hj⟩)

/-- The integer furnished by Riemann–Roch for the `j`-th canonical power. -/
def euler (g j : ℤ) : ℤ := j * (2 * g - 2) + (1 - g)

theorem euler_fibre_sum (g : ℤ) (h d : ι → ℕ) :
    ∑ i, (euler g (1 - (h i : ℤ)) + euler g (d i)) =
      2 * (g - 1) * ∑ i, ((d i : ℤ) - h i) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold euler
  ring

theorem euler_fibre_ge {g : ℤ} (hg : 1 ≤ g) {h d : ι → ℕ}
    (hdom : ∀ j : ℕ, tail h j ≤ tail d j) (hex : ∃ j : ℕ, tail h j < tail d j) :
    2 * (g - 1) ≤ ∑ i, (euler g (1 - (h i : ℤ)) + euler g (d i)) := by
  rw [euler_fibre_sum]
  exact le_mul_of_one_le_right (by omega) (excess_pos hdom hex)

class TailDominationData (h d : ι → ℕ) : Prop where
  dom : ∀ j : ℕ, tail h j ≤ tail d j
  strict : ∃ j : ℕ, tail h j < tail d j

instance inst_const_one_two :
    TailDominationData (fun _ : Fin 3 => 1) (fun _ : Fin 3 => 2) where
  dom := tail_le_of_le fun _ => by decide
  strict := ⟨2, by simp [tail_const]⟩

theorem excess_pos_of_tailDominationData {h d : ι → ℕ} [TailDominationData h d] :
    1 ≤ ∑ i, ((d i : ℤ) - h i) :=
  excess_pos TailDominationData.dom TailDominationData.strict

theorem ex_const_excess {h d : Fin 3 → ℕ} (h1 : ∀ i, h i = 1)
    (h2 : ∀ i, d i = 2) : ∑ i, ((d i : ℤ) - h i) = 3 := by
  simp [h1, h2]

end Liuxiv.WeightTailDomination
