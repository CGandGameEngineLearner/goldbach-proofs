import Conjectures.TriangleLogSaving.Bh03.Base

noncomputable section
open scoped Classical
open Finset Filter

namespace BH26

private theorem bad_size_pos {t : ℝ} (ht : 0 < t) : 0 < (gridSize t:ℝ) :=
  lt_of_lt_of_le (sq_pos_of_pos ht) (Nat.le_ceil (t^2))

theorem bad_grid_mem {t : ℝ} (ht : 0 < t) {l : ℕ} (hl : l ∈ range (gridSize t)) :
    0 ≤ grid t l ∧ grid t l ≤ 2*t := by
  have hsize := bad_size_pos ht
  have hlt : (l:ℝ) < gridSize t := by exact_mod_cast mem_range.mp hl
  unfold grid
  constructor
  · positivity
  · have h : (l:ℝ)*t/(gridSize t:ℝ) ≤ t := by
      rw [div_le_iff₀ hsize, mul_comm t]
      exact mul_le_mul_of_nonneg_right hlt.le ht.le
    linarith only [h]

private def bad_near (t u : ℝ) (ρ : ℂ) : Finset ℕ :=
  (range (gridSize t)).filter fun l => |ρ.im - grid t l| ≤ u

private def bad_slice (t u : ℝ) (S : Finset ℂ) (l : ℕ) : Finset ℂ :=
  S.filter fun ρ => |ρ.im - grid t l| ≤ u

private def bad_rows (t u : ℝ) (S : Finset ℂ) (m : ℕ) : Finset ℕ :=
  (range (gridSize t)).filter fun l => m < (bad_slice t u S l).card

private theorem bad_length {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (ht' : 1/u ≤ t) (ρ : ℂ) :
    ((bad_near t u ρ).card:ℝ)*t ≤ 3*u*gridSize t := by
  have hsize := bad_size_pos ht
  have h0 : t ≤ u * gridSize t := by
    calc
      t = t*1 := (mul_one t).symm
      _ ≤ t*(t*u) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mp ht') ht.le
      _ = u*t^2 := by ring
      _ ≤ u*gridSize t := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hu.le
  let L := bad_near t u ρ
  change (L.card:ℝ)*t ≤ 3*u*gridSize t
  rcases L.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero, zero_mul]
    positivity
  let i := L.min' h
  let j := L.max' h
  have hi : i ∈ L := min'_mem _ _
  have hj : j ∈ L := max'_mem _ _
  have hsub : L ⊆ Icc i j := by
    intro l hl
    exact mem_Icc.mpr ⟨min'_le _ l hl, le_max' _ l hl⟩
  have hcount : (L.card:ℝ) ≤ (j:ℝ)+1-i := by
    have hle : i ≤ j := min'_le _ _ hj
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hcard
    rw [Nat.cast_sub (by omega : i ≤ j + 1), Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  have h1 : ρ.im - grid t i ≤ u := (abs_le.mp (mem_filter.mp hi).2).2
  have h2 : -u ≤ ρ.im - grid t j := (abs_le.mp (mem_filter.mp hj).2).1
  have hdiff : ((j:ℝ)*t-i*t)/(gridSize t:ℝ) ≤ 2*u := by
    rw [sub_div]
    unfold grid at h1 h2
    linarith only [h1, h2]
  have h3 := (div_le_iff₀ hsize).mp hdiff
  exact (mul_le_mul_of_nonneg_right hcount ht.le).trans (by linarith only [h0, h3])

private theorem bad_double (t u : ℝ) (S : Finset ℂ) :
    (∑ l ∈ range (gridSize t), ((bad_slice t u S l).card:ℝ)) =
      ∑ ρ ∈ S, ((bad_near t u ρ).card:ℝ) := by
  simp only [bad_slice, bad_near, Finset.natCast_card_filter]
  rw [sum_comm]

private theorem bad_sum {t u B : ℝ} (ht : 0 < t) (hu : 0 < u)
    (ht' : 1/u ≤ t) {S : Finset ℂ} (hS : (S.card:ℝ) ≤ 3*B*t) :
    (∑ l ∈ range (gridSize t), ((bad_slice t u S l).card:ℝ)) ≤ 9*B*u*gridSize t := by
  rw [bad_double]
  apply le_of_mul_le_mul_right _ ht
  rw [sum_mul]
  calc
    _ ≤ ∑ _ρ ∈ S, 3*u*(gridSize t:ℝ) := sum_le_sum fun ρ _ => bad_length ht hu ht' ρ
    _ = (S.card:ℝ)*(3*u*gridSize t) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3*B*t)*(3*u*gridSize t) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by ring

private theorem bad_card {t u B : ℝ} {m : ℕ} (ht : 0 < t) (hu : 0 < u)
    (ht' : 1/u ≤ t) {S : Finset ℂ} (hS : (S.card:ℝ) ≤ 3*B*t)
    (hm : 9*B*u ≤ ((m:ℝ)+1)/2^25) :
    ((bad_rows t u S m).card:ℝ) ≤ (gridSize t:ℝ)/2^25 := by
  have hp : 0 < (m:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _l ∈ bad_rows t u S m, ((m:ℝ)+1) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ l ∈ bad_rows t u S m, ((bad_slice t u S l).card:ℝ) := by
      apply sum_le_sum
      intro l hl
      have h : m + 1 ≤ (bad_slice t u S l).card := (mem_filter.mp hl).2
      exact_mod_cast h
    _ ≤ ∑ l ∈ range (gridSize t), ((bad_slice t u S l).card:ℝ) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ 9*B*u*gridSize t := bad_sum ht hu ht' hS
    _ ≤ ((m:ℝ)+1)/2^25 * gridSize t := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
    _ = _ := by ring

theorem bad_grid {B r : ℝ} (hB : 0 < B) (hr : 1 ≤ r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ m : ℕ, 0 < m ∧
    ∀ᶠ t : ℝ in atTop, ∀ S : Finset ℂ, (S.card : ℝ) ≤ 3*B*t →
      ∃ G : Finset ℕ, G ⊆ range (gridSize t) ∧
        ((range (gridSize t) \ G).card : ℝ) ≤ (gridSize t : ℝ)/2^24 ∧
        ∀ l ∈ G, (∀ ρ ∈ S, ε ≤ |ρ.im - grid t l|) ∧
          (S.filter fun ρ => |ρ.im - grid t l| ≤ r).card ≤ m := by
  let ε : ℝ := min 1 ((1/2^25)/(9*B))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : 9*B*ε ≤ ((0:ℕ):ℝ)/2^25 + 1/2^25 := by
    rw [Nat.cast_zero, zero_div, zero_add, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 9*B)).mp (min_le_right _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt (9*B*r*2^25)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := (show 0 < 9*B*r*2^25 by positivity).trans hm
    exact_mod_cast this
  refine ⟨ε, hε, min_le_left _ _, m, hm0, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (1/ε),
    eventually_ge_atTop (1/r)] with t ht h1 h2
  intro S hS
  let L := range (gridSize t)
  let A := bad_rows t ε S 0
  let D := bad_rows t r S m
  have ha : (A.card:ℝ) ≤ (gridSize t:ℝ)/2^25 :=
    bad_card ht hε h1 hS (by rw [add_div]; exact hε')
  have hd : (D.card:ℝ) ≤ (gridSize t:ℝ)/2^25 :=
    bad_card ht hr' h2 hS (by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^25)).mpr
      linarith only [hm])
  refine ⟨L \ (A ∪ D), sdiff_subset, ?_, ?_⟩
  · have hsub : L \ (L \ (A ∪ D)) ⊆ A ∪ D := by
      intro l hl
      have h := mem_sdiff.mp hl
      by_contra hnot
      exact h.2 (mem_sdiff.mpr ⟨h.1, hnot⟩)
    have hle : ((L \ (L \ (A ∪ D))).card:ℝ) ≤ (A.card:ℝ) + D.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le A D)
    linarith only [hle, ha, hd]
  · intro l hl
    obtain ⟨hl', hnot⟩ := mem_sdiff.mp hl
    constructor
    · intro ρ hρ
      by_contra! h
      have hp : 0 < (bad_slice t ε S l).card := card_pos.mpr
        ⟨ρ, mem_filter.mpr ⟨hρ, h.le⟩⟩
      exact hnot (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hl', hp⟩)))
    · by_contra! h
      exact hnot (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hl', h⟩)))

end BH26
