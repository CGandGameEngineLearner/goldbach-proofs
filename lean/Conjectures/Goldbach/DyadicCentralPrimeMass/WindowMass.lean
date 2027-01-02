import Mathlib
import Conjectures.Goldbach.DyadicCentralPrimeMass.CellCovariance

open scoped BigOperators

/-!
# From a short window prime pair mass bound to the reflected cancellation estimate

The frozen statement of L-goldbach-dyadic-cell-reflected-cancellation is a
signed double difference of two prime weights over dyadic cells. Using
`cell_covariance_identity` this module rewrites that statement into the shape a
sieve or circle method argument can actually aim at:

* a lower bound for the weighted prime pair mass of the window covered by the
  cells, and
* an upper bound for the product of the two marginal prime weights of each cell.

For the dyadic parameters of the frozen statement the cells cover a window of
length `B * H = n / 8` inside the central third, so the first input is a
positive prime pair mass bound on the half open window `[n/2, 5n/8)` for
`n = 2^k`, and the second
input is the classical upper bound for prime weights in intervals of length
`n^(3/4)`. The second input is stated as a hypothesis because short interval
prime number theory is not available in Mathlib.

Nothing in this module assumes the first input. The point of the module is to
make the remaining obligation explicit and to keep the reduction machine
checked.
-/

namespace Conjectures.Goldbach.DyadicCentralPrimeMass

/-- The frozen statement of L-goldbach-dyadic-cell-reflected-cancellation. -/
abbrev ReflectedCancellationStatement : Prop :=
  let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
  ∃ K : ℕ, ∀ k ≥ K, let n : ℕ := 2^k; let H : ℕ := 2^(k-k/4); let B : ℕ := 2^(k/4-3);
    let p := fun j t : ℕ => n/2+j*H+t; let a := fun j t : ℕ => w (p j t);
    let b := fun j t : ℕ => w (n-p j t);
    -(n:ℝ)/64 ≤ (∑ j ∈ Finset.range B,
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s-a j t)*(b j s-b j t)) / (2*(H:ℝ)))

/-- Pointwise form of the reduction. If the cells cover a window of length
`n / 8`, the weighted pair mass of the cells is at least `c * n`, and the
product of the two marginals of every cell is at most `τ * H^2`, then the
reflected cancellation inequality holds at that scale. -/
theorem reflected_cancellation_pointwise
    (n H B : ℕ) (a b : ℕ → ℕ → ℝ) (hH : 0 < H)
    (hBH : (B : ℝ) * (H : ℝ) = (n : ℝ) / 8)
    (τ c : ℝ) (hc : τ / 8 - 1 / 64 ≤ c)
    (h_mass : c * (n : ℝ) ≤ ∑ j ∈ Finset.range B, ∑ s ∈ Finset.range H, a j s * b j s)
    (h_cell : ∀ j ∈ Finset.range B,
      (∑ s ∈ Finset.range H, a j s) * (∑ s ∈ Finset.range H, b j s) ≤ τ * (H : ℝ) ^ 2) :
    -(n : ℝ) / 64 ≤ ∑ j ∈ Finset.range B,
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s - a j t) * (b j s - b j t)) /
        (2 * (H : ℝ)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hHne : (H : ℝ) ≠ 0 := ne_of_gt hHpos
  have hcell : ∀ j ∈ Finset.range B,
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s - a j t) * (b j s - b j t)) /
          (2 * (H : ℝ))
        = (∑ s ∈ Finset.range H, a j s * b j s)
          - (∑ s ∈ Finset.range H, a j s) * (∑ s ∈ Finset.range H, b j s) / (H : ℝ) :=
    fun j _ => cell_covariance_identity H hHne (a j) (b j)
  rw [Finset.sum_congr rfl hcell, Finset.sum_sub_distrib]
  have hbound :
      (∑ j ∈ Finset.range B,
          (∑ s ∈ Finset.range H, a j s) * (∑ s ∈ Finset.range H, b j s) / (H : ℝ))
        ≤ τ * (n : ℝ) / 8 := by
    calc (∑ j ∈ Finset.range B,
            (∑ s ∈ Finset.range H, a j s) * (∑ s ∈ Finset.range H, b j s) / (H : ℝ))
        ≤ ∑ _j ∈ Finset.range B, (τ * (H : ℝ) ^ 2) / (H : ℝ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          exact div_le_div_of_nonneg_right (h_cell j hj) (le_of_lt hHpos)
      _ = (B : ℝ) * ((τ * (H : ℝ) ^ 2) / (H : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = τ * ((B : ℝ) * (H : ℝ)) := by
          field_simp [hHne]
      _ = τ * (n : ℝ) / 8 := by rw [hBH]; ring
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcc : (τ / 8 - 1 / 64) * (n : ℝ) ≤ c * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hc hn0
  have hcc' : (τ / 8 - 1 / 64) * (n : ℝ) = τ * (n : ℝ) / 8 - (n : ℝ) / 64 := by ring
  linarith [h_mass, hbound, hcc, hcc']

/-- The dyadic instance of `reflected_cancellation_pointwise`. This is the
interface for L-goldbach-dyadic-cell-reflected-cancellation: it turns the
frozen statement into a prime pair mass bound on a window of length `n / 8`
together with a marginal prime weight bound per cell. -/
theorem reflectedCancellation_of_cell_data
    (w : ℕ → ℝ) (τ c : ℝ) (hc : τ / 8 - 1 / 64 ≤ c)
    (h_mass : ∃ K : ℕ, ∀ k ≥ K, c * ((2 ^ k : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (2 ^ (k / 4 - 3)), ∑ s ∈ Finset.range (2 ^ (k - k / 4)),
        w (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s) * w (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)))
    (h_cell : ∃ K : ℕ, ∀ k ≥ K, ∀ j ∈ Finset.range (2 ^ (k / 4 - 3)),
      (∑ s ∈ Finset.range (2 ^ (k - k / 4)), w (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)) *
        (∑ s ∈ Finset.range (2 ^ (k - k / 4)),
          w (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s))) ≤
        τ * ((2 ^ (k - k / 4) : ℕ) : ℝ) ^ 2) :
    ∃ K : ℕ, ∀ k ≥ K, let n : ℕ := 2 ^ k; let H : ℕ := 2 ^ (k - k / 4); let B : ℕ := 2 ^ (k / 4 - 3);
      let p := fun j t : ℕ => n / 2 + j * H + t; let a := fun j t : ℕ => w (p j t);
      let b := fun j t : ℕ => w (n - p j t);
      -(n : ℝ) / 64 ≤ ∑ j ∈ Finset.range B,
        (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s - a j t) * (b j s - b j t)) /
          (2 * (H : ℝ)) := by
  obtain ⟨K₁, hM⟩ := h_mass
  obtain ⟨K₂, hC⟩ := h_cell
  refine ⟨max (max K₁ K₂) 12, fun k hk => ?_⟩
  have hk₁ : K₁ ≤ k := le_trans (le_trans (le_max_left K₁ K₂) (le_max_left _ 12)) hk
  have hk₂ : K₂ ≤ k := le_trans (le_trans (le_max_right K₁ K₂) (le_max_left _ 12)) hk
  have hk12 : 12 ≤ k := le_trans (le_max_right _ 12) hk
  have hk3 : 3 ≤ k := by omega
  have hkq : 3 ≤ k / 4 := by omega
  have hHpos : 0 < 2 ^ (k - k / 4) := by positivity
  have hnat : 2 ^ (k / 4 - 3) * 2 ^ (k - k / 4) = 2 ^ (k - 3) := by
    calc 2 ^ (k / 4 - 3) * 2 ^ (k - k / 4)
        = 2 ^ (k / 4 - 3 + (k - k / 4)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (k - 3) := by congr 1; omega
  have hn8 : 2 ^ k = 8 * 2 ^ (k - 3) := by
    calc 2 ^ k = 2 ^ (k - 3 + 3) := by rw [Nat.sub_add_cancel hk3]
      _ = 2 ^ (k - 3) * 2 ^ 3 := Nat.pow_add 2 _ _
      _ = 8 * 2 ^ (k - 3) := by ring
  have h1 : ((2 ^ (k / 4 - 3) : ℕ) : ℝ) * ((2 ^ (k - k / 4) : ℕ) : ℝ) =
      ((2 ^ (k - 3) : ℕ) : ℝ) := by exact_mod_cast hnat
  have h2 : ((2 ^ k : ℕ) : ℝ) = 8 * ((2 ^ (k - 3) : ℕ) : ℝ) := by exact_mod_cast hn8
  have hBH : ((2 ^ (k / 4 - 3) : ℕ) : ℝ) * ((2 ^ (k - k / 4) : ℕ) : ℝ) =
      ((2 ^ k : ℕ) : ℝ) / 8 := by linarith
  dsimp only
  exact reflected_cancellation_pointwise (2 ^ k) (2 ^ (k - k / 4)) (2 ^ (k / 4 - 3))
    (fun j t => w (2 ^ k / 2 + j * 2 ^ (k - k / 4) + t))
    (fun j t => w (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + t)))
    hHpos hBH τ c hc (hM k hk₁) (hC k hk₂)

/-- The mass hypothesis of `reflectedCancellation_of_cell_data` can be read as a
plain window sum of length `B * H`. -/
theorem window_mass_eq_cell_mass (n H B : ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range B, ∑ s ∈ Finset.range H,
        w (n / 2 + j * H + s) * w (n - (n / 2 + j * H + s)))
      = ∑ x ∈ Finset.range (B * H), w (n / 2 + x) * w (n - (n / 2 + x)) := by
  have h := sum_cells_eq_sum_range_mul B H (fun x => w (n / 2 + x) * w (n - (n / 2 + x)))
  simpa only [Nat.add_assoc] using h

end Conjectures.Goldbach.DyadicCentralPrimeMass
