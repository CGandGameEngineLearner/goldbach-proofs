import Lib.General.NumberTheory.CarryWeight

/-!
# The first weight on an inert orbit is attained by the couplings only

Notation of `Lib.General.NumberTheory.CarryWeight`: `p ≥ 2`, an orbit of length `h = 2 m`, marks `b` exchanged
with their complements by the shift by `m`, radii `r i = radius p (2 m) b i`, and an exponent vector `e` with value
`N = ∑ e i · p ^ i` and weight `∑ e i · r i`.

The proof uses no carries. Put `M j = ∑ a < h, e (j + a) · p ^ a` (the value read from the index `j`; `M 0 = N`).
Then `p · M (j + 1) = M j + e j · (p ^ h - 1)`, and `(p ^ h - 1) · weight = ∑ j, b j · M j`. Write
`M j = φ j + (p ^ h - 1) · n j` with `1 ≤ φ j ≤ p ^ h - 1`; then `e j = g j + p · n (j + 1) - n j` with digits
`g j ≥ 0`. If `p ^ m + 1` divides `N`, then `φ` and `g` have period `m` and
`(p - 1) · weight = ∑ j < m, g j + (p - 1) · ∑ j, b j · n j`, with `∑ j < m, g j ≥ 1`.

* `New.CarryWeight.weight_radius_eq`: `(p ^ h - 1) · weight = ∑ j, b j · M j`, every `h` and every `b`.
* `New.CarryWeight.exists_digits`: the digits `g`, the quotients `n` and the formula for the weight.
* `New.CarryWeight.inv_le_weight_of_dvd`: if `p ^ m + 1` divides `N ≠ 0`, the weight is at least `1 / (p - 1)`;
  every `p ≥ 2`, and no condition on `N` modulo `p - 1`.
* `New.CarryWeight.eq_coupling_of_weight_eq`: if moreover `e` is supported on the marks and the weight equals
  `1 / (p - 1)`, then `e` is a coupling: `e = p ^ a · [i] + [i + a + m]` with `i` marked, `1 ≤ a ≤ m`, and the `a`
  indices after `i` unmarked (the monomial `x_i ^ (p ^ a) · x_{c F^a i}`). The converse is
  `New.CarryWeight.pow_mul_radius_add_radius_shift`.
-/

open Finset

namespace New.CarryWeight

variable {p : ℕ}

/-- The value of an exponent vector read cyclically from the index `j`: `∑ a < h, e (j + a) · p ^ a`. -/
def cyc (p h : ℕ) (e : ℕ → ℕ) (j : ℕ) : ℤ :=
  ∑ a ∈ range h, (e ((j + a) % h) : ℤ) * (p : ℤ) ^ a

theorem cyc_mod (h : ℕ) (e : ℕ → ℕ) (j : ℕ) : cyc p h e (j % h) = cyc p h e j := by
  simp only [cyc, Nat.mod_add_mod]

theorem cyc_zero (h : ℕ) (e : ℕ → ℕ) : cyc p h e 0 = ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i := by
  unfold cyc
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [zero_add, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

theorem cyc_nonneg (h : ℕ) (e : ℕ → ℕ) (j : ℕ) : 0 ≤ cyc p h e j :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _)

/-- Reading from the next index: `p · M (j + 1) = M j + e j · (p ^ h - 1)`. -/
theorem mul_cyc_succ {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ) (j : ℕ) :
    (p : ℤ) * cyc p h e (j + 1) = cyc p h e j + (e (j % h) : ℤ) * ((p : ℤ) ^ h - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  unfold cyc
  rw [Finset.sum_range_succ' (fun a ↦ (e ((j + a) % (n + 1)) : ℤ) * (p : ℤ) ^ a),
    Finset.sum_range_succ (fun a ↦ (e ((j + 1 + a) % (n + 1)) : ℤ) * (p : ℤ) ^ a), mul_add,
    Finset.mul_sum]
  have hterm : ∀ a ∈ range n, (p : ℤ) * ((e ((j + 1 + a) % (n + 1)) : ℤ) * (p : ℤ) ^ a) =
      (e ((j + (a + 1)) % (n + 1)) : ℤ) * (p : ℤ) ^ (a + 1) := by
    intro a _
    have h1 : j + 1 + a = j + (a + 1) := by omega
    rw [h1, pow_succ]
    ring
  have hlast : (j + 1 + n) % (n + 1) = j % (n + 1) := by
    rw [show j + 1 + n = j + (n + 1) by omega, Nat.add_mod_right]
  rw [Finset.sum_congr rfl hterm, hlast]
  simp only [add_zero, pow_zero, mul_one]
  ring

/-- A sum over a period does not change under a shift by one. -/
theorem sum_range_succ_of_periodic {R : Type*} [AddCommGroup R] (F : ℕ → R) (h : ℕ) (hF : F h = F 0) :
    ∑ j ∈ range h, F (j + 1) = ∑ j ∈ range h, F j := by
  have h1 := Finset.sum_range_succ' F h
  rw [Finset.sum_range_succ F h, hF] at h1
  exact (add_right_cancel h1).symm

/-- **The weight through the cyclic values.** `(p ^ h - 1) · ∑ e i · r i = ∑ b j · M j`. -/
theorem weight_radius_eq (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (e : ℕ → ℕ) :
    ((p : ℚ) ^ h - 1) * ∑ i ∈ range h, (e i : ℚ) * radius p h b i =
      ∑ j ∈ range h, b j * (cyc p h e j : ℚ) := by
  have h1 : ∀ j ∈ range h, (p : ℚ) * (cyc p h e (j + 1) : ℚ) * radius p h b j =
      (cyc p h e j : ℚ) * radius p h b j + (e j : ℚ) * ((p : ℚ) ^ h - 1) * radius p h b j := by
    intro j hj
    have h0 := mul_cyc_succ (p := p) hh e j
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h0
    have hq : (p : ℚ) * (cyc p h e (j + 1) : ℚ) =
        (cyc p h e j : ℚ) + (e j : ℚ) * ((p : ℚ) ^ h - 1) := by exact_mod_cast h0
    rw [hq]
    ring
  have h2 : ∀ j ∈ range h, (p : ℚ) * (cyc p h e (j + 1) : ℚ) * radius p h b j =
      (cyc p h e (j + 1) : ℚ) * radius p h b (j + 1) +
        b ((j + 1) % h) * (cyc p h e (j + 1) : ℚ) := by
    intro j _
    have h0 := mul_radius hp hh b j
    rw [radius_mod] at h0
    linear_combination (cyc p h e (j + 1) : ℚ) * h0
  have hc : cyc p h e h = cyc p h e 0 := by rw [← cyc_mod h e h, Nat.mod_self]
  have hr : radius p h b h = radius p h b 0 := by rw [← radius_mod h b h, Nat.mod_self]
  have h3 := sum_range_succ_of_periodic (fun j ↦ (cyc p h e j : ℚ) * radius p h b j) h
    (by rw [hc, hr])
  have h4 := sum_range_succ_of_periodic (fun j ↦ b (j % h) * (cyc p h e j : ℚ)) h
    (by rw [hc, Nat.mod_self, Nat.zero_mod])
  have h5 : ∑ j ∈ range h, b (j % h) * (cyc p h e j : ℚ) = ∑ j ∈ range h, b j * (cyc p h e j : ℚ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  have hA := Finset.sum_congr rfl h1
  have hB := Finset.sum_congr rfl h2
  rw [Finset.sum_add_distrib] at hA hB
  have hE : ∑ j ∈ range h, (e j : ℚ) * ((p : ℚ) ^ h - 1) * radius p h b j =
      ((p : ℚ) ^ h - 1) * ∑ i ∈ range h, (e i : ℚ) * radius p h b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  beta_reduce at h3 h4
  linarith [hA.symm.trans hB]

/-- **Digits and quotients.** If `p ^ m + 1` divides the value `N ≠ 0` of `e` on an orbit of length `2 m`, there
are digits `g ≥ 0` of period `m`, not all zero, and quotients `n ≥ 0` with `e j = g j + p · n (j + 1) - n j`, and
for every marking exchanged with its complement by the shift by `m`
`(p - 1) · weight = ∑ j < m, g j + (p - 1) · ∑ j, b j · n j`. -/
private theorem exists_digits (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) (e : ℕ → ℕ)
    (hdvd : ((p : ℤ) ^ m + 1) ∣ ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i)
    (hne : ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i ≠ 0) :
    ∃ g n : ℕ → ℤ, (∀ j, 0 ≤ g j) ∧ (∀ j, 0 ≤ n j) ∧ (∀ j, g (j % (2 * m)) = g j) ∧
      (∀ j, n (j % (2 * m)) = n j) ∧ (∀ j, g (j + m) = g j) ∧
      (∀ j, (e (j % (2 * m)) : ℤ) = g j + p * n (j + 1) - n j) ∧ 0 < ∑ j ∈ range m, g j ∧
      ∀ (b : ℕ → ℚ) (bZ : ℕ → ℤ), (∀ k, b k = (bZ k : ℚ)) →
        (∀ k, b ((k + m) % (2 * m)) = 1 - b (k % (2 * m))) →
        ((p : ℚ) - 1) * ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i =
          ((∑ j ∈ range m, g j : ℤ) : ℚ) +
            ((p : ℚ) - 1) * ((∑ j ∈ range (2 * m), bZ j * n j : ℤ) : ℚ) := by
  have hh : 0 < 2 * m := by omega
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hP : (0 : ℤ) < (p : ℤ) ^ (2 * m) - 1 := by
    have h1 : (1 : ℤ) < (p : ℤ) ^ (2 * m) := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have hPfac : (p : ℤ) ^ (2 * m) - 1 = ((p : ℤ) ^ m + 1) * ((p : ℤ) ^ m - 1) := by
    rw [two_mul, pow_add]
    ring
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℤ, M = cyc p (2 * m) e := ⟨_, rfl⟩
  have hM0 : ∀ j, 0 ≤ M j := fun j ↦ hMdef ▸ cyc_nonneg _ _ j
  have hMmod : ∀ j, M (j % (2 * m)) = M j := fun j ↦ hMdef ▸ cyc_mod _ _ j
  have hMmod1 : ∀ j, M (j % (2 * m) + 1) = M (j + 1) := by
    intro j
    rw [← hMmod (j % (2 * m) + 1), Nat.mod_add_mod, hMmod]
  have hrecM : ∀ j, (p : ℤ) * M (j + 1) = M j + (e (j % (2 * m)) : ℤ) * ((p : ℤ) ^ (2 * m) - 1) :=
    fun j ↦ hMdef ▸ mul_cyc_succ hh e j
  have hMzero : M 0 = ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i := hMdef ▸ cyc_zero _ _
  -- positivity
  have hMpos : ∀ j, 0 < M j := by
    have hz : ∀ j, M j = 0 → M 0 = 0 := by
      intro j
      induction j with
      | zero => exact id
      | succ j ih =>
        intro hj
        have h1 := hrecM j
        rw [hj, mul_zero] at h1
        have h2 : 0 ≤ (e (j % (2 * m)) : ℤ) * ((p : ℤ) ^ (2 * m) - 1) :=
          mul_nonneg (Int.natCast_nonneg _) hP.le
        exact ih (le_antisymm (by linarith) (hM0 j))
    intro j
    rcases (hM0 j).lt_or_eq with h | h
    · exact h
    · exact absurd (hMzero ▸ hz j h.symm) hne
  -- divisibility by `p ^ m + 1`
  have hpm : (p : ℤ) ^ m = (p : ℤ) ^ (m - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  have hcop : IsCoprime ((p : ℤ) ^ m + 1) (p : ℤ) :=
    ⟨1, -(p : ℤ) ^ (m - 1), by linear_combination hpm⟩
  have hMdvd : ∀ j, ((p : ℤ) ^ m + 1) ∣ M j := by
    intro j
    induction j with
    | zero => rw [hMzero]; exact hdvd
    | succ j ih =>
      have h1 : ((p : ℤ) ^ m + 1) ∣ (p : ℤ) * M (j + 1) := by
        rw [hrecM j, hPfac]
        exact dvd_add ih ⟨(e (j % (2 * m)) : ℤ) * ((p : ℤ) ^ m - 1), by ring⟩
      exact hcop.dvd_of_dvd_mul_left h1
  have hstep : ∀ t j, ((p : ℤ) ^ (2 * m) - 1) ∣ (p : ℤ) ^ t * M (j + t) - M j := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t ih =>
      intro j
      obtain ⟨c, hc⟩ := ih j
      refine ⟨c + (p : ℤ) ^ t * (e ((j + t) % (2 * m)) : ℤ), ?_⟩
      have h1 := hrecM (j + t)
      rw [show j + (t + 1) = j + t + 1 by omega, pow_succ]
      linear_combination hc + (p : ℤ) ^ t * h1
  have hMm : ∀ j, ((p : ℤ) ^ (2 * m) - 1) ∣ M (j + m) - M j := by
    intro j
    obtain ⟨c, hc⟩ := hMdvd (j + m)
    have h1 : M (j + m) - M j =
        ((p : ℤ) ^ m * M (j + m) - M j) - ((p : ℤ) ^ (2 * m) - 1) * c := by
      rw [hPfac, hc]
      ring
    rw [h1]
    exact dvd_sub (hstep m j) (Dvd.intro _ rfl)
  -- quotients and remainders
  obtain ⟨n, hndef⟩ : ∃ n : ℕ → ℤ, n = fun j ↦ (M j - 1) / ((p : ℤ) ^ (2 * m) - 1) := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℤ, φ = fun j ↦ (M j - 1) % ((p : ℤ) ^ (2 * m) - 1) + 1 := ⟨_, rfl⟩
  have hφ : ∀ j, M j = φ j + ((p : ℤ) ^ (2 * m) - 1) * n j := by
    intro j
    have h1 := Int.emod_add_mul_ediv (M j - 1) ((p : ℤ) ^ (2 * m) - 1)
    rw [hφdef, hndef]
    linarith
  have hφ1 : ∀ j, 1 ≤ φ j := by
    intro j
    have h1 := Int.emod_nonneg (M j - 1) hP.ne'
    rw [hφdef]
    linarith
  have hφP : ∀ j, φ j ≤ (p : ℤ) ^ (2 * m) - 1 := by
    intro j
    have h1 := Int.emod_lt_of_pos (M j - 1) hP
    rw [hφdef]
    show (M j - 1) % ((p : ℤ) ^ (2 * m) - 1) + 1 ≤ _
    omega
  have hn0 : ∀ j, 0 ≤ n j := by
    intro j
    rw [hndef]
    exact Int.ediv_nonneg (by linarith [hMpos j]) hP.le
  have hnmod : ∀ j, n (j % (2 * m)) = n j := by
    intro j
    rw [hndef]
    simp only [hMmod]
  have hnmod1 : ∀ j, n (j % (2 * m) + 1) = n (j + 1) := by
    intro j
    rw [hndef]
    simp only [hMmod1]
  have hφmod : ∀ j, φ (j % (2 * m)) = φ j := by
    intro j
    rw [hφdef]
    simp only [hMmod]
  have hφm : ∀ j, φ (j + m) = φ j := by
    intro j
    have h1 : (M (j + m) - 1 - (M j - 1)) % ((p : ℤ) ^ (2 * m) - 1) = 0 := by
      rw [show M (j + m) - 1 - (M j - 1) = M (j + m) - M j by ring]
      exact Int.emod_eq_zero_of_dvd (hMm j)
    have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
    rw [hφdef]
    show (M (j + m) - 1) % ((p : ℤ) ^ (2 * m) - 1) + 1 = (M j - 1) % ((p : ℤ) ^ (2 * m) - 1) + 1
    rw [h2]
  -- the digits
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℤ, g = fun j ↦ (e (j % (2 * m)) : ℤ) + n j - p * n (j + 1) :=
    ⟨_, rfl⟩
  have hPg : ∀ j, ((p : ℤ) ^ (2 * m) - 1) * g j = p * φ (j + 1) - φ j := by
    intro j
    rw [hgdef]
    linear_combination (-1 : ℤ) * hrecM j + (p : ℤ) * hφ (j + 1) - hφ j
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    by_contra hneg
    have h1 : ((p : ℤ) ^ (2 * m) - 1) * g j ≤ ((p : ℤ) ^ (2 * m) - 1) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) hP.le
    have h2 : 0 < (p : ℤ) * φ (j + 1) := mul_pos (by linarith) (by linarith [hφ1 (j + 1)])
    linarith [hPg j, hφP j]
  have hgmod : ∀ j, g (j % (2 * m)) = g j := by
    intro j
    rw [hgdef]
    simp only [Nat.mod_mod, hnmod, hnmod1]
  have hgm : ∀ j, g (j + m) = g j := by
    intro j
    have h1 := hPg (j + m)
    rw [show j + m + 1 = j + 1 + m by omega, hφm, hφm, ← hPg j] at h1
    exact mul_left_cancel₀ hP.ne' h1
  -- sums over a period
  have hφper : φ (2 * m) = φ 0 := by rw [← hφmod (2 * m), Nat.mod_self]
  have hsumg : ((p : ℤ) ^ (2 * m) - 1) * ∑ j ∈ range (2 * m), g j =
      ((p : ℤ) - 1) * ∑ j ∈ range (2 * m), φ j := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hPg j, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_range_succ_of_periodic φ (2 * m) hφper]
    ring
  have hsplitφ : ∑ j ∈ range (2 * m), φ j = 2 * ∑ j ∈ range m, φ j := by
    have h1 : ∑ x ∈ range m, φ (m + x) = ∑ x ∈ range m, φ x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [add_comm m x, hφm x]
    rw [two_mul m, Finset.sum_range_add, h1, two_mul]
  have hsplitg : ∑ j ∈ range (2 * m), g j = 2 * ∑ j ∈ range m, g j := by
    have h1 : ∑ x ∈ range m, g (m + x) = ∑ x ∈ range m, g x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [add_comm m x, hgm x]
    rw [two_mul m, Finset.sum_range_add, h1, two_mul]
  have hhalf : ((p : ℤ) ^ (2 * m) - 1) * ∑ j ∈ range m, g j = ((p : ℤ) - 1) * ∑ j ∈ range m, φ j := by
    rw [hsplitg, hsplitφ] at hsumg
    linarith
  have hφpos : 0 < ∑ j ∈ range m, φ j :=
    Finset.sum_pos (fun j _ ↦ by linarith [hφ1 j]) ⟨0, Finset.mem_range.mpr hm⟩
  have hgpos : 0 < ∑ j ∈ range m, g j := by
    by_contra hneg
    have h1 := mul_nonpos_of_nonneg_of_nonpos hP.le (not_lt.mp hneg)
    have h2 : 0 < ((p : ℤ) - 1) * ∑ j ∈ range m, φ j := mul_pos (by linarith) hφpos
    linarith
  refine ⟨g, n, hg0, hn0, hgmod, hnmod, hgm, ?_, hgpos, ?_⟩
  · intro j
    rw [hgdef]
    ring
  · intro b bZ hbZ hbc
    have hbm : ∀ x ∈ range m, bZ (m + x) = 1 - bZ x := by
      intro x hx
      have hx' : x < m := Finset.mem_range.mp hx
      have h1 := hbc x
      rw [Nat.mod_eq_of_lt (by omega : x + m < 2 * m), Nat.mod_eq_of_lt (by omega : x < 2 * m),
        hbZ, hbZ] at h1
      rw [add_comm m x]
      exact_mod_cast h1
    have hbφ : ∑ j ∈ range (2 * m), bZ j * φ j = ∑ j ∈ range m, φ j := by
      rw [two_mul m, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hbm x hx, add_comm m x, hφm x]
      ring
    have hZ : ((p : ℤ) - 1) * ∑ j ∈ range (2 * m), bZ j * M j =
        ((p : ℤ) ^ (2 * m) - 1) *
          (∑ j ∈ range m, g j + ((p : ℤ) - 1) * ∑ j ∈ range (2 * m), bZ j * n j) := by
      have h1 : ∑ j ∈ range (2 * m), bZ j * M j =
          ∑ j ∈ range (2 * m), bZ j * φ j +
            ((p : ℤ) ^ (2 * m) - 1) * ∑ j ∈ range (2 * m), bZ j * n j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hφ j]
        ring
      rw [h1, hbφ]
      linear_combination (-1 : ℤ) * hhalf
    have hw := weight_radius_eq hp hh b e
    rw [← hMdef] at hw
    have hbM : ∑ j ∈ range (2 * m), b j * (M j : ℚ) =
        ((∑ j ∈ range (2 * m), bZ j * M j : ℤ) : ℚ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hbZ, Int.cast_mul]
    have hZq : (((p : ℤ) - 1) * ∑ j ∈ range (2 * m), bZ j * M j : ℚ) =
        (((p : ℤ) ^ (2 * m) - 1) *
          (∑ j ∈ range m, g j + ((p : ℤ) - 1) * ∑ j ∈ range (2 * m), bZ j * n j) : ℤ) := by
      rw [← hZ]
      push_cast
      ring
    have hPq : ((p : ℚ) ^ (2 * m) - 1) ≠ 0 := by
      have h1 : (((p : ℤ) ^ (2 * m) - 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
      push_cast at h1
      exact h1
    apply mul_left_cancel₀ hPq
    rw [hbM] at hw
    push_cast at hZq hw ⊢
    linear_combination ((p : ℚ) - 1) * hw + hZq

/-- **The first weight on an inert orbit, every `p ≥ 2`.** If `p ^ m + 1` divides the value `N ≠ 0` of `e`, the
weight is at least `1 / (p - 1)`. -/
theorem inv_le_weight_of_dvd (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, 0 ≤ bZ k)
    (hbc : ∀ k, b ((k + m) % (2 * m)) = 1 - b (k % (2 * m))) (e : ℕ → ℕ)
    (hdvd : ((p : ℤ) ^ m + 1) ∣ ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i)
    (hne : ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i ≠ 0) :
    1 / ((p : ℚ) - 1) ≤ ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i := by
  obtain ⟨g, n, -, hn0, -, -, -, -, hgpos, hw⟩ := exists_digits hp hm e hdvd hne
  have hw' := hw b bZ hbZ hbc
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have h1 : (1 : ℚ) ≤ ((∑ j ∈ range m, g j : ℤ) : ℚ) := by exact_mod_cast hgpos
  have h2 : (0 : ℚ) ≤ ((∑ j ∈ range (2 * m), bZ j * n j : ℤ) : ℚ) := by
    exact_mod_cast Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (hn0 j)
  rw [div_le_iff₀ hp1, mul_comm]
  nlinarith

private theorem natCast_inj_of_lt {h x y : ℕ} (hx : x < h) (hy : y < h) :
    (x : ZMod h) = (y : ZMod h) ↔ x = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- The combinatorial core on `ℤ / 2 m`: marks `B` exchanged with their complements by the shift by `m`,
quotients `n` vanishing on the marks, exponents `E` vanishing off the marks, `E j = g j + p · n (j + 1) - n j`,
and the digits `g` equal to `1` at `u₀`, `u₀ + m` and `0` elsewhere. Then `E` is a coupling. -/
private theorem coupling_core {m : ℕ} (hm : 0 < m) (B g n E : ZMod (2 * m) → ℤ)
    (hB : ∀ j, B j = 0 ∨ B j = 1) (hBm : ∀ j, B (j + (m : ZMod (2 * m))) = 1 - B j)
    (hn : ∀ j, B j = 1 → n j = 0) (hE : ∀ j, B j = 0 → E j = 0)
    (hrec : ∀ j, E j = g j + p * n (j + 1) - n j)
    (u₀ : ZMod (2 * m)) (hg₀ : g u₀ = 1) (hg₁ : g (u₀ + (m : ZMod (2 * m))) = 1)
    (hg : ∀ v, v ≠ u₀ → v ≠ u₀ + (m : ZMod (2 * m)) → g v = 0) :
    ∃ (i : ZMod (2 * m)) (a : ℕ), 1 ≤ a ∧ a ≤ m ∧ B i = 1 ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ a → B (i + (s : ZMod (2 * m))) = 0) ∧
      ∀ k, E k = (if k = i then (p : ℤ) ^ a else 0) +
        (if k = i + (a : ZMod (2 * m)) + (m : ZMod (2 * m)) then 1 else 0) := by
  classical
  have h2m : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
  have hmm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← h2m]
    push_cast
    ring
  have hcast0 : ∀ x : ℕ, 0 < x → x < 2 * m → (x : ZMod (2 * m)) ≠ 0 := by
    intro x h0 hx h
    rw [← Nat.cast_zero] at h
    have := (natCast_inj_of_lt hx (by omega : 0 < 2 * m)).mp h
    omega
  have hcastm : ∀ x : ℕ, x < 2 * m → x ≠ m → (x : ZMod (2 * m)) ≠ m := by
    intro x hx hne h
    exact hne ((natCast_inj_of_lt hx (by omega : m < 2 * m)).mp h)
  -- the unmarked index with digit `1`
  obtain ⟨u, hBu, hgu, hgum, hgv⟩ : ∃ u, B u = 0 ∧ g u = 1 ∧ g (u + (m : ZMod (2 * m))) = 1 ∧
      ∀ v, v ≠ u → v ≠ u + (m : ZMod (2 * m)) → g v = 0 := by
    rcases hB u₀ with h0 | h1
    · exact ⟨u₀, h0, hg₀, hg₁, hg⟩
    · have hback : u₀ + (m : ZMod (2 * m)) + m = u₀ := by rw [add_assoc, hmm, add_zero]
      refine ⟨u₀ + m, by rw [hBm, h1]; ring, hg₁, by rw [hback]; exact hg₀, ?_⟩
      intro v hv1 hv2
      rw [hback] at hv2
      exact hg v hv2 hv1
  have hBum : B (u + (m : ZMod (2 * m))) = 1 := by rw [hBm, hBu]; ring
  have hBusub : B (u - (m : ZMod (2 * m))) = 1 := by
    have h1 := hBm (u - (m : ZMod (2 * m)))
    rw [sub_add_cancel, hBu] at h1
    linarith
  -- the mark before `u`
  have hex : ∃ a : ℕ, 1 ≤ a ∧ B (u - (a : ZMod (2 * m))) = 1 := ⟨m, hm, hBusub⟩
  obtain ⟨a, ⟨ha1, haB⟩, hmin⟩ : ∃ a : ℕ, (1 ≤ a ∧ B (u - (a : ZMod (2 * m))) = 1) ∧
      ∀ a' < a, ¬ (1 ≤ a' ∧ B (u - (a' : ZMod (2 * m))) = 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun a' h ↦ Nat.find_min hex h⟩
  have ham : a ≤ m := by
    by_contra hlt
    exact hmin m (by omega) ⟨hm, hBusub⟩
  have hun : ∀ t : ℕ, t < a → B (u - (t : ZMod (2 * m))) = 0 := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, Nat.cast_zero, sub_zero]
      exact hBu
    · rcases hB (u - (t : ZMod (2 * m))) with h | h
      · exact h
      · exact absurd ⟨h0, h⟩ (hmin t ht)
  -- quotients vanish before a mark when the digits vanish
  have hZ : ∀ d : ℕ, ∀ j, B (j + (d : ZMod (2 * m))) = 1 →
      (∀ s : ℕ, s < d → B (j + (s : ZMod (2 * m))) = 0 ∧ g (j + (s : ZMod (2 * m))) = 0) →
      n j = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hj _
      rw [Nat.cast_zero, add_zero] at hj
      exact hn j hj
    | succ d ih =>
      intro j hj hs
      have h0 := hs 0 (by omega)
      rw [Nat.cast_zero, add_zero] at h0
      have hn1 : n (j + 1) = 0 := by
        refine ih (j + 1) ?_ fun s hsd ↦ ?_
        · rw [show j + 1 + (d : ZMod (2 * m)) = j + ((d + 1 : ℕ) : ZMod (2 * m)) by push_cast; ring]
          exact hj
        · rw [show j + 1 + (s : ZMod (2 * m)) = j + ((s + 1 : ℕ) : ZMod (2 * m)) by push_cast; ring]
          exact hs (s + 1) (by omega)
      have h1 := hrec j
      rw [hE j h0.1, h0.2, hn1] at h1
      linarith
  -- the quotient after `u`
  have hnu1 : n (u + 1) = 0 := by
    have hBm1 : B (u + 1 + ((m - 1 : ℕ) : ZMod (2 * m))) = 1 := by
      rw [show u + 1 + ((m - 1 : ℕ) : ZMod (2 * m)) = u + m by rw [Nat.cast_sub hm]; push_cast; ring]
      exact hBum
    have hex2 : ∃ d : ℕ, B (u + 1 + (d : ZMod (2 * m))) = 1 := ⟨m - 1, hBm1⟩
    obtain ⟨d, hd, hdmin⟩ : ∃ d : ℕ, B (u + 1 + (d : ZMod (2 * m))) = 1 ∧
        ∀ d' < d, ¬ B (u + 1 + (d' : ZMod (2 * m))) = 1 :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun d' h ↦ Nat.find_min hex2 h⟩
    have hdm : d ≤ m - 1 := by
      by_contra hlt
      exact hdmin (m - 1) (by omega) hBm1
    refine hZ d (u + 1) hd fun s hs ↦ ⟨?_, ?_⟩
    · rcases hB (u + 1 + (s : ZMod (2 * m))) with h | h
      · exact h
      · exact absurd h (hdmin s hs)
    · have hidx : u + 1 + (s : ZMod (2 * m)) = u + ((s + 1 : ℕ) : ZMod (2 * m)) := by
        push_cast; ring
      rw [hidx]
      refine hgv _ (fun h ↦ ?_) (fun h ↦ ?_)
      · exact hcast0 (s + 1) (by omega) (by omega) (add_left_cancel (h.trans (add_zero u).symm))
      · exact hcastm (s + 1) (by omega) (by omega) (add_left_cancel h)
  have hnu : n u = 1 := by
    have h1 := hrec u
    rw [hE u hBu, hgu, hnu1] at h1
    linarith
  -- the quotients on the run before `u`
  have hpow : ∀ t : ℕ, t < a → n (u - (t : ZMod (2 * m))) = (p : ℤ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.cast_zero, sub_zero, pow_zero]
      exact hnu
    | succ t ih =>
      intro ht
      have hB0 := hun (t + 1) ht
      have hg0 : g (u - ((t + 1 : ℕ) : ZMod (2 * m))) = 0 := by
        refine hgv _ (fun h ↦ ?_) (fun h ↦ ?_)
        · exact hcast0 (t + 1) (by omega) (by omega) (sub_eq_self.mp h)
        · refine hcast0 (t + 1 + m) (by omega) (by omega) ?_
          push_cast at h ⊢
          linear_combination (-1 : ZMod (2 * m)) * h
      have h1 := hrec (u - ((t + 1 : ℕ) : ZMod (2 * m)))
      rw [show u - ((t + 1 : ℕ) : ZMod (2 * m)) + 1 = u - (t : ZMod (2 * m)) by push_cast; ring,
        hE _ hB0, hg0, ih (by omega)] at h1
      rw [pow_succ]
      linarith
  have hni1 : n (u - (a : ZMod (2 * m)) + 1) = (p : ℤ) ^ (a - 1) := by
    rw [show u - (a : ZMod (2 * m)) + 1 = u - ((a - 1 : ℕ) : ZMod (2 * m)) by
      rw [Nat.cast_sub ha1]; push_cast; ring]
    exact hpow (a - 1) (by omega)
  have hpa : (p : ℤ) * (p : ℤ) ^ (a - 1) = (p : ℤ) ^ a := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨u - (a : ZMod (2 * m)), a, ha1, ham, haB, ?_, ?_⟩
  · intro s hs1 hsa
    rw [show u - (a : ZMod (2 * m)) + (s : ZMod (2 * m)) = u - ((a - s : ℕ) : ZMod (2 * m)) by
      rw [Nat.cast_sub hsa]; ring]
    exact hun (a - s) (by omega)
  · intro k
    rw [show u - (a : ZMod (2 * m)) + (a : ZMod (2 * m)) + (m : ZMod (2 * m)) = u + m by ring]
    rcases hB k with hBk | hBk
    · have hk1 : k ≠ u - (a : ZMod (2 * m)) := by
        rintro rfl
        rw [haB] at hBk
        omega
      have hk2 : k ≠ u + (m : ZMod (2 * m)) := by
        rintro rfl
        rw [hBum] at hBk
        omega
      rw [hE k hBk]
      simp [hk1, hk2]
    · have hgk : g k = if k = u + (m : ZMod (2 * m)) then 1 else 0 := by
        by_cases hk : k = u + (m : ZMod (2 * m))
        · rw [hk]
          simpa using hgum
        · simp only [hk, ↓reduceIte]
          refine hgv k ?_ hk
          rintro rfl
          rw [hBu] at hBk
          omega
      have hnk1 : n (k + 1) = if k = u - (a : ZMod (2 * m)) then (p : ℤ) ^ (a - 1) else 0 := by
        by_cases hki : k = u - (a : ZMod (2 * m))
        · rw [hki]
          simpa using hni1
        · simp only [hki, ↓reduceIte]
          have hend : k + 1 + ((2 * m - 1 : ℕ) : ZMod (2 * m)) = k := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), h2m]
            push_cast
            ring
          have hex3 : ∃ d : ℕ, B (k + 1 + (d : ZMod (2 * m))) = 1 := ⟨2 * m - 1, by rw [hend]; exact hBk⟩
          obtain ⟨d, hd, hdmin⟩ : ∃ d : ℕ, B (k + 1 + (d : ZMod (2 * m))) = 1 ∧
              ∀ d' < d, ¬ B (k + 1 + (d' : ZMod (2 * m))) = 1 :=
            ⟨Nat.find hex3, Nat.find_spec hex3, fun d' h ↦ Nat.find_min hex3 h⟩
          have hBs : ∀ s : ℕ, s < d → B (k + 1 + (s : ZMod (2 * m))) = 0 := by
            intro s hs
            rcases hB (k + 1 + (s : ZMod (2 * m))) with h | h
            · exact h
            · exact absurd h (hdmin s hs)
          refine hZ d (k + 1) hd fun s hs ↦ ⟨hBs s hs, ?_⟩
          by_contra hgs
          have hv : k + 1 + (s : ZMod (2 * m)) = u := by
            by_contra hvu
            refine hgs (hgv _ hvu fun hvm ↦ ?_)
            have h1 := hBs s hs
            rw [hvm, hBum] at h1
            omega
          rcases lt_trichotomy (s + 1) a with hlt | heq | hgt
          · have h1 := hun (s + 1) hlt
            rw [show u - ((s + 1 : ℕ) : ZMod (2 * m)) = k by rw [← hv]; push_cast; ring, hBk] at h1
            omega
          · apply hki
            rw [← hv, ← heq]
            push_cast
            ring
          · have h1 := hBs (s - a) (by omega)
            rw [show k + 1 + ((s - a : ℕ) : ZMod (2 * m)) = u - (a : ZMod (2 * m)) by
              rw [← hv, Nat.cast_sub (by omega : a ≤ s)]; ring, haB] at h1
            omega
      have h1 := hrec k
      rw [hgk, hnk1, hn k hBk] at h1
      rw [h1]
      split_ifs <;> simp [hpa, add_comm]

/-- **Equality at the first weight: only the couplings.** On an inert orbit of length `2 m` with marks `0, 1`
exchanged with their complements by the shift by `m`, let `e` be supported on the marks, with value divisible by
`p ^ m + 1` and weight `1 / (p - 1)`. Then there are a marked index `i` and `1 ≤ a ≤ m` such that the `a` indices
after `i` are unmarked and `e = p ^ a · [i] + [i + a + m]`: the monomial is `x_i ^ (p ^ a) · x_{c F^a i}`. -/
theorem eq_coupling_of_weight_eq (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, bZ k = 0 ∨ bZ k = 1)
    (hbc : ∀ k, b ((k + m) % (2 * m)) = 1 - b (k % (2 * m))) (e : ℕ → ℕ)
    (hsupp : ∀ i < 2 * m, bZ i = 0 → e i = 0)
    (hdvd : ((p : ℤ) ^ m + 1) ∣ ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i)
    (hW : ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i = 1 / ((p : ℚ) - 1)) :
    ∃ i < 2 * m, ∃ a : ℕ, 1 ≤ a ∧ a ≤ m ∧ bZ i = 1 ∧
      (∀ s, 1 ≤ s → s ≤ a → bZ ((i + s) % (2 * m)) = 0) ∧
      ∀ j < 2 * m, e j = (if j = i then p ^ a else 0) + (if j = (i + a + m) % (2 * m) then 1 else 0) := by
  have hh : 0 < 2 * m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpZ : (1 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have hb0 : ∀ k, 0 ≤ bZ k := fun k ↦ by rcases hb k with h | h <;> omega
  -- the value is not zero
  have hne : ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i ≠ 0 := by
    intro h0
    have hz : ∀ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _)).mp h0
    have hz' : ∀ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i = 0 := by
      intro i hi
      have h1 := hz i hi
      have h2 : ((p : ℤ) ^ i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
      have h3 : (e i : ℤ) = 0 := (mul_eq_zero.mp h1).resolve_right h2
      have h4 : e i = 0 := by exact_mod_cast h3
      rw [h4, Nat.cast_zero, zero_mul]
    rw [Finset.sum_eq_zero hz'] at hW
    exact absurd hW (ne_of_lt (one_div_pos.mpr hp1))
  obtain ⟨g, n, hg0, hn0, hgmod, hnmod, hgm, hrec, hgpos, hw⟩ := exists_digits hp hm e hdvd hne
  have hw' := hw b bZ hbZ hbc
  rw [hW, mul_one_div_cancel (ne_of_gt hp1)] at hw'
  have hwZ : (1 : ℤ) = ∑ j ∈ range m, g j + ((p : ℤ) - 1) * ∑ j ∈ range (2 * m), bZ j * n j := by
    exact_mod_cast hw'
  have hS0 : 0 ≤ ∑ j ∈ range (2 * m), bZ j * n j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb0 j) (hn0 j)
  have hS : ∑ j ∈ range (2 * m), bZ j * n j = 0 := by nlinarith
  have hG : ∑ j ∈ range m, g j = 1 := by
    rw [hS, mul_zero, add_zero] at hwZ
    exact hwZ.symm
  have hbn : ∀ j < 2 * m, bZ j * n j = 0 := fun j hj ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hb0 j) (hn0 j)).mp hS j
      (Finset.mem_range.mpr hj)
  -- the one digit
  obtain ⟨j0, hj0m, hgj0, hgother⟩ : ∃ j0 < m, g j0 = 1 ∧ ∀ j < m, j ≠ j0 → g j = 0 := by
    have hex : ∃ j0 ∈ range m, g j0 ≠ 0 := by
      by_contra hc
      have hc' : ∀ j ∈ range m, g j = 0 := fun j hj ↦ by
        by_contra h
        exact hc ⟨j, hj, h⟩
      rw [Finset.sum_eq_zero hc'] at hG
      omega
    obtain ⟨j0, hj0, hne0⟩ := hex
    have h1 := Finset.add_sum_erase (range m) g hj0
    have h2 : 0 ≤ ∑ j ∈ (range m).erase j0, g j := Finset.sum_nonneg fun j _ ↦ hg0 j
    have h3 : 1 ≤ g j0 := by
      have := hg0 j0
      omega
    have h4 : ∑ j ∈ (range m).erase j0, g j = 0 := by omega
    refine ⟨j0, Finset.mem_range.mp hj0, by omega, fun j hj hjne ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hg0 j).mp h4 j
      (Finset.mem_erase.mpr ⟨hjne, Finset.mem_range.mpr hj⟩)
  -- transfer to `ZMod (2 * m)`
  have hval1 : ∀ k : ZMod (2 * m), (k + 1).val = (k.val + 1) % (2 * m) := by
    intro k
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hvaln : ∀ (k : ZMod (2 * m)) (x : ℕ), (k + (x : ZMod (2 * m))).val = (k.val + x) % (2 * m) := by
    intro k x
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hvalc : ∀ x : ℕ, x < 2 * m → ((x : ℕ) : ZMod (2 * m)).val = x := by
    intro x hx
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have hlt : ∀ k : ZMod (2 * m), k.val < 2 * m := fun k ↦ ZMod.val_lt k
  have hcore := coupling_core (p := p) hm (fun k ↦ bZ k.val) (fun k ↦ g k.val) (fun k ↦ n k.val)
    (fun k ↦ (e k.val : ℤ)) (fun k ↦ hb _)
    (fun k ↦ by
      have h1 := hbc k.val
      rw [Nat.mod_eq_of_lt (hlt k), hbZ, hbZ] at h1
      show bZ (k + (m : ZMod (2 * m))).val = 1 - bZ k.val
      rw [hvaln]
      exact_mod_cast h1)
    (fun k hk ↦ by
      have h1 := hbn k.val (hlt k)
      rw [show bZ k.val = 1 from hk, one_mul] at h1
      exact h1)
    (fun k hk ↦ by
      have h1 := hsupp k.val (hlt k) hk
      show (e k.val : ℤ) = 0
      rw [h1, Nat.cast_zero])
    (fun k ↦ by
      have h1 := hrec k.val
      rw [Nat.mod_eq_of_lt (hlt k)] at h1
      show (e k.val : ℤ) = g k.val + p * n (k + 1).val - n k.val
      rw [hval1, hnmod]
      exact h1)
    (j0 : ZMod (2 * m))
    (by
      show g ((j0 : ℕ) : ZMod (2 * m)).val = 1
      rw [hvalc j0 (by omega)]
      exact hgj0)
    (by
      show g (((j0 : ℕ) : ZMod (2 * m)) + (m : ZMod (2 * m))).val = 1
      rw [hvaln, hvalc j0 (by omega), Nat.mod_eq_of_lt (by omega), hgm]
      exact hgj0)
    (by
      intro v hv1 hv2
      show g v.val = 0
      by_cases hvm : v.val < m
      · refine hgother _ hvm fun h ↦ hv1 ?_
        rw [← h, ZMod.natCast_zmod_val]
      · obtain ⟨x, hx⟩ : ∃ x, v.val = x + m := ⟨v.val - m, by omega⟩
        have hxm : x < m := by have := hlt v; omega
        rw [hx, hgm]
        refine hgother _ hxm fun h ↦ hv2 ?_
        rw [← h, ← Nat.cast_add, ← hx, ZMod.natCast_zmod_val])
  obtain ⟨i, a, ha1, ham, hBi, hun, hEk⟩ := hcore
  refine ⟨i.val, hlt i, a, ha1, ham, hBi, ?_, ?_⟩
  · intro s hs1 hsa
    have h1 := hun s hs1 hsa
    rw [hvaln] at h1
    exact h1
  · intro j hj
    have h1 := hEk (j : ZMod (2 * m))
    rw [hvalc j hj] at h1
    have hc1 : ((j : ZMod (2 * m)) = i) ↔ j = i.val := by
      constructor
      · intro h
        rw [← h, hvalc j hj]
      · intro h
        rw [h, ZMod.natCast_zmod_val]
    have hc2 : ((j : ZMod (2 * m)) = i + (a : ZMod (2 * m)) + (m : ZMod (2 * m))) ↔
        j = (i.val + a + m) % (2 * m) := by
      have h2 : i + (a : ZMod (2 * m)) + (m : ZMod (2 * m)) = ((i.val + a + m : ℕ) : ZMod (2 * m)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [h2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj]
    simp only [hc1, hc2] at h1
    have h3 : ((e j : ℕ) : ℤ) = (((if j = i.val then p ^ a else 0) +
        (if j = (i.val + a + m) % (2 * m) then 1 else 0) : ℕ) : ℤ) := by
      rw [h1]
      push_cast
      rfl
    exact_mod_cast h3

end New.CarryWeight
