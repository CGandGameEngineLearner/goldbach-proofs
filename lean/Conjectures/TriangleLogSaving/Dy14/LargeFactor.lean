import Conjectures.TriangleLogSaving.Dy14.WindowMean
import Conjectures.TriangleLogSaving.Dy14.Scale

/-! Uniqueness above the square root and stability under multiplication by
    a product of marked primes. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior
variable {P Q : Finset ℕ} {w u : ℕ → ℝ} {s : ℝ} {N n p q : ℕ}

theorem root_lt_iff :
    (N : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ) ↔ N < p ^ 2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast Iff.rfl

theorem large_unique (hn : 1 ≤ n) (hnN : n ≤ N)
    (hp : p.Prime) (hq : q.Prime) (hd : p ∣ n) (he : q ∣ n)
    (hpN : N < p ^ 2) (hqN : N < q ^ 2) : p = q := by
  by_contra h
  have hc := (Nat.coprime_primes hp hq).mpr h
  have hle := (Nat.le_of_dvd hn (hc.mul_dvd_of_dvd_of_dvd hd he)).trans hnN
  rcases le_total p q with h' | h'
  · exact hpN.not_ge (by rw [sq]; exact (Nat.mul_le_mul_left p h').trans hle)
  · exact hqN.not_ge (by rw [sq]; exact (Nat.mul_le_mul_right q h').trans hle)

theorem score_filter (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    score P w n = ∑ p ∈ P.filter (fun p => p ∣ n), w p := by
  rw [score, sum_filter]

theorem score_as_factors (hP : ∀ p ∈ P, p.Prime) (hn : 1 ≤ n) (w : ℕ → ℝ) :
    score P w n = ∑ p ∈ n.primeFactors.filter (fun p => p ∈ P), w p := by
  rw [score_filter]
  have heq : P.filter (fun p => p ∣ n) = n.primeFactors.filter (fun p => p ∈ P) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨hP p h.1, h.2, Nat.ne_of_gt hn⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2.1⟩⟩
  rw [heq]

theorem score_nonneg (hw : ∀ p ∈ P, 0 ≤ w p) (n : ℕ) : 0 ≤ score P w n := by
  rw [score_filter]
  exact sum_nonneg fun p hp => hw _ (mem_filter.mp hp).1

theorem mass_nonneg (hw : ∀ p ∈ P, 0 ≤ w p) : 0 ≤ mass P w :=
  sum_nonneg fun p hp => div_nonneg (hw p hp) (Nat.cast_nonneg p)

theorem score_single (hP : PrimeBand s N P) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hp : p ∈ P) (hd : p ∣ n) (w : ℕ → ℝ) : score P w n = w p := by
  rw [score_filter, sum_eq_single_of_mem p (mem_filter.mpr ⟨hp, hd⟩)]
  intro q hq hne
  obtain ⟨hq, hdq⟩ := mem_filter.mp hq
  exact (hne (large_unique hn hnN (hP q hq).1 (hP p hp).1 hdq hd
    (hP q hq).2.1 (hP p hp).2.1)).elim

theorem score_zero (h : ¬ ∃ p ∈ P, p ∣ n) (w : ℕ → ℝ) : score P w n = 0 := by
  exact sum_eq_zero fun p hp => ite_eq_right (fun hd => h ⟨p, hp, hd⟩)

theorem score_le_one (hP : PrimeBand s N P) (hw : ∀ p ∈ P, w p ≤ 1)
    (hn : 1 ≤ n) (hnN : n ≤ N) : score P w n ≤ 1 := by
  by_cases h : ∃ p ∈ P, p ∣ n
  · obtain ⟨p, hp, hd⟩ := h
    rw [score_single hP hn hnN hp hd]
    exact hw p hp
  rw [score_zero h]
  exact zero_le_one

theorem score_sq (hP : PrimeBand s N P) (hn : 1 ≤ n) (hnN : n ≤ N) (w : ℕ → ℝ) :
    score P w n ^ 2 = score P (fun p => w p ^ 2) n := by
  by_cases h : ∃ p ∈ P, p ∣ n
  · obtain ⟨p, hp, hd⟩ := h
    rw [score_single hP hn hnN hp hd, score_single hP hn hnN hp hd]
  rw [score_zero h, score_zero h, sq, zero_mul]

theorem score_mul_small (hP : PrimeBand s N P)
    (hz : zz zeta N ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    {a : ℕ} (ha : 1 ≤ a) (ha' : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz zeta N)
    (n : ℕ) (w : ℕ → ℝ) : score P w (a * n) = score P w n := by
  refine sum_congr rfl fun p hp => ?_
  have hpp := (hP p hp).1
  have hnd : ¬p ∣ a := by
    intro hd
    have hle := ha' p (Nat.mem_primeFactors.mpr ⟨hpp, hd, Nat.ne_of_gt ha⟩)
    exact (root_lt_iff.mpr (hP p hp).2.1).not_ge (hle.trans hz)
  simp only [hpp.dvd_mul, hnd, false_or]

theorem centered_stable (hP : PrimeBand s N P)
    (hz : zz zeta N ≤ (N : ℝ) ^ (1 / 2 : ℝ)) (w : ℕ → ℝ) :
    Stable N (centered N P w) := by
  intro a n ha hn hle _ _ hpf
  have hnN : n ≤ N := (Nat.le_mul_of_pos_left n ha).trans hle
  rw [centered, ite_eq_left ⟨Nat.mul_pos ha hn, hle⟩, centered, ite_eq_left ⟨hn, hnN⟩,
    score_mul_small hP hz ha hpf]

theorem centered_bound (hP : PrimeBand s N P) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    (hm : mass P w ≤ 1) (n : ℕ) : |centered N P w n| ≤ 1 := by
  rw [centered]
  split_ifs with h
  · have hw0 : ∀ p ∈ P, 0 ≤ w p := fun p hp => (hw p hp).1
    have h0 := score_nonneg hw0 n
    have h1 := score_le_one hP (fun p hp => (hw p hp).2) h.1 h.2
    have h2 := mass_nonneg hw0
    rw [abs_le]
    constructor <;> linarith
  simp

theorem mean_centered (hN : Dyadic N) (P : Finset ℕ) (w : ℕ → ℝ) :
    mean N (centered N P w) = mean N (score P w) - mass P w * density N := by
  rw [← mean_const, ← mean_sub]
  apply mean_congr hN
  intro m hm
  obtain ⟨h1, h2⟩ := central_range hN hm
  exact ite_eq_left ⟨h1, h2.le⟩

end TriangleDensity
