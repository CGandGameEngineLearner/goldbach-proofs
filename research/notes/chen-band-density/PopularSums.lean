import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Factors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace GoldbachResearch.ChenDensity

/-- Number of ordered representations of n in the specified short and long blocks. -/
def representations (A B : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ B).filter (fun x => x.1 + x.2 = n)).card

/-- If every pair lands in the target set, its first moment is the product of the
two block sizes. This counts ordered pairs even if the two blocks overlap. -/
theorem firstMoment (A B D : Finset ℕ)
    (h : ∀ p ∈ A, ∀ q ∈ B, p + q ∈ D) :
    ∑ n ∈ D, representations A B n = A.card * B.card := by
  rw [← Finset.card_product]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.1 + x.2)
    (s := A ×ˢ B) (t := D) fun x hx =>
      h x.1 (Finset.mem_product.mp hx).1 x.2 (Finset.mem_product.mp hx).2).symm

/-- A lower first moment and an upper second moment give a numerical lower bound
for the number of targets with more than t representations. -/
theorem popularMoment (D : Finset ℕ) (r : ℕ → ℝ) {t mass energy : ℝ}
    (ht : 0 ≤ t) (hmass : mass ≤ ∑ n ∈ D, r n)
    (henergy : ∑ n ∈ D, (r n) ^ 2 ≤ energy)
    (hmargin : 0 ≤ mass - D.card * t) :
    (mass - D.card * t) ^ 2 ≤ ((D.filter (fun n => t < r n)).card : ℝ) * energy := by
  classical
  let P := D.filter (fun n => t < r n)
  let Q := D.filter (fun n => ¬ t < r n)
  have hsplit : (∑ n ∈ P, r n) + (∑ n ∈ Q, r n) = ∑ n ∈ D, r n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hQcard : Q.card ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hQ : ∑ n ∈ Q, r n ≤ (D.card : ℝ) * t := calc
    ∑ n ∈ Q, r n ≤ ∑ _n ∈ Q, t :=
      Finset.sum_le_sum fun n hn => le_of_not_gt (Finset.mem_filter.mp hn).2
    _ = (Q.card : ℝ) * t := by simp
    _ ≤ (D.card : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) ht
  have hP : mass - D.card * t ≤ ∑ n ∈ P, r n := by linarith
  have hPenergy : ∑ n ∈ P, (r n)^2 ≤ energy :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg (r i))).trans henergy
  calc
    (mass - D.card * t) ^ 2 ≤ (∑ n ∈ P, r n) ^ 2 := pow_le_pow_left₀ hmargin hP 2
    _ ≤ (P.card : ℝ) * ∑ n ∈ P, (r n)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (P.card : ℝ) * energy := mul_le_mul_of_nonneg_left hPenergy (Nat.cast_nonneg _)

/-- At scale N, total mass at least aNL and energy at most bNL² force at least
a²N/(4b) targets with more than aL/2 representations. -/
theorem popularAtScale (D : Finset ℕ) (r : ℕ → ℝ) {N L a b : ℝ}
    (hN : 0 < N) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hcard : (D.card : ℝ) ≤ N) (hmass : a * N * L ≤ ∑ n ∈ D, r n)
    (henergy : ∑ n ∈ D, (r n)^2 ≤ b*N*L^2) :
    a^2 / (4*b) * N ≤ ((D.filter (fun n => a*L/2 < r n)).card : ℝ) := by
  have hbudget := mul_le_mul_of_nonneg_right hcard (show 0 ≤ a*L/2 by positivity)
  have hgap : a*N*L/2 ≤ a*N*L - (D.card : ℝ)*(a*L/2) := by linarith
  have hpos : 0 ≤ a*N*L/2 := by positivity
  have h := popularMoment D r (by positivity : 0 ≤ a*L/2) hmass henergy (hpos.trans hgap)
  calc
    a^2 / (4*b) * N = (a*N*L/2)^2 / (b*N*L^2) := by
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < b*N*L^2)).2
      ((pow_le_pow_left₀ hpos hgap 2).trans h)

/-- Every sum from the two selected blocks produces the same Chen witness as in the
desk task. The short block is chosen uniformly for all X ≤ n ≤ 2X. -/
theorem witnessOfRepresentation {A B : Finset ℕ} {X n : ℕ}
    (hp : ∀ p ∈ A, p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2 ∧
      2 * X ≤ p^2 ∧ p^3 ≤ X^2)
    (hq : ∀ q ∈ B, q.Prime ∧ (q + 2).primeFactorsList.length ≤ 2)
    (hlo : X ≤ n) (hhi : n ≤ 2 * X) (hr : 0 < representations A B n) :
    ∃ p ∈ range (n + 1), (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
      ((n-p).Prime ∧ (n-p+2).primeFactorsList.length ≤ 2) ∧ p^3 ≤ n^2 ∧ n ≤ p^2 := by
  obtain ⟨⟨p,q⟩, h⟩ := Finset.card_pos.mp hr
  obtain ⟨hpair, hx⟩ := Finset.mem_filter.mp h
  obtain ⟨hA, hB⟩ := Finset.mem_product.mp hpair
  change p + q = n at hx
  obtain ⟨hprime, hchen, hsq, hcube⟩ := hp p hA
  have heq : n - p = q := by omega
  exact ⟨p, mem_range.mpr (by omega), ⟨hprime,hchen⟩, heq ▸ hq q hB,
    hcube.trans (Nat.pow_le_pow_left hlo 2), hhi.trans hsq⟩

end GoldbachResearch.ChenDensity
