import Conjectures.Collatz.FourthCapCollapse.Base
import Conjectures.Collatz.GapBoxes
import Conjectures.Collatz.GapFibre

open Finset
open scoped Classical
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch

namespace CapCollapse

private def cost (k : ℕ) := if k = 0 then 1 else q k

private lemma cost_split (d i : ℕ) (hd : 0 < d) (hi : i ≤ d) :
    q d ≤ 2 * cost i * cost (d-i) := by
  by_cases h : i = 0
  · simp [cost, h, hd.ne']
    omega
  by_cases e : i = d
  · simp [cost, e, hd.ne']
    omega
  rw [cost, cost, ite_eq_right h, ite_eq_right (by omega)]
  unfold q
  rw [show d-1 = (i-1) + (d-i-1) + 1 by omega, pow_succ, pow_add]
  ring_nf
  omega

private def startsAt (n k y : ℕ) :=
  (Icc 1 (2^n*y)).filter (fun x => K n x = k ∧ U n x = y)

private lemma mem_startsAt {x n k y : ℕ} :
    x ∈ startsAt n k y ↔ 0 < x ∧ K n x = k ∧ U n x = y := by
  rw [startsAt, mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hx, hk, rfl⟩
    exact ⟨⟨hx, FourthLift.small n x⟩, hk, rfl⟩

/-- The inverse count is valid without a dyadic restriction on the start. -/
private lemma starts_bound (n k y : ℕ) (hy : 0 < y) (hu : 0 < k → y % 3 ≠ 0) :
    cost k * (startsAt n k y).card ≤ Nat.choose (n+3*k) k := by
  by_cases he : k = 0
  · subst k
    have h : (startsAt n 0 y).card = 1 := Conjectures.Collatz.GapFibre.1 0 n y hy
    simp [cost, h]
  have hk := Nat.pos_of_ne_zero he
  rw [cost, ite_eq_right he]
  have eq := Conjectures.Collatz.GapFibre.1 k n y hy
  have up := (Conjectures.Collatz.GapBoxes k n y hk (hu hk)).2
  exact (Nat.mul_le_mul_left (q k) eq.le).trans
    (up.trans (Nat.choose_le_choose k (by omega)))

private lemma positive {x n y i : ℕ} (hx : x ∈ part n y i) : 0 < x := by
  have hi : x ∈ I (2*n) := (mem_filter.mp (mem_filter.mp hx).1).1
  exact lt_of_lt_of_le (by positivity) (mem_Ico.mp hi).1

private lemma middle {n d y i : ℕ} (hl : 3^d < y) (hu : y < 2*3^d) :
    (part n y i : Set ℕ).MapsTo (U n) (startsAt n (d-i) y) := by
  intro x hx
  obtain ⟨hm, hk⟩ := mem_filter.mp (show x ∈ part n y i from hx)
  obtain ⟨hi, hy⟩ := mem_filter.mp hm
  have hd : K (2*n) x = d := by
    rcases wordBand hi with ⟨_, h⟩ | ⟨_, hlo, hhi, _⟩
    · have : 0 < (3 : ℕ)^d := by positivity
      omega
    · rw [hy] at hlo hhi
      exact FourthLift.index_unique _ _ _ hlo hhi hl hu
  have split : K (n+n) x = K n x + K n (U n x) := (FourthLift.block n n x).2
  rw [two_mul] at hd hy
  rw [U_add] at hy
  exact mem_startsAt.mpr ⟨U_positive (positive hx) n, by omega, hy⟩

/-- Count the continuations through each possible midpoint separately. -/
theorem split_bound (n d y i : ℕ) (hd : 0 < d) (hi : i ≤ d)
    (hl : 3^d < y) (hu : y < 2*3^d) (hy : y % 3 ≠ 0) :
    q d * (part n y i).card ≤
      2 * Nat.choose (n+3*i) i * Nat.choose (n+3*(d-i)) (d-i) := by
  let Z := startsAt n (d-i) y
  have head : cost i * (part n y i).card ≤ Nat.choose (n+3*i) i * Z.card := by
    rw [card_eq_sum_card_fiberwise (middle (i := i) (n := n) hl hu), mul_sum]
    calc
      _ ≤ ∑ _z ∈ Z, Nat.choose (n+3*i) i := by
        refine sum_le_sum fun z hz => ?_
        have sub : ((part n y i).filter fun x => U n x = z) ⊆ startsAt n i z := by
          intro x hx
          obtain ⟨hx, he⟩ := mem_filter.mp hx
          exact mem_startsAt.mpr ⟨positive hx, (mem_filter.mp hx).2, he⟩
        rcases (startsAt n i z).eq_empty_or_nonempty with h|⟨x, hx⟩
        · exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (by simp [h])
        obtain ⟨_, hk, he⟩ := mem_startsAt.mp hx
        have unit (h : 0 < i) : z % 3 ≠ 0 := by
          rw [← he]
          exact FourthLift.indiv n x (show 0 < K n x by omega)
        exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
          (starts_bound n i z (mem_startsAt.mp hz).1 unit)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have tail := starts_bound n (d-i) y (by omega) (fun _ => hy)
  calc
    _ ≤ (2 * cost i * cost (d-i)) * (part n y i).card :=
      Nat.mul_le_mul_right _ (cost_split d i hd hi)
    _ = 2 * cost (d-i) * (cost i * (part n y i).card) := by ring
    _ ≤ 2 * cost (d-i) * (Nat.choose (n+3*i) i * Z.card) :=
      Nat.mul_le_mul_left _ head
    _ = 2 * Nat.choose (n+3*i) i * (cost (d-i) * Z.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tail

end CapCollapse
