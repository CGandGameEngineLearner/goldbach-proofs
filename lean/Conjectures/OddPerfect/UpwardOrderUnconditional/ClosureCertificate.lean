import Conjectures.OddPerfect.UpwardOrderUnconditional.GlobalCut

/-!
A finite obstruction for the stress test in test_balance.py. No primality
oracle is required. The row hypotheses are membership in primeFactors and
divisibility of lengths, not predetermined exact exponents.
-/
namespace LocalBalance
open Finset

def compatible : List ℕ → Bool
  | [] => true
  | p :: tail => decide (1 < p) && decide (p.Coprime tail.prod) && compatible tail

theorem compatible_bound (l : List ℕ) (h : compatible l = true) :
    (l.map (fun p => p+1)).prod ≤ sigma l.prod := by
  induction l with
  | nil => simp [sigma]
  | cons p t ih =>
    simp only [compatible, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp,hc⟩,ht⟩ := h
    have hsub : ({p,1} : Finset ℕ) ⊆ p.divisors := by
      have hn : p ≠ 0 := by omega
      intro x hx
      rcases mem_insert.mp hx with rfl|hh
      · exact Nat.mem_divisors_self _ hn
      · rw [mem_singleton.mp hh]
        exact Nat.one_mem_divisors.mpr hn
    have h1 : p+1 ≤ sigma p := by
      have ht' := sum_le_sum_of_subset (f := id) hsub
      simpa [sigma, hp.ne'] using ht'
    rw [List.map_cons, List.prod_cons, List.prod_cons, sigma_mul hc]
    exact Nat.mul_le_mul h1 (ih ht)

def forced : List ℕ :=
  [7, 11, 13, 19, 31, 37, 41, 43, 61, 67, 71, 73, 79, 97, 101, 103, 109,
   127, 131, 139, 151, 157, 163, 181, 191, 193, 199, 211, 223, 229, 241,
   251, 271, 277, 283, 307, 311, 313, 331, 337, 349, 367, 379, 397, 409,
   421, 431, 433, 439]

def fifth : List ℕ :=
  [249561007, 2037757, 1424443, 25882657, 49189183, 52613263, 86927653,
   104519953, 305463007, 404955253]

def third : List ℕ :=
  [17608438073, 79234499, 2471408243, 3454836797, 1952736017, 13039157273,
   25103960153, 52736220923, 68374457, 106209023, 256758809, 327674519,
   465441149, 533623427, 932781539, 2189750333, 3335906507, 3718182023,
   5277873677, 5574113723]

def witnesses := third ++ fifth
def len (p : ℕ) := if p ∈ fifth then 5 else 3

def block (p : ℕ) := if p ∈ fifth then 1+p+p^2+p^3+p^4 else 1+p+p^2

theorem block_eq (p : ℕ) : (∑ i ∈ range (len p), p^i) = block p := by
  by_cases hp : p ∈ fifth <;> simp [len, block, hp, sum_range_succ]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem forced_abundant : 2*forced.prod < sigma forced.prod := by
  refine lt_of_lt_of_le ?_ (compatible_bound forced (by decide +kernel))
  decide +kernel

theorem forced_divides : forced.prod ∣ ∏ p ∈ witnesses.toFinset, ∑ i ∈ range (len p), p^i := by
  simp only [block_eq]
  rw [List.prod_toFinset block (show witnesses.Nodup by decide +kernel)]
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

/-- Only 30 of the 500 prime-power rows are needed to rule out all extensions.
This certificate also covers arbitrary multiples of the specified lengths. -/
theorem exclude_witnesses {n : ℕ} (hn : n.Perfect)
    (hs : ∀ p ∈ witnesses, p ∈ n.primeFactors ∧ len p ∣ n.factorization p + 1) : False := by
  have ho : Odd forced.prod := Nat.odd_iff.mpr (by decide +kernel)
  have hb := row_cut hn ho witnesses.toFinset len
    (fun p hp => hs p (List.mem_toFinset.mp hp)) forced_divides
  exact (Nat.not_lt_of_ge hb) forced_abundant

end LocalBalance

#print axioms LocalBalance.exclude_witnesses
