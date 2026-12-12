import Conjectures.Goldbach.FinitePostBoundaryThrough524288

/-!
Finite interval F09 in the finite Goldbach coverage series. It fills the
coverage hole between FR-9002 (right end `4 * 10^18 + 32768`) and the
separate block F02 (left end `4 * 10^18 + 262146`): every even integer in
`[4 * 10^18 + 32770, 4 * 10^18 + 262144]`. With this block the
separate-block record is continuous from `4 * 10^18 + 2` through the
right end of the pending F04-F08 chain. The generic bitmap lemmas are
reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0). The packed sieve runs through divisor 713
over a window of width 508000 < 714^2, so every survivor below the
bound is prime (any composite below 508000 has a prime factor below
714, hence at most 713). All 68 anchors are inherited: the complete F02
offset pool (odd offsets at most 245771); their primality is reused
through the `anchors_prime` theorem of the imported F02 module, so no
fresh certificates are needed and the F02 pool already covers every
target of the hole. The kernel re-checks the whole cover, so the
selection only needs to be complete, not optimal.
-/
namespace PostBoundary262144.Anchors

def offsets : List ℕ := [1631, 1851, 1959, 2211, 2813, 2847, 3167, 3389, 3603, 3663, 5063, 5187, 6399, 7199, 8949, 10403, 11217, 13547, 13923, 15077, 18117, 21647, 24621, 36099, 39647, 42857, 53297, 57071, 59333, 59751, 65999, 67583, 68609, 69849, 72683, 77099, 78273, 80831, 83387, 88623, 90447, 96417, 109899, 113129, 113963, 130751, 132663, 135221, 137733, 138293, 143871, 145967, 154643, 173901, 175737, 180381, 182783, 188079, 191103, 197163, 203699, 204491, 212453, 214319, 223701, 225219, 233241, 245771]

/-- {s : ℕ // (4000000000000000000 - s).Prime} delegated to the verified F02 module. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have checked : offsets.all (fun v => decide (v ∈ PostBoundary524288.Anchors.offsets)) = true := by
    decide +kernel
  exact PostBoundary524288.Anchors.anchors_prime a
    (of_decide_eq_true ((List.all_eq_true.mp checked) a ha))

end PostBoundary262144.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from the verified F02 anchors. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary262144.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 712).map (· + 2)
def width : ℕ := 508000

def survivors : ℕ := lowMask width ^^^ unionBy (period width) divisors

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem periods_checked : divisors.all (fun d => advances width d (period width d)) = true := by
  decide +kernel

theorem survivors_prime {q : ℕ} (hq : 2 ≤ q) (hlt : q < width)
    (hb : survivors.testBit q = true) : Nat.Prime q := by
  by_contra hcomp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hcomp
  have hlo := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have hupper : q.minFac < 714 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 508000 at hlt
    omega
  have hd : q.minFac ∈ divisors := by
    apply List.mem_map.mpr
    exact ⟨q.minFac - 2, List.mem_range.mpr (by omega), by omega⟩
  have hcheck := (List.all_eq_true.mp periods_checked) q.minFac hd
  obtain ⟨k, hdiv⟩ := Nat.minFac_dvd q
  have hp := multiples_in_mask hcheck k (by simpa only [← hdiv] using hlt)
  rw [← hdiv] at hp
  have hbad := (unionBy_bit (period width) divisors q).2 ⟨q.minFac, hd, hp⟩
  simp [survivors, Nat.testBit_xor, lowMask_bit, hlt, hbad] at hb

end PostBoundary262144.Cover

namespace PostBoundary262144.Cover

open PostBoundary524288.Cover
open PostBoundary262144.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 32770 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 32770)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 229376 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 245771 := by
  have checked : offsets.all (fun v => decide (v ≤ 245771)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary262144.Cover

open PostBoundary262144.Anchors (offsets)
open PostBoundary262144.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough262144 :
    ∀ n : ℕ, 4 * 10^18 + 32770 ≤ n → n < 4 * 10^18 + 262146 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000000016385
  have heq : n = 4000000000000000000 + 32770 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 229376 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary262144.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 32770 + 2*k) (by omega)
    (by change _ < 508000; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 32770 + 2*k, hp, hq, by omega⟩
