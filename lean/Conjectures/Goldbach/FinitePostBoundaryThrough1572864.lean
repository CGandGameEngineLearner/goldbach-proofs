import Conjectures.Goldbach.FinitePostBoundaryThrough1310720

/-!
Finite interval F06 in the finite Goldbach coverage series, extending
the separate-block record from F05 (right end `4 * 10^18 + 1310720`)
through `4 * 10^18 + 1572864`. The generic
bitmap lemmas are reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0). The packed sieve runs through divisor 1276
over a window of width 1592000 < 1277^2, so every survivor below the
bound is prime (any composite below 1592000 has a prime factor below
1277, hence at most 1276). Of the 82 anchors, 79 are inherited: the
complete F05 offset pool (itself containing the F04 offsets and the small
F02 offsets, all at most 18249); their primality is reused through the
`anchors_prime` theorem of that module. The three fresh anchors
(odd offsets 651, 1197, 12971 with `4 * 10^18 - a` prime) cover the
five targets the inherited pool misses and carry fresh Lucas
witnesses. The kernel re-checks the whole cover, so the selection
only needs to be complete, not optimal.
-/
namespace PostBoundary1572864.Anchors

private theorem cert651 : Nat.Prime 3999999999999999349 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 31, 61, 283, 491, 5220511] }, .lucas { root := 6, primeFactors := [2, 3, 5, 174017] }, .lucas { root := 3, primeFactors := [2, 2719] }, .lucas { root := 3, primeFactors := [2, 3, 151] }])

private theorem cert1197 : Nat.Prime 3999999999999998803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 229, 8147, 8429, 42393521] }, .lucas { root := 2, primeFactors := [2, 4073] }, .lucas { root := 3, primeFactors := [2, 509] }, .lucas { root := 2, primeFactors := [2, 7, 43] }, .lucas { root := 3, primeFactors := [2, 5, 13, 40763] }, .lucas { root := 2, primeFactors := [2, 89, 229] }])

private theorem cert12971 : Nat.Prime 3999999999999987029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999996757] }, .lucas { root := 6, primeFactors := [2, 3, 19213, 4337341036451] }, .lucas { root := 5, primeFactors := [2, 3, 1601] }, .lucas { root := 3, primeFactors := [2, 5] }, .lucas { root := 2, primeFactors := [2, 5, 103, 1549, 543707] }, .lucas { root := 2, primeFactors := [2, 3, 43] }, .lucas { root := 2, primeFactors := [2, 271853] }, .lucas { root := 3, primeFactors := [2, 7, 19, 73] }])

def offsets : List ℕ := [651, 989, 1193, 1197, 1289, 1503, 1541, 1631, 1793, 1823, 1851, 1877, 1959, 2157, 2211, 2273, 2397, 2453, 2693, 2813, 2847, 3167, 3351, 3389, 3489, 3603, 3663, 3669, 3677, 3881, 3933, 4221, 4443, 4551, 4563, 4949, 5063, 5103, 5187, 5259, 5771, 5859, 6399, 6567, 6587, 7199, 7371, 7881, 8087, 8319, 8501, 8651, 8787, 8949, 9033, 9099, 9197, 9249, 9413, 9707, 10403, 10467, 10997, 11003, 11217, 11619, 12971, 13151, 13263, 13383, 13547, 13923, 14477, 14597, 15077, 15659, 17781, 17849, 18047, 18059, 18117, 18249]

/-- {s : ℕ // (4000000000000000000 - s).Prime} via F05 inheritance or a local Lucas chain. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have checked : offsets.all (fun v => decide (v = 651 ∨ v = 1197 ∨ v = 12971 ∨
      v ∈ PostBoundary1310720.Anchors.offsets)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | h05
  · exact cert651
  · exact cert1197
  · exact cert12971
  · exact PostBoundary1310720.Anchors.anchors_prime a h05

end PostBoundary1572864.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from Lucas certificates. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary1572864.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 1275).map (· + 2)
def width : ℕ := 1592000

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
  have hupper : q.minFac < 1277 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 1592000 at hlt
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

end PostBoundary1572864.Cover

namespace PostBoundary1572864.Cover

open PostBoundary524288.Cover
open PostBoundary1572864.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 1310722 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 1310722)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 18249 := by
  have checked : offsets.all (fun v => decide (v ≤ 18249)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary1572864.Cover

open PostBoundary1572864.Anchors (offsets)
open PostBoundary1572864.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough1572864 :
    ∀ n : ℕ, 4 * 10^18 + 1310722 ≤ n → n < 4 * 10^18 + 1572866 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000000655361
  have heq : n = 4000000000000000000 + 1310722 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary1572864.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 1310722 + 2*k) (by omega)
    (by change _ < 1592000; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 1310722 + 2*k, hp, hq, by omega⟩
