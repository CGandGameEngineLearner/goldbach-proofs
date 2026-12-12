import Conjectures.Goldbach.FinitePostBoundaryThrough2097152

/-!
Finite interval F10 in the finite Goldbach coverage series, extending
the separate-block record from F08 (right end `4 * 10^18 + 2097152`)
through `4 * 10^18 + 2359296`. The generic
bitmap lemmas are reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0). The packed sieve runs through divisor 1542
over a window of width 2380000 < 1543^2, so every survivor below the
bound is prime (any composite below 2380000 has a prime factor below
1543, hence at most 1542). Of the 91 anchors, 88 are inherited: the
complete F08 offset pool (itself containing the F04, F05, F06 and F07
offsets and the small F02 offsets, all at most 18249); their primality is
reused through the `anchors_prime` theorem of that module. The 3 fresh
anchors (odd offsets 1451, 4557, 491 with `4 * 10^18 - a` prime) cover the
6 targets the inherited pool misses and carry fresh Lucas
witnesses. The kernel re-checks the whole cover, so the selection
only needs to be complete, not optimal.
-/
namespace PostBoundary2359296.Anchors

private theorem cert1451 : Nat.Prime 3999999999999998549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999999637] }, .lucas { root := 2, primeFactors := [2, 3, 11, 71, 163, 654606202001] }, .lucas { root := 3, primeFactors := [2, 5, 19, 3343, 5153] }, .lucas { root := 5, primeFactors := [2, 3, 557] }, .lucas { root := 5, primeFactors := [2, 7, 23] }])

private theorem cert4557 : Nat.Prime 3999999999999995443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 174631, 3731743339] }, .lucas { root := 6, primeFactors := [2, 3, 5, 5821] }, .lucas { root := 6, primeFactors := [2, 3, 5, 97] }, .lucas { root := 2, primeFactors := [2, 3, 17, 977, 37447] }, .lucas { root := 3, primeFactors := [2, 3, 79] }])

private theorem cert491 : Nat.Prime 3999999999999999509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999999877] }, .lucas { root := 5, primeFactors := [2, 3, 23, 1345037, 2693746273] }, .lucas { root := 3, primeFactors := [2, 7, 11, 397] }, .lucas { root := 15, primeFactors := [2, 3, 7, 4008551] }, .lucas { root := 14, primeFactors := [2, 5, 7, 13, 881] }])

def offsets : List ℕ := [117, 209, 239, 419, 491, 651, 989, 1193, 1197, 1289, 1367, 1451, 1461, 1503, 1541, 1631, 1793, 1823, 1851, 1877, 1959, 2157, 2211, 2273, 2397, 2453, 2693, 2813, 2847, 3167, 3351, 3389, 3489, 3603, 3663, 3669, 3677, 3881, 3933, 4221, 4443, 4551, 4557, 4563, 4949, 5063, 5103, 5187, 5259, 5771, 5859, 6399, 6567, 6587, 7199, 7371, 7881, 8087, 8319, 8501, 8651, 8787, 8949, 9033, 9099, 9197, 9249, 9413, 9707, 10403, 10467, 10997, 11003, 11217, 11619, 12971, 13151, 13263, 13383, 13547, 13923, 14477, 14597, 15077, 15659, 17781, 17849, 18047, 18059, 18117, 18249]

/-- {s : ℕ // (4000000000000000000 - s).Prime} via F08 inheritance or a local Lucas chain. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have checked : offsets.all (fun v => decide (v = 1451 ∨ v = 4557 ∨ v = 491 ∨
      v ∈ PostBoundary2097152.Anchors.offsets)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | h08
  · exact cert1451
  · exact cert4557
  · exact cert491
  · exact PostBoundary2097152.Anchors.anchors_prime a h08

end PostBoundary2359296.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from Lucas certificates. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary2359296.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 1541).map (· + 2)
def width : ℕ := 2380000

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
  have hupper : q.minFac < 1543 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 2380000 at hlt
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

end PostBoundary2359296.Cover

namespace PostBoundary2359296.Cover

open PostBoundary524288.Cover
open PostBoundary2359296.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 2097154 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 2097154)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 20703 := by
  have checked : offsets.all (fun v => decide (v ≤ 20703)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary2359296.Cover

open PostBoundary2359296.Anchors (offsets)
open PostBoundary2359296.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough2359296 :
    ∀ n : ℕ, 4 * 10^18 + 2097154 ≤ n → n < 4 * 10^18 + 2359298 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000001048577
  have heq : n = 4000000000000000000 + 2097154 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary2359296.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 2097154 + 2*k) (by omega)
    (by change _ < 2380000; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 2097154 + 2*k, hp, hq, by omega⟩
