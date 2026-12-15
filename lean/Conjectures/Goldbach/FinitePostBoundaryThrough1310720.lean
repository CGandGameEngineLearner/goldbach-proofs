import Conjectures.Goldbach.FinitePostBoundaryThrough1048576

/-!
Finite interval F05 in the finite Goldbach coverage series, extending
the separate-block record from F04 (right end `4 * 10^18 + 1048576`)
through `4 * 10^18 + 1310720`, the next power of two. The generic
bitmap lemmas are reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0). The packed sieve runs through divisor 1152
over a window of width 1329152 < 1153^2, so every survivor below the
bound is prime (any composite below 1329152 has a prime factor below
1153, hence at most 1152). Of the 79 anchors, 76 are inherited: the 58
offsets of the F04 module together with the 21 offsets of the F02 module
that are at most 18249; their primality is reused through the
`anchors_prime` theorems of those modules. The three fresh anchors
(odd offsets 1877, 4551, 9197 with `4 * 10^18 - a` prime) cover the
eight targets the inherited pool misses and carry fresh Lucas
witnesses. The kernel re-checks the whole cover, so the selection
only needs to be complete, not optimal.
-/
namespace PostBoundary1310720.Anchors

private theorem cert1877 : Nat.Prime 3999999999999998123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307, 6514657980456023] }, .lucas { root := 5, primeFactors := [2, 5197, 188527, 3324569] }, .lucas { root := 7, primeFactors := [2, 3, 433] }, .lucas { root := 3, primeFactors := [2, 3, 13, 2417] }, .lucas { root := 3, primeFactors := [2, 151] }, .lucas { root := 6, primeFactors := [2, 13, 2459] }, .lucas { root := 2, primeFactors := [2, 1229] }, .lucas { root := 2, primeFactors := [2, 307] }])

private theorem cert4551 : Nat.Prime 3999999999999995449 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7703, 21799, 992549741] }, .lucas { root := 5, primeFactors := [2, 3851] }, .lucas { root := 2, primeFactors := [2, 5, 7, 11] }, .lucas { root := 7, primeFactors := [2, 3, 7, 173] }, .lucas { root := 2, primeFactors := [2, 5, 7, 13, 19, 28703] }, .lucas { root := 5, primeFactors := [2, 113, 127] }])

private theorem cert9197 : Nat.Prime 3999999999999990803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 151, 88069703, 150392617] }, .lucas { root := 7, primeFactors := [2, 7, 6290693] }, .lucas { root := 2, primeFactors := [2, 491, 3203] }, .lucas { root := 2, primeFactors := [2, 1601] }, .lucas { root := 3, primeFactors := [2, 5] }, .lucas { root := 10, primeFactors := [2, 3, 11, 79, 7211] }, .lucas { root := 2, primeFactors := [2, 5, 7, 103] }])

def offsets : List ℕ := [989, 1193, 1289, 1503, 1541, 1631, 1793, 1823, 1851, 1877, 1959, 2157, 2211, 2273, 2397, 2453, 2693, 2813, 2847, 3167, 3351, 3389, 3489, 3603, 3663, 3669, 3677, 3881, 3933, 4221, 4443, 4551, 4563, 4949, 5063, 5103, 5187, 5259, 5771, 5859, 6399, 6567, 6587, 7199, 7371, 7881, 8087, 8319, 8501, 8651, 8787, 8949, 9033, 9099, 9197, 9249, 9413, 9707, 10403, 10467, 10997, 11003, 11217, 11619, 13151, 13263, 13383, 13547, 13923, 14477, 14597, 15077, 15659, 17781, 17849, 18047, 18059, 18117, 18249]

/-- {s : ℕ // (4000000000000000000 - s).Prime} via F02/F04 inheritance or a local Lucas chain. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have checked : offsets.all (fun v => decide (v = 1877 ∨ v = 4551 ∨ v = 9197 ∨
      v ∈ PostBoundary524288.Anchors.offsets ∨
      v ∈ PostBoundary1048576.Anchors.offsets)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | h02 | h04
  · exact cert1877
  · exact cert4551
  · exact cert9197
  · exact PostBoundary524288.Anchors.anchors_prime a h02
  · exact PostBoundary1048576.Anchors.anchors_prime a h04

end PostBoundary1310720.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from Lucas certificates. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary1310720.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 1151).map (· + 2)
def width : ℕ := 1329152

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
  have hupper : q.minFac < 1153 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 1329152 at hlt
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

end PostBoundary1310720.Cover

namespace PostBoundary1310720.Cover

open PostBoundary524288.Cover
open PostBoundary1310720.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 1048578 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 1048578)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 18249 := by
  have checked : offsets.all (fun v => decide (v ≤ 18249)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary1310720.Cover

open PostBoundary1310720.Anchors (offsets)
open PostBoundary1310720.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough1310720 :
    ∀ n : ℕ, 4 * 10^18 + 1048578 ≤ n → n < 4 * 10^18 + 1310722 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000000524289
  have heq : n = 4000000000000000000 + 1048578 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary1310720.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 1048578 + 2*k) (by omega)
    (by change _ < 1329152; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 1048578 + 2*k, hp, hq, by omega⟩
