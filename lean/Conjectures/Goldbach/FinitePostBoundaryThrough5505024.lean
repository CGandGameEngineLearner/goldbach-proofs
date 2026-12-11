import Conjectures.Goldbach.FinitePostBoundaryThrough5242880

/-!
Finite interval F22 in the finite Goldbach coverage series, extending
the separate-block record from F21 (right end `4 * 10^18 + 5242880`)
through `4 * 10^18 + 5505024`. The generic
bitmap lemmas are reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0). The packed sieve runs through divisor 2350
over a window of width 5525000 < 2351^2, so every survivor below the
bound is prime (any composite below 5525000 has a prime factor below
2351, hence at most 2350). Of the 105 anchors, 102 are inherited: the
complete F21 offset pool (itself containing the F20, F19, F18, F17, F16, F15, F14, F13, F12, F11, F10, F08, F04, F05
F06 and F07 offsets and the small F02 offsets); their primality is
reused through the `anchors_prime` theorem of that module. The 3 fresh
anchors (odd offsets 3041, 509, 1059 with `4 * 10^18 - a` prime) cover the
4 targets the inherited pool misses and carry fresh Lucas
witnesses. The kernel re-checks the whole cover, so the selection
only needs to be complete, not optimal.
-/
namespace PostBoundary5505024.Anchors

private theorem cert3041 : Nat.Prime 3999999999999996959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 991, 789391, 365229737] }, .lucas { root := 3, primeFactors := [2, 3, 5, 7, 179] }, .lucas { root := 3, primeFactors := [2, 101, 452017] }, .lucas { root := 5, primeFactors := [2, 3, 43, 73] }])

private theorem cert509 : Nat.Prime 3999999999999999491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 36363636363636359] }, .lucas { root := 7, primeFactors := [2, 7, 2597402597402597] }, .lucas { root := 2, primeFactors := [2, 649350649350649] }, .lucas { root := 17, primeFactors := [2, 3, 7, 593, 724223803] }, .lucas { root := 7, primeFactors := [2, 3, 43, 73, 38453] }, .lucas { root := 2, primeFactors := [2, 9613] }, .lucas { root := 2, primeFactors := [2, 3, 89] }])

private theorem cert1059 : Nat.Prime 3999999999999998941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 157, 991, 38953164857] }, .lucas { root := 3, primeFactors := [2, 1669, 2917403] }, .lucas { root := 2, primeFactors := [2, 3, 139] }, .lucas { root := 2, primeFactors := [2, 691, 2111] }, .lucas { root := 7, primeFactors := [2, 5, 211] }])

def offsets : List ℕ := [113, 117, 209, 239, 309, 419, 491, 503, 509, 651, 777, 989, 1059, 1167, 1193, 1197, 1223, 1289, 1311, 1367, 1451, 1461, 1503, 1541, 1631, 1793, 1823, 1851, 1877, 1959, 2157, 2211, 2273, 2397, 2453, 2693, 2813, 2847, 3041, 3159, 3167, 3351, 3389, 3489, 3603, 3663, 3669, 3677, 3881, 3933, 4179, 4221, 4443, 4551, 4557, 4563, 4781, 4949, 5063, 5103, 5187, 5259, 5771, 5859, 6399, 6567, 6587, 7199, 7371, 7881, 8087, 8319, 8501, 8651, 8787, 8853, 8949, 9033, 9099, 9197, 9249, 9413, 9707, 10403, 10467, 10997, 11003, 11217, 11619, 12971, 13151, 13263, 13383, 13547, 13923, 14477, 14597, 15077, 15659, 17781, 17849, 18047, 18059, 18117, 18249]

/-- {s : ℕ // (4000000000000000000 - s).Prime} via F21 inheritance or a local Lucas chain. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have checked : offsets.all (fun v => decide (v = 3041 ∨ v = 509 ∨ v = 1059 ∨
      v ∈ PostBoundary5242880.Anchors.offsets)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | h11
  · exact cert3041
  · exact cert509
  · exact cert1059
  · exact PostBoundary5242880.Anchors.anchors_prime a h11

end PostBoundary5505024.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from Lucas certificates. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary5505024.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 2349).map (· + 2)
def width : ℕ := 5525000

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
  have hupper : q.minFac < 2351 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 5525000 at hlt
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

end PostBoundary5505024.Cover

namespace PostBoundary5505024.Cover

open PostBoundary524288.Cover
open PostBoundary5505024.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 5242882 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 5242882)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 19975 := by
  have checked : offsets.all (fun v => decide (v ≤ 19975)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary5505024.Cover

open PostBoundary5505024.Anchors (offsets)
open PostBoundary5505024.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough5505024 :
    ∀ n : ℕ, 4 * 10^18 + 5242882 ≤ n → n < 4 * 10^18 + 5505026 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000002621441
  have heq : n = 4000000000000000000 + 5242882 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary5505024.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 5242882 + 2*k) (by omega)
    (by change _ < 5525000; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 5242882 + 2*k, hp, hq, by omega⟩
