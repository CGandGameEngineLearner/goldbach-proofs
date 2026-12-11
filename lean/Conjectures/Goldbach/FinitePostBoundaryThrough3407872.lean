import Conjectures.Goldbach.FinitePostBoundaryThrough3145728

/-!
Finite interval F14 in the finite Goldbach coverage series, extending
the separate-block record from F13 (right end `4 * 10^18 + 3145728`)
through `4 * 10^18 + 3407872`. The generic
bitmap lemmas are reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0). The packed sieve runs through divisor 1860
over a window of width 3435000 < 1861^2, so every survivor below the
bound is prime (any composite below 3435000 has a prime factor below
1861, hence at most 1860). Of the 97 anchors, 96 are inherited: the
complete F13 offset pool (itself containing the F12, F11, F10, F08, F04, F05, F06
and F07 offsets and the small F02 offsets); their primality is
reused through the `anchors_prime` theorem of that module. The 1 fresh
anchors (odd offsets 1223 with `4 * 10^18 - a` prime) cover the
1 targets the inherited pool misses and carry fresh Lucas
witnesses. The kernel re-checks the whole cover, so the selection
only needs to be complete, not optimal.
-/
namespace PostBoundary3407872.Anchors

private theorem cert1223 : Nat.Prime 3999999999999998777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999999999847] }, .lucas { root := 5, primeFactors := [2, 23, 179, 60723828030119] }, .lucas { root := 11, primeFactors := [2, 11, 17417, 158475857] }, .lucas { root := 3, primeFactors := [2, 7, 311] }, .lucas { root := 3, primeFactors := [2, 7, 11, 307, 419] }])

def offsets : List ℕ := [117, 209, 239, 309, 419, 491, 503, 651, 989, 1193, 1197, 1223, 1289, 1367, 1451, 1461, 1503, 1541, 1631, 1793, 1823, 1851, 1877, 1959, 2157, 2211, 2273, 2397, 2453, 2693, 2813, 2847, 3159, 3167, 3351, 3389, 3489, 3603, 3663, 3669, 3677, 3881, 3933, 4221, 4443, 4551, 4557, 4563, 4781, 4949, 5063, 5103, 5187, 5259, 5771, 5859, 6399, 6567, 6587, 7199, 7371, 7881, 8087, 8319, 8501, 8651, 8787, 8853, 8949, 9033, 9099, 9197, 9249, 9413, 9707, 10403, 10467, 10997, 11003, 11217, 11619, 12971, 13151, 13263, 13383, 13547, 13923, 14477, 14597, 15077, 15659, 17781, 17849, 18047, 18059, 18117, 18249]

/-- {s : ℕ // (4000000000000000000 - s).Prime} via F13 inheritance or a local Lucas chain. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have checked : offsets.all (fun v => decide (v = 1223 ∨
      v ∈ PostBoundary3145728.Anchors.offsets)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | h11
  · exact cert1223
  · exact PostBoundary3145728.Anchors.anchors_prime a h11

end PostBoundary3407872.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from Lucas certificates. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary3407872.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 1859).map (· + 2)
def width : ℕ := 3435000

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
  have hupper : q.minFac < 1861 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 3435000 at hlt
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

end PostBoundary3407872.Cover

namespace PostBoundary3407872.Cover

open PostBoundary524288.Cover
open PostBoundary3407872.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 3145730 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 3145730)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 27127 := by
  have checked : offsets.all (fun v => decide (v ≤ 27127)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary3407872.Cover

open PostBoundary3407872.Anchors (offsets)
open PostBoundary3407872.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough3407872 :
    ∀ n : ℕ, 4 * 10^18 + 3145730 ≤ n → n < 4 * 10^18 + 3407874 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000001572865
  have heq : n = 4000000000000000000 + 3145730 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary3407872.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 3145730 + 2*k) (by omega)
    (by change _ < 3435000; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 3145730 + 2*k, hp, hq, by omega⟩
