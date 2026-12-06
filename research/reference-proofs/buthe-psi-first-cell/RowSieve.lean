import Mathlib

/- Adapted for Lean 4.36 from PsiFinite/Kernel.lean and Bits.lean in
Garald1/PrimeNumberTheoremAnd, commit 99bf63b253516d8a546f4cb46029f454bce0b00d,
Projects/RSBounds/RSBounds. The doubling-comb and start-position proofs are
reused under the upstream Apache-2.0 license. The unsorted divisor sieve and
base-range certification below are independent of the upstream 10^10 cap. -/
namespace ButheSieve

universe u
def brk {α : Sort u} (x : α) : α := x
noncomputable def repK (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x s =>
      let y := Nat.lor x (Nat.shiftLeft x s)
      brk (ih y (Nat.add s s))) k

/-- The first index `j` with `lo + 2j ≡ 0 (mod d)` and `lo + 2j ≥ d*d`, for odd
`d` and odd `lo`. -/
def startPos (lo d : Nat) : Nat :=
  bif Nat.ble lo (Nat.mul d d) then Nat.div (Nat.sub (Nat.mul d d) lo) 2
  else Nat.mod (Nat.mul (Nat.mod (Nat.sub d (Nat.mod lo d)) d) (Nat.div (Nat.add d 1) 2)) d

/-- The comb of the multiples of `d` (at least `d*d`) among the `L` bits. Bits
of index `≥ L` may also be set. -/
noncomputable def combK (lo L d : Nat) : Nat :=
  let j0 := startPos lo d
  Bool.rec 0
    (repK (Nat.succ (Nat.log2 (Nat.div (Nat.sub (Nat.sub L 1) j0) d))) (Nat.shiftLeft 1 j0) d)
    (Nat.blt j0 L)

theorem brk_eq {α : Sort*} (x : α) : brk x = x := rfl

theorem repK_zero (x s : ℕ) : repK 0 x s = x := rfl

theorem repK_succ (k x s : ℕ) : repK (k + 1) x s = repK k (x ||| (x <<< s)) (s + s) := rfl

/-- The doubling comb is the OR of `2^k` shifted copies of `x`, spaced by `s`. -/
theorem testBit_repK (k : ℕ) : ∀ x s i : ℕ,
    (repK k x s).testBit i = true ↔ ∃ t < 2 ^ k, s * t ≤ i ∧ x.testBit (i - s * t) = true := by
  induction k with
  | zero =>
    intro x s i
    simp only [repK_zero, pow_zero, Nat.lt_one_iff]
    constructor
    · intro h; exact ⟨0, rfl, by simp, by simpa using h⟩
    · rintro ⟨t, rfl, -, h⟩; simpa using h
  | succ k ih =>
    intro x s i
    rw [repK_succ, ih]
    constructor
    · rintro ⟨t, ht, hle, hb⟩
      have e1 : (s + s) * t = 2 * (s * t) := by ring
      rw [e1] at hle hb
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff] at hb
      rcases hb with hb | ⟨hs, hb⟩
      · refine ⟨2 * t, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hle
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hb
      · refine ⟨2 * t + 1, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring]; omega
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring,
            show i - (2 * (s * t) + s) = i - 2 * (s * t) - s by omega]; exact hb
    · rintro ⟨t, ht, hle, hb⟩
      rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = s * (2 * u) by ring]; exact hle
        · rw [Nat.testBit_or, show (s + s) * u = s * (2 * u) by ring, hb, Bool.true_or]
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = 2 * (s * u) by ring]
          rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle; omega
        · rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle hb
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (s + s) * u = 2 * (s * u) by ring]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
          right
          refine ⟨by omega, ?_⟩
          rw [show i - 2 * (s * u) - s = i - (2 * (s * u) + s) by omega]; exact hb

theorem combK_of_lt {lo L d : ℕ} (h : startPos lo d < L) :
    combK lo L d = repK (Nat.log2 ((L - 1 - startPos lo d) / d) + 1) (1 <<< startPos lo d) d := by
  unfold combK; dsimp only
  rw [show Nat.blt (startPos lo d) L = true from by simpa using h]; rfl

theorem combK_of_ge {lo L d : ℕ} (h : L ≤ startPos lo d) : combK lo L d = 0 := by
  unfold combK; dsimp only
  rw [show Nat.blt (startPos lo d) L = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : startPos lo d + 1 ≤ L) (by omega)]

/-- Bit `i < L` of the comb of `d` is set iff `i` is `startPos lo d` plus a
multiple of `d`. -/
theorem combK_testBit {lo L d i : ℕ} (hd : 0 < d) (hi : i < L) :
    (combK lo L d).testBit i = true ↔ startPos lo d ≤ i ∧ d ∣ i - startPos lo d := by
  by_cases hjL : startPos lo d < L
  · rw [combK_of_lt hjL, testBit_repK]
    set j0 := startPos lo d
    constructor
    · rintro ⟨t, -, hle, hbit⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff] at hbit
      exact ⟨by omega, ⟨t, by omega⟩⟩
    · rintro ⟨hle, t, ht⟩
      refine ⟨t, ?_, by omega, ?_⟩
      · have h1 : t ≤ (L - 1 - j0) / d := by
          rw [Nat.le_div_iff_mul_le hd, mul_comm]; omega
        exact lt_of_le_of_lt h1 Nat.lt_log2_self
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff]; omega
  · rw [combK_of_ge (by omega)]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro h; omega

theorem startPos_of_le {lo d : ℕ} (h : lo ≤ d * d) : startPos lo d = (d * d - lo) / 2 := by
  unfold startPos
  rw [show Nat.ble lo (Nat.mul d d) = true from Nat.ble_eq_true_of_le h]; rfl

theorem startPos_of_lt {lo d : ℕ} (h : d * d < lo) :
    startPos lo d = ((d - lo % d) % d * ((d + 1) / 2)) % d := by
  unfold startPos
  rw [show Nat.ble lo (Nat.mul d d) = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : lo ≤ d * d) (by omega)]; rfl

/-- The defining property of `startPos`, for odd `lo` and odd `d`. -/
theorem startPos_spec {lo d : ℕ} (hlo : lo % 2 = 1) (hd : d % 2 = 1) (i : ℕ) :
    (d ∣ lo + 2 * i ∧ d * d ≤ lo + 2 * i) ↔ (startPos lo d ≤ i ∧ d ∣ i - startPos lo d) := by
  have hd0 : 0 < d := by omega
  have hcop : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hd
  -- `lo + 2 * startPos lo d` is a multiple of `d` that is at least `d*d`, or at least `lo`.
  have key : d ∣ lo + 2 * startPos lo d ∧
      (lo ≤ d * d → lo + 2 * startPos lo d = d * d) ∧
      (d * d < lo → startPos lo d < d) := by
    by_cases h : lo ≤ d * d
    · rw [startPos_of_le h]
      have hpar : (d * d - lo) % 2 = 0 := by
        have : (d * d) % 2 = 1 := by rw [Nat.mul_mod, hd]
        omega
      have e : lo + 2 * ((d * d - lo) / 2) = d * d := by omega
      exact ⟨by rw [e]; exact Dvd.intro d rfl, fun _ => e, fun h' => absurd h (by omega)⟩
    · rw [startPos_of_lt (by omega)]
      refine ⟨?_, fun h' => absurd h' h, fun _ => Nat.mod_lt _ hd0⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have h2 : 2 * ((d + 1) / 2) = d + 1 := by omega
      have hr : lo % d ≤ d := (Nat.mod_lt _ hd0).le
      have hc : (2 : ZMod d) * (((d + 1) / 2 : ℕ) : ZMod d) = 1 := by
        have := congrArg (fun n : ℕ => (n : ZMod d)) h2
        push_cast at this; rw [this]; simp
      push_cast [ZMod.natCast_mod, Nat.cast_sub hr]
      rw [show (lo : ZMod d) + 2 * (((d : ZMod d) - (lo : ZMod d)) * (((d + 1) / 2 : ℕ) : ZMod d))
          = lo + ((d : ZMod d) - lo) * (2 * (((d + 1) / 2 : ℕ) : ZMod d)) by ring, hc]
      simp
  obtain ⟨hdiv, hcase1, hcase2⟩ := key
  set j0 := startPos lo d
  constructor
  · rintro ⟨hdi, hsq⟩
    by_cases h : lo ≤ d * d
    · have e := hcase1 h
      have hij : j0 ≤ i := by omega
      refine ⟨hij, ?_⟩
      have : d ∣ 2 * (i - j0) := by
        have e2 : lo + 2 * i = (lo + 2 * j0) + 2 * (i - j0) := by omega
        rw [e2] at hdi; exact (Nat.dvd_add_right hdiv).mp hdi
      exact hcop.dvd_of_dvd_mul_left this
    · have hj := hcase2 (by omega)
      by_cases hij : j0 ≤ i
      · refine ⟨hij, ?_⟩
        have : d ∣ 2 * (i - j0) := by
          have e2 : lo + 2 * i = (lo + 2 * j0) + 2 * (i - j0) := by omega
          rw [e2] at hdi; exact (Nat.dvd_add_right hdiv).mp hdi
        exact hcop.dvd_of_dvd_mul_left this
      · exfalso
        have : d ∣ 2 * (j0 - i) := by
          have e2 : lo + 2 * j0 = (lo + 2 * i) + 2 * (j0 - i) := by omega
          rw [e2] at hdiv; exact (Nat.dvd_add_right hdi).mp hdiv
        have h3 := hcop.dvd_of_dvd_mul_left this
        have := Nat.le_of_dvd (by omega) h3
        omega
  · rintro ⟨hij, t, ht⟩
    have e2 : lo + 2 * i = (lo + 2 * j0) + d * (2 * t) := by
      rw [show d * (2 * t) = 2 * (d * t) by ring, ← ht]; omega
    refine ⟨?_, ?_⟩
    · rw [e2]; exact dvd_add hdiv (Dvd.intro _ rfl)
    · by_cases h : lo ≤ d * d
      · have := hcase1 h; rw [e2, this]; exact Nat.le_add_right _ _
      · omega

theorem not_prime_iff_crossed {l : List ℕ} {hi n : ℕ}
    (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hnhi : n ≤ hi) :
    ¬ n.Prime ↔ ∃ d ∈ l, d * d ≤ hi ∧ d ∣ n ∧ d * d ≤ n := by
  constructor
  · intro hnp
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hdvd := Nat.minFac_dvd n
    have hodd' : n.minFac % 2 = 1 := by
      rcases hmin.eq_two_or_odd with h2 | h2
      · rw [h2] at hdvd; omega
      · exact h2
    refine ⟨n.minFac, hcomp _ hmin hodd' (by nlinarith), by nlinarith, hdvd, by nlinarith⟩
  · rintro ⟨d, hd, -, hdn, hsq⟩ hp
    have h3 := (hodd d hd).2
    rcases hp.eq_one_or_self_of_dvd d hdn with h | h
    · omega
    · subst h; nlinarith

/-- Sieve by any odd divisors covering the least prime factors. The list need
not be prime or sorted. Multiples below the square of a divisor are left alone. -/
noncomputable def crossed (lo len : ℕ) (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ acc => Nat.lor (combK lo len d) acc) ds

private theorem crossed_spec (lo len i : ℕ) (ds : List ℕ) :
    (crossed lo len ds).testBit i = true ↔ ∃ d ∈ ds, (combK lo len d).testBit i = true := by
  induction ds with
  | nil => simp [crossed]
  | cons d ds ih =>
    change ((combK lo len d) ||| (crossed lo len ds)).testBit i = true ↔ _
    simp [Nat.testBit_or, ih]

noncomputable def mask (lo len : ℕ) (ds : List ℕ) : ℕ :=
  let all := 2^len-1
  Nat.xor all (Nat.land all (crossed lo len ds))

theorem mask_spec {lo len hi : ℕ} {ds : List ℕ} (hlo : lo % 2 = 1) (h3 : 3 ≤ lo)
    (hd : ∀ d ∈ ds, d % 2 = 1 ∧ 3 ≤ d)
    (hc : ∀ p, p.Prime → p % 2 = 1 → p*p ≤ hi → p ∈ ds)
    (hhi : ∀ i < len, lo + 2*i ≤ hi) (i : ℕ) :
    (mask lo len ds).testBit i = true ↔ i < len ∧ (lo + 2*i).Prime := by
  change ((2^len-1) ^^^ ((2^len-1) &&& crossed lo len ds)).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases h : i < len
  · have hit : (crossed lo len ds).testBit i = true ↔ ¬ (lo + 2*i).Prime := by
      rw [crossed_spec, not_prime_iff_crossed hd hc (by omega) (by omega) (hhi i h)]
      constructor
      · rintro ⟨d,hm,hbit⟩
        obtain ⟨ho, hlarge⟩ := hd d hm
        obtain ⟨dvd,sq⟩ := (startPos_spec hlo ho i).mpr ((combK_testBit (by omega) h).mp hbit)
        exact ⟨d,hm,sq.trans (hhi i h),dvd,sq⟩
      · rintro ⟨d,hm,_,dvd,sq⟩
        obtain ⟨ho,hlarge⟩ := hd d hm
        exact ⟨d,hm,(combK_testBit (by omega) h).mpr ((startPos_spec hlo ho i).mp ⟨dvd,sq⟩)⟩
    cases he : (crossed lo len ds).testBit i <;> simp_all
  · simp [h]

def seeds : List ℕ := (List.range 594).map fun i => 3+2*i

theorem base_spec (i : ℕ) : (mask 3 707106 seeds).testBit i = true ↔
    i < 707106 ∧ (3+2*i).Prime := by
  apply mask_spec (hi := 1414213) (by decide) (by decide)
  · intro d hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    omega
  · intro p hp ho hs
    have hlt : p < 1191 := by
      by_contra! hn
      have hh := Nat.mul_self_le_mul_self hn
      omega
    have h2 := hp.two_le
    apply List.mem_map.mpr
    exact ⟨(p-3)/2,List.mem_range.mpr (by omega),by omega⟩
  · omega

end ButheSieve
