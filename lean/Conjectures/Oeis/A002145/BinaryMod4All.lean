import Mathlib
import Conjectures.Oeis.A002145.BinaryMod4Small
import Conjectures.Oeis.A002145.BinaryMod4_00
import Conjectures.Oeis.A002145.BinaryMod4_01
import Conjectures.Oeis.A002145.BinaryMod4_02
import Conjectures.Oeis.A002145.BinaryMod4_03
import Conjectures.Oeis.A002145.BinaryMod4_04
import Conjectures.Oeis.A002145.BinaryMod4_05
import Conjectures.Oeis.A002145.BinaryMod4_06
import Conjectures.Oeis.A002145.BinaryMod4_07
import Conjectures.Oeis.A002145.BinaryMod4_08

namespace A002145Bin

def Triple1 (n : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ,
    p₁.Prime ∧ p₁ % 4 = 1 ∧ p₂.Prime ∧ p₂ % 4 = 1 ∧ p₃.Prime ∧ p₃ % 4 = 1 ∧ n = p₁ + p₂ + p₃

theorem binary_all : Covered1 66 250022462726 := by
  have hbig : Covered1 31457286 250022462726 := by
    have hg : G4 0 7948 := (G4.join (G4.join (G4.join (G4.join (G4.join (G4.join (G4.join (G4.join Data.range00 Data.range01) Data.range02) Data.range03) Data.range04) Data.range05) Data.range06) Data.range07) Data.range08)
    have hsound : Covered1 31457286 250053918726 := by simpa using hg.sound
    intro m hm hl hu
    exact hsound m hm hl (lt_trans hu (by norm_num))
  exact small_all.join hbig

private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m =>
    let r := powMod a ((n + 1) / 2) m
    let sq := (r * r) % m
    if (n + 1) % 2 = 0 then sq else (sq * a) % m

private theorem powMod_cast (a n m : ℕ) [NeZero m] :
    (powMod a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [powMod]
    | succ k =>
      rw [powMod]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hr := ih _ hlt
      by_cases he : (k + 1) % 2 = 0
      · simp only [he, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, hr, ← pow_add]
        rw [show (k + 1) / 2 + (k + 1) / 2 = k + 1 by omega]
      · simp only [he, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, hr, ← pow_add, ← pow_succ]
        rw [show (k + 1) / 2 + (k + 1) / 2 + 1 = k + 1 by omega]

private theorem prime_dvd_map_pow_prod {q : ℕ} (hq : q.Prime) :
    ∀ {xs : List (ℕ × ℕ)}, q ∣ (xs.map fun x => x.1 ^ x.2).prod → ∃ x ∈ xs, q ∣ x.1
  | [], h => by simp at h; exact absurd h hq.ne_one
  | x :: xs, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨x, List.mem_cons_self, hq.dvd_of_dvd_pow h1⟩
    · obtain ⟨y, hy, hqy⟩ := prime_dvd_map_pow_prod hq h2
      exact ⟨y, List.mem_cons_of_mem _ hy, hqy⟩

private theorem prime_of_prim_root {p g : ℕ} {fs : List (ℕ × ℕ)} (hp2 : 2 ≤ p)
    (h1 : powMod g (p - 1) p = 1)
    (hprod : (fs.map fun x => x.1 ^ x.2).prod = p - 1)
    (hfs : ∀ x ∈ fs, x.1.Prime ∧ powMod g ((p - 1) / x.1) p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  haveI : Fact (1 < p) := ⟨by omega⟩
  have hg1 : (g : ZMod p) ^ (p - 1) = 1 := by
    rw [← powMod_cast g (p - 1) p, h1, Nat.cast_one]
  have hord_dvd : orderOf (g : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hg1
  have hord_eq : orderOf (g : ZMod p) = p - 1 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hord_dvd
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp at hk; exact absurd hk.symm hne
      · omega
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd_pm1 : q ∣ p - 1 := by
      rw [hk]; exact dvd_mul_of_dvd_right hq_dvd _
    have hqp : q ∣ (fs.map fun x => x.1 ^ x.2).prod := hprod.symm ▸ hq_dvd_pm1
    obtain ⟨x, hx_mem, hqx1⟩ := prime_dvd_map_pow_prod hq_pr hqp
    have hx_spec := hfs x hx_mem
    have hxeq : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq_pr hx_spec.1).mp hqx1
    have hdiv : orderOf (g : ZMod p) ∣ (p - 1) / q := by
      obtain ⟨m, hm⟩ := hq_dvd
      refine ⟨m, ?_⟩
      rw [hk, hm, show orderOf (g : ZMod p) * (q * m) = q * (orderOf (g : ZMod p) * m) by ring,
        Nat.mul_div_cancel_left _ hq_pr.pos]
    have hpow1 : (g : ZMod p) ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
    rw [← powMod_cast g ((p - 1) / q) p] at hpow1
    have hq_le : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq_dvd_pm1
    have hne0 : (p - 1) / q ≠ 0 := (Nat.div_pos hq_le hq_pr.pos).ne'
    have hmod_lt : powMod g ((p - 1) / q) p < p := by
      cases hqeq : (p - 1) / q with
      | zero => exact absurd hqeq hne0
      | succ t => rw [powMod]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    have hval1 : powMod g ((p - 1) / q) p = 1 := by
      have := congrArg ZMod.val hpow1
      rwa [ZMod.val_natCast_of_lt hmod_lt, ZMod.val_one] at this
    exact hx_spec.2 (hxeq ▸ hval1)
  have hu : IsUnit (g : ZMod p) :=
    isUnit_iff_exists_inv.mpr ⟨(g : ZMod p) ^ (p - 2), by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]; exact hg1⟩
  have hord_u : orderOf hu.unit = p - 1 := by
    have h := (orderOf_units (y := hu.unit)).symm
    rwa [IsUnit.unit_spec, hord_eq] at h
  have hdvd_tot : p - 1 ∣ p.totient := by
    rw [← hord_u, ← ZMod.card_units_eq_totient p]
    exact orderOf_dvd_card
  have htot_lt : p.totient < p := Nat.totient_lt p (by omega)
  have htot_ge : p - 1 ≤ p.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)

theorem bridge_primes_prime :
    (250022462653 : ℕ).Prime ∧ (500044925201 : ℕ).Prime ∧ (750067387837 : ℕ).Prime := by
  have hgcd : Nat.gcd ([250022462653, 500044925201] : List ℕ).prod ExactBinary.primeProduct = 1 := by
    decide +kernel
  have hpr := FourPrime.primes_of_coprime
    (ExactBinary.product_sound _ (Nat.coprime_iff_gcd_eq_one.mpr hgcd))
    (by decide +kernel)
  have h750 : (750067387837 : ℕ).Prime := by
    refine prime_of_prim_root (g := 5) (fs := [(2, 2), (3, 1), (13, 1), (29, 1), (1321, 1), (125509, 1)])
      (by decide) (by decide +kernel) (by decide) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide +kernel⟩
    · exact ⟨ExactBinary.sieve_sound 0 (by decide +kernel), by decide +kernel⟩
    · exact ⟨ExactBinary.sieve_sound 5 (by decide +kernel), by decide +kernel⟩
    · exact ⟨ExactBinary.sieve_sound 13 (by decide +kernel), by decide +kernel⟩
    · exact ⟨ExactBinary.sieve_sound 659 (by decide +kernel), by decide +kernel⟩
    · exact ⟨ExactBinary.sieve_sound 62753 (by decide +kernel), by decide +kernel⟩
  exact ⟨hpr 250022462653 (by simp), hpr 500044925201 (by simp), h750⟩

theorem finite_small {n : ℕ} (hp : n.Prime) (hm : n % 4 = 3) (hlo : 23 ≤ n) (hhi : n < 71) :
    Triple1 n := by
  have hcases : n = 23 ∨ n = 31 ∨ n = 43 ∨ n = 47 ∨ n = 59 ∨ n = 67 := by
    have hall : ∀ k ∈ List.range 71, 23 ≤ k → k % 4 = 3 →
        k = 23 ∨ k = 31 ∨ k = 43 ∨ k = 47 ∨ k = 59 ∨ k = 67 ∨ k % 3 = 0 ∨ k % 5 = 0 := by
      decide
    rcases hall n (List.mem_range.mpr hhi) hlo hm with h | h | h | h | h | h | h3 | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact absurd (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3)) (by omega)
    · exact absurd (hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5)) (by omega)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 5, 13, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 13, 13, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨13, 13, 17, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 13, 29, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨13, 17, 29, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨13, 17, 37, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem triple_of_pair {n p₃ : ℕ} (hp₃ : p₃.Prime) (hm₃ : p₃ % 4 = 1)
    (hm : n % 4 = 3) (hlo : p₃ + 66 ≤ n) (hhi : n < p₃ + 250022462726) : Triple1 n := by
  obtain ⟨p₁, p₂, hp₁, hm₁, hp₂, hm₂, heq⟩ := binary_all (n - p₃) (by omega) (by omega) (by omega)
  exact ⟨p₁, p₂, p₃, hp₁, hm₁, hp₂, hm₂, hp₃, hm₃, by omega⟩

theorem finite_through_1e12 {n : ℕ} (hp : n.Prime) (hm : n % 4 = 3)
    (hlo : 23 ≤ n) (hhi : n ≤ 10 ^ 12) : Triple1 n := by
  by_cases h0 : n < 71
  · exact finite_small hp hm hlo h0
  obtain ⟨hb1, hb2, hb3⟩ := bridge_primes_prime
  by_cases h1 : n < 250022462731
  · exact triple_of_pair (by decide : Nat.Prime 5) (by decide) hm (by omega) (by omega)
  by_cases h2 : n < 500044925379
  · exact triple_of_pair hb1 (by decide) hm (by omega) (by omega)
  by_cases h3 : n < 750067387927
  · exact triple_of_pair hb2 (by decide) hm (by omega) (by omega)
  exact triple_of_pair hb3 (by decide) hm (by omega) (by omega)

end A002145Bin
