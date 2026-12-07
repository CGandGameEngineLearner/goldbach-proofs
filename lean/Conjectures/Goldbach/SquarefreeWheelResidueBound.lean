import Mathlib

/-!
# Parameterized squarefree-wheel admissible-residue bounds

For a squarefree wheel `W >= 2` and an arbitrary target `n`, the admissible residues
`U W n = {a < W : gcd(a,W)=1 and gcd(n+W-a,W)=1}` satisfy the explicit product bound

  `#U(W,n) <= prod_{p | W} (p - 1 - if p | n then 0 else 1)`

and the totient-squared form

  `W * #U(W,n) <= phi(W)^2 * prod_{p | gcd(W,n)} p/(p-1)`.

These generalize the fixed-modulus residue certificates to an arbitrary squarefree wheel.
The proof is a CRT injection of `U W n` into the product of per-prime allowed residue sets,
followed by a termwise product comparison. Only Mathlib is used.

Reusable content lives in `Conjectures.Goldbach.SquarefreeWheelResidueBound_aux`.
-/

namespace Conjectures.Goldbach.SquarefreeWheelResidueBound_aux

open Finset

/-- Admissible residues for the two-shift wheel: `a` and `n + W - a` both coprime to `W`. -/
noncomputable def U (W n : ℕ) : Finset ℕ :=
  (range W).filter (fun a => a.Coprime W ∧ (n + W - a).Coprime W)

/-- The singular-series wheel factor `prod_{p | d} p/(p-1)`. -/
noncomputable def wheelFactor (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)

/-- Per-prime allowed residues: nonzero and distinct from `n mod p`. -/
noncomputable def allowed (n p : ℕ) : Finset ℕ :=
  (range p).filter (fun r => r ≠ 0 ∧ r ≠ n % p)

/-- The number of allowed residues modulo a prime `p` dividing the wheel. -/
theorem card_allowed (n p : ℕ) (hp : p.Prime) :
    (allowed n p).card = p - 1 - if p ∣ n then 0 else 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hpn : p ∣ n
  · have hn0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    have heq : allowed n p = (range p).erase 0 := by
      ext r
      simp only [allowed, mem_filter, mem_range, mem_erase, hn0]
      constructor
      · rintro ⟨hlt, h0, _⟩; exact ⟨h0, hlt⟩
      · rintro ⟨h0, hlt⟩; exact ⟨hlt, h0, h0⟩
    rw [heq, card_erase_of_mem (mem_range.mpr (by omega))]
    simp only [card_range, hpn, ite_true]
    omega
  · have hn0 : n % p ≠ 0 := by intro h; exact hpn (Nat.dvd_of_mod_eq_zero h)
    have hnp : n % p < p := Nat.mod_lt n (by omega)
    have heq : allowed n p = ((range p).erase 0).erase (n % p) := by
      ext r
      simp only [allowed, mem_filter, mem_range, mem_erase]
      constructor
      · rintro ⟨hlt, h0, hne⟩; exact ⟨hne, h0, hlt⟩
      · rintro ⟨hne, h0, hlt⟩; exact ⟨hlt, h0, hne⟩
    rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hn0, mem_range.mpr hnp⟩),
      card_erase_of_mem (mem_range.mpr (by omega))]
    simp only [card_range, hpn, ite_false]

/-- CRT injectivity: residues modulo the prime factors determine an element of `U W n`. -/
theorem U_injOn (W n : ℕ) (hsq : Squarefree W) :
    Set.InjOn (fun a : ℕ => fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p) (U W n : Set ℕ) := by
  intro a ha b hb h
  simp only [Finset.mem_coe, U, mem_filter, mem_range] at ha hb
  have haW : a < W := ha.1
  have hbW : b < W := hb.1
  have hmod : ∀ p ∈ W.primeFactors, a ≡ b [MOD p] := by
    intro p hp
    rw [Nat.ModEq]
    exact congrFun (congrFun h p) hp
  have hcomb : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ W.primeFactors) →
      a ≡ b [MOD ∏ p ∈ s, p] := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp only [prod_empty, Nat.ModEq, Nat.mod_one]
    | insert p s hp ih =>
      have hps : ∀ q ∈ s, q ∈ W.primeFactors := by
        intro q hq; exact hs q (mem_insert_of_mem hq)
      have hmodp : a ≡ b [MOD p] := hmod p (hs p (mem_insert_self p s))
      have hmods : a ≡ b [MOD ∏ q ∈ s, q] := ih hps
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hs p (mem_insert_self p s))
        have hpq : q.Prime := Nat.prime_of_mem_primeFactors (hs q (mem_insert_of_mem hq))
        rw [Nat.coprime_primes hpp hpq]
        intro heq
        subst heq
        exact hp hq
      rw [prod_insert hp, ← Nat.Coprime.lcm_eq_mul hcop]
      exact Nat.mod_lcm hmodp hmods
  have hmodW : a ≡ b [MOD W] := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact hcomb W.primeFactors (by intro p hp; exact hp)
  exact Nat.ModEq.eq_of_lt_of_lt hmodW haW hbW

/-- The admissible-residue count is bounded by the product of per-prime allowed counts. -/
theorem card_U_le_prod (W n : ℕ) (hW : 2 ≤ W) (hsq : Squarefree W) :
    ((U W n).card : ℝ) ≤ ∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1 : ℝ) := by
  have hmem : ∀ a ∈ U W n,
      (fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p) ∈ Finset.pi W.primeFactors (allowed n) := by
    intro a ha
    simp only [U, mem_filter, mem_range] at ha
    simp only [Finset.mem_pi]
    intro p hp
    simp only [allowed, mem_filter, mem_range]
    have hpW : p ∣ W := Nat.dvd_of_mem_primeFactors hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hcopa : Nat.Coprime a W := ha.2.1
    have hcopb : Nat.Coprime (n + W - a) W := ha.2.2
    have hlt : a % p < p := Nat.mod_lt a hprime.pos
    have hne0 : a % p ≠ 0 := by
      intro h
      have hpa : p ∣ a := Nat.dvd_of_mod_eq_zero h
      have hg : p ∣ Nat.gcd a W := Nat.dvd_gcd hpa hpW
      have hg1 : Nat.gcd a W = 1 := Nat.coprime_iff_gcd_eq_one.mp hcopa
      rw [hg1] at hg
      exact hprime.not_dvd_one hg
    have hnen : a % p ≠ n % p := by
      intro hres
      have hpd : p ∣ n + W - a := by
        have hz : (p : ℤ) ∣ (n : ℤ) + (W : ℤ) - (a : ℤ) := by
          have hpWz : (p : ℤ) ∣ (W : ℤ) := by exact_mod_cast hpW
          have hmod : ((n : ℤ) + (W : ℤ) - (a : ℤ)) % (p : ℤ) = 0 := by
            have ha' : (a : ℤ) % (p : ℤ) = (n : ℤ) % (p : ℤ) := by
              rw [← Int.natCast_emod, ← Int.natCast_emod, hres]
            have hw : (W : ℤ) % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd hpWz
            rw [Int.sub_emod, Int.add_emod, hw, ha']
            simp [Int.emod_emod]
          exact Int.dvd_of_emod_eq_zero hmod
        have heq : (n : ℤ) + (W : ℤ) - (a : ℤ) = ((n + W - a : ℕ) : ℤ) := by
          have : a ≤ n + W := by omega
          push_cast
          omega
        rw [heq] at hz
        exact_mod_cast hz
      have hg : p ∣ Nat.gcd (n + W - a) W := Nat.dvd_gcd hpd hpW
      have hg1 : Nat.gcd (n + W - a) W = 1 := Nat.coprime_iff_gcd_eq_one.mp hcopb
      rw [hg1] at hg
      exact hprime.not_dvd_one hg
    exact ⟨hlt, hne0, hnen⟩
  have hinj := U_injOn W n hsq
  have hcard : (U W n).card ≤ (Finset.pi W.primeFactors (allowed n)).card := by
    have hsub : (U W n).image (fun a : ℕ => fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p) ⊆
        Finset.pi W.primeFactors (allowed n) := by
      intro f hf
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
      exact hmem a ha
    calc (U W n).card
      _ = ((U W n).image (fun a : ℕ => fun (p : ℕ) (_ : p ∈ W.primeFactors) => a % p)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  rw [Finset.card_pi] at hcard
  calc ((U W n).card : ℝ)
    _ ≤ (∏ p ∈ W.primeFactors, (allowed n p).card : ℝ) := by exact_mod_cast hcard
    _ = ∏ p ∈ W.primeFactors, ((allowed n p).card : ℝ) := by push_cast; rfl
    _ = ∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : 2 ≤ p := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
      have h1p : 1 ≤ p := by omega
      have h1p1 : 1 ≤ p - 1 := by omega
      rw [card_allowed n p (Nat.prime_of_mem_primeFactors hp)]
      split_ifs <;> simp [Nat.cast_sub, h1p, h1p1] <;> ring

/-- For squarefree `W`, the totient is the product of `p - 1` over prime factors. -/
theorem totient_prod_squarefree (W : ℕ) (hsq : Squarefree W) :
    (W.totient : ℝ) = ∏ p ∈ W.primeFactors, ((p : ℝ) - 1) := by
  have hφQ : (W.totient : ℚ) = ∏ p ∈ W.primeFactors, ((p : ℚ) - 1) := by
    rw [Nat.totient_eq_mul_prod_factors]
    have hWQ : (W : ℚ) = ∏ p ∈ W.primeFactors, (p : ℚ) := by
      rw [← Nat.cast_prod]
      norm_cast
      exact (Nat.prod_primeFactors_of_squarefree hsq).symm
    rw [hWQ, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
    field_simp
  have := congrArg (fun q : ℚ => (q : ℝ)) hφQ
  push_cast at this
  exact this

/-- The prime factors of `gcd(W,n)` are the prime factors of `W` dividing `n`. -/
theorem primeFactors_gcd_filter (W n : ℕ) (hW : 2 ≤ W) :
    (W.gcd n).primeFactors = W.primeFactors.filter (· ∣ n) := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter]
  constructor
  · rintro ⟨hp, hpd, _⟩
    exact ⟨⟨hp, Nat.dvd_trans hpd (Nat.gcd_dvd_left W n),
      by have := Nat.gcd_pos_of_pos_left n (show 0 < W by omega); omega⟩,
      Nat.dvd_trans hpd (Nat.gcd_dvd_right W n)⟩
  · rintro ⟨⟨hp, hpW, _⟩, hpn⟩
    exact ⟨hp, Nat.dvd_gcd hpW hpn,
      by have := Nat.gcd_pos_of_pos_left n (show 0 < W by omega); omega⟩

/-- The wheel factor of `gcd(W,n)` as a product over the prime factors of `W`. -/
theorem wheelFactor_gcd (W n : ℕ) (hW : 2 ≤ W) :
    wheelFactor (W.gcd n) =
      ∏ p ∈ W.primeFactors, (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
  simp only [wheelFactor]
  rw [primeFactors_gcd_filter W n hW, Finset.prod_filter]

/-- The totient-squared wheel bound: `W * #U(W,n) <= phi(W)^2 * wheelFactor(gcd(W,n))`. -/
theorem wheel_product_bound (W n : ℕ) (hW : 2 ≤ W) (hsq : Squarefree W) :
    (W : ℝ) * (U W n).card ≤ (W.totient : ℝ) ^ 2 * wheelFactor (W.gcd n) := by
  have h1 := card_U_le_prod W n hW hsq
  have hWprod : (W : ℝ) = ∏ p ∈ W.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    norm_cast
    exact (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hφ := totient_prod_squarefree W hsq
  have hgf := wheelFactor_gcd W n hW
  calc (W : ℝ) * (U W n).card
    _ ≤ (∏ p ∈ W.primeFactors, (p : ℝ)) *
        (∏ p ∈ W.primeFactors, (p - 1 - if p ∣ n then 0 else 1 : ℝ)) :=
      mul_le_mul hWprod.le h1 (by positivity) (by positivity)
    _ = ∏ p ∈ W.primeFactors,
        ((p : ℝ) * (p - 1 - if p ∣ n then 0 else 1)) := by rw [Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ W.primeFactors,
        (((p : ℝ) - 1) ^ 2 * (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp1R : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
        have hsub : (0 : ℝ) ≤ (p : ℝ) - 1 - if p ∣ n then 0 else 1 := by
          split_ifs <;> linarith
        exact mul_nonneg (by positivity) hsub
      · intro p hp
        have hp1R : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp))
        by_cases hpn : p ∣ n
        · simp [hpn]
          have hne : (p : ℝ) - 1 ≠ 0 := by linarith
          have hdiv : ((p : ℝ) - 1) ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) =
              ((p : ℝ) - 1) * p := by
            field_simp [hne]
          rw [hdiv]
          exact le_of_eq (by ring)
        · simp [hpn]
          nlinarith
    _ = (∏ p ∈ W.primeFactors, ((p : ℝ) - 1)) ^ 2 *
        ∏ p ∈ W.primeFactors, (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow]
    _ = (W.totient : ℝ) ^ 2 * wheelFactor (W.gcd n) := by rw [hφ, hgf]

end Conjectures.Goldbach.SquarefreeWheelResidueBound_aux

/-- Main theorem: the parameterized squarefree-wheel admissible-residue bound.

For any squarefree `W >= 2` and any target `n`, the number of residues `a < W` with both
`a` and `n + W - a` coprime to `W` obeys
`W * #U(W,n) <= phi(W)^2 * prod_{p | gcd(W,n)} p/(p-1)`.
-/
theorem Conjectures.Goldbach.SquarefreeWheelResidueBound :
    let U : ℕ → ℕ → Finset ℕ := fun W n =>
      (Finset.range W).filter (fun a => a.Coprime W ∧ (n + W - a).Coprime W)
    let wheelFactor : ℕ → ℝ := fun d =>
      ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
    ∀ W n : ℕ, 2 ≤ W → Squarefree W →
      (W : ℝ) * (U W n).card ≤ (W.totient : ℝ) ^ 2 * wheelFactor (W.gcd n) := by
  intro U wheelFactor W n hW hsq
  dsimp only [U, wheelFactor]
  change (W : ℝ) * (Conjectures.Goldbach.SquarefreeWheelResidueBound_aux.U W n).card ≤
    (W.totient : ℝ) ^ 2 *
      Conjectures.Goldbach.SquarefreeWheelResidueBound_aux.wheelFactor (W.gcd n)
  exact Conjectures.Goldbach.SquarefreeWheelResidueBound_aux.wheel_product_bound W n hW hsq
