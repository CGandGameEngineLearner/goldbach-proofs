import Conjectures.Kourovka.OddClassSpectrum.Core
import Conjectures.Kourovka.OddClassSpectrum.Block5D
import Conjectures.Kourovka.OddClassSpectrum.Mid.Dict09
import Conjectures.Kourovka.OddClassSpectrum.Mid.Holes04
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows01
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows02
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows03
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows04
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows05
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows06
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows07
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows08
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows09
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows10
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows11
import Conjectures.Kourovka.OddClassSpectrum.Mid.Rows12

namespace OddSpectrum.Mid

open Finset

-- Basic Boolean and bitwise helper lemmas

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem beq_eq {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem ble_le {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b :=
  Nat.blt_eq.mp h

private theorem shiftLeft_one_eq (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]

private theorem shiftRight_shiftRight (x a b : ℕ) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  change (x >>> a) >>> b = x >>> (a + b)
  exact (Nat.shiftRight_add x a b).symm

private theorem testBit_one_succ (n : ℕ) : Nat.testBit 1 (n + 1) = false := by
  apply Nat.testBit_lt_two_pow
  have h2 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem testBit_mul_two_pow_add {a b w i : ℕ} (hb : b < 2 ^ w) :
    Nat.testBit (a * 2 ^ w + b) i = if i < w then Nat.testBit b i else Nat.testBit a (i - w) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hlt : i < w
  · simp only [hlt, ↓reduceIte]
    have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (a * 2 ^ w + b) / 2 ^ i = a * 2 ^ (w - i) + b / 2 ^ i := by
      rw [hpow, ← mul_assoc, mul_comm a (2 ^ i), mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_comm]
    have h2 : 2 ∣ 2 ^ (w - i) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    rw [hdiv, hq, ← mul_assoc, Nat.mul_comm a 2, mul_assoc, Nat.add_comm,
      Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
  · simp only [hlt, ↓reduceIte]
    have hge : w ≤ i := Nat.not_lt.mp hlt
    have hpow : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by
      rw [← pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hb, Nat.zero_add,
      ← Nat.testBit_eq_decide_div_mod_eq]

private theorem mask_eq (w : ℕ) : mask w = 2 ^ w - 1 := by
  unfold mask
  rw [shiftLeft_one_eq]
  rfl

private theorem land_two_pow_sub_one (x w : ℕ) : Nat.land x (2 ^ w - 1) = x % 2 ^ w := by
  change x &&& (2 ^ w - 1) = x % 2 ^ w
  exact Nat.and_two_pow_sub_one_eq_mod x w

private theorem land_mask (x w : ℕ) : Nat.land x (mask w) = x % 2 ^ w := by
  rw [mask_eq, land_two_pow_sub_one]

private theorem testBit_mask (w i : ℕ) : Nat.testBit (mask w) i = decide (i < w) := by
  rw [mask_eq, Nat.testBit_two_pow_sub_one]

private theorem odd_of_land_one {m : ℕ} (h : Nat.land m 1 = 1) : Odd m := by
  have hm : m % 2 = 1 := by
    have h1 := land_two_pow_sub_one m 1
    simpa only [pow_one] using h1.symm.trans h
  exact Nat.odd_iff.mpr hm

private theorem testBit_of_shiftRight_land_one {x i : ℕ}
    (h : Nat.land (Nat.shiftRight x i) 1 = 1) : Nat.testBit x i = true := by
  have hm : (x >>> i) % 2 = 1 := by
    have h1 := land_two_pow_sub_one (x >>> i) 1
    simpa only [pow_one] using h1.symm.trans h
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  exact decide_eq_true hm

private theorem shiftRight_eq_zero_testBit {x n i : ℕ}
    (h : Nat.shiftRight x n = 0) (hi : n ≤ i) : Nat.testBit x i = false := by
  have h' : x >>> n = 0 := h
  have h1 : Nat.testBit (x >>> n) (i - n) = false := by rw [h']; exact Nat.zero_testBit _
  rw [Nat.testBit_shiftRight] at h1
  rwa [Nat.add_sub_cancel' hi] at h1

private theorem shiftLeft_shiftRight_testBit_lt {x n i : ℕ}
    (h : Nat.shiftLeft (Nat.shiftRight x n) n = x) (hi : i < n) : Nat.testBit x i = false := by
  rw [← h]
  change Nat.testBit ((x >>> n) <<< n) i = false
  rw [Nat.testBit_shiftLeft]
  simp [Nat.not_le.mpr hi]

-- Section 1: Primality wheels and Frobenius validity (Dict01)

private theorem fact_eq_factorial (n : ℕ) : fact n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (k + 1) * fact k = (k + 1) * Nat.factorial k
    rw [ih]

private theorem smallFact_val : smallFact = Nat.factorial 255 :=
  (smallFact_eq.symm).trans (fact_eq_factorial 255)

private theorem bigFact_val : bigFact = Nat.factorial 720 :=
  (bigFact_eq.symm).trans (fact_eq_factorial 720)

private theorem h324_val : H324 = Nat.factorial 324 :=
  (h324_eq.symm).trans (fact_eq_factorial 324)

private theorem dvd_spoolStep_left {H k : ℕ} (h : Nat.gcd k H = 1) : k ∣ spoolStep H k := by
  change k ∣ (bif Nat.beq (Nat.gcd k H) 1 then k else 1) *
    (bif Nat.beq (Nat.gcd (k + 4) H) 1 then k + 4 else 1)
  rw [beq_of_eq h]
  exact Nat.dvd_mul_right k _

private theorem dvd_spoolStep_right {H k : ℕ} (h : Nat.gcd (k + 4) H = 1) :
    (k + 4) ∣ spoolStep H k := by
  change (k + 4) ∣ (bif Nat.beq (Nat.gcd k H) 1 then k else 1) *
    (bif Nat.beq (Nat.gcd (k + 4) H) 1 then k + 4 else 1)
  rw [beq_of_eq h]
  exact Nat.dvd_mul_left (k + 4) _

private theorem dvd_spoolRange_step (H : ℕ) :
    ∀ (fuel n k i p : ℕ), n ≤ 2 ^ fuel → i < n →
      p ∣ spoolStep H (k + 6 * i) → p ∣ spoolRange H fuel n k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n k i p hle hi hdvd
    have hn : n = 1 := by omega
    have hi0 : i = 0 := by omega
    subst hn hi0
    rw [Nat.mul_zero, Nat.add_zero] at hdvd
    exact hdvd
  | succ f ih =>
    intro n k i p hle hi hdvd
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0
        rw [Nat.mul_zero, Nat.add_zero] at hdvd
        exact hdvd
      | succ m' =>
        change p ∣ Nat.mul (spoolRange H f ((m' + 2) / 2) k)
          (spoolRange H f ((m' + 2) - (m' + 2) / 2) (k + 6 * ((m' + 2) / 2)))
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, mul_comm]
        set half := (m' + 2) / 2
        by_cases hlt : i < half
        · exact dvd_mul_of_dvd_left (ih half k i p (by omega) hlt hdvd) _
        · refine dvd_mul_of_dvd_right (ih (m' + 2 - half) (k + 6 * half) (i - half) p (by omega) (by omega) ?_) _
          have heq : k + 6 * half + 6 * (i - half) = k + 6 * i := by omega
          rwa [heq]

private theorem dvd_spoolRange_prime {fuel n k p : ℕ}
    (hfuel : n ≤ 2 ^ fuel) (hn : 0 < n) (hk : k % 6 = 1) (hp : p.Prime)
    (hgt : 324 < p) (hlo : k ≤ p) (hhi : p ≤ k + 6 * (n - 1) + 4) :
    p ∣ spoolRange H324 fuel n k := by
  have hgcd : Nat.gcd p H324 = 1 := by
    rw [h324_val]
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_le_of_gt hgt (hp.dvd_factorial.mp hd)
  have h2 : p % 2 ≠ 0 := fun h => by
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
    · omega
    · omega
  have h3 : p % 3 ≠ 0 := fun h => by
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
    · omega
    · omega
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod6 with h1 | h5
  · refine dvd_spoolRange_step H324 fuel n k ((p - k) / 6) p hfuel (by omega) ?_
    have heq : k + 6 * ((p - k) / 6) = p := by omega
    rw [heq]
    exact dvd_spoolStep_left hgcd
  · refine dvd_spoolRange_step H324 fuel n k ((p - (k + 4)) / 6) p hfuel (by omega) ?_
    have heq : k + 6 * ((p - (k + 4)) / 6) + 4 = p := by omega
    have hstep := dvd_spoolStep_right (H := H324) (k := k + 6 * ((p - (k + 4)) / 6)) (by rwa [heq])
    rwa [heq] at hstep

private theorem prime_dvd_wheel0 {p : ℕ} (hp : p.Prime) (hle : p ≤ 16384) : p ∣ wheel0 := by
  rw [← wheel0_eq]
  by_cases h324 : p ≤ 324
  · exact dvd_mul_of_dvd_left (h324_val ▸ Nat.dvd_factorial hp.pos h324) _
  · exact dvd_mul_of_dvd_right
      (dvd_spoolRange_prime (by decide) (by decide) (by decide) hp (by omega) (by omega) (by omega)) _

private theorem ne_of_mul_composite {p a b : ℕ} (hp : p.Prime)
    (ha : 1 < a) (hb : 1 < b) (h : p = a * b) : False := by
  subst h
  rcases hp.eq_one_or_self_of_dvd a (dvd_mul_right a b) with h1 | h2
  · omega
  · have hle : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    omega

private theorem prime_dvd_wheel1 {p : ℕ} (hp : p.Prime) (hle : p ≤ 32768) : p ∣ wheel1 := by
  rw [← wheel1_eq]
  by_cases h0 : p ≤ 16384
  · exact dvd_mul_of_dvd_left (prime_dvd_wheel0 hp h0) _
  · have hne1 : p ≠ 16385 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 16385 = 5 * 3277))
    have hne2 : p ≠ 16386 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 16386 = 2 * 8193))
    have hne3 : p ≠ 32766 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 32766 = 2 * 16383))
    have hne4 : p ≠ 32767 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 32767 = 7 * 4681))
    have hne5 : p ≠ 32768 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 32768 = 2 * 16384))
    exact dvd_mul_of_dvd_right
      (dvd_spoolRange_prime (by decide) (by decide) (by decide) hp (by omega) (by omega) (by omega)) _

private theorem prime_dvd_wheel2 {p : ℕ} (hp : p.Prime) (hle : p ≤ 65536) : p ∣ wheel2 := by
  rw [← wheel2_eq]
  by_cases h1 : p ≤ 32768
  · exact dvd_mul_of_dvd_left (prime_dvd_wheel1 hp h1) _
  · have hne1 : p ≠ 65532 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 65532 = 2 * 32766))
    have hne2 : p ≠ 65533 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 65533 = 13 * 5041))
    have hne3 : p ≠ 65534 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 65534 = 2 * 32767))
    have hne4 : p ≠ 65535 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 65535 = 3 * 21845))
    have hne5 : p ≠ 65536 := fun h => ne_of_mul_composite hp (by decide) (by decide) (h.trans (by decide : 65536 = 2 * 32768))
    exact dvd_mul_of_dvd_right
      (dvd_spoolRange_prime (by decide) (by decide) (by decide) hp (by omega) (by omega) (by omega)) _

private theorem prime_dvd_wheel3 {p : ℕ} (hp : p.Prime) (hle : p ≤ 105542) : p ∣ wheel3 := by
  rw [← wheel3_eq]
  by_cases h2 : p ≤ 65536
  · exact dvd_mul_of_dvd_left (prime_dvd_wheel2 hp h2) _
  · exact dvd_mul_of_dvd_right
      (dvd_spoolRange_prime (by decide) (by decide) (by decide) hp (by omega) (by omega) (by omega)) _

private theorem gcd_mod_eq_one {q G : ℕ} (h : Nat.gcd q G = 1) : Nat.gcd q (G % q) = 1 := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec]
  exact h

theorem smallPrime_sound {q : ℕ} (h : smallPrime q = true) : q.Prime := by
  unfold smallPrime at h
  have h1 : 1 < q := blt_lt (bool_and_left h)
  have h2 := bool_and_right h
  cases hlt : Nat.blt q 65536
  · rw [hlt] at h2
    have hlt2 : q < 519841 := blt_lt (bool_and_left h2)
    have hgcd : Nat.gcd q bigFact = 1 := beq_eq (bool_and_right h2)
    rw [bigFact_val] at hgcd
    exact prime_of_factorial_gcd (B := 720) h1 (by omega) (gcd_mod_eq_one hgcd)
  · rw [hlt] at h2
    have hlt1 : q < 65536 := blt_lt hlt
    have hgcd : Nat.gcd q smallFact = 1 := beq_eq h2
    rw [smallFact_val] at hgcd
    exact prime_of_factorial_gcd (B := 255) h1 (by omega) (gcd_mod_eq_one hgcd)

theorem prime_sound {q : ℕ} (h : prime q = true) : q.Prime := by
  unfold prime at h
  have h1 : 1 < q := blt_lt (bool_and_left h)
  have h2 := bool_and_right h
  cases hlt0 : Nat.blt q 268468225
  · rw [hlt0] at h2
    cases hlt1 : Nat.blt q 1073807361
    · rw [hlt1] at h2
      cases hlt2 : Nat.blt q 4295098369
      · rw [hlt2] at h2
        cases hlt3 : Nat.blt q 11139324849
        · rw [hlt3] at h2; cases h2
        · rw [hlt3] at h2
          exact prime_of_dvd_all (B := 105542) (G := wheel3) h1
            (by have := blt_lt hlt3; omega)
            (fun _ hp hle => prime_dvd_wheel3 hp hle)
            (gcd_mod_eq_one (beq_eq h2))
      · rw [hlt2] at h2
        exact prime_of_dvd_all (B := 65536) (G := wheel2) h1
          (by have := blt_lt hlt2; omega)
          (fun _ hp hle => prime_dvd_wheel2 hp hle)
          (gcd_mod_eq_one (beq_eq h2))
    · rw [hlt1] at h2
      exact prime_of_dvd_all (B := 32768) (G := wheel1) h1
        (by have := blt_lt hlt1; omega)
        (fun _ hp hle => prime_dvd_wheel1 hp hle)
        (gcd_mod_eq_one (beq_eq h2))
  · rw [hlt0] at h2
    exact prime_of_dvd_all (B := 16384) (G := wheel0) h1
      (by have := blt_lt hlt0; omega)
      (fun _ hp hle => prime_dvd_wheel0 hp hle)
      (gcd_mod_eq_one (beq_eq h2))

theorem validG_sound {m g : ℕ} (h : validG m g = true) :
    Odd m ∧ g % 6 = 3 ∧ g < m ∧ (1 + g * (m - g)).Prime := by
  unfold validG at h
  have h1 := bool_and_left h
  have hp := smallPrime_sound (bool_and_right h)
  have h2 := bool_and_left h1
  have hlt := blt_lt (bool_and_right h1)
  have hm := odd_of_land_one (beq_eq (bool_and_left h2))
  have hg := beq_eq (bool_and_right h2)
  exact ⟨hm, hg, hlt, hp⟩

theorem valid_sound {t h : ℕ} (hv : valid t h = true) (ho : Odd t) : HasCount t := by
  unfold valid at hv
  have h1 := bool_and_left hv
  have hp := prime_sound (bool_and_right hv)
  have h2 := ble_le (bool_and_left h1)
  have h3 := ble_le (bool_and_right h1)
  exact affineSplit ho h2 h3 hp

-- Section 2: patch3 Frobenius hole coverage (Holes04)

private theorem checkExpand_sound (s del : ℕ) :
    ∀ (n t bits j : ℕ), checkExpand s del n t bits = true → Odd t →
      Nat.testBit (maskExpand s del n bits) j = true →
      HasCount (t + 48 * j) := by
  intro n
  induction n with
  | zero =>
    intro t bits j _ _ hb
    change Nat.testBit 0 j = true at hb
    rw [Nat.zero_testBit] at hb
    cases hb
  | succ k ih =>
    intro t bits j hchk ho hb
    change (valid t (Nat.land bits 127) &&
      checkExpand s del k (Nat.add t (Nat.mul 48 (Nat.add 1 (Nat.land (Nat.shiftRight bits 7) del))))
        (Nat.shiftRight bits s)) = true at hchk
    set diff := 1 + Nat.land (Nat.shiftRight bits 7) del
    have hv : valid t (Nat.land bits 127) = true := bool_and_left hchk
    have hnxt : checkExpand s del k (t + 48 * diff) (Nat.shiftRight bits s) = true := bool_and_right hchk
    change Nat.testBit (1 ||| (maskExpand s del k (Nat.shiftRight bits s) <<< diff)) j = true at hb
    rw [Nat.testBit_lor, Bool.or_eq_true] at hb
    rcases hb with h0 | h1
    · have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ j' =>
          rw [testBit_one_succ] at h0; cases h0
      subst hj0
      rw [Nat.mul_zero, Nat.add_zero]
      exact valid_sound hv ho
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
      have ho' : Odd (t + 48 * diff) := by
        rcases ho with ⟨m, rfl⟩
        exact ⟨m + 24 * diff, by omega⟩
      have hc := ih (t + 48 * diff) (Nat.shiftRight bits s) (j - diff) hnxt ho' h1.2
      have heq : t + 48 * diff + 48 * (j - diff) = t + 48 * j := by omega
      rwa [heq] at hc

private theorem validBlock_sound {x v j : ℕ}
    (hv : validBlock x v = true) (ho : Odd x) (hb : Nat.testBit (blockMask v) j = true) :
    HasCount (x + 48 * j) := by
  unfold validBlock at hv
  unfold blockMask at hb
  change Nat.testBit (maskExpand _ _ _ _ <<< Nat.land 65535 (Nat.shiftRight v 11)) j = true at hb
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
  set first := Nat.land 65535 (Nat.shiftRight v 11)
  have ho' : Odd (x + 48 * first) := by
    rcases ho with ⟨m, rfl⟩
    exact ⟨m + 24 * first, by omega⟩
  have hc := checkExpand_sound _ _ _ (x + 48 * first) (Nat.shiftRight v 27) (j - first) hv ho' hb.2
  have heq : x + 48 * first + 48 * (j - first) = x + 48 * j := by omega
  rwa [heq] at hc

private theorem checkBlocks_sound {x : ℕ} :
    ∀ (vs : List ℕ) (j : ℕ), checkBlocks x vs = true → Odd x →
      Nat.testBit (blocksMask vs) j = true → HasCount (x + 48 * j) := by
  intro vs
  induction vs with
  | nil =>
    intro j _ _ hb
    change Nat.testBit 0 j = true at hb
    rw [Nat.zero_testBit] at hb
    cases hb
  | cons v rest ih =>
    intro j hchk ho hb
    change (validBlock x v && checkBlocks x rest) = true at hchk
    change Nat.testBit (blockMask v ||| blocksMask rest) j = true at hb
    rw [Nat.testBit_lor, Bool.or_eq_true] at hb
    rcases hb with h0 | h1
    · exact validBlock_sound (bool_and_left hchk) ho h0
    · exact ih j (bool_and_right hchk) ho h1

private theorem checkGroups_sound {x : ℕ} :
    ∀ (gs : List (List ℕ)) (j : ℕ), checkGroups x gs = true → Odd x →
      Nat.testBit (windowPatchMask gs) j = true → HasCount (x + 48 * j) := by
  intro gs
  induction gs with
  | nil =>
    intro j _ _ hb
    change Nat.testBit 0 j = true at hb
    rw [Nat.zero_testBit] at hb
    cases hb
  | cons g rest ih =>
    intro j hchk ho hb
    change (checkBlocks x g && checkGroups x rest) = true at hchk
    change Nat.testBit (blocksMask g ||| windowPatchMask rest) j = true at hb
    rw [Nat.testBit_lor, Bool.or_eq_true] at hb
    rcases hb with h0 | h1
    · exact checkBlocks_sound g j (bool_and_left hchk) ho h0
    · exact ih j (bool_and_right hchk) ho h1

private theorem checkPatchWindow_sound (w : PatchWindow) (hv : checkPatchWindow w = true)
    (i : ℕ) (hb : Nat.testBit (windowPatchMask w.parts) i = true) :
    HasCount (w.x + 48 * i) := by
  unfold checkPatchWindow at hv
  cases hp : w.parts with
  | nil =>
    rw [hp] at hb
    change Nat.testBit 0 i = true at hb
    rw [Nat.zero_testBit] at hb
    cases hb
  | cons g gs =>
    rw [hp] at hv hb
    have h1 := bool_and_left hv
    have hgs := bool_and_right hv
    have h2 := bool_and_left h1
    have h3 := bool_and_left h2
    have ho : Odd w.x := odd_of_land_one (beq_eq (bool_and_left h3))
    exact checkGroups_sound (g :: gs) i hgs ho hb

theorem patch3_bit_hasCount (winId i : ℕ)
    (h : Nat.testBit (patchMaskOfWin winId) i = true) :
    OddSpectrum.HasCount (patchStartOfWin winId + 48 * i) :=
  checkPatchWindow_sound (patchWindow winId) (patchWindow_valid winId) i h

theorem patch3_covered (winId i : ℕ)
    (h : Nat.testBit (patchMaskOfWin winId) i = true) :
    OddSpectrum.HasCount (patchStartOfWin winId + 48 * i) :=
  patch3_bit_hasCount winId i h

-- Section 3: 11-step bit-matrix transpose (Dict09)

private theorem testBit_lay_bound (f : ℕ → ℕ) :
    ∀ (n base : ℕ), (∀ j, base ≤ j → j < base + 2 ^ n → Nat.shiftRight (f j) 2048 = 0) →
      ∀ idx, 2048 * 2 ^ n ≤ idx → Nat.testBit (lay f n base) idx = false := by
  intro n
  induction n with
  | zero =>
    intro base hf idx hidx
    change Nat.testBit (f base) idx = false
    exact shiftRight_eq_zero_testBit (hf base le_rfl (by omega)) (by omega)
  | succ k ih =>
    intro base hf idx hidx
    change Nat.testBit (lay f k base ||| (lay f k (base + Nat.shiftLeft 1 k) <<< (2048 * Nat.shiftLeft 1 k))) idx = false
    rw [shiftLeft_one_eq, Nat.testBit_lor, Bool.or_eq_false_iff]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    constructor
    · exact ih base (fun j h1 h2 => hf j h1 (by omega)) idx (by omega)
    · rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
      exact ih (base + 2 ^ k) (fun j h1 h2 => hf j (by omega) (by omega))
        (idx - 2048 * 2 ^ k) (by omega)

private theorem testBit_lay (f : ℕ → ℕ) :
    ∀ (n base : ℕ), (∀ j, base ≤ j → j < base + 2 ^ n → Nat.shiftRight (f j) 2048 = 0) →
      ∀ r c, r < 2 ^ n → c < 2048 →
        Nat.testBit (lay f n base) (2048 * r + c) = Nat.testBit (f (base + r)) c := by
  intro n
  induction n with
  | zero =>
    intro base _ r c hr _
    have hr0 : r = 0 := by omega
    subst hr0
    simp [lay]
  | succ k ih =>
    intro base hf r c hr hc
    change Nat.testBit (lay f k base ||| (lay f k (base + Nat.shiftLeft 1 k) <<< (2048 * Nat.shiftLeft 1 k)))
      (2048 * r + c) = Nat.testBit (f (base + r)) c
    rw [shiftLeft_one_eq, Nat.testBit_lor]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    by_cases hlt : r < 2 ^ k
    · have hright : Nat.testBit (lay f k (base + 2 ^ k) <<< (2048 * 2 ^ k)) (2048 * r + c) = false := by
        rw [Nat.testBit_shiftLeft]
        simp [Nat.not_le.mpr (show 2048 * r + c < 2048 * 2 ^ k by omega)]
      rw [hright, Bool.or_false]
      exact ih base (fun j h1 h2 => hf j h1 (by omega)) r c hlt hc
    · have hleft : Nat.testBit (lay f k base) (2048 * r + c) = false :=
        testBit_lay_bound f k base (fun j h1 h2 => hf j h1 (by omega)) (2048 * r + c) (by omega)
      rw [hleft, Bool.false_or, Nat.testBit_shiftLeft,
        decide_eq_true (show 2048 * 2 ^ k ≤ 2048 * r + c by omega), Bool.true_and]
      have heq1 : 2048 * r + c - 2048 * 2 ^ k = 2048 * (r - 2 ^ k) + c := by omega
      have heq2 : base + 2 ^ k + (r - 2 ^ k) = base + r := by omega
      rw [heq1, ih (base + 2 ^ k) (fun j h1 h2 => hf j (by omega) (by omega))
        (r - 2 ^ k) c (by omega) hc, heq2]

private def repBlock (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => (2 ^ s - 1) + 2 ^ (2 * s) * repBlock s q

private theorem mul_repBlock (s q : ℕ) :
    (2 ^ s + 1) * repBlock s q = 2 ^ (2 * s * q) - 1 := by
  induction q with
  | zero => simp [repBlock]
  | succ k ih =>
    unfold repBlock
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (2 * s * k) := Nat.one_le_two_pow
    have hsq : (2 ^ s + 1) * (2 ^ s - 1) = 2 ^ (2 * s) - 1 := by
      zify [h1, show 1 ≤ 2 ^ (2 * s) by exact Nat.one_le_two_pow]
      have hpow : (2 : ℤ) ^ (2 * s) = (2 : ℤ) ^ s * (2 : ℤ) ^ s := by rw [two_mul, pow_add]
      rw [hpow]; ring
    have h3 : (2 ^ s + 1) * (2 ^ s - 1 + 2 ^ (2 * s) * repBlock s k) =
        (2 ^ s + 1) * (2 ^ s - 1) + 2 ^ (2 * s) * ((2 ^ s + 1) * repBlock s k) := by ring
    rw [h3, hsq, ih]
    zify [show 1 ≤ 2 ^ (2 * s) by exact Nat.one_le_two_pow, h2,
      show 1 ≤ 2 ^ (2 * s * (k + 1)) by exact Nat.one_le_two_pow]
    have hpow2 : (2 : ℤ) ^ (2 * s * (k + 1)) = (2 : ℤ) ^ (2 * s) * (2 : ℤ) ^ (2 * s * k) := by
      rw [Nat.mul_succ, pow_add, mul_comm]
    rw [hpow2]; ring

private theorem repBlock_lt (s q : ℕ) : repBlock s q < 2 ^ (2 * s * q) := by
  have hm := mul_repBlock s q
  have h2 : repBlock s q ≤ (2 ^ s + 1) * repBlock s q :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h3 : 1 ≤ 2 ^ (2 * s * q) := Nat.one_le_two_pow
  omega

private theorem testBit_repBlock (s : ℕ) (hs : 0 < s) :
    ∀ (q idx : ℕ), idx < 2 * s * q →
      Nat.testBit (repBlock s q) idx = decide ((idx / s) % 2 = 0) := by
  intro q
  induction q with
  | zero => intro idx hidx; omega
  | succ k ih =>
    intro idx hidx
    unfold repBlock
    have hlt : 2 ^ s - 1 < 2 ^ (2 * s) := by
      have hle : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
      omega
    rw [Nat.add_comm, mul_comm (2 ^ (2 * s)) (repBlock s k), testBit_mul_two_pow_add hlt]
    by_cases h1 : idx < 2 * s
    · simp only [h1, ↓reduceIte, Nat.testBit_two_pow_sub_one]
      have hiff : idx < s ↔ (idx / s) % 2 = 0 := by
        constructor
        · intro hlt1
          rw [Nat.div_eq_of_lt hlt1]
        · intro hmod
          have hq : idx / s < 2 := (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
          have hq0 : idx / s = 0 := by
            match h : idx / s with
            | 0 => rfl
            | 1 => rw [h] at hmod; cases hmod
            | _ + 2 => omega
          by_contra hge
          have : 1 ≤ idx / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
          omega
      exact decide_eq_decide.mpr hiff
    · simp only [h1, ↓reduceIte]
      have hidx' : idx - 2 * s < 2 * s * k := by
        have : 2 * s * (k + 1) = 2 * s * k + 2 * s := by ring
        omega
      rw [ih (idx - 2 * s) hidx']
      have hdiv : (idx - 2 * s) / s = idx / s - 2 := by
        have hmul : (idx - 2 * s + 2 * s) / s = (idx - 2 * s) / s + 2 :=
          Nat.add_mul_div_right (idx - 2 * s) 2 hs
        rw [Nat.sub_add_cancel (by omega : 2 * s ≤ idx)] at hmul
        rw [hmul, Nat.add_sub_cancel]
      rw [hdiv]
      have hge2 : 2 ≤ idx / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
      exact decide_eq_decide.mpr (by omega)

private theorem periodic_eq_repBlock {m : ℕ} (hm : m < 22) :
    periodic (2 ^ m) = repBlock (2 ^ m) (2 ^ (21 - m)) := by
  unfold periodic
  rw [mask_eq, shiftLeft_one_eq]
  have hmul : 2 * 2 ^ m * 2 ^ (21 - m) = 4194304 := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    have heq : m + (21 - m) + 1 = 22 := by omega
    rw [heq]; decide
  have h := mul_repBlock (2 ^ m) (2 ^ (21 - m))
  rw [hmul] at h
  change (2 ^ 4194304 - 1) / (2 ^ (2 ^ m) + 1) = repBlock (2 ^ m) (2 ^ (21 - m))
  rw [← h]
  exact Nat.mul_div_right _ (Nat.succ_pos _)

private theorem testBit_periodic {m idx : ℕ} (hm : m < 22) (hidx : idx < 4194304) :
    Nat.testBit (periodic (2 ^ m)) idx = !(Nat.testBit idx m) := by
  rw [periodic_eq_repBlock hm]
  have hmul : 2 * 2 ^ m * 2 ^ (21 - m) = 4194304 := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    have heq : m + (21 - m) + 1 = 22 := by omega
    rw [heq]; decide
  rw [testBit_repBlock (2 ^ m) (Nat.two_pow_pos m) (2 ^ (21 - m)) idx (by omega)]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ m) with h | h <;> rw [h] <;> rfl

private theorem sub_div_self {a b : ℕ} (hb : 0 < b) (hge : b ≤ a) :
    (a - b) / b = a / b - 1 := by
  have h1 : (a - b + 1 * b) / b = (a - b) / b + 1 := Nat.add_mul_div_right (a - b) 1 hb
  rw [one_mul, Nat.sub_add_cancel hge] at h1
  rw [h1, Nat.add_sub_cancel]

private theorem sub_mod_self {a b : ℕ} (hge : b ≤ a) :
    (a - b) % b = a % b := by
  have h1 : (a - b + 1 * b) % b = (a - b) % b := Nat.add_mul_mod_self_right (a - b) 1 b
  rw [one_mul, Nat.sub_add_cancel hge] at h1
  exact h1.symm

private theorem two_pow_add_lt_2048 {x k : ℕ} (hk : k < 11) (hx : x < 2048)
    (hb : Nat.testBit x k = false) : x + 2 ^ k < 2048 := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2048 : 2 ^ (11 - k) * 2 ^ k = 2048 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]; decide
  have hq : x / 2 ^ k < 2 ^ (11 - k) :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [h2048]; exact hx)
  have hpar : (x / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hb
    have := Nat.mod_lt (x / 2 ^ k) (by decide : 0 < 2); omega
  rcases dvd_pow_self 2 (show 11 - k ≠ 0 by omega) with ⟨q, hq2⟩
  have hq2' : x / 2 ^ k + 2 ≤ 2 ^ (11 - k) := by omega
  have hdm : 2 ^ k * (x / 2 ^ k) + x % 2 ^ k = x := Nat.div_add_mod x (2 ^ k)
  have hml : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hpos
  have hmul : (x / 2 ^ k + 2) * 2 ^ k ≤ 2 ^ (11 - k) * 2 ^ k :=
    Nat.mul_le_mul_right (2 ^ k) hq2'
  rw [h2048, Nat.add_mul, Nat.mul_comm (x / 2 ^ k)] at hmul
  omega

private theorem mod_two_pow_succ (x k : ℕ) :
    x % 2 ^ (k + 1) = (x / 2 ^ k % 2) * 2 ^ k + x % 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have h1 := Nat.div_add_mod x (2 ^ (k + 1))
  have h2 := Nat.div_add_mod x (2 ^ k)
  have h3 : x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + x / 2 ^ k % 2 := by
    rw [hpow, mul_comm 2 (2 ^ k), ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod (x / 2 ^ k) 2).symm
  have h4 : 2 ^ k * (x / 2 ^ k) = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + (x / 2 ^ k % 2) * 2 ^ k := by
    calc 2 ^ k * (x / 2 ^ k)
        = 2 ^ k * (2 * (x / 2 ^ (k + 1)) + x / 2 ^ k % 2) := congrArg (2 ^ k * ·) h3
      _ = (2 * 2 ^ k) * (x / 2 ^ (k + 1)) + (x / 2 ^ k % 2) * 2 ^ k := by ring
      _ = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + (x / 2 ^ k % 2) * 2 ^ k := by rw [← hpow]
  omega

private theorem testBit_sel {k idx : ℕ} (hk : k < 11) (hidx : idx < 4194304) :
    Nat.testBit (Nat.land (periodic (2048 * 2 ^ k)) (Nat.shiftLeft (periodic (2 ^ k)) (2 ^ k))) idx =
      (!(Nat.testBit idx (k + 11)) && Nat.testBit idx k) := by
  have h2048 : 2048 * 2 ^ k = 2 ^ (k + 11) := by
    rw [pow_add]; ring
  change Nat.testBit (periodic (2048 * 2 ^ k) &&& (periodic (2 ^ k) <<< 2 ^ k)) idx = _
  rw [h2048, Nat.testBit_and, testBit_periodic (by omega) hidx, Nat.testBit_shiftLeft]
  congr 1
  by_cases hge : 2 ^ k ≤ idx
  · rw [decide_eq_true hge, Bool.true_and, testBit_periodic (by omega) (by omega),
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      sub_div_self (Nat.two_pow_pos k) hge]
    have hpos1 : 1 ≤ idx / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
    rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ k) with h0 | h1
    · rw [h0, show (idx / 2 ^ k - 1) % 2 = 1 by omega]; rfl
    · rw [h1, show (idx / 2 ^ k - 1) % 2 = 0 by omega]; rfl
  · rw [decide_eq_false hge, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (by omega)).symm

private theorem testBit_2048_lo {r c k : ℕ} (hk : k < 11) (hc : c < 2048) :
    Nat.testBit (2048 * r + c) k = Nat.testBit c k := by
  have heq : 2048 * r + c = r * 2 ^ 11 + c := by ring
  rw [heq, testBit_mul_two_pow_add (by omega : c < 2 ^ 11)]
  simp only [hk, ↓reduceIte]

private theorem testBit_2048_hi {r c k : ℕ} (hc : c < 2048) :
    Nat.testBit (2048 * r + c) (k + 11) = Nat.testBit r k := by
  have heq : 2048 * r + c = r * 2 ^ 11 + c := by ring
  rw [heq, testBit_mul_two_pow_add (by omega : c < 2 ^ 11)]
  simp only [show ¬(k + 11 < 11) by omega, ↓reduceIte, Nat.add_sub_cancel]

private theorem xchg_step {a k r c : ℕ} (hk : k < 11) (hr : r < 2048) (hc : c < 2048) :
    Nat.testBit (xchg a (2 ^ k)) (2048 * r + c) =
      if Nat.testBit r k = false ∧ Nat.testBit c k = true then
        Nat.testBit a (2048 * (r + 2 ^ k) + (c - 2 ^ k))
      else if Nat.testBit r k = true ∧ Nat.testBit c k = false then
        Nat.testBit a (2048 * (r - 2 ^ k) + (c + 2 ^ k))
      else
        Nat.testBit a (2048 * r + c) := by
  set gap := 2047 * 2 ^ k
  set sel := Nat.land (periodic (2048 * 2 ^ k)) (Nat.shiftLeft (periodic (2 ^ k)) (2 ^ k))
  set diff := Nat.land sel (Nat.xor a (Nat.shiftRight a gap))
  set idx := 2048 * r + c
  have hidx_lt : idx < 4194304 := by omega
  have hlo : Nat.testBit idx k = Nat.testBit c k := testBit_2048_lo hk hc
  have hhi : Nat.testBit idx (k + 11) = Nat.testBit r k := testBit_2048_hi hc
  have h2k_le : ∀ x, Nat.testBit x k = true → 2 ^ k ≤ x := fun x hx => by
    by_contra hlt
    rw [Nat.testBit_lt_two_pow (by omega)] at hx
    cases hx
  have hsel_idx : Nat.testBit sel idx = (!(Nat.testBit r k) && Nat.testBit c k) := by
    rw [testBit_sel hk hidx_lt, hhi, hlo]
  have hsel_sub_imp : ∀ (hge : gap ≤ idx),
      Nat.testBit (idx - gap) (k + 11) = false → Nat.testBit (idx - gap) k = true →
      Nat.testBit r k = true ∧ Nat.testBit c k = false := by
    intro hge hj1 hj2
    set j := idx - gap
    have hj_eq : j + gap = idx := Nat.sub_add_cancel hge
    have hcj : j % 2048 < 2048 := Nat.mod_lt j (by decide)
    have hj_decomp : j = 2048 * (j / 2048) + j % 2048 := (Nat.div_add_mod j 2048).symm
    have hj_hi : Nat.testBit (j / 2048) k = false := by
      rw [← testBit_2048_hi hcj, ← hj_decomp]; exact hj1
    have hj_lo : Nat.testBit (j % 2048) k = true := by
      rw [← testBit_2048_lo hk hcj, ← hj_decomp]; exact hj2
    have hcj_ge : 2 ^ k ≤ j % 2048 := h2k_le _ hj_lo
    have hsum : idx = 2048 * (j / 2048 + 2 ^ k) + (j % 2048 - 2 ^ k) := by omega
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    constructor
    · rw [← hhi, hsum, testBit_2048_hi (by omega), Nat.testBit_eq_decide_div_mod_eq]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hj_hi
      have hdiv : (j / 2048 + 2 ^ k) / 2 ^ k = (j / 2048) / 2 ^ k + 1 := by
        simpa only [one_mul] using Nat.add_mul_div_right (j / 2048) 1 hpos
      rw [hdiv]; exact decide_eq_true (by have := Nat.mod_lt ((j / 2048) / 2 ^ k) (by decide : 0 < 2); omega)
    · rw [← hlo, hsum, testBit_2048_lo hk (by omega), Nat.testBit_eq_decide_div_mod_eq,
        sub_div_self hpos hcj_ge]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hj_lo
      have hge1 : 1 ≤ (j % 2048) / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      exact decide_eq_false (by omega)
  have hsel_sub : ∀ (hge : gap ≤ idx),
      Nat.testBit sel (idx - gap) = (Nat.testBit r k && !(Nat.testBit c k)) := by
    intro hge
    rw [testBit_sel hk (by omega)]
    cases hrb : Nat.testBit r k <;> cases hcb : Nat.testBit c k
    · cases h1 : Nat.testBit (idx - gap) (k + 11) <;> cases h2 : Nat.testBit (idx - gap) k
      · rfl
      · exfalso; have := (hsel_sub_imp hge h1 h2).1; rw [hrb] at this; cases this
      · rfl
      · rfl
    · cases h1 : Nat.testBit (idx - gap) (k + 11) <;> cases h2 : Nat.testBit (idx - gap) k
      · rfl
      · exfalso; have := (hsel_sub_imp hge h1 h2).1; rw [hrb] at this; cases this
      · rfl
      · rfl
    · have hr_ge : 2 ^ k ≤ r := h2k_le r hrb
      have hc_lt : c + 2 ^ k < 2048 := two_pow_add_lt_2048 hk hc hcb
      have hsub_eq : idx - gap = 2048 * (r - 2 ^ k) + (c + 2 ^ k) := by omega
      rw [hsub_eq, testBit_2048_hi hc_lt, testBit_2048_lo hk hc_lt]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hr_bit : Nat.testBit (r - 2 ^ k) k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, sub_div_self hpos hr_ge]
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hrb
        have hge1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        exact decide_eq_false (by omega)
      have hc_bit : Nat.testBit (c + 2 ^ k) k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hcb
        have hdiv : (c + 2 ^ k) / 2 ^ k = c / 2 ^ k + 1 := by
          simpa only [one_mul] using Nat.add_mul_div_right c 1 hpos
        rw [hdiv]; exact decide_eq_true (by have := Nat.mod_lt (c / 2 ^ k) (by decide : 0 < 2); omega)
      rw [hr_bit, hc_bit]; rfl
    · cases h1 : Nat.testBit (idx - gap) (k + 11) <;> cases h2 : Nat.testBit (idx - gap) k
      · rfl
      · exfalso; have := (hsel_sub_imp hge h1 h2).2; rw [hcb] at this; cases this
      · rfl
      · rfl
  have hdiff_at : ∀ j, Nat.testBit diff j =
      (Nat.testBit sel j && (Nat.testBit a j ^^ Nat.testBit a (j + gap))) := fun j => by
    change Nat.testBit (sel &&& (a ^^^ (a >>> gap))) j = _
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm gap j]
  change Nat.testBit (a ^^^ (diff ||| (diff <<< gap))) idx = _
  rw [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_shiftLeft, hdiff_at idx, hsel_idx]
  cases hrb : Nat.testBit r k <;> cases hcb : Nat.testBit c k
  · simp only [Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, false_and, ↓reduceIte]
    by_cases hge : gap ≤ idx
    · rw [decide_eq_true hge, Bool.true_and, hdiff_at, hsel_sub hge, hrb, hcb]; simp
    · rw [decide_eq_false hge]; simp
  · simp only [Bool.not_false, Bool.true_and, and_self, ↓reduceIte]
    have hsub_f : (decide (gap ≤ idx) && Nat.testBit diff (idx - gap)) = false := by
      by_cases hge : gap ≤ idx
      · rw [decide_eq_true hge, Bool.true_and, hdiff_at, hsel_sub hge, hrb, hcb]; rfl
      · rw [decide_eq_false hge]; rfl
    rw [hsub_f, Bool.or_false]
    have hc_ge : 2 ^ k ≤ c := h2k_le c hcb
    have hadd_eq : idx + gap = 2048 * (r + 2 ^ k) + (c - 2 ^ k) := by omega
    rw [hadd_eq]
    cases Nat.testBit a idx <;> cases Nat.testBit a (2048 * (r + 2 ^ k) + (c - 2 ^ k)) <;> rfl
  · simp only [Bool.not_true, Bool.false_and, Bool.false_or, Bool.false_eq_true, and_false,
      and_self, ↓reduceIte]
    have hr_ge : 2 ^ k ≤ r := h2k_le r hrb
    have hge : gap ≤ idx := by omega
    rw [decide_eq_true hge, Bool.true_and, hdiff_at, hsel_sub hge, hrb, hcb, Bool.not_false,
      Bool.true_and, Bool.true_and]
    have hcancel : idx - gap + gap = idx := Nat.sub_add_cancel hge
    have hsub_eq : idx - gap = 2048 * (r - 2 ^ k) + (c + 2 ^ k) := by omega
    rw [hcancel, hsub_eq]
    cases Nat.testBit a idx <;> cases Nat.testBit a (2048 * (r - 2 ^ k) + (c + 2 ^ k)) <;> rfl
  · simp only [Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_eq_false, false_and,
      and_false, ↓reduceIte]
    by_cases hge : gap ≤ idx
    · rw [decide_eq_true hge, Bool.true_and, hdiff_at, hsel_sub hge, hrb, hcb]; simp
    · rw [decide_eq_false hge]; simp

private def swapPrefix (a : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) a (fun k v => xchg v (Nat.shiftLeft 1 k)) n

private theorem testBit_swapPrefix (a : ℕ) :
    ∀ n ≤ 11, ∀ r c, r < 2048 → c < 2048 →
      Nat.testBit (swapPrefix a n) (2048 * r + c) =
        Nat.testBit a (2048 * (r / 2 ^ n * 2 ^ n + c % 2 ^ n) + (c / 2 ^ n * 2 ^ n + r % 2 ^ n)) := by
  intro n
  induction n with
  | zero =>
    intro _ r c _ _
    simp [swapPrefix, Nat.mod_one]
  | succ k ih =>
    intro hk r c hr hc
    change Nat.testBit (xchg (swapPrefix a k) (Nat.shiftLeft 1 k)) (2048 * r + c) = _
    rw [shiftLeft_one_eq, xchg_step (by omega) hr hc]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hdm_r : r / 2 ^ k = 2 * (r / 2 ^ (k + 1)) + (r / 2 ^ k) % 2 := by
      rw [hpow, mul_comm 2 (2 ^ k), ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod (r / 2 ^ k) 2).symm
    have hdm_c : c / 2 ^ k = 2 * (c / 2 ^ (k + 1)) + (c / 2 ^ k) % 2 := by
      rw [hpow, mul_comm 2 (2 ^ k), ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod (c / 2 ^ k) 2).symm
    have hmod_r := mod_two_pow_succ r k
    have hmod_c := mod_two_pow_succ c k
    cases hrb : Nat.testBit r k <;> cases hcb : Nat.testBit c k
    · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte]
      rw [ih (by omega) r c hr hc]
      have hpr : (r / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hrb
        have := Nat.mod_lt (r / 2 ^ k) (by decide : 0 < 2); omega
      have hpc : (c / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hcb
        have := Nat.mod_lt (c / 2 ^ k) (by decide : 0 < 2); omega
      congr 1; rw [hmod_r, hmod_c, hpr, hpc, hdm_r, hdm_c, hpr, hpc, hpow]; ring
    · simp only [and_self, ↓reduceIte]
      have hpr : (r / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hrb
        have := Nat.mod_lt (r / 2 ^ k) (by decide : 0 < 2); omega
      have hpc : (c / 2 ^ k) % 2 = 1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hcb; exact hcb
      have hc_ge : 2 ^ k ≤ c := by
        by_contra hlt; rw [Nat.testBit_lt_two_pow (by omega)] at hcb; cases hcb
      rw [ih (by omega) (r + 2 ^ k) (c - 2 ^ k) (two_pow_add_lt_2048 (by omega) hr hrb) (by omega)]
      have hdr : (r + 2 ^ k) / 2 ^ k = r / 2 ^ k + 1 := by
        simpa only [one_mul] using Nat.add_mul_div_right r 1 hpos
      have hmr : (r + 2 ^ k) % 2 ^ k = r % 2 ^ k := by
        simpa only [one_mul] using Nat.add_mul_mod_self_right r 1 (2 ^ k)
      have hdc : (c - 2 ^ k) / 2 ^ k = c / 2 ^ k - 1 := sub_div_self hpos hc_ge
      have hmc : (c - 2 ^ k) % 2 ^ k = c % 2 ^ k := sub_mod_self hc_ge
      congr 1
      rw [hdr, hmr, hdc, hmc, hmod_r, hmod_c, hpr, hpc]
      have hsub : c / 2 ^ k - 1 = 2 * (c / 2 ^ (k + 1)) := by omega
      rw [hsub, hdm_r, hpr, hpow]; ring
    · simp only [Bool.false_eq_true, and_false, and_self, ↓reduceIte]
      have hpr : (r / 2 ^ k) % 2 = 1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hrb; exact hrb
      have hpc : (c / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hcb
        have := Nat.mod_lt (c / 2 ^ k) (by decide : 0 < 2); omega
      have hr_ge : 2 ^ k ≤ r := by
        by_contra hlt; rw [Nat.testBit_lt_two_pow (by omega)] at hrb; cases hrb
      rw [ih (by omega) (r - 2 ^ k) (c + 2 ^ k) (by omega) (two_pow_add_lt_2048 (by omega) hc hcb)]
      have hdc : (c + 2 ^ k) / 2 ^ k = c / 2 ^ k + 1 := by
        simpa only [one_mul] using Nat.add_mul_div_right c 1 hpos
      have hmc : (c + 2 ^ k) % 2 ^ k = c % 2 ^ k := by
        simpa only [one_mul] using Nat.add_mul_mod_self_right c 1 (2 ^ k)
      have hdr : (r - 2 ^ k) / 2 ^ k = r / 2 ^ k - 1 := sub_div_self hpos hr_ge
      have hmr : (r - 2 ^ k) % 2 ^ k = r % 2 ^ k := sub_mod_self hr_ge
      congr 1
      rw [hdr, hmr, hdc, hmc, hmod_r, hmod_c, hpr, hpc]
      have hsub : r / 2 ^ k - 1 = 2 * (r / 2 ^ (k + 1)) := by omega
      rw [hsub, hdm_c, hpc, hpow]; ring
    · simp only [Bool.true_eq_false, false_and, and_false, ↓reduceIte]
      rw [ih (by omega) r c hr hc]
      have hpr : (r / 2 ^ k) % 2 = 1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hrb; exact hrb
      have hpc : (c / 2 ^ k) % 2 = 1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hcb; exact hcb
      congr 1; rw [hmod_r, hmod_c, hpr, hpc, hdm_r, hdm_c, hpr, hpc, hpow]; ring

theorem testBit_swapAll (a r c : ℕ) (hr : r < 2048) (hc : c < 2048) :
    Nat.testBit (swapAll a) (2048 * r + c) = Nat.testBit a (2048 * c + r) := by
  have h := testBit_swapPrefix a 11 le_rfl r c hr hc
  have hr1 : r / 2 ^ 11 = 0 := Nat.div_eq_of_lt hr
  have hc1 : c / 2 ^ 11 = 0 := Nat.div_eq_of_lt hc
  have hr2 : r % 2 ^ 11 = r := Nat.mod_eq_of_lt hr
  have hc2 : c % 2 ^ 11 = c := Nat.mod_eq_of_lt hc
  rw [hr1, hc1, hr2, hc2] at h
  unfold swapAll
  simpa only [swapPrefix, zero_mul, zero_add] using h

private theorem allFit_elim :
    ∀ (n start j : ℕ), allFit n start = true → start ≤ j → j < start + 2 ^ n → fits j = true := by
  intro n
  induction n with
  | zero =>
    intro start j h hlo hhi
    have heq : j = start := by omega
    subst heq; exact h
  | succ k ih =>
    intro start j h hlo hhi
    change (allFit k start && allFit k (start + Nat.shiftLeft 1 k)) = true at h
    rw [shiftLeft_one_eq] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    by_cases hlt : j < start + 2 ^ k
    · exact ih start j (bool_and_left h) hlo hlt
    · exact ih (start + 2 ^ k) j (bool_and_right h) (by omega) (by omega)

private theorem fits_of_lt {j : ℕ} (hj : j < 2048) : fits j = true :=
  allFit_elim 11 0 j fit_ok (Nat.zero_le j) (by omega)

theorem val_bit_to_tr {j q : ℕ} (hbit : Nat.testBit (val j) q = true) :
    j < 1942 ∧ 300 ≤ q ∧ q < 2348 ∧ Nat.testBit (tr (q - 300)) j = true := by
  have hj1942 : j < 1942 := by
    by_contra hge
    unfold val at hbit
    rw [blt_false_of_le (by omega)] at hbit
    change Nat.testBit 0 q = true at hbit
    rw [Nat.zero_testBit] at hbit
    cases hbit
  have hj2048 : j < 2048 := by omega
  have hfj := fits_of_lt hj2048
  unfold fits at hfj
  have hf12 := bool_and_left hfj
  have hshift_back : Nat.shiftLeft (Nat.shiftRight (val j) 300) 300 = val j :=
    beq_eq (bool_and_left hf12)
  have hhi_zero : Nat.shiftRight (val j) 2348 = 0 := beq_eq (bool_and_right hf12)
  have hq_ge : 300 ≤ q := by
    by_contra hlt
    rw [shiftLeft_shiftRight_testBit_lt hshift_back (by omega)] at hbit
    cases hbit
  have hq_lt : q < 2348 := by
    by_contra hge
    rw [shiftRight_eq_zero_testBit hhi_zero (by omega)] at hbit
    cases hbit
  have htr_bound : ∀ i, 0 ≤ i → i < 0 + 2 ^ 11 → Nat.shiftRight (tr i) 2048 = 0 := fun i _ hi =>
    beq_eq (bool_and_right (fits_of_lt (by omega)))
  have hval_bound : ∀ i, 0 ≤ i → i < 0 + 2 ^ 11 →
      Nat.shiftRight (Nat.shiftRight (val i) 300) 2048 = 0 := fun i _ hi => by
    rw [shiftRight_shiftRight]
    exact beq_eq (bool_and_right (bool_and_left (fits_of_lt (by omega))))
  have hB : Nat.testBit B (2048 * j + (q - 300)) = true := by
    unfold B
    rw [testBit_lay (fun k => Nat.shiftRight (val k) 300) 11 0 hval_bound j (q - 300) hj2048 (by omega)]
    rw [Nat.zero_add]
    change Nat.testBit (val j >>> 300) (q - 300) = true
    rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hq_ge]
    exact hbit
  have hA : Nat.testBit (tr (q - 300)) j = true := by
    rw [← transpose_ok, testBit_swapAll A j (q - 300) hj2048 (by omega)] at hB
    unfold A at hB
    rw [testBit_lay tr 11 0 htr_bound (q - 300) j (by omega) hj2048, Nat.zero_add] at hB
    exact hB
  exact ⟨hj1942, hq_ge, hq_lt, hA⟩

-- Section 4: Local dictionary Basis + LocalX + LocalD soundness (Dict06..09 -> Block5D)

private theorem nat_rec_sum (g : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i v => Nat.add v (g i)) n = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp
  | succ k ih =>
    change Nat.add (Nat.rec (motive := fun _ => ℕ) 0 (fun i v => Nat.add v (g i)) k) (g k) = _
    rw [ih, Fin.sum_univ_castSucc]; rfl

private theorem nat_rec_sum_init (init : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) init (fun i v => Nat.add v (g i)) n =
      init + ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp
  | succ k ih =>
    change Nat.add (Nat.rec (motive := fun _ => ℕ) init (fun i v => Nat.add v (g i)) k) (g k) = _
    rw [ih, Fin.sum_univ_castSucc]
    exact Nat.add_assoc init _ _

private theorem pack_rec_lt (W : ℕ) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    Nat.rec (motive := fun _ => ℕ) 0
      (fun i u => Nat.add u (Nat.shiftLeft (f i) (Nat.mul W i))) n < 2 ^ (W * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    change Nat.rec 0 _ k + f k <<< (W * k) < 2 ^ (W * (k + 1))
    rw [Nat.shiftLeft_eq]
    have hlt1 := ih (fun i hi => hf i (by omega))
    have hfk : f k + 1 ≤ 2 ^ W := hf k (by omega)
    have hmul : (f k + 1) * 2 ^ (W * k) ≤ 2 ^ W * 2 ^ (W * k) :=
      Nat.mul_le_mul_right _ hfk
    have hpow : 2 ^ W * 2 ^ (W * k) = 2 ^ (W * (k + 1)) := by
      rw [← pow_add, Nat.mul_succ, Nat.add_comm]
    have hdist : f k * 2 ^ (W * k) + 2 ^ (W * k) = (f k + 1) * 2 ^ (W * k) := by ring
    omega

private theorem get_pack_rec (W : ℕ) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ W)
    {i : ℕ} (hi : i < n) :
    get (Nat.rec (motive := fun _ => ℕ) 0
      (fun j u => Nat.add u (Nat.shiftLeft (f j) (Nat.mul W j))) n) i W (2 ^ W - 1) = f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold get
    change (2 ^ W - 1) &&& ((Nat.rec 0 _ k + f k <<< (W * k)) >>> (i * W)) = f i
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hprev_lt : Nat.rec (motive := fun _ => ℕ) 0
        (fun j u => Nat.add u (Nat.shiftLeft (f j) (Nat.mul W j))) k < 2 ^ (W * k) :=
      pack_rec_lt W f k (fun j hj => hf j (by omega))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · have hpow : 2 ^ (W * k) = 2 ^ (i * W) * 2 ^ (W * (k - i)) := by
        rw [← pow_add]; congr 1; rw [Nat.mul_comm i W, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (Nat.rec (motive := fun _ => ℕ) 0
            (fun j u => Nat.add u (Nat.shiftLeft (f j) (Nat.mul W j))) k +
          f k * 2 ^ (W * k)) / 2 ^ (i * W) =
          Nat.rec (motive := fun _ => ℕ) 0
            (fun j u => Nat.add u (Nat.shiftLeft (f j) (Nat.mul W j))) k / 2 ^ (i * W) +
          f k * 2 ^ (W * (k - i)) := by
        rw [hpow, ← mul_assoc, mul_comm (f k) (2 ^ (i * W)), mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos (i * W))]
      have hdvd : 2 ^ W ∣ 2 ^ (W * (k - i)) :=
        Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_right W (by omega))
      rcases hdvd with ⟨q, hq⟩
      rw [hdiv, hq, ← mul_assoc, mul_comm (f k) (2 ^ W), mul_assoc, Nat.add_mul_mod_self_left]
      have hih := ih (fun j hj => hf j (by omega)) hlt
      unfold get at hih
      change (2 ^ W - 1) &&& (Nat.rec 0 _ k >>> (i * W)) = f i at hih
      rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at hih
      exact hih
    · subst heq
      rw [Nat.mul_comm i W, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (W * i)),
        Nat.div_eq_of_lt hprev_lt, Nat.zero_add, Nat.mod_eq_of_lt (hf i (by omega))]

private theorem get_pack_rec2 (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 4)
    {i : ℕ} (hi : i < n) :
    get (Nat.rec (motive := fun _ => ℕ) 0
      (fun j u => Nat.add u (Nat.shiftLeft (f j) (Nat.mul 2 j))) n) i 2 3 = f i :=
  get_pack_rec 2 f n hf hi

private theorem nat_rec_congr {α : Type*} (z : α) (f g : ℕ → α → α)
    (h : ∀ i u, f i u = g i u) :
    ∀ n, Nat.rec (motive := fun _ => α) z f n = Nat.rec (motive := fun _ => α) z g n
  | 0 => rfl
  | k + 1 => by
    change f k (Nat.rec (motive := fun _ => α) z f k) = g k (Nat.rec (motive := fun _ => α) z g k)
    rw [nat_rec_congr z f g h k, h]

private theorem testBit_mark_rec (f : ℕ → Bool) (n : ℕ) {i : ℕ} (hi : i < n) :
    Nat.testBit (Nat.rec (motive := fun _ => ℕ) 0
      (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) n) i = !(f i) := by
  have hlt : ∀ m, Nat.rec (motive := fun _ => ℕ) 0
      (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) m < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      change (bif f k then Nat.rec (motive := fun _ => ℕ) 0
          (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) k
        else Nat.rec (motive := fun _ => ℕ) 0
          (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) k + 1 <<< k) < 2 ^ (k + 1)
      rw [Nat.shiftLeft_eq, one_mul, pow_succ]
      cases f k
      · rw [Bool.cond_false]; omega
      · rw [Bool.cond_true]; omega
  induction n with
  | zero => omega
  | succ k ih =>
    change Nat.testBit (bif f k then Nat.rec (motive := fun _ => ℕ) 0
        (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) k
      else Nat.rec (motive := fun _ => ℕ) 0
        (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) k + 1 <<< k) i = !(f i)
    rw [Nat.shiftLeft_eq, one_mul]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt1 | heq
    · cases hfk : f k
      · rw [Bool.cond_false]
        have h1 : Nat.rec (motive := fun _ => ℕ) 0
            (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) k + 2 ^ k =
            1 * 2 ^ k + Nat.rec (motive := fun _ => ℕ) 0
              (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) k := by ring
        rw [h1, testBit_mul_two_pow_add (hlt k)]
        simp only [hlt1, ↓reduceIte]
        exact ih hlt1
      · rw [Bool.cond_true]
        exact ih hlt1
    · subst heq
      cases hfk : f i
      · rw [Bool.cond_false]
        have h1 : Nat.rec (motive := fun _ => ℕ) 0
            (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) i + 2 ^ i =
            1 * 2 ^ i + Nat.rec (motive := fun _ => ℕ) 0
              (fun j u => bif f j then u else Nat.add u (Nat.shiftLeft 1 j)) i := by ring
        rw [h1, testBit_mul_two_pow_add (hlt i)]
        simp only [lt_irrefl i, ↓reduceIte, Nat.sub_self]
        rfl
      · rw [Bool.cond_true]
        exact Nat.testBit_lt_two_pow (hlt i)

private abbrev K3 := Block5D.K
private abbrev V3 := Block5D.Vec3
private abbrev V5 := Block5D.Vec5

private def decVec3 (v : ℕ) : V3 :=
  ![(tritAt v 9 : K3), (tritAt v 3 : K3), (tritAt v 1 : K3)]

private def decVec5 (a : ℕ) : V5 :=
  ![(tritAt a 81 : K3), (tritAt a 27 : K3), (tritAt a 9 : K3),
    (tritAt a 3 : K3), (tritAt a 1 : K3)]

private def decLin (a : ℕ) : (K3 × V3) →ₗ[K3] K3 where
  toFun p :=
    (tritAt a 27 : K3) * p.1 + (tritAt a 9 : K3) * p.2 0 +
    (tritAt a 3 : K3) * p.2 1 + (tritAt a 1 : K3) * p.2 2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

private def lamOf (x y z : ℕ) : V3 →ₗ[K3] V5 where
  toFun u := u 0 • decVec5 x + u 1 • decVec5 y + u 2 • decVec5 z
  map_add' _ _ := by ext i; simp [add_smul]; ring
  map_smul' _ _ := by ext i; simp [mul_smul]; ring

private def rayVec (i : Fin 13) : V3 := decVec3 (get rayCodes i.val 5 31)
private def nzVec (i : Fin 26) : V3 := decVec3 (i.val + 1)

private def paramPt (i : Fin 40) : K3 × V3 :=
  if h1 : i.val < 13 then (0, rayVec ⟨i.val, h1⟩)
  else if i.val = 13 then (1, 0)
  else (1, nzVec ⟨i.val - 14, by omega⟩)

private theorem rayVec_isRay3 (i : Fin 13) : Block5D.isRay3 (rayVec i) := by
  revert i; decide

private theorem rayVec_inj : Function.Injective rayVec := by
  decide

private theorem rayVec_surj (y : V3) (hy : Block5D.isRay3 y) : ∃ i : Fin 13, rayVec i = y := by
  revert y hy; decide

private theorem nzVec_ne_zero (i : Fin 26) : nzVec i ≠ 0 := by
  revert i; decide

private theorem nzVec_inj : Function.Injective nzVec := by
  decide

private theorem nzVec_surj (y : V3) (hy : y ≠ 0) : ∃ i : Fin 26, nzVec i = y := by
  revert y hy; decide

private theorem kernelCodes_eq (i : Fin 13) :
    decVec5 (get kernelCodes i.val 8 255) = Block5D.g5 (rayVec i) := by
  revert i; decide

private theorem locations_spec (i : Fin 26) :
    let e := get locations i.val 5 31
    let idx := Nat.land 15 e
    let kp : K3 := if Nat.ble e 15 = true then 1 else 2
    ∃ h : idx < 13, nzVec i = kp • rayVec ⟨idx, h⟩ := by
  revert i; decide

private theorem pointCodes_spec (i : Fin 40) :
    let b := get pointCodes i.val 7 127
    (tritAt b 27 : K3) = (paramPt i).1 ∧
    (tritAt b 9 : K3) = (paramPt i).2 0 ∧
    (tritAt b 3 : K3) = (paramPt i).2 1 ∧
    (tritAt b 1 : K3) = (paramPt i).2 2 := by
  revert i; decide

private theorem tritAt_eq (a w : ℕ) : tritAt a w = (a / w) % 3 := rfl

private theorem ternary_eq (c a b : ℕ) :
    ternary c a b =
      1 * ((tritAt a 1 + tritAt c 1 + 3 - tritAt b 1) % 3) +
      3 * ((tritAt a 3 + tritAt c 3 + 3 - tritAt b 3) % 3) +
      (9 * ((tritAt a 9 + tritAt c 9 + 3 - tritAt b 9) % 3) +
      (27 * ((tritAt a 27 + tritAt c 27 + 3 - tritAt b 27) % 3) +
      81 * ((tritAt a 81 + tritAt c 81 + 3 - tritAt b 81) % 3))) := rfl

private theorem decVec5_eq_zero_iff {a : ℕ} (ha : a ≤ 242) : decVec5 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h0 : (tritAt a 81 : K3) = 0 := congrFun h 0
    have h1 : (tritAt a 27 : K3) = 0 := congrFun h 1
    have h2 : (tritAt a 9 : K3) = 0 := congrFun h 2
    have h3 : (tritAt a 3 : K3) = 0 := congrFun h 3
    have h4 : (tritAt a 1 : K3) = 0 := congrFun h 4
    have ht : ∀ w, (tritAt a w : K3) = 0 → tritAt a w = 0 := fun w hw => by
      have hm : (tritAt a w) % 3 = 0 := (ZMod.natCast_eq_zero_iff _ 3).mp hw |> Nat.mod_eq_zero_of_dvd
      rw [tritAt_eq] at hm ⊢; omega
    have t0 := ht 81 h0; have t1 := ht 27 h1; have t2 := ht 9 h2
    have t3 := ht 3 h3; have t4 := ht 1 h4
    rw [tritAt_eq] at t0 t1 t2 t3 t4
    omega
  · rintro rfl; decide

private theorem tritSub_tritAt (c a b w : ℕ) (hw : w = 1 ∨ w = 3 ∨ w = 9 ∨ w = 27 ∨ w = 81) :
    tritAt (ternary c a b) w = (tritAt a w + tritAt c w + 3 - tritAt b w) % 3 := by
  rw [ternary_eq, tritAt_eq]
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem ternary_le_242 (c a b : ℕ) : ternary c a b ≤ 242 := by
  rw [ternary_eq]
  omega

private theorem decVec5_ternary (c a b : ℕ) :
    decVec5 (ternary c a b) = decVec5 c - (decVec5 b - decVec5 a) := by
  have hcoord : ∀ w, (w = 1 ∨ w = 3 ∨ w = 9 ∨ w = 27 ∨ w = 81) →
      (tritAt (ternary c a b) w : K3) = (tritAt c w : K3) - ((tritAt b w : K3) - (tritAt a w : K3)) := by
    intro w hw
    rw [tritSub_tritAt c a b w hw]
    have hlt : tritAt b w < 3 := Nat.mod_lt _ (by decide)
    have hmod : (((tritAt a w + tritAt c w + 3 - tritAt b w) % 3 : ℕ) : K3) =
        ((tritAt a w + tritAt c w + 3 - tritAt b w : ℕ) : K3) := ZMod.natCast_mod _ 3
    rw [hmod]
    have hle : tritAt b w ≤ tritAt a w + tritAt c w + 3 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    have h3 : (3 : K3) = 0 := by decide
    rw [h3]; ring
  ext i
  fin_cases i
  · exact hcoord 81 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact hcoord 27 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact hcoord 9 (Or.inr (Or.inr (Or.inl rfl)))
  · exact hcoord 3 (Or.inr (Or.inl rfl))
  · exact hcoord 1 (Or.inl rfl)

private theorem dot4_eq (a b : ℕ) :
    dot4 a b = tritAt a 1 * tritAt b 1 + tritAt a 3 * tritAt b 3 +
      (tritAt a 9 * tritAt b 9 + tritAt a 27 * tritAt b 27) := rfl

private theorem natCast_dot5 (a b : ℕ) :
    (((dot4 a b + tritAt a 81 * tritAt b 81) % 3 : ℕ) : K3) =
      decVec5 a ⬝ᵥ decVec5 b := by
  rw [ZMod.natCast_mod, dot4_eq]
  unfold decVec5
  simp only [dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.cast_add, Nat.cast_mul]
  ring

private theorem zmod3_val_eq_of_natCast {n : ℕ} {x : K3} (hn : n < 3) (h : (n : K3) = x) :
    n = x.val := by
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hn]

private theorem atRay_projection {a : ℕ} (ha : a ≤ 242) (i : Fin 13) :
    atRay (projection a) i.val = (decVec5 a ⬝ᵥ Block5D.g5 (rayVec i)).val := by
  have hcol : pcol a = projection a := beq_eq (checkRange_elim checkColCode 0 243 colCodes_ok a (Nat.zero_le a) (by omega))
  rw [← hcol]
  have hrec : pcol a = Nat.rec (motive := fun _ => ℕ) 0
      (fun j u => Nat.add u (Nat.shiftLeft
        ((dot4 a (get kernelCodes j 8 255) + tritAt a 81 * tritAt (get kernelCodes j 8 255) 81) % 3)
        (Nat.mul 2 j))) 13 :=
    nat_rec_congr 0
      (fun i u =>
        let b := get kernelCodes i 8 255
        let v := Nat.mod (Nat.add (dot4 a b) (Nat.mul (tritAt a 81) (tritAt b 81))) 3
        Nat.add u (Nat.shiftLeft v (Nat.mul 2 i)))
      (fun j u => Nat.add u (Nat.shiftLeft
        ((dot4 a (get kernelCodes j 8 255) + tritAt a 81 * tritAt (get kernelCodes j 8 255) 81) % 3)
        (Nat.mul 2 j)))
      (fun _ _ => rfl) 13
  unfold atRay
  rw [hrec, get_pack_rec2
      (fun j => (dot4 a (get kernelCodes j 8 255) + tritAt a 81 * tritAt (get kernelCodes j 8 255) 81) % 3)
      13 (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) i.isLt]
  refine zmod3_val_eq_of_natCast (Nat.mod_lt _ (by decide)) ?_
  rw [natCast_dot5, kernelCodes_eq]

private theorem atRay_offset {x y z : ℕ} (hx : x ≤ 242) (hy : y ≤ 242) (hz : z ≤ 242) (i : Fin 13) :
    atRay (offset x y z) i.val = (lamOf x y z (rayVec i) ⬝ᵥ Block5D.g5 (rayVec i)).val := by
  have hrec : offset x y z = Nat.rec (motive := fun _ => ℕ) 0
      (fun j u => Nat.add u (Nat.shiftLeft
        ((tritAt (get rayCodes j 5 31) 9 * atRay (projection x) j +
          (tritAt (get rayCodes j 5 31) 3 * atRay (projection y) j +
            tritAt (get rayCodes j 5 31) 1 * atRay (projection z) j)) % 3)
        (Nat.mul 2 j))) 13 :=
    nat_rec_congr 0
      (fun i u =>
        let v := get rayCodes i 5 31
        let e := Nat.add (Nat.mul (tritAt v 9) (atRay (projection x) i))
          (Nat.add (Nat.mul (tritAt v 3) (atRay (projection y) i))
            (Nat.mul (tritAt v 1) (atRay (projection z) i)))
        Nat.add u (Nat.shiftLeft (Nat.mod e 3) (Nat.mul 2 i)))
      (fun j u => Nat.add u (Nat.shiftLeft
        ((tritAt (get rayCodes j 5 31) 9 * atRay (projection x) j +
          (tritAt (get rayCodes j 5 31) 3 * atRay (projection y) j +
            tritAt (get rayCodes j 5 31) 1 * atRay (projection z) j)) % 3)
        (Nat.mul 2 j)))
      (fun _ _ => rfl) 13
  unfold atRay
  rw [hrec, get_pack_rec2
      (fun j =>
        (tritAt (get rayCodes j 5 31) 9 * atRay (projection x) j +
          (tritAt (get rayCodes j 5 31) 3 * atRay (projection y) j +
            tritAt (get rayCodes j 5 31) 1 * atRay (projection z) j)) % 3)
      13 (fun j _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide)) i.isLt]
  refine zmod3_val_eq_of_natCast (Nat.mod_lt _ (by decide)) ?_
  rw [ZMod.natCast_mod]
  simp only [Nat.cast_add, Nat.cast_mul, atRay_projection hx i, atRay_projection hy i,
    atRay_projection hz i, ZMod.natCast_zmod_val]
  change (rayVec i 0) * (decVec5 x ⬝ᵥ Block5D.g5 (rayVec i)) +
      ((rayVec i 1) * (decVec5 y ⬝ᵥ Block5D.g5 (rayVec i)) +
       (rayVec i 2) * (decVec5 z ⬝ᵥ Block5D.g5 (rayVec i))) = _
  simp only [lamOf, LinearMap.coe_mk, AddHom.coe_mk, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private theorem sum_ray3_eq_fin13 (f : V3 → ℕ) :
    (∑ y : V3, if Block5D.isRay3 y then f y else 0) = ∑ i : Fin 13, f (rayVec i) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun i : Fin 13 => rayVec i)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rayVec_isRay3 i⟩)
    (fun _ _ _ _ h => rayVec_inj h)
    (fun y hy => by
      obtain ⟨i, hi⟩ := rayVec_surj y (Finset.mem_filter.mp hy).2
      exact ⟨i, Finset.mem_univ i, hi⟩)
    (fun _ _ => rfl)).symm

private theorem sum_nz_eq_fin26 (f : V3 → ℕ) :
    (∑ y : V3, if y ≠ 0 then f y else 0) = ∑ i : Fin 26, f (nzVec i) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun i : Fin 26 => nzVec i)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, nzVec_ne_zero i⟩)
    (fun _ _ _ _ h => nzVec_inj h)
    (fun y hy => by
      obtain ⟨i, hi⟩ := nzVec_surj y (Finset.mem_filter.mp hy).2
      exact ⟨i, Finset.mem_univ i, hi⟩)
    (fun _ _ => rfl)).symm

private theorem countZeroRays_offset {x y z : ℕ} (hx : x ≤ 242) (hy : y ≤ 242) (hz : z ≤ 242) :
    countZeroRays (offset x y z) = Block5D.Q (lamOf x y z) := by
  unfold countZeroRays Block5D.Q
  have h1 : (Nat.rec (motive := fun _ => ℕ) 0
      (fun i v => bif Nat.beq (atRay (offset x y z) i) 0 then Nat.add v 1 else v) 13) =
      Nat.rec (motive := fun _ => ℕ) 0
        (fun i v => Nat.add v (if atRay (offset x y z) i = 0 then 1 else 0)) 13 := by
    have hgen : ∀ n, Nat.rec (motive := fun _ => ℕ) 0
        (fun i v => bif Nat.beq (atRay (offset x y z) i) 0 then Nat.add v 1 else v) n =
        Nat.rec (motive := fun _ => ℕ) 0
          (fun i v => Nat.add v (if atRay (offset x y z) i = 0 then 1 else 0)) n := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        dsimp only
        rw [ih]
        by_cases h0 : atRay (offset x y z) k = 0
        · rw [beq_of_eq h0]; simp only [h0, ↓reduceIte]; rfl
        · have hf : Nat.beq (atRay (offset x y z) k) 0 = false := by
            cases hb : Nat.beq (atRay (offset x y z) k) 0
            · rfl
            · exact absurd (beq_eq hb) h0
          rw [hf]; simp only [h0, ↓reduceIte]; rfl
    exact hgen 13
  rw [h1, nat_rec_sum]
  have hq : (∑ u : V3, if Block5D.isRay3 u ∧ lamOf x y z u ⬝ᵥ Block5D.g5 u = 0 then (1 : ℕ) else 0) =
      ∑ u : V3, if Block5D.isRay3 u then (if lamOf x y z u ⬝ᵥ Block5D.g5 u = 0 then 1 else 0) else 0 :=
    Finset.sum_congr rfl fun u _ => by by_cases h : Block5D.isRay3 u <;> simp [h]
  rw [hq, sum_ray3_eq_fin13]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [atRay_offset hx hy hz i, ZMod.val_eq_zero]

private theorem ray_pair_count (A B : K3) :
    (if A + B = 0 then (1 : ℕ) else 0) + (if -A + B = 0 then 1 else 0) =
      if A = 0 then (if B = 0 then 2 else 0) else (if B = 0 then 0 else 1) := by
  fin_cases A <;> fin_cases B <;> decide

private theorem sum_nz_eq_sum_ray3_pair (P : V3 → Prop) [DecidablePred P] :
    (∑ y : V3, if y ≠ 0 ∧ P y then (1 : ℕ) else 0) =
      ∑ y : V3, if Block5D.isRay3 y then (if P y then 1 else 0) + (if P (-y) then 1 else 0) else 0 := by
  have hpt (y : V3) :
      (if y ≠ 0 ∧ P y then (1 : ℕ) else 0) =
        (if Block5D.isRay3 y then (if P y then 1 else 0) else 0) +
        (if Block5D.isRay3 (-y) then (if P y then 1 else 0) else 0) := by
    by_cases h1 : Block5D.isRay3 y
    · simp only [h1, Block5D.isRay3_not_neg h1, Block5D.isRay3_ne_zero h1, ↓reduceIte,
        ne_eq, not_false_eq_true, true_and, add_zero]
    · by_cases h2 : Block5D.isRay3 (-y)
      · have hne : y ≠ 0 := (Block5D.ne_zero_iff_ray3 y).mpr (Or.inr h2)
        simp only [h1, h2, hne, ↓reduceIte, ne_eq, not_false_eq_true, true_and, zero_add]
      · have hz : y = 0 := by
          by_contra hne
          rcases (Block5D.ne_zero_iff_ray3 y).mp hne with h | h
          · exact h1 h
          · exact h2 h
        simp only [h1, h2, ↓reduceIte, add_zero]
        rw [hz]; simp
  simp_rw [hpt, Finset.sum_add_distrib]
  have hneg : (∑ y : V3, if Block5D.isRay3 (-y) then (if P y then (1 : ℕ) else 0) else 0) =
      ∑ y : V3, if Block5D.isRay3 y then (if P (-y) then 1 else 0) else 0 :=
    Fintype.sum_equiv (Equiv.neg V3) _ _ fun y => by
      change (if Block5D.isRay3 (-y) then (if P y then 1 else 0) else 0) =
        if Block5D.isRay3 (-y) then (if P (- -y) then 1 else 0) else 0
      rw [neg_neg]
  rw [hneg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : Block5D.isRay3 y <;> simp [h]

private theorem score_eq_U (lam : V3 →ₗ[K3] V5) (p c : ℕ) (hc : c ≤ 242)
    (hp : ∀ i : Fin 13, atRay p i.val = (lam (rayVec i) ⬝ᵥ Block5D.g5 (rayVec i)).val) :
    score p c = Block5D.U lam (decVec5 c) := by
  have hsc : score p c =
      (bif Nat.beq c 0 then 81 else 0) +
      ∑ i : Fin 13,
        (bif Nat.beq (atRay p i.val) 0 then (bif Nat.beq (atRay (projection c) i.val) 0 then 2 else 0)
         else (bif Nat.beq (atRay (projection c) i.val) 0 then 0 else 1)) :=
    (nat_rec_congr (bif Nat.beq c 0 then 81 else 0)
      (fun i v =>
        let a := atRay p i
        let b := atRay (projection c) i
        let k := bif Nat.beq a 0 then (bif Nat.beq b 0 then 2 else 0)
                 else (bif Nat.beq b 0 then 0 else 1)
        Nat.add v k)
      (fun i v => Nat.add v
        (bif Nat.beq (atRay p i) 0 then (bif Nat.beq (atRay (projection c) i) 0 then 2 else 0)
         else (bif Nat.beq (atRay (projection c) i) 0 then 0 else 1)))
      (fun _ _ => rfl) 13).trans
    (nat_rec_sum_init (bif Nat.beq c 0 then 81 else 0)
      (fun i => bif Nat.beq (atRay p i) 0 then (bif Nat.beq (atRay (projection c) i) 0 then 2 else 0)
       else (bif Nat.beq (atRay (projection c) i) 0 then 0 else 1)) 13)
  rw [hsc, Block5D.U_eq, Nat.add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_nz_eq_sum_ray3_pair, sum_ray3_eq_fin13]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp i, atRay_projection hc i]
    set A : K3 := lam (rayVec i) ⬝ᵥ Block5D.g5 (rayVec i)
    set B : K3 := decVec5 c ⬝ᵥ Block5D.g5 (rayVec i)
    have h1 : (lam (rayVec i) + decVec5 c) ⬝ᵥ Block5D.g5 (rayVec i) = A + B := add_dotProduct _ _ _
    have h2 : (lam (-rayVec i) + decVec5 c) ⬝ᵥ Block5D.g5 (-rayVec i) = -A + B := by
      rw [map_neg, Block5D.g5_neg, add_dotProduct, neg_dotProduct]
    rw [h1, h2, ray_pair_count A B]
    have hA : Nat.beq A.val 0 = decide (A = 0) := by
      by_cases h : A = 0
      · rw [decide_eq_true h, h]; rfl
      · rw [decide_eq_false h]
        cases hb : Nat.beq A.val 0
        · rfl
        · exact absurd ((ZMod.val_eq_zero _).mp (beq_eq hb)) h
    have hB : Nat.beq B.val 0 = decide (B = 0) := by
      by_cases h : B = 0
      · rw [decide_eq_true h, h]; rfl
      · rw [decide_eq_false h]
        cases hb : Nat.beq B.val 0
        · rfl
        · exact absurd ((ZMod.val_eq_zero _).mp (beq_eq hb)) h
    rw [hA, hB]
    by_cases h0 : A = 0 <;> by_cases h0' : B = 0 <;> simp [h0, h0']
  · by_cases hc0 : c = 0
    · rw [beq_of_eq hc0]; simp only [(decVec5_eq_zero_iff hc).mpr hc0, ↓reduceIte]; rfl
    · have hf : Nat.beq c 0 = false := by
        cases hb : Nat.beq c 0
        · rfl
        · exact absurd (beq_eq hb) hc0
      rw [hf]; simp only [show decVec5 c ≠ 0 from fun h => hc0 ((decVec5_eq_zero_iff hc).mp h), ↓reduceIte]; rfl

private theorem score_offset_eq_U {x y z c : ℕ} (hx : x ≤ 242) (hy : y ≤ 242) (hz : z ≤ 242)
    (hc : c ≤ 242) :
    score (offset x y z) c = Block5D.U (lamOf x y z) (decVec5 c) :=
  score_eq_U (lamOf x y z) (offset x y z) c hc (atRay_offset hx hy hz)

private theorem score_zero_eq_D {c : ℕ} (hc : c ≤ 242) :
    score 0 c = Block5D.D (decVec5 c) := by
  have h0 : ∀ i : Fin 13, atRay 0 i.val = ((0 : V3 →ₗ[K3] V5) (rayVec i) ⬝ᵥ Block5D.g5 (rayVec i)).val := by
    intro i; unfold atRay get; simp
  exact score_eq_U 0 0 c hc h0

private theorem testBit_linearTable {a : ℕ} (ha : a ≤ 80) (i : Fin 40) :
    Nat.testBit (get linearTable a 40 1099511627775) i.val = decide (decLin a (paramPt i) ≠ 0) := by
  have hlin : mark a = get linearTable a 40 1099511627775 :=
    beq_eq (checkRange_elim checkLinear 0 81 linearTable_ok a (Nat.zero_le a) (by omega))
  have hmark : mark a = Nat.rec (motive := fun _ => ℕ) 0
      (fun j u => bif Nat.beq (dot4 a (get pointCodes j 7 127) % 3) 0 then u else Nat.add u (Nat.shiftLeft 1 j)) 40 :=
    nat_rec_congr 0
      (fun i u =>
        let b := get pointCodes i 7 127
        bif Nat.beq (Nat.mod (dot4 a b) 3) 0 then u else Nat.add u (Nat.shiftLeft 1 i))
      (fun j u => bif Nat.beq (dot4 a (get pointCodes j 7 127) % 3) 0 then u else Nat.add u (Nat.shiftLeft 1 j))
      (fun _ _ => rfl) 40
  rw [← hlin, hmark, testBit_mark_rec (fun j => Nat.beq (dot4 a (get pointCodes j 7 127) % 3) 0) 40 i.isLt]
  have hdot : ((dot4 a (get pointCodes i.val 7 127) % 3 : ℕ) : K3) = decLin a (paramPt i) := by
    rw [ZMod.natCast_mod, dot4_eq]
    obtain ⟨h0, h1, h2, h3⟩ := pointCodes_spec i
    unfold decLin
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_add, Nat.cast_mul, h0, h1, h2, h3]
    ring
  have hzero : dot4 a (get pointCodes i.val 7 127) % 3 = 0 ↔ decLin a (paramPt i) = 0 := by
    constructor
    · intro hz; rw [← hdot, hz]; rfl
    · intro hz
      have := zmod3_val_eq_of_natCast (Nat.mod_lt _ (by decide)) (hdot.trans hz)
      simpa using this
  by_cases hz : decLin a (paramPt i) = 0
  · rw [beq_of_eq (hzero.mpr hz), decide_eq_false (not_not.mpr hz)]; rfl
  · have hf : Nat.beq (dot4 a (get pointCodes i.val 7 127) % 3) 0 = false := by
      cases hb : Nat.beq (dot4 a (get pointCodes i.val 7 127) % 3) 0
      · rfl
      · exact absurd (hzero.mp (beq_eq hb)) hz
    rw [hf, decide_eq_true hz]; rfl

private theorem weights_pack_eq (p q c loc : ℕ) :
    let slotFn : ℕ → ℕ := fun k =>
      if k < 13 then
        bif Nat.beq (atRay p k) 0 then 81 else 9
      else if k = 13 then
        bif Nat.beq c 0 then 729 else 81
      else
        let e := get loc (k - 14) 5 31
        let idx := Nat.land 15 e
        let kp := bif Nat.ble e 15 then 1 else 2
        let marker := kp * atRay p idx + atRay q idx
        bif Nat.beq (marker % 3) 0 then 9 else 1
    let H := Nat.rec (motive := fun _ => ℕ) 0 (fun i v =>
      Nat.add v (Nat.shiftLeft (bif Nat.beq (atRay p i) 0 then 81 else 9) (Nat.mul i 10))) 13
    let h0 := bif Nat.beq c 0 then 729 else 81
    Nat.rec (motive := fun _ => ℕ) (Nat.add H (Nat.shiftLeft h0 130))
      (fun j v =>
        let e := get loc j 5 31
        let idx := Nat.land 15 e
        let kp := bif Nat.ble e 15 then 1 else 2
        let marker := Nat.add (Nat.mul kp (atRay p idx)) (atRay q idx)
        let w := bif Nat.beq (Nat.mod marker 3) 0 then 9 else 1
        Nat.add v (Nat.shiftLeft w (Nat.mul 10 (Nat.add j 14)))) 26 =
    Nat.rec (motive := fun _ => ℕ) 0
      (fun k u => Nat.add u (Nat.shiftLeft (slotFn k) (Nat.mul 10 k))) 40 := by
  intro slotFn H h0
  have hH : H = Nat.rec (motive := fun _ => ℕ) 0
      (fun k u => Nat.add u (Nat.shiftLeft (slotFn k) (Nat.mul 10 k))) 13 := by
    have hgen : ∀ n ≤ 13, Nat.rec (motive := fun _ => ℕ) 0
        (fun i v => Nat.add v (Nat.shiftLeft (bif Nat.beq (atRay p i) 0 then 81 else 9) (Nat.mul i 10))) n =
        Nat.rec (motive := fun _ => ℕ) 0
          (fun k u => Nat.add u (Nat.shiftLeft (slotFn k) (Nat.mul 10 k))) n := by
      intro n hn; induction n with
      | zero => rfl
      | succ m ihm =>
        dsimp only; rw [ihm (by omega)]
        have hlt : m < 13 := by omega
        have hmul : Nat.mul m 10 = Nat.mul 10 m := Nat.mul_comm m 10
        rw [hmul]
        simp only [slotFn, hlt, ↓reduceIte]
    exact hgen 13 le_rfl
  have h14 : Nat.add H (Nat.shiftLeft h0 130) =
      Nat.rec (motive := fun _ => ℕ) 0
        (fun k u => Nat.add u (Nat.shiftLeft (slotFn k) (Nat.mul 10 k))) 14 := by
    rw [hH]
    change Nat.add _ (Nat.shiftLeft h0 130) = Nat.add _ (Nat.shiftLeft (slotFn 13) (Nat.mul 10 13))
    have : slotFn 13 = h0 := by simp [slotFn, h0]
    rw [this]; rfl
  rw [h14]
  have htail : ∀ m,
      Nat.rec (motive := fun _ => ℕ)
        (Nat.rec (motive := fun _ => ℕ) 0 (fun k u => Nat.add u (Nat.shiftLeft (slotFn k) (Nat.mul 10 k))) 14)
        (fun j v =>
          let e := get loc j 5 31
          let idx := Nat.land 15 e
          let kp := bif Nat.ble e 15 then 1 else 2
          let marker := Nat.add (Nat.mul kp (atRay p idx)) (atRay q idx)
          let w := bif Nat.beq (Nat.mod marker 3) 0 then 9 else 1
          Nat.add v (Nat.shiftLeft w (Nat.mul 10 (Nat.add j 14)))) m =
      Nat.rec (motive := fun _ => ℕ) 0
        (fun k u => Nat.add u (Nat.shiftLeft (slotFn k) (Nat.mul 10 k))) (m + 14) := by
    intro m; induction m with
    | zero => rfl
    | succ k ihk =>
      change Nat.add _ (Nat.shiftLeft _ (Nat.mul 10 (Nat.add k 14))) =
        Nat.add _ (Nat.shiftLeft (slotFn (k + 14)) (Nat.mul 10 (k + 14)))
      rw [ihk]
      have hs : slotFn (k + 14) =
          (let e := get loc k 5 31
           let idx := Nat.land 15 e
           let kp := bif Nat.ble e 15 then 1 else 2
           let marker := kp * atRay p idx + atRay q idx
           bif Nat.beq (marker % 3) 0 then 9 else 1) := by
        simp only [slotFn, show ¬(k + 14 < 13) by omega, show ¬(k + 14 = 13) by omega,
          ↓reduceIte, Nat.add_sub_cancel]
      rw [hs]; rfl
  exact htail 26

private theorem weights_slot {x y z c : ℕ} (hx : x ≤ 242) (hy : y ≤ 242) (hz : z ≤ 242)
    (hc : c ≤ 242) (i : Fin 40) :
    Nat.land 1023 (Nat.shiftRight (weights (offset x y z) c) (Nat.mul 10 i.val)) =
      if h1 : i.val < 13 then
        if lamOf x y z (rayVec ⟨i.val, h1⟩) ⬝ᵥ Block5D.g5 (rayVec ⟨i.val, h1⟩) = 0 then 81 else 9
      else if i.val = 13 then
        if decVec5 c = 0 then 729 else 81
      else
        if (lamOf x y z (nzVec ⟨i.val - 14, by omega⟩) + decVec5 c) ⬝ᵥ
            Block5D.g5 (nzVec ⟨i.val - 14, by omega⟩) = 0 then 9 else 1 := by
  set p := offset x y z
  let slotFn : ℕ → ℕ := fun k =>
    if k < 13 then
      bif Nat.beq (atRay p k) 0 then 81 else 9
    else if k = 13 then
      bif Nat.beq c 0 then 729 else 81
    else
      let e := get locations (k - 14) 5 31
      let idx := Nat.land 15 e
      let kp := bif Nat.ble e 15 then 1 else 2
      let marker := kp * atRay p idx + atRay (projection c) idx
      bif Nat.beq (marker % 3) 0 then 9 else 1
  have hslot_lt : ∀ k < 40, slotFn k < 2 ^ 10 := by
    intro k _
    dsimp only [slotFn]
    split_ifs
    · cases Nat.beq (atRay p k) 0 <;> decide
    · cases Nat.beq c 0 <;> decide
    · cases Nat.beq _ 0 <;> decide
  have hweights_eq : weights p c =
      Nat.rec (motive := fun _ => ℕ) 0
        (fun k u => Nat.add u (Nat.shiftLeft (slotFn k) (Nat.mul 10 k))) 40 := by
    unfold weights
    rw [nat_rec_congr _ _
      (fun j v =>
        let e := get locations j 5 31
        let idx := Nat.land 15 e
        let kp := bif Nat.ble e 15 then 1 else 2
        let marker := Nat.add (Nat.mul kp (atRay p idx)) (atRay (projection c) idx)
        let w := bif Nat.beq (Nat.mod marker 3) 0 then 9 else 1
        Nat.add v (Nat.shiftLeft w (Nat.mul 10 (Nat.add j 14)))) (fun _ _ => rfl) 26]
    exact weights_pack_eq p (projection c) c locations
  have hget : Nat.land 1023 (Nat.shiftRight (weights p c) (Nat.mul 10 i.val)) = slotFn i.val := by
    rw [hweights_eq, show Nat.mul 10 i.val = Nat.mul i.val 10 from Nat.mul_comm 10 i.val]
    exact get_pack_rec 10 slotFn 40 hslot_lt i.isLt
  rw [hget]
  dsimp only [slotFn]
  by_cases h1 : i.val < 13
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    have hray := atRay_offset hx hy hz ⟨i.val, h1⟩
    rw [hray]
    by_cases hz0 : lamOf x y z (rayVec ⟨i.val, h1⟩) ⬝ᵥ Block5D.g5 (rayVec ⟨i.val, h1⟩) = 0
    · rw [hz0]; simp only [↓reduceIte]; rfl
    · have hf : Nat.beq (lamOf x y z (rayVec ⟨i.val, h1⟩) ⬝ᵥ Block5D.g5 (rayVec ⟨i.val, h1⟩)).val 0 = false := by
        cases hb : Nat.beq _ 0
        · rfl
        · exact absurd ((ZMod.val_eq_zero _).mp (beq_eq hb)) hz0
      rw [hf]; simp only [hz0, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    by_cases h2 : i.val = 13
    · simp only [h2, ↓reduceIte]
      by_cases hc0 : c = 0
      · rw [beq_of_eq hc0]; simp only [(decVec5_eq_zero_iff hc).mpr hc0, ↓reduceIte]; rfl
      · have hf : Nat.beq c 0 = false := by
          cases hb : Nat.beq c 0
          · rfl
          · exact absurd (beq_eq hb) hc0
        rw [hf]; simp only [show decVec5 c ≠ 0 from fun h => hc0 ((decVec5_eq_zero_iff hc).mp h), ↓reduceIte]; rfl
    · simp only [h2, ↓reduceIte]
      set k : Fin 26 := ⟨i.val - 14, by omega⟩
      set e := get locations k.val 5 31
      set idx := Nat.land 15 e
      set kpNat := bif Nat.ble e 15 then 1 else 2
      set kpK : K3 := if Nat.ble e 15 = true then 1 else 2
      have hloc : ∃ h : idx < 13, nzVec k = kpK • rayVec ⟨idx, h⟩ := locations_spec k
      obtain ⟨hidx, hnz⟩ := hloc
      have hkp : (kpNat : K3) = kpK := by
        dsimp only [kpNat, kpK]; cases Nat.ble e 15 <;> decide
      have hg5 : Block5D.g5 (nzVec k) = Block5D.g5 (rayVec ⟨idx, hidx⟩) := by
        rw [hnz]
        dsimp only [kpK]
        cases Nat.ble e 15
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h2neg : (2 : K3) • rayVec ⟨idx, hidx⟩ = -rayVec ⟨idx, hidx⟩ := by
            ext j; simp; linear_combination rayVec ⟨idx, hidx⟩ j * (by decide : (3 : K3) = 0)
          rw [h2neg, Block5D.g5_neg]
        · simp only [↓reduceIte, one_smul]
      have hval : (((kpNat * atRay p idx + atRay (projection c) idx) % 3 : ℕ) : K3) =
          (lamOf x y z (nzVec k) + decVec5 c) ⬝ᵥ Block5D.g5 (nzVec k) := by
        rw [ZMod.natCast_mod, hg5, hnz]
        dsimp only [p]
        simp only [Nat.cast_add, Nat.cast_mul, hkp, atRay_offset hx hy hz ⟨idx, hidx⟩,
          atRay_projection hc ⟨idx, hidx⟩, ZMod.natCast_zmod_val, map_smul,
          smul_dotProduct, smul_eq_mul, add_dotProduct]
      have hzero : (kpNat * atRay p idx + atRay (projection c) idx) % 3 = 0 ↔
          (lamOf x y z (nzVec k) + decVec5 c) ⬝ᵥ Block5D.g5 (nzVec k) = 0 := by
        constructor
        · intro h0; rw [← hval, h0]; rfl
        · intro h0
          have := zmod3_val_eq_of_natCast (Nat.mod_lt _ (by decide)) (hval.trans h0)
          simpa using this
      change (bif Nat.beq ((kpNat * atRay p idx + atRay (projection c) idx) % 3) 0 then 9 else 1) = _
      by_cases h0 : (lamOf x y z (nzVec k) + decVec5 c) ⬝ᵥ Block5D.g5 (nzVec k) = 0
      · rw [beq_of_eq (hzero.mpr h0)]; simp only [h0, ↓reduceIte]; rfl
      · have hf : Nat.beq ((kpNat * atRay p idx + atRay (projection c) idx) % 3) 0 = false := by
          cases hb : Nat.beq _ 0
          · rfl
          · exact absurd (hzero.mp (beq_eq hb)) h0
        rw [hf]; simp only [h0, ↓reduceIte]; rfl

private theorem sum_fin40_split (f : Fin 40 → ℕ) :
    (∑ i : Fin 40, f i) =
      (∑ i : Fin 13, f ⟨i.val, by omega⟩) +
      f ⟨13, by decide⟩ +
      (∑ i : Fin 26, f ⟨i.val + 14, by omega⟩) := by
  have h1 : (∑ i : Fin 40, f i) =
      (∑ i : Fin 14, f ⟨i.val, by omega⟩) + (∑ i : Fin 26, f ⟨i.val + 14, by omega⟩) := by
    rw [Fin.sum_univ_add (a := 14) (b := 26) (f := f)]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext rfl))
      (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp [Fin.natAdd]; omega)))
  rw [h1, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

private theorem getWeight_eq_sum (w act : ℕ) :
    getWeight w act =
      ∑ i : Fin 40,
        if Nat.beq (Nat.land (Nat.shiftRight act i.val) 1) 1 = true then
          Nat.land 1023 (Nat.shiftRight w (Nat.mul 10 i.val))
        else 0 :=
  (nat_rec_congr 0
    (fun i total =>
      bif Nat.beq (Nat.land (Nat.shiftRight act i) 1) 1 then
        Nat.add total (Nat.land 1023 (Nat.shiftRight w (Nat.mul 10 i)))
      else total)
    (fun i total =>
      Nat.add total (if Nat.beq (Nat.land (Nat.shiftRight act i) 1) 1 = true then
        Nat.land 1023 (Nat.shiftRight w (Nat.mul 10 i)) else 0))
    (fun i total => by cases Nat.beq (Nat.land (Nat.shiftRight act i) 1) 1 <;> simp) 40).trans
  (nat_rec_sum (fun i =>
    if Nat.beq (Nat.land (Nat.shiftRight act i) 1) 1 = true then
      Nat.land 1023 (Nat.shiftRight w (Nat.mul 10 i)) else 0) 40)

private theorem getWeight_eq_midX {x y z c a b : ℕ}
    (hx : x ≤ 242) (hy : y ≤ 242) (hz : z ≤ 242) (hc : c ≤ 242)
    (ha : a ≤ 80) (hb : b ≤ 80) :
    getWeight (weights (offset x y z) c)
      (Nat.lor (get linearTable a 40 1099511627775) (get linearTable b 40 1099511627775)) =
      Block5D.midX (lamOf x y z) (decVec5 c) (decLin a) (decLin b) := by
  set act := Nat.lor (get linearTable a 40 1099511627775) (get linearTable b 40 1099511627775)
  have hact (i : Fin 40) :
      Nat.beq (Nat.land (Nat.shiftRight act i.val) 1) 1 =
        decide (decLin a (paramPt i) ≠ 0 ∨ decLin b (paramPt i) ≠ 0) := by
    have hbit : Nat.testBit act i.val = decide (decLin a (paramPt i) ≠ 0 ∨ decLin b (paramPt i) ≠ 0) := by
      change Nat.testBit (get linearTable a 40 1099511627775 ||| get linearTable b 40 1099511627775) i.val = _
      rw [Nat.testBit_lor, testBit_linearTable ha i, testBit_linearTable hb i]
      by_cases h1 : decLin a (paramPt i) ≠ 0 <;> by_cases h2 : decLin b (paramPt i) ≠ 0 <;> simp [h1, h2]
    rw [← hbit, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    have hl := land_two_pow_sub_one (act >>> i.val) 1
    simp only [pow_one] at hl
    change Nat.beq (Nat.land (act >>> i.val) 1) 1 = _
    rw [hl]
    rcases Nat.mod_two_eq_zero_or_one (act >>> i.val) with h | h <;> rw [h] <;> rfl
  rw [getWeight_eq_sum]
  let term : Fin 40 → ℕ := fun i =>
    if decLin a (paramPt i) ≠ 0 ∨ decLin b (paramPt i) ≠ 0 then
      if h1 : i.val < 13 then
        if lamOf x y z (rayVec ⟨i.val, h1⟩) ⬝ᵥ Block5D.g5 (rayVec ⟨i.val, h1⟩) = 0 then 81 else 9
      else if i.val = 13 then
        if decVec5 c = 0 then 729 else 81
      else
        if (lamOf x y z (nzVec ⟨i.val - 14, by omega⟩) + decVec5 c) ⬝ᵥ
            Block5D.g5 (nzVec ⟨i.val - 14, by omega⟩) = 0 then 9 else 1
    else 0
  have hsum_eq : (∑ i : Fin 40, if Nat.beq (Nat.land (Nat.shiftRight act i.val) 1) 1 = true then
      Nat.land 1023 (Nat.shiftRight (weights (offset x y z) c) (Nat.mul 10 i.val)) else 0) =
      ∑ i : Fin 40, term i :=
    Finset.sum_congr rfl fun i _ => by
      simp only [hact i, decide_eq_true_eq, weights_slot hx hy hz hc i, term]
  rw [hsum_eq, sum_fin40_split term]
  unfold Block5D.midX
  have hpart1 : (∑ i : Fin 13, term ⟨i.val, by omega⟩) =
      ∑ u : V3, if Block5D.isRay3 u ∧ (decLin a (0, u) ≠ 0 ∨ decLin b (0, u) ≠ 0) then
        (if lamOf x y z u ⬝ᵥ Block5D.g5 u = 0 then 81 else 9) else 0 := by
    have hq : (∑ u : V3, if Block5D.isRay3 u ∧ (decLin a (0, u) ≠ 0 ∨ decLin b (0, u) ≠ 0) then
        (if lamOf x y z u ⬝ᵥ Block5D.g5 u = 0 then 81 else 9) else 0) =
        ∑ u : V3, if Block5D.isRay3 u then
          (if decLin a (0, u) ≠ 0 ∨ decLin b (0, u) ≠ 0 then
            (if lamOf x y z u ⬝ᵥ Block5D.g5 u = 0 then 81 else 9) else 0) else 0 :=
      Finset.sum_congr rfl fun u _ => by by_cases h : Block5D.isRay3 u <;> simp [h]
    rw [hq, sum_ray3_eq_fin13]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [term, paramPt, i.isLt, ↓reduceDIte]
  have hpart2 : term ⟨13, by decide⟩ + (∑ i : Fin 26, term ⟨i.val + 14, by omega⟩) =
      ∑ u : V3, if decLin a (1, u) ≠ 0 ∨ decLin b (1, u) ≠ 0 then
        (if u = 0 then (if decVec5 c = 0 then 729 else 81)
         else (if (lamOf x y z u + decVec5 c) ⬝ᵥ Block5D.g5 u = 0 then 9 else 1)) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V3))]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [term, paramPt, show ¬(13 < 13) by decide, ↓reduceDIte, ↓reduceIte]
    · have herase : (∑ u ∈ Finset.univ.erase (0 : V3),
          if decLin a (1, u) ≠ 0 ∨ decLin b (1, u) ≠ 0 then
            (if u = 0 then (if decVec5 c = 0 then 729 else 81)
             else (if (lamOf x y z u + decVec5 c) ⬝ᵥ Block5D.g5 u = 0 then 9 else 1)) else 0) =
          ∑ u : V3, if u ≠ 0 then
            (if decLin a (1, u) ≠ 0 ∨ decLin b (1, u) ≠ 0 then
              (if (lamOf x y z u + decVec5 c) ⬝ᵥ Block5D.g5 u = 0 then 9 else 1) else 0) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V3))]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun u hu => by
          have hu0 := (Finset.mem_erase.mp hu).1
          simp [hu0]
      rw [herase, sum_nz_eq_fin26]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [term, paramPt, show ¬(i.val + 14 < 13) by omega, show ¬(i.val + 14 = 13) by omega,
        ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
  rw [hpart1, ← hpart2, Nat.add_assoc]

private theorem marks_sound {w : ℕ} :
    ∀ (n word X : ℕ), Nat.testBit (marks w n word) X = true →
      ∃ a b, a ≤ 80 ∧ b ≤ 80 ∧
        X = getWeight w (Nat.lor (get linearTable a 40 1099511627775)
          (get linearTable b 40 1099511627775)) := by
  intro n
  induction n with
  | zero =>
    intro word X hbit
    change Nat.testBit 0 X = true at hbit
    rw [Nat.zero_testBit] at hbit; cases hbit
  | succ k ih =>
    intro word X hbit
    set a := Nat.land word 127
    set b := Nat.land (Nat.shiftRight word 7) 127
    change Nat.testBit (bif Nat.ble a 80 && Nat.ble b 80 then
      (1 <<< getWeight w (Nat.lor (get linearTable a 40 1099511627775)
        (get linearTable b 40 1099511627775))) ||| marks w k (Nat.shiftRight word 14)
      else marks w k (Nat.shiftRight word 14)) X = true at hbit
    cases hcond : (Nat.ble a 80 && Nat.ble b 80)
    · rw [hcond] at hbit
      exact ih (Nat.shiftRight word 14) X hbit
    · rw [hcond] at hbit
      dsimp only [cond] at hbit
      rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
      rcases hbit with h0 | h1
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h0
        exact ⟨a, b, ble_le (bool_and_left hcond), ble_le (bool_and_right hcond), h0.symm⟩
      · exact ih (Nat.shiftRight word 14) X h1

private theorem scorePack_sound {n c : ℕ} (hn : n < 10) (hc : c ≤ 242) :
    lookup (scorePack n) c = score (pencilOff n) c := by
  have hok : checkRange (checkScoreAt n) 0 243 = true := by
    match n with
    | 0 => exact scorePack_0
    | 1 => exact scorePack_1
    | 2 => exact scorePack_2
    | 3 => exact scorePack_3
    | 4 => exact scorePack_4
    | 5 => exact scorePack_5
    | 6 => exact scorePack_6
    | 7 => exact scorePack_7
    | 8 => exact scorePack_8
    | 9 => exact scorePack_9
    | m + 10 => omega
  exact beq_eq (checkRange_elim (checkScoreAt n) 0 243 hok c (Nat.zero_le c) (by omega))

private theorem descent_sound {c : ℕ} (hc : c ≤ 242) :
    lookup descent c = score 0 c :=
  beq_eq (checkRange_elim checkDescentAt 0 243 descent_ok c (Nat.zero_le c) (by omega))

private theorem gap_witness (u v d sel : ℕ) :
    ∃ zK eK : K3,
      (if zK ≠ eK then u else 0) + (if zK ≠ -eK then v else 0) + (if eK ≠ 0 then d else 0) =
        (bif Nat.beq sel 0 then 0 else
         bif Nat.beq sel 1 then u + v else
         bif Nat.beq sel 2 then u + d else
         bif Nat.beq sel 3 then v + d else u + v + d) := by
  cases Nat.beq sel 0
  · cases Nat.beq sel 1
    · cases Nat.beq sel 2
      · cases Nat.beq sel 3
        · exact ⟨0, 1, by simp [show (0 : K3) ≠ 1 by decide, show (0 : K3) ≠ -1 by decide, show (1 : K3) ≠ 0 by decide]⟩
        · exact ⟨1, 1, by simp [show (1 : K3) ≠ -1 by decide, show (1 : K3) ≠ 0 by decide]⟩
      · exact ⟨2, 1, by simp [show (2 : K3) = -1 by decide, show (-1 : K3) ≠ 1 by decide, show (1 : K3) ≠ 0 by decide]⟩
    · exact ⟨1, 0, by simp [show (1 : K3) ≠ 0 by decide]⟩
  · exact ⟨0, 0, by simp⟩

private theorem move_sound {T word J : ℕ} (hbit : Nat.testBit (move T word) J = true) :
    ∃ (lam : V3 →ₗ[K3] V5) (a b c : V5) (l1 l2 : (K3 × V3) →ₗ[K3] K3) (z e : K3),
      Block5D.midT lam a b c = T ∧ Block5D.midJ lam a b c l1 l2 z e = J := by
  set gIdx := Nat.land word 127
  set group := groupPack gIdx
  set c := Nat.land group 255
  set n := Nat.land (Nat.shiftRight group 8) 15
  set base := Nat.land (Nat.shiftRight group 12) 2047
  set a := Nat.land (Nat.shiftRight word 7) 255
  set b := Nat.land (Nat.shiftRight word 15) 255
  set sel := Nat.land (Nat.shiftRight word 23) 7
  set u := lookup (scorePack n) a
  set v := lookup (scorePack n) b
  set d := lookup descent (ternary c a b)
  set total := u + v + d
  set gap := bif Nat.beq sel 0 then 0 else
            bif Nat.beq sel 1 then u + v else
            bif Nat.beq sel 2 then u + d else
            bif Nat.beq sel 3 then v + d else total
  change Nat.testBit (bif Nat.blt gIdx 99 && Nat.ble a 242 && Nat.ble b 242 && Nat.beq (base + total) T
    then (Nat.shiftRight group 23) <<< gap else 0) J = true at hbit
  cases hcond : (Nat.blt gIdx 99 && Nat.ble a 242 && Nat.ble b 242 && Nat.beq (base + total) T)
  · rw [hcond] at hbit
    change Nat.testBit 0 J = true at hbit
    rw [Nat.zero_testBit] at hbit; cases hbit
  · rw [hcond] at hbit
    dsimp only [cond] at hbit
    have hT : base + total = T := beq_eq (bool_and_right hcond)
    have h1 := bool_and_left hcond
    have hb242 : b ≤ 242 := ble_le (bool_and_right h1)
    have h2 := bool_and_left h1
    have ha242 : a ≤ 242 := ble_le (bool_and_right h2)
    have hgIdx : gIdx < 99 := blt_lt (bool_and_left h2)
    have hgrp := checkRange_elim checkGroupIdx 0 99 groups_ok gIdx (Nat.zero_le gIdx) hgIdx
    change (Nat.blt n 10 && Nat.ble c 242 &&
      Nat.beq base (81 * countZeroRays (pencilOff n) + 9 * lookup (scorePack n) c) &&
      Nat.beq (Nat.shiftRight group 23)
        (marks (weights (pencilOff n) c) (Nat.land (groupWit gIdx) 63) (Nat.shiftRight (groupWit gIdx) 6))) = true at hgrp
    have hxMask : Nat.shiftRight group 23 =
        marks (weights (pencilOff n) c) (Nat.land (groupWit gIdx) 63) (Nat.shiftRight (groupWit gIdx) 6) :=
      beq_eq (bool_and_right hgrp)
    have hg1 := bool_and_left hgrp
    have hbase : base = 81 * countZeroRays (pencilOff n) + 9 * lookup (scorePack n) c :=
      beq_eq (bool_and_right hg1)
    have hg2 := bool_and_left hg1
    have hn10 : n < 10 := blt_lt (bool_and_left hg2)
    have hc242 : c ≤ 242 := ble_le (bool_and_right hg2)
    have hpenc := checkRange_elim checkPencilOff 0 10 pencilOff_ok n (Nat.zero_le n) hn10
    set px := Nat.land (pencilSpec n) 255
    set py := Nat.land (Nat.shiftRight (pencilSpec n) 8) 255
    set pz := Nat.land (Nat.shiftRight (pencilSpec n) 16) 255
    change (Nat.ble px 242 && Nat.ble py 242 && Nat.ble pz 242 &&
      Nat.beq (pencilOff n) (offset px py pz)) = true at hpenc
    have hpoff : pencilOff n = offset px py pz := beq_eq (bool_and_right hpenc)
    have hp1 := bool_and_left hpenc
    have hpz : pz ≤ 242 := ble_le (bool_and_right hp1)
    have hp2 := bool_and_left hp1
    have hpy : py ≤ 242 := ble_le (bool_and_right hp2)
    have hpx : px ≤ 242 := ble_le (bool_and_left hp2)
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
    rw [hxMask] at hbit
    obtain ⟨s1, s2, hs1, hs2, hXeq⟩ := marks_sound _ _ (J - gap) hbit.2
    let lam := lamOf px py pz
    have hQ : countZeroRays (pencilOff n) = Block5D.Q lam := by
      rw [hpoff]; exact countZeroRays_offset hpx hpy hpz
    have hUc : lookup (scorePack n) c = Block5D.U lam (decVec5 c) := by
      rw [scorePack_sound hn10 hc242, hpoff]; exact score_offset_eq_U hpx hpy hpz hc242
    have hUa : u = Block5D.U lam (decVec5 a) := by
      dsimp only [u]; rw [scorePack_sound hn10 ha242, hpoff]; exact score_offset_eq_U hpx hpy hpz ha242
    have hUb : v = Block5D.U lam (decVec5 b) := by
      dsimp only [v]; rw [scorePack_sound hn10 hb242, hpoff]; exact score_offset_eq_U hpx hpy hpz hb242
    have hD : d = Block5D.D (decVec5 c - (decVec5 b - decVec5 a)) := by
      dsimp only [d]
      rw [descent_sound (ternary_le_242 c a b), score_zero_eq_D (ternary_le_242 c a b), decVec5_ternary]
    have hmidT : Block5D.midT lam (decVec5 a) (decVec5 b) (decVec5 c) = T := by
      unfold Block5D.midT
      rw [← hQ, ← hUc, ← hUa, ← hUb, ← hD]
      omega
    have hmidX : Block5D.midX lam (decVec5 c) (decLin s1) (decLin s2) = J - gap := by
      rw [hXeq, hpoff]
      exact (getWeight_eq_midX hpx hpy hpz hc242 hs1 hs2).symm
    obtain ⟨zK, eK, hze⟩ := gap_witness u v d sel
    refine ⟨lam, decVec5 a, decVec5 b, decVec5 c, decLin s1, decLin s2, zK, eK, hmidT, ?_⟩
    unfold Block5D.midJ
    rw [hmidX, ← hUa, ← hUb, ← hD]
    have hassoc : J - gap + (if zK ≠ eK then u else 0) + (if zK ≠ -eK then v else 0) + (if eK ≠ 0 then d else 0) =
        (J - gap) + ((if zK ≠ eK then u else 0) + (if zK ≠ -eK then v else 0) + (if eK ≠ 0 then d else 0)) := by
      omega
    rw [hassoc, hze]
    exact Nat.sub_add_cancel hbit.1

private theorem getLine_sound {T : ℕ} :
    ∀ (n word J : ℕ), Nat.testBit (getLine T n word) J = true →
      ∃ w, Nat.testBit (move T w) J = true := by
  intro n
  induction n with
  | zero =>
    intro word J hbit
    change Nat.testBit 0 J = true at hbit
    rw [Nat.zero_testBit] at hbit; cases hbit
  | succ k ih =>
    intro word J hbit
    change Nat.testBit (move T word ||| getLine T k (Nat.shiftRight word 26)) J = true at hbit
    rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
    rcases hbit with h0 | h1
    · exact ⟨word, h0⟩
    · exact ih (Nat.shiftRight word 26) J h1

theorem tr_sound {T J : ℕ} (hT : T < 2048) (hbit : Nat.testBit (tr T) J = true) :
    ∃ (lam : V3 →ₗ[K3] V5) (a b c : V5) (l1 l2 : (K3 × V3) →ₗ[K3] K3) (z e : K3),
      Block5D.midT lam a b c = T ∧ Block5D.midJ lam a b c l1 l2 z e = J := by
  have hrow : tr T = getLine T (Nat.land (dWit T) 63) (Nat.shiftRight (dWit T) 6) :=
    beq_eq (checkRange_elim checkRowD 0 2048 d_all_ok T (Nat.zero_le T) hT)
  rw [hrow] at hbit
  obtain ⟨w, hw⟩ := getLine_sound _ _ J hbit
  exact move_sound hw

theorem val_hasCount {j q m f t : ℕ}
    (hbit : Nat.testBit (val j) q = true)
    (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    (ht : t + 48 * f * j = m * (58923 + 16 * q)) :
    HasCount t := by
  obtain ⟨_, hq300, hq2348, htr⟩ := val_bit_to_tr hbit
  obtain ⟨lam, a, b, c, l1, l2, z, e, hT, hJ⟩ := tr_sound (by omega) htr
  refine Block5D.hasCount_mid_block lam a b c l1 l2 z e m f hm hf hlt hq ?_
  rw [hJ, hT]
  have heq : 63723 + 16 * (q - 300) = 58923 + 16 * q := by omega
  rw [heq]
  exact ht

-- Section 5: Row, slice, band, and chain soundness (Dict05 + Rows01..12)

private theorem testInv_slot {m : ℕ} :
    ∀ (modulus stored idx : ℕ), testInv m modulus stored = true → idx < modulus →
      let fword := Nat.shiftRight stored (Nat.mul 22 idx)
      let g := Nat.land fword 2047
      let inv := Nat.land (Nat.shiftRight fword 11) 2047
      validG m g = true ∧ Nat.mod (Nat.add 1 (Nat.mul g inv)) m = 0 := by
  intro modulus
  induction modulus with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro stored idx h hidx
    unfold testInv at h
    have h1 := bool_and_left h
    have hrest := bool_and_right h
    cases idx with
    | zero =>
      exact ⟨bool_and_left h1, beq_eq (bool_and_right h1)⟩
    | succ idx' =>
      have hsr : Nat.shiftRight stored (Nat.mul 22 (idx' + 1)) =
          Nat.shiftRight (Nat.shiftRight stored 22) (Nat.mul 22 idx') := by
        rw [shiftRight_shiftRight]
        congr 1; change 22 * (idx' + 1) = 22 + 22 * idx'; omega
      dsimp only
      rw [hsr]
      exact ih (Nat.shiftRight stored 22) idx' hrest (by omega)

private theorem aux_props {m modulus stored : ℕ}
    (hpos : 0 < modulus) (hinv : testInv m modulus stored = true) :
    Odd m ∧ 0 < m ∧ ¬ 3 ∣ m := by
  obtain ⟨hvg, hmod⟩ := testInv_slot modulus stored 0 hinv hpos
  change validG m (Nat.land stored 2047) = true at hvg
  change (1 + Nat.land stored 2047 * Nat.land (Nat.shiftRight stored 11) 2047) % m = 0 at hmod
  obtain ⟨hm, hg6, hlt, _⟩ := validG_sound hvg
  refine ⟨hm, by omega, fun h3 => ?_⟩
  have h1 : 3 ∣ (1 + Nat.land stored 2047 * Nat.land (Nat.shiftRight stored 11) 2047) :=
    dvd_trans h3 (Nat.dvd_of_mod_eq_zero hmod)
  have h2 : 3 ∣ Nat.land stored 2047 := by
    have : Nat.land stored 2047 % 3 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  have h3' : 3 ∣ Nat.land stored 2047 * Nat.land (Nat.shiftRight stored 11) 2047 :=
    dvd_mul_of_dvd_left h2 _
  have h4 : 3 ∣ 1 := (Nat.dvd_add_left h3').mp h1
  exact absurd (Nat.le_of_dvd (by decide) h4) (by decide)

private def rep3 : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 8 * rep3 k

private theorem mul_seven_rep3 (k : ℕ) : 7 * rep3 k = 2 ^ (3 * k) - 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold rep3
    have h1 : 7 * (1 + 8 * rep3 n) = 7 + 8 * (7 * rep3 n) := by ring
    have hpow : 2 ^ (3 * (n + 1)) = 8 * 2 ^ (3 * n) := by
      rw [Nat.mul_succ, pow_add, mul_comm]; rfl
    rw [h1, ih]
    have hpos : 1 ≤ 2 ^ (3 * n) := Nat.one_le_two_pow
    omega

private theorem testBit_rep3_mod3 :
    ∀ (k j : ℕ), Nat.testBit (rep3 k) j = true → j % 3 = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hb
    change Nat.testBit 0 j = true at hb
    rw [Nat.zero_testBit] at hb; cases hb
  | succ n ih =>
    intro j hb
    unfold rep3 at hb
    have h1 : 1 + 8 * rep3 n = rep3 n * 2 ^ 3 + 1 := by ring
    rw [h1, testBit_mul_two_pow_add (by decide : 1 < 2 ^ 3)] at hb
    by_cases hlt : j < 3
    · simp only [hlt, ↓reduceIte] at hb
      cases j with
      | zero => rfl
      | succ j' =>
        rw [testBit_one_succ] at hb; cases hb
    · simp only [hlt, ↓reduceIte] at hb
      have hsub := ih (j - 3) hb
      omega

private theorem exempt_sound {m q0 width r z : ℕ} (hm3 : ¬ 3 ∣ m)
    (hb : Nat.testBit (exempt m q0 width r) z = true) :
    3 ∣ (m * (58923 + 16 * (q0 + z)) + 16 * r) := by
  unfold exempt at hb
  set y := ((3 - m % 3) * r + (3 - q0 % 3)) % 3
  set k := (width + 2) / 3
  have hdiv : Nat.div (mask (3 * k)) 7 = rep3 k := by
    change mask (3 * k) / 7 = rep3 k
    rw [mask_eq, ← mul_seven_rep3 k, Nat.mul_div_right _ (by decide)]
  change Nat.testBit (Nat.div (mask (3 * k)) 7 <<< y) z = true at hb
  rw [hdiv, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hmod : (z - y) % 3 = 0 := testBit_rep3_mod3 k (z - y) hb.2
  have hz_mod : z % 3 = y % 3 := by omega
  have hm_ne : m % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
  have h58923 : 58923 % 3 = 0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  have hm_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm_cases with hm1 | hm2
  · have hy : y % 3 = (2 * r + (3 - q0 % 3)) % 3 := by dsimp only [y]; rw [hm1]; simp
    have : (m * (58923 + 16 * (q0 + z)) + 16 * r) % 3 =
        ((m % 3) * (58923 % 3 + (16 % 3) * ((q0 % 3 + z % 3) % 3)) + (16 % 3) * (r % 3)) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [this, hm1, h58923, hz_mod, hy]
    have hq0 := Nat.mod_lt q0 (by decide : 0 < 3)
    have hr3 := Nat.mod_lt r (by decide : 0 < 3)
    have hr' : (2 * r + (3 - q0 % 3)) % 3 = (2 * (r % 3) + (3 - q0 % 3)) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [hr']; omega
  · have hy : y % 3 = (1 * r + (3 - q0 % 3)) % 3 := by dsimp only [y]; rw [hm2]; simp
    have : (m * (58923 + 16 * (q0 + z)) + 16 * r) % 3 =
        ((m % 3) * (58923 % 3 + (16 % 3) * ((q0 % 3 + z % 3) % 3)) + (16 % 3) * (r % 3)) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [this, hm2, h58923, hz_mod, hy]
    have hq0 := Nat.mod_lt q0 (by decide : 0 < 3)
    have hr3 := Nat.mod_lt r (by decide : 0 < 3)
    have hr' : (1 * r + (3 - q0 % 3)) % 3 = (1 * (r % 3) + (3 - q0 % 3)) % 3 := by
      simp [Nat.add_mod]
    rw [hr']; omega

private theorem project_sound {m modulus stored q0 r digit z : ℕ}
    (hpos : 0 < modulus) (hinv : testInv m modulus stored = true)
    (hb : Nat.testBit (project val m modulus stored q0 r digit) z = true) :
    HasCount (m * (58923 + 16 * (q0 + z)) + 16 * r) := by
  unfold project at hb
  set idx := digit % modulus
  have hidx : idx < modulus := Nat.mod_lt digit hpos
  obtain ⟨hvg, hmod⟩ := testInv_slot modulus stored idx hinv hidx
  set fword := Nat.shiftRight stored (Nat.mul 22 idx)
  set g := Nat.land fword 2047
  set inverse := Nat.land (Nat.shiftRight fword 11) 2047
  set j := m * (digit / modulus) + (r * inverse) % m
  set h := (r + g * j) / m
  obtain ⟨hm, hg6, hlt, hq⟩ := validG_sound hvg
  set f := g / 3
  have hg_eq : g = 3 * f := by omega
  have hf_odd : Odd f := Nat.odd_iff.mpr (by omega)
  have hdiv_m : m ∣ (r + g * j) := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (r + g * j) % m = (r + g * (r * inverse)) % m := by
      dsimp only [j]
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_mod, Nat.mul_mod, Nat.mod_mod,
        ← Nat.mul_mod, ← Nat.add_mod]
      have hcomm : r + g * (m * (digit / modulus)) = r + (g * (digit / modulus)) * m := by ring
      rw [hcomm, Nat.add_assoc, Nat.add_comm ((g * (digit / modulus)) * m), ← Nat.add_assoc,
        Nat.add_mul_mod_self_right]
    rw [h1]
    have h2 : r + g * (r * inverse) = r * (1 + g * inverse) := by ring
    have hmod' : (1 + g * inverse) % m = 0 := hmod
    rw [h2, Nat.mul_mod, hmod', Nat.mul_zero, Nat.zero_mod]
  have hmh : m * h = r + 3 * f * j := by
    have := Nat.mul_div_cancel' hdiv_m
    dsimp only [h]; rw [this, hg_eq]
  change Nat.testBit (val j >>> (q0 + h)) z = true at hb
  rw [Nat.testBit_shiftRight] at hb
  refine val_hasCount hb hm hf_odd (by omega) (by rwa [← hg_eq]) ?_
  calc m * (58923 + 16 * (q0 + z)) + 16 * r + 48 * f * j
      = m * (58923 + 16 * (q0 + z)) + 16 * (r + 3 * f * j) := by ring
    _ = m * (58923 + 16 * (q0 + z)) + 16 * (m * h) := by rw [hmh]
    _ = m * (58923 + 16 * (q0 + h + z)) := by ring

private theorem atRow_sound {m modulus w stored q0 r : ℕ}
    (hpos : 0 < modulus) (hinv : testInv m modulus stored = true) :
    ∀ (n bits z : ℕ), Nat.testBit (atRow val m modulus w stored q0 r n bits) z = true →
      HasCount (m * (58923 + 16 * (q0 + z)) + 16 * r) := by
  intro n
  induction n with
  | zero =>
    intro bits z hb
    change Nat.testBit 0 z = true at hb
    rw [Nat.zero_testBit] at hb; cases hb
  | succ k ih =>
    intro bits z hb
    change Nat.testBit (project val m modulus stored q0 r (Nat.land bits (mask w)) |||
      atRow val m modulus w stored q0 r k (Nat.shiftRight bits w)) z = true at hb
    rw [Nat.testBit_lor, Bool.or_eq_true] at hb
    rcases hb with h0 | h1
    · exact project_sound hpos hinv h0
    · exact ih (Nat.shiftRight bits w) z h1

private theorem alt_sound {t u f j : ℕ} (h : alt t u f j = true) : HasCount t := by
  unfold alt at h
  have h1 := bool_and_left h
  have hbit := testBit_of_shiftRight_land_one (beq_eq (bool_and_right h))
  have hvg := bool_and_left h1
  have heq := beq_eq (bool_and_right h1)
  obtain ⟨hu, hg6, hlt, hq⟩ := validG_sound hvg
  have hg6' : (3 * f) % 6 = 3 := hg6
  have hf_odd : Odd f := Nat.odd_iff.mpr (by omega)
  refine val_hasCount hbit hu hf_odd hlt hq ?_
  calc t + 48 * f * j
      = t + 16 * (3 * f) * j := by ring
    _ = u * 58923 + u * 16 * ((t + 16 * (3 * f) * j - u * 58923) / (u * 16)) := heq
    _ = u * (58923 + 16 * ((t + 16 * (3 * f) * j - u * 58923) / (u * 16))) := by ring

private theorem patch_sound {m t0 width : ℕ} (ht0 : Odd t0) :
    ∀ (n pack r0 z0 : ℕ), z0 < width →
      Nat.testBit (patch m t0 width n pack) (z0 + r0 * width) = true →
      HasCount (t0 + 16 * (m * z0 + r0)) := by
  intro n
  induction n with
  | zero =>
    intro pack r0 z0 _ hb
    change Nat.testBit 0 _ = true at hb
    rw [Nat.zero_testBit] at hb; cases hb
  | succ k ih =>
    intro pack r0 z0 hz0 hb
    unfold patch at hb
    set r := Nat.land pack 15
    set z := Nat.land (Nat.shiftRight pack 4) 2047
    set u := Nat.land (Nat.shiftRight pack 15) 2047
    set f := Nat.land (Nat.shiftRight pack 26) 511
    set j := Nat.land (Nat.shiftRight pack 35) 2047
    set t := t0 + 16 * (m * z + r)
    set ok := bif Nat.beq u 0 then valid t f else alt t u f j
    change Nat.testBit ((bif Nat.blt z width && ok then 1 <<< (z + r * width) else 0) |||
      patch m t0 width k (Nat.shiftRight pack 46)) (z0 + r0 * width) = true at hb
    rw [Nat.testBit_lor, Bool.or_eq_true] at hb
    rcases hb with h0 | h1
    · cases hcond : (Nat.blt z width && ok)
      · rw [hcond] at h0
        change Nat.testBit 0 _ = true at h0
        rw [Nat.zero_testBit] at h0; cases h0
      · rw [hcond] at h0
        dsimp only [cond] at h0
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h0
        have hz_lt : z < width := blt_lt (bool_and_left hcond)
        have hok : ok = true := bool_and_right hcond
        have hz_eq : z = z0 := by
          have hmod1 : (z + r * width) % width = z := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz_lt]
          have hmod2 : (z0 + r0 * width) % width = z0 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz0]
          rw [← hmod1, h0, hmod2]
        have hr_eq : r = r0 := by
          have hw_pos : 0 < width := by omega
          have hdiv1 : (z + r * width) / width = r := by
            rw [Nat.add_mul_div_right _ _ hw_pos, Nat.div_eq_of_lt hz_lt, Nat.zero_add]
          have hdiv2 : (z0 + r0 * width) / width = r0 := by
            rw [Nat.add_mul_div_right _ _ hw_pos, Nat.div_eq_of_lt hz0, Nat.zero_add]
          rw [← hdiv1, h0, hdiv2]
        have ht_eq : t = t0 + 16 * (m * z0 + r0) := by dsimp only [t]; rw [hz_eq, hr_eq]
        rw [← ht_eq]
        dsimp only [ok] at hok
        cases hu0 : Nat.beq u 0
        · rw [hu0] at hok; exact alt_sound hok
        · rw [hu0] at hok
          have hot : Odd t := by
            rcases ht0 with ⟨c, rfl⟩
            exact ⟨c + 8 * (m * z + r), by dsimp only [t]; omega⟩
          exact valid_sound hok hot
    · exact ih (Nat.shiftRight pack 46) r0 z0 hz0 h1

private theorem countRows_sound {m modulus w stored q0 width : ℕ}
    (hpos : 0 < modulus) (hinv : testInv m modulus stored = true) :
    ∀ (k r bits extra : ℕ),
      (∀ j < k, ∀ z < width, Nat.testBit extra (z + j * width) = true →
        HasCount (m * (58923 + 16 * (q0 + z)) + 16 * (r + j))) →
      countRows val m modulus w stored q0 width k r bits extra = true →
      ∀ j < k, ∀ z < width, ¬ 3 ∣ (m * (58923 + 16 * (q0 + z)) + 16 * (r + j)) →
        HasCount (m * (58923 + 16 * (q0 + z)) + 16 * (r + j)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ k' ih =>
    intro r bits extra hextra hchk j hj z hz hndvd
    unfold countRows at hchk
    set amount := Nat.land bits 31
    set body := Nat.shiftRight bits 5
    set acc := atRow val m modulus w stored q0 r amount body
    set allBits := Nat.lor acc (Nat.lor extra (exempt m q0 width r))
    have hrow : Nat.land allBits (mask width) = mask width := beq_eq (bool_and_left hchk)
    have hrest := bool_and_right hchk
    cases j with
    | zero =>
      have hmask_bit : Nat.testBit (mask width) z = true := by
        rw [testBit_mask, decide_eq_true hz]
      have hall_bit : Nat.testBit allBits z = true := by
        have h1 : Nat.testBit (Nat.land allBits (mask width)) z = true := by rw [hrow]; exact hmask_bit
        change Nat.testBit (allBits &&& mask width) z = true at h1
        rw [Nat.testBit_and, Bool.and_eq_true] at h1
        exact h1.1
      change Nat.testBit (acc ||| (extra ||| exempt m q0 width r)) z = true at hall_bit
      rw [Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true] at hall_bit
      rw [Nat.add_zero] at hndvd ⊢
      rcases hall_bit with hacc | (hex | hexm)
      · exact atRow_sound hpos hinv amount body z hacc
      · have h0 := hextra 0 (Nat.succ_pos k') z hz (by simpa only [Nat.zero_mul, Nat.add_zero] using hex)
        simpa only [Nat.add_zero] using h0
      · have hm3 := (aux_props hpos hinv).2.2
        exact absurd (exempt_sound hm3 hexm) hndvd
    | succ j' =>
      have hextra' : ∀ j2 < k', ∀ z2 < width,
          Nat.testBit (Nat.shiftRight extra width) (z2 + j2 * width) = true →
          HasCount (m * (58923 + 16 * (q0 + z2)) + 16 * ((r + 1) + j2)) := by
        intro j2 hj2 z2 hz2 hb
        change Nat.testBit (extra >>> width) (z2 + j2 * width) = true at hb
        rw [Nat.testBit_shiftRight] at hb
        have heq1 : width + (z2 + j2 * width) = z2 + (j2 + 1) * width := by ring
        have heq2 : r + 1 + j2 = r + (j2 + 1) := by omega
        rw [heq1] at hb
        rw [heq2]
        exact hextra (j2 + 1) (by omega) z2 hz2 hb
      have heq : r + (j' + 1) = (r + 1) + j' := by omega
      rw [heq] at hndvd ⊢
      exact ih (r + 1) (Nat.shiftRight body (Nat.mul amount w)) (Nat.shiftRight extra width)
        hextra' hrest j' (by omega) z hz hndvd

private theorem applyBand_sound {b : BandHeader} (haux : checkAux b = true)
    {first chunk : ℕ} (hchk : applyBand b first chunk = true) :
    ∀ r, first ≤ r → r < b.m → r < first + 16 →
      ∀ z < b.width, ¬ 3 ∣ (b.m * (58923 + 16 * (b.q0 + z)) + 16 * r) →
        HasCount (b.m * (58923 + 16 * (b.q0 + z)) + 16 * r) := by
  unfold checkAux at haux
  have hpos : 0 < b.modulus := blt_lt (bool_and_left haux)
  have hinv : testInv b.m b.modulus b.stored = true := bool_and_right haux
  obtain ⟨hm_odd, _, _⟩ := aux_props hpos hinv
  unfold applyBand applyOne at hchk
  set count := bif Nat.ble (first + 16) b.m then 16 else b.m - first
  set n := Nat.land chunk 255
  set subPack := Nat.shiftRight chunk 8
  set body := Nat.shiftRight subPack (Nat.mul 46 n)
  set t0 := b.m * (58923 + 16 * b.q0) + 16 * first
  have ht0_odd : Odd t0 := by
    have h1 : Odd (58923 + 16 * b.q0) := ⟨29461 + 8 * b.q0, by omega⟩
    have h2 : Odd (b.m * (58923 + 16 * b.q0)) := hm_odd.mul h1
    rcases h2 with ⟨k, hk⟩
    exact ⟨k + 8 * first, by dsimp only [t0]; omega⟩
  have hextra : ∀ j < count, ∀ z < b.width,
      Nat.testBit (patch b.m t0 b.width n subPack) (z + j * b.width) = true →
      HasCount (b.m * (58923 + 16 * (b.q0 + z)) + 16 * (first + j)) := by
    intro j _ z hz hb
    have hc := patch_sound ht0_odd n subPack j z hz hb
    have heq : t0 + 16 * (b.m * z + j) = b.m * (58923 + 16 * (b.q0 + z)) + 16 * (first + j) := by
      dsimp only [t0]; ring
    rwa [heq] at hc
  intro r hfr hrm hr16 z hz hndvd
  have hj_lt : r - first < count := by
    dsimp only [count]
    cases hle : Nat.ble (first + 16) b.m
    · dsimp only [cond]; omega
    · dsimp only [cond]; omega
  have heq : first + (r - first) = r := Nat.add_sub_cancel' hfr
  rw [← heq] at hndvd ⊢
  exact countRows_sound hpos hinv count first body (patch b.m t0 b.width n subPack)
    hextra hchk (r - first) hj_lt z hz hndvd

private theorem checkBandSlices_sound {b : BandHeader} (haux : checkAux b = true) :
    ∀ (cs : List ℕ) (first : ℕ), checkBandSlices b first cs = true →
      ∀ r, first ≤ r → r < b.m → r < first + 16 * cs.length →
        ∀ z < b.width, ¬ 3 ∣ (b.m * (58923 + 16 * (b.q0 + z)) + 16 * r) →
          HasCount (b.m * (58923 + 16 * (b.q0 + z)) + 16 * r) := by
  intro cs
  induction cs with
  | nil => intro first _ r hfr _ hlt; simp at hlt; omega
  | cons c rest ih =>
    intro first hchk r hfr hrm hlt z hz hndvd
    unfold checkBandSlices at hchk
    by_cases hr16 : r < first + 16
    · exact applyBand_sound haux (bool_and_left hchk) r hfr hrm hr16 z hz hndvd
    · exact ih (first + 16) (bool_and_right hchk) r (by omega) hrm (by simp at hlt; omega) z hz hndvd

private theorem checkBandGroups_sound {b : BandHeader} (haux : checkAux b = true) :
    ∀ (gs : List (List ℕ)) (first : ℕ), checkBandGroups b first gs = true →
      ∀ r, first ≤ r → r < b.m →
        ∀ z < b.width, ¬ 3 ∣ (b.m * (58923 + 16 * (b.q0 + z)) + 16 * r) →
          HasCount (b.m * (58923 + 16 * (b.q0 + z)) + 16 * r) := by
  intro gs
  induction gs with
  | nil =>
    intro first hchk r hfr hrm
    have hle : b.m ≤ first := ble_le hchk
    omega
  | cons g rest ih =>
    intro first hchk r hfr hrm z hz hndvd
    unfold checkBandGroups at hchk
    by_cases hlt : r < first + 16 * g.length
    · exact checkBandSlices_sound haux g first (bool_and_left hchk) r hfr hrm hlt z hz hndvd
    · exact ih (first + 16 * g.length) (bool_and_right hchk) r (by omega) hrm z hz hndvd

private theorem band_sound {b : BandHeader} (hchk : checkBand b = true) (hcov : BandCovered b)
    {t : ℕ} (hcop : Nat.Coprime t 6) (hlo : b.lo ≤ t) (hhi : t < b.hi)
    (hrem : t % 16 = (58923 * b.m) % 16) :
    HasCount t := by
  unfold checkBand at hchk
  have haux : checkAux b = true := bool_and_left hchk
  have hbnd : checkBandBounds b = true := bool_and_right hchk
  unfold checkBandBounds at hbnd
  have hb1 := bool_and_left hbnd
  have hhi_le : b.hi ≤ b.m * (58923 + 16 * (b.q0 + b.width)) := ble_le (bool_and_right hbnd)
  have hlo_ge : b.m * (58923 + 16 * b.q0) ≤ b.lo := ble_le (bool_and_right hb1)
  have hpos : 0 < b.modulus := blt_lt (bool_and_left haux)
  have hinv : testInv b.m b.modulus b.stored = true := bool_and_right haux
  obtain ⟨_, hm_pos, _⟩ := aux_props hpos hinv
  set base := b.m * (58923 + 16 * b.q0)
  have hbase_le : base ≤ t := le_trans hlo_ge hlo
  have hbase_mod : base % 16 = (58923 * b.m) % 16 := by
    have heq : base = 58923 * b.m + (b.m * b.q0) * 16 := by dsimp only [base]; ring
    rw [heq, Nat.add_mul_mod_self_right]
  have hdvd16 : 16 ∣ (t - base) := by
    apply Nat.dvd_of_mod_eq_zero; omega
  set d := (t - base) / 16
  have ht_d : t = base + 16 * d := by
    have := Nat.mul_div_cancel' hdvd16
    dsimp only [d]; omega
  have hd_lt : d < b.m * b.width := by
    have htop : b.m * (58923 + 16 * (b.q0 + b.width)) = base + 16 * (b.m * b.width) := by
      dsimp only [base]; ring
    omega
  set z := d / b.m
  set r := d % b.m
  have hr_lt : r < b.m := Nat.mod_lt d hm_pos
  have hz_lt : z < b.width := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [Nat.mul_comm]; exact hd_lt)
  have ht_eq : t = b.m * (58923 + 16 * (b.q0 + z)) + 16 * r := by
    have hdm : b.m * z + r = d := Nat.div_add_mod d b.m
    calc t = base + 16 * d := ht_d
      _ = base + 16 * (b.m * z + r) := by rw [hdm]
      _ = b.m * (58923 + 16 * (b.q0 + z)) + 16 * r := by dsimp only [base]; ring
  have hndvd3 : ¬ 3 ∣ t := fun h3 => by
    have hg : 3 ∣ Nat.gcd t 6 := Nat.dvd_gcd h3 (by decide)
    rw [hcop.gcd_eq_one] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  obtain ⟨gs, hgs⟩ := hcov
  rw [ht_eq] at hndvd3 ⊢
  exact checkBandGroups_sound haux gs 0 hgs r (Nat.zero_le r) hr_lt z hz_lt hndvd3

private theorem checkChain_sound {res target : ℕ} :
    ∀ (bs : List BandHeader) (cur : ℕ),
      checkChain res cur target bs = true →
      checkList checkBand bs = true →
      (∀ b ∈ bs, BandCovered b) →
      ∀ t, Nat.Coprime t 6 → t % 16 = res → cur ≤ t → t < target → HasCount t := by
  intro bs
  induction bs with
  | nil =>
    intro cur hch _ _ t _ _ hcur hlt
    have hle : target ≤ cur := ble_le hch
    omega
  | cons b rest ih =>
    intro cur hch haux hcov t hcop hrem hcur hlt
    unfold checkChain at hch
    unfold checkList at haux
    have h1 := bool_and_left hch
    have hnext := bool_and_right hch
    have hb_rem : (58923 * b.m) % 16 = res := beq_eq (bool_and_left h1)
    have hb_lo : b.lo ≤ cur := ble_le (bool_and_right h1)
    by_cases htb : t < b.hi
    · exact band_sound (bool_and_left haux) (hcov b (List.mem_cons_self ..))
        hcop (le_trans hb_lo hcur) htb (hrem.trans hb_rem.symm)
    · have hnext_le : (bif Nat.ble cur b.hi then b.hi else cur) ≤ t := by
        cases Nat.ble cur b.hi <;> dsimp only [cond] <;> omega
      exact ih _ hnext (bool_and_right haux)
        (fun x hx => hcov x (List.mem_cons_of_mem b hx)) t hcop hrem hnext_le hlt

private theorem cov_nil : ∀ b ∈ ([] : List BandHeader), BandCovered b := by
  intro _ h; cases h

private theorem cov_cons {b : BandHeader} {bs : List BandHeader}
    (hb : BandCovered b) (hbs : ∀ x ∈ bs, BandCovered x) :
    ∀ x ∈ b :: bs, BandCovered x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact hb
  · exact hbs x hmem

private theorem cov_res_1 : ∀ b ∈ resBands_1, BandCovered b :=
  cov_cons bandP0_cov (cov_cons bandP9_cov (cov_cons bandP14_cov (cov_cons bandP24_cov
  (cov_cons bandP29_cov (cov_cons bandP35_cov (cov_cons bandP46_cov (cov_cons bandP53_cov
  (cov_cons bandP61_cov (cov_cons bandP68_cov (cov_cons bandP75_cov (cov_cons bandP85_cov
  (cov_cons bandP96_cov (cov_cons bandP103_cov (cov_cons bandT7_cov (cov_cons bandT13_cov cov_nil)))))))))))))))

private theorem cov_res_3 : ∀ b ∈ resBands_3, BandCovered b :=
  cov_cons bandP1_cov (cov_cons bandP11_cov (cov_cons bandP16_cov (cov_cons bandP26_cov
  (cov_cons bandP36_cov (cov_cons bandP39_cov (cov_cons bandP48_cov (cov_cons bandP55_cov
  (cov_cons bandP65_cov (cov_cons bandP72_cov (cov_cons bandP80_cov (cov_cons bandP88_cov
  (cov_cons bandP95_cov (cov_cons bandP102_cov (cov_cons bandT4_cov (cov_cons bandT10_cov cov_nil)))))))))))))))

private theorem cov_res_5 : ∀ b ∈ resBands_5, BandCovered b :=
  cov_cons bandP2_cov (cov_cons bandP13_cov (cov_cons bandP18_cov (cov_cons bandP28_cov
  (cov_cons bandP37_cov (cov_cons bandP45_cov (cov_cons bandP57_cov (cov_cons bandP67_cov
  (cov_cons bandP77_cov (cov_cons bandP87_cov (cov_cons bandP90_cov (cov_cons bandP98_cov
  (cov_cons bandT6_cov (cov_cons bandT15_cov cov_nil)))))))))))))

private theorem cov_res_7 : ∀ b ∈ resBands_7, BandCovered b :=
  cov_cons bandP4_cov (cov_cons bandP15_cov (cov_cons bandP20_cov (cov_cons bandP30_cov
  (cov_cons bandP38_cov (cov_cons bandP47_cov (cov_cons bandP54_cov (cov_cons bandP63_cov
  (cov_cons bandP73_cov (cov_cons bandP81_cov (cov_cons bandP91_cov (cov_cons bandP99_cov
  (cov_cons bandT2_cov (cov_cons bandT9_cov (cov_cons bandT17_cov cov_nil))))))))))))))

private theorem cov_res_9 : ∀ b ∈ resBands_9, BandCovered b :=
  cov_cons bandP6_cov (cov_cons bandP17_cov (cov_cons bandP22_cov (cov_cons bandP33_cov
  (cov_cons bandP42_cov (cov_cons bandP49_cov (cov_cons bandP56_cov (cov_cons bandP62_cov
  (cov_cons bandP70_cov (cov_cons bandP78_cov (cov_cons bandP86_cov (cov_cons bandP93_cov
  (cov_cons bandP97_cov (cov_cons bandP105_cov (cov_cons bandT0_cov (cov_cons bandT8_cov
  (cov_cons bandT16_cov cov_nil))))))))))))))))

private theorem cov_res_11 : ∀ b ∈ resBands_11, BandCovered b :=
  cov_cons bandP3_cov (cov_cons bandP8_cov (cov_cons bandP19_cov (cov_cons bandP31_cov
  (cov_cons bandP40_cov (cov_cons bandP50_cov (cov_cons bandP60_cov (cov_cons bandP69_cov
  (cov_cons bandP74_cov (cov_cons bandP83_cov (cov_cons bandP92_cov (cov_cons bandP104_cov
  (cov_cons bandT1_cov (cov_cons bandT11_cov cov_nil)))))))))))))

private theorem cov_res_13 : ∀ b ∈ resBands_13, BandCovered b :=
  cov_cons bandP5_cov (cov_cons bandP10_cov (cov_cons bandP21_cov (cov_cons bandP25_cov
  (cov_cons bandP32_cov (cov_cons bandP41_cov (cov_cons bandP51_cov (cov_cons bandP58_cov
  (cov_cons bandP64_cov (cov_cons bandP71_cov (cov_cons bandP79_cov (cov_cons bandP82_cov
  (cov_cons bandP89_cov (cov_cons bandP100_cov (cov_cons bandT3_cov (cov_cons bandT12_cov cov_nil)))))))))))))))

private theorem cov_res_15 : ∀ b ∈ resBands_15, BandCovered b :=
  cov_cons bandP7_cov (cov_cons bandP12_cov (cov_cons bandP23_cov (cov_cons bandP27_cov
  (cov_cons bandP34_cov (cov_cons bandP43_cov (cov_cons bandP44_cov (cov_cons bandP52_cov
  (cov_cons bandP59_cov (cov_cons bandP66_cov (cov_cons bandP76_cov (cov_cons bandP84_cov
  (cov_cons bandP94_cov (cov_cons bandP101_cov (cov_cons bandT5_cov (cov_cons bandT14_cov cov_nil)))))))))))))))

theorem mid_covered :
    ∀ t : ℕ, Nat.Coprime t 6 → 10 ^ 7 ≤ t → t < 90000000 → OddSpectrum.HasCount t := by
  intro t hcop hlo hhi
  have hlo' : 10000000 ≤ t := by norm_num at hlo; exact hlo
  have hodd : t % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have hg : 2 ∣ Nat.gcd t 6 := Nat.dvd_gcd h2 (by decide)
    rw [hcop.gcd_eq_one] at hg
    exact absurd (Nat.le_of_dvd (by decide) hg) (by decide)
  have hcases :
      t % 16 = 1 ∨ t % 16 = 3 ∨ t % 16 = 5 ∨ t % 16 = 7 ∨
      t % 16 = 9 ∨ t % 16 = 11 ∨ t % 16 = 13 ∨ t % 16 = 15 := by omega
  rcases hcases with h1 | h3 | h5 | h7 | h9 | h11 | h13 | h15
  · exact checkChain_sound resBands_1 10000000 chain_res_1 aux_res_1 cov_res_1 t hcop h1 hlo' hhi
  · exact checkChain_sound resBands_3 10000000 chain_res_3 aux_res_3 cov_res_3 t hcop h3 hlo' hhi
  · exact checkChain_sound resBands_5 10000000 chain_res_5 aux_res_5 cov_res_5 t hcop h5 hlo' hhi
  · exact checkChain_sound resBands_7 10000000 chain_res_7 aux_res_7 cov_res_7 t hcop h7 hlo' hhi
  · exact checkChain_sound resBands_9 10000000 chain_res_9 aux_res_9 cov_res_9 t hcop h9 hlo' hhi
  · exact checkChain_sound resBands_11 10000000 chain_res_11 aux_res_11 cov_res_11 t hcop h11 hlo' hhi
  · exact checkChain_sound resBands_13 10000000 chain_res_13 aux_res_13 cov_res_13 t hcop h13 hlo' hhi
  · exact checkChain_sound resBands_15 10000000 chain_res_15 aux_res_15 cov_res_15 t hcop h15 hlo' hhi

end OddSpectrum.Mid
