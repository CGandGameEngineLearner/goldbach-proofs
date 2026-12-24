import Mathlib
import Conjectures.CenterManuscripts.MazurExceptionalQuartic
import Conjectures.CenterManuscripts.MazurProductsFromDescent

namespace MazurEC

private lemma nat_coprime_mul_eq_sq :
    ∀ y u v : ℕ, Nat.Coprime u v → u * v = y ^ 2 →
      ∃ a b : ℕ, u = a ^ 2 ∧ v = b ^ 2 := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro u v hcop huv
    by_cases hy0 : y = 0
    · subst hy0
      simp only [zero_pow (by decide : 2 ≠ 0), mul_eq_zero] at huv
      rcases huv with rfl | rfl
      · have hv1 : v = 1 := by simpa using hcop
        exact ⟨0, 1, by decide, by rw [hv1]; decide⟩
      · have hu1 : u = 1 := by simpa using hcop
        exact ⟨1, 0, by rw [hu1]; decide, by decide⟩
    · by_cases hy1 : y = 1
      · subst hy1
        have h1 : u * v = 1 := by simpa using huv
        have hu1 : u = 1 := by
          cases u with
          | zero => simp at h1
          | succ u => cases u with
            | zero => rfl
            | succ u => cases v with | zero => simp at h1 | succ v => simp [Nat.mul_succ, Nat.succ_mul] at h1; omega
        have hv1 : v = 1 := by simpa [hu1] using h1
        exact ⟨1, 1, by rw [hu1]; rfl, by rw [hv1]; rfl⟩
      · obtain ⟨p, hp_def⟩ : ∃ p, p = y.minFac := ⟨_, rfl⟩
        have hp : p.Prime := hp_def ▸ Nat.minFac_prime hy1
        have hpy : p ∣ y := hp_def ▸ Nat.minFac_dvd y
        rcases hpy with ⟨y', hy'⟩
        have hy'_lt : y' < y := by
          have hp2 : 2 ≤ p := hp.two_le
          have hy'_pos : 0 < y' := by
            rcases Nat.eq_zero_or_pos y' with rfl | hpos
            · simp at hy'; exact False.elim (hy0 hy')
            · exact hpos
          nlinarith
        have hpk_dvd : p ^ 2 ∣ u * v := by
          rw [huv, hy', mul_pow]
          exact dvd_mul_right _ _
        have hp_dvd : p ∣ u * v := dvd_trans (dvd_pow_self _ (by decide)) hpk_dvd
        rcases hp.dvd_mul.mp hp_dvd with hpu | hpv
        · have hnotv : ¬ p ∣ v := by
            intro hv
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hv)
          have hcop_pv : Nat.Coprime (p ^ 2) v :=
            (hp.coprime_iff_not_dvd.mpr hnotv).pow_left 2
          have hpk_u : p ^ 2 ∣ u := hcop_pv.dvd_of_dvd_mul_right hpk_dvd
          rcases hpk_u with ⟨u', rfl⟩
          have hcop' : Nat.Coprime u' v := hcop.coprime_dvd_left (dvd_mul_left u' _)
          have hpk_pos : 0 < p ^ 2 := pow_pos hp.pos 2
          have huv' : u' * v = y' ^ 2 := by
            have hmul : p ^ 2 * (u' * v) = p ^ 2 * y' ^ 2 := by
              calc
                p ^ 2 * (u' * v) = p ^ 2 * u' * v := by ring
                _ = (p * y') ^ 2 := by rw [huv, hy']
                _ = p ^ 2 * y' ^ 2 := by ring
            exact Nat.eq_of_mul_eq_mul_left hpk_pos hmul
          obtain ⟨a, b, rfl, rfl⟩ := ih y' hy'_lt u' v hcop' huv'
          exact ⟨p * a, b, by ring, rfl⟩
        · have hnotu : ¬ p ∣ u := by
            intro hu
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hu hpv)
          have hcop_pu : Nat.Coprime (p ^ 2) u :=
            (hp.coprime_iff_not_dvd.mpr hnotu).pow_left 2
          have hpk_v : p ^ 2 ∣ v := hcop_pu.dvd_of_dvd_mul_left hpk_dvd
          rcases hpk_v with ⟨v', rfl⟩
          have hcop' : Nat.Coprime u v' := hcop.coprime_dvd_right (dvd_mul_left v' _)
          have hpk_pos : 0 < p ^ 2 := pow_pos hp.pos 2
          have huv' : u * v' = y' ^ 2 := by
            have hmul : p ^ 2 * (u * v') = p ^ 2 * y' ^ 2 := by
              calc
                p ^ 2 * (u * v') = u * (p ^ 2 * v') := by ring
                _ = (p * y') ^ 2 := by rw [huv, hy']
                _ = p ^ 2 * y' ^ 2 := by ring
            exact Nat.eq_of_mul_eq_mul_left hpk_pos hmul
          obtain ⟨a, b, rfl, rfl⟩ := ih y' hy'_lt u v' hcop' huv'
          exact ⟨a, p * b, rfl, by ring⟩

private lemma eq_of_sq_eq_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  have hfac : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with hsub | hadd <;> linarith

private lemma nat_coprime_mul_eq_pow_four :
    ∀ y u v : ℕ, Nat.Coprime u v → u * v = y ^ 4 →
      ∃ a b : ℕ, u = a ^ 4 ∧ v = b ^ 4 := by
  intro y u v hcop huv
  have hsq : u * v = (y ^ 2) ^ 2 := by rw [huv]; ring
  obtain ⟨a1, b1, ha1, hb1⟩ := nat_coprime_mul_eq_sq (y ^ 2) u v hcop hsq
  have hab : a1 * b1 = y ^ 2 := by
    have hZ : ((a1 * b1 : ℕ) : ℤ) ^ 2 = ((y ^ 2 : ℕ) : ℤ) ^ 2 := by
      have h2 : (a1 * b1) ^ 2 = (y ^ 2) ^ 2 := by
        calc (a1 * b1) ^ 2 = a1 ^ 2 * b1 ^ 2 := by ring
          _ = u * v := by rw [← ha1, ← hb1]
          _ = (y ^ 2) ^ 2 := hsq
      exact_mod_cast h2
    exact Int.ofNat.inj (eq_of_sq_eq_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _) hZ)
  have hcop1 : Nat.Coprime a1 b1 := by
    by_contra hnc
    have hp := Nat.minFac_prime hnc
    have hd := Nat.minFac_dvd (Nat.gcd a1 b1)
    have hda : (Nat.gcd a1 b1).minFac ∣ u := by
      rw [ha1]; exact dvd_trans (dvd_trans hd (Nat.gcd_dvd_left a1 b1)) (dvd_pow_self _ (by decide))
    have hdb : (Nat.gcd a1 b1).minFac ∣ v := by
      rw [hb1]; exact dvd_trans (dvd_trans hd (Nat.gcd_dvd_right a1 b1)) (dvd_pow_self _ (by decide))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)
  obtain ⟨a, b, rfl, rfl⟩ := nat_coprime_mul_eq_sq y a1 b1 hcop1 hab
  exact ⟨a, b, by rw [ha1]; ring, by rw [hb1]; ring⟩

private lemma nat_coprime_of_no_prime {u v : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → False) : Nat.Coprime u v := by
  by_contra hnc
  have hp : (Nat.gcd u v).minFac.Prime := Nat.minFac_prime hnc
  have hpg : (Nat.gcd u v).minFac ∣ Nat.gcd u v := Nat.minFac_dvd _
  exact h _ hp (dvd_trans hpg (Nat.gcd_dvd_left u v)) (dvd_trans hpg (Nat.gcd_dvd_right u v))

private lemma int_coprime_mul_eq_sq {u v y : ℤ} (hu : 0 < u) (hv : 0 < v) (hy : 0 < y)
    (hcop : IsCoprime u v) (h : u * v = y ^ 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧ u = a ^ 2 ∧ v = b ^ 2 ∧ a * b = y := by
  have hcopN : Nat.Coprime u.natAbs v.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hN : u.natAbs * v.natAbs = y.natAbs ^ 2 := by
    have : ((u.natAbs * v.natAbs : ℕ) : ℤ) = ((y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [abs_of_pos hu, abs_of_pos hv, abs_of_pos hy]; exact h
    exact Int.ofNat.inj this
  obtain ⟨a, b, ha, hb⟩ := nat_coprime_mul_eq_sq y.natAbs u.natAbs v.natAbs hcopN hN
  have hu' : u = (a : ℤ) ^ 2 := by
    have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg (le_of_lt hu)
    rw [← h1, ha]; push_cast; rfl
  have hv' : v = (b : ℤ) ^ 2 := by
    have h1 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg (le_of_lt hv)
    rw [← h1, hb]; push_cast; rfl
  have hapos : 0 < (a : ℤ) := by
    by_contra hle; have ha0 : a = 0 := by omega
    subst ha0; simp at hu'; omega
  have hbpos : 0 < (b : ℤ) := by
    by_contra hle; have hb0 : b = 0 := by omega
    subst hb0; simp at hv'; omega
  have hab : (a : ℤ) * (b : ℤ) = y := by
    have hsq : ((a : ℤ) * b) ^ 2 = y ^ 2 := by
      calc ((a : ℤ) * b) ^ 2 = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by ring
        _ = u * v := by rw [← hu', ← hv']
        _ = y ^ 2 := h
    exact eq_of_sq_eq_nonneg (by positivity) (le_of_lt hy) hsq
  have hcopAB : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using nat_coprime_of_no_prime (u := a) (v := b) fun p hp hpa hpb => by
      have h1 : p ∣ u.natAbs := by rw [ha]; exact dvd_trans hpa (dvd_pow_self _ (by decide))
      have h2 : p ∣ v.natAbs := by rw [hb]; exact dvd_trans hpb (dvd_pow_self _ (by decide))
      exact hp.not_dvd_one (hcopN.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  exact ⟨a, b, hapos, hbpos, hcopAB, hu', hv', hab⟩

private lemma int_coprime_mul_eq_pow_four {u v y : ℤ} (hu : 0 < u) (hv : 0 < v) (hy : 0 < y)
    (hcop : IsCoprime u v) (h : u * v = y ^ 4) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧ u = a ^ 4 ∧ v = b ^ 4 ∧ a * b = y := by
  have hcopN : Nat.Coprime u.natAbs v.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hN : u.natAbs * v.natAbs = y.natAbs ^ 4 := by
    have : ((u.natAbs * v.natAbs : ℕ) : ℤ) = ((y.natAbs ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [abs_of_pos hu, abs_of_pos hv, abs_of_pos hy]; exact h
    exact Int.ofNat.inj this
  obtain ⟨a, b, ha, hb⟩ := nat_coprime_mul_eq_pow_four y.natAbs u.natAbs v.natAbs hcopN hN
  have hu' : u = (a : ℤ) ^ 4 := by
    have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg (le_of_lt hu)
    rw [← h1, ha]; push_cast; rfl
  have hv' : v = (b : ℤ) ^ 4 := by
    have h1 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg (le_of_lt hv)
    rw [← h1, hb]; push_cast; rfl
  have hapos : 0 < (a : ℤ) := by
    by_contra hle; have ha0 : a = 0 := by omega
    subst ha0; simp at hu'; omega
  have hbpos : 0 < (b : ℤ) := by
    by_contra hle; have hb0 : b = 0 := by omega
    subst hb0; simp at hv'; omega
  have hab : (a : ℤ) * (b : ℤ) = y := by
    have h4 : ((a : ℤ) * b) ^ 4 = y ^ 4 := by
      calc ((a : ℤ) * b) ^ 4 = (a : ℤ) ^ 4 * (b : ℤ) ^ 4 := by ring
        _ = u * v := by rw [← hu', ← hv']
        _ = y ^ 4 := h
    have hfac : ((a : ℤ) * b - y) * (((a : ℤ) * b + y) * (((a : ℤ) * b) ^ 2 + y ^ 2)) = 0 := by
      linear_combination h4
    have hpos : 0 < ((a : ℤ) * b + y) * (((a : ℤ) * b) ^ 2 + y ^ 2) := by positivity
    have h0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
    linarith
  have hcopAB : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using nat_coprime_of_no_prime (u := a) (v := b) fun p hp hpa hpb => by
      have h1 : p ∣ u.natAbs := by rw [ha]; exact dvd_trans hpa (dvd_pow_self _ (by decide))
      have h2 : p ∣ v.natAbs := by rw [hb]; exact dvd_trans hpb (dvd_pow_self _ (by decide))
      exact hp.not_dvd_one (hcopN.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  exact ⟨a, b, hapos, hbpos, hcopAB, hu', hv', hab⟩

private lemma int_dvd_of_prime_dvd_pow {p : ℕ} (hp : p.Prime) {x : ℤ} {k : ℕ}
    (h : (p : ℤ) ∣ x ^ k) : (p : ℤ) ∣ x := by
  have hx : p ∣ x.natAbs ^ k := by
    rw [← Int.natAbs_pow]
    exact Int.natCast_dvd.mp h
  exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hx)

private lemma coset1_to_quartic {x₁ x₂ x₃ v : ℤ}
    (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) (hv : 0 < v)
    (hcop : IsCoprime x₁ v)
    (h12 : x₁ ^ 2 - x₂ ^ 2 = v ^ 2) (h31 : x₃ ^ 2 - x₁ ^ 2 = 3 * v ^ 2) :
    ∃ s r : ℤ, 0 < r ∧ r < s ∧ IsCoprime s r ∧ x₁ ^ 2 = s ^ 4 - s ^ 2 * r ^ 2 + r ^ 4 := by
  have h32 : x₃ ^ 2 - x₂ ^ 2 = 4 * v ^ 2 := by linarith
  have hpar : (x₃ - x₂) % 2 = 0 := by
    have h2 : (x₃ ^ 2 - x₂ ^ 2) % 2 = 0 := by omega
    rcases Int.emod_two_eq_zero_or_one x₃ with h3 | h3 <;>
      rcases Int.emod_two_eq_zero_or_one x₂ with h2' | h2'
    · omega
    · have : x₃ = 2 * (x₃ / 2) := by omega
      have : x₂ = 2 * (x₂ / 2) + 1 := by omega
      rw [‹x₃ = _›, ‹x₂ = _›] at h2; ring_nf at h2; omega
    · have : x₃ = 2 * (x₃ / 2) + 1 := by omega
      have : x₂ = 2 * (x₂ / 2) := by omega
      rw [‹x₃ = _›, ‹x₂ = _›] at h2; ring_nf at h2; omega
    · omega
  set p : ℤ := (x₃ - x₂) / 2
  set q : ℤ := (x₃ + x₂) / 2
  have hp2 : 2 * p = x₃ - x₂ := by omega
  have hq2 : 2 * q = x₃ + x₂ := by omega
  have hpq : p * q = v ^ 2 := by
    have : (2 * p) * (2 * q) = 4 * v ^ 2 := by rw [hp2, hq2]; linear_combination h32
    linarith
  have hqpos : 0 < q := by linarith
  have hppos : 0 < p := by
    have : 0 < v ^ 2 := by positivity
    nlinarith
  have hcop_pq : IsCoprime p q := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply nat_coprime_of_no_prime
    intro ℓ hℓ hℓp hℓq
    have hℓpZ : (ℓ : ℤ) ∣ p := Int.natCast_dvd.mpr hℓp
    have hℓqZ : (ℓ : ℤ) ∣ q := Int.natCast_dvd.mpr hℓq
    have hℓv : (ℓ : ℤ) ∣ v := int_dvd_of_prime_dvd_pow hℓ (by rw [← hpq]; exact dvd_mul_of_dvd_left hℓpZ q)
    have hℓx2 : (ℓ : ℤ) ∣ x₂ := by
      have : x₂ = q - p := by linarith
      rw [this]; exact dvd_sub hℓqZ hℓpZ
    have hℓx1 : (ℓ : ℤ) ∣ x₁ := by
      apply int_dvd_of_prime_dvd_pow hℓ (k := 2)
      have : x₁ ^ 2 = x₂ ^ 2 + v ^ 2 := by linarith
      rw [this]; exact dvd_add (dvd_pow hℓx2 (by decide : 2 ≠ 0)) (dvd_pow hℓv (by decide : 2 ≠ 0))
    rcases hcop with ⟨a, b, hab⟩
    have hℓ1 : (ℓ : ℤ) ∣ 1 := by
      rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hℓx1 a) (dvd_mul_of_dvd_right hℓv b)
    exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hℓ1))
  obtain ⟨r, s, hrpos, hspos, hcop_rs, hp_eq, hq_eq, hrs_v⟩ :=
    int_coprime_mul_eq_sq hppos hqpos hv hcop_pq hpq
  have hrs_lt : r < s := by
    have : p < q := by linarith
    rw [hp_eq, hq_eq] at this
    nlinarith
  refine ⟨s, r, hrpos, hrs_lt, hcop_rs.symm, ?_⟩
  have hx2_eq : x₂ = s ^ 2 - r ^ 2 := by linarith
  linear_combination h12 + (x₂ + s ^ 2 - r ^ 2) * hx2_eq - (v + r * s) * hrs_v

private lemma quartic_even_step {z s r : ℤ}
    (hz : 0 < z) (hs : 0 < s) (hr : 0 < r)
    (hcop : IsCoprime s r) (hs_odd : s % 2 = 1) (hr_even : r % 2 = 0)
    (heq : z ^ 2 = s ^ 4 - s ^ 2 * r ^ 2 + r ^ 4) :
    ∃ z' s' r' : ℤ, 0 < z' ∧ 0 < r' ∧ r' < s' ∧ IsCoprime s' r' ∧
      z'.natAbs < z.natAbs ∧ z' ^ 2 = s' ^ 4 - s' ^ 2 * r' ^ 2 + r' ^ 4 := by
  set k : ℤ := r / 2
  have hr2k : r = 2 * k := by omega
  have hkpos : 0 < k := by omega
  have hcop_sk : IsCoprime s k := by
    rw [hr2k] at hcop
    exact hcop.of_mul_right_right
  have hzodd : z % 2 = 1 := by
    have hz2 : z ^ 2 % 2 = 1 := by
      rw [heq, hr2k]
      have : s = 2 * (s / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    rcases Int.emod_two_eq_zero_or_one z with h0 | h1
    · have : z = 2 * (z / 2) := by omega
      rw [this] at hz2; ring_nf at hz2; omega
    · exact h1
  have hs2odd : s ^ 2 % 2 = 1 := by
    have : s = 2 * (s / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  set u : ℤ := (z - (s ^ 2 - 2 * k ^ 2)) / 2
  set v : ℤ := (z + (s ^ 2 - 2 * k ^ 2)) / 2
  have hu2 : 2 * u = z - (s ^ 2 - 2 * k ^ 2) := by omega
  have hv2 : 2 * v = z + (s ^ 2 - 2 * k ^ 2) := by omega
  have huv_prod : u * v = 3 * k ^ 4 := by
    have h4 : (2 * u) * (2 * v) = 12 * k ^ 4 := by
      rw [hu2, hv2]
      rw [hr2k] at heq
      linear_combination heq
    linarith
  have huv_sum : u + v = z := by linarith
  have huv_diff : v - u = s ^ 2 - 2 * k ^ 2 := by linarith
  have huv_pos : 0 < u ∧ 0 < v := by
    have hprod : 0 < u * v := by rw [huv_prod]; positivity
    constructor <;> nlinarith
  have hcop_uv : IsCoprime u v := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply nat_coprime_of_no_prime
    intro ℓ hℓ hℓu hℓv
    have hℓuZ : (ℓ : ℤ) ∣ u := Int.natCast_dvd.mpr hℓu
    have hℓvZ : (ℓ : ℤ) ∣ v := Int.natCast_dvd.mpr hℓv
    have hℓ3k : (ℓ : ℤ) ∣ 3 * k ^ 4 := by rw [← huv_prod]; exact dvd_mul_of_dvd_left hℓuZ v
    have hℓ3kN : ℓ ∣ 3 * k.natAbs ^ 4 := by
      have : (3 : ℤ) * k ^ 4 = ((3 * k.natAbs ^ 4 : ℕ) : ℤ) := by
        push_cast; rw [abs_of_pos hkpos]
      rw [this] at hℓ3k; exact Int.natCast_dvd_natCast.mp hℓ3k
    rcases hℓ.dvd_mul.mp hℓ3kN with hℓ3 | hℓk4
    · have hℓeq3 : ℓ = 3 := (Nat.prime_dvd_prime_iff_eq hℓ (by decide)).mp hℓ3
      subst hℓeq3
      have h3diff : (3 : ℤ) ∣ s ^ 2 - 2 * k ^ 2 := by
        rw [← huv_diff]; exact dvd_sub hℓvZ hℓuZ
      have hz3 : ((s : ZMod 3) ^ 2 - 2 * (k : ZMod 3) ^ 2) = 0 := by
        have h0 : ((s ^ 2 - 2 * k ^ 2 : ℤ) : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3diff
        simpa using h0
      have hdec : ∀ a b : ZMod 3, a ^ 2 - 2 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
      obtain ⟨hs0, hk0⟩ := hdec (s : ZMod 3) (k : ZMod 3) hz3
      have h3s : (3 : ℤ) ∣ s := (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hs0
      have h3k : (3 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).mp hk0
      rcases hcop_sk with ⟨a, b, hab⟩
      have h31 : (3 : ℤ) ∣ 1 := by
        rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h3s a) (dvd_mul_of_dvd_right h3k b)
      omega
    · have hℓkN : ℓ ∣ k.natAbs := hℓ.dvd_of_dvd_pow hℓk4
      have hℓkZ : (ℓ : ℤ) ∣ k := Int.natCast_dvd.mpr hℓkN
      have hℓs2 : (ℓ : ℤ) ∣ s ^ 2 := by
        have hdiff := dvd_sub hℓvZ hℓuZ
        rw [huv_diff] at hdiff
        have h2k : (ℓ : ℤ) ∣ 2 * k ^ 2 := dvd_mul_of_dvd_right (dvd_pow hℓkZ (by decide : 2 ≠ 0)) 2
        have := dvd_add hdiff h2k
        simpa using this
      have hℓsZ : (ℓ : ℤ) ∣ s := int_dvd_of_prime_dvd_pow hℓ hℓs2
      rcases hcop_sk with ⟨a, b, hab⟩
      have hℓ1 : (ℓ : ℤ) ∣ 1 := by
        rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hℓsZ a) (dvd_mul_of_dvd_right hℓkZ b)
      exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hℓ1))
  have h3_or : (3 : ℤ) ∣ u ∨ (3 : ℤ) ∣ v := by
    have h3uv : (3 : ℤ) ∣ u * v := ⟨k ^ 4, huv_prod⟩
    have h3N : 3 ∣ u.natAbs * v.natAbs := by
      have : u * v = ((u.natAbs * v.natAbs : ℕ) : ℤ) := by
        push_cast; rw [abs_of_pos huv_pos.1, abs_of_pos huv_pos.2]
      rw [this] at h3uv; exact Int.natCast_dvd_natCast.mp h3uv
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h3N with h3u | h3v
    · left; exact Int.natCast_dvd.mpr h3u
    · right; exact Int.natCast_dvd.mpr h3v
  rcases h3_or with ⟨u', hu'⟩ | ⟨v', hv'⟩
  · have hu'pos : 0 < u' := by nlinarith
    have hprod' : u' * v = k ^ 4 := by rw [hu'] at huv_prod; linarith
    have hcop' : IsCoprime u' v := (hu' ▸ hcop_uv).of_mul_left_right
    obtain ⟨a, b, hapos, hbpos, hcop_ab, hu'_eq, hv_eq, hab_k⟩ :=
      int_coprime_mul_eq_pow_four hu'pos huv_pos.2 hkpos hcop' hprod'
    have hs_fac : s ^ 2 = (b ^ 2 - a ^ 2) * (b ^ 2 + 3 * a ^ 2) := by
      have h1 : s ^ 2 = b ^ 4 + 2 * (a * b) ^ 2 - 3 * a ^ 4 := by
        rw [hab_k, ← hu'_eq, ← hv_eq]; linarith
      linear_combination h1
    have hba_pos : 0 < b ^ 2 - a ^ 2 := by
      have h1 : 0 < s ^ 2 := by positivity
      have h2 : 0 < b ^ 2 + 3 * a ^ 2 := by positivity
      nlinarith
    have hb3a_pos : 0 < b ^ 2 + 3 * a ^ 2 := by positivity
    have hba_odd : (b ^ 2 - a ^ 2) % 2 = 1 := by
      have h2 : ((b ^ 2 - a ^ 2) * (b ^ 2 + 3 * a ^ 2)) % 2 = 1 := by rw [← hs_fac]; exact hs2odd
      rcases Int.emod_two_eq_zero_or_one (b ^ 2 - a ^ 2) with h0 | h1
      · have : b ^ 2 - a ^ 2 = 2 * ((b ^ 2 - a ^ 2) / 2) := by omega
        rw [this] at h2; ring_nf at h2; omega
      · exact h1
    have hcop_fac : IsCoprime (b ^ 2 - a ^ 2) (b ^ 2 + 3 * a ^ 2) := by
      rw [Int.isCoprime_iff_nat_coprime]
      apply nat_coprime_of_no_prime
      intro ℓ hℓ hℓ1 hℓ2
      have hℓ1Z : (ℓ : ℤ) ∣ b ^ 2 - a ^ 2 := Int.natCast_dvd.mpr hℓ1
      have hℓ2Z : (ℓ : ℤ) ∣ b ^ 2 + 3 * a ^ 2 := Int.natCast_dvd.mpr hℓ2
      have hℓ4a2 : (ℓ : ℤ) ∣ 4 * a ^ 2 := by
        have := dvd_sub hℓ2Z hℓ1Z
        convert this using 1; ring
      have hℓ_ne2 : ℓ ≠ 2 := by
        intro h2; subst h2
        have : (b ^ 2 - a ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hℓ1Z
        omega
      have hℓa2 : (ℓ : ℤ) ∣ a ^ 2 := by
        have hcop4 : IsCoprime (ℓ : ℤ) 4 := by
          rw [Int.isCoprime_iff_nat_coprime]
          have h2 : Nat.Coprime ℓ 2 :=
            hℓ.coprime_iff_not_dvd.mpr (fun hd => hℓ_ne2 ((Nat.prime_dvd_prime_iff_eq hℓ (by decide)).mp hd))
          simpa using h2.pow_right 2
        exact hcop4.dvd_of_dvd_mul_left hℓ4a2
      have hℓa : (ℓ : ℤ) ∣ a := int_dvd_of_prime_dvd_pow hℓ hℓa2
      have hℓb2 : (ℓ : ℤ) ∣ b ^ 2 := by
        have := dvd_add hℓ1Z hℓa2
        simpa using this
      have hℓb : (ℓ : ℤ) ∣ b := int_dvd_of_prime_dvd_pow hℓ hℓb2
      rcases hcop_ab with ⟨p, q, hpq⟩
      have hℓ1' : (ℓ : ℤ) ∣ 1 := by
        rw [← hpq]; exact dvd_add (dvd_mul_of_dvd_right hℓa p) (dvd_mul_of_dvd_right hℓb q)
      exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hℓ1'))
    obtain ⟨c, d, hcpos, hdpos, _, hc_eq, hd_eq, _⟩ :=
      int_coprime_mul_eq_sq hba_pos hb3a_pos hs hcop_fac hs_fac.symm
    obtain ⟨s', r', hr'pos, hr's', hcop', hb_eq⟩ :=
      coset1_to_quartic hcpos hdpos hapos hcop_ab.symm (by linarith) (by linarith)
    have hlt : b.natAbs < z.natAbs := by
      have hz_eq : z = 3 * a ^ 4 + b ^ 4 := by rw [← huv_sum, hu', ← hu'_eq, ← hv_eq]
      have hb4 : b ≤ b ^ 4 := by
        have h1 : (1 : ℤ) ≤ b ^ 3 := one_le_pow₀ (by omega : (1 : ℤ) ≤ b)
        have h2 : b * 1 ≤ b * b ^ 3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hbpos)
        linarith [show b * b ^ 3 = b ^ 4 by ring]
      have ha4 : (1 : ℤ) ≤ a ^ 4 := one_le_pow₀ (by omega : (1 : ℤ) ≤ a)
      have hltZ : b < z := by linarith
      omega
    exact ⟨b, s', r', hbpos, hr'pos, hr's', hcop', hlt, hb_eq⟩
  · have hv'pos : 0 < v' := by nlinarith
    have hprod' : u * v' = k ^ 4 := by rw [hv'] at huv_prod; linarith
    have hcop' : IsCoprime u v' := (hv' ▸ hcop_uv).of_mul_right_right
    obtain ⟨a, b, hapos, hbpos, _, hu_eq, hv'_eq, hab_k⟩ :=
      int_coprime_mul_eq_pow_four huv_pos.1 hv'pos hkpos hcop' hprod'
    have hs4 : s ^ 2 = 3 * b ^ 4 + 2 * a ^ 2 * b ^ 2 - a ^ 4 := by
      have : s ^ 2 = 3 * b ^ 4 + 2 * (a * b) ^ 2 - a ^ 4 := by
        rw [hab_k, ← hu_eq, ← hv'_eq]; linarith
      linear_combination this
    have hz4 : (s : ZMod 4) ^ 2 = 3 * (b : ZMod 4) ^ 4 + 2 * (a : ZMod 4) ^ 2 * (b : ZMod 4) ^ 2 - (a : ZMod 4) ^ 4 := by
      have := congr_arg (fun t : ℤ => (t : ZMod 4)) hs4
      simpa using this
    have hs4_odd : (s : ZMod 4) = 1 ∨ (s : ZMod 4) = 3 := by
      have h4 : s = 4 * (s / 4) + s % 4 := by omega
      have hmod : s % 4 = 1 ∨ s % 4 = 3 := by omega
      have hz4_0 : ((4 : ℤ) : ZMod 4) = 0 := by decide
      rcases hmod with h1 | h3
      · left; conv_lhs => rw [h4, h1]
        push_cast; rw [show (4 : ZMod 4) = 0 by decide]; simp
      · right; conv_lhs => rw [h4, h3]
        push_cast; rw [show (4 : ZMod 4) = 0 by decide]; simp
    have hdec : ∀ (x y w : ZMod 4), (w = 1 ∨ w = 3) →
        w ^ 2 ≠ 3 * y ^ 4 + 2 * x ^ 2 * y ^ 2 - x ^ 4 := by decide
    exact False.elim (hdec (a : ZMod 4) (b : ZMod 4) (s : ZMod 4) hs4_odd hz4)

private lemma no_quartic_sol :
    ∀ n : ℕ, ∀ z s r : ℤ, z.natAbs = n →
      0 < z → 0 < r → r < s → IsCoprime s r →
      z ^ 2 ≠ s ^ 4 - s ^ 2 * r ^ 2 + r ^ 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z s r hzn hz hr hrs hcop heq
    have hs : 0 < s := by linarith
    rcases Int.emod_two_eq_zero_or_one s with hse | hso
    · have hro : r % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one r with hre | hro
        · exfalso
          have h2s : (2 : ℤ) ∣ s := Int.dvd_of_emod_eq_zero hse
          have h2r : (2 : ℤ) ∣ r := Int.dvd_of_emod_eq_zero hre
          rcases hcop with ⟨a, b, hab⟩
          have h21 : (2 : ℤ) ∣ 1 := by
            rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h2s a) (dvd_mul_of_dvd_right h2r b)
          omega
        · exact hro
      have heq_swap : z ^ 2 = r ^ 4 - r ^ 2 * s ^ 2 + s ^ 4 := by linear_combination heq
      obtain ⟨z', s', r', hz', hr', hr's', hcop', hlt, heq'⟩ :=
        quartic_even_step hz hr hs hcop.symm hro hse heq_swap
      exact ih z'.natAbs (hzn ▸ hlt) z' s' r' rfl hz' hr' hr's' hcop' heq'
    · rcases Int.emod_two_eq_zero_or_one r with hre | hro
      · obtain ⟨z', s', r', hz', hr', hr's', hcop', hlt, heq'⟩ :=
          quartic_even_step hz hs hr hcop hso hre heq
        exact ih z'.natAbs (hzn ▸ hlt) z' s' r' rfl hz' hr' hr's' hcop' heq'
      · have hsr_odd : (s * r) % 2 = 1 := by
          have hs1 : s = 2 * (s / 2) + 1 := by omega
          have hr1 : r = 2 * (r / 2) + 1 := by omega
          rw [hs1, hr1]; ring_nf; omega
        have hz_odd : z % 2 = 1 := by
          have hz2 : z ^ 2 % 2 = 1 := by
            rw [heq]
            have hs1 : s = 2 * (s / 2) + 1 := by omega
            have hr1 : r = 2 * (r / 2) + 1 := by omega
            rw [hs1, hr1]; ring_nf; omega
          rcases Int.emod_two_eq_zero_or_one z with h0 | h1
          · have : z = 2 * (z / 2) := by omega
            rw [this] at hz2; ring_nf at hz2; omega
          · exact h1
        have hs2r2_even : (s ^ 2 - r ^ 2) % 2 = 0 := by
          have hs1 : s = 2 * (s / 2) + 1 := by omega
          have hr1 : r = 2 * (r / 2) + 1 := by omega
          rw [hs1, hr1]; ring_nf; omega
        set d : ℤ := (s ^ 2 - r ^ 2) / 2
        have hd2 : 2 * d = s ^ 2 - r ^ 2 := by omega
        have hdpos : 0 < d := by nlinarith
        set p : ℤ := (z - s * r) / 2
        set q : ℤ := (z + s * r) / 2
        have hp2 : 2 * p = z - s * r := by omega
        have hq2 : 2 * q = z + s * r := by omega
        have hpq : p * q = d ^ 2 := by
          have h4 : (2 * p) * (2 * q) = (2 * d) ^ 2 := by
            rw [hp2, hq2, hd2]; linear_combination heq
          linarith
        have hqpos : 0 < q := by nlinarith
        have hppos : 0 < p := by
          have : 0 < d ^ 2 := by positivity
          nlinarith
        have hcop_pq : IsCoprime p q := by
          rw [Int.isCoprime_iff_nat_coprime]
          apply nat_coprime_of_no_prime
          intro ℓ hℓ hℓp hℓq
          have hℓpZ : (ℓ : ℤ) ∣ p := Int.natCast_dvd.mpr hℓp
          have hℓqZ : (ℓ : ℤ) ∣ q := Int.natCast_dvd.mpr hℓq
          have hℓd : (ℓ : ℤ) ∣ d := int_dvd_of_prime_dvd_pow hℓ (by rw [← hpq]; exact dvd_mul_of_dvd_left hℓpZ q)
          have hℓsr : (ℓ : ℤ) ∣ s * r := by
            have : s * r = q - p := by linarith
            rw [this]; exact dvd_sub hℓqZ hℓpZ
          have hℓs2r2 : (ℓ : ℤ) ∣ s ^ 2 - r ^ 2 := by rw [← hd2]; exact dvd_mul_of_dvd_right hℓd 2
          have hℓsrN : ℓ ∣ s.natAbs * r.natAbs := by
            have : s * r = ((s.natAbs * r.natAbs : ℕ) : ℤ) := by
              push_cast; rw [abs_of_pos hs, abs_of_pos hr]
            rw [this] at hℓsr; exact Int.natCast_dvd_natCast.mp hℓsr
          rcases hℓ.dvd_mul.mp hℓsrN with hℓsN | hℓrN
          · have hℓs : (ℓ : ℤ) ∣ s := Int.natCast_dvd.mpr hℓsN
            have hℓr2 : (ℓ : ℤ) ∣ r ^ 2 := by
              have := dvd_sub (dvd_pow hℓs (by decide : 2 ≠ 0)) hℓs2r2
              simpa using this
            have hℓr : (ℓ : ℤ) ∣ r := int_dvd_of_prime_dvd_pow hℓ hℓr2
            rcases hcop with ⟨a, b, hab⟩
            have hℓ1 : (ℓ : ℤ) ∣ 1 := by
              rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hℓs a) (dvd_mul_of_dvd_right hℓr b)
            exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hℓ1))
          · have hℓr : (ℓ : ℤ) ∣ r := Int.natCast_dvd.mpr hℓrN
            have hℓs2 : (ℓ : ℤ) ∣ s ^ 2 := by
              have := dvd_add hℓs2r2 (dvd_pow hℓr (by decide : 2 ≠ 0))
              simpa using this
            have hℓs : (ℓ : ℤ) ∣ s := int_dvd_of_prime_dvd_pow hℓ hℓs2
            rcases hcop with ⟨a, b, hab⟩
            have hℓ1 : (ℓ : ℤ) ∣ 1 := by
              rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hℓs a) (dvd_mul_of_dvd_right hℓr b)
            exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hℓ1))
        obtain ⟨n', m', hn'pos, hm'pos, hcop_nm, hp_eq, hq_eq, hnm_d⟩ :=
          int_coprime_mul_eq_sq hppos hqpos hdpos hcop_pq hpq
        have hnm_lt : n' < m' := by
          have : p < q := by nlinarith
          rw [hp_eq, hq_eq] at this
          nlinarith
        have hsum_even : (s ^ 2 + r ^ 2) % 2 = 0 := by
          have hs1 : s = 2 * (s / 2) + 1 := by omega
          have hr1 : r = 2 * (r / 2) + 1 := by omega
          rw [hs1, hr1]; ring_nf; omega
        set z' : ℤ := (s ^ 2 + r ^ 2) / 2
        have hz'2 : 2 * z' = s ^ 2 + r ^ 2 := by omega
        have hz'pos : 0 < z' := by nlinarith
        have hz'_eq : z' ^ 2 = m' ^ 4 - m' ^ 2 * n' ^ 2 + n' ^ 4 := by
          have h4 : (2 * z') ^ 2 = 4 * (m' ^ 4 - m' ^ 2 * n' ^ 2 + n' ^ 4) := by
            have hsr_eq : s * r = m' ^ 2 - n' ^ 2 := by linarith
            have h4d : (2 * d) ^ 2 + 4 * (s * r) ^ 2 = (s ^ 2 + r ^ 2) ^ 2 := by
              rw [hd2]; ring
            rw [hz'2]
            linear_combination -h4d - 4 * (d + n' * m') * hnm_d + 4 * (s * r + m' ^ 2 - n' ^ 2) * hsr_eq
          linarith
        have hlt : z'.natAbs < z.natAbs := by
          have hdiff : (2 * z - 2 * z') * (2 * z + 2 * z') = 3 * (s ^ 2 - r ^ 2) ^ 2 := by
            have h1 : (2 * z) ^ 2 - (2 * z') ^ 2 = 3 * (s ^ 2 - r ^ 2) ^ 2 := by
              rw [hz'2]; linear_combination 4 * heq
            linear_combination h1
          have hsr_pos : 0 < s ^ 2 - r ^ 2 := by
            have h1 : 0 < s - r := by linarith
            have h2 : 0 < s + r := by linarith
            have h3 : s ^ 2 - r ^ 2 = (s - r) * (s + r) := by ring
            rw [h3]; positivity
          have hprod_pos : 0 < (2 * z - 2 * z') * (2 * z + 2 * z') := by
            rw [hdiff]; positivity
          have hsum_pos : 0 < 2 * z + 2 * z' := by linarith
          have hsub_pos : 0 < 2 * z - 2 * z' := pos_of_mul_pos_left hprod_pos (le_of_lt hsum_pos)
          omega
        exact ih z'.natAbs (hzn ▸ hlt) z' m' n' rfl hz'pos hn'pos hnm_lt hcop_nm.symm hz'_eq

private lemma no_coset1 {x₁ x₂ x₃ v : ℤ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) (hv : 0 < v)
    (h12 : x₁ ^ 2 - x₂ ^ 2 = v ^ 2) (h31 : x₃ ^ 2 - x₁ ^ 2 = 3 * v ^ 2) : False := by
  set g : ℕ := Nat.gcd x₁.natAbs v.natAbs
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt hx₁))
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hgpos
  have hgx1 : (g : ℤ) ∣ x₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgv : (g : ℤ) ∣ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hgx2 : (g : ℤ) ∣ x₂ := by
    have hg2 : (g : ℤ) ^ 2 ∣ x₂ ^ 2 := by
      have : x₂ ^ 2 = x₁ ^ 2 - v ^ 2 := by linarith
      rw [this]; exact dvd_sub (pow_dvd_pow_of_dvd hgx1 2) (pow_dvd_pow_of_dvd hgv 2)
    have hN : g ^ 2 ∣ x₂.natAbs ^ 2 := by
      have : x₂ ^ 2 = ((x₂.natAbs ^ 2 : ℕ) : ℤ) := by push_cast; rw [abs_of_pos hx₂]
      rw [this] at hg2; exact Int.natCast_dvd_natCast.mp hg2
    rcases hN with ⟨k, hk⟩
    exact Int.natCast_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨k, hk⟩)
  have hgx3 : (g : ℤ) ∣ x₃ := by
    have hg2 : (g : ℤ) ^ 2 ∣ x₃ ^ 2 := by
      have : x₃ ^ 2 = x₁ ^ 2 + 3 * v ^ 2 := by linarith
      rw [this]; exact dvd_add (pow_dvd_pow_of_dvd hgx1 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgv 2) 3)
    have hN : g ^ 2 ∣ x₃.natAbs ^ 2 := by
      have : x₃ ^ 2 = ((x₃.natAbs ^ 2 : ℕ) : ℤ) := by push_cast; rw [abs_of_pos hx₃]
      rw [this] at hg2; exact Int.natCast_dvd_natCast.mp hg2
    rcases hN with ⟨k, hk⟩
    exact Int.natCast_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨k, hk⟩)
  rcases hgx1 with ⟨y₁, hy₁⟩
  rcases hgx2 with ⟨y₂, hy₂⟩
  rcases hgx3 with ⟨y₃, hy₃⟩
  rcases hgv with ⟨w, hw⟩
  have hy₁p : 0 < y₁ := by nlinarith
  have hy₂p : 0 < y₂ := by nlinarith
  have hy₃p : 0 < y₃ := by nlinarith
  have hwp : 0 < w := by nlinarith
  have hg2p : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
  have h12' : y₁ ^ 2 - y₂ ^ 2 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (y₁ ^ 2 - y₂ ^ 2) = (g : ℤ) ^ 2 * w ^ 2 := by
      calc (g : ℤ) ^ 2 * (y₁ ^ 2 - y₂ ^ 2) = ((g : ℤ) * y₁) ^ 2 - ((g : ℤ) * y₂) ^ 2 := by ring
        _ = x₁ ^ 2 - x₂ ^ 2 := by rw [← hy₁, ← hy₂]
        _ = v ^ 2 := h12
        _ = (g : ℤ) ^ 2 * w ^ 2 := by rw [hw]; ring
    exact mul_left_cancel₀ (ne_of_gt hg2p) this
  have h31' : y₃ ^ 2 - y₁ ^ 2 = 3 * w ^ 2 := by
    have : (g : ℤ) ^ 2 * (y₃ ^ 2 - y₁ ^ 2) = (g : ℤ) ^ 2 * (3 * w ^ 2) := by
      calc (g : ℤ) ^ 2 * (y₃ ^ 2 - y₁ ^ 2) = ((g : ℤ) * y₃) ^ 2 - ((g : ℤ) * y₁) ^ 2 := by ring
        _ = x₃ ^ 2 - x₁ ^ 2 := by rw [← hy₃, ← hy₁]
        _ = 3 * v ^ 2 := h31
        _ = (g : ℤ) ^ 2 * (3 * w ^ 2) := by rw [hw]; ring
    exact mul_left_cancel₀ (ne_of_gt hg2p) this
  have hcop' : IsCoprime y₁ w := by
    rw [Int.isCoprime_iff_nat_coprime]
    have hx1_nat : x₁.natAbs = g * y₁.natAbs := by rw [hy₁, Int.natAbs_mul, Int.natAbs_natCast]
    have hv_nat : v.natAbs = g * w.natAbs := by rw [hw, Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd := Nat.gcd_mul_left g y₁.natAbs w.natAbs
    rw [← hx1_nat, ← hv_nat] at hgcd
    have hmul : g * 1 = g * Nat.gcd y₁.natAbs w.natAbs := by simpa [g] using hgcd
    exact (Nat.eq_of_mul_eq_mul_left hgpos hmul).symm
  obtain ⟨s, r, hr, hrs, hcop_sr, heq⟩ := coset1_to_quartic hy₂p hy₃p hwp hcop' h12' h31'
  exact no_quartic_sol y₁.natAbs y₁ s r rfl hy₁p hr hrs hcop_sr heq

private lemma factor_two_three :
    ∀ n : ℕ, 0 < n → ∃ e2 e3 m : ℕ, n = 2 ^ e2 * 3 ^ e3 * m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h2 : 2 ∣ n
    · rcases h2 with ⟨k, rfl⟩
      have hk : 0 < k := by omega
      have hlt : k < 2 * k := by omega
      obtain ⟨e2, e3, m, hk_eq, h2m, h3m⟩ := ih k hlt hk
      exact ⟨e2 + 1, e3, m, by rw [hk_eq, pow_succ]; ring, h2m, h3m⟩
    · by_cases h3 : 3 ∣ n
      · rcases h3 with ⟨k, rfl⟩
        have hk : 0 < k := by omega
        have hlt : k < 3 * k := by omega
        obtain ⟨e2, e3, m, hk_eq, h2m, h3m⟩ := ih k hlt hk
        exact ⟨e2, e3 + 1, m, by rw [hk_eq, pow_succ]; ring, h2m, h3m⟩
      · exact ⟨0, 0, n, by simp, h2, h3⟩

private lemma split_parity_pow (p e : ℕ) :
    p ^ e = p ^ (e % 2) * (p ^ (e / 2)) ^ 2 := by
  have h1 : e = e % 2 + 2 * (e / 2) := by omega
  conv_lhs => rw [h1, pow_add, pow_mul]
  ring

private def sq8 : Fin 3 → ZMod 8
  | 0 => 0
  | 1 => 1
  | 2 => 4

private lemma zmod8_sq_mem (x : ZMod 8) : ∃ i : Fin 3, x ^ 2 = sq8 i := by
  revert x; decide

private lemma zmod8_val_even (z : ℤ) (h : 2 ∣ (z : ZMod 8).val) : (2 : ℤ) ∣ z := by
  have hnn := Int.emod_nonneg z (by decide : (8 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 8)
  have hcast : (z : ZMod 8) = ((z % 8).toNat : ZMod 8) := by
    have h1 : z = 8 * (z / 8) + ((z % 8).toNat : ℤ) := by omega
    conv_lhs => rw [h1]
    push_cast
    have : (8 : ZMod 8) = 0 := by decide
    simp [this]
  rw [hcast, ZMod.val_natCast_of_lt (by omega : (z % 8).toNat < 8)] at h
  exact Int.dvd_of_emod_eq_zero (by omega)

private lemma mod8_kill (d1 d2 d3 : ℤ) (x1 x2 x3 v : ℤ)
    (hcop : IsCoprime (d1 * x1 ^ 2) v)
    (he1 : d1 * x1 ^ 2 - d2 * x2 ^ 2 = v ^ 2)
    (he2 : d3 * x3 ^ 2 - d1 * x1 ^ 2 = 3 * v ^ 2)
    (hdec : ∀ i j k l : Fin 3,
      ¬ (2 ∣ ((d1 : ZMod 8) * sq8 i).val ∧ 2 ∣ (sq8 l).val) →
      (d1 : ZMod 8) * sq8 i - (d2 : ZMod 8) * sq8 j = sq8 l →
      (d3 : ZMod 8) * sq8 k - (d1 : ZMod 8) * sq8 i = 3 * sq8 l → False) : False := by
  obtain ⟨i, hi⟩ := zmod8_sq_mem (x1 : ZMod 8)
  obtain ⟨j, hj⟩ := zmod8_sq_mem (x2 : ZMod 8)
  obtain ⟨k, hk⟩ := zmod8_sq_mem (x3 : ZMod 8)
  obtain ⟨l, hl⟩ := zmod8_sq_mem (v : ZMod 8)
  have hm1 : (d1 : ZMod 8) * sq8 i - (d2 : ZMod 8) * sq8 j = sq8 l := by
    have := congr_arg (fun t : ℤ => (t : ZMod 8)) he1
    simpa [hi, hj, hl] using this
  have hm2 : (d3 : ZMod 8) * sq8 k - (d1 : ZMod 8) * sq8 i = 3 * sq8 l := by
    have := congr_arg (fun t : ℤ => (t : ZMod 8)) he2
    simpa [hi, hk, hl] using this
  have hnot2 : ¬ (2 ∣ ((d1 : ZMod 8) * sq8 i).val ∧ 2 ∣ (sq8 l).val) := by
    rintro ⟨h1, h2⟩
    have h1' : (2 : ℤ) ∣ d1 * x1 ^ 2 := by
      apply zmod8_val_even
      simpa [hi] using h1
    have h2' : (2 : ℤ) ∣ v ^ 2 := by
      apply zmod8_val_even
      simpa [hl] using h2
    have h2v : (2 : ℤ) ∣ v := int_dvd_of_prime_dvd_pow (by decide) h2'
    rcases hcop with ⟨u, w, huw⟩
    have h21 : (2 : ℤ) ∣ 1 := by
      rw [← huw]; exact dvd_add (dvd_mul_of_dvd_right h1' u) (dvd_mul_of_dvd_right h2v w)
    omega
  exact hdec i j k l hnot2 hm1 hm2

private lemma classify_cosets (d1 d2 d3 x1 x2 x3 v : ℤ)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hv : 0 < v)
    (hd1_cases : d1 = 1 ∨ d1 = -1 ∨ d1 = 3 ∨ d1 = -3)
    (hd2_cases : d2 = 1 ∨ d2 = -1 ∨ d2 = 2 ∨ d2 = -2)
    (hd3_eq : d3 = d1 * d2)
    (hcop' : IsCoprime (d1 * x1 ^ 2) v)
    (h1 : d1 * x1 ^ 2 - d2 * x2 ^ 2 = v ^ 2)
    (h2 : d3 * x3 ^ 2 - d1 * x1 ^ 2 = 3 * v ^ 2) :
    (d1 = 1 ∧ d2 = 1 ∧ d3 = 1) ∨ (d1 = -1 ∧ d2 = -2 ∧ d3 = 2) ∨
    (d1 = 3 ∧ d2 = 2 ∧ d3 = 6) ∨ (d1 = -3 ∧ d2 = -1 ∧ d3 = 3) := by
  have hx1s : 0 < x1 ^ 2 := by positivity
  have hx2s : 0 < x2 ^ 2 := by positivity
  have hx3s : 0 < x3 ^ 2 := by positivity
  have hvs : 0 < v ^ 2 := by positivity
  rcases hd1_cases with rfl | rfl | rfl | rfl <;>
  rcases hd2_cases with rfl | rfl | rfl | rfl
  all_goals
    norm_num at hd3_eq
    subst hd3_eq
    first
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    | (exfalso; linarith)
    | (exfalso; exact mod8_kill _ _ _ x1 x2 x3 v hcop' h1 h2 (by decide))

private lemma sgn_of_prod_pos (a b c : ℤ) (h : 0 < a * b * c) :
    (if 0 < c then (1 : ℤ) else -1) =
      (if 0 < a then (1 : ℤ) else -1) * (if 0 < b then (1 : ℤ) else -1) := by
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hc : 0 < c <;> simp [ha, hb, hc]
  · have h1 : 0 ≤ a * b := mul_nonneg (le_of_lt ha) (le_of_lt hb)
    have h2 : a * b * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (not_lt.mp hc)
    linarith
  · have h1 : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) (not_lt.mp hb)
    have h2 : a * b * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt hc)
    linarith
  · have h1 : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ha) (le_of_lt hb)
    have h2 : a * b * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt hc)
    linarith
  · have h1 : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp ha) (not_lt.mp hb)
    have h2 : a * b * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (not_lt.mp hc)
    linarith

private lemma no_coset2 {x1 x2 x3 v : ℤ}
    (hx1 : 0 < x1) (hv : 0 < v) (hne : x1 ≠ v)
    (heq2 : 2 * x2 ^ 2 = x1 ^ 2 + v ^ 2) (heq3 : 2 * x3 ^ 2 = 3 * v ^ 2 - x1 ^ 2) : False := by
  have hD_ne : v ^ 2 - x1 ^ 2 ≠ 0 := by
    intro h0
    have : (v - x1) * (v + x1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with hsub | hadd
    · exact hne (by linarith)
    · linarith
  set u1 : ℤ := 2 * (x2 * x3 - v * x1)
  set u2 : ℤ := 2 * (x1 * x3 - v * x2)
  set u3 : ℤ := 2 * (x1 * x2 - v * x3)
  set D : ℤ := v ^ 2 - x1 ^ 2
  have hu12 : u1 ^ 2 - u2 ^ 2 = D ^ 2 := by
    have hfac : u1 ^ 2 - u2 ^ 2 = (2 * x2 ^ 2 - 2 * x1 ^ 2) * (2 * x3 ^ 2 - 2 * v ^ 2) := by
      dsimp only [u1, u2]; ring
    rw [hfac, heq2, heq3]; dsimp only [D]; ring
  have hu31 : u3 ^ 2 - u1 ^ 2 = 3 * D ^ 2 := by
    have hfac : u3 ^ 2 - u1 ^ 2 = (2 * x1 ^ 2 - 2 * x3 ^ 2) * (2 * x2 ^ 2 - 2 * v ^ 2) := by
      dsimp only [u3, u1]; ring
    rw [hfac, heq2, heq3]; dsimp only [D]; ring
  have hu2_ne : u2 ≠ 0 := by
    intro h0
    have hsq0 : (x1 * x3) ^ 2 = (v * x2) ^ 2 := by
      have : x1 * x3 = v * x2 := by dsimp only [u2] at h0; linarith
      rw [this]
    have h4 : 2 * x1 ^ 2 * (3 * v ^ 2 - x1 ^ 2) = 2 * v ^ 2 * (x1 ^ 2 + v ^ 2) := by
      rw [← heq3, ← heq2]; linear_combination 4 * hsq0
    have hD2 : -2 * D ^ 2 = 0 := by dsimp only [D]; linear_combination h4
    have hD0 : D * D = 0 := by linarith
    exact hD_ne ((mul_eq_zero.mp hD0).elim id id)
  have hD_pos : 0 < |D| := abs_pos.mpr hD_ne
  have hu2_pos : 0 < |u2| := abs_pos.mpr hu2_ne
  have hu1_pos : 0 < |u1| := abs_pos.mpr (fun h0 => by
    rw [h0] at hu12; linarith [sq_pos_of_ne_zero hu2_ne, sq_pos_of_ne_zero hD_ne])
  have hu3_pos : 0 < |u3| := abs_pos.mpr (fun h0 => by
    rw [h0] at hu31; linarith [sq_nonneg u1, sq_pos_of_ne_zero hD_ne])
  exact no_coset1 hu1_pos hu2_pos hu3_pos hD_pos
    (by simp only [sq_abs]; exact hu12) (by simp only [sq_abs]; exact hu31)

private lemma no_coset3 {x1 x2 x3 v : ℤ}
    (hx1 : 0 < x1) (hv : 0 < v) (hne : x1 ≠ v)
    (heq2 : 2 * x2 ^ 2 = 3 * x1 ^ 2 - v ^ 2) (heq3 : 2 * x3 ^ 2 = x1 ^ 2 + v ^ 2) : False := by
  have hD_ne : x1 ^ 2 - v ^ 2 ≠ 0 := by
    intro h0
    have : (x1 - v) * (x1 + v) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with hsub | hadd
    · exact hne (by linarith)
    · linarith
  set u1 : ℤ := 2 * (x2 * x3 - v * x1)
  set u2 : ℤ := 2 * (x1 * x3 - v * x2)
  set u3 : ℤ := 2 * (x1 * x2 - v * x3)
  set D : ℤ := x1 ^ 2 - v ^ 2
  have hu12 : u1 ^ 2 - u2 ^ 2 = D ^ 2 := by
    have hfac : u1 ^ 2 - u2 ^ 2 = (2 * x2 ^ 2 - 2 * x1 ^ 2) * (2 * x3 ^ 2 - 2 * v ^ 2) := by
      dsimp only [u1, u2]; ring
    rw [hfac, heq2, heq3]; dsimp only [D]; ring
  have hu31 : u3 ^ 2 - u1 ^ 2 = 3 * D ^ 2 := by
    have hfac : u3 ^ 2 - u1 ^ 2 = (2 * x1 ^ 2 - 2 * x3 ^ 2) * (2 * x2 ^ 2 - 2 * v ^ 2) := by
      dsimp only [u3, u1]; ring
    rw [hfac, heq2, heq3]; dsimp only [D]; ring
  have hu2_ne : u2 ≠ 0 := by
    intro h0
    have hsq0 : (x1 * x3) ^ 2 = (v * x2) ^ 2 := by
      have : x1 * x3 = v * x2 := by dsimp only [u2] at h0; linarith
      rw [this]
    have h4 : 2 * x1 ^ 2 * (x1 ^ 2 + v ^ 2) = 2 * v ^ 2 * (3 * x1 ^ 2 - v ^ 2) := by
      rw [← heq3, ← heq2]; linear_combination 4 * hsq0
    have hD2 : 2 * D ^ 2 = 0 := by dsimp only [D]; linear_combination h4
    have hD0 : D * D = 0 := by linarith
    exact hD_ne ((mul_eq_zero.mp hD0).elim id id)
  have hD_pos : 0 < |D| := abs_pos.mpr hD_ne
  have hu2_pos : 0 < |u2| := abs_pos.mpr hu2_ne
  have hu1_pos : 0 < |u1| := abs_pos.mpr (fun h0 => by
    rw [h0] at hu12; linarith [sq_pos_of_ne_zero hu2_ne, sq_pos_of_ne_zero hD_ne])
  have hu3_pos : 0 < |u3| := abs_pos.mpr (fun h0 => by
    rw [h0] at hu31; linarith [sq_nonneg u1, sq_pos_of_ne_zero hD_ne])
  exact no_coset1 hu1_pos hu2_pos hu3_pos hD_pos
    (by simp only [sq_abs]; exact hu12) (by simp only [sq_abs]; exact hu31)

private lemma reduced_cubic_solutions (t w : ℚ) (h : w ^ 2 = t * (t - 1) * (t + 3)) :
    t = -3 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 3 := by
  by_cases htriv : t = -3 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 3
  · exact htriv
  exfalso
  have ht_m3 : t ≠ -3 := fun h0 => htriv (Or.inl h0)
  have ht_m1 : t ≠ -1 := fun h0 => htriv (Or.inr (Or.inl h0))
  have ht_0 : t ≠ 0 := fun h0 => htriv (Or.inr (Or.inr (Or.inl h0)))
  have ht_1 : t ≠ 1 := fun h0 => htriv (Or.inr (Or.inr (Or.inr (Or.inl h0))))
  have ht_3 : t ≠ 3 := fun h0 => htriv (Or.inr (Or.inr (Or.inr (Or.inr h0))))
  set a : ℤ := t.num
  set bN : ℕ := t.den
  have hbN_pos : 0 < bN := t.pos
  set b : ℤ := (bN : ℤ)
  have hb_pos : 0 < b := by dsimp only [b]; exact_mod_cast hbN_pos
  have hcop_ab : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a, b, bN] using t.reduced)
  have ht_eq : t = (a : ℚ) / (b : ℚ) := by
    have := (Rat.num_div_den t).symm
    simpa [a, b, bN] using this
  have hsqQ : (w * (b : ℚ) ^ 2) ^ 2 = ((a * b * (a - b) * (a + 3 * b) : ℤ) : ℚ) := by
    have hbQ : (b : ℚ) ≠ 0 := by positivity
    have hmul : w ^ 2 * (b : ℚ) ^ 4 = ((a : ℚ) / (b : ℚ)) * ((a : ℚ) / (b : ℚ) - 1) * ((a : ℚ) / (b : ℚ) + 3) * (b : ℚ) ^ 4 := by
      rw [← ht_eq, h]
    have hrhs : ((a : ℚ) / (b : ℚ)) * ((a : ℚ) / (b : ℚ) - 1) * ((a : ℚ) / (b : ℚ) + 3) * (b : ℚ) ^ 4 =
        ((a * b * (a - b) * (a + 3 * b) : ℤ) : ℚ) := by
      push_cast; field_simp
    rw [← hrhs, ← hmul]; ring
  have hwb2_int : ∃ z : ℤ, (z : ℚ) = w * (b : ℚ) ^ 2 := by
    set q : ℚ := w * (b : ℚ) ^ 2
    have hq_den : q.den = 1 := by
      have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
      have hZ : q.num ^ 2 = (a * b * (a - b) * (a + 3 * b)) * (q.den : ℤ) ^ 2 := by
        have hQ : (q.num : ℚ) ^ 2 = ((a * b * (a - b) * (a + 3 * b) : ℤ) : ℚ) * (q.den : ℚ) ^ 2 := by
          rw [hnum]; linear_combination (q.den : ℚ) ^ 2 * hsqQ
        exact_mod_cast hQ
      have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨(a * b * (a - b) * (a + 3 * b)) * q.den, by linarith⟩
      have hdvdN : q.den ∣ q.num.natAbs ^ 2 := by
        have : q.num ^ 2 = ((q.num.natAbs ^ 2 : ℕ) : ℤ) := by push_cast; rw [sq_abs]
        rw [this] at hdvd; exact Int.natCast_dvd_natCast.mp hdvd
      have hcopq : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
      exact Nat.eq_one_of_dvd_one (hcopq.dvd_of_dvd_mul_left (by simpa using hdvdN))
    refine ⟨q.num, ?_⟩
    have := (Rat.num_div_den q).symm
    rw [hq_den] at this
    simpa [q] using this.symm
  obtain ⟨z, hzQ⟩ := hwb2_int
  have hmainZ : z ^ 2 = a * b * (a - b) * (a + 3 * b) := by
    have hQ : (z : ℚ) ^ 2 = ((a * b * (a - b) * (a + 3 * b) : ℤ) : ℚ) := by
      rw [hzQ]; exact hsqQ
    exact_mod_cast hQ
  have ha0 : a ≠ 0 := by intro h0; apply ht_0; rw [ht_eq, h0]; simp
  have hab0 : a - b ≠ 0 := by
    intro h0; apply ht_1; rw [ht_eq]; have : a = b := sub_eq_zero.mp h0
    rw [this]; exact div_self (by positivity)
  have ha3b0 : a + 3 * b ≠ 0 := by
    intro h0; apply ht_m3; rw [ht_eq]; have : a = -3 * b := by linarith
    rw [this]; push_cast; field_simp
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0] at hmainZ
    have hmul : a * b * (a - b) * (a + 3 * b) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h4
    · rcases mul_eq_zero.mp h1 with h2 | h3
      · rcases mul_eq_zero.mp h2 with ha' | hb'
        · exact ha0 ha'
        · omega
      · exact hab0 h3
    · exact ha3b0 h4
  have hprod_pos : 0 < a * (a - b) * (a + 3 * b) := by
    have : 0 < z ^ 2 := sq_pos_of_ne_zero hz0
    have : b * (a * (a - b) * (a + 3 * b)) = z ^ 2 := by linear_combination -hmainZ
    nlinarith
  have hcop_b_rest : IsCoprime b (a * (a - b) * (a + 3 * b)) := by
    have h1 : IsCoprime b a := hcop_ab.symm
    have h2 : IsCoprime b (a - b) := by
      rcases h1 with ⟨u, v, huv⟩; exact ⟨u + v, v, by linear_combination huv⟩
    have h3 : IsCoprime b (a + 3 * b) := by
      rcases h1 with ⟨u, v, huv⟩; exact ⟨u - 3 * v, v, by linear_combination huv⟩
    exact (h1.mul_right h2).mul_right h3
  have hz_abs_pos : 0 < |z| := abs_pos.mpr hz0
  have hbv_eq : b * (a * (a - b) * (a + 3 * b)) = |z| ^ 2 := by
    rw [sq_abs]; linear_combination -hmainZ
  obtain ⟨v, y, hv_pos, hy_pos, _, hb_sq, hrest_sq, _⟩ :=
    int_coprime_mul_eq_sq hb_pos hprod_pos hz_abs_pos hcop_b_rest hbv_eq
  have hcop_av : IsCoprime a v := by
    rw [hb_sq, sq] at hcop_ab
    exact hcop_ab.of_mul_right_left
  have ha_nat_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
  have ha1_nat_pos : 0 < (a - v ^ 2).natAbs := Int.natAbs_pos.mpr (hb_sq ▸ hab0)
  have ha3_nat_pos : 0 < (a + 3 * v ^ 2).natAbs := Int.natAbs_pos.mpr (hb_sq ▸ ha3b0)
  obtain ⟨e1, f1, m1, hm1_eq, h2m1, h3m1⟩ := factor_two_three a.natAbs ha_nat_pos
  obtain ⟨e2, f2, m2, hm2_eq, h2m2, h3m2⟩ := factor_two_three (a - v ^ 2).natAbs ha1_nat_pos
  obtain ⟨e3, f3, m3, hm3_eq, h2m3, h3m3⟩ := factor_two_three (a + 3 * v ^ 2).natAbs ha3_nat_pos
  have hm1_cop_23 : Nat.Coprime m1 (2 ^ (e1 + e2 + e3) * 3 ^ (f1 + f2 + f3)) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h2m1).symm.pow_right _ |>.mul_right
      (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3m1).symm.pow_right _)
  have hm2_cop_23 : Nat.Coprime m2 (2 ^ (e1 + e2 + e3) * 3 ^ (f1 + f2 + f3)) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h2m2).symm.pow_right _ |>.mul_right
      (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3m2).symm.pow_right _)
  have hm3_cop_23 : Nat.Coprime m3 (2 ^ (e1 + e2 + e3) * 3 ^ (f1 + f2 + f3)) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h2m3).symm.pow_right _ |>.mul_right
      (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3m3).symm.pow_right _)
  have hcop_m1m2 : Nat.Coprime m1 m2 := by
    apply nat_coprime_of_no_prime
    intro p hp hp1 hp2
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (by rw [hm1_eq]; exact dvd_mul_of_dvd_right hp1 _)
    have hp1' : (p : ℤ) ∣ a - v ^ 2 := Int.natCast_dvd.mpr (by rw [hm2_eq]; exact dvd_mul_of_dvd_right hp2 _)
    have hpv2 : (p : ℤ) ∣ v ^ 2 := by have := dvd_sub hpa hp1'; simpa using this
    have hpv : (p : ℤ) ∣ v := int_dvd_of_prime_dvd_pow hp hpv2
    rcases hcop_av with ⟨u, w, huw⟩
    have hp1Z : (p : ℤ) ∣ 1 := by rw [← huw]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpv w)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hp1Z))
  have hcop_m1m3 : Nat.Coprime m1 m3 := by
    apply nat_coprime_of_no_prime
    intro p hp hp1 hp3
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (by rw [hm1_eq]; exact dvd_mul_of_dvd_right hp1 _)
    have hp3' : (p : ℤ) ∣ a + 3 * v ^ 2 := Int.natCast_dvd.mpr (by rw [hm3_eq]; exact dvd_mul_of_dvd_right hp3 _)
    have hp3v2 : (p : ℤ) ∣ 3 * v ^ 2 := by have := dvd_sub hp3' hpa; simpa using this
    have hp_ne3 : p ≠ 3 := fun h3 => h3m1 (h3 ▸ hp1)
    have hpv2 : (p : ℤ) ∣ v ^ 2 := by
      have hcop3 : IsCoprime (p : ℤ) 3 := by
        rw [Int.isCoprime_iff_nat_coprime]
        exact hp.coprime_iff_not_dvd.mpr (fun hd => hp_ne3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
      exact hcop3.dvd_of_dvd_mul_left hp3v2
    have hpv : (p : ℤ) ∣ v := int_dvd_of_prime_dvd_pow hp hpv2
    rcases hcop_av with ⟨u, w, huw⟩
    have hp1Z : (p : ℤ) ∣ 1 := by rw [← huw]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpv w)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hp1Z))
  have hcop_m2m3 : Nat.Coprime m2 m3 := by
    apply nat_coprime_of_no_prime
    intro p hp hp2 hp3
    have hp2' : (p : ℤ) ∣ a - v ^ 2 := Int.natCast_dvd.mpr (by rw [hm2_eq]; exact dvd_mul_of_dvd_right hp2 _)
    have hp3' : (p : ℤ) ∣ a + 3 * v ^ 2 := Int.natCast_dvd.mpr (by rw [hm3_eq]; exact dvd_mul_of_dvd_right hp3 _)
    have hp4v2 : (p : ℤ) ∣ 4 * v ^ 2 := by
      have := dvd_sub hp3' hp2'; convert this using 1; ring
    have hp_ne2 : p ≠ 2 := fun h2 => h2m2 (h2 ▸ hp2)
    have hpv2 : (p : ℤ) ∣ v ^ 2 := by
      have hcop4 : IsCoprime (p : ℤ) 4 := by
        rw [Int.isCoprime_iff_nat_coprime]
        have h2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun hd => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
        simpa using h2.pow_right 2
      exact hcop4.dvd_of_dvd_mul_left hp4v2
    have hpv : (p : ℤ) ∣ v := int_dvd_of_prime_dvd_pow hp hpv2
    have hpa : (p : ℤ) ∣ a := by have := dvd_add hp2' hpv2; simpa using this
    rcases hcop_av with ⟨u, w, huw⟩
    have hp1Z : (p : ℤ) ∣ 1 := by rw [← huw]; exact dvd_add (dvd_mul_of_dvd_right hpa u) (dvd_mul_of_dvd_right hpv w)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hp1Z))
  have hnat_all : m1 * (m2 * (m3 * (2 ^ (e1 + e2 + e3) * 3 ^ (f1 + f2 + f3)))) = y.natAbs ^ 2 := by
    have hZ : (a * (a - v ^ 2) * (a + 3 * v ^ 2)).natAbs = y.natAbs ^ 2 := by
      rw [← hb_sq, hrest_sq, Int.natAbs_pow]
    rw [Int.natAbs_mul, Int.natAbs_mul, hm1_eq, hm2_eq, hm3_eq] at hZ
    rw [← hZ]; simp only [pow_add]; ring
  have hcop1 : Nat.Coprime m1 (m2 * (m3 * (2 ^ (e1 + e2 + e3) * 3 ^ (f1 + f2 + f3)))) :=
    hcop_m1m2.mul_right (hcop_m1m3.mul_right hm1_cop_23)
  obtain ⟨r1, R1, hr1, hR1⟩ := nat_coprime_mul_eq_sq y.natAbs _ _ hcop1 hnat_all
  have hcop2 : Nat.Coprime m2 (m3 * (2 ^ (e1 + e2 + e3) * 3 ^ (f1 + f2 + f3))) :=
    hcop_m2m3.mul_right hm2_cop_23
  obtain ⟨r2, R2, hr2, hR2⟩ := nat_coprime_mul_eq_sq R1 _ _ hcop2 hR1
  obtain ⟨r3, R3, hr3, hR3⟩ := nat_coprime_mul_eq_sq R2 _ _ hm3_cop_23 hR2
  have he_even : (e1 + e2 + e3) % 2 = 0 := by
    have hcop23 : Nat.Coprime (2 ^ (e1 + e2 + e3)) (3 ^ (f1 + f2 + f3)) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    obtain ⟨u2, _, hu2, _⟩ := nat_coprime_mul_eq_sq R3 _ _ hcop23 hR3
    by_contra hodd
    have hmod : (e1 + e2 + e3) % 2 = 1 := by omega
    have h2sq : 2 * (2 ^ ((e1 + e2 + e3) / 2)) ^ 2 = u2 ^ 2 := by
      rw [← hu2]; have := split_parity_pow 2 (e1 + e2 + e3); rw [hmod] at this; simpa using this.symm
    have hq2 : ((u2 : ℚ) / (2 ^ ((e1 + e2 + e3) / 2) : ℚ)) ^ 2 = 2 := by
      have hden : (2 ^ ((e1 + e2 + e3) / 2) : ℚ) ≠ 0 := by positivity
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
      exact_mod_cast h2sq.symm
    set q : ℚ := (u2 : ℚ) / (2 ^ ((e1 + e2 + e3) / 2) : ℚ)
    have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    have hZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
      have hQ : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by rw [hnum]; linear_combination (q.den : ℚ) ^ 2 * hq2
      exact_mod_cast hQ
    have hN : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by push_cast; rw [sq_abs]; exact hZ
      exact Int.ofNat.inj this
    have h2n : 2 ∣ q.num.natAbs := (by decide : Nat.Prime 2).dvd_of_dvd_pow ⟨q.den ^ 2, hN⟩
    rcases h2n with ⟨k, hk⟩
    have h2d2 : q.den ^ 2 = 2 * k ^ 2 := by
      have : 2 * q.den ^ 2 = 2 * (2 * k ^ 2) := by rw [← hN, hk]; ring
      omega
    have h2d : 2 ∣ q.den := (by decide : Nat.Prime 2).dvd_of_dvd_pow ⟨k ^ 2, h2d2⟩
    have h21 : 2 ∣ 1 := q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ h2d
    omega
  have hf_even : (f1 + f2 + f3) % 2 = 0 := by
    have hcop23 : Nat.Coprime (2 ^ (e1 + e2 + e3)) (3 ^ (f1 + f2 + f3)) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    obtain ⟨_, u3, _, hu3⟩ := nat_coprime_mul_eq_sq R3 _ _ hcop23 hR3
    by_contra hodd
    have hmod : (f1 + f2 + f3) % 2 = 1 := by omega
    have h3sq : 3 * (3 ^ ((f1 + f2 + f3) / 2)) ^ 2 = u3 ^ 2 := by
      rw [← hu3]; have := split_parity_pow 3 (f1 + f2 + f3); rw [hmod] at this; simpa using this.symm
    have hq3 : ((u3 : ℚ) / (3 ^ ((f1 + f2 + f3) / 2) : ℚ)) ^ 2 = 3 := by
      have hden : (3 ^ ((f1 + f2 + f3) / 2) : ℚ) ≠ 0 := by positivity
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
      exact_mod_cast h3sq.symm
    set q : ℚ := (u3 : ℚ) / (3 ^ ((f1 + f2 + f3) / 2) : ℚ)
    have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    have hZ : q.num ^ 2 = 3 * (q.den : ℤ) ^ 2 := by
      have hQ : (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by rw [hnum]; linear_combination (q.den : ℚ) ^ 2 * hq3
      exact_mod_cast hQ
    have hN : q.num.natAbs ^ 2 = 3 * q.den ^ 2 := by
      have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((3 * q.den ^ 2 : ℕ) : ℤ) := by push_cast; rw [sq_abs]; exact hZ
      exact Int.ofNat.inj this
    have h3n : 3 ∣ q.num.natAbs := (by decide : Nat.Prime 3).dvd_of_dvd_pow ⟨q.den ^ 2, hN⟩
    rcases h3n with ⟨k, hk⟩
    have h3d2 : q.den ^ 2 = 3 * k ^ 2 := by
      have : 3 * q.den ^ 2 = 3 * (3 * k ^ 2) := by rw [← hN, hk]; ring
      omega
    have h3d : 3 ∣ q.den := (by decide : Nat.Prime 3).dvd_of_dvd_pow ⟨k ^ 2, h3d2⟩
    have h31 : 3 ∣ 1 := q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ h3d
    omega
  have he1_even : e1 % 2 = 0 := by
    by_cases h0 : e1 = 0
    · simp [h0]
    · have h2a : (2 : ℤ) ∣ a := Int.natCast_dvd.mpr (by rw [hm1_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 h0) _) _)
      have h2nv : ¬ (2 : ℤ) ∣ v := by
        intro h2v
        rcases hcop_av with ⟨u, w, huw⟩
        have h21 : (2 : ℤ) ∣ 1 := by rw [← huw]; exact dvd_add (dvd_mul_of_dvd_right h2a u) (dvd_mul_of_dvd_right h2v w)
        omega
      have he2_0 : e2 = 0 := by
        by_contra hne
        have h2sub : (2 : ℤ) ∣ a - v ^ 2 := Int.natCast_dvd.mpr (by rw [hm2_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _) _)
        have h2v2 : (2 : ℤ) ∣ v ^ 2 := by have := dvd_sub h2a h2sub; simpa using this
        exact h2nv (int_dvd_of_prime_dvd_pow (by decide) h2v2)
      have he3_0 : e3 = 0 := by
        by_contra hne
        have h2add : (2 : ℤ) ∣ a + 3 * v ^ 2 := Int.natCast_dvd.mpr (by rw [hm3_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _) _)
        have h23v2 : (2 : ℤ) ∣ 3 * v ^ 2 := by have := dvd_sub h2add h2a; simpa using this
        have h2v2 : (2 : ℤ) ∣ v ^ 2 := by
          have := dvd_sub h23v2 (⟨v ^ 2, rfl⟩ : (2 : ℤ) ∣ 2 * v ^ 2)
          convert this using 1; ring
        exact h2nv (int_dvd_of_prime_dvd_pow (by decide) h2v2)
      omega
  have hf2_even : f2 % 2 = 0 := by
    by_cases h0 : f2 = 0
    · simp [h0]
    · have h3sub : (3 : ℤ) ∣ a - v ^ 2 := Int.natCast_dvd.mpr (by rw [hm2_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 h0) _) _)
      have h3nv : ¬ (3 : ℤ) ∣ v := by
        intro h3v
        have h3a : (3 : ℤ) ∣ a := by have := dvd_add h3sub (dvd_pow h3v (by decide : 2 ≠ 0)); simpa using this
        rcases hcop_av with ⟨u, w, huw⟩
        have h31 : (3 : ℤ) ∣ 1 := by rw [← huw]; exact dvd_add (dvd_mul_of_dvd_right h3a u) (dvd_mul_of_dvd_right h3v w)
        omega
      have h3na : ¬ (3 : ℤ) ∣ a := by
        intro h3a
        have h3v2 : (3 : ℤ) ∣ v ^ 2 := by have := dvd_sub h3a h3sub; simpa using this
        exact h3nv (int_dvd_of_prime_dvd_pow (by decide) h3v2)
      have hf1_0 : f1 = 0 := by
        by_contra hne
        exact h3na (Int.natCast_dvd.mpr (by rw [hm1_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne) _) _))
      have hf3_0 : f3 = 0 := by
        by_contra hne
        have h3add : (3 : ℤ) ∣ a + 3 * v ^ 2 := Int.natCast_dvd.mpr (by rw [hm3_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne) _) _)
        have h3a : (3 : ℤ) ∣ a := by have := dvd_sub h3add (⟨v ^ 2, rfl⟩ : (3 : ℤ) ∣ 3 * v ^ 2); simpa using this
        exact h3na h3a
      omega
  -- Exact parity & sign relations eliminate 112 of the 128 cases immediately!
  have he3_eq : e3 % 2 = e2 % 2 := by omega
  have hf3_eq : f3 % 2 = f1 % 2 := by omega
  let sgn := fun z : ℤ => if 0 < z then (1 : ℤ) else -1
  have hsgn_mul : ∀ z : ℤ, z ≠ 0 → z = sgn z * (z.natAbs : ℤ) := by
    intro z hz
    dsimp only [sgn]
    split_ifs with hp
    · rw [one_mul, Int.natAbs_of_nonneg (le_of_lt hp)]
    · have hneg : z < 0 := lt_of_le_of_ne (not_lt.mp hp) hz
      rw [show (z.natAbs : ℤ) = -z by omega]; ring
  have hsgn3 : sgn (a + 3 * v ^ 2) = sgn a * sgn (a - v ^ 2) :=
    sgn_of_prod_pos a (a - v ^ 2) (a + 3 * v ^ 2) (hb_sq ▸ hprod_pos)
  set d1 : ℤ := sgn a * (3 ^ (f1 % 2) : ℕ)
  set d2 : ℤ := sgn (a - v ^ 2) * (2 ^ (e2 % 2) : ℕ)
  set d3 : ℤ := sgn (a + 3 * v ^ 2) * (2 ^ (e3 % 2) * 3 ^ (f3 % 2) : ℕ)
  set x1 : ℤ := ((2 ^ (e1 / 2) * 3 ^ (f1 / 2) * r1 : ℕ) : ℤ)
  set x2 : ℤ := ((2 ^ (e2 / 2) * 3 ^ (f2 / 2) * r2 : ℕ) : ℤ)
  set x3 : ℤ := ((2 ^ (e3 / 2) * 3 ^ (f3 / 2) * r3 : ℕ) : ℤ)
  have ha_eq : a = d1 * x1 ^ 2 := by
    rw [hsgn_mul a ha0, hm1_eq, hr1, split_parity_pow 2 e1, split_parity_pow 3 f1, he1_even]
    dsimp only [d1, x1]; push_cast; ring
  have ha1_eq : a - v ^ 2 = d2 * x2 ^ 2 := by
    rw [hsgn_mul (a - v ^ 2) (hb_sq ▸ hab0), hm2_eq, hr2, split_parity_pow 2 e2, split_parity_pow 3 f2, hf2_even]
    dsimp only [d2, x2]; push_cast; ring
  have ha3_eq : a + 3 * v ^ 2 = d3 * x3 ^ 2 := by
    rw [hsgn_mul (a + 3 * v ^ 2) (hb_sq ▸ ha3b0), hm3_eq, hr3, split_parity_pow 2 e3, split_parity_pow 3 f3]
    dsimp only [d3, x3]; push_cast; ring
  have hd3_eq : d3 = d1 * d2 := by
    dsimp only [d1, d2, d3]
    rw [hsgn3, he3_eq, hf3_eq]; push_cast; ring
  have hx1_pos : 0 < x1 := by
    have hnn : 0 ≤ x1 := by dsimp only [x1]; positivity
    have hne : x1 ≠ 0 := by intro h0; rw [h0] at ha_eq; simp at ha_eq; exact ha0 ha_eq
    exact lt_of_le_of_ne hnn hne.symm
  have hx2_pos : 0 < x2 := by
    have hnn : 0 ≤ x2 := by dsimp only [x2]; positivity
    have hne : x2 ≠ 0 := by intro h0; rw [h0] at ha1_eq; simp at ha1_eq; exact (hb_sq ▸ hab0) ha1_eq
    exact lt_of_le_of_ne hnn hne.symm
  have hx3_pos : 0 < x3 := by
    have hnn : 0 ≤ x3 := by dsimp only [x3]; positivity
    have hne : x3 ≠ 0 := by intro h0; rw [h0] at ha3_eq; simp at ha3_eq; exact (hb_sq ▸ ha3b0) ha3_eq
    exact lt_of_le_of_ne hnn hne.symm
  have hd1_cases : d1 = 1 ∨ d1 = -1 ∨ d1 = 3 ∨ d1 = -3 := by
    dsimp only [d1, sgn]
    have hf : f1 % 2 = 0 ∨ f1 % 2 = 1 := by omega
    split_ifs <;> rcases hf with h | h <;> rw [h] <;> norm_num
  have hd2_cases : d2 = 1 ∨ d2 = -1 ∨ d2 = 2 ∨ d2 = -2 := by
    dsimp only [d2, sgn]
    have he : e2 % 2 = 0 ∨ e2 % 2 = 1 := by omega
    split_ifs <;> rcases he with h | h <;> rw [h] <;> norm_num
  have h1 : d1 * x1 ^ 2 - d2 * x2 ^ 2 = v ^ 2 := by linarith
  have h2 : d3 * x3 ^ 2 - d1 * x1 ^ 2 = 3 * v ^ 2 := by linarith
  have hcop' : IsCoprime (d1 * x1 ^ 2) v := ha_eq ▸ hcop_av
  have h4 := classify_cosets d1 d2 d3 x1 x2 x3 v hx1_pos hx2_pos hx3_pos hv_pos
    hd1_cases hd2_cases hd3_eq hcop' h1 h2
  rcases h4 with ⟨hd1, hd2, hd3⟩ | ⟨hd1, hd2, hd3⟩ | ⟨hd1, hd2, hd3⟩ | ⟨hd1, hd2, hd3⟩
  · rw [hd1, hd2] at h1; rw [hd1, hd3] at h2
    exact no_coset1 hx1_pos hx2_pos hx3_pos hv_pos (by linarith) (by linarith)
  · rw [hd1, hd2] at h1; rw [hd1, hd3] at h2; rw [hd1] at ha_eq
    have hne : x1 ≠ v := by
      intro heq; apply ht_m1; rw [ht_eq, hb_sq, ha_eq, heq]; push_cast; field_simp
    exact no_coset2 (x2 := x2) (x3 := x3) hx1_pos hv_pos hne (by linarith) (by linarith)
  · rw [hd1, hd2] at h1; rw [hd1, hd3] at h2; rw [hd1] at ha_eq
    have hne : x1 ≠ v := by
      intro heq; apply ht_3; rw [ht_eq, hb_sq, ha_eq, heq]; push_cast; field_simp
    exact no_coset3 (x2 := x2) (x3 := x3) hx1_pos hv_pos hne (by linarith) (by linarith)
  · rw [hd1, hd2] at h1; rw [hd1, hd3] at h2
    exact no_coset1 hv_pos hx3_pos hx2_pos hx1_pos (by linarith) (by linarith)

end MazurEC

private lemma exceptional_cubic : (by
  classical
  exact ∀ X Y : ℚ, Y^2 = (X-10)*(X-6)*(X+6) → X = -6 ∨ X = 2 ∨ X = 6 ∨ X = 10 ∨ X = 18) := by
  classical
  intro X Y h
  have hw : (Y / 8) ^ 2 = ((X - 6) / 4) * ((X - 6) / 4 - 1) * ((X - 6) / 4 + 3) := by
    linear_combination h / 64
  rcases MazurEC.reduced_cubic_solutions ((X - 6) / 4) (Y / 8) hw with h1 | h2 | h3 | h4 | h5
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

theorem Conjectures.CenterManuscripts.MazurExceptionalProducts : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; ∀ n ∈ ([10,12] : List ℕ), (∀ f : (ZMod 2 × ZMod n) →+ G, ¬ Function.Injective f)) :=
  Conjectures.CenterManuscripts.MazurProductsFromDescent
    Conjectures.CenterManuscripts.MazurExceptionalQuartic
    exceptional_cubic
