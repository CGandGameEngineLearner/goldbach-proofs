import Mathlib
import Conjectures.CenterManuscripts.PrimeProductFactors
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadAlgebra

namespace PrimeQuadraticDecision

private lemma subalg_add {L : Subalgebra ℤ ℚ} {a b : ℚ} (ha : a ∈ L) (hb : b ∈ L) :
    a + b ∈ L :=
  ((⟨a, ha⟩ : L) + ⟨b, hb⟩).2

private lemma subalg_sub {L : Subalgebra ℤ ℚ} {a b : ℚ} (ha : a ∈ L) (hb : b ∈ L) :
    a - b ∈ L :=
  ((⟨a, ha⟩ : L) - ⟨b, hb⟩).2

private lemma subalg_neg {L : Subalgebra ℤ ℚ} {a : ℚ} (ha : a ∈ L) :
    -a ∈ L :=
  (- (⟨a, ha⟩ : L)).2

private lemma subalg_sum {L : Subalgebra ℤ ℚ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ∈ L) : (∑ i ∈ s, f i) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact subalg_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

def stripDiv (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if 1 < q ∧ q ∣ n then stripDiv q fuel (n / q) else n

def nonSPartAux (inS : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n =>
    let n' := if inS (d + 1) = true then stripDiv (d + 1) n n else n
    nonSPartAux inS d n'

def nonSPart (inS : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 1 else nonSPartAux inS n n

lemma stripDiv_dvd (q fuel n : ℕ) : stripDiv q fuel n ∣ n := by
  induction fuel generalizing n with
  | zero => exact dvd_refl n
  | succ fuel ih =>
    unfold stripDiv
    split_ifs with h
    · exact dvd_trans (ih (n / q)) (Nat.div_dvd_of_dvd h.2)
    · exact dvd_refl n

lemma stripDiv_pos (q fuel n : ℕ) (hn : 0 < n) : 0 < stripDiv q fuel n := by
  induction fuel generalizing n with
  | zero => exact hn
  | succ fuel ih =>
    unfold stripDiv
    split_ifs with h
    · apply ih
      exact Nat.div_pos (Nat.le_of_dvd hn h.2) (by omega)
    · exact hn

lemma stripDiv_not_dvd (q fuel n : ℕ) (hq : 1 < q) (hn : 0 < n) (hfuel : n ≤ fuel) :
    ¬ (q ∣ stripDiv q fuel n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold stripDiv
    by_cases hdiv : q ∣ n
    · have hcond : 1 < q ∧ q ∣ n := ⟨hq, hdiv⟩
      simp only [hcond]
      have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hdiv) (by omega)
      have hlt : n / q < n := Nat.div_lt_self hn hq
      exact ih (n / q) hpos (by omega)
    · have hcond : ¬ (1 < q ∧ q ∣ n) := fun h => hdiv h.2
      simp only [hcond]
      exact hdiv

lemma stripDiv_quot_primes (q fuel n : ℕ) (hq : Nat.Prime q) (hn : 0 < n) :
    ∀ p, Nat.Prime p → p ∣ (n / stripDiv q fuel n) → p = q := by
  induction fuel generalizing n with
  | zero =>
    intro p hp hdvd
    unfold stripDiv at hdvd
    rw [Nat.div_self hn] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | succ fuel ih =>
    intro p hp hdvd
    unfold stripDiv at hdvd
    split_ifs at hdvd with h
    · have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn h.2) (by omega)
      have hd1 : stripDiv q fuel (n / q) ∣ n / q := stripDiv_dvd q fuel (n / q)
      have hmul : n = (n / q) * q := (Nat.div_mul_cancel h.2).symm
      have hdiv_eq : n / stripDiv q fuel (n / q) = ((n / q) / stripDiv q fuel (n / q)) * q := by
        calc n / stripDiv q fuel (n / q)
            = ((n / q) * q) / stripDiv q fuel (n / q) := by rw [← hmul]
          _ = ((n / q) / stripDiv q fuel (n / q)) * q := Nat.mul_div_right_comm hd1 _
      rw [hdiv_eq] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact ih (n / q) hpos p hp h1
      · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
    · rw [Nat.div_self hn] at hdvd
      exact absurd hdvd hp.not_dvd_one

lemma nonSPartAux_dvd (inS : ℕ → Bool) (d n : ℕ) : nonSPartAux inS d n ∣ n := by
  induction d generalizing n with
  | zero => exact dvd_refl n
  | succ d ih =>
    unfold nonSPartAux
    dsimp only
    apply dvd_trans (ih _)
    split_ifs
    · exact stripDiv_dvd (d + 1) n n
    · exact dvd_refl n

lemma nonSPartAux_pos (inS : ℕ → Bool) (d n : ℕ) (hn : 0 < n) : 0 < nonSPartAux inS d n := by
  induction d generalizing n with
  | zero => exact hn
  | succ d ih =>
    unfold nonSPartAux
    dsimp only
    apply ih
    split_ifs
    · exact stripDiv_pos (d + 1) n n hn
    · exact hn

lemma nonSPartAux_not_dvd {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q)
    (d n : ℕ) (hn : 0 < n) :
    ∀ q ∈ S, q ≤ d → ¬ (q ∣ nonSPartAux inS d n) := by
  induction d generalizing n with
  | zero =>
    intro q hq hle
    have := (hS q hq).two_le
    omega
  | succ d ih =>
    intro q hq hle
    unfold nonSPartAux
    dsimp only
    by_cases hqd : q = d + 1
    · have htrue : inS (d + 1) = true := (hinS (d + 1)).mpr (hqd ▸ hq)
      simp only [htrue, ↓reduceIte]
      intro hdvd
      have hd1 : nonSPartAux inS d (stripDiv (d + 1) n n) ∣ stripDiv (d + 1) n n :=
        nonSPartAux_dvd inS d (stripDiv (d + 1) n n)
      have hd1' : d + 1 ∣ stripDiv (d + 1) n n := dvd_trans (hqd ▸ hdvd) hd1
      exact stripDiv_not_dvd (d + 1) n n (hS (d + 1) (hqd ▸ hq)).one_lt hn (le_refl n) hd1'
    · have hqle : q ≤ d := by omega
      apply ih _ _ q hq hqle
      split_ifs
      · exact stripDiv_pos (d + 1) n n hn
      · exact hn

lemma nonSPartAux_quot_inS {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q)
    (d n : ℕ) (hn : 0 < n) :
    ∀ p, Nat.Prime p → p ∣ (n / nonSPartAux inS d n) → p ∈ S := by
  induction d generalizing n with
  | zero =>
    intro p hp hdvd
    unfold nonSPartAux at hdvd
    rw [Nat.div_self hn] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | succ d ih =>
    intro p hp hdvd
    unfold nonSPartAux at hdvd
    dsimp only at hdvd
    by_cases hcond : inS (d + 1) = true
    · simp only [hcond, ↓reduceIte] at hdvd
      have hd1 : stripDiv (d + 1) n n ∣ n := stripDiv_dvd (d + 1) n n
      have hpos1 : 0 < stripDiv (d + 1) n n := stripDiv_pos (d + 1) n n hn
      have hd2 : nonSPartAux inS d (stripDiv (d + 1) n n) ∣ stripDiv (d + 1) n n :=
        nonSPartAux_dvd inS d (stripDiv (d + 1) n n)
      have hpos2 : 0 < nonSPartAux inS d (stripDiv (d + 1) n n) :=
        nonSPartAux_pos inS d (stripDiv (d + 1) n n) hpos1
      have hprod :
          (n / nonSPartAux inS d (stripDiv (d + 1) n n)) =
            (n / stripDiv (d + 1) n n) *
            (stripDiv (d + 1) n n / nonSPartAux inS d (stripDiv (d + 1) n n)) := by
        have h1 : n = (n / stripDiv (d + 1) n n) * stripDiv (d + 1) n n :=
          (Nat.div_mul_cancel hd1).symm
        calc n / nonSPartAux inS d (stripDiv (d + 1) n n)
            = ((n / stripDiv (d + 1) n n) * stripDiv (d + 1) n n) /
                nonSPartAux inS d (stripDiv (d + 1) n n) := by rw [← h1]
          _ = (n / stripDiv (d + 1) n n) *
              (stripDiv (d + 1) n n / nonSPartAux inS d (stripDiv (d + 1) n n)) :=
            Nat.mul_div_assoc _ hd2
      rw [hprod] at hdvd
      rcases hp.dvd_mul.mp hdvd with hA | hB
      · have hd1S : d + 1 ∈ S := (hinS (d + 1)).mp hcond
        have heq := stripDiv_quot_primes (d + 1) n n (hS (d + 1) hd1S) hn p hp hA
        rwa [heq]
      · exact ih (stripDiv (d + 1) n n) hpos1 p hp hB
    · simp only [hcond] at hdvd
      exact ih n hn p hp hdvd

lemma nonSPart_pos (inS : ℕ → Bool) (n : ℕ) : 0 < nonSPart inS n := by
  unfold nonSPart
  split_ifs with h
  · exact Nat.one_pos
  · exact nonSPartAux_pos inS n n (Nat.pos_of_ne_zero h)

lemma nonSPart_dvd (inS : ℕ → Bool) {n : ℕ} (hn : n ≠ 0) : nonSPart inS n ∣ n := by
  unfold nonSPart
  simp only [hn, ↓reduceIte]
  exact nonSPartAux_dvd inS n n

lemma nonSPart_coprime {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q) (n : ℕ) :
    ∀ q ∈ S, Nat.Coprime (nonSPart inS n) q := by
  intro q hq
  unfold nonSPart
  split_ifs with hn
  · exact Nat.coprime_one_left q
  · rw [Nat.coprime_comm, (hS q hq).coprime_iff_not_dvd]
    intro hdvd
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hqle : q ≤ n := Nat.le_of_dvd hpos (dvd_trans hdvd (nonSPartAux_dvd inS n n))
    exact nonSPartAux_not_dvd hinS hS n n hpos q hq hqle hdvd

lemma nonSPart_quot_inS {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q) {n : ℕ} (hn : n ≠ 0) :
    ∀ p, Nat.Prime p → p ∣ (n / nonSPart inS n) → p ∈ S := by
  unfold nonSPart
  simp only [hn, ↓reduceIte]
  exact nonSPartAux_quot_inS hinS hS n n (Nat.pos_of_ne_zero hn)

lemma inv_nat_mem_adjoin {S : Set ℕ} {L : Subalgebra ℤ ℚ}
    (hL : L = Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S))
    {d : ℕ} (hd : 0 < d) (hfac : ∀ p, Nat.Prime p → p ∣ d → p ∈ S) :
    (d : ℚ)⁻¹ ∈ L := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      simp
    · have hmin_pr : Nat.Prime d.minFac := Nat.minFac_prime hd1
      have hmin_dvd : d.minFac ∣ d := Nat.minFac_dvd d
      have hmin_S : d.minFac ∈ S := hfac d.minFac hmin_pr hmin_dvd
      have hlt : d / d.minFac < d := Nat.div_lt_self hd hmin_pr.one_lt
      have hpos : 0 < d / d.minFac := Nat.div_pos (Nat.le_of_dvd hd hmin_dvd) hmin_pr.pos
      have hinv1 : (d.minFac : ℚ)⁻¹ ∈ L := by
        rw [hL]
        exact Algebra.subset_adjoin ⟨d.minFac, hmin_S, rfl⟩
      have hinv2 : ((d / d.minFac : ℕ) : ℚ)⁻¹ ∈ L :=
        ih (d / d.minFac) hlt hpos (fun p hp hp' => hfac p hp (dvd_trans hp' (Nat.div_dvd_of_dvd hmin_dvd)))
      have hmul : (d : ℚ) = (d / d.minFac : ℕ) * (d.minFac : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hmin_dvd).symm
      rw [hmul, mul_inv]
      exact L.mul_mem hinv2 hinv1

lemma den_primes_in_S {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {x : ℚ} (hx : x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) :
    ∀ p, Nat.Prime p → p ∣ x.den → p ∈ S := by
  have hclear : ∃ (m : ℤ) (d : ℕ), 0 < d ∧ (∀ p, Nat.Prime p → p ∣ d → p ∈ S) ∧
      x * (d : ℚ) = (m : ℚ) := by
    refine Algebra.adjoin_induction (R := ℤ) (A := ℚ)
      (s := (fun q : ℕ => (q : ℚ)⁻¹) '' S) (x := x)
      (p := fun t _ => ∃ (m : ℤ) (d : ℕ), 0 < d ∧ (∀ p, Nat.Prime p → p ∣ d → p ∈ S) ∧
        t * (d : ℚ) = (m : ℚ))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q, hq, rfl⟩
      have hqpr := hS q hq
      refine ⟨1, q, hqpr.pos, ?_, ?_⟩
      · intro p hp hd
        have heq := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd
        rwa [heq]
      · have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpr.ne_zero
        simp [inv_mul_cancel₀ hq0]
    · intro r
      refine ⟨r, 1, Nat.one_pos, fun p hp hd => absurd hd hp.not_dvd_one, by simp⟩
    · rintro s t _ _ ⟨m, d, hd, hfd, hm⟩ ⟨n, e, he, hfe, hn⟩
      refine ⟨m * (e : ℤ) + n * (d : ℤ), d * e, Nat.mul_pos hd he, ?_, ?_⟩
      · intro p hp hde
        rcases hp.dvd_mul.mp hde with h1 | h2
        · exact hfd p hp h1
        · exact hfe p hp h2
      · push_cast
        linear_combination (e : ℚ) * hm + (d : ℚ) * hn
    · rintro s t _ _ ⟨m, d, hd, hfd, hm⟩ ⟨n, e, he, hfe, hn⟩
      refine ⟨m * n, d * e, Nat.mul_pos hd he, ?_, ?_⟩
      · intro p hp hde
        rcases hp.dvd_mul.mp hde with h1 | h2
        · exact hfd p hp h1
        · exact hfe p hp h2
      · push_cast
        calc (s * t) * ((d : ℚ) * (e : ℚ))
            = (s * (d : ℚ)) * (t * (e : ℚ)) := by ring
          _ = (m : ℚ) * (n : ℚ) := by rw [hm, hn]
  obtain ⟨m, d, hd, hfd, hxd⟩ := hclear
  have hmul : (x.num : ℚ) * (d : ℚ) = (m : ℚ) * (x.den : ℚ) := by
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hxq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [hxq] at hxd
    field_simp [hden0] at hxd
    linarith
  have hmulZ : x.num * (d : ℤ) = m * (x.den : ℤ) := by exact_mod_cast hmul
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have hdvdZ : (x.den : ℤ) ∣ (d : ℤ) := by
    have hd1 : (x.den : ℤ) ∣ x.num * (d : ℤ) := ⟨m, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left hd1
  have hdvdN : x.den ∣ d := Int.ofNat_dvd.mp hdvdZ
  intro p hp hpx
  exact hfd p hp (dvd_trans hpx hdvdN)

lemma mem_adjoin_iff_den_primes {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (x : ℚ) :
    x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) ↔
      ∀ p, Nat.Prime p → p ∣ x.den → p ∈ S := by
  constructor
  · exact den_primes_in_S hS
  · intro hfac
    have hinv : (x.den : ℚ)⁻¹ ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) :=
      inv_nat_mem_adjoin rfl x.den_pos hfac
    have hxq : x = (x.num : ℚ) * (x.den : ℚ)⁻¹ := by
      rw [← div_eq_mul_inv, Rat.num_div_den]
    rw [hxq]
    exact (Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)).mul_mem
      ((Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)).intCast_mem x.num) hinv

def modMap (M : ℕ) (x : ℚ) : ZMod M :=
  (x.num : ZMod M) * (x.den : ZMod M)⁻¹

lemma den_coprime_of_mem_L {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {M : ℕ} (hM : ∀ q ∈ S, Nat.Coprime M q)
    {x : ℚ} (hx : x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) :
    Nat.Coprime x.den M := by
  by_contra hnot
  have hne : Nat.gcd x.den M ≠ 1 := hnot
  let p := (Nat.gcd x.den M).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hne
  have hpdvd : p ∣ Nat.gcd x.den M := Nat.minFac_dvd _
  have hpx : p ∣ x.den := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpM : p ∣ M := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hpS : p ∈ S := den_primes_in_S hS hx p hp hpx
  exact (hp.coprime_iff_not_dvd.mp (hM p hpS).symm) hpM

lemma modMap_mul_den {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {M : ℕ} (hM : ∀ q ∈ S, Nat.Coprime M q)
    {x : ℚ} (hx : x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) :
    modMap M x * (x.den : ZMod M) = (x.num : ZMod M) := by
  unfold modMap
  have hcop : Nat.Coprime x.den M := den_coprime_of_mem_L hS hM hx
  have hunit : IsUnit (x.den : ZMod M) := (ZMod.isUnit_iff_coprime x.den M).mpr hcop
  rw [mul_assoc, ZMod.inv_mul_of_unit _ hunit, mul_one]

lemma modMap_eq_of_mul_eq {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {M : ℕ} (hM : ∀ q ∈ S, Nat.Coprime M q)
    {x : ℚ} (hx : x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S))
    {a : ℤ} {b : ℕ} (hb : Nat.Coprime b M) (heq : x * (b : ℚ) = (a : ℚ)) :
    modMap M x = (a : ZMod M) * (b : ZMod M)⁻¹ := by
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hcrossQ : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    have hxq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [hxq] at heq
    field_simp [hden0] at heq
    linarith
  have hcrossZ : x.num * (b : ℤ) = a * (x.den : ℤ) := by exact_mod_cast hcrossQ
  have hcrossM : (x.num : ZMod M) * (b : ZMod M) = (a : ZMod M) * (x.den : ZMod M) := by
    have := congrArg (fun t : ℤ => (t : ZMod M)) hcrossZ
    simpa only [Int.cast_mul, Int.cast_natCast] using this
  have hcopx : Nat.Coprime x.den M := den_coprime_of_mem_L hS hM hx
  have hux : IsUnit (x.den : ZMod M) := (ZMod.isUnit_iff_coprime x.den M).mpr hcopx
  have hub : IsUnit (b : ZMod M) := (ZMod.isUnit_iff_coprime b M).mpr hb
  unfold modMap
  calc (x.num : ZMod M) * (x.den : ZMod M)⁻¹
      = (x.num : ZMod M) * ((b : ZMod M) * (b : ZMod M)⁻¹) * (x.den : ZMod M)⁻¹ := by
          rw [ZMod.mul_inv_of_unit _ hub, mul_one]
    _ = ((x.num : ZMod M) * (b : ZMod M)) * (x.den : ZMod M)⁻¹ * (b : ZMod M)⁻¹ := by ring
    _ = ((a : ZMod M) * (x.den : ZMod M)) * (x.den : ZMod M)⁻¹ * (b : ZMod M)⁻¹ := by rw [hcrossM]
    _ = (a : ZMod M) * ((x.den : ZMod M) * (x.den : ZMod M)⁻¹) * (b : ZMod M)⁻¹ := by ring
    _ = (a : ZMod M) * (b : ZMod M)⁻¹ := by rw [ZMod.mul_inv_of_unit _ hux, mul_one]

lemma modMap_intCast (M : ℕ) (k : ℤ) : modMap M (k : ℚ) = (k : ZMod M) := by
  unfold modMap
  simp

lemma modMap_add {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {M : ℕ} (hM : ∀ q ∈ S, Nat.Coprime M q)
    {x y : ℚ} (hx : x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S))
    (hy : y ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) :
    modMap M (x + y) = modMap M x + modMap M y := by
  have hcopx := den_coprime_of_mem_L hS hM hx
  have hcopy := den_coprime_of_mem_L hS hM hy
  have hcopxy : Nat.Coprime (x.den * y.den) M := hcopx.mul_left hcopy
  have hux : IsUnit (x.den : ZMod M) := (ZMod.isUnit_iff_coprime x.den M).mpr hcopx
  have huy : IsUnit (y.den : ZMod M) := (ZMod.isUnit_iff_coprime y.den M).mpr hcopy
  have heq : (x + y) * ((x.den * y.den : ℕ) : ℚ) =
      ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) := by
    have hxq : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have hyq : y * (y.den : ℚ) = (y.num : ℚ) := Rat.mul_den_eq_num y
    push_cast
    linear_combination (y.den : ℚ) * hxq + (x.den : ℚ) * hyq
  rw [modMap_eq_of_mul_eq hS hM (subalg_add hx hy) hcopxy heq]
  have huxy : IsUnit ((x.den * y.den : ℕ) : ZMod M) :=
    (ZMod.isUnit_iff_coprime (x.den * y.den) M).mpr hcopxy
  apply huxy.mul_left_cancel
  calc ((x.den * y.den : ℕ) : ZMod M) *
        (((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ZMod M) *
          ((x.den * y.den : ℕ) : ZMod M)⁻¹)
      = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ZMod M) *
        (((x.den * y.den : ℕ) : ZMod M) * ((x.den * y.den : ℕ) : ZMod M)⁻¹) := by ring
    _ = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ZMod M) := by
          rw [ZMod.mul_inv_of_unit _ huxy, mul_one]
    _ = (x.num : ZMod M) * (y.den : ZMod M) + (y.num : ZMod M) * (x.den : ZMod M) := by
          push_cast; ring
    _ = (modMap M x * (x.den : ZMod M)) * (y.den : ZMod M) +
        (modMap M y * (y.den : ZMod M)) * (x.den : ZMod M) := by
          rw [modMap_mul_den hS hM hx, modMap_mul_den hS hM hy]
    _ = ((x.den * y.den : ℕ) : ZMod M) * (modMap M x + modMap M y) := by
          push_cast; ring

lemma modMap_mul {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {M : ℕ} (hM : ∀ q ∈ S, Nat.Coprime M q)
    {x y : ℚ} (hx : x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S))
    (hy : y ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) :
    modMap M (x * y) = modMap M x * modMap M y := by
  have hcopx := den_coprime_of_mem_L hS hM hx
  have hcopy := den_coprime_of_mem_L hS hM hy
  have hcopxy : Nat.Coprime (x.den * y.den) M := hcopx.mul_left hcopy
  have heq : (x * y) * ((x.den * y.den : ℕ) : ℚ) = ((x.num * y.num : ℤ) : ℚ) := by
    have hxq : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have hyq : y * (y.den : ℚ) = (y.num : ℚ) := Rat.mul_den_eq_num y
    push_cast
    calc (x * y) * ((x.den : ℚ) * (y.den : ℚ))
        = (x * (x.den : ℚ)) * (y * (y.den : ℚ)) := by ring
      _ = (x.num : ℚ) * (y.num : ℚ) := by rw [hxq, hyq]
  rw [modMap_eq_of_mul_eq hS hM ((Algebra.adjoin ℤ _).mul_mem hx hy) hcopxy heq]
  have huxy : IsUnit ((x.den * y.den : ℕ) : ZMod M) :=
    (ZMod.isUnit_iff_coprime (x.den * y.den) M).mpr hcopxy
  apply huxy.mul_left_cancel
  calc ((x.den * y.den : ℕ) : ZMod M) *
        (((x.num * y.num : ℤ) : ZMod M) * ((x.den * y.den : ℕ) : ZMod M)⁻¹)
      = ((x.num * y.num : ℤ) : ZMod M) *
        (((x.den * y.den : ℕ) : ZMod M) * ((x.den * y.den : ℕ) : ZMod M)⁻¹) := by ring
    _ = (x.num : ZMod M) * (y.num : ZMod M) := by
          rw [ZMod.mul_inv_of_unit _ huxy, mul_one, Int.cast_mul]
    _ = (modMap M x * (x.den : ZMod M)) * (modMap M y * (y.den : ZMod M)) := by
          rw [modMap_mul_den hS hM hx, modMap_mul_den hS hM hy]
    _ = ((x.den * y.den : ℕ) : ZMod M) * (modMap M x * modMap M y) := by
          push_cast; ring

lemma modMap_sum {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {M : ℕ} (hM : ∀ q ∈ S, Nat.Coprime M q)
    {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)) :
    modMap M (∑ i ∈ s, f i) = ∑ i ∈ s, modMap M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modMap]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      modMap_add hS hM (hf a (Finset.mem_insert_self a s))
        (subalg_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma div_mem_L_of_modMap_zero {S : Set ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    {M : ℕ} (hMpos : 0 < M) (hM : ∀ q ∈ S, Nat.Coprime M q)
    {x : ℚ} (hx : x ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S))
    (hzero : modMap M x = 0) :
    x / (M : ℚ) ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) := by
  have hnum0 : (x.num : ZMod M) = 0 := by
    rw [← modMap_mul_den hS hM hx, hzero, zero_mul]
  have hdvd : (M : ℤ) ∣ x.num := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num M).mp hnum0
  obtain ⟨k, hk⟩ := hdvd
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  have hden_inv : (x.den : ℚ)⁻¹ ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) :=
    inv_nat_mem_adjoin rfl x.den_pos (den_primes_in_S hS hx)
  have heq : x / (M : ℚ) = (k : ℚ) * (x.den : ℚ)⁻¹ := by
    have hxq : x = (x.num : ℚ) * (x.den : ℚ)⁻¹ := by
      rw [← div_eq_mul_inv, Rat.num_div_den]
    have hnumq : (x.num : ℚ) = (M : ℚ) * (k : ℚ) := by exact_mod_cast hk
    conv_lhs => rw [hxq, hnumq]
    field_simp [hM0]
  rw [heq]
  exact (Algebra.adjoin ℤ _).mul_mem ((Algebra.adjoin ℤ _).intCast_mem k) hden_inv

def isUnitRes (W : ℕ → Prop) (b : ℕ → ℕ) (M : ℕ) (r : ZMod M) : Prop :=
  IsUnit r ∧ ∀ i, b i ∣ M → ¬ W i →
    ∃ z : ZMod (b i), z ^ (Nat.nth Nat.Prime (i + 1)) = (ZMod.val r : ZMod (b i))

private lemma pow_l_of_S_primes {W : ℕ → Prop} {S : Set ℕ} {b : ℕ → ℕ}
    (hS_pow : ∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i)))
    (i : ℕ) (hnW : ¬ W i) {n : ℕ} (hn : 0 < n) (hfac : ∀ p, Nat.Prime p → p ∣ n → p ∈ S) :
    ∃ z : ZMod (b i), z ^ (Nat.nth Nat.Prime (i + 1)) = (n : ZMod (b i)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, by simp⟩
    · have hp : Nat.Prime n.minFac := Nat.minFac_prime hn1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hS1 : n.minFac ∈ S := hfac n.minFac hp hdvd
      obtain ⟨z1, hz1⟩ := hS_pow n.minFac hS1 i hnW
      obtain ⟨z2, hz2⟩ := ih (n / n.minFac) (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos)
        (fun p hpp hpd => hfac p hpp (dvd_trans hpd (Nat.div_dvd_of_dvd hdvd)))
      refine ⟨z1 * z2, ?_⟩
      rw [mul_pow, hz1, hz2, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]

lemma unit_res_iff {W : ℕ → Prop} {S : Set ℕ} {b : ℕ → ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q)
    (hS_pow : ∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i)))
    (hSupplyQ : ∀ (m : ℕ), 0 < m → ∀ (a : ℤ), Int.gcd a m = 1 →
      (∀ i, ¬ W i → b i ∣ m → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (a : ZMod (b i))) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z : ℤ, a + (m : ℤ) * z = (q : ℤ)})
    {M : ℕ} (hMpos : 0 < M) (hM : ∀ q ∈ S, Nat.Coprime M q) (r : ZMod M) :
    (∃ u : ℚ, u ≠ 0 ∧ u ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) ∧
      u⁻¹ ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) ∧ modMap M u = r) ↔
      isUnitRes W b M r := by
  let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  constructor
  · rintro ⟨u, hu0, huL, huiL, hmod⟩
    refine ⟨?_, ?_⟩
    · have h1 : modMap M u * modMap M u⁻¹ = 1 := by
        rw [← modMap_mul hS hM huL huiL, mul_inv_cancel₀ hu0]
        simpa using modMap_intCast M 1
      rw [hmod] at h1
      exact isUnit_iff_exists_inv.mpr ⟨modMap M u⁻¹, h1⟩
    · intro i hbi hnW
      have hden_fac : ∀ p, Nat.Prime p → p ∣ u.den → p ∈ S := den_primes_in_S hS huL
      have hnum_fac : ∀ p, Nat.Prime p → p ∣ u.num.natAbs → p ∈ S := by
        have hmul_inv : u⁻¹ * (u.num : ℚ) = (u.den : ℚ) := by
          have hxq : u * (u.den : ℚ) = (u.num : ℚ) := Rat.mul_den_eq_num u
          calc u⁻¹ * (u.num : ℚ) = u⁻¹ * (u * (u.den : ℚ)) := by rw [hxq]
            _ = (u⁻¹ * u) * (u.den : ℚ) := by ring
            _ = (u.den : ℚ) := by rw [inv_mul_cancel₀ hu0, one_mul]
        have hcross : (u⁻¹.num : ℚ) * (u.num : ℚ) = (u.den : ℚ) * (u⁻¹.den : ℚ) := by
          have h1 : u⁻¹ * (u⁻¹.den : ℚ) = (u⁻¹.num : ℚ) := Rat.mul_den_eq_num u⁻¹
          linear_combination -(u.num : ℚ) * h1 + (u⁻¹.den : ℚ) * hmul_inv
        have hcrossZ : u⁻¹.num * u.num = (u.den : ℤ) * (u⁻¹.den : ℤ) := by exact_mod_cast hcross
        have hcop : IsCoprime u.num (u.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr u.reduced
        have hdvdZ : u.num ∣ (u⁻¹.den : ℤ) := by
          have h1 : u.num ∣ (u.den : ℤ) * (u⁻¹.den : ℤ) := ⟨u⁻¹.num, by linarith⟩
          exact hcop.dvd_of_dvd_mul_left h1
        have hdvdN : u.num.natAbs ∣ u⁻¹.den := Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hdvdZ)
        intro p hp hpu
        exact den_primes_in_S hS huiL p hp (dvd_trans hpu hdvdN)
      have hnum_pos : 0 < u.num.natAbs := by
        have : u.num ≠ 0 := Rat.num_ne_zero.mpr hu0
        omega
      obtain ⟨z_den, hz_den⟩ := pow_l_of_S_primes hS_pow i hnW u.den_pos hden_fac
      obtain ⟨z_num, hz_num⟩ := pow_l_of_S_primes hS_pow i hnW hnum_pos hnum_fac
      have hodd_l : Odd (Nat.nth Nat.Prime (i + 1)) := by
        have hpr : Nat.Prime (Nat.nth Nat.Prime (i + 1)) := Nat.prime_nth_prime (i + 1)
        have hgt2 : 2 < Nat.nth Nat.Prime (i + 1) := by
          have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
          have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i + 1) :=
            Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i)
          omega
        exact hpr.odd_of_ne_two (by omega)
      have hz_numZ : ∃ w : ZMod (b i), w ^ (Nat.nth Nat.Prime (i + 1)) = (u.num : ZMod (b i)) := by
        rcases Int.natAbs_eq u.num with hpos | hneg
        · refine ⟨z_num, ?_⟩
          rw [hz_num]
          have := congrArg (fun t : ℤ => (t : ZMod (b i))) hpos.symm
          simpa using this
        · refine ⟨-z_num, ?_⟩
          rw [hodd_l.neg_pow, hz_num]
          have : (u.num : ZMod (b i)) = -((u.num.natAbs : ℕ) : ZMod (b i)) := by
            have := congrArg (fun t : ℤ => (t : ZMod (b i))) hneg
            simpa using this
          exact this.symm
      obtain ⟨w, hw⟩ := hz_numZ
      have hden_cop : Nat.Coprime u.den (b i) :=
        (den_coprime_of_mem_L hS hM huL).coprime_dvd_right hbi
      have hden_unit : IsUnit (u.den : ZMod (b i)) :=
        (ZMod.isUnit_iff_coprime u.den (b i)).mpr hden_cop
      have hcast_eq : (ZMod.val r : ZMod (b i)) = (u.num : ZMod (b i)) * (u.den : ZMod (b i))⁻¹ := by
        have hm := modMap_mul_den hS hM huL
        rw [hmod] at hm
        have hch := congrArg (ZMod.castHom hbi (ZMod (b i))) hm
        simp only [map_mul, map_natCast, map_intCast] at hch
        have hcr : ZMod.castHom hbi (ZMod (b i)) r = (ZMod.val r : ZMod (b i)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val r]
          exact map_natCast (ZMod.castHom hbi (ZMod (b i))) (ZMod.val r)
        rw [hcr] at hch
        calc (ZMod.val r : ZMod (b i))
            = (ZMod.val r : ZMod (b i)) * ((u.den : ZMod (b i)) * (u.den : ZMod (b i))⁻¹) := by
                rw [ZMod.mul_inv_of_unit _ hden_unit, mul_one]
          _ = ((ZMod.val r : ZMod (b i)) * (u.den : ZMod (b i))) * (u.den : ZMod (b i))⁻¹ := by ring
          _ = (u.num : ZMod (b i)) * (u.den : ZMod (b i))⁻¹ := by rw [hch]
      have hzden_unit : IsUnit z_den := by
        have hlpos : 0 < Nat.nth Nat.Prime (i + 1) := (Nat.prime_nth_prime (i + 1)).pos
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlpos)
        rw [hk, pow_succ] at hz_den
        have hmul_u : IsUnit (z_den ^ k * z_den) := hz_den.symm ▸ hden_unit
        exact isUnit_of_mul_isUnit_right hmul_u
      obtain ⟨zd_u, hzd_u⟩ := hzden_unit
      refine ⟨w * (zd_u⁻¹ : (ZMod (b i))ˣ), ?_⟩
      rw [hcast_eq, mul_pow, hw]
      congr 1
      have hpow_inv : ((zd_u⁻¹ : (ZMod (b i))ˣ) : ZMod (b i)) ^ (Nat.nth Nat.Prime (i + 1)) *
          (u.den : ZMod (b i)) = 1 := by
        rw [← hz_den, ← hzd_u, ← mul_pow, Units.inv_mul, one_pow]
      calc ((zd_u⁻¹ : (ZMod (b i))ˣ) : ZMod (b i)) ^ (Nat.nth Nat.Prime (i + 1))
          = ((zd_u⁻¹ : (ZMod (b i))ˣ) : ZMod (b i)) ^ (Nat.nth Nat.Prime (i + 1)) *
              ((u.den : ZMod (b i)) * (u.den : ZMod (b i))⁻¹) := by
                rw [ZMod.mul_inv_of_unit _ hden_unit, mul_one]
        _ = (((zd_u⁻¹ : (ZMod (b i))ˣ) : ZMod (b i)) ^ (Nat.nth Nat.Prime (i + 1)) *
              (u.den : ZMod (b i))) * (u.den : ZMod (b i))⁻¹ := by ring
        _ = (u.den : ZMod (b i))⁻¹ := by rw [hpow_inv, one_mul]
  · rintro ⟨hunit, hpow⟩
    have hcopN : Nat.Coprime (ZMod.val r) M := by
      have hr : ((ZMod.val r : ℕ) : ZMod M) = r := ZMod.natCast_zmod_val r
      rw [← hr] at hunit
      exact (ZMod.isUnit_iff_coprime (ZMod.val r) M).mp hunit
    have hcopZ : Int.gcd (ZMod.val r : ℤ) M = 1 := by
      change (ZMod.val r : ℤ).natAbs.gcd M = 1
      rw [Int.natAbs_natCast]
      exact hcopN.gcd_eq_one
    have hinf := hSupplyQ M hMpos (ZMod.val r : ℤ) hcopZ (fun i hnW hbi => by
      simpa only [Int.cast_natCast] using hpow i hbi hnW)
    obtain ⟨q, hqS, z, hz⟩ := hinf.nonempty
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS q hqS).ne_zero
    refine ⟨(q : ℚ), hq0, L.natCast_mem q, Algebra.subset_adjoin ⟨q, hqS, rfl⟩, ?_⟩
    have hqM : (q : ZMod M) = r := by
      have h1 := congrArg (fun t : ℤ => (t : ZMod M)) hz
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, ZMod.natCast_self,
        zero_mul, add_zero] at h1
      rw [ZMod.natCast_zmod_val] at h1
      exact h1.symm
    have hm1 : modMap M (q : ℚ) = (q : ZMod M) := by
      simpa using modMap_intCast M (q : ℤ)
    rw [hm1, hqM]

lemma sol_two_add_iff {W : ℕ → Prop} {S : Set ℕ} {inS : ℕ → Bool} {b : ℕ → ℕ}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ Odd q)
    (hb_pr : ∀ i, Nat.Prime (b i))
    (hb_notS : ∀ i, b i ∉ S)
    (hb_no2 : ∀ i, ¬ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = 2)
    (hS_pow : ∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i)))
    (hSupplyQ : ∀ (m : ℕ), 0 < m → ∀ (a : ℤ), Int.gcd a m = 1 →
      (∀ i, ¬ W i → b i ∣ m → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (a : ZMod (b i))) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z : ℤ, a + (m : ℤ) * z = (q : ℤ)})
    (m : ℕ) (hm : 0 < m) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    (∃ x ∈ L, ∃ y ∈ L, (2 + (m : ℚ) * x) * y = 1) ↔ Odd m ∧ ∀ i, b i ∣ m → W i := by
  intro L
  have hSpr : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  let M := nonSPart inS m
  have hMpos : 0 < M := nonSPart_pos inS m
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hMdvd : M ∣ m := nonSPart_dvd inS (Nat.ne_of_gt hm)
  have hMcop : ∀ q ∈ S, Nat.Coprime M q := nonSPart_coprime hinS hSpr m
  have h2L : (2 : ℚ) ∈ L := by simp
  have hquot_inv : ((m / M : ℕ) : ℚ)⁻¹ ∈ L :=
    inv_nat_mem_adjoin rfl (Nat.div_pos (Nat.le_of_dvd hm hMdvd) hMpos)
      (nonSPart_quot_inS hinS hSpr (Nat.ne_of_gt hm))
  have hstep : (∃ x ∈ L, ∃ y ∈ L, (2 + (m : ℚ) * x) * y = 1) ↔ isUnitRes W b M (2 : ZMod M) := by
    rw [← unit_res_iff hSpr hS_pow hSupplyQ hMpos hMcop (2 : ZMod M)]
    constructor
    · rintro ⟨x, hxL, y, hyL, hxy⟩
      have hu0 : 2 + (m : ℚ) * x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
      have huL : 2 + (m : ℚ) * x ∈ L :=
        subalg_add h2L (L.mul_mem (L.natCast_mem m) hxL)
      have huiL : (2 + (m : ℚ) * x)⁻¹ ∈ L := by
        have : (2 + (m : ℚ) * x)⁻¹ = y := inv_eq_of_mul_eq_one_right hxy
        rwa [this]
      refine ⟨2 + (m : ℚ) * x, hu0, huL, huiL, ?_⟩
      rw [modMap_add hSpr hMcop h2L (L.mul_mem (L.natCast_mem m) hxL),
        modMap_mul hSpr hMcop (L.natCast_mem m) hxL]
      have hm2 : modMap M (2 : ℚ) = (2 : ZMod M) := by simpa using modMap_intCast M 2
      have hmm : modMap M (m : ℚ) = (m : ZMod M) := by simpa using modMap_intCast M m
      rw [hm2, hmm, (ZMod.natCast_eq_zero_iff m M).mpr hMdvd, zero_mul, add_zero]
    · rintro ⟨u, hu0, huL, huiL, hmod⟩
      have hsub : u - 2 ∈ L := subalg_sub huL h2L
      have hsub0 : modMap M (u - 2) = 0 := by
        have h1 : modMap M (u - 2) + modMap M (2 : ℚ) = modMap M u := by
          rw [← modMap_add hSpr hMcop hsub h2L]
          ring_nf
        have hm2 : modMap M (2 : ℚ) = (2 : ZMod M) := by simpa using modMap_intCast M 2
        rw [hm2, hmod] at h1
        have h2 : modMap M (u - 2) + (2 : ZMod M) = 0 + (2 : ZMod M) := by simpa using h1
        exact add_right_cancel h2
      have hdivL : (u - 2) / (M : ℚ) ∈ L :=
        div_mem_L_of_modMap_zero hSpr hMpos hMcop hsub hsub0
      refine ⟨((u - 2) / (M : ℚ)) * ((m / M : ℕ) : ℚ)⁻¹, L.mul_mem hdivL hquot_inv,
        u⁻¹, huiL, ?_⟩
      have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
      have hq0 : ((m / M : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hm hMdvd) hMpos))
      have hmEq : (m : ℚ) = (M : ℚ) * ((m / M : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hMdvd).symm
      rw [hmEq]
      have h2m : 2 + (M : ℚ) * ((m / M : ℕ) : ℚ) * (((u - 2) / (M : ℚ)) * ((m / M : ℕ) : ℚ)⁻¹) = u := by
        field_simp [hM0, hq0]
        ring
      rw [h2m, mul_inv_cancel₀ hu0]
  rw [hstep]
  unfold isUnitRes
  have hodd_iff : IsUnit (2 : ZMod M) ↔ Odd m := by
    rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) from by simp, ZMod.isUnit_iff_coprime]
    rw [Nat.coprime_two_left]
    constructor
    · intro hoddM
      have hoddQ : Odd (m / M) := by
        by_contra hnot
        have h2 : 2 ∣ m / M := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        have h2S : 2 ∈ S := nonSPart_quot_inS hinS hSpr (Nat.ne_of_gt hm) 2 Nat.prime_two h2
        exact Nat.not_even_iff_odd.mpr (hS 2 h2S).2 even_two
      rw [← Nat.mul_div_cancel' hMdvd]
      exact hoddM.mul hoddQ
    · intro hoddm
      by_contra hnot
      have h2 : 2 ∣ M := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
      exact Nat.not_even_iff_odd.mpr hoddm (even_iff_two_dvd.mpr (dvd_trans h2 hMdvd))
  have hdvd_bi : ∀ i, b i ∣ M ↔ b i ∣ m := by
    intro i
    constructor
    · exact fun h => dvd_trans h hMdvd
    · intro hbm
      rw [← Nat.mul_div_cancel' hMdvd] at hbm
      rcases (hb_pr i).dvd_mul.mp hbm with h1 | h2
      · exact h1
      · exact absurd (nonSPart_quot_inS hinS hSpr (Nat.ne_of_gt hm) (b i) (hb_pr i) h2) (hb_notS i)
  have hval2 : ∀ i, b i ∣ M → ((ZMod.val (2 : ZMod M) : ℕ) : ZMod (b i)) = (2 : ZMod (b i)) := by
    intro i hbi
    have hch := ZMod.castHom hbi (ZMod (b i))
    have h1 : hch (2 : ZMod M) = (2 : ZMod (b i)) := map_ofNat hch 2
    have h2 : hch (2 : ZMod M) = ((ZMod.val (2 : ZMod M) : ℕ) : ZMod (b i)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (2 : ZMod M)]
      exact map_natCast hch _
    exact h2.symm.trans h1
  constructor
  · rintro ⟨hu, hpow⟩
    refine ⟨hodd_iff.mp hu, fun i hbm => ?_⟩
    have hbi : b i ∣ M := (hdvd_bi i).mpr hbm
    by_contra hnW
    obtain ⟨z, hz⟩ := hpow i hbi hnW
    rw [hval2 i hbi] at hz
    exact hb_no2 i ⟨z, hz⟩
  · rintro ⟨hodd, hW⟩
    refine ⟨hodd_iff.mpr hodd, fun i hbi hnW => ?_⟩
    exact absurd (hW i ((hdvd_bi i).mp hbi)) hnW

lemma inv_int_div_nonSPart_mem_L {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q)
    {Δ : ℤ} (hΔ : Δ ≠ 0) :
    let M := nonSPart inS Δ.natAbs
    ((M : ℚ) / (Δ : ℚ)) ∈ Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S) := by
  intro M
  let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
  have hna0 : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hMdvd : M ∣ Δ.natAbs := nonSPart_dvd inS hna0
  have hMpos : 0 < M := nonSPart_pos inS Δ.natAbs
  have hqpos : 0 < Δ.natAbs / M := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hna0) hMdvd) hMpos
  have hqinv : ((Δ.natAbs / M : ℕ) : ℚ)⁻¹ ∈ L :=
    inv_nat_mem_adjoin rfl hqpos (nonSPart_quot_inS hinS hS hna0)
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  have hq0 : ((Δ.natAbs / M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
  have hna : (Δ.natAbs : ℚ) = (M : ℚ) * ((Δ.natAbs / M : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hMdvd).symm
  rcases Int.natAbs_eq Δ with hpos | hneg
  · have hΔq : (Δ : ℚ) = (M : ℚ) * ((Δ.natAbs / M : ℕ) : ℚ) := by
      rw [← hna]
      have := congrArg (fun t : ℤ => (t : ℚ)) hpos
      simpa using this
    have heq : (M : ℚ) / (Δ : ℚ) = ((Δ.natAbs / M : ℕ) : ℚ)⁻¹ := by
      rw [hΔq]
      field_simp [hM0, hq0]
    rw [heq]
    exact hqinv
  · have hΔq : (Δ : ℚ) = -((M : ℚ) * ((Δ.natAbs / M : ℕ) : ℚ)) := by
      rw [← hna]
      have : (Δ : ℚ) = -(Δ.natAbs : ℚ) := by exact_mod_cast hneg
      exact this
    have heq : (M : ℚ) / (Δ : ℚ) = -((Δ.natAbs / M : ℕ) : ℚ)⁻¹ := by
      rw [hΔq]
      field_simp [hM0, hq0]
    rw [heq]
    exact subalg_neg hqinv

lemma split_case1_iff {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q)
    {p : QuadInput} {D : ℤ} {A B : Fin p.1 → ℤ}
    (hD : D ≠ 0)
    (hAB : ∀ x : Fin p.1 → ℚ, (D : ℚ) * quadEval p 0 x =
      (∑ r, (A r : ℚ) * x r) * (∑ r, (B r : ℚ) * x r))
    {i j k : Fin p.1}
    (hΔ3 : (A i * B j - A j * B i) * (D * quadLin p k) -
      ((D * quadLin p i) * B j - (D * quadLin p j) * B i) * A k -
      (A i * (D * quadLin p j) - A j * (D * quadLin p i)) * B k ≠ 0) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    let L' := fun r : Fin p.1 => D * quadLin p r
    let C' := D * quadConst p
    let Δ₃ := (A i * B j - A j * B i) * L' k -
      (L' i * B j - L' j * B i) * A k - (A i * L' j - A j * L' i) * B k
    let M := nonSPart inS Δ₃.natAbs
    quadSol L p ↔ ∃ x : Fin p.1 → ZMod M,
      (∑ r, (A r : ZMod M) * x r) * (∑ r, (B r : ZMod M) * x r) +
        (∑ r, (L' r : ZMod M) * x r) + (C' : ZMod M) = 0 := by
  intro L L' C' Δ₃ M
  have hMpos : 0 < M := nonSPart_pos inS Δ₃.natAbs
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hMcop : ∀ q ∈ S, Nat.Coprime M q := nonSPart_coprime hinS hS Δ₃.natAbs
  have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hEq : ∀ x : Fin p.1 → ℚ, (D : ℚ) * quadEval p 1 x =
      (∑ r, (A r : ℚ) * x r) * (∑ r, (B r : ℚ) * x r) +
      (∑ r, (L' r : ℚ) * x r) + (C' : ℚ) := by
    intro x
    rw [quadEval_one_eq, mul_add, mul_add, hAB x]
    have hLsum : (D : ℚ) * (∑ r : Fin p.1, (quadLin p r : ℚ) * x r) =
        ∑ r : Fin p.1, (L' r : ℚ) * x r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      dsimp [L']
      push_cast
      ring
    rw [hLsum]
    dsimp [C']
    push_cast
    ring
  constructor
  · rintro ⟨x, hxL, hqx⟩
    refine ⟨fun r => modMap M (x r), ?_⟩
    have h0 : (D : ℚ) * quadEval p 1 x = 0 := by rw [hqx, mul_zero]
    rw [hEq x] at h0
    have hAL : (∑ r, (A r : ℚ) * x r) ∈ L :=
      subalg_sum Finset.univ _ (fun r _ => L.mul_mem (L.intCast_mem (A r)) (hxL r))
    have hBL : (∑ r, (B r : ℚ) * x r) ∈ L :=
      subalg_sum Finset.univ _ (fun r _ => L.mul_mem (L.intCast_mem (B r)) (hxL r))
    have hLL : (∑ r, (L' r : ℚ) * x r) ∈ L :=
      subalg_sum Finset.univ _ (fun r _ => L.mul_mem (L.intCast_mem (L' r)) (hxL r))
    have hm0 := congrArg (modMap M) h0
    have hzero : modMap M (0 : ℚ) = 0 := by simpa using modMap_intCast M 0
    rw [hzero,
      modMap_add hS hMcop (subalg_add (L.mul_mem hAL hBL) hLL) (L.intCast_mem C'),
      modMap_add hS hMcop (L.mul_mem hAL hBL) hLL,
      modMap_mul hS hMcop hAL hBL,
      modMap_sum hS hMcop Finset.univ _ (fun r _ => L.mul_mem (L.intCast_mem (A r)) (hxL r)),
      modMap_sum hS hMcop Finset.univ _ (fun r _ => L.mul_mem (L.intCast_mem (B r)) (hxL r)),
      modMap_sum hS hMcop Finset.univ _ (fun r _ => L.mul_mem (L.intCast_mem (L' r)) (hxL r)),
      modMap_intCast] at hm0
    have hAs : (∑ r : Fin p.1, modMap M ((A r : ℚ) * x r)) = ∑ r, (A r : ZMod M) * modMap M (x r) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [modMap_mul hS hMcop (L.intCast_mem (A r)) (hxL r), modMap_intCast]
    have hBs : (∑ r : Fin p.1, modMap M ((B r : ℚ) * x r)) = ∑ r, (B r : ZMod M) * modMap M (x r) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [modMap_mul hS hMcop (L.intCast_mem (B r)) (hxL r), modMap_intCast]
    have hLs : (∑ r : Fin p.1, modMap M ((L' r : ℚ) * x r)) = ∑ r, (L' r : ZMod M) * modMap M (x r) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [modMap_mul hS hMcop (L.intCast_mem (L' r)) (hxL r), modMap_intCast]
    rw [hAs, hBs, hLs] at hm0
    exact hm0
  · rintro ⟨xm, hxm⟩
    have hij : i ≠ j := by
      intro h; subst h; apply hΔ3; ring
    have hik : i ≠ k := by
      intro h; subst h; apply hΔ3; ring
    have hjk : j ≠ k := by
      intro h; subst h; apply hΔ3; ring
    let x0 : Fin p.1 → ℤ := fun r => (ZMod.val (xm r) : ℤ)
    let val : ℤ :=
      (∑ r, A r * x0 r) * (∑ r, B r * x0 r) + (∑ r, L' r * x0 r) + C'
    have hvalM : (val : ZMod M) = 0 := by
      dsimp [val, x0]
      push_cast
      simpa only [ZMod.natCast_zmod_val] using hxm
    have hMdvd_val : (M : ℤ) ∣ val := (ZMod.intCast_zmod_eq_zero_iff_dvd val M).mp hvalM
    obtain ⟨qval, hqval⟩ := hMdvd_val
    have hΔ3_ne : Δ₃ ≠ 0 := hΔ3
    have hMdivL : (M : ℚ) / (Δ₃ : ℚ) ∈ L :=
      inv_int_div_nonSPart_mem_L hinS hS hΔ3_ne
    have hscaleL : (val : ℚ) / (Δ₃ : ℚ) ∈ L := by
      have heq : (val : ℚ) / (Δ₃ : ℚ) = (qval : ℚ) * ((M : ℚ) / (Δ₃ : ℚ)) := by
        rw [hqval, Int.cast_mul, Int.cast_natCast]
        ring
      rw [heq]
      exact L.mul_mem (L.intCast_mem qval) hMdivL
    let c_i : ℤ := -(A j * B k - A k * B j)
    let c_j : ℤ := -(A k * B i - A i * B k)
    let c_k : ℤ := -(A i * B j - A j * B i)
    let t : Fin p.1 → ℚ := fun r =>
      if r = i then (c_i : ℚ) * ((val : ℚ) / (Δ₃ : ℚ))
      else if r = j then (c_j : ℚ) * ((val : ℚ) / (Δ₃ : ℚ))
      else if r = k then (c_k : ℚ) * ((val : ℚ) / (Δ₃ : ℚ))
      else 0
    have htL : ∀ r, t r ∈ L := by
      intro r
      dsimp [t]
      split_ifs
      · exact L.mul_mem (L.intCast_mem c_i) hscaleL
      · exact L.mul_mem (L.intCast_mem c_j) hscaleL
      · exact L.mul_mem (L.intCast_mem c_k) hscaleL
      · exact L.zero_mem
    have hsum_t : ∀ (v : Fin p.1 → ℤ),
        (∑ r : Fin p.1, (v r : ℚ) * t r) =
          ((v i * c_i + v j * c_j + v k * c_k : ℤ) : ℚ) * ((val : ℚ) / (Δ₃ : ℚ)) := by
      intro v
      have hsub : ∀ r : Fin p.1, (v r : ℚ) * t r =
          (if r = i then (v i : ℚ) * (c_i : ℚ) * ((val : ℚ) / (Δ₃ : ℚ)) else 0) +
          (if r = j then (v j : ℚ) * (c_j : ℚ) * ((val : ℚ) / (Δ₃ : ℚ)) else 0) +
          (if r = k then (v k : ℚ) * (c_k : ℚ) * ((val : ℚ) / (Δ₃ : ℚ)) else 0) := by
        intro r
        dsimp [t]
        by_cases hri : r = i
        · subst hri; simp [hij, hik]; ring
        · by_cases hrj : r = j
          · subst hrj; simp [hri, hjk]; ring
          · by_cases hrk : r = k
            · subst hrk; simp [hri, hrj]; ring
            · simp [hri, hrj, hrk]
      simp_rw [hsub, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      push_cast
      ring
    have hAt : (∑ r, (A r : ℚ) * t r) = 0 := by
      rw [hsum_t A]
      have : A i * c_i + A j * c_j + A k * c_k = 0 := by dsimp [c_i, c_j, c_k]; ring
      rw [this]; simp
    have hBt : (∑ r, (B r : ℚ) * t r) = 0 := by
      rw [hsum_t B]
      have : B i * c_i + B j * c_j + B k * c_k = 0 := by dsimp [c_i, c_j, c_k]; ring
      rw [this]; simp
    have hLt : (∑ r, (L' r : ℚ) * t r) = -(val : ℚ) := by
      rw [hsum_t L']
      have hdet : L' i * c_i + L' j * c_j + L' k * c_k = -Δ₃ := by
        dsimp [c_i, c_j, c_k, Δ₃]; ring
      rw [hdet, Int.cast_neg]
      have hΔ3q : (Δ₃ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ3_ne
      field_simp [hΔ3q]
    refine ⟨fun r => (x0 r : ℚ) + t r, fun r => subalg_add (L.intCast_mem (x0 r)) (htL r), ?_⟩
    apply mul_left_cancel₀ hDq
    rw [mul_zero, hEq]
    have hsplit : ∀ v : Fin p.1 → ℤ,
        (∑ r, (v r : ℚ) * ((x0 r : ℚ) + t r)) =
          (∑ r, (v r : ℚ) * (x0 r : ℚ)) + (∑ r, (v r : ℚ) * t r) := by
      intro v
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hsplit A, hsplit B, hsplit L', hAt, hBt, hLt, add_zero, add_zero]
    have hvalQ : (val : ℚ) =
        (∑ r, (A r : ℚ) * (x0 r : ℚ)) * (∑ r, (B r : ℚ) * (x0 r : ℚ)) +
        (∑ r, (L' r : ℚ) * (x0 r : ℚ)) + (C' : ℚ) := by
      dsimp [val]
      push_cast
      rfl
    linarith

def vecGcd {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  ((List.finRange n).map (fun r => (v r).natAbs)).foldr Nat.gcd 0

private lemma list_foldr_gcd_dvd (l : List ℕ) : ∀ a ∈ l, l.foldr Nat.gcd 0 ∣ a := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.gcd_dvd_left a _
    · exact dvd_trans (Nat.gcd_dvd_right x _) (ih a hmem)

private lemma exists_lincomb_foldr_gcd {n : ℕ} (v : Fin n → ℤ) :
    ∃ c : Fin n → ℤ, (∑ r : Fin n, v r * c r) = (vecGcd v : ℤ) := by
  have haux : ∀ (l : List (Fin n)),
      ∃ c : Fin n → ℤ, (∑ r : Fin n, v r * c r) = (((l.map (fun r => (v r).natAbs)).foldr Nat.gcd 0 : ℕ) : ℤ) := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => 0, by simp⟩
    | cons r rs ih =>
      obtain ⟨c, hc⟩ := ih
      let g := (rs.map (fun s => (v s).natAbs)).foldr Nat.gcd 0
      have hbez : (Nat.gcd (v r).natAbs g : ℤ) =
          ((v r).natAbs : ℤ) * Nat.gcdA (v r).natAbs g + (g : ℤ) * Nat.gcdB (v r).natAbs g :=
        Nat.gcd_eq_gcd_ab (v r).natAbs g
      let sgn : ℤ := if 0 ≤ v r then 1 else -1
      have hsgn : v r * sgn = ((v r).natAbs : ℤ) := by
        dsimp [sgn]
        split_ifs with h
        · rw [mul_one]; exact (Int.natAbs_of_nonneg h).symm
        · have : v r < 0 := by omega
          rw [mul_neg_one]
          have := Int.ofNat_natAbs_of_nonpos (le_of_lt this)
          linarith
      let a := Nat.gcdA (v r).natAbs g
      let b := Nat.gcdB (v r).natAbs g
      refine ⟨fun k => (if k = r then sgn * a else 0) + b * c k, ?_⟩
      simp only [List.map_cons, List.foldr_cons]
      have h1 : (∑ k : Fin n, v k * ((if k = r then sgn * a else 0) + b * c k)) =
          (∑ k : Fin n, if k = r then v k * (sgn * a) else 0) +
          b * (∑ k : Fin n, v k * c k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ r) h), hc]
      change v r * (sgn * a) + b * (g : ℤ) = (Nat.gcd (v r).natAbs g : ℤ)
      rw [← mul_assoc, hsgn, hbez]
      ring
  exact haux (List.finRange n)

lemma linear_sol_iff {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q)
    {n : ℕ} (v : Fin n → ℤ) (r : ℤ) (hv : ∃ k, v k ≠ 0) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    (∃ x : Fin n → ℚ, (∀ k, x k ∈ L) ∧ (∑ k, (v k : ℚ) * x k) + (r : ℚ) = 0) ↔
      (nonSPart inS (vecGcd v) : ℤ) ∣ r := by
  intro L
  let g := vecGcd v
  have hg_dvd : ∀ k : Fin n, g ∣ (v k).natAbs := by
    intro k
    exact list_foldr_gcd_dvd _ _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  have hg0 : g ≠ 0 := by
    obtain ⟨k, hk⟩ := hv
    intro h0
    have hd := hg_dvd k
    rw [h0, zero_dvd_iff] at hd
    exact hk (Int.natAbs_eq_zero.mp hd)
  let M := nonSPart inS g
  have hMpos : 0 < M := nonSPart_pos inS g
  have hMcop : ∀ q ∈ S, Nat.Coprime M q := nonSPart_coprime hinS hS g
  have hMdvd : M ∣ g := nonSPart_dvd inS hg0
  constructor
  · rintro ⟨x, hxL, hsum⟩
    have hm := congrArg (modMap M) hsum
    have hzero : modMap M (0 : ℚ) = 0 := by simpa using modMap_intCast M 0
    have hsumL : (∑ k, (v k : ℚ) * x k) ∈ L :=
      subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (v k)) (hxL k))
    rw [hzero, modMap_add hS hMcop hsumL (L.intCast_mem r),
      modMap_sum hS hMcop Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (v k)) (hxL k)),
      modMap_intCast] at hm
    have h0 : (∑ k : Fin n, modMap M ((v k : ℚ) * x k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [modMap_mul hS hMcop (L.intCast_mem (v k)) (hxL k), modMap_intCast]
      have hMk : (M : ℤ) ∣ v k := Int.natCast_dvd.mpr (dvd_trans hMdvd (hg_dvd k))
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd (v k) M).mpr hMk, zero_mul]
    rw [h0, zero_add] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd r M).mp hm
  · rintro ⟨q, hq⟩
    obtain ⟨c, hc⟩ := exists_lincomb_foldr_gcd v
    have hMdivL : (M : ℚ) / (g : ℚ) ∈ L := by
      have h1 := inv_int_div_nonSPart_mem_L hinS hS (Int.ofNat_ne_zero.mpr hg0)
      simpa [M] using h1
    have hrdivL : -(r : ℚ) / (g : ℚ) ∈ L := by
      have heq : -(r : ℚ) / (g : ℚ) = -(q : ℚ) * ((M : ℚ) / (g : ℚ)) := by
        rw [hq, Int.cast_mul, Int.cast_natCast]
        ring
      rw [heq]
      exact L.mul_mem (subalg_neg (L.intCast_mem q)) hMdivL
    refine ⟨fun k => (c k : ℚ) * (-(r : ℚ) / (g : ℚ)),
      fun k => L.mul_mem (L.intCast_mem (c k)) hrdivL, ?_⟩
    have hsum : (∑ k : Fin n, (v k : ℚ) * ((c k : ℚ) * (-(r : ℚ) / (g : ℚ)))) =
        (∑ k : Fin n, (v k : ℚ) * (c k : ℚ)) * (-(r : ℚ) / (g : ℚ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum]
    have hcQ : (∑ k : Fin n, (v k : ℚ) * (c k : ℚ)) = (g : ℚ) := by
      exact_mod_cast hc
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
    rw [hcQ]
    field_simp [hgQ]
    ring

lemma split_case2b_iff {W : ℕ → Prop} {S : Set ℕ} {inS : ℕ → Bool} {b : ℕ → ℕ}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hS : ∀ q ∈ S, Nat.Prime q)
    (hS_pow : ∀ q ∈ S, ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (q : ZMod (b i)))
    (hSupplyQ : ∀ (m : ℕ), 0 < m → ∀ (a : ℤ), Int.gcd a m = 1 →
      (∀ i, ¬ W i → b i ∣ m → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = (a : ZMod (b i))) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z : ℤ, a + (m : ℤ) * z = (q : ℤ)})
    {n : ℕ} {A' B' : Fin n → ℤ} {r s N : ℤ} {i j : Fin n}
    (hN : N ≠ 0)
    (hΔ : A' i * B' j - A' j * B' i ≠ 0) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    let Δ := A' i * B' j - A' j * B' i
    let M := nonSPart inS Δ.natAbs
    (∃ x : Fin n → ℚ, (∀ k, x k ∈ L) ∧
      ((∑ k, (A' k : ℚ) * x k) + (r : ℚ)) * ((∑ k, (B' k : ℚ) * x k) + (s : ℚ)) = (N : ℚ)) ↔
      ∃ d₁ : ℤ, d₁ ∣ N ∧ ∃ u : ZMod M, isUnitRes W b M u ∧
        ∃ x : Fin n → ZMod M,
          (∑ k, (A' k : ZMod M) * x k) + (r : ZMod M) = (d₁ : ZMod M) * u ∧
          (∑ k, (B' k : ZMod M) * x k) + (s : ZMod M) = ((N / d₁ : ℤ) : ZMod M) * u⁻¹ := by
  intro L Δ M
  have hMpos : 0 < M := nonSPart_pos inS Δ.natAbs
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hMcop : ∀ q ∈ S, Nat.Coprime M q := nonSPart_coprime hinS hS Δ.natAbs
  have hij : i ≠ j := by
    intro h; subst h; apply hΔ; ring
  constructor
  · rintro ⟨x, hxL, hprod⟩
    have hxAL : (∑ k, (A' k : ℚ) * x k) + (r : ℚ) ∈ L :=
      subalg_add (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (A' k)) (hxL k)))
        (L.intCast_mem r)
    have hxBL : (∑ k, (B' k : ℚ) * x k) + (s : ℚ) ∈ L :=
      subalg_add (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (B' k)) (hxL k)))
        (L.intCast_mem s)
    obtain ⟨d₁, d₂, u, hd12, hu0, huL, huiL, hAx, hBx⟩ :=
      Conjectures.CenterManuscripts.PrimeProductFactors S hS N hN _ _ hxAL hxBL hprod
    have hd1_dvd : d₁ ∣ N := ⟨d₂, hd12.symm⟩
    have hd1_ne : d₁ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hd12; exact hN hd12.symm
    have hd2_eq : N / d₁ = d₂ := by
      rw [← hd12, Int.mul_ediv_cancel_left d₂ hd1_ne]
    have hures : isUnitRes W b M (modMap M u) :=
      (unit_res_iff hS hS_pow hSupplyQ hMpos hMcop (modMap M u)).mp ⟨u, hu0, huL, huiL, rfl⟩
    have hinv_mod : modMap M u⁻¹ = (modMap M u)⁻¹ := by
      have h1 : modMap M u * modMap M u⁻¹ = 1 := by
        rw [← modMap_mul hS hMcop huL huiL, mul_inv_cancel₀ hu0]
        simpa using modMap_intCast M 1
      have huM : IsUnit (modMap M u) := hures.1
      calc modMap M u⁻¹
          = (modMap M u)⁻¹ * (modMap M u * modMap M u⁻¹) := by
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ huM, one_mul]
        _ = (modMap M u)⁻¹ := by rw [h1, mul_one]
    refine ⟨d₁, hd1_dvd, modMap M u, hures, fun k => modMap M (x k), ?_, ?_⟩
    · have hm := congrArg (modMap M) hAx
      rw [modMap_add hS hMcop
          (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (A' k)) (hxL k)))
          (L.intCast_mem r),
        modMap_sum hS hMcop Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (A' k)) (hxL k)),
        modMap_intCast, modMap_mul hS hMcop (L.intCast_mem d₁) huL, modMap_intCast] at hm
      have hAs : (∑ k : Fin n, modMap M ((A' k : ℚ) * x k)) = ∑ k, (A' k : ZMod M) * modMap M (x k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [modMap_mul hS hMcop (L.intCast_mem (A' k)) (hxL k), modMap_intCast]
      rwa [hAs] at hm
    · rw [hd2_eq]
      have hm := congrArg (modMap M) hBx
      rw [div_eq_mul_inv] at hm
      rw [modMap_add hS hMcop
          (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (B' k)) (hxL k)))
          (L.intCast_mem s),
        modMap_sum hS hMcop Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (B' k)) (hxL k)),
        modMap_intCast, modMap_mul hS hMcop (L.intCast_mem d₂) huiL, modMap_intCast, hinv_mod] at hm
      have hBs : (∑ k : Fin n, modMap M ((B' k : ℚ) * x k)) = ∑ k, (B' k : ZMod M) * modMap M (x k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [modMap_mul hS hMcop (L.intCast_mem (B' k)) (hxL k), modMap_intCast]
      rwa [hBs] at hm
  · rintro ⟨d₁, hd1_dvd, um, hum, xm, hxA, hxB⟩
    obtain ⟨u, hu0, huL, huiL, hum_eq⟩ :=
      (unit_res_iff hS hS_pow hSupplyQ hMpos hMcop um).mpr hum
    have hinv_mod : modMap M u⁻¹ = um⁻¹ := by
      have h1 : um * modMap M u⁻¹ = 1 := by
        rw [← hum_eq, ← modMap_mul hS hMcop huL huiL, mul_inv_cancel₀ hu0]
        simpa using modMap_intCast M 1
      calc modMap M u⁻¹
          = um⁻¹ * (um * modMap M u⁻¹) := by
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ hum.1, one_mul]
        _ = um⁻¹ := by rw [h1, mul_one]
    let d₂ : ℤ := N / d₁
    have hd12 : d₁ * d₂ = N := Int.mul_ediv_cancel' hd1_dvd
    let x0 : Fin n → ℤ := fun k => (ZMod.val (xm k) : ℤ)
    let y₁ : ℚ := (d₁ : ℚ) * u - (r : ℚ) - (∑ k, (A' k : ℚ) * (x0 k : ℚ))
    let y₂ : ℚ := (d₂ : ℚ) * u⁻¹ - (s : ℚ) - (∑ k, (B' k : ℚ) * (x0 k : ℚ))
    have hy1L : y₁ ∈ L :=
      subalg_sub (subalg_sub (L.mul_mem (L.intCast_mem d₁) huL) (L.intCast_mem r))
        (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (A' k)) (L.intCast_mem (x0 k))))
    have hy2L : y₂ ∈ L :=
      subalg_sub (subalg_sub (L.mul_mem (L.intCast_mem d₂) huiL) (L.intCast_mem s))
        (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (B' k)) (L.intCast_mem (x0 k))))
    have hy1_mod : modMap M y₁ = 0 := by
      have h1 : y₁ + ((∑ k, (A' k : ℚ) * (x0 k : ℚ)) + (r : ℚ)) = (d₁ : ℚ) * u := by
        dsimp [y₁]; ring
      have hsumL : (∑ k, (A' k : ℚ) * (x0 k : ℚ)) + (r : ℚ) ∈ L :=
        subalg_add (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (A' k)) (L.intCast_mem (x0 k))))
          (L.intCast_mem r)
      have hm := congrArg (modMap M) h1
      rw [modMap_add hS hMcop hy1L hsumL, modMap_mul hS hMcop (L.intCast_mem d₁) huL,
        modMap_intCast, hum_eq] at hm
      have hsumM : modMap M ((∑ k, (A' k : ℚ) * (x0 k : ℚ)) + (r : ℚ)) =
          (∑ k, (A' k : ZMod M) * xm k) + (r : ZMod M) := by
        rw [modMap_add hS hMcop
            (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (A' k)) (L.intCast_mem (x0 k))))
            (L.intCast_mem r),
          modMap_sum hS hMcop Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (A' k)) (L.intCast_mem (x0 k))),
          modMap_intCast]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [modMap_mul hS hMcop (L.intCast_mem (A' k)) (L.intCast_mem (x0 k)),
          modMap_intCast, modMap_intCast]
        dsimp [x0]
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hsumM, hxA] at hm
      have h2 : modMap M y₁ + (d₁ : ZMod M) * um = 0 + (d₁ : ZMod M) * um := by simpa using hm
      exact add_right_cancel h2
    have hy2_mod : modMap M y₂ = 0 := by
      have h1 : y₂ + ((∑ k, (B' k : ℚ) * (x0 k : ℚ)) + (s : ℚ)) = (d₂ : ℚ) * u⁻¹ := by
        dsimp [y₂]; ring
      have hsumL : (∑ k, (B' k : ℚ) * (x0 k : ℚ)) + (s : ℚ) ∈ L :=
        subalg_add (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (B' k)) (L.intCast_mem (x0 k))))
          (L.intCast_mem s)
      have hm := congrArg (modMap M) h1
      rw [modMap_add hS hMcop hy2L hsumL, modMap_mul hS hMcop (L.intCast_mem d₂) huiL,
        modMap_intCast, hinv_mod] at hm
      have hsumM : modMap M ((∑ k, (B' k : ℚ) * (x0 k : ℚ)) + (s : ℚ)) =
          (∑ k, (B' k : ZMod M) * xm k) + (s : ZMod M) := by
        rw [modMap_add hS hMcop
            (subalg_sum Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (B' k)) (L.intCast_mem (x0 k))))
            (L.intCast_mem s),
          modMap_sum hS hMcop Finset.univ _ (fun k _ => L.mul_mem (L.intCast_mem (B' k)) (L.intCast_mem (x0 k))),
          modMap_intCast]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [modMap_mul hS hMcop (L.intCast_mem (B' k)) (L.intCast_mem (x0 k)),
          modMap_intCast, modMap_intCast]
        dsimp [x0]
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hsumM, hxB] at hm
      have h2 : modMap M y₂ + (d₂ : ZMod M) * um⁻¹ = 0 + (d₂ : ZMod M) * um⁻¹ := by
        simpa [d₂] using hm
      exact add_right_cancel h2
    have hy1_divL : y₁ / (M : ℚ) ∈ L := div_mem_L_of_modMap_zero hS hMpos hMcop hy1L hy1_mod
    have hy2_divL : y₂ / (M : ℚ) ∈ L := div_mem_L_of_modMap_zero hS hMpos hMcop hy2L hy2_mod
    have hMdivΔ : (M : ℚ) / (Δ : ℚ) ∈ L := inv_int_div_nonSPart_mem_L hinS hS hΔ
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
    have hΔ0 : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
    have hy1Δ : y₁ / (Δ : ℚ) ∈ L := by
      have : y₁ / (Δ : ℚ) = (y₁ / (M : ℚ)) * ((M : ℚ) / (Δ : ℚ)) := by field_simp [hM0, hΔ0]
      rw [this]
      exact L.mul_mem hy1_divL hMdivΔ
    have hy2Δ : y₂ / (Δ : ℚ) ∈ L := by
      have : y₂ / (Δ : ℚ) = (y₂ / (M : ℚ)) * ((M : ℚ) / (Δ : ℚ)) := by field_simp [hM0, hΔ0]
      rw [this]
      exact L.mul_mem hy2_divL hMdivΔ
    let t : Fin n → ℚ := fun k =>
      if k = i then (B' j : ℚ) * (y₁ / (Δ : ℚ)) - (A' j : ℚ) * (y₂ / (Δ : ℚ))
      else if k = j then -(B' i : ℚ) * (y₁ / (Δ : ℚ)) + (A' i : ℚ) * (y₂ / (Δ : ℚ))
      else 0
    have htL : ∀ k, t k ∈ L := by
      intro k
      dsimp [t]
      split_ifs
      · exact subalg_sub (L.mul_mem (L.intCast_mem (B' j)) hy1Δ) (L.mul_mem (L.intCast_mem (A' j)) hy2Δ)
      · exact subalg_add (L.mul_mem (subalg_neg (L.intCast_mem (B' i))) hy1Δ) (L.mul_mem (L.intCast_mem (A' i)) hy2Δ)
      · exact L.zero_mem
    have hsum_t : ∀ v : Fin n → ℤ,
        (∑ k : Fin n, (v k : ℚ) * t k) =
          (v i : ℚ) * ((B' j : ℚ) * (y₁ / (Δ : ℚ)) - (A' j : ℚ) * (y₂ / (Δ : ℚ))) +
          (v j : ℚ) * (-(B' i : ℚ) * (y₁ / (Δ : ℚ)) + (A' i : ℚ) * (y₂ / (Δ : ℚ))) := by
      intro v
      have hsub : ∀ k : Fin n, (v k : ℚ) * t k =
          (if k = i then (v i : ℚ) * ((B' j : ℚ) * (y₁ / (Δ : ℚ)) - (A' j : ℚ) * (y₂ / (Δ : ℚ))) else 0) +
          (if k = j then (v j : ℚ) * (-(B' i : ℚ) * (y₁ / (Δ : ℚ)) + (A' i : ℚ) * (y₂ / (Δ : ℚ))) else 0) := by
        intro k
        dsimp [t]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      simp_rw [hsub, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hAt : (∑ k, (A' k : ℚ) * t k) = y₁ := by
      rw [hsum_t A']
      have hΔq : (Δ : ℚ) = (A' i : ℚ) * (B' j : ℚ) - (A' j : ℚ) * (B' i : ℚ) := by
        dsimp [Δ]; push_cast; rfl
      field_simp [hΔ0]
      linear_combination y₁ * hΔq.symm
    have hBt : (∑ k, (B' k : ℚ) * t k) = y₂ := by
      rw [hsum_t B']
      have hΔq : (Δ : ℚ) = (A' i : ℚ) * (B' j : ℚ) - (A' j : ℚ) * (B' i : ℚ) := by
        dsimp [Δ]; push_cast; rfl
      field_simp [hΔ0]
      linear_combination y₂ * hΔq.symm
    refine ⟨fun k => (x0 k : ℚ) + t k, fun k => subalg_add (L.intCast_mem (x0 k)) (htL k), ?_⟩
    have hsplit : ∀ v : Fin n → ℤ,
        (∑ k, (v k : ℚ) * ((x0 k : ℚ) + t k)) =
          (∑ k, (v k : ℚ) * (x0 k : ℚ)) + (∑ k, (v k : ℚ) * t k) := by
      intro v
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsplit A', hsplit B', hAt, hBt]
    have h1 : (∑ k, (A' k : ℚ) * (x0 k : ℚ)) + y₁ + (r : ℚ) = (d₁ : ℚ) * u := by
      dsimp [y₁]; ring
    have h2 : (∑ k, (B' k : ℚ) * (x0 k : ℚ)) + y₂ + (s : ℚ) = (d₂ : ℚ) * u⁻¹ := by
      dsimp [y₂]; ring
    rw [h1, h2]
    have hd12Q : (d₁ : ℚ) * (d₂ : ℚ) = (N : ℚ) := by exact_mod_cast hd12
    calc ((d₁ : ℚ) * u) * ((d₂ : ℚ) * u⁻¹)
        = ((d₁ : ℚ) * (d₂ : ℚ)) * (u * u⁻¹) := by ring
      _ = (N : ℚ) := by rw [hd12Q, mul_inv_cancel₀ hu0, mul_one]

end PrimeQuadraticDecision
