import New.UpperBound.Divisibility.JetExponent

/-!
# Marked primes above `p`, full marks and the scaled Hecke operator

Fix a prime `p` and an embedding `ι : ℂ → ℂ_[p]`. Each infinite place of `E` then induces a prime
above `p`. A finite set `Λ` of such primes is marked if it is disjoint from its conjugate and each
member is induced by an a-place; the definition also asks that `p` be exceptional and below `x₁`.
A *full mark* is a marked set that contains, for each a-place, the prime it induces or the
conjugate of that prime.
This file shows that a full mark exists and defines, with `A_𝔩` the number
`New.Data.heckeScalingExponent` of a prime `𝔩`, a scaled Hecke operator on the space
`D.SourceForm` of source forms.

## Main definitions and results

* `New.q_placeOfEmb_and_orbit_of_unramified_frob`: for any CM field `E`, unramified prime `w`, and
  arithmetic Frobenius permutation `g : Equiv.Perm (E →+* ℂ)`, `w.q = p ^ minimalPeriod g τ` and the
  fibre above `w` is precisely the `g`-orbit of `τ`.
* `ERH.NativeCMCompositumData`: named native CM-compositum input structure for PR `#1258` §§2–3
  (`determinant-next-obstacle.md`), assuming only joint-restriction injectivity (no linear
  disjointness, no Galoisness of `F`), together with `collision_iff` (`e = h(2j+1)`),
  `q_inducedPlace_and_orbit` (`D = lcm(2t, ord_Q(p))`, `l.q = p^D`), `isSplit_of_mem_A`,
  `two_mul_h_dvd_D_and_pow_u_dvd_D` (`2h ∣ D`, `2^u ∣ D`, `Even N`), `notMem_B_of_inducedPlace`,
  `exists_alternating_cycle` (literal `T = c g^h` cycle with mod-`p` congruence), `exists_fullMark`,
  `two_mul_card_A_inter_inducing_le`, and unconditional `ERH.nativeCMCompositumData_of_quadChar`.
  Together with `IsExceptional.{q_inducedPlace_eq_pow_aOrbitLength, inducedPlace_eq_or_star_iff}`,
  this strictly supersedes the deleted transitional global-`hcp` record `New.Data.HasExceptionalOrbits`
  (and `IsExceptional.hasExceptionalOrbits`) as well as
  `ERH.nativeCMCompositumData_of_isExceptional{,_o₀,_h,_D}` (all of which assumed the false
  all-places one-step `hcp : ∀ σ, P.IsConjugatePartner D.towerExp p 1 σ`).
* `New.Data.IsFullMark`: a marked set that meets each pair of a prime induced by an a-place and its
  conjugate.
* `New.Data.exists_isFullMark`: a full mark exists for every exceptional `p < x₁`.
* `New.Data.IsMarked.scaledHeckeOperator`: the operator `p ^ A_𝔩 • T_{𝔩,𝔯}` at a marked prime, on
  the space of source forms.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` at `ι`:
  `P.quadChar (primeBelow P.basePlace).asIdeal = -1`, `p ≠ P.d`, `p ≢ ±1` modulo `m`, and the
  first-return step `h = D.firstReturnStep p = lcm(f(𝔮_ι), o₀)` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.placeOfEmb`: The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric
  normed field over `ℚ_p`: the centre on the integers of `E` of the valuation ring
  `{x : E | ‖σ x‖ ≤ 1}`.
* `New.Parameters.partner`: the intrinsic Frobenius-partner permutation `ptn_{ι,e}` on `P.Φ s`.
* `New.Data.lowColumns`: the number of columns at `τ` of height below `n_{j+1}` and different
  from `1`.
-/

noncomputable section

namespace New.Data

/-! ## Induced primes and marked sets -/

section MarkedDefs

open Finset

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

/-- The prime of `E` above `p` induced by the embedding `ι ∘ σ` of `E` into `ℂ_p`, where the
infinite place `σ` is read as the embedding of `E` into `ℂ` that the CM type selects. -/
def inducedPlace (σ : D.Φ) : FinPlace D.E := placeOfEmb (ιₚ.comp (Φ σ))

/-- A marked set of primes of `E` at `ι`: `Λ` is disjoint from its complex conjugate, and each prime
of `Λ` is induced by an a-place. Moreover `p` is exceptional and below `x₁`. -/
structure IsMarked where
  /-- `Λ` is disjoint from its complex conjugate. -/
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  /-- `p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- Each prime of `Λ` is induced by an a-place. -/
  induced_by_aPlace : ∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, inducedPlace τ = l
  /-- `p` is below `x₁` and does not split completely in the intrinsic CM host `P.F`. -/
  isSmallNonsplit : D.IsSmallNonsplit p

/-- A full mark: a marked set that contains, for each a-place `τ`, the prime induced by `τ` or its
conjugate. -/
structure IsFullMark extends D.IsMarked Λ where
  /-- For each a-place, `Λ` contains its induced prime or the conjugate of that prime. -/
  mem_or_star_mem : ∀ τ ∈ D.aPlaces, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ

/-- The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. -/
abbrev integralSourceForms : Submodule embValRing D.SourceForm :=
  (integralFormsAt D.SourceForm 1).comap (D.SourceForm.subtype.restrictScalars embValRing)

open scoped Classical in
/-- The places inducing a prime of `Λ`: the infinite places of `E` whose induced prime above `p`
lies in `Λ`. -/
abbrev placesInducing : Finset D.Φ := {σ : D.Φ | inducedPlace σ ∈ Λ}

open scoped Classical in
/-- The places inducing the conjugate of a prime of `Λ`: the infinite places of `E` whose induced
prime above `p` is conjugate to a prime of `Λ`. -/
abbrev placesInducingConj : Finset D.Φ := {σ : D.Φ | star (inducedPlace σ) ∈ Λ}

open scoped Classical in
/-- The number `A_𝔩`: the integer `D.a` times the number of a-places (places of class `1` modulo
`q₀`) that induce the prime `𝔩` at `ι`. -/
def heckeScalingExponent (l : FinPlace D.E) : ℕ := D.a * #{τ ∈ D.aPlaces | inducedPlace τ = l}

/-- The numbers `A_𝔩` for `𝔩 ∈ Λ` add up to `a` times the number of a-places whose induced prime
lies in `Λ`. -/
lemma sum_heckeScalingExponent : ∑ l ∈ Λ,
  heckeScalingExponent l = D.a * #(D.aPlaces ∩ placesInducing Λ) := by
  classical
  simp only [heckeScalingExponent, ← mul_sum, inter_filter, inter_univ]
  -- The `convert` only matches the decidability instances of the two filters.
  convert congrArg (D.a * ·) (sum_card_fiberwise_eq_card_filter D.aPlaces Λ inducedPlace) using 4

end MarkedDefs

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open Finset Parameters Real Nat ComplexConjugate NumberField

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

/-- An exceptional prime is inert at `𝔮_ι = primeBelow P.basePlace` in `P.F = kBase(√−δ)`:
`P.quadChar 𝔮_ι = -1`. -/
lemma IsExceptional.quadChar_eq_neg_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 := h.1

/-- For an exceptional prime `p`, `p ≠ P.d`. -/
lemma IsExceptional.ne_d {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : p ≠ P.d := h.2.1

/-- For an exceptional prime `p`, `p` is not `±1` modulo `D.m`. -/
lemma IsExceptional.not_isPlusMinusOneModLifts {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : ¬D.IsPlusMinusOneModLifts p := h.2.2.1

/-- For an exceptional prime `p`, the first-return step `h = D.firstReturnStep p` is odd. -/
lemma IsExceptional.odd_firstReturnStep {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : Odd (D.firstReturnStep p) := h.2.2.2.1

/-- For an exceptional prime `p`, `D.firstReturnStep p ≤ D.ceilLogLifts p`. -/
lemma IsExceptional.firstReturnStep_le {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : D.firstReturnStep p ≤ D.ceilLogLifts p := h.2.2.2.2

/-- For an exceptional prime `p`, the order `o₀` of `-p` modulo `q₀` is odd. -/
lemma IsExceptional.odd_o₀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : Odd (D.o₀ p) :=
  Odd.of_dvd_nat h.odd_firstReturnStep (Nat.dvd_lcm_right _ _)

/-- Whenever `D.o₀ p = orderOf (-p : ZMod P.q₀)` is odd, `p ≠ P.d` unconditionally for every totally
real base field `kBase` (since `P.d ^ n ≠ -1` in `ZMod P.q₀` for all `n`). -/
lemma ne_d_of_odd_o₀ {p : ℕ} (ho : Odd (D.o₀ p)) : p ≠ P.d := by
  rintro rfl
  have h1 : (-(P.d : ZMod P.q₀)) ^ D.o₀ P.d = 1 := pow_orderOf_eq_one _
  rw [neg_pow, ho.neg_one_pow, neg_one_mul] at h1
  exact P.d_pow_ne_neg_one (D.o₀ P.d) (neg_eq_iff_eq_neg.1 h1)

/-- `D.ceilLogLifts p`, the least natural number `k` with `m ≤ p ^ k`, is at most `D.towerExp`, the
exponent `s` with `2 ^ s = m ^ 22`. -/
lemma ceilLogLifts_le_towerExp : D.ceilLogLifts p ≤ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  refine clog_le_of_le_pow (hm.trans_le ?_)
  exact (Nat.pow_le_pow_right two_pos (by lia)).trans (Nat.pow_le_pow_left hq.out.two_le D.towerExp)

/-- The least `r` with `m ≤ p ^ r` is at most `l₀`, the least power of `3` above `27 s`, because
`m ≤ 2 ^ l₀`. -/
lemma ceilLogLifts_le_l₀ : D.ceilLogLifts p ≤ l₀ D.towerExp := by
  refine clog_le_of_le_pow ?_
  calc D.m ≤ D.m ^ 594 := Nat.le_self_pow (by norm_num) _
    _ ≤ 2 ^ l₀ D.towerExp := D.m_pow_le_two_pow_l₀
    _ ≤ p ^ l₀ D.towerExp := Nat.pow_le_pow_left hq.out.two_le _

/-- The number `ceilLogLifts p`, the least `𝔯` with `m ≤ p ^ 𝔯`, is bounded in order of magnitude by
`log (log x₁)`: it is at most `s` (`ceilLogLifts_le_towerExp`). -/
instance : D.HasLogUpper (D.ceilLogLifts p) (Real.log D.logX₁) :=
  D.hasLogUpper_of_le (A := D.towerExp) ceilLogLifts_le_towerExp

/-- **R11 §3 eq. (4): no odd power of `p` is `-1` mod `2 ^ u` when `p ≢ -1 [MOD 2 ^ u]`**
(4-line proof of `star l ≠ l`, i.e., `l.IsSplit`, for every intrinsic CM host `F = k(√−δ)`). -/
lemma pow_ne_neg_one_of_ne_neg_one_two_pow {Q p u e : ℕ} (hu : 2 ≤ u)
    (h2u : 2 ^ u ∣ Q) (hcop : p.Coprime Q) (h_ne_neg : (p : ZMod (2 ^ u)) ≠ -1) :
    (ZMod.unitOfCoprime p hcop) ^ e ≠ -1 := by
  intro he
  have h4 : 4 ∣ Q := (pow_dvd_pow 2 hu).trans h2u
  obtain ⟨he_odd, -, -⟩ := odd_of_pow_eq_neg_one_zmod h4 hcop he
  have hcop_2u : p.Coprime (2 ^ u) := hcop.coprime_dvd_right h2u
  let v : (ZMod (2 ^ u))ˣ := ZMod.unitOfCoprime p hcop_2u
  have hv_pow : v ^ e = -1 := by
    have h1 := congrArg (ZMod.unitsMap h2u) he
    have h2 : ZMod.unitsMap h2u (ZMod.unitOfCoprime p hcop) = v := by
      ext; simp [v, ZMod.unitsMap]
    have h3 : ZMod.unitsMap h2u (-1) = -1 := by ext; simp [ZMod.unitsMap]
    rw [map_pow, h2, h3] at h1
    exact h1
  have hneg_pow : (-v) ^ e = 1 := by rw [neg_pow, he_odd.neg_one_pow, hv_pow]; simp
  have ho_dvd_e : orderOf (-v) ∣ e := orderOf_dvd_iff_pow_eq_one.2 hneg_pow
  have ho_dvd_card : orderOf (-v) ∣ 2 ^ (u - 1) := by
    have hcard : Fintype.card (ZMod (2 ^ u))ˣ = 2 ^ (u - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    exact hcard ▸ orderOf_dvd_card
  have ho_eq_one : orderOf (-v) = 1 := by
    have hodd : Odd (orderOf (-v)) := Odd.of_dvd_nat he_odd ho_dvd_e
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ho_dvd_card
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using hj
    · exfalso
      have heven : Even (orderOf (-v)) := hj ▸ even_iff_two_dvd.2 (dvd_pow_self 2 hj0)
      exact (Nat.not_even_iff_odd.2 hodd) heven
  have hv_neg : v = -1 := by
    have h1 : -v = 1 := orderOf_eq_one_iff.1 ho_eq_one
    exact neg_eq_iff_eq_neg.1 h1
  exact h_ne_neg (by simpa [v] using congrArg Units.val hv_neg)

/-- **R11 §3 eq. (4): divisibility `2 * h ∣ D = lcm(2 * t, ord_Q(p))` and `2 ^ u ∣ D`**
(requiring only `2 * u - 1 ≤ s` with `2 ^ s ∣ Q`, `p ≢ ±1 (mod 2 ^ u)`, zero Galoisness of `F`,
zero linear disjointness; holds for every integer `p` coprime to `Q`). -/
lemma intrinsic_residueDeg_dvd {q₀ Q p t u s : ℕ}
    (h4 : 4 ∣ q₀) (hq₀Q : q₀ ∣ Q) (h2s : 2 ^ s ∣ Q) (hcop : p.Coprime Q)
    (hu : 2 ≤ u) (hus : 2 * u - 1 ≤ s) (ht_odd : Odd t)
    (ho_odd : Odd (orderOf (-(ZMod.unitOfCoprime p (hcop.coprime_dvd_right hq₀Q)))))
    (hp_ne_one : (p : ZMod (2 ^ u)) ≠ 1) (hp_ne_neg : (p : ZMod (2 ^ u)) ≠ -1) :
    let uQ := ZMod.unitOfCoprime p hcop
    let o₀ := orderOf (-(ZMod.unitOfCoprime p (hcop.coprime_dvd_right hq₀Q)))
    let h := Nat.lcm t o₀
    let D := Nat.lcm (2 * t) (orderOf uQ)
    2 * h ∣ D ∧ 2 ^ u ∣ orderOf uQ ∧ 2 ^ u ∣ D ∧ Even (D / h) := by
  intro uQ o₀ h D
  have hcop_q₀ : p.Coprime q₀ := hcop.coprime_dvd_right hq₀Q
  let uq₀ : (ZMod q₀)ˣ := ZMod.unitOfCoprime p hcop_q₀
  have huq₀_pow : uq₀ ^ o₀ = -1 := by
    have h1 : (-uq₀) ^ o₀ = 1 := pow_orderOf_eq_one (-uq₀)
    rw [neg_pow, ho_odd.neg_one_pow] at h1
    exact neg_eq_iff_eq_neg.1 (by simpa using h1)
  obtain ⟨-, -, hp3⟩ := odd_of_pow_eq_neg_one_zmod h4 hcop_q₀ huq₀_pow
  have hp_gt1 : 1 < p := by
    by_contra hle
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact absurd hp3 (by decide)
    · exact hp_ne_one (by simp)
  have hp_odd : Odd p := by
    have h_not2 : ¬2 ∣ p := fun h2 ↦ by
      have hp4 : p.Coprime 4 := hcop_q₀.coprime_dvd_right h4
      have := Nat.dvd_gcd h2 (by norm_num : 2 ∣ 4)
      rw [hp4] at this; norm_num at this
    exact Nat.odd_iff.2 (by omega)
  have h_oQ_even : 2 ∣ orderOf uQ := by
    have h4Q : 4 ∣ Q := h4.trans hq₀Q
    have h1 : ((p : ZMod 4)) ^ orderOf uQ = 1 := by
      have h_ord : (uQ ^ orderOf uQ).val = (1 : ZMod Q) := by
        rw [pow_orderOf_eq_one, Units.val_one]
      have hcast := congrArg (ZMod.castHom h4Q (ZMod 4)) h_ord
      rw [Units.val_pow_eq_pow_val, map_pow, map_one] at hcast
      simpa [uQ] using hcast
    rw [hp3] at h1
    rcases Nat.even_or_odd (orderOf uQ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      rw [hk, pow_add, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul, pow_one] at h1
      exact absurd h1 (by decide)
  have ho₀_dvd_oQ : o₀ ∣ orderOf uQ := by
    have huq₀_oQ : uq₀ ^ orderOf uQ = 1 := by
      have h_ord := pow_orderOf_eq_one uQ
      have hcast := congrArg (ZMod.unitsMap hq₀Q) h_ord
      have hmap : ZMod.unitsMap hq₀Q uQ = uq₀ := by ext; simp [uQ, uq₀, ZMod.unitsMap]
      rw [map_pow, map_one, hmap] at hcast
      exact hcast
    refine orderOf_dvd_iff_pow_eq_one.2 ?_
    obtain ⟨k, hk⟩ := h_oQ_even
    rw [neg_pow, hk, pow_mul, neg_one_sq, one_pow, one_mul, ← hk, huq₀_oQ]
  have h2o₀_dvd_oQ : 2 * o₀ ∣ orderOf uQ :=
    ((Nat.prime_two.coprime_iff_not_dvd.2 (Nat.not_even_iff_odd.2 ho_odd |> fun h ↦
      fun h2 ↦ h (even_iff_two_dvd.2 h2))).mul_dvd_of_dvd_of_dvd h_oQ_even ho₀_dvd_oQ)
  have h2h_dvd_D : 2 * h ∣ D := by
    have h_eq : 2 * h = Nat.lcm (2 * t) (2 * o₀) := (Nat.lcm_mul_left 2 t o₀).symm
    rw [h_eq]
    exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (h2o₀_dvd_oQ.trans (Nat.dvd_lcm_right _ _))
  have h2u_dvd_oQ : 2 ^ u ∣ orderOf uQ := by
    have hcop_2s : p.Coprime (2 ^ s) := hcop.coprime_dvd_right h2s
    let u2s : (ZMod (2 ^ s))ˣ := ZMod.unitOfCoprime p hcop_2s
    have h_o2s_dvd_oQ : orderOf u2s ∣ orderOf uQ := by
      refine orderOf_dvd_iff_pow_eq_one.2 ?_
      have h_ord := pow_orderOf_eq_one uQ
      have hcast := congrArg (ZMod.unitsMap h2s) h_ord
      have hmap : ZMod.unitsMap h2s uQ = u2s := by ext; simp [uQ, u2s, ZMod.unitsMap]
      rw [map_pow, map_one, hmap] at hcast
      exact hcast
    suffices h2u_dvd_o2s : 2 ^ u ∣ orderOf u2s from h2u_dvd_o2s.trans h_o2s_dvd_oQ
    have hcard : Fintype.card (ZMod (2 ^ s))ˣ = 2 ^ (s - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (hcard ▸ orderOf_dvd_card (x := u2s))
    by_contra h_ndvd
    have hj_lt : j < u := by
      by_contra hge
      exact h_ndvd (hj ▸ pow_dvd_pow 2 (not_lt.1 hge))
    have h_pow_one : u2s ^ (2 ^ (u - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 (hj ▸ pow_dvd_pow 2 (by omega))
    have h_dvd_2s : 2 ^ s ∣ p ^ (2 ^ (u - 1)) - 1 := by
      have hval : (p : ZMod (2 ^ s)) ^ (2 ^ (u - 1)) = 1 := by
        simpa [u2s] using congrArg Units.val h_pow_one
      have hmod : p ^ (2 ^ (u - 1)) ≡ 1 [MOD 2 ^ s] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [Nat.cast_pow] using hval)
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp_gt1.le)).1 hmod.symm
    have h_not_dvd_sq : ¬2 ^ (u + 1) ∣ p ^ 2 - 1 := by
      intro hdvd
      have h_fact : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        zify [hp_gt1.le, Nat.one_le_pow 2 p hp_gt1.le]; ring
      rw [h_fact] at hdvd
      have hne_sub : p - 1 ≠ 0 := by omega
      have hne_add : p + 1 ≠ 0 := by omega
      have hsum : u + 1 ≤ (p - 1).factorization 2 + (p + 1).factorization 2 := by
        have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hne_sub hne_add)).1 hdvd
        rwa [Nat.factorization_mul hne_sub hne_add, Finsupp.add_apply] at h1
      have h_one_le : (p - 1).factorization 2 ≤ 1 ∨ (p + 1).factorization 2 ≤ 1 := by
        by_contra h_both
        push Not at h_both
        have h4_sub : 4 ∣ p - 1 := (pow_dvd_pow 2 h_both.1).trans (Nat.ordProj_dvd _ 2)
        have h4_add : 4 ∣ p + 1 := (pow_dvd_pow 2 h_both.2).trans (Nat.ordProj_dvd _ 2)
        have h4_two : 4 ∣ 2 := by
          have hdiff : (p + 1) - (p - 1) = 2 := by omega
          rw [← hdiff]
          exact Nat.dvd_sub h4_add h4_sub
        norm_num at h4_two
      rcases h_one_le with h1 | h1
      · have h_add : 2 ^ u ∣ p + 1 :=
          (pow_dvd_pow 2 (by omega : u ≤ (p + 1).factorization 2)).trans (Nat.ordProj_dvd _ 2)
        have h0 : ((p + 1 : ℕ) : ZMod (2 ^ u)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h_add
        exact hp_ne_neg (eq_neg_of_add_eq_zero_left (by simpa using h0))
      · have h_sub : 2 ^ u ∣ p - 1 :=
          (pow_dvd_pow 2 (by omega : u ≤ (p - 1).factorization 2)).trans (Nat.ordProj_dvd _ 2)
        have hmod : p ≡ 1 [MOD 2 ^ u] := ((Nat.modEq_iff_dvd' hp_gt1.le).2 h_sub).symm
        exact hp_ne_one (by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod)
    have h_step (m : ℕ) (hm : 4 ∣ m - 1) (hm1 : 1 < m) :
        (m ^ 2 - 1).factorization 2 = (m - 1).factorization 2 + 1 := by
      have h_fact : m ^ 2 - 1 = (m - 1) * (m + 1) := by
        zify [hm1.le, Nat.one_le_pow 2 m hm1.le]; ring
      have h_val_add : (m + 1).factorization 2 = 1 := by
        have h2_add : 2 ∣ m + 1 := by omega
        have h4_not : ¬4 ∣ m + 1 := by omega
        have h1 : 1 ≤ (m + 1).factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd (by omega) h2_add
        have h2 : ¬2 ≤ (m + 1).factorization 2 := fun hle ↦
          h4_not ((pow_dvd_pow 2 hle).trans (Nat.ordProj_dvd _ 2))
        omega
      rw [h_fact, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, h_val_add]
    have h_pow_val : ∀ k : ℕ,
        (p ^ (2 ^ (k + 1)) - 1).factorization 2 = (p ^ 2 - 1).factorization 2 + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hm_gt1 : 1 < p ^ (2 ^ (k + 1)) := one_lt_pow₀ hp_gt1 (by positivity)
        have h4_sq : 4 ∣ p ^ 2 - 1 := by
          obtain ⟨r, rfl⟩ := hp_odd
          refine ⟨r * (r + 1), ?_⟩
          have : (2 * r + 1) ^ 2 = 4 * (r * (r + 1)) + 1 := by ring
          omega
        have h4_m : 4 ∣ p ^ (2 ^ (k + 1)) - 1 := by
          have h_sub : p ^ 2 - 1 ∣ (p ^ 2) ^ (2 ^ k) - 1 := by
            have h_int : ((p ^ 2 : ℤ) - 1) ∣ (p ^ 2 : ℤ) ^ (2 ^ k) - 1 := by
              simpa using sub_dvd_pow_sub_pow (p ^ 2 : ℤ) 1 (2 ^ k)
            have h1_le : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_gt1.le
            have h2_le : 1 ≤ (p ^ 2) ^ (2 ^ k) := Nat.one_le_pow (2 ^ k) (p ^ 2) h1_le
            exact Int.ofNat_dvd.1 (by
              simpa [Nat.cast_sub h1_le, Nat.cast_sub h2_le, Nat.cast_pow] using h_int)
          rw [← pow_mul, ← _root_.pow_succ'] at h_sub
          exact h4_sq.trans h_sub
        have h_eq : p ^ (2 ^ (k + 2)) = (p ^ (2 ^ (k + 1))) ^ 2 := by
          rw [← pow_mul, ← _root_.pow_succ]
        rw [h_eq, h_step _ h4_m hm_gt1, ih]
        omega
    have h_v_sq : (p ^ 2 - 1).factorization 2 ≤ u := by
      by_contra hgt
      exact h_not_dvd_sq ((pow_dvd_pow 2 (by omega)).trans (Nat.ordProj_dvd _ 2))
    have h_v_pow : (p ^ (2 ^ (u - 1)) - 1).factorization 2 ≤ 2 * u - 2 := by
      have hu_eq : u - 1 = (u - 2) + 1 := by omega
      rw [hu_eq, h_pow_val (u - 2)]
      omega
    have h_s_le : s ≤ (p ^ (2 ^ (u - 1)) - 1).factorization 2 := by
      have hne : p ^ (2 ^ (u - 1)) - 1 ≠ 0 := by
        have : 1 < p ^ (2 ^ (u - 1)) := one_lt_pow₀ hp_gt1 (by positivity)
        omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).1 h_dvd_2s
    omega
  refine ⟨h2h_dvd_D, h2u_dvd_oQ, h2u_dvd_oQ.trans (Nat.dvd_lcm_right _ _), ?_⟩
  obtain ⟨k, hk⟩ := h2h_dvd_D
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ht_odd.pos.ne' ho_odd.pos.ne')
  have hdiv : D / h = 2 * k := by
    rw [hk, mul_comm 2 h, mul_assoc, Nat.mul_div_cancel_left (2 * k) hh_pos]
  exact ⟨k, by omega⟩

/-- **R11 §3 eq. (5): light-weight `B`-exclusion for every intrinsic CM host `F = k(√−δ)`.**
Assuming `4 ∣ q₀`, `p.Coprime q₀`, `Odd t`, `Odd o₀`, no embedding `σ` with `coord_{q₀}(σ) = -1`
and `row(σ) = i₀` can equal `g^e τ` or `c ∘ g^e τ` for any `τ` with `coord_{q₀}(τ) = 1` and
`row(τ) = i₀` (so no `B`-place induces `l` or `star l`). -/
lemma intrinsic_not_in_orbit_of_coord_neg_one {q₀ p t : ℕ}
    (h4 : 4 ∣ q₀) (hcop : p.Coprime q₀) (ht_odd : Odd t)
    (ho_odd : Odd (orderOf (-(ZMod.unitOfCoprime p hcop)))) :
    let u := ZMod.unitOfCoprime p hcop
    (∀ e : ℕ, 2 * t ∣ e → u ^ e ≠ -1) ∧
    (∀ e : ℕ, t ∣ e → Odd (e / t) → -(u ^ e) ≠ -1) := by
  intro u
  have hu_pow : u ^ orderOf (-u) = -1 := by
    have h1 : (-u) ^ orderOf (-u) = 1 := pow_orderOf_eq_one (-u)
    rw [neg_pow, ho_odd.neg_one_pow] at h1
    exact neg_eq_iff_eq_neg.1 (by simpa using h1)
  obtain ⟨-, -, hp3⟩ := odd_of_pow_eq_neg_one_zmod h4 hcop hu_pow
  constructor
  · intro e h2t he_neg
    obtain ⟨he_odd, -, -⟩ := odd_of_pow_eq_neg_one_zmod h4 hcop he_neg
    exact (Nat.not_even_iff_odd.2 he_odd) (even_iff_two_dvd.2 ((dvd_mul_right 2 t).trans h2t))
  · intro e ht_dvd h_odd_q hneg
    have hu_one : u ^ e = 1 := neg_inj.1 hneg
    have he_odd : Odd e := (Nat.mul_div_cancel' ht_dvd) ▸ ht_odd.mul h_odd_q
    have h4_one : ((p : ZMod 4)) ^ e = 1 := by
      have h1 := congrArg (fun x : (ZMod q₀)ˣ ↦ ZMod.castHom h4 (ZMod 4) x.val) hu_one
      simpa [u, map_pow, map_one] using h1
    obtain ⟨k, rfl⟩ := he_odd
    rw [hp3, pow_add, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul, pow_one] at h4_one
    exact absurd h4_one (by decide)

/-- For an exceptional prime `p`, `p` is coprime to `P.q₁ D.towerExp`. -/
lemma IsExceptional.coprime_q₁ [PadicPlace p] (h : D.IsExceptional p) :
    p.Coprime (P.q₁ D.towerExp) :=
  hq.out.coprime_iff_not_dvd.2 <|
    P.not_dvd_q₁_of_quadChar_ne_one hq.out
      ((mem_finPlacesAbove_iff hq.out).2 (natCast_mem_primeBelow P.basePlace))
      (by rw [h.quadChar_eq_neg_one]; norm_num)

/-- An exceptional prime does not split completely in the intrinsic CM host `P.F = kBase(√−δ)`. -/
lemma IsExceptional.not_splitsCompletely [PadicPlace p] (h : D.IsExceptional p) :
    ¬SplitsCompletely P.F p := fun hspl ↦ by
  have h1 := P.quadChar_eq_one_of_splitsCompletely hq.out hspl
    ((mem_finPlacesAbove_iff hq.out).2 (natCast_mem_primeBelow P.basePlace))
  rw [h.quadChar_eq_neg_one] at h1
  norm_num at h1

/-- For an exceptional prime `p`, `p` does not divide `NumberField.discr kBase`. -/
lemma IsExceptional.not_dvd_discr [PadicPlace p] (h : D.IsExceptional p) :
    ¬(p : ℤ) ∣ NumberField.discr kBase := fun hdvd ↦ by
  have hp_q₁ : p ∣ P.q₁ D.towerExp :=
    ((prime_dvd_discrRad_iff kBase hq.out).2 hdvd).trans
      (P.discrRad_dvd_q₀.trans (P.q₀.dvd_mul_right _))
  exact hq.out.not_dvd_one (h.coprime_q₁.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_q₁)

/-- For an exceptional prime `p`, `p` does not divide `P.q₁ D.towerExp * P.d`. -/
lemma IsExceptional.not_dvd_q₁_mul_d [PadicPlace p] (h : D.IsExceptional p) :
    ¬p ∣ P.q₁ D.towerExp * P.d :=
  hq.out.not_dvd_mul (hq.out.coprime_iff_not_dvd.1 h.coprime_q₁) fun hdvd ↦
    h.ne_d ((Nat.prime_dvd_prime_iff_eq hq.out P.d_prime).1 hdvd)

private lemma _root_.New.orderOf_neg_eq_of_four_dvd {R : Type*} [Ring R] {u : Rˣ}
    (h4 : 4 ∣ orderOf u) : orderOf (-u) = orderOf u := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine orderOf_dvd_iff_pow_eq_one.2 ?_
    obtain ⟨k, hk⟩ := (by norm_num : 2 ∣ 4).trans h4
    rw [neg_pow, hk, pow_mul, neg_one_sq, one_pow, one_mul, ← hk, pow_orderOf_eq_one]
  · refine orderOf_dvd_iff_pow_eq_one.2 ?_
    have h_sq : u ^ (2 * orderOf (-u)) = 1 := by
      rw [pow_mul, ← neg_sq u, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    obtain ⟨k, hk⟩ := h4.trans (orderOf_dvd_iff_pow_eq_one.2 h_sq)
    have h2 : 2 ∣ orderOf (-u) := ⟨k, by omega⟩
    obtain ⟨m, hm⟩ := h2
    have h1 := pow_orderOf_eq_one (-u)
    rwa [neg_pow, hm, pow_mul, neg_one_sq, one_pow, one_mul, ← hm] at h1

/-- For an exceptional prime `p`, the power of two `D.m` divides the order of `-p` in `ZMod D.q₁`,
and hence divides `D.aOrbitLength p = lcm(f(𝔮_ι), ord_{q₁}(-p))`. Wired directly through
`intrinsic_residueDeg_dvd`. -/
lemma IsExceptional.m_dvd_aOrbitLength [PadicPlace p] (h : D.IsExceptional p) :
    D.m ∣ D.aOrbitLength p := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  have hu : 2 ≤ e + 1 := by
    have h10 : 10000 ≤ 2 ^ (e + 1) := hm ▸ D.ten_thousand_le_m
    by_contra hlt
    have he0 : e = 0 := by omega
    rw [he0] at h10; norm_num at h10
  have h4 : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_18480
  have hq₀Q : P.q₀ ∣ D.q₁ := P.q₀.dvd_mul_right _
  have hcop : p.Coprime D.q₁ := h.coprime_q₁
  have hcop_q₀ : p.Coprime P.q₀ := hcop.coprime_dvd_right hq₀Q
  have ho_odd : Odd (orderOf (-(ZMod.unitOfCoprime p hcop_q₀))) := by
    have h_eq : orderOf (-(ZMod.unitOfCoprime p hcop_q₀)) = D.o₀ p := by
      rw [o₀, ← orderOf_units]; congr 1
    rw [h_eq]; exact h.odd_o₀
  have hp_ne_one : (p : ZMod (2 ^ (e + 1))) ≠ 1 := fun h1 ↦ by
    have hmod : p ≡ 1 [MOD 2 ^ (e + 1)] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h1)
    exact h.not_isPlusMinusOneModLifts (.inl (hm ▸ (Nat.modEq_iff_dvd' hq.out.one_le).1 hmod.symm))
  have hp_ne_neg : (p : ZMod (2 ^ (e + 1))) ≠ -1 := fun hneg ↦ by
    have h0 : ((p + 1 : ℕ) : ZMod (2 ^ (e + 1))) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hneg, neg_add_cancel]
    exact h.not_isPlusMinusOneModLifts (.inr (hm ▸ (ZMod.natCast_eq_zero_iff _ _).1 h0))
  have h2u_dvd_oQ : 2 ^ (e + 1) ∣ orderOf (ZMod.unitOfCoprime p hcop) :=
    (intrinsic_residueDeg_dvd h4 hq₀Q two_pow_dvd_q₁ hcop hu (by omega) odd_one ho_odd
      hp_ne_one hp_ne_neg).2.1
  let uQ : (ZMod D.q₁)ˣ := ZMod.unitOfCoprime p hcop
  have h_ord_eq : orderOf (-uQ) = orderOf uQ :=
    New.orderOf_neg_eq_of_four_dvd ((pow_dvd_pow 2 hu).trans h2u_dvd_oQ)
  have h_ord_val : orderOf (-(p : ZMod D.q₁)) = orderOf (-uQ) := by
    rw [← orderOf_units]; congr 1
  have h_m : D.m ∣ orderOf (-(p : ZMod D.q₁)) := by
    rw [hm, h_ord_val, h_ord_eq]
    exact h2u_dvd_oQ
  exact h_m.trans (Nat.dvd_lcm_right _ _)

/-- For any prime `p` and `p`-adic place `ιₚ`, `D.firstReturnStep p` divides `D.aOrbitLength p`. -/
lemma firstReturnStep_dvd_aOrbitLength [PadicPlace p] :
    D.firstReturnStep p ∣ D.aOrbitLength p := by
  have h_o₀ : D.o₀ p ∣ orderOf (-(p : ZMod D.q₁)) := by
    let f : ZMod D.q₁ →* ZMod P.q₀ :=
      (ZMod.castHom (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (ZMod P.q₀)).toMonoidHom
    simpa [o₀, f] using orderOf_map_dvd f (-(p : ZMod D.q₁))
  exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (h_o₀.trans (Nat.dvd_lcm_right _ _))

/-- For an exceptional prime `p`, `0 < D.aOrbitLength p`. -/
lemma IsExceptional.aOrbitLength_pos [PadicPlace p] (h : D.IsExceptional p) :
    0 < D.aOrbitLength p := by
  have hu : IsUnit (-(p : ZMod D.q₁)) :=
    ((ZMod.isUnit_iff_coprime p D.q₁).2 h.coprime_q₁).neg
  have h_ord_pos : 0 < orderOf (-(p : ZMod D.q₁)) := by
    rw [← hu.unit_spec, orderOf_units]
    exact orderOf_pos hu.unit
  have hf_pos : 0 < D.baseInertiaDeg p := (primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg_pos ℤ
  exact Nat.lcm_pos hf_pos h_ord_pos

/-- For an exceptional prime `p`, no prime `w` of `E` above `p` is equal to its complex
conjugate. Wired directly through `pow_ne_neg_one_of_ne_neg_one_two_pow`. -/
lemma IsExceptional.star_ne [PadicPlace p] (h : D.IsExceptional p) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    star w ≠ w := by
  intro h_eq
  have h_neg : (p : ZMod (2 ^ (D.towerExp + 1))) = -1 := natCast_eq_neg_one_of_star_eq hw h_eq
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  have hu : 2 ≤ e + 1 := by
    have h10 : 10000 ≤ 2 ^ (e + 1) := hm ▸ D.ten_thousand_le_m
    by_contra hlt
    have he0 : e = 0 := by omega
    rw [he0] at h10; norm_num at h10
  have h2u : 2 ^ (e + 1) ∣ 2 ^ (D.towerExp + 1) := pow_dvd_pow 2 (by omega)
  have hcop : p.Coprime (2 ^ (D.towerExp + 1)) := h.coprime_q₁.coprime_dvd_right two_pow_dvd_q₁
  have hp_ne_neg : (p : ZMod (2 ^ (e + 1))) ≠ -1 := fun hneg ↦ by
    have h0 : ((p + 1 : ℕ) : ZMod (2 ^ (e + 1))) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hneg, neg_add_cancel]
    exact h.not_isPlusMinusOneModLifts (.inr (hm ▸ (ZMod.natCast_eq_zero_iff _ _).1 h0))
  exact pow_ne_neg_one_of_ne_neg_one_two_pow (e := 1) hu h2u hcop hp_ne_neg
    (Units.ext (by simpa [pow_one] using h_neg))

/-- A non-split prime `p < x₁` divides neither `D.M` (the product of the two level primes
`D.levelPrime i`) nor `D.M * D.N`, and differs from `N`: the prime factors of `D.M * D.N` are at
least `x₁`. -/
lemma IsSmallNonsplit.not_dvd_M_mul_N (h : D.IsSmallNonsplit p) :
    ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N := by
  have hN : D.x₁ ≤ D.N := D.le_of_hasLogBound
  have hg (i : Fin 2) : D.x₁ ≤ D.levelPrime i := D.le_of_hasLogBound
  have h_ne : p ≠ D.levelPrime 0 ∧ p ≠ D.levelPrime 1 ∧ p ≠ D.N := by grind [h.1]
  grind [M, hq.out, levelPrime_prime, N_prime, Nat.Prime.dvd_mul, Nat.prime_dvd_prime_iff_eq]

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

/-- The prime induced by an infinite place lies above `p`. -/
lemma p_mem_inducedPlace (σ : D.Φ) : ↑p ∈ (D.inducedPlace σ).asIdeal := natCast_mem_placeOfEmb _

/-- For an arbitrary CM field `E`, if two infinite places `σ, σ'` satisfy
`‖ιₚ (Φ σ α) ^ p ^ e - ιₚ (conj (Φ σ' α))‖ < 1` for every `α ∈ 𝓞 E`, then `σ'` induces the complex
conjugate of the prime above `p` induced by `σ`. -/
lemma placeOfEmb_eq_star_of_norm_pow_sub_conj_lt_one {E : Type} [Field E] [CMType E] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] {e : ℕ} {σ σ' : InfinitePlace E}
    (h_cong : ∀ α : 𝓞 E, ‖ιₚ (Φ σ α) ^ p ^ e - ιₚ (conj (Φ σ' α))‖ < 1) :
    placeOfEmb (ιₚ.comp (Φ σ')) = star (placeOfEmb (ιₚ.comp (Φ σ))) := by
  have h_ideal : (placeOfEmb (ιₚ.comp (Φ σ))).asIdeal =
      (star (placeOfEmb (ιₚ.comp (Φ σ')))).asIdeal := by
    ext α
    have h_conj_eq : ‖ιₚ (conj (Φ σ' α))‖ = ‖ιₚ (Φ σ' (star α))‖ := by
      rw [map_star_complex]
      rfl
    have h_pow_lt : ‖ιₚ (Φ σ α)‖ < 1 ↔ ‖ιₚ (Φ σ α) ^ p ^ e‖ < 1 := by
      rw [norm_pow]
      exact ⟨fun h ↦ pow_lt_one₀ (norm_nonneg _) h (pow_ne_zero e hp.out.ne_zero),
        fun h ↦ lt_of_pow_lt_pow_left₀ (p ^ e) zero_le_one (by simpa using h)⟩
    have h_iff : ‖ιₚ (Φ σ α) ^ p ^ e‖ < 1 ↔ ‖ιₚ (conj (Φ σ' α))‖ < 1 := by
      constructor <;> intro h
      · have : ιₚ (conj (Φ σ' α)) =
            ιₚ (Φ σ α) ^ p ^ e + -(ιₚ (Φ σ α) ^ p ^ e - ιₚ (conj (Φ σ' α))) := by ring
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt h (by rw [norm_neg]; exact h_cong α))
      · have : ιₚ (Φ σ α) ^ p ^ e =
            (ιₚ (Φ σ α) ^ p ^ e - ιₚ (conj (Φ σ' α))) + ιₚ (conj (Φ σ' α)) := by ring
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h_cong α) h)
    rw [mem_star_place, mem_placeOfEmb, mem_placeOfEmb]
    simpa [RingHom.comp_apply, h_conj_eq] using h_pow_lt.trans h_iff
  have h_eq : placeOfEmb (ιₚ.comp (Φ σ)) = star (placeOfEmb (ιₚ.comp (Φ σ'))) :=
    IsDedekindDomain.HeightOneSpectrum.ext h_ideal
  simpa [star_star] using congrArg star h_eq.symm

/-- In any ultrametric normed commutative ring, `‖a ^ n - b ^ n‖ ≤ ‖a - b‖` for every `n : ℕ`
whenever `‖a‖ ≤ 1` and `‖b‖ ≤ 1`. -/
lemma _root_.New.norm_pow_sub_pow_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {a b : R} (n : ℕ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · have h_eq : a ^ (n + 2) - b ^ (n + 2) =
          a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
      have hb_pow : ‖b ^ (n + 1)‖ ≤ 1 :=
        (norm_pow_le' b n.succ_pos).trans (pow_le_one₀ (norm_nonneg b) hb)
      rw [h_eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · calc ‖a * (a ^ (n + 1) - b ^ (n + 1))‖
            ≤ ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ := norm_mul_le _ _
          _ ≤ 1 * ‖a - b‖ := mul_le_mul ha ih (norm_nonneg _) zero_le_one
          _ = ‖a - b‖ := one_mul _
      · calc ‖(a - b) * b ^ (n + 1)‖
            ≤ ‖a - b‖ * ‖b ^ (n + 1)‖ := norm_mul_le _ _
          _ ≤ ‖a - b‖ * 1 := mul_le_mul_of_nonneg_left hb_pow (norm_nonneg _)
          _ = ‖a - b‖ := mul_one _

/-- The Frobenius row action `frobPlace kBase e` preserves the underlying prime `primeBelow` of
`kBase` above `p` (zero ramification hypothesis). -/
lemma _root_.New.primeBelow_frobPlace {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (e : ℕ) (ς : InfinitePlace kBase) :
    primeBelow (frobPlace kBase e ς) (p := p) = primeBelow ς := by
  ext x
  rw [primeBelow_eq_placeOfEmb, primeBelow_eq_placeOfEmb, mem_placeOfEmb, mem_placeOfEmb]
  change ‖ιₚ ((frobPlace kBase e ς).embedding (x : kBase))‖ < 1 ↔ ‖ιₚ (ς.embedding (x : kBase))‖ < 1
  let F := galoisClosureC kBase
  let y : 𝓞 F := ⟨toGaloisClosureC kBase ς.embedding (x : kBase),
    x.2.map (toGaloisClosureC kBase ς.embedding).toRingHom.toIntAlgHom⟩
  have hspec : ‖ιₚ ((frobPlace kBase e ς).embedding (x : kBase) -
      ς.embedding (x : kBase) ^ p ^ e)‖ < 1 := by
    have h := frobAtGal_pow_spec F e y
    have hφ : ((frobAtGal F ^ e) (y : F) : ℂ) = (frobPlace kBase e ς).embedding (x : kBase) := by
      rw [frobPlace_embedding]; rfl
    have hv : (y : ℂ) = ς.embedding (x : kBase) := rfl
    rwa [hφ, hv] at h
  have h_pow_iff : ‖ιₚ (ς.embedding (x : kBase)) ^ p ^ e‖ < 1 ↔
      ‖ιₚ (ς.embedding (x : kBase))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero e hp.out.ne_zero)
  rw [← h_pow_iff, map_sub, map_pow] at *
  constructor <;> intro h
  · have hsplit : ιₚ (ς.embedding (x : kBase)) ^ p ^ e =
        ιₚ ((frobPlace kBase e ς).embedding (x : kBase)) +
          -(ιₚ ((frobPlace kBase e ς).embedding (x : kBase)) -
            ιₚ (ς.embedding (x : kBase)) ^ p ^ e) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))
  · have hsplit : ιₚ ((frobPlace kBase e ς).embedding (x : kBase)) =
        (ιₚ ((frobPlace kBase e ς).embedding (x : kBase)) -
          ιₚ (ς.embedding (x : kBase)) ^ p ^ e) + ιₚ (ς.embedding (x : kBase)) ^ p ^ e := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec h)

/-- Two infinite places of `D.E` inducing the same or conjugate primes above `p` lie over the same
prime `primeBelow (P.placeRow D.towerExp ·)` of the totally real base field `kBase`. -/
lemma primeBelow_placeRow_eq_of_inducedPlace_eq_or_star {σ τ : D.Φ}
    (h : D.inducedPlace σ = D.inducedPlace τ ∨ D.inducedPlace σ = star (D.inducedPlace τ)) :
    primeBelow (P.placeRow D.towerExp σ) (p := p) = primeBelow (P.placeRow D.towerExp τ) := by
  have h_mem (v : D.Φ) (x : 𝓞 kBase) :
      x ∈ (primeBelow (P.placeRow D.towerExp v) (p := p)).asIdeal ↔
        algebraMap (𝓞 kBase) (𝓞 D.E) x ∈ (D.inducedPlace v).asIdeal := by
    rw [primeBelow_eq_placeOfEmb, mem_placeOfEmb, inducedPlace, mem_placeOfEmb]
    change ‖ιₚ ((P.placeRow D.towerExp v).embedding (x : kBase))‖ < 1 ↔
      ‖ιₚ (((Φ v).comp (algebraMap kBase D.E)) (x : kBase))‖ < 1
    rw [P.placeRow_embedding D.towerExp v]
  have h_star_k (x : 𝓞 kBase) :
      star (algebraMap (𝓞 kBase) (𝓞 D.E) x) = algebraMap (𝓞 kBase) (𝓞 D.E) x := by
    apply RingOfIntegers.ext
    rw [coe_star_ringOfIntegers]
    exact P.star_algebraMap_k (s := D.towerExp) (x : kBase)
  ext x
  rw [h_mem σ x, h_mem τ x]
  rcases h with h_eq | h_eq
  · rw [h_eq]
  · rw [h_eq, mem_star_place, h_star_k x]

/-- For `p.Coprime (P.q₁ D.towerExp)`, `P.partner D.towerExp p e` preserves the underlying prime
`primeBelow (P.placeRow D.towerExp σ)` of `kBase` above `p`. -/
lemma primeBelow_placeRow_partner (hcop : p.Coprime (P.q₁ D.towerExp)) (e : ℕ) (σ : D.Φ) :
    primeBelow (P.placeRow D.towerExp (P.partner D.towerExp p e σ)) (p := p) =
      primeBelow (P.placeRow D.towerExp σ) := by
  rw [P.placeRow_partner D.towerExp hcop e σ]
  exact New.primeBelow_frobPlace e (P.placeRow D.towerExp σ)

/-- **Pointwise intrinsic conjugate-partner place identity (zero `p ≠ P.d`, zero `Odd e`, zero
global `∀ σ`):** whenever `P.IsConjugatePartner D.towerExp p e τ` holds at a single `(τ, e)`, the
partner `P.partner D.towerExp p e τ` induces the complex conjugate prime `star (D.inducedPlace τ)`. -/
lemma inducedPlace_partner_of_isConjugatePartner {e : ℕ} (τ : D.Φ)
    (hcp : P.IsConjugatePartner D.towerExp p e τ) :
    D.inducedPlace (P.partner D.towerExp p e τ) = star (D.inducedPlace τ) := by
  have hpi_lt : ‖ιₚ (piPrime P.d p)‖ < 1 := norm_piPrime_lt_one P.d
  ext α
  rw [inducedPlace, inducedPlace, mem_star_place, mem_placeOfEmb, mem_placeOfEmb]
  have h_le : ‖ιₚ (Φ τ (star α)) ^ p ^ e - ιₚ (Φ (P.partner D.towerExp p e τ) α)‖ < 1 := by
    have h1 := Parameters.norm_pow_sub_conj_partner_le_of_isConjugatePartner hcp (star α)
    have h2 : conj (Φ (P.partner D.towerExp p e τ) ((star α : 𝓞 D.E) : D.E)) =
        Φ (P.partner D.towerExp p e τ) (α : D.E) := by
      rw [coe_star_ringOfIntegers, map_star_complex]; simp
    rw [h2] at h1
    exact h1.trans_lt hpi_lt
  have h_pow_iff : ‖ιₚ (Φ τ (star α)) ^ p ^ e‖ < 1 ↔ ‖ιₚ (Φ τ (star α))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero e hq.out.ne_zero)
  change ‖ιₚ (Φ (P.partner D.towerExp p e τ) α)‖ < 1 ↔ ‖ιₚ (Φ τ (star α))‖ < 1
  rw [← h_pow_iff]
  constructor <;> intro h
  · have h_add : ιₚ (Φ τ (star α)) ^ p ^ e =
        (ιₚ (Φ τ (star α)) ^ p ^ e - ιₚ (Φ (P.partner D.towerExp p e τ) α)) +
          ιₚ (Φ (P.partner D.towerExp p e τ) α) := by ring
    rw [h_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h_le h)
  · have h_add : ιₚ (Φ (P.partner D.towerExp p e τ) α) =
        ιₚ (Φ τ (star α)) ^ p ^ e +
          -(ιₚ (Φ τ (star α)) ^ p ^ e - ιₚ (Φ (P.partner D.towerExp p e τ) α)) := by ring
    rw [h_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))

/-- **Unconditional per-place partner conjugation (zero `p ≠ P.d`, zero global `hcp`):** whenever
the prime `𝔮_τ = primeBelow (P.placeRow D.towerExp τ)` of `kBase` is inert in `P.F = kBase(√−δ)`
and `e` is an odd multiple of `f(𝔮_τ)`, `P.partner D.towerExp p e τ` induces the conjugate prime
`star (D.inducedPlace τ)`. -/
lemma inducedPlace_partner_of_quadChar_eq_neg_one {e : ℕ} (τ : D.Φ)
    (hq_neg : P.quadChar (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal = -1)
    (hf_dvd : (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.inertiaDeg ℤ ∣ e)
    (h_odd : Odd (e / (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.inertiaDeg ℤ)) :
    D.inducedPlace (P.partner D.towerExp p e τ) = star (D.inducedPlace τ) :=
  D.inducedPlace_partner_of_isConjugatePartner τ
    (P.isConjugatePartner_of_quadChar_eq_neg_one hq_neg hf_dvd h_odd)

/-- **Per-place iterated first-return partner congruence (zero `p ≠ P.d`, zero global `hcp`):**
for any `τ : D.Φ` whose underlying prime `𝔮_τ = primeBelow (P.placeRow D.towerExp τ)` is inert in
`P.F = kBase(√−δ)`, let `t = f(𝔮_τ)`. Along iterates of `P.partner D.towerExp p t`, the row
`placeRow` is preserved, the induced place alternates between `w` and `star w`, and every
`x ∈ 𝓞 D.E` satisfies the `p^(i * t)`-Frobenius congruence modulo `piPrime P.d p`. -/
lemma inducedPlace_and_congr_iterate_partner_le (τ : D.Φ)
    (hq_neg : P.quadChar (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal = -1) :
    let t := (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.inertiaDeg ℤ
    ∀ i : ℕ,
      D.inducedPlace ((P.partner D.towerExp p t)^[i] τ) =
          (if Even i then D.inducedPlace τ else star (D.inducedPlace τ)) ∧
      ∀ x : 𝓞 D.E,
        ‖(if Even i then ιₚ (Φ ((P.partner D.towerExp p t)^[i] τ) x)
          else ιₚ (conj (Φ ((P.partner D.towerExp p t)^[i] τ) x))) -
          ιₚ (Φ τ x) ^ p ^ (i * t)‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  intro t
  have ht_pos : 0 < t := (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.inertiaDeg_pos ℤ
  have hcp_base : P.IsConjugatePartner D.towerExp p t τ :=
    P.isConjugatePartner_of_quadChar_eq_neg_one hq_neg dvd_rfl
      (by rw [Nat.div_self ht_pos]; exact odd_one)
  have hcop : p.Coprime (P.q₁ D.towerExp) := hq.out.coprime_iff_not_dvd.2 hcp_base.1
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase := hcp_base.2.1
  have h_row_iter (i : ℕ) :
      P.placeRow D.towerExp ((P.partner D.towerExp p t)^[i] τ) = P.placeRow D.towerExp τ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', P.placeRow_partner D.towerExp hcop t, ih]
      exact (frobPlace_eq_self_iff (P.placeRow D.towerExp τ) hp_discr t).2 dvd_rfl
  have hcp_iter (i : ℕ) :
      P.IsConjugatePartner D.towerExp p t ((P.partner D.towerExp p t)^[i] τ) :=
    P.isConjugatePartner_of_quadChar_eq_neg_one
      (by rw [h_row_iter i]; exact hq_neg)
      (by rw [h_row_iter i])
      (by rw [h_row_iter i]; change Odd (t / t); rw [Nat.div_self ht_pos]; exact odd_one)
  intro i
  induction i with
  | zero =>
    refine ⟨by simp, fun x ↦ by simp⟩
  | succ i ih =>
    obtain ⟨ih_place, ih_cong⟩ := ih
    rw [Function.iterate_succ_apply']
    set σ := (P.partner D.towerExp p t)^[i] τ
    have hcp_σ : P.IsConjugatePartner D.towerExp p t σ := hcp_iter i
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [D.inducedPlace_partner_of_isConjugatePartner σ hcp_σ, ih_place]
      by_cases hi : Even i
      · simp [hi, Nat.even_add_one]
      · simp [hi, Nat.even_add_one, star_star]
    · have h_norm_τ : ‖ιₚ (Φ τ x) ^ p ^ (i * t)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) x)
      have h_pow_eq : (ιₚ (Φ τ x) ^ p ^ (i * t)) ^ p ^ t = ιₚ (Φ τ x) ^ p ^ ((i + 1) * t) := by
        rw [← pow_mul, ← pow_add, add_mul, one_mul]
      by_cases hi : Even i
      · have hi1 : ¬Even (i + 1) := by simpa [Nat.even_add_one] using hi
        simp only [hi1, ite_false]
        have h1 : ‖ιₚ (conj (Φ (P.partner D.towerExp p t σ) x)) - ιₚ (Φ σ x) ^ p ^ t‖ ≤
            ‖ιₚ (piPrime P.d p)‖ := by
          rw [norm_sub_rev]
          exact norm_pow_sub_conj_partner_le_of_isConjugatePartner hcp_σ x
        have h2 : ‖ιₚ (Φ σ x) ^ p ^ t - ιₚ (Φ τ x) ^ p ^ ((i + 1) * t)‖ ≤
            ‖ιₚ (piPrime P.d p)‖ := by
          rw [← h_pow_eq]
          exact (New.norm_pow_sub_pow_le (p ^ t) (norm_ringOfIntegers_le (ιₚ.comp (Φ σ)) x)
            h_norm_τ).trans (by simpa [hi] using ih_cong x)
        have hsplit : ιₚ (conj (Φ (P.partner D.towerExp p t σ) x)) -
              ιₚ (Φ τ x) ^ p ^ ((i + 1) * t) =
            (ιₚ (conj (Φ (P.partner D.towerExp p t σ) x)) - ιₚ (Φ σ x) ^ p ^ t) +
            (ιₚ (Φ σ x) ^ p ^ t - ιₚ (Φ τ x) ^ p ^ ((i + 1) * t)) := by ring
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
      · have hi1 : Even (i + 1) := by simpa [Nat.even_add_one] using hi
        simp only [hi1, ite_true]
        have h1 : ‖ιₚ (Φ (P.partner D.towerExp p t σ) x) - ιₚ (conj (Φ σ x)) ^ p ^ t‖ ≤
            ‖ιₚ (piPrime P.d p)‖ := by
          rw [norm_sub_rev]
          have hle := norm_pow_sub_conj_partner_le_of_isConjugatePartner hcp_σ (star x)
          rw [coe_star_ringOfIntegers, map_star_complex, map_star_complex] at hle
          have h_star_conj : starRingEnd ℂ (starRingEnd ℂ (Φ (P.partner D.towerExp p t σ) x)) =
              Φ (P.partner D.towerExp p t σ) x := star_star _
          simpa [h_star_conj] using hle
        have h2 : ‖ιₚ (conj (Φ σ x)) ^ p ^ t - ιₚ (Φ τ x) ^ p ^ ((i + 1) * t)‖ ≤
            ‖ιₚ (piPrime P.d p)‖ := by
          rw [← h_pow_eq]
          have h_conj_le : ‖ιₚ (conj (Φ σ x))‖ ≤ 1 := by
            have := norm_ringOfIntegers_le (ιₚ.comp (Φ σ)) (star x)
            simpa [RingHom.comp_apply, map_star_complex] using this
          exact (New.norm_pow_sub_pow_le (p ^ t) h_conj_le h_norm_τ).trans
            (by simpa [hi] using ih_cong x)
        have hsplit : ιₚ (Φ (P.partner D.towerExp p t σ) x) - ιₚ (Φ τ x) ^ p ^ ((i + 1) * t) =
            (ιₚ (Φ (P.partner D.towerExp p t σ) x) - ιₚ (conj (Φ σ x)) ^ p ^ t) +
            (ιₚ (conj (Φ σ x)) ^ p ^ t - ιₚ (Φ τ x) ^ p ^ ((i + 1) * t)) := by ring
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- Every complex embedding of a CM field `E` is uniquely either `Φ τ` or `(Φ τ).comp (starRingEnd E)`
for `τ : InfinitePlace E`. -/
noncomputable def _root_.New.embEquivInfinitePlaceBool {E : Type} [Field E] [CMType E] :
    InfinitePlace E × Bool ≃ (E →+* ℂ) := by
  classical
  have h_ne (τ : InfinitePlace E) : Φ τ ≠ (Φ τ).comp (starRingEnd E) := fun h ↦ by
    have h_conj : ComplexEmbedding.conjugate (Φ τ) = (Φ τ).comp (starRingEnd E) :=
      RingHom.ext fun x ↦ by
        change starRingEnd ℂ (Φ τ x) = Φ τ (star x)
        rw [map_star_complex]; rfl
    have h_not_real : ¬(InfinitePlace.mk (Φ τ)).IsReal :=
      InfinitePlace.not_isReal_iff_isComplex.2 (by rw [mk_Φ]; exact IsTotallyComplex.isComplex τ)
    exact h_not_real (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 (h_conj.trans h.symm)))
  have h_mk_conj (τ : InfinitePlace E) : InfinitePlace.mk ((Φ τ).comp (starRingEnd E)) = τ :=
    (InfinitePlace.mk_eq_iff.2 (.inr (RingHom.ext fun x ↦ by
      change starRingEnd ℂ ((Φ τ) (star x)) = (Φ τ) x
      rw [map_star_complex]; exact star_star _))).trans (mk_Φ τ)
  have h_cases (σ : E →+* ℂ) :
      σ = Φ (InfinitePlace.mk σ) ∨ σ = (Φ (InfinitePlace.mk σ)).comp (starRingEnd E) := by
    rcases InfinitePlace.mk_eq_iff.1 (mk_Φ (InfinitePlace.mk σ)).symm with h | h
    · exact .inl h
    · refine .inr (RingHom.ext fun x ↦ ?_)
      have hx := RingHom.congr_fun h (star x)
      change starRingEnd ℂ (σ (star x)) = Φ (InfinitePlace.mk σ) (star x) at hx
      rw [map_star_complex, starRingEnd_apply, star_star] at hx
      exact hx
  exact
    { toFun p := if p.2 then Φ p.1 else (Φ p.1).comp (starRingEnd E)
      invFun σ := (InfinitePlace.mk σ, decide (σ = Φ (InfinitePlace.mk σ)))
      left_inv p := by
        rcases p with ⟨τ, b⟩
        cases b
        · change (InfinitePlace.mk ((Φ τ).comp (starRingEnd E)),
              decide ((Φ τ).comp (starRingEnd E) = Φ (InfinitePlace.mk ((Φ τ).comp (starRingEnd E))))) =
              (τ, false)
          rw [h_mk_conj, decide_eq_false (h_ne τ).symm]
        · change (InfinitePlace.mk (Φ τ), decide (Φ τ = Φ (InfinitePlace.mk (Φ τ)))) = (τ, true)
          rw [mk_Φ, decide_eq_true rfl]
      right_inv σ := by
        rcases h_cases σ with h | h
        · change (if decide (σ = Φ (InfinitePlace.mk σ)) = true then Φ (InfinitePlace.mk σ)
              else (Φ (InfinitePlace.mk σ)).comp (starRingEnd E)) = σ
          rw [decide_eq_true h, ite_eq_left rfl, ← h]
        · have h_not : σ ≠ Φ (InfinitePlace.mk σ) := fun h' ↦ h_ne _ (h'.symm.trans h)
          change (if decide (σ = Φ (InfinitePlace.mk σ)) = true then Φ (InfinitePlace.mk σ)
              else (Φ (InfinitePlace.mk σ)).comp (starRingEnd E)) = σ
          rw [decide_eq_false h_not, ite_eq_right Bool.false_ne_true, ← h] }

/-- For an arbitrary number field `E`, if `g : Equiv.Perm (E →+* ℂ)` satisfies the modulo-`1`
Frobenius congruence `‖ιₚ ((g σ) x) - ιₚ (σ x) ^ p‖ < 1` on `𝓞 E`, then every iterate `g^[i]`
preserves the induced prime `placeOfEmb (ιₚ.comp σ)` and satisfies the `p ^ i`-Frobenius
congruence. -/
lemma _root_.New.placeOfEmb_and_frob_congr_iterate {E : Type} [Field E] [NumberField E] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (g : Equiv.Perm (E →+* ℂ))
    (hg : ∀ (σ : E →+* ℂ) (x : 𝓞 E), ‖ιₚ ((g σ) x) - ιₚ (σ x) ^ p‖ < 1) (τ : E →+* ℂ) :
    ∀ i : ℕ,
      placeOfEmb (ιₚ.comp (g^[i] τ)) = placeOfEmb (ιₚ.comp τ) ∧
      ∀ x : 𝓞 E, ‖ιₚ ((g^[i] τ) x) - ιₚ (τ x) ^ p ^ i‖ < 1 := by
  have h_place_one (σ : E →+* ℂ) : placeOfEmb (ιₚ.comp (g σ)) = placeOfEmb (ιₚ.comp σ) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext x
    rw [mem_placeOfEmb, mem_placeOfEmb]
    have h_pow_lt : ‖ιₚ (σ x)‖ < 1 ↔ ‖ιₚ (σ x) ^ p‖ < 1 := by
      rw [norm_pow]
      exact ⟨fun h ↦ pow_lt_one₀ (norm_nonneg _) h hp.out.ne_zero,
        fun h ↦ lt_of_pow_lt_pow_left₀ p zero_le_one (by simpa using h)⟩
    refine (?_ : ‖ιₚ ((g σ) x)‖ < 1 ↔ ‖ιₚ (σ x) ^ p‖ < 1).trans h_pow_lt.symm
    constructor <;> intro h
    · have : ιₚ (σ x) ^ p = -(ιₚ ((g σ) x) - ιₚ (σ x) ^ p) + ιₚ ((g σ) x) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (by rw [norm_neg]; exact hg σ x) h)
    · have : ιₚ ((g σ) x) = (ιₚ ((g σ) x) - ιₚ (σ x) ^ p) + ιₚ (σ x) ^ p := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hg σ x) h)
  intro i
  induction i with
  | zero => exact ⟨rfl, fun x ↦ by simp⟩
  | succ i ih =>
    obtain ⟨ih_place, ih_cong⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(h_place_one _).trans ih_place, fun x ↦ ?_⟩
    set σ := g^[i] τ
    have h1 : ‖ιₚ ((g σ) x) - ιₚ (σ x) ^ p‖ < 1 := hg σ x
    have h2 : ‖ιₚ (σ x) ^ p - ιₚ (τ x) ^ p ^ (i + 1)‖ < 1 := by
      have h_pow_eq : (ιₚ (τ x) ^ p ^ i) ^ p = ιₚ (τ x) ^ p ^ (i + 1) := by
        rw [← pow_mul, pow_succ]
      rw [← h_pow_eq]
      have h_norm_τ : ‖ιₚ (τ x) ^ p ^ i‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le (ιₚ.comp τ) x)
      exact (New.norm_pow_sub_pow_le p (norm_ringOfIntegers_le (ιₚ.comp σ) x) h_norm_τ).trans_lt
        (ih_cong x)
    have hsplit : ιₚ ((g σ) x) - ιₚ (τ x) ^ p ^ (i + 1) =
        (ιₚ ((g σ) x) - ιₚ (σ x) ^ p) + (ιₚ (σ x) ^ p - ιₚ (τ x) ^ p ^ (i + 1)) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

/-- **General number-field unramified Frobenius orbit and residue-degree theorem (PR `#1258` §3):**
For an arbitrary number field `E`, an arbitrary prime `p`, a permutation `g : Equiv.Perm (E →+* ℂ)`
satisfying the modulo-`1` Frobenius congruence `‖ιₚ ((g σ) x) - ιₚ (σ x) ^ p‖ < 1` on `𝓞 E`, and
any embedding `τ : E →+* ℂ` whose induced prime `w = placeOfEmb (ιₚ.comp τ)` is unramified
(`w.asIdeal.ramificationIdx ℤ = 1`):
1. `w.q = p ^ Function.minimalPeriod g τ`, and
2. the embeddings `σ : E →+* ℂ` inducing `w` are precisely the `g`-orbit `{g^[i] τ | i : ℕ}`.
No CM type and no Galoisness of `E` or of any subfield is assumed. -/
theorem _root_.New.q_placeOfEmb_and_orbit_of_unramified_frob {E : Type} [Field E] [NumberField E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (g : Equiv.Perm (E →+* ℂ))
    (hg : ∀ (σ : E →+* ℂ) (x : 𝓞 E), ‖ιₚ ((g σ) x) - ιₚ (σ x) ^ p‖ < 1)
    (τ : E →+* ℂ) (h_unram : (placeOfEmb (ιₚ.comp τ)).asIdeal.ramificationIdx ℤ = 1) :
    (placeOfEmb (ιₚ.comp τ)).q = p ^ Function.minimalPeriod g τ ∧
    ∀ σ : E →+* ℂ, placeOfEmb (ιₚ.comp σ) = placeOfEmb (ιₚ.comp τ) ↔ ∃ i : ℕ, σ = g^[i] τ := by
  classical
  let _ : Fintype (E →+* ℂ) := Fintype.ofFinite (E →+* ℂ)
  set w : FinPlace E := placeOfEmb (ιₚ.comp τ)
  have hw_mem : (p : 𝓞 E) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have h_localDeg : w.localDeg = w.asIdeal.inertiaDeg ℤ := by
    simp only [FinPlace.localDeg, h_unram, one_mul]
  have h_wq : w.q = p ^ w.asIdeal.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hw_mem
  set d : ℕ := Function.minimalPeriod g τ
  have hd_pos : 0 < d := by
    have hper : Function.IsPeriodicPt g (orderOf g) τ := by
      change g^[orderOf g] τ = τ
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf g, orderOf_pos g, hper⟩
  have hd_fix : g^[d] τ = τ := Function.iterate_minimalPeriod
  have h_f_le_d : w.asIdeal.inertiaDeg ℤ ≤ d := by
    have h_frob_quot : ∀ a : 𝓞 E ⧸ w.asIdeal, a ^ (p ^ d) = a := by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have h_cong := (New.placeOfEmb_and_frob_congr_iterate g hg τ d).2 x
      rw [hd_fix] at h_cong
      rw [show w = placeOfEmb (ιₚ.comp τ) from rfl, mem_placeOfEmb]
      simpa [RingHom.comp_apply, map_sub, map_pow] using h_cong
    let _ : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let _ : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
    have h_card : Fintype.card (𝓞 E ⧸ w.asIdeal) = p ^ w.asIdeal.inertiaDeg ℤ := by
      rw [← Nat.card_eq_fintype_card, ← h_wq, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    obtain ⟨u, hu⟩ : ∃ u : (𝓞 E ⧸ w.asIdeal)ˣ,
        orderOf u = Fintype.card (𝓞 E ⧸ w.asIdeal)ˣ :=
      IsCyclic.exists_ofOrder_eq_natCard.imp fun u hu ↦ by rwa [Nat.card_eq_fintype_card] at hu
    have hu_ord : orderOf u = p ^ w.asIdeal.inertiaDeg ℤ - 1 := by
      rw [hu, Fintype.card_units, h_card]
    have hu_pow : u ^ (p ^ d - 1) = 1 := by
      apply Units.ext
      have h1 : (u : 𝓞 E ⧸ w.asIdeal) ^ (p ^ d) = u := h_frob_quot u
      have h_pos : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
      have h2 : (u : 𝓞 E ⧸ w.asIdeal) ^ (p ^ d - 1) * u = 1 * u := by
        rw [← pow_succ, Nat.sub_add_cancel h_pos, one_mul, h1]
      exact mul_right_cancel₀ u.ne_zero h2
    have h_dvd_sub : p ^ w.asIdeal.inertiaDeg ℤ - 1 ∣ p ^ d - 1 := by
      rw [← hu_ord]; exact orderOf_dvd_of_pow_eq_one hu_pow
    have h_le_sub : p ^ w.asIdeal.inertiaDeg ℤ - 1 ≤ p ^ d - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hd_pos.ne' hp.out.one_lt)) h_dvd_sub
    have h_le_pow : p ^ w.asIdeal.inertiaDeg ℤ ≤ p ^ d := by
      have h1 := Nat.one_le_pow (w.asIdeal.inertiaDeg ℤ) p hp.out.pos
      have h2 := Nat.one_le_pow d p hp.out.pos
      omega
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 h_le_pow
  let O : Finset (E →+* ℂ) := (Finset.range d).image fun i ↦ g^[i] τ
  let S : Finset (E →+* ℂ) := {σ : E →+* ℂ | placeOfEmb (ιₚ.comp σ) = w}
  have hO_card : #O = d := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      wlog hle : i ≤ j generalizing i j
      · exact (this hj hi hij.symm (le_of_not_ge hle)).symm
      have h_sub : g^[j - i] τ = τ := by
        apply g.injective.iterate i
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
        exact hij.symm
      have h_dvd : d ∣ j - i := Function.IsPeriodicPt.minimalPeriod_dvd h_sub
      have h_lt : j - i < d := lt_of_le_of_lt (Nat.sub_le j i) (mem_range.1 hj)
      have h_zero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd h_lt
      omega
  have hO_sub_S : O ⊆ S := by
    intro σ hσ
    obtain ⟨i, -, rfl⟩ := mem_image.1 hσ
    exact mem_filter.2 ⟨mem_univ _, (New.placeOfEmb_and_frob_congr_iterate g hg τ i).1⟩
  have hS_le_f : #S ≤ w.asIdeal.inertiaDeg ℤ := by
    rw [← h_localDeg, ← card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).2 hw_mem)]
    let L := galoisClosureC E
    let toPadic (e : E →+* ℂ) : E →ₐ[ℚ] PadicAlgCl p :=
      (padicEmbOfPlace L).comp (toGaloisClosureC E e)
    refine card_le_card_of_injOn toPadic (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h_eq ↦ ?_)
    · rw [Finset.mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h_alg (e : E →+* ℂ) :
          (algebraMap (PadicAlgCl p) ℂ_[p]).comp (toPadic e).toRingHom = ιₚ.comp e := by
        ext x
        exact algebraMap_padicEmbOfPlace L (toGaloisClosureC E e x)
      have h_place (e : E →+* ℂ) : placeOfEmb (toPadic e).toRingHom = placeOfEmb (ιₚ.comp e) := by
        ext x
        rw [mem_placeOfEmb, mem_placeOfEmb]
        change ‖toPadic e x‖ < 1 ↔ ‖ιₚ (e x)‖ < 1
        rw [← norm_algebraMap' ℂ_[p] (toPadic e x)]
        exact Eq.to_iff (congrArg (· < 1) (congrArg norm (RingHom.congr_fun (h_alg e) x)))
      rw [h_place]
      exact (mem_filter.1 hσ).2
    · have h_alg (e : E →+* ℂ) (x : E) :
          algebraMap (PadicAlgCl p) ℂ_[p] (toPadic e x) = ιₚ (e x) :=
        algebraMap_padicEmbOfPlace L (toGaloisClosureC E e x)
      ext x
      apply ιₚ.injective
      have hx := congrArg (fun f : E →ₐ[ℚ] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (f x)) h_eq
      simpa only [h_alg] using hx
  have hd_eq_f : d = w.asIdeal.inertiaDeg ℤ := le_antisymm (by linarith [card_le_card hO_sub_S]) h_f_le_d
  have hO_eq_S : O = S := Finset.eq_of_subset_of_card_le hO_sub_S (by omega)
  refine ⟨by rw [h_wq, hd_eq_f], fun σ ↦ ?_⟩
  constructor
  · intro hσ
    have h_mem : σ ∈ O := hO_eq_S ▸ mem_filter.2 ⟨mem_univ _, hσ⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 h_mem
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (New.placeOfEmb_and_frob_congr_iterate g hg τ i).1

/-- General-CM unramified alternating-`frobStep` orbit and residue-degree corollary: lifts an
alternating permutation `F : Equiv.Perm (InfinitePlace E)` with
`‖ιₚ (Φ σ x) ^ p - ιₚ (conj (Φ (F σ) x))‖ < 1` to `g : Equiv.Perm (E →+* ℂ)` and applies
`New.q_placeOfEmb_and_orbit_of_unramified_frob`. -/
theorem _root_.New.q_placeOfEmb_and_orbit_of_unramified_frobStep {E : Type} [Field E] [CMType E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (F : Equiv.Perm (InfinitePlace E))
    (hF : ∀ (σ : InfinitePlace E) (x : 𝓞 E), ‖ιₚ (Φ σ x) ^ p - ιₚ (conj (Φ (F σ) x))‖ < 1)
    (τ : InfinitePlace E)
    (h_unram : (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ = 1)
    (h_star : star (placeOfEmb (ιₚ.comp (Φ τ))) ≠ placeOfEmb (ιₚ.comp (Φ τ))) :
    (placeOfEmb (ιₚ.comp (Φ τ))).q = p ^ Function.minimalPeriod F τ ∧
    ∀ σ : InfinitePlace E,
      placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) ∨
        placeOfEmb (ιₚ.comp (Φ σ)) = star (placeOfEmb (ιₚ.comp (Φ τ))) ↔
          ∃ i : ℕ, σ = F^[i] τ := by
  let e := New.embEquivInfinitePlaceBool (E := E)
  let boolNot : Equiv.Perm Bool :=
    { toFun := (!·), invFun := (!·), left_inv := Bool.not_not, right_inv := Bool.not_not }
  let g_prod : Equiv.Perm (InfinitePlace E × Bool) := F.prodCongr boolNot
  let g : Equiv.Perm (E →+* ℂ) := e.symm.trans (g_prod.trans e)
  have hg_true (σ : InfinitePlace E) : g (Φ σ) = (Φ (F σ)).comp (starRingEnd E) := by
    change e (g_prod (e.symm (e (σ, true)))) = e (F σ, false)
    rw [e.symm_apply_apply]; rfl
  have hg_false (σ : InfinitePlace E) : g ((Φ σ).comp (starRingEnd E)) = Φ (F σ) := by
    change e (g_prod (e.symm (e (σ, false)))) = e (F σ, true)
    rw [e.symm_apply_apply]; rfl
  have hg_iter (i : ℕ) (σ : InfinitePlace E) :
      g^[i] (Φ σ) = if Even i then Φ (F^[i] σ) else (Φ (F^[i] σ)).comp (starRingEnd E) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      by_cases hi : Even i
      · simp [hi, Nat.even_add_one, hg_true]
      · simp [hi, Nat.even_add_one, hg_false]
  have hg_congr (σ : E →+* ℂ) (x : 𝓞 E) : ‖ιₚ ((g σ) x) - ιₚ (σ x) ^ p‖ < 1 := by
    obtain ⟨⟨v, b⟩, rfl⟩ := e.surjective σ
    cases b
    · change ‖ιₚ ((g ((Φ v).comp (starRingEnd E))) x) - ιₚ (((Φ v).comp (starRingEnd E)) x) ^ p‖ < 1
      rw [hg_false, norm_sub_rev, RingHom.comp_apply, starRingEnd_apply, map_star_complex]
      have h1 := hF v (star x)
      rw [coe_star_ringOfIntegers, map_star_complex, map_star_complex] at h1
      simpa only [starRingEnd_apply, star_star] using h1
    · change ‖ιₚ ((g (Φ v)) x) - ιₚ (Φ v x) ^ p‖ < 1
      rw [hg_true, norm_sub_rev, RingHom.comp_apply, starRingEnd_apply, map_star_complex]
      exact hF v x
  obtain ⟨hq_eq, h_orb⟩ := New.q_placeOfEmb_and_orbit_of_unramified_frob g hg_congr (Φ τ) h_unram
  have h_per_iff (i : ℕ) : g^[i] (Φ τ) = Φ τ ↔ F^[i] τ = τ := by
    rw [hg_iter]
    by_cases hi : Even i
    · simp only [hi, ite_true]
      exact ⟨fun h ↦ (mk_Φ (F^[i] τ)).symm.trans ((congrArg InfinitePlace.mk h).trans (mk_Φ τ)),
        fun h ↦ congrArg Φ h⟩
    · simp only [hi, ite_false]
      constructor
      · intro h_eq
        exfalso
        have h_pair := e.injective (show e (F^[i] τ, false) = e (τ, true) from h_eq)
        exact Bool.noConfusion (congrArg Prod.snd h_pair)
      · intro h_fix
        exfalso
        have h_pl := (New.placeOfEmb_and_frob_congr_iterate g hg_congr (Φ τ) i).1
        rw [hg_iter, ite_eq_right hi, h_fix, ← RingHom.comp_assoc, placeOfEmb_comp_star] at h_pl
        exact h_star h_pl
  have h_mp : Function.minimalPeriod g (Φ τ) = Function.minimalPeriod F τ := by
    have h_isPer : ∀ i, Function.IsPeriodicPt g i (Φ τ) ↔ Function.IsPeriodicPt F i τ := h_per_iff
    have h_mem : Φ τ ∈ Function.periodicPts g := by
      refine ⟨orderOf g, orderOf_pos g, ?_⟩
      change g^[orderOf g] (Φ τ) = Φ τ
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    have h_pos_g : 0 < Function.minimalPeriod g (Φ τ) :=
      Function.minimalPeriod_pos_of_mem_periodicPts h_mem
    have h_mem_F : τ ∈ Function.periodicPts F :=
      ⟨Function.minimalPeriod g (Φ τ), h_pos_g, (h_isPer _).1 Function.iterate_minimalPeriod⟩
    have h_pos_F : 0 < Function.minimalPeriod F τ :=
      Function.minimalPeriod_pos_of_mem_periodicPts h_mem_F
    refine le_antisymm ?_ ?_
    · exact Nat.le_of_dvd h_pos_F
        (Function.IsPeriodicPt.minimalPeriod_dvd ((h_isPer _).2 Function.iterate_minimalPeriod))
    · exact Nat.le_of_dvd h_pos_g
        (Function.IsPeriodicPt.minimalPeriod_dvd ((h_isPer _).1 Function.iterate_minimalPeriod))
  refine ⟨by rwa [h_mp] at hq_eq, fun σ ↦ ?_⟩
  constructor
  · rintro (h_eq | h_eq)
    · obtain ⟨i, hi⟩ := (h_orb (Φ σ)).1 h_eq
      rw [hg_iter] at hi
      by_cases he : Even i
      · simp only [he, ite_true] at hi
        exact ⟨i, (mk_Φ σ).symm.trans ((congrArg InfinitePlace.mk hi).trans (mk_Φ (F^[i] τ)))⟩
      · simp only [he, ite_false] at hi
        have h_pair := e.injective (show e (σ, true) = e (F^[i] τ, false) from hi)
        exact Bool.noConfusion (congrArg Prod.snd h_pair)
    · have h_conj : placeOfEmb (ιₚ.comp ((Φ σ).comp (starRingEnd E))) = placeOfEmb (ιₚ.comp (Φ τ)) := by
        rw [← RingHom.comp_assoc, placeOfEmb_comp_star, h_eq, star_star]
      obtain ⟨i, hi⟩ := (h_orb ((Φ σ).comp (starRingEnd E))).1 h_conj
      rw [hg_iter] at hi
      by_cases he : Even i
      · simp only [he, ite_true] at hi
        have h_pair := e.injective (show e (σ, false) = e (F^[i] τ, true) from hi)
        exact Bool.noConfusion (congrArg Prod.snd h_pair)
      · simp only [he, ite_false] at hi
        have h_pair := e.injective (show e (σ, false) = e (F^[i] τ, false) from hi)
        exact ⟨i, congrArg Prod.fst h_pair⟩
  · rintro ⟨i, rfl⟩
    have h_pl := (New.placeOfEmb_and_frob_congr_iterate g hg_congr (Φ τ) i).1
    rw [hg_iter] at h_pl
    by_cases he : Even i
    · simp only [he, ite_true] at h_pl
      exact .inl h_pl
    · simp only [he, ite_false] at h_pl
      rw [← RingHom.comp_assoc, placeOfEmb_comp_star] at h_pl
      exact .inr (by rw [← h_pl, star_star])

/-- **PR `#1258` §2 native half-orbit conjugation lemma:**
If commuting self-maps `gF, cF : α → α` satisfy `cF (cF x) = x`, `cF i₀ ≠ i₀`, and `t > 0` is
minimal with `gF^[t] i₀ = cF i₀`, then `gF^[e] i₀ = cF i₀` iff `t ∣ e` and `Odd (e / t)`. -/
lemma _root_.New.native_orbit_conj_iff {α : Type*} (gF cF : α → α)
    (h_comm : ∀ x, gF (cF x) = cF (gF x)) (h_invol : ∀ x, cF (cF x) = x)
    {i₀ : α} (h_ne : cF i₀ ≠ i₀) {t : ℕ} (ht_pos : 0 < t)
    (ht_hit : gF^[t] i₀ = cF i₀) (ht_min : ∀ k, 0 < k → k < t → gF^[k] i₀ ≠ cF i₀) (e : ℕ) :
    gF^[e] i₀ = cF i₀ ↔ t ∣ e ∧ Odd (e / t) := by
  have h_comm_iter (k : ℕ) (x : α) : gF^[k] (cF x) = cF (gF^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h_comm]
  have h_mul_t (q : ℕ) : gF^[t * q] i₀ = if Even q then i₀ else cF i₀ := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
      by_cases hq : Even q
      · simp [hq, Nat.even_add_one, ht_hit]
      · simp [hq, Nat.even_add_one, h_comm_iter, ht_hit, h_invol]
  constructor
  · intro he
    have h_div := (Nat.div_add_mod e t).symm
    set q := e / t
    set r := e % t
    have hr_lt : r < t := Nat.mod_lt e ht_pos
    have h_split : gF^[r] (gF^[t * q] i₀) = cF i₀ := by
      rw [← Function.iterate_add_apply, add_comm, ← h_div, he]
    rw [h_mul_t] at h_split
    by_cases hq : Even q
    · simp only [hq, ite_true] at h_split
      by_cases hr0 : r = 0
      · rw [hr0, Function.iterate_zero_apply] at h_split
        exact absurd h_split.symm h_ne
      · exact absurd h_split (ht_min r (Nat.pos_of_ne_zero hr0) hr_lt)
    · simp only [hq, ite_false] at h_split
      rw [h_comm_iter] at h_split
      have hr_fix : gF^[r] i₀ = i₀ := Function.Involutive.injective h_invol h_split
      have hr0 : r = 0 := by
        by_contra hr_ne
        have h_sub : gF^[t - r] i₀ = cF i₀ := by
          have : gF^[t - r] (gF^[r] i₀) = gF^[t] i₀ := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hr_lt.le]
          rwa [hr_fix, ht_hit] at this
        exact ht_min (t - r) (by omega) (by omega) h_sub
      exact ⟨Nat.dvd_of_mod_eq_zero hr0, Nat.not_even_iff_odd.1 hq⟩
  · rintro ⟨hdvd, hodd⟩
    rw [← Nat.mul_div_cancel' hdvd, h_mul_t, ite_eq_right (Nat.not_even_iff_odd.2 hodd)]

/-- **PR `#1258` §2 native orbit fixed-point lemma:**
Under the same hypotheses as `New.native_orbit_conj_iff`, `gF^[e] i₀ = i₀` iff `2 * t ∣ e`. -/
lemma _root_.New.native_orbit_fix_iff {α : Type*} (gF cF : α → α)
    (h_comm : ∀ x, gF (cF x) = cF (gF x)) (h_invol : ∀ x, cF (cF x) = x)
    {i₀ : α} (h_ne : cF i₀ ≠ i₀) {t : ℕ} (ht_pos : 0 < t)
    (ht_hit : gF^[t] i₀ = cF i₀) (ht_min : ∀ k, 0 < k → k < t → gF^[k] i₀ ≠ cF i₀) (e : ℕ) :
    gF^[e] i₀ = i₀ ↔ 2 * t ∣ e := by
  have h_comm_iter (k : ℕ) (x : α) : gF^[k] (cF x) = cF (gF^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h_comm]
  constructor
  · intro he
    have h_et : gF^[e + t] i₀ = cF i₀ := by
      rw [add_comm, Function.iterate_add_apply, he, ht_hit]
    obtain ⟨hdvd, hodd⟩ :=
      (New.native_orbit_conj_iff gF cF h_comm h_invol h_ne ht_pos ht_hit ht_min (e + t)).1 h_et
    obtain ⟨q, rfl⟩ := (Nat.dvd_add_left dvd_rfl).1 hdvd
    have hq_even : Even q := by
      have hdiv : (t * q + t) / t = q + 1 := by
        rw [← Nat.mul_add_one, Nat.mul_div_cancel_left _ ht_pos]
      rw [hdiv] at hodd
      exact Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 hodd)
    obtain ⟨k, rfl⟩ := hq_even
    exact ⟨k, by ring⟩
  · rintro ⟨k, rfl⟩
    have h_two_t : gF^[2 * t] i₀ = i₀ := by
      rw [two_mul, Function.iterate_add_apply, ht_hit, h_comm_iter, ht_hit, h_invol]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, h_two_t]

end MarkedPrimes

end New.Data

/-! ## PR `#1258` §§2–3 Native CM-Compositum Embedding Engine (`ERH.NativeCMCompositumData`) -/

namespace ERH

open New New.Data Finset Real Nat ComplexConjugate NumberField

/-- **Named native CM-compositum inputs for PR `#1258` §§2–3 (`determinant-next-obstacle.md`).**
Models an arbitrary CM compositum `E = F(μ_Q)` at an odd prime `p ∤ disc(F) Q` with induced CM type
`Φ`, arithmetic Frobenius `g` on complex embeddings `E →+* ℂ`, and restrictions to the native CM
subfield `F` and cyclotomic subfield `ℚ(μ_Q)`.

**NO linear disjointness of `F` and `ℚ(μ_Q)`, NO Galoisness of `F`, NO `P.K`, NO `chiK`, and NO
`Data P` are assumed:** ONLY joint-restriction injectivity `σ ↦ (resF σ, resCyc σ)`.
Together with `ERH.nativeCMCompositumData_of_quadChar`, this strictly supersedes the deleted
transitional record `New.Data.HasExceptionalOrbits` (which bundled the refuted global one-step
`P.frobStep`-orbit statements). -/
structure NativeCMCompositumData (E : Type) [Field E] [CMType E] (p : ℕ)
    [Fact p.Prime] [PadicPlace p] (q₀ Q u s : ℕ) [NeZero q₀] [NeZero Q] where
  /-- Complex embeddings of the native CM subfield `F` (e.g. `F →+* ℂ`). -/
  NativeEmb : Type
  /-- Native arithmetic Frobenius permutation on `NativeEmb`. -/
  gF : Equiv.Perm NativeEmb
  /-- Native complex conjugation involution on `NativeEmb`. -/
  cF : Equiv.Perm NativeEmb
  /-- `gF` and `cF` commute (complex conjugation is central in the CM normal closure). -/
  gF_comm_cF : ∀ x, gF (cF x) = cF (gF x)
  /-- `cF` is an involution. -/
  cF_invol : ∀ x, cF (cF x) = x
  /-- `cF` has no fixed points (`F` is totally complex). -/
  cF_ne : ∀ x, cF x ≠ x
  /-- Native CM type `Φ_F ⊆ NativeEmb` inducing the CM type `Φ` of `E`. -/
  nativeCMType : Set NativeEmb
  /-- Arithmetic Frobenius permutation on complex embeddings `E →+* ℂ`. -/
  g : Equiv.Perm (E →+* ℂ)
  /-- `g` commutes with complex conjugation on `E →+* ℂ`. -/
  g_conj : ∀ σ : E →+* ℂ, g (σ.comp (starRingEnd E)) = (g σ).comp (starRingEnd E)
  /-- Global Frobenius congruence `‖ιₚ ((g σ) x - σ x ^ p)‖ < 1` on `𝓞 E` (valid even when `p`
  ramifies at some place of `E` away from `A`, e.g. at `p = Norm(δ)` when `q_ι ≠ (δ)`). -/
  g_frob_lt_one : ∀ (σ : E →+* ℂ) (x : 𝓞 E), ‖ιₚ ((g σ) x - σ x ^ p)‖ < 1
  /-- Restriction of embeddings of `E` to the native subfield `F`. -/
  resF : (E →+* ℂ) → NativeEmb
  /-- `resF` is `g`-equivariant. -/
  resF_g : ∀ σ, resF (g σ) = gF (resF σ)
  /-- `resF` is conjugation-equivariant. -/
  resF_conj : ∀ σ, resF (σ.comp (starRingEnd E)) = cF (resF σ)
  /-- The CM type `Φ` of `E` is induced from `nativeCMType` on `F`. -/
  mem_range_Φ_iff : ∀ σ : E →+* ℂ, σ ∈ Set.range (Φ (E := E)) ↔ resF σ ∈ nativeCMType
  /-- Cyclotomic restriction `(E →+* ℂ) → (ZMod Q)ˣ` (action on `μ_Q`). -/
  resCyc : (E →+* ℂ) → (ZMod Q)ˣ
  /-- `p` is coprime to `Q`. -/
  hcop : p.Coprime Q
  /-- `g` multiplies the cyclotomic label by `p mod Q`. -/
  resCyc_g : ∀ σ, resCyc (g σ) = ZMod.unitOfCoprime p hcop * resCyc σ
  /-- Conjugation negates the cyclotomic label. -/
  resCyc_conj : ∀ σ, resCyc (σ.comp (starRingEnd E)) = -(resCyc σ)
  /-- **Joint-restriction injectivity** (NO linear disjointness assumed). -/
  joint_injective : Function.Injective fun σ : E →+* ℂ ↦ (resF σ, resCyc σ)
  /-- Modulus divisibilities `4 ∣ q₀ ∣ Q`, `2^s ∣ Q`, `2 ≤ u`, `2*u - 1 ≤ s`. -/
  h4 : 4 ∣ q₀
  hq₀Q : q₀ ∣ Q
  h2s : 2 ^ s ∣ Q
  hu : 2 ≤ u
  hus : 2 * u - 1 ≤ s
  /-- Non-congruence `p ≢ ±1 (mod 2^u)`. -/
  hp_ne_one : (p : ZMod (2 ^ u)) ≠ 1
  hp_ne_neg : (p : ZMod (2 ^ u)) ≠ -1
  /-- Chosen signed native embedding `i₀ ∈ Φ_F`. -/
  i₀ : NativeEmb
  i₀_mem : i₀ ∈ nativeCMType
  /-- Least positive integer `t` with `gF^[t] i₀ = cF i₀`. -/
  t : ℕ
  ht_pos : 0 < t
  ht_hit : gF^[t] i₀ = cF i₀
  ht_min : ∀ k, 0 < k → k < t → gF^[k] i₀ ≠ cF i₀
  /-- `A` is the WHOLE compatible fibre of `Φ` over `(i₀, 1 mod q₀)`. -/
  A : Finset (InfinitePlace E)
  mem_A_iff : ∀ σ : InfinitePlace E,
    σ ∈ A ↔ resF (Φ σ) = i₀ ∧ ZMod.unitsMap hq₀Q (resCyc (Φ σ)) = 1
  /-- `B` is any subset of the compatible fibre over `(i₀, -1 mod q₀)`. -/
  B : Finset (InfinitePlace E)
  mem_B_imp : ∀ σ : InfinitePlace E,
    σ ∈ B → resF (Φ σ) = i₀ ∧ ZMod.unitsMap hq₀Q (resCyc (Φ σ)) = -1
  /-- Unramifiedness of `p` at the primes induced by `A`. -/
  unramified_of_mem_A : ∀ τ ∈ A, (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ = 1
  /-- Literal modulo-`p` Frobenius congruence along the unramified `g`-orbit of every `τ ∈ A`. -/
  g_frob_congr_of_mem_A :
    ∀ {τ : InfinitePlace E}, τ ∈ A → ∀ (k : ℕ) (x : 𝓞 E),
      ‖ιₚ ((g (g^[k] (Φ τ))) x - (g^[k] (Φ τ)) x ^ p)‖ ≤ ‖ιₚ (p : ℂ)‖

namespace NativeCMCompositumData

variable {E : Type} [Field E] [CMType E] {p q₀ Q u s : ℕ}
  [hp : Fact p.Prime] [PadicPlace p] [NeZero q₀] [NeZero Q]
  (C : NativeCMCompositumData E p q₀ Q u s)

/-- The unit `p mod Q` in `(ZMod Q)ˣ`. -/
abbrev uQ : (ZMod Q)ˣ := ZMod.unitOfCoprime p C.hcop

/-- The unit `p mod q₀` in `(ZMod q₀)ˣ`. -/
abbrev uq₀ : (ZMod q₀)ˣ := ZMod.unitOfCoprime p (C.hcop.coprime_dvd_right C.hq₀Q)

/-- The multiplicative order `o₀ = ord_{q₀}(-p)`. -/
abbrev o₀ : ℕ := orderOf (-C.uq₀)

/-- The intrinsic first-return step `h = lcm(t, o₀)` (PR `#1258` eq. (2)). -/
abbrev h : ℕ := Nat.lcm C.t C.o₀

/-- The intrinsic absolute residue degree `D = lcm(2 * t, ord_Q(p))` (PR `#1258` eq. (4)). -/
abbrev D : ℕ := Nat.lcm (2 * C.t) (orderOf C.uQ)

/-- The intrinsic cycle length `N = D / h` (PR `#1258` eq. (5)). -/
abbrev N : ℕ := C.D / C.h

lemma unitsMap_uQ : ZMod.unitsMap C.hq₀Q C.uQ = C.uq₀ := by
  ext; simp [uQ, uq₀, ZMod.unitsMap]

lemma unitsMap_neg (x : (ZMod Q)ˣ) :
    ZMod.unitsMap C.hq₀Q (-x) = -(ZMod.unitsMap C.hq₀Q x) :=
  Units.ext (by simp [ZMod.unitsMap])

lemma resF_iterate (k : ℕ) (σ : E →+* ℂ) : C.resF (C.g^[k] σ) = C.gF^[k] (C.resF σ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', C.resF_g, ih]

lemma resCyc_iterate (k : ℕ) (σ : E →+* ℂ) : C.resCyc (C.g^[k] σ) = C.uQ ^ k * C.resCyc σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', C.resCyc_g, ih]
    change C.uQ * (C.uQ ^ k * C.resCyc σ) = C.uQ ^ (k + 1) * C.resCyc σ
    rw [_root_.pow_succ', mul_assoc]

lemma g_iterate_conj (k : ℕ) (σ : E →+* ℂ) :
    C.g^[k] (σ.comp (starRingEnd E)) = (C.g^[k] σ).comp (starRingEnd E) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, C.g_conj]

lemma g_frob_congr_lt_one (σ : E →+* ℂ) (x : 𝓞 E) : ‖ιₚ ((C.g σ) x) - ιₚ (σ x) ^ p‖ < 1 := by
  simpa [map_sub, map_pow] using C.g_frob_lt_one σ x

/-- Iterated literal modulo-`p` Frobenius congruence along the unramified `g`-orbit of `τ ∈ C.A`:
`‖ιₚ ((C.g^[k] (Φ τ)) x - (Φ τ) x ^ p ^ k)‖ ≤ ‖ιₚ p‖`. -/
lemma g_iterate_frob_congr {τ : InfinitePlace E} (hτ : τ ∈ C.A) (k : ℕ) (x : 𝓞 E) :
    ‖ιₚ ((C.g^[k] (Φ τ)) x - (Φ τ) x ^ p ^ k)‖ ≤ ‖ιₚ (p : ℂ)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set ψ := C.g^[k] (Φ τ)
    have h1 : ‖ιₚ ((C.g ψ) x) - ιₚ (ψ x) ^ p‖ ≤ ‖ιₚ (p : ℂ)‖ := by
      simpa [map_sub, map_pow] using C.g_frob_congr_of_mem_A hτ k x
    have h2 : ‖ιₚ (ψ x) ^ p - ιₚ ((Φ τ) x) ^ p ^ (k + 1)‖ ≤ ‖ιₚ (p : ℂ)‖ := by
      have h_pow_eq : (ιₚ ((Φ τ) x) ^ p ^ k) ^ p = ιₚ ((Φ τ) x) ^ p ^ (k + 1) := by
        rw [← pow_mul, pow_succ]
      rw [← h_pow_eq]
      have h_norm_σ : ‖ιₚ ((Φ τ) x) ^ p ^ k‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) x)
      refine (New.norm_pow_sub_pow_le p (norm_ringOfIntegers_le (ιₚ.comp ψ) x) h_norm_σ).trans ?_
      simpa [map_sub, map_pow] using ih
    have hsplit : ιₚ ((C.g ψ) x - (Φ τ) x ^ p ^ (k + 1)) =
        (ιₚ ((C.g ψ) x) - ιₚ (ψ x) ^ p) + (ιₚ (ψ x) ^ p - ιₚ ((Φ τ) x) ^ p ^ (k + 1)) := by
      simp [map_sub, map_pow]
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

lemma placeOfEmb_g_iterate (k : ℕ) (σ : E →+* ℂ) :
    placeOfEmb (ιₚ.comp (C.g^[k] σ)) = placeOfEmb (ιₚ.comp σ) :=
  (New.placeOfEmb_and_frob_congr_iterate C.g C.g_frob_congr_lt_one σ k).1

/-- **PR `#1258` §2 eqs. (1)–(2): exact intrinsic collision classification.**
For any `τ ∈ C.A` and `e : ℕ`, `conj ∘ g^[e] ∘ Φ τ` lies in `Φ '' C.A` if and only if
`Odd C.t ∧ Odd C.o₀ ∧ ∃ j, e = C.h * (2 * j + 1)`. No linear disjointness is assumed. -/
theorem collision_iff {τ : InfinitePlace E} (hτ : τ ∈ C.A) (e : ℕ) :
    (∃ σ ∈ C.A, Φ σ = (C.g^[e] (Φ τ)).comp (starRingEnd E)) ↔
      Odd C.t ∧ Odd C.o₀ ∧ ∃ j : ℕ, e = C.h * (2 * j + 1) := by
  obtain ⟨hτF, hτC⟩ := (C.mem_A_iff τ).1 hτ
  have h_coll_arith := intrinsic_collision_iff (q₀ := q₀) (p := p) (t := C.t) (e := e)
    C.h4 (C.hcop.coprime_dvd_right C.hq₀Q)
  dsimp only at h_coll_arith
  have h_resF : C.resF ((C.g^[e] (Φ τ)).comp (starRingEnd E)) = C.i₀ ↔
      C.t ∣ e ∧ Odd (e / C.t) := by
    rw [C.resF_conj, C.resF_iterate, hτF,
      show C.cF (C.gF^[e] C.i₀) = C.i₀ ↔ C.gF^[e] C.i₀ = C.cF C.i₀ from
        ⟨fun h ↦ by simpa [C.cF_invol] using congrArg C.cF h,
         fun h ↦ by rw [h, C.cF_invol]⟩]
    exact New.native_orbit_conj_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
      C.ht_pos C.ht_hit C.ht_min e
  have h_resC : ZMod.unitsMap C.hq₀Q (C.resCyc ((C.g^[e] (Φ τ)).comp (starRingEnd E))) = 1 ↔
      C.uq₀ ^ e = -1 := by
    rw [C.resCyc_conj, C.resCyc_iterate, C.unitsMap_neg, map_mul, map_pow, C.unitsMap_uQ, hτC,
      mul_one]
    exact ⟨fun h ↦ neg_eq_iff_eq_neg.1 h, fun h ↦ by rw [h, neg_neg]⟩
  constructor
  · rintro ⟨σ, hσA, hσ_eq⟩
    obtain ⟨hσF, hσC⟩ := (C.mem_A_iff σ).1 hσA
    rw [hσ_eq] at hσF hσC
    obtain ⟨ht_odd, ho_odd, hh_dvd, hh_odd⟩ := h_coll_arith.1 ⟨h_resF.1 hσF, h_resC.1 hσC⟩
    obtain ⟨j, hj⟩ := hh_odd
    exact ⟨ht_odd, ho_odd, j, by rw [← hj, Nat.mul_div_cancel' hh_dvd]⟩
  · rintro ⟨ht_odd, ho_odd, j, rfl⟩
    have hh_pos : 0 < C.h := Nat.lcm_pos C.ht_pos ho_odd.pos
    have h_div : C.h * (2 * j + 1) / C.h = 2 * j + 1 := Nat.mul_div_cancel_left _ hh_pos
    obtain ⟨h_native, h_cyc⟩ := h_coll_arith.2 ⟨ht_odd, ho_odd, dvd_mul_right _ _, by rw [h_div]; exact ⟨j, rfl⟩⟩
    have hF_eq : C.resF ((C.g^[C.h * (2 * j + 1)] (Φ τ)).comp (starRingEnd E)) = C.i₀ := h_resF.2 h_native
    have hC_eq : ZMod.unitsMap C.hq₀Q (C.resCyc ((C.g^[C.h * (2 * j + 1)] (Φ τ)).comp (starRingEnd E))) = 1 :=
      h_resC.2 h_cyc
    obtain ⟨σ, hσ_eq⟩ := (C.mem_range_Φ_iff _).2 (hF_eq.symm ▸ C.i₀_mem)
    refine ⟨σ, (C.mem_A_iff σ).2 ⟨?_, ?_⟩, hσ_eq⟩
    · rwa [hσ_eq]
    · rwa [hσ_eq]

/-- **PR `#1258` §3 eq. (4): exact Frobenius periodicity `g^[j] (Φ τ) = Φ τ ↔ D ∣ j`** from
joint-restriction injectivity alone (no linear disjointness or Galoisness of `F`). -/
theorem g_iterate_eq_self_iff {τ : InfinitePlace E} (hτ : τ ∈ C.A) (j : ℕ) :
    C.g^[j] (Φ τ) = Φ τ ↔ C.D ∣ j := by
  have hτF : C.resF (Φ τ) = C.i₀ := ((C.mem_A_iff τ).1 hτ).1
  have h_mul : C.uQ ^ j * C.resCyc (Φ τ) = C.resCyc (Φ τ) ↔ C.uQ ^ j = 1 :=
    ⟨fun h ↦ mul_right_cancel (h.trans (one_mul _).symm), fun h ↦ by rw [h, one_mul]⟩
  rw [← C.joint_injective.eq_iff, Prod.mk.injEq, C.resF_iterate, C.resCyc_iterate, hτF,
    h_mul, New.native_orbit_fix_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
      C.ht_pos C.ht_hit C.ht_min j,
    ← orderOf_dvd_iff_pow_eq_one, Nat.lcm_dvd_iff]

/-- **PR `#1258` §3 eq. (4): `minimalPeriod g (Φ τ) = D = lcm(2 * t, ord_Q(p))`.** -/
theorem minimalPeriod_eq_D {τ : InfinitePlace E} (hτ : τ ∈ C.A) :
    Function.minimalPeriod C.g (Φ τ) = C.D := by
  have hD_pos : 0 < C.D := Nat.lcm_pos (by have := C.ht_pos; omega) (orderOf_pos C.uQ)
  have h_per : Function.IsPeriodicPt C.g C.D (Φ τ) := (C.g_iterate_eq_self_iff hτ C.D).2 dvd_rfl
  refine Nat.dvd_antisymm h_per.minimalPeriod_dvd ?_
  exact (C.g_iterate_eq_self_iff hτ _).1 Function.iterate_minimalPeriod

/-- **PR `#1258` §3 eq. (4): actual residue-field cardinality `(placeOfEmb (ιₚ ∘ Φ τ)).q = p ^ D`
and exact Frobenius orbit enumeration of the prime fibre.** -/
theorem q_inducedPlace_and_orbit {τ : InfinitePlace E} (hτ : τ ∈ C.A) :
    (placeOfEmb (ιₚ.comp (Φ τ))).q = p ^ C.D ∧
    ∀ σ : E →+* ℂ, placeOfEmb (ιₚ.comp σ) = placeOfEmb (ιₚ.comp (Φ τ)) ↔ ∃ j : ℕ, σ = C.g^[j] (Φ τ) := by
  have h := New.q_placeOfEmb_and_orbit_of_unramified_frob C.g C.g_frob_congr_lt_one (Φ τ)
    (C.unramified_of_mem_A τ hτ)
  rwa [C.minimalPeriod_eq_D hτ] at h

/-- **PR `#1258` §3: every prime induced by `τ ∈ C.A` is split (`star l ≠ l`).** -/
theorem isSplit_of_mem_A {τ : InfinitePlace E} (hτ : τ ∈ C.A) :
    (placeOfEmb (ιₚ.comp (Φ τ))).IsSplit := by
  intro h_eq
  have h_conj : placeOfEmb (ιₚ.comp ((Φ τ).comp (starRingEnd E))) = placeOfEmb (ιₚ.comp (Φ τ)) := by
    rw [← RingHom.comp_assoc, placeOfEmb_comp_star, h_eq]
  obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 _).1 h_conj
  have h_cyc := congrArg C.resCyc hj
  rw [C.resCyc_conj, C.resCyc_iterate] at h_cyc
  have hu_neg : C.uQ ^ j = -1 := by
    have h1 : (C.uQ ^ j + 1) * (C.resCyc (Φ τ) : ZMod Q) = 0 := by
      have hv := congrArg Units.val h_cyc
      push_cast at hv
      linear_combination -hv
    have h2 : (C.uQ ^ j : ZMod Q) + 1 = 0 :=
      (C.resCyc (Φ τ)).isUnit.mul_left_eq_zero.1 h1
    apply Units.ext
    simpa using eq_neg_of_add_eq_zero_left h2
  have h2uQ : 2 ^ u ∣ Q := (pow_dvd_pow 2 (by have := C.hu; have := C.hus; omega : u ≤ s)).trans C.h2s
  exact pow_ne_neg_one_of_ne_neg_one_two_pow C.hu h2uQ C.hcop C.hp_ne_neg hu_neg

/-- **PR `#1258` §3 eqs. (4)–(5): `2 * h ∣ D`, `2 ^ u ∣ D`, `Even N`, `h * N = D`, `0 < N`,
and `2 ^ u ≤ h * N`.** -/
theorem two_mul_h_dvd_D_and_pow_u_dvd_D (ht_odd : Odd C.t) (ho_odd : Odd C.o₀) :
    2 * C.h ∣ C.D ∧ 2 ^ u ∣ C.D ∧ Even C.N ∧ C.h * C.N = C.D ∧ 0 < C.N ∧ 2 ^ u ≤ C.h * C.N := by
  obtain ⟨h2h, -, h2u, hN_even⟩ :=
    intrinsic_residueDeg_dvd C.h4 C.hq₀Q C.h2s C.hcop C.hu C.hus ht_odd ho_odd C.hp_ne_one C.hp_ne_neg
  have hh_dvd_D : C.h ∣ C.D := (dvd_mul_left C.h 2).trans h2h
  have hmul : C.h * C.N = C.D := Nat.mul_div_cancel' hh_dvd_D
  have hD_pos : 0 < C.D := Nat.lcm_pos (by have := C.ht_pos; omega) (orderOf_pos C.uQ)
  have hN_pos : 0 < C.N := Nat.pos_of_ne_zero fun h0 ↦ hD_pos.ne' (by rw [← hmul, h0, mul_zero])
  exact ⟨h2h, h2u, hN_even, hmul, hN_pos, hmul ▸ Nat.le_of_dvd hD_pos h2u⟩

/-- **PR `#1258` §3 light-weight `B`-exclusion:** no element of `C.B` induces `l` or `star l`
for any `l = placeOfEmb (ιₚ.comp (Φ τ))` with `τ ∈ C.A`. -/
theorem notMem_B_of_inducedPlace (ht_odd : Odd C.t) (ho_odd : Odd C.o₀)
    {τ : InfinitePlace E} (hτ : τ ∈ C.A) {σ : InfinitePlace E}
    (hσ : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) ∨
      placeOfEmb (ιₚ.comp (Φ σ)) = star (placeOfEmb (ιₚ.comp (Φ τ)))) :
    σ ∉ C.B := by
  intro hσB
  obtain ⟨hτF, hτC⟩ := (C.mem_A_iff τ).1 hτ
  obtain ⟨hσF, hσC⟩ := C.mem_B_imp σ hσB
  have h_excl := intrinsic_not_in_orbit_of_coord_neg_one C.h4 (C.hcop.coprime_dvd_right C.hq₀Q)
    ht_odd ho_odd
  rcases hσ with h_eq | h_eq
  · obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 (Φ σ)).1 h_eq
    have hjF : C.gF^[j] C.i₀ = C.i₀ := by
      have := congrArg C.resF hj
      rw [C.resF_iterate, hτF, hσF] at this
      exact this.symm
    have h2t : 2 * C.t ∣ j :=
      (New.native_orbit_fix_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
        C.ht_pos C.ht_hit C.ht_min j).1 hjF
    have hjC : C.uq₀ ^ j = -1 := by
      have := congrArg (fun x ↦ ZMod.unitsMap C.hq₀Q (C.resCyc x)) hj
      rw [C.resCyc_iterate, map_mul, map_pow, C.unitsMap_uQ, hτC, mul_one, hσC] at this
      exact this.symm
    exact h_excl.1 j h2t hjC
  · have h_conj : placeOfEmb (ιₚ.comp ((Φ σ).comp (starRingEnd E))) = placeOfEmb (ιₚ.comp (Φ τ)) := by
      rw [← RingHom.comp_assoc, placeOfEmb_comp_star, h_eq, star_star]
    obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 _).1 h_conj
    have hjF : C.gF^[j] C.i₀ = C.cF C.i₀ := by
      have := congrArg C.resF hj
      rw [C.resF_conj, C.resF_iterate, hτF, hσF] at this
      exact this.symm
    obtain ⟨ht_dvd, h_odd_q⟩ :=
      (New.native_orbit_conj_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
        C.ht_pos C.ht_hit C.ht_min j).1 hjF
    have hjC : -(C.uq₀ ^ j) = -1 := by
      have := congrArg (fun x ↦ ZMod.unitsMap C.hq₀Q (C.resCyc x)) hj
      rw [C.resCyc_conj, C.resCyc_iterate, C.unitsMap_neg, map_mul, map_pow, C.unitsMap_uQ, hτC,
        mul_one, hσC, neg_neg] at this
      exact congrArg Neg.neg this.symm
    exact h_excl.2 j ht_dvd h_odd_q hjC

/-- **PR `#1258` §3 eq. (5): complete intrinsic alternating `ZMod N`-cycle on `C.A` above
`{l, star l}`.**
Produces the injective `ZMod C.N`-orbit `t_cyc` stepping by `T = c ∘ g^[C.h]`, alternating between
`l` (even `i`) and `star l` (odd `i`), enumerating **precisely** the entire `C.A`-fibre above
`{l, star l}`, and obeying the literal modulo-`p` `p ^ C.h`-Frobenius congruence on `𝓞 E`. -/
theorem exists_alternating_cycle (ht_odd : Odd C.t) (ho_odd : Odd C.o₀)
    {τ : InfinitePlace E} (hτ : τ ∈ C.A) :
    let l := placeOfEmb (ιₚ.comp (Φ τ))
    haveI : NeZero C.N := .of_pos (C.two_mul_h_dvd_D_and_pow_u_dvd_D ht_odd ho_odd).2.2.2.2.1
    ∃ t_cyc : ZMod C.N → InfinitePlace E,
      t_cyc.Injective ∧
      (∀ i : ZMod C.N, placeOfEmb (ιₚ.comp (Φ (t_cyc i))) = if Even i.val then l else star l) ∧
      (∀ σ : InfinitePlace E, σ ∈ Set.range t_cyc ↔
        σ ∈ C.A ∧ (placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l)) ∧
      (∀ i : ZMod C.N, Φ (t_cyc (i + 1)) = (C.g^[C.h] (Φ (t_cyc i))).comp (starRingEnd E)) ∧
      (∀ (i : ZMod C.N) (a : 𝓞 E),
        ‖ιₚ (Φ (t_cyc i) a ^ p ^ C.h - conj (Φ (t_cyc (i + 1)) a))‖ ≤ ‖ιₚ (p : ℂ)‖) := by
  classical
  intro l
  have : NeZero C.N := .of_pos (C.two_mul_h_dvd_D_and_pow_u_dvd_D ht_odd ho_odd).2.2.2.2.1
  obtain ⟨h2h, -, hN_even, hmul, hN_pos, -⟩ := C.two_mul_h_dvd_D_and_pow_u_dvd_D ht_odd ho_odd
  obtain ⟨hτF, hτC⟩ := (C.mem_A_iff τ).1 hτ
  have hh_odd : Odd C.h := Odd.of_dvd_nat (ht_odd.mul ho_odd) (Nat.lcm_dvd_mul C.t C.o₀)
  have hl_split : star l ≠ l := C.isSplit_of_mem_A hτ
  have h_uq₀_h : C.uq₀ ^ C.h = -1 := by
    have h_o₀_dvd : C.o₀ ∣ C.h := Nat.dvd_lcm_right C.t C.o₀
    have h_neg : (-C.uq₀) ^ C.h = 1 := orderOf_dvd_iff_pow_eq_one.1 h_o₀_dvd
    rw [neg_pow, hh_odd.neg_one_pow] at h_neg
    exact neg_eq_iff_eq_neg.1 (by simpa using h_neg)
  have h_gF_h : C.gF^[C.h] C.i₀ = C.cF C.i₀ := by
    have ht_dvd : C.t ∣ C.h := Nat.dvd_lcm_left C.t C.o₀
    have h_odd_q : Odd (C.h / C.t) :=
      (Nat.odd_mul.1 ((Nat.mul_div_cancel' ht_dvd).symm ▸ hh_odd)).2
    exact (New.native_orbit_conj_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
      C.ht_pos C.ht_hit C.ht_min C.h).2 ⟨ht_dvd, h_odd_q⟩
  have h_gF_mul_h (k : ℕ) : C.gF^[C.h * k] C.i₀ = if Even k then C.i₀ else C.cF C.i₀ := by
    by_cases hk : Even k
    · rw [ite_eq_left hk]
      obtain ⟨m, rfl⟩ := hk
      have h2t : 2 * C.t ∣ C.h * (m + m) := by
        obtain ⟨q, hq⟩ := Nat.dvd_lcm_left C.t C.o₀
        exact ⟨q * m, by dsimp only [h]; rw [hq]; ring⟩
      exact (New.native_orbit_fix_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
        C.ht_pos C.ht_hit C.ht_min _).2 h2t
    · rw [ite_eq_right hk]
      have hk_odd : Odd k := Nat.not_even_iff_odd.1 hk
      have ht_dvd : C.t ∣ C.h * k := (Nat.dvd_lcm_left C.t C.o₀).trans (dvd_mul_right _ _)
      have h_odd_q : Odd (C.h * k / C.t) :=
        (Nat.odd_mul.1 ((Nat.mul_div_cancel' ht_dvd).symm ▸ hh_odd.mul hk_odd)).2
      exact (New.native_orbit_conj_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
        C.ht_pos C.ht_hit C.ht_min _).2 ⟨ht_dvd, h_odd_q⟩
  -- Define the embedding `emb i : E →+* ℂ` for each `i : ZMod C.N`.
  let emb (i : ZMod C.N) : E →+* ℂ :=
    if Even i.val then C.g^[C.h * i.val] (Φ τ) else (C.g^[C.h * i.val] (Φ τ)).comp (starRingEnd E)
  have hemb_resF (i : ZMod C.N) : C.resF (emb i) = C.i₀ := by
    dsimp only [emb]
    by_cases hi : Even i.val
    · simp [hi, C.resF_iterate, hτF, h_gF_mul_h]
    · simp [hi, C.resF_conj, C.resF_iterate, hτF, h_gF_mul_h, C.cF_invol]
  have hemb_resC (i : ZMod C.N) : ZMod.unitsMap C.hq₀Q (C.resCyc (emb i)) = 1 := by
    dsimp only [emb]
    by_cases hi : Even i.val
    · simp only [hi, ite_true, C.resCyc_iterate, map_mul, map_pow, C.unitsMap_uQ, hτC, mul_one,
        pow_mul, h_uq₀_h]
      exact hi.neg_one_pow
    · simp only [hi, ite_false, C.resCyc_conj, C.resCyc_iterate, C.unitsMap_neg, map_mul, map_pow,
        C.unitsMap_uQ, hτC, mul_one, pow_mul, h_uq₀_h]
      rw [(Nat.not_even_iff_odd.1 hi).neg_one_pow, neg_neg]
  have hemb_range (i : ZMod C.N) : ∃ σ : InfinitePlace E, Φ σ = emb i :=
    (C.mem_range_Φ_iff (emb i)).2 (hemb_resF i ▸ C.i₀_mem)
  choose t_cyc ht_cyc using hemb_range
  have ht_mem_A (i : ZMod C.N) : t_cyc i ∈ C.A :=
    (C.mem_A_iff _).2 ⟨by rw [ht_cyc]; exact hemb_resF i, by rw [ht_cyc]; exact hemb_resC i⟩
  have ht_place (i : ZMod C.N) :
      placeOfEmb (ιₚ.comp (Φ (t_cyc i))) = if Even i.val then l else star l := by
    rw [ht_cyc]
    dsimp only [emb]
    by_cases hi : Even i.val
    · simp [hi, C.placeOfEmb_g_iterate, l]
    · simp [hi, ← RingHom.comp_assoc, placeOfEmb_comp_star, C.placeOfEmb_g_iterate, l]
  have h_g_mod (k : ℕ) : C.g^[C.h * (k % C.N)] (Φ τ) = C.g^[C.h * k] (Φ τ) := by
    have h_div : C.h * k = C.h * (k % C.N) + C.D * (k / C.N) := by
      calc C.h * k = C.h * (k % C.N + C.N * (k / C.N)) := by rw [Nat.mod_add_div]
        _ = C.h * (k % C.N) + C.h * C.N * (k / C.N) := by ring
        _ = C.h * (k % C.N) + C.D * (k / C.N) := by rw [hmul]
    rw [h_div, Function.iterate_add_apply,
      (C.g_iterate_eq_self_iff hτ (C.D * (k / C.N))).2 (dvd_mul_right C.D _)]
  have h_even_mod (k : ℕ) : Even (k % C.N) ↔ Even k := by
    have h1 : 2 ∣ C.N * (k / C.N) := (even_iff_two_dvd.1 hN_even).trans (dvd_mul_right _ _)
    have hdiv := (Nat.div_add_mod k C.N).symm
    constructor <;> intro he <;> rw [even_iff_two_dvd] at he ⊢
    · rw [hdiv]; exact Nat.dvd_add h1 he
    · exact (Nat.dvd_add_right h1).1 (hdiv ▸ he)
  have ht_inj : t_cyc.Injective := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have h_eq : emb i = emb j := by rw [← ht_cyc i, ← ht_cyc j, hij]
    have h_pl_eq : placeOfEmb (ιₚ.comp (Φ (t_cyc i))) = placeOfEmb (ιₚ.comp (Φ (t_cyc j))) := by
      rw [hij]
    rw [ht_place i, ht_place j] at h_pl_eq
    have h_par : Even i.val ↔ Even j.val := by
      by_cases hi : Even i.val <;> by_cases hj : Even j.val <;> simp [hi, hj] at h_pl_eq ⊢
      · exact absurd h_pl_eq.symm hl_split
      · exact absurd h_pl_eq hl_split
    have h_g_eq : C.g^[C.h * i.val] (Φ τ) = C.g^[C.h * j.val] (Φ τ) := by
      dsimp only [emb] at h_eq
      by_cases hi : Even i.val
      · have hj : Even j.val := h_par.1 hi
        simpa [hi, hj] using h_eq
      · have hj : ¬Even j.val := mt h_par.2 hi
        simp only [hi, hj, ite_false] at h_eq
        ext x
        have hx := RingHom.congr_fun h_eq (star x)
        rw [RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply, star_star] at hx
        exact hx
    have h_sub : C.g^[C.h * (j.val - i.val)] (Φ τ) = Φ τ := by
      apply C.g.injective.iterate (C.h * i.val)
      rw [← Function.iterate_add_apply, ← mul_add, Nat.add_sub_of_le hle]
      exact h_g_eq.symm
    have hD_dvd : C.h * C.N ∣ C.h * (j.val - i.val) := hmul ▸ (C.g_iterate_eq_self_iff hτ _).1 h_sub
    have hN_dvd : C.N ∣ j.val - i.val := (Nat.mul_dvd_mul_iff_left hh_odd.pos).1 hD_dvd
    have h_zero : j.val - i.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hN_dvd (lt_of_le_of_lt (Nat.sub_le _ _) j.val_lt)
    exact ZMod.val_injective C.N (by omega)
  have ht_step (i : ZMod C.N) :
      Φ (t_cyc (i + 1)) = (C.g^[C.h] (Φ (t_cyc i))).comp (starRingEnd E) := by
    rw [ht_cyc, ht_cyc]
    have h_val : (i + 1).val = (i.val + 1) % C.N := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    have h_even_succ : Even (i + 1).val ↔ ¬Even i.val := by
      rw [h_val, h_even_mod, Nat.even_add_one]
    have h_g_succ : C.g^[C.h * (i + 1).val] (Φ τ) = C.g^[C.h] (C.g^[C.h * i.val] (Φ τ)) := by
      rw [h_val, h_g_mod, ← Function.iterate_add_apply, Nat.mul_add_one, add_comm]
    dsimp only [emb]
    by_cases hi : Even i.val
    · have hi1 : ¬Even (i + 1).val := by rwa [h_even_succ, not_not]
      simp [hi, hi1, h_g_succ]
    · have hi1 : Even (i + 1).val := h_even_succ.2 hi
      simp only [hi, hi1, ite_true, ite_false, h_g_succ, C.g_iterate_conj]
      ext x
      simp [RingHom.comp_apply]
  have ht_range (σ : InfinitePlace E) : σ ∈ Set.range t_cyc ↔
      σ ∈ C.A ∧ (placeOfEmb (ιₚ.comp (Φ σ)) = l ∨ placeOfEmb (ιₚ.comp (Φ σ)) = star l) := by
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨ht_mem_A i, ?_⟩
      rw [ht_place i]
      by_cases hi : Even i.val <;> simp [hi]
    · rintro ⟨hσA, h_ind⟩
      obtain ⟨hσF, hσC⟩ := (C.mem_A_iff σ).1 hσA
      rcases h_ind with h_eq | h_eq
      · obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 (Φ σ)).1 h_eq
        have hjF : C.gF^[j] C.i₀ = C.i₀ := by
          have := congrArg C.resF hj
          rw [C.resF_iterate, hτF, hσF] at this
          exact this.symm
        have h2t : 2 * C.t ∣ j :=
          (New.native_orbit_fix_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
            C.ht_pos C.ht_hit C.ht_min j).1 hjF
        have hjC : C.uq₀ ^ j = 1 := by
          have := congrArg (fun x ↦ ZMod.unitsMap C.hq₀Q (C.resCyc x)) hj
          rw [C.resCyc_iterate, map_mul, map_pow, C.unitsMap_uQ, hτC, mul_one, hσC] at this
          exact this.symm
        have h_even_j : Even j := even_iff_two_dvd.2 ((dvd_mul_right 2 C.t).trans h2t)
        have ho₀_dvd : C.o₀ ∣ j := by
          refine orderOf_dvd_iff_pow_eq_one.2 ?_
          rw [neg_pow, h_even_j.neg_one_pow, one_mul, hjC]
        have h2o₀_dvd : 2 * C.o₀ ∣ j :=
          (Nat.prime_two.coprime_iff_not_dvd.2 (fun h2 ↦
            (Nat.not_even_iff_odd.2 ho_odd) (even_iff_two_dvd.2 h2))).mul_dvd_of_dvd_of_dvd
            (even_iff_two_dvd.1 h_even_j) ho₀_dvd
        have h2h_dvd : 2 * C.h ∣ j := by
          rw [show 2 * C.h = Nat.lcm (2 * C.t) (2 * C.o₀) from (Nat.lcm_mul_left 2 C.t C.o₀).symm]
          exact Nat.lcm_dvd h2t h2o₀_dvd
        obtain ⟨q, rfl⟩ := h2h_dvd
        refine ⟨((2 * q : ℕ) : ZMod C.N), ?_⟩
        have h_val_even : Even (((2 * q : ℕ) : ZMod C.N)).val := by
          rw [ZMod.val_natCast, h_even_mod]
          exact ⟨q, by ring⟩
        have hΦ_eq : Φ (t_cyc ((2 * q : ℕ) : ZMod C.N)) = Φ σ := by
          rw [ht_cyc]
          dsimp only [emb]
          rw [ite_eq_left h_val_even, ZMod.val_natCast, h_g_mod, hj,
            show 2 * C.h * q = C.h * (2 * q) by ring]
        exact (mk_Φ _).symm.trans ((congrArg InfinitePlace.mk hΦ_eq).trans (mk_Φ σ))
      · have h_conj : placeOfEmb (ιₚ.comp ((Φ σ).comp (starRingEnd E))) = l := by
          rw [← RingHom.comp_assoc, placeOfEmb_comp_star, h_eq, star_star]
        obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 _).1 h_conj
        have hσ_eq : Φ σ = (C.g^[j] (Φ τ)).comp (starRingEnd E) := by
          ext x
          have hx := RingHom.congr_fun hj (star x)
          rw [RingHom.comp_apply, starRingEnd_apply, star_star] at hx
          exact hx
        obtain ⟨-, -, q, rfl⟩ := (C.collision_iff hτ j).1 ⟨σ, hσA, hσ_eq⟩
        refine ⟨((2 * q + 1 : ℕ) : ZMod C.N), ?_⟩
        have h_val_odd : ¬Even (((2 * q + 1 : ℕ) : ZMod C.N)).val := by
          rw [ZMod.val_natCast, h_even_mod]
          exact Nat.not_even_iff_odd.2 ⟨q, rfl⟩
        have hΦ_eq : Φ (t_cyc ((2 * q + 1 : ℕ) : ZMod C.N)) = Φ σ := by
          rw [ht_cyc]
          dsimp only [emb]
          rw [ite_eq_right h_val_odd, ZMod.val_natCast, h_g_mod, hσ_eq]
        exact (mk_Φ _).symm.trans ((congrArg InfinitePlace.mk hΦ_eq).trans (mk_Φ σ))
  have ht_congr (i : ZMod C.N) (a : 𝓞 E) :
      ‖ιₚ (Φ (t_cyc i) a ^ p ^ C.h - conj (Φ (t_cyc (i + 1)) a))‖ ≤ ‖ιₚ (p : ℂ)‖ := by
    have h_conj_eq : conj (Φ (t_cyc (i + 1)) a) = (C.g^[C.h] (Φ (t_cyc i))) a := by
      have h1 : conj (Φ (t_cyc (i + 1)) a) = Φ (t_cyc (i + 1)) (star a) := by
        rw [map_star_complex]; rfl
      rw [h1, ht_step i, RingHom.comp_apply, starRingEnd_apply, star_star]
    rw [h_conj_eq, ← neg_sub, map_neg, norm_neg]
    exact C.g_iterate_frob_congr (ht_mem_A i) C.h a
  exact ⟨t_cyc, ht_inj, ht_place, ht_range, ht_step, ht_congr⟩

open scoped Classical in
/-- **PR `#1258` §5: `2 * #{τ ∈ C.A | placeOfEmb (ιₚ ∘ Φ τ) ∈ Λ} ≤ f`** for every
conjugate-disjoint finite set `Λ` of primes above `p`. -/
theorem two_mul_card_A_inter_inducing_le (ht_odd : Odd C.t) (ho_odd : Odd C.o₀)
    {Λ : Finset (FinPlace E)} (hΛ_disj : ∀ l ∈ Λ, star l ∉ Λ) :
    2 * #{τ ∈ C.A | placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ} ≤ Core.numInfPlaces E := by
  classical
  have h_step_ex (τ : InfinitePlace E) (hτ : τ ∈ C.A) :
      ∃ σ ∈ C.A, Φ σ = (C.g^[C.h] (Φ τ)).comp (starRingEnd E) :=
    (C.collision_iff hτ C.h).2 ⟨ht_odd, ho_odd, 0, by ring⟩
  let S₁ : Finset (InfinitePlace E) := {τ ∈ C.A | placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ}
  let S₂ : Finset (InfinitePlace E) := {τ ∈ C.A | star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ}
  have h_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    exact hΛ_disj _ (mem_filter.1 h1).2 (mem_filter.1 h2).2
  let step (τ : InfinitePlace E) : InfinitePlace E :=
    if hτ : τ ∈ C.A then (h_step_ex τ hτ).choose else τ
  have h_step_spec {τ : InfinitePlace E} (hτ : τ ∈ C.A) :
      step τ ∈ C.A ∧ Φ (step τ) = (C.g^[C.h] (Φ τ)).comp (starRingEnd E) := by
    simp only [step, dite_eq_left hτ]
    exact (h_step_ex τ hτ).choose_spec
  have h_card_le : #S₁ ≤ #S₂ := by
    refine Finset.card_le_card_of_injOn step (fun τ hτ ↦ ?_) (fun τ₁ hτ₁ τ₂ hτ₂ h_eq ↦ ?_)
    · have hτA : τ ∈ C.A := (mem_filter.1 hτ).1
      have hτΛ : placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ := (mem_filter.1 hτ).2
      obtain ⟨hA', hΦ'⟩ := h_step_spec hτA
      refine mem_coe.2 (mem_filter.2 ⟨hA', ?_⟩)
      rw [hΦ', ← RingHom.comp_assoc, placeOfEmb_comp_star, C.placeOfEmb_g_iterate, star_star]
      exact hτΛ
    · have h1 := (h_step_spec (mem_filter.1 hτ₁).1).2
      have h2 := (h_step_spec (mem_filter.1 hτ₂).1).2
      have hΦ_eq : (C.g^[C.h] (Φ τ₁)).comp (starRingEnd E) =
          (C.g^[C.h] (Φ τ₂)).comp (starRingEnd E) := by rw [← h1, ← h2, h_eq]
      have hg_eq : C.g^[C.h] (Φ τ₁) = C.g^[C.h] (Φ τ₂) := by
        ext x
        have hx := RingHom.congr_fun hΦ_eq (star x)
        rw [RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply, star_star] at hx
        exact hx
      have hΦ_inj : Φ τ₁ = Φ τ₂ := C.g.injective.iterate C.h hg_eq
      rw [← mk_Φ τ₁, ← mk_Φ τ₂, hΦ_inj]
  calc 2 * #S₁ ≤ #S₁ + #S₂ := by omega
    _ = #(S₁ ∪ S₂) := (Finset.card_union_of_disjoint h_disj).symm
    _ ≤ Core.numInfPlaces E := card_le_univ _

/-- **PR `#1258` §4: existence of a full mark `Λ` on `C.A`** (conjugate-disjoint, induced by
`C.A`, hitting every `τ ∈ C.A` or its conjugate, with `#Λ ≤ Core.numInfPlaces E`). -/
theorem exists_fullMark (ht_odd : Odd C.t) (ho_odd : Odd C.o₀) :
    ∃ Λ : Finset (FinPlace E),
      (∀ l ∈ Λ, star l ∉ Λ) ∧
      (∀ l ∈ Λ, ∃ τ ∈ C.A, placeOfEmb (ιₚ.comp (Φ τ)) = l) ∧
      (∀ τ ∈ C.A, placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ ∨ star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ) ∧
      #Λ ≤ Core.numInfPlaces E := by
  classical
  obtain ⟨(_ : LinearOrder (FinPlace E)), -⟩ := exists_wellFoundedLT (FinPlace E)
  let ind (τ : InfinitePlace E) : FinPlace E := placeOfEmb (ιₚ.comp (Φ τ))
  let Λ : Finset (FinPlace E) := {l ∈ C.A.image ind | l < star l}
  refine ⟨Λ, ?_, ?_, fun τ hτ ↦ ?_, ?_⟩
  · intro l hl hsl
    have h1 : l < star l := (mem_filter.1 hl).2
    have h2 : star l < star (star l) := (mem_filter.1 hsl).2
    rw [star_star] at h2
    exact lt_asymm h1 h2
  · intro l hl
    obtain ⟨τ, hτA, rfl⟩ := mem_image.1 (mem_filter.1 hl).1
    exact ⟨τ, hτA, rfl⟩
  · obtain ⟨σ, hσA, hσ_eq⟩ := (C.collision_iff hτ C.h).2 ⟨ht_odd, ho_odd, 0, by ring⟩
    have hσ_ind : ind σ = star (ind τ) := by
      dsimp only [ind]
      rw [hσ_eq, ← RingHom.comp_assoc, placeOfEmb_comp_star, C.placeOfEmb_g_iterate]
    have h_ne : star (ind τ) ≠ ind τ := C.isSplit_of_mem_A hτ
    rcases lt_or_gt_of_ne h_ne.symm with hlt | hgt
    · exact .inl (mem_filter.2 ⟨mem_image_of_mem ind hτ, hlt⟩)
    · refine .inr (mem_filter.2 ⟨?_, by simpa [star_star] using hgt⟩)
      rw [← hσ_ind]
      exact mem_image_of_mem ind hσA
  · exact (card_filter_le _ _).trans (card_image_le.trans (card_le_univ _))

private lemma mk_comp_star_eq (ψ : E →+* ℂ) :
    InfinitePlace.mk (ψ.comp (starRingEnd E)) = InfinitePlace.mk ψ := by
  rw [InfinitePlace.mk_eq_iff]
  refine .inr (RingHom.ext fun x ↦ ?_)
  change starRingEnd ℂ (ψ (star x)) = ψ x
  rw [map_star_complex]
  exact star_star _

private lemma eq_or_comp_star_of_mk_eq {ψ₁ ψ₂ : E →+* ℂ}
    (h : InfinitePlace.mk ψ₁ = InfinitePlace.mk ψ₂) :
    ψ₁ = ψ₂ ∨ ψ₁ = ψ₂.comp (starRingEnd E) := by
  rcases InfinitePlace.mk_eq_iff.1 h with h1 | h2
  · exact .inl h1
  · refine .inr (RingHom.ext fun x ↦ ?_)
    have hx := RingHom.congr_fun h2 x
    change starRingEnd ℂ (ψ₁ x) = ψ₂ x at hx
    calc ψ₁ x = starRingEnd ℂ (starRingEnd ℂ (ψ₁ x)) := (star_star _).symm
      _ = starRingEnd ℂ (ψ₂ x) := congrArg (starRingEnd ℂ) hx
      _ = ψ₂ (star x) := (map_star_complex ψ₂ x).symm

private lemma gF_iterate_comm_cF (k : ℕ) (x : C.NativeEmb) :
    C.gF^[k] (C.cF x) = C.cF (C.gF^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, C.gF_comm_cF]

private lemma g_symm_conj (ψ : E →+* ℂ) :
    C.g.symm (ψ.comp (starRingEnd E)) = (C.g.symm ψ).comp (starRingEnd E) := by
  apply C.g.injective
  rw [Equiv.apply_symm_apply, C.g_conj, Equiv.apply_symm_apply]

private lemma g_symm_iterate_conj (k : ℕ) (ψ : E →+* ℂ) :
    C.g.symm^[k] (ψ.comp (starRingEnd E)) = (C.g.symm^[k] ψ).comp (starRingEnd E) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, C.g_symm_conj]

private lemma cF_notMem_nativeCMType_of_mem {ψ : E →+* ℂ} (hψ : C.resF ψ ∈ C.nativeCMType) :
    C.cF (C.resF ψ) ∉ C.nativeCMType := by
  intro hc
  obtain ⟨v, hv⟩ := (C.mem_range_Φ_iff ψ).2 hψ
  obtain ⟨w, hw⟩ := (C.mem_range_Φ_iff (ψ.comp (starRingEnd E))).2 (by rwa [C.resF_conj])
  have hvw : v = w := by
    rw [← mk_Φ v, ← mk_Φ w, hv, hw, mk_comp_star_eq]
  have h_eq : ψ.comp (starRingEnd E) = ψ := by rw [← hw, ← hvw, hv]
  exact C.cF_ne (C.resF ψ) (by rw [← C.resF_conj, h_eq])

/-- **PR `#1258` §5 (Contract #3 light-weight character-balance permutation):**
The permutation `σ ↦ mk (C.g^[C.t] (Φ σ))` on `InfinitePlace E`, swapping the fibre over `l` with
the fibre over `star l` for every prime `l` induced by `C.A` (arbitrary `t ≥ 1` and mixed-splitting
primes, zero `IsConjugatePartner` / `frobStep` assumption). -/
noncomputable def swapAtT : Equiv.Perm (InfinitePlace E) where
  toFun σ := InfinitePlace.mk (C.g^[C.t] (Φ σ))
  invFun σ := InfinitePlace.mk (C.g.symm^[C.t] (Φ σ))
  left_inv σ := by
    dsimp only
    have hL : Function.LeftInverse (⇑C.g.symm) (⇑C.g) := C.g.symm_apply_apply
    rcases eq_or_comp_star_of_mk_eq (mk_Φ (InfinitePlace.mk (C.g^[C.t] (Φ σ)))) with h | h
    · rw [h, hL.iterate C.t, mk_Φ]
    · rw [h, C.g_symm_iterate_conj, hL.iterate C.t, mk_comp_star_eq, mk_Φ]
  right_inv σ := by
    dsimp only
    have hR : Function.RightInverse (⇑C.g.symm) (⇑C.g) := C.g.apply_symm_apply
    rcases eq_or_comp_star_of_mk_eq (mk_Φ (InfinitePlace.mk (C.g.symm^[C.t] (Φ σ)))) with h | h
    · rw [h, hR.iterate C.t, mk_Φ]
    · rw [h, C.g_iterate_conj, hR.iterate C.t, mk_comp_star_eq, mk_Φ]

/-- **PR `#1258` §5 (Contract #3 light-weight balance swap):**
For every `τ ∈ C.A` with `l = placeOfEmb (ιₚ.comp (Φ τ))`, `C.swapAtT` bijectively exchanges
`{σ | ind σ = l}` and `{σ | ind σ = star l}` — valid for arbitrary `t ≥ 1`, arbitrary intermediate
CM word, and arbitrary mixed-splitting primes. -/
theorem swapAtT_inducedPlace_iff {τ : InfinitePlace E} (hτ : τ ∈ C.A) (σ : InfinitePlace E) :
    placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) ↔
      placeOfEmb (ιₚ.comp (Φ (C.swapAtT σ))) = star (placeOfEmb (ιₚ.comp (Φ τ))) := by
  have hτF : C.resF (Φ τ) = C.i₀ := ((C.mem_A_iff τ).1 hτ).1
  have h_not_in (ψ : E →+* ℂ) (hψ_mem : C.resF ψ ∈ C.nativeCMType)
      (h_flip : C.resF (C.g^[C.t] ψ) = C.cF (C.resF ψ)) :
      Φ (InfinitePlace.mk (C.g^[C.t] ψ)) = (C.g^[C.t] ψ).comp (starRingEnd E) := by
    rcases eq_or_comp_star_of_mk_eq (mk_Φ (InfinitePlace.mk (C.g^[C.t] ψ))) with h | h
    · exfalso
      have h_mem : C.resF (C.g^[C.t] ψ) ∈ C.nativeCMType :=
        (C.mem_range_Φ_iff _).1 ⟨InfinitePlace.mk (C.g^[C.t] ψ), h⟩
      rw [h_flip] at h_mem
      exact C.cF_notMem_nativeCMType_of_mem hψ_mem h_mem
    · exact h
  constructor
  · intro hσ
    obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 (Φ σ)).1 hσ
    have h_flip : C.resF (C.g^[C.t] (Φ σ)) = C.cF (C.resF (Φ σ)) := by
      rw [C.resF_iterate, hj, C.resF_iterate, hτF, ← Function.iterate_add_apply, add_comm C.t j,
        Function.iterate_add_apply, C.ht_hit, C.gF_iterate_comm_cF]
    have h_eq := h_not_in (Φ σ) ((C.mem_range_Φ_iff (Φ σ)).1 ⟨σ, rfl⟩) h_flip
    change placeOfEmb (ιₚ.comp (Φ (InfinitePlace.mk (C.g^[C.t] (Φ σ))))) = _
    rw [h_eq, ← RingHom.comp_assoc, placeOfEmb_comp_star, C.placeOfEmb_g_iterate, hσ]
  · intro hσ
    change placeOfEmb (ιₚ.comp (Φ (InfinitePlace.mk (C.g^[C.t] (Φ σ))))) = _ at hσ
    rcases eq_or_comp_star_of_mk_eq (mk_Φ (InfinitePlace.mk (C.g^[C.t] (Φ σ)))) with h | h
    · exfalso
      have h_ind_star : placeOfEmb (ιₚ.comp (Φ σ)) = star (placeOfEmb (ιₚ.comp (Φ τ))) := by
        rw [← C.placeOfEmb_g_iterate C.t (Φ σ), ← h, hσ]
      have h_conj_ind : placeOfEmb (ιₚ.comp ((Φ σ).comp (starRingEnd E))) =
          placeOfEmb (ιₚ.comp (Φ τ)) := by
        rw [← RingHom.comp_assoc, placeOfEmb_comp_star, h_ind_star, star_star]
      obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 _).1 h_conj_ind
      have h_res_σ : C.resF (Φ σ) = C.cF (C.gF^[j] C.i₀) := by
        have h1 := congrArg C.resF hj
        rw [C.resF_conj, C.resF_iterate, hτF] at h1
        simpa [C.cF_invol] using congrArg C.cF h1
      have h_flip : C.resF (C.g^[C.t] (Φ σ)) = C.cF (C.resF (Φ σ)) := by
        rw [C.resF_iterate, h_res_σ, C.gF_iterate_comm_cF, ← Function.iterate_add_apply,
          add_comm C.t j, Function.iterate_add_apply, C.ht_hit, C.gF_iterate_comm_cF,
          C.cF_invol]
      have h_mem : C.resF (C.g^[C.t] (Φ σ)) ∈ C.nativeCMType :=
        (C.mem_range_Φ_iff _).1 ⟨InfinitePlace.mk (C.g^[C.t] (Φ σ)), h⟩
      rw [h_flip] at h_mem
      exact C.cF_notMem_nativeCMType_of_mem ((C.mem_range_Φ_iff (Φ σ)).1 ⟨σ, rfl⟩) h_mem
    · rw [h, ← RingHom.comp_assoc, placeOfEmb_comp_star, C.placeOfEmb_g_iterate] at hσ
      exact star_injective hσ

/-- **PR `#1258` §4 (`p ≥ m`, `ceilLogLifts p = 1` regime):**
When `C.t = 1` and `C.o₀ = 1`, every infinite place `σ : InfinitePlace E` inducing the same prime
above `p` as some `τ ∈ C.A` belongs to `C.A` (zero `IsConjugatePartner` / `frobStep` assumption). -/
theorem mem_A_of_t_one_o₀_one (ht1 : C.t = 1) (ho1 : C.o₀ = 1)
    {τ : InfinitePlace E} (hτ : τ ∈ C.A) {σ : InfinitePlace E}
    (hσ : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) :
    σ ∈ C.A := by
  obtain ⟨hτF, hτC⟩ := (C.mem_A_iff τ).1 hτ
  obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 (Φ σ)).1 hσ
  have hgF_one : C.gF C.i₀ = C.cF C.i₀ := by simpa [ht1] using C.ht_hit
  have hgF_iter (n : ℕ) : C.gF^[n] C.i₀ = if Even n then C.i₀ else C.cF C.i₀ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hn : Even n
      · simp [hn, Nat.even_add_one, hgF_one]
      · simp [hn, Nat.even_add_one, C.gF_comm_cF, hgF_one, C.cF_invol]
  have h_resF : C.resF (Φ σ) = if Even j then C.i₀ else C.cF C.i₀ := by
    rw [hj, C.resF_iterate, hτF, hgF_iter]
  have hj_even : Even j := by
    by_contra hodd
    have h_mem : C.cF C.i₀ ∈ C.nativeCMType := by
      have h1 : C.resF (Φ σ) ∈ C.nativeCMType := (C.mem_range_Φ_iff (Φ σ)).1 ⟨σ, rfl⟩
      rwa [h_resF, ite_eq_right hodd] at h1
    exact C.cF_notMem_nativeCMType_of_mem (hτF ▸ (C.mem_range_Φ_iff (Φ τ)).1 ⟨τ, rfl⟩)
      (hτF.symm ▸ h_mem)
  have h_uq₀ : C.uq₀ = -1 := by
    have h1 : -C.uq₀ = 1 := orderOf_eq_one_iff.1 ho1
    exact neg_eq_iff_eq_neg.1 h1
  refine (C.mem_A_iff σ).2 ⟨by rwa [ite_eq_left hj_even] at h_resF, ?_⟩
  rw [hj, C.resCyc_iterate, map_mul, map_pow, C.unitsMap_uQ, hτC, mul_one, h_uq₀,
    hj_even.neg_one_pow]

/-- **PR `#1258` §4: no surviving `A`–`A` collision outside a full mark `Λ`.**
If `Λ` hits every `τ ∈ C.A` or its conjugate, then for any `τ ∈ C.A` with `ind τ ∉ Λ` and any
collision `Φ σ = (C.g^[e] (Φ τ)).comp (starRingEnd E)`, we have `ind σ ∈ Λ`. -/
lemma mem_fullMark_of_collision {Λ : Finset (FinPlace E)}
    (hfull : ∀ τ ∈ C.A, placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ ∨ star (placeOfEmb (ιₚ.comp (Φ τ))) ∈ Λ)
    {τ σ : InfinitePlace E} (hτ : τ ∈ C.A) (hτ_not : placeOfEmb (ιₚ.comp (Φ τ)) ∉ Λ)
    {e : ℕ} (hcoll : Φ σ = (C.g^[e] (Φ τ)).comp (starRingEnd E)) :
    placeOfEmb (ιₚ.comp (Φ σ)) ∈ Λ := by
  rw [hcoll, ← RingHom.comp_assoc, placeOfEmb_comp_star, C.placeOfEmb_g_iterate]
  exact (hfull τ hτ).resolve_left hτ_not

/-- **Referee audit item 4 (`referee-exceptional-cycle.md` §0):**
If `C.o₀` is odd (required for any collision), then `p ≡ -1 [MOD 2 ^ v₂(q₀)]`, and hence
`v₂(q₀) < u` (i.e. `2 ^ v₂(q₀) < 2 ^ u`, since `p ≢ -1 [MOD 2 ^ u]`). -/
theorem mod_two_pow_and_lt_of_odd_o₀ (ho_odd : Odd C.o₀) :
    (p : ZMod (2 ^ (q₀.factorization 2))) = -1 ∧ q₀.factorization 2 < u := by
  have h2v_dvd : 2 ^ (q₀.factorization 2) ∣ q₀ := Nat.ordProj_dvd q₀ 2
  have hv_ge : 2 ≤ q₀.factorization 2 := by
    have h4_le : 2 ^ 2 ∣ q₀ := by simpa using C.h4
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne q₀)).1 h4_le
  have hcop_q₀ : p.Coprime q₀ := C.hcop.coprime_dvd_right C.hq₀Q
  have hu_pow : C.uq₀ ^ C.o₀ = -1 := by
    have h1 : (-C.uq₀) ^ C.o₀ = 1 := pow_orderOf_eq_one _
    rw [neg_pow, ho_odd.neg_one_pow, neg_one_mul] at h1
    exact neg_eq_iff_eq_neg.1 h1
  have h_eq_neg : (p : ZMod (2 ^ (q₀.factorization 2))) = -1 := by
    by_contra h_ne
    exact pow_ne_neg_one_of_ne_neg_one_two_pow hv_ge h2v_dvd hcop_q₀ h_ne hu_pow
  refine ⟨h_eq_neg, ?_⟩
  by_contra h_ge
  push Not at h_ge
  have h_dvd : 2 ^ u ∣ 2 ^ (q₀.factorization 2) := pow_dvd_pow 2 h_ge
  have hcast := congrArg (ZMod.castHom h_dvd (ZMod (2 ^ u))) h_eq_neg
  rw [map_natCast, map_neg, map_one] at hcast
  exact C.hp_ne_neg hcast

end NativeCMCompositumData

/-- **Distinct `Q`-th roots of unity are separated in any ultrametric normed field `K` with
`‖(Q : K)‖ = 1` (PR `#1258` §2):** if `u ^ Q = 1`, `v ^ Q = 1`, and `‖u - v‖ < 1`, then `u = v`. -/
lemma _root_.New.eq_of_pow_eq_one_of_norm_sub_lt_one_of_coprime
    {K : Type*} [NormedField K] [IsUltrametricDist K] {Q : ℕ}
    (hQ : ‖(Q : K)‖ = 1) {u v : K} (hu : u ^ Q = 1) (hv : v ^ Q = 1)
    (h_lt : ‖u - v‖ < 1) : u = v := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hQ_ne] at hv; exact zero_ne_one hv
  have h_norm_one {z : K} (hz : z ^ Q = 1) : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ Q = 1 := by rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hQ_ne).1 hpow
  set w : K := u / v
  have hw_pow : w ^ Q = 1 := by rw [div_pow, hu, hv, div_one]
  have hw_norm : ‖w‖ = 1 := h_norm_one hw_pow
  have hw_sub : ‖w - 1‖ < 1 := by
    have h1 : w - 1 = (u - v) / v := by simp [w, sub_div, div_self hv_ne]
    rw [h1, norm_div, h_norm_one hv, div_one]
    exact h_lt
  by_contra huv
  have hw_ne : w ≠ 1 := fun h1 ↦ huv (by simpa [w, div_eq_one_iff_eq hv_ne] using h1)
  set d : ℕ := orderOf w
  have hd_dvd : d ∣ Q := orderOf_dvd_of_pow_eq_one hw_pow
  have h_geom : ∑ k ∈ range d, w ^ k = 0 := by
    have hmul : (w - 1) * ∑ k ∈ range d, w ^ k = 0 := by
      rw [mul_comm, geom_sum_mul, pow_orderOf_eq_one, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hw_ne)
  have h_d_eq : (d : K) = ∑ k ∈ range d, (1 - w ^ k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      h_geom, sub_zero]
  have h_term (k : ℕ) : ‖1 - w ^ k‖ < 1 := by
    calc ‖(1 : K) - w ^ k‖ = ‖(1 : K) ^ k - w ^ k‖ := by rw [one_pow]
      _ ≤ ‖(1 : K) - w‖ := New.norm_pow_sub_pow_le k (by simp) hw_norm.le
      _ = ‖w - 1‖ := norm_sub_rev _ _
      _ < 1 := hw_sub
  have h_sum_lt : ∀ s : Finset ℕ, ‖∑ k ∈ s, ((1 : K) - w ^ k)‖ < 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h_term k) ih)
  have h_lt1 : ‖(d : K)‖ < 1 := h_d_eq ▸ h_sum_lt (range d)
  obtain ⟨m, hm⟩ := hd_dvd
  have h_ge1 : 1 ≤ ‖(d : K)‖ := by
    have hmul : ‖(d : K)‖ * ‖(m : K)‖ = 1 := by
      rw [← norm_mul, ← Nat.cast_mul, ← hm, hQ]
    calc (1 : ℝ) = ‖(d : K)‖ * ‖(m : K)‖ := hmul.symm
      _ ≤ ‖(d : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one K m) (norm_nonneg _)
      _ = ‖(d : K)‖ := mul_one _
  linarith

private lemma exists_cycCoord {E : Type} [Field E] {Q : ℕ} [NeZero Q] {ζ : E} {ζ₀ : ℂ}
    (hζ : IsPrimitiveRoot ζ Q) (hζ₀ : IsPrimitiveRoot ζ₀ Q) (σ : E →+* ℂ) :
    ∃ c : (ZMod Q)ˣ, σ ζ = ζ₀ ^ (c : ZMod Q).val := by
  have hσ : IsPrimitiveRoot (σ ζ) Q := hζ.map_of_injective σ.injective
  obtain ⟨m, hm_lt, hm_eq⟩ := hζ₀.eq_pow_of_pow_eq_one hσ.pow_eq_one
  have hm_cop : m.Coprime Q := (hζ₀.pow_iff_coprime (NeZero.pos Q) m).1 (hm_eq.symm ▸ hσ)
  refine ⟨ZMod.unitOfCoprime m hm_cop, ?_⟩
  have hval : ((ZMod.unitOfCoprime m hm_cop : (ZMod Q)ˣ) : ZMod Q).val = m := by
    change (m : ZMod Q).val = m
    exact ZMod.val_natCast_of_lt hm_lt
  rw [hval, hm_eq]

/-- Canonical cyclotomic coordinate `(E →+* ℂ) → (ZMod Q)ˣ` attached to a primitive `Q`-th root
`ζ : E` and a reference primitive `Q`-th root `ζ₀ : ℂ`: the unique unit `c` with
`σ ζ = ζ₀ ^ (c : ZMod Q).val`. -/
noncomputable def cycCoord {E : Type} [Field E] {Q : ℕ} [NeZero Q] {ζ : E} {ζ₀ : ℂ}
    (hζ : IsPrimitiveRoot ζ Q) (hζ₀ : IsPrimitiveRoot ζ₀ Q) (σ : E →+* ℂ) : (ZMod Q)ˣ :=
  (exists_cycCoord hζ hζ₀ σ).choose

lemma cycCoord_spec {E : Type} [Field E] {Q : ℕ} [NeZero Q] {ζ : E} {ζ₀ : ℂ}
    (hζ : IsPrimitiveRoot ζ Q) (hζ₀ : IsPrimitiveRoot ζ₀ Q) (σ : E →+* ℂ) :
    σ ζ = ζ₀ ^ ((cycCoord hζ hζ₀ σ : (ZMod Q)ˣ) : ZMod Q).val :=
  (exists_cycCoord hζ hζ₀ σ).choose_spec

lemma cycCoord_eq_iff {E : Type} [Field E] {Q : ℕ} [NeZero Q] {ζ : E} {ζ₀ : ℂ}
    (hζ : IsPrimitiveRoot ζ Q) (hζ₀ : IsPrimitiveRoot ζ₀ Q) (σ : E →+* ℂ) (c : (ZMod Q)ˣ) :
    cycCoord hζ hζ₀ σ = c ↔ σ ζ = ζ₀ ^ (c : ZMod Q).val := by
  constructor
  · rintro rfl; exact cycCoord_spec hζ hζ₀ σ
  · intro h_eq
    apply Units.ext
    have hpow : ζ₀ ^ ((cycCoord hζ hζ₀ σ : (ZMod Q)ˣ) : ZMod Q).val = ζ₀ ^ (c : ZMod Q).val :=
      (cycCoord_spec hζ hζ₀ σ).symm.trans h_eq
    have hval : ((cycCoord hζ hζ₀ σ : (ZMod Q)ˣ) : ZMod Q).val = (c : ZMod Q).val :=
      hζ₀.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow
    exact ZMod.val_injective Q hval

/-- **Literal field-compositum constructor for `ERH.NativeCMCompositumData` (PR `#1258` §§2–3):**
For ANY CM field compositum `E = F(ζ_Q)` (`Algebra.adjoin F {ζ} = ⊤`, `IsPrimitiveRoot ζ Q`,
`star ζ = ζ⁻¹`, `F` a CM subfield with `[IsCMField F]`), with **NO linear disjointness**,
**NO Galoisness of `F`**, **NO `g_zeta` hypothesis**, and **NO `joint_injective` hypothesis**:
- `(g σ) ζ = (σ ζ) ^ p` is PROVED from `g_frob_congr` + `p.Coprime Q`;
- `resCyc := cycCoord hζ hζ₀` is CONSTRUCTED and `resCyc_g`, `resCyc_conj` are PROVED;
- `joint_injective` is PROVED directly from `Algebra.adjoin F {ζ} = ⊤`;
- `cF := (·.comp (starRingEnd F))` is CONSTRUCTED with `cF_invol`, `cF_ne`, `resF_conj` PROVED. -/
noncomputable def NativeCMCompositumData.of_fieldCompositum
    {E F : Type} [Field E] [CMType E] [Field F] [NumberField F] [IsCMField F] [Algebra F E]
    {p q₀ Q u s : ℕ} [hp : Fact p.Prime] [PadicPlace p] [NeZero q₀] [NeZero Q]
    (h_star_alg : ∀ x : F, star (algebraMap F E x) = algebraMap F E (star x))
    {ζ : E} (hζ : IsPrimitiveRoot ζ Q) (hζ_star : star ζ = ζ⁻¹)
    (h_gen : Algebra.adjoin F ({ζ} : Set E) = ⊤)
    {ζ₀ : ℂ} (hζ₀ : IsPrimitiveRoot ζ₀ Q)
    (g : Equiv.Perm (E →+* ℂ))
    (g_conj : ∀ σ : E →+* ℂ, g (σ.comp (starRingEnd E)) = (g σ).comp (starRingEnd E))
    (g_frob_lt_one : ∀ (σ : E →+* ℂ) (x : 𝓞 E), ‖ιₚ ((g σ) x - σ x ^ p)‖ < 1)
    (gF : Equiv.Perm (F →+* ℂ))
    (gF_comm_star : ∀ f : F →+* ℂ, gF (f.comp (starRingEnd F)) = (gF f).comp (starRingEnd F))
    (resF_g : ∀ σ : E →+* ℂ, (g σ).comp (algebraMap F E) = gF (σ.comp (algebraMap F E)))
    (nativeCMType : Set (F →+* ℂ))
    (mem_range_Φ_iff : ∀ σ : E →+* ℂ, σ ∈ Set.range (Φ (E := E)) ↔ σ.comp (algebraMap F E) ∈ nativeCMType)
    (hcop : p.Coprime Q) (h4 : 4 ∣ q₀) (hq₀Q : q₀ ∣ Q) (h2s : 2 ^ s ∣ Q)
    (hu : 2 ≤ u) (hus : 2 * u - 1 ≤ s)
    (hp_ne_one : (p : ZMod (2 ^ u)) ≠ 1) (hp_ne_neg : (p : ZMod (2 ^ u)) ≠ -1)
    (i₀ : F →+* ℂ) (i₀_mem : i₀ ∈ nativeCMType)
    (t : ℕ) (ht_pos : 0 < t) (ht_hit : gF^[t] i₀ = i₀.comp (starRingEnd F))
    (ht_min : ∀ k, 0 < k → k < t → gF^[k] i₀ ≠ i₀.comp (starRingEnd F))
    (A : Finset (InfinitePlace E))
    (mem_A_iff : ∀ σ : InfinitePlace E,
      σ ∈ A ↔ (Φ σ).comp (algebraMap F E) = i₀ ∧ ZMod.unitsMap hq₀Q (cycCoord hζ hζ₀ (Φ σ)) = 1)
    (B : Finset (InfinitePlace E))
    (mem_B_imp : ∀ σ : InfinitePlace E,
      σ ∈ B → (Φ σ).comp (algebraMap F E) = i₀ ∧ ZMod.unitsMap hq₀Q (cycCoord hζ hζ₀ (Φ σ)) = -1)
    (unramified_of_mem_A : ∀ τ ∈ A, (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ = 1)
    (g_frob_congr_of_mem_A :
      ∀ {τ : InfinitePlace E}, τ ∈ A → ∀ (k : ℕ) (x : 𝓞 E),
        ‖ιₚ ((g (g^[k] (Φ τ))) x - (g^[k] (Φ τ)) x ^ p)‖ ≤ ‖ιₚ (p : ℂ)‖) :
    NativeCMCompositumData E p q₀ Q u s := by
  let cF : Equiv.Perm (F →+* ℂ) :=
    { toFun f := f.comp (starRingEnd F)
      invFun f := f.comp (starRingEnd F)
      left_inv f := RingHom.ext fun x ↦ by simp [RingHom.comp_apply]
      right_inv f := RingHom.ext fun x ↦ by simp [RingHom.comp_apply] }
  have hcF_ne (f : F →+* ℂ) : cF f ≠ f := fun h ↦ by
    have h_conj : ComplexEmbedding.conjugate f = f.comp (starRingEnd F) :=
      RingHom.ext fun x ↦ by
        change starRingEnd ℂ (f x) = f (star x)
        rw [map_star_complex]; rfl
    have h_not_real : ¬(InfinitePlace.mk f).IsReal :=
      InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk f))
    exact h_not_real (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 (h_conj.trans h)))
  have hζ_int : IsIntegral ℤ ζ := IsIntegral.of_pow (NeZero.pos Q) (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let ζO : 𝓞 E := ⟨ζ, hζ_int⟩
  have hg_zeta (σ : E →+* ℂ) : (g σ) ζ = (σ ζ) ^ p := by
    have hu : (ιₚ ((g σ) ζ)) ^ Q = 1 := by rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one]
    have hv : (ιₚ ((σ ζ) ^ p)) ^ Q = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm p Q, pow_mul, ← map_pow, hζ.pow_eq_one, map_one, one_pow,
        map_one]
    exact ιₚ.injective <| New.eq_of_pow_eq_one_of_norm_sub_lt_one_of_coprime
      (hcop.norm_natCast_eq_one ℂ_[p]) hu hv (by rw [← map_sub]; exact g_frob_lt_one σ ζO)
  have hpow_mod {a b : ℕ} (hab : (a : ZMod Q) = (b : ZMod Q)) : ζ₀ ^ a = ζ₀ ^ b := by
    have hmod : a ≡ b [MOD Q] := (ZMod.natCast_eq_natCast_iff a b Q).1 hab
    rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod b Q, pow_add, pow_add, pow_mul, pow_mul,
      hζ₀.pow_eq_one, one_pow, one_pow, one_mul, one_mul, hmod]
  refine
    { NativeEmb := F →+* ℂ
      gF := gF
      cF := cF
      gF_comm_cF := gF_comm_star
      cF_invol := fun f ↦ RingHom.ext fun x ↦ by simp [cF, RingHom.comp_apply]
      cF_ne := hcF_ne
      nativeCMType := nativeCMType
      g := g
      g_conj := g_conj
      g_frob_lt_one := g_frob_lt_one
      resF := fun σ ↦ σ.comp (algebraMap F E)
      resF_g := resF_g
      resF_conj := fun σ ↦ RingHom.ext fun x ↦ by
        simp [cF, RingHom.comp_apply, starRingEnd_apply, h_star_alg]
      mem_range_Φ_iff := mem_range_Φ_iff
      resCyc := cycCoord hζ hζ₀
      hcop := hcop
      resCyc_g := fun σ ↦ by
        rw [cycCoord_eq_iff, hg_zeta, cycCoord_spec hζ hζ₀ σ, ← pow_mul]
        refine hpow_mod ?_
        push_cast
        simp [mul_comm]
      resCyc_conj := fun σ ↦ by
        rw [cycCoord_eq_iff]
        have h1 : (σ.comp (starRingEnd E)) ζ = (σ ζ)⁻¹ := by
          rw [RingHom.comp_apply, starRingEnd_apply, hζ_star, map_inv₀]
        rw [h1, cycCoord_spec hζ hζ₀ σ]
        apply mul_right_cancel₀ (pow_ne_zero _ (hζ₀.ne_zero (NeZero.ne Q)))
        rw [inv_mul_cancel₀ (pow_ne_zero _ (hζ₀.ne_zero (NeZero.ne Q))), ← pow_add]
        have h_zero : (((((-(cycCoord hζ hζ₀ σ) : (ZMod Q)ˣ) : ZMod Q).val +
            ((cycCoord hζ hζ₀ σ : (ZMod Q)ˣ) : ZMod Q).val : ℕ) : ZMod Q)) = ((0 : ℕ) : ZMod Q) := by
          push_cast
          simp
        simpa using (hpow_mod h_zero).symm
      joint_injective := fun σ₁ σ₂ h_eq ↦ by
        have hF : σ₁.comp (algebraMap F E) = σ₂.comp (algebraMap F E) := congrArg Prod.fst h_eq
        have hC : cycCoord hζ hζ₀ σ₁ = cycCoord hζ hζ₀ σ₂ := congrArg Prod.snd h_eq
        have hζ_eq : σ₁ ζ = σ₂ ζ := by rw [cycCoord_spec hζ hζ₀ σ₁, cycCoord_spec hζ hζ₀ σ₂, hC]
        let eqS : Subalgebra F E :=
          { carrier := {x : E | σ₁ x = σ₂ x}
            mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
            add_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
            algebraMap_mem' a := RingHom.congr_fun hF a }
        have hle : Algebra.adjoin F ({ζ} : Set E) ≤ eqS := by
          rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hζ_eq
        exact RingHom.ext fun x ↦ hle (h_gen.symm ▸ Algebra.mem_top)
      h4 := h4
      hq₀Q := hq₀Q
      h2s := h2s
      hu := hu
      hus := hus
      hp_ne_one := hp_ne_one
      hp_ne_neg := hp_ne_neg
      i₀ := i₀
      i₀_mem := i₀_mem
      t := t
      ht_pos := ht_pos
      ht_hit := ht_hit
      ht_min := ht_min
      A := A
      mem_A_iff := mem_A_iff
      B := B
      mem_B_imp := mem_B_imp
      unramified_of_mem_A := unramified_of_mem_A
      g_frob_congr_of_mem_A := g_frob_congr_of_mem_A }

private lemma norm_le_inv_of_norm_lt_one_of_inertia_fixed {p : ℕ} [Fact p.Prime]
    {x : PadicAlgCl p} (hx : ‖x‖ < 1)
    (hfix : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), g x = x) :
    ‖x‖ ≤ (p : ℝ)⁻¹ := by
  by_cases hx_ne : x = 0
  · simp [hx_ne]
  have h_p_pos : 0 < valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val := by
    simp [valuationVia, Valuation.pos_iff, NeZero.ne]
  have h_p_lt : valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val < 1 :=
    Selmer.isUniformiser_ell.valuationVia_lt_one
  obtain ⟨n, hn⟩ := isLocalGalois_padic.exists_ordRat_eq_intCast
    (x := Additive.ofMul (Units.mk0 x hx_ne)) fun g hg ↦ DiscreteUnits.ext (hfix g hg)
  have h_val : (intQpBar p).valuation x =
      valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ n := by
    simpa using (Selmer.isUniformiser_ell.valuation_pow_eq_zpow_iff_mul_ordRat_eq isLocalGalois_padic
      (x := Additive.ofMul (Units.mk0 x hx_ne)) 1 n).mpr (by simpa using hn)
  have h_lt : (intQpBar p).valuation x < 1 := Selmer.valuation_intQpBar_lt_one_iff.2 hx
  have hn_pos : 1 ≤ n := by
    by_contra h_le
    push Not at h_le
    have hn0 : n ≤ 0 := by omega
    have h_ge : 1 ≤ valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ n := by
      rcases eq_or_lt_of_le hn0 with rfl | hlt
      · simp
      · exact ((one_lt_zpow_iff_right_of_lt_one₀ h_p_pos h_p_lt).2 hlt).le
    exact not_lt_of_ge h_ge (h_val ▸ h_lt)
  have h_le : (intQpBar p).valuation x ≤
      valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val := by
    rw [h_val]
    calc valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ n
        ≤ valuationVia ℚ_[p] (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val ^ (1 : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ h_p_pos h_p_lt.le hn_pos
      _ = _ := zpow_one _
  have h_norm : ‖x‖ ≤ ‖(p : PadicAlgCl p)‖ :=
    (Selmer.valuation_intQpBar_le_iff x (p : PadicAlgCl p)).1 (by simpa [valuationVia] using h_le)
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends] at h_norm
  simpa using h_norm

/-- For `σ : D.Φ`, the restriction of `Φ σ` to `P.F = kBase(√−δ)` equals the canonical inclusion
`P.F.val.toRingHom` if and only if `σ` lies in the base row `P.placeRow D.towerExp σ = P.basePlace`. -/
lemma _root_.New.Data.comp_algebraMap_F_eq_val_iff_placeRow_eq_basePlace
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} (σ : D.Φ) :
    (Φ σ).comp (algebraMap P.F D.E) = P.F.val.toRingHom ↔
      P.placeRow D.towerExp σ = P.basePlace := by
  constructor
  · intro hEq
    have h1 : (Φ σ).comp (algebraMap kBase D.E) = P.baseEmb := by
      ext a
      have h_app := RingHom.congr_fun hEq (algebraMap kBase P.F a)
      change Φ σ (algebraMap kBase D.E a) = P.F.val.toRingHom (algebraMap kBase P.F a)
      simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply kBase P.F D.E] using h_app
    rw [Parameters.placeRow, ← mk_Φ σ, InfinitePlace.comap_mk, h1, Parameters.baseEmb,
      InfinitePlace.mk_embedding]
  · intro hrow
    have h_on_k : ((Φ σ).comp (algebraMap P.F D.E)).comp (algebraMap kBase P.F) =
        P.F.val.toRingHom.comp (algebraMap kBase P.F) := by
      ext a
      change Φ σ (algebraMap kBase D.E a) = P.basePlace.embedding a
      rw [← RingHom.comp_apply, ← P.placeRow_embedding D.towerExp σ, hrow]
    have h_sq : ((Φ σ).comp (algebraMap P.F D.E) P.rF) ^ 2 = (P.F.val.toRingHom P.rF) ^ 2 := by
      rw [← map_pow, ← map_pow, P.rF_sq, map_neg, map_neg]
      exact congrArg Neg.neg (RingHom.congr_fun h_on_k (P.δ : kBase))
    have h_pos1 : 0 < ((Φ σ).comp (algebraMap P.F D.E) P.rF).im := P.phi_rE_im_pos D.towerExp σ
    have h_pos2 : 0 < (P.F.val.toRingHom P.rF).im := by
      change 0 < P.sqrtNegDeltaC.im
      simpa [Parameters.sqrtNegDeltaC] using Real.sqrt_pos.2 (P.δ_totPos P.baseEmb)
    have h_rF : (Φ σ).comp (algebraMap P.F D.E) P.rF = P.F.val.toRingHom P.rF := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_sq with h1 | h2
      · exact h1
      · exfalso; have := congrArg Complex.im h2; rw [Complex.neg_im] at this; linarith
    let eqF : Subalgebra kBase P.F :=
      { carrier := {x : P.F | (Φ σ).comp (algebraMap P.F D.E) x = P.F.val.toRingHom x}
        mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
        add_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
        algebraMap_mem' a := RingHom.congr_fun h_on_k a }
    have hle : Algebra.adjoin kBase ({P.rF} : Set P.F) ≤ eqF := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact h_rF
    exact RingHom.ext fun x ↦ hle (P.adjoin_rF_eq_top.symm ▸ Algebra.mem_top)

/-- **Unconditional intrinsic-host `ERH.NativeCMCompositumData` constructor (PR `#1258` §§2–3):**
For EVERY totally real base field `kBase`, `P : Parameters kBase`, `D : Data P`, and rational prime
`p` such that:
- `P.quadChar (primeBelow P.basePlace).asIdeal = -1` (the base prime `𝔮_ι` is inert in `P.F / kBase`),
- `¬D.IsPlusMinusOneModLifts p` (`p ≢ ±1 mod m`),

constructs `ERH.NativeCMCompositumData D.E p P.q₀ D.q₁ (Nat.log 2 D.m) (D.towerExp + 1)` directly
from the true arithmetic Frobenius `frobAtGal (galoisClosureC D.E)` via `of_fieldCompositum` —
with **ZERO `p ≠ P.d`, ZERO `IsConjugatePartner`, ZERO `HasStandardDataDivisibility`, ZERO
`Odd (D.baseInertiaDeg p)`, ZERO Galoisness of `P.F`, and ZERO linear disjointness** (works at
arbitrary `t = D.baseInertiaDeg p ≥ 1`, arbitrary mixed-splitting primes in `P.F / kBase`, and even
inert `𝔮_ι ≠ (δ)` above `p = P.d`). Strictly supersedes the deleted global-`hcp` constructors
`ERH.nativeCMCompositumData_of_isExceptional{,_o₀,_h,_D}` and
`New.Data.IsExceptional.hasExceptionalOrbits`. -/
noncomputable def nativeCMCompositumData_of_quadChar
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {p : ℕ} [hq : Fact p.Prime] [PadicPlace p]
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (h_not_pm : ¬D.IsPlusMinusOneModLifts p) :
    NativeCMCompositumData D.E p P.q₀ D.q₁ (Nat.log 2 D.m) (D.towerExp + 1) := by
  classical
  have hq_mem : primeBelow P.basePlace (p := p) ∈ finPlacesAbove kBase p :=
    (mem_finPlacesAbove_iff hq.out).2 (natCast_mem_primeBelow P.basePlace)
  have hq_ne : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1 := by
    rw [h_inert]; norm_num
  have hp_not_dvd_q₁ : ¬p ∣ D.q₁ := P.not_dvd_q₁_of_quadChar_ne_one hq.out hq_mem hq_ne
  have hcop : p.Coprime D.q₁ := hq.out.coprime_iff_not_dvd.2 hp_not_dvd_q₁
  have hp_not_dvd_discr_k : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    P.not_dvd_discr_of_quadChar_ne_one hq.out hq_mem hq_ne
  have hp_ne_two : p ≠ 2 := fun h2 ↦
    hp_not_dvd_q₁ (h2 ▸ (((by norm_num : 2 ∣ 18480).trans P.dvd_18480).trans
      (P.q₀.dvd_mul_right _)))
  have h_norm_2_C : ‖ιₚ (2 : ℂ)‖ = 1 := by
    have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [h2, map_natCast]
    exact ((p.coprime_primes hq.out Nat.prime_two).2 hp_ne_two).norm_natCast_eq_one ℂ_[p]
  have h_norm_2 : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← norm_algebraMap' ℂ_[p], map_ofNat]
    exact ((p.coprime_primes hq.out Nat.prime_two).2 hp_ne_two).norm_natCast_eq_one ℂ_[p]
  have h_norm_p_C : ‖ιₚ (p : ℂ)‖ = (p : ℝ)⁻¹ := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap' ℂ_[p], Padic.norm_p]
  have h_norm_rF_i₀ : ‖ιₚ (P.F.val.toRingHom P.rF)‖ = 1 := by
    have h1 := (P.norm_phi_rE_eq_one_iff_quadChar_ne_zero (P.basePlaceE D.towerExp)).2
      (by rw [P.placeRow_basePlaceE, h_inert]; norm_num)
    have h_eq : Φ (P.basePlaceE D.towerExp) (P.rE D.towerExp) = P.F.val.toRingHom P.rF := by
      rw [Parameters.rE, P.embOfPlace_basePlaceE D.towerExp]
      exact AlgHom.commutes (IsAlgClosed.lift : D.E →ₐ[P.F] ℂ) P.rF
    rwa [h_eq] at h1
  let L := galoisClosureC D.E
  let frobL : Gal(L / ℚ) := frobAtGal L
  have h_star_alg (x : P.F) : star (algebraMap P.F D.E x) = algebraMap P.F D.E (star x) := by
    apply (Φ (P.basePlaceE D.towerExp)).injective
    rw [map_star_complex]
    exact (map_star_complex ((Φ (P.basePlaceE D.towerExp)).comp (algebraMap P.F D.E)) x).symm
  -- True arithmetic Frobenius `g` on `D.E →+* ℂ` via `frobAtGal (galoisClosureC D.E)`.
  let g : Equiv.Perm (D.E →+* ℂ) :=
    { toFun σ := L.val.toRingHom.comp (frobL.toRingHom.comp (toGaloisClosureC D.E σ).toRingHom)
      invFun σ := L.val.toRingHom.comp (frobL.symm.toRingHom.comp (toGaloisClosureC D.E σ).toRingHom)
      left_inv σ := by
        ext x
        change (frobL.symm (toGaloisClosureC D.E _ x) : ℂ) = σ x
        rw [show toGaloisClosureC D.E _ x = frobL (toGaloisClosureC D.E σ x) from Subtype.ext rfl,
          frobL.symm_apply_apply]
        rfl
      right_inv σ := by
        ext x
        change (frobL (toGaloisClosureC D.E _ x) : ℂ) = σ x
        rw [show toGaloisClosureC D.E _ x = frobL.symm (toGaloisClosureC D.E σ x) from Subtype.ext rfl,
          frobL.apply_symm_apply]
        rfl }
  have hg_frob_lt_one (σ : D.E →+* ℂ) (x : 𝓞 D.E) : ‖ιₚ ((g σ) x - σ x ^ p)‖ < 1 := by
    let xL : 𝓞 L := ⟨toGaloisClosureC D.E σ (x : D.E),
      x.2.map (toGaloisClosureC D.E σ).toRingHom.toIntAlgHom⟩
    exact frobAtGal_spec L xL
  -- Local unramifiedness in `PadicAlgCl p`: any `e₀ : D.E →+* PadicAlgCl p` with `‖e₀ (P.rE)‖ = 1`
  -- is fixed pointwise by the inertia group `inertiaGroup (Gp p) (intQpBar p)`.
  have h_inertia_fix (e₀ : D.E →+* PadicAlgCl p) (he₀_norm : ‖e₀ (P.rE D.towerExp)‖ = 1)
      (γ : Gp p) (hγ : γ ∈ inertiaGroup (Gp p) (intQpBar p)) :
      ∀ y : D.E, γ (e₀ y) = e₀ y := by
    have hγ_k (a : kBase) : γ (e₀ (algebraMap kBase D.E a)) = e₀ (algebraMap kBase D.E a) :=
      Selmer.apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hp_not_dvd_discr_k
        (e₀.comp (algebraMap kBase D.E)) hγ a
    have _ : ThePrime p := ⟨⟩
    have hγ_zeta : γ (e₀ (P.ζ D.towerExp)) = e₀ (P.ζ D.towerExp) :=
      Selmer.apply_eq_self_of_mem_inertiaGroup hp_not_dvd_q₁ hγ (e₀ (P.ζ D.towerExp))
        (by rw [← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one])
    have hrE_sq : (P.rE D.towerExp) ^ 2 = -algebraMap kBase D.E (P.δ : kBase) := by
      rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg,
        ← IsScalarTower.algebraMap_apply kBase P.F D.E]
    have hγ_rE_sq : (γ (e₀ (P.rE D.towerExp))) ^ 2 = (e₀ (P.rE D.towerExp)) ^ 2 := by
      rw [← map_pow, ← map_pow e₀, hrE_sq, map_neg, map_neg, hγ_k (P.δ : kBase)]
    have hγ_rE : γ (e₀ (P.rE D.towerExp)) = e₀ (P.rE D.towerExp) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hγ_rE_sq with hplus | hminus
      · exact hplus
      · exfalso
        have hmem : e₀ (P.rE D.towerExp) ∈ intQpBar p := by
          change ‖e₀ (P.rE D.towerExp)‖ ≤ 1; exact he₀_norm.le
        have hval_lt : (intQpBar p).valuation (γ (e₀ (P.rE D.towerExp)) - e₀ (P.rE D.towerExp)) < 1 := by
          simpa [pow_one] using
            hγ.valuation_sub_pow_lt_one ((ValuationSubring.valuation_le_one_iff (intQpBar p) _).2 hmem)
        have hsub : γ (e₀ (P.rE D.towerExp)) - e₀ (P.rE D.towerExp) = -(2 * e₀ (P.rE D.towerExp)) := by
          rw [hminus]; ring
        have hnorm_sub : ‖γ (e₀ (P.rE D.towerExp)) - e₀ (P.rE D.towerExp)‖ = 1 := by
          rw [hsub, norm_neg, norm_mul, h_norm_2, he₀_norm, mul_one]
        have h_inv_mem : (γ (e₀ (P.rE D.towerExp)) - e₀ (P.rE D.towerExp))⁻¹ ∈ intQpBar p := by
          change ‖(γ (e₀ (P.rE D.towerExp)) - e₀ (P.rE D.towerExp))⁻¹‖ ≤ 1
          rw [norm_inv, hnorm_sub, inv_one]
        have h_ge : 1 ≤ (intQpBar p).valuation (γ (e₀ (P.rE D.towerExp)) - e₀ (P.rE D.towerExp)) := by
          have h1 := (ValuationSubring.valuation_le_one_iff (intQpBar p) _).2 h_inv_mem
          rw [map_inv₀] at h1
          have hne : (intQpBar p).valuation (γ (e₀ (P.rE D.towerExp)) - e₀ (P.rE D.towerExp)) ≠ 0 := by
            rw [Valuation.ne_zero_iff]
            exact norm_ne_zero_iff.1 (by rw [hnorm_sub]; exact one_ne_zero)
          exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h1
        exact not_lt_of_ge h_ge hval_lt
    exact P.ringHom_ext_of_k_sqrt_root D.towerExp P.isPrimitiveRoot_zeta
      (h₁ := γ.toRingHom.comp e₀) (h₂ := e₀) hγ_k
      (by simpa [Parameters.coe_rEInt] using hγ_rE) hγ_zeta
  -- True arithmetic Frobenius `gF` on `P.F →+* ℂ` via the same `L = galoisClosureC D.E`.
  have h_mem_L_F (f : P.F →+* ℂ) (x : P.F) : f x ∈ L := by
    let : Algebra P.F ℂ := f.toAlgebra
    let σ : D.E →ₐ[P.F] ℂ := IsAlgClosed.lift
    have h_eq : σ (algebraMap P.F D.E x) = f x := σ.commutes x
    exact h_eq ▸ mem_galoisClosureC D.E σ.toRingHom (algebraMap P.F D.E x)
  let toL_F (f : P.F →+* ℂ) : P.F →ₐ[ℚ] L :=
    f.toRatAlgHom.codRestrict L.toSubalgebra (h_mem_L_F f)
  let gF : Equiv.Perm (P.F →+* ℂ) :=
    { toFun f := L.val.toRingHom.comp (frobL.toRingHom.comp (toL_F f).toRingHom)
      invFun f := L.val.toRingHom.comp (frobL.symm.toRingHom.comp (toL_F f).toRingHom)
      left_inv f := by
        ext x
        change (frobL.symm (toL_F _ x) : ℂ) = f x
        rw [show toL_F _ x = frobL (toL_F f x) from Subtype.ext rfl, frobL.symm_apply_apply]
        rfl
      right_inv f := by
        ext x
        change (frobL (toL_F _ x) : ℂ) = f x
        rw [show toL_F _ x = frobL.symm (toL_F f x) from Subtype.ext rfl, frobL.apply_symm_apply]
        rfl }
  have hgF_iter (j : ℕ) (f : P.F →+* ℂ) :
      gF^[j] f = L.val.toRingHom.comp ((frobL ^ j).toRingHom.comp (toL_F f).toRingHom) := by
    induction j with
    | zero => ext x; rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, _root_.pow_succ']
      ext x
      change (frobL (toL_F _ x) : ℂ) = ((frobL * frobL ^ j) (toL_F f x) : ℂ)
      rw [show toL_F _ x = (frobL ^ j) (toL_F f x) from Subtype.ext rfl]
      rfl
  -- Restriction of `gF^[j] i₀` to `kBase` equals `(frobPlace kBase j P.basePlace).embedding`.
  have hgF_iter_k (j : ℕ) :
      (gF^[j] P.F.val.toRingHom).comp (algebraMap kBase P.F) =
        (frobPlace kBase (p := p) j P.basePlace).embedding := by
    let Fk := galoisClosureC kBase
    let e₁ : kBase →+* PadicAlgCl p :=
      (padicEmbOfPlace L).toRingHom.comp
        (((frobL ^ j).toAlgHom.comp (toL_F P.F.val.toRingHom)).toRingHom.comp (algebraMap kBase P.F))
    let e₂ : kBase →+* PadicAlgCl p :=
      (padicEmbOfPlace Fk).toRingHom.comp
        (toGaloisClosureC kBase (frobPlace kBase (p := p) j P.basePlace).embedding).toRingHom
    have h_cong (a : 𝓞 kBase) : (intQpBar p).valuation (e₁ a - e₂ a) < 1 := by
      have h_norm_lt : ‖e₁ a - e₂ a‖ < 1 := by
        rw [← norm_algebraMap' ℂ_[p] (e₁ a - e₂ a), map_sub]
        have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ a) =
            ιₚ ((gF^[j] P.F.val.toRingHom) (algebraMap kBase P.F a)) := by
          rw [hgF_iter]; exact algebraMap_padicEmbOfPlace L _
        have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ a) =
            ιₚ ((frobPlace kBase (p := p) j P.basePlace).embedding (a : kBase)) :=
          algebraMap_padicEmbOfPlace Fk _
        rw [hm1, hm2, ← map_sub]
        let aL : 𝓞 L := ⟨toL_F P.F.val.toRingHom (algebraMap kBase P.F a),
          a.2.map ((toL_F P.F.val.toRingHom).toRingHom.comp (algebraMap kBase P.F)).toIntAlgHom⟩
        have hL_frob : ‖ιₚ ((gF^[j] P.F.val.toRingHom) (algebraMap kBase P.F a) -
            (P.basePlace.embedding (a : kBase)) ^ (p ^ j))‖ < 1 := by
          have h1 := frobAtGal_pow_spec L j aL
          have hval : (aL : ℂ) = P.basePlace.embedding (a : kBase) := rfl
          have hφ : ((frobL ^ j) (aL : L) : ℂ) = (gF^[j] P.F.val.toRingHom) (algebraMap kBase P.F a) := by
            rw [hgF_iter]; rfl
          rw [hval, hφ] at h1
          exact h1
        let aF : 𝓞 Fk := ⟨toGaloisClosureC kBase P.basePlace.embedding (a : kBase),
          a.2.map (toGaloisClosureC kBase P.basePlace.embedding).toRingHom.toIntAlgHom⟩
        have hF_frob : ‖ιₚ ((frobPlace kBase (p := p) j P.basePlace).embedding (a : kBase) -
            (P.basePlace.embedding (a : kBase)) ^ (p ^ j))‖ < 1 := by
          have h1 := frobAtGal_pow_spec Fk j aF
          rw [frobPlace_embedding]
          exact h1
        have hsub : (gF^[j] P.F.val.toRingHom) (algebraMap kBase P.F a) -
              (frobPlace kBase (p := p) j P.basePlace).embedding (a : kBase) =
            ((gF^[j] P.F.val.toRingHom) (algebraMap kBase P.F a) -
              (P.basePlace.embedding (a : kBase)) ^ (p ^ j)) +
            -(((frobPlace kBase (p := p) j P.basePlace).embedding (a : kBase) -
              (P.basePlace.embedding (a : kBase)) ^ (p ^ j))) := by ring
        rw [hsub, map_add, map_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt hL_frob (by rw [norm_neg]; exact hF_frob))
      exact Selmer.valuation_intQpBar_lt_one_iff.2 h_norm_lt
    have h_e_eq : e₁ = e₂ :=
      ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := intQpBar p)
        (by simp [intQpBar, norm_p_lt_one]) hp_not_dvd_discr_k h_cong
    ext a
    have hx := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (RingHom.congr_fun h_e_eq a)
    have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ a) =
        ιₚ ((gF^[j] P.F.val.toRingHom) (algebraMap kBase P.F a)) := by
      rw [hgF_iter]; exact algebraMap_padicEmbOfPlace L _
    have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ a) =
        ιₚ ((frobPlace kBase (p := p) j P.basePlace).embedding a) :=
      algebraMap_padicEmbOfPlace Fk _
    rw [hm1, hm2] at hx
    exact ιₚ.injective hx
  -- `starRingEnd P.F` fixes `kBase`.
  have h_star_k : (starRingEnd P.F).comp (algebraMap kBase P.F) = algebraMap kBase P.F := by
    refine RingHom.ext fun a ↦ ?_
    apply (algebraMap P.F D.E).injective
    rw [RingHom.comp_apply, starRingEnd_apply, ← h_star_alg,
      ← IsScalarTower.algebraMap_apply kBase P.F D.E, P.star_algebraMap_k (s := D.towerExp)]
  have ht_pos : 0 < D.baseInertiaDeg p :=
    (primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg_pos ℤ
  have h_m_eq : D.m = 2 ^ Nat.log 2 D.m := by
    obtain ⟨e, hm, -⟩ := D.exists_m_eq_two_pow
    rw [hm, Nat.log_pow (by norm_num : 1 < 2)]
  have h_u_ge : 2 ≤ Nat.log 2 D.m := by
    obtain ⟨e, hm, -⟩ := D.exists_m_eq_two_pow
    have h10 : 10000 ≤ 2 ^ (e + 1) := hm ▸ D.ten_thousand_le_m
    rw [hm, Nat.log_pow (by norm_num : 1 < 2)]
    by_contra hlt
    have he0 : e = 0 := by omega
    rw [he0] at h10; norm_num at h10
  have h_us : 2 * Nat.log 2 D.m - 1 ≤ D.towerExp + 1 := by
    obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
    rw [hm, Nat.log_pow (by norm_num : 1 < 2)]
    omega
  have hp_ne_one : (p : ZMod (2 ^ Nat.log 2 D.m)) ≠ 1 := fun h1 ↦ by
    have hmod : p ≡ 1 [MOD 2 ^ Nat.log 2 D.m] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h1)
    exact h_not_pm (.inl (h_m_eq.symm ▸ (Nat.modEq_iff_dvd' hq.out.one_le).1 hmod.symm))
  have hp_ne_neg : (p : ZMod (2 ^ Nat.log 2 D.m)) ≠ -1 := fun hneg ↦ by
    have h0 : ((p + 1 : ℕ) : ZMod (2 ^ Nat.log 2 D.m)) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, hneg, neg_add_cancel]
    exact h_not_pm (.inr (h_m_eq.symm ▸ (ZMod.natCast_eq_zero_iff _ _).1 h0))
  have h_cyc_eq (σ : D.Φ) :
      cycCoord (P.isPrimitiveRoot_zeta (s := D.towerExp)) (P.isPrimitiveRoot_zetaC D.towerExp) (Φ σ) =
        P.placeCoord D.towerExp σ :=
    (cycCoord_eq_iff _ _ _ _).2 (P.phi_zeta_eq_zetaC_pow D.towerExp σ)
  have h_resF_eq_i₀ (σ : D.Φ) :
      (Φ σ).comp (algebraMap P.F D.E) = P.F.val.toRingHom ↔ P.placeRow D.towerExp σ = P.basePlace :=
    New.Data.comp_algebraMap_F_eq_val_iff_placeRow_eq_basePlace σ
  -- Norm-`1` invariance of `P.rE` along the `g`-orbit of any `τ ∈ D.aPlaces`.
  have h_norm_rE_orbit {τ : D.Φ} (hτ : τ ∈ D.aPlaces) (k : ℕ) :
      ‖ιₚ ((g^[k] (Φ τ)) (P.rE D.towerExp))‖ = 1 := by
    induction k with
    | zero =>
      have hres := (h_resF_eq_i₀ τ).2 (Finset.mem_filter.1 hτ).2.1
      have h_eq : Φ τ (P.rE D.towerExp) = P.F.val.toRingHom P.rF := RingHom.congr_fun hres P.rF
      simpa [h_eq] using h_norm_rF_i₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set ψ := g^[k] (Φ τ)
      have h_lt : ‖ιₚ ((g ψ) (P.rE D.towerExp) - ψ (P.rE D.towerExp) ^ p)‖ < 1 := by
        simpa [Parameters.coe_rEInt] using hg_frob_lt_one ψ (P.rEInt D.towerExp)
      have h_pow_norm : ‖ιₚ (ψ (P.rE D.towerExp) ^ p)‖ = 1 := by
        rw [map_pow, norm_pow, ih, one_pow]
      have h_le : ‖ιₚ ((g ψ) (P.rE D.towerExp))‖ ≤ 1 := by
        have hsplit : ιₚ ((g ψ) (P.rE D.towerExp)) =
            ιₚ ((g ψ) (P.rE D.towerExp) - ψ (P.rE D.towerExp) ^ p) +
              ιₚ (ψ (P.rE D.towerExp) ^ p) := by rw [← map_add]; congr 1; ring
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_lt.le h_pow_norm.le)
      have h_ge : 1 ≤ ‖ιₚ ((g ψ) (P.rE D.towerExp))‖ := by
        by_contra hlt
        push Not at hlt
        have h1 : ‖ιₚ (ψ (P.rE D.towerExp) ^ p)‖ < 1 := by
          have hsplit : ιₚ (ψ (P.rE D.towerExp) ^ p) =
              ιₚ ((g ψ) (P.rE D.towerExp)) +
                -ιₚ ((g ψ) (P.rE D.towerExp) - ψ (P.rE D.towerExp) ^ p) := by
            rw [← map_neg, ← map_add]; congr 1; ring
          rw [hsplit]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
            (max_lt hlt (by rw [norm_neg]; exact h_lt))
        linarith
      exact le_antisymm h_le h_ge
  refine NativeCMCompositumData.of_fieldCompositum (F := P.F) h_star_alg
    (P.isPrimitiveRoot_zeta (s := D.towerExp)) (P.star_zeta (s := D.towerExp))
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top (P.isPrimitiveRoot_zeta (s := D.towerExp)))
    (P.isPrimitiveRoot_zetaC D.towerExp)
    g ?_ hg_frob_lt_one gF ?_ ?_ {f : P.F →+* ℂ | 0 < (f P.rF).im} ?_
    hcop ((by norm_num : 4 ∣ 18480).trans P.dvd_18480) (P.q₀.dvd_mul_right _)
    Parameters.two_pow_dvd_q₁ h_u_ge h_us hp_ne_one hp_ne_neg
    P.F.val.toRingHom ?_ (D.baseInertiaDeg p) ht_pos ?_ ?_
    D.aPlaces ?_ D.bPlaces ?_ ?_ ?_
  · -- `g_conj`
    intro σ
    ext x
    have h_to : toGaloisClosureC D.E (σ.comp (starRingEnd D.E)) x =
        toGaloisClosureC D.E σ (star x) := Subtype.ext rfl
    change (frobL (toGaloisClosureC D.E (σ.comp (starRingEnd D.E)) x) : ℂ) =
      (frobL (toGaloisClosureC D.E σ (star x)) : ℂ)
    rw [h_to]
  · -- `gF_comm_star`
    intro f
    ext x
    have h_to : toL_F (f.comp (starRingEnd P.F)) x = toL_F f (star x) := Subtype.ext rfl
    change (frobL (toL_F (f.comp (starRingEnd P.F)) x) : ℂ) = (frobL (toL_F f (star x)) : ℂ)
    rw [h_to]
  · -- `resF_g`
    intro σ
    ext x
    have h_to : toGaloisClosureC D.E σ (algebraMap P.F D.E x) =
        toL_F (σ.comp (algebraMap P.F D.E)) x := Subtype.ext rfl
    change (frobL (toGaloisClosureC D.E σ (algebraMap P.F D.E x)) : ℂ) =
      (frobL (toL_F (σ.comp (algebraMap P.F D.E)) x) : ℂ)
    rw [h_to]
  · -- `mem_range_Φ_iff`
    intro σ
    let e_emb := New.embEquivInfinitePlaceBool (E := D.E)
    obtain ⟨⟨v, b⟩, rfl⟩ := e_emb.surjective σ
    simp only [Set.mem_ofPred_eq]
    cases b
    · constructor
      · rintro ⟨τ, hτ⟩
        have h_pair := e_emb.injective (show e_emb (τ, true) = e_emb (v, false) from hτ)
        exact Bool.noConfusion (congrArg Prod.snd h_pair)
      · intro hpos
        exfalso
        change 0 < (((Φ v).comp (starRingEnd D.E)).comp (algebraMap P.F D.E) P.rF).im at hpos
        have h_eq : ((Φ v).comp (starRingEnd D.E)).comp (algebraMap P.F D.E) P.rF =
            -Φ v (P.rE D.towerExp) := by
          rw [RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply, h_star_alg, P.star_rF,
            map_neg, map_neg]
        rw [h_eq, Complex.neg_im] at hpos
        linarith [P.phi_rE_im_pos D.towerExp v]
    · exact ⟨fun _ ↦ P.phi_rE_im_pos D.towerExp v, fun _ ↦ ⟨v, rfl⟩⟩
  · -- `i₀_mem`
    change 0 < P.sqrtNegDeltaC.im
    simpa [Parameters.sqrtNegDeltaC] using Real.sqrt_pos.2 (P.δ_totPos P.baseEmb)
  · -- `ht_hit`: `gF^[D.baseInertiaDeg p] i₀ = i₀.comp (starRingEnd P.F)` via
    -- `PrimeDecomposition.frobAtGal_pow_inertiaDeg_F_iff` (valid at all primes incl. `p = P.d`).
    have h_on_k : (gF^[D.baseInertiaDeg p] P.F.val.toRingHom).comp (algebraMap kBase P.F) =
        (P.F.val.toRingHom.comp (starRingEnd P.F)).comp (algebraMap kBase P.F) := by
      rw [hgF_iter_k, RingHom.comp_assoc, h_star_k]
      have hfix : frobPlace kBase (p := p) (D.baseInertiaDeg p) P.basePlace = P.basePlace :=
        (frobPlace_eq_self_iff P.basePlace hp_not_dvd_discr_k _).2 dvd_rfl
      rw [hfix]
      rfl
    have h_sq : (gF^[D.baseInertiaDeg p] P.F.val.toRingHom P.rF) ^ 2 =
        (P.F.val.toRingHom P.rF) ^ 2 := by
      rw [← map_pow, ← map_pow, P.rF_sq, map_neg, map_neg]
      have hk := RingHom.congr_fun h_on_k (P.δ : kBase)
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply] at hk
      have h_sk : star (algebraMap kBase P.F (P.δ : kBase)) = algebraMap kBase P.F (P.δ : kBase) :=
        RingHom.congr_fun h_star_k (P.δ : kBase)
      rw [h_sk] at hk
      exact congrArg Neg.neg hk
    have hς_eq : InfinitePlace.mk (P.F.val.toRingHom.comp (algebraMap kBase P.F)) = P.basePlace := by
      have h_emb : P.F.val.toRingHom.comp (algebraMap kBase P.F) = P.basePlace.embedding := rfl
      rw [h_emb, InfinitePlace.mk_embedding]
    have hq_unram : P.quadChar
        (primeBelow (InfinitePlace.mk (P.F.val.toRingHom.comp (algebraMap kBase P.F)))
          (p := p)).asIdeal ≠ 0 := by
      rw [hς_eq, h_inert]; norm_num
    let LF := galoisClosureC P.F
    let emb₂ : P.F →+* ℂ :=
      LF.val.toRingHom.comp
        ((frobAtGal LF ^ D.baseInertiaDeg p).toRingHom.comp
          (toGaloisClosureC P.F P.F.val.toRingHom).toRingHom)
    have hemb₂ : emb₂ = (starRingEnd ℂ).comp P.F.val.toRingHom := by
      have hbase := (P.frobAtGal_pow_inertiaDeg_F_iff hp_not_dvd_discr_k P.F.val.toRingHom
        hq_unram).2.2.1 (by rw [hς_eq]; exact h_inert)
      have hf_eq :
          (primeBelow (InfinitePlace.mk (P.F.val.toRingHom.comp (algebraMap kBase P.F)))
            (p := p)).asIdeal.inertiaDeg ℤ = D.baseInertiaDeg p := by
        rw [hς_eq]; rfl
      dsimp only [emb₂, LF]
      rw [← hf_eq]
      exact hbase
    have h_rF_diff_lt : ‖ιₚ (gF^[D.baseInertiaDeg p] P.F.val.toRingHom P.rF - emb₂ P.rF)‖ < 1 := by
      let rL : 𝓞 L := ⟨toL_F P.F.val.toRingHom (P.rFInt : P.F),
        P.rFInt.2.map (toL_F P.F.val.toRingHom).toRingHom.toIntAlgHom⟩
      let rLF : 𝓞 LF := ⟨toGaloisClosureC P.F P.F.val.toRingHom (P.rFInt : P.F),
        P.rFInt.2.map (toGaloisClosureC P.F P.F.val.toRingHom).toRingHom.toIntAlgHom⟩
      have h1 : ‖ιₚ (gF^[D.baseInertiaDeg p] P.F.val.toRingHom P.rF -
          (P.F.val.toRingHom P.rF) ^ (p ^ D.baseInertiaDeg p))‖ < 1 := by
        have hspec := frobAtGal_pow_spec L (D.baseInertiaDeg p) rL
        have hφ : ((frobL ^ D.baseInertiaDeg p) (rL : L) : ℂ) =
            gF^[D.baseInertiaDeg p] P.F.val.toRingHom P.rF := by
          rw [hgF_iter, ← P.coe_rFInt]; rfl
        have hv : (rL : ℂ) = P.F.val.toRingHom P.rF := by rw [← P.coe_rFInt]; rfl
        rwa [hφ, hv] at hspec
      have h2 : ‖ιₚ (emb₂ P.rF - (P.F.val.toRingHom P.rF) ^ (p ^ D.baseInertiaDeg p))‖ < 1 := by
        have hspec := frobAtGal_pow_spec LF (D.baseInertiaDeg p) rLF
        have hφ : ((frobAtGal LF ^ D.baseInertiaDeg p) (rLF : LF) : ℂ) = emb₂ P.rF := by
          rw [← P.coe_rFInt]; rfl
        have hv : (rLF : ℂ) = P.F.val.toRingHom P.rF := by rw [← P.coe_rFInt]; rfl
        rwa [hφ, hv] at hspec
      have hsplit : gF^[D.baseInertiaDeg p] P.F.val.toRingHom P.rF - emb₂ P.rF =
          (gF^[D.baseInertiaDeg p] P.F.val.toRingHom P.rF -
            (P.F.val.toRingHom P.rF) ^ (p ^ D.baseInertiaDeg p)) +
          -(emb₂ P.rF - (P.F.val.toRingHom P.rF) ^ (p ^ D.baseInertiaDeg p)) := by ring
      rw [hsplit, map_add, map_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt h1 (by rw [norm_neg]; exact h2))
    have hemb₂_rF : emb₂ P.rF = -(P.F.val.toRingHom P.rF) := by
      rw [hemb₂, RingHom.comp_apply]
      change star (P.F.val.toRingHom P.rF) = -P.F.val.toRingHom P.rF
      rw [← map_star_complex, P.star_rF, map_neg]
    have h_rF : gF^[D.baseInertiaDeg p] P.F.val.toRingHom P.rF =
        (P.F.val.toRingHom.comp (starRingEnd P.F)) P.rF := by
      rw [RingHom.comp_apply, starRingEnd_apply, P.star_rF, map_neg]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_sq with h1 | h2
      · exfalso
        rw [h1, hemb₂_rF, sub_neg_eq_add, ← two_mul, map_mul, norm_mul, h_norm_2_C,
          h_norm_rF_i₀, one_mul] at h_rF_diff_lt
        exact lt_irrefl _ h_rF_diff_lt
      · exact h2
    let eqF : Subalgebra kBase P.F :=
      { carrier := {x : P.F |
          gF^[D.baseInertiaDeg p] P.F.val.toRingHom x =
            (P.F.val.toRingHom.comp (starRingEnd P.F)) x}
        mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
        add_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
        algebraMap_mem' a := RingHom.congr_fun h_on_k a }
    have hle : Algebra.adjoin kBase ({P.rF} : Set P.F) ≤ eqF := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact h_rF
    exact RingHom.ext fun x ↦ hle (P.adjoin_rF_eq_top.symm ▸ Algebra.mem_top)
  · -- `ht_min`
    intro k hk_pos hk_lt hk_eq
    have h_on_k : (gF^[k] P.F.val.toRingHom).comp (algebraMap kBase P.F) =
        (P.F.val.toRingHom.comp (starRingEnd P.F)).comp (algebraMap kBase P.F) :=
      congrArg (·.comp (algebraMap kBase P.F)) hk_eq
    rw [hgF_iter_k, RingHom.comp_assoc, h_star_k] at h_on_k
    have h_row : frobPlace kBase (p := p) k P.basePlace = P.basePlace := by
      rw [← InfinitePlace.mk_embedding (frobPlace kBase (p := p) k P.basePlace), h_on_k]
      exact InfinitePlace.mk_embedding P.basePlace
    have hdvd : D.baseInertiaDeg p ∣ k :=
      (frobPlace_eq_self_iff P.basePlace hp_not_dvd_discr_k k).1 h_row
    exact (Nat.le_of_dvd hk_pos hdvd).not_gt hk_lt
  · -- `mem_A_iff`
    intro σ
    rw [aPlaces, Finset.mem_filter, h_resF_eq_i₀, h_cyc_eq]
    simp [Parameters.placeClass]
  · -- `mem_B_imp`
    intro σ hσ
    rw [h_resF_eq_i₀, h_cyc_eq]
    exact ⟨D.placeRow_of_mem_bPlaces σ hσ, D.placeClass_of_mem_bPlaces σ hσ⟩
  · -- `unramified_of_mem_A`: via `PrimeDecomposition.natCast_notMem_sq_of_quadChar_ne_zero`
    -- (valid even at `p = P.d` when `q_ι ≠ (δ)`).
    intro τ hτ
    set w : FinPlace D.E := D.inducedPlace τ
    have hw_p : (p : 𝓞 D.E) ∈ w.asIdeal := D.p_mem_inducedPlace τ
    have hw_comap : w.asIdeal.comap (algebraMap (𝓞 kBase) (𝓞 D.E)) =
        (primeBelow P.basePlace (p := p)).asIdeal := by
      ext x
      rw [Ideal.mem_comap, show w = placeOfEmb (ιₚ.comp (Φ τ)) from rfl, mem_placeOfEmb,
        primeBelow_eq_placeOfEmb, mem_placeOfEmb]
      change ‖ιₚ (((Φ τ).comp (algebraMap kBase D.E)) x)‖ < 1 ↔ ‖ιₚ (P.basePlace.embedding x)‖ < 1
      rw [← P.placeRow_embedding D.towerExp τ, (Finset.mem_filter.1 hτ).2.1]
    have hp_not_sq : (p : 𝓞 D.E) ∉ w.asIdeal ^ 2 :=
      P.natCast_notMem_sq_of_quadChar_ne_zero hw_p hp_not_dvd_q₁ hw_comap
        (by rw [h_inert]; norm_num)
    change w.asIdeal.ramificationIdx ℤ = 1
    rw [ramificationIdx_eq_multiplicity_natCast hw_p]
    exact multiplicity_eq_of_dvd_of_not_dvd (by simpa using hw_p) (by simpa using hp_not_sq)
  · -- `g_frob_congr_of_mem_A`: proved directly from local inertia triviality along the orbit of `τ ∈ A`
    intro τ hτ k x
    set ψ := g^[k] (Φ τ)
    let e₁ : D.E →+* PadicAlgCl p :=
      (padicEmbOfPlace L).toRingHom.comp (toGaloisClosureC D.E ψ).toRingHom
    let e₂ : D.E →+* PadicAlgCl p :=
      (padicEmbOfPlace L).toRingHom.comp (toGaloisClosureC D.E (g ψ)).toRingHom
    have he₁ (y : D.E) : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ y) = ιₚ (ψ y) :=
      algebraMap_padicEmbOfPlace L _
    have he₂ (y : D.E) : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ y) = ιₚ ((g ψ) y) :=
      algebraMap_padicEmbOfPlace L _
    have he₁_norm : ‖e₁ (P.rE D.towerExp)‖ = 1 := by
      rw [← norm_algebraMap' ℂ_[p], he₁]
      exact h_norm_rE_orbit hτ k
    have he₂_norm : ‖e₂ (P.rE D.towerExp)‖ = 1 := by
      rw [← norm_algebraMap' ℂ_[p], he₂]
      simpa [ψ, Function.iterate_succ_apply'] using h_norm_rE_orbit hτ (k + 1)
    let z : PadicAlgCl p := e₂ x - e₁ x ^ p
    have hz_norm : ‖z‖ = ‖ιₚ ((g ψ) x - ψ x ^ p)‖ := by
      rw [← norm_algebraMap' ℂ_[p] z]
      simp [z, map_sub, map_pow, he₁, he₂]
    have hz_lt : ‖z‖ < 1 := hz_norm.symm ▸ hg_frob_lt_one ψ x
    have hz_fix : ∀ γ ∈ inertiaGroup (Gp p) (intQpBar p), γ z = z := fun γ hγ ↦ by
      simp only [z, map_sub, map_pow, h_inertia_fix e₁ he₁_norm γ hγ x,
        h_inertia_fix e₂ he₂_norm γ hγ x]
    rw [← hz_norm, h_norm_p_C]
    exact norm_le_inv_of_norm_lt_one_of_inertia_fixed hz_lt hz_fix

lemma nativeCMCompositumData_of_quadChar_o₀
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (h_not_pm : ¬D.IsPlusMinusOneModLifts p) :
    (nativeCMCompositumData_of_quadChar h_inert h_not_pm).o₀ = D.o₀ p := by
  change orderOf (-(ZMod.unitOfCoprime p _)) = orderOf (-(p : ZMod P.q₀))
  rw [← orderOf_units]
  congr 1

lemma nativeCMCompositumData_of_quadChar_h
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (h_not_pm : ¬D.IsPlusMinusOneModLifts p) :
    (nativeCMCompositumData_of_quadChar h_inert h_not_pm).h = D.firstReturnStep p := by
  change Nat.lcm (D.baseInertiaDeg p)
      (nativeCMCompositumData_of_quadChar h_inert h_not_pm).o₀ =
    Nat.lcm (D.baseInertiaDeg p) (D.o₀ p)
  rw [nativeCMCompositumData_of_quadChar_o₀]

lemma nativeCMCompositumData_of_quadChar_D
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (h_not_pm : ¬D.IsPlusMinusOneModLifts p)
    (ht_odd : Odd (D.baseInertiaDeg p)) (ho_odd : Odd (D.o₀ p)) :
    (nativeCMCompositumData_of_quadChar h_inert h_not_pm).D = D.aOrbitLength p := by
  set C := nativeCMCompositumData_of_quadChar h_inert h_not_pm
  have ho_odd' : Odd C.o₀ := (nativeCMCompositumData_of_quadChar_o₀ h_inert h_not_pm).symm ▸ ho_odd
  have h2u_oQ : 2 ^ Nat.log 2 D.m ∣ orderOf C.uQ :=
    (intrinsic_residueDeg_dvd C.h4 C.hq₀Q C.h2s C.hcop C.hu C.hus ht_odd ho_odd'
      C.hp_ne_one C.hp_ne_neg).2.1
  have h4_dvd : 4 ∣ orderOf C.uQ := (pow_dvd_pow 2 C.hu).trans h2u_oQ
  have h_ord_eq : orderOf (-C.uQ) = orderOf C.uQ := New.orderOf_neg_eq_of_four_dvd h4_dvd
  have h_ord_val : orderOf (-(p : ZMod D.q₁)) = orderOf C.uQ := by
    rw [← h_ord_eq, ← orderOf_units]; congr 1
  change Nat.lcm (2 * D.baseInertiaDeg p) (orderOf C.uQ) =
    Nat.lcm (D.baseInertiaDeg p) (orderOf (-(p : ZMod D.q₁)))
  rw [h_ord_val]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.lcm_dvd ?_ (Nat.dvd_lcm_right _ _)
    have h2 : 2 ∣ orderOf C.uQ := (by norm_num : 2 ∣ 4).trans h4_dvd
    have h_cop : Nat.Coprime 2 (D.baseInertiaDeg p) :=
      Nat.prime_two.coprime_iff_not_dvd.2 (Nat.not_even_iff_odd.2 ht_odd ∘ even_iff_two_dvd.2)
    exact h_cop.mul_dvd_of_dvd_of_dvd (h2.trans (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _)
  · exact Nat.lcm_dvd ((dvd_mul_left _ 2).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)

lemma nativeCMCompositumData_of_quadChar_resCyc
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (h_not_pm : ¬D.IsPlusMinusOneModLifts p) (σ : D.Φ) :
    (nativeCMCompositumData_of_quadChar h_inert h_not_pm).resCyc (Φ σ) =
      P.placeCoord D.towerExp σ :=
  (cycCoord_eq_iff (P.isPrimitiveRoot_zeta (s := D.towerExp))
    (P.isPrimitiveRoot_zetaC D.towerExp) (Φ σ) _).2 (P.phi_zeta_eq_zetaC_pow D.towerExp σ)

lemma nativeCMCompositumData_of_quadChar_resF_eq_i₀
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (h_not_pm : ¬D.IsPlusMinusOneModLifts p) (σ : D.Φ) :
    (nativeCMCompositumData_of_quadChar h_inert h_not_pm).resF (Φ σ) =
        (nativeCMCompositumData_of_quadChar h_inert h_not_pm).i₀ ↔
      P.placeRow D.towerExp σ = P.basePlace :=
  New.Data.comp_algebraMap_F_eq_val_iff_placeRow_eq_basePlace σ

/-- **Unconditional intrinsic-host full-mark existence (zero `p ≠ P.d`, zero `IsConjugatePartner`,
zero `HasStandardDataDivisibility`):** for EVERY totally real `kBase`, `P : Parameters kBase`,
`D : Data P`, and rational prime `p` with `P.quadChar (primeBelow P.basePlace).asIdeal = -1`,
`¬D.IsPlusMinusOneModLifts p`, and `Odd (D.firstReturnStep p)`, there exists a conjugate-disjoint
full mark `Λ` induced by `D.aPlaces` with `#Λ ≤ D.f` and `2 * #(D.aPlaces ∩ D.placesInducing Λ) ≤ D.f`. -/
theorem exists_fullMark_of_quadChar
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (h_not_pm : ¬D.IsPlusMinusOneModLifts p)
    (h_odd : Odd (D.firstReturnStep p)) :
    ∃ Λ : Finset (FinPlace D.E),
      (∀ l ∈ Λ, star l ∉ Λ) ∧
      (∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, D.inducedPlace τ = l) ∧
      (∀ τ ∈ D.aPlaces, D.inducedPlace τ ∈ Λ ∨ star (D.inducedPlace τ) ∈ Λ) ∧
      #Λ ≤ D.f ∧ 2 * #(D.aPlaces ∩ D.placesInducing Λ) ≤ D.f := by
  classical
  let C := nativeCMCompositumData_of_quadChar h_inert h_not_pm
  have ht_odd : Odd C.t := Odd.of_dvd_nat h_odd (Nat.dvd_lcm_left _ _)
  have ho_odd : Odd C.o₀ := by
    rw [nativeCMCompositumData_of_quadChar_o₀]
    exact Odd.of_dvd_nat h_odd (Nat.dvd_lcm_right _ _)
  obtain ⟨Λ, h_disj, h_ind, h_full, h_card⟩ := C.exists_fullMark ht_odd ho_odd
  have h_half := C.two_mul_card_A_inter_inducing_le ht_odd ho_odd h_disj
  have h_eq : {τ ∈ C.A | placeOfEmb (ιₚ.comp (Φ τ)) ∈ Λ} = D.aPlaces ∩ D.placesInducing Λ := by
    ext τ
    have hA_eq : C.A = D.aPlaces := rfl
    rw [mem_inter, mem_filter, hA_eq, placesInducing, mem_filter]
    simp [inducedPlace]
  rw [h_eq] at h_half
  exact ⟨Λ, h_disj, h_ind, h_full, h_card, h_half⟩

end ERH

namespace New.Data

section MarkedPrimesCont

open Finset Parameters Real Nat ComplexConjugate NumberField

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {p : ℕ} [hq : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}


/-- Let `p` be a prime below the cut-off `x₁` that is exceptional. Then there is a full mark.
Wired directly through `ERH.exists_fullMark_of_quadChar` (via `ERH.nativeCMCompositumData_of_quadChar`,
zero `IsConjugatePartner`, zero `HasStandardDataDivisibility`). -/
lemma exists_isFullMark (D : Data P) (hp_lt : p < D.x₁) (h_exceptional : D.IsExceptional p) :
    ∃ Λ : Finset (FinPlace D.E), D.IsFullMark Λ := by
  obtain ⟨Λ, h_disj, h_ind, h_full, -, -⟩ := ERH.exists_fullMark_of_quadChar
    h_exceptional.quadChar_eq_neg_one h_exceptional.not_isPlusMinusOneModLifts
    h_exceptional.odd_firstReturnStep
  exact ⟨Λ,
    { star_notMem := h_disj
      isExceptional := h_exceptional
      induced_by_aPlace := h_ind
      isSmallNonsplit := ⟨hp_lt, h_exceptional.not_splitsCompletely⟩ },
    h_full⟩

/-- For an exceptional prime `p` and an `a`-place `τ ∈ D.aPlaces`, the minimal period of
`P.frobStep D.towerExp p` at `τ` equals `D.aOrbitLength p`. -/
lemma IsExceptional.minimalPeriod_frobStep_eq (h : D.IsExceptional p) {τ : D.Φ}
    (hτ : τ ∈ D.aPlaces) :
    Function.minimalPeriod (P.frobStep D.towerExp p) τ = D.aOrbitLength p := by
  have hcop : p.Coprime (P.q₁ D.towerExp) := h.coprime_q₁
  have hτ_row : P.placeRow D.towerExp τ = P.basePlace := (mem_filter.1 hτ).2.1
  have h_iter (i : ℕ) :
      P.placeRow D.towerExp ((P.frobStep D.towerExp p)^[i] τ) = frobPlace kBase i P.basePlace ∧
      (P.placeCoord D.towerExp ((P.frobStep D.towerExp p)^[i] τ) : ZMod D.q₁) =
        (-(p : ZMod D.q₁)) ^ i * (P.placeCoord D.towerExp τ : ZMod D.q₁) := by
    induction i with
    | zero => simp [hτ_row, frobPlace_zero]
    | succ i ih =>
      rw [Function.iterate_succ_apply', frobStep, P.placeRow_partner D.towerExp hcop 1,
        P.placeCoord_partner D.towerExp hcop 1, ih.1, ih.2, ← frobPlace_add, add_comm 1 i]
      exact ⟨rfl, by ring⟩
  have h_iff (i : ℕ) : (P.frobStep D.towerExp p)^[i] τ = τ ↔ D.aOrbitLength p ∣ i := by
    constructor
    · intro hfix
      have hrow : frobPlace kBase i P.basePlace = P.basePlace := by
        rw [← (h_iter i).1, hfix, hτ_row]
      have h_f_dvd : D.baseInertiaDeg p ∣ i :=
        (frobPlace_eq_self_iff P.basePlace h.not_dvd_discr i).1 hrow
      have hcoord : (-(p : ZMod D.q₁)) ^ i * (P.placeCoord D.towerExp τ : ZMod D.q₁) =
          (P.placeCoord D.towerExp τ : ZMod D.q₁) := by
        rw [← (h_iter i).2, hfix]
      have h_pow1 : (-(p : ZMod D.q₁)) ^ i = 1 :=
        (P.placeCoord D.towerExp τ).isUnit.mul_right_cancel (by simpa [one_mul] using hcoord)
      exact Nat.lcm_dvd h_f_dvd (orderOf_dvd_iff_pow_eq_one.2 h_pow1)
    · intro hdvd
      have h_f_dvd : D.baseInertiaDeg p ∣ i := (Nat.dvd_lcm_left _ _).trans hdvd
      have h_o_dvd : orderOf (-(p : ZMod D.q₁)) ∣ i := (Nat.dvd_lcm_right _ _).trans hdvd
      apply P.placeRow_placeCoord_injective D.towerExp
      refine Prod.ext ?_ (Units.ext ?_)
      · change P.placeRow D.towerExp ((P.frobStep D.towerExp p)^[i] τ) = P.placeRow D.towerExp τ
        rw [(h_iter i).1, hτ_row]
        exact (frobPlace_eq_self_iff P.basePlace h.not_dvd_discr i).2 h_f_dvd
      · change (P.placeCoord D.towerExp ((P.frobStep D.towerExp p)^[i] τ) : ZMod D.q₁) =
            (P.placeCoord D.towerExp τ : ZMod D.q₁)
        rw [(h_iter i).2, orderOf_dvd_iff_pow_eq_one.1 h_o_dvd, one_mul]
  have hper_L : Function.IsPeriodicPt (P.frobStep D.towerExp p) (D.aOrbitLength p) τ :=
    (h_iff _).2 dvd_rfl
  refine Nat.dvd_antisymm hper_L.minimalPeriod_dvd ?_
  exact (h_iff _).1 Function.iterate_minimalPeriod

/-- For an exceptional prime `p` and an `a`-place `τ ∈ D.aPlaces`, the induced prime
`inducedPlace τ` has norm `p ^ D.aOrbitLength p` (wired directly through
`ERH.nativeCMCompositumData_of_quadChar`, zero `IsConjugatePartner`). -/
lemma IsExceptional.q_inducedPlace_eq_pow_aOrbitLength (h : D.IsExceptional p) {τ : D.Φ}
    (hτ : τ ∈ D.aPlaces) :
    (D.inducedPlace τ).q = p ^ D.aOrbitLength p := by
  let C := ERH.nativeCMCompositumData_of_quadChar h.quadChar_eq_neg_one h.not_isPlusMinusOneModLifts
  have ht_odd : Odd (D.baseInertiaDeg p) :=
    Odd.of_dvd_nat h.odd_firstReturnStep (Nat.dvd_lcm_left _ _)
  have h1 := (C.q_inducedPlace_and_orbit hτ).1
  rwa [ERH.nativeCMCompositumData_of_quadChar_D h.quadChar_eq_neg_one h.not_isPlusMinusOneModLifts
    ht_odd h.odd_o₀] at h1

/-- **Unconditional base-row orbit characterization (zero `IsConjugatePartner`):** for an
exceptional prime `p`, an `a`-place `τ ∈ D.aPlaces`, and any base-row place `σ`
(`P.placeRow D.towerExp σ = P.basePlace`), `σ` induces the same prime or conjugate prime as `τ` if
and only if `σ` lies on the `P.partner D.towerExp p (D.baseInertiaDeg p)`-orbit of `τ`. -/
lemma IsExceptional.inducedPlace_eq_or_star_iff (h : D.IsExceptional p) {τ σ : D.Φ}
    (hτ : τ ∈ D.aPlaces) (hσ : P.placeRow D.towerExp σ = P.basePlace) :
    D.inducedPlace σ = D.inducedPlace τ ∨ D.inducedPlace σ = star (D.inducedPlace τ) ↔
      ∃ i : ℕ, σ = (P.partner D.towerExp p (D.baseInertiaDeg p))^[i] τ := by
  have hτ_row : P.placeRow D.towerExp τ = P.basePlace := (mem_filter.1 hτ).2.1
  have hcop : p.Coprime (P.q₁ D.towerExp) := h.coprime_q₁
  set t : ℕ := D.baseInertiaDeg p
  have h_iter (i : ℕ) :
      P.placeRow D.towerExp ((P.partner D.towerExp p t)^[i] τ) = P.basePlace ∧
      (P.placeCoord D.towerExp ((P.partner D.towerExp p t)^[i] τ) : ZMod D.q₁) =
        (-(p : ZMod D.q₁) ^ t) ^ i * (P.placeCoord D.towerExp τ : ZMod D.q₁) := by
    induction i with
    | zero => simp [hτ_row]
    | succ i ih =>
      rw [Function.iterate_succ_apply', P.placeRow_partner D.towerExp hcop t,
        P.placeCoord_partner D.towerExp hcop t, ih.1, ih.2,
        (frobPlace_eq_self_iff P.basePlace h.not_dvd_discr t).2 dvd_rfl]
      exact ⟨rfl, by ring⟩
  constructor
  · intro h_ind
    let C := ERH.nativeCMCompositumData_of_quadChar h.quadChar_eq_neg_one h.not_isPlusMinusOneModLifts
    have hτF : C.resF (Φ τ) = C.i₀ :=
      (ERH.nativeCMCompositumData_of_quadChar_resF_eq_i₀ _ _ τ).2 hτ_row
    have hσF : C.resF (Φ σ) = C.i₀ :=
      (ERH.nativeCMCompositumData_of_quadChar_resF_eq_i₀ _ _ σ).2 hσ
    have h_uQ_val : (C.uQ : ZMod D.q₁) = (p : ZMod D.q₁) := ZMod.coe_unitOfCoprime p hcop
    rcases h_ind with h_eq | h_eq
    · obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 (Φ σ)).1 h_eq
      have hjF : C.gF^[j] C.i₀ = C.i₀ := by
        have := congrArg C.resF hj
        rw [C.resF_iterate, hτF, hσF] at this
        exact this.symm
      obtain ⟨k, hk⟩ : 2 * C.t ∣ j :=
        (New.native_orbit_fix_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
          C.ht_pos C.ht_hit C.ht_min j).1 hjF
      refine ⟨2 * k, P.placeRow_placeCoord_injective D.towerExp (Prod.ext ?_ (Units.ext ?_))⟩
      · change P.placeRow D.towerExp σ = P.placeRow D.towerExp ((P.partner D.towerExp p t)^[2 * k] τ)
        rw [hσ, (h_iter (2 * k)).1]
      · have h_cyc := congrArg (fun x ↦ (C.resCyc x : ZMod D.q₁)) hj
        rw [C.resCyc_iterate, ERH.nativeCMCompositumData_of_quadChar_resCyc,
          ERH.nativeCMCompositumData_of_quadChar_resCyc, Units.val_mul, Units.val_pow_eq_pow_val,
          h_uQ_val, hk] at h_cyc
        change (P.placeCoord D.towerExp σ : ZMod D.q₁) =
          (P.placeCoord D.towerExp ((P.partner D.towerExp p t)^[2 * k] τ) : ZMod D.q₁)
        rw [h_cyc, (h_iter (2 * k)).2, Even.neg_pow (even_two_mul k), ← pow_mul]
        congr 2
        change 2 * t * k = t * (2 * k)
        ring
    · have h_conj : placeOfEmb (ιₚ.comp ((Φ σ).comp (starRingEnd D.E))) = D.inducedPlace τ := by
        rw [← RingHom.comp_assoc, placeOfEmb_comp_star, ← inducedPlace, h_eq, star_star]
      obtain ⟨j, hj⟩ := ((C.q_inducedPlace_and_orbit hτ).2 _).1 h_conj
      have hjF : C.gF^[j] C.i₀ = C.cF C.i₀ := by
        have := congrArg C.resF hj
        rw [C.resF_conj, C.resF_iterate, hτF, hσF] at this
        exact this.symm
      obtain ⟨ht_dvd, h_odd_q⟩ :=
        (New.native_orbit_conj_iff C.gF C.cF C.gF_comm_cF C.cF_invol (C.cF_ne C.i₀)
          C.ht_pos C.ht_hit C.ht_min j).1 hjF
      set i : ℕ := j / C.t
      have hj_eq : j = t * i := (Nat.mul_div_cancel' ht_dvd).symm
      refine ⟨i, P.placeRow_placeCoord_injective D.towerExp (Prod.ext ?_ (Units.ext ?_))⟩
      · change P.placeRow D.towerExp σ = P.placeRow D.towerExp ((P.partner D.towerExp p t)^[i] τ)
        rw [hσ, (h_iter i).1]
      · have h_cyc := congrArg (fun x ↦ (C.resCyc x : ZMod D.q₁)) hj
        rw [C.resCyc_conj, C.resCyc_iterate, ERH.nativeCMCompositumData_of_quadChar_resCyc,
          ERH.nativeCMCompositumData_of_quadChar_resCyc, Units.val_neg, Units.val_mul,
          Units.val_pow_eq_pow_val, h_uQ_val, hj_eq] at h_cyc
        have h_cyc' : (P.placeCoord D.towerExp σ : ZMod D.q₁) =
            -((p : ZMod D.q₁) ^ (t * i) * (P.placeCoord D.towerExp τ : ZMod D.q₁)) := by
          simpa using congrArg Neg.neg h_cyc
        change (P.placeCoord D.towerExp σ : ZMod D.q₁) =
          (P.placeCoord D.towerExp ((P.partner D.towerExp p t)^[i] τ) : ZMod D.q₁)
        rw [h_cyc', (h_iter i).2, h_odd_q.neg_pow, ← pow_mul, neg_mul]
  · rintro ⟨i, rfl⟩
    have hq_τ : P.quadChar (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal = -1 := by
      rw [hτ_row]; exact h.quadChar_eq_neg_one
    have h_step := (D.inducedPlace_and_congr_iterate_partner_le τ hq_τ i).1
    have ht_eq : (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.inertiaDeg ℤ = t := by
      rw [hτ_row]; rfl
    rw [ht_eq] at h_step
    rw [h_step]
    by_cases hi : Even i <;> simp [hi]

/-! ### Properties of marked sets -/

/-- A marked set has at most `f` primes, `f` being the number of infinite places of `E`: each of its
primes is induced by one of them. -/
lemma IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f :=
  card_le_card_of_surjOn inducedPlace fun l hl ↦
    (h.induced_by_aPlace l hl).imp fun τ hτ ↦ ⟨mem_univ τ, hτ.2⟩

/-- For a marked set `Λ`, the prime `p` divides neither `D.M` nor `D.M * D.N`, and differs
from `N`. -/
lemma IsMarked.not_dvd_M_mul_N (h : D.IsMarked Λ) : ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  h.isSmallNonsplit.not_dvd_M_mul_N

/-- Every place inducing a prime of a marked set `Λ`, or its conjugate, lies over the base prime
`primeBelow P.basePlace` of `kBase`. -/
lemma IsMarked.primeBelow_placeRow_eq (h : D.IsMarked Λ) {σ : D.Φ}
    (hσ : σ ∈ placesInducing Λ ∨ σ ∈ placesInducingConj Λ) :
    primeBelow (P.placeRow D.towerExp σ) (p := p) = primeBelow P.basePlace := by
  classical
  have hσ_mem : D.inducedPlace σ ∈ Λ ∨ star (D.inducedPlace σ) ∈ Λ := by
    rcases hσ with h1 | h2
    · exact .inl (mem_filter.1 h1).2
    · exact .inr (mem_filter.1 h2).2
  obtain ⟨τ, hτA, h_ind⟩ : ∃ τ ∈ D.aPlaces,
      D.inducedPlace σ = D.inducedPlace τ ∨ D.inducedPlace σ = star (D.inducedPlace τ) := by
    rcases hσ_mem with h1 | h2
    · obtain ⟨τ, hτA, hτl⟩ := h.induced_by_aPlace _ h1
      exact ⟨τ, hτA, .inl hτl.symm⟩
    · obtain ⟨τ, hτA, hτl⟩ := h.induced_by_aPlace _ h2
      exact ⟨τ, hτA, .inr (star_eq_iff_star_eq.1 hτl.symm).symm⟩
  rw [D.primeBelow_placeRow_eq_of_inducedPlace_eq_or_star h_ind, (mem_filter.1 hτA).2.1]

/-- **Unconditional partner conjugation on the base-prime orbit (zero `IsConjugatePartner`):**
for a marked set `Λ` above `p`, any exponent `e` that is an odd multiple of `D.baseInertiaDeg p`,
and any place `σ` over `primeBelow P.basePlace`, `P.partner D.towerExp p e` conjugates the induced
prime of `σ`. -/
lemma IsMarked.inducedPlace_partner_eq_star (h : D.IsMarked Λ) {e : ℕ}
    (hf : D.baseInertiaDeg p ∣ e) (ho : Odd (e / D.baseInertiaDeg p)) {σ : D.Φ}
    (hσ : primeBelow (P.placeRow D.towerExp σ) (p := p) = primeBelow P.basePlace) :
    D.inducedPlace (P.partner D.towerExp p e σ) = star (D.inducedPlace σ) :=
  D.inducedPlace_partner_of_quadChar_eq_neg_one σ
    (by rw [hσ]; exact h.isExceptional.quadChar_eq_neg_one)
    (by rw [hσ]; exact hf)
    (by rw [hσ]; exact ho)

/-- Direct consumer form of `IsMarked.inducedPlace_partner_eq_star`: whenever `σ` or
`P.partner D.towerExp p e σ` lies in `placesInducing Λ` (or `placesInducingConj Λ`) and `e` is an
odd multiple of `D.baseInertiaDeg p`, `P.partner D.towerExp p e σ` induces `star (D.inducedPlace σ)`. -/
lemma IsMarked.inducedPlace_partner_eq_star_of_mem_inducing (h : D.IsMarked Λ) {e : ℕ}
    (hf : D.baseInertiaDeg p ∣ e) (ho : Odd (e / D.baseInertiaDeg p)) {σ : D.Φ}
    (hσ : σ ∈ placesInducing Λ ∨ P.partner D.towerExp p e σ ∈ placesInducing Λ) :
    D.inducedPlace (P.partner D.towerExp p e σ) = star (D.inducedPlace σ) := by
  refine h.inducedPlace_partner_eq_star hf ho ?_
  rcases hσ with h1 | h2
  · exact h.primeBelow_placeRow_eq (.inl h1)
  · rw [← D.primeBelow_placeRow_partner h.isExceptional.coprime_q₁ e σ]
    exact h.primeBelow_placeRow_eq (.inl h2)

/-- At the first-return step `e = D.firstReturnStep p`, `P.partner D.towerExp p (D.firstReturnStep p)`
unconditionally conjugates the induced prime of every place `σ` over `primeBelow P.basePlace`. -/
lemma IsMarked.inducedPlace_firstReturnStep (h : D.IsMarked Λ) {σ : D.Φ}
    (hσ : primeBelow (P.placeRow D.towerExp σ) (p := p) = primeBelow P.basePlace) :
    D.inducedPlace (P.partner D.towerExp p (D.firstReturnStep p) σ) = star (D.inducedPlace σ) :=
  h.inducedPlace_partner_eq_star (Nat.dvd_lcm_left _ _)
    (Odd.of_dvd_nat h.isExceptional.odd_firstReturnStep
      (Nat.div_dvd_of_dvd (Nat.dvd_lcm_left _ _))) hσ

/-- For a marked set `Λ` and any `e` an odd multiple of `D.baseInertiaDeg p`,
`P.partner D.towerExp p e` carries `placesInducingConj Λ` onto `placesInducing Λ` (zero
`IsConjugatePartner`, all `σ : D.Φ`). -/
lemma IsMarked.neg_pow_mul_mem_placesInducing_iff (h : D.IsMarked Λ) {e : ℕ}
    (hf : D.baseInertiaDeg p ∣ e) (ho : Odd (e / D.baseInertiaDeg p)) (σ : D.Φ) :
    P.partner D.towerExp p e σ ∈ placesInducing Λ ↔ σ ∈ placesInducingConj Λ := by
  constructor <;> intro hmem
  · have hrow : primeBelow (P.placeRow D.towerExp σ) (p := p) = primeBelow P.basePlace := by
      rw [← D.primeBelow_placeRow_partner h.isExceptional.coprime_q₁ e σ]
      exact h.primeBelow_placeRow_eq (.inl hmem)
    have hconj := h.inducedPlace_partner_eq_star hf ho hrow
    simp only [placesInducing, placesInducingConj, mem_filter, mem_univ, true_and] at hmem ⊢
    rwa [hconj] at hmem
  · have hconj := h.inducedPlace_partner_eq_star hf ho (h.primeBelow_placeRow_eq (.inr hmem))
    simp only [placesInducing, placesInducingConj, mem_filter, mem_univ, true_and] at hmem ⊢
    rwa [hconj]

/-- For a marked set `Λ` and any `e` an odd multiple of `D.baseInertiaDeg p`,
`P.partner D.towerExp p e` carries `placesInducing Λ` onto `placesInducingConj Λ` (zero
`IsConjugatePartner`, all `σ : D.Φ`). -/
lemma IsMarked.neg_pow_mul_mem_placesInducingConj_iff (h : D.IsMarked Λ) {e : ℕ}
    (hf : D.baseInertiaDeg p ∣ e) (ho : Odd (e / D.baseInertiaDeg p)) (σ : D.Φ) :
    P.partner D.towerExp p e σ ∈ placesInducingConj Λ ↔ σ ∈ placesInducing Λ := by
  constructor <;> intro hmem
  · have hrow : primeBelow (P.placeRow D.towerExp σ) (p := p) = primeBelow P.basePlace := by
      rw [← D.primeBelow_placeRow_partner h.isExceptional.coprime_q₁ e σ]
      exact h.primeBelow_placeRow_eq (.inr hmem)
    have hconj := h.inducedPlace_partner_eq_star hf ho hrow
    simp only [placesInducing, placesInducingConj, mem_filter, mem_univ, true_and] at hmem ⊢
    rwa [hconj, star_star] at hmem
  · have hconj := h.inducedPlace_partner_eq_star hf ho (h.primeBelow_placeRow_eq (.inl hmem))
    simp only [placesInducing, placesInducingConj, mem_filter, mem_univ, true_and] at hmem ⊢
    rwa [hconj, star_star]

/-- Let `Λ` be a marked set of primes of `E`: if `inducedPlace σ` or its conjugate lies in `Λ`,
then `σ` is not a b-place. Wired directly through `ERH.nativeCMCompositumData_of_quadChar`
and `ERH.NativeCMCompositumData.notMem_B_of_inducedPlace` (zero `IsConjugatePartner`). -/
lemma IsMarked.notMem_bPlaces (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) : σ ∉ D.bPlaces := by
  let C := ERH.nativeCMCompositumData_of_quadChar
    h.isExceptional.quadChar_eq_neg_one h.isExceptional.not_isPlusMinusOneModLifts
  have ht_odd : Odd C.t :=
    Odd.of_dvd_nat h.isExceptional.odd_firstReturnStep (Nat.dvd_lcm_left _ _)
  have ho_odd : Odd C.o₀ := by
    rw [ERH.nativeCMCompositumData_of_quadChar_o₀]
    exact h.isExceptional.odd_o₀
  obtain ⟨τ, hτA, h_ind⟩ : ∃ τ ∈ D.aPlaces,
      inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) := by
    rcases hσ with h1 | h2
    · obtain ⟨τ, hτA, hτl⟩ := h.induced_by_aPlace _ h1
      exact ⟨τ, hτA, .inl hτl.symm⟩
    · obtain ⟨τ, hτA, hτl⟩ := h.induced_by_aPlace _ h2
      exact ⟨τ, hτA, .inr (star_eq_iff_star_eq.1 hτl.symm).symm⟩
  exact C.notMem_B_of_inducedPlace ht_odd ho_odd hτA h_ind

/-- At a place whose induced prime, or its conjugate, lies in a marked set, the weight is `a / x₁`,
because such a place is not a b-place. -/
lemma IsMarked.cast_weight_eq (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) :
    (D.weight σ : ℝ) = D.a / D.x₁ := by
  rw [cast_weight, ite_eq_right (h.notMem_bPlaces σ hσ)]

open scoped Classical in
/-- **Intrinsic light-weight character balance (Contract 3, `translated-pattern-transfer.md`).**
If a bijection `σ : D.Φ ≃ D.Φ` swaps the infinite places inducing `l` and those inducing `star l`,
and no infinite place above `l` or `star l` lies in `D.bPlaces`, then every lift weight `D.liftWeight j`
is constant (`a / x₁` baseline) on both fibers, so the sums of `G (D.liftWeight j τ)` over the two
fibers agree identically (independently of `D.IsMarked` or any global marked word). -/
lemma sum_inducedPlace_eq_sum_star_of_swap {l : FinPlace D.E} (σ : D.Φ ≃ D.Φ)
    (hσ : ∀ τ : D.Φ, inducedPlace τ = l ↔ inducedPlace (σ τ) = star l)
    (hB : ∀ τ : D.Φ, inducedPlace τ = l ∨ inducedPlace τ = star l → τ ∉ D.bPlaces)
    (j : ℕ) (G : ℕ → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
  refine sum_equiv σ (fun τ ↦ by simp [hσ]) fun τ hτ ↦ ?_
  have hτl : inducedPlace τ = l := (mem_filter.1 hτ).2
  have h1 : τ ∉ D.bPlaces := hB τ (.inl hτl)
  have h2 : σ τ ∉ D.bPlaces := hB (σ τ) (.inr ((hσ τ).1 hτl))
  have h_weight : (D.weight τ : ℝ) = D.weight (σ τ) := by
    simp [cast_weight, ite_eq_right h1, ite_eq_right h2]
  simp [liftWeight_eq, Nat.cast_injective h_weight]

open scoped Classical in
lemma IsMarked.sum_inducedPlace_eq_sum_star (h : D.IsMarked Λ) (hl : l ∈ Λ) (j : ℕ) (G : ℕ → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
  let C := ERH.nativeCMCompositumData_of_quadChar
    h.isExceptional.quadChar_eq_neg_one h.isExceptional.not_isPlusMinusOneModLifts
  obtain ⟨τ, hτA, rfl⟩ := h.induced_by_aPlace l hl
  exact D.sum_inducedPlace_eq_sum_star_of_swap C.swapAtT
    (C.swapAtT_inducedPlace_iff hτA)
    (fun σ hσ ↦ h.notMem_bPlaces σ (hσ.imp (fun h1 ↦ by rwa [h1]) fun h2 ↦ by
      rwa [h2, star_star]))
    j G

open scoped Classical in
/-- Let the set `Λ` of primes of `E` be marked: it is disjoint from its conjugate, its primes are
induced by a-places, and `p < x₁` is exceptional. Let `w_j(τ) = D.liftWeight j τ` be the weight at
`τ` of the character of the `j`-th lift. For any function `G` of a weight and a prime, the sum of
`G (w_j(τ), 𝔩)` over the places `τ` whose induced prime `𝔩` lies in `Λ` (`placesInducing Λ`) equals
the sum of `G (w_j(τ), 𝔩̄)` over the places `τ` for which the conjugate `𝔩̄` of the induced prime
lies in `Λ`. -/
lemma IsMarked.sum_placesInducing_eq_sum_placesInducingConj (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ ∈ placesInducing Λ, G (D.liftWeight j τ) (inducedPlace τ) =
      ∑ τ ∈ placesInducingConj Λ, G (D.liftWeight j τ) (star (inducedPlace τ)) := by
  -- Group each sum by the prime of `Λ` that occurs, and use the balance at that prime.
  have h_group (f : D.Φ → FinPlace D.E) :
      ∑ τ : D.Φ with f τ ∈ Λ, G (D.liftWeight j τ) (f τ) =
        ∑ l ∈ Λ, ∑ τ : D.Φ with f τ = l, G (D.liftWeight j τ) l := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  rw [h_group, h_group fun τ ↦ star (inducedPlace τ)]
  refine sum_congr rfl fun l hl ↦ ?_
  simp [h.sum_inducedPlace_eq_sum_star hl j fun c ↦ G c l,
    star_eq_iff_star_eq (r := inducedPlace _), eq_comm (a := star l)]

open scoped Classical in
/-- The balance `IsMarked.sum_placesInducing_eq_sum_placesInducingConj` as one sum over all infinite
places `τ`: with `𝔩 = inducedPlace τ`, add `G (D.liftWeight j τ) 𝔩` if `𝔩 ∈ Λ` and subtract
`G (D.liftWeight j τ) (star 𝔩)` if `star 𝔩 ∈ Λ`. The total is zero. -/
lemma IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ : D.Φ, ((if inducedPlace τ ∈ Λ then G (D.liftWeight j τ) (inducedPlace τ) else 0) -
      (if star (inducedPlace τ) ∈ Λ then G (D.liftWeight j τ) (star (inducedPlace τ)) else 0)) =
        0 := by
  simp [sum_sub_distrib, ← sum_filter, h.sum_placesInducing_eq_sum_placesInducingConj j G]

/-- A prime of a marked set lies above `p`. -/
lemma IsMarked.natCast_mem_asIdeal (h : D.IsMarked Λ) (hl : l ∈ Λ) : ↑p ∈ l.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := h.induced_by_aPlace l hl
  exact D.p_mem_inducedPlace τ

/-- For a marked set `Λ` (`D.IsMarked Λ`) and `l ∈ Λ`, `p` is a uniformiser at `l`: its `l`-adic
valuation is `exp (-1)` (valid from `P.quadChar (primeBelow P.basePlace).asIdeal = -1` and
`p ∤ D.q₁` alone, via `PrimeDecomposition.intValuation_natCast_eq_exp_neg_one_of_quadChar_ne_zero`). -/
lemma IsMarked.valuation_natCast_eq_exp_neg_one (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    l.valuation D.E p = WithZero.exp (-1) := by
  obtain ⟨τ, hτ, rfl⟩ := h.induced_by_aPlace l hl
  rw [← map_natCast (algebraMap (NumberField.RingOfIntegers D.E) D.E),
    (D.inducedPlace τ).valuation_of_algebraMap]
  have hw_comap : (D.inducedPlace τ).asIdeal.comap (algebraMap (𝓞 kBase) (𝓞 D.E)) =
      (primeBelow P.basePlace (p := p)).asIdeal := by
    ext x
    rw [Ideal.mem_comap, inducedPlace, mem_placeOfEmb, primeBelow_eq_placeOfEmb, mem_placeOfEmb]
    change ‖ιₚ (((Φ τ).comp (algebraMap kBase D.E)) x)‖ < 1 ↔ ‖ιₚ (P.basePlace.embedding x)‖ < 1
    rw [← P.placeRow_embedding D.towerExp τ, (mem_filter.1 hτ).2.1]
  exact P.intValuation_natCast_eq_exp_neg_one_of_quadChar_ne_zero (D.p_mem_inducedPlace τ)
    (hq.out.coprime_iff_not_dvd.1 h.isExceptional.coprime_q₁) hw_comap
    (by rw [h.isExceptional.quadChar_eq_neg_one]; norm_num)

/-- Every prime `l` of a marked set `Λ` (disjoint from its complex conjugate, each prime induced by
an a-place) is split (`l.IsSplit`): `l` differs from its complex conjugate. -/
lemma IsMarked.isSplit (h : D.IsMarked Λ) (hl : l ∈ Λ) : l.IsSplit :=
  fun h_eq : star l = l ↦ h.star_notMem l hl (by rwa [h_eq])

/-- Let `Λ` be a marked set of primes of `E` above `p` and `l ∈ Λ`. In the finite adelic unitary
group with basis indexed by `D.X 0`, the group `maxCompactAt (D.X 0) l` of elements of the standard
maximal compact subgroup that are trivial away from `l` and `star l` lies in `D.levelX 0`, the level
that fixes the forms of `D.SourceForm`. -/
lemma IsMarked.maxCompactAt_le_levelX (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    maxCompactAt (D.X 0) l ≤ D.levelX 0 := by
  -- Neither `l` nor its conjugate contains `piM * piN`, whose norm `M * N` is prime to `p`.
  have h_notMem (v : FinPlace D.E) (hv : ↑p ∈ v.asIdeal) : D.piM * D.piN ∉ v.asIdeal := by
    intro h_mem
    have h_norm : ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) ∈ v.asIdeal := by
      rw [Nat.cast_mul, ← piM_mul_star, ← piN_mul_star, mul_mul_mul_comm]
      exact v.asIdeal.mul_mem_right _ h_mem
    obtain ⟨-, -, h_ndvd⟩ := h.not_dvd_M_mul_N
    exact h_ndvd ((v.natCast_mem_iff_dvd hv).1 h_norm)
  have h_le : maxCompactAt (D.X 0) l ≤ principalLevel (D.X 0) (D.piM * D.piN) := by
    refine inf_supportedOn_le_principalLevel fun w hw ↦ ?_
    obtain rfl : w = l := hw
    exact ⟨h_notMem w (h.natCast_mem_asIdeal hl),
      h_notMem (star w) (by simpa [mem_star_place] using h.natCast_mem_asIdeal hl)⟩
  exact h_le.trans (D.principalLevel_le_levelX 0)

/-- The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here
`T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which
preserves `D.SourceForm`. -/
noncomputable def IsMarked.scaledHeckeOperator (h : D.IsMarked Λ) (l : Λ) :
    Module.End embValRing D.SourceForm :=
  LinearMap.restrictScalars embValRing <|
    (p : ℂ) ^ heckeScalingExponent l.1 •
      (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (h.isSplit l.2)
        (D.ceilLogLifts p)).restrict
        fun _ hv ↦
          -- a vector of level `D.levelX 0` is spherical at `l`, by
          -- `maxCompactAt_le_levelX`
          heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
            (levelSpace_anti (h.maxCompactAt_le_levelX l.2) hv) IsLevel.le hv

/-! ### Collisions and full marks -/

/-- Let `Λ` be a full mark: a marked set that contains, for each a-place, the induced prime or its
conjugate. A collision outside `placesInducing Λ` is a pair `(τ, e)` with `e` positive such that
`τ` and `P.partner D.towerExp p e τ` are a-places that induce no prime of `Λ`. Then `collisionSum`,
the sum of `D.a / p ^ e` over these collisions, is zero. -/
lemma IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark Λ) :
    D.collisionSum p (placesInducing Λ) = 0 := by
  -- Wired directly through `ERH.nativeCMCompositumData_of_quadChar` +
  -- `ERH.NativeCMCompositumData.{collision_iff, mem_fullMark_of_collision}` (zero `IsConjugatePartner`).
  let C := ERH.nativeCMCompositumData_of_quadChar
    h.isExceptional.quadChar_eq_neg_one h.isExceptional.not_isPlusMinusOneModLifts
  have ht_odd : Odd C.t :=
    Odd.of_dvd_nat h.isExceptional.odd_firstReturnStep (Nat.dvd_lcm_left _ _)
  have ho_odd : Odd C.o₀ := by
    rw [ERH.nativeCMCompositumData_of_quadChar_o₀]
    exact h.isExceptional.odd_o₀
  have hh_eq : C.h = D.firstReturnStep p :=
    ERH.nativeCMCompositumData_of_quadChar_h _ _
  have h_none (τ : D.Φ) (e : ℕ) : ¬D.IsCollision p (placesInducing Λ) τ e := by
    intro hc
    obtain ⟨-, h_odd, h_dvd⟩ := hc.ne_and_odd_and_dvd h.isExceptional.coprime_q₁
    obtain ⟨-, -, hτ, h_partner⟩ := hc
    obtain ⟨h_aPlace, h_notMem⟩ : τ ∈ D.aPlaces ∧ τ ∉ placesInducing Λ := mem_sdiff.1 hτ
    have h_dvd' : C.h ∣ e := hh_eq.symm ▸ h_dvd
    have h_odd_q : Odd (e / C.h) := (Nat.odd_mul.1 ((Nat.mul_div_cancel' h_dvd').symm ▸ h_odd)).2
    obtain ⟨j, hj⟩ := h_odd_q
    have he_eq : e = C.h * (2 * j + 1) := by rw [← hj, Nat.mul_div_cancel' h_dvd']
    obtain ⟨σ, hσA, hσ_eq⟩ := (C.collision_iff h_aPlace e).2 ⟨ht_odd, ho_odd, j, he_eq⟩
    have hσ_mem : σ ∈ placesInducing Λ := by
      simp only [placesInducing, mem_filter, mem_univ, true_and]
      exact C.mem_fullMark_of_collision h.mem_or_star_mem h_aPlace
        (fun hmem ↦ h_notMem (by simp only [placesInducing, mem_filter, mem_univ, true_and]; exact hmem))
        hσ_eq
    have hσ_eq_partner : σ = P.partner D.towerExp p e τ := by
      apply P.placeRow_placeCoord_injective D.towerExp
      refine Prod.ext ?_ (Units.ext ?_)
      · exact ((mem_filter.1 hσA).2.1).trans ((mem_filter.1 (mem_sdiff.1 h_partner).1).2.1).symm
      · change (P.placeCoord D.towerExp σ : ZMod D.q₁) =
          (P.placeCoord D.towerExp (P.partner D.towerExp p e τ) : ZMod D.q₁)
        rw [P.placeCoord_partner D.towerExp h.isExceptional.coprime_q₁ e τ,
          ← ERH.nativeCMCompositumData_of_quadChar_resCyc
            h.isExceptional.quadChar_eq_neg_one h.isExceptional.not_isPlusMinusOneModLifts σ,
          ← ERH.nativeCMCompositumData_of_quadChar_resCyc
            h.isExceptional.quadChar_eq_neg_one h.isExceptional.not_isPlusMinusOneModLifts τ]
        change (C.resCyc (Φ σ) : ZMod D.q₁) = -(p : ZMod D.q₁) ^ e * (C.resCyc (Φ τ) : ZMod D.q₁)
        rw [hσ_eq, C.resCyc_conj, C.resCyc_iterate]
        push_cast
        simp [ERH.NativeCMCompositumData.uQ]
    exact notMem_sdiff_of_mem_right (hσ_eq_partner ▸ hσ_mem) h_partner
  simp [collisionSum, h_none]

end MarkedPrimesCont

/-! ## The cost of the low columns at the places inducing `Λ` -/

section LowColumns

open Finset Real Nat

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {p : ℕ} [q : Fact p.Prime] {j : ℕ}

/-- Let `j < m`, the number of lifts, and let the set `Λ` of primes of `E` be marked: it is disjoint
from its conjugate, its primes are induced by a-places, and `p < x₁` is exceptional. Let `L` be the
number of low columns, those of height below the rank `n_{j+1}` and other than `1`, in the diagrams
`D.columnCount` at the places that induce a prime of `Λ`. Let `r = ceilLogLifts p` be least with
`m ≤ p ^ r`, and `ν_p = transferExponent p = r f (n_m + r)`, where `f` is the number of infinite
places and `n_i = D.n i`. Then `#Λ ν_p + r L` is at most `loss p / m`, plus `a / x₁` for each
a-place inducing a prime of `Λ`. Here `a = x b` is the product of two scales of the data, and
`loss p` is `f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
lemma IsMarked.card_mul_transferExponent_add_sum_lowColumns_le (hj : j < D.m) [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ, D.lowColumns j σ ≤
      D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
  -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
  have hp_size : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
  have hp : 0 < p := q.1.pos
  have h_place (σ : D.Φ) (hσ : σ ∈ placesInducing Λ) :
      D.ceilLogLifts p * (D.lowColumns j σ : ℝ) ≤ D.a / p / D.m + ite (σ ∈ D.aPlaces) (D.a / D.x₁)
        0 := by
    have h_odd := hΛ.isExceptional.odd_firstReturnStep
    have h_order := hΛ.isExceptional.firstReturnStep_le
    -- A place inducing a prime of `Λ` is not a b-place, so it has about `a / x₁` low columns.
    grw [lowColumns_le hj σ, hΛ.cast_weight_eq σ (.inl (by simpa using hσ))]
    obtain hpm | hmp := le_total p D.m
    · grw [hpm]
      split <;> simpa using D.le_of_hasLogBound
    · -- Here `ceilLogLifts p = 1`, so `h = firstReturnStep p = 1`, forcing `baseInertiaDeg p = 1`
      -- and `o₀ p = 1`: every place inducing the same prime as `τ ∈ D.aPlaces` lies in `D.aPlaces`.
      have h_one : D.ceilLogLifts p = 1 := clog_eq_one D.nat_le_of_hasLogBound hmp
      have h_step_one : D.firstReturnStep p = 1 := by
        have hpos := h_odd.pos; omega
      have h_f_one : D.baseInertiaDeg p = 1 :=
        Nat.eq_one_of_dvd_one (h_step_one ▸ Nat.dvd_lcm_left _ _)
      have h_o₀_one : D.o₀ p = 1 :=
        Nat.eq_one_of_dvd_one (h_step_one ▸ Nat.dvd_lcm_right _ _)
      have h_aPlace : σ ∈ D.aPlaces := by
        let C := ERH.nativeCMCompositumData_of_quadChar
          hΛ.isExceptional.quadChar_eq_neg_one hΛ.isExceptional.not_isPlusMinusOneModLifts
        obtain ⟨τ, hτ_a, hτ_ind⟩ := hΛ.induced_by_aPlace (inducedPlace σ) (by simpa using hσ)
        have ho1 : C.o₀ = 1 :=
          (ERH.nativeCMCompositumData_of_quadChar_o₀
            hΛ.isExceptional.quadChar_eq_neg_one hΛ.isExceptional.not_isPlusMinusOneModLifts).trans
            h_o₀_one
        exact C.mem_A_of_t_one_o₀_one h_f_one ho1 hτ_a hτ_ind.symm
      grw [h_one, ite_eq_left h_aPlace, add_comm]
      simpa using D.le_of_hasLogBound
  grw [cast_sum, mul_sum, sum_le_sum h_place, ← le_loss, hΛ.card_le, transferExponent]
  -- What remains once the sums over the a-places cancel holds by orders of magnitude.
  suffices (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
      #(placesInducing Λ) * D.a / D.m : ℝ) ≤ D.f * D.a * D.logB ^ 2 / D.m by
    simpa [inter_comm, ← add_assoc, sum_add_distrib, field]
  exact D.le_of_hasLogBound

end LowColumns

end New.Data

end
