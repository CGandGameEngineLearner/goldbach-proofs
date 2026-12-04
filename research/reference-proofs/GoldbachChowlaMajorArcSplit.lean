import Mathlib

/-!
Reduction for the split of `L-goldbach-chowla-major-arc-rough-moebius`.

Children:
* `GrhTwistedMoebiusSqrt` (G): square-root cancellation for Moebius sums twisted by a Dirichlet
  character modulo `Q`, an archimedean character `b ^ (i τ)` and the principal character
  modulo `H`. This is a standard consequence of GRH, which production provides through
  `grh_show_term` (module `Main`).
* `RankinSmoothTail` (R): the reciprocal sum over `exp ((log H) ^ (3 / 4))`-smooth integers in
  `(U ^ (1 / 4), U]` is `O_A((log H) ^ (-A))`. Elementary (Rankin).

Bridge: the rough Moebius divisor identity `μ 1_{P⁻ > z} = 1_{P⁺ ≤ z} * μ`, copied from the
Apache-2.0 project Visio-Vanitas/goldbach-chowla (`LichtmanCore.lean`, section `RoughMobius`),
the hyperbola rearrangement, child G for `a ≤ U ^ (1 / 4)` and the trivial bound plus child R
for `a > U ^ (1 / 4)`. Pure Mathlib.
-/

namespace GoldbachChowlaMajorArcSplit

/-- Frozen statement of the parent task, copied from `research/gaps.json`. -/
abbrev MajorArcRoughMoebius : Prop :=
  by
    classical
    exact ∀ A A₀ : ℝ, 0 < A → 0 < A₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log (H : ℝ)) ^ A₀ →
      ∀ Q : ℕ, [NeZero Q] → Q ∣ q * H →
      ∀ (χ : DirichletCharacter ℂ Q),
      ∀ τ : ℝ, |τ| ≤ 2 * (Real.log (H : ℝ)) ^ (A + 25) →
      ∀ U : ℕ, (H : ℝ) ^ ((1 : ℝ) / 200) ≤ (U : ℝ) → (U : ℝ) ≤ 2 * (H : ℝ) →
        let z := Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
        ‖∑ m ∈ (Finset.Icc 1 U).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * χ (m : ZMod Q) *
            ((m : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ≤
          C * (U : ℝ) / (Real.log (H : ℝ)) ^ A

/-- Child G: square-root cancellation (GRH) for twisted Moebius sums coprime to `H`. -/
abbrev GrhTwistedMoebiusSqrt : Prop :=
  by
    classical
    exact ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H → ∀ Q : ℕ, 1 ≤ Q →
      ∀ (χ : DirichletCharacter ℂ Q), ∀ τ : ℝ, ∀ y : ℕ, 1 ≤ y →
        ‖∑ b ∈ (Finset.Icc 1 y).filter (fun b => Nat.Coprime b H),
          ((ArithmeticFunction.moebius b : ℤ) : ℂ) * χ (b : ZMod Q) *
            ((b : ℂ) ^ (Complex.I * (τ : ℂ)))‖ ≤
          C * (y : ℝ) ^ ((1 : ℝ) / 2 + δ) * ((Q : ℝ) * (H : ℝ) * (|τ| + 2)) ^ δ

/-- Child R: Rankin tail for `exp ((log H) ^ (3 / 4))`-smooth integers above `U ^ (1 / 4)`. -/
abbrev RankinSmoothTail : Prop :=
  by
    classical
    exact ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ U : ℕ,
        (H : ℝ) ^ ((1 : ℝ) / 200) ≤ (U : ℝ) →
        let z := Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))
        ∑ a ∈ (Finset.Icc 1 U).filter
            (fun a : ℕ => (U : ℝ) ^ ((1 : ℝ) / 4) < (a : ℝ) ∧ ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z),
          (1 : ℝ) / (a : ℝ) ≤ C / (Real.log (H : ℝ)) ^ A

/-! ### Rough Moebius divisor identity (from Visio-Vanitas/goldbach-chowla, Apache-2.0) -/

section RoughMobius
open scoped Classical

private noncomputable def roughMobiusAF (z : ℕ) : ArithmeticFunction ℤ where
  toFun n := ArithmeticFunction.moebius n * (if ∀ p, p.Prime → p ∣ n → z < p then 1 else 0)
  map_zero' := by simp

private noncomputable def smoothIndAF (z : ℕ) : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ (∀ p, p.Prime → p ∣ n → p ≤ z) then 1 else 0
  map_zero' := by simp

private lemma ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℤ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma roughMobiusAF_isMultiplicative (z : ℕ) : (roughMobiusAF z).IsMultiplicative := by
  constructor
  · simp [roughMobiusAF, Nat.not_prime_one]
  · intro m n hcop
    simp only [roughMobiusAF, ArithmeticFunction.coe_mk]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
    have hiff : (∀ p, p.Prime → p ∣ m * n → z < p) ↔
        (∀ p, p.Prime → p ∣ m → z < p) ∧ (∀ p, p.Prime → p ∣ n → z < p) := by
      refine ⟨fun h => ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
        fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩, fun ⟨hm, hn⟩ p hp hpmn => ?_⟩
      rcases hp.dvd_mul.mp hpmn with hpm | hpn
      · exact hm p hp hpm
      · exact hn p hp hpn
    simp only [hiff, ite_and_mul]
    ring

private lemma smoothIndAF_isMultiplicative (z : ℕ) : (smoothIndAF z).IsMultiplicative := by
  constructor
  · simp [smoothIndAF, Nat.not_prime_one]
  · intro m n _hcop
    simp only [smoothIndAF, ArithmeticFunction.coe_mk]
    have hiff : (m * n ≠ 0 ∧ ∀ p, p.Prime → p ∣ m * n → p ≤ z) ↔
        (m ≠ 0 ∧ ∀ p, p.Prime → p ∣ m → p ≤ z) ∧ (n ≠ 0 ∧ ∀ p, p.Prime → p ∣ n → p ≤ z) := by
      refine ⟨fun ⟨hmn0, h⟩ => ⟨⟨left_ne_zero_of_mul hmn0,
          fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n)⟩,
        ⟨right_ne_zero_of_mul hmn0, fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩⟩,
        fun ⟨⟨hm0, hm⟩, ⟨hn0, hn⟩⟩ => ⟨mul_ne_zero hm0 hn0, fun p hp hpmn => ?_⟩⟩
      rcases hp.dvd_mul.mp hpmn with hpm | hpn
      · exact hm p hp hpm
      · exact hn p hp hpn
    simp only [hiff, ite_and_mul]

private lemma smoothIndAF_mul_moebius_apply (z n : ℕ) :
    (smoothIndAF z * ArithmeticFunction.moebius) n =
      ∑ a ∈ n.divisors.filter (fun a => ∀ p, p.Prime → p ∣ a → p ≤ z),
        ArithmeticFunction.moebius (n / a) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => smoothIndAF z a * ArithmeticFunction.moebius b)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 : a ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors ha)
  simp only [smoothIndAF, ArithmeticFunction.coe_mk, ha0, ne_eq, not_false_eq_true, true_and]
  split_ifs <;> simp

/-- Exact LWW (2.11) rough Möbius divisor identity: for every `n ≥ 1` and cutoff `z`,
`μ(n) · 1_{P^-(n) > z} = ∑_{a ∣ n, P^+(a) ≤ z} μ(n / a)`. -/
theorem rough_mobius_divisor_identity {n : ℕ} (_hn : 1 ≤ n) (z : ℕ) :
    let Rz : ℕ → ℤ := fun m => if (∀ p, p.Prime → p ∣ m → z < p) then 1 else 0
    ArithmeticFunction.moebius n * Rz n =
      ∑ a ∈ n.divisors.filter (fun a => ∀ p, p.Prime → p ∣ a → p ≤ z),
        ArithmeticFunction.moebius (n / a) := by
  intro Rz
  have hmul_rhs : (smoothIndAF z * ArithmeticFunction.moebius).IsMultiplicative :=
    (smoothIndAF_isMultiplicative z).mul ArithmeticFunction.isMultiplicative_moebius
  have heq_af : roughMobiusAF z = smoothIndAF z * ArithmeticFunction.moebius := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (roughMobiusAF z) (roughMobiusAF_isMultiplicative z)
      (smoothIndAF z * ArithmeticFunction.moebius) hmul_rhs]
    intro p e hp
    rcases eq_or_ne e 0 with rfl | he0
    · rw [pow_zero, (roughMobiusAF_isMultiplicative z).1, hmul_rhs.1]
    · rw [smoothIndAF_mul_moebius_apply]
      simp only [roughMobiusAF, ArithmeticFunction.coe_mk]
      by_cases hgt : z < p
      · have hrough : ∀ q, q.Prime → q ∣ p ^ e → z < q := by
          intro q hq hqdvd
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
          rwa [hqp]
        have hfilt : (p ^ e).divisors.filter (fun a => ∀ q, q.Prime → q ∣ a → q ≤ z) = {1} := by
          ext a
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨ha_dvd, _⟩, ha_sm⟩
            rcases (Nat.dvd_prime_pow hp).mp ha_dvd with ⟨j, _, rfl⟩
            rcases eq_or_ne j 0 with rfl | hj0
            · rfl
            · exfalso
              have hple : p ≤ z := ha_sm p hp (dvd_pow_self p hj0)
              omega
          · rintro rfl
            exact ⟨⟨one_dvd _, pow_ne_zero e hp.ne_zero⟩,
              fun q hq hq1 => (hq.not_dvd_one hq1).elim⟩
        rw [hfilt, Finset.sum_singleton, Nat.div_one]
        split_ifs
        ring
      · have hnotrough : ¬ (∀ q, q.Prime → q ∣ p ^ e → z < q) := by
          intro h
          have := h p hp (dvd_pow_self p he0)
          omega
        have hfilt : (p ^ e).divisors.filter (fun a => ∀ q, q.Prime → q ∣ a → q ≤ z) =
            (p ^ e).divisors := by
          refine Finset.filter_true_of_mem fun a ha => ?_
          intro q hq hqa
          have hqpe : q ∣ p ^ e := dvd_trans hqa (Nat.dvd_of_mem_divisors ha)
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpe)
          omega
        rw [hfilt]
        split_ifs
        rw [mul_zero]
        have hzeta : (ArithmeticFunction.zeta * ArithmeticFunction.moebius :
            ArithmeticFunction ℤ) (p ^ e) = 0 := by
          rw [ArithmeticFunction.coe_zeta_mul_moebius]
          simp [hp.ne_one, he0]
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
          (fun a b => (ArithmeticFunction.zeta : ArithmeticFunction ℤ) a *
            ArithmeticFunction.moebius b)] at hzeta
        have hsum_eq : ∑ a ∈ (p ^ e).divisors,
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) a *
              ArithmeticFunction.moebius (p ^ e / a) =
            ∑ a ∈ (p ^ e).divisors, ArithmeticFunction.moebius (p ^ e / a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha0 : a ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors ha)
          simp [ArithmeticFunction.zeta_apply, ha0]
        linarith
  have hval := congrArg (fun F : ArithmeticFunction ℤ => F n) heq_af
  rw [smoothIndAF_mul_moebius_apply] at hval
  exact hval

end RoughMobius


section Bridge
open scoped Classical

/-- The identity `μ(m) 1_{P⁻(m) > z} = ∑_{a ∣ m, P⁺(a) ≤ z} μ(m / a)`, cast to `ℂ`. -/
theorem rough_identity_complex {m : ℕ} (hm : 1 ≤ m) (z : ℕ) :
    (if (∀ p, p.Prime → p ∣ m → z < p) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) =
      ∑ a ∈ m.divisors.filter (fun a => ∀ p, p.Prime → p ∣ a → p ≤ z),
        ((ArithmeticFunction.moebius (m / a) : ℤ) : ℂ) := by
  have h := rough_mobius_divisor_identity hm z
  simp only at h
  have h' := congrArg (fun t : ℤ => (t : ℂ)) h
  simp only [Int.cast_mul, Int.cast_sum] at h'
  rw [← h']
  split_ifs <;> simp

/-- Real roughness at `z` is natural roughness at `⌊z⌋₊`. -/
theorem rough_iff {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 0 ≤ z) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ ∀ p, p.Prime → p ∣ m → ⌊z⌋₊ < p := by
  constructor
  · rintro (rfl | h) p hp hpm
    · exact absurd (Nat.le_of_dvd one_pos hpm) (by have := hp.two_le; omega)
    · have h1 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
      have h2 : z < (p : ℝ) := lt_of_lt_of_le h (by exact_mod_cast h1)
      exact (Nat.floor_lt hz).mpr h2
  · intro h
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    · right
      have hmf : (m.minFac).Prime := Nat.minFac_prime hm1
      have h0 := h _ hmf (Nat.minFac_dvd m)
      have h3 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      have h4 : ((⌊z⌋₊ : ℕ) : ℝ) + 1 ≤ (m.minFac : ℝ) := by exact_mod_cast h0
      linarith

/-- Real smoothness at `z` is natural smoothness at `⌊z⌋₊`. -/
theorem smooth_iff {a : ℕ} (ha : a ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    (∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) ↔ ∀ p, p.Prime → p ∣ a → p ≤ ⌊z⌋₊ := by
  constructor
  · intro h p hp hpa
    exact Nat.le_floor (h p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩))
  · intro h p hp
    obtain ⟨hp1, hp2, -⟩ := Nat.mem_primeFactors.mp hp
    exact (Nat.le_floor_iff hz).mp (h p hp1 hp2)

/-- The completely multiplicative twist `χ(m) m^(iτ) 1_{(m, H) = 1}`. -/
noncomputable def twist (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (m : ℕ) : ℂ :=
  if Nat.Coprime m H then χ (m : ZMod Q) * ((m : ℂ) ^ (Complex.I * (τ : ℂ))) else 0

theorem twist_mul (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (a b : ℕ) :
    twist H Q χ τ (a * b) = twist H Q χ τ a * twist H Q χ τ b := by
  unfold twist
  by_cases ha : Nat.Coprime a H <;> by_cases hb : Nat.Coprime b H
  · have hab : Nat.Coprime (a * b) H := Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩
    rw [ite_eq_left hab, ite_eq_left ha, ite_eq_left hb]
    simp only [Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
    ring
  · have hab : ¬ Nat.Coprime (a * b) H := fun h => hb (Nat.coprime_mul_iff_left.mp h).2
    rw [ite_eq_right hab, ite_eq_right hb, mul_zero]
  · have hab : ¬ Nat.Coprime (a * b) H := fun h => ha (Nat.coprime_mul_iff_left.mp h).1
    rw [ite_eq_right hab, ite_eq_right ha, zero_mul]
  · have hab : ¬ Nat.Coprime (a * b) H := fun h => ha (Nat.coprime_mul_iff_left.mp h).1
    rw [ite_eq_right hab, ite_eq_right ha, zero_mul]

theorem norm_twist_le (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ‖twist H Q χ τ m‖ ≤ 1 := by
  unfold twist
  split_ifs
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (Complex.I * (τ : ℂ)).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact DirichletCharacter.norm_le_one χ _
  · simp

/-- Twisted Moebius summatory function. -/
noncomputable def twSum (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (y : ℕ) : ℂ :=
  ∑ b ∈ Finset.Icc 1 y, ((ArithmeticFunction.moebius b : ℤ) : ℂ) * twist H Q χ τ b

theorem twSum_eq (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (y : ℕ) :
    twSum H Q χ τ y =
      ∑ b ∈ (Finset.Icc 1 y).filter (fun b => Nat.Coprime b H),
        ((ArithmeticFunction.moebius b : ℤ) : ℂ) * χ (b : ZMod Q) *
          ((b : ℂ) ^ (Complex.I * (τ : ℂ))) := by
  rw [twSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  unfold twist
  split_ifs <;> ring

theorem norm_twSum_le (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (y : ℕ) :
    ‖twSum H Q χ τ y‖ ≤ y := by
  unfold twSum
  calc _ ≤ ∑ b ∈ Finset.Icc 1 y, ‖((ArithmeticFunction.moebius b : ℤ) : ℂ) * twist H Q χ τ b‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _b ∈ Finset.Icc 1 y, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        rw [norm_mul]
        have h1 : ‖((ArithmeticFunction.moebius b : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h2 := norm_twist_le H Q χ τ hb1
        calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = y := by simp

theorem sum_twist_divisors (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) {m : ℕ}
    (S : ℕ → Prop) [DecidablePred S] :
    ∑ a ∈ m.divisors.filter S, twist H Q χ τ a *
        (((ArithmeticFunction.moebius (m / a) : ℤ) : ℂ) * twist H Q χ τ (m / a)) =
      (∑ a ∈ m.divisors.filter S, ((ArithmeticFunction.moebius (m / a) : ℤ) : ℂ)) *
        twist H Q χ τ m := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have hdvd : a ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
  have hm : twist H Q χ τ m = twist H Q χ τ a * twist H Q χ τ (m / a) := by
    rw [← twist_mul, Nat.mul_div_cancel' hdvd]
  rw [hm]
  ring

/-- Hyperbola rearrangement: sum over `m ≤ U` and divisors `a ∣ m` in `S`. -/
theorem sum_divisors_swap (H Q : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (U : ℕ)
    (S : ℕ → Prop) [DecidablePred S] :
    ∑ m ∈ Finset.Icc 1 U, ∑ a ∈ m.divisors.filter S,
        twist H Q χ τ a *
          (((ArithmeticFunction.moebius (m / a) : ℤ) : ℂ) * twist H Q χ τ (m / a)) =
      ∑ a ∈ (Finset.Icc 1 U).filter S, twist H Q χ τ a * twSum H Q χ τ (U / a) := by
  have hswap : ∀ m a, m ∈ Finset.Icc 1 U ∧ a ∈ m.divisors.filter S ↔
      m ∈ (Finset.Icc 1 U).filter (fun m => a ∣ m) ∧ a ∈ (Finset.Icc 1 U).filter S := by
    intro m a
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hm1, hmU⟩, ⟨hdvd, hm0⟩, hS⟩
      have h1 : a ≤ m := Nat.le_of_dvd (by omega) hdvd
      have h2 : 0 < a := Nat.pos_of_dvd_of_pos hdvd (by omega)
      exact ⟨⟨⟨hm1, hmU⟩, hdvd⟩, ⟨⟨by omega, by omega⟩, hS⟩⟩
    · rintro ⟨⟨⟨hm1, hmU⟩, hdvd⟩, ⟨⟨ha1, haU⟩, hS⟩⟩
      exact ⟨⟨hm1, hmU⟩, ⟨hdvd, by omega⟩, hS⟩
  rw [Finset.sum_comm' hswap]
  apply Finset.sum_congr rfl
  intro a ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have hapos : 0 < a := by omega
  rw [twSum, Finset.mul_sum]
  apply Finset.sum_nbij' (fun m => m / a) (fun b => a * b)
  · intro m hm
    obtain ⟨⟨hm1, hmU⟩, hdvd⟩ := by simpa only [Finset.mem_filter, Finset.mem_Icc] using hm
    obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k hapos]
    simp only [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp at hm1
      · omega
    · rw [Nat.le_div_iff_mul_le hapos]
      linarith [mul_comm a k]
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hb2 : b * a ≤ U := (Nat.le_div_iff_mul_le hapos).mp hb.2
    refine ⟨⟨?_, ?_⟩, Dvd.intro b rfl⟩
    · nlinarith
    · linarith [mul_comm a b]
  · intro m hm
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
  · intro b _
    exact Nat.mul_div_cancel_left b hapos
  · intro m _
    rfl

/-- Eventual conditions on the real variable `x = H`. -/
theorem eventually_major {A A₀ CG : ℝ} (hA : 0 < A) (_hA₀ : 0 < A₀) (hCG : 0 < CG) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      Real.exp 1 ≤ x ∧
      (Real.log x) ^ A₀ * (2 * (Real.log x) ^ (A + 25) + 2) ≤ x ∧
      CG * (Real.log x) ^ A ≤ x ^ ((1 : ℝ) / 2000) := by
  have e1 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 1 ≤ x := Filter.eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ A₀ * (2 * (Real.log x) ^ (A + 25) + 2) ≤ x := by
    have h := (isLittleO_log_rpow_rpow_atTop (A₀ + (A + 25)) (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (Real.exp 1)] with x hx hxe
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hl1 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hl0 : 0 < Real.log x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_one] at hx
    have hpow1 : 1 ≤ (Real.log x) ^ (A + 25) := Real.one_le_rpow hl1 (by linarith)
    have hsplit : (Real.log x) ^ (A₀ + (A + 25)) =
        (Real.log x) ^ A₀ * (Real.log x) ^ (A + 25) := Real.rpow_add hl0 _ _
    have hA0pos : 0 ≤ (Real.log x) ^ A₀ := Real.rpow_nonneg hl0.le _
    calc (Real.log x) ^ A₀ * (2 * (Real.log x) ^ (A + 25) + 2)
        ≤ (Real.log x) ^ A₀ * (4 * (Real.log x) ^ (A + 25)) := by
          apply mul_le_mul_of_nonneg_left _ hA0pos; linarith
      _ = 4 * (Real.log x) ^ (A₀ + (A + 25)) := by rw [hsplit]; ring
      _ ≤ x := by linarith
  have e3 : ∀ᶠ x : ℝ in Filter.atTop, CG * (Real.log x) ^ A ≤ x ^ ((1 : ℝ) / 2000) := by
    have h := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 2000 by norm_num)).bound
      (show (0 : ℝ) < 1 / CG by positivity)
    filter_upwards [h, Filter.eventually_ge_atTop (Real.exp 1)] with x hx hxe
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hl0 : 0 < Real.log x := by
      have : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    calc CG * (Real.log x) ^ A ≤ CG * (1 / CG * x ^ ((1 : ℝ) / 2000)) :=
          mul_le_mul_of_nonneg_left hx hCG.le
      _ = x ^ ((1 : ℝ) / 2000) := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (e1.and (e2.and e3))
  exact ⟨x₀, fun x hx => hx₀ x hx⟩

/-- Exponent bookkeeping for the small-`a` range. -/
theorem final_arith {U H CG L A X : ℝ} (hU1 : 1 ≤ U) (hH : 1 ≤ H) (hL : 0 < L) (hX0 : 0 ≤ X)
    (hX : X ≤ H ^ (3 : ℝ)) (hHU : H ^ ((1 : ℝ) / 200) ≤ U)
    (hCL : CG * L ^ A ≤ H ^ ((1 : ℝ) / 2000)) (_hCG : 0 < CG) :
    U ^ ((1 : ℝ) / 4) * (CG * U ^ ((1 : ℝ) / 2 + 1 / 10000) * X ^ ((1 : ℝ) / 10000)) ≤
      U / L ^ A := by
  have hU0 : 0 < U := by linarith
  have hH0 : 0 < H := by linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  rw [le_div_iff₀ hLA]
  have h1 : X ^ ((1 : ℝ) / 10000) ≤ H ^ ((3 : ℝ) / 10000) := by
    calc X ^ ((1 : ℝ) / 10000) ≤ (H ^ (3 : ℝ)) ^ ((1 : ℝ) / 10000) :=
          Real.rpow_le_rpow hX0 hX (by norm_num)
      _ = H ^ ((3 : ℝ) / 10000) := by rw [← Real.rpow_mul hH0.le]; norm_num
  have h2 : H ≤ U ^ (200 : ℝ) := by
    calc H = (H ^ ((1 : ℝ) / 200)) ^ (200 : ℝ) := by
          rw [← Real.rpow_mul hH0.le]; norm_num
      _ ≤ U ^ (200 : ℝ) := Real.rpow_le_rpow (by positivity) hHU (by norm_num)
  have h3 : CG * L ^ A * X ^ ((1 : ℝ) / 10000) ≤ H ^ ((1 : ℝ) / 1250) := by
    calc CG * L ^ A * X ^ ((1 : ℝ) / 10000)
        ≤ H ^ ((1 : ℝ) / 2000) * H ^ ((3 : ℝ) / 10000) :=
          mul_le_mul hCL h1 (by positivity) (by positivity)
      _ = H ^ ((1 : ℝ) / 1250) := by rw [← Real.rpow_add hH0]; norm_num
  have h4 : H ^ ((1 : ℝ) / 1250) ≤ U ^ ((4 : ℝ) / 25) := by
    calc H ^ ((1 : ℝ) / 1250) ≤ (U ^ (200 : ℝ)) ^ ((1 : ℝ) / 1250) :=
          Real.rpow_le_rpow hH0.le h2 (by norm_num)
      _ = U ^ ((4 : ℝ) / 25) := by rw [← Real.rpow_mul hU0.le]; norm_num
  have h5 : U ^ ((1 : ℝ) / 4) * U ^ ((1 : ℝ) / 2 + 1 / 10000) * U ^ ((4 : ℝ) / 25) ≤ U := by
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
    calc U ^ ((1 : ℝ) / 4 + ((1 : ℝ) / 2 + 1 / 10000) + 4 / 25) ≤ U ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
      _ = U := Real.rpow_one U
  calc U ^ ((1 : ℝ) / 4) * (CG * U ^ ((1 : ℝ) / 2 + 1 / 10000) * X ^ ((1 : ℝ) / 10000)) * L ^ A
      = U ^ ((1 : ℝ) / 4) * U ^ ((1 : ℝ) / 2 + 1 / 10000) *
          (CG * L ^ A * X ^ ((1 : ℝ) / 10000)) := by ring
    _ ≤ U ^ ((1 : ℝ) / 4) * U ^ ((1 : ℝ) / 2 + 1 / 10000) * U ^ ((4 : ℝ) / 25) := by
        apply mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ ≤ U := h5

end Bridge

section MainBridge
open scoped Classical

/-- **Bridge.** Children G and R imply the frozen parent statement. -/
theorem major_arc_of_grh_and_rankin :
    GrhTwistedMoebiusSqrt → RankinSmoothTail → MajorArcRoughMoebius := by
  intro hG hR A A₀ hA hA₀
  obtain ⟨CG, hCG, hGb⟩ := hG (1 / 10000) (by norm_num)
  obtain ⟨CR, hCR, HR, hHR4, hRb⟩ := hR A hA
  obtain ⟨x₀, hx₀⟩ := eventually_major hA hA₀ hCG
  refine ⟨1 + CR, by linarith, max HR ⌈x₀⌉₊, le_trans hHR4 (le_max_left _ _), ?_⟩
  intro H hH heven q hq1 hqA Q hQne hQ χ τ hτ U hU1 hU2 z
  -- basic facts
  have hHR : HR ≤ H := le_trans (le_max_left _ _) hH
  have hH4 : 4 ≤ H := le_trans hHR4 hHR
  have hHr4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH4
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hHx : x₀ ≤ (H : ℝ) := by
    have h1 : ((⌈x₀⌉₊ : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hH
    exact (Nat.le_ceil x₀).trans h1
  obtain ⟨hHe, hE2, hE3⟩ := hx₀ (H : ℝ) hHx
  have hL0 : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have hUr1 : (1 : ℝ) ≤ (U : ℝ) :=
    le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hU1
  have hUpos : (0 : ℝ) < (U : ℝ) := by linarith
  -- Step 1: rewrite the rough sum as a hyperbola sum over smooth `a`
  have hsum : (∑ m ∈ (Finset.Icc 1 U).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H),
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * χ (m : ZMod Q) *
          ((m : ℂ) ^ (Complex.I * (τ : ℂ)))) =
      ∑ a ∈ (Finset.Icc 1 U).filter (fun a => ∀ p, p.Prime → p ∣ a → p ≤ ⌊z⌋₊),
        twist H Q χ τ a * twSum H Q χ τ (U / a) := by
    rw [Finset.sum_filter, ← sum_divisors_swap H Q χ τ U]
    apply Finset.sum_congr rfl
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [sum_twist_divisors H Q χ τ, ← rough_identity_complex hm1 ⌊z⌋₊]
    have hiff := rough_iff hm1 hz0
    unfold twist
    by_cases h1 : (m = 1 ∨ z < (m.minFac : ℝ)) <;> by_cases h2 : Nat.Coprime m H
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (hiff.mp h1), ite_eq_left h2]
      ring
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 (hiff.mpr h)), zero_mul]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 (hiff.mpr h)), zero_mul]
  rw [hsum]
  -- Step 2: drop the twist on `a`
  set F := (Finset.Icc 1 U).filter (fun a => ∀ p, p.Prime → p ∣ a → p ≤ ⌊z⌋₊) with hF
  set V : ℝ := (U : ℝ) ^ ((1 : ℝ) / 4) with hV
  have hnorm : ‖∑ a ∈ F, twist H Q χ τ a * twSum H Q χ τ (U / a)‖ ≤
      ∑ a ∈ F, ‖twSum H Q χ τ (U / a)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    rw [norm_mul]
    calc ‖twist H Q χ τ a‖ * ‖twSum H Q χ τ (U / a)‖ ≤ 1 * ‖twSum H Q χ τ (U / a)‖ :=
          mul_le_mul_of_nonneg_right (norm_twist_le H Q χ τ ha1) (norm_nonneg _)
      _ = ‖twSum H Q χ τ (U / a)‖ := one_mul _
  -- Step 3: large smooth `a`, trivial bound and child R
  have hFR : F.filter (fun a : ℕ => V < (a : ℝ)) =
      (Finset.Icc 1 U).filter (fun a : ℕ => (U : ℝ) ^ ((1 : ℝ) / 4) < (a : ℝ) ∧
        ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) := by
    ext a
    simp only [hF, hV, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha1, haU⟩, hSa⟩, hVa⟩
      exact ⟨⟨ha1, haU⟩, hVa, (smooth_iff (by omega) hz0).mpr hSa⟩
    · rintro ⟨⟨ha1, haU⟩, hVa, hsm⟩
      exact ⟨⟨⟨ha1, haU⟩, (smooth_iff (by omega) hz0).mp hsm⟩, hVa⟩
  have hP1 : ∑ a ∈ F.filter (fun a : ℕ => V < (a : ℝ)), ‖twSum H Q χ τ (U / a)‖ ≤
      (U : ℝ) * (CR / (Real.log (H : ℝ)) ^ A) := by
    rw [hFR]
    have hR' := hRb H hHR U hU1
    calc _ ≤ ∑ a ∈ (Finset.Icc 1 U).filter (fun a : ℕ => (U : ℝ) ^ ((1 : ℝ) / 4) < (a : ℝ) ∧
            ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z), (U : ℝ) * (1 / (a : ℝ)) := by
          apply Finset.sum_le_sum
          intro a _
          calc ‖twSum H Q χ τ (U / a)‖ ≤ ((U / a : ℕ) : ℝ) := norm_twSum_le H Q χ τ (U / a)
            _ ≤ (U : ℝ) / (a : ℝ) := Nat.cast_div_le
            _ = (U : ℝ) * (1 / (a : ℝ)) := by ring
      _ = (U : ℝ) * ∑ a ∈ (Finset.Icc 1 U).filter (fun a : ℕ =>
            (U : ℝ) ^ ((1 : ℝ) / 4) < (a : ℝ) ∧ ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z),
            1 / (a : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (U : ℝ) * (CR / (Real.log (H : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hR' hUpos.le
  -- Step 4: small `a`, child G
  have hQle : (Q : ℝ) ≤ (q : ℝ) * (H : ℝ) := by
    have h1 : Q ≤ q * H := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hQ
    exact_mod_cast h1
  have hτ2 : |τ| + 2 ≤ 2 * (Real.log (H : ℝ)) ^ (A + 25) + 2 := by linarith
  have hX : (Q : ℝ) * (H : ℝ) * (|τ| + 2) ≤ (H : ℝ) ^ (3 : ℝ) := by
    have hLA0 : 0 ≤ (Real.log (H : ℝ)) ^ A₀ := Real.rpow_nonneg hL0.le _
    calc (Q : ℝ) * (H : ℝ) * (|τ| + 2)
        ≤ ((Real.log (H : ℝ)) ^ A₀ * (H : ℝ)) * (H : ℝ) *
            (2 * (Real.log (H : ℝ)) ^ (A + 25) + 2) := by
          apply mul_le_mul _ hτ2 (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ hHpos.le
          calc (Q : ℝ) ≤ (q : ℝ) * (H : ℝ) := hQle
            _ ≤ (Real.log (H : ℝ)) ^ A₀ * (H : ℝ) := mul_le_mul_of_nonneg_right hqA hHpos.le
      _ = (H : ℝ) * (H : ℝ) *
            ((Real.log (H : ℝ)) ^ A₀ * (2 * (Real.log (H : ℝ)) ^ (A + 25) + 2)) := by ring
      _ ≤ (H : ℝ) * (H : ℝ) * (H : ℝ) := by
          apply mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = (H : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hterm : ∀ a ∈ F.filter (fun a : ℕ => ¬ V < (a : ℝ)),
      ‖twSum H Q χ τ (U / a)‖ ≤ CG * (U : ℝ) ^ ((1 : ℝ) / 2 + 1 / 10000) *
        ((Q : ℝ) * (H : ℝ) * (|τ| + 2)) ^ ((1 : ℝ) / 10000) := by
    intro a ha
    have haF := (Finset.mem_filter.mp ha).1
    have haI := (Finset.mem_Icc.mp (Finset.mem_filter.mp haF).1)
    have hy1 : 1 ≤ U / a := (Nat.one_le_div_iff (by omega)).mpr haI.2
    have hG' := hGb H (by omega) Q hQ1 χ τ (U / a) hy1
    rw [← twSum_eq] at hG'
    refine hG'.trans ?_
    have hyU : ((U / a : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.div_le_self U a
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hCG.le
    exact Real.rpow_le_rpow (by positivity) hyU (by norm_num)
  have hcard : (((F.filter (fun a : ℕ => ¬ V < (a : ℝ))).card : ℕ) : ℝ) ≤ V := by
    have hsub : F.filter (fun a : ℕ => ¬ V < (a : ℝ)) ⊆ Finset.Icc 1 ⌊V⌋₊ := by
      intro a ha
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      exact ⟨ha.1.1.1, Nat.le_floor (not_lt.mp ha.2)⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc (((F.filter (fun a : ℕ => ¬ V < (a : ℝ))).card : ℕ) : ℝ) ≤ ((⌊V⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ V := Nat.floor_le (by positivity)
  have hP2 : ∑ a ∈ F.filter (fun a : ℕ => ¬ V < (a : ℝ)), ‖twSum H Q χ τ (U / a)‖ ≤
      (U : ℝ) / (Real.log (H : ℝ)) ^ A := by
    calc _ ≤ ∑ _a ∈ F.filter (fun a : ℕ => ¬ V < (a : ℝ)), CG * (U : ℝ) ^ ((1 : ℝ) / 2 + 1 / 10000) *
          ((Q : ℝ) * (H : ℝ) * (|τ| + 2)) ^ ((1 : ℝ) / 10000) := Finset.sum_le_sum hterm
      _ = (((F.filter (fun a : ℕ => ¬ V < (a : ℝ))).card : ℕ) : ℝ) *
          (CG * (U : ℝ) ^ ((1 : ℝ) / 2 + 1 / 10000) *
            ((Q : ℝ) * (H : ℝ) * (|τ| + 2)) ^ ((1 : ℝ) / 10000)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ V * (CG * (U : ℝ) ^ ((1 : ℝ) / 2 + 1 / 10000) *
            ((Q : ℝ) * (H : ℝ) * (|τ| + 2)) ^ ((1 : ℝ) / 10000)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (U : ℝ) / (Real.log (H : ℝ)) ^ A :=
          final_arith hUr1 (by linarith) hL0 (by positivity) hX hU1 hE3 hCG
  -- Step 5: assemble
  calc ‖∑ a ∈ F, twist H Q χ τ a * twSum H Q χ τ (U / a)‖
      ≤ ∑ a ∈ F, ‖twSum H Q χ τ (U / a)‖ := hnorm
    _ = ∑ a ∈ F.filter (fun a : ℕ => V < (a : ℝ)), ‖twSum H Q χ τ (U / a)‖ +
          ∑ a ∈ F.filter (fun a : ℕ => ¬ V < (a : ℝ)), ‖twSum H Q χ τ (U / a)‖ :=
        (Finset.sum_filter_add_sum_filter_not F (fun a : ℕ => V < (a : ℝ)) _).symm
    _ ≤ (U : ℝ) * (CR / (Real.log (H : ℝ)) ^ A) + (U : ℝ) / (Real.log (H : ℝ)) ^ A :=
        add_le_add hP1 hP2
    _ = (1 + CR) * (U : ℝ) / (Real.log (H : ℝ)) ^ A := by ring

end MainBridge

end GoldbachChowlaMajorArcSplit
