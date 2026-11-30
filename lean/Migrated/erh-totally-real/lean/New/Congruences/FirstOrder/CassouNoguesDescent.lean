import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic

/-!
# Descent from the `q`-th roots of unity: the sum over the nontrivial twists is an integer

In the elementary proof of the Deligne–Ribet congruences (Shintani's cones, Cassou-Noguès'
smoothing at a prime `𝔮` of prime norm `q`), the smoothed class series is a finite sum, over cones
and over the nontrivial additive characters `x ↦ ζ ^ (j · φ x)` (`0 < j < q`) of `𝓞 / 𝔮 ≅ ℤ / q`,
of cone sums with twists `ξᵢ = (ζ ^ j) ^ tᵢ`, `q ∤ tᵢ`. The regularised value `V j` of such a cone
sum satisfies

  `V j · (∏ᵢ (1 - ξᵢ)) ^ K = (ζ ^ j) ^ x₀ · ∑_{m ∈ B} c m · ∏ᵢ ξᵢ ^ mᵢ`

with coefficients `c m` in `d ℤ` (`d = ℓ ^ n` for the congruence). This file proves that then

  `q ^ (#ι · K) · ∑_{0 < j < q} V j ∈ d ℤ`

(`New.OddPart.CassouNogues.exists_int_sum_twists`), and in the form used by the congruence, for a
prime `ℓ ≠ q`: `∃ a c, ¬ ℓ ∣ c ∧ c · ∑ j, V j = ℓ ^ n · a` (`exists_int_sum_twists_prime_pow`).

Proof. `1 - ω` divides `q` for a primitive `q`-th root of unity `ω`, with cofactor a polynomial in
`ω` with integer coefficients (`one_sub_mul_cofactor`: `(1 - ω) · ∑_{k<q} ∑_{i<k} ω^i = q`); so
`V j · q ^ (#ι · K) = d · G (ζ ^ j)` for one polynomial `G ∈ ℤ[X]`, the same for every `j`; and
`∑_{0<j<q} (ζ ^ j) ^ k` is `q - 1` or `-1` (`sum_erase_zero_pow_pow`).
-/

open Finset Polynomial

namespace New.OddPart.CassouNogues

/-- For a primitive `q`-th root of unity `ζ` (`q` prime), `∑_{0<j<q} (ζ ^ j) ^ k` is `q - 1` if
`q ∣ k` and `-1` otherwise. -/
lemma sum_erase_zero_pow_pow {q : ℕ} (hq : q.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) (k : ℕ) :
    ∑ j ∈ (range q).erase 0, (ζ ^ j) ^ k = if q ∣ k then (q : ℂ) - 1 else -1 := by
  have h0 : (0 : ℕ) ∈ range q := Finset.mem_range.2 hq.pos
  have h_comm : ∀ j : ℕ, (ζ ^ j) ^ k = (ζ ^ k) ^ j := fun j ↦ pow_right_comm ζ j k
  simp only [h_comm]
  rw [Finset.sum_erase_eq_sub h0, pow_zero]
  split_ifs with hk
  · rw [(hζ.pow_eq_one_iff_dvd k).2 hk]
    simp
  · have hζ' : IsPrimitiveRoot (ζ ^ k) q :=
      hζ.pow_of_coprime k ((Nat.Prime.coprime_iff_not_dvd hq).2 hk).symm
    rw [hζ'.geom_sum_eq_zero hq.one_lt, zero_sub]

/-- The cofactor of `1 - X` in `q` modulo `1 + X + ⋯ + X^(q-1)`. -/
noncomputable def cofactor (q : ℕ) : ℤ[X] := ∑ k ∈ range q, ∑ i ∈ range k, X ^ i

/-- `1 - ω` divides `q` for a primitive `q`-th root of unity `ω`, `q > 1`:
`(1 - ω) · cofactor(ω) = q`. -/
lemma one_sub_mul_cofactor {q : ℕ} (hq : 1 < q) {ω : ℂ} (hω : IsPrimitiveRoot ω q) :
    (1 - ω) * aeval ω (cofactor q) = q := by
  unfold cofactor
  simp only [map_sum, map_pow, aeval_X]
  rw [Finset.mul_sum]
  simp only [mul_neg_geom_sum]
  rw [Finset.sum_sub_distrib, hω.geom_sum_eq_zero hq]
  simp

/-- The sum over `0 < j < q` of the values at `ζ ^ j` of a polynomial with integer coefficients is
an integer. -/
lemma exists_int_sum_aeval {q : ℕ} (hq : q.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) (G : ℤ[X]) :
    ∃ a : ℤ, ∑ j ∈ (range q).erase 0, aeval (ζ ^ j) G = a := by
  refine ⟨∑ k ∈ range (G.natDegree + 1), G.coeff k * if q ∣ k then (q : ℤ) - 1 else -1, ?_⟩
  simp only [aeval_eq_sum_range, zsmul_eq_mul]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, sum_erase_zero_pow_pow hq hζ]

/-- **Descent from the `q`-th roots of unity.** Let `ζ` be a primitive `q`-th root of unity, `q`
prime, `t : ι → ℕ` with `q ∤ t i`, and `V j` (`0 < j < q`) complex numbers with
`V j · (∏ᵢ (1 - (ζ^j)^(t i)))^K = (ζ^j)^x₀ · ∑_{m ∈ B} c m · ∏ᵢ ((ζ^j)^(t i))^(m i)` where every
`c m` is an integer multiple of `d`. Then `q ^ (#ι · K) · ∑_{0<j<q} V j` is an integer multiple
of `d`. -/
theorem exists_int_sum_twists {q : ℕ} (hq : q.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    {ι : Type*} [Fintype ι] (t : ι → ℕ) (ht : ∀ i, ¬q ∣ t i) (K x₀ : ℕ)
    (B : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ) (d : ℤ) (hc : ∀ m ∈ B, ∃ n : ℤ, c m = d * n)
    (V : ℕ → ℂ)
    (hV : ∀ j ∈ (range q).erase 0, V j * (∏ i, (1 - (ζ ^ j) ^ t i)) ^ K =
      (ζ ^ j) ^ x₀ * ∑ m ∈ B, c m * ∏ i, ((ζ ^ j) ^ t i) ^ m i) :
    ∃ a : ℤ, (q : ℂ) ^ (Fintype.card ι * K) * ∑ j ∈ (range q).erase 0, V j = d * a := by
  classical
  have hc' : ∀ m : ι → ℕ, ∃ n : ℤ, m ∈ B → c m = d * n := fun m ↦ by
    by_cases hm : m ∈ B
    · obtain ⟨n, hn⟩ := hc m hm
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose n hn using hc'
  let G : ℤ[X] := (X ^ x₀ * ∑ m ∈ B, C (n m) * ∏ i, (X ^ t i) ^ m i) *
    ∏ i, ((cofactor q).comp (X ^ t i)) ^ K
  have key : ∀ j ∈ (range q).erase 0,
      (q : ℂ) ^ (Fintype.card ι * K) * V j = d * aeval (ζ ^ j) G := by
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
    have hjq : j < q := Finset.mem_range.1 (Finset.mem_erase.1 hj).2
    have hz : IsPrimitiveRoot (ζ ^ j) q :=
      hζ.pow_of_coprime j ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h_dvd ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h_dvd) (not_le.2 hjq)).symm
    have hω : ∀ i, IsPrimitiveRoot ((ζ ^ j) ^ t i) q := fun i ↦
      hz.pow_of_coprime (t i) ((Nat.Prime.coprime_iff_not_dvd hq).2 (ht i)).symm
    have hq_pow : (q : ℂ) ^ (Fintype.card ι * K) =
        (∏ i, (1 - (ζ ^ j) ^ t i)) ^ K *
          ∏ i, (aeval ((ζ ^ j) ^ t i) (cofactor q)) ^ K := by
      rw [Finset.prod_pow, ← mul_pow, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun i _ ↦ one_sub_mul_cofactor hq.one_lt (hω i), Finset.prod_const,
        Finset.card_univ, ← pow_mul]
    have hG : aeval (ζ ^ j) G = ((ζ ^ j) ^ x₀ * ∑ m ∈ B, (n m : ℂ) * ∏ i, ((ζ ^ j) ^ t i) ^ m i) *
        ∏ i, (aeval ((ζ ^ j) ^ t i) (cofactor q)) ^ K := by
      simp only [G, map_mul, map_sum, map_prod, map_pow, aeval_X, aeval_comp,
        eq_intCast, map_intCast]
    have hsum : ∑ m ∈ B, c m * ∏ i, ((ζ ^ j) ^ t i) ^ m i =
        d * ∑ m ∈ B, (n m : ℂ) * ∏ i, ((ζ ^ j) ^ t i) ^ m i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hn m hm]; ring
    rw [hq_pow, hG, mul_comm _ (V j), ← mul_assoc, hV j hj, hsum]
    ring
  obtain ⟨a, ha⟩ := exists_int_sum_aeval hq hζ G
  refine ⟨a, ?_⟩
  rw [Finset.mul_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ha]

/-- **The form used by the congruence.** With `d = ℓ ^ n` for a prime `ℓ ≠ q`: there are an
integer `a` and a natural number `c` prime to `ℓ` with `c · ∑_{0<j<q} V j = ℓ ^ n · a`. -/
theorem exists_int_sum_twists_prime_pow {q ℓ : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) {ι : Type*} [Fintype ι] (t : ι → ℕ) (ht : ∀ i, ¬q ∣ t i)
    (K x₀ n : ℕ) (B : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ)
    (hc : ∀ m ∈ B, ∃ r : ℤ, c m = (ℓ : ℂ) ^ n * r) (V : ℕ → ℂ)
    (hV : ∀ j ∈ (range q).erase 0, V j * (∏ i, (1 - (ζ ^ j) ^ t i)) ^ K =
      (ζ ^ j) ^ x₀ * ∑ m ∈ B, c m * ∏ i, ((ζ ^ j) ^ t i) ^ m i) :
    ∃ (a : ℤ) (c' : ℕ), ¬ℓ ∣ c' ∧ (c' : ℂ) * ∑ j ∈ (range q).erase 0, V j = (ℓ : ℂ) ^ n * a := by
  obtain ⟨a, ha⟩ := exists_int_sum_twists hq hζ t ht K x₀ B c ((ℓ : ℤ) ^ n)
    (fun m hm ↦ by obtain ⟨r, hr⟩ := hc m hm; exact ⟨r, by rw [hr]; push_cast; ring⟩) V hV
  refine ⟨a, q ^ (Fintype.card ι * K), fun h_dvd ↦ ?_, ?_⟩
  · exact hℓq ((Nat.prime_dvd_prime_iff_eq hℓ hq).1 (hℓ.dvd_of_dvd_pow h_dvd))
  · push_cast at ha ⊢
    exact ha

/-! ### The target predicate: multiples of `ℓ ^ n` in the localisation of `ℤ` at `ℓ` -/

/-- `T ∈ ℓ ^ n · ℤ_(ℓ)`, in the form in which `New.OddPart.DeligneRibetStatement` states its
conclusion: `c · T = ℓ ^ n · a` for an integer `a` and a natural number `c` prime to `ℓ`. -/
def InPowLocal (ℓ n : ℕ) (T : ℂ) : Prop :=
  ∃ (a : ℤ) (c : ℕ), ¬ℓ ∣ c ∧ (c : ℂ) * T = (ℓ : ℂ) ^ n * a

lemma InPowLocal.zero (ℓ n : ℕ) (hℓ : ℓ ≠ 1) : InPowLocal ℓ n 0 :=
  ⟨0, 1, fun h ↦ hℓ (Nat.dvd_one.1 h), by simp⟩

lemma InPowLocal.add {ℓ n : ℕ} (hℓ : ℓ.Prime) {T T' : ℂ} (h : InPowLocal ℓ n T)
    (h' : InPowLocal ℓ n T') : InPowLocal ℓ n (T + T') := by
  obtain ⟨a, c, hc, hac⟩ := h
  obtain ⟨a', c', hc', hac'⟩ := h'
  refine ⟨c' * a + c * a', c * c', fun h_dvd ↦ ?_, ?_⟩
  · rcases hℓ.dvd_mul.1 h_dvd with h1 | h1
    · exact hc h1
    · exact hc' h1
  · push_cast
    linear_combination (c' : ℂ) * hac + (c : ℂ) * hac'

lemma InPowLocal.int_mul {ℓ n : ℕ} {T : ℂ} (h : InPowLocal ℓ n T) (r : ℤ) :
    InPowLocal ℓ n (r * T) := by
  obtain ⟨a, c, hc, hac⟩ := h
  exact ⟨r * a, c, hc, by push_cast; linear_combination (r : ℂ) * hac⟩

lemma InPowLocal.sum {ℓ n : ℕ} (hℓ : ℓ.Prime) {κ : Type*} (s : Finset κ) {T : κ → ℂ}
    (h : ∀ i ∈ s, InPowLocal ℓ n (T i)) : InPowLocal ℓ n (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InPowLocal.zero ℓ n hℓ.ne_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hℓ
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A factor prime to `ℓ` can be removed: if `m · T ∈ ℓ ^ n · ℤ_(ℓ)` with `ℓ ∤ m`, then
`T ∈ ℓ ^ n · ℤ_(ℓ)`. -/
lemma InPowLocal.of_natCast_mul {ℓ n : ℕ} (hℓ : ℓ.Prime) {m : ℕ} (hm : ¬ℓ ∣ m) {T : ℂ}
    (h : InPowLocal ℓ n (m * T)) : InPowLocal ℓ n T := by
  obtain ⟨a, c, hc, hac⟩ := h
  refine ⟨a, c * m, fun h_dvd ↦ ?_, ?_⟩
  · rcases hℓ.dvd_mul.1 h_dvd with h1 | h1
    · exact hc h1
    · exact hm h1
  · push_cast
    linear_combination hac

/-- The descent in terms of the target predicate. -/
theorem inPowLocal_sum_twists {q ℓ : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) {ι : Type*} [Fintype ι] (t : ι → ℕ) (ht : ∀ i, ¬q ∣ t i)
    (K x₀ n : ℕ) (B : Finset (ι → ℕ)) (c : (ι → ℕ) → ℂ)
    (hc : ∀ m ∈ B, ∃ r : ℤ, c m = (ℓ : ℂ) ^ n * r) (V : ℕ → ℂ)
    (hV : ∀ j ∈ (range q).erase 0, V j * (∏ i, (1 - (ζ ^ j) ^ t i)) ^ K =
      (ζ ^ j) ^ x₀ * ∑ m ∈ B, c m * ∏ i, ((ζ ^ j) ^ t i) ^ m i) :
    InPowLocal ℓ n (∑ j ∈ (range q).erase 0, V j) :=
  exists_int_sum_twists_prime_pow hq hℓ hℓq hζ t ht K x₀ n B c hc V hV

end New.OddPart.CassouNogues
