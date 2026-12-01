import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Comparing the absolute norms of two elements prime by prime

The finite-place half of Theorem 2.2 of Yuan–Zhang, as algebra. Let `E ⊆ K` be number fields,
`τ, τ' : E → K` two embeddings, and `c, c' ∈ Kˣ`. Suppose that for every prime number `p` there
are `δ ∈ Eˣ`, integers `n, n'` prime to `p`, and integers `u, u'` of `K` dividing rational
integers prime to `p`, with

`n · c = τ δ · u`,  `n' · c' = τ' δ · u'`.

Then `|N_{K/ℚ} c| = |N_{K/ℚ} c'|` (`abs_norm_eq_of_local_factorisations`).

In the application `c`, `c'` are the entries at one marked direction of the tangent maps of an
isogeny `f` of CM abelian schemes and of its dual; `u`, `u'` are the entries of an isogeny of
degree prime to `p` (so they divide the degree), and `n f = δ ∘ (that isogeny)` with `δ` in the
CM order acting on the tangent lines through `τ` and through `τ' = τ ∘ c`. No `p`-divisible group
is used.
-/

namespace New.Arakelov

open NumberField Module

/-- Two nonzero rational numbers that differ, for every prime `p`, by a ratio of integers prime to
`p` have the same absolute value. -/
lemma abs_eq_abs_of_local_ratios {q q' : ℚ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ∃ a b : ℤ, ¬(p : ℤ) ∣ a ∧ ¬(p : ℤ) ∣ b ∧ (a : ℚ) * q = b * q') :
    |q| = |q'| := by
  set r : ℚ := q / q' with hr
  have hr0 : r ≠ 0 := div_ne_zero hq hq'
  -- for every prime `p`: `r.num * a = b * r.den` with `a`, `b` prime to `p`
  have hloc (p : ℕ) (hp : p.Prime) :
      ∃ a b : ℤ, ¬(p : ℤ) ∣ a ∧ ¬(p : ℤ) ∣ b ∧ r.num * a = b * r.den := by
    obtain ⟨a, b, ha, hb, hab⟩ := h p hp
    refine ⟨a, b, ha, hb, ?_⟩
    have ha0 : (a : ℚ) ≠ 0 := by
      rintro h0
      apply ha
      have : a = 0 := by exact_mod_cast h0
      rw [this]
      exact dvd_zero _
    have h1 : r = b / a := by
      rw [hr, div_eq_div_iff hq' ha0]
      linarith
    have h2 : (r.num : ℚ) / r.den = b / a := by rw [Rat.num_div_den, h1]
    have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [div_eq_div_iff hden ha0] at h2
    exact_mod_cast h2
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hden : r.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨a, b, ha, -, hab⟩ := hloc p hp
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h1 : (p : ℤ) ∣ r.num * a := by
      rw [hab]
      exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpd) b
    have h2 : (p : ℤ) ∣ r.num := (hpi.dvd_or_dvd h1).resolve_right ha
    have h3 : p ∣ r.num.natAbs := Int.natCast_dvd.mp h2
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h3 hpd)
  have hnum : r.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨a, b, -, hb, hab⟩ := hloc p hp
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h1 : (p : ℤ) ∣ b * r.den := by
      rw [← hab]
      exact Dvd.dvd.mul_right (Int.natCast_dvd.mpr hpd) a
    have h2 : (p : ℤ) ∣ (r.den : ℤ) := (hpi.dvd_or_dvd h1).resolve_left hb
    have h3 : p ∣ r.den := Int.natCast_dvd_natCast.mp h2
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpd h3)
  have habs : |r| = 1 := by
    have h1 : r = r.num := by
      conv_lhs => rw [← Rat.num_div_den r, hden]
      simp
    rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, hnum]
    simp
  have : |q| = |r| * |q'| := by
    rw [hr, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hq')]
  rw [this, habs, one_mul]

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K]

/-- The norm to `ℚ` of the image of `x ∈ E` under an embedding `τ : E → K` is a power of the norm
of `x`, with exponent `[K : ℚ] / [E : ℚ]`. -/
lemma norm_embedding_pow (τ : E →+* K) (x : E) :
    Algebra.norm ℚ (τ x) ^ finrank ℚ E = Algebra.norm ℚ x ^ finrank ℚ K := by
  let : Algebra E K := τ.toAlgebra
  have h1 : Algebra.norm ℚ (τ x) = Algebra.norm ℚ x ^ finrank E K := by
    have h := Algebra.norm_norm (R := ℚ) (S := E) (a := (algebraMap E K x))
    rw [Algebra.norm_algebraMap, map_pow] at h
    exact h.symm
  rw [h1, ← pow_mul, mul_comm, finrank_mul_finrank ℚ E K]

/-- The norm to `ℚ` of an integer of `K` that divides a rational integer `N` divides a power of
`N`: in particular it is an integer prime to every prime not dividing `N`. -/
lemma exists_int_norm_of_mul_eq (p : ℕ) (hp : p.Prime) {u v : 𝓞 K} {N : ℤ}
    (hN : ¬(p : ℤ) ∣ N) (huv : u * v = (N : 𝓞 K)) :
    ∃ a : ℤ, ¬(p : ℤ) ∣ a ∧ Algebra.norm ℚ (u : K) = a := by
  refine ⟨Algebra.norm ℤ u, fun hdvd ↦ hN ?_, (Algebra.coe_norm_int u).symm⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : Algebra.norm ℤ u * Algebra.norm ℤ v = N ^ finrank ℤ (𝓞 K) := by
    rw [← map_mul, huv, ← Algebra.norm_algebraMap (S := 𝓞 K) N]
    rfl
  have h2 : (p : ℤ) ∣ N ^ finrank ℤ (𝓞 K) := by
    rw [← h1]
    exact Dvd.dvd.mul_right hdvd _
  exact hpi.dvd_of_dvd_pow h2

/-- **The finite places of Theorem 2.2, as algebra.** -/
theorem abs_norm_eq_of_local_factorisations (τ τ' : E →+* K) {c c' : K} (hc : c ≠ 0)
    (hc' : c' ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ∃ (δ : E) (n n' N N' : ℤ) (u v u' v' : 𝓞 K),
      δ ≠ 0 ∧ ¬(p : ℤ) ∣ n ∧ ¬(p : ℤ) ∣ n' ∧ ¬(p : ℤ) ∣ N ∧ ¬(p : ℤ) ∣ N' ∧
      u * v = (N : 𝓞 K) ∧ u' * v' = (N' : 𝓞 K) ∧
      (n : K) * c = τ δ * u ∧ (n' : K) * c' = τ' δ * u') :
    |Algebra.norm ℚ c| = |Algebra.norm ℚ c'| := by
  have hE : finrank ℚ E ≠ 0 := finrank_pos.ne'
  -- it is enough to compare the `[E : ℚ]`-th powers
  have hpow : |Algebra.norm ℚ c| ^ finrank ℚ E = |Algebra.norm ℚ c'| ^ finrank ℚ E := by
    rw [← abs_pow, ← abs_pow]
    refine abs_eq_abs_of_local_ratios (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hc))
      (pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hc')) fun p hp ↦ ?_
    obtain ⟨δ, n, n', N, N', u, v, u', v', hδ, hn, hn', hN, hN', huv, huv', hcu, hcu'⟩ := h p hp
    obtain ⟨a, ha, hau⟩ := exists_int_norm_of_mul_eq p hp hN huv
    obtain ⟨a', ha', hau'⟩ := exists_int_norm_of_mul_eq p hp hN' huv'
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    -- norms of the two relations
    have h1 : (n : ℚ) ^ finrank ℚ K * Algebra.norm ℚ c = Algebra.norm ℚ (τ δ) * a := by
      have := congrArg (Algebra.norm ℚ) hcu
      rw [map_mul, map_mul, hau] at this
      rw [← this]
      congr 1
      have h := Algebra.norm_algebraMap (R := ℚ) (S := K) (n : ℚ)
      rw [← h]
      congr 1
      simp
    have h1' : (n' : ℚ) ^ finrank ℚ K * Algebra.norm ℚ c' = Algebra.norm ℚ (τ' δ) * a' := by
      have := congrArg (Algebra.norm ℚ) hcu'
      rw [map_mul, map_mul, hau'] at this
      rw [← this]
      congr 1
      have h := Algebra.norm_algebraMap (R := ℚ) (S := K) (n' : ℚ)
      rw [← h]
      congr 1
      simp
    have hτ : Algebra.norm ℚ (τ δ) ^ finrank ℚ E = Algebra.norm ℚ (τ' δ) ^ finrank ℚ E := by
      rw [norm_embedding_pow τ δ, norm_embedding_pow τ' δ]
    refine ⟨(n ^ finrank ℚ K * a') ^ finrank ℚ E, (n' ^ finrank ℚ K * a) ^ finrank ℚ E,
      fun hd ↦ ?_, fun hd ↦ ?_, ?_⟩
    · rcases hpi.dvd_or_dvd (hpi.dvd_of_dvd_pow hd) with h | h
      · exact hn (hpi.dvd_of_dvd_pow h)
      · exact ha' h
    · rcases hpi.dvd_or_dvd (hpi.dvd_of_dvd_pow hd) with h | h
      · exact hn' (hpi.dvd_of_dvd_pow h)
      · exact ha h
    · push_cast
      rw [← mul_pow, ← mul_pow]
      have e1 : (n : ℚ) ^ finrank ℚ K * a' * Algebra.norm ℚ c =
          Algebra.norm ℚ (τ δ) * a * a' := by
        rw [mul_right_comm, h1]
      have e2 : (n' : ℚ) ^ finrank ℚ K * a * Algebra.norm ℚ c' =
          Algebra.norm ℚ (τ' δ) * a' * a := by
        rw [mul_right_comm, h1']
      rw [e1, e2, mul_pow, mul_pow, mul_pow, mul_pow, hτ]
      ring
  exact (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hE).mp hpow

end New.Arakelov
