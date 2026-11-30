import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Elements of `J I⁻¹` of index prime to `p`

Let `I`, `J` be nonzero fractional ideals of a number field `E`, `α ≠ 0` with `α I ⊆ J`, and `p` a
prime number. Then there are `β ≠ 0` with `β I ⊆ J`, a positive integer `N` prime to `p` with
`(N β⁻¹) J ⊆ I`, and `δ ∈ 𝓞 E` with `N α = δ β` and

`N · |N_{E/ℚ} δ| = N ^ [E : ℚ] · 𝔑(α I J⁻¹)`  (`exists_primeToP_elements`).

`N` is the absolute norm of the integral ideal `β I J⁻¹`, i.e. the index `[J : β I]`.
These are the numbers in `New.Arakelov.HasPrimeToPFactorisation`: for CM abelian schemes with
period lattices `Φ(I)`, `Φ(J)`, multiplication by `β` is an isogeny of degree `N` prime to `p`,
multiplication by `N β⁻¹` its quasi-inverse, and `N · (multiplication by α) = δ ∘ β`.
-/

open NumberField Module FractionalIdeal
open scoped nonZeroDivisors

namespace New.Arakelov

variable {E : Type*} [Field E] [NumberField E]

/-- An ideal of `𝓞 E` coprime to `p` has absolute norm prime to `p`. -/
lemma not_dvd_absNorm_of_sup_eq_top {p : ℕ} (hp : p.Prime) {𝔟 : Ideal (𝓞 E)}
    (h : Ideal.span {(p : 𝓞 E)} ⊔ 𝔟 = ⊤) (h0 : 𝔟 ≠ ⊥) : ¬p ∣ Ideal.absNorm 𝔟 := by
  have h1 : (1 : 𝓞 E) ∈ Ideal.span {(p : 𝓞 E)} ⊔ 𝔟 := by rw [h]; trivial
  obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.mp h1
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have key (t : 𝓞 E) (ht : (p : 𝓞 E) * t ∈ 𝔟) : t ∈ 𝔟 := by
    have : t = x * ((p : 𝓞 E) * t) + t * y := by
      calc t = t * 1 := (mul_one t).symm
        _ = t * (x * (p : 𝓞 E) + y) := by rw [hay]
        _ = x * ((p : 𝓞 E) * t) + t * y := by ring
    rw [this]
    exact 𝔟.add_mem (𝔟.mul_mem_left _ ht) (𝔟.mul_mem_left _ hy)
  have hN0 : Ideal.absNorm 𝔟 ≠ 0 := fun h' ↦ h0 (Ideal.absNorm_eq_zero_iff.mp h')
  obtain ⟨e, m, hm, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p hp.ne_one
  have hmem : ∀ e : ℕ, (((p ^ e * m : ℕ) : 𝓞 E)) ∈ 𝔟 → ((m : ℕ) : 𝓞 E) ∈ 𝔟 := by
    intro e
    induction e with
    | zero => intro h'; simpa using h'
    | succ e ih =>
      intro h'
      apply ih
      apply key
      have : (p : 𝓞 E) * ((p ^ e * m : ℕ) : 𝓞 E) = ((p ^ (e + 1) * m : ℕ) : 𝓞 E) := by
        push_cast
        ring
      rw [this]
      exact h'
  have hmm : ((m : ℕ) : 𝓞 E) ∈ 𝔟 := hmem e (hN ▸ Ideal.absNorm_mem 𝔟)
  have hle : Ideal.span {((m : ℕ) : 𝓞 E)} ≤ 𝔟 := (Ideal.span_singleton_le_iff_mem _).mpr hmm
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  have hnorm : Algebra.norm ℤ ((m : ℕ) : 𝓞 E) = (m : ℤ) ^ finrank ℤ (𝓞 E) := by
    have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (m : ℤ)
    rw [← this]
    congr 1
    simp
  rw [hnorm, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
  intro hpN
  exact hm (hp.dvd_of_dvd_pow (hpN.trans hdvd))

/-- **Elements of `J I⁻¹` of index prime to `p`.** -/
theorem exists_primeToP_elements (I J : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≠ 0) (hJ : J ≠ 0)
    {α : E} (hα : α ≠ 0) (hαIJ : spanSingleton (𝓞 E)⁰ α * I ≤ J) {p : ℕ} (hp : p.Prime) :
    ∃ (β : E) (N : ℕ) (δ : 𝓞 E), β ≠ 0 ∧ N ≠ 0 ∧ ¬p ∣ N ∧ δ ≠ 0 ∧
      spanSingleton (𝓞 E)⁰ β * I ≤ J ∧
      spanSingleton (𝓞 E)⁰ ((N : E) * β⁻¹) * J ≤ I ∧
      (N : E) * α = δ * β ∧
      (N : ℚ) * |Algebra.norm ℚ (δ : E)| =
        (N : ℚ) ^ finrank ℚ E * absNorm (spanSingleton (𝓞 E)⁰ α * I * J⁻¹) := by
  -- `𝔠 = J I⁻¹`
  set 𝔠 : FractionalIdeal (𝓞 E)⁰ E := J * I⁻¹ with h𝔠
  have h𝔠0 : 𝔠 ≠ 0 := mul_ne_zero hJ (inv_ne_zero hI)
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp0 : spanSingleton (𝓞 E)⁰ (p : E) ≠ 0 := by
    rw [Ne, spanSingleton_eq_zero_iff]
    exact hpE
  have hple : spanSingleton (𝓞 E)⁰ (p : E) ≤ 1 := by
    rw [spanSingleton_le_iff_mem, mem_one_iff]
    exact ⟨(p : 𝓞 E), by simp⟩
  have hp𝔠 : spanSingleton (𝓞 E)⁰ (p : E) * 𝔠 ≤ 𝔠 := by
    calc spanSingleton (𝓞 E)⁰ (p : E) * 𝔠 ≤ 1 * 𝔠 := by gcongr
      _ = 𝔠 := one_mul 𝔠
  obtain ⟨β, hβ⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq hp𝔠 (mul_ne_zero hp0 h𝔠0)
    (one_ne_zero (α := FractionalIdeal (𝓞 E)⁰ E))
  rw [mul_one] at hβ
  -- `𝔟 = β 𝔠⁻¹` is integral and coprime to `p`
  set 𝔟 : FractionalIdeal (𝓞 E)⁰ E := spanSingleton (𝓞 E)⁰ β * 𝔠⁻¹ with h𝔟
  have hcop : spanSingleton (𝓞 E)⁰ (p : E) + 𝔟 = 1 := by
    have := congrArg (· * 𝔠⁻¹) hβ
    simp only [add_mul] at this
    rw [mul_assoc, mul_inv_cancel₀ h𝔠0, mul_one] at this
    exact this
  have hβ𝔠 : spanSingleton (𝓞 E)⁰ β ≤ 𝔠 := by
    rw [← hβ, ← sup_eq_add]
    exact le_sup_right
  have h𝔟le : 𝔟 ≤ 1 := by
    rw [← hcop, ← sup_eq_add]
    exact le_sup_right
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [h𝔟, map_zero, zero_mul, add_zero] at hcop
    have h1 := congrArg absNorm hcop
    rw [absNorm_span_singleton, absNorm_one] at h1
    have h2 : Algebra.norm ℚ (p : E) = (p : ℚ) ^ finrank ℚ E := by
      have := Algebra.norm_algebraMap (R := ℚ) (S := E) (p : ℚ)
      rw [← this]
      congr 1
      simp
    rw [h2, abs_pow, Nat.abs_cast] at h1
    have h3 : (1 : ℚ) < (p : ℚ) ^ finrank ℚ E :=
      one_lt_pow₀ (by exact_mod_cast hp.one_lt) finrank_pos.ne'
    linarith
  have hβs : spanSingleton (𝓞 E)⁰ β ≠ 0 := by
    rw [Ne, spanSingleton_eq_zero_iff]
    exact hβ0
  have h𝔟0 : 𝔟 ≠ 0 := mul_ne_zero hβs (inv_ne_zero h𝔠0)
  obtain ⟨𝔟₀, h𝔟₀⟩ := le_one_iff_exists_coeIdeal.mp h𝔟le
  have h𝔟₀0 : 𝔟₀ ≠ ⊥ := by
    rintro rfl
    apply h𝔟0
    rw [← h𝔟₀]
    simp
  have hsup : Ideal.span {(p : 𝓞 E)} ⊔ 𝔟₀ = ⊤ := by
    apply coeIdeal_injective (K := E)
    change ((Ideal.span {(p : 𝓞 E)} ⊔ 𝔟₀ : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      ((⊤ : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E)
    rw [coeIdeal_sup, coeIdeal_top, h𝔟₀, coeIdeal_span_singleton, ← hcop]
    congr 2
  set N : ℕ := Ideal.absNorm 𝔟₀ with hN
  have hN0 : N ≠ 0 := fun h' ↦ h𝔟₀0 (Ideal.absNorm_eq_zero_iff.mp h')
  have hpN : ¬p ∣ N := not_dvd_absNorm_of_sup_eq_top hp hsup h𝔟₀0
  have hNE : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  -- `N ∈ 𝔟`
  have hN𝔟 : spanSingleton (𝓞 E)⁰ (N : E) ≤ 𝔟 := by
    rw [spanSingleton_le_iff_mem, ← h𝔟₀, mem_coeIdeal]
    exact ⟨(N : 𝓞 E), Ideal.absNorm_mem 𝔟₀, by simp⟩
  -- `α ∈ 𝔠`
  have hα𝔠 : spanSingleton (𝓞 E)⁰ α ≤ 𝔠 := by
    calc spanSingleton (𝓞 E)⁰ α = spanSingleton (𝓞 E)⁰ α * I * I⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hI, mul_one]
      _ ≤ J * I⁻¹ := by gcongr
  -- `δ = N α β⁻¹` is an integer
  have hδle : spanSingleton (𝓞 E)⁰ ((N : E) * α * β⁻¹) ≤ 1 := by
    calc spanSingleton (𝓞 E)⁰ ((N : E) * α * β⁻¹)
        = spanSingleton (𝓞 E)⁰ (N : E) * (spanSingleton (𝓞 E)⁰ α *
            (spanSingleton (𝓞 E)⁰ β)⁻¹) := by
          rw [spanSingleton_inv, ← map_mul (spanSingleton (𝓞 E)⁰),
            ← map_mul (spanSingleton (𝓞 E)⁰), mul_assoc]
      _ ≤ 𝔟 * (𝔠 * (spanSingleton (𝓞 E)⁰ β)⁻¹) := by gcongr
      _ = 1 := by
          rw [h𝔟, mul_comm (spanSingleton (𝓞 E)⁰ β) 𝔠⁻¹, mul_assoc, ← mul_assoc _ 𝔠,
            mul_comm (spanSingleton (𝓞 E)⁰ β) 𝔠, mul_assoc 𝔠, mul_inv_cancel₀ hβs, mul_one,
            inv_mul_cancel₀ h𝔠0]
  obtain ⟨δ, hδ⟩ := (mem_one_iff _).mp ((spanSingleton_le_iff_mem).mp hδle)
  have hδβ : (N : E) * α = δ * β := by
    change (N : E) * α = algebraMap (𝓞 E) E δ * β
    rw [hδ, mul_assoc, mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    have : (N : E) * α = 0 := by rw [hδβ]; simp
    exact (mul_ne_zero hNE hα) this
  refine ⟨β, N, δ, hβ0, hN0, hpN, hδ0, ?_, ?_, hδβ, ?_⟩
  · -- `β I ⊆ J`
    calc spanSingleton (𝓞 E)⁰ β * I ≤ 𝔠 * I := by gcongr
      _ = J := by rw [h𝔠, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  · -- `(N β⁻¹) J ⊆ I`
    calc spanSingleton (𝓞 E)⁰ ((N : E) * β⁻¹) * J
        = spanSingleton (𝓞 E)⁰ (N : E) * ((spanSingleton (𝓞 E)⁰ β)⁻¹ * J) := by
          rw [spanSingleton_inv, ← mul_assoc, ← map_mul (spanSingleton (𝓞 E)⁰)]
      _ ≤ 𝔟 * ((spanSingleton (𝓞 E)⁰ β)⁻¹ * J) := by gcongr
      _ = I := by
          rw [h𝔟, h𝔠, mul_inv, inv_inv, mul_comm J⁻¹ I]
          calc spanSingleton (𝓞 E)⁰ β * (I * J⁻¹) * ((spanSingleton (𝓞 E)⁰ β)⁻¹ * J)
              = (spanSingleton (𝓞 E)⁰ β * (spanSingleton (𝓞 E)⁰ β)⁻¹) * (I * (J⁻¹ * J)) := by
                ring
            _ = I := by rw [mul_inv_cancel₀ hβs, inv_mul_cancel₀ hJ, mul_one, one_mul]
  · -- the norm of `δ`
    have h1 : absNorm 𝔟 = (N : ℚ) := by rw [← h𝔟₀, coeIdeal_absNorm]
    have h2 : absNorm 𝔟 = |Algebra.norm ℚ β| * (absNorm 𝔠)⁻¹ := by
      rw [h𝔟, map_mul, absNorm_span_singleton, map_inv₀]
    have h3 : absNorm (spanSingleton (𝓞 E)⁰ α * I * J⁻¹) =
        |Algebra.norm ℚ α| * (absNorm 𝔠)⁻¹ := by
      have : spanSingleton (𝓞 E)⁰ α * I * J⁻¹ = spanSingleton (𝓞 E)⁰ α * 𝔠⁻¹ := by
        rw [h𝔠, mul_inv, inv_inv, mul_assoc, mul_comm J⁻¹ I]
      rw [this, map_mul, absNorm_span_singleton, map_inv₀]
    have h4 : |Algebra.norm ℚ ((N : E) * α)| = |Algebra.norm ℚ (δ : E)| * |Algebra.norm ℚ β| := by
      rw [hδβ, map_mul, abs_mul]
    have h5 : Algebra.norm ℚ (N : E) = (N : ℚ) ^ finrank ℚ E := by
      have := Algebra.norm_algebraMap (R := ℚ) (S := E) (N : ℚ)
      rw [← this]
      congr 1
      simp
    rw [map_mul, abs_mul, h5, abs_pow, Nat.abs_cast] at h4
    have hc0 : absNorm 𝔠 ≠ 0 := by
      rw [Ne, absNorm_eq_zero_iff]
      exact h𝔠0
    have hβn : |Algebra.norm ℚ β| ≠ 0 := abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hβ0)
    rw [h3]
    have h6 : (N : ℚ) * absNorm 𝔠 = |Algebra.norm ℚ β| := by
      rw [← h1, h2, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    -- N * |Nδ| = N^d * |Nα| / absNorm 𝔠, using N * absNorm 𝔠 = |Nβ|
    have h7 : (N : ℚ) * |Algebra.norm ℚ (δ : E)| * absNorm 𝔠 =
        (N : ℚ) ^ finrank ℚ E * |Algebra.norm ℚ α| := by
      calc (N : ℚ) * |Algebra.norm ℚ (δ : E)| * absNorm 𝔠
          = |Algebra.norm ℚ (δ : E)| * ((N : ℚ) * absNorm 𝔠) := by ring
        _ = |Algebra.norm ℚ (δ : E)| * |Algebra.norm ℚ β| := by rw [h6]
        _ = (N : ℚ) ^ finrank ℚ E * |Algebra.norm ℚ α| := h4.symm
    field_simp
    linarith [h7]

end New.Arakelov
