import New.BrumerStark.HilbertHeckeLevelOperators
import New.BrumerStark.HeckeCoefficientIdeals
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Hecke eigensystems of level `n`: the coefficientwise equations

A coefficient system `(c, c₀)` of level `n` (Fourier coefficients indexed by the integral ideals,
constant terms by the charts) is a Hecke eigensystem with eigenvalues `lam` when
(`IsHeckeEigensystem n μ lam c c₀`)

* `c(q 𝔪) + μ(q) c(𝔪 q⁻¹) = lam(q) c(𝔪)` and `c₀(q⁻¹ 𝔞) + μ(q) c₀(q 𝔞) = lam(q) c₀(𝔞)` at the
  primes `q` not dividing `n` (the second term only for `q ∣ 𝔪`);
* `c(q 𝔪) = lam(q) c(𝔪)` and `c₀(q⁻¹ 𝔞) = lam(q) c₀(𝔞)` at the primes `q` dividing `n`
  (`lam(q)` is then the `U_q`-eigenvalue).

For a form of weight `k` and nebentypus `ψ`, `μ(q) = ψ(q) N(q)^(k-1)`. These are the equations
"`T_q f = lam(q) f`, `U_q f = lam(q) f`" read on the expansion (Dasgupta–Kakde (97)):

* `IsLevelForm.heckeT_of_eigensystem`, `IsLevelForm.heckeU_of_eigensystem`: for a form `Φ` with
  such a coefficient system, `T_q Φ` (resp. `U_q Φ`) is a form with the coefficient system
  `lam(q) (c, c₀)`, the one of `lam(q) Φ`.
* `IsHeckeEigensystem.exists_hecke_eq`: the restriction `m ↦ c(m)` to the nonzero integral ideals
  is an eigenvector of every `T_m` of `HeckeCoefficientAlgebra` with an eigenvalue `a`, and
  `c(m) = a c(O)`. So an eigensystem with `c(O) = 1` has `c(m)` = the eigenvalue of `T_m`
  (`IsHeckeEigensystem.hecke_eq_of_normalized`), and one with `c(O) = 0` has no nonconstant
  coefficient.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The coefficientwise Hecke equations of level `n` with eigenvalues `lam`. -/
structure IsHeckeEigensystem (n : Ideal O) (μ lam : Ideal O → ℂ)
    (c c₀ : FractionalIdeal O⁰ K → ℂ) : Prop where
  good : ∀ q : Ideal O, q.IsMaximal → q ≠ ⊥ → q ⊔ n = ⊤ → ∀ 𝔪 : FractionalIdeal O⁰ K, 𝔪 ≤ 1 →
    c ((q : FractionalIdeal O⁰ K) * 𝔪) +
        μ q * (if 𝔪 ≤ (q : FractionalIdeal O⁰ K) then
          c (𝔪 * (q : FractionalIdeal O⁰ K)⁻¹) else 0) = lam q * c 𝔪
  good_const : ∀ q : Ideal O, q.IsMaximal → q ≠ ⊥ → q ⊔ n = ⊤ → ∀ 𝔞 : FractionalIdeal O⁰ K,
    c₀ ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) + μ q * c₀ ((q : FractionalIdeal O⁰ K) * 𝔞) =
      lam q * c₀ 𝔞
  bad : ∀ q : Ideal O, q.IsMaximal → q ≠ ⊥ → n ≤ q → ∀ 𝔪 : FractionalIdeal O⁰ K, 𝔪 ≤ 1 →
    c ((q : FractionalIdeal O⁰ K) * 𝔪) = lam q * c 𝔪
  bad_const : ∀ q : Ideal O, q.IsMaximal → q ≠ ⊥ → n ≤ q → ∀ 𝔞 : FractionalIdeal O⁰ K,
    c₀ ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) = lam q * c₀ 𝔞

section Forms

variable {ι : Type*} (emb : ι → K →+* ℝ) [Fintype ι]

/-- The standard expansion only reads the coefficient system at the integral ideals. -/
theorem stdCoeff_congr {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    {c c' c₀ c₀' : FractionalIdeal O⁰ K → ℂ} {𝔞 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0)
    (hc : ∀ 𝔪 : FractionalIdeal O⁰ K, 𝔪 ≤ 1 → c 𝔪 = c' 𝔪) (hc₀ : c₀ 𝔞 = c₀' 𝔞) (ξ : K) :
    stdCoeff emb D c c₀ 𝔞 ξ = stdCoeff emb D c' c₀' 𝔞 ξ := by
  by_cases h0 : ξ = 0
  · rw [h0, stdCoeff_zero, stdCoeff_zero, hc₀]
  · by_cases h1 : ξ ∈ D * 𝔞 ∧ ∀ i, 0 < emb i ξ
    · rw [stdCoeff_of_mem emb D c c₀ 𝔞 h0 h1, stdCoeff_of_mem emb D c' c₀' 𝔞 h0 h1]
      refine hc _ ?_
      have h2 := mul_le_mul_left ((spanSingleton_le_iff_mem (S := O⁰)).2 h1.1) (D * 𝔞)⁻¹
      rwa [mul_inv_cancel₀ (mul_ne_zero hD h𝔞)] at h2
    · rw [stdCoeff_of_not emb D c c₀ 𝔞 h0 h1, stdCoeff_of_not emb D c' c₀' 𝔞 h0 h1]

/-- A form keeps being a form when its coefficient system is changed outside the integral
ideals. -/
theorem IsLevelForm.congr_coeff {n : Ideal O} {D : FractionalIdeal O⁰ K} (hD : D ≠ 0) {k : ℤ}
    {χ : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c' c₀ c₀' : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀)
    (hc : ∀ 𝔪 : FractionalIdeal O⁰ K, 𝔪 ≤ 1 → c 𝔪 = c' 𝔪) (hc₀ : ∀ 𝔞, c₀ 𝔞 = c₀' 𝔞) :
    IsLevelForm emb n D k χ Φ c' c₀' :=
  ⟨h.congr, h.homog, h.ideal_homog, fun 𝔞 h𝔞 ↦
    (h.expansion 𝔞 h𝔞).congr_coeff fun ξ ↦ stdCoeff_congr emb hD h𝔞 hc (hc₀ 𝔞) ξ⟩

variable [Nonempty ι]

/-- For a form whose coefficient system is a Hecke eigensystem, `T_q Φ` has the coefficient system
of `lam(q) Φ`, at the primes `q` not dividing the level. -/
theorem IsLevelForm.heckeT_of_eigensystem {n : Ideal O} {D : FractionalIdeal O⁰ K} {k : ℤ}
    {χ lam : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀)
    (he : IsHeckeEigensystem n (fun q ↦ χ q * ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹) lam c c₀)
    (q : Ideal O) [hqm : q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥) (hqn : q ⊔ n = ⊤)
    (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n) :
    IsLevelForm emb n D k χ (New.BrumerStark.heckeT emb ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ q Φ)
      (fun 𝔪 ↦ lam q * c 𝔪) (fun 𝔞 ↦ lam q * c₀ 𝔞) :=
  (h.heckeT emb q hq hqn hD hdual).congr_coeff emb hD
    (fun 𝔪 h𝔪 ↦ he.good q hqm hq hqn 𝔪 h𝔪) (fun 𝔞 ↦ he.good_const q hqm hq hqn 𝔞)

/-- For a form whose coefficient system is a Hecke eigensystem, `U_q Φ` has the coefficient system
of `lam(q) Φ`, at the primes `q` dividing the level. -/
theorem IsLevelForm.heckeU_of_eigensystem {n : Ideal O} {D : FractionalIdeal O⁰ K} {k : ℤ}
    {χ μ lam : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀)
    (he : IsHeckeEigensystem n μ lam c c₀)
    (q : Ideal O) [hqm : q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥) (hnq : n ≤ q) (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n) :
    IsLevelForm emb n D k χ (New.BrumerStark.heckeU emb ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ q Φ)
      (fun 𝔪 ↦ lam q * c 𝔪) (fun 𝔞 ↦ lam q * c₀ 𝔞) :=
  (h.heckeU emb q hq hnq hD hdual).congr_coeff emb hD
    (fun 𝔪 h𝔪 ↦ he.bad q hqm hq hnq 𝔪 h𝔪) (fun 𝔞 ↦ he.bad_const q hqm hq hnq 𝔞)

end Forms

section Algebra

open HeckeCoeff

/-- The coefficient operator of `T_q` on the coefficients indexed by fractional ideals is, at the
nonzero integral ideals, the operator `heckePrime` of `HeckeCoefficientAlgebra`. -/
theorem heckePrime_restrict (w : (Ideal O)⁰ →* ℂ) (q 𝔪 : (Ideal O)⁰)
    (c : FractionalIdeal O⁰ K → ℂ) :
    heckePrime w q (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) 𝔪 =
      c (((q : Ideal O) : FractionalIdeal O⁰ K) * ((𝔪 : Ideal O) : FractionalIdeal O⁰ K)) +
        w q * (if ((𝔪 : Ideal O) : FractionalIdeal O⁰ K) ≤ ((q : Ideal O) : FractionalIdeal O⁰ K)
          then c (((𝔪 : Ideal O) : FractionalIdeal O⁰ K) *
            ((q : Ideal O) : FractionalIdeal O⁰ K)⁻¹) else 0) := by
  have h𝔮 : ((q : Ideal O) : FractionalIdeal O⁰ K) ≠ 0 :=
    coeIdeal_ne_zero.2 (nonZeroDivisors.coe_ne_zero q)
  show c (((q * 𝔪 : (Ideal O)⁰) : Ideal O) : FractionalIdeal O⁰ K) +
      back w q (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) 𝔪 = _
  have e0 : (((q * 𝔪 : (Ideal O)⁰) : Ideal O) : FractionalIdeal O⁰ K) =
      ((q : Ideal O) : FractionalIdeal O⁰ K) * ((𝔪 : Ideal O) : FractionalIdeal O⁰ K) := by
    rw [Submonoid.coe_mul, coeIdeal_mul]
  rw [e0]
  congr 1
  by_cases h : q ∣ 𝔪
  · obtain ⟨t, rfl⟩ := h
    have hle : (((q * t : (Ideal O)⁰) : Ideal O) : FractionalIdeal O⁰ K) ≤
        ((q : Ideal O) : FractionalIdeal O⁰ K) := by
      rw [Submonoid.coe_mul, coeIdeal_mul]
      have h1 := mul_le_mul_right (coeIdeal_le_one (I := (t : Ideal O)) (S := O⁰) (P := K))
        ((q : Ideal O) : FractionalIdeal O⁰ K)
      rwa [mul_one] at h1
    have e1 : (((q * t : (Ideal O)⁰) : Ideal O) : FractionalIdeal O⁰ K) *
        ((q : Ideal O) : FractionalIdeal O⁰ K)⁻¹ = ((t : Ideal O) : FractionalIdeal O⁰ K) := by
      rw [Submonoid.coe_mul, coeIdeal_mul, mul_comm, inv_mul_cancel_left₀ h𝔮]
    rw [back_apply_mul, ite_eq_left_of_eq_true _ _ (eq_true hle), e1]
    rfl
  · have hle : ¬((𝔪 : Ideal O) : FractionalIdeal O⁰ K) ≤
        ((q : Ideal O) : FractionalIdeal O⁰ K) := by
      intro h1
      exact h (coe_dvd_coe.1 (Ideal.dvd_iff_le.2 ((coeIdeal_le_coeIdeal K).1 h1)))
    rw [back_apply_of_not_dvd w h, ite_eq_right_of_eq_false _ _ (eq_false hle), mul_zero]

/-- The nonconstant coefficients of a Hecke eigensystem, restricted to the nonzero integral
ideals, are an eigenvector of every Hecke operator `T_m`, and `c(m)` is the eigenvalue times
`c(O)`. The weight `w` is `μ` at the primes not dividing the level and `0` at those dividing
it. -/
theorem IsHeckeEigensystem.exists_hecke_eq {n : Ideal O} {μ lam : Ideal O → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (he : IsHeckeEigensystem n μ lam c c₀)
    (w : (Ideal O)⁰ →* ℂ)
    (hw_good : ∀ q : (Ideal O)⁰, Prime (q : Ideal O) → (q : Ideal O) ⊔ n = ⊤ → w q = μ q)
    (hw_bad : ∀ q : (Ideal O)⁰, Prime (q : Ideal O) → n ≤ (q : Ideal O) → w q = 0)
    (m : (Ideal O)⁰) :
    ∃ a : ℂ, hecke w m (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) =
        a • (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) ∧
      c ((m : Ideal O) : FractionalIdeal O⁰ K) = a * c 1 := by
  have hprime : ∀ q : (Ideal O)⁰, Prime (q : Ideal O) → ∃ a : ℂ,
      heckePrime w q (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) =
        a • (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) := by
    intro q hq
    have hq0 : (q : Ideal O) ≠ ⊥ := nonZeroDivisors.coe_ne_zero q
    have hqm : (q : Ideal O).IsMaximal :=
      (Ideal.prime_iff_isPrime hq0).1 hq |>.isMaximal hq0
    refine ⟨lam q, funext fun 𝔪 ↦ ?_⟩
    rw [heckePrime_restrict]
    have hint : ((𝔪 : Ideal O) : FractionalIdeal O⁰ K) ≤ 1 := coeIdeal_le_one
    by_cases hn : n ≤ (q : Ideal O)
    · rw [hw_bad q hq hn, zero_mul, add_zero]
      exact he.bad q hqm hq0 hn _ hint
    · have hqn : (q : Ideal O) ⊔ n = ⊤ := by
        by_contra hcon
        have h1 : (q : Ideal O) ⊔ n = (q : Ideal O) := hqm.eq_of_le hcon le_sup_left |>.symm
        exact hn (h1 ▸ le_sup_right)
      rw [hw_good q hq hqn]
      exact he.good q hqm hq0 hqn _ hint
  obtain ⟨a, ha⟩ := exists_eigenvalue_of_mem_heckeAlgebra w _ hprime
    (hecke_mem_heckeAlgebra (V := ℂ) w m)
  refine ⟨a, ha, ?_⟩
  have h1 := congrFun ha 1
  rw [hecke_apply_one] at h1
  have e1 : (((1 : (Ideal O)⁰) : Ideal O) : FractionalIdeal O⁰ K) = 1 := by
    rw [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top]
  rw [h1]
  show a * c (((1 : (Ideal O)⁰) : Ideal O) : FractionalIdeal O⁰ K) = a * c 1
  rw [e1]

/-- In a normalised Hecke eigensystem (`c(O) = 1`) the coefficient `c(m)` is the eigenvalue of
`T_m`. -/
theorem IsHeckeEigensystem.hecke_eq_of_normalized {n : Ideal O} {μ lam : Ideal O → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (he : IsHeckeEigensystem n μ lam c c₀)
    (w : (Ideal O)⁰ →* ℂ)
    (hw_good : ∀ q : (Ideal O)⁰, Prime (q : Ideal O) → (q : Ideal O) ⊔ n = ⊤ → w q = μ q)
    (hw_bad : ∀ q : (Ideal O)⁰, Prime (q : Ideal O) → n ≤ (q : Ideal O) → w q = 0)
    (h1 : c 1 = 1) (m : (Ideal O)⁰) :
    hecke w m (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) =
      c ((m : Ideal O) : FractionalIdeal O⁰ K) •
        (fun x : (Ideal O)⁰ ↦ c ((x : Ideal O) : FractionalIdeal O⁰ K)) := by
  obtain ⟨a, ha, hc⟩ := he.exists_hecke_eq w hw_good hw_bad m
  rw [h1, mul_one] at hc
  rw [hc]
  exact ha

end Algebra

end New.BrumerStark
