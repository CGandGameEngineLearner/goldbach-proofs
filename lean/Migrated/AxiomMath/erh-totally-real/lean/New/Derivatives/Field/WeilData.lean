import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.General.LinearAlgebra.PolarDecomposition
import Lib.General.NumberTheory.TotallyRealBase
import New.Derivatives.Field.PrimeDecomposition

/-!
# Weil data of the intrinsic CM tower `E_s = F(ζ_{q₁})` and the number `s₀`

Let `k` be a totally real number field, `F = P.F = k(√−δ)` the intrinsic CM host of `P : Parameters k`,
and `E = P.E s = F(ζ_{q₁})`. This file constructs the unconditional Weil data
`New.Parameters.instWeilDataE` for every totally real `k`, with:

* `WeilData.j = P.j₀ = -1 / r_E`, satisfying `Φ v (WeilData.j) = i / √(ς_v(δ))` per place;
* `New.Parameters.α`: the finite idele supported on places `w` dividing `P.betaFInE s` and
  `P.offHostDifferent s = (differentIdeal ℤ (𝓞 k))_E * differentIdeal (𝓞 F) (𝓞 E)`, satisfying
  `α⁻¹ ∈ Ô`, `(q₁ * |d_k|) * α ∈ Ô`, and `v_w(j · α · ᾱ) = exp (mult_w (differentIdeal ℤ (𝓞 E)))`;
* `New.Parameters.vacuumRoot`: `s₀ = (chiFin α)⁻¹ ^ (1 / f)`, satisfying for every `σ : ℂ →+* ℂ`
  the exact norm formula `‖σ s₀‖ ^ 2 = rootDiscr E / d ^ (1 / (2 [k : ℚ]))` (specialising to
  `rootDiscr E / √d` at `k = ℚ`).
-/

noncomputable section

section WeilDataOfE

open Ideal NumberField RingOfIntegers Polynomial IsDedekindDomain.HeightOneSpectrum NeZero Nat

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ}

/-! ### Off-host different `differentIdeal ℤ (𝓞 E) / span {r_E}` and the idele `α` -/

/-- The complementary factor `(differentIdeal ℤ (𝓞 k))_E * differentIdeal (𝓞 F) (𝓞 E)` of
`differentIdeal ℤ (𝓞 E) = span {r_E} * offHostDifferent`. -/
def offHostDifferent (P : Parameters k) (s : ℕ) : Ideal (𝓞 (P.E s)) :=
  (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) *
    differentIdeal (𝓞 P.F) (𝓞 (P.E s))

lemma offHostDifferent_ne_bot : P.offHostDifferent s ≠ ⊥ := by
  rw [offHostDifferent]
  refine mul_ne_zero ?_ differentIdeal_ne_bot
  intro h_bot
  have h_mem : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) ∈
      (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) := by
    have h_k : ((NumberField.discr k).natAbs : 𝓞 k) ∈ differentIdeal ℤ (𝓞 k) := by
      have h_norm : (differentIdeal ℤ (𝓞 k)).absNorm = (NumberField.discr k).natAbs :=
        NumberField.absNorm_differentIdeal k (𝓞 k)
      rw [← h_norm, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, Ideal.absNorm_apply,
        Submodule.cardQuot_apply, ← nsmul_one]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard _)
    simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 k) (𝓞 (P.E s))) h_k
  rw [Ideal.zero_eq_bot] at h_bot
  rw [h_bot, Ideal.mem_bot] at h_mem
  exact (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)) (Nat.cast_eq_zero.1 h_mem)

lemma differentIdeal_eq_span_rEInt_mul_offHostDifferent :
    differentIdeal ℤ (𝓞 (P.E s)) = span {P.rEInt s} * P.offHostDifferent s := by
  rw [offHostDifferent, differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.F) (𝓞 (P.E s)),
    differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 k) (𝓞 P.F),
    Ideal.map_mul, Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 k) (𝓞 P.F) (𝓞 (P.E s)),
    P.map_differentIdeal_F_eq_span_rEInt]
  ring

lemma rEInt_ne_zero : P.rEInt s ≠ 0 := by
  intro h0
  have h1 := coe_rEInt (P := P) (s := s)
  rw [h0] at h1
  exact P.rF_ne_zero ((algebraMap P.F (P.E s)).injective (by simpa [rE] using h1.symm))

/-- `|d_k| * P.q₁ s` lies in `P.offHostDifferent s`. -/
lemma natAbs_discr_mul_q₁_mem_offHostDifferent :
    ((NumberField.discr k).natAbs * P.q₁ s : 𝓞 (P.E s)) ∈ P.offHostDifferent s := by
  have h_mem : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
      (P.relDifferentGen s * P.rEInt s) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
    have h_u := star_differentGenPhase_mul_self (P := P) (s := s)
    have h_eq : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
        (P.relDifferentGen s * P.rEInt s) =
        star (P.differentGenPhase s) *
          (((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s) := by
      rw [deltaE_def]
      calc ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * (P.relDifferentGen s * P.rEInt s)
          = 1 * (((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
              (P.relDifferentGen s * P.rEInt s)) := (one_mul _).symm
        _ = (star (P.differentGenPhase s) * P.differentGenPhase s) *
              (((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
                (P.relDifferentGen s * P.rEInt s)) := by rw [h_u]
        _ = _ := by ring
    rw [h_eq]
    exact Ideal.mul_mem_left _ _ natAbs_discr_mul_deltaE_mem_differentIdeal
  have h_span_le : span {P.rEInt s} *
      span {((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.relDifferentGen s} ≤
      span {P.rEInt s} * P.offHostDifferent s := by
    rw [span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      ← differentIdeal_eq_span_rEInt_mul_offHostDifferent]
    have h_eq : P.rEInt s * (((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.relDifferentGen s) =
        ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * (P.relDifferentGen s * P.rEInt s) := by
      ring
    rw [h_eq]
    exact h_mem
  have h_dvd_rel : P.offHostDifferent s ∣
      span {((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.relDifferentGen s} := by
    have h_mul_dvd : span {P.rEInt s} * P.offHostDifferent s ∣
        span {P.rEInt s} *
          span {((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.relDifferentGen s} :=
      Ideal.dvd_iff_le.2 h_span_le
    exact (mul_dvd_mul_iff_left (Ideal.span_singleton_eq_bot.not.2 rEInt_ne_zero)).1 h_mul_dvd
  have h_rel_mem : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.relDifferentGen s ∈
      P.offHostDifferent s :=
    (Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd h_dvd_rel)
  obtain ⟨c, hc⟩ := relDifferentGen_dvd_q₁ (P := P) (s := s)
  have h_eq : ((NumberField.discr k).natAbs * P.q₁ s : 𝓞 (P.E s)) =
      c * (((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.relDifferentGen s) := by
    rw [hc]; ring
  rw [h_eq]
  exact Ideal.mul_mem_left _ _ h_rel_mem

/-- Any prime `w` dividing `P.offHostDifferent s` divides either `P.betaFInE s` or
`star (P.betaFInE s)` (unconditionally for every totally real `k`, since every rational prime
dividing `|d_k| * q₁` divides `q₁`, hence divides `1 + δ = 4 β_F β̄_F`). -/
lemma betaFInE_mem_or_star_mem_of_dvd_offHostDifferent {w : FinPlace (P.E s)}
    (hw : w.asIdeal ∣ P.offHostDifferent s) :
    P.betaFInE s ∈ w.asIdeal ∨ star (P.betaFInE s) ∈ w.asIdeal := by
  set N : ℕ := (NumberField.discr k).natAbs * P.q₁ s
  have hN_ne : N ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)) (NeZero.ne _)
  have h_mem : (N : 𝓞 (P.E s)) ∈ w.asIdeal := by
    simpa [N, Nat.cast_mul] using Ideal.le_of_dvd hw natAbs_discr_mul_q₁_mem_offHostDifferent
  have h_prod_mem : (N.primeFactorsList.map (Nat.cast (R := 𝓞 (P.E s)))).prod ∈ w.asIdeal := by
    rwa [← Nat.cast_list_prod, Nat.prod_primeFactorsList hN_ne]
  have h_ex : ∃ x ∈ N.primeFactorsList.map (Nat.cast (R := 𝓞 (P.E s))), x ∈ w.asIdeal := by
    have := (w.isPrime.multiset_prod_mem_iff_exists_mem (s := (N.primeFactorsList.map
      (Nat.cast (R := 𝓞 (P.E s))) : Multiset (𝓞 (P.E s))))).1 (by simpa using h_prod_mem)
    simpa using this
  obtain ⟨_, h_ex_mem, hp_mem⟩ := h_ex
  obtain ⟨p, hp_mem_list, rfl⟩ := List.mem_map.1 h_ex_mem
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem_list
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp_mem_list
  have hp_q₁ : p ∣ P.q₁ s := by
    rcases hp_prime.dvd_mul.1 hp_dvd with h_discr | h_q₁
    · have h_rad : p ∣ discrRad k :=
        (prime_dvd_discrRad_iff k hp_prime).2 (Int.ofNat_dvd_left.2 h_discr)
      exact (h_rad.trans P.discrRad_dvd_q₀).mul_right (towerDeg s)
    · exact h_q₁
  suffices h_prod : P.betaFInE s * star (P.betaFInE s) ∈ w.asIdeal from
    w.isPrime.mem_or_mem h_prod
  obtain ⟨c, hc⟩ := P.four_dvd_one_add_δ
  have h4 : (4 : 𝓞 (P.E s)) * (P.betaFInE s * star (P.betaFInE s)) =
      (4 : 𝓞 (P.E s)) * algebraMap (𝓞 k) (𝓞 (P.E s)) c := by
    rw [star_betaFInE, four_mul_betaFInE_mul_one_sub]
    have := congrArg (algebraMap (𝓞 k) (𝓞 (P.E s))) hc
    simpa [map_add, map_one, map_mul, map_ofNat] using this
  have h_eq : P.betaFInE s * star (P.betaFInE s) = algebraMap (𝓞 k) (𝓞 (P.E s)) c :=
    mul_left_cancel₀ (by norm_num : (4 : 𝓞 (P.E s)) ≠ 0) h4
  rw [h_eq]
  rcases hp_prime.eq_two_or_odd' with hp2 | h_odd
  · obtain ⟨c', hc'⟩ := P.eight_dvd_δ_add_one
    have h4c : (4 : 𝓞 k) * c = 4 * (2 * c') := by
      calc (4 : 𝓞 k) * c = 1 + P.δ := hc.symm
        _ = P.δ + 1 := add_comm _ _
        _ = 8 * c' := hc'
        _ = 4 * (2 * c') := by ring
    have hc_eq : c = 2 * c' := mul_left_cancel₀ (by norm_num : (4 : 𝓞 k) ≠ 0) h4c
    rw [hc_eq, map_mul, map_ofNat]
    have h2_mem : (2 : 𝓞 (P.E s)) ∈ w.asIdeal := by simpa [hp2] using hp_mem
    exact Ideal.mul_mem_right _ _ h2_mem
  · obtain ⟨d', hd'⟩ := P.dvd_δ_add_one_of_dvd_q₁ hp_prime hp_q₁
    have h_p_dvd_4c : (p : 𝓞 k) ∣ 4 * c := by
      rw [← hc, add_comm]; exact ⟨d', hd'⟩
    have hp_ne_two : p ≠ 2 := by have := Nat.odd_iff.1 h_odd; omega
    obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) 4 :=
      Nat.isCoprime_iff_coprime.2 ((hp_prime.coprime_iff_not_dvd.2 fun h2 ↦
        hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).1 h2)).pow_right 2)
    obtain ⟨e', he'⟩ := h_p_dvd_4c
    have h_p_dvd_c : (p : 𝓞 k) ∣ c := by
      refine ⟨(u : 𝓞 k) * c + (v : 𝓞 k) * e', ?_⟩
      have huv' : (u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 4 = 1 := by exact_mod_cast huv
      calc c = ((u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 4) * c := by rw [huv', one_mul]
        _ = (u : 𝓞 k) * (p : 𝓞 k) * c + (v : 𝓞 k) * (4 * c) := by ring
        _ = (u : 𝓞 k) * (p : 𝓞 k) * c + (v : 𝓞 k) * ((p : 𝓞 k) * e') := by rw [he']
        _ = (p : 𝓞 k) * ((u : 𝓞 k) * c + (v : 𝓞 k) * e') := by ring
    obtain ⟨t, ht⟩ := h_p_dvd_c
    rw [ht, map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ hp_mem

/-- Complex conjugation preserves `P.offHostDifferent s`. -/
lemma multiplicity_star_offHostDifferent (w : FinPlace (P.E s)) :
    multiplicity (star w).asIdeal (P.offHostDifferent s) =
      multiplicity w.asIdeal (P.offHostDifferent s) := by
  have h_tower (u : FinPlace (P.E s)) :
      multiplicity u.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
        multiplicity u.asIdeal (span {P.rEInt s}) +
          multiplicity u.asIdeal (P.offHostDifferent s) := by
    have hfin₁ : FiniteMultiplicity u.asIdeal (span {P.rEInt s}) :=
      FiniteMultiplicity.of_prime_left u.prime (Ideal.span_singleton_eq_bot.not.2 rEInt_ne_zero)
    have hfin₂ : FiniteMultiplicity u.asIdeal (P.offHostDifferent s) :=
      FiniteMultiplicity.of_prime_left u.prime offHostDifferent_ne_bot
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [differentIdeal_eq_span_rEInt_mul_offHostDifferent, emultiplicity_mul u.prime,
      hfin₁.emultiplicity_eq_multiplicity, hfin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
  have h_abs : multiplicity (star w).asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) := by
    obtain ⟨-, -, -, g, -, hg_val, hg_dual⟩ :=
      exists_reduction_and_idele_generator (E := P.E s) (differentIdeal_ne_bot (A := ℤ))
    have hg_star : g.val * star g⁻¹.val ∈ Ô (P.E s) := by
      have h_inv_dual : ∀ a ∈ Ô (P.E s), ψf (P.E s) (a * g⁻¹.val) = 1 :=
        forall_ψf_mul_eq_one_iff.mpr ((hg_dual g⁻¹.val).mpr (by simp))
      refine (hg_dual _).mp (forall_ψf_mul_eq_one_iff.mp fun a ha ↦ ?_)
      rw [← ψf_star, star_mul', star_star]
      exact h_inv_dual (star a) (star_mem_Ô ha)
    have h_star_le (u' : FinPlace (P.E s)) :
        multiplicity (star u').asIdeal (differentIdeal ℤ (𝓞 (P.E s))) ≤
          multiplicity u'.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) := by
      simpa [hg_val, ← evalAt_apply _ g⁻¹.val, ← WithZero.log_le_log] using mem_Ô.mp hg_star u'
    exact (h_star_le w).antisymm (by simpa only [star_star] using h_star_le (star w))
  have h_rE : multiplicity (star w).asIdeal (span {P.rEInt s}) =
      multiplicity w.asIdeal (span {P.rEInt s}) := by
    have h_val : (star w).intValuation (P.rEInt s) = w.intValuation (P.rEInt s) := by
      have h_st : (P.rEInt s).val = -star (P.rEInt s).val := by
        rw [← coe_star_ringOfIntegers, star_rEInt]
        simp
      rw [← (star w).valuation_of_algebraMap (K := P.E s), ← w.valuation_of_algebraMap (K := P.E s)]
      change (star w).valuation (P.E s) (P.rEInt s).val =
        w.valuation (P.E s) (P.rEInt s).val
      rw [h_st, Valuation.map_neg, valuation_star, ← h_st]
    rw [intValuation_eq_exp_neg_multiplicity _ rEInt_ne_zero,
      intValuation_eq_exp_neg_multiplicity _ rEInt_ne_zero] at h_val
    have h_neg := WithZero.exp_injective h_val
    omega
  have h1 := h_tower (star w)
  have h2 := h_tower w
  omega

/-- Every `ℚ`-automorphism of a number field preserves its absolute different ideal
`differentIdeal ℤ (𝓞 E)`, hence preserves prime multiplicities in it. -/
private lemma multiplicity_comap_differentIdeal_rat_eq {E : Type*} [Field E] [NumberField E]
    (σ : E ≃ₐ[ℚ] E) (w : FinPlace E) :
    let σInt : 𝓞 E ≃+* 𝓞 E := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
    multiplicity (w.asIdeal.comap σInt.toRingHom) (differentIdeal ℤ (𝓞 E)) =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) := by
  open scoped nonZeroDivisors in
  intro σInt
  have h_imp (τ : E ≃ₐ[ℚ] E) (a : 𝓞 E) (ha : a ∈ differentIdeal ℤ (𝓞 E)) :
      NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv a ∈ differentIdeal ℤ (𝓞 E) := by
    let τInt : 𝓞 E ≃+* 𝓞 E := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
    have h_coe : (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) =
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ :=
      coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)
    have h_mem_inv : (algebraMap (𝓞 E) E a : E) ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
      rw [← h_coe, FractionalIdeal.mem_coeIdeal]
      exact ⟨a, ha, rfl⟩
    have h_mem_coe : (algebraMap (𝓞 E) E (τInt a) : E) ∈
        (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [h_coe, FractionalIdeal.mem_inv_iff (by simp)]
      intro y hy
      have hy' : τ.symm y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
        rw [FractionalIdeal.mem_dual one_ne_zero] at hy ⊢
        intro b hb
        rw [FractionalIdeal.mem_one_iff] at hb
        obtain ⟨b₀, rfl⟩ := hb
        have h_tr : Algebra.trace ℚ E (τ.symm y * algebraMap (𝓞 E) E b₀) =
            Algebra.trace ℚ E (y * algebraMap (𝓞 E) E (τInt b₀)) := by
          have h_conj : τ.toLinearEquiv.conj (Algebra.lmul ℚ E (τ.symm y * algebraMap (𝓞 E) E b₀)) =
              Algebra.lmul ℚ E (y * algebraMap (𝓞 E) E (τInt b₀)) := by
            ext z
            change τ ((τ.symm y * algebraMap (𝓞 E) E b₀) * τ.symm z) =
              (y * algebraMap (𝓞 E) E (τInt b₀)) * z
            simp [map_mul, τInt]
          calc Algebra.trace ℚ E (τ.symm y * algebraMap (𝓞 E) E b₀)
              = LinearMap.trace ℚ E
                  (τ.toLinearEquiv.conj (Algebra.lmul ℚ E (τ.symm y * algebraMap (𝓞 E) E b₀))) := by
                rw [LinearMap.trace_conj']; rfl
            _ = Algebra.trace ℚ E (y * algebraMap (𝓞 E) E (τInt b₀)) := by
                rw [h_conj]; rfl
        rw [Algebra.traceForm_apply, h_tr, ← Algebra.traceForm_apply]
        exact hy _ ((FractionalIdeal.mem_one_iff _).2 ⟨τInt b₀, rfl⟩)
      have h_prod : algebraMap (𝓞 E) E a * τ.symm y ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) :=
        (FractionalIdeal.mem_inv_iff (by simp)).1 h_mem_inv _ hy'
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 h_prod
      refine (FractionalIdeal.mem_one_iff _).2 ⟨τInt c, ?_⟩
      have h_eq : algebraMap (𝓞 E) E (τInt a) * y = τ (algebraMap (𝓞 E) E a * τ.symm y) := by
        rw [map_mul, τ.apply_symm_apply]
        rfl
      rw [h_eq, ← hc]
      rfl
    obtain ⟨c, hc, hce⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_mem_coe
    exact (IsFractionRing.injective (𝓞 E) E hce) ▸ hc
  have h_map : (differentIdeal ℤ (𝓞 E)).map σInt.toRingHom = differentIdeal ℤ (𝓞 E) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      exact fun a ha ↦ h_imp σ a ha
    · intro b hb
      rw [Ideal.mem_map_iff_of_surjective σInt.toRingHom σInt.surjective]
      exact ⟨σInt.symm b, h_imp σ.symm b hb, σInt.apply_symm_apply b⟩
  have h_dvd_iff (n : ℕ) : (w.asIdeal.comap σInt.toRingHom) ^ n ∣ differentIdeal ℤ (𝓞 E) ↔
      w.asIdeal ^ n ∣ differentIdeal ℤ (𝓞 E) := by
    have h_comap_map : (w.asIdeal.comap σInt.toRingHom).map σInt.toRingHom = w.asIdeal := by
      ext x
      rw [Ideal.mem_map_iff_of_surjective σInt.toRingHom σInt.surjective]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨σInt.symm x, by
        rw [Ideal.mem_comap]; simpa using hx, σInt.apply_symm_apply x⟩⟩
    constructor
    · rintro ⟨J, hJ⟩
      refine ⟨J.map σInt.toRingHom, ?_⟩
      calc differentIdeal ℤ (𝓞 E) = (differentIdeal ℤ (𝓞 E)).map σInt.toRingHom := h_map.symm
        _ = ((w.asIdeal.comap σInt.toRingHom) ^ n * J).map σInt.toRingHom := by rw [hJ]
        _ = w.asIdeal ^ n * J.map σInt.toRingHom := by
            rw [Ideal.map_mul, Ideal.map_pow, h_comap_map]
    · rintro ⟨J, hJ⟩
      refine ⟨J.map σInt.symm.toRingHom, ?_⟩
      have h_map_symm : (differentIdeal ℤ (𝓞 E)).map σInt.symm.toRingHom = differentIdeal ℤ (𝓞 E) := by
        refine le_antisymm ?_ ?_
        · rw [Ideal.map_le_iff_le_comap]
          exact fun a ha ↦ h_imp σ.symm a ha
        · intro b hb
          rw [Ideal.mem_map_iff_of_surjective σInt.symm.toRingHom σInt.symm.surjective]
          exact ⟨σInt b, h_imp σ b hb, σInt.symm_apply_apply b⟩
      have h_w_symm : w.asIdeal.map σInt.symm.toRingHom = w.asIdeal.comap σInt.toRingHom := by
        ext x
        rw [Ideal.mem_map_iff_of_surjective σInt.symm.toRingHom σInt.symm.surjective, Ideal.mem_comap]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, show σInt.toRingHom (σInt.symm.toRingHom y) = y from
            σInt.apply_symm_apply y],
          fun hx ↦ ⟨σInt x, hx, σInt.symm_apply_apply x⟩⟩
      calc differentIdeal ℤ (𝓞 E) = (differentIdeal ℤ (𝓞 E)).map σInt.symm.toRingHom := h_map_symm.symm
        _ = (w.asIdeal ^ n * J).map σInt.symm.toRingHom := by rw [hJ]
        _ = (w.asIdeal.comap σInt.toRingHom) ^ n * J.map σInt.symm.toRingHom := by
            rw [Ideal.map_mul, Ideal.map_pow, h_w_symm]
  have hw_comap_prime : Prime (w.asIdeal.comap σInt.toRingHom) := by
    have h_eq : (w.comap σ.toRingHom).asIdeal = w.asIdeal.comap σInt.toRingHom := by ext; rfl
    rw [← h_eq]
    exact (w.comap σ.toRingHom).prime
  have hfin₁ : FiniteMultiplicity (w.asIdeal.comap σInt.toRingHom) (differentIdeal ℤ (𝓞 E)) :=
    FiniteMultiplicity.of_prime_left hw_comap_prime differentIdeal_ne_bot
  have hfin₂ : FiniteMultiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) :=
    FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot
  exact le_antisymm
    (hfin₂.le_multiplicity_of_pow_dvd ((h_dvd_iff _).1 (pow_multiplicity_dvd _ _)))
    (hfin₁.le_multiplicity_of_pow_dvd ((h_dvd_iff _).2 (pow_multiplicity_dvd _ _)))

/-- Every Galois element `P.galOfSubgroup s u` preserves `P.offHostDifferent s`, hence preserves
prime multiplicities in it. -/
lemma multiplicity_comap_offHostDifferent_eq_of_galOfSubgroup
    (u : P.galSubgroup s) (w : FinPlace (P.E s)) :
    multiplicity (w.comap (P.galOfSubgroup s u).toRingHom).asIdeal (P.offHostDifferent s) =
      multiplicity w.asIdeal (P.offHostDifferent s) := by
  let σ : P.E s ≃ₐ[ℚ] P.E s := (P.galOfSubgroup s u).restrictScalars ℚ
  let σInt : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let w' : FinPlace (P.E s) := w.comap (P.galOfSubgroup s u).toRingHom
  have hw'_eq : w'.asIdeal = w.asIdeal.comap σInt.toRingHom := by ext; rfl
  have h_tower (v : FinPlace (P.E s)) :
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
        multiplicity v.asIdeal (span {P.rEInt s}) +
          multiplicity v.asIdeal (P.offHostDifferent s) := by
    have h_eq := P.differentIdeal_eq_span_rEInt_mul_offHostDifferent (s := s)
    have hfin₁ : FiniteMultiplicity v.asIdeal (span {P.rEInt s}) :=
      FiniteMultiplicity.of_prime_left v.prime (Ideal.span_singleton_eq_bot.not.2 rEInt_ne_zero)
    have hfin₂ : FiniteMultiplicity v.asIdeal (P.offHostDifferent s) :=
      FiniteMultiplicity.of_prime_left v.prime P.offHostDifferent_ne_bot
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [h_eq, emultiplicity_mul v.prime, hfin₁.emultiplicity_eq_multiplicity,
      hfin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
  have h_abs : multiplicity w'.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) := by
    rw [hw'_eq]
    exact multiplicity_comap_differentIdeal_rat_eq σ w
  have h_rE : multiplicity w'.asIdeal (span {P.rEInt s}) =
      multiplicity w.asIdeal (span {P.rEInt s}) := by
    have h_val : w'.intValuation (P.rEInt s) = w.intValuation (P.rEInt s) := by
      rw [← w'.valuation_of_algebraMap (K := P.E s), ← w.valuation_of_algebraMap (K := P.E s)]
      change w'.valuation (P.E s) (P.rEInt s : P.E s) =
        w.valuation (P.E s) (P.rEInt s : P.E s)
      rw [← v_algebraMap_eq_valuation, ← v_algebraMap_eq_valuation,
        ← v_locMap_eq_of_surjective (P.galOfSubgroup s u).toRingHom rfl
          (P.galOfSubgroup s u).surjective, locMap_algebraMap]
      congr 1
      exact congrArg (algebraMap (P.E s) (LocField w)) (P.galOfSubgroup_rEInt s u)
    rw [intValuation_eq_exp_neg_multiplicity _ rEInt_ne_zero,
      intValuation_eq_exp_neg_multiplicity _ rEInt_ne_zero] at h_val
    have h_neg := WithZero.exp_injective h_val
    omega
  have h1 := h_tower w'
  have h2 := h_tower w
  change multiplicity w'.asIdeal (P.offHostDifferent s) =
    multiplicity w.asIdeal (P.offHostDifferent s)
  omega

/-- The cyclotomic relative different element `P.relDifferentGen s = Φ_{q₁}'(ζ)` generates an ideal
dividing `P.offHostDifferent s`. -/
lemma span_relDifferentGen_dvd_offHostDifferent :
    span {P.relDifferentGen s} ∣ P.offHostDifferent s := by
  have h_dvd_abs : span {P.relDifferentGen s} ∣ differentIdeal ℤ (𝓞 (P.E s)) := by
    rw [← map_differentIdeal_adjoin_eq_span isPrimitiveRoot_zetaInt]
    conv_rhs =>
      rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ
        (𝓞 (IntermediateField.adjoin ℚ {(P.zetaInt s).val}))]
    exact dvd_mul_left _ _
  rw [P.differentIdeal_eq_span_rEInt_mul_offHostDifferent] at h_dvd_abs
  have h_cop : IsCoprime (span {P.relDifferentGen s}) (span {P.rEInt s}) := by
    rw [isCoprime_span_singleton_iff]
    exact (P.coprime_q₁_d s).cast.mono relDifferentGen_dvd_q₁ rEInt_dvd_d
  exact h_cop.dvd_of_dvd_mul_left h_dvd_abs

open scoped Classical in
/-- The finite idele `α` of `E = P.E s`: at each finite place `w` dividing `P.betaFInE s` and
`P.offHostDifferent s`, its component is `(uniformizer w)⁻¹ ^ mult_w(P.offHostDifferent s)`; at all
other places its component is `1`. -/
noncomputable def α (P : Parameters k) (s : ℕ) : (𝔸f (P.E s))ˣ :=
  ∏ w ∈ (finite_factors (offHostDifferent_ne_bot (P := P) (s := s))).toFinset.filter
      (fun w : FinPlace (P.E s) ↦ P.betaFInE s ∈ w.asIdeal),
    locIdele w ((uniformizer w)⁻¹ ^ multiplicity w.asIdeal (P.offHostDifferent s))

open scoped Classical in
lemma v_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v ((P.α s).val w) =
      if P.betaFInE s ∈ w.asIdeal then
        WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ)
      else 1 := by
  let S : Finset (FinPlace (P.E s)) :=
    (finite_factors (offHostDifferent_ne_bot (P := P) (s := s))).toFinset.filter
      (fun u : FinPlace (P.E s) ↦ P.betaFInE s ∈ u.asIdeal)
  have h_eval : (P.α s).val w =
      ∏ u ∈ S, (locIdele u ((uniformizer u)⁻¹ ^
        multiplicity u.asIdeal (P.offHostDifferent s))).val w := by
    let f : (𝔸f (P.E s))ˣ →* LocField w := (evalAt w).toMonoidHom.comp (Units.coeHom (𝔸f (P.E s)))
    exact map_prod f _ S
  rw [h_eval, map_prod]
  by_cases hw_mem : w ∈ S
  · rw [Finset.prod_eq_single w]
    · have hβ : P.betaFInE s ∈ w.asIdeal := (Finset.mem_filter.1 hw_mem).2
      rw [ite_eq_left hβ, locIdele_apply_self, Units.val_pow_eq_pow_val, map_pow,
        Units.val_inv_eq_inv_val, map_inv₀, v_uniformizer, WithZero.exp_neg, inv_inv,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
    · intro u _ hu
      rw [locIdele_apply_of_ne hu.symm, map_one]
    · intro h
      exact absurd hw_mem h
  · rw [Finset.prod_eq_one]
    · split_ifs with hβ
      · have h_not_dvd : ¬w.asIdeal ∣ P.offHostDifferent s := fun hdvd ↦
          hw_mem (Finset.mem_filter.2 ⟨Set.Finite.mem_toFinset _ |>.2 hdvd, hβ⟩)
        rw [multiplicity_eq_zero_of_not_dvd h_not_dvd, Nat.cast_zero, WithZero.exp_zero]
      · rfl
    · intro u hu
      have hne : w ≠ u := fun h ↦ hw_mem (h ▸ hu)
      rw [locIdele_apply_of_ne hne, map_one]

/-- The idele `α⁻¹` is integral: `(P.α s)⁻¹.val ∈ Ô (P.E s)`. -/
lemma inv_alpha_mem : (P.α s)⁻¹.val ∈ Ô (P.E s) := by
  refine mem_Ô.2 fun w ↦ ?_
  have h_inv : Valued.v ((P.α s)⁻¹.val w) = (Valued.v ((P.α s).val w))⁻¹ := by
    have h1 : (P.α s).val w * (P.α s)⁻¹.val w = 1 :=
      congrArg (fun x : 𝔸f (P.E s) ↦ x w) (P.α s).mul_inv
    have h2 : Valued.v ((P.α s).val w) * Valued.v ((P.α s)⁻¹.val w) = 1 := by
      rw [← map_mul, h1, map_one]
    exact eq_inv_of_mul_eq_one_right h2
  rw [h_inv, v_alpha_apply]
  split_ifs
  · rw [← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · simp

open scoped Classical in
lemma v_star_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v (star (P.α s).val w) =
      if star (P.betaFInE s) ∈ w.asIdeal then
        WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ)
      else 1 := by
  rw [finAdele_star_apply, v_conjLoc, v_alpha_apply, multiplicity_star_offHostDifferent]
  simp only [mem_star_place]

/-- Denominator bound for `P.α s`: `(P.q₁ s * |d_k|) * (P.α s).val ∈ Ô (P.E s)`. -/
lemma alphaDenom_mul_alpha_mem :
    (((P.q₁ s * (NumberField.discr k).natAbs : ℕ) : 𝔸f (P.E s)) * (P.α s).val) ∈ Ô (P.E s) := by
  refine mem_Ô.2 fun w ↦ ?_
  rw [finAdele_mul_apply, map_mul, v_alpha_apply]
  have h_ne : ((NumberField.discr k).natAbs * P.q₁ s : 𝓞 (P.E s)) ≠ 0 := by
    have h1 : (NumberField.discr k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
    rw [← Nat.cast_mul]
    exact Nat.cast_ne_zero.2 (mul_ne_zero h1 (NeZero.ne (P.q₁ s)))
  have h_cast : (((P.q₁ s * (NumberField.discr k).natAbs : ℕ) : 𝔸f (P.E s)) w) =
      algebraMap (P.E s) (LocField w)
        ((((NumberField.discr k).natAbs * P.q₁ s : 𝓞 (P.E s)) : P.E s)) := by
    have h_lhs : (((P.q₁ s * (NumberField.discr k).natAbs : ℕ) : 𝔸f (P.E s)) w) =
        ((P.q₁ s * (NumberField.discr k).natAbs : ℕ) : LocField w) := rfl
    rw [h_lhs, mul_comm (P.q₁ s)]
    simp only [Nat.cast_mul, map_mul, map_natCast]
  rw [h_cast, v_algebraMap_eq_valuation, valuation_of_algebraMap,
    w.intValuation_eq_exp_neg_multiplicity h_ne]
  split_ifs
  · rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have h_dvd : P.offHostDifferent s ∣
        span {((NumberField.discr k).natAbs * P.q₁ s : 𝓞 (P.E s))} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2
        natAbs_discr_mul_q₁_mem_offHostDifferent)
    have hfin₁ : FiniteMultiplicity w.asIdeal (P.offHostDifferent s) :=
      FiniteMultiplicity.of_prime_left w.prime offHostDifferent_ne_bot
    have hfin₂ : FiniteMultiplicity w.asIdeal
        (span {((NumberField.discr k).natAbs * P.q₁ s : 𝓞 (P.E s))}) :=
      FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 h_ne)
    have h_em := emultiplicity_le_emultiplicity_of_dvd_right (a := w.asIdeal) h_dvd
    rw [hfin₁.emultiplicity_eq_multiplicity, hfin₂.emultiplicity_eq_multiplicity] at h_em
    have h_le : multiplicity w.asIdeal (P.offHostDifferent s) ≤
        multiplicity w.asIdeal (span {((NumberField.discr k).natAbs * P.q₁ s : 𝓞 (P.E s))}) :=
      Nat.cast_le.1 h_em
    omega
  · rw [mul_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

/-- At any finite place `w` above a prime `p ∤ P.q₁ s`, `P.α s` is a local unit. -/
lemma v_alpha_eq_one_of_not_dvd_q₁ {p : ℕ} [hp : Fact p.Prime] {w : FinPlace (P.E s)}
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s) :
    Valued.v ((P.α s).val w) = 1 := by
  rw [v_alpha_apply]
  split_ifs with hβ
  · have h_not_dvd : ¬w.asIdeal ∣ P.offHostDifferent s := by
      intro hdvd
      have h_mem : (((NumberField.discr k).natAbs * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ w.asIdeal := by
        simpa using Ideal.le_of_dvd hdvd natAbs_discr_mul_q₁_mem_offHostDifferent
      have hp_dvd := (w.natCast_mem_iff_dvd hp_mem).1 h_mem
      rcases hp.out.dvd_mul.1 hp_dvd with h_discr | h_q₁
      · have h_rad : p ∣ discrRad k :=
          (prime_dvd_discrRad_iff k hp.out).2 (Int.ofNat_dvd_left.2 h_discr)
        exact hp_not_dvd ((h_rad.trans P.discrRad_dvd_q₀).mul_right (towerDeg s))
      · exact hp_not_dvd h_q₁
    rw [multiplicity_eq_zero_of_not_dvd h_not_dvd, Nat.cast_zero, WithZero.exp_zero]
  · rfl

/-! ### Unconditional splitting character via intrinsic `-1 ∈ galSubgroup` pairing -/

lemma twelve_dvd_q₁ : 12 ∣ P.q₁ s :=
  (show 12 ∣ 18480 by norm_num).trans (P.dvd_18480.mul_right (towerDeg s))

lemma norm_zeta_pow_eq_one (m : ℕ) : Algebra.norm P.F (P.ζ s ^ m) = 1 := by
  rw [map_pow, norm_zeta_eq_one, one_pow]

/-- Every root of unity of `E_s = F(ζ_{q₁})` is `δ / δ̄` for a unit `δ ∈ (𝓞 E_s)ˣ` with
`∏ w : InfinitePlace E_s, Φ w δ = 1` (unconditionally for every totally real `k`, via pairing
`w ↔ ⟨-1, neg_one_mem_galSubgroup⟩ • w`). -/
lemma exists_unit_prod_phi_eq_one_and_mul_star_eq (y : P.E s) (hy : IsOfFinOrder y) :
    ∃ δ : (𝓞 (P.E s))ˣ, ∏ w : InfinitePlace (P.E s), Φ w (δ : P.E s) = 1 ∧
      y * star (δ : P.E s) = δ := by
  classical
  obtain ⟨r, -, rfl⟩ := exists_zeta_pow_eq hy
  obtain ⟨m, hm⟩ : 4 ∣ P.q₁ s := (show 4 ∣ 12 by norm_num).trans twelve_dvd_q₁
  let η : 𝓞 (P.E s) := P.zetaInt s ^ m * (P.zetaInt s - 1)
  have hη_val : η.val = P.ζ s ^ m * (P.ζ s - 1) := rfl
  -- Step 1: `η` is a unit of `𝓞 (P.E s)` because `12 ∣ q₁` is not a prime power.
  have h_not_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : p ^ e ≠ P.q₁ s := by
    intro h_eq
    have h_dvd : 12 ∣ p ^ e := h_eq ▸ twelve_dvd_q₁
    have h_two : 2 = p := prime_eq_prime_of_dvd_pow prime_two hp (.trans (by norm_num) h_dvd)
    have h_three : 3 = p := prime_eq_prime_of_dvd_pow prime_three hp (.trans (by norm_num) h_dvd)
    omega
  have hη_unit : IsUnit η := by
    have h_pow_unit : IsUnit (P.zetaInt s ^ m) :=
      (isPrimitiveRoot_zetaInt.isUnit (NeZero.ne _)).pow m
    have h_sub_unit : IsUnit (P.zetaInt s - 1) := by
      let L : IntermediateField ℚ (P.E s) := IntermediateField.adjoin ℚ ({P.ζ s} : Set (P.E s))
      let ζ₀ : L := ⟨P.ζ s, IntermediateField.mem_adjoin_simple_self ℚ (P.ζ s)⟩
      have hζ₀ : IsPrimitiveRoot ζ₀ (P.q₁ s) :=
        IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zeta (P := P) (s := s))
      have : IsCyclotomicExtension {P.q₁ s} ℚ L :=
        isPrimitiveRoot_zeta.intermediateField_adjoin_isCyclotomicExtension _
      have h_two_lt : 2 < P.q₁ s :=
        lt_of_lt_of_le (by norm_num) (le_of_dvd (NeZero.pos _) twelve_dvd_q₁)
      have h_norm₀ : Algebra.norm ℚ (ζ₀ - 1) = 1 := by
        rw [hζ₀.sub_one_norm_eq_eval_cyclotomic h_two_lt (cyclotomic.irreducible_rat (NeZero.pos _)),
          eval_one_cyclotomic_not_prime_pow h_not_prime_pow, Int.cast_one]
      let g₀ : 𝓞 L := hζ₀.toInteger - 1
      have hg₀_norm : NumberField.RingOfIntegers.norm ℚ g₀ = 1 := RingOfIntegers.ext h_norm₀
      have hg₀_unit : IsUnit g₀ := by
        rw [← NumberField.RingOfIntegers.isUnit_norm ℚ, hg₀_norm]
        exact isUnit_one
      have h_map : algebraMap (𝓞 L) (𝓞 (P.E s)) g₀ = P.zetaInt s - 1 :=
        RingOfIntegers.ext rfl
      rw [← h_map]
      exact hg₀_unit.map _
    exact h_pow_unit.mul h_sub_unit
  -- Step 2: `P.ζ s * star η.val = η.val`.
  have hi_sq : P.ζ s ^ m * P.ζ s ^ m = -1 := by
    rw [← pow_add]
    exact (isPrimitiveRoot_zeta.pow (NeZero.pos _) (by omega)).eq_neg_one_of_two_right
  have hi_star : star (P.ζ s ^ m) = -P.ζ s ^ m := by
    rw [star_pow, star_zeta, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hi_sq)
  have hη_star : P.ζ s * star η.val = η.val := by
    rw [hη_val, star_mul', hi_star, star_sub, star_one, star_zeta]
    linear_combination -P.ζ s ^ m * mul_inv_cancel₀ (isPrimitiveRoot_zeta.ne_zero (ne (P.q₁ s)))
  -- Step 3: `∏ w : P.Φ s, Φ w η.val = 1` via pairing `w ↔ neg1 • w`.
  have h_prod_η : ∏ w : P.Φ s, Φ w η.val = 1 := by
    let neg1 : P.galSubgroup s := ⟨-1, P.neg_one_mem_galSubgroup s⟩
    have hq₁_gt : 2 < P.q₁ s :=
      lt_of_lt_of_le (by norm_num) (le_of_dvd (NeZero.pos _) twelve_dvd_q₁)
    have h_inv_act (w : P.Φ s) : neg1 • (neg1 • w) = w := by
      rw [← mul_smul]
      have h1 : neg1 * neg1 = 1 := Subtype.ext (by simp [neg1])
      rw [h1, one_smul]
    have h_phi_neg1_zeta (w : P.Φ s) : Φ (neg1 • w) (P.ζ s) = star (Φ w (P.ζ s)) := by
      rw [P.phi_smul s neg1 w, P.galOfSubgroup_zeta s neg1, map_pow]
      have hval : (neg1.1 : ZMod (P.q₁ s)).val = P.q₁ s - 1 := by
        change (-1 : ZMod (P.q₁ s)).val = P.q₁ s - 1
        have hpos : 1 < P.q₁ s := by omega
        have h_eq : (-1 : ZMod (P.q₁ s)) = ((P.q₁ s - 1 : ℕ) : ZMod (P.q₁ s)) := by
          rw [Nat.cast_sub hpos.le, ZMod.natCast_self, zero_sub, Nat.cast_one]
        rw [h_eq, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      have h_pow : (Φ w (P.ζ s)) ^ P.q₁ s = 1 := by
        rw [← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
      have h_inv : (Φ w (P.ζ s)) ^ (P.q₁ s - 1) = (Φ w (P.ζ s))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel (by omega), h_pow]
      have h_norm : ‖Φ w (P.ζ s)‖ = 1 :=
        (isPrimitiveRoot_zeta.map_of_injective (Φ w).injective).norm'_eq_one (NeZero.ne _)
      rw [h_inv, Complex.inv_eq_conj h_norm]
      rfl
    have h_phi_neg1_η (w : P.Φ s) : Φ (neg1 • w) η.val = star (Φ w η.val) := by
      rw [hη_val, map_mul, map_pow, map_sub, map_one, h_phi_neg1_zeta, ← star_pow, ← star_one,
        ← star_sub, ← star_mul', map_mul, map_pow, map_sub, map_one]
    have h_half_lt (u : (ZMod (P.q₁ s))ˣ) :
        (((-u : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val < P.q₁ s / 2) ↔
          ¬((u : ZMod (P.q₁ s)).val < P.q₁ s / 2) := by
      have hu_lt : (u : ZMod (P.q₁ s)).val < P.q₁ s := ZMod.val_lt _
      have hu_ne0 : (u : ZMod (P.q₁ s)).val ≠ 0 := by
        intro h0
        have hu0 : (u : ZMod (P.q₁ s)) = 0 := by
          rw [← ZMod.natCast_zmod_val (u : ZMod (P.q₁ s)), h0, Nat.cast_zero]
        have h1 : (1 : ZMod (P.q₁ s)) = 0 := by
          calc (1 : ZMod (P.q₁ s)) = (u : ZMod (P.q₁ s)) * (u⁻¹ : ZMod (P.q₁ s)) := by simp
            _ = 0 := by rw [hu0, zero_mul]
        exact absurd (congrArg ZMod.val h1) (by simp [ZMod.val_one'' (by omega : P.q₁ s ≠ 1)])
      have h_even : 2 ∣ P.q₁ s := P.two_dvd_q₀.mul_right _
      have hu_ne_half : (u : ZMod (P.q₁ s)).val ≠ P.q₁ s / 2 := by
        intro hhalf
        have h2u : (2 : ZMod (P.q₁ s)) * (u : ZMod (P.q₁ s)) = 0 := by
          rw [← ZMod.natCast_zmod_val (u : ZMod (P.q₁ s)), hhalf, ← Nat.cast_ofNat, ← Nat.cast_mul,
            Nat.mul_div_cancel' h_even, ZMod.natCast_self]
        have h2_zero : (2 : ZMod (P.q₁ s)) = 0 := by
          calc (2 : ZMod (P.q₁ s))
              = (2 * (u : ZMod (P.q₁ s))) * ((u⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) := by
                rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
            _ = 0 := by rw [h2u, zero_mul]
        have h_dvd2 : P.q₁ s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (P.q₁ s)).1 h2_zero
        exact absurd (Nat.le_of_dvd (by norm_num) h_dvd2) (by omega)
      have hneg_val : (((-u : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val) =
          P.q₁ s - (u : ZMod (P.q₁ s)).val := by
        change (-(u : ZMod (P.q₁ s))).val = P.q₁ s - (u : ZMod (P.q₁ s)).val
        rw [ZMod.neg_val]
        simp [show (u : ZMod (P.q₁ s)) ≠ 0 from fun h ↦ hu_ne0 (by simp [h])]
      rw [hneg_val]
      omega
    let S : Finset (P.Φ s) := Finset.univ.filter fun w ↦
      (P.placeCoord s w : ZMod (P.q₁ s)).val < P.q₁ s / 2
    have h_mem_neg1 (w : P.Φ s) : neg1 • w ∈ S ↔ w ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P.placeCoord_smul s neg1 w]
      change (((-1 : (ZMod (P.q₁ s))ˣ) * P.placeCoord s w : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val <
          P.q₁ s / 2 ↔ _
      rw [neg_one_mul]
      exact h_half_lt (P.placeCoord s w)
    have h_disj : Disjoint S (S.image fun w ↦ neg1 • w) := by
      rw [Finset.disjoint_left]
      intro w hw himg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 himg
      exact ((h_mem_neg1 v).1 hw) hv
    have h_union : S ∪ S.image (fun w ↦ neg1 • w) = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hw : w ∈ S
      · exact Or.inl hw
      · exact Or.inr ⟨neg1 • w, (h_mem_neg1 w).2 hw, h_inv_act w⟩
    have h_inj : Function.Injective (fun w : P.Φ s ↦ neg1 • w) :=
      Function.LeftInverse.injective h_inv_act
    have h_prod_real : ∏ w : P.Φ s, Φ w η.val = ((∏ w ∈ S, ‖Φ w η.val‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h_union, Finset.prod_union h_disj, Finset.prod_image (fun _ _ _ _ h ↦ h_inj h),
        ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [h_phi_neg1_η, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    set R : ℝ := ∏ w ∈ S, ‖Φ w η.val‖ ^ 2
    have hR_nonneg : 0 ≤ R := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    have hR_sq : R ^ 2 = 1 := by
      have h_sq_eq : R ^ 2 = ∏ w : P.Φ s, ‖Φ w η.val‖ ^ 2 := by
        rw [sq, ← h_union, Finset.prod_union h_disj, Finset.prod_image (fun _ _ _ _ h ↦ h_inj h)]
        congr 1
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [h_phi_neg1_η, norm_star]
      have h_norm_prod : ∏ w : P.Φ s, ‖Φ w η.val‖ ^ 2 = |(Algebra.norm ℚ η.val : ℝ)| := by
        have h_each (w : P.Φ s) : ‖Φ w η.val‖ = w η.val := by
          rw [← NumberField.InfinitePlace.apply, mk_Φ]
        simp_rw [h_each]
        simpa [Finset.prod_pow] using NumberField.InfinitePlace.prod_eq_abs_norm η.val
      have h_norm_int : |(Algebra.norm ℚ η.val : ℝ)| = 1 := by
        have h_unit_int : IsUnit (Algebra.norm ℤ η) := hη_unit.map (Algebra.norm ℤ)
        have h_val : Algebra.norm ℤ η = 1 ∨ Algebra.norm ℤ η = -1 := Int.isUnit_iff.1 h_unit_int
        have h_coe : (Algebra.norm ℚ η.val : ℝ) = ((Algebra.norm ℤ η : ℤ) : ℝ) := by
          exact_mod_cast (Algebra.coe_norm_int η).symm
        rw [h_coe]
        rcases h_val with h1 | h1 <;> simp [h1]
      rw [h_sq_eq, h_norm_prod, h_norm_int]
    have hR_eq : R = 1 := by nlinarith
    rw [h_prod_real, hR_eq, Complex.ofReal_one]
  have hδ_val : ((hη_unit.unit ^ r : (𝓞 (P.E s))ˣ) : P.E s) = η.val ^ r := by simp
  refine ⟨hη_unit.unit ^ r, ?_, by rw [hδ_val, star_pow, ← mul_pow, hη_star]⟩
  simp only [hδ_val, map_pow, Finset.prod_pow, h_prod_η, one_pow]

/-- At every finite place `w` of `E_s`, `v_w(j₀ · α · ᾱ) = exp (mult_w (differentIdeal ℤ (𝓞 E_s)))`. -/
lemma v_neg_inv_rEInt_mul_alpha_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) * (P.α s).val *
        star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by
  have hj_eq : algebraMap P.F (P.E s) P.j₀ = -(P.rEInt s).val⁻¹ := by
    rw [j₀, map_neg, map_inv₀, coe_rEInt]
  have h_rE_val : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) w) =
      WithZero.exp (multiplicity w.asIdeal (span {P.rEInt s}) : ℤ) := by
    rw [hj_eq]
    change Valued.v (algebraMap (P.E s) (LocField w) (-(P.rEInt s).val⁻¹)) = _
    rw [v_algebraMap_eq_valuation, Valuation.map_neg, map_inv₀, coe_eq_algebraMap,
      valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity rEInt_ne_zero,
      WithZero.exp_neg, inv_inv]
  have h_alpha_prod : Valued.v ((P.α s).val w) * Valued.v (star (P.α s).val w) =
      WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ) := by
    rw [v_alpha_apply, v_star_alpha_apply]
    split_ifs with h_mem h_star h_star
    · rw [star_betaFInE, w.asIdeal.sub_mem_iff_left h_mem] at h_star
      exact absurd h_star w.isPrime.one_notMem
    · rw [mul_one]
    · rw [one_mul]
    · rw [one_mul]
      have h_not_dvd : ¬w.asIdeal ∣ P.offHostDifferent s := fun hdvd ↦
        (betaFInE_mem_or_star_mem_of_dvd_offHostDifferent hdvd).elim h_mem h_star
      rw [multiplicity_eq_zero_of_not_dvd h_not_dvd, Nat.cast_zero, WithZero.exp_zero]
  have h_tower : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
      multiplicity w.asIdeal (span {P.rEInt s}) +
        multiplicity w.asIdeal (P.offHostDifferent s) := by
    have hfin₁ : FiniteMultiplicity w.asIdeal (span {P.rEInt s}) :=
      FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 rEInt_ne_zero)
    have hfin₂ : FiniteMultiplicity w.asIdeal (P.offHostDifferent s) :=
      FiniteMultiplicity.of_prime_left w.prime offHostDifferent_ne_bot
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [differentIdeal_eq_span_rEInt_mul_offHostDifferent, emultiplicity_mul w.prime,
      hfin₁.emultiplicity_eq_multiplicity, hfin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
  rw [finAdele_mul_apply, finAdele_mul_apply, map_mul, map_mul, mul_assoc, h_rE_val,
    h_alpha_prod, ← WithZero.exp_add, ← Nat.cast_add, h_tower]

/-- Unconditional Weil data for `E_s = F(ζ_{q₁})` over every totally real base field `k`, with
`ȷ = j₀ = -1 / r_E` and finite idele `P.α s`. -/
noncomputable instance instWeilDataE : WeilData (P.E s) :=
  letI : SplittingChar (P.E s) :=
    (nonempty_splittingChar exists_unit_prod_phi_eq_one_and_mul_star_eq).some
  { j := algebraMap P.F (P.E s) P.j₀
    star_j := by rw [← map_star_CM, P.star_j₀, map_neg]
    im_pos := fun v ↦ by
      rw [P.phi_j₀ s v, Complex.div_ofReal_im, Complex.I_im]
      exact div_pos one_pos (Real.sqrt_pos.2 (P.δ_totPos (P.placeRow s v).embedding))
    α := P.α s
    self_dual := v_neg_inv_rEInt_mul_alpha_mul_star
    isIntegral_traceOne := by
      have h_eq : (1 - (algebraMap P.F (P.E s) P.j₀)⁻¹) / 2 = (P.betaFInE s : P.E s) := by
        rw [j₀, map_neg, map_inv₀, inv_neg, inv_inv, sub_neg_eq_add]
        change (1 + algebraMap P.F (P.E s) P.rF) / 2 = algebraMap P.F (P.E s) ((1 + P.rF) / 2)
        simp [map_div₀, map_add, map_one, map_ofNat]
      rw [h_eq]
      exact isIntegral_coe _
    υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }

lemma weilData_j_eq : (WeilData.j : P.E s) = algebraMap P.F (P.E s) P.j₀ := rfl

/-- Per-place formula for `WeilData.j`: `Φ τ (WeilData.j) = i / √(ς_τ(δ))`. -/
lemma phi_weilData_j (τ : P.Φ s) :
    Φ τ (WeilData.j : P.E s) =
      Complex.I / (Real.sqrt ((P.placeRow s τ).embedding (P.δ : k)).re : ℂ) :=
  P.phi_j₀ s τ

/-- `(1 - ȷ⁻¹) / 2 = P.betaFInE s`. -/
lemma traceOne_eq_betaFInE : (WeilData.traceOne : P.E s) = P.betaFInE s := by
  change (1 - (algebraMap P.F (P.E s) P.j₀)⁻¹) / 2 = (P.betaFInE s : P.E s)
  rw [j₀, map_neg, map_inv₀, inv_neg, inv_inv, sub_neg_eq_add]
  change (1 + algebraMap P.F (P.E s) P.rF) / 2 = algebraMap P.F (P.E s) ((1 + P.rF) / 2)
  simp [map_div₀, map_add, map_one, map_ofNat]

lemma v_weilData_j_mul_alpha_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j * (P.α s).val * star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) :=
  WeilData.self_dual w

end New.Parameters

end WeilDataOfE

/-!
## The number `s₀ = vacuumRoot` and its exact conjugate norms
-/

namespace New.Parameters

open NumberField Finset Circle InfinitePlace

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The principal `f`-th root of `(chiFin α)⁻¹`. -/
noncomputable def vacuumRoot (P : Parameters k) (s : ℕ) : ℂ :=
  (chiFin (α P s))⁻¹ ^ (Core.numInfPlaces (P.E s) : ℂ)⁻¹

lemma vacuumRoot_pow_numInfPlaces (P : Parameters k) (s : ℕ) :
    vacuumRoot P s ^ Core.numInfPlaces (P.E s) = (chiFin (P.α s))⁻¹ := by
  rw [vacuumRoot, Complex.cpow_nat_inv_pow _ Fintype.card_ne_zero]

/-- Product of `‖Φ v j₀‖` over all infinite places `v` of `E_s`:
`(∏ v, ‖Φ v j₀‖) ^ (1 / f) = d ^ (-1 / (2 [k : ℚ]))`. -/
lemma prod_norm_phi_weilData_j_rpow (P : Parameters k) (s : ℕ) :
    (∏ v : P.Φ s, ‖Φ v (WeilData.j : P.E s)‖) ^ ((Core.numInfPlaces (P.E s) : ℝ)⁻¹) =
      ((P.d : ℝ) ^ ((2 * (Module.finrank ℚ k : ℝ))⁻¹))⁻¹ := by
  have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hf_pos : (0 : ℝ) < Core.numInfPlaces (P.E s) := Nat.cast_pos.2 Fintype.card_pos
  have hnk_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h_prod_sq : (∏ v : P.Φ s, ‖Φ v (WeilData.j : P.E s)‖) ^ 2 =
      ((P.d : ℝ) ^ Module.finrank P.F (P.E s))⁻¹ := by
    have h_each (w : P.Φ s) : ‖Φ w (WeilData.j : P.E s)‖ = w (WeilData.j : P.E s) := by
      rw [← NumberField.InfinitePlace.apply, mk_Φ]
    simp_rw [h_each]
    rw [show (∏ w : P.Φ s, w (WeilData.j : P.E s)) ^ 2 =
        |(Algebra.norm ℚ (WeilData.j : P.E s) : ℝ)| by
      simpa [Finset.prod_pow] using NumberField.InfinitePlace.prod_eq_abs_norm (WeilData.j : P.E s)]
    have h_norm_E : Algebra.norm ℚ (WeilData.j : P.E s) =
        (Algebra.norm ℚ P.j₀) ^ Module.finrank P.F (P.E s) := by
      rw [weilData_j_eq, ← Algebra.norm_norm (R := ℚ) (S := P.F), Algebra.norm_algebraMap, map_pow]
    have h_even : Even (Module.finrank ℚ P.F) := by
      rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F]
      exact even_two.mul_left _
    have h_norm_neg (x : P.F) : Algebra.norm ℚ (-x) = Algebra.norm ℚ x := by
      rw [show -x = algebraMap ℚ P.F (-1) * x by simp, map_mul, Algebra.norm_algebraMap,
        h_even.neg_one_pow, one_mul]
    have h_norm_j₀_abs : |(Algebra.norm ℚ P.j₀ : ℝ)| = (P.d : ℝ)⁻¹ := by
      have h_sq_norm : (Algebra.norm ℚ P.rF) ^ 2 = (Algebra.norm ℚ (P.δ : k)) ^ 2 := by
        rw [← map_pow, P.rF_sq, h_norm_neg, ← Algebra.norm_norm (R := ℚ) (S := k),
          Algebra.norm_algebraMap, P.finrank_k_F, map_pow]
      have h_norm_δ : |(Algebra.norm ℚ (P.δ : k) : ℝ)| = P.d := by
        have h_coe : (Algebra.norm ℚ (P.δ : k) : ℝ) = ((Algebra.norm ℤ P.δ : ℤ) : ℝ) := by
          exact_mod_cast (Algebra.coe_norm_int P.δ).symm
        rw [h_coe, ← Int.cast_abs, ← Int.natCast_natAbs,
          ← Ideal.absNorm_span_singleton P.δ]
        rfl
      have h_abs_rF : |(Algebra.norm ℚ P.rF : ℝ)| = P.d := by
        have h_sq' : |(Algebra.norm ℚ P.rF : ℝ)| ^ 2 = (P.d : ℝ) ^ 2 := by
          rw [sq_abs, ← h_norm_δ, sq_abs]
          exact_mod_cast h_sq_norm
        nlinarith [abs_nonneg (Algebra.norm ℚ P.rF : ℝ)]
      have h_norm_inv : Algebra.norm ℚ P.rF⁻¹ = (Algebra.norm ℚ P.rF)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, inv_mul_cancel₀ P.rF_ne_zero, map_one]
      have h_j₀_norm : |(Algebra.norm ℚ P.j₀ : ℝ)| = |(Algebra.norm ℚ P.rF : ℝ)|⁻¹ := by
        rw [j₀, h_norm_neg, h_norm_inv, Rat.cast_inv, abs_inv]
      rw [h_j₀_norm, h_abs_rF]
    rw [h_norm_E, Rat.cast_pow, abs_pow, h_norm_j₀_abs, inv_pow]
  have h_prod : ∏ v : P.Φ s, ‖Φ v (WeilData.j : P.E s)‖ =
      (P.d : ℝ) ^ (-(Module.finrank P.F (P.E s) : ℝ) / 2) := by
    have h_lhs_nn : 0 ≤ ∏ v : P.Φ s, ‖Φ v (WeilData.j : P.E s)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have h_rhs_nn : 0 ≤ (P.d : ℝ) ^ (-(Module.finrank P.F (P.E s) : ℝ) / 2) := by positivity
    apply (sq_eq_sq₀ h_lhs_nn h_rhs_nn).1
    rw [h_prod_sq, ← Real.rpow_natCast (P.d : ℝ), ← Real.rpow_neg hd_pos.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]
    congr 1
    ring
  have h_deg : (Core.numInfPlaces (P.E s) : ℝ) =
      (Module.finrank ℚ k : ℝ) * (Module.finrank P.F (P.E s) : ℝ) := by
    have h_nat : 2 * Core.numInfPlaces (P.E s) =
        2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
      calc 2 * Core.numInfPlaces (P.E s)
          = Module.finrank ℚ (P.E s) := (finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
        _ = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) :=
            (Module.finrank_mul_finrank ℚ P.F (P.E s)).symm
        _ = (Module.finrank ℚ k * Module.finrank k P.F) * Module.finrank P.F (P.E s) := by
            rw [Module.finrank_mul_finrank ℚ k P.F]
        _ = 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
            rw [P.finrank_k_F]; ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_left two_pos h_nat
  rw [h_prod, ← Real.rpow_mul hd_pos.le, ← Real.rpow_neg hd_pos.le]
  congr 1
  have h_fe_ne : (Module.finrank P.F (P.E s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [h_deg]
  field_simp [h_fe_ne, hnk_pos.ne']

/-- Exact conjugate norm of `s₀ = vacuumRoot P s` for EVERY `σ : ℂ →+* ℂ` and EVERY totally real
number field `k`:
`‖σ (vacuumRoot P s)‖ ^ 2 = rootDiscr (P.E s) / d ^ (1 / (2 [k : ℚ]))`. -/
lemma norm_map_vacuumRoot_sq (P : Parameters k) (s : ℕ) (σ : ℂ →+* ℂ) :
    ‖σ (vacuumRoot P s)‖ ^ 2 =
      rootDiscr (P.E s) / (P.d : ℝ) ^ ((2 * (Module.finrank ℚ k : ℝ))⁻¹) := by
  have h := WeilData.norm_map_vacuumRoot_sq (E := P.E s) σ
  change ‖σ ((chiFin (WeilData.α (E := P.E s)))⁻¹ ^ (Core.numInfPlaces (P.E s) : ℂ)⁻¹)‖ ^ 2 = _
  rw [h, prod_norm_phi_weilData_j_rpow, div_eq_mul_inv]

end New.Parameters

/-!
## Intrinsic-host coprime tight frames (`F = k(√−δ)`, every totally real `k`)

Unconditional `M`-coprime tight frames and simultaneously coprime pairs `(v₁, L₁)`, `(v₂, L₂)`
(`L₁.Coprime L₂`, `1 ∈ range v₁`) on the intrinsic CM host `F = k(√−δ)` and its cyclotomic tower
`E_s = F(ζ_{q₁})`, for every totally real number field `k` and every level `s`.
-/

section IntrinsicCoprimeFrames

open NumberField ComplexConjugate Finset Real
open scoped Classical

namespace New

section ReplacePairs

variable {E : Type} [Field E] [CMType E] [WeilData E] {I J : Type} [Fintype I] [Fintype J]

lemma finiteImage_add_mem {x y : E} (hx : finiteImage id x ∈ Ô E) (hy : finiteImage id y ∈ Ô E) :
    finiteImage id (x + y) ∈ Ô E := by
  simpa [finiteImage, mul_add] using add_mem hx hy

omit [Fintype I] in
lemma sum_mul_conj_eq_ofReal_iff (t : Finset I) (z : I → ℂ) (r : ℝ) :
    ∑ i ∈ t, z i * conj (z i) = r ↔ r = ∑ i ∈ t, ‖z i‖ ^ 2 := by
  simp [Complex.mul_conj', ← Complex.ofReal_inj, eq_comm]

/-- Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken
once. Let `pair` select disjoint pairs of members, indexed by `J`. Suppose the cross terms of all
pairs add up to `t` times the identity matrix for an integer `t`. Then `M + t` is a natural number
`L`, and the unpaired members together with the sums of the pairs are a tight frame of length
`L`. -/
lemma IsTightFrame.replace_pairs {w : I → E} {M : ℕ} [DecidableEq I] (hw : IsTightFrame w 1 M)
    (pair : J ⊕ J ↪ I) {t : ℤ}
    (h_cross : ∀ σ τ : InfinitePlace E,
      ∑ j : J, Φ σ (w (pair (.inl j))) * conj (Φ τ (w (pair (.inr j)))) +
        ∑ j : J, Φ σ (w (pair (.inr j))) * conj (Φ τ (w (pair (.inl j)))) =
          if σ = τ then (t : ℂ) else 0) :
    ∃ L : ℕ, (L : ℤ) = M + t ∧
      IsTightFrame (Sum.elim (fun i : ↥(univ.map pair)ᶜ ↦ w i)
        fun j : J ↦ w (pair (.inl j)) + w (pair (.inr j))) 1 L := by
  set v : ↥(univ.map pair)ᶜ ⊕ J → E :=
    Sum.elim (fun i ↦ w i) fun j : J ↦ w (pair (.inl j)) + w (pair (.inr j)) with hv
  have h_sum (σ τ : InfinitePlace E) :
      ∑ x, Φ σ (v x) * conj (Φ τ (v x)) = if σ = τ then ((M + t : ℤ) : ℂ) else 0 := by
    let g (i : I) : ℂ := Φ σ (w i) * conj (Φ τ (w i))
    have h_old : ∑ i, g i = if σ = τ then (M : ℂ) else 0 := by simpa using hw.sum_mul_conj σ τ
    calc ∑ x, Φ σ (v x) * conj (Φ τ (v x)) = ∑ i, g i + if σ = τ then (t : ℂ) else 0 := by
          rw [← h_cross, ← sum_compl_add_sum (univ.map pair) g, ← sum_coe_sort (univ.map pair)ᶜ]
          simp only [hv, g, sum_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add,
            add_mul, mul_add, sum_add_distrib]
          ring
      _ = _ := by rw [h_old]; split_ifs <;> simp
  -- A diagonal entry is a sum of squared absolute values.
  have h_nonneg : 0 ≤ M + t := by
    obtain ⟨σ⟩ : Nonempty (InfinitePlace E) := inferInstance
    have h_real : ((M + t : ℤ) : ℝ) = ∑ x, ‖Φ σ (v x)‖ ^ 2 :=
      (sum_mul_conj_eq_ofReal_iff univ (fun x ↦ Φ σ (v x)) _).1 (by simpa using h_sum σ σ)
    have h_cast_nonneg : (0 : ℝ) ≤ (M + t : ℤ) := by
      rw [h_real]
      positivity
    exact_mod_cast h_cast_nonneg
  lift (M : ℤ) + t to ℕ using h_nonneg with L hL
  refine ⟨L, rfl, Sum.forall.2 ⟨fun i ↦ hw.finiteImage_mem i, fun j ↦ ?_⟩, fun σ τ ↦ ?_⟩
  · exact finiteImage_add_mem (hw.finiteImage_mem _) (hw.finiteImage_mem _)
  · simpa using h_sum σ τ

end ReplacePairs

namespace Parameters

open Fintype

/-- For any symmetric positive definite rational matrix `A` and any symmetric rational matrix `C`,
there exists a positive natural number `K` such that `K • A - C` is symmetric positive definite. -/
private lemma exists_rat_posDef_smul_sub {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℚ}
    (hA_symm : A.IsSymm) (hA_pos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (A.mulVec v))
    (hC_symm : C.IsSymm) :
    ∃ K : ℕ, 0 < K ∧ ((K : ℚ) • A - C).IsSymm ∧
      ∀ v : Fin n → ℚ, v ≠ 0 → 0 < dotProduct v (((K : ℚ) • A - C).mulVec v) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, Nat.one_pos, by ext i; exact Fin.elim0 i, fun v hv ↦ absurd (funext fun i ↦ Fin.elim0 i) hv⟩
  obtain ⟨d, u, hd, hA_eq⟩ := exists_rat_posDef_sum_rankOne hA_symm hA_pos
  let U : Matrix (Fin n) (Fin n) ℚ := Matrix.of u
  have hU_det : U.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv, hUv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h_uv (l : Fin n) : u l ⬝ᵥ v = 0 := by simpa [U, Matrix.mulVec] using congrFun hUv l
    have h_app (i : Fin n) : A.mulVec v i = 0 := by
      have h1 : A.mulVec v i = ∑ l, d l * (u l ⬝ᵥ v) * u l i := by
        simp only [Matrix.mulVec, dotProduct, hA_eq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]; exact Finset.sum_eq_zero fun l _ ↦ by rw [h_uv l, mul_zero, zero_mul]
    exact (hA_pos v hv).ne' (by simp [dotProduct, h_app])
  let V : Matrix (Fin n) (Fin n) ℚ := U⁻¹
  have hVU : V * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.2 hU_det)
  let M : Matrix (Fin n) (Fin n) ℚ := V.transpose * C * V
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let a_min : ℚ := (Finset.univ.image d).min' (Finset.univ_nonempty.image d)
  have ha_min_pos : 0 < a_min := by
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1
      (Finset.min'_mem (Finset.univ.image d) (Finset.univ_nonempty.image d))
    simpa only [a_min, ← hl] using hd l
  have ha_min_le (l : Fin n) : a_min ≤ d l :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem d (Finset.mem_univ l))
  let B_M : ℚ := ∑ i : Fin n, ∑ j : Fin n, |M i j|
  let K : ℕ := Nat.floor (B_M / a_min) + 1
  have hK_gt : B_M < (K : ℚ) * a_min :=
    (div_lt_iff₀ ha_min_pos).1 (by simpa [K] using Nat.lt_floor_add_one (B_M / a_min))
  refine ⟨K, Nat.succ_pos _, ?_, fun v hv ↦ ?_⟩
  · ext i j
    rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, hA_symm.apply j i, hC_symm.apply j i]
  · let w : Fin n → ℚ := U.mulVec v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by
      have := congrArg V.mulVec hw0; simpa [w, Matrix.mulVec_mulVec, hVU] using this)
    have hv_eq : V.mulVec w = v := by simp [w, Matrix.mulVec_mulVec, hVU]
    have hw_sq_pos : 0 < ∑ l : Fin n, w l ^ 2 := by
      obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 hw_ne
      exact Finset.sum_pos' (fun l _ ↦ sq_nonneg (w l)) ⟨l₀, Finset.mem_univ l₀, sq_pos_of_ne_zero hl₀⟩
    have hA_val : dotProduct v (A.mulVec v) = ∑ l : Fin n, d l * w l ^ 2 := by
      have h_app (i : Fin n) : A.mulVec v i = ∑ l, d l * w l * u l i := by
        simp only [Matrix.mulVec, dotProduct, hA_eq, Finset.sum_mul, Finset.mul_sum, w, U,
          Matrix.of_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [dotProduct, h_app, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h_w : w l = ∑ i, u l i * v i := rfl
      calc ∑ x, v x * (d l * w l * u l x)
          = (d l * w l) * ∑ x, u l x * v x := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = d l * w l ^ 2 := by rw [← h_w, sq, mul_assoc]
    have hA_ge : a_min * ∑ l : Fin n, w l ^ 2 ≤ dotProduct v (A.mulVec v) := by
      rw [hA_val, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (ha_min_le l) (sq_nonneg _)
    have hC_val : dotProduct v (C.mulVec v) = dotProduct w (M.mulVec w) := by
      have h1 : dotProduct (V.mulVec w) (C.mulVec (V.mulVec w)) =
          ∑ x, ∑ x_1, ∑ x_2, ∑ i, w i * (V x i * C x x_1 * V x_1 x_2 * w x_2) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : dotProduct w (M.mulVec w) =
          ∑ i, ∑ x_2, ∑ x_1, ∑ x, w i * (V x i * C x x_1 * V x_1 x_2 * w x_2) := by
        simp only [M, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
      rw [← hv_eq, h1, h2]
      have swap3 (f : Fin n → Fin n → Fin n → ℚ) :
          ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun x_1 _ ↦ swap3 _).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    have hC_le : dotProduct v (C.mulVec v) ≤ B_M * ∑ l : Fin n, w l ^ 2 := by
      rw [hC_val]
      have h_expand : dotProduct w (M.mulVec w) = ∑ i : Fin n, ∑ j : Fin n, M i j * (w i * w j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h_expand]
      calc ∑ i, ∑ j, M i j * (w i * w j)
          ≤ ∑ i, ∑ j, |M i j| * (∑ l, w l ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have h_ab : w i * w j ≤ (w i ^ 2 + w j ^ 2) / 2 := by
                have hsq : 0 ≤ (w i - w j) ^ 2 := sq_nonneg _
                linarith only [hsq]
              have h_neg : -(w i * w j) ≤ (w i ^ 2 + w j ^ 2) / 2 := by
                have hsq : 0 ≤ (w i + w j) ^ 2 := sq_nonneg _
                linarith only [hsq]
              have h_abs : |w i * w j| ≤ ∑ l, w l ^ 2 := by
                have hi := Finset.single_le_sum (fun l _ ↦ sq_nonneg (w l)) (Finset.mem_univ i)
                have hj := Finset.single_le_sum (fun l _ ↦ sq_nonneg (w l)) (Finset.mem_univ j)
                exact (abs_le.2 ⟨by linarith only [h_neg], h_ab⟩).trans (by linarith only [hi, hj])
              calc M i j * (w i * w j) ≤ |M i j * (w i * w j)| := le_abs_self _
                _ = |M i j| * |w i * w j| := abs_mul _ _
                _ ≤ |M i j| * ∑ l, w l ^ 2 := mul_le_mul_of_nonneg_left h_abs (abs_nonneg _)
        _ = B_M * ∑ l, w l ^ 2 := by simp only [B_M, Finset.sum_mul]
    have h_mul : dotProduct v (((K : ℚ) • A - C).mulVec v) =
        (K : ℚ) * dotProduct v (A.mulVec v) - dotProduct v (C.mulVec v) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [h_mul]
    have h_strict : B_M * ∑ l, w l ^ 2 < (K : ℚ) * (a_min * ∑ l, w l ^ 2) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hK_gt hw_sq_pos
    have hK_nonneg : (0 : ℚ) ≤ K := Nat.cast_nonneg K
    have hKA : (K : ℚ) * (a_min * ∑ l, w l ^ 2) ≤ (K : ℚ) * dotProduct v (A.mulVec v) :=
      mul_le_mul_of_nonneg_left hA_ge hK_nonneg
    linarith only [hC_le, h_strict, hKA]

/-- Clear denominators of a rational positive-definite decomposition `∑ d_l u_l u_lᵀ`. -/
private lemma exists_nat_mul_sum_int_rankOne {f : ℕ} {d : Fin f → ℚ} {u : Fin f → Fin f → ℚ}
    (hd : ∀ l, 0 < d l) :
    ∃ (Q₀ : ℕ) (m : Fin f → ℕ) (v : Fin f → Fin f → ℤ),
      0 < Q₀ ∧ ∀ i j : Fin f,
        (Q₀ : ℚ) * (∑ l : Fin f, d l * (u l i * u l j)) =
          ∑ l : Fin f, (m l : ℚ) * ((v l i : ℚ) * (v l j : ℚ)) := by
  let D : ℕ := ∏ l : Fin f, ∏ i : Fin f, (u l i).den
  have hD_pos : 0 < D := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  let v : Fin f → Fin f → ℤ := fun l i ↦ (u l i).num * (D / (u l i).den : ℕ)
  have hv_eq (l i : Fin f) : (v l i : ℚ) = (D : ℚ) * u l i := by
    have hdvd1 : (u l i).den ∣ ∏ j : Fin f, (u l j).den :=
      Finset.dvd_prod_of_mem (fun j ↦ (u l j).den) (Finset.mem_univ i)
    have hdvd2 : (∏ j : Fin f, (u l j).den) ∣ D :=
      Finset.dvd_prod_of_mem (fun l' ↦ ∏ j : Fin f, (u l' j).den) (Finset.mem_univ l)
    have hD_cast : ((D / (u l i).den : ℕ) : ℚ) = (D : ℚ) / (u l i).den :=
      Nat.cast_div (hdvd1.trans hdvd2) (mod_cast (Rat.den_pos _).ne')
    calc (v l i : ℚ) = (u l i).num * ((D : ℚ) / (u l i).den) := by
            simp only [v, Int.cast_mul, Int.cast_natCast, hD_cast]
      _ = (D : ℚ) * ((u l i).num / (u l i).den) := by ring
      _ = (D : ℚ) * u l i := by rw [Rat.num_div_den]
  let Q₁ : ℕ := ∏ l : Fin f, (d l).den
  have hQ₁_pos : 0 < Q₁ := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  let m : Fin f → ℕ := fun l ↦ (d l).num.natAbs * (Q₁ / (d l).den)
  have hm_eq (l : Fin f) : (m l : ℚ) = (Q₁ : ℚ) * d l := by
    have hdvd : (d l).den ∣ Q₁ := Finset.dvd_prod_of_mem (fun l' ↦ (d l').den) (Finset.mem_univ l)
    have hQ₁_cast : ((Q₁ / (d l).den : ℕ) : ℚ) = (Q₁ : ℚ) / (d l).den :=
      Nat.cast_div hdvd (mod_cast (Rat.den_pos _).ne')
    have hnum_eq : ((d l).num.natAbs : ℚ) = ((d l).num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.2 (hd l).le)]
    calc (m l : ℚ) = (d l).num * ((Q₁ : ℚ) / (d l).den) := by
            simp only [m, Nat.cast_mul, hnum_eq, hQ₁_cast]
      _ = (Q₁ : ℚ) * ((d l).num / (d l).den) := by ring
      _ = (Q₁ : ℚ) * d l := by rw [Rat.num_div_den]
  refine ⟨Q₁ * (D * D), m, v, mul_pos hQ₁_pos (mul_pos hD_pos hD_pos), fun i j ↦ ?_⟩
  simp only [Nat.cast_mul, Finset.mul_sum, hv_eq, hm_eq]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Shared real-matrix completion lemma for both `kBase` and `maximalRealSubfield (P.E s)`:
given `B : Matrix Φ (Fin f) ℝ` with `H.map (algebraMap ℚ ℝ) = Bᵀ * B` symmetric positive definite
over `ℚ` and `N_t : ℚ`, constructs integer vectors `v` and positive `K, Q₀` such that
`B H⁻¹ Bᵀ = 1` and `Q₀ (B Bᵀ + N_t (B H⁻¹)(B H⁻¹)ᵀ) + ∑ m_l (v_l B)(v_l B)ᵀ = Q₀ K I`. -/
private lemma exists_real_frame_completion {Φ : Type} [Fintype Φ] [DecidableEq Φ] {f : ℕ}
    (hf : Fintype.card Φ = f) {B : Matrix Φ (Fin f) ℝ} {H : Matrix (Fin f) (Fin f) ℚ}
    (hH_symm : H.IsSymm) (hH_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (H.mulVec v))
    (hH_map : H.map (algebraMap ℚ ℝ) = B.transpose * B) (N_t : ℚ) :
    ∃ (K Q₀ : ℕ) (m : Fin f → ℕ) (v : Fin f → Fin f → ℤ),
      0 < K ∧ 0 < Q₀ ∧
      (∀ σ τ : Φ, ∑ i : Fin f, B σ i * (∑ j : Fin f, (H⁻¹ i j : ℝ) * B τ j) =
        if σ = τ then 1 else 0) ∧
      (∀ σ τ : Φ,
        (Q₀ : ℝ) * (∑ i : Fin f, B σ i * B τ i +
          (N_t : ℝ) * ∑ i : Fin f, (∑ j : Fin f, (H⁻¹ i j : ℝ) * B σ j) *
            (∑ j : Fin f, (H⁻¹ i j : ℝ) * B τ j)) +
        ∑ l : Fin f, (m l : ℝ) * (∑ i : Fin f, (v l i : ℝ) * B σ i) *
          (∑ j : Fin f, (v l j : ℝ) * B τ j) =
        if σ = τ then ((Q₀ * K : ℕ) : ℝ) else 0) := by
  have hH_det : H.det ≠ 0 := fun hdet ↦ by
    obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact (hH_pos v hv).ne' (by simp [hHv])
  let G : Matrix (Fin f) (Fin f) ℚ := H⁻¹
  have hHG : H * G = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.2 hH_det)
  have hGH : G * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH_det)
  have hG_symm : G.IsSymm := by
    have h1 : G.transpose * H = 1 := by
      have := congrArg Matrix.transpose hHG
      rwa [Matrix.transpose_mul, Matrix.transpose_one, hH_symm.eq] at this
    calc G.transpose = G.transpose * (H * G) := by rw [hHG, Matrix.mul_one]
      _ = (G.transpose * H) * G := by rw [Matrix.mul_assoc]
      _ = G := by rw [h1, Matrix.one_mul]
  have hG_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (G.mulVec v) := fun v hv ↦ by
    have hGv : G.mulVec v ≠ 0 := fun h0 ↦ hv (by
      have := congrArg H.mulVec h0; simpa [Matrix.mulVec_mulVec, hHG] using this)
    have h_eq : dotProduct v (G.mulVec v) = dotProduct (G.mulVec v) (H.mulVec (G.mulVec v)) := by
      rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec, dotProduct_comm]
    rw [h_eq]; exact hH_pos _ hGv
  have hBGB : B * G.map (algebraMap ℚ ℝ) * B.transpose = 1 := by
    have hB_left : (G.map (algebraMap ℚ ℝ) * B.transpose) * B = 1 := by
      rw [Matrix.mul_assoc, ← hH_map, ← Matrix.map_mul, hGH,
        Matrix.map_one _ (map_zero _) (map_one _)]
    let e : Φ ≃ Fin f := (Fintype.equivFin Φ).trans (finCongr hf)
    let B' : Matrix (Fin f) (Fin f) ℝ := B.submatrix e.symm id
    let C' : Matrix (Fin f) (Fin f) ℝ := (G.map (algebraMap ℚ ℝ) * B.transpose).submatrix id e.symm
    have hCB' : C' * B' = 1 := by
      ext i j
      have h := congrFun (congrFun hB_left i) j
      simp only [C', B', Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h ⊢
      exact (e.symm.sum_comp _).trans h
    have hBC' : B' * C' = 1 := mul_eq_one_comm.1 hCB'
    ext σ τ
    have h := congrFun (congrFun hBC' (e σ)) (e τ)
    simp only [B', C', Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      Matrix.one_apply, e.apply_eq_iff_eq] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
    exact h
  let C_mat : Matrix (Fin f) (Fin f) ℚ := 1 + N_t • (G * G)
  have hC_symm : C_mat.IsSymm := by
    ext i j
    simp only [C_mat, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.mul_apply, eq_comm (a := j)]
    congr 2
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hG_symm.apply j l, hG_symm.apply l i, mul_comm]
  obtain ⟨K, hK_pos, hM_symm, hM_pos⟩ := exists_rat_posDef_smul_sub hG_symm hG_pos hC_symm
  obtain ⟨d_comp, u_comp, hd_comp, hM_eq⟩ := exists_rat_posDef_sum_rankOne hM_symm hM_pos
  obtain ⟨Q₀, m, v, hQ₀_pos, hQ₀_eq⟩ := exists_nat_mul_sum_int_rankOne hd_comp
  have h_G_sum (σ τ : Φ) :
      ∑ i : Fin f, ∑ j : Fin f, (G i j : ℝ) * B σ i * B τ j = if σ = τ then 1 else 0 := by
    have h_entry := congrFun (congrFun hBGB σ) τ
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply,
      eq_ratCast] at h_entry
    rw [← h_entry]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨K, Q₀, m, v, hK_pos, hQ₀_pos, fun σ τ ↦ ?_, fun σ τ ↦ ?_⟩
  · rw [← h_G_sum σ τ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have h_mat_eq (i j : Fin f) :
        (Q₀ : ℝ) * (C_mat i j : ℝ) + ∑ l : Fin f, (m l : ℝ) * ((v l i : ℝ) * (v l j : ℝ)) =
        ((Q₀ * K : ℕ) : ℝ) * (G i j : ℝ) := by
      have hq : (Q₀ : ℚ) * (((K : ℚ) • G - C_mat) i j) =
          ∑ l : Fin f, (m l : ℚ) * ((v l i : ℚ) * (v l j : ℚ)) := by
        have h1 : ((K : ℚ) • G - C_mat) i j = ∑ l : Fin f, d_comp l * (u_comp l i * u_comp l j) := by
          rw [hM_eq i j]
          exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
        rw [h1]; exact hQ₀_eq i j
      have hq' := congrArg (algebraMap ℚ ℝ) hq
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_sub, map_sum,
        eq_ratCast, Rat.cast_natCast, Rat.cast_intCast] at hq'
      push_cast; linarith only [hq']
    have h_d_sum :
        (N_t : ℝ) * ∑ l : Fin f, (∑ i : Fin f, (G l i : ℝ) * B σ i) *
            (∑ j : Fin f, (G l j : ℝ) * B τ j) =
        ∑ i : Fin f, ∑ j : Fin f, ((N_t : ℝ) * ((G * G) i j : ℝ)) * B σ i * B τ j := by
      simp_rw [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
      rw [Finset.mul_sum]
      calc ∑ l, (N_t : ℝ) * ((∑ i, (G l i : ℝ) * B σ i) * (∑ j, (G l j : ℝ) * B τ j))
          = ∑ l, ∑ i, ∑ j, ((N_t : ℝ) * ((G i l : ℝ) * (G l j : ℝ))) * B σ i * B τ j := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hG_symm.apply i l]; ring
        _ = ∑ i, ∑ j, ∑ l, ((N_t : ℝ) * ((G i l : ℝ) * (G l j : ℝ))) * B σ i * B τ j := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    have h_C_sum :
        ∑ i : Fin f, B σ i * B τ i +
        (N_t : ℝ) * ∑ l : Fin f, (∑ i : Fin f, (G l i : ℝ) * B σ i) *
            (∑ j : Fin f, (G l j : ℝ) * B τ j) =
        ∑ i : Fin f, ∑ j : Fin f, (C_mat i j : ℝ) * B σ i * B τ j := by
      rw [h_d_sum]
      have h_id : ∑ i : Fin f, B σ i * B τ i =
          ∑ i : Fin f, ∑ j : Fin f, ((if i = j then (1 : ℚ) else 0) : ℝ) * B σ i * B τ j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h_inner : ∑ j : Fin f, ((if i = j then (1 : ℚ) else 0) : ℝ) * B σ i * B τ j =
            ∑ j : Fin f, if j = i then B σ i * B τ j else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
        rw [h_inner, Finset.sum_ite_eq']
        simp
      rw [h_id, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [C_mat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Rat.cast_add, Rat.cast_mul, add_mul]
      split_ifs <;> simp
    have h_v_sum :
        ∑ l : Fin f, (m l : ℝ) * (∑ i : Fin f, (v l i : ℝ) * B σ i) *
            (∑ j : Fin f, (v l j : ℝ) * B τ j) =
        ∑ i : Fin f, ∑ j : Fin f, (∑ l : Fin f, (m l : ℝ) * ((v l i : ℝ) * (v l j : ℝ))) *
            B σ i * B τ j := by
      calc ∑ l, (m l : ℝ) * (∑ i, (v l i : ℝ) * B σ i) * (∑ j, (v l j : ℝ) * B τ j)
          = ∑ l, ∑ i, ∑ j, (m l : ℝ) * ((v l i : ℝ) * (v l j : ℝ)) * B σ i * B τ j := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              have hml : (m l : ℝ) * ∑ i, (v l i : ℝ) * B σ i =
                  ∑ i, (m l : ℝ) * ((v l i : ℝ) * B σ i) := Finset.mul_sum _ _ _
              rw [hml, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i, ∑ j, ∑ l, (m l : ℝ) * ((v l i : ℝ) * (v l j : ℝ)) * B σ i * B τ j := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [h_C_sum, h_v_sum]
    have h_rhs : (if σ = τ then ((Q₀ * K : ℕ) : ℝ) else 0) =
        ((Q₀ * K : ℕ) : ℝ) * (if σ = τ then (1 : ℝ) else 0) := by split_ifs <;> simp
    rw [h_rhs, ← h_G_sum σ τ, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination B σ i * B τ j * h_mat_eq i j

/-- Complex Hermitian matrix completion lemma for arbitrary CM fields: given
`E_mat : Matrix Φ (Fin f) ℂ` whose Hermitian Gram matrix `E_matᴴ * E_mat` is the image of a
symmetric positive-definite rational matrix `G_t : Matrix (Fin f) (Fin f) ℚ`, constructs integer
combination vectors `v` and positive `K, Q₀` such that
`Q₀ (E_mat * E_matᴴ) + ∑ m_l (E_mat v_l)(E_mat v_l)ᴴ = Q₀ K I`. -/
private lemma exists_complex_frame_completion {Φ : Type} [Fintype Φ] [DecidableEq Φ] {f : ℕ}
    (hf : Fintype.card Φ = f) {E_mat : Matrix Φ (Fin f) ℂ} {G_t : Matrix (Fin f) (Fin f) ℚ}
    (hGt_symm : G_t.IsSymm) (hGt_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (G_t.mulVec v))
    (hGt_map : G_t.map (algebraMap ℚ ℂ) = E_mat.conjTranspose * E_mat) :
    ∃ (K Q₀ : ℕ) (m : Fin f → ℕ) (v : Fin f → Fin f → ℤ),
      0 < K ∧ 0 < Q₀ ∧
      ∀ σ τ : Φ,
        (Q₀ : ℂ) * (∑ i : Fin f, E_mat σ i * conj (E_mat τ i)) +
        ∑ l : Fin f, (m l : ℂ) * (∑ i : Fin f, (v l i : ℂ) * E_mat σ i) *
          conj (∑ j : Fin f, (v l j : ℂ) * E_mat τ j) =
        if σ = τ then ((Q₀ * K : ℕ) : ℂ) else 0 := by
  have hGt_det : G_t.det ≠ 0 := fun hdet ↦ by
    obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact (hGt_pos v hv).ne' (by simp [hGv])
  let G : Matrix (Fin f) (Fin f) ℚ := G_t⁻¹
  have hGtG : G_t * G = 1 := Matrix.mul_nonsing_inv G_t (isUnit_iff_ne_zero.2 hGt_det)
  have hGGt : G * G_t = 1 := Matrix.nonsing_inv_mul G_t (isUnit_iff_ne_zero.2 hGt_det)
  have hG_symm : G.IsSymm := by
    have h1 : G.transpose * G_t = 1 := by
      have := congrArg Matrix.transpose hGtG
      rwa [Matrix.transpose_mul, Matrix.transpose_one, hGt_symm.eq] at this
    calc G.transpose = G.transpose * (G_t * G) := by rw [hGtG, Matrix.mul_one]
      _ = (G.transpose * G_t) * G := by rw [Matrix.mul_assoc]
      _ = G := by rw [h1, Matrix.one_mul]
  have hG_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (G.mulVec v) := fun v hv ↦ by
    have hGv : G.mulVec v ≠ 0 := fun h0 ↦ hv (by
      have := congrArg G_t.mulVec h0; simpa [Matrix.mulVec_mulVec, hGtG] using this)
    have h_eq : dotProduct v (G.mulVec v) = dotProduct (G.mulVec v) (G_t.mulVec (G.mulVec v)) := by
      rw [Matrix.mulVec_mulVec, hGtG, Matrix.one_mulVec, dotProduct_comm]
    rw [h_eq]; exact hGt_pos _ hGv
  have hEGE : E_mat * G.map (algebraMap ℚ ℂ) * E_mat.conjTranspose = 1 := by
    have hE_left : (G.map (algebraMap ℚ ℂ) * E_mat.conjTranspose) * E_mat = 1 := by
      rw [Matrix.mul_assoc, ← hGt_map, ← Matrix.map_mul, hGGt,
        Matrix.map_one _ (map_zero _) (map_one _)]
    let e : Φ ≃ Fin f := (Fintype.equivFin Φ).trans (finCongr hf)
    let E' : Matrix (Fin f) (Fin f) ℂ := E_mat.submatrix e.symm id
    let C' : Matrix (Fin f) (Fin f) ℂ :=
      (G.map (algebraMap ℚ ℂ) * E_mat.conjTranspose).submatrix id e.symm
    have hCE' : C' * E' = 1 := by
      ext i j
      have h := congrFun (congrFun hE_left i) j
      simp only [C', E', Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h ⊢
      exact (e.symm.sum_comp _).trans h
    have hEC' : E' * C' = 1 := mul_eq_one_comm.1 hCE'
    ext σ τ
    have h := congrFun (congrFun hEC' (e σ)) (e τ)
    simp only [E', C', Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      Matrix.one_apply, e.apply_eq_iff_eq] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
    exact h
  obtain ⟨K, hK_pos, hM_symm, hM_pos⟩ := exists_rat_posDef_smul_sub hG_symm hG_pos Matrix.isSymm_one
  obtain ⟨d_comp, u_comp, hd_comp, hM_eq⟩ := exists_rat_posDef_sum_rankOne hM_symm hM_pos
  obtain ⟨Q₀, m, v, hQ₀_pos, hQ₀_eq⟩ := exists_nat_mul_sum_int_rankOne hd_comp
  have h_G_sum (σ τ : Φ) :
      ∑ i : Fin f, ∑ j : Fin f, (G i j : ℂ) * E_mat σ i * conj (E_mat τ j) =
        if σ = τ then 1 else 0 := by
    have h_entry := congrFun (congrFun hEGE σ) τ
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      eq_ratCast] at h_entry
    rw [← h_entry]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.star_def]; ring
  refine ⟨K, Q₀, m, v, hK_pos, hQ₀_pos, fun σ τ ↦ ?_⟩
  have h_mat_eq (i j : Fin f) :
      (Q₀ : ℂ) * ((if i = j then (1 : ℚ) else 0 : ℚ) : ℂ) +
        ∑ l : Fin f, (m l : ℂ) * ((v l i : ℂ) * (v l j : ℂ)) =
      ((Q₀ * K : ℕ) : ℂ) * (G i j : ℂ) := by
    have hq : (Q₀ : ℚ) * (((K : ℚ) • G - (1 : Matrix (Fin f) (Fin f) ℚ)) i j) =
        ∑ l : Fin f, (m l : ℚ) * ((v l i : ℚ) * (v l j : ℚ)) := by
      have h1 : ((K : ℚ) • G - (1 : Matrix (Fin f) (Fin f) ℚ)) i j =
          ∑ l : Fin f, d_comp l * (u_comp l i * u_comp l j) := by
        rw [hM_eq i j]
        exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
      rw [h1]; exact hQ₀_eq i j
    have hq' := congrArg (algebraMap ℚ ℂ) hq
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_mul,
      map_sub, map_sum, eq_ratCast, Rat.cast_natCast, Rat.cast_intCast] at hq'
    push_cast; linear_combination -hq'
  have h_id_sum :
      ∑ i : Fin f, E_mat σ i * conj (E_mat τ i) =
      ∑ i : Fin f, ∑ j : Fin f, ((if i = j then (1 : ℚ) else 0 : ℚ) : ℂ) *
        E_mat σ i * conj (E_mat τ j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_inner :
        ∑ j : Fin f, ((if i = j then (1 : ℚ) else 0 : ℚ) : ℂ) * E_mat σ i * conj (E_mat τ j) =
        ∑ j : Fin f, if j = i then E_mat σ i * conj (E_mat τ j) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
    rw [h_inner, Finset.sum_ite_eq']
    simp
  have h_v_sum :
      ∑ l : Fin f, (m l : ℂ) * (∑ i : Fin f, (v l i : ℂ) * E_mat σ i) *
          conj (∑ j : Fin f, (v l j : ℂ) * E_mat τ j) =
      ∑ i : Fin f, ∑ j : Fin f, (∑ l : Fin f, (m l : ℂ) * ((v l i : ℂ) * (v l j : ℂ))) *
          E_mat σ i * conj (E_mat τ j) := by
    calc ∑ l, (m l : ℂ) * (∑ i, (v l i : ℂ) * E_mat σ i) *
            conj (∑ j, (v l j : ℂ) * E_mat τ j)
        = ∑ l, ∑ i, ∑ j, (m l : ℂ) * ((v l i : ℂ) * (v l j : ℂ)) *
            E_mat σ i * conj (E_mat τ j) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [map_sum]
            have hml : (m l : ℂ) * ∑ i, (v l i : ℂ) * E_mat σ i =
                ∑ i, (m l : ℂ) * ((v l i : ℂ) * E_mat σ i) := Finset.mul_sum _ _ _
            rw [hml, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [map_mul, map_intCast]; ring
      _ = ∑ i, ∑ j, ∑ l, (m l : ℂ) * ((v l i : ℂ) * (v l j : ℂ)) *
            E_mat σ i * conj (E_mat τ j) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [h_id_sum, h_v_sum, Finset.mul_sum]
  have h_rhs : (if σ = τ then ((Q₀ * K : ℕ) : ℂ) else 0) =
      ((Q₀ * K : ℕ) : ℂ) * (if σ = τ then (1 : ℂ) else 0) := by split_ifs <;> simp
  rw [h_rhs, ← h_G_sum σ τ, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination E_mat σ i * conj (E_mat τ j) * h_mat_eq i j

/-- Adjugate norm complement in the ring of integers `𝓞 k` of any number field `k`: for every
`u : 𝓞 k`, there exists `a : 𝓞 k` with `a * u = (Algebra.norm ℤ u : 𝓞 k)`. -/
private lemma exists_normComplement_mul_eq_norm_int {k : Type} [Field k] [NumberField k]
    (u : 𝓞 k) :
    ∃ a : 𝓞 k, a * u = (Algebra.norm ℤ u : 𝓞 k) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 k)
  let A := LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) u)
  let adjMap : 𝓞 k →ₗ[ℤ] 𝓞 k := (LinearMap.toMatrix b b).symm A.adjugate
  refine ⟨adjMap 1, ?_⟩
  have hcomp : Algebra.lmul ℤ (𝓞 k) u ∘ₗ adjMap = (Algebra.norm ℤ u : ℤ) • LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearEquiv.apply_symm_apply, Matrix.mul_adjugate,
      map_smul, LinearMap.toMatrix_id, Algebra.norm_apply, LinearMap.det_toMatrix b]
  have h1 := congrArg (fun f : 𝓞 k →ₗ[ℤ] 𝓞 k ↦ f 1) hcomp
  simpa [mul_comm, zsmul_eq_mul] using h1

/-- If `u ≡ 1 (mod p 𝓞 k)` for every prime `p ∣ M`, then `Algebra.norm ℤ u` is coprime to `M`. -/
private lemma coprime_natAbs_norm_int_of_forall_prime_dvd_sub_one
    {k : Type} [Field k] [NumberField k] {M : ℕ} {u : 𝓞 k}
    (hu : ∀ p : ℕ, p.Prime → p ∣ M → (p : 𝓞 k) ∣ u - 1) :
    M.Coprime (Algebra.norm ℤ u).natAbs := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpM : p ∣ M := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ (Algebra.norm ℤ u).natAbs := hpdvd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨v, hv⟩ := hu p hp hpM
  have hu_eq : u = 1 + (p : 𝓞 k) * v := eq_add_of_sub_eq' hv
  have hlmul : Algebra.lmul ℤ (𝓞 k) u = LinearMap.id + (p : ℤ) • Algebra.lmul ℤ (𝓞 k) v := by
    ext x
    simp [hu_eq, mul_assoc, zsmul_eq_mul]
  let b := Module.Free.chooseBasis ℤ (𝓞 k)
  let A := LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) u)
  have hA : A = 1 + (p : ℤ) • LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) v) := by
    dsimp only [A]
    rw [hlmul, map_add, map_smul, LinearMap.toMatrix_id]
  have hA_map : (Int.castRingHom (ZMod p)).mapMatrix A = 1 := by
    have h0 : (p : ℤ) • (Int.castRingHom (ZMod p)).mapMatrix
        (LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) v)) = 0 := by
      ext i j
      simp [Matrix.smul_apply, zsmul_eq_mul, ZMod.natCast_self]
    rw [hA, map_add, map_one, map_zsmul, h0, add_zero]
  have hdet_one : ((Algebra.norm ℤ u : ℤ) : ZMod p) = 1 := by
    rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b]
    change (Int.castRingHom (ZMod p)) A.det = 1
    rw [RingHom.map_det, hA_map, Matrix.det_one]
  have hdet_zero : ((Algebra.norm ℤ u : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 hpn)
  have : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero (hdet_one.symm.trans hdet_zero)

/-- Given a `ℤ`-basis `b_int` of `𝓞 (maximalRealSubfield E)` with real embedding matrix `B`, Gram
matrix `H`, trace-dual `d_vec`, and ANY nonzero multiplier `t : E` with integer trace
`t + star t = z` coprime to a positive modulus `M` such that `(star t) * d_vec i` has integral
finite image, construct an `M`-coprime tight frame on `E` (host-independent: works for ANY CM field
`E` with `[WeilData E]` and `α⁻¹ ∈ Ô E`, without assuming constant norm `‖Φ σ t‖²`). -/
private lemma exists_coprime_isTightFrame_of_t {E : Type} [Field E] [CMType E] [WeilData E]
    (h_alpha_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E) {M f : ℕ} (hM : 0 < M)
    (hf : Fintype.card (InfinitePlace E) = f)
    {b_int : Module.Basis (Fin f) ℤ (𝓞 (maximalRealSubfield E))}
    (hb_li : LinearIndependent ℚ (fun i : Fin f ↦ (b_int i : maximalRealSubfield E)))
    {B : Matrix (InfinitePlace E) (Fin f) ℝ} {H : Matrix (Fin f) (Fin f) ℚ}
    (hB : ∀ σ i, B σ i = (Φ σ ((b_int i : maximalRealSubfield E) : E)).re)
    (hH_symm : H.IsSymm) (hH_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (H.mulVec v))
    (hH_map : H.map (algebraMap ℚ ℝ) = B.transpose * B)
    (t : E) (ht : t ≠ 0) (z : ℤ) (hz : t + star t = (z : E))
    (hz_cop : M.Coprime z.natAbs)
    (he_mem : ∀ i : Fin f,
      finiteImage id (star t *
        ((∑ j : Fin f, H⁻¹ i j • (b_int j : maximalRealSubfield E) :
          maximalRealSubfield E) : E)) ∈ Ô E) :
    ∃ L : ℕ, M.Coprime L ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → E), IsTightFrame v 1 L := by
  classical
  let Eplus := maximalRealSubfield E
  let b : Fin f → Eplus := fun i ↦ (b_int i : Eplus)
  let d_vec : Fin f → Eplus := fun i ↦ ∑ j : Fin f, H⁻¹ i j • b j
  have h_real (σ : InfinitePlace E) (x : Eplus) : (Φ σ (x : E)).im = 0 := by
    have hstar : star (x : E) = x := mem_maximalRealSubfield_iff_star_eq.1 x.2
    exact Complex.conj_eq_iff_im.1 (by simpa [hstar] using (map_star_complex (Φ σ) (x : E)).symm)
  have h_coe_re (σ : InfinitePlace E) (x : Eplus) : ((Φ σ (x : E)).re : ℂ) = Φ σ (x : E) :=
    Complex.ext rfl (by simp [h_real σ x])
  have h_fi_int (y : 𝓞 E) : finiteImage id (y : E) ∈ Ô E :=
    mul_mem h_alpha_inv (algebraMap_mem_Ô.2 y.2)
  let e_vec : Fin f → E := fun i ↦ star t * (d_vec i : E)
  let e_signed : Fin f → E := fun i ↦ if 0 ≤ z then e_vec i else -e_vec i
  obtain ⟨K_b, Q_b, m_b, v_b, -, hQb_pos, h_cross, h_comp_b⟩ :=
    exists_real_frame_completion hf hH_symm hH_pos hH_map 0
  let E_mat : Matrix (InfinitePlace E) (Fin f) ℂ := Matrix.of fun σ i ↦ Φ σ (e_vec i)
  let G_t : Matrix (Fin f) (Fin f) ℚ :=
    Matrix.of fun i j ↦ Algebra.trace ℚ E (t * star t * (d_vec i : E) * (d_vec j : E)) / 2
  have hGt_symm : G_t.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, G_t, Matrix.of_apply]; ring_nf
  have hGt_map : G_t.map (algebraMap ℚ ℂ) = E_mat.conjTranspose * E_mat := by
    ext i j
    simp only [Matrix.map_apply, G_t, E_mat, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
    have h_tr_c : ((Algebra.trace ℚ E (t * star t * (d_vec i : E) * (d_vec j : E)) : ℚ) : ℂ) =
        2 * ∑ σ : InfinitePlace E,
          (Φ σ (t * star t * (d_vec i : E) * (d_vec j : E))).re := by
      have h_r := trace_eq_sum_Φ (t * star t * (d_vec i : E) * (d_vec j : E))
      rw [← Finset.mul_sum] at h_r
      exact_mod_cast h_r
    rw [h_tr_c, mul_div_cancel_left₀ _ two_ne_zero]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h_prod_eq : star (Φ σ (e_vec i)) * Φ σ (e_vec j) =
        Φ σ (t * star t * (d_vec i : E) * (d_vec j : E)) := by
      have h_di : star (d_vec i : E) = (d_vec i : E) :=
        mem_maximalRealSubfield_iff_star_eq.1 (d_vec i).2
      have h_star_e : star (Φ σ (e_vec i)) = Φ σ (t * (d_vec i : E)) := by
        dsimp only [e_vec]
        rw [← map_star_complex, star_mul', star_star, h_di, mul_comm]
      rw [h_star_e]
      dsimp only [e_vec]
      rw [← map_mul]
      congr 1; ring
    have h_im_zero : (Φ σ (t * star t * (d_vec i : E) * (d_vec j : E))).im = 0 := by
      have h_star_eq : star (t * star t * (d_vec i : E) * (d_vec j : E)) =
          t * star t * (d_vec i : E) * (d_vec j : E) := by
        have h_di : star (d_vec i : E) = (d_vec i : E) :=
          mem_maximalRealSubfield_iff_star_eq.1 (d_vec i).2
        have h_dj : star (d_vec j : E) = (d_vec j : E) :=
          mem_maximalRealSubfield_iff_star_eq.1 (d_vec j).2
        simp only [star_mul', star_star, h_di, h_dj]; ring
      exact Complex.conj_eq_iff_im.1 (by simpa [h_star_eq] using
        (map_star_complex (Φ σ) (t * star t * (d_vec i : E) * (d_vec j : E))).symm)
    rw [h_prod_eq]
    exact Complex.ext rfl (by rw [Complex.ofReal_im, h_im_zero])
  have hH_det : H.det ≠ 0 := fun hdet ↦ by
    obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact (hH_pos v hv).ne' (by simp [hHv])
  have hd_li : LinearIndependent ℚ d_vec := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have h_sum_b : ∑ j : Fin f, (H⁻¹.transpose.mulVec v j) • b j = 0 := by
      calc ∑ j : Fin f, (H⁻¹.transpose.mulVec v j) • b j
          = ∑ j : Fin f, (∑ i : Fin f, H⁻¹ i j * v i) • b j := by
              simp [Matrix.mulVec, dotProduct]
        _ = ∑ j : Fin f, ∑ i : Fin f, (v i * H⁻¹ i j) • b j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
        _ = ∑ i : Fin f, v i • d_vec i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [d_vec, Finset.smul_sum, smul_smul]
        _ = 0 := hv
    have h_zero : H⁻¹.transpose.mulVec v = 0 :=
      funext fun j ↦ Fintype.linearIndependent_iff.1 hb_li _ h_sum_b j
    have hH_t : H.transpose * H⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH_det),
        Matrix.transpose_one]
    have hv0 : v = 0 := by
      have := congrArg H.transpose.mulVec h_zero
      simpa [Matrix.mulVec_mulVec, hH_t] using this
    exact fun i ↦ congrFun hv0 i
  have hGt_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (G_t.mulVec v) := fun v hv ↦ by
    let x : Eplus := ∑ i, v i • d_vec i
    have hx : x ≠ 0 := fun hx0 ↦ hv (funext fun i ↦ Fintype.linearIndependent_iff.1 hd_li v hx0 i)
    have h_cast : ((dotProduct v (G_t.mulVec v) : ℚ) : ℂ) =
        ∑ σ : InfinitePlace E, ((‖Φ σ (star t * (x : E))‖ ^ 2 : ℝ) : ℂ) := by
      have h_lin (σ : InfinitePlace E) :
          Φ σ (star t * (x : E)) = ∑ i : Fin f, (v i : ℂ) * E_mat σ i := by
        have hx_coe : (x : E) = ∑ i : Fin f, (v i : ℚ) • (d_vec i : E) := by simp [x]
        rw [hx_coe, Finset.mul_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_smul_comm, Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]; rfl
      have h_mul : ((dotProduct v (G_t.mulVec v) : ℚ) : ℂ) =
          ∑ i, ∑ j, (E_mat.conjTranspose * E_mat) i j * (v i : ℂ) * (v j : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : (G_t i j : ℂ) = (E_mat.conjTranspose * E_mat) i j := by
          simpa only [Matrix.map_apply, eq_ratCast] using congrFun (congrFun hGt_map i) j
        rw [hij]; ring
      rw [h_mul]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      calc ∑ i, ∑ j, ∑ σ : InfinitePlace E,
              star (E_mat σ i) * E_mat σ j * (v i : ℂ) * (v j : ℂ)
          = ∑ σ : InfinitePlace E, ∑ i, ∑ j,
              conj ((v i : ℂ) * E_mat σ i) * ((v j : ℂ) * E_mat σ j) := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm.trans
                (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                  rw [map_mul, map_ratCast]; simp only [RCLike.star_def]; ring)
        _ = ∑ σ : InfinitePlace E, ((‖Φ σ (star t * (x : E))‖ ^ 2 : ℝ) : ℂ) :=
              Finset.sum_congr rfl fun σ _ ↦ by
                rw [h_lin σ, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
                  map_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    obtain ⟨σ₀⟩ : Nonempty (InfinitePlace E) := inferInstance
    have h_ne0 : Φ σ₀ (star t * (x : E)) ≠ 0 :=
      (map_ne_zero_iff (Φ σ₀) (Φ σ₀).injective).2 (mul_ne_zero (star_ne_zero.2 ht)
        (fun hx0 ↦ hx (Subtype.ext hx0)))
    have hσ₀ : 0 < ‖Φ σ₀ (star t * (x : E))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h_ne0)
    have h_re := congrArg Complex.re h_cast
    simp only [Complex.ratCast_re, Complex.re_sum, Complex.ofReal_re] at h_re
    have h_pos_r : (0 : ℝ) < ((dotProduct v (G_t.mulVec v) : ℚ) : ℝ) :=
      h_re ▸ Finset.sum_pos' (fun σ _ ↦ sq_nonneg _) ⟨σ₀, Finset.mem_univ σ₀, hσ₀⟩
    exact_mod_cast h_pos_r
  obtain ⟨K_e, Q_e, m_e, v_e, -, hQe_pos, h_comp_e⟩ :=
    exists_complex_frame_completion hf hGt_symm hGt_pos hGt_map
  let v_b_int : Fin f → Eplus := fun l ↦ ∑ i : Fin f, (v_b l i : ℤ) • b i
  let v_e_int : Fin f → E := fun l ↦ ∑ i : Fin f, (v_e l i : ℤ) • e_vec i
  let I_base : Type := (Fin f ⊕ Fin f) ⊕ (Fin f ⊕ Fin f)
  let w_base : I_base → E :=
    Sum.elim (Sum.elim (fun i ↦ (b i : E)) e_signed)
      (Sum.elim (fun l ↦ (v_b_int l : E)) v_e_int)
  let c_base : I_base → ℕ :=
    Sum.elim (Sum.elim (fun _ ↦ M * Q_b * Q_e) (fun _ ↦ M * Q_b * Q_e))
      (Sum.elim (fun l ↦ M * Q_e * m_b l) (fun l ↦ M * Q_b * m_e l))
  have hd_re (ρ : InfinitePlace E) (i : Fin f) :
      (Φ ρ (d_vec i : E)).re = ∑ j : Fin f, (H⁻¹ i j : ℝ) * B ρ j := by
    have h_coe : (d_vec i : E) = ∑ j : Fin f, (H⁻¹ i j : ℚ) • (b j : E) := by simp [d_vec]
    rw [h_coe, map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast,
        Complex.re_ofReal_mul, hB ρ j]
  have hvb_re (ρ : InfinitePlace E) (l : Fin f) :
      (Φ ρ (v_b_int l : E)).re = ∑ i : Fin f, (v_b l i : ℝ) * B ρ i := by
    have h_coe : (v_b_int l : E) = ∑ i : Fin f, (v_b l i : ℤ) • (b i : E) := by simp [v_b_int]
    rw [h_coe, map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [zsmul_eq_mul, map_mul, map_intCast, ← Complex.ofReal_intCast, Complex.re_ofReal_mul,
        hB ρ i]
  have hve_phi (ρ : InfinitePlace E) (l : Fin f) :
      Φ ρ (v_e_int l) = ∑ i : Fin f, (v_e l i : ℂ) * E_mat ρ i := by
    simp only [v_e_int, E_mat, Matrix.of_apply, map_sum, zsmul_eq_mul, map_mul, map_intCast]
  have hw_base : IsTightFrame w_base c_base (M * Q_b * Q_e * (K_b + K_e)) := by
    refine ⟨?_, fun σ τ ↦ ?_⟩
    · rintro ((i | i) | (l | l))
      · exact h_fi_int (algebraMap (𝓞 Eplus) (𝓞 E) (b_int i))
      · change finiteImage id (e_signed i) ∈ Ô E
        dsimp only [e_signed]; split_ifs
        · exact he_mem i
        · have hneg : finiteImage id (-e_vec i) = -finiteImage id (e_vec i) := by
            simp [finiteImage]
          rw [hneg]; exact neg_mem (he_mem i)
      · change finiteImage id (v_b_int l : E) ∈ Ô E
        let v₀ : 𝓞 Eplus := ∑ i : Fin f, v_b l i • b_int i
        have hv₀_eq : (v_b_int l : E) = (algebraMap (𝓞 Eplus) (𝓞 E) v₀ : E) := by
          simp [v_b_int, v₀, b, map_sum, zsmul_eq_mul]; rfl
        rw [hv₀_eq]; exact h_fi_int _
      · change finiteImage id (v_e_int l) ∈ Ô E
        have h_sum_fi : finiteImage id (v_e_int l) =
            ∑ i : Fin f, (v_e l i : ℤ) • finiteImage id (e_vec i) := by
          simp [v_e_int, finiteImage, map_sum, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]
        rw [h_sum_fi]
        exact sum_mem fun i _ ↦ zsmul_mem (he_mem i) _
    · simp only [I_base, w_base, c_base, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      have h_b_term (i : Fin f) : Φ σ (b i : E) * conj (Φ τ (b i : E)) = (B σ i * B τ i : ℝ) := by
        rw [← h_coe_re σ (b i), ← h_coe_re τ (b i), Complex.conj_ofReal, ← Complex.ofReal_mul,
          hB σ i, hB τ i]
      have h_vb_term (l : Fin f) :
          Φ σ (v_b_int l : E) * conj (Φ τ (v_b_int l : E)) =
            ((Φ σ (v_b_int l : E)).re * (Φ τ (v_b_int l : E)).re : ℝ) := by
        calc Φ σ (v_b_int l : E) * conj (Φ τ (v_b_int l : E))
            = ((Φ σ (v_b_int l : E)).re : ℂ) * conj ((Φ τ (v_b_int l : E)).re : ℂ) := by
                rw [h_coe_re σ (v_b_int l), h_coe_re τ (v_b_int l)]
          _ = ((Φ σ (v_b_int l : E)).re * (Φ τ (v_b_int l : E)).re : ℝ) := by
                rw [Complex.conj_ofReal, Complex.ofReal_mul]
      have h_e_term (i : Fin f) :
          Φ σ (e_signed i) * conj (Φ τ (e_signed i)) = E_mat σ i * conj (E_mat τ i) := by
        dsimp only [e_signed, E_mat, Matrix.of_apply]; split_ifs <;> simp
      have h_part_b :
          (∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) * (Φ σ (b i : E) * conj (Φ τ (b i : E)))) +
          (∑ l : Fin f, ((M * Q_e * m_b l : ℕ) : ℂ) *
            (Φ σ (v_b_int l : E) * conj (Φ τ (v_b_int l : E)))) =
          if σ = τ then ((M * Q_b * Q_e * K_b : ℕ) : ℂ) else 0 := by
        have hc := congrArg (fun r : ℝ ↦ ((M * Q_e : ℕ) : ℂ) * (r : ℂ)) (h_comp_b σ τ)
        simp only [Rat.cast_zero, zero_mul, add_zero, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_intCast,
          apply_ite Complex.ofReal, Complex.ofReal_zero] at hc
        have h_lhs :
            ((M * Q_e : ℕ) : ℂ) * ((Q_b : ℂ) * (∑ i : Fin f, (B σ i : ℂ) * (B τ i : ℂ)) +
              ∑ l : Fin f, (m_b l : ℂ) * (∑ i : Fin f, (v_b l i : ℂ) * (B σ i : ℂ)) *
                (∑ j : Fin f, (v_b l j : ℂ) * (B τ j : ℂ))) =
            (∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) * (Φ σ (b i : E) * conj (Φ τ (b i : E)))) +
            (∑ l : Fin f, ((M * Q_e * m_b l : ℕ) : ℂ) *
              (Φ σ (v_b_int l : E) * conj (Φ τ (v_b_int l : E)))) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [h_b_term i, Complex.ofReal_mul]; push_cast; ring
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [h_vb_term l, hvb_re σ l, hvb_re τ l, Complex.ofReal_mul, Complex.ofReal_sum,
              Complex.ofReal_sum]
            simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
            push_cast; ring
        rw [← h_lhs, hc]
        split_ifs <;> push_cast <;> ring
      have h_part_e :
          (∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) * (Φ σ (e_signed i) * conj (Φ τ (e_signed i)))) +
          (∑ l : Fin f, ((M * Q_b * m_e l : ℕ) : ℂ) * (Φ σ (v_e_int l) * conj (Φ τ (v_e_int l)))) =
          if σ = τ then ((M * Q_b * Q_e * K_e : ℕ) : ℂ) else 0 := by
        have hc := congrArg (fun x : ℂ ↦ ((M * Q_b : ℕ) : ℂ) * x) (h_comp_e σ τ)
        have h_lhs :
            ((M * Q_b : ℕ) : ℂ) * ((Q_e : ℂ) * (∑ i : Fin f, E_mat σ i * conj (E_mat τ i)) +
              ∑ l : Fin f, (m_e l : ℂ) * (∑ i : Fin f, (v_e l i : ℂ) * E_mat σ i) *
                conj (∑ j : Fin f, (v_e l j : ℂ) * E_mat τ j)) =
            (∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) *
              (Φ σ (e_signed i) * conj (Φ τ (e_signed i)))) +
            (∑ l : Fin f, ((M * Q_b * m_e l : ℕ) : ℂ) *
              (Φ σ (v_e_int l) * conj (Φ τ (v_e_int l)))) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [h_e_term i]; push_cast; ring
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hve_phi σ l, hve_phi τ l]; push_cast; ring
        rw [← h_lhs, hc]
        split_ifs <;> push_cast <;> ring
      calc (∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) * (Φ σ (b i : E) * conj (Φ τ (b i : E)))) +
            (∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) *
              (Φ σ (e_signed i) * conj (Φ τ (e_signed i)))) +
            ((∑ l : Fin f, ((M * Q_e * m_b l : ℕ) : ℂ) *
              (Φ σ (v_b_int l : E) * conj (Φ τ (v_b_int l : E)))) +
            (∑ l : Fin f, ((M * Q_b * m_e l : ℕ) : ℂ) *
              (Φ σ (v_e_int l) * conj (Φ τ (v_e_int l)))))
          = ((∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) * (Φ σ (b i : E) * conj (Φ τ (b i : E)))) +
              (∑ l : Fin f, ((M * Q_e * m_b l : ℕ) : ℂ) *
                (Φ σ (v_b_int l : E) * conj (Φ τ (v_b_int l : E))))) +
            ((∑ i : Fin f, ((M * Q_b * Q_e : ℕ) : ℂ) *
              (Φ σ (e_signed i) * conj (Φ τ (e_signed i)))) +
              (∑ l : Fin f, ((M * Q_b * m_e l : ℕ) : ℂ) *
                (Φ σ (v_e_int l) * conj (Φ τ (v_e_int l))))) := by ring
        _ = (if σ = τ then ((M * Q_b * Q_e * K_b : ℕ) : ℂ) else 0) +
            (if σ = τ then ((M * Q_b * Q_e * K_e : ℕ) : ℂ) else 0) := by
              rw [h_part_b, h_part_e]
        _ = if σ = τ then ((M * Q_b * Q_e * (K_b + K_e) : ℕ) : ℂ) else 0 := by
              split_ifs <;> push_cast <;> ring
  let hw1 := hw_base.repeat_vectors
  have hMQ_pos : 0 < M * Q_b * Q_e := Nat.mul_pos (Nat.mul_pos hM hQb_pos) hQe_pos
  let pair : Fin f ⊕ Fin f ↪ Σ x : I_base, Fin (c_base x) :=
    { toFun := Sum.elim (fun i ↦ ⟨.inl (.inl i), ⟨0, hMQ_pos⟩⟩)
        (fun i ↦ ⟨.inl (.inr i), ⟨0, hMQ_pos⟩⟩)
      inj' := by
        rintro (i | i) (j | j) h <;> have h1 := congrArg Sigma.fst h <;> cases h1; all_goals rfl }
  have h_cross_bd (σ τ : InfinitePlace E) :
      ∑ i : Fin f, Φ σ (b i : E) * conj (Φ τ (d_vec i : E)) = if σ = τ then (1 : ℂ) else 0 := by
    have h_c := congrArg Complex.ofReal (h_cross σ τ)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero] at h_c
    rw [← h_c]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← h_coe_re σ (b i), ← h_coe_re τ (d_vec i), Complex.conj_ofReal, hd_re, hB σ i]
      simp [b, Complex.ofReal_sum, Complex.ofReal_mul]
  obtain ⟨L, hL_eq, hL_tf⟩ := hw1.replace_pairs pair (t := (z.natAbs : ℤ)) fun σ τ ↦ by
    have h_phi_hz (ρ : InfinitePlace E) : Φ ρ t + conj (Φ ρ t) = (z : ℂ) := by
      have h1 := congrArg (Φ ρ) hz
      rw [map_add, map_star_complex, map_intCast] at h1
      exact h1
    have h_phi_st (ρ : InfinitePlace E) : Φ ρ (star t) = conj (Φ ρ t) := map_star_complex (Φ ρ) t
    have h_sum_1 : ∑ j : Fin f, Φ σ (b j : E) * conj (Φ τ (e_signed j)) =
        (if 0 ≤ z then Φ τ t else -Φ τ t) * (if σ = τ then (1 : ℂ) else 0) := by
      rw [← h_cross_bd σ τ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [e_signed, e_vec]
      split_ifs
      · rw [map_mul, map_mul, h_phi_st τ, Complex.conj_conj]; ring
      · rw [map_neg, map_neg, map_mul, map_mul, h_phi_st τ, Complex.conj_conj]; ring
    have h_sum_2 : ∑ j : Fin f, Φ σ (e_signed j) * conj (Φ τ (b j : E)) =
        (if 0 ≤ z then conj (Φ σ t) else -conj (Φ σ t)) * (if σ = τ then (1 : ℂ) else 0) := by
      have h_cross_symm : ∑ j : Fin f, Φ σ (d_vec j : E) * conj (Φ τ (b j : E)) =
          if σ = τ then (1 : ℂ) else 0 := by
        have := congrArg (starRingEnd ℂ) (h_cross_bd τ σ)
        simp only [map_sum, map_mul, Complex.conj_conj, apply_ite (starRingEnd ℂ), map_one,
          map_zero, eq_comm (a := τ)] at this
        rw [← this]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [← h_cross_symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [e_signed, e_vec]
      split_ifs
      · rw [map_mul, h_phi_st σ]; ring
      · rw [map_neg, map_mul, h_phi_st σ]; ring
    simp only [pair, w_base]
    change (∑ j : Fin f, Φ σ (b j : E) * conj (Φ τ (e_signed j))) +
      (∑ j : Fin f, Φ σ (e_signed j) * conj (Φ τ (b j : E))) = _
    rw [h_sum_1, h_sum_2]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [ite_true, mul_one]
      split_ifs with h0
      · rw [h_phi_hz σ]
        exact_mod_cast (Int.natAbs_of_nonneg h0).symm
      · push Not at h0
        rw [show -Φ σ t + -conj (Φ σ t) = -(Φ σ t + conj (Φ σ t)) by ring, h_phi_hz σ,
          ← Int.cast_neg]
        exact_mod_cast (show -z = (z.natAbs : ℤ) by omega)
    · simp [hστ]
  have hL_nat : L = M * Q_b * Q_e * (K_b + K_e) + z.natAbs := by exact_mod_cast hL_eq
  have hL_cop : M.Coprime L := by
    rw [hL_nat, Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd M (M * Q_b * Q_e * (K_b + K_e) + z.natAbs) ∣ M := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd M (M * Q_b * Q_e * (K_b + K_e) + z.natAbs) ∣ z.natAbs :=
      (Nat.dvd_add_right (h1.trans (by rw [mul_assoc, mul_assoc]; exact dvd_mul_right M _))).1
        (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_one.1 ((Nat.dvd_gcd h1 h2).trans (by rw [hz_cop.gcd_eq_one]))
  exact ⟨L, hL_cop, _, inferInstance, _, hL_tf⟩

/-- **General `M`-coprime tight frame for any CM field `E` with `[WeilData E]` and `α⁻¹ ∈ Ô E`.**
Given ANY positive modulus `M : ℕ` and ANY nonzero `t : E` with integer trace
`t + star t = (z : E)` coprime to `M` such that `star t * x ∈ 𝔞₀ = E ∩ α Ô` for every `x` in the
inverse different `𝔇_{E/ℚ}⁻¹`, there exists a tight frame `(I, v)` in `𝔞₀` with multiplicities one
whose length `L` is coprime to `M` (`M.Coprime L`). Host-independent: works on both Stage 1 and
Stage 2 (`F = k(√−δ)`). -/
lemma _root_.New.exists_coprime_isTightFrame_of_trace_int {E : Type} [Field E] [CMType E]
    [WeilData E] (h_alpha_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E) {M : ℕ} (hM : 0 < M)
    (t : E) (ht : t ≠ 0) (z : ℤ) (hz : t + star t = (z : E)) (hz_cop : M.Coprime z.natAbs)
    (ht_int : ∀ x : E,
      (∀ w : FinPlace E, w.valuation E x ≤
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) →
      finiteImage id (star t * x) ∈ Ô E) :
    ∃ L : ℕ, M.Coprime L ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → E), IsTightFrame v 1 L := by
  classical
  let Eplus := maximalRealSubfield E
  let f : ℕ := Core.numInfPlaces E
  have h_finrank : Module.finrank ℚ Eplus = f := by
    have h2 := Module.finrank_mul_finrank ℚ Eplus E
    rw [Algebra.IsQuadraticExtension.finrank_eq_two Eplus E,
      finrank_eq_two_mul_card_infinitePlace E] at h2
    omega
  have hf_rank : Module.finrank ℤ (𝓞 Eplus) = f := by
    rw [NumberField.RingOfIntegers.rank Eplus, h_finrank]
  let b_int : Module.Basis (Fin f) ℤ (𝓞 Eplus) :=
    (Module.Free.chooseBasis ℤ (𝓞 Eplus)).reindex
      ((Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 Eplus))).trans
        (finCongr (by rw [← Module.finrank_eq_card_chooseBasisIndex, hf_rank])))
  let b : Fin f → Eplus := fun i ↦ (b_int i : Eplus)
  have h_real (σ : InfinitePlace E) (x : Eplus) : (Φ σ (x : E)).im = 0 := by
    have hstar : star (x : E) = x := mem_maximalRealSubfield_iff_star_eq.1 x.2
    exact Complex.conj_eq_iff_im.1 (by simpa [hstar] using (map_star_complex (Φ σ) (x : E)).symm)
  have h_coe_re (σ : InfinitePlace E) (x : Eplus) : ((Φ σ (x : E)).re : ℂ) = Φ σ (x : E) :=
    Complex.ext rfl (by simp [h_real σ x])
  let B : Matrix (InfinitePlace E) (Fin f) ℝ := Matrix.of fun σ i ↦ (Φ σ (b i : E)).re
  let H : Matrix (Fin f) (Fin f) ℚ :=
    Matrix.of fun i j ↦ Algebra.trace ℚ E ((b i : E) * (b j : E)) / 2
  have hH_symm : H.IsSymm := by ext i j; simp [H, mul_comm]
  have hH_map : H.map (algebraMap ℚ ℝ) = B.transpose * B := by
    ext i j
    simp only [Matrix.map_apply, H, B, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
    rw [trace_eq_sum_Φ, ← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [map_mul, Complex.mul_re, h_real σ (b i), h_real σ (b j)]; ring
  have hb_li : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let D : ℕ := ∏ i : Fin f, (g i).den
    have hD_pos : 0 < D := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
    let m : Fin f → ℤ := fun i ↦ (g i).num * (D / (g i).den : ℕ)
    have hm_cast (i : Fin f) : (m i : ℚ) = (D : ℚ) * g i := by
      have hD_c : ((D / (g i).den : ℕ) : ℚ) = (D : ℚ) / (g i).den :=
        Nat.cast_div (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (mod_cast (Rat.den_pos _).ne')
      calc (m i : ℚ) = (g i).num * ((D : ℚ) / (g i).den) := by
              simp only [m, Int.cast_mul, Int.cast_natCast, hD_c]
        _ = (D : ℚ) * ((g i).num / (g i).den) := by ring
        _ = (D : ℚ) * g i := by rw [Rat.num_div_den]
    have h_sum_int : ∑ i : Fin f, m i • b_int i = 0 := by
      apply Subtype.ext
      change ((∑ i : Fin f, m i • b_int i : 𝓞 Eplus) : Eplus) = ((0 : 𝓞 Eplus) : Eplus)
      have h_lhs : ((∑ i : Fin f, m i • b_int i : 𝓞 Eplus) : Eplus) =
          ∑ i : Fin f, (m i : Eplus) * b i := by
        simp [b, map_sum, zsmul_eq_mul]
      rw [h_lhs, show ((0 : 𝓞 Eplus) : Eplus) = 0 from rfl]
      have h_eq : ∑ i : Fin f, (m i : Eplus) * b i = (D : Eplus) * ∑ i : Fin f, g i • b i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ Eplus) D, ← map_mul,
            ← hm_cast, map_intCast]
      rw [h_eq, hg, mul_zero]
    intro i
    have hmi := Fintype.linearIndependent_iff.1 b_int.linearIndependent m h_sum_int i
    exact (mul_eq_zero.1 (by rw [← hm_cast, hmi, Int.cast_zero])).resolve_left
      (Nat.cast_ne_zero.2 hD_pos.ne')
  have hH_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (H.mulVec v) := fun v hv ↦ by
    let x : Eplus := ∑ i, v i • b i
    have hx : x ≠ 0 := fun hx0 ↦ hv (funext fun i ↦ Fintype.linearIndependent_iff.1 hb_li v hx0 i)
    have h_cast : ((dotProduct v (H.mulVec v) : ℚ) : ℝ) =
        ∑ σ : InfinitePlace E, (Φ σ (x : E)).re ^ 2 := by
      have hre (σ : InfinitePlace E) : (Φ σ (x : E)).re = ∑ i, (v i : ℝ) * B σ i := by
        have hx_coe : (x : E) = ∑ i, (v i : ℚ) • (b i : E) := by simp [x]
        rw [hx_coe, map_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast,
            Complex.re_ofReal_mul]; rfl
      have h_mul : ((dotProduct v (H.mulVec v) : ℚ) : ℝ) =
          ∑ i, ∑ j, (B.transpose * B) i j * (v i : ℝ) * (v j : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : (H i j : ℝ) = (B.transpose * B) i j := by
          simpa only [Matrix.map_apply, eq_ratCast] using congrFun (congrFun hH_map i) j
        rw [hij]; ring
      rw [h_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      calc ∑ i, ∑ j, ∑ σ : InfinitePlace E, B σ i * B σ j * (v i : ℝ) * (v j : ℝ)
          = ∑ σ : InfinitePlace E, ∑ i, ∑ j, ((v i : ℝ) * B σ i) * ((v j : ℝ) * B σ j) := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm.trans
                (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
        _ = ∑ σ : InfinitePlace E, (Φ σ (x : E)).re ^ 2 :=
              Finset.sum_congr rfl fun σ _ ↦ by
                rw [hre σ, sq, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    obtain ⟨σ₀⟩ : Nonempty (InfinitePlace E) := inferInstance
    have hσ₀ : 0 < (Φ σ₀ (x : E)).re ^ 2 := sq_pos_of_ne_zero fun hre ↦ hx <|
      Subtype.ext ((Φ σ₀).injective (by rw [← h_coe_re, hre, Complex.ofReal_zero]; simp))
    have h_pos_r : (0 : ℝ) < ((dotProduct v (H.mulVec v) : ℚ) : ℝ) :=
      h_cast ▸ Finset.sum_pos' (fun σ _ ↦ sq_nonneg _) ⟨σ₀, Finset.mem_univ σ₀, hσ₀⟩
    exact_mod_cast h_pos_r
  have hH_det : H.det ≠ 0 := fun hdet ↦ by
    obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact (hH_pos v hv).ne' (by simp [hHv])
  have hGH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH_det)
  let d_vec : Fin f → Eplus := fun i ↦ ∑ j : Fin f, H⁻¹ i j • b j
  have h_tr_E_eq (x : Eplus) : Algebra.trace ℚ E (x : E) = 2 * Algebra.trace ℚ Eplus x := by
    have h1 : Algebra.trace ℚ E (algebraMap Eplus E x) =
        Algebra.trace ℚ Eplus (Algebra.trace Eplus E (algebraMap Eplus E x)) :=
      (Algebra.trace_trace (R := ℚ) (S := Eplus) (T := E) (algebraMap Eplus E x)).symm
    rw [show (x : E) = algebraMap Eplus E x from rfl, h1, Algebra.trace_algebraMap,
      Algebra.IsQuadraticExtension.finrank_eq_two Eplus E, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  have hd_mem_dualE (i : Fin f) :
      (d_vec i : E) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) := by
    rw [FractionalIdeal.mem_dual (by simp)]
    rintro _ ⟨y₀, -, rfl⟩
    let y_plus : Eplus := ⟨(y₀ : E) + star (y₀ : E),
      mem_maximalRealSubfield_iff_star_eq.2 (by simp [add_comm])⟩
    let y₀_plus : 𝓞 Eplus := ⟨y_plus, isIntegral_algebraMap_iff.1
      (y₀.2.add (y₀.2.map (starRingAut (R := E)).toRingHom.toIntAlgHom))⟩
    let c_y := b_int.repr y₀_plus
    have hy_eq : y_plus = ∑ l : Fin f, (c_y l : ℚ) • b l := by
      have h1 := congrArg (algebraMap (𝓞 Eplus) Eplus) (b_int.sum_repr y₀_plus).symm
      simp only [map_sum, zsmul_eq_mul] at h1
      exact h1.trans (Finset.sum_congr rfl fun l _ ↦ by rw [Algebra.smul_def, map_intCast]; rfl)
    have h_tr_two : 2 * Algebra.trace ℚ E ((d_vec i : E) * (y₀ : E)) =
        Algebra.trace ℚ E ((d_vec i : E) * (y_plus : E)) := by
      have h_d_star : star (d_vec i : E) = (d_vec i : E) :=
        mem_maximalRealSubfield_iff_star_eq.1 (d_vec i).2
      have h_st : Algebra.trace ℚ E ((d_vec i : E) * star (y₀ : E)) =
          Algebra.trace ℚ E ((d_vec i : E) * (y₀ : E)) := by
        let σ_star : E ≃ₐ[ℚ] E :=
          AlgEquiv.ofRingEquiv (f := starRingAut (R := E)) fun r ↦ map_ratCast _ r
        calc Algebra.trace ℚ E ((d_vec i : E) * star (y₀ : E))
            = Algebra.trace ℚ E (σ_star ((d_vec i : E) * (y₀ : E))) := by
                change _ = Algebra.trace ℚ E (star ((d_vec i : E) * (y₀ : E)))
                rw [star_mul', h_d_star, mul_comm]
          _ = Algebra.trace ℚ E ((d_vec i : E) * (y₀ : E)) :=
                Algebra.trace_eq_of_algEquiv σ_star _
      change 2 * _ = Algebra.trace ℚ E ((d_vec i : E) * ((y₀ : E) + star (y₀ : E)))
      rw [mul_add, map_add, h_st, two_mul]
    have h_tr_Eplus : Algebra.trace ℚ E ((d_vec i : E) * (y_plus : E)) = 2 * (c_y i : ℚ) := by
      change Algebra.trace ℚ E ((d_vec i * y_plus : Eplus) : E) = _
      rw [h_tr_E_eq, hy_eq]
      congr 1
      simp only [d_vec, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
        map_smul, smul_eq_mul]
      calc ∑ l, ∑ j, (c_y l : ℚ) * (H⁻¹ i j * Algebra.trace ℚ Eplus (b j * b l))
          = ∑ l, (c_y l : ℚ) * ∑ j, H⁻¹ i j * H j l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hHjl : H j l = Algebra.trace ℚ Eplus (b j * b l) := by
                simp only [H, Matrix.of_apply]
                change Algebra.trace ℚ E ((b j * b l : Eplus) : E) / 2 = _
                rw [h_tr_E_eq]; ring
              rw [hHjl]
        _ = ∑ l, (c_y l : ℚ) * (if i = l then 1 else 0) :=
              Finset.sum_congr rfl fun l _ ↦ by
                have h_entry := congrFun (congrFun hGH i) l
                simpa [Matrix.mul_apply, Matrix.one_apply] using
                  congrArg (fun x ↦ (c_y l : ℚ) * x) h_entry
        _ = (c_y i : ℚ) := by simp
    refine ⟨c_y i, ?_⟩
    rw [Algebra.traceForm_apply]
    change (c_y i : ℚ) = Algebra.trace ℚ E ((d_vec i : E) * (y₀ : E))
    linarith only [h_tr_two, h_tr_Eplus]
  have hd_val_le (i : Fin f) (w : FinPlace E) :
      w.valuation E (d_vec i : E) ≤
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ) := by
    obtain ⟨-, -, -, g, -, hg_val, hg_iff⟩ :=
      exists_reduction_and_idele_generator (E := E) (differentIdeal_ne_bot (A := ℤ))
    have h_mem_O : g.val * algebraMap E (𝔸f E) (d_vec i : E) ∈ Ô E := by
      refine (hg_iff _).1 fun c hc ↦ ?_
      have hc_inv : (c : E) ∈ (FractionalIdeal.dual ℤ ℚ
          (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E))⁻¹ :=
        (coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)).le ⟨c, hc, rfl⟩
      obtain ⟨w₀, -, hw₀⟩ := (FractionalIdeal.mem_inv_iff (by simp)).1 hc_inv _ (hd_mem_dualE i)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 E) E (𝔸f E), ← map_mul]
      exact algebraMap_mem_Ô.2 (hw₀ ▸ w₀.2)
    have hw := mem_Ô.1 h_mem_O w
    rw [finAdele_mul_apply, map_mul, hg_val w,
      show ((algebraMap E (𝔸f E)) (d_vec i : E)) w = algebraMap E (LocField w) (d_vec i : E) from rfl,
      v_algebraMap_eq_valuation] at hw
    have h_mul := mul_le_mul' (le_refl (WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ))) hw
    simpa [← mul_assoc, ← WithZero.exp_add] using h_mul
  exact exists_coprime_isTightFrame_of_t h_alpha_inv hM (rfl : Fintype.card (InfinitePlace E) = f)
    hb_li (fun _ _ ↦ rfl) hH_symm hH_pos hH_map t ht z hz hz_cop fun i ↦
    ht_int (d_vec i : E) (hd_val_le i)

open scoped Classical in
/-- **Intrinsic-host `M`-coprime tight-frame multiplier (`F = k(√−δ)`, arbitrary totally real `k`,
arbitrary modulus `M > 1` whose prime factors divide `m_δ = (δ + 1)/4` in `𝓞 k`).**
Constructs `t = c * rE * bE^J` (where `c ∈ 𝓞 k` is the adjugate norm complement of
`u = -δ * v₁ ≡ 1 (mod m_δ 𝓞 k)`) with integer trace `t + star t = (Algebra.norm ℤ u : E)` coprime
to `M` and `star t * x ∈ 𝔞₀ = E ∩ α Ô` for every `x` in the inverse different `𝔇_{E/ℚ}⁻¹`.
Works verbatim for BOTH Stage 1 (`δ = P.d`) and Stage 2 (`F = k(√−δ), δ = P.δ`). -/
lemma _root_.New.exists_coprime_multiplier_of_intrinsic_host
    {k E : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    [Field E] [CMType E] [WeilData E] [Algebra k E]
    {M : ℕ} (hM : 1 < M)
    {δ m_δ : 𝓞 k} (h4m : 4 * m_δ = δ + 1)
    (hm_div : ∀ p : ℕ, p.Prime → p ∣ M → (p : 𝓞 k) ∣ m_δ)
    {rE bE : 𝓞 E}
    (hr_ne : rE ≠ 0)
    (hr_sq : rE ^ 2 = -RingOfIntegers.mapRingHom (algebraMap k E) δ)
    (hr_star : star rE = -rE)
    (hb_sub : bE - (1 - bE) = rE)
    (hb_mul : bE * (1 - bE) = RingOfIntegers.mapRingHom (algebraMap k E) m_δ)
    (hb_star : star bE = 1 - bE)
    {offDiff : Ideal (𝓞 E)} (hoff_ne : offDiff ≠ ⊥)
    (h_tower_eq : differentIdeal ℤ (𝓞 E) = Ideal.span {rE} * offDiff)
    (hv_alpha : ∀ w : FinPlace E,
      Valued.v ((WeilData.α (E := E)).val w) =
        if bE ∈ w.asIdeal then WithZero.exp (multiplicity w.asIdeal offDiff : ℤ) else 1)
    (h_split : ∀ w : FinPlace E, w.asIdeal ∣ offDiff → bE ∈ w.asIdeal ∨ star bE ∈ w.asIdeal) :
    ∃ (t : E) (z : ℤ),
      t ≠ 0 ∧
      t + star t = (z : E) ∧
      M.Coprime z.natAbs ∧
      ∀ x : E,
        (∀ w : FinPlace E, w.valuation E x ≤
          WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) →
        finiteImage id (star t * x) ∈ Ô E := by
  classical
  let ι : 𝓞 k →+* 𝓞 E := RingOfIntegers.mapRingHom (algebraMap k E)
  let J : ℕ := 1 + (Ideal.finite_factors hoff_ne).toFinset.sup
    fun w ↦ multiplicity w.asIdeal offDiff
  have hJ_pos : 0 < J := Nat.add_pos_left Nat.one_pos _
  have h_rec : ∀ n : ℕ, ∃ v₀ v₁ : 𝓞 k,
      bE ^ n - (1 - bE) ^ n = ι v₀ * rE ∧
      bE ^ (n + 1) - (1 - bE) ^ (n + 1) = ι v₁ * rE ∧
      m_δ ∣ v₁ - 1 := by
    intro n; induction n with
    | zero => exact ⟨0, 1, by simp, by simpa using hb_sub, by simp⟩
    | succ n ih =>
      obtain ⟨v₀, v₁, h0, h1, hm1⟩ := ih
      refine ⟨v₁, v₁ - m_δ * v₀, h1, ?_, ?_⟩
      · have h_step : bE ^ (n + 2) - (1 - bE) ^ (n + 2) =
            (bE ^ (n + 1) - (1 - bE) ^ (n + 1)) -
              (bE * (1 - bE)) * (bE ^ n - (1 - bE) ^ n) := by ring
        rw [h_step, hb_mul, h1, h0, map_sub, map_mul]
        ring
      · rw [show v₁ - m_δ * v₀ - 1 = (v₁ - 1) - m_δ * v₀ by ring]
        exact dvd_sub hm1 (dvd_mul_right _ _)
  obtain ⟨_, v₁, -, hv_eq, hv_mod⟩ := h_rec (J - 1)
  rw [Nat.sub_add_cancel hJ_pos] at hv_eq
  let u : 𝓞 k := -δ * v₁
  have hu_mod : ∀ p : ℕ, p.Prime → p ∣ M → (p : 𝓞 k) ∣ u - 1 := fun p hp hpM ↦ by
    have hpm : (p : 𝓞 k) ∣ m_δ := hm_div p hp hpM
    have hpd1 : (p : 𝓞 k) ∣ δ + 1 := by rw [← h4m]; exact hpm.mul_left 4
    rw [show u - 1 = -δ * (v₁ - 1) - (δ + 1) by dsimp only [u]; ring]
    exact dvd_sub ((hpm.trans hv_mod).mul_left _) hpd1
  let z : ℤ := Algebra.norm ℤ u
  have hz_cop : M.Coprime z.natAbs :=
    coprime_natAbs_norm_int_of_forall_prime_dvd_sub_one hu_mod
  obtain ⟨c, hc_mul⟩ := exists_normComplement_mul_eq_norm_int u
  have h_star_ι (a : 𝓞 k) : star ((ι a : 𝓞 E) : E) = ((ι a : 𝓞 E) : E) := by
    obtain ⟨σ₀⟩ : Nonempty (InfinitePlace E) := inferInstance
    apply (Φ σ₀).injective
    rw [map_star_complex]
    have h_coe : ((ι a : 𝓞 E) : E) = algebraMap k E (a : k) := rfl
    rw [h_coe]
    have h_real : ComplexEmbedding.IsReal ((Φ σ₀).comp (algebraMap k E)) :=
      NumberField.IsTotallyReal.complexEmbedding_isReal _
    simpa [RingHom.comp_apply] using RingHom.congr_fun h_real (a : k)
  let t : E := ((ι c : 𝓞 E) : E) * (rE : E) * (bE : E) ^ J
  have h_st_t : star t = -((ι c : 𝓞 E) : E) * (rE : E) * ((star bE : 𝓞 E) : E) ^ J := by
    have hsr : star (rE : E) = -(rE : E) := by
      rw [← coe_star_ringOfIntegers, hr_star]; simp
    have hsb : star (bE : E) = ((star bE : 𝓞 E) : E) := (coe_star_ringOfIntegers bE).symm
    simp only [t, star_mul', star_pow, h_star_ι, hsr, hsb]
    ring
  have ht_trace : t + star t = (z : E) := by
    have h_int_eq : ι c * (rE * (bE ^ J - (1 - bE) ^ J)) = (z : 𝓞 E) := by
      have h_mul_eq : ι c * (ι v₁ * -ι δ) = ι (c * (-δ * v₁)) := by
        rw [map_mul, map_mul, map_neg]; ring
      rw [hv_eq, show rE * (ι v₁ * rE) = ι v₁ * rE ^ 2 by ring, hr_sq, h_mul_eq,
        show c * (-δ * v₁) = (z : 𝓞 k) from hc_mul, map_intCast]
    have h_coe : ((ι c : 𝓞 E) : E) * ((rE : E) * ((bE : E) ^ J - (1 - (bE : E)) ^ J)) = (z : E) := by
      simpa using congrArg ((↑) : 𝓞 E → E) h_int_eq
    rw [h_st_t, hb_star]
    push_cast
    linear_combination h_coe
  have ht_ne : t ≠ 0 := by
    intro ht0
    have h_z0 : (z : E) = 0 := by simpa [ht0] using ht_trace.symm
    have hz_eq0 : z = 0 := Int.cast_eq_zero.1 h_z0
    rw [hz_eq0, Int.natAbs_zero] at hz_cop
    exact hM.ne' ((Nat.coprime_zero_right M).1 hz_cop)
  refine ⟨t, z, ht_ne, ht_trace, hz_cop, fun x hx ↦ ?_⟩
  change (WeilData.α (E := E))⁻¹.val * algebraMap E (𝔸f E) (star t * x) ∈ Ô E
  rw [mem_Ô]
  intro w
  rw [finAdele_mul_apply, map_mul,
    show ((algebraMap E (𝔸f E)) (star t * x)) w =
      algebraMap E (LocField w) (star t * x) from rfl,
    v_algebraMap_eq_valuation, Valuation.map_mul, h_st_t, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_neg, map_pow]
  have h_tower :
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) =
        multiplicity w.asIdeal (Ideal.span {rE}) + multiplicity w.asIdeal offDiff := by
    have hfin₁ := FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 hr_ne)
    have hfin₂ := FiniteMultiplicity.of_prime_left w.prime hoff_ne
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [h_tower_eq, emultiplicity_mul w.prime, hfin₁.emultiplicity_eq_multiplicity,
      hfin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
  have h_v_c_le_one : w.valuation E ((ι c : 𝓞 E) : E) ≤ 1 := by
    rw [w.valuation_of_algebraMap]; exact w.intValuation_le_one _
  have h_v_sqrt : w.valuation E (rE : E) =
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {rE}) : ℤ)) := by
    rw [w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity hr_ne]
  have h_v_sd : w.valuation E (rE : E) * w.valuation E x ≤
      WithZero.exp (multiplicity w.asIdeal offDiff : ℤ) := by
    calc w.valuation E (rE : E) * w.valuation E x
        ≤ WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {rE}) : ℤ)) *
            WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ) :=
          mul_le_mul' h_v_sqrt.le (hx w)
      _ = WithZero.exp (multiplicity w.asIdeal offDiff : ℤ) := by
          rw [← WithZero.exp_add, h_tower]; congr 1; omega
  have h_v_alpha_inv : Valued.v ((WeilData.α (E := E))⁻¹.val w) =
      if bE ∈ w.asIdeal then WithZero.exp (-(multiplicity w.asIdeal offDiff : ℤ)) else 1 := by
    have h1 : Valued.v ((WeilData.α (E := E))⁻¹.val w) =
        (Valued.v ((WeilData.α (E := E)).val w))⁻¹ := by
      have hm : (WeilData.α (E := E)).val w * (WeilData.α (E := E))⁻¹.val w = 1 :=
        congrArg (fun a : 𝔸f E ↦ a w) (WeilData.α (E := E)).mul_inv
      exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, hm, map_one])
    rw [h1, hv_alpha w]
    split_ifs
    · exact (WithZero.exp_neg _).symm
    · exact inv_one
  have h_v_star_b_le_one : w.valuation E ((star bE : 𝓞 E) : E) ≤ 1 := by
    rw [w.valuation_of_algebraMap]; exact w.intValuation_le_one _
  by_cases hβ : bE ∈ w.asIdeal
  · rw [h_v_alpha_inv, ite_eq_left hβ]
    calc WithZero.exp (-(multiplicity w.asIdeal offDiff : ℤ)) *
          (w.valuation E ((ι c : 𝓞 E) : E) * w.valuation E (rE : E) *
            w.valuation E ((star bE : 𝓞 E) : E) ^ J * w.valuation E x)
        = w.valuation E ((ι c : 𝓞 E) : E) *
            (WithZero.exp (-(multiplicity w.asIdeal offDiff : ℤ)) *
              (w.valuation E (rE : E) * w.valuation E x)) *
            w.valuation E ((star bE : 𝓞 E) : E) ^ J := by ac_rfl
      _ ≤ 1 * (WithZero.exp (-(multiplicity w.asIdeal offDiff : ℤ)) *
            WithZero.exp (multiplicity w.asIdeal offDiff : ℤ)) * 1 :=
          mul_le_mul' (mul_le_mul' h_v_c_le_one (mul_le_mul' le_rfl h_v_sd))
            (pow_le_one' h_v_star_b_le_one J)
      _ = 1 := by rw [one_mul, mul_one, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  · rw [h_v_alpha_inv, ite_eq_right hβ, one_mul]
    by_cases hdvd : w.asIdeal ∣ offDiff
    · have h_star_mem : star bE ∈ w.asIdeal := (h_split w hdvd).resolve_left hβ
      have h_star_le : w.valuation E ((star bE : 𝓞 E) : E) ≤ WithZero.exp (-1 : ℤ) := by
        rw [w.valuation_of_algebraMap, show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl,
          w.intValuation_le_pow_iff_mem]
        simpa using h_star_mem
      have h_mult_le_J : multiplicity w.asIdeal offDiff ≤ J := by
        have hw_fin : w ∈ (Ideal.finite_factors hoff_ne).toFinset :=
          (Set.Finite.mem_toFinset _).2 hdvd
        have h_sup := Finset.le_sup (f := fun u : FinPlace E ↦
          multiplicity u.asIdeal offDiff) hw_fin
        exact h_sup.trans (Nat.le_add_left _ 1)
      have h_pow_le : w.valuation E ((star bE : 𝓞 E) : E) ^ J ≤
          WithZero.exp (-(multiplicity w.asIdeal offDiff : ℤ)) := by
        calc w.valuation E ((star bE : 𝓞 E) : E) ^ J
            ≤ (WithZero.exp (-1 : ℤ)) ^ J := pow_le_pow_left' h_star_le J
          _ = WithZero.exp (-(J : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
          _ ≤ WithZero.exp (-(multiplicity w.asIdeal offDiff : ℤ)) := by
              rw [WithZero.exp_le_exp]; omega
      calc w.valuation E ((ι c : 𝓞 E) : E) * w.valuation E (rE : E) *
            w.valuation E ((star bE : 𝓞 E) : E) ^ J * w.valuation E x
          = w.valuation E ((ι c : 𝓞 E) : E) *
              (w.valuation E (rE : E) * w.valuation E x) *
              w.valuation E ((star bE : 𝓞 E) : E) ^ J := by ac_rfl
        _ ≤ 1 * WithZero.exp (multiplicity w.asIdeal offDiff : ℤ) *
              WithZero.exp (-(multiplicity w.asIdeal offDiff : ℤ)) :=
            mul_le_mul' (mul_le_mul' h_v_c_le_one h_v_sd) h_pow_le
        _ = 1 := by rw [one_mul, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · rw [multiplicity_eq_zero_of_not_dvd hdvd, Nat.cast_zero, WithZero.exp_zero] at h_v_sd
      calc w.valuation E ((ι c : 𝓞 E) : E) * w.valuation E (rE : E) *
            w.valuation E ((star bE : 𝓞 E) : E) ^ J * w.valuation E x
          = w.valuation E ((ι c : 𝓞 E) : E) *
              (w.valuation E (rE : E) * w.valuation E x) *
              w.valuation E ((star bE : 𝓞 E) : E) ^ J := by ac_rfl
        _ ≤ 1 * 1 * 1 :=
            mul_le_mul' (mul_le_mul' h_v_c_le_one h_v_sd) (pow_le_one' h_v_star_b_le_one J)
        _ = 1 := by simp

open scoped Classical in
/-- **Unconditional `M`-coprime tight frame on an intrinsic CM host `F = k(√−δ)` and its tower
`E / k`** (`ASSIGNMENTS.md` G5 `coprime frames on the intrinsic host in Lean`).
For every totally real number field `k`, every CM field `E / k` with `[CMType E] [WeilData E]` and
`α⁻¹ ∈ Ô E`, every intrinsic radicand `δ : 𝓞 k` with `4 * m_δ = δ + 1`, `rE^2 = -δ`,
`bE - (1 - bE) = rE`, `bE * (1 - bE) = m_δ`, and every modulus `M > 1` whose prime factors all
divide `m_δ` in `𝓞 k`, there exists a tight frame `(I, v)` in `𝔞₀ = E ∩ α Ô` of length `L`
simultaneously coprime to `M` (`M.Coprime L`). -/
lemma _root_.New.exists_coprime_isTightFrame_of_intrinsic_host
    {k E : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    [Field E] [CMType E] [WeilData E] [Algebra k E]
    (h_alpha_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E)
    {M : ℕ} (hM : 1 < M)
    {δ m_δ : 𝓞 k} (h4m : 4 * m_δ = δ + 1)
    (hm_div : ∀ p : ℕ, p.Prime → p ∣ M → (p : 𝓞 k) ∣ m_δ)
    {rE bE : 𝓞 E}
    (hr_ne : rE ≠ 0)
    (hr_sq : rE ^ 2 = -RingOfIntegers.mapRingHom (algebraMap k E) δ)
    (hr_star : star rE = -rE)
    (hb_sub : bE - (1 - bE) = rE)
    (hb_mul : bE * (1 - bE) = RingOfIntegers.mapRingHom (algebraMap k E) m_δ)
    (hb_star : star bE = 1 - bE)
    {offDiff : Ideal (𝓞 E)} (hoff_ne : offDiff ≠ ⊥)
    (h_tower_eq : differentIdeal ℤ (𝓞 E) = Ideal.span {rE} * offDiff)
    (hv_alpha : ∀ w : FinPlace E,
      Valued.v ((WeilData.α (E := E)).val w) =
        if bE ∈ w.asIdeal then WithZero.exp (multiplicity w.asIdeal offDiff : ℤ) else 1)
    (h_split : ∀ w : FinPlace E, w.asIdeal ∣ offDiff → bE ∈ w.asIdeal ∨ star bE ∈ w.asIdeal) :
    ∃ L : ℕ, M.Coprime L ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → E), IsTightFrame v 1 L := by
  obtain ⟨t, z, ht_ne, hz, hz_cop, ht_int⟩ :=
    _root_.New.exists_coprime_multiplier_of_intrinsic_host hM h4m hm_div hr_ne hr_sq hr_star
      hb_sub hb_mul hb_star hoff_ne h_tower_eq hv_alpha h_split
  exact _root_.New.exists_coprime_isTightFrame_of_trace_int h_alpha_inv (zero_lt_one.trans hM)
    t ht_ne z hz hz_cop ht_int

/-- Elementary Frobenius combination: for any positive `A, B : ℕ`, there exist `x, y, r : ℕ` with
`1 ≤ x` and `x * A + y * B = Nat.gcd A B * 2 ^ r`. -/
private lemma exists_add_mul_eq_gcd_mul_two_pow {A B : ℕ} (hA : 0 < A) :
    ∃ x y r : ℕ, 1 ≤ x ∧ x * A + y * B = Nat.gcd A B * 2 ^ r := by
  let g : ℕ := Nat.gcd A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA
  let a : ℕ := A / g
  let b : ℕ := B / g
  have ha_mul : a * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have hb_mul : b * g = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at ha_mul; omega
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  let r : ℕ := a * b + a
  have hr_ge : a * b + a ≤ 2 ^ r := (Nat.lt_two_pow_self (n := r)).le
  let n : ℕ := 2 ^ r - a
  have hn_ge : a * b ≤ n := by omega
  have ha_int_pos : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.2 ha_pos
  let y_int : ℤ := ((n : ℤ) * Int.gcdB a b) % (a : ℤ)
  have hy_nn : 0 ≤ y_int := Int.emod_nonneg _ ha_int_pos.ne'
  have hy_lt : y_int < (a : ℤ) := Int.emod_lt_of_pos _ ha_int_pos
  let y : ℕ := y_int.toNat
  have hy_coe : (y : ℤ) = y_int := Int.toNat_of_nonneg hy_nn
  have hy_lt_nat : y < a := by omega
  have hyb_le : y * b ≤ n := (Nat.mul_le_mul_right b hy_lt_nat.le).trans hn_ge
  have h_dvd_int : (a : ℤ) ∣ (n : ℤ) - (y : ℤ) * (b : ℤ) := by
    have hbez : (1 : ℤ) = (a : ℤ) * Int.gcdA a b + (b : ℤ) * Int.gcdB a b := by
      have h := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
      have hgcd1 : (Int.gcd (a : ℤ) (b : ℤ) : ℤ) = 1 := by
        simpa [Int.gcd_natCast_natCast] using congrArg ((↑) : ℕ → ℤ) hcop.gcd_eq_one
      linarith
    have hmod : (a : ℤ) ∣ (n : ℤ) * Int.gcdB a b - (y : ℤ) := by
      rw [hy_coe]
      exact ⟨((n : ℤ) * Int.gcdB a b) / (a : ℤ), by linarith [Int.mul_ediv_add_emod ((n : ℤ) * Int.gcdB a b) (a : ℤ)]⟩
    obtain ⟨k, hk⟩ := hmod
    refine ⟨(n : ℤ) * Int.gcdA a b + (b : ℤ) * k, ?_⟩
    have hmul := congrArg (fun t : ℤ ↦ (n : ℤ) * t) hbez
    linear_combination hmul + (b : ℤ) * hk
  have h_dvd_nat : a ∣ n - y * b := by
    have h1 : ((n - y * b : ℕ) : ℤ) = (n : ℤ) - (y : ℤ) * (b : ℤ) := by
      rw [Nat.cast_sub hyb_le, Nat.cast_mul]
    exact Int.ofNat_dvd.1 (h1 ▸ h_dvd_int)
  let x : ℕ := (n - y * b) / a + 1
  refine ⟨x, y, r, Nat.le_add_left 1 _, ?_⟩
  have hx_eq : x * a + y * b = 2 ^ r := by
    have hdiv : (n - y * b) / a * a = n - y * b := Nat.div_mul_cancel h_dvd_nat
    dsimp only [x]
    rw [add_mul, one_mul, hdiv]
    omega
  calc x * A + y * B = x * (a * g) + y * (b * g) := by rw [ha_mul, hb_mul]
    _ = g * (x * a + y * b) := by ring
    _ = g * 2 ^ r := by rw [hx_eq]

/-- For every totally real number field `k`, there exists an integral tight frame `(I, u, c, L)` of
`𝓞 k` containing `1` (with positive multiplicity) whose length `L > 0` has EVERY prime factor
dividing `2 * NumberField.discr k` (`p = 2 ∨ (p : ℤ) ∣ NumberField.discr k`). -/
lemma _root_.New.exists_totallyReal_frame_with_one_rad_discr
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ∃ (I : Type) (_ : Fintype I) (u : I → 𝓞 k) (c : I → ℕ) (L : ℕ),
      0 < L ∧
      (∃ i₀ : I, u i₀ = 1 ∧ 0 < c i₀) ∧
      (∀ p : ℕ, p.Prime → p ∣ L → p = 2 ∨ (p : ℤ) ∣ NumberField.discr k) ∧
      ∀ σ τ : InfinitePlace k,
        ∑ i : I, (c i : ℝ) * (σ.embedding (u i : k)).re * (τ.embedding (u i : k)).re =
          if σ = τ then (L : ℝ) else 0 := by
  classical
  obtain ⟨u₀, c₀, L₀, hL₀_pos, h1_c, h1_u, hu₀⟩ := exists_totallyReal_frame_with_one k
  suffices h_ind : ∀ (S : Finset ℕ),
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬(p : ℤ) ∣ NumberField.discr k) →
      ∃ (I : Type) (_ : Fintype I) (u : I → 𝓞 k) (c : I → ℕ) (L : ℕ),
        0 < L ∧
        (∃ i₀ : I, u i₀ = 1 ∧ 0 < c i₀) ∧
        (∀ q : ℕ, q.Prime → q ∣ L → q = 2 ∨ (q ∣ L₀ ∧ q ∉ S)) ∧
        ∀ σ τ : InfinitePlace k,
          ∑ i : I, (c i : ℝ) * (σ.embedding (u i : k)).re * (τ.embedding (u i : k)).re =
            if σ = τ then (L : ℝ) else 0 by
    let S : Finset ℕ := L₀.primeFactors.filter fun p ↦ p ≠ 2 ∧ ¬(p : ℤ) ∣ NumberField.discr k
    obtain ⟨I, _, u, c, L, hL_pos, h1, hL_primes, hframe⟩ := h_ind S fun p hp ↦ by
      simp only [S, Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact ⟨hp.1.1, hp.2.1, hp.2.2⟩
    refine ⟨I, inferInstance, u, c, L, hL_pos, h1, fun q hq hqL ↦ ?_, hframe⟩
    rcases hL_primes q hq hqL with rfl | ⟨hqL₀, hqS⟩
    · exact .inl rfl
    · by_contra h_neither
      push Not at h_neither
      exact hqS (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hq, hqL₀, hL₀_pos.ne'⟩, h_neither⟩)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Fin (Module.finrank ℚ k + 1), inferInstance, u₀, c₀, L₀, hL₀_pos, ⟨0, h1_u, h1_c 0⟩,
      fun q _ hqL₀ ↦ .inr ⟨hqL₀, by simp⟩, hu₀⟩
  | @insert p S hpS ih =>
    intro hS
    have ⟨hp_prime, hp2, hp_discr⟩ := hS p (Finset.mem_insert_self p S)
    obtain ⟨I₁, _, u₁, c₁, L₁, hL₁_pos, ⟨i₀, hi₀_u, hi₀_c⟩, hL₁_primes, hframe₁⟩ :=
      ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨u₂, c₂, L₂, hL₂_pos, hL₂_cop, -, hframe₂⟩ :=
      exists_totallyReal_frame_coprime k hp2 hp_discr
    obtain ⟨x, y, r, hx_ge, hcomb⟩ := exists_add_mul_eq_gcd_mul_two_pow hL₁_pos (B := L₂)
    let L : ℕ := Nat.gcd L₁ L₂ * 2 ^ r
    have hL_pos : 0 < L := Nat.mul_pos (Nat.gcd_pos_of_pos_left L₂ hL₁_pos) (by positivity)
    refine ⟨I₁ ⊕ Fin (Module.finrank ℚ k), inferInstance, Sum.elim u₁ u₂,
      Sum.elim (fun i ↦ x * c₁ i) (fun j ↦ y * c₂ j), L, hL_pos,
      ⟨Sum.inl i₀, hi₀_u, Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) hi₀_c⟩,
      fun q hq hqL ↦ ?_, fun σ τ ↦ ?_⟩
    · rcases hq.dvd_mul.1 hqL with hqg | hq2
      · have hqL₁ : q ∣ L₁ := hqg.trans (Nat.gcd_dvd_left L₁ L₂)
        have hqL₂ : q ∣ L₂ := hqg.trans (Nat.gcd_dvd_right L₁ L₂)
        rcases hL₁_primes q hq hqL₁ with rfl | ⟨hqL₀, hqS⟩
        · exact .inl rfl
        · refine .inr ⟨hqL₀, fun hmem ↦ ?_⟩
          rcases Finset.mem_insert.1 hmem with rfl | hmemS
          · exact hq.not_dvd_one (hL₂_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqL₂)
          · exact hqS hmemS
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hq2))
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
      have hs1 : ∑ i : I₁, (x : ℝ) * (c₁ i : ℝ) * (σ.embedding (u₁ i : k)).re *
          (τ.embedding (u₁ i : k)).re =
          (x : ℝ) * ∑ i : I₁, (c₁ i : ℝ) * (σ.embedding (u₁ i : k)).re *
            (τ.embedding (u₁ i : k)).re := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hs2 : ∑ j : Fin (Module.finrank ℚ k), (y : ℝ) * (c₂ j : ℝ) * (σ.embedding (u₂ j : k)).re *
          (τ.embedding (u₂ j : k)).re =
          (y : ℝ) * ∑ j : Fin (Module.finrank ℚ k), (c₂ j : ℝ) * (σ.embedding (u₂ j : k)).re *
            (τ.embedding (u₂ j : k)).re := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs1, hs2, hframe₁ σ τ, hframe₂ σ τ]
      split_ifs
      · exact_mod_cast hcomb
      · simp

/-- Host-independent tensor product of a tight frame `(u, c, L)` of a totally real base `k` with
the powers `{ζ^j : 0 ≤ j < q₁}` of a primitive `q₁`-th root of unity `ζ ∈ 𝓞 E` separating places
above each row of `k`. -/
private lemma isTightFrame_tensor_totallyReal_of_isPrimitiveRoot
    {k E : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    [Field E] [CMType E] [WeilData E] [Algebra k E]
    (h_alpha_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E)
    {q₁ : ℕ} (hq₁ : 0 < q₁) {ζ : 𝓞 E} (hζ : IsPrimitiveRoot (ζ : E) q₁)
    (h_sep : ∀ σ τ : InfinitePlace E,
      σ.comap (algebraMap k E) = τ.comap (algebraMap k E) →
      Φ σ (ζ : E) = Φ τ (ζ : E) → σ = τ)
    {I : Type} [Fintype I] {u : I → 𝓞 k} {c : I → ℕ} {L : ℕ}
    (hu : ∀ σ τ : InfinitePlace k,
      ∑ i : I, (c i : ℝ) * (σ.embedding (u i : k)).re * (τ.embedding (u i : k)).re =
        if σ = τ then (L : ℝ) else 0) :
    IsTightFrame
      (fun p : I × Fin q₁ ↦ algebraMap k E (u p.1 : k) * (ζ : E) ^ p.2.val)
      (fun p : I × Fin q₁ ↦ c p.1) (L * q₁) := by
  classical
  refine ⟨fun p ↦ ?_, fun σ τ ↦ ?_⟩
  · let y : 𝓞 E := RingOfIntegers.mapRingHom (algebraMap k E) (u p.1) * ζ ^ p.2.val
    have hy : algebraMap k E (u p.1 : k) * (ζ : E) ^ p.2.val = (y : E) := by
      simp [y, map_mul, map_pow]
    change (WeilData.α (E := E))⁻¹.val *
      algebraMap E (𝔸f E) (algebraMap k E (u p.1 : k) * (ζ : E) ^ p.2.val) ∈ Ô E
    rw [hy]
    exact mul_mem h_alpha_inv (algebraMap_mem_Ô.2 y.2)
  · let row (v : InfinitePlace E) : InfinitePlace k := v.comap (algebraMap k E)
    have h_real (v : InfinitePlace E) (x : k) :
        Φ v (algebraMap k E x) = (((row v).embedding x).re : ℂ) := by
      have h_mk : InfinitePlace.mk ((Φ v).comp (algebraMap k E)) = row v := by
        dsimp only [row]
        conv_rhs => rw [← mk_Φ v, InfinitePlace.comap_mk]
      have h_isReal := NumberField.IsTotallyReal.complexEmbedding_isReal ((Φ v).comp (algebraMap k E))
      have h_emb : ((Φ v).comp (algebraMap k E)) = (row v).embedding := by
        rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans (InfinitePlace.mk_embedding _).symm) with h | h
        · exact h
        · exact (ComplexEmbedding.isReal_iff.1 h_isReal).symm.trans h
      have h_val : Φ v (algebraMap k E x) = (row v).embedding x := RingHom.congr_fun h_emb x
      have h_im : ((row v).embedding x).im = 0 :=
        Complex.conj_eq_iff_im.1 (RingHom.congr_fun
          (ComplexEmbedding.isReal_iff.1 (NumberField.IsTotallyReal.complexEmbedding_isReal _)) x)
      exact h_val.trans (Complex.ext rfl (by simp [h_im]))
    have h_k_sum :
        ∑ i : I, (c i : ℂ) * Φ σ (algebraMap k E (u i : k)) *
            conj (Φ τ (algebraMap k E (u i : k))) =
          if row σ = row τ then (L : ℂ) else 0 := by
      have h_lhs :
          ∑ i : I, (c i : ℂ) * Φ σ (algebraMap k E (u i : k)) *
              conj (Φ τ (algebraMap k E (u i : k))) =
            ((∑ i : I, (c i : ℝ) * ((row σ).embedding (u i : k)).re *
                ((row τ).embedding (u i : k)).re : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h_real σ (u i : k), h_real τ (u i : k), Complex.conj_ofReal]
      rw [h_lhs, hu (row σ) (row τ)]
      split_ifs <;> simp
    have h_z_sum :
        ∑ j : Fin q₁, Φ σ ((ζ : E) ^ j.val) * conj (Φ τ ((ζ : E) ^ j.val)) =
          if Φ σ (ζ : E) = Φ τ (ζ : E) then (q₁ : ℂ) else 0 := by
      have h_prim (v : InfinitePlace E) : IsPrimitiveRoot (Φ v (ζ : E)) q₁ :=
        hζ.map_of_injective (Φ v).injective
      have h_ne : Φ τ (ζ : E) ≠ 0 := (h_prim τ).ne_zero hq₁.ne'
      have h_conj : conj (Φ τ (ζ : E)) = (Φ τ (ζ : E))⁻¹ :=
        (Complex.inv_eq_conj ((h_prim τ).norm'_eq_one hq₁.ne')).symm
      simp only [map_pow, h_conj, ← mul_pow]
      split_ifs with h_eq
      · simp [h_eq, mul_inv_cancel₀ h_ne]
      · have h_root : (Φ σ (ζ : E) * (Φ τ (ζ : E))⁻¹) ^ q₁ = 1 := by
          rw [mul_pow, inv_pow, (h_prim σ).pow_eq_one, (h_prim τ).pow_eq_one, inv_one, mul_one]
        have h_ne1 : Φ σ (ζ : E) * (Φ τ (ζ : E))⁻¹ ≠ 1 := fun h1 ↦
          h_eq ((mul_inv_eq_one₀ h_ne).1 h1)
        have h_geom : (∑ j : Fin q₁, (Φ σ (ζ : E) * (Φ τ (ζ : E))⁻¹) ^ j.val) *
            (Φ σ (ζ : E) * (Φ τ (ζ : E))⁻¹ - 1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, h_root, sub_self]
        exact (mul_eq_zero.1 h_geom).resolve_right (sub_ne_zero.2 h_ne1)
    have h_prod :
        ∑ p : I × Fin q₁,
            (c p.1 : ℂ) * (Φ σ (algebraMap k E (u p.1 : k) * (ζ : E) ^ p.2.val) *
              conj (Φ τ (algebraMap k E (u p.1 : k) * (ζ : E) ^ p.2.val))) =
          (∑ i : I, (c i : ℂ) * Φ σ (algebraMap k E (u i : k)) *
              conj (Φ τ (algebraMap k E (u i : k)))) *
            (∑ j : Fin q₁, Φ σ ((ζ : E) ^ j.val) * conj (Φ τ ((ζ : E) ^ j.val))) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul]; ring
    rw [h_prod, h_k_sum, h_z_sum]
    by_cases hστ : σ = τ
    · subst hστ; simp [Nat.cast_mul]
    · rw [ite_eq_right hστ]
      split_ifs with h1 h2
      · exact absurd (h_sep σ τ h1 h2) hστ
      · simp
      · simp
      · simp

open scoped Classical in
/-- **Pair of simultaneously coprime tight frames `(v₁, L₁)` and `(v₂, L₂)` (`L₁.Coprime L₂`) on
any intrinsic CM host `F = k(√−δ)` and its cyclotomic tower `E / k`** (`ASSIGNMENTS.md` G5
`coprime frames on the intrinsic host in Lean`).
`v₁` lives in `𝓞 E ⊆ 𝔞₀` with `1 ∈ range v₁` and `L₁ = L^* * q₁` (`1 < L₁`, all prime factors
dividing `2 * |discr k| * q₁`); `v₂` lives in `𝔞₀ = E ∩ α Ô` with `L₁.Coprime L₂`. Works verbatim
on BOTH Stage 1 and Stage 2 (`F = k(√−δ)`). -/
lemma _root_.New.exists_coprime_tightFrame_pair_of_intrinsic_host
    {k E : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    [Field E] [CMType E] [WeilData E] [Algebra k E]
    (h_alpha_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E)
    {q₁ : ℕ} (hq₁ : 1 < q₁) {ζ : 𝓞 E} (hζ : IsPrimitiveRoot (ζ : E) q₁)
    (h_sep : ∀ σ τ : InfinitePlace E,
      σ.comap (algebraMap k E) = τ.comap (algebraMap k E) →
      Φ σ (ζ : E) = Φ τ (ζ : E) → σ = τ)
    {δ m_δ : 𝓞 k} (h4m : 4 * m_δ = δ + 1)
    (hm_div : ∀ p : ℕ, p.Prime → (p = 2 ∨ (p : ℤ) ∣ NumberField.discr k ∨ p ∣ q₁) →
      (p : 𝓞 k) ∣ m_δ)
    {rE bE : 𝓞 E}
    (hr_ne : rE ≠ 0)
    (hr_sq : rE ^ 2 = -RingOfIntegers.mapRingHom (algebraMap k E) δ)
    (hr_star : star rE = -rE)
    (hb_sub : bE - (1 - bE) = rE)
    (hb_mul : bE * (1 - bE) = RingOfIntegers.mapRingHom (algebraMap k E) m_δ)
    (hb_star : star bE = 1 - bE)
    {offDiff : Ideal (𝓞 E)} (hoff_ne : offDiff ≠ ⊥)
    (h_tower_eq : differentIdeal ℤ (𝓞 E) = Ideal.span {rE} * offDiff)
    (hv_alpha : ∀ w : FinPlace E,
      Valued.v ((WeilData.α (E := E)).val w) =
        if bE ∈ w.asIdeal then WithZero.exp (multiplicity w.asIdeal offDiff : ℤ) else 1)
    (h_split : ∀ w : FinPlace E, w.asIdeal ∣ offDiff → bE ∈ w.asIdeal ∨ star bE ∈ w.asIdeal) :
    ∃ (L₁ L₂ : ℕ), 1 < L₁ ∧ L₁.Coprime L₂ ∧
      ∃ (I₁ : Type) (_ : Fintype I₁) (v₁ : I₁ → E) (I₂ : Type) (_ : Fintype I₂) (v₂ : I₂ → E),
        IsTightFrame v₁ 1 L₁ ∧ IsTightFrame v₂ 1 L₂ ∧ (∃ i₁ : I₁, v₁ i₁ = 1) := by
  obtain ⟨I₀, _, u₀, c₀, L₀, hL₀_pos, ⟨i₀, hi₀_u, hi₀_c⟩, hL₀_primes, hu₀⟩ :=
    _root_.New.exists_totallyReal_frame_with_one_rad_discr k
  have hL₁_gt : 1 < L₀ * q₁ := by
    calc 1 < q₁ := hq₁
      _ = 1 * q₁ := (one_mul q₁).symm
      _ ≤ L₀ * q₁ := Nat.mul_le_mul_right q₁ hL₀_pos
  have hv₁_wt := isTightFrame_tensor_totallyReal_of_isPrimitiveRoot h_alpha_inv
    (zero_lt_one.trans hq₁) hζ h_sep hu₀
  have hm_L₁ : ∀ p : ℕ, p.Prime → p ∣ L₀ * q₁ → (p : 𝓞 k) ∣ m_δ := fun p hp hpL ↦ by
    rcases hp.dvd_mul.1 hpL with hpL₀ | hpq₁
    · rcases hL₀_primes p hp hpL₀ with h2 | hdiscr
      · exact hm_div p hp (.inl h2)
      · exact hm_div p hp (.inr (.inl hdiscr))
    · exact hm_div p hp (.inr (.inr hpq₁))
  obtain ⟨L₂, hcop, I₂, _, v₂, hv₂⟩ :=
    _root_.New.exists_coprime_isTightFrame_of_intrinsic_host h_alpha_inv hL₁_gt h4m hm_L₁ hr_ne
      hr_sq hr_star hb_sub hb_mul hb_star hoff_ne h_tower_eq hv_alpha h_split
  refine ⟨L₀ * q₁, L₂, hL₁_gt, hcop, Σ p : I₀ × Fin q₁, Fin (c₀ p.1), inferInstance,
    fun x ↦ algebraMap k E (u₀ x.1.1 : k) * (ζ : E) ^ x.1.2.val, I₂, inferInstance, v₂,
    hv₁_wt.repeat_vectors, hv₂, ⟨⟨(i₀, ⟨0, zero_lt_one.trans hq₁⟩), ⟨0, hi₀_c⟩⟩, ?_⟩⟩
  simp [hi₀_u]

/-- **Unconditional pair of coprime tight frames `(v₁, L₁)` and `(v₂, L₂)` (`L₁.Coprime L₂`) on
the intrinsic CM host tower `P.E s = F(ζ_{q₁})` (`F = k(√−δ)`) for every totally real `kBase`**
(independent of `p`, containing `1` in `v₁`, routed through
`New.exists_coprime_tightFrame_pair_of_intrinsic_host`). -/
lemma exists_coprime_tightFrame_pair {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s : ℕ) :
    ∃ (L₁ L₂ : ℕ), 1 < L₁ ∧ L₁.Coprime L₂ ∧
      ∃ (I₁ : Type) (_ : Fintype I₁) (v₁ : I₁ → P.E s)
        (I₂ : Type) (_ : Fintype I₂) (v₂ : I₂ → P.E s),
        IsTightFrame v₁ 1 L₁ ∧ IsTightFrame v₂ 1 L₂ ∧ (∃ i₁ : I₁, v₁ i₁ = 1) := by
  have h8_dvd : (8 : 𝓞 kBase) ∣ P.δ + 1 := by
    obtain ⟨a, ha⟩ := (by norm_num : 16 ∣ 18480).trans P.dvd_18480
    obtain ⟨c, hc⟩ := P.q₀_dvd_and_not_dvd.1
    refine ⟨(a : 𝓞 kBase) * c, ?_⟩
    have h2 : (2 : 𝓞 kBase) * (P.δ + 1) = (2 : 𝓞 kBase) * (8 * ((a : 𝓞 kBase) * c)) := by
      calc (2 : 𝓞 kBase) * (P.δ + 1) = (P.q₀ : 𝓞 kBase) * c := hc
        _ = ((16 * a : ℕ) : 𝓞 kBase) * c := by rw [ha]
        _ = (2 : 𝓞 kBase) * (8 * ((a : 𝓞 kBase) * c)) := by push_cast; ring
    exact mul_left_cancel₀ (by norm_num : (2 : 𝓞 kBase) ≠ 0) h2
  obtain ⟨r₈, hr₈⟩ := h8_dvd
  let m_δ : 𝓞 kBase := 2 * r₈
  have h4m : (4 : 𝓞 kBase) * m_δ = P.δ + 1 := by
    change 4 * (2 * r₈) = P.δ + 1
    rw [hr₈]; ring
  have hm_div : ∀ p : ℕ, p.Prime → (p = 2 ∨ (p : ℤ) ∣ NumberField.discr kBase ∨ p ∣ P.q₁ s) →
      (p : 𝓞 kBase) ∣ m_δ := by
    intro p hp hp_case
    have hp_q₀ : p ∣ P.q₀ := by
      rcases hp_case with rfl | hdiscr | hq₁
      · exact P.two_dvd_q₀
      · exact ((prime_dvd_discrRad_iff kBase hp).2 hdiscr).trans P.discrRad_dvd_q₀
      · rcases hp.dvd_mul.1 hq₁ with h1 | h2
        · exact h1
        · rw [towerDeg] at h2
          rcases hp.dvd_mul.1 h2 with h3 | h2p
          · exact (hp.dvd_of_dvd_pow h3).trans P.three_dvd_q₀
          · exact (hp.dvd_of_dvd_pow h2p).trans P.two_dvd_q₀
    rcases hp.eq_two_or_odd' with rfl | h_odd
    · exact ⟨r₈, by simp [m_δ]⟩
    · have hp_dvd_8m : (p : 𝓞 kBase) ∣ 8 * m_δ := by
        obtain ⟨u, hu⟩ := hp_q₀
        obtain ⟨c, hc⟩ := P.q₀_dvd_and_not_dvd.1
        refine ⟨(u : 𝓞 kBase) * c, ?_⟩
        calc (8 : 𝓞 kBase) * m_δ = 2 * (4 * m_δ) := by ring
          _ = 2 * (P.δ + 1) := by rw [h4m]
          _ = (P.q₀ : 𝓞 kBase) * c := hc
          _ = ((p * u : ℕ) : 𝓞 kBase) * c := by rw [hu]
          _ = (p : 𝓞 kBase) * ((u : 𝓞 kBase) * c) := by push_cast; ring
      have hcop8 : Nat.Coprime p 8 := h_odd.coprime_two_right.pow_right 3
      have hbez := Nat.gcd_eq_gcd_ab p 8
      rw [hcop8.gcd_eq_one] at hbez
      obtain ⟨w, hw⟩ := hp_dvd_8m
      refine ⟨(p.gcdA 8 : 𝓞 kBase) * m_δ + (p.gcdB 8 : 𝓞 kBase) * w, ?_⟩
      have h1 : (1 : 𝓞 kBase) = (p : 𝓞 kBase) * (p.gcdA 8 : 𝓞 kBase) + 8 * (p.gcdB 8 : 𝓞 kBase) := by
        have h_int : (1 : ℤ) = (p : ℤ) * p.gcdA 8 + 8 * p.gcdB 8 := by push_cast at hbez; linarith
        exact_mod_cast h_int
      calc m_δ = 1 * m_δ := (one_mul _).symm
        _ = ((p : 𝓞 kBase) * (p.gcdA 8 : 𝓞 kBase) + 8 * (p.gcdB 8 : 𝓞 kBase)) * m_δ := by rw [← h1]
        _ = (p : 𝓞 kBase) * ((p.gcdA 8 : 𝓞 kBase) * m_δ) + (p.gcdB 8 : 𝓞 kBase) * (8 * m_δ) := by ring
        _ = (p : 𝓞 kBase) * ((p.gcdA 8 : 𝓞 kBase) * m_δ + (p.gcdB 8 : 𝓞 kBase) * w) := by rw [hw]; ring
  have hβ_prod : P.betaFInE s * (1 - P.betaFInE s) =
      RingOfIntegers.mapRingHom (algebraMap kBase (P.E s)) m_δ := by
    have h4 : (4 : 𝓞 (P.E s)) * (P.betaFInE s * (1 - P.betaFInE s)) =
        (4 : 𝓞 (P.E s)) * RingOfIntegers.mapRingHom (algebraMap kBase (P.E s)) m_δ := by
      have h1 := P.four_mul_betaFInE_mul_one_sub s
      change (4 : 𝓞 (P.E s)) * (P.betaFInE s * (1 - P.betaFInE s)) =
        1 + RingOfIntegers.mapRingHom (algebraMap kBase (P.E s)) P.δ at h1
      rw [h1, show (1 : 𝓞 (P.E s)) + RingOfIntegers.mapRingHom (algebraMap kBase (P.E s)) P.δ =
          RingOfIntegers.mapRingHom (algebraMap kBase (P.E s)) (P.δ + 1) by
        rw [map_add, map_one, add_comm], ← h4m, map_mul, map_ofNat]
    exact mul_left_cancel₀ (by norm_num : (4 : 𝓞 (P.E s)) ≠ 0) h4
  have hb_sub : P.betaFInE s - (1 - P.betaFInE s) = P.rEInt s := by
    change algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.betaF -
        (1 - algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.betaF) =
      algebraMap (𝓞 P.F) (𝓞 (P.E s)) (2 * P.betaF - 1)
    rw [map_sub, map_mul, map_ofNat, map_one]
    ring
  have hq₁_gt : 1 < P.q₁ s := by
    have h12 : 12 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) P.twelve_dvd_q₁
    omega
  have h_sep : ∀ σ τ : InfinitePlace (P.E s),
      σ.comap (algebraMap kBase (P.E s)) = τ.comap (algebraMap kBase (P.E s)) →
      Φ σ (P.zetaInt s : P.E s) = Φ τ (P.zetaInt s : P.E s) → σ = τ := by
    intro σ τ hrow hζeq
    apply P.placeRow_placeCoord_injective s
    refine Prod.ext hrow ?_
    rw [P.placeCoord_eq_iff s, ← P.phi_zeta_eq_zetaC_pow s τ]
    exact hζeq
  exact _root_.New.exists_coprime_tightFrame_pair_of_intrinsic_host (k := kBase) (E := P.E s)
    P.inv_alpha_mem hq₁_gt (P.isPrimitiveRoot_zeta (s := s)) h_sep h4m
    hm_div P.rEInt_ne_zero P.rEInt_sq P.star_rEInt hb_sub hβ_prod (P.star_betaFInE s)
    (P.offHostDifferent_ne_bot (s := s))
    (P.differentIdeal_eq_span_rEInt_mul_offHostDifferent (s := s))
    (P.v_alpha_apply (s := s))
    (fun _ hdvd ↦ P.betaFInE_mem_or_star_mem_of_dvd_offHostDifferent hdvd)

/-- **Unconditional coprime tight frame (`P : Parameters kBase`, every prime `p`; discharges
Target 7 / `prob:weil` Clause (4) unconditionally on the intrinsic CM host `F = k(√−δ)` for every
totally real `k`).** Derived directly from `exists_coprime_tightFrame_pair` (one `p`-independent
pair `(L₁, L₂)` with `L₁.Coprime L₂`). -/
lemma exists_coprime_isTightFrame_sq {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s p : ℕ) [hp : Fact p.Prime] :
    ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → P.E s), IsTightFrame w 1 (b * b) := by
  classical
  obtain ⟨L₁, L₂, -, hcop, I₁, _, v₁, I₂, _, v₂, hv₁, hv₂, -⟩ := P.exists_coprime_tightFrame_pair s
  have h_sq_tf {I : Type} [Fintype I] {v : I → P.E s} {L : ℕ} (hv : IsTightFrame v 1 L) :
      IsTightFrame (fun x : Σ _ : I, Fin L ↦ v x.1) 1 (L * L) := by
    have hL : IsTightFrame v (fun _ ↦ L) (L * L) :=
      ⟨hv.finiteImage_mem, fun σ τ ↦ by
        have h := congrArg ((L : ℂ) * ·) (hv.sum_mul_conj σ τ)
        simp only [Pi.one_apply, Nat.cast_one, one_mul, Finset.mul_sum, mul_ite, mul_zero] at h
        simpa [Nat.cast_mul] using h⟩
    exact hL.repeat_vectors
  by_cases h1 : p ∣ L₁
  · have h2 : p.Coprime L₂ := hp.out.coprime_iff_not_dvd.2 fun hL₂ ↦
      hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hL₂)
    exact ⟨L₂, h2, Σ _ : I₂, Fin L₂, inferInstance, fun x ↦ v₂ x.1, h_sq_tf hv₂⟩
  · exact ⟨L₁, hp.out.coprime_iff_not_dvd.2 h1, Σ _ : I₁, Fin L₁, inferInstance,
      fun x ↦ v₁ x.1, h_sq_tf hv₁⟩

end Parameters

end New

end IntrinsicCoprimeFrames

end
