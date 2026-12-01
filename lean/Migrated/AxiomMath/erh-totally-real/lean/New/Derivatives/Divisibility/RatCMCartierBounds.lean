import New.Derivatives.Divisibility.CubicalOrigin
import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Vacuum.StandardDataProducts

/-!
# Multi-Place `ERH.CMFieldPatternInputs` on the Rational Cyclotomic Tower `P.E s`

Constructs `ERH.CMFieldPatternInputs (P.E s) p` directly for `P : New.Parameters ℚ` at every
stage `s : ℕ` (arbitrary degree `[P.E s : ℚ] = 2 * φ(P.q₁ s)`, handling both inert places and
conjugate split pairs simultaneously) and every good non-split prime `p` (`p ∤ P.q₁ s`, `p ≠ P.d`),
together with Cartier-radius integrality of `P.ratCoordSeries s τ`.

This discharges the good-prime hypothesis `h_cm` of
`New.Parameters.hasStandardDataDivisibility_of_thetaModel` (`ThetaLiftGauge.lean`) and
`ERH.ThetaModelEndpointDivisibilityInputs.cmField_inputs` (`EndpointInputs.lean`) for the `k = ℚ`
theta model (`P.ratUnitSeries s`, `P.ratCoordSeries s`), enabling the `k = ℚ` instantiation of
`ERH.main_of_thetaModel`.
-/

noncomputable section

open NumberField Finset MvPowerSeries ComplexConjugate Filter Topology
open New New.Parameters New.CMLattice New.Raynaud

namespace ERH

/-! ## 1. Combinatorics, Torus Weights, and Teichmüller Approximation on `P.E s` -/

section RatCombinatoricsAndTorus

open scoped Classical

private lemma chiK_eq_neg_one_of_not_splits_ne_d (P : Parameters ℚ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_d : p ≠ P.d) :
    chiK P.d p = -1 := by
  have hq_norm : (primeBelow (P.basePlace (k := ℚ)) (p := p)).q = p :=
    (splitsCompletely_rat hp.out _ (natCast_mem_primeBelow P.basePlace)).1
  have hqc : P.quadChar (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal =
      ((chiK P.d p : ℤ) : ℂ) := by
    rw [P.quadChar_rat, hq_norm]
  have h_ne_one : chiK P.d p ≠ 1 := by
    intro h1
    apply hp_ns
    have hq_ne_neg1 : P.quadChar (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal ≠ -1 := by
      rw [hqc, h1]; norm_num
    have hF_discr : ¬(p : ℤ) ∣ NumberField.discr P.F :=
      P.not_dvd_discr_F hp.out (by
        rw [NumberField.discr_rat]
        exact Int.natCast_dvd_natCast.not.2 hp.out.not_dvd_one) hp_d
    intro w hw
    have hwq : (p : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) := by
      change algebraMap (𝓞 ℚ) (𝓞 P.F) (p : 𝓞 ℚ) ∈ w.asIdeal
      simpa using hw
    have hcomap : w.asIdeal.under (𝓞 ℚ) = (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal := by
      let q1 : FinPlace ℚ := ⟨w.asIdeal.under (𝓞 ℚ), Ideal.IsPrime.under (𝓞 ℚ) w.asIdeal, fun hbot ↦ by
        rw [hbot, Ideal.mem_bot] at hwq
        exact hp.out.ne_zero (Nat.cast_injective hwq)⟩
      have h1_mem : q1 ∈ finPlacesAbove ℚ p := (mem_finPlacesAbove_iff hp.out).2 hwq
      have h2_mem : primeBelow (P.basePlace (k := ℚ)) (p := p) ∈ finPlacesAbove ℚ p :=
        (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace)
      have hcard : #(finPlacesAbove ℚ p) = 1 := by
        have hsum := sum_localDeg_eq_finrank ℚ hp.out
        have h1deg : ∀ v ∈ finPlacesAbove ℚ p, v.localDeg = 1 := fun v hv ↦ by
          have hv_mem : (p : 𝓞 ℚ) ∈ v.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hv
          have hsp := splitsCompletely_rat hp.out v hv_mem
          have hv_ram : v.asIdeal.ramificationIdx ℤ = 1 :=
            ramificationIdx_eq_one_of_not_dvd_discr
              (by rw [NumberField.discr_rat]; exact Int.natCast_dvd_natCast.not.2 hp.out.not_dvd_one)
              hv_mem
          rw [FinPlace.localDeg, hv_ram, one_mul]
          have hqp : v.q = p ^ v.asIdeal.inertiaDeg ℤ := v.q_eq_pow_inertiaDeg hv_mem
          rw [hsp.1] at hqp
          exact (Nat.pow_right_injective hp.out.two_le (by simpa using hqp.symm))
        rw [Finset.sum_congr rfl h1deg, Finset.sum_const, smul_eq_mul, mul_one,
          Module.finrank_self] at hsum
        exact hsum
      obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 hcard
      have heq : q1 = primeBelow (P.basePlace (k := ℚ)) (p := p) := by
        rw [hv0, Finset.mem_singleton] at h1_mem h2_mem
        exact h1_mem.trans h2_mem.symm
      exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal heq
    have hcomap' : Ideal.comap (@algebraMap (𝓞 ℚ) (𝓞 P.F) _ _
        (@inst_ringOfIntegersAlgebra ℚ P.F _ _ P.instAlgebrakF)) w.asIdeal =
        (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal := by
      have halg : P.instAlgebrakF = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
      rw [halg]; exact hcomap
    have hqw : w.q = (primeBelow (P.basePlace (k := ℚ)) (p := p)).q :=
      (P.quadChar_ne_neg_one_iff_q_eq hcomap').1 hq_ne_neg1
    have hram : w.asIdeal.ramificationIdx ℤ = 1 := ramificationIdx_eq_one_of_not_dvd_discr hF_discr hw
    have hnot_sq : (p : 𝓞 P.F) ∉ w.asIdeal ^ 2 := by
      intro hmem2
      have hle : Ideal.span {(p : 𝓞 P.F)} ≤ w.asIdeal ^ 2 := (Ideal.span_singleton_le_iff_mem _).2 hmem2
      have hdvd : w.asIdeal ^ 2 ∣ Ideal.span {(p : 𝓞 P.F)} := Ideal.dvd_iff_le.2 hle
      have hmult := New.ramificationIdx_eq_multiplicity_natCast hw
      rw [hram] at hmult
      have hfin : FiniteMultiplicity w.asIdeal (Ideal.span {(p : 𝓞 P.F)}) :=
        FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime) (by
          simp [hp.out.ne_zero])
      have hle2 : 2 ≤ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 P.F)}) :=
        hfin.le_multiplicity_of_pow_dvd hdvd
      omega
    exact ⟨hqw.trans hq_norm, hnot_sq⟩
  rcases ramified_or_inert h_ne_one with ⟨hpd, _⟩ | ⟨_, h_neg, _⟩
  · exact absurd hpd hp_d
  · exact h_neg

private lemma cmFieldWord_exitTimes_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s) :
    (cmFieldWord (P.E s) p).exitTimes ((cmFieldWord_markEquiv (P.E s) p).symm τ) =
      {e : ℕ | Odd e} := by
  have hp_inert : chiK P.d p = -1 := chiK_eq_neg_one_of_not_splits_ne_d P hp_ns hp_d
  rw [cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 (not_dvd_discr_of_not_dvd_q₁ P hp_q1) hp_d τ]
  ext e
  change P.IsConjugatePartner s p e τ ↔ Odd e
  rw [P.isConjugatePartner_rat_iff, partnerExponents]
  simp [hp_d, hp_inert]

private lemma cmFieldWord_mark_iterate_iff_even (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s) (e : ℕ) :
    (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[e] (Φ τ)) ↔ Even e := by
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · simp only [Function.iterate_zero, id_eq, Even.zero, iff_true]
    exact ((cmFieldWord_markEquiv (P.E s) p).symm τ).2
  · have hex := Set.ext_iff.1 (cmFieldWord_exitTimes_rat P hp_ns hp_q1 hp_d τ) e
    change (0 < e ∧ ¬(cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[e] (Φ τ))) ↔ Odd e
      at hex
    rw [and_iff_right hpos] at hex
    rw [← Nat.not_odd_iff_even, ← hex, not_not]

private lemma cmFieldWord_mark_g_iff_not_mark (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (σ : P.E s →+* ℂ) :
    (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g σ) ↔
      ¬(cmFieldWord (P.E s) p).mark σ := by
  let W := cmFieldWord (P.E s) p
  by_cases hσ : W.mark σ
  · let τ : P.Φ s := cmFieldWord_markEquiv (P.E s) p ⟨σ, hσ⟩
    have hΦ : Φ τ = σ := hσ.symm
    have h1 := cmFieldWord_mark_iterate_iff_even P hp_ns hp_q1 hp_d τ 1
    rw [Function.iterate_one, hΦ] at h1
    have hng : ¬W.mark (W.g σ) := by simpa [W] using h1
    exact ⟨fun hg ↦ absurd hg hng, fun hns ↦ absurd hσ hns⟩
  · have hcσ : W.mark (W.c σ) := (W.cm σ).2 hσ
    let τ : P.Φ s := cmFieldWord_markEquiv (P.E s) p ⟨W.c σ, hcσ⟩
    have hΦ : Φ τ = W.c σ := hcσ.symm
    have h1 := cmFieldWord_mark_iterate_iff_even P hp_ns hp_q1 hp_d τ 1
    rw [Function.iterate_one, hΦ, ← W.comm σ, W.cm (W.g σ)] at h1
    have hg : W.mark (W.g σ) := not_not.1 (by simpa [W] using h1)
    exact ⟨fun _ ↦ hσ, fun _ ↦ hg⟩

private lemma cmFieldWord_mark_g_symm_iff_not_mark (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (σ : P.E s →+* ℂ) :
    (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g.symm σ) ↔
      ¬(cmFieldWord (P.E s) p).mark σ := by
  have h := cmFieldWord_mark_g_iff_not_mark P hp_ns hp_q1 hp_d ((cmFieldWord (P.E s) p).g.symm σ)
  rw [Equiv.apply_symm_apply] at h
  tauto

private lemma cmFieldWord_predExp_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s) :
    (cmFieldWord (P.E s) p).predExp ((cmFieldWord_markEquiv (P.E s) p).symm τ) = 2 := by
  let W := cmFieldWord (P.E s) p
  let r : W.Mark := (cmFieldWord_markEquiv (P.E s) p).symm τ
  have h0 : ¬W.mark (W.g.symm^[0] (W.g.symm r.1)) := by
    rw [Function.iterate_zero, id_eq, cmFieldWord_mark_g_symm_iff_not_mark P hp_ns hp_q1 hp_d]
    exact not_not.2 r.2
  have h1 : W.mark (W.g.symm^[1] (W.g.symm r.1)) := by
    rw [Function.iterate_one, cmFieldWord_mark_g_symm_iff_not_mark P hp_ns hp_q1 hp_d,
      cmFieldWord_mark_g_symm_iff_not_mark P hp_ns hp_q1 hp_d]
    exact not_not.2 r.2
  exact (W.predExp_eq_iff r 1).2 ⟨h1, fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    exact h0⟩

private lemma cmFieldWord_radius_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s) :
    (cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm τ) =
      varpiValuation P.d p := by
  have hp_inert : chiK P.d p = -1 := chiK_eq_neg_one_of_not_splits_ne_d P hp_ns hp_d
  have hq_eq : primeNorm P.d p = p ^ 2 := by rw [primeNorm, ite_eq_left hp_inert]
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h_inv_sq_lt : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 two_ne_zero)
  have h_val : varpiValuation P.d p = 1 / ((p : ℝ) ^ 2 - 1) := by
    rw [varpiValuation, piPrimeValuation, ite_eq_right hp_d, hq_eq]
    push_cast; rfl
  rw [h_val, NativeCMWord.radius]
  have hf_eq (j : ℕ) :
      (if 0 < j ∧ (cmFieldWord (P.E s) p).mark
            ((cmFieldWord (P.E s) p).g^[j] ((cmFieldWord_markEquiv (P.E s) p).symm τ).1)
        then (p : ℝ)⁻¹ ^ j else 0) =
      if 0 < j ∧ Even j then (p : ℝ)⁻¹ ^ j else 0 := by
    have hiff := cmFieldWord_mark_iterate_iff_even P hp_ns hp_q1 hp_d τ j
    by_cases h1 : 0 < j ∧ Even j
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, hiff.2 h1.2⟩]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 ⟨h.1, hiff.1 h.2⟩)]
  simp_rw [hf_eq]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by dsimp only at h; omega
  have hsupp : Function.support (fun j : ℕ ↦ if 0 < j ∧ Even j then (p : ℝ)⁻¹ ^ j else 0) ⊆
      Set.range (fun k : ℕ ↦ 2 * (k + 1)) := by
    intro j hj
    have hcond : 0 < j ∧ Even j := by by_contra h; exact hj (by simp [h])
    obtain ⟨k, hk⟩ := hcond.2
    exact ⟨k - 1, by dsimp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  have hterm (k : ℕ) :
      (if 0 < 2 * (k + 1) ∧ Even (2 * (k + 1)) then (p : ℝ)⁻¹ ^ (2 * (k + 1)) else 0) =
        ((p : ℝ) ^ 2)⁻¹ * (((p : ℝ) ^ 2)⁻¹) ^ k := by
    rw [ite_eq_left ⟨by omega, even_two_mul _⟩, mul_add, mul_one, pow_add, pow_mul, inv_pow,
      inv_pow, mul_comm]
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h_inv_sq_lt]
  have hp2_ne : (p : ℝ) ^ 2 ≠ 0 := by positivity
  have hsub_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hp2_ne, hsub_ne]

/-- The predecessor mark of `τ : P.Φ s` in `ERH.cmFieldWord (P.E s) p`. -/
private noncomputable def ratPredMark (P : Parameters ℚ) {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) : P.Φ s :=
  cmFieldWord_markEquiv (P.E s) p
    ((cmFieldWord (P.E s) p).predMark ((cmFieldWord_markEquiv (P.E s) p).symm τ))

private lemma phi_ratPredMark (P : Parameters ℚ) {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s) :
    (cmFieldWord (P.E s) p).g^[2] (Φ (ratPredMark P (p := p) τ)) = Φ τ := by
  let W := cmFieldWord (P.E s) p
  let r : W.Mark := (cmFieldWord_markEquiv (P.E s) p).symm τ
  have hpe : W.predExp r = 2 := cmFieldWord_predExp_rat P hp_ns hp_q1 hp_d τ
  have hval : Φ (ratPredMark P (p := p) τ) = (W.predMark r).1 := (W.predMark r).2.symm
  rw [hval]
  have hpm : (W.predMark r).1 = W.g.symm^[W.predExp r] r.1 := by
    simp [NativeCMWord.predMark, NativeCMWord.predExp, Function.iterate_succ_apply]
  rw [hpm, hpe]
  change W.g^[2] (W.g.symm^[2] (Φ τ)) = Φ τ
  simp [Function.iterate_succ_apply']

private lemma cmTorusNorm_pow_p {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (γ : cmSimilitudeTorus E p h_unram) :
    cmTorusNorm E p h_unram γ ^ p = cmTorusNorm E p h_unram γ := by
  change teichmullerZMod p γ.1.2.2 ^ p = teichmullerZMod p γ.1.2.2
  have hzp : γ.1.2.2 ^ p = γ.1.2.2 := by
    calc γ.1.2.2 ^ p = γ.1.2.2 ^ (p - 1) * γ.1.2.2 := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      _ = γ.1.2.2 := by rw [ZMod.units_pow_card_sub_one_eq_one, one_mul]
  rw [← map_pow, hzp]

lemma cmTorusNorm_pow_p_pow {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (γ : cmSimilitudeTorus E p h_unram) (k : ℕ) :
    cmTorusNorm E p h_unram γ ^ p ^ k = cmTorusNorm E p h_unram γ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, cmTorusNorm_pow_p]

/-- Extended Teichmüller weight on ALL embeddings `σ : E →+* ℂ` (both marks and conjugates),
agreeing with `ERH.cmTorusWeight` on marks `Φ τ`. -/
noncomputable def embTorusWeight {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (σ : E →+* ℂ) (γ : cmSimilitudeTorus E p h_unram) : ℂ_[p]ˣ :=
  match cmFieldTorusEquiv E p h_unram σ with
  | Sum.inl ⟨i, x⟩ => teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ x.1
  | Sum.inr ⟨j, x, false⟩ => teichmullerSplit E p h_unram j (γ.1.2.1 j).1 ^ p ^ x.1
  | Sum.inr ⟨j, x, true⟩ => teichmullerSplit E p h_unram j (γ.1.2.1 j).2 ^ p ^ x.1

theorem embTorusWeight_phi_eq {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (τ : InfinitePlace E) (γ : cmSimilitudeTorus E p h_unram) :
    embTorusWeight h_unram (Φ τ) γ = cmTorusWeight E p h_unram τ γ := by
  let W := cmFieldTorusWord E p h_unram
  set r := (cmFieldTorus_markEquiv E p h_unram).symm τ with hr_def
  have hr_eq : cmFieldTorusEquiv E p h_unram (Φ τ) = r.1 := by
    have h1 : (cmFieldTorusEquiv E p h_unram).symm r.1 = Φ τ := by
      have h2 := (cmFieldTorus_markEquiv E p h_unram).apply_symm_apply τ
      change cmFieldWord_markEquiv E p ⟨(cmFieldTorusEquiv E p h_unram).symm r.1, _⟩ = τ at h2
      have h3 := ((cmFieldTorusEquiv_symm_mark E p h_unram r.1).2 r.2)
      change (cmFieldTorusEquiv E p h_unram).symm r.1 = Φ (InfinitePlace.mk _) at h3
      exact h3.trans (congrArg Φ h2)
    exact (Equiv.eq_symm_apply (cmFieldTorusEquiv E p h_unram)).1 h1.symm
  unfold embTorusWeight cmTorusWeight
  rw [hr_eq, ← hr_def]
  rcases hr : r with ⟨⟨i, x⟩ | ⟨j, x, o⟩, hrm⟩
  · rfl
  · cases o
    · have hb : (cmFieldTorusWord E p h_unram).bZ' j x.1 = 1 := by
        simpa [TorusCMWord.mark_inr] using hrm
      simp [TorusCMWord.markEquiv, markData, hb]
    · have hb : (cmFieldTorusWord E p h_unram).bZ' j x.1 ≠ 1 := by
        simpa [TorusCMWord.mark_inr] using hrm
      simp [TorusCMWord.markEquiv, markData, hb]

private lemma embTorusWeight_g {E : Type} [Field E] [CMType E] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (σ : E →+* ℂ) (γ : cmSimilitudeTorus E p h_unram) :
    embTorusWeight h_unram ((cmFieldWord E p).g σ) γ = embTorusWeight h_unram σ γ ^ p := by
  let e := cmFieldTorusEquiv E p h_unram
  have hg : e ((cmFieldWord E p).g σ) = (cmFieldTorusWord E p h_unram).toNativeCMWord.g (e σ) := by
    apply e.symm.injective
    rw [Equiv.symm_apply_apply, cmFieldTorusEquiv_symm_g, Equiv.symm_apply_apply]
  unfold embTorusWeight
  rw [hg]
  rcases hσ : e σ with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.g_inl]
    dsimp only
    rw [← pow_mul, ← pow_succ]
    have hcard : Fintype.card (CMResFieldInert E p i) = p ^ (2 * (cmFieldTorusWord E p h_unram).m i) :=
      @card_resField_inert E _ _ p _ _ h_unram i (instFintypeCMResFieldInert i)
    have hpow : teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (2 * (cmFieldTorusWord E p h_unram).m i) =
        teichmullerInert E p h_unram i (γ.1.1 i) := by
      have hu : (γ.1.1 i) ^ (p ^ (2 * (cmFieldTorusWord E p h_unram).m i) - 1) = 1 := by
        have hc : Fintype.card (CMResFieldInert E p i)ˣ =
            p ^ (2 * (cmFieldTorusWord E p h_unram).m i) - 1 := by
          rw [Fintype.card_units, hcard]
        rw [← hc]; exact pow_card_eq_one
      have h1 : 1 ≤ p ^ (2 * (cmFieldTorusWord E p h_unram).m i) := Nat.one_le_pow _ _ hp.out.pos
      calc teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (2 * (cmFieldTorusWord E p h_unram).m i)
          = teichmullerInert E p h_unram i (γ.1.1 i) ^ (p ^ (2 * (cmFieldTorusWord E p h_unram).m i) - 1) *
              teichmullerInert E p h_unram i (γ.1.1 i) := by
            rw [← pow_succ, Nat.sub_add_cancel h1]
        _ = teichmullerInert E p h_unram i (γ.1.1 i) := by rw [← map_pow, hu, map_one, one_mul]
    by_cases hlt : x.1 + 1 < 2 * (cmFieldTorusWord E p h_unram).m i
    · simp [Nat.mod_eq_of_lt hlt]
    · have heq : x.1 + 1 = 2 * (cmFieldTorusWord E p h_unram).m i := by have := x.2; omega
      simp [heq, hpow]
  · rw [TorusCMWord.g_inr]
    have hcard : Fintype.card (CMResFieldSplit E p j) = p ^ (cmFieldTorusWord E p h_unram).h j :=
      @card_resField_split E _ _ p _ _ h_unram j (instFintypeCMResFieldSplit j)
    have hpow_u (u : (CMResFieldSplit E p j)ˣ) :
        teichmullerSplit E p h_unram j u ^ p ^ (cmFieldTorusWord E p h_unram).h j =
          teichmullerSplit E p h_unram j u := by
      have hu : u ^ (p ^ (cmFieldTorusWord E p h_unram).h j - 1) = 1 := by
        have hc : Fintype.card (CMResFieldSplit E p j)ˣ =
            p ^ (cmFieldTorusWord E p h_unram).h j - 1 := by
          rw [Fintype.card_units, hcard]
        rw [← hc]; exact pow_card_eq_one
      have h1 : 1 ≤ p ^ (cmFieldTorusWord E p h_unram).h j := Nat.one_le_pow _ _ hp.out.pos
      calc teichmullerSplit E p h_unram j u ^ p ^ (cmFieldTorusWord E p h_unram).h j
          = teichmullerSplit E p h_unram j u ^ (p ^ (cmFieldTorusWord E p h_unram).h j - 1) *
              teichmullerSplit E p h_unram j u := by
            rw [← pow_succ, Nat.sub_add_cancel h1]
        _ = teichmullerSplit E p h_unram j u := by rw [← map_pow, hu, map_one, one_mul]
    cases o <;> dsimp only <;> rw [← pow_mul, ← pow_succ]
    · by_cases hlt : x.1 + 1 < (cmFieldTorusWord E p h_unram).h j
      · simp [Nat.mod_eq_of_lt hlt]
      · have heq : x.1 + 1 = (cmFieldTorusWord E p h_unram).h j := by have := x.2; omega
        simp [heq, hpow_u]
    · by_cases hlt : x.1 + 1 < (cmFieldTorusWord E p h_unram).h j
      · simp [Nat.mod_eq_of_lt hlt]
      · have heq : x.1 + 1 = (cmFieldTorusWord E p h_unram).h j := by have := x.2; omega
        simp [heq, hpow_u]

lemma embTorusWeight_g_iterate {E : Type} [Field E] [CMType E] {p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (k : ℕ) (σ : E →+* ℂ) (γ : cmSimilitudeTorus E p h_unram) :
    embTorusWeight h_unram ((cmFieldWord E p).g^[k] σ) γ = embTorusWeight h_unram σ γ ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', embTorusWeight_g, ih, ← pow_mul, ← pow_succ]

theorem embTorusWeight_mul_conj {E : Type} [Field E] [CMType E] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (σ : E →+* ℂ) (γ : cmSimilitudeTorus E p h_unram) :
    embTorusWeight h_unram σ γ * embTorusWeight h_unram ((starRingEnd ℂ).comp σ) γ =
      cmTorusNorm E p h_unram γ := by
  let e := cmFieldTorusEquiv E p h_unram
  have hc : e ((starRingEnd ℂ).comp σ) = (cmFieldTorusWord E p h_unram).toNativeCMWord.c (e σ) := by
    apply e.symm.injective
    rw [Equiv.symm_apply_apply, cmFieldTorusEquiv_symm_c, Equiv.symm_apply_apply]
    rfl
  unfold embTorusWeight
  rw [hc]
  rcases hσ : e σ with ⟨i, x⟩ | ⟨j, x, o⟩
  · rw [TorusCMWord.c_inl]
    dsimp only
    have hcard : Fintype.card (CMResFieldInert E p i) = p ^ (2 * (cmFieldTorusWord E p h_unram).m i) :=
      @card_resField_inert E _ _ p _ _ h_unram i (instFintypeCMResFieldInert i)
    have hpow_period (k : ℕ) :
        teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (k % (2 * (cmFieldTorusWord E p h_unram).m i)) =
          teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ k := by
      have hu : teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (2 * (cmFieldTorusWord E p h_unram).m i) =
          teichmullerInert E p h_unram i (γ.1.1 i) := by
        have h1 : (γ.1.1 i) ^ (p ^ (2 * (cmFieldTorusWord E p h_unram).m i) - 1) = 1 := by
          have hc' : Fintype.card (CMResFieldInert E p i)ˣ =
              p ^ (2 * (cmFieldTorusWord E p h_unram).m i) - 1 := by
            rw [Fintype.card_units, hcard]
          rw [← hc']; exact pow_card_eq_one
        have hge : 1 ≤ p ^ (2 * (cmFieldTorusWord E p h_unram).m i) := Nat.one_le_pow _ _ hp.out.pos
        calc teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (2 * (cmFieldTorusWord E p h_unram).m i)
            = teichmullerInert E p h_unram i (γ.1.1 i) ^ (p ^ (2 * (cmFieldTorusWord E p h_unram).m i) - 1) *
                teichmullerInert E p h_unram i (γ.1.1 i) := by
              rw [← pow_succ, Nat.sub_add_cancel hge]
          _ = teichmullerInert E p h_unram i (γ.1.1 i) := by rw [← map_pow, h1, map_one, one_mul]
      have hmul_q (q : ℕ) :
          teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (2 * (cmFieldTorusWord E p h_unram).m i * q) =
            teichmullerInert E p h_unram i (γ.1.1 i) := by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hu]
      conv_rhs => rw [← Nat.mod_add_div k (2 * (cmFieldTorusWord E p h_unram).m i), pow_add,
        mul_comm (p ^ (k % (2 * (cmFieldTorusWord E p h_unram).m i))), pow_mul, hmul_q]
    rw [hpow_period, ← pow_add,
      show p ^ x.1 + p ^ (x.1 + (cmFieldTorusWord E p h_unram).m i) =
          (p ^ (cmFieldTorusWord E p h_unram).m i + 1) * p ^ x.1 by rw [pow_add]; ring,
      pow_mul, ← map_pow, γ.2.1 i, teichmullerInert_algebraMap_zmod]
    exact cmTorusNorm_pow_p_pow h_unram γ x.1
  · rw [TorusCMWord.c_inr]
    cases o
    · simp only [Bool.not_false]
      rw [← mul_pow, ← map_mul, γ.2.2 j, teichmullerSplit_algebraMap_zmod]
      exact cmTorusNorm_pow_p_pow h_unram γ x.1
    · simp only [Bool.not_true]
      rw [mul_comm, ← mul_pow, ← map_mul, γ.2.2 j, teichmullerSplit_algebraMap_zmod]
      exact cmTorusNorm_pow_p_pow h_unram γ x.1

private lemma cmTorusWeight_predMark_pow (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s)
    (γ : cmSimilitudeTorus (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)) :
    cmTorusWeight (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
        (ratPredMark P (p := p) τ) γ ^ p ^ 2 =
      cmTorusWeight (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) τ γ := by
  let h_unram := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  rw [← embTorusWeight_phi_eq h_unram, ← embTorusWeight_phi_eq h_unram,
    ← embTorusWeight_g_iterate h_unram 2, phi_ratPredMark P hp_ns hp_q1 hp_d τ]

private lemma cmTorusWeight_mul_partner_eq_norm (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s) {e : ℕ} (he : Odd e)
    (γ : cmSimilitudeTorus (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)) :
    cmTorusWeight (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) τ γ ^ p ^ e *
      cmTorusWeight (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
        (P.partner s p e τ) γ =
      cmTorusNorm (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) γ := by
  let h_unram := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  have he_exit : e ∈ (cmFieldWord (P.E s) p).exitTimes ((cmFieldWord_markEquiv (P.E s) p).symm τ) := by
    rw [cmFieldWord_exitTimes_rat P hp_ns hp_q1 hp_d τ]; exact he
  have he_frob : e ∈ P.frobExitSet s p τ := by
    rwa [cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 (not_dvd_discr_of_not_dvd_q₁ P hp_q1) hp_d τ]
      at he_exit
  have hptn_eq : P.partner s p e τ =
      cmFieldWord_markEquiv (P.E s) p
        ((cmFieldWord (P.E s) p).partner e ((cmFieldWord_markEquiv (P.E s) p).symm τ)) :=
    (cmFieldWord_partner_eq_partner_of_mem_frobExitSet P hp_d τ he_frob).symm
  have hphi_ptn : Φ (P.partner s p e τ) =
      (starRingEnd ℂ).comp ((cmFieldWord (P.E s) p).g^[e] (Φ τ)) := by
    rw [hptn_eq]
    have h1 := ((cmFieldWord (P.E s) p).partner e ((cmFieldWord_markEquiv (P.E s) p).symm τ)).2
    exact h1.symm.trans ((cmFieldWord (P.E s) p).partner_val_of_mem_exitTimes he_exit)
  rw [← embTorusWeight_phi_eq h_unram, ← embTorusWeight_phi_eq h_unram,
    ← embTorusWeight_g_iterate h_unram e, hphi_ptn]
  exact embTorusWeight_mul_conj h_unram ((cmFieldWord (P.E s) p).g^[e] (Φ τ)) γ

private lemma odd_inert_halfPeriod_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (i : CMInertPlace (P.E s) p) :
    Odd ((cmFieldTorusWord (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)).m i) := by
  let h_unram := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  let W := cmFieldTorusWord (P.E s) p h_unram
  let e := cmFieldTorusEquiv (P.E s) p h_unram
  let r₀ : TorusPos W.m W.h := Sum.inl ⟨i, ⟨0, by have := W.hm i; omega⟩⟩
  let σ₀ : P.E s →+* ℂ := e.symm r₀
  have hiter (k : ℕ) :
      (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[k] σ₀) ↔
        (Even k ↔ (cmFieldWord (P.E s) p).mark σ₀) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', cmFieldWord_mark_g_iff_not_mark P hp_ns hp_q1 hp_d, ih,
        Nat.even_add_one]
      tauto
  have hcm_eq : (cmFieldWord (P.E s) p).g^[W.m i] σ₀ = (cmFieldWord (P.E s) p).c σ₀ := by
    have h1 : W.toNativeCMWord.g^[W.m i] r₀ = W.toNativeCMWord.c r₀ := by
      have hgit (k : ℕ) : W.toNativeCMWord.g^[k] r₀ =
          Sum.inl ⟨i, ⟨k % (2 * W.m i), Nat.mod_lt k (by have := W.hm i; omega)⟩⟩ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, TorusCMWord.g_inl]
          congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          simp [Nat.add_mod]
      rw [hgit, TorusCMWord.c_inl]
      congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      simp
    have hgen (k : ℕ) : e.symm (W.toNativeCMWord.g^[k] r₀) = (cmFieldWord (P.E s) p).g^[k] σ₀ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          cmFieldTorusEquiv_symm_g, ih]
    rw [← hgen, h1, cmFieldTorusEquiv_symm_c]
  have hmark_m := hiter (W.m i)
  rw [hcm_eq, (cmFieldWord (P.E s) p).cm σ₀] at hmark_m
  rw [← Nat.not_even_iff_odd]
  intro hev
  have := hmark_m.2 (by tauto)
  tauto

private lemma even_split_period_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (j : CMSplitPair (P.E s) p) :
    Even ((cmFieldTorusWord (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)).h j) := by
  let h_unram := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  let W := cmFieldTorusWord (P.E s) p h_unram
  let e := cmFieldTorusEquiv (P.E s) p h_unram
  let r₀ : TorusPos W.m W.h := Sum.inr ⟨j, (⟨0, W.hh j⟩, false)⟩
  let σ₀ : P.E s →+* ℂ := e.symm r₀
  have hiter (k : ℕ) :
      (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[k] σ₀) ↔
        (Even k ↔ (cmFieldWord (P.E s) p).mark σ₀) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', cmFieldWord_mark_g_iff_not_mark P hp_ns hp_q1 hp_d, ih,
        Nat.even_add_one]
      tauto
  have hfix : (cmFieldWord (P.E s) p).g^[W.h j] σ₀ = σ₀ := by
    have h1 : W.toNativeCMWord.g^[W.h j] r₀ = r₀ := by
      have hgit (k : ℕ) : W.toNativeCMWord.g^[k] r₀ =
          Sum.inr ⟨j, (⟨k % W.h j, Nat.mod_lt k (W.hh j)⟩, false)⟩ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, TorusCMWord.g_inr]
          congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) rfl))
          simp [Nat.add_mod]
      rw [hgit]
      congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (Nat.mod_self _)) rfl))
    have hgen (k : ℕ) : e.symm (W.toNativeCMWord.g^[k] r₀) = (cmFieldWord (P.E s) p).g^[k] σ₀ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          cmFieldTorusEquiv_symm_g, ih]
    rw [← hgen, h1]
  have hmark_h := hiter (W.h j)
  rw [hfix] at hmark_h
  by_contra hnot
  have := hmark_h.1
  tauto

/-- **Scalar `𝔽_{p^2}ˣ` subgroup inside `cmSimilitudeTorus (P.E s) p`:**
for every `(p^2 - 1)`-th root of unity `ζ : ℂ_[p]ˣ`, there is `γ ∈ cmSimilitudeTorus` whose
`cmTorusWeight` equals `ζ` at **every** infinite place `τ : P.Φ s`. -/
private lemma exists_cmSimilitudeTorus_scalar (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (ζ : ℂ_[p]ˣ) (hζ : ζ ^ (p ^ 2 - 1) = 1) :
    ∃ γ : cmSimilitudeTorus (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d),
      ∀ τ : P.Φ s,
        cmTorusWeight (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) τ γ = ζ := by
  let h_unram := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  let W := cmFieldTorusWord (P.E s) p h_unram
  let e := cmFieldTorusEquiv (P.E s) p h_unram
  have hp_gt : 1 < p := hp.out.one_lt
  have hp2_gt : 1 < p ^ 2 := one_lt_pow₀ hp_gt two_ne_zero
  have h_pos1 : 0 < p - 1 := by omega
  have h_pow_p2 : ζ ^ p ^ 2 = ζ := by
    calc ζ ^ p ^ 2 = ζ ^ (p ^ 2 - 1) * ζ := by rw [← pow_succ, Nat.sub_add_cancel hp2_gt.le]
      _ = ζ := by rw [hζ, one_mul]
  have h_pow_even (k : ℕ) (hk : Even k) : ζ ^ p ^ k = ζ := by
    obtain ⟨t, rfl⟩ := hk
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t + 1) + (t + 1) = (t + t) + 2 by omega, pow_add, pow_mul, ih, h_pow_p2]
  have h_pow_odd (k : ℕ) (hk : Odd k) : ζ ^ p ^ k = ζ ^ p := by
    obtain ⟨t, rfl⟩ := hk
    rw [pow_add, pow_one, pow_mul, h_pow_even (2 * t) (even_two_mul t)]
  have hdvd_pow_sub (t : ℕ) : p ^ 2 - 1 ∣ (p ^ 2) ^ t - 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : 1 ≤ (p ^ 2) ^ t := Nat.one_le_pow _ _ (by positivity)
      have h2 : (p ^ 2) ^ (t + 1) - 1 = p ^ 2 * ((p ^ 2) ^ t - 1) + (p ^ 2 - 1) := by
        zify [h1, hp2_gt.le, show 1 ≤ (p ^ 2) ^ (t + 1) from Nat.one_le_pow _ _ (by positivity)]
        ring
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_right ih _) dvd_rfl
  have h_mem_range {K : Type} [Field K] [Fintype K] {d : ℕ} (hd_even : Even d) (hd_pos : 0 < d)
      (hcard : Fintype.card K = p ^ d) (τK : Kˣ →* ℂ_[p]ˣ) (hinj : Function.Injective τK)
      (η : ℂ_[p]ˣ) (hη : η ^ (p ^ 2 - 1) = 1) :
      ∃ u : Kˣ, τK u = η := by
    have hdvd : p ^ 2 - 1 ∣ p ^ d - 1 := by
      obtain ⟨t, rfl⟩ := hd_even
      simpa [← two_mul, pow_mul] using hdvd_pow_sub t
    have hη_d : η ^ (p ^ d - 1) = 1 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, pow_mul, hη, one_pow]
    have hpd_pos : 0 < p ^ d - 1 := by
      have : 1 < p ^ d := one_lt_pow₀ hp_gt hd_pos.ne'
      omega
    let S : Finset ℂ_[p] := Finset.univ.image fun u : Kˣ ↦ (τK u : ℂ_[p])
    have hS_card : S.card = p ^ d - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hinj (Units.ext h)),
        Finset.card_univ, Fintype.card_units, hcard]
    let P_poly : Polynomial ℂ_[p] := Polynomial.X ^ (p ^ d - 1) - 1
    have hP_ne : P_poly ≠ 0 := by
      simpa [P_poly] using Polynomial.X_pow_sub_C_ne_zero (R := ℂ_[p]) hpd_pos (1 : ℂ_[p])
    have hS_sub : S.val ⊆ P_poly.roots := by
      intro a ha
      have ha' : a ∈ S := ha
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha'
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      have hu : u ^ (p ^ d - 1) = 1 := by
        have hc : Fintype.card Kˣ = p ^ d - 1 := by rw [Fintype.card_units, hcard]
        rw [← hc]; exact pow_card_eq_one
      simp [P_poly, ← Units.val_pow_eq_pow_val, ← map_pow, hu]
    have h_card_le : P_poly.roots.card ≤ p ^ d - 1 :=
      (Polynomial.card_roots' P_poly).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
    have hS_eq : S.val = P_poly.roots :=
      Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).2 hS_sub) (by
        rw [Finset.card_def] at hS_card; omega)
    have hη_root : (η : ℂ_[p]) ∈ P_poly.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp [P_poly, ← Units.val_pow_eq_pow_val, hη_d]
    have hη_S : (η : ℂ_[p]) ∈ S := by rw [← Finset.mem_val, hS_eq]; exact hη_root
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hη_S
    exact ⟨u, Units.ext hu⟩
  have hζ_norm_pow : (ζ ^ (p + 1)) ^ (p - 1) = 1 := by
    rw [← pow_mul, show (p + 1) * (p - 1) = p ^ 2 - 1 by
      zify [hp.out.one_le, hp2_gt.le]; ring, hζ]
  have h_r : ∃ r : (ZMod p)ˣ, teichmullerZMod p r = ζ ^ (p + 1) := by
    let S : Finset ℂ_[p] := Finset.univ.image fun r : (ZMod p)ˣ ↦ (teichmullerZMod p r : ℂ_[p])
    have hS_card : S.card = p - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ teichmullerZMod_injective p (Units.ext h)),
        Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    let P_poly : Polynomial ℂ_[p] := Polynomial.X ^ (p - 1) - 1
    have hP_ne : P_poly ≠ 0 := by
      simpa [P_poly] using Polynomial.X_pow_sub_C_ne_zero (R := ℂ_[p]) h_pos1 (1 : ℂ_[p])
    have hS_sub : S.val ⊆ P_poly.roots := by
      intro a ha
      have ha' : a ∈ S := ha
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 ha'
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp [P_poly, ← Units.val_pow_eq_pow_val, ← map_pow, ZMod.units_pow_card_sub_one_eq_one]
    have h_card_le : P_poly.roots.card ≤ p - 1 :=
      (Polynomial.card_roots' P_poly).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
    have hS_eq : S.val = P_poly.roots :=
      Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).2 hS_sub) (by
        rw [Finset.card_def] at hS_card; omega)
    have hroot : ((ζ ^ (p + 1) : ℂ_[p]ˣ) : ℂ_[p]) ∈ P_poly.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp [P_poly, ← Units.val_pow_eq_pow_val, hζ_norm_pow]
    obtain ⟨r, -, hr⟩ := Finset.mem_image.1 (show ((ζ ^ (p + 1) : ℂ_[p]ˣ) : ℂ_[p]) ∈ S by
      rw [← Finset.mem_val, hS_eq]; exact hroot)
    exact ⟨r, Units.ext hr⟩
  obtain ⟨r, hr⟩ := h_r
  let baseI (i : CMInertPlace (P.E s) p) : P.E s →+* ℂ :=
    e.symm (Sum.inl ⟨i, ⟨0, by have := (cmFieldTorusWord (P.E s) p h_unram).hm i; omega⟩⟩)
  let baseS (j : CMSplitPair (P.E s) p) : P.E s →+* ℂ :=
    e.symm (Sum.inr ⟨j, (⟨0, (cmFieldTorusWord (P.E s) p h_unram).hh j⟩, false)⟩)
  have h_uI (i : CMInertPlace (P.E s) p) :
      ∃ u : (CMResFieldInert (P.E s) p i)ˣ,
        teichmullerInert (P.E s) p h_unram i u =
          if (cmFieldWord (P.E s) p).mark (baseI i) then ζ else ζ ^ p := by
    have hcard : Fintype.card (CMResFieldInert (P.E s) p i) =
        p ^ (2 * (cmFieldTorusWord (P.E s) p h_unram).m i) :=
      @card_resField_inert (P.E s) _ _ p _ _ h_unram i (instFintypeCMResFieldInert i)
    refine h_mem_range (even_two_mul _) (by have := (cmFieldTorusWord (P.E s) p h_unram).hm i; omega)
      hcard (teichmullerInert (P.E s) p h_unram i) (teichmullerInert_injective _ _ _ i) _ ?_
    split_ifs
    · exact hζ
    · rw [← pow_mul, mul_comm p, pow_mul, hζ, one_pow]
  choose uI huI using h_uI
  have h_aS (j : CMSplitPair (P.E s) p) :
      ∃ a : (CMResFieldSplit (P.E s) p j)ˣ,
        teichmullerSplit (P.E s) p h_unram j a =
          if (cmFieldWord (P.E s) p).mark (baseS j) then ζ else ζ ^ p := by
    have hcard : Fintype.card (CMResFieldSplit (P.E s) p j) =
        p ^ (cmFieldTorusWord (P.E s) p h_unram).h j :=
      @card_resField_split (P.E s) _ _ p _ _ h_unram j (instFintypeCMResFieldSplit j)
    refine h_mem_range (even_split_period_rat P hp_ns hp_q1 hp_d j)
      ((cmFieldTorusWord (P.E s) p h_unram).hh j) hcard
      (teichmullerSplit (P.E s) p h_unram j) (teichmullerSplit_injective _ _ _ j) _ ?_
    split_ifs
    · exact hζ
    · rw [← pow_mul, mul_comm p, pow_mul, hζ, one_pow]
  have h_bS (j : CMSplitPair (P.E s) p) :
      ∃ b : (CMResFieldSplit (P.E s) p j)ˣ,
        teichmullerSplit (P.E s) p h_unram j b =
          if (cmFieldWord (P.E s) p).mark (baseS j) then ζ ^ p else ζ := by
    have hcard : Fintype.card (CMResFieldSplit (P.E s) p j) =
        p ^ (cmFieldTorusWord (P.E s) p h_unram).h j :=
      @card_resField_split (P.E s) _ _ p _ _ h_unram j (instFintypeCMResFieldSplit j)
    refine h_mem_range (even_split_period_rat P hp_ns hp_q1 hp_d j)
      ((cmFieldTorusWord (P.E s) p h_unram).hh j) hcard
      (teichmullerSplit (P.E s) p h_unram j) (teichmullerSplit_injective _ _ _ j) _ ?_
    split_ifs
    · rw [← pow_mul, mul_comm p, pow_mul, hζ, one_pow]
    · exact hζ
  choose aS haS using h_aS
  choose bS hbS using h_bS
  have hmem_torus : (uI, (fun j ↦ (aS j, bS j)), r) ∈ cmSimilitudeTorus (P.E s) p h_unram := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · apply teichmullerInert_injective (P.E s) p h_unram i
      rw [map_pow, huI i, teichmullerInert_algebraMap_zmod, hr]
      have hmi_odd : Odd ((cmFieldTorusWord (P.E s) p h_unram).m i) :=
        odd_inert_halfPeriod_rat P hp_ns hp_q1 hp_d i
      split_ifs
      · rw [pow_add, pow_one, h_pow_odd _ hmi_odd, ← pow_succ]
      · rw [pow_add, pow_one, ← pow_mul, mul_comm p, pow_mul, h_pow_odd _ hmi_odd, ← pow_mul,
          ← sq, h_pow_p2, mul_comm, ← pow_succ]
    · apply teichmullerSplit_injective (P.E s) p h_unram j
      rw [map_mul, haS j, hbS j, teichmullerSplit_algebraMap_zmod, hr]
      split_ifs
      · rw [mul_comm, ← pow_succ]
      · rw [← pow_succ]
  refine ⟨⟨(uI, (fun j ↦ (aS j, bS j)), r), hmem_torus⟩, fun τ ↦ ?_⟩
  rw [← embTorusWeight_phi_eq h_unram]
  unfold embTorusWeight
  have hmark_phi : (cmFieldWord (P.E s) p).mark (Φ τ) :=
    ((cmFieldWord_markEquiv (P.E s) p).symm τ).2
  have hiter_mark (σ₀ : P.E s →+* ℂ) (k : ℕ) :
      (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[k] σ₀) ↔
        (Even k ↔ (cmFieldWord (P.E s) p).mark σ₀) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', cmFieldWord_mark_g_iff_not_mark P hp_ns hp_q1 hp_d, ih,
        Nat.even_add_one]
      tauto
  have hgen_iter (r₀ : TorusPos (cmFieldTorusWord (P.E s) p h_unram).m
      (cmFieldTorusWord (P.E s) p h_unram).h) (k : ℕ) :
      e.symm ((cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.g^[k] r₀) =
        (cmFieldWord (P.E s) p).g^[k] (e.symm r₀) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        cmFieldTorusEquiv_symm_g, ih]
  rcases hτ : cmFieldTorusEquiv (P.E s) p h_unram (Φ τ) with ⟨i, x⟩ | ⟨j, x, o⟩
  · have hpos_eq :
        (cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.g^[x.1]
            (Sum.inl ⟨i, ⟨0, by have := (cmFieldTorusWord (P.E s) p h_unram).hm i; omega⟩⟩) =
          Sum.inl ⟨i, x⟩ := by
      have hgit (k : ℕ) :
          (cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.g^[k]
              (Sum.inl ⟨i, ⟨0, by have := (cmFieldTorusWord (P.E s) p h_unram).hm i; omega⟩⟩) =
            Sum.inl ⟨i, ⟨k % (2 * (cmFieldTorusWord (P.E s) p h_unram).m i),
              Nat.mod_lt k (by have := (cmFieldTorusWord (P.E s) p h_unram).hm i; omega)⟩⟩ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, TorusCMWord.g_inl]
          congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          simp [Nat.add_mod]
      rw [hgit]
      congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_eq_of_lt x.2)))
    have hΦ : Φ τ = (cmFieldWord (P.E s) p).g^[x.1] (baseI i) := by
      calc Φ τ = e.symm (cmFieldTorusEquiv (P.E s) p h_unram (Φ τ)) := (e.symm_apply_apply _).symm
        _ = e.symm (Sum.inl ⟨i, x⟩) := by rw [hτ]
        _ = e.symm ((cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.g^[x.1]
              (Sum.inl ⟨i, ⟨0, by have := (cmFieldTorusWord (P.E s) p h_unram).hm i; omega⟩⟩)) := by
              rw [hpos_eq]
        _ = (cmFieldWord (P.E s) p).g^[x.1] (baseI i) := hgen_iter _ x.1
    have hm := (hiter_mark (baseI i) x.1).1 (hΦ ▸ hmark_phi)
    dsimp only
    rw [huI i]
    split_ifs with h0
    · exact h_pow_even x.1 (hm.2 h0)
    · have hodd : Odd x.1 := Nat.not_even_iff_odd.1 fun hev ↦ h0 (hm.1 hev)
      rw [← pow_mul, mul_comm p, pow_mul, h_pow_odd x.1 hodd, ← pow_mul, ← sq, h_pow_p2]
  · have hpos_eq (b : Bool) :
        (cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.g^[x.1]
            (Sum.inr ⟨j, (⟨0, (cmFieldTorusWord (P.E s) p h_unram).hh j⟩, b)⟩) =
          Sum.inr ⟨j, (x, b)⟩ := by
      have hgit (k : ℕ) :
          (cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.g^[k]
              (Sum.inr ⟨j, (⟨0, (cmFieldTorusWord (P.E s) p h_unram).hh j⟩, b)⟩) =
            Sum.inr ⟨j, (⟨k % (cmFieldTorusWord (P.E s) p h_unram).h j,
              Nat.mod_lt k ((cmFieldTorusWord (P.E s) p h_unram).hh j)⟩, b)⟩ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, TorusCMWord.g_inr]
          congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) rfl))
          simp [Nat.add_mod]
      rw [hgit]
      congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (Nat.mod_eq_of_lt x.2)) rfl))
    cases o
    · have hΦ : Φ τ = (cmFieldWord (P.E s) p).g^[x.1] (baseS j) := by
        calc Φ τ = e.symm (cmFieldTorusEquiv (P.E s) p h_unram (Φ τ)) := (e.symm_apply_apply _).symm
          _ = e.symm (Sum.inr ⟨j, (x, false)⟩) := by rw [hτ]
          _ = e.symm ((cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.g^[x.1]
                (Sum.inr ⟨j, (⟨0, (cmFieldTorusWord (P.E s) p h_unram).hh j⟩, false)⟩)) := by
                rw [hpos_eq false]
          _ = (cmFieldWord (P.E s) p).g^[x.1] (baseS j) := hgen_iter _ x.1
      have hm := (hiter_mark (baseS j) x.1).1 (hΦ ▸ hmark_phi)
      dsimp only
      rw [haS j]
      split_ifs with h0
      · exact h_pow_even x.1 (hm.2 h0)
      · have hodd : Odd x.1 := Nat.not_even_iff_odd.1 fun hev ↦ h0 (hm.1 hev)
        rw [← pow_mul, mul_comm p, pow_mul, h_pow_odd x.1 hodd, ← pow_mul, ← sq, h_pow_p2]
    · have hΦ : Φ τ = (cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[x.1] (baseS j)) := by
        calc Φ τ = e.symm (cmFieldTorusEquiv (P.E s) p h_unram (Φ τ)) := (e.symm_apply_apply _).symm
          _ = e.symm (Sum.inr ⟨j, (x, true)⟩) := by rw [hτ]
          _ = e.symm ((cmFieldTorusWord (P.E s) p h_unram).toNativeCMWord.c
                (Sum.inr ⟨j, (x, false)⟩)) := by
                rw [TorusCMWord.c_inr]; simp
          _ = (cmFieldWord (P.E s) p).c (e.symm (Sum.inr ⟨j, (x, false)⟩)) :=
                cmFieldTorusEquiv_symm_c _ _ _ _
          _ = (cmFieldWord (P.E s) p).c ((cmFieldWord (P.E s) p).g^[x.1] (baseS j)) := by
                rw [← hpos_eq false, hgen_iter]
      have hnm : ¬(cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[x.1] (baseS j)) :=
        ((cmFieldWord (P.E s) p).cm _).1 (hΦ ▸ hmark_phi)
      have hm := mt (hiter_mark (baseS j) x.1).2 hnm
      dsimp only
      rw [hbS j]
      split_ifs with h0
      · have hodd : Odd x.1 := Nat.not_even_iff_odd.1 fun hev ↦ hm (by tauto)
        rw [← pow_mul, mul_comm p, pow_mul, h_pow_odd x.1 hodd, ← pow_mul, ← sq, h_pow_p2]
      · have hev : Even x.1 := by by_contra hno; exact hm (by tauto)
        exact h_pow_even x.1 hev

/-- For any two elements `u, v ∈ valRingCp p` with `‖u - v‖ < 1`, the `p^n`-th powers satisfy
`‖u ^ (p ^ n) - v ^ (p ^ n)‖ → 0` as `n → ∞`. -/
private lemma tendsto_pow_prime_pow_sub {p : ℕ} [hp : Fact p.Prime]
    {u v : ℂ_[p]} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hdiff : ‖u - v‖ < 1) :
    Tendsto (fun n : ℕ ↦ u ^ (p ^ n) - v ^ (p ^ n)) atTop (nhds 0) := by
  have hstep (a b : ℂ_[p]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖a - b‖ ≤ 1) :
      ‖a ^ p - b ^ p‖ ≤ max (‖a - b‖ ^ 2) ((p : ℝ)⁻¹ * ‖a - b‖) := by
    have h_eq : a ^ p - b ^ p = (a - b) * ∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k) := by
      rw [mul_comm, geom_sum₂_mul]
    rw [h_eq, norm_mul]
    have hsum_eq : ∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k) =
        (p : ℂ_[p]) * b ^ (p - 1) +
          ∑ k ∈ Finset.range p, (a ^ k - b ^ k) * b ^ (p - 1 - k) := by
      have h1 : (p : ℂ_[p]) * b ^ (p - 1) = ∑ _k ∈ Finset.range p, b ^ (p - 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ p - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.1 hk)
      have hbp : b ^ k * b ^ (p - 1 - k) = b ^ (p - 1) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      linear_combination hbp
    rw [hsum_eq]
    have hterm1 : ‖(p : ℂ_[p]) * b ^ (p - 1)‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_mul, norm_pow, norm_p_eq_inv]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hb)
    have hterm2 : ‖∑ k ∈ Finset.range p, (a ^ k - b ^ k) * b ^ (p - 1 - k)‖ ≤ ‖a - b‖ := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ ↦ ?_
      rw [norm_mul, norm_pow]
      refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb) |>.trans ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · have h_sub : a ^ k - b ^ k = (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) := by
          rw [mul_comm, geom_sum₂_mul]
        rw [h_sub, norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
        rw [norm_mul, norm_pow, norm_pow]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
          (pow_le_one₀ (norm_nonneg _) ha) |>.trans (pow_le_one₀ (norm_nonneg _) hb)
    have hmax := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hterm1 hterm2)
    calc ‖a - b‖ * ‖(p : ℂ_[p]) * b ^ (p - 1) +
            ∑ k ∈ Finset.range p, (a ^ k - b ^ k) * b ^ (p - 1 - k)‖
        ≤ ‖a - b‖ * max (p : ℝ)⁻¹ ‖a - b‖ := mul_le_mul_of_nonneg_left hmax (norm_nonneg _)
      _ = max (‖a - b‖ * (p : ℝ)⁻¹) (‖a - b‖ * ‖a - b‖) := mul_max_of_nonneg _ _ (norm_nonneg _)
      _ = max (‖a - b‖ ^ 2) ((p : ℝ)⁻¹ * ‖a - b‖) := by rw [max_comm, sq, mul_comm ‖a - b‖ (p : ℝ)⁻¹]
  let r : ℝ := max ‖u - v‖ (p : ℝ)⁻¹
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt hdiff (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  have hbound (n : ℕ) : ‖u ^ (p ^ n) - v ^ (p ^ n)‖ ≤ r ^ (n + 1) := by
    induction n with
    | zero =>
      simpa only [pow_zero, pow_one, zero_add] using (le_max_left ‖u - v‖ (p : ℝ)⁻¹ : ‖u - v‖ ≤ r)
    | succ n ih =>
      rw [pow_succ, pow_mul, pow_mul]
      have hu_n : ‖u ^ (p ^ n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
      have hv_n : ‖v ^ (p ^ n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
      have hr_pow_le : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr_nn hr_lt.le
      refine (hstep _ _ hu_n hv_n (ih.trans hr_pow_le)).trans ?_
      refine max_le ?_ ?_
      · calc ‖u ^ (p ^ n) - v ^ (p ^ n)‖ ^ 2
            ≤ (r ^ (n + 1)) ^ 2 := by gcongr
          _ = r ^ (n + 1) * r ^ (n + 1) := sq _
          _ ≤ r ^ (n + 1) * r := mul_le_mul_of_nonneg_left
              (pow_le_of_le_one hr_nn hr_lt.le (by omega)) (by positivity)
          _ = r ^ (n + 1 + 1) := by ring
      · calc (p : ℝ)⁻¹ * ‖u ^ (p ^ n) - v ^ (p ^ n)‖
            ≤ r * r ^ (n + 1) := mul_le_mul (le_max_right _ _) ih (norm_nonneg _) hr_nn
          _ = r ^ (n + 1 + 1) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have h_tend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  exact h_tend.comp (tendsto_add_atTop_nat 1)

/-- Frobenius action on `(E →+* ℂ)` preserves `placeOfEmb (ιₚ.comp σ)` and satisfies the
characteristic-`p` congruence `‖ιₚ (g^[k] σ x) - ιₚ (σ x) ^ p ^ k‖ < 1`. -/
private lemma cmFieldWord_g_iterate_place_and_congr {E : Type} [Field E] [CMType E] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (k : ℕ) (σ : E →+* ℂ) :
    placeOfEmb (ιₚ.comp ((cmFieldWord E p).g^[k] σ)) = placeOfEmb (ιₚ.comp σ) ∧
    ∀ x : 𝓞 E, ‖ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k‖ < 1 := by
  have hcongr (x : 𝓞 E) :
      ‖ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k‖ < 1 := by
    let z : 𝓞 (galoisClosureC E) :=
      ⟨toGaloisClosureC E σ (x : E),
        x.2.map (toGaloisClosureC E σ).toRingHom.toIntAlgHom⟩
    have hiter : ((cmFieldWord E p).g^[k] σ) (x : E) =
        (((frobAt E (p := p) ^ k) (toGaloisClosureC E σ (x : E)) : galoisClosureC E) : ℂ) := by
      clear z
      induction k generalizing σ with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, ih]
        have h_to : toGaloisClosureC E ((cmFieldWord E p).g σ) (x : E) =
            (frobAt E (p := p)) (toGaloisClosureC E σ (x : E)) := rfl
        rw [h_to, pow_succ, AlgEquiv.mul_apply]
    rw [hiter, ← map_pow, ← map_sub]
    exact frobAtGal_pow_spec (galoisClosureC E) k z
  refine ⟨?_, hcongr⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [mem_placeOfEmb, mem_placeOfEmb]
  simp only [RingHom.comp_apply]
  have hpow : ‖ιₚ (σ (x : E)) ^ p ^ k‖ < 1 ↔ ‖ιₚ (σ (x : E))‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k hp.out.ne_zero)
  rw [← hpow]
  constructor <;> intro hlt
  · have hsplit : ιₚ (σ (x : E)) ^ p ^ k =
        ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) -
          (ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k) := by ring
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hlt (by rw [norm_neg]; exact hcongr x))
  · have hsplit : ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) =
        (ιₚ (((cmFieldWord E p).g^[k] σ) (x : E)) - ιₚ (σ (x : E)) ^ p ^ k) +
          ιₚ (σ (x : E)) ^ p ^ k := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hcongr x) hlt)

/-- **Teichmüller approximation sequence in `𝓞 E` for any element `γ : cmSimilitudeTorus E p`:**
there is a sequence `x : ℕ → 𝓞 E` such that for EVERY embedding `σ : E →+* ℂ`,
`ιₚ (σ (x n)) → embTorusWeight h_unram σ γ` in `ℂ_[p]` as `n → ∞`. -/
theorem exists_teichmuller_seq_tendsto {E : Type} [Field E] [CMType E] {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (h_unram : ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.asIdeal.ramificationIdx ℤ = 1)
    (γ : cmSimilitudeTorus E p h_unram) :
    ∃ x : ℕ → 𝓞 E, ∀ σ : E →+* ℂ,
      Tendsto (fun n : ℕ ↦ ιₚ (σ (x n : E))) atTop
        (nhds ((embTorusWeight h_unram σ γ : ℂ_[p]ˣ) : ℂ_[p])) := by
  let W := cmFieldTorusWord E p h_unram
  let e := cmFieldTorusEquiv E p h_unram
  -- Common residue-field degree `f₀` fixing every `embTorusWeight` under `x ↦ x ^ p ^ f₀`
  let f₀ : ℕ := (∏ i : CMInertPlace E p, (2 * W.m i)) * (∏ j : CMSplitPair E p, W.h j)
  have hf₀_pos : 0 < f₀ := by
    refine Nat.mul_pos (Finset.prod_pos fun i _ ↦ ?_) (Finset.prod_pos fun j _ ↦ W.hh j)
    have := W.hm i; omega
  have hw_fix (σ : E →+* ℂ) (n : ℕ) :
      ((embTorusWeight h_unram σ γ : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ (f₀ * n)) =
        ((embTorusWeight h_unram σ γ : ℂ_[p]ˣ) : ℂ_[p]) := by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    have hfix1 : embTorusWeight h_unram σ γ ^ p ^ f₀ = embTorusWeight h_unram σ γ := by
      have hdvd_pow {a b : ℕ} (hab : a ∣ b) (u : ℂ_[p]ˣ) (hu : u ^ p ^ a = u) : u ^ p ^ b = u := by
        obtain ⟨k, rfl⟩ := hab
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hu]
      unfold embTorusWeight
      rcases e σ with ⟨i, x⟩ | ⟨j, x, o⟩
      · have hcard : Fintype.card (CMResFieldInert E p i) = p ^ (2 * W.m i) :=
          @card_resField_inert E _ _ p _ _ h_unram i (instFintypeCMResFieldInert i)
        have h1 : teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (2 * W.m i) =
            teichmullerInert E p h_unram i (γ.1.1 i) := by
          have hu : (γ.1.1 i) ^ (p ^ (2 * W.m i) - 1) = 1 := by
            have hc : Fintype.card (CMResFieldInert E p i)ˣ = p ^ (2 * W.m i) - 1 := by
              rw [Fintype.card_units, hcard]
            rw [← hc]; exact pow_card_eq_one
          have hge : 1 ≤ p ^ (2 * W.m i) := Nat.one_le_pow _ _ hp.out.pos
          calc teichmullerInert E p h_unram i (γ.1.1 i) ^ p ^ (2 * W.m i)
              = teichmullerInert E p h_unram i (γ.1.1 i) ^ (p ^ (2 * W.m i) - 1) *
                  teichmullerInert E p h_unram i (γ.1.1 i) := by
                rw [← pow_succ, Nat.sub_add_cancel hge]
            _ = teichmullerInert E p h_unram i (γ.1.1 i) := by rw [← map_pow, hu, map_one, one_mul]
        have hdvd : 2 * W.m i ∣ f₀ :=
          dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        rw [← pow_mul, mul_comm (p ^ x.1), pow_mul, hdvd_pow hdvd _ h1]
      · have hcard : Fintype.card (CMResFieldSplit E p j) = p ^ W.h j :=
          @card_resField_split E _ _ p _ _ h_unram j (instFintypeCMResFieldSplit j)
        have h1 (u : (CMResFieldSplit E p j)ˣ) :
            teichmullerSplit E p h_unram j u ^ p ^ W.h j = teichmullerSplit E p h_unram j u := by
          have hu : u ^ (p ^ W.h j - 1) = 1 := by
            have hc : Fintype.card (CMResFieldSplit E p j)ˣ = p ^ W.h j - 1 := by
              rw [Fintype.card_units, hcard]
            rw [← hc]; exact pow_card_eq_one
          have hge : 1 ≤ p ^ W.h j := Nat.one_le_pow _ _ hp.out.pos
          calc teichmullerSplit E p h_unram j u ^ p ^ W.h j
              = teichmullerSplit E p h_unram j u ^ (p ^ W.h j - 1) *
                  teichmullerSplit E p h_unram j u := by
                rw [← pow_succ, Nat.sub_add_cancel hge]
            _ = teichmullerSplit E p h_unram j u := by rw [← map_pow, hu, map_one, one_mul]
        have hdvd : W.h j ∣ f₀ :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
        cases o <;> dsimp only <;> rw [← pow_mul, mul_comm (p ^ x.1), pow_mul, hdvd_pow hdvd _ (h1 _)]
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hfix1]
  have hw_mem (σ : E →+* ℂ) : ((embTorusWeight h_unram σ γ : ℂ_[p]ˣ) : ℂ_[p]) ∈ valRingCp p := by
    have hpow1 : ((embTorusWeight h_unram σ γ : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ f₀ - 1) = 1 := by
      have h1 := hw_fix σ 1
      rw [mul_one] at h1
      have hge : 1 ≤ p ^ f₀ := Nat.one_le_pow _ _ hp.out.pos
      have hne : ((embTorusWeight h_unram σ γ : ℂ_[p]ˣ) : ℂ_[p]) ≠ 0 := Units.ne_zero _
      apply mul_right_cancel₀ hne
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hge, h1]
    have hpos : 0 < p ^ f₀ - 1 := by
      have : 1 < p ^ f₀ := one_lt_pow₀ hp.out.one_lt hf₀_pos.ne'
      omega
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ f₀ - 1, hpos, hpow1⟩).norm_eq_one.le
  -- At every `w ∈ finPlacesAbove E p`, Frobenius `(cmFieldWord E p).g` acts transitively on the
  -- fiber `{σ : E →+* ℂ | placeOfEmb (ιₚ.comp σ) = w}` of size `w.asIdeal.inertiaDeg ℤ`.
  -- Hence lifting `residue (embTorusWeight σ_w γ)` along `resFieldToCpRes σ_w` matches ALL `σ` over `w`.
  have h_local (w : FinPlace E) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
      ∃ xw : 𝓞 E, ∀ σ : E →+* ℂ, placeOfEmb (ιₚ.comp σ) = w →
        ‖ιₚ (σ (xw : E)) - (embTorusWeight h_unram σ γ : ℂ_[p])‖ < 1 := by
    have hfib_card : #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) =
        w.asIdeal.inertiaDeg ℤ := by
      let toP : (E →+* ℂ) → (E →ₐ[ℚ] PadicAlgCl p) := fun σ ↦
        (padicEmbOfPlace (galoisClosureC E)).comp (toGaloisClosureC E σ)
      have htoP_bij : Function.Bijective toP := by
        have hinj : Function.Injective toP := fun σ₁ σ₂ h ↦ by
          ext y
          apply ιₚ.injective
          have hy := congrArg (fun f : E →ₐ[ℚ] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (f y)) h
          simp only [toP, AlgHom.comp_apply, algebraMap_padicEmbOfPlace] at hy
          exact hy
        exact (Fintype.bijective_iff_injective_and_card toP).2
          ⟨hinj, by rw [NumberField.Embeddings.card E ℂ, AlgHom.card ℚ E (PadicAlgCl p)]⟩
      have hpl_eq (σ : E →+* ℂ) : placeOfEmb (toP σ).toRingHom = placeOfEmb (ιₚ.comp σ) := by
        ext y
        rw [mem_placeOfEmb, mem_placeOfEmb]
        change ‖toP σ (y : E)‖ < 1 ↔ ‖ιₚ (σ (y : E))‖ < 1
        rw [← norm_algebraMap' ℂ_[p] (toP σ (y : E))]
        simp only [toP, AlgHom.comp_apply, algebraMap_padicEmbOfPlace]
        rfl
      let eqP : (E →+* ℂ) ≃ (E →ₐ[ℚ] PadicAlgCl p) := Equiv.ofBijective toP htoP_bij
      have hcard_eq : #(Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) =
          w.localDeg := by
        rw [← card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).2 hw)]
        refine Finset.card_bij (fun σ _ ↦ eqP σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ eqP.injective h)
          (fun τ hτ ↦ ⟨eqP.symm τ, ?_, eqP.apply_symm_apply τ⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          change placeOfEmb (toP σ).toRingHom = w
          rw [hpl_eq, hσ]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [← hpl_eq]
          change placeOfEmb (eqP (eqP.symm τ)).toRingHom = w
          rw [eqP.apply_symm_apply, hτ]
      rw [hcard_eq, FinPlace.localDeg, h_unram w hw, one_mul]
    have hf_pos : 0 < w.asIdeal.inertiaDeg ℤ := by
      have hq_gt : 1 < w.q := w.one_lt_q
      have hq_eq : w.q = p ^ w.asIdeal.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hw
      by_contra h0
      have hf0 : w.asIdeal.inertiaDeg ℤ = 0 := by omega
      rw [hf0, pow_zero] at hq_eq
      omega
    obtain ⟨σ_w, hσ_w_mem⟩ := Finset.card_pos.1 (by rw [hfib_card]; exact hf_pos)
    have hσ_w : placeOfEmb (ιₚ.comp σ_w) = w := (Finset.mem_filter.1 hσ_w_mem).2
    let : Fintype (ResField (placeOfEmb (ιₚ.comp σ_w))) := Fintype.ofFinite _
    set f_w : ℕ := w.asIdeal.inertiaDeg ℤ
    have h_orb_card : Function.minimalPeriod (cmFieldWord E p).g σ_w = f_w := by
      have h_le : Function.minimalPeriod (cmFieldWord E p).g σ_w ≤ f_w := by
        rw [← hfib_card]
        let orb := (Finset.range (Function.minimalPeriod (cmFieldWord E p).g σ_w)).image
          fun k ↦ (cmFieldWord E p).g^[k] σ_w
        have horb_sub : orb ⊆ Finset.univ.filter fun σ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w := by
          intro σ hσ
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(cmFieldWord_g_iterate_place_and_congr k σ_w).1, hσ_w]
        have horb_card : orb.card = Function.minimalPeriod (cmFieldWord E p).g σ_w := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb hab
          exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha)
            (Finset.mem_range.1 hb) hab
        rw [← horb_card]
        exact Finset.card_le_card horb_sub
      have h_ge : f_w ≤ Function.minimalPeriod (cmFieldWord E p).g σ_w := by
        set d := Function.minimalPeriod (cmFieldWord E p).g σ_w
        have hper : σ_w ∈ Function.periodicPts (cmFieldWord E p).g := by
          have hord := isOfFinOrder_of_finite (cmFieldWord E p).g
          refine ⟨orderOf (cmFieldWord E p).g, hord.orderOf_pos, ?_⟩
          change ((cmFieldWord E p).g ^ orderOf (cmFieldWord E p).g) σ_w = σ_w
          rw [pow_orderOf_eq_one]; rfl
        have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts hper
        have h_pow_fix (u : ResField (placeOfEmb (ιₚ.comp σ_w))) :
            (resFieldToCpRes σ_w u) ^ (p ^ d) = resFieldToCpRes σ_w u := by
          obtain ⟨y, rfl⟩ := algebraMap_ResField_surjective _ u
          rw [resFieldToCpRes_algebraMap, ← map_pow]
          have hcongr := (cmFieldWord_g_iterate_place_and_congr d σ_w).2 y
          have hfix_g : (cmFieldWord E p).g^[d] σ_w = σ_w := Function.iterate_minimalPeriod
          rw [hfix_g] at hcongr
          rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
            mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
          change ‖ιₚ (σ_w (y : E)) ^ p ^ d - ιₚ (σ_w (y : E))‖ ≠ 1
          rw [norm_sub_rev]
          exact hcongr.ne
        let Sres : Finset (IsLocalRing.ResidueField (valRingCp p)) :=
          Finset.univ.image (resFieldToCpRes σ_w)
        have hSres_card : Sres.card = p ^ f_w := by
          rw [Finset.card_image_of_injective _ (resFieldToCpRes σ_w).injective, Finset.card_univ,
            ← Nat.card_eq_fintype_card, card_ResField, hσ_w, w.q_eq_pow_inertiaDeg hw]
        let Q_poly : Polynomial (IsLocalRing.ResidueField (valRingCp p)) :=
          Polynomial.X ^ (p ^ d) - Polynomial.X
        have hQ_ne : Q_poly ≠ 0 := by
          intro h0
          have hc := congrArg (fun q : Polynomial (IsLocalRing.ResidueField (valRingCp p)) ↦ q.coeff 1) h0
          have hpd_gt : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt hd_pos.ne'
          simp [Q_poly, Polynomial.coeff_X_pow, hpd_gt.ne] at hc
        have hSres_sub : Sres.val ⊆ Q_poly.roots := by
          intro a ha
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (show a ∈ Sres from ha)
          rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
          simp [Q_poly, h_pow_fix u]
        have hle_pow : p ^ f_w ≤ p ^ d := by
          calc p ^ f_w = Sres.card := hSres_card.symm
            _ ≤ Q_poly.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Sres.nodup).2 hSres_sub)
            _ ≤ Q_poly.natDegree := Polynomial.card_roots' Q_poly
            _ ≤ p ^ d := (Polynomial.natDegree_sub_le _ _).trans
                (max_le (Polynomial.natDegree_X_pow_le _)
                  (Polynomial.natDegree_X_le.trans (Nat.one_le_pow d p hp.out.pos)))
        exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle_pow
      exact le_antisymm h_le h_ge
    have hfix_wt : embTorusWeight h_unram σ_w γ ^ p ^ f_w = embTorusWeight h_unram σ_w γ := by
      rw [← embTorusWeight_g_iterate h_unram f_w σ_w γ, ← h_orb_card, Function.iterate_minimalPeriod]
    let Sres : Finset (IsLocalRing.ResidueField (valRingCp p)) :=
      Finset.univ.image (resFieldToCpRes σ_w)
    have hSres_card : Sres.card = p ^ f_w := by
      rw [Finset.card_image_of_injective _ (resFieldToCpRes σ_w).injective, Finset.card_univ,
        ← Nat.card_eq_fintype_card, card_ResField, hσ_w, w.q_eq_pow_inertiaDeg hw]
    let Q_poly : Polynomial (IsLocalRing.ResidueField (valRingCp p)) :=
      Polynomial.X ^ (p ^ f_w) - Polynomial.X
    have hQ_ne : Q_poly ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial (IsLocalRing.ResidueField (valRingCp p)) ↦ q.coeff 1) h0
      have hpf_gt : 1 < p ^ f_w := one_lt_pow₀ hp.out.one_lt hf_pos.ne'
      simp [Q_poly, Polynomial.coeff_X_pow, hpf_gt.ne] at hc
    have hSres_sub : Sres.val ⊆ Q_poly.roots := by
      intro a ha
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (show a ∈ Sres from ha)
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      have hcard_u : Fintype.card (ResField (placeOfEmb (ιₚ.comp σ_w))) = p ^ f_w := by
        rw [← Nat.card_eq_fintype_card, card_ResField, hσ_w, w.q_eq_pow_inertiaDeg hw]
      have hfix_u : u ^ (p ^ f_w) = u := by
        rw [← hcard_u]; exact FiniteField.pow_card u
      simp [Q_poly, ← map_pow, hfix_u]
    have hSres_eq : Sres.val = Q_poly.roots :=
      Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset Sres.nodup).2 hSres_sub) <| by
        rw [Finset.card_def] at hSres_card
        calc Q_poly.roots.card ≤ Q_poly.natDegree := Polynomial.card_roots' Q_poly
          _ ≤ p ^ f_w := (Polynomial.natDegree_sub_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le _)
                (Polynomial.natDegree_X_le.trans (Nat.one_le_pow f_w p hp.out.pos)))
          _ = Sres.val.card := hSres_card.symm
    let z_w : IsLocalRing.ResidueField (valRingCp p) :=
      IsLocalRing.residue (valRingCp p) ⟨(embTorusWeight h_unram σ_w γ : ℂ_[p]), hw_mem σ_w⟩
    have hz_root : z_w ∈ Q_poly.roots := by
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      have hpow_z : z_w ^ (p ^ f_w) = z_w := by
        dsimp only [z_w]
        rw [← map_pow]
        congr 1
        exact Subtype.ext (by
          change ((embTorusWeight h_unram σ_w γ : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ f_w) = _
          rw [← Units.val_pow_eq_pow_val, hfix_wt])
      simp [Q_poly, hpow_z]
    obtain ⟨u_w, -, hu_w⟩ := Finset.mem_image.1 (show z_w ∈ Sres by rw [← Finset.mem_val, hSres_eq]; exact hz_root)
    obtain ⟨xw, hxw⟩ := algebraMap_ResField_surjective (placeOfEmb (ιₚ.comp σ_w)) u_w
    have hbase_res :
        IsLocalRing.residue (valRingCp p)
            ⟨ιₚ (σ_w (xw : E)), norm_ringOfIntegers_le (ιₚ.comp σ_w) xw⟩ = z_w := by
      rw [← resFieldToCpRes_algebraMap, hxw, hu_w]
    have horb_all (σ : E →+* ℂ) (hσw : placeOfEmb (ιₚ.comp σ) = w) :
        ∃ k : ℕ, (cmFieldWord E p).g^[k] σ_w = σ := by
      let orb := (Finset.range f_w).image fun k ↦ (cmFieldWord E p).g^[k] σ_w
      have horb_sub : orb ⊆ Finset.univ.filter fun τ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp τ) = w := by
        intro τ hτ
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(cmFieldWord_g_iterate_place_and_congr k σ_w).1, hσ_w]
      have horb_card : orb.card = f_w := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        rw [← h_orb_card] at ha hb
        exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha)
          (Finset.mem_range.1 hb) hab
      have horb_eq : orb = Finset.univ.filter fun τ : E →+* ℂ ↦ placeOfEmb (ιₚ.comp τ) = w :=
        Finset.eq_of_subset_of_card_le horb_sub (by rw [horb_card, hfib_card])
      have hmem : σ ∈ orb := by rw [horb_eq]; simp [hσw]
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
      exact ⟨k, hk⟩
    refine ⟨xw, fun σ hσw ↦ ?_⟩
    obtain ⟨k, rfl⟩ := horb_all σ hσw
    have hres_eq :
        IsLocalRing.residue (valRingCp p)
            ⟨ιₚ (((cmFieldWord E p).g^[k] σ_w) (xw : E)),
              norm_ringOfIntegers_le (ιₚ.comp ((cmFieldWord E p).g^[k] σ_w)) xw⟩ =
          IsLocalRing.residue (valRingCp p)
            ⟨(embTorusWeight h_unram ((cmFieldWord E p).g^[k] σ_w) γ : ℂ_[p]),
              hw_mem ((cmFieldWord E p).g^[k] σ_w)⟩ := by
      have h1 : IsLocalRing.residue (valRingCp p)
          ⟨ιₚ (((cmFieldWord E p).g^[k] σ_w) (xw : E)),
            norm_ringOfIntegers_le (ιₚ.comp ((cmFieldWord E p).g^[k] σ_w)) xw⟩ =
          z_w ^ (p ^ k) := by
        rw [← hbase_res, ← map_pow]
        have hcongr := (cmFieldWord_g_iterate_place_and_congr k σ_w).2 xw
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
        exact hcongr.ne
      have h2 : IsLocalRing.residue (valRingCp p)
          ⟨(embTorusWeight h_unram ((cmFieldWord E p).g^[k] σ_w) γ : ℂ_[p]),
            hw_mem ((cmFieldWord E p).g^[k] σ_w)⟩ = z_w ^ (p ^ k) := by
        dsimp only [z_w]
        rw [← map_pow]
        congr 1
        exact Subtype.ext (by
          change ((embTorusWeight h_unram ((cmFieldWord E p).g^[k] σ_w) γ : ℂ_[p]ˣ) : ℂ_[p]) =
            ((embTorusWeight h_unram σ_w γ : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ k)
          rw [embTorusWeight_g_iterate, Units.val_pow_eq_pow_val])
      rw [h1, h2]
    have hsub0 : IsLocalRing.residue (valRingCp p)
        (⟨ιₚ (((cmFieldWord E p).g^[k] σ_w) (xw : E)),
            norm_ringOfIntegers_le (ιₚ.comp ((cmFieldWord E p).g^[k] σ_w)) xw⟩ -
          ⟨(embTorusWeight h_unram ((cmFieldWord E p).g^[k] σ_w) γ : ℂ_[p]),
            hw_mem ((cmFieldWord E p).g^[k] σ_w)⟩) = 0 := by
      rw [map_sub, hres_eq, sub_self]
    have hnu := (IsLocalRing.residue_eq_zero_iff _).1 hsub0
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one] at hnu
    exact lt_of_le_of_ne
      (sub_mem (norm_ringOfIntegers_le (ιₚ.comp ((cmFieldWord E p).g^[k] σ_w)) xw) (hw_mem _)) hnu
  -- Combine local lifts via Chinese Remainder Theorem across `S = finPlacesAbove E p`
  let S : Finset (FinPlace E) := finPlacesAbove E p
  have hS_mem (w : S) : (p : 𝓞 E) ∈ w.1.asIdeal := (mem_finPlacesAbove_iff hp.out).1 w.2
  choose xw hxw using fun w : S ↦ h_local w.1 (hS_mem w)
  have hcop : Pairwise fun w₁ w₂ : S ↦ IsCoprime w₁.1.asIdeal w₂.1.asIdeal := by
    intro w₁ w₂ hne
    have hne' : w₁.1.asIdeal ≠ w₂.1.asIdeal :=
      fun h ↦ hne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))
    exact Ideal.isCoprime_iff_sup_eq.2
      ((IsDedekindDomain.HeightOneSpectrum.isMaximal w₁.1).coprime_of_ne
        (IsDedekindDomain.HeightOneSpectrum.isMaximal w₂.1) hne')
  let crt := Ideal.quotientInfRingEquivPiQuotient (fun w : S ↦ w.1.asIdeal) hcop
  obtain ⟨q₀, hq₀⟩ := crt.surjective (fun w : S ↦ Ideal.Quotient.mk w.1.asIdeal (xw w))
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective q₀
  have hx₀ (w : S) : Ideal.Quotient.mk w.1.asIdeal x₀ = Ideal.Quotient.mk w.1.asIdeal (xw w) :=
    congrFun hq₀ w
  have hx₀_diff (σ : E →+* ℂ) :
      ‖ιₚ (σ (x₀ : E)) - (embTorusWeight h_unram σ γ : ℂ_[p])‖ < 1 := by
    let w : S := ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb _)⟩
    have hq : Ideal.Quotient.mk w.1.asIdeal x₀ = Ideal.Quotient.mk w.1.asIdeal (xw w) := hx₀ w
    have hmem_I : x₀ - xw w ∈ w.1.asIdeal := Ideal.Quotient.eq.1 hq
    have hlt1 : ‖ιₚ (σ ((x₀ - xw w : 𝓞 E) : E))‖ < 1 := (mem_placeOfEmb (ιₚ.comp σ) _).1 hmem_I
    have hlt2 : ‖ιₚ (σ (xw w : E)) - (embTorusWeight h_unram σ γ : ℂ_[p])‖ < 1 := hxw w σ rfl
    have hsplit : ιₚ (σ (x₀ : E)) - (embTorusWeight h_unram σ γ : ℂ_[p]) =
        ιₚ (σ ((x₀ - xw w : 𝓞 E) : E)) + (ιₚ (σ (xw w : E)) - (embTorusWeight h_unram σ γ : ℂ_[p])) := by
      simp [map_sub]
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt1 hlt2)
  refine ⟨fun n ↦ x₀ ^ (p ^ (f₀ * n)), fun σ ↦ ?_⟩
  have ht := tendsto_pow_prime_pow_sub (p := p) (norm_ringOfIntegers_le (ιₚ.comp σ) x₀)
    (hw_mem σ) (hx₀_diff σ)
  have ht_sub : Tendsto (fun n : ℕ ↦ ιₚ (σ (x₀ : E)) ^ (p ^ (f₀ * n)) -
      ((embTorusWeight h_unram σ γ : ℂ_[p]ˣ) : ℂ_[p]) ^ (p ^ (f₀ * n))) atTop (nhds 0) :=
    ht.comp (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left f₀ hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hf₀_pos⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht_sub
  refine ht_sub.congr fun n ↦ ?_
  have hcast : ((x₀ ^ (p ^ (f₀ * n)) : 𝓞 E) : E) = (x₀ : E) ^ (p ^ (f₀ * n)) := by simp
  rw [hcast, map_pow, map_pow, hw_fix σ n]

end RatCombinatoricsAndTorus

/-! ## 2. Native Polydisc Integrality of `ratCoordSeries` and `cmOffCharacterFrame ratUnitSeries` -/

section RatPolydiscIntegrality

open scoped Classical
open WithPiTopology

/-- At `k = ℚ` and any good non-split prime `p`, `CMRadiusIntegral (P.E s) p A` is equivalent to
`A.rescale (fun _ ↦ ϖ) ∈ seriesToCp.range` for ANY scalar `ϖ : ℂ_[p]` of norm
`p ^ (-varpiValuation P.d p)`. -/
private lemma cmRadiusIntegral_iff_rescale_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation P.d p))
    (A : MvPowerSeries (P.Φ s) ℂ_[p]) :
    CMRadiusIntegral (P.E s) p A ↔ A.rescale (fun _ ↦ ϖ) ∈ seriesToCp.range := by
  rw [mem_range_seriesToCp_iff]
  simp only [CMRadiusIntegral, coeff_rescale, norm_mul, Finsupp.prod, norm_prod, norm_pow, hϖ]
  have hrad (σ : P.Φ s) :
      (cmFieldWord (P.E s) p).radius p ((cmFieldWord_markEquiv (P.E s) p).symm σ) =
        varpiValuation P.d p :=
    cmFieldWord_radius_rat P hp_ns hp_q1 hp_d σ
  simp_rw [hrad]

/-- **Coordinate bound (`cmField_bounds` clause 3) at `k = ℚ`:**
at every good non-split prime `p` (`p ∤ P.q₁ s`, `p ≠ P.d`), every coordinate series
`(P.ratCoordSeries s τ).map ιₚ` is integral on the native CM polydisc. -/
theorem cmRadiusIntegral_ratCoordSeries (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (τ : P.Φ s) :
    CMRadiusIntegral (P.E s) p ((P.ratCoordSeries s τ).map ιₚ) := by
  obtain ⟨ϖ₀, _, hϖ₀_norm, -⟩ := P.cmCurve.exists_scaled_formalParam (p := p)
  have hpf_norm : ‖ιₚ (P.periodFactor s)‖ = 1 := P.norm_iota_periodFactor_eq_one s hp_q1
  have hpf_ne : ιₚ (P.periodFactor s) ≠ 0 := norm_pos_iff.1 (by rw [hpf_norm]; exact zero_lt_one)
  let ϖ : ℂ_[p] := ϖ₀ * (ιₚ (P.periodFactor s))⁻¹
  have hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation P.d p) := by
    simp [ϖ, hϖ₀_norm, hpf_norm]
  rw [cmRadiusIntegral_iff_rescale_rat P hp_ns hp_q1 hp_d hϖ_norm]
  have h_resc :
      ((P.ratCoordSeries s τ).map ιₚ).rescale (fun _ ↦ ϖ) =
        ((taylorVia ιₚ P.cmCurve.translatedY).rescale ϖ₀).subst
          (linearSeries fun σ : P.Φ s ↦
            ιₚ (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))) := by
    rw [ratCoordSeries, PowerSeries.map_subst (hasSubst_linearSeries _),
      show (linearSeries fun σ : P.Φ s ↦ P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))).map ιₚ =
          linearSeries (fun σ : P.Φ s ↦ ιₚ (P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))) by
        simp [linearSeries, map_sum, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X],
      rescale_subst_linearSeries, show PowerSeries.map ιₚ (taylorAtZero P.cmCurve.translatedY) =
        taylorVia ιₚ P.cmCurve.translatedY from rfl]
    have hmul :
        linearSeries (fun σ : P.Φ s ↦ ιₚ (P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))) =
          ιₚ (P.periodFactor s) • linearSeries (fun σ : P.Φ s ↦ ιₚ (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))) := by
      ext d; simp [linearSeries, Finset.smul_sum, smul_smul, map_mul]
    rw [hmul, ← subst_rescale_eq_subst_smul _ (hasSubst_linearSeries _), PowerSeries.rescale_rescale]
    congr 1
    simp only [ϖ]
    field_simp [hpf_ne]
  rw [h_resc]
  obtain ⟨g_y, hg_y⟩ := P.cmCurve.rescale_mem_range_seriesToCp hϖ₀_norm.le
    P.cmCurve.isSeriesGenerator_translatedY.generator_mem
  have hcoeff_le (σ : P.Φ s) :
      ‖ιₚ (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))‖ ≤ 1 := by
    have hroot : (ιₚ (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))) ^ P.q₁ s = 1 := by
      rw [← map_pow, ← map_pow, ← map_pow, pow_right_comm,
        (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, one_pow, map_one, map_one, map_one]
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨P.q₁ s, NeZero.pos _, hroot⟩).norm_eq_one.le
  let c_val (σ : P.Φ s) : valRingCp p :=
    ⟨ιₚ (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))), hcoeff_le σ⟩
  refine ⟨PowerSeries.subst (linearSeries c_val) g_y, ?_⟩
  rw [← hg_y]
  have h_eq : seriesToCp (PowerSeries.subst (linearSeries c_val) g_y) =
      PowerSeries.subst (linearSeries fun σ ↦ (c_val σ : ℂ_[p])) (seriesToCp g_y) := by
    rw [seriesToCp_subst (constantCoeff_linearSeries c_val)]
    congr 1
    simp [linearSeries, seriesToCp, map_sum, MvPowerSeries.map_X]
  exact h_eq

/-- **Off-character / similitude bound (`cmField_bounds` clause 2) at `k = ℚ`:**
at every good non-split prime `p` (`p ∤ P.q₁ s`, `p ≠ P.d`), the off-character part
`cmOffCharacterFrame (P.E s) p hu ((P.ratUnitSeries s).map ιₚ)` is integral on the native CM
polydisc, proved directly from `P.exists_hasNormalForm` (`ThetaProducts.lean`) and
`cmTorusWeight_mul_partner_eq_norm`. -/
theorem cmRadiusIntegral_offCharacter_ratUnitSeries (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    CMRadiusIntegral (P.E s) p
      (cmOffCharacterFrame (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
        ((P.ratUnitSeries s).map ιₚ)) := by
  let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  have hp3 : 3 ≤ p := three_le_of_not_dvd_q₁ P hp_q1
  have hp_inert : chiK P.d p = -1 := chiK_eq_neg_one_of_not_splits_ne_d P hp_ns hp_d
  have hconst_u : constantCoeff ((P.ratUnitSeries s).map ιₚ) = 1 := by
    rw [MvPowerSeries.constantCoeff_map, P.constantCoeff_ratUnitSeries, map_one]
  rw [← cmLieSimQuotient_integral_iff_offCharacter (P.E s) p hu hp3 _ hconst_u]
  have hq_ne : P.q₁ s ≠ 0 := NeZero.ne (P.q₁ s)
  let u_res : Fin (P.q₁ s) → Unit → P.E s := fun j _ ↦ P.ζ s ^ j.val / (P.q₁ s : P.E s)
  let m_res : Fin (P.q₁ s) → ℕ := fun _ ↦ P.q₁ s
  have h_res : IsResolution u_res m_res := by
    have htf := isTightFrame_pow (P := P) (s := s) (P.isPrimitiveRoot_zeta (s := s))
    intro x y
    have hsum := htf.sum_mul_conj x.1 y.1
    simp only [Pi.one_apply, Nat.cast_one, one_mul] at hsum
    have h_eq : ∀ j : Fin (P.q₁ s),
        (m_res j : ℂ) * (Φ x.1 (u_res j x.2) * dagger (u_res j) y) =
          (P.q₁ s : ℂ)⁻¹ * (Φ x.1 (P.ζ s ^ j.val) * conj (Φ y.1 (P.ζ s ^ j.val))) := fun j ↦ by
      simp only [m_res, u_res, dagger, map_div₀, map_natCast]
      have hqC : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq_ne
      field_simp [hqC]
    simp_rw [h_eq, ← Finset.mul_sum, hsum]
    have hqC : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq_ne
    have hxy_snd : x.2 = y.2 := Subsingleton.elim _ _
    by_cases hστ : x.1 = y.1
    · have hxy : x = y := Prod.ext hστ hxy_snd
      rw [ite_eq_left hστ, ite_eq_left hxy, inv_mul_cancel₀ hqC]
    · have hxy : x ≠ y := fun h ↦ hστ (congrArg Prod.fst h)
      rw [ite_eq_right hστ, ite_eq_right hxy, mul_zero]
  have h_int_u (j : Fin (P.q₁ s)) (i : Unit) : IsIntegralAbove p (u_res j i) := by
    intro w hw
    simp only [u_res, map_div₀]
    have hζ_int : IsIntegral ℤ (P.ζ s ^ j.val) :=
      (IsIntegral.of_pow (NeZero.pos (P.q₁ s)) ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)).pow _
    have hζ_le : w.valuation (P.E s) (P.ζ s ^ j.val) ≤ 1 :=
      w.valuation_le_one (⟨P.ζ s ^ j.val, hζ_int⟩ : 𝓞 (P.E s))
    have hq_notMem : ((P.q₁ s : ℕ) : 𝓞 (P.E s)) ∉ w.asIdeal := by
      intro hq_mem
      have hcop : IsCoprime (p : ℤ) (P.q₁ s : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.2 (by
          rw [Int.gcd_natCast_natCast]
          exact hp.out.coprime_iff_not_dvd.2 hp_q1)
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by
        have hcast : (a : 𝓞 (P.E s)) * (p : 𝓞 (P.E s)) + (b : 𝓞 (P.E s)) * (P.q₁ s : 𝓞 (P.E s)) = 1 := by
          exact_mod_cast hab
        rw [← hcast]
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hq_mem)
      exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1 isUnit_one)
    have hq_val : w.valuation (P.E s) (P.q₁ s : P.E s) = 1 := by
      have hcast : (P.q₁ s : P.E s) = algebraMap (𝓞 (P.E s)) (P.E s) (P.q₁ s : 𝓞 (P.E s)) := by simp
      rw [hcast]
      exact (w.valuation_eq_one_iff_notMem (K := P.E s)).2 hq_notMem
    rw [hq_val, div_one]
    exact hζ_le
  have hqc_ne_one : P.quadChar (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal ≠ 1 := by
    have hq_norm : (primeBelow (P.basePlace (k := ℚ)) (p := p)).q = p :=
      (splitsCompletely_rat hp.out _ (natCast_mem_primeBelow P.basePlace)).1
    rw [P.quadChar_rat, hq_norm, hp_inert]
    norm_num
  obtain ⟨ϖ₀, l_nf, hϖ₀_norm, _, h_nf_all⟩ := P.exists_hasNormalForm s hqc_ne_one
  have h_nf := h_nf_all u_res m_res h_res h_int_u 1 (one_mem _)
  rw [mul_one] at h_nf
  have hpf_norm : ‖ιₚ (P.periodFactor s)‖ = 1 := P.norm_iota_periodFactor_eq_one s hp_q1
  have hpf_ne : ιₚ (P.periodFactor s) ≠ 0 := norm_pos_iff.1 (by rw [hpf_norm]; exact zero_lt_one)
  let ϖ : ℂ_[p] := ϖ₀ * (ιₚ (P.periodFactor s))⁻¹
  have hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation P.d p) := by simp [ϖ, hϖ₀_norm, hpf_norm]
  let eU : P.Φ s × Unit ≃ P.Φ s := Equiv.prodPUnit (P.Φ s)
  have h_thetaProd_eq :
      (P.cmCurve.thetaProd (daggerForms u_res) m_res).rescale (fun _ ↦ ϖ₀) =
        rename eU.symm (((P.ratUnitSeries s).map ιₚ).rescale (fun _ ↦ ϖ)) := by
    rw [CMLattice.thetaProd, ratUnitSeries, map_prod, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [m_res, map_pow]
    congr 1
    rw [PowerSeries.map_subst (hasSubst_linearSeries _),
      show (linearSeries fun τ : P.Φ s ↦ P.periodFactor s / (P.q₁ s : ℂ) * (conj (Φ τ (P.ζ s))) ^ j.val).map ιₚ =
          linearSeries fun τ : P.Φ s ↦ ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * (conj (Φ τ (P.ζ s))) ^ j.val) by
        simp [linearSeries, map_sum, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X],
      rescale_subst_linearSeries, rescale_subst_linearSeries,
      show PowerSeries.map ιₚ (taylorAtZero P.cmCurve.θ) = taylorVia ιₚ P.cmCurve.θ from rfl]
    have h_ren :
        rename eU.symm
          (((taylorVia ιₚ P.cmCurve.θ).rescale ϖ).subst
            (linearSeries fun τ : P.Φ s ↦ ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * (conj (Φ τ (P.ζ s))) ^ j.val))) =
        ((taylorVia ιₚ P.cmCurve.θ).rescale ϖ).subst
          (linearSeries fun x : P.Φ s × Unit ↦
            ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * (conj (Φ x.1 (P.ζ s))) ^ j.val)) := by
      rw [PowerSeries.subst_def, PowerSeries.subst_def, MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const
          (MvPowerSeries.HasSubst.X_comp eU.symm)]
      congr 1
      funext _
      rw [← MvPowerSeries.rename_eq_subst]
      simp only [linearSeries, map_sum, map_smul, MvPowerSeries.rename_X]
      rw [Fintype.sum_prod_type_right]
      simp [eU]
    rw [h_ren]
    have h_scale_form :
        linearSeries (fun x : P.Φ s × Unit ↦ ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * (conj (Φ x.1 (P.ζ s))) ^ j.val)) =
          ιₚ (P.periodFactor s) • linearSeries (daggerForms u_res j) := by
      simp only [linearSeries, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      simp only [daggerForms, dagger, u_res, map_div₀, map_mul, map_pow, map_natCast]
      ring
    rw [h_scale_form, ← subst_rescale_eq_subst_smul _ (hasSubst_linearSeries _), PowerSeries.rescale_rescale]
    congr 1
    simp only [ϖ]
    field_simp [hpf_ne]
  obtain ⟨W_nf, hW_nf_eq⟩ := h_nf
  rw [h_thetaProd_eq] at hW_nf_eq
  let W₀ : MvPowerSeries (P.Φ s) (valRingCp p) := rename eU W_nf
  let S₀ : MvPowerSeries (P.Φ s) (valRingCp p) :=
    rename eU (couplingSum (partnerExponents P.d p) (P.partner s p) l_nf)
  have h_u_fact :
      ((P.ratUnitSeries s).map ιₚ).rescale (fun _ ↦ ϖ) =
        seriesToCp W₀ * expSubst ((ϖ₀ ^ (p + 1) / (p : ℂ_[p])) • seriesToCp S₀) := by
    have h1 := congrArg (rename eU) hW_nf_eq
    have h_lhs : rename eU (rename eU.symm (((P.ratUnitSeries s).map ιₚ).rescale (fun _ ↦ ϖ))) =
        ((P.ratUnitSeries s).map ιₚ).rescale (fun _ ↦ ϖ) := by
      have h_id : (eU ∘ eU.symm : P.Φ s → P.Φ s) = id := eU.self_comp_symm
      rw [← AlgHom.comp_apply, MvPowerSeries.rename_comp_rename]
      simp only [h_id, MvPowerSeries.rename_id, AlgHom.id_apply]
    rw [h_lhs, map_mul] at h1
    have hW_ren : rename eU (seriesToCp W_nf) = seriesToCp W₀ := by
      ext d
      change coeff d (rename eU (seriesToCp W_nf)) = ((coeff d (rename eU W_nf) : valRingCp p) : ℂ_[p])
      rw [MvPowerSeries.rename_map]; rfl
    have hS_ren : rename eU (expSubst ((ϖ₀ ^ (p + 1) / (p : ℂ_[p])) •
          seriesToCp (couplingSum (c := Unit) (partnerExponents P.d p) (P.partner s p) l_nf))) =
        expSubst ((ϖ₀ ^ (p + 1) / (p : ℂ_[p])) • seriesToCp S₀) := by
      have h0 : constantCoeff ((ϖ₀ ^ (p + 1) / (p : ℂ_[p])) •
          seriesToCp (couplingSum (c := Unit) (partnerExponents P.d p) (P.partner s p) l_nf)) = 0 := by
        rw [smul_eq_C_mul, map_mul, constantCoeff_C,
          show constantCoeff (seriesToCp (couplingSum (c := Unit) (partnerExponents P.d p) (P.partner s p) l_nf)) =
            ((constantCoeff (couplingSum (c := Unit) (partnerExponents P.d p) (P.partner s p) l_nf) : valRingCp p) : ℂ_[p]) from
          MvPowerSeries.constantCoeff_map _ _, constantCoeff_couplingSum, ZeroMemClass.coe_zero, mul_zero]
      rw [expSubst, expSubst, PowerSeries.subst_def, PowerSeries.subst_def, MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero h0).const
          (MvPowerSeries.HasSubst.X_comp eU)]
      congr 1
      funext _
      rw [← MvPowerSeries.rename_eq_subst, map_smul]
      congr 1
      exact MvPowerSeries.rename_map _ _ _
    rw [hW_ren, hS_ren] at h1
    exact h1
  have hS₀_const : constantCoeff ((ϖ₀ ^ (p + 1) / (p : ℂ_[p])) • seriesToCp S₀) = 0 := by
    have h0 : constantCoeff (couplingSum (c := Unit) (partnerExponents P.d p) (P.partner s p) l_nf) = 0 :=
      constantCoeff_couplingSum
    have h1 : constantCoeff S₀ = 0 := by
      change constantCoeff (rename eU (couplingSum (c := Unit) (partnerExponents P.d p) (P.partner s p) l_nf)) = 0
      rw [MvPowerSeries.constantCoeff_rename, h0]
    rw [smul_eq_C_mul, map_mul, constantCoeff_C,
      show constantCoeff (seriesToCp S₀) = ((constantCoeff S₀ : valRingCp p) : ℂ_[p]) from
        MvPowerSeries.constantCoeff_map _ _, h1, ZeroMemClass.coe_zero, mul_zero]
  have h_expS₀_const : constantCoeff (expSubst ((ϖ₀ ^ (p + 1) / (p : ℂ_[p])) • seriesToCp S₀)) = 1 := by
    rw [expSubst, constantCoeff_subst_of_constantCoeff_eq_zero _ hS₀_const]
    simp
  have hW₀_const : constantCoeff W₀ = 1 := by
    have hc := congrArg constantCoeff h_u_fact
    rw [constantCoeff_rescale_mv, hconst_u, map_mul, h_expS₀_const, mul_one] at hc
    exact Subtype.ext (by
      have h1 : constantCoeff (seriesToCp W₀) = ((constantCoeff W₀ : valRingCp p) : ℂ_[p]) :=
        MvPowerSeries.constantCoeff_map _ _
      rw [← h1, ← hc]; rfl)
  have hS₀_sim (γ : cmSimilitudeTorus (P.E s) p hu) :
      rescale (fun τ : P.Φ s ↦ (cmTorusWeight (P.E s) p hu τ γ : ℂ_[p])) (seriesToCp S₀) =
        (cmTorusNorm (P.E s) p hu γ : ℂ_[p]) • seriesToCp S₀ := by
    let w : P.Φ s → ℂ_[p] := fun τ ↦ (cmTorusWeight (P.E s) p hu τ γ : ℂ_[p])
    let ν : ℂ_[p] := (cmTorusNorm (P.E s) p hu γ : ℂ_[p])
    have h_rescale_X (τ : P.Φ s) : rescale w (X τ : MvPowerSeries (P.Φ s) ℂ_[p]) = w τ • X τ := by
      ext d
      rw [coeff_rescale, coeff_smul, coeff_X]
      split_ifs with h
      · subst h; simp
      · simp
    have h_coup (e : ℕ) (he : e ∈ partnerExponents P.d p) (j : ℕ) :
        rescale w (rename eU (seriesToCp ((coupling (P.partner s p) e : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) ^ p ^ j))) =
          ν • rename eU (seriesToCp ((coupling (P.partner s p) e : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) ^ p ^ j)) := by
      have he_odd : Odd e := by
        simp only [partnerExponents, hp_d, hp_inert, false_or, true_and, Set.mem_ofPred_eq] at he
        exact he
      have h_pow_one :
          rescale w (rename eU (seriesToCp (coupling (P.partner s p) e : MvPowerSeries (P.Φ s × Unit) (valRingCp p)))) =
            ν • rename eU (seriesToCp (coupling (P.partner s p) e : MvPowerSeries (P.Φ s × Unit) (valRingCp p))) := by
        simp only [coupling, map_sum, map_mul, map_pow, MvPowerSeries.rename_X,
          MvPowerSeries.map_X, seriesToCp, h_rescale_X, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hmul_wt : w x.1 ^ p ^ e * w (P.partner s p e x.1) = ν := by
          have := congrArg Units.val (cmTorusWeight_mul_partner_eq_norm P hp_ns hp_q1 hp_d x.1 he_odd γ)
          simpa [w, ν] using this
        rw [smul_pow, smul_mul_smul_comm]
        simp only [eU, Equiv.prodPUnit_apply, hmul_wt]
      rw [map_pow, map_pow, map_pow, h_pow_one, smul_pow]
      have hν_pow : ν ^ p ^ j = ν := by
        have := congrArg Units.val (cmTorusNorm_pow_p_pow hu γ j)
        simpa [ν] using this
      rw [hν_pow]
    have hsum_raw := hasSum_couplingSum (p := p) (S := partnerExponents P.d p)
      (pr := P.partner s p) (l := l_nf) (c := Unit)
    ext d
    have h_coeff_ren (F : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) :
        coeff d (rename eU (seriesToCp F)) =
          ((coeff (d.comapDomain eU eU.injective.injOn) F : valRingCp p) : ℂ_[p]) := by
      have h_emb : Finsupp.embDomain eU.toEmbedding (d.comapDomain eU eU.injective.injOn) = d := by
        ext x
        rw [Finsupp.embDomain_apply, dite_eq_left ⟨eU.symm x, eU.apply_symm_apply x⟩,
          Finsupp.comapDomain_apply]
        congr 1
        exact Classical.choose_spec (⟨eU.symm x, eU.apply_symm_apply x⟩ : ∃ y, eU y = x)
      conv_lhs => rw [← h_emb]
      exact MvPowerSeries.coeff_embDomain_rename eU.toEmbedding (seriesToCp F) _
    have hS_eq : seriesToCp S₀ = rename eU (seriesToCp (couplingSum (partnerExponents P.d p) (P.partner s p) l_nf)) := by
      ext e'
      change ((coeff e' (rename eU _) : valRingCp p) : ℂ_[p]) = _
      rw [MvPowerSeries.rename_map]; rfl
    have h_ev₁ : HasSum (fun x : partnerExponents P.d p × ℕ ↦
        coeff d (rescale w (rename eU (seriesToCp
          (l_nf x.1.1 x.2 • (coupling (P.partner s p) x.1.1 : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) ^ p ^ x.2)))))
        (coeff d (rescale w (seriesToCp S₀))) := by
      let f₁ : MvPowerSeries (P.Φ s × Unit) (valRingCp p) →+ ℂ_[p] :=
        AddMonoidHom.mk' (fun F ↦ coeff d (rescale w (rename eU (seriesToCp F))))
          fun a b ↦ by simp [map_add]
      have hc1 : Continuous f₁ := by
        have hren : (f₁ : MvPowerSeries (P.Φ s × Unit) (valRingCp p) → ℂ_[p]) =
            fun F ↦ (d.prod fun τ k ↦ w τ ^ k) *
              ((coeff (d.comapDomain eU eU.injective.injOn) F : valRingCp p) : ℂ_[p]) := funext fun F ↦ by
          change coeff d (rescale w (rename eU (seriesToCp F))) = _
          rw [coeff_rescale, h_coeff_ren]
        rw [hren]
        exact continuous_const.mul
          (continuous_subtype_val.comp (MvPowerSeries.WithPiTopology.continuous_coeff _ _))
      simpa only [f₁, AddMonoidHom.mk'_apply, Function.comp_def, hS_eq] using hsum_raw.map f₁ hc1
    have h_ev₂ : HasSum (fun x : partnerExponents P.d p × ℕ ↦
        coeff d (ν • rename eU (seriesToCp
          (l_nf x.1.1 x.2 • (coupling (P.partner s p) x.1.1 : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) ^ p ^ x.2))))
        (coeff d (ν • seriesToCp S₀)) := by
      let f₂ : MvPowerSeries (P.Φ s × Unit) (valRingCp p) →+ ℂ_[p] :=
        AddMonoidHom.mk' (fun F ↦ coeff d (ν • rename eU (seriesToCp F)))
          fun a b ↦ by simp [map_add, smul_add]
      have hc2 : Continuous f₂ := by
        have hren : (f₂ : MvPowerSeries (P.Φ s × Unit) (valRingCp p) → ℂ_[p]) =
            fun F ↦ ν * ((coeff (d.comapDomain eU eU.injective.injOn) F : valRingCp p) : ℂ_[p]) := funext fun F ↦ by
          change coeff d (ν • rename eU (seriesToCp F)) = _
          rw [coeff_smul, h_coeff_ren]
        rw [hren]
        exact continuous_const.mul
          (continuous_subtype_val.comp (MvPowerSeries.WithPiTopology.continuous_coeff _ _))
      simpa only [f₂, AddMonoidHom.mk'_apply, Function.comp_def, hS_eq] using hsum_raw.map f₂ hc2
    refine h_ev₁.unique (h_ev₂.congr_fun fun x ↦ ?_)
    have hsmul (F : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) (a : valRingCp p) :
        seriesToCp (a • F) = (a : ℂ_[p]) • seriesToCp F := by
      ext e'; simp [seriesToCp]
    have h_resc_smul (a : ℂ_[p]) (F : MvPowerSeries (P.Φ s) ℂ_[p]) :
        rescale w (a • F) = a • rescale w F := by
      ext e'; simp [coeff_rescale, mul_left_comm]
    rw [hsmul, map_smul, h_resc_smul, h_coup x.1.1 x.1.2 x.2, smul_comm]
  intro γ
  rw [cmRadiusIntegral_iff_rescale_rat P hp_ns hp_q1 hp_d hϖ_norm]
  let w : P.Φ s → ℂ_[p] := fun τ ↦ (cmTorusWeight (P.E s) p hu τ γ : ℂ_[p])
  let ν : ℂ_[p] := (cmTorusNorm (P.E s) p hu γ : ℂ_[p])
  have hW₀_cp_const : constantCoeff (seriesToCp W₀) = 1 := by
    rw [MvPowerSeries.constantCoeff_map, hW₀_const]; rfl
  have hlog_u : mvLogOf (((P.ratUnitSeries s).map ιₚ).rescale (fun _ ↦ ϖ)) =
      mvLogOf (seriesToCp W₀) + (ϖ₀ ^ (p + 1) / (p : ℂ_[p])) • seriesToCp S₀ := by
    rw [h_u_fact, mvLogOf_mul hW₀_cp_const h_expS₀_const, mvLogOf_expSubst hS₀_const]
  have h_sim_eq :
      (cmLieSimQuotient (P.E s) p hu ((P.ratUnitSeries s).map ιₚ) γ).rescale (fun _ ↦ ϖ) =
        rescale w (seriesToCp W₀) * expSubst ((-ν) • mvLogOf (seriesToCp W₀)) := by
    have hL0 : constantCoeff (mvLogOf ((P.ratUnitSeries s).map ιₚ)) = 0 :=
      constantCoeff_mvLogOf hconst_u
    have hdiff0 : constantCoeff (rescale w (mvLogOf ((P.ratUnitSeries s).map ιₚ)) -
        ν • mvLogOf ((P.ratUnitSeries s).map ιₚ)) = 0 := by
      simp [constantCoeff_rescale_mv, smul_eq_C_mul, hL0]
    rw [cmLieSimQuotient, rescale_expSubst _ hdiff0]
    have h_resc_smul (r : P.Φ s → ℂ_[p]) (a : ℂ_[p]) (F : MvPowerSeries (P.Φ s) ℂ_[p]) :
        rescale r (a • F) = a • rescale r F := by
      ext e'; simp [coeff_rescale, mul_left_comm]
    have harg :
        rescale (fun _ ↦ ϖ) (rescale w (mvLogOf ((P.ratUnitSeries s).map ιₚ)) -
            ν • mvLogOf ((P.ratUnitSeries s).map ιₚ)) =
          rescale w (mvLogOf (seriesToCp W₀)) + (-ν) • mvLogOf (seriesToCp W₀) := by
      have hcomm : rescale (fun _ ↦ ϖ) (rescale w (mvLogOf ((P.ratUnitSeries s).map ιₚ))) =
          rescale w (mvLogOf (((P.ratUnitSeries s).map ιₚ).rescale (fun _ ↦ ϖ))) := by
        rw [mvLogOf_rescale _ hconst_u, rescale_rescale, rescale_rescale]
        congr 1; ext τ; simp [mul_comm]
      rw [map_sub, hcomm, h_resc_smul, ← mvLogOf_rescale _ hconst_u, hlog_u, map_add, h_resc_smul,
        hS₀_sim γ, smul_add, smul_comm ν (ϖ₀ ^ (p + 1) / (p : ℂ_[p]))]
      simp [sub_eq_add_neg, neg_smul]
      abel
    rw [harg, expSubst_add _
      (by simp [constantCoeff_rescale_mv, constantCoeff_mvLogOf hW₀_cp_const])
      (by simp [smul_eq_C_mul, constantCoeff_mvLogOf hW₀_cp_const])]
    congr 1
    rw [← rescale_expSubst _ (constantCoeff_mvLogOf hW₀_cp_const),
      expSubst_mvLogOf hW₀_cp_const]
  rw [h_sim_eq]
  have hfac1 : rescale w (seriesToCp W₀) ∈ seriesToCp.range := by
    rw [mem_range_seriesToCp_iff]
    intro d
    rw [coeff_rescale, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans (coeff d W₀).2
    rw [Finsupp.prod, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ ?_
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    have hfin : IsOfFinOrder (cmTorusWeight (P.E s) p hu τ γ : ℂ_[p]) := by
      have hord := isOfFinOrder_of_finite γ
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨orderOf γ, hord.orderOf_pos, ?_⟩
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
    exact hfin.norm_eq_one.le
  have hfac2 : expSubst ((-ν) • mvLogOf (seriesToCp W₀)) ∈ seriesToCp.range := by
    have hneg_mem : -ν ∈ closure (Set.range (Nat.cast : ℕ → ℂ_[p])) := by
      let φ := ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (valRingCp p))
      let z := γ.1.2.2
      let v : valRingCp p := ⟨(teichmullerZMod p z : ℂ_[p]), teichmullerLift_mem φ z⟩
      let n := (-(z : ZMod p)).val
      have hred : IsLocalRing.residue (valRingCp p) (n : valRingCp p) =
          IsLocalRing.residue (valRingCp p) (-v) := by
        rw [map_natCast, map_neg, show IsLocalRing.residue (valRingCp p) v = φ (z : ZMod p) from
          teichmullerLift_residue φ z, ← map_neg, ← ZMod.natCast_zmod_val (-(z : ZMod p)), map_natCast]
      have hpow : (v : ℂ_[p]) ^ (p - 1) = 1 := by
        simpa only [v, teichmullerZMod, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] using
          congrArg Units.val (teichmullerLift_pow_card_sub_one φ z)
      have hunit : ‖(v : ℂ_[p])‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : p - 1 ≠ 0)).1
          ((norm_pow _ _).symm.trans (by rw [hpow, norm_one]))
      have hfixed : (-v : ℂ_[p]) ^ p = -v := by
        rw [(hp.out.odd_of_ne_two (by omega)).neg_pow]
        apply congrArg Neg.neg
        calc (v : ℂ_[p]) ^ p = v ^ ((p - 1) + 1) := congrArg ((v : ℂ_[p]) ^ ·) (by omega)
          _ = v := by rw [pow_succ, hpow, one_mul]
      have hlim := New.tendsto_pow_pow_of_residue_eq (x := (n : valRingCp p)) (y := -v)
        (dvd_refl p) hred (by simpa using hunit)
        (fun i ↦ by simpa using Function.iterate_fixed (f := fun x : ℂ_[p] ↦ x ^ p) hfixed i)
      exact mem_closure_iff_seq_limit.2 ⟨fun i ↦ ((n ^ p ^ i : ℕ) : ℂ_[p]), fun _ ↦ ⟨_, rfl⟩,
        by simpa [v, ν, cmTorusNorm] using hlim⟩
    have hL_const : constantCoeff (mvLogOf (seriesToCp W₀)) = 0 := constantCoeff_mvLogOf hW₀_cp_const
    have hc : Continuous fun a : ℂ_[p] ↦ expSubst (a • mvLogOf (seriesToCp W₀)) := by
      simp only [expSubst,
        ← subst_rescale_eq_subst_smul (mvLogOf (seriesToCp W₀))
          (PowerSeries.HasSubst.of_constantCoeff_zero hL_const)]
      have hsub := New.continuous_subst_of_constantCoeff_eq_zero
        (Z := fun _ : Unit ↦ mvLogOf (seriesToCp W₀)) (fun _ ↦ hL_const)
      apply hsub.comp
      refine continuous_pi fun d ↦ ?_
      change Continuous fun a : ℂ_[p] ↦ MvPowerSeries.coeff d (PowerSeries.rescale a (PowerSeries.exp ℂ_[p]))
      obtain ⟨n, rfl⟩ : ∃ n, d = Finsupp.single () n := ⟨d (), Finsupp.ext fun i ↦ by cases i; simp⟩
      change Continuous fun a : ℂ_[p] ↦ PowerSeries.coeff n (PowerSeries.rescale a (PowerSeries.exp ℂ_[p]))
      simp only [PowerSeries.coeff_rescale]
      fun_prop
    rw [mem_range_seriesToCp_iff]
    intro d
    refine closure_minimal (t := {a : ℂ_[p] | ‖coeff d (expSubst (a • mvLogOf (seriesToCp W₀)))‖ ≤ 1}) ?_
      (isClosed_le (((MvPowerSeries.WithPiTopology.continuous_coeff _ _).comp hc).norm) continuous_const)
      hneg_mem
    rintro _ ⟨k, rfl⟩
    change ‖coeff d (expSubst ((k : ℂ_[p]) • mvLogOf (seriesToCp W₀)))‖ ≤ 1
    rw [Nat.cast_smul_eq_nsmul, expSubst_nsmul hL_const, expSubst_mvLogOf hW₀_cp_const, ← map_pow]
    exact (coeff d (W₀ ^ k)).2
  exact mul_mem hfac1 hfac2

end RatPolydiscIntegrality

/-! ## 3. Cartier Multiplication Bounds on `P.E s` (`cmField_bounds` Clause 1) -/

section RatCMCartierBounds

open scoped Classical

private lemma phi_zeta_pow_pred_eq_conj (P : Parameters ℚ) {s : ℕ} (σ : P.Φ s) :
    Φ σ (P.ζ s ^ (P.q₁ s - 1)) = conj (Φ σ (P.ζ s)) := by
  have hq_pos : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
  have hmul : P.ζ s ^ (P.q₁ s - 1) * P.ζ s = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hq_pos, (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one]
  have h1 : Φ σ (P.ζ s ^ (P.q₁ s - 1)) * Φ σ (P.ζ s) = 1 := by
    rw [← map_mul, hmul, map_one]
  have hne : Φ σ (P.ζ s) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have hnorm : ‖Φ σ (P.ζ s)‖ = 1 := by
    have hpow : ‖Φ σ (P.ζ s)‖ ^ P.q₁ s = 1 := by
      rw [← norm_pow, ← map_pow, (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq_pos.ne').1 hpow
  have hconj : conj (Φ σ (P.ζ s)) * Φ σ (P.ζ s) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  exact mul_right_cancel₀ hne (h1.trans hconj.symm)

/-- Exact Frobenius identity on the Vandermonde roots of unity at the predecessor mark:
`ιₚ (conj (Φ (ratPredMark τ) ζ) ^ j) ^ p² = ιₚ (conj (Φ τ ζ) ^ j)`. -/
private lemma rat_conj_phi_zeta_pow_predMark_pow_sq (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (j : ℕ) (τ : P.Φ s) :
    ιₚ (conj (Φ (ratPredMark P (p := p) τ) (P.ζ s)) ^ j) ^ p ^ 2 =
      ιₚ (conj (Φ τ (P.ζ s)) ^ j) := by
  have hq_pos : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
  have hζ_int : IsIntegral ℤ (P.ζ s) :=
    IsIntegral.of_pow hq_pos ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)
  let x : 𝓞 (P.E s) := ⟨(P.ζ s ^ (P.q₁ s - 1)) ^ j, (hζ_int.pow _).pow _⟩
  have hx_phi (σ : P.Φ s) : Φ σ (x : P.E s) = conj (Φ σ (P.ζ s)) ^ j := by
    change Φ σ ((P.ζ s ^ (P.q₁ s - 1)) ^ j) = _
    rw [map_pow, phi_zeta_pow_pred_eq_conj]
  have hcongr := (cmFieldWord_g_iterate_place_and_congr (E := P.E s) (p := p)
    2 (Φ (ratPredMark P (p := p) τ))).2 x
  rw [phi_ratPredMark P hp_ns hp_q1 hp_d τ, hx_phi τ, hx_phi (ratPredMark P (p := p) τ)] at hcongr
  set a : ℂ_[p] := ιₚ (conj (Φ τ (P.ζ s)) ^ j)
  set b : ℂ_[p] := ιₚ (conj (Φ (ratPredMark P (p := p) τ) (P.ζ s)) ^ j) ^ p ^ 2
  have ha_pow : a ^ P.q₁ s = 1 := by
    have h1 : (conj (Φ τ (P.ζ s)) ^ j) ^ P.q₁ s = 1 := by
      calc (conj (Φ τ (P.ζ s)) ^ j) ^ P.q₁ s
          = (conj (Φ τ (P.ζ s)) ^ P.q₁ s) ^ j := pow_right_comm _ _ _
        _ = (conj (Φ τ (P.ζ s ^ P.q₁ s))) ^ j := by congr 1; rw [← map_pow, ← map_pow]
        _ = 1 := by rw [(P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one, map_one, one_pow]
    dsimp only [a]
    rw [← map_pow, h1, map_one]
  have hb_pow : b ^ P.q₁ s = 1 := by
    have h1 : (conj (Φ (ratPredMark P (p := p) τ) (P.ζ s)) ^ j) ^ P.q₁ s = 1 := by
      calc (conj (Φ (ratPredMark P (p := p) τ) (P.ζ s)) ^ j) ^ P.q₁ s
          = (conj (Φ (ratPredMark P (p := p) τ) (P.ζ s)) ^ P.q₁ s) ^ j := pow_right_comm _ _ _
        _ = (conj (Φ (ratPredMark P (p := p) τ) (P.ζ s ^ P.q₁ s))) ^ j := by
            congr 1; rw [← map_pow, ← map_pow]
        _ = 1 := by rw [(P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one, map_one, one_pow]
    dsimp only [b]
    rw [pow_right_comm, ← map_pow, h1, map_one, one_pow]
  have ha_norm : ‖a‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq_pos.ne').1 ((norm_pow a _).symm.trans (by rw [ha_pow, norm_one]))
  have hb_norm : ‖b‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq_pos.ne').1 ((norm_pow b _).symm.trans (by rw [hb_pow, norm_one]))
  have hdiff_lt : ‖a - b‖ < 1 := hcongr
  by_contra hne
  have hsum_zero : ∑ i ∈ Finset.range (P.q₁ s), a ^ i * b ^ (P.q₁ s - 1 - i) = 0 := by
    have hprod : (a - b) * ∑ i ∈ Finset.range (P.q₁ s), a ^ i * b ^ (P.q₁ s - 1 - i) = 0 := by
      rw [mul_comm, geom_sum₂_mul, ha_pow, hb_pow, sub_self]
    exact (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  have hq_norm : ‖((P.q₁ s : ℕ) : ℂ_[p])‖ = 1 :=
    (hp.out.coprime_iff_not_dvd.2 hp_q1).norm_natCast_eq_one ℂ_[p]
  have hterm_lt (i : ℕ) (hi : i ∈ Finset.range (P.q₁ s)) :
      ‖b ^ (P.q₁ s - 1) - a ^ i * b ^ (P.q₁ s - 1 - i)‖ < 1 := by
    have hi_lt : i < P.q₁ s := Finset.mem_range.1 hi
    have hsplit : b ^ (P.q₁ s - 1) - a ^ i * b ^ (P.q₁ s - 1 - i) =
        (b ^ i - a ^ i) * b ^ (P.q₁ s - 1 - i) := by
      rw [sub_mul, ← pow_add, show i + (P.q₁ s - 1 - i) = P.q₁ s - 1 by omega]
    rw [hsplit, norm_mul, norm_pow, hb_norm, one_pow, mul_one, ← geom_sum₂_mul]
    rw [norm_mul, norm_sub_rev]
    have hle : ‖∑ k ∈ Finset.range i, b ^ k * a ^ (i - 1 - k)‖ ≤ 1 := by
      have h1 : ∀ k ∈ Finset.range i, ‖b ^ k * a ^ (i - 1 - k)‖ ≤ 1 := fun k _ ↦ by
        rw [norm_mul, norm_pow b, norm_pow a, hb_norm, ha_norm, one_pow, one_pow, mul_one]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h1
    calc ‖∑ k ∈ Finset.range i, b ^ k * a ^ (i - 1 - k)‖ * ‖a - b‖
        ≤ 1 * ‖a - b‖ := by gcongr
      _ < 1 := by simpa using hdiff_lt
  have hsum_lt : ‖((P.q₁ s : ℕ) : ℂ_[p]) * b ^ (P.q₁ s - 1)‖ < 1 := by
    have heq : ((P.q₁ s : ℕ) : ℂ_[p]) * b ^ (P.q₁ s - 1) =
        ∑ i ∈ Finset.range (P.q₁ s), (b ^ (P.q₁ s - 1) - a ^ i * b ^ (P.q₁ s - 1 - i)) := by
      rw [Finset.sum_sub_distrib, hsum_zero, sub_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [heq]
    have h_ul (S : Finset ℕ) (hS : ∀ i ∈ S, ‖b ^ (P.q₁ s - 1) - a ^ i * b ^ (P.q₁ s - 1 - i)‖ < 1) :
        ‖∑ i ∈ S, (b ^ (P.q₁ s - 1) - a ^ i * b ^ (P.q₁ s - 1 - i))‖ < 1 := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x T hx ih =>
        rw [Finset.sum_insert hx]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (hS x (Finset.mem_insert_self x T)) (ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)))
    exact h_ul _ hterm_lt
  rw [norm_mul, norm_pow, hq_norm, hb_norm, one_pow, mul_one] at hsum_lt
  exact lt_irrefl 1 hsum_lt

open PowerSeries.WithPiTopology in
private lemma rescale_translatedY_mem_of_mem_closure_quadInt (P : Parameters ℚ) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {δ : ℂ_[p]}
    (hδ : δ ∈ closure (ιₚ '' (quadInt P.d : Set ℂ))) :
    PowerSeries.rescale δ (taylorVia ιₚ P.cmCurve.translatedY) ∈ P.cmCurve.integralSeriesRing := by
  refine P.cmCurve.isSeriesGenerator_translatedY.isClosed.closure_subset
    (map_mem_closure (f := fun a : ℂ_[p] ↦ PowerSeries.rescale a (taylorVia ιₚ P.cmCurve.translatedY))
      (continuous_rescale _) hδ ?_)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (P.cmCurve.mul_mem_of_quadInt ha)
  exact P.cmCurve.rescale_translatedY_mem_integralSeriesRing hN

private lemma not_dvd_sq_add_d_of_chiK_eq_neg_one (P : Parameters ℚ) {p : ℕ}
    [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hp_d : p ≠ P.d) (hp_inert : chiK P.d p = -1) (r : ℤ) :
    ¬(p : ℤ) ∣ r ^ 2 + P.d := by
  intro hdvd
  have h0 : ((r ^ 2 + P.d : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
  have hsq : (r : ZMod p) ^ 2 = -(P.d : ZMod p) := by
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow two_ne_zero] at hsq
    have hd0 : (P.d : ZMod p) = 0 := neg_eq_zero.1 hsq.symm
    have hd_dvd : p ∣ P.d := (ZMod.natCast_eq_zero_iff P.d p).1 hd0
    have hd_prime : Nat.Prime P.d := Fact.out
    exact hp_d ((hd_prime.eq_one_or_self_of_dvd p hd_dvd).resolve_left hp.out.ne_one)
  have hchi := New.QuadField.chiK_eq_pow_of_sq_eq_neg (d := P.d) (p := p) (R := ZMod p) (by omega) hsq
  rw [ZMod.pow_card_sub_one_eq_one hr_ne, hp_inert] at hchi
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have h1 : (-1 : ZMod p) = 1 := by simpa using hchi
    calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [h1]
      _ = 0 := add_neg_cancel 1
  have h2_dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h2
  have := Nat.le_of_dvd (by omega) h2_dvd
  omega

private lemma int_dvd_of_norm_le_p {p : ℕ} [hp : Fact p.Prime] {z : ℤ}
    (hz : ‖(z : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖) : (p : ℤ) ∣ z := by
  by_contra hndvd
  have hcop : Nat.Coprime p z.natAbs :=
    hp.out.coprime_iff_not_dvd.2 (fun h ↦ hndvd (Int.natCast_dvd.2 h))
  have h1 : ‖(z : ℂ_[p])‖ = 1 := by
    have ha : ‖(z : ℂ_[p])‖ = ‖(z.natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq z with h | h
      · exact (congrArg (fun t : ℤ ↦ ‖(t : ℂ_[p])‖) h).trans (by simp)
      · exact (congrArg (fun t : ℤ ↦ ‖(t : ℂ_[p])‖) h).trans (by simp)
    rw [ha]
    exact hcop.norm_natCast_eq_one ℂ_[p]
  have hlt : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one
  linarith

private lemma mem_closure_quadInt_of_F_norm_le_one (P : Parameters ℚ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp3 : 3 ≤ p) (hp_d : p ≠ P.d) (hp_inert : chiK P.d p = -1)
    {x : P.F} (hx : ‖ιₚ (x : ℂ)‖ ≤ 1) :
    ιₚ (x : ℂ) ∈ closure (ιₚ '' (quadInt P.d : Set ℂ)) := by
  -- Express `x ∈ P.F` as `q₁ + q₂ * (I * √d)` with `q₁, q₂ ∈ ℚ`.
  have h_rF_coe : (P.rF : ℂ) = Complex.I * Real.sqrt P.d := by
    have h1 := P.phi_algebraMap_F_rat (s := 0) (Classical.arbitrary (P.Φ 0)) P.rF
    change Φ _ (P.rE 0) = (P.rF : ℂ) at h1
    rw [← h1, P.phi_rE_rat]
  have h_decomp : ∃ q₁ q₂ : ℚ, (x : ℂ) = (q₁ : ℂ) + (q₂ : ℂ) * (Complex.I * Real.sqrt P.d) := by
    have h_top : Algebra.adjoin ℚ ({P.rF} : Set P.F) = ⊤ := by
      convert P.adjoin_rF_eq_top <;> exact Subsingleton.elim _ _
    have hx_mem : x ∈ Algebra.adjoin ℚ ({P.rF} : Set P.F) := h_top.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx_mem
    · rintro _ rfl
      exact ⟨0, 1, by simp [h_rF_coe]⟩
    · intro q
      exact ⟨q, 0, by simp⟩
    · rintro y z _ _ ⟨a₁, a₂, hy⟩ ⟨b₁, b₂, hz⟩
      refine ⟨a₁ + b₁, a₂ + b₂, ?_⟩
      change (y : ℂ) + (z : ℂ) = _
      rw [hy, hz]; push_cast; ring
    · rintro y z _ _ ⟨a₁, a₂, hy⟩ ⟨b₁, b₂, hz⟩
      refine ⟨a₁ * b₁ - a₂ * b₂ * P.d, a₁ * b₂ + a₂ * b₁, ?_⟩
      change (y : ℂ) * (z : ℂ) = _
      rw [hy, hz]
      have hsq : (Complex.I * Real.sqrt P.d) ^ 2 = -(P.d : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          neg_one_mul]
        norm_cast
      push_cast
      linear_combination (a₂ : ℂ) * (b₂ : ℂ) * hsq
  obtain ⟨q₁, q₂, hq_eq⟩ := h_decomp
  -- Clear denominators `r = q₁.den * q₂.den` and divide out all powers of `p` using `chiK = -1`.
  have h_clear : ∃ (u₁ u₂ : ℤ) (m : ℕ), ¬p ∣ m ∧
      (x : ℂ) = ((u₁ : ℂ) + (u₂ : ℂ) * (Complex.I * Real.sqrt P.d)) / (m : ℂ) := by
    let r₀ : ℕ := q₁.den * q₂.den
    have hr₀_pos : 0 < r₀ := Nat.mul_pos q₁.pos q₂.pos
    let k₀ : ℕ := r₀.factorization p
    let m₀ : ℕ := r₀ / p ^ k₀
    have hm₀ : r₀ = p ^ k₀ * m₀ := (Nat.ordProj_mul_ordCompl_eq_self r₀ p).symm
    have hm₀_ndvd : ¬p ∣ m₀ := Nat.not_dvd_ordCompl hp.out hr₀_pos.ne'
    have hx_init : (x : ℂ) =
        (((q₁.num * (q₂.den : ℤ) : ℤ) : ℂ) + ((q₂.num * (q₁.den : ℤ) : ℤ) : ℂ) * (Complex.I * Real.sqrt P.d)) /
          ((p ^ k₀ * m₀ : ℕ) : ℂ) := by
      rw [hq_eq, ← hm₀]
      have h1 : (q₁ : ℂ) = (q₁.num : ℂ) / (q₁.den : ℂ) := by
        have := Rat.num_div_den q₁
        exact_mod_cast this.symm
      have h2 : (q₂ : ℂ) = (q₂.num : ℂ) / (q₂.den : ℂ) := by
        have := Rat.num_div_den q₂
        exact_mod_cast this.symm
      have hd1 : (q₁.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₁.pos.ne'
      have hd2 : (q₂.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₂.pos.ne'
      rw [h1, h2]
      push_cast [r₀]
      field_simp [hd1, hd2]
    suffices ∀ (k : ℕ) (u₁ u₂ : ℤ),
        (x : ℂ) = ((u₁ : ℂ) + (u₂ : ℂ) * (Complex.I * Real.sqrt P.d)) / ((p ^ k * m₀ : ℕ) : ℂ) →
        ∃ (v₁ v₂ : ℤ), (x : ℂ) = ((v₁ : ℂ) + (v₂ : ℂ) * (Complex.I * Real.sqrt P.d)) / (m₀ : ℂ) by
      obtain ⟨v₁, v₂, hv⟩ := this k₀ (q₁.num * q₂.den) (q₂.num * q₁.den) hx_init
      exact ⟨v₁, v₂, m₀, hm₀_ndvd, hv⟩
    intro k
    induction k with
    | zero =>
      intro u₁ u₂ h
      exact ⟨u₁, u₂, by simpa using h⟩
    | succ k ih =>
      intro u₁ u₂ h
      have h_mul : ιₚ (u₁ : ℂ) + ιₚ (u₂ : ℂ) * ιₚ (Complex.I * Real.sqrt P.d) =
          ιₚ (x : ℂ) * (((p ^ (k + 1) * m₀ : ℕ) : ℂ_[p])) := by
        have hm_ne : ((p ^ (k + 1) * m₀ : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero)
            (fun h0 ↦ hm₀_ndvd (h0 ▸ dvd_zero p)))
        have h' : (u₁ : ℂ) + (u₂ : ℂ) * (Complex.I * Real.sqrt P.d) =
            (x : ℂ) * ((p ^ (k + 1) * m₀ : ℕ) : ℂ) := by
          rw [h, div_mul_cancel₀ _ hm_ne]
        simpa [map_add, map_mul, map_natCast] using congrArg ιₚ h'
      have h_norm_le : ‖(u₁ : ℂ_[p]) + (u₂ : ℂ_[p]) * ιₚ (Complex.I * Real.sqrt P.d)‖ ≤ ‖(p : ℂ_[p])‖ := by
        have h1 : (u₁ : ℂ_[p]) + (u₂ : ℂ_[p]) * ιₚ (Complex.I * Real.sqrt P.d) =
            ιₚ (x : ℂ) * ((p : ℂ_[p]) * ((p ^ k * m₀ : ℕ) : ℂ_[p])) := by
          simpa [pow_succ', mul_assoc, map_intCast, Nat.cast_mul, Nat.cast_pow] using h_mul
        rw [h1, norm_mul, norm_mul]
        calc ‖ιₚ (x : ℂ)‖ * (‖(p : ℂ_[p])‖ * ‖((p ^ k * m₀ : ℕ) : ℂ_[p])‖)
            ≤ 1 * (‖(p : ℂ_[p])‖ * 1) := by
              gcongr
              exact ((p ^ k * m₀ : ℕ) : valRingCp p).2
          _ = ‖(p : ℂ_[p])‖ := by ring
      have hsqrt_le : ‖ιₚ (Complex.I * Real.sqrt P.d)‖ ≤ 1 := by
        have hsq : (ιₚ (Complex.I * Real.sqrt P.d)) ^ 2 = -(P.d : ℂ_[p]) := by
          rw [← map_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), neg_one_mul, map_neg,
            show ((P.d : ℝ) : ℂ) = (P.d : ℂ) by norm_cast, map_natCast]
        have h2 : ‖ιₚ (Complex.I * Real.sqrt P.d)‖ ^ 2 ≤ 1 := by
          rw [← norm_pow, hsq, norm_neg]
          exact ((P.d : ℕ) : valRingCp p).2
        nlinarith [norm_nonneg (ιₚ (Complex.I * Real.sqrt P.d))]
      have hp_dvd_u2 : (p : ℤ) ∣ u₂ := by
        by_contra hndvd
        have hcop : IsCoprime u₂ (p : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.2 (by
            rw [Int.gcd_comm]
            have h1 : (p : ℤ).gcd u₂ = Nat.gcd p u₂.natAbs := rfl
            rw [h1]
            exact hp.out.coprime_iff_not_dvd.2 (fun h ↦ hndvd (Int.natCast_dvd.2 h)))
        obtain ⟨t, b, htb⟩ := hcop
        have h_lin : ‖((t * u₁ : ℤ) : ℂ_[p]) + ιₚ (Complex.I * Real.sqrt P.d)‖ ≤ ‖(p : ℂ_[p])‖ := by
          have heq : ((t * u₁ : ℤ) : ℂ_[p]) + ιₚ (Complex.I * Real.sqrt P.d) =
              (t : ℂ_[p]) * ((u₁ : ℂ_[p]) + (u₂ : ℂ_[p]) * ιₚ (Complex.I * Real.sqrt P.d)) +
                (b : ℂ_[p]) * (p : ℂ_[p]) * ιₚ (Complex.I * Real.sqrt P.d) := by
            have htb' : (t : ℂ_[p]) * (u₂ : ℂ_[p]) + (b : ℂ_[p]) * (p : ℂ_[p]) = 1 := by
              exact_mod_cast htb
            push_cast
            linear_combination -htb' * ιₚ (Complex.I * Real.sqrt P.d)
          rw [heq]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (t : valRingCp p).2 |>.trans h_norm_le
          · rw [norm_mul, norm_mul]
            exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsqrt_le |>.trans
              (mul_le_of_le_one_left (norm_nonneg _) (b : valRingCp p).2)
        have h_sq_norm : ‖(((t * u₁) ^ 2 + P.d : ℤ) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
          have hfac : (((t * u₁) ^ 2 + P.d : ℤ) : ℂ_[p]) =
              (((t * u₁ : ℤ) : ℂ_[p]) + ιₚ (Complex.I * Real.sqrt P.d)) *
              (((t * u₁ : ℤ) : ℂ_[p]) - ιₚ (Complex.I * Real.sqrt P.d)) := by
            have hsq : (ιₚ (Complex.I * Real.sqrt P.d)) ^ 2 = -(P.d : ℂ_[p]) := by
              rw [← map_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
                Real.sq_sqrt (Nat.cast_nonneg _), neg_one_mul, map_neg,
                show ((P.d : ℝ) : ℂ) = (P.d : ℂ) by norm_cast, map_natCast]
            push_cast
            linear_combination hsq
          rw [hfac, norm_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans h_lin
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
          rw [norm_neg]
          exact max_le ((t * u₁ : ℤ) : valRingCp p).2 hsqrt_le
        exact not_dvd_sq_add_d_of_chiK_eq_neg_one P hp3 hp_d hp_inert (t * u₁)
          (int_dvd_of_norm_le_p h_sq_norm)
      have hp_dvd_u1 : (p : ℤ) ∣ u₁ := by
        obtain ⟨v₂, rfl⟩ := hp_dvd_u2
        have hu1_le : ‖(u₁ : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
          have heq : (u₁ : ℂ_[p]) = ((u₁ : ℂ_[p]) + ((p * v₂ : ℤ) : ℂ_[p]) * ιₚ (Complex.I * Real.sqrt P.d)) -
              (p : ℂ_[p]) * ((v₂ : ℂ_[p]) * ιₚ (Complex.I * Real.sqrt P.d)) := by
            push_cast; ring
          rw [heq, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_norm_le ?_)
          rw [norm_neg, norm_mul, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            ((mul_le_of_le_one_left (norm_nonneg _) (v₂ : valRingCp p).2).trans hsqrt_le)
        exact int_dvd_of_norm_le_p hu1_le
      obtain ⟨v₁, rfl⟩ := hp_dvd_u1
      obtain ⟨v₂, rfl⟩ := hp_dvd_u2
      refine ih v₁ v₂ ?_
      rw [h]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
      push_cast [pow_succ']
      field_simp [hpC]
  obtain ⟨u₁, u₂, m, hm_ndvd, hx_eq⟩ := h_clear
  -- `(m : ℂ_[p])⁻¹` lies in `closure (Set.range (Nat.cast : ℕ → ℂ_[p]))`.
  have hm_inv_mem : ((m : ℂ_[p]))⁻¹ ∈ closure (ιₚ '' (quadInt P.d : Set ℂ)) := by
    have hm_ne : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (fun h0 ↦ hm_ndvd (h0 ▸ dvd_zero p))
    have hmp : ‖(m : ℂ_[p]) ^ (p - 1) - 1‖ < 1 := by
      have hm_zmod : (m : ZMod p) ≠ 0 := fun h0 ↦ hm_ndvd ((ZMod.natCast_eq_zero_iff m p).1 h0)
      have h1 : ((m ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.pow_card_sub_one_eq_one hm_zmod, sub_self]
      have hdvd : (p : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
      obtain ⟨c, hc⟩ := hdvd
      have heq : (m : ℂ_[p]) ^ (p - 1) - 1 = (p : ℂ_[p]) * (c : ℂ_[p]) := by
        exact_mod_cast hc
      rw [heq, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (c : valRingCp p).2).trans_lt norm_p_lt_one
    have hlim1 : Tendsto (fun i : ℕ ↦ ((m : ℂ_[p]) ^ (p - 1)) ^ p ^ i) atTop (𝓝 1) := by
      have h := tendsto_pow_prime_pow_sub (p := p) (u := (m : ℂ_[p]) ^ (p - 1)) (v := 1)
        ((m ^ (p - 1) : valRingCp p).2) (by simp) hmp
      simpa [sub_zero] using h.add_const (1 : ℂ_[p])
    have hlim_inv : Tendsto (fun i : ℕ ↦ (m : ℂ_[p]) ^ ((p - 1) * p ^ i - 1)) atTop (𝓝 ((m : ℂ_[p])⁻¹)) := by
      have hmul : Tendsto (fun i : ℕ ↦ (m : ℂ_[p])⁻¹ * (((m : ℂ_[p]) ^ (p - 1)) ^ p ^ i)) atTop
          (𝓝 ((m : ℂ_[p])⁻¹ * 1)) := tendsto_const_nhds.mul hlim1
      rw [mul_one] at hmul
      refine hmul.congr fun i ↦ ?_
      have hpos : 1 ≤ (p - 1) * p ^ i := Nat.mul_pos (by omega) (pow_pos hp.out.pos _)
      rw [← pow_mul]
      calc (m : ℂ_[p])⁻¹ * (m : ℂ_[p]) ^ ((p - 1) * p ^ i)
          = (m : ℂ_[p])⁻¹ * ((m : ℂ_[p]) * (m : ℂ_[p]) ^ ((p - 1) * p ^ i - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
        _ = (m : ℂ_[p]) ^ ((p - 1) * p ^ i - 1) := by rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    refine mem_closure_iff_seq_limit.2 ⟨fun i ↦ (m : ℂ_[p]) ^ ((p - 1) * p ^ i - 1), fun i ↦ ?_, hlim_inv⟩
    refine ⟨((m ^ ((p - 1) * p ^ i - 1) : ℕ) : ℂ), natCast_mem _ _, by simp⟩
  have hnum_mem : ιₚ ((u₁ : ℂ) + (u₂ : ℂ) * (Complex.I * Real.sqrt P.d)) ∈
      closure (ιₚ '' (quadInt P.d : Set ℂ)) := by
    refine subset_closure ⟨(u₁ : ℂ) + (u₂ : ℂ) * (Complex.I * Real.sqrt P.d), ?_, rfl⟩
    exact add_mem (intCast_mem _ u₁) (mul_mem (intCast_mem _ u₂) (I_mul_sqrt_mem_quadInt P.d))
  have hx_cp : ιₚ (x : ℂ) = ιₚ ((u₁ : ℂ) + (u₂ : ℂ) * (Complex.I * Real.sqrt P.d)) * ((m : ℂ_[p]))⁻¹ := by
    rw [hx_eq, map_div₀, map_natCast, div_eq_mul_inv]
  rw [hx_cp]
  let S : Subring ℂ_[p] := (quadInt P.d).map ιₚ
  exact S.topologicalClosure.mul_mem hnum_mem hm_inv_mem

/-- Any finite `closure (ιₚ '' quadInt P.d)`-linear combination of linear forms `μ i` pulls
`translatedY` back into `P.cmCurve.multiSeriesRing μ`. -/
private lemma translatedY_subst_linearComb_mem_multiSeriesRing (P : Parameters ℚ) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {I X : Type} [Fintype I] [Fintype X]
    (μ : I → X → ℂ_[p]) (s : Finset I) (c : I → ℂ_[p])
    (hc : ∀ i ∈ s, c i ∈ closure (ιₚ '' (quadInt P.d : Set ℂ))) :
    (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (∑ i ∈ s, c i • μ i)) ∈
      P.cmCurve.multiSeriesRing μ := by
  classical
  have hadd_mem {f g : X → ℂ_[p]}
      (hf : (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries f) ∈ P.cmCurve.multiSeriesRing μ)
      (hg : (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries g) ∈ P.cmCurve.multiSeriesRing μ) :
      (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (f + g)) ∈ P.cmCurve.multiSeriesRing μ := by
    obtain ⟨G_add, hG_add⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 P.cmCurve.translatedY_add_mem_multiSeriesRing
    obtain ⟨G_f, hG_f⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 hf
    obtain ⟨G_g, hG_g⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 hg
    have hGf0 : constantCoeff G_f = 0 := by
      have h1 := congrArg constantCoeff hG_f
      rw [CMLattice.constantCoeff_translatedY_subst_linearSeries,
        P.cmCurve.constantCoeff_subst_translatedY_subst, MvPowerSeries.constantCoeff_map] at h1
      exact Subtype.ext h1
    have hGg0 : constantCoeff G_g = 0 := by
      have h1 := congrArg constantCoeff hG_g
      rw [CMLattice.constantCoeff_translatedY_subst_linearSeries,
        P.cmCurve.constantCoeff_subst_translatedY_subst, MvPowerSeries.constantCoeff_map] at h1
      exact Subtype.ext h1
    let pair_val : Fin 2 → MvPowerSeries I (valRingCp p) := ![G_f, G_g]
    have hpair0 : ∀ i : Fin 2, constantCoeff (pair_val i) = 0 := fun i ↦ by
      fin_cases i <;> assumption
    refine P.cmCurve.mem_multiSeriesRing_iff.2 ⟨G_add.subst pair_val, ?_⟩
    let Lpair : Fin 2 → MvPowerSeries X ℂ_[p] := ![linearSeries f, linearSeries g]
    have hLpair : HasSubst Lpair := hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i <;> exact constantCoeff_linearSeries _
    have h1 := congrArg (fun F : MvPowerSeries (Fin 2) ℂ_[p] ↦ F.subst Lpair) hG_add
    have h_lhs : ((taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (1 : Fin 2 → ℂ_[p]))).subst Lpair =
        (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (f + g)) := by
      rw [PowerSeries.subst_def, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const hLpair]
      congr 1; funext _
      change MvPowerSeries.subst Lpair (linearSeries (1 : Fin 2 → ℂ_[p])) = linearSeries (f + g)
      simp only [linearSeries, Fin.sum_univ_two, Pi.one_apply, one_smul, Pi.add_apply, add_smul,
        Finset.sum_add_distrib]
      rw [MvPowerSeries.subst_add hLpair, MvPowerSeries.subst_X hLpair,
        MvPowerSeries.subst_X hLpair]
      rfl
    have h_rhs : ((seriesToCp G_add).subst (fun i : Fin 2 ↦
          (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (!![(1 : ℂ_[p]), 0; 0, 1] i)))).subst Lpair =
        (seriesToCp (G_add.subst pair_val)).subst
          (fun i : I ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ i))) := by
      rw [MvPowerSeries.subst_comp_subst_apply
        (P.cmCurve.hasSubst_translatedY_subst (!![(1 : ℂ_[p]), 0; 0, 1])) hLpair]
      have hmap_sub : seriesToCp (G_add.subst pair_val) =
          (seriesToCp G_add).subst (fun i ↦ seriesToCp (pair_val i)) :=
        MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hpair0) G_add
      rw [hmap_sub, MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun i ↦ by rw [MvPowerSeries.constantCoeff_map, hpair0 i]; rfl)
        (P.cmCurve.hasSubst_translatedY_subst μ)]
      congr 1; funext i
      fin_cases i
      · change ((taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (![1, 0] : Fin 2 → ℂ_[p]))).subst Lpair =
            (seriesToCp G_f).subst (fun j ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ j)))
        rw [hG_f, PowerSeries.subst_def, PowerSeries.subst_def,
          MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const hLpair]
        congr 1; funext _
        change MvPowerSeries.subst Lpair (linearSeries (![1, 0] : Fin 2 → ℂ_[p])) = linearSeries f
        simp only [linearSeries, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_smul, zero_smul, add_zero]
        rw [MvPowerSeries.subst_X hLpair]
        rfl
      · change ((taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (![0, 1] : Fin 2 → ℂ_[p]))).subst Lpair =
            (seriesToCp G_g).subst (fun j ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ j)))
        rw [hG_g, PowerSeries.subst_def, PowerSeries.subst_def,
          MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const hLpair]
        congr 1; funext _
        change MvPowerSeries.subst Lpair (linearSeries (![0, 1] : Fin 2 → ℂ_[p])) = linearSeries g
        simp only [linearSeries, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_smul, zero_smul, zero_add]
        rw [MvPowerSeries.subst_X hLpair]
        rfl
    exact h_rhs.symm.trans (h1.trans h_lhs)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show linearSeries (0 : X → ℂ_[p]) = 0 by simp [linearSeries],
      PowerSeries.subst_zero_of_constantCoeff_zero P.cmCurve.isSeriesGenerator_translatedY.constantCoeff_eq_zero]
    exact zero_mem _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine hadd_mem ?_ (ih fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
    have h_resc : PowerSeries.rescale (c i) (taylorVia ιₚ P.cmCurve.translatedY) ∈
        P.cmCurve.integralSeriesRing :=
      rescale_translatedY_mem_of_mem_closure_quadInt P (hc i (Finset.mem_insert_self i s))
    have h_mem := P.cmCurve.subst_mem_multiSeriesRing μ h_resc i
    have h_eq : (PowerSeries.rescale (c i) (taylorVia ιₚ P.cmCurve.translatedY)).subst (linearSeries (μ i)) =
        (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (c i • μ i)) := by
      rw [subst_rescale_eq_subst_smul (linearSeries (μ i)) (hasSubst_linearSeries _)]
      congr 1
      ext d; simp [linearSeries, Finset.smul_sum, smul_smul]
    rwa [← h_eq]

/-- Basis decomposition over `P.F` with `p`-integral coordinates for any element of `P.E s`
that has `p`-adic norm `≤ 1` at all embeddings `Φ σ`. -/
private lemma exists_F_coords_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (x : P.E s) (hx : ∀ σ : P.Φ s, ‖ιₚ (Φ σ x)‖ ≤ 1) :
    ∃ c : P.Φ s → P.F,
      (∀ τ', ιₚ ((c τ' : P.F) : ℂ) ∈ closure (ιₚ '' (quadInt P.d : Set ℂ))) ∧
      ∀ σ : P.Φ s, ιₚ (Φ σ x) =
        ∑ τ' : P.Φ s, ιₚ ((c τ' : P.F) : ℂ) *
          ιₚ (conj (Φ σ (P.ζ s)) ^ (Fintype.equivFin (P.Φ s) τ').val) := by
  have hp3 : 3 ≤ p := three_le_of_not_dvd_q₁ P hp_q1
  have hp_inert : chiK P.d p = -1 := chiK_eq_neg_one_of_not_splits_ne_d P hp_ns hp_d
  let e : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  let b : P.Φ s → P.E s := fun τ' ↦ (P.ζ s ^ (P.q₁ s - 1)) ^ (e τ').val
  let B_C : Matrix (P.Φ s) (P.Φ s) ℂ :=
    Matrix.of fun τ' σ ↦ conj (Φ σ (P.ζ s)) ^ (e τ').val
  have hB_phi (τ' σ : P.Φ s) : Φ σ (b τ') = B_C τ' σ := by
    simp only [b, B_C, Matrix.of_apply, map_pow]
    rw [← map_pow, phi_zeta_pow_pred_eq_conj]
  -- Relate `B_C` to `J` in `det_linearPart_ratCoordSeries_spec`.
  let J : Matrix (P.Φ s) (P.Φ s) ℂ := Matrix.of fun τ σ : P.Φ s ↦
    MvPowerSeries.coeff (Finsupp.single σ 1) (P.ratCoordSeries s τ)
  have hcoeff1_y : PowerSeries.coeff 1 (taylorAtZero P.cmCurve.translatedY) = 1 := by
    have h1 := P.cmCurve.isSeriesGenerator_translatedY (p := p).coeff_one
    exact ιₚ.injective (by
      rw [map_one]
      exact h1)
  have hJ_eq : J = P.periodFactor s • B_C := by
    ext τ σ
    simp only [J, B_C, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ratCoordSeries, e]
    have hcs : coeff (Finsupp.single σ 1)
        ((taylorAtZero P.cmCurve.translatedY).subst
          (linearSeries fun σ' : P.Φ s ↦ P.periodFactor s * conj (Φ σ' (P.ζ s ^ (e τ).val)))) =
        constantCoeff (pderiv σ ((taylorAtZero P.cmCurve.translatedY).subst
          (linearSeries fun σ' : P.Φ s ↦ P.periodFactor s * conj (Φ σ' (P.ζ s ^ (e τ).val))))) := by
      simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
    rw [hcs, pderiv_subst_linearSeries, smul_eq_C_mul, map_mul, constantCoeff_C,
      constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_linearSeries _)]
    have hc0 : PowerSeries.constantCoeff (PowerSeries.derivative (taylorAtZero P.cmCurve.translatedY)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
      rw [zero_add, Nat.cast_zero, zero_add, mul_one, hcoeff1_y]
    change P.periodFactor s * conj (Φ σ (P.ζ s ^ (e τ).val)) *
      PowerSeries.constantCoeff (PowerSeries.derivative (taylorAtZero P.cmCurve.translatedY)) = _
    rw [hc0, mul_one, map_pow, map_pow]
  have hdet_J : J.det ≠ 0 ∧ ∀ {p' : ℕ} [Fact p'.Prime] [PadicPlace p'], ¬ p' ∣ P.q₁ s → ‖ιₚ J.det‖ = 1 :=
    P.det_linearPart_ratCoordSeries_spec s
  have hpf_norm : ‖ιₚ (P.periodFactor s)‖ = 1 := P.norm_iota_periodFactor_eq_one s hp_q1
  have hB_det_ne : B_C.det ≠ 0 := by
    intro h0
    apply hdet_J.1
    rw [hJ_eq, Matrix.det_smul, h0, mul_zero]
  have hB_det_norm : ‖ιₚ B_C.det‖ = 1 := by
    have h1 : ‖ιₚ J.det‖ = 1 := hdet_J.2 hp_q1
    rw [hJ_eq, Matrix.det_smul, map_mul, map_pow, norm_mul, norm_pow, hpf_norm, one_pow, one_mul] at h1
    exact h1
  -- Show `b` is a `P.F`-basis of `P.E s`.
  have h_finrank : Module.finrank P.F (P.E s) = Fintype.card (P.Φ s) := by
    have h1 : Module.finrank ℚ P.F * Module.finrank P.F (P.E s) = Module.finrank ℚ (P.E s) :=
      Module.finrank_mul_finrank ℚ P.F (P.E s)
    have h2 : Module.finrank ℚ (P.E s) = 2 * Fintype.card (P.Φ s) :=
      New.finrank_eq_two_mul_card_infinitePlace (P.E s)
    rw [P.finrank_rat_F, h2] at h1
    omega
  have h_li : LinearIndependent P.F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : Matrix.vecMul (fun τ' ↦ ((g τ' : P.F) : ℂ)) B_C = 0 := by
      ext σ
      have h1 := congrArg (Φ σ) hg
      rw [map_sum, map_zero] at h1
      simpa only [Matrix.vecMul, dotProduct, Algebra.smul_def, map_mul, P.phi_algebraMap_F_rat,
        hB_phi, Pi.zero_apply] using h1
    have h0 : (fun τ' ↦ ((g τ' : P.F) : ℂ)) = 0 := by
      have h := congrArg (fun w ↦ Matrix.vecMul w B_C⁻¹) hvec
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB_det_ne),
        Matrix.vecMul_one, Matrix.zero_vecMul] at h
      exact h
    intro τ'
    exact Subtype.ext (congrFun h0 τ')
  let bas : Module.Basis (P.Φ s) P.F (P.E s) :=
    basisOfLinearIndependentOfCardEqFinrank h_li h_finrank.symm
  let c : P.Φ s → P.F := fun τ' ↦ bas.repr x τ'
  have hx_sum : x = ∑ τ' : P.Φ s, algebraMap P.F (P.E s) (c τ') * b τ' := by
    have h1 := (bas.sum_repr x).symm
    simpa only [c, bas, coe_basisOfLinearIndependentOfCardEqFinrank, Algebra.smul_def] using h1
  have hx_phi (σ : P.Φ s) : ιₚ (Φ σ x) =
      ∑ τ' : P.Φ s, ιₚ ((c τ' : P.F) : ℂ) * ιₚ (B_C τ' σ) := by
    have h1 := congrArg (fun z ↦ ιₚ (Φ σ z)) hx_sum
    simpa only [map_sum, map_mul, P.phi_algebraMap_F_rat, hB_phi] using h1
  refine ⟨c, fun τ' ↦ ?_, hx_phi⟩
  -- Bound `‖ιₚ (c τ')‖ ≤ 1` by Cramer's rule / `B_val⁻¹`.
  have hB_le (τ' σ : P.Φ s) : ‖ιₚ (B_C τ' σ)‖ ≤ 1 := by
    have hroot : (ιₚ (B_C τ' σ)) ^ P.q₁ s = 1 := by
      have h1 : (B_C τ' σ) ^ P.q₁ s = 1 := by
        simp only [B_C, Matrix.of_apply]
        calc (conj (Φ σ (P.ζ s)) ^ (e τ').val) ^ P.q₁ s
            = (conj (Φ σ (P.ζ s)) ^ P.q₁ s) ^ (e τ').val := pow_right_comm _ _ _
          _ = (conj (Φ σ (P.ζ s ^ P.q₁ s))) ^ (e τ').val := by congr 1; rw [← map_pow, ← map_pow]
          _ = 1 := by rw [(P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one, map_one, one_pow]
      rw [← map_pow, h1, map_one]
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨P.q₁ s, NeZero.pos _, hroot⟩).norm_eq_one.le
  let B_val : Matrix (P.Φ s) (P.Φ s) (valRingCp p) := Matrix.of fun τ' σ ↦ ⟨ιₚ (B_C τ' σ), hB_le τ' σ⟩
  have hB_val_det : IsUnit B_val.det := by
    rw [isUnit_integer_iff_norm_eq_one]
    have hmap : ((B_val.det : valRingCp p) : ℂ_[p]) = ιₚ B_C.det := by
      change (valRingCp p).subtype B_val.det = ιₚ B_C.det
      rw [RingHom.map_det, RingHom.map_det]
      rfl
    rw [hmap, hB_det_norm]
  have hc_norm : ‖ιₚ ((c τ' : P.F) : ℂ)‖ ≤ 1 := by
    let B_inv : Matrix (P.Φ s) (P.Φ s) (valRingCp p) := B_val⁻¹
    have hmul_inv : B_val * B_inv = 1 := Matrix.mul_nonsing_inv B_val hB_val_det
    have hvec_eq : ιₚ ((c τ' : P.F) : ℂ) =
        ∑ σ : P.Φ s, ιₚ (Φ σ x) * ((B_inv σ τ' : valRingCp p) : ℂ_[p]) := by
      simp_rw [hx_phi, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hdelta (τ'' : P.Φ s) :
          ∑ σ : P.Φ s, ιₚ (B_C τ'' σ) * ((B_inv σ τ' : valRingCp p) : ℂ_[p]) =
            if τ'' = τ' then 1 else 0 := by
        have h1 := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ ((M τ'' τ' : valRingCp p) : ℂ_[p])) hmul_inv
        simpa [Matrix.mul_apply, Matrix.one_apply, B_val, map_sum, map_mul, apply_ite] using h1
      calc ιₚ ((c τ' : P.F) : ℂ)
          = ∑ τ'' : P.Φ s, ιₚ ((c τ'' : P.F) : ℂ) * (if τ'' = τ' then 1 else 0) := by simp
        _ = ∑ τ'' : P.Φ s, ∑ σ : P.Φ s, ιₚ ((c τ'' : P.F) : ℂ) * ιₚ (B_C τ'' σ) *
              ((B_inv σ τ' : valRingCp p) : ℂ_[p]) := by
            refine Finset.sum_congr rfl fun τ'' _ ↦ ?_
            rw [← hdelta τ'', Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hvec_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ ↦ ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx σ)).trans (B_inv σ τ').2
  exact mem_closure_quadInt_of_F_norm_le_one P hp3 hp_d hp_inert hc_norm

private lemma rescale_C_ring {σ R : Type} [CommRing R] (a : σ → R) (r : R) :
    MvPowerSeries.rescale a (MvPowerSeries.C r) = MvPowerSeries.C r := by
  apply MvPowerSeries.ext; intro d
  by_cases hd : d = 0 <;> simp [coeff_rescale, coeff_C, hd]

private lemma rescale_smul_ring' {σ R : Type} [CommRing R] (a : σ → R) (r : R) (f : MvPowerSeries σ R) :
    MvPowerSeries.rescale a (r • f) = r • MvPowerSeries.rescale a f := by
  rw [smul_eq_C_mul, map_mul, rescale_C_ring, ← smul_eq_C_mul]

private lemma constantCoeff_ps_subst_linearSeries {R X : Type} [CommRing R] [Fintype X]
    (f : PowerSeries R) (c : X → R) :
    MvPowerSeries.constantCoeff (PowerSeries.subst (linearSeries c) f) = PowerSeries.constantCoeff f := by
  have hsub : MvPowerSeries.constantCoeff
      (PowerSeries.subst (linearSeries c) (f - PowerSeries.C (PowerSeries.constantCoeff f))) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries c) _ (by simp)
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_sub,
    PowerSeries.C_eq_algebraMap, AlgHom.commutes, sub_eq_zero] at hsub
  simp only [PowerSeries.coe_substAlgHom] at hsub
  exact hsub

private lemma rescale_ps_subst_linearSeries {R X : Type} [CommRing R] [Fintype X]
    (a c : X → R) (f : PowerSeries R) :
    MvPowerSeries.rescale a (PowerSeries.subst (linearSeries c) f) =
      PowerSeries.subst (linearSeries (fun σ ↦ a σ * c σ)) f := by
  have hlin : MvPowerSeries.rescale a (linearSeries c) = linearSeries (fun σ ↦ a σ * c σ) := by
    apply MvPowerSeries.ext; intro d
    by_cases hd : ∃ σ, d = Finsupp.single σ 1
    · obtain ⟨σ, rfl⟩ := hd
      simp only [coeff_rescale, linearSeries, map_sum, coeff_smul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finsupp.prod_single_index (h := fun s m ↦ a s ^ m) (pow_zero _), pow_one]
      by_cases hx : x = σ
      · subst hx; simp [coeff_X]
      · have hne : Finsupp.single σ 1 ≠ Finsupp.single x 1 := fun h ↦
          hx ((Finsupp.single_left_inj one_ne_zero).mp h).symm
        simp [coeff_X, hne]
    · simp only [linearSeries, coeff_rescale, map_sum, coeff_smul, coeff_X]
      have hne (x : X) : d ≠ Finsupp.single x 1 := fun h ↦ hd ⟨x, h⟩
      simp [hne]
  have hpow0 : ∀ (g : MvPowerSeries X R), MvPowerSeries.constantCoeff g = 0 →
      ∀ (m : ℕ) (b : X →₀ ℕ), b.degree < m → MvPowerSeries.coeff b (g ^ m) = 0 := by
    intro g hg m
    induction m with
    | zero => intro b hb; omega
    | succ m ihm =>
      intro b hb
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hydeg : y.1.degree + y.2.degree = b.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
      by_cases hy2 : y.2 = 0
      · rw [hy2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
      · obtain ⟨i, hi⟩ : ∃ i, y.2 i ≠ 0 := by by_contra! h; exact hy2 (Finsupp.ext h)
        have hle : y.2 i ≤ y.2.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
        rw [ihm y.1 (by omega), zero_mul]
  apply MvPowerSeries.ext; intro d
  rw [MvPowerSeries.coeff_rescale, PowerSeries.coeff_subst (hasSubst_linearSeries _),
    PowerSeries.coeff_subst (hasSubst_linearSeries _)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1)) (fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hn
        dsimp only; rw [hpow0 _ (constantCoeff_linearSeries _) n d (by omega), smul_zero]),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1)) (fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; apply hn
        dsimp only; rw [hpow0 _ (constantCoeff_linearSeries _) n d (by omega), smul_zero]),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm, ← MvPowerSeries.coeff_rescale, map_pow, hlin]

open scoped Classical in
/-- Scaled `1`-dimensional formal parameter at an inert prime `p`, retaining both its exact
`p`-multiplication functional equation and its mod-`p` Frobenius expansion. -/
private lemma exists_scaled_formalParam_inert (P : Parameters ℚ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hp_d : p ≠ P.d) (hp_inert : chiK P.d p = -1) :
    ∃ (ϖ₀ : ℂ_[p]) (Y₁ E₁ : PowerSeries (valRingCp p)),
      ‖ϖ₀‖ = (p : ℝ) ^ (-varpiValuation P.d p) ∧
      PowerSeries.rescale ϖ₀ P.cmCurve.formalParam = ϖ₀ • seriesToCp Y₁ ∧
      PowerSeries.constantCoeff Y₁ = 0 ∧
      PowerSeries.coeff 1 Y₁ = 1 ∧
      PowerSeries.X ^ 2 ∣ E₁ ∧
      PowerSeries.rescale (p : ℂ_[p]) (seriesToCp Y₁) =
        (p : ℂ_[p]) • PowerSeries.subst (seriesToCp Y₁)
          (seriesToCp (PowerSeries.X - PowerSeries.X ^ p ^ 2 + PowerSeries.C (p : valRingCp p) * E₁)) ∧
      ∀ n : ℕ, (p : valRingCp p) ∣
        PowerSeries.coeff n Y₁ - if ∃ k : ℕ, n = (p ^ 2) ^ k then 1 else 0 := by
  have hT₀ := P.cmCurve.constantCoeff_formalParam (p := p)
  have hq_eq : primeNorm P.d p = p ^ 2 := by rw [primeNorm, ite_eq_left hp_inert]
  have hpi_eq : piPrime P.d p = (p : ℂ) := by rw [piPrime, ite_eq_right hp_d]
  have hpiInt_eq : (piPrimeInt P.d (p := p) : valRingCp p) = (p : valRingCp p) := by
    apply Subtype.ext
    change ((piPrimeInt P.d : valRingCp p) : ℂ_[p]) = (p : ℂ_[p])
    rw [coe_piPrimeInt, hpi_eq, map_natCast]
  have hq : 1 + (primeNorm P.d p - 1) = primeNorm P.d p :=
    Nat.add_sub_cancel' (one_lt_primeNorm P.d p).le
  obtain ⟨g, hg, h_degree, hg₁, b₁, hb₁⟩ := P.cmCurve.exists_rescale_piPrime_formalParam_eq (p := p)
  set π : valRingCp p := piPrimeInt P.d
  have hπ : (π : ℂ_[p]) = ιₚ (piPrime P.d p) := coe_piPrimeInt P.d
  have hπ₀ : π ≠ 0 := by simp [← ZeroMemClass.coe_eq_zero, hπ, piPrime_ne_zero]
  have hπ_norm : ‖(π : ℂ_[p])‖ < 1 := by simpa only [hπ] using norm_piPrime_lt_one P.d
  obtain ⟨ϖ₀, hϖ₀⟩ : ∃ ϖ₀ : ℂ_[p], ϖ₀ ^ (primeNorm P.d p - 1) = (π * -b₁⁻¹ : valRingCp p) :=
    IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos (primeNorm P.d p - 1))
  have hϖ₀_norm : ‖ϖ₀‖ = (p : ℝ) ^ (-varpiValuation P.d p) :=
    norm_eq_rpow_neg_varpiValuation_of_pow_eq b₁⁻¹.isUnit.neg hϖ₀
  have hϖ₀_ne : ϖ₀ ≠ 0 :=
    norm_pos_iff.1 (hϖ₀_norm.trans_gt (Real.rpow_pos_of_pos (mod_cast NeZero.pos p) _))
  obtain ⟨E₁, hE₁, h_scaled⟩ : ∃ E₁ : PowerSeries (valRingCp p), PowerSeries.X ^ 2 ∣ E₁ ∧
      PowerSeries.rescale ϖ₀ (seriesToCp g) =
        (ϖ₀ * (π : ℂ_[p])) • seriesToCp (PowerSeries.X - PowerSeries.X ^ (1 + (primeNorm P.d p - 1)) +
          PowerSeries.C π * E₁) :=
    exists_rescale_eq_smul_X_sub_X_pow (NeZero.ne _) hπ₀ h_degree hg₁ (by rw [hq, hb₁]) hϖ₀
  rw [hq] at h_scaled
  set Y' : PowerSeries ℂ_[p] := ϖ₀⁻¹ • PowerSeries.rescale ϖ₀ P.cmCurve.formalParam with hY'
  have hY'₀ : PowerSeries.constantCoeff Y' = 0 := by simp [hY', constantCoeff_rescale, hT₀]
  have hY'₁ : PowerSeries.coeff 1 Y' = 1 := by
    simp [hY', PowerSeries.coeff_rescale, P.cmCurve.coeff_one_formalParam, hϖ₀_ne]
  have hTY : PowerSeries.rescale ϖ₀ P.cmCurve.formalParam = ϖ₀ • Y' := (smul_inv_smul₀ hϖ₀_ne _).symm
  have h_eq : PowerSeries.rescale (π : ℂ_[p]) Y' =
      (π : ℂ_[p]) • PowerSeries.subst Y'
        (seriesToCp (PowerSeries.X - PowerSeries.X ^ primeNorm P.d p + PowerSeries.C π * E₁)) := by
    have hY'_subst : PowerSeries.HasSubst Y' := .of_constantCoeff_zero' hY'₀
    calc PowerSeries.rescale (π : ℂ_[p]) Y'
        = ϖ₀⁻¹ • PowerSeries.rescale ϖ₀ (PowerSeries.rescale (π : ℂ_[p]) P.cmCurve.formalParam) := by
          rw [hY', rescale_smul, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, mul_comm]
      _ = ϖ₀⁻¹ • PowerSeries.subst Y' (PowerSeries.rescale ϖ₀ (seriesToCp g)) := by
          rw [subst_rescale_eq_subst_smul Y' hY'_subst, ← hTY, ← rescale_subst hT₀, ← hg, hπ]
      _ = _ := by rw [h_scaled, PowerSeries.subst_smul hY'_subst, mul_smul, inv_smul_smul₀ hϖ₀_ne]
  obtain ⟨Y₁, hY₁, h_dvd⟩ : ∃ Y₁ : PowerSeries (valRingCp p),
      seriesToCp Y₁ = Y' ∧ PowerSeries.C π ∣ Y₁ - Y₁ ^ primeNorm P.d p - PowerSeries.X :=
    exists_seriesToCp_eq_of_rescale_eq hπ₀ hπ_norm (one_lt_primeNorm P.d p) hE₁ hY'₀ hY'₁ h_eq
  have hY₁₀ : PowerSeries.constantCoeff Y₁ = 0 := by
    simpa [← hY₁, constantCoeff_seriesToCp] using hY'₀
  have hY₁₁ : PowerSeries.coeff 1 Y₁ = 1 := by
    apply Subtype.ext
    simpa [← hY₁, coeff_seriesToCp] using hY'₁
  have hcoeff_dvd : ∀ n : ℕ, (p : valRingCp p) ∣
      PowerSeries.coeff n Y₁ - if ∃ k : ℕ, n = (p ^ 2) ^ k then 1 else 0 := by
    have hdvd' := dvd_coeff_sub_of_C_dvd_sub_pow_sub_X not_isUnit_piPrimeInt
      (piPrimeInt_dvd_natCast P.d) (e := 2) (by omega) hY₁₀ (hq_eq ▸ h_dvd)
    intro n
    rw [← hpiInt_eq]
    exact hdvd' n
  refine ⟨ϖ₀, Y₁, E₁, hϖ₀_norm, by rw [hTY, hY₁], hY₁₀, hY₁₁, hE₁, ?_, hcoeff_dvd⟩
  have hπ_coe : (π : ℂ_[p]) = (p : ℂ_[p]) := by rw [hπ, hpi_eq, map_natCast]
  simpa only [hY₁, hπ_coe, hq_eq, hpiInt_eq, Subring.coe_natCast] using h_eq

private lemma ratPredMark_bijective (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    Function.Bijective (ratPredMark P (s := s) (p := p)) := by
  refine (Finite.injective_iff_bijective).mp fun τ₁ τ₂ h ↦ ?_
  have h1 := phi_ratPredMark P hp_ns hp_q1 hp_d τ₁
  have h2 := phi_ratPredMark P hp_ns hp_q1 hp_d τ₂
  rw [h, h2] at h1
  apply (cmFieldWord_markEquiv (P.E s) p).symm.injective
  apply Subtype.ext
  exact h1.symm

/-- The Vandermonde matrix `B_val j σ = ιₚ (conj (Φ σ (ζ)) ^ (e j))` over `valRingCp p`
is invertible with exact Frobenius shift `(B_val j (ratPredMark τ)) ^ p² = B_val j τ`. -/
private lemma ratVandermonde_spec (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    ∃ B_val : Matrix (P.Φ s) (P.Φ s) (valRingCp p),
      IsUnit B_val.det ∧
      (∀ j σ, (B_val j σ : ℂ_[p]) = ιₚ (conj (Φ σ (P.ζ s)) ^ (Fintype.equivFin (P.Φ s) j).val)) ∧
      ∀ j τ, (B_val j (ratPredMark P (p := p) τ)) ^ p ^ 2 = B_val j τ := by
  let e := Fintype.equivFin (P.Φ s)
  have hB_le (j σ : P.Φ s) : ‖ιₚ (conj (Φ σ (P.ζ s)) ^ (e j).val)‖ ≤ 1 := by
    have hroot : (ιₚ (conj (Φ σ (P.ζ s)) ^ (e j).val)) ^ P.q₁ s = 1 := by
      have h1 : (conj (Φ σ (P.ζ s)) ^ (e j).val) ^ P.q₁ s = 1 := by
        rw [pow_right_comm, ← map_pow (starRingEnd ℂ), ← map_pow (Φ σ),
          (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one, map_one, one_pow]
      rw [← map_pow, h1, map_one]
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨P.q₁ s, NeZero.pos _, hroot⟩).norm_eq_one.le
  let B_val : Matrix (P.Φ s) (P.Φ s) (valRingCp p) :=
    Matrix.of fun j σ ↦ ⟨ιₚ (conj (Φ σ (P.ζ s)) ^ (e j).val), hB_le j σ⟩
  let B_C : Matrix (P.Φ s) (P.Φ s) ℂ :=
    Matrix.of fun j σ ↦ conj (Φ σ (P.ζ s)) ^ (e j).val
  let J : Matrix (P.Φ s) (P.Φ s) ℂ := Matrix.of fun τ σ : P.Φ s ↦
    MvPowerSeries.coeff (Finsupp.single σ 1) (P.ratCoordSeries s τ)
  have hcoeff1_y : PowerSeries.coeff 1 (taylorAtZero P.cmCurve.translatedY) = 1 :=
    ιₚ.injective (by rw [map_one]; exact P.cmCurve.isSeriesGenerator_translatedY (p := p).coeff_one)
  have hJ_eq : J = P.periodFactor s • B_C := by
    ext τ σ
    simp only [J, B_C, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ratCoordSeries, e]
    have hcs : coeff (Finsupp.single σ 1)
        ((taylorAtZero P.cmCurve.translatedY).subst
          (linearSeries fun σ' : P.Φ s ↦ P.periodFactor s * conj (Φ σ' (P.ζ s ^ (e τ).val)))) =
        constantCoeff (pderiv σ ((taylorAtZero P.cmCurve.translatedY).subst
          (linearSeries fun σ' : P.Φ s ↦ P.periodFactor s * conj (Φ σ' (P.ζ s ^ (e τ).val))))) := by
      simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
    rw [hcs, pderiv_subst_linearSeries, smul_eq_C_mul, map_mul, constantCoeff_C,
      constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_linearSeries _)]
    have hc0 : PowerSeries.constantCoeff (PowerSeries.derivative (taylorAtZero P.cmCurve.translatedY)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
      rw [zero_add, Nat.cast_zero, zero_add, mul_one, hcoeff1_y]
    change P.periodFactor s * conj (Φ σ (P.ζ s ^ (e τ).val)) *
      PowerSeries.constantCoeff (PowerSeries.derivative (taylorAtZero P.cmCurve.translatedY)) = _
    rw [hc0, mul_one, map_pow, map_pow]
  have hdet_J : ‖ιₚ J.det‖ = 1 := (P.det_linearPart_ratCoordSeries_spec s).2 hp_q1
  have hpf_norm : ‖ιₚ (P.periodFactor s)‖ = 1 := P.norm_iota_periodFactor_eq_one s hp_q1
  have hB_det_norm : ‖ιₚ B_C.det‖ = 1 := by
    rw [hJ_eq, Matrix.det_smul, map_mul, map_pow, norm_mul, norm_pow, hpf_norm, one_pow, one_mul] at hdet_J
    exact hdet_J
  have hB_det : IsUnit B_val.det := by
    rw [isUnit_integer_iff_norm_eq_one]
    have hmap : ((B_val.det : valRingCp p) : ℂ_[p]) = ιₚ B_C.det := by
      change (valRingCp p).subtype B_val.det = ιₚ B_C.det
      rw [RingHom.map_det, RingHom.map_det]; rfl
    rw [hmap, hB_det_norm]
  refine ⟨B_val, hB_det, fun _ _ ↦ rfl, fun j τ ↦ ?_⟩
  apply Subtype.ext
  exact rat_conj_phi_zeta_pow_predMark_pow_sq P hp_ns hp_q1 hp_d (e j).val τ

/-- The `cmSimilitudeTorus` diagonal rescaling preserves `P.cmCurve.multiSeriesRing μ`. -/
private lemma rescale_mem_multiSeriesRing_of_torus (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (B_val : Matrix (P.Φ s) (P.Φ s) (valRingCp p)) (hB_det : IsUnit B_val.det)
    (hB_coe : ∀ j σ, (B_val j σ : ℂ_[p]) = ιₚ (conj (Φ σ (P.ζ s)) ^ (Fintype.equivFin (P.Φ s) j).val))
    (γ : cmSimilitudeTorus (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d))
    {H : MvPowerSeries (P.Φ s) ℂ_[p]}
    (hH : H ∈ P.cmCurve.multiSeriesRing (fun j σ ↦ ιₚ (P.periodFactor s) * (B_val j σ : ℂ_[p]))) :
    rescale (fun σ ↦ (cmTorusWeight (P.E s) p
        (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) σ γ : ℂ_[p])) H ∈
      P.cmCurve.multiSeriesRing (fun j σ ↦ ιₚ (P.periodFactor s) * (B_val j σ : ℂ_[p])) := by
  let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  let μ (j σ : P.Φ s) : ℂ_[p] := ιₚ (P.periodFactor s) * (B_val j σ : ℂ_[p])
  let a (σ : P.Φ s) : ℂ_[p] := (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])
  let e := Fintype.equivFin (P.Φ s)
  let B_inv : Matrix (P.Φ s) (P.Φ s) (valRingCp p) := B_val⁻¹
  have hB_mul : B_val * B_inv = 1 := Matrix.mul_nonsing_inv B_val hB_det
  have hB_inv_mul : B_inv * B_val = 1 := Matrix.nonsing_inv_mul B_val hB_det
  -- Step 1: Each rescaled generator `y(a • μ j)` lies in `multiSeriesRing μ`.
  have hgen (j : P.Φ s) :
      rescale a ((taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ j))) ∈
        P.cmCurve.multiSeriesRing μ := by
    rw [rescale_ps_subst_linearSeries]
    obtain ⟨x_seq, hx_lim_all⟩ := exists_teichmuller_seq_tendsto hu γ
    have hx_lim (σ : P.Φ s) : Tendsto (fun n ↦ ιₚ (Φ σ (x_seq n : P.E s))) atTop (𝓝 (a σ)) := by
      simpa only [a, embTorusWeight_phi_eq] using hx_lim_all (Φ σ)
    let c : P.Φ s → ℂ_[p] := fun k ↦ ∑ σ : P.Φ s, (a σ * (B_val j σ : ℂ_[p])) * (B_inv σ k : ℂ_[p])
    have hc_mem (k : P.Φ s) : c k ∈ closure (ιₚ '' (quadInt P.d : Set ℂ)) := by
      have hcn (n : ℕ) : ∃ c_n : P.Φ s → P.F,
          (∀ k', ιₚ ((c_n k' : P.F) : ℂ) ∈ closure (ιₚ '' (quadInt P.d : Set ℂ))) ∧
          ∀ σ : P.Φ s, ιₚ (Φ σ ((x_seq n : P.E s) * (P.ζ s ^ (P.q₁ s - 1)) ^ (e j).val)) =
            ∑ k' : P.Φ s, ιₚ ((c_n k' : P.F) : ℂ) * (B_val k' σ : ℂ_[p]) := by
        have hx_int : ∀ σ : P.Φ s, ‖ιₚ (Φ σ ((x_seq n : P.E s) * (P.ζ s ^ (P.q₁ s - 1)) ^ (e j).val))‖ ≤ 1 := fun σ ↦ by
          rw [map_mul, map_mul, norm_mul, map_pow, map_pow, phi_zeta_pow_pred_eq_conj,
            ← map_pow ιₚ, ← hB_coe j σ]
          have h1 : ‖ιₚ (Φ σ (x_seq n : P.E s))‖ ≤ 1 :=
            New.norm_iota_le_one_of_isIntegral ((x_seq n).2.map (Φ σ).toIntAlgHom) p
          exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (B_val j σ).2
        obtain ⟨c_n, hc_n, heq_n⟩ := exists_F_coords_rat P hp_ns hp_q1 hp_d _ hx_int
        exact ⟨c_n, hc_n, fun σ ↦ by simpa only [← hB_coe] using heq_n σ⟩
      choose c_n hc_n_mem hc_n_eq using hcn
      have hcn_formula (n : ℕ) :
          ιₚ ((c_n n k : P.F) : ℂ) =
            ∑ σ : P.Φ s, (ιₚ (Φ σ (x_seq n : P.E s)) * (B_val j σ : ℂ_[p])) * (B_inv σ k : ℂ_[p]) := by
        have h1 (σ : P.Φ s) : ιₚ (Φ σ (x_seq n : P.E s)) * (B_val j σ : ℂ_[p]) =
            ∑ k' : P.Φ s, ιₚ ((c_n n k' : P.F) : ℂ) * (B_val k' σ : ℂ_[p]) := by
          have h := hc_n_eq n σ
          rw [map_mul, map_mul, map_pow, map_pow, phi_zeta_pow_pred_eq_conj,
            ← map_pow ιₚ, ← hB_coe j σ] at h
          exact h
        simp_rw [h1, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hdelta (k' : P.Φ s) :
            ∑ σ : P.Φ s, (B_val k' σ : ℂ_[p]) * (B_inv σ k : ℂ_[p]) = if k' = k then 1 else 0 := by
          have h := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ ((M k' k : valRingCp p) : ℂ_[p])) hB_mul
          rw [Matrix.mul_apply, Matrix.one_apply] at h
          have hsum : ((∑ σ : P.Φ s, B_val k' σ * B_inv σ k : valRingCp p) : ℂ_[p]) =
              ∑ σ : P.Φ s, (B_val k' σ : ℂ_[p]) * (B_inv σ k : ℂ_[p]) := by
            change (valRingCp p).subtype _ = _; rw [map_sum]; simp [map_mul]
          rw [← hsum, h]; split_ifs <;> simp
        calc ιₚ ((c_n n k : P.F) : ℂ)
            = ∑ k' : P.Φ s, ιₚ ((c_n n k' : P.F) : ℂ) * (if k' = k then 1 else 0) := by simp
          _ = ∑ k' : P.Φ s, ∑ σ : P.Φ s, ιₚ ((c_n n k' : P.F) : ℂ) * (B_val k' σ : ℂ_[p]) * (B_inv σ k : ℂ_[p]) := by
              refine Finset.sum_congr rfl fun k' _ ↦ ?_
              rw [← hdelta k', Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ ↦ by ring
      have hlim_k : Tendsto (fun n ↦ ιₚ ((c_n n k : P.F) : ℂ)) atTop (𝓝 (c k)) := by
        simp_rw [hcn_formula]
        have hsum_t : ∀ S : Finset (P.Φ s),
            Tendsto (fun n ↦ ∑ σ ∈ S, (ιₚ (Φ σ (x_seq n : P.E s)) * (B_val j σ : ℂ_[p])) * (B_inv σ k : ℂ_[p]))
              atTop (𝓝 (∑ σ ∈ S, (a σ * (B_val j σ : ℂ_[p])) * (B_inv σ k : ℂ_[p]))) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert σ S hσ ih =>
            simp_rw [Finset.sum_insert hσ]
            exact (((hx_lim σ).mul tendsto_const_nhds).mul tendsto_const_nhds).add ih
        exact hsum_t Finset.univ
      exact isClosed_closure.mem_of_tendsto hlim_k (Eventually.of_forall fun n ↦ hc_n_mem n k)
    have hlin_eq : (fun σ ↦ a σ * μ j σ) = ∑ k ∈ Finset.univ, c k • μ k := by
      ext σ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, μ, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hdelta (σ' : P.Φ s) :
          ∑ k : P.Φ s, (B_inv σ' k : ℂ_[p]) * (B_val k σ : ℂ_[p]) = if σ' = σ then 1 else 0 := by
        have h := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ ((M σ' σ : valRingCp p) : ℂ_[p])) hB_inv_mul
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        have hsum : ((∑ k : P.Φ s, B_inv σ' k * B_val k σ : valRingCp p) : ℂ_[p]) =
            ∑ k : P.Φ s, (B_inv σ' k : ℂ_[p]) * (B_val k σ : ℂ_[p]) := by
          change (valRingCp p).subtype _ = _; rw [map_sum]; simp [map_mul]
        rw [← hsum, h]; split_ifs <;> simp
      calc a σ * (ιₚ (P.periodFactor s) * (B_val j σ : ℂ_[p]))
          = ∑ σ' : P.Φ s, (a σ' * (B_val j σ' : ℂ_[p]) * ιₚ (P.periodFactor s)) * (if σ' = σ then 1 else 0) := by
            simp [mul_comm, mul_left_comm, mul_assoc]
        _ = ∑ σ' : P.Φ s, ∑ k : P.Φ s,
              a σ' * (B_val j σ' : ℂ_[p]) * (B_inv σ' k : ℂ_[p]) * (ιₚ (P.periodFactor s) * (B_val k σ : ℂ_[p])) := by
            refine Finset.sum_congr rfl fun σ' _ ↦ ?_
            rw [← hdelta σ', Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlin_eq]
    exact translatedY_subst_linearComb_mem_multiSeriesRing P μ Finset.univ c (fun k _ ↦ hc_mem k)
  -- Step 2: General element `H = (seriesToCp G).subst gen` transforms to `(seriesToCp (G.subst K)).subst gen`.
  obtain ⟨G, rfl⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 hH
  choose K hK using fun j ↦ P.cmCurve.mem_multiSeriesRing_iff.1 (hgen j)
  have hK₀ (j : P.Φ s) : constantCoeff (K j) = 0 := by
    have h1 := congrArg constantCoeff (hK j)
    rw [P.cmCurve.constantCoeff_subst_translatedY_subst, MvPowerSeries.constantCoeff_map,
      constantCoeff_rescale_mv, CMLattice.constantCoeff_translatedY_subst_linearSeries] at h1
    exact Subtype.ext h1
  refine P.cmCurve.mem_multiSeriesRing_iff.2 ⟨G.subst K, ?_⟩
  rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hK₀),
    subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun j ↦ by rw [constantCoeff_map, hK₀ j, map_zero])
      (P.cmCurve.hasSubst_translatedY_subst μ),
    rescale_subst_eq a (P.cmCurve.hasSubst_translatedY_subst μ)]
  congr 1; funext j; exact hK j

/-- Helper: in `MvPowerSeries _ ℂ_[p]`, a product of elements of the form `1 + p • seriesToCp R`
again has the form `1 + p • seriesToCp R'`. -/
private lemma exists_one_add_prime_mul_prod {ι σ : Type} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (s : Finset ι) (f : ι → MvPowerSeries σ ℂ_[p])
    (hf : ∀ i ∈ s, ∃ R : MvPowerSeries σ (valRingCp p), f i = 1 + (p : ℂ_[p]) • seriesToCp R) :
    ∃ R : MvPowerSeries σ (valRingCp p), ∏ i ∈ s, f i = 1 + (p : ℂ_[p]) • seriesToCp R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Ra, hRa⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨Rs, hRs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨Ra + Rs + (p : valRingCp p) • (Ra * Rs), ?_⟩
    rw [Finset.prod_insert ha, hRa, hRs, map_add, map_add, seriesToCp_smul, map_mul]
    simp only [smul_add, smul_smul, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, Subring.coe_natCast, add_assoc]

private lemma exists_one_add_prime_mul_pow {σ : Type} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (n : ℕ) {f : MvPowerSeries σ ℂ_[p]}
    (hf : ∃ R : MvPowerSeries σ (valRingCp p), f = 1 + (p : ℂ_[p]) • seriesToCp R) :
    ∃ R : MvPowerSeries σ (valRingCp p), f ^ n = 1 + (p : ℂ_[p]) • seriesToCp R := by
  have h := exists_one_add_prime_mul_prod (Finset.range n) (fun _ ↦ f) (fun _ _ ↦ hf)
  simpa [Finset.prod_const, Finset.card_range] using h

private lemma coeff_pow_eq_zero_of_lt_degree {σ R : Type} [CommRing R]
    (g : MvPowerSeries σ R) (hg : constantCoeff g = 0) :
    ∀ (m : ℕ) (b : σ →₀ ℕ), b.degree < m → coeff b (g ^ m) = 0
  | 0, _, hb => by omega
  | m + 1, b, hb => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hydeg : y.1.degree + y.2.degree = b.degree := by
      rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
    by_cases hy2 : y.2 = 0
    · rw [hy2, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
    · obtain ⟨i, hi⟩ : ∃ i, y.2 i ≠ 0 := by by_contra! h; exact hy2 (Finsupp.ext h)
      have hle : y.2 i ≤ y.2.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
      rw [coeff_pow_eq_zero_of_lt_degree g hg m y.1 (by omega), zero_mul]

private lemma exists_single_one_of_degree_le_one {σ : Type} [DecidableEq σ]
    {d : σ →₀ ℕ} (hd : d.degree ≤ 1) (hd0 : d ≠ 0) :
    ∃ i : σ, d = Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    have hle : d j ≤ d.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
    simp only [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_eq_of_ne hj]
    by_contra hj0
    have h2 : d i + d j ≤ d.degree := by
      rw [Finsupp.degree_apply]
      have hsub : ({i, j} : Finset σ) ⊆ d.support := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by assumption)
      have := Finset.sum_le_sum_of_subset (f := fun x ↦ d x) hsub
      rwa [Finset.sum_pair (Ne.symm hj)] at this
    omega

/-- Phase A of `exists_cmCartier_hasMultiplicationBounds_rat`: builds the `CMCartierParameters`
chart `C` on the Vandermonde-transformed scaled CM elliptic formal parameter `Y`. -/
private lemma exists_rat_cmCartier_chart (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (ϖ₀ : ℂ_[p]) (Y₁ E₁ : PowerSeries (valRingCp p))
    (hϖ₀_norm : ‖ϖ₀‖ = (p : ℝ) ^ (-varpiValuation P.d p))
    (hY₁₀ : PowerSeries.constantCoeff Y₁ = 0)
    (hY₁₁ : PowerSeries.coeff 1 Y₁ = 1)
    (hE₁_dvd : (PowerSeries.X : PowerSeries (valRingCp p)) ^ 2 ∣ E₁)
    (hY₁_mul : PowerSeries.rescale (p : ℂ_[p]) (seriesToCp Y₁) =
      (p : ℂ_[p]) • PowerSeries.subst (seriesToCp Y₁)
        (seriesToCp (PowerSeries.X - PowerSeries.X ^ p ^ 2 + PowerSeries.C (p : valRingCp p) * E₁)))
    (hY₁_mod : ∀ n : ℕ, (p : valRingCp p) ∣
      PowerSeries.coeff n Y₁ - if ∃ k : ℕ, n = (p ^ 2) ^ k then 1 else 0)
    (B_val : Matrix (P.Φ s) (P.Φ s) (valRingCp p))
    (hB_det : IsUnit B_val.det)
    (hB_frob : ∀ j τ : P.Φ s, (B_val j (ratPredMark P (p := p) τ)) ^ p ^ 2 = B_val j τ) :
    let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
    let B_inv : Matrix (P.Φ s) (P.Φ s) (valRingCp p) := B_val⁻¹
    let Y (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) :=
      ∑ j : P.Φ s, B_inv τ j • PowerSeries.subst (linearSeries (B_val j)) Y₁
    ∃ C : CMCartierParameters (P.E s) p hu,
      (∀ τ : P.Φ s, (C.scale τ : ℂ_[p]) = ϖ₀ * (ιₚ (P.periodFactor s))⁻¹) ∧
      (∀ τ : P.Φ s, C.chart τ = seriesToCp (CMCartierParameters.torusAverageChart (E := P.E s) (p := p) (hu := hu) Y τ)) ∧
      (∀ (τ : P.Φ s) (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (Y τ) = coeff d (X τ : MvPowerSeries (P.Φ s) (valRingCp p))) := by
  intro hu B_inv Y
  have hpf_norm : ‖ιₚ (P.periodFactor s)‖ = 1 := P.norm_iota_periodFactor_eq_one s hp_q1
  let ϖ : ℂ_[p] := ϖ₀ * (ιₚ (P.periodFactor s))⁻¹
  have hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation P.d p) := by simp [ϖ, hϖ₀_norm, hpf_norm]
  have hB_mul : B_val * B_inv = 1 := Matrix.mul_nonsing_inv B_val hB_det
  have hB_inv_mul : B_inv * B_val = 1 := Matrix.nonsing_inv_mul B_val hB_det
  let C₀ : CMCartierParameters (P.E s) p hu := ⟨1, fun _ _ ↦ 0⟩
  have hscale_unit (τ : P.Φ s) :
      ∃ u : (valRingCp p)ˣ, ((u : valRingCp p) : ℂ_[p]) * (C₀.scale τ : ℂ_[p]) = ϖ := by
    have hC₀_norm : ‖(C₀.scale τ : ℂ_[p])‖ = (p : ℝ) ^ (-varpiValuation P.d p) := by
      rw [C₀.norm_scale τ, cmFieldWord_radius_rat P hp_ns hp_q1 hp_d τ]
    have hC₀_ne : (C₀.scale τ : ℂ_[p]) ≠ 0 :=
      norm_pos_iff.1 (hC₀_norm.trans_gt (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _))
    have hratio : ‖ϖ * (C₀.scale τ : ℂ_[p])⁻¹‖ = 1 := by
      rw [norm_mul, norm_inv, hϖ_norm, hC₀_norm, mul_inv_cancel₀ (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _).ne']
    let u : (valRingCp p)ˣ :=
      (isUnit_integer_iff_norm_eq_one (p := p).mpr hratio :
        IsUnit (⟨ϖ * (C₀.scale τ : ℂ_[p])⁻¹, hratio.le⟩ : valRingCp p)).unit
    refine ⟨u, ?_⟩
    have hu_coe : ((u : valRingCp p) : ℂ_[p]) = ϖ * (C₀.scale τ : ℂ_[p])⁻¹ :=
      congrArg Subtype.val (IsUnit.unit_spec _)
    rw [hu_coe, mul_assoc, inv_mul_cancel₀ hC₀_ne, mul_one]
  choose scaleUnit hscaleUnit using hscale_unit
  let N (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) :=
    ∑ j : P.Φ s, B_inv τ j • (-(linearSeries (B_val j)) ^ p ^ 2 +
      MvPowerSeries.C (p : valRingCp p) * PowerSeries.subst (linearSeries (B_val j)) E₁)
  have hY₀ (τ : P.Φ s) : constantCoeff (Y τ) = 0 := by
    simp only [Y, map_sum, smul_eq_C_mul, map_mul, constantCoeff_ps_subst_linearSeries, hY₁₀,
      mul_zero, Finset.sum_const_zero]
  have hY₁_lin (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Y τ) = coeff d (X τ : MvPowerSeries (P.Φ s) (valRingCp p)) := by
    by_cases hd0 : d = 0
    · subst hd0
      rw [coeff_zero_eq_constantCoeff_apply, hY₀ τ, coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
    · obtain ⟨σ, rfl⟩ := exists_single_one_of_degree_le_one hd hd0
      have hsub_lin (j : P.Φ s) :
          coeff (Finsupp.single σ 1) (PowerSeries.subst (linearSeries (B_val j)) Y₁) = B_val j σ := by
        have hcs : coeff (Finsupp.single σ 1) (PowerSeries.subst (linearSeries (B_val j)) Y₁) =
            constantCoeff (pderiv σ (PowerSeries.subst (linearSeries (B_val j)) Y₁)) := by
          simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
        rw [hcs, pderiv_subst_linearSeries, smul_eq_C_mul, map_mul, constantCoeff_C,
          constantCoeff_ps_subst_linearSeries]
        have hc0 : PowerSeries.constantCoeff (PowerSeries.derivative Y₁) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
            zero_add, Nat.cast_zero, zero_add, mul_one, hY₁₁]
        rw [hc0, mul_one]
      simp only [Y, map_sum, coeff_smul, hsub_lin]
      have h1 := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ M τ σ) hB_inv_mul
      simpa [Matrix.mul_apply, Matrix.one_apply, coeff_X, Finsupp.single_left_inj (one_ne_zero), eq_comm] using h1
  have hN_low (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree < 2) : coeff d (N τ) = 0 := by
    obtain ⟨E₁', hE₁'⟩ := hE₁_dvd
    have hp2_ge : 2 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
    simp only [N, map_sum, coeff_smul, map_add, map_neg, coeff_C_mul]
    refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ ?_
    have h1 : coeff d (linearSeries (B_val j) ^ p ^ 2) = 0 :=
      coeff_pow_eq_zero_of_lt_degree _ (constantCoeff_linearSeries _) (p ^ 2) d (by omega)
    have h2 : coeff d (E₁.subst (linearSeries (B_val j))) = 0 := by
      rw [hE₁', PowerSeries.subst_mul (hasSubst_linearSeries _),
        PowerSeries.subst_pow (hasSubst_linearSeries _), PowerSeries.subst_X (hasSubst_linearSeries _),
        coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hydeg : y.1.degree + y.2.degree = d.degree := by
        rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
      rw [coeff_pow_eq_zero_of_lt_degree _ (constantCoeff_linearSeries _) 2 y.1 (by omega), zero_mul]
    rw [h1, h2, neg_zero, mul_zero, add_zero]
  let red := Ideal.Quotient.mk (Ideal.span {(p : valRingCp p)})
  let : CharP (valRingCp p ⧸ Ideal.span {(p : valRingCp p)}) p := charP_valRingCp_mod_prime
  let : CharP (MvPowerSeries (P.Φ s) (valRingCp p ⧸ Ideal.span {(p : valRingCp p)})) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := P.Φ s)) p
  let : ExpChar (MvPowerSeries (P.Φ s) (valRingCp p ⧸ Ideal.span {(p : valRingCp p)})) p :=
    ExpChar.prime hp.out
  have hpred_bij := ratPredMark_bijective P hp_ns hp_q1 hp_d
  have hB_frob_iter (k : ℕ) (j τ : P.Φ s) :
      (B_val j ((ratPredMark P (p := p))^[k] τ)) ^ (p ^ 2) ^ k = B_val j τ := by
    induction k generalizing τ with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, pow_succ, pow_mul, ih, hB_frob j τ]
  have hlin_pow_red (k : ℕ) (j : P.Φ s) :
      (linearSeries (B_val j) ^ (p ^ 2) ^ k).map red =
        ∑ σ : P.Φ s, (red (B_val j σ)) ^ (p ^ 2) ^ k • X σ ^ (p ^ 2) ^ k := by
    have hlin_map : (linearSeries (B_val j)).map red =
        ∑ σ : P.Φ s, red (B_val j σ) • X σ := by
      simp only [linearSeries, map_sum, smul_eq_C_mul, map_mul, map_C, map_X]
    rw [map_pow, hlin_map, show (p ^ 2) ^ k = p ^ (2 * k) by rw [pow_mul],
      sum_pow_char_pow _ (2 * k)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_pow]
  have hsum_B_frob_iter (k : ℕ) (τ σ : P.Φ s) :
      ∑ j : P.Φ s, B_inv τ j * (B_val j σ) ^ (p ^ 2) ^ k =
        if σ = (ratPredMark P (p := p))^[k] τ then 1 else 0 := by
    have hbij_k : Function.Bijective ((ratPredMark P (p := p))^[k]) := hpred_bij.iterate k
    obtain ⟨σ', rfl⟩ := hbij_k.2 σ
    simp only [hbij_k.1.eq_iff]
    simp_rw [hB_frob_iter k _ σ']
    have h1 := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ M τ σ') hB_inv_mul
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using h1
  have hN_mod (τ : P.Φ s) :
      MvPowerSeries.C (p : valRingCp p) ∣
        N τ + X (cmFieldWord_markEquiv (P.E s) p
            ((cmFieldWord (P.E s) p).predMark ((cmFieldWord_markEquiv (P.E s) p).symm τ))) ^
          p ^ (cmFieldWord (P.E s) p).predExp ((cmFieldWord_markEquiv (P.E s) p).symm τ) := by
    rw [cmFieldWord_predExp_rat P hp_ns hp_q1 hp_d τ]
    change MvPowerSeries.C (p : valRingCp p) ∣ N τ + X (ratPredMark P (p := p) τ) ^ p ^ 2
    have hmap_eq : (N τ + X (ratPredMark P (p := p) τ) ^ p ^ 2).map red = 0 := by
      have hN_red : (N τ).map red = -(X (ratPredMark P (p := p) τ) ^ p ^ 2) := by
        have h1 : (N τ).map red =
            ∑ j : P.Φ s, red (B_inv τ j) • -((linearSeries (B_val j) ^ p ^ 2).map red) := by
          simp only [N, map_sum, smul_eq_C_mul, map_mul, map_C, map_add, map_neg]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hp0 : (MvPowerSeries.C (red (p : valRingCp p)) : MvPowerSeries (P.Φ s) _) = 0 := by
            apply MvPowerSeries.ext; intro d
            rw [coeff_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
              ite_self, coeff_zero]
          rw [hp0, zero_mul, add_zero]
        rw [h1]
        have h2 := fun j ↦ hlin_pow_red 1 j
        simp only [pow_one] at h2
        simp_rw [h2, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have h3 : (∑ σ : P.Φ s, ∑ j : P.Φ s, (red (B_inv τ j) * red (B_val j σ) ^ p ^ 2) •
              (X σ : MvPowerSeries (P.Φ s) (valRingCp p ⧸ Ideal.span {(p : valRingCp p)})) ^ p ^ 2) =
            X (ratPredMark P (p := p) τ) ^ p ^ 2 := by
          have hterm (σ : P.Φ s) :
              (∑ j : P.Φ s, (red (B_inv τ j) * red (B_val j σ) ^ p ^ 2) •
                  (X σ : MvPowerSeries (P.Φ s) (valRingCp p ⧸ Ideal.span {(p : valRingCp p)})) ^ p ^ 2) =
                (if σ = ratPredMark P (p := p) τ then (1 : valRingCp p ⧸ Ideal.span {(p : valRingCp p)}) else 0) •
                  (X σ : MvPowerSeries (P.Φ s) (valRingCp p ⧸ Ideal.span {(p : valRingCp p)})) ^ p ^ 2 := by
            rw [← Finset.sum_smul]
            congr 1
            have hs := congrArg red (hsum_B_frob_iter 1 τ σ)
            rw [pow_one, Function.iterate_one, map_sum] at hs
            simp_rw [map_mul, map_pow] at hs
            rw [hs]; split_ifs <;> simp
          simp_rw [hterm]
          simp
        rw [h3]
      rw [map_add, hN_red, map_pow, map_X, neg_add_cancel]
    have hcoeff_dvd (d : P.Φ s →₀ ℕ) : (p : valRingCp p) ∣ coeff d (N τ + X (ratPredMark P (p := p) τ) ^ p ^ 2) := by
      have h0 : red (coeff d (N τ + X (ratPredMark P (p := p) τ) ^ p ^ 2)) = 0 := by
        rw [← coeff_map, hmap_eq, map_zero]
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let Q : MvPowerSeries (P.Φ s) (valRingCp p) := fun d ↦ (hcoeff_dvd d).choose
    refine ⟨Q, ?_⟩
    apply MvPowerSeries.ext; intro d; rw [coeff_C_mul]; exact (hcoeff_dvd d).choose_spec
  have hBY_eq (j : P.Φ s) :
      (linearSeries (fun σ ↦ (B_val j σ : ℂ_[p]))).subst (fun σ ↦ seriesToCp (Y σ)) =
        PowerSeries.subst (linearSeries (fun σ ↦ (B_val j σ : ℂ_[p]))) (seriesToCp Y₁) := by
    have hY_sub : HasSubst (fun σ ↦ seriesToCp (Y σ)) :=
      hasSubst_of_constantCoeff_zero fun σ ↦ by rw [seriesToCp, constantCoeff_map, hY₀ σ, map_zero]
    rw [linearSeries, ← coe_substAlgHom hY_sub, map_sum]
    have hterm (σ : P.Φ s) :
        substAlgHom hY_sub ((B_val j σ : ℂ_[p]) • (X σ : MvPowerSeries (P.Φ s) ℂ_[p])) =
          ∑ k : P.Φ s, ((B_val j σ : ℂ_[p]) * (B_inv σ k : ℂ_[p])) •
            PowerSeries.subst (linearSeries (fun ρ ↦ (B_val k ρ : ℂ_[p]))) (seriesToCp Y₁) := by
      rw [map_smul, coe_substAlgHom, subst_X hY_sub]
      simp only [Y, map_sum, seriesToCp_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [seriesToCp_subst (constantCoeff_linearSeries (B_val k))]
      congr 1
      simp [linearSeries, seriesToCp, map_sum, MvPowerSeries.map_X]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hdelta (k : P.Φ s) :
        (∑ σ : P.Φ s, ((B_val j σ : ℂ_[p]) * (B_inv σ k : ℂ_[p])) •
            PowerSeries.subst (linearSeries (fun ρ ↦ (B_val k ρ : ℂ_[p]))) (seriesToCp Y₁)) =
          if j = k then PowerSeries.subst (linearSeries (fun ρ ↦ (B_val k ρ : ℂ_[p]))) (seriesToCp Y₁) else 0 := by
      rw [← Finset.sum_smul]
      have h1 : ∑ σ : P.Φ s, (B_val j σ : ℂ_[p]) * (B_inv σ k : ℂ_[p]) = if j = k then 1 else 0 := by
        have h := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ ((M j k : valRingCp p) : ℂ_[p])) hB_mul
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        have hsum : ((∑ σ : P.Φ s, B_val j σ * B_inv σ k : valRingCp p) : ℂ_[p]) =
            ∑ σ : P.Φ s, (B_val j σ : ℂ_[p]) * (B_inv σ k : ℂ_[p]) := by
          change (valRingCp p).subtype _ = _; rw [map_sum]; simp [map_mul]
        rw [← hsum, h]; split_ifs <;> simp
      rw [h1]
      split_ifs <;> simp
    simp_rw [hdelta]
    simp [linearSeries]
  have hY_mul (τ : P.Φ s) :
      rescale (fun _ ↦ (p : ℂ_[p])) (seriesToCp (Y τ)) =
        (p : ℂ_[p]) • (seriesToCp (Y τ) + (seriesToCp (N τ)).subst (fun i ↦ seriesToCp (Y i))) := by
    have hY_sub : HasSubst (fun i ↦ seriesToCp (Y i)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by rw [seriesToCp, constantCoeff_map, hY₀ i, map_zero]
    have hY_cp : seriesToCp (Y τ) =
        ∑ j : P.Φ s, (B_inv τ j : ℂ_[p]) •
          PowerSeries.subst (linearSeries (fun ρ ↦ (B_val j ρ : ℂ_[p]))) (seriesToCp Y₁) := by
      simp only [Y, map_sum, seriesToCp_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [seriesToCp_subst (constantCoeff_linearSeries (B_val j))]
      congr 1
      simp [linearSeries, seriesToCp, map_sum, MvPowerSeries.map_X]
    have hN_cp : (seriesToCp (N τ)).subst (fun i ↦ seriesToCp (Y i)) =
        ∑ j : P.Φ s, (B_inv τ j : ℂ_[p]) •
          (-(PowerSeries.subst (linearSeries (fun ρ ↦ (B_val j ρ : ℂ_[p]))) (seriesToCp Y₁)) ^ p ^ 2 +
            (p : ℂ_[p]) • PowerSeries.subst
              (PowerSeries.subst (linearSeries (fun ρ ↦ (B_val j ρ : ℂ_[p]))) (seriesToCp Y₁)) (seriesToCp E₁)) := by
      have hN_map : seriesToCp (N τ) =
          ∑ j : P.Φ s, (B_inv τ j : ℂ_[p]) •
            (-(linearSeries (fun ρ ↦ (B_val j ρ : ℂ_[p]))) ^ p ^ 2 +
              (p : ℂ_[p]) • PowerSeries.subst (linearSeries (fun ρ ↦ (B_val j ρ : ℂ_[p]))) (seriesToCp E₁)) := by
        simp only [N, map_sum, seriesToCp_smul, map_add, map_neg, map_pow, map_mul,
          seriesToCp_subst (constantCoeff_linearSeries _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlin : seriesToCp (linearSeries (B_val j)) = linearSeries (fun ρ ↦ (B_val j ρ : ℂ_[p])) := by
          simp [linearSeries, seriesToCp, map_sum, MvPowerSeries.map_X]
        rw [hlin, seriesToCp, MvPowerSeries.map_C, ← smul_eq_C_mul]
        rfl
      rw [hN_map, ← coe_substAlgHom hY_sub, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_add, map_neg, map_pow, map_smul, coe_substAlgHom, hBY_eq j]
      congr 3
      rw [PowerSeries.subst_def, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const hY_sub]
      congr 1; funext _; exact hBY_eq j
    rw [hY_cp, hN_cp, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rescale_smul_ring', ← smul_add, smul_comm (p : ℂ_[p]) (B_inv τ j : ℂ_[p])]
    congr 1
    rw [rescale_subst_linearSeries, hY₁_mul,
      PowerSeries.subst_smul (hasSubst_linearSeries _)]
    congr 1
    have hY₁_cp0 : PowerSeries.constantCoeff (seriesToCp Y₁) = 0 := by
      rw [constantCoeff_seriesToCp, hY₁₀]; rfl
    rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hY₁_cp0)
        (hasSubst_linearSeries _),
      map_add, map_sub, map_pow, map_mul]
    simp_rw [seriesToCp_eq_map]
    have hsubY1 : PowerSeries.HasSubst (PowerSeries.subst (linearSeries fun ρ ↦ (B_val j ρ : ℂ_[p]))
        (PowerSeries.map (valRingCp p).subtype Y₁)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero
        ((constantCoeff_ps_subst_linearSeries _ _).trans (by rwa [← seriesToCp_eq_map]))
    rw [PowerSeries.map_X, PowerSeries.map_C, ← PowerSeries.coe_substAlgHom hsubY1,
      map_add, map_sub, map_pow, map_mul, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsubY1]
    simp only [MvPowerSeries.algebraMap_apply, smul_eq_C_mul, Subring.subtype_apply,
      Subring.coe_natCast, sub_eq_add_neg, add_assoc]
    rfl
  have hY_equiv_mod (γ : cmSimilitudeTorus (P.E s) p hu) (τ : P.Φ s) :
      MvPowerSeries.C (p : valRingCp p) ∣
        rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ) -
          (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ : valRingCp p) • Y τ := by
    have hY_red_coeff (d : P.Φ s →₀ ℕ) :
        coeff d ((Y τ).map red) =
          if ∃ k : ℕ, d = Finsupp.single ((ratPredMark P (p := p))^[k] τ) ((p ^ 2) ^ k) then 1 else 0 := by
      have hY1_red (n : ℕ) :
          PowerSeries.coeff n (Y₁.map red) = if ∃ k : ℕ, n = (p ^ 2) ^ k then 1 else 0 := by
        rw [PowerSeries.coeff_map]
        have h0 : red (PowerSeries.coeff n Y₁ - if ∃ k : ℕ, n = (p ^ 2) ^ k then 1 else 0) = 0 := by
          obtain ⟨q, hq⟩ := hY₁_mod n
          rw [hq, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), zero_mul]
        rw [map_sub, sub_eq_zero] at h0
        simpa [apply_ite] using h0
      have hY_map : (Y τ).map red =
          ∑ j : P.Φ s, red (B_inv τ j) • (Y₁.map red).subst (linearSeries (fun σ ↦ red (B_val j σ))) := by
        simp only [Y, map_sum, smul_eq_C_mul, map_mul, map_C]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [PowerSeries.map_subst (hasSubst_linearSeries (B_val j))]
        congr 1
        simp [linearSeries, map_sum, smul_eq_C_mul, map_mul, map_C, map_X]
      rw [hY_map, map_sum]
      have hsub_coeff (j : P.Φ s) :
          coeff d ((Y₁.map red).subst (linearSeries (fun σ ↦ red (B_val j σ)))) =
            ∑ n ∈ Finset.range (d.degree + 1),
              PowerSeries.coeff n (Y₁.map red) * coeff d (linearSeries (fun σ ↦ red (B_val j σ)) ^ n) := by
        rw [PowerSeries.coeff_subst (hasSubst_linearSeries _)]
        refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra! hge
        apply hn
        dsimp only
        rw [coeff_pow_eq_zero_of_lt_degree _ (constantCoeff_linearSeries _) n d (by omega), smul_zero]
      simp_rw [coeff_smul, hsub_coeff, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm_n (n : ℕ) :
          (∑ j : P.Φ s, red (B_inv τ j) *
              (PowerSeries.coeff n (Y₁.map red) * coeff d (linearSeries (fun σ ↦ red (B_val j σ)) ^ n))) =
            if ∃ k : ℕ, n = (p ^ 2) ^ k ∧ d = Finsupp.single ((ratPredMark P (p := p))^[k] τ) ((p ^ 2) ^ k)
            then 1 else 0 := by
        rw [hY1_red n]
        by_cases hn : ∃ k : ℕ, n = (p ^ 2) ^ k
        · obtain ⟨k, rfl⟩ := hn
          rw [ite_eq_left ⟨k, rfl⟩]
          have hlin_k (j : P.Φ s) :
              coeff d (linearSeries (fun σ ↦ red (B_val j σ)) ^ (p ^ 2) ^ k) =
                ∑ σ : P.Φ s, red (B_val j σ) ^ (p ^ 2) ^ k * coeff d (X σ ^ (p ^ 2) ^ k) := by
            have h1 := hlin_pow_red k j
            have hlin_m : (linearSeries (B_val j)).map red = linearSeries (fun σ ↦ red (B_val j σ)) := by
              simp [linearSeries, map_sum, smul_eq_C_mul, map_mul, map_C, map_X]
            rw [map_pow, hlin_m] at h1
            rw [h1, map_sum]
            simp
          simp_rw [one_mul, hlin_k, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hσ_term (σ : P.Φ s) :
              (∑ j : P.Φ s, red (B_inv τ j) * (red (B_val j σ) ^ (p ^ 2) ^ k * coeff d (X σ ^ (p ^ 2) ^ k))) =
                (if σ = (ratPredMark P (p := p))^[k] τ then 1 else 0) * coeff d (X σ ^ (p ^ 2) ^ k) := by
            have hs : ∑ j : P.Φ s, red (B_inv τ j) * red (B_val j σ) ^ (p ^ 2) ^ k =
                if σ = (ratPredMark P (p := p))^[k] τ then 1 else 0 := by
              have h := congrArg red (hsum_B_frob_iter k τ σ)
              rw [map_sum] at h
              simp_rw [map_mul, map_pow] at h
              rw [h]; split_ifs <;> simp
            rw [← hs, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [hσ_term]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            coeff_X_pow]
          by_cases hd_eq : d = Finsupp.single ((ratPredMark P (p := p))^[k] τ) ((p ^ 2) ^ k)
          · rw [ite_eq_left hd_eq, ite_eq_left ⟨k, rfl, hd_eq⟩]
          · rw [ite_eq_right hd_eq, ite_eq_right]
            rintro ⟨k', hk', hd'⟩
            have hkk : k' = k := Nat.pow_right_injective (by nlinarith [hp.out.two_le] : 1 < p ^ 2) hk'.symm
            exact hd_eq (hkk ▸ hd')
        · rw [ite_eq_right hn]
          simp only [zero_mul, mul_zero, Finset.sum_const_zero]
          rw [ite_eq_right]
          rintro ⟨k, hk, _⟩
          exact hn ⟨k, hk⟩
      simp_rw [hterm_n]
      by_cases hex : ∃ k : ℕ, d = Finsupp.single ((ratPredMark P (p := p))^[k] τ) ((p ^ 2) ^ k)
      · obtain ⟨k, rfl⟩ := hex
        rw [ite_eq_left ⟨k, rfl⟩]
        have hmem : (p ^ 2) ^ k ∈ Finset.range ((Finsupp.single ((ratPredMark P (p := p))^[k] τ) ((p ^ 2) ^ k)).degree + 1) := by
          rw [Finset.mem_range, Finsupp.degree_single]; omega
        rw [Finset.sum_eq_single ((p ^ 2) ^ k)]
        · rw [ite_eq_left ⟨k, rfl, rfl⟩]
        · intro n _ hne
          rw [ite_eq_right]
          rintro ⟨k', rfl, hd'⟩
          have hdeg := congrArg Finsupp.degree hd'
          simp only [Finsupp.degree_single] at hdeg
          exact hne hdeg.symm
        · intro hnm; exact (hnm hmem).elim
      · rw [ite_eq_right hex]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [ite_eq_right]
        rintro ⟨k, _, hd'⟩
        exact hex ⟨k, hd'⟩
    have hmap_zero :
        (rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ) -
          (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ : valRingCp p) • Y τ).map red = 0 := by
      apply MvPowerSeries.ext
      intro d
      rw [map_sub, map_sub, map_zero]
      have h1 : coeff d ((rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ)).map red) =
          d.prod (fun σ m ↦ red (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p) ^ m) *
            coeff d ((Y τ).map red) := by
        rw [coeff_map, coeff_rescale, map_mul, Finsupp.prod, map_prod, coeff_map]
        simp [map_pow, Finsupp.prod]
      have h2 : coeff d (((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ : valRingCp p) • Y τ).map red) =
          red (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ : valRingCp p) *
            coeff d ((Y τ).map red) := by
        rw [coeff_map, coeff_smul, map_mul, coeff_map]
      rw [h1, h2, hY_red_coeff d]
      by_cases hex : ∃ k : ℕ, d = Finsupp.single ((ratPredMark P (p := p))^[k] τ) ((p ^ 2) ^ k)
      · obtain ⟨k, rfl⟩ := hex
        rw [ite_eq_left ⟨k, rfl⟩, mul_one, mul_one,
          Finsupp.prod_single_index (h := fun σ m ↦ red (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p) ^ m) (pow_zero _),
          ← map_pow]
        have hw_iter : ∀ (m : ℕ) (τ' : P.Φ s),
            (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) ((ratPredMark P (p := p))^[m] τ') γ : valRingCp p) ^ (p ^ 2) ^ m =
              (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ' γ : valRingCp p) := by
          intro m
          induction m with
          | zero => intro τ'; simp
          | succ m ihm =>
            intro τ'
            rw [Function.iterate_succ_apply, pow_succ, pow_mul, ihm]
            apply Subtype.ext
            change ((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) (ratPredMark P (p := p) τ') γ : valRingCp p) : ℂ_[p]) ^ p ^ 2 = _
            simp only [CMCartierParameters.torusWeightVal_coe]
            have hpred := cmTorusWeight_pred_pow (P.E s) p hu γ τ'
            dsimp only at hpred
            rw [cmFieldWord_predExp_rat P hp_ns hp_q1 hp_d τ'] at hpred
            exact congrArg Units.val hpred
        rw [hw_iter k τ, sub_self]
      · rw [ite_eq_right hex, mul_zero, mul_zero, sub_self]
    have hcoeff_dvd (d : P.Φ s →₀ ℕ) :
        (p : valRingCp p) ∣
          coeff d (rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ) -
            (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ : valRingCp p) • Y τ) := by
      have h0 : red (coeff d (rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ) -
            (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ : valRingCp p) • Y τ)) = 0 := by
        rw [← coeff_map, hmap_zero, map_zero]
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let Q : MvPowerSeries (P.Φ s) (valRingCp p) := fun d ↦ (hcoeff_dvd d).choose
    refine ⟨Q, ?_⟩
    apply MvPowerSeries.ext; intro d; rw [coeff_C_mul]; exact (hcoeff_dvd d).choose_spec
  -- 4. Apply the general-`E` equivariant-averaging Cartier chart constructor!
  obtain ⟨C, hC_scaleUnit, hC_chart⟩ :=
    CMCartierParameters.exists_of_integralChart_mod_prime (E := P.E s) (p := p) (hu := hu)
      scaleUnit Y hY₀ hY₁_lin N hN_low hN_mod hY_mul hY_equiv_mod
  have hC_scale (τ : P.Φ s) : (C.scale τ : ℂ_[p]) = ϖ := by
    have h1 : (C.scale τ : ℂ_[p]) = ((scaleUnit τ : valRingCp p) : ℂ_[p]) * (C₀.scale τ : ℂ_[p]) := by
      simp [C₀, CMCartierParameters.scale, hC_scaleUnit]
    rw [h1, hscaleUnit τ]
  exact ⟨C, hC_scale, hC_chart, hY₁_lin⟩

/-- Phase B of `exists_cmCartier_hasMultiplicationBounds_rat`: shows `C.unscaledChart τ` lies in
`P.cmCurve.multiSeriesRing μ` with integral inverse `Φ_inv`, so every `F ∈ multiSeriesRing μ`
becomes integral after `.subst C.chartLog`. -/
private lemma subst_chartLog_mem_of_mem_multiSeriesRing_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (ϖ₀ : ℂ_[p]) (Y₁ : PowerSeries (valRingCp p))
    (hϖ₀_norm : ‖ϖ₀‖ = (p : ℝ) ^ (-varpiValuation P.d p))
    (hY₁_eq : PowerSeries.rescale ϖ₀ P.cmCurve.formalParam = ϖ₀ • seriesToCp Y₁)
    (B_val : Matrix (P.Φ s) (P.Φ s) (valRingCp p))
    (hB_det : IsUnit B_val.det)
    (hB_coe : ∀ j σ : P.Φ s, (B_val j σ : ℂ_[p]) = ιₚ (conj (Φ σ (P.ζ s)) ^ (Fintype.equivFin (P.Φ s) j).val))
    (C : CMCartierParameters (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d))
    (hC_scale : ∀ τ : P.Φ s, (C.scale τ : ℂ_[p]) = ϖ₀ * (ιₚ (P.periodFactor s))⁻¹)
    (hC_chart : ∀ τ : P.Φ s, C.chart τ = seriesToCp
      (CMCartierParameters.torusAverageChart (E := P.E s) (p := p)
        (hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
        (fun τ' ↦ ∑ j : P.Φ s, (B_val⁻¹) τ' j • PowerSeries.subst (linearSeries (B_val j)) Y₁) τ))
    (hY₁_lin : ∀ (τ : P.Φ s) (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (∑ j : P.Φ s, (B_val⁻¹) τ j • PowerSeries.subst (linearSeries (B_val j)) Y₁) =
        coeff d (X τ : MvPowerSeries (P.Φ s) (valRingCp p))) :
    let μ (j σ : P.Φ s) : ℂ_[p] := ιₚ (P.periodFactor s) * (B_val j σ : ℂ_[p])
    ∀ {F : MvPowerSeries (P.Φ s) ℂ_[p]}, F ∈ P.cmCurve.multiSeriesRing μ →
      F.subst C.chartLog ∈ seriesToCp.range := by
  intro μ F hF
  let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
  have hpf_norm : ‖ιₚ (P.periodFactor s)‖ = 1 := P.norm_iota_periodFactor_eq_one s hp_q1
  have hpf_ne : ιₚ (P.periodFactor s) ≠ 0 := norm_pos_iff.1 (by rw [hpf_norm]; exact zero_lt_one)
  let pf_val : (valRingCp p)ˣ :=
    (isUnit_integer_iff_norm_eq_one (p := p).mpr hpf_norm : IsUnit (⟨ιₚ (P.periodFactor s), hpf_norm.le⟩ : valRingCp p)).unit
  have hpf_val_coe : ((pf_val : valRingCp p) : ℂ_[p]) = ιₚ (P.periodFactor s) :=
    congrArg Subtype.val (IsUnit.unit_spec _)
  have hϖ₀_ne : ϖ₀ ≠ 0 :=
    norm_pos_iff.1 (hϖ₀_norm.trans_gt (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _))
  let ϖ : ℂ_[p] := ϖ₀ * (ιₚ (P.periodFactor s))⁻¹
  have hϖ_ne : ϖ ≠ 0 := mul_ne_zero hϖ₀_ne (inv_ne_zero hpf_ne)
  let B_inv : Matrix (P.Φ s) (P.Φ s) (valRingCp p) := B_val⁻¹
  have hB_mul : B_val * B_inv = 1 := Matrix.mul_nonsing_inv B_val hB_det
  let Y (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) :=
    ∑ j : P.Φ s, B_inv τ j • PowerSeries.subst (linearSeries (B_val j)) Y₁
  -- Show `C.unscaledChart τ ∈ P.cmCurve.multiSeriesRing μ`, hence every `F ∈ multiSeriesRing μ`
  -- becomes integral after `.subst C.chartLog`.
  let T_raw (τ : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[p] :=
    (ιₚ (P.periodFactor s))⁻¹ •
      ∑ j : P.Φ s, (B_inv τ j : ℂ_[p]) • P.cmCurve.formalParam.subst (linearSeries (μ j))
  have hT_raw_mem (τ : P.Φ s) : T_raw τ ∈ P.cmCurve.multiSeriesRing μ := by
    refine P.cmCurve.smul_mem_multiSeriesRing (by rw [norm_inv, hpf_norm, inv_one])
      (Subring.sum_mem _ fun j _ ↦ P.cmCurve.smul_mem_multiSeriesRing (B_inv τ j).2 ?_)
    exact P.cmCurve.subst_mem_multiSeriesRing μ P.cmCurve.isSeriesGenerator_formalParam.generator_mem j
  have hT_raw_resc (τ : P.Φ s) : rescale (fun _ ↦ ϖ) (T_raw τ) = ϖ • seriesToCp (Y τ) := by
    simp only [T_raw, rescale_smul_ring', map_sum]
    have hterm (j : P.Φ s) :
        rescale (fun _ ↦ ϖ) (P.cmCurve.formalParam.subst (linearSeries (μ j))) =
          ϖ₀ • PowerSeries.subst (linearSeries (fun σ ↦ (B_val j σ : ℂ_[p]))) (seriesToCp Y₁) := by
      have hμ_eq : linearSeries (μ j) = ιₚ (P.periodFactor s) • linearSeries (fun σ ↦ (B_val j σ : ℂ_[p])) := by
        ext d; simp [linearSeries, μ, Finset.smul_sum, smul_smul]
      rw [rescale_subst_linearSeries, hμ_eq, ← subst_rescale_eq_subst_smul _ (hasSubst_linearSeries _),
        PowerSeries.rescale_rescale, show ϖ * ιₚ (P.periodFactor s) = ϖ₀ by simp [ϖ, hpf_ne],
        hY₁_eq, PowerSeries.subst_smul (hasSubst_linearSeries _)]
    simp_rw [hterm]
    have hpull : (∑ j : P.Φ s, (B_inv τ j : ℂ_[p]) • ϖ₀ •
        PowerSeries.subst (linearSeries (fun σ ↦ (B_val j σ : ℂ_[p]))) (seriesToCp Y₁)) =
        ϖ₀ • ∑ j : P.Φ s, (B_inv τ j : ℂ_[p]) •
          PowerSeries.subst (linearSeries (fun σ ↦ (B_val j σ : ℂ_[p]))) (seriesToCp Y₁) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
    rw [hpull, smul_smul, show (ιₚ (P.periodFactor s))⁻¹ * ϖ₀ = ϖ by simp [ϖ, mul_comm]]
    congr 1
    simp only [Y, map_sum, seriesToCp_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [seriesToCp_subst (constantCoeff_linearSeries (B_val j))]
    congr 1
    simp [linearSeries, seriesToCp, map_sum, MvPowerSeries.map_X]
  have hUnscaled_eq (τ : P.Φ s) :
      C.unscaledChart τ =
        (CMCartierParameters.torusCardInv (P.E s) p hu : ℂ_[p]) •
          ∑ γ : cmSimilitudeTorus (P.E s) p hu,
            ((((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val : valRingCp p) : ℂ_[p]) •
              rescale (fun σ ↦ (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])) (T_raw τ) := by
    have hY_to_T : ϖ • rescale (fun _ ↦ ϖ⁻¹) (seriesToCp (Y τ)) = T_raw τ := by
      have h := congrArg (rescale (fun _ ↦ ϖ⁻¹)) (hT_raw_resc τ)
      rw [rescale_rescale, show (fun _ : P.Φ s ↦ ϖ) * (fun _ : P.Φ s ↦ ϖ⁻¹) = 1 from
        funext fun _ ↦ mul_inv_cancel₀ hϖ_ne, rescale_one, RingHom.id_apply,
        rescale_smul_ring'] at h
      exact h.symm
    rw [CMCartierParameters.unscaledChart, hC_scale τ, hC_chart τ]
    simp_rw [hC_scale]
    change ϖ • rescale (fun _ ↦ ϖ⁻¹) (seriesToCp (CMCartierParameters.torusAverageChart (E := P.E s) (p := p) (hu := hu) Y τ)) = _
    simp only [CMCartierParameters.torusAverageChart, seriesToCp_smul, map_sum,
      show ∀ γ, seriesToCp (rescale (fun σ ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) σ γ : valRingCp p)) (Y τ)) =
        rescale (fun σ ↦ (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])) (seriesToCp (Y τ)) from fun γ ↦ by
          rw [seriesToCp, map_rescale]
          exact congrArg (fun a ↦ rescale a (seriesToCp (Y τ)))
            (funext fun σ ↦ CMCartierParameters.torusWeightVal_coe σ γ)]
    rw [rescale_smul_ring', smul_comm ϖ, map_sum, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [rescale_smul_ring', smul_comm ϖ]
    congr 1
    rw [rescale_rescale, mul_comm (fun σ ↦ (cmTorusWeight (P.E s) p hu σ γ : ℂ_[p])),
      ← rescale_rescale, ← hY_to_T, rescale_smul_ring']
  have hUnscaled_mem (τ : P.Φ s) : C.unscaledChart τ ∈ P.cmCurve.multiSeriesRing μ := by
    rw [hUnscaled_eq τ]
    refine P.cmCurve.smul_mem_multiSeriesRing (CMCartierParameters.torusCardInv (P.E s) p hu).2
      (Subring.sum_mem _ fun γ _ ↦ P.cmCurve.smul_mem_multiSeriesRing
        (((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val).2 ?_)
    exact rescale_mem_multiSeriesRing_of_torus P hp_ns hp_q1 hp_d B_val hB_det hB_coe γ (hT_raw_mem τ)
  choose Ψ hΨ using fun τ ↦ P.cmCurve.mem_multiSeriesRing_iff.1 (hUnscaled_mem τ)
  have hΨ₀ (τ : P.Φ s) : constantCoeff (Ψ τ) = 0 := by
    have h1 := congrArg constantCoeff (hΨ τ)
    rw [P.cmCurve.constantCoeff_subst_translatedY_subst, MvPowerSeries.constantCoeff_map,
      C.unscaledChart_zero τ] at h1
    exact Subtype.ext h1
  -- Linear part of `Ψ` is `pf_val⁻¹ • B_inv`.
  have hUnscaled_lin (τ σ : P.Φ s) :
      coeff (Finsupp.single σ 1) (C.unscaledChart τ) = if τ = σ then 1 else 0 := by
    have hchart_lin : coeff (Finsupp.single σ 1) (C.chart τ) = if τ = σ then 1 else 0 := by
      rw [hC_chart τ, seriesToCp, coeff_map]
      have havg_lin : coeff (Finsupp.single σ 1) (CMCartierParameters.torusAverageChart (E := P.E s) (p := p) (hu := hu) Y τ) =
          coeff (Finsupp.single σ 1) (X τ : MvPowerSeries (P.Φ s) (valRingCp p)) := by
        simp only [CMCartierParameters.torusAverageChart, coeff_smul, map_sum, coeff_rescale]
        have hterm (γ : cmSimilitudeTorus (P.E s) p hu) :
            ((CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) τ γ)⁻¹ : (valRingCp p)ˣ).val *
              ((Finsupp.single σ 1).prod (fun ρ k ↦ (CMCartierParameters.torusWeightVal (E := P.E s) (p := p) (hu := hu) ρ γ : valRingCp p) ^ k) *
                coeff (Finsupp.single σ 1) (Y τ)) =
              coeff (Finsupp.single σ 1) (X τ : MvPowerSeries (P.Φ s) (valRingCp p)) := by
          rw [hY₁_lin τ (Finsupp.single σ 1) (by simp)]
          by_cases hστ : σ = τ
          · subst hστ; simp [coeff_X, Finsupp.prod_single_index]
          · have hne : Finsupp.single σ 1 ≠ Finsupp.single τ 1 := fun h ↦
              hστ ((Finsupp.single_left_inj one_ne_zero).mp h)
            simp [coeff_X, hne]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          CMCartierParameters.torusCardInv_mul_card, one_mul]
      rw [havg_lin]
      by_cases hτσ : τ = σ
      · subst hτσ; simp [coeff_X]
      · have hne : Finsupp.single σ 1 ≠ Finsupp.single τ 1 := fun h ↦
          hτσ ((Finsupp.single_left_inj one_ne_zero).mp h).symm
        simp [coeff_X, hne, hτσ]
    rw [CMCartierParameters.unscaledChart, hC_scale τ, coeff_smul, coeff_rescale,
      Finsupp.prod_single_index (h := fun s_1 m ↦ (C.scale s_1 : ℂ_[p])⁻¹ ^ m) (pow_zero _),
      pow_one, hC_scale σ, ← mul_assoc, mul_inv_cancel₀ hϖ_ne, one_mul, hchart_lin]
  have hΨ_lin (τ j : P.Φ s) :
      coeff (Finsupp.single j 1) (Ψ τ) = (pf_val⁻¹ : (valRingCp p)ˣ).val * B_inv τ j := by
    have hlin_σ (σ : P.Φ s) :
        ∑ k : P.Φ s, ((coeff (Finsupp.single k 1) (Ψ τ) : valRingCp p) : ℂ_[p]) * μ k σ =
          if τ = σ then 1 else 0 := by
      have h1 := congrArg (coeff (Finsupp.single σ 1)) (hΨ τ)
      rw [hUnscaled_lin τ σ] at h1
      rw [← h1]
      have hcs : coeff (Finsupp.single σ 1)
          ((seriesToCp (Ψ τ)).subst (fun k ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ k)))) =
          constantCoeff (pderiv σ
            ((seriesToCp (Ψ τ)).subst (fun k ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ k))))) := by
        simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
      rw [hcs, New.pderiv_subst (P.cmCurve.hasSubst_translatedY_subst μ), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, P.cmCurve.constantCoeff_subst_translatedY_subst,
        pderiv_subst_linearSeries, smul_eq_C_mul, map_mul, constantCoeff_C,
        constantCoeff_ps_subst_linearSeries]
      have hc0 : PowerSeries.constantCoeff (PowerSeries.derivative (taylorVia ιₚ P.cmCurve.translatedY)) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
          zero_add, Nat.cast_zero, zero_add, mul_one, P.cmCurve.isSeriesGenerator_translatedY.coeff_one]
      have hp0 : constantCoeff (pderiv k (seriesToCp (Ψ τ))) =
          ((coeff (Finsupp.single k 1) (Ψ τ) : valRingCp p) : ℂ_[p]) := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
          zero_add, seriesToCp, coeff_map]; simp
      rw [hc0, mul_one, hp0]
    apply Subtype.ext
    have hpf_inv : (((pf_val⁻¹ : (valRingCp p)ˣ).val : valRingCp p) : ℂ_[p]) = (ιₚ (P.periodFactor s))⁻¹ := by
      have h := congrArg (fun u : valRingCp p ↦ (u : ℂ_[p])) (Units.inv_mul pf_val)
      rw [Subring.coe_mul, hpf_val_coe, OneMemClass.coe_one] at h
      exact mul_right_cancel₀ hpf_ne (h.trans (inv_mul_cancel₀ hpf_ne).symm)
    rw [Subring.coe_mul, hpf_inv]
    have hsum_eq : ∑ σ : P.Φ s, (if τ = σ then (1 : ℂ_[p]) else 0) * (B_inv σ j : ℂ_[p]) =
        ιₚ (P.periodFactor s) * ((coeff (Finsupp.single j 1) (Ψ τ) : valRingCp p) : ℂ_[p]) := by
      simp_rw [← hlin_σ, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hdelta (k : P.Φ s) :
          ∑ σ : P.Φ s, μ k σ * (B_inv σ j : ℂ_[p]) = if k = j then ιₚ (P.periodFactor s) else 0 := by
        have h1 : ∑ σ : P.Φ s, (B_val k σ : ℂ_[p]) * (B_inv σ j : ℂ_[p]) = if k = j then 1 else 0 := by
          have h := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ ((M k j : valRingCp p) : ℂ_[p])) hB_mul
          rw [Matrix.mul_apply, Matrix.one_apply] at h
          have hsum : ((∑ σ : P.Φ s, B_val k σ * B_inv σ j : valRingCp p) : ℂ_[p]) =
              ∑ σ : P.Φ s, (B_val k σ : ℂ_[p]) * (B_inv σ j : ℂ_[p]) := by
            change (valRingCp p).subtype _ = _; rw [map_sum]; simp [map_mul]
          rw [← hsum, h]; split_ifs <;> simp
        have h2 : ∑ σ : P.Φ s, μ k σ * (B_inv σ j : ℂ_[p]) =
            ιₚ (P.periodFactor s) * ∑ σ : P.Φ s, (B_val k σ : ℂ_[p]) * (B_inv σ j : ℂ_[p]) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ by simp [μ, mul_assoc]
        rw [h2, h1]; split_ifs <;> simp
      calc ∑ k : P.Φ s, ∑ σ : P.Φ s, ((coeff (Finsupp.single k 1) (Ψ τ) : valRingCp p) : ℂ_[p]) * μ k σ * (B_inv σ j : ℂ_[p])
          = ∑ k : P.Φ s, ((coeff (Finsupp.single k 1) (Ψ τ) : valRingCp p) : ℂ_[p]) * ∑ σ : P.Φ s, μ k σ * (B_inv σ j : ℂ_[p]) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ by ring
        _ = ιₚ (P.periodFactor s) * ((coeff (Finsupp.single j 1) (Ψ τ) : valRingCp p) : ℂ_[p]) := by
            simp_rw [hdelta]; simp [mul_comm]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum_eq
    exact mul_left_cancel₀ hpf_ne (by rw [← hsum_eq, ← mul_assoc, mul_inv_cancel₀ hpf_ne, one_mul])
  -- Invert `Ψ` integrally over `valRingCp p` via `strictRightInverse`.
  let Ψ_strict (j : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) :=
    ∑ τ : P.Φ s, ((pf_val : valRingCp p) * B_val j τ) • Ψ τ
  have hΨ_strict₀ (j : P.Φ s) : constantCoeff (Ψ_strict j) = 0 := by
    simp [Ψ_strict, hΨ₀]
  have hΨ_strict₁ (j : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Ψ_strict j) = coeff d (X j : MvPowerSeries (P.Φ s) (valRingCp p)) := by
    by_cases hd0 : d = 0
    · subst hd0; rw [coeff_zero_eq_constantCoeff_apply, hΨ_strict₀ j, coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
    · obtain ⟨k, rfl⟩ := exists_single_one_of_degree_le_one hd hd0
      simp only [Ψ_strict, map_sum, coeff_smul, hΨ_lin]
      have hterm (τ : P.Φ s) :
          ((pf_val : valRingCp p) * B_val j τ) * ((pf_val⁻¹ : (valRingCp p)ˣ).val * B_inv τ k) =
            B_val j τ * B_inv τ k := by
        calc ((pf_val : valRingCp p) * B_val j τ) * ((pf_val⁻¹ : (valRingCp p)ˣ).val * B_inv τ k)
            = ((pf_val : valRingCp p) * (pf_val⁻¹ : (valRingCp p)ˣ).val) * (B_val j τ * B_inv τ k) := by ring
          _ = B_val j τ * B_inv τ k := by rw [Units.mul_inv, one_mul]
      simp_rw [hterm]
      have h1 := congrArg (fun M : Matrix (P.Φ s) (P.Φ s) (valRingCp p) ↦ M j k) hB_mul
      simpa [Matrix.mul_apply, Matrix.one_apply, coeff_X, Finsupp.single_left_inj (one_ne_zero), eq_comm] using h1
  obtain ⟨Θ, hΘ₀, hΘ₁, hΨΘ⟩ := CMCartierParameters.strictRightInverse Ψ_strict hΨ_strict₁
  obtain ⟨Ξ, hΞ₀, _, hΘΞ⟩ := CMCartierParameters.strictRightInverse Θ hΘ₁
  have hΞ_eq : Ξ = Ψ_strict := by
    funext j
    have h := congrArg (fun f : MvPowerSeries (P.Φ s) (valRingCp p) ↦ f.subst Ξ) (hΨΘ j)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΘ₀) (hasSubst_of_constantCoeff_zero hΞ₀),
      show (fun i ↦ (Θ i).subst Ξ) = X from funext hΘΞ,
      subst_X (hasSubst_of_constantCoeff_zero hΞ₀)] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  have hΘΨ (j : P.Φ s) : (Θ j).subst Ψ_strict = X j := hΞ_eq ▸ hΘΞ j
  let Φ_inv (j : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) :=
    (Θ j).subst (fun k ↦ linearSeries (fun τ ↦ (pf_val : valRingCp p) * B_val k τ))
  have hΦ_inv_Ψ (j : P.Φ s) : (Φ_inv j).subst Ψ = X j := by
    dsimp only [Φ_inv]
    rw [subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun k ↦ constantCoeff_linearSeries _)
      (hasSubst_of_constantCoeff_zero hΨ₀)]
    have hlin_Ψ (k : P.Φ s) :
        (linearSeries (fun τ ↦ (pf_val : valRingCp p) * B_val k τ)).subst Ψ = Ψ_strict k := by
      rw [linearSeries, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hΨ₀), map_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_smul, coe_substAlgHom, subst_X (hasSubst_of_constantCoeff_zero hΨ₀)]
    simp_rw [hlin_Ψ]
    exact hΘΨ j
  have hgen_chartLog (j : P.Φ s) :
      ((taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ j))).subst C.chartLog =
        seriesToCp (Φ_inv j) := by
    have h1 := congrArg (fun f : MvPowerSeries (P.Φ s) (valRingCp p) ↦
        (seriesToCp f).subst (fun k ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ k))))
      (hΦ_inv_Ψ j)
    rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hΨ₀),
      subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun τ ↦ by rw [constantCoeff_map, hΨ₀ τ, map_zero])
        (P.cmCurve.hasSubst_translatedY_subst μ),
      show (fun τ ↦ (seriesToCp (Ψ τ)).subst (fun k ↦ (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ k)))) =
        C.unscaledChart from funext hΨ,
      map_X, subst_X (P.cmCurve.hasSubst_translatedY_subst μ)] at h1
    have h2 := congrArg (fun g : MvPowerSeries (P.Φ s) ℂ_[p] ↦ g.subst C.chartLog) h1.symm
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero C.unscaledChart_zero)
        (hasSubst_of_constantCoeff_zero C.chartLog_zero),
      show (fun i ↦ (C.unscaledChart i).subst C.chartLog) = X from funext C.unscaledChart_subst_chartLog,
      subst_self, id_eq] at h2
    exact h2
  obtain ⟨G, rfl⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 hF
  have hΦ₀ (j : P.Φ s) : constantCoeff (Φ_inv j) = 0 := by
    have h1 := congrArg constantCoeff (hgen_chartLog j)
    rw [constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero C.chartLog_zero) C.chartLog_zero
      (CMLattice.constantCoeff_translatedY_subst_linearSeries _ _),
      seriesToCp, constantCoeff_map] at h1
    exact Subtype.ext h1.symm
  refine ⟨G.subst Φ_inv, ?_⟩
  rw [subst_comp_subst_apply (P.cmCurve.hasSubst_translatedY_subst μ)
      (hasSubst_of_constantCoeff_zero C.chartLog_zero),
    seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hΦ₀)]
  congr 1; funext j; exact (hgen_chartLog j).symm

/-- **Multiplication bounds (`cmField_bounds` clause 1) at `k = ℚ`:**
at every good non-split prime `p` (`p ∤ P.q₁ s`, `p ≠ P.d`), constructs a
`C : CMCartierParameters (P.E s) p hu` via the general-`E` equivariant-averaging constructor
`CMCartierParameters.exists_of_integralChart_mod_prime` applied to the Vandermonde-transformed
scaled CM elliptic formal parameter, and proves `C.HasMultiplicationBounds ((P.ratUnitSeries s).map ιₚ)`
from `P.cmCurve.exists_rescale_theta_eq_pow_mul_one_add_smul`. -/
theorem exists_cmCartier_hasMultiplicationBounds_rat (P : Parameters ℚ) {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    ∃ C : CMCartierParameters (P.E s) p (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d),
      C.HasMultiplicationBounds ((P.ratUnitSeries s).map ιₚ) := by
  have hp_inert : chiK P.d p = -1 := chiK_eq_neg_one_of_not_splits_ne_d P hp_ns hp_d
  have hq_eq : primeNorm P.d p = p ^ 2 := by rw [primeNorm, ite_eq_left hp_inert]
  have hpi_eq : piPrime P.d p = (p : ℂ) := by rw [piPrime, ite_eq_right hp_d]
  obtain ⟨ϖ₀, Y₁, E₁, hϖ₀_norm, hY₁_eq, hY₁₀, hY₁₁, hE₁_dvd, hY₁_mul, hY₁_mod⟩ :=
    exists_scaled_formalParam_inert P hp_d hp_inert
  obtain ⟨B_val, hB_det, hB_coe, hB_frob⟩ := ratVandermonde_spec P hp_ns hp_q1 hp_d
  let μ (j σ : P.Φ s) : ℂ_[p] := ιₚ (P.periodFactor s) * (B_val j σ : ℂ_[p])
  obtain ⟨C, hC_scale, hC_chart, hY₁_lin⟩ :=
    exists_rat_cmCartier_chart P hp_ns hp_q1 hp_d ϖ₀ Y₁ E₁ hϖ₀_norm hY₁₀ hY₁₁ hE₁_dvd hY₁_mul hY₁_mod
      B_val hB_det hB_frob
  have hmulti_chartLog {F : MvPowerSeries (P.Φ s) ℂ_[p]} (hF : F ∈ P.cmCurve.multiSeriesRing μ) :
      F.subst C.chartLog ∈ seriesToCp.range :=
    subst_chartLog_mem_of_mem_multiSeriesRing_rat P hp_ns hp_q1 hp_d ϖ₀ Y₁ hϖ₀_norm hY₁_eq
      B_val hB_det hB_coe C hC_scale hC_chart hY₁_lin hF
  refine ⟨C, ?_⟩
  -- Apply the 1D Frobenius congruence `θ(p z) = θ(z)^(p²) * (1 + p * H(z))` to `P.ratUnitSeries s`!
  obtain ⟨H_θ, hH_θ_mem, hH_θ_eq⟩ := P.cmCurve.exists_rescale_theta_eq_pow_mul_one_add_smul
    (p := p) (by rw [hp_inert]; norm_num)
  rw [hpi_eq, map_natCast, hq_eq] at hH_θ_eq
  let μ' (j : Fin (P.q₁ s)) (σ : P.Φ s) : ℂ_[p] :=
    ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ σ (P.ζ s ^ j.val)))
  let u : MvPowerSeries (P.Φ s) ℂ_[p] := (P.ratUnitSeries s).map ιₚ
  let Q : MvPowerSeries (P.Φ s) ℂ_[p] :=
    ∏ j : Fin (P.q₁ s), (1 + (p : ℂ_[p]) • H_θ.subst (linearSeries (μ' j))) ^ P.q₁ s
  have hu_eq : u = ∏ j : Fin (P.q₁ s), ((taylorVia ιₚ P.cmCurve.θ).subst (linearSeries (μ' j))) ^ P.q₁ s := by
    simp only [u, ratUnitSeries, map_prod, map_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    rw [PowerSeries.map_subst (hasSubst_linearSeries _)]
    congr 1
    simp [linearSeries, μ', map_sum, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hQ_eq : rescale (fun _ ↦ (p : ℂ_[p])) u = u ^ p ^ 2 * Q := by
    dsimp only [Q]
    rw [hu_eq, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, rescale_subst_linearSeries, hH_θ_eq,
      ← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _),
      map_mul, map_pow, map_add, map_one, map_smul,
      PowerSeries.coe_substAlgHom, mul_pow, pow_right_comm]
  have hH_mem_multi (j : Fin (P.q₁ s)) :
      H_θ.subst (linearSeries (μ' j)) ∈ P.cmCurve.multiSeriesRing μ := by
    obtain ⟨h_θ, hh_θ⟩ := P.cmCurve.exists_eq_subst_of_mem_integralSeriesRing hH_θ_mem
    have hy_mem : (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ' j)) ∈
        P.cmCurve.multiSeriesRing μ := by
      have hq_norm : ‖((P.q₁ s : ℕ) : ℂ_[p])‖ = 1 :=
        (hp.out.coprime_iff_not_dvd.2 hp_q1).norm_natCast_eq_one ℂ_[p]
      have hx_int : ∀ σ : P.Φ s,
          ‖ιₚ (Φ σ ((P.ζ s ^ (P.q₁ s - 1)) ^ j.val / (P.q₁ s : P.E s)))‖ ≤ 1 := fun σ ↦ by
        rw [map_div₀, map_div₀, map_natCast, map_natCast, norm_div, hq_norm, div_one,
          map_pow, map_pow, phi_zeta_pow_pred_eq_conj]
        have hroot : (ιₚ (conj (Φ σ (P.ζ s)) ^ j.val)) ^ P.q₁ s = 1 := by
          have h1 : (conj (Φ σ (P.ζ s)) ^ j.val) ^ P.q₁ s = 1 := by
            rw [pow_right_comm, ← map_pow (starRingEnd ℂ), ← map_pow (Φ σ),
              (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one, map_one, one_pow]
          rw [← map_pow, h1, map_one]
        rw [← map_pow ιₚ]
        exact (isOfFinOrder_iff_pow_eq_one.2 ⟨P.q₁ s, NeZero.pos _, hroot⟩).norm_eq_one.le
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_F_coords_rat P hp_ns hp_q1 hp_d _ hx_int
      have hμ'_eq : μ' j = ∑ k ∈ Finset.univ, ιₚ ((c k : P.F) : ℂ) • μ k := by
        ext σ
        have h1 := hc_eq σ
        rw [map_div₀, map_div₀, map_natCast, map_natCast, map_pow, map_pow,
          phi_zeta_pow_pred_eq_conj] at h1
        have h1' : ιₚ (conj (Φ σ (P.ζ s)) ^ j.val) / (P.q₁ s : ℂ_[p]) =
            ∑ k : P.Φ s, ιₚ ((c k : P.F) : ℂ) * (B_val k σ : ℂ_[p]) := by
          simpa only [map_pow, ← hB_coe] using h1
        simp only [μ', μ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_div₀,
          map_natCast, map_pow (Φ σ), map_pow (starRingEnd ℂ)]
        rw [div_mul_eq_mul_div, mul_div_assoc, h1', Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hμ'_eq]
      exact translatedY_subst_linearComb_mem_multiSeriesRing P μ Finset.univ
        (fun k ↦ ιₚ ((c k : P.F) : ℂ)) (fun k _ ↦ hc_mem k)
    obtain ⟨G_y, hG_y⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 hy_mem
    have hGy0 : constantCoeff G_y = 0 := by
      have h1 := congrArg constantCoeff hG_y
      rw [P.cmCurve.constantCoeff_subst_translatedY_subst, MvPowerSeries.constantCoeff_map,
        CMLattice.constantCoeff_translatedY_subst_linearSeries] at h1
      exact Subtype.ext h1
    refine P.cmCurve.mem_multiSeriesRing_iff.2 ⟨h_θ.subst G_y, ?_⟩
    rw [hh_θ, PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' P.cmCurve.isSeriesGenerator_translatedY.constantCoeff_eq_zero)
        (hasSubst_linearSeries _),
      seriesToCp, PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero hGy0),
      PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero (by rw [constantCoeff_map, hGy0]; rfl)).const
        (P.cmCurve.hasSubst_translatedY_subst μ)]
    congr 1; funext _; exact hG_y
  have hQ_sub : ∃ R : MvPowerSeries (P.Φ s) (valRingCp p),
      Q.subst C.chartLog = 1 + (p : ℂ_[p]) • seriesToCp R := by
    have hZ : HasSubst C.chartLog := hasSubst_of_constantCoeff_zero C.chartLog_zero
    have hQ_map : Q.subst C.chartLog =
        ∏ j : Fin (P.q₁ s), (1 + (p : ℂ_[p]) • (H_θ.subst (linearSeries (μ' j))).subst C.chartLog) ^ P.q₁ s := by
      dsimp only [Q]
      rw [← coe_substAlgHom hZ, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, map_add, map_one, map_smul, coe_substAlgHom]
    rw [hQ_map]
    refine exists_one_add_prime_mul_prod Finset.univ _ fun j _ ↦
      exists_one_add_prime_mul_pow (P.q₁ s) ?_
    obtain ⟨Rj, hRj⟩ := hmulti_chartLog (hH_mem_multi j)
    exact ⟨Rj, by rw [hRj]⟩
  obtain ⟨R, hR⟩ := hQ_sub
  have hu₀ : constantCoeff u = 1 := by
    rw [MvPowerSeries.constantCoeff_map, P.constantCoeff_ratUnitSeries, map_one]
  exact C.hasMultiplicationBounds_of_one_add_prime_mul u hu₀ Q hQ_eq R hR

/-- **Unconditional `cmField_bounds` at `k = ℚ`** for ANY `ERH.ThetaModel P s` realizing
`P.ratUnitSeries s` and `P.ratCoordSeries s` (in particular `Parameters.ratThetaModel_of_oneCopy_level_surj`
and `Parameters.ratThetaModel_of_primeToP_level_surj`). -/
theorem hasCMCartierBounds_rat (P : Parameters ℚ) (s : ℕ) (M : ERH.ThetaModel P s)
    (hU : M.U.map M.K.val.toRingHom = P.ratUnitSeries s)
    (hX : ∀ τ : P.Φ s, (M.X τ).map M.K.val.toRingHom = P.ratCoordSeries s τ)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hp_ns : ¬SplitsCompletely P.F p) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d) :
    M.HasCMCartierBounds (ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d) := by
  have hU₀ : constantCoeff M.U = 1 := by
    apply M.K.val.injective
    rw [← MvPowerSeries.constantCoeff_map, hU, P.constantCoeff_ratUnitSeries, map_one]
  have hnormU : thetaModelNormU P M = M.U := by simp [thetaModelNormU, hU₀]
  have hU_map : (thetaModelNormU P M).map (ιₚ.comp M.K.val.toRingHom) = (P.ratUnitSeries s).map ιₚ := by
    rw [hnormU, ← MvPowerSeries.map_map, hU]
  have hX_map (τ : P.Φ s) :
      (M.X τ).map (ιₚ.comp M.K.val.toRingHom) = (P.ratCoordSeries s τ).map ιₚ := by
    rw [← MvPowerSeries.map_map, hX τ]
  refine ⟨by simp [hU₀], ?_, ?_, fun τ ↦ ?_⟩
  · rw [hU_map]
    exact exists_cmCartier_hasMultiplicationBounds_rat P hp_ns hp_q1 hp_d
  · rw [hU_map]
    exact cmRadiusIntegral_offCharacter_ratUnitSeries P hp_ns hp_q1 hp_d
  · rw [hX_map τ]
    exact cmRadiusIntegral_ratCoordSeries P hp_ns hp_q1 hp_d τ

end RatCMCartierBounds

end ERH
