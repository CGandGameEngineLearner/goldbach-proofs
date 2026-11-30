import New.Reduction.Data.Sizes

/-!
# Prime sums: main amount, expected value and total remainder

For admissible data `D` this file defines the main amount (`D.mainAmount`), the expected value
`s_main` (`D.mainPrimeSum`) and the total remainder `rem` (`D.totalRemainder`). It expresses the
total remainder through the intrinsic ray-class and mixed remainders (`totalRemainder_eq`) and
bounds `s_fin`, `s_∞`, the direction amount and the main amount (`primeSum_le`, `jetSize_mem_Icc`,
`directionAmount_mem_Icc`, `le_mainAmount`). The modulus `q₀` is `P.q₀`.

Notions from other files:
* `lambdaRayResidueClass kBase P.quadChar P.q₀ n` is the intrinsic prime-ideal weight
  `Λ_k(n) - Re (vonMangoldtRay kBase P.quadChar n)` if `n ≡ 1 [MOD P.q₀]`, and `0` otherwise.
* `primeRemainderRay kBase P.quadChar P.q₀ z` and `primeRemainderMixed kBase P.quadChar z` are the
  intrinsic ray-class and mixed prime-sum remainders (`PrimeError.lean`).
* `D.Φ` is the group of the `D.f` infinite places; `D.aPlaces` (`Φ_a`, the `a`-places) are those
  `≡ 1` modulo `q₀`, and `D.bPlaces` (`Φ_b`, the `b`-places) is a set of places `≡ -1` modulo `q₀`.
  The weight `κ = D.weight` is `b = a / x` on `Φ_b` and `a / x₁` elsewhere.
* `D.primeSum y τ` is the averaged intrinsic prime sum over `q ∣ p` weighted by `2 * P.localWeight q e`.
* `D.jetSize j` is `s_∞(j) = log j! + j log (M / Ω)` with `M = D.M` and `Ω = P.bigOmega D.towerExp`,
  and the direction amount `D.directionAmount` is `∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`.
-/

noncomputable section

open Real Finset

namespace New

namespace Data

open Parameters

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, that is, `m k` times the direction
amount. Here `m = D.m` is the number of theta lifts in each chain; the source has rank
`k = D.k = r + 1 - m` and the target has rank `r = D.r`. -/
def mainAmount : ℝ := D.m * D.k * D.directionAmount

/-- The expected value `s_main = a (log (a / κ̄) + c₀)` of the mean of the intrinsic prime sums
`s_fin(a, τ)` over the `a`-places `τ`, that is, the main term of this mean (see
`sum_aPlaces_primeSum` and `card_aPlaces_mul_mainPrimeSum`). Here `log κ̄` is the mean of
`log κ(τ)` over all `f` places, `κ` is the weight, and
`c₀ = (logDerivMixed kBase P.quadChar 1).re = -1 - P.colmezConst`. -/
def mainPrimeSum : ℝ :=
  D.a * (log D.a - (∑ τ : D.Φ, log (D.weight τ)) / D.f + (logDerivMixed kBase P.quadChar 1).re)

/-- The total remainder `rem = ∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`; `s_fin` is
`D.primeSum` and `s_main` is `D.mainPrimeSum`. -/
def totalRemainder : ℝ := ∑ τ ∈ D.aPlaces, (D.primeSum D.a τ - D.mainPrimeSum)

/-- The set `D.aPlaces` of places in `row(P.basePlace)` with class `1` modulo `q₀` has
`towerDeg towerExp = q₁ / q₀` elements. -/
lemma card_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
  card_row_placeClass_eq_one_eq_towerDeg (P.q₀.dvd_mul_right (towerDeg D.towerExp))

/-- The number `f` of all places of `E_k` is `[k : k^ab] * #Φ_a * φ(q₀)`. -/
lemma f_eq_card_aPlaces_mul :
    D.f = Module.finrank (abelianSubfield kBase) kBase * (#D.aPlaces * P.q₀.totient) := by
  rw [card_aPlaces]
  exact P.numInfPlaces_E D.towerExp

/-- Since `abelianConductor kBase ∣ P.q₀`, `[kBase : ℚ] * cycloRelDeg kBase P.q₀` equals
`[kBase : kBase^ab] * φ(P.q₀)`. -/
lemma _root_.New.Parameters.finrank_mul_cycloRelDeg_q₀ (P : Parameters kBase) :
    Module.finrank ℚ kBase * cycloRelDeg kBase P.q₀ =
      Module.finrank (abelianSubfield kBase) kBase * P.q₀.totient := by
  have h_sub : cycloSubfield kBase P.q₀ = abelianSubfield kBase :=
    cycloSubfield_eq_abelianSubfield_of_dvd kBase P.abelianConductor_dvd_q₀
  have h_fin := Module.finrank_mul_finrank ℚ (abelianSubfield kBase) kBase
  have h_rel := finrank_mul_cycloRelDeg kBase P.q₀
  rw [h_sub] at h_rel
  calc Module.finrank ℚ kBase * cycloRelDeg kBase P.q₀
      = Module.finrank (abelianSubfield kBase) kBase *
          (Module.finrank ℚ (abelianSubfield kBase) * cycloRelDeg kBase P.q₀) := by
        rw [← h_fin]
        ring
    _ = Module.finrank (abelianSubfield kBase) kBase * P.q₀.totient := by rw [h_rel]

private lemma coprime_q₁_of_modEq_one_q₀ {n : ℕ} (hn : (n : ZMod P.q₀) = 1) :
    n.Coprime D.q₁ := by
  have h_cop_q₀ : n.Coprime P.q₀ := (ZMod.isUnit_iff_coprime n P.q₀).1 (hn ▸ isUnit_one)
  have h2 : n.Coprime 2 := h_cop_q₀.coprime_dvd_right ((by decide : 2 ∣ 18480).trans P.dvd_18480)
  have h3 : n.Coprime 3 := h_cop_q₀.coprime_dvd_right ((by decide : 3 ∣ 18480).trans P.dvd_18480)
  rw [q₁, Parameters.q₁, towerDeg_eq, l₀]
  exact h_cop_q₀.mul_right ((h3.mul_right (h3.pow_right _)).mul_right (h2.pow_right _))

/-- As `σ` runs over the `a`-places `D.aPlaces`, the coordinate `-n * placeCoord σ` matches some
`b`-place `τ ∈ D.bPlaces` for `#D.bPlaces` values of `σ` if `n ≡ 1` modulo `q₀`, and for none
otherwise. -/
lemma card_filter_exists_bPlaces (n : ℕ) :
    #{σ ∈ D.aPlaces | ∃ τ ∈ D.bPlaces,
        (P.placeCoord D.towerExp τ : ZMod D.q₁) =
          -(n : ZMod D.q₁) * (P.placeCoord D.towerExp σ : ZMod D.q₁)} =
      if (n : ZMod P.q₀) = 1 then #D.bPlaces else 0 := by
  have h_dvd : P.q₀ ∣ D.q₁ := P.q₀.dvd_mul_right (towerDeg D.towerExp)
  split_ifs with hn
  · have h_cop : n.Coprime D.q₁ := D.coprime_q₁_of_modEq_one_q₀ hn
    let u : (ZMod D.q₁)ˣ := ZMod.unitOfCoprime n h_cop
    have hu_cast : (u : ZMod D.q₁) = (n : ZMod D.q₁) := ZMod.coe_unitOfCoprime n h_cop
    have hu_q₀ : ZMod.unitsMap h_dvd u = 1 := by
      apply Units.ext
      simpa [ZMod.unitsMap, hu_cast] using hn
    have hu_mem : u ∈ P.galSubgroup D.towerExp := P.mem_galSubgroup_of_modEq_one D.towerExp hu_q₀
    have hg_mem : -u ∈ P.galSubgroup D.towerExp := by
      simpa using (P.galSubgroup D.towerExp).mul_mem (P.neg_one_mem_galSubgroup D.towerExp) hu_mem
    let g : P.galSubgroup D.towerExp := ⟨-u, hg_mem⟩
    have hg_val : (g.1 : ZMod D.q₁) = -(n : ZMod D.q₁) := by
      change ((-u : (ZMod D.q₁)ˣ) : ZMod D.q₁) = -(n : ZMod D.q₁)
      rw [Units.val_neg, hu_cast]
    have hg_q₀ : ZMod.unitsMap h_dvd g.1 = -1 := by
      apply Units.ext
      change ZMod.castHom h_dvd (ZMod P.q₀) ((-u : (ZMod D.q₁)ˣ) : ZMod D.q₁) = (-1 : ZMod P.q₀)
      rw [Units.val_neg, map_neg, hu_cast, map_natCast, hn]
    refine (Finset.card_bij (fun (τ : D.Φ) _ ↦ g⁻¹ • τ) ?_ ?_ ?_).symm
    · intro τ hτ
      have h_row : P.placeRow D.towerExp (g⁻¹ • τ) = P.basePlace := by
        rw [P.placeRow_smul, D.placeRow_of_mem_bPlaces τ hτ]
      have h_class : P.placeClass h_dvd (g⁻¹ • τ) = 1 := by
        rw [Parameters.placeClass, P.placeCoord_smul, map_mul, Subgroup.coe_inv, map_inv, hg_q₀]
        change (-1 : (ZMod P.q₀)ˣ)⁻¹ * P.placeClass h_dvd τ = 1
        rw [D.placeClass_of_mem_bPlaces τ hτ]
        simp
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h_row, h_class⟩,
        τ, hτ, ?_⟩
      have h_coord : P.placeCoord D.towerExp τ = g.1 * P.placeCoord D.towerExp (g⁻¹ • τ) := by
        rw [P.placeCoord_smul, Subgroup.coe_inv, mul_inv_cancel_left]
      rw [h_coord, Units.val_mul, hg_val]
    · intro τ₁ _ τ₂ _ h_eq
      exact inv_smul_eq_iff.1 h_eq |>.symm |> fun h ↦ by simpa using h.symm
    · intro σ hσ
      obtain ⟨hσa, τ, hτb, h_coord⟩ := Finset.mem_filter.1 hσ
      have h_row_σ : P.placeRow D.towerExp σ = P.basePlace := (Finset.mem_filter.1 hσa).2.1
      have h_eq : g • σ = τ := by
        apply P.placeRow_placeCoord_injective D.towerExp
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [P.placeRow_smul, h_row_σ, D.placeRow_of_mem_bPlaces τ hτb]
        · dsimp only
          apply Units.ext
          rw [P.placeCoord_smul, Units.val_mul, hg_val, h_coord]
      exact ⟨τ, hτb, by rw [← h_eq, inv_smul_smul]⟩
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun σ hσa ↦ ?_)
    rintro ⟨τ, hτb, h_coord⟩
    have h_proj := congrArg (ZMod.castHom h_dvd (ZMod P.q₀)) h_coord
    simp only [map_mul, map_neg, map_natCast] at h_proj
    have h_lhs : ZMod.castHom h_dvd (ZMod P.q₀) (P.placeCoord D.towerExp τ : ZMod D.q₁) =
        (-1 : ZMod P.q₀) := by
      have h := D.placeClass_of_mem_bPlaces τ hτb
      simpa [Parameters.placeClass, ZMod.unitsMap] using congrArg Units.val h
    have h_rhs : ZMod.castHom h_dvd (ZMod P.q₀) (P.placeCoord D.towerExp σ : ZMod D.q₁) =
        (1 : ZMod P.q₀) := by
      have h := (Finset.mem_filter.1 hσa).2.2
      simpa [Parameters.placeClass, ZMod.unitsMap] using congrArg Units.val h
    rw [h_lhs, h_rhs, mul_one, neg_inj] at h_proj
    exact hn h_proj.symm

/-- For `ν = p ^ e` with `p` prime and `e ≥ 1`, and a residue degree `f`, summing
`(D.a / ν - D.partnerWeightAtDeg f ν σ)⁺` over `σ ∈ D.aPlaces` gives `#Φ_a (a / ν - a / x₁)⁺` plus
the `b`-place correction when `ν ≡ 1 mod q₀` and `f ∣ e`. -/
lemma sum_aPlaces_posPart_partnerWeightAtDeg {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (f : ℕ) :
    ∑ σ ∈ D.aPlaces, ((D.a : ℝ) / (p ^ e : ℕ) - D.partnerWeightAtDeg f (p ^ e) σ : ℝ)⁺ =
      #D.aPlaces * ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺ +
        (if ((p ^ e : ℕ) : ZMod P.q₀) = 1 ∧ f ∣ e then
          #D.bPlaces * (((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x : ℝ)⁺ -
            ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺)
        else 0) := by
  have hmin : (p ^ e).minFac = p := hp.pow_minFac he
  have hval : padicValNat (p ^ e).minFac (p ^ e) = e := by
    have : Fact p.Prime := ⟨hp⟩
    rw [hmin, Nat.padicValNat_def]
    exact Nat.multiplicity_prime_pow (p := p) e
  have h_b : (D.natB : ℝ) = D.a / D.x := by
    rw [cast_a, cast_natB, mul_div_cancel_left₀ _ (exp_ne_zero D.logX)]
  have h_term (σ : D.Φ) (hσ : σ ∈ D.aPlaces) :
      ((D.a : ℝ) / (p ^ e : ℕ) - D.partnerWeightAtDeg f (p ^ e) σ : ℝ)⁺ =
        ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺ +
        if f ∣ e ∧ ∃ τ ∈ D.bPlaces,
            (P.placeCoord D.towerExp τ : ZMod D.q₁) =
              -((p ^ e : ℕ) : ZMod D.q₁) * (P.placeCoord D.towerExp σ : ZMod D.q₁) then
          ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x : ℝ)⁺ - ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺
        else 0 := by
    have h_row : P.placeRow D.towerExp σ = P.basePlace := (Finset.mem_filter.1 hσ).2.1
    rw [partnerWeightAtDeg, hval]
    by_cases hcond : f ∣ e ∧ ∃ τ ∈ D.bPlaces,
        (P.placeCoord D.towerExp τ : ZMod D.q₁) =
          -((p ^ e : ℕ) : ZMod D.q₁) * (P.placeCoord D.towerExp σ : ZMod D.q₁)
    · rw [ite_eq_left ⟨h_row, hcond.1, hcond.2⟩, ite_eq_left hcond, h_b]
      ring
    · rw [ite_eq_right (fun h ↦ hcond ⟨h.2.1, h.2.2⟩), ite_eq_right hcond, cast_offWeight]
      ring
  rw [Finset.sum_congr rfl fun σ hσ ↦ h_term σ hσ, sum_add_distrib, sum_const, nsmul_eq_mul]
  congr 1
  by_cases hf : f ∣ e
  · simp only [hf, true_and, and_true, ← sum_filter, sum_const, nsmul_eq_mul,
      D.card_filter_exists_bPlaces (p ^ e)]
    split_ifs <;> simp
  · simp [hf]

/-- The contribution of one integer `ν` to the sum of the averaged intrinsic prime sums
`D.primeSum D.a σ` over the `a`-places `σ ∈ D.aPlaces`. -/
lemma sum_aPlaces_primeSum_term (ν : ℕ) :
    ∑ σ ∈ D.aPlaces,
        avgOverPrimesAbove kBase ν.minFac (fun q ↦
          (if IsPrimePow ν then
            2 * P.localWeight q (padicValNat ν.minFac ν) * Real.log ν.minFac
          else 0) *
            ((D.a : ℝ) / ν - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺) =
      #D.aPlaces * (lambdaMixed kBase P.quadChar ν * ((D.a : ℝ) / ν - D.a / D.x₁ : ℝ)⁺) +
        (#D.bPlaces : ℝ) / Module.finrank ℚ kBase *
          (lambdaRayResidueClass kBase P.quadChar P.q₀ ν * ((D.a : ℝ) / ν - D.a / D.x : ℝ)⁺ -
            lambdaRayResidueClass kBase P.quadChar P.q₀ ν * ((D.a : ℝ) / ν - D.a / D.x₁ : ℝ)⁺) := by
  by_cases hpp : IsPrimePow ν
  · obtain ⟨p, e, hp_prime, he_pos, rfl⟩ := hpp
    have hp : p.Prime := hp_prime.nat_prime
    have he : e ≠ 0 := he_pos.ne'
    have hpp' : IsPrimePow (p ^ e) := ⟨p, e, hp_prime, he_pos, rfl⟩
    have hmin : (p ^ e).minFac = p := hp.pow_minFac he
    have hval : padicValNat p (p ^ e) = e := by
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.padicValNat_def]
      exact Nat.multiplicity_prime_pow (p := p) e
    simp only [hmin, hpp', ite_true, hval]
    have h_swap :
        ∑ σ ∈ D.aPlaces,
            avgOverPrimesAbove kBase p (fun q ↦
              (2 * P.localWeight q e * Real.log p) *
                ((D.a : ℝ) / (p ^ e : ℕ) - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) (p ^ e) σ)⁺) =
          avgOverPrimesAbove kBase p (fun q ↦
            (2 * P.localWeight q e * Real.log p) *
              ∑ σ ∈ D.aPlaces,
                ((D.a : ℝ) / (p ^ e : ℕ) - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) (p ^ e) σ)⁺) := by
      simp only [avgOverPrimesAbove, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [h_swap]
    let g₁ : FinPlace kBase → ℝ := fun q ↦
      (#D.aPlaces * ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺) *
        (2 * P.localWeight q e * Real.log p)
    let g₂ : FinPlace kBase → ℝ := fun q ↦
      if ((p ^ e : ℕ) : ZMod P.q₀) = 1 then
        (#D.bPlaces * (((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x : ℝ)⁺ -
          ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺)) *
          (if q.asIdeal.inertiaDeg ℤ ∣ e then 2 * P.localWeight q e * Real.log p else 0)
      else 0
    have h_eq :
        (fun q : FinPlace kBase ↦
            (2 * P.localWeight q e * Real.log p) *
              ∑ σ ∈ D.aPlaces,
                ((D.a : ℝ) / (p ^ e : ℕ) -
                  D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) (p ^ e) σ)⁺) = g₁ + g₂ := by
      funext q
      rw [Pi.add_apply, D.sum_aPlaces_posPart_partnerWeightAtDeg hp he]
      dsimp only [g₁, g₂]
      by_cases h1 : ((p ^ e : ℕ) : ZMod P.q₀) = 1 <;> by_cases h2 : q.asIdeal.inertiaDeg ℤ ∣ e
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_left h1, ite_eq_right h2]; ring
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1]; ring
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1]; ring
    rw [h_eq, avgOverPrimesAbove_add]
    have h_avg1 : avgOverPrimesAbove kBase p g₁ =
        #D.aPlaces * (lambdaMixed kBase P.quadChar (p ^ e) *
          ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺) := by
      dsimp only [g₁]
      rw [avgOverPrimesAbove_const_mul, P.avgOverPrimesAbove_localWeight_eq_lambdaMixed hp he]
      ring
    have h_avg2 : avgOverPrimesAbove kBase p g₂ =
        (#D.bPlaces : ℝ) / Module.finrank ℚ kBase *
          (lambdaRayResidueClass kBase P.quadChar P.q₀ (p ^ e) *
              ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x : ℝ)⁺ -
            lambdaRayResidueClass kBase P.quadChar P.q₀ (p ^ e) *
              ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺) := by
      by_cases h1 : ((p ^ e : ℕ) : ZMod P.q₀) = 1
      · have hg2 : g₂ = fun q ↦
            (#D.bPlaces * (((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x : ℝ)⁺ -
              ((D.a : ℝ) / (p ^ e : ℕ) - D.a / D.x₁ : ℝ)⁺)) *
              (if q.asIdeal.inertiaDeg ℤ ∣ e then 2 * P.localWeight q e * Real.log p else 0) := by
          funext q; dsimp only [g₂]; rw [ite_eq_left h1]
        rw [hg2, avgOverPrimesAbove_const_mul,
          P.avgOverPrimesAbove_localWeight_ite_dvd_eq_lambdaRayResidueClass hp he h1]
        ring
      · have hg2 : g₂ = 0 := by funext q; dsimp only [g₂]; rw [ite_eq_right h1]; rfl
        have h0 : lambdaRayResidueClass kBase P.quadChar P.q₀ (p ^ e) = 0 := by
          rw [lambdaRayResidueClass, ite_eq_right h1]
        rw [hg2, h0]
        simp [avgOverPrimesAbove]
    rw [h_avg1, h_avg2]
  · have h_mix : lambdaMixed kBase P.quadChar ν = 0 := by
      rw [lambdaMixed, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp,
        vonMangoldtRay_eq_zero_of_not_isPrimePow kBase P.quadChar hpp]
      simp
    have h_ray : lambdaRayResidueClass kBase P.quadChar P.q₀ ν = 0 := by
      simp [lambdaRayResidueClass, vonMangoldtK_eq_zero_of_not_isPrimePow kBase hpp,
        vonMangoldtRay_eq_zero_of_not_isPrimePow kBase P.quadChar hpp]
    simp [hpp, h_mix, h_ray, avgOverPrimesAbove]

/-- The sum over the `a`-places `τ` of the averaged intrinsic prime sums `D.primeSum D.a τ` is `a`
times the remainders `(#Φ_b / [kBase : ℚ]) (R_{k,η,q₀}(x) - R_{k,η,q₀}(x₁)) + #Φ_a R_0(x₁)` plus
`a` times the main terms `#Φ_a (log x₁ + c₀) + (#Φ_b / [kBase : ℚ]) log (x / x₁) / h_{q₀}`. -/
lemma sum_aPlaces_primeSum :
    ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      D.a * ((#D.bPlaces : ℝ) / Module.finrank ℚ kBase *
            (primeRemainderRay kBase P.quadChar P.q₀ D.x -
              primeRemainderRay kBase P.quadChar P.q₀ D.x₁) +
          #D.aPlaces * primeRemainderMixed kBase P.quadChar D.x₁) +
        D.a * (#D.aPlaces * (D.logX₁ + (logDerivMixed kBase P.quadChar 1).re) +
          (#D.bPlaces : ℝ) / Module.finrank ℚ kBase *
            ((D.logX - D.logX₁) / cycloRelDeg kBase P.q₀)) := by
  simp only [primeSum_eq_avg_localWeight]
  rw [sum_comm, sum_congr rfl fun n _ ↦ D.sum_aPlaces_primeSum_term n]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_lambdaMixed_mul_posPart (k := kBase) P.quadChar D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    sum_lambdaRayResidueClass_mul_posPart (k := kBase) P.quadChar (q := P.q₀) D.a (exp_pos D.logX)
      D.le_of_hasLogBound,
    sum_lambdaRayResidueClass_mul_posPart (k := kBase) P.quadChar (q := P.q₀) D.a (exp_pos D.logX₁)
      D.le_of_hasLogBound,
    log_exp D.logX, log_exp D.logX₁]
  ring

/-- The sum of `log κ(τ)` over all `D.f` places `τ` is `f log (a / x₁) - #Φ_b log (x / x₁)`. This
holds since the weight `κ = D.weight` is `a / x` on the set `Φ_b = D.bPlaces` of `b`-places and
`a / x₁` elsewhere. -/
lemma sum_log_weight :
    ∑ τ : D.Φ, log (D.weight τ) = D.f * (log D.a - D.logX₁) - #D.bPlaces * (D.logX - D.logX₁) := by
  have h_log (τ : D.Φ) :
      log (D.weight τ) = log D.a - D.logX₁ - if τ ∈ D.bPlaces then D.logX - D.logX₁ else 0 := by
    rw [cast_weight]
    split_ifs <;> simp [log_div, (HasLogBound.pos D).ne']
  simp [h_log, sum_sub_distrib, mul_sub]

/-- Let `s_main = D.mainPrimeSum = a (log a - f⁻¹ ∑_τ log κ(τ) + c₀)`, the sum running over all `f`
places with weights `κ = D.weight`. Then `#Φ_a s_main` equals
`a (#Φ_a (log x₁ + c₀) + (#Φ_b / [kBase : ℚ]) log (x / x₁) / h_{q₀})`, the main term of the sum
of `D.primeSum a τ` over `τ ∈ Φ_a` in `sum_aPlaces_primeSum`. -/
lemma card_aPlaces_mul_mainPrimeSum :
    #D.aPlaces * D.mainPrimeSum =
      D.a * (#D.aPlaces * (D.logX₁ + (logDerivMixed kBase P.quadChar 1).re) +
        (#D.bPlaces : ℝ) / Module.finrank ℚ kBase *
          ((D.logX - D.logX₁) / cycloRelDeg kBase P.q₀)) := by
  have ha_ne : (#D.aPlaces : ℝ) ≠ 0 := by
    rw [card_aPlaces]
    exact (HasLogBound.pos D).ne'
  have h_deg : (D.f : ℝ) = #D.aPlaces * ((Module.finrank ℚ kBase : ℝ) * cycloRelDeg kBase P.q₀) := by
    have h1 : D.f = #D.aPlaces * (Module.finrank (abelianSubfield kBase) kBase * P.q₀.totient) := by
      rw [f_eq_card_aPlaces_mul]; ring
    rw [← P.finrank_mul_cycloRelDeg_q₀] at h1
    exact_mod_cast h1
  have h_k_ne : (Module.finrank ℚ kBase : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h_h_ne : (cycloRelDeg kBase P.q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (cycloRelDeg_pos kBase P.q₀).ne'
  rw [mainPrimeSum, sum_log_weight, h_deg]
  field_simp [ha_ne, h_k_ne, h_h_ne]
  ring

/-- **Intrinsic total remainder formula** (`thm:totalrem`, Theorem R eq. (1)):
`D.totalRemainder = a * ((#Φ_b / [kBase : ℚ]) * (R_{k,η,q₀}(x) - R_{k,η,q₀}(x₁)) + #Φ_a * R_0(x₁))`. -/
lemma totalRemainder_eq :
    D.totalRemainder =
      D.a * ((#D.bPlaces : ℝ) / Module.finrank ℚ kBase *
            (primeRemainderRay kBase P.quadChar P.q₀ D.x -
              primeRemainderRay kBase P.quadChar P.q₀ D.x₁) +
          #D.aPlaces * primeRemainderMixed kBase P.quadChar D.x₁) := by
  rw [totalRemainder, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_aPlaces_primeSum,
    card_aPlaces_mul_mainPrimeSum, add_sub_cancel_right]

/-- For `0 ≤ y ≤ a = D.a`, `n ≥ 1`, and a prime ideal `q` of `kBase`, the intrinsic local term
`(2 * P.localWeight q e * log p) * (y / n - partnerWeightAtDeg f(q) n σ)₊` is at most
`2 y Λ(n) / n` for `n ≤ x₁`, and `0` for `n > x₁`. -/
lemma localWeight_mul_posPart_partnerWeightAtDeg_le_ite {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a)
    (σ : D.Φ) {n : ℕ} (hn : 0 < n) (q : FinPlace kBase) :
    (if IsPrimePow n then
        2 * P.localWeight q (padicValNat n.minFac n) * Real.log n.minFac
      else 0) * (y / n - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n σ : ℝ)⁺ ≤
      if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  by_cases h_mem : n ∈ Ioc 0 ⌊D.x₁⌋₊
  · rw [ite_eq_left h_mem]
    have h_part : (y / n - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n σ : ℝ)⁺ ≤ y / n :=
      sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    have h_wt_le :
        (if IsPrimePow n then
            2 * P.localWeight q (padicValNat n.minFac n) * Real.log n.minFac
          else 0) ≤ 2 * ArithmeticFunction.vonMangoldt n := by
      rw [ArithmeticFunction.vonMangoldt_apply]
      by_cases hpp : IsPrimePow n
      · rw [ite_eq_left hpp, ite_eq_left hpp]
        have h_log_nn : 0 ≤ Real.log (n.minFac : ℝ) :=
          Real.log_nonneg (mod_cast (Nat.minFac_prime hpp.ne_one).one_le)
        calc 2 * P.localWeight q (padicValNat n.minFac n) * Real.log n.minFac
            ≤ 2 * 1 * Real.log n.minFac := by gcongr; exact P.localWeight_le_one q _
          _ = 2 * Real.log n.minFac := by ring
      · rw [ite_eq_right hpp, ite_eq_right hpp, mul_zero]
    calc _ ≤ 2 * ArithmeticFunction.vonMangoldt n * (y / n) :=
          mul_le_mul h_wt_le h_part (posPart_nonneg _) (by positivity)
      _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by ring
  · rw [ite_eq_right h_mem]
    have hxn : D.x₁ ≤ n := (Nat.lt_of_floor_lt (by simpa [hn] using h_mem)).le
    have h_wt : D.a / D.x₁ ≤ D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n σ := by
      rw [partnerWeightAtDeg]
      split_ifs
      · rw [cast_natB, ← show D.a / D.x = D.b by rw [cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX)]]
        exact D.le_of_hasLogBound
      · rw [cast_offWeight]
    have h_le : y / n ≤ D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n σ :=
      calc y / n ≤ D.a / D.x₁ := by gcongr
        _ ≤ D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n σ := h_wt
    rw [posPart_eq_zero.2 (sub_nonpos.2 h_le), mul_zero]

/-- For `0 ≤ y ≤ a = D.a` and every place `τ` (an element of `D.Φ`) the averaged intrinsic prime sum
`D.primeSum y τ` is at most `2 y (log x₁ + 1)`, as only `n ≤ x₁` count. -/
lemma primeSum_le {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ≤ 2 * y * (D.logX₁ + 1) := by
  have h_log : log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (log_le_iff_le_exp (mod_cast Nat.floor_pos.2 (D.le_of_hasLogBound : 1 ≤ D.x₁))).2
      (Nat.floor_le (exp_nonneg _))
  have h_term (n : ℕ) (hn : n ∈ Icc 1 D.a) :
      avgOverPrimesAbove kBase n.minFac (fun q ↦
        (if IsPrimePow n then
          2 * P.localWeight q (padicValNat n.minFac n) * Real.log n.minFac
        else 0) *
          (y / n - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n τ)⁺) ≤
        if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
    by_cases hpp : IsPrimePow n
    · have hmin : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
      calc avgOverPrimesAbove kBase n.minFac (fun q ↦
              (if IsPrimePow n then
                2 * P.localWeight q (padicValNat n.minFac n) * Real.log n.minFac
              else 0) *
                (y / n - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n τ)⁺)
          ≤ avgOverPrimesAbove kBase n.minFac (fun _ ↦
              if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0) :=
            avgOverPrimesAbove_mono kBase n.minFac fun q _ ↦
              D.localWeight_mul_posPart_partnerWeightAtDeg_le_ite hy hya τ (mem_Icc.1 hn).1 q
        _ = if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 :=
            avgOverPrimesAbove_const kBase hmin _
    · simp only [hpp, ite_false, zero_mul, avgOverPrimesAbove, mul_zero, sum_const_zero]
      split_ifs <;> positivity
  calc D.primeSum y τ
      = ∑ n ∈ Icc 1 D.a, avgOverPrimesAbove kBase n.minFac fun q ↦
          (if IsPrimePow n then
            2 * P.localWeight q (padicValNat n.minFac n) * Real.log n.minFac
          else 0) *
            (y / n - D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) n τ)⁺ :=
        D.primeSum_eq_avg_localWeight y τ
    _ ≤ ∑ n ∈ Icc 1 D.a,
          if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 :=
        sum_le_sum h_term
    _ ≤ ∑ n ∈ Ioc 0 ⌊D.x₁⌋₊, 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by
        rw [sum_ite_mem]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ ↦ by positivity
    _ ≤ 2 * y * (D.logX₁ + 1) := by grw [← mul_sum, sum_vonMangoldt_div_le, h_log]

/-- For `0 ≤ y ≤ a` and every place `τ` the averaged intrinsic prime sum `D.primeSum y τ` lies
between `0` and `y log b`. -/
lemma primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ∈ Set.Icc 0 (y * D.logB) := by
  have h_scale : 2 * (D.logX₁ + 1) ≤ D.logB := D.le_of_hasLogBound
  rw [D.primeSum_eq_avg_localWeight y τ]
  refine ⟨sum_nonneg fun n _ ↦ avgOverPrimesAbove_nonneg kBase n.minFac fun q ↦
      mul_nonneg (by
        split_ifs with hpp
        · have hlog : 0 ≤ Real.log (n.minFac : ℝ) :=
            Real.log_nonneg (mod_cast (Nat.minFac_prime hpp.ne_one).one_le)
          have hwt := P.localWeight_nonneg q (padicValNat n.minFac n)
          positivity
        · exact le_rfl)
        (posPart_nonneg _),
    ?_⟩
  rw [← D.primeSum_eq_avg_localWeight y τ]
  grw [D.primeSum_le hy hya]
  nlinarith

/-- For an integer `y ≤ a` the quantity `s_∞(y) = D.jetSize y = log y! + y log (M / Ω)` satisfies
`20 y log b ≤ s_∞(y) ≤ 25 y log b`. Here `M = D.M = p₀ p₁` is the principal level, a product of two
primes in `[b¹⁰, b¹¹]`, `Ω = P.bigOmega D.towerExp = exp P.colmezConst * (2π / rd_E)`, and
`log b = D.logB`. -/
lemma jetSize_mem_Icc {y : ℕ} (hya : y ≤ D.a) :
    D.jetSize y ∈ Set.Icc (20 * y * D.logB) (25 * y * D.logB) := by
  have h_fact : log y.factorial ≤ y * (2 * D.logB) := by
    have ha : (D.a : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
    calc log y.factorial ≤ log ((D.b ^ 2) ^ y) := by
          gcongr
          grw [Nat.factorial_le_pow, Nat.cast_pow, hya, ha]
      _ = y * (2 * D.logB) := by simp
  obtain ⟨h_log_lower, h_log_upper⟩ :
      log (D.M / P.bigOmega D.towerExp) ∈ Set.Icc (20 * D.logB) (23 * D.logB) :=
    D.log_M_div_bigOmega_mem_Icc
  have h_lower : y * (20 * D.logB) ≤ y * log (D.M / P.bigOmega D.towerExp) := by gcongr
  have h_upper : y * log (D.M / P.bigOmega D.towerExp) ≤ y * (23 * D.logB) := by gcongr
  rw [jetSize]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

/-- For a place `τ` of weight `y = D.weight τ`, the difference `s_∞(y) - s_fin(y, τ)` lies between
`19 y log b` and `25 y log b`. -/
lemma jetSize_sub_primeSum_mem_Icc (τ : D.Φ) :
    D.jetSize (D.weight τ) - D.primeSum (D.weight τ) τ ∈
      Set.Icc (19 * D.weight τ * D.logB) (25 * D.weight τ * D.logB) := by
  have hκa : (D.weight τ : ℝ) ≤ D.a := D.le_of_hasLogBound
  obtain ⟨h_jet_lower, h_jet_upper⟩ : D.jetSize (D.weight τ) ∈
      Set.Icc (20 * D.weight τ * D.logB) (25 * D.weight τ * D.logB) :=
    D.jetSize_mem_Icc (mod_cast hκa)
  obtain ⟨h_prime_lower, h_prime_upper⟩ :
      D.primeSum (D.weight τ) τ ∈ Set.Icc 0 (D.weight τ * D.logB) :=
    D.primeSum_mem_Icc (Nat.cast_nonneg _) hκa τ
  constructor <;> linarith

/-- The direction amount `D.directionAmount = ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all `f`
places with weights `κ`, lies between `19 b #Φ_a` and `25 f b log b`. -/
lemma directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc (19 * D.b * #D.aPlaces) (25 * D.f * D.b * D.logB) := by
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  constructor
  · -- On the `b`-places `κ = b`, and there are at least `#Φ_a / log b` of them.
    calc 19 * D.b * #D.aPlaces ≤ 19 * D.b * (#D.bPlaces * D.logB) := by
          grw [card_aPlaces, D.towerDeg_le_card_bPlaces_mul]
      _ = ∑ τ ∈ D.bPlaces, 19 * D.weight τ * D.logB := by
        simp +contextual [D.weight_eq, ← D.exp_logB, mul_left_comm, mul_assoc]
      _ ≤ ∑ τ : D.Φ, 19 * D.weight τ * D.logB := sum_le_univ_sum_of_nonneg fun τ ↦ by positivity
      _ ≤ D.directionAmount := sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).1
  · calc D.directionAmount ≤ ∑ τ : D.Φ, 25 * D.weight τ * D.logB :=
          sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).2
      _ ≤ ∑ _τ : D.Φ, 25 * D.b * D.logB := by
          gcongr with τ
          exact D.weight_le_b τ
      _ = 25 * D.f * D.b * D.logB := by simp [mul_assoc, mul_left_comm]

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` is at least `19 x⁴ f a`. Here
`m ∈ [√x, 2 √x]` is the number of theta lifts, `k = r + 1 - m` is the rank of the source
(`r ∈ [x⁵, 3 x⁵]` that of the target), `x` is the first cut-off, `b` is the weight on `D.bPlaces`
and `a = x b`. -/
lemma le_mainAmount : 19 * D.x ^ 4 * D.f * D.a ≤ D.mainAmount := by
  -- The first step is an inequality between products of the parameters, compared by logarithms.
  have h_log : D.x ^ 4 * D.f * D.a ≤ D.m * D.k * (D.b * towerDeg D.towerExp) := D.le_of_hasLogBound
  calc 19 * D.x ^ 4 * D.f * D.a
      = 19 * (D.x ^ 4 * D.f * D.a) := by ring
    _ ≤ 19 * (D.m * D.k * (D.b * towerDeg D.towerExp)) := by linarith
    _ = D.m * D.k * (19 * D.b * towerDeg D.towerExp) := by ring
    _ ≤ D.mainAmount := by grw [mainAmount, ← D.card_aPlaces, D.directionAmount_mem_Icc.1]

/-- The main amount `D.mainAmount` is nonnegative. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := le_trans (by positivity) D.le_mainAmount

end Data

end New

end
