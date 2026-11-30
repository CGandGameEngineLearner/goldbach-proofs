import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import Lib.Shimura.AbelianScheme.FormalPoint
import New.Derivatives.Sharpness.OneCopyLevelSections
import New.Derivatives.Vacuum.CubicalHeightDivisor
import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Vacuum.PrincipalThetaMarking
import New.Derivatives.Vacuum.ProjectiveSignedThetaDivisor
import New.Derivatives.Vacuum.RelativeThetaJacobian
import New.Derivatives.Vacuum.StageConjugateBound
import New.Derivatives.Vacuum.ThetaModelFrame
import New.Derivatives.Vacuum.ThetaModelSplitPrimes

/-!
# General-`k` `ERH.ThetaModel` from the host theta frame and stage cubical section

Constructs `ERH.ThetaModel P s` for EVERY totally real number field `k` directly from:
1. ONE host theta frame `T : ERH.HostTheta P` on `P.F = k(√-δ)` (independent of stage `s`),
   satisfying host integrality `T.IsIntegralAt p` at good primes (Team E5: `erh-19`/`erh-5`/`erh-32`)
   and host `T.HasSplitUnitAt p` at completely split primes (supplied by ONE host
   `OrdinaryFrameChart` on `P.F`, Team E5 + Team E6: `erh-10`/`erh-6`);
2. the stage cubical section package (`PrincipalThetaModel` / `CubicalFibreModel` + `SignedCharts`
   + `ReducedThetaStructure` + `ParallelogramLaw` + `reduced_ne_zero`, Teams E5, E6, E7, E8);
3. the split-level section matrices `MarkedLevelSections` (`OneCopyLevelSections.lean`, Teams E5, E7).

## General-`k` field table for `ERH.ThetaModel P s` (`PhysicalThetaTransport.lean:705`)

* **`torsion_readings` (Field 5) & `ThetaModelSection.vacuum_eq`:** proved unconditionally from the
  section package via `sectionScalar` + `sectionScalar_primitive_and_torsion_readings` (over ANY
  field `L` with embedding `σ : L →+* ℂ`, extracting the unique primitive scalar `a` with
  `chart.sectionFunction S = a • entireTheta vacElem`, discharging `torsion_readings`, primitivity,
  and `ThetaModelSection.vacuum_eq` simultaneously).
* **`upper` (Field 2):** proved for every stage `s`, rank `n`, and standard space `V` from ONE host
  frame `T : ERH.HostTheta P` (`T.IsIntegralAt p` at good `p`) via `ERH.HostTheta.thetaModel_upper`
  (`RelativeThetaUpper.lean`, Team E5: `erh-32`).
* **`split_unit` (Field 4) & `hX_lin`:** proved for every stage `s` and every completely split
  prime `p` from ONE host `T.HasSplitUnitAt p` (independent of `s`, supplied by ONE host
  `OrdinaryFrameChart` via `hasSplitUnitAt_of_ordinaryFrameChart`) + unit stage profile `t` via
  `ERH.HostTheta.splitUnit_tower` (eliminating per-stage `OrdinaryFrameChart` on `P.E s` and
  deriving `hJ₀` automatically from `P.exists_gt_prime_splitsCompletely_E`).
* **`level` (Field 3):** proved for every stage `s` and any copy count `t` (in particular `t = 12`)
  directly from `ERH.SplitUnitAt` + EITHER `MarkedLevelSections` (`OneCopyLevelSections.lean`,
  Teams E5/E7) OR 1-copy upper+lower integrality/monomial surjectivity via
  `ERH.SplitUnitAt.{span_jetTrunc_modDatum_eq_of_oneCopy,span_jetTrunc_modDatum_ge_of_oneCopy_surj}`.
* **`frame` (Field 1):** unread by all downstream consumers (`#1763`); rank-1 `frame(i)` is proved
  from EITHER étale coordinates at the origin on the cubical model
  (`exists_frame_one_of_signedCharts_etaleChart`, constructing `x_K` via
  `FormalPoint.existsUnique_formalPoint_of_coords` and proving `hread` via 1-variable uniqueness),
  OR a `K`-rational formal point + basis germ (`exists_frame_one_of_signedCharts_formalPoint`,
  eliminating `frame_one` in `thetaModelSection_ofHostThetaAndPrincipalModel_of_formalPoint`), OR
  host-section translate Taylor series (`ERH.HostTheta.exists_frame_one_of_hostSection_taylor`,
  zero schemes); all higher ranks `n > 1` of `frame(i)`, all of `frame(ii)`
  (`exists_ofHostThetaAndSection` / `exists_thetaModel_of_hostTheta_and_geometricSection`, zero
  `frame_two`, `hζ`, `htK`, and automatic principalization via `PrincipalThetaMarking`), and all of
  `frame(iii)` are derived automatically via `ThetaModelFrame` and `ThetaModelSplitPrimes`.

Next consumer: `New.Derivatives.Vacuum.StandardDataProducts` (live on `Main.lean` closure) and
`New.Reduction.EndpointInputs.main_of_thetaModel_cubicalSections`.
-/

open CategoryTheory AlgebraicGeometry NumberField ComplexConjugate MvPowerSeries

noncomputable section

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ### 1. General-`k` completely split primes and distinct roots of unity -/

/-- For every totally real field `k` and every stage `s`, a prime `p` that splits completely in
`P.E s` cannot divide `P.q₁ s`. -/
theorem not_dvd_q₁_of_splitsCompletely (P : Parameters k) (s : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hspl : SplitsCompletely (P.E s) p) : ¬ p ∣ P.q₁ s := by
  intro h_dvd
  obtain ⟨w, hw_mem⟩ := New.FinPlace.exists_natCast_mem (P.E s) p
  have hζ : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := isPrimitiveRoot_zeta
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨i, hi, _⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := P.E s)
    have hs : (1 - i) ^ 2 = -2 * i := by linear_combination hi
    have hm_in : 1 - i ∈ w.asIdeal :=
      w.isPrime.mem_of_pow_mem 2 (hs ▸ w.asIdeal.mul_mem_right i (neg_mem hw_mem))
    apply hspl.notMem_sq hw_mem
    have heq : (2 : 𝓞 (P.E s)) = i * (1 - i) ^ 2 := by rw [hs]; linear_combination 2 * hi
    change (2 : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2
    rw [heq]
    exact (w.asIdeal ^ 2).mul_mem_left i (Ideal.pow_mem_pow hm_in 2)
  · obtain ⟨m, hm⟩ := h_dvd
    have hm_ne : m ≠ 0 := fun h0 ↦ (NeZero.ne (P.q₁ s)) (by simp [hm, h0])
    let η_E : P.E s := (P.ζ s) ^ m
    have hη_prim : IsPrimitiveRoot η_E p := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨?_, fun l hl ↦ ?_⟩
      · dsimp only [η_E]
        rw [← pow_mul, mul_comm, ← hm, hζ.pow_eq_one]
      · dsimp only [η_E] at hl
        rw [← pow_mul] at hl
        have hdvd := hζ.dvd_of_pow_eq_one (m * l) hl
        rw [hm, mul_comm p m] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hm_ne) hdvd
    have hη_int : IsIntegral ℤ η_E := by
      refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero, ?_⟩
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hη_prim.pow_eq_one]
    let η : 𝓞 (P.E s) := ⟨η_E, hη_int⟩
    have hη_pow : η ^ p = 1 :=
      Subtype.ext (by change η_E ^ p = 1; exact hη_prim.pow_eq_one)
    have hη_ne1 : η ≠ 1 := fun h1 ↦ by
      have h1' : η_E = 1 := congrArg Subtype.val h1
      exact hp.out.ne_one (Nat.dvd_one.1 (hη_prim.dvd_of_pow_eq_one 1 (by simpa using h1')))
    have h_char : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := by
      refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact hw_mem
    have h_sub_mem : 1 - η ∈ w.asIdeal := by
      apply w.isPrime.mem_of_pow_mem p
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, map_one]
      have hfro : (1 - Ideal.Quotient.mk w.asIdeal η) ^ p =
          1 ^ p - (Ideal.Quotient.mk w.asIdeal η) ^ p := sub_pow_char _ _
      rw [hfro, one_pow, ← map_pow, hη_pow, map_one, sub_self]
    -- Factor `X ^ p - 1 = ∏ j ∈ Finset.range p, (X - C (η_E ^ j))` in `Polynomial (P.E s)`.
    have h_poly_E : (Polynomial.X : Polynomial (P.E s)) ^ p - 1 =
        ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (η_E ^ j)) := by
      have h_cop : Set.Pairwise (Finset.range p : Set ℕ) fun a b ↦
          IsCoprime (Polynomial.X - Polynomial.C (η_E ^ a)) (Polynomial.X - Polynomial.C (η_E ^ b)) := by
        intro a ha b hb hab
        have hne : η_E ^ a ≠ η_E ^ b := fun heq ↦
          hab (hη_prim.injOn_pow (Finset.mem_coe.1 ha) (Finset.mem_coe.1 hb) heq)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne))
      have h_dvd_p : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (η_E ^ j))) ∣
          (Polynomial.X : Polynomial (P.E s)) ^ p - 1 := by
        refine Finset.prod_dvd_of_coprime h_cop fun j _ ↦ ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm, pow_mul,
          hη_prim.pow_eq_one, one_pow, sub_self]
      have hP_monic : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (η_E ^ j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hP_deg : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (η_E ^ j))).natDegree = p := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one]
      have hQ_monic : ((Polynomial.X : Polynomial (P.E s)) ^ p - 1).Monic :=
        Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero
      have hQ_deg : ((Polynomial.X : Polynomial (P.E s)) ^ p - 1).natDegree = p := by
        simpa using Polynomial.natDegree_X_pow_sub_C (R := P.E s) (n := p) (a := (1 : P.E s))
      obtain ⟨R, hR⟩ := h_dvd_p
      have hR_ne : R ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hR, h0, mul_zero])
      have hR_deg : R.natDegree = 0 := by
        have hdeg := congrArg Polynomial.natDegree hR
        rw [Polynomial.natDegree_mul hP_monic.ne_zero hR_ne, hQ_deg, hP_deg] at hdeg
        omega
      have hR_monic : R.Monic := hP_monic.of_mul_monic_left (hR ▸ hQ_monic)
      have hR_one : R = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
        have hlc : R.leadingCoeff = 1 := hR_monic
        rw [Polynomial.leadingCoeff, hR_deg] at hlc
        rw [hlc, map_one]
      rw [hR, hR_one, mul_one]
    have hp_eq_E : (p : P.E s) = ∏ j ∈ Finset.Ico 1 p, (1 - η_E ^ j) := by
      have hp_pos : 0 < p := hp.out.pos
      have h_split : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (η_E ^ j))) =
          (Polynomial.X - 1) * ∏ j ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (η_E ^ j)) := by
        have h_eq_set : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h_eq_set, Finset.prod_insert (by simp)]
        simp
      have h_lhs_fac : (Polynomial.X : Polynomial (P.E s)) ^ p - 1 =
          (Polynomial.X - 1) * ∑ j ∈ Finset.range p, Polynomial.X ^ j := by
        rw [mul_comm, geom_sum_mul]
      have h_cancel : ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial (P.E s)) ^ j =
          ∏ j ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (η_E ^ j)) :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : P.E s)) (by
          rw [map_one, ← h_lhs_fac, ← h_split]; exact h_poly_E)
      have h_ev := congrArg (Polynomial.evalRingHom (1 : P.E s)) h_cancel
      simp only [map_sum, map_prod, map_sub, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] at h_ev
      exact h_ev
    have hp_eq : (p : 𝓞 (P.E s)) = ∏ j ∈ Finset.Ico 1 p, (1 - η ^ j) := by
      apply RingOfIntegers.coe_injective
      rw [map_natCast, map_prod, hp_eq_E]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_sub, map_one, map_pow]
      rfl
    have h_fac_mem (j : ℕ) : 1 - η ^ j ∈ w.asIdeal := by
      have h_eq : 1 - η ^ j = (1 - η) * ∑ i ∈ Finset.range j, η ^ i := by
        rw [mul_comm, geom_sum_mul_neg]
      rw [h_eq]
      exact w.asIdeal.mul_mem_right _ h_sub_mem
    have h_prod_mem : ∀ S : Finset ℕ, (∏ j ∈ S, (1 - η ^ j)) ∈ w.asIdeal ^ S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Ideal.mul_mem_mul (h_fac_mem a) ih
    have hp_in_pow : (p : 𝓞 (P.E s)) ∈ w.asIdeal ^ (p - 1) := by
      rw [hp_eq]
      have hcard : (Finset.Ico 1 p).card = p - 1 := by simp
      rw [← hcard]
      exact h_prod_mem (Finset.Ico 1 p)
    have hp_ge3 : 3 ≤ p := by
      have := hp.out.two_le; omega
    have hpow_le : w.asIdeal ^ (p - 1) ≤ w.asIdeal ^ 2 :=
      Ideal.pow_le_pow_right (by omega)
    exact hspl.notMem_sq hw_mem (hpow_le hp_in_pow)

/-- The difference of two distinct `N`-th roots of unity in `ℂ` has `p`-adic norm `1` whenever
`¬ p ∣ N`. -/
lemma norm_iota_sub_eq_one_of_pow_eq_one {p N : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hN : ¬ p ∣ N) {ζ₁ ζ₂ : ℂ} (h1 : ζ₁ ^ N = 1) (h2 : ζ₂ ^ N = 1) (hne : ζ₁ ≠ ζ₂) :
    ‖ιₚ (ζ₁ - ζ₂)‖ = 1 := by
  have hN_ne : N ≠ 0 := fun h0 ↦ hN (h0 ▸ dvd_zero p)
  have hζ₁_norm : ‖ιₚ ζ₁‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN_ne).1 (by rw [← norm_pow, ← map_pow, h1, map_one, norm_one])
  have hζ₂_norm : ‖ιₚ ζ₂‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN_ne).1 (by rw [← norm_pow, ← map_pow, h2, map_one, norm_one])
  have hζ₁_ne : ζ₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hN_ne] at h1; exact zero_ne_one h1
  let η : ℂ := ζ₂ * ζ₁⁻¹
  have hη_pow : η ^ N = 1 := by rw [mul_pow, inv_pow, h1, h2, inv_one, mul_one]
  have hη_ne1 : η ≠ 1 := fun h ↦ hne (by
    have h' := congrArg (· * ζ₁) h
    simp only [η, inv_mul_cancel_right₀ hζ₁_ne, one_mul] at h'
    exact h'.symm)
  have hη_norm : ‖ιₚ η‖ = 1 := by
    rw [show η = ζ₂ * ζ₁⁻¹ from rfl, map_mul, map_inv₀, norm_mul, norm_inv, hζ₂_norm, hζ₁_norm,
      inv_one, mul_one]
  have h_sum0 : ∑ j ∈ Finset.range N, η ^ j = 0 := by
    have hmul : (∑ j ∈ Finset.range N, η ^ j) * (η - 1) = 0 := by
      rw [geom_sum_mul, hη_pow, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 hη_ne1)
  have h_id : (N : ℂ) = (1 - η) * ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, η ^ i := by
    rw [Finset.mul_sum]
    have h_inner (j : ℕ) : (1 - η) * ∑ i ∈ Finset.range j, η ^ i = 1 - η ^ j := by
      rw [mul_comm, geom_sum_mul_neg]
    simp_rw [h_inner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, h_sum0, sub_zero]
  have hN_norm : ‖ιₚ (N : ℂ)‖ = 1 := by
    rw [map_natCast]
    exact (hp.out.coprime_iff_not_dvd.2 hN).norm_natCast_eq_one ℂ_[p]
  have h_dbl_le : ‖ιₚ (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, η ^ i)‖ ≤ 1 := by
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
    rw [map_pow, norm_pow, hη_norm, one_pow]
  have h_sub_le : ‖ιₚ (1 - η)‖ ≤ 1 := by
    rw [map_sub, map_one, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hη_norm])
  have h_sub_ge : 1 ≤ ‖ιₚ (1 - η)‖ := by
    have h1' := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) h_id
    rw [hN_norm, map_mul, norm_mul] at h1'
    calc (1 : ℝ) = ‖ιₚ (1 - η)‖ * ‖ιₚ (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, η ^ i)‖ := h1'
      _ ≤ ‖ιₚ (1 - η)‖ * 1 := mul_le_mul_of_nonneg_left h_dbl_le (norm_nonneg _)
      _ = ‖ιₚ (1 - η)‖ := mul_one _
  have h_fac : ζ₁ - ζ₂ = ζ₁ * (1 - η) := by
    simp only [η]; field_simp [hζ₁_ne]
  rw [h_fac, map_mul, norm_mul, hζ₁_norm, one_mul]
  exact le_antisymm h_sub_le h_sub_ge

/-! ### 2. Degree-`< p` ultrametric preservation under linear-form substitution -/

private lemma coeff_pow_eq_zero_of_degree_lt {X A : Type*} [CommSemiring A]
    {G : MvPowerSeries X A} (hG0 : constantCoeff G = 0) :
    ∀ (m : ℕ) {α : X →₀ ℕ}, α.degree < m → coeff α (G ^ m) = 0 := by
  classical
  intro m
  induction m with
  | zero => intro α hα; omega
  | succ m ih =>
    intro α hα
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1.degree + ab.2.degree = α.degree := by
      have hadd : ab.1 + ab.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      rw [← hadd]
      change ab.1.sum (fun _ k ↦ k) + ab.2.sum (fun _ k ↦ k) = (ab.1 + ab.2).sum (fun _ k ↦ k)
      exact (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
    by_cases h2 : ab.2.degree = 0
    · have hab2 : ab.2 = 0 := (Finsupp.degree_eq_zero_iff ab.2).1 h2
      rw [hab2, coeff_zero_eq_constantCoeff, hG0, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_finsuppProd_eq_zero_of_degree_lt {R X A : Type*} [CommSemiring A]
    {G : R → MvPowerSeries X A} (hG0 : ∀ r, constantCoeff (G r) = 0) (β : R →₀ ℕ) :
    ∀ {α : X →₀ ℕ}, α.degree < β.degree → coeff α (β.prod fun r k ↦ (G r) ^ k) = 0 := by
  classical
  rw [Finsupp.prod]
  change ∀ {α : X →₀ ℕ}, α.degree < ∑ r ∈ β.support, β r → coeff α (∏ r ∈ β.support, (G r) ^ β r) = 0
  generalize β.support = S
  induction S using Finset.induction_on with
  | empty => intro α hα; simp at hα
  | insert r S hr ih =>
    intro α hα
    rw [Finset.prod_insert hr, coeff_mul]
    rw [Finset.sum_insert hr] at hα
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1.degree + ab.2.degree = α.degree := by
      have hadd : ab.1 + ab.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      rw [← hadd]
      change ab.1.sum (fun _ k ↦ k) + ab.2.sum (fun _ k ↦ k) = (ab.1 + ab.2).sum (fun _ k ↦ k)
      exact (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
    by_cases h1 : ab.1.degree < β r
    · rw [coeff_pow_eq_zero_of_degree_lt (hG0 r) (β r) h1, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- Substituting `valRingCp p`-integral linear forms into a series with `valRingCp p`-integral
coefficients in degrees `< p` preserves `valRingCp p`-integrality in degrees `< p`
(with no factorial denominators). -/
lemma norm_coeff_subst_mvLinearSeries_le_one_of_lt {p : ℕ} [Fact p.Prime] {R X : Type}
    [Fintype R] [Fintype X]
    {F : MvPowerSeries R ℂ_[p]}
    (hF : ∀ β : R →₀ ℕ, β.degree < p → ‖coeff β F‖ ≤ 1)
    {c : R → X → ℂ_[p]} (hc : ∀ r x, ‖c r x‖ ≤ 1)
    {α : X →₀ ℕ} (hα : α.degree < p) :
    ‖coeff α (F.subst fun r : R ↦ linearSeries (c r))‖ ≤ 1 := by
  classical
  let G : R → MvPowerSeries X ℂ_[p] := fun r ↦ linearSeries (c r)
  have hG0 : ∀ r : R, constantCoeff (G r) = 0 := fun r ↦ constantCoeff_linearSeries (c r)
  have hG_subst : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have hG_le (r : R) (γ : X →₀ ℕ) : ‖coeff γ (G r)‖ ≤ 1 := by
    simp only [G, linearSeries, map_sum, smul_eq_C_mul, coeff_C_mul, coeff_X]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
    split_ifs
    · simpa using hc r x
    · simp
  have h_coeff : coeff α (F.subst G) =
      ∑ β ∈ (Finsupp.finite_of_degree_le α.degree).toFinset,
        coeff β F * coeff α (β.prod fun r k ↦ (G r) ^ k) := by
    rw [coeff_subst hG_subst,
      finsum_eq_sum_of_support_subset _ (s := (Finsupp.finite_of_degree_le α.degree).toFinset)]
    · refine Finset.sum_congr rfl fun β _ ↦ rfl
    · intro β hβ
      rw [Function.mem_support] at hβ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change β.degree ≤ α.degree
      by_contra h_gt
      push Not at h_gt
      have h0 : coeff α (β.prod fun r k ↦ (G r) ^ k) = 0 :=
        coeff_finsuppProd_eq_zero_of_degree_lt hG0 β h_gt
      exact hβ (by rw [h0, smul_zero])
  rw [h_coeff]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun β hβ ↦ ?_
  have hβ_deg : β.degree ≤ α.degree := (Set.Finite.mem_toFinset _).1 hβ
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hF β (lt_of_le_of_lt hβ_deg hα)) (norm_nonneg _)).trans ?_
  rw [one_mul, Finsupp.prod]
  exact norm_coeff_prod_le_one_of_lt β.support
    (fun r _ γ _ ↦ norm_coeff_pow_le_one_of_lt (fun γ' _ ↦ hG_le r γ') (β r) γ (by omega))
    α hα

/-! ### 3. Host `HasSplitUnitAt` → automatic stage-`s` `ERH.SplitUnitAt` for EVERY totally real `k` -/

/-- Host-level `split_unit` condition on `T : ERH.HostTheta P` at a prime `p`:
the host unit series `T.U` and host coordinates `T.Y` (over `InfinitePlace k`, independent of
stage `s`) are `valRingCp p`-integral through degree `p - 1` with unit constant term and unit
Jacobian determinant. -/
def _root_.ERH.HostTheta.HasSplitUnitAt {P : Parameters k} (T : ERH.HostTheta P)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ‖ιₚ (constantCoeff T.U)‖ = 1 ∧
  (∀ α : InfinitePlace k →₀ ℕ, α.degree < p → ‖ιₚ (coeff α T.U)‖ ≤ 1) ∧
  (∀ (ρ : InfinitePlace k) (α : InfinitePlace k →₀ ℕ), α.degree < p →
    ‖ιₚ (coeff α (T.Y ρ))‖ ≤ 1) ∧
  ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦ coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1

/-- ONE host `OrdinaryFrameChart` on `P.F` (independent of stage `s`) discharges
`T.HasSplitUnitAt p` at any odd prime `p`. -/
theorem _root_.ERH.HostTheta.hasSplitUnitAt_of_ordinaryFrameChart {P : Parameters k}
    (T : ERH.HostTheta P) (K : IntermediateField ℚ ℂ)
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    {B : Scheme.{0}} (M_F : ERH.VacuumDescent.CubicalFibreModel B)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp2 : p ≠ 2)
    (A : ERH.VacuumDescent.OrdinaryFrameChart M_F
      (U₀.map (ιₚ.comp K.val.toRingHom)) (fun ρ ↦ (Y₀ ρ).map (ιₚ.comp K.val.toRingHom))) :
    T.HasSplitUnitAt p := by
  have hsp := A.splitUnitAt (ιₚ.comp K.val.toRingHom) U₀ Y₀ hp2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [← hU₀, constantCoeff_map] using hsp.1
  · intro α hα
    simpa [← hU₀, coeff_map] using hsp.2.1 α hα
  · intro ρ α hα
    simpa [← hY₀ ρ, coeff_map] using hsp.2.2.1 ρ α hα
  · have h_mat : (Matrix.of fun ρ ρ' : InfinitePlace k ↦ coeff (Finsupp.single ρ' 1) (T.Y ρ)) =
        (Matrix.of fun ρ ρ' : InfinitePlace k ↦ coeff (Finsupp.single ρ' 1) (Y₀ ρ)).map
          K.val.toRingHom := by
      ext ρ ρ'; simp [← hY₀]
    rw [h_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hsp.2.2.2

/-- **Tower Jacobian unit theorem (every totally real `k`, every stage `s`):**
for `¬ p ∣ P.q₁ s`, if the host Jacobian `det(d(T.Y)(0))` has `p`-adic norm `1` and the stage
profile `t` has `‖ιₚ (t τ)‖ = 1` at every place `τ`, then the Jacobian determinant of
`T.towerCoord s t` has `p`-adic norm `1`. -/
theorem _root_.ERH.HostTheta.norm_det_linearPart_towerCoord_eq_one {P : Parameters k} {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_q₁ : ¬ p ∣ P.q₁ s) (ht : ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hJ : ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1) :
    ‖ιₚ (Matrix.of fun τ τ' : P.Φ s ↦
      coeff (Finsupp.single τ' 1) (T.towerCoord s t τ)).det‖ = 1 := by
  classical
  set d : ℕ := Module.finrank P.F (P.E s)
  let e : P.Φ s ≃ InfinitePlace k × Fin d := P.towerIndex s
  -- Build a row-preserving bijection `e_row : P.Φ s ≃ InfinitePlace k × Fin d`.
  have hrow_card (ρ : InfinitePlace k) :
      Fintype.card {τ : P.Φ s // P.placeRow s τ = ρ} = d := by
    rw [Fintype.card_subtype, P.card_row s ρ]
  let rowEquiv (ρ : InfinitePlace k) : {τ : P.Φ s // P.placeRow s τ = ρ} ≃ Fin d :=
    Fintype.equivFinOfCardEq (hrow_card ρ)
  let e_row : P.Φ s ≃ InfinitePlace k × Fin d :=
    { toFun := fun τ ↦ (P.placeRow s τ, rowEquiv (P.placeRow s τ) ⟨τ, rfl⟩)
      invFun := fun x ↦ ((rowEquiv x.1).symm x.2).1
      left_inv := fun τ ↦ by simp
      right_inv := fun ⟨ρ, i⟩ ↦ by
        dsimp only
        set y := (rowEquiv ρ).symm i with hy
        rcases y with ⟨τ, hτ⟩
        have hτ' : P.placeRow s τ = ρ := hτ
        subst hτ'
        refine Prod.ext rfl ?_
        have hi : rowEquiv (P.placeRow s τ) ⟨τ, rfl⟩ = i := by
          change rowEquiv (P.placeRow s τ) ⟨τ, hτ⟩ = i
          rw [hy, Equiv.apply_symm_apply]
        exact hi }
  have he_row_fst (ρ : InfinitePlace k) (i : Fin d) :
      P.placeRow s (e_row.symm (ρ, i)) = ρ := ((rowEquiv ρ).symm i).2
  let M : Matrix (P.Φ s) (P.Φ s) ℂ :=
    Matrix.of fun τ τ' ↦ coeff (Finsupp.single τ' 1) (T.towerCoord s t τ)
  let M' : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    M.submatrix e.symm e_row.symm
  -- Reindexing by `(e.symm, e_row.symm)` changes `det` only by a permutation sign `±1`.
  have hM'_det_norm : ‖ιₚ M'.det‖ = ‖ιₚ M.det‖ := by
    let σ : Equiv.Perm (InfinitePlace k × Fin d) := e.symm.trans e_row
    have h_eq : M' = (M.submatrix e.symm e.symm).submatrix id σ.symm := by
      ext a b
      simp [M', σ]
    rw [h_eq, Matrix.det_permute', Matrix.det_submatrix_equiv_self, map_mul, norm_mul]
    have hsign : ‖ιₚ (Equiv.Perm.sign σ.symm : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h1 | h1 <;> simp [h1]
    rw [hsign, one_mul]
  rw [← hM'_det_norm]
  -- Factor `M' = A * B` on `InfinitePlace k × Fin d`.
  let J : Matrix (InfinitePlace k) (InfinitePlace k) ℂ :=
    Matrix.of fun ρ ρ' ↦ coeff (Finsupp.single ρ' 1) (T.Y ρ)
  let A : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    Matrix.of fun a b ↦ if a.2 = b.2 then J a.1 b.1 else 0
  let B : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    Matrix.of fun a b ↦
      if a.1 = b.1 then
        t (e_row.symm b) * conj (Φ (e_row.symm b) (P.ζ s)) ^ a.2.val
      else 0
  have hM'_eq : M' = A * B := by
    ext ⟨ρ₀, j₀⟩ ⟨ρ', i⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h_inner (ρ : InfinitePlace k) :
        ∑ j : Fin d, A (ρ₀, j₀) (ρ, j) * B (ρ, j) (ρ', i) =
          if ρ = ρ' then
            J ρ₀ ρ' * (t (e_row.symm (ρ', i)) * conj (Φ (e_row.symm (ρ', i)) (P.ζ s)) ^ j₀.val)
          else 0 := by
      rw [Finset.sum_eq_single j₀]
      · dsimp only [A, B, Matrix.of_apply]
        simp only [ite_true]
        split_ifs with hρ
        · subst hρ; rfl
        · simp
      · intro j _ hj; simp [A, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    simp_rw [h_inner]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, M', Matrix.submatrix_apply, M, Matrix.of_apply,
      coeff_single_towerCoord, he_row_fst, J]
    have he_inv : P.towerIndex s (e.symm (ρ₀, j₀)) = (ρ₀, j₀) := Equiv.apply_symm_apply e (ρ₀, j₀)
    rw [he_inv]
    ring
  -- `A.det = J.det ^ d` via `Matrix.det_blockDiagonal`.
  have hA_det : A.det = J.det ^ d := by
    have hA_blk : A = Matrix.blockDiagonal (fun _ : Fin d ↦ J) := by
      ext ⟨ρ₀, j₀⟩ ⟨ρ, j⟩
      simp [A, Matrix.blockDiagonal_apply]
    rw [hA_blk, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- `B.det` is the product over `ρ` of `(Vandermonde z_ρ)^T * diag(t)`.
  let zRow (ρ : InfinitePlace k) (i : Fin d) : ℂ := conj (Φ (e_row.symm (ρ, i)) (P.ζ s))
  let Bblock (ρ : InfinitePlace k) : Matrix (Fin d) (Fin d) ℂ :=
    (Matrix.vandermonde (zRow ρ)).transpose * Matrix.diagonal (fun i : Fin d ↦ t (e_row.symm (ρ, i)))
  have hB_blk : B.submatrix (Equiv.prodComm (Fin d) (InfinitePlace k))
      (Equiv.prodComm (Fin d) (InfinitePlace k)) = Matrix.blockDiagonal Bblock := by
    ext ⟨j, ρ⟩ ⟨i, ρ'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, B,
      Matrix.of_apply, Matrix.blockDiagonal_apply]
    split_ifs with hρ
    · subst hρ
      dsimp only [Bblock]
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
      dsimp only [zRow]
      ring
    · rfl
  have hB_det : B.det = ∏ ρ : InfinitePlace k, (Bblock ρ).det := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin d) (InfinitePlace k)), hB_blk,
      Matrix.det_blockDiagonal]
  have hB_norm : ‖ιₚ B.det‖ = 1 := by
    rw [hB_det, map_prod, norm_prod]
    refine Finset.prod_eq_one fun ρ _ ↦ ?_
    rw [show (Bblock ρ).det = (Matrix.vandermonde (zRow ρ)).det *
        ∏ i : Fin d, t (e_row.symm (ρ, i)) by
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]]
    rw [Matrix.det_vandermonde, map_mul, map_prod, map_prod, norm_mul, norm_prod, norm_prod]
    have h_t_prod : (∏ i : Fin d, ‖ιₚ (t (e_row.symm (ρ, i)))‖) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ht _
    have h_v_prod : ∏ i : Fin d, ‖ιₚ (∏ i' ∈ Finset.Ioi i, (zRow ρ i' - zRow ρ i))‖ = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [map_prod, norm_prod]
      refine Finset.prod_eq_one fun i' hi' ↦ ?_
      have hne_idx : i' ≠ i := (Finset.mem_Ioi.1 hi').ne'
      have hpow (r : Fin d) : zRow ρ r ^ P.q₁ s = 1 := by
        simp only [zRow, ← map_pow]
        rw [isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one]
      have hne_z : zRow ρ i' ≠ zRow ρ i := by
        intro heq
        have hphi : Φ (e_row.symm (ρ, i')) (P.ζ s) = Φ (e_row.symm (ρ, i)) (P.ζ s) :=
          (starRingEnd ℂ).injective heq
        have hτ : e_row.symm (ρ, i') = e_row.symm (ρ, i) :=
          eq_of_phi_eq_of_isPrimitiveRoot isPrimitiveRoot_zeta
            ((he_row_fst ρ i').trans (he_row_fst ρ i).symm) hphi
        exact hne_idx (Prod.mk.inj (e_row.symm.injective hτ)).2
      exact norm_iota_sub_eq_one_of_pow_eq_one hp_q₁ (hpow i') (hpow i) hne_z
    rw [h_v_prod, h_t_prod, mul_one]
  rw [hM'_eq, Matrix.det_mul, map_mul, norm_mul, hA_det, map_pow, norm_pow, hJ, one_pow, hB_norm,
    mul_one]

/-- **General-`k` `ERH.ThetaModel.split_unit` from host `T.HasSplitUnitAt p`:**
for EVERY totally real field `k`, EVERY stage `s`, and EVERY prime `p` completely split in `P.E s`,
the descended tower series `(U, X)` of `T : ERH.HostTheta P` satisfy `ERH.SplitUnitAt` as soon as
the host frame satisfies `T.HasSplitUnitAt p` and the stage profile `t` has unit norm at `p`.
Eliminates per-stage `OrdinaryFrameChart` on `P.E s` completely. -/
theorem _root_.ERH.HostTheta.splitUnit_tower {P : Parameters k} {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ) (K : IntermediateField ℚ ℂ)
    (U : MvPowerSeries (P.Φ s) K) (hU : U.map K.val.toRingHom = T.towerUnit s t)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K)
    (hX : ∀ τ : P.Φ s, (X τ).map K.val.toRingHom = T.towerCoord s t τ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p) (hT : T.HasSplitUnitAt p)
    (ht : ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1) :
    ERH.SplitUnitAt (ιₚ.comp K.val.toRingHom) U X := by
  have hp_q₁ : ¬ p ∣ P.q₁ s := P.not_dvd_q₁_of_splitsCompletely s hspl
  have hq₁_norm : ‖ιₚ (P.q₁ s : ℂ)‖ = 1 := by
    rw [map_natCast]
    exact (hp.out.coprime_iff_not_dvd.2 hp_q₁).norm_natCast_eq_one ℂ_[p]
  have hζ_norm (τ : P.Φ s) (j : ℕ) : ‖ιₚ (conj (Φ τ (P.ζ s ^ j)))‖ = 1 := by
    have hpow : (conj (Φ τ (P.ζ s ^ j))) ^ P.q₁ s = 1 := by
      rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_zeta.pow_eq_one,
        one_pow, map_one, map_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (P.q₁ s))).1
      (by rw [← norm_pow, ← map_pow, hpow, map_one, norm_one])
  have hU_map : U.map (ιₚ.comp K.val.toRingHom) = (T.towerUnit s t).map (ιₚ : ℂ →+* ℂ_[p]) := by
    rw [← hU, MvPowerSeries.map_map]
  have hX_map (τ : P.Φ s) :
      (X τ).map (ιₚ.comp K.val.toRingHom) = (T.towerCoord s t τ).map (ιₚ : ℂ →+* ℂ_[p]) := by
    rw [← hX τ, MvPowerSeries.map_map]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Constant term of `U` has norm `1`.
    have hcc : constantCoeff (T.towerUnit s t) = (constantCoeff T.U) ^ (P.q₁ s * P.q₁ s) := by
      simp only [ERH.HostTheta.towerUnit, map_prod, map_pow]
      have hfac (j : Fin (P.q₁ s)) :
          constantCoeff (T.U.subst fun ρ ↦ linearSeries (P.rowForm s (fun τ ↦ t τ / P.q₁ s)
            (P.ζ s ^ j.val) ρ)) = constantCoeff T.U :=
        constantCoeff_subst_of_constantCoeff_zero
          (hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries _)
          (fun ρ ↦ constantCoeff_linearSeries _) T.U
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    change ‖(ιₚ.comp K.val.toRingHom) (constantCoeff U)‖ = 1
    rw [← constantCoeff_map, hU_map, constantCoeff_map, hcc, map_pow, norm_pow, hT.1, one_pow]
  · -- Coefficients of `U` in degree `< p` have norm `≤ 1`.
    intro α hα
    change ‖(ιₚ.comp K.val.toRingHom) (coeff α U)‖ ≤ 1
    rw [← coeff_map, hU_map, ERH.HostTheta.towerUnit, map_prod]
    refine norm_coeff_prod_le_one_of_lt Finset.univ (fun j _ β hβ ↦ ?_) α hα
    rw [map_pow]
    refine norm_coeff_pow_le_one_of_lt (fun γ hγ ↦ ?_) (P.q₁ s) β hβ
    rw [map_subst (hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries _)]
    have h_lin : (fun ρ ↦ (linearSeries (P.rowForm s (fun τ ↦ t τ / P.q₁ s) (P.ζ s ^ j.val) ρ)).map
        (ιₚ : ℂ →+* ℂ_[p])) =
        fun ρ ↦ linearSeries (fun τ ↦ ιₚ (P.rowForm s (fun τ' ↦ t τ' / P.q₁ s) (P.ζ s ^ j.val) ρ τ)) := by
      funext ρ
      simp [linearSeries, smul_eq_C_mul]
    rw [h_lin]
    refine norm_coeff_subst_mvLinearSeries_le_one_of_lt
      (fun δ hδ ↦ by rw [coeff_map]; exact hT.2.1 δ hδ) (fun ρ τ ↦ ?_) hγ
    unfold rowForm
    split_ifs
    · rw [map_mul, map_div₀, norm_mul, norm_div, ht τ, hq₁_norm, div_one, hζ_norm τ j.val, mul_one]
    · simp
  · -- Coefficients of `X τ` in degree `< p` have norm `≤ 1`.
    intro τ α hα
    change ‖(ιₚ.comp K.val.toRingHom) (coeff α (X τ))‖ ≤ 1
    rw [← coeff_map, hX_map τ, ERH.HostTheta.towerCoord,
      map_subst (hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries _)]
    have h_lin : (fun ρ ↦ (linearSeries (P.rowForm s t (P.ζ s ^ (P.towerIndex s τ).2.val) ρ)).map
        (ιₚ : ℂ →+* ℂ_[p])) =
        fun ρ ↦ linearSeries (fun τ' ↦ ιₚ (P.rowForm s t (P.ζ s ^ (P.towerIndex s τ).2.val) ρ τ')) := by
      funext ρ
      simp [linearSeries, smul_eq_C_mul]
    rw [h_lin]
    refine norm_coeff_subst_mvLinearSeries_le_one_of_lt
      (fun δ hδ ↦ by rw [coeff_map]; exact hT.2.2.1 _ δ hδ) (fun ρ τ' ↦ ?_) hα
    unfold rowForm
    split_ifs
    · rw [map_mul, norm_mul, ht τ', hζ_norm τ' _, mul_one]
    · simp
  · -- Jacobian determinant of `X` has norm `1`.
    have h_mat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (T.towerCoord s t τ)) =
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X τ)).map K.val.toRingHom := by
      ext τ τ'; simp [← hX]
    have hdet : K.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X τ)).det =
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (T.towerCoord s t τ)).det := by
      rw [h_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    change ‖ιₚ (K.val _)‖ = 1
    rw [hdet]
    exact T.norm_det_linearPart_towerCoord_eq_one t hp_q₁ ht hT.2.2.2

end New.Parameters

/-! ### 4. Section-package canonical primitive scalar, `torsion_readings`, `vacuum_eq`, & general-`k` `ERH.ThetaModel` -/

namespace ERH.VacuumDescent.CubicalFibreModel

open New New.Space NumberField
open scoped nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- Canonical nonzero vacuum scalar extracted from a stage cubical section `S` and signed chart
`chart` with `ReducedThetaStructure`, `ParallelogramLaw`, and nonzero special-fibre reductions.
Satisfies `chart.sectionFunction S = a • entireTheta vacElem`, discharging
`ThetaModelSection.vacuum_eq` by construction. -/
noncomputable def sectionScalar {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ M (P.E s))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ) (M := M) (p := q) (N := 1) hS ≠ 0) : ℂ :=
  let actions (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      Nonempty ((chart.torsionCharts hS).ResidueAction q (if q = 2 then 3 else 2)) :=
    ⟨(theta q).some.ofNonzeroReduction hS par (by split <;> decide) (prim q)⟩
  (existsUnique_vacuumScalar_of_isThetaFunction
    (chart.sectionFunction_ne_zero_of_residueAction hS actions)
    (chart.isThetaFunction hS)).choose

/-- `sectionScalar` is nonzero and couples `chart.sectionFunction S` identically to
`a • entireTheta vacElem` (discharging `ThetaModelSection.vacuum_eq`). -/
theorem sectionScalar_spec {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ M (P.E s))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ) (M := M) (p := q) (N := 1) hS ≠ 0) :
    let a := sectionScalar (P := P) hS chart theta par prim
    a ≠ 0 ∧
    chart.sectionFunction S =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := by
  let actions (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      Nonempty ((chart.torsionCharts hS).ResidueAction q (if q = 2 then 3 else 2)) :=
    ⟨(theta q).some.ofNonzeroReduction hS par (by split <;> decide) (prim q)⟩
  have hspec := (existsUnique_vacuumScalar_of_isThetaFunction
    (chart.sectionFunction_ne_zero_of_residueAction hS actions)
    (chart.isThetaFunction hS)).choose_spec.1
  exact ⟨hspec.1, hspec.2.symm⟩

/-- The finite vacuum coefficients at a scalar are precisely its rational torsion readings. -/
theorem finiteVacuumReadings_eq_ratShifts (P : Parameters k) (s : ℕ) (a : ℂ) :
    Set.range (fun x : Unit → 𝔸f (P.E s) ↦ a * (stdSpace (P.E s) Unit).vacElem (finVec x)) =
        Set.range (fun γ : Unit → P.E s ↦
          ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0) := by
  let V := stdSpace (P.E s) Unit
  have he : Space.entireTheta (a • V.vacElem) = a • V.entireTheta V.vacElem := by
    ext z; simp [Space.entireTheta, mul_div_assoc]
  simpa only [he, Space.smul_apply, smul_eq_mul] using
    V.range_apply_finVec_eq_range_ratShift_entireTheta
        (SMulMemClass.smul_mem a V.vacElem_mem_finitePart)

/-- **Field 5 (`torsion_readings`) and primitivity from the section package (ZERO archimedean
bound required!):** for EVERY totally real field `k` and stage `s`, `sectionScalar` is nonzero,
has `p`-integral rational torsion readings and finite readings at every prime `p`, and attains a
`p`-adic unit reading at every prime `p`. -/
theorem sectionScalar_primitive_and_torsion_readings {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ M (P.E s))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ) (M := M) (p := q) (N := 1) hS ≠ 0) :
    let a := sectionScalar (P := P) hS chart theta par prim
    a ≠ 0 ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1) := by
  let a := sectionScalar (P := P) hS chart theta par prim
  obtain ⟨ha_ne, hF⟩ := sectionScalar_spec (P := P) hS chart theta par prim
  let actions (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      Nonempty ((chart.torsionCharts hS).ResidueAction q (if q = 2 then 3 else 2)) :=
    ⟨(theta q).some.ofNonzeroReduction hS par (by split <;> decide) (prim q)⟩
  have h_tor := torsion_readings P s a hS (chart.torsionCharts hS) hF
  have h_unit := unit_reading P s a hS (chart.torsionCharts hS) hF actions
  have h_rng := finiteVacuumReadings_eq_ratShifts P s a
  refine ⟨ha_ne, h_tor, fun p _ _ x ↦ ?_, h_unit⟩
  obtain ⟨γ, hγ⟩ := h_rng.subset ⟨x, rfl⟩
  dsimp only at hγ
  rw [← hγ]
  exact h_tor p γ

/-- Assemble the host model at a specified nonzero scalar with integral rational and finite
readings. Its level sections, rank-one jets and two-division values use that scalar. -/
noncomputable def _root_.ERH.ThetaModel.ofHostThetaAndReadings {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ) (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    (htK : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    (a : ℂ) (ha : a ≠ 0)
    (torsion : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1)
    (finiteReadings : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    (sections : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ 𝔪 : Modulus (P.E s),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∃ G : LevelPrimeJetImage.MarkedLevelSections 𝔪 p d
          a
          (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))),
          ‖(ιₚ G.c : ℂ_[p])‖ = 1)
    (frame_one :
      ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K, F₁.map K.val.toRingHom =
        a •
          (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem)
    (frame_two : ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
      ratShift γ₂
        (a •
          (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K) :
    ERH.ThetaModel P s :=
  let U : MvPowerSeries (P.Φ s) K := T.towerUnitOver s K U₀ htK hζ
  let X : P.Φ s → MvPowerSeries (P.Φ s) K := T.towerCoordOver s K Y₀ htK hζ
  have hU : U.map K.val.toRingHom = T.towerUnit s t := T.map_towerUnitOver K hU₀ htK hζ
  have hX : ∀ τ, (X τ).map K.val.toRingHom = T.towerCoord s t τ := T.map_towerCoordOver K hY₀ htK hζ
  have hU_ne0 : constantCoeff U ≠ 0 := fun h0 ↦ by
    have h1 := congrArg constantCoeff hU
    rw [constantCoeff_map, h0, map_zero] at h1
    exact T.constantCoeff_towerUnit_ne s t h1.symm
  have hX_zero (τ : P.Φ s) : constantCoeff (X τ) = 0 := by
    have h1 := congrArg constantCoeff (hX τ)
    rw [constantCoeff_map, T.constantCoeff_towerCoord] at h1
    exact (map_eq_zero_iff K.val.toRingHom K.val.toRingHom.injective).1 h1
  have hJ₀ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0 := by
    obtain ⟨p₀, -, hp₀, hspl₀⟩ := P.exists_gt_prime_splitsCompletely_E s 2
    have : Fact p₀.Prime := ⟨hp₀⟩
    let : PadicPlace p₀ := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p₀)) (algebraMap ℚ ℂ).injective
      (algebraMap ℚ (PadicAlgCl p₀)).injective).choose⟩
    intro h0
    have h1 := (hT_split p₀ hspl₀).2.2.2
    rw [h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hJ : IsUnit (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (X i)).det :=
    New.Parameters.isUnit_det_linearPart_of_towerCoord T t ht_ne hJ₀ K X hX
  have h_split : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp K.val.toRingHom) U X := fun {p} _ _ hspl ↦
    T.splitUnit_tower t K U hU X hX hspl (hT_split p hspl) (ht_unit p hspl)
  { K := K
    a := a
    ha_ne := ha
    s_upper := fun τ ↦ t τ * T.σ (P.placeRow s τ)
    hs_upper_ne := fun τ ↦ mul_ne_zero (ht_ne τ) (T.σ_ne _)
    v := 1
    hv_ne := one_ne_zero
    U := U
    hU₀ := hU_ne0
    X := X
    hX₀ := hX_zero
    hX_lin := hJ
    frame :=
      ⟨fun V _ ↦ New.Parameters.exists_jetSeriesPi_vacElem_of_rank_one V
          (fun τ ↦ t τ * T.σ (P.placeRow s τ)) a
          K frame_one,
        frame_two,
        fun V _ x α ↦ New.Parameters.isAlgebraic_coeff_finHeisenbergOp_of_upper P s K
          a
          (fun τ ↦ t τ * T.σ (P.placeRow s τ)) U X hX_zero
          (fun {n} _ _ {ε} V' _ {p} _ _ {δ} {M_deg} hM hδM hpM hpq₁ hpd hpdisc {x'} hx' ↦
            T.thetaModel_upper t K finiteReadings U hU X hX hT_int V' hM hδM hpM hpq₁ hpd hpdisc hx')
          h_split (P.exists_gt_prime_splitsCompletely_E s) V x α⟩
    upper := T.thetaModel_upper t K finiteReadings U hU X hX hT_int
    level := fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hl hs₀ hs₁ hn hcop 𝔪 h𝔪 d hd c hbound hatt ↦ by
      obtain ⟨G, hG⟩ := sections hp₀ hp₁ hne hl hs₀ hs₁ hn hcop 𝔪 h𝔪 d hd
      have hc_norm : ‖c‖ = 1 := by
        have h1_le : 1 ≤ ‖c‖ := by
          simpa using hbound 1 (FractionalIdeal.one_mem_one _)
        obtain ⟨x, hx_mem, hx_eq⟩ := hatt
        obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).1 hx_mem
        have hx_le : ‖ιₚ (K.val (algebraMap (𝓞 K) K r))‖ ≤ 1 :=
          New.norm_iota_le_one_of_isIntegral (r.2.map K.val.toRingHom.toIntAlgHom) p
        exact le_antisymm (hx_eq ▸ hx_le) h1_le
      have hs : SplitsCompletely (P.E s) p := hl.elim (fun h ↦ h ▸ hs₀) (fun h ↦ h ▸ hs₁)
      have small : d < p := by
        obtain ⟨h₀, h₁⟩ := le_min_iff.mp hd
        rcases hl with rfl | rfl <;> omega
      exact G.fullImage_mapped 12 (p₀ * p₁) small c (hc_norm.trans hG.symm)
        (ιₚ.comp K.val.toRingHom) U X hX_zero (h_split hs)
    split_unit := h_split
    torsion_readings := torsion }

/-- **Unified general-`k` `ERH.ThetaModel` constructor from host frame + stage section package +
level sections (ZERO per-stage `OrdinaryFrameChart`, ZERO `hJ₀`, ZERO higher-rank `frame(i)`,
ZERO `frame(iii)`!):**
constructs `ERH.ThetaModel P s` for EVERY totally real field `k` with:
* `a := sectionScalar` (from the stage section package, discharging `torsion_readings` AND
  `ThetaModelSection.vacuum_eq`),
* `v := 1` (discharging `ThetaModelSection.content` and `IsPrimitiveSection`),
* `U, X` descended from ONE host `T : ERH.HostTheta P` (discharging `upper` via
  `T.thetaModel_upper`, `split_unit` via `T.splitUnit_tower`, and `hX_lin` via
  `isUnit_det_linearPart_of_towerCoord` + `P.exists_gt_prime_splitsCompletely_E` — NO stage-`s`
  `OrdinaryFrameChart` and NO separate `hJ₀` required),
* `frame` discharged for all ranks `n` and all Heisenberg translates `x` from rank-1 `frame_one` +
  2-torsion `frame_two` via `ThetaModelFrame` + `ThetaModelSplitPrimes`,
* `level` discharged from `MarkedLevelSections` + `T.splitUnit_tower`. -/
noncomputable def _root_.ERH.ThetaModel.ofHostThetaAndSection {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ) (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    (htK : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := K.val.toRingHom) (M := M) (p := q) (N := 1) hS ≠ 0)
    (sections : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ 𝔪 : Modulus (P.E s),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∃ G : LevelPrimeJetImage.MarkedLevelSections 𝔪 p d
          (sectionScalar (P := P) hS chart theta par prim)
          (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))),
          ‖(ιₚ G.c : ℂ_[p])‖ = 1)
    (frame_one :
      ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K, F₁.map K.val.toRingHom =
        sectionScalar (P := P) hS chart theta par prim •
          (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem)
    (frame_two : ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
      ratShift γ₂
        (sectionScalar (P := P) hS chart theta par prim •
          (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K) :
    ERH.ThetaModel P s :=
  let h := sectionScalar_primitive_and_torsion_readings (P := P) hS chart theta par prim
  ERH.ThetaModel.ofHostThetaAndReadings T t ht_ne K U₀ hU₀ Y₀ hY₀ htK hζ ht_unit hT_int hT_split
    _ h.1 h.2.1 h.2.2.1 sections frame_one frame_two

/-- **Zero-`ReducedThetaStructure` nonvanishing of `chart.sectionFunction D.section`:**
on ANY `PrincipalThetaModel K` with a marked uniformisation `u` (`chart.expMap = markedExpMap u`),
the integral generator `D.section` has nonzero complex theta function `chart.sectionFunction D.section`,
without requiring `ReducedThetaStructure` or `PrincipalWeilComparison`. -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.sectionFunction_ne_zero {s : ℕ}
    {L : Type} [Field L] [NumberField L] {σ : L →+* ℂ}
    (D : PrincipalThetaModel L) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (P.Φ s × Unit → ℂ))
    (chart : SignedCharts σ (D.model par) (P.E s))
    (hmark : chart.expMap = markedExpMap (σ := σ) (M := D.model par) u) :
    chart.sectionFunction D.section ≠ 0 := by
  let base := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := D.group)
  have hsurj : Function.Surjective chart.expMap := by
    rw [hmark]
    exact (complexPointEquiv (M := D.model par) base).surjective.comp u.surjective
  obtain ⟨z, i, hi, hne⟩ := D.exists_nonzero_complex_reading chart.expMap hsurj
  intro h0
  have hz := congrFun h0 z
  rw [chart.sectionFunction_eq D.isSection hi] at hz
  exact mul_ne_zero (chart.nonzero z i hi) hne hz

/-- **Zero-`ReducedThetaStructure` vacuum scalar of a `PrincipalThetaModel`:**
extracts the unique nonzero complex scalar `a` with `chart.sectionFunction D.section = a • entireTheta vacElem`,
discharging **Field 5 (`torsion_readings`)** and all finite vacuum integrality without needing
`ReducedThetaStructure` or `PrincipalWeilComparison`. -/
noncomputable def _root_.ERH.VacuumDescent.PrincipalThetaModel.principalScalar {s : ℕ}
    {L : Type} [Field L] [NumberField L] {σ : L →+* ℂ}
    (D : PrincipalThetaModel L) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (P.Φ s × Unit → ℂ))
    (chart : SignedCharts σ (D.model par) (P.E s))
    (hmark : chart.expMap = markedExpMap (σ := σ) (M := D.model par) u) : ℂ :=
  (existsUnique_vacuumScalar_of_isThetaFunction
    (D.sectionFunction_ne_zero (P := P) par u chart hmark)
    (chart.isThetaFunction D.isSection)).choose

/-- Specification & Field 5 (`torsion_readings`) of `PrincipalThetaModel.principalScalar`
(ZERO `ReducedThetaStructure`, ZERO `PrincipalWeilComparison`, ZERO archimedean bound). -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.principalScalar_spec_and_torsion_readings
    {s : ℕ} {L : Type} [Field L] [NumberField L] {σ : L →+* ℂ}
    (D : PrincipalThetaModel L) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj D.group) (P.Φ s × Unit → ℂ))
    (chart : SignedCharts σ (D.model par) (P.E s))
    (hmark : chart.expMap = markedExpMap (σ := σ) (M := D.model par) u) :
    let a := D.principalScalar (P := P) par u chart hmark
    a ≠ 0 ∧
    chart.sectionFunction D.section =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) := by
  let a := D.principalScalar (P := P) par u chart hmark
  have hspec := (existsUnique_vacuumScalar_of_isThetaFunction
    (D.sectionFunction_ne_zero (P := P) par u chart hmark)
    (chart.isThetaFunction D.isSection)).choose_spec.1
  have ha_ne : a ≠ 0 := hspec.1
  have hF : chart.sectionFunction D.section =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := hspec.2.symm
  have h_tor := torsion_readings P s a D.isSection (chart.torsionCharts D.isSection) hF
  have h_rng :
      Set.range (fun x : Unit → 𝔸f (P.E s) ↦ a * (stdSpace (P.E s) Unit).vacElem (finVec x)) =
        Set.range (fun γ : Unit → P.E s ↦
          ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0) := by
    let V := stdSpace (P.E s) Unit
    have he : Space.entireTheta (a • V.vacElem) = a • V.entireTheta V.vacElem := by
      ext z; simp [Space.entireTheta, mul_div_assoc]
    simpa only [he, Space.smul_apply, smul_eq_mul] using
      V.range_apply_finVec_eq_range_ratShift_entireTheta
        (SMulMemClass.smul_mem a V.vacElem_mem_finitePart)
  refine ⟨ha_ne, hF, h_tor, fun p _ _ x ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := h_rng.subset ⟨x, rfl⟩
  dsimp only at hγ
  rw [← hγ]
  exact h_tor p γ

/-- **Dedekind-base `ParallelogramLaw` on a `PrincipalThetaModel K` from single-line complex-fibre
`Pic.CubeLaw` (`CubeDedekindUniqueness.ParallelogramLaw.of_pull_fibre_cubeLaw`):**
eliminates the universal Dedekind-base `TheoremOfTheCube (Spec (𝓞 K))` hypothesis. -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.parallelogramLaw_of_complexCube
    {K : IntermediateField ℚ ℂ} [NumberField K] (D : PrincipalThetaModel K)
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left)) :
    D.line.picClass.ParallelogramLaw :=
  Pic.ParallelogramLaw.of_pull_fibre_cubeLaw
    (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
    (K.val.toRingHom.injective.comp (IsFractionRing.injective (𝓞 K) K))
    (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.2 D.symmetric))
    cube_fib

/-- **Physical assembly of `ThetaModelSection` from `PrincipalThetaModel`, single-line complex-fibre
`cube_fib`, and parameterized `BottomCMTransport` family `B` (resolving `erh-31` check record 62
and eliminating universal `TheoremOfTheCube (Spec (𝓞 K))`).** -/
noncomputable def ThetaModelSection.ofPrincipalThetaModel_of_complexCube {s : ℕ}
    {TM : ERH.ThetaModel P s} {H : SerreTensorHeight P.F}
    (D : PrincipalThetaModel TM.K)
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase TM.K.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app D.group).left))
    (u : Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := TM.K.val.toRingHom) (M := D.model par) u) D.section)
    (vacuum_eq :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).sectionFunction D.section = TM.F_vac)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (B : ∀ σ : ℂ ≃+* ℂ, BottomCMTransport P σ)
    (fibres : ∀ w : InfinitePlace TM.K,
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ActualClassDivisor P s TM.K.val.toRingHom w.embedding (D.model par) D.section (B _))
    (hv : TM.v = 1)
    (degree :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization ((fibres w).toFibreChart D.isSection))).normalizedDegree) :
    ThetaModelSection P s TM H :=
  let par := D.parallelogramLaw_of_complexCube cube_fib
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
    (M := D.model par) u lat D.isSection divisor
  let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
    TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
      (D.reduced_ne_zero TM.K.val.toRingHom par q) (pairing q)
  let metric := vacuumMetric (M := D.model par) D.basis
    (fun w ↦ actualClassUniformization ((fibres w).toFibreChart D.isSection))
  { model := D.model par
    S := D.section
    section_mem := D.isSection
    chart := chart
    vacuum_eq := vacuum_eq
    theta := theta
    parallelogram := par
    primitive := fun q _ _ ↦ D.reduced_ne_zero TM.K.val.toRingHom par q
    metric := metric
    content := by
      have hsurv : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          (D.model par).NonzeroOnSpecialFibre TM.K.val.toRingHom D.section q := fun q _ _ ↦
        (chart.torsionCharts D.isSection).nonzeroOnSpecialFibre D.isSection
          ((theta q).some.ofNonzeroReduction D.isSection par (by split <;> decide)
            (D.reduced_ne_zero TM.K.val.toRingHom par q)) (by split <;> decide)
      rw [hv, sectionContent_eq_top metric TM.K.val D.isSection hsurv,
        FractionalIdeal.coeIdeal_top]
    degree := degree
    arch := fun σ γ ↦ by
      rw [← vacuum_eq]
      exact norm_conjugate_ratShift_le_actualClassMetric chart D.basis D.isSection
        (fun w ↦ (fibres w).toFibreChart D.isSection) σ γ }

/-- **Coupled general-`k` `ThetaModelSection` for `ERH.ThetaModel.ofHostThetaAndSection`
(single-line complex-fibre `cube_fib`, parameterized `BottomCMTransport` family `B` per `erh-31`
check record 62):**
constructs `ThetaModelSection P s TM H` directly from `PrincipalThetaModel` +
`ThetaModel.ofHostThetaAndSection`, discharging **`vacuum_eq`, `T.v = 1`, `hJ₀`, per-stage
`OrdinaryFrameChart`, higher-rank `frame(i)`, and `frame(iii)` AUTOMATICALLY**. -/
noncomputable def thetaModelSection_ofHostThetaAndPrincipalModel {s : ℕ}
    {H : SerreTensorHeight P.F}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ) (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    (htK : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    (D : PrincipalThetaModel K)
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left))
    (u : Uniformisation
      ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := K.val.toRingHom) (M := D.model par) u) D.section)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (sections :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
        TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
          (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
          ∃ G : LevelPrimeJetImage.MarkedLevelSections 𝔪 p d
            (sectionScalar (P := P) D.isSection chart theta par
              (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q))
            (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))),
            ‖(ιₚ G.c : ℂ_[p])‖ = 1)
    (frame_one :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
        TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
          (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
      ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K, F₁.map K.val.toRingHom =
        sectionScalar (P := P) D.isSection chart theta par
            (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q) •
          (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem)
    (frame_two :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
        TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
          (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
      ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
        ratShift γ₂
          (sectionScalar (P := P) D.isSection chart theta par
              (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q) •
            (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K)
    (B : ∀ σ : ℂ ≃+* ℂ, BottomCMTransport P σ)
    (fibres : ∀ w : InfinitePlace K,
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ActualClassDivisor P s K.val.toRingHom w.embedding (D.model par) D.section (B _))
    (degree :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization ((fibres w).toFibreChart D.isSection))).normalizedDegree) :
    let par := D.parallelogramLaw_of_complexCube cube_fib
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
      (M := D.model par) u lat D.isSection divisor
    let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
      TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
        (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
    ThetaModelSection P s
      (ERH.ThetaModel.ofHostThetaAndSection T t ht_ne K U₀ hU₀ Y₀ hY₀ htK hζ ht_unit
        hT_int hT_split D.isSection chart theta par
        (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q) sections frame_one frame_two) H := by
  let par := D.parallelogramLaw_of_complexCube cube_fib
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
    (M := D.model par) u lat D.isSection divisor
  let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
    TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
      (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
  have hvac_eq := (sectionScalar_spec (P := P) D.isSection chart theta par
    (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q)).2
  exact ThetaModelSection.ofPrincipalThetaModel_of_complexCube D cube_fib u lat divisor hvac_eq
    pairing B fibres rfl degree

end ERH.VacuumDescent.CubicalFibreModel

/-! ### 5. General-`k` Field 3 (`level`): 1-copy → `t`-copy exactness & lower transfer from `SplitUnitAt` -/

namespace ERH.SplitUnitAt

open New New.Space New.JetModuleCriterion New.LevelPrimeJetImage NumberField MvPowerSeries

/-- Under `ERH.SplitUnitAt ι U X` at a prime `p` and degree `d < p`, the `m`-th power of `U` in
coordinates `X` has `jetFrameLattice` equal to the full integral jet space `J_d(valRingCp p)`. -/
theorem jetFrameLattice_pow_eq_integralJetSpace {X K : Type} [Fintype X] [DecidableEq X]
    [CommRing K] {p : ℕ} [hp : Fact p.Prime] {ι : K →+* ℂ_[p]}
    {U : MvPowerSeries X K} {T : X → MvPowerSeries X K}
    (hT : ∀ x : X, constantCoeff (T x) = 0) (hsplit : ERH.SplitUnitAt ι U T)
    (d m : ℕ) (hd : d < p) :
    jetFrameLattice (R := valRingCp p) d ((U.map ι) ^ m) (T := fun x ↦ (T x).map ι)
        (fun x ↦ by rw [constantCoeff_map, hT x, map_zero]) =
      Submodule.pi Set.univ (fun _ : JetIdx X d ↦
        LinearMap.range (Algebra.linearMap (valRingCp p) ℂ_[p])) := by
  classical
  let cut (S : MvPowerSeries X K) (h : ∀ α : X →₀ ℕ, α.degree < p → ‖ι (coeff α S)‖ ≤ 1) :
      MvPowerSeries X (valRingCp p) :=
    fun α ↦ if ha : α.degree < p then ⟨ι (coeff α S), h α ha⟩ else 0
  have read (S h) (α : X →₀ ℕ) (ha : α.degree < p) :
      ((coeff α (cut S h) : valRingCp p) : ℂ_[p]) = ι (coeff α S) := by
    change ((cut S h α : valRingCp p) : ℂ_[p]) = _
    simp [cut, ha]
  let U₀ : MvPowerSeries X (valRingCp p) := cut U hsplit.2.1
  let T₀ : X → MvPowerSeries X (valRingCp p) := fun x ↦ cut (T x) (hsplit.2.2.1 x)
  have hU₀_unit : IsUnit (constantCoeff U₀) := by
    rw [isUnit_integer_iff_norm_eq_one, ← coeff_zero_eq_constantCoeff,
      read U hsplit.2.1 0 (by simpa using hp.out.pos)]
    simpa [coeff_zero_eq_constantCoeff] using hsplit.1
  have hT₀_zero (x : X) : constantCoeff (T₀ x) = 0 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff, read (T x) (hsplit.2.2.1 x) 0 (by simpa using hp.out.pos)]
    simp [coeff_zero_eq_constantCoeff, hT x]
  have htrunc : seriesOnJet d (U.map ι) = seriesOnJet d (U₀.map (valRingCp p).subtype) := by
    apply (jetRingCoeffs_bijective d).1
    rw [jetRingCoeffs_seriesOnJet, jetRingCoeffs_seriesOnJet]
    funext α
    change coeff α.1 (U.map ι) = coeff α.1 (U₀.map (valRingCp p).subtype)
    rw [coeff_map, coeff_map]
    exact (read U hsplit.2.1 α.1 (α.2.trans_lt hd)).symm
  have hpow_eq := congrArg (jetRingCoeffs d) (congrArg (· ^ m) htrunc)
  rw [← map_pow (seriesOnJet d), ← map_pow (seriesOnJet d), jetRingCoeffs_seriesOnJet,
    jetRingCoeffs_seriesOnJet, ← map_pow (MvPowerSeries.map (valRingCp p).subtype)] at hpow_eq
  refine jetFrameLattice_eq_integralJetSpace_of_truncUnit d
    (fun x ↦ by rw [constantCoeff_map, hT x, map_zero]) (f_int := U₀ ^ m)
    (by rw [map_pow]; exact hU₀_unit.pow _)
    (fun α ha ↦ (congrFun hpow_eq ⟨α, ha⟩).trans (coeff_map (valRingCp p).subtype α (U₀ ^ m)))
    hT₀_zero (fun x α ha ↦ by rw [coeff_map]; exact (read (T x) (hsplit.2.2.1 x) α (ha.trans_lt hd)).symm) ?_
  rw [isUnit_integer_iff_norm_eq_one]
  let J_int : Matrix X X (valRingCp p) := Matrix.of fun x y ↦ coeff (Finsupp.single y 1) (T₀ x)
  let J_K : Matrix X X K := Matrix.of fun x y ↦ coeff (Finsupp.single y 1) (T x)
  have hJ_eq : J_int.map (valRingCp p).subtype = J_K.map ι := by
    ext x y
    exact read (T x) (hsplit.2.2.1 x) _ (by simpa using hp.out.one_lt)
  change ‖(valRingCp p).subtype J_int.det‖ = 1
  rw [RingHom.map_det]
  change ‖(J_int.map (valRingCp p).subtype).det‖ = 1
  rw [hJ_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hsplit.2.2.2

/-- **General-`k` 1-copy → `t`-copy Field 3 (`level`) lower inclusion from `ERH.SplitUnitAt`:**
for EVERY CM field `E`, modulus `𝔪`, prime `p`, degree `d < p`, copy count `t`, frame power `m`,
and scalar `c_ratio`, if every degree-`≤ d` monomial scaled by `c_ratio` lies in the `valRingCp p`-span
of the 1-copy (`Unit × Unit`) `modDatum` jets, then the `c_ratio ^ t`-scaled `t`-copy `jetFrameLattice`
is contained in the `valRingCp p`-span of the `t`-copy (`Fin t × Unit`) `modDatum` jets. -/
theorem span_jetTrunc_modDatum_ge_of_oneCopy_surj {E K : Type} [Field E] [CMType E] [WeilData E]
    [CommRing K] (𝔪 : Modulus E) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (t m d : ℕ) (hd : d < p) (a : ℂ) (marks : InfinitePlace E → ℂ) (c_ratio : ℂ_[p])
    {ι : K →+* ℂ_[p]} {U : MvPowerSeries (InfinitePlace E) K}
    {T : InfinitePlace E → MvPowerSeries (InfinitePlace E) K}
    (hT : ∀ τ, constantCoeff (T τ) = 0) (hsplit : ERH.SplitUnitAt ι U T)
    (h_one_surj :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      ∀ α : JetIdx (InfinitePlace E) d,
        c_ratio • jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
          Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
            jetTrunc d (rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((a • W₁.jetSeriesPi marks
                  (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
                    (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let f_pow : MvPowerSeries (InfinitePlace E × Fin t × Unit) ℂ_[p] :=
      ∏ b : Fin t, rename (fun τ ↦ (τ, b, ())) ((U.map ι) ^ m)
    let X_t : InfinitePlace E × Fin t × Unit → MvPowerSeries (InfinitePlace E × Fin t × Unit) ℂ_[p] :=
      fun y ↦ rename (fun τ' ↦ (τ', y.2.1, ())) ((T y.1).map ι)
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetSpace (InfinitePlace E × Fin t × Unit) d ℂ_[p])
        (c_ratio ^ t)).restrictScalars (valRingCp p))
      (jetFrameLattice (R := valRingCp p) d f_pow (T := X_t) (fun y ↦ by simp [X_t, hT])) ≤
    Submodule.span (valRingCp p) (Set.range fun y₀ : Matrix (Fin t) Unit 𝔪.ResidueRing ↦
      jetTrunc d
        ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
            (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪
              (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
  classical
  intro f_pow X_t
  let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
  let v : Matrix Unit Unit 𝔪.ResidueRing → MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    fun y₁ ↦ rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
      ((a • W₁.jetSeriesPi marks
          (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪 (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)
  have h1_ge :
      (jetFrameLattice (R := valRingCp p) d ((U.map ι) ^ m) (T := fun τ ↦ (T τ).map ι)
          (fun τ ↦ by rw [constantCoeff_map, hT τ, map_zero])).map
        ((LinearMap.lsmul ℂ_[p] _ c_ratio).restrictScalars (valRingCp p)) ≤
      Submodule.span (valRingCp p) (Set.range fun y₁ ↦ jetTrunc d (v y₁)) := by
    rw [jetFrameLattice_pow_eq_integralJetSpace hT hsplit d m hd]
    rintro _ ⟨w, hw, rfl⟩
    choose r hr using fun α : JetIdx (InfinitePlace E) d ↦ hw α (Set.mem_univ α)
    have hw_sum : w = ∑ α : JetIdx (InfinitePlace E) d,
        r α • jetTrunc d (monomial α.1 (1 : ℂ_[p])) := by
      ext β
      simp only [Finset.sum_apply, Pi.smul_apply, jetTrunc_apply, coeff_monomial]
      rw [Finset.sum_eq_single β]
      · simp only [↓reduceIte, Algebra.smul_def, mul_one]; exact (hr β).symm
      · intro α _ hne
        simp [show β.1 ≠ α.1 from fun h ↦ hne (Subtype.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ β) h
    change c_ratio • w ∈ _
    rw [hw_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [smul_comm]
    exact Submodule.smul_mem _ (r α) (h_one_surj α)
  let emb (b : Fin t) : InfinitePlace E ↪ InfinitePlace E × Fin t × Unit :=
    ⟨fun τ ↦ (τ, b, ()), fun _ _ h ↦ congrArg Prod.fst h⟩
  let m_b (α : InfinitePlace E →₀ ℕ) := ((U.map ι) ^ m) * α.prod fun τ k ↦ (T τ).map ι ^ k
  let w_b (α : JetIdx (InfinitePlace E) d) := c_ratio • m_b α.1
  have h_w_le :
      Submodule.span (valRingCp p) (Set.range fun α ↦ jetTrunc d (w_b α)) ≤
        Submodule.span (valRingCp p) (Set.range fun y₁ ↦ jetTrunc d (v y₁)) := by
    have h_eq : Submodule.span (valRingCp p) (Set.range fun α ↦ jetTrunc d (w_b α)) =
        (jetFrameLattice (R := valRingCp p) d ((U.map ι) ^ m) (T := fun τ ↦ (T τ).map ι)
            (fun τ ↦ by rw [constantCoeff_map, hT τ, map_zero])).map
          ((LinearMap.lsmul ℂ_[p] _ c_ratio).restrictScalars (valRingCp p)) := by
      rw [jetFrameLattice_eq_span_basis, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h_eq]
    exact h1_ge
  have h_prod_le :
      Submodule.span (valRingCp p)
          (Set.range fun parts : Fin t → JetIdx (InfinitePlace E) d ↦
            jetTrunc d (∏ b, rename (emb b) (w_b (parts b)))) ≤
        Submodule.span (valRingCp p)
          (Set.range fun j : Fin t → Matrix Unit Unit 𝔪.ResidueRing ↦
            jetTrunc d (∏ b, rename (emb b) (v (j b)))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨parts, rfl⟩
    simpa using jetTrunc_prod_rename_mem_span (S := valRingCp p) d emb (u := fun _ ↦ v)
      (a := fun _ ↦ 1) (c := fun _ ↦ 1) (m := fun b ↦ w_b (parts b))
      (fun b ↦ by simpa using h_w_le (Submodule.subset_span ⟨parts b, rfl⟩))
  have h_prod_eq :
      Submodule.span (valRingCp p)
          (Set.range fun j : Fin t → Matrix Unit Unit 𝔪.ResidueRing ↦
            jetTrunc d (∏ b, rename (emb b) (v (j b)))) =
        Submodule.span (valRingCp p) (Set.range fun y₀ : Matrix (Fin t) Unit 𝔪.ResidueRing ↦
          jetTrunc d
            ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
                (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪
                  (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
    let row (y : Matrix (Fin t) Unit 𝔪.ResidueRing) (b : Fin t) : Matrix Unit Unit 𝔪.ResidueRing :=
      fun _ _ ↦ y b ()
    have factor (y : Matrix (Fin t) Unit 𝔪.ResidueRing) :
        ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
            (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪
              (Pi.single y 1) Fock.vacVector)).map ιₚ) =
          ∏ b, rename (emb b) (v (row y b)) := by
      rw [jetSeriesPi_modDatum_fin_eq_prod, show a ^ t = ∏ _ : Fin t, a by simp,
        ← Finset.prod_smul, map_prod]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp only [v, row, W₁, emb, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, rename_C,
        rename_map, ← AlgHom.comp_apply, rename_comp_rename]
      rfl
    congr 1
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨fun b _ ↦ j b () (), congrArg (jetTrunc d) (factor (fun b _ ↦ j b () ()))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨row y, congrArg (jetTrunc d) (factor y).symm⟩
  rw [← h_prod_eq]
  refine le_trans ?_ h_prod_le
  have h_self := product_jetFrame_exact (R := valRingCp p) t d w_b c_ratio ((U.map ι) ^ m)
    (T := fun τ ↦ (T τ).map ι) (fun τ ↦ by rw [constantCoeff_map, hT τ, map_zero]) (by
      rw [jetFrameLattice_eq_span_basis, Submodule.map_span, ← Set.range_comp]; rfl)
  exact h_self.ge

/-- **General-`k` 1-copy → `t`-copy Field 3 (`level`) EXACT EQUALITY from `ERH.SplitUnitAt`:**
for EVERY CM field `E`, modulus `𝔪`, prime `p`, degree `d < p`, copy count `t`, frame power `m`,
and scalar `c_ratio`, if the 1-copy (`Unit × Unit`) `modDatum` jets satisfy BOTH:
1. 1-copy upper integrality (`∀ y₁ α, α.degree ≤ d → ∃ r : valRingCp p, coeff α (1-copy y₁) = c_ratio * r`),
2. 1-copy monomial surjectivity (`∀ α, c_ratio • jetTrunc d (monomial α.1 1) ∈ span (1-copy)`),
then the `t`-copy (`Fin t × Unit`) `modDatum` jet span EQUALS `(c_ratio ^ t) • jetFrameLattice`. -/
theorem span_jetTrunc_modDatum_eq_of_oneCopy {E K : Type} [Field E] [CMType E] [WeilData E]
    [CommRing K] (𝔪 : Modulus E) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (t m d : ℕ) (hd : d < p) (a : ℂ) (marks : InfinitePlace E → ℂ) (c_ratio : ℂ_[p])
    {ι : K →+* ℂ_[p]} {U : MvPowerSeries (InfinitePlace E) K}
    {T : InfinitePlace E → MvPowerSeries (InfinitePlace E) K}
    (hT : ∀ τ, constantCoeff (T τ) = 0) (hsplit : ERH.SplitUnitAt ι U T)
    (h_one_upper :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      ∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : InfinitePlace E →₀ ℕ), α.degree ≤ d →
        ∃ r : valRingCp p,
          coeff α (rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi marks
                (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = c_ratio * (r : ℂ_[p]))
    (h_one_surj :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      ∀ α : JetIdx (InfinitePlace E) d,
        c_ratio • jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
          Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
            jetTrunc d (rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((a • W₁.jetSeriesPi marks
                  (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
                    (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let f_pow : MvPowerSeries (InfinitePlace E × Fin t × Unit) ℂ_[p] :=
      ∏ b : Fin t, rename (fun τ ↦ (τ, b, ())) ((U.map ι) ^ m)
    let X_t : InfinitePlace E × Fin t × Unit → MvPowerSeries (InfinitePlace E × Fin t × Unit) ℂ_[p] :=
      fun y ↦ rename (fun τ' ↦ (τ', y.2.1, ())) ((T y.1).map ι)
    Submodule.span (valRingCp p) (Set.range fun y₀ : Matrix (Fin t) Unit 𝔪.ResidueRing ↦
      jetTrunc d
        ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
            (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪
              (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) =
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetSpace (InfinitePlace E × Fin t × Unit) d ℂ_[p])
        (c_ratio ^ t)).restrictScalars (valRingCp p))
      (jetFrameLattice (R := valRingCp p) d f_pow (T := X_t) (fun y ↦ by simp [X_t, hT])) := by
  classical
  let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
  let v : Matrix Unit Unit 𝔪.ResidueRing → MvPowerSeries (InfinitePlace E) ℂ_[p] :=
    fun y₁ ↦ rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
      ((a • W₁.jetSeriesPi marks
          (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪 (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)
  have h1_eq :
      Submodule.span (valRingCp p) (Set.range fun y₁ ↦ jetTrunc d (v y₁)) =
        (jetFrameLattice (R := valRingCp p) d ((U.map ι) ^ m) (T := fun τ ↦ (T τ).map ι)
            (fun τ ↦ by rw [constantCoeff_map, hT τ, map_zero])).map
          ((LinearMap.lsmul ℂ_[p] _ c_ratio).restrictScalars (valRingCp p)) := by
    rw [jetFrameLattice_pow_eq_integralJetSpace hT hsplit d m hd]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨y₁, rfl⟩
      choose r hr using fun α : JetIdx (InfinitePlace E) d ↦ h_one_upper y₁ α.1 α.2
      refine ⟨fun α ↦ (r α : ℂ_[p]), fun α _ ↦ ⟨r α, rfl⟩, ?_⟩
      ext α
      exact (hr α).symm
    · rintro _ ⟨w, hw, rfl⟩
      choose r hr using fun α : JetIdx (InfinitePlace E) d ↦ hw α (Set.mem_univ α)
      have hw_sum : w = ∑ α : JetIdx (InfinitePlace E) d,
          r α • jetTrunc d (monomial α.1 (1 : ℂ_[p])) := by
        ext β
        simp only [Finset.sum_apply, Pi.smul_apply, jetTrunc_apply, coeff_monomial]
        rw [Finset.sum_eq_single β]
        · simp only [↓reduceIte, Algebra.smul_def, mul_one]; exact (hr β).symm
        · intro α _ hne
          simp [show β.1 ≠ α.1 from fun h ↦ hne (Subtype.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ β) h
      change c_ratio • w ∈ _
      rw [hw_sum, Finset.smul_sum]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      rw [smul_comm]
      exact Submodule.smul_mem _ (r α) (h_one_surj α)
  have hprod := product_jetFrame_exact (R := valRingCp p) t d v c_ratio ((U.map ι) ^ m)
    (T := fun τ ↦ (T τ).map ι) (fun τ ↦ by rw [constantCoeff_map, hT τ, map_zero]) h1_eq
  refine Eq.trans (congrArg (Submodule.span _) ?_) hprod
  let row (y : Matrix (Fin t) Unit 𝔪.ResidueRing) (b : Fin t) : Matrix Unit Unit 𝔪.ResidueRing :=
    fun _ _ ↦ y b ()
  have factor (y : Matrix (Fin t) Unit 𝔪.ResidueRing) :
      ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
          (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪
            (Pi.single y 1) Fock.vacVector)).map ιₚ) =
        ∏ b, rename (fun τ ↦ (τ, b, ())) (v (row y b)) := by
    rw [jetSeriesPi_modDatum_fin_eq_prod, show a ^ t = ∏ _ : Fin t, a by simp,
      ← Finset.prod_smul, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp only [v, row, W₁, smul_eq_C_mul, map_mul, MvPowerSeries.map_C, rename_C,
      rename_map, ← AlgHom.comp_apply, rename_comp_rename]
    rfl
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨row y, congrArg (jetTrunc d) (factor y).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨fun b _ ↦ j b () (), congrArg (jetTrunc d) (factor (fun b _ ↦ j b () ()))⟩

end ERH.SplitUnitAt

/-! ### 6. General-`k` Field 1(i) rank-1 descent (`frame_one`): cubical formal point & host Taylor -/

namespace ERH.VacuumDescent.CubicalFibreModel

open New New.Space NumberField MvPowerSeries Filter
open scoped Topology

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

private lemma taylorAtZero_eq_of_eventuallyEq {g h : ℂ → ℂ} (heq : g =ᶠ[𝓝 0] h) :
    taylorAtZero g = taylorAtZero h := by
  obtain ⟨U, hU, hopen, h0⟩ := mem_nhds_iff.mp heq
  ext m
  rw [coeff_taylorAtZero, coeff_taylorAtZero]
  exact congrArg (· / (m.factorial : ℂ)) (Set.EqOn.iteratedDeriv_of_isOpen (s := U) hU hopen m h0)

/-- **General-`k` Field 1(i) rank-1 descent from a cubical section + `K`-rational formal point:**
given a cubical model `M` over `𝓞 K`, a global section `S`, `SignedCharts` with
`chart.sectionFunction S = a • entireTheta vacElem`, a `K`-rational formal point `x_K` landing in a
chart `i` around `0` whose line restrictions match `S i` along `chart.point (s_upper · z)`, and a
`K`-rational basis germ `B_K` for `chart.basis (s_upper · z) i`, produces `F₁ ∈ K[[Z]]` descending
`a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper vacElem` over the SAME field `K`. -/
theorem exists_frame_one_of_signedCharts_formalPoint {s : ℕ} {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    {a : ℂ} (hF : chart.sectionFunction S =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
    (s_upper : P.Φ s → ℂ)
    (i : M.chart) (hi : LandsIn (chart.point 0) (M.line.opens i))
    (x_K : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K)) ⟶ M.X)
    (hread : ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((S i _ x_K).map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦ S i _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1)))))
    (B_K : MvPowerSeries (P.Φ s) K)
    (hB_K : ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v (B_K.map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦ chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i)) :
    ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K,
      F₁.map K.val.toRingHom =
        a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem := by
  let V₁ := stdSpace (P.E s) Unit
  let F₁ : MvPowerSeries (P.Φ s × Unit) K :=
    rename (fun τ : P.Φ s ↦ (τ, ())) (B_K * S i _ x_K)
  refine ⟨F₁, ?_⟩
  apply mvPowerSeries_eq_of_forall_line
  intro v
  let v' : P.Φ s → ℂ := fun τ ↦ v (τ, ())
  let path (c : ℂ) : P.Φ s × Unit → ℂ := fun y ↦ s_upper y.1 * (c * v y)
  have hpath_eq (c : ℂ) : path c = c • fun y ↦ s_upper y.1 * v y := by
    ext y; simp [path, mul_left_comm]
  have hpath_v' (c : ℂ) : path c = fun y ↦ s_upper y.1 * (c * v' y.1) := by
    ext ⟨τ, u⟩; simp [path, v', Subsingleton.elim u ()]
  have hpath_an : AnalyticAt ℂ path 0 := by
    have : path = fun c ↦ c • fun y ↦ s_upper y.1 * v y := funext hpath_eq
    rw [this]; fun_prop
  have hpath0 : path 0 = 0 := by ext y; simp [path]
  obtain ⟨hnear_w, hS_an⟩ := chart.holomorphic 0 (hS.1 i) hi
  have hB_an : AnalyticAt ℂ (fun c ↦ chart.basis (path c) i) 0 :=
    (chart.analytic 0 i hi).comp_of_eq hpath_an hpath0
  have hSi_an : AnalyticAt ℂ (fun c ↦ S i _ (chart.point (path c))) 0 :=
    hS_an.comp_of_eq hpath_an hpath0
  have hnear_c : ∀ᶠ c : ℂ in 𝓝 0, LandsIn (chart.point (path c)) (M.line.opens i) :=
    (hpath_an.continuousAt.tendsto.mono_right (by rw [hpath0])).eventually hnear_w
  -- LHS: line restriction of `F₁.map K.val.toRingHom`.
  have h_lhs : rename (fun _ : P.Φ s × Unit ↦ ()) (rescale v (F₁.map K.val.toRingHom)) =
      rename (fun _ : P.Φ s ↦ ()) (rescale v' (B_K.map K.val.toRingHom)) *
        rename (fun _ : P.Φ s ↦ ()) (rescale v' ((S i _ x_K).map K.val.toRingHom)) := by
    have h_ren_map : F₁.map K.val.toRingHom =
        rename (fun τ : P.Φ s ↦ (τ, ())) ((B_K * S i _ x_K).map K.val.toRingHom) := by
      simp [F₁, rename_map]
    rw [h_ren_map, map_mul, map_mul, map_mul, map_mul]
    congr 1 <;>
    · rw [line_eq_subst, line_eq_subst, rename_eq_subst,
        subst_comp_subst_apply (.X_comp _) (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]
      congr 1
      funext τ
      rw [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]
  -- RHS: line restriction of `a • V₁.jetSeriesPi s_upper V₁.vacElem`.
  have h_rhs : rename (fun _ : P.Φ s × Unit ↦ ())
        (rescale v (a • V₁.jetSeriesPi s_upper V₁.vacElem)) =
      taylorAtZero (fun c : ℂ ↦ chart.sectionFunction S (path c)) := by
    have hv_mem : a • V₁.vacElem ∈ V₁.finitePart :=
      SMulMemClass.smul_mem a V₁.vacElem_mem_finitePart
    have h_ent : entireTheta (a • V₁.vacElem) = chart.sectionFunction S := by
      rw [hF]; ext z
      simp only [Space.entireTheta, Pi.smul_apply, smul_eq_mul, Space.smul_apply, mul_div_assoc]
      rfl
    rw [← (V₁.jetSeriesPi s_upper).map_smul, line_eq_subst]
    have ht := V₁.taylor_line_eq_subst_jetSeriesPi hv_mem s_upper v
    rw [h_ent] at ht
    have hlin : (fun i : P.Φ s × Unit ↦ v i • (PowerSeries.X : PowerSeries ℂ)) =
        fun p ↦ linearSeries fun _ : Unit ↦ v p := by
      funext p; simp [linearSeries, PowerSeries.X]
    rw [hlin, ← ht]
  rw [h_lhs, h_rhs, hB_K v', hread v']
  simp_rw [← hpath_v']
  rw [← taylorAtZero_mul hB_an hSi_an]
  exact (taylorAtZero_eq_of_eventuallyEq (hnear_c.mono fun c hc ↦ chart.sectionFunction_eq hS hc)).symm

/-- **General-`k` Field 1(i) rank-1 descent from a host theta section (ZERO schemes!):**
given `T : ERH.HostTheta P`, `S₀ : ERH.HostSection P b₀` (`b₀ ≠ 0`), an algebraic stage profile
`t : P.Φ s → ℂ`, a scalar `a : ℂ` whose finite vacuum values `a * vacElem (finVec x)` are algebraic
over `ℚ` (automatic from `torsion_readings` at `p = 2`), and a number field `K₀` containing the
Taylor series at `0` of every `(P.q₁ s * P.q₁ s * |discr k| * b₀)`-torsion translate of `S₀.Θ` at
scale `T.σ`, produces a finite extension `K ≥ K₀` (`[NumberField K]`) containing `t τ`,
`conj (Φ τ (P.ζ s ^ j))`, and `F₁ ∈ K[[Z]]` descending `a • V₁.jetSeriesPi (t · T.σ) vacElem`. -/
theorem _root_.ERH.HostTheta.exists_frame_one_of_hostSection_taylor {s b₀ : ℕ}
    (T : ERH.HostTheta P) (S₀ : ERH.HostSection P b₀) (hb₀ : b₀ ≠ 0)
    (t : P.Φ s → ℂ) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    {a : ℂ} (ha_alg : ∀ x : Unit → 𝔸f (P.E s),
      IsAlgebraic ℚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x)))
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (hS₀_taylor : ∀ v : P.F,
      (∃ e : 𝓞 P.F, (e : P.F) =
        ((P.q₁ s * P.q₁ s * (NumberField.discr k).natAbs * (NumberField.discr k).natAbs * b₀ : ℕ) : P.F) * v) →
      ∃ G : MvPowerSeries (InfinitePlace k) K₀,
        IsLineTaylor
          (fun u : InfinitePlace k → ℂ ↦
            (fockForm (InfinitePlace k)).thetaShift (P.hostImage v) S₀.Θ (fun ρ ↦ T.σ ρ * u ρ))
          (G.map K₀.val.toRingHom)) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), K₀ ≤ K ∧
      (∀ τ : P.Φ s, t τ ∈ K) ∧
      (∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K) ∧
      ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K,
        F₁.map K.val.toRingHom =
          a • (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem := by
  classical
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let b : ℕ := P.q₁ s * (NumberField.discr k).natAbs * b₀
  have hb_ne : b ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne (P.q₁ s))
    (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k))) hb₀
  have hbb_ne : b * b ≠ 0 := mul_self_ne_zero.2 hb_ne
  obtain ⟨F, hF_mem, hF_eq, hF_theta, hF_val⟩ := P.exists_frameVector (s := s) S₀ hb₀ V₁
  obtain ⟨Y, Γ, _, _, pt, period, coeff_f, hpt, hperiod, -, h_average, h_inversion⟩ :=
    V₁.exists_fourier_coefficients (δ := (b : P.E s)) (by simp) hbb_ne (by simp) hF_theta
  set M_f : ℂ := (((b * b) ^ Fintype.card (InfinitePlace (P.E s) × Unit) : ℕ) : ℂ) with hMf
  have hMf_ne : M_f ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hbb_ne)
  have h_values : ∑ i : Y, coeff_f i * V₁.vacElem (finVec (finiteImage (pt i))) = M_f := by
    simpa only [map_sum, map_smul, Space.theta_rho, hF_val, smul_eq_mul, mul_one, hMf,
      Nat.cast_pow] using congrArg V₁.θ h_inversion
  let phase_z (x : Y × Γ) : 𝔸f (P.E s) :=
    stdLattice.traceOneAdele * stdLattice.half *
        star (finiteImage (period x.2)) ⬝ᵥ finiteImage (period x.2) +
      stdLattice.half * star (finiteImage (-pt x.1)) ⬝ᵥ finiteImage (period x.2)
  let c_x (x : Y × Γ) : ℂ :=
    M_f⁻¹ * (a * V₁.vacElem (finVec (finiteImage (pt x.1)))) *
      stdLattice.selfDualAddChar (P.E s) (phase_z x)
  have h_vac_expand : a • V₁.vacElem =
      ∑ x : Y × Γ, c_x x • V₁.ϱ (finVec (finiteImage (period x.2 - pt x.1))) F := by
    have h_term (i : Y) : (M_f⁻¹ * (a * V₁.vacElem (finVec (finiteImage (pt i))))) •
        coeff_f i • V₁.vacElem =
        (M_f⁻¹ * (coeff_f i * V₁.vacElem (finVec (finiteImage (pt i))))) • (a • V₁.vacElem) := by
      module
    have h_sum1 : a • V₁.vacElem = ∑ i : Y,
        (M_f⁻¹ * (a * V₁.vacElem (finVec (finiteImage (pt i))))) •
          ∑ j : Γ, V₁.finHeisenbergOp (finiteImage (period j))
            (V₁.ϱ (finVec (finiteImage (-pt i))) F) := by
      have h1 : a • V₁.vacElem = ∑ i : Y,
          (M_f⁻¹ * (a * V₁.vacElem (finVec (finiteImage (pt i))))) • coeff_f i • V₁.vacElem := by
        simp only [h_term, ← Finset.sum_smul, ← Finset.mul_sum, h_values, inv_mul_cancel₀ hMf_ne,
          one_smul]
      refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [h_average i]
    rw [h_sum1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h_op : V₁.finHeisenbergOp (finiteImage (period j))
        (V₁.ϱ (finVec (finiteImage (-pt i))) F) =
        stdLattice.selfDualAddChar (P.E s) (phase_z (i, j)) •
          V₁.ϱ (finVec (finiteImage (period j - pt i))) F := by
      rw [Space.finHeisenbergOp, stdLattice.semichar, _root_.smul_apply,
        Space.rho_finVec_rho_finVec, smul_smul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
      congr 2
      rw [map_add, map_neg]
    rw [h_op, smul_smul]
  -- Adjoin `{t τ}`, `{conj (Φ τ (P.ζ s))}`, and `{c_x x}` to `K₀`.
  let S_alg : Finset ℂ :=
    (Finset.univ.image t) ∪
    (Finset.univ.image fun τ : P.Φ s ↦ conj (Φ τ (P.ζ s))) ∪
    (Finset.univ.image c_x)
  have hS_alg : ∀ z ∈ S_alg, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz12 | hz3
    · rcases Finset.mem_union.1 hz12 with hz1 | hz2
      · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hz1
        exact ht_alg τ
      · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hz2
        have hpow : (conj (Φ τ (P.ζ s))) ^ P.q₁ s = 1 := by
          rw [← map_pow, ← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one]
        exact ⟨Polynomial.X ^ P.q₁ s - 1,
          (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne (P.q₁ s))).ne_zero, by
            simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hpow]⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz3
      have hM_alg : IsAlgebraic ℚ M_f⁻¹ :=
        ((isIntegral_natCast (R := ℚ) ((b * b) ^ Fintype.card (InfinitePlace (P.E s) × Unit))).isAlgebraic).inv
      have hψ_alg : IsAlgebraic ℚ (stdLattice.selfDualAddChar (P.E s) (phase_z x)) := by
        obtain ⟨N, hN_pos, hN_pow⟩ :=
          (isOfFinOrder_ψf (E := P.E s)
            (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j * WeilData.α.val *
              star WeilData.α.val * phase_z x)).exists_pow_eq_one
        have hN_pow' : (stdLattice.selfDualAddChar (P.E s) (phase_z x)) ^ N = 1 := by
          rw [stdLattice.selfDualAddChar_apply]
          exact_mod_cast hN_pow
        exact ⟨Polynomial.X ^ N - 1, (Polynomial.monic_X_pow_sub_C 1 hN_pos.ne').ne_zero, by
          simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hN_pow']⟩
      exact (hM_alg.mul (ha_alg _)).mul hψ_alg
  let K : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (S_alg : Set ℂ)
  have hK_nf : NumberField K := numberField_sup_adjoin_finset S_alg hS_alg
  have hK₀_le : K₀ ≤ K := le_sup_left
  have htK (τ : P.Φ s) : t τ ∈ K :=
    (le_sup_right : IntermediateField.adjoin ℚ (S_alg : Set ℂ) ≤ K)
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, rfl⟩)))))
  have hζK (τ : P.Φ s) (j : ℕ) : conj (Φ τ (P.ζ s ^ j)) ∈ K := by
    have h1 : conj (Φ τ (P.ζ s)) ∈ K :=
      (le_sup_right : IntermediateField.adjoin ℚ (S_alg : Set ℂ) ≤ K)
        (IntermediateField.subset_adjoin ℚ _
          (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, rfl⟩)))))
    rw [map_pow, map_pow]
    exact pow_mem h1 j
  have hcK (x : Y × Γ) : c_x x ∈ K :=
    (le_sup_right : IntermediateField.adjoin ℚ (S_alg : Set ℂ) ≤ K)
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩))))
  refine ⟨K, hK_nf, hK₀_le, htK, hζK, ?_⟩
  let j_incl : K₀ →+* K := (IntermediateField.inclusion hK₀_le).toRingHom
  -- For each translate `x : Y × Γ` and frame index `i`, descend its shifted host Taylor series.
  let v_shift (x : Y × Γ) (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × Unit) : P.F :=
    -(P.relTraceMap s (P.zetaFrame s i.1) ((period x.2 - pt x.1) i.2)) / (P.q₁ s : P.F)
  have hv_clear (x : Y × Γ) (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × Unit) :
      ∃ e : 𝓞 P.F, (e : P.F) =
        ((P.q₁ s * P.q₁ s * (NumberField.discr k).natAbs * (NumberField.discr k).natAbs * b₀ : ℕ) : P.F) *
          v_shift x i := by
    have h_mem_b : (b : P.E s) • (period x.2 - pt x.1) ∈ idealLattice (P.E s) Unit := by
      rw [smul_sub]
      refine sub_mem ?_ (hpt x.1)
      rw [Nat.cast_smul_eq_nsmul]
      exact (idealLattice (P.E s) Unit).nsmul_mem (hperiod x.2) b
    have h_int_O : finiteImage id ((b : P.E s) * (period x.2 - pt x.1) i.2) ∈ Ô (P.E s) :=
      mem_idealLattice.1 h_mem_b i.2
    obtain ⟨e, he⟩ := P.exists_integers_eq_discr_mul_trace_mul_star h_int_O
      (P.finiteImage_zetaFrame_mem i.1)
    refine ⟨-e, ?_⟩
    have h_tr : Algebra.trace P.F (P.E s)
        (((b : P.E s) * (period x.2 - pt x.1) i.2) * star (P.zetaFrame s i.1)) =
        (b : P.F) * P.relTraceMap s (P.zetaFrame s i.1) ((period x.2 - pt x.1) i.2) := by
      have h1 : ((b : P.E s) * (period x.2 - pt x.1) i.2) * star (P.zetaFrame s i.1) =
          (b : P.F) • (star (P.zetaFrame s i.1) * (period x.2 - pt x.1) i.2) := by
        rw [Algebra.smul_def, map_natCast]; ring
      rw [h1, map_smul, smul_eq_mul, Parameters.relTraceMap]
    have hqF_ne : (P.q₁ s : P.F) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne (P.q₁ s))
    have hc : ((-e : 𝓞 P.F) : P.F) = -(e : P.F) := by simp
    rw [hc, he, h_tr]
    simp only [v_shift, b, Nat.cast_mul]
    field_simp [hqF_ne]
  choose G_shift hG_shift using fun (x : Y × Γ) (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × Unit) ↦
    hS₀_taylor (v_shift x i) (hv_clear x i)
  let rowK (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × Unit) (ρ : InfinitePlace k) :
      P.Φ s × Unit → K := fun y ↦
    if h : P.placeRow s y.1 = ρ then
      ⟨t y.1 / (P.q₁ s : ℂ) * conj (Φ y.1 (P.ζ s ^ i.1.1.val)),
        mul_mem (div_mem (htK y.1) (natCast_mem K _)) (hζK y.1 i.1.1.val)⟩
    else 0
  let F₁ : MvPowerSeries (P.Φ s × Unit) K :=
    ∑ x : Y × Γ, (⟨c_x x, hcK x⟩ : K) •
      ∏ i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × Unit,
        ((G_shift x i).map j_incl).subst fun ρ : InfinitePlace k ↦ linearSeries (rowK i ρ)
  refine ⟨F₁, ?_⟩
  rw [← (V₁.jetSeriesPi _).map_smul, h_vac_expand, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_C_mul, map_mul, map_C, (V₁.jetSeriesPi _).map_smul, smul_eq_C_mul]
  congr 1
  rw [map_prod]
  have h_jet_prod :
      V₁.jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
          (V₁.ϱ (finVec (finiteImage (period x.2 - pt x.1))) F) =
        ∏ i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × Unit,
          ((G_shift x i).map K₀.val.toRingHom).subst fun ρ : InfinitePlace k ↦
            linearSeries (Parameters.towerForm (fun τ ↦ t τ / (P.q₁ s : ℂ)) (P.zetaFrame s i.1) i.2 ρ) := by
    let μ (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × Unit) (ρ : InfinitePlace k) :
        P.Φ s × Unit → ℂ :=
      Parameters.towerForm (fun τ ↦ t τ / (P.q₁ s : ℂ)) (P.zetaFrame s i.1) i.2 ρ
    have h_lin : Differentiable ℂ (fun u : InfinitePlace k → ℂ ↦ fun ρ ↦ T.σ ρ * u ρ) := by
      fun_prop
    refine Space.jetSeriesPi_eq_prod_of_entireTheta_lineTaylor
      (Space.rho_finVec_mem_finitePart _ hF_mem)
      (fun i ↦ by
        have hΘ : Differentiable ℂ S₀.Θ := S₀.differentiable
        exact (by fun_prop : Differentiable ℂ
          ((fockForm (InfinitePlace k)).thetaShift (P.hostImage (v_shift x i)) S₀.Θ)).comp h_lin)
      (fun i ↦ hG_shift x i) (fun z ↦ ?_)
    rw [P.entireTheta_translate_frameVector S₀ hF_eq (period x.2 - pt x.1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h_arg : Parameters.frameMap (P.zetaFrame s) (P.q₁ s) i
          (fun y ↦ (t y.1 * T.σ (P.placeRow s y.1)) * z y) =
        fun ρ ↦ T.σ ρ * (μ i ρ ⬝ᵥ z) := by
      funext ρ
      rw [Parameters.frameMap_apply]
      simp only [μ, Parameters.towerForm, Parameters.rowForm, Parameters.zetaFrame, dotProduct,
        Fintype.sum_prod_type, ite_mul, zero_mul, ite_true, Finset.mul_sum, Fintype.sum_unique]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs with hρ
      · rw [hρ]; ring
      · ring
    rw [h_arg]
  rw [h_jet_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_subst (hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries _),
    MvPowerSeries.map_map]
  congr 1
  funext ρ
  simp only [linearSeries, map_sum, smul_eq_C_mul, map_mul, map_C, map_X]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  have hu : y.2 = i.2 := Subsingleton.elim y.2 i.2
  simp only [rowK, Parameters.towerForm, Parameters.rowForm, Parameters.zetaFrame, hu, ite_true]
  split_ifs <;> simp

end ERH.VacuumDescent.CubicalFibreModel

/-! ### 7. Zero-`frame_two`/zero-`hζ`/zero-`htK` and zero-`frame_one` general-`k` constructors -/

namespace ERH.VacuumDescent.CubicalFibreModel

open New New.Space NumberField ComplexConjugate MvPowerSeries
open scoped nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **Unified general-`k` `ERH.ThetaModel` existence constructor (ZERO `frame_two`, ZERO `hζ`,
ZERO `htK`, ZERO per-stage `OrdinaryFrameChart`, ZERO `hJ₀`, ZERO `vacuum_eq`, ZERO higher-rank
`frame(i)`, ZERO `frame(iii)`!):**
automatically enlarges `K₀` to adjoin `{t τ}`, `{conj (Φ τ (P.ζ s))}`, and all 2-torsion readings
of `a • θ_vac`, and accepts general 1-copy exact level (discharged by `MarkedLevelSections` OR
any 1-copy upper+lower proof). -/
theorem _root_.ERH.ThetaModel.exists_ofHostThetaAndSection {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (U₀ : MvPowerSeries (InfinitePlace k) K₀) (hU₀ : U₀.map K₀.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    {L : Type} [Field L] {σ_L : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ_L M (P.E s))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ_L) (M := M) (p := q) (N := 1) hS ≠ 0)
    (frame_one :
      ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K₀, F₁.map K₀.val.toRingHom =
        sectionScalar (P := P) hS chart theta par prim •
          (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem)
    (h_oneCopy_level :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ d →
            ∃ r : valRingCp p,
              coeff α (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                ((sectionScalar (P := P) hS chart theta par prim • W₁.jetSeriesPi marks
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                      (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
          (∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((sectionScalar (P := P) hS chart theta par prim • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))))) :
    ∃ TM : ERH.ThetaModel P s,
      TM.a = sectionScalar (P := P) hS chart theta par prim ∧
      TM.s_upper = (fun τ ↦ t τ * T.σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  classical
  let a : ℂ := sectionScalar (P := P) hS chart theta par prim
  obtain ⟨ha_ne, h_tor, h_fin_int, -⟩ :=
    sectionScalar_primitive_and_torsion_readings (P := P) hS chart theta par prim
  -- Adjoin `{t τ}` and `{conj (Φ τ (P.ζ s))}` to `K₀`.
  let S_tζ : Finset ℂ :=
    (Finset.univ.image t) ∪ (Finset.univ.image fun τ : P.Φ s ↦ conj (Φ τ (P.ζ s)))
  have hS_tζ : ∀ z ∈ S_tζ, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz1 | hz2
    · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hz1
      exact ht_alg τ
    · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hz2
      have hpow : (conj (Φ τ (P.ζ s))) ^ P.q₁ s = 1 := by
        rw [← map_pow, ← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one]
      exact ⟨Polynomial.X ^ P.q₁ s - 1,
        (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne (P.q₁ s))).ne_zero, by
          simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hpow]⟩
  let K₁ : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (S_tζ : Set ℂ)
  have hK₁_nf : NumberField K₁ := numberField_sup_adjoin_finset S_tζ hS_tζ
  have hK₀_le_K₁ : K₀ ≤ K₁ := le_sup_left
  let j₁ : K₀ →+* K₁ := (IntermediateField.inclusion hK₀_le_K₁).toRingHom
  have htK₁ (τ : P.Φ s) : t τ ∈ K₁ :=
    (le_sup_right : IntermediateField.adjoin ℚ (S_tζ : Set ℂ) ≤ K₁)
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, rfl⟩))))
  have hζK₁ (τ : P.Φ s) (j : ℕ) : conj (Φ τ (P.ζ s ^ j)) ∈ K₁ := by
    have h1 : conj (Φ τ (P.ζ s)) ∈ K₁ :=
      (le_sup_right : IntermediateField.adjoin ℚ (S_tζ : Set ℂ) ≤ K₁)
        (IntermediateField.subset_adjoin ℚ _
          (Finset.mem_coe.2 (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, rfl⟩))))
    rw [map_pow, map_pow]
    exact pow_mem h1 j
  let U₁ : MvPowerSeries (P.Φ s) K₁ := T.towerUnitOver s K₁ (U₀.map j₁) htK₁ hζK₁
  let X₁ : P.Φ s → MvPowerSeries (P.Φ s) K₁ := T.towerCoordOver s K₁ (fun ρ ↦ (Y₀ ρ).map j₁) htK₁ hζK₁
  have hU₀_K₁ : (U₀.map j₁).map K₁.val.toRingHom = T.U := by
    rw [map_map]; exact hU₀
  have hY₀_K₁ (ρ : InfinitePlace k) : ((Y₀ ρ).map j₁).map K₁.val.toRingHom = T.Y ρ := by
    rw [map_map]; exact hY₀ ρ
  have hU₁ : U₁.map K₁.val.toRingHom = T.towerUnit s t := T.map_towerUnitOver K₁ hU₀_K₁ htK₁ hζK₁
  have hX₁ (τ : P.Φ s) : (X₁ τ).map K₁.val.toRingHom = T.towerCoord s t τ :=
    T.map_towerCoordOver K₁ hY₀_K₁ htK₁ hζK₁ τ
  have hU₁_ne0 : constantCoeff U₁ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg constantCoeff hU₁
    rw [constantCoeff_map, h0, map_zero] at h1
    exact T.constantCoeff_towerUnit_ne s t h1.symm
  have hX₁_zero (τ : P.Φ s) : constantCoeff (X₁ τ) = 0 := by
    have h1 := congrArg constantCoeff (hX₁ τ)
    rw [constantCoeff_map, T.constantCoeff_towerCoord] at h1
    exact (map_eq_zero_iff K₁.val.toRingHom K₁.val.toRingHom.injective).1 h1
  have hJ₀ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0 := by
    obtain ⟨p₀, -, hp₀, hspl₀⟩ := P.exists_gt_prime_splitsCompletely_E s 2
    have : Fact p₀.Prime := ⟨hp₀⟩
    let : PadicPlace p₀ := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p₀)) (algebraMap ℚ ℂ).injective
      (algebraMap ℚ (PadicAlgCl p₀)).injective).choose⟩
    intro h0
    have h1 := (hT_split p₀ hspl₀).2.2.2
    rw [h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hJ₁ : IsUnit (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (X₁ i)).det :=
    New.Parameters.isUnit_det_linearPart_of_towerCoord T t ht_ne hJ₀ K₁ X₁ hX₁
  have h_split₁ : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp K₁.val.toRingHom) U₁ X₁ := fun {p} _ _ hspl ↦
    T.splitUnit_tower t K₁ U₁ hU₁ X₁ hX₁ hspl (hT_split p hspl) (ht_unit p hspl)
  have h_frame₁ : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K₁, F₁.map K₁.val.toRingHom =
      a • (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
        (stdSpace (P.E s) Unit).vacElem := by
    obtain ⟨F₀, hF₀⟩ := frame_one
    exact ⟨F₀.map j₁, by rw [map_map]; exact hF₀⟩
  obtain ⟨TM, hMa, hMs, hMv, hK₁_le_TM, hTM_U, hTM_X⟩ :=
    ERH.ThetaModel.exists_of_torsion_readings P s K₁ a ha_ne
      (fun τ ↦ t τ * T.σ (P.placeRow s τ)) (fun τ ↦ mul_ne_zero (ht_ne τ) (T.σ_ne _))
      U₁ hU₁_ne0 X₁ hX₁_zero hJ₁ h_frame₁
      (T.thetaModel_upper t K₁ h_fin_int U₁ hU₁ X₁ hX₁ hT_int)
      (fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hl hs₀ hs₁ hn hcop 𝔪 h𝔪 d hd c_v hc_v ↦ by
        have hs : SplitsCompletely (P.E s) p := hl.elim (fun h ↦ h ▸ hs₀) (fun h ↦ h ▸ hs₁)
        have hdp : d < p := by
          obtain ⟨h₀, h₁⟩ := le_min_iff.mp hd
          rcases hl with rfl | rfl <;> omega
        obtain ⟨h_up, h_lo⟩ := h_oneCopy_level hp₀ hp₁ hne hl hs₀ hs₁ hn hcop 𝔪 h𝔪 d hd c_v hc_v
        exact ERH.SplitUnitAt.span_jetTrunc_modDatum_eq_of_oneCopy 𝔪 12 (p₀ * p₁) d hdp a
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ)))
          (c_v / ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))))
          hX₁_zero (h_split₁ hs) h_up h_lo)
      h_split₁ (P.exists_gt_prime_splitsCompletely_E s) h_tor
  exact ⟨TM, hMa, hMs, hMv, hK₀_le_K₁.trans hK₁_le_TM, hTM_U.trans hU₁,
    fun τ ↦ (hTM_X τ).trans (hX₁ τ)⟩

/-- **Coupled general-`k` `ThetaModelSection` eliminating `frame_one` as well (single-line
complex-fibre `cube_fib`, parameterized `BottomCMTransport` family `B` per `erh-31` check record 62):**
discharges **`frame_one`, `vacuum_eq`, `T.v = 1`, `hJ₀`, per-stage `OrdinaryFrameChart`,
higher-rank `frame(i)`, and `frame(iii)` AUTOMATICALLY** from `PrincipalThetaModel` +
`K`-rational formal point `x_K` + basis germ `B_K`. -/
noncomputable def thetaModelSection_ofHostThetaAndPrincipalModel_of_formalPoint {s : ℕ}
    {H : SerreTensorHeight P.F}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ) (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    (htK : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    (D : PrincipalThetaModel K)
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left))
    (u : Uniformisation
      ((Over.pullback (complexBase K.val.toRingHom)).obj D.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := K.val.toRingHom) (M := D.model par) u) D.section)
    (pairing : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor).torsionCharts
        D.isSection).PrincipalWeilComparison q (if q = 2 then 3 else 2))
    (sections :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
        TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
          (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
          ∃ G : LevelPrimeJetImage.MarkedLevelSections 𝔪 p d
            (sectionScalar (P := P) D.isSection chart theta par
              (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q))
            (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))),
            ‖(ιₚ G.c : ℂ_[p])‖ = 1)
    (i : (D.model (D.parallelogramLaw_of_complexCube cube_fib)).chart)
    (hi :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      LandsIn (chart.point 0) ((D.model par).line.opens i))
    (x_K : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K)) ⟶
      (D.model (D.parallelogramLaw_of_complexCube cube_fib)).X)
    (hread :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((D.section i _ x_K).map K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            D.section i _ (chart.point (fun y ↦ (t y.1 * T.σ (P.placeRow s y.1)) * (c * v y.1)))))
    (B_K : MvPowerSeries (P.Φ s) K)
    (hB_K :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (B_K.map K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ (t y.1 * T.σ (P.placeRow s y.1)) * (c * v y.1)) i))
    (frame_two :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
        TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
          (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
      ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
        ratShift γ₂
          (sectionScalar (P := P) D.isSection chart theta par
              (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q) •
            (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K)
    (B : ∀ σ : ℂ ≃+* ℂ, BottomCMTransport P σ)
    (fibres : ∀ w : InfinitePlace K,
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ActualClassDivisor P s K.val.toRingHom w.embedding (D.model par) D.section (B _))
    (degree :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      -(H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) ≤
        (vacuumMetric (M := D.model par) D.basis
          (fun w ↦ actualClassUniformization ((fibres w).toFibreChart D.isSection))).normalizedDegree) :
    let par := D.parallelogramLaw_of_complexCube cube_fib
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
      (M := D.model par) u lat D.isSection divisor
    let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
      TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
        (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
    ThetaModelSection P s
      (ERH.ThetaModel.ofHostThetaAndSection T t ht_ne K U₀ hU₀ Y₀ hY₀ htK hζ ht_unit
        hT_int hT_split D.isSection chart theta par
        (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q) sections
        (exists_frame_one_of_signedCharts_formalPoint D.isSection chart
          (sectionScalar_spec (P := P) D.isSection chart theta par
            (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q)).2
          (fun τ ↦ t τ * T.σ (P.placeRow s τ)) i hi x_K hread B_K hB_K)
        frame_two) H := by
  let par := D.parallelogramLaw_of_complexCube cube_fib
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K.val.toRingHom)
    (M := D.model par) u lat D.isSection divisor
  let theta (q : ℕ) [Fact q.Prime] [PadicPlace q] :=
    TorsionCharts.reducedThetaStructure_of_weilPairing chart D.isSection par
      (D.reduced_ne_zero K.val.toRingHom par q) (pairing q)
  have hframe₁ := exists_frame_one_of_signedCharts_formalPoint D.isSection chart
    (sectionScalar_spec (P := P) D.isSection chart theta par
      (fun q _ _ ↦ D.reduced_ne_zero K.val.toRingHom par q)).2
    (fun τ ↦ t τ * T.σ (P.placeRow s τ)) i hi x_K hread B_K hB_K
  exact thetaModelSection_ofHostThetaAndPrincipalModel T t ht_ne K U₀ hU₀ Y₀ hY₀ htK hζ ht_unit
    hT_int hT_split D cube_fib u lat divisor pairing sections hframe₁ frame_two B fibres degree

/-! ### 8. Étale-coordinate `frame_one` discharge (`FormalPoint`) & `PrincipalThetaMarking` integration -/

open Filter in
open scoped Topology in
/-- **General-`k` Field 1(i) rank-1 descent from étale coordinates at the origin (NO `x_K`, NO
`hread`!):**
given an affine open `V ≤ M.line.opens i` around the `K`-origin of `M.group` with étale coordinates
`z : ι → Γ(M.X, V)` whose Taylor expansions along `chart.point (s_upper · w)` have coefficients in
`K` (`l : ι → MvPowerSeries (P.Φ s) K`), constructs the formal point `x_K` automatically via
`New.existsUnique_formalPoint_of_coords`, verifies its line restrictions on every regular section
of `V` via 1-variable uniqueness over `PowerSeries ℂ`, and discharges `frame_one` over `K`. -/
theorem exists_frame_one_of_signedCharts_etaleChart {s : ℕ} {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    {a : ℂ} (hF : chart.sectionFunction S =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
    (s_upper : P.Φ s → ℂ)
    (i : M.chart) (V : M.X.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ M.line.opens i)
    {ι : Type} (z : ι → Γ(M.X, V)) (hz : IsEtaleChart M.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin) V)
    (l : ι → MvPowerSeries (P.Φ s) K)
    (hl : ∀ (j : ι) (v : P.Φ s → ℂ),
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((l j).map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1)))))
    (B_K : MvPowerSeries (P.Φ s) K)
    (hB_K : ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v (B_K.map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦ chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i)) :
    ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K,
      F₁.map K.val.toRingHom =
        a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem := by
  let b_K : CommRingCat.of (𝓞 K) ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap (𝓞 K) K)
  let x₀ : Spec (CommRingCat.of K) ⟶ M.X := specMap (algebraMap (𝓞 K) K) ≫ M.origin
  have hx₀ : x₀ ≫ M.group.hom = Spec.map b_K := by
    change (specMap (algebraMap (𝓞 K) K) ≫ M.origin) ≫ M.group.hom = Spec.map b_K
    rw [Category.assoc, show M.origin ≫ M.group.hom = 𝟙 _ from Over.w (0 : _ ⟶ M.group),
      Category.comp_id]
  have hpt0 : chart.point 0 = specMap K.val.toRingHom ≫ x₀ := by
    have h0 : chart.point 0 = complexBase K.val.toRingHom ≫ M.origin := by
      let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
        Over.homMk (complexBase K.val.toRingHom)
      have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h0]
    change complexBase K.val.toRingHom ≫ M.origin =
      specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) ≫ M.origin
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have h0_V_ℂ : LandsIn (chart.point 0) V := hpt0 ▸ h0_V.comp _
  have hi : LandsIn (chart.point 0) (M.line.opens i) := h0_V_ℂ.mono hV_le
  have hcc_line {R : Type} [CommRing R] (F : MvPowerSeries (P.Φ s) R) (v : P.Φ s → R) :
      PowerSeries.constantCoeff (rename (fun _ : P.Φ s ↦ ()) (rescale v F)) = constantCoeff F := by
    change coeff (0 : Unit →₀ ℕ) (rename (fun _ : P.Φ s ↦ ()) (rescale v F)) = coeff 0 F
    rw [show (0 : Unit →₀ ℕ) = Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) 0 by simp, coeff_rename]
    rw [Finset.sum_eq_single (0 : P.Φ s →₀ ℕ)]
    · simp [coeff_rescale]
    · intro d hd hd0
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hd
      exfalso
      apply hd0
      ext τ
      have hsum : d.degree = 0 := by
        have h1 : (Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d).degree = d.degree := by
          change (Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d).sum (fun _ m ↦ m) = d.sum (fun _ m ↦ m)
          exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        rw [← h1, hd]; simp
      have hle : d τ ≤ d.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ τ)
      rw [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · intro hnot
      exfalso; apply hnot
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finsupp.mapDomain_zero]
  have hl₀ (j : ι) : constantCoeff (l j) = PointFn.ofSection (z j) (CommRingCat.of K) x₀ := by
    apply K.val.injective
    change K.val.toRingHom (constantCoeff (l j)) = _
    rw [← constantCoeff_map, ← hcc_line ((l j).map K.val.toRingHom) 0, hl j 0]
    have hconst : (fun c : ℂ ↦ PointFn.ofSection (z j) _
        (chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * (0 : P.Φ s → ℂ) y.1)))) =
        fun _ : ℂ ↦ PointFn.ofSection (z j) _ (chart.point 0) := by
      funext c
      exact congrArg (fun p ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point p))
        (funext fun y ↦ by simp)
    rw [hconst, taylorAtZero_const, PowerSeries.constantCoeff_C, hpt0]
    exact PointFn.isRegularOn_ofSection (z j) (CommRingCat.ofHom K.val.toRingHom) x₀ h0_V
  obtain ⟨x_K, ⟨hxK_f, hxK_V, hxK_coords, hxK_eval⟩, -⟩ :=
    New.existsUnique_formalPoint_of_coords hV hz hx₀ h0_V l hl₀
  refine exists_frame_one_of_signedCharts_formalPoint hS chart hF s_upper i hi x_K ?_ B_K hB_K
  intro v
  let path (c : ℂ) : P.Φ s × Unit → ℂ := fun y ↦ s_upper y.1 * (c * v y.1)
  have hpath_eq (c : ℂ) : path c = c • fun y : P.Φ s × Unit ↦ s_upper y.1 * v y.1 := by
    ext y; simp [path, mul_left_comm]
  have hpath_an : AnalyticAt ℂ path 0 := by
    have : path = fun c ↦ c • fun y : P.Φ s × Unit ↦ s_upper y.1 * v y.1 := funext hpath_eq
    rw [this]; fun_prop
  have hpath0 : path 0 = 0 := by ext y; simp [path]
  have hnear_V : ∀ᶠ c : ℂ in 𝓝 0, LandsIn (chart.point (path c)) V :=
    (hpath_an.continuousAt.tendsto.mono_right (by rw [hpath0])).eventually
      (chart.holomorphic 0 (PointFn.isRegularOn_ofSection (0 : Γ(M.X, V))) h0_V_ℂ).1
  have han_sec (s_V : Γ(M.X, V)) :
      AnalyticAt ℂ (fun c : ℂ ↦ PointFn.ofSection s_V _ (chart.point (path c))) 0 :=
    (chart.holomorphic 0 (PointFn.isRegularOn_ofSection s_V) h0_V_ℂ).2.comp_of_eq hpath_an hpath0
  -- Construct the 1-variable Taylor ring hom `Φ_v : Γ(M.X, V) →+* PowerSeries ℂ`.
  let Φ_v : Γ(M.X, V) →+* PowerSeries ℂ :=
    { toFun := fun s_V ↦ taylorAtZero (fun c : ℂ ↦ PointFn.ofSection s_V _ (chart.point (path c)))
      map_one' := by
        have heq : (fun c : ℂ ↦ PointFn.ofSection (1 : Γ(M.X, V)) _ (chart.point (path c))) =ᶠ[𝓝 0]
            fun _ : ℂ ↦ (1 : ℂ) := hnear_V.mono fun c hc ↦ by
          dsimp only; rw [PointFn.ofSection_eq hc, map_one]
        rw [taylorAtZero_eq_of_eventuallyEq heq, taylorAtZero_const, map_one]
      map_mul' := fun a₁ a₂ ↦ by
        have heq : (fun c : ℂ ↦ PointFn.ofSection (a₁ * a₂) _ (chart.point (path c))) =ᶠ[𝓝 0]
            fun c : ℂ ↦ PointFn.ofSection a₁ _ (chart.point (path c)) *
              PointFn.ofSection a₂ _ (chart.point (path c)) :=
          hnear_V.mono fun c hc ↦ by
            dsimp only; rw [PointFn.ofSection_eq hc, PointFn.ofSection_eq hc, PointFn.ofSection_eq hc,
              map_mul]
        rw [taylorAtZero_eq_of_eventuallyEq heq, taylorAtZero_mul (han_sec a₁) (han_sec a₂)]
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ by
        have heq : (fun c : ℂ ↦ PointFn.ofSection (a₁ + a₂) _ (chart.point (path c))) =ᶠ[𝓝 0]
            fun c : ℂ ↦ PointFn.ofSection a₁ _ (chart.point (path c)) +
              PointFn.ofSection a₂ _ (chart.point (path c)) :=
          hnear_V.mono fun c hc ↦ by
            dsimp only; rw [PointFn.ofSection_eq hc, PointFn.ofSection_eq hc, PointFn.ofSection_eq hc,
              map_add]
        rw [taylorAtZero_eq_of_eventuallyEq heq, taylorAtZero_add (han_sec a₁) (han_sec a₂)] }
  -- Compare `y₁` (line restriction of `x_K`) and `y₂` (`Spec.map Φ_v ≫ hV.fromSpec`) over `PowerSeries ℂ`.
  let lineHom : MvPowerSeries (P.Φ s) K →+* PowerSeries ℂ :=
    ((rename fun _ : P.Φ s ↦ ()).toRingHom.comp (rescale v)).comp (MvPowerSeries.map K.val.toRingHom)
  let y₁ : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ M.X := Spec.map (CommRingCat.ofHom lineHom) ≫ x_K
  let y₂ : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ M.X := Spec.map (CommRingCat.ofHom Φ_v) ≫ hV.fromSpec
  let b_ℂ : CommRingCat.of (𝓞 K) ⟶ CommRingCat.of ℂ :=
    CommRingCat.ofHom (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
  have hx₀_ℂ : chart.point 0 ≫ M.group.hom = Spec.map b_ℂ := by
    rw [hpt0, Category.assoc, hx₀, specMap, ← Spec.map_comp]
    rfl
  have hΦ_const (s_V : Γ(M.X, V)) :
      PowerSeries.constantCoeff (Φ_v s_V) = PointFn.ofSection s_V _ (chart.point 0) := by
    change PowerSeries.constantCoeff (taylorAtZero fun c : ℂ ↦
        PointFn.ofSection s_V _ (chart.point (path c))) = _
    rw [constantCoeff_taylorAtZero, hpath0]
  obtain ⟨_, -, h_uniq⟩ := New.existsUnique_formalPoint_of_coords (σ := Unit) hV hz hx₀_ℂ h0_V_ℂ
    (fun j ↦ Φ_v (z j)) (fun j ↦ hΦ_const (z j))
  have hy₁_eq_y₂ : y₁ = y₂ := by
    refine (h_uniq y₁ ⟨?_, hxK_V.comp _, fun j ↦ ?_, ?_⟩).trans
      (h_uniq y₂ ⟨?_, landsIn_fromSpec hV _, fun j ↦ ?_, ?_⟩).symm
    · rw [Category.assoc, hxK_f, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
      change rename (fun _ : P.Φ s ↦ ()) (rescale v ((C (algebraMap (𝓞 K) K r)).map K.val.toRingHom)) =
        C (K.val (algebraMap (𝓞 K) K r))
      rw [MvPowerSeries.map_C, line_eq_subst, subst_C]
      rfl
    · rw [PointFn.isRegularOn_ofSection (z j) (CommRingCat.ofHom lineHom) x_K hxK_V, hxK_coords j]
      exact hl j v
    · have hcomp : CommRingCat.ofHom (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := K)) ≫
          CommRingCat.ofHom K.val.toRingHom =
          CommRingCat.ofHom lineHom ≫
            CommRingCat.ofHom (MvPowerSeries.constantCoeff (σ := Unit) (R := ℂ)) :=
        CommRingCat.hom_ext (RingHom.ext fun F ↦ by
          change K.val.toRingHom (constantCoeff F) =
            PowerSeries.constantCoeff (rename (fun _ ↦ ()) (rescale v (F.map K.val.toRingHom)))
          rw [hcc_line, constantCoeff_map])
      change Spec.map (CommRingCat.ofHom (MvPowerSeries.constantCoeff (σ := Unit) (R := ℂ))) ≫
          Spec.map (CommRingCat.ofHom lineHom) ≫ x_K = chart.point 0
      rw [← Category.assoc, ← Spec.map_comp, ← hcomp, Spec.map_comp, Category.assoc, hxK_eval, hpt0]
    · let ρ_V : CommRingCat.of (𝓞 K) ⟶ Γ(M.X, V) := Spec.preimage (hV.fromSpec ≫ M.group.hom)
      have hρ_V : Spec.map ρ_V = hV.fromSpec ≫ M.group.hom := Spec.map_preimage _
      rw [Category.assoc, ← hρ_V, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
      change Φ_v (ρ_V r) = PowerSeries.C (K.val (algebraMap (𝓞 K) K r))
      have h_eq : (fun c : ℂ ↦ PointFn.ofSection (ρ_V r) _ (chart.point (path c))) =ᶠ[𝓝 0]
          fun _ : ℂ ↦ K.val (algebraMap (𝓞 K) K r) := hnear_V.mono fun c hc ↦ by
        dsimp only
        rw [PointFn.ofSection_eq hc]
        have h1 : Spec.map (ρ_V ≫ PointFn.evalSection (chart.point (path c)) hc) = Spec.map b_ℂ := by
          rw [Spec.map_comp, hρ_V, ← Category.assoc, PointFn.map_evalSection_fromSpec hV hc]
          exact Over.w (chart.expMap (path c))
        exact congrArg (fun f : CommRingCat.of (𝓞 K) ⟶ CommRingCat.of ℂ ↦ f.hom r)
          (Spec.map_injective h1)
      rw [show Φ_v (ρ_V r) =
          taylorAtZero (fun c ↦ PointFn.ofSection (ρ_V r) _ (chart.point (path c))) from rfl,
        taylorAtZero_eq_of_eventuallyEq h_eq, taylorAtZero_const]
    · exact PointFn.ofSection_map_fromSpec hV (z j) (CommRingCat.ofHom Φ_v)
    · refine PointFn.point_eq_of_ofSection_eq hV ((landsIn_fromSpec hV _).comp _) h0_V_ℂ fun s_V ↦ ?_
      rw [PointFn.isRegularOn_ofSection s_V _ _ (landsIn_fromSpec hV _),
        PointFn.ofSection_map_fromSpec hV s_V (CommRingCat.ofHom Φ_v)]
      exact hΦ_const s_V
  obtain ⟨s_sec, hs_sec⟩ := ((hS.1 i).mono hV_le).exists_ofSection
  have h1 : rename (fun _ : P.Φ s ↦ ()) (rescale v ((S i _ x_K).map K.val.toRingHom)) = S i _ y₁ :=
    (hS.1 i (CommRingCat.ofHom lineHom) x_K (hxK_V.mono hV_le)).symm
  rw [h1, hy₁_eq_y₂, ← hs_sec _ y₂ (landsIn_fromSpec hV _),
    PointFn.ofSection_map_fromSpec hV s_sec (CommRingCat.ofHom Φ_v)]
  exact taylorAtZero_eq_of_eventuallyEq (hnear_V.mono fun c hc ↦ hs_sec _ _ hc)

/-- **Automatic `K`-rationality of `chart.basis 0 i` from rigidification:**
on any `CubicalFibreModel (Spec (𝓞 K))` with `SignedCharts K.val.toRingHom`, the value of the
signed basis at `0` in any origin chart `i` lies in `K` unconditionally (as the inverse of the
`K`-valued rigidification at `0`). -/
theorem SignedCharts.basis_zero_mem_K {s : ℕ} {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    (i : M.chart) (hi : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin) (M.line.opens i)) :
    chart.basis 0 i ∈ K := by
  have hi_pull : LandsIn (specMap (algebraMap (𝓞 K) K)) ((M.line.pull M.origin).opens i) :=
    landsIn_preimage.2 hi
  have hi_cx : LandsIn (complexBase K.val.toRingHom) ((M.line.pull M.origin).opens i) := by
    have hcomp : complexBase K.val.toRingHom =
        specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) := by
      rw [complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
    rw [hcomp]
    exact hi_pull.comp _
  have hreg := M.rigidified.1.1 i (CommRingCat.ofHom K.val.toRingHom)
    (specMap (algebraMap (𝓞 K) K)) hi_pull
  have hcomp : specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) =
      complexBase K.val.toRingHom := by
    rw [complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
  change M.rigidification i (CommRingCat.of ℂ)
      (specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K)) =
    K.val (M.rigidification i (CommRingCat.of K) (specMap (algebraMap (𝓞 K) K))) at hreg
  rw [hcomp] at hreg
  have hrig := chart.rigidified i hi_cx
  rw [hreg] at hrig
  have hne : K.val (M.rigidification i (CommRingCat.of K) (specMap (algebraMap (𝓞 K) K))) ≠ 0 :=
    right_ne_zero_of_mul (hrig.symm ▸ one_ne_zero)
  have heq : chart.basis 0 i =
      (K.val (M.rigidification i (CommRingCat.of K) (specMap (algebraMap (𝓞 K) K))))⁻¹ :=
    eq_inv_of_mul_eq_one_left hrig
  rw [heq]
  exact inv_mem (Subtype.prop _)

/-- **Zero-`B_K`, zero-shift Field 1(i) rank-1 descent from normalized `U` & centered étale
coordinates `X` over `K`:**
eliminates `B_K` and `l` completely when `U : MvPowerSeries (P.Φ s) K` reads the normalized basis
`chart.basis (s_upper · w) i / chart.basis 0 i` and `X : P.Φ s → MvPowerSeries (P.Φ s) K` reads
the centered étale coordinates `z j (chart.point (s_upper · w)) - z j (0)`. -/
theorem exists_frame_one_of_signedCharts_etaleChart_of_normalizedBasis {s : ℕ}
    {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    {a : ℂ} (hF : chart.sectionFunction S =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
    (s_upper : P.Φ s → ℂ)
    (i : M.chart) (V : M.X.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ M.line.opens i)
    {ι : Type} (z : ι → Γ(M.X, V)) (hz : IsEtaleChart M.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin) V)
    (X : ι → MvPowerSeries (P.Φ s) K)
    (hX : ∀ (j : ι) (v : P.Φ s → ℂ),
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X j).map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (z j) _ (chart.point 0)))
    (U : MvPowerSeries (P.Φ s) K)
    (hU : ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v (U.map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i / chart.basis 0 i)) :
    ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K,
      F₁.map K.val.toRingHom =
        a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem := by
  let x₀ : Spec (CommRingCat.of K) ⟶ M.X := specMap (algebraMap (𝓞 K) K) ≫ M.origin
  have hpt0 : chart.point 0 = specMap K.val.toRingHom ≫ x₀ := by
    have h0 : chart.point 0 = complexBase K.val.toRingHom ≫ M.origin := by
      let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
        Over.homMk (complexBase K.val.toRingHom)
      have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h0]
    change complexBase K.val.toRingHom ≫ M.origin =
      specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) ≫ M.origin
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have h0_V_ℂ : LandsIn (chart.point 0) V := hpt0 ▸ h0_V.comp _
  have hi_0 : LandsIn (chart.point 0) (M.line.opens i) := h0_V_ℂ.mono hV_le
  have hb0_mem : chart.basis 0 i ∈ K := chart.basis_zero_mem_K i (h0_V.mono hV_le)
  let b0K : K := ⟨chart.basis 0 i, hb0_mem⟩
  let z0K (j : ι) : K := PointFn.ofSection (z j) (CommRingCat.of K) x₀
  have hz0_eq (j : ι) : K.val (z0K j) = PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0) := by
    rw [hpt0]
    exact (PointFn.isRegularOn_ofSection (z j) (CommRingCat.ofHom K.val.toRingHom) x₀ h0_V).symm
  refine exists_frame_one_of_signedCharts_etaleChart hS chart hF s_upper i V hV hV_le z hz h0_V
    (fun j ↦ X j + C (z0K j)) (fun j v ↦ ?_) (C b0K * U) (fun v ↦ ?_)
  · rw [map_add, map_C, map_add, map_add, hX j v, show rescale v (C (K.val.toRingHom (z0K j))) =
        C (K.val (z0K j)) by rw [rescale_eq_subst, subst_C]; rfl, rename_C, hz0_eq j]
    have hpath_an : AnalyticAt ℂ (fun c : ℂ ↦ fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1)) 0 := by
      have : (fun c : ℂ ↦ fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1)) =
          fun c ↦ c • fun y : P.Φ s × Unit ↦ s_upper y.1 * v y.1 := by
        funext c; ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this]; fun_prop
    have han_z : AnalyticAt ℂ (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1)))) 0 :=
      (chart.holomorphic 0 (PointFn.isRegularOn_ofSection (z j)) h0_V_ℂ).2.comp_of_eq hpath_an
        (by ext y; simp)
    have han_sub : AnalyticAt ℂ (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0)) 0 :=
      han_z.sub analyticAt_const
    change _ + PowerSeries.C (PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0)) = _
    rw [← taylorAtZero_const (PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0)),
      ← taylorAtZero_add han_sub analyticAt_const]
    congr 1; funext c; ring
  · rw [map_mul, map_C, map_mul, map_mul, hU v,
      show rescale v (C (K.val.toRingHom b0K)) = C (chart.basis 0 i) by
        rw [rescale_eq_subst, subst_C]; rfl,
      rename_C]
    have hpath_an : AnalyticAt ℂ (fun c : ℂ ↦ fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1)) 0 := by
      have : (fun c : ℂ ↦ fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1)) =
          fun c ↦ c • fun y : P.Φ s × Unit ↦ s_upper y.1 * v y.1 := by
        funext c; ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this]; fun_prop
    have han_b : AnalyticAt ℂ (fun c : ℂ ↦
        chart.basis (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1)) i) 0 :=
      (chart.analytic 0 i hi_0).comp_of_eq hpath_an (by ext y; simp)
    change PowerSeries.C (chart.basis 0 i) * _ = _
    rw [← taylorAtZero_const (chart.basis 0 i),
      ← taylorAtZero_mul analyticAt_const (han_b.div_const)]
    congr 1; funext c
    exact mul_div_cancel₀ _ (chart.nonzero 0 i hi_0)

/-- **General-`k` `ERH.ThetaModel` directly from ONE nonzero complex section on a cubical model
(`PrincipalThetaMarking` + `GeneralThetaModel`):**
eliminates `PrincipalThetaModel`, `HasSignedThetaDivisor`, `reduced_ne_zero`, `frame_two`, `hζ`,
`htK`, `hJ₀`, per-stage `OrdinaryFrameChart`, `vacuum_eq`, higher-rank `frame(i)`, and `frame(iii)`
all at once by principalizing the model over `L ≥ K₀` via
`PrincipalThetaMarking.exists_marked_principalModel_of_geometric_section` and feeding the resulting
marked primitive generator into `ERH.ThetaModel.exists_ofHostThetaAndSection`. -/
theorem exists_thetaModel_of_hostTheta_and_geometricSection {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (U₀ : MvPowerSeries (InfinitePlace k) K₀) (hU₀ : U₀.map K₀.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀)))}
    (u : Uniformisation ((Over.pullback (complexBase K₀.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (C : SignedCharts K₀.val.toRingHom M (P.E s)) (marked : C.expMap = markedExpMap u)
    (s_geom : (ThetaPushforward.lineOver (S := ℂ) M.group M.line).H0 ℂ) (hs_geom : s_geom ≠ 0)
    (par : M.line.picClass.ParallelogramLaw)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    (h_on_principal :
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (hKL : K₀ ≤ L)
        (b : Module.Basis Unit (𝓞 L) ((PrincipalThetaModel.lineOver M.group M.line hKL).H0 (𝓞 L)))
        (par' : (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
          symm b).line.picClass.ParallelogramLaw)
        (u' : Uniformisation ((Over.pullback (complexBase L.val.toRingHom)).obj
          (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
            symm b).group) (InfinitePlace (P.E s) × Unit → ℂ))
        (lat' : u'.lattice = realLattice (P.E s) Unit)
        (div' : HasSignedThetaDivisor (P := P) (n := s)
          (M := (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
            symm b).model par') (markedExpMap u')
          (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
            symm b).section),
        let D := PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
          symm b
        let chart' := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := L.val.toRingHom)
          (M := D.model par') u' lat' D.isSection div'
        (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          Nonempty ((chart'.torsionCharts D.isSection).ReducedThetaStructure q (if q = 2 then 3 else 2))) ∧
        (∀ (theta' : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
            Nonempty ((chart'.torsionCharts D.isSection).ReducedThetaStructure q (if q = 2 then 3 else 2))),
          let a := sectionScalar (P := P) D.isSection chart' theta' par'
            (fun q _ _ ↦ D.reduced_ne_zero L.val.toRingHom par' q)
          (∃ F₁ : MvPowerSeries (P.Φ s × Unit) L, F₁.map L.val.toRingHom =
            a • (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
              (stdSpace (P.E s) Unit).vacElem) ∧
          (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
            {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
            SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
            β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
            Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
            ∀ 𝔪 : Modulus (P.E s),
              𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
            ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
            ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
              let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
              let marks : P.Φ s → ℂ :=
                fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))
              let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
              (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ d →
                ∃ r : valRingCp p,
                  coeff α (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                    ((a • W₁.jetSeriesPi marks
                        (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                          (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
              (∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
                (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                  Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                    JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                      ((a • W₁.jetSeriesPi marks
                          (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                            (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))))))) :
    ∃ TM : ERH.ThetaModel P s,
      TM.s_upper = (fun τ ↦ t τ * T.σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  obtain ⟨L, hL_nf, hKL, hgen⟩ :=
    exists_marked_principalModel_of_geometric_section (P := P) (n := s) u lat C marked s_geom
      hs_geom par symm
  obtain ⟨b, par', u', lat', -, div', prim'⟩ := hgen L le_rfl
  let D := PrincipalThetaModel.ofBaseChange M.group M.line (hKL.trans le_rfl) M.rigidification
    M.rigidified symm b
  let chart' := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := L.val.toRingHom)
    (M := D.model par') u' lat' D.isSection div'
  obtain ⟨theta', h_fl⟩ := h_on_principal L (hKL.trans le_rfl) b par' u' lat' div'
  obtain ⟨h_frame₁, h_oneCopy⟩ := h_fl theta'
  let jKL : K₀ →+* L := (IntermediateField.inclusion hKL).toRingHom
  have hU₀_L : (U₀.map jKL).map L.val.toRingHom = T.U := by rw [MvPowerSeries.map_map]; exact hU₀
  have hY₀_L (ρ : InfinitePlace k) : ((Y₀ ρ).map jKL).map L.val.toRingHom = T.Y ρ := by
    rw [MvPowerSeries.map_map]; exact hY₀ ρ
  obtain ⟨TM, -, hMs, hMv, hL_le, hU, hX⟩ :=
    ERH.ThetaModel.exists_ofHostThetaAndSection T t ht_ne ht_alg L (U₀.map jKL) hU₀_L
      (fun ρ ↦ (Y₀ ρ).map jKL) hY₀_L ht_unit hT_int hT_split D.isSection chart' theta' par'
      (fun q _ _ ↦ D.reduced_ne_zero L.val.toRingHom par' q) h_frame₁ h_oneCopy
  exact ⟨TM, hMs, hMv, hKL.trans hL_le, hU, hX⟩

/-! ### 9. `ERH.HasScaledHostSection` and `P.HasIntegralVacuum` from Field 5 (`torsion_readings`) alone

Using `StageConjugateBound.Space.exists_norm_ringHom_ratShift_le` (`erh-30`), `HostSectionOfStage`
(`erh-25`), and `VacuumFromStage` (`erh-25`), EVERY totally real field `k` obtains:
* `ERH.HasScaledHostSection P` from ONE single stage `s₀` having `p`-integral rational torsion
  readings (with **ZERO `ERH.ThetaModel`**, **ZERO archimedean bound**, **ZERO `YuanZhangAveraged`**,
  and **ZERO Bost–Moret-Bailly**);
* **full primitive `P.HasIntegralVacuum`** directly from stagewise `p`-integral primitive torsion
  readings (discharged by `sectionScalar_primitive_and_torsion_readings`, or by
  `PhysicalCMVariety` + `PrincipalThetaMarking` with ZERO `ERH.ThetaModel`, ZERO `metric`,
  ZERO `content`, ZERO `degree`, ZERO `arch`, and ZERO `vacuum_eq`!). -/

/-- **One stage with `p`-integral rational torsion readings gives `ERH.HasScaledHostSection P`**
for EVERY totally real field `k` (ZERO `ERH.ThetaModel`, ZERO archimedean bound, ZERO Bost,
ZERO Colmez): `p = 2` integrality forces algebraicity of every rational reading,
`StageConjugateBound.Space.exists_norm_ringHom_ratShift_le` gives a uniform conjugate cap `M₀`,
and `ERH.HostSection.ofStage` descends to `P.F`. -/
theorem _root_.ERH.hasScaledHostSection_of_torsionReadings {s₀ : ℕ} {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (h_tor : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s₀),
      ‖ιₚ (ratShift γ (a₀ • (stdSpace (P.E s₀) Unit).entireTheta
        (stdSpace (P.E s₀) Unit).vacElem) 0)‖ ≤ 1) :
    ERH.HasScaledHostSection P := by
  let F₀ : (InfinitePlace (P.E s₀) × Unit → ℂ) → ℂ :=
    a₀ • (stdSpace (P.E s₀) Unit).entireTheta (stdSpace (P.E s₀) Unit).vacElem
  have h_alg (γ : Unit → P.E s₀) : IsAlgebraic ℚ (ratShift γ F₀ 0) :=
    New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
      let _ : PadicPlace 2 := ⟨complexToCp ι⟩
      exact h_tor 2 γ
  obtain ⟨M₀, hM₀⟩ := (stdSpace (P.E s₀) Unit).exists_norm_ringHom_ratShift_le a₀ h_alg
  have hθ : IsThetaFunction (idealLattice (P.E s₀) Unit) F₀ :=
    (stdSpace (P.E s₀) Unit).isThetaFunction_iff.2 ⟨a₀, rfl⟩
  obtain ⟨t, ht, hρ⟩ := ERH.VacuumDescent.exists_twoTorsion_smul_vacElem_ne_zero
    (E := P.E s₀) (n := Unit) ha₀
  change ratShift t F₀ 0 ≠ 0 at hρ
  set G : (InfinitePlace (P.E s₀) × Unit → ℂ) → ℂ := ratShift t F₀ with hG_def
  have hG : Differentiable ℂ G := by
    have hF₀ := hθ.differentiable
    exact (by fun_prop : Differentiable ℂ ((fockForm _).thetaShift (realImage t) F₀))
  have h_shift : ∀ x : 𝓞 P.F,
      signedShift (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (((2 : ℕ) : P.F) * (x : P.F))) G = G := by
    intro x
    have hγ₀ : (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (x : P.F)) ∈ idealLattice (P.E s₀) Unit := by
      rw [mem_idealLattice, stdLattice.mem_stdLattice]
      intro i
      exact Parameters.finiteImage_coe_mem (⟨_, x.isIntegral_coe.algebraMap⟩ : 𝓞 (P.E s₀))
    have h_eq : (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (((2 : ℕ) : P.F) * (x : P.F))) =
        (2 : P.E s₀) • fun _ : Unit ↦ algebraMap P.F (P.E s₀) (x : P.F) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Nat.cast_ofNat, map_ofNat]
    rw [h_eq]
    exact New.signedShift_two_smul_ratShift hθ ht hγ₀
  let S_host : ERH.HostSection P (2 * Module.finrank P.F (P.E s₀)) :=
    ERH.HostSection.ofStage G hG hρ 2 h_shift
  refine ⟨2 * Module.finrank P.F (P.E s₀), S_host, G 0 ^ Module.finrank P.F (P.E s₀),
    M₀ ^ Module.finrank P.F (P.E s₀),
    mul_ne_zero two_ne_zero Module.finrank_pos.ne', pow_ne_zero _ hρ, ?_, ?_⟩
  all_goals
    have h_val (y : P.F) : ∃ (ζ : ℂ) (γ : Unit → P.E s₀), IsOfFinOrder ζ ∧
        G 0 ^ Module.finrank P.F (P.E s₀) * S_host.reading y =
        (ζ * ratShift γ F₀ 0) ^ Module.finrank P.F (P.E s₀) := by
      set γ : Unit → P.E s₀ :=
        fun _ ↦ algebraMap P.F (P.E s₀) (y / (Module.finrank P.F (P.E s₀) : P.F))
      refine ⟨Complex.exp (Real.pi * Complex.I * ratRiemannForm γ t), γ + t, ?_, ?_⟩
      · rw [exp_ratRiemannForm]
        exact isOfFinOrder_ψf _
      · change G 0 ^ Module.finrank P.F (P.E s₀) *
            (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S_host.Θ 0 = _
        rw [ERH.HostSection.thetaShift_ofStage_zero, div_pow,
          mul_div_cancel₀ _ (pow_ne_zero _ hρ), hG_def, ratShift_ratShift]
        rfl
  · intro p _ _ y
    obtain ⟨ζ, γ, hζ, h⟩ := h_val y
    have h1 : ‖ιₚ ζ‖ = 1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder hζ).norm_eq_one
    rw [h, map_pow, norm_pow, map_mul, norm_mul, h1, one_mul]
    exact pow_le_one₀ (norm_nonneg _) (h_tor p γ)
  · intro σ y
    obtain ⟨ζ, γ, hζ, h⟩ := h_val y
    have h1 : ‖σ ζ‖ = 1 := ((σ : ℂ →* ℂ).isOfFinOrder hζ).norm_eq_one
    rw [h, map_pow, norm_pow, map_mul, norm_mul, h1, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM₀ (σ : ℂ →+* ℂ) γ) _

/-- **One stage cubical section package gives `ERH.HasScaledHostSection P` directly**
(ZERO `ERH.ThetaModel`, ZERO archimedean bound, ZERO Bost, ZERO Colmez). -/
theorem _root_.ERH.hasScaledHostSection_of_oneStage_cubicalSection {s₀ : ℕ}
    {L : Type} [Field L] {σ_L : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ_L M (P.E s₀))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ_L) (M := M) (p := q) (N := 1) hS ≠ 0) :
    ERH.HasScaledHostSection P := by
  obtain ⟨ha_ne, h_tor, -, -⟩ :=
    sectionScalar_primitive_and_torsion_readings (P := P) hS chart theta par prim
  exact ERH.hasScaledHostSection_of_torsionReadings ha_ne h_tor

/-- **Full primitive `P.HasIntegralVacuum` for EVERY totally real `k` from Field 5
(`torsion_readings` + primitivity) ALONE** (ZERO `ERH.ThetaModel`, ZERO `frame`, ZERO `upper`,
ZERO `level`, ZERO `split_unit`, ZERO `YuanZhangAveraged`, ZERO Bost–Moret-Bailly, ZERO
archimedean bound!). -/
theorem _root_.New.Parameters.hasIntegralVacuum_of_primitive_torsionReadings
    (a : ℕ → ℂ) (ha_ne : ∀ s : ℕ, a s ≠ 0)
    (h_tor : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a s • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a s • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1) :
    P.HasIntegralVacuum := by
  classical
  obtain ⟨b₀, S, ρ, M_host, hb₀, hρ, h_int, h_arch⟩ :=
    ERH.hasScaledHostSection_of_torsionReadings (P := P) (s₀ := 0) (ha_ne 0) (h_tor 0)
  set B₀ : ℝ := max M_host 1 with hB₀_def
  have hB₀ : 1 ≤ B₀ := le_max_right _ _
  set L : ℕ := (NumberField.discr k).natAbs * b₀ with hL_def
  have hL : 0 < L :=
    Nat.pos_of_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)) hb₀)
  set C₀ : ℕ := ⌈4 * Real.log B₀⌉₊ + 2 * L * Module.finrank ℚ k with hC₀_def
  refine ⟨C₀ + 1, fun s ↦ ?_⟩
  obtain ⟨c₀, hc₀_ne, hc₀_int, hc₀_arch⟩ :=
    Parameters.exists_integral_bounded_vacuum_of_hostSection S hb₀ ρ hρ
      h_int (fun σ y ↦ (h_arch σ y).trans (le_max_left _ _)) s
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have hq1 : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hc₀_arch' : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c₀ * V₁.vacElem (finVec x))‖ ≤ Real.exp (C₀ * P.q₁ s ^ 2) := by
    intro σ x
    have h_pow : B₀ ^ (4 * P.q₁ s) ≤ Real.exp ((⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
      have h1 : B₀ ^ (4 * P.q₁ s) = Real.exp (((4 * P.q₁ s : ℕ) : ℝ) * Real.log B₀) := by
        rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le one_pos hB₀)]
      rw [h1]
      refine Real.exp_le_exp.2 ?_
      have h2 : 4 * Real.log B₀ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (0 : ℝ) ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) := Nat.cast_nonneg _
      have hq2 : (P.q₁ s : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
      rw [Nat.cast_mul, Nat.cast_ofNat]
      calc 4 * (P.q₁ s : ℝ) * Real.log B₀ = 4 * Real.log B₀ * (P.q₁ s : ℝ) := by ring
        _ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one hq1)
        _ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq2 h3
    calc ‖σ (c₀ * V₁.vacElem (finVec x))‖
        ≤ ((((L * P.q₁ s) ^ 2) ^ Fintype.card (InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) *
            B₀ ^ (4 * P.q₁ s) := hc₀_arch σ x
      _ ≤ Real.exp (L * P.q₁ s) ^ (2 * Module.finrank ℚ k * P.q₁ s) *
            Real.exp ((⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
          mul_le_mul (Parameters.sq_mul_q₁_pow_card_infinitePlace_le P s L hL) h_pow
            (pow_nonneg (le_trans zero_le_one hB₀) _) (pow_nonneg (Real.exp_pos _).le _)
      _ = Real.exp (C₀ * P.q₁ s ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast [hC₀_def]
          ring
  have h_mem : a s • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem (a s) V₁.vacElem_mem_finitePart
  have h_eth : entireTheta (a s • V₁.vacElem) = a s • entireTheta V₁.vacElem := by
    ext z; simp [V₁, entireTheta, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (a s • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ (a s • entireTheta V₁.vacElem) 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  refine Parameters.exists_primitive_vacuumScale_of_finset hc₀_ne hc₀_int hc₀_arch' {a s} ?_ ?_
  · intro c hc p _ _ x
    rw [Finset.mem_singleton.1 hc]
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s,
        ratShift γ (a s • entireTheta V₁.vacElem) 0 = (a s • V₁.vacElem) (finVec x) :=
      h_range.subset ⟨x, rfl⟩
    rw [← V₁.smul_apply, ← hγ]
    exact h_tor s p γ
  · intro p _ _
    obtain ⟨γ, hγ⟩ := h_prim s p
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Unit → 𝔸f (P.E s),
        (a s • V₁.vacElem) (finVec x₀) = ratShift γ (a s • entireTheta V₁.vacElem) 0 :=
      h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨a s, Finset.mem_singleton_self _, x₀, by rw [← V₁.smul_apply, hx₀]; exact hγ⟩

/-- **Full primitive `P.HasIntegralVacuum` for EVERY totally real `k` from stage cubical sections
ALONE (ZERO `ERH.ThetaModel`, ZERO `metric`, ZERO `content`, ZERO `degree`, ZERO `arch`,
ZERO `vacuum_eq`, ZERO `YuanZhangAveraged`, ZERO Bost–Moret-Bailly!):**
uses only 5 fields of `ThetaModelSection` (`model`, `S`/`section_mem`, `chart`, `theta`,
`parallelogram`, `primitive`). -/
theorem hasIntegralVacuum_of_cubicalSections_alone
    (h_stage : ∀ s : ℕ,
      ∃ (L : Type) (_ : Field L) (σ_L : L →+* ℂ)
        (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
        (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
        (chart : SignedCharts σ_L M (P.E s)),
        (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2))) ∧
        M.line.picClass.ParallelogramLaw ∧
        (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          reducedPowerSection (σ := σ_L) (M := M) (p := q) (N := 1) hS ≠ 0)) :
    P.HasIntegralVacuum := by
  choose L hL σ_L M S hS chart htheta hpar hprim using h_stage
  let a (s : ℕ) : ℂ := sectionScalar (P := P) (hS s) (chart s) (htheta s) (hpar s) (hprim s)
  have hspec (s : ℕ) :=
    sectionScalar_primitive_and_torsion_readings (P := P) (hS s) (chart s) (htheta s) (hpar s) (hprim s)
  exact P.hasIntegralVacuum_of_primitive_torsionReadings a (fun s ↦ (hspec s).1)
    (fun s p _ _ γ ↦ (hspec s).2.1 p γ) (fun s p _ _ ↦ (hspec s).2.2.2 p)

/-- **Full primitive `P.HasIntegralVacuum` for EVERY totally real `k` directly from `PhysicalCMVariety`
(`erh-12`) + `PrincipalThetaMarking` (`erh-19`) + `StageConjugateBound` (`erh-30`) — ZERO
`ERH.ThetaModel`, ZERO `YuanZhangAveraged`, ZERO Bost–Moret-Bailly, ZERO `Uniformisation`,
ZERO `PrincipalThetaModel`, ZERO `HasSignedThetaDivisor`, ZERO `reduced_ne_zero`!**
At each stage `s`, given an integral cubical model `M_s` over `𝓞 K_s` whose complex fibre is
additively isomorphic to the unconditional `P.cmVariety s` (`PhysicalCMVariety.lean`), a compatible
`SignedCharts`, ONE nonzero complex section on `M_s.line`, `ParallelogramLaw`, symmetry, and
`ReducedThetaStructure` on the principalized model, proves `P.HasIntegralVacuum`. -/
theorem hasIntegralVacuum_of_iso_cmVariety_and_geometricSection
    (h_stage : ∀ s : ℕ,
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
        (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
        (j : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj M.group)
        (hj : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom),
        let hu : HasCMUniformisation K.val.toRingHom M P s :=
          HasCMUniformisation.of_iso_cmVariety j hj
        ∃ (C : SignedCharts K.val.toRingHom M (P.E s))
          (s_geom : (ThetaPushforward.lineOver (S := ℂ) M.group M.line).H0 ℂ)
          (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line),
          C.expMap = markedExpMap hu.choose ∧
          s_geom ≠ 0 ∧
          M.line.picClass.ParallelogramLaw ∧
          (∀ (L : IntermediateField ℚ ℂ) [NumberField L] (hKL : K ≤ L)
            (b : Module.Basis Unit (𝓞 L) ((PrincipalThetaModel.lineOver M.group M.line hKL).H0 (𝓞 L)))
            (par' : (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification
              M.rigidified symm b).line.picClass.ParallelogramLaw)
            (u' : Uniformisation ((Over.pullback (complexBase L.val.toRingHom)).obj
              (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification
                M.rigidified symm b).group) (InfinitePlace (P.E s) × Unit → ℂ))
            (lat' : u'.lattice = realLattice (P.E s) Unit)
            (div' : HasSignedThetaDivisor (P := P) (n := s)
              (M := (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification
                M.rigidified symm b).model par') (markedExpMap u')
              (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification
                M.rigidified symm b).section),
            let D := PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification
              M.rigidified symm b
            let chart' := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := L.val.toRingHom)
              (M := D.model par') u' lat' D.isSection div'
            ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
              Nonempty ((chart'.torsionCharts D.isSection).ReducedThetaStructure q
                (if q = 2 then 3 else 2)))) :
    P.HasIntegralVacuum := by
  refine hasIntegralVacuum_of_cubicalSections_alone fun s ↦ ?_
  obtain ⟨K, hK_nf, M, j, hj, C, s_geom, hsymm, hC_exp, hs_geom, hpar, htheta⟩ := h_stage s
  let hu : HasCMUniformisation K.val.toRingHom M P s :=
    HasCMUniformisation.of_iso_cmVariety j hj
  obtain ⟨L, hL_nf, hKL, hgen⟩ :=
    exists_marked_principalModel_of_geometric_section (P := P) (n := s)
      hu.choose hu.choose_spec C hC_exp s_geom hs_geom hpar hsymm
  obtain ⟨b, par', u', lat', -, div', -⟩ := hgen L le_rfl
  let D := PrincipalThetaModel.ofBaseChange M.group M.line (hKL.trans le_rfl) M.rigidification
    M.rigidified hsymm b
  let chart' := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := L.val.toRingHom)
    (M := D.model par') u' lat' D.isSection div'
  exact ⟨L, inferInstance, L.val.toRingHom, D.model par', D.section, D.isSection, chart',
    htheta L (hKL.trans le_rfl) b par' u' lat' div', par',
    fun q _ _ ↦ D.reduced_ne_zero L.val.toRingHom par' q⟩

end ERH.VacuumDescent.CubicalFibreModel

end
