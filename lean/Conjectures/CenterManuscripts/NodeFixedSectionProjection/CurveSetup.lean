import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.Base

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

section SmoothPoint

/-- A local domain of Krull dimension 1 with principal maximal ideal is a DVR,
and any Curve.Place dominating it has the same valuation ring and gives its generator order 1. -/
private lemma dvr_dominate_place {L A F : Type} [Field L] [Field F] [Algebra L F]
    [IsFunctionField L F] [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra A F] [IsFractionRing A F] (m : Ideal A) [m.IsPrime]
    (P : Place L F) (hA_le : ∀ a : A, algebraMap A F a ∈ P.ring)
    (hunit : ∀ s : m.primeCompl, IsUnit (⟨algebraMap A F s.val, hA_le s.val⟩ : P.ring))
    (hlt : ∀ g : A, g ∈ m → P.1 (algebraMap A F g) < 1)
    (gen : A) (hgen_ne0 : algebraMap A F gen ≠ 0)
    (hM_gen : ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra A R] [IsLocalization.AtPrime R m]
      [IsLocalRing R] [IsNoetherianRing R],
      IsLocalRing.maximalIdeal R = Ideal.span {algebraMap A R gen}) :
    (∀ z : F, z ∈ P.ring ↔ ∃ (a : A) (s : m.primeCompl), z = algebraMap A F a / algebraMap A F s.val) ∧
    P.ord (algebraMap A F gen) = 1 := by
  let R := Localization.AtPrime m
  have : IsDomain R := IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing m.primeCompl R inferInstance
  have hM_span : IsLocalRing.maximalIdeal R = Ideal.span {algebraMap A R gen} := hM_gen R
  have hM_ne_bot : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    intro hbot
    have h0 : algebraMap A R gen = 0 := by
      have hm : algebraMap A R gen ∈ IsLocalRing.maximalIdeal R := by
        rw [hM_span]; exact Ideal.subset_span (Set.mem_singleton _)
      rw [hbot, Ideal.mem_bot] at hm; exact hm
    have hg0 : gen = 0 := IsLocalization.injective R m.primeCompl_le_nonZeroDivisors
      (h0.trans (map_zero _).symm)
    exact hgen_ne0 (by simp [hg0])
  have hM_pr : (IsLocalRing.maximalIdeal R).IsPrincipal := ⟨⟨algebraMap A R gen, hM_span⟩⟩
  have : IsPrincipalIdealRing R :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := R)).out 5 1).mp hM_pr
  have : IsDiscreteValuationRing R := { not_a_field' := hM_ne_bot }
  let ι : R →+* F := IsLocalization.lift (M := m.primeCompl) (g := algebraMap A F) fun s =>
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp
      (nonZeroDivisors.ne_zero (m.primeCompl_le_nonZeroDivisors s.property)))
  have hι_alg (a : A) : ι (algebraMap A R a) = algebraMap A F a :=
    IsLocalization.lift_eq _ a
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj m.primeCompl r
    have ha0 : algebraMap A F a = 0 := by
      have := congrArg ι hs
      rw [map_mul, hr, zero_mul, hι_alg] at this
      exact this.symm
    have h0 : a = 0 := IsFractionRing.injective A F (ha0.trans (map_zero _).symm)
    rw [h0, map_zero] at hs
    have hsu := IsLocalization.map_units R s
    exact hsu.mul_left_eq_zero.mp (by simpa using hs)
  have hι_mem_P (r : R) : ι r ∈ P.ring := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj m.primeCompl r
    have hmul : ι r * algebraMap A F s.val = algebraMap A F a := by
      have := congrArg ι hs; simpa [map_mul, hι_alg] using this
    obtain ⟨w, hw⟩ := (hunit s).exists_right_inv
    have hws : algebraMap A F s.val * w.val = 1 := congrArg Subtype.val hw
    have : ι r = algebraMap A F a * w.val := by
      calc ι r = ι r * (algebraMap A F s.val * w.val) := by rw [hws, mul_one]
        _ = (ι r * algebraMap A F s.val) * w.val := by ring
        _ = algebraMap A F a * w.val := by rw [hmul]
    rw [this]; exact P.ring.mul_mem _ _ (hA_le a) w.property
  have hgen_irr : Irreducible (algebraMap A R gen) := by
    have hM_max : (IsLocalRing.maximalIdeal R).IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
    have hprime : Prime (algebraMap A R gen) := by
      rw [← Ideal.span_singleton_prime (fun h0 =>
        hgen_ne0 (by have := hι_alg gen; rw [h0, map_zero] at this; exact this.symm)), ← hM_span]
      exact hM_max.isPrime
    exact hprime.irreducible
  have hring_iff (z : F) : z ∈ P.ring ↔ z ∈ Set.range ι := by
    constructor
    · intro hz
      by_contra hzR
      have hz0 : z ≠ 0 := fun h0 => hzR ⟨0, by simp [h0]⟩
      obtain ⟨a0, b0, hb0, hab0⟩ := IsFractionRing.div_surjective (A := A) z
      let a : R := algebraMap A R a0
      let b : R := algebraMap A R b0
      have ha0 : a ≠ 0 := fun h0 => hz0 (by
        have : a0 = 0 := IsLocalization.injective R m.primeCompl_le_nonZeroDivisors
          (h0.trans (map_zero _).symm)
        rw [← hab0, this, map_zero, zero_div])
      have hb0' : b ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb0
        (IsLocalization.injective R m.primeCompl_le_nonZeroDivisors
          (h0.trans (map_zero _).symm))
      obtain ⟨ka, ua, ha_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hgen_irr
      obtain ⟨kb, ub, hb_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0' hgen_irr
      have hge : kb ≤ ka := by
        by_contra hlt_k
        push Not at hlt_k
        have hpos : 0 < kb - ka := by omega
        let k : ℕ := kb - ka
        have hfact : algebraMap A F gen ^ k * z = ι (ua * ub⁻¹ : Rˣ).val := by
          have hgen_f : ι (algebraMap A R gen) = algebraMap A F gen := hι_alg gen
          have ha_f : algebraMap A F a0 = ι (ua : R) * algebraMap A F gen ^ ka := by
            have := congrArg ι ha_eq; simpa [a, map_mul, map_pow, hι_alg, hgen_f] using this
          have hb_f : algebraMap A F b0 = ι (ub : R) * algebraMap A F gen ^ kb := by
            have := congrArg ι hb_eq; simpa [b, map_mul, map_pow, hι_alg, hgen_f] using this
          have hub_ne : ι (ub : R) ≠ 0 := fun h0 => ub.ne_zero (hι_inj (h0.trans (map_zero _).symm))
          have hinv_eq : ι (ub⁻¹ : Rˣ).val = (ι (ub : R))⁻¹ :=
            eq_inv_of_mul_eq_one_left (by
              have h1 : ι ((ub⁻¹ : Rˣ).val * (ub : R)) = ι 1 := congrArg ι ub.inv_mul
              rw [map_mul, map_one] at h1; exact h1)
          rw [← hab0, ha_f, hb_f, Units.val_mul, map_mul, hinv_eq]
          have hsplit : algebraMap A F gen ^ kb =
              algebraMap A F gen ^ ka * algebraMap A F gen ^ k := by
            rw [← pow_add, show ka + k = kb by omega]
          rw [hsplit]
          field_simp [hgen_ne0, hub_ne]
        have hinv_P : (algebraMap A F gen)⁻¹ ∈ P.ring := by
          let r : R := (ub * ua⁻¹ : Rˣ).val * algebraMap A R gen ^ (k - 1)
          have : (algebraMap A F gen)⁻¹ = ι r * z := by
            have h1 : algebraMap A F gen ^ k = algebraMap A F gen * algebraMap A F gen ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            have hmul : algebraMap A F gen * (ι r * z) = 1 := by
              calc algebraMap A F gen * (ι r * z)
                  = ι (ub * ua⁻¹ : Rˣ).val * (algebraMap A F gen ^ k * z) := by
                      dsimp only [r]; rw [map_mul, map_pow, hι_alg, h1]; ring
                _ = ι (ub * ua⁻¹ : Rˣ).val * ι (ua * ub⁻¹ : Rˣ).val := by rw [hfact]
                _ = ι ((ub * ua⁻¹) * (ua * ub⁻¹) : Rˣ).val := by rw [← map_mul]; rfl
                _ = 1 := by simp
            exact (eq_inv_of_mul_eq_one_right hmul).symm
          rw [this]; exact P.ring.mul_mem _ _ (hι_mem_P r) hz
        have hlt_gen : P.1 (algebraMap A F gen) < 1 := hlt gen (by
          have hm_mem : algebraMap A R gen ∈ IsLocalRing.maximalIdeal R := by
            rw [hM_span]; exact Ideal.subset_span (Set.mem_singleton _)
          by_contra hnm
          exact (IsLocalRing.mem_maximalIdeal _).mp hm_mem
            (IsLocalization.map_units R (⟨gen, hnm⟩ : m.primeCompl)))
        have hle_inv : P.1 (algebraMap A F gen)⁻¹ ≤ 1 := hinv_P
        have h1 : (1 : ℤᵐ⁰) < 1 := by
          calc (1 : ℤᵐ⁰) = P.1 ((algebraMap A F gen)⁻¹ * algebraMap A F gen) := by
                rw [inv_mul_cancel₀ hgen_ne0, map_one]
            _ = P.1 (algebraMap A F gen)⁻¹ * P.1 (algebraMap A F gen) := map_mul _ _ _
            _ ≤ 1 * P.1 (algebraMap A F gen) := mul_le_mul' hle_inv le_rfl
            _ < 1 := by simpa using hlt_gen
        exact lt_irrefl _ h1
      apply hzR
      refine ⟨(ua * ub⁻¹ : Rˣ).val * algebraMap A R gen ^ (ka - kb), ?_⟩
      have ha_f : algebraMap A F a0 = ι (ua : R) * algebraMap A F gen ^ ka := by
        have := congrArg ι ha_eq; simpa [a, map_mul, map_pow, hι_alg] using this
      have hb_f : algebraMap A F b0 = ι (ub : R) * algebraMap A F gen ^ kb := by
        have := congrArg ι hb_eq; simpa [b, map_mul, map_pow, hι_alg] using this
      have hub_ne : ι (ub : R) ≠ 0 := fun h0 => ub.ne_zero (hι_inj (h0.trans (map_zero _).symm))
      have hinv_eq : ι (ub⁻¹ : Rˣ).val = (ι (ub : R))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          have h1 : ι ((ub⁻¹ : Rˣ).val * (ub : R)) = ι 1 := congrArg ι ub.inv_mul
          rw [map_mul, map_one] at h1; exact h1)
      rw [← hab0, ha_f, hb_f, map_mul, Units.val_mul, map_mul, map_pow, hι_alg, hinv_eq]
      have hsplit : algebraMap A F gen ^ ka =
          algebraMap A F gen ^ kb * algebraMap A F gen ^ (ka - kb) := by
        rw [← pow_add, Nat.add_sub_cancel' hge]
      rw [hsplit]
      field_simp [hgen_ne0, hub_ne]
    · rintro ⟨r, rfl⟩; exact hι_mem_P r
  refine ⟨?_, ?_⟩
  · intro z
    rw [hring_iff z]
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj m.primeCompl r
      have hs_ne : algebraMap A F s.val ≠ 0 :=
        mt IsFractionRing.to_map_eq_zero_iff.mp
          (nonZeroDivisors.ne_zero (m.primeCompl_le_nonZeroDivisors s.property))
      refine ⟨a, s, (eq_div_iff hs_ne).mpr ?_⟩
      have := congrArg ι hs; simpa [map_mul, hι_alg] using this
    · rintro ⟨a, s, rfl⟩
      refine ⟨IsLocalization.mk' R a s, ?_⟩
      have hs_ne : algebraMap A F s.val ≠ 0 :=
        mt IsFractionRing.to_map_eq_zero_iff.mp
          (nonZeroDivisors.ne_zero (m.primeCompl_le_nonZeroDivisors s.property))
      apply (eq_div_iff hs_ne).mpr
      have hspec := congrArg ι (IsLocalization.mk'_spec' R a s)
      rw [map_mul, hι_alg, hι_alg] at hspec
      rw [mul_comm]; exact hspec
  · have hgen_m : gen ∈ m := by
      have hm_mem : algebraMap A R gen ∈ IsLocalRing.maximalIdeal R := by
        rw [hM_span]; exact Ideal.subset_span (Set.mem_singleton _)
      by_contra hnm
      exact (IsLocalRing.mem_maximalIdeal _).mp hm_mem
        (IsLocalization.map_units R (⟨gen, hnm⟩ : m.primeCompl))
    have hgen_pos : 0 < P.ord (algebraMap A F gen) :=
      (P.valuation_lt_one_iff hgen_ne0).mp (hlt gen hgen_m)
    let t := P.uniformizer
    have ht_ord : P.ord t = 1 := P.ord_uniformizer
    obtain ⟨rt, hrt⟩ := (hring_iff t).mp (P.valuation_le_one_iff.mpr (by omega))
    have hrt_mem : rt ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have htw : t * ι w = 1 := by rw [← hrt, ← map_mul, hw, map_one]
      have hw_ge : 0 ≤ P.ord (ι w) := P.valuation_le_one_iff.mp (hι_mem_P w)
      have h0 : P.ord t + P.ord (ι w) = 0 := by
        rw [← P.1.ord_mul (fun h0 => by simp [h0] at ht_ord)
          (fun h0 => by simp [h0] at htw), htw, P.1.ord_one]
      omega
    rw [hM_span, Ideal.mem_span_singleton] at hrt_mem
    obtain ⟨r, hr⟩ := hrt_mem
    have htr : t = algebraMap A F gen * ι r := by
      rw [← hrt, hr, map_mul, hι_alg]
    have hr_ne : ι r ≠ 0 := fun h0 => by rw [h0, mul_zero] at htr; simp [htr] at ht_ord
    have hr_ge : 0 ≤ P.ord (ι r) := P.valuation_le_one_iff.mp (hι_mem_P r)
    have heq : P.1.ord t = P.1.ord (algebraMap A F gen * ι r) := congrArg P.1.ord htr
    rw [P.1.ord_mul hgen_ne0 hr_ne] at heq
    have ht_ord' : P.1.ord t = 1 := ht_ord
    have hgen_pos' : 0 < P.1.ord (algebraMap A F gen) := hgen_pos
    have hr_ge' : 0 ≤ P.1.ord (ι r) := hr_ge
    change P.1.ord (algebraMap A F gen) = 1
    omega

/-- A smooth affine point of a plane model has a unique place above it,
and the non-vanishing pderiv identifies the other coordinate as a uniformizer. -/
private lemma smooth_point_core {L F : Type} [Field L] [IsAlgClosed L] [Field F] [Algebra L F]
    [IsFunctionField L F] {f : MvPolynomial (Fin 2) L} {x₀ x₁ : F}
    (hm : IsPlaneModel f x₀ x₁) (hdeg0_ne : f.degreeOf 0 ≠ 0) (u : Fin 2 → L) (hu : eval u f = 0)
    (hsm : ∃ i : Fin 2, eval u (pderiv i f) ≠ 0) :
    ∃ P : Place L F,
      (P ∈ fibre L x₀ (u 0) ∧ P ∈ fibre L x₁ (u 1)) ∧
      (∀ Q : Place L F, Q ∈ fibre L x₀ (u 0) ∧ Q ∈ fibre L x₁ (u 1) → Q = P) ∧
      (∀ i : Fin 2, eval u (pderiv i f) ≠ 0 →
        P.ord (![x₀, x₁] (1 - i) - algebraMap L F (u (1 - i))) = 1) ∧
      (∀ z : F, z ∈ P.ring ↔ ∃ p s : MvPolynomial (Fin 2) L,
        eval u s ≠ 0 ∧ z * aeval ![x₀, x₁] s = aeval ![x₀, x₁] p) := by
  classical
  have hex : ∃ P : Place L F, ∀ i, P ∈ fibre L (![x₀, x₁] i) (u i) :=
    hm.toIsIrreducibleEquation.exists_mem_fibre hu
  obtain ⟨P₀, hP₀⟩ := hex
  have hP_pair : P₀ ∈ fibre L x₀ (u 0) ∧ P₀ ∈ fibre L x₁ (u 1) :=
    ⟨by simpa using hP₀ 0, by simpa using hP₀ 1⟩
  -- Define the coordinate ring A = image of aeval ![x₀, x₁] inside F.
  let φ : MvPolynomial (Fin 2) L →ₐ[L] F := aeval ![x₀, x₁]
  let A : Subalgebra L F := φ.range
  have hA_gen : Algebra.adjoin L (Set.range ![x₀, x₁]) = A := by
    rw [Algebra.adjoin_range_eq_range_aeval]
  -- Evaluation at u descends to A because ker φ = (f) ≤ ker (eval u).
  have hker : RingHom.ker φ.rangeRestrict ≤ RingHom.ker (aeval u) := by
    intro g hg
    have hg0 : φ g = 0 := congrArg Subtype.val hg
    have hdvd : f ∣ g := (hm.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd g).mp hg0
    change aeval u g = 0
    obtain ⟨r, rfl⟩ := hdvd
    rw [map_mul, show aeval u f = eval u f from rfl, hu, zero_mul]
  let evA : A →ₐ[L] L :=
    (Ideal.Quotient.liftₐ (RingHom.ker φ.rangeRestrict) (aeval u) (fun g hg => hker hg)).comp
      (Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective).symm.toAlgHom
  have hevA (g : MvPolynomial (Fin 2) L) : evA (φ.rangeRestrict g) = eval u g := by
    change (Ideal.Quotient.liftₐ (RingHom.ker φ.rangeRestrict) (aeval u) (fun g hg => hker hg))
      ((Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective).symm
        (φ.rangeRestrict g)) = eval u g
    have : (Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective).symm
        (φ.rangeRestrict g) = Ideal.Quotient.mk (RingHom.ker φ.rangeRestrict) g := by
      apply (Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective).injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    rw [this]
    rfl
  let m : Ideal A := RingHom.ker evA.toRingHom
  have : m.IsPrime := RingHom.ker_isPrime evA.toRingHom
  have hmem_m (a : A) : a ∈ m ↔ evA a = 0 := Iff.rfl
  -- Show m = (dx, dy) in A where dx = x₀ - u 0, dy = x₁ - u 1.
  let dx : A := ⟨x₀ - algebraMap L F (u 0),
    ⟨X 0 - C (u 0), by simp [φ, map_sub, aeval_X, aeval_C]⟩⟩
  let dy : A := ⟨x₁ - algebraMap L F (u 1),
    ⟨X 1 - C (u 1), by simp [φ, map_sub, aeval_X, aeval_C]⟩⟩
  have hdx_eq : dx = φ.rangeRestrict (X 0 - C (u 0)) := Subtype.ext (by simp [dx, φ, map_sub, aeval_X])
  have hdy_eq : dy = φ.rangeRestrict (X 1 - C (u 1)) := Subtype.ext (by simp [dy, φ, map_sub, aeval_X])
  have hdx_m : dx ∈ m := by
    change evA dx = 0; rw [hdx_eq, hevA]; simp
  have hdy_m : dy ∈ m := by
    change evA dy = 0; rw [hdy_eq, hevA]; simp
  have hm_eq : m = Ideal.span ({dx, dy} : Set A) := by
    apply le_antisymm
    · rintro ⟨a, g, rfl⟩ ha
      have hgu : eval u g = 0 := by
        have h1 : evA (φ.rangeRestrict g) = 0 := ha
        exact (hevA g).symm.trans h1
      -- Shift g by u: g(X₀, X₁) = h(X₀ - u 0, X₁ - u 1) with h.coeff 0 = 0.
      let shift : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
        aeval fun i => X i + C (u i)
      let h : MvPolynomial (Fin 2) L := shift g
      have hback : aeval (fun i => X i - C (u i)) h = g := by
        have : (aeval (fun i => X i - C (u i))).comp shift = AlgHom.id L _ := by
          apply MvPolynomial.algHom_ext
          intro i; simp [shift]
        exact DFunLike.congr_fun this g
      have hc0 : h.coeff 0 = 0 := by
        rw [← constantCoeff_eq]
        have : constantCoeff.comp shift.toRingHom = eval u := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [shift]
          · intro i; simp [shift]
        exact (DFunLike.congr_fun this g).trans hgu
      have hh_mem : h ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) L)) := by
        rw [MvPolynomial.as_sum h]
        refine Submodule.sum_mem _ fun s hs => ?_
        have hs0 : s ≠ 0 := by
          intro h0; subst h0
          exact (mem_support_iff.mp hs) hc0
        have hex_i : ∃ i : Fin 2, 0 < s i := by
          by_contra! hh
          exact hs0 (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hh i))
        obtain ⟨i, hi⟩ := hex_i
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hdvd : X i ∣ ∏ j : Fin 2, (X j : MvPolynomial (Fin 2) L) ^ s j := by
          refine dvd_trans (dvd_pow_self (X i) hi.ne') ?_
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        obtain ⟨r, hr⟩ := hdvd
        rw [hr, show C (h.coeff s) * (X i * r) = (C (h.coeff s) * r) * X i by ring]
        apply Ideal.mul_mem_left
        apply Ideal.subset_span
        fin_cases i <;> simp
      have hmap := Ideal.mem_map_of_mem (φ.rangeRestrict.comp (aeval fun i => X i - C (u i))) hh_mem
      rw [AlgHom.comp_apply, hback] at hmap
      have hle : Ideal.map (φ.rangeRestrict.comp (aeval fun i => X i - C (u i)))
          (Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) L))) ≤
          Ideal.span ({dx, dy} : Set A) := by
        rw [Ideal.map_span]
        apply Ideal.span_le.mpr
        rintro _ ⟨_, hmem, rfl⟩
        rcases hmem with rfl | rfl
        · apply Ideal.subset_span; left; apply Subtype.ext; simp [φ, dx]
        · apply Ideal.subset_span; right; apply Subtype.ext; simp [φ, dy]
      exact hle hmap
    · refine Ideal.span_le.mpr ?_
      rintro a (rfl | rfl)
      · exact hdx_m
      · exact hdy_m
  -- Taylor expand f around u to get c₀ * dx + c₁ * dy + dx * g₀ + dy * g₁ = 0 in A.
  let shift : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
    aeval fun i => X i + C (u i)
  let h : MvPolynomial (Fin 2) L := shift f
  have hback : aeval (fun i => X i - C (u i)) h = f := by
    have : (aeval (fun i => X i - C (u i))).comp shift = AlgHom.id L _ := by
      apply MvPolynomial.algHom_ext; intro i; simp [shift]
    exact DFunLike.congr_fun this f
  have hh0 : h.coeff 0 = 0 := by
    rw [← constantCoeff_eq]
    have : constantCoeff.comp shift.toRingHom = eval u := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [shift]
      · intro i; simp [shift]
    exact (DFunLike.congr_fun this f).trans hu
  have hh_deriv (i : Fin 2) : h.coeff (Finsupp.single i 1) = eval u (pderiv i f) := by
    have hd : pderiv i h = shift (pderiv i f) := by
      have : ∀ p : MvPolynomial (Fin 2) L, pderiv i (shift p) = shift (pderiv i p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp [shift]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp =>
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, pderiv_X]
          by_cases hij : j = i
          · subst hij; simp [shift, map_add]
          · simp [shift, hij]
      exact this f
    have h1 : (pderiv i h).coeff 0 = h.coeff (Finsupp.single i 1) := by
      rw [coeff_pderiv]
      simp
    rw [← h1, hd, ← constantCoeff_eq]
    have : constantCoeff.comp shift.toRingHom = eval u := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [shift]
      · intro j; simp [shift]
    exact DFunLike.congr_fun this (pderiv i f)
  -- Split h into linear part and terms of total degree >= 2.
  let c₀ : L := eval u (pderiv 0 f)
  let c₁ : L := eval u (pderiv 1 f)
  let rem : MvPolynomial (Fin 2) L :=
    h - (C c₀ * X 0 + C c₁ * X 1)
  have hrem_mem : rem ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) L)) ^ 2 := by
    rw [pow_two, MvPolynomial.as_sum rem]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hdeg : 2 ≤ s 0 + s 1 := by
      by_contra hlt
      have hcases : s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
        have h01 : s 0 + s 1 ≤ 1 := by omega
        by_cases hs0 : s 0 = 0
        · by_cases hs1 : s 1 = 0
          · left; ext i; fin_cases i <;> simp [hs0, hs1]
          · right; right; ext i; fin_cases i <;> simp [hs0] <;> omega
        · right; left; ext i; fin_cases i <;> simp <;> omega
      apply mem_support_iff.mp hs
      rcases hcases with rfl | rfl | rfl
      · simp [rem, hh0]
      · simp [rem, c₀, hh_deriv 0, coeff_C_mul, coeff_X,
          show Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 from
            fun he => by simpa using congrArg (fun g => g 0) he]
      · simp [rem, c₁, hh_deriv 1, coeff_C_mul, coeff_X,
          show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 from
            fun he => by simpa using congrArg (fun g => g 0) he]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    have hpair : ∃ i j : Fin 2, X i * X j ∣ (X 0 ^ s 0 * X 1 ^ s 1 : MvPolynomial (Fin 2) L) := by
      by_cases h0 : 2 ≤ s 0
      · have hd : (X 0 : MvPolynomial (Fin 2) L) * X 0 ∣ X 0 ^ s 0 := by
          simpa [sq] using pow_dvd_pow (X 0 : MvPolynomial (Fin 2) L) h0
        exact ⟨0, 0, dvd_mul_of_dvd_left hd _⟩
      · by_cases h1 : 2 ≤ s 1
        · have hd : (X 1 : MvPolynomial (Fin 2) L) * X 1 ∣ X 1 ^ s 1 := by
            simpa [sq] using pow_dvd_pow (X 1 : MvPolynomial (Fin 2) L) h1
          exact ⟨1, 1, dvd_mul_of_dvd_right hd _⟩
        · have hd0 : (X 0 : MvPolynomial (Fin 2) L) ∣ X 0 ^ s 0 := by
            simpa [pow_one] using pow_dvd_pow (X 0 : MvPolynomial (Fin 2) L) (by omega : 1 ≤ s 0)
          have hd1 : (X 1 : MvPolynomial (Fin 2) L) ∣ X 1 ^ s 1 := by
            simpa [pow_one] using pow_dvd_pow (X 1 : MvPolynomial (Fin 2) L) (by omega : 1 ≤ s 1)
          exact ⟨0, 1, mul_dvd_mul hd0 hd1⟩
    obtain ⟨i, j, r, hr⟩ := hpair
    rw [hr, show C (rem.coeff s) * (X i * X j * r) = (C (rem.coeff s) * r) * (X i * X j) by ring]
    apply Ideal.mul_mem_left
    exact Ideal.mul_mem_mul (Ideal.subset_span (by fin_cases i <;> simp))
      (Ideal.subset_span (by fin_cases j <;> simp))
  -- Map into A: C c₀ * dx + C c₁ * dy ∈ m^2.
  let unshift : MvPolynomial (Fin 2) L →ₐ[L] A :=
    φ.rangeRestrict.comp (aeval fun i => X i - C (u i))
  have hunshift_h : unshift h = 0 := by
    apply Subtype.ext
    change φ (aeval (fun i => X i - C (u i)) h) = 0
    rw [hback]
    exact hm.toIsIrreducibleEquation.aeval_eq_zero
  have hlin_mem : algebraMap L A c₀ * dx + algebraMap L A c₁ * dy ∈ m ^ 2 := by
    have hsub_map : ∀ p : MvPolynomial (Fin 2) L,
        p ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) L)) → unshift p ∈ m := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro z (rfl | rfl)
        · have : unshift (X 0) = dx := by
            apply Subtype.ext; change φ (aeval _ (X 0)) = _; simp [φ, dx]
          rw [this]; exact hdx_m
        · have : unshift (X 1) = dy := by
            apply Subtype.ext; change φ (aeval _ (X 1)) = _; simp [φ, dy]
          rw [this]; exact hdy_m
      · rw [map_zero]; exact m.zero_mem
      · intro a b _ _ ha hb; rw [map_add]; exact m.add_mem ha hb
      · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact m.mul_mem_left _ ha
    have hmem : unshift rem ∈ m ^ 2 := by
      have hpow : rem ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) L)) *
          Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) L)) := by
        simpa [sq] using hrem_mem
      refine Submodule.mul_induction_on hpow ?_ ?_
      · intro a ha b hb
        rw [map_mul, sq]
        exact Ideal.mul_mem_mul (hsub_map a ha) (hsub_map b hb)
      · intro a b ha hb
        rw [map_add]
        exact (m ^ 2).add_mem ha hb
    have hrem_eq : unshift rem = -(algebraMap L A c₀ * dx + algebraMap L A c₁ * dy) := by
      have hc0' : unshift (C c₀) = algebraMap L A c₀ := by
        apply Subtype.ext; change φ (aeval _ (C c₀)) = _; simp [φ]
      have hc1' : unshift (C c₁) = algebraMap L A c₁ := by
        apply Subtype.ext; change φ (aeval _ (C c₁)) = _; simp [φ]
      have hx0' : unshift (X 0) = dx := by
        apply Subtype.ext; change φ (aeval _ (X 0)) = _; simp [φ, dx]
      have hx1' : unshift (X 1) = dy := by
        apply Subtype.ext; change φ (aeval _ (X 1)) = _; simp [φ, dy]
      change unshift (h - (C c₀ * X 0 + C c₁ * X 1)) = _
      rw [map_sub, hunshift_h, zero_sub, map_add, map_mul, map_mul, hc0', hc1', hx0', hx1']
    rw [hrem_eq] at hmem
    exact (m ^ 2).neg_mem_iff.mp hmem
  -- Localize A at m using Localization.AtPrime m via our standalone DVR lemma.
  have : IsFractionRing A F := IsFractionRing.of_field A F fun z => by
    have hz : z ∈ IntermediateField.adjoin L (Set.range ![x₀, x₁]) := by
      rw [Matrix.range_cons_cons_empty, hm.adjoin_eq_top]; trivial
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff L ![x₀, x₁] z).mp hz
    exact ⟨φ.rangeRestrict r, φ.rangeRestrict s, hrs⟩
  have : IsNoetherianRing A :=
    isNoetherianRing_of_surjective _ _ φ.rangeRestrict.toRingHom φ.rangeRestrict_surjective
  have hM_span_of : ∀ (i : Fin 2), eval u (pderiv i f) ≠ 0 →
      ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra A R] [IsLocalization.AtPrime R m]
        [IsLocalRing R] [IsNoetherianRing R],
        IsLocalRing.maximalIdeal R = Ideal.span {algebraMap A R (if i = 0 then dy else dx)} := by
    intro i hi R _ _ _ _ _ _
    let M : Ideal R := IsLocalRing.maximalIdeal R
    have hM_eq : M = Ideal.span ({algebraMap A R dx, algebraMap A R dy} : Set R) := by
      dsimp only [M]
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m R, hm_eq, Ideal.map_span, Set.image_pair]
    have hM_fg : M.FG := IsNoetherian.noetherian M
    have hrel : algebraMap A R (algebraMap L A c₀) * algebraMap A R dx +
        algebraMap A R (algebraMap L A c₁) * algebraMap A R dy ∈ M ^ 2 := by
      have hm_le : Ideal.map (algebraMap A R) (m ^ 2) ≤ M ^ 2 := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (IsLocalization.AtPrime.map_eq_maximalIdeal m R).le 2
      have := hm_le (Ideal.mem_map_of_mem (algebraMap A R) hlin_mem)
      simpa only [map_add, map_mul] using this
    fin_cases i
    · have hc₀ : c₀ ≠ 0 := hi
      have hsub : M ≤ Ideal.span {algebraMap A R dy} ⊔ M • M := by
        rw [hM_eq, Ideal.span_le]
        rintro z (rfl | rfl)
        · have hu0 : IsUnit (algebraMap A R (algebraMap L A c₀)) :=
            ((isUnit_iff_ne_zero.mpr hc₀).map (algebraMap L A)).map (algebraMap A R)
          have hmem : algebraMap A R (algebraMap L A c₀) * algebraMap A R dx ∈
              Ideal.span {algebraMap A R dy} ⊔ M ^ 2 := by
            have := Submodule.sub_mem (Ideal.span {algebraMap A R dy} ⊔ M ^ 2)
              (Submodule.mem_sup_right hrel)
              (Submodule.mem_sup_left (Ideal.mul_mem_left _ (algebraMap A R (algebraMap L A c₁))
                (Ideal.subset_span (Set.mem_singleton _))))
            simpa [add_sub_cancel_right] using this
          rw [smul_eq_mul, ← sq]
          have := Ideal.mul_mem_left _ (↑hu0.unit⁻¹ : R) hmem
          rw [← mul_assoc, show (↑hu0.unit⁻¹ : R) * algebraMap A R (algebraMap L A c₀) = 1 from
            hu0.val_inv_mul, one_mul] at this
          rw [hM_eq] at this; exact this
        · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
      have hle : M ≤ Ideal.span {algebraMap A R dy} :=
        Submodule.le_of_le_smul_of_le_jacobson hM_fg
          (fun x hx => Ring.mem_jacobson_iff.mpr fun r => by
            by_contra hnu
            have hm' : x * r + 1 ∈ M := (IsLocalRing.mem_maximalIdeal _).mpr hnu
            have h1 : (1 : R) ∈ M := by
              have := M.sub_mem hm' (M.mul_mem_right r hx); simpa using this
            exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
              (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)) hsub
      exact le_antisymm hle (by
        change Ideal.span {algebraMap A R dy} ≤ M
        rw [hM_eq]
        exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · have hc₁ : c₁ ≠ 0 := hi
      have hsub : M ≤ Ideal.span {algebraMap A R dx} ⊔ M • M := by
        rw [hM_eq, Ideal.span_le]
        rintro z (rfl | rfl)
        · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
        · have hu1 : IsUnit (algebraMap A R (algebraMap L A c₁)) :=
            ((isUnit_iff_ne_zero.mpr hc₁).map (algebraMap L A)).map (algebraMap A R)
          have hmem : algebraMap A R (algebraMap L A c₁) * algebraMap A R dy ∈
              Ideal.span {algebraMap A R dx} ⊔ M ^ 2 := by
            have := Submodule.sub_mem (Ideal.span {algebraMap A R dx} ⊔ M ^ 2)
              (Submodule.mem_sup_right hrel)
              (Submodule.mem_sup_left (Ideal.mul_mem_left _ (algebraMap A R (algebraMap L A c₀))
                (Ideal.subset_span (Set.mem_singleton _))))
            simpa [add_sub_cancel_left] using this
          rw [smul_eq_mul, ← sq]
          have := Ideal.mul_mem_left _ (↑hu1.unit⁻¹ : R) hmem
          rw [← mul_assoc, show (↑hu1.unit⁻¹ : R) * algebraMap A R (algebraMap L A c₁) = 1 from
            hu1.val_inv_mul, one_mul] at this
          rw [hM_eq] at this; exact this
      have hle : M ≤ Ideal.span {algebraMap A R dx} :=
        Submodule.le_of_le_smul_of_le_jacobson hM_fg
          (fun x hx => Ring.mem_jacobson_iff.mpr fun r => by
            by_contra hnu
            have hm' : x * r + 1 ∈ M := (IsLocalRing.mem_maximalIdeal _).mpr hnu
            have h1 : (1 : R) ∈ M := by
              have := M.sub_mem hm' (M.mul_mem_right r hx); simpa using this
            exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
              (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)) hsub
      exact le_antisymm hle (by
        change Ideal.span {algebraMap A R dx} ≤ M
        rw [hM_eq]
        exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  have hgen_ne_of : ∀ i : Fin 2, (if i = 0 then dy else dx).val ≠ 0 := by
    intro i h0
    fin_cases i
    · have h1 : x₁ = algebraMap L F (u 1) := sub_eq_zero.mp (by simpa [dy] using h0)
      have htr1 : Transcendental L x₁ := by
        intro ⟨q, hq0, hq⟩
        have hev_eq : ∀ s : Polynomial L,
            aeval ![x₀, x₁] (Polynomial.eval₂ C (X 1) s) = Polynomial.aeval x₁ s := by
          intro s
          induction s using Polynomial.induction_on' with
          | add r t hr ht => simp [Polynomial.eval₂_add, map_add, hr, ht]
          | monomial k c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
        have hdvd := (hm.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd
          (Polynomial.eval₂ C (X 1) q)).mp ((hev_eq q).trans hq)
        obtain ⟨r, hr⟩ := hdvd
        have hr0 : r ≠ 0 := fun hz => by
          rw [hz, mul_zero] at hr
          apply hq0
          apply AddMonoidAlgebra.ext; refine Finsupp.ext fun k => ?_
          have := congrArg (fun p : MvPolynomial (Fin 2) L => p.coeff (Finsupp.single 1 k)) hr
          have hc : ∀ s : Polynomial L,
              (Polynomial.eval₂ (C : L →+* MvPolynomial (Fin 2) L) (X 1) s).coeff
                (Finsupp.single 1 k) = s.coeff k := by
            intro s
            induction s using Polynomial.induction_on' with
            | add a1 b1 h1 h2 => simp [Polynomial.eval₂_add, h1, h2]
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
                Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
                coeff_C_mul, X_pow_eq_monomial, coeff_monomial, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow]
              by_cases hnk : n = k
              · subst hnk; simp
              · have hne : Finsupp.single (1 : Fin 2) n ≠ Finsupp.single 1 k := fun he =>
                  hnk (by simpa using congrArg (fun g => g 1) he)
                simp [hne, Ne.symm hnk]
          simpa [hc] using this
        have hdeg0 : f.degreeOf 0 = 0 := by
          have := congrArg (MvPolynomial.degreeOf 0) hr
          rw [degreeOf_mul_eq hm.irreducible.ne_zero hr0] at this
          have hq_deg0_all : ∀ s : Polynomial L,
              (Polynomial.eval₂ (C : L →+* MvPolynomial (Fin 2) L) (X 1) s).degreeOf 0 = 0 := by
            intro s
            induction s using Polynomial.induction_on' with
            | add a1 b1 h1 h2 =>
              rw [Polynomial.eval₂_add]
              exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [h1, h2]))
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
                Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
              exact Nat.eq_zero_of_le_zero
                ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne n (by decide)).le)
          have hq_deg0 := hq_deg0_all q
          omega
        exact hdeg0_ne hdeg0
      exact htr1 (h1 ▸ isAlgebraic_algebraMap _)
    · exact sub_algebraMap_ne_zero_of_transcendental hm.transcendental (u 0)
        (by simpa [dx] using h0)
  have hP_data (P : Place L F) (hP : ∀ i : Fin 2, P ∈ fibre L (![x₀, x₁] i) (u i)) (i : Fin 2)
      (hi : eval u (pderiv i f) ≠ 0) :
      (∀ z : F, z ∈ P.ring ↔ ∃ (a : A) (s : m.primeCompl),
        z = algebraMap A F a / algebraMap A F s.val) ∧
      P.ord (if i = 0 then dy else dx).val = 1 :=
    dvr_dominate_place m
      P
      (by rintro ⟨_, g, rfl⟩; exact fibre.valuation_le_one (P.aeval_mem_fibre hP g))
      (by
        rintro ⟨⟨_, g, rfl⟩, hs⟩
        have hgu : eval u g ≠ 0 := fun h0 => hs ((hevA g).trans h0)
        have hv := P.aeval_mem_fibre hP g
        have hne : P.1 (φ g) = 1 := le_antisymm (fibre.valuation_le_one hv)
          (not_lt.mp ((P.valuation_lt_one_iff_of_mem_fibre hv).not.mpr (by simp [hgu])))
        exact isUnitIn_iff_isUnit.mp (P.ring.valuation_eq_one_iff_isUnitIn.mp
          (P.1.isEquiv_valuation_valuationSubring.symm.eq_one_iff_eq_one.mpr hne)))
      (by
        rintro ⟨_, g, rfl⟩ hg
        have hgu : eval u g = 0 := (hevA g).symm.trans hg
        exact (P.valuation_lt_one_iff_of_mem_fibre (P.aeval_mem_fibre hP g)).mpr hgu)
      (if i = 0 then dy else dx) (hgen_ne_of i) (hM_span_of i hi)
  obtain ⟨i₀, hi₀⟩ := hsm
  refine ⟨P₀, hP_pair, ?_, ?_, ?_⟩
  · intro Q hQ
    have hQ_all : ∀ i : Fin 2, Q ∈ fibre L (![x₀, x₁] i) (u i) := by
      intro i; fin_cases i
      · simpa using hQ.1
      · simpa using hQ.2
    apply Place.eq_of_ring_le
    intro z hz
    exact ((hP_data P₀ hP₀ i₀ hi₀).1 z).mpr (((hP_data Q hQ_all i₀ hi₀).1 z).mp hz)
  · intro i hi
    have h := (hP_data P₀ hP₀ i hi).2
    have hv : (if i = 0 then dy else dx).val =
        ![x₀, x₁] (1 - i) - algebraMap L F (u (1 - i)) := by
      fin_cases i <;> simp [dx, dy]
    rwa [hv] at h
  · intro z
    rw [(hP_data P₀ hP₀ i₀ hi₀).1 z]
    constructor
    · rintro ⟨⟨_, p, rfl⟩, ⟨⟨_, s, rfl⟩, hs⟩, hz⟩
      have hsu : eval u s ≠ 0 := fun h0 => hs ((hevA s).trans h0)
      have hs_ne : φ s ≠ 0 := fun h0 => hsu (by
        rw [← hevA s]; convert map_zero evA; exact Subtype.ext h0)
      refine ⟨p, s, hsu, ?_⟩
      change z = φ p / φ s at hz
      rw [hz, div_mul_cancel₀ _ hs_ne]
    · rintro ⟨p, s, hsu, hzs⟩
      have hsm_mem : φ.rangeRestrict s ∈ m.primeCompl := fun hm_s =>
        hsu ((hevA s).symm.trans hm_s)
      have hs_ne : φ s ≠ 0 := fun h0 => hsu (by
        rw [← hevA s]; convert map_zero evA; exact Subtype.ext h0)
      exact ⟨φ.rangeRestrict p, ⟨φ.rangeRestrict s, hsm_mem⟩,
        eq_div_of_mul_eq hs_ne hzs⟩

lemma smooth_point_unique_place {L F : Type} [Field L] [IsAlgClosed L] [Field F] [Algebra L F]
    [IsFunctionField L F] {f : MvPolynomial (Fin 2) L} {x₀ x₁ : F}
    (hm : IsPlaneModel f x₀ x₁) (hdeg0_ne : f.degreeOf 0 ≠ 0) (u : Fin 2 → L) (hu : eval u f = 0)
    (hsm : ∃ i : Fin 2, eval u (pderiv i f) ≠ 0) :
    ∃ P : Place L F,
      (P ∈ fibre L x₀ (u 0) ∧ P ∈ fibre L x₁ (u 1)) ∧
      (∀ Q : Place L F, Q ∈ fibre L x₀ (u 0) ∧ Q ∈ fibre L x₁ (u 1) → Q = P) ∧
      (∀ i : Fin 2, eval u (pderiv i f) ≠ 0 →
        P.ord (![x₀, x₁] (1 - i) - algebraMap L F (u (1 - i))) = 1) := by
  obtain ⟨P, h1, h2, h3, _⟩ := smooth_point_core hm hdeg0_ne u hu hsm
  exact ⟨P, h1, h2, h3⟩

lemma smooth_point_mem_ring_iff {L F : Type} [Field L] [IsAlgClosed L] [Field F] [Algebra L F]
    [IsFunctionField L F] {f : MvPolynomial (Fin 2) L} {x₀ x₁ : F}
    (hm : IsPlaneModel f x₀ x₁) (hdeg0_ne : f.degreeOf 0 ≠ 0) (u : Fin 2 → L) (hu : eval u f = 0)
    (hsm : ∃ i : Fin 2, eval u (pderiv i f) ≠ 0)
    (P : Place L F) (hP0 : P ∈ fibre L x₀ (u 0)) (hP1 : P ∈ fibre L x₁ (u 1)) :
    ∀ z : F, z ∈ P.ring ↔ ∃ p s : MvPolynomial (Fin 2) L,
      eval u s ≠ 0 ∧ z * aeval ![x₀, x₁] s = aeval ![x₀, x₁] p := by
  obtain ⟨P₀, _, huniq, _, hiff⟩ := smooth_point_core hm hdeg0_ne u hu hsm
  rw [huniq P ⟨hP0, hP1⟩]
  exact hiff

end SmoothPoint

section GenusAndElliptic

/-- For an irreducible plane curve over K of total degree d ≥ 1 with degreeOf 1 ≠ 0,
the polar divisor H_∞ P := max 0 (max (-P.ord x₀) (-P.ord x₁)) has degree d. -/
lemma deg_polar_divisor_eq_totalDegree {L F : Type} [Field L] [IsAlgClosed L] [Field F]
    [Algebra L F] [IsFunctionField L F] {f : MvPolynomial (Fin 2) L} {x₀ x₁ : F}
    (hm : IsPlaneModel f x₀ x₁) :
    (Divisor.deg (∑ᶠ P : Place L F, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀) (-P.ord x₁))))) =
      f.totalDegree := by
  classical
  let d := f.totalDegree
  let S : Finset (Place L F) := (poles L x₀).support ∪ (poles L x₁).support
  -- Choose λ ∈ L avoiding all pole cancellation values and making coeff of X₁^d nonzero.
  let badP : Finset L := S.biUnion fun P =>
    if P.ord x₀ ≤ P.ord x₁ then
      if P.value (x₁ / x₀) = 0 then ∅ else {-(P.value (x₁ / x₀))⁻¹}
    else ∅
  let gTop : Polynomial L :=
    ∑ m ∈ f.support.filter (fun m => m 0 + m 1 = d),
      Polynomial.C (f.coeff m) * (-Polynomial.X) ^ (m 0)
  have hgTop_ne : gTop ≠ 0 := by
    have hex : ∃ m ∈ f.support, m 0 + m 1 = d := by
      have hf0 : f ≠ 0 := hm.irreducible.ne_zero
      have hne : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact hf0 (by rw [MvPolynomial.as_sum f, he, Finset.sum_empty])
      obtain ⟨m, hm', hsup⟩ := Finset.exists_mem_eq_sup f.support hne (fun m => m.sum fun _ e => e)
      refine ⟨m, hm', ?_⟩
      simpa [d, totalDegree, Finsupp.sum_fintype, Fin.sum_univ_two] using hsup.symm
    obtain ⟨m₀, hm₀, hm₀_deg⟩ := hex
    intro h0
    have hc := congrArg (fun p : Polynomial L => p.coeff (m₀ 0)) h0
    dsimp only [gTop] at hc
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
    simp only [Polynomial.lcoeff_apply] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · rw [Polynomial.coeff_C_mul] at hc
      have hneg : ((-Polynomial.X : Polynomial L) ^ m₀ 0).coeff (m₀ 0) = (-1 : L) ^ m₀ 0 := by
        rw [show (-Polynomial.X : Polynomial L) = Polynomial.C (-1) * Polynomial.X by simp,
          mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      rw [hneg] at hc
      exact (mul_ne_zero (mem_support_iff.mp hm₀) (pow_ne_zero _ (by norm_num))) hc
    · intro m hm' hne
      have hm_deg := (Finset.mem_filter.mp hm').2
      have h0ne : m 0 ≠ m₀ 0 := fun he => hne (Finsupp.ext fun i => by
        fin_cases i
        · exact he
        · change m 1 = m₀ 1; omega)
      rw [Polynomial.coeff_C_mul,
        show (-Polynomial.X : Polynomial L) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right h0ne.symm, mul_zero, mul_zero]
    · intro hns
      exact (hns (Finset.mem_filter.mpr ⟨hm₀, hm₀_deg⟩)).elim
  obtain ⟨lam, hlam_bad, hlam_top, hlam_ne⟩ :
      ∃ lam : L, lam ∉ badP ∧ gTop.eval lam ≠ 0 ∧ lam ≠ 0 := by
    let badAll : Finset L := insert 0 (badP ∪ gTop.roots.toFinset)
    obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset badAll
    refine ⟨lam, fun h => hlam (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)), ?_,
      fun h0 => hlam (h0 ▸ Finset.mem_insert_self _ _)⟩
    intro h0
    exact hlam (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hgTop_ne).mpr h0))))
  let t : F := x₀ + algebraMap L F lam * x₁
  -- Show poles L t = H_∞.
  have hpole_eq : poles L t =
      ∑ᶠ P : Place L F, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀) (-P.ord x₁))) := by
    ext P
    have hfin : (Function.support fun Q : Place L F =>
        Finsupp.single Q (max (0 : ℤ) (max (-Q.ord x₀) (-Q.ord x₁)))).Finite := by
      refine S.finite_toSet.subset fun Q hQ => ?_
      rw [Function.mem_support] at hQ
      by_contra hnot
      apply hQ
      have h0 : 0 ≤ Q.ord x₀ := by
        by_contra hlt
        exact hnot (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have h1 : 0 ≤ Q.ord x₁ := by
        by_contra hlt
        exact hnot (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      have h0' : max (0 : ℤ) (max (-Q.ord x₀) (-Q.ord x₁)) = 0 := by omega
      rw [h0', Finsupp.single_zero]
    rw [finsum_eq_sum_of_support_subset _ (s := S) (by
      intro Q hQ
      rw [Function.mem_support] at hQ
      by_contra hnot
      apply hQ
      have h0 : 0 ≤ Q.ord x₀ := by
        by_contra hlt
        exact hnot (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have h1 : 0 ≤ Q.ord x₁ := by
        by_contra hlt
        exact hnot (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      have h0' : max (0 : ℤ) (max (-Q.ord x₀) (-Q.ord x₁)) = 0 := by omega
      rw [h0', Finsupp.single_zero])]
    rw [show (∑ x ∈ S, Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀) (-x.ord x₁)))) P =
      ∑ x ∈ S, (Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀) (-x.ord x₁)))) P from
      map_sum (Finsupp.applyAddHom P) _ _]
    by_cases hP : P ∈ S
    · rw [Finset.sum_eq_single P (fun Q _ hQP => by simp [hQP]) (fun h => (h hP).elim),
        Finsupp.single_eq_same]
      have hx0_ne : x₀ ≠ 0 := by
        intro h0
        exact hm.transcendental (h0 ▸ isAlgebraic_zero)
      by_cases hle : P.ord x₀ ≤ P.ord x₁
      · have hneg0 : P.ord x₀ < 0 := by
          rcases Finset.mem_union.mp hP with h0 | h1
          · have h0ne : (poles L x₀) P ≠ 0 := Finsupp.mem_support_iff.mp h0
            rw [poles_apply] at h0ne; omega
          · have h1ne : (poles L x₁) P ≠ 0 := Finsupp.mem_support_iff.mp h1
            rw [poles_apply] at h1ne; omega
        have hquot_reg : P.1 (x₁ / x₀) ≤ 1 := by
          by_cases hx1 : x₁ = 0
          · simp [hx1]
          · have hord : 0 ≤ P.ord (x₁ / x₀) := by
              change 0 ≤ P.1.ord (x₁ / x₀)
              rw [P.1.ord_div hx1 hx0_ne]
              change 0 ≤ P.ord x₁ - P.ord x₀; omega
            exact P.valuation_le_one_iff.mpr hord
        have hsum_unit : P.1 (1 + algebraMap L F lam * (x₁ / x₀)) = 1 := by
          have hmem_q : P ∈ fibre L (x₁ / x₀) (P.value (x₁ / x₀)) :=
            P.mem_fibre_value P.deg_eq_one hquot_reg
          have hmem_s : P ∈ fibre L (1 + algebraMap L F lam * (x₁ / x₀))
              (1 + lam * P.value (x₁ / x₀)) := by
            have := P.aeval_mem_fibre (fun _ : Fin 1 => hmem_q)
              (1 + C lam * X 0 : MvPolynomial (Fin 1) L)
            simpa [map_add, map_mul, map_one, aeval_X, aeval_C] using this
          have hne_val : 1 + lam * P.value (x₁ / x₀) ≠ 0 := by
            intro hz
            by_cases hv0 : P.value (x₁ / x₀) = 0
            · rw [hv0, mul_zero, add_zero] at hz; exact one_ne_zero hz
            · apply hlam_bad
              refine Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩
              rw [ite_eq_left hle, ite_eq_right hv0, Finset.mem_singleton]
              field_simp
              linear_combination hz
          have hreg : P.1 (1 + algebraMap L F lam * (x₁ / x₀)) ≤ 1 :=
            fibre.valuation_le_one hmem_s
          have hlt_not : ¬ P.1 (1 + algebraMap L F lam * (x₁ / x₀)) < 1 :=
            (P.valuation_lt_one_iff_of_mem_fibre hmem_s).not.mpr hne_val
          exact le_antisymm hreg (not_lt.mp hlt_not)
        have hord_t : P.ord t = P.ord x₀ := by
          have ht_eq : t = x₀ * (1 + algebraMap L F lam * (x₁ / x₀)) := by
            field_simp [hx0_ne]; ring
          have hu_ne : 1 + algebraMap L F lam * (x₁ / x₀) ≠ 0 := fun h0 => by
            simp [h0] at hsum_unit
          change P.1.ord t = P.1.ord x₀
          rw [ht_eq, P.1.ord_mul hx0_ne hu_ne, (P.1.ord_eq_zero_iff hu_ne).mpr hsum_unit, add_zero]
        simp [poles_apply, hord_t]
        omega
      · push Not at hle
        have hneg1 : P.ord x₁ < 0 := by
          rcases Finset.mem_union.mp hP with h0 | h1
          · have h0ne : (poles L x₀) P ≠ 0 := Finsupp.mem_support_iff.mp h0
            rw [poles_apply] at h0ne; omega
          · have h1ne : (poles L x₁) P ≠ 0 := Finsupp.mem_support_iff.mp h1
            rw [poles_apply] at h1ne; omega
        have hx1_ne : x₁ ≠ 0 := fun h0 => by simp [h0] at hneg1
        have hlt_val : P.1 (x₀ / x₁) < 1 := by
          rw [P.valuation_lt_one_iff (div_ne_zero hx0_ne hx1_ne)]
          change 0 < P.1.ord (x₀ / x₁)
          rw [P.1.ord_div hx0_ne hx1_ne]
          change 0 < P.ord x₀ - P.ord x₁; omega
        have hsum_unit : P.1 (x₀ / x₁ + algebraMap L F lam) = 1 := by
          have hval_lam : P.1 (algebraMap L F lam) = 1 := P.2.2 lam hlam_ne
          rw [P.1.map_add_eq_of_lt_right (by rwa [hval_lam]), hval_lam]
        have hord_t : P.ord t = P.ord x₁ := by
          have ht_eq : t = x₁ * (x₀ / x₁ + algebraMap L F lam) := by
            field_simp [hx1_ne]; ring
          have hu_ne : x₀ / x₁ + algebraMap L F lam ≠ 0 := fun h0 => by
            simp [h0] at hsum_unit
          change P.1.ord t = P.1.ord x₁
          rw [ht_eq, P.1.ord_mul hx1_ne hu_ne, (P.1.ord_eq_zero_iff hu_ne).mpr hsum_unit, add_zero]
        simp [poles_apply, hord_t]
        omega
    · rw [Finset.sum_eq_zero (fun Q hQ => by
        simp [show Q ≠ P from fun h => hP (h ▸ hQ)])]
      have h0 : 0 ≤ P.ord x₀ := by
        by_contra hlt
        exact hP (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      have h1 : 0 ≤ P.ord x₁ := by
        by_contra hlt
        exact hP (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hlt]))
      have ht_reg : P.1 t ≤ 1 := by
        refine (P.1.map_add _ _).trans (max_le (P.valuation_le_one_iff.mpr h0) ?_)
        rw [map_mul]
        exact (mul_le_mul' (P.algebraMap_mem_ring lam) (P.valuation_le_one_iff.mpr h1)).trans_eq
          (mul_one 1)
      have ht0 : 0 ≤ P.ord t := P.valuation_le_one_iff.mp ht_reg
      simp [poles_apply, ht0]
  rw [← hpole_eq, Curve.deg_poles_eq_finrank]
  -- Shear X₀ ↦ X₀ - lam * X₁ so the new model h satisfies h(t, x₁) = 0 and h.degreeOf 1 = d.
  let shear : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
    AlgEquiv.ofAlgHom
      (aeval ![X 0 - C lam * X 1, X 1])
      (aeval ![X 0 + C lam * X 1, X 1])
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
  let h : MvPolynomial (Fin 2) L := shear f
  have hdeg_le : h.totalDegree ≤ d := by
    have : ∀ p : MvPolynomial (Fin 2) L, (shear p).totalDegree ≤ p.totalDegree := by
      intro p
      rw [MvPolynomial.as_sum p, map_sum]
      refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        map_mul, map_mul]
      refine (totalDegree_mul _ _).trans ?_
      rw [show shear (C (p.coeff m)) = C (p.coeff m) by simp [shear], totalDegree_C, zero_add]
      refine (totalDegree_mul _ _).trans ?_
      have h0 : (shear (X 0 ^ m 0)).totalDegree ≤ m 0 := by
        rw [map_pow]
        refine (totalDegree_pow _ _).trans ?_
        have hx0 : (shear (X 0)).totalDegree ≤ 1 := by
          rw [show shear (X 0) = X 0 - C lam * X 1 by simp [shear]]
          refine (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) ?_)
          exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
        simpa using Nat.mul_le_mul_left (m 0) hx0
      have h1 : (shear (X 1 ^ m 1)).totalDegree ≤ m 1 := by
        rw [map_pow]
        refine (totalDegree_pow _ _).trans ?_
        rw [show shear (X 1) = X 1 by simp [shear], totalDegree_X, mul_one]
      have hm_le := le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
      rw [← MvPolynomial.as_sum p]
      omega
    exact this f
  have hdeg_one_ge : d ≤ h.degreeOf 1 := by
    let md := Finsupp.single (1 : Fin 2) d
    have hcoeff : h.coeff md = gTop.eval lam := by
      change (shear f).coeff md = gTop.eval lam
      rw [MvPolynomial.as_sum f, map_sum, coeff_sum]
      rw [show gTop.eval lam = ∑ m ∈ f.support.filter (fun m => m 0 + m 1 = d),
          f.coeff m * (-lam) ^ m 0 by
        dsimp only [gTop]
        rw [← Polynomial.coe_evalRingHom lam, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]]
      symm
      calc ∑ m ∈ f.support.filter (fun m => m 0 + m 1 = d), f.coeff m * (-lam) ^ m 0
          = ∑ m ∈ f.support,
              if m 0 + m 1 = d then f.coeff m * (-lam) ^ m 0 else 0 := by
                rw [Finset.sum_filter]
        _ = ∑ m ∈ f.support, (shear (monomial m (f.coeff m))).coeff md := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_le := le_totalDegree hm
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
            rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two, map_mul, map_pow, map_pow,
              show shear (C (f.coeff m)) = C (f.coeff m) by simp [shear],
              show shear (X 0) = X 0 - C lam * X 1 by simp [shear],
              show shear (X 1) = X 1 by simp [shear]]
            rw [coeff_C_mul]
            have hexp : (X 0 - C lam * X 1 : MvPolynomial (Fin 2) L) ^ m 0 =
                ∑ k ∈ Finset.range (m 0 + 1),
                  C ((m 0).choose k * (-lam) ^ k) * X 0 ^ (m 0 - k) * X 1 ^ k := by
              rw [sub_eq_add_neg, show -(C lam * X 1 : MvPolynomial (Fin 2) L) =
                C (-lam) * X 1 by simp, add_comm, add_pow]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_pow, ← map_pow, map_mul,
                show C ((m 0).choose k : L) = ((m 0).choose k : MvPolynomial (Fin 2) L) by simp]
              ring
            rw [hexp, Finset.sum_mul, coeff_sum]
            by_cases hmeq : m 0 + m 1 = d
            · rw [ite_eq_left hmeq, Finset.sum_eq_single (m 0)]
              · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
                  mul_one, mul_assoc, coeff_C_mul, X_pow_eq_monomial, mul_eq_mul_left_iff]
                left
                rw [monomial_mul_monomial, mul_one,
                  show Finsupp.single (1 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) =
                    Finsupp.single (1 : Fin 2) d by
                    rw [← Finsupp.single_add, hmeq],
                  coeff_monomial, ite_eq_left rfl, mul_one]
              · intro k hk hne
                have hk_le : k ≤ m 0 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
                have hmn : Finsupp.single (0 : Fin 2) (m 0 - k) +
                    Finsupp.single (1 : Fin 2) (k + m 1) ≠ md := by
                  intro he
                  have h0' := congrArg (fun g => g 0) he
                  simp [md] at h0'
                  omega
                rw [mul_assoc, mul_assoc, ← pow_add, coeff_C_mul,
                  X_pow_eq_monomial, X_pow_eq_monomial,
                  monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right hmn, mul_zero]
              · intro hns; exact (hns (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
            · rw [ite_eq_right hmeq]
              symm
              rw [Finset.sum_eq_zero]
              · ring
              · intro k hk
                have hk_le : k ≤ m 0 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
                have hmn : Finsupp.single (0 : Fin 2) (m 0 - k) +
                    Finsupp.single (1 : Fin 2) (k + m 1) ≠ md := by
                  intro he
                  have h0' := congrArg (fun g => g 0) he
                  have h1' := congrArg (fun g => g 1) he
                  simp [md] at h0' h1'
                  omega
                rw [mul_assoc, mul_assoc, ← pow_add, coeff_C_mul,
                  X_pow_eq_monomial, X_pow_eq_monomial,
                  monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right hmn, mul_zero]
    have hmem : md ∈ h.support := mem_support_iff.mpr (hcoeff ▸ hlam_top)
    have hle := le_degreeOf_of_mem_support 1 hmem
    simpa [md] using hle
  have hdeg_one : h.degreeOf 1 = d :=
    le_antisymm ((degreeOf_le_totalDegree h 1).trans hdeg_le) hdeg_one_ge
  have hzero_h : aeval ![t, x₁] h = 0 := by
    have : (aeval ![t, x₁]).comp shear.toAlgHom = aeval ![x₀, x₁] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [shear, t]
    exact (DFunLike.congr_fun this f).trans hm.aeval_eq_zero
  have htop_h : L⟮t, x₁⟯ = ⊤ := by
    rw [← hm.adjoin_eq_top]
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro z (rfl | rfl)
      · exact (L⟮x₀, x₁⟯).add_mem (subset_adjoin L _ (by simp))
          ((L⟮x₀, x₁⟯).mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin L _ (by simp)))
      · exact subset_adjoin L _ (by simp)
    · apply adjoin_le_iff.mpr
      rintro z (rfl | rfl)
      · have hx0_eq : z = t - algebraMap L F lam * x₁ := by
          simp [t]
        rw [hx0_eq]
        exact (L⟮t, x₁⟯).sub_mem (subset_adjoin L _ (by simp))
          ((L⟮t, x₁⟯).mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin L _ (by simp)))
      · exact subset_adjoin L _ (by simp)
  have htr_t : Transcendental L t := by
    intro ha
    have hne : (poles L t).support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∀ P : Place L F, 0 ≤ P.ord x₀ := by
        intro P
        have hpt : P ∉ (poles L t).support := by simp [hemp]
        have h0' : 0 ≤ P.ord t := by
          by_contra hlt
          exact hpt (by simp [poles_apply, not_le.mp hlt])
        have hreg : P ∈ S → False := by
          intro hS
          have : (poles L t) P ≠ 0 := by
            rw [hpole_eq, finsum_eq_sum_of_support_subset _ (s := S) (by
              intro Q hQ
              rw [Function.mem_support] at hQ
              by_contra hn
              apply hQ
              have a0 : 0 ≤ Q.ord x₀ := by
                by_contra hl; exact hn (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hl]))
              have a1 : 0 ≤ Q.ord x₁ := by
                by_contra hl; exact hn (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hl]))
              simp [a0, a1])]
            rw [show (∑ x ∈ S, Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀) (-x.ord x₁)))) P =
              ∑ x ∈ S, (Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀) (-x.ord x₁)))) P from
              map_sum (Finsupp.applyAddHom P) _ _, Finset.sum_eq_single P
              (fun Q _ hQP => by simp [hQP]) (fun hn => (hn hS).elim), Finsupp.single_eq_same]
            rcases Finset.mem_union.mp hS with ha0 | ha1
            · have ha0' : (poles L x₀) P ≠ 0 := Finsupp.mem_support_iff.mp ha0
              rw [poles_apply] at ha0'; omega
            · have ha1' : (poles L x₁) P ≠ 0 := Finsupp.mem_support_iff.mp ha1
              rw [poles_apply] at ha1'; omega
          exact hpt (Finsupp.mem_support_iff.mpr this)
        by_contra hlt
        exact hreg (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hlt]))
      obtain ⟨c, hc⟩ := Curve.exists_algebraMap_eq_of_valuation_le_one
        (fun P : Place L F => P.valuation_le_one_iff.mpr (h0 P))
      exact hm.transcendental (hc ▸ isAlgebraic_algebraMap c)
    obtain ⟨P, hP⟩ := hne
    have hneg : P.ord t < 0 := by
      have hp' : (poles L t) P ≠ 0 := Finsupp.mem_support_iff.mp hP
      rw [poles_apply] at hp'; omega
    obtain ⟨q, hq0, hq⟩ := ha
    have hval := congrArg (fun z : F => P.1 z) hq
    rw [map_zero] at hval
    have hq_pos : 0 < q.natDegree := by
      by_contra h0
      have hd0 : q.natDegree = 0 := by omega
      have hc := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hc, Polynomial.aeval_C] at hq
      exact hq0 (by rw [hc, (algebraMap L F).injective (hq.trans (map_zero _).symm), map_zero])
    have hlead : ∀ i < q.natDegree,
        P.1 (algebraMap L F (q.coeff i) * t ^ i) <
          P.1 (algebraMap L F (q.coeff q.natDegree) * t ^ q.natDegree) := by
      intro i hi
      by_cases hci : q.coeff i = 0
      · rw [hci, map_zero, zero_mul, map_zero]
        have hcd_ne : P.1 (algebraMap L F (q.coeff q.natDegree) * t ^ q.natDegree) ≠ 0 :=
          (map_ne_zero P.1).mpr (mul_ne_zero
            ((map_ne_zero_iff _ (algebraMap L F).injective).mpr
              (Polynomial.leadingCoeff_ne_zero.mpr hq0))
            (pow_ne_zero _ (fun ht0 => by simp [ht0] at hneg)))
        exact zero_lt_iff.mpr hcd_ne
      · have hci' : P.1 (algebraMap L F (q.coeff i)) = 1 := P.2.2 _ hci
        have hcd' : P.1 (algebraMap L F (q.coeff q.natDegree)) = 1 :=
          P.2.2 _ (Polynomial.leadingCoeff_ne_zero.mpr hq0)
        rw [map_mul, map_mul, hci', hcd', one_mul, one_mul, map_pow, map_pow]
        have ht_ne : t ≠ 0 := fun h0 => by simp [h0] at hneg
        rw [← WithZero.exp_log (show P.1 t ≠ 0 by exact (map_ne_zero _).mpr ht_ne),
          ← exp_nsmul, ← exp_nsmul, exp_lt_exp, nsmul_eq_mul, nsmul_eq_mul]
        have hlog_pos : 0 < (P.1 t).log := by
          have : P.ord t = -(P.1 t).log := rfl
          omega
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hlog_pos
    have hlt_sum : P.1 (∑ i ∈ Finset.range q.natDegree, algebraMap L F (q.coeff i) * t ^ i) <
        P.1 (algebraMap L F (q.coeff q.natDegree) * t ^ q.natDegree) :=
      P.1.map_sum_lt ((map_ne_zero P.1).mpr (mul_ne_zero
        ((map_ne_zero_iff _ (algebraMap L F).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0))
        (pow_ne_zero _ (fun ht0 => by simp [ht0] at hneg))))
        (fun i hi => hlead i (Finset.mem_range.mp hi))
    have hsum_eq : Polynomial.aeval t q =
        (∑ i ∈ Finset.range q.natDegree, algebraMap L F (q.coeff i) * t ^ i) +
          algebraMap L F (q.coeff q.natDegree) * t ^ q.natDegree := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
      simp only [Algebra.smul_def]
    rw [hsum_eq, P.1.map_add_eq_of_lt_right hlt_sum] at hval
    have : P.1 (algebraMap L F (q.coeff q.natDegree) * t ^ q.natDegree) ≠ 0 :=
      (map_ne_zero P.1).mpr (mul_ne_zero
        ((map_ne_zero_iff _ (algebraMap L F).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0))
        (pow_ne_zero _ (fun ht0 => by simp [ht0] at hneg)))
    exact this hval
  have hm_h : IsPlaneModel h t x₁ :=
    ⟨⟨hm.irreducible.map shear, htr_t, hzero_h⟩, htop_h⟩
  exact_mod_cast (hm_h.finrank_eq_degreeOf.trans hdeg_one)

end GenusAndElliptic

/-- Helper: any function field generated by a smooth short Weierstrass equation
y^2 = x^3 + A*x + B over an algebraically closed char-0 field carries a nowhere-vanishing
regular differential (hence has genus 1). -/
lemma short_weierstrass_regular_form {L F : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field F] [Algebra L F] [IsFunctionField L F] (A B : L)
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (x y : F)
    (hxy : y ^ 2 = x ^ 3 + algebraMap L F A * x + algebraMap L F B)
    (htr_x : Transcendental L x)
    (hf_irr : Irreducible (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) L))
    (htop : L⟮x, y⟯ = ⊤) :
    ∃ ω : Ω[F⁄L], ω ≠ 0 ∧ ∀ P : Place L F, P.ordForm ω = 0 := by
  let f : MvPolynomial (Fin 2) L := X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B)
  have hf_deg : f.degreeOf 1 = 2 := by
    have h1 : (X 1 ^ 2 : MvPolynomial (Fin 2) L).degreeOf 1 = 2 := by
      rw [X_pow_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero, Finsupp.single_eq_same]
    have h2 : (X 0 ^ 3 + C A * X 0 + C B : MvPolynomial (Fin 2) L).degreeOf 1 = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_add_le _ _ _).trans (max_le
          (degreeOf_X_pow_of_ne 3 (by decide)).le
          ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_of_ne (by decide)).le))
      · simp [degreeOf_C]
    have hle : f.degreeOf 1 ≤ 2 :=
      (degreeOf_sub_le _ _ _).trans (max_le h1.le (by omega))
    have hge : 2 ≤ f.degreeOf 1 := by
      let m : Fin 2 →₀ ℕ := Finsupp.single 1 2
      have hc : f.coeff m = 1 := by
        simp [f, m, X_pow_eq_monomial, coeff_monomial, coeff_C_mul, coeff_X,
          show Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single (1 : Fin 2) 2 from
            fun he => by simpa using congrArg (fun g => g 0) he,
          show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 from
            fun he => by simpa using congrArg (fun g => g 0) he,
          show (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 2 from
            fun he => by simpa using congrArg (fun g => g 1) he]
      have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
      simpa [m] using le_degreeOf_of_mem_support 1 hmem
    omega
  have hf_deg0 : f.degreeOf 0 ≠ 0 := by
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 3
    have hc : f.coeff m = -1 := by
      simp [f, m, X_pow_eq_monomial, coeff_monomial, coeff_C_mul, coeff_X,
        show Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 1) he,
        show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 0) he,
        show (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 0) he]
    have hge := le_degreeOf_of_mem_support 0 (MvPolynomial.mem_support_iff (p := f) (m := m) |>.mpr (by
      rw [hc]; exact neg_ne_zero.mpr one_ne_zero))
    have h3 : 3 ≤ f.degreeOf 0 := by simpa [m] using hge
    omega
  have hm_f : IsPlaneModel f x y := by
    have hzero : aeval ![x, y] f = 0 := by
      simp [f, map_sub, map_add, map_mul, map_pow, aeval_X]
      linear_combination hxy
    exact ⟨⟨hf_irr, htr_x, hzero⟩, htop⟩
  have hfin2 : Module.finrank L⟮x⟯ F = 2 := hm_f.finrank_eq_degreeOf.trans hf_deg
  have hdx_ne : diff L x ≠ 0 := htr_x.diff_ne_zero
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hxy
    exact htr_x ⟨Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B,
      by
        intro hq
        have := congrArg (fun p : Polynomial L => p.coeff 3) hq
        simp [Polynomial.coeff_X_pow] at this,
      by simpa [map_add, map_mul, map_pow] using hxy.symm⟩
  have : CharZero F := Algebra.charZero_of_charZero L F
  have h2_ne : (2 : F) ≠ 0 := by norm_num
  let ω : Ω[F⁄L] := (2 * y)⁻¹ • diff L x
  have hω_ne : ω ≠ 0 := smul_ne_zero (inv_ne_zero (mul_ne_zero h2_ne hy_ne)) hdx_ne
  have hdiff_rel : (2 * y) • diff L y = (3 * x ^ 2 + algebraMap L F A) • diff L x := by
    have h0 := congrArg (diff L) hxy
    have hlhs : diff L (y ^ 2) = (2 * y) • diff L y := by
      change KaehlerDifferential.D L F (y ^ 2) = (2 * y) • KaehlerDifferential.D L F y
      rw [sq, Derivation.leibniz, two_mul, add_smul]
    have hx3 : diff L (x ^ 3) = (3 * x ^ 2) • diff L x := by
      change KaehlerDifferential.D L F (x ^ 3) = (3 * x ^ 2) • KaehlerDifferential.D L F x
      rw [pow_succ, sq, Derivation.leibniz, Derivation.leibniz, smul_add, smul_smul,
        show x * x = x ^ 2 by ring,
        show (3 : F) * x ^ 2 = x ^ 2 + (x ^ 2 + x ^ 2) by ring, add_smul, add_smul]
    have hAx : diff L (algebraMap L F A * x) = algebraMap L F A • diff L x := by
      change KaehlerDifferential.D L F (algebraMap L F A * x) = algebraMap L F A • KaehlerDifferential.D L F x
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    have hB : diff L (algebraMap L F B) = 0 := Derivation.map_algebraMap _ _
    have hrhs : diff L (x ^ 3 + algebraMap L F A * x + algebraMap L F B) =
        (3 * x ^ 2 + algebraMap L F A) • diff L x := by
      change (KaehlerDifferential.D L F) _ = _
      rw [map_add, map_add, show (KaehlerDifferential.D L F) (x ^ 3) = diff L (x ^ 3) from rfl,
        show (KaehlerDifferential.D L F) (algebraMap L F A * x) = diff L (algebraMap L F A * x) from rfl,
        show (KaehlerDifferential.D L F) (algebraMap L F B) = diff L (algebraMap L F B) from rfl,
        hx3, hAx, hB, add_zero, ← add_smul]
    exact hlhs.symm.trans (h0.trans hrhs)
  have hω_alt : ω = (3 * x ^ 2 + algebraMap L F A)⁻¹ • diff L y := by
    by_cases h0 : 3 * x ^ 2 + algebraMap L F A = 0
    · exfalso
      exact htr_x ⟨Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C A,
        fun hz => by
          have := congrArg (fun p : Polynomial L => p.coeff 2) hz
          simp at this,
        by simpa [map_add, map_mul, map_pow, map_ofNat] using h0⟩
    · apply smul_right_injective Ω[F⁄L] (mul_ne_zero h2_ne hy_ne)
      dsimp only
      rw [show ω = (2 * y)⁻¹ • diff L x from rfl, smul_smul,
        mul_inv_cancel₀ (mul_ne_zero h2_ne hy_ne), one_smul, smul_smul,
        mul_comm (2 * y), ← smul_smul, hdiff_rel, smul_smul, inv_mul_cancel₀ h0, one_smul]
  refine ⟨ω, hω_ne, ?_⟩
  intro P
  by_cases hreg_x : P.1 x ≤ 1
  · have hreg_y : P.1 y ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have hrhs : P.1 (x ^ 3 + algebraMap L F A * x + algebraMap L F B) ≤ 1 := by
        refine (P.1.map_add _ _).trans (max_le ?_ (P.algebraMap_mem_ring B))
        refine (P.1.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_pow]; exact pow_le_one' hreg_x 3
        · rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring A) hreg_x).trans_eq (mul_one 1)
      rw [← hxy, map_pow] at hrhs
      exact (one_lt_pow₀ hlt (by decide : 2 ≠ 0)).not_ge hrhs
    let a : L := P.value x
    let b : L := P.value y
    have hP_x : P ∈ fibre L x a := P.mem_fibre_value P.deg_eq_one hreg_x
    have hP_y : P ∈ fibre L y b := P.mem_fibre_value P.deg_eq_one hreg_y
    have hab : b ^ 2 = a ^ 3 + A * a + B := by
      have hf_mem := P.aeval_mem_fibre (z := ![x, y]) (p := ![a, b])
        (Fin.forall_fin_two.mpr ⟨hP_x, hP_y⟩) f
      have hv0 := fibre.value_eq hf_mem
      rw [hm_f.aeval_eq_zero, map_zero] at hv0
      simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hv0
      exact sub_eq_zero.mp hv0.symm
    have hu_zero : eval ![a, b] f = 0 := by
      simp [f, map_sub, map_add, map_mul, map_pow]
      linear_combination hab
    have hpd0 : eval ![a, b] (pderiv 0 f) = -(3 * a ^ 2 + A) := by
      have hd : pderiv 0 f = -(C 3 * X 0 ^ 2 + C A) := by
        simp [f, pderiv_X, map_sub, map_add, Derivation.leibniz_pow, map_ofNat]
      rw [hd]; simp [map_neg, map_add, map_mul, map_pow]
    have hpd1 : eval ![a, b] (pderiv 1 f) = 2 * b := by
      have hd : pderiv 1 f = C 2 * X 1 := by
        simp [f, pderiv_X, map_sub, map_add, Derivation.leibniz_pow, map_ofNat]
      rw [hd]; simp [map_mul]
    by_cases hb : b ≠ 0
    · have h2y_unit : P.1 (2 * y) = 1 := by
        have hmem : P ∈ fibre L (2 * y) (2 * b) := by
          have := smul_mem_fibre hP_y (2 : L)
          rwa [show (2 : L) • y = 2 * y by rw [Algebra.smul_def, map_ofNat]] at this
        have hne := (P.valuation_lt_one_iff_of_mem_fibre hmem).not.mpr (mul_ne_zero (by norm_num) hb)
        exact le_antisymm (fibre.valuation_le_one hmem) (not_lt.mp hne)
      have hord_2y : P.ord (2 * y) = 0 :=
        (P.1.ord_eq_zero_iff (mul_ne_zero h2_ne hy_ne)).mpr h2y_unit
      have hsm1 : eval ![a, b] (pderiv 1 f) ≠ 0 := by
        rw [hpd1]; exact mul_ne_zero (by norm_num) hb
      obtain ⟨P', _, huniq, hord_unif⟩ := smooth_point_unique_place hm_f hf_deg0 ![a, b] hu_zero ⟨1, hsm1⟩
      have hPP' : P = P' := huniq P ⟨hP_x, hP_y⟩
      have hord_xa : P.ord (x - algebraMap L F a) = 1 := by
        rw [hPP']; simpa using hord_unif 1 hsm1
      rw [show ω = (2 * y)⁻¹ • diff L x from rfl,
        P.ordForm_smul (inv_ne_zero (mul_ne_zero h2_ne hy_ne)) hdx_ne,
        show P.ord (2 * y)⁻¹ = -P.ord (2 * y) from P.1.ord_inv (2 * y),
        hord_2y, neg_zero, zero_add, P.ordForm_diff_eq_ord_sub_value htr_x,
        hord_xa, sub_self]
    · push Not at hb
      have h3a : 3 * a ^ 2 + A ≠ 0 := by
        intro h0
        apply hdisc
        have ha3 : a ^ 3 + A * a + B = 0 := by rw [hb] at hab; simpa using hab.symm
        have hAeq : A = -3 * a ^ 2 := by linear_combination h0
        rw [hAeq] at ha3 ⊢
        have hBeq : B = 2 * a ^ 3 := by linear_combination ha3
        rw [hBeq]; ring
      have hsm0 : eval ![a, b] (pderiv 0 f) ≠ 0 := by
        rw [hpd0]; exact neg_ne_zero.mpr h3a
      obtain ⟨P', _, huniq, hord_unif⟩ := smooth_point_unique_place hm_f hf_deg0 ![a, b] hu_zero ⟨0, hsm0⟩
      have hPP' : P = P' := huniq P ⟨hP_x, hP_y⟩
      have hord_y : P.ord y = 1 := by
        rw [hPP']; simpa [hb] using hord_unif 0 hsm0
      have hdy_ne : diff L y ≠ 0 := P.diff_ne_zero_of_ord_eq_one hord_y
      have h3x_unit : P.1 (3 * x ^ 2 + algebraMap L F A) = 1 := by
        have hmem : P ∈ fibre L (3 * x ^ 2 + algebraMap L F A) (3 * a ^ 2 + A) := by
          have := P.aeval_mem_fibre (z := ![x, y]) (p := ![a, b])
            (Fin.forall_fin_two.mpr ⟨hP_x, hP_y⟩)
            (C 3 * X 0 ^ 2 + C A : MvPolynomial (Fin 2) L)
          simpa [map_add, map_mul, map_pow, aeval_X, map_ofNat] using this
        have hne := (P.valuation_lt_one_iff_of_mem_fibre hmem).not.mpr h3a
        exact le_antisymm (fibre.valuation_le_one hmem) (not_lt.mp hne)
      have h3x_ne : 3 * x ^ 2 + algebraMap L F A ≠ 0 := fun h0 => by simp [h0] at h3x_unit
      have hord_3x : P.ord (3 * x ^ 2 + algebraMap L F A) = 0 :=
        (P.1.ord_eq_zero_iff h3x_ne).mpr h3x_unit
      rw [hω_alt, P.ordForm_smul (inv_ne_zero h3x_ne) hdy_ne,
        show P.ord (3 * x ^ 2 + algebraMap L F A)⁻¹ = -P.ord (3 * x ^ 2 + algebraMap L F A) from
          P.1.ord_inv _,
        hord_3x, neg_zero, zero_add, P.ordForm_diff_of_ord_eq_one hord_y]
  · push Not at hreg_x
    have hx_neg : P.ord x < 0 := by
      by_contra h0; exact hreg_x.not_ge (P.valuation_le_one_iff.mpr (not_lt.mp h0))
    have hx_ne : x ≠ 0 := fun h0 => by simp [h0] at hx_neg
    have hlt1 : P.1 (algebraMap L F A * x) < P.1 (x ^ 3) := by
      rw [map_mul, map_pow]
      by_cases hA : A = 0
      · simp [hA]; exact pow_pos (zero_lt_iff.mpr ((map_ne_zero P.1).mpr hx_ne)) 3
      · have hA1 : P.1 (algebraMap L F A) = 1 := P.2.2 A hA
        rw [hA1, one_mul]
        simpa [pow_one] using pow_lt_pow_right₀ hreg_x (by decide : 1 < 3)
    have hlt2 : P.1 (algebraMap L F B) < P.1 (x ^ 3) := by
      calc P.1 (algebraMap L F B) ≤ 1 := P.algebraMap_mem_ring B
        _ < P.1 x ^ 3 := one_lt_pow₀ hreg_x (by decide : 3 ≠ 0)
        _ = P.1 (x ^ 3) := (map_pow _ _ _).symm
    have hval_eq : P.1 (y ^ 2) = P.1 (x ^ 3) := by
      rw [hxy, P.1.map_add_eq_of_lt_left (by rwa [P.1.map_add_eq_of_lt_left hlt1]),
        P.1.map_add_eq_of_lt_left hlt1]
    have hord_rel : 2 * P.ord y = 3 * P.ord x := by
      have h1 := congrArg (fun z : ℤᵐ⁰ => z.log) hval_eq
      rw [map_pow, map_pow, ← WithZero.exp_log ((map_ne_zero P.1).mpr hy_ne),
        ← WithZero.exp_log ((map_ne_zero P.1).mpr hx_ne),
        ← exp_nsmul, ← exp_nsmul, log_exp, log_exp] at h1
      have h1' : 2 * (P.1 y).log = 3 * (P.1 x).log := by simpa [nsmul_eq_mul] using h1
      have hyo : P.ord y = -(P.1 y).log := rfl
      have hxo : P.ord x = -(P.1 x).log := rfl
      omega
    have hdeg_le : -P.ord x ≤ 2 := by
      have hmem : P ∈ (poles L x).support := by simp [poles_apply, hx_neg]
      have hle : (poles L x) P ≤ (poles L x).deg := by
        change (poles L x) P ≤ ∑ Q ∈ (poles L x).support, (poles L x) Q * (Q.deg : ℤ)
        refine le_trans ?_ (Finset.single_le_sum (f := fun Q : Place L F => (poles L x) Q * (Q.deg : ℤ))
          (fun Q _ => mul_nonneg (by simp [poles_apply]) (Int.natCast_nonneg _)) hmem)
        simp [P.deg_eq_one]
      rw [Curve.deg_poles_eq_finrank, hfin2] at hle
      simp [poles_apply] at hle
      omega
    have hord_x : P.ord x = -2 := by omega
    have hord_y : P.ord y = -3 := by omega
    have hord_2y : P.ord (2 * y) = -3 := by
      have h2_eq : (2 : F) * y = algebraMap L F 2 * y := by rw [map_ofNat]
      change P.1.ord (2 * y) = -3
      rw [h2_eq, P.1.ord_mul ((map_ne_zero_iff _ (algebraMap L F).injective).mpr (by norm_num)) hy_ne]
      have h2o : P.1.ord (algebraMap L F 2) = 0 :=
        P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap 2)
      rw [h2o, zero_add]; exact hord_y
    rw [show ω = (2 * y)⁻¹ • diff L x from rfl,
      P.ordForm_smul (inv_ne_zero (mul_ne_zero h2_ne hy_ne)) hdx_ne,
      show P.ord (2 * y)⁻¹ = -P.ord (2 * y) from P.1.ord_inv (2 * y),
      hord_2y, P.ordForm_diff_of_ord_ne_zero (by omega : P.ord x ≠ 0), hord_x]
    omega

/-- Helper: a short Weierstrass elliptic curve over any algebraically closed char-0 field
carries a nowhere-vanishing regular differential (hence has genus 1). -/
lemma genus_short_weierstrass_eq_one {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    (A B : L) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let E : WeierstrassCurve L := ⟨0, 0, 0, A, B⟩
    ∃ ω : Ω[E.toAffine.FunctionField⁄L], ω ≠ 0 ∧ ∀ P : Place L E.toAffine.FunctionField,
      P.ordForm ω = 0 := by
  intro E
  have hΔ : E.Δ ≠ 0 := by
    have : E.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hdisc
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  let F := E.toAffine.FunctionField
  let Coord := E.toAffine.CoordinateRing
  let x : F := algebraMap Coord F (algebraMap (Polynomial L) Coord Polynomial.X)
  let y : F := algebraMap Coord F (AdjoinRoot.root E.toAffine.polynomial)
  have hxy : y ^ 2 = x ^ 3 + algebraMap L F A * x + algebraMap L F B := by
    have hr := AdjoinRoot.mk_self (f := E.toAffine.polynomial)
    change AdjoinRoot.mk E.toAffine.polynomial
      (Polynomial.X ^ 2 + Polynomial.C (Polynomial.C (0 : L) * Polynomial.X + Polynomial.C 0) *
        Polynomial.X - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
        Polynomial.C A * Polynomial.X + Polynomial.C B)) = 0 at hr
    rw [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at hr
    have hr' := congrArg (algebraMap Coord F) hr
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, zero_mul, add_zero] at hr'
    exact sub_eq_zero.mp hr'
  have htr_x : Transcendental L x := by
    intro ⟨p, hp0, hp⟩
    apply hp0
    have hev : Polynomial.aeval x p = algebraMap Coord F (algebraMap (Polynomial L) Coord p) := by
      have h1 : ∀ r : Polynomial L, Polynomial.aeval x r = algebraMap (Polynomial L) F r := by
        intro r
        induction r using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      exact (h1 p).trans (IsScalarTower.algebraMap_apply (Polynomial L) Coord F p)
    have h0 : algebraMap Coord F (algebraMap (Polynomial L) Coord p) = 0 := hev.symm.trans hp
    exact FaithfulSMul.algebraMap_injective (Polynomial L) Coord
      (IsFractionRing.injective Coord F (h0.trans (by simp)))
  have htop : L⟮x, y⟯ = ⊤ := by
    apply top_unique; intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Coord) z
    have hpoly : ∀ r : Polynomial L,
        algebraMap Coord F (algebraMap (Polynomial L) Coord r) ∈ L⟮x, y⟯ := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r s hr hs => simp only [map_add]; exact (L⟮x, y⟯).add_mem hr hs
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow]
        exact (L⟮x, y⟯).mul_mem (algebraMap_mem _ _)
          ((L⟮x, y⟯).pow_mem (subset_adjoin L _ (Or.inl rfl)) k)
    have hmem : ∀ c : Coord, algebraMap Coord F c ∈ L⟮x, y⟯ := by
      intro c
      refine AdjoinRoot.induction_on (f := E.toAffine.polynomial) c fun q => ?_
      induction q using Polynomial.induction_on' with
      | add r s hr hs => simp only [map_add] at hr hs ⊢; exact (L⟮x, y⟯).add_mem hr hs
      | monomial k r =>
        have hk : algebraMap Coord F
            (AdjoinRoot.mk E.toAffine.polynomial (Polynomial.monomial k r)) =
            algebraMap Coord F (algebraMap (Polynomial L) Coord r) * y ^ k := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]; rfl
        rw [hk]
        exact (L⟮x, y⟯).mul_mem (hpoly r) ((L⟮x, y⟯).pow_mem (subset_adjoin L _ (Or.inr rfl)) k)
    exact (L⟮x, y⟯).div_mem (hmem a) (hmem b)
  have hf_irr : Irreducible (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) L) := by
    have hf_eq : Polynomial.Bivariate.equivMvPolynomial L E.toAffine.polynomial =
        (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) L) := by
      simp [E, WeierstrassCurve.Affine.polynomial, map_sub, map_add, map_mul, map_pow]
    rw [← hf_eq]
    exact (WeierstrassCurve.Affine.irreducible_polynomial (W := E.toAffine)).map
      (Polynomial.Bivariate.equivMvPolynomial L)
  have hm : IsPlaneModel (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B)) x y :=
    ⟨⟨hf_irr, htr_x, by simp [map_sub, map_add, map_mul, map_pow, aeval_X]; linear_combination hxy⟩, htop⟩
  have : IsFunctionField L F := hm.isFunctionField
  exact short_weierstrass_regular_form A B hdisc x y hxy htr_x hf_irr htop

end Conjectures.CenterManuscripts.NodeAlg
