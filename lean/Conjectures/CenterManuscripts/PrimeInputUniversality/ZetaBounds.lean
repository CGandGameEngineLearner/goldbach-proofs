import Mathlib

namespace PrimeInputUniversality

open scoped BigOperators nonZeroDivisors Real Topology
open Filter NumberField IsDedekindDomain

abbrev PrimeIdeal (K : Type*) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

private lemma absNorm_primeIdeal_ge_two {K : Type*} [Field K] [NumberField K]
    (P : PrimeIdeal K) : 2 ≤ Ideal.absNorm P.asIdeal := by
  have hpos : 0 < Ideal.absNorm P.asIdeal :=
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have hne1 : Ideal.absNorm P.asIdeal ≠ 1 := by
    intro h1
    exact P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  omega

private lemma ideal_count_asymptotic_bounds (K : Type*) [Field K] [NumberField K] :
    ∃ (c₁ c₂ : ℝ) (X₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ X₀ ∧
      (∀ N : ℕ, X₀ ≤ N →
        c₁ * (N : ℝ) ≤ (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ)) ∧
      (∀ N : ℕ,
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) ≤ c₂ * (N : ℝ)) := by
  classical
  set cK : ℝ :=
    (2 ^ InfinitePlace.nrRealPlaces K * (2 * π) ^ InfinitePlace.nrComplexPlaces K *
      Units.regulator K * classNumber K) /
    (Units.torsionOrder K * Real.sqrt |(discr K : ℝ)|)
  have hcK_pos : 0 < cK := by
    have h1 : (0 : ℝ) < 2 ^ InfinitePlace.nrRealPlaces K := by positivity
    have h2 : (0 : ℝ) < (2 * π) ^ InfinitePlace.nrComplexPlaces K := by positivity
    have h3 : (0 : ℝ) < Units.regulator K := Units.regulator_pos K
    have h4 : (0 : ℝ) < (classNumber K : ℝ) := Nat.cast_pos.mpr (classNumber_pos K)
    have h5 : (0 : ℝ) < (Units.torsionOrder K : ℝ) := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
    have h6 : (0 : ℝ) < Real.sqrt |(discr K : ℝ)| := by
      refine Real.sqrt_pos.mpr (abs_pos.mpr ?_)
      exact_mod_cast discr_ne_zero K
    exact div_pos (mul_pos (mul_pos (mul_pos h1 h2) h3) h4) (mul_pos h5 h6)
  have htend := NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  have hev := (Metric.tendsto_atTop.mp htend) (cK / 2) (half_pos hcK_pos)
  obtain ⟨S₀, hS₀⟩ := hev
  let X₀ : ℕ := max 1 (Nat.ceil S₀)
  have hX₀_ge1 : 1 ≤ X₀ := le_max_left _ _
  have hbounds_ge : ∀ N : ℕ, X₀ ≤ N →
      (cK / 2) * (N : ℝ) ≤
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) ∧
      (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) ≤
        (3 * cK / 2) * (N : ℝ) := by
    intro N hN
    have hNS : S₀ ≤ (N : ℝ) := le_trans (Nat.le_ceil S₀) (by exact_mod_cast le_trans (le_max_right 1 _) hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hX₀_ge1 hN))
    have hdist := hS₀ (N : ℝ) hNS
    rw [Real.dist_eq, abs_lt] at hdist
    have hcard_eq :
        Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} =
        Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun I => ?_)
      exact Nat.cast_le
    rw [hcard_eq] at hdist
    constructor
    · have hlow : cK / 2 ≤ (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) / (N : ℝ) := by
        linarith
      exact (le_div_iff₀ hNpos).mp hlow
    · have hhi : (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) / (N : ℝ) ≤ 3 * cK / 2 := by
        linarith
      exact (div_le_iff₀ hNpos).mp hhi
  let Msmall : ℝ :=
    (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X₀} : ℝ)
  refine ⟨cK / 2, max (3 * cK / 2) (Msmall + 1), X₀, half_pos hcK_pos, by positivity, hX₀_ge1,
    fun N hN => (hbounds_ge N hN).1, fun N => ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 0} := by
      refine ⟨fun ⟨I, hI⟩ => ?_⟩
      have hpos := Ideal.absNorm_pos_of_nonZeroDivisors I
      omega
    have hcard0 : Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 0} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl hempty
    rw [hcard0]
    simp
  · by_cases hNX : X₀ ≤ N
    · exact le_trans (hbounds_ge N hNX).2
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N))
    · have hle : N ≤ X₀ := by omega
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
      have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X₀} :=
        Ring.HasFiniteQuotients.finite_absNorm_le₀ X₀
      have hmono :
          Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} ≤
          Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X₀} := by
        refine Nat.card_le_card_of_injective
          (fun I : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} =>
            (⟨I.1, le_trans I.2 hle⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X₀})) ?_
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        simp only [Subtype.mk.injEq] at hab
        subst hab
        rfl
      have hmonoR :
          (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ) ≤ Msmall := by
        dsimp only [Msmall]
        exact_mod_cast hmono
      calc
        (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} : ℝ)
            ≤ Msmall := hmonoR
        _ ≤ Msmall + 1 := by linarith
        _ ≤ max (3 * cK / 2) (Msmall + 1) := le_max_right _ _
        _ = max (3 * cK / 2) (Msmall + 1) * 1 := (mul_one _).symm
        _ ≤ max (3 * cK / 2) (Msmall + 1) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hNge1 (by positivity)

private lemma rpow_neg_le_of_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (le_trans ha.le hab), Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow ha.le hab hs)

private lemma one_sub_rpow_inv_le {R : ℝ} (hR : 1 < R) {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    (1 - R ^ (1 - s))⁻¹ ≤ (R * (Real.log R)⁻¹) / (s - 1) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hsm1 : 0 < s - 1 := by linarith
  have hx : 0 < (s - 1) * Real.log R := mul_pos hsm1 hlogR
  have hRpow : R ^ (1 - s) = Real.exp (-((s - 1) * Real.log R)) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hR)]
    ring_nf
  have hexp_le : Real.exp ((s - 1) * Real.log R) ≤ R := by
    have h1 : (s - 1) * Real.log R ≤ Real.log R := by
      nlinarith
    calc
      Real.exp ((s - 1) * Real.log R) ≤ Real.exp (Real.log R) := Real.exp_le_exp.mpr h1
      _ = R := Real.exp_log (lt_trans zero_lt_one hR)
  have h1sub : 1 - Real.exp (-((s - 1) * Real.log R)) ≥
      ((s - 1) * Real.log R) / R := by
    have hbase := Real.add_one_le_exp ((s - 1) * Real.log R)
    have hposE : 0 < Real.exp ((s - 1) * Real.log R) := Real.exp_pos _
    have hposR : 0 < R := lt_trans zero_lt_one hR
    rw [Real.exp_neg]
    have hstep : 1 - (Real.exp ((s - 1) * Real.log R))⁻¹ =
        (Real.exp ((s - 1) * Real.log R) - 1) / Real.exp ((s - 1) * Real.log R) := by
      field_simp [hposE.ne']
    rw [hstep]
    have hnum : (s - 1) * Real.log R ≤ Real.exp ((s - 1) * Real.log R) - 1 := by linarith
    calc
      ((s - 1) * Real.log R) / R
          ≤ ((s - 1) * Real.log R) / Real.exp ((s - 1) * Real.log R) :=
            div_le_div_of_nonneg_left hx.le hposE hexp_le
      _ ≤ (Real.exp ((s - 1) * Real.log R) - 1) / Real.exp ((s - 1) * Real.log R) :=
            div_le_div_of_nonneg_right hnum hposE.le
  rw [hRpow]
  have hpos_lhs : 0 < ((s - 1) * Real.log R) / R := div_pos hx (lt_trans zero_lt_one hR)
  calc
    (1 - Real.exp (-((s - 1) * Real.log R)))⁻¹
        ≤ (((s - 1) * Real.log R) / R)⁻¹ := inv_anti₀ hpos_lhs h1sub
    _ = (R * (Real.log R)⁻¹) / (s - 1) := by
          field_simp [hlogR.ne', hsm1.ne']

private lemma one_sub_rpow_inv_ge {R : ℝ} (hR : 1 < R) {s : ℝ} (hs1 : 1 < s) :
    (Real.log R)⁻¹ / (s - 1) ≤ (1 - R ^ (1 - s))⁻¹ := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hsm1 : 0 < s - 1 := by linarith
  have hx : 0 < (s - 1) * Real.log R := mul_pos hsm1 hlogR
  have hRpow : R ^ (1 - s) = Real.exp (-((s - 1) * Real.log R)) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hR)]
    ring_nf
  rw [hRpow]
  have hle : 1 - Real.exp (-((s - 1) * Real.log R)) ≤ (s - 1) * Real.log R := by
    have := Real.add_one_le_exp (-((s - 1) * Real.log R))
    linarith
  have hpos : 0 < 1 - Real.exp (-((s - 1) * Real.log R)) := by
    have : Real.exp (-((s - 1) * Real.log R)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  calc
    (Real.log R)⁻¹ / (s - 1) = ((s - 1) * Real.log R)⁻¹ := by
      field_simp [hlogR.ne', hsm1.ne']
    _ ≤ (1 - Real.exp (-((s - 1) * Real.log R)))⁻¹ := inv_anti₀ hpos hle

theorem dedekindZeta_bounds (K : Type*) [Field K] [NumberField K] :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ s : ℝ, 1 < s → s ≤ 2 →
        Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)) ∧
        C₁ / (s - 1) ≤ ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ∧
        ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤ C₂ / (s - 1) := by
  classical
  obtain ⟨c₁, c₂, X₀, hc₁, hc₂, hX₀, hlow, hhi⟩ := ideal_count_asymptotic_bounds K
  let R : ℕ := max 2 (Nat.ceil (2 * c₂ / c₁) + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hR_ratio : 2 * c₂ ≤ c₁ * (R : ℝ) := by
    have h1 : 2 * c₂ / c₁ ≤ (R : ℝ) := by
      have hceil : 2 * c₂ / c₁ ≤ (Nat.ceil (2 * c₂ / c₁) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (2 * c₂ / c₁) ≤ R := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans hceil (by exact_mod_cast hle)
    have h2 := (div_le_iff₀ hc₁).mp h1
    linarith
  let k₀ : ℕ := X₀
  have hRk0 : X₀ ≤ R ^ k₀ := by
    have h1 : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
    have h2 : 2 ^ k₀ ≤ R ^ k₀ := Nat.pow_le_pow_left hR2 k₀
    omega
  let C₂ : ℝ := 2 * c₂ * (2 * (Real.log 2)⁻¹)
  let C₁ : ℝ := (c₂ * ((R : ℝ) ^ (-2 : ℝ)) * ((R : ℝ) ^ (- (k₀ : ℝ)))) * (Real.log (R : ℝ))⁻¹
  have hC₂_pos : 0 < C₂ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hC₁_pos : 0 < C₁ := by
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos hR1
    have hRpos : (0 : ℝ) < (R : ℝ) := lt_trans zero_lt_one hR1
    positivity
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun s hs1 hs2 => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hblock_up : ∀ k : ℕ,
      ∑' I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)},
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
      (2 * c₂) * ((2 : ℝ) ^ (1 - s)) ^ k := by
    intro k
    haveI : Fintype {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} := by
      refine @Fintype.ofFinite _ ?_
      have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 2 ^ (k + 1)} :=
        Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) (2 ^ (k + 1))
      exact Finite.of_injective
        (fun I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} =>
          (⟨I.1, le_of_lt I.2.2⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 2 ^ (k + 1)}))
        (by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; simp only [Subtype.mk.injEq] at h; subst h; rfl)
    rw [tsum_fintype]
    have hterm : ∀ I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)},
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ k) ^ (-s) := by
      intro I
      refine rpow_neg_le_of_le (by positivity) ?_ hs0
      exact_mod_cast I.2.1
    calc
      ∑ I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)},
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)
          ≤ ∑ _I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)}, ((2 : ℝ) ^ k) ^ (-s) :=
            Finset.sum_le_sum fun I _ => hterm I
      _ = (Fintype.card {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} : ℝ) * ((2 : ℝ) ^ k) ^ (-s) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (c₂ * ((2 ^ (k + 1) : ℕ) : ℝ)) * ((2 : ℝ) ^ k) ^ (-s) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle_card :
                Fintype.card {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
                  Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} ≤
                Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 2 ^ (k + 1)} := by
              rw [← Nat.card_eq_fintype_card]
              have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 2 ^ (k + 1)} :=
                Ring.HasFiniteQuotients.finite_absNorm_le₀ (2 ^ (k + 1))
              exact Nat.card_le_card_of_injective
                (fun I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
                    Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} =>
                  (⟨I.1, le_of_lt I.2.2⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 2 ^ (k + 1)}))
                (by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; simp only [Subtype.mk.injEq] at h; subst h; rfl)
            exact le_trans (by exact_mod_cast hle_card) (hhi (2 ^ (k + 1)))
      _ = (2 * c₂) * ((2 : ℝ) ^ (1 - s)) ^ k := by
            rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← Real.rpow_natCast (2 : ℝ) k,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) k,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hexp : (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (-s)) = (2 : ℝ) ^ ((1 - s) * (k : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1
              ring
            calc
              c₂ * ((2 : ℝ) ^ (k : ℝ) * 2) * (2 : ℝ) ^ ((k : ℝ) * -s)
                  = 2 * c₂ * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) * -s)) := by ring
              _ = (2 * c₂) * (2 : ℝ) ^ ((1 - s) * (k : ℝ)) := by rw [hexp]
  have hr2_lt1 : (2 : ℝ) ^ (1 - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr2_nonneg : 0 ≤ (2 : ℝ) ^ (1 - s) := by positivity
  have hgeom2 : Summable (fun k : ℕ => (2 * c₂) * ((2 : ℝ) ^ (1 - s)) ^ k) :=
    (summable_geometric_of_lt_one hr2_nonneg hr2_lt1).mul_left (2 * c₂)
  have hfin_bound : ∀ F : Finset (Ideal (𝓞 K))⁰,
      ∑ I ∈ F, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
        (2 * c₂) * (1 - (2 : ℝ) ^ (1 - s))⁻¹ := by
    intro F
    let M : ℕ := F.sup (fun I => Ideal.absNorm (I : Ideal (𝓞 K))) + 1
    let Kmax : ℕ := M + 1
    have hlt_pow : ∀ I ∈ F, Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ Kmax := by
      intro I hI
      have h1 : Ideal.absNorm (I : Ideal (𝓞 K)) < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun J : (Ideal (𝓞 K))⁰ => Ideal.absNorm (J : Ideal (𝓞 K))) hI)
      have h2 : M < 2 ^ M := Nat.lt_two_pow_self
      have h3 : 2 ^ M ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
      omega
    have hsum_part :
        ∑ I ∈ F, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
        ∑ k ∈ Finset.range Kmax,
          ∑' I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)},
            (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
      have hmem_block : ∀ I ∈ F, ∃ k ∈ Finset.range Kmax,
          2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧ Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1) := by
        intro I hI
        refine ⟨Nat.log 2 (Ideal.absNorm (I : Ideal (𝓞 K))), ?_, ?_, ?_⟩
        · rw [Finset.mem_range]
          have hpos := Ideal.absNorm_pos_of_nonZeroDivisors I
          exact (Nat.log_lt_iff_lt_pow (by norm_num) (Nat.ne_of_gt hpos)).mpr (hlt_pow I hI)
        · exact Nat.pow_log_le_self 2 (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
        · exact Nat.lt_pow_succ_log_self (by norm_num) (Ideal.absNorm (I : Ideal (𝓞 K)))
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : (Ideal (𝓞 K))⁰ => Nat.log 2 (Ideal.absNorm (I : Ideal (𝓞 K))))
        (t := Finset.range Kmax) (fun I hI => by
          rw [Finset.mem_range]
          exact (Nat.log_lt_iff_lt_pow (by norm_num)
            (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)).mpr (hlt_pow I hI))]
      refine Finset.sum_le_sum fun k _ => ?_
      haveI : Fintype {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} := by
        refine @Fintype.ofFinite _ ?_
        have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 2 ^ (k + 1)} :=
          Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) (2 ^ (k + 1))
        exact Finite.of_injective
          (fun I : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} =>
            (⟨I.1, le_of_lt I.2.2⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 2 ^ (k + 1)}))
          (by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; simp only [Subtype.mk.injEq] at h; subst h; rfl)
      rw [tsum_fintype]
      let Fk : Finset (Ideal (𝓞 K))⁰ :=
        F.filter (fun I : (Ideal (𝓞 K))⁰ => Nat.log 2 (Ideal.absNorm (I : Ideal (𝓞 K))) = k)
      let f : {I : (Ideal (𝓞 K))⁰ // I ∈ Fk} →
          {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)} :=
        fun I => ⟨I.1, by
          have hlog : Nat.log 2 (Ideal.absNorm (I.1 : Ideal (𝓞 K))) = k := (Finset.mem_filter.mp I.2).2
          rw [← hlog]
          exact ⟨Nat.pow_log_le_self 2 (Ideal.absNorm_ne_zero_of_nonZeroDivisors I.1),
            Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
      have hfinj : Function.Injective f := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        simp only [f, Subtype.mk.injEq] at h
        subst h
        rfl
      change ∑ I ∈ Fk, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤ _
      rw [← Finset.sum_coe_sort Fk]
      calc
        ∑ I : {I : (Ideal (𝓞 K))⁰ // I ∈ Fk},
            (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)
            = ∑ J ∈ Finset.univ.image f, (Ideal.absNorm (J.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
              rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
        _ ≤ ∑ J : {I : (Ideal (𝓞 K))⁰ // 2 ^ k ≤ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) < 2 ^ (k + 1)},
              (Ideal.absNorm (J.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    calc
      ∑ I ∈ F, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)
          ≤ ∑ k ∈ Finset.range Kmax, (2 * c₂) * ((2 : ℝ) ^ (1 - s)) ^ k :=
            le_trans hsum_part (Finset.sum_le_sum fun k _ => hblock_up k)
      _ ≤ ∑' k : ℕ, (2 * c₂) * ((2 : ℝ) ^ (1 - s)) ^ k :=
            hgeom2.sum_le_tsum _ (fun k _ => by positivity)
      _ = (2 * c₂) * (1 - (2 : ℝ) ^ (1 - s))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr2_nonneg hr2_lt1]
  have hsumm : Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)) :=
    summable_of_sum_le (fun _ => by positivity) hfin_bound
  have hup : ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤ C₂ / (s - 1) := by
    have hle1 : ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
        (2 * c₂) * (1 - (2 : ℝ) ^ (1 - s))⁻¹ :=
      hsumm.tsum_le_of_sum_le hfin_bound
    have hle2 := one_sub_rpow_inv_le (by norm_num : (1 : ℝ) < 2) hs1 hs2
    calc
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)
          ≤ (2 * c₂) * (1 - (2 : ℝ) ^ (1 - s))⁻¹ := hle1
      _ ≤ (2 * c₂) * ((2 * (Real.log 2)⁻¹) / (s - 1)) :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = C₂ / (s - 1) := by simp only [C₂]; ring
  have hlow_sum : C₁ / (s - 1) ≤ ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := lt_trans zero_lt_one hR1
    have hrR_lt1 : (R : ℝ) ^ (1 - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hR1 (by linarith)
    have hrR_nonneg : 0 ≤ (R : ℝ) ^ (1 - s) := by positivity
    have hblock_low : ∀ n : ℕ,
        c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n) ≤
        ∑' I : {I : (Ideal (𝓞 K))⁰ // R ^ (k₀ + n) < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k₀ + n + 1)},
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
      intro n
      let k := k₀ + n
      have hk_ge : X₀ ≤ R ^ (k + 1) := by
        have h1 : R ^ k₀ ≤ R ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans hRk0 h1
      haveI : Fintype {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} := by
        refine @Fintype.ofFinite _ ?_
        have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} :=
          Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) (R ^ (k + 1))
        exact Finite.of_injective
          (fun I : {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} =>
            (⟨I.1, I.2.2⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)}))
          (by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; simp only [Subtype.mk.injEq] at h; subst h; rfl)
      rw [tsum_fintype]
      have hcard_ge :
          (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} : ℝ) -
          (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ k} : ℝ) ≤
          (Fintype.card {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} : ℝ) := by
        haveI : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} :=
          @Fintype.ofFinite _ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (R ^ (k + 1)))
        haveI : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ k} :=
          @Fintype.ofFinite _ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (R ^ k))
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hsum_card :
            Fintype.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} ≤
            Fintype.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ k} +
            Fintype.card {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} := by
          rw [← Fintype.card_sum]
          refine Fintype.card_le_of_injective (fun I =>
            if h : Ideal.absNorm (I.1 : Ideal (𝓞 K)) ≤ R ^ k then
              Sum.inl ⟨I.1, h⟩
            else
              Sum.inr ⟨I.1, Nat.lt_of_not_le h, I.2⟩) ?_
          intro a b hab
          by_cases ha : Ideal.absNorm (a.1 : Ideal (𝓞 K)) ≤ R ^ k <;>
            by_cases hb : Ideal.absNorm (b.1 : Ideal (𝓞 K)) ≤ R ^ k
          · simp only [dif_pos ha, dif_pos hb, Sum.inl.injEq, Subtype.mk.injEq] at hab
            exact Subtype.ext hab
          · simp only [dif_pos ha, dif_neg hb, reduceCtorEq] at hab
          · simp only [dif_neg ha, dif_pos hb, reduceCtorEq] at hab
          · simp only [dif_neg ha, dif_neg hb, Sum.inr.injEq, Subtype.mk.injEq] at hab
            exact Subtype.ext hab
        have hsumR : (Fintype.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} : ℝ) ≤
            (Fintype.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ k} : ℝ) +
            (Fintype.card {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} : ℝ) := by
          exact_mod_cast hsum_card
        linarith
      have hcard_c2 : c₂ * ((R : ℝ) ^ k) ≤
          (Fintype.card {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} : ℝ) := by
        have h1 := hlow (R ^ (k + 1)) hk_ge
        have h2 := hhi (R ^ k)
        have hpow_cast : ((R ^ (k + 1) : ℕ) : ℝ) = (R : ℝ) ^ k * (R : ℝ) := by
          rw [pow_succ, Nat.cast_mul, Nat.cast_pow]
        have hpow_cast2 : ((R ^ k : ℕ) : ℝ) = (R : ℝ) ^ k := by rw [Nat.cast_pow]
        rw [hpow_cast] at h1
        rw [hpow_cast2] at h2
        nlinarith [pow_nonneg hRpos.le k]
      calc
        c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ k
            = (c₂ * (R : ℝ) ^ k) * ((R : ℝ) ^ (k + 1)) ^ (-s) := by
              rw [← Real.rpow_natCast (R : ℝ) (k + 1), ← Real.rpow_mul hRpos.le,
                ← Real.rpow_natCast ((R : ℝ) ^ (1 - s)) k, ← Real.rpow_mul hRpos.le,
                ← Real.rpow_natCast (R : ℝ) k]
              have hexp1 : (R : ℝ) ^ (-s) * (R : ℝ) ^ ((1 - s) * (k : ℝ)) =
                  (R : ℝ) ^ ((k : ℝ) + ((k + 1 : ℕ) : ℝ) * (-s)) := by
                rw [← Real.rpow_add hRpos]
                congr 1
                push_cast
                ring
              rw [mul_assoc, hexp1, Real.rpow_add hRpos]
              ring
        _ ≤ (Fintype.card {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)} : ℝ) * ((R : ℝ) ^ (k + 1)) ^ (-s) :=
            mul_le_mul_of_nonneg_right hcard_c2 (by positivity)
        _ = ∑ _I : {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)}, ((R : ℝ) ^ (k + 1)) ^ (-s) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ I : {I : (Ideal (𝓞 K))⁰ // R ^ k < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k + 1)},
              (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum fun I _ => rpow_neg_le_of_le ?_ ?_ hs0
            · exact Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.1)
            · exact_mod_cast I.2.2
    have hpartial : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n) ≤
        ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
      intro N
      let bigF : Finset (Ideal (𝓞 K))⁰ :=
        (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) (R ^ (k₀ + N))).toFinset
      calc
        ∑ n ∈ Finset.range N, c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n)
            ≤ ∑ n ∈ Finset.range N,
                ∑ I ∈ bigF.filter (fun I : (Ideal (𝓞 K))⁰ =>
                  R ^ (k₀ + n) < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
                  Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k₀ + n + 1)),
                (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnlt : n < N := Finset.mem_range.mp hn
              have hbn := hblock_low n
              haveI : Fintype {I : (Ideal (𝓞 K))⁰ // R ^ (k₀ + n) < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
                  Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k₀ + n + 1)} := by
                refine @Fintype.ofFinite _ ?_
                have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k₀ + n + 1)} :=
                  Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) (R ^ (k₀ + n + 1))
                exact Finite.of_injective
                  (fun I : {I : (Ideal (𝓞 K))⁰ // R ^ (k₀ + n) < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
                      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k₀ + n + 1)} =>
                    (⟨I.1, I.2.2⟩ : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k₀ + n + 1)}))
                  (by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; simp only [Subtype.mk.injEq] at h; subst h; rfl)
              rw [tsum_fintype] at hbn
              refine le_trans hbn (le_of_eq ?_)
              refine Finset.sum_bij (fun I _ => I.1) ?_ ?_ ?_ ?_
              · intro I _
                rw [Finset.mem_filter]
                refine ⟨(Set.Finite.mem_toFinset _).mpr ?_, I.2⟩
                exact le_trans I.2.2 (Nat.pow_le_pow_right (by omega) (by omega))
              · intro a _ b _ h; exact Subtype.ext h
              · intro I hI
                rw [Finset.mem_filter] at hI
                exact ⟨⟨I, hI.2⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
        _ = ∑ I ∈ (Finset.range N).biUnion (fun n => bigF.filter (fun I : (Ideal (𝓞 K))⁰ =>
              R ^ (k₀ + n) < Ideal.absNorm (I : Ideal (𝓞 K)) ∧
              Ideal.absNorm (I : Ideal (𝓞 K)) ≤ R ^ (k₀ + n + 1))),
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
              rw [Finset.sum_biUnion]
              intro n₁ _ n₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro I h1 h2
              rw [Finset.mem_filter] at h1 h2
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hpow : R ^ (k₀ + n₁ + 1) ≤ R ^ (k₀ + n₂) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                omega
              · have hpow : R ^ (k₀ + n₂ + 1) ≤ R ^ (k₀ + n₁) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                omega
        _ ≤ ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) :=
            hsumm.sum_le_tsum _ (fun _ _ => by positivity)
    have hgeomR : Summable (fun n : ℕ => c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n)) := by
      have h1 : (fun n : ℕ => c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n)) =
          fun n : ℕ => (c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ k₀) * ((R : ℝ) ^ (1 - s)) ^ n := by
        ext n; rw [pow_add]; ring
      rw [h1]
      exact (summable_geometric_of_lt_one hrR_nonneg hrR_lt1).mul_left _
    have htsum_le : ∑' n : ℕ, c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n) ≤
        ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) :=
      le_of_tendsto (hgeomR.hasSum.tendsto_sum_nat) (Eventually.of_forall hpartial)
    have htsum_eq : ∑' n : ℕ, c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n) =
        c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ k₀ * (1 - (R : ℝ) ^ (1 - s))⁻¹ := by
      have h1 : (fun n : ℕ => c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ (k₀ + n)) =
          fun n : ℕ => (c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ k₀) * ((R : ℝ) ^ (1 - s)) ^ n := by
        ext n; rw [pow_add]; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hrR_nonneg hrR_lt1]
    have hRms : (R : ℝ) ^ (-2 : ℝ) ≤ (R : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le hR1.le (by linarith)
    have hRk0_ge : (R : ℝ) ^ (- (k₀ : ℝ)) ≤ ((R : ℝ) ^ (1 - s)) ^ k₀ := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ (1 - s)) k₀, ← Real.rpow_mul hRpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hR1.le ?_
      nlinarith
    have hinv_ge := one_sub_rpow_inv_ge hR1 hs1
    calc
      C₁ / (s - 1)
          = (c₂ * ((R : ℝ) ^ (-2 : ℝ)) * ((R : ℝ) ^ (- (k₀ : ℝ)))) * ((Real.log (R : ℝ))⁻¹ / (s - 1)) := by
            simp only [C₁]; ring
      _ ≤ (c₂ * ((R : ℝ) ^ (-s)) * ((R : ℝ) ^ (1 - s)) ^ k₀) * (1 - (R : ℝ) ^ (1 - s))⁻¹ := by
            refine mul_le_mul ?_ hinv_ge (by positivity) (by positivity)
            refine mul_le_mul ?_ hRk0_ge (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hRms hc₂.le
      _ ≤ ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
            rwa [← htsum_eq]
  exact ⟨hsumm, hlow_sum, hup⟩

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha] using h1.mul h2

private lemma finite_prod_le_zeta {K : Type*} [Field K] [NumberField K]
    {s : ℝ} (hs1 : 1 < s)
    (hsumm : Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)))
    (T : Finset (PrimeIdeal K)) :
    ∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ ≤
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
  classical
  have hr_lt1 : ∀ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) < 1 := by
    intro P _
    have h2 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two (absNorm_primeIdeal_ge_two P))
    exact Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
  have hpart : ∀ E : ℕ,
      ∏ P ∈ T, ∑ e ∈ Finset.range (E + 1), ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ e ≤
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
    intro E
    rw [Finset.prod_sum]
    let g : (∀ P ∈ T, ℕ) → (Ideal (𝓞 K))⁰ := fun f =>
      ⟨∏ P ∈ T.attach, P.1.asIdeal ^ (f P.1 P.2), by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        refine Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ P.1.ne_bot⟩
    have hginj : Set.InjOn g (T.pi fun _ => Finset.range (E + 1)) := by
      intro f₁ _ f₂ _ hEq
      have hval : (∏ P ∈ T.attach, P.1.asIdeal ^ (f₁ P.1 P.2)) =
          (∏ P ∈ T.attach, P.1.asIdeal ^ (f₂ P.1 P.2)) := congrArg Subtype.val hEq
      ext P hP
      have hcount := congrArg (fun I : Ideal (𝓞 K) =>
        Multiset.count P.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)) hval
      have hcalc : ∀ (f : ∀ Q ∈ T, ℕ),
          Multiset.count P.asIdeal
            (UniqueFactorizationMonoid.normalizedFactors (∏ Q ∈ T.attach, Q.1.asIdeal ^ (f Q.1 Q.2))) = f P hP := by
        intro f
        have hprod_nf :
            UniqueFactorizationMonoid.normalizedFactors (∏ Q ∈ T.attach, Q.1.asIdeal ^ (f Q.1 Q.2)) =
            ∑ Q ∈ T.attach, f Q.1 Q.2 • {Q.1.asIdeal} := by
          have hind : ∀ (U : Finset {Q : PrimeIdeal K // Q ∈ T}),
              UniqueFactorizationMonoid.normalizedFactors (∏ Q ∈ U, Q.1.asIdeal ^ (f Q.1 Q.2)) =
              ∑ Q ∈ U, f Q.1 Q.2 • {Q.1.asIdeal} := by
            intro U
            induction U using Finset.induction_on with
            | empty =>
              rw [Finset.prod_empty, Finset.sum_empty, UniqueFactorizationMonoid.normalizedFactors_one]
            | insert Q U hQU ih =>
              rw [Finset.prod_insert hQU, Finset.sum_insert hQU,
                UniqueFactorizationMonoid.normalizedFactors_mul
                  (pow_ne_zero _ Q.1.ne_bot)
                  (Finset.prod_ne_zero_iff.mpr fun R _ => pow_ne_zero _ R.1.ne_bot),
                ih, UniqueFactorizationMonoid.normalizedFactors_pow,
                UniqueFactorizationMonoid.normalizedFactors_irreducible
                  (Ideal.prime_of_isPrime Q.1.ne_bot Q.1.isPrime).irreducible,
                normalize_eq]
          exact hind T.attach
        rw [hprod_nf, Multiset.count_sum']
        rw [Finset.sum_eq_single ⟨P, hP⟩]
        · simp
        · intro Q _ hQne
          have hneI : Q.1.asIdeal ≠ P.asIdeal := fun h => hQne (Subtype.ext (HeightOneSpectrum.ext h))
          simp [hneI.symm]
        · intro hnot; exact absurd (Finset.mem_attach T ⟨P, hP⟩) hnot
      rw [hcalc f₁, hcalc f₂] at hcount
      exact hcount
    have hterm_eq : ∀ f : ∀ P ∈ T, ℕ,
        ∏ P ∈ T.attach, ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) ^ (f P.1 P.2) =
        (Ideal.absNorm ((g f : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
      intro f
      simp only [g, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
      rw [finset_prod_rpow _ _ _ (fun P _ => by positivity)]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [← Real.rpow_natCast (Ideal.absNorm P.1.asIdeal : ℝ) (f P.1 P.2),
        ← Real.rpow_natCast ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) (f P.1 P.2),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    calc
      ∑ f ∈ T.pi (fun _ => Finset.range (E + 1)),
          ∏ P ∈ T.attach, ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) ^ (f P.1 P.2)
          = ∑ f ∈ T.pi (fun _ => Finset.range (E + 1)),
              (Ideal.absNorm ((g f : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
            refine Finset.sum_congr rfl fun f _ => hterm_eq f
      _ = ∑ I ∈ (T.pi (fun _ => Finset.range (E + 1))).image g,
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
            rw [Finset.sum_image (fun a ha b hb h => hginj ha hb h)]
      _ ≤ ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) :=
            hsumm.sum_le_tsum _ (fun _ _ => by positivity)
  have htend : Tendsto (fun E : ℕ =>
      ∏ P ∈ T, ∑ e ∈ Finset.range (E + 1), ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ e)
      atTop (𝓝 (∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹)) := by
    refine tendsto_finset_prod_real T _ _ fun P hP => ?_
    have hgeom := hasSum_geometric_of_lt_one (by positivity) (hr_lt1 P hP)
    exact hgeom.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto htend (Eventually.of_forall hpart)

private lemma zeta_partial_le_finite_prod {K : Type*} [Field K] [NumberField K]
    {s : ℝ} (hs1 : 1 < s) (N : ℕ) :
    let T := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) N).preimage
      HeightOneSpectrum.asIdeal_injective.injOn |>.toFinset
    ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) N).toFinset,
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
      ∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ := by
  classical
  intro T
  have hr_lt1 : ∀ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) < 1 := by
    intro P _
    have h2 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two (absNorm_primeIdeal_ge_two P))
    exact Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
  have hle_part :
      ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) N).toFinset,
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
      ∏ P ∈ T, ∑ e ∈ Finset.range (N + 1), ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ e := by
    rw [Finset.prod_sum]
    let g : (∀ P ∈ T, ℕ) → (Ideal (𝓞 K))⁰ := fun f =>
      ⟨∏ P ∈ T.attach, P.1.asIdeal ^ (f P.1 P.2), by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        refine Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ P.1.ne_bot⟩
    have hsurj : ∀ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) N).toFinset,
        ∃ f ∈ T.pi (fun _ => Finset.range (N + 1)), g f = I := by
      intro I hI
      have hIN : Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N := (Set.Finite.mem_toFinset _).mp hI
      have hIne : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
      let nf := UniqueFactorizationMonoid.normalizedFactors (I : Ideal (𝓞 K))
      have hnf_prod : nf.prod = (I : Ideal (𝓞 K)) :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne)
      let f : ∀ P ∈ T, ℕ := fun P _ => Multiset.count P.asIdeal nf
      refine ⟨f, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro P hP
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have hrep : Multiset.replicate (f P hP) P.asIdeal ≤ nf := by
          rw [Multiset.le_iff_count]
          intro J
          rw [Multiset.count_replicate]
          split_ifs with hJ
          · subst hJ; exact le_rfl
          · exact Nat.zero_le _
        have hdvd_pow : P.asIdeal ^ (f P hP) ∣ (I : Ideal (𝓞 K)) := by
          rw [← Multiset.prod_replicate, ← hnf_prod]
          exact Multiset.prod_dvd_prod_of_le hrep
        have hnorm_dvd : (Ideal.absNorm P.asIdeal) ^ (f P hP) ∣ Ideal.absNorm (I : Ideal (𝓞 K)) := by
          rw [← map_pow]
          exact map_dvd Ideal.absNorm hdvd_pow
        have hpow_le : (Ideal.absNorm P.asIdeal) ^ (f P hP) ≤ N :=
          le_trans (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hnorm_dvd) hIN
        have h2pow : 2 ^ (f P hP) ≤ (Ideal.absNorm P.asIdeal) ^ (f P hP) :=
          Nat.pow_le_pow_left (absNorm_primeIdeal_ge_two P) _
        have hlt2 : f P hP < 2 ^ (f P hP) := Nat.lt_two_pow_self
        omega
      · apply Subtype.ext
        change ∏ P ∈ T.attach, P.1.asIdeal ^ (f P.1 P.2) = (I : Ideal (𝓞 K))
        rw [← hnf_prod]
        have hms_eq : (∑ P ∈ T.attach, Multiset.replicate (f P.1 P.2) P.1.asIdeal) = nf := by
          ext J
          rw [Multiset.count_sum']
          by_cases hJ : J ∈ nf
          · have hJprime : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J hJ
            have hJisPrime : J.IsPrime := Ideal.isPrime_of_prime hJprime
            have hJne : J ≠ ⊥ := hJprime.ne_zero
            let P : PrimeIdeal K := ⟨J, hJisPrime, hJne⟩
            have hdvdJ : J ∣ (I : Ideal (𝓞 K)) := by
              rw [← hnf_prod]
              exact Multiset.dvd_prod hJ
            have hPT : P ∈ T := (Set.Finite.mem_toFinset _).mpr
              (le_trans (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hdvdJ)) hIN)
            rw [Finset.sum_eq_single ⟨P, hPT⟩]
            · simp [f, P]
            · intro Q _ hQne
              have hneI : Q.1.asIdeal ≠ J := fun h => hQne (Subtype.ext (HeightOneSpectrum.ext h))
              rw [Multiset.count_replicate, if_neg hneI]
            · intro hnot; exact absurd (Finset.mem_attach T ⟨P, hPT⟩) hnot
          · rw [Multiset.count_eq_zero.mpr hJ]
            refine Finset.sum_eq_zero fun Q _ => ?_
            rw [Multiset.count_replicate]
            split_ifs with hQ
            · subst hQ; exact Multiset.count_eq_zero.mpr hJ
            · rfl
        rw [← hms_eq, Multiset.prod_sum]
        refine Finset.prod_congr rfl fun P _ => (Multiset.prod_replicate _ _).symm
    have hterm_eq : ∀ f : ∀ P ∈ T, ℕ,
        ∏ P ∈ T.attach, ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) ^ (f P.1 P.2) =
        (Ideal.absNorm ((g f : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
      intro f
      simp only [g, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
      rw [finset_prod_rpow _ _ _ (fun P _ => by positivity)]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [← Real.rpow_natCast (Ideal.absNorm P.1.asIdeal : ℝ) (f P.1 P.2),
        ← Real.rpow_natCast ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) (f P.1 P.2),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    calc
      ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) N).toFinset,
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)
          ≤ ∑ I ∈ (T.pi (fun _ => Finset.range (N + 1))).image g,
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro I hI
            obtain ⟨f, hf, rfl⟩ := hsurj I hI
            exact Finset.mem_image_of_mem g hf
      _ ≤ ∑ f ∈ T.pi (fun _ => Finset.range (N + 1)),
              (Ideal.absNorm ((g f : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ^ (-s) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ f ∈ T.pi (fun _ => Finset.range (N + 1)),
              ∏ P ∈ T.attach, ((Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) ^ (f P.1 P.2) := by
            refine Finset.sum_congr rfl fun f _ => (hterm_eq f).symm
  refine le_trans hle_part ?_
  have hprod_step : ∀ (U : Finset (PrimeIdeal K)),
      (∀ P ∈ U, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) < 1) →
      ∏ P ∈ U, ∑ e ∈ Finset.range (N + 1), ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ e ≤
      ∏ P ∈ U, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert P U hPU ih =>
      intro hlt
      rw [Finset.prod_insert hPU, Finset.prod_insert hPU]
      have hP := hlt P (Finset.mem_insert_self P U)
      have hgeom := summable_geometric_of_lt_one (by positivity) hP
      have h1 : ∑ e ∈ Finset.range (N + 1), ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ e ≤
          (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ := by
        calc
          ∑ e ∈ Finset.range (N + 1), ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ e
              ≤ ∑' e : ℕ, ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ e :=
                hgeom.sum_le_tsum _ (fun _ _ => by positivity)
          _ = (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ :=
                tsum_geometric_of_lt_one (by positivity) hP
      have h2 := ih (fun Q hQ => hlt Q (Finset.mem_insert_of_mem hQ))
      refine mul_le_mul h1 h2
        (Finset.prod_nonneg fun Q _ => Finset.sum_nonneg fun _ _ => by positivity)
        (inv_nonneg.mpr (by linarith))
  exact hprod_step T hr_lt1

private lemma neg_log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ≤ -Real.log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos h1
  linarith

private lemma neg_log_one_sub_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1 : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [h1.ne']
    ring
  rw [hdiv] at hlog
  have hbound : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith
  linarith

theorem primeSum_upper_bound (K : Type*) [Field K] [NumberField K] :
    ∃ A₂ : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      Summable (fun P : PrimeIdeal K => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ∧
      ∑' P : PrimeIdeal K, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ Real.log (1 / (s - 1)) + A₂ := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hzeta⟩ := dedekindZeta_bounds K
  refine ⟨Real.log C₂, fun s hs1 hs2 => ?_⟩
  obtain ⟨hsumm, _, hup⟩ := hzeta s hs1 hs2
  have hfin : ∀ T : Finset (PrimeIdeal K),
      ∑ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ Real.log (1 / (s - 1)) + Real.log C₂ := by
    intro T
    have hprod_le := finite_prod_le_zeta hs1 hsumm T
    have hprod_pos : 0 < ∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ := by
      refine Finset.prod_pos fun P _ => inv_pos.mpr ?_
      have h2 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two (absNorm_primeIdeal_ge_two P))
      have hlt : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
      linarith
    have hzeta_pos : 0 < C₂ / (s - 1) := div_pos hC₂ (by linarith)
    have hlog_le : Real.log (∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹) ≤
        Real.log (C₂ / (s - 1)) :=
      Real.log_le_log hprod_pos (le_trans hprod_le hup)
    rw [Real.log_prod (fun P _ => by
      have h2 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two (absNorm_primeIdeal_ge_two P))
      have hlt : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
      exact (inv_pos.mpr (by linarith)).ne')] at hlog_le
    have hsum_le_log : ∑ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤
        ∑ P ∈ T, Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [Real.log_inv]
      have h2 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two (absNorm_primeIdeal_ge_two P))
      exact neg_log_one_sub_ge (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith))
    have hlog_rhs : Real.log (C₂ / (s - 1)) = Real.log (1 / (s - 1)) + Real.log C₂ := by
      rw [Real.log_div hC₂.ne' (by linarith), Real.log_div one_ne_zero (by linarith), Real.log_one]
      ring
    linarith
  have hP_summ : Summable (fun P : PrimeIdeal K => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  exact ⟨hP_summ, hP_summ.tsum_le_of_sum_le hfin⟩

private lemma primeIdeal_norm_prime_pow {K : Type*} [Field K] [NumberField K]
    (P : PrimeIdeal K) :
    ∃ (p f : ℕ), Nat.Prime p ∧ 1 ≤ f ∧ Ideal.absNorm P.asIdeal = p ^ f ∧
      (p : 𝓞 K) ∈ P.asIdeal := by
  classical
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  letI : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  haveI : Finite (𝓞 K ⧸ P.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff P.asIdeal).mp
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)
  letI : Fintype (𝓞 K ⧸ P.asIdeal) := Fintype.ofFinite _
  obtain ⟨p, hchar⟩ := CharP.exists (𝓞 K ⧸ P.asIdeal)
  haveI : CharP (𝓞 K ⧸ P.asIdeal) p := hchar
  have hp : Nat.Prime p := by
    rcases CharP.char_is_prime_or_zero (𝓞 K ⧸ P.asIdeal) p with hpr | h0
    · exact hpr
    · exfalso
      subst h0
      haveI : CharZero (𝓞 K ⧸ P.asIdeal) := CharP.charP_to_charZero _
      exact not_finite (𝓞 K ⧸ P.asIdeal)
  obtain ⟨n, hcard⟩ := FiniteField.card (𝓞 K ⧸ P.asIdeal) p
  refine ⟨p, n.val, hp, n.pos, ?_, ?_⟩
  · rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
    change Nat.card (𝓞 K ⧸ P.asIdeal) = p ^ n.val
    rw [Nat.card_eq_fintype_card, hcard.2]
  · have hzeroQ : ((p : 𝓞 K) : 𝓞 K ⧸ P.asIdeal) = 0 := by
      simpa using (CharP.cast_eq_zero (𝓞 K ⧸ P.asIdeal) p)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzeroQ

private lemma card_primeIdeals_above_le {K : Type*} [Field K] [NumberField K] (p : ℕ)
    (hp : Nat.Prime p) :
    ∃ (T : Finset (PrimeIdeal K)),
      (∀ P : PrimeIdeal K, (p : 𝓞 K) ∈ P.asIdeal → P ∈ T) ∧
      T.card ≤ Module.finrank ℚ K := by
  classical
  let d := Module.finrank ℚ K
  have hpnorm : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ d := by
    rw [Ideal.absNorm_span_singleton]
    have hnorm : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ d := by
      have h1 : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
      rw [h1, Algebra.norm_algebraMap]
      congr 1
      exact NumberField.RingOfIntegers.rank K
    rw [hnorm]
    simp [Int.natAbs_pow]
  have hfin : Set.Finite {P : PrimeIdeal K | (p : 𝓞 K) ∈ P.asIdeal} := by
    refine ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) (p ^ d)).preimage
      HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
    intro P hP
    have hdvd : P.asIdeal ∣ Ideal.span {(p : 𝓞 K)} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hP))
    have hndvd : Ideal.absNorm P.asIdeal ∣ p ^ d := by
      rw [← hpnorm]
      exact map_dvd Ideal.absNorm hdvd
    exact Nat.le_of_dvd (pow_pos hp.pos d) hndvd
  refine ⟨hfin.toFinset, fun P hP => hfin.mem_toFinset.mpr hP, ?_⟩
  have hprod_dvd : (∏ P ∈ hfin.toFinset, P.asIdeal) ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ fun P hP => ?_
    · intro P₁ _ P₂ _ hne
      haveI : P₁.asIdeal.IsMaximal := P₁.isMaximal
      haveI : P₂.asIdeal.IsMaximal := P₂.isMaximal
      exact Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne P₁.isMaximal P₂.isMaximal fun h => hne (HeightOneSpectrum.ext h))
    · exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hfin.mem_toFinset.mp hP)))
  have hnorm_prod : (∏ P ∈ hfin.toFinset, Ideal.absNorm P.asIdeal) ∣ p ^ d := by
    rw [← map_prod, ← hpnorm]
    exact map_dvd Ideal.absNorm hprod_dvd
  have hle_prod : p ^ hfin.toFinset.card ≤ ∏ P ∈ hfin.toFinset, Ideal.absNorm P.asIdeal := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun P hP => ?_
    have hdvd : Ideal.absNorm P.asIdeal ∣ p ^ d := by
      have h1 : P.asIdeal ∣ Ideal.span {(p : 𝓞 K)} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hfin.mem_toFinset.mp hP)))
      rw [← hpnorm]
      exact map_dvd Ideal.absNorm h1
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      exact absurd hk (by have := absNorm_primeIdeal_ge_two P; omega)
    rw [hk]
    exact Nat.le_self_pow hk_ne p
  have hle_pd : p ^ hfin.toFinset.card ≤ p ^ d :=
    le_trans hle_prod (Nat.le_of_dvd (pow_pos hp.pos d) hnorm_prod)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pd

private lemma primeSum_sq_bounded (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℝ, ∀ T : Finset (PrimeIdeal K),
      ∑ P ∈ T, ((Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2 ≤ B := by
  classical
  obtain ⟨_, _, _, _, hzeta⟩ := dedekindZeta_bounds K
  obtain ⟨hsumm2, _, _⟩ := hzeta 2 (by norm_num) le_rfl
  refine ⟨∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-2 : ℝ), fun T => ?_⟩
  let g : PrimeIdeal K → (Ideal (𝓞 K))⁰ := fun P =>
    ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have hginj : Function.Injective g := fun a b h => HeightOneSpectrum.ext (congrArg Subtype.val h)
  calc
    ∑ P ∈ T, ((Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2
        = ∑ P ∈ T, (Ideal.absNorm (g P : Ideal (𝓞 K)) : ℝ) ^ (-2 : ℝ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          change ((Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2 = (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ)
          rw [← Real.rpow_natCast ((Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)) 2,
            ← Real.rpow_mul (by positivity)]
          norm_num
    _ = ∑ I ∈ T.image g, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-2 : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h => hginj h)]
    _ ≤ ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-2 : ℝ) :=
          hsumm2.sum_le_tsum _ (fun _ _ => by positivity)

private lemma primeSum_non_degOne_bounded (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    ∃ B : ℝ, ∀ (s : ℝ), 1 < s → s ≤ 2 → ∀ T : Finset (PrimeIdeal K),
      (∀ P ∈ T, ¬ (M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal))) →
      ∑ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ B := by
  classical
  let d := Module.finrank ℚ K
  have hsmall_fin := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) M).preimage
    HeightOneSpectrum.asIdeal_injective.injOn
  have hsq_summ : Summable (fun p : ℕ => (p : ℝ) ^ (-2 : ℝ)) := by
    simpa using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  refine ⟨(hsmall_fin.toFinset.card : ℝ) + (d : ℝ) * ∑' p : ℕ, (p : ℝ) ^ (-2 : ℝ),
    fun s hs1 _ T hT => ?_⟩
  let Tsmall := T.filter (fun P => Ideal.absNorm P.asIdeal ≤ M)
  let Thigh := T.filter (fun P => ¬ Ideal.absNorm P.asIdeal ≤ M)
  have hsplit : ∑ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
      ∑ P ∈ Tsmall, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) +
      ∑ P ∈ Thigh, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun P => Ideal.absNorm P.asIdeal ≤ M)]
  rw [hsplit]
  have h1 : ∑ P ∈ Tsmall, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ (hsmall_fin.toFinset.card : ℝ) := by
    calc
      ∑ P ∈ Tsmall, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
          ≤ ∑ _P ∈ Tsmall, (1 : ℝ) := by
            refine Finset.sum_le_sum fun P _ => ?_
            have h2 : (1 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
              exact_mod_cast le_trans (by decide : 1 ≤ 2) (absNorm_primeIdeal_ge_two P)
            exact Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith)
      _ = (Tsmall.card : ℝ) := by simp
      _ ≤ (hsmall_fin.toFinset.card : ℝ) := by
            have hle : Tsmall.card ≤ hsmall_fin.toFinset.card :=
              Finset.card_le_card fun P hP =>
                hsmall_fin.mem_toFinset.mpr (Finset.mem_filter.mp hP).2
            exact_mod_cast hle
  have h2 : ∑ P ∈ Thigh, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤
      (d : ℝ) * ∑' p : ℕ, (p : ℝ) ^ (-2 : ℝ) := by
    let pOf : PrimeIdeal K → ℕ := fun P => (primeIdeal_norm_prime_pow P).choose
    have hpOf_spec : ∀ P : PrimeIdeal K,
        ∃ f : ℕ, Nat.Prime (pOf P) ∧ 1 ≤ f ∧ Ideal.absNorm P.asIdeal = (pOf P) ^ f ∧
          ((pOf P : ℕ) : 𝓞 K) ∈ P.asIdeal :=
      fun P => (primeIdeal_norm_prime_pow P).choose_spec
    rw [← Finset.sum_fiberwise_of_maps_to (g := pOf) (t := Thigh.image pOf)
      (fun P hP => Finset.mem_image_of_mem pOf hP)]
    calc
      ∑ p ∈ Thigh.image pOf, ∑ P ∈ Thigh.filter (fun P => pOf P = p),
          (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
          ≤ ∑ p ∈ Thigh.image pOf, (d : ℝ) * (p : ℝ) ^ (-2 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨P₀, _, rfl⟩ := Finset.mem_image.mp hp
            have hpr : Nat.Prime (pOf P₀) := (hpOf_spec P₀).choose_spec.1
            obtain ⟨Tabove, hTabove_mem, hTabove_card⟩ := card_primeIdeals_above_le (K := K) (pOf P₀) hpr
            have hterm : ∀ P ∈ Thigh.filter (fun P => pOf P = pOf P₀),
                (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ (pOf P₀ : ℝ) ^ (-2 : ℝ) := by
              intro P hP
              have hPT : P ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
              have hPgt : M < Ideal.absNorm P.asIdeal :=
                Nat.lt_of_not_le (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
              have hPnp : ¬ Nat.Prime (Ideal.absNorm P.asIdeal) := fun h => hT P hPT ⟨hPgt, h⟩
              have hpEq : pOf P = pOf P₀ := (Finset.mem_filter.mp hP).2
              obtain ⟨f, hprP, hf1, hnormP, _⟩ := hpOf_spec P
              have hf2 : 2 ≤ f := by
                by_contra hlt
                have hf1' : f = 1 := by omega
                rw [hf1', pow_one] at hnormP
                exact hPnp (hnormP ▸ hprP)
              have hsq_le : (pOf P₀ : ℝ) ^ (2 : ℕ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
                rw [hnormP, hpEq]
                exact_mod_cast Nat.pow_le_pow_right hpr.pos hf2
              have hposP : (0 : ℝ) < (pOf P₀ : ℝ) ^ (2 : ℕ) :=
                pow_pos (Nat.cast_pos.mpr hpr.pos) 2
              calc
                (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
                    ≤ ((pOf P₀ : ℝ) ^ (2 : ℕ)) ^ (-s) := rpow_neg_le_of_le hposP hsq_le (by linarith)
                _ ≤ ((pOf P₀ : ℝ) ^ (2 : ℕ)) ^ (-1 : ℝ) := by
                    refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
                    exact_mod_cast (by have := hpr.two_le; nlinarith : 1 ≤ (pOf P₀) ^ 2)
                _ = (pOf P₀ : ℝ) ^ (-2 : ℝ) := by
                    rw [← Real.rpow_natCast (pOf P₀ : ℝ) 2, ← Real.rpow_mul (by positivity)]
                    norm_num
            calc
              ∑ P ∈ Thigh.filter (fun P => pOf P = pOf P₀), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
                  ≤ ∑ _P ∈ Thigh.filter (fun P => pOf P = pOf P₀), (pOf P₀ : ℝ) ^ (-2 : ℝ) :=
                    Finset.sum_le_sum hterm
              _ = ((Thigh.filter (fun P => pOf P = pOf P₀)).card : ℝ) * (pOf P₀ : ℝ) ^ (-2 : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (d : ℝ) * (pOf P₀ : ℝ) ^ (-2 : ℝ) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    have hsub : (Thigh.filter (fun P => pOf P = pOf P₀)).card ≤ Tabove.card := by
                      refine Finset.card_le_card fun P hP => ?_
                      have hpEq : pOf P = pOf P₀ := (Finset.mem_filter.mp hP).2
                      have hmem := (hpOf_spec P).choose_spec.2.2.2
                      rw [hpEq] at hmem
                      exact hTabove_mem P hmem
                    exact_mod_cast le_trans hsub hTabove_card
      _ = (d : ℝ) * ∑ p ∈ Thigh.image pOf, (p : ℝ) ^ (-2 : ℝ) := by
            rw [Finset.mul_sum]
      _ ≤ (d : ℝ) * ∑' p : ℕ, (p : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left (hsq_summ.sum_le_tsum _ (fun _ _ => by positivity)) (Nat.cast_nonneg d)
  linarith

theorem degOnePrimeSum_lower_bound (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    ∃ A₁ : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      Real.log (1 / (s - 1)) - A₁ ≤
        ∑' P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal)},
          (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) := by
  classical
  obtain ⟨C₁, _, hC₁, _, hzeta⟩ := dedekindZeta_bounds K
  obtain ⟨_, hP_up⟩ := primeSum_upper_bound K
  obtain ⟨Bsq, hBsq⟩ := primeSum_sq_bounded K
  obtain ⟨Bnon, hBnon⟩ := primeSum_non_degOne_bounded K M
  refine ⟨-Real.log C₁ + 2 * Bsq + Bnon, fun s hs1 hs2 => ?_⟩
  obtain ⟨hsummI, hlowI, _⟩ := hzeta s hs1 hs2
  obtain ⟨hsummP, _⟩ := hP_up s hs1 hs2
  have hsummDeg : Summable (fun P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
      Nat.Prime (Ideal.absNorm P.asIdeal)} => (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) :=
    hsummP.comp_injective Subtype.val_injective
  have hN_bound : ∀ N : ℕ,
      ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) N).toFinset,
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
      Real.exp (∑' P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
          Nat.Prime (Ideal.absNorm P.asIdeal)}, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) +
          2 * Bsq + Bnon) := by
    intro N
    have hle := zeta_partial_le_finite_prod (K := K) hs1 N
    let T := ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) N).preimage
      HeightOneSpectrum.asIdeal_injective.injOn).toFinset
    have hprod_pos : 0 < ∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ := by
      refine Finset.prod_pos fun P _ => inv_pos.mpr ?_
      have h2 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two (absNorm_primeIdeal_ge_two P))
      have hlt : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
      linarith
    have hlog_le : Real.log (∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹) ≤
        ∑' P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
          Nat.Prime (Ideal.absNorm P.asIdeal)}, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) +
        2 * Bsq + Bnon := by
      rw [Real.log_prod (fun P _ => by
        have h2 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two (absNorm_primeIdeal_ge_two P))
        have hlt : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
        exact (inv_pos.mpr (by linarith)).ne')]
      have h1 : ∑ P ∈ T, Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ ≤
          ∑ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) +
          2 * ∑ P ∈ T, ((Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun P _ => ?_
        rw [Real.log_inv]
        have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
          exact_mod_cast absNorm_primeIdeal_ge_two P
        have hx_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 := by
          calc
            (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
                ≤ (2 : ℝ) ^ (-s) := rpow_neg_le_of_le (by norm_num) h2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by norm_num
        have hx_le_inv : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hsq_le : ((Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) ^ 2 ≤
            ((Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hx_le_inv 2
        have hlog_step := neg_log_one_sub_le_two (by positivity) hx_le
        linarith
      let Tdeg := T.filter (fun P => M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal))
      let Tother := T.filter (fun P => ¬ (M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal)))
      have hTsplit : ∑ P ∈ T, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
          ∑ P ∈ Tdeg, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) +
          ∑ P ∈ Tother, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
        (Finset.sum_filter_add_sum_filter_not T (fun P => M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal)) _).symm
      have hTdeg_le : ∑ P ∈ Tdeg, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤
          ∑' P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
            Nat.Prime (Ideal.absNorm P.asIdeal)}, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) := by
        let Tsub : Finset {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
            Nat.Prime (Ideal.absNorm P.asIdeal)} :=
          Tdeg.attach.image fun P : {P : PrimeIdeal K // P ∈ Tdeg} => ⟨P.1, (Finset.mem_filter.mp P.2).2⟩
        have hsum_eq : ∑ P ∈ Tdeg, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
            ∑ P ∈ Tsub, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) := by
          refine Finset.sum_bij (fun P hP => ⟨P, (Finset.mem_filter.mp hP).2⟩) ?_ ?_ ?_ ?_
          · intro P hP
            exact Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩
          · intro a _ b _ h; exact congrArg Subtype.val h
          · intro P hP
            obtain ⟨⟨Q, hQ⟩, _, rfl⟩ := Finset.mem_image.mp hP
            exact ⟨Q, hQ, rfl⟩
          · intro _ _; rfl
        rw [hsum_eq]
        exact hsummDeg.sum_le_tsum Tsub (fun _ _ => by positivity)
      have hTother_le : ∑ P ∈ Tother, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ Bnon :=
        hBnon s hs1 hs2 Tother (fun P hP => (Finset.mem_filter.mp hP).2)
      have hBsq_le := hBsq T
      linarith
    calc
      ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) N).toFinset,
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s)
          ≤ ∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹ := hle
      _ = Real.exp (Real.log (∏ P ∈ T, (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))⁻¹)) :=
          (Real.exp_log hprod_pos).symm
      _ ≤ Real.exp (∑' P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
            Nat.Prime (Ideal.absNorm P.asIdeal)}, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) +
            2 * Bsq + Bnon) := Real.exp_le_exp.mpr hlog_le
  have hzeta_le_exp : ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) ≤
      Real.exp (∑' P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
        Nat.Prime (Ideal.absNorm P.asIdeal)}, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) +
        2 * Bsq + Bnon) := by
    refine hsummI.tsum_le_of_sum_le fun F => ?_
    let N := F.sup (fun I => Ideal.absNorm (I : Ideal (𝓞 K)))
    have hsub : F ⊆ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) N).toFinset := by
      intro I hI
      rw [Set.Finite.mem_toFinset]
      exact Finset.le_sup (f := fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K))) hI
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (hN_bound N)
  have hpos_C1 : 0 < C₁ / (s - 1) := div_pos hC₁ (by linarith)
  have hlog_ineq : Real.log (C₁ / (s - 1)) ≤
      ∑' P : {P : PrimeIdeal K // M < Ideal.absNorm P.asIdeal ∧
        Nat.Prime (Ideal.absNorm P.asIdeal)}, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) +
      2 * Bsq + Bnon := by
    have := Real.log_le_log hpos_C1 (le_trans hlowI hzeta_le_exp)
    rwa [Real.log_exp] at this
  have hlog_eq : Real.log (C₁ / (s - 1)) = Real.log (1 / (s - 1)) + Real.log C₁ := by
    rw [Real.log_div hC₁.ne' (by linarith), Real.log_div one_ne_zero (by linarith), Real.log_one]
    ring
  linarith

theorem no_uniform_l_splitting
    (K₁ K₂ : Type*) [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    (l M : ℕ) (hl : 2 ≤ l)
    (hsplit : ∃ f : {P : PrimeIdeal K₁ // M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal)} →
        Fin l → PrimeIdeal K₂,
      (∀ P₁ P₂ j₁ j₂, f P₁ j₁ = f P₂ j₂ → P₁ = P₂ ∧ j₁ = j₂) ∧
      (∀ P j, Ideal.absNorm (f P j).asIdeal = Ideal.absNorm P.1.asIdeal)) :
    False := by
  classical
  obtain ⟨f, hfinj, hfnorm⟩ := hsplit
  obtain ⟨A₁, hA₁⟩ := degOnePrimeSum_lower_bound K₁ M
  obtain ⟨A₂, hA₂⟩ := primeSum_upper_bound K₂
  let B : ℝ := (l : ℝ) * A₁ + A₂ + 1
  let s : ℝ := 1 + Real.exp (- (max 1 B))
  have hs1 : 1 < s := by
    have : 0 < Real.exp (- (max 1 B)) := Real.exp_pos _
    linarith
  have hs2 : s ≤ 2 := by
    have : Real.exp (- (max 1 B)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_left 1 B])
    linarith
  have hlow := hA₁ s hs1 hs2
  obtain ⟨hsumm₂, hup⟩ := hA₂ s hs1 hs2
  have hpair_inj : Function.Injective (fun x :
      {P : PrimeIdeal K₁ // M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal)} × Fin l =>
      f x.1 x.2) := by
    rintro ⟨P₁, j₁⟩ ⟨P₂, j₂⟩ h
    obtain ⟨rfl, rfl⟩ := hfinj P₁ P₂ j₁ j₂ h
    rfl
  have hsumm_pair : Summable (fun x :
      {P : PrimeIdeal K₁ // M < Ideal.absNorm P.asIdeal ∧ Nat.Prime (Ideal.absNorm P.asIdeal)} × Fin l =>
      (Ideal.absNorm (f x.1 x.2).asIdeal : ℝ) ^ (-s)) :=
    hsumm₂.comp_injective hpair_inj
  have hle_sum :
      (l : ℝ) * ∑' P : {P : PrimeIdeal K₁ // M < Ideal.absNorm P.asIdeal ∧
          Nat.Prime (Ideal.absNorm P.asIdeal)}, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) ≤
      ∑' Q : PrimeIdeal K₂, (Ideal.absNorm Q.asIdeal : ℝ) ^ (-s) := by
    have hsumm₁ : Summable (fun P : {P : PrimeIdeal K₁ // M < Ideal.absNorm P.asIdeal ∧
        Nat.Prime (Ideal.absNorm P.asIdeal)} => (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) := by
      have hcomp := hsumm₂.comp_injective
        (i := fun P : {P : PrimeIdeal K₁ // M < Ideal.absNorm P.asIdeal ∧
            Nat.Prime (Ideal.absNorm P.asIdeal)} => f P ⟨0, by omega⟩)
        (fun P₁ P₂ h => (hfinj P₁ P₂ ⟨0, by omega⟩ ⟨0, by omega⟩ h).1)
      refine hcomp.congr fun P => ?_
      change (Ideal.absNorm (f P ⟨0, by omega⟩).asIdeal : ℝ) ^ (-s) = _
      rw [hfnorm P ⟨0, by omega⟩]
    have hfin_le : ∀ F : Finset {P : PrimeIdeal K₁ // M < Ideal.absNorm P.asIdeal ∧
        Nat.Prime (Ideal.absNorm P.asIdeal)},
        (l : ℝ) * ∑ P ∈ F, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) ≤
        ∑' Q : PrimeIdeal K₂, (Ideal.absNorm Q.asIdeal : ℝ) ^ (-s) := by
      intro F
      let S₂ : Finset (PrimeIdeal K₂) := (F ×ˢ (Finset.univ : Finset (Fin l))).image (fun x => f x.1 x.2)
      calc
        (l : ℝ) * ∑ P ∈ F, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)
            = ∑ P ∈ F, ∑ _j : Fin l, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun P _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ x ∈ F ×ˢ (Finset.univ : Finset (Fin l)),
              (Ideal.absNorm (f x.1 x.2).asIdeal : ℝ) ^ (-s) := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hfnorm P j]
        _ = ∑ Q ∈ S₂, (Ideal.absNorm Q.asIdeal : ℝ) ^ (-s) := by
              rw [Finset.sum_image (fun a _ b _ h => hpair_inj h)]
        _ ≤ ∑' Q : PrimeIdeal K₂, (Ideal.absNorm Q.asIdeal : ℝ) ^ (-s) :=
              hsumm₂.sum_le_tsum S₂ (fun _ _ => by positivity)
    rw [← tsum_mul_left]
    exact (hsumm₁.mul_left (l : ℝ)).tsum_le_of_sum_le fun F => by
      rw [← Finset.mul_sum]
      exact hfin_le F
  have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hcomb : (l : ℝ) * (Real.log (1 / (s - 1)) - A₁) ≤ Real.log (1 / (s - 1)) + A₂ :=
    le_trans (mul_le_mul_of_nonneg_left hlow (by positivity)) (le_trans hle_sum hup)
  have hlog_val : Real.log (1 / (s - 1)) = max 1 B := by
    have hs_sub : s - 1 = Real.exp (- (max 1 B)) := by simp [s]
    rw [hs_sub, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hlog_val] at hcomb
  have hmax_ge : B ≤ max 1 B := le_max_right 1 B
  have hmax_pos : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  nlinarith

end PrimeInputUniversality
