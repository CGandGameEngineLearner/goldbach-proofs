import Mathlib

/-!
Two-parameter (linearly constrained) sparse moments for cubics
=============================================================

Self-contained module (no imports besides `Mathlib`).  Root-level theorems, all of them
depending only on `propext`, `Classical.choice` and `Quot.sound`:

* `Conjectures.Goldbach.SparseTwoParamCubic` — `#{Σa = Σb, Σa³ = Σb³} ≤ C M^ε |A|³` for
  `A ⊆ [1,M]` (pairs of triples);
* `Conjectures.Goldbach.SparseTwoParamCubicEighth` — `#{Σa = Σb, Σa³ = Σb³} ≤ C M^ε |A|⁵`
  (pairs of quadruples);
* `Conjectures.Goldbach.SparseGeneralCubicTwoParamEighth` — for a cubic `P` with `0 < c₃` and
  `1 ≤ 3 c₃ + c₂`, `#{Σa = Σb, ΣP(a) = ΣP(b)} ≤ C M^ε |A|⁵`; obtained from the pure-cubic
  statement through the affine change of variables `y = 3 c₃ x + c₂`, under which the linear
  constraint is preserved and the `λ y` and `μ` terms cancel.
-/

namespace Conjectures.Goldbach.SparseTwoParamCubicAux

open Finset

open Filter
open scoped Topology

lemma log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.log x ^ k ≤ C * x ^ ε := by
  have h1 : Tendsto (fun y : ℝ => Real.log y ^ k / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log (x ^ ε) ^ k / x ^ ε) atTop (𝓝 0) :=
    h1.comp (tendsto_rpow_atTop hε)
  have h3 : Tendsto (fun x : ℝ => (ε ^ k)⁻¹ * (Real.log (x ^ ε) ^ k / x ^ ε)) atTop (𝓝 0) := by
    simpa using h2.const_mul ((ε ^ k)⁻¹)
  have h4 : Tendsto (fun x : ℝ => Real.log x ^ k / x ^ ε) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow]
    have hεk : (ε : ℝ) ^ k ≠ 0 := pow_ne_zero k hε.ne'
    have hxp : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx ε).ne'
    field_simp [hεk, hxp]
  have h5 : ∀ᶠ x : ℝ in atTop, Real.log x ^ k / x ^ ε ≤ 1 :=
    h4.eventually_le_const one_pos
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h5
  refine ⟨max 1 (Real.log (max X₀ 1) ^ k), by positivity, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  by_cases h : X₀ ≤ x
  · have hx1 := hX₀ x h
    have hpow : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
    have hthis := (div_le_one hpow).mp hx1
    calc Real.log x ^ k ≤ x ^ ε := hthis
      _ ≤ max 1 (Real.log (max X₀ 1) ^ k) * x ^ ε := by
          have hle : 1 ≤ max 1 (Real.log (max X₀ 1) ^ k) := le_max_left _ _
          nlinarith [hpow]
  · have hlt : x < X₀ := not_le.mp h
    have hlog : Real.log x ≤ Real.log (max X₀ 1) := by
      refine Real.log_le_log hxpos (le_trans (le_of_lt hlt) (le_max_left _ _))
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
    have hp : Real.log x ^ k ≤ Real.log (max X₀ 1) ^ k :=
      pow_le_pow_left₀ hlog0 hlog k
    have hC : Real.log (max X₀ 1) ^ k ≤ max 1 (Real.log (max X₀ 1) ^ k) := le_max_right _ _
    have hpow : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
    calc Real.log x ^ k ≤ Real.log (max X₀ 1) ^ k := hp
      _ ≤ max 1 (Real.log (max X₀ 1) ^ k) := hC
      _ ≤ max 1 (Real.log (max X₀ 1) ^ k) * x ^ ε := by
          have hle : 1 ≤ max 1 (Real.log (max X₀ 1) ^ k) := le_max_left _ _
          nlinarith [hpow]

lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hfs : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hgs : (0 : ℝ) ≤ ∏ i ∈ s, g i :=
      Finset.prod_nonneg (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hga : (0 : ℝ) ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha' ih' hfs hga

lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : (0 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow ha0 hs0,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

open Nat Finset in
theorem divisors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  let y : ℝ := 2 ^ (1 / (ε / 2))
  let K : ℕ := ⌈y⌉₊
  obtain ⟨C₀, hC₀, hlog⟩ := log_pow_le_rpow K hε₂
  let c₁ : ℝ := max C₀ 1
  have hc₁ : 0 < c₁ := by positivity
  let c₂ : ℝ := ((1 / Real.log 2 + 1) * 2) ^ K * 2 ^ (ε / 2)
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
  intro n hn
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let S : Finset ℕ := n.primeFactors
  let small : ℕ → Prop := fun p => (p : ℝ) ≤ y
  have hcast : (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  have hsplit : (∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ)) =
      (∏ p ∈ S.filter small, ((n.factorization p + 1 : ℕ) : ℝ)) *
      (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) :=
    (Finset.prod_filter_mul_prod_filter_not S small
      (fun p => ((n.factorization p + 1 : ℕ) : ℝ))).symm
  -- the small-prime part, bounded in ℕ and then cast
  have hfac_nat : ∀ p ∈ S.filter small,
      n.factorization p + 1 ≤ Nat.log 2 n + 1 := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn hdvd
    have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hprime.two_le _
    have hlogp : n.factorization p ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (h2.trans hle)
    exact Nat.add_le_add_right hlogp 1
  have hcards : (S.filter small).card ≤ K := by
    have hsub : S.filter small ⊆ Finset.Icc 1 K := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hple : (p : ℝ) ≤ y := (Finset.mem_filter.mp hp).2
      have hpK : p ≤ K := by
        have h1 : (p : ℝ) ≤ (K : ℝ) := hple.trans (Nat.le_ceil y)
        exact_mod_cast h1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hpS, hpK⟩
    calc (S.filter small).card ≤ (Finset.Icc 1 K).card := Finset.card_le_card hsub
      _ = K := by simp
  have hsmall_nat : (∏ p ∈ S.filter small, (n.factorization p + 1)) ≤
      (Nat.log 2 n + 1) ^ K := by
    calc (∏ p ∈ S.filter small, (n.factorization p + 1))
        ≤ ∏ _p ∈ S.filter small, (Nat.log 2 n + 1) := Finset.prod_le_prod hfac_nat
      _ = (Nat.log 2 n + 1) ^ (S.filter small).card := Finset.prod_const _
      _ ≤ (Nat.log 2 n + 1) ^ K :=
          pow_le_pow_right₀ (Nat.succ_le_succ (Nat.zero_le _)) hcards
  have hsmall : (∏ p ∈ S.filter small, ((n.factorization p + 1 : ℕ) : ℝ)) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K := by
    rw [← Nat.cast_prod]
    exact_mod_cast hsmall_nat
  -- the binary logarithm bounded by the real one
  have hBbound : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 + 1 := by
    have hpow : 2 ^ Nat.log 2 n ≤ n + 1 := Nat.pow_log_le_add_one 2 n
    have hlog1 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log ((n : ℝ) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast hpow
    rw [Real.log_pow] at hlog1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hk : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    have hcast1 : ((Nat.log 2 n + 1 : ℕ) : ℝ) = ((Nat.log 2 n : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  have hL0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLp : (Real.log ((n : ℝ) + 1) + 1) ^ K ≤ 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
    have hlog1 : Real.log ((n : ℝ) + 1) ^ K ≤ C₀ * ((n : ℝ) + 1) ^ (ε / 2) :=
      hlog ((n : ℝ) + 1) (by linarith)
    have hp1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (ε / 2) :=
      Real.one_le_rpow (by linarith) (le_of_lt hε₂)
    have hc1 : C₀ ≤ c₁ := le_max_left _ _
    have h1c : (1 : ℝ) ≤ c₁ := le_max_right _ _
    have h2K : (0 : ℝ) ≤ 2 ^ K := by positivity
    rcases le_or_gt (Real.log ((n : ℝ) + 1)) 1 with hL | hL
    · have hx : Real.log ((n : ℝ) + 1) + 1 ≤ 2 := by linarith
      calc (Real.log ((n : ℝ) + 1) + 1) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by positivity) hx K
        _ ≤ 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
            have hs1 : 2 ^ K * 1 ≤ 2 ^ K * c₁ := mul_le_mul_of_nonneg_left h1c h2K
            have hs2 : 2 ^ K * c₁ * 1 ≤ 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) :=
              mul_le_mul_of_nonneg_left hp1 (by positivity)
            linarith
    · have hx : Real.log ((n : ℝ) + 1) + 1 ≤ 2 * Real.log ((n : ℝ) + 1) := by linarith
      calc (Real.log ((n : ℝ) + 1) + 1) ^ K ≤ (2 * Real.log ((n : ℝ) + 1)) ^ K :=
            pow_le_pow_left₀ (by positivity) hx K
        _ = 2 ^ K * Real.log ((n : ℝ) + 1) ^ K := by rw [mul_pow]
        _ ≤ 2 ^ K * (C₀ * ((n : ℝ) + 1) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog1 h2K
        _ ≤ 2 ^ K * (c₁ * ((n : ℝ) + 1) ^ (ε / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ h2K
            exact mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by ring
  have hsmall' : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K ≤
      ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
    have hbase : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
        (1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1) := by
      have hpos : 0 ≤ 1 / Real.log 2 := by positivity
      have hs1 : Real.log ((n : ℝ) + 1) / Real.log 2 ≤
          (1 / Real.log 2) * (Real.log ((n : ℝ) + 1) + 1) := by
        have hstep : (1 / Real.log 2) * Real.log ((n : ℝ) + 1) ≤
            (1 / Real.log 2) * (Real.log ((n : ℝ) + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
        have heq : Real.log ((n : ℝ) + 1) / Real.log 2 =
            (1 / Real.log 2) * Real.log ((n : ℝ) + 1) := by ring
        linarith
      have hs2 : (1 : ℝ) ≤ (1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1) := by
        have hstep : 1 * 1 ≤ (1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
        linarith
      linarith [hBbound]
    calc ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K ≤
          ((1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1)) ^ K :=
          pow_le_pow_left₀ (by positivity) hbase K
      _ = (1 / Real.log 2 + 1) ^ K * (Real.log ((n : ℝ) + 1) + 1) ^ K := by rw [mul_pow]
      _ ≤ (1 / Real.log 2 + 1) ^ K * (2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hLp (by positivity)
      _ = ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
          rw [mul_pow]; ring
  -- the large-prime part
  have hfac : ∀ p ∈ S.filter (fun p => ¬ small p),
      ((n.factorization p + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpy : y < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) < (p : ℝ) ^ (ε / 2) := by
      have hy : y ^ (ε / 2) = 2 := by
        dsimp [y]
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity : (ε / 2) ≠ 0),
          Real.rpow_one]
      calc (2 : ℝ) = y ^ (ε / 2) := hy.symm
        _ < (p : ℝ) ^ (ε / 2) := Real.rpow_lt_rpow (by positivity) hpy (by positivity)
    have h1 : ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n.factorization p := by
      exact_mod_cast (Nat.lt_two_pow_self : n.factorization p < 2 ^ n.factorization p)
    have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ (ε / 2)) ^ n.factorization p :=
      pow_le_pow_left₀ (by positivity) hp2.le _
    have h3 : ((p : ℝ) ^ (ε / 2)) ^ n.factorization p =
        ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpS
        exact_mod_cast hpr.pos.le
      calc ((p : ℝ) ^ (ε / 2)) ^ n.factorization p
          = ((p : ℝ) ^ (ε / 2)) ^ ((n.factorization p : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast]
        _ = (p : ℝ) ^ ((ε / 2) * ((n.factorization p : ℕ) : ℝ)) :=
            (Real.rpow_mul hp0 _ _).symm
        _ = (p : ℝ) ^ (((n.factorization p : ℕ) : ℝ) * (ε / 2)) := by congr 1; ring
        _ = ((p : ℝ) ^ ((n.factorization p : ℕ) : ℝ)) ^ (ε / 2) := Real.rpow_mul hp0 _ _
        _ = ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := by rw [Real.rpow_natCast]
    linarith
  have hlarge : (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) ≤
      (n : ℝ) ^ (ε / 2) := by
    have hstep1 : (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) ≤
        ∏ p ∈ S.filter (fun p => ¬ small p), ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) :=
      real_prod_le_prod hfac
        (fun p hp => by exact_mod_cast Nat.zero_le (n.factorization p + 1))
        (fun p hp => by positivity)
    have hprod : (∏ p ∈ S.filter (fun p => ¬ small p),
        ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2)) =
        (∏ p ∈ S.filter (fun p => ¬ small p), (p : ℝ) ^ (n.factorization p)) ^ (ε / 2) :=
      real_prod_rpow _ _ _ (fun p hp => by positivity)
    have hnat : (∏ p ∈ S, p ^ (n.factorization p)) = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hnat_le : (∏ p ∈ S.filter (fun p => ¬ small p), p ^ (n.factorization p)) ≤ n := by
      calc (∏ p ∈ S.filter (fun p => ¬ small p), p ^ (n.factorization p))
          ≤ ∏ p ∈ S, p ^ (n.factorization p) :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
              (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
        _ = n := hnat
    have hle : (∏ p ∈ S.filter (fun p => ¬ small p), (p : ℝ) ^ (n.factorization p)) ≤ (n : ℝ) := by
      simp_rw [← Nat.cast_pow]
      rw [← Nat.cast_prod]
      exact_mod_cast hnat_le
    calc (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ ∏ p ∈ S.filter (fun p => ¬ small p), ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := hstep1
      _ = (∏ p ∈ S.filter (fun p => ¬ small p), (p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := hprod
      _ ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hle (le_of_lt hε₂)
  -- combine
  have hshift : ((n : ℝ) + 1) ^ (ε / 2) ≤ 2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    calc ((n : ℝ) + 1) ^ (ε / 2) ≤ (2 * (n : ℝ)) ^ (ε / 2) :=
          Real.rpow_le_rpow (by linarith) h2n (le_of_lt hε₂)
      _ = 2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := Real.mul_rpow (by positivity) (by positivity)
  have hfin : (n.divisors.card : ℝ) ≤ c₁ * c₂ * (n : ℝ) ^ ε := by
    calc (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) := hcast
      _ = (∏ p ∈ S.filter small, ((n.factorization p + 1 : ℕ) : ℝ)) *
          (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) := hsplit
      _ ≤ ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul (hsmall.trans hsmall') hlarge (by positivity) (by positivity)
      _ ≤ ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * (2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
          (n : ℝ) ^ (ε / 2) := by
          have hpos : (0 : ℝ) ≤ ((1 / Real.log 2 + 1) * 2) ^ K * c₁ := by positivity
          have hmul : ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) ≤
              ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * (2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hshift hpos
          have hrhs : (0 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by positivity
          exact mul_le_mul_of_nonneg_right hmul hrhs
      _ = c₁ * c₂ * (n : ℝ) ^ ε := by
          dsimp [c₂]
          have hrw : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
            rw [← Real.rpow_add hnR]
            congr 1
            ring
          calc ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * (2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
                (n : ℝ) ^ (ε / 2)
              = c₁ * (((1 / Real.log 2 + 1) * 2) ^ K * 2 ^ (ε / 2)) *
                ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
            _ = c₁ * (((1 / Real.log 2 + 1) * 2) ^ K * 2 ^ (ε / 2)) * (n : ℝ) ^ ε := by rw [hrw]
  exact hfin

/-! ### Sparse two-parameter sixth moment for the cubic curve (elementary).

For an arbitrary `A ⊆ [1,M]`, the number of six-tuples with equal linear sum and equal sum of
cubes is `≪ M^ε |A|^3`.  This is the cubic-curve case of the Cushman–Demeter–Wu theorem
(arXiv:2608.12316), proved here by the elementary triple divisor identity
`s³ − v = 3(x+y)(x+z)(y+z)`. -/

def linSum (u : (ℕ × ℕ) × ℕ) : ℕ := u.1.1 + u.1.2 + u.2

def cubeSum (u : (ℕ × ℕ) × ℕ) : ℤ := (u.1.1 : ℤ) ^ 3 + (u.1.2 : ℤ) ^ 3 + (u.2 : ℤ) ^ 3

lemma cube_identity (x y z : ℤ) :
    (x + y + z) ^ 3 - (x ^ 3 + y ^ 3 + z ^ 3) = 3 * ((x + y) * (x + z) * (y + z)) := by ring

/-- The triple divisor bound: for fixed linear sum `s` and sum of cubes `v`, the number of
triples in `A` is at most `τ(K)³` with `K = (s³ − v)/3`. -/
lemma card_triples_le (A : Finset ℕ) (hA : ∀ x ∈ A, 1 ≤ x) (s : ℕ) (v : ℤ) :
    (((A.product A).product A).filter (fun u => linSum u = s ∧ cubeSum u = v)).card ≤
      ((s ^ 3 - v.toNat) / 3).divisors.card ^ 3 := by
  classical
  set B := (A.product A).product A
  set K : ℕ := (s ^ 3 - v.toNat) / 3
  have hmain : (B.filter (fun u => linSum u = s ∧ cubeSum u = v)).card ≤
      ((K.divisors.product K.divisors).product K.divisors).card := by
    refine Finset.card_le_card_of_injOn
      (s := B.filter (fun u => linSum u = s ∧ cubeSum u = v))
      (t := (K.divisors.product K.divisors).product K.divisors)
      (fun u : (ℕ × ℕ) × ℕ => ((u.1.1 + u.1.2, u.1.1 + u.2), u.1.2 + u.2)) ?_ ?_
    · intro u hu
      have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      obtain ⟨hs, hv⟩ := hu'.2
      have hmem := Finset.mem_product.mp hu'.1
      have hmem1 := Finset.mem_product.mp hmem.1
      have hx1 : 1 ≤ u.1.1 := hA _ hmem1.1
      have hx2 : 1 ≤ u.1.2 := hA _ hmem1.2
      have hx3 : 1 ≤ u.2 := hA _ hmem.2
      have hid : (linSum u : ℤ) ^ 3 - cubeSum u =
          3 * (((u.1.1 + u.1.2 : ℕ) : ℤ) * ((u.1.1 + u.2 : ℕ) : ℤ) *
          ((u.1.2 + u.2 : ℕ) : ℤ)) := by
        have h1 := cube_identity (u.1.1 : ℤ) (u.1.2 : ℤ) (u.2 : ℤ)
        have h2 : ((u.1.1 : ℤ) + (u.1.2 : ℤ) + (u.2 : ℤ)) = (linSum u : ℤ) := by
          unfold linSum; push_cast <;> ring
        have h3 : ((u.1.1 : ℤ) ^ 3 + (u.1.2 : ℤ) ^ 3 + (u.2 : ℤ) ^ 3) = cubeSum u := rfl
        calc (linSum u : ℤ) ^ 3 - cubeSum u
            = ((u.1.1 : ℤ) + (u.1.2 : ℤ) + (u.2 : ℤ)) ^ 3 -
                ((u.1.1 : ℤ) ^ 3 + (u.1.2 : ℤ) ^ 3 + (u.2 : ℤ) ^ 3) := by rw [h2, h3]
          _ = 3 * ((u.1.1 : ℤ) + (u.1.2 : ℤ)) * ((u.1.1 : ℤ) + (u.2 : ℤ)) *
                ((u.1.2 : ℤ) + (u.2 : ℤ)) := by rw [h1]; ring
          _ = 3 * (((u.1.1 + u.1.2 : ℕ) : ℤ) * ((u.1.1 + u.2 : ℕ) : ℤ) *
                ((u.1.2 + u.2 : ℕ) : ℤ)) := by push_cast; ring
      have hsv : (linSum u : ℤ) = (s : ℤ) := by rw [hs]
      rw [hsv, hv] at hid
      have hprod : (((u.1.1 + u.1.2 : ℕ) : ℤ) * ((u.1.1 + u.2 : ℕ) : ℤ) *
          ((u.1.2 + u.2 : ℕ) : ℤ)) =
          (((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hprod] at hid
      have hvnn : 0 ≤ v := by
        rw [← hv]
        dsimp [cubeSum]
        positivity
      have hnn : (0 : ℤ) ≤ 3 * (((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ) : ℤ) := by
        positivity
      have hle : (v.toNat : ℤ) ≤ (s : ℤ) ^ 3 := by
        rw [Int.toNat_of_nonneg hvnn]
        linarith
      have hcast : ((s ^ 3 - v.toNat : ℕ) : ℤ) = (s : ℤ) ^ 3 - v := by
        rw [Nat.cast_sub (by exact_mod_cast hle), Int.toNat_of_nonneg hvnn]
        push_cast
        ring
      have hnat : s ^ 3 - v.toNat =
          3 * ((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2)) := by
        have h2 : ((s ^ 3 - v.toNat : ℕ) : ℤ) =
            ((3 * ((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ)) : ℤ) := by
          rw [hcast, hid]
        exact_mod_cast h2
      have hK : K = (u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) := by
        dsimp [K]
        rw [hnat]
        omega
      have hKpos : 0 < K := by
        rw [hK]
        have hx1' : 0 < u.1.1 := by omega
        have hx2' : 0 < u.1.2 := by omega
        have hx3' : 0 < u.2 := by omega
        positivity
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · have hd : (u.1.1 + u.1.2) ∣ K := ⟨(u.1.1 + u.2) * (u.1.2 + u.2), by rw [hK]; ring⟩
        exact Nat.mem_divisors.mpr ⟨hd, hKpos.ne'⟩
      · have hd : (u.1.1 + u.2) ∣ K := ⟨(u.1.1 + u.1.2) * (u.1.2 + u.2), by rw [hK]; ring⟩
        exact Nat.mem_divisors.mpr ⟨hd, hKpos.ne'⟩
      · have hd : (u.1.2 + u.2) ∣ K := ⟨(u.1.1 + u.1.2) * (u.1.1 + u.2), by rw [hK]; ring⟩
        exact Nat.mem_divisors.mpr ⟨hd, hKpos.ne'⟩
    · intro u₁ _ u₂ _ h
      have h1 : u₁.1.1 + u₁.1.2 = u₂.1.1 + u₂.1.2 := by
        have := (Prod.ext_iff.mp h).1
        exact (Prod.ext_iff.mp this).1
      have h2 : u₁.1.1 + u₁.2 = u₂.1.1 + u₂.2 := by
        have := (Prod.ext_iff.mp h).1
        exact (Prod.ext_iff.mp this).2
      have h3 : u₁.1.2 + u₁.2 = u₂.1.2 + u₂.2 := (Prod.ext_iff.mp h).2
      exact Prod.ext (Prod.ext (by omega) (by omega)) (by omega)
  calc (B.filter (fun u => linSum u = s ∧ cubeSum u = v)).card
      ≤ ((K.divisors.product K.divisors).product K.divisors).card := hmain
    _ = K.divisors.card ^ 3 := by
        have hc2 := Finset.card_product (K.divisors.product K.divisors) K.divisors
        have hc1 := Finset.card_product K.divisors K.divisors
        rw [show ((K.divisors.product K.divisors).product K.divisors).card =
            (K.divisors.product K.divisors).card * K.divisors.card from hc2,
          show (K.divisors.product K.divisors).card = K.divisors.card * K.divisors.card from hc1]
        ring

theorem sparse_two_param (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (((((A.product A).product A).product ((A.product A).product A)).filter
        (fun z => linSum z.1 = linSum z.2 ∧ cubeSum z.1 = cubeSum z.2)).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 9) (by linarith)
  set B := (A.product A).product A
  set cell : (ℕ × ℕ) × ℕ → ℕ × ℤ := fun u => (linSum u, cubeSum u)
  set T : ℕ × ℤ → ℕ := fun c => (B.filter (fun u => c = cell u)).card
  have hA1 : ∀ x ∈ A, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hA hx)).1
  -- the counting identity
  have hJ : ((((B.product B).filter
      (fun z => linSum z.1 = linSum z.2 ∧ cubeSum z.1 = cubeSum z.2)).card : ℕ)) =
      ∑ c ∈ B.image cell, T c * T c := by
    have h1 : ((B.product B).filter
        (fun z => linSum z.1 = linSum z.2 ∧ cubeSum z.1 = cubeSum z.2)).card =
        ∑ z ∈ B.product B, if cell z.1 = cell z.2 then 1 else 0 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : cell z.1 = cell z.2
      · have h' : linSum z.1 = linSum z.2 ∧ cubeSum z.1 = cubeSum z.2 :=
          ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        simp [h, h']
      · have h' : ¬ (linSum z.1 = linSum z.2 ∧ cubeSum z.1 = cubeSum z.2) := by
          intro hc
          apply h
          exact Prod.ext hc.1 hc.2
        simp [h, h']
    rw [h1]
    have hp := Finset.sum_product B B (fun z : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) =>
      if cell z.1 = cell z.2 then (1 : ℕ) else 0)
    rw [show (∑ z ∈ B.product B, if cell z.1 = cell z.2 then (1 : ℕ) else 0) =
        ∑ u ∈ B, ∑ u' ∈ B, if cell u = cell u' then (1 : ℕ) else 0 from hp]
    have h2 : ∀ u ∈ B, (∑ u' ∈ B, if cell u = cell u' then (1 : ℕ) else 0) = T (cell u) := by
      intro u _
      rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl h2]
    have hfw : (∑ u ∈ B, T (cell u)) = ∑ c ∈ B.image cell, T c * T c := by
      have hmem : ∀ u ∈ B, cell u ∈ B.image cell := fun u hu => Finset.mem_image_of_mem cell hu
      have h3 : (∑ u ∈ B, T (cell u)) = ∑ c ∈ B.image cell, ∑ u ∈ B with cell u = c, T (cell u) :=
        (Finset.sum_fiberwise_of_maps_to hmem (fun u => T (cell u))).symm
      rw [h3]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have h4 : ∀ u ∈ B.filter (fun u => cell u = c), T (cell u) = T c := by
        intro u hu
        rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl h4, Finset.sum_const]
      have hTeq : (B.filter (fun u => cell u = c)).card = T c := by
        dsimp [T]
        congr 1
        exact Finset.filter_congr (fun u _ => eq_comm)
      rw [hTeq, nsmul_eq_mul]
      simp
    exact hfw
  -- bound `T c` by the triple divisor bound
  have hT : ∀ c ∈ B.image cell, (T c : ℝ) ≤ C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
    have hmem := Finset.mem_product.mp hu
    have hmem1 := Finset.mem_product.mp hmem.1
    have hx1 := Finset.mem_Icc.mp (hA hmem1.1)
    have hx2 := Finset.mem_Icc.mp (hA hmem1.2)
    have hx3 := Finset.mem_Icc.mp (hA hmem.2)
    have h1 : T (cell u) ≤ ((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card ^ 3 := by
      have h2 : B.filter (fun u' => cell u = cell u') =
          B.filter (fun u' => linSum u' = linSum u ∧ cubeSum u' = cubeSum u) := by
        ext u'
        simp only [Finset.mem_filter]
        constructor
        · intro h
          refine ⟨h.1, ?_⟩
          have h3 := Prod.ext_iff.mp h.2
          exact ⟨h3.1.symm, h3.2.symm⟩
        · intro h
          refine ⟨h.1, ?_⟩
          exact Prod.ext h.2.1.symm h.2.2.symm
      dsimp [T]
      rw [h2]
      exact card_triples_le A hA1 (linSum u) (cubeSum u)
    have hs : linSum u ≤ 3 * M := by
      dsimp [linSum]
      omega
    have hK : ((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) ≤ (3 * M) ^ 3 := by
      have hdiv : (linSum u ^ 3 - (cubeSum u).toNat) / 3 ≤ linSum u ^ 3 := by omega
      calc (linSum u ^ 3 - (cubeSum u).toNat) / 3 ≤ linSum u ^ 3 := hdiv
        _ ≤ (3 * M) ^ 3 := Nat.pow_le_pow_left hs 3
    have hKpos : 0 < ((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) := by
      have hid : (linSum u : ℤ) ^ 3 - cubeSum u = 3 * (((u.1.1 + u.1.2 : ℕ) : ℤ) *
          ((u.1.1 + u.2 : ℕ) : ℤ) * ((u.1.2 + u.2 : ℕ) : ℤ)) := by
        have h1' := cube_identity (u.1.1 : ℤ) (u.1.2 : ℤ) (u.2 : ℤ)
        have h2' : ((u.1.1 : ℤ) + (u.1.2 : ℤ) + (u.2 : ℤ)) = (linSum u : ℤ) := by
          unfold linSum; push_cast <;> ring
        have h3' : ((u.1.1 : ℤ) ^ 3 + (u.1.2 : ℤ) ^ 3 + (u.2 : ℤ) ^ 3) = cubeSum u := rfl
        calc (linSum u : ℤ) ^ 3 - cubeSum u
            = ((u.1.1 : ℤ) + (u.1.2 : ℤ) + (u.2 : ℤ)) ^ 3 -
                ((u.1.1 : ℤ) ^ 3 + (u.1.2 : ℤ) ^ 3 + (u.2 : ℤ) ^ 3) := by rw [h2', h3']
          _ = 3 * ((u.1.1 : ℤ) + (u.1.2 : ℤ)) * ((u.1.1 : ℤ) + (u.2 : ℤ)) *
                ((u.1.2 : ℤ) + (u.2 : ℤ)) := by rw [h1']; ring
          _ = 3 * (((u.1.1 + u.1.2 : ℕ) : ℤ) * ((u.1.1 + u.2 : ℕ) : ℤ) *
                ((u.1.2 + u.2 : ℕ) : ℤ)) := by push_cast <;> ring
      have hprod : (((u.1.1 + u.1.2 : ℕ) : ℤ) * ((u.1.1 + u.2 : ℕ) : ℤ) *
          ((u.1.2 + u.2 : ℕ) : ℤ)) =
          (((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ) : ℤ) := by
        push_cast <;> ring
      rw [hprod] at hid
      have hvnn : 0 ≤ cubeSum u := by
        dsimp [cubeSum]; positivity
      have hnn : (0 : ℤ) ≤ 3 * (((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ) : ℤ) := by
        positivity
      have hle2 : ((cubeSum u).toNat : ℤ) ≤ (linSum u : ℤ) ^ 3 := by
        rw [Int.toNat_of_nonneg hvnn]
        linarith
      have hcast : (((linSum u ^ 3 - (cubeSum u).toNat : ℕ)) : ℤ) = (linSum u : ℤ) ^ 3 - cubeSum u := by
        rw [Nat.cast_sub (by exact_mod_cast hle2), Int.toNat_of_nonneg hvnn]
        push_cast <;> ring
      have hnat : linSum u ^ 3 - (cubeSum u).toNat =
          3 * ((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2)) := by
        have h2 : (((linSum u ^ 3 - (cubeSum u).toNat : ℕ)) : ℤ) =
            ((3 * ((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ)) : ℤ) := by
          rw [hcast, hid]
        exact_mod_cast h2
      have hKeq : (linSum u ^ 3 - (cubeSum u).toNat) / 3 =
          (u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) := by
        rw [hnat]
        omega
      have hpos : 0 < (u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) := by
        have hx1' : 0 < u.1.1 := by omega
        have hx2' : 0 < u.1.2 := by omega
        have hx3' : 0 < u.2 := by omega
        positivity
      rw [hKeq]
      exact hpos
    have hτ : (((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ≤
        C₀ * (((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) : ℝ) ^ (ε / 9) :=
      hC₀ _ hKpos
    have hrpow : (((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) : ℝ) ^ (ε / 9) ≤
        ((3 * M : ℕ) : ℝ) ^ (ε / 3) := by
      have h1 : (((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) : ℝ) ≤ (((3 * M) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hK
      have h2 : (((3 * M) ^ 3 : ℕ) : ℝ) = ((3 * M : ℕ) : ℝ) ^ 3 := by push_cast <;> ring
      rw [h2] at h1
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ ε / 9)
      have h4 : (((3 * M : ℕ) : ℝ) ^ 3) ^ (ε / 9) = ((3 * M : ℕ) : ℝ) ^ (ε / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      rw [h4] at h3
      exact h3
    have hτ3 : ((((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ^ 3) ≤
        C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε := by
      have h9 : (((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ≤
          C₀ * ((3 * M : ℕ) : ℝ) ^ (ε / 3) := by nlinarith [hC₀pos]
      have h11 : ((((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ^ 3) ≤
          (C₀ * ((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) h9 3
        exact this
      have h12 : (C₀ * ((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 =
          C₀ ^ 3 * (((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 := by ring
      have h13 : (((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 = ((3 * M : ℕ) : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      rw [h13] at h12
      linarith
    have h14 : (T (cell u) : ℝ) ≤
        ((((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ)) ^ 3 := by
      exact_mod_cast h1
    linarith
  -- the sum of squares
  have hsumT : (∑ c ∈ B.image cell, (T c : ℝ) * (T c : ℝ)) ≤
      (C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε) * (B.card : ℝ) := by
    have h1 : ∀ c ∈ B.image cell, (T c : ℝ) * (T c : ℝ) ≤
        (C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε) * (T c : ℝ) := by
      intro c hc
      have h2 := hT c hc
      have h3 : 0 ≤ (T c : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h4 : (∑ c ∈ B.image cell, (T c : ℝ) * (T c : ℝ)) ≤
        ∑ c ∈ B.image cell, (C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε) * (T c : ℝ) :=
      Finset.sum_le_sum h1
    rw [← Finset.mul_sum] at h4
    have h5 : (∑ c ∈ B.image cell, (T c : ℝ)) = (B.card : ℝ) := by
      have hfw : (∑ u ∈ B, (1 : ℝ)) =
          ∑ c ∈ B.image cell, ((B.filter (fun u => cell u = c)).card : ℝ) := by
        have hmem : ∀ u ∈ B, cell u ∈ B.image cell := fun u hu => Finset.mem_image_of_mem cell hu
        have h6 : (∑ u ∈ B, (1 : ℝ)) = ∑ c ∈ B.image cell, ∑ u ∈ B with cell u = c, (1 : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to hmem (fun _ => (1 : ℝ))).symm
        rw [h6]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        simp
      calc (∑ c ∈ B.image cell, (T c : ℝ))
          = ∑ c ∈ B.image cell, ((B.filter (fun u => cell u = c)).card : ℝ) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            have hTeq : (B.filter (fun u => cell u = c)).card = T c := by
              dsimp [T]
              congr 1
              exact Finset.filter_congr (fun u _ => eq_comm)
            rw [hTeq]
        _ = ∑ u ∈ B, (1 : ℝ) := hfw.symm
        _ = (B.card : ℝ) := by simp
    rw [h5] at h4
    exact h4
  refine ⟨C₀ ^ 3 * 3 ^ ε, by positivity, ?_⟩
  have hBcard : (B.card : ℝ) = (A.card : ℝ) ^ 3 := by
    have h1 := Finset.card_product A A
    have h2 := Finset.card_product (A.product A) A
    calc (B.card : ℝ) = ((A.product A).card * A.card : ℕ) := by
          rw [show B.card = (A.product A).card * A.card from h2]
      _ = ((A.card * A.card) * A.card : ℕ) := by
          rw [show (A.product A).card = A.card * A.card from h1]
      _ = (A.card : ℝ) ^ 3 := by push_cast; ring
  have h3M : ((3 * M : ℕ) : ℝ) ^ ε ≤ 3 ^ ε * (M : ℝ) ^ ε := by
    have hpos : (0 : ℝ) ≤ 3 := by norm_num
    have hM : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have h1 : ((3 * M : ℕ) : ℝ) = (3 : ℝ) * (M : ℝ) := by push_cast; ring
    rw [h1, Real.mul_rpow hpos hM]
  rw [hJ]
  have hcast : ((∑ c ∈ B.image cell, T c * T c : ℕ) : ℝ) =
      ∑ c ∈ B.image cell, (T c : ℝ) * (T c : ℝ) := by
    simp only [Nat.cast_sum, Nat.cast_mul]
  rw [hcast]
  calc (∑ c ∈ B.image cell, (T c : ℝ) * (T c : ℝ))
      ≤ (C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε) * (B.card : ℝ) := hsumT
    _ = C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by rw [hBcard]
    _ ≤ (C₀ ^ 3 * 3 ^ ε) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        have hpos : 0 ≤ C₀ ^ 3 * (A.card : ℝ) ^ 3 := by positivity
        nlinarith

/-! ### Sparse two-parameter eighth moment (Lai–Wu, arXiv:2611.32210).

For an arbitrary `A ⊆ [1,M]`, the number of eight-tuples with equal linear sum and equal sum of
cubes is `≪ M^ε |A|⁵`.  This is the eighth-moment step of the discrete `L⁸` restriction bound on
the cubic curve; it follows from the triple divisor bound in the same way as the sixth moment. -/

def linSum4 (q : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := q.1.1.1 + q.1.1.2 + q.1.2 + q.2

def cubeSum4 (q : ((ℕ × ℕ) × ℕ) × ℕ) : ℤ :=
  (q.1.1.1 : ℤ) ^ 3 + (q.1.1.2 : ℤ) ^ 3 + (q.1.2 : ℤ) ^ 3 + (q.2 : ℤ) ^ 3

theorem sparse_two_param_eighth (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ((((((A.product A).product A).product A).product
          (((A.product A).product A).product A)).filter
        (fun z => linSum4 z.1 = linSum4 z.2 ∧ cubeSum4 z.1 = cubeSum4 z.2)).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 9) (by linarith)
  set B := (A.product A).product A
  set B4 := B.product A
  set cell : (ℕ × ℕ) × ℕ → ℕ × ℤ := fun u => (linSum u, cubeSum u)
  set T : ℕ × ℤ → ℕ := fun c => (B.filter (fun u => c = cell u)).card
  have hA1 : ∀ x ∈ A, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hA hx)).1
  set cond2 : ℕ × ℤ → ℕ × ℤ → ℕ → ℕ → Prop := fun c c' x y =>
    c.1 + x = c'.1 + y ∧ c.2 + (x : ℤ) ^ 3 = c'.2 + (y : ℤ) ^ 3
  set η : ℕ × ℤ → ℕ × ℤ → ℕ := fun c c' =>
    ((A.product A).filter (fun p => cond2 c c' p.1 p.2)).card
  -- uniform bound on `T`
  have hT : ∀ u ∈ B, (T (cell u) : ℝ) ≤ C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε := by
    intro u hu
    have hmem := Finset.mem_product.mp hu
    have hmem1 := Finset.mem_product.mp hmem.1
    have hx1 := Finset.mem_Icc.mp (hA hmem1.1)
    have hx2 := Finset.mem_Icc.mp (hA hmem1.2)
    have hx3 := Finset.mem_Icc.mp (hA hmem.2)
    have h1 : T (cell u) ≤ ((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card ^ 3 := by
      have h2 : B.filter (fun u' => cell u = cell u') =
          B.filter (fun u' => linSum u' = linSum u ∧ cubeSum u' = cubeSum u) := by
        ext u'
        simp only [Finset.mem_filter]
        constructor
        · intro h
          refine ⟨h.1, ?_⟩
          have h3 := Prod.ext_iff.mp h.2
          exact ⟨h3.1.symm, h3.2.symm⟩
        · intro h
          refine ⟨h.1, ?_⟩
          exact Prod.ext h.2.1.symm h.2.2.symm
      dsimp [T]
      rw [h2]
      exact card_triples_le A hA1 (linSum u) (cubeSum u)
    have hs : linSum u ≤ 3 * M := by
      dsimp [linSum]
      omega
    have hK : ((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) ≤ (3 * M) ^ 3 := by
      have hdiv : (linSum u ^ 3 - (cubeSum u).toNat) / 3 ≤ linSum u ^ 3 := by omega
      calc (linSum u ^ 3 - (cubeSum u).toNat) / 3 ≤ linSum u ^ 3 := hdiv
        _ ≤ (3 * M) ^ 3 := Nat.pow_le_pow_left hs 3
    have hKpos : 0 < ((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) := by
      have hid : (linSum u : ℤ) ^ 3 - cubeSum u = 3 * (((u.1.1 + u.1.2 : ℕ) : ℤ) *
          ((u.1.1 + u.2 : ℕ) : ℤ) * ((u.1.2 + u.2 : ℕ) : ℤ)) := by
        have h1' := cube_identity (u.1.1 : ℤ) (u.1.2 : ℤ) (u.2 : ℤ)
        have h2' : ((u.1.1 : ℤ) + (u.1.2 : ℤ) + (u.2 : ℤ)) = (linSum u : ℤ) := by
          unfold linSum; push_cast <;> ring
        have h3' : ((u.1.1 : ℤ) ^ 3 + (u.1.2 : ℤ) ^ 3 + (u.2 : ℤ) ^ 3) = cubeSum u := rfl
        calc (linSum u : ℤ) ^ 3 - cubeSum u
            = ((u.1.1 : ℤ) + (u.1.2 : ℤ) + (u.2 : ℤ)) ^ 3 -
                ((u.1.1 : ℤ) ^ 3 + (u.1.2 : ℤ) ^ 3 + (u.2 : ℤ) ^ 3) := by rw [h2', h3']
          _ = 3 * ((u.1.1 : ℤ) + (u.1.2 : ℤ)) * ((u.1.1 : ℤ) + (u.2 : ℤ)) *
                ((u.1.2 : ℤ) + (u.2 : ℤ)) := by rw [h1']; ring
          _ = 3 * (((u.1.1 + u.1.2 : ℕ) : ℤ) * ((u.1.1 + u.2 : ℕ) : ℤ) *
                ((u.1.2 + u.2 : ℕ) : ℤ)) := by push_cast <;> ring
      have hprod : (((u.1.1 + u.1.2 : ℕ) : ℤ) * ((u.1.1 + u.2 : ℕ) : ℤ) *
          ((u.1.2 + u.2 : ℕ) : ℤ)) =
          (((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ) : ℤ) := by
        push_cast <;> ring
      rw [hprod] at hid
      have hvnn : 0 ≤ cubeSum u := by
        dsimp [cubeSum]; positivity
      have hnn : (0 : ℤ) ≤ 3 * (((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ) : ℤ) := by
        positivity
      have hle2 : ((cubeSum u).toNat : ℤ) ≤ (linSum u : ℤ) ^ 3 := by
        rw [Int.toNat_of_nonneg hvnn]
        linarith
      have hcast : (((linSum u ^ 3 - (cubeSum u).toNat : ℕ)) : ℤ) = (linSum u : ℤ) ^ 3 - cubeSum u := by
        rw [Nat.cast_sub (by exact_mod_cast hle2), Int.toNat_of_nonneg hvnn]
        push_cast <;> ring
      have hnat : linSum u ^ 3 - (cubeSum u).toNat =
          3 * ((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2)) := by
        have h2 : (((linSum u ^ 3 - (cubeSum u).toNat : ℕ)) : ℤ) =
            ((3 * ((u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) : ℕ)) : ℤ) := by
          rw [hcast, hid]
        exact_mod_cast h2
      have hKeq : (linSum u ^ 3 - (cubeSum u).toNat) / 3 =
          (u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) := by
        rw [hnat]
        omega
      have hpos : 0 < (u.1.1 + u.1.2) * (u.1.1 + u.2) * (u.1.2 + u.2) := by
        have hx1' : 0 < u.1.1 := by omega
        have hx2' : 0 < u.1.2 := by omega
        have hx3' : 0 < u.2 := by omega
        positivity
      rw [hKeq]
      exact hpos
    have hτ : (((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ≤
        C₀ * (((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) : ℝ) ^ (ε / 9) :=
      hC₀ _ hKpos
    have hrpow : (((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) : ℝ) ^ (ε / 9) ≤
        ((3 * M : ℕ) : ℝ) ^ (ε / 3) := by
      have h1 : (((linSum u ^ 3 - (cubeSum u).toNat) / 3 : ℕ) : ℝ) ≤ (((3 * M) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hK
      have h2 : (((3 * M) ^ 3 : ℕ) : ℝ) = ((3 * M : ℕ) : ℝ) ^ 3 := by push_cast <;> ring
      rw [h2] at h1
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ ε / 9)
      have h4 : (((3 * M : ℕ) : ℝ) ^ 3) ^ (ε / 9) = ((3 * M : ℕ) : ℝ) ^ (ε / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      rw [h4] at h3
      exact h3
    have hτ3 : ((((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ^ 3) ≤
        C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε := by
      have h9 : (((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ≤
          C₀ * ((3 * M : ℕ) : ℝ) ^ (ε / 3) := by nlinarith [hC₀pos]
      have h11 : ((((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ) ^ 3) ≤
          (C₀ * ((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) h9 3
        exact this
      have h12 : (C₀ * ((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 =
          C₀ ^ 3 * (((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 := by ring
      have h13 : (((3 * M : ℕ) : ℝ) ^ (ε / 3)) ^ 3 = ((3 * M : ℕ) : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      rw [h13] at h12
      linarith
    have h14 : (T (cell u) : ℝ) ≤
        ((((linSum u ^ 3 - (cubeSum u).toNat) / 3).divisors.card : ℝ)) ^ 3 := by
      exact_mod_cast h1
    linarith
  -- the counting identity
  have hJ : (((B4.product B4).filter
      (fun z => linSum4 z.1 = linSum4 z.2 ∧ cubeSum4 z.1 = cubeSum4 z.2)).card : ℕ) =
      ∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, T c * T c' * η c c' := by
    have hcond : ∀ z ∈ B4.product B4,
        (linSum4 z.1 = linSum4 z.2 ∧ cubeSum4 z.1 = cubeSum4 z.2) ↔
          cond2 (cell z.1.1) (cell z.2.1) z.1.2 z.2.2 := by
      intro z _
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · dsimp [linSum4, linSum] at h1
          dsimp [cond2, cell, linSum]
          omega
        · dsimp [cubeSum4, cubeSum] at h2
          dsimp [cond2, cell, cubeSum]
          linarith
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · dsimp [linSum4, linSum]
          dsimp [cond2, cell, linSum] at h1
          omega
        · dsimp [cubeSum4, cubeSum]
          dsimp [cond2, cell, cubeSum] at h2
          linarith
    have h1 : ((B4.product B4).filter
        (fun z => linSum4 z.1 = linSum4 z.2 ∧ cubeSum4 z.1 = cubeSum4 z.2)).card =
        ∑ z ∈ B4.product B4,
          if cond2 (cell z.1.1) (cell z.2.1) z.1.2 z.2.2 then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      by_cases h : (linSum4 z.1 = linSum4 z.2 ∧ cubeSum4 z.1 = cubeSum4 z.2)
      · have h' := (hcond z hz).mp h
        simp [h, h']
      · have h' : ¬ cond2 (cell z.1.1) (cell z.2.1) z.1.2 z.2.2 := fun hc => h ((hcond z hz).mpr hc)
        simp [h, h']
    rw [h1]
    have hp := Finset.sum_product B4 B4 (fun z : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
      if cond2 (cell z.1.1) (cell z.2.1) z.1.2 z.2.2 then (1 : ℕ) else 0)
    rw [show (∑ z ∈ B4.product B4,
        if cond2 (cell z.1.1) (cell z.2.1) z.1.2 z.2.2 then (1 : ℕ) else 0) =
        ∑ q ∈ B4, ∑ q' ∈ B4,
          if cond2 (cell q.1) (cell q'.1) q.2 q'.2 then (1 : ℕ) else 0 from hp]
    have hp2 : ∀ q ∈ B4, (∑ q' ∈ B4,
        if cond2 (cell q.1) (cell q'.1) q.2 q'.2 then (1 : ℕ) else 0) =
        ∑ u' ∈ B, ∑ y ∈ A,
          if cond2 (cell q.1) (cell u') q.2 y then (1 : ℕ) else 0 := by
      intro q _
      exact Finset.sum_product B A (fun q' : ((ℕ × ℕ) × ℕ) × ℕ =>
        if cond2 (cell q.1) (cell q'.1) q.2 q'.2 then (1 : ℕ) else 0)
    rw [Finset.sum_congr rfl hp2]
    have hq2 : (∑ q ∈ B4, ∑ u' ∈ B, ∑ y ∈ A,
        if cond2 (cell q.1) (cell u') q.2 y then (1 : ℕ) else 0) =
        ∑ u ∈ B, ∑ x ∈ A, ∑ u' ∈ B, ∑ y ∈ A,
          if cond2 (cell u) (cell u') x y then (1 : ℕ) else 0 :=
      Finset.sum_product B A (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        ∑ u' ∈ B, ∑ y ∈ A, if cond2 (cell q.1) (cell u') q.2 y then (1 : ℕ) else 0)
    rw [hq2]
    have hsw : (∑ u ∈ B, ∑ x ∈ A, ∑ u' ∈ B, ∑ y ∈ A,
        if cond2 (cell u) (cell u') x y then (1 : ℕ) else 0) =
        ∑ u ∈ B, ∑ u' ∈ B, ∑ x ∈ A, ∑ y ∈ A,
          if cond2 (cell u) (cell u') x y then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
    rw [hsw]
    have hη : ∀ u ∈ B, ∀ u' ∈ B, (∑ x ∈ A, ∑ y ∈ A,
        if cond2 (cell u) (cell u') x y then (1 : ℕ) else 0) = η (cell u) (cell u') := by
      intro u _ u' _
      dsimp [η]
      rw [Finset.card_filter]
      exact (Finset.sum_product A A (fun p : ℕ × ℕ =>
        if cond2 (cell u) (cell u') p.1 p.2 then (1 : ℕ) else 0)).symm
    rw [Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun u' hu' => hη u hu u' hu'))]
    -- fiberwise in u and u'
    have hfu : (∑ u ∈ B, ∑ u' ∈ B, η (cell u) (cell u')) =
        ∑ c ∈ B.image cell, ∑ u' ∈ B, T c * η c (cell u') := by
      have hmem : ∀ u ∈ B, cell u ∈ B.image cell := fun u hu => Finset.mem_image_of_mem cell hu
      have hfw : (∑ u ∈ B, ∑ u' ∈ B, η (cell u) (cell u')) =
          ∑ c ∈ B.image cell, ∑ u ∈ B with cell u = c, ∑ u' ∈ B, η (cell u) (cell u') :=
        (Finset.sum_fiberwise_of_maps_to hmem (fun u => ∑ u' ∈ B, η (cell u) (cell u'))).symm
      rw [hfw]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hconst : ∀ u ∈ B.filter (fun u => cell u = c),
          (∑ u' ∈ B, η (cell u) (cell u')) = ∑ u' ∈ B, η c (cell u') := by
        intro u hu
        rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hTeq : (B.filter (fun u => cell u = c)).card = T c := by
        dsimp [T]
        congr 1
        exact Finset.filter_congr (fun u _ => eq_comm)
      rw [hTeq]
      simp
      rw [Finset.mul_sum]
    rw [hfu]
    have hfu2 : ∀ c ∈ B.image cell, (∑ u' ∈ B, T c * η c (cell u')) =
        ∑ c' ∈ B.image cell, T c * T c' * η c c' := by
      intro c _
      have hmem : ∀ u' ∈ B, cell u' ∈ B.image cell := fun u hu => Finset.mem_image_of_mem cell hu
      have hfw : (∑ u' ∈ B, T c * η c (cell u')) =
          ∑ c' ∈ B.image cell, ∑ u' ∈ B with cell u' = c', T c * η c (cell u') :=
        (Finset.sum_fiberwise_of_maps_to hmem (fun u' => T c * η c (cell u'))).symm
      rw [hfw]
      refine Finset.sum_congr rfl (fun c' _ => ?_)
      have hconst : ∀ u' ∈ B.filter (fun u' => cell u' = c'),
          T c * η c (cell u') = T c * η c c' := by
        intro u' hu'
        rw [(Finset.mem_filter.mp hu').2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hTeq : (B.filter (fun u' => cell u' = c')).card = T c' := by
        dsimp [T]
        congr 1
        exact Finset.filter_congr (fun u _ => eq_comm)
      rw [hTeq]
      simp
      ring
    rw [Finset.sum_congr rfl hfu2]
  -- the bound
  have hη : ∀ c' ∈ B.image cell, (∑ c ∈ B.image cell, (η c c' : ℝ)) ≤ (A.card : ℝ) ^ 2 := by
    intro c' _
    have h1 : (∑ c ∈ B.image cell, (η c c' : ℝ)) =
        ∑ p ∈ A.product A, ∑ c ∈ B.image cell,
          (if cond2 c c' p.1 p.2 then (1 : ℝ) else 0) := by
      have h2 : ∀ c ∈ B.image cell, (η c c' : ℝ) =
          ∑ p ∈ A.product A, (if cond2 c c' p.1 p.2 then (1 : ℝ) else 0) := by
        intro c _
        dsimp [η]
        rw [Finset.card_filter]
        simp only [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases h : cond2 c c' p.1 p.2 <;> simp [h]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    rw [h1]
    have h3 : ∀ p ∈ A.product A, (∑ c ∈ B.image cell,
        (if cond2 c c' p.1 p.2 then (1 : ℝ) else 0)) ≤ 1 := by
      intro p _
      set c₀ : ℕ × ℤ := (c'.1 + p.2 - p.1, c'.2 + (p.2 : ℤ) ^ 3 - (p.1 : ℤ) ^ 3)
      have h4 : ∀ c ∈ B.image cell, (if cond2 c c' p.1 p.2 then (1 : ℝ) else 0) ≤
          (if c = c₀ then (1 : ℝ) else 0) := by
        intro c _
        by_cases h : cond2 c c' p.1 p.2
        · have heq : c = c₀ := by
            rcases h with ⟨h1, h2⟩
            have hc0 : c₀ = (c'.1 + p.2 - p.1, c'.2 + (p.2 : ℤ) ^ 3 - (p.1 : ℤ) ^ 3) := rfl
            rw [hc0]
            ext
            · omega
            · linarith
          have h' : cond2 c₀ c' p.1 p.2 := by rw [← heq]; exact h
          simp [h, h', heq]
        · by_cases h2 : c = c₀
          · have h' : ¬ cond2 c₀ c' p.1 p.2 := by rw [← h2]; exact h
            simp [h, h2, h']
          · simp [h, h2]
      have h5 : (∑ c ∈ B.image cell, (if cond2 c c' p.1 p.2 then (1 : ℝ) else 0)) ≤
          ∑ c ∈ B.image cell, (if c = c₀ then (1 : ℝ) else 0) :=
        Finset.sum_le_sum h4
      refine h5.trans ?_
      by_cases h : c₀ ∈ B.image cell
      · rw [Finset.sum_ite_eq']
        simp [h]
      · have h6 : ∀ c ∈ B.image cell, ¬ (c = c₀) := by
          intro c hc heq
          apply h
          rw [← heq]
          exact hc
        have h7 : (∑ c ∈ B.image cell, (if c = c₀ then (1 : ℝ) else 0)) = 0 := by
          refine Finset.sum_eq_zero (fun c hc => ?_)
          simp [h6 c hc]
        rw [h7]
        norm_num
    have h7 : (∑ p ∈ A.product A, ∑ c ∈ B.image cell,
        (if cond2 c c' p.1 p.2 then (1 : ℝ) else 0)) ≤ ∑ _p ∈ A.product A, (1 : ℝ) :=
      Finset.sum_le_sum h3
    rw [Finset.sum_const, nsmul_eq_mul] at h7
    have h8 := Finset.card_product A A
    calc (∑ p ∈ A.product A, ∑ c ∈ B.image cell,
          (if cond2 c c' p.1 p.2 then (1 : ℝ) else 0))
        ≤ ((A.product A).card : ℝ) * 1 := h7
      _ = (A.card : ℝ) ^ 2 := by
          rw [show (A.product A).card = A.card * A.card from h8]
          push_cast
          ring
  refine ⟨C₀ ^ 3 * 3 ^ ε, by positivity, ?_⟩
  have hmain : (∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, (T c : ℝ) * (T c' : ℝ) * (η c c' : ℝ)) ≤
      (C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε) * (A.card : ℝ) ^ 5 := by
    set K : ℝ := C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε
    have h1 : ∀ c ∈ B.image cell, ∀ c' ∈ B.image cell,
        (T c : ℝ) * (T c' : ℝ) * (η c c' : ℝ) ≤ K * (T c' : ℝ) * (η c c' : ℝ) := by
      intro c hc c' hc'
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      have h2 := hT u hu
      have h3 : 0 ≤ (T (cell u) : ℝ) * (η (cell u) c' : ℝ) := by positivity
      have h4 : 0 ≤ (T c' : ℝ) * (η (cell u) c' : ℝ) := by positivity
      nlinarith
    have h4 : (∑ c ∈ B.image cell, ∑ c' ∈ B.image cell,
        (T c : ℝ) * (T c' : ℝ) * (η c c' : ℝ)) ≤
        ∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, K * (T c' : ℝ) * (η c c' : ℝ) := by
      refine Finset.sum_le_sum (fun c hc => ?_)
      refine Finset.sum_le_sum (fun c' hc' => h1 c hc c' hc')
    have h5 : (∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, K * (T c' : ℝ) * (η c c' : ℝ)) =
        K * ∑ c' ∈ B.image cell, (T c' : ℝ) * (∑ c ∈ B.image cell, (η c c' : ℝ)) := by
      calc (∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, K * (T c' : ℝ) * (η c c' : ℝ))
          = ∑ c ∈ B.image cell, K * ∑ c' ∈ B.image cell, (T c' : ℝ) * (η c c' : ℝ) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c' _ => ?_)
            ring
        _ = K * ∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, (T c' : ℝ) * (η c c' : ℝ) := by
            rw [Finset.mul_sum]
        _ = K * ∑ c' ∈ B.image cell, (T c' : ℝ) * (∑ c ∈ B.image cell, (η c c' : ℝ)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c' _ => ?_)
            rw [Finset.mul_sum]
    have h6 : ∀ c' ∈ B.image cell, (T c' : ℝ) * (∑ c ∈ B.image cell, (η c c' : ℝ)) ≤
        (T c' : ℝ) * (A.card : ℝ) ^ 2 := by
      intro c' hc'
      have h7 := hη c' hc'
      have h8 : 0 ≤ (T c' : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h9 : (∑ c' ∈ B.image cell, (T c' : ℝ) * (∑ c ∈ B.image cell, (η c c' : ℝ))) ≤
        (A.card : ℝ) ^ 2 * ∑ c' ∈ B.image cell, (T c' : ℝ) := by
      have h10 : (∑ c' ∈ B.image cell, (T c' : ℝ) * (∑ c ∈ B.image cell, (η c c' : ℝ))) ≤
          ∑ c' ∈ B.image cell, (T c' : ℝ) * (A.card : ℝ) ^ 2 := Finset.sum_le_sum h6
      refine h10.trans ?_
      rw [← Finset.sum_mul]
      linarith
    have h11 : (∑ c' ∈ B.image cell, (T c' : ℝ)) = (B.card : ℝ) := by
      have hfw : (∑ u ∈ B, (1 : ℝ)) =
          ∑ c' ∈ B.image cell, ((B.filter (fun u => cell u = c')).card : ℝ) := by
        have hmem : ∀ u ∈ B, cell u ∈ B.image cell := fun u hu => Finset.mem_image_of_mem cell hu
        have h12 : (∑ u ∈ B, (1 : ℝ)) = ∑ c' ∈ B.image cell, ∑ u ∈ B with cell u = c', (1 : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to hmem (fun _ => (1 : ℝ))).symm
        rw [h12]
        refine Finset.sum_congr rfl (fun c' _ => ?_)
        simp
      calc (∑ c' ∈ B.image cell, (T c' : ℝ))
          = ∑ c' ∈ B.image cell, ((B.filter (fun u => cell u = c')).card : ℝ) := by
            refine Finset.sum_congr rfl (fun c' _ => ?_)
            have hTeq : (B.filter (fun u => cell u = c')).card = T c' := by
              dsimp [T]
              congr 1
              exact Finset.filter_congr (fun u _ => eq_comm)
            rw [hTeq]
        _ = ∑ u ∈ B, (1 : ℝ) := hfw.symm
        _ = (B.card : ℝ) := by simp
    have h12 : (B.card : ℝ) = (A.card : ℝ) ^ 3 := by
      have hc1 := Finset.card_product A A
      have hc2 := Finset.card_product (A.product A) A
      calc (B.card : ℝ) = ((A.product A).card * A.card : ℕ) := by
            rw [show B.card = (A.product A).card * A.card from hc2]
        _ = ((A.card * A.card) * A.card : ℕ) := by
            rw [show (A.product A).card = A.card * A.card from hc1]
        _ = (A.card : ℝ) ^ 3 := by push_cast; ring
    calc (∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, (T c : ℝ) * (T c' : ℝ) * (η c c' : ℝ))
        ≤ ∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, K * (T c' : ℝ) * (η c c' : ℝ) := h4
      _ = K * ∑ c' ∈ B.image cell, (T c' : ℝ) * (∑ c ∈ B.image cell, (η c c' : ℝ)) := h5
      _ ≤ K * ((A.card : ℝ) ^ 2 * ∑ c' ∈ B.image cell, (T c' : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [K]; positivity)
          exact h9
      _ = K * ((A.card : ℝ) ^ 2 * (B.card : ℝ)) := by rw [h11]
      _ = (C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε) * (A.card : ℝ) ^ 5 := by
          dsimp [K]
          rw [h12]
          ring
  have h3M : ((3 * M : ℕ) : ℝ) ^ ε ≤ 3 ^ ε * (M : ℝ) ^ ε := by
    have hpos : (0 : ℝ) ≤ 3 := by norm_num
    have hM : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have h1 : ((3 * M : ℕ) : ℝ) = (3 : ℝ) * (M : ℝ) := by push_cast; ring
    rw [h1, Real.mul_rpow hpos hM]
  rw [hJ]
  have hcast : ((∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, T c * T c' * η c c' : ℕ) : ℝ) =
      ∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, (T c : ℝ) * (T c' : ℝ) * (η c c' : ℝ) := by
    simp only [Nat.cast_sum, Nat.cast_mul]
  rw [hcast]
  calc (∑ c ∈ B.image cell, ∑ c' ∈ B.image cell, (T c : ℝ) * (T c' : ℝ) * (η c c' : ℝ))
      ≤ (C₀ ^ 3 * ((3 * M : ℕ) : ℝ) ^ ε) * (A.card : ℝ) ^ 5 := hmain
    _ ≤ (C₀ ^ 3 * 3 ^ ε) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        have hpos : 0 ≤ C₀ ^ 3 * (A.card : ℝ) ^ 5 := by positivity
        nlinarith


lemma eval_cubic (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hP]
  have h4 : P.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp [h4]
  ring

lemma eval_cubic_y (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    27 * (P.coeff 3) ^ 2 * P.eval x =
      (3 * P.coeff 3 * x + P.coeff 2) ^ 3 +
        (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2) * (3 * P.coeff 3 * x + P.coeff 2) +
        (27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
          2 * (P.coeff 2) ^ 3) := by
  rw [eval_cubic P hP]
  ring

/-- The two-parameter eighth moment for a general cubic (with positive leading coefficient and
`3c₃ + c₂ ≥ 1`), obtained from the pure-cubic theorem by the affine change of variables
`y = 3c₃x + c₂`. -/
theorem sparse_general_cubic_two_param_eighth (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (hc3 : 0 < P.coeff 3) (hc2 : 1 ≤ 3 * P.coeff 3 + P.coeff 2)
    (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M) (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ((((((A.product A).product A).product A).product
          (((A.product A).product A).product A)).filter
        (fun z => linSum4 z.1 = linSum4 z.2 ∧
          (P.eval (z.1.1.1.1 : ℤ) + P.eval (z.1.1.1.2 : ℤ) + P.eval (z.1.1.2 : ℤ) +
            P.eval (z.1.2 : ℤ) =
           P.eval (z.2.1.1.1 : ℤ) + P.eval (z.2.1.1.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
            P.eval (z.2.2 : ℤ)))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  classical
  set c3 : ℤ := P.coeff 3
  set c2 : ℤ := P.coeff 2
  set lam : ℤ := 9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2
  set mu : ℤ := 27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
    2 * (P.coeff 2) ^ 3
  have hc3' : 0 < c3 := hc3
  have hc2' : 1 ≤ 3 * c3 + c2 := hc2
  set φ : ℕ → ℕ := fun x => (3 * c3 * (x : ℤ) + c2).toNat
  have hφ : ∀ x : ℕ, 1 ≤ x → (φ x : ℤ) = 3 * c3 * (x : ℤ) + c2 := by
    intro x hx
    have hx' : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx
    have hnn : 0 ≤ 3 * c3 * (x : ℤ) + c2 := by nlinarith
    dsimp [φ]
    rw [Int.toNat_of_nonneg hnn]
  have hφinj : Set.InjOn φ (↑A) := by
    intro x hx y hy heq
    have hx1 := (Finset.mem_Icc.mp (hA hx)).1
    have hy1 := (Finset.mem_Icc.mp (hA hy)).1
    have e1 := hφ x hx1
    have e2 := hφ y hy1
    have hxy : (x : ℤ) = (y : ℤ) := by
      have hcast : (φ x : ℤ) = (φ y : ℤ) := by exact_mod_cast heq
      nlinarith
    exact_mod_cast hxy
  set B : Finset ℕ := A.image φ
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hφinj
  set M' : ℕ := (3 * c3 * (M : ℤ) + c2).toNat
  have hM1 : 1 ≤ M := hM
  have hM'int : (M' : ℤ) = 3 * c3 * (M : ℤ) + c2 := by
    have hM1' : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
    have hnn : 0 ≤ 3 * c3 * (M : ℤ) + c2 := by nlinarith
    dsimp [M']
    rw [Int.toNat_of_nonneg hnn]
  have hB : B ⊆ Finset.Icc 1 M' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_Icc.mp (hA hx)
    have h1 : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx'.1
    have h2 : (x : ℤ) ≤ (M : ℤ) := by exact_mod_cast hx'.2
    have hφx := hφ x hx'.1
    rw [Finset.mem_Icc]
    have hlo : (1 : ℤ) ≤ (φ x : ℤ) := by nlinarith [hφx]
    have hhi : (φ x : ℤ) ≤ (M' : ℤ) := by rw [hM'int]; nlinarith [hφx]
    exact ⟨Int.ofNat_le.mp hlo, Int.ofNat_le.mp hhi⟩
  set Φ : (((ℕ × ℕ) × ℕ) × ℕ) → (((ℕ × ℕ) × ℕ) × ℕ) := fun q =>
    (((φ q.1.1.1, φ q.1.1.2), φ q.1.2), φ q.2)
  have hΦmem : ∀ q : (((ℕ × ℕ) × ℕ) × ℕ), q ∈ (((A.product A).product A).product A) →
      Φ q ∈ (((B.product B).product B).product B) := by
    intro q hq
    have h1 := Finset.mem_product.mp hq
    have h2 := Finset.mem_product.mp h1.1
    have h3 := Finset.mem_product.mp h2.1
    have hb : ∀ x ∈ A, φ x ∈ B := fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hb q.1.1.1 h3.1, hb q.1.1.2 h3.2⟩, hb q.1.2 h2.2⟩, hb q.2 h1.2⟩
  have hΦlin : ∀ q : (((ℕ × ℕ) × ℕ) × ℕ),
      1 ≤ q.1.1.1 → 1 ≤ q.1.1.2 → 1 ≤ q.1.2 → 1 ≤ q.2 →
      (linSum4 (Φ q) : ℤ) = 3 * c3 * (linSum4 q : ℤ) + 4 * c2 := by
    intro q h1 h2 h3 h4
    have e1 := hφ q.1.1.1 h1
    have e2 := hφ q.1.1.2 h2
    have e3 := hφ q.1.2 h3
    have e4 := hφ q.2 h4
    dsimp [linSum4, Φ]
    push_cast
    rw [e1, e2, e3, e4]
    try ring
  have hΦcube : ∀ q : (((ℕ × ℕ) × ℕ) × ℕ),
      1 ≤ q.1.1.1 → 1 ≤ q.1.1.2 → 1 ≤ q.1.2 → 1 ≤ q.2 →
      cubeSum4 (Φ q) =
        (3 * c3 * (q.1.1.1 : ℤ) + c2) ^ 3 + (3 * c3 * (q.1.1.2 : ℤ) + c2) ^ 3 +
          (3 * c3 * (q.1.2 : ℤ) + c2) ^ 3 + (3 * c3 * (q.2 : ℤ) + c2) ^ 3 := by
    intro q h1 h2 h3 h4
    have e1 := hφ q.1.1.1 h1
    have e2 := hφ q.1.1.2 h2
    have e3 := hφ q.1.2 h3
    have e4 := hφ q.2 h4
    dsimp [cubeSum4, Φ]
    push_cast
    rw [e1, e2, e3, e4]
    try ring
  have hPsum : ∀ q : (((ℕ × ℕ) × ℕ) × ℕ),
      27 * c3 ^ 2 * (P.eval (q.1.1.1 : ℤ) + P.eval (q.1.1.2 : ℤ) + P.eval (q.1.2 : ℤ) +
        P.eval (q.2 : ℤ)) =
      ((3 * c3 * (q.1.1.1 : ℤ) + c2) ^ 3 + (3 * c3 * (q.1.1.2 : ℤ) + c2) ^ 3 +
        (3 * c3 * (q.1.2 : ℤ) + c2) ^ 3 + (3 * c3 * (q.2 : ℤ) + c2) ^ 3) +
      lam * ((3 * c3 * (q.1.1.1 : ℤ) + c2) + (3 * c3 * (q.1.1.2 : ℤ) + c2) +
        (3 * c3 * (q.1.2 : ℤ) + c2) + (3 * c3 * (q.2 : ℤ) + c2)) + 4 * mu := by
    intro q
    have i1 := eval_cubic_y P hP (q.1.1.1 : ℤ)
    have i2 := eval_cubic_y P hP (q.1.1.2 : ℤ)
    have i3 := eval_cubic_y P hP (q.1.2 : ℤ)
    have i4 := eval_cubic_y P hP (q.2 : ℤ)
    dsimp [lam, mu, c3, c2] at *
    linarith
  set FA := ((((A.product A).product A).product A).product
    (((A.product A).product A).product A)).filter
    (fun z => linSum4 z.1 = linSum4 z.2 ∧
      (P.eval (z.1.1.1.1 : ℤ) + P.eval (z.1.1.1.2 : ℤ) + P.eval (z.1.1.2 : ℤ) +
        P.eval (z.1.2 : ℤ) =
       P.eval (z.2.1.1.1 : ℤ) + P.eval (z.2.1.1.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
        P.eval (z.2.2 : ℤ)))
  set FB := ((((B.product B).product B).product B).product
    (((B.product B).product B).product B)).filter
    (fun z => linSum4 z.1 = linSum4 z.2 ∧ cubeSum4 z.1 = cubeSum4 z.2)
  have hcard : FA.card ≤ FB.card := by
    refine Finset.card_le_card_of_injOn (s := FA) (t := FB)
      (fun z => (Φ z.1, Φ z.2)) ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hz'.1
      have hmem1 := hΦmem z.1 hq.1
      have hmem2 := hΦmem z.2 hq.2
      have h1a := Finset.mem_product.mp hq.1
      have h2a := Finset.mem_product.mp h1a.1
      have h3a := Finset.mem_product.mp h2a.1
      have h1b := Finset.mem_product.mp hq.2
      have h2b := Finset.mem_product.mp h1b.1
      have h3b := Finset.mem_product.mp h2b.1
      have hpos1 : 1 ≤ z.1.1.1.1 ∧ 1 ≤ z.1.1.1.2 ∧ 1 ≤ z.1.1.2 ∧ 1 ≤ z.1.2 :=
        ⟨(Finset.mem_Icc.mp (hA h3a.1)).1, (Finset.mem_Icc.mp (hA h3a.2)).1,
          (Finset.mem_Icc.mp (hA h2a.2)).1, (Finset.mem_Icc.mp (hA h1a.2)).1⟩
      have hpos2 : 1 ≤ z.2.1.1.1 ∧ 1 ≤ z.2.1.1.2 ∧ 1 ≤ z.2.1.2 ∧ 1 ≤ z.2.2 :=
        ⟨(Finset.mem_Icc.mp (hA h3b.1)).1, (Finset.mem_Icc.mp (hA h3b.2)).1,
          (Finset.mem_Icc.mp (hA h2b.2)).1, (Finset.mem_Icc.mp (hA h1b.2)).1⟩
      have hlin1 := hΦlin z.1 hpos1.1 hpos1.2.1 hpos1.2.2.1 hpos1.2.2.2
      have hlin2 := hΦlin z.2 hpos2.1 hpos2.2.1 hpos2.2.2.1 hpos2.2.2.2
      have hcube1 := hΦcube z.1 hpos1.1 hpos1.2.1 hpos1.2.2.1 hpos1.2.2.2
      have hcube2 := hΦcube z.2 hpos2.1 hpos2.2.1 hpos2.2.2.1 hpos2.2.2.2
      have hP1 := hPsum z.1
      have hP2 := hPsum z.2
      have hlin : linSum4 (Φ z.1) = linSum4 (Φ z.2) := by
        have hcast : (linSum4 (Φ z.1) : ℤ) = (linSum4 (Φ z.2) : ℤ) := by
          rw [hlin1, hlin2]
          have hthis : (linSum4 z.1 : ℤ) = (linSum4 z.2 : ℤ) := by exact_mod_cast hz'.2.1
          rw [hthis]
        exact_mod_cast hcast
      have hcube : cubeSum4 (Φ z.1) = cubeSum4 (Φ z.2) := by
        rw [hcube1, hcube2]
        have hsumy : (3 * c3 * (z.1.1.1.1 : ℤ) + c2) + (3 * c3 * (z.1.1.1.2 : ℤ) + c2) +
            (3 * c3 * (z.1.1.2 : ℤ) + c2) + (3 * c3 * (z.1.2 : ℤ) + c2) =
            (3 * c3 * (z.2.1.1.1 : ℤ) + c2) + (3 * c3 * (z.2.1.1.2 : ℤ) + c2) +
            (3 * c3 * (z.2.1.2 : ℤ) + c2) + (3 * c3 * (z.2.2 : ℤ) + c2) := by
          have hthis : (linSum4 z.1 : ℤ) = (linSum4 z.2 : ℤ) := by exact_mod_cast hz'.2.1
          dsimp [linSum4] at hthis
          linear_combination 3 * c3 * hthis
        have hPeq : (P.eval (z.1.1.1.1 : ℤ) + P.eval (z.1.1.1.2 : ℤ) + P.eval (z.1.1.2 : ℤ) +
            P.eval (z.1.2 : ℤ)) =
            (P.eval (z.2.1.1.1 : ℤ) + P.eval (z.2.1.1.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
            P.eval (z.2.2 : ℤ)) := hz'.2.2
        have hP1' := hP1
        rw [hPeq, hsumy] at hP1'
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem1, hmem2⟩, hlin, hcube⟩
    · intro z1 hz1 z2 hz2 heq
      have hz1' := Finset.mem_filter.mp hz1
      have hz2' := Finset.mem_filter.mp hz2
      have hq1 := Finset.mem_product.mp hz1'.1
      have hq2 := Finset.mem_product.mp hz2'.1
      have hinj : ∀ a b : (((ℕ × ℕ) × ℕ) × ℕ),
          a ∈ (((A.product A).product A).product A) →
          b ∈ (((A.product A).product A).product A) → Φ a = Φ b → a = b := by
        intro a b ha hb hab
        have ha1 := Finset.mem_product.mp ha
        have ha2 := Finset.mem_product.mp ha1.1
        have ha3 := Finset.mem_product.mp ha2.1
        have hb1 := Finset.mem_product.mp hb
        have hb2 := Finset.mem_product.mp hb1.1
        have hb3 := Finset.mem_product.mp hb2.1
        have haa : φ a.1.1.1 = φ b.1.1.1 := congrArg (fun q => q.1.1.1) hab
        have hab2 : φ a.1.1.2 = φ b.1.1.2 := congrArg (fun q => q.1.1.2) hab
        have ha3' : φ a.1.2 = φ b.1.2 := congrArg (fun q => q.1.2) hab
        have ha4 : φ a.2 = φ b.2 := congrArg (fun q => q.2) hab
        exact Prod.ext (Prod.ext (Prod.ext (hφinj ha3.1 hb3.1 haa) (hφinj ha3.2 hb3.2 hab2))
          (hφinj ha2.2 hb2.2 ha3')) (hφinj ha1.2 hb1.2 ha4)
      exact Prod.ext (hinj z1.1 z2.1 hq1.1 hq2.1 (congrArg Prod.fst heq))
        (hinj z1.2 z2.2 hq1.2 hq2.2 (congrArg Prod.snd heq))
  obtain ⟨C₀, hC₀pos, hC₀eighth⟩ := sparse_two_param_eighth B M' hB hε
  refine ⟨C₀ * (3 * (c3 : ℝ) + |(c2 : ℝ)|) ^ ε, by positivity, ?_⟩
  have h1 : (FA.card : ℝ) ≤ C₀ * (M' : ℝ) ^ ε * (B.card : ℝ) ^ 5 := by
    have h2 : (FA.card : ℝ) ≤ (FB.card : ℝ) := by exact_mod_cast hcard
    linarith [hC₀eighth]
  have hM'le : (M' : ℝ) ≤ (3 * (c3 : ℝ) + |(c2 : ℝ)|) * (M : ℝ) := by
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM'r : (M' : ℝ) = 3 * (c3 : ℝ) * (M : ℝ) + (c2 : ℝ) := by exact_mod_cast hM'int
    have h2 : (c2 : ℝ) ≤ |(c2 : ℝ)| := le_abs_self _
    have h3 : |(c2 : ℝ)| ≤ |(c2 : ℝ)| * (M : ℝ) := by nlinarith [abs_nonneg (c2 : ℝ)]
    calc (M' : ℝ) = 3 * (c3 : ℝ) * (M : ℝ) + (c2 : ℝ) := hM'r
      _ ≤ 3 * (c3 : ℝ) * (M : ℝ) + |(c2 : ℝ)| := by linarith
      _ ≤ 3 * (c3 : ℝ) * (M : ℝ) + |(c2 : ℝ)| * (M : ℝ) := by linarith
      _ = (3 * (c3 : ℝ) + |(c2 : ℝ)|) * (M : ℝ) := by ring
  have hM'nn : 0 ≤ (M' : ℝ) := Nat.cast_nonneg _
  have hpow : (M' : ℝ) ^ ε ≤ ((3 * (c3 : ℝ) + |(c2 : ℝ)|) * (M : ℝ)) ^ ε :=
    Real.rpow_le_rpow hM'nn hM'le hε.le
  have hfac : 0 ≤ (3 * (c3 : ℝ) + |(c2 : ℝ)|) := by positivity
  have hsplit : ((3 * (c3 : ℝ) + |(c2 : ℝ)|) * (M : ℝ)) ^ ε =
      (3 * (c3 : ℝ) + |(c2 : ℝ)|) ^ ε * (M : ℝ) ^ ε :=
    Real.mul_rpow hfac (by positivity)
  have hN5 : 0 ≤ (A.card : ℝ) ^ 5 := by positivity
  rw [hBcard] at h1
  calc (FA.card : ℝ) ≤ C₀ * (M' : ℝ) ^ ε * (A.card : ℝ) ^ 5 := h1
    _ ≤ C₀ * ((3 * (c3 : ℝ) + |(c2 : ℝ)|) ^ ε * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 5 := by
        have hC₀nn : 0 ≤ C₀ := hC₀pos.le
        have h4 : (M' : ℝ) ^ ε ≤ (3 * (c3 : ℝ) + |(c2 : ℝ)|) ^ ε * (M : ℝ) ^ ε := by
          rw [← hsplit]; exact hpow
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC₀nn) hN5
    _ = (C₀ * (3 * (c3 : ℝ) + |(c2 : ℝ)|) ^ ε) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by ring

end Conjectures.Goldbach.SparseTwoParamCubicAux

open Conjectures.Goldbach.SparseTwoParamCubicAux

/-- SparseTwoParamCubic -/
theorem Conjectures.Goldbach.SparseTwoParamCubic (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (((((A.product A).product A).product ((A.product A).product A)).filter
        (fun z => linSum z.1 = linSum z.2 ∧ cubeSum z.1 = cubeSum z.2)).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3:=
  Conjectures.Goldbach.SparseTwoParamCubicAux.sparse_two_param A M hA hε

/-- SparseTwoParamCubicEighth -/
theorem Conjectures.Goldbach.SparseTwoParamCubicEighth (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ((((((A.product A).product A).product A).product
          (((A.product A).product A).product A)).filter
        (fun z => linSum4 z.1 = linSum4 z.2 ∧ cubeSum4 z.1 = cubeSum4 z.2)).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5:=
  Conjectures.Goldbach.SparseTwoParamCubicAux.sparse_two_param_eighth A M hA hε

/-- Two-parameter eighth moment for a general cubic with `0 < c₃` and `1 ≤ 3c₃ + c₂`. -/
theorem Conjectures.Goldbach.SparseGeneralCubicTwoParamEighth (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (hc3 : 0 < P.coeff 3) (hc2 : 1 ≤ 3 * P.coeff 3 + P.coeff 2)
    (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M) (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ((((((A.product A).product A).product A).product
          (((A.product A).product A).product A)).filter
        (fun z => linSum4 z.1 = linSum4 z.2 ∧
          (P.eval (z.1.1.1.1 : ℤ) + P.eval (z.1.1.1.2 : ℤ) + P.eval (z.1.1.2 : ℤ) +
            P.eval (z.1.2 : ℤ) =
           P.eval (z.2.1.1.1 : ℤ) + P.eval (z.2.1.1.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
            P.eval (z.2.2 : ℤ)))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 :=
  Conjectures.Goldbach.SparseTwoParamCubicAux.sparse_general_cubic_two_param_eighth
    P hP hc3 hc2 A M hA hM hε

/-- The pure-cubic triple fibre: for fixed linear sum `s` and sum of cubes `v`, the number of
triples in `A` is at most `τ(K)³` with `K = (s³ − v)/3`. -/
theorem Conjectures.Goldbach.PureCubicTripleFibre (A : Finset ℕ) (hA : ∀ x ∈ A, 1 ≤ x)
    (s : ℕ) (v : ℤ) :
    (((A.product A).product A).filter (fun u => linSum u = s ∧ cubeSum u = v)).card ≤
      ((s ^ 3 - v.toNat) / 3).divisors.card ^ 3 :=
  Conjectures.Goldbach.SparseTwoParamCubicAux.card_triples_le A hA s v
