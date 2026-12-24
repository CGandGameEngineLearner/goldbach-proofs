import Mathlib
import Conjectures.MathEncyclopedia.ExactRank30.Defs
import Conjectures.MathEncyclopedia.ExactRank30.FieldDisc
import Conjectures.MathEncyclopedia.ExactRank28.Ideals
import Conjectures.MathEncyclopedia.ExactRank28.Descent
import Conjectures.MathEncyclopedia.ExactRank28.Selmer
import Conjectures.MathEncyclopedia.ExactRank28.Filtration
import Conjectures.MathEncyclopedia.ExactRank28.Henselian
import Conjectures.MathEncyclopedia.ExactRank28.Upper

namespace Conjectures.MathEncyclopedia.ExactRank30

open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine WithZero

instance fact_prime_31_r30 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
instance fact_prime_41_r30 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
instance fact_prime_47_r30 : Fact (Nat.Prime 47) := ⟨by norm_num⟩
instance fact_prime_53_r30 : Fact (Nat.Prime 53) := ⟨by norm_num⟩
instance fact_prime_67_r30 : Fact (Nat.Prime 67) := ⟨by norm_num⟩
instance fact_prime_379_r30 : Fact (Nat.Prime 379) := ⟨by norm_num⟩

noncomputable instance instUniqueFactors_r30 : Unique E.f.Factors :=
  Polynomial.Factors.unique irreducible_f E.monic_f

noncomputable def p₀ : E.f.Factors := ⟨E.f, E.monic_f, irreducible_f, dvd_rfl⟩

private lemma not_isSquare_neg_one_r30 : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

private lemma finrank_adjoinRoot_factor (p : E.f.Factors) :
    Module.finrank ℚ (AdjoinRoot (p : ℚ[X])) = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree p.ne_zero, Polynomial.Factors.coe_eq irreducible_f E.monic_f p,
    natDegree_f]

theorem card_selmerGroupFactor_empty_le (p : E.f.Factors)
    (hd : NumberField.discr (AdjoinRoot (p : ℚ[X])) < 0) :
    Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p) ≤
      4 * Nat.card {c : ClassGroup (𝓞 (AdjoinRoot (p : ℚ[X]))) // c ^ 2 = 1} := by
  have hFU : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hchar : CharZero (E.ringOfIntegersFactor (𝓞 ℚ) p) := by
    have : CharZero (AdjoinRoot (p : ℚ[X])) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot (p : ℚ[X]))).injective
    exact charZero_of_inj_zero fun n hn ↦ by
      have h0 := congrArg (algebraMap (E.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))) hn
      rw [map_natCast, map_zero] at h0
      exact_mod_cast h0
  have hSA : E.selmerGroupFactor (𝓞 ℚ) ∅ p =
      selmerGroup (R := E.ringOfIntegersFactor (𝓞 ℚ) p) (K := AdjoinRoot (p : ℚ[X]))
        (S := (∅ : Set (HeightOneSpectrum (E.ringOfIntegersFactor (𝓞 ℚ) p)))) (n := 2) := by
    change selmerGroup
      (S := HeightOneSpectrum.primesAbove (𝓞 ℚ) (E.ringOfIntegersFactor (𝓞 ℚ) p) ∅) (n := 2)
      = _
    rw [HeightOneSpectrum.primesAbove_empty]
  have hr : Module.finrank ℤ (Additive (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) = 1 :=
    (NumberField.finrank_additive_units_integralClosure ℚ _).trans
      (NumberField.RingOfIntegers.finrank_additive_units_of_discr_neg
        (finrank_adjoinRoot_factor p) hd)
  let e : E.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
    (IsIntegralClosure.equiv (𝓞 ℚ) (integralClosure (𝓞 ℚ) (AdjoinRoot (p : ℚ[X])))
      (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv
  have hcl : Nat.card (powMonoidHom 2 : ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p) →*
        ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)).ker =
      Nat.card {c : ClassGroup (𝓞 (AdjoinRoot (p : ℚ[X]))) // c ^ 2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (ClassGroup.mulEquiv e).toEquiv fun c ↦ ?_)
    rw [MonoidHom.mem_ker, powMonoidHom_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      ← map_pow, EmbeddingLike.map_eq_one_iff]
  rw [hSA]
  refine (IsDedekindDomain.card_selmerGroup_empty_le_mul (AdjoinRoot (p : ℚ[X])) 2).trans ?_
  rw [Units.card_modPow_two _ (by rw [ringChar.eq_zero]; norm_num), hr, hcl]
  norm_num

theorem card_selmerGroupA_empty_inf_ker_le :
    Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M) ≤
      2 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := by
  have hFC (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hFU (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hfinA : Finite (E.selmerGroupA (𝓞 ℚ) ∅) :=
    E.finite_selmerGroupA (𝓞 ℚ) ∅ Set.finite_empty
  have h1 := Subgroup.two_mul_card_inf_ker_le (normM (W := E))
    (E.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅) (E.normM_neg_one_ne_one not_isSquare_neg_one_r30)
  have h2 := E.card_selmerGroupA_le_prod (𝓞 ℚ) ∅ Set.finite_empty
  rw [Fintype.prod_unique, show (default : E.f.Factors) = p₀ from Subsingleton.elim _ _] at h2
  have h3 : Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p₀) ≤
      4 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} :=
    card_selmerGroupFactor_empty_le p₀ discr_neg
  omega

private lemma discr_f_E_eq_factor :
    E.f.discr =
      algebraMap (𝓞 ℚ) ℚ
        (-(2 ^ 24 * 3 ^ 12 * 5 ^ 8 * 7 ^ 5 * 13 ^ 5 * 31 ^ 2 * 41 ^ 2 * 47 ^ 4 * 53 ^ 3 * 67 ^ 3 * 379 ^ 2)) *
      algebraMap (𝓞 ℚ) ℚ (4349 * (q11 : 𝓞 ℚ) * (q119 : 𝓞 ℚ)) := by
  rw [discr_f_E, discG_factorisation]
  simp only [map_neg, map_mul, map_pow, map_ofNat, map_natCast, Int.cast_mul, Int.cast_neg,
    Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]

private lemma squarefree_cofactor30_ringOfIntegers :
    Squarefree (4349 * (q11 : 𝓞 ℚ) * (q119 : 𝓞 ℚ)) := by
  have h := squarefree_cofactor30_int.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ).toMulEquiv
  simpa only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_mul, map_ofNat,
    map_natCast] using h

def badPrimeList : List ℕ := [2, 3, 5, 7, 13, 31, 41, 47, 53, 67, 379]

private lemma bad_part_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ∀ q ∈ badPrimeList, (q : 𝓞 ℚ) ∉ v.asIdeal) :
    (-(2 ^ 24 * 3 ^ 12 * 5 ^ 8 * 7 ^ 5 * 13 ^ 5 * 31 ^ 2 * 41 ^ 2 * 47 ^ 4 * 53 ^ 3 * 67 ^ 3 * 379 ^ 2) : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [Ideal.neg_mem_iff]
  have hpow : ∀ (q e : ℕ), q ∈ badPrimeList → ((q : 𝓞 ℚ) ^ e) ∉ v.asIdeal :=
    fun q e hq hm ↦ hv q hq (v.isPrime.mem_of_pow_mem e hm)
  have hmul : ∀ {a b : 𝓞 ℚ}, a ∉ v.asIdeal → b ∉ v.asIdeal → a * b ∉ v.asIdeal :=
    fun ha hb hab ↦ (v.isPrime.mem_or_mem hab).elim ha hb
  intro h
  refine hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
    (hpow 2 24 (by simp [badPrimeList])) (hpow 3 12 (by simp [badPrimeList])))
    (hpow 5 8 (by simp [badPrimeList]))) (hpow 7 5 (by simp [badPrimeList])))
    (hpow 13 5 (by simp [badPrimeList]))) (hpow 31 2 (by simp [badPrimeList])))
    (hpow 41 2 (by simp [badPrimeList]))) (hpow 47 4 (by simp [badPrimeList])))
    (hpow 53 3 (by simp [badPrimeList]))) (hpow 67 3 (by simp [badPrimeList])))
    (hpow 379 2 (by simp [badPrimeList])) ?_
  simpa only [Nat.cast_ofNat] using h

theorem notMem_discBadPrimes (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ∀ q ∈ badPrimeList, (q : 𝓞 ℚ) ∉ v.asIdeal) :
    v ∉ E.discBadPrimes (𝓞 ℚ) := by
  intro hmem
  rw [discBadPrimes] at hmem
  rcases hmem with ((hd | hd) | hd) | hd <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hd
  · apply hd
    rw [discr_f_E_eq_factor, map_mul (v.valuation ℚ),
      v.valuation_eq_one_iff_notMem.mpr (bad_part_notMem hv), one_mul]
    exact v.exp_neg_one_le_valuation_algebraMap
      (v.notMem_pow_two_of_squarefree squarefree_cofactor30_ringOfIntegers)
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₂ = algebraMap (𝓞 ℚ) ℚ 1 by rw [map_one]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₄ = algebraMap (𝓞 ℚ) ℚ
      (-3228304564166696785337518400971747855236939151916843761828888880) by
        rw [map_neg, map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₆ = algebraMap (𝓞 ℚ) ℚ
      73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128 by
        rw [map_ofNat]; rfl]
    exact v.valuation_le_one _

noncomputable def badPlace : Fin 11 → HeightOneSpectrum (𝓞 ℚ) :=
  ![Elkies28.vp 2, Elkies28.vp 3, Elkies28.vp 5, Elkies28.vp 7, Elkies28.vp 13,
    Elkies28.vp 31, Elkies28.vp 41, Elkies28.vp 47, Elkies28.vp 53, Elkies28.vp 67,
    Elkies28.vp 379]

def badIndex : Fin 11 → ℕ := ![1, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2]

lemma prod_badIndex : ∏ i : Fin 11, badIndex i = 2 ^ 6 := by
  decide

theorem exists_badPlace_eq_of_mem_discBadPrimes (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∈ E.discBadPrimes (𝓞 ℚ)) :
    ∃ i ∈ (Finset.univ : Finset (Fin 11)), badPlace i = v := by
  obtain ⟨p, hp, rfl⟩ := Elkies28.exists_eq_vp v
  have hex : ∃ q ∈ badPrimeList, (q : 𝓞 ℚ) ∈ (Elkies28.vp p).asIdeal := by
    by_contra h
    push Not at h
    exact notMem_discBadPrimes (Elkies28.vp p) h hv
  obtain ⟨q, hq, hmem⟩ := hex
  have hdvd : p ∣ q := (Elkies28.natCast_mem_vp_iff p q).mp hmem
  simp only [badPrimeList, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨0, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨1, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨2, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨3, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨4, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨5, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨6, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨7, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨8, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨9, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨10, Finset.mem_univ _, rfl⟩

private lemma gZ_eval (a : ℤ) :
    gZ.eval a = a ^ 3 + a ^ 2
      - 3228304564166696785337518400971747855236939151916843761828888880 * a
      + 73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128 := by
  unfold gZ
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]

private lemma gZ_derivative_eval (a : ℤ) :
    (derivative gZ).eval a =
      3 * a ^ 2 + 2 * a - 3228304564166696785337518400971747855236939151916843761828888880 := by
  unfold gZ
  simp [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_ofNat]

section LocalBad

variable (p : ℕ) [Fact p.Prime]

lemma isIntegralAt_E : E.IsIntegralAt ((Elkies28.vp p).valuation ℚ) := by
  refine isIntegralAt_of_isCharNeTwoNF ?_ ?_ ?_
  · have h := Elkies28.valuation_intCast_le_one p 1
    have e : ((1 : ℤ) : ℚ) = E.a₂ := by rw [show E.a₂ = 1 from rfl]; norm_num
    rw [e] at h
    exact h
  · have h := Elkies28.valuation_intCast_le_one p
      (-3228304564166696785337518400971747855236939151916843761828888880)
    have e : ((-3228304564166696785337518400971747855236939151916843761828888880 : ℤ) : ℚ) = E.a₄ := by
      rw [show E.a₄ = -3228304564166696785337518400971747855236939151916843761828888880 from rfl]
      norm_num
    rw [e] at h
    exact h
  · have h := Elkies28.valuation_intCast_le_one p
      73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128
    have e : ((73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128 : ℤ) : ℚ) = E.a₆ := by
      rw [show E.a₆ = 73670908105027748206942683265556686408682622908883237555764712993774693011662614867268664920128 from rfl]
      norm_num
    rw [e] at h
    exact h

lemma valuation_discr_f_E {k : ℕ} {m : ℤ}
    (h : discG = (p : ℤ) ^ k * m) (hm : ¬ (p : ℤ) ∣ m) :
    (Elkies28.vp p).valuation ℚ E.f.discr = exp (-(k : ℤ)) := by
  rw [discr_f_E]
  exact Elkies28.valuation_intCast_of_eq_pow_mul p h hm

private lemma valued_intCast (n : ℤ) :
    Valued.v ((n : (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))) :
      (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p))) = (Elkies28.vp p).valuation ℚ (n : ℚ) := by
  have h : Valued.v (algebraMap ℚ (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)) (n : ℚ)) =
      (Elkies28.vp p).valuation ℚ (n : ℚ) :=
    (Elkies28.vp p).valuedAdicCompletion_eq_valuation' _
  rw [map_intCast] at h
  exact h

private lemma isUnit_intCast_iff (n : ℤ) :
    IsUnit (n : (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))) ↔ ¬ (p : ℤ) ∣ n := by
  have h := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
    (a := (n : (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))))
  have h2 := valued_intCast p n
  exact h.trans ((iff_of_eq (congrArg (· = 1) h2)).trans (Elkies28.valuation_intCast_eq_one_iff p n))

private lemma intCast_mem_maximalIdeal_iff (n : ℤ) :
    (n : (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))) ∈
      IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) ↔
        (p : ℤ) ∣ n := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_intCast_iff, not_not]

theorem exists_simple_root (a₀ : ℤ) (h0 : (p : ℤ) ∣ gZ.eval a₀)
    (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) :
    ∃ ρ : HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p),
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)))).f.eval ρ = 0 ∧
      Valued.v ((derivative (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)))).f).eval ρ) = 1 := by
  set G : (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))[X] :=
    gZ.map (Int.castRingHom (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))) with hG
  have hGm : G.Monic := gZ_monic.map _
  have hf : (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)))).f =
      G.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))
        (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p))) := by
    rw [E.baseChange_f (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)), f_eq_map, hG,
      Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ ↦ gZ.map φ) (RingHom.ext_int _ _)
  have e0 : G.eval (a₀ : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) =
      ((gZ.eval a₀ : ℤ) : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) :=
    eval_intCast_map (Int.castRingHom (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))) gZ a₀
  have e1 : (derivative G).eval (a₀ : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) =
      (((derivative gZ).eval a₀ : ℤ) : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) := by
    rw [hG, derivative_map]
    exact eval_intCast_map (Int.castRingHom (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)))
      (derivative gZ) a₀
  have hu0 : IsUnit ((derivative G).eval (a₀ : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))) := by
    rw [e1]
    exact (isUnit_intCast_iff p _).mpr h1
  obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian G hGm
    (a₀ : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))
    (by rw [e0]; exact (intCast_mem_maximalIdeal_iff p _).mpr h0) hu0
  have hu : IsUnit ((derivative G).eval a) := by
    by_contra hnu
    have hm : (derivative G).eval a ∈
        IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
    have hd : (derivative G).eval a -
        (derivative G).eval (a₀ : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) ∈
        IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) := by
      obtain ⟨c, hc⟩ := sub_dvd_eval_sub a
        (a₀ : HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) (derivative G)
      rw [hc]
      exact Ideal.mul_mem_right c _ haa
    have h3 := sub_mem hm hd
    rw [sub_sub_cancel] at h3
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h3) hu0
  refine ⟨algebraMap (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p))
    (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)) a, ?_, ?_⟩
  · rw [hf, eval_map, eval₂_at_apply, show G.eval a = 0 from ha, map_zero]
  · rw [hf, derivative_map, eval_map, eval₂_at_apply]
    exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu

theorem card_range_μ_le_two_mul_of_root
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p))] (a₀ : ℤ)
    (h0 : (p : ℤ) ∣ gZ.eval a₀) (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) ∅) := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_simple_root p a₀ h0 h1
  exact card_range_μ_le_two_mul_of_simple_root E (isIntegralAt_E p) hρ hρ'

theorem range_μ_le_unramified_of_root
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p))] (a₀ : ℤ)
    (h0 : (p : ℤ) ∣ gZ.eval a₀) (h1 : ¬ (p : ℤ) ∣ (derivative gZ).eval a₀) {k : ℕ} {m : ℤ}
    (h : discG = (p : ℤ) ^ (2 * k + 1) * m) (hm : ¬ (p : ℤ) ∣ m) :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp p)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp p)) ∅ := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_simple_root p a₀ h0 h1
  refine range_μ_le_selmerGroupA_empty_of_simple_root E (isIntegralAt_E p) hρ hρ' (k := k) ?_
  have hk : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
  rw [valuation_discr_f_E p h hm, hk]

end LocalBad

section LocalTwo

private abbrev Q2 := HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 2)
private noncomputable abbrev Z2 := HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 2)
private noncomputable abbrev E2 := WeierstrassCurve.toAffine (E⁄Q2)

private def m2 : ℤ :=
  -712809162220897938759882945767845640853627868685299264728650525556208042206367778031930211526512962548511082042087104749872070839339958081725373696200516260347553177456528382156640625

private def m2p : ℤ :=
  356404581110448969379941472883922820426813934342649632364325262778104021103183889015965105763256481274255541021043552374936035419669979040862686848100258130173776588728264191078320313

private lemma discG_eq_two_pow_mul_m2 : discG = 2 ^ 24 * m2 := by
  unfold discG m2
  norm_num

private lemma one_sub_m2_eq : 1 - m2 = 2 ^ 1 * m2p := by
  unfold m2 m2p
  norm_num

private lemma valued_lt_one_iff_le_exp_neg_one (x : ℤᵐ⁰) : x < 1 ↔ x ≤ exp (-1 : ℤ) := by
  cases x with
  | zero => simp
  | coe a =>
    change exp (Multiplicative.toAdd a) < exp (0 : ℤ) ↔
      exp (Multiplicative.toAdd a) ≤ exp (-1 : ℤ)
    rw [exp_lt_exp, exp_le_exp]
    omega

private lemma valued_algebraMap_Q2 (q : ℚ) :
    Valued.v (algebraMap ℚ Q2 q) = (Elkies28.vp 2).valuation ℚ q :=
  (Elkies28.vp 2).valuedAdicCompletion_eq_valuation' q

private lemma valued_Q2_intCast (n : ℤ) :
    Valued.v (n : Q2) = (Elkies28.vp 2).valuation ℚ (n : ℚ) := by
  have h := valued_algebraMap_Q2 (n : ℚ)
  rwa [map_intCast] at h

private lemma valued_Q2_two : Valued.v (2 : Q2) = exp (-1 : ℤ) := by
  have h := valued_algebraMap_Q2 2
  rw [map_ofNat] at h
  have h2 := Elkies28.valuation_natCast_self 2
  simpa only [Nat.cast_ofNat] using h.trans h2

private lemma valued_Q2_m2 : Valued.v (m2 : Q2) = 1 := by
  rw [valued_Q2_intCast, Elkies28.valuation_intCast_eq_one_iff 2 m2]
  unfold m2
  norm_num

private lemma valued_Q2_one_sub_m2 : Valued.v ((1 : Q2) - (m2 : Q2)) = exp (-1 : ℤ) := by
  have hcast : (1 : Q2) - (m2 : Q2) = ((1 - m2 : ℤ) : Q2) := by push_cast; ring
  rw [hcast, valued_Q2_intCast]
  have h := Elkies28.valuation_intCast_of_eq_pow_mul 2 one_sub_m2_eq (by unfold m2p; norm_num)
  simpa using h

private lemma not_sq_eq_m2 (u : Q2) (hu : u ^ 2 = (m2 : Q2)) : False := by
  have huv : Valued.v u = 1 := by
    have hsq : Valued.v u ^ 2 = 1 := by rw [← map_pow, hu, valued_Q2_m2]
    cases hv : Valued.v u with
    | zero => rw [hv] at hsq; simp at hsq
    | coe a =>
      rw [hv] at hsq
      have hlog := congrArg WithZero.log hsq
      rw [log_pow, log_one, nsmul_eq_mul, Nat.cast_ofNat] at hlog
      have ha0 : Multiplicative.toAdd a = 0 := by
        change (2 : ℤ) * Multiplicative.toAdd a = 0 at hlog
        omega
      change exp (Multiplicative.toAdd a) = exp (0 : ℤ)
      rw [ha0]
  have hs : {y : Q2 | Valued.v (y - u) < (1 : ℤᵐ⁰)} ∈ nhds u := by
    rw [Valued.mem_nhds]
    refine ⟨1, fun y hy => ?_⟩
    have h1 := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hy
    simpa using h1
  obtain ⟨_, hqu_lt, q, rfl⟩ :=
    mem_closure_iff_nhds.mp ((HeightOneSpectrum.denseRange_algebraMap ℚ (Elkies28.vp 2)) u) _ hs
  have hqv : (Elkies28.vp 2).valuation ℚ q = 1 := by
    have h1 : Valued.v (algebraMap ℚ Q2 q) = 1 := by
      have heq : algebraMap ℚ Q2 q = u + (algebraMap ℚ Q2 q - u) := by ring
      rw [heq, Valuation.map_add_eq_of_lt_left Valued.v (hqu_lt.trans_eq huv.symm), huv]
    rwa [valued_algebraMap_Q2] at h1
  have hqsub1 : (Elkies28.vp 2).valuation ℚ (q - 1) < 1 := by
    have hnd : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hvnle : (Elkies28.vp 2).valuation ℚ (q.num : ℚ) ≤ 1 := Elkies28.valuation_intCast_le_one 2 q.num
    have hvdle : (Elkies28.vp 2).valuation ℚ ((q.den : ℤ) : ℚ) ≤ 1 :=
      Elkies28.valuation_intCast_le_one 2 q.den
    have hveq : (Elkies28.vp 2).valuation ℚ (q.num : ℚ) =
        (Elkies28.vp 2).valuation ℚ ((q.den : ℤ) : ℚ) := by
      rw [hnd, map_div₀] at hqv
      have hvd0 : (Elkies28.vp 2).valuation ℚ (q.den : ℚ) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hden0
      have h1 := (div_eq_one_iff_eq hvd0).mp hqv
      simpa only [Int.cast_natCast] using h1
    have hvd1 : (Elkies28.vp 2).valuation ℚ ((q.den : ℤ) : ℚ) = 1 := by
      by_contra hne
      have hlt : (Elkies28.vp 2).valuation ℚ ((q.den : ℤ) : ℚ) < 1 := lt_of_le_of_ne hvdle hne
      have hd2 : (2 : ℤ) ∣ (q.den : ℤ) := (Elkies28.valuation_intCast_lt_one_iff 2 q.den).mp hlt
      have hn2 : (2 : ℤ) ∣ q.num :=
        (Elkies28.valuation_intCast_lt_one_iff 2 q.num).mp (hveq.trans_lt hlt)
      have hd2' : 2 ∣ q.den := Int.ofNat_dvd.mp hd2
      have hn2' : 2 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp hn2
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      exact Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd hn2' hd2')
    have hvn1 : (Elkies28.vp 2).valuation ℚ (q.num : ℚ) = 1 := hveq.trans hvd1
    have hndiv : ¬ (2 : ℤ) ∣ q.num := (Elkies28.valuation_intCast_eq_one_iff 2 q.num).mp hvn1
    have hddiv : ¬ (2 : ℤ) ∣ (q.den : ℤ) := (Elkies28.valuation_intCast_eq_one_iff 2 q.den).mp hvd1
    have hsub2 : (2 : ℤ) ∣ q.num - (q.den : ℤ) := by omega
    have hq1 : q - 1 = ((q.num - (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [hnd]
      push_cast
      field_simp [hden0]
    rw [hq1, map_div₀]
    have hvd1' : (Elkies28.vp 2).valuation ℚ (q.den : ℚ) = 1 := by
      simpa only [Int.cast_natCast] using hvd1
    rw [hvd1', div_one]
    exact (Elkies28.valuation_intCast_lt_one_iff 2 _).mpr hsub2
  have hu1_lt : Valued.v (u - 1) < 1 := by
    have heq : u - 1 = (algebraMap ℚ Q2 (q - 1)) - (algebraMap ℚ Q2 q - u) := by
      rw [map_sub, map_one]
      ring
    rw [heq]
    have h1 : Valued.v (algebraMap ℚ Q2 (q - 1)) < 1 := by
      rw [valued_algebraMap_Q2]
      exact hqsub1
    have h2 : Valued.v (-(algebraMap ℚ Q2 q - u)) < 1 := by
      rw [Valuation.map_neg]
      exact hqu_lt
    rw [sub_eq_add_neg]
    exact (Valued.v.map_add_le_max' _ _).trans_lt (max_lt h1 h2)
  have hu1 : Valued.v (u - 1) ≤ exp (-1 : ℤ) := (valued_lt_one_iff_le_exp_neg_one _).mp hu1_lt
  have hup1 : Valued.v (u + 1) ≤ exp (-1 : ℤ) := by
    have heq : u + 1 = (u - 1) + 2 := by ring
    rw [heq]
    exact (Valued.v.map_add_le_max' _ _).trans (max_le hu1 valued_Q2_two.le)
  have hsqle : Valued.v (u ^ 2 - 1) ≤ exp (-2 : ℤ) := by
    have heq : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
    rw [heq, map_mul]
    calc Valued.v (u - 1) * Valued.v (u + 1)
        ≤ exp (-1 : ℤ) * exp (-1 : ℤ) := mul_le_mul' hu1 hup1
      _ = exp (-2 : ℤ) := by rw [← exp_add]; norm_num
  have hsqeq : Valued.v (u ^ 2 - 1) = exp (-1 : ℤ) := by
    rw [hu, ← neg_sub (1 : Q2) (m2 : Q2), Valuation.map_neg]
    exact valued_Q2_one_sub_m2
  rw [hsqeq] at hsqle
  have hlt : (-1 : ℤ) ≤ -2 := exp_le_exp.mp hsqle
  omega

private lemma isIntegralAt_valued_2 : E2.IsIntegralAt (Valued.v : Valuation Q2 ℤᵐ⁰) := by
  have hW := isIntegralAt_E 2
  have key (z : ℚ) : Valued.v (algebraMap ℚ Q2 z) = (Elkies28.vp 2).valuation ℚ z :=
    (Elkies28.vp 2).valuedAdicCompletion_eq_valuation' z
  exact ⟨(key E.a₁).trans_le hW.a₁, (key E.a₂).trans_le hW.a₂, (key E.a₃).trans_le hW.a₃,
    (key E.a₄).trans_le hW.a₄, (key E.a₆).trans_le hW.a₆⟩

private lemma isIntegralAt_adicCompletion_2 (P : HeightOneSpectrum Z2) :
    E2.IsIntegralAt (P.valuation Q2) := by
  have hW := isIntegralAt_E 2
  have key (z : ℚ) : P.valuation Q2 (algebraMap ℚ Q2 z) = (Elkies28.vp 2).valuation ℚ z :=
    (Elkies28.vp 2).valuation_adicCompletion_algebraMap P z
  exact ⟨(key E.a₁).trans_le hW.a₁, (key E.a₂).trans_le hW.a₂, (key E.a₃).trans_le hW.a₃,
    (key E.a₄).trans_le hW.a₄, (key E.a₆).trans_le hW.a₆⟩

private noncomputable def fPrime2 (q : E2.f.Factors) :
    HeightOneSpectrum (E2.ringOfIntegersFactor Z2 q) := by
  have : FiniteDimensional Q2 (AdjoinRoot (q : Q2[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q2 (AdjoinRoot (q : Q2[X])) := .of_finite ..
  have : CharZero Q2 := charZero_of_injective_algebraMap (algebraMap ℚ Q2).injective
  have : Algebra.IsSeparable Q2 (AdjoinRoot (q : Q2[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z2 (AdjoinRoot (q : Q2[X]))) :=
    E2.isDedekindDomain_ringOfIntegersFactor Z2 q
  exact IsDiscreteValuationRing.maximalIdeal _

private lemma eq_fPrime2 {q : E2.f.Factors}
    (w w' : HeightOneSpectrum (E2.ringOfIntegersFactor Z2 q)) : w = w' := by
  have : FiniteDimensional Q2 (AdjoinRoot (q : Q2[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q2 (AdjoinRoot (q : Q2[X])) := .of_finite ..
  have : CharZero Q2 := charZero_of_injective_algebraMap (algebraMap ℚ Q2).injective
  have : Algebra.IsSeparable Q2 (AdjoinRoot (q : Q2[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z2 (AdjoinRoot (q : Q2[X]))) :=
    E2.isDedekindDomain_ringOfIntegersFactor Z2 q
  rw [w.eq_maximalIdeal, w'.eq_maximalIdeal]

private lemma valued_norm_projFactor2 (q : E2.f.Factors)
    (w : HeightOneSpectrum (E2.ringOfIntegersFactor Z2 q))
    {z : AdjoinRoot (q : Q2[X])} (hz : z ≠ 0) :
    Valued.v (Algebra.norm Q2 z) =
      w.valuation (AdjoinRoot (q : Q2[X])) z ^ w.asIdeal.inertiaDeg Z2 := by
  have : FiniteDimensional Q2 (AdjoinRoot (q : Q2[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q2 (AdjoinRoot (q : Q2[X])) := .of_finite ..
  have : CharZero Q2 := charZero_of_injective_algebraMap (algebraMap ℚ Q2).injective
  have : Algebra.IsSeparable Q2 (AdjoinRoot (q : Q2[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z2 (AdjoinRoot (q : Q2[X]))) :=
    E2.isDedekindDomain_ringOfIntegersFactor Z2 q
  have : IsFractionRing (integralClosure Z2 (AdjoinRoot (q : Q2[X]))) (AdjoinRoot (q : Q2[X])) :=
    isFractionRing_ringOfIntegersFactor (W := E2) Z2 q
  exact HeightOneSpectrum.valued_norm_eq_pow_inertiaDeg (K := ℚ) (Elkies28.vp 2)
    (AdjoinRoot (q : Q2[X])) w hz

private lemma mk_eq_algebraMap_eval2 {p : Q2[X]} {a : Q2} (hp : p = X - C a) (g : Q2[X]) :
    AdjoinRoot.mk p g = algebraMap Q2 (AdjoinRoot p) (g.eval a) := by
  subst hp
  have h : AdjoinRoot.mk (X - C a) g = AdjoinRoot.mk (X - C a) (C (g.eval a)) :=
    AdjoinRoot.mk_eq_mk.mpr X_sub_C_dvd_sub_C_eval
  rw [h]
  rfl

private lemma valuation_algebraMap_eq_one2 (q : E2.f.Factors)
    (w : HeightOneSpectrum (E2.ringOfIntegersFactor Z2 q)) {c : Q2} (hc : Valued.v c = 1) :
    w.valuation (AdjoinRoot (q : Q2[X])) (algebraMap Q2 (AdjoinRoot (q : Q2[X])) c) = 1 := by
  refine E2.valuation_algebraMap_eq_one Z2 q (w := w) ?_
  rw [(w.under Z2).eq_maximalIdeal, HeightOneSpectrum.valuation_maximalIdeal_adicCompletionIntegers]
  exact hc

private lemma map_root_le_one2 {x : Q2} (hx : E2.f.eval x = 0) : Valued.v x ≤ 1 := by
  have hW := isIntegralAt_valued_2
  rw [eval_f] at hx
  have hp : (X ^ 3 + C E2.a₂ * X ^ 2 + C E2.a₄ * X + C E2.a₆).Monic := by monicity!
  have hdeg : (X ^ 3 + C E2.a₂ * X ^ 2 + C E2.a₄ * X + C E2.a₆).natDegree = 3 := by compute_degree!
  refine Valued.v.le_one_of_root_monic hp (fun i hi ↦ ?_) (by rw [hdeg]; norm_num) (by simpa using hx)
  rw [hdeg] at hi
  interval_cases i
  · have := hW.a₆; simpa using this
  · have := hW.a₄; simpa using this
  · have := hW.a₂; simpa using this

private lemma map_torsion_eq_one2 {ρ x : Q2} (hρ : E2.f.eval ρ = 0)
    (hρ' : Valued.v ((derivative E2.f).eval ρ) = 1) (hx : E2.f.eval x = 0) :
    Valued.v ((C x - X + E2.fCofactor x).eval ρ) = 1 := by
  have hW := isIntegralAt_valued_2
  have hd : (derivative E2.f).eval ρ = 3 * ρ ^ 2 + 2 * E2.a₂ * ρ + E2.a₄ := by
    rw [derivative_f]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have he : (C x - X + E2.fCofactor x).eval ρ =
      x - ρ + (ρ ^ 2 + (x + E2.a₂) * ρ + (x ^ 2 + E2.a₂ * x + E2.a₄)) := by
    simp only [fCofactor, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  rw [hd] at hρ'
  rw [he]
  by_cases hne : x = ρ
  · subst hne
    have h1 : x - x + (x ^ 2 + (x + E2.a₂) * x + (x ^ 2 + E2.a₂ * x + E2.a₄)) =
        3 * x ^ 2 + 2 * E2.a₂ * x + E2.a₄ := by ring
    rw [h1]
    exact hρ'
  · have hxr : Valued.v x ≤ 1 := map_root_le_one2 hx
    have hρr : Valued.v ρ ≤ 1 := map_root_le_one2 hρ
    have h0 : ρ ^ 2 + (x + E2.a₂) * ρ + (x ^ 2 + E2.a₂ * x + E2.a₄) = 0 := by
      rw [eval_f] at hρ hx
      have h2 : (x - ρ) * (ρ ^ 2 + (x + E2.a₂) * ρ + (x ^ 2 + E2.a₂ * x + E2.a₄)) = 0 := by
        linear_combination hx - hρ
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
    rw [h0, add_zero]
    have hfac : (x - ρ) * (-(2 * ρ + x + E2.a₂)) = 3 * ρ ^ 2 + 2 * E2.a₂ * ρ + E2.a₄ := by
      linear_combination (-1 : Q2) * h0
    have hmem : 2 * ρ + x + E2.a₂ ∈ Valued.v.integer := by
      exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hρr) hxr) hW.a₂
    refine Valued.v.eq_one_of_mul_eq_one (Valued.v.map_sub_le hxr hρr) ?_ (by rw [hfac]; exact hρ')
    rw [Valuation.map_neg]
    exact hmem

private noncomputable def par2 (q : E2.f.Factors) : E2.M →* Multiplicative (ZMod 2) :=
  ((fPrime2 q).valuationOfNeZeroMod 2).comp
    ((Pi.evalMonoidHom (fun p : E2.f.Factors ↦ Units.modPow (AdjoinRoot (p : Q2[X])) 2) q).comp
      (AdjoinRoot.modPowEquivPiFactors E2.f_ne_zero E2.squarefree_f 2).toMonoidHom)

private lemma par2_mk_toAdd (q : E2.f.Factors) (a : E2.Aˣ) :
    par2 q (QuotientGroup.mk a : E2.M) = 1 ↔ (2 : ℤ) ∣ Multiplicative.toAdd
      ((fPrime2 q).valuationOfNeZero
        (Units.map (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q).toMonoidHom a)) := by
  have h1 : par2 q (QuotientGroup.mk a : E2.M) = (fPrime2 q).valuationOfNeZeroMod 2
      (QuotientGroup.mk
        (Units.map (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q).toMonoidHom a)) :=
    congrArg ((fPrime2 q).valuationOfNeZeroMod 2)
      (AdjoinRoot.modPowEquivPiFactors_mk E2.f_ne_zero E2.squarefree_f 2 a q)
  rw [h1]
  exact (fPrime2 q).valuationOfNeZeroMod_mk_eq_one_iff 2 _

private lemma par2_mk (q : E2.f.Factors) (a : E2.Aˣ) :
    par2 q (QuotientGroup.mk a : E2.M) = 1 ↔
      (2 : ℤ) ∣ log ((fPrime2 q).valuation (AdjoinRoot (q : Q2[X]))
        (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q (a : E2.A))) := by
  rw [par2_mk_toAdd q a]
  have h2 : (((fPrime2 q).valuationOfNeZero
      (Units.map (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q).toMonoidHom a) :
        Multiplicative ℤ) : ℤᵐ⁰) =
      (fPrime2 q).valuation (AdjoinRoot (q : Q2[X]))
        (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q (a : E2.A)) :=
    (fPrime2 q).valuationOfNeZero_eq _
  rw [← h2]
  exact Iff.rfl

private lemma mem_selmerGroupA2_iff (m : E2.M) :
    m ∈ E2.selmerGroupA Z2 ∅ ↔ ∀ q, par2 q m = 1 := by
  rw [mem_selmerGroupA_iff]
  refine forall_congr' fun q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (IsDedekindDomain.mem_selmerGroupAbove_iff Z2 _ _ ∅ 2 _).mp h
    exact h' (fPrime2 q) fun hc ↦
      Set.notMem_empty _ ((HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).mp hc)
  · refine (IsDedekindDomain.mem_selmerGroupAbove_iff Z2 _ _ ∅ 2 _).mpr fun w _ ↦ ?_
    rw [eq_fPrime2 w (fPrime2 q)]
    exact h

private lemma par2_lin_μ [DecidableEq Q2] {ρ : Q2} (hρ : E2.f.eval ρ = 0)
    (hρ' : Valued.v ((derivative E2.f).eval ρ) = 1)
    (q : E2.f.Factors) (hq : (q : Q2[X]) = X - C ρ) {m : E2.M}
    (hm : m ∈ (μ (W := E2)).range) : par2 q m = 1 := by
  obtain ⟨P, rfl⟩ := hm
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero, map_one]
  | .some x y h =>
    rw [μ₀_some]
    rcases eq_or_ne (E2.f.eval x) 0 with hx | hx
    · rw [μX_of_eval_f_eq_zero hx]
      refine (par2_mk q _).mpr ?_
      have hval : (fPrime2 q).valuation (AdjoinRoot (q : Q2[X]))
          (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q
            (AdjoinRoot.mk E2.f (C x - X + E2.fCofactor x))) = 1 := by
        rw [AdjoinRoot.projFactor_mk, mk_eq_algebraMap_eval2 hq]
        exact valuation_algebraMap_eq_one2 q _ (map_torsion_eq_one2 hρ hρ' hx)
      change (2 : ℤ) ∣ log ((fPrime2 q).valuation (AdjoinRoot (q : Q2[X]))
          (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q
            (AdjoinRoot.mk E2.f (C x - X + E2.fCofactor x))))
      rw [hval, log_one]
      exact dvd_zero _
    · rw [μX_of_eval_f_ne_zero hx]
      refine (par2_mk_toAdd q _).mpr ?_
      refine E2.even_valuationOfNeZero_sub_root Z2 q h.1 hx _
        (E2.projFactor_mk_C_sub_X x q) (fPrime2 q) (isIntegralAt_adicCompletion_2 _) ?_
      rw [← E2.mk_derivative_f (q : Q2[X]), mk_eq_algebraMap_eval2 hq]
      exact valuation_algebraMap_eq_one2 q _ hρ'

private lemma baseChange_discr_eq_Q2 (W : Affine ℚ) :
    (WeierstrassCurve.toAffine (W⁄Q2)).f.discr = algebraMap ℚ Q2 W.f.discr :=
  W.baseChange_discr_f Q2

theorem range_μ_le_unramified_2 [DecidableEq Q2] :
    (μ (W := E2)).range ≤ E2.selmerGroupA Z2 ∅ := by
  have hdiscr2 : E2.f.discr = (2 : Q2) ^ 24 * (m2 : Q2) := by
    rw [baseChange_discr_eq_Q2 E, discr_f_E, discG_eq_two_pow_mul_m2]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_mul, map_pow, map_ofNat, map_intCast]
  have : CharZero Q2 := charZero_of_injective_algebraMap (algebraMap ℚ Q2).injective
  obtain ⟨ρ, hρ, hρ'⟩ := exists_simple_root 2 1 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)
  set c : Q2 := (derivative E2.f).eval ρ
  have hc_eq : c = 3 * ρ ^ 2 + 2 * E2.a₂ * ρ + E2.a₄ := by
    dsimp only [c]
    rw [derivative_f]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hρ'
    exact zero_ne_one hρ'
  set t : Q2 := (2 : Q2) ^ 12 / c
  have ht0 : t ≠ 0 := div_ne_zero (pow_ne_zero 12 (by norm_num)) hc0
  have hD : (E2.fCofactor ρ).discr = t ^ 2 * (m2 : Q2) := by
    have h1 := E2.discr_f_eq_discr_fCofactor_mul_sq hρ
    rw [← hc_eq, hdiscr2] at h1
    dsimp only [t]
    field_simp [hc0]
    linear_combination -h1
  have hno_root : ∀ r : Q2, ¬ (E2.fCofactor ρ).IsRoot r := by
    intro r hr
    rw [IsRoot.def] at hr
    simp only [fCofactor, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hr
    have hsq : (2 * r + ρ + E2.a₂) ^ 2 = (E2.fCofactor ρ).discr := by
      rw [E2.discr_fCofactor]
      linear_combination 4 * hr
    rw [hD] at hsq
    refine not_sq_eq_m2 ((2 * r + ρ + E2.a₂) / t) ?_
    field_simp [ht0]
    exact hsq
  have hirr : Irreducible (E2.fCofactor ρ) := by
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ hno_root
    rw [E2.natDegree_fCofactor]
    decide
  obtain ⟨qρ, hqρ⟩ : ∃ qρ : E2.f.Factors, (qρ : Q2[X]) = X - C ρ :=
    ⟨⟨X - C ρ, monic_X_sub_C ρ, irreducible_X_sub_C ρ,
      ⟨E2.fCofactor ρ, by rw [mul_comm]; exact E2.f_eq_mul_of_eval_eq_zero hρ⟩⟩, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : E2.f.Factors, (q₀ : Q2[X]) = E2.fCofactor ρ :=
    ⟨⟨E2.fCofactor ρ, E2.monic_fCofactor ρ, hirr,
      ⟨X - C ρ, E2.f_eq_mul_of_eval_eq_zero hρ⟩⟩, rfl⟩
  have hqρ_ne_q₀ : qρ ≠ q₀ := by
    intro heq
    have hdeg := congrArg (fun p : E2.f.Factors => (p : Q2[X]).natDegree) heq
    rw [hqρ, hq₀, natDegree_X_sub_C, E2.natDegree_fCofactor] at hdeg
    omega
  have hfac_eq : ∀ q : E2.f.Factors, q = qρ ∨ q = q₀ := by
    intro q
    by_cases hq : (q : Q2[X]) = X - C ρ
    · exact .inl (Subtype.ext (hq.trans hqρ.symm))
    · have hdvd : (q : Q2[X]) ∣ E2.fCofactor ρ := E2.dvd_fCofactor_of_ne hρ q hq
      exact .inr (Subtype.ext ((eq_of_monic_of_associated q.monic (E2.monic_fCofactor ρ)
        (q.irreducible.associated_of_dvd hirr hdvd)).trans hq₀.symm))
  have hinertia : ¬ (2 : ℤ) ∣ ((fPrime2 q₀).asIdeal.inertiaDeg Z2 : ℤ) := by
    set x₀ : Q2 := -(ρ + E2.a₂ + t) / 2
    set z : AdjoinRoot (q₀ : Q2[X]) := AdjoinRoot.mk (q₀ : Q2[X]) (C x₀ - X)
    have hnorm : Algebra.norm Q2 z = t ^ 2 * ((1 : Q2) - (m2 : Q2)) / 4 := by
      have hd : (C x₀ - X : Q2[X]).natDegree = 1 := by compute_degree!
      have h1 : Algebra.norm Q2 z = (q₀ : Q2[X]).eval x₀ := by
        dsimp only [z]
        rw [AdjoinRoot.norm_mk_eq_resultant q₀.monic, hd, resultant_C_sub_X _ _ _ le_rfl]
      rw [h1, hq₀]
      have heval : (E2.fCofactor ρ).eval x₀ = (t ^ 2 - (E2.fCofactor ρ).discr) / 4 := by
        rw [E2.discr_fCofactor]
        simp only [fCofactor, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        dsimp only [x₀]
        ring
      rw [heval, hD]
      ring
    have hvnorm : Valued.v (Algebra.norm Q2 z) = exp (-23 : ℤ) := by
      rw [hnorm, map_div₀, map_mul, map_pow]
      have hvt : Valued.v t = exp (-12 : ℤ) := by
        dsimp only [t]
        rw [map_div₀, map_pow, valued_Q2_two, hρ', div_one, ← exp_nsmul]
        simp
      have hv4 : Valued.v (4 : Q2) = exp (-2 : ℤ) := by
        have : (4 : Q2) = (2 : Q2) ^ 2 := by norm_num
        rw [this, map_pow, valued_Q2_two, ← exp_nsmul]
        simp
      rw [hvt, valued_Q2_one_sub_m2, hv4, ← exp_nsmul, ← exp_add, ← exp_sub]
      norm_num
    have hz0 : z ≠ 0 := by
      have hdeg1 : (C x₀ - X : Q2[X]).natDegree = 1 := by compute_degree!
      have hne0 : (C x₀ - X : Q2[X]) ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hdeg1
        omega
      exact AdjoinRoot.mk_ne_zero_of_natDegree_lt q₀.monic hne0 (by
        rw [hdeg1, hq₀, E2.natDegree_fCofactor]
        omega)
    have hpow := (valued_norm_projFactor2 q₀ (fPrime2 q₀) hz0).symm.trans hvnorm
    have hlog := congrArg WithZero.log hpow
    rw [log_pow, log_exp, nsmul_eq_mul] at hlog
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h2dvd : (2 : ℤ) ∣ -23 :=
      ⟨k * log ((fPrime2 q₀).valuation (AdjoinRoot (q₀ : Q2[X])) z), by
        rw [hk] at hlog
        linear_combination -hlog⟩
    omega
  intro m hm
  rw [mem_selmerGroupA2_iff]
  have hparρ : par2 qρ m = 1 := par2_lin_μ hρ hρ' qρ hqρ hm
  have hpar0 : par2 q₀ m = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective m
    have hnm : normM (W := E2) (QuotientGroup.mk a : E2.M) = 1 :=
      MonoidHom.mem_ker.mp (range_μ_le_ker_normM hm)
    obtain ⟨d, hd⟩ : ∃ d : Q2, d ^ 2 = Algebra.norm Q2 (a : E2.A) := by
      have h1 : (QuotientGroup.mk a : E2.M) = (a.isUnit.unit : E2.M) :=
        congrArg _ (Units.ext rfl)
      rw [h1, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff] at hnm
      exact hnm
    have hu (q : E2.f.Factors) :
        AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q (a : E2.A) ≠ 0 :=
      (a.isUnit.map (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q)).ne_zero
    have : Finite E2.f.Factors := Polynomial.Factors.finite E2.f_ne_zero
    let _ : Fintype E2.f.Factors := Fintype.ofFinite _
    have huniv : (Finset.univ : Finset E2.f.Factors) = {qρ, q₀} := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hfac_eq q
    have hprod :
        ((fPrime2 qρ).valuation (AdjoinRoot (qρ : Q2[X]))
            (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f qρ (a : E2.A)) ^
              (fPrime2 qρ).asIdeal.inertiaDeg Z2) *
          ((fPrime2 q₀).valuation (AdjoinRoot (q₀ : Q2[X]))
            (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q₀ (a : E2.A)) ^
              (fPrime2 q₀).asIdeal.inertiaDeg Z2) = Valued.v d ^ 2 := by
      calc _ = ∏ q : E2.f.Factors,
            (fPrime2 q).valuation (AdjoinRoot (q : Q2[X]))
              (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q (a : E2.A)) ^
                (fPrime2 q).asIdeal.inertiaDeg Z2 := by
            rw [huniv, Finset.prod_pair hqρ_ne_q₀]
        _ = ∏ q : E2.f.Factors, Valued.v (Algebra.norm Q2
              (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q (a : E2.A))) :=
            Finset.prod_congr rfl fun q _ ↦ (valued_norm_projFactor2 q (fPrime2 q) (hu q)).symm
        _ = Valued.v (Algebra.norm Q2 (a : E2.A)) := by
            rw [AdjoinRoot.norm_eq_prod_norm_projFactor E2.f_ne_zero E2.squarefree_f, map_prod]
        _ = Valued.v d ^ 2 := by rw [← hd, map_pow]
    have hneρ : (fPrime2 qρ).valuation (AdjoinRoot (qρ : Q2[X]))
        (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f qρ (a : E2.A)) ≠ 0 :=
      ((fPrime2 qρ).valuation _).ne_zero_iff.mpr (hu qρ)
    have hne0 : (fPrime2 q₀).valuation (AdjoinRoot (q₀ : Q2[X]))
        (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q₀ (a : E2.A)) ≠ 0 :=
      ((fPrime2 q₀).valuation _).ne_zero_iff.mpr (hu q₀)
    have hlog := congrArg WithZero.log hprod
    rw [log_mul (pow_ne_zero _ hneρ) (pow_ne_zero _ hne0), log_pow, log_pow, log_pow,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hlog
    have h2ρ : (2 : ℤ) ∣ log ((fPrime2 qρ).valuation (AdjoinRoot (qρ : Q2[X]))
        (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f qρ (a : E2.A))) :=
      (par2_mk qρ a).mp hparρ
    have h2sum : (2 : ℤ) ∣ ((fPrime2 q₀).asIdeal.inertiaDeg Z2 : ℤ) *
        log ((fPrime2 q₀).valuation (AdjoinRoot (q₀ : Q2[X]))
          (AdjoinRoot.projFactor E2.f_ne_zero E2.squarefree_f q₀ (a : E2.A))) := by
      obtain ⟨kρ, hkρ⟩ := h2ρ
      refine ⟨log (Valued.v d) - ((fPrime2 qρ).asIdeal.inertiaDeg Z2 : ℤ) * kρ, ?_⟩
      linear_combination hlog - ((fPrime2 qρ).asIdeal.inertiaDeg Z2 : ℤ) * hkρ
    exact (par2_mk q₀ a).mpr ((Int.prime_two.dvd_or_dvd h2sum).resolve_left hinertia)
  intro q
  rcases hfac_eq q with rfl | rfl
  · exact hparρ
  · exact hpar0

end LocalTwo

theorem card_range_μ_le_3
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 3)) ∅) :=
  card_range_μ_le_two_mul_of_root 3 0 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_5
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 5)) ∅) :=
  card_range_μ_le_two_mul_of_root 5 2 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem range_μ_le_unramified_7
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 7)) ∅ :=
  range_μ_le_unramified_of_root 7 3 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 2)
    (m := -711545979732197562475714185509813302270467015919134990717781356325936958709665543373698343291842547716801386435045900351236372037776389252576441196041794526766414870570268773580800000000)
    (by unfold discG; norm_num) (by norm_num)

theorem range_μ_le_unramified_13
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 13)) ∅ :=
  range_μ_le_unramified_of_root 13 12 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 2)
    (m := -32208938173784704889479005302721656942791108737716309731111955398485892448910560628618767538590810221243817959977205191595935567971676746311005721039379790654181831409895977779200000000)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_31
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 31))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 31))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 31))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 31)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 31)) ∅) :=
  card_range_μ_le_two_mul_of_root 31 23 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_41
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 41)) ∅) :=
  card_range_μ_le_two_mul_of_root 41 7 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_47
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 47))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 47))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 47))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 47)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 47)) ∅) :=
  card_range_μ_le_two_mul_of_root 47 46 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem range_μ_le_unramified_53
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 53))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 53))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 53)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 53)) ∅ :=
  range_μ_le_unramified_of_root 53 41 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 1)
    (m := -80327742239291794115473366039505310902689731365844971278261593501817087025083450012303767913821461337051934830859141755967877542124759191601471329902365312381114172972819893452800000000)
    (by unfold discG; norm_num) (by norm_num)

theorem range_μ_le_unramified_67
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 67))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 67))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 67)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 67)) ∅ :=
  range_μ_le_unramified_of_root 67 8 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 1)
    (m := -39762049458740085823486693229763741455098330368273031553062548437706840485808921933488321554532963494433427322555688190379899471806398307531352750111797131333851353822360154931200000000)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_379
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 379))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 379))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 379))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 379)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 379)) ∅) :=
  card_range_μ_le_two_mul_of_root 379 290 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

open scoped Classical in
theorem card_selmerGroup₂_le
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 23) :
    Nat.card (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) ≤ 2 ^ 30 := by
  have key := E.card_selmerGroup₂_le_prod_mul_card_of_family (Finset.univ : Finset (Fin 11))
    badPlace exists_badPlace_eq_of_mem_discBadPrimes badIndex ?_
  · rw [prod_badIndex] at key
    refine key.trans ?_
    calc 2 ^ 6 * Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M)
        ≤ 2 ^ 6 * (2 * 2 ^ 23) :=
          Nat.mul_le_mul_left _ (card_selmerGroupA_empty_inf_ker_le.trans
            (Nat.mul_le_mul_left _ hcl))
      _ = 2 ^ 30 := by norm_num
  · intro i _
    fin_cases i
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_2
    · exact card_range_μ_le_3
    · exact card_range_μ_le_5
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_7
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_13
    · exact card_range_μ_le_31
    · exact card_range_μ_le_41
    · exact card_range_μ_le_47
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_53
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_67
    · exact card_range_μ_le_379

open scoped Classical in
theorem finrank_E_le_30_of_cl2
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 23) :
    Module.finrank ℤ E.Point ≤ 30 := by
  have hFC (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hFU (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hfin : Finite (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) :=
    E.finite_selmerGroup₂
  have h := E.pow_rank_le_card_of_range_μ_le (E.range_μ_le_selmerGroup₂ (𝓞 ℚ)
    (fun v : InfinitePlace ℚ ↦ v.Completion))
  have hker : 0 < Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker := by
    rw [card_ker_nsmul_two]
    exact Nat.succ_pos _
  have hpow : 2 ^ Module.finrank ℤ E.Point ≤ 2 ^ 30 :=
    (Nat.le_mul_of_pos_right _ hker).trans (h.trans (card_selmerGroup₂_le hcl))
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

theorem rank_le_30_of_cl2
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 23) :
    Module.finrank ℤ curve30.Point ≤ 30 := by
  rw [finrank_curve30_eq_finrank_E]
  exact finrank_E_le_30_of_cl2 hcl

end Conjectures.MathEncyclopedia.ExactRank30
