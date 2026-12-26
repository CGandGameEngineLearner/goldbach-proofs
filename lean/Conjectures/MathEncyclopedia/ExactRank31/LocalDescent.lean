import Mathlib
import Conjectures.MathEncyclopedia.ExactRank31.Defs
import Conjectures.MathEncyclopedia.ExactRank31.FieldDisc
import Conjectures.MathEncyclopedia.ExactRank28.Ideals
import Conjectures.MathEncyclopedia.ExactRank28.Descent
import Conjectures.MathEncyclopedia.ExactRank28.Selmer
import Conjectures.MathEncyclopedia.ExactRank28.Filtration
import Conjectures.MathEncyclopedia.ExactRank28.Henselian
import Conjectures.MathEncyclopedia.ExactRank28.Upper

namespace Conjectures.MathEncyclopedia.ExactRank31

open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine WithZero

instance fact_prime_19_r31 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance fact_prime_23_r31 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact_prime_29_r31 : Fact (Nat.Prime 29) := ⟨by norm_num⟩
instance fact_prime_37_r31 : Fact (Nat.Prime 37) := ⟨by norm_num⟩
instance fact_prime_41_r31 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
instance fact_prime_73_r31 : Fact (Nat.Prime 73) := ⟨by norm_num⟩
instance fact_prime_131_r31 : Fact (Nat.Prime 131) := ⟨by norm_num⟩
instance fact_prime_167_r31 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

noncomputable instance instUniqueFactors_r31 : Unique E.f.Factors :=
  Polynomial.Factors.unique irreducible_f E.monic_f

noncomputable def p₀ : E.f.Factors := ⟨E.f, E.monic_f, irreducible_f, dvd_rfl⟩

private lemma not_isSquare_neg_one_r31 : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

private lemma finrank_adjoinRoot_factor (p : E.f.Factors) :
    Module.finrank ℚ (AdjoinRoot (p : ℚ[X])) = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree p.ne_zero, Polynomial.Factors.coe_eq irreducible_f E.monic_f p,
    natDegree_f]

theorem card_selmerGroupFactor_empty_le (p : E.f.Factors)
    (hd : 0 < NumberField.discr (AdjoinRoot (p : ℚ[X]))) :
    Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p) ≤
      8 * Nat.card {c : ClassGroup (𝓞 (AdjoinRoot (p : ℚ[X]))) // c ^ 2 = 1} := by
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
  have hr : Module.finrank ℤ (Additive (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) = 2 :=
    (NumberField.finrank_additive_units_integralClosure ℚ _).trans
      (NumberField.RingOfIntegers.finrank_additive_units_of_discr_pos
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
      4 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := by
  have hFC (p : E.f.Factors) : Finite (ClassGroup (E.ringOfIntegersFactor (𝓞 ℚ) p)) :=
    NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hFU (p : E.f.Factors) : IsMulFG (E.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : ℚ[X]))
  have hfinA : Finite (E.selmerGroupA (𝓞 ℚ) ∅) :=
    E.finite_selmerGroupA (𝓞 ℚ) ∅ Set.finite_empty
  have h1 := Subgroup.two_mul_card_inf_ker_le (normM (W := E))
    (E.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅) (E.normM_neg_one_ne_one not_isSquare_neg_one_r31)
  have h2 := E.card_selmerGroupA_le_prod (𝓞 ℚ) ∅ Set.finite_empty
  rw [Fintype.prod_unique, show (default : E.f.Factors) = p₀ from Subsingleton.elim _ _] at h2
  have h3 : Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p₀) ≤
      8 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} :=
    card_selmerGroupFactor_empty_le p₀ discr_pos
  omega

private lemma discr_f_E_eq_factor :
    E.f.discr =
      algebraMap (𝓞 ℚ) ℚ
        (2 ^ 23 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
          37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2) *
      algebraMap (𝓞 ℚ) ℚ (7547 * (rem31 : 𝓞 ℚ)) := by
  rw [discr_f_E, discG_factorisation]
  unfold rem31
  simp only [map_mul, map_pow, map_ofNat, map_natCast, Nat.cast_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat]
  ring

private lemma squarefree_cofactor31_ringOfIntegers :
    Squarefree (7547 * (rem31 : 𝓞 ℚ)) := by
  have h := squarefree_cofactor31_int.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ).toMulEquiv
  unfold rem31
  simpa only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_mul, map_ofNat,
    map_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h

def badPrimeList : List ℕ := [2, 3, 5, 7, 11, 13, 19, 23, 29, 37, 41, 73, 131, 167]

private lemma bad_part_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ∀ q ∈ badPrimeList, (q : 𝓞 ℚ) ∉ v.asIdeal) :
    ((2 ^ 23 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
  have hpow : ∀ (q e : ℕ), q ∈ badPrimeList → ((q : 𝓞 ℚ) ^ e) ∉ v.asIdeal :=
    fun q e hq hm ↦ hv q hq (v.isPrime.mem_of_pow_mem e hm)
  have hmul : ∀ {a b : 𝓞 ℚ}, a ∉ v.asIdeal → b ∉ v.asIdeal → a * b ∉ v.asIdeal :=
    fun ha hb hab ↦ (v.isPrime.mem_or_mem hab).elim ha hb
  intro h
  refine hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
    (hpow 2 23 (by simp [badPrimeList])) (hpow 3 4 (by simp [badPrimeList])))
    (hpow 5 4 (by simp [badPrimeList]))) (hpow 7 6 (by simp [badPrimeList])))
    (hpow 11 4 (by simp [badPrimeList]))) (hpow 13 5 (by simp [badPrimeList])))
    (hpow 19 2 (by simp [badPrimeList]))) (hpow 23 2 (by simp [badPrimeList])))
    (hpow 29 3 (by simp [badPrimeList]))) (hpow 37 2 (by simp [badPrimeList])))
    (hpow 41 2 (by simp [badPrimeList]))) (hpow 73 2 (by simp [badPrimeList])))
    (hpow 131 2 (by simp [badPrimeList]))) (hpow 167 2 (by simp [badPrimeList])) ?_
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

theorem notMem_discBadPrimes (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ∀ q ∈ badPrimeList, (q : 𝓞 ℚ) ∉ v.asIdeal) :
    v ∉ E.discBadPrimes (𝓞 ℚ) := by
  intro hmem
  rw [discBadPrimes] at hmem
  rcases hmem with ((hd | hd) | hd) | hd <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hd
  · apply hd
    rw [discr_f_E_eq_factor, map_mul (v.valuation ℚ)]
    have h1 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ
        (2 ^ 23 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
          37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2)) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using bad_part_notMem hv)
    rw [h1, one_mul]
    exact v.exp_neg_one_le_valuation_algebraMap
      (v.notMem_pow_two_of_squarefree squarefree_cofactor31_ringOfIntegers)
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₂ = algebraMap (𝓞 ℚ) ℚ 5 by rw [map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₄ = algebraMap (𝓞 ℚ) ℚ
      (-20555644225817083652508762176252556301867322902653588194515587713000) by
        rw [map_neg, map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₆ = algebraMap (𝓞 ℚ) ℚ
      35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600 by
        rw [map_ofNat]; rfl]
    exact v.valuation_le_one _

noncomputable def badPlace : Fin 14 → HeightOneSpectrum (𝓞 ℚ) :=
  ![Elkies28.vp 2, Elkies28.vp 3, Elkies28.vp 5, Elkies28.vp 7, Elkies28.vp 11,
    Elkies28.vp 13, Elkies28.vp 19, Elkies28.vp 23, Elkies28.vp 29, Elkies28.vp 37,
    Elkies28.vp 41, Elkies28.vp 73, Elkies28.vp 131, Elkies28.vp 167]

def badIndex : Fin 14 → ℕ := ![1, 1, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2]

lemma prod_badIndex : ∏ i : Fin 14, badIndex i = 2 ^ 9 := by
  decide

theorem exists_badPlace_eq_of_mem_discBadPrimes (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∈ E.discBadPrimes (𝓞 ℚ)) :
    ∃ i ∈ (Finset.univ : Finset (Fin 14)), badPlace i = v := by
  obtain ⟨p, hp, rfl⟩ := Elkies28.exists_eq_vp v
  have hex : ∃ q ∈ badPrimeList, (q : 𝓞 ℚ) ∈ (Elkies28.vp p).asIdeal := by
    by_contra h
    push Not at h
    exact notMem_discBadPrimes (Elkies28.vp p) h hv
  obtain ⟨q, hq, hmem⟩ := hex
  have hdvd : p ∣ q := (Elkies28.natCast_mem_vp_iff p q).mp hmem
  simp only [badPrimeList, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨11, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨12, Finset.mem_univ _, rfl⟩
  · have heq := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd
    subst heq; exact ⟨13, Finset.mem_univ _, rfl⟩

section LocalBad

variable (p : ℕ) [Fact p.Prime]

lemma gZ_eval (a : ℤ) :
    gZ.eval a = a ^ 3 + 5 * a ^ 2
      - 20555644225817083652508762176252556301867322902653588194515587713000 * a
      + 35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600 := by
  unfold gZ
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]

lemma gZ_derivative_eval (a : ℤ) :
    (derivative gZ).eval a = 3 * a ^ 2 + 10 * a
      - 20555644225817083652508762176252556301867322902653588194515587713000 := by
  have hd : derivative gZ =
      3 * X ^ 2 + 10 * X - C 20555644225817083652508762176252556301867322902653588194515587713000 := by
    unfold gZ
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, Nat.cast_ofNat, C_ofNat]
    ring
  rw [hd]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_C]

lemma isIntegralAt_E : E.IsIntegralAt ((Elkies28.vp p).valuation ℚ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show E.a₁ = 0 from rfl, map_zero]; exact zero_le
  · have h := Elkies28.valuation_intCast_le_one p 5
    have e : ((5 : ℤ) : ℚ) = E.a₂ := by rw [show E.a₂ = 5 from rfl]; norm_num
    rw [e] at h; exact h
  · rw [show E.a₃ = 0 from rfl, map_zero]; exact zero_le
  · have h := Elkies28.valuation_intCast_le_one p (-20555644225817083652508762176252556301867322902653588194515587713000)
    have e : ((-20555644225817083652508762176252556301867322902653588194515587713000 : ℤ) : ℚ) = E.a₄ := by
      rw [show E.a₄ = -20555644225817083652508762176252556301867322902653588194515587713000 from rfl]
      norm_num
    rw [e] at h; exact h
  · have h := Elkies28.valuation_intCast_le_one p 35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600
    have e : ((35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600 : ℤ) : ℚ) = E.a₆ := by
      rw [show E.a₆ = 35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600 from rfl]
      norm_num
    rw [e] at h; exact h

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

section PrimeFive

private abbrev Q5 : Type := HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5)
private abbrev Z5 : Type := HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 5)
private noncomputable abbrev E5 : WeierstrassCurve.Affine Q5 := WeierstrassCurve.toAffine (E⁄Q5)

private lemma valued_algebraMap_Q5 (x : ℚ) :
    Valued.v (algebraMap ℚ Q5 x) = (Elkies28.vp 5).valuation ℚ x :=
  (Elkies28.vp 5).valuedAdicCompletion_eq_valuation' x

private lemma valued_Q5_five : Valued.v (5 : Q5) = exp (-1 : ℤ) := by
  have h := valued_algebraMap_Q5 (5 : ℚ)
  rw [map_ofNat] at h
  rw [h]
  simpa using Elkies28.valuation_natCast_self 5

private lemma valued_Q5_a2 : Valued.v E5.a₂ = exp (-1 : ℤ) := by
  have h : E5.a₂ = (5 : Q5) := by
    change algebraMap ℚ Q5 E.a₂ = 5
    rw [show E.a₂ = 5 from rfl, map_ofNat]
  rw [h, valued_Q5_five]

private lemma valued_Q5_a4 : Valued.v E5.a₄ = exp (-3 : ℤ) := by
  have h : E5.a₄ = algebraMap ℚ Q5
      ((-20555644225817083652508762176252556301867322902653588194515587713000 : ℤ) : ℚ) := by
    change algebraMap ℚ Q5 E.a₄ = _
    rw [show E.a₄ = -20555644225817083652508762176252556301867322902653588194515587713000 from rfl]
    norm_num
  rw [h, valued_algebraMap_Q5]
  exact Elkies28.valuation_intCast_of_eq_pow_mul 5 (k := 3)
    (m := -164445153806536669220070097410020450414938583221228705556124701704)
    (by norm_num) (by norm_num)

private lemma valued_Q5_a6 : Valued.v E5.a₆ = exp (-2 : ℤ) := by
  have h : E5.a₆ = algebraMap ℚ Q5
      ((35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600 : ℤ) : ℚ) := by
    change algebraMap ℚ Q5 E.a₆ = _
    rw [show E.a₆ = 35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600 from rfl]
    norm_num
  rw [h, valued_algebraMap_Q5]
  exact Elkies28.valuation_intCast_of_eq_pow_mul 5 (k := 2)
    (m := 1434542902922909028497559907588903199571890838233460241556592305150609179345891990690063795525135824)
    (by norm_num) (by norm_num)

private lemma eval_E5_f_ne_zero (x : Q5) : E5.f.eval x ≠ 0 := by
  rw [eval_f]
  by_cases hx : x = 0
  · subst hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    intro h0
    have := valued_Q5_a6
    rw [h0, map_zero] at this
    exact WithZero.zero_ne_coe this
  · have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = exp k := ⟨WithZero.log (Valued.v x), (exp_log hvx).symm⟩
    have hv3 : Valued.v (x ^ 3) = exp (3 * k) := by
      rw [map_pow, hk, ← exp_nsmul]; simp [mul_comm]
    have hv2 : Valued.v (E5.a₂ * x ^ 2) = exp (-1 + 2 * k) := by
      rw [map_mul, map_pow, valued_Q5_a2, hk, ← exp_nsmul, ← exp_add]; simp [mul_comm]
    have hv1 : Valued.v (E5.a₄ * x) = exp (-3 + k) := by
      rw [map_mul, valued_Q5_a4, hk, ← exp_add]
    have hv0 : Valued.v E5.a₆ = exp (-2 : ℤ) := valued_Q5_a6
    by_cases hk0 : 0 ≤ k
    · have hlt2 : Valued.v (E5.a₂ * x ^ 2) < Valued.v (x ^ 3) := by
        rw [hv2, hv3]; exact exp_lt_exp.mpr (by omega)
      have hlt1 : Valued.v (E5.a₄ * x) < Valued.v (x ^ 3) := by
        rw [hv1, hv3]; exact exp_lt_exp.mpr (by omega)
      have hlt0 : Valued.v E5.a₆ < Valued.v (x ^ 3) := by
        rw [hv0, hv3]; exact exp_lt_exp.mpr (by omega)
      have hsum : Valued.v (E5.a₂ * x ^ 2 + E5.a₄ * x + E5.a₆) < Valued.v (x ^ 3) :=
        (Valued.v.map_add_le_max' _ _).trans_lt
          (max_lt ((Valued.v.map_add_le_max' _ _).trans_lt (max_lt hlt2 hlt1)) hlt0)
      have htot : Valued.v (x ^ 3 + E5.a₂ * x ^ 2 + E5.a₄ * x + E5.a₆) = Valued.v (x ^ 3) := by
        rw [show x ^ 3 + E5.a₂ * x ^ 2 + E5.a₄ * x + E5.a₆ =
            x ^ 3 + (E5.a₂ * x ^ 2 + E5.a₄ * x + E5.a₆) by ring]
        exact Valued.v.map_add_eq_of_lt_left hsum
      intro h0
      rw [h0, map_zero, hv3] at htot
      exact WithZero.zero_ne_coe htot
    · have hlt3 : Valued.v (x ^ 3) < Valued.v E5.a₆ := by
        rw [hv3, hv0]; exact exp_lt_exp.mpr (by omega)
      have hlt2 : Valued.v (E5.a₂ * x ^ 2) < Valued.v E5.a₆ := by
        rw [hv2, hv0]; exact exp_lt_exp.mpr (by omega)
      have hlt1 : Valued.v (E5.a₄ * x) < Valued.v E5.a₆ := by
        rw [hv1, hv0]; exact exp_lt_exp.mpr (by omega)
      have hsum : Valued.v (x ^ 3 + E5.a₂ * x ^ 2 + E5.a₄ * x) < Valued.v E5.a₆ :=
        (Valued.v.map_add_le_max' _ _).trans_lt
          (max_lt ((Valued.v.map_add_le_max' _ _).trans_lt (max_lt hlt3 hlt2)) hlt1)
      have htot : Valued.v (x ^ 3 + E5.a₂ * x ^ 2 + E5.a₄ * x + E5.a₆) = Valued.v E5.a₆ :=
        Valued.v.map_add_eq_of_lt_right hsum
      intro h0
      rw [h0, map_zero, hv0] at htot
      exact WithZero.zero_ne_coe htot

private lemma irreducible_E5_f : Irreducible E5.f := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ eval_E5_f_ne_zero x
  rw [natDegree_f]
  decide

private noncomputable def fPrime5 (q : E5.f.Factors) :
    HeightOneSpectrum (E5.ringOfIntegersFactor Z5 q) := by
  have : FiniteDimensional Q5 (AdjoinRoot (q : Q5[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q5 (AdjoinRoot (q : Q5[X])) := .of_finite ..
  have : CharZero Q5 := charZero_of_injective_algebraMap (algebraMap ℚ Q5).injective
  have : Algebra.IsSeparable Q5 (AdjoinRoot (q : Q5[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z5 (AdjoinRoot (q : Q5[X]))) :=
    E5.isDedekindDomain_ringOfIntegersFactor Z5 q
  exact IsDiscreteValuationRing.maximalIdeal _

private lemma eq_fPrime5 {q : E5.f.Factors}
    (w w' : HeightOneSpectrum (E5.ringOfIntegersFactor Z5 q)) : w = w' := by
  have : FiniteDimensional Q5 (AdjoinRoot (q : Q5[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q5 (AdjoinRoot (q : Q5[X])) := .of_finite ..
  have : CharZero Q5 := charZero_of_injective_algebraMap (algebraMap ℚ Q5).injective
  have : Algebra.IsSeparable Q5 (AdjoinRoot (q : Q5[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z5 (AdjoinRoot (q : Q5[X]))) :=
    E5.isDedekindDomain_ringOfIntegersFactor Z5 q
  rw [w.eq_maximalIdeal, w'.eq_maximalIdeal]

private lemma valued_norm_projFactor5 (q : E5.f.Factors)
    (w : HeightOneSpectrum (E5.ringOfIntegersFactor Z5 q))
    {z : AdjoinRoot (q : Q5[X])} (hz : z ≠ 0) :
    Valued.v (Algebra.norm Q5 z) =
      w.valuation (AdjoinRoot (q : Q5[X])) z ^ w.asIdeal.inertiaDeg Z5 := by
  have : FiniteDimensional Q5 (AdjoinRoot (q : Q5[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q5 (AdjoinRoot (q : Q5[X])) := .of_finite ..
  have : CharZero Q5 := charZero_of_injective_algebraMap (algebraMap ℚ Q5).injective
  have : Algebra.IsSeparable Q5 (AdjoinRoot (q : Q5[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z5 (AdjoinRoot (q : Q5[X]))) :=
    E5.isDedekindDomain_ringOfIntegersFactor Z5 q
  have : IsFractionRing (integralClosure Z5 (AdjoinRoot (q : Q5[X]))) (AdjoinRoot (q : Q5[X])) :=
    isFractionRing_ringOfIntegersFactor (W := E5) Z5 q
  exact HeightOneSpectrum.valued_norm_eq_pow_inertiaDeg (K := ℚ) (Elkies28.vp 5)
    (AdjoinRoot (q : Q5[X])) w hz

theorem range_μ_le_unramified_5 [DecidableEq Q5] :
    (μ (W := E5)).range ≤ E5.selmerGroupA Z5 ∅ := by
  have : Unique E5.f.Factors := Polynomial.Factors.unique irreducible_E5_f E5.monic_f
  let q₀ : E5.f.Factors := ⟨E5.f, E5.monic_f, irreducible_E5_f, dvd_rfl⟩
  have : Fact (Irreducible (q₀ : Q5[X])) := ⟨q₀.irreducible⟩
  have : FiniteDimensional Q5 (AdjoinRoot (q₀ : Q5[X])) := (AdjoinRoot.powerBasis' q₀.monic).finite
  have : Algebra.IsAlgebraic Q5 (AdjoinRoot (q₀ : Q5[X])) := .of_finite ..
  have : CharZero Q5 := charZero_of_injective_algebraMap (algebraMap ℚ Q5).injective
  have : Algebra.IsSeparable Q5 (AdjoinRoot (q₀ : Q5[X])) := inferInstance
  have : IsDedekindDomain (E5.ringOfIntegersFactor Z5 q₀) :=
    E5.isDedekindDomain_ringOfIntegersFactor Z5 q₀
  have : IsFractionRing (E5.ringOfIntegersFactor Z5 q₀) (AdjoinRoot (q₀ : Q5[X])) :=
    isFractionRing_ringOfIntegersFactor (W := E5) Z5 q₀
  have hfin : Module.finrank Q5 (AdjoinRoot (q₀ : Q5[X])) = 3 := by
    rw [AdjoinRoot.finrank_eq_natDegree q₀.ne_zero]
    exact natDegree_f (W := E5)
  have hinertia : ¬ (2 : ℤ) ∣ ((fPrime5 q₀).asIdeal.inertiaDeg Z5 : ℤ) := by
    have h5ne : (5 : Q5) ≠ 0 := by
      intro h0
      have := valued_Q5_five
      rw [h0, map_zero] at this
      exact WithZero.zero_ne_coe this
    have hz0 : (algebraMap Q5 (AdjoinRoot (q₀ : Q5[X])) 5) ≠ 0 := by
      intro h0
      exact h5ne ((algebraMap Q5 (AdjoinRoot (q₀ : Q5[X]))).injective (by simp at h0))
    have hpow := valued_norm_projFactor5 q₀ (fPrime5 q₀) hz0
    rw [Algebra.norm_algebraMap, hfin, map_pow, valued_Q5_five, ← exp_nsmul] at hpow
    have hlog := congrArg WithZero.log hpow.symm
    rw [log_pow, log_exp, nsmul_eq_mul, nsmul_eq_mul] at hlog
    intro ⟨k, hk⟩
    have h2 : (2 : ℤ) ∣ (-3 : ℤ) :=
      ⟨k * log ((fPrime5 q₀).valuation (AdjoinRoot (q₀ : Q5[X]))
        (algebraMap Q5 (AdjoinRoot (q₀ : Q5[X])) 5)), by
        rw [hk, Nat.cast_ofNat] at hlog
        linarith⟩
    omega
  intro m hm
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective m
  have hnm : normM (W := E5) (QuotientGroup.mk a : E5.M) = 1 :=
    MonoidHom.mem_ker.mp (range_μ_le_ker_normM hm)
  obtain ⟨d, hd⟩ : ∃ d : Q5, d ^ 2 = Algebra.norm Q5 (a : E5.A) := by
    have h1 : (QuotientGroup.mk a : E5.M) = (a.isUnit.unit : E5.M) :=
      congrArg _ (Units.ext rfl)
    rw [h1, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff] at hnm
    exact hnm
  rw [E5.mem_selmerGroupA_unit_iff]
  intro q
  have hq : q = q₀ := Subsingleton.elim q q₀
  subst hq
  intro w _
  rw [eq_fPrime5 w (fPrime5 q₀)]
  have hu : AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀ (a : E5.A) ≠ 0 :=
    (a.isUnit.map (AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀)).ne_zero
  have hnorm : Valued.v (Algebra.norm Q5 (a : E5.A)) =
      (fPrime5 q₀).valuation (AdjoinRoot (q₀ : Q5[X]))
        (AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀ (a : E5.A)) ^
        (fPrime5 q₀).asIdeal.inertiaDeg Z5 := by
    rw [AdjoinRoot.norm_eq_prod_norm_projFactor E5.f_ne_zero E5.squarefree_f,
      Fintype.prod_unique, show (default : E5.f.Factors) = q₀ from Subsingleton.elim _ _]
    exact valued_norm_projFactor5 q₀ (fPrime5 q₀) hu
  have hsq : (fPrime5 q₀).valuation (AdjoinRoot (q₀ : Q5[X]))
      (AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀ (a : E5.A)) ^
      (fPrime5 q₀).asIdeal.inertiaDeg Z5 = Valued.v d ^ 2 := by
    rw [← hnorm, ← hd, map_pow]
  have hlog := congrArg WithZero.log hsq
  rw [log_pow, log_pow, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hlog
  have h2dvd : (2 : ℤ) ∣ ((fPrime5 q₀).asIdeal.inertiaDeg Z5 : ℤ) *
      log ((fPrime5 q₀).valuation (AdjoinRoot (q₀ : Q5[X]))
        (AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀ (a : E5.A))) :=
    ⟨log (Valued.v d), by linarith⟩
  have h2v : (2 : ℤ) ∣ log ((fPrime5 q₀).valuation (AdjoinRoot (q₀ : Q5[X]))
      (AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀ (a : E5.A))) :=
    (Int.prime_two.dvd_or_dvd h2dvd).resolve_left hinertia
  have hlog_coe : ∀ x : Multiplicative ℤ, log (x : ℤᵐ⁰) = Multiplicative.toAdd x :=
    fun x ↦ log_exp (Multiplicative.toAdd x)
  set u := (Units.map (AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀).toMonoidHom) a
  have hu_val : (u : AdjoinRoot (q₀ : Q5[X])) =
      AdjoinRoot.projFactor E5.f_ne_zero E5.squarefree_f q₀ (a : E5.A) := rfl
  rw [← hu_val, ← (fPrime5 q₀).valuationOfNeZero_eq u, hlog_coe] at h2v
  exact h2v

end PrimeFive

section PrimeThree

private abbrev Q3 := HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3)
private noncomputable abbrev Z3 := HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 3)
private noncomputable abbrev E3 := WeierstrassCurve.toAffine (E⁄Q3)

private lemma valued_Q3_int (n : ℤ) :
    Valued.v (n : Q3) = (Elkies28.vp 3).valuation ℚ (n : ℚ) := by
  have heq : (n : Q3) = algebraMap ℚ Q3 (n : ℚ) := (map_intCast (algebraMap ℚ Q3) n).symm
  rw [heq]
  exact (Elkies28.vp 3).valuedAdicCompletion_eq_valuation' (n : ℚ)

private lemma valued_Q3_three : Valued.v (3 : Q3) = exp (-1) := by
  have h : Valued.v ((3 : ℤ) : Q3) = (Elkies28.vp 3).valuation ℚ ((3 : ℤ) : ℚ) :=
    valued_Q3_int 3
  rw [Int.cast_ofNat] at h
  rw [h, Elkies28.valuation_intCast_of_eq_pow_mul 3 (k := 1) (m := 1) (by norm_num) (by norm_num)]
  rfl

private lemma valued_Q3_three_pow_le {n : ℤ} {k : ℕ} (h : (3 : ℤ) ^ k ∣ n) :
    Valued.v (n : Q3) ≤ exp (-(k : ℤ)) := by
  obtain ⟨m, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_mul, map_pow, valued_Q3_three, ← exp_nsmul]
  have hm : Valued.v (m : Q3) ≤ 1 := by
    rw [valued_Q3_int]
    exact Elkies28.valuation_intCast_le_one 3 m
  calc exp (k • (-1 : ℤ)) * Valued.v (m : Q3)
      ≤ exp (k • (-1 : ℤ)) * 1 := mul_le_mul_of_nonneg_left hm zero_le
    _ = exp (-(k : ℤ)) := by rw [mul_one, nsmul_eq_mul]; congr 1; ring

private lemma valued_Q3_int_eq_one {n : ℤ} (h : ¬ (3 : ℤ) ∣ n) :
    Valued.v (n : Q3) = 1 := by
  rw [valued_Q3_int]
  exact (Elkies28.valuation_intCast_eq_one_iff 3 n).mpr h

private lemma valued_Q3_int_lt_one {n : ℤ} (h : (3 : ℤ) ∣ n) :
    Valued.v (n : Q3) < 1 := by
  have h1 : Valued.v (n : Q3) ≤ exp (-((1 : ℕ) : ℤ)) :=
    valued_Q3_three_pow_le (k := 1) (by simpa using h)
  exact lt_of_le_of_lt h1 (by change exp (-1) < exp 0; exact exp_lt_exp.mpr (by norm_num))

private lemma exists_res_mod_3 (x : Q3) (hx : Valued.v x ≤ 1) :
    Valued.v x < 1 ∨ Valued.v (x - 1) < 1 ∨ Valued.v (x - 2) < 1 := by
  let xZ : Z3 := ⟨x, hx⟩
  obtain ⟨a, ha⟩ := (Elkies28.vp 3).exists_valued_sub_lt_one (K := ℚ) xZ
  set n : ℤ := Rat.ringOfIntegersEquiv a
  have ha_eq : a = (n : 𝓞 ℚ) := by
    have h1 := Rat.ringOfIntegersEquiv.symm_apply_apply a
    rw [show Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) from map_intCast _ n] at h1
    exact h1.symm
  have han : algebraMap (𝓞 ℚ) Q3 a = (n : Q3) := by
    rw [ha_eq, map_intCast]
  have hxn : Valued.v (x - (n : Q3)) < 1 := by
    change Valued.v (x - algebraMap (𝓞 ℚ) Q3 a) < 1 at ha
    rwa [han] at ha
  have hmod : n - 3 * (n / 3) = 0 ∨ n - 3 * (n / 3) = 1 ∨ n - 3 * (n / 3) = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left
    have hd : (3 : ℤ) ∣ n := ⟨n / 3, by omega⟩
    have hsplit : x = (x - (n : Q3)) + (n : Q3) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hxn (valued_Q3_int_lt_one hd))
  · right; left
    have hd : (3 : ℤ) ∣ n - 1 := ⟨n / 3, by omega⟩
    have hsplit : x - 1 = (x - (n : Q3)) + ((n - 1 : ℤ) : Q3) := by push_cast; ring
    rw [hsplit]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hxn (valued_Q3_int_lt_one hd))
  · right; right
    have hd : (3 : ℤ) ∣ n - 2 := ⟨n / 3, by omega⟩
    have hsplit : x - 2 = (x - (n : Q3)) + ((n - 2 : ℤ) : Q3) := by push_cast; ring
    rw [hsplit]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hxn (valued_Q3_int_lt_one hd))

private lemma no_sq_sub_two_lt_one (z : Q3) : ¬ Valued.v (z ^ 2 - 2) < 1 := by
  have hv1 : Valued.v (1 : Q3) = 1 := map_one _
  have hv2 : Valued.v (2 : Q3) = 1 := by
    simpa using valued_Q3_int_eq_one (n := 2) (by norm_num)
  by_cases hz : Valued.v z ≤ 1
  · rcases exists_res_mod_3 z hz with h0 | h1 | h2
    · have hsq : Valued.v (z ^ 2) < Valued.v (-(2 : Q3)) := by
        rw [map_pow, Valued.v.map_neg, hv2]
        exact pow_lt_one₀ zero_le h0 (by norm_num)
      have heq : Valued.v (z ^ 2 - 2) = Valued.v (2 : Q3) := by
        rw [sub_eq_add_neg, Valued.v.map_add_eq_of_lt_right hsq, Valued.v.map_neg]
      rw [heq, hv2]; exact lt_irrefl 1
    · have hmul : Valued.v ((z - 1) * (z + 1)) < 1 := by
        rw [map_mul]
        have hp : Valued.v (z + 1) ≤ 1 :=
          le_trans (Valued.v.map_add z 1) (max_le hz (by rw [hv1]))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp zero_le) (by rwa [mul_one])
      have hsplit : z ^ 2 - 2 = (z - 1) * (z + 1) + (-1 : Q3) := by ring
      have hlt : Valued.v ((z - 1) * (z + 1)) < Valued.v (-1 : Q3) := by
        rwa [Valued.v.map_neg, hv1]
      rw [hsplit, Valued.v.map_add_eq_of_lt_right hlt, Valued.v.map_neg, hv1]
      exact lt_irrefl 1
    · have hmul : Valued.v ((z - 2) * (z + 2)) < 1 := by
        rw [map_mul]
        have hp : Valued.v (z + 2) ≤ 1 :=
          le_trans (Valued.v.map_add z 2) (max_le hz (by rw [hv2]))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp zero_le) (by rwa [mul_one])
      have hsplit : z ^ 2 - 2 = (z - 2) * (z + 2) + (2 : Q3) := by ring
      have hlt : Valued.v ((z - 2) * (z + 2)) < Valued.v (2 : Q3) := by rwa [hv2]
      rw [hsplit, Valued.v.map_add_eq_of_lt_right hlt, hv2]
      exact lt_irrefl 1
  · push Not at hz
    have hsq : Valued.v (-(2 : Q3)) < Valued.v (z ^ 2) := by
      rw [Valued.v.map_neg, hv2, map_pow]
      exact one_lt_pow₀ hz (by norm_num)
    have heq : Valued.v (z ^ 2 - 2) = Valued.v (z ^ 2) := by
      rw [sub_eq_add_neg, Valued.v.map_add_eq_of_lt_left hsq]
    rw [heq]
    exact not_lt_of_ge (le_of_lt (by rw [← hv2, ← Valued.v.map_neg]; exact hsq))

private lemma E3_a2_eq : E3.a₂ = (5 : Q3) := by
  change algebraMap ℚ Q3 5 = 5
  exact map_ofNat _ 5

private lemma E3_a4_eq :
    E3.a₄ = ((-20555644225817083652508762176252556301867322902653588194515587713000 : ℤ) : Q3) := by
  change algebraMap ℚ Q3 E.a₄ = _
  rw [show E.a₄ = ((-20555644225817083652508762176252556301867322902653588194515587713000 : ℤ) : ℚ) by
    rw [show E.a₄ = -20555644225817083652508762176252556301867322902653588194515587713000 from rfl]; norm_num,
    map_intCast]

private lemma exists_rho3 :
    ∃ ρ : Q3, E3.f.eval ρ = 0 ∧ Valued.v ((derivative E3.f).eval ρ) = 1 ∧
      Valued.v (ρ - 42) ≤ exp (-5) := by
  set G : Z3[X] := gZ.map (Int.castRingHom Z3) with hG
  have hGm : G.Monic := gZ_monic.map _
  have hf : E3.f = G.map (algebraMap Z3 Q3) := by
    rw [E.baseChange_f Q3, f_eq_map, hG, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ ↦ gZ.map φ) (RingHom.ext_int _ _)
  have e0 : G.eval (42 : Z3) = ((gZ.eval 42 : ℤ) : Z3) :=
    eval_intCast_map (Int.castRingHom Z3) gZ 42
  have e1 : (derivative G).eval (42 : Z3) = (((derivative gZ).eval 42 : ℤ) : Z3) := by
    rw [hG, derivative_map]
    exact eval_intCast_map (Int.castRingHom Z3) (derivative gZ) 42
  have h0_243 : (3 : ℤ) ^ 5 ∣ gZ.eval 42 := by rw [gZ_eval]; norm_num
  have h0_3 : (3 : ℤ) ∣ gZ.eval 42 := dvd_trans (by norm_num) h0_243
  have h1_3 : ¬ (3 : ℤ) ∣ (derivative gZ).eval 42 := by rw [gZ_derivative_eval]; norm_num
  have hu0 : IsUnit ((derivative G).eval (42 : Z3)) := by
    rw [e1]; exact (isUnit_intCast_iff 3 _).mpr h1_3
  obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian G hGm (42 : Z3)
    (by rw [e0]; exact (intCast_mem_maximalIdeal_iff 3 _).mpr h0_3) hu0
  have hu : IsUnit ((derivative G).eval a) := by
    by_contra hnu
    have hm : (derivative G).eval a ∈ IsLocalRing.maximalIdeal Z3 :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hq : Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3) a =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3) (42 : Z3) :=
      Ideal.Quotient.eq.mpr haa
    have hev := congrArg (fun x ↦ eval₂ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3)) x (derivative G)) hq
    have h1 : eval₂ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3))
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3) a) (derivative G) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3) ((derivative G).eval a) :=
      (hom_eval₂ (derivative G) (RingHom.id Z3)
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3)) a).symm
    have h2 : eval₂ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3))
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3) (42 : Z3)) (derivative G) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3) ((derivative G).eval (42 : Z3)) :=
      (hom_eval₂ (derivative G) (RingHom.id Z3)
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Z3)) (42 : Z3)).symm
    rw [h1, h2] at hev
    have hm42 : (derivative G).eval (42 : Z3) ∈ IsLocalRing.maximalIdeal Z3 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hev, Ideal.Quotient.eq_zero_iff_mem]
      exact hm
    exact ((IsLocalRing.mem_maximalIdeal _).mp hm42) hu0
  refine ⟨algebraMap Z3 Q3 a, ?_, ?_, ?_⟩
  · rw [hf, eval_map, eval₂_at_apply, show G.eval a = 0 from ha, map_zero]
  · rw [hf, derivative_map, eval_map, eval₂_at_apply]
    exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
  · set ρ : Q3 := algebraMap Z3 Q3 a
    have ha_lt : Valued.v (ρ - 42) < 1 := by
      have hnu : ¬ IsUnit (a - (42 : Z3)) := (IsLocalRing.mem_maximalIdeal _).mp haa
      have hne : Valued.v (ρ - 42) ≠ 1 := fun h1 ↦
        hnu (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h1)
      exact lt_of_le_of_ne (a - (42 : Z3)).property hne
    have hev_a : E3.f.eval ρ = 0 := by
      rw [hf, eval_map, eval₂_at_apply, show G.eval a = 0 from ha, map_zero]
    have hev_42 : E3.f.eval (42 : Q3) = ((gZ.eval 42 : ℤ) : Q3) := by
      have h42 : (42 : Q3) = algebraMap Z3 Q3 (42 : Z3) := rfl
      rw [hf, h42, eval_map, eval₂_at_apply, e0]; rfl
    have hdiff : E3.f.eval ρ - E3.f.eval (42 : Q3) =
        (ρ - 42) * (ρ ^ 2 + 42 * ρ + 42 ^ 2 + 5 * (ρ + 42) + E3.a₄) := by
      simp only [WeierstrassCurve.Affine.f, eval_add, eval_mul, eval_pow, eval_X, eval_C, E3_a2_eq]
      ring
    have hfac_eq : (ρ ^ 2 + 42 * ρ + 42 ^ 2 + 5 * (ρ + 42) + E3.a₄) =
        (ρ - 42) * (ρ + 89) + (((derivative gZ).eval 42 : ℤ) : Q3) := by
      rw [gZ_derivative_eval, E3_a4_eq]; push_cast; ring
    have hv_a : Valued.v ρ ≤ 1 := a.property
    have hv_fac : Valued.v (ρ ^ 2 + 42 * ρ + 42 ^ 2 + 5 * (ρ + 42) + E3.a₄) = 1 := by
      rw [hfac_eq]
      have hterm1 : Valued.v ((ρ - 42) * (ρ + 89)) < 1 := by
        rw [map_mul]
        have h89 : Valued.v (ρ + 89) ≤ 1 :=
          le_trans (Valued.v.map_add _ _) (max_le hv_a (by
            simpa using (valued_Q3_int 89).symm ▸ Elkies28.valuation_intCast_le_one 3 89))
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h89 zero_le) (by rwa [mul_one])
      have hterm2 : Valued.v (((derivative gZ).eval 42 : ℤ) : Q3) = 1 :=
        valued_Q3_int_eq_one h1_3
      rw [Valued.v.map_add_eq_of_lt_right (by rwa [hterm2]), hterm2]
    have hmul_v := congrArg Valued.v hdiff
    rw [hev_a, zero_sub, Valued.v.map_neg, hev_42, map_mul, hv_fac, mul_one] at hmul_v
    rw [← hmul_v]
    exact valued_Q3_three_pow_le h0_243

private noncomputable def fPrime3 (q : E3.f.Factors) :
    HeightOneSpectrum (E3.ringOfIntegersFactor Z3 q) := by
  have : FiniteDimensional Q3 (AdjoinRoot (q : Q3[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q3 (AdjoinRoot (q : Q3[X])) := .of_finite ..
  have : CharZero Q3 := charZero_of_injective_algebraMap (algebraMap ℚ Q3).injective
  have : Algebra.IsSeparable Q3 (AdjoinRoot (q : Q3[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z3 (AdjoinRoot (q : Q3[X]))) :=
    E3.isDedekindDomain_ringOfIntegersFactor Z3 q
  exact IsDiscreteValuationRing.maximalIdeal _

private lemma eq_fPrime3 {q : E3.f.Factors}
    (w w' : HeightOneSpectrum (E3.ringOfIntegersFactor Z3 q)) : w = w' := by
  have : FiniteDimensional Q3 (AdjoinRoot (q : Q3[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q3 (AdjoinRoot (q : Q3[X])) := .of_finite ..
  have : CharZero Q3 := charZero_of_injective_algebraMap (algebraMap ℚ Q3).injective
  have : Algebra.IsSeparable Q3 (AdjoinRoot (q : Q3[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z3 (AdjoinRoot (q : Q3[X]))) :=
    E3.isDedekindDomain_ringOfIntegersFactor Z3 q
  rw [w.eq_maximalIdeal, w'.eq_maximalIdeal]

private lemma valued_norm_projFactor3 (q : E3.f.Factors)
    (w : HeightOneSpectrum (E3.ringOfIntegersFactor Z3 q))
    {z : AdjoinRoot (q : Q3[X])} (hz : z ≠ 0) :
    Valued.v (Algebra.norm Q3 z) =
      w.valuation (AdjoinRoot (q : Q3[X])) z ^ w.asIdeal.inertiaDeg Z3 := by
  have : FiniteDimensional Q3 (AdjoinRoot (q : Q3[X])) := (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic Q3 (AdjoinRoot (q : Q3[X])) := .of_finite ..
  have : CharZero Q3 := charZero_of_injective_algebraMap (algebraMap ℚ Q3).injective
  have : Algebra.IsSeparable Q3 (AdjoinRoot (q : Q3[X])) := inferInstance
  have : IsDedekindDomain (integralClosure Z3 (AdjoinRoot (q : Q3[X]))) :=
    E3.isDedekindDomain_ringOfIntegersFactor Z3 q
  have : IsFractionRing (integralClosure Z3 (AdjoinRoot (q : Q3[X]))) (AdjoinRoot (q : Q3[X])) :=
    isFractionRing_ringOfIntegersFactor (W := E3) Z3 q
  exact HeightOneSpectrum.valued_norm_eq_pow_inertiaDeg (K := ℚ) (Elkies28.vp 3)
    (AdjoinRoot (q : Q3[X])) w hz

private lemma exists_integral_sqrt_d (ρ : Q3) (q₀ : E3.f.Factors)
    (hq₀ : (q₀ : Q3[X]) = E3.fCofactor ρ)
    (hd_sub2 : Valued.v (((ρ + 5) ^ 2 - 4 * (E3.a₄ + ρ * (ρ + 5))) / 81 - 2) < 1) :
    ∃ (dZ : Z3) (θO : E3.ringOfIntegersFactor Z3 q₀),
      (dZ : Q3) = ((ρ + 5) ^ 2 - 4 * (E3.a₄ + ρ * (ρ + 5))) / 81 ∧
      (θO : AdjoinRoot (q₀ : Q3[X])) ^ 2 =
        algebraMap Q3 (AdjoinRoot (q₀ : Q3[X])) (dZ : Q3) := by
  have : Fact (Irreducible (q₀ : Q3[X])) := ⟨q₀.irreducible⟩
  set L := AdjoinRoot (q₀ : Q3[X])
  set u₁ : Q3 := ρ + 5
  set u₀ : Q3 := E3.a₄ + ρ * (ρ + 5)
  set d : Q3 := (u₁ ^ 2 - 4 * u₀) / 81
  set θ : L := (2 * AdjoinRoot.root (q₀ : Q3[X]) + algebraMap Q3 L u₁) / (9 : L)
  have hθsq : θ ^ 2 = algebraMap Q3 L d := by
    have hroot : (AdjoinRoot.root (q₀ : Q3[X])) ^ 2 +
        algebraMap Q3 L u₁ * AdjoinRoot.root (q₀ : Q3[X]) + algebraMap Q3 L u₀ = 0 := by
      have h0 : eval₂ (AdjoinRoot.of (q₀ : Q3[X])) (AdjoinRoot.root (q₀ : Q3[X])) (q₀ : Q3[X]) = 0 :=
        AdjoinRoot.eval₂_root (q₀ : Q3[X])
      have hqdef : (q₀ : Q3[X]) = X ^ 2 + C u₁ * X + C u₀ := by
        rw [hq₀]; simp only [WeierstrassCurve.Affine.fCofactor, E3_a2_eq, u₁, u₀]; ring
      have h0' : eval₂ (AdjoinRoot.of (q₀ : Q3[X])) (AdjoinRoot.root (q₀ : Q3[X]))
          (X ^ 2 + C u₁ * X + C u₀) = 0 := by
        rw [← hqdef]; exact h0
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h0'
      exact h0'
    have h81eq : (81 : Q3) = 9 ^ 2 := by norm_num
    have hd_def : algebraMap Q3 L d =
        ((algebraMap Q3 L u₁) ^ 2 - 4 * algebraMap Q3 L u₀) / ((9 : L) ^ 2) := by
      dsimp only [d]
      rw [h81eq, map_div₀, map_sub, map_pow, map_mul, map_ofNat, map_pow, map_ofNat]
    rw [hd_def]
    dsimp only [θ]
    rw [div_pow]
    congr 1
    linear_combination 4 * hroot
  have hd_le : Valued.v d ≤ 1 := by
    have hv2 : Valued.v (2 : Q3) = 1 := by
      simpa using valued_Q3_int_eq_one (n := 2) (by norm_num)
    have hsplit : d = (d - 2) + 2 := by ring
    rw [hsplit]
    exact le_trans (Valued.v.map_add _ _) (max_le (le_of_lt hd_sub2) (by rw [hv2]))
  let dZ : Z3 := ⟨d, hd_le⟩
  have hθint : IsIntegral Z3 θ := by
    refine ⟨X ^ 2 - C dZ, monic_X_pow_sub_C dZ (by norm_num), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    have hdZ : algebraMap Z3 L dZ = algebraMap Q3 L d := rfl
    rw [hdZ, hθsq, sub_self]
  exact ⟨dZ, ⟨θ, hθint⟩, rfl, hθsq⟩

private lemma surjective_quotient_of_inertiaDeg_eq_one {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) (P : Ideal S) [p.IsMaximal] [P.IsMaximal] [P.LiesOver p]
    (hf1 : P.inertiaDeg R = 1) :
    Function.Surjective (algebraMap (R ⧸ p) (S ⧸ P)) := by
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  have hfinQ : Module.finrank (R ⧸ p) (S ⧸ P) = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal p] at hf1
    exact hf1
  intro y
  have : FiniteDimensional (R ⧸ p) (S ⧸ P) := Module.finite_of_finrank_pos (by omega)
  have hspan : Submodule.span (R ⧸ p) {(1 : S ⧸ P)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton (one_ne_zero : (1 : S ⧸ P) ≠ 0)).trans hfinQ.symm)
  have hmem : y ∈ Submodule.span (R ⧸ p) {(1 : S ⧸ P)} := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩

private lemma inertiaDeg_q0_ne_one (q₀ : E3.f.Factors)
    (dZ : Z3) (θO : E3.ringOfIntegersFactor Z3 q₀)
    (hd_sub2 : Valued.v ((dZ : Q3) - 2) < 1)
    (hθsq : (θO : AdjoinRoot (q₀ : Q3[X])) ^ 2 =
      algebraMap Q3 (AdjoinRoot (q₀ : Q3[X])) (dZ : Q3))
    (h3mem : (3 : Z3) ∈ Ideal.under Z3 (fPrime3 q₀).asIdeal) :
    (fPrime3 q₀).asIdeal.inertiaDeg Z3 ≠ 1 := by
  have : Fact (Irreducible (q₀ : Q3[X])) := ⟨q₀.irreducible⟩
  have : FiniteDimensional Q3 (AdjoinRoot (q₀ : Q3[X])) := (AdjoinRoot.powerBasis' q₀.monic).finite
  have : Algebra.IsAlgebraic Q3 (AdjoinRoot (q₀ : Q3[X])) := .of_finite ..
  have : CharZero Q3 := charZero_of_injective_algebraMap (algebraMap ℚ Q3).injective
  have : Algebra.IsSeparable Q3 (AdjoinRoot (q₀ : Q3[X])) := inferInstance
  have : IsDedekindDomain (E3.ringOfIntegersFactor Z3 q₀) :=
    E3.isDedekindDomain_ringOfIntegersFactor Z3 q₀
  intro hf1
  have h3ne : (3 : Q3) ≠ 0 := by
    intro h0; have hv3 := valued_Q3_three; rw [h0, map_zero] at hv3; exact WithZero.zero_ne_coe hv3
  have hno_sq_d : ∀ z : Q3, ¬ Valued.v (z ^ 2 - (dZ : Q3)) < 1 := fun z hlt ↦ by
    have hsplit : z ^ 2 - 2 = (z ^ 2 - (dZ : Q3)) + ((dZ : Q3) - 2) := by ring
    exact no_sq_sub_two_lt_one z (by
      rw [hsplit]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hlt hd_sub2))
  have hunder_ne_bot : Ideal.under Z3 (fPrime3 q₀).asIdeal ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at h3mem
    exact h3ne (congrArg Subtype.val h3mem)
  have hunder_eq : Ideal.under Z3 (fPrime3 q₀).asIdeal = IsLocalRing.maximalIdeal Z3 := by
    have hp : (Ideal.under Z3 (fPrime3 q₀).asIdeal).IsPrime := inferInstance
    let P : HeightOneSpectrum Z3 := ⟨Ideal.under Z3 (fPrime3 q₀).asIdeal, hp, hunder_ne_bot⟩
    exact congrArg HeightOneSpectrum.asIdeal (HeightOneSpectrum.eq_maximalIdeal P)
  have : (fPrime3 q₀).asIdeal.IsMaximal := (fPrime3 q₀).isMaximal
  have : (IsLocalRing.maximalIdeal Z3).IsMaximal := IsLocalRing.maximalIdeal.isMaximal Z3
  have : (fPrime3 q₀).asIdeal.LiesOver (IsLocalRing.maximalIdeal Z3) := ⟨hunder_eq.symm⟩
  have hsurj := surjective_quotient_of_inertiaDeg_eq_one
    (IsLocalRing.maximalIdeal Z3) (fPrime3 q₀).asIdeal hf1
  obtain ⟨cbar, hcbar⟩ := hsurj (Ideal.Quotient.mk (fPrime3 q₀).asIdeal θO)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cbar
  have heq_res : Ideal.Quotient.mk (fPrime3 q₀).asIdeal
      (algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) c) =
      Ideal.Quotient.mk (fPrime3 q₀).asIdeal θO := by
    rw [← Ideal.Quotient.algebraMap_mk_of_liesOver (fPrime3 q₀).asIdeal (IsLocalRing.maximalIdeal Z3) c]
    exact hcbar
  have hsub_mem : algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) c - θO ∈ (fPrime3 q₀).asIdeal :=
    Ideal.Quotient.eq.mp heq_res
  have hfactor : algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) (c ^ 2 - dZ) =
      (algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) c - θO) *
      (algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) c + θO) := by
    have hθsqO : θO ^ 2 = algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) dZ := by
      apply Subtype.ext
      change (θO : AdjoinRoot (q₀ : Q3[X])) ^ 2 = algebraMap Q3 (AdjoinRoot (q₀ : Q3[X])) (dZ : Q3)
      exact hθsq
    rw [map_sub, map_pow, ← hθsqO]; ring
  have hsq_mem : algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) (c ^ 2 - dZ) ∈ (fPrime3 q₀).asIdeal := by
    rw [hfactor]
    exact (fPrime3 q₀).asIdeal.mul_mem_right _ hsub_mem
  have hmemZ : c ^ 2 - dZ ∈ IsLocalRing.maximalIdeal Z3 := by
    rw [← hunder_eq]; exact hsq_mem
  have hnu : ¬ IsUnit (c ^ 2 - dZ) := (IsLocalRing.mem_maximalIdeal _).mp hmemZ
  have hne : Valued.v (((c ^ 2 - dZ : Z3) : Q3)) ≠ 1 := fun h1 ↦
    hnu (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h1)
  have hlt' : Valued.v (((c ^ 2 - dZ : Z3) : Q3)) < 1 :=
    lt_of_le_of_ne (c ^ 2 - dZ).property hne
  have hcoe_eq : ((c ^ 2 - dZ : Z3) : Q3) = (c : Q3) ^ 2 - (dZ : Q3) := by
    change algebraMap Z3 Q3 (c ^ 2 - dZ) = (algebraMap Z3 Q3 c) ^ 2 - algebraMap Z3 Q3 dZ
    rw [map_sub, map_pow]
  rw [hcoe_eq] at hlt'
  exact hno_sq_d (c : Q3) hlt'

private lemma inertiaDeg_q0_eq_two (ρ : Q3) (q₀ : E3.f.Factors)
    (hq₀ : (q₀ : Q3[X]) = E3.fCofactor ρ)
    (hd_sub2 : Valued.v (((ρ + 5) ^ 2 - 4 * (E3.a₄ + ρ * (ρ + 5))) / 81 - 2) < 1) :
    (fPrime3 q₀).asIdeal.inertiaDeg Z3 = 2 := by
  have : Fact (Irreducible (q₀ : Q3[X])) := ⟨q₀.irreducible⟩
  have : FiniteDimensional Q3 (AdjoinRoot (q₀ : Q3[X])) := (AdjoinRoot.powerBasis' q₀.monic).finite
  have : Algebra.IsAlgebraic Q3 (AdjoinRoot (q₀ : Q3[X])) := .of_finite ..
  have : CharZero Q3 := charZero_of_injective_algebraMap (algebraMap ℚ Q3).injective
  have : Algebra.IsSeparable Q3 (AdjoinRoot (q₀ : Q3[X])) := inferInstance
  have : IsDedekindDomain (E3.ringOfIntegersFactor Z3 q₀) :=
    E3.isDedekindDomain_ringOfIntegersFactor Z3 q₀
  have : IsFractionRing (E3.ringOfIntegersFactor Z3 q₀) (AdjoinRoot (q₀ : Q3[X])) :=
    isFractionRing_ringOfIntegersFactor (W := E3) Z3 q₀
  have hfin : Module.finrank Q3 (AdjoinRoot (q₀ : Q3[X])) = 2 := by
    rw [AdjoinRoot.finrank_eq_natDegree q₀.ne_zero, hq₀]
    exact natDegree_fCofactor (W := E3) ρ
  have hv3 := valued_Q3_three
  have h3ne : (3 : Q3) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv3; exact WithZero.zero_ne_coe hv3
  have hz0 : (algebraMap Q3 (AdjoinRoot (q₀ : Q3[X])) 3) ≠ 0 := by
    intro h0; exact h3ne ((algebraMap Q3 (AdjoinRoot (q₀ : Q3[X]))).injective (by simp at h0))
  have hpow := valued_norm_projFactor3 q₀ (fPrime3 q₀) hz0
  rw [Algebra.norm_algebraMap, hfin, map_pow, hv3, ← exp_nsmul] at hpow
  have hlog := congrArg WithZero.log hpow.symm
  rw [log_pow, log_exp, nsmul_eq_mul, nsmul_eq_mul] at hlog
  have hdvd2 : ((fPrime3 q₀).asIdeal.inertiaDeg Z3 : ℤ) ∣ (-2 : ℤ) :=
    ⟨log ((fPrime3 q₀).valuation (AdjoinRoot (q₀ : Q3[X])) (algebraMap Q3 (AdjoinRoot (q₀ : Q3[X])) 3)),
      by rw [Nat.cast_ofNat] at hlog; linarith⟩
  have hpos : 0 < (fPrime3 q₀).asIdeal.inertiaDeg Z3 := by
    by_contra h0
    have heq0 : (fPrime3 q₀).asIdeal.inertiaDeg Z3 = 0 := by omega
    rw [heq0, Nat.cast_zero, zero_mul] at hlog
    norm_num at hlog
  have hle2 : (fPrime3 q₀).asIdeal.inertiaDeg Z3 ≤ 2 := by
    have h2' : ((fPrime3 q₀).asIdeal.inertiaDeg Z3 : ℤ) ∣ (2 : ℤ) := by rwa [dvd_neg] at hdvd2
    have := Int.le_of_dvd (by norm_num) h2'
    omega
  have h3mem : (3 : Z3) ∈ Ideal.under Z3 (fPrime3 q₀).asIdeal := by
    change algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) (3 : Z3) ∈ (fPrime3 q₀).asIdeal
    have hlt1 : (fPrime3 q₀).valuation (AdjoinRoot (q₀ : Q3[X]))
        (algebraMap Q3 (AdjoinRoot (q₀ : Q3[X])) 3) < 1 := by
      by_contra hge
      push Not at hge
      have h1 : (1 : ℤᵐ⁰) ≤ (fPrime3 q₀).valuation (AdjoinRoot (q₀ : Q3[X]))
          (algebraMap Q3 (AdjoinRoot (q₀ : Q3[X])) 3) ^
          (fPrime3 q₀).asIdeal.inertiaDeg Z3 := one_le_pow₀ hge
      rw [← hpow] at h1
      have hlt : exp (2 • (-1 : ℤ)) < (1 : ℤᵐ⁰) := by
        change exp (-2) < exp 0; exact exp_lt_exp.mpr (by norm_num)
      exact not_lt_of_ge h1 hlt
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem (fPrime3 q₀)
      (algebraMap Z3 (E3.ringOfIntegersFactor Z3 q₀) (3 : Z3))).mp hlt1
  obtain ⟨dZ, θO, hdZ_eq, hθsq⟩ := exists_integral_sqrt_d ρ q₀ hq₀ hd_sub2
  have hne1 : (fPrime3 q₀).asIdeal.inertiaDeg Z3 ≠ 1 :=
    inertiaDeg_q0_ne_one q₀ dZ θO (by rw [hdZ_eq]; exact hd_sub2) hθsq h3mem
  omega

private lemma four_dvd_log_q_eval (ρ : Q3) (hρ : E3.f.eval ρ = 0)
    (hρ42 : Valued.v (ρ - 42) ≤ exp (-5))
    (hd_sub2 : Valued.v (((ρ + 5) ^ 2 - 4 * (E3.a₄ + ρ * (ρ + 5))) / 81 - 2) < 1)
    (x y : Q3) (heq : E3.Equation x y) (_hfx : E3.f.eval x ≠ 0) :
    (4 : ℤ) ∣ log (Valued.v ((E3.fCofactor ρ).eval x)) := by
  set q : Q3[X] := E3.fCofactor ρ
  set u₁ : Q3 := ρ + 5
  set u₀ : Q3 := E3.a₄ + ρ * (ρ + 5)
  set d : Q3 := (u₁ ^ 2 - 4 * u₀) / 81
  have hq_eval : q.eval x = x ^ 2 + u₁ * x + u₀ := by
    simp only [q, WeierstrassCurve.Affine.fCofactor, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      E3_a2_eq, u₁, u₀]
    ring
  have hv_ρ_lt : Valued.v ρ < 1 := by
    have h42 : Valued.v (42 : Q3) < 1 := by simpa using valued_Q3_int_lt_one (n := 42) (by norm_num)
    have hsplit : ρ = (ρ - 42) + 42 := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (Valued.v.map_add _ _)
      (max_lt (lt_of_le_of_lt hρ42 (by change exp (-5) < exp 0; exact exp_lt_exp.mpr (by norm_num))) h42)
  have hv_ρ_le : Valued.v ρ ≤ 1 := le_of_lt hv_ρ_lt
  have hv_81 : Valued.v (81 : Q3) = exp (-4) := by
    have : (81 : Q3) = (3 : Q3) ^ 4 := by norm_num
    rw [this, map_pow, valued_Q3_three, ← exp_nsmul]; rfl
  have hno_sq_d : ∀ z : Q3, ¬ Valued.v (z ^ 2 - d) < 1 := fun z hlt ↦ by
    have hsplit : z ^ 2 - 2 = (z ^ 2 - d) + (d - 2) := by ring
    exact no_sq_sub_two_lt_one z (by
      rw [hsplit]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hlt hd_sub2))
  have hysq : E3.f.eval x = y ^ 2 := (E3.equation_iff_eval_f_eq_sq x y).mp heq
  have hfac : E3.f.eval x = (x - ρ) * q.eval x := by
    have := congrArg (eval x) (E3.f_eq_mul_of_eval_eq_zero hρ)
    rw [eval_mul, mul_comm] at this
    simpa [q] using this
  by_cases hx1 : Valued.v x ≤ 1
  · have hu1_sub2 : Valued.v (u₁ - 2) < 1 := by
      have hsplit : u₁ - 2 = ρ + (3 : Q3) := by dsimp only [u₁]; ring
      rw [hsplit]
      exact lt_of_le_of_lt (Valued.v.map_add _ _)
        (max_lt hv_ρ_lt (by rw [valued_Q3_three]; change exp (-1) < exp 0; exact exp_lt_exp.mpr (by norm_num)))
    have hu1_le : Valued.v u₁ ≤ 1 := by
      have hv2 : Valued.v (2 : Q3) = 1 := by simpa using valued_Q3_int_eq_one (n := 2) (by norm_num)
      have : u₁ = (u₁ - 2) + 2 := by ring
      rw [this]; exact le_trans (Valued.v.map_add _ _) (max_le (le_of_lt hu1_sub2) (by rw [hv2]))
    have hu0_sub1 : Valued.v (u₀ - 1) < 1 := by
      have ha4_sub1 : Valued.v (E3.a₄ - 1) < 1 := by
        rw [E3_a4_eq]
        have : ((-20555644225817083652508762176252556301867322902653588194515587713000 : ℤ) : Q3) - 1 =
            ((-20555644225817083652508762176252556301867322902653588194515587713001 : ℤ) : Q3) := by
          push_cast; norm_num
        rw [this]; exact valued_Q3_int_lt_one (by norm_num)
      have hsplit : u₀ - 1 = (E3.a₄ - 1) + ρ * u₁ := by dsimp only [u₀, u₁]; ring
      rw [hsplit]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha4_sub1 (by
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu1_le zero_le) (by rwa [mul_one])))
    by_cases hx2 : Valued.v (x - 2) < 1
    · have hv_xr_sub2 : Valued.v ((x - ρ) - 2) < 1 := by
        have hsplit : (x - ρ) - 2 = (x - 2) - ρ := by ring
        rw [hsplit]; exact lt_of_le_of_lt (Valued.v.map_sub _ _) (max_lt hx2 hv_ρ_lt)
      set t : Q3 := 2 * x + u₁
      have h4q : 4 * q.eval x = t ^ 2 - 81 * d := by
        have h81ne : (81 : Q3) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hv_81; exact WithZero.zero_ne_coe hv_81
        rw [hq_eval]; dsimp only [t, d]; field_simp; ring
      have hv4 : Valued.v (4 : Q3) = 1 := by simpa using valued_Q3_int_eq_one (n := 4) (by norm_num)
      have hv_d : Valued.v d = 1 := by
        have hv2 : Valued.v (2 : Q3) = 1 := by simpa using valued_Q3_int_eq_one (n := 2) (by norm_num)
        have hsplit : d = (d - 2) + 2 := by ring
        rw [hsplit, Valued.v.map_add_eq_of_lt_right (by rwa [hv2]), hv2]
      by_cases ht : Valued.v t ≤ exp (-2)
      · set s : Q3 := t / 9
        have hv9 : Valued.v (9 : Q3) = exp (-2) := by
          have : (9 : Q3) = (3 : Q3) ^ 2 := by norm_num
          rw [this, map_pow, valued_Q3_three, ← exp_nsmul]; rfl
        have hs_le : Valued.v s ≤ 1 := by
          rw [map_div₀, hv9]; exact div_le_one_of_le₀ ht zero_le
        have hs_sub_d_le : Valued.v (s ^ 2 - d) ≤ 1 :=
          le_trans (Valued.v.map_sub _ _) (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hs_le) (by rw [hv_d]))
        have hs_sub_d_eq : Valued.v (s ^ 2 - d) = 1 :=
          le_antisymm hs_sub_d_le (not_lt.mp (hno_sq_d s))
        have hq_eq : 4 * q.eval x = 81 * (s ^ 2 - d) := by
          rw [h4q]; dsimp only [s]
          have h9ne : (9 : Q3) ≠ 0 := by
            intro h0; rw [h0, map_zero] at hv9; exact WithZero.zero_ne_coe hv9
          have h81eq : (81 : Q3) = 9 ^ 2 := by norm_num
          rw [h81eq, div_pow]; field_simp
        have hvq : Valued.v (q.eval x) = exp (-4) := by
          have h := congrArg Valued.v hq_eq
          rw [map_mul, map_mul, hv4, one_mul, hv_81, hs_sub_d_eq, mul_one] at h
          exact h
        rw [hvq, log_exp]; exact ⟨-1, by norm_num⟩
      · exfalso
        push Not at ht
        have ht0 : t ≠ 0 := by
          intro h0; rw [h0, map_zero] at ht; exact not_lt_of_ge zero_le ht
        have h81d_lt : Valued.v (81 * d) < Valued.v (t ^ 2) := by
          rw [map_mul, hv_81, hv_d, mul_one, map_pow]
          have hsq : exp (-2) ^ 2 < Valued.v t ^ 2 := pow_lt_pow_left₀ ht zero_le (by norm_num)
          have hexp : (exp (-2) : ℤᵐ⁰) ^ 2 = exp (-4) := by rw [← exp_nsmul]; rfl
          rwa [hexp] at hsq
        have hratio : Valued.v (4 * q.eval x / t ^ 2 - 1) < 1 := by
          have hdiff : 4 * q.eval x / t ^ 2 - 1 = -(81 * d) / t ^ 2 := by
            rw [h4q]; field_simp; ring
          rw [hdiff, map_div₀, Valued.v.map_neg]
          have ht2_pos : (0 : ℤᵐ⁰) < Valued.v (t ^ 2) := lt_of_le_of_lt zero_le h81d_lt
          rw [div_lt_one₀ ht2_pos]
          exact h81d_lt
        have hsq2 : (2 * y / t) ^ 2 - 2 =
            ((x - ρ) - 2) + (x - ρ) * (4 * q.eval x / t ^ 2 - 1) := by
          have hy4 : (2 * y) ^ 2 = (x - ρ) * (4 * q.eval x) := by
            linear_combination -4 * hysq + 4 * hfac
          field_simp
          linear_combination hy4
        have hxr_le : Valued.v (x - ρ) ≤ 1 :=
          le_trans (Valued.v.map_sub _ _) (max_le hx1 hv_ρ_le)
        have hlt2 : Valued.v ((2 * y / t) ^ 2 - 2) < 1 := by
          rw [hsq2]
          refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hv_xr_sub2 ?_)
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxr_le zero_le) (by rwa [one_mul])
        exact no_sq_sub_two_lt_one (2 * y / t) hlt2
    · have hv_x2 : Valued.v (x - 2) = 1 := by
        have hv2 : Valued.v (2 : Q3) = 1 := by simpa using valued_Q3_int_eq_one (n := 2) (by norm_num)
        exact le_antisymm (le_trans (Valued.v.map_sub _ _) (max_le hx1 (by rw [hv2]))) (not_lt.mp hx2)
      have hq_diff : q.eval x - (x - 2) ^ 2 = x * (u₁ - 2) + (u₀ - 1) + 6 * x - 3 := by
        rw [hq_eval]; ring
      have hq_lt : Valued.v (q.eval x - (x - 2) ^ 2) < 1 := by
        rw [hq_diff]
        have ht1 : Valued.v (x * (u₁ - 2)) < 1 := by
          rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx1 zero_le) (by rwa [one_mul])
        have ht3 : Valued.v (6 * x) < 1 := by
          rw [map_mul]
          have h6 : Valued.v (6 : Q3) < 1 := by simpa using valued_Q3_int_lt_one (n := 6) (by norm_num)
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx1 zero_le) (by rwa [mul_one])
        have ht4 : Valued.v (3 : Q3) < 1 := by
          rw [valued_Q3_three]; change exp (-1) < exp 0; exact exp_lt_exp.mpr (by norm_num)
        exact lt_of_le_of_lt (Valued.v.map_sub _ _)
          (max_lt (lt_of_le_of_lt (Valued.v.map_add _ _)
            (max_lt (lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ht1 hu0_sub1)) ht3)) ht4)
      have hvq : Valued.v (q.eval x) = 1 := by
        have hsq : Valued.v ((x - 2) ^ 2) = 1 := by rw [map_pow, hv_x2, one_pow]
        have hre : q.eval x = (q.eval x - (x - 2) ^ 2) + (x - 2) ^ 2 := by ring
        rw [hre, Valued.v.map_add_eq_of_lt_right (by rwa [hsq]), hsq]
      rw [hvq, log_one]; exact dvd_zero 4
  · push Not at hx1
    have hv_xr : Valued.v (x - ρ) = Valued.v x := by
      rw [sub_eq_add_neg, Valued.v.map_add_eq_of_lt_left (by rw [Valued.v.map_neg]; exact lt_of_le_of_lt hv_ρ_le hx1)]
    have hu1_le : Valued.v u₁ ≤ 1 := by
      have h5 : Valued.v (5 : Q3) ≤ 1 := by
        simpa using (valued_Q3_int 5).symm ▸ Elkies28.valuation_intCast_le_one 3 5
      exact le_trans (Valued.v.map_add _ _) (max_le hv_ρ_le h5)
    have hu0_le : Valued.v u₀ ≤ 1 := by
      have ha4_le : Valued.v E3.a₄ ≤ 1 := by
        rw [E3_a4_eq, valued_Q3_int]; exact Elkies28.valuation_intCast_le_one 3 _
      exact le_trans (Valued.v.map_add _ _)
        (max_le ha4_le (by rw [map_mul]; exact le_trans (mul_le_mul_of_nonneg_left hu1_le zero_le) (by rwa [mul_one])))
    have hv_q : Valued.v (q.eval x) = Valued.v x ^ 2 := by
      rw [hq_eval]
      have hx2 : Valued.v x < Valued.v (x ^ 2) := by
        rw [map_pow, sq]; exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hx1) hx1
      have h1 : Valued.v (u₁ * x) < Valued.v (x ^ 2) := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu1_le zero_le) (by rwa [one_mul])
      have h0 : Valued.v u₀ < Valued.v (x ^ 2) := lt_of_le_of_lt hu0_le (lt_trans hx1 hx2)
      rw [add_assoc, Valued.v.map_add_eq_of_lt_left (lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt h1 h0)),
        map_pow]
    have hvy : Valued.v y ^ 2 = Valued.v x ^ 3 := by
      have h := congrArg Valued.v hysq
      rw [hfac, map_mul, map_pow, hv_xr, hv_q] at h
      rw [← h, ← pow_succ']
    have hlog := congrArg WithZero.log hvy
    rw [log_pow, log_pow, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hlog
    have h2x : (2 : ℤ) ∣ log (Valued.v x) := ⟨log (Valued.v y) - log (Valued.v x), by linarith⟩
    obtain ⟨k, hk⟩ := h2x
    rw [hv_q, log_pow, nsmul_eq_mul, Nat.cast_ofNat, hk]
    exact ⟨k, by ring⟩

theorem range_μ_le_unramified_3 [DecidableEq Q3] :
    (μ (W := E3)).range ≤ E3.selmerGroupA Z3 ∅ := by
  obtain ⟨ρ, hρ, hρ', hρ42⟩ := exists_rho3
  set q : Q3[X] := E3.fCofactor ρ
  set u₁ : Q3 := ρ + 5
  set u₀ : Q3 := E3.a₄ + ρ * (ρ + 5)
  set disc : Q3 := u₁ ^ 2 - 4 * u₀
  set d : Q3 := disc / 81
  have hv_ρ_le : Valued.v ρ ≤ 1 := by
    have h42 : Valued.v (42 : Q3) ≤ 1 := by
      simpa using (valued_Q3_int 42).symm ▸ Elkies28.valuation_intCast_le_one 3 42
    have hsplit : ρ = (ρ - 42) + 42 := by ring
    rw [hsplit]
    exact le_trans (Valued.v.map_add _ _) (max_le (le_trans hρ42 (by change exp (-5) ≤ exp 0; exact exp_le_exp.mpr (by norm_num))) h42)
  have hv_81 : Valued.v (81 : Q3) = exp (-4) := by
    have : (81 : Q3) = (3 : Q3) ^ 4 := by norm_num
    rw [this, map_pow, valued_Q3_three, ← exp_nsmul]; rfl
  have hd_sub2 : Valued.v (d - 2) < 1 := by
    have h162 : disc - 162 = (ρ - 42) * (-3 * ρ - 136) +
        (((42 + 5 : ℤ) ^ 2 - 4 * (-20555644225817083652508762176252556301867322902653588194515587713000 + 42 * (42 + 5)) - 162 : ℤ) : Q3) := by
      simp only [disc, u₁, u₀, E3_a4_eq]; push_cast; ring
    have hv_t1 : Valued.v ((ρ - 42) * (-3 * ρ - 136)) ≤ exp (-5) := by
      rw [map_mul]
      have hle : Valued.v (-3 * ρ - 136) ≤ 1 := by
        have h3ρ : Valued.v (-3 * ρ) ≤ 1 := by
          rw [map_mul, Valued.v.map_neg, valued_Q3_three]
          exact le_trans (mul_le_mul_of_nonneg_left hv_ρ_le zero_le)
            (by rw [mul_one]; change exp (-1) ≤ exp 0; exact exp_le_exp.mpr (by norm_num))
        have h136 : Valued.v (136 : Q3) ≤ 1 := by
          simpa using (valued_Q3_int 136).symm ▸ Elkies28.valuation_intCast_le_one 3 136
        exact le_trans (Valued.v.map_sub _ _) (max_le h3ρ h136)
      exact le_trans (mul_le_mul_of_nonneg_left hle zero_le) (by rwa [mul_one])
    have hv_t2 : Valued.v ((((42 + 5 : ℤ) ^ 2 - 4 * (-20555644225817083652508762176252556301867322902653588194515587713000 + 42 * (42 + 5)) - 162 : ℤ) : Q3)) ≤ exp (-5) :=
      valued_Q3_three_pow_le (by norm_num)
    have hv_disc : Valued.v (disc - 162) ≤ exp (-5) := by
      rw [h162]; exact le_trans (Valued.v.map_add _ _) (max_le hv_t1 hv_t2)
    have hd_eq : d - 2 = (disc - 162) / 81 := by
      have h81ne : (81 : Q3) ≠ 0 := by
        intro h0; rw [h0, map_zero] at hv_81; exact WithZero.zero_ne_coe hv_81
      dsimp only [d]; field_simp; ring
    rw [hd_eq, map_div₀, hv_81]
    have hdiv : Valued.v (disc - 162) / exp (-4) ≤ exp (-5) / exp (-4) :=
      div_le_div_of_nonneg_right hv_disc zero_le
    refine lt_of_le_of_lt hdiv ?_
    rw [← exp_sub]
    change exp (-5 - -4) < exp 0
    exact exp_lt_exp.mpr (by norm_num)
  have hno_sq_d : ∀ z : Q3, ¬ Valued.v (z ^ 2 - d) < 1 := fun z hlt ↦ by
    have hsplit : z ^ 2 - 2 = (z ^ 2 - d) + (d - 2) := by ring
    exact no_sq_sub_two_lt_one z (by
      rw [hsplit]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hlt hd_sub2))
  have hq_irred : Irreducible q := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_fCofactor]; decide) ?_
    intro x hx
    have hx' : x ^ 2 + u₁ * x + u₀ = 0 := by
      have hqe : q.eval x = x ^ 2 + u₁ * x + u₀ := by
        simp only [q, WeierstrassCurve.Affine.fCofactor, eval_add, eval_mul, eval_pow, eval_X, eval_C, E3_a2_eq, u₁, u₀]; ring
      rwa [← hqe]
    have hsq : ((2 * x + u₁) / 9) ^ 2 - d = 0 := by
      dsimp only [d, disc]
      have h81eq : (81 : Q3) = 9 ^ 2 := by norm_num
      rw [h81eq, div_pow, ← sub_div, div_eq_zero_iff]
      left; linear_combination 4 * hx'
    exact hno_sq_d ((2 * x + u₁) / 9) (by rw [hsq, map_zero]; exact zero_lt_one)
  let q₀ : E3.f.Factors := ⟨q, E3.monic_fCofactor ρ, hq_irred, ⟨X - C ρ, E3.f_eq_mul_of_eval_eq_zero hρ⟩⟩
  let q₁ : E3.f.Factors := ⟨X - C ρ, monic_X_sub_C ρ, irreducible_X_sub_C ρ,
    ⟨q, by rw [mul_comm]; exact E3.f_eq_mul_of_eval_eq_zero hρ⟩⟩
  have : Fact (Irreducible (q₀ : Q3[X])) := ⟨q₀.irreducible⟩
  have : Fact (Irreducible (q₁ : Q3[X])) := ⟨q₁.irreducible⟩
  have : IsDedekindDomain (E3.ringOfIntegersFactor Z3 q₀) :=
    E3.isDedekindDomain_ringOfIntegersFactor Z3 q₀
  have : IsDedekindDomain (E3.ringOfIntegersFactor Z3 q₁) :=
    E3.isDedekindDomain_ringOfIntegersFactor Z3 q₁
  have : IsFractionRing (E3.ringOfIntegersFactor Z3 q₀) (AdjoinRoot (q₀ : Q3[X])) :=
    isFractionRing_ringOfIntegersFactor (W := E3) Z3 q₀
  have : IsFractionRing (E3.ringOfIntegersFactor Z3 q₁) (AdjoinRoot (q₁ : Q3[X])) :=
    isFractionRing_ringOfIntegersFactor (W := E3) Z3 q₁
  have hfac_cases : ∀ r : E3.f.Factors, r = q₁ ∨ r = q₀ := fun r ↦ by
    by_cases hr : (r : Q3[X]) = X - C ρ
    · exact .inl (Subtype.ext hr)
    · right
      have hdvd := E3.dvd_fCofactor_of_ne hρ r hr
      exact Subtype.ext (eq_of_monic_of_associated r.monic (E3.monic_fCofactor ρ)
        (r.irreducible.associated_of_dvd hq_irred hdvd))
  have hinertia : (fPrime3 q₀).asIdeal.inertiaDeg Z3 = 2 :=
    inertiaDeg_q0_eq_two ρ q₀ rfl hd_sub2
  have hin1 : (fPrime3 q₁).asIdeal.inertiaDeg Z3 = 1 := by
    have : Fact (Irreducible (q₁ : Q3[X])) := ⟨q₁.irreducible⟩
    have : FiniteDimensional Q3 (AdjoinRoot (q₁ : Q3[X])) := (AdjoinRoot.powerBasis' q₁.monic).finite
    have : Algebra.IsAlgebraic Q3 (AdjoinRoot (q₁ : Q3[X])) := .of_finite ..
    have : CharZero Q3 := charZero_of_injective_algebraMap (algebraMap ℚ Q3).injective
    have : Algebra.IsSeparable Q3 (AdjoinRoot (q₁ : Q3[X])) := inferInstance
    have : IsDedekindDomain (E3.ringOfIntegersFactor Z3 q₁) :=
      E3.isDedekindDomain_ringOfIntegersFactor Z3 q₁
    have : IsFractionRing (E3.ringOfIntegersFactor Z3 q₁) (AdjoinRoot (q₁ : Q3[X])) :=
      isFractionRing_ringOfIntegersFactor (W := E3) Z3 q₁
    have hv3 := valued_Q3_three
    have h3ne : (3 : Q3) ≠ 0 := by
      intro hz; rw [hz, map_zero] at hv3; exact WithZero.zero_ne_coe hv3
    have hz0 : (algebraMap Q3 (AdjoinRoot (q₁ : Q3[X])) 3) ≠ 0 := by
      intro hz; exact h3ne ((algebraMap Q3 (AdjoinRoot (q₁ : Q3[X]))).injective (by simp at hz))
    have hfin1 : Module.finrank Q3 (AdjoinRoot (q₁ : Q3[X])) = 1 := by
      rw [AdjoinRoot.finrank_eq_natDegree q₁.ne_zero]; exact natDegree_X_sub_C ρ
    have hp := valued_norm_projFactor3 q₁ (fPrime3 q₁) hz0
    rw [Algebra.norm_algebraMap, hfin1, pow_one, hv3] at hp
    have hl := congrArg WithZero.log hp.symm
    rw [log_pow, log_exp, nsmul_eq_mul] at hl
    have hd1 : ((fPrime3 q₁).asIdeal.inertiaDeg Z3 : ℤ) ∣ (1 : ℤ) :=
      ⟨-log ((fPrime3 q₁).valuation (AdjoinRoot (q₁ : Q3[X])) (algebraMap Q3 (AdjoinRoot (q₁ : Q3[X])) 3)),
        by linarith⟩
    have := Int.le_of_dvd (by norm_num) hd1
    have hpos : 0 < (fPrime3 q₁).asIdeal.inertiaDeg Z3 := by
      by_contra h0; have : (fPrime3 q₁).asIdeal.inertiaDeg Z3 = 0 := by omega
      rw [this, Nat.cast_zero, zero_mul] at hl; norm_num at hl
    omega
  intro m hm
  obtain ⟨P, rfl⟩ := hm
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some]
    have hlog_coe : ∀ z : Multiplicative ℤ, log (z : ℤᵐ⁰) = Multiplicative.toAdd z :=
      fun z ↦ log_exp (Multiplicative.toAdd z)
    rcases eq_or_ne (E3.f.eval x) 0 with hx | hx
    · have hxeq : x = ρ := by
        have hfac : (x - ρ) * q.eval x = 0 := by
          have := congrArg (eval x) (E3.f_eq_mul_of_eval_eq_zero hρ)
          rw [hx, eval_mul, mul_comm] at this; simpa [q] using this.symm
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact sub_eq_zero.mp h0
        · exfalso
          obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr h0
          have hdeg : r.natDegree = 1 := by
            have := congrArg natDegree hr
            rw [natDegree_fCofactor, natDegree_mul (X_sub_C_ne_zero x) (by
              intro hr0; rw [hr0, mul_zero] at hr; exact hq_irred.ne_zero hr), natDegree_X_sub_C] at this
            omega
          rcases hq_irred.isUnit_or_isUnit hr with hu | hu
          · exact (irreducible_X_sub_C x).not_isUnit hu
          · exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
      subst x
      rw [μX_of_eval_f_eq_zero hx, E3.mem_selmerGroupA_unit_iff]
      intro r w _
      rw [eq_fPrime3 w (fPrime3 r)]
      set u := (Units.map (AdjoinRoot.projFactor E3.f_ne_zero E3.squarefree_f r).toMonoidHom)
        (E3.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit
      have hval_eq : log ((fPrime3 r).valuation (AdjoinRoot (r : Q3[X])) (u : AdjoinRoot (r : Q3[X]))) =
          Multiplicative.toAdd ((fPrime3 r).valuationOfNeZero u) := by
        rw [← (fPrime3 r).valuationOfNeZero_eq u, hlog_coe]
      rw [← hval_eq]
      have hu_ne : (u : AdjoinRoot (r : Q3[X])) ≠ 0 := u.ne_zero
      rcases hfac_cases r with rfl | rfl
      · have hproj : (u : AdjoinRoot (q₁ : Q3[X])) =
            algebraMap Q3 (AdjoinRoot (q₁ : Q3[X])) ((derivative E3.f).eval ρ) := by
          change AdjoinRoot.projFactor E3.f_ne_zero E3.squarefree_f q₁
            (AdjoinRoot.mk E3.f (C ρ - X + E3.fCofactor ρ)) = _
          rw [AdjoinRoot.projFactor_mk, map_add]
          have h1 : AdjoinRoot.mk (q₁ : Q3[X]) (C ρ - X) = 0 := by
            have : (C ρ - X : Q3[X]) = -(q₁ : Q3[X]) := by change C ρ - X = -(X - C ρ); ring
            rw [this, map_neg, AdjoinRoot.mk_self, neg_zero]
          have h2 : (E3.fCofactor ρ).eval ρ = (derivative E3.f).eval ρ := by
            simp only [WeierstrassCurve.Affine.fCofactor, WeierstrassCurve.Affine.f, derivative_add,
              derivative_mul, derivative_pow, derivative_X, derivative_C, eval_add, eval_mul,
              eval_pow, eval_X, eval_C, eval_one, eval_zero, Nat.cast_ofNat]
            ring
          rw [h1, zero_add]
          obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr (show (E3.fCofactor ρ - C ((E3.fCofactor ρ).eval ρ)).IsRoot ρ by simp)
          have hsub : AdjoinRoot.mk (q₁ : Q3[X]) (E3.fCofactor ρ - C ((E3.fCofactor ρ).eval ρ)) = 0 := by
            rw [hs, map_mul]; change AdjoinRoot.mk (q₁ : Q3[X]) (q₁ : Q3[X]) * _ = 0
            rw [AdjoinRoot.mk_self, zero_mul]
          rw [map_sub] at hsub
          rw [sub_eq_zero.mp hsub, h2]; rfl
        have hnorm := valued_norm_projFactor3 q₁ (fPrime3 q₁) hu_ne
        have hfin1 : Module.finrank Q3 (AdjoinRoot (q₁ : Q3[X])) = 1 := by
          rw [AdjoinRoot.finrank_eq_natDegree q₁.ne_zero]; exact natDegree_X_sub_C ρ
        rw [hproj, Algebra.norm_algebraMap, hfin1, pow_one, hρ', hin1, pow_one] at hnorm
        rw [hproj, ← hnorm, log_one]; exact dvd_zero 2
      · have hproj : (u : AdjoinRoot (q₀ : Q3[X])) = AdjoinRoot.mk (q₀ : Q3[X]) (C ρ - X) := by
          change AdjoinRoot.projFactor E3.f_ne_zero E3.squarefree_f q₀
            (AdjoinRoot.mk E3.f (C ρ - X + E3.fCofactor ρ)) = _
          rw [AdjoinRoot.projFactor_mk, map_add]
          change _ + AdjoinRoot.mk (q₀ : Q3[X]) (q₀ : Q3[X]) = _
          rw [AdjoinRoot.mk_self, add_zero]
        have hnorm_val : Algebra.norm Q3 (u : AdjoinRoot (q₀ : Q3[X])) = (derivative E3.f).eval ρ := by
          have h1 := AdjoinRoot.norm_projFactor_mk_C_sub_X E3.f_ne_zero E3.squarefree_f q₀ ρ
          rw [AdjoinRoot.projFactor_mk] at h1
          rw [hproj, h1]
          change (E3.fCofactor ρ).eval ρ = (derivative E3.f).eval ρ
          simp only [WeierstrassCurve.Affine.fCofactor, WeierstrassCurve.Affine.f, derivative_add,
            derivative_mul, derivative_pow, derivative_X, derivative_C, eval_add, eval_mul,
            eval_pow, eval_X, eval_C, eval_one, eval_zero, Nat.cast_ofNat]
          ring
        have hpow := valued_norm_projFactor3 q₀ (fPrime3 q₀) hu_ne
        rw [hnorm_val, hρ', hinertia] at hpow
        have hlog := congrArg WithZero.log hpow.symm
        rw [log_pow, log_one, nsmul_eq_mul, Nat.cast_ofNat] at hlog
        have hl0 : log ((fPrime3 q₀).valuation (AdjoinRoot (q₀ : Q3[X])) (u : AdjoinRoot (q₀ : Q3[X]))) = 0 := by
          linarith
        rw [hl0]; exact dvd_zero 2
    · rw [μX_of_eval_f_ne_zero hx, E3.mem_selmerGroupA_unit_iff]
      intro r w _
      rw [eq_fPrime3 w (fPrime3 r)]
      set u := (Units.map (AdjoinRoot.projFactor E3.f_ne_zero E3.squarefree_f r).toMonoidHom)
        (E3.isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit
      have hval_eq : log ((fPrime3 r).valuation (AdjoinRoot (r : Q3[X])) (u : AdjoinRoot (r : Q3[X]))) =
          Multiplicative.toAdd ((fPrime3 r).valuationOfNeZero u) := by
        rw [← (fPrime3 r).valuationOfNeZero_eq u, hlog_coe]
      rw [← hval_eq]
      have hu_ne : (u : AdjoinRoot (r : Q3[X])) ≠ 0 := u.ne_zero
      have hnorm_u : Algebra.norm Q3 (u : AdjoinRoot (r : Q3[X])) = (r : Q3[X]).eval x :=
        AdjoinRoot.norm_projFactor_mk_C_sub_X E3.f_ne_zero E3.squarefree_f r x
      have h4 := four_dvd_log_q_eval ρ hρ hρ42 hd_sub2 x y h.1 hx
      rcases hfac_cases r with rfl | rfl
      · have hpow := valued_norm_projFactor3 q₁ (fPrime3 q₁) hu_ne
        rw [hnorm_u, hin1, pow_one] at hpow
        have hlog_u : log ((fPrime3 q₁).valuation (AdjoinRoot (q₁ : Q3[X])) (u : AdjoinRoot (q₁ : Q3[X]))) =
            log (Valued.v (x - ρ)) := by
          have : (q₁ : Q3[X]).eval x = x - ρ := by change (X - C ρ).eval x = x - ρ; simp
          rw [this] at hpow; exact congrArg WithZero.log hpow.symm
        rw [hlog_u]
        have hysq : E3.f.eval x = y ^ 2 := (E3.equation_iff_eval_f_eq_sq x y).mp h.1
        have hfac : E3.f.eval x = (x - ρ) * q.eval x := by
          have := congrArg (eval x) (E3.f_eq_mul_of_eval_eq_zero hρ)
          rw [eval_mul, mul_comm] at this; simpa [q] using this
        have hvy : Valued.v (x - ρ) * Valued.v (q.eval x) = Valued.v y ^ 2 := by
          rw [← map_mul, ← hfac, hysq, map_pow]
        have hxr_ne : Valued.v (x - ρ) ≠ 0 :=
          Valued.v.ne_zero_iff.mpr (fun h0 ↦ hx (by rw [hfac, h0, zero_mul]))
        have hq_ne : Valued.v (q.eval x) ≠ 0 :=
          Valued.v.ne_zero_iff.mpr (fun h0 ↦ hx (by rw [hfac, h0, mul_zero]))
        have hl := congrArg WithZero.log hvy
        rw [log_mul hxr_ne hq_ne, log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hl
        obtain ⟨k, hk⟩ := h4
        exact ⟨log (Valued.v y) - 2 * k, by linarith⟩
      · have hpow := valued_norm_projFactor3 q₀ (fPrime3 q₀) hu_ne
        rw [hnorm_u, hinertia] at hpow
        have hlog := congrArg WithZero.log hpow.symm
        rw [log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hlog
        obtain ⟨k, hk⟩ := h4
        exact ⟨k, by change (2 : ℤ) * _ = log (Valued.v (q.eval x)) at hlog; linarith⟩

end PrimeThree

theorem range_μ_le_unramified_2
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 2))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 2))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 2)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 2)) ∅ :=
  range_μ_le_unramified_of_root 2 1 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 11)
    (m := 1739095067227015714832346529228494886568219702774881136543112974433081433624590282098403599526340342937963831186787954222261198382320791166404783082811246844054415104849031013421809397895106875)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_3
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 3)) ∅) :=
  card_range_μ_le_two_mul_of_root 3 0 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_7
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 7)) ∅) :=
  card_range_μ_le_two_mul_of_root 7 0 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_11
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 11))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 11))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 11))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 11)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 11)) ∅) :=
  card_range_μ_le_two_mul_of_root 11 6 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem range_μ_le_unramified_13
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 13)) ∅ :=
  range_μ_le_unramified_of_root 13 0 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 2)
    (m := 39291305771186318733637156514823565306712651045010248243448300512622490536462327695736050025762550900480609378588174102642640897726386566255847793001039846606344905462417606449457161028239360000)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_19
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 19))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 19))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 19))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 19)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 19)) ∅) :=
  card_range_μ_le_two_mul_of_root 19 9 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_23
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 23))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 23))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 23))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 23)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 23)) ∅) :=
  card_range_μ_le_two_mul_of_root 23 18 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem range_μ_le_unramified_29
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 29))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 29))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 29)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 29)) ∅ :=
  range_μ_le_unramified_of_root 29 17 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 1)
    (m := 598162564832550815595897361673639182968767081243798027842660619223139217629042069668003002263949108675720484562882403013345937383226997718021751388196936642175145310749002433533080392375992320000)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_37
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 37))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 37))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 37))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 37)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 37)) ∅) :=
  card_range_μ_le_two_mul_of_root 37 24 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_41
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 41)) ∅) :=
  card_range_μ_le_two_mul_of_root 41 21 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_73
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 73))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 73))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 73))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 73)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 73)) ∅) :=
  card_range_μ_le_two_mul_of_root 73 49 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_131
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 131))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 131))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 131))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 131)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 131)) ∅) :=
  card_range_μ_le_two_mul_of_root 131 111 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_167
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 167))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 167))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 167))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 167)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 167)) ∅) :=
  card_range_μ_le_two_mul_of_root 167 73 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

open scoped Classical in
theorem card_selmerGroup₂_le
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Nat.card (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) ≤ 2 ^ 31 := by
  have key := E.card_selmerGroup₂_le_prod_mul_card_of_family (Finset.univ : Finset (Fin 14))
    badPlace exists_badPlace_eq_of_mem_discBadPrimes badIndex ?_
  · rw [prod_badIndex] at key
    refine key.trans ?_
    calc 2 ^ 9 * Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M)
        ≤ 2 ^ 9 * (4 * 2 ^ 20) :=
          Nat.mul_le_mul_left _ (card_selmerGroupA_empty_inf_ker_le.trans
            (Nat.mul_le_mul_left _ hcl))
      _ = 2 ^ 31 := by norm_num
  · intro i _
    fin_cases i
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_2
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_3
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_5
    · exact card_range_μ_le_7
    · exact card_range_μ_le_11
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_13
    · exact card_range_μ_le_19
    · exact card_range_μ_le_23
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_29
    · exact card_range_μ_le_37
    · exact card_range_μ_le_41
    · exact card_range_μ_le_73
    · exact card_range_μ_le_131
    · exact card_range_μ_le_167

open scoped Classical in
theorem finrank_E_le_31_of_cl2
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Module.finrank ℤ E.Point ≤ 31 := by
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
  have hpow : 2 ^ Module.finrank ℤ E.Point ≤ 2 ^ 31 :=
    (Nat.le_mul_of_pos_right _ hker).trans (h.trans (card_selmerGroup₂_le hcl))
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

theorem rank_le_31_of_cl2
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Module.finrank ℤ curve31.Point ≤ 31 := by
  rw [finrank_curve31_eq_finrank_E]
  exact finrank_E_le_31_of_cl2 hcl

end Conjectures.MathEncyclopedia.ExactRank31
