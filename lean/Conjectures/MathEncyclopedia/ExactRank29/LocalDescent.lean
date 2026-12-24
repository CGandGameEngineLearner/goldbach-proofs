import Mathlib
import Conjectures.MathEncyclopedia.ExactRank29.Defs
import Conjectures.MathEncyclopedia.ExactRank29.FieldDisc
import Conjectures.MathEncyclopedia.ExactRank28.Ideals
import Conjectures.MathEncyclopedia.ExactRank28.Descent
import Conjectures.MathEncyclopedia.ExactRank28.Selmer
import Conjectures.MathEncyclopedia.ExactRank28.Filtration
import Conjectures.MathEncyclopedia.ExactRank28.Henselian
import Conjectures.MathEncyclopedia.ExactRank28.Upper

namespace Conjectures.MathEncyclopedia.ExactRank29

open Polynomial IsDedekindDomain NumberField WeierstrassCurve WeierstrassCurve.Affine WithZero

instance fact_prime_31_r29 : Fact (Nat.Prime 31) := ⟨by norm_num⟩
instance fact_prime_41_r29 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
instance fact_prime_43_r29 : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance fact_prime_61_r29 : Fact (Nat.Prime 61) := ⟨by norm_num⟩
instance fact_prime_241_r29 : Fact (Nat.Prime 241) := ⟨by norm_num⟩

noncomputable instance instUniqueFactors_r29 : Unique E.f.Factors :=
  Polynomial.Factors.unique irreducible_f E.monic_f

noncomputable def p₀ : E.f.Factors := ⟨E.f, E.monic_f, irreducible_f, dvd_rfl⟩

private lemma not_isSquare_neg_one_r29 : ¬ IsSquare (-1 : ℚ) := by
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
    (E.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅) (E.normM_neg_one_ne_one not_isSquare_neg_one_r29)
  have h2 := E.card_selmerGroupA_le_prod (𝓞 ℚ) ∅ Set.finite_empty
  rw [Fintype.prod_unique, show (default : E.f.Factors) = p₀ from Subsingleton.elim _ _] at h2
  have h3 : Nat.card (E.selmerGroupFactor (𝓞 ℚ) ∅ p₀) ≤
      4 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} :=
    card_selmerGroupFactor_empty_le p₀ discr_neg
  omega

private lemma discr_f_E_eq_factor :
    E.f.discr =
      algebraMap (𝓞 ℚ) ℚ
        (-(2 ^ 27 * 3 ^ 7 * 5 ^ 7 * 7 ^ 4 * 11 ^ 5 * 13 ^ 3 * 17 ^ 4 * 31 ^ 3 * 41 ^ 2 * 43 ^ 2 * 61 ^ 2 * 241 ^ 2)) *
      algebraMap (𝓞 ℚ) ℚ (233 * 4139 * (p1 : 𝓞 ℚ) * (p2 : 𝓞 ℚ) * (p3 : 𝓞 ℚ)) := by
  rw [discr_f_E, discG_factorisation]
  simp only [map_neg, map_mul, map_pow, map_ofNat, map_natCast, Int.cast_mul, Int.cast_neg,
    Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]

private lemma squarefree_cofactor29_ringOfIntegers :
    Squarefree (233 * 4139 * (p1 : 𝓞 ℚ) * (p2 : 𝓞 ℚ) * (p3 : 𝓞 ℚ)) := by
  have h := squarefree_cofactor29_int.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ).toMulEquiv
  simpa only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_mul, map_ofNat,
    map_natCast] using h

def badPrimeList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 31, 41, 43, 61, 241]

private lemma bad_part_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ∀ q ∈ badPrimeList, (q : 𝓞 ℚ) ∉ v.asIdeal) :
    (-(2 ^ 27 * 3 ^ 7 * 5 ^ 7 * 7 ^ 4 * 11 ^ 5 * 13 ^ 3 * 17 ^ 4 * 31 ^ 3 * 41 ^ 2 * 43 ^ 2 * 61 ^ 2 * 241 ^ 2) : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [Ideal.neg_mem_iff]
  have hpow : ∀ (q e : ℕ), q ∈ badPrimeList → ((q : 𝓞 ℚ) ^ e) ∉ v.asIdeal :=
    fun q e hq hm ↦ hv q hq (v.isPrime.mem_of_pow_mem e hm)
  have hmul : ∀ {a b : 𝓞 ℚ}, a ∉ v.asIdeal → b ∉ v.asIdeal → a * b ∉ v.asIdeal :=
    fun ha hb hab ↦ (v.isPrime.mem_or_mem hab).elim ha hb
  intro h
  refine hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
    (hpow 2 27 (by simp [badPrimeList])) (hpow 3 7 (by simp [badPrimeList])))
    (hpow 5 7 (by simp [badPrimeList]))) (hpow 7 4 (by simp [badPrimeList])))
    (hpow 11 5 (by simp [badPrimeList]))) (hpow 13 3 (by simp [badPrimeList])))
    (hpow 17 4 (by simp [badPrimeList]))) (hpow 31 3 (by simp [badPrimeList])))
    (hpow 41 2 (by simp [badPrimeList]))) (hpow 43 2 (by simp [badPrimeList])))
    (hpow 61 2 (by simp [badPrimeList]))) (hpow 241 2 (by simp [badPrimeList])) ?_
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
      (v.notMem_pow_two_of_squarefree squarefree_cofactor29_ringOfIntegers)
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₂ = algebraMap (𝓞 ℚ) ℚ 1 by rw [map_one]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₄ = algebraMap (𝓞 ℚ) ℚ
      (-432098931866094755494954434324759260556288873949381727275798160) by
        rw [map_neg, map_ofNat]; rfl]
    exact v.valuation_le_one _
  · refine absurd hd (not_lt.mpr ?_)
    rw [show E.a₆ = algebraMap (𝓞 ℚ) ℚ
      3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 by
        rw [map_ofNat]; rfl]
    exact v.valuation_le_one _

noncomputable def badPlace : Fin 12 → HeightOneSpectrum (𝓞 ℚ) :=
  ![Elkies28.vp 2, Elkies28.vp 3, Elkies28.vp 5, Elkies28.vp 7, Elkies28.vp 11, Elkies28.vp 13,
    Elkies28.vp 17, Elkies28.vp 31, Elkies28.vp 41, Elkies28.vp 43, Elkies28.vp 61, Elkies28.vp 241]

def badIndex : Fin 12 → ℕ := ![1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2]

lemma prod_badIndex : ∏ i : Fin 12, badIndex i = 2 ^ 6 := by
  decide

theorem exists_badPlace_eq_of_mem_discBadPrimes (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∈ E.discBadPrimes (𝓞 ℚ)) :
    ∃ i ∈ (Finset.univ : Finset (Fin 12)), badPlace i = v := by
  obtain ⟨p, hp, rfl⟩ := Elkies28.exists_eq_vp v
  have hex : ∃ q ∈ badPrimeList, (q : 𝓞 ℚ) ∈ (Elkies28.vp p).asIdeal := by
    by_contra h
    push Not at h
    exact notMem_discBadPrimes (Elkies28.vp p) h hv
  obtain ⟨q, hq, hmem⟩ := hex
  have hdvd : p ∣ q := (Elkies28.natCast_mem_vp_iff p q).mp hmem
  simp only [badPrimeList, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private lemma gZ_eval (a : ℤ) :
    gZ.eval a = a ^ 3 + a ^ 2
      - 432098931866094755494954434324759260556288873949381727275798160 * a
      + 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 := by
  unfold gZ
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]

private lemma gZ_derivative_eval (a : ℤ) :
    (derivative gZ).eval a =
      3 * a ^ 2 + 2 * a - 432098931866094755494954434324759260556288873949381727275798160 := by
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
      (-432098931866094755494954434324759260556288873949381727275798160)
    have e : ((-432098931866094755494954434324759260556288873949381727275798160 : ℤ) : ℚ) = E.a₄ := by
      rw [show E.a₄ = -432098931866094755494954434324759260556288873949381727275798160 from rfl]
      norm_num
    rw [e] at h
    exact h
  · have h := Elkies28.valuation_intCast_le_one p
      3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808
    have e : ((3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 : ℤ) : ℚ) = E.a₆ := by
      rw [show E.a₆ = 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 from rfl]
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

theorem range_μ_le_unramified_2
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 2))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 2))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 2)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 2)) ∅ :=
  range_μ_le_unramified_of_root 2 1 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 13)
    (m := -111606706398353377920632926073204432722502440014248806414401070562630235936477221744584064323371850575388773434191607455870589145847203691531566953577854959777332051153168877265625)
    (by unfold discG; norm_num) (by norm_num)

theorem range_μ_le_unramified_3
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 3)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 3)) ∅ :=
  range_μ_le_unramified_of_root 3 0 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 3)
    (m := -6849382058687724428730094037282789501391464093812877194171348043751217179468644273575797630767639269951611288085941961314499651201221908838856770365386906179627294836469184593920000000)
    (by unfold discG; norm_num) (by norm_num)

theorem range_μ_le_unramified_5
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 5)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 5)) ∅ :=
  range_μ_le_unramified_of_root 5 2 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 3)
    (m := -191738861598080682568098760442079496186152089256560159022755048597554073235173440336771448556656986667317425754162624888253577435866525627271420886900494896830014640734183765848358912)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_7
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 7)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 7)) ∅) :=
  card_range_μ_le_two_mul_of_root 7 6 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem range_μ_le_unramified_11
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 11))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 11))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 11)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 11)) ∅ :=
  range_μ_le_unramified_of_root 11 0 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 2)
    (m := -93011521582294138661869318784344466284239973506335026939619984797883353543274646082981598490470888621518487231025917686911666100658004698080606496011208647042520032830333911040000000)
    (by unfold discG; norm_num) (by norm_num)

theorem range_μ_le_unramified_13
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 13)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 13)) ∅ :=
  range_μ_le_unramified_of_root 13 2 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 1)
    (m := -6818205991056009706705833254227337569204884830755012482318041953429181598314940840377910522753221248695573002751003672915252952743319214670268437318662341290325395451687804600320000000)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_17
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 17))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 17))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 17))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 17)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 17)) ∅) :=
  card_range_μ_le_two_mul_of_root 17 8 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem range_μ_le_unramified_31
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 31))] :
    (μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 31))))).range ≤
      (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 31)))).selmerGroupA
        (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 31)) ∅ :=
  range_μ_le_unramified_of_root 31 19 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num) (k := 1)
    (m := -502822951977108970012175343544609467273442716698625840812753454791175588986537042271500433637300764774065116546740796528978910985769941077190418475012626760257960249986845245440000000)
    (by unfold discG; norm_num) (by norm_num)

theorem card_range_μ_le_41
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 41)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 41)) ∅) :=
  card_range_μ_le_two_mul_of_root 41 32 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_43
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 43))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 43))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 43))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 43)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 43)) ∅) :=
  card_range_μ_le_two_mul_of_root 43 3 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_61
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 61))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 61))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 61))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 61)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 61)) ∅) :=
  card_range_μ_le_two_mul_of_root 61 55 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

theorem card_range_μ_le_241
    [DecidableEq (HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 241))] :
    Nat.card ↥(μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 241))))).range ≤
      2 * Nat.card ↥((μ (W := WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 241))))).range ⊓
        (WeierstrassCurve.toAffine (E⁄(HeightOneSpectrum.adicCompletion ℚ (Elkies28.vp 241)))).selmerGroupA
          (HeightOneSpectrum.adicCompletionIntegers ℚ (Elkies28.vp 241)) ∅) :=
  card_range_μ_le_two_mul_of_root 241 26 (by rw [gZ_eval]; norm_num)
    (by rw [gZ_derivative_eval]; norm_num)

open scoped Classical in
theorem card_selmerGroup₂_le
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 22) :
    Nat.card (E.selmerGroup₂ (𝓞 ℚ) (fun v : InfinitePlace ℚ ↦ v.Completion)) ≤ 2 ^ 29 := by
  have key := E.card_selmerGroup₂_le_prod_mul_card_of_family (Finset.univ : Finset (Fin 12))
    badPlace exists_badPlace_eq_of_mem_discBadPrimes badIndex ?_
  · rw [prod_badIndex] at key
    refine key.trans ?_
    calc 2 ^ 6 * Nat.card (E.selmerGroupA (𝓞 ℚ) ∅ ⊓ (normM (W := E)).ker : Subgroup E.M)
        ≤ 2 ^ 6 * (2 * 2 ^ 22) :=
          Nat.mul_le_mul_left _ (card_selmerGroupA_empty_inf_ker_le.trans
            (Nat.mul_le_mul_left _ hcl))
      _ = 2 ^ 29 := by norm_num
  · intro i _
    fin_cases i
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_2
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_3
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_5
    · exact card_range_μ_le_7
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_11
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_13
    · exact card_range_μ_le_17
    · exact card_le_one_mul_card_inf_of_le range_μ_le_unramified_31
    · exact card_range_μ_le_41
    · exact card_range_μ_le_43
    · exact card_range_μ_le_61
    · exact card_range_μ_le_241

open scoped Classical in
theorem finrank_E_le_29_of_cl2
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 22) :
    Module.finrank ℤ E.Point ≤ 29 := by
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
  have hpow : 2 ^ Module.finrank ℤ E.Point ≤ 2 ^ 29 :=
    (Nat.le_mul_of_pos_right _ hker).trans (h.trans (card_selmerGroup₂_le hcl))
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow

theorem rank_le_29_of_cl2
    (hcl : Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 22) :
    Module.finrank ℤ elkies29.Point ≤ 29 := by
  rw [finrank_elkies29_eq_finrank_E]
  exact finrank_E_le_29_of_cl2 hcl

end Conjectures.MathEncyclopedia.ExactRank29
