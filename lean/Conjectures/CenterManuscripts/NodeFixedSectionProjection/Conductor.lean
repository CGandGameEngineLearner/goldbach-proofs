import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.RationalDivisor

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

private lemma eval₂_C_X_coeff (i : Fin 2) (q : Polynomial K) (k : ℕ) :
    (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X i) q).coeff (Finsupp.single i k) =
      q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add r s hr hs => simp [Polynomial.eval₂_add, hr, hs]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      coeff_C_mul, X_pow_eq_monomial, coeff_monomial,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hke : m = k
    · subst hke; simp
    · have hne' : Finsupp.single i m ≠ Finsupp.single i k :=
        fun he => hke (by simpa using congrArg (fun g => g i) he)
      simp [hne', Ne.symm hke]

/-- An absolutely irreducible plane polynomial of total degree ≥ 2 has positive degree in X₀. -/
lemma degreeOf_zero_ne_zero_of_absq_deg {l : Input} (habs : absq l)
    (hd : 2 ≤ (poly l).totalDegree) : (polyK l).degreeOf 0 ≠ 0 := by
  intro h0
  let f : MvPolynomial (Fin 2) K := polyK l
  let p : Polynomial K := aeval ![0, Polynomial.X] f
  have hback : Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X 1) p = f := by
    dsimp only [p]
    conv_lhs => arg 3; rw [MvPolynomial.as_sum f, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum f]
    change (Polynomial.eval₂RingHom (C : K →+* MvPolynomial (Fin 2) K) (X 1)) (∑ _ ∈ _, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans h0.le)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      hm0, pow_zero, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      Polynomial.algebraMap_eq, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      hm0, pow_zero, one_mul]
  have hp_deg : p.natDegree = f.totalDegree := by
    apply le_antisymm
    · dsimp only [p]
      conv_lhs => rw [MvPolynomial.as_sum f, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
      have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans h0.le)
      have hmt : m 1 ≤ f.totalDegree := by
        have := le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hm0, zero_add] at this
      dsimp only [Function.comp_apply]
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        hm0, pow_zero, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; exact hmt)
    · refine Finset.sup_le fun m hm => ?_
      have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans h0.le)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hm0, zero_add]
      apply Polynomial.le_natDegree_of_ne_zero
      have hc : p.coeff (m 1) = f.coeff m := by
        have h1 := congrArg (fun q : MvPolynomial (Fin 2) K => q.coeff m) hback.symm
        have hm_eq : m = Finsupp.single (1 : Fin 2) (m 1) := Finsupp.ext fun i => by
          fin_cases i <;> simp [hm0]
        rw [hm_eq, eval₂_C_X_coeff 1 p (m 1)] at h1
        rw [← hm_eq] at h1; exact h1.symm
      rw [hc]; exact MvPolynomial.mem_support_iff.mp hm
  have hp_irr : Irreducible p := by
    refine ⟨?_, ?_⟩
    · intro hu
      have : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hp_deg, totalDegree_polyK] at this; omega
    · intro a b hab
      have hf_eq : f = Polynomial.eval₂ C (X 1) a * Polynomial.eval₂ C (X 1) b := by
        rw [← hback, hab, Polynomial.eval₂_mul]
      have hdeg_unit : ∀ q : Polynomial K,
          IsUnit (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X 1) q) → IsUnit q := by
        intro q hq
        have hq0 : q ≠ 0 := fun hz => hq.ne_zero (by simp [hz])
        have ht0 := (isUnit_iff_totalDegree_zero hq.ne_zero).mp hq
        have hdeg0 : q.natDegree = 0 := by
          by_contra hne
          have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
          have hc := eval₂_C_X_coeff 1 q q.natDegree
          have hm := le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact hlc))
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm
          simp at hm; omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (isUnit_iff_ne_zero.mpr (fun hz => hq0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hz, map_zero]))).map _
      rcases habs.isUnit_or_isUnit hf_eq with ha | hb
      · exact Or.inl (hdeg_unit a ha)
      · exact Or.inr (hdeg_unit b hb)
  have hd_ne : p.degree ≠ 0 := fun h0 => by
    have : p.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
    rw [hp_deg, totalDegree_polyK] at this; omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hd_ne
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  rcases hp_irr.isUnit_or_isUnit hq with hu | hq_u
  · exact Polynomial.not_isUnit_X_sub_C r hu
  · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_u
    have h1 := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_u.ne_zero,
      Polynomial.natDegree_X_sub_C, hq0, hp_deg, totalDegree_polyK] at h1
    omega

/-- An absolutely irreducible plane polynomial of total degree ≥ 2 has positive degree in X₁. -/
lemma degreeOf_one_ne_zero_of_absq_deg {l : Input} (habs : absq l)
    (hd : 2 ≤ (poly l).totalDegree) : (polyK l).degreeOf 1 ≠ 0 := by
  intro h0
  let f : MvPolynomial (Fin 2) K := polyK l
  let p : Polynomial K := aeval ![Polynomial.X, 0] f
  have hback : Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X 0) p = f := by
    dsimp only [p]
    conv_lhs => arg 3; rw [MvPolynomial.as_sum f, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum f]
    change (Polynomial.eval₂RingHom (C : K →+* MvPolynomial (Fin 2) K) (X 0)) (∑ _ ∈ _, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans h0.le)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      hm1, pow_zero, mul_one, Matrix.cons_val_zero,
      Polynomial.algebraMap_eq, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      hm1, pow_zero, mul_one]
  have hp_deg : p.natDegree = f.totalDegree := by
    apply le_antisymm
    · dsimp only [p]
      conv_lhs => rw [MvPolynomial.as_sum f, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
      have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans h0.le)
      have hmt : m 0 ≤ f.totalDegree := by
        have := le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hm1, add_zero] at this
      dsimp only [Function.comp_apply]
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        hm1, pow_zero, mul_one, Matrix.cons_val_zero, Polynomial.algebraMap_eq]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; exact hmt)
    · refine Finset.sup_le fun m hm => ?_
      have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans h0.le)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hm1, add_zero]
      apply Polynomial.le_natDegree_of_ne_zero
      have hc : p.coeff (m 0) = f.coeff m := by
        have h1 := congrArg (fun q : MvPolynomial (Fin 2) K => q.coeff m) hback.symm
        have hm_eq : m = Finsupp.single (0 : Fin 2) (m 0) := Finsupp.ext fun i => by
          fin_cases i <;> simp [hm1]
        rw [hm_eq, eval₂_C_X_coeff 0 p (m 0)] at h1
        rw [← hm_eq] at h1; exact h1.symm
      rw [hc]; exact MvPolynomial.mem_support_iff.mp hm
  have hp_irr : Irreducible p := by
    refine ⟨?_, ?_⟩
    · intro hu
      have : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hp_deg, totalDegree_polyK] at this; omega
    · intro a b hab
      have hf_eq : f = Polynomial.eval₂ C (X 0) a * Polynomial.eval₂ C (X 0) b := by
        rw [← hback, hab, Polynomial.eval₂_mul]
      have hdeg_unit : ∀ q : Polynomial K,
          IsUnit (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X 0) q) → IsUnit q := by
        intro q hq
        have hq0 : q ≠ 0 := fun hz => hq.ne_zero (by simp [hz])
        have ht0 := (isUnit_iff_totalDegree_zero hq.ne_zero).mp hq
        have hdeg0 : q.natDegree = 0 := by
          by_contra hne
          have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
          have hc := eval₂_C_X_coeff 0 q q.natDegree
          have hm := le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact hlc))
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm
          simp at hm; omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (isUnit_iff_ne_zero.mpr (fun hz => hq0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hz, map_zero]))).map _
      rcases habs.isUnit_or_isUnit hf_eq with ha | hb
      · exact Or.inl (hdeg_unit a ha)
      · exact Or.inr (hdeg_unit b hb)
  have hd_ne : p.degree ≠ 0 := fun h0 => by
    have : p.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
    rw [hp_deg, totalDegree_polyK] at this; omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hd_ne
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  rcases hp_irr.isUnit_or_isUnit hq with hu | hq_u
  · exact Polynomial.not_isUnit_X_sub_C r hu
  · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_u
    have h1 := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_u.ne_zero,
      Polynomial.natDegree_X_sub_C, hq0, hp_deg, totalDegree_polyK] at h1
    omega

/-- Given any finite set `E ⊆ K × K` and an absolutely irreducible curve `l` of degree ≥ 2,
there exists `a ∈ ℚ[X₀, X₁]` vanishing on `E`, not divisible by `polyK l`, and vanishing
on a rational point `u ∈ ℚ²` iff `u ∈ E`. -/
lemma sum_of_squares_avoiding {l : Input} (habs : absq l) (hd : 2 ≤ (poly l).totalDegree)
    (E : Finset (K × K)) :
    ∃ a : MvPolynomial (Fin 2) ℚ,
      (∀ v ∈ E, aeval ![v.1, v.2] (MvPolynomial.map (algebraMap ℚ K) a) = 0) ∧
      (∀ u : ℚ × ℚ, aeval ![u.1, u.2] a = 0 ↔
        (algebraMap ℚ K u.1, algebraMap ℚ K u.2) ∈ E) ∧
      ¬ polyK l ∣ MvPolynomial.map (algebraMap ℚ K) a := by
  classical
  have hdeg0 : (polyK l).degreeOf 0 ≠ 0 := degreeOf_zero_ne_zero_of_absq_deg habs hd
  have hfactor : ∀ v : K × K, ∃ h : MvPolynomial (Fin 2) ℚ,
      aeval ![v.1, v.2] (MvPolynomial.map (algebraMap ℚ K) h) = 0 ∧
      (∀ u : ℚ × ℚ, aeval ![u.1, u.2] h = 0 ↔
        algebraMap ℚ K u.1 = v.1 ∧ algebraMap ℚ K u.2 = v.2) ∧
      ¬ polyK l ∣ MvPolynomial.map (algebraMap ℚ K) h := by
    intro v
    let f₀ : Polynomial ℚ := minpoly ℚ v.1
    let f₁ : Polynomial ℚ := minpoly ℚ v.2
    have h0_int : IsIntegral ℚ v.1 := (Algebra.IsAlgebraic.isAlgebraic v.1).isIntegral
    have h1_int : IsIntegral ℚ v.2 := (Algebra.IsAlgebraic.isAlgebraic v.2).isIntegral
    have hf0_irr : Irreducible f₀ := minpoly.irreducible h0_int
    have hf1_irr : Irreducible f₁ := minpoly.irreducible h1_int
    let mkH (c : ℚ) : MvPolynomial (Fin 2) ℚ :=
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) f₀ ^ 2 +
        C c * Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁ ^ 2
    have hnot_both : ¬ (polyK l ∣ MvPolynomial.map (algebraMap ℚ K) (mkH 1) ∧
        polyK l ∣ MvPolynomial.map (algebraMap ℚ K) (mkH 2)) := by
      rintro ⟨hd1, hd2⟩
      have hdiff : polyK l ∣ MvPolynomial.map (algebraMap ℚ K)
          (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁ ^ 2) := by
        have hsub : mkH 2 - mkH 1 =
            Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁ ^ 2 := by
          dsimp only [mkH]; simp only [map_one, map_ofNat]; ring
        rw [← hsub, map_sub]
        exact dvd_sub hd2 hd1
      rw [map_pow] at hdiff
      have hdiv : polyK l ∣ MvPolynomial.map (algebraMap ℚ K)
          (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁) :=
        habs.prime.dvd_of_dvd_pow hdiff
      obtain ⟨r, hr⟩ := hdiv
      have hf1_ne : MvPolynomial.map (algebraMap ℚ K)
          (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁) ≠ 0 := by
        intro h0
        have hinj : Function.Injective (MvPolynomial.map (algebraMap ℚ K) :
            MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) K) :=
          MvPolynomial.map_injective _ (algebraMap ℚ K).injective
        have hf1_mv : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁ = 0 :=
          hinj (h0.trans (map_zero _).symm)
        have hf1_ev := congrArg (aeval ![0, Polynomial.X] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ) hf1_mv
        have : Polynomial.aeval (Polynomial.X : Polynomial ℚ) f₁ = 0 := by
          have := Polynomial.aeval_algHom_apply
            (aeval ![0, Polynomial.X] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ) (X 1) f₁
          simpa [hf1_ev] using this
        rw [Polynomial.aeval_X_left_apply] at this
        exact minpoly.ne_zero h1_int this
      have hr0 : r ≠ 0 := fun hz => hf1_ne (by rw [hr, hz, mul_zero])
      have hdeg_f1 : (MvPolynomial.map (algebraMap ℚ K)
          (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁)).degreeOf 0 = 0 := by
        clear hr hr0 hf1_ne hdiff hd1 hd2
        induction f₁ using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add, map_add]
          exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [ha, hb]))
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow, map_X,
            MvPolynomial.algebraMap_eq, map_C]
          exact Nat.eq_zero_of_le_zero
            ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne k (by decide : (0 : Fin 2) ≠ 1)).le)
      have hsum := congrArg (MvPolynomial.degreeOf 0) hr
      rw [degreeOf_mul_eq habs.ne_zero hr0] at hsum
      omega
    let c : ℚ := if polyK l ∣ MvPolynomial.map (algebraMap ℚ K) (mkH 1) then 2 else 1
    have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> norm_num
    have hnot_dvd : ¬ polyK l ∣ MvPolynomial.map (algebraMap ℚ K) (mkH c) := by
      by_cases h1 : polyK l ∣ MvPolynomial.map (algebraMap ℚ K) (mkH 1)
      · simp only [c, if_pos h1]; exact fun h2 => hnot_both ⟨h1, h2⟩
      · simp only [c, if_neg h1]; exact h1
    refine ⟨mkH c, ?_, ?_, hnot_dvd⟩
    · simp only [mkH, map_add, map_pow, map_mul, map_C, aeval_C, aeval_X]
      have ha0 : aeval ![v.1, v.2]
          (MvPolynomial.map (algebraMap ℚ K) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) f₀)) =
          Polynomial.aeval v.1 f₀ := by
        rw [aeval_map_algebraMap]
        have := Polynomial.aeval_algHom_apply
          (aeval ![v.1, v.2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K) (X 0) f₀
        simpa using this.symm
      have ha1 : aeval ![v.1, v.2]
          (MvPolynomial.map (algebraMap ℚ K) (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁)) =
          Polynomial.aeval v.2 f₁ := by
        rw [aeval_map_algebraMap]
        have := Polynomial.aeval_algHom_apply
          (aeval ![v.1, v.2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K) (X 1) f₁
        simpa using this.symm
      rw [ha0, ha1, minpoly.aeval ℚ v.1, minpoly.aeval ℚ v.2]
      ring
    · intro u
      have hu0 : aeval ![u.1, u.2] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) f₀) =
          Polynomial.eval u.1 f₀ := by
        have := Polynomial.aeval_algHom_apply
          (aeval ![u.1, u.2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ) (X 0) f₀
        simpa using this.symm
      have hu1 : aeval ![u.1, u.2] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℚ) f₁) =
          Polynomial.eval u.2 f₁ := by
        have := Polynomial.aeval_algHom_apply
          (aeval ![u.1, u.2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ) (X 1) f₁
        simpa using this.symm
      simp only [mkH, map_add, map_pow, map_mul, aeval_C, hu0, hu1, Algebra.algebraMap_self_apply]
      constructor
      · intro hz
        have hsq0 : Polynomial.eval u.1 f₀ = 0 := by
          by_contra hne
          have hpos : 0 < Polynomial.eval u.1 f₀ ^ 2 := sq_pos_of_ne_zero hne
          have hnn : 0 ≤ c * Polynomial.eval u.2 f₁ ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
          linarith
        have hsq1 : Polynomial.eval u.2 f₁ = 0 := by
          by_contra hne
          have hpos : 0 < c * Polynomial.eval u.2 f₁ ^ 2 := mul_pos hc_pos (sq_pos_of_ne_zero hne)
          have hnn : 0 ≤ Polynomial.eval u.1 f₀ ^ 2 := sq_nonneg _
          linarith
        have hroot_eq : ∀ {w : K} {q : ℚ}, Irreducible (minpoly ℚ w) →
            Polynomial.eval q (minpoly ℚ w) = 0 → algebraMap ℚ K q = w := by
          intro w q hirr hq0
          obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
          rcases hirr.isUnit_or_isUnit hr with hu | hr_u
          · exact (Polynomial.not_isUnit_X_sub_C q hu).elim
          · have h1 := congrArg (Polynomial.aeval w) hr
            rw [minpoly.aeval ℚ w, map_mul] at h1
            have hr_ne : Polynomial.aeval w r ≠ 0 := by
              obtain ⟨c', _, hc'⟩ := Polynomial.isUnit_iff.mp hr_u
              rw [← hc', Polynomial.aeval_C]
              exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (by
                intro h0; exact hr_u.ne_zero (by rw [← hc', h0, map_zero]))
            have := (mul_eq_zero.mp h1.symm).resolve_right hr_ne
            rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
            exact (sub_eq_zero.mp this).symm
        exact ⟨hroot_eq hf0_irr hsq0, hroot_eq hf1_irr hsq1⟩
      · rintro ⟨e0, e1⟩
        have h0' : Polynomial.eval u.1 f₀ = 0 := by
          apply (algebraMap ℚ K).injective
          have := Polynomial.aeval_algebraMap_apply K (u.1 : ℚ) f₀
          rw [map_zero, show Polynomial.eval u.1 f₀ = Polynomial.aeval u.1 f₀ by simp [Polynomial.aeval_def]]
          rw [← this, e0, minpoly.aeval ℚ v.1]
        have h1' : Polynomial.eval u.2 f₁ = 0 := by
          apply (algebraMap ℚ K).injective
          have := Polynomial.aeval_algebraMap_apply K (u.2 : ℚ) f₁
          rw [map_zero, show Polynomial.eval u.2 f₁ = Polynomial.aeval u.2 f₁ by simp [Polynomial.aeval_def]]
          rw [← this, e1, minpoly.aeval ℚ v.2]
        rw [h0', h1']; ring
  choose h hh_van hh_rat hh_ndvd using hfactor
  refine ⟨∏ v ∈ E, h v, ?_, ?_, ?_⟩
  · intro v hv
    rw [map_prod, map_prod]
    exact Finset.prod_eq_zero hv (hh_van v)
  · intro u
    rw [map_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨v, hv, hz⟩
      have := (hh_rat v u).mp hz
      rwa [this.1, this.2]
    · intro hmem
      exact ⟨(algebraMap ℚ K u.1, algebraMap ℚ K u.2), hmem, (hh_rat _ u).mpr ⟨rfl, rfl⟩⟩
  · rw [map_prod]
    have haux : ∀ s : Finset (K × K),
        polyK l ∣ ∏ v ∈ s, MvPolynomial.map (algebraMap ℚ K) (h v) → False := by
      intro s; induction s using Finset.induction_on with
      | empty => intro hd; rw [Finset.prod_empty] at hd; exact habs.not_isUnit (isUnit_of_dvd_one hd)
      | insert v s hv ih =>
        intro hd; rw [Finset.prod_insert hv] at hd
        rcases habs.prime.dvd_or_dvd hd with h1 | h2
        · exact hh_ndvd v h1
        · exact ih h2
    exact haux E

private lemma dvd_of_map_dvd_field {p q : Polynomial ℚ}
    (hdvd : Polynomial.map (algebraMap ℚ K) p ∣ Polynomial.map (algebraMap ℚ K) q) : p ∣ q := by
  by_cases hp : p = 0
  · subst hp
    rw [Polynomial.map_zero, zero_dvd_iff, Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective] at hdvd
    simp [hdvd]
  · let pm := p * Polynomial.C p.leadingCoeff⁻¹
    have hpm_mon : pm.Monic := by
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        mul_inv_cancel₀ hlc]
    have hpm_dvd : Polynomial.map (algebraMap ℚ K) pm ∣ Polynomial.map (algebraMap ℚ K) q := by
      obtain ⟨s, hs⟩ := hdvd
      refine ⟨Polynomial.C (algebraMap ℚ K p.leadingCoeff) * s, ?_⟩
      rw [hs]; dsimp only [pm]; rw [Polynomial.map_mul, Polynomial.map_C]
      have hlc : algebraMap ℚ K p.leadingCoeff ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
      calc Polynomial.map (algebraMap ℚ K) p * s
          = Polynomial.map (algebraMap ℚ K) p *
              (Polynomial.C (algebraMap ℚ K p.leadingCoeff⁻¹) *
                Polynomial.C (algebraMap ℚ K p.leadingCoeff) * s) := by
              rw [← Polynomial.C_mul, ← map_mul,
                inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp), map_one, map_one, one_mul]
        _ = _ := by ring
    have hrem : (q %ₘ pm).map (algebraMap ℚ K) = 0 := by
      have hdiv := Polynomial.modByMonic_add_div q pm
      have hmap := congrArg (Polynomial.map (algebraMap ℚ K)) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul] at hmap
      obtain ⟨s, hs⟩ := hpm_dvd
      have hmod : Polynomial.map (algebraMap ℚ K) (q %ₘ pm) =
          Polynomial.map (algebraMap ℚ K) pm * (s - Polynomial.map (algebraMap ℚ K) (q /ₘ pm)) := by
        rw [mul_sub, ← hs, ← hmap]; ring
      by_contra hne
      have hdeg_lt := Polynomial.degree_modByMonic_lt q hpm_mon
      rw [← Polynomial.degree_map_eq_of_injective (algebraMap ℚ K).injective,
        ← Polynomial.degree_map_eq_of_injective (algebraMap ℚ K).injective (p := pm)] at hdeg_lt
      have hs_ne : s - Polynomial.map (algebraMap ℚ K) (q /ₘ pm) ≠ 0 := fun h0 =>
        hne (by rw [hmod, h0, mul_zero])
      have hdeg_ge : (Polynomial.map (algebraMap ℚ K) pm).degree ≤
          (Polynomial.map (algebraMap ℚ K) (q %ₘ pm)).degree := by
        rw [hmod, Polynomial.degree_mul]
        exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hs_ne)
      exact hdeg_lt.not_ge hdeg_ge
    have hrem0 : q %ₘ pm = 0 := (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp hrem
    have hdiv := Polynomial.modByMonic_add_div q pm
    rw [hrem0, zero_add] at hdiv
    refine ⟨Polynomial.C p.leadingCoeff⁻¹ * (q /ₘ pm), ?_⟩
    calc q = pm * (q /ₘ pm) := hdiv.symm
      _ = p * (Polynomial.C p.leadingCoeff⁻¹ * (q /ₘ pm)) := by dsimp only [pm]; ring

/-- If `K / ℚ` is a constant extension of `F₀` to `E_K` and `A` is a `ℚ`-subalgebra of `F₀`,
then `j⁻¹(K-span(j '' A)) = A`. -/
lemma mem_subalgebra_of_mem_baseChange_span {F₀ E_K : Type} [Field F₀] [Algebra ℚ F₀]
    [Field E_K] [Algebra K E_K] [Algebra F₀ E_K] (hExtK : IsConstantExtension ℚ F₀ K E_K)
    (A : Subalgebra ℚ F₀) {z : F₀}
    (hz : algebraMap F₀ E_K z ∈ Submodule.span K (algebraMap F₀ E_K '' (A : Set F₀))) :
    z ∈ A := by
  letI : Algebra ℚ E_K := ((algebraMap K E_K).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ K E_K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ F₀ E_K :=
    IsScalarTower.of_algebraMap_eq fun q => (hExtK.commutes q).symm
  let μ := AlgHom.liftEquiv ℚ K F₀ E_K (IsScalarTower.toAlgHom ℚ F₀ E_K)
  have hμ_inj : Function.Injective μ :=
    (RingHom.injective_iff_ker_eq_bot μ).2 (hExtK.ker_liftEquiv K (j := .id ℚ F₀) fun _ _ => id)
  have hspan_eq : Submodule.span K (algebraMap F₀ E_K '' (A : Set F₀)) =
      (A.toSubmodule.baseChange K).map μ.toLinearMap := by
    rw [Submodule.baseChange_eq_span, Submodule.map_span]
    congr 1; ext y; simp [μ, Submodule.mem_map]
  rw [hspan_eq] at hz
  obtain ⟨t, ht, hμt⟩ := hz
  have ht_eq : t = (1 : K) ⊗ₜ[ℚ] z := hμ_inj (by simpa [μ] using hμt)
  rw [ht_eq] at ht
  -- Pick a ℚ-linear retraction φ : K →ₗ[ℚ] ℚ with φ 1 = 1 using Submodule.exists_isCompl.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℚ {(1 : K)})
  let φ : K →ₗ[ℚ] ℚ :=
    let p : K →ₗ[ℚ] Submodule.span ℚ {(1 : K)} := Submodule.linearProjOfIsCompl _ W hW
    let g : Submodule.span ℚ {(1 : K)} →ₗ[ℚ] ℚ :=
      { toFun := fun x => (Submodule.mem_span_singleton.mp x.property).choose
        map_add' := fun x y => by
          have hx := (Submodule.mem_span_singleton.mp x.property).choose_spec
          have hy := (Submodule.mem_span_singleton.mp y.property).choose_spec
          have hxy := (Submodule.mem_span_singleton.mp (x + y).property).choose_spec
          exact (algebraMap ℚ K).injective (by
            have h1 : ∀ (q : ℚ) (u : K), q • (1 : K) = u → algebraMap ℚ K q = u := fun q u hq => by
              rw [← hq, Algebra.smul_def, mul_one]
            rw [map_add, h1 _ _ hxy, h1 _ _ hx, h1 _ _ hy]; rfl)
        map_smul' := fun r x => by
          have hx := (Submodule.mem_span_singleton.mp x.property).choose_spec
          have hrx := (Submodule.mem_span_singleton.mp (r • x).property).choose_spec
          exact (algebraMap ℚ K).injective (by
            have h1 : ∀ (q : ℚ) (u : K), q • (1 : K) = u → algebraMap ℚ K q = u := fun q u hq => by
              rw [← hq, Algebra.smul_def, mul_one]
            rw [RingHom.id_apply, smul_eq_mul, map_mul, h1 _ _ hrx, h1 _ _ hx]
            change r • x.val = algebraMap ℚ K r * x.val; exact Algebra.smul_def r x.val) }
    g.comp p
  have hφ1 : φ 1 = 1 := by
    have hmem : (1 : K) ∈ Submodule.span ℚ {(1 : K)} := Submodule.subset_span (Set.mem_singleton 1)
    have hp1 : Submodule.linearProjOfIsCompl (Submodule.span ℚ {(1 : K)}) W hW 1 = ⟨1, hmem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW ⟨1, hmem⟩
    have hspec : φ 1 • (1 : K) = (Submodule.linearProjOfIsCompl (Submodule.span ℚ {(1 : K)}) W hW 1).val :=
      (Submodule.mem_span_singleton.mp
        (Submodule.linearProjOfIsCompl (Submodule.span ℚ {(1 : K)}) W hW 1).property).choose_spec
    rw [hp1] at hspec
    have h1 : ∀ (q : ℚ), q • (1 : K) = 1 → q = 1 := fun q hq => by
      by_contra hne
      have h0 : (q - 1) • (1 : K) = 0 := by rw [sub_smul, hq, one_smul, sub_self]
      exact sub_ne_zero.mpr hne ((smul_eq_zero.mp h0).resolve_right one_ne_zero)
    exact h1 _ hspec
  let ψ : TensorProduct ℚ K F₀ →ₗ[ℚ] F₀ := (TensorProduct.lid ℚ F₀).toLinearMap.comp (φ.rTensor F₀)
  have hψ_mem : ∀ u ∈ A.toSubmodule.baseChange K, ∀ c : K, ψ (c • u) ∈ A.toSubmodule := by
    intro u hu
    rw [Submodule.baseChange_eq_span] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, rfl⟩ c
      rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change φ c • a ∈ A.toSubmodule
      exact A.toSubmodule.smul_mem (φ c) ha
    · intro c; simp
    · intro x y _ _ hx hy c
      rw [smul_add, map_add]; exact A.toSubmodule.add_mem (hx c) (hy c)
    · intro r x _ hx c
      rw [smul_smul]; exact hx (c * r)
  have := hψ_mem ((1 : K) ⊗ₜ[ℚ] z) ht 1
  simpa [ψ, hφ1] using this

/-- Nullstellensatz step for the conductor multiplier (split out to stay well under heartbeat caps). -/
private lemma conductor_nullstellensatz_step {l : Input} (habs : absq l)
    (hd : 2 ≤ (poly l).totalDegree)
    {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀] [IsIntegrallyClosedIn ℚ F₀]
    {x₀ x₁ : F₀}
    {E_K : Type} [Field E_K] [Algebra K E_K] [Algebra F₀ E_K] [IsFunctionField K E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K)
    (hmK : IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁))
    {a : MvPolynomial (Fin 2) ℚ}
    (ha_van : ∀ v ∈ singSet l, aeval ![v.1, v.2] (MvPolynomial.map (algebraMap ℚ K) a) = 0)
    (Wgen : Finset F₀)
    (hW_mem : ∀ w ∈ Wgen, ∀ P : Place K E_K,
      P.1 (algebraMap F₀ E_K x₀) ≤ 1 → P.1 (algebraMap F₀ E_K x₁) ≤ 1 →
      P.1 (algebraMap F₀ E_K w) ≤ 1)
    (hcond_all : ∀ r : Algebra.adjoin ℚ (Set.range ![x₀, x₁]),
      (∀ w ∈ Wgen, r.val * w ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁])) →
      ∀ z : F₀, (∀ P : Place K E_K, P.1 (algebraMap F₀ E_K x₀) ≤ 1 →
        P.1 (algebraMap F₀ E_K x₁) ≤ 1 → P.1 (algebraMap F₀ E_K z) ≤ 1) →
      r.val * z ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁])) :
    ∃ k : ℕ, ∀ z : F₀,
      (∀ P : Place K E_K, P.1 (algebraMap F₀ E_K x₀) ≤ 1 →
        P.1 (algebraMap F₀ E_K x₁) ≤ 1 → P.1 (algebraMap F₀ E_K z) ≤ 1) →
      aeval ![x₀, x₁] a ^ k * z ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁]) := by
  classical
  let j := algebraMap F₀ E_K
  let jx₀ : E_K := j x₀
  let jx₁ : E_K := j x₁
  let A : Subalgebra ℚ F₀ := Algebra.adjoin ℚ (Set.range ![x₀, x₁])
  letI : Algebra ℚ E_K := ((algebraMap K E_K).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ F₀ E_K :=
    IsScalarTower.of_algebraMap_eq fun q => (hExtK.commutes q).symm
  let condA : Ideal A := {
    carrier := {r : A | ∀ w ∈ Wgen, r.val * w ∈ A}, add_mem' := fun {r s} hr hs w hw => by
      change (r.val + s.val) * w ∈ A; rw [add_mul]; exact A.add_mem (hr w hw) (hs w hw)
    zero_mem' := fun w _ => by change 0 * w ∈ A; simp
    smul_mem' := fun c {r} hr w hw => by
      change (c.val * r.val) * w ∈ A; rw [mul_assoc]; exact A.mul_mem c.property (hr w hw)
  }
  let φQ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F₀ := aeval ![x₀, x₁]
  let φQ_A : MvPolynomial (Fin 2) ℚ →+* A :=
    (φQ.codRestrict A fun p => by
      change φQ p ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁])
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩).toRingHom
  let condQ : Ideal (MvPolynomial (Fin 2) ℚ) := condA.comap φQ_A
  let I : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span ({polyK l} : Set (MvPolynomial (Fin 2) K)) ⊔
      Ideal.map (MvPolynomial.map (algebraMap ℚ K)) condQ
  have hdeg0_K : (polyK l).degreeOf 0 ≠ 0 := degreeOf_zero_ne_zero_of_absq_deg habs hd
  let φK : MvPolynomial (Fin 2) K →ₐ[K] E_K := aeval ![jx₀, jx₁]
  have hmap_ev (p : MvPolynomial (Fin 2) ℚ) :
      φK (MvPolynomial.map (algebraMap ℚ K) p) = j (aeval ![x₀, x₁] p) := by
    change aeval ![jx₀, jx₁] (MvPolynomial.map (algebraMap ℚ K) p) = j (aeval ![x₀, x₁] p)
    rw [aeval_map_algebraMap]
    have : (aeval ![jx₀, jx₁] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] E_K) =
        (IsScalarTower.toAlgHom ℚ F₀ E_K).comp (aeval ![x₀, x₁]) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [jx₀, jx₁, j]
    exact DFunLike.congr_fun this p
  have hAK_eq : φK.range.toSubmodule = Submodule.span K (j '' (A : Set F₀)) := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      rw [MvPolynomial.as_sum p, map_sum]
      refine Submodule.sum_mem _ fun m _ => ?_
      change aeval ![jx₀, jx₁] (monomial m (p.coeff m)) ∈ _
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x₀ ^ m 0 * x₁ ^ m 1,
        A.mul_mem (A.pow_mem (Algebra.subset_adjoin ⟨0, rfl⟩) _)
          (A.pow_mem (Algebra.subset_adjoin ⟨1, rfl⟩) _), by simp [jx₀, jx₁, j]⟩)
    · rw [Submodule.span_le]; rintro _ ⟨z, hz, rfl⟩
      obtain ⟨p, rfl⟩ : ∃ p : MvPolynomial (Fin 2) ℚ, aeval ![x₀, x₁] p = z := by
        change z ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁]) at hz
        rwa [Algebra.adjoin_range_eq_range_aeval ℚ ![x₀, x₁]] at hz
      exact ⟨MvPolynomial.map (algebraMap ℚ K) p, hmap_ev p⟩
  have hzero_sub : zeroLocus K I ⊆ {u : Fin 2 → K | (u 0, u 1) ∈ singSet l} := by
    intro u hu
    have hf0 : eval u (polyK l) = 0 := hu _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
    have hlu : ev l (u 0, u 1) = 0 := by
      have : aeval ![u 0, u 1] (polyK l) = aeval ![u 0, u 1] (poly l) := aeval_polyK_eq_aeval_poly l _
      have hu_eq : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
      rw [hu_eq] at this; rw [ev, hu_eq]; exact this.symm.trans hf0
    by_contra hns
    have hsm : ∃ i : Fin 2, eval u (pderiv i (polyK l)) ≠ 0 := by
      by_contra! hh
      apply hns; refine ⟨hlu, fun i => ?_⟩
      have hpd_map : pderiv i (polyK l) = MvPolynomial.map (Int.castRingHom K) (pderiv i (poly l)) := by
        dsimp only [polyK]
        induction (poly l) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p k hp =>
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, pderiv_X, map_X]
          by_cases hki : k = i <;> simp [hki, pderiv_X]
      have h1 := hh i; rw [hpd_map, eval_map] at h1
      have hu_eq : ![u 0, u 1] = u := by ext k; fin_cases k <;> rfl
      rw [hu_eq]; exact h1
    obtain ⟨P, ⟨hP0, hP1⟩, _, _⟩ := smooth_point_unique_place hmK hdeg0_K u hf0 hsm
    have hrepr : ∀ w ∈ Wgen, ∃ p s : MvPolynomial (Fin 2) K,
        eval u s ≠ 0 ∧ j w * φK s = φK p := fun w hw =>
      (smooth_point_mem_ring_iff hmK hdeg0_K u hf0 hsm P hP0 hP1 (j w)).mp
        (hW_mem w hw P (fibre.valuation_le_one hP0) (fibre.valuation_le_one hP1))
    choose p_w s_w hs_ne hps_eq using fun w : Wgen => hrepr w.val w.property
    let S_mv : MvPolynomial (Fin 2) K := ∏ w : Wgen, s_w w
    have hSu_ne : eval u S_mv ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun w _ => hs_ne w
    have hSy_mem : ∀ i : Option Wgen,
        φK S_mv * j (match i with | none => 1 | some w => w.val) ∈
          Algebra.adjoin K (j '' (A : Set F₀)) := by
      intro i
      have hsub_eq : Algebra.adjoin K (j '' (A : Set F₀)) = φK.range := by
        apply le_antisymm
        · rw [Algebra.adjoin_le_iff]; rintro _ ⟨z, hz, rfl⟩
          change j z ∈ φK.range.toSubmodule
          rw [hAK_eq]; exact Submodule.subset_span ⟨z, hz, rfl⟩
        · intro z hz
          have : z ∈ Submodule.span K (j '' (A : Set F₀)) := hAK_eq ▸ hz
          exact (Submodule.span_le (p := (Algebra.adjoin K (j '' (A : Set F₀))).toSubmodule)).mpr
            (fun _ hx => Algebra.subset_adjoin hx) this
      rw [hsub_eq]
      cases i with
      | none => rw [map_one, mul_one]; exact ⟨S_mv, rfl⟩
      | some w =>
        have hfac : φK S_mv = φK (s_w w) * φK (∏ v ∈ Finset.univ.erase w, s_w v) := by
          dsimp only [S_mv]; rw [← map_mul, Finset.mul_prod_erase Finset.univ s_w (Finset.mem_univ w)]
        rw [hfac, show φK (s_w w) * φK (∏ v ∈ Finset.univ.erase w, s_w v) * j w.val =
          (j w.val * φK (s_w w)) * φK (∏ v ∈ Finset.univ.erase w, s_w v) by ring, hps_eq w, ← map_mul]
        exact ⟨p_w w * ∏ v ∈ Finset.univ.erase w, s_w v, rfl⟩
    have hmem_span := hExtK.mem_span_image_of_mul_mem_adjoin (R := ℚ) (R' := K)
      (I := Option Wgen) (τ := fun i => match i with | none => 1 | some w => w.val)
      (ne := ⟨none, one_ne_zero⟩) (B := fun _ => A) (y := φK S_mv) hSy_mem
    have hset_sub : {φ : F₀ | ∀ i : Option Wgen, φ * (match i with | none => 1 | some w => w.val) ∈ A} =
        {φ : F₀ | φ ∈ A ∧ ∀ w ∈ Wgen, φ * w ∈ A} := by
      ext φ; simp [Option.forall]
    rw [hset_sub] at hmem_span
    have hzero_S : eval u S_mv = 0 := by
      have hlift : ∀ y ∈ Submodule.span K (j '' {φ : F₀ | φ ∈ A ∧ ∀ w ∈ Wgen, φ * w ∈ A}),
          ∃ r : MvPolynomial (Fin 2) K, r ∈ I ∧ φK r = y := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨φ, ⟨hφA, hφW⟩, rfl⟩
          obtain ⟨rQ, rfl⟩ : ∃ rQ : MvPolynomial (Fin 2) ℚ, aeval ![x₀, x₁] rQ = φ := by
            change φ ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁]) at hφA
            rwa [Algebra.adjoin_range_eq_range_aeval ℚ ![x₀, x₁]] at hφA
          exact ⟨MvPolynomial.map (algebraMap ℚ K) rQ,
            Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hφW), hmap_ev rQ⟩
        · exact ⟨0, I.zero_mem, map_zero _⟩
        · rintro _ _ _ _ ⟨r1, h1, rfl⟩ ⟨r2, h2, rfl⟩
          exact ⟨r1 + r2, I.add_mem h1 h2, map_add _ _ _⟩
        · rintro c _ _ ⟨r, hr, rfl⟩
          exact ⟨C c * r, I.mul_mem_left _ hr, by rw [map_mul]; simp [φK, Algebra.smul_def]⟩
      obtain ⟨r, hrI, hreq⟩ := hlift _ hmem_span
      have hker : S_mv - r ∈ Ideal.span ({polyK l} : Set (MvPolynomial (Fin 2) K)) := by
        rw [Ideal.mem_span_singleton]
        exact (hmK.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd (S_mv - r)).mp
          (by change φK (S_mv - r) = 0; rw [map_sub, hreq, sub_self])
      have hS_in_I : S_mv ∈ I := by
        rw [show S_mv = (S_mv - r) + r by ring]
        exact I.add_mem (Ideal.mem_sup_left hker) hrI
      exact hu _ hS_in_I
    exact hSu_ne hzero_S
  have ha_rad : MvPolynomial.map (algebraMap ℚ K) a ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro u hu
    have hsu := hzero_sub hu
    have hvan := ha_van (u 0, u 1) hsu
    have hu_eq : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    simpa [hu_eq] using hvan
  obtain ⟨k, hk⟩ := ha_rad
  refine ⟨k, fun z hz => ?_⟩
  apply mem_subalgebra_of_mem_baseChange_span hExtK A
  rw [← hAK_eq]
  change j (aeval ![x₀, x₁] a ^ k * z) ∈ φK.range.toSubmodule
  rw [map_mul, map_pow, ← hmap_ev a, ← map_pow φK]
  rcases Submodule.mem_sup.mp hk with ⟨p1, hp1, p2, hp2, heq⟩
  rw [← heq, map_add, add_mul]
  have hp1_0 : φK p1 = 0 := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp1
    rw [map_mul, hmK.aeval_eq_zero, zero_mul]
  rw [hp1_0, zero_mul, zero_add]
  refine Submodule.span_induction (p := fun q _ => φK q * j z ∈ φK.range.toSubmodule)
    ?_ ?_ ?_ ?_ (show p2 ∈ Ideal.span (MvPolynomial.map (algebraMap ℚ K) '' (condQ : Set _)) from hp2)
  · rintro _ ⟨r, hr, rfl⟩
    rw [hmap_ev r, ← map_mul]
    have hmemA : aeval ![x₀, x₁] r * z ∈ A := hcond_all (φQ_A r) hr z hz
    exact hAK_eq.symm ▸ Submodule.subset_span ⟨_, hmemA, rfl⟩
  · simp
  · intro u v _ _ hu hv; rw [map_add, add_mul]; exact φK.range.toSubmodule.add_mem hu hv
  · intro c u _ hu
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact φK.range.mul_mem ⟨c, rfl⟩ hu

/-- Conductor multiplier: given `a ∈ ℚ[X₀, X₁]` vanishing on `singSet l` and not divisible
by `polyK l`, some power `a^k` multiplies the entire affine integral closure into `ℚ[x₀, x₁]`. -/
lemma conductor_mul_integral_closure {l : Input} (habs : absq l) (hd : 2 ≤ (poly l).totalDegree)
    {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀] [IsIntegrallyClosedIn ℚ F₀]
    {x₀ x₁ : F₀} (hm₀ : IsPlaneModel (polyQ l) x₀ x₁)
    {E_K : Type} [Field E_K] [Algebra K E_K] [Algebra F₀ E_K] [IsFunctionField K E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K)
    (hmK : IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁))
    {a : MvPolynomial (Fin 2) ℚ}
    (ha_van : ∀ v ∈ singSet l, aeval ![v.1, v.2] (MvPolynomial.map (algebraMap ℚ K) a) = 0)
    (ha_ndvd : ¬ polyK l ∣ MvPolynomial.map (algebraMap ℚ K) a) :
    let j := algebraMap F₀ E_K
    let A : Subalgebra ℚ F₀ := Algebra.adjoin ℚ (Set.range ![x₀, x₁])
    ∃ k : ℕ, ∀ z : F₀,
      (∀ P : Place K E_K, P.1 (j x₀) ≤ 1 → P.1 (j x₁) ≤ 1 → P.1 (j z) ≤ 1) →
      aeval ![x₀, x₁] a ^ k * z ∈ A := by
  classical
  intro j A
  letI : Algebra ℚ E_K := ((algebraMap K E_K).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ F₀ E_K :=
    IsScalarTower.of_algebraMap_eq fun q => (hExtK.commutes q).symm
  -- Step 1: Take a ℚ-linear shear t = x₀ + lam * x₁ so x₁ is integral over ℚ[t].
  obtain ⟨lam, h, _, hc_ne, htot, hdeg_one, hm_h, hpull_eq, hadj_eq, hint⟩ := exists_rat_shear hm₀ ∅
  let t : F₀ := x₀ + algebraMap ℚ F₀ lam * x₁
  let d : ℕ := h.degreeOf 1
  let jt : E_K := j t
  let jx₀ : E_K := j x₀
  let jx₁ : E_K := j x₁
  let hK : MvPolynomial (Fin 2) K := MvPolynomial.map (algebraMap ℚ K) h
  have hjt_eq : jt = jx₀ + algebraMap K E_K (algebraMap ℚ K lam) * jx₁ := by
    simp [jt, t, jx₀, jx₁, map_add, map_mul, hExtK.commutes]
  have hm_hK : IsPlaneModel hK jt jx₁ := by
    let shearQ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      AlgEquiv.ofAlgHom (aeval ![X 0 - C lam * X 1, X 1])
        (aeval ![X 0 + C lam * X 1, X 1])
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sub_add_cancel])
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [add_sub_cancel])
    let shearK : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
      AlgEquiv.ofAlgHom (aeval ![X 0 - C (algebraMap ℚ K lam) * X 1, X 1])
        (aeval ![X 0 + C (algebraMap ℚ K lam) * X 1, X 1])
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sub_add_cancel])
        (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [add_sub_cancel])
    have hhK_irr : Irreducible hK := by
      have hdvd : h ∣ shearQ (polyQ l) :=
        (hm_h.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd _).mp
          ((hpull_eq (polyQ l)).symm.trans hm₀.aeval_eq_zero)
      obtain ⟨u, hu⟩ := hdvd
      have hu_unit : IsUnit u :=
        ((hm₀.irreducible.map shearQ).isUnit_or_isUnit hu).resolve_left hm_h.irreducible.not_isUnit
      have hu0 : u.totalDegree = 0 := (isUnit_iff_totalDegree_zero hu_unit.ne_zero).mp hu_unit
      have huc : u = C (u.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hu0
      have hc0 : u.coeff 0 ≠ 0 := fun hz => hu_unit.ne_zero (by rw [huc, hz, map_zero])
      have hh_eq : h = C (u.coeff 0)⁻¹ * shearQ (polyQ l) := by
        rw [hu, huc, mul_comm h, ← mul_assoc, ← C_mul, show (C (u.coeff 0)).coeff 0 = u.coeff 0 by simp [coeff_C],
          inv_mul_cancel₀ hc0, map_one, one_mul]
      have hhK_eq : hK = C (algebraMap ℚ K (u.coeff 0)⁻¹) * shearK (polyK l) := by
        rw [show hK = MvPolynomial.map (algebraMap ℚ K) h from rfl, hh_eq, map_mul, map_C,
          polyK_eq_map_polyQ]
        congr 1
        have : (MvPolynomial.map (algebraMap ℚ K)).comp shearQ.toRingHom =
            shearK.toRingHom.comp (MvPolynomial.map (algebraMap ℚ K)) := by
          apply MvPolynomial.ringHom_ext
          · intro q; simp [shearQ, shearK]
          · intro i; fin_cases i <;> simp [shearQ, shearK]
        exact DFunLike.congr_fun this (polyQ l)
      rw [hhK_eq]
      exact (irreducible_isUnit_mul (((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
        (inv_ne_zero hc0)).isUnit.map C)).mpr (habs.map shearK)
    refine ⟨⟨hhK_irr, hExtK.transcendental hm_h.transcendental, ?_⟩, ?_⟩
    · rw [show hK = MvPolynomial.map (algebraMap ℚ K) h from rfl, aeval_map_algebraMap]
      have hcomm : (aeval ![jt, jx₁] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] E_K) =
          (IsScalarTower.toAlgHom ℚ F₀ E_K).comp (aeval ![t, x₁]) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [jt, jx₁, j]
      rw [show (aeval ![jt, jx₁] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] E_K) h =
        j (aeval ![t, x₁] h) from DFunLike.congr_fun hcomm h, hm_h.aeval_eq_zero, map_zero]
    · apply top_unique; intro z _
      have hzK : z ∈ K⟮jx₀, jx₁⟯ := by rw [hmK.adjoin_eq_top]; trivial
      have hsub : K⟮jx₀, jx₁⟯ ≤ K⟮jt, jx₁⟯ := by
        rw [adjoin_le_iff]; rintro w (rfl | rfl)
        · rw [show jx₀ = jt - algebraMap K E_K (algebraMap ℚ K lam) * jx₁ by linear_combination -hjt_eq]
          exact K⟮jt, jx₁⟯.sub_mem (subset_adjoin K _ (Or.inl rfl))
            (K⟮jt, jx₁⟯.mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin K _ (Or.inr rfl)))
        · exact subset_adjoin K _ (Or.inr rfl)
      exact hsub hzK
  -- Step 2: Trace discriminant Δ₀ ∈ ℚ[X] gives Δ₀(t) * Õ ⊆ A.
  obtain ⟨Δ₀, M_deg, hΔ_ne, _, htrace_solve⟩ := trace_disc_mul_mem_adjoin hm_h hint
  haveI : FiniteDimensional ℚ⟮t⟯ F₀ := hm_h.finiteDimensional
  haveI : FiniteDimensional K⟮jt⟯ E_K := hm_hK.finiteDimensional
  have hfinQ : Module.finrank ℚ⟮t⟯ F₀ = d := hm_h.finrank_eq_degreeOf
  have hfinK : Module.finrank K⟮jt⟯ E_K = d := by
    rw [hm_hK.finrank_eq_degreeOf, show hK.degreeOf 1 = d from
      degreeOf_map_eq_of_injective (algebraMap ℚ K).injective 1 h]
  haveI : Nonempty (Fin d) := ⟨⟨0, by rw [show d = Module.finrank ℚ⟮t⟯ F₀ from hm_h.finrank_eq_degreeOf.symm]; exact Module.finrank_pos⟩⟩
  let bQ : Basis (Fin d) ℚ⟮t⟯ F₀ :=
    basisOfLinearIndependentOfCardEqFinrank
      (hm_h.powers_independent.comp (finCongr hfinQ.symm) (Equiv.injective _)) (by simp [hfinQ])
  let bK : Basis (Fin d) K⟮jt⟯ E_K :=
    basisOfLinearIndependentOfCardEqFinrank
      (hm_hK.powers_independent.comp (finCongr hfinK.symm) (Equiv.injective _)) (by simp [hfinK])
  have hbQ_apply (i : Fin d) : bQ i = x₁ ^ i.val := by
    simp [bQ, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hbK_apply (i : Fin d) : bK i = jx₁ ^ i.val := by
    simp [bK, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hj_map_sub (r : ℚ⟮t⟯) : j r.val ∈ K⟮jt⟯ := by
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ r.val).mp r.property
    have hpoly : ∀ s : Polynomial ℚ, j (Polynomial.aeval t s) ∈ K⟮jt⟯ := fun s => by
      induction s using Polynomial.induction_on' with
      | add r1 r2 h1 h2 => simp only [map_add]; exact K⟮jt⟯.add_mem h1 h2
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow, hExtK.commutes]
        exact K⟮jt⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
          (pow_mem (IntermediateField.mem_adjoin_simple_self K jt) k)
    rw [show r.val = Polynomial.aeval t p / Polynomial.aeval t q from hpq, map_div₀]
    exact K⟮jt⟯.div_mem (hpoly p) (hpoly q)
  have htrace_compat (u : F₀) :
      j (Algebra.trace ℚ⟮t⟯ F₀ u) = Algebra.trace K⟮jt⟯ E_K (j u) := by
    let MQ := LinearMap.toMatrix bQ bQ (Algebra.lmul ℚ⟮t⟯ F₀ u)
    let MK := LinearMap.toMatrix bK bK (Algebra.lmul K⟮jt⟯ E_K (j u))
    have hmat (r i : Fin d) : j (MQ r i).val = (MK r i).val := by
      have hQ_eq : u * bQ i = ∑ k : Fin d, (MQ k i).val * bQ k := by
        have := (bQ.sum_repr (u * bQ i)).symm
        simpa [MQ, LinearMap.toMatrix_apply, Algebra.smul_def] using this
      have hK_eq : j u * bK i = ∑ k : Fin d, (MK k i).val * bK k := by
        have := (bK.sum_repr (j u * bK i)).symm
        simpa [MK, LinearMap.toMatrix_apply, Algebra.smul_def] using this
      have hQ_map : j u * bK i = ∑ k : Fin d, (⟨j (MQ k i).val, hj_map_sub (MQ k i)⟩ : K⟮jt⟯) • bK k := by
        have := congrArg j hQ_eq
        simp only [map_mul, map_sum, hbQ_apply, map_pow] at this
        simpa [hbK_apply, Algebra.smul_def, jx₁] using this
      have hdiff : ∑ k : Fin d, (⟨j (MQ k i).val, hj_map_sub (MQ k i)⟩ - MK k i) • bK k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        exact hQ_map.symm.trans (by simpa [Algebra.smul_def] using hK_eq)
      have := (Fintype.linearIndependent_iff.mp bK.linearIndependent) _ hdiff r
      exact sub_eq_zero.mp (congrArg Subtype.val this)
    rw [Algebra.trace_eq_matrix_trace bQ, Algebra.trace_eq_matrix_trace bK,
      Matrix.trace, Matrix.trace,
      show (∑ i : Fin d, (Algebra.leftMulMatrix bQ u).diag i : ℚ⟮t⟯).val =
        ∑ i : Fin d, ((Algebra.leftMulMatrix bQ u).diag i).val from
        map_sum ℚ⟮t⟯.val.toAddMonoidHom _ _,
      show (∑ i : Fin d, (Algebra.leftMulMatrix bK (j u)).diag i : K⟮jt⟯).val =
        ∑ i : Fin d, ((Algebra.leftMulMatrix bK (j u)).diag i).val from
        map_sum K⟮jt⟯.val.toAddMonoidHom _ _,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => hmat i i
  -- Step 3: Define Õ as a ℚ[t]-submodule of F₀ and show Δ₀(t) • Õ ⊆ A.
  letI : Algebra (Polynomial ℚ) F₀ := (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ (Polynomial ℚ) F₀ :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ F₀ q = Polynomial.aeval t (Polynomial.C q); simp
  letI : Algebra (Polynomial K) E_K := (Polynomial.aeval jt : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra
  haveI : IsScalarTower K (Polynomial K) E_K :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap K E_K c = Polynomial.aeval jt (Polynomial.C c); simp
  have hint_jx1 : IsIntegral (Polynomial K) jx₁ := by
    obtain ⟨P, hP_mon, hP_ev⟩ := hint
    let P_K : Polynomial (Polynomial K) := P.map (Polynomial.mapRingHom (algebraMap ℚ K))
    refine ⟨P_K, hP_mon.map _, ?_⟩
    have hcomm : (algebraMap (Polynomial K) E_K).comp (Polynomial.mapRingHom (algebraMap ℚ K)) =
        j.comp (algebraMap (Polynomial ℚ) F₀) := by
      apply Polynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
        change Polynomial.aeval jt (Polynomial.C (algebraMap ℚ K q)) = j (Polynomial.aeval t (Polynomial.C q))
        simp [hExtK.commutes]
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
        change Polynomial.aeval jt Polynomial.X = j (Polynomial.aeval t Polynomial.X)
        simp [jt]
    change Polynomial.eval₂ (algebraMap (Polynomial K) E_K) jx₁
      (P.map (Polynomial.mapRingHom (algebraMap ℚ K))) = 0
    rw [Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂,
      show Polynomial.eval₂ (algebraMap (Polynomial ℚ) F₀) x₁ P = 0 from hP_ev, map_zero]
  let O_tilde_set : Set F₀ :=
    {z : F₀ | ∀ P : Place K E_K, P.1 jx₀ ≤ 1 → P.1 jx₁ ≤ 1 → P.1 (j z) ≤ 1}
  have hO_intK : ∀ z ∈ O_tilde_set, IsIntegral (Polynomial K) (j z) := by
    intro z hz
    rw [isIntegral_iff_valuation_le_one (k := K)]
    intro P hP
    have hjt_le : P.1 jt ≤ 1 := by
      have hpx := hP Polynomial.X
      change P.1 (Polynomial.aeval jt Polynomial.X) ≤ 1 at hpx
      rwa [Polynomial.aeval_X] at hpx
    have hP_K : ∀ r : Polynomial K, P.1 (algebraMap (Polynomial K) E_K r) ≤ 1 := hP
    have hzx1_le : P.1 jx₁ ≤ 1 :=
      (isIntegral_iff_valuation_le_one (k := K)).mp hint_jx1 P hP_K
    have hjx0_le : P.1 jx₀ ≤ 1 := by
      rw [show jx₀ = jt - algebraMap K E_K (algebraMap ℚ K lam) * jx₁ by linear_combination -hjt_eq]
      exact (P.1.map_sub _ _).trans (max_le hjt_le (by
        rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring _) hzx1_le).trans_eq (mul_one 1)))
    exact hz P hjx0_le hzx1_le
  have hO_Δ : ∀ z ∈ O_tilde_set, Polynomial.aeval t Δ₀ * z ∈ A := by
    intro z hz
    have hce : ∀ i : Fin d, ∃ c : Polynomial ℚ,
        Polynomial.aeval t c = Algebra.trace ℚ⟮t⟯ F₀ (z * x₁ ^ i.val) := by
      intro i
      have hinj_jt : Function.Injective (Polynomial.aeval jt : Polynomial K →ₐ[K] E_K) :=
        transcendental_iff_injective.mp hm_hK.transcendental
      let eK : Polynomial K →ₐ[K] K⟮jt⟯ :=
        { toFun := fun p => ⟨Polynomial.aeval jt p, by
            induction p using Polynomial.induction_on' with
            | add r1 r2 h1 h2 => simp only [map_add]; exact K⟮jt⟯.add_mem h1 h2
            | monomial k c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
                Polynomial.aeval_X]
              exact K⟮jt⟯.mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.mem_adjoin_simple_self K jt) k)⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          commutes' := fun c => Subtype.ext (Polynomial.aeval_C jt c) }
      letI : Algebra (Polynomial K) K⟮jt⟯ := eK.toRingHom.toAlgebra
      haveI : IsScalarTower (Polynomial K) K⟮jt⟯ E_K :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : FaithfulSMul (Polynomial K) K⟮jt⟯ :=
        (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab =>
          hinj_jt (congrArg Subtype.val hab)
      haveI : IsFractionRing (Polynomial K) K⟮jt⟯ :=
        IsFractionRing.of_field (Polynomial K) K⟮jt⟯ fun w => by
          obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K w.val).mp w.property
          exact ⟨p, q, Subtype.ext hpq⟩
      have htr_int' : IsIntegral (Polynomial K) (Algebra.trace K⟮jt⟯ E_K (j (z * x₁ ^ i.val))) :=
        Algebra.isIntegral_trace (by
          rw [map_mul, map_pow]; exact (hO_intK z hz).mul (hint_jx1.pow i.val))
      obtain ⟨qK, hqK⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Polynomial K) (K := K⟮jt⟯)).mp htr_int'
      have hqK_val : Polynomial.aeval jt qK = j (Algebra.trace ℚ⟮t⟯ F₀ (z * x₁ ^ i.val)) :=
        (congrArg Subtype.val hqK).trans (htrace_compat _).symm
      obtain ⟨p1, p2, hp12⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp
        (Algebra.trace ℚ⟮t⟯ F₀ (z * x₁ ^ i.val)).property
      by_cases hp2_ne : p2 = 0
      · subst hp2_ne
        simp only [map_zero, div_zero] at hp12
        exact ⟨0, by rw [map_zero]; exact hp12.symm⟩
      have hmap_eq : Polynomial.map (algebraMap ℚ K) p1 = Polynomial.map (algebraMap ℚ K) p2 * qK := by
        apply hinj_jt
        have hp2_ev : Polynomial.aeval t p2 ≠ 0 := fun hz =>
          hp2_ne (transcendental_iff_injective.mp hm_h.transcendental (hz.trans (map_zero _).symm))
        have hmul : Polynomial.aeval t p1 = Polynomial.aeval t p2 *
            (Algebra.trace ℚ⟮t⟯ F₀ (z * x₁ ^ i.val) : F₀) :=
          ((div_eq_iff hp2_ev).mp hp12.symm).trans (mul_comm _ _)
        have := congrArg j hmul
        rw [map_mul, ← hqK_val] at this
        have hcomp (s : Polynomial ℚ) : j (Polynomial.aeval t s) =
            Polynomial.aeval jt (Polynomial.map (algebraMap ℚ K) s) := by
          induction s using Polynomial.induction_on' with
          | add r1 r2 h1 h2 => simp [map_add, h1, h2]
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, hExtK.commutes]
        simpa [hcomp, map_mul] using this
      obtain ⟨c, hc⟩ := dvd_of_map_dvd_field ⟨qK, hmap_eq⟩
      refine ⟨c, ?_⟩
      have hp2_ev : Polynomial.aeval t p2 ≠ 0 := fun hz =>
        hp2_ne (transcendental_iff_injective.mp hm_h.transcendental (hz.trans (map_zero _).symm))
      rw [hp12, hc, map_mul, mul_div_cancel_left₀ _ hp2_ev]
    choose c hc using hce
    obtain ⟨coeff, hcoeff, _⟩ := htrace_solve z c hc
    rw [hcoeff]; change _ ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁]); rw [hadj_eq]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self (1 : Fin 2))) i.val)
    induction coeff i using Polynomial.induction_on' with
    | add r1 r2 h1 h2 => simp only [map_add]; exact Subalgebra.add_mem _ h1 h2
    | monomial k q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self (0 : Fin 2))) k)
  -- Step 4: Õ is a finitely generated ℚ[t]-module (via Δ₀(t) • Õ ⊆ A), hence finite A-module.
  let O_sub : Submodule (Polynomial ℚ) F₀ := {
    carrier := O_tilde_set, add_mem' := fun {u v} hu hv P h0 h1 => by
      rw [map_add]; exact (P.1.map_add _ _).trans (max_le (hu P h0 h1) (hv P h0 h1))
    zero_mem' := fun P _ _ => by simp
    smul_mem' := fun r {u} hu P h0 h1 => by
      change P.1 (j (Polynomial.aeval t r * u)) ≤ 1
      rw [map_mul, map_mul]
      have hjt_le : P.1 jt ≤ 1 := by
        rw [hjt_eq]
        exact (P.1.map_add _ _).trans (max_le h0 (by
          rw [map_mul]; exact (mul_le_mul' (P.algebraMap_mem_ring _) h1).trans_eq (mul_one 1)))
      have hr_le : P.1 (j (Polynomial.aeval t r)) ≤ 1 := by
        have : j (Polynomial.aeval t r) = Polynomial.aeval jt (Polynomial.map (algebraMap ℚ K) r) := by
          induction r using Polynomial.induction_on' with
          | add r1 r2 h1' h2' => simp [map_add, h1', h2']
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, hExtK.commutes]
        rw [this]; exact P.valuation_aeval_le_one hjt_le _
      exact (mul_le_mul' hr_le (hu P h0 h1)).trans_eq (mul_one 1)
  }
  let A_mod : Submodule (Polynomial ℚ) F₀ :=
    Submodule.span (Polynomial ℚ) (Set.range fun i : Fin d => x₁ ^ i.val)
  have hA_le_mod : (A : Set F₀) ⊆ A_mod := by
    let c0 : ℚ := h.coeff (Finsupp.single (1 : Fin 2) d)
    have hc_ne' : c0 ≠ 0 := by simpa [c0, d, hdeg_one] using hc_ne
    let p_mon : Polynomial (Polynomial ℚ) :=
      Polynomial.C (Polynomial.C c0⁻¹) *
        ∑ m ∈ h.support, Polynomial.C (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) *
          Polynomial.X ^ m 1
    have hcd : p_mon.coeff d = 1 := by
      dsimp only [p_mon]
      rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) d)]
      · simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_same, pow_zero, mul_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_self, ← Polynomial.C_mul]
        show Polynomial.C (c0⁻¹ * h.coeff (Finsupp.single (1 : Fin 2) d)) = 1
        rw [show h.coeff (Finsupp.single (1 : Fin 2) d) = c0 from rfl, inv_mul_cancel₀ hc_ne', map_one]
      · intro m hm' hne'
        have hm_le := (le_totalDegree hm').trans htot.le
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
        have h1ne : m 1 ≠ d := fun he => hne' (Finsupp.ext fun i => by
          fin_cases i
          · simp only [Fin.zero_eta, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            omega
          · simp only [Fin.mk_one, Finsupp.single_eq_same]; exact he)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right h1ne.symm, mul_zero]
      · intro hns; exact (hns (MvPolynomial.mem_support_iff.mpr hc_ne')).elim
    have hp_deg : p_mon.natDegree = d := by
      have hle' : p_mon.natDegree ≤ d := by
        dsimp only [p_mon]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
        refine Finset.sup_le fun m hm' => ?_
        have hm_le := (le_totalDegree hm').trans htot.le
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm_le
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
      exact le_antisymm hle' (Polynomial.le_natDegree_of_ne_zero (by rw [hcd]; exact one_ne_zero))
    have hp_mon : p_mon.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg, hcd]
    have hp_ev : Polynomial.eval₂ (algebraMap (Polynomial ℚ) F₀) x₁ p_mon = 0 := by
      dsimp only [p_mon]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change _ * (Polynomial.eval₂RingHom (algebraMap (Polynomial ℚ) F₀) x₁) (∑ _ ∈ _, _) = 0
      rw [map_sum]
      have hsum : ∑ m ∈ h.support, (Polynomial.eval₂RingHom (algebraMap (Polynomial ℚ) F₀) x₁)
          (Polynomial.C (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) * Polynomial.X ^ m 1) =
          aeval ![t, x₁] h := by
        conv_rhs => rw [MvPolynomial.as_sum h, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
          Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        change Polynomial.aeval t (Polynomial.C (h.coeff m) * Polynomial.X ^ m 0) * x₁ ^ m 1 = _
        simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_assoc]
      rw [hsum, hm_h.aeval_eq_zero, mul_zero]
    have hpow_mem : ∀ k : ℕ, x₁ ^ k ∈ A_mod := by
      intro k
      let r : Polynomial (Polynomial ℚ) := Polynomial.X ^ k %ₘ p_mon
      have hr_ev : Polynomial.eval₂ (algebraMap (Polynomial ℚ) F₀) x₁ r = x₁ ^ k := by
        have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ k) p_mon
        have := congrArg (Polynomial.eval₂ (algebraMap (Polynomial ℚ) F₀) x₁) hdiv
        simpa [r, hp_ev] using this
      rw [← hr_ev]
      have hdeg_r : r.natDegree < d := by
        have hd_pos : 0 < d := by
          rw [show d = Module.finrank ℚ⟮t⟯ F₀ from hm_h.finrank_eq_degreeOf.symm]
          exact Module.finrank_pos
        have hlt : r.natDegree < p_mon.natDegree :=
          Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hp_mon (by
            intro h1; rw [h1, Polynomial.natDegree_one] at hp_deg; omega)
        omega
      rw [Polynomial.as_sum_range_C_mul_X_pow r]
      change (Polynomial.eval₂RingHom (algebraMap (Polynomial ℚ) F₀) x₁) (∑ _ ∈ _, _) ∈ A_mod
      rw [map_sum]
      refine A_mod.sum_mem fun i hi => ?_
      rw [Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      exact A_mod.smul_mem (r.coeff i) (Submodule.subset_span ⟨⟨i,
        Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hdeg_r⟩, rfl⟩)
    have hmul_pow : ∀ u ∈ A_mod, ∀ v ∈ A_mod, u * v ∈ A_mod := by
      intro u hu v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨k, rfl⟩; rw [← pow_add]; exact hpow_mem _
        · simp
        · intro a b _ _ ha hb; rw [mul_add]; exact A_mod.add_mem ha hb
        · intro p a _ ha
          rw [show x₁ ^ i.val * (p • a) = p • (x₁ ^ i.val * a) by
            change x₁ ^ i.val * (Polynomial.aeval t p * a) = Polynomial.aeval t p * (x₁ ^ i.val * a); ring]
          exact A_mod.smul_mem p ha
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact A_mod.add_mem ha hb
      · intro p a _ ha; rw [smul_mul_assoc]; exact A_mod.smul_mem p ha
    intro z hz
    change z ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁]) at hz
    rw [hadj_eq] at hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · have h10 : (Polynomial.X : Polynomial ℚ) • (x₁ ^ 0) ∈ A_mod :=
          A_mod.smul_mem (Polynomial.X : Polynomial ℚ) (hpow_mem 0)
        rw [pow_zero] at h10
        change Polynomial.aeval t (Polynomial.X : Polynomial ℚ) * 1 ∈ A_mod at h10
        rw [Polynomial.aeval_X, mul_one] at h10
        exact h10
      · simpa using hpow_mem 1
    · intro q
      have hq : algebraMap ℚ F₀ q = Polynomial.C q • (1 : F₀) := by
        change algebraMap ℚ F₀ q = Polynomial.aeval t (Polynomial.C q) * 1; simp
      rw [hq]; exact A_mod.smul_mem (Polynomial.C q) (by simpa using hpow_mem 0)
    · intro u v _ _ hu hv; exact A_mod.add_mem hu hv
    · intro u v _ _ hu hv; exact hmul_pow u hu v hv
  have hO_fg : O_sub.FG := by
    have hΔ_ne_F : Polynomial.aeval t Δ₀ ≠ 0 := fun hz =>
      hΔ_ne (transcendental_iff_injective.mp hm_h.transcendental (hz.trans (map_zero _).symm))
    let μΔ : O_sub →ₗ[Polynomial ℚ] A_mod := {
      toFun := fun z => ⟨Polynomial.aeval t Δ₀ * z.val, hA_le_mod (hO_Δ z.val z.property)⟩
      map_add' := fun u v => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r u => Subtype.ext (by
        change Polynomial.aeval t Δ₀ * (Polynomial.aeval t r * u.val) =
          Polynomial.aeval t r * (Polynomial.aeval t Δ₀ * u.val); ring)
    }
    have hμΔ_inj : Function.Injective μΔ := fun u v huv => Subtype.ext (mul_left_cancel₀ hΔ_ne_F (congrArg Subtype.val huv))
    haveI : Module.Finite (Polynomial ℚ) A_mod := Module.Finite.span_of_finite _ (Set.finite_range _)
    haveI : IsNoetherian (Polynomial ℚ) A_mod := inferInstance
    haveI : Module.Finite (Polynomial ℚ) O_sub :=
      Module.Finite.of_injective μΔ hμΔ_inj
    exact Module.Finite.fg_top.elim fun s hs => ⟨s.image Subtype.val, by
      have hmap := congrArg (Submodule.map O_sub.subtype) hs
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
      simpa [Finset.coe_image] using hmap⟩
  obtain ⟨Wgen, hWgen⟩ := hO_fg
  -- Step 5-6: Delegate Nullstellensatz + descent to conductor_nullstellensatz_step.
  have hW_mem : ∀ w ∈ Wgen, ∀ P : Place K E_K,
      P.1 (j x₀) ≤ 1 → P.1 (j x₁) ≤ 1 → P.1 (j w) ≤ 1 := fun w hw => by
    change w ∈ O_sub; rw [← hWgen]; exact Submodule.subset_span hw
  have hcond_all : ∀ r : A, (∀ w ∈ Wgen, r.val * w ∈ A) →
      ∀ z : F₀, (∀ P : Place K E_K, P.1 (j x₀) ≤ 1 → P.1 (j x₁) ≤ 1 → P.1 (j z) ≤ 1) →
      r.val * z ∈ A := by
    intro r hr z hz
    have hz' : z ∈ Submodule.span (Polynomial ℚ) (Wgen : Set F₀) := hWgen ▸ hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · intro w hw; exact hr w hw
    · simp
    · intro u v _ _ hu hv; rw [mul_add]; exact A.add_mem hu hv
    · intro p u _ hu
      change r.val * (Polynomial.aeval t p * u) ∈ A
      rw [show r.val * (Polynomial.aeval t p * u) = Polynomial.aeval t p * (r.val * u) by ring]
      refine A.mul_mem ?_ hu
      change Polynomial.aeval t p ∈ Algebra.adjoin ℚ (Set.range ![x₀, x₁])
      rw [hadj_eq]
      induction p using Polynomial.induction_on' with
      | add r1 r2 h1' h2' => simp only [map_add]; exact Subalgebra.add_mem _ h1' h2'
      | monomial k q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self (0 : Fin 2))) k)
  exact conductor_nullstellensatz_step habs hd hExtK hmK ha_van Wgen hW_mem hcond_all

end Conjectures.CenterManuscripts.NodeAlg
