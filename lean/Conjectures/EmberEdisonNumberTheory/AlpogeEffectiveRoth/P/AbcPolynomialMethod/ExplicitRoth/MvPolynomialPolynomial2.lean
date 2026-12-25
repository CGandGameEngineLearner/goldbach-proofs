import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.OneBound

section

noncomputable section
namespace ExplicitBounds.OneLeAbsCastAbsTheory
open Arithmetic Arithmetic.Roth
open MvPolynomial

def mvPolynomialInProof_191 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

def mvPolynomialPolynomial_16 : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

theorem c0InProof {d : ℕ} {β C0 C1 C0' c0InProof_2 : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ c0InProof_2)
    (hF : MvPolynomialIsHomogeneousCondition_43 d β C0 C1) : MvPolynomialIsHomogeneousCondition_43 d β C0' c0InProof_2 := by
  intro F hF1Impl hMap_2 x y hxy differentiableOnEqExp
  apply hF F hF1Impl hMap_2 x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [optionEquivLeftEqAeval_2])
  have hL := Real.log_nonneg (oneBound_28 hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

theorem mvPolynomialEqSupport_13 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [optionEquivLeftEqAeval_2, mvPolynomialInProof_191, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem mvPolynomialEqCastRingHom_2 {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ}
    (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval
        ((x : K) / y) := by
  rw [mvPolynomialEqSupport_13, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi2Impl : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have distInProof_13 : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi2Impl]
  rw [distInProof_13, div_pow]
  simp only [eq_intCast]
  field_simp

theorem mvPolynomialEqSupport_10 (d : ℕ) (f : Polynomial ℤ) :
    mvPolynomialInProof_191 d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold mvPolynomialInProof_191
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]

theorem mvPolynomialEqCoeff_16 (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (mvPolynomialInProof_191 d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [mvPolynomialEqSupport_10, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [if_neg]
    intro h
    apply hik
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]

theorem mvPolynomialEqCoefficientNorm (d : ℕ) (f : Polynomial ℤ) : IsOpenIsConnectedCondition (mvPolynomialInProof_191 d f) = coefficientNorm f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (mvPolynomialInProof_191 d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, mvPolynomialEqSupport_10, coeff_sum] at hm
    obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hNeInProof
    split_ifs at hNeInProof with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl hNeInProof
  unfold IsOpenIsConnectedCondition coefficientNorm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [mvPolynomialEqCoeff_16]

theorem mvPolynomialIsHomogeneous_12 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (mvPolynomialInProof_191 d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have hi2Impl : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

theorem mvPolynomialEqSupport_6 (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_191 d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [mvPolynomialInProof_191, map_sum]

theorem powEqPolynomial (a : ℚ) (i j : ℕ) :
    mvPolynomialPolynomial_16 (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : mvPolynomialPolynomial_16 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : mvPolynomialPolynomial_16 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : mvPolynomialPolynomial_16 (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := mvPolynomialPolynomial_16.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [mvPolynomialPolynomial_16, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem squarefreeMvPolynomial {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_191 d f)) := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, hPdef⟩ : ∃ P, P = mvPolynomialPolynomial_16
      (MvPolynomial.map (Int.castRingHom ℚ) (mvPolynomialInProof_191 d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [hPdef, mvPolynomialEqSupport_6, map_sum]
    simp only [powEqPolynomial]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr rEqZero
    exact_mod_cast this
  have hNatDegreeLeN : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have hLeadingCoeffEqCoeff_2 : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, hNatDegreeLeN, hPc, Nat.sub_self, pow_zero, mul_one]
  have hAsIdealIff : IsUnit P.leadingCoeff := by
    rw [hLeadingCoeffEqCoeff_2]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have hSubringGtMvPolynomial : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, hAEqAdd⟩ : ∃ A, A = mvPolynomialPolynomial_16 a := ⟨_, rfl⟩
  have hA : P = A * A * mvPolynomialPolynomial_16 b := by
    rw [hPdef, hb, map_mul, map_mul, hAEqAdd]
  have hYMembership : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ hAsIdealIff
    exact ⟨A.leadingCoeff * (mvPolynomialPolynomial_16 b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) *
      (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(mvPolynomialPolynomial_16 b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← hSubringGtMvPolynomial, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have hdegImpl : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (hYMembership.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← hdegImpl]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have hIsUnitEqBy_12 : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [hAEqAdd] at hIsUnitEqBy_12
  simpa using hIsUnitEqBy_12.map mvPolynomialPolynomial_16.symm

theorem mvPolynomialNeZero_10 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y ≠ 0 := by
  intro h0
  have hyqImpl : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := mvPolynomialEqCastRingHom_2 (K := ℚ) hd.le x y hyqImpl
  rw [h0, Int.cast_zero] at h
  have oneLeExpExp : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hyqImpl)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr oneLeExpExp
  have hdegImpl : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdegImpl] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

theorem castRingHomEqSupport (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem coefficientNormBound {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (hd1Impl : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ coefficientNorm f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ coefficientNorm f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [castRingHomEqSupport, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left
           (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have hi2Impl : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ coefficientNorm f := by
    unfold coefficientNorm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ coefficientNorm f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

theorem powBoundInProof_515 {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (hvImpl : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := powBoundInProof_515 hR hu hvImpl i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have hviImpl : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hvImpl i
    have hCastSuccIdentity_2 : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right hCastSuccIdentity_2 hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right hviImpl (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

theorem castRingHomEval {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (hvImpl : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * coefficientNorm f * R ^ d * |u - v| := by
  rw [castRingHomEqSupport, castRingHomEqSupport, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hi2Impl : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := powBoundInProof_515 hR hu hvImpl i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast hi2Impl) (pow_le_pow_right₀ hR hi2Impl)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * coefficientNorm f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold coefficientNorm
        ring

theorem neZeroPolynomial_5 {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (hSqrtBound_3 : β ≤ d - Real.sqrt (2 * d)) (hC0Impl : 0 ≤ C0) (hcomapImpl : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : MvPolynomialIsHomogeneousCondition_43 d β C0 C1) :
    PolynomialNatDegreeCondition_7 d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy differentiableOnEqExp
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hDPos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y ≠ 0 := mvPolynomialNeZero_10 hfd
      (by omega) hirr x y hy.ne'
  have hLc : IsOpenIsConnectedCondition (mvPolynomialInProof_191 d f) = coefficientNorm f := mvPolynomialEqCoefficientNorm d f
  have hL1Impl : 1 ≤ coefficientNorm f := by
    rw [← hLc]
    apply oneBound_28
    intro h
    apply hF0
    rw [h]
    simp [optionEquivLeftEqAeval_2]
  have hLogIdentity_11 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg hL1Impl
  have hA0Impl : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have hLogEqBy_9 : 4 + A + B * Real.log (coefficientNorm f) ≤ Real.log y := by
    nlinarith [mul_nonneg hcomapImpl hLogIdentity_11]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 hLogIdentity_11]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  push_neg at h1
  have hCastRingHomIdentity_3 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have eNNRealOfReal_10 : |α| ≤ coefficientNorm f := coefficientNormBound hfd (by omega) rEqZero hL1Impl hCastRingHomIdentity_3
  have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := castRingHomEval hfd (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR
      (by linarith : |α| ≤ coefficientNorm f + 1)
  rw [hCastRingHomIdentity_3, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have hvImpl := mvPolynomialEqCastRingHom_2 (K := ℝ) hfd.le x y hY.ne'
  have hvle : |((optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
    rw [hvImpl, abs_mul, abs_pow, abs_of_pos hY]
    exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have hcondImpl : C0 + C1 * Real.log (IsOpenIsConnectedCondition (mvPolynomialInProof_191 d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 hLogIdentity_11]
  have hlowImpl := hF (mvPolynomialInProof_191 d f) (mvPolynomialIsHomogeneous_12 hfd.le)
    (squarefreeMvPolynomial hfd hirr) x y hF0 hcondImpl
  have hDifferentiableOnIdentity : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have hAbsPosIdentity : 0 < coefficientNorm f := by linarith
  have hIdealEqPosOfNeZero : 0 < coefficientNorm f + 1 := by linarith
  have hCoefficientNormEqMulPos : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := mul_pos (mul_pos hDPos hAbsPosIdentity)
      (pow_pos hIdealEqPosOfNeZero d)
  have hLogEqBy : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hDPos
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hLogLePow_15 : Real.log (coefficientNorm f + 1) ≤ 1 + Real.log (coefficientNorm f) := by
    have h2 : coefficientNorm f + 1 ≤ 2 * coefficientNorm f := by linarith
    have := Real.log_le_log hIdealEqPosOfNeZero h2
    rw [Real.log_mul two_ne_zero hAbsPosIdentity.ne'] at this
    linarith
  have realInProof_80 : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log
      (coefficientNorm f) := by
    rw [Real.log_mul (mul_pos hDPos hAbsPosIdentity).ne' (pow_ne_zero _ hIdealEqPosOfNeZero.ne'),
      Real.log_mul hDPos.ne' hAbsPosIdentity.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hLogLePow_15 hDPos.le]
  have hLogEqLogNonneg_65 : 2 * d - 1 + (d + 1) * Real.log (coefficientNorm f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left hLogEqBy_9 hβ.le, mul_nonneg (sub_nonneg.mpr hB) hLogIdentity_11,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) hLogIdentity_11]
  have key : (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff hCoefficientNormEqMulPos (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have hexpImpl : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [hexpImpl]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := hDifferentiableOnIdentity
      _ < |((optionEquivLeftEqAeval_2 (mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| := hlowImpl
      _ ≤ (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := hvle
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _))
              (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

theorem sqrtCondition_2 : SqrtCondition_7 := by
  intro hR d hd β hβ hSqrtBound_3
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ hSqrtBound_3
  have filterInProof_54 : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact neZeroPolynomial_5 hd hβ hSqrtBound_3 (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (c0InProof (le_max_left _ _) (le_max_left _ _) hF)

end ExplicitBounds.OneLeAbsCastAbsTheory
