import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ResultantNeZero

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth
namespace IsHomogeneousSquarefreeCondition
open Polynomial

theorem mvPolynomialIdentity_137 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem squarefreeInProof_3 {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem resultantNeZero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          mvPolynomialIdentity_137 _ F
  have hSquarefreeEqBy : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefreeInProof_3 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((optionEquivLeftEqAeval_2 F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, mvPolynomialIdentity_124 hF, coeffIdentity_90 hF, MvPolynomial.map_C]
    rfl
  have hdegImpl :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, mvPolynomialEqZero_12 hF hk, map_zero]
  have hMvPolynomialDistinct_3 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have hMvPolynomialIdentity_8 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm hdegImpl (le_natDegree_of_ne_zero hMvPolynomialDistinct_3)
  have hDerivativeMvPolynomial : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [derivativeEqNatDegree_2, hMvPolynomialIdentity_8]
  intro h0
  apply resultantNeZero_4 (fun h => hMvPolynomialDistinct_3 (by rw [h, coeff_zero]))
    (derivativeMulHdf _ hSquarefreeEqBy)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← hDerivativeMvPolynomial, ← hMvPolynomialIdentity_8] at this
  exact this

theorem castRingHomNeZero (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) c ≠ 0 := by
  have : CharP (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p]
  exact hc

theorem squarefreeAlgebraMap_2 {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hdegImpl : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (optionEquivLeftEqAeval_2 F 1 0))
    (ha : ψ (optionEquivLeftEqAeval_2 F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have hGt_9 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [mvPolynomialIdentity_137, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hNatDegreeLeN_2 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (optionEquivLeftEqAeval_2 F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have hDegreeEqWithBot : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, hdegImpl k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at hGt_9 hres hNatDegreeLeN_2 hDegreeEqWithBot
  have hDerivativeIdentity_9 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hDegreeEqWithBot 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) hDegreeEqWithBot hDerivativeIdentity_9
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have tendstoAtTop_26 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← hGt_9]
    exact hx'
  obtain ⟨h, hh⟩ := tendstoAtTop_26
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have h6Impl : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (optionEquivLeftEqAeval_2 F 1 0)) := by
    rw [← hNatDegreeLeN_2]
    have h1Impl : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1Impl d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit h6Impl ((Ne.isUnit ha).map MvPolynomial.C)
  have h8Impl : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h9Impl := h8Impl.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h9Impl

theorem resultantEqSylvester {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem m0Identity {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := detIsWeightedHomogeneous (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (sylvesterGtAddCases m n hP (derivativeGtSub hP))
  rw [← resultantEqSylvester] at hW
  exact mIdentity_5 _ _ hW

theorem coeffBound_2 (F : MvPolynomial (Fin 2) ℤ)
    (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ IsOpenIsConnectedCondition F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold IsOpenIsConnectedCondition
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sylvesterLeB (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤
        B := by
  induction j using Fin.addCases with
  | left k =>
    rw [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg ((i : ℕ) - (k : ℕ))
    · simpa only [Int.cast_zero, abs_zero] using hB
  | right k =>
    rw [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf ((i : ℕ) - (k : ℕ))
    · simpa only [Int.cast_zero, abs_zero] using hB

theorem resultantFactorial (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using sylvesterLeB f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem logIdentity_6 {d N : ℕ} {A Cc L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (hCoeffMemL : A ≤ L)
    (hcomapImpl : 1 ≤ Cc) (hC : Cc ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * Cc) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have hL1Impl : 1 ≤ L := hA1.trans hCoeffMemL
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLogBound : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have hLogIdentity_11 : 0 ≤ Real.log L := Real.log_nonneg hL1Impl
  have hLogEqBy : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogEqLogNonneg_19 : 0 ≤ Real.log d := Real.log_nonneg hd1Impl
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hNpos.le)
  have hNormEqLtOfLeOfLt_3 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hL0Impl : (0 : ℝ) < L := by linarith
  have hd0Impl : (0 : ℝ) < d := by linarith
  have hCc : Real.log Cc ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul hNormEqLtOfLeOfLt_3.ne' (by positivity), Real.log_pow, Real.log_mul hd0Impl.ne' hL0Impl.ne'] at this
    exact this
  have extraInProof : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) hCoeffMemL
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < Cc).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul hLogBound (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right hLogBound (by positivity)
  have hd2Impl : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have hD3EqAdd : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have distInProof_14 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right distInProof_14 hLogIdentity_11]

theorem resultantLeLog {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
        (ha : optionEquivLeftEqAeval_2 F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (logHeightLeFinrank : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    Arithmetic.intLogHeight (optionEquivLeftEqAeval_2 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (IsOpenIsConnectedCondition F)) := by
  have hMvPolynomialEqZero_2 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvPolynomialGtSub hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← logHeightLeFinrank, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have hL0Impl : 0 ≤ IsOpenIsConnectedCondition F := by unfold IsOpenIsConnectedCondition; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ IsOpenIsConnectedCondition F := by
    intro k
    obtain ⟨m, hm, -⟩ := mIdentity_5 (P.coeff k) _ (hMvPolynomialEqZero_2 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact coeffBound_2 F _
  have rEqZero : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, mvPolynomialEqZero_12 hhom hk, map_zero]
  have hDerivativeEqBy_3 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * IsOpenIsConnectedCondition F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ IsOpenIsConnectedCondition F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) hL0Impl
        _ = d * IsOpenIsConnectedCondition F := mul_comm _ _
    · rw [rEqZero (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hL0Impl
  have hres := resultantFactorial f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) hL0Impl)
    (fun k => (hfB k).trans (le_mul_of_one_le_left hL0Impl hd1Impl)) hDerivativeEqBy_3
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((optionEquivLeftEqAeval_2 F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hCoeffMemL : |((optionEquivLeftEqAeval_2 F 1 0 : ℤ) : ℝ)| ≤ IsOpenIsConnectedCondition F := by rw [coeffIdentity_90 hhom]; exact coeffBound_2 F _
  have hcomapImpl : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold Arithmetic.intLogHeight
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 hcomapImpl)]
  exact logIdentity_6 hd (by omega) hA1 hCoeffMemL hcomapImpl hres

theorem squarefreeMvPolynomial_3 (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ optionEquivLeftEqAeval_2 F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) F) := by
  refine squarefreeAlgebraMap_2 (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact mvPolynomialEqZero_12 hhom hk)
    (by rw [← hP, mvPolynomialIdentity_124 hhom, coeffIdentity_90 hhom]) (castRingHomNeZero p hpa) ?_
  intro h
  apply castRingHomNeZero p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end IsHomogeneousSquarefreeCondition

open Polynomial IsHomogeneousSquarefreeCondition in
theorem mvPolynomialFinSuccEquiv_5 : MvPolynomialArithmeticCondition_3 := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have hMvPolynomialEqZero_2 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvPolynomialGtSub hhom k
  have hr0 := IsHomogeneousSquarefreeCondition.resultantNeZero hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, logHeightLeFinrank, huniq⟩ := m0Identity hMvPolynomialEqZero_2 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨optionEquivLeftEqAeval_2 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    resultantLeLog hP hd hhom ha m0 logHeightLeFinrank hc, ?_⟩
  intro p _ hpD
  have hpa : ¬ (p : ℤ) ∣ optionEquivLeftEqAeval_2 F 1 0 := fun h => hpD (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => hpD (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefreeMvPolynomial_3 p hP hd hhom m0 hpa hpc⟩

end ExplicitBounds.RothTheorem

end
