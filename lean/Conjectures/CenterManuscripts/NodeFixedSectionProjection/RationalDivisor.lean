import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.ShearTrace

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

private lemma rat_trace_matrix_base_change
    {F₀ E_K : Type} [Field F₀] [Algebra ℚ F₀] [Field E_K] [Algebra K E_K] [Algebra F₀ E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K)
    {t x₁ : F₀} {tK x₁K : E_K} (htK : tK = algebraMap F₀ E_K t) (hx₁K : x₁K = algebraMap F₀ E_K x₁)
    {d : ℕ} (htr_t : Transcendental ℚ t)
    (hint : @IsIntegral (Polynomial ℚ) F₀ _ _
      (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra x₁)
    [FiniteDimensional ℚ⟮t⟯ F₀] [Algebra.IsSeparable ℚ⟮t⟯ F₀]
    [FiniteDimensional K⟮tK⟯ E_K] [Algebra.IsSeparable K⟮tK⟯ E_K]
    (bQ : Basis (Fin d) ℚ⟮t⟯ F₀) (hbQ_val : ∀ j : Fin d, bQ j = x₁ ^ j.val)
    (bK : Basis (Fin d) K⟮tK⟯ E_K) (hbK_val : ∀ j : Fin d, bK j = x₁K ^ j.val) :
    ∃ Mmat : Fin d → Fin d → Polynomial ℚ,
      (Matrix.of Mmat).det ≠ 0 ∧
      (∀ i j : Fin d, Polynomial.aeval t (Mmat i j) = Algebra.trace ℚ⟮t⟯ F₀ (bQ i * bQ j)) ∧
      (∀ i j : Fin d, Algebra.trace K⟮tK⟯ E_K (bK i * bK j) =
        Polynomial.aeval tK ((Mmat i j).map (algebraMap ℚ K))) := by
  letI : Algebra (Polynomial ℚ) F₀ := (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra
  have hmem_polyQ : ∀ u : F₀, IsIntegral (Polynomial ℚ) u →
      ∃ p : Polynomial ℚ, Polynomial.aeval t p = Algebra.trace ℚ⟮t⟯ F₀ u := by
    intro u hu
    let eQ : Polynomial ℚ →ₐ[ℚ] ℚ⟮t⟯ :=
      { toFun := fun p => ⟨Polynomial.aeval t p, by
          induction p using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add]; exact ℚ⟮t⟯.add_mem ha hb
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              Polynomial.aeval_C, Polynomial.aeval_X]
            exact ℚ⟮t⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
              (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ t) k)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _)
        commutes' := fun q => Subtype.ext (by simp [Polynomial.algebraMap_eq]) }
    letI : Algebra (Polynomial ℚ) ℚ⟮t⟯ := eQ.toRingHom.toAlgebra
    haveI : IsScalarTower (Polynomial ℚ) ℚ⟮t⟯ F₀ :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : FaithfulSMul (Polynomial ℚ) ℚ⟮t⟯ :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab =>
        transcendental_iff_injective.mp htr_t (congrArg Subtype.val hab)
    haveI : IsFractionRing (Polynomial ℚ) ℚ⟮t⟯ :=
      IsFractionRing.of_field (Polynomial ℚ) ℚ⟮t⟯ fun z => by
        obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ z.val).mp z.property
        exact ⟨p, q, Subtype.ext hpq⟩
    have htr_int' : IsIntegral (Polynomial ℚ) (Algebra.trace ℚ⟮t⟯ F₀ u) :=
      Algebra.isIntegral_trace hu
    obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Polynomial ℚ) (K := ℚ⟮t⟯)).mp htr_int'
    exact ⟨p, congrArg Subtype.val hp⟩
  have hM_exists : ∀ i j : Fin d, ∃ p : Polynomial ℚ,
      Polynomial.aeval t p = Algebra.trace ℚ⟮t⟯ F₀ (bQ i * bQ j) := fun i j =>
    hmem_polyQ _ (by rw [hbQ_val, hbQ_val]; exact (hint.pow i.val).mul (hint.pow j.val))
  choose Mmat hMmat using hM_exists
  have hmap_ev : ∀ p : Polynomial ℚ,
      algebraMap F₀ E_K (Polynomial.aeval t p) = Polynomial.aeval tK (p.map (algebraMap ℚ K)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial k q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hExtK.commutes, htK]
  have htrace_eq_K : ∀ i j : Fin d,
      Algebra.trace K⟮tK⟯ E_K (bK i * bK j) =
        Polynomial.aeval tK ((Mmat i j).map (algebraMap ℚ K)) := by
    intro i j
    have hmul_mat : ∀ r c : Fin d,
        ((Algebra.leftMulMatrix bK (bK i * bK j)) r c : E_K) =
          algebraMap F₀ E_K ((Algebra.leftMulMatrix bQ (bQ i * bQ j)) r c : F₀) := by
      intro r c
      have hQ : bQ i * bQ j * bQ c = ∑ s : Fin d, (Algebra.leftMulMatrix bQ (bQ i * bQ j) s c : F₀) * bQ s := by
        simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply',
          Algebra.smul_def] using (bQ.sum_equivFun (bQ i * bQ j * bQ c)).symm
      have hK_eq : bK i * bK j * bK c =
          ∑ s : Fin d, algebraMap F₀ E_K ((Algebra.leftMulMatrix bQ (bQ i * bQ j) s c : F₀)) * bK s := by
        have := congrArg (algebraMap F₀ E_K) hQ
        simpa [hbQ_val, hbK_val, map_sum, map_mul, map_pow, hx₁K] using this
      have hK_unique := bK.equivFun.symm.injective (show bK.equivFun.symm
          (fun s => Algebra.leftMulMatrix bK (bK i * bK j) s c) =
          bK.equivFun.symm (fun s => ⟨algebraMap F₀ E_K (Algebra.leftMulMatrix bQ (bQ i * bQ j) s c : F₀), by
            have hz := (Algebra.leftMulMatrix bQ (bQ i * bQ j) s c).property
            obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp hz
            refine (IntermediateField.mem_adjoin_simple_iff K _).mpr
              ⟨p.map (algebraMap ℚ K), q.map (algebraMap ℚ K), ?_⟩
            have h1 := congrArg (algebraMap F₀ E_K) hpq
            rw [map_div₀, hmap_ev p, hmap_ev q] at h1
            exact h1⟩) by
        simp only [Basis.equivFun_symm_apply, Algebra.smul_def]
        exact ((by simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply',
          Algebra.smul_def] using (bK.sum_equivFun (bK i * bK j * bK c))) : _ = bK i * bK j * bK c).trans hK_eq)
      exact congrArg Subtype.val (congrFun hK_unique r)
    have htrK : Algebra.trace K⟮tK⟯ E_K (bK i * bK j) =
        ∑ r : Fin d, (Algebra.leftMulMatrix bK (bK i * bK j) r r : E_K) := by
      have := Algebra.trace_eq_matrix_trace bK (bK i * bK j)
      simpa [Matrix.trace] using congrArg Subtype.val this
    have htrQ : Algebra.trace ℚ⟮t⟯ F₀ (bQ i * bQ j) =
        ∑ r : Fin d, (Algebra.leftMulMatrix bQ (bQ i * bQ j) r r : F₀) := by
      have := Algebra.trace_eq_matrix_trace bQ (bQ i * bQ j)
      simpa [Matrix.trace] using congrArg Subtype.val this
    rw [htrK]
    simp_rw [hmul_mat]
    rw [← map_sum, ← htrQ, ← hMmat i j]
    exact hmap_ev (Mmat i j)
  have hΔ_ne0 : (Matrix.of Mmat).det ≠ 0 := by
    intro h0
    have hnd := traceForm_nondegenerate ℚ⟮t⟯ F₀
    have hdet0 : (Algebra.traceMatrix ℚ⟮t⟯ bQ).det = 0 := by
      have : algebraMap ℚ⟮t⟯ F₀ (Algebra.traceMatrix ℚ⟮t⟯ bQ).det =
          Polynomial.aeval t (Matrix.of Mmat).det := by
        change algebraMap ℚ⟮t⟯ F₀ (Algebra.traceMatrix ℚ⟮t⟯ bQ).det =
          (Polynomial.aeval t).toRingHom (Matrix.of Mmat).det
        rw [RingHom.map_det (Polynomial.aeval t).toRingHom (Matrix.of Mmat)]
        have heq := RingHom.map_det (algebraMap ℚ⟮t⟯ F₀) (Algebra.traceMatrix ℚ⟮t⟯ bQ)
        rw [heq]; congr 1; ext i j; exact (hMmat i j).symm
      exact FaithfulSMul.algebraMap_injective ℚ⟮t⟯ F₀ (by rw [this, h0, map_zero, map_zero])
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let x : F₀ := ∑ j, v j • bQ j
    have hx0 : x = 0 := hnd.1 x fun y => by
      obtain ⟨w, rfl⟩ := bQ.equivFun.symm.surjective y
      have hcol : ∀ i : Fin d, ∑ j : Fin d, v j * Algebra.trace ℚ⟮t⟯ F₀ (bQ j * bQ i) = 0 := by
        intro i
        have h0i : (Algebra.traceMatrix ℚ⟮t⟯ bQ).mulVec v i = 0 := congrFun hv0 i
        change ∑ j : Fin d, Algebra.trace ℚ⟮t⟯ F₀ (bQ i * bQ j) * v j = 0 at h0i
        rw [← h0i]; exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (v j), mul_comm (bQ j)]
      have hxy : x * bQ.equivFun.symm w = ∑ i : Fin d, ∑ j : Fin d, (w i * v j) • (bQ j * bQ i) := by
        dsimp only [x]; rw [Basis.equivFun_symm_apply, Finset.sum_mul]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (v j) (w i)]
      change Algebra.trace ℚ⟮t⟯ F₀ (x * bQ.equivFun.symm w) = 0
      rw [hxy, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum]
      have : ∑ j : Fin d, Algebra.trace ℚ⟮t⟯ F₀ ((w i * v j) • (bQ j * bQ i)) =
          w i * ∑ j : Fin d, v j * Algebra.trace ℚ⟮t⟯ F₀ (bQ j * bQ i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
          rw [map_smul, smul_eq_mul, mul_assoc]
      rw [this, hcol i, mul_zero]
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp bQ.linearIndependent v hx0))
  exact ⟨Mmat, hΔ_ne0, hMmat, htrace_eq_K⟩

private lemma poly_factor_X {K : Type} [Field K] (r : Polynomial K) (hr0 : r ≠ 0) :
    ∃ (k : ℕ) (r' : Polynomial K), r = Polynomial.X ^ k * r' ∧
      r' ∉ Ideal.span ({Polynomial.X} : Set (Polynomial K)) := by
  suffices ∀ n : ℕ, ∀ r : Polynomial K, r.natDegree ≤ n → r ≠ 0 →
      ∃ (k : ℕ) (r' : Polynomial K), r = Polynomial.X ^ k * r' ∧
        r' ∉ Ideal.span ({Polynomial.X} : Set (Polynomial K)) from
    this r.natDegree r le_rfl hr0
  intro n
  induction n with
  | zero =>
    intro r hd hr0
    refine ⟨0, r, by simp, fun hmem => ?_⟩
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q', hq'⟩ := hmem
    have h0r : r.eval 0 = 0 := by rw [hq']; simp
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)] at hr0 h0r
    simp at h0r; exact hr0 (by simp [h0r])
  | succ n ih =>
    intro r hd hr0
    by_cases h0r : r.eval 0 = 0
    · obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr h0r
      rw [Polynomial.C_0, sub_zero] at hq'
      have hq0 : q' ≠ 0 := fun hz => hr0 (by simp [hq', hz])
      have hqdeg : q'.natDegree ≤ n := by
        have := congrArg Polynomial.natDegree hq'
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X] at this
        omega
      obtain ⟨k, r', hr', hm'⟩ := ih q' hqdeg hq0
      exact ⟨k + 1, r', by rw [hq', hr']; ring, hm'⟩
    · refine ⟨0, r, by simp, fun hmem => ?_⟩
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨q', hq'⟩ := hmem
      exact h0r (by rw [hq']; simp)

private lemma natDeg_le_of_rev_eq {E_K : Type} [Field E_K] [Algebra K E_K]
    {tK : E_K} (htr_tK : Transcendental K tK) {m₀ : ℕ}
    {p r w : Polynomial K} (hw0 : w.eval 0 ≠ 0)
    (hpoly_eq : (Polynomial.aeval tK p) * (Polynomial.aeval tK⁻¹ w) =
      tK ^ m₀ * (Polynomial.aeval tK⁻¹ r)) :
    p.natDegree ≤ m₀ := by
  have htK_ne : tK ≠ 0 := fun h0 => htr_tK (h0 ▸ isAlgebraic_zero)
  let s : E_K := tK⁻¹
  let Ddeg := r.natDegree + w.natDegree
  let mkRev (q : Polynomial K) (N : ℕ) : Polynomial K :=
    ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ (N - k)
  have hrev_ev : ∀ (q : Polynomial K) (N : ℕ), q.natDegree ≤ N →
      tK ^ N * Polynomial.aeval s q = Polynomial.aeval tK (mkRev q N) := by
    intro q N hN
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    dsimp only [mkRev]; rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hN
    rw [Algebra.smul_def, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have : tK ^ N * s ^ k = tK ^ (N - k) := by
      have hs_eq : tK ^ N = tK ^ (N - k) * tK ^ k := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [hs_eq, mul_assoc, ← mul_pow, show tK * s = 1 from mul_inv_cancel₀ htK_ne, one_pow, mul_one]
    rw [show tK ^ N * (algebraMap K E_K (q.coeff k) * s ^ k) =
      algebraMap K E_K (q.coeff k) * (tK ^ N * s ^ k) by ring, this]
  have hpeq : p * mkRev w Ddeg = Polynomial.X ^ m₀ * mkRev r Ddeg := by
    apply transcendental_iff_injective.mp htr_tK
    simp only [map_mul, map_pow, Polynomial.aeval_X,
      ← hrev_ev w Ddeg (Nat.le_add_left _ _),
      ← hrev_ev r Ddeg (Nat.le_add_right _ _)]
    calc Polynomial.aeval tK p * (tK ^ Ddeg * Polynomial.aeval s w)
        = tK ^ Ddeg * (Polynomial.aeval tK p * Polynomial.aeval s w) := by ring
      _ = tK ^ Ddeg * (tK ^ m₀ * Polynomial.aeval s r) := by rw [hpoly_eq]
      _ = tK ^ m₀ * (tK ^ Ddeg * Polynomial.aeval s r) := by ring
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hw_coeff : (mkRev w Ddeg).coeff Ddeg = w.eval 0 := by
      dsimp only [mkRev]; rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          Polynomial.coeff_zero_eq_eval_zero]
      · intro k hk hk0
        have hk_le : k ≤ Ddeg := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (Nat.le_add_left _ _)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
      · intro hns; exact (hns (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
    have hw_rev_deg : (mkRev w Ddeg).natDegree = Ddeg :=
      le_antisymm
        ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)))
        (Polynomial.le_natDegree_of_ne_zero (hw_coeff.symm ▸ hw0))
    have hw_rev_ne : mkRev w Ddeg ≠ 0 := fun hz => hw0 (by rw [← hw_coeff, hz, Polynomial.coeff_zero])
    have hr_rev_le : (mkRev r Ddeg).natDegree ≤ Ddeg :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega))
    have hdeg_eq := congrArg Polynomial.natDegree hpeq
    rw [Polynomial.natDegree_mul hp0 hw_rev_ne, hw_rev_deg] at hdeg_eq
    have hrhs_le : (Polynomial.X ^ m₀ * mkRev r Ddeg).natDegree ≤ m₀ + Ddeg :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]; omega)
    omega

private lemma trace_poly_exists
    {E_K : Type} [Field E_K] [Algebra K E_K]
    {tK x₁K : E_K} {d : ℕ} {z : E_K}
    (htr_tK : Transcendental K tK)
    (hx1K_int : @IsIntegral (Polynomial K) E_K _ _
      (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra x₁K)
    (hz_int : @IsIntegral (Polynomial K) E_K _ _
      (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra z)
    [FiniteDimensional K⟮tK⟯ E_K]
    (i : Fin d) :
    ∃ p : Polynomial K,
      Polynomial.aeval tK p = Algebra.trace K⟮tK⟯ E_K (z * x₁K ^ i.val) := by
  letI : Algebra (Polynomial K) E_K := (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra
  let eK_poly : Polynomial K →ₐ[K] K⟮tK⟯ :=
    { toFun := fun p => ⟨Polynomial.aeval tK p, by
        induction p using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add]; exact K⟮tK⟯.add_mem ha hb
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
          exact K⟮tK⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
            (pow_mem (IntermediateField.mem_adjoin_simple_self K tK) k)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      commutes' := fun q => Subtype.ext (Polynomial.aeval_C tK q) }
  letI : Algebra (Polynomial K) K⟮tK⟯ := eK_poly.toRingHom.toAlgebra
  haveI : IsScalarTower (Polynomial K) K⟮tK⟯ E_K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul (Polynomial K) K⟮tK⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab =>
      transcendental_iff_injective.mp htr_tK (congrArg Subtype.val hab)
  haveI : IsFractionRing (Polynomial K) K⟮tK⟯ :=
    IsFractionRing.of_field (Polynomial K) K⟮tK⟯ fun w => by
      obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K w.val).mp w.property
      exact ⟨p, q, Subtype.ext hpq⟩
  have htr_int' : IsIntegral (Polynomial K) (Algebra.trace K⟮tK⟯ E_K (z * x₁K ^ i.val)) :=
    Algebra.isIntegral_trace (L := K⟮tK⟯) (hz_int.mul (hx1K_int.pow i.val))
  obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Polynomial K) (K := K⟮tK⟯)).mp htr_int'
  exact ⟨p, congrArg Subtype.val hp⟩

private lemma int_inf_of_pole_bounds
    {E_K R_inf : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    [CommRing R_inf] [Algebra K R_inf] [Algebra R_inf E_K] [IsScalarTower K R_inf E_K]
    {H_inf : Divisor K E_K} {tK x₁K : E_K} {d m₀ : ℕ} {qB : Polynomial ℚ} {f : E_K}
    (htr_tK : Transcendental K tK)
    (htK_ord_neg : ∀ P : Place K E_K, P ∈ H_inf.support → P.ord tK = -H_inf P)
    (htK_reg : ∀ P : Place K E_K, P.1 tK ≤ 1 ↔ P ∉ H_inf.support)
    (hH_pos : ∀ P : Place K E_K, P ∈ H_inf.support → 1 ≤ H_inf P)
    (hx1_ord_H : ∀ P : Place K E_K, P ∈ H_inf.support → -H_inf P ≤ P.ord x₁K)
    (hx1K_int : @IsIntegral (Polynomial K) E_K _ _
      (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra x₁K)
    (hx1K_ne : x₁K ≠ 0)
    (hqB_tK_ne : Polynomial.aeval tK (qB.map (algebraMap ℚ K)) ≠ 0)
    (hm0 : qB.natDegree + d + 1 ≤ m₀)
    (hz_reg : ∀ P : Place K E_K, P.1 tK ≤ 1 →
      P.1 (Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f) ≤ 1)
    (hf_ord_H : f ≠ 0 → ∀ P : Place K E_K, P ∈ H_inf.support → -H_inf P ≤ P.ord f)
    (hs_mem : ∃ rX : R_inf, algebraMap R_inf E_K rX = tK⁻¹)
    (i : Fin d) :
    IsIntegral R_inf (tK⁻¹ ^ m₀ * (Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f) * x₁K ^ i.val) := by
  let s : E_K := tK⁻¹
  let z : E_K := Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f
  have htK_ne : tK ≠ 0 := fun h0 => htr_tK (h0 ▸ isAlgebraic_zero)
  refine (isIntegral_iff_valuation_le_one (k := K)).mpr fun P hP => ?_
  have hs_reg : P.1 s ≤ 1 := by
    obtain ⟨rX, hrX⟩ := hs_mem
    have := hP rX
    rwa [hrX] at this
  by_cases hH : P ∈ H_inf.support
  · have ht_ord := htK_ord_neg P hH
    have hHP_pos : 1 ≤ H_inf P := hH_pos P hH
    by_cases hf0 : f = 0
    · simp [hf0]
    · apply P.valuation_le_one_iff.mpr
      change 0 ≤ P.1.ord (s ^ m₀ * (Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f) * x₁K ^ i.val)
      have hqB_ord : -((qB.natDegree : ℤ) * H_inf P) ≤
          P.ord (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) := by
        have hval_le : P.1 (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) ≤
            P.1 tK ^ qB.natDegree := by
          rw [Polynomial.aeval_eq_sum_range]
          have ht1 : 1 ≤ P.1 tK := by
            have := P.valuation_le_one_iff.not.mpr (by omega : ¬ 0 ≤ P.ord tK)
            exact (not_le.mp this).le
          exact P.1.map_sum_le fun k hk => by
            rw [Algebra.smul_def, map_mul]
            refine (mul_le_mul' (P.algebraMap_mem_ring _) ?_).trans_eq (one_mul _)
            rw [map_pow]
            have hk_le : k ≤ qB.natDegree :=
              (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans Polynomial.natDegree_map_le
            exact pow_le_pow_right₀ ht1 hk_le
        rw [← map_pow] at hval_le
        rw [← WithZero.exp_log ((map_ne_zero P.1).mpr hqB_tK_ne),
          ← WithZero.exp_log ((map_ne_zero P.1).mpr (pow_ne_zero _ htK_ne)), exp_le_exp] at hval_le
        have hlog_p : (P.1 (tK ^ qB.natDegree)).log = (qB.natDegree : ℤ) * H_inf P := by
          rw [map_pow, ← WithZero.exp_log ((map_ne_zero P.1).mpr htK_ne), ← exp_nsmul, log_exp, nsmul_eq_mul]
          have : (P.1 tK).log = -P.ord tK := by
            change (P.1 tK).log = -(-(P.1 tK).log); ring
          rw [this, ht_ord]; ring
        have hlo : P.ord (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) =
            -(P.1 (Polynomial.aeval tK (qB.map (algebraMap ℚ K)))).log := rfl
        omega
      have hf_ord : -H_inf P ≤ P.ord f := hf_ord_H hf0 P hH
      have hx1_ord : -H_inf P ≤ P.ord x₁K := hx1_ord_H P hH
      have hs_ord : P.ord s = H_inf P := by
        change P.1.ord tK⁻¹ = H_inf P; rw [P.1.ord_inv]; change -P.ord tK = H_inf P; omega
      rw [P.1.ord_mul (mul_ne_zero (pow_ne_zero _ (inv_ne_zero htK_ne)) (mul_ne_zero hqB_tK_ne hf0))
          (pow_ne_zero _ hx1K_ne),
        P.1.ord_mul (pow_ne_zero _ (inv_ne_zero htK_ne)) (mul_ne_zero hqB_tK_ne hf0),
        P.1.ord_mul hqB_tK_ne hf0, P.1.ord_pow, P.1.ord_pow]
      change 0 ≤ (m₀ : ℤ) * P.ord s +
        (P.ord (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) + P.ord f) +
        (i.val : ℤ) * P.ord x₁K
      have h1 : ((qB.natDegree : ℤ) + 1 + (i.val : ℤ)) * H_inf P ≤ (m₀ : ℤ) * H_inf P := by
        apply mul_le_mul_of_nonneg_right _ (by omega)
        have hi_lt : i.val < d := i.isLt
        omega
      have h2 : (i.val : ℤ) * (-H_inf P) ≤ (i.val : ℤ) * P.ord x₁K :=
        mul_le_mul_of_nonneg_left hx1_ord (Int.natCast_nonneg _)
      rw [hs_ord]; linarith
  · have ht_r : P.1 tK ≤ 1 := (htK_reg P).mpr hH
    have ht_u : P.1 tK = 1 := le_antisymm ht_r (by
      have h1 : P.1 (s * tK) = 1 := by simp [s, inv_mul_cancel₀ htK_ne]
      by_contra hlt; push Not at hlt
      exact (lt_of_le_of_lt (mul_le_of_le_one_left' hs_reg) hlt).not_ge (by rw [← map_mul, h1]))
    have hs_u : P.1 s = 1 := by
      have : P.1 s * P.1 tK = 1 := by rw [← map_mul, show s * tK = 1 from inv_mul_cancel₀ htK_ne, map_one]
      rwa [ht_u, mul_one] at this
    have hz_r : P.1 z ≤ 1 := hz_reg P ht_r
    have hx1_r : P.1 x₁K ≤ 1 := by
      letI : Algebra (Polynomial K) E_K := (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra
      exact (isIntegral_iff_valuation_le_one (R := Polynomial K) (k := K)).mp hx1K_int P fun Q => by
        change P.1 (Polynomial.aeval tK Q) ≤ 1
        rw [Polynomial.aeval_eq_sum_range]
        exact P.1.map_sum_le fun k _ => by
          rw [Algebra.smul_def, map_mul]
          exact (mul_le_mul' (P.algebraMap_mem_ring _) (by rw [map_pow]; exact pow_le_one' ht_r k)).trans_eq (mul_one 1)
    rw [map_mul, map_mul, map_pow, map_pow, hs_u, one_pow, one_mul]
    exact mul_le_one' hz_r (pow_le_one' hx1_r _)

private lemma trace_poly_deg_bound
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {H_inf : Divisor K E_K} {tK x₁K : E_K} {d m₀ : ℕ} {qB : Polynomial ℚ} {f : E_K}
    (htr_tK : Transcendental K tK)
    (hH_ne : H_inf.support.Nonempty)
    (htK_ord_neg : ∀ P : Place K E_K, P ∈ H_inf.support → P.ord tK = -H_inf P)
    (htK_reg : ∀ P : Place K E_K, P.1 tK ≤ 1 ↔ P ∉ H_inf.support)
    (hH_pos : ∀ P : Place K E_K, P ∈ H_inf.support → 1 ≤ H_inf P)
    (hx1_ord_H : ∀ P : Place K E_K, P ∈ H_inf.support → -H_inf P ≤ P.ord x₁K)
    (hx1K_int : @IsIntegral (Polynomial K) E_K _ _
      (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra x₁K)
    (hx1K_ne : x₁K ≠ 0)
    (hqB_tK_ne : Polynomial.aeval tK (qB.map (algebraMap ℚ K)) ≠ 0)
    (hm0 : qB.natDegree + d + 1 ≤ m₀)
    (hz_reg : ∀ P : Place K E_K, P.1 tK ≤ 1 →
      P.1 (Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f) ≤ 1)
    (hz_int : @IsIntegral (Polynomial K) E_K _ _
      (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra
      (Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f))
    (hf_ord_H : f ≠ 0 → ∀ P : Place K E_K, P ∈ H_inf.support → -H_inf P ≤ P.ord f)
    [FiniteDimensional K⟮tK⟯ E_K]
    (i : Fin d) :
    ∃ p : Polynomial K,
      p.natDegree ≤ m₀ ∧
      Polynomial.aeval tK p =
        Algebra.trace K⟮tK⟯ E_K ((Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f) * x₁K ^ i.val) := by
  let z : E_K := Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f
  obtain ⟨p, hp⟩ := trace_poly_exists htr_tK hx1K_int hz_int i
  refine ⟨p, ?_, hp⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  obtain ⟨P₀, hP₀⟩ := hH_ne
  have htK_ne : tK ≠ 0 := fun h0 => htr_tK (h0 ▸ isAlgebraic_zero)
  have hP0_pos : 1 ≤ H_inf P₀ := hH_pos P₀ hP₀
  have ht_ord : P₀.ord tK = -H_inf P₀ := htK_ord_neg P₀ hP₀
  have hs_le1 : P₀.1 tK⁻¹ ≤ 1 := by
    apply P₀.valuation_le_one_iff.mpr
    change 0 ≤ P₀.1.ord tK⁻¹; rw [P₀.1.ord_inv]; change 0 ≤ -P₀.ord tK; omega
  have ht_gt1 : 1 < P₀.1 tK := by
    by_contra hle; push Not at hle
    have := P₀.valuation_le_one_iff.mp hle; omega
  let R_inf : ValuationSubring K⟮tK⟯ := (P₀.1.comap (algebraMap K⟮tK⟯ E_K)).valuationSubring
  letI : Algebra K R_inf :=
    (RingHom.codRestrict (algebraMap K K⟮tK⟯) R_inf.toSubring fun c =>
      P₀.algebraMap_mem_ring c).toAlgebra
  haveI : IsScalarTower K R_inf E_K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let s_el : K⟮tK⟯ := ⟨tK⁻¹, K⟮tK⟯.inv_mem (IntermediateField.mem_adjoin_simple_self K tK)⟩
  have hint_inf : IsIntegral R_inf (tK⁻¹ ^ m₀ * z * x₁K ^ i.val) :=
    int_inf_of_pole_bounds htr_tK htK_ord_neg htK_reg hH_pos hx1_ord_H hx1K_int hx1K_ne
      hqB_tK_ne hm0 hz_reg hf_ord_H ⟨⟨s_el, hs_le1⟩, rfl⟩ i
  have htr_inf : IsIntegral R_inf (Algebra.trace K⟮tK⟯ E_K (tK⁻¹ ^ m₀ * z * x₁K ^ i.val)) :=
    Algebra.isIntegral_trace hint_inf
  obtain ⟨r_el, hr_el⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R_inf) (K := K⟮tK⟯)).mp htr_inf
  have hle1 : P₀.1 (tK⁻¹ ^ m₀ * Polynomial.aeval tK p) ≤ 1 := by
    have h1 : (algebraMap K⟮tK⟯ E_K) (Algebra.trace K⟮tK⟯ E_K (tK⁻¹ ^ m₀ * z * x₁K ^ i.val)) =
        tK⁻¹ ^ m₀ * Polynomial.aeval tK p := by
      have : tK⁻¹ ^ m₀ * z * x₁K ^ i.val = (s_el ^ m₀) • (z * x₁K ^ i.val) := by
        change _ = (tK⁻¹ ^ m₀) * (z * x₁K ^ i.val); ring
      rw [this, map_smul, Algebra.smul_def, map_mul]
      change tK⁻¹ ^ m₀ * ((Algebra.trace K⟮tK⟯ E_K) (z * x₁K ^ i.val) : E_K) =
        tK⁻¹ ^ m₀ * Polynomial.aeval tK p
      exact congrArg (tK⁻¹ ^ m₀ * ·) hp.symm
    have hr := r_el.property
    change P₀.1 (algebraMap K⟮tK⟯ E_K (algebraMap R_inf K⟮tK⟯ r_el)) ≤ 1 at hr
    rwa [hr_el, h1] at hr
  have hp_val : P₀.1 (Polynomial.aeval tK p) = P₀.1 tK ^ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
    have hlead : P₀.1 (p.coeff p.natDegree • tK ^ p.natDegree) = P₀.1 tK ^ p.natDegree := by
      rw [Algebra.smul_def, map_mul]
      change P₀.1 (algebraMap K E_K p.leadingCoeff) * P₀.1 (tK ^ p.natDegree) = _
      rw [P₀.2.2 _ (Polynomial.leadingCoeff_ne_zero.mpr hp0), one_mul, map_pow]
    have hlt : P₀.1 (∑ k ∈ Finset.range p.natDegree, p.coeff k • tK ^ k) <
        P₀.1 (p.coeff p.natDegree • tK ^ p.natDegree) := by
      rw [hlead]
      by_cases hd0 : p.natDegree = 0
      · rw [hd0]; simp
      · refine (P₀.1.map_sum_le (g := P₀.1 tK ^ (p.natDegree - 1)) fun k hk => ?_).trans_lt ?_
        · rw [Algebra.smul_def, map_mul]
          refine (mul_le_mul' (P₀.algebraMap_mem_ring _) ?_).trans_eq (one_mul _)
          rw [map_pow]
          exact pow_le_pow_right₀ ht_gt1.le (Nat.le_pred_of_lt (Finset.mem_range.mp hk))
        · exact pow_lt_pow_right₀ ht_gt1 (Nat.sub_lt (Nat.pos_of_ne_zero hd0) Nat.one_pos)
    rw [P₀.1.map_add_eq_of_lt_right hlt, hlead]
  have hpow_le : P₀.1 tK ^ p.natDegree ≤ P₀.1 tK ^ m₀ := by
    have hmul := mul_le_mul' hle1 (le_refl (P₀.1 tK ^ m₀))
    rw [one_mul, ← map_pow, ← map_mul,
      show tK⁻¹ ^ m₀ * Polynomial.aeval tK p * tK ^ m₀ = Polynomial.aeval tK p by
        rw [mul_comm (tK⁻¹ ^ m₀), mul_assoc, ← mul_pow, inv_mul_cancel₀ htK_ne, one_pow, mul_one],
      hp_val] at hmul
    rwa [map_pow] at hmul
  by_contra hgt; push Not at hgt
  exact (pow_lt_pow_right₀ ht_gt1 hgt).not_ge hpow_le

private lemma sections_vec_galois_inv
    {F₀ E_K : Type} [Field F₀] [Algebra ℚ F₀] [Field E_K] [Algebra K E_K] [Algebra F₀ E_K]
    [IsFunctionField K E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K)
    {x₀ x₁ t : F₀} {B : List (ℚ × ℚ)}
    {S_B : Finset (Place K E_K)}
    (hSB_mem : ∀ P : Place K E_K, P ∈ S_B ↔ ∃ u ∈ B,
      P ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
      P ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2))
    {H_inf D_K : Divisor K E_K}
    (hH_apply : ∀ P : Place K E_K, H_inf P = max (0 : ℤ) (max (-P.ord (algebraMap F₀ E_K x₀)) (-P.ord (algebraMap F₀ E_K x₁))))
    (hD_eq_def : D_K = H_inf + ∑ P ∈ S_B, Finsupp.single P 1)
    {Δ qB : Polynomial ℚ} {d N₀ : ℕ}
    (eIdx : Fin d × Fin (N₀ + 1) ≃ Fin (d * (N₀ + 1)))
    (coeffOf : ∀ f : E_K, f ∈ D_K.sections → Fin d → Polynomial K)
    (hcoeff_eq : ∀ f (hf : f ∈ D_K.sections),
      Polynomial.aeval (algebraMap F₀ E_K t) (Δ.map (algebraMap ℚ K)) *
        Polynomial.aeval (algebraMap F₀ E_K t) (qB.map (algebraMap ℚ K)) * f =
        ∑ j : Fin d, Polynomial.aeval (algebraMap F₀ E_K t) (coeffOf f hf j) *
          (algebraMap F₀ E_K x₁) ^ j.val)
    (hcoeff_uniq : ∀ (c₁ c₂ : Fin d → Polynomial K),
      (∑ j : Fin d, Polynomial.aeval (algebraMap F₀ E_K t) (c₁ j) * (algebraMap F₀ E_K x₁) ^ j.val) =
      (∑ j : Fin d, Polynomial.aeval (algebraMap F₀ E_K t) (c₂ j) * (algebraMap F₀ E_K x₁) ^ j.val) →
      c₁ = c₂)
    (toVecLin : D_K.sections →ₗ[K] (Fin (d * (N₀ + 1)) → K))
    (htoVec_apply : ∀ (f : D_K.sections) (r : Fin (d * (N₀ + 1))),
      toVecLin f r = (coeffOf f.val f.property (eIdx.symm r).1).coeff (eIdx.symm r).2.val)
    (σ : K ≃ₐ[ℚ] K) (v : Fin (d * (N₀ + 1)) → K) (hv : v ∈ LinearMap.range toVecLin) :
    (fun r => σ (v r)) ∈ LinearMap.range toVecLin := by
  classical
  let x₀K := algebraMap F₀ E_K x₀
  let x₁K := algebraMap F₀ E_K x₁
  let tK := algebraMap F₀ E_K t
  obtain ⟨f, hf⟩ := hv
  obtain ⟨σE, hσ_K, hσ_F⟩ := hExtK.exists_ringEquiv_extends σ
  have hσ_place : ∀ P : Place K E_K,
      ∃ Q : Place K E_K, (∀ z : E_K, Q.1 z = P.1 (σE z)) ∧ (∀ z : E_K, Q.ord z = P.ord (σE z)) := by
    intro P
    refine ⟨⟨P.1.comap σE.toRingHom,
      ⟨fun g => by obtain ⟨z, hz⟩ := P.2.1 g; exact ⟨σE.symm z, by change P.1 (σE (σE.symm z)) = g; rw [σE.apply_symm_apply, hz]⟩,
       fun a ha => by rw [Valuation.comap_apply]; change P.1 (σE (algebraMap K E_K a)) = 1; rw [hσ_K a]; exact P.2.2 (σ a) ((map_ne_zero σ).mpr ha)⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hσ_mem : σE f.val ∈ D_K.sections := by
    intro P
    obtain ⟨Q, hQ_val, hQ_ord⟩ := hσ_place P
    rw [← hQ_val]
    have hH_eq : H_inf Q = H_inf P := by
      rw [hH_apply, hH_apply, hQ_ord x₀K, hQ_ord x₁K,
        show σE x₀K = x₀K from hσ_F x₀, show σE x₁K = x₁K from hσ_F x₁]
    have hσ_fibre (z : E_K) (hz : σE z = z) (c : ℚ) :
        Q ∈ fibre K z (algebraMap ℚ K c) ↔ P ∈ fibre K z (algebraMap ℚ K c) := by
      have hlt_eq : Q.1 (z - algebraMap K E_K (algebraMap ℚ K c)) =
          P.1 (z - algebraMap K E_K (algebraMap ℚ K c)) := by
        rw [hQ_val, map_sub, hz, hσ_K, σ.commutes]
      have hval_lt_iff (R : Place K E_K) :
          R ∈ fibre K z (algebraMap ℚ K c) ↔
            R.1 (z - algebraMap K E_K (algebraMap ℚ K c)) < 1 := by
        constructor
        · intro hR
          have hsub : R ∈ fibre K (z - algebraMap K E_K (algebraMap ℚ K c)) 0 := by
            have := R.aeval_mem_fibre (fun _ : Fin 1 => hR)
              (X 0 - C (algebraMap ℚ K c) : MvPolynomial (Fin 1) K)
            simpa [map_sub, aeval_X, aeval_C] using this
          exact (R.valuation_lt_one_iff_of_mem_fibre hsub).mpr rfl
        · intro hlt
          have hreg : R.1 z ≤ 1 := by
            rw [show z = (z - algebraMap K E_K (algebraMap ℚ K c)) +
              algebraMap K E_K (algebraMap ℚ K c) by ring]
            exact (R.1.map_add _ _).trans (max_le hlt.le (R.algebraMap_mem_ring _))
          have hmem := R.mem_fibre_value R.deg_eq_one hreg
          have hsub : R ∈ fibre K (z - algebraMap K E_K (algebraMap ℚ K c))
              (R.value z - algebraMap ℚ K c) := by
            have := R.aeval_mem_fibre (fun _ : Fin 1 => hmem)
              (X 0 - C (algebraMap ℚ K c) : MvPolynomial (Fin 1) K)
            simpa [map_sub, aeval_X, aeval_C] using this
          have hv := (R.valuation_lt_one_iff_of_mem_fibre hsub).mp hlt
          rwa [sub_eq_zero.mp hv] at hmem
      rw [hval_lt_iff Q, hval_lt_iff P, hlt_eq]
    have hSB_iff : Q ∈ S_B ↔ P ∈ S_B := by
      rw [hSB_mem, hSB_mem]
      constructor <;> rintro ⟨u, hu, h0, h1⟩
      · exact ⟨u, hu, (hσ_fibre x₀K (hσ_F x₀) u.1).mp h0, (hσ_fibre x₁K (hσ_F x₁) u.2).mp h1⟩
      · exact ⟨u, hu, (hσ_fibre x₀K (hσ_F x₀) u.1).mpr h0, (hσ_fibre x₁K (hσ_F x₁) u.2).mpr h1⟩
    have hD_eq : D_K Q = D_K P := by
      rw [hD_eq_def]; simp only [Finsupp.coe_add, Pi.add_apply, hH_eq]
      congr 1
      have hsum_ind : ∀ R : Place K E_K,
          (∑ S ∈ S_B, Finsupp.single S (1 : ℤ)) R = if R ∈ S_B then 1 else 0 := fun R => by
        rw [show (∑ S ∈ S_B, Finsupp.single S (1 : ℤ)) R =
          ∑ S ∈ S_B, (Finsupp.single S (1 : ℤ)) R from map_sum (Finsupp.applyAddHom R) _ _]
        by_cases hR : R ∈ S_B
        · rw [ite_eq_left hR, Finset.sum_eq_single R (fun S _ hSR => by simp [hSR])
            (fun hn => (hn hR).elim), Finsupp.single_eq_same]
        · rw [ite_eq_right hR, Finset.sum_eq_zero fun S hS => by
            simp [show S ≠ R from fun he => hR (he ▸ hS)]]
      rw [hsum_ind Q, hsum_ind P]; simp only [hSB_iff]
    have := f.property Q
    rwa [hD_eq] at this
  refine ⟨⟨σE f.val, hσ_mem⟩, ?_⟩
  have hcoeff_σ : coeffOf (σE f.val) hσ_mem = fun j => (coeffOf f.val f.property j).map σ.toRingHom := by
    apply hcoeff_uniq
    rw [← hcoeff_eq _ hσ_mem]
    have hσ_ev : ∀ p : Polynomial K,
        σE (Polynomial.aeval tK p) = Polynomial.aeval tK (p.map σ.toRingHom) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial k q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hσ_K, show σE tK = tK from hσ_F t]
    have hσ_Q : ∀ p : Polynomial ℚ, σE (Polynomial.aeval tK (p.map (algebraMap ℚ K))) =
        Polynomial.aeval tK (p.map (algebraMap ℚ K)) := fun p => by
      rw [hσ_ev, Polynomial.map_map]; congr 2; ext q; exact σ.commutes q
    have h1 := congrArg σE (hcoeff_eq f.val f.property)
    rw [map_mul, map_mul, hσ_Q Δ, hσ_Q qB, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hσ_ev, show σE x₁K = x₁K from hσ_F x₁]
  funext r
  rw [htoVec_apply, hcoeff_σ, Polynomial.coeff_map, ← hf, htoVec_apply]; rfl

private lemma section_coeff_poly_bound
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {S_B : Finset (Place K E_K)} {H_inf D_K : Divisor K E_K}
    {tK x₁K : E_K} {d m₀ N₀ : ℕ} {qB : Polynomial ℚ}
    {Mmat : Fin d → Fin d → Polynomial ℚ}
    (htr_tK : Transcendental K tK)
    (hH_ne : H_inf.support.Nonempty)
    (hH_pos : ∀ P : Place K E_K, P ∈ H_inf.support → 1 ≤ H_inf P)
    (hdisj_B : ∀ P ∈ S_B, P ∉ H_inf.support)
    (hD_eq_def : D_K = H_inf + ∑ P ∈ S_B, Finsupp.single P 1)
    (htK_ord_neg : ∀ P : Place K E_K, P ∈ H_inf.support → P.ord tK = -H_inf P)
    (htK_reg : ∀ P : Place K E_K, P.1 tK ≤ 1 ↔ P ∉ H_inf.support)
    (hx1_ord_H : ∀ P : Place K E_K, P ∈ H_inf.support → -H_inf P ≤ P.ord x₁K)
    (hx1K_int : @IsIntegral (Polynomial K) E_K _ _
      (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra x₁K)
    (hx1K_ne : x₁K ≠ 0)
    (hqB_tK_ne : Polynomial.aeval tK (qB.map (algebraMap ℚ K)) ≠ 0)
    (hqB_vanish : ∀ P ∈ S_B, 1 ≤ P.ord (Polynomial.aeval tK (qB.map (algebraMap ℚ K))))
    (hm0 : qB.natDegree + d + 1 ≤ m₀)
    (hN0 : (Finset.univ.sup fun j : Fin d => Finset.univ.sup fun i : Fin d =>
      ((Matrix.of Mmat).adjugate j i).natDegree) + m₀ ≤ N₀)
    [FiniteDimensional K⟮tK⟯ E_K]
    (bK : Basis (Fin d) K⟮tK⟯ E_K)
    (hbK_val : ∀ j : Fin d, bK j = x₁K ^ j.val)
    (htrace_eq_K : ∀ i j : Fin d,
      Algebra.trace K⟮tK⟯ E_K (bK i * bK j) =
        Polynomial.aeval tK ((Mmat i j).map (algebraMap ℚ K)))
    {f : E_K} (hf : f ∈ D_K.sections) :
    ∃ coeff : Fin d → Polynomial K,
      (∀ j : Fin d, (coeff j).natDegree ≤ N₀) ∧
      Polynomial.aeval tK ((Matrix.of Mmat).det.map (algebraMap ℚ K)) *
        Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f =
        ∑ j : Fin d, Polynomial.aeval tK (coeff j) * x₁K ^ j.val := by
  classical
  let M : Matrix (Fin d) (Fin d) (Polynomial ℚ) := Matrix.of Mmat
  let Δ : Polynomial ℚ := M.det
  letI : Algebra (Polynomial K) E_K := (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra
  let z : E_K := Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f
  have hz_reg : ∀ P : Place K E_K, P.1 tK ≤ 1 → P.1 z ≤ 1 := by
    intro P hreg
    have hnotH : P ∉ H_inf.support := (htK_reg P).mp hreg
    by_cases hf0 : f = 0
    · simp [z, hf0]
    · have hord_f : -D_K P ≤ P.ord f := by
        have := hf P
        rw [← WithZero.exp_log ((map_ne_zero P.1).mpr hf0), exp_le_exp] at this
        have hlo : P.ord f = -(P.1 f).log := rfl
        omega
      have hDP : D_K P = if P ∈ S_B then 1 else 0 := by
        rw [hD_eq_def]; simp only [Finsupp.coe_add, Pi.add_apply,
          Finsupp.notMem_support_iff.mp hnotH, zero_add]
        rw [show (∑ Q ∈ S_B, Finsupp.single Q (1 : ℤ)) P =
          ∑ Q ∈ S_B, (Finsupp.single Q (1 : ℤ)) P from map_sum (Finsupp.applyAddHom P) _ _]
        by_cases hPB : P ∈ S_B
        · rw [ite_eq_left hPB, Finset.sum_eq_single P (fun Q _ hQP => by simp [hQP])
            (fun hn => (hn hPB).elim), Finsupp.single_eq_same]
        · rw [ite_eq_right hPB, Finset.sum_eq_zero fun Q hQ => by
            simp [show Q ≠ P from fun he => hPB (he ▸ hQ)]]
      apply P.valuation_le_one_iff.mpr
      change 0 ≤ P.1.ord z
      rw [P.1.ord_mul hqB_tK_ne hf0]
      change 0 ≤ P.ord (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) + P.ord f
      by_cases hPB : P ∈ S_B
      · have := hqB_vanish P hPB
        rw [hDP, ite_eq_left hPB] at hord_f; omega
      · have hqreg : 0 ≤ P.ord (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) := by
          apply P.valuation_le_one_iff.mp
          rw [Polynomial.aeval_eq_sum_range]
          exact P.1.map_sum_le fun k _ => by
            rw [Algebra.smul_def, map_mul]
            exact (mul_le_mul' (P.algebraMap_mem_ring _) (by rw [map_pow]; exact pow_le_one' hreg k)).trans_eq (mul_one 1)
        rw [hDP, ite_eq_right hPB] at hord_f; omega
  have hz_int : IsIntegral (Polynomial K) z :=
    isIntegral_iff_valuation_le_one.mpr fun P hP => by
      have hX : P.1 tK ≤ 1 := by
        have hpx := hP Polynomial.X
        change P.1 (Polynomial.aeval tK Polynomial.X) ≤ 1 at hpx
        rwa [Polynomial.aeval_X] at hpx
      exact hz_reg P hX
  have hc_exists : ∀ i : Fin d, ∃ p : Polynomial K,
      p.natDegree ≤ m₀ ∧ Polynomial.aeval tK p = Algebra.trace K⟮tK⟯ E_K (z * x₁K ^ i.val) := fun i =>
    trace_poly_deg_bound htr_tK hH_ne htK_ord_neg htK_reg hH_pos hx1_ord_H
      hx1K_int hx1K_ne hqB_tK_ne hm0 hz_reg hz_int
      (fun hf0 P hP => by
        have hDP : D_K P = H_inf P := by
          rw [hD_eq_def]; simp only [Finsupp.coe_add, Pi.add_apply]
          rw [show (∑ Q ∈ S_B, Finsupp.single Q (1 : ℤ)) P =
            ∑ Q ∈ S_B, (Finsupp.single Q (1 : ℤ)) P from map_sum (Finsupp.applyAddHom P) _ _,
            Finset.sum_eq_zero fun Q hQ => by
              simp [show Q ≠ P from fun he => hdisj_B Q hQ (he ▸ hP)], add_zero]
        have := hf P
        rw [← WithZero.exp_log ((map_ne_zero P.1).mpr hf0), exp_le_exp] at this
        have hlo : P.ord f = -(P.1 f).log := rfl
        omega)
      i
  choose c hc_deg hc_ev using hc_exists
  let coeff (j : Fin d) : Polynomial K := ∑ i : Fin d, (M.adjugate j i).map (algebraMap ℚ K) * c i
  refine ⟨coeff, fun j => ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
    have h1 : ((M.adjugate j i).map (algebraMap ℚ K)).natDegree + (c i).natDegree ≤
        (Finset.univ.sup fun j : Fin d => Finset.univ.sup fun i : Fin d =>
          (M.adjugate j i).natDegree) + m₀ :=
      Nat.add_le_add (Polynomial.natDegree_map_le.trans
        ((Finset.le_sup (f := fun i => (M.adjugate j i).natDegree) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun j => Finset.univ.sup fun i => (M.adjugate j i).natDegree)
            (Finset.mem_univ j)))) (hc_deg i)
    exact Polynomial.natDegree_mul_le.trans (h1.trans hN0)
  · let a : Fin d → K⟮tK⟯ := bK.equivFun z
    have hz_eq : z = ∑ k : Fin d, (a k : E_K) * bK k := by
      simpa [a, Algebra.smul_def] using (bK.sum_equivFun z).symm
    have hc_eq (i : Fin d) : Polynomial.aeval tK (c i) =
        ∑ k : Fin d, (a k : E_K) * Polynomial.aeval tK ((Mmat i k).map (algebraMap ℚ K)) := by
      rw [hc_ev i, ← hbK_val i, hz_eq, Finset.sum_mul, map_sum]
      change algebraMap K⟮tK⟯ E_K (∑ k : Fin d, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, show (a k : E_K) * (bK k * bK i) = a k • (bK i * bK k) by
        change (a k : E_K) * (bK k * bK i) = (a k : E_K) * (bK i * bK k)
        rw [mul_comm (bK k) (bK i)], map_smul, Algebra.smul_def, map_mul]
      exact congrArg ((a k : E_K) * ·) (htrace_eq_K i k)
    have hmul : ∑ j : Fin d, Polynomial.aeval tK (coeff j) * x₁K ^ j.val =
        ∑ k : Fin d, (a k : E_K) * (∑ j : Fin d,
          (∑ i : Fin d, Polynomial.aeval tK ((M.adjugate j i).map (algebraMap ℚ K)) *
            Polynomial.aeval tK ((Mmat i k).map (algebraMap ℚ K))) * bK j) := by
      simp only [coeff, map_sum, map_mul, Finset.sum_mul, hc_eq, hbK_val]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [show Polynomial.aeval tK (Δ.map (algebraMap ℚ K)) *
      Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f =
      Polynomial.aeval tK (Δ.map (algebraMap ℚ K)) * z by dsimp only [z]; ring,
      hmul, hz_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hadj : ∀ j k : Fin d,
        ∑ i : Fin d, Polynomial.aeval tK ((M.adjugate j i).map (algebraMap ℚ K)) *
          Polynomial.aeval tK ((Mmat i k).map (algebraMap ℚ K)) =
          if j = k then Polynomial.aeval tK (Δ.map (algebraMap ℚ K)) else 0 := by
      intro j k
      have h1 := congrFun (congrFun M.adjugate_mul j) k
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero] at h1
      have := congrArg (fun p : Polynomial ℚ => Polynomial.aeval tK (p.map (algebraMap ℚ K))) h1
      simpa [M, Matrix.of_apply, Polynomial.map_sum, Polynomial.map_mul, map_sum, map_mul,
        apply_ite] using this
    simp only [hadj, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma rat_shear_deg_eq {F₀ : Type} [Field F₀] [Algebra ℚ F₀]
    {l : Input} (hl : one l) {x₀ x₁ : F₀} {lam : ℚ}
    {h : MvPolynomial (Fin 2) ℚ} (hdeg1_h : h.degreeOf 1 = (polyQ l).totalDegree)
    (hm_h : IsPlaneModel h (x₀ + algebraMap ℚ F₀ lam * x₁) x₁)
    (hpull_eq : ∀ p : MvPolynomial (Fin 2) ℚ,
      aeval ![x₀, x₁] p = aeval ![x₀ + algebraMap ℚ F₀ lam * x₁, x₁]
        (aeval ![X 0 - C lam * X 1, X 1] p))
    (hm₀_ev : aeval ![x₀, x₁] (polyQ l) = 0)
    (hfin_Q : Module.finrank ℚ⟮x₀ + algebraMap ℚ F₀ lam * x₁⟯ F₀ = h.degreeOf 1) :
    (aeval ![X 0 - C lam * X 1, X 1] (polyQ l)).degreeOf (1 : Fin 2) = h.degreeOf 1 := by
  let t : F₀ := x₀ + algebraMap ℚ F₀ lam * x₁
  haveI : FiniteDimensional ℚ⟮t⟯ F₀ := hm_h.finiteDimensional
  let d : ℕ := h.degreeOf 1
  let h_sh : MvPolynomial (Fin 2) ℚ := aeval ![X 0 - C lam * X 1, X 1] (polyQ l)
  have hsh_ev : aeval ![t, x₁] h_sh = 0 := by
    have := hpull_eq (polyQ l); rw [hm₀_ev] at this; exact this.symm
  have hle_tot : h_sh.totalDegree ≤ (polyQ l).totalDegree := by
    dsimp only [h_sh]
    rw [MvPolynomial.as_sum (polyQ l), map_sum]
    refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    refine (totalDegree_mul _ _).trans (by
      rw [show (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (polyQ l |>.coeff m)) = C _ from rfl,
        totalDegree_C, zero_add]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (X 0 - C lam * X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
      have h2 := (totalDegree_pow _ (m 0)).trans (Nat.mul_le_mul_left _ h1)
      have h3 : ((X 1 : MvPolynomial (Fin 2) ℚ) ^ m 1).totalDegree ≤ m 1 :=
        (totalDegree_pow _ (m 1)).trans (by simp)
      have hmt := le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hmt
      rw [← MvPolynomial.as_sum (polyQ l)]; omega)
  have hle_d : h_sh.degreeOf 1 ≤ d := by
    have hd_eq : d = (polyQ l).totalDegree := by dsimp only [d]; rw [hdeg1_h]
    rw [hd_eq]; exact (degreeOf_le_totalDegree h_sh 1).trans hle_tot
  have hge_d : d ≤ h_sh.degreeOf 1 := by
    let h_sh_poly : Polynomial ℚ⟮t⟯ :=
      ∑ m ∈ h_sh.support, Polynomial.C (algebraMap ℚ ℚ⟮t⟯ (h_sh.coeff m) *
        (⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩ : ℚ⟮t⟯) ^ m 0) * Polynomial.X ^ m 1
    have hne_p : h_sh_poly ≠ 0 := fun h0 => by
      have hirr : Irreducible h_sh := by
        let shearQ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
          AlgEquiv.ofAlgHom (aeval ![X 0 - C lam * X 1, X 1]) (aeval ![X 0 + C lam * X 1, X 1])
            (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
            (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
        exact (irreducible_polyQ_of_absq hl.1).map shearQ
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hirr.ne_zero
      let k := m 1
      have hck := congrArg (fun r : Polynomial ℚ⟮t⟯ => r.coeff k) h0
      dsimp only [h_sh_poly] at hck
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hck
      simp only [Polynomial.lcoeff_apply] at hck
      have hval := congrArg Subtype.val hck
      change (ℚ⟮t⟯.val (∑ x ∈ h_sh.support, _)) = 0 at hval
      rw [map_sum] at hval
      let rk : Polynomial ℚ :=
        ∑ u ∈ h_sh.support.filter (fun u => u 1 = k), Polynomial.C (h_sh.coeff u) * Polynomial.X ^ u 0
      have hrk_ev : Polynomial.aeval t rk = 0 := by
        dsimp only [rk]; rw [map_sum, ← hval, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u 1 = k
        · rw [ite_eq_left hu, Polynomial.coeff_C_mul_X_pow, ite_eq_left hu.symm]
          simp [map_mul, map_pow]
        · rw [ite_eq_right hu, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hu)]
          simp
      have hrk0 : rk = 0 := transcendental_iff_injective.mp hm_h.transcendental (by simpa [t] using hrk_ev)
      have hcm := congrArg (fun r : Polynomial ℚ => r.coeff (m 0)) hrk0
      dsimp only [rk] at hcm
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcm
      simp only [Polynomial.lcoeff_apply] at hcm
      have hsum_eq :
          ∑ x ∈ h_sh.support.filter (fun u => u 1 = k),
            (Polynomial.C (h_sh.coeff x) * Polynomial.X ^ x 0).coeff (m 0) =
          (Polynomial.C (h_sh.coeff m) * Polynomial.X ^ m 0).coeff (m 0) :=
        Finset.sum_eq_single m
          (fun u hu hne => by
            have hu1 := (Finset.mem_filter.mp hu).2
            have hu0 : u 0 ≠ m 0 := fun h' => hne (Finsupp.ext fun i => by fin_cases i; exact h'; exact hu1)
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hu0.symm])
          (fun hn => (hn (Finset.mem_filter.mpr ⟨hm, rfl⟩)).elim)
      rw [hsum_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcm
      exact (mem_support_iff.mp hm) hcm
    have hev_p : Polynomial.aeval x₁ h_sh_poly = 0 := by
      rw [← hsh_ev, MvPolynomial.as_sum h_sh, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
    have hdvd : minpoly ℚ⟮t⟯ x₁ ∣ h_sh_poly := minpoly.dvd ℚ⟮t⟯ x₁ hev_p
    have hdeg_min : (minpoly ℚ⟮t⟯ x₁).natDegree = d := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ⟮t⟯) x₁)
      have htop : IntermediateField.adjoin ℚ⟮t⟯ ({x₁} : Set F₀) = ⊤ := by
        rw [eq_top_iff]
        have hsub : IntermediateField.adjoin ℚ ({t, x₁} : Set F₀) ≤
            (IntermediateField.adjoin ℚ⟮t⟯ ({x₁} : Set F₀)).restrictScalars ℚ := by
          apply IntermediateField.adjoin_le_iff.mpr
          intro w hw
          rcases Set.mem_insert_iff.mp hw with hw | hw
          · rw [hw]; exact IntermediateField.algebraMap_mem _ (⟨t, IntermediateField.mem_adjoin_simple_self ℚ t⟩ : ℚ⟮t⟯)
          · rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.mem_adjoin_simple_self ℚ⟮t⟯ x₁
        intro z _
        have hz : z ∈ IntermediateField.adjoin ℚ ({t, x₁} : Set F₀) := by
          rw [show IntermediateField.adjoin ℚ ({t, x₁} : Set F₀) = ⊤ from hm_h.adjoin_eq_top]; trivial
        exact hsub hz
      rw [show Module.finrank ℚ⟮t⟯ (IntermediateField.adjoin ℚ⟮t⟯ ({x₁} : Set F₀)) = Module.finrank ℚ⟮t⟯ F₀ from
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finrank_eq, hfin_Q] at h1
      exact h1.symm
    have hle_deg_p : h_sh_poly.natDegree ≤ h_sh.degreeOf 1 := by
      dsimp only [h_sh_poly]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_degreeOf_of_mem_support 1 hm))
    exact hdeg_min ▸ (Polynomial.natDegree_le_of_dvd hdvd hne_p).trans hle_deg_p
  exact le_antisymm hle_d hge_d

private lemma rat_basis_swap_one {F₀ E_K : Type} [Field F₀] [Field E_K]
    [Algebra K E_K] [Algebra F₀ E_K] [IsFunctionField K E_K]
    {D_K : Divisor K E_K} {n : ℕ} (hn : 0 < n) (hD_ell : D_K.ell = n)
    (h1_mem : algebraMap F₀ E_K 1 ∈ D_K.sections)
    (g' : Fin n → F₀)
    (hg'_span : Submodule.span K (Set.range fun i : Fin n => algebraMap F₀ E_K (g' i)) = D_K.sections) :
    ∃ g : Fin n → F₀,
      g ⟨0, hn⟩ = 1 ∧
      LinearIndependent K (fun i : Fin n => algebraMap F₀ E_K (g i)) ∧
      Submodule.span K (Set.range fun i : Fin n => algebraMap F₀ E_K (g i)) = D_K.sections := by
  have h1s := h1_mem
  rw [← hg'_span] at h1_mem
  obtain ⟨c1, hc1⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h1_mem
  have hex_nz : ∃ i₀ : Fin n, c1 i₀ ≠ 0 := by
    by_contra hh; push Not at hh
    rw [map_one] at hc1
    have h0 : ∑ i : Fin n, c1 i • algebraMap F₀ E_K (g' i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hh i, zero_smul]
    exact one_ne_zero (hc1.symm.trans h0)
  obtain ⟨i₀, hi₀⟩ := hex_nz
  let i_zero : Fin n := ⟨0, hn⟩
  let g_rep (i : Fin n) : F₀ := if i = i₀ then 1 else g' i
  let g (i : Fin n) : F₀ := g_rep (Equiv.swap i_zero i₀ i)
  have hg_rep_span : Submodule.span K (Set.range fun i : Fin n => algebraMap F₀ E_K (g_rep i)) =
      D_K.sections := by
    rw [← hg'_span]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only [g_rep]; split_ifs with hi
      · rw [hg'_span]; exact h1s
      · exact Submodule.subset_span ⟨i, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        have heq : algebraMap F₀ E_K (g' i) =
            (c1 i)⁻¹ • (algebraMap F₀ E_K 1 -
              ∑ j ∈ Finset.univ.erase i, c1 j • algebraMap F₀ E_K (g' j)) := by
          have hs : c1 i • algebraMap F₀ E_K (g' i) =
              algebraMap F₀ E_K 1 - ∑ j ∈ Finset.univ.erase i, c1 j • algebraMap F₀ E_K (g' j) := by
            have := Finset.add_sum_erase Finset.univ (fun j => c1 j • algebraMap F₀ E_K (g' j))
              (Finset.mem_univ i)
            rw [hc1] at this; exact eq_sub_of_add_eq this
          rw [← hs, inv_smul_smul₀ hi₀]
        dsimp only; rw [heq]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j hj =>
          Submodule.smul_mem _ _ ?_))
        · exact Submodule.subset_span ⟨i, by simp [g_rep]⟩
        · exact Submodule.subset_span ⟨j, by simp [g_rep, Finset.ne_of_mem_erase hj]⟩
      · exact Submodule.subset_span ⟨i, by simp [g_rep, hi]⟩
  have hg_span : Submodule.span K (Set.range fun i : Fin n => algebraMap F₀ E_K (g i)) =
      D_K.sections := by
    have hrng : (Set.range fun i : Fin n => algebraMap F₀ E_K (g i)) =
        (Set.range fun i : Fin n => algebraMap F₀ E_K (g_rep i)) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; exact ⟨Equiv.swap i_zero i₀ i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨Equiv.swap i_zero i₀ i, by simp [g]⟩
    rw [hrng]; exact hg_rep_span
  have hg_li : LinearIndependent K (fun i : Fin n => algebraMap F₀ E_K (g i)) := by
    haveI : FiniteDimensional K D_K.sections :=
      Module.finite_of_finrank_pos (by change 0 < D_K.ell; omega)
    have hli_sub : LinearIndependent K (fun i : Fin n =>
        (⟨algebraMap F₀ E_K (g i), hg_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩ : D_K.sections)) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank
        (by
          rintro ⟨f, hf⟩ _
          rw [← hg_span] at hf
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
          rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨c, Subtype.ext (by simpa using hc)⟩)
        (by simp [show Module.finrank K D_K.sections = n from hD_ell])
    exact hli_sub.map' D_K.sections.subtype (Submodule.ker_subtype _)
  exact ⟨g, by simp [g, g_rep, i_zero], hg_li, hg_span⟩

/-- For a curve `l` satisfying `one l` and smooth rational base points `B`,
there exist a plane model `F₀` over `ℚ` (integrally closed in `ℚ`), its constant extension
`E_K` over `K` of genus 1, the divisor `D_K = H_∞ + D_B` of degree `n = d + B.length`,
and a `ℚ`-rational tuple `g : Fin n → F₀` with `g 0 = 1` forming a `K`-basis of `D_K.sections`. -/
lemma exists_rat_basis_LD {l : Input} {B : List (ℚ × ℚ)} {e : Bool}
    (hl : one l) (hB_nd : B.Nodup) (hB_mem : ∀ u ∈ B, u ∈ Z l)
    (he0 : e = false → B = []) (he1 : e = true → ∀ u, ¬ bad l u) :
    let n := (poly l).totalDegree + B.length
    ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra ℚ F₀) (_ : IsFunctionField ℚ F₀)
      (_ : IsIntegrallyClosedIn ℚ F₀)
      (x₀ x₁ : F₀) (_ : IsPlaneModel (polyQ l) x₀ x₁)
      (E_K : Type) (_ : Field E_K) (_ : Algebra K E_K) (_ : Algebra F₀ E_K)
      (_ : IsFunctionField K E_K) (_ : IsConstantExtension ℚ F₀ K E_K)
      (S_B : Finset (Place K E_K))
      (g : Fin n → F₀),
      genus K E_K = 1 ∧
      IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁) ∧
      S_B.card = B.length ∧
      (∀ P : Place K E_K, P ∈ S_B ↔ ∃ u ∈ B,
        P ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
        P ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2)) ∧
      (∀ u ∈ B, ∃ P ∈ S_B,
        P ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
        P ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2) ∧
        ∀ Q : Place K E_K,
          Q ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
          Q ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2) → Q = P) ∧
      (let x₀K := algebraMap F₀ E_K x₀
       let x₁K := algebraMap F₀ E_K x₁
       let H_inf : Divisor K E_K :=
         ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
       let D_K : Divisor K E_K := H_inf + ∑ P ∈ S_B, Finsupp.single P 1
       D_K.deg = n ∧
       0 ≤ D_K ∧
       (∀ P ∈ S_B, P ∉ H_inf.support) ∧
       (∀ h0 : 0 < n, g ⟨0, h0⟩ = 1) ∧
       LinearIndependent K (fun i => algebraMap F₀ E_K (g i)) ∧
       Submodule.span K (Set.range fun i => algebraMap F₀ E_K (g i)) = D_K.sections) := by
  classical
  intro n
  have hd3 : 3 ≤ (poly l).totalDegree := three_le_totalDegree_of_one hl
  have hn3 : 3 ≤ n := by omega
  have hdeg1_Q : (polyQ l).degreeOf 1 ≠ 0 := degreeOf_one_ne_zero_of_one hl
  have hdeg0_K : (polyK l).degreeOf 0 ≠ 0 := by
    rw [polyK_eq_map_polyQ, degreeOf_map_eq_of_injective (algebraMap ℚ K).injective]
    exact degreeOf_zero_ne_zero_of_one hl
  obtain ⟨F₀, _, _, x₀, x₁, hm₀⟩ :=
    exists_isPlaneModel_of_irreducible (irreducible_polyQ_of_absq hl.1) hdeg1_Q
  haveI : IsFunctionField ℚ F₀ := hm₀.isFunctionField
  haveI : IsIntegrallyClosedIn ℚ F₀ := by
    refine hm₀.isIntegrallyClosedIn_of_irreducible_map ?_
    haveI : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ F₀) :=
      ⟨fun x => ((isIntegral_algebraMap_iff (A := algebraicClosure ℚ F₀) (B := F₀) (R := ℚ)).mp x.property).isAlgebraic⟩
    let j : algebraicClosure ℚ F₀ →ₐ[ℚ] K := IsAlgClosed.lift
    have hfac : ((MvPolynomial.map (algebraMap ℚ (algebraicClosure ℚ F₀)) (polyQ l)).map j.toRingHom) = polyK l := by
      rw [polyK_eq_map_polyQ, MvPolynomial.map_map,
        show j.toRingHom.comp (algebraMap ℚ (algebraicClosure ℚ F₀)) = algebraMap ℚ K from
          RingHom.ext fun q => j.commutes q]
    exact @irreducible_of_map_field _ _ _ _ j.toRingHom _ (by
      have hrat : (algebraMap ℚ (algebraicClosure ℚ F₀) : ℚ →+* _) =
          (@algebraMap ℚ (algebraicClosure ℚ F₀) _ _ (algebraicClosure ℚ F₀).algebra') :=
        RingHom.ext_rat _ _
      have h1 : Irreducible (MvPolynomial.map j.toRingHom
          (MvPolynomial.map (algebraMap ℚ (algebraicClosure ℚ F₀)) (polyQ l))) :=
        Eq.mpr (congrArg Irreducible hfac) hl.1
      rwa [hrat] at h1)
  obtain ⟨E_K, _, _, _, _, hExtK⟩ := exists_isConstantExtension ℚ F₀ K
  haveI : IsFunctionField K E_K := hExtK.isFunctionField
  let x₀K : E_K := algebraMap F₀ E_K x₀
  let x₁K : E_K := algebraMap F₀ E_K x₁
  have hmK : IsPlaneModel (polyK l) x₀K x₁K := by
    refine ⟨⟨hl.1, hExtK.transcendental hm₀.transcendental, ?_⟩, ?_⟩
    · rw [polyK_eq_map_polyQ]
      have h1 : aeval ![x₀K, x₁K] (MvPolynomial.map (algebraMap ℚ K) (polyQ l)) =
          eval₂ ((algebraMap K E_K).comp (algebraMap ℚ K)) ![x₀K, x₁K] (polyQ l) := by
        rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap K E_K).comp (algebraMap ℚ K) = (algebraMap F₀ E_K).comp (algebraMap ℚ F₀) := by
        ext q; exact (hExtK.commutes q).symm
      rw [h1, hcomp, show ![x₀K, x₁K] = (algebraMap F₀ E_K) ∘ ![x₀, x₁] by ext i; fin_cases i <;> rfl,
        ← eval₂_comp_left, show eval₂ (algebraMap ℚ F₀) ![x₀, x₁] (polyQ l) = aeval ![x₀, x₁] (polyQ l) from rfl,
        hm₀.aeval_eq_zero, map_zero]
    · have := hExtK.adjoin_image_eq_top hm₀.adjoin_eq_top
      simpa [Set.image_pair, x₀K, x₁K] using this
  have hgenK : genus K E_K = 1 := genus_eq_one_of_one hl hmK
  -- Build smooth places S_B corresponding to B.
  have hB_sm : ∀ u ∈ B, ∃ P : Place K E_K,
      P ∈ fibre K x₀K (algebraMap ℚ K u.1) ∧
      P ∈ fibre K x₁K (algebraMap ℚ K u.2) ∧
      ∀ Q : Place K E_K,
        Q ∈ fibre K x₀K (algebraMap ℚ K u.1) ∧
        Q ∈ fibre K x₁K (algebraMap ℚ K u.2) → Q = P := by
    intro u hu
    cases he : e with
    | false =>
      rw [he0 he] at hu; simp at hu
    | true =>
      have hnb := he1 he u
      have huZ : u ∈ Z l := hB_mem u hu
      have hsm_u : ∃ i : Fin 2, eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (pderiv i (polyK l)) ≠ 0 := by
        by_contra! hh
        apply hnb; refine ⟨huZ, fun i => ?_⟩
        apply (algebraMap ℚ K).injective
        have hpd_map : pderiv i (polyK l) = MvPolynomial.map (Int.castRingHom K) (pderiv i (poly l)) :=
          MvPolynomial.pderiv_map
        have h1 := hh i
        rw [hpd_map, eval_map] at h1
        rw [map_zero, ← h1]
        have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by ext; simp
        change (algebraMap ℚ K) (eval₂ (Int.castRingHom ℚ) ![u.1, u.2] (pderiv i (poly l))) = _
        rw [eval₂_comp_left, hcomp]
        congr 1; ext j; fin_cases j <;> rfl
      have hev_u : eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (polyK l) = 0 := by
        rw [show eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (polyK l) =
          aeval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (polyK l) from rfl,
          aeval_polyK_eq_aeval_poly]
        have h1 : aeval ![u.1, u.2] (poly l) = 0 := huZ
        have := congrArg (algebraMap ℚ K) h1
        rw [map_zero] at this
        have hcomp : aeval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (poly l) =
            algebraMap ℚ K (aeval ![u.1, u.2] (poly l)) := by
          have : (aeval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] K) =
              (IsScalarTower.toAlgHom ℤ ℚ K).comp (aeval ![u.1, u.2]) := by
            apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
          exact DFunLike.congr_fun this (poly l)
        exact hcomp.trans this
      obtain ⟨P, hP, huniq, _⟩ := smooth_point_unique_place hmK hdeg0_K
        ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] hev_u hsm_u
      exact ⟨P, by simpa using hP.1, by simpa using hP.2, fun Q hQ => huniq Q (by simpa using hQ)⟩
  let P_of (u : ℚ × ℚ) : Place K E_K :=
    if hu : u ∈ B then (hB_sm u hu).choose else Classical.arbitrary _
  have hP_of_spec (u : ℚ × ℚ) (hu : u ∈ B) :
      P_of u ∈ fibre K x₀K (algebraMap ℚ K u.1) ∧
      P_of u ∈ fibre K x₁K (algebraMap ℚ K u.2) ∧
      ∀ Q : Place K E_K,
        Q ∈ fibre K x₀K (algebraMap ℚ K u.1) ∧
        Q ∈ fibre K x₁K (algebraMap ℚ K u.2) → Q = P_of u := by
    simp only [P_of, dif_pos hu]
    exact (hB_sm u hu).choose_spec
  let S_B : Finset (Place K E_K) := B.toFinset.image P_of
  have hP_of_inj : Set.InjOn P_of (B.toFinset : Set (ℚ × ℚ)) := by
    intro u hu v hv heq
    have hu' := List.mem_toFinset.mp hu
    have hv' := List.mem_toFinset.mp hv
    have hsu := hP_of_spec u hu'
    have hsv := hP_of_spec v hv'
    rw [heq] at hsu
    have e1 := (algebraMap ℚ K).injective (fibre.unique hsu.1 hsv.1)
    have e2 := (algebraMap ℚ K).injective (fibre.unique hsu.2.1 hsv.2.1)
    exact Prod.ext e1 e2
  have hSB_card : S_B.card = B.length := by
    rw [Finset.card_image_of_injOn hP_of_inj, List.toFinset_card_of_nodup hB_nd]
  have hSB_mem (P : Place K E_K) : P ∈ S_B ↔ ∃ u ∈ B,
      P ∈ fibre K x₀K (algebraMap ℚ K u.1) ∧ P ∈ fibre K x₁K (algebraMap ℚ K u.2) := by
    constructor
    · intro hP
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hP
      have hu' := List.mem_toFinset.mp hu
      exact ⟨u, hu', (hP_of_spec u hu').1, (hP_of_spec u hu').2.1⟩
    · rintro ⟨u, hu, h0, h1⟩
      exact Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu,
        ((hP_of_spec u hu).2.2 P ⟨h0, h1⟩).symm⟩
  -- Define H_inf and D_K.
  let H_inf : Divisor K E_K :=
    ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
  let D_K : Divisor K E_K := H_inf + ∑ P ∈ S_B, Finsupp.single P 1
  let S_inf : Finset (Place K E_K) := (poles K x₀K).support ∪ (poles K x₁K).support
  have hH_apply (P : Place K E_K) :
      H_inf P = max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)) := by
    dsimp only [H_inf]
    rw [finsum_eq_sum_of_support_subset _ (s := S_inf) (by
      intro Q hQ; rw [Function.mem_support] at hQ; by_contra hn; apply hQ
      have a0 : 0 ≤ Q.ord x₀K := by
        by_contra hl; exact hn (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hl]))
      have a1 : 0 ≤ Q.ord x₁K := by
        by_contra hl; exact hn (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hl]))
      simp [a0, a1])]
    rw [show (∑ x ∈ S_inf, Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀K) (-x.ord x₁K)))) P =
      ∑ x ∈ S_inf, (Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀K) (-x.ord x₁K)))) P from
      map_sum (Finsupp.applyAddHom P) _ _]
    by_cases hP : P ∈ S_inf
    · rw [Finset.sum_eq_single P (fun Q _ hQP => by simp [hQP]) (fun hn => (hn hP).elim),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero (fun Q hQ => by simp [show Q ≠ P from fun he => hP (he ▸ hQ)])]
      have a0 : 0 ≤ P.ord x₀K := by
        by_contra hl; exact hP (Finset.mem_union_left _ (by simp [poles_apply, not_le.mp hl]))
      have a1 : 0 ≤ P.ord x₁K := by
        by_contra hl; exact hP (Finset.mem_union_right _ (by simp [poles_apply, not_le.mp hl]))
      symm; simp [a0, a1]
  have hH_deg : H_inf.deg = (poly l).totalDegree := by
    have := deg_polar_divisor_eq_totalDegree hmK
    rw [totalDegree_polyK] at this
    exact this
  have hD_deg : D_K.deg = n := by
    dsimp only [D_K]
    rw [map_add, map_sum, hH_deg]
    simp only [Divisor.deg_single, Place.deg_eq_one, Nat.cast_one, mul_one,
      Finset.sum_const, nsmul_eq_mul, hSB_card]
    push_cast; rfl
  have hdisj_B : ∀ P ∈ S_B, P ∉ H_inf.support := by
    intro P hP hH
    obtain ⟨u, _, h0, h1⟩ := (hSB_mem P).mp hP
    have h0' : 0 ≤ P.ord x₀K := P.valuation_le_one_iff.mp (fibre.valuation_le_one h0)
    have h1' : 0 ≤ P.ord x₁K := P.valuation_le_one_iff.mp (fibre.valuation_le_one h1)
    have hne : H_inf P ≠ 0 := Finsupp.mem_support_iff.mp hH
    rw [hH_apply] at hne; omega
  have hD_nonneg : 0 ≤ D_K := by
    intro P
    simp only [D_K, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    have h1 : 0 ≤ H_inf P := by rw [hH_apply]; omega
    have h2 : 0 ≤ (∑ Q ∈ S_B, Finsupp.single Q (1 : ℤ)) P := by
      rw [show (∑ Q ∈ S_B, Finsupp.single Q (1 : ℤ)) P =
        ∑ Q ∈ S_B, (Finsupp.single Q (1 : ℤ)) P from map_sum (Finsupp.applyAddHom P) _ _]
      exact Finset.sum_nonneg fun Q _ => by
        by_cases hQP : Q = P <;> simp [hQP]
    omega
  have hD_ell : D_K.ell = n := by
    have h := Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D_K) (by rw [hD_deg, hgenK]; omega)
    rw [hD_deg, hgenK] at h; omega
  -- Choose a nonzero ℚ-linear shear t = x₀ + lam * x₁ avoiding pole-cancellation values.
  let badLam : Finset K := insert 0 (S_inf.biUnion fun P =>
    if P.ord x₀K ≤ P.ord x₁K then
      if P.value (x₁K / x₀K) = 0 then ∅ else {-(P.value (x₁K / x₀K))⁻¹}
    else ∅)
  obtain ⟨lam, h, hlam_bad, hc_ne, htot, hdeg1_h, hm_h, hpull_eq, hadj_eq, hint⟩ :=
    exists_rat_shear hm₀ badLam
  have hlam_ne0 : lam ≠ 0 := fun hz =>
    hlam_bad (by rw [hz, map_zero]; exact Finset.mem_insert_self _ _)
  have hlam_pole : algebraMap ℚ K lam ∉ S_inf.biUnion fun P =>
      if P.ord x₀K ≤ P.ord x₁K then
        if P.value (x₁K / x₀K) = 0 then ∅ else {-(P.value (x₁K / x₀K))⁻¹}
      else ∅ := fun hmem => hlam_bad (Finset.mem_insert_of_mem hmem)
  let t : F₀ := x₀ + algebraMap ℚ F₀ lam * x₁
  let tK : E_K := algebraMap F₀ E_K t
  have htK_eq : tK = x₀K + algebraMap K E_K (algebraMap ℚ K lam) * x₁K := by
    dsimp only [tK, t, x₀K, x₁K]
    rw [map_add, map_mul, show algebraMap F₀ E_K (algebraMap ℚ F₀ lam) =
      algebraMap K E_K (algebraMap ℚ K lam) from hExtK.commutes lam]
  -- Show P.ord tK = -H_inf P at every pole P ∈ H_inf.support, and P.1 tK ≤ 1 elsewhere.
  have htK_ord_neg : ∀ P : Place K E_K, P ∈ H_inf.support → P.ord tK = -H_inf P := by
    intro P hH
    have hne : H_inf P ≠ 0 := Finsupp.mem_support_iff.mp hH
    rw [hH_apply] at hne ⊢
    have hx0_ne : x₀K ≠ 0 := fun h0 => hmK.transcendental (h0 ▸ isAlgebraic_zero)
    by_cases hle : P.ord x₀K ≤ P.ord x₁K
    · have hneg0 : P.ord x₀K < 0 := by omega
      have hquot_reg : P.1 (x₁K / x₀K) ≤ 1 := by
        by_cases hx1 : x₁K = 0
        · simp [hx1]
        · apply P.valuation_le_one_iff.mpr
          change 0 ≤ P.1.ord (x₁K / x₀K)
          rw [P.1.ord_div hx1 hx0_ne]
          change 0 ≤ P.ord x₁K - P.ord x₀K; omega
      have hmem_q := P.mem_fibre_value P.deg_eq_one hquot_reg
      have hmem_s : P ∈ fibre K (1 + algebraMap K E_K (algebraMap ℚ K lam) * (x₁K / x₀K))
          (1 + algebraMap ℚ K lam * P.value (x₁K / x₀K)) := by
        have := P.aeval_mem_fibre (fun _ : Fin 1 => hmem_q)
          (1 + C (algebraMap ℚ K lam) * X 0 : MvPolynomial (Fin 1) K)
        simpa [map_add, map_mul, map_one, aeval_X] using this
      have hne_val : 1 + algebraMap ℚ K lam * P.value (x₁K / x₀K) ≠ 0 := by
        intro hz
        by_cases hv0 : P.value (x₁K / x₀K) = 0
        · rw [hv0, mul_zero, add_zero] at hz; exact one_ne_zero hz
        · apply hlam_pole
          have hPS : P ∈ S_inf := Finset.mem_union_left _ (by simp [poles_apply, hneg0])
          refine Finset.mem_biUnion.mpr ⟨P, hPS, ?_⟩
          rw [ite_eq_left hle, ite_eq_right hv0, Finset.mem_singleton]
          field_simp; linear_combination hz
      have hsu : P.1 (1 + algebraMap K E_K (algebraMap ℚ K lam) * (x₁K / x₀K)) = 1 :=
        le_antisymm (fibre.valuation_le_one hmem_s)
          (not_lt.mp ((P.valuation_lt_one_iff_of_mem_fibre hmem_s).not.mpr hne_val))
      have hfact : tK = x₀K * (1 + algebraMap K E_K (algebraMap ℚ K lam) * (x₁K / x₀K)) := by
        rw [htK_eq]; field_simp [hx0_ne]
      have hu_ne : 1 + algebraMap K E_K (algebraMap ℚ K lam) * (x₁K / x₀K) ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hsu; exact zero_ne_one hsu
      have hord_t : P.ord tK = P.ord x₀K := by
        change P.1.ord tK = P.1.ord x₀K
        rw [hfact, P.1.ord_mul hx0_ne hu_ne, (P.1.ord_eq_zero_iff hu_ne).mpr hsu, add_zero]
      omega
    · push Not at hle
      have hneg1 : P.ord x₁K < 0 := by omega
      have hx1_ne : x₁K ≠ 0 := fun h0 => by simp [h0] at hneg1
      have hlt_val : P.1 (x₀K / x₁K) < 1 := by
        rw [P.valuation_lt_one_iff (div_ne_zero hx0_ne hx1_ne)]
        change 0 < P.1.ord (x₀K / x₁K)
        rw [P.1.ord_div hx0_ne hx1_ne]
        change 0 < P.ord x₀K - P.ord x₁K; omega
      have hvl : P.1 (algebraMap K E_K (algebraMap ℚ K lam)) = 1 :=
        P.2.2 _ ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hlam_ne0)
      have hsu : P.1 (x₀K / x₁K + algebraMap K E_K (algebraMap ℚ K lam)) = 1 := by
        rw [P.1.map_add_eq_of_lt_right (by rwa [hvl]), hvl]
      have hfact : tK = x₁K * (x₀K / x₁K + algebraMap K E_K (algebraMap ℚ K lam)) := by
        rw [htK_eq]; field_simp [hx1_ne]
      have hu_ne : x₀K / x₁K + algebraMap K E_K (algebraMap ℚ K lam) ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hsu; exact zero_ne_one hsu
      have hord_t : P.ord tK = P.ord x₁K := by
        change P.1.ord tK = P.1.ord x₁K
        rw [hfact, P.1.ord_mul hx1_ne hu_ne, (P.1.ord_eq_zero_iff hu_ne).mpr hsu, add_zero]
      omega
  have htK_reg : ∀ P : Place K E_K, P.1 tK ≤ 1 ↔ P ∉ H_inf.support := by
    intro P
    constructor
    · intro hreg hH
      have hne : H_inf P ≠ 0 := Finsupp.mem_support_iff.mp hH
      have hpos : 0 < H_inf P := by rw [hH_apply] at hne ⊢; omega
      have := P.valuation_le_one_iff.mp hreg
      have := htK_ord_neg P hH
      omega
    · intro hnotH
      have h0 : 0 ≤ P.ord x₀K := by
        by_contra hl; apply hnotH; rw [Finsupp.mem_support_iff, hH_apply]; omega
      have h1 : 0 ≤ P.ord x₁K := by
        by_contra hl; apply hnotH; rw [Finsupp.mem_support_iff, hH_apply]; omega
      rw [htK_eq]
      refine (P.1.map_add _ _).trans (max_le (P.valuation_le_one_iff.mpr h0) ?_)
      rw [map_mul]
      exact (mul_le_mul' (P.algebraMap_mem_ring _) (P.valuation_le_one_iff.mpr h1)).trans_eq (mul_one 1)
  -- x₁K is integral over K[tK] (since x₁ is integral over ℚ[t]).
  have hx1K_int : @IsIntegral (Polynomial K) E_K _ _
      (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra x₁K := by
    letI : Algebra (Polynomial ℚ) F₀ := (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra
    letI : Algebra (Polynomial K) E_K := (Polynomial.aeval tK : Polynomial K →ₐ[K] E_K).toRingHom.toAlgebra
    obtain ⟨P_mon, hP_mon, hP_ev⟩ := hint
    refine ⟨P_mon.map (Polynomial.mapRingHom (algebraMap ℚ K)), hP_mon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomm : (algebraMap (Polynomial K) E_K).comp (Polynomial.mapRingHom (algebraMap ℚ K)) =
        (algebraMap F₀ E_K).comp (algebraMap (Polynomial ℚ) F₀) := by
      apply Polynomial.ringHom_ext
      · intro q
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
        change Polynomial.aeval tK (Polynomial.C (algebraMap ℚ K q)) =
          algebraMap F₀ E_K (Polynomial.aeval t (Polynomial.C q))
        simp [hExtK.commutes]
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
        change Polynomial.aeval tK Polynomial.X = algebraMap F₀ E_K (Polynomial.aeval t Polynomial.X)
        simp [tK]
    rw [hcomm, ← Polynomial.hom_eval₂]
    exact (congrArg (algebraMap F₀ E_K) hP_ev).trans (map_zero _)
  -- Trace discriminant multiplier over ℚ, lifted to K.
  let d := h.degreeOf 1
  have htr_tK : Transcendental K tK := hExtK.transcendental hm_h.transcendental
  -- Build the ℚ-rational trace matrix Mmat and its adjugate directly so σE preserves it!
  letI : Algebra (Polynomial ℚ) F₀ := (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] F₀).toRingHom.toAlgebra
  have hfin_Q : Module.finrank ℚ⟮t⟯ F₀ = d := hm_h.finrank_eq_degreeOf
  haveI : FiniteDimensional ℚ⟮t⟯ F₀ := hm_h.finiteDimensional
  haveI : Algebra.IsSeparable ℚ⟮t⟯ F₀ := inferInstance
  haveI : Nonempty (Fin d) := ⟨⟨0, by have := Module.finrank_pos (R := ℚ⟮t⟯) (M := F₀); omega⟩⟩
  let bQ : Basis (Fin d) ℚ⟮t⟯ F₀ :=
    basisOfLinearIndependentOfCardEqFinrank
      (hm_h.powers_independent.comp (finCongr hfin_Q.symm) (Equiv.injective _))
      (by simp [hfin_Q])
  have hbQ_val (j : Fin d) : bQ j = x₁ ^ j.val := by
    simp [bQ, coe_basisOfLinearIndependentOfCardEqFinrank]
  let h_sh : MvPolynomial (Fin 2) ℚ := aeval ![X 0 - C lam * X 1, X 1] (polyQ l)
  have hsh_ev : aeval ![t, x₁] h_sh = 0 := by
    have := hpull_eq (polyQ l); rw [hm₀.aeval_eq_zero] at this; exact this.symm
  let shearK : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom
      (aeval ![X 0 - C (algebraMap ℚ K lam) * X 1, X 1])
      (aeval ![X 0 + C (algebraMap ℚ K lam) * X 1, X 1])
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
  have hsh_map_eq : h_sh.map (algebraMap ℚ K) = shearK (polyK l) := by
    rw [polyK_eq_map_polyQ]
    change (MvPolynomial.map (algebraMap ℚ K)) ((aeval ![X 0 - C lam * X 1, X 1]) (polyQ l)) =
      (aeval ![X 0 - C (algebraMap ℚ K lam) * X 1, X 1]) ((MvPolynomial.map (algebraMap ℚ K)) (polyQ l))
    conv_lhs => rw [MvPolynomial.as_sum (polyQ l), map_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum (polyQ l), map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
      map_mul, map_finsuppProd]
    congr 1
    · change (MvPolynomial.map (algebraMap ℚ K)) (C ((polyQ l).coeff m)) = C (algebraMap ℚ K ((polyQ l).coeff m))
      exact MvPolynomial.map_C _ _
    · rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]; congr 1; fin_cases i <;> simp
  have hmK_h : IsPlaneModel (h_sh.map (algebraMap ℚ K)) tK x₁K := by
    refine ⟨⟨by rw [hsh_map_eq]; exact hl.1.map shearK, htr_tK, ?_⟩, ?_⟩
    · have h1 : aeval ![tK, x₁K] (h_sh.map (algebraMap ℚ K)) =
          eval₂ ((algebraMap K E_K).comp (algebraMap ℚ K)) ![tK, x₁K] h_sh := by
        rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap K E_K).comp (algebraMap ℚ K) = (algebraMap F₀ E_K).comp (algebraMap ℚ F₀) := by
        ext q; exact (hExtK.commutes q).symm
      rw [h1, hcomp, show ![tK, x₁K] = (algebraMap F₀ E_K) ∘ ![t, x₁] by ext i; fin_cases i <;> rfl,
        ← eval₂_comp_left, show eval₂ (algebraMap ℚ F₀) ![t, x₁] h_sh = aeval ![t, x₁] h_sh from rfl,
        hsh_ev, map_zero]
    · have := hExtK.adjoin_image_eq_top hm_h.adjoin_eq_top
      rw [Set.image_pair] at this
      exact this
  have hsh_deg1 : h_sh.degreeOf 1 = d :=
    rat_shear_deg_eq hl hdeg1_h hm_h hpull_eq hm₀.aeval_eq_zero hfin_Q
  have hdeg1_hK : (h_sh.map (algebraMap ℚ K)).degreeOf 1 = d := by
    rw [degreeOf_map_eq_of_injective (algebraMap ℚ K).injective 1 h_sh, hsh_deg1]
  have hfin_K : Module.finrank K⟮tK⟯ E_K = d := hmK_h.finrank_eq_degreeOf.trans hdeg1_hK
  haveI : FiniteDimensional K⟮tK⟯ E_K := hmK_h.finiteDimensional
  haveI : Algebra.IsSeparable K⟮tK⟯ E_K := inferInstance
  let bK : Basis (Fin d) K⟮tK⟯ E_K :=
    basisOfLinearIndependentOfCardEqFinrank
      (hmK_h.powers_independent.comp (finCongr hfin_K.symm) (Equiv.injective _))
      (by simp [hfin_K])
  have hbK_val (j : Fin d) : bK j = x₁K ^ j.val := by simp [bK, coe_basisOfLinearIndependentOfCardEqFinrank]
  obtain ⟨Mmat, hΔ_ne0, hMmat, htrace_eq_K⟩ :=
    rat_trace_matrix_base_change hExtK rfl rfl hm_h.transcendental hint bQ hbQ_val bK hbK_val
  let M : Matrix (Fin d) (Fin d) (Polynomial ℚ) := Mmat
  let Δ : Polynomial ℚ := M.det
  -- Define qB(X) = ∏_{u ∈ B} (X - (u.1 + lam * u.2)) ∈ ℚ[X].
  let qB : Polynomial ℚ := ∏ u ∈ B.toFinset, (Polynomial.X - Polynomial.C (u.1 + lam * u.2))
  have hqB_ne : qB ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => Polynomial.X_sub_C_ne_zero _
  have hqB_tK_ne : Polynomial.aeval tK (qB.map (algebraMap ℚ K)) ≠ 0 := fun h0 =>
    hqB_ne ((Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp
      (transcendental_iff_injective.mp htr_tK (h0.trans (map_zero _).symm)))
  have hΔ_tK_ne : Polynomial.aeval tK (Δ.map (algebraMap ℚ K)) ≠ 0 := fun h0 =>
    hΔ_ne0 ((Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp
      (transcendental_iff_injective.mp htr_tK (h0.trans (map_zero _).symm)))
  have hqB_vanish : ∀ P ∈ S_B, 1 ≤ P.ord (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) := by
    intro P hP
    obtain ⟨u, hu, h0, h1⟩ := (hSB_mem P).mp hP
    have hmem_t : P ∈ fibre K tK (algebraMap ℚ K (u.1 + lam * u.2)) := by
      rw [htK_eq]
      have := P.aeval_mem_fibre (z := ![x₀K, x₁K])
        (p := ![algebraMap ℚ K u.1, algebraMap ℚ K u.2])
        (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
        (X 0 + C (algebraMap ℚ K lam) * X 1 : MvPolynomial (Fin 2) K)
      simpa [map_add, map_mul, aeval_X] using this
    have hlt : P.1 (Polynomial.aeval tK (qB.map (algebraMap ℚ K))) < 1 := by
      have hmem_q : P ∈ fibre K (Polynomial.aeval tK (qB.map (algebraMap ℚ K)))
          ((qB.map (algebraMap ℚ K)).eval (algebraMap ℚ K (u.1 + lam * u.2))) := by
        have := P.aeval_mem_fibre (fun _ : Fin 1 => hmem_t)
          (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 1) K) (X 0) (qB.map (algebraMap ℚ K)))
        have hl : aeval (fun _ : Fin 1 => tK)
            (Polynomial.eval₂ C (X 0) (qB.map (algebraMap ℚ K))) =
            Polynomial.aeval tK (qB.map (algebraMap ℚ K)) := by
          clear this; induction (qB.map (algebraMap ℚ K)) using Polynomial.induction_on' with
          | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb, map_add]
          | monomial k c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
        have hr : eval (fun _ : Fin 1 => algebraMap ℚ K (u.1 + lam * u.2))
            (Polynomial.eval₂ C (X 0) (qB.map (algebraMap ℚ K))) =
            (qB.map (algebraMap ℚ K)).eval (algebraMap ℚ K (u.1 + lam * u.2)) := by
          clear this hl; induction (qB.map (algebraMap ℚ K)) using Polynomial.induction_on' with
          | add a b ha hb => rw [Polynomial.eval₂_add, map_add, ha, hb, Polynomial.eval_add]
          | monomial k c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
        rwa [hl, hr] at this
      have hev0 : (qB.map (algebraMap ℚ K)).eval (algebraMap ℚ K (u.1 + lam * u.2)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]; simp only [qB, map_prod, Polynomial.aeval_sub,
          Polynomial.aeval_X, Polynomial.aeval_C]
        exact Finset.prod_eq_zero (List.mem_toFinset.mpr hu) (sub_self _)
      exact (P.valuation_lt_one_iff_of_mem_fibre hmem_q).mpr hev0
    have hpos := (P.valuation_lt_one_iff hqB_tK_ne).mp hlt
    omega
  let m₀ : ℕ := qB.natDegree + d + 1
  let M_adj : ℕ := Finset.univ.sup fun j : Fin d => Finset.univ.sup fun i : Fin d =>
    (M.adjugate j i).natDegree
  let N₀ : ℕ := M_adj + m₀
  -- Show every f ∈ D_K.sections yields coeff : Fin d → Polynomial K of natDegree ≤ N₀
  -- with Δ(tK) * qB(tK) * f = ∑ j, coeff j (tK) * x₁K^j.
  have hx1K_ne : x₁K ≠ 0 := by
    intro h0
    have hdvd : h_sh.map (algebraMap ℚ K) ∣ (X 1 : MvPolynomial (Fin 2) K) :=
      (hmK_h.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd (X 1)).mp (by simp [h0])
    obtain ⟨r, hr⟩ := hdvd
    have hr0 : r ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hr; exact (X_ne_zero (1 : Fin 2) (R := K)) hr
    have hdeg := congrArg (MvPolynomial.degreeOf 1) hr
    rw [degreeOf_mul_eq hmK_h.irreducible.ne_zero hr0, hdeg1_hK, degreeOf_X] at hdeg
    simp only [ite_true] at hdeg
    have hd_ge : 3 ≤ d := by
      have h1 : d = (poly l).totalDegree := by
        rw [show d = h.degreeOf 1 from rfl, hdeg1_h, totalDegree_polyQ]
      omega
    omega
  have hH_ne : H_inf.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : H_inf.deg = 0 := by
      change ∑ P ∈ H_inf.support, H_inf P * (P.deg : ℤ) = 0
      rw [hempty, Finset.sum_empty]
    omega
  have hbound_coeff : ∀ f ∈ D_K.sections, ∃ coeff : Fin d → Polynomial K,
      (∀ j : Fin d, (coeff j).natDegree ≤ N₀) ∧
      Polynomial.aeval tK (Δ.map (algebraMap ℚ K)) *
        Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f =
        ∑ j : Fin d, Polynomial.aeval tK (coeff j) * x₁K ^ j.val := fun f hf =>
    section_coeff_poly_bound htr_tK hH_ne
      (fun P hP => by have := Finsupp.mem_support_iff.mp hP; rw [hH_apply] at this ⊢; omega)
      hdisj_B rfl htK_ord_neg htK_reg (fun P _ => by have := hH_apply P; omega)
      hx1K_int hx1K_ne hqB_tK_ne hqB_vanish le_rfl le_rfl bK hbK_val htrace_eq_K hf
  -- Embed D_K.sections into (Fin d × Fin (N₀ + 1) → K) ≃ (Fin (d * (N₀ + 1)) → K) and apply galois_pivot_basis.
  let eIdx : Fin d × Fin (N₀ + 1) ≃ Fin (d * (N₀ + 1)) := finProdFinEquiv
  let coeffOf (f : E_K) (hf : f ∈ D_K.sections) : Fin d → Polynomial K :=
    (hbound_coeff f hf).choose
  have hcoeff_deg (f : E_K) (hf : f ∈ D_K.sections) (j : Fin d) : (coeffOf f hf j).natDegree ≤ N₀ :=
    (hbound_coeff f hf).choose_spec.1 j
  have hcoeff_eq (f : E_K) (hf : f ∈ D_K.sections) :
      Polynomial.aeval tK (Δ.map (algebraMap ℚ K)) *
        Polynomial.aeval tK (qB.map (algebraMap ℚ K)) * f =
        ∑ j : Fin d, Polynomial.aeval tK (coeffOf f hf j) * x₁K ^ j.val :=
    (hbound_coeff f hf).choose_spec.2
  have hcoeff_uniq : ∀ (c₁ c₂ : Fin d → Polynomial K),
      (∑ j : Fin d, Polynomial.aeval tK (c₁ j) * x₁K ^ j.val) =
      (∑ j : Fin d, Polynomial.aeval tK (c₂ j) * x₁K ^ j.val) → c₁ = c₂ := by
    intro c₁ c₂ heq
    have hli : LinearIndependent K⟮tK⟯ (fun j : Fin d => x₁K ^ j.val) := by
      rw [show (fun j : Fin d => x₁K ^ j.val) = ⇑bK from funext fun j => (hbK_val j).symm]
      exact bK.linearIndependent
    have h0 : ∑ j : Fin d, (⟨Polynomial.aeval tK (c₁ j - c₂ j), by
        induction (c₁ j - c₂ j) using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add]; exact K⟮tK⟯.add_mem ha hb
        | monomial k q =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
          exact K⟮tK⟯.mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (IntermediateField.mem_adjoin_simple_self K tK) k)⟩ : K⟮tK⟯) •
        (x₁K ^ j.val) = 0 := by
      have : ∑ j : Fin d, Polynomial.aeval tK (c₁ j - c₂ j) * x₁K ^ j.val = 0 := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, heq, sub_self]
      simpa [Algebra.smul_def] using this
    funext j
    have hj := congrArg Subtype.val ((Fintype.linearIndependent_iff.mp hli) _ h0 j)
    exact sub_eq_zero.mp (transcendental_iff_injective.mp htr_tK (hj.trans (map_zero _).symm))
  let toVec (f : D_K.sections) : Fin (d * (N₀ + 1)) → K := fun r =>
    let p := eIdx.symm r
    (coeffOf f.val f.property p.1).coeff p.2.val
  let evalVec (v : Fin (d * (N₀ + 1)) → K) : E_K :=
    (Polynomial.aeval tK (Δ.map (algebraMap ℚ K)) *
      Polynomial.aeval tK (qB.map (algebraMap ℚ K)))⁻¹ *
    ∑ j : Fin d, Polynomial.aeval tK
      (∑ k : Fin (N₀ + 1), Polynomial.C (v (eIdx (j, k))) * Polynomial.X ^ k.val) * x₁K ^ j.val
  let toVecLin : D_K.sections →ₗ[K] (Fin (d * (N₀ + 1)) → K) := {
    toFun := toVec
    map_add' := fun f₁ f₂ => by
      have heq := hcoeff_uniq (coeffOf (f₁.val + f₂.val) (f₁ + f₂).property)
        (fun j => coeffOf f₁.val f₁.property j + coeffOf f₂.val f₂.property j) (by
          rw [← hcoeff_eq _ (f₁ + f₂).property, Submodule.coe_add, mul_add, hcoeff_eq _ f₁.property,
            hcoeff_eq _ f₂.property, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [map_add, add_mul])
      funext r; dsimp only [toVec, Pi.add_apply]; rw [heq]; simp
    map_smul' := fun c f => by
      have heq := hcoeff_uniq (coeffOf (c • f.val) (c • f).property)
        (fun j => Polynomial.C c * coeffOf f.val f.property j) (by
          rw [← hcoeff_eq _ (c • f).property, Submodule.coe_smul, mul_smul_comm, hcoeff_eq _ f.property,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            simp [Algebra.smul_def, map_mul, mul_assoc])
      funext r; dsimp only [toVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [heq]; simp [Polynomial.coeff_C_mul]
  }
  have heval_toVec (f : D_K.sections) : evalVec (toVec f) = f.val := by
    have hpoly_eq (j : Fin d) :
        ∑ k : Fin (N₀ + 1), Polynomial.C (toVec f (eIdx (j, k))) * Polynomial.X ^ k.val =
          coeffOf f.val f.property j := by
      apply AddMonoidAlgebra.ext; refine Finsupp.ext fun m => ?_
      change (∑ k : Fin (N₀ + 1), Polynomial.C (toVec f (eIdx (j, k))) * Polynomial.X ^ k.val).coeff m =
        (coeffOf f.val f.property j).coeff m
      rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
      by_cases hm : m < N₀ + 1
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [toVec, eIdx.symm_apply_apply]
        · intro k _ hne
          have : k.val ≠ m := fun he => hne (Fin.ext he)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right this.symm]
        · intro hns; exact (hns (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero fun k _ => by
          have : k.val ≠ m := by omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right this.symm]]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hcoeff_deg f.val f.property j; omega)
    dsimp only [evalVec]
    simp_rw [hpoly_eq]
    rw [← hcoeff_eq f.val f.property,
      inv_mul_cancel_left₀ (mul_ne_zero hΔ_tK_ne hqB_tK_ne)]
  have htoVec_inj : Function.Injective toVecLin := fun f₁ f₂ heq =>
    Subtype.ext (by rw [← heval_toVec f₁, ← heval_toVec f₂, show toVec f₁ = toVec f₂ from heq])
  let U : Submodule K (Fin (d * (N₀ + 1)) → K) := LinearMap.range toVecLin
  have hU_inv : ∀ (σ : K ≃ₐ[ℚ] K) (v : Fin (d * (N₀ + 1)) → K), v ∈ U → (fun r => σ (v r)) ∈ U :=
    fun σ v hv => sections_vec_galois_inv hExtK hSB_mem hH_apply rfl eIdx coeffOf hcoeff_eq hcoeff_uniq
      toVecLin (fun _ _ => rfl) σ v hv
  -- Apply galois_pivot_basis to get a ℚ-basis of D_K.sections!
  obtain ⟨Piv, bp, hbp_mem, hbp_piv, hbp_span, hbp_li⟩ := galois_pivot_basis U hU_inv
  have hPiv_card : Piv.card = n := by
    have h1 := LinearMap.finrank_range_of_inj (f := toVecLin) htoVec_inj
    have h2 : Module.finrank K U = Piv.card := by
      rw [← hbp_span, finrank_span_eq_card hbp_li, Fintype.card_coe]
    rw [← h2, h1]; exact hD_ell
  let mkRatFun (w : Fin (d * (N₀ + 1)) → ℚ) : F₀ :=
    (Polynomial.aeval t Δ * Polynomial.aeval t qB)⁻¹ *
    ∑ j : Fin d, Polynomial.aeval t
      (∑ k : Fin (N₀ + 1), Polynomial.C (w (eIdx (j, k))) * Polynomial.X ^ k.val) * x₁ ^ j.val
  have hlift_mk (w : Fin (d * (N₀ + 1)) → ℚ) :
      algebraMap F₀ E_K (mkRatFun w) = evalVec (fun r => algebraMap ℚ K (w r)) := by
    have hev_p : ∀ p : Polynomial ℚ,
        algebraMap F₀ E_K (Polynomial.aeval t p) = Polynomial.aeval tK (p.map (algebraMap ℚ K)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial k q =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hExtK.commutes, tK]
    dsimp only [mkRatFun, evalVec]
    simp only [map_mul, map_inv₀, map_sum, map_pow, hev_p, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, x₁K]
  let ePiv : Fin n ≃ Piv := Fintype.equivOfCardEq (by simp [hPiv_card])
  let g' (i : Fin n) : F₀ := mkRatFun (bp (ePiv i))
  have hg'_mem (i : Fin n) : algebraMap F₀ E_K (g' i) ∈ D_K.sections := by
    obtain ⟨f, hf⟩ := hbp_mem (ePiv i)
    rw [show algebraMap F₀ E_K (g' i) = evalVec (fun r => algebraMap ℚ K (bp (ePiv i) r)) from
      hlift_mk _, ← hf]
    exact (heval_toVec f).symm ▸ f.property
  have hg'_li : LinearIndependent K (fun i : Fin n => algebraMap F₀ E_K (g' i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ p : Piv, c (ePiv.symm p) • (fun r => algebraMap ℚ K (bp p r)) = 0 := by
      have h0 : toVecLin ⟨∑ i : Fin n, c i • algebraMap F₀ E_K (g' i),
          D_K.sections.sum_mem fun i _ => D_K.sections.smul_mem _ (hg'_mem i)⟩ = 0 := by
        rw [← map_zero toVecLin]; exact congrArg toVecLin (Subtype.ext hc)
      have hsum : ∑ i : Fin n, c i • (fun r => algebraMap ℚ K (bp (ePiv i) r)) = 0 := by
        have hvec (i : Fin n) : toVecLin ⟨algebraMap F₀ E_K (g' i), hg'_mem i⟩ =
            fun r => algebraMap ℚ K (bp (ePiv i) r) := by
          obtain ⟨f, hf⟩ := hbp_mem (ePiv i)
          have hfeq : f = ⟨algebraMap F₀ E_K (g' i), hg'_mem i⟩ := Subtype.ext (by
            rw [← heval_toVec f, show toVec f = fun r => algebraMap ℚ K (bp (ePiv i) r) from hf,
              ← hlift_mk])
          rw [← hfeq]; exact hf
        have hlin : toVecLin ⟨∑ i : Fin n, c i • algebraMap F₀ E_K (g' i),
            D_K.sections.sum_mem fun i _ => D_K.sections.smul_mem _ (hg'_mem i)⟩ =
            ∑ i : Fin n, c i • toVecLin ⟨algebraMap F₀ E_K (g' i), hg'_mem i⟩ := by
          rw [show (⟨∑ i : Fin n, c i • algebraMap F₀ E_K (g' i), _⟩ : D_K.sections) =
            ∑ i : Fin n, c i • (⟨algebraMap F₀ E_K (g' i), hg'_mem i⟩ : D_K.sections) from
            Subtype.ext (by simp), map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
        rw [hlin] at h0; simpa [hvec] using h0
      rw [← ePiv.sum_comp]; simpa using hsum
    intro i
    have := (Fintype.linearIndependent_iff.mp hbp_li) _ hc' (ePiv i)
    simpa using this
  have hg'_span : Submodule.span K (Set.range fun i : Fin n => algebraMap F₀ E_K (g' i)) =
      D_K.sections := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hg'_mem i
    · intro f hf
      have hmem : toVecLin ⟨f, hf⟩ ∈ U := ⟨⟨f, hf⟩, rfl⟩
      rw [← hbp_span] at hmem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
      have hfeq : f = ∑ i : Fin n, c (ePiv i) • algebraMap F₀ E_K (g' i) := by
        have := congrArg (fun v => evalVec v) hc
        have hsum_ev : ∀ v : Fin (d * (N₀ + 1)) → K, ∀ c' : Piv → K,
            v = ∑ p : Piv, c' p • (fun r => algebraMap ℚ K (bp p r)) →
            evalVec v = ∑ p : Piv, c' p • algebraMap F₀ E_K (mkRatFun (bp p)) := by
          intro v c' hv; rw [hv]
          simp_rw [hlift_mk]
          dsimp only [evalVec]
          have hinner : ∀ j : Fin d,
              Polynomial.aeval tK (∑ k : Fin (N₀ + 1),
                Polynomial.C ((∑ p : Piv, c' p • (fun r => algebraMap ℚ K (bp p r))) (eIdx (j, k))) *
                  Polynomial.X ^ k.val) * x₁K ^ j.val =
              ∑ p : Piv, c' p • (Polynomial.aeval tK (∑ k : Fin (N₀ + 1),
                Polynomial.C (algebraMap ℚ K (bp p (eIdx (j, k)))) * Polynomial.X ^ k.val) * x₁K ^ j.val) := by
            intro j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Algebra.smul_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [map_mul, Polynomial.aeval_C]; ring
          simp_rw [hinner]; rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.smul_sum, mul_smul_comm]
        rw [show evalVec (toVecLin ⟨f, hf⟩) = evalVec (toVec ⟨f, hf⟩) from rfl, heval_toVec] at this
        have hcomp : ∑ i : Fin n, c (ePiv i) • algebraMap F₀ E_K (g' i) =
            ∑ p : Piv, c p • algebraMap F₀ E_K (mkRatFun (bp p)) :=
          ePiv.sum_comp (fun p : Piv => c p • algebraMap F₀ E_K (mkRatFun (bp p)))
        rw [hcomp]
        exact this.symm.trans (hsum_ev _ c rfl)
      rw [hfeq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Swap index 0 with 1 (since 1 ∈ D_K.sections!).
  have h1_mem : algebraMap F₀ E_K 1 ∈ D_K.sections := by
    rw [map_one]; intro P; simp only [map_one]
    rw [← exp_zero, exp_le_exp]; exact hD_nonneg P
  obtain ⟨g, hg0, hg_li, hg_span⟩ := rat_basis_swap_one (by omega) hD_ell h1_mem g' hg'_span
  refine ⟨F₀, inferInstance, inferInstance, inferInstance, inferInstance, x₀, x₁, hm₀,
    E_K, inferInstance, inferInstance, inferInstance, inferInstance, hExtK, S_B, g,
    hgenK, hmK, hSB_card, hSB_mem,
    fun u hu => ⟨P_of u, Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩, hP_of_spec u hu⟩,
    hD_deg, hD_nonneg, hdisj_B, fun _ => hg0, hg_li, hg_span⟩

end Conjectures.CenterManuscripts.NodeAlg
