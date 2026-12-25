import Mathlib
import Conjectures.CenterManuscripts.QuarticFieldProjection.Polys

open Polynomial NumberField
open scoped BigOperators

namespace QFP

noncomputable section

def ιOK (K : Type) [Field K] : (𝓞 K)[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (algebraMap (𝓞 K) K))

lemma ιOK_injective (K : Type) [Field K] : Function.Injective (ιOK K) :=
  (IsFractionRing.injective K[X] (RatFunc K)).comp
    (Polynomial.map_injective _ Subtype.val_injective)

lemma ιOK_C {K : Type} [Field K] (a : 𝓞 K) :
    ιOK K (C a) = algebraMap K (RatFunc K) (a : K) := by
  change algebraMap K[X] (RatFunc K) ((C a).map (algebraMap (𝓞 K) K)) = _
  rw [Polynomial.map_C, RatFunc.algebraMap_C]
  rfl

lemma ιOK_X (K : Type) [Field K] : ιOK K X = (RatFunc.X : RatFunc K) := by
  change algebraMap K[X] (RatFunc K) (X.map (algebraMap (𝓞 K) K)) = RatFunc.X
  rw [Polynomial.map_X, RatFunc.algebraMap_X]

lemma ιOK_map_int_eq_aeval {K : Type} [Field K] (q : ℤ[X]) :
    ιOK K (q.map (Int.castRingHom (𝓞 K))) = Polynomial.aeval (RatFunc.X : RatFunc K) q := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => rw [Polynomial.map_add, map_add, map_add, h1, h2]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, map_pow, ιOK_C, ιOK_X, map_mul, map_pow, aeval_C, aeval_X]
    simp

def BSub (p b m : ℕ) (K : Type) [Field K] : Subalgebra ℤ (RatFunc K) :=
  Algebra.adjoin ℤ (insert (RatFunc.X : RatFunc K)
    (insert (Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m))⁻¹
      {a : RatFunc K | ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = a}))

def FZ_OK (p b m : ℕ) (K : Type) [Field K] : (𝓞 K)[X] :=
  (FZ p b m).map (Int.castRingHom (𝓞 K))

lemma ιOK_mem_BSub {p b m : ℕ} {K : Type} [Field K] (q : (𝓞 K)[X]) :
    ιOK K q ∈ BSub p b m K := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 h1 h2 => rw [map_add]; exact (BSub p b m K).add_mem h1 h2
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ιOK_C, ιOK_X]
    have ha : algebraMap K (RatFunc K) (a : K) ∈ BSub p b m K :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        ⟨(a : K), RingOfIntegers.isIntegral_coe a, rfl⟩))
    have hX : (RatFunc.X : RatFunc K) ∈ BSub p b m K :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    exact (BSub p b m K).mul_mem ha ((BSub p b m K).pow_mem hX n)

lemma aeval_int_mem_BSub {p b m : ℕ} {K : Type} [Field K] (q : ℤ[X]) :
    Polynomial.aeval (RatFunc.X : RatFunc K) q ∈ BSub p b m K := by
  rw [← ιOK_map_int_eq_aeval]
  exact ιOK_mem_BSub _

lemma aeval_FZ_ne_zero {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K] :
    Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m) ≠ 0 := by
  rw [← ιOK_map_int_eq_aeval]
  intro h
  have h1 : (FZ p b m).map (Int.castRingHom (𝓞 K)) = 0 :=
    ιOK_injective K (h.trans (map_zero (ιOK K)).symm)
  have h2 : FZ p b m = 0 :=
    Polynomial.map_injective _ Int.cast_injective (h1.trans (Polynomial.map_zero _).symm)
  exact FZ_ne_zero hp b m h2

lemma BSub_denominators {p : ℕ} (hp : Nat.Prime p) {b m : ℕ} {K : Type} [Field K] [CharZero K]
    {a : RatFunc K} (ha : a ∈ BSub p b m K) :
    ∃ (n : ℕ) (q : (𝓞 K)[X]),
      a * (Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m)) ^ n = ιOK K q := by
  have hF0 := aeval_FZ_ne_zero hp b m K
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨k, hk, rfl⟩
    · exact ⟨0, X, by simp [ιOK_X]⟩
    · exact ⟨1, 1, by simp [inv_mul_cancel₀ hF0]⟩
    · exact ⟨0, C ⟨k, hk⟩, by rw [pow_zero, mul_one]; exact (ιOK_C ⟨k, hk⟩).symm⟩
  | algebraMap r =>
    refine ⟨0, C (r : 𝓞 K), ?_⟩
    rw [pow_zero, mul_one, ιOK_C]
    simp
  | add x y _ _ hx hy =>
    obtain ⟨n, q1, hq1⟩ := hx
    obtain ⟨k, q2, hq2⟩ := hy
    refine ⟨n + k, q1 * (FZ_OK p b m K) ^ k + q2 * (FZ_OK p b m K) ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, FZ_OK, ιOK_map_int_eq_aeval, ← hq1, ← hq2,
      pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, q1, hq1⟩ := hx
    obtain ⟨k, q2, hq2⟩ := hy
    refine ⟨n + k, q1 * q2, ?_⟩
    rw [map_mul, ← hq1, ← hq2, pow_add]
    ring

lemma BSub_isLocalization {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K] :
    let ψ : (𝓞 K)[X] →+* BSub p b m K :=
      (ιOK K).codRestrict (BSub p b m K).toSubring ιOK_mem_BSub
    @IsLocalization.Away (𝓞 K)[X] _ (FZ_OK p b m K) (BSub p b m K) _ ψ.toAlgebra := by
  intro ψ
  let _ := ψ.toAlgebra
  have hF0 := aeval_FZ_ne_zero hp b m K
  have hu : IsUnit (algebraMap (𝓞 K)[X] (BSub p b m K) (FZ_OK p b m K)) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m))⁻¹,
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩, Subtype.ext ?_⟩
    change ιOK K (FZ_OK p b m K) * _ = 1
    rw [FZ_OK, ιOK_map_int_eq_aeval]
    exact mul_inv_cancel₀ hF0
  exact IsLocalization.Away.mk (FZ_OK p b m K) hu
    (fun x => by
      obtain ⟨n, q, hq⟩ := BSub_denominators hp x.property
      exact ⟨n, q, Subtype.ext (by
        change x.val * (ιOK K (FZ_OK p b m K)) ^ n = ιOK K q
        rw [FZ_OK, ιOK_map_int_eq_aeval]
        exact hq)⟩)
    (fun a1 a2 e => ⟨0, by
      have h1 : ιOK K a1 = ιOK K a2 := congrArg Subtype.val e
      rw [ιOK_injective K h1]⟩)

lemma BSub_isIntegrallyClosed {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type)
    [Field K] [NumberField K] : IsIntegrallyClosed (BSub p b m K) := by
  let ψ : (𝓞 K)[X] →+* BSub p b m K :=
    (ιOK K).codRestrict (BSub p b m K).toSubring ιOK_mem_BSub
  let _ := ψ.toAlgebra
  have _ : IsLocalization.Away (FZ_OK p b m K) (BSub p b m K) := BSub_isLocalization hp b m K
  have hFne : FZ_OK p b m K ≠ 0 := by
    intro h0
    have := aeval_FZ_ne_zero hp b m K
    rw [← ιOK_map_int_eq_aeval] at this
    change ιOK K (FZ_OK p b m K) ≠ 0 at this
    rw [h0, map_zero] at this
    exact this rfl
  apply isIntegrallyClosed_of_isLocalization (BSub p b m K) (Submonoid.powers (FZ_OK p b m K))
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hFne)

lemma BSub_inter_K {p : ℕ} (hp : Nat.Prime p) {b m : ℕ} {K : Type} [Field K] [CharZero K]
    (k : K) (hk : algebraMap K (RatFunc K) k ∈ BSub p b m K) : IsIntegral ℤ k := by
  obtain ⟨n, P, hP⟩ := BSub_denominators hp hk
  have hpoly : C k * ((FZ p b m ^ n).map (Int.castRingHom K)) = P.map (algebraMap (𝓞 K) K) := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_mul, RatFunc.algebraMap_C]
    have h1 : algebraMap K[X] (RatFunc K) ((FZ p b m ^ n).map (Int.castRingHom K)) =
        (Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m)) ^ n := by
      rw [← ιOK_map_int_eq_aeval, ← map_pow, ← Polynomial.map_pow]
      change algebraMap K[X] (RatFunc K) _ =
        algebraMap K[X] (RatFunc K) (((FZ p b m ^ n).map (Int.castRingHom (𝓞 K))).map
          (algebraMap (𝓞 K) K))
      rw [Polynomial.map_map]
      congr 2
    rw [h1]
    exact hP
  have hprim : (FZ p b m ^ n).IsPrimitive := isPrimitive_pow (FZ_isPrimitive hp b m) n
  obtain ⟨c, hc⟩ := int_poly_primitive_bezout (FZ p b m ^ n) hprim
  have hk_eq : k = algebraMap (𝓞 K) K
      (∑ j ∈ Finset.range ((FZ p b m ^ n).natDegree + 1), (c j : 𝓞 K) * P.coeff j) := by
    rw [map_sum]
    have hterm : ∀ j, algebraMap (𝓞 K) K ((c j : 𝓞 K) * P.coeff j) =
        (c j : K) * (k * (((FZ p b m ^ n).coeff j : ℤ) : K)) := by
      intro j
      rw [map_mul, map_intCast]
      congr 1
      have hj := congrArg (fun q : K[X] => q.coeff j) hpoly
      rw [coeff_C_mul, coeff_map, coeff_map] at hj
      exact hj.symm
    simp_rw [hterm]
    have hsum : (∑ j ∈ Finset.range ((FZ p b m ^ n).natDegree + 1),
        (c j : K) * (k * (((FZ p b m ^ n).coeff j : ℤ) : K))) =
        k * ∑ j ∈ Finset.range ((FZ p b m ^ n).natDegree + 1),
          (c j : K) * (((FZ p b m ^ n).coeff j : ℤ) : K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsum]
    have h1 : (∑ j ∈ Finset.range ((FZ p b m ^ n).natDegree + 1),
        (c j : K) * (((FZ p b m ^ n).coeff j : ℤ) : K)) = 1 := by
      have := congrArg (Int.castRingHom K) hc
      simpa [map_sum, map_mul] using this
    rw [h1, mul_one]
  rw [hk_eq]
  exact RingOfIntegers.isIntegral_coe _

lemma BSub_not_isUnit_73 {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K] :
    ¬ IsUnit (73 : BSub p b m K) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hval : (73 : RatFunc K) * v.val = 1 := congrArg Subtype.val hv
  have hinv : algebraMap K (RatFunc K) (73 : K)⁻¹ = v.val := by
    apply mul_left_cancel₀ (show (73 : RatFunc K) ≠ 0 by norm_num)
    rw [hval, ← map_ofNat (algebraMap K (RatFunc K)) 73, ← map_mul,
      mul_inv_cancel₀ (by norm_num : (73 : K) ≠ 0), map_one]
  have hintK : IsIntegral ℤ (73 : K)⁻¹ := BSub_inter_K hp (73 : K)⁻¹ (hinv.symm ▸ v.property)
  have hintQ : IsIntegral ℤ (73 : ℚ)⁻¹ := by
    have hcast : algebraMap ℚ K (73 : ℚ)⁻¹ = (73 : K)⁻¹ := by simp
    exact isIntegral_algebraMap_iff.mp (hcast.symm ▸ hintK)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have h73 : 73 * (z : ℚ) = 1 := by
    have := congrArg (fun t : ℚ => 73 * t) hz
    simpa [mul_inv_cancel₀ (by norm_num : (73 : ℚ) ≠ 0)] using this
  have h73z : 73 * z = 1 := by exact_mod_cast h73
  omega

lemma BSub_gZ_isUnit {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K] :
    IsUnit (⟨Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m),
      aeval_int_mem_BSub _⟩ : BSub p b m K) := by
  apply isUnit_of_dvd_unit (y := ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m),
    aeval_int_mem_BSub _⟩)
  · refine ⟨⟨Polynomial.aeval (RatFunc.X : RatFunc K) (∏ i : Fin (m + 1), fZ p b m i),
      aeval_int_mem_BSub _⟩, Subtype.ext ?_⟩
    change Polynomial.aeval _ (FZ p b m) = Polynomial.aeval _ (gZ p b m) * Polynomial.aeval _ _
    rw [← map_mul]; rfl
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m))⁻¹,
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩,
      Subtype.ext (mul_inv_cancel₀ (aeval_FZ_ne_zero hp b m K))⟩

lemma BSub_fZ_isUnit {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (i : Fin (m + 1)) :
    IsUnit (⟨Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i),
      aeval_int_mem_BSub _⟩ : BSub p b m K) := by
  apply isUnit_of_dvd_unit (y := ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m),
    aeval_int_mem_BSub _⟩)
  · have hd : fZ p b m i ∣ FZ p b m := by
      unfold FZ
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    obtain ⟨q, hq⟩ := hd
    refine ⟨⟨Polynomial.aeval (RatFunc.X : RatFunc K) q, aeval_int_mem_BSub _⟩, Subtype.ext ?_⟩
    change Polynomial.aeval _ (FZ p b m) = Polynomial.aeval _ (fZ p b m i) * Polynomial.aeval _ q
    rw [← map_mul, hq]
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m))⁻¹,
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩,
      Subtype.ext (mul_inv_cancel₀ (aeval_FZ_ne_zero hp b m K))⟩

def R2d (b : ℕ) (K : Type) [Field K] [CharZero K] : Subring K :=
  Subring.mk
    (Subsemiring.mk
      (Submonoid.mk
        (Subsemigroup.mk
          {k : K | ∃ z : K, IsIntegral ℤ z ∧ ∃ n : ℕ, k = z / (2 * (dInt b : K)) ^ n}
          (by
            rintro a1 a2 ⟨z1, hz1, n1, rfl⟩ ⟨z2, hz2, n2, rfl⟩
            refine ⟨z1 * z2, hz1.mul hz2, n1 + n2, ?_⟩
            rw [pow_add]
            ring))
        ⟨1, isIntegral_one, 0, by simp⟩)
      (by
        rintro a1 a2 ⟨z1, hz1, n1, rfl⟩ ⟨z2, hz2, n2, rfl⟩
        have h2d : (2 * (dInt b : K)) ≠ 0 := mul_ne_zero (by norm_num) (dInt_cast_ne_zero b)
        have h2d_int : IsIntegral ℤ (2 * (dInt b : K)) := by
          have h1 : IsIntegral ℤ (2 : K) := by
            rw [show (2 : K) = algebraMap ℤ K 2 by simp]; exact isIntegral_algebraMap
          have h2 : IsIntegral ℤ (dInt b : K) := isIntegral_intCast (dInt b)
          exact h1.mul h2
        refine ⟨z1 * (2 * (dInt b : K)) ^ n2 + z2 * (2 * (dInt b : K)) ^ n1,
          (hz1.mul (h2d_int.pow n2)).add (hz2.mul (h2d_int.pow n1)), n1 + n2, ?_⟩
        rw [pow_add]
        field_simp [h2d])
      ⟨0, isIntegral_zero, 0, by simp⟩)
    (by
      rintro a1 ⟨z, hz, n, rfl⟩
      exact ⟨-z, hz.neg, n, by ring⟩)

lemma inv_two_mem_R2d {b : ℕ} {K : Type} [Field K] [CharZero K] :
    (2 : K)⁻¹ ∈ R2d b K := by
  refine ⟨(dInt b : K), isIntegral_intCast (dInt b), 1, ?_⟩
  rw [pow_one]
  have hd : (dInt b : K) ≠ 0 := dInt_cast_ne_zero b
  field_simp [hd]

lemma inv_dInt_mem_R2d {b : ℕ} {K : Type} [Field K] [CharZero K] :
    (dInt b : K)⁻¹ ∈ R2d b K := by
  refine ⟨(2 : K), by rw [show (2 : K) = algebraMap ℤ K 2 by simp]; exact isIntegral_algebraMap, 1, ?_⟩
  rw [pow_one]
  have hd : (dInt b : K) ≠ 0 := dInt_cast_ne_zero b
  field_simp [hd]

lemma OK_mem_R2d {b : ℕ} {K : Type} [Field K] [CharZero K] (a : 𝓞 K) :
    (a : K) ∈ R2d b K :=
  ⟨(a : K), RingOfIntegers.isIntegral_coe a, 0, by simp⟩

abbrev QRing (p m : ℕ) (K : Type) [Field K] :=
  K[X] ⧸ Ideal.span ({(JTK K p m) ^ 4} : Set K[X])

abbrev mkQ (p m : ℕ) (K : Type) [Field K] : K[X] →+* QRing p m K :=
  Ideal.Quotient.mk (Ideal.span ({(JTK K p m) ^ 4} : Set K[X]))

lemma mkQ_JT_pow4 (p m : ℕ) (K : Type) [Field K] :
    mkQ p m K ((JTK K p m) ^ 4) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

lemma mkQ_eq_iff (p m : ℕ) (K : Type) [Field K] (q1 q2 : K[X]) :
    mkQ p m K q1 = mkQ p m K q2 ↔ (JTK K p m) ^ 4 ∣ q1 - q2 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma mkQ_ofNat (p m : ℕ) (K : Type) [Field K] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QRing p m K) = mkQ p m K (C (OfNat.ofNat n : K)) := by
  rw [map_ofNat (C : K →+* K[X]), map_ofNat]

lemma mkQ_intCast (p m : ℕ) (K : Type) [Field K] (z : ℤ) :
    (z : QRing p m K) = mkQ p m K (C (z : K)) := by
  rw [map_intCast (C : K →+* K[X]), map_intCast]

lemma mkQ_one_add_J_isUnit (p m : ℕ) (K : Type) [Field K] (a : K[X]) :
    IsUnit (mkQ p m K (1 + a * JTK K p m)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨mkQ p m K (1 - a * JTK K p m + a ^ 2 * (JTK K p m) ^ 2 - a ^ 3 * (JTK K p m) ^ 3), ?_⟩
  rw [← map_mul, ← map_one (mkQ p m K), mkQ_eq_iff]
  exact ⟨-a ^ 4, by ring⟩

lemma mkQ_gTK_isUnit (p m : ℕ) (K : Type) [Field K] [CharZero K] :
    IsUnit (mkQ p m K (gTK K p m)) := by
  have heq : gTK K p m = C 2 * (1 + C (2 : K)⁻¹ * JTK K p m) := by
    rw [gTK_eq, JTK_eq]
    have h2 : (C (2 : K) : K[X]) * C (2 : K)⁻¹ = 1 := by rw [← C_mul]; norm_num
    have h2' : (C (2 : K) : K[X]) = 2 := map_ofNat C 2
    rw [mul_add, mul_one, ← mul_assoc, h2, one_mul, h2']
    ring
  rw [heq, map_mul]
  apply IsUnit.mul _ (mkQ_one_add_J_isUnit p m K (C (2 : K)⁻¹))
  exact (isUnit_iff_exists_inv.mpr ⟨C (2 : K)⁻¹, by rw [← C_mul]; norm_num⟩).map (mkQ p m K)

lemma mkQ_fTK_eq (p m : ℕ) (K : Type) [Field K] (i : Fin (m + 1)) :
    mkQ p m K (fTK K p m i) = mkQ p m K (1 + C 2 * X ^ (sExp i.val) * JTK K p m) := by
  rw [mkQ_eq_iff]
  refine ⟨2 * X ^ (fShift p m i), ?_⟩
  unfold fTK fTZ JTK
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  rw [map_ofNat (C : K →+* K[X]) 2]
  ring

lemma mkQ_fTK_isUnit (p m : ℕ) (K : Type) [Field K] (i : Fin (m + 1)) :
    IsUnit (mkQ p m K (fTK K p m i)) := by
  rw [mkQ_fTK_eq]
  exact mkQ_one_add_J_isUnit p m K (C 2 * X ^ (sExp i.val))

def phiOK (p b m : ℕ) (K : Type) [Field K] : (𝓞 K)[X] →+* QRing p m K :=
  (mkQ p m K).comp ((scaleToT K b).toRingHom.comp (Polynomial.mapRingHom (algebraMap (𝓞 K) K)))

lemma phiOK_map_int {p b m : ℕ} {K : Type} [Field K] (q : ℤ[X]) :
    phiOK p b m K (q.map (Int.castRingHom (𝓞 K))) =
      mkQ p m K (scaleToT K b (q.map (Int.castRingHom K))) := by
  change mkQ p m K (scaleToT K b ((q.map (Int.castRingHom (𝓞 K))).map (algebraMap (𝓞 K) K))) = _
  rw [Polynomial.map_map]
  congr 3

lemma phiOK_FZ_isUnit {p : ℕ} (b m : ℕ) (K : Type) [Field K] [CharZero K] :
    IsUnit (phiOK p b m K (FZ_OK p b m K)) := by
  rw [FZ_OK, phiOK_map_int, scaleToT_FZ, FTK, map_mul, map_prod]
  exact (mkQ_gTK_isUnit p m K).mul
    (isUnit_finset_prod Finset.univ _ fun i _ => mkQ_fTK_isUnit p m K i)

def rhoB {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K] :
    BSub p b m K →+* QRing p m K :=
  let ψ : (𝓞 K)[X] →+* BSub p b m K :=
    (ιOK K).codRestrict (BSub p b m K).toSubring ιOK_mem_BSub
  letI := ψ.toAlgebra
  haveI : IsLocalization.Away (FZ_OK p b m K) (BSub p b m K) := BSub_isLocalization hp b m K
  IsLocalization.Away.lift (FZ_OK p b m K) (phiOK_FZ_isUnit b m K)

lemma rhoB_ιOK {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (q : (𝓞 K)[X]) :
    rhoB hp b m K ⟨ιOK K q, ιOK_mem_BSub q⟩ = phiOK p b m K q := by
  unfold rhoB
  let ψ : (𝓞 K)[X] →+* BSub p b m K :=
    (ιOK K).codRestrict (BSub p b m K).toSubring ιOK_mem_BSub
  let _ := ψ.toAlgebra
  have _ : IsLocalization.Away (FZ_OK p b m K) (BSub p b m K) := BSub_isLocalization hp b m K
  exact IsLocalization.Away.lift_eq (FZ_OK p b m K) (phiOK_FZ_isUnit b m K) q

lemma rhoB_aeval_int {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (q : ℤ[X]) :
    rhoB hp b m K ⟨Polynomial.aeval (RatFunc.X : RatFunc K) q, aeval_int_mem_BSub q⟩ =
      mkQ p m K (scaleToT K b (q.map (Int.castRingHom K))) := by
  have heq : (⟨Polynomial.aeval (RatFunc.X : RatFunc K) q, aeval_int_mem_BSub q⟩ : BSub p b m K) =
      ⟨ιOK K (q.map (Int.castRingHom (𝓞 K))), ιOK_mem_BSub _⟩ :=
    Subtype.ext (ιOK_map_int_eq_aeval q).symm
  rw [heq, rhoB_ιOK, phiOK_map_int]

def jet0P (p m : ℕ) (K : Type) [Field K] (q : K[X]) : K[X] :=
  Polynomial.modByMonic q (JTK K p m)
def jet1P (p m : ℕ) (K : Type) [Field K] (q : K[X]) : K[X] :=
  Polynomial.modByMonic (Polynomial.divByMonic q (JTK K p m)) (JTK K p m)
def jet2P (p m : ℕ) (K : Type) [Field K] (q : K[X]) : K[X] :=
  Polynomial.modByMonic
    (Polynomial.divByMonic (Polynomial.divByMonic q (JTK K p m)) (JTK K p m)) (JTK K p m)
def jet3P (p m : ℕ) (K : Type) [Field K] (q : K[X]) : K[X] :=
  Polynomial.modByMonic
    (Polynomial.divByMonic
      (Polynomial.divByMonic (Polynomial.divByMonic q (JTK K p m)) (JTK K p m)) (JTK K p m))
    (JTK K p m)
def jet4Q (p m : ℕ) (K : Type) [Field K] (q : K[X]) : K[X] :=
  Polynomial.divByMonic
    (Polynomial.divByMonic
      (Polynomial.divByMonic (Polynomial.divByMonic q (JTK K p m)) (JTK K p m)) (JTK K p m))
    (JTK K p m)

lemma jet_decomp (p m : ℕ) (K : Type) [Field K] (q : K[X]) :
    q = jet0P p m K q + jet1P p m K q * JTK K p m + jet2P p m K q * (JTK K p m) ^ 2 +
      jet3P p m K q * (JTK K p m) ^ 3 + jet4Q p m K q * (JTK K p m) ^ 4 := by
  set q0 := Polynomial.divByMonic q (JTK K p m)
  set q1 := Polynomial.divByMonic q0 (JTK K p m)
  set q2 := Polynomial.divByMonic q1 (JTK K p m)
  set q3 := Polynomial.divByMonic q2 (JTK K p m)
  have h0 : jet0P p m K q + JTK K p m * q0 = q := Polynomial.modByMonic_add_div q (JTK K p m)
  have h1 : jet1P p m K q + JTK K p m * q1 = q0 := Polynomial.modByMonic_add_div q0 (JTK K p m)
  have h2 : jet2P p m K q + JTK K p m * q2 = q1 := Polynomial.modByMonic_add_div q1 (JTK K p m)
  have h3 : jet3P p m K q + JTK K p m * q3 = q2 := Polynomial.modByMonic_add_div q2 (JTK K p m)
  change q = jet0P p m K q + jet1P p m K q * JTK K p m + jet2P p m K q * (JTK K p m) ^ 2 +
    jet3P p m K q * (JTK K p m) ^ 3 + q3 * (JTK K p m) ^ 4
  linear_combination -h0 - JTK K p m * h1 - (JTK K p m) ^ 2 * h2 - (JTK K p m) ^ 3 * h3

lemma jet_degree_lt {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] (q : K[X]) :
    (jet0P p m K q).degree < (JTK K p m).degree ∧
    (jet1P p m K q).degree < (JTK K p m).degree ∧
    (jet2P p m K q).degree < (JTK K p m).degree ∧
    (jet3P p m K q).degree < (JTK K p m).degree :=
  ⟨Polynomial.degree_modByMonic_lt _ (JTK_monic hp m),
    Polynomial.degree_modByMonic_lt _ (JTK_monic hp m),
    Polynomial.degree_modByMonic_lt _ (JTK_monic hp m),
    Polynomial.degree_modByMonic_lt _ (JTK_monic hp m)⟩

lemma mod_div_step {p : ℕ} (hp : Nat.Prime p) {m : ℕ} {K : Type} [Field K] {a b : K[X]}
    (ha : a.degree < (JTK K p m).degree) :
    Polynomial.modByMonic (a + b * JTK K p m) (JTK K p m) = a ∧
    Polynomial.divByMonic (a + b * JTK K p m) (JTK K p m) = b := by
  have hm := JTK_monic (K := K) hp m
  have hmod : Polynomial.modByMonic (a + b * JTK K p m) (JTK K p m) = a := by
    rw [add_modByMonic, (modByMonic_eq_self_iff hm).mpr ha,
      (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_left _ _), add_zero]
  have hdiv : Polynomial.divByMonic (a + b * JTK K p m) (JTK K p m) = b := by
    have h1 := Polynomial.modByMonic_add_div (a + b * JTK K p m) (JTK K p m)
    rw [hmod] at h1
    have h2 : JTK K p m * Polynomial.divByMonic (a + b * JTK K p m) (JTK K p m) = JTK K p m * b := by
      linear_combination h1
    exact mul_left_cancel₀ hm.ne_zero h2
  exact ⟨hmod, hdiv⟩

lemma jet_unique {p : ℕ} (hp : Nat.Prime p) {m : ℕ} {K : Type} [Field K] {a0 a1 a2 a3 w : K[X]}
    (h0 : a0.degree < (JTK K p m).degree) (h1 : a1.degree < (JTK K p m).degree)
    (h2 : a2.degree < (JTK K p m).degree) (h3 : a3.degree < (JTK K p m).degree) :
    let P := a0 + a1 * JTK K p m + a2 * (JTK K p m) ^ 2 + a3 * (JTK K p m) ^ 3 + w * (JTK K p m) ^ 4
    jet0P p m K P = a0 ∧ jet1P p m K P = a1 ∧ jet2P p m K P = a2 ∧ jet3P p m K P = a3 := by
  intro P
  have e0 : P = a0 + (a1 + a2 * JTK K p m + a3 * (JTK K p m) ^ 2 + w * (JTK K p m) ^ 3) * JTK K p m := by
    dsimp [P]; ring
  have s0 := mod_div_step hp h0 (b := a1 + a2 * JTK K p m + a3 * (JTK K p m) ^ 2 + w * (JTK K p m) ^ 3)
  rw [← e0] at s0
  have e1 : a1 + a2 * JTK K p m + a3 * (JTK K p m) ^ 2 + w * (JTK K p m) ^ 3 =
      a1 + (a2 + a3 * JTK K p m + w * (JTK K p m) ^ 2) * JTK K p m := by ring
  have s1 := mod_div_step hp h1 (b := a2 + a3 * JTK K p m + w * (JTK K p m) ^ 2)
  rw [← e1, ← s0.2] at s1
  have e2 : a2 + a3 * JTK K p m + w * (JTK K p m) ^ 2 = a2 + (a3 + w * JTK K p m) * JTK K p m := by ring
  have s2 := mod_div_step hp h2 (b := a3 + w * JTK K p m)
  rw [← e2, ← s1.2] at s2
  have s3 := mod_div_step hp h3 (b := w)
  rw [← s2.2] at s3
  exact ⟨s0.1, s1.1, s2.1, s3.1⟩

lemma jet_congr {p : ℕ} (hp : Nat.Prime p) {m : ℕ} {K : Type} [Field K] {q1 q2 : K[X]}
    (h : mkQ p m K q1 = mkQ p m K q2) :
    jet0P p m K q1 = jet0P p m K q2 ∧ jet1P p m K q1 = jet1P p m K q2 ∧
    jet2P p m K q1 = jet2P p m K q2 ∧ jet3P p m K q1 = jet3P p m K q2 := by
  obtain ⟨w, hw⟩ := (mkQ_eq_iff p m K q1 q2).mp h
  have hq1 : q1 = jet0P p m K q2 + jet1P p m K q2 * JTK K p m +
      jet2P p m K q2 * (JTK K p m) ^ 2 + jet3P p m K q2 * (JTK K p m) ^ 3 +
      (jet4Q p m K q2 + w) * (JTK K p m) ^ 4 := by
    have hq2 := jet_decomp p m K q2
    linear_combination hw + hq2
  obtain ⟨d0, d1, d2, d3⟩ := jet_degree_lt hp m K q2
  have hu := jet_unique hp d0 d1 d2 d3 (w := jet4Q p m K q2 + w)
  simpa only [← hq1] using hu

def jet0 {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] : QRing p m K → K[X] :=
  Quotient.lift (jet0P p m K) (fun _ _ h => (jet_congr hp (Quotient.sound h)).1)

def jet1 {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] : QRing p m K → K[X] :=
  Quotient.lift (jet1P p m K) (fun _ _ h => (jet_congr hp (Quotient.sound h)).2.1)

def jet2 {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] : QRing p m K → K[X] :=
  Quotient.lift (jet2P p m K) (fun _ _ h => (jet_congr hp (Quotient.sound h)).2.2.1)

def jet3 {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] : QRing p m K → K[X] :=
  Quotient.lift (jet3P p m K) (fun _ _ h => (jet_congr hp (Quotient.sound h)).2.2.2)

lemma jet_mkQ {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] (q : K[X]) :
    jet0 hp m K (mkQ p m K q) = jet0P p m K q ∧
    jet1 hp m K (mkQ p m K q) = jet1P p m K q ∧
    jet2 hp m K (mkQ p m K q) = jet2P p m K q ∧
    jet3 hp m K (mkQ p m K q) = jet3P p m K q :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma jet_mkQ_unique {p : ℕ} (hp : Nat.Prime p) {m : ℕ} {K : Type} [Field K]
    {a0 a1 a2 a3 w : K[X]}
    (h0 : a0.degree < (JTK K p m).degree) (h1 : a1.degree < (JTK K p m).degree)
    (h2 : a2.degree < (JTK K p m).degree) (h3 : a3.degree < (JTK K p m).degree) :
    let r := mkQ p m K (a0 + a1 * JTK K p m + a2 * (JTK K p m) ^ 2 +
      a3 * (JTK K p m) ^ 3 + w * (JTK K p m) ^ 4)
    jet0 hp m K r = a0 ∧ jet1 hp m K r = a1 ∧ jet2 hp m K r = a2 ∧ jet3 hp m K r = a3 :=
  jet_unique hp h0 h1 h2 h3

lemma jet_zero {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] :
    jet0 hp m K 0 = 0 ∧ jet1 hp m K 0 = 0 ∧ jet2 hp m K 0 = 0 ∧ jet3 hp m K 0 = 0 := by
  have hdeg : (0 : K[X]).degree < (JTK K p m).degree := by
    rw [degree_zero, JTK_degree hp m]; exact WithBot.bot_lt_coe _
  have := jet_mkQ_unique hp hdeg hdeg hdeg hdeg (w := 0)
  simpa using this

lemma jet_C {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] (c : K) :
    jet0 hp m K (mkQ p m K (C c)) = C c ∧ jet1 hp m K (mkQ p m K (C c)) = 0 ∧
    jet2 hp m K (mkQ p m K (C c)) = 0 ∧ jet3 hp m K (mkQ p m K (C c)) = 0 := by
  have h0 : (C c).degree < (JTK K p m).degree := by
    rw [JTK_degree hp m]; exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))
  have h1 : (0 : K[X]).degree < (JTK K p m).degree := by
    rw [degree_zero, JTK_degree hp m]; exact WithBot.bot_lt_coe _
  have := jet_mkQ_unique hp h0 h1 h1 h1 (w := 0)
  simpa using this

lemma jet_add {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] (x y : QRing p m K) :
    jet0 hp m K (x + y) = jet0 hp m K x + jet0 hp m K y ∧
    jet1 hp m K (x + y) = jet1 hp m K x + jet1 hp m K y ∧
    jet2 hp m K (x + y) = jet2 hp m K x + jet2 hp m K y ∧
    jet3 hp m K (x + y) = jet3 hp m K x + jet3 hp m K y := by
  obtain ⟨q1, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q2, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p0, p1, p2, p3⟩ := jet_degree_lt hp m K q1
  obtain ⟨r0, r1, r2, r3⟩ := jet_degree_lt hp m K q2
  have hsum : q1 + q2 = (jet0P p m K q1 + jet0P p m K q2) +
      (jet1P p m K q1 + jet1P p m K q2) * JTK K p m +
      (jet2P p m K q1 + jet2P p m K q2) * (JTK K p m) ^ 2 +
      (jet3P p m K q1 + jet3P p m K q2) * (JTK K p m) ^ 3 +
      (jet4Q p m K q1 + jet4Q p m K q2) * (JTK K p m) ^ 4 := by
    have hq1 := jet_decomp p m K q1
    have hq2 := jet_decomp p m K q2
    linear_combination hq1 + hq2
  have hu := jet_mkQ_unique hp
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt p0 r0))
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt p1 r1))
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt p2 r2))
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt p3 r3))
    (w := jet4Q p m K q1 + jet4Q p m K q2)
  rw [← hsum, map_add] at hu
  exact hu

lemma jet_neg {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (K : Type) [Field K] (x : QRing p m K) :
    jet0 hp m K (-x) = -jet0 hp m K x ∧ jet1 hp m K (-x) = -jet1 hp m K x ∧
    jet2 hp m K (-x) = -jet2 hp m K x ∧ jet3 hp m K (-x) = -jet3 hp m K x := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p0, p1, p2, p3⟩ := jet_degree_lt hp m K q
  have hneg : -q = (-jet0P p m K q) + (-jet1P p m K q) * JTK K p m +
      (-jet2P p m K q) * (JTK K p m) ^ 2 + (-jet3P p m K q) * (JTK K p m) ^ 3 +
      (-jet4Q p m K q) * (JTK K p m) ^ 4 := by
    have hq := jet_decomp p m K q
    linear_combination -hq
  have n0 : (-jet0P p m K q).degree < (JTK K p m).degree := by rwa [degree_neg]
  have n1 : (-jet1P p m K q).degree < (JTK K p m).degree := by rwa [degree_neg]
  have n2 : (-jet2P p m K q).degree < (JTK K p m).degree := by rwa [degree_neg]
  have n3 : (-jet3P p m K q).degree < (JTK K p m).degree := by rwa [degree_neg]
  have hu := jet_mkQ_unique hp n0 n1 n2 n3 (w := -jet4Q p m K q)
  rw [← hneg, map_neg] at hu
  exact hu

lemma jet_mul_cusp {p : ℕ} (hp : Nat.Prime p) {m : ℕ} {K : Type} [Field K]
    {x y : QRing p m K} {c1 c2 : K}
    (hx0 : jet0 hp m K x = C c1) (hx1 : jet1 hp m K x = 0)
    (hy0 : jet0 hp m K y = C c2) (hy1 : jet1 hp m K y = 0) :
    jet0 hp m K (x * y) = C (c1 * c2) ∧
    jet1 hp m K (x * y) = 0 ∧
    jet2 hp m K (x * y) = C c1 * jet2 hp m K y + C c2 * jet2 hp m K x ∧
    jet3 hp m K (x * y) = C c1 * jet3 hp m K y + C c2 * jet3 hp m K x := by
  obtain ⟨q1, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q2, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨_, _, p2, p3⟩ := jet_degree_lt hp m K q1
  obtain ⟨_, _, r2, r3⟩ := jet_degree_lt hp m K q2
  set a2 := jet2P p m K q1
  set a3 := jet3P p m K q1
  set a4 := jet4Q p m K q1
  set b2 := jet2P p m K q2
  set b3 := jet3P p m K q2
  set b4 := jet4Q p m K q2
  have hq1 : q1 = C c1 + a2 * (JTK K p m) ^ 2 + a3 * (JTK K p m) ^ 3 + a4 * (JTK K p m) ^ 4 := by
    have h := jet_decomp p m K q1
    change jet0P p m K q1 = C c1 at hx0
    change jet1P p m K q1 = 0 at hx1
    rw [hx0, hx1] at h
    linear_combination h
  have hq2 : q2 = C c2 + b2 * (JTK K p m) ^ 2 + b3 * (JTK K p m) ^ 3 + b4 * (JTK K p m) ^ 4 := by
    have h := jet_decomp p m K q2
    change jet0P p m K q2 = C c2 at hy0
    change jet1P p m K q2 = 0 at hy1
    rw [hy0, hy1] at h
    linear_combination h
  set W : K[X] := a2 * b2 + (a2 * b3 + a3 * b2) * JTK K p m +
    (a3 * b3 + a2 * b4 + a4 * b2) * (JTK K p m) ^ 2 +
    (a3 * b4 + a4 * b3) * (JTK K p m) ^ 3 +
    a4 * b4 * (JTK K p m) ^ 4 + C c1 * b4 + C c2 * a4
  have hprod : q1 * q2 = C (c1 * c2) + 0 * JTK K p m +
      (C c1 * b2 + C c2 * a2) * (JTK K p m) ^ 2 +
      (C c1 * b3 + C c2 * a3) * (JTK K p m) ^ 3 + W * (JTK K p m) ^ 4 := by
    rw [hq1, hq2, map_mul]
    dsimp [W]
    ring
  have dC : ∀ a : K, (C a).degree < (JTK K p m).degree := fun a => by
    rw [JTK_degree hp m]; exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))
  have d0 : (0 : K[X]).degree < (JTK K p m).degree := by
    rw [degree_zero, JTK_degree hp m]; exact WithBot.bot_lt_coe _
  have dmul : ∀ (a : K) (r : K[X]), r.degree < (JTK K p m).degree →
      (C a * r).degree < (JTK K p m).degree :=
    fun a r hr => lt_of_le_of_lt (deg_C_mul_le a r) hr
  have hu := jet_mkQ_unique hp (dC (c1 * c2)) d0
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt (dmul c1 _ r2) (dmul c2 _ p2)))
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt (dmul c1 _ r3) (dmul c2 _ p3))) (w := W)
  rw [← hprod, map_mul] at hu
  exact hu

lemma rhoB_in_R2d_poly {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (x : BSub p b m K) :
    ∃ q : (R2d b K)[X], rhoB hp b m K x = mkQ p m K (q.map (R2d b K).subtype) := by
  let S_sub : Subring (QRing p m K) :=
    ((mkQ p m K).comp (Polynomial.mapRingHom (R2d b K).subtype)).range
  have h_in : ∀ q : (𝓞 K)[X], phiOK p b m K q ∈ S_sub := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 h1 h2 => rw [map_add]; exact S_sub.add_mem h1 h2
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : phiOK p b m K (C a) ∈ S_sub := by
        refine ⟨C (⟨(a : K), OK_mem_R2d a⟩ : R2d b K), ?_⟩
        change mkQ p m K ((C (⟨(a : K), OK_mem_R2d a⟩ : R2d b K)).map (R2d b K).subtype) =
          mkQ p m K (scaleToT K b ((C a).map (algebraMap (𝓞 K) K)))
        simp [scaleToT]
      have hX : phiOK p b m K X ∈ S_sub := by
        refine ⟨C (⟨(dInt b : K)⁻¹, inv_dInt_mem_R2d⟩ : R2d b K) * X, ?_⟩
        change mkQ p m K ((C (⟨(dInt b : K)⁻¹, inv_dInt_mem_R2d⟩ : R2d b K) * X).map
            (R2d b K).subtype) =
          mkQ p m K (scaleToT K b (X.map (algebraMap (𝓞 K) K)))
        simp [scaleToT, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      exact S_sub.mul_mem hC (S_sub.pow_mem hX n)
  have hJR_map : ((3 + X ^ (degD p m) : (R2d b K)[X]).map (R2d b K).subtype) = JTK K p m := by
    rw [JTK_eq, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X]
  have h_g_inv : ∃ y ∈ S_sub, y * phiOK p b m K ((gZ p b m).map (Int.castRingHom (𝓞 K))) = 1 := by
    set half : R2d b K := ⟨(2 : K)⁻¹, inv_two_mem_R2d⟩
    set JR : (R2d b K)[X] := 3 + X ^ (degD p m)
    set qR : (R2d b K)[X] :=
      C half * (1 - C half * JR + C (half ^ 2) * JR ^ 2 - C (half ^ 3) * JR ^ 3)
    refine ⟨mkQ p m K (qR.map (R2d b K).subtype), ⟨qR, rfl⟩, ?_⟩
    rw [phiOK_map_int, scaleToT_gZ, ← map_mul, ← map_one (mkQ p m K), mkQ_eq_iff]
    have hgT : gTK K p m = C 2 + JTK K p m := by
      rw [gTK_eq, JTK_eq, map_ofNat (C : K →+* K[X]) 2]; ring
    refine ⟨-C ((16 : K)⁻¹), ?_⟩
    rw [hgT]
    have hq_map : qR.map (R2d b K).subtype =
        C (2 : K)⁻¹ * (1 - C (2 : K)⁻¹ * JTK K p m + C (2 : K)⁻¹ ^ 2 * (JTK K p m) ^ 2 -
          C (2 : K)⁻¹ ^ 3 * (JTK K p m) ^ 3) := by
      dsimp [qR]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_one, hJR_map]
      rw [show (R2d b K).subtype (half ^ 2) = (2 : K)⁻¹ ^ 2 by rfl,
        show (R2d b K).subtype (half ^ 3) = (2 : K)⁻¹ ^ 3 by rfl,
        show (R2d b K).subtype half = (2 : K)⁻¹ by rfl, C_pow, C_pow]
    rw [hq_map]
    have h2 : C (2 : K)⁻¹ * C (2 : K) = (1 : K[X]) := by rw [← C_mul]; norm_num
    have h16 : C (16 : K)⁻¹ = C (2 : K)⁻¹ ^ 4 := by rw [← C_pow]; norm_num
    rw [h16]
    linear_combination (1 - C (2 : K)⁻¹ * JTK K p m + C (2 : K)⁻¹ ^ 2 * (JTK K p m) ^ 2 -
      C (2 : K)⁻¹ ^ 3 * (JTK K p m) ^ 3) * h2
  have h_f_inv : ∀ i : Fin (m + 1),
      ∃ y ∈ S_sub, y * phiOK p b m K ((fZ p b m i).map (Int.castRingHom (𝓞 K))) = 1 := by
    intro i
    set JR : (R2d b K)[X] := 3 + X ^ (degD p m)
    set aR : (R2d b K)[X] := 2 * X ^ (sExp i.val)
    set qR : (R2d b K)[X] := 1 - aR * JR + aR ^ 2 * JR ^ 2 - aR ^ 3 * JR ^ 3
    refine ⟨mkQ p m K (qR.map (R2d b K).subtype), ⟨qR, rfl⟩, ?_⟩
    rw [phiOK_map_int, scaleToT_fZ, mkQ_fTK_eq, ← map_mul, ← map_one (mkQ p m K), mkQ_eq_iff]
    have haR : aR.map (R2d b K).subtype = C 2 * X ^ (sExp i.val) := by
      dsimp [aR]
      rw [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X,
        map_ofNat (C : K →+* K[X]) 2]
    refine ⟨-(C 2 * X ^ (sExp i.val)) ^ 4, ?_⟩
    simp only [qR, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, hJR_map, haR]
    ring
  have h_F_inv : ∃ y ∈ S_sub, y * phiOK p b m K (FZ_OK p b m K) = 1 := by
    obtain ⟨yg, hyg, hgy⟩ := h_g_inv
    choose yf hyf hfy using h_f_inv
    refine ⟨yg * ∏ i : Fin (m + 1), yf i, S_sub.mul_mem hyg (S_sub.prod_mem fun i _ => hyf i), ?_⟩
    rw [FZ_OK, FZ, Polynomial.map_mul, Polynomial.map_prod, map_mul, map_prod]
    calc (yg * ∏ i, yf i) * (phiOK p b m K ((gZ p b m).map _) *
            ∏ i, phiOK p b m K ((fZ p b m i).map _))
        = (yg * phiOK p b m K ((gZ p b m).map _)) *
            ∏ i, (yf i * phiOK p b m K ((fZ p b m i).map _)) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = 1 := by simp [hgy, hfy]
  obtain ⟨yF, hyF, hFy⟩ := h_F_inv
  obtain ⟨n, q, hq⟩ := BSub_denominators hp x.property
  have hbp : x * ⟨ιOK K (FZ_OK p b m K), ιOK_mem_BSub _⟩ ^ n = ⟨ιOK K q, ιOK_mem_BSub q⟩ :=
    Subtype.ext (by
      change x.val * (ιOK K (FZ_OK p b m K)) ^ n = ιOK K q
      rw [FZ_OK, ιOK_map_int_eq_aeval]; exact hq)
  have hrho := congrArg (rhoB hp b m K) hbp
  rw [(rhoB hp b m K).map_mul, map_pow (rhoB hp b m K), rhoB_ιOK, rhoB_ιOK] at hrho
  have hEq : rhoB hp b m K x = phiOK p b m K q * yF ^ n := by
    calc rhoB hp b m K x = rhoB hp b m K x * (phiOK p b m K (FZ_OK p b m K) * yF) ^ n := by
            rw [mul_comm (phiOK p b m K (FZ_OK p b m K)), hFy, one_pow, mul_one]
      _ = (rhoB hp b m K x * phiOK p b m K (FZ_OK p b m K) ^ n) * yF ^ n := by rw [mul_pow]; ring
      _ = phiOK p b m K q * yF ^ n := by rw [hrho]
  obtain ⟨q', hq'⟩ := S_sub.mul_mem (h_in q) (S_sub.pow_mem hyF n)
  exact ⟨q', hEq.trans hq'.symm⟩

lemma jet0_coeff_mem_R2d {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (x : BSub p b m K) (k : ℕ) :
    (jet0 hp m K (rhoB hp b m K x)).coeff k ∈ R2d b K := by
  obtain ⟨q, hq⟩ := rhoB_in_R2d_poly hp b m K x
  rw [hq, (jet_mkQ hp m K _).1]
  set JR : (R2d b K)[X] := 3 + X ^ (degD p m)
  have hJRm : JR.Monic := by
    dsimp [JR]
    rw [add_comm]
    apply (monic_X_pow (degD p m)).add_of_left
    rw [degree_X_pow, ← map_ofNat (C : R2d b K →+* (R2d b K)[X]) 3]
    exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))
  have hJRmap : JR.map (R2d b K).subtype = JTK K p m := by
    rw [JTK_eq, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X]
  rw [jet0P, ← hJRmap, ← Polynomial.map_modByMonic (R2d b K).subtype hJRm, coeff_map]
  exact (Polynomial.modByMonic q JR).coeff k |>.property

def CuspPred {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K]
    (r : QRing p m K) : Prop :=
  (∃ c : K, jet0 hp m K r = C c) ∧
  jet1 hp m K r = 0 ∧
  (∀ P ∈ H, lamPoly P (jet2 hp m K r) = 0) ∧
  8 * (jet3 hp m K r).coeff 0 + 4 * (jet2 hp m K r).coeff 0 =
    (dInt b : K) * (jet2 hp m K r).coeff 1

lemma CuspPred_zero {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] :
    CuspPred hp b H (0 : QRing p m K) := by
  obtain ⟨h0, h1, h2, h3⟩ := jet_zero hp m K
  exact ⟨⟨0, by simp [h0]⟩, h1, fun P _ => by rw [h2, lamPoly_zero], by simp [h2, h3]⟩

lemma CuspPred_C {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K] (c : K) :
    CuspPred hp b H (mkQ p m K (C c)) := by
  obtain ⟨h0, h1, h2, h3⟩ := jet_C hp m K c
  exact ⟨⟨c, h0⟩, h1, fun P _ => by rw [h2, lamPoly_zero], by simp [h2, h3]⟩

lemma CuspPred_add {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K]
    {x y : QRing p m K} (hx : CuspPred hp b H x) (hy : CuspPred hp b H y) :
    CuspPred hp b H (x + y) := by
  obtain ⟨⟨c1, hx0⟩, hx1, hx2, hx3⟩ := hx
  obtain ⟨⟨c2, hy0⟩, hy1, hy2, hy3⟩ := hy
  obtain ⟨a0, a1, a2, a3⟩ := jet_add hp m K x y
  refine ⟨⟨c1 + c2, by rw [a0, hx0, hy0, map_add]⟩, by rw [a1, hx1, hy1, add_zero],
    fun P hP => by rw [a2, lamPoly_add, hx2 P hP, hy2 P hP, add_zero], ?_⟩
  rw [a2, a3, coeff_add, coeff_add, coeff_add]
  linear_combination hx3 + hy3

lemma CuspPred_neg {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K]
    {x : QRing p m K} (hx : CuspPred hp b H x) : CuspPred hp b H (-x) := by
  obtain ⟨⟨c1, hx0⟩, hx1, hx2, hx3⟩ := hx
  obtain ⟨a0, a1, a2, a3⟩ := jet_neg hp m K x
  refine ⟨⟨-c1, by rw [a0, hx0, map_neg]⟩, by rw [a1, hx1, neg_zero],
    fun P hP => by rw [a2, lamPoly_neg, hx2 P hP, neg_zero], ?_⟩
  rw [a2, a3, coeff_neg, coeff_neg, coeff_neg]
  linear_combination -hx3

lemma CuspPred_mul {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K]
    {x y : QRing p m K} (hx : CuspPred hp b H x) (hy : CuspPred hp b H y) :
    CuspPred hp b H (x * y) := by
  obtain ⟨⟨c1, hx0⟩, hx1, hx2, hx3⟩ := hx
  obtain ⟨⟨c2, hy0⟩, hy1, hy2, hy3⟩ := hy
  obtain ⟨a0, a1, a2, a3⟩ := jet_mul_cusp hp hx0 hx1 hy0 hy1
  refine ⟨⟨c1 * c2, a0⟩, a1, fun P hP => by
    rw [a2, lamPoly_add, lamPoly_C_mul, lamPoly_C_mul, hx2 P hP, hy2 P hP]; ring, ?_⟩
  rw [a2, a3, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_C_mul, coeff_C_mul]
  linear_combination c1 * hy3 + c2 * hx3

def ASub {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [CharZero K] :
    Subalgebra ℤ (RatFunc K) :=
  Subalgebra.mk
    (Subsemiring.mk
      (Submonoid.mk
        (Subsemigroup.mk
          {a : RatFunc K | ∃ ha : a ∈ BSub p b m K, CuspPred hp b H (rhoB hp b m K ⟨a, ha⟩)}
          (by
            rintro a1 a2 ⟨ha1, hpa1⟩ ⟨ha2, hpa2⟩
            refine ⟨(BSub p b m K).mul_mem ha1 ha2, ?_⟩
            have heq : (⟨a1 * a2, (BSub p b m K).mul_mem ha1 ha2⟩ : BSub p b m K) =
                ⟨a1, ha1⟩ * ⟨a2, ha2⟩ := rfl
            rw [heq, (rhoB hp b m K).map_mul]
            exact CuspPred_mul hp b H hpa1 hpa2))
        ⟨(BSub p b m K).one_mem, by
          rw [show (⟨1, (BSub p b m K).one_mem⟩ : BSub p b m K) = 1 from rfl, (rhoB hp b m K).map_one,
            show (1 : QRing p m K) = mkQ p m K (C 1) by simp]
          exact CuspPred_C hp b H 1⟩)
      (by
        rintro a1 a2 ⟨ha1, hpa1⟩ ⟨ha2, hpa2⟩
        refine ⟨(BSub p b m K).add_mem ha1 ha2, ?_⟩
        have heq : (⟨a1 + a2, (BSub p b m K).add_mem ha1 ha2⟩ : BSub p b m K) =
            ⟨a1, ha1⟩ + ⟨a2, ha2⟩ := rfl
        rw [heq, (rhoB hp b m K).map_add]
        exact CuspPred_add hp b H hpa1 hpa2)
      ⟨(BSub p b m K).zero_mem, by
        rw [show (⟨0, (BSub p b m K).zero_mem⟩ : BSub p b m K) = 0 from rfl, (rhoB hp b m K).map_zero]
        exact CuspPred_zero hp b H K⟩)
    (by
      intro z
      refine ⟨(BSub p b m K).algebraMap_mem z, ?_⟩
      have heq : (⟨algebraMap ℤ (RatFunc K) z, (BSub p b m K).algebraMap_mem z⟩ : BSub p b m K) =
          (z : BSub p b m K) := Subtype.ext (by simp)
      rw [heq, map_intCast (rhoB hp b m K), mkQ_intCast]
      exact CuspPred_C hp b H (z : K))

lemma ASub_le_BSub {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [CharZero K] :
    ASub hp b H K ≤ BSub p b m K :=
  fun _ h => h.1

lemma inc_mem_ASub_iff {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K] [CharZero K] (k : K) :
    algebraMap K (RatFunc K) k ∈ ASub hp b H K ↔ IsIntegral ℤ k := by
  constructor
  · intro hk; exact BSub_inter_K hp k (ASub_le_BSub hp b H K hk)
  · intro hk
    have hmemB : algebraMap K (RatFunc K) k ∈ BSub p b m K :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩))
    refine ⟨hmemB, ?_⟩
    let kOK : 𝓞 K := ⟨k, hk⟩
    have heq : (⟨algebraMap K (RatFunc K) k, hmemB⟩ : BSub p b m K) =
        ⟨ιOK K (C kOK), ιOK_mem_BSub _⟩ := Subtype.ext (ιOK_C kOK).symm
    rw [heq, rhoB_ιOK]
    have hphi : phiOK p b m K (C kOK) = mkQ p m K (C k) := by
      change mkQ p m K (scaleToT K b ((C kOK).map (algebraMap (𝓞 K) K))) = _
      rw [Polynomial.map_C]
      change mkQ p m K (aeval (C (dInt b : K)⁻¹ * X) (C k)) = _
      rw [aeval_C]; rfl
    rw [hphi]
    exact CuspPred_C hp b H k

def piA {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [CharZero K] :
    ASub hp b H K →+* K where
  toFun a := (jet0 hp m K (rhoB hp b m K ⟨a.val, a.property.1⟩)).coeff 0
  map_one' := by
    have h1 : (⟨(1 : ASub hp b H K).val, (1 : ASub hp b H K).property.1⟩ : BSub p b m K) = 1 := rfl
    rw [h1, (rhoB hp b m K).map_one, show (1 : QRing p m K) = mkQ p m K (C 1) by simp,
      (jet_C hp m K 1).1, coeff_C_zero]
  map_zero' := by
    have h0 : (⟨(0 : ASub hp b H K).val, (0 : ASub hp b H K).property.1⟩ : BSub p b m K) = 0 := rfl
    rw [h0, (rhoB hp b m K).map_zero, (jet_zero hp m K).1, Polynomial.coeff_zero]
  map_add' := by
    intro a1 a2
    have heq : (⟨(a1 + a2).val, (a1 + a2).property.1⟩ : BSub p b m K) =
        ⟨a1.val, a1.property.1⟩ + ⟨a2.val, a2.property.1⟩ := rfl
    rw [heq, (rhoB hp b m K).map_add, (jet_add hp m K _ _).1, coeff_add]
  map_mul' := by
    intro a1 a2
    have heq : (⟨(a1 * a2).val, (a1 * a2).property.1⟩ : BSub p b m K) =
        ⟨a1.val, a1.property.1⟩ * ⟨a2.val, a2.property.1⟩ := rfl
    obtain ⟨⟨c1, hc1⟩, ha1, _, _⟩ := a1.property.2
    obtain ⟨⟨c2, hc2⟩, hb1, _, _⟩ := a2.property.2
    rw [heq, (rhoB hp b m K).map_mul, (jet_mul_cusp hp hc1 ha1 hc2 hb1).1, hc1, hc2,
      coeff_C_zero, coeff_C_zero, coeff_C_zero]

lemma piA_eq_jet0 {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K] [CharZero K]
    (a : ASub hp b H K) :
    jet0 hp m K (rhoB hp b m K ⟨a.val, a.property.1⟩) = C (piA hp b H K a) := by
  obtain ⟨⟨c, hc⟩, _, _, _⟩ := a.property.2
  have hpi : piA hp b H K a = c := by simp [piA, hc]
  rw [hpi, hc]

lemma piA_const {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) {K : Type} [Field K] [CharZero K]
    (a : ASub hp b H K) (k : K) (hk : a.val = algebraMap K (RatFunc K) k) :
    piA hp b H K a = k := by
  have hint : IsIntegral ℤ k := (inc_mem_ASub_iff hp b H k).mp (hk ▸ a.property)
  let kOK : 𝓞 K := ⟨k, hint⟩
  have heq : (⟨a.val, a.property.1⟩ : BSub p b m K) = ⟨ιOK K (C kOK), ιOK_mem_BSub _⟩ :=
    Subtype.ext (hk.trans (ιOK_C kOK).symm)
  have hrho : rhoB hp b m K ⟨a.val, a.property.1⟩ = mkQ p m K (C k) := by
    rw [heq, rhoB_ιOK]
    change mkQ p m K (scaleToT K b ((C kOK).map (algebraMap (𝓞 K) K))) = _
    rw [Polynomial.map_C]
    change mkQ p m K (aeval (C (dInt b : K)⁻¹ * X) (C k)) = _
    rw [aeval_C]; rfl
  change (jet0 hp m K (rhoB hp b m K ⟨a.val, a.property.1⟩)).coeff 0 = k
  rw [hrho, (jet_C hp m K k).1, coeff_C_zero]

lemma exists_lift_inv2d {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [CharZero K] :
    ∃ v : ASub hp b H K, rhoB hp b m K ⟨v.val, v.property.1⟩ =
      mkQ p m K (C (2 * (dInt b : K))⁻¹) := by
  set gB : BSub p b m K := ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m), aeval_int_mem_BSub _⟩
  set JB : BSub p b m K := ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (JZ p b m), aeval_int_mem_BSub _⟩
  obtain ⟨gInv, hgInv⟩ := (BSub_gZ_isUnit hp b m K).exists_right_inv
  set v2 : BSub p b m K := gInv * (1 + gInv * JB + gInv ^ 2 * JB ^ 2 + gInv ^ 3 * JB ^ 3)
  have hrho_g : rhoB hp b m K gB = mkQ p m K (C 2 + JTK K p m) := by
    rw [rhoB_aeval_int, scaleToT_gZ]
    congr 1
    rw [gTK_eq, JTK_eq, map_ofNat (C : K →+* K[X]) 2]; ring
  have hrho_J : rhoB hp b m K JB = mkQ p m K (JTK K p m) := by
    rw [rhoB_aeval_int, scaleToT_JZ]
  have hv2 : rhoB hp b m K v2 = mkQ p m K (C (2 : K)⁻¹) := by
    have hmul : (2 : QRing p m K) * rhoB hp b m K v2 = 1 := by
      have hg2 : (2 : QRing p m K) = rhoB hp b m K gB - rhoB hp b m K JB := by
        rw [hrho_g, hrho_J, ← map_sub, add_sub_cancel_right]
        exact mkQ_ofNat p m K 2
      have hgi : rhoB hp b m K gB * rhoB hp b m K gInv = 1 := by
        rw [← (rhoB hp b m K).map_mul, hgInv, (rhoB hp b m K).map_one]
      have hJ4 : (rhoB hp b m K JB) ^ 4 = 0 := by rw [hrho_J, ← map_pow, mkQ_JT_pow4]
      dsimp [v2]
      rw [hg2, (rhoB hp b m K).map_mul, (rhoB hp b m K).map_add, (rhoB hp b m K).map_add,
        (rhoB hp b m K).map_add, (rhoB hp b m K).map_one, (rhoB hp b m K).map_mul,
        (rhoB hp b m K).map_mul, (rhoB hp b m K).map_mul,
        map_pow (rhoB hp b m K), map_pow (rhoB hp b m K), map_pow (rhoB hp b m K),
        map_pow (rhoB hp b m K)]
      have h1 : (rhoB hp b m K gB - rhoB hp b m K JB) *
          (rhoB hp b m K gInv * (1 + rhoB hp b m K gInv * rhoB hp b m K JB +
            rhoB hp b m K gInv ^ 2 * rhoB hp b m K JB ^ 2 +
            rhoB hp b m K gInv ^ 3 * rhoB hp b m K JB ^ 3)) =
          (rhoB hp b m K gB * rhoB hp b m K gInv) *
            (1 + rhoB hp b m K gInv * rhoB hp b m K JB +
              rhoB hp b m K gInv ^ 2 * rhoB hp b m K JB ^ 2 +
              rhoB hp b m K gInv ^ 3 * rhoB hp b m K JB ^ 3) -
          (rhoB hp b m K gInv * rhoB hp b m K JB +
            rhoB hp b m K gInv ^ 2 * rhoB hp b m K JB ^ 2 +
            rhoB hp b m K gInv ^ 3 * rhoB hp b m K JB ^ 3 +
            rhoB hp b m K gInv ^ 4 * rhoB hp b m K JB ^ 4) := by ring
      rw [h1, hgi, one_mul, hJ4]; ring
    have h2u : mkQ p m K (C (2 : K)⁻¹) * (2 : QRing p m K) = 1 := by
      rw [mkQ_ofNat p m K 2, ← map_mul, ← C_mul]; norm_num
    calc rhoB hp b m K v2 = (mkQ p m K (C (2 : K)⁻¹) * (2 : QRing p m K)) * rhoB hp b m K v2 := by
            rw [h2u, one_mul]
      _ = mkQ p m K (C (2 : K)⁻¹) * ((2 : QRing p m K) * rhoB hp b m K v2) := by ring
      _ = mkQ p m K (C (2 : K)⁻¹) := by rw [hmul, mul_one]
  set D := degD p m
  have hD1 : 1 ≤ D := degD_pos hp m
  have hcop : IsCoprime (dInt b) (81 : ℤ) := by
    have h73 : IsCoprime (73 : ℤ) 81 := ⟨10, -9, by norm_num⟩
    exact h73.pow_left
  obtain ⟨r, s, hrs⟩ := hcop
  set wZ : ℤ[X] := C ((dInt b) ^ (D - 1)) * X ^ D *
    (108 + 54 * (TZ b) ^ D + 12 * (TZ b) ^ (2 * D) + (TZ b) ^ (3 * D))
  set vdZ : ℤ[X] := C r - C s * wZ
  set vd : BSub p b m K := ⟨Polynomial.aeval (RatFunc.X : RatFunc K) vdZ, aeval_int_mem_BSub _⟩
  have hd_id : C (dInt b) * wZ = (JZ p b m) ^ 4 - 81 := by
    have hTZd : (TZ b) ^ D = C ((dInt b) ^ D) * X ^ D := by
      rw [TZ, mul_pow, ← C_pow]
    have hdd : dInt b * (dInt b) ^ (D - 1) = (dInt b) ^ D := by
      conv_rhs => rw [← Nat.sub_add_cancel hD1, pow_succ']
    have hCw : C (dInt b) * (C ((dInt b) ^ (D - 1)) * X ^ D) = (TZ b) ^ D := by
      rw [← mul_assoc, ← C_mul, hdd, hTZd]
    have h1 : C (dInt b) * wZ =
        (TZ b) ^ D * (108 + 54 * (TZ b) ^ D + 12 * (TZ b) ^ (2 * D) + (TZ b) ^ (3 * D)) := by
      dsimp [wZ]; rw [← mul_assoc, hCw]
    rw [h1, JZ]
    change (TZ b) ^ D * (108 + 54 * (TZ b) ^ D + 12 * (TZ b) ^ (2 * D) + (TZ b) ^ (3 * D)) =
      (3 + (TZ b) ^ D) ^ 4 - 81
    rw [show 2 * D = D + D by omega, show 3 * D = D + D + D by omega, pow_add, pow_add]
    ring
  have hvd : rhoB hp b m K vd = mkQ p m K (C (dInt b : K)⁻¹) := by
    have hmul : (dInt b : QRing p m K) * rhoB hp b m K vd = 1 := by
      rw [rhoB_aeval_int]
      have h1 : C (dInt b) * vdZ = 1 - C s * (JZ p b m) ^ 4 := by
        dsimp [vdZ]
        rw [mul_sub, mul_left_comm (C (dInt b)) (C s), hd_id, ← C_mul]
        have h81 : C (dInt b * r) + C s * 81 = 1 := by
          rw [← map_ofNat (C : ℤ →+* ℤ[X]) 81, ← C_mul, ← C_add,
            show dInt b * r + s * 81 = 1 by linarith, C_1]
        linear_combination h81
      have h2 := congrArg (fun q : ℤ[X] => mkQ p m K (scaleToT K b (q.map (Int.castRingHom K)))) h1
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_one, map_mul, map_sub, map_pow, map_one, scaleToT_JZ,
        Int.coe_castRingHom] at h2
      have hJ4 : mkQ p m K (JTK K p m) ^ 4 = 0 := by rw [← map_pow, mkQ_JT_pow4]
      rw [hJ4, mul_zero, sub_zero, scaleToT, aeval_C, algebraMap_eq, ← mkQ_intCast] at h2
      exact h2
    have hdu : mkQ p m K (C (dInt b : K)⁻¹) * (dInt b : QRing p m K) = 1 := by
      rw [mkQ_intCast, ← map_mul, ← C_mul, inv_mul_cancel₀ (dInt_cast_ne_zero b), C_1, map_one]
    calc rhoB hp b m K vd
        = (mkQ p m K (C (dInt b : K)⁻¹) * (dInt b : QRing p m K)) * rhoB hp b m K vd := by
            rw [hdu, one_mul]
      _ = mkQ p m K (C (dInt b : K)⁻¹) * ((dInt b : QRing p m K) * rhoB hp b m K vd) := by ring
      _ = mkQ p m K (C (dInt b : K)⁻¹) := by rw [hmul, mul_one]
  set vB : BSub p b m K := v2 * vd
  have hvB : rhoB hp b m K vB = mkQ p m K (C (2 * (dInt b : K))⁻¹) := by
    rw [(rhoB hp b m K).map_mul, hv2, hvd, ← map_mul, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm]
  have hvA : vB.val ∈ ASub hp b H K := ⟨vB.property, hvB ▸ CuspPred_C hp b H _⟩
  exact ⟨⟨vB.val, hvA⟩, hvB⟩

lemma piA_range {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [CharZero K] (k : K) :
    k ∈ Set.range (piA hp b H K) ↔
      ∃ z : K, IsIntegral ℤ z ∧ ∃ n : ℕ, k = z / (2 * (dInt b : K)) ^ n := by
  constructor
  · rintro ⟨x, rfl⟩
    exact jet0_coeff_mem_R2d hp b m K ⟨x.val, x.property.1⟩ 0
  · rintro ⟨z, hz, n, rfl⟩
    obtain ⟨v, hv⟩ := exists_lift_inv2d hp b H K
    have hzA : algebraMap K (RatFunc K) z ∈ ASub hp b H K := (inc_mem_ASub_iff hp b H z).mpr hz
    refine ⟨⟨algebraMap K (RatFunc K) z, hzA⟩ * v ^ n, ?_⟩
    rw [map_mul, map_pow, piA_const hp b H _ z rfl]
    have hpi_v : piA hp b H K v = (2 * (dInt b : K))⁻¹ := by
      change (jet0 hp m K (rhoB hp b m K ⟨v.val, v.property.1⟩)).coeff 0 = _
      rw [hv, (jet_C hp m K _).1, coeff_C_zero]
    rw [hpi_v, inv_pow, div_eq_mul_inv]

lemma BSub_span_over_ASub {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [CharZero K] :
    let N := 4 * degD p m
    let t : RatFunc K := Polynomial.aeval (RatFunc.X : RatFunc K) (TZ b)
    ∀ x ∈ BSub p b m K, ∃ c : Fin N → ASub hp b H K,
      x = ∑ k : Fin N, (c k).val * t ^ k.val := by
  intro N t xVal hxMem
  set TB : BSub p b m K := ⟨t, aeval_int_mem_BSub (TZ b)⟩
  obtain ⟨v2d, hv2d⟩ := exists_lift_inv2d hp b H K
  have hlift_R2d : ∀ r : R2d b K,
      ∃ a : ASub hp b H K, rhoB hp b m K ⟨a.val, a.property.1⟩ = mkQ p m K (C r.val) := by
    rintro ⟨r, z, hz, n, rfl⟩
    have hzA : algebraMap K (RatFunc K) z ∈ ASub hp b H K := (inc_mem_ASub_iff hp b H z).mpr hz
    refine ⟨⟨algebraMap K (RatFunc K) z, hzA⟩ * v2d ^ n, ?_⟩
    let zOK : 𝓞 K := ⟨z, hz⟩
    have heq : (⟨(⟨algebraMap K (RatFunc K) z, hzA⟩ * v2d ^ n : ASub hp b H K).val,
        (⟨algebraMap K (RatFunc K) z, hzA⟩ * v2d ^ n : ASub hp b H K).property.1⟩ : BSub p b m K) =
        ⟨ιOK K (C zOK), ιOK_mem_BSub _⟩ * ⟨v2d.val, v2d.property.1⟩ ^ n := by
      apply Subtype.ext
      change algebraMap K (RatFunc K) z * v2d.val ^ n = ιOK K (C zOK) * v2d.val ^ n
      rw [ιOK_C]; rfl
    rw [heq, (rhoB hp b m K).map_mul, map_pow (rhoB hp b m K), rhoB_ιOK, hv2d, ← map_pow, ← C_pow]
    have hphi : phiOK p b m K (C zOK) = mkQ p m K (C z) := by
      change mkQ p m K (scaleToT K b ((C zOK).map (algebraMap (𝓞 K) K))) = _
      rw [Polynomial.map_C]
      change mkQ p m K (aeval (C (dInt b : K)⁻¹ * X) (C z)) = _
      rw [aeval_C]; rfl
    rw [hphi, ← map_mul, ← C_mul]
    congr 2
    dsimp only
    rw [inv_pow, div_eq_mul_inv]
  have hN0 : 0 < N := by dsimp [N]; have := degD_pos hp m; omega
  set x : BSub p b m K := ⟨xVal, hxMem⟩
  obtain ⟨q, hq⟩ := rhoB_in_R2d_poly hp b m K x
  set JR : (R2d b K)[X] := 3 + X ^ (degD p m)
  have hJRm : JR.Monic := by
    dsimp [JR]
    rw [add_comm]
    apply (monic_X_pow (degD p m)).add_of_left
    rw [degree_X_pow, ← map_ofNat (C : R2d b K →+* (R2d b K)[X]) 3]
    exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))
  have hJR4m : (JR ^ 4).Monic := hJRm.pow 4
  have hJR4map : (JR ^ 4).map (R2d b K).subtype = (JTK K p m) ^ 4 := by
    rw [Polynomial.map_pow, JTK_eq, Polynomial.map_add, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X]
  set rR : (R2d b K)[X] := Polynomial.modByMonic q (JR ^ 4)
  have hrdeg : rR.degree < (N : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt q hJR4m
    have hJR4deg : (JR ^ 4).degree = (N : WithBot ℕ) := by
      have hd : (JR ^ 4).natDegree = N := by
        have h1 := congrArg natDegree hJR4map
        rw [natDegree_map_eq_of_injective Subtype.val_injective,
          (JTK_monic hp m).natDegree_pow, JTK_natDegree hp m] at h1
        exact h1
      rw [degree_eq_natDegree hJR4m.ne_zero, hd]
    exact hJR4deg ▸ hlt
  have hr_mkQ : rhoB hp b m K x = mkQ p m K (rR.map (R2d b K).subtype) := by
    rw [hq, mkQ_eq_iff, ← hJR4map, ← Polynomial.map_sub]
    refine ⟨(Polynomial.divByMonic q (JR ^ 4)).map (R2d b K).subtype, ?_⟩
    rw [← Polynomial.map_mul]
    congr 1
    have hdiv := Polynomial.modByMonic_add_div q (JR ^ 4)
    linear_combination -hdiv
  choose c0 hc0 using fun k : Fin N => hlift_R2d (rR.coeff k.val)
  set remB : BSub p b m K := x - ∑ k : Fin N, ⟨(c0 k).val, (c0 k).property.1⟩ * TB ^ k.val
  have hrho_TB : rhoB hp b m K TB = mkQ p m K X := by
    rw [rhoB_aeval_int, scaleToT_TZ]
  have hrem0 : rhoB hp b m K remB = 0 := by
    dsimp [remB]
    have hmap_sum : rhoB hp b m K (∑ k : Fin N, ⟨(c0 k).val, (c0 k).property.1⟩ * TB ^ k.val) =
        ∑ k : Fin N, rhoB hp b m K (⟨(c0 k).val, (c0 k).property.1⟩ * TB ^ k.val) :=
      map_sum (rhoB hp b m K).toAddMonoidHom _ _
    rw [(rhoB hp b m K).map_sub, hmap_sum, hr_mkQ]
    have hsum : (∑ k : Fin N, rhoB hp b m K (⟨(c0 k).val, (c0 k).property.1⟩ * TB ^ k.val)) =
        mkQ p m K (rR.map (R2d b K).subtype) := by
      have hpoly : rR.map (R2d b K).subtype = ∑ k : Fin N, C (rR.coeff k.val).val * X ^ k.val := by
        ext j
        rw [coeff_map, sum_coeff_eq]
        by_cases hj : j < N
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp [coeff_C_mul, coeff_X_pow]
          · intro k _ hkj
            have hne : j ≠ k.val := fun h => hkj (Fin.ext h.symm)
            simp [coeff_C_mul, coeff_X_pow, hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · have hzero : rR.coeff j = 0 := coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hrdeg (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hj)))
          rw [hzero, map_zero]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : j ≠ k.val := by have := k.isLt; omega
          simp [coeff_C_mul, coeff_X_pow, hne]
      rw [hpoly, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(rhoB hp b m K).map_mul, map_pow (rhoB hp b m K), hc0 k, hrho_TB, ← map_pow, ← map_mul]
    rw [hsum, sub_self]
  have hremA : remB.val ∈ ASub hp b H K := ⟨remB.property, hrem0 ▸ CuspPred_zero hp b H K⟩
  refine ⟨fun k => if k.val = 0 then c0 k + ⟨remB.val, hremA⟩ else c0 k, ?_⟩
  have hsum_eq : (∑ k : Fin N,
      (if k.val = 0 then (c0 k + ⟨remB.val, hremA⟩ : ASub hp b H K) else c0 k).val * t ^ k.val) =
      remB.val + ∑ k : Fin N, (c0 k).val * t ^ k.val := by
    have hsplit : ∀ k : Fin N,
        (if k.val = 0 then (c0 k + ⟨remB.val, hremA⟩ : ASub hp b H K) else c0 k).val * t ^ k.val =
        (c0 k).val * t ^ k.val + if k = ⟨0, hN0⟩ then remB.val else 0 := by
      intro k
      by_cases hk : k.val = 0
      · have hk' : k = ⟨0, hN0⟩ := Fin.ext hk
        rw [ite_eq_left_iff.mpr (fun h => (h hk).elim),
          ite_eq_left_iff.mpr (fun h => (h hk').elim), hk, pow_zero, mul_one, mul_one,
          Subalgebra.coe_add]
      · have hk' : k ≠ ⟨0, hN0⟩ := fun h => hk (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h => (hk h).elim),
          ite_eq_right_iff.mpr (fun h => (hk' h).elim), add_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', add_comm]
  rw [hsum_eq]
  have hrem_val : remB.val = xVal - ∑ k : Fin N, (c0 k).val * t ^ k.val := by
    change xVal - (BSub p b m K).val (∑ k : Fin N, ⟨(c0 k).val, (c0 k).property.1⟩ * TB ^ k.val) = _
    rw [map_sum]
    congr 1
  rw [hrem_val, sub_add_cancel]

lemma artin_tate_subalgebra {K : Type} [Field K] (A B : Subalgebra ℤ (RatFunc K))
    (hAB : A ≤ B) (G : Finset (RatFunc K)) (hB : B = Algebra.adjoin ℤ (G : Set (RatFunc K)))
    (N : ℕ) (hN : 0 < N) (t : RatFunc K) (ht : t ∈ B)
    (hspan : ∀ b ∈ B, ∃ c : Fin N → A, b = ∑ k : Fin N, (c k).val * t ^ k.val) :
    A.FG := by
  classical
  have hGB : ∀ g ∈ G, g ∈ B := fun g hg => by rw [hB]; exact Algebra.subset_adjoin hg
  choose cGen hcGen using fun g : G => hspan g.val (hGB g.val g.property)
  choose cMul hcMul using fun (i j : Fin N) =>
    hspan (t ^ i.val * t ^ j.val) (B.mul_mem (B.pow_mem ht _) (B.pow_mem ht _))
  let S0 : Finset (RatFunc K) :=
    (G.attach.biUnion fun g => Finset.univ.image fun k : Fin N => (cGen g k).val) ∪
    (Finset.univ.biUnion fun i : Fin N => Finset.univ.biUnion fun j : Fin N =>
      Finset.univ.image fun k : Fin N => (cMul i j k).val)
  let A0 : Subalgebra ℤ (RatFunc K) := Algebra.adjoin ℤ (S0 : Set (RatFunc K))
  have hA0_le : A0 ≤ A := by
    apply Algebra.adjoin_le
    intro x hx
    simp only [Finset.mem_coe, S0, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_attach, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨g, k, rfl⟩ | ⟨i, j, k, rfl⟩
    · exact (cGen g k).property
    · exact (cMul i j k).property
  have hA0_FG : A0.FG := ⟨S0, rfl⟩
  have _ : Algebra.FiniteType ℤ A0 := (Subalgebra.fg_iff_finiteType A0).mp hA0_FG
  have _ : IsNoetherianRing A0 := Algebra.FiniteType.isNoetherianRing ℤ A0
  let M : Submodule A0 (RatFunc K) := Submodule.span A0 (Set.range fun k : Fin N => t ^ k.val)
  have hM_one : (1 : RatFunc K) ∈ M := by
    have h0 : (1 : RatFunc K) = t ^ (⟨0, hN⟩ : Fin N).val := by simp
    rw [h0]
    exact Submodule.subset_span ⟨⟨0, hN⟩, rfl⟩
  have hM_mul_gen : ∀ i j : Fin N, t ^ i.val * t ^ j.val ∈ M := by
    intro i j
    rw [hcMul i j]
    refine Submodule.sum_mem M fun k _ => ?_
    have hkA0 : (cMul i j k).val ∈ A0 := Algebra.subset_adjoin (by
      simp only [Finset.mem_coe, S0, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨i, j, k, rfl⟩)
    exact M.smul_mem (⟨(cMul i j k).val, hkA0⟩ : A0) (Submodule.subset_span ⟨k, rfl⟩)
  have hM_mul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hM_mul_gen i j
      | zero => rw [mul_zero]; exact M.zero_mem
      | add y1 y2 _ _ h1 h2 => rw [mul_add]; exact M.add_mem h1 h2
      | smul a y _ hy =>
        change t ^ i.val * (a.val * y) ∈ M
        rw [mul_left_comm]
        exact M.smul_mem a hy
    | zero => intro y _; rw [zero_mul]; exact M.zero_mem
    | add x1 x2 _ _ h1 h2 => intro y hy; rw [add_mul]; exact M.add_mem (h1 y hy) (h2 y hy)
    | smul a x _ hx =>
      intro y hy
      change (a.val * x) * y ∈ M
      rw [mul_assoc]
      exact M.smul_mem a (hx y hy)
  have hB_le_M : ∀ x ∈ B, x ∈ M := by
    intro x hx
    rw [hB] at hx
    induction hx using Algebra.adjoin_induction with
    | mem g hg =>
      change (⟨g, hg⟩ : G).val ∈ M
      rw [hcGen ⟨g, hg⟩]
      refine Submodule.sum_mem M fun k _ => ?_
      have hkA0 : (cGen ⟨g, hg⟩ k).val ∈ A0 := Algebra.subset_adjoin (by
        simp only [Finset.mem_coe, S0, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_attach, Finset.mem_univ, true_and]
        exact Or.inl ⟨⟨g, hg⟩, k, rfl⟩)
      exact M.smul_mem (⟨(cGen ⟨g, hg⟩ k).val, hkA0⟩ : A0) (Submodule.subset_span ⟨k, rfl⟩)
    | algebraMap z =>
      have hz : algebraMap ℤ (RatFunc K) z = (z : A0) • (1 : RatFunc K) := by
        change algebraMap ℤ (RatFunc K) z = (z : A0).val * 1; simp
      rw [hz]
      exact M.smul_mem (z : A0) hM_one
    | add x y _ _ hx hy => exact M.add_mem hx hy
    | mul x y _ _ hx hy => exact hM_mul x hx y hy
  have hM_fg : M.FG := ⟨Finset.univ.image (fun k : Fin N => t ^ k.val), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have _ : Module.Finite A0 M := Module.Finite.iff_fg.mpr hM_fg
  have _ : IsNoetherian A0 M := isNoetherian_of_isNoetherianRing_of_finite A0 M
  let Nsub : Submodule A0 M :=
    Submodule.mk
      (AddSubmonoid.mk
        (AddSubsemigroup.mk {x : M | x.val ∈ A} (fun hx hy => A.add_mem hx hy))
        A.zero_mem)
      (fun a _ hx => A.mul_mem (hA0_le a.property) hx)
  obtain ⟨T0, hT0⟩ := IsNoetherian.noetherian Nsub
  refine ⟨S0 ∪ T0.image (fun x : M => x.val), ?_⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hxS | ⟨y, hyT, rfl⟩
    · exact hA0_le (Algebra.subset_adjoin hxS)
    · have hyN : y ∈ Nsub := hT0 ▸ Submodule.subset_span hyT
      exact hyN
  · intro x hxA
    have hxM : x ∈ M := hB_le_M x (hAB hxA)
    have hxN : (⟨x, hxM⟩ : M) ∈ Nsub := hxA
    rw [← hT0] at hxN
    have hA0_sub : A0 ≤
        Algebra.adjoin ℤ ((S0 ∪ T0.image (fun y : M => y.val) : Finset (RatFunc K)) : Set (RatFunc K)) :=
      Algebra.adjoin_mono (by simp)
    have hmem : ∀ y : M, y ∈ Submodule.span A0 (T0 : Set M) →
        y.val ∈ Algebra.adjoin ℤ
          ((S0 ∪ T0.image (fun z : M => z.val) : Finset (RatFunc K)) : Set (RatFunc K)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        exact Algebra.subset_adjoin (by
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨z, hz, rfl⟩)
      | zero => exact Subalgebra.zero_mem _
      | add y1 y2 _ _ h1 h2 => exact Subalgebra.add_mem _ h1 h2
      | smul a y _ hy => exact Subalgebra.mul_mem _ (hA0_sub a.property) hy
    exact hmem ⟨x, hxM⟩ hxN

lemma ASub_FG {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [NumberField K] :
    (ASub hp b H K).FG := by
  classical
  let basisOK := RingOfIntegers.basis K
  let G : Finset (RatFunc K) :=
    insert (RatFunc.X : RatFunc K)
      (insert (Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m))⁻¹
        (Finset.univ.image fun j => algebraMap K (RatFunc K) ((basisOK j : 𝓞 K) : K)))
  have hB_eq : BSub p b m K = Algebra.adjoin ℤ (G : Set (RatFunc K)) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro x hx
      rcases hx with rfl | rfl | ⟨k, hk, rfl⟩
      · exact Algebra.subset_adjoin (by simp [G])
      · exact Algebra.subset_adjoin (by simp [G])
      · let kOK : 𝓞 K := ⟨k, hk⟩
        have hrep : kOK = ∑ j, basisOK.repr kOK j • basisOK j :=
          (basisOK.sum_repr kOK).symm
        have hk_eq : algebraMap K (RatFunc K) k =
            ∑ j, (basisOK.repr kOK j : RatFunc K) *
              algebraMap K (RatFunc K) ((basisOK j : 𝓞 K) : K) := by
          have h1 : k = ∑ j, (basisOK.repr kOK j : K) * ((basisOK j : 𝓞 K) : K) := by
            have h2 := congrArg (algebraMap (𝓞 K) K) hrep
            rw [map_sum] at h2
            refine h2.trans (Finset.sum_congr rfl fun j _ => ?_)
            rw [map_zsmul, zsmul_eq_mul]
          rw [h1, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_intCast]
        rw [hk_eq]
        refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
          (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin (by simp [G]))
    · apply Algebra.adjoin_le
      intro x hx
      simp only [Finset.mem_coe, G, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with rfl | rfl | ⟨j, rfl⟩
      · exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          ⟨((basisOK j : 𝓞 K) : K), RingOfIntegers.isIntegral_coe _, rfl⟩))
  have hN0 : 0 < 4 * degD p m := by have := degD_pos hp m; omega
  exact artin_tate_subalgebra (ASub hp b H K) (BSub p b m K) (ASub_le_BSub hp b H K) G hB_eq
    (4 * degD p m) hN0 (Polynomial.aeval (RatFunc.X : RatFunc K) (TZ b))
    (aeval_int_mem_BSub (TZ b)) (BSub_span_over_ASub hp b H K)

lemma clear_den_poly_OK {K : Type} [Field K] [NumberField K] (q : K[X]) :
    ∃ (c : 𝓞 K) (q' : (𝓞 K)[X]), c ≠ 0 ∧
      C (c : K) * q = q'.map (algebraMap (𝓞 K) K) := by
  classical
  have hsec : ∀ j : ℕ, ∃ (d : 𝓞 K) (n : 𝓞 K), d ≠ 0 ∧ (d : K) * q.coeff j = (n : K) := by
    intro j
    obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (q.coeff j)
    refine ⟨d.val, n, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
    simpa [mul_comm] using hnd
  choose ds ns hds hns using hsec
  set c : 𝓞 K := ∏ j ∈ q.support, ds j
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hds j
  have hcoeff : ∀ j : ℕ, ∃ a : 𝓞 K, (c : K) * q.coeff j = (a : K) := by
    intro j
    by_cases hj : j ∈ q.support
    · set c' : 𝓞 K := ∏ i ∈ q.support.erase j, ds i
      have hce : c = ds j * c' := (Finset.mul_prod_erase q.support ds hj).symm
      refine ⟨c' * ns j, ?_⟩
      rw [hce]
      change algebraMap (𝓞 K) K (ds j * c') * q.coeff j = algebraMap (𝓞 K) K (c' * ns j)
      rw [map_mul, map_mul]
      calc ((ds j : 𝓞 K) : K) * (c' : K) * q.coeff j
          = (c' : K) * ((ds j : K) * q.coeff j) := by ring
        _ = (c' : K) * (ns j : K) := by rw [hns j]
    · have h0 : q.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      exact ⟨0, by rw [h0, mul_zero]; rfl⟩
  choose coeffOK hcoeffOK using hcoeff
  set q' : (𝓞 K)[X] := ∑ j ∈ q.support, C (coeffOK j) * X ^ j
  refine ⟨c, q', hc0, ?_⟩
  ext j
  rw [coeff_C_mul, coeff_map]
  dsimp [q']
  rw [sum_coeff_eq]
  by_cases hj : j ∈ q.support
  · rw [Finset.sum_eq_single j]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one, hcoeffOK j]
    · intro i _ hij
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h => (hij h.symm).elim), mul_zero]
    · intro hmem; exact (hmem hj).elim
  · have h0 : q.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [h0, mul_zero]
    symm
    have hs0 : (∑ i ∈ q.support, (C (coeffOK i) * X ^ i).coeff j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h => (hij h).elim), mul_zero]
    rw [hs0, map_zero]

lemma ASub_isFractionRing {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [NumberField K] :
    IsFractionRing (ASub hp b H K) (RatFunc K) := by
  have hJ4_memB : Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4) ∈ BSub p b m K :=
    aeval_int_mem_BSub _
  have hJ4_rho : rhoB hp b m K ⟨_, hJ4_memB⟩ = 0 := by
    rw [rhoB_aeval_int, Polynomial.map_pow, map_pow, scaleToT_JZ, mkQ_JT_pow4]
  have hJ4_ne : Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4) ≠ 0 := by
    rw [← ιOK_map_int_eq_aeval]
    intro h0
    have h1 : ((JZ p b m) ^ 4).map (Int.castRingHom (𝓞 K)) = 0 :=
      ιOK_injective K (h0.trans (map_zero (ιOK K)).symm)
    have h2 : (JZ p b m) ^ 4 = 0 :=
      Polynomial.map_injective _ Int.cast_injective (h1.trans (Polynomial.map_zero _).symm)
    have h3 : JZ p b m = 0 := eq_zero_of_pow_eq_zero h2
    have h4 : eval 0 (JZ p b m) = 3 := by simp [JZ, TZ, (degD_pos hp m).ne']
    rw [h3, eval_zero] at h4; omega
  have hmul_J4_A : ∀ x : BSub p b m K,
      x.val * Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4) ∈ ASub hp b H K := by
    intro x
    refine ⟨(BSub p b m K).mul_mem x.property hJ4_memB, ?_⟩
    have heq : (⟨x.val * Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4),
        (BSub p b m K).mul_mem x.property hJ4_memB⟩ : BSub p b m K) =
        x * ⟨_, hJ4_memB⟩ := rfl
    rw [heq, (rhoB hp b m K).map_mul, hJ4_rho, mul_zero]
    exact CuspPred_zero hp b H K
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy0 : (y.val : ASub hp b H K).val ≠ 0 := by
      intro h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp y.property (Subtype.ext h0)
    exact isUnit_iff_ne_zero.mpr hy0
  · intro z
    obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors K[X]) z
    have hQne : Q.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q.property
    obtain ⟨c1, P', hc1, hP'⟩ := clear_den_poly_OK P
    obtain ⟨c2, Q', hc2, hQ'⟩ := clear_den_poly_OK Q.val
    set cP : (𝓞 K)[X] := C c2 * P'
    set cQ : (𝓞 K)[X] := C c1 * Q'
    have hnum_den : z * ιOK K cQ = ιOK K cP := by
      have h1 : algebraMap K[X] (RatFunc K) (C (c1 : K) * C (c2 : K)) * (z * algebraMap K[X] (RatFunc K) Q.val) =
          algebraMap K[X] (RatFunc K) (C (c1 : K) * C (c2 : K)) * algebraMap K[X] (RatFunc K) P := by
        rw [hPQ]
      have hL : algebraMap K[X] (RatFunc K) (C (c1 : K) * C (c2 : K)) *
          (z * algebraMap K[X] (RatFunc K) Q.val) = z * ιOK K cQ := by
        have hQmap : cQ.map (algebraMap (𝓞 K) K) = C (c1 : K) * (C (c2 : K) * Q.val) := by
          dsimp [cQ]; rw [Polynomial.map_mul, Polynomial.map_C, ← hQ']
        change _ = z * algebraMap K[X] (RatFunc K) (cQ.map (algebraMap (𝓞 K) K))
        rw [hQmap, map_mul, map_mul, map_mul]; ring
      have hR : algebraMap K[X] (RatFunc K) (C (c1 : K) * C (c2 : K)) *
          algebraMap K[X] (RatFunc K) P = ιOK K cP := by
        have hPmap : cP.map (algebraMap (𝓞 K) K) = C (c2 : K) * (C (c1 : K) * P) := by
          dsimp [cP]; rw [Polynomial.map_mul, Polynomial.map_C, ← hP']
        change _ = algebraMap K[X] (RatFunc K) (cP.map (algebraMap (𝓞 K) K))
        rw [hPmap, map_mul, map_mul, map_mul]; ring
      rw [← hL, ← hR]
      exact h1
    have hcQ_ne : ιOK K cQ ≠ 0 := by
      intro h0
      have h1 : cQ = 0 := ιOK_injective K (h0.trans (map_zero (ιOK K)).symm)
      have h2 := congrArg (Polynomial.map (algebraMap (𝓞 K) K)) h1
      rw [Polynomial.map_zero, Polynomial.map_mul, Polynomial.map_C, ← hQ'] at h2
      have hc1K : C (c1 : K) ≠ 0 := C_ne_zero.mpr (by
        intro hc; exact hc1 (Subtype.ext hc))
      have hc2K : C (c2 : K) ≠ 0 := C_ne_zero.mpr (by
        intro hc; exact hc2 (Subtype.ext hc))
      have h3 := (mul_eq_zero.mp h2).resolve_left hc1K
      exact hQne ((mul_eq_zero.mp h3).resolve_left hc2K)
    set numA : ASub hp b H K := ⟨ιOK K cP * Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4),
      hmul_J4_A ⟨ιOK K cP, ιOK_mem_BSub cP⟩⟩
    set denA : ASub hp b H K := ⟨ιOK K cQ * Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4),
      hmul_J4_A ⟨ιOK K cQ, ιOK_mem_BSub cQ⟩⟩
    have hden_nz : denA ∈ nonZeroDivisors (ASub hp b H K) := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hv : denA.val = 0 := congrArg Subtype.val h0
      exact mul_ne_zero hcQ_ne hJ4_ne hv
    refine ⟨⟨numA, ⟨denA, hden_nz⟩⟩, ?_⟩
    change z * (ιOK K cQ * Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4)) =
      ιOK K cP * Polynomial.aeval (RatFunc.X : RatFunc K) ((JZ p b m) ^ 4)
    rw [← mul_assoc, hnum_den]
  · intro x y h
    refine ⟨1, ?_⟩
    rw [Submonoid.coe_one, one_mul, one_mul]
    exact Subtype.ext h

lemma BSub_isFractionRing {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [NumberField K] :
    IsFractionRing (BSub p b m K) (RatFunc K) := by
  have _ : IsFractionRing (ASub hp b H K) (RatFunc K) := ASub_isFractionRing hp b H K
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy0 : (y.val : BSub p b m K).val ≠ 0 := by
      intro h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp y.property (Subtype.ext h0)
    exact isUnit_iff_ne_zero.mpr hy0
  · intro z
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (ASub hp b H K)) z
    set xB : BSub p b m K := ⟨x.val, ASub_le_BSub hp b H K x.property⟩
    set yB : BSub p b m K := ⟨y.val.val, ASub_le_BSub hp b H K y.val.property⟩
    have hyB : yB ∈ nonZeroDivisors (BSub p b m K) := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp y.property
        (Subtype.ext (congrArg (fun u : BSub p b m K => u.val) h0))
    exact ⟨⟨xB, ⟨yB, hyB⟩⟩, hxy⟩
  · intro x y h
    exact ⟨1, by rw [Submonoid.coe_one, one_mul, one_mul]; exact Subtype.ext h⟩

lemma isIntegral_of_finite_gen {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →+* T) (hf : f.comp (algebraMap R S) = algebraMap R T)
    (N : ℕ) (g : Fin N → S)
    (hspan : ∀ x : S, ∃ c : Fin N → R, x = ∑ k : Fin N, algebraMap R S (c k) * g k)
    (x : S) : IsIntegral R (f x) := by
  classical
  have _ : Module.Finite R S := by
    rw [Module.finite_def]
    refine ⟨Finset.univ.image g, eq_top_iff.mpr fun y _ => ?_⟩
    obtain ⟨c, hc⟩ := hspan y
    rw [hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ (c k)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  obtain ⟨P, hPm, hP0⟩ := IsIntegral.of_finite R x
  refine ⟨P, hPm, ?_⟩
  have h1 := congrArg f hP0
  rw [map_zero, Polynomial.hom_eval₂, hf] at h1
  exact h1

lemma subalgebra_integral_iff_mem {K : Type} [Field K]
    (A B : Subalgebra ℤ (RatFunc K)) (hAB : A ≤ B)
    [IsIntegrallyClosed B] [IsFractionRing B (RatFunc K)]
    (N : ℕ) (t : RatFunc K) (ht : t ∈ B)
    (hspan : ∀ x ∈ B, ∃ c : Fin N → A, x = ∑ k : Fin N, (c k).val * t ^ k.val)
    (z : RatFunc K) :
    IsIntegral A z ↔ z ∈ B := by
  let incl : A →+* B := (Subalgebra.inclusion hAB).toRingHom
  constructor
  · rintro ⟨P, hPm, hP0⟩
    have hzB : IsIntegral B z := by
      refine ⟨P.map incl, hPm.map incl, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hP0
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzB
    exact hy ▸ y.property
  · intro hzB
    set TB : B := ⟨t, ht⟩
    exact @isIntegral_of_finite_gen A B (RatFunc K) _ _ _ incl.toAlgebra _ B.val rfl
      N (fun k => TB ^ k.val) (fun x => by
        obtain ⟨c, hc⟩ := hspan x.val x.property
        refine ⟨c, Subtype.ext ?_⟩
        rw [hc]
        change _ = B.val (∑ k : Fin N, incl (c k) * TB ^ k.val)
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rfl) ⟨z, hzB⟩

lemma ASub_integral_iff_mem_BSub {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (K : Type) [Field K] [NumberField K]
    (z : RatFunc K) :
    IsIntegral (ASub hp b H K) z ↔ z ∈ BSub p b m K := by
  have _ : IsIntegrallyClosed (BSub p b m K) := BSub_isIntegrallyClosed hp b m K
  have _ : IsFractionRing (BSub p b m K) (RatFunc K) := BSub_isFractionRing hp b H K
  exact subalgebra_integral_iff_mem (ASub hp b H K) (BSub p b m K) (ASub_le_BSub hp b H K)
    (4 * degD p m) (Polynomial.aeval (RatFunc.X : RatFunc K) (TZ b))
    (aeval_int_mem_BSub (TZ b)) (BSub_span_over_ASub hp b H K) z

end

end QFP
