import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Ideals
import Conjectures.MathEncyclopedia.ExactRank28.Henselian
import Conjectures.MathEncyclopedia.ExactRank28.Filtration
import Conjectures.MathEncyclopedia.ExactRank28.Descent

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- EllipticCurves.SelmerGroup
section
abbrev rankIntegral (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (z : A) : Prop :=
  IsIntegral R z
section

open Polynomial IsDedekindDomain

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

section Norm

lemma norm_mk_C_sub_X (x : K) : Algebra.norm K (AdjoinRoot.mk W.f (C x - X)) = W.f.eval x := by
  have hd : (C x - X).natDegree = 1 := by compute_degree!
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hd, resultant_C_sub_X _ _ _ le_rfl]

lemma norm_mk_C_sub_X_add_fCofactor {x : K} (hx : W.f.eval x = 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (C x - X + W.fCofactor x))
      = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  have hq : (W.fCofactor x).natDegree = 2 := W.natDegree_fCofactor x
  have hqx : (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ :=
    W.eval_fCofactor_self x
  have hp : (C x - X + W.fCofactor x).natDegree = 2 := by
    simp only [fCofactor]
    compute_degree!
  have hpx : (C x - X + W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rw [eval_add, ← hqx]
    simp
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, hp, W.natDegree_f]
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx]
  rw [show (3 : ℕ) = (W.fCofactor x).natDegree + (X - C x).natDegree by
        rw [hq, natDegree_X_sub_C],
    resultant_mul_left _ _ _ 2 hp.le, hq, natDegree_X_sub_C]

  rw [show (X - C x) = (X - C x) ^ 1 by rw [pow_one],
    resultant_X_sub_C_pow_left _ _ _ _ hp.le, pow_one, hpx]

  have hres : (W.fCofactor x).resultant (C x - X) 2 2 = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    have h := resultant_add_right_deg (W.fCofactor x) (C x - X) 2 1 1 (by compute_degree!)
    simp only [show (1 : ℕ) + 1 = 2 from rfl, pow_one] at h
    rw [h, show (W.fCofactor x).coeff 2 = 1 by
        rw [← hq]; exact (W.monic_fCofactor x).coeff_natDegree,
      one_mul, resultant_C_sub_X _ _ _ hq.le, hqx]
  rw [show C x - X + W.fCofactor x = (C x - X) + W.fCofactor x * 1 by ring,
    resultant_add_mul_right (W.fCofactor x) (C x - X) 1 2 2 (by simp) hq.le, hres]
  ring

lemma mk_derivative_f (g : K[X]) : AdjoinRoot.mk g (derivative W.f) =
    3 * AdjoinRoot.root g ^ 2 + 2 * algebraMap K (AdjoinRoot g) W.a₂ * AdjoinRoot.root g
      + algebraMap K (AdjoinRoot g) W.a₄ := by
  rw [derivative_f]
  simp [AdjoinRoot.mk_C, map_ofNat, ← AdjoinRoot.algebraMap_eq]

lemma norm_mk_derivative_f (h3 : (3 : K) ≠ 0) :
    Algebra.norm K (AdjoinRoot.mk W.f (derivative W.f)) = -W.f.discr := by
  have h := Polynomial.resultant_deriv (f := W.f)
    (by rw [← natDegree_pos_iff_degree_pos, natDegree_f]; norm_num)
  rw [natDegree_f, W.monic_f.leadingCoeff, mul_one] at h
  norm_num at h
  rw [AdjoinRoot.norm_mk_eq_resultant W.monic_f, W.natDegree_derivative_f h3, natDegree_f, h]

end Norm

section TwoTorsion

variable {W} [DecidableEq K] [W.IsCharNeTwoNF] [W.IsElliptic]

lemma two_nsmul_some_eq_zero {x : K} (hx : W.f.eval x = 0) :
    (2 : ℕ) • (Point.some _ _ (W.nonsingular_of_eval_f_eq_zero hx) : W.Point) = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  refine ⟨rfl, ?_⟩
  rw [negY_of_isCharNeTwoNF, neg_zero]

lemma y_eq_zero_of_two_nsmul_eq_zero {x y : K} (h : W.Nonsingular x y)
    (h2 : (2 : ℕ) • (Point.some _ _ h : W.Point) = 0) :
    y = 0 := by
  have h20 : (2 : K) ≠ 0 := W.two_ne_zero
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h2
  have hy : 2 * y = 0 := by linear_combination h2.2.trans (negY_of_isCharNeTwoNF ..)
  rcases mul_eq_zero.mp hy with h' | h'
  · exact absurd h' h20
  · exact h'

theorem card_ker_nsmul_two :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker =
      Nat.card {x : K // W.f.eval x = 0} + 1 := by
  have hfin : Finite {x : K | W.f.eval x = 0} :=
    Set.Finite.to_subtype (Polynomial.finite_setOfPred_isRoot W.f_ne_zero)
  set pt : {x : K | W.f.eval x = 0} → W.Point :=
    fun x ↦ Point.some _ _ (W.nonsingular_of_eval_f_eq_zero x.2)
  have hinj : Function.Injective pt := by
    intro a b hab
    exact Subtype.ext ((Point.some.injEq _ _ _ _ _ _).mp hab).1

  have hset : ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point) =
      insert 0 (Set.range pt) := by
    ext P
    constructor
    · intro hP
      induction P with
      | zero => exact Set.mem_insert _ _
      | some x y h =>
        have hy := W.y_eq_zero_of_two_nsmul_eq_zero h hP
        subst hy
        have hx : W.f.eval x = 0 := by
          have := (W.equation_iff_eval_f_eq_sq x 0).mp h.1
          simpa using this
        exact Set.mem_insert_of_mem _ ⟨⟨x, hx⟩, rfl⟩
    · intro hP
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨x, rfl⟩
      · exact zero_mem _
      · exact W.two_nsmul_some_eq_zero x.2
  calc Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker
      = ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point).ncard :=
        Nat.card_coe_set_eq _
    _ = (insert 0 (Set.range pt)).ncard := by rw [hset]
    _ = (Set.range pt).ncard + 1 :=
        Set.ncard_insert_of_notMem (by intro ⟨x, hx⟩; exact Point.some_ne_zero _ hx)
    _ = Nat.card {x : K // W.f.eval x = 0} + 1 := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
        rfl

section Step5

noncomputable def normM : W.M →* Units.modPow K 2 :=
  Units.modPow.map (Algebra.norm K) 2

lemma normM_μX_eq_one {x y : K} (h : W.Equation x y) : W.normM (W.μX x) = 1 := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff]
    exact ⟨3 * x ^ 2 + 2 * W.a₂ * x + W.a₄, (W.norm_mk_C_sub_X_add_fCofactor hx).symm⟩
  · rw [μX_of_eval_f_ne_zero hx, normM, Units.modPow.map_unit, Units.modPow.unit_eq_one_iff]
    exact ⟨y, by rw [W.norm_mk_C_sub_X, (equation_iff_eval_f_eq_sq W x y).mp h]⟩

@[simp]
lemma normM_μ₀_eq_one (P : W.Point) : W.normM (W.μ₀ P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => exact normM_μX_eq_one h.1

lemma range_μ_le_ker_normM : (μ (W := W)).range ≤ (normM (W := W)).ker := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [MonoidHom.mem_ker, μ_apply]
  exact normM_μ₀_eq_one P

end Step5

end TwoTorsion

section BadPrimes

open WithZero in

def discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  {v | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆

def badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] : Set (HeightOneSpectrum R) :=
  W.discBadPrimes R ∪ {v | v.valuation K 2 ≠ 1}

open WithZero in

lemma finite_discBadPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.discBadPrimes R).Finite :=
  have h : {v : HeightOneSpectrum R | ¬ exp (-1 : ℤ) ≤ v.valuation K W.f.discr} ⊆
      {v | v.valuation K W.f.discr ≠ 1} := fun v hv he ↦
    hv ((le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans he.ge)
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.discr_f_ne_zero).subset h).union
    (HeightOneSpectrum.Support.finite R W.a₂)).union
      (HeightOneSpectrum.Support.finite R W.a₄)).union
        (HeightOneSpectrum.Support.finite R W.a₆)

lemma finite_badPrimes₂ (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes₂ R).Finite :=
  (W.finite_discBadPrimes R).union <|
    HeightOneSpectrum.finite_setOf_valuation_ne_one <| W.two_ne_zero

lemma normM_neg_one : W.normM (QuotientGroup.mk (-1 : W.Aˣ)) = QuotientGroup.mk (-1 : Kˣ) := by
  have hnorm : Algebra.norm K (-1 : W.A) = -1 := by
    rw [show (-1 : W.A) = algebraMap K W.A (-1) by simp, Algebra.norm_algebraMap, W.finrank_A]
    norm_num
  rw [normM, Units.modPow.map_mk]
  congr 1
  ext
  rw [Units.coe_map]
  simpa using hnorm

lemma normM_neg_one_ne_one (h : ¬ IsSquare (-1 : K)) :
    W.normM (QuotientGroup.mk (-1 : W.Aˣ)) ≠ 1 := by
  rw [W.normM_neg_one, Ne, Units.modPow.mk_eq_one_iff_isSquare]
  simpa using h

open WithZero in

lemma discBadPrimes_eq_empty (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] (ha₂ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₂ ≤ 1)
    (ha₄ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₄ ≤ 1)
    (ha₆ : ∀ v : HeightOneSpectrum R, v.valuation K W.a₆ ≤ 1)
    (hd : ∀ v : HeightOneSpectrum R, exp (-1 : ℤ) ≤ v.valuation K W.f.discr) :
    W.discBadPrimes R = ∅ := by
  rw [discBadPrimes, Set.eq_empty_iff_forall_notMem]
  rintro v (((hv | hv) | hv) | hv) <;>
    simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_ofPred_eq] at hv
  exacts [hv (hd v), absurd hv (not_lt.mpr (ha₂ v)), absurd hv (not_lt.mpr (ha₄ v)),
    absurd hv (not_lt.mpr (ha₆ v))]

lemma discBadPrimes_eq_empty_of_squarefree (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] [IsPrincipalIdealRing R]
    (ha₂ : W.a₂ ∈ (algebraMap R K).range) (ha₄ : W.a₄ ∈ (algebraMap R K).range)
    (ha₆ : W.a₆ ∈ (algebraMap R K).range) {δ : R} (hδ : algebraMap R K δ = W.f.discr)
    (hsq : Squarefree δ) :
    W.discBadPrimes R = ∅ := by
  obtain ⟨a₂, ha₂⟩ := ha₂
  obtain ⟨a₄, ha₄⟩ := ha₄
  obtain ⟨a₆, ha₆⟩ := ha₆
  refine W.discBadPrimes_eq_empty R (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [← ha₂]; exact v.valuation_le_one a₂
  · rw [← ha₄]; exact v.valuation_le_one a₄
  · rw [← ha₆]; exact v.valuation_le_one a₆
  · rw [← hδ]
    exact v.exp_neg_one_le_valuation_algebraMap (v.notMem_pow_two_of_squarefree hsq)

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

open WithZero in
lemma exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    exp (-1 : ℤ) ≤ v.valuation K W.f.discr :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl hne)))

lemma valuation_a₂_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_discBadPrimes (hv : v ∉ W.discBadPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma isIntegralAt_of_notMem_discBadPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.discBadPrimes R) :
    W.IsIntegralAt (v.valuation K) :=
  isIntegralAt_of_isCharNeTwoNF (W.valuation_a₂_le_one_of_notMem_discBadPrimes R hv)
    (W.valuation_a₄_le_one_of_notMem_discBadPrimes R hv)
    (W.valuation_a₆_le_one_of_notMem_discBadPrimes R hv)

lemma notMem_discBadPrimes_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v ∉ W.discBadPrimes R :=
  fun h ↦ hv (.inl h)

lemma valuation_two_eq_one_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inr hne)

lemma two_notMem_asIdeal_of_notMem_badPrimes₂ (hv : v ∉ W.badPrimes₂ R) :
    (2 : R) ∉ v.asIdeal := by
  have h := W.valuation_two_eq_one_of_notMem_badPrimes₂ R hv
  rw [← map_ofNat (algebraMap R K) 2] at h
  exact v.valuation_eq_one_iff_notMem.mp h

lemma discBadPrimes_subset_badPrimes₂ : W.discBadPrimes R ⊆ W.badPrimes₂ R :=
  Set.subset_union_left

open WithZero in

lemma badPrimes₂_subset_badPrimes [W.IsCharNeTwoNF] : W.badPrimes₂ R ⊆ W.badPrimes R := by
  refine fun v hv ↦ by_contra fun hb ↦ ?_
  rcases hv with (((hd | h) | h) | h) | h2
  · exact hd <| (le_of_le_of_eq (exp_le_exp.mpr (by lia)) exp_zero).trans
      (W.valuation_discr_eq_one_of_notMem_badPrimes R hb).ge
  · exact hb (.inl (.inl (.inr h)))
  · exact hb (.inl (.inr h))
  · exact hb (.inr h)
  · exact hb (.inl (.inl (.inl (.inl h2))))

end BadPrimes

section SelmerGroupA

variable [W.IsElliptic] [W.IsCharNeTwoNF] (R : Type*) [CommRing R] [IsDedekindDomain R]
  [Algebra R K] [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

lemma neg_one_mem_selmerGroupA : (QuotientGroup.mk (-1 : W.Aˣ) : W.M) ∈ W.selmerGroupA R S := by
  rw [mem_selmerGroupA_unit_iff]
  intro p w hw
  set u := Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom
    (-1 : W.Aˣ) with hu
  have hsq : u ^ 2 = 1 := by rw [hu, ← map_pow]; simp
  have h1 : w.valuationOfNeZero u = 1 := by
    have h := congrArg w.valuationOfNeZero hsq
    rw [map_pow, map_one] at h
    exact pow_eq_one_iff_left two_ne_zero |>.mp h
  rw [h1]
  simp

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ]

theorem card_selmerGroupA_le_prod [Fintype W.f.Factors] (hS : S.Finite) :
    Nat.card (W.selmerGroupA R S) ≤ ∏ p : W.f.Factors, Nat.card (W.selmerGroupFactor R S p) := by
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  rw [← Nat.card_pi]
  refine Nat.card_le_card_of_injective
    (fun m p ↦ ⟨AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m.1 p,
      (W.mem_selmerGroupA_iff R S m.1).mp m.2 p⟩) fun m m' h ↦ ?_
  refine Subtype.ext
    ((AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (funext fun p ↦ ?_))
  exact Subtype.ext_iff.mp (congrFun h p)

end SelmerGroupA

section BaseChange

variable {L₀ : Type*} [Field L₀] (σ : K →+* L₀)

lemma map_f : (W.map σ).toAffine.f = W.f.map σ := by
  simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, map_a₂, map_a₄, map_a₆]

instance [W.IsCharNeTwoNF] : (W.map σ).IsCharNeTwoNF where
  a₁ := by simp [map_a₁]
  a₃ := by simp [map_a₃]

lemma eval_map_f (x : K) : (W.map σ).toAffine.f.eval (σ x) = σ (W.f.eval x) := by
  rw [map_f, Polynomial.eval_map, Polynomial.eval₂_at_apply]

lemma map_fCofactor (x : K) :
    (W.fCofactor x).map σ = (W.map σ).toAffine.fCofactor (σ x) := by
  simp only [fCofactor, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, map_a₂, map_a₄, map_add, map_mul, map_pow]

variable (L : Type*) [Field L] [Algebra K L]

instance [W.IsCharNeTwoNF] : (W⁄L).IsCharNeTwoNF :=
  inferInstanceAs (W.map (algebraMap K L)).IsCharNeTwoNF

lemma eval_baseChange_f (x : K) :
    (W⁄L).toAffine.f.eval (algebraMap K L x) = algebraMap K L (W.f.eval x) :=
  W.eval_map_f (algebraMap K L) x

lemma baseChange_fCofactor (x : K) :
    (W.fCofactor x).map (algebraMap K L) = (W⁄L).toAffine.fCofactor (algebraMap K L x) :=
  W.map_fCofactor (algebraMap K L) x

lemma baseChange_f : (W⁄L).toAffine.f = W.f.map (algebraMap K L) :=
  W.map_f (algebraMap K L)

lemma baseChange_discr_f : (W⁄L).toAffine.f.discr = algebraMap K L W.f.discr := by
  change (W.map (algebraMap K L)).toAffine.f.discr = _
  rw [discr_f, discr_f]
  simp only [map_a₂, map_a₄, map_a₆, map_sub, map_add, map_mul, map_pow, map_ofNat]

lemma nonsingular_baseChange {x y : K} :
    (W⁄L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) ↔ W.Nonsingular x y :=
  W.map_nonsingular (algebraMap K L).injective x y

noncomputable def mapA : W.A →+* (W⁄L).toAffine.A :=
  AdjoinRoot.map (algebraMap K L) W.f (W⁄L).toAffine.f (W.baseChange_f L).dvd

@[simp]
lemma mapA_mk (p : K[X]) :
    W.mapA L (AdjoinRoot.mk W.f p) = AdjoinRoot.mk (W⁄L).toAffine.f (p.map (algebraMap K L)) :=
  AdjoinRoot.map_mk _ _ _

noncomputable def localRes : W.M →* Units.modPow (W⁄L).toAffine.A 2 :=
  Units.modPow.map (W.mapA L).toMonoidHom 2

@[simp]
lemma localRes_mk (u : W.Aˣ) :
    W.localRes L (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map (W.mapA L).toMonoidHom u) :=
  rfl

@[simp]
lemma localRes_unit {a : W.A} (ha : IsUnit a) :
    W.localRes L (ha.unit : W.M) =
      ((ha.map (W.mapA L).toMonoidHom).unit : Units.modPow (W⁄L).toAffine.A 2) := by
  rw [localRes, Units.modPow.map_unit]

lemma norm_mapA (a : W.A) :
    Algebra.norm L (W.mapA L a) = algebraMap K L (Algebra.norm K a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [mapA_mk, AdjoinRoot.norm_mk_eq_resultant (W⁄L).toAffine.monic_f,
    AdjoinRoot.norm_mk_eq_resultant W.monic_f, W.baseChange_f,
    natDegree_map_eq_of_injective (algebraMap K L).injective,
    natDegree_map_eq_of_injective (algebraMap K L).injective, resultant_map_map]

lemma normM_localRes (m : W.M) :
    normM (W := (W⁄L).toAffine) (W.localRes L m) =
      Units.modPow.map (algebraMap K L).toMonoidHom 2 (W.normM m) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ m
  simp only [QuotientGroup.mk'_apply, localRes_mk, normM, Units.modPow.map_mk]
  exact congrArg _ (Units.ext (by simpa using W.norm_mapA L u))

private lemma bijective_mapA_of_bijective_algebraMap (h : Function.Bijective (algebraMap K L)) :
    Function.Bijective (W.mapA L) :=
  (AdjoinRoot.mapRingEquiv (RingEquiv.ofBijective (algebraMap K L) h) W.f (W⁄L).toAffine.f
    (by rw [W.baseChange_f]; exact Associated.refl _)).bijective

lemma baseChange_self : (W⁄K).toAffine = W := by
  change W.map (algebraMap K K) = W
  rw [show algebraMap K K = RingHom.id K from Algebra.algebraMap_self]
  exact W.map_id

section PointMap

variable [DecidableEq K] [DecidableEq L]

def Point.congr {W₁ W₂ : Affine K} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

lemma Point.congr_zero {W₁ W₂ : Affine K} (h : W₁ = W₂) :
    Point.congr h (0 : W₁.Point) = 0 := by subst h; rfl

lemma Point.congr_some {W₁ W₂ : Affine K} (h : W₁ = W₂) {x y : K}
    (hp : W₁.Nonsingular x y) :
    Point.congr h (Point.some x y hp) = Point.some x y (h ▸ hp) := by subst h; rfl

noncomputable def pointMap : W.Point →+ (W⁄L).toAffine.Point :=
  (Point.map (W' := W) (Algebra.ofId K L)).comp
    (Point.congr (W.baseChange_self).symm).toAddMonoidHom

lemma pointMap_zero : W.pointMap L 0 = 0 := by
  simp [pointMap, Point.congr_zero]

lemma pointMap_some {x y : K} (h : W.Nonsingular x y) :
    W.pointMap L (Point.some x y h) =
      Point.some (W' := (W⁄L).toAffine) (algebraMap K L x) (algebraMap K L y)
        ((W.nonsingular_baseChange L).mpr h) := by
  rw [pointMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Point.congr_some,
    Point.map_some]
  rfl

lemma pointMap_injective : Function.Injective (W.pointMap L) := by
  rw [pointMap]
  exact (Point.map_injective _).comp (Point.congr _).injective

end PointMap

variable [W.IsElliptic] [W.IsCharNeTwoNF]

instance : (W⁄L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic

variable [DecidableEq L]

noncomputable def localCondition : Subgroup W.M :=
  ((μ (W := (W⁄L).toAffine)).range).comap (W.localRes L)

lemma mem_localCondition_iff {m : W.M} :
    m ∈ W.localCondition L ↔ W.localRes L m ∈ (μ (W := (W⁄L).toAffine)).range :=
  Subgroup.mem_comap

theorem card_range_μ_of_isAlgClosed [IsAlgClosed L] :
    Nat.card (μ (W := (W⁄L).toAffine)).range = 1 := by

  have hfac (p : (W⁄L).toAffine.f.Factors) :
      Subsingleton (Units.modPow (AdjoinRoot (p : L[X])) 2) :=
    Units.modPow.subsingleton_of_isAlgClosed_of_isIntegral L _ two_ne_zero

  have hsub : Subsingleton (Units.modPow (W⁄L).toAffine.A 2) :=
    (AdjoinRoot.modPowEquivPiFactors (W⁄L).toAffine.f_ne_zero
      (W⁄L).toAffine.squarefree_f 2).toEquiv.subsingleton
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

variable [DecidableEq K]

theorem localRes_μX (x : K) :
    W.localRes L (W.μX x) = μX (W := (W⁄L).toAffine) (algebraMap K L x) := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · have hxL : (W⁄L).toAffine.f.eval (algebraMap K L x) = 0 := by
      rw [W.eval_baseChange_f, hx, map_zero]
    rw [μX_of_eval_f_eq_zero hxL, μX_of_eval_f_eq_zero hx, localRes_unit]
    refine congrArg _ (Units.ext ?_)
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, mapA_mk, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, W.baseChange_fCofactor]
  · have hxL : (W⁄L).toAffine.f.eval (algebraMap K L x) ≠ 0 := by
      rw [W.eval_baseChange_f]
      exact fun h0 ↦ hx ((map_eq_zero _).mp h0)
    rw [μX_of_eval_f_ne_zero hxL, μX_of_eval_f_ne_zero hx, localRes_unit]
    refine congrArg _ (Units.ext ?_)
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, mapA_mk, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X]

theorem localRes_comp_μ :
    (W.localRes L).comp (μ (W := W)) =
      (μ (W := (W⁄L).toAffine)).comp (AddMonoidHom.toMultiplicative (W.pointMap L)) := by
  refine MonoidHom.ext fun P' ↦ ?_
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    μ_apply]
  cases P with
  | zero =>
      rw [show (Point.zero : W.Point) = 0 from rfl, μ₀_zero, map_one, W.pointMap_zero L,
        μ₀_zero (W := (W⁄L).toAffine)]
  | some x y hP =>
      rw [μ₀_some, W.pointMap_some L hP, μ₀_some (W := (W⁄L).toAffine), W.localRes_μX L x]

theorem range_μ_le_localCondition : (μ (W := W)).range ≤ W.localCondition L := by
  rw [localCondition, ← Subgroup.map_le_iff_le_comap, MonoidHom.map_range, localRes_comp_μ]
  rintro _ ⟨P, rfl⟩
  exact ⟨_, rfl⟩

private lemma range_μ_of_bijective_algebraMap (h : Function.Bijective (algebraMap K L)) :
    (μ (W := (W⁄L).toAffine)).range = Subgroup.map (W.localRes L) (μ (W := W)).range := by

  have hpm : Function.Surjective (W.pointMap L) := by
    rintro (_ | ⟨x, y, hP⟩)
    · exact ⟨0, W.pointMap_zero L⟩
    · obtain ⟨x', rfl⟩ := h.2 x
      obtain ⟨y', rfl⟩ := h.2 y
      exact ⟨Point.some x' y' ((W.nonsingular_baseChange L).mp hP), W.pointMap_some L _⟩
  have hsurj : Function.Surjective (AddMonoidHom.toMultiplicative (W.pointMap L)) :=
    fun P ↦ (hpm P.toAdd).imp fun _ hQ ↦ congrArg Multiplicative.ofAdd hQ
  rw [MonoidHom.map_range, localRes_comp_μ, ← MonoidHom.map_range,
    MonoidHom.range_eq_top.mpr hsurj, ← MonoidHom.range_eq_map]

theorem card_range_μ_of_bijective_algebraMap (h : Function.Bijective (algebraMap K L)) :
    Nat.card (μ (W := (W⁄L).toAffine)).range = Nat.card (μ (W := W)).range := by
  have hM := Units.modPow.bijective_map (φ := (W.mapA L).toMonoidHom)
    (W.bijective_mapA_of_bijective_algebraMap L h) 2
  rw [W.range_μ_of_bijective_algebraMap L h,
    Nat.card_congr (Subgroup.equivMapOfInjective (μ.range) (W.localRes L) hM.1).symm.toEquiv]

theorem card_ker_nsmul_two_baseChange (h : Function.Bijective (algebraMap K L)) :
    Nat.card (nsmulAddMonoidHom (α := (W⁄L).toAffine.Point) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [(W⁄L).toAffine.card_ker_nsmul_two, W.card_ker_nsmul_two]
  refine congrArg (· + 1) (Nat.card_congr (Equiv.ofBijective
    (fun x ↦ ⟨algebraMap K L x, by rw [W.eval_baseChange_f, x.2, map_zero]⟩) ⟨?_, ?_⟩)).symm
  · exact fun a b hab ↦ Subtype.ext (h.1 (Subtype.ext_iff.mp hab))
  · intro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := h.2 y
    exact ⟨⟨x, h.1 (by rw [← W.eval_baseChange_f, hy, map_zero])⟩, rfl⟩

end BaseChange

section RealPlace

variable (W' : Affine ℝ)


private lemma eval_projFactor_torsion (x : ℝ) {e : ℝ} (he : W'.f.eval e = 0) :
    (etaleEvalHom W'.f (AdjoinRoot.mk W'.f (C x - X + W'.fCofactor x))).1 ⟨e, he⟩ =
      x - e + (W'.fCofactor x).eval e := by
  rw [etaleEvalHom_mk_fst]
  simp

private lemma eval_projFactor_torsion_ne {x e : ℝ} (hx : W'.f.eval x = 0)
    (he : W'.f.eval e = 0) (hxe : e ≠ x) :
    (etaleEvalHom W'.f (AdjoinRoot.mk W'.f (C x - X + W'.fCofactor x))).1 ⟨e, he⟩ = x - e := by
  rw [eval_projFactor_torsion]
  have h0 := congrArg (Polynomial.eval e) (W'.fCofactor_mul_eq x)
  simp only [eval_mul, eval_sub, eval_X, eval_C, hx, he, sub_zero] at h0
  rw [(mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hxe), add_zero]

instance : Finite {x : ℝ // W'.f.eval x = 0} := (finite_setOfPred_isRoot W'.f_ne_zero).to_subtype
noncomputable instance : Fintype {x : ℝ // W'.f.eval x = 0} := Fintype.ofFinite _
instance : Finite W'.f.Factors := Polynomial.Factors.finite W'.f_ne_zero
noncomputable instance : Fintype W'.f.Factors := Fintype.ofFinite _
noncomputable instance : Fintype {p : W'.f.Factors // (p : ℝ[X]).natDegree = 2} :=
  Fintype.ofFinite _

private lemma exists_min_root (hpos : 0 < Nat.card {x : ℝ // W'.f.eval x = 0}) :
    ∃ e₀ : {x : ℝ // W'.f.eval x = 0}, ∀ e : {x : ℝ // W'.f.eval x = 0}, (e₀ : ℝ) ≤ e := by
  have : Nonempty {x : ℝ // W'.f.eval x = 0} := (Nat.card_pos_iff.mp hpos).1
  exact ⟨Finset.univ.min' Finset.univ_nonempty,
    fun e ↦ Subtype.coe_le_coe.mpr (Finset.min'_le _ e (Finset.mem_univ e))⟩

variable [W'.IsElliptic] [W'.IsCharNeTwoNF]

instance : Finite W'.M :=
  Finite.of_equiv _ (modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f).symm.toEquiv

private lemma card_roots_eq_one_or_three :
    Nat.card {x : ℝ // W'.f.eval x = 0} = 1 ∨ Nat.card {x : ℝ // W'.f.eval x = 0} = 3 := by
  have h := Polynomial.card_realRoots_add_card_deg2 W'.f_ne_zero W'.squarefree_f
  rw [W'.natDegree_f, ← Nat.card_eq_fintype_card] at h
  lia

private lemma unit_class_ne_one_of_evalRoot_neg {a : W'.A} (ha : IsUnit a) {e : ℝ}
    (he : W'.f.eval e = 0) (hlt : (etaleEvalHom W'.f a).1 ⟨e, he⟩ < 0) :
    (QuotientGroup.mk ha.unit : W'.M) ≠ 1 := fun hone ↦
  absurd ((mk_eq_one_iff_forall_eval_nonneg W'.f_ne_zero W'.squarefree_f ha).mp hone ⟨e, he⟩)
    (not_le.mpr hlt)

private lemma prod_modPowEtaleEquiv_μ_eq_one {t : W'.M} (ht : t ∈ (μ (W := W')).range) :
    (∏ e, modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f t e) = 1 := by
  rw [Polynomial.prod_modPowEtaleEquiv]
  exact (congrArg (Units.modPow.realEquivOfEven two_ne_zero even_two)
    (MonoidHom.mem_ker.mp (range_μ_le_ker_normM ht))).trans (map_one _)

private lemma modPowEtaleEquiv_μ₀_smallest_eq_one {e₀ : {x : ℝ // W'.f.eval x = 0}} (hmin : ∀ e : {x : ℝ // W'.f.eval x = 0}, (e₀ : ℝ) ≤ e)
    (hodd : Odd (Nat.card {x : ℝ // W'.f.eval x = 0})) (P : W'.Point) :
    modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f (W'.μ₀ P) e₀ = 1 := by
  set Φ := modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f with hΦ
  rcases P with _ | ⟨x, y, h⟩
  · change Φ (1 : W'.M) e₀ = 1; rw [map_one]; rfl
  have hprod : (∏ e, Φ (W'.μ₀ (.some x y h)) e) = 1 :=
    W'.prod_modPowEtaleEquiv_μ_eq_one ⟨.ofAdd (.some x y h), rfl⟩
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨e', he'⟩ := exists_eq_one_of_prod_eq_one_of_odd _ hodd hprod
  rw [μ₀_some, hΦ] at he' ⊢
  rcases eq_or_ne (W'.f.eval x) 0 with hx0 | hx0
  · rw [μX_of_eval_f_eq_zero hx0, modPowEtaleEquiv_mk_apply] at he' ⊢
    rcases eq_or_ne (e₀ : ℝ) x with he0 | he0
    · rcases eq_or_ne (e' : ℝ) x with he'x | he'x
      · rwa [show e₀ = e' from Subtype.ext (he0.trans he'x.symm)]
      · rw [W'.eval_projFactor_torsion_ne hx0 e'.2 he'x] at he'
        exact absurd (le_antisymm (by linarith) (he0 ▸ hmin e')) he'x
    · rw [W'.eval_projFactor_torsion_ne hx0 e₀.2 he0]
      linarith [hmin ⟨x, hx0⟩]
  · rw [μX_of_eval_f_ne_zero hx0, modPowEtaleEquiv_mk_C_sub_X_apply] at he' ⊢
    exact (hmin e').trans he'

private lemma mem_kernels_of_mem_range {e₀ : {x : ℝ // W'.f.eval x = 0}} (hmin : ∀ e : {x : ℝ // W'.f.eval x = 0}, (e₀ : ℝ) ≤ e)
    (hodd : Odd (Nat.card {x : ℝ // W'.f.eval x = 0})) {t : W'.M} (ht : t ∈ (μ (W := W')).range) :
    (∏ e, modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f t e) = 1 ∧
      modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f t e₀ = 1 := by
  refine ⟨W'.prod_modPowEtaleEquiv_μ_eq_one ht, ?_⟩
  obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp ht
  exact W'.modPowEtaleEquiv_μ₀_smallest_eq_one hmin hodd g.toAdd

private lemma card_range_μ_le_card_patterns {e₀ : {x : ℝ // W'.f.eval x = 0}} (hmin : ∀ e : {x : ℝ // W'.f.eval x = 0}, (e₀ : ℝ) ≤ e)
    (hodd : Odd (Nat.card {x : ℝ // W'.f.eval x = 0})) :
    Nat.card (μ (W := W')).range ≤
      Nat.card {s : {x : ℝ // W'.f.eval x = 0} → Multiplicative (ZMod 2) // (∏ e, s e) = 1 ∧ s e₀ = 1} := by
  set Φ := modPowEtaleEquiv W'.f_ne_zero W'.squarefree_f
  set S : Subgroup ({x : ℝ // W'.f.eval x = 0} → Multiplicative (ZMod 2)) :=
    (μ (W := W')).range.map (Φ : W'.M →* _) with hS
  set T : Set ({x : ℝ // W'.f.eval x = 0} → Multiplicative (ZMod 2)) :=
    {s | (∏ e, s e) = 1 ∧ s e₀ = 1}
  have hcard : Nat.card (μ (W := W')).range = Nat.card S :=
    Nat.card_congr ((μ (W := W')).range.equivMapOfInjective _ Φ.injective).toEquiv
  have hST : (S : Set _) ⊆ T := by
    intro s hs
    rw [SetLike.mem_coe, hS, Subgroup.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact W'.mem_kernels_of_mem_range hmin hodd ht
  rw [hcard]
  exact Nat.card_le_card_of_injective (Set.inclusion hST) (Set.inclusion_injective hST)

private lemma two_le_card_range_μ (hc : Nat.card {x : ℝ // W'.f.eval x = 0} = 3) :
    2 ≤ Nat.card (μ (W := W')).range := by
  obtain ⟨e₀, hmin⟩ := W'.exists_min_root (by rw [hc]; norm_num)
  obtain ⟨e, hne⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card, hc]; norm_num) e₀
  have hmem : W'.μX (e₀ : ℝ) ∈ (μ (W := W')).range :=
    MonoidHom.mem_range.mpr ⟨.ofAdd (.some _ 0 (W'.nonsingular_of_eval_f_eq_zero e₀.2)), rfl⟩
  have hne1 : W'.μX (e₀ : ℝ) ≠ 1 := by
    rw [μX_of_eval_f_eq_zero e₀.2]
    refine W'.unit_class_ne_one_of_evalRoot_neg _ e.2 ?_
    rw [W'.eval_projFactor_torsion_ne e₀.2 e.2 (fun heq ↦ hne (Subtype.ext heq))]
    have h1 : (e₀ : ℝ) ≤ e := hmin e
    have h2 : (e₀ : ℝ) ≠ e := fun heq ↦ hne (Subtype.ext heq.symm)
    linarith [lt_of_le_of_ne h1 h2]
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨_, hmem⟩, 1, fun heq ↦ hne1 (congrArg Subtype.val heq)⟩

theorem two_mul_card_range_μ_real :
    2 * Nat.card (μ (W := W')).range =
      Nat.card (nsmulAddMonoidHom (α := W'.Point) 2).ker := by
  rw [W'.card_ker_nsmul_two]
  have hdich := W'.card_roots_eq_one_or_three
  obtain ⟨e₀, hmin⟩ := W'.exists_min_root (by rcases hdich with h | h <;> rw [h] <;> norm_num)
  have hodd : Odd (Nat.card {x : ℝ // W'.f.eval x = 0}) := by
    rcases hdich with h | h <;> rw [h] <;> norm_num
  have hup := W'.card_range_μ_le_card_patterns hmin hodd
  rcases hdich with h | h
  · have him : Nat.card (μ (W := W')).range = 1 := le_antisymm
      (hup.trans_eq (card_prodEvalKer_one (by rw [← Nat.card_eq_fintype_card]; exact h) e₀))
      Nat.card_pos
    rw [h, him]
  · have him : Nat.card (μ (W := W')).range = 2 := le_antisymm
      (hup.trans_eq (card_prodEvalKer_three (by rw [← Nat.card_eq_fintype_card]; exact h) e₀))
      (W'.two_le_card_range_μ h)
    rw [h, him]

end RealPlace

section SelmerGroup

variable [DecidableEq K] [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} (Loc : ι → Type*) [(i : ι) → Field (Loc i)] [(i : ι) → Algebra K (Loc i)]

open scoped Classical in

noncomputable def selmerGroup₂ : Subgroup W.M :=
  (normM (W := W)).ker ⊓ (⨅ v : HeightOneSpectrum R, W.localCondition (v.adicCompletion K))
    ⊓ ⨅ i, W.localCondition (Loc i)

open scoped Classical in
lemma mem_selmerGroup₂_iff {m : W.M} :
    m ∈ W.selmerGroup₂ R Loc ↔ W.normM m = 1 ∧
      (∀ v : HeightOneSpectrum R, m ∈ W.localCondition (v.adicCompletion K)) ∧
      ∀ i, m ∈ W.localCondition (Loc i) := by
  simp [selmerGroup₂, Subgroup.mem_iInf, and_assoc, MonoidHom.mem_ker]

theorem range_μ_le_selmerGroup₂ : (μ (W := W)).range ≤ W.selmerGroup₂ R Loc := by
  classical
  exact le_inf (le_inf range_μ_le_ker_normM <| le_iInf fun _ ↦ W.range_μ_le_localCondition _) <|
    le_iInf fun _ ↦ W.range_μ_le_localCondition _

theorem card_range_μ [IsAddFG W.Point] :
    Nat.card (μ (W := W)).range =
      2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (μ (W := W))).toEquiv, ker_μ_eq,
    ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup,
    AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero]

theorem pow_rank_le_card_of_range_μ_le [IsAddFG W.Point] {S : Subgroup W.M} [Finite S]
    (h : (μ (W := W)).range ≤ S) :
    2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤
      Nat.card S := by
  rw [← W.card_range_μ]
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

end SelmerGroup

section WithZeroArith

open WithZero

private lemma eq_exp_neg_one_or_eq_one {t : ℤᵐ⁰} (h1 : exp (-1) ≤ t) (h2 : t ≤ 1) :
    t = exp (-1) ∨ t = 1 := by
  have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at h1
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_zero] at h2
  rw [exp_le_exp] at h1 h2
  simp only [exp_inj, exp_eq_one]
  lia

private lemma exp_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    exp (∑ q ∈ s, g q) = ∏ q ∈ s, exp (g q) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, exp_add, ih]

private lemma sum_mul_log_eq {ι : Type*} [Fintype ι] {t : ι → ℤᵐ⁰} (ht : ∀ q, t q ≠ 0)
    (e : ι → ℕ) {c : ℤᵐ⁰} (hprod : ∏ q, t q ^ e q = c) :
    ∑ q, (e q : ℤ) * log (t q) = log c := by
  have h : ∏ q, t q ^ e q = exp (∑ q, (e q : ℤ) * log (t q)) := by
    rw [exp_sum]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [show ((e q : ℤ) * log (t q)) = e q • log (t q) by rw [nsmul_eq_mul], exp_nsmul,
      exp_log (ht q)]
  rw [← hprod, h, log_exp]

private lemma exists_unique_neg_one_of_sum {ι : Type*} [Fintype ι] {e : ι → ℕ} {l : ι → ℤ}
    (hl : ∀ q, l q ≤ 0) (he : ∀ q, 1 ≤ e q) (hsum : ∑ q, (e q : ℤ) * l q = -1) :
    ∃ q₀, e q₀ = 1 ∧ l q₀ = -1 ∧ ∀ q ≠ q₀, l q = 0 := by
  classical

  obtain ⟨q₀, hq₀⟩ : ∃ q₀, l q₀ < 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero fun q _ ↦ by rw [le_antisymm (hl q) (h q), mul_zero]] at hsum
    lia
  have hrest : ∑ q ∈ Finset.univ.erase q₀, (e q : ℤ) * l q ≤ 0 :=
    Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hl q)
  have hsplit : (e q₀ : ℤ) * l q₀ + ∑ q ∈ Finset.univ.erase q₀, (e q : ℤ) * l q = -1 := by
    rw [Finset.add_sum_erase _ (fun q ↦ (e q : ℤ) * l q) (Finset.mem_univ q₀)]
    exact hsum
  have he₀ : 1 ≤ (e q₀ : ℤ) := by exact_mod_cast he q₀

  have hkey : (e q₀ : ℤ) * l q₀ = -1 := by
    lia [mul_le_mul_of_nonpos_right he₀ hq₀.le]
  have he₁ : (e q₀ : ℤ) = 1 := by
    by_contra! hne
    lia [mul_le_mul_of_nonpos_right (show (2 : ℤ) ≤ e q₀ by lia) hq₀.le]
  refine ⟨q₀, by exact_mod_cast he₁, by lia, fun q hq ↦ ?_⟩

  have hsum0 : ∑ q ∈ Finset.univ.erase q₀, (e q : ℤ) * l q = 0 := by lia
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos
    fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hl q)).mp hsum0
    q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
  have he' : (e q : ℤ) ≠ 0 := by have := he q; lia
  exact (mul_eq_zero.mp hzero).resolve_left he'

private lemma even_log_of_prod_eq_sq {ι : Type*} [Fintype ι] {t : ι → ℤᵐ⁰} {e : ι → ℕ}
    {s : ℤᵐ⁰} (ht : ∀ q, t q ≠ 0) {q₀ : ι} (he : e q₀ = 1)
    (hev : ∀ q ≠ q₀, (2 : ℤ) ∣ log (t q)) (hprod : ∏ q, t q ^ e q = s ^ 2) :
    (2 : ℤ) ∣ log (t q₀) := by
  classical
  have hsum := sum_mul_log_eq ht e hprod
  rw [log_pow, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  rw [← Finset.add_sum_erase _ (fun q ↦ (e q : ℤ) * log (t q)) (Finset.mem_univ q₀), he]
    at hsum
  have hdvd : (2 : ℤ) ∣ ∑ q ∈ Finset.univ.erase q₀, (e q : ℤ) * log (t q) :=
    Finset.dvd_sum fun q hq ↦ ((hev q (Finset.mem_erase.mp hq).1).mul_left _)
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨log s - c, by push_cast at hsum ⊢; lia⟩

end WithZeroArith

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] (W : Affine F)


section Semilocal

open AdjoinRoot IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 F))

private instance instIsScalarTowerRingOfIntegersFactor (p : W.f.Factors) :
    @IsScalarTower (𝓞 F) (W.ringOfIntegersFactor (𝓞 F) p) ((AdjoinRoot (p : F[X])))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  .of_algebraMap_eq' rfl

private lemma isIntegral_mapOfDvd {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v)))
    (x : W.ringOfIntegersFactor (𝓞 F) p) :
    rankIntegral (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq (x : (AdjoinRoot (p : F[X])))) := by
  obtain ⟨P, hPm, hPe⟩ := x.2
  refine ⟨P.map (algebraMap (𝓞 F) (HeightOneSpectrum.adicCompletionIntegers F v)), hPm.map _, ?_⟩
  have h2 := congrArg (AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq) hPe
  rw [map_zero, Polynomial.hom_eval₂] at h2
  rw [Polynomial.eval₂_map]
  exact (congrArg (fun φ ↦ Polynomial.eval₂ φ
    (AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq (x : (AdjoinRoot (p : F[X])))) P)
    (map_comp_algebraMap v hq)).symm.trans h2

private noncomputable def integerMapOfDvd {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v))) :
    W.ringOfIntegersFactor (𝓞 F) p →+* (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q :=
  ((AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq).comp
    (algebraMap (W.ringOfIntegersFactor (𝓞 F) p) ((AdjoinRoot (p : F[X]))))).codRestrict
      (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))).toSubring
      fun x ↦ W.isIntegral_mapOfDvd v hq x

private lemma algebraMap_comp_integerMapOfDvd {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v))) :
    (algebraMap ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))).comp
        (W.integerMapOfDvd v hq) =
      (AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq).comp
        (algebraMap (W.ringOfIntegersFactor (𝓞 F) p) ((AdjoinRoot (p : F[X])))) :=
  RingHom.ext fun _ ↦ rfl

private lemma integerMapOfDvd_comp_algebraMap {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v))) :
    (W.integerMapOfDvd v hq).comp (algebraMap (𝓞 F) (W.ringOfIntegersFactor (𝓞 F) p)) =
      (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)).comp
        (algebraMap (𝓞 F) (HeightOneSpectrum.adicCompletionIntegers F v)) := by
  ext c
  exact RingHom.congr_fun (map_comp_algebraMap v hq) c

private lemma comap_comap_integerMapOfDvd {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v)))
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) :
    (w.asIdeal.comap (W.integerMapOfDvd v hq)).comap
      (algebraMap (𝓞 F) (W.ringOfIntegersFactor (𝓞 F) p)) = v.asIdeal := by
  rw [Ideal.comap_comap, integerMapOfDvd_comp_algebraMap W v hq, ← Ideal.comap_comap]
  have h1 : w.asIdeal.comap (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) =
      IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers F v) :=
    IsLocalRing.eq_maximalIdeal (w.under (HeightOneSpectrum.adicCompletionIntegers F v)).isMaximal
  rw [h1, HeightOneSpectrum.comap_maximalIdeal_adicCompletionIntegers]

private lemma comap_integerMapOfDvd_ne_bot {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v)))
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) :
    w.asIdeal.comap (W.integerMapOfDvd v hq) ≠ ⊥ := by
  refine Ideal.comap_ne_bot_of_comap_comap_ne_bot (FaithfulSMul.algebraMap_injective (𝓞 F)
    (W.ringOfIntegersFactor (𝓞 F) p)) ?_
  rw [W.comap_comap_integerMapOfDvd v hq w]
  exact v.ne_bot

private lemma under_comapOfNeBot_integerMapOfDvd {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v)))
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) :
    (HeightOneSpectrum.comapOfNeBot (W.integerMapOfDvd v hq) w
      (W.comap_integerMapOfDvd_ne_bot v hq w)).under (𝓞 F) = v :=
  HeightOneSpectrum.ext (W.comap_comap_integerMapOfDvd v hq w)

variable [W.IsElliptic] [W.IsCharNeTwoNF]

noncomputable local instance algebraAdicCompletionFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    Algebra (HeightOneSpectrum.adicCompletion F v) (w.adicCompletion ((AdjoinRoot (p : F[X])))) :=
  (adicCompletionExtension F ((AdjoinRoot (p : F[X]))) v w).toAlgebra



private lemma algebraMap_adicCompletion_comp (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (algebraMap (HeightOneSpectrum.adicCompletion F v) (w.adicCompletion ((AdjoinRoot (p : F[X]))))).comp (algebraMap F (HeightOneSpectrum.adicCompletion F v)) =
      (algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X]))))).comp (algebraMap F ((AdjoinRoot (p : F[X])))) := by
  refine RingHom.ext fun c ↦ ?_
  exact adicCompletionExtension_coe F ((AdjoinRoot (p : F[X]))) v w c

private lemma aeval_root_adicCompletion (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (g : F[X]) :
    Polynomial.aeval (algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X])))) (root (p : F[X])))
        (g.map (algebraMap F (HeightOneSpectrum.adicCompletion F v))) =
      algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X])))) (AdjoinRoot.mk (p : F[X]) g) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← aeval_eq, Polynomial.aeval_def,
    Polynomial.hom_eval₂]
  exact congrArg (fun φ ↦ Polynomial.eval₂ φ
    (algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X])))) (root (p : F[X]))) g)
    (W.algebraMap_adicCompletion_comp v p w)

private lemma isIntegral_root_adicCompletion (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    rankIntegral (HeightOneSpectrum.adicCompletion F v)
      (algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X])))) (root (p : F[X]))) := by
  refine ⟨(p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v)), p.monic.map _, ?_⟩
  rw [← Polynomial.aeval_def, W.aeval_root_adicCompletion v p w, AdjoinRoot.mk_self, map_zero]

private noncomputable def localFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors :=
  ⟨minpoly (HeightOneSpectrum.adicCompletion F v) (algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X])))) (root (p : F[X]))),
    minpoly.monic (W.isIntegral_root_adicCompletion v p w),
    minpoly.irreducible (W.isIntegral_root_adicCompletion v p w), by
      rw [baseChange_f]
      refine minpoly.dvd _ _ ?_
      rw [W.aeval_root_adicCompletion v p w, AdjoinRoot.mk_eq_zero.mpr p.dvd, map_zero]⟩

private lemma coe_localFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (W.localFactor v p w : (HeightOneSpectrum.adicCompletion F v)[X]) =
      minpoly (HeightOneSpectrum.adicCompletion F v) (algebraMap ((AdjoinRoot (p : F[X])))
        (w.adicCompletion ((AdjoinRoot (p : F[X])))) (root (p : F[X]))) :=
  rfl

private noncomputable def localFactorEmb (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    AdjoinRoot (W.localFactor v p w : (HeightOneSpectrum.adicCompletion F v)[X]) →+*
      w.adicCompletion ((AdjoinRoot (p : F[X]))) :=
  AdjoinRoot.lift (algebraMap (HeightOneSpectrum.adicCompletion F v) (w.adicCompletion ((AdjoinRoot (p : F[X])))))
    (algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X])))) (root (p : F[X]))) (by
      rw [W.coe_localFactor v p w]
      exact minpoly.aeval _ _)

private lemma localFactorEmb_of (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (c : (HeightOneSpectrum.adicCompletion F v)) :
    W.localFactorEmb v p w (AdjoinRoot.of _ c) =
      algebraMap (HeightOneSpectrum.adicCompletion F v) (w.adicCompletion ((AdjoinRoot (p : F[X])))) c :=
  AdjoinRoot.lift_of _

private lemma localFactorEmb_comp_algebraMap (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (W.localFactorEmb v p w).comp
        (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (W.localFactor v p w : (HeightOneSpectrum.adicCompletion F v)[X]))) =
      (algebraMap (w.adicCompletionIntegers ((AdjoinRoot (p : F[X])))) (w.adicCompletion ((AdjoinRoot (p : F[X]))))).comp
        (adicCompletionIntegersExtension F ((AdjoinRoot (p : F[X]))) v w) := by
  ext c
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)
      (AdjoinRoot (W.localFactor v p w : (HeightOneSpectrum.adicCompletion F v)[X])),
    AdjoinRoot.algebraMap_eq, W.localFactorEmb_of v p w]
  rfl

private lemma localFactorEmb_mem_adicCompletionIntegers (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (x : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) (W.localFactor v p w)) :
    W.localFactorEmb v p w (x : AdjoinRoot (W.localFactor v p w : (HeightOneSpectrum.adicCompletion F v)[X])) ∈
      w.adicCompletionIntegers ((AdjoinRoot (p : F[X]))) := by
  obtain ⟨P, hPm, hPe⟩ := x.2
  have h2 := congrArg (W.localFactorEmb v p w) hPe
  rw [map_zero, Polynomial.hom_eval₂, W.localFactorEmb_comp_algebraMap v p w] at h2
  have hint2 : rankIntegral (w.adicCompletionIntegers ((AdjoinRoot (p : F[X]))))
      (W.localFactorEmb v p w (x : AdjoinRoot (W.localFactor v p w : (HeightOneSpectrum.adicCompletion F v)[X]))) := by
    refine ⟨P.map (adicCompletionIntegersExtension F ((AdjoinRoot (p : F[X]))) v w), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint2
  rw [← hy]
  exact y.2

private noncomputable def localFactorIntegerEmb (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) (W.localFactor v p w) →+*
      w.adicCompletionIntegers ((AdjoinRoot (p : F[X]))) :=
  ((W.localFactorEmb v p w).comp (algebraMap _ _)).codRestrict
    (w.adicCompletionIntegers ((AdjoinRoot (p : F[X])))).toSubring
    fun x ↦ W.localFactorEmb_mem_adicCompletionIntegers v p w x

private lemma algebraMap_comp_localFactorIntegerEmb (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (algebraMap (w.adicCompletionIntegers ((AdjoinRoot (p : F[X]))))
        (w.adicCompletion ((AdjoinRoot (p : F[X]))))).comp (W.localFactorIntegerEmb v p w) =
      (W.localFactorEmb v p w).comp (algebraMap _ _) :=
  RingHom.ext fun _ ↦ rfl

private lemma comap_localFactorIntegerEmb_ne_bot (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal] :
    (IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers ((AdjoinRoot (p : F[X]))))).asIdeal.comap
      (W.localFactorIntegerEmb v p w) ≠ ⊥ := by
  refine Ideal.comap_ne_bot_of_comap_comap_ne_bot (FaithfulSMul.algebraMap_injective (HeightOneSpectrum.adicCompletionIntegers F v)
    ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) (W.localFactor v p w))) ?_
  have hsq0 : (W.localFactorIntegerEmb v p w).comp
      (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) (W.localFactor v p w))) =
      adicCompletionIntegersExtension F ((AdjoinRoot (p : F[X]))) v w := by
    ext c : 2
    exact RingHom.congr_fun (W.localFactorEmb_comp_algebraMap v p w) c
  rw [Ideal.comap_comap, hsq0, IsDiscreteValuationRing.asIdeal_maximalIdeal,
    comap_maximalIdeal_adicCompletionIntegersExtension]
  exact IsDiscreteValuationRing.not_a_field _

private lemma localFactorEmb_projFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (a : W.A) :
    W.localFactorEmb v p w (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f
        (W.localFactor v p w) (W.mapA (HeightOneSpectrum.adicCompletion F v) a)) =
      algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X]))))
        (projFactor W.f_ne_zero W.squarefree_f p a) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [mapA_mk, projFactor_mk, projFactor_mk, localFactorEmb, AdjoinRoot.lift_mk]
  exact W.aeval_root_adicCompletion v p w g

private lemma localRes_mem_selmerGroupA_iff (S : Set (HeightOneSpectrum (HeightOneSpectrum.adicCompletionIntegers F v))) (a : W.Aˣ) :
    W.localRes (HeightOneSpectrum.adicCompletion F v) (QuotientGroup.mk a) ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) S ↔
    ∀ (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
      (w' : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)),
      w' ∉ HeightOneSpectrum.primesAbove (HeightOneSpectrum.adicCompletionIntegers F v) ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q) S →
      (2 : ℤ) ∣ Multiplicative.toAdd (w'.valuationOfNeZero
        (Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q).toMonoidHom
          (Units.map (W.mapA (HeightOneSpectrum.adicCompletion F v)).toMonoidHom a))) := by
  rw [localRes_mk]
  exact (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).mem_selmerGroupA_unit_iff (HeightOneSpectrum.adicCompletionIntegers F v) S _

private lemma dvd_toAdd_valuationOfNeZero_of_localFactor (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)) [w.asIdeal.LiesOver v.asIdeal]
    (a : W.Aˣ)
    (h : (2 : ℤ) ∣ Multiplicative.toAdd ((HeightOneSpectrum.comapOfNeBot
        (W.localFactorIntegerEmb v p w) (IsDiscreteValuationRing.maximalIdeal _)
        (W.comap_localFactorIntegerEmb_ne_bot v p w)).valuationOfNeZero
      (Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f
        (W.localFactor v p w)).toMonoidHom
        (Units.map (W.mapA (HeightOneSpectrum.adicCompletion F v)).toMonoidHom a)))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero
      (Units.map (projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a)) := by
  have hkey := HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map
    (W.localFactorEmb v p w) (W.localFactorIntegerEmb v p w)
    (W.algebraMap_comp_localFactorIntegerEmb v p w)
    (IsDiscreteValuationRing.maximalIdeal _)
    (W.comap_localFactorIntegerEmb_ne_bot v p w) _ h
  have hunits : Units.map (W.localFactorEmb v p w : _ →* _)
      (Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f
        (W.localFactor v p w)).toMonoidHom
        (Units.map (W.mapA (HeightOneSpectrum.adicCompletion F v)).toMonoidHom a)) =
      Units.map (algebraMap ((AdjoinRoot (p : F[X]))) (w.adicCompletion ((AdjoinRoot (p : F[X]))))).toMonoidHom
        (Units.map (projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a) :=
    Units.ext (W.localFactorEmb_projFactor v p w (a : W.A))
  rw [hunits,
    HeightOneSpectrum.valuationOfNeZero_maximalIdeal_adicCompletionIntegers] at hkey
  exact hkey

private lemma map_projFactor {p : W.f.Factors} {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (hq : (q : (HeightOneSpectrum.adicCompletion F v)[X]) ∣ (p : F[X]).map (algebraMap F (HeightOneSpectrum.adicCompletion F v))) (a : W.A) :
    AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq (projFactor W.f_ne_zero W.squarefree_f p a) =
      projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (W.mapA (HeightOneSpectrum.adicCompletion F v) a) := by
  obtain ⟨g, rfl⟩ := mk_surjective a
  rw [projFactor_mk, AdjoinRoot.map_mk, mapA_mk, projFactor_mk]

end Semilocal

private lemma one_le_inertiaDeg (v : HeightOneSpectrum (𝓞 F)) (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) :
    1 ≤ w.asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) := by
  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have := w.isPrime
  exact Ideal.inertiaDeg_pos w.asIdeal (HeightOneSpectrum.adicCompletionIntegers F v)

private lemma isIntegralAt_adicCompletion (v : HeightOneSpectrum (𝓞 F))
    (hW : W.IsIntegralAt (v.valuation F)) (P : HeightOneSpectrum (HeightOneSpectrum.adicCompletionIntegers F v)) :
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).IsIntegralAt (P.valuation (HeightOneSpectrum.adicCompletion F v)) :=
  have key (z : F) : P.valuation (HeightOneSpectrum.adicCompletion F v) (algebraMap F (HeightOneSpectrum.adicCompletion F v) z) = v.valuation F z :=
    v.valuation_adicCompletion_algebraMap P z
  ⟨(key W.a₁).trans_le hW.a₁, (key W.a₂).trans_le hW.a₂, (key W.a₃).trans_le hW.a₃,
    (key W.a₄).trans_le hW.a₄, (key W.a₆).trans_le hW.a₆⟩

variable [W.IsElliptic] [W.IsCharNeTwoNF]

theorem range_μ_le_selmerGroupA_empty {v : HeightOneSpectrum (𝓞 F)} [DecidableEq (HeightOneSpectrum.adicCompletion F v)]
    (hW : W.IsIntegralAt (v.valuation F)) (hd : v.valuation F W.f.discr = 1) :
    (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ≤ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ := by
  refine (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).range_μ_le_selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ (fun P _ ↦ W.isIntegralAt_adicCompletion v hW P)
    fun P _ ↦ ?_
  rw [W.baseChange_discr_f (HeightOneSpectrum.adicCompletion F v), v.valuation_adicCompletion_algebraMap P]; exact hd

section OddPlace

open AdjoinRoot IsDedekindDomain.HeightOneSpectrum WithZero

variable (v : HeightOneSpectrum (𝓞 F))

noncomputable local instance instFintypeFactorsBaseChange : Fintype (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors :=
  have : Finite (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors := Polynomial.Factors.finite (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero
  Fintype.ofFinite _



private noncomputable def factorPrime (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
    HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q) := by
  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) :=
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).isDedekindDomain_ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q
  exact IsDiscreteValuationRing.maximalIdeal _

private lemma eq_factorPrime {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors}
    (w w' : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) : w = w' := by
  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) :=
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).isDedekindDomain_ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q
  rw [w.eq_maximalIdeal, w'.eq_maximalIdeal]

private lemma valued_norm_projFactor (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q))
    {z : AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])} (hz : z ≠ 0) :
    Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) z) =
      w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) z ^ w.asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) := by
  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) :=
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).isDedekindDomain_ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q
  have hFrac : IsFractionRing (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])))
      (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    isFractionRing_ringOfIntegersFactor (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))) (HeightOneSpectrum.adicCompletionIntegers F v) q
  exact valued_norm_eq_pow_inertiaDeg (K := F) v (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) w hz

private lemma mk_derivative_ne_zero (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
    AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f) ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero]
  intro hdvd
  obtain ⟨a, b, hab⟩ := separable_f (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))
  exact q.prime.not_isUnit <| isUnit_of_dvd_one <|
    hab ▸ dvd_add (q.dvd.mul_left a) (hdvd.mul_left b)

private lemma prod_valuation_deriv :
    ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) =
      v.valuation F W.f.discr := by
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  calc ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v)
      = ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero
          (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)))) := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [projFactor_mk,
          W.valued_norm_projFactor v q (W.factorPrime v q) (W.mk_derivative_ne_zero v q)]
    _ = Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f))) := by
        rw [norm_eq_prod_norm_projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f, map_prod]
    _ = v.valuation F W.f.discr := by
        rw [(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).norm_mk_derivative_f three_ne_zero, Valuation.map_neg,
          W.baseChange_discr_f (HeightOneSpectrum.adicCompletion F v)]
        exact v.valuedAdicCompletion_eq_valuation' _

private lemma exists_critical_factor (hW : W.IsIntegralAt (v.valuation F))
    (hd : v.valuation F W.f.discr = exp (-1)) :
    ∃ q₀ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.factorPrime v q₀).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) = 1 ∧
      ∀ q, q ≠ q₀ → ∀ w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q),
        w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
          (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)) = 1 := by
  set t : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors → ℤᵐ⁰ := fun q ↦ (W.factorPrime v q).valuation
    (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f))
  set e : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors → ℕ := fun q ↦ (W.factorPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v)
  have hint (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
      (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) :
      w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)) ≤ 1 := by
    rw [(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).mk_derivative_f (q : (HeightOneSpectrum.adicCompletion F v)[X])]
    exact (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).valuation_deriv_root_le_one (HeightOneSpectrum.adicCompletionIntegers F v) q
      (W.isIntegralAt_adicCompletion v hW _)
  have hprod : ∏ q, t q ^ e q = exp (-1) := by rw [W.prod_valuation_deriv v, hd]
  have ht0 (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) : t q ≠ 0 := by
    intro h0
    rw [Finset.prod_eq_zero (Finset.mem_univ q)
      (by rw [h0]; exact zero_pow (by have := W.one_le_inertiaDeg v q (W.factorPrime v q); lia))]
      at hprod
    exact exp_ne_zero hprod.symm
  have hsum : ∑ q, (e q : ℤ) * log (t q) = -1 := by
    rw [sum_mul_log_eq ht0 e hprod, log_exp]
  have hl (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) : log (t q) ≤ 0 := by
    rw [← log_one]
    exact (log_le_log (ht0 q) one_ne_zero).mpr (hint q (W.factorPrime v q))
  obtain ⟨q₀, he₁, -, hrest⟩ := exists_unique_neg_one_of_sum hl
    (fun q ↦ W.one_le_inertiaDeg v q (W.factorPrime v q)) hsum
  refine ⟨q₀, he₁, fun q hq w ↦ ?_⟩
  rw [W.eq_factorPrime v w (W.factorPrime v q)]
  have h1 : t q = 1 := by
    rw [← exp_log (ht0 q), hrest q hq, exp_zero]
  exact h1

private lemma prod_valuation_sub_root {x y : (HeightOneSpectrum.adicCompletion F v)} (h : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).toAffine.Equation x y)
    (hx : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval x ≠ 0) :
    ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X)))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) =
      Valued.v y ^ 2 := by
  calc ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (W.factorPrime v q).valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X)))
        ^ (W.factorPrime v q).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v)
      = ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero
          (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X)))) := by
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [W.valued_norm_projFactor v q (W.factorPrime v q)
          ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
            (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q)).ne_zero]
    _ = Valued.v (Algebra.norm (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X))) := by
        rw [norm_eq_prod_norm_projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f, map_prod]
    _ = Valued.v y ^ 2 := by
        rw [(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).norm_mk_C_sub_X x, (equation_iff_eval_f_eq_sq (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).toAffine x y).mp h,
          map_pow]

private lemma even_valuationOfNeZero_critical (hW : W.IsIntegralAt (v.valuation F))
    {x y : (HeightOneSpectrum.adicCompletion F v)} (h : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).toAffine.Equation x y) (hx : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval x ≠ 0)
    {q₀ : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors} (he : (W.factorPrime v q₀).asIdeal.inertiaDeg (HeightOneSpectrum.adicCompletionIntegers F v) = 1)
    (hother : ∀ q, q ≠ q₀ → ∀ w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q),
      w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
        (AdjoinRoot.mk (q : (HeightOneSpectrum.adicCompletion F v)[X]) (derivative (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f)) = 1)
    (u : (AdjoinRoot (q₀ : (HeightOneSpectrum.adicCompletion F v)[X]))ˣ)
    (hu : (u : AdjoinRoot (q₀ : (HeightOneSpectrum.adicCompletion F v)[X])) =
      projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q₀ (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X)))
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q₀)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  obtain rfl := W.eq_factorPrime v w (W.factorPrime v q₀)
  set t : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors → ℤᵐ⁰ := fun q ↦ (W.factorPrime v q).valuation
    (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
    (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X)))
  have ht (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) : t q ≠ 0 :=
    ((W.factorPrime v q).valuation _).ne_zero_iff.mpr
      ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
        (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q)).ne_zero
  have hev (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (hq : q ≠ q₀) : (2 : ℤ) ∣ log (t q) := by
    set u' := ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q)).unit
    have hspec : (u' : AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) =
        projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (AdjoinRoot.mk (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f (C x - X)) :=
      IsUnit.unit_spec _
    have heven := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).even_valuationOfNeZero_sub_root (HeightOneSpectrum.adicCompletionIntegers F v) q h hx u'
      (hspec.trans ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).projFactor_mk_C_sub_X x q)) (W.factorPrime v q)
      (W.isIntegralAt_adicCompletion v hW _)
      (by rw [← (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).mk_derivative_f (q : (HeightOneSpectrum.adicCompletion F v)[X])]; exact hother q hq _)
    have hlog : t q = ((W.factorPrime v q).valuationOfNeZero u' : ℤᵐ⁰) := by
      rw [(W.factorPrime v q).valuationOfNeZero_eq u', hspec]
    rw [hlog]
    exact heven
  have hdvd := even_log_of_prod_eq_sq ht he hev (W.prod_valuation_sub_root v h hx)
  have hlog₀ : t q₀ = ((W.factorPrime v q₀).valuationOfNeZero u : ℤᵐ⁰) := by
    rw [(W.factorPrime v q₀).valuationOfNeZero_eq u, hu]
  rw [hlog₀] at hdvd
  exact hdvd

private lemma mem_selmerGroupFactor_empty_of_eval_f_eq_zero (hW : W.IsIntegralAt (v.valuation F))
    (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) {x : (HeightOneSpectrum.adicCompletion F v)} (hx : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval x = 0)
    (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q)).unit :
        Units.modPow (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) 2) ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupFactor (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q := by
  rw [(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).mem_selmerGroupFactor_unit_iff (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q]
  intro w _
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q)).unit with hudef
  have hdisc : exp (-1 : ℤ) ≤ (w.under (HeightOneSpectrum.adicCompletionIntegers F v)).valuation (HeightOneSpectrum.adicCompletion F v) (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.discr := by
    rw [W.baseChange_discr_f (HeightOneSpectrum.adicCompletion F v), v.valuation_adicCompletion_algebraMap]
    exact hd
  have hval : w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) (u : AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) = 1 := by
    rw [hudef, IsUnit.unit_spec, (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).projFactor_mk_C_sub_X_add_fCofactor x q]
    exact (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).valuation_projFactor_torsion_eq_one (HeightOneSpectrum.adicCompletionIntegers F v) q
      (W.isIntegralAt_adicCompletion v hW _) hx
      ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).valuation_deriv_eval_eq_one hx
        (W.isIntegralAt_adicCompletion v hW _) hdisc)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

private lemma mem_selmerGroupFactor_empty_of_eval_f_ne_zero (hW : W.IsIntegralAt (v.valuation F))
    (hd : v.valuation F W.f.discr = exp (-1)) {x y : (HeightOneSpectrum.adicCompletion F v)}
    (h : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).toAffine.Equation x y) (hx : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval x ≠ 0) (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q)).unit :
        Units.modPow (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) 2) ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupFactor (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q := by
  rw [(WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).mem_selmerGroupFactor_unit_iff (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q]
  intro w _
  obtain ⟨q₀, he, hother⟩ := W.exists_critical_factor v hW hd
  rcases eq_or_ne q q₀ with rfl | hq
  · exact W.even_valuationOfNeZero_critical v hW h hx he hother _
      (IsUnit.unit_spec _) w
  · refine (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).even_valuationOfNeZero_sub_root (HeightOneSpectrum.adicCompletionIntegers F v) q h hx _ ?_ w
      (W.isIntegralAt_adicCompletion v hW _)
      (by rw [← (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).mk_derivative_f (q : (HeightOneSpectrum.adicCompletion F v)[X])]; exact hother q hq w)
    exact (IsUnit.unit_spec _).trans ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).projFactor_mk_C_sub_X x q)

theorem range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq (HeightOneSpectrum.adicCompletion F v)]
    (hW : W.IsIntegralAt (v.valuation F)) (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) :
    (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ≤ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ := by
  rcases eq_exp_neg_one_or_eq_one hd (W.valuation_discr_le_one hW)
    with hd1 | hd1
  · rintro _ ⟨P, rfl⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
    rw [μ_apply]
    match P with
    | 0 => rw [μ₀_zero]; exact one_mem _
    | .some x y h =>
      rw [μ₀_some, mem_selmerGroupA_iff]
      intro q
      rcases eq_or_ne ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval x) 0 with hx | hx
      · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
        exact W.mem_selmerGroupFactor_empty_of_eval_f_eq_zero v hW hd hx q
      · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
        exact W.mem_selmerGroupFactor_empty_of_eval_f_ne_zero v hW hd1 h.1 hx q
  · exact W.range_μ_le_selmerGroupA_empty hW hd1

end OddPlace

open AdjoinRoot in

theorem localRes_mem_selmerGroupA {v : HeightOneSpectrum (𝓞 F)}
    {S : Set (HeightOneSpectrum (𝓞 F))} (hv : v ∉ S) {m : W.M}
    (hm : m ∈ W.selmerGroupA (𝓞 F) S) :
    W.localRes (HeightOneSpectrum.adicCompletion F v) m ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ m
  simp only [QuotientGroup.mk'_apply] at hm ⊢
  rw [mem_selmerGroupA_unit_iff] at hm
  rw [W.localRes_mem_selmerGroupA_iff v ∅ a]
  intro q w _

  obtain ⟨p, hq⟩ := Polynomial.Factors.exists_dvd_map (algebraMap F (HeightOneSpectrum.adicCompletion F v))
    W.f_ne_zero q.prime (q.dvd.trans (W.baseChange_f (HeightOneSpectrum.adicCompletion F v)).dvd)

  have hne := W.comap_integerMapOfDvd_ne_bot v hq w
  have hunder := W.under_comapOfNeBot_integerMapOfDvd v hq w

  have hdvd := hm p (HeightOneSpectrum.comapOfNeBot (W.integerMapOfDvd v hq) w hne) fun hmem ↦
    hv (hunder ▸ (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) _ _ _).mp hmem)

  have hkey := HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map
    (AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq) (W.integerMapOfDvd v hq)
    (W.algebraMap_comp_integerMapOfDvd v hq) w hne _ hdvd
  have hunits : Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q).toMonoidHom
        (Units.map (W.mapA (HeightOneSpectrum.adicCompletion F v)).toMonoidHom a) =
      Units.map (AdjoinRoot.map (algebraMap F (HeightOneSpectrum.adicCompletion F v)) _ _ hq : _ →* _)
        (Units.map (projFactor W.f_ne_zero W.squarefree_f p).toMonoidHom a) :=
    Units.ext (W.map_projFactor v hq (a : W.A)).symm
  rw [hunits]
  exact hkey

open AdjoinRoot in

theorem mem_selmerGroupA_of_forall_localRes {S : Set (HeightOneSpectrum (𝓞 F))} {m : W.M}
    (hm : ∀ v ∉ S, W.localRes (HeightOneSpectrum.adicCompletion F v) m ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) :
    m ∈ W.selmerGroupA (𝓞 F) S := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ m
  simp only [QuotientGroup.mk'_apply]
  rw [mem_selmerGroupA_unit_iff]
  intro p w hw
  have hv : w.under (𝓞 F) ∉ S := W.under_notMem_of_notMem_primesAbove (𝓞 F) p hw
  refine W.dvd_toAdd_valuationOfNeZero_of_localFactor (w.under (𝓞 F)) p w a ?_
  refine (W.localRes_mem_selmerGroupA_iff (w.under (𝓞 F)) _ a).mp (hm _ hv) _ _ fun hc ↦ ?_
  exact Set.notMem_empty _ ((HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).mp hc)

private lemma index_range_nsmul_two (v : HeightOneSpectrum (𝓞 F)) :
    (nsmulAddMonoidHom (α := (HeightOneSpectrum.adicCompletionIntegers F v)) 2).range.index =
      Nat.card (𝓞 F ⧸ v.asIdeal) ^
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
  have h2v : Valued.v (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v) (2 : (HeightOneSpectrum.adicCompletionIntegers F v))) =
      WithZero.exp (-((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors : ℤ)) := by
    rw [map_ofNat, ← map_ofNat (algebraMap F (HeightOneSpectrum.adicCompletion F v)) 2,
      show Valued.v (algebraMap F (HeightOneSpectrum.adicCompletion F v) (2 : F)) = v.valuation F 2 from
        v.valuedAdicCompletion_eq_valuation' 2,
      ← map_ofNat (algebraMap (𝓞 F) F) 2, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg v two_ne_zero]
  rw [AddMonoidHom.range_nsmulAddMonoidHom, Nat.cast_ofNat]
  calc (Ideal.span {(2 : (HeightOneSpectrum.adicCompletionIntegers F v))}).toAddSubgroup.index
      = Nat.card ((HeightOneSpectrum.adicCompletionIntegers F v) ⧸ Ideal.span {(2 : (HeightOneSpectrum.adicCompletionIntegers F v))}) := rfl
    _ = Nat.card ((HeightOneSpectrum.adicCompletionIntegers F v) ⧸ IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers F v) ^ (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors) :=
        Nat.card_congr (Ideal.quotEquivOfEq (v.span_singleton_eq_maximalIdeal_pow h2v)).toEquiv
    _ = Submodule.cardQuot (IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers F v) ^ (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors) :=
        (Submodule.cardQuot_apply _).symm
    _ = Submodule.cardQuot (IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers F v)) ^ (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors :=
        cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _)
    _ = Nat.card (𝓞 F ⧸ v.asIdeal) ^ (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
        rw [Submodule.cardQuot_apply,
          ← Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv]

theorem card_range_μ_adicCompletion (v : HeightOneSpectrum (𝓞 F)) [DecidableEq (HeightOneSpectrum.adicCompletion F v)] :
    Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range =
      Nat.card (nsmulAddMonoidHom (α := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).Point) 2).ker *
        Nat.card (𝓞 F ⧸ v.asIdeal) ^
          (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
  obtain ⟨U, hUfin, ⟨e⟩⟩ :=
    exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers v (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))

  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))))).toEquiv,
    ker_μ_eq, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]

  have hczO : CharZero (HeightOneSpectrum.adicCompletionIntegers F v) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (𝓞 F) (HeightOneSpectrum.adicCompletionIntegers F v))
  have hker : Nat.card ((nsmulAddMonoidHom (α := U) 2)).ker = 1 := by
    have : HasUniqueDiv U := Function.Injective.hasUniqueDiv e.toAddMonoidHom e.injective
    rw [AddMonoidHom.ker_nsmulAddMonoidHom two_ne_zero]
    exact AddSubgroup.card_bot

  have hchi := AddSubgroup.index_range_nsmul_mul_card_ker U 2
  rw [hker, mul_one] at hchi
  rw [hchi]
  congr 1

  rw [e.index_range_nsmulAddMonoidHom 2, index_range_nsmul_two v]

theorem card_range_μ_adicCompletion_of_two_notMem {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq (HeightOneSpectrum.adicCompletion F v)] (hv : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range =
      Nat.card (nsmulAddMonoidHom (α := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).Point) 2).ker := by
  have h0 : (Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors = 0 := by
    by_contra h
    have h1 := (v.le_count_iff two_ne_zero 1).mp (Nat.one_le_iff_ne_zero.mpr h)
    rw [pow_one] at h1
    exact hv h1
  rw [W.card_range_μ_adicCompletion v, h0, pow_zero, mul_one]

theorem card_range_μ_completion_isReal {v : InfinitePlace F} [DecidableEq v.Completion]
    (hv : v.IsReal) :
    2 * Nat.card (μ (W := (W⁄v.Completion).toAffine)).range =
      Nat.card (nsmulAddMonoidHom (α := (W⁄v.Completion).toAffine.Point) 2).ker := by
  classical
  set W' := (W⁄v.Completion).toAffine
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let : Algebra v.Completion ℝ := (e : v.Completion →+* ℝ).toAlgebra
  have hbij : Function.Bijective (algebraMap v.Completion ℝ) := e.bijective
  rw [← W'.card_range_μ_of_bijective_algebraMap (L := ℝ) hbij,
    ← W'.card_ker_nsmul_two_baseChange (L := ℝ) hbij]
  exact (W'⁄ℝ).toAffine.two_mul_card_range_μ_real

theorem card_range_μ_completion_isComplex {v : InfinitePlace F} [DecidableEq v.Completion]
    (hv : v.IsComplex) :
    Nat.card (μ (W := (W⁄v.Completion).toAffine)).range = 1 := by
  have halg : IsAlgClosed v.Completion :=
    .of_ringEquiv' (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
  exact W.card_range_μ_of_isAlgClosed v.Completion

section LocalCount

open AdjoinRoot IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 F))

private lemma finrank_baseChange_A : Module.finrank (HeightOneSpectrum.adicCompletion F v) (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A = 3 := by
  have h := (AdjoinRoot.powerBasis' (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).monic_f).finrank
  rw [AdjoinRoot.powerBasis'_dim, natDegree_f] at h
  exact h

noncomputable local instance : Fintype (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors := instFintypeFactorsBaseChange W v

private lemma two_pow_le_card_linear_factors :
    2 ^ (Nat.card (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors - 1) ≤
      Nat.card {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors // (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree = 1} + 1 := by
  have key (g r : ℕ) (hg : g ≤ 3) (h2g : 2 * g ≤ 3 + r) : 2 ^ (g - 1) ≤ r + 1 := by
    interval_cases g <;> lia
  have hdeg : ∑ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree ≤ 3 :=
    natDegree_f (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))) ▸ Polynomial.Factors.sum_natDegree_le (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors ↦ (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree = 1)]
  refine key _ _ ?_ ?_
  · rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun q _ ↦ q.irreducible.natDegree_pos).trans hdeg
  · calc 2 * Fintype.card (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors
        = ∑ _q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, 2 := by simp [mul_comm]
      _ ≤ ∑ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors,
            ((q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree + if (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree = 1 then 1 else 0) :=
        Finset.sum_le_sum fun q _ ↦ by have := q.irreducible.natDegree_pos; grind
      _ = (∑ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree) +
            (Finset.univ.filter fun q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors ↦ (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree = 1).card := by
        rw [Finset.sum_add_distrib, Finset.card_filter]
      _ ≤ 3 + _ := Nat.add_le_add_right hdeg _

private noncomputable def scalarClass (c : (HeightOneSpectrum.adicCompletionIntegers F v)ˣ) : Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2 :=
  QuotientGroup.mk (Units.map (algebraMap (HeightOneSpectrum.adicCompletion F v) (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A).toMonoidHom
    (Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c))

private lemma projFactor_algebraMap (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) (c : (HeightOneSpectrum.adicCompletion F v)) :
    projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q (algebraMap (HeightOneSpectrum.adicCompletion F v) (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A c) =
      algebraMap (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) c := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C (f := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f) c, projFactor_mk,
    AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private lemma valuation_projFactor_scalar (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors)
    (w : HeightOneSpectrum ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)) (c : (HeightOneSpectrum.adicCompletionIntegers F v)ˣ) :
    w.valuation (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))
      ((Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q).toMonoidHom
        (Units.map (algebraMap (HeightOneSpectrum.adicCompletion F v) (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A).toMonoidHom
          (Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c)) :
        AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) = 1 := by
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [W.projFactor_algebraMap v q,
    ← IsScalarTower.algebraMap_apply (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])),
    IsScalarTower.algebraMap_apply (HeightOneSpectrum.adicCompletionIntegers F v) ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q)
      (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])),
    valuation_of_algebraMap]
  refine (intValuation_eq_one_iff_mem_primeCompl _ _).mpr fun hmem ↦ ?_
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    (c.isUnit.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q))))

private lemma normM_scalarClass (c : (HeightOneSpectrum.adicCompletionIntegers F v)ˣ) :
    normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))) (W.scalarClass v c) =
      QuotientGroup.mk (Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c) := by
  rw [scalarClass, normM, Units.modPow.map_mk]
  have ha : Units.map (Algebra.norm (HeightOneSpectrum.adicCompletion F v))
      (Units.map (algebraMap (HeightOneSpectrum.adicCompletion F v) (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A).toMonoidHom
        (Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c)) =
      (Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c) ^ 3 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val]
    exact (Algebra.norm_algebraMap _).trans (by rw [W.finrank_baseChange_A v])
  rw [ha]
  refine (QuotientGroup.eq).mpr ⟨(Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c)⁻¹, ?_⟩
  show (Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c)⁻¹ ^ 2 = _
  group

private lemma normM_scalarClass_ne_one {c : (HeightOneSpectrum.adicCompletionIntegers F v)ˣ}
    (hc : ¬ IsSquare (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v) (c : (HeightOneSpectrum.adicCompletionIntegers F v)))) :
    normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))) (W.scalarClass v c) ≠ 1 := by
  rw [W.normM_scalarClass v c]
  intro h
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp h
  rw [powMonoidHom_apply, sq] at hw
  refine hc ⟨(w : (HeightOneSpectrum.adicCompletion F v)ˣ), ?_⟩
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul]
    using congrArg Units.val hw.symm

variable {v}

private lemma scalarClass_mem_selmerGroupA (c : (HeightOneSpectrum.adicCompletionIntegers F v)ˣ) :
    W.scalarClass v c ∈ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ := by
  rw [scalarClass, mem_selmerGroupA_unit_iff]
  intro q w _
  have hdvd := w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
    (u := Units.map (projFactor (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f q).toMonoidHom
      (Units.map (algebraMap (HeightOneSpectrum.adicCompletion F v) (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A).toMonoidHom
        (Units.map (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v)).toMonoidHom c)))
    (by rw [W.valuation_projFactor_scalar v q w c]; simp)
  simpa using hdvd

private lemma card_selmerGroupA_eq_prod :
    Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) =
      ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupFactor (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q) := by
  calc Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅)
      = Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupPi (HeightOneSpectrum.adicCompletionIntegers F v) ∅) :=
        Nat.card_congr (Equiv.subtypeEquiv (AdjoinRoot.modPowEquivPiFactors
          (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f_ne_zero (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).squarefree_f 2).toEquiv fun _ ↦ Iff.rfl)
    _ = Nat.card ((q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) → ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupFactor (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q)) := by
        refine Nat.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans Equiv.subtypePiEquivPi)
        simp [selmerGroupPi, Subgroup.mem_pi]
    _ = ∏ q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors, Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupFactor (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q) := Nat.card_pi

private lemma card_selmerGroupFactor (h2 : (2 : 𝓞 F) ∉ v.asIdeal) (q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors) :
    Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupFactor (HeightOneSpectrum.adicCompletionIntegers F v) ∅ q) = 2 := by

  have hFD : FiniteDimensional (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    (AdjoinRoot.powerBasis' q.monic).finite
  have : Algebra.IsAlgebraic (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := .of_finite ..
  have : CharZero (HeightOneSpectrum.adicCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (HeightOneSpectrum.adicCompletion F v)).injective
  have hsep : Algebra.IsSeparable (HeightOneSpectrum.adicCompletion F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) := inferInstance
  have hDed : IsDedekindDomain (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X]))) :=
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).isDedekindDomain_ringOfIntegersFactor (HeightOneSpectrum.adicCompletionIntegers F v) q
  have hFrac : IsFractionRing (integralClosure (HeightOneSpectrum.adicCompletionIntegers F v) (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])))
      (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) :=
    isFractionRing_ringOfIntegersFactor (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))) (HeightOneSpectrum.adicCompletionIntegers F v) q

  rw [selmerGroupFactor, IsDedekindDomain.selmerGroupAbove_empty]
  exact HeightOneSpectrum.card_selmerGroup_integralClosure (K := F) v
    (AdjoinRoot (q : (HeightOneSpectrum.adicCompletion F v)[X])) h2

private lemma card_selmerGroupA_eq_two_pow (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) = 2 ^ Nat.card (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors := by
  rw [W.card_selmerGroupA_eq_prod (v := v),
    Finset.prod_congr rfl fun q _ ↦ W.card_selmerGroupFactor h2 q, Finset.prod_const,
    Finset.card_univ, Nat.card_eq_fintype_card]

private lemma finite_selmerGroupA_adicCompletionIntegers (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    Finite ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) := by
  refine (Nat.card_ne_zero.mp ?_).2
  rw [W.card_selmerGroupA_eq_two_pow h2]
  positivity

private lemma two_mul_card_inf_ker_le (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    2 * Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker :
        Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2)) ≤
      Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) := by
  have hfinA := W.finite_selmerGroupA_adicCompletionIntegers h2

  set φ := (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).domRestrict ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅)
  have hT : Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker :
      Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2)) = Nat.card φ.ker := by
    change _ = Nat.card ((normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker.subgroupOf ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅))
    rw [← Subgroup.inf_subgroupOf_left]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).symm

  obtain ⟨c, hc⟩ := v.exists_unit_not_isSquare (K := F) h2
  have hfinR : Finite φ.range :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hrange2 : 2 ≤ Nat.card φ.range :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨1, one_mem _⟩,
      ⟨normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))) (W.scalarClass v c),
        ⟨⟨W.scalarClass v c, W.scalarClass_mem_selmerGroupA (v := v) c⟩, rfl⟩⟩,
      fun h ↦ W.normM_scalarClass_ne_one v hc (Subtype.ext_iff.mp h).symm⟩
  calc 2 * Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker :
      Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2))
      = 2 * Nat.card φ.ker := by rw [hT]
    _ ≤ Nat.card φ.range * Nat.card φ.ker := Nat.mul_le_mul_right _ hrange2
    _ = Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅) := by
        rw [mul_comm]; exact Subgroup.card_ker_mul_card_range φ

end LocalCount

noncomputable local instance (v : HeightOneSpectrum (𝓞 F)) : Fintype (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors := instFintypeFactorsBaseChange W v

open WithZero

private lemma card_inf_ker_le_card_range_μ {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq (HeightOneSpectrum.adicCompletion F v)] (h2 : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker :
      Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2)) ≤ Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range := by

  have hg1 : 1 ≤ Nat.card (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors :=
    Nat.one_le_iff_ne_zero.mpr <| Nat.card_ne_zero.mpr
      ⟨Polynomial.Factors.nonempty <| Polynomial.not_isUnit_of_natDegree_pos _
        (by rw [natDegree_f]; lia), inferInstance⟩
  have h1 := W.two_mul_card_inf_ker_le h2
  rw [W.card_selmerGroupA_eq_two_pow h2, show 2 ^ Nat.card (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors =
    2 * 2 ^ (Nat.card (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hg1]] at h1
  calc Nat.card ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker :
      Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2))
      ≤ 2 ^ (Nat.card (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors - 1) := by lia
    _ ≤ Nat.card {q : (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.Factors // (q : (HeightOneSpectrum.adicCompletion F v)[X]).natDegree = 1} + 1 :=
        W.two_pow_le_card_linear_factors (v := v)
    _ = Nat.card {x : (HeightOneSpectrum.adicCompletion F v) // (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).f.eval x = 0} + 1 := by
        rw [Nat.card_congr Polynomial.Factors.linearEquivRoots]
    _ = Nat.card (nsmulAddMonoidHom (α := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).Point) 2).ker :=
        ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).card_ker_nsmul_two).symm
    _ = Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range :=
        (W.card_range_μ_adicCompletion_of_two_notMem h2).symm

theorem selmerGroupA_inf_ker_normM_eq_range_μ {v : HeightOneSpectrum (𝓞 F)} [DecidableEq (HeightOneSpectrum.adicCompletion F v)]
    (h2 : (2 : 𝓞 F) ∉ v.asIdeal) (hW : W.IsIntegralAt (v.valuation F))
    (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) :
    (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker = (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range := by
  have hle : (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range ≤ (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker :=
    le_inf (W.range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr hW hd)
      range_μ_le_ker_normM
  have hfinA := W.finite_selmerGroupA_adicCompletionIntegers h2
  have hfinT : Finite ((WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).selmerGroupA (HeightOneSpectrum.adicCompletionIntegers F v) ∅ ⊓ (normM (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).ker :
      Subgroup (Units.modPow (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).A 2)) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  exact (Subgroup.eq_of_le_of_card_ge hle (W.card_inf_ker_le_card_range_μ h2)).symm

theorem inf_le_localCondition_adicCompletion {v : HeightOneSpectrum (𝓞 F)} [DecidableEq (HeightOneSpectrum.adicCompletion F v)]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hv : v ∉ S) (h2 : (2 : 𝓞 F) ∉ v.asIdeal)
    (hW : W.IsIntegralAt (v.valuation F)) (hd : exp (-1 : ℤ) ≤ v.valuation F W.f.discr) :
    W.selmerGroupA (𝓞 F) S ⊓ (normM (W := W)).ker ≤ W.localCondition (HeightOneSpectrum.adicCompletion F v) := by
  intro m hm
  rw [Subgroup.mem_inf] at hm
  rw [mem_localCondition_iff]
  apply (W.selmerGroupA_inf_ker_normM_eq_range_μ h2 hW hd).le
  rw [Subgroup.mem_inf]
  refine ⟨W.localRes_mem_selmerGroupA hv hm.1, ?_⟩
  rw [MonoidHom.mem_ker, W.normM_localRes, MonoidHom.mem_ker.mp hm.2, map_one]

variable [DecidableEq F]

open scoped Classical in

theorem selmerGroup₂_le_selmerGroupA_inf_ker :
    W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion) ≤
      W.selmerGroupA (𝓞 F) (W.discBadPrimes (𝓞 F)) ⊓ (normM (W := W)).ker := by
  intro m hm
  obtain ⟨h1, h2, -⟩ := (W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm
  refine Subgroup.mem_inf.mpr ⟨W.mem_selmerGroupA_of_forall_localRes fun v hv ↦ ?_,
    MonoidHom.mem_ker.mpr h1⟩
  exact W.range_μ_le_selmerGroupA_empty_of_exp_neg_one_le_discr
    (W.isIntegralAt_of_notMem_discBadPrimes (𝓞 F) hv)
    (W.exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (𝓞 F) hv)
    ((W.mem_localCondition_iff (HeightOneSpectrum.adicCompletion F v)).mp (h2 v))

open scoped Classical in

theorem selmerGroup₂_eq_badPrimes₂ :
    W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion) =
      W.selmerGroupA (𝓞 F) (W.discBadPrimes (𝓞 F)) ⊓ (normM (W := W)).ker
        ⊓ (⨅ v : W.badPrimes₂ (𝓞 F), W.localCondition (HeightOneSpectrum.adicCompletion F ((v : HeightOneSpectrum (𝓞 F)))))
        ⊓ ⨅ v : InfinitePlace F, W.localCondition v.Completion := by
  refine le_antisymm (le_inf (le_inf W.selmerGroup₂_le_selmerGroupA_inf_ker
    (le_iInf fun v m hm ↦ ((W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm).2.1 v))
    (le_iInf fun v m hm ↦ ((W.mem_selmerGroup₂_iff (𝓞 F) _).mp hm).2.2 v)) fun m hm ↦ ?_
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf] at hm
  obtain ⟨⟨⟨hA, h1⟩, h2⟩, h3⟩ := hm
  refine (W.mem_selmerGroup₂_iff (𝓞 F) _).mpr ⟨MonoidHom.mem_ker.mp h1, fun v ↦ ?_, h3⟩
  by_cases hv : v ∈ W.badPrimes₂ (𝓞 F)
  · exact h2 ⟨v, hv⟩
  · have hv' := W.notMem_discBadPrimes_of_notMem_badPrimes₂ (𝓞 F) hv
    exact W.inf_le_localCondition_adicCompletion hv'
      (W.two_notMem_asIdeal_of_notMem_badPrimes₂ (𝓞 F) hv)
      (W.isIntegralAt_of_notMem_discBadPrimes (𝓞 F) hv')
      (W.exp_neg_one_le_valuation_discr_of_notMem_discBadPrimes (𝓞 F) hv')
      (Subgroup.mem_inf.mpr ⟨hA, h1⟩)

open scoped Classical in

theorem finite_selmerGroup₂
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor (𝓞 F) p))]
    [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor (𝓞 F) p)ˣ] :
    Finite (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) := by
  have hle := W.selmerGroup₂_le_selmerGroupA_inf_ker.trans inf_le_left
  have := W.finite_selmerGroupA (𝓞 F) (W.discBadPrimes (𝓞 F)) (W.finite_discBadPrimes (𝓞 F))
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

open Module in
open scoped Classical in

theorem two_mul_card_selmerGroup₂_le [Fintype W.f.Factors]
    [∀ p : W.f.Factors, Subsingleton (ClassGroup (W.ringOfIntegersFactor (𝓞 F) p))]
    [∀ p : W.f.Factors, IsMulFG (W.ringOfIntegersFactor (𝓞 F) p)ˣ]
    (hd : W.discBadPrimes (𝓞 F) = ∅) (h1 : ¬ IsSquare (-1 : F)) :
    2 * Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion)) ≤
      ∏ p : W.f.Factors,
        2 ^ (finrank ℤ (Additive (W.ringOfIntegersFactor (𝓞 F) p)ˣ) + 1) := by
  have hFC (p : W.f.Factors) : Finite (ClassGroup (W.ringOfIntegersFactor (𝓞 F) p)) :=
    Finite.of_subsingleton
  have hfinA : Finite (W.selmerGroupA (𝓞 F) ∅) :=
    W.finite_selmerGroupA (𝓞 F) ∅ Set.finite_empty
  have hle : W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion) ≤
      W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker := by
    have h := W.selmerGroup₂_le_selmerGroupA_inf_ker
    rwa [hd] at h
  have hfin2 : Finite (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have h5 (p : W.f.Factors) : Nat.card (W.selmerGroupFactor (𝓞 F) ∅ p) ≤
      2 ^ (finrank ℤ (Additive (W.ringOfIntegersFactor (𝓞 F) p)ˣ) + 1) := by
    have hchar : CharZero (W.ringOfIntegersFactor (𝓞 F) p) := by
      have : CharZero ((AdjoinRoot (p : F[X]))) :=
        charZero_of_injective_algebraMap (algebraMap F ((AdjoinRoot (p : F[X])))).injective
      exact charZero_of_inj_zero fun n hn ↦ by
        have h0 := congrArg (algebraMap (W.ringOfIntegersFactor (𝓞 F) p) ((AdjoinRoot (p : F[X])))) hn
        rw [map_natCast, map_zero] at h0
        exact_mod_cast h0
    have hSA : W.selmerGroupFactor (𝓞 F) ∅ p =
        selmerGroup (R := W.ringOfIntegersFactor (𝓞 F) p) (K := (AdjoinRoot (p : F[X])))
          (S := (∅ : Set (HeightOneSpectrum (W.ringOfIntegersFactor (𝓞 F) p)))) (n := 2) := by
      change selmerGroup
        (S := HeightOneSpectrum.primesAbove (𝓞 F) (W.ringOfIntegersFactor (𝓞 F) p) ∅) (n := 2)
        = _
      rw [HeightOneSpectrum.primesAbove_empty]
    rw [hSA, ← Units.card_modPow_two _ (by rw [ringChar.eq_zero]; norm_num)]
    exact card_selmerGroup_empty_le ((AdjoinRoot (p : F[X]))) 2
  calc 2 * Nat.card (W.selmerGroup₂ (𝓞 F) (fun v : InfinitePlace F ↦ v.Completion))
      ≤ 2 * Nat.card (W.selmerGroupA (𝓞 F) ∅ ⊓ (normM (W := W)).ker : Subgroup W.M) :=
        Nat.mul_le_mul_left 2
          (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle))
    _ ≤ Nat.card (W.selmerGroupA (𝓞 F) ∅) :=
        Subgroup.two_mul_card_inf_ker_le _ (W.neg_one_mem_selmerGroupA (𝓞 F) ∅)
          (W.normM_neg_one_ne_one h1)
    _ ≤ ∏ p : W.f.Factors, Nat.card (W.selmerGroupFactor (𝓞 F) ∅ p) :=
        W.card_selmerGroupA_le_prod (𝓞 F) ∅ Set.finite_empty
    _ ≤ ∏ p : W.f.Factors,
          2 ^ (finrank ℤ (Additive (W.ringOfIntegersFactor (𝓞 F) p)ˣ) + 1) :=
        Finset.prod_le_prod fun p _ ↦ h5 p

end NumberField

end WeierstrassCurve.Affine

end
end
