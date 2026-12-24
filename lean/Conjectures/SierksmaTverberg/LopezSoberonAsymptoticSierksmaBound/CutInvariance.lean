import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.Definitions

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### Compression -/
section PortCompression
/-!
# Common compression of cyclic traces

The same two linear maps, chosen once from a kernel/image subquotient,
annihilate every trace error and send identity to identity.
-/


namespace AsymptoticSierksma

open Finset LinearMap
open Polynomial hiding smul_pow

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

/-- Quotient of a subspace `K` by the part of `U` contained in it. -/
abbrev Subquotient (U K : Submodule F M) := K ⧸ U.comap K.subtype

/-- A single compression handles every map taking `K` into `U`.
The maps are chosen independently of the endomorphism to be compressed. -/
theorem exists_common_compression (U K : Submodule F M) (hUK : U ≤ K) :
    ∃ (ι : Subquotient U K →ₗ[F] M) (π : M →ₗ[F] Subquotient U K),
      π.comp ι = LinearMap.id ∧
      (∀ c, ι c ∈ K) ∧
      (∀ x ∈ U, π x = 0) ∧
      ∀ L : M →ₗ[F] M, (∀ x ∈ K, L x ∈ U) → π.comp (L.comp ι) = 0 := by
  let W := U.comap K.subtype
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  obtain ⟨π, hπ⟩ := W.mkQ.exists_extend
  refine ⟨K.subtype.comp s, π, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.comp_assoc, hπ, hs]
  · intro c
    exact (s c).property
  · intro x hx
    have h := LinearMap.congr_fun hπ ⟨x, hUK hx⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using
      h.trans ((Submodule.Quotient.mk_eq_zero W).2 hx)
  · intro L hL
    apply LinearMap.ext
    intro c
    have hx := hL (s c) (s c).property
    have h := LinearMap.congr_fun hπ ⟨L (s c), hUK hx⟩
    exact h.trans ((Submodule.Quotient.mk_eq_zero W).2 hx)

/-- The range in the manuscript is contained in its kernel. -/
theorem range_pow_le_ker_pow (T : M →ₗ[F] M) {p a : ℕ}
    (ha : a ≤ p) (hT : T ^ p = 0) :
    LinearMap.range (T ^ a) ≤ LinearMap.ker (T ^ (p - a)) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel ha, hT]
  rfl

/-- In prime characteristic the cyclic norm polynomial is a power of the difference.
This holds in a noncommutative ring as well. -/
theorem geom_sum_eq_sub_one_pow {R : Type*} [Ring R] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (r : R) :
    ∑ j ∈ Finset.range p, r ^ j = (r - 1) ^ (p - 1) := by
  let e : ℕ[X] →+* R := Polynomial.eval₂RingHom' (Nat.castRingHom R) (r - 1)
    (fun n => Nat.cast_commute n (r - 1))
  have he : e Polynomial.X = r - 1 := by simp [e]
  have hpoly := congrArg e
    (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := ℕ) p)
  simp only [Polynomial.sum_comp, Polynomial.X_pow_comp, map_sum,
    map_pow, map_add, map_one, he, sub_add_cancel, map_mul, map_natCast] at hpoly
  rw [hpoly]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [Nat.sub_add_cancel hp.one_le, Nat.choose_self, Nat.cast_one, one_mul]
  · intro j hj hjne
    have hdiv : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by
      have := Finset.mem_range.mp hj
      omega)
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, Nat.cast_mul, hp0, zero_mul, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.sub_lt hp.pos (by omega))))

/-- Sandwiching by fixed maps is a linear operation on endomorphisms. -/
def sandwich {N Q : Type*} [AddCommGroup N] [Module F N]
    [AddCommGroup Q] [Module F Q] (π : M →ₗ[F] Q) (ι : N →ₗ[F] M) :
    (M →ₗ[F] M) →ₗ[F] (N →ₗ[F] Q) where
  toFun L := π.comp (L.comp ι)
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- A sufficiently high commutator difference vanishes between the two cutoffs. -/
theorem sandwich_commutator_pow_zero {N Q : Type*} [AddCommGroup N] [Module F N]
    [AddCommGroup Q] [Module F Q] (π : M →ₗ[F] Q) (ι : N →ₗ[F] M)
    (T L : M →ₗ[F] M) {a b n : ℕ} (hab : a + b ≤ n + 1)
    (hπ : π.comp (T ^ a) = 0) (hι : ((-T) ^ b).comp ι = 0) :
    sandwich π ι (((LinearMap.mulLeft F T + LinearMap.mulRight F (-T)) ^ n) L) = 0 := by
  have hc := LinearMap.commute_mulLeft_right (R := F) T (-T)
  rw [hc.add_pow']
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_nsmul]
  apply Finset.sum_eq_zero
  intro ij hij
  suffices h : sandwich π ι
      ((LinearMap.mulLeft F T ^ ij.1 * LinearMap.mulRight F (-T) ^ ij.2) L) = 0 by
    rw [h]
    simp
  rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Module.End.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  change π.comp (((T ^ ij.1) * (L * (-T) ^ ij.2)).comp ι) = 0
  have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : a ≤ ij.1
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk, pow_add]
    simp only [Module.End.mul_eq_comp, ← LinearMap.comp_assoc]
    rw [hπ]
    simp
  · have hj : b ≤ ij.2 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    rw [hk, add_comm b k, pow_add]
    change π.comp ((T ^ ij.1 * (L * ((-T) ^ k * (-T) ^ b))).comp ι) = 0
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [hι]
    simp

/-- The cyclic conjugate sum, with the same inverse-first convention as Appendix A. -/
def cyclicTrace (p : ℕ) (τ : M ≃ₗ[F] M) (L : M →ₗ[F] M) : M →ₗ[F] M :=
  ∑ j ∈ Finset.range p,
    ((τ.symm : M →ₗ[F] M) ^ j) * L * ((τ : M →ₗ[F] M) ^ j)

/-- Every cyclic conjugate sum vanishes between the two difference cutoffs.
No basis, Jordan decomposition, finite-dimensionality or tensor presentation is used. -/
theorem sandwich_cyclicTrace_zero {N Q : Type*} [AddCommGroup N] [Module F N]
    [AddCommGroup Q] [Module F Q] {p a b : ℕ} [CharP F p]
    (hp : p.Prime) (hab : a + b ≤ p)
    (τ : M ≃ₗ[F] M) (π : M →ₗ[F] Q) (ι : N →ₗ[F] M)
    (hπ : π.comp (((τ : M →ₗ[F] M) - 1) ^ a) = 0)
    (hι : (((τ : M →ₗ[F] M) - 1) ^ b).comp ι = 0)
    (L : M →ₗ[F] M) : sandwich π ι (cyclicTrace p τ L) = 0 := by
  let v : M →ₗ[F] M := τ
  let u : M →ₗ[F] M := τ.symm
  let T := v - 1
  let C := LinearMap.mulLeft F u * LinearMap.mulRight F v
  let D := LinearMap.mulLeft F T + LinearMap.mulRight F (-T)
  let A := -LinearMap.mulLeft F u
  have huv : u * v = 1 := by ext x; exact τ.symm_apply_apply x
  have hvu : v * u = 1 := by ext x; exact τ.apply_symm_apply x
  have hTu : T * u = u * T := by
    dsimp [T]
    rw [sub_mul, mul_sub, huv, hvu, one_mul, mul_one]
  have hDA : Commute D A := by
    change D * A = A * D
    ext W x
    change (T * (-(u * W)) + (-(u * W)) * (-T)) x =
      (-(u * (T * W + W * (-T)))) x
    have h : T * (-(u * W)) + (-(u * W)) * (-T) =
        -(u * (T * W + W * (-T))) := by
      simp only [mul_neg, neg_mul, neg_neg, mul_add]
      rw [← mul_assoc T u, hTu]
      noncomm_ring
    exact congrArg (fun f : M →ₗ[F] M => f x) h
  have hC : C - 1 = D * A := by
    ext W x
    change (u * (W * v) - W) x =
      (T * (-(u * W)) + (-(u * W)) * (-T)) x
    have h : u * (W * v) - W = T * (-(u * W)) + (-(u * W)) * (-T) := by
      dsimp [T]
      simp only [sub_mul, mul_sub, mul_neg, neg_mul, one_mul, mul_one]
      rw [← mul_assoc v u, hvu, one_mul]
      noncomm_ring
    exact congrArg (fun f : M →ₗ[F] M => f x) h
  have hp0 : (p : Module.End F (Module.End F M)) = 0 := by
    ext W x
    change p • W x = 0
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul]
  have hnorm : cyclicTrace p τ L = ((C - 1) ^ (p - 1)) L := by
    rw [← geom_sum_eq_sub_one_pow hp hp0]
    simp only [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hc := LinearMap.commute_mulLeft_right (R := F) u v
    simp only [C, hc.mul_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
      Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rfl
  have hminus : ((-T) ^ b).comp ι = 0 := by
    rw [show -T = (-1 : F) • T by simp, smul_pow, LinearMap.smul_comp]
    change (-1 : F) ^ b • ((((τ : M →ₗ[F] M) - 1) ^ b).comp ι) = 0
    rw [hι, smul_zero]
  rw [hnorm, hC, hDA.mul_pow, Module.End.mul_apply]
  exact sandwich_commutator_pow_zero π ι T ((A ^ (p - 1)) L)
    (by omega) hπ hminus

/-- A cyclic action of prime order has nilpotent first difference. -/
theorem cyclic_difference_pow_eq_zero {p : ℕ} [CharP F p] (hp : p.Prime)
    (τ : M ≃ₗ[F] M) (hτ : (τ : M →ₗ[F] M) ^ p = 1) :
    ((τ : M →ₗ[F] M) - 1) ^ p = 0 := by
  nontriviality M
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : Module.End F M) = 0 := by
    ext x
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero F p, zero_smul]
    rfl
  let : CharP (Module.End F M) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  rw [sub_pow_char_of_commute p (Commute.one_right _), hτ, one_pow, sub_self]

/-- The manuscript's kernel/image subquotient admits one common compression.
It preserves identity and kills every cyclic conjugate sum. The exponent `a`
is arbitrary, making the statement reusable independently of the polynomial module. -/
theorem exists_cyclic_compression {p a : ℕ} [CharP F p] (hp : p.Prime)
    (ha : a ≤ p) (τ : M ≃ₗ[F] M) (hτ : (τ : M →ₗ[F] M) ^ p = 1) :
    let T := (τ : M →ₗ[F] M) - 1
    let C := Subquotient (LinearMap.range (T ^ a)) (LinearMap.ker (T ^ (p - a)))
    ∃ (ι : C →ₗ[F] M) (π : M →ₗ[F] C),
      π.comp ι = LinearMap.id ∧
      ∀ L : M →ₗ[F] M, π.comp ((cyclicTrace p τ L).comp ι) = 0 := by
  dsimp only
  let T := (τ : M →ₗ[F] M) - 1
  let U := LinearMap.range (T ^ a)
  let K := LinearMap.ker (T ^ (p - a))
  have hUK : U ≤ K := range_pow_le_ker_pow T ha (cyclic_difference_pow_eq_zero hp τ hτ)
  obtain ⟨ι, π, hπι, hιK, hπU, _⟩ := exists_common_compression U K hUK
  refine ⟨ι, π, hπι, ?_⟩
  intro L
  apply sandwich_cyclicTrace_zero (a := a) (b := p - a) hp (Nat.add_sub_of_le ha).le τ π ι
  · ext x
    exact hπU ((T ^ a) x) ⟨x, rfl⟩
  · apply LinearMap.ext
    intro x
    exact hιK x

end AsymptoticSierksma
end PortCompression

/-! ### MatrixCompression -/
section PortMatrixCompression
/-!
# Matrix realization of the common compression

This transfers the actual kernel/image compression to finite matrices. The
same rectangular matrices preserve identity and annihilate every conjugate
sum. No estimate for the quotient dimension is assumed or encoded here.
-/


noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- The exact kernel/image quotient for a matrix action. -/
abbrev MatrixCompressionSpace (p a : ℕ) (A : Matrix I I F) :=
  Subquotient
    (LinearMap.range ((A.toLin' - 1) ^ a))
    (LinearMap.ker ((A.toLin' - 1) ^ (p - a)))

/-- Cyclic relative trace on matrices; `B` is an inverse of the action `A`. -/
def matrixCyclicTrace (p : ℕ) (A B W : Matrix I I F) : Matrix I I F :=
  ∑ j ∈ Finset.range p, B ^ j * W * A ^ j

/-- The common compression exists as two rectangular matrices, with their
size equal to the dimension of the exact manuscript subquotient. -/
theorem exists_matrix_cyclic_compression {p a : ℕ} [CharP F p]
    (hp : p.Prime) (ha : a ≤ p) (A B : Matrix I I F)
    (hAB : A * B = 1) (hBA : B * A = 1) (hAp : A ^ p = 1) :
    let n := Module.finrank F (MatrixCompressionSpace p a A)
    ∃ (L : Matrix (Fin n) I F) (R : Matrix I (Fin n) F),
      L * R = 1 ∧
      (∀ W : Matrix I I F, L * matrixCyclicTrace p A B W * R = 0) ∧
      (∀ W : Matrix I I F, (L * W * R).rank ≤ W.rank) := by
  let τ : (I → F) ≃ₗ[F] (I → F) :=
    Matrix.toLin'OfInv (M := B) (M' := A) hBA hAB
  have hτ : (τ : Module.End F (I → F)) ^ p = 1 := by
    change A.toLin' ^ p = 1
    rw [← Matrix.toLin'_pow, hAp]
    simp
    rfl
  obtain ⟨ι, π, hπι, hkill⟩ := exists_cyclic_compression hp ha τ hτ
  let C := MatrixCompressionSpace p a A
  let bm := Pi.basisFun F I
  let bc := Module.finBasis F C
  let L := LinearMap.toMatrix bm bc π
  let R := LinearMap.toMatrix bc bm ι
  refine ⟨L, R, ?_, ?_, ?_⟩
  · have hc := LinearMap.toMatrix_comp bc bm bc π ι
    exact hc.symm.trans ((congrArg (LinearMap.toMatrix bc bc) hπι).trans
      (LinearMap.toMatrix_id bc))
  · intro W
    have htrace :
        LinearMap.toMatrix bm bm (cyclicTrace p τ W.toLin') =
          matrixCyclicTrace p A B W := by
      change LinearMap.toMatrix' (cyclicTrace p τ W.toLin') = _
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_toMatrix']
      simp only [matrixCyclicTrace, map_sum, Matrix.toLin'_mul, Matrix.toLin'_pow]
      rfl
    have hc₁ := LinearMap.toMatrix_comp bc bm bc π ((cyclicTrace p τ W.toLin').comp ι)
    have hc₂ := LinearMap.toMatrix_comp bc bm bm (cyclicTrace p τ W.toLin') ι
    rw [hc₂, htrace] at hc₁
    have hz := congrArg (LinearMap.toMatrix bc bc) (hkill W.toLin')
    exact (Matrix.mul_assoc L (matrixCyclicTrace p A B W) R).trans
      (hc₁.symm.trans (hz.trans (map_zero _)))
  · intro W
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end AsymptoticSierksma
end
end PortMatrixCompression

/-! ### MatrixNormalization -/
section PortMatrixNormalization
/-! An invariant nonsingular Gram matrix identifies bilinear forms with
endomorphisms. Congruence under translation becomes conjugation under this
single linear identification. -/


noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Left multiplication by the inverse reference Gram matrix. -/
def normalizeMatrix (A : Matrix n n F) : Matrix n n F →ₗ[F] Matrix n n F :=
  mulLeftLinearMap n F A⁻¹

@[simp] theorem normalizeMatrix_apply (A W : Matrix n n F) :
    normalizeMatrix A W = A⁻¹ * W := rfl

/-- The reference form itself is sent to the identity. -/
theorem normalizeMatrix_reference (A : Matrix n n F) (hA : IsUnit A) :
    normalizeMatrix A A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

/-- The normalization is one linear map for every word and every error term. -/
theorem normalizeMatrix_add (A W U : Matrix n n F) :
    normalizeMatrix A (W+U) = normalizeMatrix A W + normalizeMatrix A U :=
  (normalizeMatrix A).map_add W U

theorem normalizeMatrix_smul (A W : Matrix n n F) (c : F) :
    normalizeMatrix A (c • W) = c • normalizeMatrix A W :=
  (normalizeMatrix A).map_smul c W

/-- Invariance of the reference form gives the intertwining identity needed
to turn congruence into conjugation. -/
theorem inverse_gram_intertwines (A T : Matrix n n F)
    (hA : IsUnit A) (hT : IsUnit T)
    (hInv : T.transpose * A * T = A) :
    A⁻¹ * T.transpose = T⁻¹ * A⁻¹ := by
  have hAi : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hiA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hTi : T * T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hTi' : T * (T⁻¹ * A⁻¹) = A⁻¹ := by
    rw [← Matrix.mul_assoc, hTi, Matrix.one_mul]
  have h := congrArg (fun W => A⁻¹ * W * (T⁻¹ * A⁻¹)) hInv
  simpa only [Matrix.mul_assoc, hTi', hAi, hiA, Matrix.one_mul, Matrix.mul_one] using h

/-- Congruence by an isometry becomes conjugation after normalization. -/
theorem normalizeMatrix_conjugate (A T W : Matrix n n F)
    (hA : IsUnit A) (hT : IsUnit T)
    (hInv : T.transpose * A * T = A) :
    normalizeMatrix A (T.transpose * W * T) =
      T⁻¹ * normalizeMatrix A W * T := by
  simp only [normalizeMatrix_apply]
  rw [← Matrix.mul_assoc A⁻¹, ← Matrix.mul_assoc A⁻¹,
    inverse_gram_intertwines A T hA hT hInv]
  simp only [Matrix.mul_assoc]

/-- All powers preserve the same reference form. -/
theorem gram_invariant_pow (A T : Matrix n n F)
    (hInv : T.transpose * A * T = A) (j : ℕ) :
    (T^j).transpose * A * T^j = A := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Matrix.transpose_mul]
    calc
      _ = T.transpose * ((T^j).transpose * A * T^j) * T := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [ih, hInv]

/-- An entire cyclic congruence sum becomes the same cyclic conjugate sum.
The statement is uniform in the number of summands and can therefore be used
on any tensor factor. -/
theorem normalizeMatrix_cyclic_sum (A T W : Matrix n n F) (q : ℕ)
    (hA : IsUnit A) (hT : IsUnit T)
    (hInv : T.transpose * A * T = A) :
    normalizeMatrix A (∑ j ∈ Finset.range q, (T^j).transpose * W * T^j) =
      ∑ j ∈ Finset.range q, (T⁻¹)^j * normalizeMatrix A W * T^j := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [normalizeMatrix_conjugate A (T^j) W hA (hT.pow j)
    (gram_invariant_pow A T hInv j), ← Matrix.inv_pow']

end AsymptoticSierksma
end
end PortMatrixNormalization

/-! ### WordRank -/
section PortWordRank
open scoped BigOperators
namespace AsymptoticSierksma

/-- Exponents of a polynomial in `2*k` variables, grouped into pairs,
with degree less than `(p-1)/2` in each variable. -/
abbrev WordExponent (p k : ℕ) := (Fin k × Fin 2) → Fin ((p - 1) / 2)

/-- The monomial evaluation vector at a word of `2*k` colors. -/
def wordEvaluation (p k : ℕ) (x : Fin k × Fin 2 → ZMod p) :
    WordExponent p k → ZMod p :=
  fun e => ∏ i, x i ^ (e i).val

/-- Product of the Appendix A linear weights, one for each color pair. -/
def wordWeight (p k : ℕ) (x : Fin k × Fin 2 → ZMod p) : ZMod p :=
  ∏ i, (x (i, 0) - x (i, 1) + 1)

/-- Matrix of the actual single-word bilinear form in the monomial basis.
The reference pairing is a sum of these matrices over increasing pairs. -/
def wordMatrix (p k : ℕ) (x : Fin k × Fin 2 → ZMod p) :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  fun e f => wordWeight p k x * wordEvaluation p k x e * wordEvaluation p k x f

/-- Every individual word contributes a matrix of rank at most one, uniformly
in the number of pairs and the prime. No evaluation or sample-prime oracle is used. -/
theorem wordMatrix_rank_le_one (p k : ℕ) [Fact p.Prime]
    (x : Fin k × Fin 2 → ZMod p) : (wordMatrix p k x).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le
    (fun e => wordWeight p k x * wordEvaluation p k x e) (wordEvaluation p k x)

/-- Arbitrary left and right compression cannot increase a word's rank. This
also covers conversion of the reference bilinear form to an endomorphism. -/
theorem compressed_wordMatrix_rank_le_one (p k : ℕ) [Fact p.Prime]
    {ι : Type*} [Fintype ι] (x : Fin k × Fin 2 → ZMod p)
    (L : Matrix ι (WordExponent p k) (ZMod p))
    (R : Matrix (WordExponent p k) ι (ZMod p)) :
    (L * wordMatrix p k x * R).rank ≤ 1 := by
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (wordMatrix_rank_le_one p k x))

end AsymptoticSierksma
end PortWordRank

/-! ### PowerSums -/
section PortPowerSums
open scoped BigOperators
open Polynomial

namespace AsymptoticSierksma

/-- Finite-field power sums below the first nonzero exponent. -/
theorem sum_pow_lt (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p - 1) :
    (∑ x : ZMod p, x ^ i) = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  simpa using hi

/-- The first nonzero finite-field power sum is minus one. -/
theorem sum_pow_pred (p : ℕ) [Fact p.Prime] :
    (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  simp_rw [ZMod.pow_card_sub_one]
  calc
    _ = ∑ x : ZMod p, ((1 : ZMod p) - if x = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : x = 0 <;> simp [h]
    _ = -1 := by rw [Finset.sum_sub_distrib]; simp

/-- Summing a polynomial below degree `p - 1` over the prime field gives zero. -/
theorem sum_eval_eq_zero (p : ℕ) [Fact p.Prime] (h : Polynomial (ZMod p))
    (hh : h.natDegree < p - 1) : (∑ x : ZMod p, h.eval x) = 0 := by
  simp_rw [h.eval_eq_sum_range]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum, sum_pow_lt p i (lt_of_le_of_lt (by simpa using hi) hh), mul_zero]

/-- Summing a polynomial of degree at most `p - 1` extracts its leading possible
coefficient with a minus sign. This includes zero and constant polynomials. -/
theorem sum_eval_eq_neg_coeff (p : ℕ) [Fact p.Prime] (h : Polynomial (ZMod p))
    (hh : h.natDegree ≤ p - 1) :
    (∑ x : ZMod p, h.eval x) = -h.coeff (p - 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdeg : h.natDegree < p := by omega
  simp_rw [h.eval_eq_sum_range' hdeg]
  rw [Finset.sum_comm]
  have hsplit : p = (p - 1) + 1 := by omega
  rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hsplit],
    Finset.sum_range_succ]
  have hz : (∑ i ∈ Finset.range (p - 1), ∑ x : ZMod p, h.coeff i * x ^ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.mul_sum, sum_pow_lt p i (Finset.mem_range.mp hi), mul_zero]
  rw [hz, zero_add, ← Finset.mul_sum, sum_pow_pred]
  simp

/-- Appendix A's finite-field extraction formula, in the slightly more general
form with any constant `c` in the linear weight. -/
theorem weighted_sum_eval (p : ℕ) [Fact p.Prime] (hp : 2 ≤ p)
    (c : ZMod p) (h : Polynomial (ZMod p)) (hh : h.natDegree ≤ p - 2) :
    (∑ x : ZMod p, (x + c) * h.eval x) = -h.coeff (p - 2) := by
  have hh' : h.natDegree < p - 1 := by omega
  have hdeg : (Polynomial.X * h).natDegree ≤ p - 1 := by
    calc
      (Polynomial.X * h).natDegree ≤ Polynomial.X.natDegree + h.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ p - 1 := by simp only [Polynomial.natDegree_X]; omega
  have hs := sum_eval_eq_neg_coeff p (Polynomial.X * h) hdeg
  have hs0 := sum_eval_eq_zero p h hh'
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hs
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs0, mul_zero, add_zero, hs]
  congr 1
  have he : p - 1 = (p - 2) + 1 := by omega
  rw [he, Polynomial.coeff_X_mul]

/-- The weighted sum vanishes in the degree range used to make the pairing
well-defined on the color quotient. -/
theorem weighted_sum_eval_eq_zero (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (c : ZMod p) (h : Polynomial (ZMod p)) (hh : h.natDegree ≤ p - 3) :
    (∑ x : ZMod p, (x + c) * h.eval x) = 0 := by
  rw [weighted_sum_eval p (by omega) c h (by omega)]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Moving the cut of an ordered cyclic pair sum by one leaves it unchanged
when the row and column sums at the moved color agree. In applications both
sums are zero. The kernel need not be symmetric. -/
theorem ordered_pair_sum_rotate {R : Type*} [AddCommGroup R] (n : ℕ)
    (f : Fin (n + 1) → Fin (n + 1) → R)
    (h : (∑ j, f 0 j) = ∑ i, f i 0) :
    (∑ i, ∑ j, if i < j then f (finRotate (n + 1) i) (finRotate (n + 1) j) else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
  have hrot (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  have hs : (∑ j : Fin n, f 0 j.succ) = ∑ i : Fin n, f i.succ 0 := by
    simpa only [Fin.sum_univ_succ, add_left_cancel_iff] using h
  have hlast (i : Fin n) : ¬Fin.last n < i.castSucc := not_lt.mpr (Fin.le_last _)
  conv_lhs =>
    simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_last, ite_true,
      hlast, lt_self_iff_false, ite_false, finRotate_last, hrot,
      Fin.castSucc_lt_castSucc_iff, Finset.sum_const_zero, add_zero]
  conv_rhs =>
    simp only [Fin.sum_univ_succ, Fin.succ_pos, ite_true, Fin.not_lt_zero, ite_false,
      Fin.succ_lt_succ_iff, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_add_distrib, hs]
  abel

end AsymptoticSierksma

namespace AsymptoticSierksma

/-- Weighted monomials below the extraction degree sum to zero. -/
theorem weighted_sum_monomial_eq_zero (p : ℕ) [Fact p.Prime]
    (c : ZMod p) (k : ℕ) (hk : k + 1 < p - 1) :
    (∑ x : ZMod p, (x + c) * x ^ k) = 0 := by
  simp_rw [add_mul, ← pow_succ']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pow_lt p (k + 1) hk, sum_pow_lt p k (by omega)]
  simp

/-- A bilinear weighted power sum; the degree bound is uniform in `p`. -/
theorem weighted_sum_poly_product (p : ℕ) [Fact p.Prime]
    (m n : ℕ) (hmn : m + n ≤ p - 1) (c : ZMod p)
    (u : Fin m → ZMod p) (v : Fin n → ZMod p) :
    (∑ x : ZMod p, (x + c) * (∑ i, u i * x ^ i.val) *
      (∑ j, v j * x ^ j.val)) = 0 := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hdeg : i.val + j.val + 1 < p - 1 := by omega
  calc
    _ = (u j * v i) * ∑ x : ZMod p, (x + c) * x ^ (i.val + j.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [pow_add]
      ring
    _ = 0 := by rw [weighted_sum_monomial_eq_zero p c _ hdeg, mul_zero]

/-- Evaluation as a univariate polynomial in the first coordinate. -/
theorem evalBox_sum_first (p : ℕ) (P : PolyBox p) (x y : ZMod p) :
    evalBox p P x y = ∑ i, (∑ j, P (i, j) * y ^ j.val) * x ^ i.val := by
  simp only [evalBox, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Evaluation as a univariate polynomial in the second coordinate. -/
theorem evalBox_sum_second (p : ℕ) (P : PolyBox p) (x y : ZMod p) :
    evalBox p P x y = ∑ j, (∑ i, P (i, j) * x ^ i.val) * y ^ j.val := by
  simp only [evalBox, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Summing the Appendix A rank-one form in its first color gives zero. -/
theorem pairing_sum_first_color (p : ℕ) [Fact p.Prime]
    (P Q : PolyBox p) (y : ZMod p) :
    (∑ x : ZMod p, (x - y + 1) * evalBox p P x y * evalBox p Q x y) = 0 := by
  simp_rw [evalBox_sum_first]
  have h := weighted_sum_poly_product p ((p - 1) / 2) ((p - 1) / 2)
    (by omega) (-y + 1) (fun i => ∑ j, P (i,j) * y ^ j.val)
    (fun i => ∑ j, Q (i,j) * y ^ j.val)
  simpa only [sub_eq_add_neg, add_assoc] using h

/-- Summing the Appendix A rank-one form in its second color gives zero. -/
theorem pairing_sum_second_color (p : ℕ) [Fact p.Prime]
    (P Q : PolyBox p) (x : ZMod p) :
    (∑ y : ZMod p, (x - y + 1) * evalBox p P x y * evalBox p Q x y) = 0 := by
  simp_rw [evalBox_sum_second]
  have h := weighted_sum_poly_product p ((p - 1) / 2) ((p - 1) / 2)
    (by omega) (-x - 1) (fun j => ∑ i, P (i,j) * x ^ i.val)
    (fun j => ∑ i, Q (i,j) * x ^ i.val)
  calc
    _ = -(∑ y : ZMod p, (y + (-x - 1)) * (∑ j, (∑ i, P (i,j) * x ^ i.val) * y ^ j.val) *
      (∑ j, (∑ i, Q (i,j) * x ^ i.val) * y ^ j.val)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = 0 := by rw [h, neg_zero]

end AsymptoticSierksma
end PortPowerSums

/-! ### WordDescent -/
section PortWordDescent
open scoped BigOperators
namespace AsymptoticSierksma

/-- Extract one color coordinate from a monomial evaluation. -/
theorem wordEvaluation_update (p k : ℕ) (w : Fin k × Fin 2 → ZMod p)
    (i : Fin k × Fin 2) (x : ZMod p) (e : WordExponent p k) :
    wordEvaluation p k (Function.update w i x) e =
      (∏ j ∈ Finset.univ.erase i, w j ^ (e j).val) * x ^ (e i).val := by
  classical
  unfold wordEvaluation
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
  rw [Function.update_of_ne hj]

/-- Extract the weight factor involving the changed color. -/
theorem wordWeight_update (p k : ℕ) (w : Fin k × Fin 2 → ZMod p)
    (i : Fin k) (b : Fin 2) (x : ZMod p) :
    wordWeight p k (Function.update w (i,b) x) =
      (∏ j ∈ Finset.univ.erase i, (w (j,0) - w (j,1) + 1)) *
        (Function.update w (i,b) x (i,0) - Function.update w (i,b) x (i,1) + 1) := by
  classical
  unfold wordWeight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne, hji]

/-- The actual word-matrix evaluation kills the sum of the colors in any
coordinate. Consequently it descends to the tensor power of the color quotient. -/
theorem wordMatrix_sum_update_eq_zero (p k : ℕ) [Fact p.Prime]
    (w : Fin k × Fin 2 → ZMod p) (i : Fin k × Fin 2) :
    (∑ x : ZMod p, wordMatrix p k (Function.update w i x)) = 0 := by
  classical
  ext e f
  simp only [Matrix.sum_apply, Matrix.zero_apply, wordMatrix]
  obtain ⟨i,b⟩ := i
  have hdeg : (e (i,b)).val + (f (i,b)).val + 1 < p - 1 := by
    have he := (e (i,b)).isLt
    have hf := (f (i,b)).isLt
    omega
  simp_rw [wordWeight_update, wordEvaluation_update]
  let C : ZMod p := (∏ j ∈ Finset.univ.erase i, (w (j,0) - w (j,1) + 1)) *
    (∏ j ∈ Finset.univ.erase (i,b), w j ^ (e j).val) *
    (∏ j ∈ Finset.univ.erase (i,b), w j ^ (f j).val)
  fin_cases b
  · have h := weighted_sum_monomial_eq_zero p (-w (i,1) + 1)
      ((e (i,0)).val + (f (i,0)).val) hdeg
    calc
      _ = C * ∑ x : ZMod p, (x + (-w (i,1) + 1)) *
          x ^ ((e (i,0)).val + (f (i,0)).val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [C, pow_add, Function.update_apply, Prod.mk.injEq, true_and, Fin.ext_iff]
        norm_num at *
        ring
      _ = 0 := by rw [h, mul_zero]
  · have h := weighted_sum_monomial_eq_zero p (-w (i,0) - 1)
      ((e (i,1)).val + (f (i,1)).val) hdeg
    calc
      _ = -C * ∑ x : ZMod p, (x + (-w (i,0) - 1)) *
          x ^ ((e (i,1)).val + (f (i,1)).val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [C, pow_add, Function.update_apply, Prod.mk.injEq, true_and, Fin.ext_iff]
        norm_num at *
        ring
      _ = 0 := by rw [h, mul_zero]

end AsymptoticSierksma
end PortWordDescent

/-! ### Pairing -/
section PortPairing
noncomputable section
open scoped BigOperators
open Polynomial
namespace AsymptoticSierksma

/-- The coefficient-vector evaluator is ordinary univariate polynomial evaluation. -/
theorem eval_ofFn_sum {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (v : Fin n → K) (x : K) :
    (Polynomial.ofFn n v).eval x = ∑ i : Fin n, v i * x ^ i.val := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- Coefficient vectors of degree below the field size are determined by evaluations. -/
theorem coeffs_eq_zero_of_eval_eq_zero (p n : ℕ) [Fact p.Prime]
    (hn : n ≤ p) (v : Fin n → ZMod p)
    (hv : ∀ x : ZMod p, ∑ i : Fin n, v i * x ^ i.val = 0) : v = 0 := by
  classical
  by_cases hn0 : n = 0
  · subst n
    ext i
    exact Fin.elim0 i
  have hp : Polynomial.ofFn n v = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (Polynomial.ofFn n v) Function.injective_id
    · intro x
      simpa [eval_ofFn_sum] using hv x
    · simpa using (Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hn0) v).trans_le hn
  apply Polynomial.injective_ofFn n
  simpa using hp

/-- Bivariate bounded-degree polynomials are determined by their values on the grid. -/
theorem evalBox_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun P : PolyBox p => evalBox p P) := by
  classical
  intro P Q hPQ
  have ha : (p - 1) / 2 ≤ p := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hcoeff (y : ZMod p) :
      (fun i : Fin ((p - 1) / 2) =>
        ∑ j : Fin ((p - 1) / 2), (P (i,j) - Q (i,j)) * y ^ j.val) = 0 := by
    apply coeffs_eq_zero_of_eval_eq_zero p _ ha
    intro x
    have hxy := congrFun (congrFun hPQ x) y
    simp only [evalBox] at hxy
    calc
      _ = evalBox p P x y - evalBox p Q x y := by
        simp only [evalBox, Finset.sum_mul, Finset.sum_sub_distrib, sub_mul]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
        all_goals apply Finset.sum_congr rfl; intro j hj; ring
      _ = 0 := sub_eq_zero.mpr hxy
  ext ij
  obtain ⟨i,j⟩ := ij
  have hrow : (fun j : Fin ((p - 1) / 2) => P (i,j) - Q (i,j)) = 0 := by
    apply coeffs_eq_zero_of_eval_eq_zero p _ ha
    intro y
    exact congrFun (hcoeff y) i
  exact sub_eq_zero.mp (congrFun hrow j)

@[simp] theorem evalBox_zero (p : ℕ) (x y : ZMod p) :
    evalBox p 0 x y = 0 := by simp [evalBox]

@[simp] theorem evalBox_add (p : ℕ) (P Q : PolyBox p) (x y : ZMod p) :
    evalBox p (P + Q) x y = evalBox p P x y + evalBox p Q x y := by
  simp [evalBox, add_mul, Finset.sum_add_distrib]

@[simp] theorem evalBox_smul (p : ℕ) (c : ZMod p) (P : PolyBox p) (x y : ZMod p) :
    evalBox p (c • P) x y = c * evalBox p P x y := by
  simp [evalBox, Finset.mul_sum, mul_assoc]

/-- Translation of an ordinary coefficient vector, implemented using polynomial Taylor expansion. -/
def shiftCoeffs {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (c : K) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  (Polynomial.toFn n).comp ((Polynomial.taylor c).comp (Polynomial.ofFn n))

@[simp] theorem ofFn_shiftCoeffs {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (c : K)
    (v : Fin n → K) :
    Polynomial.ofFn n (shiftCoeffs n c v) = Polynomial.taylor c (Polynomial.ofFn n v) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [shiftCoeffs]
  · apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
    simpa using Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hn) v

@[simp] theorem eval_shiftCoeffs {K : Type*} [Field K] [DecidableEq K] (n : ℕ) (c : K)
    (v : Fin n → K) (x : K) :
    (∑ i : Fin n, shiftCoeffs n c v i * x ^ i.val) =
      ∑ i : Fin n, v i * (x + c) ^ i.val := by
  rw [← eval_ofFn_sum, ofFn_shiftCoeffs, Polynomial.taylor_eval, eval_ofFn_sum]

/-- Translate both variables by the same field element. -/
def translateBox (p : ℕ) [Fact p.Prime] (c : ZMod p) (P : PolyBox p) : PolyBox p :=
  fun ij => shiftCoeffs ((p - 1) / 2) c
    (fun i => shiftCoeffs ((p - 1) / 2) c (fun j => P (i,j)) ij.2) ij.1

/-- Translation of coefficients has the expected evaluation. -/
theorem eval_translateBox (p : ℕ) [Fact p.Prime] (c : ZMod p) (P : PolyBox p) (x y : ZMod p) :
    evalBox p (translateBox p c P) x y = evalBox p P (x+c) (y+c) := by
  classical
  simp only [evalBox, translateBox]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, eval_shiftCoeffs, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin ((p - 1) / 2), (x+c)^i.val *
      (∑ j : Fin ((p - 1) / 2),
        shiftCoeffs ((p-1)/2) c (fun j => P (i,j)) j * y^j.val) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp_rw [eval_shiftCoeffs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- A nonzero invariant subspace of a nilpotent map contains a nonzero kernel vector. -/
theorem exists_nonzero_mem_ker_of_nilpotent
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : M →ₗ[K] M) (S : Submodule K M)
    (hS : ∀ x ∈ S, T x ∈ S)
    (n : ℕ) (v : M) (hv : v ∈ S) (hv0 : v ≠ 0) (hn : (T^n) v = 0) :
    ∃ w : M, w ∈ S ∧ w ≠ 0 ∧ T w = 0 := by
  induction n generalizing v with
  | zero => simpa using hv0 hn
  | succ n ih =>
    by_cases hTv : T v = 0
    · exact ⟨v, hv, hv0, hTv⟩
    · apply ih (T v) (hS v hv) hTv
      simpa [pow_succ, Module.End.mul_apply] using hn

end AsymptoticSierksma
end
end PortPairing

/-! ### TensorMatrix -/
section PortTensorMatrix
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Tensor product matrix in the product basis, indexed by functions. -/
def tensorMatrix {F ι α : Type*} [CommSemiring F] [Fintype ι]
    (A : Matrix α α F) : Matrix (ι → α) (ι → α) F :=
  fun e f => ∏ i, A (e i) (f i)

theorem tensorMatrix_mul {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (A B : Matrix α α F) :
    tensorMatrix (ι := ι) (A * B) = tensorMatrix (ι := ι) A * tensorMatrix (ι := ι) B := by
  ext e f
  simp only [tensorMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro g hg
  exact Finset.prod_mul_distrib

@[simp] theorem tensorMatrix_one {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [DecidableEq α] :
    tensorMatrix (ι := ι) (1 : Matrix α α F) = 1 := by
  ext e f
  classical
  simp only [tensorMatrix, Matrix.one_apply]
  by_cases h : e = f
  · subst f
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

/-- Tensoring an explicit inverse gives an inverse in every number of factors. -/
theorem tensorMatrix_mul_inverse {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A B : Matrix α α F) (hAB : A * B = 1) :
    tensorMatrix (ι := ι) A * tensorMatrix (ι := ι) B = 1 := by
  rw [← tensorMatrix_mul, hAB, tensorMatrix_one]

theorem tensorMatrix_isUnit {F ι α : Type*} [CommRing F]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A : Matrix α α F) (hA : IsUnit A) :
    IsUnit (tensorMatrix (ι := ι) A) := by
  obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp hA
  exact isUnit_iff_exists_inv.mpr
    ⟨tensorMatrix (ι := ι) B, tensorMatrix_mul_inverse A B hB⟩

end AsymptoticSierksma
end
end PortTensorMatrix

/-! ### WordTranslation -/
section PortWordTranslation
noncomputable section
open scoped BigOperators Matrix
namespace AsymptoticSierksma

/-- The univariate translation matrices form the additive translation action. -/
theorem shiftCoeffs_add {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (c d : K) :
    shiftCoeffs n (c + d) = shiftCoeffs n c * shiftCoeffs n d := by
  apply LinearMap.ext
  intro v
  funext i
  have he : shiftCoeffs n (c+d) v = shiftCoeffs n c (shiftCoeffs n d v) := by
    apply Polynomial.injective_ofFn n
    simp only [ofFn_shiftCoeffs, Polynomial.taylor_taylor]
  exact congrFun he i

@[simp] theorem shiftCoeffs_zero {K : Type*} [Field K] [DecidableEq K] (n : ℕ) :
    shiftCoeffs n (0 : K) = 1 := by
  apply LinearMap.ext
  intro v
  funext i
  have he : shiftCoeffs n (0 : K) v = v := by
    apply Polynomial.injective_ofFn n
    simp
  exact congrFun he i

/-- The matrix of simultaneous translation on bounded multivariate polynomials.
Columns are the translated monomials, in the actual `WordExponent` basis. -/
def wordTranslationMatrix (p k : ℕ) [Fact p.Prime] (c : ZMod p) :
    Matrix (WordExponent p k) (WordExponent p k) (ZMod p) :=
  tensorMatrix (ι := Fin k × Fin 2)
    (LinearMap.toMatrix' (shiftCoeffs ((p-1)/2) c))

@[simp] theorem wordTranslationMatrix_zero (p k : ℕ) [Fact p.Prime] :
    wordTranslationMatrix p k 0 = 1 := by
  simp [wordTranslationMatrix, shiftCoeffs_zero, LinearMap.toMatrix'_one]

theorem wordTranslationMatrix_add (p k : ℕ) [Fact p.Prime] (c d : ZMod p) :
    wordTranslationMatrix p k (c+d) =
      wordTranslationMatrix p k c * wordTranslationMatrix p k d := by
  simp only [wordTranslationMatrix, shiftCoeffs_add, LinearMap.toMatrix'_mul, tensorMatrix_mul]

theorem wordTranslationMatrix_one_pow (p k n : ℕ) [Fact p.Prime] :
    wordTranslationMatrix p k 1 ^ n = wordTranslationMatrix p k (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, wordTranslationMatrix_add]

@[simp] theorem wordTranslationMatrix_one_pow_prime (p k : ℕ) [Fact p.Prime] :
    wordTranslationMatrix p k 1 ^ p = 1 := by
  simp [wordTranslationMatrix_one_pow]

/-- A translated monomial evaluated at `x` is the corresponding matrix column
paired with the original monomial evaluation vector. -/
theorem shift_matrix_evaluation {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (c x : K) (j : Fin n) :
    (x+c)^j.val = ∑ i : Fin n,
      (LinearMap.toMatrix' (shiftCoeffs n c)) i j * x ^ i.val := by
  symm
  simpa only [LinearMap.toMatrix'_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    eval_shiftCoeffs n c (Pi.single j 1) x

/-- Covariance of the monomial evaluation vector for any number of pairs. -/
theorem wordEvaluation_translate (p k : ℕ) [Fact p.Prime]
    (c : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    wordEvaluation p k (fun i => w i + c) =
      (wordTranslationMatrix p k c).transpose *ᵥ wordEvaluation p k w := by
  funext e
  simp only [wordEvaluation, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    wordTranslationMatrix, tensorMatrix]
  simp_rw [shift_matrix_evaluation ((p-1)/2) c]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact Finset.prod_mul_distrib

/-- The linear pair weights are unchanged by simultaneous translation. -/
theorem wordWeight_translate (p k : ℕ)
    (c : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    wordWeight p k (fun i => w i + c) = wordWeight p k w := by
  apply Finset.prod_congr rfl
  intro i hi
  simp only
  congr 1
  ring

/-- Exact matrix covariance of the actual word evaluation. -/
theorem wordMatrix_translate (p k : ℕ) [Fact p.Prime]
    (c : ZMod p) (w : Fin k × Fin 2 → ZMod p) :
    wordMatrix p k (fun i => w i + c) =
      (wordTranslationMatrix p k c).transpose * wordMatrix p k w *
        wordTranslationMatrix p k c := by
  ext e f
  simp only [wordMatrix, wordWeight_translate, wordEvaluation_translate,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  ring

end AsymptoticSierksma
end
end PortWordTranslation

/-! ### TensorSum -/
section PortTensorSum
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Distributing a tensor product over the finite sum in each factor. -/
theorem tensorMatrix_sum {F ι α β : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype β]
    (A : β → Matrix α α F) :
    tensorMatrix (ι := ι) (∑ c, A c) =
      ∑ w : ι → β, (fun e f => ∏ i, A (w i) (e i) (f i)) := by
  ext e f
  simp only [tensorMatrix, Matrix.sum_apply, Finset.sum_apply]
  change (∏ i : ι, ∑ c : β, A c (e i) (f i)) =
    ∑ w : ι → β, ∏ i : ι, A (w i) (e i) (f i)
  exact Fintype.prod_sum (fun i : ι => fun c : β => A c (e i) (f i))

/-- Group the exponents of `2*k` variables into their consecutive pairs. -/
def pairExponentEquiv (a k : ℕ) :
    ((Fin k × Fin 2) → Fin a) ≃ (Fin k → Fin a × Fin a) where
  toFun e i := (e (i, 0), e (i, 1))
  invFun e i := ![(e i.1).1, (e i.1).2] i.2
  left_inv e := by
    funext i
    rcases i with ⟨i,j⟩
    fin_cases j <;> rfl
  right_inv e := by
    funext i
    rfl

end AsymptoticSierksma
end
end PortTensorSum

/-! ### PairTensor -/
section PortPairTensor
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Matrix of one pair's weighted evaluation in the ordinary monomial basis. -/
def pairWordMatrix (p : ℕ) (x y : ZMod p) :
    Matrix (Fin ((p-1)/2) × Fin ((p-1)/2))
      (Fin ((p-1)/2) × Fin ((p-1)/2)) (ZMod p) :=
  fun e f => (x-y+1) * (x^e.1.val * y^e.2.val) * (x^f.1.val * y^f.2.val)

/-- Reference matrix, summed over the actual increasing residue pairs. -/
def pairReferenceMatrix (p : ℕ) :
    Matrix (Fin ((p-1)/2) × Fin ((p-1)/2))
      (Fin ((p-1)/2) × Fin ((p-1)/2)) (ZMod p) :=
  ∑ x : Fin p, ∑ y : Fin p,
    if x.val < y.val then pairWordMatrix p x.val y.val else 0

/-- A word form is exactly the product of its consecutive pair forms. -/
theorem wordMatrix_eq_product (p k : ℕ)
    (w : Fin k × Fin 2 → ZMod p) (e f : WordExponent p k) :
    wordMatrix p k w e f =
      ∏ i : Fin k, pairWordMatrix p (w (i,0)) (w (i,1))
        (e (i,0), e (i,1)) (f (i,0), f (i,1)) := by
  simp only [wordMatrix, wordWeight, wordEvaluation, pairWordMatrix,
    Fintype.prod_prod_type, Fin.prod_univ_two]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

end AsymptoticSierksma
end
end PortPairTensor

/-! ### Translation -/
section PortTranslation
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Simultaneous translation, as a linear endomorphism of the bounded polynomial box. -/
def translateLinear (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    Module.End (ZMod p) (PolyBox p) where
  toFun := translateBox p c
  map_add' P Q := by
    apply evalBox_injective p
    funext x y
    simp only [eval_translateBox, evalBox_add]
  map_smul' c P := by
    apply evalBox_injective p
    funext x y
    simp only [eval_translateBox, evalBox_smul, RingHom.id_apply]

@[simp] theorem translateLinear_apply (p : ℕ) [Fact p.Prime]
    (c : ZMod p) (P : PolyBox p) :
    translateLinear p c P = translateBox p c P := rfl

@[simp] theorem translateBox_zero (p : ℕ) [Fact p.Prime] (P : PolyBox p) :
    translateBox p 0 P = P := by
  apply evalBox_injective p
  funext x y
  simp [eval_translateBox]

theorem translateBox_add (p : ℕ) [Fact p.Prime] (c d : ZMod p) (P : PolyBox p) :
    translateBox p c (translateBox p d P) = translateBox p (c+d) P := by
  apply evalBox_injective p
  funext x y
  simp [eval_translateBox, add_assoc]

@[simp] theorem translateLinear_zero (p : ℕ) [Fact p.Prime] :
    translateLinear p 0 = 1 := by
  ext P i
  simp

theorem translateLinear_add (p : ℕ) [Fact p.Prime] (c d : ZMod p) :
    translateLinear p (c+d) = translateLinear p c * translateLinear p d := by
  ext P i
  simp [Module.End.mul_apply, translateBox_add]

theorem translateLinear_one_pow (p n : ℕ) [Fact p.Prime] :
    (translateLinear p 1)^n = translateLinear p (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, translateLinear_add]

@[simp] theorem translateLinear_one_pow_prime (p : ℕ) [Fact p.Prime] :
    (translateLinear p 1)^p = 1 := by
  simp [translateLinear_one_pow]

/-- The difference operator of simultaneous cyclic translation is nilpotent. -/
theorem translation_difference_pow (p : ℕ) [Fact p.Prime] :
    (translateLinear p 1 - 1)^p = 0 := by
  by_cases ha : (p - 1) / 2 = 0
  · ext P i
    exact Fin.elim0 (ha ▸ i.1)
  let : NeZero ((p - 1) / 2) := ⟨ha⟩
  let : CharP (Module.End (ZMod p) (PolyBox p)) p :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod p) (Module.End (ZMod p) (PolyBox p))).injective p
  rw [sub_pow_char_of_commute p (Commute.one_right _)]
  simp

/-- Invariance under the unit translation gives invariance under every field translation. -/
theorem translateBox_eq_self_of_one (p : ℕ) [Fact p.Prime] (P : PolyBox p)
    (hP : translateBox p 1 P = P) (c : ZMod p) :
    translateBox p c P = P := by
  have hn (n : ℕ) : ((translateLinear p 1)^n) P = P := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      exact hP
  simpa [translateLinear_one_pow] using hn c.val

/-- A fixed polynomial is a polynomial in the difference on the evaluation grid. -/
theorem evalBox_fixed_difference (p : ℕ) [Fact p.Prime] (P : PolyBox p)
    (hP : translateBox p 1 P = P) (x y : ZMod p) :
    evalBox p P x y = evalBox p P (x-y) 0 := by
  have h := congrArg (fun Q => evalBox p Q x y)
    (translateBox_eq_self_of_one p P hP (-y))
  simpa [eval_translateBox, sub_eq_add_neg] using h.symm

end AsymptoticSierksma
end
end PortTranslation

/-! ### Radical -/
section PortRadical
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

@[simp] theorem pairing_zero_left (p : ℕ) (Q : PolyBox p) :
    pairing p 0 Q = 0 := by simp [pairing]

theorem pairing_add_left (p : ℕ) (P R Q : PolyBox p) :
    pairing p (P+R) Q = pairing p P Q + pairing p R Q := by
  classical
  simp only [pairing, evalBox_add, mul_add, add_mul, ite_add_zero, Finset.sum_add_distrib]

theorem pairing_smul_left (p : ℕ) (c : ZMod p) (P Q : PolyBox p) :
    pairing p (c • P) Q = c * pairing p P Q := by
  classical
  simp only [pairing, evalBox_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> ring

theorem pairing_comm (p : ℕ) (P Q : PolyBox p) :
    pairing p P Q = pairing p Q P := by
  classical
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> ring

/-- The left radical of the actual weighted ordered-residue pairing. -/
def pairingRadical (p : ℕ) : Submodule (ZMod p) (PolyBox p) := by
  refine ⟨⟨⟨{ P | ∀ Q, pairing p P Q = 0 }, ?_⟩, ?_⟩, ?_⟩
  · intro P Q hP hQ R
    rw [pairing_add_left, hP R, hQ R, add_zero]
  · simp
  · intro c P hP Q
    rw [pairing_smul_left, hP Q, mul_zero]

/-- An invariant radical is stable under the translation difference. -/
theorem pairingRadical_difference_mem (p : ℕ) [Fact p.Prime]
    (hinv : ∀ P Q : PolyBox p,
      pairing p (translateBox p 1 P) (translateBox p 1 Q) = pairing p P Q)
    (P : PolyBox p) (hP : P ∈ pairingRadical p) :
    (translateLinear p 1 - 1) P ∈ pairingRadical p := by
  have htrans : translateBox p 1 P ∈ pairingRadical p := by
    intro Q
    have heq : translateBox p 1 (translateBox p (-1) Q) = Q := by
      rw [translateBox_add, add_neg_cancel, translateBox_zero]
    rw [← heq, hinv]
    exact hP _
  exact (pairingRadical p).sub_mem htrans hP

/-- Nilpotence reduces nondegeneracy to testing nonzero translation-fixed polynomials.
Both premises are explicit identities to be proved for the actual pairing. -/
theorem pairing_nondegenerate_of_fixed_test (p : ℕ) [Fact p.Prime]
    (hinv : ∀ P Q : PolyBox p,
      pairing p (translateBox p 1 P) (translateBox p 1 Q) = pairing p P Q)
    (htest : ∀ P : PolyBox p, P ≠ 0 → translateBox p 1 P = P →
      ∃ Q : PolyBox p, pairing p P Q ≠ 0) :
    ∀ P : PolyBox p, (∀ Q : PolyBox p, pairing p P Q = 0) → P = 0 := by
  intro P hP
  by_contra hP0
  obtain ⟨W, hW, hW0, hTW⟩ := exists_nonzero_mem_ker_of_nilpotent
    (translateLinear p 1 - 1) (pairingRadical p)
    (pairingRadical_difference_mem p hinv) p P hP hP0
    (by rw [translation_difference_pow]; rfl)
  have hfix : translateBox p 1 W = W := by
    simpa only [LinearMap.sub_apply, translateLinear_apply,
      Module.End.one_apply, sub_eq_zero] using hTW
  obtain ⟨Q, hQ⟩ := htest W hW0 hfix
  exact hQ (hW Q)

end AsymptoticSierksma
end
end PortRadical

/-! ### CutInvariance -/
section PortCutInvariance
open scoped BigOperators
open Fin.NatCast
namespace AsymptoticSierksma

/-- Changing from residue representatives to the prime field in a finite sum. -/
theorem sum_fin_eq_sum_zmod (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) :
    (∑ i : Fin p, f (i.val : ZMod p)) = ∑ x : ZMod p, f x := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (∑ i : Fin (n + 1), f (↑i.val : Fin (n + 1))) = ∑ x, f x
      simp only [Fin.cast_val_eq_self]
      rfl

/-- Adding one modulo `p` rotates the representatives used in the ordered sum. -/
theorem finRotate_cast (p : ℕ) [NeZero p] (i : Fin p) :
    ((finRotate p i).val : ZMod p) = (i.val : ZMod p) + 1 := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change ((↑(finRotate (n + 1) i).val : Fin (n + 1))) = (↑i.val : Fin (n + 1)) + 1
      simp only [Fin.cast_val_eq_self, finRotate_apply]


/-- The weighted pair sum is independent of a one-step cyclic change of cut.
This is the actual fixed-degree pairing, before choosing polynomial coordinates
for the translation operator. -/
theorem pairing_cut_invariance (p : ℕ) [Fact p.Prime] (P Q : PolyBox p) :
    (∑ x : Fin p, ∑ y : Fin p,
      if x.val < y.val then
        ((x.val : ZMod p) - y.val + 1) *
          evalBox p P (x.val + 1) (y.val + 1) *
          evalBox p Q (x.val + 1) (y.val + 1)
      else 0) = pairing p P Q := by
  let f : Fin p → Fin p → ZMod p := fun x y =>
    ((x.val : ZMod p) - y.val + 1) * evalBox p P x.val y.val * evalBox p Q x.val y.val
  have hcol (y : Fin p) : (∑ x, f x y) = 0 := by
    simp only [f]
    rw [sum_fin_eq_sum_zmod p (fun x => (x - y.val + 1) * evalBox p P x y.val * evalBox p Q x y.val)]
    exact pairing_sum_first_color p P Q y.val
  have hrow (x : Fin p) : (∑ y, f x y) = 0 := by
    simp only [f]
    rw [sum_fin_eq_sum_zmod p (fun y => (x.val - y + 1) * evalBox p P x.val y * evalBox p Q x.val y)]
    exact pairing_sum_second_color p P Q x.val
  have hrot : (∑ x, ∑ y, if x < y then f (finRotate p x) (finRotate p y) else 0) =
      ∑ x, ∑ y, if x < y then f x y else 0 := by
    cases p with
    | zero => exact (Nat.not_prime_zero (Fact.out : Nat.Prime 0)).elim
    | succ n => exact ordered_pair_sum_rotate n f (by rw [hrow, hcol])
  calc
    _ = ∑ x, ∑ y, if x < y then f (finRotate p x) (finRotate p y) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      simp only [f, finRotate_cast, Fin.lt_def]
      split_ifs <;> ring
    _ = pairing p P Q := hrot

end AsymptoticSierksma
end PortCutInvariance
