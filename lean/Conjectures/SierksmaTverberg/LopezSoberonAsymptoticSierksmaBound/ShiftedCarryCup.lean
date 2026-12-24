import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.BlockDecomposition
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.CutInvariance
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.OrderedJoinComplex
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.ScalarFusion
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.WordQuotient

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

/-! ### PolynomialJordanBlock -/
section PortPolynomialJordanBlock
/-!
# Polynomial quotient blocks in Jordan coordinates

The PID decomposition supplies quotients of `F[X]` by the span of `X^s`.
The reversed power basis of `AdjoinRoot (X^s)` identifies each such quotient
with `Fin s → F`, with scalar multiplication by `X` exactly the descending
nilpotent shift. The construction also includes the zero-size block.
-/


open Polynomial Module
namespace AsymptoticSierksma
variable (F : Type*) [Field F]

noncomputable def polynomialBlockBasis (s : ℕ) :
    Basis (Fin s) F (AdjoinRoot ((X : F[X])^s)) :=
  ((AdjoinRoot.powerBasis' (monic_X_pow s)).basis.reindex
    (finCongr (by simp))).reindex (Fin.revPerm)

lemma polynomialBlockBasis_apply (s : ℕ) (i : Fin s) :
    polynomialBlockBasis F s i = AdjoinRoot.root ((X : F[X])^s) ^ (s-1-i.val) := by
  simp only [polynomialBlockBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp
  congr 1
  omega

lemma polynomialBlock_root_pow (s : ℕ) :
    AdjoinRoot.root ((X : F[X])^s)^s = 0 := by
  rw [←AdjoinRoot.mk_X, ←map_pow, AdjoinRoot.mk_self]

noncomputable def adjoinRootBlockEquiv (s : ℕ) :
    AdjoinRoot ((X : F[X])^s) ≃ₗ[F] (Fin s → F) :=
  (polynomialBlockBasis F s).equivFun

lemma adjoinRootBlockEquiv_basis (s : ℕ) (i j : Fin s) :
    adjoinRootBlockEquiv F s (polynomialBlockBasis F s i) j = if i=j then 1 else 0 :=
  Basis.equivFun_self _ _ _

lemma root_mul_polynomialBlockBasis (s : ℕ) (i : Fin s) :
    AdjoinRoot.root ((X : F[X])^s) * polynomialBlockBasis F s i =
      if h : i.val=0 then 0 else polynomialBlockBasis F s ⟨i.val-1,by omega⟩ := by
  rw [polynomialBlockBasis_apply]
  split_ifs with hi
  · rw [←pow_succ',show s-1-i.val+1=s by omega,polynomialBlock_root_pow]
  · rw [polynomialBlockBasis_apply, ←pow_succ']
    congr 1
    simp only [Fin.val_mk]
    omega

lemma adjoinRootBlockEquiv_mul_root (s : ℕ) (z : AdjoinRoot ((X:F[X])^s)) :
    adjoinRootBlockEquiv F s (AdjoinRoot.root ((X:F[X])^s) * z) =
      shiftBy F s 1 (adjoinRootBlockEquiv F s z) := by
  have heq : (adjoinRootBlockEquiv F s).toLinearMap.comp
      (LinearMap.mulLeft F (AdjoinRoot.root ((X:F[X])^s))) =
      (shiftBy F s 1).comp (adjoinRootBlockEquiv F s).toLinearMap := by
    apply (polynomialBlockBasis F s).ext
    intro i
    ext j
    change adjoinRootBlockEquiv F s
      (AdjoinRoot.root ((X:F[X])^s) * polynomialBlockBasis F s i) j =
      (shiftBy F s 1 (adjoinRootBlockEquiv F s (polynomialBlockBasis F s i))) j
    rw [root_mul_polynomialBlockBasis]
    by_cases hi : i.val=0
    · simp only [hi,dite_true,map_zero,Pi.zero_apply]
      simp only [shiftBy,LinearMap.coe_mk,AddHom.coe_mk]
      split_ifs with hj
      · rw [adjoinRootBlockEquiv_basis]
        rw [ite_eq_right (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
      · rfl
    · simp only [hi,dite_false]
      rw [adjoinRootBlockEquiv_basis]
      simp only [shiftBy,LinearMap.coe_mk,AddHom.coe_mk]
      by_cases hj : j.val+1<s
      · simp only [hj,dite_true]
        rw [adjoinRootBlockEquiv_basis]
        simp only [Fin.ext_iff,Fin.val_mk]
        have he : i.val-1=j.val ↔ i.val=j.val+1 := by omega
        simp only [he]
      · simp only [hj,dite_false,Fin.ext_iff,Fin.val_mk]
        rw [ite_eq_right (by omega)]
  exact LinearMap.congr_fun heq z


/-- The module quotient and the root-adjoining quotient have the same elements;
this equivalence keeps their scalar structures explicit. -/
def quotientAdjoinRootEquiv (s : ℕ) :
    (F[X] ⧸ (Ideal.span {(X:F[X])^s})) ≃ₗ[F] AdjoinRoot ((X:F[X])^s) where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma quotientAdjoinRootEquiv_X_smul (s : ℕ)
    (z : F[X] ⧸ (Ideal.span {(X:F[X])^s})) :
    quotientAdjoinRootEquiv F s ((X:F[X]) • z) =
      AdjoinRoot.root ((X:F[X])^s) * quotientAdjoinRootEquiv F s z := by
  induction z using Quotient.inductionOn with
  | h q =>
    change AdjoinRoot.mk ((X:F[X])^s) (X*q) = _
    rw [map_mul,AdjoinRoot.mk_X]
    rfl

/-- The actual polynomial module quotient in descending Jordan coordinates. -/
noncomputable def polynomialBlockEquiv (s : ℕ) :
    (F[X] ⧸ Submodule.span F[X] {(X:F[X])^s}) ≃ₗ[F] (Fin s → F) :=
  (((Submodule.quotEquivOfEq
    (Submodule.span F[X] {(X:F[X])^s}) (Ideal.span {(X:F[X])^s})
    Ideal.submodule_span_eq).restrictScalars F).trans
      (quotientAdjoinRootEquiv F s)).trans (adjoinRootBlockEquiv F s)

/-- Multiplication by `X` becomes the proved descending nilpotent shift. -/
theorem polynomialBlockEquiv_smul_X (s : ℕ)
    (z : F[X] ⧸ Submodule.span F[X] {(X:F[X])^s}) :
    polynomialBlockEquiv F s ((X:F[X]) • z) =
      shiftBy F s 1 (polynomialBlockEquiv F s z) := by
  unfold polynomialBlockEquiv
  simp only [LinearEquiv.trans_apply,LinearEquiv.restrictScalars_apply]
  rw [map_smul, quotientAdjoinRootEquiv_X_smul, adjoinRootBlockEquiv_mul_root]

end AsymptoticSierksma
end PortPolynomialJordanBlock

/-! ### JordanExistence -/
section PortJordanExistence
/-!
# Existence of finite nilpotent Jordan decompositions

The existing PID primary-decomposition theorem is applied to the polynomial
module defined by the nilpotent endomorphism. Each polynomial quotient is
then identified with the explicit descending Jordan shift.
-/


noncomputable section
open Polynomial Module LinearMap
open scoped DirectSum
namespace AsymptoticSierksma
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma exists_polynomial_primary_decomposition (T : Module.End F V) (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ),
      Nonempty ((Module.AEval' T) ≃ₗ[F[X]]
        (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)})) := by
  classical
  have htor : Module.IsTorsion' (Module.AEval' T) (Submonoid.powers (X : F[X])) := by
    rw [Submodule.isTorsion'_powers_iff]
    intro x
    refine ⟨p, ?_⟩
    obtain ⟨v,rfl⟩ := (Module.AEval'.of T).surjective x
    rw [Module.AEval'.X_pow_smul_of, hp]
    simp
  obtain ⟨d,sizes,⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition
    (Polynomial.irreducible_X (R := F)) htor
  exact ⟨d,sizes,⟨e.trans (DFinsupp.linearEquivFunOnFintype (R := F[X]))⟩⟩

omit [FiniteDimensional F V] in
lemma polynomial_primary_sizes_le (T : Module.End F V) (p : ℕ) (hp : T^p=0)
    (d : ℕ) (sizes : Fin d → ℕ)
    (e : (Module.AEval' T) ≃ₗ[F[X]]
      (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)})) :
    ∀ i, sizes i ≤ p := by
  classical
  have hX (x : Module.AEval' T) : (X : F[X])^p • x = 0 := by
    obtain ⟨v,rfl⟩ := (Module.AEval'.of T).surjective x
    rw [Module.AEval'.X_pow_smul_of, hp]
    simp
  intro i
  let y : ∀ j : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes j)} :=
    Pi.single i (Submodule.Quotient.mk (1 : F[X]))
  obtain ⟨x,hx⟩ := e.surjective y
  have hy : (X : F[X])^p • y = 0 := by
    rw [←hx, ←e.map_smul, hX, map_zero]
  have hyi := congrFun hy i
  change (X : F[X])^p • y i = 0 at hyi
  dsimp [y] at hyi
  simp only [Pi.single_eq_same] at hyi
  change (Submodule.Quotient.mk ((X : F[X])^p • (1 : F[X])) :
    F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)}) = 0 at hyi
  rw [smul_eq_mul,mul_one,Submodule.Quotient.mk_eq_zero] at hyi
  rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hyi
  have hd := Polynomial.natDegree_le_of_dvd hyi (pow_ne_zero p (X_ne_zero (R := F)))
  simpa using hd

/-- Every bounded nilpotent operator has a finite primary decomposition with
all cyclic lengths bounded by the nilpotence exponent. -/
theorem exists_bounded_polynomial_primary_decomposition (T : Module.End F V)
    (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ), (∀ i, sizes i ≤ p) ∧
      Nonempty ((Module.AEval' T) ≃ₗ[F[X]]
        (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)})) := by
  obtain ⟨d,sizes,⟨e⟩⟩ := exists_polynomial_primary_decomposition T p hp
  exact ⟨d,sizes,polynomial_primary_sizes_le T p hp d sizes e,⟨e⟩⟩

/-- The primary decomposition as an ordinary linear equivalence, exposing
intertwining with scalar multiplication by `X` in each quotient. -/
theorem exists_bounded_primary_intertwiner (T : Module.End F V)
    (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ), (∀ i, sizes i ≤ p) ∧
      ∃ e : V ≃ₗ[F] (∀ i : Fin d, F[X] ⧸ Submodule.span F[X] {(X : F[X])^(sizes i)}),
        ∀ x, e (T x) = (X : F[X]) • e x := by
  obtain ⟨d,sizes,hs,⟨e⟩⟩ := exists_bounded_polynomial_primary_decomposition T p hp
  refine ⟨d,sizes,hs,(Module.AEval'.of T).trans (e.restrictScalars F), ?_⟩
  intro x
  change e (Module.AEval'.of T (T x)) = (X : F[X]) • e (Module.AEval'.of T x)
  rw [←Module.AEval'.X_smul_of, e.map_smul]

/-- Every finite-dimensional bounded nilpotent operator is similar to a finite
product of explicit nilpotent shifts, all of size at most the bound. -/
theorem exists_jordan_decomposition (T : Module.End F V)
    (p : ℕ) (hp : T^p=0) :
    ∃ (d : ℕ) (sizes : Fin d → ℕ), (∀ i, sizes i ≤ p) ∧
      ∃ e : V ≃ₗ[F] (∀ i : Fin d, Fin (sizes i) → F),
        e.toLinearMap.comp T =
          (LinearMap.piMap (fun i => shiftBy F (sizes i) 1)).comp e.toLinearMap := by
  obtain ⟨d,sizes,hs,e,he⟩ := exists_bounded_primary_intertwiner T p hp
  let f := LinearEquiv.piCongrRight (fun i => polynomialBlockEquiv F (sizes i))
  refine ⟨d,sizes,hs,e.trans f, ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  change polynomialBlockEquiv F (sizes i) (e (T x) i) =
    (shiftBy F (sizes i) 1) (polynomialBlockEquiv F (sizes i) (e x i))
  rw [he]
  exact polynomialBlockEquiv_smul_X F (sizes i) (e x i)

end AsymptoticSierksma
end
end PortJordanExistence

/-! ### TensorDecomposition -/
section PortTensorDecomposition
/-!
# Tensoring a finite Jordan decomposition

Finite-product distribution transfers a blockwise compression estimate to
an arbitrary bounded nilpotent operator. The blockwise premise remains
explicit until the scalar tensor calculation is supplied.
-/


noncomputable section
open Module LinearMap
open scoped TensorProduct
namespace AsymptoticSierksma
variable {F M N V : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] [AddCommGroup V] [Module F V]

lemma nilpotent_one_add_pow (p : ℕ) [Fact p.Prime] [CharP F p]
    (A : Module.End F M) (hA : A^p=0) : (1+A)^p = 1 := by
  nontriviality M
  have hp0 : (p : Module.End F M) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero F p, zero_smul]
    rfl
  let : CharP (Module.End F M) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  rw [add_pow_char_of_commute p (Commute.one_left A),one_pow,hA,add_zero]

lemma tensorDifference_pow (p : ℕ) [Fact p.Prime] [CharP F p]
    (A : Module.End F M) (B : Module.End F N) (hA : A^p=0) (hB : B^p=0) :
    (tensorDifference A B)^p=0 := by
  nontriviality (M ⊗[F] N)
  have hp0 : (p : Module.End F (M ⊗[F] N)) = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul F,
      CharP.cast_eq_zero F p, zero_smul]
    rfl
  let : CharP (Module.End F (M ⊗[F] N)) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  rw [tensorDifference,sub_pow_char_of_commute p (Commute.one_right _),
    TensorProduct.map_pow, nilpotent_one_add_pow p A hA, nilpotent_one_add_pow p B hB,
    TensorProduct.map_one,one_pow,sub_self]

lemma tensorDifference_congr_right (A : Module.End F M)
    (B : Module.End F N) (C : Module.End F V) (e : N ≃ₗ[F] V)
    (he : e.toLinearMap.comp B = C.comp e.toLinearMap) :
    (TensorProduct.congr (LinearEquiv.refl F M) e).toLinearMap.comp (tensorDifference A B) =
      (tensorDifference A C).comp (TensorProduct.congr (LinearEquiv.refl F M) e).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  have hey := LinearMap.congr_fun he y
  change e (B y) = C (e y) at hey
  simp [tensorDifference, TensorProduct.map_tmul, map_sub, map_add, hey]

section Pi
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module F (P i)]

lemma tensorDifference_piRight (A : Module.End F M) (B : ∀ i, Module.End F (P i)) :
    (TensorProduct.piRight F F M P).toLinearMap.comp (tensorDifference A (LinearMap.piMap B)) =
      (LinearMap.piMap (fun i => tensorDifference A (B i))).comp
        (TensorProduct.piRight F F M P).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  funext i
  simp [tensorDifference, LinearMap.piMap, TensorProduct.piRight_apply,
    TensorProduct.map_tmul, map_sub]

lemma compressionDimension_tensor_piRight [FiniteDimensional F M]
    [∀ i, FiniteDimensional F (P i)]
    (a : ℕ) (A : Module.End F M) (B : ∀ i, Module.End F (P i))
    (hUK : ∀ i, LinearMap.range ((tensorDifference A (B i))^a) ≤
      LinearMap.ker ((tensorDifference A (B i))^(a+1))) :
    compressionDimension a (tensorDifference A (LinearMap.piMap B)) =
      ∑ i, compressionDimension a (tensorDifference A (B i)) := by
  rw [compressionDimension_similarity a (TensorProduct.piRight F F M P) _ _
    (tensorDifference_piRight A B), compressionDimension_piMap a _ hUK]

end Pi
/-- A uniform estimate on individual Jordan blocks extends to every finite
nilpotent operator. The displayed blockwise estimate is the only premise
still to be supplied by the scalar tensor calculation. -/
theorem tensor_lower_bound_of_blockwise [FiniteDimensional F N]
    (a : ℕ) [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (hblock : ∀ s ≤ 2*a+1,
      (2*a+1) * min s (2*a+1-s) ≤
        4 * compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F s 1)))
    (T : Module.End F N) (hT : T^(2*a+1)=0) :
    (2*a+1) * compressionDimension a T ≤
      4 * compressionDimension a (tensorDifference (shiftBy F a 1) T) := by
  obtain ⟨d,sizes,hs,e,he⟩ := exists_jordan_decomposition T (2*a+1) hT
  have hUK (i : Fin d) :
      LinearMap.range ((tensorDifference (shiftBy F a 1) (shiftBy F (sizes i) 1))^a) ≤
      LinearMap.ker ((tensorDifference (shiftBy F a 1) (shiftBy F (sizes i) 1))^(a+1)) := by
    apply range_le_ker_of_nilpotent
    exact tensorDifference_pow (2*a+1) _ _ (shift_nilpotent F a _ (by omega))
      (shift_nilpotent F (sizes i) _ (hs i))
  have hdim : compressionDimension a (tensorDifference (shiftBy F a 1) T) =
      ∑ i, compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F (sizes i) 1)) := by
    rw [compressionDimension_similarity a
      (TensorProduct.congr (LinearEquiv.refl F (Fin a → F)) e) _ _
        (tensorDifference_congr_right (shiftBy F a 1) T _ e he)]
    exact compressionDimension_tensor_piRight a _ _ hUK
  rw [compressionDimension_of_jordan F a T sizes hs e he, hdim,
    Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hblock (sizes i) (hs i))

end AsymptoticSierksma
end
end PortTensorDecomposition

/-! ### TensorBlockBound -/
section PortTensorBlockBound
/-!
# The actual blockwise tensor expansion bound

The scalar wave equation is instantiated with the kernel/image weight of
actual tensor products of cyclic Jordan blocks. There are no tensor-fusion
or representation-ring hypotheses in the advertised conclusions below.
-/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable (F : Type*) [Field F]

lemma tensorBlockWeight_wave_char (p a r s : ℕ) [CharP F p]
    (hr1 : 1 ≤ r) (hrp : r < p) (hs1 : 1 ≤ s) (hsp : s < p) :
    tensorBlockWeight F a (r+1) s + tensorBlockWeight F a (r-1) s =
      tensorBlockWeight F a r (s+1) + tensorBlockWeight F a r (s-1) := by
  have hr : r-1+1=r := by omega
  have hs : s-1+1=s := by omega
  have hrc : ((r-1+1:ℕ):F) ≠ 0 := by
    rw [hr, ne_eq, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hrp
  have hsc : ((s-1+1:ℕ):F) ≠ 0 := by
    rw [hs, ne_eq, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hsp
  have h := tensorBlockWeight_wave_succ (F:=F) a (r-1) (s-1) hrc hsc
  simpa only [hr, hs, show r-1+2=r+1 by omega, show s-1+2=s+1 by omega] using h

lemma tensorBlockWeight_projective_recurrence_char (p a r : ℕ) [CharP F p]
    (hr1 : 1 ≤ r) (hrp : r < p) :
    tensorBlockWeight F a (r+1) p + tensorBlockWeight F a (r-1) p =
      2 * tensorBlockWeight F a r p := by
  have hr : r-1+1=r := by omega
  have hrc : ((r-1+1:ℕ):F) ≠ 0 := by
    rw [hr, ne_eq, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hrp
  have h := tensorBlockWeight_projective_succ (F:=F) a (r-1) p hrc
    (CharP.cast_eq_zero F p)
  simpa only [hr, show r-1+2=r+1 by omega] using h

/-- The actual projective tensor weight vanishes, using only the two-by-block
endpoint recurrence and the tensor unit. -/
theorem tensorBlockWeight_projective (a r : ℕ) [CharP F (2*a+1)]
    (hr : r ≤ 2*a+1) : tensorBlockWeight F a r (2*a+1) = 0 := by
  apply scalarFusion_projective_boundary (tensorBlockWeight F a) (2*a+1)
    (tensorBlockWeight_zero_left (F:=F) a (2*a+1)) ?_ ?_ r hr
  · rw [tensorBlockWeight_one_left (F:=F) a (2*a+1) le_rfl]
    simp
  · intro r hr1 hrp
    exact tensorBlockWeight_projective_recurrence_char F (2*a+1) a r hr1 hrp

/-- Exact half-block tensor weight. This is the integer fusion calculation
for genuine linear operators, not a postulated block-multiplicity rule. -/
theorem tensorBlockWeight_half (a s : ℕ) [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (hs : s ≤ 2*a+1) : tensorBlockWeight F a a s = (fusionWeight a s : ℕ) := by
  have ha : 1 ≤ a := by have hp := (Fact.out : (2*a+1).Prime).two_le; omega
  apply scalarFusion_half_eq (tensorBlockWeight F a) a ha
    (tensorBlockWeight_zero_left (F:=F) a)
    (fun s hs => tensorBlockWeight_one_left (F:=F) a s hs)
    (tensorBlockWeight_zero_right (F:=F) a)
    (fun r hr => tensorBlockWeight_projective F a r (Nat.le_of_lt hr))
    (fun r hr => tensorBlockWeight_one_right (F:=F) a r (Nat.le_of_lt hr))
    (fun r s hr1 hrp hs1 hsp => tensorBlockWeight_wave_char F (2*a+1) a r s hr1 hrp hs1 hsp)
    s hs

/-- On bounded cyclic blocks, the integer weight is the actual compression
quotient dimension. -/
theorem tensorBlockWeight_eq_compressionDimension (a r s : ℕ)
    [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (hr : r ≤ 2*a+1) (hs : s ≤ 2*a+1) :
    tensorBlockWeight F a r s =
      (compressionDimension a (tensorDifference (shiftBy F r 1) (shiftBy F s 1)) : ℕ) := by
  exact intCompressionDimension_eq_nat a _
    (tensorDifference_pow (2*a+1) _ _ (shift_nilpotent F r _ hr) (shift_nilpotent F s _ hs))

/-- Exact compression dimension of `J_a ⊗ J_s`, for `p=2a+1`. -/
theorem compressionDimension_half_tensor (a s : ℕ)
    [Fact (2*a+1).Prime] [CharP F (2*a+1)] (hs : s ≤ 2*a+1) :
    compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F s 1)) =
      fusionWeight a s := by
  have h := tensorBlockWeight_half F a s hs
  rw [tensorBlockWeight_eq_compressionDimension F a a s (by omega) hs] at h
  exact_mod_cast h

/-- The blockwise expansion inequality giving the manuscript's `(p/4)^b`
bound after iteration. All block and tensor hypotheses are proved above. -/
theorem tensor_block_lower_bound (a s : ℕ)
    [Fact (2*a+1).Prime] [CharP F (2*a+1)] (hs : s ≤ 2*a+1) :
    (2*a+1) * min s (2*a+1-s) ≤
      4 * compressionDimension a (tensorDifference (shiftBy F a 1) (shiftBy F s 1)) := by
  rw [compressionDimension_half_tensor F a s hs]
  exact fusionWeight_expansion a s hs

/-- Uniform tensor expansion for every finite-dimensional cyclic module. -/
theorem tensor_compression_lower_bound
    {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (a : ℕ) [Fact (2*a+1).Prime] [CharP F (2*a+1)]
    (T : Module.End F M) (hT : T^(2*a+1)=0) :
    (2*a+1) * compressionDimension a T ≤
      4 * compressionDimension a (tensorDifference (shiftBy F a 1) T) :=
  tensor_lower_bound_of_blockwise a (fun s hs => tensor_block_lower_bound F a s hs) T hT

end AsymptoticSierksma
end
end PortTensorBlockBound

/-! ### TensorIndex -/
section PortTensorIndex
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Reindexing tensor factors does not change the product matrix. -/
theorem tensorMatrix_reindex {F ι κ α : Type*} [CommSemiring F]
    [Fintype ι] [Fintype κ] (e : ι ≃ κ) (A : Matrix α α F) :
    Matrix.reindex (Equiv.arrowCongr e (Equiv.refl α)) (Equiv.arrowCongr e (Equiv.refl α))
      (tensorMatrix (ι := ι) A) = tensorMatrix (ι := κ) A := by
  ext x y
  change (∏ i : ι, A (x (e i)) (y (e i))) = ∏ j : κ, A (x j) (y j)
  exact e.prod_comp (fun j => A (x j) (y j))

/-- A permutation of tensor-factor indices gives a similarity of the
corresponding nilpotent differences. -/
theorem tensorMatrix_difference_similarity {F ι κ α : Type*} [Field F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (e : ι ≃ κ) (A : Matrix α α F) :
    let E := LinearEquiv.funCongrLeft F F (Equiv.arrowCongr e (Equiv.refl α)).symm
    E.toLinearMap.comp ((tensorMatrix (ι := ι) A).toLin' - 1) =
      ((tensorMatrix (ι := κ) A).toLin' - 1).comp E.toLinearMap := by
  classical
  dsimp only
  rw [← tensorMatrix_reindex e A, Matrix.toLin'_reindex]
  apply LinearMap.ext
  intro v
  funext i
  simp [LinearMap.comp_apply, LinearEquiv.funCongrLeft, LinearMap.funLeft, Equiv.arrowCongr, Function.comp_def]

/-- The kernel/image dimension is independent of the indexing of the factors. -/
theorem compressionDimension_tensorMatrix_reindex {F ι κ α : Type*} [Field F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (a : ℕ) (e : ι ≃ κ) (A : Matrix α α F) :
    compressionDimension a ((tensorMatrix (ι := ι) A).toLin' - 1) =
      compressionDimension a ((tensorMatrix (ι := κ) A).toLin' - 1) := by
  exact compressionDimension_similarity a
    (LinearEquiv.funCongrLeft F F (Equiv.arrowCongr e (Equiv.refl α)).symm)
    _ _ (tensorMatrix_difference_similarity e A)

end AsymptoticSierksma
end
end PortTensorIndex

/-! ### TensorPowerNilpotent -/
section PortTensorPowerNilpotent
/-! Prime-order nilpotence of every actual tensor-power Jordan difference. -/


noncomputable section
open scoped BigOperators

namespace AsymptoticSierksma

theorem tensorMatrix_pow_eq {F ι α : Type*} [CommSemiring F]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (A : Matrix α α F) (m : ℕ) :
    tensorMatrix (ι := ι) (A^m) = (tensorMatrix (ι := ι) A)^m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, tensorMatrix_one]
  | succ m ih => rw [pow_succ, tensorMatrix_mul, ih, pow_succ]

theorem jordanActionMatrix_pow_prime (F : Type*) [Field F] (p a : ℕ)
    [Fact p.Prime] [CharP F p] (ha : a ≤ p) :
    (jordanActionMatrix F a)^p = 1 := by
  have h : (shiftBy F a 1 + 1)^p = 1 := by
    simpa only [add_comm] using
      nilpotent_one_add_pow p (shiftBy F a 1) (shift_nilpotent F a p ha)
  change (LinearMap.toMatrixAlgEquiv' (shiftBy F a 1 + 1))^p = 1
  rw [← map_pow, h, map_one]

theorem tensorJordanMatrix_pow_prime (F ι : Type*) [Field F]
    [Fintype ι] [DecidableEq ι] (p a : ℕ)
    [Fact p.Prime] [CharP F p] (ha : a ≤ p) :
    (tensorMatrix (ι := ι) (jordanActionMatrix F a))^p = 1 := by
  rw [← tensorMatrix_pow_eq, jordanActionMatrix_pow_prime F p a ha, tensorMatrix_one]

/-- No tensor decomposition is assumed here: the actual tensor-product
matrix has prime order, hence its first difference has pth power zero. -/
theorem tensorPowerDifference_nilpotent (F ι : Type*) [Field F]
    [Fintype ι] [DecidableEq ι] (p a : ℕ)
    [Fact p.Prime] [CharP F p] (ha : a ≤ p) :
    ((tensorMatrix (ι := ι) (jordanActionMatrix F a)).toLin' - 1)^p = 0 := by
  nontriviality ((ι → Fin a) → F)
  have hp0 : (p : Module.End F ((ι → Fin a) → F)) = 0 := by
    apply LinearMap.ext
    intro v
    funext f
    change p • v f = 0
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul]
  let : CharP (Module.End F ((ι → Fin a) → F)) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  rw [sub_pow_char_of_commute p (Commute.one_right _),
    ← Matrix.toLin'_pow, tensorJordanMatrix_pow_prime F ι p a ha,
    Matrix.toLin'_one, one_pow]
  simp only [Module.End.one_eq_id, sub_self]

end AsymptoticSierksma
end
end PortTensorPowerNilpotent

/-! ### TensorPowerBound -/
section PortTensorPowerBound
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The empty tensor power has its one-dimensional identity action. -/
theorem tensorMatrix_fin_zero {F α : Type*} [CommSemiring F] [DecidableEq α]
    (A : Matrix α α F) : tensorMatrix (ι := Fin 0) A = 1 := by
  classical
  ext i j
  simp [tensorMatrix, Matrix.one_apply, Subsingleton.elim i j]

/-- The compression of the empty tensor power is one-dimensional. -/
theorem tensorPower_compressionDimension_zero (F : Type*) [Field F]
    (a : ℕ) (ha : 0 < a) :
    compressionDimension a
      ((tensorMatrix (ι := Fin 0) (jordanActionMatrix F a)).toLin' - 1) = 1 := by
  rw [tensorMatrix_fin_zero, Matrix.toLin'_one, Module.End.one_eq_id, sub_self]
  change compressionDimension a (0 : Module.End F ((Fin 0 → Fin a) → F)) = 1
  unfold compressionDimension
  rw [zero_pow (by omega), zero_pow (Nat.ne_of_gt ha)]
  rw [LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot]
  simp

/-- Iterating the blockwise tensor estimate on the actual tensor matrices. -/
theorem tensorPower_lower_bound_of_blockwise (p a : ℕ) [Fact p.Prime]
    (ha : p = 2*a+1) (ha0 : 0 < a)
    (hblock : ∀ s ≤ p, p * min s (p-s) ≤
      4 * compressionDimension a
        (tensorDifference (shiftBy (ZMod p) a 1) (shiftBy (ZMod p) s 1)))
    (b : ℕ) :
    p^b ≤ 4^b * compressionDimension a
      ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1) := by
  have hnil (b : ℕ) :
      ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)^p=0 :=
    tensorPowerDifference_nilpotent (ZMod p) (Fin b) p a (by omega)
  have : Fact (2*a+1).Prime := ⟨by simpa only [← ha] using (Fact.out : p.Prime)⟩
  have : CharP (ZMod p) (2*a+1) := by simpa only [← ha] using (inferInstance : CharP (ZMod p) p)
  induction b with
  | zero => simp [tensorPower_compressionDimension_zero (ZMod p) a ha0]
  | succ b ih =>
    have hstep := tensor_lower_bound_of_blockwise a
      (by simpa only [← ha] using hblock)
      ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)
      (by simpa only [← ha] using hnil b)
    rw [← ha, tensorPower_compressionDimension_succ] at hstep
    calc
      p^(b+1) = p * p^b := by rw [pow_succ, mul_comm]
      _ ≤ p * (4^b * compressionDimension a
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)) :=
        Nat.mul_le_mul_left p ih
      _ = 4^b * (p * compressionDimension a
          ((tensorMatrix (ι := Fin b) (jordanActionMatrix (ZMod p) a)).toLin' - 1)) := by ring
      _ ≤ 4^b * (4 * compressionDimension a
          ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix (ZMod p) a)).toLin' - 1)) :=
        Nat.mul_le_mul_left _ hstep
      _ = 4^(b+1) * compressionDimension a
          ((tensorMatrix (ι := Fin (b+1)) (jordanActionMatrix (ZMod p) a)).toLin' - 1) := by
        rw [pow_succ]; ring

/-- The word-indexed compression dimension satisfies the quantitative bound
once the individual Jordan-block tensor calculation has been supplied. -/
theorem cyclicCompressionDimension_lower_bound_of_blockwise (p k : ℕ)
    [Fact p.Prime] (hp : 2 < p)
    (hblock : ∀ s ≤ p, p * min s (p-s) ≤
      4 * compressionDimension ((p-1)/2)
        (tensorDifference (shiftBy (ZMod p) ((p-1)/2) 1) (shiftBy (ZMod p) s 1))) :
    p^(2*k) ≤ 4^(2*k) * cyclicCompressionDimension p k := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p = 2*((p-1)/2)+1 := by omega
  have hb := tensorPower_lower_bound_of_blockwise p ((p-1)/2) ha (by omega) hblock (2*k)
  rw [cyclicCompressionDimension_tensorJordan p k hp]
  dsimp only [tensorJordanActionMatrix]
  rw [compressionDimension_tensorMatrix_reindex ((p-1)/2)
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2)))]
  exact hb

/-- The manuscript's quantitative estimate for the actual common
compression quotient of the polynomial word space. -/
theorem cyclicCompressionDimension_lower_bound (p k : ℕ)
    [Fact p.Prime] (hp : 2 < p) :
    p^(2*k) ≤ 4^(2*k) * cyclicCompressionDimension p k := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have ha : p = 2*((p-1)/2)+1 := by omega
  have : Fact (2*((p-1)/2)+1).Prime := ⟨by simpa only [← ha] using (Fact.out : p.Prime)⟩
  have : CharP (ZMod p) (2*((p-1)/2)+1) := by
    simpa only [← ha] using (inferInstance : CharP (ZMod p) p)
  apply cyclicCompressionDimension_lower_bound_of_blockwise p k hp
  intro s hs
  have h := tensor_block_lower_bound (ZMod p) ((p-1)/2) s (by omega)
  simpa only [← ha] using h

end AsymptoticSierksma
end
end PortTensorPowerBound

/-! ### CyclicEvaluation -/
section PortCyclicEvaluation
/-!
# The cyclic evaluation lemma

This is the full algebraic lemma from Appendix A, in the equivalent
word-generator presentation: the coordinate-sum equations express descent
to the color space, the increasing-pair reference maps to the identity,
every cyclic norm vanishes, and each word has rank at most one.

The target dimension is at least `(p/4)^(2*k)`; the natural-number inequality
below is exactly that lower bound with denominators cleared. The proof uses
the actual common kernel/image quotient and a purely algebraic block estimate.
-/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The cyclic evaluation lemma for every odd prime and every even number
`2*k` of tensor factors, including the quantitative rank bound. -/
theorem cyclic_evaluation (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ((Fin k × Fin 2) → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)),
      p ^ (2*k) ≤ 4 ^ (2*k) * n ∧
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) :=
  cyclic_evaluation_of_dimension_bound p k hp (cyclicCompressionDimension_lower_bound p k hp)

end AsymptoticSierksma
end
end PortCyclicEvaluation

/-! ### QuantitativeQuotient -/
section PortQuantitativeQuotient
/-! The full quantitative cyclic evaluation lemma as a linear map on the
actual quotient by the coordinate color-sum relations. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- A genuine quotient-linear evaluation with the full quantitative lower
bound, the reference normalization, cyclic annihilation, and word rank bound. -/
theorem cyclic_evaluation_quotient (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : WordQuotient (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p,
        E (∑ t : ZMod p, wordClass (ZMod p) (Fin k × Fin 2) (ZMod p)
          (fun i => w i+t)) = 0) ∧
      (∀ w, (E (wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨E,hE⟩ := cyclic_evaluation_quotient_algebra p k hp
  exact ⟨cyclicCompressionDimension p k, E, cyclicCompressionDimension_lower_bound p k hp, hE⟩

/-- The full quantitative quotient theorem kills the cyclic norm of every
vector, not only the displayed word generators. -/
theorem cyclic_evaluation_quotient_norm (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : WordQuotient (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ z : WordQuotient (ZMod p) (Fin k × Fin 2) (ZMod p),
        E (∑ t : ZMod p, wordTranslationQuotient (ZMod p) (Fin k × Fin 2) (ZMod p) t z) = 0) ∧
      (∀ w, (E (wordClass (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_quotient p k hp
  exact ⟨n,E,hdim,href,wordQuotient_norm_zero_of_word_norm E hnorm,hrank⟩

end AsymptoticSierksma
end
end PortQuantitativeQuotient

/-! ### RationalBound -/
section PortRationalBound
/-! Equivalence between the integer certificate and the manuscript's rational rank scale. -/


open scoped BigOperators
namespace AsymptoticSierksma

/-- Clearing the positive denominator is exact, including exponent zero. -/
theorem nat_rank_bound_iff_rational (p b n : ℕ) :
    p^b ≤ 4^b*n ↔ ((p : ℚ)/4)^b ≤ (n : ℚ) := by
  rw [div_pow, div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 4) b)]
  norm_cast
  rw [mul_comm]

/-- The full cyclic evaluation lemma with the literal rational rank scale. -/
theorem cyclic_evaluation_rational (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ((Fin k × Fin 2) → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)),
      ((p : ℚ)/4)^(2*k) ≤ (n : ℚ) ∧
      (∀ w i, (∑ x : ZMod p, E (Function.update w i x)) = 0) ∧
      (∑ w, if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val then E w else 0) = 1 ∧
      (∀ w : (Fin k × Fin 2) → ZMod p, (∑ t : ZMod p, E (fun i => w i + t)) = 0) ∧
      (∀ w, (E w).rank ≤ 1) := by
  obtain ⟨n, E, hn, hE⟩ := cyclic_evaluation p k hp
  exact ⟨n, E, (nat_rank_bound_iff_rational p (2*k) n).mp hn, hE⟩

end AsymptoticSierksma
end PortRationalBound

/-! ### TensorEvaluation -/
section PortTensorEvaluation
/-!
# Literal tensor-space cyclic evaluation

The one-factor space is the free vector space on the colors, modulo the
all-colors vector. The domain below is its actual `PiTensorProduct`, and
the cyclic action is the tensor product of the genuine one-factor color
translations. Thus the norm assertion concerns every tensor vector.
-/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The full cyclic evaluation lemma on the literal tensor space, with
rank at most one on every word tensor and the quantitative dimension bound. -/
theorem cyclic_evaluation_tensor (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
        E (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) = 0) ∧
      (∀ w, (E (wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_quotient_norm p k hp
  let e := wordQuotientTensorEquiv (ZMod p) (Fin k × Fin 2) (ZMod p)
  refine ⟨n, E.comp e.symm.toLinearMap, hdim, ?_, ?_, ?_⟩
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum,
      apply_ite, map_zero, e, wordQuotientTensorEquiv_symm_wordTensor] using href
  · intro z
    change E (e.symm (∑ t : ZMod p,
      colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z)) = 0
    rw [map_sum]
    simp_rw [e, wordQuotientTensorEquiv_symm_translation]
    exact hnorm (e.symm z)
  · intro w
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e,
      wordQuotientTensorEquiv_symm_wordTensor] using hrank w

/-- The same literal tensor theorem with the manuscript's rational bound
written directly as `(p/4)^(2*k) ≤ dim`. -/
theorem cyclic_evaluation_tensor_rational (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      ((p : ℚ)/4)^(2*k) ≤ n ∧
      E (∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) = 1 ∧
      (∀ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
        E (∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) = 0) ∧
      (∀ w, (E (wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,hE⟩ := cyclic_evaluation_tensor p k hp
  exact ⟨n,E,(nat_rank_bound_iff_rational p (2*k) n).mp hdim,hE⟩

end AsymptoticSierksma
end
end PortTensorEvaluation

/-! ### SupportRank -/
section PortSupportRank
/-! Rank bounds for the support of a genuine finite cochain expansion. -/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

variable {F I J K : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K]

/-- Subadditivity of finite matrix rank. -/
theorem matrix_rank_add_le (A B : Matrix J K F) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Multiplying a matrix by a scalar cannot increase its rank. -/
theorem matrix_rank_smul_le (c : F) (A : Matrix J K F) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A
      (mem_nonZeroDivisors_of_ne_zero hc)).le

/-- A sum of rank-at-most-one terms has rank at most the number of terms. -/
theorem matrix_rank_sum_le_card (s : Finset I) (A : I → Matrix J K F)
    (hA : ∀ i ∈ s, (A i).rank ≤ 1) : (∑ i ∈ s, A i).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (matrix_rank_add_le _ _).trans
      (by have hi' := hA i (Finset.mem_insert_self i s)
          have hs := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
          omega)

/-- Support means the actual set of nonzero coefficients. -/
def coefficientSupport (c : I → F) : Finset I := by
  classical
  exact Finset.univ.filter fun i => c i ≠ 0

/-- Zero coefficients contribute nothing, so only supported words count. -/
theorem matrix_rank_weighted_sum_le_support (c : I → F) (A : I → Matrix J K F)
    (hA : ∀ i, (A i).rank ≤ 1) :
    (∑ i, c i • A i).rank ≤ (coefficientSupport c).card := by
  classical
  have he : (∑ i, c i • A i) = ∑ i ∈ coefficientSupport c, c i • A i := by
    symm
    unfold coefficientSupport
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have hc : c i = 0 := by simpa [coefficientSupport] using hni
    simp [hc]
  rw [he]
  exact matrix_rank_sum_le_card _ _ (fun i _ => (matrix_rank_smul_le _ _).trans (hA i))

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Any finite expansion evaluated to a nonzero scalar identity has at least
as many supported terms as the target dimension. -/
theorem support_card_ge_of_scalar_identity (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (word : I → V) (c : I → F)
    (hword : ∀ i, (E (word i)).rank ≤ 1) (η : F) (hη : η ≠ 0)
    (hvalue : E (∑ i, c i • word i) = η • 1) :
    n ≤ (coefficientSupport c).card := by
  have h := matrix_rank_weighted_sum_le_support c (fun i => E (word i)) hword
  have he : (∑ i, c i • E (word i)) = η • 1 := by
    simpa only [map_sum, map_smul] using hvalue
  rw [he, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hη), Matrix.rank_one, Fintype.card_fin] at h
  exact h

/-- A proved error in a norm image is enough: the evaluator needs no
invariance hypothesis on the expanded cochain or on the norm's preimage. -/
theorem support_card_ge_of_norm_error (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (word : I → V) (c : I → F)
    (reference : V) (hreference : E reference = 1)
    (norm : V →ₗ[F] V) (hnorm : ∀ z, E (norm z) = 0)
    (hword : ∀ i, (E (word i)).rank ≤ 1) (η : F) (hη : η ≠ 0)
    (herror : ∃ z, (∑ i, c i • word i) - η • reference = norm z) :
    n ≤ (coefficientSupport c).card := by
  obtain ⟨z,hz⟩ := herror
  apply support_card_ge_of_scalar_identity n E word c hword η hη
  have h := congrArg E hz
  rw [map_sub, map_smul, hreference, hnorm] at h
  exact sub_eq_zero.mp h

/-- A supported expansion has the same rank bound whenever its error lies
in any explicitly annihilated submodule, including the sum of single-factor norm images. -/
theorem support_card_ge_of_submodule_error (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (word : I → V) (c : I → F)
    (reference : V) (hreference : E reference = 1)
    (errors : Submodule F V) (herrors : errors ≤ LinearMap.ker E)
    (hword : ∀ i, (E (word i)).rank ≤ 1) (η : F) (hη : η ≠ 0)
    (herror : (∑ i, c i • word i) - η • reference ∈ errors) :
    n ≤ (coefficientSupport c).card := by
  apply support_card_ge_of_scalar_identity n E word c hword η hη
  have h := herrors herror
  change E ((∑ i, c i • word i) - η • reference) = 0 at h
  rw [map_sub, map_smul, hreference] at h
  exact sub_eq_zero.mp h

/-- The cyclic evaluator converts an actual norm error of a word expansion
into the manuscript's quantitative support lower bound. -/
theorem cyclic_support_bound_of_norm_error (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (c : ((Fin k × Fin 2) → ZMod p) → ZMod p) (η : ZMod p) (hη : η ≠ 0)
    (herror : ∃ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
      (∑ w, c w • wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
        η • (∑ w : (Fin k × Fin 2) → ZMod p,
          if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
          then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) +
      ∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) :
    p^(2*k) ≤ 4^(2*k) * (coefficientSupport c).card := by
  letI : AddCommGroup (ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p)) :=
    Module.addCommMonoidToAddCommGroup (ZMod p)
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_tensor p k hp
  have hcard : n ≤ (coefficientSupport c).card := by
    apply support_card_ge_of_scalar_identity n E
      (wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p)) c hrank η hη
    obtain ⟨z,hz⟩ := herror
    rw [hz, map_add, map_smul, href, hnorm, add_zero]
  exact hdim.trans (Nat.mul_le_mul_left _ hcard)

/-- Rational form of the support bound for the exact same coefficient support. -/
theorem cyclic_support_bound_of_norm_error_rational (p k : ℕ) [Fact p.Prime] (hp : 2 < p)
    (c : ((Fin k × Fin 2) → ZMod p) → ZMod p) (η : ZMod p) (hη : η ≠ 0)
    (herror : ∃ z : ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p),
      (∑ w, c w • wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w) =
        η • (∑ w : (Fin k × Fin 2) → ZMod p,
          if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
          then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0) +
      ∑ t : ZMod p, colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t z) :
    ((p : ℚ)/4)^(2*k) ≤ ((coefficientSupport c).card : ℚ) :=
  (nat_rank_bound_iff_rational p (2*k) _).mp
    (cyclic_support_bound_of_norm_error p k hp c η hη herror)

/-- Support of the actual rooted orbit-facet coefficients of a top cochain. -/
def rootedCoefficientSupport (F H : Type*) [Field F] [AddCommGroup H] [Fintype H]
    (b : ℕ) (u : OrderedJoinCochain F H b b) : Finset (Fin b → H) :=
  coefficientSupport (fun w => u (OrderedJoinFace.top (Fin.cons (0 : H) w)))

/-- A genuine top coboundary does not affect the scalar-identity evaluation.
This applies to every top cochain in the stated class, with no extra invariance
beyond being a cochain on the actual orbit cells. -/
theorem rooted_support_card_ge_of_coboundary (H : Type*) [AddCommGroup H] [Fintype H]
    (b n : ℕ)
    (E : ColorTensor F (Fin (b+1)) H →ₗ[F] Matrix (Fin n) (Fin n) F)
    (u reference : OrderedJoinCochain F H (b+1) (b+1))
    (hreference : E (rootedTensor F H (b+1) reference) = 1)
    (hnorm : ∀ z, E (∑ t : H, colorTensorTranslation F H (Fin (b+1)) t z) = 0)
    (hword : ∀ w, (E (wordTensor F (Fin (b+1)) H w)).rank ≤ 1)
    (η : F) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain F H (b+1) b,
      u = η • reference + joinCoboundary F H (b+1) b v) :
    n ≤ (rootedCoefficientSupport F H (b+1) u).card := by
  letI : AddCommGroup (ColorTensor F (Fin (b+1)) H) :=
    Module.addCommMonoidToAddCommGroup F
  apply support_card_ge_of_scalar_identity n E (wordTensor F (Fin (b+1)) H)
    (fun w => u (OrderedJoinFace.top (Fin.cons (0 : H) w))) hword η hη
  change E (rootedTensor F H (b+1) u) = η • 1
  obtain ⟨v,hv⟩ := hcohomology
  obtain ⟨z,hz⟩ := rooted_coboundary_is_norm F H b v
  rw [hv, map_add, map_smul, map_add, map_smul, hreference, hz, hnorm, add_zero]

end AsymptoticSierksma
end
end PortSupportRank

/-! ### RootedSupport -/
section PortRootedSupport
/-! Quantitative support of actual ordered cyclic cochains. -/


noncomputable section
open scoped BigOperators TensorProduct
namespace AsymptoticSierksma

/-- The explicit consecutive-triangle winding cup cochain on actual orbit faces. -/
def carryCupCochain (p k : ℕ) [Fact p.Prime] :
    OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k) :=
  ⟨fun σ => carryCupCoefficient p k σ.colors, by
    intro σ t
    unfold carryCupCoefficient
    apply Finset.prod_congr rfl
    intro i hi
    exact carry_translate p _ _ _ t⟩

@[simp] theorem carryCupCochain_top (p k : ℕ) [Fact p.Prime]
    (c : Fin (2*k+1) → ZMod p) :
    carryCupCochain p k (OrderedJoinFace.top c) = carryCupCoefficient p k c := rfl

/-- Reindexing the genuine tensor space into consecutive pairs. -/
def tensorFinToPairs (p k : ℕ) [Fact p.Prime] :
    ColorTensor (ZMod p) (Fin (2*k)) (ZMod p) ≃ₗ[ZMod p]
      ColorTensor (ZMod p) (Fin k × Fin 2) (ZMod p) :=
  PiTensorProduct.reindex (ZMod p) (fun _ => ColorQuotient (ZMod p) (ZMod p))
    (pairedPositionEquiv k).symm

@[simp] theorem tensorFinToPairs_wordTensor (p k : ℕ) [Fact p.Prime]
    (w : Fin (2*k) → ZMod p) :
    tensorFinToPairs p k (wordTensor (ZMod p) (Fin (2*k)) (ZMod p) w) =
      wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) (fun ij => w (pairedPositionEquiv k ij)) := by
  simp [tensorFinToPairs, wordTensor, PiTensorProduct.reindex_tprod]

/-- The coordinate permutation respects the actual cyclic tensor action. -/
theorem tensorFinToPairs_translation (p k : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : ColorTensor (ZMod p) (Fin (2*k)) (ZMod p)) :
    tensorFinToPairs p k (colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k)) t z) =
      colorTensorTranslation (ZMod p) (ZMod p) (Fin k × Fin 2) t (tensorFinToPairs p k z) := by
  exact (PiTensorProduct.map_reindex (fun _ => colorTranslation (ZMod p) (ZMod p) t)
    (pairedPositionEquiv k).symm z).symm

/-- Reindexing the actual rooted cup cochain gives exactly the evaluator's
increasing-pair reference, including all repeated-color cases. -/
theorem tensorFinToPairs_root_carryCup (p k : ℕ) [Fact p.Prime] :
    tensorFinToPairs p k (rootedTensor (ZMod p) (ZMod p) (2*k) (carryCupCochain p k)) =
      ∑ w : (Fin k × Fin 2) → ZMod p,
        if ∀ i : Fin k, (w (i,0)).val < (w (i,1)).val
        then wordTensor (ZMod p) (Fin k × Fin 2) (ZMod p) w else 0 := by
  rw [rootedTensor_apply, map_sum]
  simp only [map_smul, carryCupCochain_top, tensorFinToPairs_wordTensor]
  let e : ((Fin k × Fin 2) → ZMod p) ≃ (Fin (2*k) → ZMod p) :=
    Equiv.arrowCongr (pairedPositionEquiv k) (Equiv.refl (ZMod p))
  rw [← Equiv.sum_comp e]
  have he (w : (Fin k × Fin 2) → ZMod p) : e w = pairedWordToFin k w := rfl
  simp_rw [he]
  have hw (w : (Fin k × Fin 2) → ZMod p) :
      (fun ij => pairedWordToFin k w (pairedPositionEquiv k ij)) = w := by
    funext ij
    simp [pairedWordToFin]
  simp_rw [hw]
  exact carryCupCoefficient_wordTensor_sum p k 0

/-- A certified evaluator on the ordered nonroot positions, normalized on
the actual rooted winding cup cochain. -/
theorem exists_rooted_carry_evaluator (p k : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ (n : ℕ)
      (E : ColorTensor (ZMod p) (Fin (2*k)) (ZMod p) →ₗ[ZMod p]
        Matrix (Fin n) (Fin n) (ZMod p)),
      p^(2*k) ≤ 4^(2*k)*n ∧
      E (rootedTensor (ZMod p) (ZMod p) (2*k) (carryCupCochain p k)) = 1 ∧
      (∀ z, E (∑ t : ZMod p,
        colorTensorTranslation (ZMod p) (ZMod p) (Fin (2*k)) t z) = 0) ∧
      (∀ w, (E (wordTensor (ZMod p) (Fin (2*k)) (ZMod p) w)).rank ≤ 1) := by
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := cyclic_evaluation_tensor p k hp
  refine ⟨n,E.comp (tensorFinToPairs p k).toLinearMap,hdim,?_,?_,?_⟩
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      tensorFinToPairs_root_carryCup] using href
  · intro z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum,
      tensorFinToPairs_translation]
    simpa only [map_sum] using hnorm (tensorFinToPairs p k z)
  · intro w
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      tensorFinToPairs_wordTensor] using hrank (fun ij => w (pairedPositionEquiv k ij))

/-- Every actual top cochain cohomologous to a nonzero multiple of the
explicit winding cup has the quantitative rooted support required for counting. -/
theorem rooted_carry_support_lower_bound (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k)
    (u : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : ZMod p) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u = η • carryCupCochain p k + topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v) :
    p^(2*k) ≤ 4^(2*k) * (rootedCoefficientSupport (ZMod p) (ZMod p) (2*k) u).card := by
  letI : AddCommGroup (ColorTensor (ZMod p) (Fin (2*k)) (ZMod p)) :=
    Module.addCommMonoidToAddCommGroup (ZMod p)
  obtain ⟨n,E,hdim,href,hnorm,hrank⟩ := exists_rooted_carry_evaluator p k hp
  have hcard : n ≤ (rootedCoefficientSupport (ZMod p) (ZMod p) (2*k) u).card := by
    apply support_card_ge_of_scalar_identity n E
      (wordTensor (ZMod p) (Fin (2*k)) (ZMod p))
      (fun w => u (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w))) hrank η hη
    change E (rootedTensor (ZMod p) (ZMod p) (2*k) u) = η • 1
    obtain ⟨v,hv⟩ := hcohomology
    obtain ⟨z,hz⟩ := rooted_topCoboundary_is_norm (ZMod p) (ZMod p) (2*k) (by omega) v
    rw [hv, map_add, map_smul, map_add, map_smul, href, hz, hnorm, add_zero]
  exact hdim.trans (Nat.mul_le_mul_left _ hcard)

/-- The same genuine cochain theorem with the manuscript's literal rational bound. -/
theorem rooted_carry_support_lower_bound_rational (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k)
    (u : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : ZMod p) (hη : η ≠ 0)
    (hcohomology : ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u = η • carryCupCochain p k + topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v) :
    ((p : ℚ)/4)^(2*k) ≤
      ((rootedCoefficientSupport (ZMod p) (ZMod p) (2*k) u).card : ℚ) :=
  (nat_rank_bound_iff_rational p (2*k) _).mp
    (rooted_carry_support_lower_bound p k hp hk u η hη hcohomology)

end AsymptoticSierksma
end
end PortRootedSupport

/-! ### ShiftedCarryCup -/
section PortShiftedCarryCup
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Iterated genuine AW cup products evaluate as the independently stated
consecutive-triangle carry product on the actual vertex labels. -/
theorem evenCupPower_vertexCarry_apply (p N : ℕ) [Fact p.Prime]
    (H : Type*) [AddCommGroup H] (χ : H →+ ZMod p)
    (a : EquivariantVertexLabel p N H χ) (k : ℕ) (σ : OrderedJoinFace N (2*k) H) :
    evenCupPower (ZMod p) H N (vertexCarryCochain p N H χ a) k σ =
      carryCupCoefficient p k (fun i => a.val (σ.positions i) (σ.colors i)) := by
  induction k with
  | zero => simp [evenCupPower,carryCupCoefficient]
  | succ k ih =>
    rw [evenCupPower,cochainDegreeEquiv_apply,orderedCup_apply,ih,carryCupCoefficient_succ]
    simp only [OrderedJoinFace.segment_castDegree]
    change carry p _ _ _ * carryCupCoefficient p k _ = carry p _ _ _ * carryCupCoefficient p k _
    congr 1
    congr 1
    funext i
    simp [OrderedJoinFace.segment,colorsDropTwo,Nat.add_comm]

/-- A standard character label with its position-dependent correction. -/
def shiftVertexLabel (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    EquivariantVertexLabel p N (ZMod p) (AddMonoidHom.id (ZMod p)) :=
  ⟨fun i x => x+h i, by intro i x t; simp [add_right_comm]⟩

@[simp]
theorem vertexCarry_shiftVertexLabel (p N : ℕ) [Fact p.Prime] (h : Fin (N+1) → ZMod p) :
    vertexCarryCochain p N (ZMod p) (AddMonoidHom.id (ZMod p)) (shiftVertexLabel p N h) =
      carryShiftCochain p N h := rfl

/-- The actual per-position pullback of the explicit reference is its
AW power with the shifted degree-two carry cochain. -/
theorem positionShift_carryCup_eq_power (p k : ℕ) [Fact p.Prime]
    (h : Fin (2*k+1) → ZMod p) :
    positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) h (carryCupCochain p k) =
      evenCupPower (ZMod p) (ZMod p) (2*k) (carryShiftCochain p (2*k) h) k := by
  apply Subtype.ext
  funext σ
  rw [← vertexCarry_shiftVertexLabel, evenCupPower_vertexCarry_apply]
  rfl

/-- The unshifted explicit reference is the same actual AW power. -/
theorem carryCup_eq_power (p k : ℕ) [Fact p.Prime] :
    carryCupCochain p k =
      evenCupPower (ZMod p) (ZMod p) (2*k) (carryShiftCochain p (2*k) 0) k := by
  have hh := positionShift_carryCup_eq_power p k 0
  have hz : positionShiftCochain (ZMod p) (ZMod p) (2*k) (2*k) 0 (carryCupCochain p k) =
      carryCupCochain p k := by
    apply Subtype.ext
    funext σ
    rw [positionShiftCochain_apply]
    apply congrArg (fun σ => carryCupCochain p k σ)
    refine OrderedJoinFace.ext rfl (funext fun i => ?_)
    simp [OrderedJoinFace.positionShift]
  exact hz.symm.trans hh

/-- An explicit primitive for the shifted reference in positive even degree. -/
def shiftedCarryCupPrimitive (p k : ℕ) [Fact p.Prime]
    (h : Fin (2*(k+1)+1) → ZMod p) :
    OrderedJoinCochain (ZMod p) (ZMod p) (2*(k+1)) (2*k+1) :=
  evenCupPowerPrimitive (ZMod p) (ZMod p) (2*(k+1))
    (carryShiftCochain p (2*(k+1)) h) (carryShiftCochain p (2*(k+1)) 0)
    (carryShiftPrimitive p (2*(k+1)) h) k

/-- Every independent position shift of the actual reference differs by a
genuine signed coboundary, with an explicit common formula for its primitive. -/
theorem positionShift_carryCup_sub_eq_coboundary (p k : ℕ) [Fact p.Prime]
    (h : Fin (2*(k+1)+1) → ZMod p) :
    positionShiftCochain (ZMod p) (ZMod p) (2*(k+1)) (2*(k+1)) h (carryCupCochain p (k+1)) -
      carryCupCochain p (k+1) =
    joinCoboundary (ZMod p) (ZMod p) (2*(k+1)) (2*k+1) (shiftedCarryCupPrimitive p k h) := by
  rw [positionShift_carryCup_eq_power,carryCup_eq_power]
  symm
  exact evenCupPowerPrimitive_coboundary (ZMod p) (ZMod p) (2*(k+1))
    (carryShiftCochain p (2*(k+1)) h) (carryShiftCochain p (2*(k+1)) 0)
    (carryShiftPrimitive p (2*(k+1)) h) (carryShift_sub_eq_coboundary p _ h).symm
    (by rw [← vertexCarry_shiftVertexLabel]; exact vertexCarry_closed p _ _ _ _)
    (by rw [← vertexCarry_shiftVertexLabel]; exact vertexCarry_closed p _ _ _ _) k

end AsymptoticSierksma
end
end PortShiftedCarryCup
