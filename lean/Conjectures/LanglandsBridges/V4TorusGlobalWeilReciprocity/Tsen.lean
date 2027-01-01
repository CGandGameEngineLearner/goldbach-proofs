import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Central.TensorProduct
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.JacobsonNoether
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Galois.Basic

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.MvPolynomial.Basic
section
/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/



namespace MvPolynomial

/-- If every element of the coefficient ring is an integer, the polynomial ring is generated as
a ring by the variables. -/
theorem closure_range_X_eq_top (σ : Type*) {R : Type*} [CommRing R]
    (hR : Function.Surjective ((↑) : ℤ → R)) :
    Subring.closure (Set.range (X : σ → MvPolynomial σ R)) = ⊤ := by
  have key : ∀ p : MvPolynomial σ R,
      p ∈ Subring.closure (Set.range (X : σ → MvPolynomial σ R)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
        obtain ⟨z, rfl⟩ := hR r
        rw [map_intCast]
        exact intCast_mem _ z
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)
  exact le_antisymm le_top fun p _ ↦ key p

end MvPolynomial
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.MvPolynomial.Homogeneous
section
/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/


universe u

namespace MvPolynomial
lemma IsHomogeneous.eval₂Hom_const_mul {σ R S : Type*} [CommSemiring R]
    [CommSemiring S] {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) (f : R →+* S) (c : S)
    (g : σ → S) : eval₂Hom f (fun j ↦ c * g j) φ = c ^ n * eval₂Hom f g φ := by
  classical
  simp only [coe_eval₂Hom, eval₂_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_congr rfl fun j _ ↦ mul_pow c (g j) (s j), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hφ.degree_eq_sum_deg_support hs]
  ring
section Forms

/-- The determinant of a matrix of forms of degree `m` is a form of degree `card ι * m`. -/
theorem IsHomogeneous.det {ι σ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (MvPolynomial σ R)} {m : ℕ} (hM : ∀ i j, (M i j).IsHomogeneous m) :
    M.det.IsHomogeneous (Fintype.card ι * m) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun e _ => ?_
  have := IsHomogeneous.prod Finset.univ (fun i => M (e i) i) (fun _ => m) fun i _ => hM _ _
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  exact (mem_homogeneousSubmodule _ _).mp
    (zsmul_mem ((mem_homogeneousSubmodule _ _).mpr this) _)

/-- Applying a `K`-linear map `f : L → K` to the coefficients of a form over `L` gives a form of
the same degree over `K`. -/
theorem IsHomogeneous.sum_monomial_linearMap {σ K L : Type*} [CommRing K]
    [CommRing L] [Algebra K L] (f : L →ₗ[K] K) {G : MvPolynomial σ L} {d : ℕ}
    (hG : G.IsHomogeneous d) :
    (∑ s ∈ G.support, monomial s (f (AddMonoidAlgebra.coeff G s))).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ hs =>
    isHomogeneous_monomial _ (hG.degree_eq_sum_deg_support hs).symm

/-- Evaluating the polynomial obtained by applying a `K`-linear map `f : L → K` to the
coefficients of `G` at a point `y` with coordinates in `K` is `f` of the value of `G` at `y`. -/
theorem eval_sum_monomial_linearMap {σ K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] (f : L →ₗ[K] K) (G : MvPolynomial σ L) (y : σ → K) :
    eval y (∑ s ∈ G.support, monomial s (f (AddMonoidAlgebra.coeff G s))) =
      f (eval (algebraMap K L ∘ y) G) := by
  rw [map_sum, eval_eq (algebraMap K L ∘ y) G, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_monomial, Finsupp.prod]
  simp only [Function.comp_apply, ← map_pow, ← map_prod, mul_comm (AddMonoidAlgebra.coeff G s),
    ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact mul_comm _ _

end Forms

end MvPolynomial
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Central.Matrix
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



namespace Algebra.IsCentral

/-- If `A ≃ₐ[K] Matrix (Fin n) (Fin n) D` with `A` central over `K` and `n ≠ 0`, then `D` is
central over `K`. -/
theorem of_algEquiv_matrix {K A D : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [Algebra.IsCentral K A] [Semiring D] [Algebra K D] {n : ℕ} [NeZero n]
    (e : A ≃ₐ[K] Matrix (Fin n) (Fin n) D) : Algebra.IsCentral K D where
  out a ha := by
    have hscalar :
        Matrix.scalarAlgHom (Fin n) K a ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩
    have hmem : e.symm (Matrix.scalarAlgHom (Fin n) K a) ∈ Subalgebra.center K A := by
      rw [Subalgebra.mem_center_iff]
      intro z
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Subalgebra.mem_center_iff.mp hscalar (e z)
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hmem)
    refine Algebra.mem_bot.mpr ⟨c, ?_⟩
    have := congrFun (congrFun (congrArg e hc) 0) 0
    simpa [Matrix.algebraMap_matrix_apply] using this

end Algebra.IsCentral
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Central.TensorProduct
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



open TensorProduct

namespace Algebra.TensorProduct

variable {K F A ι : Type*} [CommRing K] [Ring F] [Algebra K F] [Ring A] [Algebra K A]
  [DecidableEq ι]

/-- Left multiplication by `1 ⊗ a` acts on the coordinates `x = ∑ bⱼ ⊗ aⱼ` with respect to
a basis `b` by left multiplication by `a`. -/
lemma equivFinsuppOfBasisLeft_one_tmul_mul (b : Module.Basis ι K F) (a : A) (x : F ⊗[K] A)
    (j : ι) : equivFinsuppOfBasisLeft b ((1 ⊗ₜ a) * x) j = a * equivFinsuppOfBasisLeft b x j := by
  induction x using TensorProduct.inductionOn with
  | tmul f a' => simp
  | add x y hx hy => simp [mul_add, hx, hy]

/-- Right multiplication by `1 ⊗ a` acts on the coordinates `x = ∑ bⱼ ⊗ aⱼ` with respect to
a basis `b` by right multiplication by `a`. -/
lemma equivFinsuppOfBasisLeft_mul_one_tmul (b : Module.Basis ι K F) (a : A) (x : F ⊗[K] A)
    (j : ι) : equivFinsuppOfBasisLeft b (x * (1 ⊗ₜ a)) j = equivFinsuppOfBasisLeft b x j * a := by
  induction x using TensorProduct.inductionOn with
  | tmul f a' => simp
  | add x y hx hy => simp [add_mul, hx, hy]

end Algebra.TensorProduct

namespace Algebra.TensorProduct

/-- An element of `F ⊗[K] A` commuting with every `1 ⊗ a` lies in the image of `F`, provided
`A` is central over `K` and `F` is free over `K`. -/
lemma mem_bot_of_forall_commute_one_tmul {K F A : Type*} [CommRing K] [CommRing F]
    [Algebra K F] [Module.Free K F] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
    (x : F ⊗[K] A) (hx : ∀ a : A, (1 ⊗ₜ a) * x = x * (1 ⊗ₜ a)) :
    x ∈ (⊥ : Subalgebra F (F ⊗[K] A)) := by
  classical
  let b := Module.Free.chooseBasis K F
  rw [← (equivFinsuppOfBasisLeft b).symm_apply_apply x, equivFinsuppOfBasisLeft_symm_apply]
  refine Subalgebra.sum_mem _ fun j _ ↦ ?_
  have hc : equivFinsuppOfBasisLeft b x j ∈ Subalgebra.center K A := by
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [← equivFinsuppOfBasisLeft_one_tmul_mul, hx, equivFinsuppOfBasisLeft_mul_one_tmul]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hc)
  dsimp only
  rw [← hc, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
  exact Subalgebra.algebraMap_mem _ (c • b j)

end Algebra.TensorProduct

namespace Algebra.TensorProduct

/-- A nonzero two-sided ideal of `F ⊗[K] A`, where `A` is a central simple `K`-algebra and `F`
is a free `K`-algebra, contains a nonzero element of the image of `F`. -/
lemma exists_ne_zero_mem_bot_of_ne_bot {K F A : Type*} [CommRing K] [CommRing F]
    [Algebra K F] [Module.Free K F] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] (I : TwoSidedIdeal (F ⊗[K] A)) (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧ x ∈ (⊥ : Subalgebra F (F ⊗[K] A)) := by
  classical
  let e := equivFinsuppOfBasisLeft (Module.Free.chooseBasis K F) (N := A)
  have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ (e x).support.card = n := by
    by_contra! h
    refine hI (eq_bot_iff.mpr fun x hx ↦ ?_)
    rw [TwoSidedIdeal.mem_bot]
    by_contra hx0
    exact h _ x hx hx0 rfl
  obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
  obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp ((map_ne_zero_iff e e.injective).mpr hx0)
  let J : TwoSidedIdeal A := .mk' {y | ∃ z ∈ I, (∀ j, e x j = 0 → e z j = 0) ∧ e z j₀ = y}
    ⟨0, I.zero_mem, by simp, by simp⟩
    (fun ⟨z, hz, hzs, hzj⟩ ⟨z', hz', hzs', hzj'⟩ ↦ ⟨z + z', I.add_mem hz hz',
      fun j hj ↦ by simp [hzs j hj, hzs' j hj], by simp [hzj, hzj']⟩)
    (fun ⟨z, hz, hzs, hzj⟩ ↦ ⟨-z, I.neg_mem hz, fun j hj ↦ by simp [hzs j hj], by simp [hzj]⟩)
    (fun {a} _ ⟨z, hz, hzs, hzj⟩ ↦ ⟨(1 ⊗ₜ a) * z, I.mul_mem_left _ _ hz,
      fun j hj ↦ by rw [equivFinsuppOfBasisLeft_one_tmul_mul, hzs j hj, mul_zero],
      by rw [equivFinsuppOfBasisLeft_one_tmul_mul, hzj]⟩)
    (fun {_ a} ⟨z, hz, hzs, hzj⟩ ↦ ⟨z * (1 ⊗ₜ a), I.mul_mem_right _ _ hz,
      fun j hj ↦ by rw [equivFinsuppOfBasisLeft_mul_one_tmul, hzs j hj, zero_mul],
      by rw [equivFinsuppOfBasisLeft_mul_one_tmul, hzj]⟩)
  have h1 : (1 : A) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hj₀
    ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨x, hxI, fun _ h ↦ h, rfl⟩)
  obtain ⟨z, hzI, hzs, hz1⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h1
  refine ⟨z, hzI, ?_, mem_bot_of_forall_commute_one_tmul z fun a ↦ ?_⟩
  · rintro rfl
    simp at hz1
  by_contra hne
  have hy (j) : e ((1 ⊗ₜ a) * z - z * (1 ⊗ₜ a)) j = a * e z j - e z j * a := by
    rw [map_sub, Finsupp.sub_apply, equivFinsuppOfBasisLeft_one_tmul_mul,
      equivFinsuppOfBasisLeft_mul_one_tmul]
  have hsub : (e ((1 ⊗ₜ a) * z - z * (1 ⊗ₜ a))).support ⊆ (e x).support.erase j₀ := by
    intro j hj
    rw [Finsupp.mem_support_iff, hy] at hj
    rw [Finset.mem_erase, Finsupp.mem_support_iff]
    refine ⟨?_, fun h ↦ hj ?_⟩
    · rintro rfl
      simp [hz1] at hj
    · simp [hzs j h]
  refine Nat.find_min hex ?_ ⟨_, I.sub_mem (I.mul_mem_left _ _ hzI) (I.mul_mem_right _ _ hzI),
    sub_ne_zero.mpr hne, rfl⟩
  rw [← hxn]
  exact (Finset.card_le_card hsub).trans_lt
    (Finset.card_erase_lt_of_mem (Finsupp.mem_support_iff.mpr hj₀))

end Algebra.TensorProduct

variable (K F A : Type*) [Field K] [Field F] [Algebra K F] [Ring A] [Algebra K A]

/-- The base change `F ⊗[K] A` of a central `K`-algebra `A` to a field extension `F` is
central over `F`. -/
instance Algebra.IsCentral.baseChange [Algebra.IsCentral K A] :
    Algebra.IsCentral F (F ⊗[K] A) where
  out x hx := Algebra.TensorProduct.mem_bot_of_forall_commute_one_tmul x fun _ ↦
    Subalgebra.mem_center_iff.mp hx _

/-- The base change `F ⊗[K] A` of a central simple `K`-algebra `A` to a field extension `F`
is simple. -/
instance IsSimpleRing.tensorProduct_of_isCentral [Algebra.IsCentral K A] [IsSimpleRing A] :
    IsSimpleRing (F ⊗[K] A) := by
  have : Nontrivial (F ⊗[K] A) := (Algebra.TensorProduct.includeLeft_injective (S := K)
    (FaithfulSMul.algebraMap_injective K A)).nontrivial
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  obtain ⟨x, hxI, hx0, hx⟩ := Algebra.TensorProduct.exists_ne_zero_mem_bot_of_ne_bot I hI
  obtain ⟨f, rfl⟩ := Algebra.mem_bot.mp hx
  refine I.eq_top ?_
  have hf : f ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero _)
  simpa [← map_mul, inv_mul_cancel₀ hf, Algebra.TensorProduct.one_def] using
    I.mul_mem_left (algebraMap F _ f⁻¹) _ hxI
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.FieldTheory.Galois.Infinite
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



namespace MvPolynomial

/-- A polynomial over a Galois extension `L / K` whose coefficients are fixed by `Gal(L / K)`
is defined over `K`. -/
theorem exists_map_algebraMap_eq_of_forall_map_eq {K L σ : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (p : MvPolynomial σ L)
    (hp : ∀ τ : L ≃ₐ[K] L, map (τ : L →+* L) p = p) :
    ∃ q : MvPolynomial σ K, map (algebraMap K L) q = p := by
  refine mem_range_map_iff_coeffs_subset.mpr fun c hc => ?_
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ => ?_
  have h := congrArg (fun q : MvPolynomial σ L ↦ q.coeff m) (hp τ)
  rwa [coeff_map] at h

end MvPolynomial
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.MatrixAlgebra
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



namespace Matrix

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- For an automorphism `σ` of `Matrix n n F` and any matrix `Y`, the matrix
`∑ j, σ (single j i₀ 1) * Y * single i₀ j 1` intertwines the identity and `σ`. -/
theorem algEquiv_mul_sum_eq (σ : Matrix n n F ≃ₐ[F] Matrix n n F) (Y : Matrix n n F) (i₀ : n)
    (X : Matrix n n F) :
    σ X * ∑ j, σ (single j i₀ 1) * Y * single i₀ j 1 =
      (∑ j, σ (single j i₀ 1) * Y * single i₀ j 1) * X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | h_std_basis a b x =>
    have hx : single a b x = x • single a b 1 := by rw [smul_single, smul_eq_mul, mul_one]
    rw [hx, map_smul, smul_mul_assoc, mul_smul_comm,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single b, Finset.sum_eq_single a]
    · rw [mul_assoc _ (single i₀ a 1), single_mul_single_same, ← mul_assoc, ← mul_assoc,
        ← map_mul, single_mul_single_same, mul_one]
    · intro j _ hj
      rw [mul_assoc _ (single i₀ j 1), single_mul_single_of_ne (h := hj), mul_zero]
    · simp
    · intro j _ hj
      rw [← mul_assoc, ← mul_assoc, ← map_mul, single_mul_single_of_ne (h := Ne.symm hj),
        map_zero, zero_mul, zero_mul]
    · simp

omit [DecidableEq n] in
/-- If `g * X *ᵥ v = 0` for all matrices `X` and some nonzero vector `v`, then `g = 0`. -/
theorem eq_zero_of_mul_mulVec_eq_zero {g : Matrix n n F} {v : n → F} (hv : v ≠ 0)
    (h : ∀ X : Matrix n n F, g *ᵥ (X *ᵥ v) = 0) : g = 0 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  ext t s
  have := congrFun (h (single s k 1)) t
  simp only [mulVec, dotProduct, single_apply, Pi.zero_apply] at this
  simp only [Pi.zero_apply] at hk
  simp [ite_and] at this
  exact this.resolve_right hk

/-- **Skolem–Noether for matrix algebras.** Every `F`-algebra automorphism of `Matrix n n F`
is conjugation by a unit: with `v` a nonzero vector in the image of `σ (single i₀ i₀ 1)`, the
matrix with columns `σ (single j i₀ 1) v` intertwines the identity and `σ`. -/
theorem exists_unit_conj_of_algEquiv (σ : Matrix n n F ≃ₐ[F] Matrix n n F) :
    ∃ g : (Matrix n n F)ˣ, ∀ X, σ X = g * X * g⁻¹ := by
  cases isEmpty_or_nonempty n with
  | inl _ => exact ⟨1, fun X => Subsingleton.elim _ _⟩
  | inr h =>
  obtain ⟨i₀⟩ := h
  obtain ⟨r', r, hr⟩ : ∃ r' r, σ (single i₀ i₀ 1) r' r ≠ 0 := by
    by_contra! h
    have h1 : single i₀ i₀ (1 : F) = 0 := σ.injective (by rw [map_zero]; exact Matrix.ext h)
    simpa using congrFun (congrFun h1 i₀) i₀
  have key := algEquiv_mul_sum_eq σ (single r i₀ 1) i₀
  set g := ∑ j, σ (single j i₀ 1) * single r i₀ 1 * single i₀ j 1
  have hg : g ≠ 0 := by
    intro hg
    have h1 : g r' i₀ = σ (single i₀ i₀ 1) r' r := by
      simp only [g]
      rw [Matrix.sum_apply, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        exact mul_single_apply_of_ne (hbj := Ne.symm hj) ..
      · simp
    rw [hg] at h1
    exact hr (by simpa using h1.symm)
  have hdet : IsUnit g := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hgv⟩ := exists_mulVec_eq_zero_iff.mpr h0
    refine hg (eq_zero_of_mul_mulVec_eq_zero hv fun X => ?_)
    rw [mulVec_mulVec, ← key, ← mulVec_mulVec, hgv, mulVec_zero]
  obtain ⟨u, hu⟩ := hdet
  refine ⟨u, fun X => ?_⟩
  rw [← hu] at key
  rw [← key, Units.mul_inv_cancel_right]


/-- An `F`-algebra automorphism of `Matrix n n F` preserves the determinant. -/
theorem det_algEquiv_apply (σ : Matrix n n F ≃ₐ[F] Matrix n n F) (X : Matrix n n F) :
    (σ X).det = X.det := by
  obtain ⟨g, hg⟩ := exists_unit_conj_of_algEquiv σ
  rw [hg, det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul]


end Matrix
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Central.ReducedNorm
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



open TensorProduct

namespace MvPolynomial

/-- Conjugating each matrix `N i` by the same unit `g` does not change the determinant of the
generic matrix `∑ i, X i • N i`. -/
theorem det_sum_X_smul_map_C_conj {ι σ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype σ] (g : (Matrix ι ι R)ˣ) (N : σ → Matrix ι ι R) :
    (∑ i, (X i : MvPolynomial σ R) •
        (g * N i * g⁻¹ : Matrix ι ι R).map (C : R →+* MvPolynomial σ R)).det =
      (∑ i, (X i : MvPolynomial σ R) • (N i).map (C : R →+* MvPolynomial σ R)).det := by
  have h : ∑ i, (X i : MvPolynomial σ R) •
        (g * N i * g⁻¹ : Matrix ι ι R).map (C : R →+* MvPolynomial σ R) =
      (g : Matrix ι ι R).map C *
        (∑ i, (X i : MvPolynomial σ R) • (N i).map (C : R →+* MvPolynomial σ R)) *
        (g⁻¹ : (Matrix ι ι R)ˣ).1.map C := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul]
  rw [h, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.map_mul,
    Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one, one_mul]

end MvPolynomial

namespace Algebra.IsCentral

/-- A finite-dimensional central division algebra over a separably closed field `F` is `F`
itself. -/
theorem bot_eq_top_of_isSepClosed (F E : Type*) [Field F] [IsSepClosed F] [DivisionRing E]
    [Algebra F E] [Algebra.IsCentral F E] [FiniteDimensional F E] :
    (⊥ : Subalgebra F E) = ⊤ := by
  by_contra h
  obtain ⟨x, hx, hsep⟩ := JacobsonNoether.exists_separable_and_not_isCentral' h
  have hint : IsIntegral F x := hsep.isIntegral
  exact hx (Algebra.mem_bot.mpr (minpoly.mem_range_of_degree_eq_one F x
    (IsSepClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hint) hsep)))

/-- **Splitting over a separably closed field.** A finite-dimensional central simple algebra `A`
over `K` becomes a matrix algebra over every separably closed field `F` containing `K`: by
Wedderburn's theorem `F ⊗[K] A ≅ M_d(E)` for a central division algebra `E` over `F`, and
`E = F` by the Jacobson–Noether theorem. -/
theorem exists_algEquiv_matrix_of_isSepClosed (K A F : Type*) [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] [Field F] [IsSepClosed F]
    [Algebra K F] :
    ∃ (d : ℕ) (_ : NeZero d), Nonempty (F ⊗[K] A ≃ₐ[F] Matrix (Fin d) (Fin d) F) := by
  have : IsArtinianRing (F ⊗[K] A) := IsArtinianRing.of_finite F _
  obtain ⟨d, hd, E, _, _, _, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F (F ⊗[K] A)
  have : Algebra.IsCentral F E := of_algEquiv_matrix e
  have hbij : Function.Bijective (Algebra.ofId F E) :=
    ⟨(algebraMap F E).injective, fun x => Algebra.mem_bot.mp
      ((bot_eq_top_of_isSepClosed F E).symm ▸ Algebra.mem_top)⟩
  exact ⟨d, hd, ⟨e.trans (AlgEquiv.ofBijective _ hbij).symm.mapMatrix⟩⟩

/-- If `φ : L ⊗[K] A ≃ₐ[L] M_ι(L)` is a splitting and `τ ∈ Gal(L / K)`, then applying `τ`
entrywise to `φ (1 ⊗ a)` is conjugation by a unit independent of `a`: the twisted splitting
`τ ∘ φ ∘ (τ⁻¹ ⊗ 1)` differs from `φ` by an automorphism of `M_ι(L)`, which is inner. -/
theorem exists_unit_map_eq_conj {K L A ι : Type*} [Field K] [Field L] [Algebra K L] [Ring A]
    [Algebra K A] [Fintype ι] [DecidableEq ι] (φ : L ⊗[K] A ≃ₐ[L] Matrix ι ι L)
    (τ : L ≃ₐ[K] L) :
    ∃ g : (Matrix ι ι L)ˣ, ∀ a : A, (φ (1 ⊗ₜ a)).map τ = g * φ (1 ⊗ₜ a) * g⁻¹ := by
  let f : Matrix ι ι L ≃+* Matrix ι ι L := φ.symm.toRingEquiv.trans
    ((Algebra.TensorProduct.congr τ.symm AlgEquiv.refl).toRingEquiv.trans
      (φ.toRingEquiv.trans (τ.mapMatrix (m := ι)).toRingEquiv))
  let ψ : Matrix ι ι L ≃ₐ[L] Matrix ι ι L := AlgEquiv.ofRingEquiv (f := f) fun c => by
    simp only [f, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, Algebra.algebraMap_self_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.coe_refl, id_eq]
    rw [← Algebra.algebraMap_self_apply (τ.symm c), ← Algebra.TensorProduct.algebraMap_apply,
      AlgEquiv.commutes]
    ext i j
    by_cases h : i = j
    · simp [Matrix.algebraMap_matrix_apply, h]
    · simp [Matrix.algebraMap_matrix_apply, h]
  obtain ⟨g, hg⟩ := Matrix.exists_unit_conj_of_algEquiv ψ
  refine ⟨g, fun a => ?_⟩
  rw [← hg]
  simp [ψ, f]

open MvPolynomial in
/-- **The reduced norm.** A finite-dimensional central division algebra `D` over `K` has
dimension `d ^ 2` for some `d > 0`, and in the coordinates of a `K`-basis of `D` there is a form
of degree `d` over `K`, the reduced norm, vanishing only at `0`. -/
theorem exists_isHomogeneous_eval_ne_zero (K D : Type*) [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] :
    ∃ d : ℕ, 0 < d ∧ Module.finrank K D = d ^ 2 ∧
      ∃ P : MvPolynomial (Fin (Module.finrank K D)) K, P.IsHomogeneous d ∧
        ∀ y : Fin (Module.finrank K D) → K, y ≠ 0 → MvPolynomial.eval y P ≠ 0 := by
  classical
  let b := Module.finBasis K D
  obtain ⟨d, hd, ⟨φ⟩⟩ := exists_algEquiv_matrix_of_isSepClosed K D (SeparableClosure K)
  have hn : Module.finrank K D = d ^ 2 := by
    rw [← Module.finrank_baseChange (R := SeparableClosure K), φ.toLinearEquiv.finrank_eq,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  let M (i : Fin (Module.finrank K D)) : Matrix (Fin d) (Fin d) (SeparableClosure K) :=
    φ (1 ⊗ₜ b i)
  let G : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (Module.finrank K D)) (SeparableClosure K)) :=
    ∑ i, (X i : MvPolynomial _ (SeparableClosure K)) • (M i).map C
  have hG : G.det.IsHomogeneous d := by
    have h := IsHomogeneous.det (M := G) (m := 1) fun r c => by
      simp only [G, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact IsHomogeneous.sum _ _ _ fun i _ => by
        simpa using (isHomogeneous_X _ i).mul (isHomogeneous_C _ (M i r c))
    rwa [Fintype.card_fin, mul_one] at h
  have hinv (τ : SeparableClosure K ≃ₐ[K] SeparableClosure K) :
      map (τ : SeparableClosure K →+* SeparableClosure K) G.det = G.det := by
    obtain ⟨g, hg⟩ := exists_unit_map_eq_conj φ τ
    rw [RingHom.map_det, ← det_sum_X_smul_map_C_conj g M]
    simp only [G, M, ← hg]
    congr 1
    refine Matrix.ext fun r c => ?_
    simp [Matrix.sum_apply]
  obtain ⟨P, hP⟩ := exists_map_algebraMap_eq_of_forall_map_eq _ hinv
  refine ⟨d, Nat.pos_of_ne_zero hd.out, hn, P, ?_, fun y hy => ?_⟩
  · exact IsHomogeneous.of_map (algebraMap K _).injective (hP ▸ hG)
  · have hx : (∑ i, y i • b i) ≠ 0 := by
      rwa [← b.equivFun_symm_apply, ne_eq, LinearEquiv.map_eq_zero_iff]
    have hu := ((Ne.isUnit hx).map (Algebra.TensorProduct.includeRight (R := K)
      (A := SeparableClosure K))).map φ
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    intro h0
    apply hu.ne_zero
    have h := congrArg (algebraMap K (SeparableClosure K)) h0
    rw [map_zero, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id, ← eval_map, hP,
      RingHom.map_det] at h
    convert h using 2
    refine Matrix.ext fun r c => ?_
    simp only [map_sum, map_smul, Algebra.TensorProduct.includeRight_apply, Matrix.sum_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eval_X,
      Function.comp_apply, eval_C, G, M]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← algebraMap_smul (A := SeparableClosure K) (M := SeparableClosure K ⊗[K] D) (y i),
      map_smul, Matrix.smul_apply, smul_eq_mul]

end Algebra.IsCentral
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.Cr
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



universe u

open MvPolynomial

/-- Let `r ≥ 0`. A field `K` has *property `Cᵣ`* if every homogeneous polynomial form
`F ∈ K[x₁, …, x_N]` of degree `d > 0` in `N > d ^ r` variables has a nontrivial zero in
`K ^ N`, that is, there is `x : Fin N → K` with `x ≠ 0` and `F(x) = 0`. -/
class IsCField (K : Type*) [Field K] (r : ℕ) : Prop where
  /-- A homogeneous form of degree `d > 0` in `N > d ^ r` variables has a nontrivial zero. -/
  exists_ne_zero_and_eval_eq_zero {N d : ℕ} (F : MvPolynomial (Fin N) K)
    (hF : F.IsHomogeneous d) (hd : 0 < d) (hN : d ^ r < N) :
    ∃ x : Fin N → K, x ≠ 0 ∧ eval x F = 0

/-- A field is *quasi-algebraically closed* if it is `C₁`: every homogeneous form of degree
`d > 0` in `N > d` variables has a nontrivial zero. -/
abbrev IsQuasiAlgClosed (K : Type*) [Field K] : Prop := IsCField K 1

variable {K : Type*} [Field K]

/-- Property `Cᵣ` implies property `Cₛ` for `r ≤ s`. -/
theorem IsCField.mono {r s : ℕ} (hrs : r ≤ s) [h : IsCField K r] : IsCField K s where
  exists_ne_zero_and_eval_eq_zero F hF hd hN :=
    h.exists_ne_zero_and_eval_eq_zero F hF hd ((Nat.pow_le_pow_right hd hrs).trans_lt hN)

/-- An algebraically closed field is `C₀`: a homogeneous form of positive degree in at least two
variables has a nontrivial zero. -/
instance IsAlgClosed.isCField_zero [IsAlgClosed K] : IsCField K 0 where
  exists_ne_zero_and_eval_eq_zero {N d} F hF hd hN := by
    rw [pow_zero] at hN
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, hN⟩
    have h₀₁ : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
    -- the point `(a, b, 0, …, 0)` and the restrictions of `F` to two affine lines through it
    let v : K → K → Fin N → K := fun a b i =>
      if i = i₀ then a else if i = i₁ then b else 0
    have hv₀ (a b : K) : v a b i₀ = a := by simp [v]
    have hv₁ (a b : K) : v a b i₁ = b := by simp [v, h₀₁]
    have heval (g : Fin N → Polynomial K) (t : K) :
        (aeval g F).eval t = eval (fun i => (g i).eval t) F := by
      rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
      rfl
    let p : Polynomial K :=
      aeval (fun i => if i = i₀ then 1 else if i = i₁ then Polynomial.X else 0) F
    let q : Polynomial K :=
      aeval (fun i => if i = i₀ then Polynomial.X else if i = i₁ then 1 else 0) F
    have hp (t : K) : p.eval t = eval (v 1 t) F := by
      rw [heval]
      exact congrArg (fun x => eval x F) (funext fun i => by simp only [v]; split_ifs <;> simp)
    have hq (t : K) : q.eval t = eval (v t 1) F := by
      rw [heval]
      exact congrArg (fun x => eval x F) (funext fun i => by simp only [v]; split_ifs <;> simp)
    by_cases hroot : ∃ t, p.IsRoot t
    · obtain ⟨t, ht⟩ := hroot
      refine ⟨v 1 t, fun h => by simpa [hv₀] using congrFun h i₀, ?_⟩
      rw [← hp]
      exact ht
    -- otherwise `F (1, t, 0, …, 0)` is a constant `c`, so `F (s, 1, 0, …, 0) = c * s ^ d`
    push Not at hroot
    have hdeg : p.degree = 0 := by
      by_contra h
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p h
      exact hroot t ht
    obtain ⟨c, hc⟩ : ∃ c, p = Polynomial.C c :=
      ⟨_, Polynomial.eq_C_of_degree_eq_zero hdeg⟩
    have hqeq : q = Polynomial.C c * Polynomial.X ^ d := by
      refine Polynomial.eq_of_infinite_eval_eq _ _
        ((Set.finite_singleton (0 : K)).infinite_compl.mono ?_)
      intro s (hs : s ≠ 0)
      have hvs : v s 1 = fun i => s * v 1 s⁻¹ i := by
        ext i; simp only [v]; split_ifs <;> simp [hs]
      have hFs : eval (fun i => s * v 1 s⁻¹ i) F = s ^ d * eval (v 1 s⁻¹) F :=
        hF.eval₂Hom_const_mul (RingHom.id K) s _
      rw [Set.mem_ofPred_eq, hq, hvs, hFs, ← hp, hc]
      simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    refine ⟨v 0 1, fun h => by simpa [hv₁] using congrFun h i₁, ?_⟩
    rw [← hq, hqeq]
    simp [hd.ne']

/-- An algebraically closed field is quasi-algebraically closed. -/
instance IsAlgClosed.isQuasiAlgClosed [IsAlgClosed K] : IsQuasiAlgClosed K :=
  IsCField.mono zero_le_one

/-- Property `Cᵣ` for forms in variables indexed by an arbitrary finite type: a homogeneous form
of degree `d > 0` in more than `d ^ r` variables has a nontrivial zero. -/
theorem IsCField.exists_ne_zero_and_eval_eq_zero_of_finite {r : ℕ} [IsCField K r] {σ : Type*}
    [Finite σ] {d : ℕ} (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) (hd : 0 < d)
    (hN : d ^ r < Nat.card σ) : ∃ x : σ → K, x ≠ 0 ∧ eval x F = 0 := by
  let e := Finite.equivFin σ
  obtain ⟨x, hx, hFx⟩ := IsCField.exists_ne_zero_and_eval_eq_zero (rename e F)
    (hF.rename_isHomogeneous) hd hN
  refine ⟨x ∘ e, fun h => hx (funext fun i => ?_), by rwa [eval_rename] at hFx⟩
  simpa using congrFun h (e.symm i)

/-- Property `Cᵣ` is invariant under isomorphisms of fields. -/
theorem IsCField.of_ringEquiv {L : Type*} [Field L] {r : ℕ} (e : K ≃+* L) [IsCField K r] :
    IsCField L r where
  exists_ne_zero_and_eval_eq_zero F hF hd hN := by
    obtain ⟨x, hx, hFx⟩ := IsCField.exists_ne_zero_and_eval_eq_zero (map e.symm.toRingHom F)
      (hF.map _) hd hN
    refine ⟨e ∘ x, fun h => hx (funext fun i => by simpa using congrFun h i), ?_⟩
    have hF' : F = map e.toRingHom (map e.symm.toRingHom F) := by
      rw [map_map]
      simp [map_id]
    have key := eval₂_comp_left e.toRingHom (RingHom.id K) x (map e.symm.toRingHom F)
    rw [RingHom.comp_id] at key
    rw [hF', eval_map, show (e ∘ x) = e.toRingHom ∘ x from rfl, ← key]
    exact (congrArg e.toRingHom hFx).trans (map_zero _)

/-- A finite extension of a quasi-algebraically closed field is quasi-algebraically closed. -/
theorem IsQuasiAlgClosed.of_finiteDimensional (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsQuasiAlgClosed K] : IsQuasiAlgClosed L where
  exists_ne_zero_and_eval_eq_zero {N d} F hF hd hN := by
    classical
    rw [pow_one] at hN
    set m := Module.finrank K L
    let b := Module.finBasis K L
    -- the generic point `zᵢ = ∑ⱼ bⱼ yᵢⱼ` and the form `G(y) = F(z)` over `L`
    let z : Fin N → MvPolynomial (Fin N × Fin m) L := fun i => ∑ j, C (b j) * X (i, j)
    let G : MvPolynomial (Fin N × Fin m) L := aeval z F
    have hG : G.IsHomogeneous d := by
      have h := hF.aeval z fun i =>
        IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (b j) (i, j)
      rwa [one_mul] at h
    -- the matrix of multiplication by `G` in the basis `b`, a matrix of forms over `K`
    let f : Fin m → Fin m → L →ₗ[K] K := fun j k => (b.coord j).comp (LinearMap.mulRight K (b k))
    let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin N × Fin m) K) :=
      fun j k => ∑ s ∈ G.support, monomial s (f j k (G.coeff s))
    have hM : M.det.IsHomogeneous (m * d) := by
      simpa using IsHomogeneous.det fun j k => hG.sum_monomial_linearMap (f j k)
    have hm : 0 < m := Module.finrank_pos
    have hevalG (y : Fin N × Fin m → K) :
        eval (algebraMap K L ∘ y) G = eval (fun i => ∑ j, y (i, j) • b j) F := by
      rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
      change aeval _ (aeval z F) = aeval _ F
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      simp only [z, map_sum, map_mul, Algebra.smul_def]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [aeval_X, Function.comp_apply, mul_comm]
        exact congrArg _ (eval₂_C _ _ _)
    have hevalM (y : Fin N × Fin m → K) :
        eval y M.det = Algebra.norm K (eval (fun i => ∑ j, y (i, j) • b j) F) := by
      rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
      congr 1
      ext j k
      change eval y (∑ s ∈ G.support, monomial s (f j k (G.coeff s))) = _
      rw [eval_sum_monomial_linearMap, hevalG, Algebra.leftMulMatrix_apply,
        LinearMap.toMatrix_apply]
      simp [f]
    obtain ⟨y, hy, hMy⟩ := IsCField.exists_ne_zero_and_eval_eq_zero_of_finite (r := 1) M.det hM
      (Nat.mul_pos hm hd) (by simpa [mul_comm m] using Nat.mul_lt_mul_of_pos_right hN hm)
    rw [hevalM, Algebra.norm_eq_zero_iff] at hMy
    refine ⟨fun i => ∑ j, y (i, j) • b j, fun h => hy (funext fun ij => ?_), hMy⟩
    have := congrArg (fun v => b.repr v ij.2) (congrFun h ij.1)
    simpa [Finsupp.single_apply] using this

/-- An algebraic extension of a quasi-algebraically closed field is quasi-algebraically
closed. -/
theorem IsQuasiAlgClosed.of_isAlgebraic (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsQuasiAlgClosed K] : IsQuasiAlgClosed L where
  exists_ne_zero_and_eval_eq_zero {N d} F hF hd hN := by
    let E := IntermediateField.adjoin K (F.coeffs : Set L)
    have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
      fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have := IsQuasiAlgClosed.of_finiteDimensional K E
    obtain ⟨F', hF'⟩ : F ∈ Set.range (map (algebraMap E L)) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro c hc
      exact ⟨⟨c, IntermediateField.subset_adjoin K _ hc⟩, rfl⟩
    obtain ⟨x, hx, hFx⟩ := IsCField.exists_ne_zero_and_eval_eq_zero F'
      ((hF' ▸ hF).of_map (algebraMap E L).injective) hd hN
    refine ⟨algebraMap E L ∘ x,
      fun h => hx (funext fun i => (algebraMap E L).injective (by simpa using congrFun h i)), ?_⟩
    have key := eval₂_comp_left (algebraMap E L) (RingHom.id E) x F'
    rw [RingHom.comp_id] at key
    rw [← hF', eval_map, ← key]
    exact (congrArg (algebraMap E L) hFx).trans (map_zero _)

/-- A finite-dimensional central division algebra over a quasi-algebraically closed field `K`
is `K` itself: it has dimension `1` over `K`. -/
theorem IsQuasiAlgClosed.finrank_eq_one_of_isCentral (K D : Type*) [Field K] [IsQuasiAlgClosed K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    Module.finrank K D = 1 := by
  obtain ⟨d, hd, hdim, P, hP, hP0⟩ := Algebra.IsCentral.exists_isHomogeneous_eval_ne_zero K D
  rcases Nat.lt_or_ge d 2 with h | h
  · rw [hdim, show d = 1 by omega, one_pow]
  · obtain ⟨y, hy, hPy⟩ := IsCField.exists_ne_zero_and_eval_eq_zero P hP hd
      (by rw [pow_one, hdim, sq]; exact lt_mul_left hd (by omega))
    exact absurd hPy (hP0 y hy)

/-- The Brauer group of a quasi-algebraically closed field vanishes: every central simple
algebra over `K` is Brauer equivalent to `K`. -/
theorem IsQuasiAlgClosed.subsingleton_brauerGroup (K : Type u) [Field K] [IsQuasiAlgClosed K] :
    Subsingleton (BrauerGroup.{u, u} K) := by
  let one : CSA.{u, u} K := ⟨.of K K⟩
  suffices h : ∀ A : CSA.{u, u} K, IsBrauerEquivalent A one by
    refine ⟨fun A B => ?_⟩
    induction A using Quotient.inductionOn
    induction B using Quotient.inductionOn
    exact Quotient.sound ((h _).trans (h _).symm)
  intro A
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have : Algebra.IsCentral K D := Algebra.IsCentral.of_algEquiv_matrix e
  let f : K ≃ₐ[K] D := AlgEquiv.ofBijective (Algebra.ofId K D) <| by
    refine ⟨(algebraMap K D).injective, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Algebra.ofId K D).toLinearMap)
      (by rw [Module.finrank_self, finrank_eq_one_of_isCentral K D])).mp
      (algebraMap K D).injective
  let u : A ≃ₐ[K] Matrix (Fin 1) (Fin 1) A :=
    AlgEquiv.ofBijective (Matrix.scalarAlgHom (Fin 1) K) ⟨fun a b h => by
      simpa using congrFun (congrFun h 0) 0, fun M => ⟨M 0 0, by
        ext i j
        simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩
  exact ⟨1, n, one_ne_zero, hn.ne, ⟨u.symm.trans (e.trans f.symm.mapMatrix)⟩⟩
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.MvPolynomial.Localization
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



namespace MvPolynomial

/-- Clearing denominators: a polynomial over a localization `K` of `A` at `M` becomes a polynomial
over `A` after multiplication by a suitable element of `M`. -/
lemma exists_map_eq_C_mul {A K σ : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (M : Submonoid A) [IsLocalization M K] (F : MvPolynomial σ K) :
    ∃ c ∈ M, ∃ G : MvPolynomial σ A, map (algebraMap A K) G = C (algebraMap A K c) * F := by
  letI : Algebra (MvPolynomial σ A) (MvPolynomial σ K) := algebraMvPolynomial
  obtain ⟨⟨G, ⟨_, c, hc, rfl⟩⟩, h⟩ := IsLocalization.surj (M.map (C (σ := σ))) F
  refine ⟨c, hc, G, ?_⟩
  simp only [algebraMap_def, map_C] at h
  rw [← h, mul_comm]

end MvPolynomial
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.LinearAlgebra.TensorProduct.Basis
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



open TensorProduct

/-- Let `N` be a free `R`-module and `f i : M →ₗ[R] P i` a jointly injective family of linear
maps. An element `t` of `M ⊗[R] N` with `(f i).rTensor N t = 0` for all `i` is zero.

Writing `t = ∑ⱼ mⱼ ⊗ bⱼ` in a basis `(bⱼ)` of `N`, the coordinates of `(f i).rTensor N t` are the
`f i mⱼ`, so every `mⱼ` is killed by all `f i`. -/
theorem TensorProduct.eq_zero_of_forall_rTensor_eq_zero {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Free R N] {ι : Type*}
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] (f : ∀ i, M →ₗ[R] P i)
    (hf : ∀ m, (∀ i, f i m = 0) → m = 0) {t : M ⊗[R] N} (ht : ∀ i, (f i).rTensor N t = 0) :
    t = 0 := by
  classical
  let e := equivFinsuppOfBasisRight (M := M) (Module.Free.chooseBasis R N)
  let e' (i : ι) := equivFinsuppOfBasisRight (M := P i) (Module.Free.chooseBasis R N)
  have key (i : ι) (j) (t : M ⊗[R] N) : e' i ((f i).rTensor N t) j = f i (e t j) := by
    induction t using TensorProduct.inductionOn with
    | tmul m n => simp [e, e']
    | add x y hx hy => simp [hx, hy]
  apply e.injective
  ext j
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact hf _ fun i ↦ by rw [← key, ht]; simp
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.Nullstellensatz
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



variable (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- Over an algebraically closed field `k`, every maximal ideal of a finitely generated
`k`-algebra is the kernel of a `k`-algebra map to `k`: closed points have residue field `k`. -/
theorem exists_algHom_ker_eq_of_isMaximal (𝔪 : Ideal A) [𝔪.IsMaximal] :
    ∃ φ : A →ₐ[k] k, RingHom.ker φ = 𝔪 := by
  let : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite k (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing k _
  refine ⟨(IsAlgClosed.lift : (A ⧸ 𝔪) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k 𝔪), ?_⟩
  ext a
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- The vanishing principle: over an algebraically closed field `k`, an element of a finitely
generated `k`-algebra vanishing at every `k`-point is nilpotent. -/
theorem iInf_ker_algHom_eq_nilradical :
    (⨅ φ : A →ₐ[k] k, RingHom.ker φ) = nilradical A := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  refine le_antisymm ?_ ?_
  · rw [nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson]
    refine le_sInf ?_
    rintro 𝔪 ⟨-, h𝔪⟩
    obtain ⟨φ, rfl⟩ := exists_algHom_ker_eq_of_isMaximal k A 𝔪
    exact iInf_le _ φ
  · exact le_iInf fun φ ↦ @nilradical_le_prime _ _ _ (RingHom.ker_isPrime φ)

/-- The vanishing principle for reduced algebras: over an algebraically closed field `k`, an
element of a reduced finitely generated `k`-algebra vanishing at every `k`-point is zero. -/
theorem eq_zero_of_forall_algHom_apply_eq_zero [IsReduced A] {a : A}
    (h : ∀ φ : A →ₐ[k] k, φ a = 0) : a = 0 := by
  have : a ∈ nilradical A := by
    rw [← iInf_ker_algHom_eq_nilradical k A, Ideal.mem_iInf]
    exact fun φ ↦ h φ
  rwa [nilradical_eq_zero, Submodule.zero_eq_bot, Ideal.mem_bot] at this

open TensorProduct in
/-- Let `A` and `B` be reduced finitely generated algebras over an algebraically closed field
`k`, the coordinate algebras of affine varieties `X` and `Y`. The `k`-points of
`X × Y = Spec (A ⊗[k] B)` are the pairs `(φ, ψ)` of `k`-points, and a function on `X × Y`
vanishing at all of them is zero. -/
theorem Algebra.TensorProduct.eq_zero_of_forall_lift_algHom_eq_zero (B : Type*) [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] [IsReduced A] [IsReduced B] {t : A ⊗[k] B}
    (h : ∀ (φ : A →ₐ[k] k) (ψ : B →ₐ[k] k), lift φ ψ (fun _ _ ↦ .all _ _) t = 0) : t = 0 := by
  refine TensorProduct.eq_zero_of_forall_rTensor_eq_zero (fun φ : A →ₐ[k] k ↦ φ.toLinearMap)
    (fun a ha ↦ eq_zero_of_forall_algHom_apply_eq_zero k A ha) fun φ ↦ ?_
  have key (ψ : B →ₐ[k] k) (t : A ⊗[k] B) :
      ψ (TensorProduct.lid k B (φ.toLinearMap.rTensor B t)) = lift φ ψ (fun _ _ ↦ .all _ _) t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp [hx, hy]
  simpa using eq_zero_of_forall_algHom_apply_eq_zero k B fun ψ ↦ (key ψ t).trans (h φ ψ)

namespace MvPolynomial

/-- The translation automorphism `X i ↦ X i + C (c i)` of `MvPolynomial σ R`. -/
noncomputable def translateAlgEquiv {R σ : Type*} [CommRing R] (c : σ → R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (c i)) (aeval fun i ↦ X i - C (c i))
    (algHom_ext fun i ↦ by simp) (algHom_ext fun i ↦ by simp)

/-- Evaluating a translated polynomial at `x` is evaluating the polynomial at `x + c`. -/
@[simp]
lemma eval_translateAlgEquiv {R σ : Type*} [CommRing R] (c x : σ → R) (p : MvPolynomial σ R) :
    eval x (translateAlgEquiv c p) = eval (x + c) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [translateAlgEquiv]
  | add p q hp hq => simp_all
  | mul_X p i hp => simp_all [translateAlgEquiv]

/-- The ideals of any two points of affine space have the same height. -/
lemma height_vanishingIdeal_singleton {k σ : Type*} [Field k] (a b : σ → k) :
    (vanishingIdeal k {a}).height = (vanishingIdeal k {b}).height := by
  rw [← RingEquiv.height_comap (translateAlgEquiv (b - a)).toRingEquiv]
  congr 1
  ext p
  simp

end MvPolynomial

/-- **Affine dimension theorem, homogeneous form.** Over an algebraically closed field, finitely
many polynomials without constant term in more variables than there are polynomials have a
common nontrivial zero. -/
theorem MvPolynomial.exists_ne_zero_forall_eval_eq_zero {k σ ι : Type*} [Field k] [IsAlgClosed k]
    [Finite σ] [Finite ι] (f : ι → MvPolynomial σ k) (hf : ∀ i, constantCoeff (f i) = 0)
    (hcard : Nat.card ι < Nat.card σ) : ∃ x : σ → k, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  by_contra! H
  set I := Ideal.span (Set.range f)
  have hI : I ≤ vanishingIdeal k {(0 : σ → k)} := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    simp [hf]
  have hzero : zeroLocus k I = {0} := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hx0
      obtain ⟨i, hi⟩ := H x hx0
      exact hi (hx _ (Ideal.subset_span ⟨i, rfl⟩))
    · rintro rfl p hp
      simpa using hI hp
  have hrad : I.radical = vanishingIdeal k {(0 : σ → k)} := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), hzero]
  -- the ideal of the origin is minimal over `I`, so has height at most `Nat.card ι`
  have hmin : vanishingIdeal k {(0 : σ → k)} ∈ I.minimalPrimes := by
    refine ⟨⟨(isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨0, rfl⟩).isPrime, hI⟩,
      fun q ⟨hq, hIq⟩ _ ↦ ?_⟩
    rw [← hrad]
    exact (Ideal.IsPrime.radical_le_iff hq).mpr hIq
  have hheight := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range f) hmin
  -- hence so does every maximal ideal, contradicting `dim k[σ] = Nat.card σ`
  have hdim : ringKrullDim (MvPolynomial σ k) ≤ (Nat.card ι : ℕ∞) := by
    refine (ringKrullDim_le_iff_isMaximal_height_le _).mpr fun m hm ↦ ?_
    obtain ⟨a, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
    rw [height_vanishingIdeal_singleton a 0]
    exact WithBot.coe_le_coe.mpr (hheight.trans (by exact_mod_cast Finite.card_range_le f))
  rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add] at hdim
  exact absurd hdim (by exact_mod_cast hcard.not_ge)
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.Tsen
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



open MvPolynomial

namespace MvPolynomial

/-- The degree in `t` of `G(x(t))`, for a form `G` of degree `d` whose coefficients have degree at
most `r` and polynomials `x i` of degree at most `m`, is at most `d * m + r`. -/
lemma natDegree_eval_le_of_isHomogeneous {R σ : Type*} [CommRing R] [Finite σ]
    {G : MvPolynomial σ (Polynomial R)} {d r m : ℕ} (hG : G.IsHomogeneous d)
    (hr : ∀ s, (G.coeff s).natDegree ≤ r) {x : σ → Polynomial R}
    (hx : ∀ i, (x i).natDegree ≤ m) : (eval x G).natDegree ≤ d * m + r := by
  have := Fintype.ofFinite σ
  rw [eval_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [add_comm]
  gcongr
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hs' : ∑ i, s i = d := by
      rw [← hG (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    rw [← hs', Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hx i))
  · exact hr s

/-- Substituting polynomials with indeterminate coefficients commutes with specialising these
coefficients: `y ↦ G(Σⱼ yᵢⱼ tʲ)` is computed coefficientwise by the generic substitution. -/
lemma map_eval_eval₂_sum_C_mul_X_pow {R σ ι : Type*} [CommRing R] [Fintype ι] (e : ι → ℕ)
    (G : MvPolynomial σ (Polynomial R)) (y : σ × ι → R) :
    (eval₂ (Polynomial.mapRingHom (algebraMap R (MvPolynomial (σ × ι) R)))
        (fun i ↦ ∑ j, Polynomial.C (X (i, j)) * Polynomial.X ^ e j) G).map (eval y) =
      eval (fun i ↦ ∑ j, Polynomial.C (y (i, j)) * Polynomial.X ^ e j) G := by
  rw [← Polynomial.coe_mapRingHom, eval₂_comp_left, Polynomial.mapRingHom_comp]
  have h : (eval y).comp (algebraMap R (MvPolynomial (σ × ι) R)) = RingHom.id R := by
    ext
    simp
  rw [h, Polynomial.mapRingHom_id, eval]
  congr 1
  ext i : 1
  simp [Polynomial.map_sum]

/-- **Tsen's theorem over `k[t]`** (Lang's argument). Over an algebraically closed field `k`, a
form of degree `d > 0` in more than `d` variables with coefficients in `k[t]` has a nontrivial
zero in `k[t]`. -/
theorem exists_ne_zero_eval_eq_zero_of_isHomogeneous_polynomial {k σ : Type*} [Field k]
    [IsAlgClosed k] [Finite σ] {d : ℕ} (G : MvPolynomial σ (Polynomial k))
    (hG : G.IsHomogeneous d) (hd : 0 < d) (hσ : d < Nat.card σ) :
    ∃ x : σ → Polynomial k, x ≠ 0 ∧ eval x G = 0 := by
  have := Fintype.ofFinite σ
  set r := G.support.sup fun s ↦ (G.coeff s).natDegree
  have hr (s : σ →₀ ℕ) : (G.coeff s).natDegree ≤ r := by
    by_cases hs : s ∈ G.support
    · exact Finset.le_sup (f := fun s ↦ (G.coeff s).natDegree) hs
    · simp [notMem_support_iff.mp hs]
  have hx (y : σ × Fin (r + 1) → k) (i : σ) :
      (∑ j : Fin (r + 1), Polynomial.C (y (i, j)) * Polynomial.X ^ (j : ℕ)).natDegree ≤ r :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)
  set Φ := eval₂ (Polynomial.mapRingHom (algebraMap k (MvPolynomial (σ × Fin (r + 1)) k)))
    (fun i ↦ ∑ j : Fin (r + 1), Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ)) G
  have hΦ (l : ℕ) : constantCoeff (Φ.coeff l) = 0 := by
    rw [← eval_zero, ← Polynomial.coeff_map, map_eval_eval₂_sum_C_mul_X_pow]
    simp [constantCoeff_eq, hG.coeff_eq_zero (d := 0) (by simpa using hd.ne)]
  have hcard : Nat.card (Fin (d * r + r + 1)) < Nat.card (σ × Fin (r + 1)) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod] at hσ ⊢
    nlinarith
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_forall_eval_eq_zero
    (fun l : Fin (d * r + r + 1) ↦ Φ.coeff l) (fun l ↦ hΦ l) hcard
  refine ⟨fun i ↦ ∑ j : Fin (r + 1), Polynomial.C (y (i, j)) * Polynomial.X ^ (j : ℕ),
    fun h ↦ hy0 ?_, ?_⟩
  · ext ⟨i, j⟩
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using
      congrArg (·.coeff j) (congrFun h i)
  · ext l
    rw [Polynomial.coeff_zero]
    rcases lt_or_ge l (d * r + r + 1) with hl | hl
    · rw [← map_eval_eval₂_sum_C_mul_X_pow, Polynomial.coeff_map]
      exact hy ⟨l, hl⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_eval_le_of_isHomogeneous hG hr (hx y)).trans_lt hl)

end MvPolynomial

/-- **Tsen's theorem for `k(t)`.** The rational function field over an algebraically closed
field is quasi-algebraically closed. -/
instance RatFunc.isQuasiAlgClosed (k : Type*) [Field k] [IsAlgClosed k] :
    IsQuasiAlgClosed (RatFunc k) where
  exists_ne_zero_and_eval_eq_zero {N d} F hF hd hN := by
    obtain ⟨c, hc, G, hG⟩ := exists_map_eq_C_mul (nonZeroDivisors (Polynomial k)) F
    have hinj := IsFractionRing.injective (Polynomial k) (RatFunc k)
    have hGh : G.IsHomogeneous d := fun s hs ↦ hF fun h0 ↦ hs (hinj (by
      rw [← coeff_map, hG, coeff_C_mul, h0, mul_zero, map_zero]))
    obtain ⟨x, hx, hGx⟩ := exists_ne_zero_eval_eq_zero_of_isHomogeneous_polynomial G hGh hd
      (by simpa using hN)
    refine ⟨algebraMap _ _ ∘ x, fun h ↦ hx (funext fun i ↦ hinj
      ((congrFun h i).trans (map_zero _).symm)), ?_⟩
    have := congrArg (MvPolynomial.eval (algebraMap (Polynomial k) (RatFunc k) ∘ x)) hG
    rw [MvPolynomial.eval_map, ← eval₂_comp, hGx, map_zero, map_mul, MvPolynomial.eval_C, eq_comm,
      mul_eq_zero] at this
    exact this.resolve_left ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hc))

/-- **Tsen's theorem.** A field `K` of transcendence degree at most one over an algebraically
closed field `k` is quasi-algebraically closed. This covers the function field of a curve over
`k` and all its algebraic extensions. -/
theorem IsQuasiAlgClosed.of_trdeg_le_one {K : Type*} [Field K] (k : Type*) [Field k]
    [IsAlgClosed k] [Algebra k K] (h : Algebra.trdeg k K ≤ 1) : IsQuasiAlgClosed K := by
  -- Proof sketch: if `trdeg = 0` then `K` is algebraic over `k`, hence equal to `k`. Otherwise
  -- `K` is algebraic over a subfield `k(t) ≅ RatFunc k`, and `IsQuasiAlgClosed.of_isAlgebraic`
  -- applies.
  by_cases halg : Algebra.IsAlgebraic k K
  · exact IsCField.of_ringEquiv
      (RingEquiv.ofBijective (algebraMap k K) IsAlgClosed.algebraMap_bijective_of_isIntegral)
  rw [← Algebra.transcendental_iff_not_isAlgebraic] at halg
  obtain ⟨t, ht⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
  have hb : IsTranscendenceBasis k fun _ : PUnit ↦ t :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simpa using h)
  have := hb.isAlgebraic_field
  rw [Set.range_const] at this
  have : IsQuasiAlgClosed (IntermediateField.adjoin k {t}) :=
    IsCField.of_ringEquiv (RatFunc.algEquivOfTranscendental t ht).toRingEquiv
  exact IsQuasiAlgClosed.of_isAlgebraic (IntermediateField.adjoin k {t}) K
end

-- Adapted from Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FieldTheory.Galois.CrossedProduct
section
/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/



open Module

namespace IsQuasiAlgClosed

/-- **Central simple algebras over a `C₁` field are matrix algebras.** -/
theorem exists_algEquiv_matrix (K A : Type*) [Field K] [IsQuasiAlgClosed K] [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ n : ℕ, NeZero n ∧ Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have : Algebra.IsCentral K D := Algebra.IsCentral.of_algEquiv_matrix e
  let f : K ≃ₐ[K] D := AlgEquiv.ofBijective (Algebra.ofId K D) <| by
    refine ⟨(algebraMap K D).injective, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Algebra.ofId K D).toLinearMap)
      (by rw [Module.finrank_self, finrank_eq_one_of_isCentral K D])).mp
      (algebraMap K D).injective
  exact ⟨n, hn, ⟨e.trans f.symm.mapMatrix⟩⟩

section CrossedProduct

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  (f : Gal(L/K) → Gal(L/K) → Lˣ)

namespace CrossedProduct



/-- The `K`-vector space `W = (G → L)` on which the crossed product acts. -/
abbrev W (K L : Type*) [Field K] [Field L] [Algebra K L] : Type _ := Gal(L/K) → L

/-- Multiplication by `a ∈ L` on `W`. -/
def mulOp (a : L) : Module.End K (W K L) :=
  DistribSMul.toLinearMap K (W K L) a

@[simp]
lemma mulOp_apply (a : L) (w : W K L) (π : Gal(L/K)) : mulOp a w π = a * w π := rfl

/-- The operator `(U_σ w)(π) = σ(w(σ⁻¹π)) f(σ, σ⁻¹π)` on `W`. -/
def U (σ : Gal(L/K)) : Module.End K (W K L) where
  toFun w π := σ (w (σ⁻¹ * π)) * f σ (σ⁻¹ * π)
  map_add' w w' := by
    funext π
    simp [add_mul]
  map_smul' c w := by
    funext π
    simp [Algebra.smul_def, mul_assoc]

@[simp]
lemma U_apply (σ : Gal(L/K)) (w : W K L) (π : Gal(L/K)) :
    U f σ w π = σ (w (σ⁻¹ * π)) * f σ (σ⁻¹ * π) := rfl

lemma mulOp_mul (a b : L) : mulOp (K := K) a * mulOp b = mulOp (a * b) := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp [mul_assoc]

lemma mulOp_one : mulOp (K := K) (1 : L) = 1 := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp

lemma mulOp_add (a b : L) : mulOp (K := K) (a + b) = mulOp a + mulOp b := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp [add_mul]

lemma mulOp_zero : mulOp (K := K) (0 : L) = 0 := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp

lemma mulOp_algebraMap (c : K) : mulOp (K := K) (algebraMap K L c) = algebraMap K _ c := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp [Algebra.smul_def]

lemma U_mul_mulOp (σ : Gal(L/K)) (a : L) : U f σ * mulOp a = mulOp (σ a) * U f σ := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp [mul_assoc]

variable {f}
variable (hf : ∀ σ τ ρ : Gal(L/K), σ (f τ ρ : L) * f σ (τ * ρ) = f (σ * τ) ρ * f σ τ)
include hf

lemma f_one_left (ρ : Gal(L/K)) : f 1 ρ = f 1 1 := by
  have h := hf 1 1 ρ
  simp only [AlgEquiv.one_apply, one_mul] at h
  exact Units.ext (mul_left_cancel₀ (f 1 ρ).ne_zero h)

lemma U_mul_U (σ τ : Gal(L/K)) : U f σ * U f τ = mulOp (f σ τ : L) * U f (σ * τ) := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp only [mul_apply_eq_comp, U_apply, mulOp_apply, map_mul, mul_inv_rev]
  have e₁ : σ⁻¹ * π = τ * (τ⁻¹ * (σ⁻¹ * π)) := by group
  have e₂ : τ⁻¹ * σ⁻¹ * π = τ⁻¹ * (σ⁻¹ * π) := by group
  rw [e₂]
  conv_lhs => rw [show f σ (σ⁻¹ * π) = f σ (τ * (τ⁻¹ * (σ⁻¹ * π))) by rw [← e₁]]
  have h := hf σ τ (τ⁻¹ * (σ⁻¹ * π))
  rw [AlgEquiv.mul_apply]
  linear_combination (σ (τ (w (τ⁻¹ * (σ⁻¹ * π))))) * h

lemma U_one : U f 1 = mulOp (f 1 1 : L) := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp [f_one_left hf, mul_comm]

omit hf in
lemma U_injective (σ : Gal(L/K)) : Function.Injective (U f σ) := by
  intro w w' h
  funext π
  have := congrFun h (σ * π)
  simp only [U_apply, inv_mul_cancel_left] at this
  exact σ.injective (mul_right_cancel₀ (f σ π).ne_zero this)

omit hf in
lemma mulOp_smul (c : K) (a : L) : mulOp (K := K) (c • a) = c • mulOp a := by
  refine LinearMap.ext fun w ↦ funext fun π ↦ ?_
  simp [Algebra.smul_def, mul_assoc]

variable [FiniteDimensional K L]

variable (f) in
/-- The operator `Φ a = ∑_σ a_σ U_σ` attached to `a : G → L`. -/
noncomputable def Φ : (Gal(L/K) → L) →ₗ[K] Module.End K (W K L) where
  toFun a := ∑ σ, mulOp (a σ) * U f σ
  map_add' a b := by simp [mulOp_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [mulOp_smul, Finset.smul_sum]

open Classical in
omit hf in
lemma Φ_single (σ : Gal(L/K)) (b : L) : Φ f (Pi.single σ b) = mulOp b * U f σ := by
  classical
  rw [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    simp [hτ, mulOp_zero]
  · simp

open Classical in
omit hf in
lemma Φ_eq_sum_single (a : Gal(L/K) → L) :
    Φ f a = ∑ σ, Φ f (Pi.single σ (a σ)) := by
  simp only [Φ_single]
  rfl

open Classical in
lemma Φ_single_mul_Φ_single (σ τ : Gal(L/K)) (a b : L) :
    Φ f (Pi.single σ a) * Φ f (Pi.single τ b) =
      Φ f (Pi.single (σ * τ) (a * σ b * f σ τ)) := by
  rw [Φ_single, Φ_single, Φ_single, mul_assoc, ← mul_assoc (U f σ), U_mul_mulOp, mul_assoc,
    U_mul_U hf, ← mul_assoc, ← mul_assoc, mulOp_mul, mulOp_mul, mul_assoc a]

lemma mem_range_Φ_mul {x y : Module.End K (W K L)} (hx : x ∈ LinearMap.range (Φ f))
    (hy : y ∈ LinearMap.range (Φ f)) : x * y ∈ LinearMap.range (Φ f) := by
  classical
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [Φ_eq_sum_single a, Φ_eq_sum_single b, Finset.sum_mul]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun τ _ ↦ ?_
  rw [Φ_single_mul_Φ_single hf]
  exact ⟨_, rfl⟩

open Classical in
lemma mulOp_eq_Φ (b : L) : mulOp b = Φ f (Pi.single 1 (b * (f 1 1 : L)⁻¹)) := by
  rw [Φ_single, U_one hf, mulOp_mul, inv_mul_cancel_right₀ (f 1 1).ne_zero]

open Classical in
omit hf in
lemma U_eq_Φ (σ : Gal(L/K)) : U f σ = Φ f (Pi.single σ 1) := by
  rw [Φ_single, mulOp_one, one_mul]

variable (f) in
/-- The crossed product algebra `⨁_σ L U_σ ⊆ End_K(W)`. -/
noncomputable def algebra : Subalgebra K (Module.End K (W K L)) :=
  (LinearMap.range (Φ f)).toSubalgebra
    (by classical rw [← mulOp_one, mulOp_eq_Φ hf]; exact ⟨_, rfl⟩) (fun _ _ ↦ mem_range_Φ_mul hf)

lemma mem_algebra_iff (x : Module.End K (W K L)) :
    x ∈ algebra f hf ↔ x ∈ LinearMap.range (Φ f) := Iff.rfl

lemma mulOp_mem (b : L) : mulOp b ∈ algebra f hf := by
  rw [mem_algebra_iff, mulOp_eq_Φ hf]
  exact ⟨_, rfl⟩

lemma U_mem (σ : Gal(L/K)) : U f σ ∈ algebra f hf := by
  rw [mem_algebra_iff, U_eq_Φ]
  exact ⟨_, rfl⟩

open Classical in
omit hf in
lemma Φ_apply_single_one (a : Gal(L/K) → L) (π : Gal(L/K)) :
    Φ f a (Pi.single 1 1) π = a π * f π 1 := by
  classical
  change (∑ σ, mulOp (a σ) * U f σ : Module.End K (W K L)) (Pi.single 1 1) π = _
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single π]
  · simp
  · intro σ _ hσ
    have : σ⁻¹ * π ≠ 1 := fun h ↦ hσ (inv_mul_eq_one.mp h)
    simp [this]
  · simp

omit hf in
lemma Φ_injective : Function.Injective (Φ f) := by
  classical
  intro a b h
  funext π
  have := congrFun (congrFun (congrArg DFunLike.coe h) (Pi.single 1 1)) π
  rw [Φ_apply_single_one, Φ_apply_single_one] at this
  exact mul_right_cancel₀ (f π 1).ne_zero this

omit hf in
lemma Φ_mul_mulOp (a : Gal(L/K) → L) (b : L) :
    Φ f a * mulOp b = Φ f (fun σ ↦ a σ * σ b) := by
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mul_assoc, U_mul_mulOp, ← mul_assoc, mulOp_mul]

omit hf in
lemma mulOp_mul_Φ (a : Gal(L/K) → L) (b : L) :
    mulOp b * Φ f a = Φ f (fun σ ↦ b * a σ) := by
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, ← mul_assoc, mulOp_mul]

lemma nontrivial_algebra : Nontrivial (algebra f hf) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have := congrArg (fun x : algebra f hf ↦ x.1 (fun _ ↦ 1) 1) h
  simp at this

variable [IsGalois K L]

theorem isCentral_algebra : Algebra.IsCentral K (algebra f hf) := by
  classical
  refine ⟨fun z hz ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mem_algebra_iff hf z.1).1 z.2
  have hcomm (y : algebra f hf) : y.1 * z.1 = z.1 * y.1 :=
    congrArg Subtype.val (Subalgebra.mem_center_iff.1 hz y)
  -- the coefficients of `z` away from `1` vanish
  have h1 (b : L) (σ : Gal(L/K)) : a σ * σ b = b * a σ := by
    have := hcomm ⟨mulOp b, mulOp_mem hf b⟩
    rw [← ha, Φ_mul_mulOp, mulOp_mul_Φ] at this
    exact (congrFun (Φ_injective this) σ).symm
  have h0 (σ : Gal(L/K)) (hσ : σ ≠ 1) : a σ = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, σ b ≠ b := by
      by_contra! h
      exact hσ (AlgEquiv.ext h)
    have h' : a σ * (σ b - b) = 0 := by rw [mul_sub, h1 b σ, mul_comm, sub_self]
    exact (mul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hb)
  set c := a 1 * f 1 1 with hc
  have ha1 : z.1 = mulOp c := by
    rw [← ha, Φ_eq_sum_single, Finset.sum_eq_single 1, Φ_single, U_one hf, mulOp_mul]
    · intro σ _ hσ
      rw [h0 σ hσ, Pi.single_zero, map_zero]
    · simp
  -- the remaining coefficient is fixed by the Galois group
  have h2 (τ : Gal(L/K)) : τ c = c := by
    have := hcomm ⟨U f τ, U_mem hf τ⟩
    rw [ha1, U_mul_mulOp, ← Φ_single, ← Φ_single] at this
    simpa using congrFun (Φ_injective this) τ
  obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) c).2 h2
  refine Algebra.mem_bot.2 ⟨k, Subtype.ext ?_⟩
  rw [ha1, ← hk, mulOp_algebraMap]
  rfl

omit [IsGalois K L] in
theorem isSimpleRing_algebra : IsSimpleRing (algebra f hf) := by
  classical
  have := nontrivial_algebra hf
  refine .of_eq_bot_or_eq_top fun I ↦ ?_
  by_cases hI : I = ⊥
  · exact .inl hI
  refine .inr (I.one_mem_iff.1 ?_)
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! h
    exact hI (eq_bot_iff.2 fun x hx ↦ by simpa [TwoSidedIdeal.mem_bot] using h x hx)
  let supp (a : Gal(L/K) → L) : Finset Gal(L/K) := Finset.univ.filter fun σ ↦ a σ ≠ 0
  let P : ℕ → Prop := fun n ↦ ∃ a : Gal(L/K) → L, ∃ h : Φ f a ∈ algebra f hf,
    (⟨Φ f a, h⟩ : algebra f hf) ∈ I ∧ a ≠ 0 ∧ (supp a).card = n
  have hP : ∃ n, P n := by
    obtain ⟨a, ha⟩ := (mem_algebra_iff hf x.1).1 x.2
    refine ⟨_, a, ha ▸ x.2, by simpa [ha] using hxI, fun h ↦ hx0 (Subtype.ext ?_), rfl⟩
    rw [← ha, h, map_zero]
    rfl
  obtain ⟨a, ha, haI, ha0, hcard⟩ := Nat.find_spec hP
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ, a σ ≠ 0 := by
    by_contra! h
    exact ha0 (funext h)
  -- an element of minimal support has only one nonzero coefficient
  have hsingle (σ₁ : Gal(L/K)) (h₁ : σ₁ ≠ σ₀) : a σ₁ = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ : ∃ b, σ₁ b ≠ σ₀ b := by
      by_contra! h
      exact h₁ (AlgEquiv.ext h)
    let a' : Gal(L/K) → L := fun σ ↦ a σ * (σ b - σ₀ b)
    have hΦ : Φ f a' = Φ f a * mulOp b - mulOp (σ₀ b) * Φ f a := by
      rw [Φ_mul_mulOp, mulOp_mul_Φ, ← map_sub]
      congr 1
      funext σ
      simp only [a', Pi.sub_apply]
      ring
    have ha' : Φ f a' ∈ algebra f hf := by
      rw [hΦ]
      exact sub_mem (mul_mem ha (mulOp_mem hf b)) (mul_mem (mulOp_mem hf _) ha)
    have ha'I : (⟨Φ f a', ha'⟩ : algebra f hf) ∈ I := by
      have : (⟨Φ f a', ha'⟩ : algebra f hf) =
          ⟨Φ f a, ha⟩ * ⟨mulOp b, mulOp_mem hf b⟩ -
            ⟨mulOp (σ₀ b), mulOp_mem hf _⟩ * ⟨Φ f a, ha⟩ := Subtype.ext hΦ
      rw [this]
      exact I.sub_mem (I.mul_mem_right _ _ haI) (I.mul_mem_left _ _ haI)
    have hsub : supp a' ⊂ supp a := by
      refine Finset.ssubset_iff_of_subset (fun σ hσ ↦ ?_) |>.2 ⟨σ₀, ?_, ?_⟩
      · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact left_ne_zero_of_mul hσ
      · simpa [supp] using hσ₀
      · simp [supp, a']
    have ha'0 : a' ≠ 0 := fun h ↦ by
      have := congrFun h σ₁
      simp only [a', Pi.zero_apply, mul_eq_zero, sub_eq_zero] at this
      exact this.elim hne hb
    exact Nat.find_min hP (hcard ▸ Finset.card_lt_card hsub) ⟨a', ha', ha'I, ha'0, rfl⟩
  have hx : Φ f a = mulOp (a σ₀) * U f σ₀ := by
    rw [Φ_eq_sum_single, Finset.sum_eq_single σ₀, Φ_single]
    · intro σ _ hσ
      rw [hsingle σ hσ, Pi.single_zero, map_zero]
    · simp
  -- it has a right inverse
  set e : L := (a σ₀ * f σ₀ σ₀⁻¹ * f 1 1)⁻¹ with he
  have hy : U f σ₀⁻¹ * mulOp e ∈ algebra f hf := mul_mem (U_mem hf _) (mulOp_mem hf _)
  have h1 : (⟨Φ f a, ha⟩ : algebra f hf) * ⟨_, hy⟩ = 1 := by
    refine Subtype.ext ?_
    change Φ f a * (U f σ₀⁻¹ * mulOp e) = 1
    rw [hx, mul_assoc, ← mul_assoc (U f σ₀), U_mul_U hf, mul_inv_cancel, U_one hf, ← mul_assoc,
      ← mul_assoc, mulOp_mul, mulOp_mul, mulOp_mul, he,
      mul_inv_cancel₀ (by simp [hσ₀]), mulOp_one]
  rw [← h1]
  exact I.mul_mem_right _ _ haI

end CrossedProduct

end CrossedProduct

open CrossedProduct in
/-- **Galois `2`-cocycles over a `C₁` field are coboundaries.** Let `L / K` be a finite Galois
extension of a quasi-algebraically closed field `K`, and let `f : G × G → Lˣ` be a `2`-cocycle of
`G = Gal(L/K)`. Then `f(σ, τ) = σ(c(τ)) c(σ) c(στ)⁻¹` for some `c : G → Lˣ`. -/
theorem exists_eq_of_isCocycle {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsQuasiAlgClosed K]
    (f : Gal(L/K) → Gal(L/K) → Lˣ)
    (hf : ∀ σ τ ρ : Gal(L/K), σ (f τ ρ : L) * f σ (τ * ρ) = f (σ * τ) ρ * f σ τ) :
    ∃ c : Gal(L/K) → Lˣ, ∀ σ τ, (f σ τ : L) = σ (c τ : L) * c σ * (c (σ * τ) : L)⁻¹ := by
  classical
  let A := algebra f hf
  have := isCentral_algebra hf
  have := isSimpleRing_algebra hf
  obtain ⟨m, hm, ⟨φ⟩⟩ := exists_algEquiv_matrix K A
  set n := finrank K L with hn
  have hcard : Fintype.card Gal(L/K) = n :=
    Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank K L)
  have hn0 : 0 < n := finrank_pos
  -- `A` has dimension `n²`, so `m = n`
  have hmn : m = n := by
    have h1 : finrank K A = m * m := by
      rw [φ.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one]
    have h2 : finrank K A = n * n := by
      change finrank K (LinearMap.range (Φ f)) = _
      rw [LinearMap.finrank_range_of_inj Φ_injective, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    exact Nat.mul_self_inj.1 (h1.symm.trans h2)
  -- the matrix units of `A`
  let E (i j : Fin m) : A := φ.symm (Matrix.single i j 1)
  have hE (i j k : Fin m) : E i j * E j k = E i k := by
    simp only [E, ← map_mul, Matrix.single_mul_single_same, mul_one]
  have hEsum : ∑ i, E i i = 1 := by
    have : ∑ i, Matrix.single i i (1 : K) = (1 : Matrix (Fin m) (Fin m) K) := by
      ext a b
      by_cases h : a = b
      · subst h
        simp [Matrix.sum_apply, Matrix.single_apply]
      · rw [Matrix.one_apply_ne h, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Matrix.single_apply, ite_eq_right]
        rintro ⟨rfl, rfl⟩
        exact h rfl
    simp only [E, ← map_sum, this, map_one]
  let i₀ : Fin m := ⟨0, Nat.pos_of_neZero m⟩
  -- some vector is not killed by `E i₀ i₀`
  obtain ⟨w₀, hw₀⟩ : ∃ w : W K L, (E i₀ i₀).1 w ≠ 0 := by
    by_contra! h
    have hw (w : W K L) : w = 0 := by
      have : w = (∑ i, E i i₀ * E i₀ i₀ * E i₀ i).1 w := by
        simp only [hE, hEsum]
        rfl
      rw [this, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (E i i₀).1 ((E i₀ i₀).1 ((E i₀ i).1 w)) = 0
      rw [h, map_zero]
    exact one_ne_zero (congrFun (hw fun _ ↦ 1) 1)
  -- the `A`-submodule `S = A E w₀` of `W`, an `L`-subspace
  let S : Submodule L (W K L) :=
    { add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, by rw [add_mul]; rfl⟩
      carrier := {w | ∃ x : A, (x * E i₀ i₀).1 w₀ = w}
      zero_mem' := ⟨0, by rw [zero_mul]; rfl⟩
      smul_mem' := by
        rintro b _ ⟨x, rfl⟩
        exact ⟨⟨_, mulOp_mem hf b⟩ * x, by rw [mul_assoc]; rfl⟩ }
  have hSA (y : A) {w : W K L} (hw : w ∈ S) : y.1 w ∈ S := by
    obtain ⟨x, rfl⟩ := hw
    exact ⟨y * x, by rw [mul_assoc]; rfl⟩
  set v := (E i₀ i₀).1 w₀ with hv
  have hvS : v ∈ S := ⟨1, by rw [one_mul]⟩
  -- `S` has `K`-dimension at most `n`
  have hle : finrank K (S.restrictScalars K) ≤ n := by
    have hsub : S.restrictScalars K ≤ Submodule.span K (Set.range fun i ↦ (E i i₀).1 w₀) := by
      rintro _ ⟨x, rfl⟩
      have hx : x * E i₀ i₀ = ∑ i, φ x i i₀ • E i i₀ := by
        apply φ.injective
        rw [map_mul, map_sum]
        simp only [E, map_smul, AlgEquiv.apply_symm_apply]
        ext a b
        by_cases hb : i₀ = b
        · simp [Matrix.mul_apply, Matrix.single, Matrix.sum_apply, hb]
        · simp [Matrix.mul_apply, Matrix.single, Matrix.sum_apply, hb]
      rw [hx, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [Subalgebra.coe_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine (Submodule.finrank_mono hsub).trans ?_
    exact (finrank_range_le_card _).trans (by rw [Fintype.card_fin, hmn])
  -- hence `S` is an `L`-line
  have hS1 : finrank L S = 1 := by
    have htower := Module.finrank_mul_finrank K L S
    have hpos : 0 < finrank L S :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hvS⟩, by simpa using hw₀⟩
    have : finrank K S ≤ n := hle
    rw [← htower, ← hn] at this
    nlinarith
  have hv0 : (⟨v, hvS⟩ : S) ≠ 0 := by simpa using hw₀
  have hline := (finrank_eq_one_iff_of_ne_zero' _ hv0).1 hS1
  -- the operators `U σ` act on `v` by scalars `c σ`
  choose c hc using fun σ ↦ hline ⟨(U f σ) v, hSA ⟨U f σ, U_mem hf σ⟩ hvS⟩
  have hc' (σ : Gal(L/K)) : c σ • v = U f σ v := congrArg Subtype.val (hc σ)
  have hc0 (σ : Gal(L/K)) : c σ ≠ 0 := by
    intro h
    have := hc' σ
    rw [h, zero_smul, ← map_zero (U f σ)] at this
    exact hw₀ (U_injective σ this).symm
  refine ⟨fun σ ↦ Units.mk0 (c σ) (hc0 σ), fun σ τ ↦ ?_⟩
  simp only [Units.val_mk0]
  have h1 : U f σ (U f τ v) = (σ (c τ) * c σ) • v := by
    rw [← hc' τ, mul_smul, hc' σ]
    exact LinearMap.congr_fun (U_mul_mulOp f σ (c τ)) v
  have h2 : U f σ (U f τ v) = (f σ τ * c (σ * τ) : L) • v := by
    rw [mul_smul, hc']
    exact LinearMap.congr_fun (U_mul_U hf σ τ) v
  have h3 := smul_left_injective L (show v ≠ 0 from hw₀) (h2.symm.trans h1)
  field_simp [hc0 (σ * τ)]
  exact h3


end IsQuasiAlgClosed
end
