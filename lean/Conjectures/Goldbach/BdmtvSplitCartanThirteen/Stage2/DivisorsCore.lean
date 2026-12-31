import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi

-- SPDX-License-Identifier: Apache-2.0

/-!
# Divisors, Jacobian (`Pic0`), Riemann-Roch Consequences, Weil Reciprocity & Specialization on `Q_f`

This module constructs the complete algebraic curve divisor and Jacobian theory for the
smooth plane quartic `Q_f(X, Y, Z) = 0` over any field `F` with `(13 : F) ≠ 0`:
1. Proof that `QfAffRing F` is a Dedekind domain with fraction field `QfFuncField F`,
   and that `QfFuncField F / RatFunc F` is a separable cubic extension over every field `F`.
2. Explicit integer power-series construction of the three Laurent-series branches at infinity
   `P0 = (1,0,0)`, `P1 = (0,1,0)`, `P2 = (1,1,0)`, together with the norm and trace splitting
   identities at infinity.
3. Places, degrees, discrete valuations `ordAt`, divisors `Div F`, degree homomorphism `degDiv`,
   product formula `degDiv (divFunc f) = 0`, principal divisors `Prin F`, and `Pic0 F`.
4. Rational points `QfPoint F`, embedding `jEmb`, divisors of homogeneous forms `divHom`,
   projective normality `V d F ≃ₗ[F] L(d • H_Z)`, and exact Khuri-Makdisi `Pic0` certificates.
5. Riemann-Roch consequences: every `x : Pic0 F` has an effective degree-3 representative
   `[E - 3 • P0]`, residue-trace upper bound `dim L(H_Z + E) ≤ deg E + 2`, non-collinear deg-3
   rigidity (`[E₁ - E₂] ≠ 0`), and injectivity of `jEmb`.
6. Tame symbols and full Weil reciprocity `evalDiv f (divFunc g) = evalDiv g (divFunc f)`.
7. Field base-change `mapPic0` and good-reduction specialization `redPic0` for DVRs with `(13 : k) ≠ 0`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial

/-! ## Section 1: `QfAffRing F` as a Dedekind Domain & Fraction Field `QfFuncField F` -/

/-- Canonical ring homomorphism from `QfAffRing F` into the function field `QfFuncField F`. -/
noncomputable def affToFuncField (F : Type*) [Field F] : QfAffRing F →+* QfFuncField F :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (qfPolyY_ratFunc F)).comp (algebraMap (Polynomial F) (RatFunc F)))
    (AdjoinRoot.root (qfPolyY_ratFunc F))
    (by
      have h : Polynomial.eval₂
          ((AdjoinRoot.of (qfPolyY_ratFunc F)).comp (algebraMap (Polynomial F) (RatFunc F)))
          (AdjoinRoot.root (qfPolyY_ratFunc F)) (qfPolyY F) =
          Polynomial.eval₂ (AdjoinRoot.of (qfPolyY_ratFunc F))
            (AdjoinRoot.root (qfPolyY_ratFunc F)) (qfPolyY_ratFunc F) := by
        unfold qfPolyY_ratFunc
        rw [Polynomial.eval₂_map]
      rw [h]
      exact AdjoinRoot.eval₂_root (qfPolyY_ratFunc F))

theorem affToFuncField_of (F : Type*) [Field F] (p : Polynomial F) :
    affToFuncField F (AdjoinRoot.of (qfPolyY F) p) =
      AdjoinRoot.of (qfPolyY_ratFunc F) (algebraMap (Polynomial F) (RatFunc F) p) := by
  simp [affToFuncField]

theorem affToFuncField_root (F : Type*) [Field F] :
    affToFuncField F (AdjoinRoot.root (qfPolyY F)) = AdjoinRoot.root (qfPolyY_ratFunc F) := by
  simp [affToFuncField]

/-- Power-basis decomposition in `QfAffRing F` maps faithfully into `QfFuncField F`. -/
theorem affToFuncField_injective (F : Type*) [Field F] :
    Function.Injective (affToFuncField F) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  let pbK := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  have hdimK : pbK.dim = 3 := by simp [pbK, qfPolyY_ratFunc_natDegree]
  have ha_repr : a = ∑ i : Fin pbA.dim, (pbA.basis.repr a i) • pbA.gen ^ (i : ℕ) := by
    have := (pbA.basis.sum_repr a).symm
    simpa [pbA.basis_eq_pow] using this
  have hmap : affToFuncField F a =
      ∑ i : Fin pbK.dim,
        algebraMap (Polynomial F) (RatFunc F) (pbA.basis.repr a ⟨i.1, by omega⟩) •
          pbK.gen ^ (i : ℕ) := by
    conv_lhs => rw [ha_repr]
    rw [map_sum]
    refine Finset.sum_equiv (finCongr (by omega : pbA.dim = pbK.dim)) (fun _ => by simp) ?_
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    change affToFuncField F (AdjoinRoot.of (qfPolyY F) (pbA.basis.repr a i)) *
        (affToFuncField F (AdjoinRoot.root (qfPolyY F))) ^ (i : ℕ) = _
    rw [affToFuncField_of, affToFuncField_root, Algebra.smul_def]
    simp [pbK, AdjoinRoot.powerBasis_gen]
  rw [hmap] at ha
  have hzero : ∀ i : Fin pbA.dim, pbA.basis.repr a i = 0 := by
    intro i
    let j : Fin pbK.dim := ⟨i.1, by omega⟩
    have hj : pbK.basis.repr
        (∑ k : Fin pbK.dim,
          algebraMap (Polynomial F) (RatFunc F) (pbA.basis.repr a ⟨k.1, by omega⟩) •
            pbK.gen ^ (k : ℕ)) j = 0 := by
      rw [ha, map_zero]; rfl
    have hcoeff : pbK.basis.repr
        (∑ k : Fin pbK.dim,
          algebraMap (Polynomial F) (RatFunc F) (pbA.basis.repr a ⟨k.1, by omega⟩) •
            pbK.gen ^ (k : ℕ)) j =
        algebraMap (Polynomial F) (RatFunc F) (pbA.basis.repr a i) := by
      rw [map_sum, Finset.sum_apply']
      rw [Finset.sum_eq_single j]
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← pbK.basis_eq_pow,
          pbK.basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro k _ hkj
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← pbK.basis_eq_pow,
          pbK.basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hcoeff] at hj
    exact IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])
  rw [ha_repr]
  simp [hzero]

instance instIsDomainQfAffRing (F : Type*) [Field F] : IsDomain (QfAffRing F) :=
  (affToFuncField_injective F).isDomain (affToFuncField F)

noncomputable instance instAlgebraQfAffRingFuncField (F : Type*) [Field F] :
    Algebra (QfAffRing F) (QfFuncField F) :=
  (affToFuncField F).toAlgebra

instance instFaithfulSMulQfAffRingFuncField (F : Type*) [Field F] :
    FaithfulSMul (QfAffRing F) (QfFuncField F) :=
  (faithfulSMul_iff_algebraMap_injective (QfAffRing F) (QfFuncField F)).mpr
    (affToFuncField_injective F)

instance instScalarTowerPolyAffFuncField (F : Type*) [Field F] :
    IsScalarTower (Polynomial F) (QfAffRing F) (QfFuncField F) := by
  refine ⟨fun p a z => ?_⟩
  change (affToFuncField F) (p • a) * z = p • ((affToFuncField F) a * z)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  congr 1
  exact affToFuncField_of F p

instance instScalarTowerFieldAffFuncField (F : Type*) [Field F] :
    IsScalarTower F (QfAffRing F) (QfFuncField F) := by
  refine ⟨fun c a z => ?_⟩
  change (affToFuncField F) (c • a) * z = c • ((affToFuncField F) a * z)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  congr 1
  exact affToFuncField_of F (Polynomial.C c)

/-- `QfFuncField F` is the field of fractions of `QfAffRing F`. -/
instance instIsFractionRingQfAffRing (F : Type*) [Field F] :
    IsFractionRing (QfAffRing F) (QfFuncField F) := by
  refine IsFractionRing.of_field (QfAffRing F) (QfFuncField F) ?_
  intro z
  let pbK := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hz : z = ∑ i : Fin pbK.dim, pbK.basis.repr z i • pbK.gen ^ (i : ℕ) := by
    have := (pbK.basis.sum_repr z).symm
    simpa [pbK.basis_eq_pow] using this
  let d : Polynomial F := ∏ i : Fin pbK.dim, (pbK.basis.repr z i).denom
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
  let q_i (i : Fin pbK.dim) : Polynomial F :=
    (pbK.basis.repr z i).num * ∏ j ∈ Finset.univ.erase i, (pbK.basis.repr z j).denom
  let numA : QfAffRing F :=
    ∑ i : Fin pbK.dim, AdjoinRoot.of (qfPolyY F) (q_i i) * (AdjoinRoot.root (qfPolyY F)) ^ (i : ℕ)
  let denA : QfAffRing F := AdjoinRoot.of (qfPolyY F) d
  refine ⟨numA, denA, ?_⟩
  have hdenK : algebraMap (QfAffRing F) (QfFuncField F) denA ≠ 0 := by
    intro h0
    have h2 : affToFuncField F denA = 0 := h0
    rw [show affToFuncField F denA =
        AdjoinRoot.of (qfPolyY_ratFunc F) (algebraMap (Polynomial F) (RatFunc F) d) from
        affToFuncField_of F d] at h2
    have h3 : algebraMap (Polynomial F) (RatFunc F) d = 0 :=
      (AdjoinRoot.of (qfPolyY_ratFunc F)).injective (by rwa [map_zero])
    exact hd (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
  rw [eq_div_iff hdenK, hz, Finset.sum_mul]
  change ∑ i : Fin pbK.dim, (pbK.basis.repr z i • pbK.gen ^ (i : ℕ)) *
      affToFuncField F denA =
    affToFuncField F numA
  simp only [numA, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  have hgen : pbK.gen = AdjoinRoot.root (qfPolyY_ratFunc F) := AdjoinRoot.powerBasis_gen _
  rw [hgen, show denA = AdjoinRoot.of (qfPolyY F) d from rfl,
    affToFuncField_of, affToFuncField_of, affToFuncField_root]
  have hmul_d : pbK.basis.repr z i * algebraMap (Polynomial F) (RatFunc F) d =
      algebraMap (Polynomial F) (RatFunc F) (q_i i) := by
    have hd_split : d = (pbK.basis.repr z i).denom *
        ∏ j ∈ Finset.univ.erase i, (pbK.basis.repr z j).denom :=
      (Finset.mul_prod_erase Finset.univ (fun j => (pbK.basis.repr z j).denom)
        (Finset.mem_univ i)).symm
    rw [hd_split, map_mul, ← mul_assoc]
    conv_lhs =>
      arg 1; arg 1
      rw [← RatFunc.num_div_denom (pbK.basis.repr z i)]
    have hdi : algebraMap (Polynomial F) (RatFunc F) (pbK.basis.repr z i).denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero _
        (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
    rw [div_mul_cancel₀ _ hdi, ← map_mul]
  change (AdjoinRoot.of (qfPolyY_ratFunc F) (pbK.basis.repr z i) *
      (AdjoinRoot.root (qfPolyY_ratFunc F)) ^ (i : ℕ)) *
      AdjoinRoot.of (qfPolyY_ratFunc F) (algebraMap (Polynomial F) (RatFunc F) d) = _
  rw [mul_right_comm, ← map_mul, hmul_d]

instance instModuleFinitePolyQfAffRing (F : Type*) [Field F] :
    Module.Finite (Polynomial F) (QfAffRing F) :=
  (AdjoinRoot.powerBasis' (qfPolyY_monic F)).finite

instance instModuleFreePolyQfAffRing (F : Type*) [Field F] :
    Module.Free (Polynomial F) (QfAffRing F) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (qfPolyY_monic F)).basis

instance instAlgebraIsIntegralPolyQfAffRing (F : Type*) [Field F] :
    Algebra.IsIntegral (Polynomial F) (QfAffRing F) :=
  Algebra.IsIntegral.of_finite (Polynomial F) (QfAffRing F)

instance instDimensionLEOneQfAffRing (F : Type*) [Field F] :
    Ring.DimensionLEOne (QfAffRing F) :=
  Ring.DimensionLEOne.of_isIntegral (Polynomial F) (QfAffRing F)

/-- Over EVERY field `F` (of any characteristic!), `qfPolyY_ratFunc F` is separable. -/
theorem qfPolyY_ratFunc_separable (F : Type*) [Field F] :
    (qfPolyY_ratFunc F).Separable := by
  rw [Polynomial.separable_iff_derivative_ne_zero (qfPolyY_ratFunc_irreducible F)]
  intro h0
  have hc0 : (Polynomial.derivative (qfPolyY_ratFunc F)).coeff 0 = 0 := by rw [h0]; rfl
  have h1 : (qfPolyY_ratFunc F).coeff 1 = 0 := by
    simpa [Polynomial.coeff_derivative] using hc0
  have hcoeff1 : (qfPolyY F).coeff 1 = Polynomial.X ^ 3 + 2 * Polynomial.X + 1 := by
    simp only [qfPolyY, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hmap1 : (qfPolyY_ratFunc F).coeff 1 =
      algebraMap (Polynomial F) (RatFunc F) ((qfPolyY F).coeff 1) := by
    unfold qfPolyY_ratFunc; rw [Polynomial.coeff_map]
  rw [hmap1, hcoeff1] at h1
  have hpoly0 : (Polynomial.X ^ 3 + 2 * Polynomial.X + 1 : Polynomial F) = 0 :=
    IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])
  have h3 := congrArg (fun p : Polynomial F => p.coeff 3) hpoly0
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_zero] at h3
  norm_num at h3

instance instIsSeparableQfFuncField (F : Type*) [Field F] :
    Algebra.IsSeparable (RatFunc F) (QfFuncField F) := by
  let hpb := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hmin : minpoly (RatFunc F) (AdjoinRoot.root (qfPolyY_ratFunc F)) = qfPolyY_ratFunc F := by
    refine (minpoly.eq_of_irreducible_of_monic (qfPolyY_ratFunc_irreducible F) ?_
      (qfPolyY_ratFunc_monic F)).symm
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root (qfPolyY_ratFunc F)
  have hroot_sep : IsSeparable (RatFunc F) (AdjoinRoot.root (qfPolyY_ratFunc F)) := by
    unfold IsSeparable
    rw [hmin]
    exact qfPolyY_ratFunc_separable F
  have hsep_adj : Algebra.IsSeparable (RatFunc F)
      (IntermediateField.adjoin (RatFunc F) {AdjoinRoot.root (qfPolyY_ratFunc F)}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
      (RatFunc F) (QfFuncField F)).mpr hroot_sep
  have htop : IntermediateField.adjoin (RatFunc F) {AdjoinRoot.root (qfPolyY_ratFunc F)} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = ∑ i : Fin hpb.dim, hpb.basis.repr w i • hpb.basis i :=
      (hpb.basis.sum_repr w).symm
    rw [hw]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [hpb.basis_eq_pow, Algebra.smul_def]
    change algebraMap (RatFunc F) (QfFuncField F) (hpb.basis.repr w i) *
      (AdjoinRoot.root (qfPolyY_ratFunc F)) ^ (i : ℕ) ∈ _
    exact Subalgebra.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self _ _) _)
  let e : (IntermediateField.adjoin (RatFunc F) {AdjoinRoot.root (qfPolyY_ratFunc F)}) ≃ₐ[RatFunc F]
      QfFuncField F :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have : Algebra.IsSeparable (RatFunc F)
      (IntermediateField.adjoin (RatFunc F) {AdjoinRoot.root (qfPolyY_ratFunc F)}) := hsep_adj
  constructor
  intro w
  have hsep_symm : IsSeparable (RatFunc F) (e.symm w) :=
    Algebra.IsSeparable.isSeparable (RatFunc F) (e.symm w)
  have hmin_eq : minpoly (RatFunc F) w = minpoly (RatFunc F) (e.symm w) :=
    (minpoly.algEquiv_eq e.symm w).symm
  unfold IsSeparable
  rw [hmin_eq]
  exact hsep_symm

/-- Canonical `X` and `Y` coordinate elements in `QfAffRing F`. -/
noncomputable def affX (F : Type*) [Field F] : QfAffRing F := AdjoinRoot.root (qfPolyY F)
noncomputable def affY (F : Type*) [Field F] : QfAffRing F := AdjoinRoot.of (qfPolyY F) Polynomial.X

theorem qfPoly_affX_affY (F : Type*) [Field F] : qfPoly (affX F) (affY F) 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (qfPolyY F)
  have hev : Polynomial.eval₂ (AdjoinRoot.of (qfPolyY F)) (affX F) (qfPolyY F) =
      qfPoly (affX F) (affY F) 1 := by
    conv_lhs => arg 3; unfold qfPolyY
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
    simp only [qfPoly, affY, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
    ring
  rw [← hev]
  exact h

/-- Explicit Jacobian Bézout identity in `QfAffRing F`: `13 ∈ Ideal.span {qfDx, qfDy}`. -/
theorem thirteen_mem_jacobian_ideal_aff (F : Type*) [Field F] :
    (13 : QfAffRing F) ∈
      Ideal.span ({qfDx (affX F) (affY F) 1, qfDy (affX F) (affY F) 1} : Set (QfAffRing F)) := by
  have hQ : qfPoly (affX F) (affY F) 1 = 0 := qfPoly_affX_affY F
  have hE : qfDz (affX F) (affY F) 1 =
      -(affX F) * qfDx (affX F) (affY F) 1 - (affY F) * qfDy (affX F) (affY F) 1 := by
    have := qf_euler (affX F) (affY F) 1
    rw [hQ, mul_zero, one_mul] at this
    linear_combination -this
  have hN := nullstellensatz_Z (affX F) (affY F) 1
  rw [one_pow, mul_one, hQ, mul_zero, zero_add, hE] at hN
  have hmemX : qfDx (affX F) (affY F) 1 ∈
      Ideal.span ({qfDx (affX F) (affY F) 1, qfDy (affX F) (affY F) 1} : Set (QfAffRing F)) :=
    Ideal.subset_span (by simp)
  have hmemY : qfDy (affX F) (affY F) 1 ∈
      Ideal.span ({qfDx (affX F) (affY F) 1, qfDy (affX F) (affY F) 1} : Set (QfAffRing F)) :=
    Ideal.subset_span (by simp)
  rw [hN]
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmemX)
    (Ideal.mul_mem_left _ _ hmemY)) ?_
  exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hmemX)
    (Ideal.mul_mem_left _ _ hmemY))

/-- Every maximal ideal of `QfAffRing F` is nonzero (since `QfAffRing F` is not a field). -/
theorem qfAffRing_not_isField (F : Type*) [Field F] : ¬ IsField (QfAffRing F) := by
  intro hf
  have hinj : Function.Injective (algebraMap (Polynomial F) (QfAffRing F)) := by
    intro p q hpq
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    apply (AdjoinRoot.of (qfPolyY_ratFunc F)).injective
    have h := congrArg (affToFuncField F) hpq
    simpa [affToFuncField_of] using h
  exact Polynomial.not_isField F
    ((Algebra.IsIntegral.isField_iff_isField (R := Polynomial F) (S := QfAffRing F) hinj).mpr hf)

private lemma comap_polyY_isMaximal {F : Type*} [Field F] (𝔪 : Ideal (QfAffRing F))
    [𝔪.IsMaximal] : (𝔪.comap (algebraMap (Polynomial F) (QfAffRing F))).IsMaximal :=
  Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (Polynomial F) (QfAffRing F))
    (Algebra.IsIntegral.isIntegral (R := Polynomial F) (A := QfAffRing F)) 𝔪

private lemma comap_polyY_ne_bot {F : Type*} [Field F] (𝔪 : Ideal (QfAffRing F))
    [𝔪.IsMaximal] : 𝔪.comap (algebraMap (Polynomial F) (QfAffRing F)) ≠ ⊥ := by
  intro hbot
  have hmax := comap_polyY_isMaximal 𝔪
  rw [hbot] at hmax
  have hne_top : Ideal.span ({Polynomial.X} : Set (Polynomial F)) ≠ ⊤ := by
    intro h1
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at h1
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h1)
    simp at hdeg
  have heq : (⊥ : Ideal (Polynomial F)) = Ideal.span ({Polynomial.X} : Set (Polynomial F)) :=
    hmax.eq_of_le hne_top bot_le
  have hmem : (Polynomial.X : Polynomial F) ∈ (⊥ : Ideal (Polynomial F)) := by
    rw [heq]; exact Ideal.subset_span rfl
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)

private lemma poly_div_C_of_map_eq_zero {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0)
    (P : Polynomial (Polynomial F))
    (hmap : P.map (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F)))) = 0) :
    ∃ rP : Polynomial (Polynomial F), P = Polynomial.C p * rP := by
  classical
  have hcoeff : ∀ n : ℕ, p ∣ P.coeff n := by
    intro n
    have hn : Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (P.coeff n) = 0 := by
      rw [← Polynomial.coeff_map, hmap, Polynomial.coeff_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hn)
  let q : ℕ → Polynomial F := fun n => Classical.choose (hcoeff n)
  have hq : ∀ n : ℕ, P.coeff n = p * q n := fun n => Classical.choose_spec (hcoeff n)
  refine ⟨⟨Finsupp.onFinset P.support q (fun n hn => by
        by_contra hns
        have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hns
        have hc := hq n
        rw [h0] at hc
        exact hn ((mul_eq_zero.mp hc.symm).resolve_left hp))⟩, ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  change P.coeff n = (Polynomial.C p * _).coeff n
  rw [Polynomial.coeff_C_mul]
  exact hq n

/-- Smoothness away from `13` implies the localized maximal ideal of `QfAffRing F` at every
maximal ideal `𝔪` is principal (giving a DVR at every closed point!). -/
theorem qfAffRing_loc_maximalIdeal_isPrincipal {F : Type*} [Field F] (h13 : (13 : F) ≠ 0)
    (𝔪 : Ideal (QfAffRing F)) [h𝔪 : 𝔪.IsMaximal] :
    Submodule.IsPrincipal (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) := by
  classical
  have h13A : (13 : QfAffRing F) ∉ 𝔪 := by
    intro hmem
    have h13u : IsUnit (13 : QfAffRing F) := by
      have hu : IsUnit (13 : F) := isUnit_iff_ne_zero.mpr h13
      have hm := hu.map (algebraMap F (QfAffRing F))
      rwa [map_ofNat] at hm
    exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hmem h13u)
  have hjac : qfDx (affX F) (affY F) 1 ∉ 𝔪 ∨ qfDy (affX F) (affY F) 1 ∉ 𝔪 := by
    by_contra h
    push Not at h
    have hle : Ideal.span ({qfDx (affX F) (affY F) 1, qfDy (affX F) (affY F) 1} :
        Set (QfAffRing F)) ≤ 𝔪 := by
      rw [Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl
      · exact h.1
      · exact h.2
    exact h13A (hle (thirteen_mem_jacobian_ideal_aff F))
  let Rloc := Localization.AtPrime 𝔪
  let toLoc : QfAffRing F →+* Rloc := algebraMap (QfAffRing F) Rloc
  have hmax_eq : Ideal.map toLoc 𝔪 = IsLocalRing.maximalIdeal Rloc :=
    Localization.AtPrime.map_eq_maximalIdeal
  let _ : Field (QfAffRing F ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let qm : QfAffRing F →+* (QfAffRing F ⧸ 𝔪) := Ideal.Quotient.mk 𝔪
  let xbar : QfAffRing F ⧸ 𝔪 := qm (affX F)
  -- `QfAffRing F ⧸ 𝔪` is a finite-dimensional `F`-vector space (since `F[Y] ∩ 𝔪 ≠ ⊥`!)
  let pIdeal : Ideal (Polynomial F) := 𝔪.comap (algebraMap (Polynomial F) (QfAffRing F))
  have hp_ne : pIdeal ≠ ⊥ := comap_polyY_ne_bot 𝔪
  have hp_max : pIdeal.IsMaximal := comap_polyY_isMaximal 𝔪
  obtain ⟨pY, hpY_eq⟩ := IsPrincipalIdealRing.principal pIdeal
  have hpY_span : pIdeal = Ideal.span ({pY} : Set (Polynomial F)) := by
    simpa [Submodule.span_singleton_eq_range] using hpY_eq
  have hpY_ne : pY ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hpY_span
    exact hp_ne hpY_span
  have hfin_kY : Module.Finite F (Polynomial F ⧸ pIdeal) := by
    rw [hpY_span]
    exact (AdjoinRoot.powerBasis hpY_ne).finite
  have hfin_F : Module.Finite F (QfAffRing F ⧸ 𝔪) := by
    let _ : Algebra (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪) :=
      (Ideal.Quotient.lift pIdeal (qm.comp (algebraMap (Polynomial F) (QfAffRing F)))
        fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h).toAlgebra
    have hfin_Q : Module.Finite (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪) := by
      let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
      refine Module.Finite.of_fg_top ⟨Finset.image (fun i : Fin pbA.dim => qm (pbA.gen ^ (i : ℕ)))
        Finset.univ, ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have ha : a = ∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i :=
        (pbA.basis.sum_repr a).symm
      rw [ha, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [pbA.basis_eq_pow, Algebra.smul_def, map_mul]
      have hsm : qm (algebraMap (Polynomial F) (QfAffRing F) (pbA.basis.repr a i)) *
          qm (pbA.gen ^ (i : ℕ)) =
          (Ideal.Quotient.mk pIdeal (pbA.basis.repr a i)) • qm (pbA.gen ^ (i : ℕ)) := rfl
      rw [hsm]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have : IsScalarTower F (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪) := by
      refine ⟨fun c u z => ?_⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change qm (algebraMap (Polynomial F) (QfAffRing F) (c • p)) * qm a =
        c • (qm (algebraMap (Polynomial F) (QfAffRing F) p) * qm a)
      rw [Polynomial.smul_eq_C_mul, map_mul, map_mul, mul_assoc]
      change qm (algebraMap F (QfAffRing F) c) * _ = _
      rw [Algebra.smul_def]
      rfl
    exact Module.Finite.trans (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪)
  -- Helper: smooth local parameter step
  have hSmoothStep : ∀ (φ : Polynomial F →+* QfAffRing F) (t : QfAffRing F)
      (hgen : ∀ a : QfAffRing F, ∃ P : Polynomial (Polynomial F), Polynomial.eval₂ φ t P = a)
      (p : Polynomial F) (hp_ne0 : p ≠ 0) (hp_mem : φ p ∈ 𝔪)
      (hp_max' : (Ideal.span ({p} : Set (Polynomial F))).IsMaximal)
      (f : Polynomial (Polynomial F))
      (hf0 : Polynomial.eval₂ φ t f = 0)
      (hf'_nmem : Polynomial.eval₂ φ t f.derivative ∉ 𝔪),
      Submodule.IsPrincipal (Ideal.map toLoc 𝔪) := by
    intro φ t hgen p hp_ne0 hp_mem hp_max' f hf0 hf'_nmem
    have : (Ideal.span ({p} : Set (Polynomial F))).IsMaximal := hp_max'
    let k := Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))
    let _ : Field k := Ideal.Quotient.field _
    let mk_k : Polynomial F →+* k := Ideal.Quotient.mk _
    let emb : k →+* (QfAffRing F ⧸ 𝔪) :=
      Ideal.Quotient.lift (Ideal.span ({p} : Set (Polynomial F))) (qm.comp φ) fun u hu => by
        rw [Ideal.mem_span_singleton] at hu
        rcases hu with ⟨v, rfl⟩
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ hp_mem
    let _ : Algebra k (QfAffRing F ⧸ 𝔪) := emb.toAlgebra
    have hcomp : (algebraMap k (QfAffRing F ⧸ 𝔪)).comp mk_k = qm.comp φ :=
      RingHom.ext fun _ => rfl
    let fbar : Polynomial k := f.map mk_k
    have hfbar_root : Polynomial.aeval (qm t) fbar = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hf0, map_zero]
    have hfbar'_ne : Polynomial.aeval (qm t) fbar.derivative ≠ 0 := by
      rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp,
        ← Polynomial.hom_eval₂]
      exact (Ideal.Quotient.eq_zero_iff_mem).not.mpr hf'_nmem
    have hfbar_ne : fbar ≠ 0 := by
      intro h0
      rw [h0, Polynomial.derivative_zero, map_zero] at hfbar'_ne
      exact hfbar'_ne rfl
    have ht_int : IsIntegral k (qm t) :=
      (isAlgebraic_iff_isIntegral (K := k)).mp ⟨fbar, hfbar_ne, hfbar_root⟩
    let gbar : Polynomial k := minpoly k (qm t)
    have hgdvd : gbar ∣ fbar := minpoly.dvd k (qm t) hfbar_root
    rcases hgdvd with ⟨hbar, hfgh⟩
    have hhbar_ne : Polynomial.aeval (qm t) hbar ≠ 0 := by
      intro hh0
      have hder := congrArg Polynomial.derivative hfgh
      rw [Polynomial.derivative_mul] at hder
      have hev := congrArg (Polynomial.aeval (qm t)) hder
      rw [map_add, map_mul, map_mul, minpoly.aeval, hh0, mul_zero, zero_mul, zero_add] at hev
      exact hfbar'_ne hev
    have hlift_surj : Function.Surjective (Polynomial.mapRingHom mk_k) :=
      Polynomial.map_surjective mk_k Ideal.Quotient.mk_surjective
    obtain ⟨gP, hgP⟩ := hlift_surj gbar
    obtain ⟨hP, hhP⟩ := hlift_surj hbar
    have hgh_sub : (f - gP * hP).map mk_k = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul]
      change fbar - Polynomial.mapRingHom mk_k gP * Polynomial.mapRingHom mk_k hP = 0
      rw [hgP, hhP, hfgh, sub_self]
    obtain ⟨rP, hrP⟩ := poly_div_C_of_map_eq_zero hp_ne0 (f - gP * hP) hgh_sub
    let gA : QfAffRing F := Polynomial.eval₂ φ t gP
    let hA : QfAffRing F := Polynomial.eval₂ φ t hP
    let rA : QfAffRing F := Polynomial.eval₂ φ t rP
    have hgA_mem : gA ∈ 𝔪 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : qm gA = Polynomial.aeval (qm t) gbar := by
        rw [Polynomial.aeval_def, ← hgP]
        change qm (Polynomial.eval₂ φ t gP) =
          Polynomial.eval₂ (algebraMap k _) (qm t) (gP.map mk_k)
        rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
      rw [h1]
      exact minpoly.aeval k (qm t)
    have hhA_nmem : hA ∉ 𝔪 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : qm hA = Polynomial.aeval (qm t) hbar := by
        rw [Polynomial.aeval_def, ← hhP]
        change qm (Polynomial.eval₂ φ t hP) =
          Polynomial.eval₂ (algebraMap k _) (qm t) (hP.map mk_k)
        rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
      rw [h1]
      exact hhbar_ne
    have hrelA : gA * hA = -(φ p * rA) := by
      have hev := congrArg (Polynomial.eval₂ φ t) hrP
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, hf0,
        zero_sub] at hev
      linear_combination -hev
    have hm_le : 𝔪 ≤ Ideal.span ({φ p, gA} : Set (QfAffRing F)) := by
      intro a ha
      obtain ⟨P, rfl⟩ := hgen a
      have hPbar : Polynomial.aeval (qm t) (P.map mk_k) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      obtain ⟨qbar, hPq⟩ := minpoly.dvd k (qm t) hPbar
      obtain ⟨qP, hqP⟩ := hlift_surj qbar
      have hP_sub : (P - gP * qP).map mk_k = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul]
        change P.map mk_k - Polynomial.mapRingHom mk_k gP * Polynomial.mapRingHom mk_k qP = 0
        rw [hgP, hqP, hPq, sub_self]
      obtain ⟨sP, hsP⟩ := poly_div_C_of_map_eq_zero hp_ne0 (P - gP * qP) hP_sub
      have hev := congrArg (Polynomial.eval₂ φ t) hsP
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hev
      have hEq : Polynomial.eval₂ φ t P = φ p * Polynomial.eval₂ φ t sP +
          gA * Polynomial.eval₂ φ t qP := by
        linear_combination hev
      rw [hEq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    refine ⟨⟨toLoc (φ p), ?_⟩⟩
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      refine hm_le.trans ?_
      rw [Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl
      · exact Submodule.subset_span rfl
      · change toLoc gA ∈ Submodule.span Rloc {toLoc (φ p)}
        have hunit : IsUnit (toLoc hA) :=
          IsLocalization.map_units Rloc (⟨hA, hhA_nmem⟩ : 𝔪.primeCompl)
        rcases hunit with ⟨u, hu⟩
        have hg_eq : toLoc gA = (-(toLoc rA) * (u⁻¹ : Rlocˣ)) * toLoc (φ p) := by
          have h1 := congrArg toLoc hrelA
          rw [map_mul, map_neg, map_mul] at h1
          have h2 : toLoc gA * (u : Rloc) = -(toLoc (φ p) * toLoc rA) := by rwa [← hu] at h1
          calc toLoc gA = toLoc gA * (u : Rloc) * (u⁻¹ : Rlocˣ) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
            _ = (-(toLoc (φ p) * toLoc rA)) * (u⁻¹ : Rlocˣ) := by rw [h2]
            _ = (-(toLoc rA) * (u⁻¹ : Rlocˣ)) * toLoc (φ p) := by ring
        rw [hg_eq]
        exact Ideal.mul_mem_left _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem toLoc hp_mem
  rw [← hmax_eq]
  rcases hjac with hDx | hDy
  · refine hSmoothStep (AdjoinRoot.of (qfPolyY F)) (affX F) ?_ pY hpY_ne ?_ ?_
      (qfPolyY F) (AdjoinRoot.eval₂_root (qfPolyY F)) ?_
    · intro a
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective a
      refine ⟨P, ?_⟩
      change Polynomial.eval₂ (AdjoinRoot.of (qfPolyY F)) (AdjoinRoot.root (qfPolyY F)) P =
        AdjoinRoot.mk (qfPolyY F) P
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
      rfl
    · have : pY ∈ pIdeal := by rw [hpY_span]; exact Ideal.subset_span rfl
      exact this
    · rwa [← hpY_span]
    · have hder : Polynomial.eval₂ (AdjoinRoot.of (qfPolyY F)) (affX F) (qfPolyY F).derivative =
          qfDx (affX F) (affY F) 1 := by
        have hderiv : (qfPolyY F).derivative =
            Polynomial.C 3 * Polynomial.X ^ 2
            + Polynomial.C (2 * (-Polynomial.X ^ 2 - 3)) * Polynomial.X
            + Polynomial.C (Polynomial.X ^ 3 + 2 * Polynomial.X + 1) := by
          unfold qfPolyY
          simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
            Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
            zero_mul, zero_add, mul_one, Nat.cast_ofNat]
          simp only [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_pow,
            Polynomial.C_ofNat]
          ring
        rw [hderiv, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, qfDx, affY]
        ring
      rwa [hder]
  · let φX : Polynomial F →+* QfAffRing F :=
      Polynomial.eval₂RingHom (algebraMap F (QfAffRing F)) (affX F)
    have hX_int : IsIntegral F xbar := Algebra.IsIntegral.isIntegral xbar
    let qX : Polynomial F := minpoly F xbar
    have hqX_ne : qX ≠ 0 := minpoly.ne_zero hX_int
    have hqX_irr : Irreducible qX := minpoly.irreducible hX_int
    have hqX_max : (Ideal.span ({qX} : Set (Polynomial F))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hqX_irr
    have hqX_mem : φX qX ∈ 𝔪 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : qm (φX qX) = Polynomial.aeval xbar qX := by
        rw [Polynomial.aeval_def]
        change qm (Polynomial.eval₂ (algebraMap F (QfAffRing F)) (affX F) qX) = _
        rw [Polynomial.hom_eval₂]
        rfl
      rw [h1]
      exact minpoly.aeval F xbar
    let qfPolyX : Polynomial (Polynomial F) :=
      Polynomial.C Polynomial.X * Polynomial.X ^ 3
      + Polynomial.C (-Polynomial.X ^ 2 + 1) * Polynomial.X ^ 2
      + Polynomial.C (2 * Polynomial.X - 3) * Polynomial.X
      + Polynomial.C (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X + 1)
    refine hSmoothStep φX (affY F) ?_ qX hqX_ne hqX_mem hqX_max qfPolyX ?_ ?_
    · intro a
      let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
      have ha : a = ∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i :=
        (pbA.basis.sum_repr a).symm
      rw [ha]
      have hterm : ∀ (p : Polynomial F) (k : ℕ),
          ∃ P : Polynomial (Polynomial F),
            Polynomial.eval₂ φX (affY F) P = AdjoinRoot.of (qfPolyY F) p * (affX F) ^ k := by
        intro p k
        refine ⟨p.map (Polynomial.C) * Polynomial.C (Polynomial.X ^ k), ?_⟩
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
        have hcomp : φX.comp Polynomial.C = algebraMap F (QfAffRing F) := by
          ext c; simp [φX]
        rw [hcomp]
        have hevY : Polynomial.eval₂ (algebraMap F (QfAffRing F)) (affY F) p =
            AdjoinRoot.of (qfPolyY F) p := by
          induction p using Polynomial.induction_on' with
          | add p1 p2 ih1 ih2 => rw [Polynomial.eval₂_add, map_add, ih1, ih2]
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
              Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow]
            rfl
        have hφXk : φX (Polynomial.X ^ k) = (affX F) ^ k := by
          simp [φX]
        rw [hevY, hφXk]
      have hsum : ∀ s : Finset (Fin pbA.dim),
          ∃ P : Polynomial (Polynomial F),
            Polynomial.eval₂ φX (affY F) P =
              ∑ i ∈ s, pbA.basis.repr a i • pbA.basis i := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert i s hi ih =>
          rcases ih with ⟨Ps, hPs⟩
          rcases hterm (pbA.basis.repr a i) i.1 with ⟨Pi, hPi⟩
          refine ⟨Pi + Ps, ?_⟩
          rw [Polynomial.eval₂_add, Finset.sum_insert hi, hPi, hPs, pbA.basis_eq_pow,
            Algebra.smul_def]
          rfl
      exact hsum Finset.univ
    · have hφX_X : φX Polynomial.X = affX F := by simp [φX]
      have hev : Polynomial.eval₂ φX (affY F) qfPolyX = qfPoly (affX F) (affY F) 1 := by
        unfold qfPolyX qfPoly
        rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hφX_X]
        ring
      rw [hev, qfPoly_affX_affY]
    · have hφX_X : φX Polynomial.X = affX F := by simp [φX]
      have hderiv : qfPolyX.derivative =
          Polynomial.C (3 * Polynomial.X) * Polynomial.X ^ 2
          + Polynomial.C (2 * (-Polynomial.X ^ 2 + 1)) * Polynomial.X
          + Polynomial.C (2 * Polynomial.X - 3) := by
        unfold qfPolyX
        simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
          zero_mul, zero_add, mul_one, Nat.cast_ofNat]
        simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg,
          Polynomial.C_pow, Polynomial.C_ofNat, Polynomial.C_1]
        ring
      have hder : Polynomial.eval₂ φX (affY F) qfPolyX.derivative =
          qfDy (affX F) (affY F) 1 := by
        rw [hderiv, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
        simp only [qfDy, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hφX_X]
        ring
      rwa [hder]

/-- Over ANY field `F` with `(13 : F) ≠ 0`, `QfAffRing F` is a Dedekind domain! -/
theorem qfAffRing_isDedekindDomain {F : Type*} [Field F] (h13 : (13 : F) ≠ 0) :
    IsDedekindDomain (QfAffRing F) := by
  have : IsIntegrallyClosed (QfAffRing F) := by
    refine IsIntegrallyClosed.of_localization_maximal fun 𝔪 h𝔪_ne h𝔪_max => ?_
    have hnotfield : ¬ IsField (Localization.AtPrime 𝔪) := by
      intro hf
      have hmax0 : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) = ⊥ :=
        (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf
      rw [← Localization.AtPrime.map_eq_maximalIdeal] at hmax0
      have hcomap : 𝔪 ≤ Ideal.comap (algebraMap (QfAffRing F) (Localization.AtPrime 𝔪)) ⊥ :=
        Ideal.map_le_iff_le_comap.mp (le_of_eq hmax0)
      have hinj : Function.Injective (algebraMap (QfAffRing F) (Localization.AtPrime 𝔪)) :=
        IsLocalization.injective _ 𝔪.primeCompl_le_nonZeroDivisors
      apply h𝔪_ne
      rw [eq_bot_iff]
      intro a ha
      have h0 : algebraMap (QfAffRing F) (Localization.AtPrime 𝔪) a = 0 := hcomap ha
      exact Ideal.mem_bot.mpr (hinj (by rwa [map_zero]))
    have hprinc := qfAffRing_loc_maximalIdeal_isPrincipal h13 𝔪
    have hdvr : IsDiscreteValuationRing (Localization.AtPrime 𝔪) :=
      ((IsDiscreteValuationRing.TFAE (Localization.AtPrime 𝔪) hnotfield).out 1 5).mpr hprinc
    exact inferInstance
  exact { }

instance instIsDedekindDomainQfAffRing (F : Type*) [Field F] [h13 : Fact ((13 : F) ≠ 0)] :
    IsDedekindDomain (QfAffRing F) :=
  qfAffRing_isDedekindDomain h13.out

/-! ## Section 2: Explicit Integer Laurent-Series Branches at Infinity (`P0, P1, P2`) -/

/-- The three projective points at infinity (`Z = 0`) on `Q_f`:
`P0 = (1 : 0 : 0)`, `P1 = (0 : 1 : 0)`, and `P2 = (1 : 1 : 0)`. -/
inductive InfPlace : Type
  | P0
  | P1
  | P2
  deriving DecidableEq, Repr

instance : Fintype InfPlace where
  elems := {.P0, .P1, .P2}
  complete := by rintro (_ | _ | _) <;> simp

/-- Strong-recursion coefficient solver for the cubic Hensel equation
`w + A + B * w + C * w^2 + D * w^3 = 0` in `PowerSeries ℤ` with `A(0) = 0, B(0) = 0, w(0) = 0`. -/
def solveCubicCoeff (A B C D : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    -(A (n + 1)
      + (Finset.Icc 1 (n + 1)).attach.sum (fun ⟨j, hj⟩ =>
          have : n + 1 - j < n + 1 := by rw [Finset.mem_Icc] at hj; omega
          B j * solveCubicCoeff A B C D (n + 1 - j))
      + (Finset.range (n + 2)).attach.sum (fun ⟨j, _⟩ =>
          C j * (Finset.Ico 1 (n + 1 - j)).attach.sum (fun ⟨i, hi⟩ =>
            have : i < n + 1 := by rw [Finset.mem_Ico] at hi; omega
            have : n + 1 - j - i < n + 1 := by rw [Finset.mem_Ico] at hi; omega
            solveCubicCoeff A B C D i * solveCubicCoeff A B C D (n + 1 - j - i)))
      + (Finset.range (n + 2)).attach.sum (fun ⟨j, _⟩ =>
          D j * (Finset.Ico 1 (n + 1 - j)).attach.sum (fun ⟨i, hi⟩ =>
            have : i < n + 1 := by rw [Finset.mem_Ico] at hi; omega
            (Finset.Ico 1 (n + 1 - j - i)).attach.sum (fun ⟨k, hk⟩ =>
              have : k < n + 1 := by rw [Finset.mem_Ico] at hk; omega
              have : n + 1 - j - i - k < n + 1 := by rw [Finset.mem_Ico] at hk; omega
              solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
                solveCubicCoeff A B C D (n + 1 - j - i - k)))))
termination_by n => n

private lemma solveCubicCoeff_succ (A B C D : ℕ → ℤ) (n : ℕ) :
    solveCubicCoeff A B C D (n + 1) =
    -(A (n + 1)
      + ∑ j ∈ Finset.Icc 1 (n + 1), B j * solveCubicCoeff A B C D (n + 1 - j)
      + ∑ j ∈ Finset.range (n + 2), C j *
          (∑ i ∈ Finset.Ico 1 (n + 1 - j),
            solveCubicCoeff A B C D i * solveCubicCoeff A B C D (n + 1 - j - i))
      + ∑ j ∈ Finset.range (n + 2), D j *
          (∑ i ∈ Finset.Ico 1 (n + 1 - j),
            ∑ k ∈ Finset.Ico 1 (n + 1 - j - i),
              solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
                solveCubicCoeff A B C D (n + 1 - j - i - k))) := by
  conv_lhs => rw [solveCubicCoeff]
  have h1 : (Finset.Icc 1 (n + 1)).attach.sum (fun x =>
      B x.1 * solveCubicCoeff A B C D (n + 1 - x.1)) =
      ∑ j ∈ Finset.Icc 1 (n + 1), B j * solveCubicCoeff A B C D (n + 1 - j) :=
    Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun j => B j * solveCubicCoeff A B C D (n + 1 - j))
  have h2 : (Finset.range (n + 2)).attach.sum (fun x =>
      C x.1 * (Finset.Ico 1 (n + 1 - x.1)).attach.sum (fun y =>
        solveCubicCoeff A B C D y.1 * solveCubicCoeff A B C D (n + 1 - x.1 - y.1))) =
      ∑ j ∈ Finset.range (n + 2), C j *
        (∑ i ∈ Finset.Ico 1 (n + 1 - j),
          solveCubicCoeff A B C D i * solveCubicCoeff A B C D (n + 1 - j - i)) := by
    have hin : ∀ j, (Finset.Ico 1 (n + 1 - j)).attach.sum (fun y =>
        solveCubicCoeff A B C D y.1 * solveCubicCoeff A B C D (n + 1 - j - y.1)) =
        ∑ i ∈ Finset.Ico 1 (n + 1 - j),
          solveCubicCoeff A B C D i * solveCubicCoeff A B C D (n + 1 - j - i) := fun j =>
      Finset.sum_attach _ (fun i =>
        solveCubicCoeff A B C D i * solveCubicCoeff A B C D (n + 1 - j - i))
    simp_rw [hin]
    exact Finset.sum_attach _ (fun j => C j *
      ∑ i ∈ Finset.Ico 1 (n + 1 - j),
        solveCubicCoeff A B C D i * solveCubicCoeff A B C D (n + 1 - j - i))
  have h3 : (Finset.range (n + 2)).attach.sum (fun x =>
      D x.1 * (Finset.Ico 1 (n + 1 - x.1)).attach.sum (fun y =>
        (Finset.Ico 1 (n + 1 - x.1 - y.1)).attach.sum (fun z =>
          solveCubicCoeff A B C D y.1 * solveCubicCoeff A B C D z.1 *
            solveCubicCoeff A B C D (n + 1 - x.1 - y.1 - z.1)))) =
      ∑ j ∈ Finset.range (n + 2), D j *
        (∑ i ∈ Finset.Ico 1 (n + 1 - j),
          ∑ k ∈ Finset.Ico 1 (n + 1 - j - i),
            solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
              solveCubicCoeff A B C D (n + 1 - j - i - k)) := by
    have hin2 : ∀ j i, (Finset.Ico 1 (n + 1 - j - i)).attach.sum (fun z =>
        solveCubicCoeff A B C D i * solveCubicCoeff A B C D z.1 *
          solveCubicCoeff A B C D (n + 1 - j - i - z.1)) =
        ∑ k ∈ Finset.Ico 1 (n + 1 - j - i),
          solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
            solveCubicCoeff A B C D (n + 1 - j - i - k) := fun j i =>
      Finset.sum_attach _ (fun k =>
        solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
          solveCubicCoeff A B C D (n + 1 - j - i - k))
    simp_rw [hin2]
    have hin1 : ∀ j, (Finset.Ico 1 (n + 1 - j)).attach.sum (fun y =>
        ∑ k ∈ Finset.Ico 1 (n + 1 - j - y.1),
          solveCubicCoeff A B C D y.1 * solveCubicCoeff A B C D k *
            solveCubicCoeff A B C D (n + 1 - j - y.1 - k)) =
        ∑ i ∈ Finset.Ico 1 (n + 1 - j),
          ∑ k ∈ Finset.Ico 1 (n + 1 - j - i),
            solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
              solveCubicCoeff A B C D (n + 1 - j - i - k) := fun j =>
      Finset.sum_attach _ (fun i =>
        ∑ k ∈ Finset.Ico 1 (n + 1 - j - i),
          solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
            solveCubicCoeff A B C D (n + 1 - j - i - k))
    simp_rw [hin1]
    exact Finset.sum_attach _ (fun j => D j *
      ∑ i ∈ Finset.Ico 1 (n + 1 - j),
        ∑ k ∈ Finset.Ico 1 (n + 1 - j - i),
          solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
            solveCubicCoeff A B C D (n + 1 - j - i - k))
  rw [h1, h2, h3]

/-- The power series in `PowerSeries ℤ` produced by `solveCubicCoeff`. -/
noncomputable def solveCubicPS (A B C D : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (solveCubicCoeff A B C D)

private lemma coeff_sq_of_coeff0_zero (w : PowerSeries ℤ) (hw0 : PowerSeries.coeff 0 w = 0) (m : ℕ) :
    PowerSeries.coeff m (w ^ 2) =
      ∑ i ∈ Finset.Ico 1 m, PowerSeries.coeff i w * PowerSeries.coeff (m - i) w := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i w * PowerSeries.coeff j w) m]
  cases m with
  | zero => simp [hw0]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, hw0, mul_zero, add_zero]
    rw [Finset.sum_range_succ', Nat.sub_zero, hw0, zero_mul, add_zero]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro i1 _ i2 _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
    · intro i _; rfl

private lemma coeff_cube_of_coeff0_zero (w : PowerSeries ℤ) (hw0 : PowerSeries.coeff 0 w = 0) (m : ℕ) :
    PowerSeries.coeff m (w ^ 3) =
      ∑ i ∈ Finset.Ico 1 m, ∑ k ∈ Finset.Ico 1 (m - i),
        PowerSeries.coeff i w * PowerSeries.coeff k w * PowerSeries.coeff (m - i - k) w := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i w * PowerSeries.coeff j (w ^ 2)) m]
  cases m with
  | zero => simp [hw0]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, coeff_sq_of_coeff0_zero w hw0 0]
    simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le _), Finset.sum_empty, mul_zero, add_zero]
    rw [Finset.sum_range_succ', hw0, zero_mul, add_zero]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
    · intro i1 _ i2 _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
    · intro i _
      rw [coeff_sq_of_coeff0_zero w hw0 (m + 1 - (i + 1)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring

theorem solveCubicPS_eq_zero (A B C D : ℕ → ℤ) (hA0 : A 0 = 0) (hB0 : B 0 = 0) :
    let w := solveCubicPS A B C D
    w + PowerSeries.mk A + PowerSeries.mk B * w + PowerSeries.mk C * w ^ 2
      + PowerSeries.mk D * w ^ 3 = 0 := by
  intro w
  have hw0 : PowerSeries.coeff 0 w = 0 := by
    simp [w, solveCubicPS, solveCubicCoeff]
  ext n
  simp only [map_add, map_zero]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    simp [w, solveCubicPS, solveCubicCoeff, hA0, hB0]
  | succ n =>
    have hBw : PowerSeries.coeff (n + 1) (PowerSeries.mk B * w) =
        ∑ j ∈ Finset.Icc 1 (n + 1), B j * solveCubicCoeff A B C D (n + 1 - j) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (PowerSeries.mk B) * PowerSeries.coeff j w) (n + 1)]
      rw [Finset.sum_range_succ', PowerSeries.coeff_mk, hB0, zero_mul, add_zero]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro i1 _ i2 _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
      · intro i _; simp [w, solveCubicPS]
    have hCw2 : PowerSeries.coeff (n + 1) (PowerSeries.mk C * w ^ 2) =
        ∑ j ∈ Finset.range (n + 2), C j *
          (∑ i ∈ Finset.Ico 1 (n + 1 - j),
            solveCubicCoeff A B C D i * solveCubicCoeff A B C D (n + 1 - j - i)) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (PowerSeries.mk C) * PowerSeries.coeff j (w ^ 2)) (n + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_mk, coeff_sq_of_coeff0_zero w hw0]
      simp [w, solveCubicPS]
    have hDw3 : PowerSeries.coeff (n + 1) (PowerSeries.mk D * w ^ 3) =
        ∑ j ∈ Finset.range (n + 2), D j *
          (∑ i ∈ Finset.Ico 1 (n + 1 - j),
            ∑ k ∈ Finset.Ico 1 (n + 1 - j - i),
              solveCubicCoeff A B C D i * solveCubicCoeff A B C D k *
                solveCubicCoeff A B C D (n + 1 - j - i - k)) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (PowerSeries.mk D) * PowerSeries.coeff j (w ^ 3)) (n + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_mk, coeff_cube_of_coeff0_zero w hw0]
      simp [w, solveCubicPS]
    rw [hBw, hCw2, hDw3]
    have hwn : PowerSeries.coeff (n + 1) w = solveCubicCoeff A B C D (n + 1) :=
      PowerSeries.coeff_mk (n + 1) _
    have hAn : PowerSeries.coeff (n + 1) (PowerSeries.mk A) = A (n + 1) :=
      PowerSeries.coeff_mk (n + 1) _
    rw [hwn, hAn, solveCubicCoeff_succ]
    ring

private def cA0 : ℕ → ℤ | 1 => 1 | 2 => -3 | 3 => 2 | 4 => 2 | 5 => -3 | 6 => 1 | _ => 0
private def cB0 : ℕ → ℤ | 1 => 1 | 2 => -6 | 3 => 2 | 4 => 1 | _ => 0
private def cC0 : ℕ → ℤ | 0 => 2 | 2 => -3 | _ => 0
private def cD0 : ℕ → ℤ | 0 => 1 | _ => 0

private def cA1 : ℕ → ℤ | 1 => 1 | 2 => -3 | 3 => 1 | _ => 0
private def cB1 : ℕ → ℤ | 2 => 2 | 3 => 1 | _ => 0
private def cC1 : ℕ → ℤ | 1 => -1 | 3 => -3 | _ => 0
private def cD1 : ℕ → ℤ | 3 => 1 | _ => 0

private def cA2 : ℕ → ℤ | 1 => -1 | 3 => 2 | 4 => -1 | _ => 0
private def cB2 : ℕ → ℤ | 1 => -3 | 2 => 4 | 3 => -1 | _ => 0
private def cC2 : ℕ → ℤ | 0 => 1 | 1 => -3 | 2 => 3 | _ => 0
private def cD2 : ℕ → ℤ | 1 => -1 | _ => 0

/-- The three integer power series `w0Z, w1Z, w2Z ∈ ℤ[[t]]` parametrizing the branches
at `P0 = (1,0,0)`, `P1 = (0,1,0)`, and `P2 = (1,1,0)`. -/
noncomputable def w0Z : PowerSeries ℤ := solveCubicPS cA0 cB0 cC0 cD0
noncomputable def w1Z : PowerSeries ℤ := solveCubicPS cA1 cB1 cC1 cD1
noncomputable def w2Z : PowerSeries ℤ := solveCubicPS cA2 cB2 cC2 cD2

private lemma powerSeries_mk_eq_poly (c : ℕ → ℤ) (N : ℕ) (h0 : ∀ n > N, c n = 0) :
    PowerSeries.mk c = ∑ k ∈ Finset.range (N + 1), PowerSeries.C (c k) * PowerSeries.X ^ k := by
  ext n
  rw [PowerSeries.coeff_mk, map_sum]
  by_cases hn : n ≤ N
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      rw [PowerSeries.coeff_C_mul_X_pow]
      simp [hkn.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [h0 n (by omega)]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [PowerSeries.coeff_C_mul_X_pow]
    simp [show n ≠ k by omega]

theorem w0Z_eq :
    (1 + w0Z) ^ 3 - (1 + 3 * PowerSeries.X ^ 2) * (1 + w0Z) ^ 2
      + (PowerSeries.X + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * (1 + w0Z)
      + (PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6) = 0 := by
  have h := solveCubicPS_eq_zero cA0 cB0 cC0 cD0 rfl rfl
  have hA : PowerSeries.mk cA0 =
      PowerSeries.X - 3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4
        - 3 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 := by
    rw [powerSeries_mk_eq_poly cA0 6 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cA0, map_zero,
      map_one, map_neg, map_ofNat]
    ring
  have hB : PowerSeries.mk cB0 =
      PowerSeries.X - 6 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    rw [powerSeries_mk_eq_poly cB0 4 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cB0, map_zero,
      map_one, map_neg, map_ofNat]
    ring
  have hC : PowerSeries.mk cC0 = 2 - 3 * PowerSeries.X ^ 2 := by
    rw [powerSeries_mk_eq_poly cC0 2 (fun n hn => by
      match n with | 0 | 1 | 2 => omega | _ + 3 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cC0, map_zero,
      map_neg, map_ofNat]
    ring
  have hD : PowerSeries.mk cD0 = 1 := by
    rw [powerSeries_mk_eq_poly cD0 0 (fun n hn => by match n with | 0 => omega | _ + 1 => rfl)]
    simp [cD0]
  change w0Z + PowerSeries.mk cA0 + PowerSeries.mk cB0 * w0Z + PowerSeries.mk cC0 * w0Z ^ 2
      + PowerSeries.mk cD0 * w0Z ^ 3 = 0 at h
  rw [hA, hB, hC, hD] at h
  linear_combination h

theorem w1Z_eq :
    PowerSeries.X ^ 3 * w1Z ^ 3 - (PowerSeries.X + 3 * PowerSeries.X ^ 3) * w1Z ^ 2
      + (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * w1Z
      + (PowerSeries.X - 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 0 := by
  have h := solveCubicPS_eq_zero cA1 cB1 cC1 cD1 rfl rfl
  have hA : PowerSeries.mk cA1 =
      PowerSeries.X - 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    rw [powerSeries_mk_eq_poly cA1 3 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cA1, map_zero,
      map_one, map_neg, map_ofNat]
    ring
  have hB : PowerSeries.mk cB1 = 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    rw [powerSeries_mk_eq_poly cB1 3 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cB1, map_zero,
      map_one, map_ofNat]
    ring
  have hC : PowerSeries.mk cC1 = -PowerSeries.X - 3 * PowerSeries.X ^ 3 := by
    rw [powerSeries_mk_eq_poly cC1 3 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cC1, map_zero,
      map_one, map_neg, map_ofNat]
    ring
  have hD : PowerSeries.mk cD1 = PowerSeries.X ^ 3 := by
    rw [powerSeries_mk_eq_poly cD1 3 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cD1, map_zero,
      map_one]
    ring
  change w1Z + PowerSeries.mk cA1 + PowerSeries.mk cB1 * w1Z + PowerSeries.mk cC1 * w1Z ^ 2
      + PowerSeries.mk cD1 * w1Z ^ 3 = 0 at h
  rw [hA, hB, hC, hD] at h
  linear_combination h

theorem w2Z_eq :
    PowerSeries.X * (1 + w2Z) ^ 3 - (1 + 3 * PowerSeries.X ^ 2) * (1 + w2Z) ^ 2
      + (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * (1 + w2Z)
      + (PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) = 0 := by
  have h := solveCubicPS_eq_zero cA2 cB2 cC2 cD2 rfl rfl
  have hA : PowerSeries.mk cA2 =
      -PowerSeries.X + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 := by
    rw [powerSeries_mk_eq_poly cA2 4 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cA2, map_zero,
      map_one, map_neg, map_ofNat]
    ring
  have hB : PowerSeries.mk cB2 =
      -3 * PowerSeries.X + 4 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    rw [powerSeries_mk_eq_poly cB2 3 (fun n hn => by
      match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cB2, map_zero,
      map_one, map_neg, map_ofNat]
    ring
  have hC : PowerSeries.mk cC2 = 1 - 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 := by
    rw [powerSeries_mk_eq_poly cC2 2 (fun n hn => by
      match n with | 0 | 1 | 2 => omega | _ + 3 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cC2,
      map_one, map_neg, map_ofNat]
    ring
  have hD : PowerSeries.mk cD2 = -PowerSeries.X := by
    rw [powerSeries_mk_eq_poly cD2 1 (fun n hn => by
      match n with | 0 | 1 => omega | _ + 2 => rfl)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, cD2, map_zero,
      map_one, map_neg]
    ring
  change w2Z + PowerSeries.mk cA2 + PowerSeries.mk cB2 * w2Z + PowerSeries.mk cC2 * w2Z ^ 2
      + PowerSeries.mk cD2 * w2Z ^ 3 = 0 at h
  rw [hA, hB, hC, hD] at h
  linear_combination -h

theorem w0Z_coeff_zero : PowerSeries.coeff 0 w0Z = 0 := by
  simp [w0Z, solveCubicPS, solveCubicCoeff]

theorem w1Z_coeff_zero : PowerSeries.coeff 0 w1Z = 0 := by
  simp [w1Z, solveCubicPS, solveCubicCoeff]

theorem w1Z_coeff_one : PowerSeries.coeff 1 w1Z = -1 := by
  rw [w1Z, solveCubicPS, PowerSeries.coeff_mk, solveCubicCoeff_succ]
  simp [cA1, cB1, cC1, cD1, solveCubicCoeff]

theorem w2Z_coeff_zero : PowerSeries.coeff 0 w2Z = 0 := by
  simp [w2Z, solveCubicPS, solveCubicCoeff]

/-- Helper for exact order of a Laurent series from its first nonzero coefficient. -/
theorem laurent_order_eq {F : Type*} [Field F] {s : LaurentSeries F} {g : ℤ}
    (hg : s.coeff g ≠ 0) (hlt : ∀ j < g, s.coeff j = 0) : s.order = g := by
  have hne : s ≠ 0 := fun h => hg (by rw [h, HahnSeries.coeff_zero])
  have htop : s.orderTop = (g : WithTop ℤ) := by
    refine HahnSeries.orderTop_eq_of_le (by simpa [HahnSeries.mem_support] using hg) ?_
    intro j hj
    rw [HahnSeries.mem_support] at hj
    by_contra hlt'
    exact hj (hlt j (lt_of_not_ge hlt'))
  have heq : (s.order : WithTop ℤ) = (g : WithTop ℤ) := by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, htop]
  exact WithTop.coe_injective heq

/-- The uniformizer `t = X` in `LaurentSeries F` (`F((t))`). -/
noncomputable def laurentT (F : Type*) [Field F] : LaurentSeries F :=
  HahnSeries.single (1 : ℤ) (1 : F)

/-- `t⁻¹` in `LaurentSeries F` (image of `Y` at `Y = ∞`). -/
noncomputable def laurentTInv (F : Type*) [Field F] : LaurentSeries F :=
  HahnSeries.single (-1 : ℤ) (1 : F)

theorem laurentT_mul_inv (F : Type*) [Field F] :
    laurentT F * laurentTInv F = 1 := by
  simp [laurentT, laurentTInv, HahnSeries.single_mul_single]

theorem laurentT_ne_zero (F : Type*) [Field F] : laurentT F ≠ 0 := by
  intro h
  have := congrArg (fun s : LaurentSeries F => s.coeff 1) h
  simp [laurentT] at this

theorem laurentTInv_eq_inv (F : Type*) [Field F] :
    laurentTInv F = (laurentT F)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (laurentT_mul_inv F)).symm

/-- Map `PowerSeries ℤ →+* LaurentSeries F` sending `X ↦ t`. -/
noncomputable def psIntToLaurent (F : Type*) [Field F] : PowerSeries ℤ →+* LaurentSeries F :=
  (HahnSeries.ofPowerSeries ℤ F).comp (PowerSeries.map (Int.castRingHom F))

theorem psIntToLaurent_coeff_ofNat (F : Type*) [Field F] (s : PowerSeries ℤ) (n : ℕ) :
    (psIntToLaurent F s).coeff (n : ℤ) = ((PowerSeries.coeff (R := ℤ) n s : ℤ) : F) := by
  change ((HahnSeries.ofPowerSeries ℤ F) (PowerSeries.map (Int.castRingHom F) s)).coeff (n : ℤ) = _
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map]
  rfl

theorem psIntToLaurent_coeff_neg (F : Type*) [Field F] (s : PowerSeries ℤ) {k : ℤ} (hk : k < 0) :
    (psIntToLaurent F s).coeff k = 0 := by
  change ((HahnSeries.ofPowerSeries ℤ F) (PowerSeries.map (Int.castRingHom F) s)).coeff k = 0
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  intro hmem
  rcases hmem with ⟨n, hn⟩
  change (n : ℤ) = k at hn
  omega

theorem psIntToLaurent_X (F : Type*) [Field F] :
    psIntToLaurent F PowerSeries.X = laurentT F := by
  ext n
  cases n with
  | ofNat k =>
    change (psIntToLaurent F PowerSeries.X).coeff (k : ℤ) = (laurentT F).coeff (k : ℤ)
    rw [psIntToLaurent_coeff_ofNat, PowerSeries.coeff_X (R := ℤ), laurentT, HahnSeries.coeff_single]
    by_cases hk : k = 1
    · subst hk; simp
    · have hk' : (1 : ℤ) ≠ (k : ℤ) := by omega
      simp [hk]
  | negSucc k =>
    rw [psIntToLaurent_coeff_neg F PowerSeries.X (by omega), laurentT, HahnSeries.coeff_single]
    simp

/-- Embedding `F[Y] →+* F((t))` sending `Y ↦ t⁻¹`. -/
noncomputable def polyToLaurentInfty (F : Type*) [Field F] : Polynomial F →+* LaurentSeries F :=
  Polynomial.eval₂RingHom (HahnSeries.C) (laurentTInv F)

theorem polyToLaurentInfty_coeff (F : Type*) [Field F] (p : Polynomial F) (k : ℤ) :
    (polyToLaurentInfty F p).coeff k = if k ≤ 0 then p.coeff (-k).toNat else 0 := by
  induction p using Polynomial.induction_on' generalizing k with
  | add p1 p2 ih1 ih2 =>
    rw [map_add, HahnSeries.coeff_add, ih1, ih2]
    split_ifs <;> simp
  | monomial n c =>
    rw [polyToLaurentInfty, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    have hpow : (laurentTInv F) ^ n = HahnSeries.single (-(n : ℤ)) (1 : F) := by
      induction n with
      | zero => simp [HahnSeries.single_zero_one]
      | succ m ih =>
        rw [pow_succ, ih, laurentTInv, HahnSeries.single_mul_single, one_mul]
        congr 1; push_cast; ring
    rw [hpow]
    have hmul : (HahnSeries.C c : LaurentSeries F) * HahnSeries.single (-(n : ℤ)) 1 =
        HahnSeries.single (-(n : ℤ)) c := by
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    rw [hmul, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases hk : k ≤ 0
    · simp only [hk, ↓reduceIte]
      by_cases hkn : k = -(n : ℤ)
      · subst hkn; simp
      · have hnat : (-k).toNat ≠ n := by omega
        simp [hkn, Finsupp.single_eq_of_ne hnat]
    · have hkn : k ≠ -(n : ℤ) := by omega
      simp only [hk, hkn, ↓reduceIte]

theorem polyToLaurentInfty_order (F : Type*) [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    (polyToLaurentInfty F p).order = -(p.natDegree : ℤ) := by
  refine laurent_order_eq ?_ ?_
  · rw [polyToLaurentInfty_coeff]
    have hle : -(p.natDegree : ℤ) ≤ 0 := by omega
    simp only [hle, ↓reduceIte, neg_neg, Int.toNat_natCast]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  · intro j hj
    rw [polyToLaurentInfty_coeff]
    split_ifs with h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

theorem polyToLaurentInfty_injective (F : Type*) [Field F] :
    Function.Injective (polyToLaurentInfty F) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  have hc := congrArg (fun s : LaurentSeries F => s.coeff (-(p.natDegree : ℤ))) hp
  rw [polyToLaurentInfty_coeff] at hc
  have hle : -(p.natDegree : ℤ) ≤ 0 := by omega
  simp only [hle, ↓reduceIte, neg_neg, Int.toNat_natCast, HahnSeries.coeff_zero] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hne hc

/-- Embedding `RatFunc F →+* LaurentSeries F` sending `Y ↦ t⁻¹`. -/
noncomputable def ratFuncToLaurent (F : Type*) [Field F] : RatFunc F →+* LaurentSeries F :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial F))
    (g := polyToLaurentInfty F)
    (fun y => isUnit_iff_ne_zero.mpr fun h0 =>
      (nonZeroDivisors.ne_zero y.2) (polyToLaurentInfty_injective F (by rwa [map_zero])))

theorem ratFuncToLaurent_algebraMap (F : Type*) [Field F] (p : Polynomial F) :
    ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) p) = polyToLaurentInfty F p :=
  IsLocalization.lift_eq _ p

theorem ratFuncToLaurent_order (F : Type*) [Field F] {r : RatFunc F} (hr : r ≠ 0) :
    (ratFuncToLaurent F r).order = -r.intDegree := by
  have hnum_ne : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hr_eq : r = algebraMap (Polynomial F) (RatFunc F) r.num /
      algebraMap (Polynomial F) (RatFunc F) r.denom := (RatFunc.num_div_denom r).symm
  have hnum_l : polyToLaurentInfty F r.num ≠ 0 := fun h =>
    hnum_ne (polyToLaurentInfty_injective F (by rwa [map_zero]))
  have hden_l : polyToLaurentInfty F r.denom ≠ 0 := fun h =>
    hden_ne (polyToLaurentInfty_injective F (by rwa [map_zero]))
  have hr_l : ratFuncToLaurent F r = polyToLaurentInfty F r.num / polyToLaurentInfty F r.denom := by
    conv_lhs => rw [hr_eq]
    rw [map_div₀, ratFuncToLaurent_algebraMap, ratFuncToLaurent_algebraMap]
  have hmul : ratFuncToLaurent F r * polyToLaurentInfty F r.denom = polyToLaurentInfty F r.num := by
    rw [hr_l, div_mul_cancel₀ _ hden_l]
  have hrl_ne : ratFuncToLaurent F r ≠ 0 := fun h => by
    rw [h, zero_mul] at hmul; exact hnum_l hmul.symm
  have hord := congrArg HahnSeries.order hmul
  rw [HahnSeries.order_mul hrl_ne hden_l, polyToLaurentInfty_order F hnum_ne,
    polyToLaurentInfty_order F hden_ne] at hord
  have hdeg : r.intDegree = (r.num.natDegree : ℤ) - (r.denom.natDegree : ℤ) := by
    conv_lhs => rw [hr_eq]
    rw [RatFunc.intDegree_div (by simpa) (by simpa), RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial]
  omega

/-- The three Laurent series roots `α₀, α₁, α₂ ∈ F((t))` of `qfPolyY(X, t⁻¹) = 0`. -/
noncomputable def infAlpha (F : Type*) [Field F] : InfPlace → LaurentSeries F
  | .P0 => (laurentTInv F) ^ 2 * (1 + psIntToLaurent F w0Z)
  | .P1 => psIntToLaurent F w1Z
  | .P2 => laurentTInv F * (1 + psIntToLaurent F w2Z)

theorem infAlpha_order_P0 (F : Type*) [Field F] : (infAlpha F .P0).order = -2 := by
  have hc0 : (1 + psIntToLaurent F w0Z).coeff 0 = (1 : F) := by
    have h0 := psIntToLaurent_coeff_ofNat F w0Z 0
    rw [Nat.cast_zero, w0Z_coeff_zero, Int.cast_zero] at h0
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one]
    simp [h0]
  have h1 : (1 + psIntToLaurent F w0Z).order = 0 := by
    refine laurent_order_eq (by rw [hc0]; exact one_ne_zero) ?_
    intro j hj
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, psIntToLaurent_coeff_neg F w0Z hj]
    simp [ne_of_lt hj]
  have hpow : (laurentTInv F) ^ 2 = HahnSeries.single (-2 : ℤ) (1 : F) := by
    rw [sq, laurentTInv, HahnSeries.single_mul_single, one_mul]; rfl
  have hne1 : (laurentTInv F) ^ 2 ≠ 0 := by
    rw [hpow]; intro h
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg (fun s : LaurentSeries F => s.coeff (-2)) h)
  have hne2 : 1 + psIntToLaurent F w0Z ≠ 0 := fun h =>
    one_ne_zero (by rw [← hc0, h, HahnSeries.coeff_zero])
  rw [infAlpha, HahnSeries.order_mul hne1 hne2, hpow,
    HahnSeries.order_single (a := (-2 : ℤ)) (r := (1 : F)) one_ne_zero, h1, add_zero]

theorem infAlpha_order_P1 (F : Type*) [Field F] : (infAlpha F .P1).order = 1 := by
  have hc1 : (psIntToLaurent F w1Z).coeff 1 = (-1 : F) := by
    have h1 := psIntToLaurent_coeff_ofNat F w1Z 1
    rw [Nat.cast_one, w1Z_coeff_one, Int.cast_neg, Int.cast_one] at h1
    exact h1
  refine laurent_order_eq (by change (psIntToLaurent F w1Z).coeff 1 ≠ 0; rw [hc1]; exact neg_ne_zero.mpr one_ne_zero) ?_
  intro j hj
  change (psIntToLaurent F w1Z).coeff j = 0
  by_cases hj0 : j < 0
  · exact psIntToLaurent_coeff_neg F w1Z hj0
  · have hjeq : j = 0 := by omega
    subst hjeq
    have h0 := psIntToLaurent_coeff_ofNat F w1Z 0
    rw [Nat.cast_zero, w1Z_coeff_zero, Int.cast_zero] at h0
    exact h0

theorem infAlpha_order_P2 (F : Type*) [Field F] : (infAlpha F .P2).order = -1 := by
  have hc0 : (1 + psIntToLaurent F w2Z).coeff 0 = (1 : F) := by
    have h0 := psIntToLaurent_coeff_ofNat F w2Z 0
    rw [Nat.cast_zero, w2Z_coeff_zero, Int.cast_zero] at h0
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one]
    simp [h0]
  have h1 : (1 + psIntToLaurent F w2Z).order = 0 := by
    refine laurent_order_eq (by rw [hc0]; exact one_ne_zero) ?_
    intro j hj
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, psIntToLaurent_coeff_neg F w2Z hj]
    simp [ne_of_lt hj]
  have hne1 : laurentTInv F ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [laurentTInv] using congrArg (fun s : LaurentSeries F => s.coeff (-1)) h)
  have hne2 : 1 + psIntToLaurent F w2Z ≠ 0 := fun h =>
    one_ne_zero (by rw [← hc0, h, HahnSeries.coeff_zero])
  rw [infAlpha, HahnSeries.order_mul hne1 hne2, laurentTInv,
    HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero, h1, add_zero]

theorem infAlpha_is_root (F : Type*) [Field F] (p : InfPlace) :
    Polynomial.eval₂ (ratFuncToLaurent F) (infAlpha F p) (qfPolyY_ratFunc F) = 0 := by
  unfold qfPolyY_ratFunc
  rw [Polynomial.eval₂_map]
  have hcomp : (ratFuncToLaurent F).comp (algebraMap (Polynomial F) (RatFunc F)) =
      polyToLaurentInfty F := by
    refine RingHom.ext fun q => ratFuncToLaurent_algebraMap F q
  rw [hcomp]
  have hpolyX : polyToLaurentInfty F Polynomial.X = laurentTInv F := by
    simp [polyToLaurentInfty]
  have hev : Polynomial.eval₂ (polyToLaurentInfty F) (infAlpha F p) (qfPolyY F) =
      qfPoly (infAlpha F p) (laurentTInv F) 1 := by
    unfold qfPolyY qfPoly
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hpolyX]
    ring
  rw [hev]
  have ht0 : laurentT F ≠ 0 := laurentT_ne_zero F
  cases p with
  | P0 =>
    have h0 := congrArg (psIntToLaurent F) w0Z_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat,
      psIntToLaurent_X] at h0
    rw [infAlpha, laurentTInv_eq_inv]
    simp only [qfPoly]
    field_simp [ht0]
    linear_combination h0
  | P1 =>
    have h1 := congrArg (psIntToLaurent F) w1Z_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat,
      psIntToLaurent_X] at h1
    rw [infAlpha, laurentTInv_eq_inv]
    simp only [qfPoly]
    field_simp [ht0]
    linear_combination h1
  | P2 =>
    have h2 := congrArg (psIntToLaurent F) w2Z_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat,
      psIntToLaurent_X] at h2
    rw [infAlpha, laurentTInv_eq_inv]
    simp only [qfPoly]
    field_simp [ht0]
    linear_combination h2

/-- The three Laurent-series embeddings `ι_p : QfFuncField F →+* LaurentSeries F` at `P0, P1, P2`. -/
noncomputable def infEmb (F : Type*) [Field F] (p : InfPlace) :
    QfFuncField F →+* LaurentSeries F :=
  AdjoinRoot.lift (ratFuncToLaurent F) (infAlpha F p) (infAlpha_is_root F p)

theorem infEmb_of (F : Type*) [Field F] (p : InfPlace) (r : RatFunc F) :
    infEmb F p (AdjoinRoot.of (qfPolyY_ratFunc F) r) = ratFuncToLaurent F r := by
  simp [infEmb]

theorem infEmb_root (F : Type*) [Field F] (p : InfPlace) :
    infEmb F p (AdjoinRoot.root (qfPolyY_ratFunc F)) = infAlpha F p := by
  simp [infEmb]

theorem infEmb_injective (F : Type*) [Field F] (p : InfPlace) :
    Function.Injective (infEmb F p) :=
  (infEmb F p).injective

/-- The three infinite roots `α₀, α₁, α₂` are pairwise distinct (their `t`-orders are `-2, 1, -1`). -/
theorem infAlpha_injective (F : Type*) [Field F] : Function.Injective (infAlpha F) := by
  intro p q h
  have ho := congrArg HahnSeries.order h
  cases p <;> cases q <;>
    simp [infAlpha_order_P0, infAlpha_order_P1, infAlpha_order_P2] at ho ⊢

/-- **Norm & Trace Splitting at Infinity** via `3 × 3` Vandermonde diagonalization! -/
theorem infEmb_norm_and_trace (F : Type*) [Field F] (f : QfFuncField F) :
    ratFuncToLaurent F (qfFuncFieldNorm F f) =
      infEmb F .P0 f * infEmb F .P1 f * infEmb F .P2 f ∧
    ratFuncToLaurent F (Algebra.trace (RatFunc F) (QfFuncField F) f) =
      infEmb F .P0 f + infEmb F .P1 f + infEmb F .P2 f := by
  let pb := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hdim : pb.dim = 3 := by simp [pb, qfPolyY_ratFunc_natDegree]
  let b : Module.Basis (Fin 3) (RatFunc F) (QfFuncField F) :=
    pb.basis.reindex (finCongr hdim)
  let M : Matrix (Fin 3) (Fin 3) (RatFunc F) :=
    LinearMap.toMatrix b b (Algebra.lmul (RatFunc F) (QfFuncField F) f)
  let ML : Matrix (Fin 3) (Fin 3) (LaurentSeries F) := M.map (ratFuncToLaurent F)
  let α : Fin 3 → LaurentSeries F := ![infAlpha F .P0, infAlpha F .P1, infAlpha F .P2]
  let ι : Fin 3 → (QfFuncField F →+* LaurentSeries F) :=
    ![infEmb F .P0, infEmb F .P1, infEmb F .P2]
  let V : Matrix (Fin 3) (Fin 3) (LaurentSeries F) :=
    Matrix.of fun i j => (α i) ^ (j : ℕ)
  let D : Matrix (Fin 3) (Fin 3) (LaurentSeries F) :=
    Matrix.diagonal fun i => ι i f
  have hconj : V * ML = D * V := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, ML, Matrix.of_apply, Matrix.map_apply]
    have hmul_f : f * b j = ∑ k : Fin 3, M k j • b k := by
      have hrepr : ∀ k : Fin 3, b.repr (f * b j) k = M k j := by
        intro k
        have h1 := congrFun
          (LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul (RatFunc F) (QfFuncField F) f) (b j)) k
        change (M.mulVec (b.repr (b j))) k = b.repr (f * b j) k at h1
        rw [← h1, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp [b.repr_self]
        · intro l _ hlj
          simp [b.repr_self, hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      conv_lhs => rw [← b.sum_repr (f * b j)]
      refine Finset.sum_congr rfl fun k _ => by rw [hrepr k]
    have happ := congrArg (ι i) hmul_f
    rw [map_mul, map_sum] at happ
    have hι_bj : ∀ k : Fin 3, ι i (b k) = (α i) ^ (k : ℕ) := by
      intro k
      have hbk : b k = (AdjoinRoot.root (qfPolyY_ratFunc F)) ^ (k : ℕ) := by
        simp [b, pb, AdjoinRoot.powerBasis_gen]
      rw [hbk, map_pow]
      fin_cases i <;> simp [ι, α, infEmb_root]
    have hι_smul : ∀ (r : RatFunc F) (k : Fin 3),
        ι i (r • b k) = ratFuncToLaurent F r * (α i) ^ (k : ℕ) := by
      intro r k
      rw [Algebra.smul_def, map_mul, hι_bj k]
      fin_cases i <;> simp [ι, infEmb_of]
    rw [hι_bj j] at happ
    simp_rw [hι_smul] at happ
    change ∑ k : Fin 3, α i ^ (k : ℕ) * ratFuncToLaurent F (M k j) = ι i f * α i ^ (j : ℕ)
    rw [happ]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdetV : V.det ≠ 0 := by
    have hvd : V.det = (α 1 - α 0) * (α 2 - α 0) * (α 2 - α 1) := by
      simp [V, Matrix.det_fin_three]; ring
    rw [hvd]
    have h10 : α 1 - α 0 ≠ 0 := sub_ne_zero.mpr fun h => by
      have h' : infAlpha F .P1 = infAlpha F .P0 := h
      have := infAlpha_injective F h'; cases this
    have h20 : α 2 - α 0 ≠ 0 := sub_ne_zero.mpr fun h => by
      have h' : infAlpha F .P2 = infAlpha F .P0 := h
      have := infAlpha_injective F h'; cases this
    have h21 : α 2 - α 1 ≠ 0 := sub_ne_zero.mpr fun h => by
      have h' : infAlpha F .P2 = infAlpha F .P1 := h
      have := infAlpha_injective F h'; cases this
    exact mul_ne_zero (mul_ne_zero h10 h20) h21
  have hVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hdetV)
  have hVinv' : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdetV)
  have hML : ML = V⁻¹ * D * V := by
    calc ML = (V⁻¹ * V) * ML := by rw [hVinv', Matrix.one_mul]
      _ = V⁻¹ * (V * ML) := by rw [Matrix.mul_assoc]
      _ = V⁻¹ * (D * V) := by rw [hconj]
      _ = V⁻¹ * D * V := by rw [Matrix.mul_assoc]
  constructor
  · have hnorm : qfFuncFieldNorm F f = M.det := by
      rw [qfFuncFieldNorm, Algebra.norm_eq_matrix_det b]
      rfl
    have hdet_map : ratFuncToLaurent F M.det = ML.det :=
      RingHom.map_det (ratFuncToLaurent F) M
    rw [hnorm, hdet_map, hML, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      hVinv', Matrix.det_one, one_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    rfl
  · have htr : Algebra.trace (RatFunc F) (QfFuncField F) f = M.trace := by
      rw [Algebra.trace_eq_matrix_trace b]
      rfl
    have htr_map : ratFuncToLaurent F M.trace = ML.trace := by
      simp [ML, Matrix.trace, Matrix.diag, map_sum]
    rw [htr, htr_map, hML, Matrix.trace_mul_cycle, hVinv, Matrix.one_mul, Matrix.trace_diagonal,
      Fin.sum_univ_three]
    rfl

theorem infEmb_norm (F : Type*) [Field F] (f : QfFuncField F) :
    ratFuncToLaurent F (qfFuncFieldNorm F f) =
      infEmb F .P0 f * infEmb F .P1 f * infEmb F .P2 f :=
  (infEmb_norm_and_trace F f).1

theorem infEmb_trace (F : Type*) [Field F] (f : QfFuncField F) :
    ratFuncToLaurent F (Algebra.trace (RatFunc F) (QfFuncField F) f) =
      infEmb F .P0 f + infEmb F .P1 f + infEmb F .P2 f :=
  (infEmb_norm_and_trace F f).2

/-! ## Section 3: Places, Degrees, Discrete Valuations, Divisors, Product Formula & `Pic0 F` -/

/-- A place of the smooth plane quartic `Q_f` over `F`: either an affine closed point
(height-one prime ideal of `QfAffRing F`) or one of the three rational points at infinity
`P0 = (1:0:0)`, `P1 = (0:1:0)`, `P2 = (1:1:0)`. -/
abbrev Place (F : Type*) [Field F] :=
  IsDedekindDomain.HeightOneSpectrum (QfAffRing F) ⊕ InfPlace

/-- Constructor for an affine place of `Q_f` over `F`. -/
abbrev Place.fin {F : Type*} [Field F]
    (v : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) : Place F := Sum.inl v

/-- Constructor for an infinite place (`P0`, `P1`, or `P2`) of `Q_f` over `F`. -/
abbrev Place.inf {F : Type*} [Field F] (p : InfPlace) : Place F := Sum.inr p

/-- Every maximal ideal quotient of `QfAffRing F` is finite-dimensional over `F`. -/
theorem qfAffRing_quot_finite {F : Type*} [Field F] (𝔪 : Ideal (QfAffRing F)) [𝔪.IsMaximal] :
    Module.Finite F (QfAffRing F ⧸ 𝔪) := by
  classical
  let qm : QfAffRing F →+* (QfAffRing F ⧸ 𝔪) := Ideal.Quotient.mk 𝔪
  let pIdeal : Ideal (Polynomial F) := 𝔪.comap (algebraMap (Polynomial F) (QfAffRing F))
  have hp_ne : pIdeal ≠ ⊥ := comap_polyY_ne_bot 𝔪
  obtain ⟨pY, hpY_eq⟩ := IsPrincipalIdealRing.principal pIdeal
  have hpY_span : pIdeal = Ideal.span ({pY} : Set (Polynomial F)) := by
    simpa [Submodule.span_singleton_eq_range] using hpY_eq
  have hpY_ne : pY ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hpY_span
    exact hp_ne hpY_span
  have hfin_kY : Module.Finite F (Polynomial F ⧸ pIdeal) := by
    rw [hpY_span]
    exact (AdjoinRoot.powerBasis hpY_ne).finite
  let _ : Algebra (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪) :=
    (Ideal.Quotient.lift pIdeal (qm.comp (algebraMap (Polynomial F) (QfAffRing F)))
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h).toAlgebra
  have hfin_Q : Module.Finite (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪) := by
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    refine Module.Finite.of_fg_top ⟨Finset.image (fun i : Fin pbA.dim => qm (pbA.gen ^ (i : ℕ)))
      Finset.univ, ?_⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a = ∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i :=
      (pbA.basis.sum_repr a).symm
    rw [ha, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [pbA.basis_eq_pow, Algebra.smul_def, map_mul]
    have hsm : qm (algebraMap (Polynomial F) (QfAffRing F) (pbA.basis.repr a i)) *
        qm (pbA.gen ^ (i : ℕ)) =
        (Ideal.Quotient.mk pIdeal (pbA.basis.repr a i)) • qm (pbA.gen ^ (i : ℕ)) := rfl
    rw [hsm]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have : IsScalarTower F (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪) := by
    refine ⟨fun c u z => ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change qm (algebraMap (Polynomial F) (QfAffRing F) (c • p)) * qm a =
      c • (qm (algebraMap (Polynomial F) (QfAffRing F) p) * qm a)
    rw [Polynomial.smul_eq_C_mul, map_mul, map_mul, mul_assoc]
    change qm (algebraMap F (QfAffRing F) c) * _ = _
    rw [Algebra.smul_def]
    rfl
  exact Module.Finite.trans (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ 𝔪)

/-- Degree `[k(v) : F]` of a place `v : Place F`. -/
noncomputable def placeDeg {F : Type*} [Field F] : Place F → ℕ
  | Sum.inl w => Module.finrank F (QfAffRing F ⧸ w.asIdeal)
  | Sum.inr _ => 1

theorem placeDeg_pos {F : Type*} [Field F] (v : Place F) : 0 < placeDeg v := by
  cases v with
  | inr _ => exact Nat.zero_lt_one
  | inl w =>
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) := qfAffRing_quot_finite w.asIdeal
    have : Nontrivial (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top
    exact Module.finrank_pos

/-- Normalized discrete valuation `ord_v(f) ∈ ℤ` of a nonzero function `f : (QfFuncField F)ˣ`
at any place `v : Place F`. -/
noncomputable def ordAt {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f : (QfFuncField F)ˣ) : ℤ :=
  match v with
  | Sum.inl w => -((w.valuation (QfFuncField F) f.val).log)
  | Sum.inr p => (infEmb F p f.val).order

theorem ordAt_fin_algebraMap {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) {a : QfAffRing F} (ha : a ≠ 0) :
    ordAt (Place.fin w)
      (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
        (by intro h0; exact ha (affToFuncField_injective F (by rwa [map_zero])))) =
      (multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) : ℤ) := by
  simp only [ordAt, Units.val_mk0, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity w ha,
    WithZero.log_exp, neg_neg]

theorem ordAt_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g : (QfFuncField F)ˣ) :
    ordAt v (f * g) = ordAt v f + ordAt v g := by
  cases v with
  | inl w =>
    simp only [ordAt, Units.val_mul, map_mul]
    have hf : w.valuation (QfFuncField F) f.val ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact f.ne_zero
    have hg : w.valuation (QfFuncField F) g.val ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact g.ne_zero
    rw [WithZero.log_mul hf hg]
    ring
  | inr p =>
    simp only [ordAt, Units.val_mul, map_mul]
    have hf : infEmb F p f.val ≠ 0 := fun h => f.ne_zero (infEmb_injective F p (by rwa [map_zero]))
    have hg : infEmb F p g.val ≠ 0 := fun h => g.ne_zero (infEmb_injective F p (by rwa [map_zero]))
    exact HahnSeries.order_mul hf hg

theorem ordAt_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) :
    ordAt v 1 = 0 := by
  have h := ordAt_mul v 1 1
  rw [mul_one] at h
  omega

theorem ordAt_inv {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f : (QfFuncField F)ˣ) :
    ordAt v f⁻¹ = -ordAt v f := by
  have h := ordAt_mul v f f⁻¹
  rw [mul_inv_cancel, ordAt_one] at h
  omega

theorem ordAt_div {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g : (QfFuncField F)ˣ) :
    ordAt v (f / g) = ordAt v f - ordAt v g := by
  rw [div_eq_mul_inv, ordAt_mul, ordAt_inv, sub_eq_add_neg]

theorem ordAt_pow {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f : (QfFuncField F)ˣ) (n : ℕ) :
    ordAt v (f ^ n) = (n : ℤ) * ordAt v f := by
  induction n with
  | zero => simp [ordAt_one]
  | succ k ih => rw [pow_succ, ordAt_mul, ih]; push_cast; ring

theorem ordAt_zpow {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f : (QfFuncField F)ˣ) (n : ℤ) :
    ordAt v (f ^ n) = n * ordAt v f := by
  cases n with
  | ofNat k => simp [ordAt_pow]
  | negSucc k =>
    rw [zpow_negSucc, ordAt_inv, ordAt_pow, Int.negSucc_eq]
    push_cast
    ring

theorem ordAt_const {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {c : F} (hc : c ≠ 0) :
    ordAt v (Units.mk0 (algebraMap F (QfFuncField F) c)
      (by intro h0; exact hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero])))) = 0 := by
  cases v with
  | inl w =>
    have hunit : IsUnit (algebraMap F (QfAffRing F) c) :=
      (isUnit_iff_ne_zero.mpr hc).map (algebraMap F (QfAffRing F))
    have hval1 : w.valuation (QfFuncField F) (algebraMap F (QfFuncField F) c) = 1 := by
      rw [IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F),
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      intro hmem
      exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal hmem hunit)
    simp [ordAt, hval1]
  | inr p =>
    have hmap : infEmb F p (algebraMap F (QfFuncField F) c) = HahnSeries.C c := by
      change infEmb F p (AdjoinRoot.of (qfPolyY_ratFunc F) (algebraMap F (RatFunc F) c)) = _
      rw [infEmb_of]
      change ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c)) = _
      rw [ratFuncToLaurent_algebraMap]
      simp [polyToLaurentInfty]
    simp only [ordAt, Units.val_mk0, hmap]
    rw [HahnSeries.C_apply, HahnSeries.order_single hc]

theorem ordAt_neg {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f : (QfFuncField F)ˣ) :
    ordAt v (-f) = ordAt v f := by
  have hm1 : (-f) = Units.mk0 (algebraMap F (QfFuncField F) (-1))
      (by simp) * f := by ext; simp
  rw [hm1, ordAt_mul, ordAt_const v (neg_ne_zero.mpr one_ne_zero), zero_add]

theorem ordAt_add_ge {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {f g : QfFuncField F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordAt v (Units.mk0 f hf)) (ordAt v (Units.mk0 g hg)) ≤
      ordAt v (Units.mk0 (f + g) hfg) := by
  cases v with
  | inl w =>
    simp only [ordAt, Units.val_mk0]
    have hval := Valuation.map_add (w.valuation (QfFuncField F)) f g
    have hwf : w.valuation (QfFuncField F) f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    have hwg : w.valuation (QfFuncField F) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have hwfg : w.valuation (QfFuncField F) (f + g) ≠ 0 := (Valuation.ne_zero_iff _).mpr hfg
    have hlog : ∀ {x y : WithZero (Multiplicative ℤ)}, x ≠ 0 → y ≠ 0 → x ≤ y → x.log ≤ y.log := by
      intro x y hx hy hle
      rw [← WithZero.exp_log hx, ← WithZero.exp_log hy, WithZero.exp_le_exp] at hle
      exact hle
    rcases le_total (w.valuation (QfFuncField F) f) (w.valuation (QfFuncField F) g) with hle | hle
    · have hmax : w.valuation (QfFuncField F) (f + g) ≤ w.valuation (QfFuncField F) g := by
        simpa [max_eq_right hle] using hval
      have h1 := hlog hwfg hwg hmax
      omega
    · have hmax : w.valuation (QfFuncField F) (f + g) ≤ w.valuation (QfFuncField F) f := by
        simpa [max_eq_left hle] using hval
      have h1 := hlog hwfg hwf hmax
      omega
  | inr p =>
    simp only [ordAt, Units.val_mk0, map_add]
    have hfg' : infEmb F p f + infEmb F p g ≠ 0 := by
      rw [← map_add]
      exact fun h => hfg (infEmb_injective F p (by rwa [map_zero]))
    exact HahnSeries.min_order_le_order_add hfg'

/-- Every nonzero function `f : (QfFuncField F)ˣ` has nonzero order at only finitely many places. -/
theorem ordAt_finite_support {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) :
    {v : Place F | ordAt v f ≠ 0}.Finite := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) f.val
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact f.ne_zero hab.symm
  have hIa : Ideal.span ({a} : Set (QfAffRing F)) ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp ha0
  have hIb : Ideal.span ({b} : Set (QfAffRing F)) ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hb0
  have hfin_a : {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) |
      w.asIdeal ∣ Ideal.span ({a} : Set (QfAffRing F))}.Finite := Ideal.finite_factors hIa
  have hfin_b : {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) |
      w.asIdeal ∣ Ideal.span ({b} : Set (QfAffRing F))}.Finite := Ideal.finite_factors hIb
  have hsub : {v : Place F | ordAt v f ≠ 0} ⊆
      (Place.fin '' ({w | w.asIdeal ∣ Ideal.span {a}} ∪ {w | w.asIdeal ∣ Ideal.span {b}})) ∪
      (Place.inf '' Set.univ) := by
    intro v hv
    cases v with
    | inr p => right; exact ⟨p, trivial, rfl⟩
    | inl w =>
      left
      refine ⟨w, ?_, rfl⟩
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have ha1 : w.intValuation a = 1 :=
        (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr (by
          rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
          exact hnot.1)
      have hb1 : w.intValuation b = 1 :=
        (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr (by
          rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
          exact hnot.2)
      have hval1 : w.valuation (QfFuncField F) f.val = 1 := by
        rw [← hab, map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, ha1, hb1, div_one]
      apply hv
      simp [ordAt, hval1]
  exact ((hfin_a.union hfin_b).image Place.fin).union (Set.finite_univ.image Place.inf)
    |>.subset hsub

/-- The group of divisors `Div F := Place F →₀ ℤ` on `Q_f` over `F`. -/
abbrev Div (F : Type*) [Field F] := Place F →₀ ℤ

/-- Degree homomorphism `degDiv : Div F →+ ℤ`, `D ↦ ∑ v, placeDeg v * D v`. -/
noncomputable def degDiv {F : Type*} [Field F] : Div F →+ ℤ :=
  Finsupp.liftAddHom fun v : Place F =>
    AddMonoidHom.mulLeft (placeDeg v : ℤ)

theorem degDiv_apply {F : Type*} [Field F] (D : Div F) :
    degDiv D = ∑ v ∈ D.support, (placeDeg v : ℤ) * D v := by
  simp [degDiv, Finsupp.liftAddHom_apply, Finsupp.sum]

theorem degDiv_single {F : Type*} [Field F] (v : Place F) (n : ℤ) :
    degDiv (Finsupp.single v n) = (placeDeg v : ℤ) * n := by
  simp [degDiv]

theorem degDiv_nonneg_of_nonneg {F : Type*} [Field F] {D : Div F} (hD : 0 ≤ D) :
    0 ≤ degDiv D := by
  rw [degDiv_apply]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hD v)

theorem degDiv_eq_zero_of_nonneg {F : Type*} [Field F] {D : Div F} (hD : 0 ≤ D)
    (hdeg : degDiv D = 0) : D = 0 := by
  rw [degDiv_apply] at hdeg
  ext v
  by_cases hv : v ∈ D.support
  · have hterm : (placeDeg v : ℤ) * D v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
        mul_nonneg (Nat.cast_nonneg _) (hD u)).mp hdeg v hv
    have hpos : (placeDeg v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (placeDeg_pos v).ne'
    exact (mul_eq_zero.mp hterm).resolve_left hpos
  · exact Finsupp.notMem_support_iff.mp hv

theorem eq_of_le_of_degDiv_eq {F : Type*} [Field F] {D1 D2 : Div F} (hle : D1 ≤ D2)
    (hdeg : degDiv D1 = degDiv D2) : D1 = D2 := by
  have hsub : D2 - D1 = 0 := degDiv_eq_zero_of_nonneg (sub_nonneg.mpr hle)
    (by rw [map_sub, hdeg, sub_self])
  exact (sub_eq_zero.mp hsub).symm

/-- Subgroup `Div0 F` of degree-0 divisors on `Q_f / F`. -/
noncomputable abbrev Div0 (F : Type*) [Field F] : AddSubgroup (Div F) := degDiv.ker

/-- Divisor attached to a nonzero ideal `I` of `QfAffRing F` (supported on affine places). -/
noncomputable def idealDiv {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (I : Ideal (QfAffRing F)) (hI : I ≠ ⊥) : Div F :=
  Finsupp.onFinset
    ((Ideal.finite_factors (by rwa [Ideal.zero_eq_bot])).image Place.fin).toFinset
    (fun v => match v with
      | Sum.inl w => (multiplicity w.asIdeal I : ℤ)
      | Sum.inr _ => 0)
    (fun v hv => by
      cases v with
      | inr _ => exact absurd rfl hv
      | inl w =>
        rw [Set.Finite.mem_toFinset]
        refine ⟨w, ?_, rfl⟩
        by_contra hndvd
        apply hv
        simp [multiplicity_eq_zero_of_not_dvd hndvd])

theorem idealDiv_apply_fin {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥)
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    idealDiv I hI (Place.fin w) = (multiplicity w.asIdeal I : ℤ) := rfl

theorem idealDiv_apply_inf {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) (p : InfPlace) :
    idealDiv I hI (Place.inf p) = 0 := rfl

theorem idealDiv_nonneg {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) : 0 ≤ idealDiv I hI := by
  intro v
  cases v with
  | inl w => exact Nat.cast_nonneg _
  | inr _ => exact le_rfl

theorem idealDiv_injective {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I J : Ideal (QfAffRing F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (heq : idealDiv I hI = idealDiv J hJ) : I = J := by
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI,
    ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hJ]
  congr 1
  funext w
  have hw := congrFun (congrArg DFunLike.coe heq) (Place.fin w)
  simp only [idealDiv_apply_fin, Nat.cast_inj] at hw
  rw [hw]

theorem idealDiv_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I J : Ideal (QfAffRing F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealDiv (I * J) (mul_ne_zero hI hJ) = idealDiv I hI + idealDiv J hJ := by
  ext v
  cases v with
  | inr p => simp [idealDiv_apply_inf]
  | inl w =>
    simp only [Finsupp.add_apply, idealDiv_apply_fin]
    have hfin : FiniteMultiplicity w.asIdeal (I * J) :=
      FiniteMultiplicity.of_prime_left w.prime (mul_ne_zero hI hJ)
    rw [multiplicity_mul w.prime hfin, Nat.cast_add]

theorem idealDiv_top {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    idealDiv (⊤ : Ideal (QfAffRing F)) top_ne_bot = 0 := by
  ext v
  cases v with
  | inr _ => rfl
  | inl w =>
    simp only [idealDiv_apply_fin, Finsupp.zero_apply, Nat.cast_eq_zero]
    exact multiplicity_eq_zero_of_not_dvd (by
      rw [Ideal.dvd_iff_le]; intro h; exact w.isPrime.ne_top (top_le_iff.mp h))

theorem idealDiv_prime {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    idealDiv w.asIdeal w.ne_bot = Finsupp.single (Place.fin w) 1 := by
  ext v
  cases v with
  | inr p => simp [idealDiv_apply_inf]
  | inl u =>
    by_cases h : w = u
    · subst h
      change (multiplicity w.asIdeal w.asIdeal : ℤ) = Finsupp.single (Place.fin w) (1 : ℤ) (Place.fin w)
      rw [Finsupp.single_eq_same,
        multiplicity_self (FiniteMultiplicity.of_prime_left w.prime w.ne_bot), Nat.cast_one]
    · change (multiplicity u.asIdeal w.asIdeal : ℤ) = Finsupp.single (Place.fin w) (1 : ℤ) (Place.fin u)
      rw [Finsupp.single_eq_of_ne (fun h' => h (Sum.inl.inj h').symm)]
      have hndvd : ¬ u.asIdeal ∣ w.asIdeal := by
        rw [Ideal.dvd_iff_le]
        intro hle
        have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
        exact h (IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le u.isPrime.ne_top hle))
      rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]

/-! ### Product Formula via `Ideal.relNorm` and Infinity Norm Splitting -/

private lemma finrank_poly_quot_span {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    Module.finrank F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) = p.natDegree := by
  change Module.finrank F (AdjoinRoot p) = p.natDegree
  let pb := AdjoinRoot.powerBasis hp
  simpa [pb, AdjoinRoot.powerBasis_dim] using pb.finrank

private lemma finrank_poly_quot_mul {F : Type*} [Field F] {I J : Ideal (Polynomial F)}
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    Module.finrank F (Polynomial F ⧸ (I * J)) =
      Module.finrank F (Polynomial F ⧸ I) + Module.finrank F (Polynomial F ⧸ J) := by
  obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal I
  obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal J
  have hp' : I = Ideal.span ({p} : Set (Polynomial F)) := by
    simpa [Submodule.span_singleton_eq_range] using hp
  have hq' : J = Ideal.span ({q} : Set (Polynomial F)) := by
    simpa [Submodule.span_singleton_eq_range] using hq
  have hp0 : p ≠ 0 := by rintro rfl; exact hI (by simpa using hp')
  have hq0 : q ≠ 0 := by rintro rfl; exact hJ (by simpa using hq')
  rw [hp', hq', Ideal.span_singleton_mul_span_singleton,
    finrank_poly_quot_span (mul_ne_zero hp0 hq0),
    finrank_poly_quot_span hp0, finrank_poly_quot_span hq0,
    Polynomial.natDegree_mul hp0 hq0]

private lemma finrank_poly_quot_pow {F : Type*} [Field F] {I : Ideal (Polynomial F)}
    (hI : I ≠ ⊥) (n : ℕ) :
    Module.finrank F (Polynomial F ⧸ I ^ n) = n * Module.finrank F (Polynomial F ⧸ I) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, zero_mul]
    have : Subsingleton (Polynomial F ⧸ (⊤ : Ideal (Polynomial F))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  | succ k ih =>
    rw [pow_succ, finrank_poly_quot_mul (pow_ne_zero k hI) hI, ih]
    ring

private lemma finrank_poly_quot_prod {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → Ideal (Polynomial F)) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    Module.finrank F (Polynomial F ⧸ (∏ i ∈ s, f i)) =
      ∑ i ∈ s, Module.finrank F (Polynomial F ⧸ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Ideal.one_eq_top]
    have : Subsingleton (Polynomial F ⧸ (⊤ : Ideal (Polynomial F))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hprod_ne : ∏ i ∈ s, f i ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => by
        rw [Ideal.zero_eq_bot]; exact hf i (Finset.mem_insert_of_mem hi)
    rw [finrank_poly_quot_mul (hf a (Finset.mem_insert_self a s)) hprod_ne,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma placeDeg_eq_finrank_mul_inertiaDeg {F : Type*} [Field F]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    placeDeg (Place.fin w) =
      Module.finrank F (Polynomial F ⧸ Ideal.under (Polynomial F) w.asIdeal) *
        w.asIdeal.inertiaDeg (Polynomial F) := by
  have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  let p := Ideal.under (Polynomial F) w.asIdeal
  have hp_max : p.IsMaximal := comap_polyY_isMaximal w.asIdeal
  have hp_ne : p ≠ ⊥ := comap_polyY_ne_bot w.asIdeal
  obtain ⟨pY, hpY⟩ := IsPrincipalIdealRing.principal p
  have hpY_span : p = Ideal.span ({pY} : Set (Polynomial F)) := by
    simpa [Submodule.span_singleton_eq_range] using hpY
  have hpY0 : pY ≠ 0 := by rintro rfl; exact hp_ne (by simpa using hpY_span)
  have : Module.Finite F (Polynomial F ⧸ p) := by
    rw [hpY_span]; exact (AdjoinRoot.powerBasis hpY0).finite
  have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) := qfAffRing_quot_finite w.asIdeal
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  let _ : Field (Polynomial F ⧸ p) := Ideal.Quotient.field p
  have hfin_tower : Module.Finite (Polynomial F ⧸ p) (QfAffRing F ⧸ w.asIdeal) :=
    Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p) (QfAffRing F ⧸ w.asIdeal)
  have hmul := Module.finrank_mul_finrank F (Polynomial F ⧸ p) (QfAffRing F ⧸ w.asIdeal)
  change Module.finrank F (QfAffRing F ⧸ w.asIdeal) =
    Module.finrank F (Polynomial F ⧸ p) * w.asIdeal.inertiaDeg (Polynomial F)
  rw [← hmul]
  congr 1
  exact (Ideal.inertiaDeg_eq_of_isMaximal p w.asIdeal).symm

section
noncomputable local instance {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
/-- Transfer separability from `RatFunc F → QfFuncField F` to
`FractionRing (Polynomial F) → FractionRing (QfAffRing F)` for `Ideal.relNorm_eq_pow_of_isMaximal`. -/
private lemma isSeparable_fractionRing_qfAffRing (F : Type*) [Field F] :
    Algebra.IsSeparable (FractionRing (Polynomial F)) (FractionRing (QfAffRing F)) := by
  let e1 : RatFunc F ≃ₐ[Polynomial F] FractionRing (Polynomial F) :=
    IsLocalization.algEquiv (nonZeroDivisors (Polynomial F)) (RatFunc F) (FractionRing (Polynomial F))
  let e2 : QfFuncField F ≃ₐ[QfAffRing F] FractionRing (QfAffRing F) :=
    IsLocalization.algEquiv (nonZeroDivisors (QfAffRing F)) (QfFuncField F) (FractionRing (QfAffRing F))
  have hcomm : ∀ r : RatFunc F,
      e2 (algebraMap (RatFunc F) (QfFuncField F) r) =
        algebraMap (FractionRing (Polynomial F)) (FractionRing (QfAffRing F)) (e1 r) := by
    intro r
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial F) r
    rw [map_div₀, map_div₀, map_div₀, map_div₀]
    have hstep : ∀ u : Polynomial F,
        e2 (algebraMap (RatFunc F) (QfFuncField F) (algebraMap (Polynomial F) (RatFunc F) u)) =
          algebraMap (FractionRing (Polynomial F)) (FractionRing (QfAffRing F))
            (e1 (algebraMap (Polynomial F) (RatFunc F) u)) := by
      intro u
      rw [e1.commutes, ← IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F),
        IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
        e2.commutes, ← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F)
          (FractionRing (QfAffRing F)),
        IsScalarTower.algebraMap_apply (Polynomial F) (FractionRing (Polynomial F))
          (FractionRing (QfAffRing F))]
    rw [hstep p, hstep q]
  constructor
  intro z
  let w : QfFuncField F := e2.symm z
  have hsep_w : IsSeparable (RatFunc F) w :=
    Algebra.IsSeparable.isSeparable (RatFunc F) w
  have hint_w : IsIntegral (RatFunc F) w := Algebra.IsIntegral.isIntegral w
  let P : Polynomial (RatFunc F) := minpoly (RatFunc F) w
  have hP_sep : P.Separable := hsep_w
  have hP_map_sep : (P.map e1.toRingHom).Separable := hP_sep.map
  have hP_root : Polynomial.aeval z (P.map e1.toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (FractionRing (Polynomial F)) (FractionRing (QfAffRing F))).comp
        e1.toRingHom = e2.toRingHom.comp (algebraMap (RatFunc F) (QfFuncField F)) :=
      RingHom.ext fun r => (hcomm r).symm
    have hzw : e2.toRingHom w = z := e2.apply_symm_apply z
    rw [hcomp, ← hzw, ← Polynomial.hom_eval₂]
    have hroot : Polynomial.eval₂ (algebraMap (RatFunc F) (QfFuncField F)) w P = 0 :=
      minpoly.aeval (RatFunc F) w
    rw [hroot, map_zero]
  exact hP_map_sep.of_dvd (minpoly.dvd _ z hP_root)

end

/-- `Algebra.intNorm (Polynomial F) (QfAffRing F)` agrees with `qfFuncFieldNorm F`. -/
private lemma algebraMap_intNorm_eq_qfFuncFieldNorm {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (a : QfAffRing F) :
    algebraMap (Polynomial F) (RatFunc F) (Algebra.intNorm (Polynomial F) (QfAffRing F) a) =
      qfFuncFieldNorm F (algebraMap (QfAffRing F) (QfFuncField F) a) := by
  rw [Algebra.intNorm_eq_norm]
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  let pbK := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  have hdimK : pbK.dim = 3 := by simp [pbK, qfPolyY_ratFunc_natDegree]
  let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) := pbA.basis.reindex (finCongr hdimA)
  let bK : Module.Basis (Fin 3) (RatFunc F) (QfFuncField F) := pbK.basis.reindex (finCongr hdimK)
  rw [Algebra.norm_eq_matrix_det bA, qfFuncFieldNorm, Algebra.norm_eq_matrix_det bK]
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hmap_b : ∀ k : Fin 3,
      algebraMap (QfAffRing F) (QfFuncField F) (bA k) = bK k := by
    intro k
    have h1 : bA k = (AdjoinRoot.root (qfPolyY F)) ^ (k : ℕ) := by
      simp [bA, pbA, AdjoinRoot.powerBasis'_gen]
    have h2 : bK k = (AdjoinRoot.root (qfPolyY_ratFunc F)) ^ (k : ℕ) := by
      simp [bK, pbK, AdjoinRoot.powerBasis_gen]
    rw [h1, h2, map_pow]
    exact congrArg (· ^ (k : ℕ)) (affToFuncField_root F)
  have hmulA : a * bA j = ∑ k : Fin 3, Algebra.leftMulMatrix bA a k j • bA k := by
    conv_lhs => rw [← bA.sum_repr (a * bA j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hmulK : algebraMap (QfAffRing F) (QfFuncField F) a * bK j =
      ∑ k : Fin 3,
        algebraMap (Polynomial F) (RatFunc F) (Algebra.leftMulMatrix bA a k j) • bK k := by
    rw [← hmap_b j, ← map_mul, hmulA, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hmap_b k]
    congr 1
    exact affToFuncField_of F _
  rw [Algebra.leftMulMatrix_eq_repr_mul bK, hmulK, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bK.repr_self, Finsupp.single_eq_same, mul_one]
  · intro l _ hli
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bK.repr_self,
      Finsupp.single_eq_of_ne hli.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

section
noncomputable local instance {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
/-- **Affine Degree-Norm Formula**: for any nonzero ideal `I` of `QfAffRing F`,
`degDiv (idealDiv I hI) = Module.finrank F (Polynomial F ⧸ Ideal.relNorm (Polynomial F) I)`. -/
theorem degDiv_idealDiv_eq_finrank_relNorm {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) :
    degDiv (idealDiv I hI) =
      (Module.finrank F (Polynomial F ⧸ Ideal.relNorm (Polynomial F) I) : ℤ) := by
  classical
  have : Algebra.IsSeparable (FractionRing (Polynomial F)) (FractionRing (QfAffRing F)) :=
    isSeparable_fractionRing_qfAffRing F
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :=
    (Ideal.finite_factors (by rwa [Ideal.zero_eq_bot])).toFinset
  have hprod : ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal I = I := by
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
    exact (finprod_eq_prod_of_mulSupport_subset
      (f := fun w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) =>
        w.asIdeal ^ multiplicity w.asIdeal I)
      (fun w hw => by
        rw [Function.mem_mulSupport] at hw
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hndvd
        apply hw
        rw [multiplicity_eq_zero_of_not_dvd hndvd, pow_zero])).symm
  have hrel : Ideal.relNorm (Polynomial F) I =
      ∏ w ∈ S, (Ideal.under (Polynomial F) w.asIdeal) ^
        (w.asIdeal.inertiaDeg (Polynomial F) * multiplicity w.asIdeal I) := by
    conv_lhs => rw [← hprod]
    rw [map_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_pow]
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have hp_max : (Ideal.under (Polynomial F) w.asIdeal).IsMaximal :=
      comap_polyY_isMaximal w.asIdeal
    have : w.asIdeal.LiesOver (Ideal.under (Polynomial F) w.asIdeal) := ⟨rfl⟩
    rw [Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (Ideal.under (Polynomial F) w.asIdeal),
      ← pow_mul]
  have hfin_rel : Module.finrank F (Polynomial F ⧸ Ideal.relNorm (Polynomial F) I) =
      ∑ w ∈ S, multiplicity w.asIdeal I * placeDeg (Place.fin w) := by
    rw [hrel, finrank_poly_quot_prod S _ (fun w _ =>
      pow_ne_zero _ (comap_polyY_ne_bot w.asIdeal))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [finrank_poly_quot_pow (comap_polyY_ne_bot w.asIdeal),
      placeDeg_eq_finrank_mul_inertiaDeg w]
    ring
  rw [hfin_rel, Nat.cast_sum, degDiv_apply]
  have hsupp : (idealDiv I hI).support ⊆ S.image Place.fin := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    cases v with
    | inr p => exact absurd (idealDiv_apply_inf hI p) hv
    | inl w =>
      rw [Finset.mem_image]
      refine ⟨w, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      by_contra hndvd
      exact hv (by simp [idealDiv_apply_fin, multiplicity_eq_zero_of_not_dvd hndvd])
  rw [Finset.sum_subset hsupp (fun _ _ hv => by
      rw [Finsupp.notMem_support_iff.mp hv, mul_zero]),
    Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [idealDiv_apply_fin, Nat.cast_mul, mul_comm]

end

/-- Raw divisor `divFuncRaw f : Div F` of a nonzero function `f : (QfFuncField F)ˣ`. -/
noncomputable def divFuncRaw {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) : Div F :=
  Finsupp.onFinset (ordAt_finite_support f).toFinset (fun v => ordAt v f)
    (fun _ hv => (ordAt_finite_support f).mem_toFinset.mpr hv)

@[simp]
theorem divFuncRaw_apply {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) (v : Place F) :
    divFuncRaw f v = ordAt v f := rfl

theorem divFuncRaw_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : (QfFuncField F)ˣ) :
    divFuncRaw (f * g) = divFuncRaw f + divFuncRaw g := by
  ext v; exact ordAt_mul v f g

theorem divFuncRaw_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    divFuncRaw (1 : (QfFuncField F)ˣ) = 0 := by
  ext v; exact ordAt_one v

theorem divFuncRaw_inv {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) :
    divFuncRaw f⁻¹ = -divFuncRaw f := by
  ext v; exact ordAt_inv v f

theorem divFuncRaw_const {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {c : F} (hc : c ≠ 0) :
    divFuncRaw (Units.mk0 (algebraMap F (QfFuncField F) c)
      (by intro h0; exact hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero])))) = 0 := by
  ext v; exact ordAt_const v hc

/-- **The Product Formula on `Q_f`**: every nonzero rational function `f ∈ F(Q_f)ˣ` has
principal divisor of total degree `0` (`∑ v, placeDeg v * ordAt v f = 0`). -/
theorem degDiv_divFuncRaw {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) : degDiv (divFuncRaw f) = 0 := by
  classical
  have hAff : ∀ (a : QfAffRing F) (ha : a ≠ 0),
      let ua : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
        (by intro h0; exact ha (affToFuncField_injective F (by rwa [map_zero])))
      degDiv (divFuncRaw ua) = 0 := by
    intro a ha ua
    let I := Ideal.span ({a} : Set (QfAffRing F))
    have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
    have hsplit : divFuncRaw ua = idealDiv I hI
        + Finsupp.single (Place.inf .P0) (ordAt (Place.inf .P0) ua)
        + Finsupp.single (Place.inf .P1) (ordAt (Place.inf .P1) ua)
        + Finsupp.single (Place.inf .P2) (ordAt (Place.inf .P2) ua) := by
      ext v
      cases v with
      | inl w =>
        simp only [divFuncRaw_apply, Finsupp.add_apply, idealDiv_apply_fin, Finsupp.single_apply,
          Place.inf, Sum.inr_ne_inl, ↓reduceIte, add_zero]
        exact ordAt_fin_algebraMap w ha
      | inr p =>
        cases p <;>
          simp [divFuncRaw_apply, idealDiv_apply_inf, Place.inf]
    rw [hsplit, map_add, map_add, map_add, degDiv_single, degDiv_single, degDiv_single]
    simp only [placeDeg, Place.inf, Nat.cast_one, one_mul]
    rw [degDiv_idealDiv_eq_finrank_relNorm hI, Ideal.relNorm_singleton]
    have hN_ne : Algebra.intNorm (Polynomial F) (QfAffRing F) a ≠ 0 := by
      intro h0
      have h1 := algebraMap_intNorm_eq_qfFuncFieldNorm a
      rw [h0, map_zero] at h1
      have h2 := congrArg (ratFuncToLaurent F) h1.symm
      rw [map_zero, infEmb_norm] at h2
      have hne_p : ∀ p : InfPlace, infEmb F p ua.val ≠ 0 := fun p h =>
        ua.ne_zero (infEmb_injective F p (by rwa [map_zero]))
      exact mul_ne_zero (mul_ne_zero (hne_p .P0) (hne_p .P1)) (hne_p .P2) h2
    rw [finrank_poly_quot_span hN_ne]
    have hnorm := infEmb_norm F ua.val
    have hua_val : ua.val = algebraMap (QfAffRing F) (QfFuncField F) a := rfl
    rw [hua_val, ← algebraMap_intNorm_eq_qfFuncFieldNorm a, ratFuncToLaurent_algebraMap] at hnorm
    have hne_p : ∀ p : InfPlace, infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) a) ≠ 0 :=
      fun p h => ua.ne_zero (infEmb_injective F p (by rwa [map_zero]))
    have hord := congrArg HahnSeries.order hnorm
    rw [polyToLaurentInfty_order F hN_ne,
      HahnSeries.order_mul (mul_ne_zero (hne_p .P0) (hne_p .P1)) (hne_p .P2),
      HahnSeries.order_mul (hne_p .P0) (hne_p .P1)] at hord
    change ((Algebra.intNorm (Polynomial F) (QfAffRing F) a).natDegree : ℤ)
      + (infEmb F .P0 (algebraMap (QfAffRing F) (QfFuncField F) a)).order
      + (infEmb F .P1 (algebraMap (QfAffRing F) (QfFuncField F) a)).order
      + (infEmb F .P2 (algebraMap (QfAffRing F) (QfFuncField F) a)).order = 0
    omega
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) f.val
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [map_zero, zero_div] at hab; exact f.ne_zero hab.symm
  let ua : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
    (by intro h0; exact ha0 (affToFuncField_injective F (by rwa [map_zero])))
  let ub : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b)
    (by intro h0; exact hb0 (affToFuncField_injective F (by rwa [map_zero])))
  have hf_eq : f = ua * ub⁻¹ := by
    ext
    change f.val = algebraMap (QfAffRing F) (QfFuncField F) a *
      (algebraMap (QfAffRing F) (QfFuncField F) b)⁻¹
    rw [← div_eq_mul_inv, hab]
  rw [hf_eq, divFuncRaw_mul, divFuncRaw_inv, map_add, map_neg, hAff a ha0, hAff b hb0,
    neg_zero, add_zero]

/-- The principal divisor `divFunc f : Div0 F` of a nonzero rational function `f ∈ F(Q_f)ˣ`. -/
noncomputable def divFunc {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) : Div0 F :=
  ⟨divFuncRaw f, degDiv_divFuncRaw f⟩

theorem divFunc_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : (QfFuncField F)ˣ) :
    divFunc (f * g) = divFunc f + divFunc g :=
  Subtype.ext (divFuncRaw_mul f g)

theorem divFunc_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    divFunc (1 : (QfFuncField F)ˣ) = 0 :=
  Subtype.ext divFuncRaw_one

theorem divFunc_inv {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) :
    divFunc f⁻¹ = -divFunc f :=
  Subtype.ext (divFuncRaw_inv f)

/-- Subgroup `Prin F ≤ Div0 F` of principal divisors. -/
noncomputable def Prin (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] : AddSubgroup (Div0 F) :=
  { carrier := Set.range (divFunc (F := F))
    zero_mem' := ⟨1, divFunc_one⟩, add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f * g, divFunc_mul f g⟩
    neg_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨f⁻¹, divFunc_inv f⟩ }

theorem mem_Prin_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (D : Div0 F) :
    D ∈ Prin F ↔ ∃ f : (QfFuncField F)ˣ, divFunc f = D := Iff.rfl

/-- The degree-0 Picard group / Jacobian `Pic0 F := Div0 F ⧸ Prin F` of `Q_f` over `F`. -/
abbrev Pic0 (F : Type*) [Field F] [Fact ((13 : F) ≠ 0)] := Div0 F ⧸ Prin F

/-- Constructor mapping a divisor `D : Div F` of degree `0` into `Pic0 F`. -/
noncomputable def mkPic0 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (D : Div F) (hD : degDiv D = 0) : Pic0 F :=
  QuotientAddGroup.mk ⟨D, hD⟩

theorem mkPic0_eq_zero_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D : Div F} (hD : degDiv D = 0) :
    mkPic0 D hD = 0 ↔ ∃ f : (QfFuncField F)ˣ, divFuncRaw f = D := by
  rw [mkPic0, QuotientAddGroup.eq_zero_iff, mem_Prin_iff]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, congrArg Subtype.val hf⟩
  · rintro ⟨f, hf⟩; exact ⟨f, Subtype.ext hf⟩

theorem mkPic0_add {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D1 D2 : Div F} (h1 : degDiv D1 = 0) (h2 : degDiv D2 = 0) :
    mkPic0 (D1 + D2) (by rw [map_add, h1, h2, add_zero]) = mkPic0 D1 h1 + mkPic0 D2 h2 := rfl

theorem mkPic0_neg {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D : Div F} (hD : degDiv D = 0) :
    mkPic0 (-D) (by rw [map_neg, hD, neg_zero]) = -mkPic0 D hD := rfl

theorem mkPic0_sub {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D1 D2 : Div F} (h1 : degDiv D1 = 0) (h2 : degDiv D2 = 0) :
    mkPic0 (D1 - D2) (by rw [map_sub, h1, h2, sub_zero]) = mkPic0 D1 h1 - mkPic0 D2 h2 := rfl

theorem mkPic0_eq_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {D1 D2 : Div F} (h1 : degDiv D1 = 0) (h2 : degDiv D2 = 0) :
    mkPic0 D1 h1 = mkPic0 D2 h2 ↔ ∃ f : (QfFuncField F)ˣ, divFuncRaw f = D1 - D2 := by
  rw [← sub_eq_zero, ← mkPic0_sub h1 h2, mkPic0_eq_zero_iff]

end Stage2
end BdmtvSplitCartan13
