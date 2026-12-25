module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AddLeMax
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.GeneralPosition

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ContractIntDegreeNegTheory
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def unitsPush (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem unitsPushEqPush (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (unitsPush A φ z).1 = push A φ z.1 := rfl
@[simp] theorem algebraMapIdentity_75 (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem SubmoduleLiftCondition.zIdentity_32 (hP : SubmoduleLiftCondition K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, unitsPush A φ z = unitsPush A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure RangeSpecialLinearGroupData (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  toLinearMapRingHomInProof : ∀ a b, e (a + b) = e a * e b
  fderivEqElim : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace RangeSpecialLinearGroupData
variable (p : RangeSpecialLinearGroupData K A)

def powerSeriesEqTeichmuller (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem pushIdentity_9 (φ : P →ₐ[K] R) (α : P) : push A φ (p.powerSeriesEqTeichmuller α) = p.powerSeriesEqTeichmuller (φ α) := by
  simp [powerSeriesEqTeichmuller, map_sum]

theorem algebraMapIdentity_258 (a : K) : (p.powerSeriesEqTeichmuller (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.fderivEqElim, TensorProduct.tmul_sum, powerSeriesEqTeichmuller]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem inlConditionEq (a : K) : (p.powerSeriesEqTeichmuller a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.algebraMapIdentity_258 a

theorem oneIdentity_144 : (p.powerSeriesEqTeichmuller (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.toLinearMapRingHomInProof 0 0
  have := p.algebraMapIdentity_258 (R := R) 0
  rwa [map_zero, h] at this

theorem addEqMul_47 [Infinite K] (a b : R) : (p.powerSeriesEqTeichmuller (a + b) : R ⊗[K] A) = p.powerSeriesEqTeichmuller a * p.powerSeriesEqTeichmuller b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := ncardEqAlgebraMap (K := K) 1 1 a b
  have : (p.powerSeriesEqTeichmuller (a' + b') : GeneralPositionImpl K ⊗[K] A) = p.powerSeriesEqTeichmuller a' * p.powerSeriesEqTeichmuller b' := haveICharZero_2.ext fun ψ => by
    simp [pushIdentity_9, inlConditionEq, p.toLinearMapRingHomInProof]
  simpa [pushIdentity_9] using congrArg (push A φ) this

def mvPolynomialIdentity [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.powerSeriesEqTeichmuller α, p.powerSeriesEqTeichmuller (-α), by rw [← addEqMul_47, add_neg_cancel, oneIdentity_144], by rw [← addEqMul_47, neg_add_cancel, oneIdentity_144]⟩

variable [Infinite K]
@[simp] theorem isUnitUnitsEq (α : R) : (p.mvPolynomialIdentity α).1 = p.powerSeriesEqTeichmuller α := rfl
theorem isUnitInProof_6 (a b : R) : p.mvPolynomialIdentity (a + b) = p.mvPolynomialIdentity a * p.mvPolynomialIdentity b := Units.ext (p.addEqMul_47 a b)
theorem unitsPushIdentity (φ : P →ₐ[K] R) (α : P) : unitsPush A φ (p.mvPolynomialIdentity α) = p.mvPolynomialIdentity (φ α) := Units.ext (p.pushIdentity_9 φ α)
theorem algebraMapEqConst_2 (a : K) : p.mvPolynomialIdentity (algebraMap K R a) = const R (p.e a) := Units.ext (p.algebraMapIdentity_258 a)
theorem constIdentity_9 (a : K) : p.mvPolynomialIdentity a = const K (p.e a) := p.algebraMapEqConst_2 a
end RangeSpecialLinearGroupData

def inlCondition_10 {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem inlConditionIdentity_2 {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : addLeMax_2 u v t = inlCondition_10 u v t := by
  simp [addLeMax_2, inlCondition_10]

theorem gEqH_2 {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem matrixIdentity_454 (a : R) : (specialLinearGroup_3 a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem matrixIdentity_467 (a : R) : (specialLinearGroup a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem matrixIdentity_614 (t : Rˣ) : (specialLinearGroup_2 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem addEqMul_23 (a b : R) : specialLinearGroup_3 (a + b) = specialLinearGroup_3 a * specialLinearGroup_3 b := by
  apply gEqH_2
  simp [matrixIdentity_454]

theorem addEqMul_18 (a b : R) : specialLinearGroup (a + b) = specialLinearGroup a * specialLinearGroup b := by
  apply gEqH_2
  simp [matrixIdentity_467, add_comm]

theorem specialLinearGroupIdentity (f : P →+* R) (a : P) : SpecialLinearGroup.map f (specialLinearGroup_3 a) = specialLinearGroup_3 (f a) := by
  apply gEqH_2
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem specialLinearGroupIdentity_2 (f : P →+* R) (a : P) : SpecialLinearGroup.map f (specialLinearGroup a) = specialLinearGroup (f a) := by
  apply gEqH_2
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem specialLinearGroupIdentity_4 (t : Rˣ) : ((inlCondition_10 specialLinearGroup_3 specialLinearGroup t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [inlCondition_10, matrixIdentity_454, matrixIdentity_467]

theorem mulEqPow_28 (t : Rˣ) (a : R) :
    inlCondition_10 specialLinearGroup_3 specialLinearGroup t * specialLinearGroup_3 a = specialLinearGroup (-a * (t⁻¹ : Rˣ) ^ 2) * inlCondition_10 specialLinearGroup_3 specialLinearGroup t := by
  apply gEqH_2
  simp [specialLinearGroupIdentity_4, matrixIdentity_454, matrixIdentity_467, pow_two, mul_assoc, mul_comm a]

theorem mulEqPow_31 (t : Rˣ) (b : R) :
    inlCondition_10 specialLinearGroup_3 specialLinearGroup t * specialLinearGroup b = specialLinearGroup_3 (-(t ^ 2 * b)) * inlCondition_10 specialLinearGroup_3 specialLinearGroup t := by
  apply gEqH_2
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [specialLinearGroupIdentity_4, matrixIdentity_454, matrixIdentity_467, this]

theorem mulIdentity_654 (t : Rˣ) : inlCondition_10 specialLinearGroup_3 specialLinearGroup t * (inlCondition_10 specialLinearGroup_3 specialLinearGroup 1)⁻¹ = specialLinearGroup_2 t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply gEqH_2
  simp [specialLinearGroupIdentity_4, matrixIdentity_614]

theorem mulIdentity_650 (s t : Rˣ) : specialLinearGroup_2 (s * t) = specialLinearGroup_2 s * specialLinearGroup_2 t := by
  apply gEqH_2
  simp [matrixIdentity_614, mul_comm]

structure InlCondition (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : RangeSpecialLinearGroupData K A
  v : RangeSpecialLinearGroupData K A
  hEqInProof_16 : ∀ a, u.e a = ρ (specialLinearGroup_3 a)
  hEqInProof_19 : ∀ a, v.e a = ρ (specialLinearGroup a)

namespace InlCondition
variable [Infinite K] (r : InlCondition K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := inlCondition_10 r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity t

theorem unitsPushEqUnits (φ : P →ₐ[K] R) (t : Pˣ) : unitsPush A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, inlCondition_10, RangeSpecialLinearGroupData.unitsPushIdentity]

theorem constIdentity_8 (t : Kˣ) : r.n₀ t = const K (r.ρ (inlCondition_10 specialLinearGroup_3 specialLinearGroup t)) := by
  simp only [n₀, inlCondition_10, RangeSpecialLinearGroupData.constIdentity_9, r.hEqInProof_16, r.hEqInProof_19, map_mul]

theorem mulEqPow_24 (t : Rˣ) (a : R) : r.n₀ t * r.u.mvPolynomialIdentity a = r.v.mvPolynomialIdentity (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := ncardEqAlgebraMap (K := K) 1 t a 0
  have : r.n₀ t' * r.u.mvPolynomialIdentity a' = r.v.mvPolynomialIdentity (-a' * (t'⁻¹ : (GeneralPositionImpl K)ˣ) ^ 2) * r.n₀ t' := haveICharZero_2.zIdentity_32 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (mulEqPow_28 (Units.map (ψ : GeneralPositionImpl K →* K) t') (ψ a'))
    simpa [unitsPushEqUnits, RangeSpecialLinearGroupData.unitsPushIdentity, constIdentity_8, RangeSpecialLinearGroupData.constIdentity_9, r.hEqInProof_16, r.hEqInProof_19] using this
  simpa [unitsPushEqUnits, RangeSpecialLinearGroupData.unitsPushIdentity] using congrArg (unitsPush A φ) this

theorem mulEqPow_29 (t : Rˣ) (b : R) : r.n₀ t * r.v.mvPolynomialIdentity b = r.u.mvPolynomialIdentity (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := ncardEqAlgebraMap (K := K) 1 t b 0
  have : r.n₀ t' * r.v.mvPolynomialIdentity b' = r.u.mvPolynomialIdentity (-(t' ^ 2 * b')) * r.n₀ t' := haveICharZero_2.zIdentity_32 fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (mulEqPow_31 (Units.map (ψ : GeneralPositionImpl K →* K) t') (ψ b'))
    simpa [unitsPushEqUnits, RangeSpecialLinearGroupData.unitsPushIdentity, constIdentity_8, RangeSpecialLinearGroupData.constIdentity_9, r.hEqInProof_16, r.hEqInProof_19] using this
  simpa [unitsPushEqUnits, RangeSpecialLinearGroupData.unitsPushIdentity] using congrArg (unitsPush A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem unitsPushEqUnits_2 (φ : P →ₐ[K] R) (t : Pˣ) : unitsPush A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, unitsPushEqUnits]

theorem constIdentity_11 (t : Kˣ) : r.h₀ t = const K (r.ρ (specialLinearGroup_2 t)) := by
  simp only [h₀, constIdentity_8, ← mulIdentity_654, map_mul, map_inv]

theorem mulIdentity_677 (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := ncardEqAlgebraMap (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := haveICharZero_2.zIdentity_32 fun ψ => by
    simp [unitsPushEqUnits_2, constIdentity_11, mulIdentity_650]
  simpa [unitsPushEqUnits_2] using congrArg (unitsPush A φ) this

theorem sumIdentity_134 (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (specialLinearGroup_2 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := ncardEqAlgebraMap (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : GeneralPositionImpl K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (GeneralPositionImpl K)ˣ) : GeneralPositionImpl K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : GeneralPositionImpl K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, pushIdentity_3, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (GeneralPositionImpl K)ˣ) : GeneralPositionImpl K) ⊗ₜ π i := haveICharZero_2.ext fun ψ => by
    rw [hp, ← unitsPushEqPush, unitsPushEqUnits_2, constIdentity_11, algebraMapIdentity_75, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← unitsPushEqPush, unitsPushEqUnits_2]

theorem intermediateFieldEqAlgebraMap (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (specialLinearGroup_3 a) = r.u.mvPolynomialIdentity a) ∧
      (∀ b, ϱ (specialLinearGroup b) = r.v.mvPolynomialIdentity b) ∧ (∀ t, ϱ (specialLinearGroup_2 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), addLeMax_2 r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    inlConditionIdentity_2 r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity (Units.mk0 t ht)
  have hw₁ : addLeMax_2 r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity (1 : F) = r.n₀ 1 := inlConditionIdentity_2 r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity (1 : Fˣ)
  obtain ⟨ϱ, hu, hvImpl⟩ := existsSpecialLinearGroup (F := F) r.u.mvPolynomialIdentity r.v.mvPolynomialIdentity r.u.isUnitInProof_6 r.v.isUnitInProof_6
    (fun t ht a => by rw [hw t ht, mulEqPow_24]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, mulEqPow_29]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.mulIdentity_677 _ _).symm)
  refine ⟨ϱ, hu, hvImpl, fun t => ?_, fun g => ?_⟩
  · simp only [← mulIdentity_654, h₀, n₀, inlCondition_10, map_mul, map_inv, hu, hvImpl]
  · have := MonoidHom.eq_of_eqOn_dense (subgroupClosure (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, specialLinearGroupIdentity, hu, RangeSpecialLinearGroupData.algebraMapEqConst_2, r.hEqInProof_16]
        · simp only [MonoidHom.comp_apply, specialLinearGroupIdentity_2, hvImpl, RangeSpecialLinearGroupData.algebraMapEqConst_2, r.hEqInProof_19])
    exact DFunLike.congr_fun this g
end InlCondition
end ArithmeticProofFramework.ResidueGeometry.ContractIntDegreeNegTheory
