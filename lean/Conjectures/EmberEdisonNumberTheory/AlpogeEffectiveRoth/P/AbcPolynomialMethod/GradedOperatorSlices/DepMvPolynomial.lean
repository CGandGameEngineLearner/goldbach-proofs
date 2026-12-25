import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.AffineHeightCondition

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries finsuppWeight)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory (expBoundEqIci addIdentity_292 finsuppEqPow_5)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem addIdentity_1040 (ω : ι → ℝ) (t s : elimInr dep → ℕ) :
    depInProof_31 p ω (t + s) = depInProof_31 p ω t + depInProof_31 p ω s := by
  simp only [depInProof_31, elimInrDep_5, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem finsuppWeightIdentity_6 (ω : ι → ℝ) (s : ProjectiveVarietiesCondition dep) :
    depInProof_31 p ω s = finsuppWeight p ω s := by
  rw [finsuppWeight, expBoundEqIci]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [elimInrDep_5]
  ring

variable (p) in
private def FinsuppWeightCondition_2 (a : ProjectiveVarietiesCondition dep) (t u : elimInr dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, depInProof_31 p ω u = depInProof_31 p ω t + finsuppWeight p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem addIdentityFinsupp {a b : ProjectiveVarietiesCondition dep} {t e u : elimInr dep → ℕ} (hb : FinsuppWeightCondition_2 p b t e)
    (ha : FinsuppWeightCondition_2 p a e u) : FinsuppWeightCondition_2 p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, addIdentity_292]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem addIdentityAddApply (t : elimInr dep → ℕ) (s : ProjectiveVarietiesCondition dep) : FinsuppWeightCondition_2 p s t (t + s) := by
  refine ⟨fun ω => by rw [addIdentity_1040, finsuppWeightIdentity_6], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem finsuppWeightIdentity_5 {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : elimInr dep} {s : ProjectiveVarietiesCondition dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ finsuppWeight p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : finsuppWeight p ω s = finsuppWeight p ω (Finsupp.single β 1) := by
  have key : finsuppWeight p ω s = ω β.1.1 * finsuppWeight p 1 s := by
    rw [finsuppWeight, finsuppWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, finsuppEqPow_5]
  ring

namespace PrimeDepElimInrDepData
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : PrimeDepElimInrDepData p dep)

private def MatrixAlgCondition (R : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop) (f : Z.N.toSubmoduleSystem.subalgebraEnd) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem supportEqOne_2 : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem tEqSupport_2 (f : Z.N.toSubmoduleSystem.subalgebraEnd) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.supportEqOne_2, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem mulEqSupport_3 (f g : Z.N.toSubmoduleSystem.subalgebraEnd) (t u : elimInr dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.supportEqOne_2, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem mulZeroZeroMul (R : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop) : Z.MatrixAlgCondition R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem toFunMapAdd_12 {R : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop} {f g : Z.N.toSubmoduleSystem.subalgebraEnd}
    (hf : Z.MatrixAlgCondition R f) (hg : Z.MatrixAlgCondition R g) : Z.MatrixAlgCondition R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases rEqZero : Z.G.π u * f * Z.G.π t = 0
  · rw [rEqZero, zero_add] at h
    exact hg t u h
  · exact hf t u rEqZero

private theorem sumMembership_99 {R : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.toSubmoduleSystem.subalgebraEnd) (h : ∀ k ∈ s, Z.MatrixAlgCondition R (f k)) : Z.MatrixAlgCondition R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.MatrixAlgCondition R) (fun _ _ => Z.toFunMapAdd_12) (Z.mulZeroZeroMul R) h

private theorem mulSmulCommSmulMulAssoc {R : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop} {f : Z.N.toSubmoduleSystem.subalgebraEnd}
    (c : intermediateFieldAlgebraicClosure p) (hf : Z.MatrixAlgCondition R f) : Z.MatrixAlgCondition R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem rInProof {R R' R'' : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop}
    {f g : Z.N.toSubmoduleSystem.subalgebraEnd} (hf : Z.MatrixAlgCondition R f) (hg : Z.MatrixAlgCondition R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.MatrixAlgCondition R'' (f * g) := fun t u hNeInProof => by
  rw [Z.mulEqSupport_3] at hNeInProof
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem mulAssocSupportIdentity {R : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop}
    {f : Z.N.toSubmoduleSystem.subalgebraEnd} (s : elimInr dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.MatrixAlgCondition R f := fun t u hNeInProof => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.supportIdentity u _ hu, zero_mul] at hNeInProof
    exact (hNeInProof rfl).elim

private theorem depInProof_122 {R R' : (elimInr dep → ℕ) → (elimInr dep → ℕ) → Prop} {f : Z.N.toSubmoduleSystem.subalgebraEnd}
    (hf : Z.MatrixAlgCondition R f) (h : ∀ t u, R t u → R' t u) : Z.MatrixAlgCondition R' f :=
  fun t u hNeInProof => h t u (hf t u hNeInProof)

section depInProof_168
variable [Fintype ι]

private theorem matrixInProof_225 : Z.MatrixAlgCondition (FinsuppWeightCondition_2 p 0) 1 :=
  Z.mulAssocSupportIdentity 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using addIdentityAddApply (p := p) t 0

private theorem finsuppSingle_47 (β : elimInr dep) :
    Z.MatrixAlgCondition (FinsuppWeightCondition_2 p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.toFunMapAdd_12 (Z.mulAssocSupportIdentity (Pi.single β 1) (Z.atTopAlgebraMap β) fun t => ?_)
    (Z.sumMembership_99 _ _ fun s hs => Z.mulAssocSupportIdentity s (Z.hMulEqAdd β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact addIdentityAddApply t _
  · have hl := Z.hSupportMembership β s hs
    have hNeInProof : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [finsuppWeight, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 hNeInProof
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(addIdentityAddApply (p := p) t s).1, finsuppWeightIdentity_5 hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem finsuppSingle_48 (β : elimInr dep) (k : ℕ) :
    Z.MatrixAlgCondition (FinsuppWeightCondition_2 p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.matrixInProof_225
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.rInProof ih (Z.finsuppSingle_47 β) fun _ _ _ hb ha => addIdentityFinsupp hb ha

private theorem mvPolynomialMonomial_6 (a : ProjectiveVarietiesCondition dep) :
    Z.MatrixAlgCondition (FinsuppWeightCondition_2 p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.matrixInProof_225
  | add a b ha hb =>
    rw [← mul_one (1 : intermediateFieldAlgebraicClosure p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.rInProof ha hb fun _ _ _ hb' ha' => addIdentityFinsupp hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.finsuppSingle_48 β k

end depInProof_168

private theorem isNilpotentInProof_19 [Finite ι] (ψ : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have measurableInProof_45 : Z.MatrixAlgCondition (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.sumMembership_99 _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.mulSmulCommSmulMulAssoc _ (Z.depInProof_122 (Z.mvPolynomialMonomial_6 a) fun t u h => by have := h.2; omega)
  have hpowImpl : ∀ m : ℕ, Z.MatrixAlgCondition (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.mulAssocSupportIdentity 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.rInProof ih measurableInProof_45 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.tEqSupport_2 (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra hNeInProof
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := hpowImpl (top + 1) t u hNeInProof
  omega

end PrimeDepElimInrDepData

theorem depMvPolynomial_4 : AddSubmonoidPderivCondition := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.mvPolynomialMonomial_6 a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.isNilpotentInProof_19 (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end Arithmetic.AbcPolynomialMethod
