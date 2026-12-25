module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittExtensionAxioms.FgSpanSingletonAdm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittExtensionAxioms.OfFnTorUnits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

private theorem appBound (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem zModIdentity_117 {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem perfectRingSubfield_2 (ι : Type) : PerfectRing (ι → PrimeFieldClosure p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

private theorem wittVectorIdentity_130 {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (PrimeFieldClosure p)).coeff j = (r : WittVector p (PrimeFieldClosure p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (PrimeFieldClosure p)) - r = (k : WittVector p (PrimeFieldClosure p)) * (p : WittVector p (PrimeFieldClosure p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem submoduleIdentity_31 (a : ℕ) (u : VectorModPow p m) : valuationStrictBound (submoduleInProof_42 a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : stableGLModPow p m) a, (submoduleInProof_42 a u).1 v = v := fun v hvImpl => by
    rw [submoduleEqErase, subgroupZModIff.1 hvImpl, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hvImpl => ⟨v, hvImpl, fix v hvImpl⟩
  rintro _ ⟨v, hvImpl, rfl⟩
  exact (fix v hvImpl).symm ▸ hvImpl

private abbrev wittVector_22 (ξ : WittVector p (ι → PrimeFieldClosure p)) (i : ι) : WittVector p (PrimeFieldClosure p) :=
  WittVector.map (Pi.evalRingHom (fun _ => PrimeFieldClosure p) i) ξ

private def submoduleSubfield_38 (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → PrimeFieldClosure p) : submoduleSubfieldSubfield_2 p m ι := [(c • basisVec 1, τ), (-(c • basisVec 1), -τ)]

private def ofFnSubmoduleSubfield (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) : submoduleSubfieldSubfield_2 p m ι :=
  (List.ofFn fun j : Fin (m + 1) => submoduleSubfield_38 p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem submoduleSubfieldEqColIdentity (c : ℤ) (τ : ι → PrimeFieldClosure p) : finiteDimensionalAdjoin (submoduleSubfield_38 p m c τ) = smImpl (c • (colIdentity τ - colIdentity (-τ))) (basisVec 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, addIdentity_37, colIdentityEqFinsupp, colIdentityEqFinsupp, neg_smul]
  simp [finiteDimensionalAdjoin, submoduleSubfield_38]

private theorem flattenEqSum (l : List (submoduleSubfieldSubfield_2 p m ι)) : finiteDimensionalAdjoin l.flatten = (l.map finiteDimensionalAdjoin).sum := by
  induction l with
  | nil => simp [finiteDimensionalAdjoin]
  | cons 𝔴 l ih => rw [List.flatten_cons, addIdentity_112, ih, List.map_cons, List.sum_cons]

private theorem contDiffAtGtSum {J : Type} (s : Finset J) (χ : J → monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) :
    smImpl (∑ j ∈ s, χ j) w = ∑ j ∈ s, smImpl (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subringMvPowerSeries_3 w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, addIdentity_37, ih]

private theorem submoduleSubfieldIdentity_12 [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p] (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    finiteDimensionalAdjoin (ofFnSubmoduleSubfield m h ξ) = smImpl (colIdentityCoeff (m + 1) h ξ) (basisVec 1) := by
  rw [ofFnSubmoduleSubfield, flattenEqSum, List.map_ofFn, List.sum_ofFn, colIdentityCoeff, contDiffAtGtSum]
  exact Finset.sum_congr rfl fun j _ => submoduleSubfieldEqColIdentity _ _

namespace SubfieldActSubgroupZModModulesData
private theorem zeroSmulEq : X.finsuppEqAdd 0 = X.nlImpl 0 := by rw [finsuppEqAdd, zero_smul, mvPolynomialIdentity_33]

private theorem submoduleEqMvPolynomial_2 (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a (submoduleInProof_42 0 u) * subgroupSub ((X.nlImpl 0).tor p D t) * X.a (submoduleInProof_42 0 (-u)) = subgroupSub ((X.mvPolynomialInProof_3 u).tor p D t) := by
  have lv : X.subfieldInProof_8 (submoduleInProof_42 0 u) (X.mvPolynomialInProof_3 0) = X.mvPolynomialInProof_3 u := by
    rw [X.subfieldEqMvPolynomial_2 (submoduleIdentity_31 0 u) (u := u) (by rw [submoduleEqErase]; simp)]
    simp
  rw [torEqSubfield, ← mvPolynomialIdentity_33, lv, mul_assoc, ← map_mul, ← submoduleIdentity_21, add_neg_cancel, submoduleEqZ, map_one, mul_one]

theorem torUnitsEqTor (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : PrimeFieldClosure p) : subgroupSub (torUnits X.finsuppEqAdd D w τ) =
    X.gam 0 ((w * 2⁻¹) • basisVec 1) D τ * X.gam 0 (-((w * 2⁻¹) • basisVec 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [torUnits, h, gamEqOne]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : subgroupSub ((X.nlImpl 0).tor p D (Units.mk0 τ h)) * subgroupSub ((X.nlImpl 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      subgroupSub ((X.nlImpl 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : subgroupSub ((X.nlImpl 0).tor p D (Units.mk0 (-τ) h')) =
      subgroupSub ((X.nlImpl 0).tor p D (-1)) * subgroupSub ((X.nlImpl 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [torUnits, dite_eq_right h, torZMod, zeroSmulEq, finsuppEqAdd, gam, gam, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← submoduleEqMvPolynomial_2]
  simp only [mul_assoc]
  rw [← mul_assoc (subgroupSub ((X.nlImpl 0).tor p D (Units.mk0 τ h))), quot]

private theorem submoduleSubfieldEqTorUnits {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → PrimeFieldClosure p) (D : ℕ) (i : ι) :
    X.subInProof_11 (submoduleSubfield_38 p m c τ) D i = subgroupSub (torUnits X.finsuppEqAdd D w (τ i)) := by
  rw [torUnitsEqTor, hc, Int.cast_smul_eq_zsmul]
  simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at, submoduleSubfield_38]

private theorem flattenEqProd (l : List (submoduleSubfieldSubfield_2 p m ι)) (D : ℕ) (i : ι) :
    X.subInProof_11 l.flatten D i = (l.map fun 𝔴 => X.subInProof_11 𝔴 D i).prod := by
  induction l with
  | nil => simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, mulIdentity_337, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem wittVectorIdentity_83 (ξ : WittVector p (ι → PrimeFieldClosure p)) (D : ℕ) (i : ι) :
    X.subInProof_11 (ofFnSubmoduleSubfield m h ξ) D i = subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) := by
  rw [ofFnSubmoduleSubfield, flattenEqProd, ofFnTorUnits, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.submoduleSubfieldEqTorUnits (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [zModIdentity_117 hh]; push_cast; rfl) _ D i

section ConeClosedBallCondition
variable [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p]
include hh

private theorem wittVectorGt_7 (ξ : WittVector p (ι → PrimeFieldClosure p)) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) • X.pxImpl (smImpl χ (basisVec 1)) D i)
      (X.pxImpl (smImpl (colIdentityCoeff (m + 1) h ξ + χ) (basisVec 1))) := by
  simpa only [X.wittVectorIdentity_83 hh, submoduleSubfieldIdentity_12, addIdentity_37] using X.addGt_32 (ofFnSubmoduleSubfield m h ξ) (smImpl χ (basisVec 1))

private theorem wittVectorGt_8 (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) • (X.finsuppEqAdd 0).up) (X.pxImpl (smImpl (colIdentityCoeff (m + 1) h ξ) (basisVec 1))) := by
  simpa only [subringMvPowerSeries_3, aevalIdentityIdentity_18, add_zero, zeroSmulEq, aevalIdentityIdentity_2] using X.wittVectorGt_7 hh ξ 0

private theorem wittVectorGt_10 (hp : p ≠ 2) (ξ ε : WittVector p (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 (ξ + ε) i)) • (X.finsuppEqAdd 0).up)
      fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) • subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ε i)) • (X.finsuppEqAdd 0).up :=
  ((X.wittVectorGt_8 hh (ξ + ε)).trans (X.submoduleSubfield_15 (addMemPow hp hh ξ ε))).trans
    ((((X.wittVectorGt_8 hh ε).smul _).trans (X.wittVectorGt_7 hh ξ _)).symm)
end ConeClosedBallCondition

variable (hp : p ≠ 2)
include hp
theorem wittVectorSubfield_3 : AtTopCondition p (ι := WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
    (fun D q => subgroupSub ((ofFnTorUnits X.finsuppEqAdd D q.2)⁻¹ * (ofFnTorUnits X.finsuppEqAdd D q.1)⁻¹ * ofFnTorUnits X.finsuppEqAdd D (q.1 + q.2)) • (X.finsuppEqAdd 0).up)
    fun _ _ => (X.finsuppEqAdd 0).up := by
  obtain ⟨h, hh⟩ := appBound hp (m + 1)
  have := perfectRingSubfield_2 (p := p) (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
  let ξ : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, wittVector_22 ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, wittVector_22 ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have haddImpl : ∀ q, wittVector_22 (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.wittVectorGt_10 hh hp ξ ε).smul fun D q => subgroupSub ((ofFnTorUnits X.finsuppEqAdd D q.2)⁻¹ * (ofFnTorUnits X.finsuppEqAdd D q.1)⁻¹)
  simp only [hξ, hε, haddImpl, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem valuationEqOne_20 (r : ℤ) :
    AtTopCondition p (ι := Unit) (fun D _ => subgroupSub (ofFnTorUnits X.finsuppEqAdd D r) • (X.finsuppEqAdd 0).up) fun _ _ => (X.finsuppEqAdd r).up := by
  obtain ⟨h, hh⟩ := appBound hp (m + 1)
  have := perfectRingSubfield_2 (p := p) Unit
  have key := (X.wittVectorGt_8 hh (r : WittVector p (Unit → PrimeFieldClosure p))).trans (X.submoduleSubfield_15 (wittVectorMemPow hp hh r))
  rw [colIdentityEqFinsupp] at key
  simpa only [map_intCast, finsuppEqAdd, Int.cast_smul_eq_zsmul] using key.trans (X.subfieldGtMvPolynomial _)

theorem neZeroPowNeZero : AtTopCondition p (ι := ℤ) (fun D z => subgroupSub (ofFnTorUnits X.finsuppEqAdd D z) • (X.finsuppEqAdd 0).up) fun _ z => (X.finsuppEqAdd z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine AtTopCondition.finiteRangeBddAbove (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (AtTopCondition.of_eqImpl fun D z => ?_).trans (((X.valuationEqOne_20 hp j.val).comp fun _ _ => ()).trans (AtTopCondition.of_eqImpl fun D z => ?_))
  · rw [ofFnProdEq X.finsuppEqAdd D (wittVectorIdentity_130 (res z))]
  · rw [res z]
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
