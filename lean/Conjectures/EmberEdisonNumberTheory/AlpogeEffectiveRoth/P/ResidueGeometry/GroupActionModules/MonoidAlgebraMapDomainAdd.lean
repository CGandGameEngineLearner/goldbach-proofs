module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.SupportLeUniv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.ColIdentityCoeff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.EraseNeTor

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

abbrev toAffinePoint_9 (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → PrimeFieldClosure p) →₀ VectorModPow p m
def finiteDimensionalAdjoin (𝔴 : submoduleSubfieldSubfield_2 p m ι) : toAffinePoint_9 p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def derivMemW (x : toAffinePoint_9 p m ι) : submoduleSubfieldSubfield_2 p m ι := x.support.toList.map fun t => (x t, t)
def smImpl (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) : toAffinePoint_9 p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem xIdentity_44 (x : toAffinePoint_9 p m ι) : finiteDimensionalAdjoin (derivMemW x) = x := by
  rw [finiteDimensionalAdjoin, derivMemW, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem addIdentity_112 (𝔴 mulIdentity_1576 : submoduleSubfieldSubfield_2 p m ι) : finiteDimensionalAdjoin (𝔴 ++ mulIdentity_1576) = finiteDimensionalAdjoin 𝔴 + finiteDimensionalAdjoin mulIdentity_1576 := by simp [finiteDimensionalAdjoin]
theorem addIdentity_37 (χ χ' : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) : smImpl (χ + χ') w = smImpl χ w + smImpl χ' w := by
  ext1 t
  simp [smImpl, add_smul]
theorem submoduleSubfieldSubfieldEq (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) : smImpl (-χ) w = -smImpl χ w := by
  ext1 t
  simp [smImpl]
theorem subringMvPowerSeries_3 (w : VectorModPow p m) : smImpl (0 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) w = 0 := by simp [smImpl]
theorem colIdentityEqFinsupp (z : ℤ) (t : ι → PrimeFieldClosure p) (w : VectorModPow p m) : smImpl (z • colIdentity t) w = Finsupp.single t (z • w) := by
  simp [smImpl, colIdentity]
theorem finsuppIdentity_17 (l : VectorModPow p m × (ι → PrimeFieldClosure p)) (𝔴 : submoduleSubfieldSubfield_2 p m ι) : finiteDimensionalAdjoin (l :: 𝔴) = Finsupp.single l.2 l.1 + finiteDimensionalAdjoin 𝔴 := by
  simp [finiteDimensionalAdjoin]
theorem coeffIdentity_20 (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) (t : ι → PrimeFieldClosure p) : smImpl χ w t = χ.coeff t • w := rfl
theorem colIdentityEqMapDomain (s : ι → PrimeFieldClosure p) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (w : VectorModPow p m) :
    smImpl (colIdentity s * χ) w = (smImpl χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [subringMvPowerSeries_3]
  | add χ χ' h h' => rw [mul_add, addIdentity_37, addIdentity_37, Finsupp.mapDomain_add, h, h']
  | single t z => simp [smImpl, colIdentity, MonoidAlgebra.single_mul_single]
theorem memMapSubfieldEq {x : toAffinePoint_9 p m ι} {l : VectorModPow p m × (ι → PrimeFieldClosure p)} (h : l ∈ derivMemW x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem submoduleSubfieldEqZero_2 {a b : ℕ} (hab : a ≠ b) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) {y : toAffinePoint_9 p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → PrimeFieldClosure p) : (smImpl χ (basisVec b) + y : toAffinePoint_9 p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, coeffIdentity_20, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem mulEqMapDomain (s : ι → PrimeFieldClosure p) (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    finiteDimensionalAdjoin (𝔴.map fun l => (l.1, s * l.2)) = (finiteDimensionalAdjoin 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finiteDimensionalAdjoin]
  | cons l 𝔴 ih => rw [List.map_cons, finsuppIdentity_17, finsuppIdentity_17, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def aevalIff_3 (a b : ℕ) : toAffinePoint_9 p m ι →+ toAffinePoint_9 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (basisVec b : VectorModPow p m)).toAddMonoidHom
private theorem aevalIffEqSubmoduleSubfield (a b : ℕ) (x : toAffinePoint_9 p m ι) (t : ι → PrimeFieldClosure p) : aevalIff_3 a b x t = x t a • basisVec b := rfl
private theorem flatMapEqAevalIff (a b : ℕ) (s : ι → PrimeFieldClosure p) (𝔴 : submoduleSubfieldSubfield_2 p m ι) :
    finiteDimensionalAdjoin (𝔴.flatMap fun l => [l, (l.1 a • basisVec b, s * l.2)]) = finiteDimensionalAdjoin 𝔴 + (aevalIff_3 a b (finiteDimensionalAdjoin 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finiteDimensionalAdjoin]
  | cons l 𝔴 ih =>
    have h : aevalIff_3 a b (Finsupp.single l.2 l.1 : toAffinePoint_9 p m ι) = Finsupp.single l.2 (l.1 a • basisVec b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, addIdentity_112, ih, finsuppIdentity_17, finsuppIdentity_17, finsuppIdentity_17, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show finiteDimensionalAdjoin ([] : submoduleSubfieldSubfield_2 p m ι) = 0 from rfl]
    abel

namespace SubfieldActSubgroupZModModulesData
private theorem valuationBoundErase (x : toAffinePoint_9 p m ι) (t : ι → PrimeFieldClosure p) :
    AtTopCondition p (X.valuationBound_13 (derivMemW x)) (X.valuationBound_13 ((x t, t) :: derivMemW (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine AtTopCondition.of_eqImpl fun D i => ?_
    rw [valuationBoundEqGam, ht, gamEqOne_2, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : derivMemW (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [derivMemW, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, derivMemW]
    refine X.valuationBound_47 (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem valuationBound_92 (𝔴 : submoduleSubfieldSubfield_2 p m ι) : AtTopCondition p (X.valuationBound_13 𝔴) (X.valuationBound_13 (derivMemW (finiteDimensionalAdjoin 𝔴))) := by
  induction 𝔴 with
  | nil => exact AtTopCondition.of_eqImpl fun D i => by simp [finiteDimensionalAdjoin, derivMemW]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.valuationBoundErase (finiteDimensionalAdjoin 𝔴) l.2)).smul fun D i => X.gam 0 l.1 D (l.2 i)
    refine ((AtTopCondition.of_eqImpl fun D i => X.valuationBoundEqGam l 𝔴 D i).trans h).trans
      ((AtTopCondition.of_eqImpl fun D i => ?_).trans (X.valuationBoundErase (finiteDimensionalAdjoin (l :: 𝔴)) l.2).symm)
    rw [finsuppIdentity_17, valuationBoundEqGam, valuationBoundEqGam, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, gamIdentity_7, mul_smul]
theorem valuationBound_147 {𝔴 mulIdentity_1576 : submoduleSubfieldSubfield_2 p m ι} (h : finiteDimensionalAdjoin 𝔴 = finiteDimensionalAdjoin mulIdentity_1576) : AtTopCondition p (X.valuationBound_13 𝔴) (X.valuationBound_13 mulIdentity_1576) :=
  (X.valuationBound_92 𝔴).trans (h ▸ (X.valuationBound_92 mulIdentity_1576).symm)
def mvPolynomialInProof_10 (x : toAffinePoint_9 p m ι) : ℕ → ι → subgroupInProof_17 (Ω.Sub Unit) := X.subInProof_11 (derivMemW x)
def pxImpl (x : toAffinePoint_9 p m ι) : ℕ → ι → Ω.F := X.valuationBound_13 (derivMemW x)
theorem valuationBound_35 (𝔴 : submoduleSubfieldSubfield_2 p m ι) : AtTopCondition p (X.valuationBound_13 𝔴) (X.pxImpl (finiteDimensionalAdjoin 𝔴)) := X.valuationBound_147 (xIdentity_44 _).symm
theorem aevalIdentityIdentity_18 (D : ℕ) (i : ι) : X.pxImpl (0 : toAffinePoint_9 p m ι) D i = X.ζ (aevalIdentity_2 (basisVec 0)) := by
  simp [pxImpl, derivMemW, valuationBoundEqAevalIdentity]
theorem addGt_32 (𝔴 : submoduleSubfieldSubfield_2 p m ι) (x : toAffinePoint_9 p m ι) : AtTopCondition p (fun D i => X.subInProof_11 𝔴 D i • X.pxImpl x D i) (X.pxImpl (finiteDimensionalAdjoin 𝔴 + x)) :=
  (AtTopCondition.of_eqImpl fun D i => (X.valuationBoundIdentity_23 𝔴 (derivMemW x) D i).symm).trans (X.valuationBound_147 (by rw [addIdentity_112, xIdentity_44, xIdentity_44]))
theorem mvPolynomialGt_5 (x y : toAffinePoint_9 p m ι) : AtTopCondition p (fun D i => X.mvPolynomialInProof_10 x D i • X.pxImpl y D i) (X.pxImpl (x + y)) := by
  simpa only [xIdentity_44, mvPolynomialInProof_10] using X.addGt_32 (derivMemW x) y
theorem mvPolynomialIdentity_116 (x : toAffinePoint_9 p m ι) (D : ℕ) (i : ι) {N : subringInProof_5 p m} (h : ModulesCondition N) (hN : N ≤ hyp 1 0) :
    X.mvPolynomialInProof_10 x D i • X.ζ N = X.ζ N := by
  rw [mvPolynomialInProof_10]
  induction derivMemW x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [gamIdentity_22, mul_smul, ih, X.gamIdentity_10 0 _ D _ h hN]
theorem subfieldGtMvPolynomial (w : VectorModPow p m) : AtTopCondition p (X.pxImpl (Finsupp.single (1 : ι → PrimeFieldClosure p) w)) fun _ _ => (X.mvPolynomialInProof_3 w).up := by
  have h : finiteDimensionalAdjoin [(w, (1 : ι → PrimeFieldClosure p))] = Finsupp.single 1 w := by simp [finiteDimensionalAdjoin]
  refine (h ▸ (X.valuationBound_35 [(w, 1)]).symm).trans (AtTopCondition.of_eqImpl fun D i => ?_)
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  rw [valuationBoundEqGam, valuationBoundEqAevalIdentity]
  change X.gam 0 w D 1 • _ = _
  rw [gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfieldEq _ (aevalIdentity_59 _), aevalIdentityIdentity_3, submoduleEqErase, Finsupp.single_eq_same, one_smul]
  rfl
theorem overInProof_11 {𝒩 : Set (subringInProof_5 p m)} {W : subringInProof_5 p m} (hW : ∀ u ∈ W, aevalIdentity_2 (basisVec 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : toAffinePoint_9 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.pxImpl x D i) := by
  refine X.overInProof_9 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact memMapSubfieldEq hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) {y : toAffinePoint_9 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem torGt (r : ι → (PrimeFieldClosure p)ˣ) : AtTopCondition p (fun D i => subgroupSub ((X.nlImpl a).tor p D (r i)) • X.pxImpl (smImpl χ (basisVec a) + y) D i)
    (X.pxImpl (smImpl (colIdentity (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVec a) + y)) := by
  have c₁ : ∀ D i, EraseNeCondition (X.powBoundInProof_16 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.mvPolynomialInProof_10 (smImpl χ (basisVec a)) D i) :=
    X.powBoundInProof_290 fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [memMapSubfieldEq hx, coeffIdentity_20, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, EraseNeCondition (X.nlImpl a) (X.mvPolynomialInProof_10 y D i) := X.powBoundInProof_290 fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [memMapSubfieldEq hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : AtTopOfForallCondition (X.nlImpl 0) p (X.pxImpl y) := X.valuationBound_38 _
  have hMonoidAlgebra : AtTopOfForallCondition (X.nlImpl a) p (X.pxImpl y) :=
    (AtTopOfForallCondition.zeroDivStab fun _ _ => X.powBoundInProof_24 (aevalIdentity_59 (basisVec 0)) (aevalIdentitySubmoduleSubfield_2 _ 0)).monoMatrixGt c₂
  have fix : ∀ D i, subgroupSub ((X.nlImpl a).tor p D (r i)) • X.pxImpl y D i = X.pxImpl y D i := fun D i => by
    rw [pxImpl, valuationBoundEqSupport, ← mul_smul, ← mvPolynomialInProof_10, ← (c₂ D i).torIdentity_2, mul_smul, nlImpl, powBoundEqAevalIdentity]
  have q₀ := (X.valuationBound_38 (derivMemW (smImpl χ (basisVec a) + y))).hcAnd (X.mvPolynomialGt_5 _ y).symm
  have hPowBoundIdentity_21 := powBoundInProof_167 ((powBoundInProof_167 y₀ hMonoidAlgebra).monoMatrixGt c₁) (powBoundInProof_180 q₀)
  rw [add_neg_cancel_comm] at hPowBoundIdentity_21
  have s₁ := ((powBoundGt q₀ hPowBoundIdentity_21 r).smul fun D i => subgroupSub ((X.nlImpl 0).tor p D (r i))⁻¹).symm
  have s₂ := (powBoundGt y₀ hMonoidAlgebra r).smul fun D i => subgroupSub ((X.nlImpl 0).tor p D (r i))⁻¹ * X.mvPolynomialInProof_10 (smImpl χ (basisVec a)) D i
  have s₃ := X.addGt_32 ((derivMemW (smImpl χ (basisVec a))).map fun x => (x.1, (fun i => (r i : PrimeFieldClosure p)) * x.2)) y
  rw [mulEqMapDomain, xIdentity_44, ← colIdentityEqMapDomain] at s₃
  refine ((X.mvPolynomialGt_5 _ y).symm.smul _).trans (((AtTopCondition.of_eqImpl fun D i => ?_).trans s₁).trans
    (((AtTopCondition.of_eqImpl fun D i => ?_).trans s₂).trans ((AtTopCondition.of_eqImpl fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.mvPolynomialInProof_10 _ D i), ← (c₁ D i).torIdentity_2, mul_smul]
  · rw [map_mul, mul_smul (subgroupSub _) (subgroupSub _), ← X.torEqSubfield_2, mul_smul _ (subgroupSub _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem gamGt_3 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    AtTopCondition p (fun D i => X.gam a (basisVec b) D (s i) • X.pxImpl (smImpl χ (basisVec a) + y) D i)
      (X.pxImpl (smImpl χ (basisVec a) + (smImpl (colIdentity s * χ) (basisVec b) + y))) := by
  classical
  let r : ι → (PrimeFieldClosure p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → PrimeFieldClosure p := fun i => if s i = 0 then 0 else 1
  let g : ι → subgroupInProof_17 (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (submoduleInProof_42 a (basisVec b))
  have hs : colIdentity ε * colIdentity (fun i => (r i : PrimeFieldClosure p)) = colIdentity s := by
    rw [colIdentity, colIdentity, MonoidAlgebra.single_mul_single, one_mul, colIdentity]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.gam a (basisVec b) D (s i) =
      (subgroupSub ((X.nlImpl a).tor p D (r i)))⁻¹ * g i * subgroupSub ((X.nlImpl a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [gam, r, g, h]
  have hy' := submoduleSubfieldEqZero_2 hab (colIdentity s * χ) hy
  set χ' := colIdentity (fun i => (r i : PrimeFieldClosure p)) * χ with hχ'
  have hc : aevalIff_3 a b (smImpl χ' (basisVec a) + y) = smImpl χ' (basisVec b) := by
    ext1 t
    rw [aevalIffEqSubmoduleSubfield, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, coeffIdentity_20, coeffIdentity_20, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.torGt ha χ hy r).smul fun _ i => g i
  have s₂ := X.valuationBound_35 ((derivMemW (smImpl χ' (basisVec a) + y)).flatMap fun l => [l, (l.1 a • basisVec b, ε * l.2)])
  rw [flatMapEqAevalIff, xIdentity_44, hc, ← colIdentityEqMapDomain, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((AtTopCondition.of_eqImpl fun D i => X.submoduleEqValuationBound ha hb hab s _ D i).trans s₂)).trans (X.torGt ha χ hy' r).symm
  refine (AtTopCondition.of_eqImpl fun D i => ?_).trans ((s₃.smul fun D i => (subgroupSub ((X.nlImpl a).tor p D (r i)))⁻¹).trans
    (AtTopCondition.of_eqImpl fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem gamGt_4 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    AtTopCondition p (fun D i => (X.gam a (basisVec b) D (s i))⁻¹ • X.pxImpl (smImpl χ (basisVec a) + y) D i)
      (X.pxImpl (smImpl χ (basisVec a) + (smImpl (-(colIdentity s * χ)) (basisVec b) + y))) := by
  have hy' := submoduleSubfieldEqZero_2 hab (-(colIdentity s * χ)) hy
  have h := X.gamGt_3 ha χ hy' hb hab s
  rw [submoduleSubfieldSubfieldEq, add_neg_cancel_left, ← submoduleSubfieldSubfieldEq] at h
  exact (h.smul fun D i => (X.gam a (basisVec b) D (s i))⁻¹).symm.trans (AtTopCondition.of_eqImpl fun D i => inv_smul_smul _ _)
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
