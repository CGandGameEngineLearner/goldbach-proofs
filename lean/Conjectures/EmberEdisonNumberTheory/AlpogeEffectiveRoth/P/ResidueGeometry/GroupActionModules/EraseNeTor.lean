module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.RhsHl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry

section CommuteIsHomogeneousCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def EraseNeCondition (N : MatrixZModCondition M) (e : subgroupInProof_17 (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.subInProof_3 (N.instMulIdentityCard f)) = (e.1 S).subInProof_3 (N.instMulIdentityCard f)

namespace EraseNeCondition
variable {N : MatrixZModCondition M} {e e' : subgroupInProof_17 (M.Sub Unit)}
theorem ackMembership : EraseNeCondition N 1 := fun _ _ => rfl
theorem mul (h : EraseNeCondition N e) (h' : EraseNeCondition N e') : EraseNeCondition N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).subInProof_3 _
  rw [h', h]
theorem inlMemInr {l : List (subgroupInProof_17 (M.Sub Unit))} (h : ∀ e ∈ l, EraseNeCondition N e) : EraseNeCondition N l.prod :=
  List.prod_induction _ (fun _ _ => mul) ackMembership h
theorem mvPolynomialIdentity {u : (mvPolynomialMatrix M)ˣ} (h : N.CommuteIsHomogeneousCondition u.1) : EraseNeCondition N (subgroupSub u) := fun f S => by
  change (S.subInProof_3 _).subInProof_3 u.1 = (S.subInProof_3 u.1).subInProof_3 _
  rw [← SubmoduleSystem.Sub.mulIdentity_15, ← SubmoduleSystem.Sub.mulIdentity_15, (h f).eq]
theorem matrixInProof_95 (h : EraseNeCondition N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : LocSubmoduleCondition_2 (N.instMulIdentityCard f) x y c) :
    LocSubmoduleCondition_2 (N.instMulIdentityCard f) (e • x) (e • y) c := fun a => by
  rw [subgroupInProof_17.stepBoundInProof, subgroupInProof_17.stepBoundInProof, ← h]
  exact e.1.monotone (s a)
theorem torIdentity_2 (h : EraseNeCondition N e) (p D : ℕ) (t : Kˣ) : e * subgroupSub (N.tor p D t) = subgroupSub (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end EraseNeCondition

theorem AtTopOfForallCondition.monoMatrixGt {N : MatrixZModCondition M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : AtTopOfForallCondition N p y) {e : ℕ → ι → subgroupInProof_17 (M.Sub Unit)}
    (he : ∀ D i, EraseNeCondition N (e D i)) : AtTopOfForallCondition N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).matrixInProof_95 (hD i f hf hp)⟩
end CommuteIsHomogeneousCondition

section ValuationFilterCondition
variable {p m : ℕ}
theorem submoduleInProof_473 {k : ℕ →₀ ℤ} {a : ℕ} {u : VectorModPow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    SubringSubmoduleSubfieldCondition (submoduleInProof_42 a u) k k := submoduleInProof_133 (valueEqZero_110.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem submoduleIdentity_129 {a : ℕ} (ha : a ≠ 0) {w : VectorModPow p m} (hw : w 0 = 0) (u : VectorModPow p m) :
    submoduleInProof_42 a w * submoduleInProof_42 0 u = submoduleInProof_42 0 (u + u a • w.erase a) * submoduleInProof_42 a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (submoduleInProof_42 a w).1 ((submoduleInProof_42 0 u).1 v) = (submoduleInProof_42 0 _).1 ((submoduleInProof_42 a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [submoduleEqErase, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem aevalIdentity_59 (v : VectorModPow p m) : ModulesCondition (aevalIdentity_2 v) := Or.inl (Submodule.fg_span_singleton v)
theorem aevalIdentitySubmoduleSubfield_2 (k : ℕ →₀ ℤ) (a : ℕ) : ConstantHAbcStatementCondition k (aevalIdentity_2 (basisVec a : VectorModPow p m)) :=
  leAntisymmLeISupOfLe (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end ValuationFilterCondition

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
theorem actApp_4 {g : stableGLModPow p m} {N : MatrixZModCondition Ω} (h : X.subfieldInProof_8 g N = N) : EraseNeCondition N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).subInProof_3 _
  rw [appIdentity_20, N.measurableIdCellIdentityEq (X.act.coneStep g)]
  exact congrArg (fun N' : MatrixZModCondition Ω => SubmoduleSystem.Sub.subInProof_3 (N'.instMulIdentityCard f) _) h
theorem powBoundGam {k : ℕ →₀ ℤ} {a : ℕ} {u : VectorModPow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : PrimeFieldClosure p) :
    EraseNeCondition (X.powBoundInProof_16 k) (X.gam a u D t) := by
  unfold gam
  split_ifs with ht
  · exact EraseNeCondition.ackMembership
  · have hc : (X.powBoundInProof_16 k).CommuteIsHomogeneousCondition ((X.nlImpl a).tor p D (Units.mk0 t ht)).1 := X.powBoundInProof_116 _ _ _
    exact ((EraseNeCondition.mvPolynomialIdentity hc.fderivIdentity).mul (X.actApp_4 (X.subfieldEqPowBound (submoduleInProof_473 h)))).mul (EraseNeCondition.mvPolynomialIdentity hc)
theorem powBoundInProof_290 {k : ℕ →₀ ℤ} {𝔴 : submoduleSubfieldSubfield_2 p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    EraseNeCondition (X.powBoundInProof_16 k) (X.subInProof_11 𝔴 D i) := by
  refine EraseNeCondition.inlMemInr fun e he => ?_
  simp only [submoduleSubfieldSubfield_2.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.powBoundGam (h x hx) D _
theorem powBoundEqAevalIdentity (k : ℕ →₀ ℤ) (a D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    subgroupSub ((X.powBoundInProof_16 k).tor p D t) • X.ζ (aevalIdentity_2 (basisVec a)) = X.ζ (aevalIdentity_2 (basisVec a)) :=
  subgroupSubEqX fun c => MatrixZModCondition.stabInProof (X.powBoundInProof_24 (aevalIdentity_59 _) (aevalIdentitySubmoduleSubfield_2 k a) c) _

theorem gamIdentity_22 (x : VectorModPow p m × (ι → PrimeFieldClosure p)) (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    X.subInProof_11 (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i) * X.subInProof_11 𝔴 D i := by simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at]
theorem oneIdentity_294 (D : ℕ) (i : ι) : X.subInProof_11 ([] : submoduleSubfieldSubfield_2 p m ι) D i = 1 := rfl
theorem valuationBoundEqSupport (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) : X.valuationBound_13 𝔴 D i = X.subInProof_11 𝔴 D i • X.ζ (aevalIdentity_2 (basisVec 0)) := rfl
theorem valuationBoundEqGam (x : VectorModPow p m × (ι → PrimeFieldClosure p)) (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    X.valuationBound_13 (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i) • X.valuationBound_13 𝔴 D i := by rw [valuationBoundEqSupport, gamIdentity_22, mul_smul, valuationBoundEqSupport]
theorem torEqSubfield_2 (𝔴 : submoduleSubfieldSubfield_2 p m ι) (r : ι → (PrimeFieldClosure p)ˣ) (D : ℕ) (i : ι) :
    subgroupSub ((X.nlImpl 0).tor p D (r i))⁻¹ * X.subInProof_11 𝔴 D i * subgroupSub ((X.nlImpl 0).tor p D (r i)) =
      X.subInProof_11 (𝔴.map fun x => (x.1, (fun i => (r i : PrimeFieldClosure p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [oneIdentity_294]
  | cons x 𝔴 ih =>
    rw [List.map_cons, gamIdentity_22, gamIdentity_22, ← ih]
    simp only [Pi.mul_apply]
    rw [← torEqGam, map_inv]
    group
theorem submoduleEqGam {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.a (submoduleInProof_42 a (basisVec b)) * X.gam 0 u D t = X.gam 0 (u + u a • basisVec b) D t * X.a (submoduleInProof_42 a (basisVec b)) := by
  unfold gam
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : EraseNeCondition (X.nlImpl 0) (X.a (submoduleInProof_42 a (basisVec b))) := X.actApp_4 (X.subfieldEqPowBound (submoduleInProof_473 fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (submoduleInProof_42 a (basisVec b))) (subgroupSub ((X.nlImpl 0).tor p D (Units.mk0 t ht))) := hc.torIdentity_2 p D _
  have h₂ := congrArg X.a (submoduleIdentity_129 ha (w := basisVec b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem submoduleEqValuationBound {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (submoduleInProof_42 a (basisVec b))) • X.valuationBound_13 𝔴 D i =
      X.valuationBound_13 (𝔴.flatMap fun x => [x, (x.1 a • basisVec b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, valuationBoundEqAevalIdentity]
    split_ifs
    · exact one_smul _ _
    · rw [X.zModSubfieldEq _ (aevalIdentity_59 _), aevalIdentityIdentity_3, submoduleEqErase, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, valuationBoundEqGam, valuationBoundEqGam, valuationBoundEqGam, ← ih]
    by_cases hs : s i = 0
    · simp [hs, gamEqOne]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.submoduleEqGam ha hb hab, gamIdentity_7, mul_assoc]
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
