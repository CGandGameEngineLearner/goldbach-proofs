module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.RhsHl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.StabIci
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.MapEqConsIffDiteEqRight

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
open Classical in
def maxLeRange (D : ℕ) : VectorModPow p m → List (VectorModPow p m × PrimeFieldClosure p) → (mvPolynomialMatrix Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then maxLeRange D v 𝔴 else
      ((X.mvPolynomialInProof_3 v).tor p D (Units.mk0 _ h))⁻¹ * (X.mvPolynomialInProof_3 (v + l.1)).tor p D (Units.mk0 _ h) * maxLeRange D (v + l.1) 𝔴
open Classical in
def _root_.ArithmeticProofFramework.PrimePowerModules.supportLeUniv (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) : VectorModPow p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem diteEqLeftSubmoduleSubfieldEq (D : ℕ) (v : VectorModPow p m) {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 = 0) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.maxLeRange D v (l :: 𝔴) = X.maxLeRange D v 𝔴 := dite_eq_left h
private theorem mvPolynomialIdentity_234 (D : ℕ) (v : VectorModPow p m) {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 ≠ 0) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.maxLeRange D v (l :: 𝔴) = ((X.mvPolynomialInProof_3 v).tor p D (Units.mk0 _ h))⁻¹ * (X.mvPolynomialInProof_3 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.maxLeRange D (v + l.1) 𝔴 := dite_eq_right h
private theorem submoduleSubfieldSubfieldEq_2 {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 = 0) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    supportLeUniv (l :: 𝔴) = supportLeUniv 𝔴 := by simp [supportLeUniv, h]
private theorem addIdentity_429 {l : VectorModPow p m × PrimeFieldClosure p} (h : l.2 ≠ 0) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    supportLeUniv (l :: 𝔴) = l.1 + supportLeUniv 𝔴 := by simp [supportLeUniv, h]
private theorem gamIdentity_42 (D : ℕ) (l : VectorModPow p m × PrimeFieldClosure p) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.finrankEqSubmodule D (l :: 𝔴) = X.gam 0 l.1 D l.2 • X.finrankEqSubmodule D 𝔴 := by
  rw [finrankEqSubmodule, finrankEqSubmodule, ← mul_smul, subInProof_6, subInProof_6, List.map_cons, List.prod_cons]

private theorem submoduleEqSubgroupSub_2 (D : ℕ) (v w : VectorModPow p m) {t : PrimeFieldClosure p} (h : t ≠ 0) : X.a (submoduleInProof_42 0 v) * X.gam 0 w D t =
    subgroupSub (((X.mvPolynomialInProof_3 v).tor p D (Units.mk0 _ h))⁻¹ * (X.mvPolynomialInProof_3 (v + w)).tor p D (Units.mk0 _ h)) * X.a (submoduleInProof_42 0 (v + w)) := by
  rw [gam, dite_eq_right h, ← map_inv ((X.nlImpl 0).tor p D), ← mul_assoc, ← mul_assoc, X.torEqSubfield,
    mul_assoc _ (X.a (submoduleInProof_42 0 v)), ← map_mul X.a, ← submoduleIdentity_21, mul_assoc, X.torEqSubfield, subfieldEqMvPolynomial_3, subfieldEqMvPolynomial_3, map_inv,
    map_mul subgroupSub, mul_assoc]

theorem submoduleEqSubgroupSub (D : ℕ) (v : VectorModPow p m) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.a (submoduleInProof_42 0 v) • X.finrankEqSubmodule D 𝔴 = subgroupSub (X.maxLeRange D v 𝔴) • (X.mvPolynomialInProof_3 (v + supportLeUniv 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (submoduleInProof_42 0 v) • (1 : subgroupInProof_17 _) • X.ζ (aevalIdentity_2 (basisVec 0)) = subgroupSub 1 • (X.mvPolynomialInProof_3 (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, submoduleEqMvPolynomial]
  | cons l 𝔴 ih =>
    rw [gamIdentity_42]
    by_cases h : l.2 = 0
    · rw [diteEqLeftSubmoduleSubfieldEq X D v h, submoduleSubfieldSubfieldEq_2 h, h, gamEqOne, one_smul, ih]
    · rw [mvPolynomialIdentity_234 X D v h, addIdentity_429 h, ← mul_smul, submoduleEqSubgroupSub_2 X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem mvPolynomialIdentity_48 (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.finrankEqSubmodule D 𝔴 = subgroupSub (X.maxLeRange D 0 𝔴) • (X.mvPolynomialInProof_3 (supportLeUniv 𝔴)).up := by
  have h := X.submoduleEqSubgroupSub D 0 𝔴
  rwa [submoduleEqZ, map_one, one_smul, zero_add] at h

private theorem pMembership_4 {W : subringInProof_5 p m} {𝔴 : List (VectorModPow p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : supportLeUniv 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem torMvPolynomial {𝒩 : Set (subringInProof_5 p m)} {W : subringInProof_5 p m} (hW : ∀ u ∈ W, aevalIdentity_2 (basisVec 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (VectorModPow p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : VectorModPow p m} (hvImpl : v ∈ W) :
    X.SubfieldIsHomogeneousCondition 𝒩 (X.maxLeRange D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.SubfieldIsHomogeneousCondition 𝒩 ((X.mvPolynomialInProof_3 u).tor p D t).1 := fun u hu t =>
    SubfieldIsHomogeneousCondition.instMulIdentityCard (N := X.mvPolynomialInProof_3 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact SubfieldIsHomogeneousCondition.ackMembership
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hvImpl (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [diteEqLeftSubmoduleSubfieldEq X D v h0]; exact ih hvImpl
    · rw [mvPolynomialIdentity_234 X D v h0]; exact ((tor v hvImpl _).fderivIdentity.mul (tor _ hl _)).mul (ih hl)

theorem overInProof_9 {𝒩 : Set (subringInProof_5 p m)} {W : subringInProof_5 p m} (hW : ∀ u ∈ W, aevalIdentity_2 (basisVec 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (VectorModPow p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.finrankEqSubmodule D 𝔴) := by
  rw [mvPolynomialIdentity_48]
  exact Over.mvPolynomialIdentity (torMvPolynomial X hW hH D h (zero_mem _)) (Over.zeta (hW _ (pMembership_4 h)))

section ActsBelow
variable {π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m}

private theorem mapListSumMapMapGt_2 (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) : supportLeUniv (𝔴.map fun l => (π l.1, l.2)) = π (supportLeUniv 𝔴) := by
  rw [supportLeUniv, supportLeUniv, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem nilAckMembershipGt (hπ : SubmoduleSubfieldZModIdemMapEqCons π) (D : ℕ) (v : VectorModPow p m) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    (X.mapEqConsIff hπ).AckMembershipFderivIdentityCondition (X.maxLeRange D v 𝔴) (X.maxLeRange D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .ackMembership
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [diteEqLeftSubmoduleSubfieldEq X D v h, diteEqLeftSubmoduleSubfieldEq X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [mvPolynomialIdentity_234 X D v h, mvPolynomialIdentity_234 X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.mvPolynomialTor hπ v D _).fderivIdentity.mul (X.mvPolynomialTor hπ _ D _)).mul (ih _)

private theorem mapZeroMvPolynomialGt (hπ : SubmoduleSubfieldZModIdemMapEqCons π) (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) :
    (X.mapEqConsIff hπ).TendstoStepCondition (X.finrankEqSubmodule D 𝔴) (X.finrankEqSubmodule D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := nilAckMembershipGt X hπ D 0 𝔴
  rw [map_zero] at h
  rw [mvPolynomialIdentity_48, mvPolynomialIdentity_48, mapListSumMapMapGt_2]
  exact .mvPolynomialIdentity h.1 h.2 (X.mvPolynomialInProof_360 hπ _)

private def cardLeMul (z : List ((VectorModPow p m × (ι → PrimeFieldClosure p)) × ℕ)) : List (ℕ × (ι → PrimeFieldClosure p)) := z.map fun q => (q.2, q.1.2)

private theorem valuationBoundSubfieldNodup_3 (hπ : SubmoduleSubfieldZModIdemMapEqCons π) {z : List ((VectorModPow p m × (ι → PrimeFieldClosure p)) × ℕ)}
    (hz : ∀ q ∈ z, π (basisVec q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.mapEqConsIff hπ).TendstoStepCondition (X.valuationBound_13 (subfieldNodup p m (cardLeMul z)) D i) (X.valuationBound_13 (z.map Prod.fst) D i) := by
  have e : ((subfieldNodup p m (cardLeMul z)).at i).map (fun l => (π l.1, l.2)) =
      (submoduleSubfieldSubfield_2.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [submoduleSubfieldSubfield_2.at, subfieldNodup, cardLeMul, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := mapZeroMvPolynomialGt X hπ D ((subfieldNodup p m (cardLeMul z)).at i)
  rwa [e, eraseIdentity] at h
end ActsBelow

omit [Fact p.Prime] in
private theorem mapMapGt {β : Type} (z : List ((VectorModPow p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem valueNeZero_313 {z : List ((VectorModPow p m × (ι → PrimeFieldClosure p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ cardLeMul z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem valuationBound_47 {𝔴 mulIdentity_1576 : submoduleSubfieldSubfield_2 p m ι} (h : 𝔴.Perm mulIdentity_1576) : AtTopCondition p (X.valuationBound_13 𝔴) (X.valuationBound_13 mulIdentity_1576) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := submoduleSubfieldEqNodup 𝔴
  obtain ⟨z', e, rfl⟩ := permIdentity Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.valuationBoundSubfieldNodup (𝔞 := cardLeMul z) (hHaSingleIdentity := cardLeMul z') (mapMapGt z ▸ nd) (valueNeZero_313 fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => MatrixZModCondition.ofForall_2 (valuationBoundSubfieldNodup_3 X hπ (fun q hq => (hz q hq).2) D i)
    (valuationBoundSubfieldNodup_3 X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem valuationBound_38 (𝔴 : submoduleSubfieldSubfield_2 p m ι) : AtTopOfForallCondition (X.nlImpl 0) p (X.valuationBound_13 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := submoduleSubfieldEqNodup 𝔴
  obtain ⟨c, hc⟩ := X.valuationBoundSubfieldNodup_2 (𝔞 := cardLeMul z) (mapMapGt z ▸ nd) (valueNeZero_313 fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.mvPolynomialInProof_304 hπ 0 f
  rw [map_zero, X.mvPolynomialIdentity_33] at hφ
  have hx := valuationBoundSubfieldNodup_3 X hπ (fun q hq => (hz q hq).2) D i
  exact MatrixZModCondition.tendstoGtOfForall hφ hx hx (hD i f hf hp)
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
