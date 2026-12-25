module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.RhsHl
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.StabIci
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

theorem submoduleIdentity_31 [Fact p.Prime] (a : ℕ) (u : VectorModPow p m) : valuationStrictBound (submoduleInProof_42 a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : stableGLModPow p m) a, (submoduleInProof_42 a u).1 v = v := fun v hvImpl => by
    rw [submoduleEqErase, subgroupZModIff.1 hvImpl, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hvImpl => ⟨v, hvImpl, fix v hvImpl⟩
  rintro _ ⟨v, hvImpl, rfl⟩
  exact (fix v hvImpl).symm ▸ hvImpl

theorem submoduleEqErase_4 (a : ℕ) (u : VectorModPow p m) : (submoduleInProof_42 a u).1 (basisVec a) = basisVec a + u.erase a := by
  rw [submoduleEqErase, Finsupp.single_eq_same, one_smul]

theorem submoduleIdentity_193 (a : ℕ) (u : VectorModPow p m) : submoduleInProof_42 a (u.erase a) = submoduleInProof_42 a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [submoduleEqErase, submoduleEqErase, Finsupp.erase_idem]

structure SubmoduleSubfieldZModIdemMapEqCons (π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m) : Prop where
  idem : ∀ v, π (π v) = π v
  signIdentity : ∀ᶠ l in atTop, π (basisVec l) = basisVec l
  centre : π (basisVec 0) = basisVec 0
  coord : ∀ v, π v 0 = v 0

namespace SubmoduleSubfieldZModIdemMapEqCons
variable {π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (h : SubmoduleSubfieldZModIdemMapEqCons π)
include h

theorem subMemLinearMap (v : VectorModPow p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem isComplLinearMap : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ hvImpl ⟨w, rfl⟩
    rw [← h.idem w]; exact hvImpl
  · exact Submodule.mem_sup.2 ⟨_, h.subMemLinearMap v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem linearMapRange_2 : AtTopCondition_4 (LinearMap.range π) := h.signIdentity.mono fun _ hl => ⟨_, hl⟩

theorem linearMapKer_5 : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.signIdentity
  refine Submodule.fg_def.2 ⟨(fun l => basisVec l - π (basisVec l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hvImpl => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.subMemLinearMap _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => basisVec l - π (basisVec l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hvImpl hw => rw [map_add, add_sub_add_comm]; exact add_mem hvImpl hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 hvImpl] using key v

theorem valueEqZero_730 {v : VectorModPow p m} (hvImpl : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 hvImpl, Finsupp.zero_apply]

theorem eraseIdentity_6 (v : VectorModPow p m) : π (basisVec 0 + v.erase 0) = basisVec 0 + (π v).erase 0 := by
  have e : ∀ w : VectorModPow p m, w.erase 0 = w - w 0 • basisVec 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem aevalIdentityIdentity_65 (x : VectorModPow p m) : aevalIdentity_2 x ⊔ LinearMap.ker π = aevalIdentity_2 (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.subMemLinearMap x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.subMemLinearMap x), by abel⟩

theorem disjointAevalIdentity {x : VectorModPow p m} (hx : x 0 = 1) : Disjoint (aevalIdentity_2 x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v hvImpl hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvImpl
  have hc : c = 0 := by simpa [hx] using h.valueEqZero_730 hv'
  rw [hc, zero_smul]
end SubmoduleSubfieldZModIdemMapEqCons

theorem submoduleSubfieldEqNodup {β : Type} (𝔴 : List (VectorModPow p m × β)) :
    ∃ π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m, SubmoduleSubfieldZModIdemMapEqCons π ∧ ∃ z : List ((VectorModPow p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (basisVec q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra hNeInProof
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 hNeInProof⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → VectorModPow p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else basisVec n
  let π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m := Finsupp.linearCombination _ f
  have algebraicNumbersOfBijective : ∀ n, π (basisVec n) = f n := fun n => by simp [π]
  have low : ∀ v : VectorModPow p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v hvImpl => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (hvImpl n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (basisVec n)) = π (basisVec n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [algebraicNumbersOfBijective]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (basisVec n) = basisVec n := by rw [algebraicNumbersOfBijective]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [algebraicNumbersOfBijective]; exact dite_eq_right (by omega)
  · rw [algebraicNumbersOfBijective]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (basisVec n) 0 = basisVec n 0
    rw [algebraicNumbersOfBijective]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [algebraicNumbersOfBijective, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem permIdentity {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨kInProof_2, hz', e''⟩ := ih' z' e'
    exact ⟨kInProof_2, hz.trans hz', e''⟩

namespace MatrixZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : MatrixZModCondition M} {u u₀ v v₀ : (mvPolynomialMatrix M)ˣ}
def AckMembershipFderivIdentityCondition (n : MatrixZModCondition M) (u u₀ : (mvPolynomialMatrix M)ˣ) : Prop := n.StabStepCondition u.1 u₀.1 ∧ n.StabStepCondition u⁻¹.1 u₀⁻¹.1
theorem AckMembershipFderivIdentityCondition.ackMembership : n.AckMembershipFderivIdentityCondition 1 1 := ⟨StabStepCondition.ackMembership, StabStepCondition.ackMembership⟩
theorem AckMembershipFderivIdentityCondition.fderivIdentity (h : n.AckMembershipFderivIdentityCondition u u₀) : n.AckMembershipFderivIdentityCondition u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem AckMembershipFderivIdentityCondition.mul (h : n.AckMembershipFderivIdentityCondition u u₀) (h' : n.AckMembershipFderivIdentityCondition v v₀) : n.AckMembershipFderivIdentityCondition (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end MatrixZModCondition

namespace SubfieldActSubgroupZModModulesData
variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem subfieldEqMvPolynomial_3 (v : VectorModPow p m) : X.subfieldInProof_8 (submoduleInProof_42 0 v) (X.nlImpl 0) = X.mvPolynomialInProof_3 v := by
  rw [← X.mvPolynomialIdentity_33, X.subfieldEqMvPolynomial_2 (submoduleIdentity_31 0 v) (submoduleEqErase_4 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem submoduleEqMvPolynomial (v : VectorModPow p m) : X.a (submoduleInProof_42 0 v) • X.ζ (aevalIdentity_2 (basisVec 0)) = (X.mvPolynomialInProof_3 v).up := by
  rw [X.zModSubfieldEq _ (.inl (Submodule.fg_span_singleton _)), spanIdentity_21, Set.image_singleton, submoduleEqErase_4]; rfl

theorem gamIdentity_40 (a : ℕ) (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) : X.gam a (u.erase a) D t = X.gam a u D t := by
  rw [gam, gam, submoduleIdentity_193]

theorem eraseIdentity (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) : X.finrankEqSubmodule D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.finrankEqSubmodule D 𝔴 := by
  simp only [finrankEqSubmodule, subInProof_6, List.map_map, Function.comp_def, gamIdentity_40]

variable {π : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (h : SubmoduleSubfieldZModIdemMapEqCons π)
def mapEqConsIff : MatrixZModCondition Ω := X.oneLtLog h.linearMapKer_5 h.linearMapRange_2 h.isComplLinearMap

theorem mvPolynomialInProof_360 (v : VectorModPow p m) : (X.mapEqConsIff h).TendstoStepCondition (X.mvPolynomialInProof_3 v).up (X.mvPolynomialInProof_3 (π v)).up := by
  have one : ∀ w : VectorModPow p m, (basisVec 0 + w.erase 0 : VectorModPow p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : VectorModPow p m, ModulesCondition (aevalIdentity_2 x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.mapEqConsIff h).TendstoStepCondition (X.ζ (aevalIdentity_2 _)) (X.ζ (aevalIdentity_2 _))
  refine .limSubConst (X.hAInProof _ _ _ (fg _) ?_) ((X.aevalIdentityIdentity_27 (one _)).trans (X.aevalIdentityIdentity_27 (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.eraseIdentity_6 v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.aevalIdentityIdentity_11 (fg _) (.inl h.linearMapKer_5) (h.disjointAevalIdentity (one _)),
      ← X.aevalIdentityIdentity_11 (fg _) (.inl h.linearMapKer_5) (h.disjointAevalIdentity (one _)), h.aevalIdentityIdentity_65, h.eraseIdentity_6]

theorem mvPolynomialInProof_670 (v : VectorModPow p m) : (X.mapEqConsIff h).TendstoStepCondition (X.mvPolynomialInProof_3 v).totalDegreeIffEval (X.mvPolynomialInProof_3 (π v)).totalDegreeIffEval := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => subgroupZModIff.2 (h.valueEqZero_730 hw)
  refine .zeroDivStab (x := X.ζ (hyp 1 0)) (X.hAInProof _ _ _ (.inr (filterUpwardsEventuallyNeAtTop 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.isComplLinearMap.sup_eq_top, top_inf_eq]

theorem mvPolynomialInProof_304 (v : VectorModPow p m) (f : ℝ → PrimeFieldClosure p) : (X.mapEqConsIff h).StabStepCondition ((X.mvPolynomialInProof_3 v).instMulIdentityCard f) ((X.mvPolynomialInProof_3 (π v)).instMulIdentityCard f) := by
  have comapBound : (X.mvPolynomialInProof_3 v).DifferentiableOnIccCondition (X.ζ (LinearMap.ker π)) :=
    X.mvPolynomialInProof_196 v (.inl h.linearMapKer_5) fun _ hw => subgroupZModIff.2 (h.valueEqZero_730 hw)
  exact MatrixZModCondition.StabStepCondition.instMulIdentityCard (m := X.mapEqConsIff h) comapBound (X.mvPolynomialInProof_360 h v) (X.mvPolynomialInProof_670 h v) f

theorem mvPolynomialTor (v : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    (X.mapEqConsIff h).AckMembershipFderivIdentityCondition ((X.mvPolynomialInProof_3 v).tor p D t) ((X.mvPolynomialInProof_3 (π v)).tor p D t) :=
  ⟨X.mvPolynomialInProof_304 h v _, by rw [← map_inv, ← map_inv]; exact X.mvPolynomialInProof_304 h v _⟩
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
