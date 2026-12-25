module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.ClosedConditionDimCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SumMapRangeIndexPolyTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section Action
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def subalgebraEnd_7 : subalgebraSubalgebraEnd b a →ₐ[K] (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd := (existsSubalgebraEndSub h).choose

open Classical in
def arithmeticActionImpl (f : M.toSubmoduleSystem.subalgebraEnd) : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd := if hf : f ∈ subalgebraSubalgebraEnd b a then subalgebraEnd_7 h ⟨f, hf⟩ else 0

variable {h} {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem arithmeticActionIdentity_9 (hf : f ∈ subalgebraSubalgebraEnd b a) : arithmeticActionImpl h f = subalgebraEnd_7 h ⟨f, hf⟩ := dite_eq_left hf

theorem arithmeticActionEqEval : arithmeticActionImpl h 1 = 1 := (arithmeticActionIdentity_9 (one_mem _)).trans (map_one (subalgebraEnd_7 h))

theorem arithmeticActionEqZero : arithmeticActionImpl h 0 = 0 := (arithmeticActionIdentity_9 (zero_mem _)).trans (map_zero (subalgebraEnd_7 h))

theorem arithmeticActionIdentity (hf : f ∈ subalgebraSubalgebraEnd b a) (hg : g ∈ subalgebraSubalgebraEnd b a) : arithmeticActionImpl h (f * g) = arithmeticActionImpl h f * arithmeticActionImpl h g := by
  rw [arithmeticActionIdentity_9 hf, arithmeticActionIdentity_9 hg, arithmeticActionIdentity_9 (mul_mem hf hg), ← map_mul]
  rfl

theorem arithmeticActionIdentity_5 (hf : f ∈ subalgebraSubalgebraEnd b a) (hg : g ∈ subalgebraSubalgebraEnd b a) : arithmeticActionImpl h (f + g) = arithmeticActionImpl h f + arithmeticActionImpl h g := by
  rw [arithmeticActionIdentity_9 hf, arithmeticActionIdentity_9 hg, arithmeticActionIdentity_9 (add_mem hf hg)]
  exact (subalgebraEnd_7 h).toLinearMap.map_add ⟨f, hf⟩ ⟨g, hg⟩

theorem actIdentity (r : K) (hf : f ∈ subalgebraSubalgebraEnd b a) : arithmeticActionImpl h (r • f) = r • arithmeticActionImpl h f := by
  rw [arithmeticActionIdentity_9 hf, arithmeticActionIdentity_9 (Subalgebra.smul_mem _ hf r)]
  exact (subalgebraEnd_7 h).toLinearMap.map_smul r ⟨f, hf⟩

theorem arithmeticActionIdentity_44 {ι : Type} (s : Finset ι) {F : ι → M.toSubmoduleSystem.subalgebraEnd} (hF : ∀ i ∈ s, F i ∈ subalgebraSubalgebraEnd b a) :
    arithmeticActionImpl h (∑ i ∈ s, F i) = ∑ i ∈ s, arithmeticActionImpl h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using arithmeticActionEqZero
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, F k ∈ subalgebraSubalgebraEnd b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, arithmeticActionIdentity_5 (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem arithmeticActionIdentity_49 (hf : f ∈ subalgebraSubalgebraEnd b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (subInProof_31 h Unit S).subInProof_3 (arithmeticActionImpl h f) = subInProof_31 h Unit (S.subInProof_3 f) := by
  rw [arithmeticActionIdentity_9 hf]
  exact (existsSubalgebraEndSub h).choose_spec.1 ⟨f, hf⟩ S hS

def subalgebraEnd_6 (u : M.toSubmoduleSystem.subalgebraEndˣ) (hu : u.1 ∈ subalgebraSubalgebraEnd b a) (hu' : u⁻¹.1 ∈ subalgebraSubalgebraEnd b a) :
    (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEndˣ :=
  Units.mk (arithmeticActionImpl h u.1) (arithmeticActionImpl h u⁻¹.1) (by rw [← arithmeticActionIdentity hu hu', Units.mul_inv, arithmeticActionEqEval])
    (by rw [← arithmeticActionIdentity hu' hu, Units.inv_mul, arithmeticActionEqEval])

variable (h)
theorem finrankBoundIff {S T : M.Sub Unit} : subInProof_31 h Unit S ≤ subInProof_31 h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [iffSupLeIffAndIffLeft, Sub.nIdentity, Sub.nIdentity]

theorem finrankBoundEqTop : subInProof_31 h Unit a = ⊤ := by
  rw [← topIdentity_6 h Unit]
  exact le_antisymm ((subInProof_31 h Unit).mono le_top) ((finrankBoundIff h).2 (by simp))

theorem leAntisymmInfLeLeftEq (S : M.Sub Unit) : subInProof_31 h Unit (S ⊓ a ⊔ b) = subInProof_31 h Unit S :=
  le_antisymm ((finrankBoundIff h).2 inf_le_left)
    ((finrankBoundIff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem finrankBoundIdentity (S : M.Sub Unit) : rank (subInProof_31 h Unit S) = rank (S ⊓ a) - rank (S ⊓ b) := by
  rw [subIdentity_21, Sub.nIdentity, Sub.nIdentity]
end Action

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem rangeNonneg {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A] (T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A) (V : Submodule (intermediateFieldAlgebraicClosure p) A)
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), idealSpan T ξ ∈ V) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (submoduleMembership_62 T I)

omit [Fintype B] [DecidableEq B] in
theorem idealSpanIdentity_25 {A ι : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A] (s : Finset ι) (T : ι → WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A)
    (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : idealSpan (∑ i ∈ s, T i) ξ = ∑ i ∈ s, idealSpan (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

omit [Fintype B] [DecidableEq B] in
theorem idealSpanEqArithmeticAction {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {b a : M.Sub Unit} (h : b ≤ a) (T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd)
    (hT : ∀ I, T I ∈ subalgebraSubalgebraEnd b a) (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    idealSpan (T.mapRange (arithmeticActionImpl h) arithmeticActionEqZero) ξ = arithmeticActionImpl h (idealSpan T ξ) := by
  rw [idealSpan, WittCoordinatePolynomials.val, Finsupp.sum_mapRange_index fun _ => smul_zero _, idealSpan, WittCoordinatePolynomials.val, Finsupp.sum, Finsupp.sum,
    arithmeticActionIdentity_44 _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (actIdentity _ (hT I)).symm

theorem mulIdentity_583 {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A] {T T' : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A} {x y : A}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), x * idealSpan T ξ * y = idealSpan T' ξ) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : x * T I * y = T' I := by
  have h0 : x * 0 * y = 0 := by rw [mul_zero, zero_mul]
  have zero : T.mapRange (fun t => x * t * y) h0 - T' = 0 := xEqZero_10 (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [idealSpan, WittCoordinatePolynomials.val, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I

theorem toRingHomIdentity {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι) (F : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → M.toSubmoduleSystem.subalgebraEnd)
    (Q : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd, (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h' * F ξ * G.π h = idealSpan co ξ) :
    ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd, (∀ ξ, F ξ = idealSpan co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq : ∀ ξ, F ξ = idealSpan (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [idealSpanIdentity_25, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← mulIdentity_583 (fun ξ => by rw [← eq, val]) I]
end Poly

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SumMapRangeIndexPolyTheory
