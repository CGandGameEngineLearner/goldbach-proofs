
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring




noncomputable section
namespace LFInfra.LocalGlobalWild

open scoped Classical

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- I is a finite inertia quotient. The cutoff retains all nontrivial lower groups. -/
structure Ramification (I : Type) [Group I] where
  p : ℕ
  prime : Nat.Prime p
  wild : Sylow p I
  lower : ℕ → Subgroup I
  zero : lower 0 = ⊤
  one : lower 1 = wild.toSubgroup
  decreasing : Antitone lower
  cutoff : ℕ
  ends : ∀ i > cutoff, lower i = ⊥

section
variable {I : Type} [Group I] [Fintype I] {K : Type} [Field K]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def lowerSum (R : Ramification I) (S : Finset ℕ) (H : Subgroup I)
    (n : ℕ) (tr : I → K) : K :=
  (∑ i ∈ S, ∑ g : I, if g ∈ R.lower i ∧ g ∈ H then (n : K) - tr g else 0) /
    (Nat.card H : K)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def SwanConductor (R : Ramification I) (H : Subgroup I) (n : ℕ) (tr : I → K) :=
  lowerSum R (Finset.Icc 1 R.cutoff) H n tr

end

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- Finite inertia acting through a representation whose rational character
detects its kernel at the dimension. This includes permutation characters. -/
structure Observation (I T : Type) [Group I] [Group T] where
  ρ : I →* T
  rank : ℕ
  tr : I → ℚ
  nonneg : ∀ g, 0 ≤ tr g
  upper : ∀ g, tr g ≤ rank
  detects : ∀ g, tr g = rank ↔ ρ g = 1

namespace Observation
variable {I T : Type} [Group I] [Group T] [Fintype I]
  (D : Observation I T) (R : Ramification I)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def sw := SwanConductor R ⊤ D.rank D.tr

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
def cost (j : ℕ) (g : I) : ℚ := if g ∈ R.lower j then (D.rank : ℚ) - D.tr g else 0

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem formula : D.sw R =
    (∑ j ∈ Finset.Icc 1 R.cutoff, ∑ g, D.cost R j g) / (Fintype.card I : ℚ) := by
  simp [sw,SwanConductor,lowerSum,cost,Nat.card_eq_fintype_card]

omit [Fintype I] in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem bounds (j : ℕ) (g : I) : 0 ≤ D.cost R j g ∧ D.cost R j g ≤ D.rank := by
  unfold cost
  split
  · exact ⟨sub_nonneg.mpr (D.upper g),sub_le_self _ (D.nonneg g)⟩
  exact ⟨le_rfl,by positivity⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem estimate : 0 ≤ D.sw R ∧ D.sw R ≤ (R.cutoff : ℚ) * D.rank := by
  rw [formula]
  have pos : 0 < (Fintype.card I : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun g _ => (D.bounds R j g).1) pos.le,(div_le_iff₀ pos).mpr ?_⟩
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 R.cutoff, ∑ _g : I, (D.rank : ℚ) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun g _ => (D.bounds R j g).2
    _ = _ := by simp [Nat.card_Icc]; ring

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
theorem zero_iff : D.sw R = 0 ↔ R.wild.toSubgroup ≤ D.ρ.ker := by
  rw [formula,div_eq_zero_iff]
  have ne : (Fintype.card I : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [or_iff_left ne, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg fun g _ => (D.bounds R j g).1)]
  constructor
  · intro h g hg
    rw [← R.one] at hg
    by_cases le : 1 ≤ R.cutoff
    · have e := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
        (D.bounds R 1 x).1)).mp (h 1 (Finset.mem_Icc.mpr ⟨le_rfl,le⟩)) g (Finset.mem_univ _)
      rw [cost,ite_eq_left hg,sub_eq_zero] at e
      exact (D.detects g).mp e.symm
    rw [R.ends 1 (lt_of_not_ge le),Subgroup.mem_bot] at hg
    exact hg.symm ▸ D.ρ.ker.one_mem
  intro kill j hj
  apply Finset.sum_eq_zero
  intro g _
  unfold cost
  split
  · rename_i hg
    have h := R.decreasing (Finset.mem_Icc.mp hj).1 hg
    rw [R.one] at h
    exact sub_eq_zero.mpr ((D.detects g).mpr (kill h)).symm
  rfl

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 5000 in
/-- On a single positive lower layer a full rank loss occurs at every
non-kernel element of the regular action. -/
def regular (ρ : I →* T) : Observation I T where
  ρ := ρ
  rank := Fintype.card I
  tr g := if ρ g = 1 then Fintype.card I else 0
  nonneg _ := by split <;> positivity
  upper _ := by split <;> first | exact le_rfl | positivity
  detects g := by
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h,Ne.symm (show (Fintype.card I : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end Observation

end LFInfra.LocalGlobalWild
end
