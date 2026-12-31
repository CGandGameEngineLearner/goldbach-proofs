
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.BaseChangeTransfer
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.D2Transfer
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.MatrixOrbital
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.Horospheres
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.PinnedLift
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.SymmetricPower
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.ToricFunctoriality

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Regression
open LanglandsGroups.EndoscopyLGroup.Tree

/-- (even,odd) independently on the unit, first and second nontrivial shells. -/
def counts (q k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  ((orbital q k 0 0,orbital q k 0 1),(orbital q k 1 0,orbital q k 1 1),
    (orbital q k 2 0,orbital q k 2 1))

theorem q2 :
    counts 2 0 = ((1,0),(0,3),(6,0)) ∧
    counts 2 1 = ((1,3),(6,0),(0,12)) ∧
    counts 2 2 = ((7,3),(0,12),(24,0)) := by
  norm_num [counts,shell,unit_rec,orbital,Finset.sum_range_succ,origin,branching]

theorem q3 :
    counts 3 0 = ((1,0),(0,4),(12,0)) ∧
    counts 3 1 = ((1,4),(12,0),(0,36)) ∧
    counts 3 2 = ((13,4),(0,36),(108,0)) := by
  norm_num [counts,shell,unit_rec,orbital,Finset.sum_range_succ,origin,branching]

theorem q5 :
    counts 5 0 = ((1,0),(0,6),(30,0)) ∧
    counts 5 1 = ((1,6),(30,0),(0,150)) ∧
    counts 5 2 = ((31,6),(0,150),(750,0)) := by
  norm_num [counts,shell,unit_rec,orbital,Finset.sum_range_succ,origin,branching]

open RankOne

theorem sign_samples {q k : ℕ} (hq : q = 2 ∨ q = 3 ∨ q = 5) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    (delta q k * twisted q k 0 = 1) ∧
    (delta q k * twisted q k 1 = -((q:ℂ)+1)) ∧
    (delta q k * twisted q k 2 = ((q:ℂ)+1)*q) ∧
    (delta q k = if k = 0 then 1 else if k = 1 then -1/(q:ℂ) else 1/(q:ℂ)^2) := by
  have h : 1 < q := by omega
  rw [fundamental_lemma h,fundamental_lemma h,fundamental_lemma h, factor]
  have e := sign_basis q 0
  have f := sign_basis q 1
  norm_num at e f
  rcases hk with rfl|rfl|rfl <;> norm_num [e,f,show basis q 0 = 1 by rfl]

theorem wrong_normalization : ((-2:ℤ)*twisted 2 1 0) = 4 := by
  rw [twisted_unit]
  norm_num

theorem gl2_det_two : (BaseChange.gl _ 2).pull BaseChange.T₂ = BaseChange.T₂ ^ 2 :=
  BaseChange.determinant 2
theorem gl2_det_three : (BaseChange.gl _ 3).pull BaseChange.T₂ = BaseChange.T₂ ^ 3 :=
  BaseChange.determinant 3

theorem sym_square (t : Tor (Fin 2)) :
    ((symTransfer 2).pull (e₂ _)).val t =
      (t 0 : ℂ)^3 * t 1 + (t 0 : ℂ)^2 * (t 1 : ℂ)^2 + t 0 * (t 1 : ℂ)^3 := by
  rw [sym_e₂]
  simp [Fin.sum_univ_succ]
  ring

end Regression

end LanglandsGroups.EndoscopyLGroup
