import Conjectures.EdgePublic.FerroTwoRootClustering.WardFlow
import Conjectures.EdgePublic.FerroTwoRootClustering.WardReplica
import Conjectures.EdgePublic.FerroTwoRootClustering.WardSame

noncomputable section
namespace FTOD.Root
open Finset Equiv Matrix NormedSpace Press Axis Ward
open scoped Classical

variable {l : ℕ} {β t : ℝ}

lemma Ward.swap_sum {x : X l} (hx : x ≠ 0) :
    Patch.trans 0 x = (1/2:ℝ) • (1 : SpinOp (X l)) +
      (2:ℝ) • (spinZ 0 * spinZ x) + plus 0 * minus x + minus 0 * plus x := by
  have h := spinPair_ne (Ne.symm hx)
  change spinPair 0 x = _ + (1/2:ℝ) • Patch.trans 0 x at h
  calc
    _ = (1/2:ℝ) • (1 : SpinOp (X l)) + (2:ℝ) • spinPair 0 x := by
      rw [h]
      module
    _ = _ := by
      unfold spinPair plus minus
      simp only [sub_mul,add_mul,mul_add,mul_sub]
      module

lemma Ward.bond_estimate (hb : 0 < β) (t : ℝ) (x : X l) :
    |bond l β t x - (1/2 + 2*(polar l β t)^2)|^2 ≤
      8 * (cov β t (0 : X l) x)^2 + 2 * (transv β t x)^2 +
      (if x = 0 then (1:ℝ) else 0) := by
  rw [sq_abs]
  by_cases hx : x = 0
  · subst x
    have h : Patch.trans 0 (0 : X l) = 1 := by
      ext u v
      rw [Patch.trans,Equiv.swap_self,FSM.T, Matrix.one_apply]
      simp [eq_comm]
    rw [bond,h,mean_one l hb,ite_eq_left rfl]
    have hm : |polar l β t| ≤ 1/2 := Disc.magnet l hb t
    have h1 : (polar l β t)^2 ≤ (1/2:ℝ)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2
    have h2 : (1-(1/2+2*(polar l β t)^2))^2 ≤ (1:ℝ)^2 := by
      apply pow_le_pow_left₀ <;> nlinarith [sq_nonneg (polar l β t)]
    nlinarith [sq_nonneg (cov β t (0 : X l) 0),sq_nonneg (transv β t (0 : X l))]
  rw [ite_eq_right hx,add_zero]
  have he : bond l β t x - (1/2 + 2*(polar l β t)^2) =
      2 * cov β t (0 : X l) x + transv β t x := by
    rw [bond,swap_sum hx,cov_mean hb,transv]
    simp only [mean_add,mean_smul,mean_one l hb]
    ring
  rw [he]
  nlinarith only [sq_nonneg (2 * cov β t (0 : X l) x - transv β t x)]

/-- The longitudinal square sum uses two independent diagonal samples.
The transverse part is nonnegative and obeys the spin raising identity. -/
theorem positive_tail (hb : 0 < β) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, Even (l+3) →
    (∑ x : X l, |Axis.mean l β t (Patch.trans 0 x) -
      (1/2 + 2 * (Axis.mean l β t (spinZ (0 : X l)))^2)|^2) ≤ C := by
  refine ⟨8 * (1152/t) + 2 * (thermalCap t)^2 + 1, by positivity, ?_⟩
  intro l hl
  apply (sum_le_sum (s := univ) (fun x _ => bond_estimate (l := l) hb t x)).trans
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have he : (∑ x : X l, if x = 0 then (1:ℝ) else 0) = 1 := by simp
  rw [he]
  linarith only [cov_row l hl hb ht, transv_square l hb ht]

end FTOD.Root
