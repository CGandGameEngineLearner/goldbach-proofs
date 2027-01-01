import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerDelete

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {B G : Finset (X l)} {q N : ℕ} {C : ℝ}
variable (P : Expansion B G q C N)

theorem moment_empty (t : ℝ) (R : Finset (Patch.Bonds l)) (F : Perm (X l) → ℝ) :
    moment P t R ∅ F = FSM.totf (fun e : ↥R => tau l e.val) t F := by
  unfold moment
  exact evolve_read _ _ Subtype.val (fun f => Finset.sum_subtype _ (fun _ => Iff.rfl) f)
    _ _ _ _ (fun x y => x.1 = y)
    (by intro x y h; simp only [obs, factor, prod_empty, mul_one, h])
    (by intro i x y h; rw [← h]; rfl) _ rfl

theorem moment_total (t : ℝ) (F : Perm (X l) → ℝ) :
    moment P t univ ∅ F = FSM.totf (tau l) t F := by
  unfold moment
  exact evolve_read _ _ id (fun _ => rfl) _ _ _ _ (fun x y => x.1 = y)
    (by intro x y h; simp only [obs, factor, prod_empty, mul_one, h])
    (by intro i x y h; rw [← h]; rfl) _ rfl

theorem moment_single {t : ℝ} (ht : 0 < t) (β a : ℝ) (k : ℕ) (j : ↥G) :
    moment P t univ {j} (entryWeight l β t a k) = singleTerm P β t a k j := by
  have he : free B G {j} = univ \ Patch.touch (Axis.slide B j.val) := by
    simp [free]
  change moment P t univ (insert j ∅) _ = _
  rw [moment_step P ht _ (notMem_empty _) (subset_univ _), ← he, moment_empty]
  rfl

theorem entry_nonneg {β t : ℝ} (hb : t ≤ β/2) (a : ℝ) (k : ℕ) (x : Perm (X l)) :
    0 ≤ entryWeight l β t a k x := by
  exact sum_nonneg fun _ _ =>
    mul_nonneg (FSM.ww_nonneg _ (sub_nonneg.mpr hb) _) (marked_nonneg _ _ _ _)

theorem entry_mono {β t a : ℝ} (hb : t ≤ β/2) (ha : 0 ≤ a)
    (k : ℕ) (x : Perm (X l)) : entryWeight l β t a k x ≤ entryWeight l β t 0 k x := by
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (FSM.ww_nonneg _ (sub_nonneg.mpr hb) _)
  unfold marked
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (weight_pos _ _).le
  exact mul_le_mul_of_nonneg_right (neg_le_neg ha) (sum_nonneg fun _ _ => by split <;> norm_num)

theorem moment_base (β t a : ℝ) (k : ℕ) :
    moment P t univ ∅ (entryWeight l β t a k) = base l β a k := by
  rw [moment_total P, base, total, FSM.tot_eq, FSM.tot_eq]
  have h := Clock.sum_add (tau l) (β/2-t) t (marked univ (-a) k)
  rw [sub_add_cancel] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact sum_congr rfl fun _ _ => mul_comm _ _

end FTOD.EndWindow.Last
