import Conjectures.ArxivProblems.JudiciousUniform.Advance

/-!
A single condition contributes a nonnegative factor. The increase after
revealing x is controlled by the decrease of its expected waiting time.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {w q t : ℝ}

def arm (w q : ℝ) := if w = 0 then 1 else w*(1-q)/(w*(1-q)+q)
def extra (q t : ℝ) := (q-t)/(1-q)
def ratio (w q t : ℝ) := 1 + extra q t / w

lemma arm_nn (hw : 0 ≤ w) (hq : 0 ≤ q) (uq : q ≤ 1) : 0 ≤ arm w q := by
  unfold arm
  split
  · norm_num
  have p := sub_nonneg.mpr uq
  positivity

lemma arm_start (w : ℝ) : arm w 0 = 1 := by
  by_cases e : w = 0
  · simp [arm,e]
  simp [arm,e]

lemma extra_nn (h : t ≤ q) (uq : q ≤ 1) : 0 ≤ extra q t :=
  div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr uq)

lemma ratio_nn (hw : 0 ≤ w) (h : t ≤ q) (uq : q ≤ 1) : 0 ≤ ratio w q t := by
  exact add_nonneg zero_le_one (div_nonneg (extra_nn h uq) hw)

lemma pay (h : t ≤ q) (uq : q ≤ 1) : w * ratio w q t ≤ w + extra q t := by
  by_cases e : w = 0
  · simpa [e] using extra_nn h uq
  rw [ratio,mul_add,mul_one,mul_div_cancel₀ _ e]

lemma arm_le (hw : 0 ≤ w) (uw : w ≤ 1) (ht : 0 ≤ t) (h : t ≤ q) (uq : q ≤ 1)
    (same : q = 1 → t = 1) : arm w t ≤ arm w q * ratio w q t := by
  rcases hw.eq_or_lt with e|hw
  · simp [←e,arm,ratio]
  rcases uq.eq_or_lt with e|uq
  · simp [same e,e,arm,hw.ne']
  have hp : 0 < 1-q := sub_pos.mpr uq
  have ht' : 0 < 1-t := sub_pos.mpr (h.trans_lt uq)
  have aq : 0 < w*(1-q)+q := add_pos_of_pos_of_nonneg (by positivity) (ht.trans h)
  have at' : 0 < w*(1-t)+t := by positivity
  have p : w ≤ w*(1-t)+t := by nlinarith
  have e : arm w t = arm w q * (1 + extra q t / (w*(1-t)+t)) := by
    simp only [arm,ite_eq_right hw.ne',extra]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_left (extra_nn h uq.le) hw p) _)
    (arm_nn hw.le (ht.trans h) uq.le)

end UniformPartition

