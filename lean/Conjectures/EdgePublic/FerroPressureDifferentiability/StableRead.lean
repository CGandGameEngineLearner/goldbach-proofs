import Conjectures.EdgePublic.FerroPressureDifferentiability.StableField

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

variable {l : ℕ} {J : Type} [Fintype J] {β t α m : ℝ}

theorem fullGate_ne (e : Pairs l J) (hb : 0 < β) (ha : 0 < α)
    (ha' : α ≤ 1/1000) (hm : |m| ≤ 1/2) (ι : J → Option Bool) (z : ℂ)
    (hz : ‖z‖ ≤ 1/1000) (w : J → ℂ) (hw : ∀ j, 0 < t + (w j).re) :
    fullGate e β t α m ι z w ≠ 0 := by
  rw [fullGate_eq]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
    (product_ne e (heat_stable l hb) ha ha' hm ι ?_ hz)
  intro j
  rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re, Complex.add_re,
    Complex.ofReal_re]
  exact neg_neg_of_pos (hw j)

lemma reading_eq (e : Pairs l J) (β t α m : ℝ) (ι : J → Option Bool) (z : ℂ) :
    reading e β t α m ι z =
      fullGate e β t α m ι z (fun _ => ((-t * α : ℝ):ℂ)) / (part l β t : ℂ) := by
  simp only [reading,fullGate,Complex.ofReal_exp,Complex.ofReal_mul]
  rfl

theorem read_ne (e : Pairs l J) (hb : 0 < β) (ht : 0 < t) (ha : 0 < α)
    (ha' : α ≤ 1/1000) (hm : |m| ≤ 1/2) (ι : J → Option Bool) (z : ℂ)
    (hz : ‖z‖ ≤ 1/1000) : reading e β t α m ι z ≠ 0 := by
  rw [reading_eq]
  refine div_ne_zero (fullGate_ne e hb ha ha' hm ι z hz _ ?_)
    (Complex.ofReal_ne_zero.mpr (part_pos l hb t).ne')
  intro j
  rw [Complex.ofReal_re]
  nlinarith [mul_pos ht (show 0 < 1-α by linarith)]

def projection (e : Pairs l J) (m : ℝ) (c : J → ℝ) (u : Col l) :=
  ∑ j, c j * edgeSum e m u j

def generating (e : Pairs l J) (β t m : ℝ) (c : J → ℝ) (z : ℂ) :=
  ∑ u : Col l, (diagLaw l β t u : ℂ) * Complex.exp (z * projection e m c u)

lemma open_tag (m : ℝ) (u v : Bool → Bool) :
    gate (1/1000) m none 0 u v = if u = v then 1 else 0 := by simp [gate,pulse]

omit [Fintype J] in
lemma tag_eq (e : Pairs l J) (u v : Col l) :
    u = v ↔ ∀ j, pair e u j = pair e v j := by
  refine ⟨fun h _ => by rw [h], fun h => ?_⟩
  funext i
  obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
  exact congrFun (h j) b

lemma diag_gate (e : Pairs l J) (m : ℝ) (c : J → ℝ) (z : ℂ) (u v : Col l) :
    (∏ j, gate (1/1000) m none 0 (pair e u j) (pair e v j) *
      Complex.exp (z * c j * (edgeSum e m u j:ℂ))) =
      if u = v then Complex.exp (z * projection e m c u) else 0 := by
  by_cases h : u = v
  · subst v
    simp only [open_tag, ite_true, one_mul, projection, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, Complex.exp_sum, mul_assoc]
  rw [ite_eq_right h]
  obtain ⟨j,hj⟩ := not_forall.mp (mt (tag_eq e u v).mpr h)
  exact prod_eq_zero (mem_univ j) (by rw [open_tag, ite_eq_right hj, zero_mul])

lemma generating_eq (e : Pairs l J) (β t m : ℝ) (c : J → ℝ) (z : ℂ) :
    generating e β t m c z =
      fullGate e β t (1/1000) m (fun _ => none) 0 (fun j => z * c j) / (part l β t:ℂ) := by
  simp only [generating,fullGate,diag_gate,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,
    Finset.sum_div,diagLaw,Complex.ofReal_div,div_mul_eq_mul_div]

theorem generating_ne (e : Pairs l J) (hb : 0 < β) (ht : 0 < t) (hm : |m| ≤ 1/2)
    (c : J → ℝ) (hc : ∀ j, |c j| ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ t/2) :
    generating e β t m c z ≠ 0 := by
  rw [generating_eq]
  refine div_ne_zero (fullGate_ne e hb (by norm_num) le_rfl hm _ 0 (by norm_num) _ ?_)
    (Complex.ofReal_ne_zero.mpr (part_pos l hb t).ne')
  intro j
  have h : ‖z * c j‖ ≤ t/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc j)).trans hz
  have he := (abs_le.mp ((Complex.abs_re_le_norm (z * c j)).trans h)).1
  linarith

end FTOD.Press.Disc
