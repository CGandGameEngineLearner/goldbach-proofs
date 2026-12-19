import Conjectures.Goldbach.PoleLong.RadialCover
import Conjectures.Goldbach.PoleLong.Certificate

/-! Failure of the deletion criterion forces a common polynomial peak at
two points in the same class. Their two exceptional counts multiply. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial Partial
open scoped Classical

def fibre (n p : ℕ) := cls (central n) (tag p)
def cap (n : ℕ) := 12 * (8 * (2*deg n+1))

theorem mem_fibre {n p : ℕ} (hp : p ∈ central n) : p ∈ fibre n p :=
  mem_filter.mpr ⟨hp,rfl⟩

theorem polynomial_row {D : ℕ} (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    ∃ g : ℝ[X], g.natDegree ≤ D ∧ ∀ i, eval (value i) g = L (row D i) := by
  let g : ℝ[X] := ∑ j : Fin (D+1), C (L (Pi.single j 1)) * X ^ j.val
  refine ⟨g,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.isLt)
  intro i
  have he : row D i = ∑ j : Fin (D+1), value i ^ j.val • (Pi.single j 1 : Fin (D+1) → ℝ) := by
    ext k
    simp [row,Pi.single_apply]
  rw [he,map_sum]
  simp only [g,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem peak {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) (hd : ¬canDrop n p) :
    ∃ g : ℝ[X], g.natDegree ≤ deg n ∧ ∃ q ∈ fibre n p,
      (∑ i ∈ fibre n p, (eval (value i) g)^2) <
        (cap n:ℝ) * |eval (value p) g| * |eval (value q) g| := by
  unfold canDrop light at hd
  push Not at hd
  obtain ⟨L,q,hq,hl⟩ := hd
  obtain ⟨g,hg,he⟩ := polynomial_row L
  refine ⟨g,hg,q,hq,?_⟩
  simp only [he]
  let f i := L (row (deg n) i)
  have hlog := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (mem_filter.mp hp).2.one_lt)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ Real.log p / 2 by positivity)
  calc
    _ ≤ sqMass (fibre n p) f := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (log_ratio hn hp (mem_filter.mp hi).1) (sq_nonneg _)
    _ < 6 * (↑(8 * (2*deg n+1) : ℕ) : ℝ) * |Real.log p * f p| * |f q| := hl
    _ = _ := by
      rw [abs_mul,abs_of_pos hlog]
      unfold cap f
      push_cast
      ring

theorem product_estimate {K E u w A B : ℝ} (he : 0 ≤ E)
    (h : E < K*|u| * |w|) (hb : 0 ≤ B)
    (hu : A*u^2 ≤ 9*E) (hw : B*w^2 ≤ 9*E) :
    A*B < (9*K)^2 := by
  have hpos : 0 < K*|u| * |w| := he.trans_lt h
  have hp : 0 < u^2*w^2 := by
    have hu' : u ≠ 0 := by rintro rfl; simp at hpos
    have hw' : w ≠ 0 := by rintro rfl; simp at hpos
    positivity
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = A*u^2*(B*w^2) := by ring
    _ ≤ (9*E)^2 := by
      rw [sq (9*E)]
      exact mul_le_mul hu hw (by positivity) (by positivity)
    _ < (9*(K*|u| * |w|))^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    _ = _ := by simp only [mul_pow,sq_abs]; ring

theorem peak_product {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n) (hd : ¬canDrop n p) :
    ∃ g : ℝ[X], g.natDegree ≤ deg n ∧ ∃ q ∈ fibre n p,
      (large value (value p) g (fibre n p)).card *
      (large value (value q) g (fibre n p)).card < (9*cap n)^2 := by
  obtain ⟨g,hg,q,hq,h⟩ := peak hn hp hd
  refine ⟨g,hg,q,hq,?_⟩
  have hprod := product_estimate (E := ∑ i ∈ fibre n p, (eval (value i) g)^2)
    (sum_nonneg fun _ _ => sq_nonneg _) h (Nat.cast_nonneg _)
    (large_energy value (value p) g (fibre n p)) (large_energy value (value q) g (fibre n p))
  exact_mod_cast hprod

end HeckeShadow.Radial
