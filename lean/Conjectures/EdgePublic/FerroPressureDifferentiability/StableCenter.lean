import Conjectures.EdgePublic.FerroPressureDifferentiability.StableRead

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

variable {l : ℕ} {J : Type} [Fintype J] {β t m : ℝ}

lemma mass_nonneg (hb : 0 < β) (t : ℝ) (u : Col l) :
    0 ≤ diagLaw l β t u :=
  div_nonneg (Axis.tilted_pos l β t).diag_nonneg (part_pos l hb t).le

lemma mass_one (l : ℕ) (hb : 0 < β) (t : ℝ) :
    (∑ u, diagLaw l β t u) = 1 := by
  simp only [diagLaw, ← sum_div]
  change trace (Axis.tilted l β t) / part l β t = 1
  rw [Axis.tilted_trace,div_self (part_pos _ hb _).ne']

lemma site_shift (x : X l) :
    SemiconjBy (FSM.T (Equiv.addRight x)) (spinZ (0 : X l)) (spinZ x) := by
  unfold SemiconjBy spinZ
  ext a b
  rw [diagonal_mul, mul_diagonal]
  unfold FSM.T
  split
  · subst b
    simp
  · simp

lemma mean_site (l : ℕ) (β t : ℝ) (x : X l) :
    (∑ u, diagLaw l β t u * spinValue (u x)) =
      Axis.mean l β t (spinZ (0 : X l)) := by
  rw [← Axis.mean_conj β t x (site_shift x)]
  simp only [diagLaw, Axis.mean, spinZ, trace, diag_apply, diagonal_mul, sum_div]
  exact sum_congr rfl fun u _ => by ring

lemma abs_spin (b : Bool) : |spinValue b| = 1/2 := by cases b <;> norm_num [spinValue]

lemma magnet (l : ℕ) (hb : 0 < β) (t : ℝ) :
    |Axis.mean l β t (spinZ (0 : X l))| ≤ 1/2 := by
  rw [← mean_site l β t 0]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,abs_spin,abs_of_nonneg (mass_nonneg hb _ _),← sum_mul,mass_one l hb]
  simp

lemma sum_centered (l : ℕ) (hb : 0 < β) (t : ℝ) (x : X l) :
    (∑ u, diagLaw l β t u * (spinValue (u x) - Axis.mean l β t (spinZ (0 : X l)))) = 0 := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass_one l hb,mean_site,one_mul,sub_self]

lemma sum_projection (e : Pairs l J) (hb : 0 < β) (t : ℝ) (c : J → ℝ) :
    (∑ u, diagLaw l β t u * projection e (Axis.mean l β t (spinZ (0 : X l))) c u) = 0 := by
  unfold projection
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp only [mul_left_comm (diagLaw l β t _) (c j), ← Finset.mul_sum]
  simp only [edgeSum,face,mul_add,sum_add_distrib,sum_centered l hb,add_zero,mul_zero]

lemma projection_abs (e : Pairs l J) (hm : |m| ≤ 1/2)
    (c : J → ℝ) (hc : ∀ j, |c j| ≤ 1) (u : Col l) :
    |projection e m c u| ≤ 2 * Fintype.card J := by
  have h (j : J) (b : Bool) : |face e m b u j| ≤ 1 := by
    apply (abs_sub _ _).trans
    rw [abs_spin]
    linarith
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ _j : J, (2:ℝ)) (sum_le_sum fun j _ => ?_) ?_)
  · rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hc j)).trans ?_
    exact (abs_add_le _ _).trans ((add_le_add (h j false) (h j true)).trans (by norm_num))
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end FTOD.Press.Disc
