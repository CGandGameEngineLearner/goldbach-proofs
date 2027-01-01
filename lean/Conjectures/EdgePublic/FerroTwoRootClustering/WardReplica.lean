import Conjectures.EdgePublic.FerroTwoRootClustering.WardGroup

noncomputable section
namespace FTOD.Root.Ward
open Finset Equiv Matrix NormedSpace Press Axis
open scoped Classical

lemma exchange {U A : Type} [Fintype U] [Fintype A] (f : U → U → A → A → ℝ) :
    (∑ u, ∑ v, ∑ x, ∑ y, f u v x y) = ∑ x, ∑ y, ∑ u, ∑ v, f u v x y := by
  have h (u : U) : (∑ v, ∑ x, ∑ y, f u v x y) = ∑ x, ∑ y, ∑ v, f u v x y := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma replica {U A : Type} [Fintype U] [Fintype A] (w : U → ℝ) (f : U → A → ℝ) :
    (∑ u, w u * ∑ v, w v * (∑ x, f u x * f v x)^2) =
      ∑ x, ∑ y, (∑ u, w u * (f u x * f u y))^2 := by
  simp only [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [exchange]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun v _ => ?_
  ring

variable {l : ℕ} {β t : ℝ}

def cov (β t : ℝ) (x y : X l) :=
  ∑ u, diagLaw l β t u * (center (polar l β t) u x * center (polar l β t) u y)

theorem cov_total (l : ℕ) (hl : Even (l+3)) (hb : 0 < β) (ht : 0 < t) :
    (∑ x : X l, ∑ y : X l, (cov β t x y)^2) ≤ (1152/t) * Fintype.card (X l) := by
  unfold cov
  rw [← replica (diagLaw l β t) (center (polar l β t))]
  let U := (1152/t) * Fintype.card (X l)
  calc
    _ ≤ ∑ u, diagLaw l β t u * U := by
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Disc.mass_nonneg hb t u)
      refine line_var l hl hb ht _ ?_
      intro x
      apply (abs_sub _ _).trans
      rw [Disc.abs_spin]
      have hm := Disc.magnet l hb t
      unfold polar
      linarith
    _ = _ := by rw [← sum_mul, Disc.mass_one l hb t, one_mul]

lemma two_Z (β t : ℝ) (x y : X l) :
    mean l β t (spinZ x * spinZ y) =
      ∑ u, diagLaw l β t u * (spinValue (u x) * spinValue (u y)) := by
  rw [mean,Matrix.mul_assoc]
  simp only [trace,diag_apply,spinZ_mul,diagLaw,sum_div]
  exact sum_congr rfl fun _ _ => by ring

lemma cov_mean (hb : 0 < β) (t : ℝ) (x y : X l) :
    cov β t x y = mean l β t (spinZ x * spinZ y) - (polar l β t)^2 := by
  let m := polar l β t
  have he (u : Col l) :
      diagLaw l β t u * (center m u x * center m u y) =
      diagLaw l β t u * (spinValue (u x) * spinValue (u y)) -
        (diagLaw l β t u * spinValue (u x)) * m -
        (diagLaw l β t u * spinValue (u y)) * m +
        diagLaw l β t u * m^2 := by unfold center; ring
  change (∑ u, diagLaw l β t u * (center m u x * center m u y)) = _
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,Disc.mass_one l hb,
    Disc.mean_site,two_Z]
  unfold m polar
  ring

lemma cov_shift (hb : 0 < β) (t : ℝ) (x y : X l) :
    cov β t x (y+x) = cov β t (0 : X l) y := by
  rw [cov_mean hb, cov_mean hb]
  have h := mean_conj β t x ((spinZ_covariant (Equiv.addRight x) (0 : X l)).mul_right
    (spinZ_covariant (Equiv.addRight x) y))
  simp only [Equiv.coe_addRight,zero_add] at h
  rw [h]

theorem cov_row (l : ℕ) (hl : Even (l+3)) (hb : 0 < β) (ht : 0 < t) :
    (∑ y : X l, (cov β t (0 : X l) y)^2) ≤ 1152/t := by
  have he (x : X l) :
      (∑ y : X l, (cov β t x y)^2) = ∑ y : X l, (cov β t (0 : X l) y)^2 := by
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    exact sum_congr rfl fun y _ => by rw [Equiv.coe_addRight,cov_shift hb]
  have h := cov_total l hl hb ht
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at h
  rw [mul_comm (1152/t)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end FTOD.Root.Ward
