import NeutralTarget139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


def energy (X : (Matrix (Fin d) (Fin d) ℂ)) : ℝ := (trace (X * Xᴴ)).re

theorem energy_sum (X : (Matrix (Fin d) (Fin d) ℂ)) : energy X = ∑ i, ∑ j, ‖X i j‖^2 := by
  simp [energy,Matrix.trace,Matrix.mul_apply,Complex.re_sum,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem energy_nonneg (X : (Matrix (Fin d) (Fin d) ℂ)) : 0 ≤ energy X := by
  rw [energy_sum]
  positivity

theorem energy_entry (X : (Matrix (Fin d) (Fin d) ℂ)) (i j : Fin d) : ‖X i j‖^2 ≤ energy X := by
  rw [energy_sum]
  exact (Finset.single_le_sum (f := fun k => ‖X i k‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ j, ‖X k j‖^2) (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem energy_pos (X : (Matrix (Fin d) (Fin d) ℂ)) (h : X ≠ 0) : 0 < energy X := by
  by_contra! he
  apply h
  ext i j
  apply norm_eq_zero.mp
  exact le_antisymm (by nlinarith [(energy_entry X i j).trans he]) (norm_nonneg _)

theorem energy_cont (d : ℕ) : Continuous (energy (d := d)) := by
  simp_rw [funext energy_sum]
  fun_prop

#print axioms energy_pos
#print axioms energy_cont
