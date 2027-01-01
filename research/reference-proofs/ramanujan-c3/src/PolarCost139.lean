import PolarGap139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

def cost (x : L) : ℝ := energy (ρ x) + energy (dualRep ρ x)

theorem gap_zero {u p : L} (h : PolarStep ρ u p) (x : L)
    (hz : energy (ρ x - ρ x * ρ p * ρ p) = 0) :
    energy (ρ u) = energy (ρ 1) := by
  have e : ρ x = ρ x * ρ p * ρ p := sub_eq_zero.mp
    (by_contra fun hn => (energy_pos _ hn).ne' hz)
  have eq : ρ p ^ 2 = 1 := by
    have he := congrArg (fun y => ρ x⁻¹ * y) e
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul] at he
    exact (pow_two _).trans he.symm
  unfold energy
  rw [h.2,show 4 = 2*2 by rfl,pow_mul,eq,one_pow,map_one,conjTranspose_one,Matrix.one_mul]

theorem polar_midpoint (h : ∀ u, ∃ p, PolarStep ρ u p) :
    StrictMidpoint (cost ρ) (cost ρ 1) := by
  intro u hu
  obtain ⟨p,hp⟩ := h u
  have hd := polar_dual ρ hp
  refine ⟨p,fun x => ?_⟩
  unfold cost at *
  have a := gap_eq ρ hp x
  have b := gap_eq _ hd x
  have ha := energy_nonneg (ρ x - ρ x * ρ p * ρ p)
  have hb := energy_nonneg (dualRep ρ x - dualRep ρ x * dualRep ρ p * dualRep ρ p)
  by_contra! ht
  have e := gap_zero ρ hp x (by linarith only [a,b,ha,hb,ht])
  have f := gap_zero _ hd x (by linarith only [a,b,ha,hb,ht])
  exact hu.ne (congrArg₂ (· + ·) e f).symm

#print axioms polar_midpoint
