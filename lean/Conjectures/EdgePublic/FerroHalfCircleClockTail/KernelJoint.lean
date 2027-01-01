import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelDye
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelMass

noncomputable section
namespace FTOD.HC
open Finset Equiv Press
open scoped Classical

variable {l D : ℕ}

def localKernel (β : ℝ) (u : Spins l D) (i : T D) (w : W l) :=
  ker l (time β D i) w * (if u (i+1) = u i ∘ w.1 then 1 else 0)

lemma local_prod (β : ℝ) (p : Path l D) (u : Spins l D) :
    (∏ i, localKernel β u i (p i)) = if valid p u then law β p else 0 := by
  by_cases hv : valid p u
  · rw [ite_eq_left hv]
    unfold valid at hv
    simp only [localKernel,hv,ite_true,mul_one,law]
  · rw [ite_eq_right hv]
    obtain ⟨i,hi⟩ := not_forall.mp hv
    exact prod_eq_zero (mem_univ i) (by rw [localKernel,ite_eq_right hi,mul_zero])

lemma kernel_joint (β h d : ℝ) (u : Spins l D)
    (hd : ∀ p, valid p u → d = h * spinSum (u 0)) :
    ∑ p : Path l D, joint β h p u =
      Real.exp d * ∏ i, Clock.free l (time β D i) (u i) (u (i+1)) := by
  have he (i : T D) : Clock.free l (time β D i) (u i) (u (i+1)) =
      ∑ w, localKernel β u i w := (ker_read _ _ _).symm
  simp_rw [he]
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [local_prod,joint,dye]
  by_cases hv : valid p u
  · rw [ite_eq_left hv,ite_eq_left hv,hd p hv,mul_comm]
  rw [ite_eq_right hv,ite_eq_right hv,mul_zero,mul_zero]

theorem sum_joint (β h : ℝ) (u : Spins l D) :
    ∑ p : Path l D, joint β h p u =
      Real.exp (h * spinSum (u 0)) * ∏ i, Clock.free l (time β D i) (u i) (u (i+1)) :=
  kernel_joint β h _ u (fun _ _ => rfl)

theorem sum_joint_avg (β h : ℝ) (u : Spins l D) :
    ∑ p : Path l D, joint β h p u =
      Real.exp (h / ((D:ℝ)+1) * ∑ i, spinSum (u i)) *
        ∏ i, Clock.free l (time β D i) (u i) (u (i+1)) := by
  refine kernel_joint _ _ _ _ fun p hp => ?_
  simp only [hp.spin,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

end FTOD.HC
