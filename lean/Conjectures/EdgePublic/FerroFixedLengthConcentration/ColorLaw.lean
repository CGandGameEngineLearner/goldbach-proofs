import Conjectures.EdgePublic.FerroFixedLengthConcentration.Base

noncomputable section
namespace FTOD.FLC
open Finset FixedClock Equiv
open scoped Classical Topology

variable {l D : ℕ} {β t : ℝ}

theorem sum_law (β : ℝ) (g : Perm (X l) → ℝ) :
    ∑ p : FixedClock.Path l D, law β p * g (net p) = total l β g := by
  have he : ((↑(D+1) : ℝ)*dt β D) = β/2 := by
    unfold dt
    push_cast
    field_simp
  have h := aggregate_law (fun w : W l => g w.1) (dt β D) (D+1)
  rw [he,ker_perm l _ g] at h
  refine h.trans ?_
  rw [total,FSM.tot_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_joint (β t : ℝ) (u : Spins l D) :
    ∑ p, joint β t p u =
      Real.exp (t / ((D:ℝ)+1) * ∑ i, spinSum (u i)) *
        ∏ i, Clock.free l (dt β D) (u i) (u (i+1)) := by
  let F (i : T D) (w : W l) := ker l (dt β D) w * (if u (i+1) = u i ∘ w.1 then 1 else 0)
  have he (i : T D) : Clock.free l (dt β D) (u i) (u (i+1)) = ∑ w, F i w :=
    (ker_read _ _ _).symm
  simp_rw [he]
  rw [Fintype.prod_sum,Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [joint,dye]
  by_cases hv : valid p u
  · rw [ite_eq_left hv]
    have hs : t / ((D:ℝ)+1) * ∑ i, spinSum (u i) = t*spinSum (u 0) := by
      simp only [hv.spin,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    unfold valid at hv
    simp only [F,hv,ite_true,one_mul,law,hs,mul_comm]
  rw [ite_eq_right hv,mul_zero]
  obtain ⟨i,hi⟩ := not_forall.mp hv
  rw [prod_eq_zero (mem_univ i) (by dsimp only [F];rw [ite_eq_right hi,mul_zero]),mul_zero]

end FTOD.FLC
