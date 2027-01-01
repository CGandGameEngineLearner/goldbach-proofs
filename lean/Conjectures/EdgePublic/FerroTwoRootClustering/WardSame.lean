import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Root.Ward
open Finset Equiv Matrix NormedSpace Press Axis
open scoped Classical

variable {l : ℕ}

lemma pair_casimir {x : X l} (hx : x ≠ 0) :
    spinK {0,x} = (1 : SpinOp (X l)) + Patch.trans 0 x := by
  rw [spinK_sum]
  simp only [sum_pair hx.symm,spinPair_self,spinPair_ne hx,spinPair_ne hx.symm,
    Equiv.swap_comm x 0, Patch.trans]
  module

lemma color_cross (σ : Perm (X l)) (x : X l) :
    (∑ u ∈ ShortCycle.colors σ, spinValue (u 0) * spinValue (u x)) =
      weight 0 σ / 4 * (if ∃ j : ℕ, (σ^j) 0 = x then (1:ℝ) else 0) := by
  by_cases hh : ∃ j : ℕ, (σ^j) 0 = x
  · obtain ⟨j,hj⟩ := hh
    have hw : FSM.orb σ 0 = FSM.orb σ x :=
      (FSM.orbEq _ _ _).mpr ⟨j,by rwa [Perm.coe_pow] at hj⟩
    rw [ite_eq_left (show ∃ j : ℕ, (σ^j) 0 = x from ⟨j,hj⟩),mul_one,← ShortCycle.colors_card]
    calc
      _ = ∑ _ ∈ ShortCycle.colors σ, (1:ℝ)/4 := by
        refine sum_congr rfl fun u hu => ?_
        rw [SwapField.agree σ (mem_filter.mp hu).2 hw, spinValue_sq]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have hd : FSM.orb σ x ≠ FSM.orb σ 0 := by
    intro h
    obtain ⟨j,hj⟩ := (FSM.orbEq _ _ _).mp h.symm
    exact hh ⟨j,by rw [Perm.coe_pow]; exact hj⟩
  let k := max (Function.minimalPeriod σ 0) (Function.minimalPeriod σ x)
  have hn (y : X l) (hy : Function.minimalPeriod σ y ≤ k) : ¬ Alive σ y k := by
    intro h
    apply h _ (per_pos σ y) hy
    rw [Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod _ _
  have h₀ := hn 0 (le_max_left _ _)
  have hx := hn x (le_max_right _ _)
  rw [ite_eq_right hh,mul_zero]
  simpa only [ShortCycle.sign,ite_eq_right h₀,ite_eq_right hx] using ShortCycle.off_diag σ k hd

lemma trace_pair (σ : Perm (X l)) {x : X l} (hx : x ≠ 0) :
    trace (spinK {0,x} * FSM.T σ) =
      weight 0 σ * (3/2 + (3/2)*(if ∃ j : ℕ, (σ^j) 0 = x then (1:ℝ) else 0)) := by
  have he (u : X l → Bool) :
      (∑ i ∈ ({0,x} : Finset (X l)), spinValue (u i))^2 =
        (1:ℝ)/2 + 2 * (spinValue (u 0)*spinValue (u x)) := by
    rw [sum_pair hx.symm,add_sq,sq,sq,spinValue_sq,spinValue_sq]
    ring
  rw [trace_spinK_perm, ← sum_filter]
  change 3 * (∑ u ∈ ShortCycle.colors σ, _) = _
  simp only [he,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,
    ShortCycle.colors_card,color_cross]
  ring

end FTOD.Root.Ward

namespace FTOD.Root
open Matrix Finset Ward
open scoped Classical

theorem bond_same (l : ℕ) {β : ℝ} (hb : 0 < β) (x : X l) (hx : x ≠ 0) :
    bond l β 0 x =
      1/2 + (3/2)* av l β (fun σ => if ∃ j : ℕ, (σ^j) 0 = x then 1 else 0) := by
  let f := fun σ : Equiv.Perm (X l) => if ∃ j : ℕ, (σ^j) 0 = x then (1:ℝ) else 0
  have he : Axis.mean l β 0 (spinK {0,x}) =
      av l β (fun σ => 3/2 + (3/2)*f σ) := by
    rw [Axis.mean,Axis.tilted_zero,spinH,FSM.trace_exp,av,total,FSM.tot_eq]
    exact congrArg (fun z : ℝ => z / part l β 0)
      (sum_congr rfl fun σ _ => by rw [trace_pair σ hx])
  rw [pair_casimir hx,Axis.mean_add,Axis.mean_one l hb,av_eq] at he
  simp only [mul_add,sum_add_distrib,← sum_mul,mass_sum l hb,one_mul,
    mul_left_comm (mass l β _) (3/2:ℝ),← Finset.mul_sum] at he
  change bond l β 0 x = 1/2 + 3/2 * av l β f
  rw [bond,av_eq]
  linarith only [he]

end FTOD.Root
