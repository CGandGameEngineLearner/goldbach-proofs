import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelSeries
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelJoint

noncomputable section
namespace FTOD.HC
open Finset Equiv
open scoped Classical

variable {l n : ℕ}

def moveEdge (x : X l) : E l ≃ E l := (Equiv.addRight x).prodCongr (Equiv.refl (Fin 3))

lemma move_tau (x : X l) (e : E l) :
    tau l (moveEdge x e) = Equiv.addRight x * tau l e * (Equiv.addRight x)⁻¹ := by
  have ht : FSM.tip (moveEdge x e) = Equiv.addRight x (FSM.tip e) := by
    funext i
    simp only [FSM.tip,moveEdge,prodCongr_apply,Prod.map,Equiv.coe_addRight,refl_apply,Pi.add_apply]
    ring
  rw [tau,FSM.tau,FSM.tau,ht,show (moveEdge x e).1 = Equiv.addRight x e.1 from rfl,
    Equiv.swap_apply_apply]

lemma move_miss (x : X l) (e : Fin n → E l) :
    miss x (univ.image (fun i => moveEdge x (e i))) = miss 0 (univ.image e) := by
  have h : (x,(0:Fin 3)) = moveEdge x (0,0) := by
    simp [moveEdge]
  simp only [miss,mem_image,mem_univ,true_and,h,(moveEdge x).injective.eq_iff]

lemma move_word (x : X l) {j : ℕ} (e : Fin n → E l) (f : Fin j → E l) (h : ℝ) :
    weight h ((FSM.net (tau l) (fun i => moveEdge x (e i))).trans
      (FSM.net (tau l) (fun i => moveEdge x (f i)))) =
      weight h ((FSM.net (tau l) e).trans (FSM.net (tau l) f)) := by
  rw [FSM.net_conj _ _ (moveEdge x) (move_tau x),FSM.net_conj _ _ (moveEdge x) (move_tau x)]
  let a := FSM.net (tau l) e
  let b := FSM.net (tau l) f
  let r := Equiv.addRight x
  change weight h ((r*b*r⁻¹) * (r*a*r⁻¹)) = weight h (b*a)
  rw [show (r*b*r⁻¹) * (r*a*r⁻¹) = r.permCongr (b*a) by
    change _ = r*(b*a)*r⁻¹
    group,weight_permCongr]

theorem slab_shift (l : ℕ) (β h : ℝ) (x : X l) : slab l β h (miss x) = slab l β h (miss 0) := by
  unfold slab
  symm
  refine tsum_congr fun k => ?_
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin k.1 => moveEdge x) _ _ fun e => ?_
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin k.2 => moveEdge x) _ _ fun f => ?_
  exact (congrArg₂ (· * ·) (move_word x e f h) (move_miss x e)).symm

end FTOD.HC
