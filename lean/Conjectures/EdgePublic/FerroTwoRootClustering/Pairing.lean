import Conjectures.EdgePublic.FerroTwoRootClustering.GridLift

noncomputable section
namespace FTOD.Two
open Finset Filter Press Axis Root
open scoped Classical Topology

variable {l r : ℕ}

def Joins (x : Z) (r : ℕ) {J : Type} (e : Pairs r J) : Prop :=
  ∀ j, e (j,true) = e (j,false) + md r x

lemma matching_exists {x : Z} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ 2 ∣ n ∧ ∀ r : ℕ, n ∣ r+3 →
      ∃ (J : Type) (_ : Fintype J) (e : Pairs r J), Joins x r e := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let d := (x i).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr hi
  let inst : NeZero (2*d) := ⟨by omega⟩
  refine ⟨2*d, by omega, dvd_mul_right _ _, fun r hr => ?_⟩
  let f (y : X r) := ZMod.castHom hr (ZMod (2*d)) (y i)
  let v := md r x
  have hv : f v = (d : ZMod (2*d)) := by
    change ZMod.castHom hr (ZMod (2*d)) ((x i:ℤ) : ZMod (r+3)) = _
    rw [map_intCast]
    rcases le_or_gt 0 (x i) with h|h
    · rw [show x i = (d:ℤ) by unfold d;omega,Int.cast_natCast]
    · rw [show x i = -(d:ℤ) by unfold d;omega,Int.cast_neg,Int.cast_natCast]
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul]
      exact_mod_cast ZMod.natCast_self (2*d)
  let p (y : X r) := (f y).val < d
  have flip (y : X r) : p (y+v) ↔ ¬p y := by
    have h : f (y+v) = f y + d := by
      unfold f at hv ⊢
      rw [Pi.add_apply,map_add,hv]
    have hy := ZMod.val_lt (f y)
    have h1 : (d : ZMod (2*d)).val = d := ZMod.val_natCast_of_lt (by omega)
    unfold p
    rw [h]
    by_cases hl : (f y).val < d
    · rw [ZMod.val_add_of_lt (by omega),h1];omega
    · rw [ZMod.val_add_of_le (by omega),h1];omega
  let J := {y : X r // p y}
  let g (j : J × Bool) := if j.2 then j.1.val + v else j.1.val
  have hg (j : J) (b : Bool) : p (g (j,b)) ↔ b = false := by
    cases b
    · exact iff_of_true j.property rfl
    · simpa only [g,ite_true,flip,not_true_eq_false,j.property] using
        (show False ↔ true = false by simp)
  have hi' : Function.Bijective g := by
    constructor
    · rintro ⟨j,b⟩ ⟨k,c⟩ he
      have he' : b = c := by
        have hm := hg j b
        rw [he,hg] at hm
        cases b <;> cases c <;> simp_all only [Bool.true_eq_false,iff_true,
          iff_false,not_true_eq_false]
      subst c
      have hv' : j.val = k.val := by cases b <;> simpa [g] using he
      rw [Subtype.ext hv']
    · intro y
      by_cases h : p y
      · exact ⟨(⟨y,h⟩,false),rfl⟩
      have h' : p (y-v) := by
        have := flip (y-v)
        rw [sub_add_cancel] at this
        exact of_not_not (mt this.mpr h)
      exact ⟨(⟨_,h'⟩,true),sub_add_cancel _ _⟩
  exact ⟨J,inferInstance,Equiv.ofBijective g hi',fun _ => rfl⟩

theorem pair_card {J : Type} [Fintype J] (e : Pairs r J) :
    (Fintype.card J:ℝ)*2 = V r := by
  have h := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_bool,volume_card] at h
  exact_mod_cast h

theorem mean_step (β t : ℝ) (x v : X l) :
    mean l β t (Patch.trans x (x+v)) = bond l β t v := by
  unfold bond
  apply mean_conj β t x
  unfold SemiconjBy Patch.trans
  rw [FSM.T_mul,FSM.T_mul,Equiv.mul_swap_eq_swap_mul]
  simp [add_comm]

theorem match_mean {J : Type} [Fintype J] {e : Pairs r J} {x : Z}
    (hj : Joins x r e) (β t : ℝ) :
    mean r β t (matchingSum e) = (V r:ℝ) / 2 * bond r β t (md r x) := by
  have eq (j : J) : mean r β t (FSM.T (pairSwap e j)) = bond r β t (md r x) := by
    rw [pairSwap,hj j]
    exact mean_step _ _ _ _
  have he : mean r β t (matchingSum e) = ∑ j, mean r β t (FSM.T (pairSwap e j)) := by
    simp only [matchingSum,mean,Finset.sum_mul,Matrix.trace_sum,Finset.sum_div]
  rw [he,sum_congr rfl (fun j _ => eq j),sum_const,card_univ,nsmul_eq_mul,← pair_card e]
  ring

end FTOD.Two
