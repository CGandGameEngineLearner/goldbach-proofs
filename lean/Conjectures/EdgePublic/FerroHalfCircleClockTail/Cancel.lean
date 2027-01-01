import Conjectures.EdgePublic.FerroHalfCircleClockTail.Proxy
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelDye

noncomputable section
namespace FTOD.HC
open Finset Equiv Function Filter
open scoped Classical
variable {l D : ℕ} {s q t β : ℝ}

lemma recost_bound (a : X l → ℝ) (q t s : ℝ) (x : X l) (S : Finset (Fin D))
    (i : Fin D) (p : Path l D) {b : ℝ}
    (h : ∀ u, valid p u → |residue s x S i p u| ≤ b) :
    |recost a q t s x S i p| ≤ b * charge t q a p := by
  rw [recost, charge,abs_mul,abs_of_nonneg (show 0 ≤ Tilt a q p from (Real.exp_pos _).le),
    mul_left_comm,← sum_dye,Finset.mul_sum _ _ b]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  by_cases hp : valid p u
  · rw [abs_mul, abs_of_nonneg (dye_pos _ _ _),mul_comm b]
    exact mul_le_mul_of_nonneg_left (h u hp) (dye_pos _ _ _)
  simp [dye,hp]

lemma dye_update (t : ℝ) (p : Path l D) (i : Fin D) (w : W l) (u : Spins l D) :
    dye t (update p i.castSucc w) u =
    if u (i.castSucc+1) = u i.castSucc ∘ w.1 then
      (if ∀ j, j ≠ i.castSucc → u (j+1) = u j ∘ (p j).1 then Real.exp (t*spinSum (u 0)) else 0)
    else 0 := by
  have hh : valid (update p i.castSucc w) u ↔ u (i.castSucc+1) = u i.castSucc ∘ w.1 ∧
      ∀ j, j ≠ i.castSucc → u (j+1) = u j ∘ (p j).1 := by
    refine ⟨fun h => ⟨by simpa using h i.castSucc,fun j hj => by
      simpa only [update_of_ne hj] using h j⟩,?_⟩
    intro h j
    by_cases he : j = i.castSucc
    · subst j;simpa only [update_self] using h.1
    rw [update_of_ne he];exact h.2 j he
  simp only [dye,hh,ite_and]

lemma cancel_atom (hs : 0 < s) (x : X l) (S : Finset (Fin D)) (i : Fin D)
    (p : Path l D) (w : W l) (he : (x,0) ∉ w.2) (hx : w.1 x = x)
    (hy : w.1 (other x) = other x) (u : Spins l D) :
    let g := fun a => dye t (update p i.castSucc a) u * residue s x S i (update p i.castSucc a) u
    g w + s * g (tick (x,0) w) = 0 := by
  have hrest : (∏ j ∈ univ.erase i, blockF s x (update p i.castSucc (tick (x,0) w)) u S j) =
      ∏ j ∈ univ.erase i, blockF s x (update p i.castSucc w) u S j := by
    refine prod_congr rfl fun j hj => ?_
    have hne : j.castSucc ≠ i.castSucc := fun h => (mem_erase.mp hj).1 (Fin.castSucc_injective _ h)
    simp only [blockF,update_of_ne hne]
  dsimp only
  rw [dye_update,dye_update,residue,residue,hrest,update_self,update_self]
  generalize u i.castSucc = a
  generalize u (i.castSucc+1) = b
  have ht : miss x (tick (x,0) w).2 = 0 := by simp [tick,miss]
  rw [ht,miss,ite_eq_right he]
  by_cases h : a x = a (other x)
  · simp only [face,ite_eq_left h,same_fiber x hx hy a b h]
    field_simp
    ring
  have hh (hv : b = a ∘ w.1) : face s x a b = 1 := by
    simp [face,h,hv,hx]
  have hh' (hv : b = a ∘ (tick (x,0) w).1) : face s x a b = 0 := by
    rw [face,ite_eq_right h,ite_eq_left]
    rw [hv]
    change (a x ≠ a (w.1 (swap x (other x) x)) ∧ a (other x) ≠ a (w.1 (swap x (other x) (other x))))
    rw [swap_apply_left,swap_apply_right,hx,hy]
    exact ⟨h,Ne.symm h⟩
  rw [show (if b = a ∘ w.1 then _ else (0:ℝ)) * ((1 - face s x a b)*_) = 0 from by
    split <;> rename_i h₁
    · simp [hh h₁]
    · ring]
  by_cases h' : b = a ∘ (tick (x,0) w).1
  · simp [hh' h']
  simp [h']

lemma cancellation (hs : 0 < s) (x : X l) (S : Finset (Fin D)) (i : Fin D)
    (p : Path l D) (w : W l) (he : (x,0) ∉ w.2) (hx : w.1 x = x)
    (hy : w.1 (other x) = other x) (a : X l → ℝ) (ha : a x = 0) :
    recost a q t s x S i (update p i.castSucc w) +
    s * recost a q t s x S i (update p i.castSucc (tick (x,0) w)) = 0 := by
  have heq : Tilt a q (update p i.castSucc (tick (x,0) w)) = Tilt a q (update p i.castSucc w) := by
    have h := tilt_change a q (update p i.castSucc (tick (x,0) w)) (update p i.castSucc w)
      (x,0) (change_seen p i _ w.1 w.2 (x,0))
    simpa only [ha, zero_mul,mul_zero,Real.exp_zero,mul_one] using h
  rw [recost,recost,heq,mul_left_comm s,← mul_add,Finset.mul_sum _ _ s,← sum_add_distrib]
  rw [sum_eq_zero fun u _ => cancel_atom hs x S i p w he hx hy u,mul_zero]

end FTOD.HC
