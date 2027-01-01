import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseBase
noncomputable section
namespace FTOD.HalfPulse.Gate
open Finset Equiv Matrix NormedSpace Lee Press Press.Disc
open scoped Classical

variable {I Ω : Type} [Fintype Ω]

def wires (D : Finset I) (x y : I → ℂ) (u v : I → Bool) :=
  ∏ i ∈ D, wire (x i) (y i) (u i) (v i)

def ties (D : Finset I) (a b : I → ℂ) (u v : I → Bool) :=
  ∏ i ∈ D, tie (a i) (b i) (u i) (v i)

def Free (D : Finset I) (f : Ω → ℂ) (u v : Ω → I → Bool) : Prop :=
  ∀ x y, Lee.Small x → Lee.Small y → (∑ w, f w * wires D x y (u w) (v w)) ≠ 0

lemma wire_insert {D : Finset I} {i : I} (hi : i ∉ D) (x y : I → ℂ) (r s : ℂ)
    (u v : I → Bool) :
    wires (insert i D) (Function.update x i r) (Function.update y i s) u v =
    wire r s (u i) (v i) * wires D x y u v := by
  rw [wires,prod_insert hi,Function.update_self,Function.update_self]
  refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
  have h : j ≠ i := fun e => hi (e ▸ hj)
  rw [Function.update_of_ne h, Function.update_of_ne h]

lemma reduce {D : Finset I} {i : I} {f : Ω → ℂ} {u v : Ω → I → Bool}
    (hi : i ∉ D) (h : Free (insert i D) f u v) {x y : I → ℂ}
    (hx : Lee.Small x) (hy : Lee.Small y) :
    regular (fun w => f w * wires D x y (u w) (v w))
      (fun w => u w i) (fun w => v w i) := by
  intro r hr s hs
  simpa only [Press.Disc.value,wire_insert hi,mul_assoc,mul_comm,mul_left_comm] using
    h _ _ (hx.update i hr) (hy.update i hs)

theorem tie_bound (D : Finset I) (f : Ω → ℂ) (u v : Ω → I → Bool)
    (h : Free D f u v) (a b : I → ℂ) (hb : ∀ i, ‖b i‖ < ‖a i‖) :
    let L := ∑ w, f w * wires D 0 0 (u w) (v w)
    let R := ∑ w, f w * ties D a b (u w) (v w)
    (∏ i ∈ D, (‖a i‖-‖b i‖)) * ‖L‖ ≤ ‖R‖ ∧
      ‖R‖ ≤ (∏ i ∈ D, (‖a i‖+‖b i‖)) * ‖L‖ := by
  dsimp only
  induction D using Finset.induction_on generalizing f with
  | empty => simp [ties,wires]
  | @insert i D hi ih =>
    let g (w : Ω) := f w * tie (a i) (b i) (u w i) (v w i)
    have he (x y : I → ℂ) :
        (∑ w, g w * wires D x y (u w) (v w)) =
        close (fun w => f w * wires D x y (u w) (v w))
          (fun w => u w i) (fun w => v w i) (a i) (b i) :=
      sum_congr rfl fun _ _ => mul_right_comm _ _ _
    have hg : Free D g u v := by
      intro x y hx hy
      rw [he]
      exact slot_ne (reduce hi h hx hy) (hb i)
    have h0 : Lee.Small (0 : I → ℂ) := fun i => by simp
    have hc := slot_bound (reduce hi h h0 h0) (a i) (b i)
    have hz : Press.Disc.value (fun w => f w * wires D 0 0 (u w) (v w))
          (fun w => u w i) (fun w => v w i) 0 0 =
        ∑ w, f w * wires (insert i D) 0 0 (u w) (v w) := by
      refine sum_congr rfl fun w _ => ?_
      simp only [wires,prod_insert hi,Pi.zero_apply,mul_comm,mul_left_comm]
    have ht : (∑ w, f w * ties (insert i D) a b (u w) (v w)) =
        ∑ w, g w * ties D a b (u w) (v w) :=
      sum_congr rfl fun w _ => by simp only [g,ties,prod_insert hi,mul_assoc]
    rw [hz, ← he] at hc
    rw [ht,prod_insert hi,prod_insert hi,mul_comm (‖a i‖-‖b i‖),mul_comm (‖a i‖+‖b i‖),
      mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left hc.1
      (prod_nonneg fun j _ => sub_nonneg.mpr (hb j).le)).trans (ih g hg).1,
      (ih g hg).2.trans (mul_le_mul_of_nonneg_left hc.2 (by positivity))⟩

variable [Fintype I]

lemma wires_permute (σ : Perm I) (x y : I → ℂ) (u v : I → Bool) :
    wires univ x y u (v ∘ σ) = wires univ x (y ∘ σ.symm) u v := by
  simp only [wires,wire,prod_mul_distrib,Function.comp_apply]
  congr 1
  rw [← Equiv.prod_comp σ (fun i => tag (y (σ.symm i)) (v i))]
  simp

lemma free_permute (σ : Perm I) {f : Ω → ℂ} {u v : Ω → I → Bool}
    (h : Free univ f u v) : Free univ f u (fun w => v w ∘ σ) := by
  intro x y hx hy
  simp only [wires_permute]
  exact h _ _ hx (fun _ => hy _)

end FTOD.HalfPulse.Gate
