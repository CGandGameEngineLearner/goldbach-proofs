import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.RealSubfield
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.IntegerForm

namespace M25.Cyclo
noncomputable section

theorem norm_step {x y A B p q : ℤ} {w u : O} (he : (x:O)+ξ*y=u*w^5)
    (hw : 2*w*bar w = A+τ*B) (hu : 2*u*bar u = p+τ*q) :
    32*(2*x^2-x*y+2*y^2)=p*real0 A B+5*q*real1 A B ∧
    32*(x*y)=q*real0 A B+p*real1 A B := by
  have hb := congrArg bar he
  simp only [map_add,map_mul,map_intCast,map_pow,bar_gen] at hb
  apply tau_indep
  rw [← tau_mul, ← tau_pow, ← hu, ← hw]
  push_cast
  calc
    _ = 32 * (2*(x+ξ*y)*(x+ξ^4*y)) := by rw [tau_form]; ring
    _ = _ := by rw [he,hb];ring

theorem norm_value {x y A B p q t k : ℤ}
    (h1 : 32*(2*x^2-x*y+2*y^2)=p*real0 A B+5*q*real1 A B)
    (h2 : 32*(x*y)=q*real0 A B+p*real1 A B)
    (hk : p^2-5*q^2=4*k) (hn : k≠0) (hf : form x y=k*t^5) :
    A^2-5*B^2=4*t := by
  apply (show Odd (5:ℕ) by decide).pow_injective
  apply mul_left_cancel₀ (show 4*k ≠ 0 by positivity)
  change 4*k*(A^2-5*B^2)^5=4*k*(4*t)^5
  have he : real0 A B ^ 2 - 5*real1 A B ^ 2 = (A^2-5*B^2)^5 := by unfold real0 real1;ring
  calc
    _ = (p*real0 A B+5*q*real1 A B)^2-5*(q*real0 A B+p*real1 A B)^2 := by
      rw [← hk,← he];ring
    _ = _ := by rw [← h1,← h2];unfold form at hf;linear_combination 4096*hf

theorem form_odd {x y : ℤ} (hc : IsCoprime x y) : Odd (form x y) := by
  have hn : ¬2 ∣ form x y := by
    intro hd
    have h : (↑(form x y) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    unfold form at h
    push_cast at h
    have h0 : ∀ a b : ZMod 2, a^4-a^3*b+a^2*b^2-a*b^3+b^4=0 → a=0 ∧ b=0 := by decide
    obtain ⟨hx,hy⟩ := h0 _ _ h
    have hu := hc.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)
    norm_num [Int.isUnit_iff] at hu
  rw [Int.odd_iff]
  omega

theorem norm_constraints {x y A B t k : ℤ} (hc : IsCoprime x y) (hx : x ≠ 0)
    (ht : ¬5 ∣ t) (hk : 0 < k) (hf : form x y=k*t^5) (hn : A^2-5*B^2=4*t) :
    (¬5 ∣ A) ∧ ∃ z : ℤ, Odd z ∧ 0 < z ∧ A^2-5*B^2 = 4*z := by
  have ho := form_odd hc
  rw [hf,Int.odd_mul,Int.odd_pow] at ho
  have hpos : 0 < k*t^5 := hf ▸ form_pos hx
  refine ⟨?_,t,ho.2.resolve_right (by decide),?_,hn⟩
  · intro ha
    have h2 := dvd_pow ha (by decide : 2≠0)
    omega
  · exact (show Odd (5:ℕ) by decide).pow_pos_iff.mp (pos_of_mul_pos_right hpos hk.le)

end
end M25.Cyclo
