import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxWindow

namespace SFD.Alt
noncomputable section
open Polynomial hiding map_dvd
open Matrix Finset
variable {K : Type*} [Field K]

variable {f L : K[X]} {m j : ℕ} {A N B : Mat K[X]}

lemma high_entry (hn : ∀ i j, f ∣ N i j) (hb : ∀ i, f^j ∣ (N*B) i 2)
    (d : ℕ) (i : I) : f^(j+1) ∣ (A*N^(d+2)*B) i 2 := by
  rw [pow_succ,pow_succ,← mul_assoc A, mul_assoc (A*N^(d+1)),Matrix.mul_apply]
  refine Finset.dvd_sum (fun r _ => ?_)
  rw [mul_comm]
  have h := window_div (B:=1) (A:=A) hn (d+1) i r
  rw [mul_one] at h
  exact mul_dvd_mul ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h) (hb r)

lemma window_remainder (hm : 2 ≤ m) (hn : ∀ i j, f ∣ N i j) (hb : ∀ i, f^j ∣ (N*B) i 2)
    (i : I) : ∃ Q : K[X][X], window m A N B i 2 =
      C ((A*B) i 2) + C ((A*N*B) i 2) * X + C (f^(j+1))*Q := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk,Nat.add_comm 2,window,windowR,Matrix.of_apply,Finset.sum_range_succ',Finset.sum_range_succ']
  let h := fun d : ℕ => C ((A*N^(d+2)*B) i 2) * binom K K[X] (d+2)
  have hs : C (f^(j+1)) ∣ ∑ d ∈ range k, h d := by
    exact Finset.dvd_sum (fun d _ =>
      (map_dvd C (high_entry (A:=A) hn hb d i)).mul_right _)
  obtain ⟨Q,hQ⟩ := hs
  refine ⟨Q,?_⟩
  rw [← hQ]
  simp only [h,zero_add,binom_zero,binom_one,pow_zero,pow_one,mul_one]
  ring

lemma window_shape (hm : 2 ≤ m) (hn : ∀ i j, f ∣ N i j) (hb : ∀ i, f^j ∣ (N*B) i 2)
    (A : Mat K[X]) (i : I) : Shape f j (window m A N B i 2) := by
  obtain ⟨Q,hQ⟩ := window_remainder (A:=A) hm hn hb i
  have hi : f^j ∣ (A*N*B) i 2 := by
    rw [mul_assoc,Matrix.mul_apply];exact Finset.dvd_sum fun r _ => (hb r).mul_left _
  rw [hQ]
  constructor
  · simp only [coeff_add,coeff_C,coeff_X,coeff_C_mul,mul_one,ite_false,ite_true,zero_add,Nat.one_ne_zero]
    rw [pow_succ,mul_assoc (f^j)]
    exact dvd_add hi (dvd_mul_right _ _)
  intro r hr
  simp only [coeff_add,coeff_C,coeff_X,coeff_C_mul,show r ≠ 0 by omega,show 1 ≠ r by omega,ite_false,mul_zero,zero_add,dvd_mul_right]

lemma window_lead (hm : 2 ≤ m) (hn : ∀ i j, f ∣ N i j) (hb : ∀ i, f^j ∣ (N*B) i 2)
    (hl : ¬ f^(j+1) ∣ (A*N*B) 1 2 - L*(A*N*B) 0 2) :
    ¬ f^(j+1) ∣ (window m A N B 1 2 - C L * window m A N B 0 2).coeff 1 := by
  obtain ⟨U,hU⟩ := window_remainder (A:=A) hm hn hb 0
  obtain ⟨V,hV⟩ := window_remainder (A:=A) hm hn hb 1
  rw [hU,hV]
  simp only [coeff_sub,coeff_add,coeff_C,coeff_X,coeff_C_mul,mul_one,ite_false,ite_true,zero_add,Nat.one_ne_zero]
  rintro ⟨q,hq⟩
  exact hl ⟨q - V.coeff 1 + L*U.coeff 1,by linear_combination hq⟩

end
end SFD.Alt
