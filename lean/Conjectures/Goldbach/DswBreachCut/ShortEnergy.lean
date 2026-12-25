import Conjectures.Goldbach.DswBreachCut.ShortDiagonal

namespace BreachPort
open scoped Polynomial Classical
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Collapse FruitG1.Dispersion FruitG1.CommonEnergy
noncomputable section
namespace ShortProduct

variable {F : Type} [Field F] [Fintype F] {L d H B k : ℕ} {N h C : F[X]}
  {ψ : AddChar F ℂ}

def mass (L : ℕ) (N C h : F[X]) (f : F[X] → ℝ) :=
  ∑ X : V F L, ∑ J ∈ solutions N C X.val, ∑ A ∈ solutions N J.val h, f A.val

lemma hits {X : V F L} {J : V F N.natDegree} (hJ : J ∈ solutions N C X.val) :
    (∑ A ∈ solutions N J.val h, if A.val ∈ M F d then (1:ℝ) else 0) ≤
      ∑ A : M F d, if N ∣ X.val*A.val-C*h then (1:ℝ) else 0 := by
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one]
  apply Nat.cast_le.mpr
  let S := (solutions N J.val h).filter (fun A => A.val ∈ M F d)
  let f : S → M F d := fun A => ⟨A.val.val,(mem_filter.mp A.property).2⟩
  have hf (A : S) : N ∣ X.val*(f A).val-C*h := by
    have hj := (mem_filter.mp hJ).2
    have ha := (mem_filter.mp (mem_filter.mp A.property).1).2
    change N ∣ X.val*A.val.val-C*h
    rw [show X.val*A.val.val-C*h =
      C*(A.val.val*J.val-h) - A.val.val*(J.val*C-X.val) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hj _)
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun y : M F d => y.val) e))
  rw [← Fintype.card_coe]
  change Fintype.card S ≤ _
  rw [← card_univ,← card_image_of_injective _ hi]
  exact card_le_card (fun _ hx => by
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,hf A⟩)

lemma mass_hits (hn : N ≠ 0) (hh : ¬ N ∣ C*h) (hb : lossAt F (L+d) B) :
    mass L N C h (fun A => if A ∈ M F d then 1 else 0) ≤
      ((solutions N C 0).card:ℝ) * ((Fintype.card F:ℝ)^(L+d-N.natDegree)*B) := by
  have hm := card_bound hn hh hb
  have hm' : ((pairs F L d N (C*h)).card:ℝ) ≤ (Fintype.card F:ℝ)^(L+d-N.natDegree)*B :=
    by exact_mod_cast hm
  apply le_trans _ (mul_le_mul_of_nonneg_left hm' (by positivity))
  have he : ((pairs F L d N (C*h)).card:ℝ) =
      ∑ X : V F L, ∑ A : M F d, if N ∣ X.val*A.val-C*h then (1:ℝ) else 0 := by
    rw [← Fintype.sum_prod_type (fun p : V F L × M F d => if N ∣ p.1.val*p.2.val-C*h then (1:ℝ) else 0)]
    simp only [pairs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he,mul_sum]
  refine sum_le_sum fun X _ => ?_
  apply (sum_le_sum (fun J hJ => hits (d := d) (h := h) hJ)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (to_zero _ _ _))
    (sum_nonneg (fun _ _ => by split <;> norm_num))

lemma mass_bound (hn : N.Monic) (hh : ¬ N ∣ C*h) (hb : lossAt F (L+d) B)
    (hH : 0 < H) (hd : N.natDegree = d+H) (hψ : ψ ≠ 1)
    (hL : H ≤ L) (hshort : d ≤ L) :
    mass L N C h (fun A => ‖kernel ψ H N A‖^2) ≤
      (((monicDivisors N).card:ℝ) + (solutions N C 0).card * (B:ℝ)) *
        (Fintype.card F:ℝ)^(L+H) := by
  have hp : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have ht : mass L N C h (fun _ => 1) ≤
      ((monicDivisors N).card:ℝ) * (Fintype.card F:ℝ)^(L+H) := by
    apply (diag_majorize hn C h L (fun _ => 1) (fun _ => zero_le_one)).trans
    simp only [mul_one]
    apply (mul_le_mul_of_nonneg_left (solution_total hn h) (by positivity :
      0 ≤ (Fintype.card F:ℝ)^(L-N.natDegree))).trans
    rw [mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by omega)) (by positivity)
  apply le_trans (b := mass L N C h (fun A =>
    1+(Fintype.card F:ℝ)^(2*H) * (if A ∈ M F d then 1 else 0))) _
  · have hs := mass_hits hn.ne_zero hh hb
    rw [add_mul]
    have he : mass L N C h (fun A => 1+(Fintype.card F:ℝ)^(2*H) *
        (if A ∈ M F d then 1 else 0)) = mass L N C h (fun _ => 1) +
        (Fintype.card F:ℝ)^(2*H) * mass L N C h (fun A => if A ∈ M F d then 1 else 0) := by
      simp only [mass,sum_add_distrib,mul_sum]
    rw [he]
    apply add_le_add ht
    apply (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ (Fintype.card F:ℝ)^(2*H))).trans_eq
    rw [show L+H = 2*H+(L+d-N.natDegree) by omega,pow_add]
    ring
  · exact sum_le_sum fun X _ => sum_le_sum fun J _ =>
      sum_le_sum fun A _ => character hn hH hd hψ A

theorem average (hn : N.Monic) (hcn : ∀ C : M F k, ¬ N ∣ C.val*h)
    (hb : lossAt F (L+d) B) (hH : 0 < H) (hd : N.natDegree = d+H) (hψ : ψ ≠ 1)
    (hL : H ≤ L) (hshort : d ≤ L) :
    (∑ C : M F k, mass L N C.val h (fun A => ‖kernel ψ H N A‖^2)) ≤
      ((monicDivisors N).card:ℝ) * (1+B) * (Fintype.card F:ℝ)^(k+L+H) := by
  apply (sum_le_sum fun C _ => mass_bound hn (hcn C) hb hH hd hψ hL hshort).trans
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,card_M,
    Nat.cast_pow,← sum_mul]
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (homogeneous hn k) (Nat.cast_nonneg _))) (by positivity :
      0 ≤ (Fintype.card F:ℝ)^(L+H))).trans_eq
  rw [add_assoc k L H,pow_add]
  ring


end ShortProduct
end
end BreachPort
