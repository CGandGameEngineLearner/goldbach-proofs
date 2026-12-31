import Conjectures.TriangleLogSaving.Eg05.Dual

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W α β L : ℕ} [NeZero L] {A B : Side}
  {w v : ℤ → Twin → ℂ} {u b : Twin → ℝ}

def joined (α β : ℕ) (x y : Twin) : ℤ :=
  drift α β x + drift α β y - (α:ℤ)*x.1.1*y.1.1 + (β:ℤ)*x.2.1*y.2.1

def pairVal (α β : ℕ) (w v : ℤ → Twin → ℂ) (x y : Twin) :=
  w (joined α β x y) x * v (joined α β x y) y

def paired (A B : Side) (α β : ℕ) (w v : ℤ → Twin → ℂ) :=
  ∑ x ∈ A.twins, ∑ y ∈ B.twins, pairVal α β w v x y

def diagonal (A B : Side) (α β : ℕ) : ℝ :=
  ∑ x ∈ A.twins, ∑ y ∈ B.twins, if joined α β x y = 0 then
    ‖A.full α β 0 x * B.full α β 0 y‖ else 0

lemma joined_symm (α β : ℕ) (x y : Twin) : joined α β x y = joined α β y x := by
  unfold joined; ring

lemma pairVal_symm (α β : ℕ) (w v : ℤ → Twin → ℂ) (x y : Twin) :
    pairVal α β w v x y = pairVal α β v w y x := by
  unfold pairVal; rw [joined_symm,mul_comm]

lemma diagonal_symm (A B : Side) (α β : ℕ) :
    diagonal A B α β = diagonal B A α β := by
  unfold diagonal
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [joined_symm,mul_comm]

lemma diagonal_nonneg (A B : Side) (α β : ℕ) : 0 ≤ diagonal A B α β :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

lemma joined_dvd {x y : Twin} (he : x.1.1 = x.2.1)
    (hd : (x.1.1:ℤ) ∣ joined α β x y) : (x.1.1:ℤ) ∣ drift α β y := by
  have h1 : (x.1.1:ℤ) ∣ drift α β x := by
    rw [drift,prod2,prod2,he]
    push_cast
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h2 : (x.1.1:ℤ) ∣ (α:ℤ)*x.1.1*y.1.1 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h3 : (x.1.1:ℤ) ∣ (β:ℤ)*x.2.1*y.2.1 := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  unfold joined at hd
  exact (dvd_add_right h1).mp ((dvd_sub_left h2).mp ((dvd_add_left h3).mp hd))

lemma Span.height_twice (r : Span M W) : 2*(W^2*M^2) ≤ M^6 := by
  refine le_trans ?_ r.size3
  have hm := Nat.pow_le_pow_right r.mpos (by decide : 2 ≤ 3)
  rw [← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hm

namespace Valid

variable (h : Valid A M W) (g : Valid B M W) (r : Span M W) (l : PairSize W α β)
include h g r l

lemma joined_size {x y} (hx : x ∈ A.twins) (hy : y ∈ B.twins) :
    joined α β x y ∈ heights M W := by
  rw [mem_heights,joined]
  refine (Int.natAbs_add_le _ _).trans ?_
  refine (Nat.add_le_add (Int.natAbs_sub_le _ _) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Int.natAbs_add_le _ _) le_rfl) le_rfl).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h.drift_size l hx) (g.drift_size l hy))
    (Nat.mul_le_mul (Nat.mul_le_mul l.al (h.Dmem hx).hi.le) (g.Dmem hy).hi.le))
    (Nat.mul_le_mul (Nat.mul_le_mul l.bl (h.Dmem' hx).hi.le) (g.Dmem' hy).hi.le)).trans
  have hw : 6 ≤ W := by have := r.wide; omega
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right W hw).trans_eq (sq W).symm))

lemma pair_orth (z : Room M L) (w v : ℤ → Twin → ℂ) (S : Finset Twin) (T : Finset Twin)
    (hs : S ⊆ A.twins) (ht : T ⊆ B.twins) :
    ∑ t : ZMod L, ∑ H ∈ heights M W, ∑ x ∈ S, ∑ y ∈ T,
      w H x * v H y * wave t (joined α β x y - H) =
      (L:ℂ)*∑ x ∈ S, ∑ y ∈ T, pairVal α β w v x y := by
  have key (x) (hx : x ∈ S) (y) (hy : y ∈ T) :
      ∑ H ∈ heights M W, ∑ t : ZMod L, w H x * v H y * wave t (joined α β x y - H) =
        (L:ℂ)*pairVal α β w v x y := by
    have hJ := h.joined_size g r l (hs hx) (ht hy)
    have he (H) (hh : H ∈ heights M W) :
        ∑ t : ZMod L, wave t (joined α β x y-H) =
        (if joined α β x y = H then (L:ℂ) else 0) := by
      have hu : (joined α β x y-H).natAbs < L :=
        (Int.natAbs_sub_le _ _).trans_lt ((Nat.add_le_add (mem_heights.mp hJ)
          (mem_heights.mp hh)).trans_lt (by rw [← two_mul]; exact r.height_twice.trans_lt z.big))
      have ha := avg_wave_short hu
      rw [Fintype.expect_eq_sum_div_card,ZMod.card,div_eq_iff (by exact_mod_cast
        (NeZero.pos L).ne' : (L:ℂ) ≠ 0)] at ha
      simp [ha,sub_eq_zero,ite_mul]
    rw [sum_eq_single_of_mem _ hJ]
    · rw [← mul_sum,he _ hJ,ite_eq_left rfl,pairVal,mul_comm]
    · intro H hh hn
      rw [← mul_sum,he _ hh,ite_eq_right (Ne.symm hn),mul_zero]
  rw [sum_comm]
  conv_lhs =>
    enter [2,H]
    rw [sum_comm]
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun y hy => key _ hx _ hy

lemma full_repeated :
    ∑ x ∈ A.bad, ∑ y ∈ B.twins, ‖pairVal α β (A.full α β) (B.full α β) x y‖ ≤
      diagonal A B α β + (W:ℝ)^40*M^7 := by
  let err (x y : Twin) := if joined α β x y = 0 then
    ‖A.full α β 0 x*B.full α β 0 y‖ else 0
  let d (x y : Twin) := if drift α β y ≠ 0 ∧ (x.1.1:ℤ) ∣ drift α β y then
    fullCap M W x else 0
  have point (x) (hx : x ∈ A.bad) (y) (hy : y ∈ B.twins) :
      ‖pairVal α β (A.full α β) (B.full α β) x y‖ ≤
        err x y + d x y*fullCap M W y := by
    by_cases hh : joined α β x y = 0
    · have hd : 0 ≤ d x y*fullCap M W y := by unfold d fullCap; split <;> positivity
      simpa only [pairVal,hh,err,ite_true] using le_add_of_nonneg_right hd
        (a:=‖A.full α β 0 x*B.full α β 0 y‖)
    unfold err
    rw [ite_eq_right hh,zero_add,pairVal,norm_mul]
    by_cases h0 : A.full α β (joined α β x y) x = 0
    · rw [h0,norm_zero,zero_mul]; unfold d fullCap; split <;> positivity
    by_cases h1 : B.full α β (joined α β x y) y = 0
    · rw [h1,norm_zero,mul_zero]; unfold d fullCap; split <;> positivity
    obtain ⟨t,ht⟩ := Side.full_support h0
    obtain ⟨s,hs⟩ := Side.full_support h1
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have h2 := joined_dvd (y:=y) he (h.first_dvd hx ht he)
    have h3 := g.drift_ne r l hh hy hs
    unfold d
    rw [ite_eq_left (And.intro h3 h2)]
    exact mul_le_mul (h.full_point r l _ hx) (g.full_point r l _ hy) (norm_nonneg _)
      ((h.full_budget r l).nonneg _)
  have hd (y) (hy : y ∈ B.twins) : ∑ x ∈ A.bad, d x y ≤ (W:ℝ)^20*M^3 := by
    by_cases hz : drift α β y = 0
    · simp [d,hz]; positivity
    have hs : (drift α β y).natAbs ≤ M^6 := by
      refine (g.drift_size l hy).trans (le_trans ?_ r.size3)
      exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))
        (Nat.pow_le_pow_right r.mpos (by decide))
    simpa only [d,ne_eq,hz,not_false_eq_true,true_and] using h.bad_cap r _ hz hs
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy => point x hx y hy).trans ?_
  simp only [sum_add_distrib]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (bad_subset A) (fun _ _ _ =>
      sum_nonneg fun _ _ => by unfold err; split <;> positivity)
  · rw [sum_comm]
    simp_rw [← sum_mul]
    refine (sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hd y hy)
      ((g.full_budget r l).nonneg _)).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (g.full_budget r l).total (by positivity)).trans_eq
      (by ring)

end Valid
end EG05
end
