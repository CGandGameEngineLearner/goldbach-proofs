import Conjectures.TriangleLogSaving.Eg05.BandCount
import Mathlib.Data.Int.Interval

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

variable {M W : ℕ} {A : Side} {U : Band}

def heights (M W : ℕ) := Icc (-((W^2*M^2:ℕ):ℤ)) ((W^2*M^2:ℕ):ℤ)

lemma mem_heights {H : ℤ} : H ∈ heights M W ↔ H.natAbs ≤ W^2*M^2 := by
  rw [heights,mem_Icc]
  omega

lemma height_card (r : Span M W) : (heights M W).card ≤ 3*W^2*M^2 := by
  rw [heights,Int.card_Icc,mul_assoc 3]
  have h := Nat.mul_pos (pow_pos r.pos 2) (pow_pos r.mpos 2)
  omega

lemma Span.height_size (r : Span M W) : W^2*M^2 ≤ M^6 := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left r.wm 2)) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right r.mpos (by decide)

lemma Sized.height_multiples {p : ℕ} (h : Sized M W p) (r : Span M W) :
    ((heights M W).filter (fun H => (p:ℤ) ∣ H)).card ≤ 3*W^3*M := by
  apply Nat.le_of_mul_le_mul_left _ h.prime.pos
  refine (Lattice.card_multiples (f:=id) (D:=W^2*M^2) h.prime.pos
    (fun z hz => mem_heights.mp (mem_filter.mp hz).1)
    (fun z hz => (mem_filter.mp hz).2) (fun _ _ _ _ e => e)).trans ?_
  have hp : p ≤ W^2*M^2 :=
    h.hi.le.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (pow_pos r.pos 2)))
  calc
    _ ≤ 3*(W^2*M^2) := by omega
    _ = 3*W^2*M*M := by ring
    _ ≤ 3*W^2*M*(W*p) := Nat.mul_le_mul_left _ h.lo.le
    _ = _ := by ring

variable {D E : Finset ℕ}

lemma dup_row (p : ℕ) (he : E.card ≤ M) : ∑ q ∈ E, dup M p q ≤ 2*M := by
  have h : ∑ q ∈ E, (if q = p then M else 0) ≤ M := by
    rw [sum_ite_eq']
    split <;> omega
  calc
    _ ≤ ∑ q ∈ E, ((if q = p then M else 0)+1) := sum_le_sum fun q _ => by
      unfold dup; by_cases hp : p = q <;> simp [hp,Ne.symm] <;> omega
    _ ≤ _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]; omega

lemma dup_total (hd : D.card ≤ M) (he : E.card ≤ M) :
    ∑ p ∈ D, ∑ q ∈ E, dup M p q ≤ 2*M^2 := by
  refine (sum_le_sum fun p _ => dup_row p he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (Nat.mul_le_mul_right _ hd).trans_eq (by ring)

lemma dup_repeated (r : Span M W) (hd : D.card ≤ M) (he : E.card ≤ M) (H : ℤ)
    (hh : H ≠ 0) (hl : H.natAbs ≤ M^6) :
    ∑ p ∈ D, ∑ q ∈ E, (if p=q ∧ (p:ℤ) ∣ H then dup M p q else 0) ≤ W*M := by
  have hm : (D.filter fun p : ℕ => (p:ℤ) ∣ H).card ≤ W := by
    refine le_trans (card_le_card ?_) (r.tau _ (Int.natAbs_pos.mpr hh) hl)
    intro p hp
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp
      ((Int.dvd_natAbs).mpr (mem_filter.mp hp).2), (Int.natAbs_pos.mpr hh).ne'⟩
  calc
    _ ≤ ∑ p ∈ D, if (p:ℤ) ∣ H then M else 0 := by
      apply sum_le_sum
      intro p _
      by_cases hp : (p:ℤ) ∣ H
      · simp only [hp,and_true,ite_true]
        have hg (q) : (if p = q then dup M p q else 0) = (if p = q then M else 0) := by unfold dup; split <;> rfl
        simp_rw [hg]
        rw [sum_ite_eq]
        split <;> simp
      · simp [hp]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hm

lemma dup_height (r : Span M W) (hd : ∀ p ∈ D, Sized M W p)
    (he : E.card ≤ M) :
    ∑ H ∈ heights M W, ∑ p ∈ D, ∑ q ∈ E,
      (if p = q → (p:ℤ) ∣ H then (dup M p q)^2 else 0) ≤ 6*W^3*M^4 := by
  have hw := r.pos
  rw [sum_comm]
  have hrow (p) (hp : p ∈ D) :
      ∑ H ∈ heights M W, ∑ q ∈ E,
        (if p = q → (p:ℤ) ∣ H then (dup M p q)^2 else 0) ≤ 6*W^3*M^3 := by
    calc
      _ ≤ ∑ H ∈ heights M W, (M + if (p:ℤ) ∣ H then M^2 else 0) := by
        refine sum_le_sum fun H _ => ?_
        have hq : ∑ q ∈ E, (if q = p then (if (p:ℤ) ∣ H then M^2 else 0) else 0) ≤
            (if (p:ℤ) ∣ H then M^2 else 0) := by
          rw [sum_ite_eq']
          split <;> omega
        calc
          _ ≤ ∑ q ∈ E, (1+if q = p then (if (p:ℤ) ∣ H then M^2 else 0) else 0) := by
            refine sum_le_sum fun q _ => ?_
            unfold dup
            by_cases h : p = q
            · subst q; simp
            · simp [h,Ne.symm h]
          _ ≤ _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]; omega
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
        refine (Nat.add_le_add (Nat.mul_le_mul_right M (height_card r))
          (Nat.mul_le_mul_right _ ((hd _ hp).height_multiples r))).trans ?_
        have h1 := Nat.pow_le_pow_right hw (by decide : 2 ≤ 3)
        nlinarith only [Nat.mul_le_mul_right (3*M^3) h1]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (Nat.mul_le_mul_right _ (Sized.card hd)).trans_eq (by ring)

namespace Valid

lemma twins_sum {R : Type*} [AddCommMonoid R] (A : Side) (f : Twin → R) :
    ∑ x ∈ A.twins, f x = ∑ d ∈ A.U.D, ∑ d' ∈ A.V.D, ∑ g ∈ A.U.G, ∑ g' ∈ A.V.G,
      f ((d,g),(d',g')) := by
  simp only [Side.twins,Band.base,sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

variable (h : Valid A M W)
include h

lemma loss_sum : ∑ x ∈ A.twins, loss M x ≤ 4*M^4 := by
  rw [twins_sum]
  simp only [loss,← mul_sum,← sum_mul]
  exact (Nat.mul_le_mul (dup_total (Sized.card h.left.d) (Sized.card h.right.d))
    (dup_total (Sized.card h.left.g) (Sized.card h.right.g))).trans_eq (by ring)

lemma loss_bad (r : Span M W) (H : ℤ) (hh : H ≠ 0) (hl : H.natAbs ≤ M^6) :
    ∑ x ∈ A.twins, (if x.1.1=x.2.1 ∧ (x.1.1:ℤ) ∣ H then loss M x else 0) ≤ 2*W*M^3 := by
  rw [twins_sum]
  have he (d d' g g' : ℕ) :
      (if d = d' ∧ (d:ℤ) ∣ H then loss M ((d,g),(d',g')) else 0) =
      (if d = d' ∧ (d:ℤ) ∣ H then dup M d d' else 0)*dup M g g' := by
    unfold loss
    split <;> simp
  simp only [he,← mul_sum,← sum_mul]
  exact (Nat.mul_le_mul (dup_repeated r (Sized.card h.left.d) (Sized.card h.right.d) H hh hl)
    (dup_total (Sized.card h.left.g) (Sized.card h.right.g))).trans_eq (by ring)

lemma loss_good (r : Span M W) :
    ∑ H ∈ heights M W, ∑ x ∈ A.twins,
      (if x.1.2 = x.2.2 → (x.1.2:ℤ) ∣ H then (dup M x.1.2 x.2.2)^2 else 0)
      ≤ 6*W^3*M^6 := by
  simp only [twins_sum A,sum_const,nsmul_eq_mul,← mul_sum]
  exact (Nat.mul_le_mul (Sized.card h.left.d) (Nat.mul_le_mul (Sized.card h.right.d)
    (dup_height r h.left.g (Sized.card h.right.g)))).trans_eq (by ring)

end Valid
end EG05
end
