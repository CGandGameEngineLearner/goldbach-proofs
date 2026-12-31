import Conjectures.TriangleLogSaving.Eg05.Riemann

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

structure Rough (D : Finset ℕ) (X R : ℕ) : Prop where
  wide : 2 ≤ R
  large : R^5 ≤ X
  lower : ∀ b ∈ D, X ≤ b*R^6
  upper : ∀ b ∈ D, b*R^5 ≤ X
  away : ∀ b ∈ D, ∀ p : ℕ, p.Prime → p ∣ b → R^3 ≤ p

variable {L X R B Q q b : ℕ} [NeZero L] {D : Finset ℕ}

lemma count_dividing (hq : 0 < q) (hd : ∀ b ∈ D, 0 < b ∧ b ≤ B ∧ q ∣ b) :
    D.card * q ≤ B := by
  have hu : D.card ≤ (Icc 1 (B/q)).card := by
    apply card_le_card_of_injOn (fun b => b/q)
    · intro b hb
      obtain ⟨hp,hl,hh⟩ := hd b hb
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hh) hq,Nat.div_le_div_right hl⟩
    · intro b hb c hc e
      have he := congrArg (fun i => i*q) e
      change b/q*q = c/q*q at he
      rwa [Nat.div_mul_cancel (hd _ hb).2.2,Nat.div_mul_cancel (hd _ hc).2.2] at he
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
  exact (Nat.le_div_iff_mul_le hq).mp hu

namespace Rough

variable (h : Rough D X R)
include h

lemma pos : 0 < R := by have := h.wide; omega
lemma xpos : 0 < X := (pow_pos h.pos _).trans_le h.large
lemma bpos (hb : b ∈ D) : 0 < b := Nat.pos_of_mul_pos_right (h.xpos.trans_le (h.lower b hb))
lemma size (hb : b ∈ D) : b ≤ X/R^5 := (Nat.le_div_iff_mul_le (pow_pos h.pos _)).mpr (h.upper b hb)

lemma card : D.card*R^5 ≤ X := by
  have hh : D ⊆ Icc 1 (X/R^5) :=
    fun _ hb => mem_Icc.mpr ⟨h.bpos hb,h.size hb⟩
  have hu := card_le_card hh
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
  exact (Nat.le_div_iff_mul_le (pow_pos h.pos _)).mp hu

lemma card_short (t : ZMod L) (a : ℤ) (hq : 1 < q) (hu : q ≤ Q)
    (ha : IsCoprime (q:ℤ) a)
    (hap : |(q:ℤ)*t.val-a*L| *(Q:ℤ) ≤ (L:ℤ)) (hQ : 2*(X/R^5) ≤ Q) :
    ((D.filter (Approx.close t (R^3))).card)*R^3 ≤ 9*Q := by
  let C := D.filter (Approx.close t (R^3))
  let U := C.filter (fun b => q ∣ b)
  let V := C.filter (fun b => ¬q ∣ b)
  have h₁ : U.card * R^3 ≤ X/R^5 := by
    by_cases hl : R^3 ≤ q
    · apply (Nat.mul_le_mul_left _ hl).trans
      apply count_dividing (by omega : 0 < q)
      intro b hb
      obtain ⟨hs,hd⟩ := mem_filter.mp hb
      have he := (mem_filter.mp hs).1
      exact ⟨h.bpos he,h.size he,hd⟩
    · have hem : U = ∅ := eq_empty_of_forall_notMem fun b hb => by
        obtain ⟨hs,hd⟩ := mem_filter.mp hb
        have hp := Nat.minFac_prime hq.ne'
        exact hl ((h.away b (mem_filter.mp hs).1 _ hp ((Nat.minFac_dvd q).trans hd)).trans
          (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)))
      simp [hem]
  have h₂ : V.card * R^3 ≤ 4*(X/R^5+q) := by
    refine Approx.card_short_excl V t a q Q (R^3) (X/R^5)
      (by omega) ha hap hQ (pow_pos h.pos _) ?_
    intro b hb
    obtain ⟨hs,hd⟩ := mem_filter.mp hb
    obtain ⟨he,hw⟩ := mem_filter.mp hs
    exact ⟨h.size he,hd,hw⟩
  change C.card * R^3 ≤ 9*Q
  rw [←card_filter_add_card_filter_not (fun b => q ∣ b),add_mul]
  exact (Nat.add_le_add h₁ h₂).trans (by omega)

lemma drift_low (hb : b ∈ D) : X/b ≤ R^6 := by
  apply Nat.le_of_mul_le_mul_right _ (h.bpos hb)
  exact (Nat.div_mul_le_self _ _).trans ((h.lower b hb).trans_eq (Nat.mul_comm _ _))

lemma baseline (t : ZMod L) (a : ℤ) (hq : 1 < q) (hu : q ≤ Q)
    (ha : IsCoprime (q:ℤ) a)
    (hap : |(q:ℤ)*t.val-a*L| *(Q:ℤ) ≤ (L:ℤ))
    (hQ : 2 ≤ Q) (hQ' : Q*R^4 ≤ X) (hb : b ∈ D) :
    ‖(b:ℂ)⁻¹ * series X t 1‖ ≤ 3*(R:ℝ)^2 := by
  have hh : ¬ Approx.close t (3*Q) 1 := by
    intro he
    have hd : ¬q ∣ 1 := fun h => hq.ne' (Nat.eq_one_of_dvd_one h)
    have hs := Approx.residue_short t a q Q (3*Q) 1 ha hap hQ hd he
    have hg := Nat.mul_le_mul_right (3*Q)
      (Int.natAbs_pos.mpr (Approx.residue_ne t a q 1 ha hd))
    omega
  rw [norm_mul,norm_inv,Complex.norm_natCast,series_norm,inv_mul_le_iff₀
    (by exact_mod_cast h.bpos hb : (0:ℝ) < b)]
  apply (geom_far t (by omega) X _ hh).trans
  have hp : Q ≤ b*R^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h.pos 4)
    exact hQ'.trans ((h.lower b hb).trans_eq (by ring))
  exact_mod_cast ((Nat.mul_le_mul_left 3 hp).trans_eq (show 3*(b*R^2)=b*(3*R^2) by ring))

end Rough
end EG05.Fourier
end
