import Mathlib

namespace DswBreach

open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

/- Subtract two congruences before counting the free coefficients.
   This also covers a common modulus longer than the monic layer. -/
theorem common_fiber {S : Finset K[X]} {n : ℕ} {D B : K[X]}
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree = n) (hD : D ≠ 0)
    (hc : IsCoprime D B) (h : K[X]) :
    (S.filter fun E => D ∣ B*E-h).card ≤ (Fintype.card K) ^ (n-D.natDegree) := by
  let A := S.filter fun E => D ∣ B*E-h
  by_cases hA : A.Nonempty
  · obtain ⟨E, he⟩ := hA
    obtain ⟨heS, heD⟩ := mem_filter.mp he
    obtain ⟨heM, heN⟩ := hS E heS
    have recov (F : A) : D * ((F.val-E) / D) = F.val-E := by
      apply EuclideanDomain.mul_div_cancel' hD
      apply hc.dvd_of_dvd_mul_left
      rw [mul_sub, ← sub_sub_sub_cancel_right (B*F.val) (B*E) h]
      exact dvd_sub (mem_filter.mp F.property).2 heD
    have low (F : A) : (F.val-E) / D ∈ degreeLT K (n-D.natDegree) := by
      rw [mem_degreeLT]
      by_cases hz : (F.val-E) / D = 0
      · rw [hz, degree_zero]
        exact WithBot.bot_lt_coe _
      obtain ⟨hm, hn⟩ := hS F.val (mem_filter.mp F.property).1
      have h₁ : F.val.degree = n := (degree_eq_natDegree hm.ne_zero).trans (by rw [hn])
      have h₂ : E.degree = n := (degree_eq_natDegree heM.ne_zero).trans (by rw [heN])
      have ht := degree_sub_lt_left (h₁.trans h₂.symm) hm.ne_zero (hm.trans heM.symm)
      rw [h₁, ← recov F, degree_eq_natDegree (mul_ne_zero hD hz),
        natDegree_mul hD hz, Nat.cast_lt] at ht
      rw [← natDegree_lt_iff_degree_lt hz]
      omega
    let f : A → Fin (n-D.natDegree) → K :=
      fun F => degreeLTEquiv K _ ⟨_, low F⟩
    have hi : Function.Injective f := by
      intro F G e
      have heq : (F.val-E)/D = (G.val-E)/D :=
        congrArg Subtype.val ((degreeLTEquiv K _).injective e)
      have hfg := congrArg (fun x => D*x) heq
      rw [recov, recov] at hfg
      exact Subtype.ext (sub_left_inj.mp hfg)
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, A] using
      Fintype.card_le_of_injective f hi
  · change A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hA, card_empty]
    exact Nat.zero_le _

noncomputable def divisorsIn (D : Finset K[X]) (x : K[X]) : Finset K[X] :=
  D.filter fun P => P ∣ x

theorem pair_fiber {S P : Finset K[X]} {n L : ℕ} {D B h : K[X]}
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree = n) (hD : D ≠ 0)
    (hc : IsCoprime D B) (hP : ∀ E ∈ S, (divisorsIn P (B*E-h)).card ≤ L) :
    (∑ E ∈ S.filter (fun x => D ∣ B*x-h), (divisorsIn P (B*E-h)).card) ≤
      (Fintype.card K) ^ (n-D.natDegree) * L := by
  refine le_trans (sum_le_sum (fun i hi => hP i (mem_filter.mp hi).1)) ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right L (common_fiber hS hD hc h)

end DswBreach
