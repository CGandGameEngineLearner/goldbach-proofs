import Conjectures.Goldbach.DswBreachCut.CommonFactor
import Conjectures.Goldbach.DswBreachCut.Cusp.Common

namespace BreachPort
open scoped Polynomial Classical
open Polynomial Finset OddTwin
open FruitG1.Collapse OddTwin.Char3ReflectionEngine
noncomputable section
namespace ShortProduct

variable {F : Type} [Field F] [Fintype F] {L d H B : ℕ} {N h : F[X]}

def pairs (F : Type) [Field F] [Fintype F] (L d : ℕ) (N h : F[X]) :
    Finset (V F L × M F d) :=
  univ.filter fun p => N ∣ p.1.val*p.2.val-h

def product (p : V F L × M F d) := p.1.val*p.2.val

omit [Fintype F] in
lemma small (p : V F L × M F d) : degree (product p) < ↑(L+d) := by
  by_cases hz : p.1.val = 0
  · simp only [product,hz,zero_mul,degree_zero]
    exact WithBot.bot_lt_coe _
  have ha := p.2.property.1.ne_zero
  have hd := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp p.1.property)
  rw [product,← natDegree_lt_iff_degree_lt (mul_ne_zero hz ha),natDegree_mul hz ha,
    p.2.property.2]
  omega

lemma image_bound (hn : N ≠ 0) (h : F[X]) :
    ((pairs F L d N h).image product).card ≤ Fintype.card F ^ (L+d-N.natDegree) := by
  let S := (pairs F L d N h).image product
  let f : F[X] → F[X] := fun A => X^(L+d)+A
  have hm (A : F[X]) (ha : A ∈ S.image f) : A.Monic ∧ A.natDegree = L+d := by
    obtain ⟨_,hh,rfl⟩ := mem_image.mp ha
    obtain ⟨p,_,rfl⟩ := mem_image.mp hh
    have ht : degree (product p) < degree ((X:F[X])^(L+d)) := by
      rw [degree_X_pow]
      exact small p
    exact ⟨(monic_X_pow _).add_of_left ht,
      (natDegree_add_eq_left_of_degree_lt ht).trans (natDegree_X_pow _)⟩
  refine (card_le_card_of_injOn f ?_ ?_).trans
    (DswBreach.common_fiber hm hn (isCoprime_one_right) (X^(L+d)+h))
  · intro A ha
    refine mem_filter.mpr ⟨mem_image_of_mem _ ha,?_⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    simp only [f,one_mul,add_sub_add_left_eq_sub]
    exact (mem_filter.mp hp).2
  · exact (add_right_injective (X^(L+d):F[X])).injOn

theorem card_bound (hn : N ≠ 0) (hh : ¬ N ∣ h) (hb : lossAt F (L+d) B) :
    (pairs F L d N h).card ≤ Fintype.card F ^ (L+d-N.natDegree) * B := by
  let S := pairs F L d N h
  have hf (A : F[X]) (ha : A ∈ S.image product) :
      (S.filter (fun p => product p = A)).card ≤ B := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    have hne : product p ≠ 0 := by
      intro hz
      have hc : N ∣ product p - h := (mem_filter.mp hp).2
      rw [hz,zero_sub,dvd_neg] at hc
      exact hh hc
    have ht := (natDegree_lt_iff_degree_lt hne).mpr (small p)
    refine (card_le_card_of_injOn (fun x => x.2.val) ?_ ?_).trans
      (hb _ hne ht.le)
    · intro x hx
      rw [← (mem_filter.mp hx).2] at hne ⊢
      exact (mem_monicDivisors_iff hne).mpr ⟨x.2.property.1,dvd_mul_left _ _⟩
    · intro x hx y hy e
      have eq : x.1.val*x.2.val = y.1.val*y.2.val :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      change x.2.val = y.2.val at e
      rw [e] at eq
      exact Prod.ext (Subtype.ext (mul_right_cancel₀ y.2.property.1.ne_zero eq)) (Subtype.ext e)
  have hm : ∀ x ∈ S, product x ∈ S.image product := fun _ hx => mem_image_of_mem product hx
  have hsum := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hsum
  change S.card ≤ _
  rw [← hsum]
  apply (sum_le_sum hf).trans
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (image_bound hn _)

end ShortProduct
end
end BreachPort
