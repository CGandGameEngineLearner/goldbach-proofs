import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Moment

/- Fourth moments of Walsh polynomials and of their arbitrary initial segments. -/

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical
variable {E : Type} [Fintype E]

lemma average_const (q : E → ℝ) (b : ℝ) : probE q (fun _ => b) = b := by
  simpa only [mul_one,probE_one] using probE_const_mul q b (fun _ => 1)

lemma average_congr (q : E → ℝ) {f g : (E → Bool) → ℝ} (h : ∀ w, f w = g w) :
    probE q f = probE q g := congrArg _ (funext h)

lemma average_cs {q : E → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (f g : (E → Bool) → ℝ) :
    (probE q (fun w => f w * g w)) ^ 2 ≤
      probE q (fun w => f w ^ 2) * probE q (fun w => g w ^ 2) := by
  let a := probE q (fun w => f w ^ 2)
  let b := probE q (fun w => f w * g w)
  let c := probE q (fun w => g w ^ 2)
  have h (u v : ℝ) : 0 ≤ u^2 * a + (2*u*v*b + v^2*c) := by
    unfold a b c
    rw [←probE_const_mul,←probE_const_mul,←probE_const_mul,←probE_add,←probE_add]
    exact probE_nonneg hq (fun w => by nlinarith only [sq_nonneg (u*f w + v*g w)])
  change b^2 ≤ a*c
  have ha : 0 ≤ a := probE_nonneg hq (fun _ => sq_nonneg _)
  rcases ha.eq_or_lt with hz|hp
  · have ht := h (-(c+1)) b
    rw [←hz] at ht ⊢
    have hc : 0 ≤ c := probE_nonneg hq (fun _ => sq_nonneg _)
    nlinarith only [ht,mul_nonneg (sq_nonneg b) hc]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h b (-a)]

def coin (_ : E) : ℝ := 1/2
omit [Fintype E] in
lemma coin_ok (i : E) : 0 ≤ coin i ∧ coin i ≤ 1 := by norm_num [coin]

def sig (w : E → Bool) (i : E) : ℝ := if w i then 1 else -1
omit [Fintype E] in
lemma sig_sq (w : E → Bool) (i : E) : sig w i ^ 2 = 1 := by
  unfold sig; split <;> norm_num

def syn (S : Finset (Finset E)) (c : Finset E → ℝ) (w : E → Bool) :=
  ∑ J ∈ S, c J * ∏ i ∈ J, sig w i

def flipBit (i : E) (w : E → Bool) : E → Bool := fun j => if j = i then !(w j) else w j

lemma flip_invariant (i : E) (f : (E → Bool) → ℝ) :
    probE coin (fun w => f (flipBit i w)) = probE coin f := by
  have id2 : Function.Involutive (flipBit i) := by
    intro w; funext j; by_cases h : j = i <;> simp [flipBit,h]
  have constant (w : E → Bool) (j : E) :
      (if w j then coin j else 1-coin j) = (1/2:ℝ) := by split <;> norm_num [coin]
  simp only [probE,constant]
  exact Equiv.sum_comp (id2.toPerm) (fun w => (∏ _j : E, (1/2:ℝ)) * f w)

lemma split_moment (i : E) (f g : (E → Bool) → ℝ)
    (hf : ∀ w, f (flipBit i w) = f w) (hg : ∀ w, g (flipBit i w) = -g w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfl : probE coin (fun w => (f w)^4) ≤ a^2)
    (hgl : probE coin (fun w => (g w)^4) ≤ b^2) :
    probE coin (fun w => (f w + g w)^4) ≤ (a+3*b)^2 := by
  have hcs := average_cs coin_ok (fun w => f w ^ 2) (fun w => g w ^ 2)
  simp only [←pow_mul,show 2*2=4 by decide] at hcs
  have hfg : probE coin (fun w => f w ^ 2 * g w ^ 2) ≤ a*b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    exact hcs.trans (mul_le_mul hfl hgl
      (probE_nonneg coin_ok (fun _ => by positivity)) (by positivity))
  have he := flip_invariant i (fun w => (f w + g w) ^ 4)
  simp only [hf,hg] at he
  have hd : 2 * probE coin (fun w => (f w + g w)^4) =
      2 * probE coin (fun w => f w ^ 4) +
        (12 * probE coin (fun w => f w ^ 2 * g w ^ 2) +
        2 * probE coin (fun w => g w ^ 4)) := by
    rw [two_mul]
    conv_lhs => lhs; rw [←he]
    rw [←probE_add, ←probE_const_mul,←probE_const_mul,←probE_const_mul,←probE_add,←probE_add]
    apply average_congr; intro w; ring
  nlinarith only [hd,hfg,hfl,hgl,sq_nonneg b]

lemma syn_moment {l : ℕ} (S : Finset (Finset E)) (c : Finset E → ℝ)
    (hS : ∀ J ∈ S, J.card = l) (hc : ∀ J ∈ S, |c J| ≤ 1)
    (V : Finset E) (hV : ∀ J ∈ S, V ⊆ J) :
    probE coin (fun w => syn S c w ^ 4) ≤ ((3:ℝ)^(l-V.card)*S.card)^2 := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    by_cases ht : 1 < S.card
    · obtain ⟨A,B,hA,hB,hn⟩ := one_lt_card_iff.mp ht
      have hns : ¬ A ⊆ B := fun h => hn (eq_of_subset_of_card_le h ((hS _ hB).trans (hS _ hA).symm).le)
      obtain ⟨i,hi,hi'⟩ := not_subset.mp hns
      let S₀ := S.filter (fun J => i ∉ J)
      let S₁ := S.filter (fun J => i ∈ J)
      have z : S₀ ⊂ S :=
        ⟨filter_subset _ _,fun h => (mem_filter.mp (h hA)).2 hi⟩
      have o : S₁ ⊂ S :=
        ⟨filter_subset _ _,fun h => hi' (mem_filter.mp (h hB)).2⟩
      have h₀ := ih S₀ z (fun J h => hS J (z.1 h)) (fun J h => hc J (z.1 h)) V
        (fun J h => hV J (z.1 h))
      have h₁ := ih S₁ o (fun J h => hS J (o.1 h)) (fun J h => hc J (o.1 h)) (insert i V)
        (fun J h => insert_subset (mem_filter.mp h).2 (hV J (o.1 h)))
      have hz (w : E → Bool) : syn S₀ c (flipBit i w) = syn S₀ c w := by
        refine sum_congr rfl fun J hJ => congrArg _ (prod_congr rfl fun j hj => ?_)
        have hne : j ≠ i := by rintro rfl; exact (mem_filter.mp hJ).2 hj
        simp [sig,flipBit,hne]
      have ho (w : E → Bool) : syn S₁ c (flipBit i w) = -syn S₁ c w := by
        unfold syn
        rw [←sum_neg_distrib]
        refine sum_congr rfl fun J hJ => ?_
        have hm := (mem_filter.mp hJ).2
        have hs : (∏ j ∈ J.erase i, sig (flipBit i w) j) = ∏ j ∈ J.erase i, sig w j :=
          prod_congr rfl fun j hj => by simp [sig,flipBit,(mem_erase.mp hj).1]
        rw [←mul_prod_erase _ _ hm,←mul_prod_erase _ (sig w) hm,hs]
        have hiw : sig (flipBit i w) i = -sig w i := by cases h : w i <;> simp [sig,flipBit,h]
        rw [hiw]; ring
      have hs : ∀ w, syn S c w = syn S₀ c w + syn S₁ c w := fun w =>
        (sum_filter_add_sum_filter_not S (fun J => i ∈ J)
          (fun J => c J * ∏ i ∈ J, sig w i)).symm.trans (add_comm _ _)
      simp only [hs]
      have hnV : i ∉ V := fun he => hi' (hV B hB he)
      have hv := card_le_card (insert_subset hi (hV A hA))
      rw [hS _ hA,card_insert_of_notMem hnV] at hv
      refine (split_moment i _ _ hz ho (by positivity) (by positivity) h₀ h₁).trans_eq ?_
      have hcard : S₀.card + S₁.card = S.card := by
        rw [add_comm]; exact card_filter_add_card_filter_not _
      rw [card_insert_of_notMem hnV, ←mul_assoc 3, ←pow_succ',
        show l-(V.card+1)+1=l-V.card by omega, ←mul_add, ←Nat.cast_add, hcard]
    · have hs0 : S.card = 0 ∨ S.card = 1 := by omega
      rcases hs0 with h0|h1
      · rw [card_eq_zero.mp h0]
        simp [syn,average_const]
      obtain ⟨J,rfl⟩ := card_eq_one.mp h1
      have hc' := hc J (mem_singleton_self _)
      have hx : ∀ w, syn {J} c w ^ 4 ≤ 1 := by
        intro w
        rw [syn,sum_singleton,mul_pow,←prod_pow]
        have h : (∏ i ∈ J, sig w i ^ 4) = 1 := prod_eq_one fun i _ => by
          rw [show 4 = 2*2 by decide,pow_mul,sig_sq,one_pow]
        rw [h,mul_one,←abs_of_nonneg (show 0 ≤ c J ^ 4 by positivity),abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hc'
      refine (probE_mono coin_ok hx).trans ?_
      rw [average_const,card_singleton,Nat.cast_one,mul_one]
      exact one_le_pow₀ (one_le_pow₀ (by norm_num))
end Quarter
