import Mathlib

open Finset

namespace Sampling

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] [Fintype V]

lemma containing (B : Finset V) (n : ℕ) (h : B.card ≤ n) (r : ℝ) :
    (∑ X ∈ (univ : Finset V).powersetCard n, if B ⊆ X then r else 0) =
      r * (Fintype.card V - B.card).choose (n-B.card) := by
  have c : ((univ.powersetCard n).filter fun X => B ⊆ X).card =
      ((univ \ B).powersetCard (n - B.card)).card := by
    refine card_bij' (fun X _ => X \ B) (fun Y _ => B ∪ Y) ?_ ?_ ?_ ?_
    · intro X hx
      obtain ⟨hx,s⟩ := mem_filter.mp hx
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
        by rw [card_sdiff_of_subset s,(mem_powersetCard.mp hx).2]⟩
    · intro Y hy
      obtain ⟨hy,cy⟩ := mem_powersetCard.mp hy
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_union_of_disjoint (subset_sdiff.mp hy).2.symm,cy];omega⟩,
        subset_union_left⟩
    · exact fun _ h => union_sdiff_of_subset (mem_filter.mp h).2
    · exact fun _ h => union_sdiff_cancel_left (subset_sdiff.mp (mem_powersetCard.mp h).1).2.symm
  rw [← sum_filter,sum_const,c,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,nsmul_eq_mul,mul_comm]

/-- Second moment of weighted sampling without replacement, with a
distinguished point required. -/
theorem loss (A : Finset ι) (w : ι → ℝ) (x : V) (f : ι → V)
    (hi : Set.InjOn f A) (out : ∀ a ∈ A, x ≠ f a) (k : ℕ) :
    let Q := ∑ i ∈ A, w i ^ 2
    let m := Fintype.card V
    (∑ X ∈ (univ : Finset V).powersetCard (k+3),
      if x ∈ X then (∑ i ∈ A, if f i ∈ X then w i else 0)^2 else 0) =
      Q * (m-2).choose (k+1) + ((∑ i ∈ A, w i)^2-Q) * (m-3).choose k := by
  intro Q m
  let c : ℝ := (m-2).choose (k+1)
  let d : ℝ := (m-3).choose k
  have exp (X : Finset V) :
      (if x ∈ X then (∑ i ∈ A, if f i ∈ X then w i else 0)^2 else 0) =
        ∑ a ∈ A, ∑ b ∈ A, if ({x,f a,f b} : Finset V) ⊆ X then w a*w b else 0 := by
    by_cases e : x ∈ X
    · rw [ite_eq_left e,sq,sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases h : f a ∈ X <;> by_cases j : f b ∈ X <;> simp [insert_subset_iff,e,h,j]
    simp [insert_subset_iff,e]
  simp_rw [exp]
  rw [sum_comm]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, (w a*w b*d + if a = b then w a^2*(c-d) else 0) := by
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      by_cases eq : a = b
      · subst b
        have ca : ({x,f a} : Finset V).card = 2 := by simp [out a ha]
        rw [insert_eq_of_mem (mem_singleton_self (f a)),containing _ _ (by omega),ca,ite_eq_left rfl]
        change w a*w a*c = _
        ring
      have ab : f a ≠ f b := fun e => eq (hi ha hb e)
      have ca : ({x,f a,f b} : Finset V).card = 3 := by simp [out a ha,out b hb,ab]
      rw [containing _ _ (by omega),ca,ite_eq_right eq,add_zero]
      rfl
    _ = _ := by
      simp_rw [sum_add_distrib,sum_ite_eq,← sum_mul]
      have h (a) (ha : a ∈ A) : (if a ∈ A then w a ^ 2 * (c-d) else 0) =
          w a ^ 2 * (c-d) := by rw [ite_eq_left ha]
      rw [sum_congr rfl h,← sum_mul,← sum_mul_sum]
      unfold Q c d
      ring
end Sampling

theorem Conjectures.Erdos.Hgt2AffineColumnLoss : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (S : Finset F)
  (w : F → ℝ) (k : ℕ),
  let A := S.erase 0
  let m := Fintype.card F
  let loss := fun (X : Finset F) (x y : F) =>
    ∑ a ∈ A, if x-y/a ∈ X then w a else 0
  let P := ∑ a ∈ A, w a
  let Q := ∑ a ∈ A, (w a)^2
  (∑ X ∈ (Finset.univ : Finset F).powersetCard (k+3), ∑ x ∈ X,
     ∑ y ∈ (Finset.univ : Finset F).erase 0, (loss X x y)^2) =
    (m:ℝ) * (m-1:ℕ) * (Q * (m-2).choose (k+1) + (P^2-Q) * (m-3).choose k)) := by
  intro F _ _ _ S w k A m loss P Q
  let z := Q * (↑((m-2).choose (k+1)) : ℝ) + (P^2-Q) * (m-3).choose k
  have e (X : Finset F) : (∑ x ∈ X, ∑ y ∈ univ.erase (0 : F), (loss X x y)^2) =
      ∑ x : F, ∑ y ∈ univ.erase (0 : F), if x ∈ X then (loss X x y)^2 else 0 := by
    simp_rw [← ite_sum_zero]
    rw [sum_ite_mem,univ_inter]
  simp_rw [e]
  rw [sum_comm]
  have b (x y : F) (hy : y ∈ univ.erase (0 : F)) :
      (∑ X ∈ (univ : Finset F).powersetCard (k+3),
        if x ∈ X then (loss X x y)^2 else 0) = z := by
    have ny := (mem_erase.mp hy).1
    apply Sampling.loss A w x (fun a => x-y/a)
    · intro a _ b _ he
      simp only [sub_right_inj,div_eq_mul_inv] at he
      exact inv_injective (mul_left_cancel₀ ny he)
    · intro a ha
      exact fun he => div_ne_zero ny (mem_erase.mp ha).1 (by linear_combination he)
  have hx (x : F) : (∑ X ∈ (univ : Finset F).powersetCard (k+3),
      ∑ y ∈ univ.erase (0 : F), if x ∈ X then (loss X x y)^2 else 0) = ↑(m-1) * z := by
    rw [sum_comm,sum_congr rfl (b x),sum_const,card_erase_of_mem (mem_univ _),
      card_univ,nsmul_eq_mul]
  simp_rw [hx]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
