import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

noncomputable section
namespace EG05.Pack

private lemma combine {a b x y r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (h : a^2 ≤ r*x) (e : x+b^2 ≤ y) :
    (a+b)^2 ≤ (r+1)*y := by
  have ht : 2*a*b ≤ x+r*b^2 := by
    rcases hr.eq_or_lt with he|ht
    · subst r
      have : a = 0 := by nlinarith [sq_nonneg a]
      simp [this,hx]
    · apply le_of_mul_le_mul_left _ ht
      nlinarith only [h,sq_nonneg (a-r*b)]
  have g := mul_le_mul_of_nonneg_left e (show 0 ≤ r+1 by positivity)
  nlinarith only [g,h,ht]

variable {ι : Type*} (w : ι → ℝ) (R : ι → ι → Prop)

def load (S : Finset ι) (i : ι) : ℝ := ∑ j ∈ S.filter (R i), w j
def energy (S : Finset ι) : ℝ := ∑ i ∈ S, w i * load w R S i

lemma energy_nonneg (S : Finset ι) (hw : ∀ i, 0 ≤ w i) : 0 ≤ energy w R S :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun j _ => hw j)

lemma energy_step (S : Finset ι) (i : ι) (hw : ∀ i, 0 ≤ w i)
    (hmin : ∀ j ∈ S, load w R S i ≤ load w R S j) :
    energy w R (S \ S.filter (R i)) + (load w R S i)^2 ≤ energy w R S := by
  let A := S.filter (R i)
  have hA : A ⊆ S := filter_subset _ _
  unfold energy
  rw [← sum_sdiff hA]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hw j)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
      fun k _ _ => hw _
  · rw [sq]
    change (∑ j ∈ A, w j) * load w R S i ≤ _
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j (hA hj)) (hw j)

/-- Weighted greedy packing with the full incidence energy, including the diagonal. -/
theorem select (S : Finset ι) (hw : ∀ i, 0 ≤ w i)
    (hrefl : ∀ i, R i i) (hsym : ∀ i j, R i j → R j i) :
    ∃ T ⊆ S, (T : Set ι).Pairwise (fun i j => ¬ R i j) ∧
      (∑ i ∈ S, w i)^2 ≤ (T.card : ℝ) * energy w R S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|h
    · subst S
      exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨i,hi,hm⟩ := exists_min_image S (load w R S) h
    let A := S.filter (R i)
    have hA : A ⊆ S := filter_subset _ _
    have hiA : i ∈ A := mem_filter.mpr ⟨hi,hrefl _⟩
    obtain ⟨T,hT,hp,hc⟩ := ih (S \ A) (sdiff_ssubset hA ⟨i,hiA⟩)
    have hnot (j) (hj : j ∈ T) : ¬ R i j := fun hr =>
      (mem_sdiff.mp (hT hj)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hT hj)).1, hr⟩)
    refine ⟨insert i T, insert_subset hi (hT.trans sdiff_subset),?_,?_⟩
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl|hjj <;> rcases mem_insert.mp hk with rfl|hkk
      · exact (hne rfl).elim
      · exact hnot _ hkk
      · exact fun hr => hnot _ hjj (hsym _ _ hr)
      · exact hp hjj hkk hne
    · rw [card_insert_of_notMem (fun hiT => hnot _ hiT (hrefl _)),Nat.cast_add,Nat.cast_one,
        ← sum_sdiff hA]
      exact combine (energy_nonneg w R _ hw) (by positivity) hc (energy_step w R S i hw hm)

variable {α β : Type*} [Fintype α]

def meet (edge : ι → α → β) (i j : ι) := ∃ k l, edge i k = edge j l

lemma energy_le (S : Finset ι) (edge : ι → α → β) (hw : ∀ i, 0 ≤ w i)
    (A : α → ι → ι → Prop)
    (hA : ∀ i ∈ S, ∀ j ∈ S, meet edge i j → ∃ k, A k i j) :
    energy w (meet edge) S ≤ ∑ k, energy w (A k) S := by
  unfold energy
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  unfold load
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  by_cases h : meet edge i j
  · obtain ⟨k,hk⟩ := hA _ hi _ hj h
    rw [ite_eq_left h]
    refine le_trans ?_ (single_le_sum (f := fun l => if A l i j then w j else 0)
      (fun l _ => by split <;> simp [hw]) (mem_univ k))
    rw [ite_eq_left hk]
  · rw [ite_eq_right h]
    exact sum_nonneg fun l _ => by split <;> simp [hw]

end EG05.Pack
end
