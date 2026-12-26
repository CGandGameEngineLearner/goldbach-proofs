import Conjectures.TriangleLogSaving.Pa05.Dim.Base
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Pi

/- SPDX-License-Identifier: Apache-2.0
   The pivot of the first support is absent from every later support.
   Restricting to the kernel of that coordinate strictly drops dimension.
   Conversely, coordinates that determine every vector give a rank bound. -/
namespace CollisionSpan
open XFour Finset

def realizes (G : Submodule ℝ V) (T : Finset ℕ) : Prop :=
  ∃ v ∈ G, ∀ i : Fin 181, v i ≠ 0 ↔ i.val ∈ T

def triangular (f : ℕ → Finset ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (k,i) :: l => i < 181 ∧ i ∈ f k ∧ (∀ q ∈ l, i ∉ f q.1) ∧ triangular f l

def triangularDec (f : ℕ → Finset ℕ) : (l : List (ℕ × ℕ)) → Decidable (triangular f l)
  | [] => isTrue trivial
  | (k,i) :: l => by
    letI : Decidable (triangular f l) := triangularDec f l
    rw [triangular]
    infer_instance

instance (f : ℕ → Finset ℕ) (l : List (ℕ × ℕ)) : Decidable (triangular f l) :=
  triangularDec f l

theorem tri_lower (G : Submodule ℝ V) (f : ℕ → Finset ℕ) (l : List (ℕ × ℕ))
    (check : triangular f l) (ok : ∀ x ∈ l, realizes G (f x.1)) :
    l.length ≤ Module.finrank ℝ G := by
  induction l generalizing G with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨k,i⟩ := a
    rw [triangular] at check
    obtain ⟨hi,mem,later,rest⟩ := check
    let p : Fin 181 := ⟨i,hi⟩
    let ev : V →ₗ[ℝ] ℝ := LinearMap.proj p
    let W : Submodule ℝ V := G ⊓ LinearMap.ker ev
    have lt : W < G := by
      apply lt_of_le_not_ge inf_le_left
      intro le
      obtain ⟨v,hv,hs⟩ := ok (k,i) List.mem_cons_self
      have hw : v ∈ W := le hv
      have hzero : v p = 0 := LinearMap.mem_ker.mp hw.2
      exact (hs p).mpr mem hzero
    have tails : ∀ q ∈ l, realizes W (f q.1) := by
      intro q hq
      obtain ⟨v,hv,hs⟩ := ok q (List.mem_cons_of_mem _ hq)
      have hz : v p = 0 := by_contra fun hn => later q hq ((hs p).mp hn)
      exact ⟨v,⟨hv,LinearMap.mem_ker.mpr hz⟩,hs⟩
    rw [List.length_cons]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih W rest tails)
      (Submodule.finrank_lt_finrank_of_lt lt))

theorem rank_upper (G : Submodule ℝ V) (T : Finset ℕ) (ht : T ⊆ I)
    (h : ∀ v ∈ G, (∀ i : Fin 181, i.val ∈ T → v i = 0) → v = 0) :
    Module.finrank ℝ G ≤ T.card := by
  let ev : G →ₗ[ℝ] (↥T → ℝ) :=
    { toFun := fun w i => w.val ⟨i.val,mem_range.mp (ht i.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective ev := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (G.sub_mem x.property y.property)
    intro i hit
    rw [Pi.sub_apply,sub_eq_zero]
    exact congrFun eq ⟨i.val,hit⟩
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective hi)

end CollisionSpan
