import Mathlib

namespace History726
open Finset

variable {k m n : ℕ}

def sw (x y : Fin m → Fin k) :=
  ((List.finRange m).map fun i => Equiv.swap (x i) (y i)).prod

lemma sw_append (x y : Fin m → Fin k) (a b : Fin n → Fin k) :
    sw (Fin.append x a) (Fin.append y b) = sw x y * sw a b := by
  unfold sw
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_add, List.prod_append]
  simp

lemma sw_rev (x y : Fin m → Fin k) :
    sw (x ∘ Fin.rev) (y ∘ Fin.rev) = (sw x y)⁻¹ := by
  unfold sw
  rw [List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  simp [Fin.rev, Function.comp_def, Nat.sub_sub, add_comm i]

theorem pairedSwaps (x y : Fin m → Fin k) (a b : Fin n → Fin k)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (h : ∀ i j, x i ≠ a j ∧ x i ≠ b j ∧ y i ≠ a j ∧ y i ≠ b j) :
    ∃ u v : Fin (m+n) → Fin k, Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (sw x y)⁻¹ * sw a b = sw u v := by
  refine ⟨Fin.append (x ∘ Fin.rev) a, Fin.append (y ∘ Fin.rev) b,
    Fin.append_injective_iff.mpr ⟨hx.comp Fin.rev_injective,ha,fun i j => (h i.rev j).1⟩,
    Fin.append_injective_iff.mpr ⟨hy.comp Fin.rev_injective,hb,fun i j => (h i.rev j).2.2.2⟩,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [Fin.append_left,
      Fin.append_right,Function.comp_apply]
    · exact hxy _ _
    · exact (h _ _).2.1
    · exact (h _ _).2.2.1.symm
    · exact hab _ _
  · rw [sw_append,sw_rev]

lemma sumCat {R X : Type} [AddCommMonoid R] (f : X → R)
    (e : Fin m → X) (e' : Fin n → X) :
    (∑ i : Fin (m+n), f (Fin.append e e' i)) =
    (∑ i : Fin m, f (e i)) + (∑ i : Fin n, f (e' i)) := by
  rw [Fin.sum_univ_add]
  simp

lemma cardCat {X : Type} (p : X → Prop) [DecidablePred p]
    (e : Fin m → X) (e' : Fin n → X) :
    (univ.filter (fun i => p (Fin.append e e' i))).card =
    (univ.filter (fun i => p (e i))).card + (univ.filter (fun i => p (e' i))).card := by
  simpa only [Finset.sum_boole, Nat.cast_id] using sumCat (fun x => if p x then (1:ℕ) else 0) e e'

end History726
