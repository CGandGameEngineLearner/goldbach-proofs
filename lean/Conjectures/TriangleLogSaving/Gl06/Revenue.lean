import Conjectures.TriangleLogSaving.Gl06.ShapeLaw
import Conjectures.TriangleLogSaving.Gl06.Values

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown

theorem revenue {n N : ℕ} {E U : Finset ℕ} {v : V} (h : Dry N v U)
   (hc : (board v U).card = U.card + 9)
   (hh : ∀ x ∈ mainSet U, ∀ i, x+D v i ∈ mirror n (E ∩ Bset n) ∧
      (i ≠ 3 → x-D v i ∈ mirror n (E ∩ Bset n))) :
    let Z := board v U
    let r := (Z.card:ℝ)
    let g := fun i x => col Z (D v i) ((n:ℤ)-(x:ℕ))
    (∀ i : Fin 3, 19*r/10 ≤ ∑ x ∈ E ∩ Bset n, g i.castSucc x ∧
       (∑ x ∈ E ∩ Bset n, g i.castSucc x) ≤ 2*r) ∧
    9*r/10 ≤ ∑ x ∈ E ∩ Bset n, g 3 x := by
  intro Z r g
  have hm : mainSet U ⊆ Z := subset_trans subset_union_left (subset_insert _ _)
  have hr : r = U.card + 9 := by
    unfold r Z
    rw [hc]
    push_cast
    rfl
  have ht : (200:ℝ) ≤ U.card := by exact_mod_cast h.bigU
  have hh' (i : Fin 4) := colSum (n:=n) (E:=E ∩ Bset n) (Z:=Z) (D v i)
  constructor
  · intro i
    refine ⟨?_, (hh' i.castSucc).1⟩
    refine le_trans ?_ (((hh' i.castSucc).2 _ hm (fun x hx => (hh x hx _).1)).2
      (fun x hx => (hh x hx i.castSucc).2 (Fin.ne_of_val_ne (by change i.val ≠ 3; omega))))
    rw [mainCount]
    linarith
  · refine le_trans ?_ (((hh' 3).2 _ hm (fun x hx => (hh x hx _).1)).1)
    rw [mainCount]
    linarith

end SpanG
