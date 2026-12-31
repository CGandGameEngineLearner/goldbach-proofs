import Conjectures.TriangleLogSaving.Gq10.Proto

-- Inspired by our GQ05 Fees and earlier GL06. All four translations share one sorted table.
open Finset
noncomputable section
namespace DenseQ

def toll (i : Fin 7) : ℕ := ![10,10,10,10,10,25,19] i

private def selected := (univ : Finset K).filter fun k =>
  k.2.val < 3 ∨ (k.1.val < 4 ∧ k.2.val = k.1.val+3)

private lemma chosen_eq : chosen = selected := by
  ext k
  simp [chosen, selected, sharp]

theorem cheap (i : Fin 7) : toll i ≤ 29 ∧ toll i + (towers i ∩ chosen).card = charge i := by
  rw [chosen_eq]
  fin_cases i <;> decide +kernel

private def shiftId (j : Fin 10) : Fin 4 := ![0,0,0,0,0,0,1,2,0,3] j

private def ranks (b : Fin 4) (j : Fin 10) : Fin 34 :=
  ![![30,4,0,14,15,17,21,13,11,8],
    ![31,5,1,15,16,18,22,14,12,9],
    ![32,6,2,18,19,20,23,17,15,10],
    ![33,7,3,26,27,28,29,25,24,21]] b j

private def code (k : K) := ranks (shiftId k.1) k.2

private def entries (v : V) (a : Fin 34) : ℤ :=
  ![-H v,
    D v 1 + (-H v),
    D v 1 + D v 2 + (-H v),
    2 * D v 3 + (-H v),
    -S v,
    D v 1 + (-S v),
    D v 1 + D v 2 + (-S v),
    2 * D v 3 + (-S v),
    -D v 3,
    D v 1 + (-D v 3),
    D v 1 + D v 2 + (-D v 3),
    -D v 2,
    D v 1 + (-D v 2),
    -D v 1,
    0,
    D v 1,
    D v 1 + (D v 1),
    D v 2,
    D v 1 + (D v 2),
    D v 1 + D v 2 + (D v 1),
    D v 1 + D v 2 + (D v 2),
    D v 3,
    D v 1 + (D v 3),
    D v 1 + D v 2 + (D v 3),
    2 * D v 3 + (-D v 2),
    2 * D v 3 + (-D v 1),
    2 * D v 3,
    2 * D v 3 + (D v 1),
    2 * D v 3 + (D v 2),
    2 * D v 3 + (D v 3),
    S v,
    D v 1 + (S v),
    D v 1 + D v 2 + (S v),
    2 * D v 3 + (S v)] a

private lemma sorted {N : ℕ} {v : V} (h : RangeData N v) : StrictMono (entries v) := by
  have := h.hh
  have := h.ss
  have := h.ds
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> simp [entries] <;> omega

private lemma locate (v : V) : loc v = entries v ∘ code := by
  let shift : Fin 4 → ℤ := ![0,D v 1,D v 1 + D v 2,2 * D v 3]
  have hx (j : Fin 10) : extra v j = shift (shiftId j) := by fin_cases j <;> rfl
  have eq (b : Fin 4) (j : Fin 10) : shift b + tag v j = entries v (ranks b j) := by
    fin_cases b <;> fin_cases j <;> simp [shift, tag, entries, ranks]
    omega
  funext k
  exact (congrArg (· + tag v k.2) (hx k.1)).trans (eq _ _)

private lemma counts (i : Fin 7) :
    ((towers i).image code).card = toll i ∧
    ((selected.filter (fun k => groupOf k.1 = i)).image code).card + toll i = charge i := by
  fin_cases i <;> decide +kernel

theorem tally {N : ℕ} {v : V} (h : RangeData N v) (i : Fin 7) :
    (gs v i).card = toll i ∧ (fs v i).card + toll i = charge i := by
  rw [gs, fs, chosen_eq, locate, ← image_image, ← image_image,
    card_image_of_injective _ (sorted h).injective,
    card_image_of_injective _ (sorted h).injective]
  exact counts i

end DenseQ
