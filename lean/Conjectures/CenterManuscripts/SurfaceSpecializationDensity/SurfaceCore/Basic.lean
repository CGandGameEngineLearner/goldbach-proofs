import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Statement

/-!
Basic facts on the Vieta involutions and word actions.
-/

namespace SurfaceCore

section Ring

variable {R : Type*} [CommRing R] (K a b c : R)

@[simp] theorem vieta_zero_apply (p : Fin 3 → R) :
    vieta K a b c 0 p = ![K * p 1 * p 2 + a - p 0, p 1, p 2] := by
  funext j; fin_cases j <;> simp [vieta]

@[simp] theorem vieta_one_apply (p : Fin 3 → R) :
    vieta K a b c 1 p = ![p 0, K * p 0 * p 2 + b - p 1, p 2] := by
  funext j; fin_cases j <;> simp [vieta]

@[simp] theorem vieta_two_apply (p : Fin 3 → R) :
    vieta K a b c 2 p = ![p 0, p 1, K * p 0 * p 1 + c - p 2] := by
  funext j; fin_cases j <;> simp [vieta]

theorem vieta_vieta (i : Fin 3) (p : Fin 3 → R) :
    vieta K a b c i (vieta K a b c i p) = p := by
  funext j
  fin_cases i <;> fin_cases j <;> simp

theorem cub_vieta (i : Fin 3) (p : Fin 3 → R) :
    cub K a b c (vieta K a b c i p) = cub K a b c p := by
  fin_cases i <;> simp [cub] <;> ring

@[simp] theorem act_nil (p : Fin 3 → R) : act K a b c [] p = p := rfl

@[simp] theorem act_cons (i : Fin 3) (w : List (Fin 3)) (p : Fin 3 → R) :
    act K a b c (i :: w) p = vieta K a b c i (act K a b c w p) := rfl

theorem act_append (w₁ w₂ : List (Fin 3)) (p : Fin 3 → R) :
    act K a b c (w₁ ++ w₂) p = act K a b c w₁ (act K a b c w₂ p) := by
  simp [act, List.foldr_append]

theorem cub_act (w : List (Fin 3)) (p : Fin 3 → R) :
    cub K a b c (act K a b c w p) = cub K a b c p := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons, cub_vieta, ih]

/-- The reversed word undoes a word. -/
theorem act_reverse_act (w : List (Fin 3)) (p : Fin 3 → R) :
    act K a b c w.reverse (act K a b c w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, act_append, act_cons]
    simp only [act_cons, act_nil]
    rw [vieta_vieta, ih]

theorem act_act_reverse (w : List (Fin 3)) (p : Fin 3 → R) :
    act K a b c w (act K a b c w.reverse p) = p := by
  have := act_reverse_act K a b c w.reverse p
  rwa [List.reverse_reverse] at this

end Ring

section Hom

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (K a b c : R)

theorem vieta_map (i : Fin 3) (p : Fin 3 → R) :
    (fun j => φ (vieta K a b c i p j)) = vieta (φ K) (φ a) (φ b) (φ c) i (fun j => φ (p j)) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp

theorem act_map (w : List (Fin 3)) (p : Fin 3 → R) :
    (fun j => φ (act K a b c w p j)) = act (φ K) (φ a) (φ b) (φ c) w (fun j => φ (p j)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [act_cons, act_cons, vieta_map, ih]

theorem cub_map (p : Fin 3 → R) :
    φ (cub K a b c p) = cub (φ K) (φ a) (φ b) (φ c) (fun j => φ (p j)) := by
  simp [cub]

end Hom

/-- Reduced words: the empty word and singletons. -/
theorem reduced_nil : Reduced [] := by
  intro i h; simp at h

theorem reduced_singleton (i : Fin 3) : Reduced [i] := by
  intro j h; simp at h

theorem reduced_cons {i : Fin 3} {w : List (Fin 3)} (hw : Reduced w)
    (hi : ∀ h : 0 < w.length, i ≠ w[0]) : Reduced (i :: w) := by
  intro j hj
  rcases j with _ | j
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact hi (by simp at hj; omega)
  · simp only [List.getElem_cons_succ]
    exact hw j (by simp at hj; omega)

theorem reduced_tail {i : Fin 3} {w : List (Fin 3)} (hw : Reduced (i :: w)) : Reduced w := by
  intro j hj
  have := hw (j + 1) (by simp; omega)
  simpa using this

end SurfaceCore
