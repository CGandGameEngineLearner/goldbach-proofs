import Mathlib
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Statement
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.Density

/-!
# Words of Vieta involutions

* `exists_reduced` : every word acts like a reduced word.
* `pos_reduced` : from a positive seed with (growth24), every reduced word gives a
  positive integer point whose last changed coordinate is the strict maximum.
-/

namespace SurfaceSpecializationDensity

open SurfaceCore (act Reduced)

section ring

variable {R : Type*} [CommRing R] (K a b c : R)

theorem vieta_core (i : Fin 3) (p : Fin 3 → R) : SurfaceCore.vieta K a b c i p = vieta K a b c i p :=
  rfl

theorem cub_core (p : Fin 3 → R) : SurfaceCore.cub K a b c p = mk K a b c p := rfl

theorem act_nil' (p : Fin 3 → R) : act K a b c [] p = p := rfl

theorem act_cons' (i : Fin 3) (w : List (Fin 3)) (p : Fin 3 → R) :
    act K a b c (i :: w) p = vieta K a b c i (act K a b c w p) := rfl

theorem act_map' {S : Type*} [CommRing S] (φ : R →+* S) (w : List (Fin 3)) (p : Fin 3 → R) :
    (fun j => φ (act K a b c w p j)) = act (φ K) (φ a) (φ b) (φ c) w (fun j => φ (p j)) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons', act_cons', vieta_map, ih]

theorem mk_act (w : List (Fin 3)) (p : Fin 3 → R) : mk K a b c (act K a b c w p) = mk K a b c p := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [act_cons', mk_vieta, ih]

theorem vieta_ne (i k : Fin 3) (h : k ≠ i) (p : Fin 3 → R) : vieta K a b c i p k = p k := by
  simp [vieta, h]

end ring

theorem reduced_nil' : Reduced [] := by
  intro k hk
  simp at hk

theorem reduced_single (i : Fin 3) : Reduced [i] := by
  intro k hk
  simp at hk

theorem reduced_tail' {i : Fin 3} {w : List (Fin 3)} (h : Reduced (i :: w)) : Reduced w := by
  intro k hk
  have := h (k + 1) (by simp; omega)
  simpa using this

theorem reduced_cons' {i j : Fin 3} {w : List (Fin 3)} (h : Reduced (j :: w)) (hij : i ≠ j) :
    Reduced (i :: j :: w) := by
  intro k hk
  rcases k with _ | k
  · simpa using hij
  · have := h k (by simp at hk ⊢; omega)
    simpa using this

theorem head_ne {i j : Fin 3} {w : List (Fin 3)} (h : Reduced (i :: j :: w)) : i ≠ j := by
  have := h 0 (by simp)
  simpa using this

theorem exists_reduced {R : Type*} [CommRing R] (K a b c : R) (w : List (Fin 3)) (p : Fin 3 → R) :
    ∃ w' : List (Fin 3), Reduced w' ∧ act K a b c w' p = act K a b c w p := by
  induction w with
  | nil => exact ⟨[], reduced_nil', rfl⟩
  | cons i w ih =>
    obtain ⟨w', hw', he⟩ := ih
    rcases w' with _ | ⟨j, w''⟩
    · exact ⟨[i], reduced_single i, by rw [act_cons', act_cons', ← he]⟩
    · by_cases hij : i = j
      · refine ⟨w'', reduced_tail' hw', ?_⟩
        rw [act_cons', ← he, act_cons', hij, vieta_invol]
      · exact ⟨i :: j :: w'', reduced_cons' hw' hij, by rw [act_cons', act_cons' _ _ _ _ i w, he]⟩

theorem num1 (K α x y z x' : ℤ) (hα : |α| + 3 ≤ K) (hx : 1 ≤ x) (hxy : x ≤ y) (hz : 1 ≤ z)
    (hx' : x' = K * (y * z) + α - x) : y < x' :=
  (num_step K α α x y z x' (K * (x' * z) + α - y) hα hα hx hxy hz hx' rfl).1

theorem grow_gen (K α : ℤ) (hα : |α| + 3 ≤ K) (i j l : Fin 3) (hij : i ≠ j)
    (p p' : Fin 3 → ℤ) (hpos : ∀ k, 1 ≤ p k) (hmax : ∀ k, k ≠ j → p k < p j)
    (hi : p' i = K * (p j * p l) + α - p i) (hrest : ∀ k, k ≠ i → p' k = p k) :
    (∀ k, 1 ≤ p' k) ∧ ∀ k, k ≠ i → p' k < p' i := by
  have hle : ∀ k, p k ≤ p j := by
    intro k
    by_cases h : k = j
    · rw [h]
    · exact (hmax k h).le
  have h1 := num1 K α (p i) (p j) (p l) (p' i) hα (hpos i) (hle i) (hpos l) hi
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · by_cases h : k = i
    · rw [h]; linarith [hpos j]
    · rw [hrest k h]; exact hpos k
  · rw [hrest k hk]; linarith [hle k]

theorem seed_gen (K α : ℤ) (i j l : Fin 3) (p p' : Fin 3 → ℤ) (hpos : ∀ k, 1 ≤ p k)
    (hK : |α| + 2 * (p 0 + p 1 + p 2) + 6 < K)
    (hi : p' i = K * (p j * p l) + α - p i) (hrest : ∀ k, k ≠ i → p' k = p k) :
    (∀ k, 1 ≤ p' k) ∧ ∀ k, k ≠ i → p' k < p' i := by
  have hsum : ∀ k, p k ≤ p 0 + p 1 + p 2 := by
    intro k
    fin_cases k <;> simp <;> linarith [hpos 0, hpos 1, hpos 2]
  have hjl : 1 ≤ p j * p l := by nlinarith [hpos j, hpos l]
  have hK0 : 0 ≤ K := by linarith [abs_nonneg α, hpos 0, hpos 1, hpos 2]
  have hKjl : K ≤ K * (p j * p l) := le_mul_of_one_le_right hK0 hjl
  have ha : -α ≤ |α| := neg_le_abs α
  have hbig : p 0 + p 1 + p 2 < p' i := by
    rw [hi]; linarith [hsum i]
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · by_cases h : k = i
    · rw [h]; linarith [hpos 0, hpos 1, hpos 2]
    · rw [hrest k h]; exact hpos k
  · rw [hrest k hk]; linarith [hsum k]

theorem grow_step (K a b c : ℤ) (hD : Dom K a b c) (p : Fin 3 → ℤ) (hpos : ∀ k, 1 ≤ p k)
    (i j : Fin 3) (hij : i ≠ j) (hmax : ∀ k, k ≠ j → p k < p j) :
    (∀ k, 1 ≤ vieta K a b c i p k) ∧ ∀ k, k ≠ i → vieta K a b c i p k < vieta K a b c i p i := by
  obtain ⟨hKa, hKb, hKc⟩ := hD
  have hr : ∀ k, k ≠ i → vieta K a b c i p k = p k := fun k hk => vieta_ne K a b c i k hk p
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact grow_gen K a hKa 0 1 2 hij p _ hpos hmax (by simp [vieta] <;> ring) hr
  · exact grow_gen K a hKa 0 2 1 hij p _ hpos hmax (by simp [vieta] <;> ring) hr
  · exact grow_gen K b hKb 1 0 2 hij p _ hpos hmax (by simp [vieta] <;> ring) hr
  · exact absurd rfl hij
  · exact grow_gen K b hKb 1 2 0 hij p _ hpos hmax (by simp [vieta] <;> ring) hr
  · exact grow_gen K c hKc 2 0 1 hij p _ hpos hmax (by simp [vieta] <;> ring) hr
  · exact grow_gen K c hKc 2 1 0 hij p _ hpos hmax (by simp [vieta] <;> ring) hr
  · exact absurd rfl hij

theorem seed_step (K a b c : ℤ) (p : Fin 3 → ℤ) (hpos : ∀ k, 1 ≤ p k)
    (hK : |a| + |b| + |c| + 2 * (p 0 + p 1 + p 2) + 6 < K) (i : Fin 3) :
    (∀ k, 1 ≤ vieta K a b c i p k) ∧ ∀ k, k ≠ i → vieta K a b c i p k < vieta K a b c i p i := by
  have hr : ∀ k, k ≠ i → vieta K a b c i p k = p k := fun k hk => vieta_ne K a b c i k hk p
  fin_cases i
  · exact seed_gen K a 0 1 2 p _ hpos (by linarith [abs_nonneg b, abs_nonneg c])
      (by simp [vieta] <;> ring) hr
  · exact seed_gen K b 1 0 2 p _ hpos (by linarith [abs_nonneg a, abs_nonneg c])
      (by simp [vieta] <;> ring) hr
  · exact seed_gen K c 2 0 1 p _ hpos (by linarith [abs_nonneg a, abs_nonneg b])
      (by simp [vieta] <;> ring) hr

theorem dom_of_growth (K a b c : ℤ) (s : Fin 3 → ℤ) (hpos : ∀ k, 1 ≤ s k)
    (hK : |a| + |b| + |c| + 2 * (s 0 + s 1 + s 2) + 6 < K) : Dom K a b c := by
  have := hpos 0; have := hpos 1; have := hpos 2
  refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

theorem pos_reduced (K a b c : ℤ) (s : Fin 3 → ℤ) (hpos : ∀ k, 1 ≤ s k)
    (hK : |a| + |b| + |c| + 2 * (s 0 + s 1 + s 2) + 6 < K) (w : List (Fin 3)) (hw : Reduced w) :
    (∀ k, 1 ≤ act K a b c w s k) ∧
      ∀ i rest, w = i :: rest → ∀ k, k ≠ i → act K a b c w s k < act K a b c w s i := by
  have hD := dom_of_growth K a b c s hpos hK
  induction w with
  | nil =>
    refine ⟨hpos, fun i rest h => ?_⟩
    cases h
  | cons i w ih =>
    obtain ⟨ihpos, ihmax⟩ := ih (reduced_tail' hw)
    have key : (∀ k, 1 ≤ act K a b c (i :: w) s k) ∧
        ∀ k, k ≠ i → act K a b c (i :: w) s k < act K a b c (i :: w) s i := by
      rw [act_cons']
      rcases w with _ | ⟨j, w'⟩
      · exact seed_step K a b c s hpos hK i
      · exact grow_step K a b c hD _ ihpos i j (head_ne hw) (ihmax j w' rfl)
    refine ⟨key.1, fun i' rest h k hk => ?_⟩
    have hi : i' = i := (List.cons.inj h).1.symm
    subst hi
    exact key.2 k hk

end SurfaceSpecializationDensity
