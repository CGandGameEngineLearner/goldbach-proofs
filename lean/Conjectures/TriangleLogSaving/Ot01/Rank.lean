import Conjectures.TriangleLogSaving.Ot01.Coordinates
import Conjectures.TriangleLogSaving.Ot01.Projection

namespace OT01
open Finset
open PairErasure (row row_sub)

private theorem first_sub : row 169 ⊆ D :=
  row_sub 169 (mem_range.mpr (by decide : 169 < 181))
private theorem second_sub : row 170 ⊆ D :=
  row_sub 170 (mem_range.mpr (by decide : 170 < 181))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem calibrate :
    component (row 169) 0 = 52 ∧ component (row 169) 1 = -3096 ∧
    component (row 170) 0 = 426 ∧ component (row 170) 1 = 690 := by
  decide +kernel

private theorem subtract (C : Finset ℕ) (d w : ℕ → ℝ) :
    lin C (fun x => d x - w x) = lin C d - lin C w := by
  unfold lin K.lin
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring

/- Match the first two readings and invoke the verified basis theorem
   on the difference. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem model {d : ℕ → ℝ} (h : ∀ C ∈ B, lin C d = 0) :
    ∃ u : Fin 2 → ℝ, ∀ x ∈ D, d x = loc u x := by
  let a := lin (row 169) d
  let b := lin (row 170) d
  let u : Fin 2 → ℝ := ![(-1380*a - 6192*b)/5419104, (852*a - 104*b)/5419104]
  obtain ⟨v₀,v₁,w₀,w₁⟩ := calibrate
  have sub (C : Finset ℕ) (hc : C ∈ B) : lin C (fun x => d x - loc u x) = 0 := by
    rw [subtract,h C hc,original_zero u C hc,sub_self]
  have first : lin (row 169) (fun x => d x - loc u x) = 0 := by
    rw [subtract,measured first_sub,v₀,v₁]
    change a - _ = 0
    norm_num [u]
    ring
  have second : lin (row 170) (fun x => d x - loc u x) = 0 := by
    rw [subtract,measured second_sub,w₀,w₁]
    change b - _ = 0
    norm_num [u]
    ring
  exact ⟨u, fun x hx => sub_eq_zero.mp (core_full sub first second x hx)⟩

private theorem same_value {d w : ℕ → ℝ} (e : ∀ x ∈ D, d x = w x) (C : Finset ℕ) :
    lin C d = lin C w := by
  unfold lin K.lin
  apply sum_congr rfl
  intro x hx
  rw [e x hx]

theorem live_iff {C : Finset ℕ} (h : C ⊆ D) : live C ↔ total C ≠ 0 := by
  constructor
  · rintro ⟨d,hd,hne⟩ hz
    obtain ⟨u,e⟩ := model hd
    exact hne ((same_value e C).trans (blank h hz u))
  · intro ne
    let u : Fin 2 → ℝ := ![1,1048576]
    refine ⟨loc u, original_zero u, ?_⟩
    have e : lin C (loc u) = -2 * (total C : ℝ) := by
      rw [measured h,total_component]
      norm_num [u]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast ne)

private theorem line {C : Finset ℕ} (hc : C ⊆ D) (u : Fin 2 → ℝ)
    (h : lin C (loc u) = 0) :
    (component C 0 : ℝ) * u 0 + (component C 1 : ℝ) * u 1 = 0 := by
  rw [measured hc] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private theorem detect {C F : Finset ℕ} (hc : C ⊆ D) (hf : F ⊆ D)
    (ne : det C F ≠ 0) (u : Fin 2 → ℝ)
    (ha : lin C (loc u) = 0) (hb : lin F (loc u) = 0) : u = 0 := by
  have a := line hc u ha
  have b := line hf u hb
  have hh : (component C 0 : ℝ) * component F 1 -
      (component C 1 : ℝ) * component F 0 ≠ 0 := by
    unfold det at ne
    exact_mod_cast ne
  funext i
  fin_cases i
  · change u 0 = 0
    apply (mul_eq_zero.mp (show ((component C 0 : ℝ) * component F 1 -
      (component C 1 : ℝ) * component F 0) * u 0 = 0 by
      linear_combination (component F 1 : ℝ) * a - (component C 1 : ℝ) * b)).resolve_left hh
  · change u 1 = 0
    apply (mul_eq_zero.mp (show ((component C 0 : ℝ) * component F 1 -
      (component C 1 : ℝ) * component F 0) * u 1 = 0 by
      linear_combination (component C 0 : ℝ) * b - (component F 0 : ℝ) * a)).resolve_left hh

private theorem projection {X : Family} (h : full (B ∪ X))
    (u : Fin 2 → ℝ) (e : ∀ C ∈ X, lin C (loc u) = 0) : u = 0 := by
  apply independent
  apply h (loc u)
  intro C hc
  exact (mem_union.mp hc).elim (original_zero u C) (e C)

theorem full_iff {X : Family} (h : ∀ C ∈ X, C ⊆ D) :
    full (B ∪ X) ↔ ∃ C ∈ X, ∃ F ∈ X, det C F ≠ 0 := by
  constructor
  · intro hd
    by_contra no
    have e (C : Finset ℕ) (hc : C ∈ X) : total C = 0 := by
      let u : Fin 2 → ℝ := ![(component C 1 : ℝ),-(component C 0 : ℝ)]
      have z : u = 0 := by
        apply projection hd
        intro F hf
        have bad : det F C = 0 := by
          by_contra ne
          exact no ⟨F,hf,C,hc,ne⟩
        rw [measured (h F hf)]
        have q : (component F 0 : ℝ) * component C 1 -
            (component F 1 : ℝ) * component C 0 = 0 := by
          unfold det at bad
          exact_mod_cast bad
        simp only [u,Matrix.cons_val_zero,Matrix.cons_val_one]
        linear_combination -2*q
      have a : (component C 1 : ℝ) = 0 := congrFun z 0
      have b : -(component C 0 : ℝ) = 0 := congrFun z 1
      have a' : component C 1 = 0 := by exact_mod_cast a
      have b' : component C 0 = 0 := by exact_mod_cast (neg_eq_zero.mp b)
      rw [total_component,a',b',mul_zero,add_zero]
    have impossible := projection hd ![1,0] (fun C hc => blank (h C hc) (e C hc) _)
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun impossible 0)
  · rintro ⟨C,hc,F,hf,ne⟩ d hd
    obtain ⟨u,e⟩ := model (d := d) (fun U hu => hd U (mem_union_left _ hu))
    have cu : lin C (loc u) = 0 := (same_value e C).symm.trans (hd C (mem_union_right _ hc))
    have fu : lin F (loc u) = 0 := (same_value e F).symm.trans (hd F (mem_union_right _ hf))
    have z := detect (h C hc) (h F hf) ne u cu fu
    intro x hx
    rw [e x hx,z]
    simp [loc]

end OT01
