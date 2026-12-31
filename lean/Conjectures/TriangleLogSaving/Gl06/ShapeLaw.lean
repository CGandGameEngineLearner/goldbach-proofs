import Conjectures.TriangleLogSaving.Gl06.Lag
import Conjectures.TriangleLogSaving.Gl06.Linear

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown

theorem mainCount (U : Finset ℕ) : (mainSet U).card = U.card := by
  have eq : mainSet U = U.image (fun x : ℕ => (x:ℤ)) := by
    ext y
    simp [mainSet,Finset.bind_def]
  rw [eq]
  exact card_image_of_injective _ (fun x y e => by omega)

theorem shapeLaw {N : ℕ} {v : V} {U : Finset ℕ} (h : Ready N v U)
    (ha : row v 1 ∉ core v U) :
    let Z := board v U
    let n := spanN v
    let P := front n (S v) Z
    let Q := front n (-S v) Z
    let E := free n P Q
    (∀ x ∈ Z, 1 ≤ x - S v ∧ x + S v < n) →
    (∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) →
    (∀ x ∈ mirror n E, x % 3 ≠ 0) →
    (∀ t : ℤ, (∀ x ∈ core v U, x+t ∈ mirror n E) → t ∈ arms v) →
    ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * col Z (D v i) ((n:ℤ)-x)) := by
  intro Z n P Q E hz hl he cover w hw
  have hm := mainCount U
  have hc : 2 ≤ (core v U).card := by
    have hu : (mainSet U).card ≤ (core v U).card := card_le_card subset_union_left
    have := h.bigU
    omega
  have hp := h.ds
  have hn : 1 ≤ n := by
    have := h.hh
    have := h.big
    unfold n spanN
    omega
  have hx : row v 1 % 3 = 2 := by
    simpa using (h.centers (row v 1) (mem_insert_self _ _)).1
  have hy : ∀ x ∈ core v U, x % 3 = 1 := by
    intro x hx'
    have h' : x ≠ row v 1 := fun q => ha (q ▸ hx')
    simpa [h'] using (h.centers x (mem_insert_of_mem hx')).1
  exact (legal (s:=S v) (by omega) hz hn w).trans
    (linear h.divD hp hc hx hy he cover hl w hw)

theorem sideSizes {N : ℕ} {v : V} {U : Finset ℕ} (h : Ready N v U) :
    N ≤ spanN v ∧ spanN v ≤ 23*N ∧ 1024 ≤ spanN v ∧ Even (spanN v) := by
  have := h.big
  have hh := h.hh
  have hs := h.ss
  have hp := h.par
  unfold spanN
  rw [Nat.even_iff]
  omega

end SpanG
