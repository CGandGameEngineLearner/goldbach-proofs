import Mathlib

/-!
Arithmetic circuits with three-wire gates (for Lemma lines24).

A gate on wires `β` has three distinct wires and three one-variable integer quadratics;
it holds at `x : β → ℚ` when the three values sum to zero.
`sumGates` turns one long relation `Σ f_t(x_{w_t}) = 0` into three-wire gates with fresh
accumulator wires.
-/

namespace SurfaceCore

/-- `a x^2 + b x + c`. -/
structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

/-- Value of a quadratic. -/
def Quad.ev (f : Quad) (x : ℚ) : ℚ := f.a * x ^ 2 + f.b * x + f.c

/-- `x`. -/
def qId : Quad := ⟨0, 1, 0⟩
/-- `-x`. -/
def qNeg : Quad := ⟨0, -1, 0⟩
/-- `0`. -/
def qZero : Quad := ⟨0, 0, 0⟩
/-- `x^2`. -/
def qSq : Quad := ⟨1, 0, 0⟩

@[simp] theorem qId_ev (x : ℚ) : qId.ev x = x := by simp [qId, Quad.ev]
@[simp] theorem qNeg_ev (x : ℚ) : qNeg.ev x = -x := by simp [qNeg, Quad.ev]
@[simp] theorem qZero_ev (x : ℚ) : qZero.ev x = 0 := by simp [qZero, Quad.ev]
@[simp] theorem qSq_ev (x : ℚ) : qSq.ev x = x ^ 2 := by simp [qSq, Quad.ev]

/-- A three-wire gate. -/
structure Gate (β : Type) where
  i1 : β
  i2 : β
  i3 : β
  f1 : Quad
  f2 : Quad
  f3 : Quad

/-- The gate relation. -/
def Gate.holds {β : Type} (g : Gate β) (x : β → ℚ) : Prop :=
  g.f1.ev (x g.i1) + g.f2.ev (x g.i2) + g.f3.ev (x g.i3) = 0

/-- The three wires are distinct. -/
def Gate.distinct {β : Type} (g : Gate β) : Prop := g.i1 ≠ g.i2 ∧ g.i1 ≠ g.i3 ∧ g.i2 ≠ g.i3

/-- Rename wires. -/
def Gate.map {β γ : Type} (φ : β → γ) (g : Gate β) : Gate γ :=
  ⟨φ g.i1, φ g.i2, φ g.i3, g.f1, g.f2, g.f3⟩

theorem Gate.holds_map {β γ : Type} (φ : β → γ) (g : Gate β) (x : γ → ℚ) :
    (g.map φ).holds x ↔ g.holds (x ∘ φ) := Iff.rfl

theorem Gate.distinct_map {β γ : Type} {φ : β → γ} (hφ : Function.Injective φ) (g : Gate β)
    (h : g.distinct) : (g.map φ).distinct :=
  ⟨fun e => h.1 (hφ e), fun e => h.2.1 (hφ e), fun e => h.2.2 (hφ e)⟩

/-! ## Long sums through accumulators -/

/-- Sum of the terms of a list at `x`. -/
def tsum' {β : Type} (l : List (β × Quad)) (x : β → ℚ) : ℚ := (l.map (fun p => p.2.ev (x p.1))).sum

@[simp] theorem tsum'_nil {β : Type} (x : β → ℚ) : tsum' ([] : List (β × Quad)) x = 0 := rfl

@[simp] theorem tsum'_cons {β : Type} (p : β × Quad) (l : List (β × Quad)) (x : β → ℚ) :
    tsum' (p :: l) x = p.2.ev (x p.1) + tsum' l x := by simp [tsum']

/-- Accumulator chain `acc (t+1) = acc t + f(x_w)`. -/
def chainG {β : Type} (acc : ℕ → β) : List (β × Quad) → ℕ → List (Gate β)
  | [], _ => []
  | p :: rest, t => ⟨acc t, p.1, acc (t + 1), qId, p.2, qNeg⟩ :: chainG acc rest (t + 1)

theorem chainG_imp {β : Type} (acc : ℕ → β) (x : β → ℚ) :
    ∀ (l : List (β × Quad)) (t : ℕ), (∀ g ∈ chainG acc l t, g.holds x) →
      x (acc (t + l.length)) = x (acc t) + tsum' l x
  | [], t, _ => by simp
  | p :: rest, t, h => by
    have h0 := h _ (List.mem_cons_self ..)
    have ih := chainG_imp acc x rest (t + 1) (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp only [Gate.holds, qId_ev, qNeg_ev] at h0
    simp only [List.length_cons, tsum'_cons]
    rw [show t + (rest.length + 1) = t + 1 + rest.length by omega, ih]
    linarith

theorem chainG_of {β : Type} (acc : ℕ → β) (x : β → ℚ) :
    ∀ (l : List (β × Quad)) (t : ℕ),
      (∀ u ≤ l.length, x (acc (t + u)) = x (acc t) + tsum' (l.take u) x) →
      ∀ g ∈ chainG acc l t, g.holds x
  | [], t, _ => by simp [chainG]
  | p :: rest, t, h => by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · have := h 1 (by simp)
      simp only [List.take_succ_cons, List.take_zero, tsum'_cons, tsum'_nil] at this
      simp only [Gate.holds, qId_ev, qNeg_ev]
      linarith
    · refine chainG_of acc x rest (t + 1) (fun u hu => ?_) g hg
      have h1 := h 1 (by simp)
      have h2 := h (u + 1) (by simp; omega)
      simp only [List.take_succ_cons, List.take_zero, tsum'_cons, tsum'_nil] at h1 h2
      rw [show t + 1 + u = t + (u + 1) by omega, h2, h1]
      ring

/-- Gates for `Σ f_t(x_{w_t}) = 0`, accumulators `acc t` and two spare wires `d1, d2`. -/
def sumGates {β : Type} (l : List (β × Quad)) (acc : ℕ → β) (d1 d2 : β) : List (Gate β) :=
  match l with
  | [] => []
  | p :: rest =>
    ⟨p.1, acc 0, d1, p.2, qNeg, qZero⟩ :: chainG acc rest 0 ++
      [⟨acc rest.length, d1, d2, qId, qZero, qZero⟩]

theorem sumGates_imp {β : Type} (l : List (β × Quad)) (acc : ℕ → β) (d1 d2 : β) (x : β → ℚ)
    (h : ∀ g ∈ sumGates l acc d1 d2, g.holds x) : tsum' l x = 0 := by
  rcases l with _ | ⟨p, rest⟩
  · rfl
  · simp only [sumGates] at h
    have h0 := h _ (List.mem_cons_self ..)
    have hc := chainG_imp acc x rest 0 (fun g hg => h g (List.mem_cons_of_mem _
      (List.mem_append_left _ hg)))
    have hf := h _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
    simp only [Gate.holds, qId_ev, qNeg_ev, qZero_ev] at h0 hf
    rw [zero_add] at hc
    rw [tsum'_cons]
    linarith

theorem sumGates_of {β : Type} (l : List (β × Quad)) (acc : ℕ → β) (d1 d2 : β) (x : β → ℚ)
    (hsum : tsum' l x = 0)
    (hacc : ∀ u < l.length, x (acc u) = tsum' (l.take (u + 1)) x) :
    ∀ g ∈ sumGates l acc d1 d2, g.holds x := by
  rcases l with _ | ⟨p, rest⟩
  · simp [sumGates]
  · simp only [sumGates]
    have h0 := hacc 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero, tsum'_cons, tsum'_nil, add_zero] at h0
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [Gate.holds, qNeg_ev, qZero_ev]; rw [h0]; ring
    rcases List.mem_append.mp hg with hg | hg
    · refine chainG_of acc x rest 0 (fun u hu => ?_) g hg
      have := hacc u (by simp; omega)
      simp only [List.take_succ_cons, tsum'_cons] at this
      rw [zero_add, this, h0]
    · rw [List.mem_singleton] at hg
      subst hg
      have := hacc rest.length (by simp)
      simp only [List.take_succ_cons, tsum'_cons, List.take_length] at this
      rw [tsum'_cons] at hsum
      simp only [Gate.holds, qId_ev, qZero_ev]
      rw [this]; linarith

theorem sumGates_distinct {β : Type} (l : List (β × Quad)) (acc : ℕ → β) (d1 d2 : β)
    (hacc : ∀ t u, t ≤ l.length → u ≤ l.length → acc t = acc u → t = u)
    (hd : d1 ≠ d2) (had : ∀ t ≤ l.length, acc t ≠ d1 ∧ acc t ≠ d2)
    (hw : ∀ p ∈ l, p.1 ≠ d1 ∧ ∀ t ≤ l.length, p.1 ≠ acc t) :
    ∀ g ∈ sumGates l acc d1 d2, g.distinct := by
  rcases l with _ | ⟨p, rest⟩
  · simp [sumGates]
  · simp only [sumGates]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨(hw p (by simp)).2 0 (by simp), (hw p (by simp)).1, (had 0 (by simp)).1⟩
    rcases List.mem_append.mp hg with hg | hg
    · -- chain gates
      have key : ∀ (l' : List (β × Quad)) (t : ℕ), (∀ q ∈ l', q ∈ rest) →
          t + l'.length ≤ rest.length → ∀ g ∈ chainG acc l' t, g.distinct := by
        intro l'
        induction l' with
        | nil => intro t _ _ g hg; simp [chainG] at hg
        | cons q l' ih =>
          intro t hq ht g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · have hq' := hw q (by simp [hq q (by simp)])
            refine ⟨fun e => hq'.2 t (by simp at ht ⊢; omega) e.symm, fun e => ?_,
              hq'.2 (t + 1) (by simp at ht ⊢; omega)⟩
            have := hacc t (t + 1) (by simp at ht ⊢; omega) (by simp at ht ⊢; omega) e
            omega
          · exact ih (t + 1) (fun r hr => hq r (by simp [hr])) (by simp at ht; omega) g hg
      exact key rest 0 (fun q hq => hq) (by simp) g hg
    · rw [List.mem_singleton] at hg
      subst hg
      exact ⟨(had _ (by simp)).1, (had _ (by simp)).2, hd⟩

end SurfaceCore
