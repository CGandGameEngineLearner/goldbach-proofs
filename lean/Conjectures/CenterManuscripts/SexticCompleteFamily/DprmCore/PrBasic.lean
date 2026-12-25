import Mathlib.NumberTheory.Dioph
import Mathlib.Logic.Godel.GodelBetaFunction

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Basic Diophantine closure facts used for the computable to Diophantine
direction: the Cantor pairing, its inverse components, and the Goedel beta
function are Diophantine functions; existential quantifiers over one variable.
-/

namespace DprmCore

open Dioph

section

variable {α : Type}

/-- Existential quantifier over one fresh variable, written with the fresh
variable in front. -/
theorem dioph_ex {P : ℕ → (α → ℕ) → Prop}
    (h : Dioph {u : Option α → ℕ | P (u none) (u ∘ some)}) :
    Dioph {v : α → ℕ | ∃ a, P a v} :=
  Dioph.ext (Dioph.ex1_dioph h) fun _ => Iff.rfl

/-- The function `u ↦ x (u ∘ some)` is Diophantine when `x` is. -/
theorem diophFn_lift {x : (α → ℕ) → ℕ} (hx : DiophFn x) :
    DiophFn fun u : Option α → ℕ => x (u ∘ some) :=
  Dioph.reindex_diophFn some hx

theorem diophFn_none : DiophFn fun u : Option α → ℕ => u none :=
  Dioph.proj_dioph none

theorem diophFn_const (n : ℕ) : DiophFn fun _ : α → ℕ => n :=
  Dioph.const_dioph n

theorem diophFn_add {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    DiophFn fun v => f v + g v :=
  Dioph.add_dioph hf hg

theorem diophFn_mul {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    DiophFn fun v => f v * g v :=
  Dioph.mul_dioph hf hg

theorem dioph_eq {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    Dioph {v | f v = g v} :=
  Dioph.eq_dioph hf hg

theorem dioph_ne {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    Dioph {v | f v ≠ g v} :=
  Dioph.ne_dioph hf hg

theorem dioph_lt {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    Dioph {v | f v < g v} :=
  Dioph.lt_dioph hf hg

theorem dioph_le {f g : (α → ℕ) → ℕ} (hf : DiophFn f) (hg : DiophFn g) :
    Dioph {v | f v ≤ g v} :=
  Dioph.le_dioph hf hg

theorem dioph_and {S T : Set (α → ℕ)} (hS : Dioph S) (hT : Dioph T) :
    Dioph {v | v ∈ S ∧ v ∈ T} :=
  Dioph.inter hS hT

theorem dioph_or {S T : Set (α → ℕ)} (hS : Dioph S) (hT : Dioph T) :
    Dioph {v | v ∈ S ∨ v ∈ T} :=
  Dioph.union hS hT

/-- A function whose graph is Diophantine (as a set of the arguments and the
value placed in the fresh coordinate) is a Diophantine function. -/
theorem diophFn_of_graph {h : (α → ℕ) → ℕ}
    (H : Dioph {u : Option α → ℕ | u none = h (u ∘ some)}) : DiophFn h :=
  Dioph.ext H fun _ => eq_comm

/-- The equation `c = pair a b` is Diophantine. -/
theorem dioph_pair_eq {a b c : (α → ℕ) → ℕ} (ha : DiophFn a) (hb : DiophFn b)
    (hc : DiophFn c) : Dioph {v | c v = Nat.pair (a v) (b v)} := by
  have h1 : Dioph {v | v ∈ {v | a v < b v} ∧ v ∈ {v | c v = b v * b v + a v}} :=
    dioph_and (dioph_lt ha hb) (dioph_eq hc (diophFn_add (diophFn_mul hb hb) ha))
  have h2 : Dioph {v | v ∈ {v | b v ≤ a v} ∧ v ∈ {v | c v = a v * a v + a v + b v}} :=
    dioph_and (dioph_le hb ha)
      (dioph_eq hc (diophFn_add (diophFn_add (diophFn_mul ha ha) ha) hb))
  refine Dioph.ext (dioph_or h1 h2) fun v => ?_
  simp only [Set.mem_ofPred_eq, Nat.pair]
  by_cases hab : a v < b v
  · simp [hab, Nat.not_le.mpr hab]
  · simp [hab, Nat.not_lt.mp hab]

theorem diophFn_pair {a b : (α → ℕ) → ℕ} (ha : DiophFn a) (hb : DiophFn b) :
    DiophFn fun v => Nat.pair (a v) (b v) :=
  diophFn_of_graph (dioph_pair_eq (diophFn_lift ha) (diophFn_lift hb) diophFn_none)

theorem diophFn_unpair1 {x : (α → ℕ) → ℕ} (hx : DiophFn x) :
    DiophFn fun v => (Nat.unpair (x v)).1 := by
  apply diophFn_of_graph
  have H : Dioph {u : Option α → ℕ | ∃ b, x (u ∘ some) = Nat.pair (u none) b} := by
    apply dioph_ex
    exact dioph_pair_eq (diophFn_lift diophFn_none) diophFn_none
      (diophFn_lift (diophFn_lift hx))
  refine Dioph.ext H fun u => ?_
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb⟩
    rw [hb, Nat.unpair_pair]
  · intro hu
    refine ⟨(Nat.unpair (x (u ∘ some))).2, ?_⟩
    rw [hu]
    exact (Nat.pair_unpair _).symm

theorem diophFn_unpair2 {x : (α → ℕ) → ℕ} (hx : DiophFn x) :
    DiophFn fun v => (Nat.unpair (x v)).2 := by
  apply diophFn_of_graph
  have H : Dioph {u : Option α → ℕ | ∃ a, x (u ∘ some) = Nat.pair a (u none)} := by
    apply dioph_ex
    exact dioph_pair_eq diophFn_none (diophFn_lift diophFn_none)
      (diophFn_lift (diophFn_lift hx))
  refine Dioph.ext H fun u => ?_
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha⟩
    rw [ha, Nat.unpair_pair]
  · intro hu
    refine ⟨(Nat.unpair (x (u ∘ some))).1, ?_⟩
    rw [hu]
    exact (Nat.pair_unpair _).symm

theorem diophFn_beta {c i : (α → ℕ) → ℕ} (hc : DiophFn c) (hi : DiophFn i) :
    DiophFn fun v => Nat.beta (c v) (i v) := by
  have H := Dioph.mod_dioph (diophFn_unpair1 hc)
    (diophFn_add (diophFn_mul (diophFn_add hi (diophFn_const 1)) (diophFn_unpair2 hc))
      (diophFn_const 1))
  exact H

end

/-- Any finite initial segment of a sequence is coded by a single number via
the Goedel beta function. -/
theorem exists_beta_code (s : ℕ → ℕ) (n : ℕ) : ∃ c, ∀ i ≤ n, Nat.beta c i = s i := by
  refine ⟨Nat.unbeta (List.ofFn fun j : Fin (n + 1) => s j), fun i hi => ?_⟩
  have hlen : i < (List.ofFn fun j : Fin (n + 1) => s j).length := by
    simp only [List.length_ofFn]
    omega
  have H := Nat.beta_unbeta_coe (List.ofFn fun j : Fin (n + 1) => s j) ⟨i, hlen⟩
  rw [H, Fin.getElem_fin, List.getElem_ofFn]

end DprmCore
