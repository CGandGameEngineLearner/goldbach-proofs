/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in this directory.
The definitions adapt the numbered questions from the sources in NOTICE.md.
-/
import Mathlib

/-! # Answer specifications for the Erdős desk

These predicates take a contributor's independently specified answer as an argument.
For a proof task the reviewer must fix that argument and expand the relevant definitions
into the catalogue statement. The definitions below contain no proposed answer values.
-/

namespace ErdosDesk.AnswerReview

open Filter Asymptotics
open scoped Topology ENNReal Classical

/-- An answer may give a finite limit or establish that there is no finite real limit. -/
def describesLimit (sequence : ℕ → ℝ) : Option ℝ → Prop
  | some value => Tendsto sequence atTop (𝓝 value)
  | none => ¬ ∃ value : ℝ, Tendsto sequence atTop (𝓝 value)

namespace P77

/-- The first order for which every graph has a clique or independent set of size k. -/
noncomputable def ramsey (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ G : SimpleGraph (Fin n), ¬ G.CliqueFree k ∨ ¬ Gᶜ.CliqueFree k}

def answers (value : Option ℝ) : Prop :=
  describesLimit (fun k => (ramsey k : ℝ) ^ (1 / (k : ℝ))) value

end P77

namespace P142

noncomputable def progressionFreeMaximum (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ A.card = m ∧
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j*d ∈ A}

/-- One asymptotic equivalent for each fixed progression length. -/
def answers (formula : ℕ → ℕ → ℝ) : Prop :=
  ∀ k, (fun n => (progressionFreeMaximum k n : ℝ)) ~[atTop] formula k

end P142

namespace P592

/-- The red clique has the order type of the whole ordinal. -/
def answers (classify : Ordinal.{0} → Prop) : Prop :=
  ∀ β, β.card ≤ Cardinal.aleph0 →
    let α := Ordinal.omega0 ^ β
    classify β ↔ ∀ blue : SimpleGraph α.ToType,
      (∃ f : α.ToType ↪o α.ToType, ∀ x y, ¬ blue.Adj (f x) (f y)) ∨ ¬ blue.CliqueFree 3

end P592

namespace P596

def monochromatic {V : Type*} {n : ℕ} {C : Type*} (G : SimpleGraph (Fin n))
    (H : SimpleGraph V) (color : H.edgeSet → C) : Prop :=
  ∃ (f : G.Copy H) (i : C), ∀ e, color (f.mapEdgeSet e) = i

/-- The forbidden graphs are finite. Both host quantifiers allow infinite vertex types. -/
def answers.{u} (classify : ∀ {m n : ℕ}, SimpleGraph (Fin m) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ {m n} (G₁ : SimpleGraph (Fin m)) (G₂ : SimpleGraph (Fin n)), classify G₁ G₂ ↔
    (∀ k : ℕ, 0 < k → ∃ (V : Type u) (H : SimpleGraph V), ¬ G₁.IsContained H ∧
      ∀ c : H.edgeSet → Fin k, monochromatic G₂ H c) ∧
    (∀ (V : Type u) (H : SimpleGraph V), ¬ G₁.IsContained H →
      ∃ c : H.edgeSet → ℕ, ¬ monochromatic G₂ H c)

end P596

namespace P626

noncomputable def excessGirth (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth}

noncomputable def maxChromatic (m n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth}

/-- Part one asks for existence at fixed k. Part two also asks for the value at each m. -/
def answers (existsAt : ℕ → Bool) (exponent : ℕ → Option ℝ) : Prop :=
  (∀ k, 4 ≤ k → (existsAt k = true ↔
    ∃ l : ℝ, Tendsto (fun n => (excessGirth k n : ℝ) / Real.log n) atTop (𝓝 l))) ∧
  ∀ m, describesLimit (fun n => Real.log (maxChromatic m n : ℝ) / Real.log n) (exponent m)

end P626

namespace P669

abbrev Point := ℝ × ℝ

/-- The trace of a determined line on the configuration. Distinct traces of size at least
two represent distinct lines, including vertical lines. -/
noncomputable def trace (S : Finset Point) (p q : Point) : Finset Point :=
  S.filter fun r => (q.1-p.1)*(r.2-p.2) = (q.2-p.2)*(r.1-p.1)

noncomputable def maximumLines (rich : ℕ → Prop) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset Point, S.card = n ∧
    m = ({T : Finset Point | (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ T = trace S p q) ∧ rich T.card} : Set _).ncard}

/-- Submit estimated lower/upper bounds and a limit answer for each of the two counts.
The bounds here hold eventually for every fixed k; uniform bounds can strengthen them. -/
def answers (lowerExact upperExact lowerRich upperRich : ℕ → ℕ → ℝ)
    (exactLimit richLimit : ℕ → Option ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let exactCount := maximumLines (· = k)
    let richCount := maximumLines (k ≤ ·)
    (∀ᶠ n in atTop, lowerExact k n ≤ (exactCount n : ℝ) ∧ (exactCount n : ℝ) ≤ upperExact k n ∧
      lowerRich k n ≤ (richCount n : ℝ) ∧ (richCount n : ℝ) ≤ upperRich k n) ∧
    describesLimit (fun n => (exactCount n : ℝ) / (n : ℝ)^2) (exactLimit k) ∧
    describesLimit (fun n => (richCount n : ℝ) / (n : ℝ)^2) (richLimit k)

end P669

namespace P811

/-- A labelled complete graph's colours on the diagonal are unused. -/
def answers (classify : ∀ {v : ℕ}, SimpleGraph (Fin v) → Prop) : Prop :=
  ∀ {v} (G : SimpleGraph (Fin v)),
    let m := G.edgeSet.ncard
    0 < m → (classify G ↔ ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD m] →
      ∀ c : Sym2 (Fin n) → Fin m,
        (∀ x j, (Finset.univ.filter (fun y => x ≠ y ∧ c s(x,y) = j)).card = n / m) →
        ∃ f : Fin v ↪ Fin n, Set.InjOn (fun e => c (Sym2.map f e)) G.edgeSet)

end P811

namespace P1013

noncomputable def minimumOrder (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

/-- The asymptotic equivalent and the separate consecutive-value limit are both required. -/
def answers (formula : ℕ → ℝ) : Prop :=
  ((fun k => (minimumOrder k : ℝ)) ~[atTop] formula) ∧
  Tendsto (fun k => (minimumOrder (k+1) : ℝ) / minimumOrder k) atTop (𝓝 1)

end P1013
end ErdosDesk.AnswerReview
