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

/-- A finite set of centres can be used to colour a host if it meets an edge of
every target copy, and no target copy has a common endpoint on all its edges.
For example, in a host omitting the disjoint union of a four-cycle and a
five-cycle, the vertices of any four-cycle meet every five-cycle. -/
theorem finiteCentresEscape {V : Type*} {k n : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph V) (centre : Fin k → V)
    (meets : ∀ f : G.Copy H, ∃ e i, centre i ∈ (f.mapEdgeSet e).val)
    (misses : ∀ (f : G.Copy H) (i : Fin k), ∃ e, centre i ∉ (f.mapEdgeSet e).val) :
    ∃ c : H.edgeSet → ℕ, ¬ monochromatic G H c := by
  classical
  let label (e : H.edgeSet) : Option (Fin k) :=
    if h : ∃ i, centre i ∈ e.val then some h.choose else none
  have incident (e : H.edgeSet) (i : Fin k) (hi : label e = some i) :
      centre i ∈ e.val := by
    unfold label at hi
    split at hi <;> rename_i h
    · exact Option.some.inj hi ▸ h.choose_spec
    · contradiction
  let encode : Option (Fin k) → ℕ := fun o => o.elim 0 (fun i => i.val + 1)
  have inj : Function.Injective encode := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode, Fin.ext_iff]
  refine ⟨fun e => encode (label e), ?_⟩
  rintro ⟨f, j, hj⟩
  obtain ⟨e, i, hi⟩ := meets f
  obtain ⟨t, ht⟩ : ∃ t, label (f.mapEdgeSet e) = some t := by
    simp [label, show ∃ t, centre t ∈ (f.mapEdgeSet e).val from ⟨i, hi⟩]
  obtain ⟨d, hd⟩ := misses f t
  exact hd (incident _ _ ((inj ((hj d).trans (hj e).symm)).trans ht))

/-- The disconnected forbidden graph above gives a four-centre colouring whenever
the host contains a four-cycle. Hosts without a four-cycle use the forest
decomposition of Erdős and Hajnal. -/
theorem disjointCycleEscape {V : Type*} (H : SimpleGraph V)
    (a : (SimpleGraph.cycleGraph 4).Copy H)
    (h : ¬ ((SimpleGraph.cycleGraph 4).sum (SimpleGraph.cycleGraph 5)).IsContained H) :
    ∃ c : H.edgeSet → ℕ, ¬ monochromatic (SimpleGraph.cycleGraph 5) H c := by
  classical
  apply finiteCentresEscape _ H a
  · intro f
    have overlap : ∃ (i : Fin 4) (j : Fin 5), a i = f j := by
      by_contra! disjoint
      apply h
      let g : Fin 4 ⊕ Fin 5 → V := Sum.elim a f
      have inj : Function.Injective g := by
        intro x y eq
        cases x <;> cases y
        · exact congrArg Sum.inl (a.injective eq)
        · exact False.elim (disjoint _ _ eq)
        · exact False.elim (disjoint _ _ eq.symm)
        · exact congrArg Sum.inr (f.injective eq)
      refine ⟨⟨⟨g, ?_⟩, inj⟩⟩
      intro x y adj
      cases x <;> cases y
      · exact a.toHom.map_rel' adj
      · simp [SimpleGraph.sum] at adj
      · simp [SimpleGraph.sum] at adj
      · exact f.toHom.map_rel' adj
    obtain ⟨i, j, eq⟩ := overlap
    have next : ∀ j : Fin 5, (SimpleGraph.cycleGraph 5).Adj j (j+1) := by decide
    refine ⟨⟨s(j,j+1), next j⟩, i, ?_⟩
    change a i ∈ s(f j, f (j+1))
    exact Sym2.mem_iff.mpr (Or.inl eq)
  · intro f i
    let e : (SimpleGraph.cycleGraph 5).edgeSet := ⟨s(0,1), by decide⟩
    let d : (SimpleGraph.cycleGraph 5).edgeSet := ⟨s(2,3), by decide⟩
    by_cases he : a i ∈ (f.mapEdgeSet e).val
    · refine ⟨d, ?_⟩
      change a i ∈ s(f 0, f 1) at he
      change a i ∉ s(f 2, f 3)
      intro hd
      rcases Sym2.mem_iff.mp he with h0 | h1 <;>
        rcases Sym2.mem_iff.mp hd with h2 | h3
      · exact (by decide : (0 : Fin 5) ≠ 2) (f.injective (h0.symm.trans h2))
      · exact (by decide : (0 : Fin 5) ≠ 3) (f.injective (h0.symm.trans h3))
      · exact (by decide : (1 : Fin 5) ≠ 2) (f.injective (h1.symm.trans h2))
      · exact (by decide : (1 : Fin 5) ≠ 3) (f.injective (h1.symm.trans h3))
    · exact ⟨e, he⟩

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
