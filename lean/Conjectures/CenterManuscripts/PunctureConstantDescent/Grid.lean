import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.DprmCore.BrFinal
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi

open Polynomial
open scoped BigOperators

namespace Punc

noncomputable section

/-! ### Part 1: Compiling an integer polynomial into atomic sum-of-products gates -/

structure GateSys where
  V : ℕ
  G : ℕ
  hV : 3 ≤ V
  hG : 1 ≤ G
  terms : Fin G → List (Fin V × Fin V)
  hterms : ∀ g : Fin G, 0 < (terms g).length
  rhs : Fin G → ℤ

def GateSys.sat (S : GateSys) (e : ℕ) (X : Fin S.V → ℤ) : Prop :=
  ∀ g : Fin S.G,
    (∑ j : Fin (S.terms g).length,
      X ((S.terms g).get j).1 * X ((S.terms g).get j).2) =
    if g.val = 0 then (e : ℤ) else S.rhs g

private structure Circuit (N : ℕ) where
  extra : ℕ
  out : Fin (3 + N + extra)
  gates : List (List (Fin (3 + N + extra) × Fin (3 + N + extra)) × ℤ)
  hnonempty : ∀ g ∈ gates, 0 < g.1.length

private def wireMap {N a b : ℕ} (h : a ≤ b) : Fin (3 + N + a) → Fin (3 + N + b) :=
  fun i => ⟨i.val, by omega⟩

private def wireMapShift {N a b : ℕ} : Fin (3 + N + b) → Fin (3 + N + (a + b)) :=
  fun i => if hi : i.val < 3 + N then ⟨i.val, by omega⟩ else ⟨i.val + a, by omega⟩

private def mapGate {α β : Type} (f : α → β) (g : List (α × α) × ℤ) : List (β × β) × ℤ :=
  (g.1.map (fun p => (f p.1, f p.2)), g.2)

private def gateHolds {V : ℕ} (X : Fin V → ℤ) (g : List (Fin V × Fin V) × ℤ) : Prop :=
  (∑ j : Fin g.1.length, X (g.1.get j).1 * X (g.1.get j).2) = g.2

private lemma gateHolds_map {α β : ℕ} (f : Fin α → Fin β) (X : Fin β → ℤ)
    (g : List (Fin α × Fin α) × ℤ) :
    gateHolds X (mapGate f g) ↔ gateHolds (X ∘ f) g := by
  unfold gateHolds mapGate
  have hsum : (∑ x : Fin (g.1.map (fun p => (f p.1, f p.2))).length,
      X ((g.1.map (fun p => (f p.1, f p.2))).get x).1 *
      X ((g.1.map (fun p => (f p.1, f p.2))).get x).2) =
      ∑ j : Fin g.1.length, (X ∘ f) (g.1.get j).1 * (X ∘ f) (g.1.get j).2 := by
    refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun x => ?_
    simp
  rw [hsum]

private def circuitEvalSpec {N : ℕ} (C : Circuit N) (p : MvPolynomial (Fin N) ℤ) : Prop :=
  (∀ (x : Fin N → ℤ) (y : Fin C.extra → ℤ),
    let X : Fin (3 + N + C.extra) → ℤ := fun i =>
      if h0 : i.val = 0 then 0
      else if h1 : i.val = 1 then 1
      else if h2 : i.val = 2 then -1
      else if h3 : i.val < 3 + N then x ⟨i.val - 3, by omega⟩
      else y ⟨i.val - (3 + N), by omega⟩
    (∀ g ∈ C.gates, gateHolds X g) → X C.out = MvPolynomial.eval x p) ∧
  (∀ x : Fin N → ℤ, ∃ y : Fin C.extra → ℤ,
    let X : Fin (3 + N + C.extra) → ℤ := fun i =>
      if h0 : i.val = 0 then 0
      else if h1 : i.val = 1 then 1
      else if h2 : i.val = 2 then -1
      else if h3 : i.val < 3 + N then x ⟨i.val - 3, by omega⟩
      else y ⟨i.val - (3 + N), by omega⟩
    ∀ g ∈ C.gates, gateHolds X g)

private def mkX {N e : ℕ} (x : Fin N → ℤ) (y : Fin e → ℤ) (x0 : ℤ) : Fin (3 + N + e) → ℤ :=
  fun i =>
    if h0 : i.val = 0 then x0
    else if h1 : i.val = 1 then 1
    else if h2 : i.val = 2 then -1
    else if h3 : i.val < 3 + N then x ⟨i.val - 3, by omega⟩
    else y ⟨i.val - (3 + N), by omega⟩

private lemma mkX_gate_indep {N e : ℕ} (x : Fin N → ℤ) (y : Fin e → ℤ) (x0 x0' : ℤ)
    (g : List (Fin (3 + N + e) × Fin (3 + N + e)) × ℤ)
    (h0 : ∀ p ∈ g.1, p.1.val ≠ 0 ∧ p.2.val ≠ 0) :
    gateHolds (mkX x y x0) g ↔ gateHolds (mkX x y x0') g := by
  have hmk : ∀ i : Fin (3 + N + e), i.val ≠ 0 → mkX x y x0 i = mkX x y x0' i := by
    intro i hi; unfold mkX; simp only [hi, ↓reduceDIte]
  unfold gateHolds
  have hsum : (∑ j : Fin g.1.length, mkX x y x0 (g.1.get j).1 * mkX x y x0 (g.1.get j).2) =
      ∑ j : Fin g.1.length, mkX x y x0' (g.1.get j).1 * mkX x y x0' (g.1.get j).2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := h0 (g.1.get j) (List.get_mem _ _)
    rw [hmk _ hj.1, hmk _ hj.2]
  rw [hsum]

private structure GoodCircuit (N : ℕ) (p : MvPolynomial (Fin N) ℤ) where
  extra : ℕ
  out : Fin (3 + N + extra)
  hout0 : out.val ≠ 0
  gates : List (List (Fin (3 + N + extra) × Fin (3 + N + extra)) × ℤ)
  hnonempty : ∀ g ∈ gates, 0 < g.1.length
  hno0 : ∀ g ∈ gates, ∀ pr ∈ g.1, pr.1.val ≠ 0 ∧ pr.2.val ≠ 0
  hsound : ∀ (x : Fin N → ℤ) (y : Fin extra → ℤ) (x0 : ℤ),
    (∀ g ∈ gates, gateHolds (mkX x y x0) g) → mkX x y x0 out = MvPolynomial.eval x p
  hcomp : ∀ (x : Fin N → ℤ) (x0 : ℤ), ∃ y : Fin extra → ℤ,
    ∀ g ∈ gates, gateHolds (mkX x y x0) g

private lemma mkX_one {N e : ℕ} (x : Fin N → ℤ) (y : Fin e → ℤ) (x0 : ℤ) :
    mkX x y x0 ⟨1, by omega⟩ = 1 := by simp [mkX]

private lemma mkX_two {N e : ℕ} (x : Fin N → ℤ) (y : Fin e → ℤ) (x0 : ℤ) :
    mkX x y x0 ⟨2, by omega⟩ = -1 := by simp [mkX]

private lemma mkX_var {N e : ℕ} (x : Fin N → ℤ) (y : Fin e → ℤ) (x0 : ℤ) (i : Fin N) :
    mkX x y x0 ⟨3 + i.val, by omega⟩ = x i := by
  have h2 : 3 + i.val ≠ 1 := by omega
  have h3 : 3 + i.val ≠ 2 := by omega
  have h4 : 3 + i.val < 3 + N := by omega
  simp [mkX, h2, h3, h4]

private lemma mkX_extra {N e : ℕ} (x : Fin N → ℤ) (y : Fin e → ℤ) (x0 : ℤ) (j : Fin e) :
    mkX x y x0 ⟨3 + N + j.val, by omega⟩ = y j := by
  have h2 : 3 + N + j.val ≠ 1 := by omega
  have h3 : 3 + N + j.val ≠ 2 := by omega
  have h4 : ¬ (3 + N + j.val < 3 + N) := by omega
  simp [mkX, h2, h3, h4]

private lemma gateHolds_one {V : ℕ} (X : Fin V → ℤ) (p : Fin V × Fin V) (r : ℤ) :
    gateHolds X ([p], r) ↔ X p.1 * X p.2 = r := by
  unfold gateHolds; simp

private lemma gateHolds_two {V : ℕ} (X : Fin V → ℤ) (p1 p2 : Fin V × Fin V) (r : ℤ) :
    gateHolds X ([p1, p2], r) ↔ X p1.1 * X p1.2 + X p2.1 * X p2.2 = r := by
  unfold gateHolds; simp [Fin.sum_univ_two]

private lemma gateHolds_three {V : ℕ} (X : Fin V → ℤ) (p1 p2 p3 : Fin V × Fin V) (r : ℤ) :
    gateHolds X ([p1, p2, p3], r) ↔
      X p1.1 * X p1.2 + X p2.1 * X p2.2 + X p3.1 * X p3.2 = r := by
  unfold gateHolds; simp [Fin.sum_univ_three, add_assoc]

private def gcConst {N : ℕ} (a : ℤ) : GoodCircuit N (MvPolynomial.C a) where
  extra := 1
  out := ⟨3 + N, by omega⟩
  hout0 := by simp
  gates := [([(⟨3 + N, by omega⟩, ⟨1, by omega⟩)], a)]
  hnonempty := by intro g hg; simp at hg; subst hg; simp
  hno0 := by intro g hg pr hpr; simp at hg; subst hg; simp at hpr; rcases hpr with rfl; simp
  hsound := by
    intro x y x0 hg
    have h1 := (gateHolds_one _ _ _).mp (hg _ (List.mem_singleton_self _))
    rw [mkX_one, mul_one] at h1
    simpa [MvPolynomial.eval_C] using h1
  hcomp := by
    intro x x0
    refine ⟨fun _ => a, fun g hg => ?_⟩
    simp at hg; subst hg
    rw [gateHolds_one, mkX_one, mul_one,
      show (⟨3 + N, by omega⟩ : Fin (3 + N + 1)) = ⟨3 + N + (0 : Fin 1).val, by omega⟩ by rfl,
      mkX_extra]

private def gcAdd {N : ℕ} {p q : MvPolynomial (Fin N) ℤ}
    (Cp : GoodCircuit N p) (Cq : GoodCircuit N q) : GoodCircuit N (p + q) :=
  let e1 := Cp.extra
  let e2 := Cq.extra
  let etot := e1 + e2 + 1
  let f1 : Fin (3 + N + e1) → Fin (3 + N + etot) := fun i => ⟨i.val, by omega⟩
  let f2 : Fin (3 + N + e2) → Fin (3 + N + etot) := fun i =>
    if hi : i.val < 3 + N then ⟨i.val, by omega⟩ else ⟨i.val + e1, by omega⟩
  let outIdx : Fin (3 + N + etot) := ⟨3 + N + e1 + e2, by omega⟩
  let addG : List (Fin (3 + N + etot) × Fin (3 + N + etot)) × ℤ :=
    ([(f1 Cp.out, ⟨1, by omega⟩), (f2 Cq.out, ⟨1, by omega⟩), (outIdx, ⟨2, by omega⟩)], 0)
  have hf1_eq : ∀ (x : Fin N → ℤ) (y : Fin etot → ℤ) (x0 : ℤ),
      mkX x y x0 ∘ f1 = mkX x (fun j => y ⟨j.val, by omega⟩) x0 := by
    intro x y x0; funext i
    simp only [Function.comp_apply, f1, mkX]
  have hf2_eq : ∀ (x : Fin N → ℤ) (y : Fin etot → ℤ) (x0 : ℤ),
      mkX x y x0 ∘ f2 = mkX x (fun j => y ⟨e1 + j.val, by omega⟩) x0 := by
    intro x y x0; funext i
    by_cases hi : i.val < 3 + N
    · simp only [Function.comp_apply, f2, hi, ↓reduceDIte, mkX]
    · have h0 : i.val ≠ 0 := by omega
      have h1 : i.val ≠ 1 := by omega
      have h2 : i.val ≠ 2 := by omega
      have h0' : i.val + e1 ≠ 0 := by omega
      have h1' : i.val + e1 ≠ 1 := by omega
      have h2' : i.val + e1 ≠ 2 := by omega
      have hi' : ¬ (i.val + e1 < 3 + N) := by omega
      dsimp only [Function.comp_apply, f2, mkX]
      simp only [hi, h0, h1, h2, h0', h1', h2', hi', ↓reduceDIte]
      exact congrArg y (Fin.ext (by dsimp; omega))
  have hf2_ne0 : ∀ i : Fin (3 + N + e2), i.val ≠ 0 → (f2 i).val ≠ 0 := by
    intro i hi; dsimp [f2]; split_ifs with h
    · exact hi
    · dsimp; omega
  { extra := etot
    out := outIdx
    hout0 := by dsimp [outIdx]; omega
    gates := Cp.gates.map (mapGate f1) ++ Cq.gates.map (mapGate f2) ++ [addG]
    hnonempty := by
      intro g hg
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with (⟨g0, hg0, rfl⟩ | ⟨g0, hg0, rfl⟩) | rfl
      · simpa [mapGate] using Cp.hnonempty g0 hg0
      · simpa [mapGate] using Cq.hnonempty g0 hg0
      · simp [addG]
    hno0 := by
      intro g hg pr hpr
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with (⟨g0, hg0, rfl⟩ | ⟨g0, hg0, rfl⟩) | rfl
      · simp only [mapGate, List.mem_map] at hpr
        rcases hpr with ⟨p0, hp0, rfl⟩
        exact Cp.hno0 g0 hg0 p0 hp0
      · simp only [mapGate, List.mem_map] at hpr
        rcases hpr with ⟨p0, hp0, rfl⟩
        have h0 := Cq.hno0 g0 hg0 p0 hp0
        exact ⟨hf2_ne0 _ h0.1, hf2_ne0 _ h0.2⟩
      · simp only [addG, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl
        · exact ⟨Cp.hout0, by simp⟩
        · exact ⟨hf2_ne0 _ Cq.hout0, by simp⟩
        · exact ⟨by dsimp [outIdx]; omega, by simp⟩
    hsound := by
      intro x y x0 hg
      have hp1 : ∀ g ∈ Cp.gates, gateHolds (mkX x (fun j => y ⟨j.val, by omega⟩) x0) g := by
        intro g hg0
        have := hg _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hg0)))
        rwa [gateHolds_map, hf1_eq] at this
      have hq1 : ∀ g ∈ Cq.gates, gateHolds (mkX x (fun j => y ⟨e1 + j.val, by omega⟩) x0) g := by
        intro g hg0
        have := hg _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hg0)))
        rwa [gateHolds_map, hf2_eq] at this
      have hadd := (gateHolds_three _ _ _ _ _).mp
        (hg addG (List.mem_append_right _ (List.mem_singleton_self _)))
      rw [mkX_one, mkX_two] at hadd
      have h1 : mkX x y x0 (f1 Cp.out) = MvPolynomial.eval x p := by
        change (mkX x y x0 ∘ f1) Cp.out = _
        rw [hf1_eq]; exact Cp.hsound x _ x0 hp1
      have h2 : mkX x y x0 (f2 Cq.out) = MvPolynomial.eval x q := by
        change (mkX x y x0 ∘ f2) Cq.out = _
        rw [hf2_eq]; exact Cq.hsound x _ x0 hq1
      rw [h1, h2] at hadd
      rw [map_add]
      linarith
    hcomp := by
      intro x x0
      obtain ⟨y1, hy1⟩ := Cp.hcomp x x0
      obtain ⟨y2, hy2⟩ := Cq.hcomp x x0
      let y : Fin etot → ℤ := fun j =>
        if h1 : j.val < e1 then y1 ⟨j.val, h1⟩
        else if h2 : j.val < e1 + e2 then y2 ⟨j.val - e1, by omega⟩
        else MvPolynomial.eval x p + MvPolynomial.eval x q
      refine ⟨y, fun g hg => ?_⟩
      have hy1_eq : (fun j : Fin e1 => y ⟨j.val, by omega⟩) = y1 := by
        funext j; simp only [y, j.isLt, ↓reduceDIte]; rfl
      have hy2_eq : (fun j : Fin e2 => y ⟨e1 + j.val, by omega⟩) = y2 := by
        funext j
        have hlt1 : ¬ (e1 + j.val < e1) := by omega
        have hlt2 : e1 + j.val < e1 + e2 := by omega
        dsimp only [y]
        simp only [hlt1, hlt2, ↓reduceDIte]
        exact congrArg y2 (Fin.ext (by dsimp; omega))
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with (⟨g0, hg0, rfl⟩ | ⟨g0, hg0, rfl⟩) | rfl
      · rw [gateHolds_map, hf1_eq, hy1_eq]; exact hy1 g0 hg0
      · rw [gateHolds_map, hf2_eq, hy2_eq]; exact hy2 g0 hg0
      · rw [gateHolds_three, mkX_one, mkX_two]
        have h1 : mkX x y x0 (f1 Cp.out) = MvPolynomial.eval x p := by
          change (mkX x y x0 ∘ f1) Cp.out = _
          rw [hf1_eq, hy1_eq]; exact Cp.hsound x y1 x0 hy1
        have h2 : mkX x y x0 (f2 Cq.out) = MvPolynomial.eval x q := by
          change (mkX x y x0 ∘ f2) Cq.out = _
          rw [hf2_eq, hy2_eq]; exact Cq.hsound x y2 x0 hy2
        have h3 : mkX x y x0 outIdx = MvPolynomial.eval x p + MvPolynomial.eval x q := by
          have heq : outIdx = ⟨3 + N + (⟨e1 + e2, by omega⟩ : Fin etot).val, by omega⟩ := by
            ext; dsimp [outIdx]; omega
          rw [heq, mkX_extra]
          have hlt1 : ¬ (e1 + e2 < e1) := by omega
          have hlt2 : ¬ (e1 + e2 < e1 + e2) := by omega
          dsimp only [y]; simp only [hlt1, hlt2, ↓reduceDIte]
        rw [h1, h2, h3]; ring }

private def gcMulX {N : ℕ} {p : MvPolynomial (Fin N) ℤ} (v : Fin N)
    (Cp : GoodCircuit N p) : GoodCircuit N (p * MvPolynomial.X v) :=
  let e1 := Cp.extra
  let etot := e1 + 1
  let f1 : Fin (3 + N + e1) → Fin (3 + N + etot) := fun i => ⟨i.val, by omega⟩
  let outIdx : Fin (3 + N + etot) := ⟨3 + N + e1, by omega⟩
  let mulG : List (Fin (3 + N + etot) × Fin (3 + N + etot)) × ℤ :=
    ([(f1 Cp.out, ⟨3 + v.val, by omega⟩), (outIdx, ⟨2, by omega⟩)], 0)
  have hf1_eq : ∀ (x : Fin N → ℤ) (y : Fin etot → ℤ) (x0 : ℤ),
      mkX x y x0 ∘ f1 = mkX x (fun j => y ⟨j.val, by omega⟩) x0 := by
    intro x y x0; funext i
    simp only [Function.comp_apply, f1, mkX]
  { extra := etot
    out := outIdx
    hout0 := by dsimp [outIdx]; omega
    gates := Cp.gates.map (mapGate f1) ++ [mulG]
    hnonempty := by
      intro g hg
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨g0, hg0, rfl⟩ | rfl
      · simpa [mapGate] using Cp.hnonempty g0 hg0
      · simp [mulG]
    hno0 := by
      intro g hg pr hpr
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨g0, hg0, rfl⟩ | rfl
      · simp only [mapGate, List.mem_map] at hpr
        rcases hpr with ⟨p0, hp0, rfl⟩
        exact Cp.hno0 g0 hg0 p0 hp0
      · simp only [mulG, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · exact ⟨Cp.hout0, by simp⟩
        · exact ⟨by dsimp [outIdx]; omega, by simp⟩
    hsound := by
      intro x y x0 hg
      have hp1 : ∀ g ∈ Cp.gates, gateHolds (mkX x (fun j => y ⟨j.val, by omega⟩) x0) g := by
        intro g hg0
        have := hg _ (List.mem_append_left _ (List.mem_map_of_mem hg0))
        rwa [gateHolds_map, hf1_eq] at this
      have hmul := (gateHolds_two _ _ _ _).mp
        (hg mulG (List.mem_append_right _ (List.mem_singleton_self _)))
      rw [mkX_var, mkX_two] at hmul
      have h1 : mkX x y x0 (f1 Cp.out) = MvPolynomial.eval x p := by
        change (mkX x y x0 ∘ f1) Cp.out = _
        rw [hf1_eq]; exact Cp.hsound x _ x0 hp1
      rw [h1] at hmul
      rw [map_mul, MvPolynomial.eval_X]
      linarith
    hcomp := by
      intro x x0
      obtain ⟨y1, hy1⟩ := Cp.hcomp x x0
      let y : Fin etot → ℤ := fun j =>
        if h1 : j.val < e1 then y1 ⟨j.val, h1⟩ else MvPolynomial.eval x p * x v
      refine ⟨y, fun g hg => ?_⟩
      have hy1_eq : (fun j : Fin e1 => y ⟨j.val, by omega⟩) = y1 := by
        funext j; simp only [y, j.isLt, ↓reduceDIte]; rfl
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨g0, hg0, rfl⟩ | rfl
      · rw [gateHolds_map, hf1_eq, hy1_eq]; exact hy1 g0 hg0
      · rw [gateHolds_two, mkX_var, mkX_two]
        have h1 : mkX x y x0 (f1 Cp.out) = MvPolynomial.eval x p := by
          change (mkX x y x0 ∘ f1) Cp.out = _
          rw [hf1_eq, hy1_eq]; exact Cp.hsound x y1 x0 hy1
        have h3 : mkX x y x0 outIdx = MvPolynomial.eval x p * x v := by
          have heq : outIdx = ⟨3 + N + (⟨e1, by omega⟩ : Fin etot).val, by omega⟩ := rfl
          rw [heq, mkX_extra]
          have hlt : ¬ (e1 < e1) := by omega
          simp only [y, hlt, ↓reduceDIte]
        rw [h1, h3]; ring }

private lemma exists_goodCircuit {N : ℕ} (p : MvPolynomial (Fin N) ℤ) :
    Nonempty (GoodCircuit N p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨gcConst a⟩
  | add p q hp hq =>
    obtain ⟨Cp⟩ := hp; obtain ⟨Cq⟩ := hq
    exact ⟨gcAdd Cp Cq⟩
  | mul_X p v hp =>
    obtain ⟨Cp⟩ := hp
    exact ⟨gcMulX v Cp⟩

lemma exists_gateSys_of_REPred {W : ℕ → Prop} (hW : REPred W) :
    ∃ S : GateSys, ∀ e : ℕ, W e ↔ ∃ X : Fin S.V → ℤ, S.sat e X := by
  obtain ⟨m, Q0, hQ0⟩ := DprmCore.dprm_int' 1 _ (DprmCore.rePred_fin1 hW)
  let ren : Fin 1 ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ => 0) Fin.succ
  let Q : MvPolynomial (Fin (m + 1)) ℤ := MvPolynomial.rename ren Q0
  have hQ : ∀ e : ℕ, W e ↔ ∃ x : Fin (m + 1) → ℤ, x 0 = (e : ℤ) ∧ MvPolynomial.eval x Q = 0 := by
    intro e
    have h1 := hQ0 ![e]
    have hW1 : W e ↔ (∃ t : Fin m → ℤ,
        MvPolynomial.eval (Sum.elim (fun i : Fin 1 => ((![e] i : ℕ) : ℤ)) t) Q0 = 0) := h1
    rw [hW1]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Fin.cons (e : ℤ) t, by simp, ?_⟩
      rw [MvPolynomial.eval_rename]
      have hfn : (Fin.cons (e : ℤ) t ∘ ren) = Sum.elim (fun i : Fin 1 => ((![e] i : ℕ) : ℤ)) t := by
        funext s; rcases s with i | j
        · rw [Fin.fin_one_eq_zero i]; rfl
        · rfl
      rw [hfn]; exact ht
    · rintro ⟨x, hx0, hxeq⟩
      refine ⟨fun j => x j.succ, ?_⟩
      rw [MvPolynomial.eval_rename] at hxeq
      have hfn : Sum.elim (fun i : Fin 1 => ((![e] i : ℕ) : ℤ)) (fun j => x j.succ) = x ∘ ren := by
        funext s; rcases s with i | j
        · rw [Fin.fin_one_eq_zero i]; simpa [ren] using hx0.symm
        · rfl
      rw [hfn]; exact hxeq
  obtain ⟨C⟩ := exists_goodCircuit Q
  let V := 3 + (m + 1) + C.extra
  let gIn : List (Fin V × Fin V) × ℤ := ([(⟨0, by omega⟩, ⟨1, by omega⟩)], 0)
  let gOne : List (Fin V × Fin V) × ℤ := ([(⟨1, by omega⟩, ⟨1, by omega⟩)], 1)
  let gNeg : List (Fin V × Fin V) × ℤ := ([(⟨2, by omega⟩, ⟨1, by omega⟩)], -1)
  let gX0 : List (Fin V × Fin V) × ℤ :=
    ([(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨3, by omega⟩, ⟨2, by omega⟩)], 0)
  let gOut : List (Fin V × Fin V) × ℤ := ([(C.out, ⟨1, by omega⟩)], 0)
  let allGates : List (List (Fin V × Fin V) × ℤ) := [gIn, gOne, gNeg, gX0, gOut] ++ C.gates
  have hall_ne : ∀ g ∈ allGates, 0 < g.1.length := by
    intro g hg
    simp only [allGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl | rfl | rfl | rfl) | hC
    · simp [gIn]
    · simp [gOne]
    · simp [gNeg]
    · simp [gX0]
    · simp [gOut]
    · exact C.hnonempty g hC
  let S : GateSys := {
    V := V
    G := allGates.length
    hV := by dsimp [V]; omega
    hG := by simp [allGates]
    terms := fun g => (allGates.get g).1
    hterms := fun g => hall_ne _ (List.get_mem _ _)
    rhs := fun g => (allGates.get g).2
  }
  have hG0 : 0 < S.G := S.hG
  have hG1 : 1 < S.G := by simp [S, allGates]
  have hG2 : 2 < S.G := by simp [S, allGates]
  have hG3 : 3 < S.G := by simp [S, allGates]
  have hG4 : 4 < S.G := by simp [S, allGates]
  have hget0 : allGates.get ⟨0, hG0⟩ = gIn := rfl
  have hget1 : allGates.get ⟨1, hG1⟩ = gOne := rfl
  have hget2 : allGates.get ⟨2, hG2⟩ = gNeg := rfl
  have hget3 : allGates.get ⟨3, hG3⟩ = gX0 := rfl
  have hget4 : allGates.get ⟨4, hG4⟩ = gOut := rfl
  refine ⟨S, fun e => ?_⟩
  rw [hQ e]
  constructor
  · rintro ⟨x, hx0, hxeq⟩
    obtain ⟨y, hy⟩ := C.hcomp x (e : ℤ)
    refine ⟨mkX x y (e : ℤ), fun g => ?_⟩
    rcases g with ⟨gi, hgi⟩
    match gi, hgi with
    | 0, _ =>
      change gateHolds (mkX x y (e : ℤ)) ((allGates.get ⟨0, hG0⟩).1, (e : ℤ))
      rw [hget0, gateHolds_one, mkX_one, mul_one]; simp [mkX]
    | 1, _ =>
      change gateHolds (mkX x y (e : ℤ)) (allGates.get ⟨1, hG1⟩)
      rw [hget1, gateHolds_one, mkX_one]; ring
    | 2, _ =>
      change gateHolds (mkX x y (e : ℤ)) (allGates.get ⟨2, hG2⟩)
      rw [hget2, gateHolds_one, mkX_one, mkX_two]; ring
    | 3, _ =>
      change gateHolds (mkX x y (e : ℤ)) (allGates.get ⟨3, hG3⟩)
      rw [hget3, gateHolds_two, mkX_one, mkX_two,
        show (⟨3, by omega⟩ : Fin V) = ⟨3 + (0 : Fin (m + 1)).val, by omega⟩ by rfl,
        mkX_var, show mkX x y (e : ℤ) ⟨0, by omega⟩ = (e : ℤ) by simp [mkX], hx0]
      ring
    | 4, _ =>
      change gateHolds (mkX x y (e : ℤ)) (allGates.get ⟨4, hG4⟩)
      rw [hget4, gateHolds_one, mkX_one, mul_one, C.hsound x y (e : ℤ) hy, hxeq]
    | j + 5, hgi =>
      have hj : j < C.gates.length := by simp [S, allGates] at hgi; omega
      have hget : allGates.get ⟨j + 5, hgi⟩ = C.gates.get ⟨j, hj⟩ := by
        simp [allGates]
      change gateHolds (mkX x y (e : ℤ)) (allGates.get ⟨j + 5, hgi⟩)
      rw [hget]
      exact hy _ (List.get_mem _ _)
  · rintro ⟨X, hX⟩
    have h1sq : X ⟨1, by dsimp [S, V]; omega⟩ * X ⟨1, by dsimp [S, V]; omega⟩ = 1 := by
      have h1 : gateHolds X (allGates.get ⟨1, hG1⟩) := hX ⟨1, hG1⟩
      rwa [hget1, gateHolds_one] at h1
    let sgn : ℤ := X ⟨1, by dsimp [S, V]; omega⟩
    have hsgn_sq : sgn * sgn = 1 := h1sq
    let X' : Fin V → ℤ := fun i => sgn * X i
    have hX' : S.sat e X' := by
      intro g
      have hg := hX g
      dsimp [GateSys.sat] at hg ⊢
      have hsum : (∑ j : Fin (S.terms g).length,
          X' (S.terms g)[j.val].1 * X' (S.terms g)[j.val].2) =
          ∑ j : Fin (S.terms g).length, X (S.terms g)[j.val].1 * X (S.terms g)[j.val].2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [X']
        calc (sgn * X (S.terms g)[j.val].1) * (sgn * X (S.terms g)[j.val].2)
            = (sgn * sgn) * (X (S.terms g)[j.val].1 * X (S.terms g)[j.val].2) := by ring
          _ = X (S.terms g)[j.val].1 * X (S.terms g)[j.val].2 := by rw [hsgn_sq, one_mul]
      rw [hsum]; exact hg
    have hX'1 : X' ⟨1, by omega⟩ = 1 := hsgn_sq
    have hX'0 : X' ⟨0, by omega⟩ = (e : ℤ) := by
      have h0 : gateHolds X' ((allGates.get ⟨0, hG0⟩).1, (e : ℤ)) := hX' ⟨0, hG0⟩
      rw [hget0, gateHolds_one, hX'1, mul_one] at h0; exact h0
    have hX'2 : X' ⟨2, by omega⟩ = -1 := by
      have h2 : gateHolds X' (allGates.get ⟨2, hG2⟩) := hX' ⟨2, hG2⟩
      rw [hget2, gateHolds_one, hX'1, mul_one] at h2; exact h2
    let x : Fin (m + 1) → ℤ := fun i => X' ⟨3 + i.val, by omega⟩
    let y : Fin C.extra → ℤ := fun j => X' ⟨3 + (m + 1) + j.val, by omega⟩
    have hX'_eq : X' = mkX x y (e : ℤ) := by
      funext ⟨i, hi⟩
      dsimp only [mkX]
      by_cases h0 : i = 0
      · subst h0; simp only [↓reduceDIte]; exact hX'0
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : i = 1
        · subst h1; simp only [↓reduceDIte]; exact hX'1
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : i = 2
          · subst h2; simp only [↓reduceDIte]; exact hX'2
          · simp only [h2, ↓reduceDIte]
            by_cases h3 : i < 3 + (m + 1)
            · simp only [h3, ↓reduceDIte]; dsimp [x]; exact congrArg X' (Fin.ext (by dsimp; omega))
            · simp only [h3, ↓reduceDIte]; dsimp [y]; exact congrArg X' (Fin.ext (by dsimp; omega))
    have hx0 : x 0 = (e : ℤ) := by
      have h3 : gateHolds X' (allGates.get ⟨3, hG3⟩) := hX' ⟨3, hG3⟩
      rw [hget3, gateHolds_two, hX'0, hX'1, hX'2] at h3
      dsimp [x]; linarith
    have hC_holds : ∀ g ∈ C.gates, gateHolds (mkX x y (e : ℤ)) g := by
      intro g hg
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
      have hj : j.val + 5 < S.G := by simp [S, allGates]
      have hsat : gateHolds X' (allGates.get ⟨j.val + 5, hj⟩) := by
        have h := hX' ⟨j.val + 5, hj⟩
        dsimp [GateSys.sat, S] at h
        exact h
      have hget : allGates.get ⟨j.val + 5, hj⟩ = C.gates.get j := by simp [allGates]
      rw [hget, hX'_eq] at hsat
      exact hsat
    have hout0 : MvPolynomial.eval x Q = 0 := by
      have h4 : gateHolds X' (allGates.get ⟨4, hG4⟩) := hX' ⟨4, hG4⟩
      rw [hget4, gateHolds_one, hX'1, mul_one, hX'_eq, C.hsound x y (e : ℤ) hC_holds] at h4
      exact h4
    exact ⟨x, hx0, hout0⟩

/-! ### Part 2: Base-100 digit vectors for Lemma 2.3 (no hyperplanes needed) -/

private lemma base100_unique : ∀ (D : ℕ) (f : Fin D → ℤ) (top : ℤ),
    (∀ i : Fin D, |f i| < 50) →
    (∑ i : Fin D, f i * (100 : ℤ) ^ i.val) + top * (100 : ℤ) ^ D = 0 →
    top = 0 ∧ ∀ i : Fin D, f i = 0
  | 0, f, top, _, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_zero, mul_one] at hsum
    exact ⟨hsum, fun i => i.elim0⟩
  | D + 1, f, top, hbound, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    have hdvd : (100 : ℤ) ∣ f 0 := by
      refine ⟨-(∑ i : Fin D, f i.succ * (100 : ℤ) ^ i.val + top * (100 : ℤ) ^ D), ?_⟩
      have h1 : (∑ i : Fin D, f i.succ * (100 : ℤ) ^ i.succ.val) =
          100 * ∑ i : Fin D, f i.succ * (100 : ℤ) ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ']; ring
      rw [Fin.val_zero, pow_zero, mul_one, h1, pow_succ'] at hsum
      linarith
    have hf0 : f 0 = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have hb := hbound 0
      rw [hq, abs_mul, show |(100 : ℤ)| = 100 by norm_num] at hb
      have hq0 : q = 0 := by
        rcases lt_trichotomy q 0 with h | h | h
        · have : 1 ≤ |q| := by rw [abs_of_neg h]; omega
          linarith
        · exact h
        · have : 1 ≤ |q| := by rw [abs_of_pos h]; omega
          linarith
      rw [hq, hq0, mul_zero]
    rw [hf0, Fin.val_zero, pow_zero, mul_one, zero_add] at hsum
    have hrest : (∑ i : Fin D, f i.succ * (100 : ℤ) ^ i.val) + top * (100 : ℤ) ^ D = 0 := by
      have h1 : (∑ i : Fin D, f i.succ * (100 : ℤ) ^ i.succ.val) =
          100 * ∑ i : Fin D, f i.succ * (100 : ℤ) ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ']; ring
      rw [h1, pow_succ'] at hsum
      linarith
    obtain ⟨htop, htail⟩ := base100_unique D (fun i => f i.succ) top (fun i => hbound i.succ) hrest
    refine ⟨htop, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact hf0
    | succ j => exact htail j

inductive Coord (S : GateSys) where
  | star
  | beta
  | wire (w : Fin S.V)
  | gate (g : Fin S.G)
  | slot (g : Fin S.G) (j : Fin (S.terms g).length)
  | copyL (g : Fin S.G) (j : Fin (S.terms g).length)
  | copyR (g : Fin S.G) (j : Fin (S.terms g).length)
  deriving DecidableEq

instance (S : GateSys) : Fintype (Coord S) :=
  let e : Coord S ≃
      Unit ⊕ Unit ⊕ Fin S.V ⊕ Fin S.G ⊕
      ((g : Fin S.G) × Fin (S.terms g).length) ⊕
      ((g : Fin S.G) × Fin (S.terms g).length) ⊕
      ((g : Fin S.G) × Fin (S.terms g).length) :=
    { toFun := fun
        | .star => Sum.inl ()
        | .beta => Sum.inr (Sum.inl ())
        | .wire w => Sum.inr (Sum.inr (Sum.inl w))
        | .gate g => Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))
        | .slot g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))
        | .copyL g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))))
        | .copyR g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, j⟩)))))
      invFun := fun
        | Sum.inl () => .star
        | Sum.inr (Sum.inl ()) => .beta
        | Sum.inr (Sum.inr (Sum.inl w)) => .wire w
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl g))) => .gate g
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))) => .slot g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))) => .copyL g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, j⟩))))) => .copyR g j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | w | g | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

inductive PosIdx (S : GateSys) where
  | pStar
  | pBeta
  | pWire (w : Fin S.V)
  | pLeft (g : Fin S.G) (j : Fin (S.terms g).length)
  | pRight (g : Fin S.G) (j : Fin (S.terms g).length)
  | pCopy1L (g : Fin S.G) (j : Fin (S.terms g).length)
  | pCopy2L (g : Fin S.G) (j : Fin (S.terms g).length)
  | pCopy1R (g : Fin S.G) (j : Fin (S.terms g).length)
  | pCopy2R (g : Fin S.G) (j : Fin (S.terms g).length)
  deriving DecidableEq

instance (S : GateSys) : Fintype (PosIdx S) :=
  let Slot := (g : Fin S.G) × Fin (S.terms g).length
  let e : PosIdx S ≃
      Unit ⊕ Unit ⊕ Fin S.V ⊕ Slot ⊕ Slot ⊕ Slot ⊕ Slot ⊕ Slot ⊕ Slot :=
    { toFun := fun
        | .pStar => Sum.inl ()
        | .pBeta => Sum.inr (Sum.inl ())
        | .pWire w => Sum.inr (Sum.inr (Sum.inl w))
        | .pLeft g j => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))
        | .pRight g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))
        | .pCopy1L g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))))
        | .pCopy2L g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))))
        | .pCopy1R g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))))))
        | .pCopy2R g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, j⟩)))))))
      invFun := fun
        | Sum.inl () => .pStar
        | Sum.inr (Sum.inl ()) => .pBeta
        | Sum.inr (Sum.inr (Sum.inl w)) => .pWire w
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))) => .pLeft g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))) => .pRight g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))) => .pCopy1L g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))))) => .pCopy2L g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))))) => .pCopy1R g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, j⟩))))))) => .pCopy2R g j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨⟩ | w | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

def basis {S : GateSys} (c0 : Coord S) : Coord S → ℤ :=
  fun c => if c = c0 then 1 else 0

def vecOf {S : GateSys} : PosIdx S → (Coord S → ℤ)
  | .pStar => basis .star
  | .pBeta => basis .beta
  | .pWire w => basis (.wire w)
  | .pLeft g j => basis (.slot g j)
  | .pRight g j => fun c => basis (.gate g) c - basis (.slot g j) c
  | .pCopy1L g j => fun c => basis (.copyL g j) c - basis (.wire ((S.terms g).get j).1) c
  | .pCopy2L g j => fun c => basis (.copyL g j) c - basis (.slot g j) c
  | .pCopy1R g j => fun c => basis (.copyR g j) c - basis (.wire ((S.terms g).get j).2) c
  | .pCopy2R g j => fun c => basis (.copyR g j) c - basis (.gate g) c + basis (.slot g j) c

lemma vecOf_abs_le_one {S : GateSys} (x : PosIdx S) (c : Coord S) : |vecOf x c| ≤ 1 := by
  cases x <;> cases c <;> simp [vecOf, basis] <;> split_ifs <;> norm_num

lemma vecOf_star_eq_one {S : GateSys} {x : PosIdx S} (h : vecOf x .star = 1) : x = .pStar := by
  cases x <;> simp [vecOf, basis] at h ⊢

lemma vecOf_beta_eq_one {S : GateSys} {x : PosIdx S} (h : vecOf x .beta = 1) : x = .pBeta := by
  cases x <;> simp [vecOf, basis] at h ⊢

lemma vecOf_wire_eq_one {S : GateSys} {x : PosIdx S} {w : Fin S.V}
    (h : vecOf x (.wire w) = 1) : x = .pWire w := by
  cases x <;> simp [vecOf, basis] at h ⊢
  · exact h.symm
  · split_ifs at h; omega
  · split_ifs at h; omega

lemma vecOf_copyL_eq_one {S : GateSys} {x : PosIdx S} {g : Fin S.G} {j : Fin (S.terms g).length}
    (h : vecOf x (.copyL g j) = 1) : x = .pCopy1L g j ∨ x = .pCopy2L g j := by
  cases x <;> simp [vecOf, basis] at h ⊢
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨h.1.symm, h.2.symm⟩

lemma vecOf_copyR_eq_one {S : GateSys} {x : PosIdx S} {g : Fin S.G} {j : Fin (S.terms g).length}
    (h : vecOf x (.copyR g j) = 1) : x = .pCopy1R g j ∨ x = .pCopy2R g j := by
  cases x <;> simp [vecOf, basis] at h ⊢
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨h.1.symm, h.2.symm⟩

lemma vecOf_gate_eq_one {S : GateSys} {x : PosIdx S} {g : Fin S.G}
    (h : vecOf x (.gate g) = 1) : ∃ j : Fin (S.terms g).length, x = .pRight g j := by
  cases x <;> simp [vecOf, basis] at h ⊢
  · rcases h with rfl; exact ⟨rfl, _, HEq.rfl⟩
  · split_ifs at h; omega

lemma vecOf_slot_eq_one {S : GateSys} {x : PosIdx S} {g : Fin S.G} {j : Fin (S.terms g).length}
    (h : vecOf x (.slot g j) = 1) : x = .pLeft g j ∨ x = .pCopy2R g j := by
  cases x <;> simp [vecOf, basis] at h ⊢
  · exact ⟨h.1.symm, h.2.symm⟩
  · split_ifs at h; omega
  · split_ifs at h; omega
  · exact ⟨h.1.symm, h.2.symm⟩

lemma vecOf_slot_eq_neg_one {S : GateSys} {x : PosIdx S} {g : Fin S.G} {j : Fin (S.terms g).length}
    (h : vecOf x (.slot g j) = -1) : x = .pRight g j ∨ x = .pCopy2L g j := by
  cases x <;> simp [vecOf, basis] at h ⊢
  · split_ifs at h
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨h.1.symm, h.2.symm⟩
  · split_ifs at h

lemma vecOf_injective {S : GateSys} : Function.Injective (@vecOf S) := by
  intro x y hxy
  have hc : ∀ c, vecOf x c = vecOf y c := fun c => congrFun hxy c
  cases x with
  | pStar => exact (vecOf_star_eq_one (by simpa [vecOf, basis] using (hc .star).symm)).symm
  | pBeta => exact (vecOf_beta_eq_one (by simpa [vecOf, basis] using (hc .beta).symm)).symm
  | pWire w => exact (vecOf_wire_eq_one (by simpa [vecOf, basis] using (hc (.wire w)).symm)).symm
  | pLeft g j =>
    rcases vecOf_slot_eq_one (by simpa [vecOf, basis] using (hc (.slot g j)).symm) with rfl | rfl
    · rfl
    · have := hc (.copyR g j); simp [vecOf, basis] at this
  | pRight g j =>
    obtain ⟨j', rfl⟩ := vecOf_gate_eq_one (by simpa [vecOf, basis] using (hc (.gate g)).symm)
    have h1 := hc (.slot g j)
    simp [vecOf, basis] at h1
    rw [h1]
  | pCopy1L g j =>
    rcases vecOf_copyL_eq_one (by simpa [vecOf, basis] using (hc (.copyL g j)).symm) with rfl | rfl
    · rfl
    · have := hc (.slot g j); simp [vecOf, basis] at this
  | pCopy2L g j =>
    rcases vecOf_copyL_eq_one (by simpa [vecOf, basis] using (hc (.copyL g j)).symm) with rfl | rfl
    · have := hc (.slot g j); simp [vecOf, basis] at this
    · rfl
  | pCopy1R g j =>
    rcases vecOf_copyR_eq_one (by simpa [vecOf, basis] using (hc (.copyR g j)).symm) with rfl | rfl
    · rfl
    · have := hc (.gate g); simp [vecOf, basis] at this
  | pCopy2R g j =>
    rcases vecOf_copyR_eq_one (by simpa [vecOf, basis] using (hc (.copyR g j)).symm) with rfl | rfl
    · have := hc (.gate g); simp [vecOf, basis] at this
    · rfl

lemma vecOf_no_midpoint {S : GateSys} (x y z : PosIdx S)
    (h : ∀ c, 2 * vecOf x c = vecOf y c + vecOf z c) : x = y ∧ x = z := by
  have h1 : ∀ c, vecOf x c = 1 → vecOf y c = 1 ∧ vecOf z c = 1 := by
    intro c hxc
    have hy := vecOf_abs_le_one y c
    have hz := vecOf_abs_le_one z c
    have hsum := h c
    rw [hxc] at hsum
    have hy1 : vecOf y c ≤ 1 := (abs_le.mp hy).2
    have hz1 : vecOf z c ≤ 1 := (abs_le.mp hz).2
    omega
  have hm1 : ∀ c, vecOf x c = -1 → vecOf y c = -1 ∧ vecOf z c = -1 := by
    intro c hxc
    have hy := vecOf_abs_le_one y c
    have hz := vecOf_abs_le_one z c
    have hsum := h c
    rw [hxc] at hsum
    have hy1 : -1 ≤ vecOf y c := (abs_le.mp hy).1
    have hz1 : -1 ≤ vecOf z c := (abs_le.mp hz).1
    omega
  cases x with
  | pStar =>
    obtain ⟨hy, hz⟩ := h1 .star (by simp [vecOf, basis])
    exact ⟨(vecOf_star_eq_one hy).symm, (vecOf_star_eq_one hz).symm⟩
  | pBeta =>
    obtain ⟨hy, hz⟩ := h1 .beta (by simp [vecOf, basis])
    exact ⟨(vecOf_beta_eq_one hy).symm, (vecOf_beta_eq_one hz).symm⟩
  | pWire w =>
    obtain ⟨hy, hz⟩ := h1 (.wire w) (by simp [vecOf, basis])
    exact ⟨(vecOf_wire_eq_one hy).symm, (vecOf_wire_eq_one hz).symm⟩
  | pLeft g j =>
    obtain ⟨hy, hz⟩ := h1 (.slot g j) (by simp [vecOf, basis])
    have hcr := h (.copyR g j)
    have hcr_nonneg : ∀ u : PosIdx S, 0 ≤ vecOf u (.copyR g j) := by
      intro u; cases u <;> simp [vecOf, basis] <;> split_ifs <;> omega
    have h0x : vecOf (.pLeft g j) (.copyR g j) = 0 := by simp [vecOf, basis]
    rw [h0x] at hcr
    have hy0 : vecOf y (.copyR g j) = 0 := by
      have := hcr_nonneg y; have := hcr_nonneg z; omega
    have hz0 : vecOf z (.copyR g j) = 0 := by
      have := hcr_nonneg y; have := hcr_nonneg z; omega
    constructor
    · rcases vecOf_slot_eq_one hy with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hy0
    · rcases vecOf_slot_eq_one hz with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hz0
  | pRight g j =>
    obtain ⟨hyg, hzg⟩ := h1 (.gate g) (by simp [vecOf, basis])
    obtain ⟨hys, hzs⟩ := hm1 (.slot g j) (by simp [vecOf, basis])
    constructor
    · rcases vecOf_slot_eq_neg_one hys with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hyg
    · rcases vecOf_slot_eq_neg_one hzs with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hzg
  | pCopy1L g j =>
    obtain ⟨hyc, hzc⟩ := h1 (.copyL g j) (by simp [vecOf, basis])
    have hs := h (.slot g j)
    have hs_nonpos : ∀ u : PosIdx S, vecOf u (.copyL g j) = 1 → vecOf u (.slot g j) ≤ 0 := by
      intro u hu
      rcases vecOf_copyL_eq_one hu with rfl | rfl <;> simp [vecOf, basis]
    have h0x : vecOf (.pCopy1L g j) (.slot g j) = 0 := by simp [vecOf, basis]
    rw [h0x] at hs
    have hy0 : vecOf y (.slot g j) = 0 := by
      have := hs_nonpos y hyc; have := hs_nonpos z hzc; omega
    have hz0 : vecOf z (.slot g j) = 0 := by
      have := hs_nonpos y hyc; have := hs_nonpos z hzc; omega
    constructor
    · rcases vecOf_copyL_eq_one hyc with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hy0
    · rcases vecOf_copyL_eq_one hzc with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hz0
  | pCopy2L g j =>
    obtain ⟨hyc, hzc⟩ := h1 (.copyL g j) (by simp [vecOf, basis])
    obtain ⟨hys, hzs⟩ := hm1 (.slot g j) (by simp [vecOf, basis])
    constructor
    · rcases vecOf_copyL_eq_one hyc with rfl | rfl
      · simp [vecOf, basis] at hys
      · rfl
    · rcases vecOf_copyL_eq_one hzc with rfl | rfl
      · simp [vecOf, basis] at hzs
      · rfl
  | pCopy1R g j =>
    obtain ⟨hyc, hzc⟩ := h1 (.copyR g j) (by simp [vecOf, basis])
    have hg0 := h (.gate g)
    have hg_nonpos : ∀ u : PosIdx S, vecOf u (.copyR g j) = 1 → vecOf u (.gate g) ≤ 0 := by
      intro u hu
      rcases vecOf_copyR_eq_one hu with rfl | rfl <;> simp [vecOf, basis]
    have h0x : vecOf (.pCopy1R g j) (.gate g) = 0 := by simp [vecOf, basis]
    rw [h0x] at hg0
    have hy0 : vecOf y (.gate g) = 0 := by
      have := hg_nonpos y hyc; have := hg_nonpos z hzc; omega
    have hz0 : vecOf z (.gate g) = 0 := by
      have := hg_nonpos y hyc; have := hg_nonpos z hzc; omega
    constructor
    · rcases vecOf_copyR_eq_one hyc with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hy0
    · rcases vecOf_copyR_eq_one hzc with rfl | rfl
      · rfl
      · simp [vecOf, basis] at hz0
  | pCopy2R g j =>
    obtain ⟨hyc, hzc⟩ := h1 (.copyR g j) (by simp [vecOf, basis])
    obtain ⟨hyg, hzg⟩ := hm1 (.gate g) (by simp [vecOf, basis])
    constructor
    · rcases vecOf_copyR_eq_one hyc with rfl | rfl
      · simp [vecOf, basis] at hyg
      · rfl
    · rcases vecOf_copyR_eq_one hzc with rfl | rfl
      · simp [vecOf, basis] at hzg
      · rfl

/-! ### Part 3: Target sums I and equivalence with GateSys.sat -/

inductive TargetIdx (S : GateSys) where
  | tUnit
  | tGate (g : Fin S.G)
  | tCopyL (g : Fin S.G) (j : Fin (S.terms g).length)
  | tCopyR (g : Fin S.G) (j : Fin (S.terms g).length)
  | tConst1L (g : Fin S.G) (j : Fin (S.terms g).length)
  | tConst2L (g : Fin S.G) (j : Fin (S.terms g).length)
  | tConst1R (g : Fin S.G) (j : Fin (S.terms g).length)
  | tConst2R (g : Fin S.G) (j : Fin (S.terms g).length)
  deriving DecidableEq

instance (S : GateSys) : Fintype (TargetIdx S) :=
  let Slot := (g : Fin S.G) × Fin (S.terms g).length
  let e : TargetIdx S ≃
      Unit ⊕ Fin S.G ⊕ Slot ⊕ Slot ⊕ Slot ⊕ Slot ⊕ Slot ⊕ Slot :=
    { toFun := fun
        | .tUnit => Sum.inl ()
        | .tGate g => Sum.inr (Sum.inl g)
        | .tCopyL g j => Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))
        | .tCopyR g j => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))
        | .tConst1L g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))
        | .tConst2L g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))))
        | .tConst1R g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))))
        | .tConst2R g j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, j⟩))))))
      invFun := fun
        | Sum.inl () => .tUnit
        | Sum.inr (Sum.inl g) => .tGate g
        | Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)) => .tCopyL g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))) => .tCopyR g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))) => .tConst1L g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩))))) => .tConst2L g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨g, j⟩)))))) => .tConst1R g j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨g, j⟩)))))) => .tConst2R g j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | g | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ | ⟨g, j⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

def targetVec {S : GateSys} : TargetIdx S → (Coord S → ℤ)
  | .tUnit => fun c => vecOf .pStar c + vecOf .pBeta c
  | .tGate g => basis (.gate g)
  | .tCopyL g j => basis (.copyL g j)
  | .tCopyR g j => basis (.copyR g j)
  | .tConst1L g j => fun c => vecOf .pStar c + vecOf (.pCopy1L g j) c
  | .tConst2L g j => fun c => vecOf .pStar c + vecOf (.pCopy2L g j) c
  | .tConst1R g j => fun c => vecOf .pStar c + vecOf (.pCopy1R g j) c
  | .tConst2R g j => fun c => vecOf .pStar c + vecOf (.pCopy2R g j) c

def targetRhs {S : GateSys} (e : ℕ) : TargetIdx S → ℤ
  | .tUnit => 1
  | .tGate g => if g.val = 0 then (e : ℤ) else S.rhs g
  | .tCopyL _ _ => 0
  | .tCopyR _ _ => 0
  | .tConst1L _ _ => -1
  | .tConst2L _ _ => 1
  | .tConst1R _ _ => -1
  | .tConst2R _ _ => 1

lemma targetVec_is_pairSum {S : GateSys} (t : TargetIdx S) :
    ∃ x y : PosIdx S, x ≠ y ∧ ∀ c, vecOf x c + vecOf y c = targetVec t c := by
  cases t with
  | tUnit => exact ⟨.pStar, .pBeta, by simp, fun _ => rfl⟩
  | tGate g =>
    let j0 : Fin (S.terms g).length := ⟨0, S.hterms g⟩
    exact ⟨.pLeft g j0, .pRight g j0, by simp, fun c => by simp [vecOf, targetVec]⟩
  | tCopyL g j =>
    exact ⟨.pWire ((S.terms g).get j).1, .pCopy1L g j, by simp, fun c => by simp [vecOf, targetVec]⟩
  | tCopyR g j =>
    exact ⟨.pWire ((S.terms g).get j).2, .pCopy1R g j, by simp, fun c => by simp [vecOf, targetVec]⟩
  | tConst1L g j => exact ⟨.pStar, .pCopy1L g j, by simp, fun _ => rfl⟩
  | tConst2L g j => exact ⟨.pStar, .pCopy2L g j, by simp, fun _ => rfl⟩
  | tConst1R g j => exact ⟨.pStar, .pCopy1R g j, by simp, fun _ => rfl⟩
  | tConst2R g j => exact ⟨.pStar, .pCopy2R g j, by simp, fun _ => rfl⟩

lemma targetVec_injective {S : GateSys} : Function.Injective (@targetVec S) := by
  intro t1 t2 h
  have hc : ∀ c, targetVec t1 c = targetVec t2 c := fun c => congrFun h c
  cases t1 with
  | tUnit =>
    have hb := hc .beta
    cases t2 <;> simp [targetVec, vecOf, basis] at hb ⊢
  | tGate g =>
    have hs := hc .star; have hg := hc (.gate g)
    cases t2 <;> simp [targetVec, vecOf, basis] at hs hg ⊢
    exact hg
  | tCopyL g j =>
    have hs := hc .star; have hcl := hc (.copyL g j)
    cases t2 <;> simp [targetVec, vecOf, basis] at hs hcl ⊢
    exact hcl
  | tCopyR g j =>
    have hs := hc .star; have hcr := hc (.copyR g j)
    cases t2 <;> simp [targetVec, vecOf, basis] at hs hcr ⊢
    exact hcr
  | tConst1L g j =>
    have hcl := hc (.copyL g j); have hs := hc .star; have hsl := hc (.slot g j)
    cases t2 <;> simp [targetVec, vecOf, basis] at hcl hs hsl ⊢
    · exact hcl
    · rcases hcl with ⟨rfl, rfl⟩; simp at hsl
  | tConst2L g j =>
    have hcl := hc (.copyL g j); have hs := hc .star; have hsl := hc (.slot g j)
    cases t2 <;> simp [targetVec, vecOf, basis] at hcl hs hsl ⊢
    exact hcl
  | tConst1R g j =>
    have hcr := hc (.copyR g j); have hs := hc .star; have hg := hc (.gate g)
    cases t2 <;> simp [targetVec, vecOf, basis] at hcr hs hg ⊢
    · exact hcr
    · rcases hcr with ⟨rfl, rfl⟩; simp at hg
  | tConst2R g j =>
    have hcr := hc (.copyR g j); have hs := hc .star; have hg := hc (.gate g)
    cases t2 <;> simp [targetVec, vecOf, basis] at hcr hs hg ⊢
    exact hcr

lemma pair_eq_star_add {S : GateSys} (q x y : PosIdx S)
    (h : ∀ c, vecOf x c + vecOf y c = vecOf .pStar c + vecOf q c)
    (hq : q ≠ .pStar) :
    (x = .pStar ∧ y = q) ∨ (x = q ∧ y = .pStar) := by
  have hs := h .star
  have hq0 : vecOf q .star = 0 := by cases q <;> simp [vecOf, basis] at hq ⊢
  have hnonneg : ∀ u : PosIdx S, vecOf u .star = 0 ∨ vecOf u .star = 1 := by
    intro u; cases u <;> simp [vecOf, basis]
  simp only [show vecOf .pStar .star = 1 by simp [vecOf, basis], hq0, add_zero] at hs
  rcases hnonneg x with hx0 | hx1
  · have hy1 : vecOf y .star = 1 := by omega
    have hy : y = .pStar := vecOf_star_eq_one hy1
    subst hy
    right
    refine ⟨vecOf_injective (funext fun c => ?_), rfl⟩
    have hc := h c; linarith
  · have hx : x = .pStar := vecOf_star_eq_one hx1
    subst hx
    left
    refine ⟨rfl, vecOf_injective (funext fun c => ?_)⟩
    have hc := h c; linarith

lemma pair_eq_copyL {S : GateSys} (g : Fin S.G) (j : Fin (S.terms g).length) (x y : PosIdx S)
    (h : ∀ c, vecOf x c + vecOf y c = basis (.copyL g j) c) :
    (x = .pWire ((S.terms g).get j).1 ∧ y = .pCopy1L g j) ∨
    (x = .pCopy1L g j ∧ y = .pWire ((S.terms g).get j).1) ∨
    (x = .pLeft g j ∧ y = .pCopy2L g j) ∨
    (x = .pCopy2L g j ∧ y = .pLeft g j) := by
  have hcl := h (.copyL g j)
  simp only [basis, ite_true] at hcl
  have hbin : ∀ u : PosIdx S, vecOf u (.copyL g j) = 0 ∨ vecOf u (.copyL g j) = 1 := by
    intro u; cases u <;> simp [vecOf, basis] <;> tauto
  have solve : ∀ u v : PosIdx S, (∀ c, vecOf u c + vecOf v c = basis (.copyL g j) c) →
      vecOf u (.copyL g j) = 1 →
      (u = .pCopy1L g j ∧ v = .pWire ((S.terms g).get j).1) ∨
      (u = .pCopy2L g j ∧ v = .pLeft g j) := by
    intro u v huv hu1
    rcases vecOf_copyL_eq_one hu1 with rfl | rfl
    · left; refine ⟨rfl, vecOf_injective (funext fun c => ?_)⟩
      have hc := huv c; simp only [vecOf] at hc ⊢; linarith
    · right; refine ⟨rfl, vecOf_injective (funext fun c => ?_)⟩
      have hc := huv c; simp only [vecOf] at hc ⊢; linarith
  rcases hbin x with hx0 | hx1
  · have hy1 : vecOf y (.copyL g j) = 1 := by omega
    rcases solve y x (fun c => by rw [add_comm]; exact h c) hy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rcases solve x y h hx1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

lemma pair_eq_copyR {S : GateSys} (g : Fin S.G) (j : Fin (S.terms g).length) (x y : PosIdx S)
    (h : ∀ c, vecOf x c + vecOf y c = basis (.copyR g j) c) :
    (x = .pWire ((S.terms g).get j).2 ∧ y = .pCopy1R g j) ∨
    (x = .pCopy1R g j ∧ y = .pWire ((S.terms g).get j).2) ∨
    (x = .pRight g j ∧ y = .pCopy2R g j) ∨
    (x = .pCopy2R g j ∧ y = .pRight g j) := by
  have hcr := h (.copyR g j)
  simp only [basis, ite_true] at hcr
  have hbin : ∀ u : PosIdx S, vecOf u (.copyR g j) = 0 ∨ vecOf u (.copyR g j) = 1 := by
    intro u; cases u <;> simp [vecOf, basis] <;> tauto
  have solve : ∀ u v : PosIdx S, (∀ c, vecOf u c + vecOf v c = basis (.copyR g j) c) →
      vecOf u (.copyR g j) = 1 →
      (u = .pCopy1R g j ∧ v = .pWire ((S.terms g).get j).2) ∨
      (u = .pCopy2R g j ∧ v = .pRight g j) := by
    intro u v huv hu1
    rcases vecOf_copyR_eq_one hu1 with rfl | rfl
    · left; refine ⟨rfl, vecOf_injective (funext fun c => ?_)⟩
      have hc := huv c; simp only [vecOf] at hc ⊢; linarith
    · right; refine ⟨rfl, vecOf_injective (funext fun c => ?_)⟩
      have hc := huv c; simp only [vecOf] at hc ⊢; linarith
  rcases hbin x with hx0 | hx1
  · have hy1 : vecOf y (.copyR g j) = 1 := by omega
    rcases solve y x (fun c => by rw [add_comm]; exact h c) hy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rcases solve x y h hx1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

lemma pair_eq_gate {S : GateSys} (g : Fin S.G) (x y : PosIdx S)
    (h : ∀ c, vecOf x c + vecOf y c = basis (.gate g) c) :
    ∃ j : Fin (S.terms g).length,
      (x = .pLeft g j ∧ y = .pRight g j) ∨ (x = .pRight g j ∧ y = .pLeft g j) := by
  have hg := h (.gate g)
  simp only [basis, ite_true] at hg
  have hx_le := (abs_le.mp (vecOf_abs_le_one x (.gate g))).2
  have hy_le := (abs_le.mp (vecOf_abs_le_one y (.gate g))).2
  have hor : vecOf x (.gate g) = 1 ∨ vecOf y (.gate g) = 1 := by omega
  rcases hor with hx1 | hy1
  · obtain ⟨j, rfl⟩ := vecOf_gate_eq_one hx1
    refine ⟨j, Or.inr ⟨rfl, vecOf_injective (funext fun c => ?_)⟩⟩
    have hc := h c; simp only [vecOf] at hc ⊢; linarith
  · obtain ⟨j, rfl⟩ := vecOf_gate_eq_one hy1
    refine ⟨j, Or.inl ⟨vecOf_injective (funext fun c => ?_), rfl⟩⟩
    have hc := h c; simp only [vecOf] at hc ⊢; linarith

lemma pair_sum_sat_iff {S : GateSys} (e : ℕ) :
    (∃ X : Fin S.V → ℤ, S.sat e X) ↔
    ∃ Z : PosIdx S → ℤ, ∀ t : TargetIdx S,
      (∑ xy ∈ (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
          ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec t c), Z xy.1 * Z xy.2) =
        2 * targetRhs e t := by
  constructor
  · rintro ⟨X, hX⟩
    let Z : PosIdx S → ℤ := fun
      | .pStar => 1
      | .pBeta => 1
      | .pWire w => X w
      | .pLeft g j => X ((S.terms g).get j).1
      | .pRight g j => X ((S.terms g).get j).2
      | .pCopy1L _ _ => -1
      | .pCopy2L _ _ => 1
      | .pCopy1R _ _ => -1
      | .pCopy2R _ _ => 1
    refine ⟨Z, fun t => ?_⟩
    have hpair2 : ∀ (u v : PosIdx S) (huv : u ≠ v)
        (hfilt : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec t c) = {(u, v), (v, u)}),
        (∑ xy ∈ (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec t c), Z xy.1 * Z xy.2) =
          2 * (Z u * Z v) := by
      intro u v huv hfilt
      rw [hfilt, Finset.sum_pair (by intro heq; exact huv (congrArg Prod.fst heq))]
      ring
    cases t with
    | tUnit =>
      rw [hpair2 .pStar .pBeta (by simp) ?_]
      · simp [Z, targetRhs]
      · ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_star_add .pBeta x y h (by simp)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by simp, fun _ => rfl⟩
          · exact ⟨by simp, fun _ => add_comm _ _⟩
    | tConst1L g j =>
      rw [hpair2 .pStar (.pCopy1L g j) (by simp) ?_]
      · simp [Z, targetRhs]
      · ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_star_add (.pCopy1L g j) x y h (by simp)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by simp, fun _ => rfl⟩
          · exact ⟨by simp, fun _ => add_comm _ _⟩
    | tConst2L g j =>
      rw [hpair2 .pStar (.pCopy2L g j) (by simp) ?_]
      · simp [Z, targetRhs]
      · ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_star_add (.pCopy2L g j) x y h (by simp)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by simp, fun _ => rfl⟩
          · exact ⟨by simp, fun _ => add_comm _ _⟩
    | tConst1R g j =>
      rw [hpair2 .pStar (.pCopy1R g j) (by simp) ?_]
      · simp [Z, targetRhs]
      · ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_star_add (.pCopy1R g j) x y h (by simp)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by simp, fun _ => rfl⟩
          · exact ⟨by simp, fun _ => add_comm _ _⟩
    | tConst2R g j =>
      rw [hpair2 .pStar (.pCopy2R g j) (by simp) ?_]
      · simp [Z, targetRhs]
      · ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_star_add (.pCopy2R g j) x y h (by simp)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by simp, fun _ => rfl⟩
          · exact ⟨by simp, fun _ => add_comm _ _⟩
    | tCopyL g j =>
      have hset : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec (.tCopyL g j) c) =
          {(.pWire ((S.terms g).get j).1, .pCopy1L g j),
           (.pCopy1L g j, .pWire ((S.terms g).get j).1),
           (.pLeft g j, .pCopy2L g j),
           (.pCopy2L g j, .pLeft g j)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_copyL g j x y h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            exact ⟨by simp, fun c => by simp [vecOf, targetVec]⟩
      rw [hset]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        reduceCtorEq, and_false, or_self, not_false_eq_true, Finset.sum_singleton, Z, targetRhs]
      ring
    | tCopyR g j =>
      have hset : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec (.tCopyR g j) c) =
          {(.pWire ((S.terms g).get j).2, .pCopy1R g j),
           (.pCopy1R g j, .pWire ((S.terms g).get j).2),
           (.pRight g j, .pCopy2R g j),
           (.pCopy2R g j, .pRight g j)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_copyR g j x y h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            exact ⟨by simp, fun c => by simp [vecOf, targetVec]⟩
      rw [hset]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        reduceCtorEq, and_false, or_self, not_false_eq_true, Finset.sum_singleton, Z, targetRhs]
      ring
    | tGate g =>
      let fL : Fin (S.terms g).length → PosIdx S × PosIdx S := fun j => (.pLeft g j, .pRight g j)
      let fR : Fin (S.terms g).length → PosIdx S × PosIdx S := fun j => (.pRight g j, .pLeft g j)
      have hdisj : Disjoint (Finset.univ.image fL) (Finset.univ.image fR) := by
        rw [Finset.disjoint_left]
        intro xy h1 h2
        simp only [Finset.mem_image, Finset.mem_univ, true_and, fL, fR] at h1 h2
        obtain ⟨j1, rfl⟩ := h1; obtain ⟨j2, h2⟩ := h2
        have hf : PosIdx.pRight g j2 = PosIdx.pLeft g j1 := congrArg Prod.fst h2
        cases hf
      have hset : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec (.tGate g) c) =
          Finset.univ.image fL ∪ Finset.univ.image fR := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, fL, fR, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩
          obtain ⟨j, h1 | h2⟩ := pair_eq_gate g x y h
          · exact Or.inl ⟨j, h1.1.symm, h1.2.symm⟩
          · exact Or.inr ⟨j, h2.1.symm, h2.2.symm⟩
        · rintro (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩) <;>
            exact ⟨by simp, fun c => by simp [vecOf, targetVec]⟩
      rw [hset, Finset.sum_union hdisj,
        Finset.sum_image (fun j1 _ j2 _ h => by
          have := congrArg Prod.fst h; exact PosIdx.pLeft.inj this |>.2 |> eq_of_heq),
        Finset.sum_image (fun j1 _ j2 _ h => by
          have := congrArg Prod.fst h; exact PosIdx.pRight.inj this |>.2 |> eq_of_heq)]
      have hterm : ∀ j : Fin (S.terms g).length,
          Z (fL j).1 * Z (fL j).2 = X ((S.terms g).get j).1 * X ((S.terms g).get j).2 ∧
          Z (fR j).1 * Z (fR j).2 = X ((S.terms g).get j).1 * X ((S.terms g).get j).2 := by
        intro j; simp [fL, fR, Z, mul_comm]
      have hL : (∑ j : Fin (S.terms g).length, Z (fL j).1 * Z (fL j).2) =
          ∑ j : Fin (S.terms g).length, X ((S.terms g).get j).1 * X ((S.terms g).get j).2 :=
        Finset.sum_congr rfl fun j _ => (hterm j).1
      have hR : (∑ j : Fin (S.terms g).length, Z (fR j).1 * Z (fR j).2) =
          ∑ j : Fin (S.terms g).length, X ((S.terms g).get j).1 * X ((S.terms g).get j).2 :=
        Finset.sum_congr rfl fun j _ => (hterm j).2
      rw [hL, hR, hX g]
      dsimp [targetRhs]; ring
  · rintro ⟨Z, hZ⟩
    have hstar_pair : ∀ (q : PosIdx S) (t : TargetIdx S),
        q ≠ .pStar → (∀ c, targetVec t c = vecOf .pStar c + vecOf q c) →
        Z .pStar * Z q = targetRhs e t := by
      intro q t hq ht
      have hset : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec t c) = {(.pStar, q), (q, .pStar)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_star_add q x y (fun c => (h c).trans (ht c)) hq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hq.symm, fun c => (ht c).symm⟩
          · exact ⟨hq, fun c => (add_comm _ _).trans (ht c).symm⟩
      have h1 := hZ t
      rw [hset, Finset.sum_pair (by intro heq; exact hq.symm (congrArg Prod.fst heq))] at h1
      linarith
    have hunit : Z .pStar * Z .pBeta = 1 :=
      hstar_pair .pBeta .tUnit (by simp) (fun _ => rfl)
    have hstar_pm : Z .pStar = 1 ∨ Z .pStar = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit |>.imp And.left And.left
    have hstar_sq : Z .pStar * Z .pStar = 1 := by rcases hstar_pm with h | h <;> rw [h] <;> norm_num
    let sgn : ℤ := Z .pStar
    let Z' : PosIdx S → ℤ := fun u => sgn * Z u
    have hZ'_prod : ∀ u v, Z' u * Z' v = Z u * Z v := by
      intro u v; dsimp [Z']
      calc (sgn * Z u) * (sgn * Z v) = (sgn * sgn) * (Z u * Z v) := by ring
        _ = Z u * Z v := by rw [hstar_sq, one_mul]
    have hZ'_star : Z' .pStar = 1 := hstar_sq
    have hZ'_c1L : ∀ g j, Z' (.pCopy1L g j) = -1 := fun g j => by
      have := hstar_pair (.pCopy1L g j) (.tConst1L g j) (by simp) (fun _ => rfl)
      rw [← hZ'_prod, hZ'_star, one_mul] at this; exact this
    have hZ'_c2L : ∀ g j, Z' (.pCopy2L g j) = 1 := fun g j => by
      have := hstar_pair (.pCopy2L g j) (.tConst2L g j) (by simp) (fun _ => rfl)
      rw [← hZ'_prod, hZ'_star, one_mul] at this; exact this
    have hZ'_c1R : ∀ g j, Z' (.pCopy1R g j) = -1 := fun g j => by
      have := hstar_pair (.pCopy1R g j) (.tConst1R g j) (by simp) (fun _ => rfl)
      rw [← hZ'_prod, hZ'_star, one_mul] at this; exact this
    have hZ'_c2R : ∀ g j, Z' (.pCopy2R g j) = 1 := fun g j => by
      have := hstar_pair (.pCopy2R g j) (.tConst2R g j) (by simp) (fun _ => rfl)
      rw [← hZ'_prod, hZ'_star, one_mul] at this; exact this
    have hZ'_left : ∀ g j, Z' (.pLeft g j) = Z' (.pWire ((S.terms g).get j).1) := by
      intro g j
      have hset : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec (.tCopyL g j) c) =
          {(.pWire ((S.terms g).get j).1, .pCopy1L g j),
           (.pCopy1L g j, .pWire ((S.terms g).get j).1),
           (.pLeft g j, .pCopy2L g j),
           (.pCopy2L g j, .pLeft g j)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_copyL g j x y h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            exact ⟨by simp, fun c => by simp [vecOf, targetVec]⟩
      have h1 := hZ (.tCopyL g j)
      rw [hset] at h1
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        reduceCtorEq, and_false, or_self, not_false_eq_true, Finset.sum_singleton, targetRhs] at h1
      rw [← hZ'_prod, ← hZ'_prod, ← hZ'_prod, ← hZ'_prod, hZ'_c1L, hZ'_c2L] at h1
      linarith
    have hZ'_right : ∀ g j, Z' (.pRight g j) = Z' (.pWire ((S.terms g).get j).2) := by
      intro g j
      have hset : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
            ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec (.tCopyR g j) c) =
          {(.pWire ((S.terms g).get j).2, .pCopy1R g j),
           (.pCopy1R g j, .pWire ((S.terms g).get j).2),
           (.pRight g j, .pCopy2R g j),
           (.pCopy2R g j, .pRight g j)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact pair_eq_copyR g j x y h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            exact ⟨by simp, fun c => by simp [vecOf, targetVec]⟩
      have h1 := hZ (.tCopyR g j)
      rw [hset] at h1
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        reduceCtorEq, and_false, or_self, not_false_eq_true, Finset.sum_singleton, targetRhs] at h1
      rw [← hZ'_prod, ← hZ'_prod, ← hZ'_prod, ← hZ'_prod, hZ'_c1R, hZ'_c2R] at h1
      linarith
    refine ⟨fun w => Z' (.pWire w), fun g => ?_⟩
    let fL : Fin (S.terms g).length → PosIdx S × PosIdx S := fun j => (.pLeft g j, .pRight g j)
    let fR : Fin (S.terms g).length → PosIdx S × PosIdx S := fun j => (.pRight g j, .pLeft g j)
    have hdisj : Disjoint (Finset.univ.image fL) (Finset.univ.image fR) := by
      rw [Finset.disjoint_left]
      intro xy h1 h2
      simp only [Finset.mem_image, Finset.mem_univ, true_and, fL, fR] at h1 h2
      obtain ⟨j1, rfl⟩ := h1; obtain ⟨j2, h2⟩ := h2
      have hf : PosIdx.pRight g j2 = PosIdx.pLeft g j1 := congrArg Prod.fst h2
      cases hf
    have hset : (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
          ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec (.tGate g) c) =
        Finset.univ.image fL ∪ Finset.univ.image fR := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, fL, fR, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h⟩
        obtain ⟨j, h1 | h2⟩ := pair_eq_gate g x y h
        · exact Or.inl ⟨j, h1.1.symm, h1.2.symm⟩
        · exact Or.inr ⟨j, h2.1.symm, h2.2.symm⟩
      · rintro (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩) <;>
          exact ⟨by simp, fun c => by simp [vecOf, targetVec]⟩
    have h1 := hZ (.tGate g)
    rw [hset, Finset.sum_union hdisj,
      Finset.sum_image (fun j1 _ j2 _ h => by
        have := congrArg Prod.fst h; exact PosIdx.pLeft.inj this |>.2 |> eq_of_heq),
      Finset.sum_image (fun j1 _ j2 _ h => by
        have := congrArg Prod.fst h; exact PosIdx.pRight.inj this |>.2 |> eq_of_heq)] at h1
    have hsum_eq : (∑ j : Fin (S.terms g).length, Z (fL j).1 * Z (fL j).2) =
        ∑ j : Fin (S.terms g).length, Z' (.pWire ((S.terms g).get j).1) * Z' (.pWire ((S.terms g).get j).2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [fL]; rw [← hZ'_prod, hZ'_left, hZ'_right]
    have hsum_eq' : (∑ j : Fin (S.terms g).length, Z (fR j).1 * Z (fR j).2) =
        ∑ j : Fin (S.terms g).length, Z' (.pWire ((S.terms g).get j).1) * Z' (.pWire ((S.terms g).get j).2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [fR]; rw [← hZ'_prod, hZ'_left, hZ'_right, mul_comm]
    rw [hsum_eq, hsum_eq'] at h1
    dsimp only [targetRhs] at h1
    change (∑ j : Fin (S.terms g).length,
      Z' (.pWire ((S.terms g).get j).1) * Z' (.pWire ((S.terms g).get j).2)) =
      if g.val = 0 then (e : ℤ) else S.rhs g
    linarith

/-! ### Part 4: Green-Tao specialization to odd primes in (4r/5, 9r/10) (Lemma 2.4) -/

def shiftK (k : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then k else 4 * (i - 1) * k

structure PrimeGrid (W : ℕ → Prop) (n0 : ℕ) where
  Bsmall : Finset ℕ
  Pprime : Finset ℕ
  Iprime : Finset ℕ
  pStar : ℕ
  k : ℕ
  r : ℕ
  m : ℕ
  cPoly : Polynomial ℤ
  cVal : ℕ → ℕ → ℤ
  qOfSum : ℕ → ℕ
  hP_sub : Pprime ⊆ Bsmall
  hP_shift_sub : ∀ p ∈ Pprime, p + k ∈ Bsmall
  hP_disj_shift : ∀ p ∈ Pprime, p + k ∉ Pprime
  hB_prime : ∀ p ∈ Bsmall, Nat.Prime p ∧ Odd p
  hpStar_prime : Nat.Prime pStar ∧ Odd pStar
  hpStar_gt : 2 * r < pStar
  hk_ge4 : 4 ≤ k
  hk_pos : 0 < k
  hr_pos : 0 < r
  hm_pos : 0 < m
  hB_lo : ∀ p ∈ Bsmall, 4 * r < 5 * p
  hB_hi : ∀ p ∈ Bsmall, 10 * p < 9 * r
  hshift_hi : ∀ i : ℕ, i ≤ n0 - 2 → 50 * shiftK k i < r
  hshift_lt_min : ∀ p ∈ Bsmall, ∀ i : ℕ, i ≤ n0 - 2 → shiftK k i + 3 < p
  hI_sub : Iprime ⊆ (Pprime.offDiag).image (fun xy => xy.1 + xy.2)
  hq_mem : ∀ s ∈ (Pprime.offDiag).image (fun xy => xy.1 + xy.2), qOfSum s ∈ Bsmall
  hq_eq : ∀ s ∈ (Pprime.offDiag).image (fun xy => xy.1 + xy.2),
    2 * qOfSum s = if s ∈ Iprime then s + 2 * k else s + k
  hq_inj : ∀ s1 ∈ (Pprime.offDiag).image (fun xy => xy.1 + xy.2),
    ∀ s2 ∈ (Pprime.offDiag).image (fun xy => xy.1 + xy.2), qOfSum s1 = qOfSum s2 → s1 = s2
  hlin_unique : ∀ p1 ∈ Bsmall, ∀ p2 ∈ Bsmall, ∀ i1 ≤ n0 - 2, ∀ i2 ≤ n0 - 2,
    p1 + shiftK k i1 = p2 + shiftK k i2 →
    (p1 = p2 ∧ i1 = i2) ∨ (p1 ∈ Pprime ∧ i1 = 1 ∧ p2 = p1 + k ∧ i2 = 0) ∨
      (p2 ∈ Pprime ∧ i2 = 1 ∧ p1 = p2 + k ∧ i1 = 0)
  hno_double_in_I : ∀ p ∈ Bsmall, ∀ i ≤ n0 - 2, ∀ s ∈ Iprime, 2 * p + shiftK k i ≠ s + k
  hsums_disj : ∀ s1 ∈ (Pprime.offDiag).image (fun xy => xy.1 + xy.2),
    ∀ s2 ∈ (Pprime.offDiag).image (fun xy => xy.1 + xy.2), s1 + k ≠ s2 + 2 * k
  hcPoly_eq : ∀ e : ℕ, cPoly + Polynomial.C (e : ℤ) * Polynomial.X ^ m =
    1 + ∑ s ∈ Iprime, Polynomial.C (cVal e s) * Polynomial.X ^ (s + k)
  hW_iff : ∀ e : ℕ, W e ↔ ∃ Z : ℕ → ℤ, ∀ s ∈ Iprime,
    (∑ xy ∈ (Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = s), Z xy.1 * Z xy.2) =
      2 * cVal e s

private structure NatGrid (S : GateSys) where
  k0 : ℕ
  Lmax : ℕ
  posN : PosIdx S → ℕ
  tSumN : TargetIdx S → ℕ
  qN : ℕ → ℕ
  P_nat : Finset ℕ
  pairS_nat : Finset ℕ
  I_nat : Finset ℕ
  B_nat : Finset ℕ
  hk0_ge4 : 4 ≤ k0
  hk0_le : 4 * k0 ≤ Lmax
  hP_eq : P_nat = Finset.univ.image posN
  hI_eq : I_nat = Finset.univ.image tSumN
  hpairS_eq : pairS_nat = P_nat.offDiag.image (fun xy => xy.1 + xy.2)
  hposN_inj : Function.Injective posN
  htSumN_iff : ∀ t u v, posN u + posN v = tSumN t ↔ ∀ c, vecOf u c + vecOf v c = targetVec t c
  htSumN_inj : Function.Injective tSumN
  hI_sub_pairS : I_nat ⊆ pairS_nat
  hP_sub_B : P_nat ⊆ B_nat
  hP_shift_sub_B : ∀ x ∈ P_nat, x + k0 ∈ B_nat
  hq_mem_B : ∀ s ∈ pairS_nat, qN s ∈ B_nat
  hqN_double : ∀ s ∈ pairS_nat, 2 * qN s = if s ∈ I_nat then s + 2 * k0 else s + k0
  hP_disj_shift : ∀ p ∈ P_nat, p + k0 ∉ P_nat
  hqN_inj : ∀ s1 ∈ pairS_nat, ∀ s2 ∈ pairS_nat, qN s1 = qN s2 → s1 = s2
  hsums_disj : ∀ s1 ∈ pairS_nat, ∀ s2 ∈ pairS_nat, s1 + k0 ≠ s2 + 2 * k0
  hlin : ∀ p1 ∈ B_nat, ∀ p2 ∈ B_nat, ∀ i1 i2,
    p1 + shiftK k0 i1 = p2 + shiftK k0 i2 →
    (p1 = p2 ∧ i1 = i2) ∨ (p1 ∈ P_nat ∧ i1 = 1 ∧ p2 = p1 + k0 ∧ i2 = 0) ∨
      (p2 ∈ P_nat ∧ i2 = 1 ∧ p1 = p2 + k0 ∧ i1 = 0)
  hno_double : ∀ p ∈ B_nat, ∀ i, ∀ s ∈ I_nat, 2 * p + shiftK k0 i ≠ s + k0
  hB_le : ∀ x ∈ B_nat, x ≤ Lmax

private lemma build_natGrid (S : GateSys) : Nonempty (NatGrid S) := by
  classical
  let D := Fintype.card (Coord S)
  let eC : Coord S ≃ Fin D := Fintype.equivFin (Coord S)
  let evalV : (Coord S → ℤ) → ℤ := fun v => ∑ c : Coord S, v c * (100 : ℤ) ^ (eC c).val
  have hevalV_add : ∀ v1 v2, evalV (fun c => v1 c + v2 c) = evalV v1 + evalV v2 := by
    intro v1 v2; dsimp [evalV]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hevalV_sub : ∀ v1 v2, evalV (fun c => v1 c - v2 c) = evalV v1 - evalV v2 := by
    intro v1 v2; dsimp [evalV]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hevalV_smul : ∀ (a : ℤ) v, evalV (fun c => a * v c) = a * evalV v := by
    intro a v; dsimp [evalV]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hevalV_uniq : ∀ (v : Coord S → ℤ) (top : ℤ), (∀ c, |v c| < 50) →
      evalV v + top * (100 : ℤ) ^ D = 0 → top = 0 ∧ ∀ c, v c = 0 := by
    intro v top hb hsum
    have hsum' : (∑ i : Fin D, v (eC.symm i) * (100 : ℤ) ^ i.val) + top * (100 : ℤ) ^ D = 0 := by
      have heq : (∑ i : Fin D, v (eC.symm i) * (100 : ℤ) ^ i.val) = evalV v := by
        dsimp [evalV]
        refine Fintype.sum_equiv eC.symm _ _ fun i => ?_
        simp
      rwa [heq]
    obtain ⟨ht, hf⟩ := base100_unique D (fun i => v (eC.symm i)) top (fun i => hb _) hsum'
    exact ⟨ht, fun c => by simpa using hf (eC c)⟩
  let shift0 : ℕ := 4 * ∑ i ∈ Finset.range D, 100 ^ i
  have hevalV_bound : ∀ x : PosIdx S, |evalV (vecOf x)| ≤ (∑ i ∈ Finset.range D, (100 : ℤ) ^ i) := by
    intro x
    dsimp [evalV]
    calc |∑ c : Coord S, vecOf x c * (100 : ℤ) ^ (eC c).val|
        ≤ ∑ c : Coord S, |vecOf x c * (100 : ℤ) ^ (eC c).val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Coord S, (100 : ℤ) ^ (eC c).val := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul, abs_pow, show |(100 : ℤ)| = 100 by norm_num]
          calc |vecOf x c| * (100 : ℤ) ^ (eC c).val
              ≤ 1 * (100 : ℤ) ^ (eC c).val := mul_le_mul_of_nonneg_right (vecOf_abs_le_one x c) (by positivity)
            _ = (100 : ℤ) ^ (eC c).val := one_mul _
      _ = ∑ i : Fin D, (100 : ℤ) ^ i.val :=
          Fintype.sum_equiv eC _ _ fun c => rfl
      _ = ∑ i ∈ Finset.range D, (100 : ℤ) ^ i := Fin.sum_univ_eq_sum_range _ D
  have hshift_nonneg : ∀ x : PosIdx S, 0 ≤ 4 * evalV (vecOf x) + (shift0 : ℤ) := by
    intro x
    have hb := (abs_le.mp (hevalV_bound x)).1
    have hs : (shift0 : ℤ) = 4 * ∑ i ∈ Finset.range D, (100 : ℤ) ^ i := by
      dsimp [shift0]; push_cast; rfl
    linarith
  let posN : PosIdx S → ℕ := fun x => (4 * evalV (vecOf x) + (shift0 : ℤ)).toNat
  have hposN_cast : ∀ x : PosIdx S, (posN x : ℤ) = 4 * evalV (vecOf x) + (shift0 : ℤ) :=
    fun x => Int.toNat_of_nonneg (hshift_nonneg x)
  have hposN_dvd4 : ∀ x : PosIdx S, 4 ∣ posN x := by
    intro x
    have h1 : (4 : ℤ) ∣ (posN x : ℤ) := by
      rw [hposN_cast]
      have hs : (shift0 : ℤ) = 4 * ∑ i ∈ Finset.range D, (100 : ℤ) ^ i := by
        dsimp [shift0]; push_cast; rfl
      rw [hs]; exact ⟨evalV (vecOf x) + ∑ i ∈ Finset.range D, (100 : ℤ) ^ i, by ring⟩
    exact Int.ofNat_dvd.mp h1
  have hposN_inj : Function.Injective posN := by
    intro x y hxy
    have h1 : (posN x : ℤ) = (posN y : ℤ) := congrArg Nat.cast hxy
    rw [hposN_cast, hposN_cast] at h1
    have h2 : evalV (fun c => vecOf x c - vecOf y c) + 0 * (100 : ℤ) ^ D = 0 := by
      rw [hevalV_sub, zero_mul, add_zero]; linarith
    have hb : ∀ c, |vecOf x c - vecOf y c| < 50 := by
      intro c; have hx := abs_le.mp (vecOf_abs_le_one x c); have hy := abs_le.mp (vecOf_abs_le_one y c)
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨_, h0⟩ := hevalV_uniq _ 0 hb h2
    exact vecOf_injective (funext fun c => sub_eq_zero.mp (h0 c))
  have hposN_no_mid : ∀ x y z : PosIdx S, 2 * posN x = posN y + posN z → x = y ∧ x = z := by
    intro x y z h
    have h1 : 2 * (posN x : ℤ) = (posN y : ℤ) + (posN z : ℤ) := by exact_mod_cast h
    rw [hposN_cast, hposN_cast, hposN_cast] at h1
    have h2 : evalV (fun c => 2 * vecOf x c - (vecOf y c + vecOf z c)) + 0 * (100 : ℤ) ^ D = 0 := by
      rw [hevalV_sub, hevalV_smul, hevalV_add, zero_mul, add_zero]; linarith
    have hb : ∀ c, |2 * vecOf x c - (vecOf y c + vecOf z c)| < 50 := by
      intro c
      have hx := abs_le.mp (vecOf_abs_le_one x c)
      have hy := abs_le.mp (vecOf_abs_le_one y c)
      have hz := abs_le.mp (vecOf_abs_le_one z c)
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨_, h0⟩ := hevalV_uniq _ 0 hb h2
    exact vecOf_no_midpoint x y z (fun c => by linarith [h0 c])
  let k0 : ℕ := 4 * 100 ^ D
  have hk0_cast : (k0 : ℤ) = 4 * (100 : ℤ) ^ D := by simp [k0]
  let P_nat : Finset ℕ := Finset.univ.image posN
  let pairS_nat : Finset ℕ := P_nat.offDiag.image (fun xy => xy.1 + xy.2)
  let tSumN : TargetIdx S → ℕ := fun t =>
    (4 * evalV (targetVec t) + 2 * (shift0 : ℤ)).toNat
  have htSumN_eq : ∀ t x y, (∀ c, vecOf x c + vecOf y c = targetVec t c) →
      tSumN t = posN x + posN y := by
    intro t x y hxy
    have hadd : evalV (vecOf x) + evalV (vecOf y) = evalV (targetVec t) := by
      rw [← hevalV_add, show (fun c => vecOf x c + vecOf y c) = targetVec t from funext hxy]
    have h1 : (posN x : ℤ) + (posN y : ℤ) = 4 * evalV (targetVec t) + 2 * (shift0 : ℤ) := by
      rw [hposN_cast, hposN_cast]; linarith
    dsimp [tSumN]
    rw [← h1]
    exact_mod_cast (Int.toNat_natCast (posN x + posN y))
  have htSumN_iff : ∀ t u v, posN u + posN v = tSumN t ↔ ∀ c, vecOf u c + vecOf v c = targetVec t c := by
    intro t u v
    constructor
    · intro hsum
      obtain ⟨x0, y0, _, h0⟩ := targetVec_is_pairSum t
      rw [htSumN_eq t x0 y0 h0] at hsum
      have hz : (posN u : ℤ) + (posN v : ℤ) = (posN x0 : ℤ) + (posN y0 : ℤ) := by exact_mod_cast hsum
      rw [hposN_cast, hposN_cast, hposN_cast, hposN_cast] at hz
      have hv : evalV (fun c => (vecOf u c + vecOf v c) - (vecOf x0 c + vecOf y0 c)) +
          0 * (100 : ℤ) ^ D = 0 := by
        rw [hevalV_sub, hevalV_add, hevalV_add, zero_mul, add_zero]; linarith
      have hb : ∀ c, |(vecOf u c + vecOf v c) - (vecOf x0 c + vecOf y0 c)| < 50 := by
        intro c
        have a1 := abs_le.mp (vecOf_abs_le_one u c); have a2 := abs_le.mp (vecOf_abs_le_one v c)
        have a3 := abs_le.mp (vecOf_abs_le_one x0 c); have a4 := abs_le.mp (vecOf_abs_le_one y0 c)
        rw [abs_lt]; constructor <;> linarith
      obtain ⟨_, hdiff⟩ := hevalV_uniq _ 0 hb hv
      intro c; rw [← h0 c]; linarith [hdiff c]
    · intro hvec; exact (htSumN_eq t u v hvec).symm
  have htSumN_mem_pairS : ∀ t : TargetIdx S, tSumN t ∈ pairS_nat := by
    intro t
    obtain ⟨x, y, hxy, hvec⟩ := targetVec_is_pairSum t
    rw [htSumN_eq t x y hvec]
    refine Finset.mem_image.mpr ⟨(posN x, posN y), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_image_of_mem _ (Finset.mem_univ y), fun h => hxy (hposN_inj h)⟩
  have htSumN_inj : Function.Injective tSumN := by
    intro t1 t2 h
    obtain ⟨x1, y1, _, h1⟩ := targetVec_is_pairSum t1
    have h2 : posN x1 + posN y1 = tSumN t2 := by rw [← htSumN_eq t1 x1 y1 h1, h]
    have hvec2 := (htSumN_iff t2 x1 y1).mp h2
    exact targetVec_injective (funext fun c => (h1 c).symm.trans (hvec2 c))
  let I_nat : Finset ℕ := Finset.univ.image tSumN
  have hI_sub_pairS : I_nat ⊆ pairS_nat := by
    intro s hs; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs; exact htSumN_mem_pairS t
  let qN : ℕ → ℕ := fun s => if s ∈ I_nat then s / 2 + k0 else (s + k0) / 2
  have hpairS_dvd4 : ∀ s ∈ pairS_nat, 4 ∣ s := by
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_offDiag] at hab
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hab.1
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hab.2.1
    exact dvd_add (hposN_dvd4 x) (hposN_dvd4 y)
  have hqN_double : ∀ s ∈ pairS_nat, 2 * qN s = if s ∈ I_nat then s + 2 * k0 else s + k0 := by
    intro s hs
    obtain ⟨u, hu⟩ := hpairS_dvd4 s hs
    dsimp [qN]
    split_ifs <;> dsimp [k0] <;> omega
  let B_nat : Finset ℕ := P_nat ∪ P_nat.image (· + k0) ∪ pairS_nat.image qN
  have hB_class : ∀ x ∈ B_nat,
      (∃ u : PosIdx S, x = posN u) ∨
      (∃ u : PosIdx S, x = posN u + k0) ∨
      (∃ s ∈ I_nat, x = qN s) ∨
      (∃ s ∈ pairS_nat, s ∉ I_nat ∧ x = qN s) := by
    intro x hx
    simp only [B_nat, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with (hP | ⟨a, ha, rfl⟩) | ⟨s, hs, rfl⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hP
      exact Or.inl ⟨u, rfl⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      exact Or.inr (Or.inl ⟨u, rfl⟩)
    · by_cases hI : s ∈ I_nat
      · exact Or.inr (Or.inr (Or.inl ⟨s, hI, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s, hs, hI, rfl⟩))
  have hB_repr : ∀ x ∈ B_nat,
      ∃ (v : Coord S → ℤ) (top : ℤ),
        (∀ c, |v c| ≤ 4) ∧
        (2 * (x : ℤ) - 2 * (shift0 : ℤ) = 2 * evalV v + top * (100 : ℤ) ^ D) ∧
        ((top = 0 ∧ ∃ u : PosIdx S, x = posN u) ∨
         (top = 8 ∧ ((∃ u : PosIdx S, x = posN u + k0) ∨ (∃ s ∈ I_nat, x = qN s))) ∨
         (top = 4 ∧ ∃ s ∈ pairS_nat, s ∉ I_nat ∧ x = qN s)) := by
    intro x hx
    rcases hB_class x hx with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨s, hsI, rfl⟩ | ⟨s, hsP, hsNI, rfl⟩
    · refine ⟨fun c => 4 * vecOf u c, 0, fun c => ?_, ?_, Or.inl ⟨rfl, u, rfl⟩⟩
      · rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num]; linarith [vecOf_abs_le_one u c]
      · rw [hposN_cast, hevalV_smul]; ring
    · refine ⟨fun c => 4 * vecOf u c, 8, fun c => ?_, ?_, Or.inr (Or.inl ⟨rfl, Or.inl ⟨u, rfl⟩⟩)⟩
      · rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num]; linarith [vecOf_abs_le_one u c]
      · rw [Nat.cast_add, hposN_cast, hevalV_smul, hk0_cast]; ring
    · have hsP := hI_sub_pairS hsI
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hsP
      rw [Finset.mem_offDiag] at hab
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab.1
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab.2.1
      have h2q : 2 * qN (posN u1 + posN u2) = posN u1 + posN u2 + 2 * k0 := by
        have h := hqN_double (posN u1 + posN u2) hsP
        simp only [hsI, ↓reduceIte] at h; exact h
      refine ⟨fun c => 2 * (vecOf u1 c + vecOf u2 c), 8, fun c => ?_, ?_,
        Or.inr (Or.inl ⟨rfl, Or.inr ⟨posN u1 + posN u2, hsI, rfl⟩⟩)⟩
      · have a1 := abs_le.mp (vecOf_abs_le_one u1 c)
        have a2 := abs_le.mp (vecOf_abs_le_one u2 c)
        rw [abs_le]; constructor <;> linarith
      · have h2qz : (2 : ℤ) * (qN (posN u1 + posN u2) : ℤ) =
            (posN u1 : ℤ) + (posN u2 : ℤ) + 2 * (k0 : ℤ) := by exact_mod_cast h2q
        rw [h2qz, hposN_cast, hposN_cast, hevalV_smul, hevalV_add, hk0_cast]; ring
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hsP
      rw [Finset.mem_offDiag] at hab
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab.1
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab.2.1
      have h2q : 2 * qN (posN u1 + posN u2) = posN u1 + posN u2 + k0 := by
        have h := hqN_double (posN u1 + posN u2) hsP
        simp only [hsNI, ↓reduceIte] at h; exact h
      refine ⟨fun c => 2 * (vecOf u1 c + vecOf u2 c), 4, fun c => ?_, ?_,
        Or.inr (Or.inr ⟨rfl, posN u1 + posN u2, hsP, hsNI, rfl⟩)⟩
      · have a1 := abs_le.mp (vecOf_abs_le_one u1 c)
        have a2 := abs_le.mp (vecOf_abs_le_one u2 c)
        rw [abs_le]; constructor <;> linarith
      · have h2qz : (2 : ℤ) * (qN (posN u1 + posN u2) : ℤ) =
            (posN u1 : ℤ) + (posN u2 : ℤ) + (k0 : ℤ) := by exact_mod_cast h2q
        rw [h2qz, hposN_cast, hposN_cast, hevalV_smul, hevalV_add, hk0_cast]; ring
  let shiftTop : ℕ → ℤ := fun i => if i = 0 then 0 else if i = 1 then 8 else 32 * ((i : ℤ) - 1)
  have hshiftTop : ∀ i : ℕ, 2 * (shiftK k0 i : ℤ) = shiftTop i * (100 : ℤ) ^ D := by
    intro i
    dsimp [shiftK, shiftTop, k0]
    split_ifs with h0 h1
    · simp
    · push_cast; ring
    · have hi : 1 ≤ i := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi]
      push_cast; ring
  have hshiftTop_inj : ∀ i1 i2, shiftTop i1 = shiftTop i2 → i1 = i2 := by
    intro i1 i2 h; dsimp [shiftTop] at h; split_ifs at h <;> omega
  have hP_disj_shift_nat : ∀ p ∈ P_nat, p + k0 ∉ P_nat := by
    intro p hp hpk
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u2, _, hu2⟩ := Finset.mem_image.mp hpk
    have hz : (posN u1 : ℤ) + (k0 : ℤ) = (posN u2 : ℤ) := by exact_mod_cast hu2.symm
    rw [hposN_cast, hposN_cast] at hz
    have he : evalV (fun c => 4 * (vecOf u1 c - vecOf u2 c)) + 4 * (100 : ℤ) ^ D = 0 := by
      rw [hevalV_smul, hevalV_sub]; linarith [hk0_cast]
    have hb : ∀ c, |4 * (vecOf u1 c - vecOf u2 c)| < 50 := by
      intro c; have a1 := abs_le.mp (vecOf_abs_le_one u1 c); have a2 := abs_le.mp (vecOf_abs_le_one u2 c)
      rw [abs_lt]; constructor <;> linarith
    have ⟨htop, _⟩ := hevalV_uniq _ 4 hb he
    omega
  have hqN_inj : ∀ s1 ∈ pairS_nat, ∀ s2 ∈ pairS_nat, qN s1 = qN s2 → s1 = s2 := by
    intro s1 hs1 s2 hs2 hq
    have h1 := hqN_double s1 hs1
    have h2 := hqN_double s2 hs2
    rw [hq] at h1
    have heq : (if s1 ∈ I_nat then s1 + 2 * k0 else s1 + k0) =
        if s2 ∈ I_nat then s2 + 2 * k0 else s2 + k0 := h1.symm.trans h2
    have htop_pair : ∀ s ∈ pairS_nat, ∃ v : Coord S → ℤ, (∀ c, |v c| ≤ 8) ∧
        (s : ℤ) - 2 * (shift0 : ℤ) = evalV v := by
      intro s hs
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_offDiag] at hab
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab.1
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab.2.1
      refine ⟨fun c => 4 * (vecOf u1 c + vecOf u2 c), fun c => ?_, ?_⟩
      · have a1 := abs_le.mp (vecOf_abs_le_one u1 c); have a2 := abs_le.mp (vecOf_abs_le_one u2 c)
        rw [abs_le]; constructor <;> linarith
      · rw [Nat.cast_add, hposN_cast, hposN_cast, hevalV_smul, hevalV_add]; ring
    by_cases hI1 : s1 ∈ I_nat <;> by_cases hI2 : s2 ∈ I_nat
    · simp only [hI1, hI2, ↓reduceIte] at heq; omega
    · simp only [hI1, hI2, ↓reduceIte] at heq
      obtain ⟨v1, hb1, hv1⟩ := htop_pair s1 hs1
      obtain ⟨v2, hb2, hv2⟩ := htop_pair s2 hs2
      have h0 : evalV (fun c => v1 c - v2 c) + 4 * (100 : ℤ) ^ D = 0 := by
        have heqz : (s1 : ℤ) + 2 * (k0 : ℤ) = (s2 : ℤ) + (k0 : ℤ) := by exact_mod_cast heq
        rw [hevalV_sub]; linarith [hk0_cast]
      have ⟨htop, _⟩ := hevalV_uniq _ 4 (fun c => by
        have := abs_le.mp (hb1 c); have := abs_le.mp (hb2 c); rw [abs_lt]; constructor <;> linarith) h0
      omega
    · simp only [hI1, hI2, ↓reduceIte] at heq
      obtain ⟨v1, hb1, hv1⟩ := htop_pair s1 hs1
      obtain ⟨v2, hb2, hv2⟩ := htop_pair s2 hs2
      have h0 : evalV (fun c => v2 c - v1 c) + 4 * (100 : ℤ) ^ D = 0 := by
        have heqz : (s1 : ℤ) + (k0 : ℤ) = (s2 : ℤ) + 2 * (k0 : ℤ) := by exact_mod_cast heq
        rw [hevalV_sub]; linarith [hk0_cast]
      have ⟨htop, _⟩ := hevalV_uniq _ 4 (fun c => by
        have := abs_le.mp (hb1 c); have := abs_le.mp (hb2 c); rw [abs_lt]; constructor <;> linarith) h0
      omega
    · simp only [hI1, hI2, ↓reduceIte] at heq; omega
  have hsums_disj_nat : ∀ s1 ∈ pairS_nat, ∀ s2 ∈ pairS_nat, s1 + k0 ≠ s2 + 2 * k0 := by
    intro s1 hs1 s2 hs2 heq
    obtain ⟨⟨a1, b1⟩, hab1, rfl⟩ := Finset.mem_image.mp hs1
    rw [Finset.mem_offDiag] at hab1
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab1.1
    obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab1.2.1
    obtain ⟨⟨a2, b2⟩, hab2, rfl⟩ := Finset.mem_image.mp hs2
    rw [Finset.mem_offDiag] at hab2
    obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp hab2.1
    obtain ⟨v2, _, rfl⟩ := Finset.mem_image.mp hab2.2.1
    have heqz : (posN u1 : ℤ) + (posN u2 : ℤ) + (k0 : ℤ) =
        (posN v1 : ℤ) + (posN v2 : ℤ) + 2 * (k0 : ℤ) := by exact_mod_cast heq
    rw [hposN_cast, hposN_cast, hposN_cast, hposN_cast] at heqz
    have h0 : evalV (fun c => 4 * ((vecOf v1 c + vecOf v2 c) - (vecOf u1 c + vecOf u2 c))) +
        4 * (100 : ℤ) ^ D = 0 := by
      rw [hevalV_smul, hevalV_sub, hevalV_add, hevalV_add]; linarith [hk0_cast]
    have hb : ∀ c, |4 * ((vecOf v1 c + vecOf v2 c) - (vecOf u1 c + vecOf u2 c))| < 50 := by
      intro c
      have a1 := abs_le.mp (vecOf_abs_le_one v1 c); have a2 := abs_le.mp (vecOf_abs_le_one v2 c)
      have a3 := abs_le.mp (vecOf_abs_le_one u1 c); have a4 := abs_le.mp (vecOf_abs_le_one u2 c)
      rw [abs_lt]; constructor <;> linarith
    have ⟨htop, _⟩ := hevalV_uniq _ 4 hb h0
    omega
  have hlin_nat : ∀ p1 ∈ B_nat, ∀ p2 ∈ B_nat, ∀ i1 i2,
      p1 + shiftK k0 i1 = p2 + shiftK k0 i2 →
      (p1 = p2 ∧ i1 = i2) ∨ (p1 ∈ P_nat ∧ i1 = 1 ∧ p2 = p1 + k0 ∧ i2 = 0) ∨
        (p2 ∈ P_nat ∧ i2 = 1 ∧ p1 = p2 + k0 ∧ i1 = 0) := by
    intro p1 hp1 p2 hp2 i1 i2 heq
    obtain ⟨v1, top1, hb1, hr1, hc1⟩ := hB_repr p1 hp1
    obtain ⟨v2, top2, hb2, hr2, hc2⟩ := hB_repr p2 hp2
    have heqz : 2 * (p1 : ℤ) + 2 * (shiftK k0 i1 : ℤ) = 2 * (p2 : ℤ) + 2 * (shiftK k0 i2 : ℤ) := by
      exact_mod_cast (show 2 * p1 + 2 * shiftK k0 i1 = 2 * p2 + 2 * shiftK k0 i2 by omega)
    have h0 : evalV (fun c => 2 * (v1 c - v2 c)) +
        (top1 + shiftTop i1 - top2 - shiftTop i2) * (100 : ℤ) ^ D = 0 := by
      have hs1 := hshiftTop i1; have hs2 := hshiftTop i2
      rw [hevalV_smul, hevalV_sub]; linarith
    have hb : ∀ c, |2 * (v1 c - v2 c)| < 50 := by
      intro c; have a1 := abs_le.mp (hb1 c); have a2 := abs_le.mp (hb2 c)
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨htop, _⟩ := hevalV_uniq _ _ hb h0
    have htop_eq : top1 + shiftTop i1 = top2 + shiftTop i2 := by linarith
    have hno_q : ∀ (u : PosIdx S) (s : ℕ), s ∈ I_nat → posN u + k0 ≠ qN s := by
      intro u s hsI hxq
      have hsP := hI_sub_pairS hsI
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hsP
      rw [Finset.mem_offDiag] at hab
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab.1
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab.2.1
      have h2q := hqN_double (posN u1 + posN u2) hsP
      simp only [hsI, ↓reduceIte] at h2q
      rw [← hxq] at h2q
      have hmid : 2 * posN u = posN u1 + posN u2 := by omega
      obtain ⟨rfl, rfl⟩ := hposN_no_mid u u1 u2 hmid
      exact hab.2.2 rfl
    rcases hc1 with ⟨ht1, u1, rfl⟩ | ⟨ht1, h1'⟩ | ⟨ht1, s1, hs1P, hs1NI, rfl⟩ <;>
    rcases hc2 with ⟨ht2, u2, rfl⟩ | ⟨ht2, h2'⟩ | ⟨ht2, s2, hs2P, hs2NI, rfl⟩
    · rw [ht1, ht2] at htop_eq
      have hi : i1 = i2 := hshiftTop_inj i1 i2 (by linarith)
      subst hi; left; exact ⟨by omega, rfl⟩
    · rw [ht1, ht2] at htop_eq
      have hi12 : i1 = 1 ∧ i2 = 0 := by
        dsimp [shiftTop] at htop_eq; split_ifs at htop_eq <;> omega
      rcases hi12 with ⟨rfl, rfl⟩
      simp only [shiftK, one_ne_zero, ite_false, ite_true, add_zero] at heq
      rcases h2' with ⟨u2, rfl⟩ | ⟨s2, hs2I, rfl⟩
      · right; left
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u1), rfl, heq.symm, rfl⟩
      · exact (hno_q u1 s2 hs2I heq).elim
    · rw [ht1, ht2] at htop_eq; dsimp [shiftTop] at htop_eq; split_ifs at htop_eq <;> omega
    · rw [ht1, ht2] at htop_eq
      have hi12 : i1 = 0 ∧ i2 = 1 := by
        dsimp [shiftTop] at htop_eq; split_ifs at htop_eq <;> omega
      rcases hi12 with ⟨rfl, rfl⟩
      simp only [shiftK, one_ne_zero, ite_false, ite_true, add_zero] at heq
      rcases h1' with ⟨u1, rfl⟩ | ⟨s1, hs1I, rfl⟩
      · right; right
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u2), rfl, heq, rfl⟩
      · exact (hno_q u2 s1 hs1I heq.symm).elim
    · rw [ht1, ht2] at htop_eq
      have hi : i1 = i2 := hshiftTop_inj i1 i2 (by linarith)
      subst hi; left; exact ⟨by omega, rfl⟩
    · rw [ht1, ht2] at htop_eq; dsimp [shiftTop] at htop_eq; split_ifs at htop_eq <;> omega
    · rw [ht1, ht2] at htop_eq; dsimp [shiftTop] at htop_eq; split_ifs at htop_eq <;> omega
    · rw [ht1, ht2] at htop_eq; dsimp [shiftTop] at htop_eq; split_ifs at htop_eq <;> omega
    · rw [ht1, ht2] at htop_eq
      have hi : i1 = i2 := hshiftTop_inj i1 i2 (by linarith)
      subst hi; left; exact ⟨by omega, rfl⟩
  have hno_double_nat : ∀ p ∈ B_nat, ∀ i, ∀ s ∈ I_nat, 2 * p + shiftK k0 i ≠ s + k0 := by
    intro p hp i s hsI heq
    have hsP := hI_sub_pairS hsI
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hsP
    rw [Finset.mem_offDiag] at hab
    obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab.1
    obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab.2.1
    obtain ⟨vp, topP, hbp, hrp, hcp⟩ := hB_repr p hp
    have heqz : 2 * (2 * (p : ℤ)) + 2 * (shiftK k0 i : ℤ) =
        2 * ((posN u1 : ℤ) + (posN u2 : ℤ) + (k0 : ℤ)) := by
      exact_mod_cast (show 2 * (2 * p) + 2 * shiftK k0 i = 2 * (posN u1 + posN u2 + k0) by omega)
    have h0 : evalV (fun c => 4 * (vp c - 2 * (vecOf u1 c + vecOf u2 c))) +
        (2 * topP + shiftTop i - 8) * (100 : ℤ) ^ D = 0 := by
      have hsi := hshiftTop i
      rw [hposN_cast, hposN_cast] at heqz
      rw [hevalV_smul, hevalV_sub, hevalV_smul, hevalV_add]; linarith [hk0_cast]
    have hb : ∀ c, |4 * (vp c - 2 * (vecOf u1 c + vecOf u2 c))| < 50 := by
      intro c
      have ap := abs_le.mp (hbp c)
      have a1 := abs_le.mp (vecOf_abs_le_one u1 c)
      have a2 := abs_le.mp (vecOf_abs_le_one u2 c)
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨htop, _⟩ := hevalV_uniq _ _ hb h0
    rcases hcp with ⟨htp, u, rfl⟩ | ⟨htp, _⟩ | ⟨htp, s', hs'P, hs'NI, rfl⟩
    · rw [htp] at htop
      have hi1 : i = 1 := by dsimp [shiftTop] at htop; split_ifs at htop <;> omega
      subst hi1
      simp only [shiftK, one_ne_zero, ite_false, ite_true] at heq
      have hmid : 2 * posN u = posN u1 + posN u2 := by omega
      obtain ⟨rfl, rfl⟩ := hposN_no_mid u u1 u2 hmid
      exact hab.2.2 rfl
    · rw [htp] at htop; dsimp [shiftTop] at htop; split_ifs at htop <;> omega
    · rw [htp] at htop
      have hi0 : i = 0 := by dsimp [shiftTop] at htop; split_ifs at htop <;> omega
      subst hi0
      simp only [shiftK, ite_true, add_zero] at heq
      have h2q := hqN_double s' hs'P
      simp only [hs'NI, ↓reduceIte] at h2q
      have hss : s' = posN u1 + posN u2 := by omega
      exact hs'NI (hss.symm ▸ hsI)
  have hsum_lt : ∑ i ∈ Finset.range D, 100 ^ i < 100 ^ D := by
    have h1 : 99 * ∑ i ∈ Finset.range D, 100 ^ i + 1 = 100 ^ D := by
      induction D with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega
    omega
  let Lmax : ℕ := 16 * 100 ^ D
  have hposN_le : ∀ x : PosIdx S, posN x ≤ 8 * 100 ^ D := by
    intro x
    have h1 := (abs_le.mp (hevalV_bound x)).2
    have h2 : (posN x : ℤ) ≤ 8 * (∑ i ∈ Finset.range D, (100 : ℤ) ^ i) := by
      rw [hposN_cast]
      have hs : (shift0 : ℤ) = 4 * ∑ i ∈ Finset.range D, (100 : ℤ) ^ i := by
        dsimp [shift0]; push_cast; rfl
      linarith
    have h3 : (∑ i ∈ Finset.range D, (100 : ℤ) ^ i) ≤ (100 : ℤ) ^ D := by exact_mod_cast hsum_lt.le
    have h4 : (posN x : ℤ) ≤ 8 * (100 : ℤ) ^ D := by linarith
    exact_mod_cast h4
  have hB_le : ∀ x ∈ B_nat, x ≤ Lmax := by
    intro x hx
    rcases hB_class x hx with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨s, hsI, rfl⟩ | ⟨s, hsP, hsNI, rfl⟩
    · have := hposN_le u; dsimp [Lmax]; omega
    · have := hposN_le u; dsimp [Lmax, k0]; omega
    · have hsP := hI_sub_pairS hsI
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hsP
      rw [Finset.mem_offDiag] at hab
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab.1
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab.2.1
      have h2q := hqN_double (posN u1 + posN u2) hsP
      simp only [hsI, ↓reduceIte] at h2q
      have := hposN_le u1; have := hposN_le u2; dsimp [Lmax, k0] at *; omega
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hsP
      rw [Finset.mem_offDiag] at hab
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp hab.1
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp hab.2.1
      have h2q := hqN_double (posN u1 + posN u2) hsP
      simp only [hsNI, ↓reduceIte] at h2q
      have := hposN_le u1; have := hposN_le u2; dsimp [Lmax, k0] at *; omega
  exact ⟨{
    k0 := k0
    Lmax := Lmax
    posN := posN
    tSumN := tSumN
    qN := qN
    P_nat := P_nat
    pairS_nat := pairS_nat
    I_nat := I_nat
    B_nat := B_nat
    hk0_ge4 := by have : 1 ≤ 100 ^ D := Nat.one_le_pow _ _ (by decide); dsimp [k0]; omega
    hk0_le := by dsimp [k0, Lmax]; omega
    hP_eq := rfl
    hI_eq := rfl
    hpairS_eq := rfl
    hposN_inj := hposN_inj
    htSumN_iff := htSumN_iff
    htSumN_inj := htSumN_inj
    hI_sub_pairS := hI_sub_pairS
    hP_sub_B := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    hP_shift_sub_B := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    hq_mem_B := fun s hs => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    hqN_double := hqN_double
    hP_disj_shift := hP_disj_shift_nat
    hqN_inj := hqN_inj
    hsums_disj := hsums_disj_nat
    hlin := hlin_nat
    hno_double := hno_double_nat
    hB_le := hB_le
  }⟩

lemma build_primeGrid {W : ℕ → Prop} (hW : REPred W) (n0 : ℕ) (hn0 : 3 ≤ n0) :
    Nonempty (PrimeGrid W n0) := by
  classical
  obtain ⟨S, hS⟩ := exists_gateSys_of_REPred hW
  obtain ⟨N⟩ := build_natGrid S
  let pad : ℕ := 400 * (N.Lmax + 1) * n0
  have hlen3 : 3 ≤ pad + N.Lmax + 1 := by
    have : 400 ≤ pad := by dsimp [pad]; nlinarith
    omega
  obtain ⟨a0, step, ha0, hstep, hprimes⟩ :=
    Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.1
      (pad + N.Lmax + 1) 1000 hlen3
  let a' : ℕ := a0 + pad * step
  let aff : ℕ → ℕ := fun x => a' + x * step
  let k : ℕ := N.k0 * step
  let r : ℕ := a' + a' / 6
  have hpad_le : pad * step ≤ a' := by omega
  have haff_inj : Function.Injective aff := by
    intro x y h; dsimp [aff] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (show x * step = y * step by omega)
  have h2a_inj : Function.Injective (fun s0 : ℕ => 2 * a' + s0 * step) := by
    intro s1 s2 h
    dsimp at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (show s1 * step = s2 * step by omega)
  have haff_prime : ∀ x ≤ N.Lmax, Nat.Prime (aff x) ∧ Odd (aff x) := by
    intro x hx
    have hmem : pad + x ∈ Finset.range (pad + N.Lmax + 1) := Finset.mem_range.mpr (by omega)
    have hp := hprimes (pad + x) hmem
    have heq : a0 + (pad + x) * step = aff x := by dsimp [aff, a']; ring
    rw [heq] at hp
    have hgt2 : 2 < aff x := by dsimp [aff]; omega
    exact ⟨hp, hp.odd_of_ne_two hgt2.ne'⟩
  obtain ⟨pStar, hpStar_ge, hpStar_p⟩ := Nat.exists_infinite_primes (2 * r + 1)
  have hpStar_odd : Odd pStar := hpStar_p.odd_of_ne_two (by omega)
  let Bsmall : Finset ℕ := N.B_nat.image aff
  let Pprime : Finset ℕ := N.P_nat.image aff
  let Iprime : Finset ℕ := N.I_nat.image (fun s => 2 * a' + s * step)
  have haff_pair : ∀ x y, aff x + aff y = 2 * a' + (x + y) * step := by
    intro x y; dsimp [aff]; ring
  have haff_shift : ∀ x i, aff x + shiftK k i = aff (x + shiftK N.k0 i) := by
    intro x i; dsimp [aff, shiftK, k]; split_ifs <;> ring
  have hpair_img : Pprime.offDiag.image (fun xy => xy.1 + xy.2) =
      N.pairS_nat.image (fun s => 2 * a' + s * step) := by
    rw [N.hpairS_eq]
    ext z
    simp only [Finset.mem_image, Finset.mem_offDiag, Pprime]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, rfl⟩, hne⟩, rfl⟩
      refine ⟨x1 + x2, ⟨(x1, x2), ⟨hx1, hx2, fun h => hne (congrArg aff h)⟩, rfl⟩, ?_⟩
      exact (haff_pair x1 x2).symm
    · rintro ⟨s, ⟨⟨x1, x2⟩, ⟨hx1, hx2, hne⟩, rfl⟩, rfl⟩
      refine ⟨(aff x1, aff x2), ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, rfl⟩, fun h => hne (haff_inj h)⟩, ?_⟩
      exact haff_pair x1 x2
  let tPrime : TargetIdx S → ℕ := fun t => 2 * a' + N.tSumN t * step
  have htPrime_inj : Function.Injective tPrime := fun t1 t2 h => N.htSumN_inj (h2a_inj h)
  have hIprime_eq : Iprime = Finset.univ.image tPrime := by
    ext z; simp [Iprime, N.hI_eq, tPrime]
  let g0 : Fin S.G := ⟨0, S.hG⟩
  let m : ℕ := tPrime (.tGate g0) + k
  let cVal : ℕ → ℕ → ℤ := fun e s =>
    if h : ∃ t : TargetIdx S, tPrime t = s then targetRhs e (Classical.choose h) else 0
  have hcVal_tPrime : ∀ e t, cVal e (tPrime t) = targetRhs e t := by
    intro e t
    have hex : ∃ t', tPrime t' = tPrime t := ⟨t, rfl⟩
    simp only [cVal, hex, ↓reduceDIte]
    rw [htPrime_inj (Classical.choose_spec hex)]
  let cPoly : Polynomial ℤ :=
    1 + ∑ s ∈ Iprime.erase (tPrime (.tGate g0)), Polynomial.C (cVal 0 s) * Polynomial.X ^ (s + k)
  let qOfSum : ℕ → ℕ := fun s =>
    if h : ∃ s0 ∈ N.pairS_nat, 2 * a' + s0 * step = s then aff (N.qN (Classical.choose h)) else 0
  have hqOfSum_eq : ∀ s0 ∈ N.pairS_nat, qOfSum (2 * a' + s0 * step) = aff (N.qN s0) := by
    intro s0 hs0
    have hex : ∃ s1 ∈ N.pairS_nat, 2 * a' + s1 * step = 2 * a' + s0 * step := ⟨s0, hs0, rfl⟩
    simp only [qOfSum, hex, ↓reduceDIte]
    rw [h2a_inj (Classical.choose_spec hex).2]
  have hshift_bound : ∀ i, i ≤ n0 - 2 → 50 * shiftK k i ≤ a' := by
    intro i hi
    have hi_le : i - 1 ≤ n0 := by omega
    have hsh : shiftK k i ≤ 4 * n0 * k := by
      dsimp [shiftK]; split_ifs <;> nlinarith
    have h4k : 4 * k ≤ N.Lmax * step := by dsimp [k]; nlinarith [N.hk0_le]
    have hbig : 400 * (N.Lmax * n0 * step) ≤ a' := by
      calc 400 * (N.Lmax * n0 * step) ≤ 400 * (N.Lmax + 1) * n0 * step := by nlinarith
        _ = pad * step := rfl
        _ ≤ a' := hpad_le
    nlinarith
  refine ⟨{
    Bsmall := Bsmall
    Pprime := Pprime
    Iprime := Iprime
    pStar := pStar
    k := k
    r := r
    m := m
    cPoly := cPoly
    cVal := cVal
    qOfSum := qOfSum
    hP_sub := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image_of_mem _ (N.hP_sub_B hx)
    hP_shift_sub := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      have heq : aff x + k = aff (x + N.k0) := by dsimp [aff, k]; ring
      rw [heq]
      exact Finset.mem_image_of_mem _ (N.hP_shift_sub_B x hx)
    hP_disj_shift := fun p hp hpk => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hpk
      have heq : aff x + k = aff (x + N.k0) := by dsimp [aff, k]; ring
      rw [heq] at hyq
      exact N.hP_disj_shift x hx (haff_inj hyq ▸ hy)
    hB_prime := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact haff_prime x (N.hB_le x hx)
    hpStar_prime := ⟨hpStar_p, hpStar_odd⟩
    hpStar_gt := by omega
    hk_ge4 := by dsimp [k]; nlinarith [N.hk0_ge4]
    hk_pos := by dsimp [k]; nlinarith [N.hk0_ge4]
    hr_pos := by dsimp [r]; omega
    hm_pos := by dsimp [m, tPrime]; omega
    hB_lo := fun p hp => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      dsimp [aff, r]; omega
    hB_hi := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      have hxstep : x * step ≤ N.Lmax * step := Nat.mul_le_mul_right step (N.hB_le x hx)
      have hbig : 400 * (N.Lmax * step) ≤ a' := by
        have h1 : N.Lmax ≤ (N.Lmax + 1) * n0 := by nlinarith
        have h2 : N.Lmax * step ≤ (N.Lmax + 1) * n0 * step := Nat.mul_le_mul_right step h1
        have h3 : 400 * (N.Lmax * step) ≤ pad * step := by dsimp [pad]; linarith
        exact h3.trans hpad_le
      dsimp [aff, r]; omega
    hshift_hi := fun i hi => by
      have := hshift_bound i hi
      dsimp [r]; omega
    hshift_lt_min := fun p hp i hi => by
      have := hshift_bound i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      dsimp [aff]; omega
    hI_sub := by
      rw [hpair_img]
      exact Finset.image_subset_image N.hI_sub_pairS
    hq_mem := fun s hs => by
      rw [hpair_img] at hs
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
      rw [hqOfSum_eq s0 hs0]
      exact Finset.mem_image_of_mem _ (N.hq_mem_B s0 hs0)
    hq_eq := fun s hs => by
      rw [hpair_img] at hs
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
      rw [hqOfSum_eq s0 hs0]
      have hmemI : (2 * a' + s0 * step ∈ Iprime) ↔ s0 ∈ N.I_nat := by
        simp only [Iprime, Finset.mem_image]
        exact ⟨fun ⟨s1, hs1, h⟩ => h2a_inj h ▸ hs1, fun h => ⟨s0, h, rfl⟩⟩
      have h2q := N.hqN_double s0 hs0
      by_cases hI : s0 ∈ N.I_nat
      · have hI' : 2 * a' + s0 * step ∈ Iprime := hmemI.mpr hI
        simp only [hI, ↓reduceIte] at h2q
        simp only [hI', ↓reduceIte]
        dsimp [aff, k]
        calc 2 * (a' + N.qN s0 * step) = 2 * a' + (2 * N.qN s0) * step := by ring
          _ = 2 * a' + (s0 + 2 * N.k0) * step := by rw [h2q]
          _ = 2 * a' + s0 * step + 2 * (N.k0 * step) := by ring
      · have hI' : 2 * a' + s0 * step ∉ Iprime := mt hmemI.mp hI
        simp only [hI, ↓reduceIte] at h2q
        simp only [hI', ↓reduceIte]
        dsimp [aff, k]
        calc 2 * (a' + N.qN s0 * step) = 2 * a' + (2 * N.qN s0) * step := by ring
          _ = 2 * a' + (s0 + N.k0) * step := by rw [h2q]
          _ = 2 * a' + s0 * step + N.k0 * step := by ring
    hq_inj := fun s1 hs1 s2 hs2 hq => by
      rw [hpair_img] at hs1 hs2
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hs1
      obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hs2
      rw [hqOfSum_eq a1 ha1, hqOfSum_eq a2 ha2] at hq
      rw [N.hqN_inj a1 ha1 a2 ha2 (haff_inj hq)]
    hlin_unique := fun p1 hp1 p2 hp2 i1 _ i2 _ heq => by
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hp2
      rw [haff_shift, haff_shift] at heq
      rcases N.hlin x1 hx1 x2 hx2 i1 i2 (haff_inj heq) with
          ⟨rfl, rfl⟩ | ⟨hx1P, rfl, rfl, rfl⟩ | ⟨hx2P, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right; left
        exact ⟨Finset.mem_image_of_mem _ hx1P, rfl, by dsimp [aff, k]; ring, rfl⟩
      · right; right
        exact ⟨Finset.mem_image_of_mem _ hx2P, rfl, by dsimp [aff, k]; ring, rfl⟩
    hno_double_in_I := fun p hp i _ s hsI heq => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨s0, hs0I, rfl⟩ := Finset.mem_image.mp hsI
      have h1 : 2 * aff x + shiftK k i = 2 * a' + (2 * x + shiftK N.k0 i) * step := by
        dsimp [aff, shiftK, k]; split_ifs <;> ring
      have h2 : 2 * a' + s0 * step + k = 2 * a' + (s0 + N.k0) * step := by dsimp [k]; ring
      rw [h1, h2] at heq
      exact N.hno_double x hx i s0 hs0I (h2a_inj heq)
    hsums_disj := fun s1 hs1 s2 hs2 heq => by
      rw [hpair_img] at hs1 hs2
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hs1
      obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hs2
      have h1 : 2 * a' + a1 * step + k = 2 * a' + (a1 + N.k0) * step := by dsimp [k]; ring
      have h2 : 2 * a' + a2 * step + 2 * k = 2 * a' + (a2 + 2 * N.k0) * step := by dsimp [k]; ring
      rw [h1, h2] at heq
      exact N.hsums_disj a1 ha1 a2 ha2 (h2a_inj heq)
    hcPoly_eq := fun e => by
      have hmem0 : tPrime (.tGate g0) ∈ Iprime := by
        rw [hIprime_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hsum_split := Finset.add_sum_erase Iprime
        (fun s => Polynomial.C (cVal e s) * Polynomial.X ^ (s + k)) hmem0
      rw [← hsum_split]
      have hc0 : cVal e (tPrime (.tGate g0)) = (e : ℤ) := by
        rw [hcVal_tPrime]; simp [targetRhs, g0]
      have hrest : (∑ s ∈ Iprime.erase (tPrime (.tGate g0)),
            Polynomial.C (cVal e s) * Polynomial.X ^ (s + k)) =
          ∑ s ∈ Iprime.erase (tPrime (.tGate g0)),
            Polynomial.C (cVal 0 s) * Polynomial.X ^ (s + k) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hne : s ≠ tPrime (.tGate g0) := (Finset.mem_erase.mp hs).1
        have hmem : s ∈ Iprime := (Finset.mem_erase.mp hs).2
        rw [hIprime_eq] at hmem
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hmem
        rw [hcVal_tPrime, hcVal_tPrime]
        have htne : t ≠ .tGate g0 := fun h => hne (congrArg tPrime h)
        cases t with
        | tGate g =>
          have hgne : g.val ≠ 0 := fun hg0 => htne (by congr 1; exact Fin.ext hg0)
          simp [targetRhs, hgne]
        | _ => simp [targetRhs]
      rw [hc0, hrest]
      dsimp [cPoly, m]; ring
    hW_iff := fun e => by
      rw [hS e, pair_sum_sat_iff e]
      let fPos : PosIdx S → ℕ := fun u => aff (N.posN u)
      have hfPos_inj : Function.Injective fPos := haff_inj.comp N.hposN_inj
      have hPprime_eq : Pprime = Finset.univ.image fPos := by
        ext z; simp [Pprime, N.hP_eq, fPos]
      have hsum_transfer : ∀ (Z : PosIdx S → ℤ) (Znat : ℕ → ℤ),
          (∀ u : PosIdx S, Znat (fPos u) = Z u) →
          ∀ t : TargetIdx S,
            (∑ xy ∈ (Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = tPrime t),
              Znat xy.1 * Znat xy.2) =
            ∑ xy ∈ (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
              ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec t c), Z xy.1 * Z xy.2 := by
        intro Z Znat hZZ t
        let mapP : PosIdx S × PosIdx S → ℕ × ℕ := fun xy => (fPos xy.1, fPos xy.2)
        have hmapP_inj : Function.Injective mapP := fun a b h =>
          Prod.ext (hfPos_inj (congrArg Prod.fst h)) (hfPos_inj (congrArg Prod.snd h))
        have hfilt : (Pprime.offDiag.filter fun xy : ℕ × ℕ => xy.1 + xy.2 = tPrime t) =
            (Finset.univ.offDiag.filter fun xy : PosIdx S × PosIdx S =>
              ∀ c, vecOf xy.1 c + vecOf xy.2 c = targetVec t c).image mapP := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ,
            true_and, hPprime_eq, mapP, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩, hne⟩, hsum⟩
            refine ⟨(u, v), ⟨fun h => hne (congrArg fPos h), ?_⟩, rfl, rfl⟩
            dsimp [fPos, tPrime] at hsum
            rw [haff_pair] at hsum
            exact (N.htSumN_iff t u v).mp (h2a_inj hsum)
          · rintro ⟨⟨u, v⟩, ⟨hne, hvec⟩, rfl, rfl⟩
            refine ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩, fun h => hne (hfPos_inj h)⟩, ?_⟩
            dsimp [fPos, tPrime]
            rw [haff_pair, (N.htSumN_iff t u v).mpr hvec]
        rw [hfilt, Finset.sum_image (fun a _ b _ h => hmapP_inj h)]
        refine Finset.sum_congr rfl fun xy _ => ?_
        dsimp [mapP]; rw [hZZ xy.1, hZZ xy.2]
      constructor
      · rintro ⟨Z, hZ⟩
        let Znat : ℕ → ℤ := fun p => if h : ∃ u : PosIdx S, fPos u = p then Z (Classical.choose h) else 0
        have hZZ : ∀ u, Znat (fPos u) = Z u := fun u => by
          have hex : ∃ u', fPos u' = fPos u := ⟨u, rfl⟩
          simp only [Znat, hex, ↓reduceDIte, hfPos_inj (Classical.choose_spec hex)]
        refine ⟨Znat, fun s hs => ?_⟩
        rw [hIprime_eq] at hs
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
        rw [hsum_transfer Z Znat hZZ t, hcVal_tPrime]
        exact hZ t
      · rintro ⟨Znat, hZnat⟩
        refine ⟨fun u => Znat (fPos u), fun t => ?_⟩
        rw [← hsum_transfer (fun u => Znat (fPos u)) Znat (fun _ => rfl) t, ← hcVal_tPrime e t]
        exact hZnat (tPrime t) (by rw [hIprime_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  }⟩

end

end Punc
