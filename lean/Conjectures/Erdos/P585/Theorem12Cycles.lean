import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.Sec4Sampling
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.CyclesSwitches

/-!
# Section 9 Supporting Toolkit for Theorem 1.2 (`2612.05410v1`)

Built directly on `SpectralBridge`, `ProbFoundations`, and `BernsteinChernoff`:
1. Thin `rwMass` monotonicity/stationarity helpers and `spectralSubspace_anti`.
2. Non-backtracking walks, girth lower bound on `|V|`, pruning to minimum degree `≥ 3`,
   greedy disjoint even-cycle packing at small removed fraction, cycle-to-graph conversion,
   and tree-ball walk decay `(4.1)` via `SpectralBridge.eq41_rwPow_le_of_ball_orientation`.
3. Probabilistic selection of the switch pool `V'` (LLL + Chernoff) and the switch cycles
   `C` (Bernstein + Chernoff).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open Conjectures.Erdos.P585.Spec

/-! ## Section 1: Thin Random-Walk and Spectral Helpers -/

lemma rwMass_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) (x : V) (B : Finset V) : 0 ≤ rwMass G i x B :=
  Finset.sum_nonneg fun y _ => rwPow_nonneg G i x y

lemma rwMass_mono {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) (x : V) {A B : Finset V} (hAB : A ⊆ B) :
    rwMass G i x A ≤ rwMass G i x B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun y _ _ => rwPow_nonneg G i x y

lemma rwMass_union_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) (x : V) (A B : Finset V) :
    rwMass G i x (A ∪ B) ≤ rwMass G i x A + rwMass G i x B := by
  unfold rwMass
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun y => rwPow G i x y)
  have hnn : 0 ≤ ∑ y ∈ A ∩ B, rwPow G i x y :=
    Finset.sum_nonneg fun y _ => rwPow_nonneg G i x y
  linarith

lemma rwMass_le_one {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : ∀ x : V, 0 < G.degree x) (i : ℕ) (x : V) (B : Finset V) :
    rwMass G i x B ≤ 1 := by
  calc rwMass G i x B
      ≤ rwMass G i x Finset.univ := rwMass_mono G i x (Finset.subset_univ B)
    _ = 1 := rwPow_row_sum_eq_one G hpos i x

lemma t12_rwMass_one_eq_card_div_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (B : Finset V) :
    rwMass G 1 x B = ((G.neighborFinset x ∩ B).card : ℝ) / (G.degree x : ℝ) := by
  unfold rwMass
  simp_rw [rwPow_one G]
  unfold rwStep
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : B.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ B := by
    ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [hfilt]
  ring

lemma card_le_of_rwMassLe {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : ∀ x : V, 0 < G.degree x) {d_min d_max : ℝ}
    (hdeg : ∀ x : V, d_min ≤ (G.degree x : ℝ) ∧ (G.degree x : ℝ) ≤ d_max)
    (i : ℕ) (B : Finset V) (β : ℝ) (hβ : rwMassLe G i B β) :
    d_min * (B.card : ℝ) ≤ d_max * (Fintype.card V : ℝ) * β := by
  have hsum : ∑ x : V, (G.degree x : ℝ) * rwMass G i x B = ∑ y ∈ B, (G.degree y : ℝ) := by
    unfold rwMass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hrev : ∑ x : V, (G.degree x : ℝ) * rwPow G i x y =
        (G.degree y : ℝ) * ∑ x : V, rwPow G i y x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => rwPow_reversibility G hpos i x y
    rw [hrev, rwPow_row_sum_eq_one G hpos i y, mul_one]
  have hlo : d_min * (B.card : ℝ) ≤ ∑ y ∈ B, (G.degree y : ℝ) := by
    calc d_min * (B.card : ℝ)
        = ∑ _y ∈ B, d_min := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ B, (G.degree y : ℝ) := Finset.sum_le_sum fun y _ => (hdeg y).1
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · have hB0 : B = ∅ := Finset.eq_empty_of_isEmpty B
    simp [hB0]
  · have hβ_nn : 0 ≤ β := le_trans (rwMass_nonneg G i x₀ B) (hβ x₀)
    have hhi : ∑ x : V, (G.degree x : ℝ) * rwMass G i x B ≤ d_max * (Fintype.card V : ℝ) * β := by
      calc ∑ x : V, (G.degree x : ℝ) * rwMass G i x B
          ≤ ∑ x : V, (G.degree x : ℝ) * β :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hβ x) (Nat.cast_nonneg _)
        _ ≤ ∑ _x : V, d_max * β :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdeg x).2 hβ_nn
        _ = d_max * (Fintype.card V : ℝ) * β := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    linarith

lemma spectralSubspace_anti {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ν₁ ν₂ : ℝ} (hle : ν₁ ≤ ν₂) :
    spectralSubspace G ν₂ ≤ spectralSubspace G ν₁ := by
  unfold spectralSubspace
  refine Submodule.span_mono ?_
  rintro v ⟨μ, hμ, heig⟩
  exact ⟨μ, le_trans hle hμ, heig⟩

/-! ## Section 2: Non-Backtracking Walks, Girth, Cycle Packing, and Tree Walk Decay (4.1) -/

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V}
    {u v x y : V} (w : G.Walk u v) (h : s(x, y) ∈ w.edges) :
    x ∈ w.support ∧ y ∈ w.support := by
  induction w with
  | nil => simp at h
  | @cons a b c hab q ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
      rcases h with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp, by simp [SimpleGraph.Walk.start_mem_support]⟩
        · exact ⟨by simp [SimpleGraph.Walk.start_mem_support], by simp⟩
      · rcases ih hmem with ⟨hx, hy⟩
        exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private lemma isCycle_cons_of_isPath_two_le {V : Type*} {G : SimpleGraph V}
    {u a : V} (h : G.Adj u a) (s : G.Walk a u) (hs : s.IsPath) (h2 : 2 ≤ s.length) :
    (SimpleGraph.Walk.cons h s).IsCycle := by
  refine ⟨⟨⟨?_⟩, fun hnil => by cases hnil⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hs.isTrail.edges_nodup⟩
    cases s with
    | nil => simp at h2
    | @cons _ b _ h1 s' =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (heq | hmem)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hua, _⟩ | ⟨hub, _⟩
          · exact h.ne hua
          · subst hub
            cases s' with
            | nil => simp at h2
            | cons h2' s'' =>
                have hnod := hs.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
                have hnod' := hnod.2
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod'
                exact hnod'.1 (SimpleGraph.Walk.end_mem_support s'')
        · have ha_mem := (mem_support_of_mem_edges s' hmem).2
          have hnod := hs.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1 ha_mem
  · simpa [SimpleGraph.Walk.support_cons] using hs.support_nodup

private lemma isPath_takeUntil_first {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a v : V} (p : G.Walk a v) (S : Finset V) (hv : v ∈ S) :
    ∃ (z : V) (q : G.Walk a z),
      z ∈ S ∧ q.length ≤ p.length ∧ (p.IsPath → q.IsPath) ∧
      (∀ y ∈ q.support, y ∈ p.support) ∧
      (∀ y ∈ q.support, y ≠ z → y ∉ S) := by
  induction p with
  | @nil u =>
      refine ⟨u, .nil, hv, le_rfl, fun _ => SimpleGraph.Walk.IsPath.nil, fun _ hy => hy, ?_⟩
      intro y hy hne
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      exact False.elim (hne hy)
  | @cons x b c hxb p' ih =>
      by_cases hx : x ∈ S
      · refine ⟨x, .nil, hx, Nat.zero_le _, fun _ => SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
        · intro y hy; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          subst hy; simp
        · intro y hy hne; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          exact False.elim (hne hy)
      · rcases ih hv with ⟨z, q', hzS, hqlen, hqpath, hqsupp, hqavoid⟩
        refine ⟨z, .cons hxb q', hzS, Nat.succ_le_succ hqlen, ?_, ?_, ?_⟩
        · intro hp
          have hp' : p'.IsPath := hp.of_cons
          have hnod := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          refine SimpleGraph.Walk.IsPath.mk' ?_
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
          exact ⟨fun hmem => hnod.1 (hqsupp x hmem), (hqpath hp').support_nodup⟩
        · intro y hy
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy ⊢
          rcases hy with rfl | hy'
          · exact Or.inl rfl
          · exact Or.inr (hqsupp y hy')
        · intro y hy hne
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hx
          · exact hqavoid y hy' hne

private lemma walk_support_eq_cons_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : w.support = u :: w.support.tail := by
  cases w <;> rfl

private lemma two_distinct_paths_exists_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ p.length + q.length := by
  induction p with
  | nil =>
      cases q with
      | nil => exact False.elim (hne rfl)
      | cons h1 q' =>
          have hnod := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          exact False.elim (hnod.1 (SimpleGraph.Walk.end_mem_support q'))
  | @cons u0 a v0 hp1 p' ih =>
      cases q with
      | nil =>
          have hnod := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          exact False.elim (hnod.1 (SimpleGraph.Walk.end_mem_support p'))
      | @cons _ b _ hq1 q' =>
          by_cases hab : a = b
          · subst hab
            have hne' : p' ≠ q' := fun h => hne (by rw [h])
            rcases ih q' hp.of_cons hq.of_cons hne' with ⟨x, c, hc, hlen⟩
            exact ⟨x, c, hc, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
          · have hv_mem : v0 ∈ q'.support.toFinset :=
              List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q')
            rcases isPath_takeUntil_first p' q'.support.toFinset hv_mem with
              ⟨z, p1, hzS, hp1len, hp1path, hp1supp, hp1avoid⟩
            have hp1_isPath : p1.IsPath := hp1path hp.of_cons
            have hz_q' : z ∈ q'.support := List.mem_toFinset.mp hzS
            let q1 : G.Walk b z := q'.takeUntil z hz_q'
            have hq1_isPath : q1.IsPath := hq.of_cons.takeUntil hz_q'
            have hq1_len : q1.length ≤ q'.length := SimpleGraph.Walk.length_takeUntil_le_length q' hz_q'
            have hq1_supp : ∀ y ∈ q1.support, y ∈ q'.support :=
              fun y hy => SimpleGraph.Walk.support_takeUntil_subset_support q' hz_q' hy
            let s : G.Walk a u0 := p1.append (q1.reverse.concat hq1.symm)
            have hu0_not_p1 : u0 ∉ p1.support := by
              intro hm
              have hnod := hp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
              exact hnod.1 (hp1supp u0 hm)
            have hu0_not_q1 : u0 ∉ q1.support := by
              intro hm
              have hnod := hq.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
              exact hnod.1 (hq1_supp u0 hm)
            have hs_path : s.IsPath := by
              refine SimpleGraph.Walk.IsPath.mk' ?_
              have hsupp_s : s.support = p1.support ++ (q1.reverse.support.tail ++ [u0]) := by
                simp only [s, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat]
                rw [walk_support_eq_cons_tail q1.reverse]
                simp
              rw [hsupp_s, List.nodup_append]
              refine ⟨hp1_isPath.support_nodup, ?_, ?_⟩
              · rw [List.nodup_append]
                refine ⟨hq1_isPath.reverse.support_nodup.tail, List.nodup_singleton u0, ?_⟩
                intro y hy w hw heq
                subst heq
                have hw' : y = u0 := List.mem_singleton.mp hw
                subst hw'
                have hmem_rev : y ∈ q1.reverse.support := List.mem_of_mem_tail hy
                rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem_rev
                exact hu0_not_q1 hmem_rev
              · intro y hyp w hwr heq
                subst heq
                simp only [List.mem_append, List.mem_singleton] at hwr
                rcases hwr with htail | rfl
                · have hne_z : y ≠ z := by
                    intro hyz
                    subst hyz
                    have hnod_rev := hq1_isPath.reverse.support_nodup
                    rw [walk_support_eq_cons_tail q1.reverse, List.nodup_cons] at hnod_rev
                    exact hnod_rev.1 htail
                  have hy_q1 : y ∈ q1.support := by
                    have hmem_rev : y ∈ q1.reverse.support := List.mem_of_mem_tail htail
                    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem_rev
                  exact hp1avoid y hyp hne_z (List.mem_toFinset.mpr (hq1_supp y hy_q1))
                · exact hu0_not_p1 hyp
            have hs_len : s.length = p1.length + q1.length + 1 := by
              simp only [s, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
                SimpleGraph.Walk.length_reverse]
              omega
            have hs_ge2 : 2 ≤ s.length := by
              by_contra hlt
              have hp10 : p1.length = 0 := by omega
              have hq10 : q1.length = 0 := by omega
              cases hp1_eq : p1 with
              | nil =>
                  cases hq1_eq : q1 with
                  | nil => exact hab rfl
                  | cons _ _ =>
                      rw [hq1_eq, SimpleGraph.Walk.length_cons] at hq10
                      omega
              | cons _ _ =>
                  rw [hp1_eq, SimpleGraph.Walk.length_cons] at hp10
                  omega
            refine ⟨u0, .cons hp1 s, isCycle_cons_of_isPath_two_le hp1 s hs_path hs_ge2, ?_⟩
            simp only [SimpleGraph.Walk.length_cons]
            omega

private inductive NoBacktrack {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → Prop
  | nil {u : V} : NoBacktrack (.nil (u := u))
  | single {u v : V} (h : G.Adj u v) : NoBacktrack (.cons h .nil)
  | cons_cons {u v w z : V} (h1 : G.Adj u v) (h2 : G.Adj v w) (q : G.Walk w z)
      (hne : u ≠ w) (hq : NoBacktrack (.cons h2 q)) :
      NoBacktrack (.cons h1 (.cons h2 q))

private lemma noBacktrack_not_isPath_exists_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hnb : NoBacktrack p) (hnp : ¬ p.IsPath) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ p.length := by
  induction hnb with
  | nil => exact False.elim (hnp SimpleGraph.Walk.IsPath.nil)
  | single h =>
      exact False.elim (hnp (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by simp [h.ne])))
  | @cons_cons u v w z h1 h2 q hne hq ih =>
      by_cases hqp : (SimpleGraph.Walk.cons h2 q).IsPath
      · have hu_mem : u ∈ (SimpleGraph.Walk.cons h2 q).support := by
          by_contra hu_nmem
          exact hnp (SimpleGraph.Walk.IsPath.cons hqp hu_nmem)
        let s : G.Walk v u := (SimpleGraph.Walk.cons h2 q).takeUntil u hu_mem
        have hs_path : s.IsPath := hqp.takeUntil hu_mem
        have hs_len_le : s.length ≤ (SimpleGraph.Walk.cons h2 q).length :=
          SimpleGraph.Walk.length_takeUntil_le_length _ hu_mem
        have hu_mem_q : u ∈ q.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu_mem
          exact hu_mem.resolve_left h1.ne
        have hs_ge2 : 2 ≤ s.length := by
          have hvu : v ≠ u := h1.ne.symm
          have hwu : w ≠ u := hne.symm
          have hs_eq : s = .cons h2 (q.takeUntil u hu_mem_q) := by
            simp only [s, SimpleGraph.Walk.takeUntil, hvu, ↓reduceDIte]
          rw [hs_eq, SimpleGraph.Walk.length_cons]
          have hqtake_ge1 : 1 ≤ (q.takeUntil u hu_mem_q).length := by
            cases hqt : q.takeUntil u hu_mem_q with
            | nil => exact False.elim (hwu rfl)
            | cons _ _ => simp
          omega
        refine ⟨u, .cons h1 s, isCycle_cons_of_isPath_two_le h1 s hs_path hs_ge2, ?_⟩
        simp only [SimpleGraph.Walk.length_cons] at hs_len_le ⊢
        omega
      · rcases ih hqp with ⟨x, c, hc, hlen⟩
        simp only [SimpleGraph.Walk.length_cons] at hlen ⊢
        exact ⟨x, c, hc, by omega⟩

private noncomputable def nbBuild {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    ∀ (k : ℕ) (prev curr : V) (hprev : G.Adj prev curr), (Fin k → Fin 2) →
      Σ v : V, { p : G.Walk curr v // p.length = k ∧ NoBacktrack (.cons hprev p) }
  | 0, prev, curr, hprev, _ =>
      ⟨curr, .nil, rfl, .single hprev⟩
  | k + 1, prev, curr, hprev, steps =>
      let S : Finset V := (G.neighborFinset curr).erase prev
      let L : List V := S.toList
      have hcard : 2 ≤ L.length := by
        have h1 : 3 ≤ (G.neighborFinset curr).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hdeg curr
        have h2 : (G.neighborFinset curr).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
        have h3 : L.length = S.card := Finset.length_toList S
        omega
      let idx : Fin L.length := ⟨(steps 0).1, by omega⟩
      let nxt : V := L.get idx
      have hmem : nxt ∈ S := Finset.mem_toList.mp (List.get_mem L idx)
      have hadj : G.Adj curr nxt :=
        (G.mem_neighborFinset curr nxt).mp (Finset.mem_of_mem_erase hmem)
      have hne : prev ≠ nxt := Ne.symm (Finset.ne_of_mem_erase hmem)
      let res := nbBuild G hdeg k curr nxt hadj (fun i => steps i.succ)
      ⟨res.1, .cons hadj res.2.1, by rw [SimpleGraph.Walk.length_cons, res.2.2.1],
        .cons_cons hprev hadj res.2.1 hne res.2.2.2⟩

private lemma nbBuild_support_inj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    ∀ (k : ℕ) (prev curr : V) (hprev : G.Adj prev curr) (s₁ s₂ : Fin k → Fin 2),
      (nbBuild G hdeg k prev curr hprev s₁).2.1.support =
        (nbBuild G hdeg k prev curr hprev s₂).2.1.support → s₁ = s₂
  | 0, _, _, _, s₁, s₂, _ => by
      ext i; exact Fin.elim0 i
  | k + 1, prev, curr, hprev, s₁, s₂, hsupp => by
      dsimp only [nbBuild] at hsupp
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsupp
      have hstart : ∀ (m : ℕ) (p c : V) (hp : G.Adj p c) (st : Fin m → Fin 2),
          (nbBuild G hdeg m p c hp st).2.1.support.head? = some c := by
        intro m p c hp st
        rw [walk_support_eq_cons_tail]
        rfl
      have hcard : 2 ≤ ((G.neighborFinset curr).erase prev).toList.length := by
        have h1 : 3 ≤ (G.neighborFinset curr).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hdeg curr
        have h2 : (G.neighborFinset curr).card - 1 ≤ ((G.neighborFinset curr).erase prev).card :=
          Finset.pred_card_le_card_erase
        have h3 := Finset.length_toList ((G.neighborFinset curr).erase prev)
        omega
      have hnxt_eq :
          ((G.neighborFinset curr).erase prev).toList.get ⟨(s₁ 0).1, by omega⟩ =
          ((G.neighborFinset curr).erase prev).toList.get ⟨(s₂ 0).1, by omega⟩ := by
        have h1 := congrArg List.head? hsupp.2
        rw [hstart, hstart] at h1
        exact Option.some.inj h1
      have h0 : s₁ 0 = s₂ 0 := by
        have hnod := Finset.nodup_toList ((G.neighborFinset curr).erase prev)
        have hinj := (List.nodup_iff_injective_get.mp hnod) hnxt_eq
        exact Fin.ext (by simpa using congrArg Fin.val hinj)
      have htail : (fun i : Fin k => s₁ i.succ) = (fun i : Fin k => s₂ i.succ) := by
        let f : Fin 2 → List V := fun b =>
          let idx : Fin ((G.neighborFinset curr).erase prev).toList.length := ⟨b.1, by omega⟩
          let nxt := ((G.neighborFinset curr).erase prev).toList.get idx
          have hmem : nxt ∈ (G.neighborFinset curr).erase prev :=
            Finset.mem_toList.mp (List.get_mem _ idx)
          have hadj : G.Adj curr nxt :=
            (G.mem_neighborFinset curr nxt).mp (Finset.mem_of_mem_erase hmem)
          (nbBuild G hdeg k curr nxt hadj (fun i => s₂ i.succ)).2.1.support
        let idx₁ : Fin ((G.neighborFinset curr).erase prev).toList.length := ⟨(s₁ 0).1, by omega⟩
        let nxt₁ := ((G.neighborFinset curr).erase prev).toList.get idx₁
        have hadj₁ : G.Adj curr nxt₁ :=
          (G.mem_neighborFinset curr nxt₁).mp
            (Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.get_mem _ idx₁)))
        have hsupp' :
            (nbBuild G hdeg k curr nxt₁ hadj₁ (fun i => s₁ i.succ)).2.1.support =
            (nbBuild G hdeg k curr nxt₁ hadj₁ (fun i => s₂ i.succ)).2.1.support := by
          have hcongr : f (s₁ 0) = f (s₂ 0) := congrArg f h0
          exact hsupp.2.trans hcongr.symm
        exact nbBuild_support_inj G hdeg k curr nxt₁ hadj₁ _ _ hsupp'
      ext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Fin.val h0
      · intro j
        exact congrArg (fun g => (g j).1) htail

private lemma two_nb_walks_same_end_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v₁ v₂ : V} (w₁ : G.Walk u v₁) (w₂ : G.Walk u v₂)
    (hnb₁ : NoBacktrack w₁) (hnb₂ : NoBacktrack w₂)
    (hv : v₁ = v₂) (hsupp_ne : w₁.support ≠ w₂.support) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ w₁.length + w₂.length := by
  subst hv
  by_cases hp₁ : w₁.IsPath
  · by_cases hp₂ : w₂.IsPath
    · have hne : w₁ ≠ w₂ := fun h => hsupp_ne (congrArg SimpleGraph.Walk.support h)
      exact two_distinct_paths_exists_cycle w₁ w₂ hp₁ hp₂ hne
    · rcases noBacktrack_not_isPath_exists_cycle w₂ hnb₂ hp₂ with ⟨x, c, hc, hlen⟩
      exact ⟨x, c, hc, by omega⟩
  · rcases noBacktrack_not_isPath_exists_cycle w₁ hnb₁ hp₁ with ⟨x, c, hc, hlen⟩
    exact ⟨x, c, hc, by omega⟩

/-- In a nonempty finite graph of minimum degree `≥ 3`, if `|V| < 3 * 2 ^ k`, then there is
a simple cycle of length at most `2 * (k + 1)`. -/
theorem exists_cycle_le_of_min_deg_three {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (k : ℕ)
    (hcard : Fintype.card V < 3 * 2 ^ k) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length ≤ 2 * (k + 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let L0 : List V := (G.neighborFinset v₀).toList
  have hL0 : 3 ≤ L0.length := by
    rw [Finset.length_toList, G.card_neighborFinset_eq_degree]; exact hdeg v₀
  let mkWalk : Fin 3 × (Fin k → Fin 2) →
      Σ v : V, { p : G.Walk v₀ v // p.length = k + 1 ∧ NoBacktrack p } := fun x =>
    let idx0 : Fin L0.length := ⟨x.1.1, by omega⟩
    let v1 : V := L0.get idx0
    have hv1 : G.Adj v₀ v1 :=
      (G.mem_neighborFinset v₀ v1).mp (Finset.mem_toList.mp (List.get_mem L0 idx0))
    let res := nbBuild G hdeg k v₀ v1 hv1 x.2
    ⟨res.1, .cons hv1 res.2.1, by rw [SimpleGraph.Walk.length_cons, res.2.2.1], res.2.2.2⟩
  have hcard_dom : Fintype.card (Fin 3 × (Fin k → Fin 2)) = 3 * 2 ^ k := by
    simp [Fintype.card_prod]
  have hlt : Fintype.card V < Fintype.card (Fin 3 × (Fin k → Fin 2)) := by
    rw [hcard_dom]; exact hcard
  obtain ⟨x₁, x₂, hne_x, hend_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => (mkWalk x).1) hlt
  have hsupp_ne : (mkWalk x₁).2.1.support ≠ (mkWalk x₂).2.1.support := by
    intro hsupp_eq
    dsimp only [mkWalk] at hsupp_eq
    simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsupp_eq
    have hstart : ∀ (m : ℕ) (p c : V) (hp : G.Adj p c) (st : Fin m → Fin 2),
        (nbBuild G hdeg m p c hp st).2.1.support.head? = some c := by
      intro m p c hp st
      rw [walk_support_eq_cons_tail]
      rfl
    have hv1_eq : L0.get ⟨x₁.1.1, by omega⟩ = L0.get ⟨x₂.1.1, by omega⟩ := by
      have h1 := congrArg List.head? hsupp_eq.2
      rw [hstart, hstart] at h1
      exact Option.some.inj h1
    have hx1_eq : x₁.1 = x₂.1 := by
      have hinj := (List.nodup_iff_injective_get.mp (Finset.nodup_toList _)) hv1_eq
      exact Fin.ext (by simpa using congrArg Fin.val hinj)
    have hx2_eq : x₁.2 = x₂.2 := by
      let f : Fin 3 → List V := fun b =>
        let idx0 : Fin L0.length := ⟨b.1, by omega⟩
        let v1 := L0.get idx0
        have hv1 : G.Adj v₀ v1 :=
          (G.mem_neighborFinset v₀ v1).mp (Finset.mem_toList.mp (List.get_mem L0 idx0))
        (nbBuild G hdeg k v₀ v1 hv1 x₂.2).2.1.support
      have hsupp' :
          (nbBuild G hdeg k v₀ (L0.get ⟨x₁.1.1, by omega⟩) _ x₁.2).2.1.support =
          (nbBuild G hdeg k v₀ (L0.get ⟨x₁.1.1, by omega⟩) _ x₂.2).2.1.support :=
        hsupp_eq.2.trans (congrArg f hx1_eq).symm
      exact nbBuild_support_inj G hdeg k v₀ _ _ _ _ hsupp'
    exact hne_x (Prod.ext hx1_eq hx2_eq)
  rcases two_nb_walks_same_end_cycle (mkWalk x₁).2.1 (mkWalk x₂).2.1
    (mkWalk x₁).2.2.2 (mkWalk x₂).2.2.2 hend_eq hsupp_ne with ⟨u, c, hc, hlen⟩
  have h1 := (mkWalk x₁).2.2.1
  have h2 := (mkWalk x₂).2.2.1
  exact ⟨u, c, hc, by omega⟩

/-- Girth lower bound on vertex count: a nonempty finite graph of minimum degree `≥ 3` and
girth strictly greater than `2 * (k + 1)` has at least `3 * 2 ^ k` vertices. -/
theorem card_ge_of_girthGt_min_deg_three {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (k : ℕ)
    (hgirth : girthGt G (2 * (k + 1))) :
    3 * 2 ^ k ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, c, hc, hlen⟩ := exists_cycle_le_of_min_deg_three G hdeg k hlt
  have hgt := hgirth u c hc
  omega

/-- Pruning lemma: if `4 * S.card < ∑ v : S, deg_{G[S]}(v)`, then `S` contains a nonempty
subset `T` where `G[T]` has minimum degree at least `3`. -/
theorem exists_induced_min_deg_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (havg : 4 * S.card < ∑ v : S, (induceFinset G S).degree v) :
    ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ v : T, 3 ≤ (induceFinset G T).degree v := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
      by_cases hmin : ∀ v : S, 3 ≤ (induceFinset G S).degree v
      · have hne : S.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          subst hemp
          simp at havg
        exact ⟨S, Finset.Subset.rfl, hne, hmin⟩
      · push Not at hmin
        rcases hmin with ⟨u, hu_lt⟩
        let S' : Finset V := S.erase u.1
        have hS'_sub : S' ⊆ S := Finset.erase_subset u.1 S
        have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one u.2
        have hsum_deg : ∀ A : Finset V,
            ∑ v : A, (induceFinset G A).degree v =
              ∑ x ∈ A, (G.neighborFinset x ∩ A).card := by
          intro A
          rw [← Finset.sum_coe_sort A (fun x => (G.neighborFinset x ∩ A).card)]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_inter] at hw ⊢
            exact ⟨hw, w.2⟩
          · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
          · intro y hy
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
            exact ⟨⟨y, hy.2⟩, by simp [SimpleGraph.mem_neighborFinset, hy.1], rfl⟩
        have hu_deg_eq : (induceFinset G S).degree u = (G.neighborFinset u.1 ∩ S).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_inter] at hw ⊢
            exact ⟨hw, w.2⟩
          · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
          · intro y hy
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
            exact ⟨⟨y, hy.2⟩, by simp [SimpleGraph.mem_neighborFinset, hy.1], rfl⟩
        have hdiff :
            (∑ x ∈ S, (G.neighborFinset x ∩ S).card) ≤
              (∑ x ∈ S', (G.neighborFinset x ∩ S').card) + 2 * (G.neighborFinset u.1 ∩ S).card := by
          have hsplit : ∑ x ∈ S, (G.neighborFinset x ∩ S).card =
              (G.neighborFinset u.1 ∩ S).card + ∑ x ∈ S', (G.neighborFinset x ∩ S).card := by
            rw [← Finset.add_sum_erase S (fun x => (G.neighborFinset x ∩ S).card) u.2]
          have hper : ∀ x ∈ S', (G.neighborFinset x ∩ S).card =
              (G.neighborFinset x ∩ S').card + if G.Adj x u.1 then 1 else 0 := by
            intro x _
            have hS_eq : G.neighborFinset x ∩ S =
                if G.Adj x u.1 then insert u.1 (G.neighborFinset x ∩ S')
                else G.neighborFinset x ∩ S' := by
              split_ifs with hadj
              · ext y
                simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
                  S', Finset.mem_erase]
                constructor
                · rintro ⟨hxy, hyS⟩
                  by_cases hyu : y = u.1
                  · exact Or.inl hyu
                  · exact Or.inr ⟨hxy, hyu, hyS⟩
                · rintro (rfl | ⟨hxy, _, hyS⟩)
                  · exact ⟨hadj, u.2⟩
                  · exact ⟨hxy, hyS⟩
              · ext y
                simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S', Finset.mem_erase]
                constructor
                · rintro ⟨hxy, hyS⟩
                  refine ⟨hxy, ?_, hyS⟩
                  intro hyu; subst hyu; exact hadj hxy
                · rintro ⟨hxy, _, hyS⟩
                  exact ⟨hxy, hyS⟩
            rw [hS_eq]
            split_ifs with hadj
            · rw [Finset.card_insert_of_notMem]
              simp [S']
            · simp
          rw [hsplit, Finset.sum_congr rfl hper, Finset.sum_add_distrib]
          have hind : ∑ x ∈ S', (if G.Adj x u.1 then 1 else 0) = (G.neighborFinset u.1 ∩ S).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext x
            simp only [Finset.mem_filter, S', Finset.mem_erase, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset, G.adj_comm]
            constructor
            · rintro ⟨⟨_, hxS⟩, hxu⟩; exact ⟨hxu, hxS⟩
            · rintro ⟨hxu, hxS⟩; exact ⟨⟨hxu.ne, hxS⟩, hxu⟩
          rw [hind]
          omega
        rw [hsum_deg S] at havg
        have havg' : 4 * S'.card < ∑ v : S', (induceFinset G S').degree v := by
          rw [hsum_deg S']
          omega
        obtain ⟨T, hTS', hTne, hTdeg⟩ := ih S'.card (by omega) S' havg' rfl
        exact ⟨T, hTS'.trans hS'_sub, hTne, hTdeg⟩

/-- Greedy disjoint even-cycle packing removing at most a `1 / 40` fraction of vertices. -/
theorem sec9_even_cycle_packing_frac {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (L : ℕ) (hL : 1 ≤ L)
    (hshort : ∀ S : Finset V, 40 * (Fintype.card V - S.card) ≤ Fintype.card V →
      ∃ (v : S) (c : (G.induce (S : Set V)).Walk v v), c.IsCycle ∧ c.length ≤ L) :
    ∃ Cs : List (CycleIn G),
      Fintype.card V / (40 * L) ≤ Cs.length ∧
      (∀ C ∈ Cs, Even C.walk.length ∧ 4 ≤ C.walk.length ∧ C.walk.length ≤ L) ∧
      Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) := by
  have hbuild : ∀ k ≤ Fintype.card V / (40 * L),
      ∃ Cs : List (CycleIn G),
        Cs.length = k ∧
        (∀ C ∈ Cs, C.walk.length ≤ L) ∧
        Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
    | succ k ih =>
        intro hk
        obtain ⟨Cs, hlenCs, hshortCs, hpairCs⟩ := ih (Nat.le_of_succ_le hk)
        let S : Finset V := Finset.univ \ unionVerts Cs
        have hmul_le : (k + 1) * (40 * L) ≤ Fintype.card V :=
          (Nat.le_div_iff_mul_le (by omega)).mp hk
        have hunion_le : (unionVerts Cs).card ≤ k * L := by
          rw [← hlenCs]
          exact card_unionVerts_le Cs hshortCs
        have hScard : S.card = Fintype.card V - (unionVerts Cs).card := by
          simp only [S, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hS_big : 40 * (Fintype.card V - S.card) ≤ Fintype.card V := by
          have h1 : Fintype.card V - S.card ≤ (unionVerts Cs).card := by omega
          have h2 : 40 * (k * L) ≤ Fintype.card V := by
            have : (k + 1) * (40 * L) = 40 * (k * L) + 40 * L := by ring
            omega
          omega
        obtain ⟨v, c, hc, hclen⟩ := hshort S hS_big
        let C : CycleIn G := CycleIn.liftInduce v c hc
        have hClen : C.walk.length ≤ L := by
          rw [CycleIn.liftInduce_length]; exact hclen
        have hCsub : C.verts ⊆ S := CycleIn.liftInduce_verts_subset v c hc
        have hCdisj : ∀ C' ∈ Cs, Disjoint C.verts C'.verts := by
          intro C' hC'
          rw [Finset.disjoint_left]
          intro x hxC hxC'
          exact (Finset.mem_sdiff.mp (hCsub hxC)).2 (mem_unionVerts.mpr ⟨C', hC', hxC'⟩)
        refine ⟨C :: Cs, by simp [hlenCs], ?_, List.Pairwise.cons hCdisj hpairCs⟩
        intro C' hC'
        rcases List.mem_cons.mp hC' with rfl | hmem
        · exact hClen
        · exact hshortCs C' hmem
  obtain ⟨Cs, hlen, hshortCs, hpair⟩ := hbuild (Fintype.card V / (40 * L)) le_rfl
  refine ⟨Cs, le_of_eq hlen.symm, ?_, hpair⟩
  intro C hC
  have heven := even_length_of_isBipartite hbip C.walk
  have h3 := C.isCycle.three_le_length
  have h4 : 4 ≤ C.walk.length := by rcases heven with ⟨t, ht⟩; omega
  exact ⟨heven, h4, hshortCs C hC⟩

/-- Convert a `CycleIn H` into a 2-regular connected subgraph `Cyc ≤ H` on `C.verts`. -/
theorem cycleIn_to_graph {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (C : CycleIn H)
    (heven : Even C.walk.length) (h4 : 4 ≤ C.walk.length) :
    ∃ (Cyc : SimpleGraph V) (_ : DecidableRel Cyc.Adj),
      Cyc ≤ H ∧
      Even C.verts.card ∧ 4 ≤ C.verts.card ∧
      (∀ u v : V, Cyc.Adj u v → u ∈ C.verts ∧ v ∈ C.verts) ∧
      (∀ u ∈ C.verts, Cyc.degree u = 2) ∧
      (∀ u v : V, u ∈ C.verts → v ∈ C.verts → Cyc.Reachable u v) := by
  classical
  let Cyc : SimpleGraph V :=
    { Adj := fun u v => s(u, v) ∈ C.walk.edges
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => H.loopless.irrefl u (C.walk.adj_of_mem_edges h)⟩ }
  have hCyc_le : Cyc ≤ H := fun _ _ h => C.walk.adj_of_mem_edges h
  have hcard_eq : C.verts.card = C.walk.length := by
    unfold CycleIn.verts
    rcases C with ⟨u, w, hw⟩
    cases w with
    | nil => exact False.elim (hw.ne_nil rfl)
    | cons hadj q =>
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons]
        have hu_mem : u ∈ q.support := q.end_mem_support
        have hto : (u :: q.support).toFinset = q.support.toFinset := by
          rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hu_mem)]
        have hnod_q : q.support.Nodup := by
          have := hw.support_nodup
          simpa [SimpleGraph.Walk.support_cons] using this
        rw [hto, List.toFinset_card_of_nodup hnod_q]
        exact q.length_support
  have hverts_adj : ∀ u v : V, Cyc.Adj u v → u ∈ C.verts ∧ v ∈ C.verts := by
    intro u v h
    rcases mem_support_of_mem_edges C.walk h with ⟨hu, hv⟩
    exact ⟨List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hv⟩
  have hdeg2 : ∀ u ∈ C.verts, Cyc.degree u = 2 := by
    intro u hu
    have hu_supp : u ∈ C.walk.support := List.mem_toFinset.mp hu
    let q : H.Walk u u := C.walk.rotate u hu_supp
    have hq : q.IsCycle := C.isCycle.rotate hu_supp
    have hq_edges : ∀ e : Sym2 V, e ∈ q.edges ↔ e ∈ C.walk.edges := by
      intro e
      have hspec : (C.walk.takeUntil u hu_supp).append (C.walk.dropUntil u hu_supp) = C.walk :=
        SimpleGraph.Walk.take_spec C.walk hu_supp
      have h1 : e ∈ q.edges ↔
          e ∈ (C.walk.dropUntil u hu_supp).edges ∨ e ∈ (C.walk.takeUntil u hu_supp).edges := by
        simp [q, SimpleGraph.Walk.rotate, SimpleGraph.Walk.edges_append]
      have h2 : e ∈ C.walk.edges ↔
          e ∈ (C.walk.takeUntil u hu_supp).edges ∨ e ∈ (C.walk.dropUntil u hu_supp).edges := by
        have hedges : C.walk.edges =
            (C.walk.takeUntil u hu_supp).edges ++ (C.walk.dropUntil u hu_supp).edges := by
          rw [← SimpleGraph.Walk.edges_append, hspec]
        rw [hedges, List.mem_append]
      rw [h1, h2, or_comm]
    have h3 : 3 ≤ q.length := hq.three_le_length
    cases hq_eq : q with
    | nil => exact False.elim (hq.ne_nil hq_eq)
    | @cons _ x₁ _ h₁ r =>
        have hr_ne : ¬ r.Nil := by
          intro hr; cases hr; simp [hq_eq] at h3
        cases hrev_eq : r.reverse with
        | nil =>
            have : r.reverse.Nil := by simp [hrev_eq]
            exact False.elim (hr_ne (by simpa using this))
        | @cons _ x₂ _ h₂ r' =>
            have he1 : s(u, x₁) ∈ q.edges := by simp [hq_eq]
            have he2_r : s(u, x₂) ∈ r.edges := by
              have : s(u, x₂) ∈ r.reverse.edges := by simp [hrev_eq]
              simpa [SimpleGraph.Walk.edges_reverse] using this
            have he2 : s(u, x₂) ∈ q.edges := by
              rw [hq_eq, SimpleGraph.Walk.edges_cons]
              exact List.mem_cons_of_mem _ he2_r
            have hne12 : x₁ ≠ x₂ := by
              intro heq; subst heq
              have hnod := hq.edges_nodup
              rw [hq_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnod
              exact hnod.1 he2_r
            have hnbhd : Cyc.neighborFinset u = {x₁, x₂} := by
              ext z
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hz
                have hz_q : s(u, z) ∈ q.edges := (hq_edges _).mpr hz
                rw [hq_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hz_q
                rcases hz_q with heq | hz_r
                · rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨_, rfl⟩ | ⟨hux, _⟩
                  · exact Or.inl rfl
                  · exact False.elim (h₁.ne hux)
                · have hz_rev : s(u, z) ∈ r.reverse.edges := by
                    simpa [SimpleGraph.Walk.edges_reverse] using hz_r
                  rw [hrev_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hz_rev
                  rcases hz_rev with heq | hz_r'
                  · rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨_, rfl⟩ | ⟨hux, _⟩
                    · exact Or.inr rfl
                    · exact False.elim (h₂.ne hux)
                  · exfalso
                    have hu_r' : u ∈ r'.support := (mem_support_of_mem_edges r' hz_r').1
                    have hnod_tail : r.support.Nodup := by
                      have := hq.support_nodup
                      simpa [hq_eq] using this
                    have hnod_rev : r.reverse.support.Nodup := by
                      rw [SimpleGraph.Walk.support_reverse]
                      exact List.nodup_reverse.mpr hnod_tail
                    rw [hrev_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod_rev
                    exact hnod_rev.1 hu_r'
              · rintro (rfl | rfl)
                · exact (hq_edges _).mp he1
                · exact (hq_edges _).mp he2
            rw [← Cyc.card_neighborFinset_eq_degree, hnbhd, Finset.card_pair hne12]
  have hreach_base : ∀ u ∈ C.verts, Cyc.Reachable C.base u := by
    have hwalk_reach : ∀ {a b : V} (w : H.Walk a b),
        (∀ e ∈ w.edges, e ∈ C.walk.edges) → ∀ x ∈ w.support, Cyc.Reachable a x := by
      intro a b w
      induction w with
      | nil =>
          intro _ x hx
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          subst hx; exact SimpleGraph.Reachable.refl _
      | cons hab q ih =>
          intro hsub x hx
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact SimpleGraph.Reachable.refl _
          · have hadj : Cyc.Adj _ _ := hsub _ List.mem_cons_self
            have hsub' : ∀ e ∈ q.edges, e ∈ C.walk.edges :=
              fun e he => hsub e (List.mem_cons_of_mem _ he)
            exact (SimpleGraph.Adj.reachable hadj).trans (ih hsub' x hx')
    intro u hu
    exact hwalk_reach C.walk (fun _ h => h) u (List.mem_toFinset.mp hu)
  have hreach : ∀ u v : V, u ∈ C.verts → v ∈ C.verts → Cyc.Reachable u v :=
    fun u v hu hv => (hreach_base u hu).symm.trans (hreach_base v hv)
  exact ⟨Cyc, inferInstance, hCyc_le, hcard_eq ▸ heven, hcard_eq ▸ h4,
    hverts_adj, hdeg2, hreach⟩

/-- Equation (4.1) for `r = 1` via `SpectralBridge.eq41_rwPow_le_of_ball_orientation`:
when `H` is bipartite with `girthGt H (2 * ℓ)` and `c_d * D ≤ deg_H x ≤ C_d * D`,
every `ℓ`-step transition probability satisfies
`rwPow H ℓ x y ≤ (C_d / c_d) * (2 * √(C_d * D) / (c_d * D)) ^ ℓ`. -/
theorem rwPow_tree_bound_eq41 {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) (hbip : BipartiteParts H L R)
    {c_d C_d D : ℝ} (hc : 0 < c_d) (hC : c_d ≤ C_d) (hD : 0 < D)
    (hdeg : ∀ x : V, c_d * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ C_d * D)
    (ℓ : ℕ) (hgirth : girthGt H (2 * ℓ)) (x y : V) :
    rwPow H ℓ x y ≤
      (C_d / c_d) * (2 * Real.sqrt (C_d * D) / (c_d * D)) ^ ℓ := by
  classical
  let S : Finset V := ballFinset H x ℓ
  have hS_mem : ∀ z ∈ S, H.Reachable x z ∧ H.dist x z ≤ ℓ := fun z hz => by
    unfold S ballFinset at hz
    simpa using hz
  -- Shortest walk is a path
  have shortest_isPath : ∀ {a b : V} (p : H.Walk a b), p.length = H.dist a b → p.IsPath := by
    intro a b p
    induction p with
    | nil => intro _; exact SimpleGraph.Walk.IsPath.nil
    | @cons u v w huv q ih =>
        intro hlen
        have hq_dist : q.length = H.dist v w := by
          have hle : H.dist v w ≤ q.length := SimpleGraph.dist_le q
          have hge : q.length ≤ H.dist v w := by
            obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
            have h1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons huv q')
            simp only [SimpleGraph.Walk.length_cons] at hlen h1
            omega
          omega
        have hq_path : q.IsPath := ih hq_dist
        refine SimpleGraph.Walk.IsPath.cons hq_path ?_
        intro hu_q
        have hdrop_le : (q.dropUntil u hu_q).length ≤ q.length :=
          SimpleGraph.Walk.length_dropUntil_le_length q hu_q
        have hdist_le : H.dist u w ≤ (q.dropUntil u hu_q).length :=
          SimpleGraph.dist_le (q.dropUntil u hu_q)
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
  -- Bipartite parity of walk length
  have bip_parity : ∀ {a b : V} (p : H.Walk a b), (a ∈ L ↔ b ∈ L) ↔ Even p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v w huv q ih =>
        have hnot : (u ∈ L ↔ w ∈ L) ↔ ¬ (v ∈ L ↔ w ∈ L) := by
          rcases hbip.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
          · have hvL : v ∉ L := hbip.not_mem_left_of_mem_right hvR
            simp [huL, hvL]
          · have huL : u ∉ L := hbip.not_mem_left_of_mem_right huR
            simp [huL, hvL]
        rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, hnot, ih]
  -- Unique parent in S
  have hunique_parent : ∀ u ∈ S, ∀ v₁ v₂ : V,
      v₁ ∈ S → v₂ ∈ S → H.Adj u v₁ → H.Adj u v₂ →
      H.dist x v₁ + 1 = H.dist x u → H.dist x v₂ + 1 = H.dist x u → v₁ = v₂ := by
    intro u hu v₁ v₂ hv₁ hv₂ hadj₁ hadj₂ hd₁ hd₂
    by_contra hne
    obtain ⟨p₁, hp₁_len⟩ := (hS_mem v₁ hv₁).1.exists_walk_length_eq_dist
    obtain ⟨p₂, hp₂_len⟩ := (hS_mem v₂ hv₂).1.exists_walk_length_eq_dist
    let q₁ : H.Walk x u := p₁.concat hadj₁.symm
    let q₂ : H.Walk x u := p₂.concat hadj₂.symm
    have hq₁_len : q₁.length = H.dist x u := by
      simp [q₁, SimpleGraph.Walk.length_concat, hp₁_len, hd₁]
    have hq₂_len : q₂.length = H.dist x u := by
      simp [q₂, SimpleGraph.Walk.length_concat, hp₂_len, hd₂]
    have hq₁_path : q₁.IsPath := shortest_isPath q₁ hq₁_len
    have hq₂_path : q₂.IsPath := shortest_isPath q₂ hq₂_len
    have hq_ne : q₁ ≠ q₂ := by
      intro heq
      have hrev : q₁.reverse = q₂.reverse := congrArg SimpleGraph.Walk.reverse heq
      have h1 : q₁.reverse = SimpleGraph.Walk.cons hadj₁ p₁.reverse := by
        simp [q₁, SimpleGraph.Walk.reverse_concat]
      have h2 : q₂.reverse = SimpleGraph.Walk.cons hadj₂ p₂.reverse := by
        simp [q₂, SimpleGraph.Walk.reverse_concat]
      rw [h1, h2] at hrev
      have hsupp := congrArg SimpleGraph.Walk.support hrev
      simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsupp
      have hhd := congrArg List.head? hsupp.2
      rw [walk_support_eq_cons_tail p₁.reverse, walk_support_eq_cons_tail p₂.reverse] at hhd
      exact hne (Option.some.inj hhd)
    rcases two_distinct_paths_exists_cycle q₁ q₂ hq₁_path hq₂_path hq_ne with ⟨z, c, hc, hclen⟩
    have hu_le : H.dist x u ≤ ℓ := (hS_mem u hu).2
    have hle2l : c.length ≤ 2 * ℓ := by omega
    exact absurd hle2l (not_le.mpr (hgirth z c hc))
  -- Build orientation of outdegree ≤ 1 on S
  have horient : ∃ (dir : V → V → Prop),
      let S0 := ballFinset H x ℓ
      (∀ u ∈ S0, ∀ v ∈ S0, H.Adj u v → dir u v ∨ dir v u) ∧
      ∀ u ∈ S0, (by classical exact (S0.filter (dir u)).card) ≤ 1 := by
    refine ⟨fun u v => H.Adj u v ∧ H.dist x v + 1 = H.dist x u, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨pu, hpu⟩ := (hS_mem u hu).1.exists_walk_length_eq_dist
      obtain ⟨pv, hpv⟩ := (hS_mem v hv).1.exists_walk_length_eq_dist
      have hle1 : H.dist x v ≤ H.dist x u + 1 := by
        have := SimpleGraph.dist_le (pu.concat huv)
        simpa [SimpleGraph.Walk.length_concat, hpu] using this
      have hle2 : H.dist x u ≤ H.dist x v + 1 := by
        have := SimpleGraph.dist_le (pv.concat huv.symm)
        simpa [SimpleGraph.Walk.length_concat, hpv] using this
      have hne : H.dist x u ≠ H.dist x v := by
        intro heq
        have hpu_ev := bip_parity pu
        have hpv_ev := bip_parity pv
        rw [hpu] at hpu_ev
        rw [hpv, ← heq] at hpv_ev
        have hsame : u ∈ L ↔ v ∈ L := by tauto
        rcases hbip.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
        · exact hbip.not_mem_right_of_mem_left (hsame.mp huL) hvR
        · exact hbip.not_mem_left_of_mem_right huR (hsame.mpr hvL)
      by_cases h1 : H.dist x v + 1 = H.dist x u
      · exact Or.inl ⟨huv, h1⟩
      · exact Or.inr ⟨huv.symm, by omega⟩
    · intro u hu
      classical
      rw [Finset.card_le_one]
      intro v₁ hv₁ v₂ hv₂
      simp only [Finset.mem_filter] at hv₁ hv₂
      exact hunique_parent u hu v₁ v₂ hv₁.1 hv₂.1 hv₁.2.1 hv₂.2.1 hv₁.2.2 hv₂.2.2
  have h41 := eq41_rwPow_le_of_ball_orientation H hc hC hD
    (fun v => (hdeg v).1) (fun v => (hdeg v).2) x ℓ 1 horient y
  simpa using h41

/-! ## Section 3: Probabilistic Selection of `V'` (LLL) and Switch Cycles `C` (Bernstein + Chernoff) -/

/-- Step 3a (LLL): select `V' ⊆ V \ U` with `δ / 3 ≤ P(x, V') ≤ 2 * δ` for all `x : V`. -/
theorem exists_switch_pool_V' {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) {d : ℕ} {q δ : ℝ}
    (hq : q ≤ 1 / 8) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdeg : ∀ x : V, (d : ℝ) / 2 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * (d : ℝ))
    (hd_pos : 0 < d)
    (hU_mass : ∀ x : V, rwMass H 1 x U ≤ 2 * q)
    (hlll : Real.exp 1 * (2 * Real.exp (-δ * (d : ℝ) / 32)) * (4 * (d : ℝ) ^ 2 + 1) ≤ 1) :
    ∃ V' : Finset V, Disjoint V' U ∧
      ∀ x : V, δ / 3 ≤ rwMass H 1 x V' ∧ rwMass H 1 x V' ≤ 2 * δ := by
  classical
  let Q : V → FinProbSpace Bool := fun _ => FinProbSpace.bernoulli δ hδ0.le hδ1
  let P : FinProbSpace (V → Bool) := FinProbSpace.pi Q
  let supp : V → Finset V := fun x => H.neighborFinset x \ U
  let X_ind : V → (V → Bool) → ℝ := fun v ω => if ω v then 1 else 0
  let bad : V → Finset (V → Bool) := fun x =>
    Finset.univ.filter (fun ω =>
      (1 / 2 : ℝ) * (δ * ((supp x).card : ℝ)) ≤
        |(∑ v ∈ supp x, X_ind v ω) - δ * ((supp x).card : ℝ)|)
  let Γ : V → Finset V := fun x =>
    ((H.neighborFinset x).biUnion (fun z => H.neighborFinset z)).erase x
  have hind_X : P.MutuallyIndep X_ind :=
    FinProbSpace.pi_mutuallyIndep Q (fun _ b => if b then (1 : ℝ) else 0)
  have hexp_X : ∀ v : V, P.expect (X_ind v) = δ := by
    intro v
    have h1 := FinProbSpace.pi_expect_coord Q v (fun b => if b then (1 : ℝ) else 0)
    have h2 := FinProbSpace.bernoulli_expect_ind hδ0.le hδ1
    simpa [P, Q, X_ind] using h1.trans h2
  have hsupp_bad : ∀ x (ω₁ ω₂ : V → Bool),
      (∀ v ∈ supp x, ω₁ v = ω₂ v) → (ω₁ ∈ bad x ↔ ω₂ ∈ bad x) := by
    intro x ω₁ ω₂ hagree
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_eq : ∑ v ∈ supp x, X_ind v ω₁ = ∑ v ∈ supp x, X_ind v ω₂ :=
      Finset.sum_congr rfl fun v hv => by simp [X_ind, hagree v hv]
    rw [hsum_eq]
  have hΓ_disj : ∀ x y : V, y ∉ insert x (Γ x) → Disjoint (supp x) (supp y) := by
    intro x y hy
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have hxz : H.Adj x z := (H.mem_neighborFinset x z).mp (Finset.mem_sdiff.mp hzx).1
    have hyz : H.Adj y z := (H.mem_neighborFinset y z).mp (Finset.mem_sdiff.mp hzy).1
    have hy_mem : y ∈ insert x (Γ x) := by
      by_cases hxy : y = x
      · exact Finset.mem_insert.mpr (Or.inl hxy)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxy, ?_⟩))
        exact Finset.mem_biUnion.mpr ⟨z, (H.mem_neighborFinset x z).mpr hxz,
          (H.mem_neighborFinset z y).mpr hyz.symm⟩
    exact hy hy_mem
  have hlll_ind := pi_lll_indep Q bad supp Γ hsupp_bad hΓ_disj
  have hΓ_card : ∀ x : V, (Γ x).card ≤ 4 * d ^ 2 := by
    intro x
    have h1 : (Γ x).card ≤ ((H.neighborFinset x).biUnion (fun z => H.neighborFinset z)).card :=
      Finset.card_erase_le
    have h2 : ((H.neighborFinset x).biUnion (fun z => H.neighborFinset z)).card ≤
        ∑ z ∈ H.neighborFinset x, (H.neighborFinset z).card := Finset.card_biUnion_le
    have h3 : ∀ z ∈ H.neighborFinset x, (H.neighborFinset z).card ≤ 2 * d := by
      intro z _
      rw [H.card_neighborFinset_eq_degree]
      exact_mod_cast (hdeg z).2
    have h4 : (H.neighborFinset x).card ≤ 2 * d := by
      rw [H.card_neighborFinset_eq_degree]
      exact_mod_cast (hdeg x).2
    calc (Γ x).card ≤ ∑ z ∈ H.neighborFinset x, (H.neighborFinset z).card := le_trans h1 h2
      _ ≤ ∑ _z ∈ H.neighborFinset x, (2 * d) := Finset.sum_le_sum h3
      _ = (H.neighborFinset x).card * (2 * d) := by simp
      _ ≤ (2 * d) * (2 * d) := Nat.mul_le_mul_right _ h4
      _ = 4 * d ^ 2 := by ring
  have hprob_bad : ∀ x : V, P.prob (bad x) ≤ 2 * Real.exp (-δ * (d : ℝ) / 32) := by
    intro x
    let ι := supp x
    let Y : ι → (V → Bool) → ℝ := fun v ω => X_ind v.1 ω
    have hY_ind : P.MutuallyIndep Y := by
      intro f
      let g : V → ℝ → ℝ := fun v r => if hv : v ∈ supp x then f ⟨v, hv⟩ r else 1
      have hprod : ∀ ω, (∏ i : ι, f i (Y i ω)) = ∏ v : V, g v (X_ind v ω) := by
        intro ω
        rw [← Finset.prod_subset (Finset.subset_univ (supp x))]
        · rw [← Finset.prod_coe_sort (supp x)]
          refine Finset.prod_congr rfl fun v _ => by simp [g, Y]
        · intro v _ hv; simp [g, hv]
      have hprod_exp : (∏ i : ι, P.expect (fun ω => f i (Y i ω))) =
          ∏ v : V, P.expect (fun ω => g v (X_ind v ω)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (supp x))]
        · rw [← Finset.prod_coe_sort (supp x)]
          refine Finset.prod_congr rfl fun v _ => by simp [g, Y]
        · intro v _ hv; simp [g, hv, P.expect_const]
      simp_rw [hprod, hprod_exp]
      exact hind_X g
    have hY0 : ∀ i ω, 0 ≤ Y i ω := fun i ω => by simp only [Y, X_ind]; split_ifs <;> norm_num
    have hY1 : ∀ i ω, Y i ω ≤ 1 := fun i ω => by simp only [Y, X_ind]; split_ifs <;> norm_num
    have hch := chernoff_two_sided P Y hY0 hY1 hY_ind (δ := 1 / 2) (by norm_num) (by norm_num)
    have hμ_eq : ∑ i : ι, P.expect (Y i) = δ * ((supp x).card : ℝ) := by
      have h1 : ∀ i : ι, P.expect (Y i) = δ := fun i => hexp_X i.1
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      rfl
    have hsum_eq : ∀ ω, ∑ i : ι, Y i ω = ∑ v ∈ supp x, X_ind v ω := fun ω =>
      Finset.sum_coe_sort (supp x) (fun v => X_ind v ω)
    have hbad_eq : bad x = Finset.univ.filter (fun ω =>
        (1 / 2 : ℝ) * (∑ i : ι, P.expect (Y i)) ≤ |∑ i : ι, Y i ω - ∑ i : ι, P.expect (Y i)|) := by
      ext ω
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, hμ_eq, hsum_eq]
    rw [hbad_eq]
    have hsupp_lb : (3 / 4 : ℝ) * (H.degree x : ℝ) ≤ ((supp x).card : ℝ) := by
      have hU_card : ((H.neighborFinset x ∩ U).card : ℝ) ≤ 2 * q * (H.degree x : ℝ) := by
        have hm := hU_mass x
        rw [t12_rwMass_one_eq_card_div_deg] at hm
        have hd_pos_x : (0 : ℝ) < (H.degree x : ℝ) := by
          have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          linarith [(hdeg x).1]
        exact (div_le_iff₀ hd_pos_x).mp hm
      have hsplit : ((supp x).card : ℝ) + ((H.neighborFinset x ∩ U).card : ℝ) = (H.degree x : ℝ) := by
        have hnat := Finset.card_sdiff_add_card_inter (H.neighborFinset x) U
        rw [H.card_neighborFinset_eq_degree] at hnat
        exact_mod_cast hnat
      have hd_pos_R : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      nlinarith [(hdeg x).1, hd_pos_R]
    have hμ_lb : (3 / 8 : ℝ) * δ * (d : ℝ) ≤ ∑ i : ι, P.expect (Y i) := by
      rw [hμ_eq]
      nlinarith [(hdeg x).1]
    refine le_trans hch ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  have hlll' : Real.exp 1 * (2 * Real.exp (-δ * (d : ℝ) / 32)) * (((4 * d ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
    push_cast; exact hlll
  obtain ⟨ω, hω_avoid, _⟩ :=
    symmetric_lll_exists P bad Γ (4 * d ^ 2) (2 * Real.exp (-δ * (d : ℝ) / 32))
      hΓ_card hprob_bad hlll' hlll_ind
  let V' : Finset V := Finset.univ.filter (fun v => v ∉ U ∧ ω v = true)
  refine ⟨V', ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvV' hvU
    exact (Finset.mem_filter.mp hvV').2.1 hvU
  · intro x
    have hnot_bad : ω ∉ bad x := (mem_avoid.mp hω_avoid) x (Finset.mem_univ x)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_bad
    have hcard_V' : ((H.neighborFinset x ∩ V').card : ℝ) = ∑ v ∈ supp x, X_ind v ω := by
      have hfilt : (supp x).filter (fun v => ω v = true) = H.neighborFinset x ∩ V' := by
        ext v
        simp only [Finset.mem_filter, supp, Finset.mem_sdiff, Finset.mem_inter, V',
          Finset.mem_univ, true_and]
        tauto
      rw [← hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => by simp [X_ind]
    have hsupp_le : ((supp x).card : ℝ) ≤ (H.degree x : ℝ) := by
      rw [← H.card_neighborFinset_eq_degree]
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hsupp_ge : (3 / 4 : ℝ) * (H.degree x : ℝ) ≤ ((supp x).card : ℝ) := by
      have hU_card : ((H.neighborFinset x ∩ U).card : ℝ) ≤ 2 * q * (H.degree x : ℝ) := by
        have hm := hU_mass x
        rw [t12_rwMass_one_eq_card_div_deg] at hm
        have hd_pos_x : (0 : ℝ) < (H.degree x : ℝ) := by
          have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          linarith [(hdeg x).1]
        exact (div_le_iff₀ hd_pos_x).mp hm
      have hsplit : ((supp x).card : ℝ) + ((H.neighborFinset x ∩ U).card : ℝ) = (H.degree x : ℝ) := by
        have hnat := Finset.card_sdiff_add_card_inter (H.neighborFinset x) U
        rw [H.card_neighborFinset_eq_degree] at hnat
        exact_mod_cast hnat
      have hd_pos_R : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      nlinarith [(hdeg x).1, hd_pos_R]
    have hdx_pos : (0 : ℝ) < (H.degree x : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      linarith [(hdeg x).1]
    have habs := abs_lt.mp hnot_bad
    rw [t12_rwMass_one_eq_card_div_deg, hcard_V']
    constructor
    · rw [le_div_iff₀ hdx_pos]
      nlinarith
    · rw [div_le_iff₀ hdx_pos]
      nlinarith

/-- Step 3b (Bernstein + Chernoff): subsample `s - 1` vertex-disjoint even cycles from a
packing `Cs` inside `V'` so their union `C` satisfies `rwMassLe H ℓ C (2 * K^{-6})`. -/
theorem exists_switch_cycles_C {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hpos : ∀ x : V, 0 < H.degree x)
    (V' : Finset V) (Cs : List (CycleIn H))
    {s K ℓ L : ℕ} {T : ℝ}
    (hCs_sub : ∀ C ∈ Cs, C.verts ⊆ V')
    (hCs_prop : ∀ C ∈ Cs, Even C.walk.length ∧ 4 ≤ C.walk.length ∧ C.walk.length ≤ L)
    (hCs_disj : Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts))
    (hK : 16 ≤ K) (hL_pos : 1 ≤ L)
    (hwalk : ∀ x y : V, rwPow H ℓ x y ≤ (K : ℝ) ^ (-43 : ℤ))
    (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hmean_s : 2 * (s : ℝ) ≤ (Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ))
    (hch_tail : Real.exp (-(Cs.length : ℝ) * (K : ℝ) ^ (-6 : ℤ) / 8) ≤ 1 / 4)
    (hbern_exp : 2 * T ≤ (3 / 8 : ℝ) * (K : ℝ) ^ (37 : ℕ) / (L : ℝ))
    (hexpT : Real.exp (-T) < 1 / 2) :
    ∃ (Cyc : Fin (s - 1) → SimpleGraph V) (_ : ∀ i, DecidableRel (Cyc i).Adj)
      (CVert : Fin (s - 1) → Finset V),
      (∀ i, Cyc i ≤ H) ∧
      (∀ i, CVert i ⊆ V') ∧
      (∀ i j, i ≠ j → Disjoint (CVert i) (CVert j)) ∧
      (∀ i, Even (CVert i).card ∧ 4 ≤ (CVert i).card) ∧
      (∀ i, ∀ u v : V, (Cyc i).Adj u v → u ∈ CVert i ∧ v ∈ CVert i) ∧
      (∀ i, ∀ u ∈ CVert i, (Cyc i).degree u = 2) ∧
      (∀ i, ∀ u v : V, u ∈ CVert i → v ∈ CVert i → (Cyc i).Reachable u v) ∧
      rwMassLe H ℓ (Finset.univ.biUnion CVert) (2 * (K : ℝ) ^ (-6 : ℤ)) := by
  classical
  let N := Cs.length
  let p_c : ℝ := (K : ℝ) ^ (-6 : ℤ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hp0 : 0 < p_c := zpow_pos hK_pos (-6)
  have hp1 : p_c ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    rw [show p_c = ((K : ℝ) ^ (6 : ℕ))⁻¹ by simp [p_c]]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hK1)
  let Q : Fin N → FinProbSpace Bool := fun _ => FinProbSpace.bernoulli p_c hp0.le hp1
  let P : FinProbSpace (Fin N → Bool) := FinProbSpace.pi Q
  let cycAt : Fin N → CycleIn H := fun j => Cs.get j
  have hcyc_disj : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → Disjoint (cycAt j₁).verts (cycAt j₂).verts := by
    intro j₁ j₂ hne
    have hpw := List.pairwise_iff_get.mp hCs_disj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw j₁ j₂ hlt
    · exact (hpw j₂ j₁ hgt).symm
  let indSel : Fin N → (Fin N → Bool) → ℝ := fun j ω => if ω j then 1 else 0
  let E_count : Finset (Fin N → Bool) :=
    Finset.univ.filter (fun ω => ∑ j : Fin N, indSel j ω ≤ (1 - 1 / 2) * ((N : ℝ) * p_c))
  have hind_sel : P.MutuallyIndep indSel :=
    FinProbSpace.pi_mutuallyIndep Q (fun _ b => if b then (1 : ℝ) else 0)
  have hexp_sel : ∀ j : Fin N, P.expect (indSel j) = p_c := fun j => by
    have h1 := FinProbSpace.pi_expect_coord Q j (fun b => if b then (1 : ℝ) else 0)
    have h2 := FinProbSpace.bernoulli_expect_ind hp0.le hp1
    simpa [P, Q, indSel] using h1.trans h2
  have hE_count : P.prob E_count ≤ 1 / 4 := by
    have hch := chernoff_lower P indSel
      (fun j ω => by simp only [indSel]; split_ifs <;> norm_num)
      (fun j ω => by simp only [indSel]; split_ifs <;> norm_num)
      hind_sel (δ := 1 / 2) (by norm_num)
    have hμ : ∑ j : Fin N, P.expect (indSel j) = (N : ℝ) * p_c := by
      simp [hexp_sel]
    rw [hμ] at hch
    refine le_trans hch ?_
    have hexp_eq : -(1 / 2 : ℝ) ^ 2 * ((N : ℝ) * p_c) / 2 = -(N : ℝ) * p_c / 8 := by ring
    rw [hexp_eq]
    exact hch_tail
  let a : V → Fin N → ℝ := fun x j => rwMass H ℓ x (cycAt j).verts
  let E_x : V → Finset (Fin N → Bool) := fun x =>
    Finset.univ.filter (fun ω => 2 * p_c < ∑ j : Fin N, (if ω j then a x j else 0))
  have ha_nn : ∀ x j, 0 ≤ a x j := fun x j => rwMass_nonneg H ℓ x _
  have ha_le : ∀ x j, a x j ≤ (L : ℝ) * (K : ℝ) ^ (-43 : ℤ) := by
    intro x j
    unfold a rwMass
    have hcard_le : ((cycAt j).verts.card : ℝ) ≤ (L : ℝ) := by
      have h1 := (cycAt j).card_verts_le_length
      have h2 := (hCs_prop (cycAt j) (List.get_mem Cs j)).2.2
      exact_mod_cast le_trans h1 h2
    calc ∑ y ∈ (cycAt j).verts, rwPow H ℓ x y
        ≤ ∑ _y ∈ (cycAt j).verts, (K : ℝ) ^ (-43 : ℤ) :=
            Finset.sum_le_sum fun y _ => hwalk x y
      _ = ((cycAt j).verts.card : ℝ) * (K : ℝ) ^ (-43 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (K : ℝ) ^ (-43 : ℤ) :=
            mul_le_mul_of_nonneg_right hcard_le (zpow_nonneg hK_pos.le _)
  have ha_sum_le : ∀ x : V, ∑ j : Fin N, a x j ≤ 1 := by
    intro x
    have hsum_eq : ∑ j : Fin N, a x j = rwMass H ℓ x (Finset.univ.biUnion (fun j => (cycAt j).verts)) := by
      unfold a rwMass
      rw [Finset.sum_biUnion]
      intro j₁ _ j₂ _ hne
      exact hcyc_disj j₁ j₂ hne
    rw [hsum_eq]
    exact rwMass_le_one H hpos ℓ x _
  have hE_x : ∀ x : V, P.prob (E_x x) ≤ Real.exp (-2 * T) := by
    intro x
    let M_b : ℝ := (L : ℝ) * (K : ℝ) ^ (-43 : ℤ)
    have hM_pos : 0 < M_b := mul_pos (Nat.cast_pos.mpr hL_pos) (zpow_pos hK_pos (-43))
    let V_b : ℝ := p_c * M_b
    let X : Fin N → (Fin N → Bool) → ℝ := fun j ω => (if ω j then a x j else 0) - p_c * a x j
    have hX_ind : P.MutuallyIndep X := fun f =>
      hind_sel (fun j r => f j (r * a x j - p_c * a x j)) |> fun h => by
        have hrew : ∀ j ω, X j ω = indSel j ω * a x j - p_c * a x j := fun j ω => by
          simp only [X, indSel]; split_ifs <;> ring
        simpa [hrew] using h
    have hX_mean : ∀ j, P.expect (X j) = 0 := fun j => by
      have hrew : X j = fun ω => a x j * indSel j ω - p_c * a x j := by
        ext ω; simp only [X, indSel]; split_ifs <;> ring
      rw [hrew, P.expect_sub, P.expect_smul, P.expect_const, hexp_sel j]
      ring
    have hX_bound : ∀ j ω, |X j ω| ≤ M_b := fun j ω => by
      have ha1 := ha_nn x j
      have ha2 := ha_le x j
      simp only [X]
      split_ifs
      · rw [abs_le]; constructor <;> nlinarith
      · rw [abs_le]; constructor <;> nlinarith
    have hX_var : ∑ j : Fin N, P.expect (fun ω => (X j ω) ^ 2) ≤ V_b := by
      have hterm : ∀ j, P.expect (fun ω => (X j ω) ^ 2) ≤ p_c * M_b * a x j := by
        intro j
        have hsq : ∀ ω, (X j ω) ^ 2 = (a x j) ^ 2 * ((1 - 2 * p_c) * indSel j ω + p_c ^ 2) := by
          intro ω; simp only [X, indSel]; split_ifs <;> ring
        simp_rw [hsq]
        rw [P.expect_smul, P.expect_add, P.expect_smul, P.expect_const, hexp_sel j]
        have hsimp : (a x j) ^ 2 * ((1 - 2 * p_c) * p_c + p_c ^ 2) = p_c * (1 - p_c) * (a x j) ^ 2 := by
          ring
        rw [hsimp]
        have ha1 := ha_nn x j
        have ha2 := ha_le x j
        have h1 : p_c * (1 - p_c) * (a x j) ^ 2 ≤ p_c * (a x j) ^ 2 := by nlinarith [sq_nonneg (a x j)]
        have h2 : p_c * (a x j) ^ 2 ≤ p_c * (M_b * a x j) := by
          refine mul_le_mul_of_nonneg_left ?_ hp0.le
          nlinarith
        linarith
      calc ∑ j : Fin N, P.expect (fun ω => (X j ω) ^ 2)
          ≤ ∑ j : Fin N, p_c * M_b * a x j := Finset.sum_le_sum fun j _ => hterm j
        _ = p_c * M_b * ∑ j : Fin N, a x j := (Finset.mul_sum _ _ _).symm
        _ ≤ p_c * M_b * 1 := mul_le_mul_of_nonneg_left (ha_sum_le x) (mul_nonneg hp0.le hM_pos.le)
        _ = V_b := by ring
    have hsub : E_x x ⊆ Finset.univ.filter (fun ω => p_c ≤ ∑ j : Fin N, X j ω) := by
      intro ω hω
      simp only [E_x, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have hrew : ∑ j : Fin N, X j ω =
          (∑ j : Fin N, (if ω j then a x j else 0)) - p_c * ∑ j : Fin N, a x j := by
        simp only [X, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hrew]
      have hμx : p_c * ∑ j : Fin N, a x j ≤ p_c := by
        nlinarith [ha_sum_le x]
      linarith
    have hbern := bernstein_ineq P X M_b V_b hM_pos hX_bound hX_mean hX_var hX_ind hp0.le
    refine le_trans (P.prob_mono hsub) (le_trans hbern (Real.exp_le_exp.mpr ?_))
    have hfrac : -p_c ^ 2 / (2 * (V_b + M_b * p_c / 3)) =
        -(3 / 8 : ℝ) * (K : ℝ) ^ (37 : ℕ) / (L : ℝ) := by
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hp_ne : p_c ≠ 0 := hp0.ne'
      have hM_ne : M_b ≠ 0 := hM_pos.ne'
      have hpow_rat : p_c / (K : ℝ) ^ (-43 : ℤ) = (K : ℝ) ^ (37 : ℕ) := by
        simp only [p_c]
        rw [← zpow_sub₀ hK_ne]
        norm_num
      have hden_eq : 2 * (V_b + M_b * p_c / 3) = (8 / 3 : ℝ) * M_b * p_c := by
        simp only [V_b]; ring
      rw [hden_eq]
      calc -p_c ^ 2 / ((8 / 3 : ℝ) * M_b * p_c)
          = -(3 / 8 : ℝ) * (p_c / M_b) := by field_simp [hp_ne, hM_ne]
        _ = -(3 / 8 : ℝ) * (p_c / (K : ℝ) ^ (-43 : ℤ)) / (L : ℝ) := by
              simp only [M_b]; field_simp [hL_ne, zpow_ne_zero (-43) hK_ne]
        _ = -(3 / 8 : ℝ) * (K : ℝ) ^ (37 : ℕ) / (L : ℝ) := by rw [hpow_rat]
    rw [hfrac]
    have hneg : -(3 / 8 : ℝ) * (K : ℝ) ^ (37 : ℕ) / (L : ℝ) =
        -((3 / 8 : ℝ) * (K : ℝ) ^ (37 : ℕ) / (L : ℝ)) := by ring
    linarith
  let E_all : Finset (Fin N → Bool) := E_count ∪ Finset.univ.biUnion E_x
  have hprob_lt : P.prob E_all < 1 := by
    have h1 : P.prob E_all ≤ P.prob E_count + P.prob (Finset.univ.biUnion E_x) :=
      P.prob_union_le _ _
    have h2 : P.prob (Finset.univ.biUnion E_x) ≤ ∑ x : V, P.prob (E_x x) :=
      P.prob_biUnion_le Finset.univ E_x
    have h3 : ∑ x : V, P.prob (E_x x) ≤ (Fintype.card V : ℝ) * Real.exp (-2 * T) := by
      calc ∑ x : V, P.prob (E_x x)
          ≤ ∑ _x : V, Real.exp (-2 * T) := Finset.sum_le_sum fun x _ => hE_x x
        _ = (Fintype.card V : ℝ) * Real.exp (-2 * T) := by simp
    have h4 : (Fintype.card V : ℝ) * Real.exp (-2 * T) ≤ Real.exp (-T) := by
      calc (Fintype.card V : ℝ) * Real.exp (-2 * T)
          ≤ Real.exp T * Real.exp (-2 * T) :=
              mul_le_mul_of_nonneg_right hcardV (Real.exp_pos _).le
        _ = Real.exp (-T) := by rw [← Real.exp_add]; ring_nf
    linarith
  have hgood_pos : 0 < P.prob (Finset.univ \ E_all) := by
    have h := P.prob_sdiff_eq_sub_inter E_all Finset.univ
    rw [Finset.inter_univ, P.prob_univ] at h
    linarith
  obtain ⟨ω, hω_mem, _⟩ := P.exists_pos_of_prob_pos hgood_pos
  have hω_not_count : ω ∉ E_count := fun h =>
    (Finset.mem_sdiff.mp hω_mem).2 (Finset.mem_union_left _ h)
  have hω_not_x : ∀ x : V, ω ∉ E_x x := fun x h =>
    (Finset.mem_sdiff.mp hω_mem).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, h⟩))
  let sel : Finset (Fin N) := Finset.univ.filter (fun j => ω j = true)
  have hsel_card : s - 1 ≤ sel.card := by
    simp only [E_count, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hω_not_count
    have hsum_card : ∑ j : Fin N, indSel j ω = (sel.card : ℝ) := by
      simp only [sel, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [indSel]
    rw [hsum_card] at hω_not_count
    have hgt : (s : ℝ) < (sel.card : ℝ) := by linarith
    have hnat : s < sel.card := by exact_mod_cast hgt
    omega
  let selList : List (Fin N) := sel.toList
  have hselList_len : s - 1 ≤ selList.length := by
    rwa [Finset.length_toList]
  let pick : Fin (s - 1) → Fin N := fun i => selList.get ⟨i.1, by omega⟩
  have hpick_inj : Function.Injective pick := by
    intro i₁ i₂ heq
    have hnod := Finset.nodup_toList sel
    have hinj := (List.nodup_iff_injective_get.mp hnod) heq
    have hval : (⟨i₁.1, by omega⟩ : Fin selList.length).1 =
        (⟨i₂.1, by omega⟩ : Fin selList.length).1 := congrArg Fin.val hinj
    exact Fin.ext hval
  have hpick_sel : ∀ i : Fin (s - 1), pick i ∈ sel :=
    fun i => Finset.mem_toList.mp (List.get_mem selList ⟨i.1, by omega⟩)
  have hgraphs : ∀ i : Fin (s - 1),
      ∃ (Cyc : SimpleGraph V) (_ : DecidableRel Cyc.Adj),
        Cyc ≤ H ∧
        Even (cycAt (pick i)).verts.card ∧ 4 ≤ (cycAt (pick i)).verts.card ∧
        (∀ u v : V, Cyc.Adj u v → u ∈ (cycAt (pick i)).verts ∧ v ∈ (cycAt (pick i)).verts) ∧
        (∀ u ∈ (cycAt (pick i)).verts, Cyc.degree u = 2) ∧
        (∀ u v : V, u ∈ (cycAt (pick i)).verts → v ∈ (cycAt (pick i)).verts → Cyc.Reachable u v) := by
    intro i
    have hmem := hCs_prop (cycAt (pick i)) (List.get_mem Cs (pick i))
    exact cycleIn_to_graph (cycAt (pick i)) hmem.1 hmem.2.1
  choose Cyc hDec hCyc_le hCyc_ev hCyc_4 hCyc_adj hCyc_deg hCyc_reach using hgraphs
  let CVert : Fin (s - 1) → Finset V := fun i => (cycAt (pick i)).verts
  refine ⟨Cyc, hDec, CVert, hCyc_le, ?_, ?_, ?_, hCyc_adj, hCyc_deg, hCyc_reach, ?_⟩
  · intro i
    exact hCs_sub (cycAt (pick i)) (List.get_mem Cs (pick i))
  · intro i j hij
    exact hcyc_disj (pick i) (pick j) (fun h => hij (hpick_inj h))
  · intro i
    exact ⟨hCyc_ev i, hCyc_4 i⟩
  · intro x
    have hx_le : ∑ j : Fin N, (if ω j then a x j else 0) ≤ 2 * p_c := by
      have := hω_not_x x
      simp only [E_x, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact this
    have hbi_eq : rwMass H ℓ x (Finset.univ.biUnion CVert) = ∑ i : Fin (s - 1), a x (pick i) := by
      unfold rwMass a
      rw [Finset.sum_biUnion]
      · rfl
      · intro i _ j _ hij
        exact hcyc_disj (pick i) (pick j) (fun h => hij (hpick_inj h))
    rw [hbi_eq]
    have hsub_sum : ∑ i : Fin (s - 1), a x (pick i) ≤ ∑ j : Fin N, (if ω j then a x j else 0) := by
      have hinj_sum : ∑ i : Fin (s - 1), a x (pick i) =
          ∑ j ∈ Finset.univ.image pick, (if ω j then a x j else 0) := by
        rw [Finset.sum_image (fun i _ j _ h => hpick_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have htrue : ω (pick i) = true := (Finset.mem_filter.mp (hpick_sel i)).2
        simp [htrue]
      rw [hinj_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
      split_ifs
      · exact ha_nn x j
      · exact le_rfl
    exact le_trans hsub_sum hx_le

/-! ## Section 4: Step 3 Cycle Packing Helper and Step 6 Hamiltonicity Assembly -/

/-- Pack `Ω(δ_C |V| / T)` pairwise vertex-disjoint even cycles of length `∈ [4, 2(⌈2T⌉ + 1)]`
inside the switch pool `V'`. -/
theorem step3_pack_cycles_in_V' {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {d : ℕ} {T δ_C : ℝ}
    (hT_100 : 100 ≤ T) (hδC_pos : 0 < δ_C)
    (hd_pack : 1000 / δ_C ≤ (d : ℝ))
    (hcardV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hdeg_H : ∀ x : V, (9 / 10 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ (11 / 10 : ℝ) * (d : ℝ))
    (hdeg_H_half : ∀ x : V, (1 / 2 : ℝ) * (d : ℝ) ≤ (H.degree x : ℝ) ∧
      (H.degree x : ℝ) ≤ 2 * (d : ℝ))
    (hpos_deg : ∀ x : V, 0 < H.degree x)
    (V' : Finset V)
    (hV'_mass : ∀ x : V, δ_C / 3 ≤ rwMass H 1 x V' ∧ rwMass H 1 x V' ≤ 2 * δ_C) :
    let L_cyc : ℕ := 2 * (Nat.ceil (2 * T) + 1)
    ∃ Cs : List (CycleIn H),
      (V'.card / (40 * L_cyc) : ℕ) ≤ Cs.length ∧
      (δ_C / 12 : ℝ) * (Fintype.card V : ℝ) ≤ (V'.card : ℝ) ∧
      (∀ C ∈ Cs, C.verts ⊆ V') ∧
      (∀ C ∈ Cs, Even C.walk.length ∧ 4 ≤ C.walk.length ∧ C.walk.length ≤ L_cyc) ∧
      Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) := by
  classical
  let k_bfs : ℕ := Nat.ceil (2 * T)
  let L_cyc : ℕ := 2 * (k_bfs + 1)
  have hL_ge1 : 1 ≤ L_cyc := by omega
  have hV'_card_lb : (δ_C / 12 : ℝ) * (Fintype.card V : ℝ) ≤ (V'.card : ℝ) := by
    have hdbl : ∑ x : V, ((H.neighborFinset x ∩ V').card : ℝ) = ∑ y ∈ V', (H.degree y : ℝ) := by
      have h1 : ∀ x : V, ((H.neighborFinset x ∩ V').card : ℝ) =
          ∑ y ∈ V', if H.Adj x y then (1 : ℝ) else 0 := fun x => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← H.card_neighborFinset_eq_degree]
      congr 2; ext x; simp [SimpleGraph.mem_neighborFinset, H.adj_comm]
    have hlo : (Fintype.card V : ℝ) * ((1 / 2 : ℝ) * (d : ℝ) * (δ_C / 3)) ≤
        ∑ x : V, ((H.neighborFinset x ∩ V').card : ℝ) := by
      calc (Fintype.card V : ℝ) * ((1 / 2 : ℝ) * (d : ℝ) * (δ_C / 3))
          = ∑ _x : V, ((1 / 2 : ℝ) * (d : ℝ) * (δ_C / 3)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ x : V, ((H.neighborFinset x ∩ V').card : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hm := (hV'_mass x).1
            rw [t12_rwMass_one_eq_card_div_deg, le_div_iff₀ (Nat.cast_pos.mpr (hpos_deg x))] at hm
            nlinarith [(hdeg_H_half x).1]
    have hhi : ∑ y ∈ V', (H.degree y : ℝ) ≤ (V'.card : ℝ) * (2 * (d : ℝ)) := by
      calc ∑ y ∈ V', (H.degree y : ℝ)
          ≤ ∑ _y ∈ V', (2 * (d : ℝ)) := Finset.sum_le_sum fun y _ => (hdeg_H_half y).2
        _ = (V'.card : ℝ) * (2 * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : (0 : ℝ) < 1000 / δ_C := by positivity
      linarith
    have hmul_le : (δ_C / 12 : ℝ) * (Fintype.card V : ℝ) * (2 * (d : ℝ)) ≤ (V'.card : ℝ) * (2 * (d : ℝ)) := by
      linarith
    nlinarith
  have hbip_V' : (induceFinset H V').IsBipartite := by
    refine ⟨⟨fun v => if v.1 ∈ L then 0 else 1, ?_⟩⟩
    intro u v huv
    rcases hbip.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · have huL' : u.1 ∈ L := huL
      have hvR' : v.1 ∈ R := hvR
      simp [huL', hbip.not_mem_left_of_mem_right hvR']
    · have huR' : u.1 ∈ R := huR
      have hvL' : v.1 ∈ L := hvL
      simp [hvL', hbip.not_mem_left_of_mem_right huR']
  have hshort_V' : ∀ S : Finset V', 40 * (Fintype.card V' - S.card) ≤ Fintype.card V' →
      ∃ (v : S) (c : ((induceFinset H V').induce (S : Set V')).Walk v v),
        c.IsCycle ∧ c.length ≤ L_cyc := by
    intro S hS_big
    let G' := induceFinset H V'
    have hdeg_V' : ∀ u : V', (3 / 10 : ℝ) * δ_C * (d : ℝ) ≤ (G'.degree u : ℝ) ∧
        (G'.degree u : ℝ) ≤ 3 * δ_C * (d : ℝ) := by
      intro u
      have hdeg_eq : (G'.degree u : ℝ) = ((H.neighborFinset u.1 ∩ V').card : ℝ) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact_mod_cast Finset.card_bij (fun (y : V') _ => y.1)
          (fun y hy => Finset.mem_inter.mpr ⟨(H.mem_neighborFinset u.1 y.1).mpr
            ((G'.mem_neighborFinset u y).mp hy), y.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_inter.mp hy).2⟩,
            (G'.mem_neighborFinset u ⟨y, (Finset.mem_inter.mp hy).2⟩).mpr
              ((H.mem_neighborFinset u.1 y).mp (Finset.mem_inter.mp hy).1), rfl⟩)
      rw [hdeg_eq]
      have hm := hV'_mass u.1
      rw [t12_rwMass_one_eq_card_div_deg, le_div_iff₀ (Nat.cast_pos.mpr (hpos_deg u.1)),
        div_le_iff₀ (Nat.cast_pos.mpr (hpos_deg u.1))] at hm
      have hdu := hdeg_H u.1
      constructor <;> nlinarith
    have hsum_S : (4 : ℝ) * (S.card : ℝ) < ∑ v : S, ((induceFinset G' S).degree v : ℝ) := by
      have htotal : (3 / 10 : ℝ) * δ_C * (d : ℝ) * (Fintype.card V' : ℝ) ≤ ∑ u : V', (G'.degree u : ℝ) := by
        calc (3 / 10 : ℝ) * δ_C * (d : ℝ) * (Fintype.card V' : ℝ)
            = ∑ _u : V', ((3 / 10 : ℝ) * δ_C * (d : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ ≤ ∑ u : V', (G'.degree u : ℝ) := Finset.sum_le_sum fun u _ => (hdeg_V' u).1
      have hloss_del : (∑ u : V', (G'.degree u : ℝ)) - (∑ v : S, ((induceFinset G' S).degree v : ℝ)) ≤
          2 * ∑ u ∈ Finset.univ \ S, (G'.degree u : ℝ) := by
        have hS_deg : ∑ v : S, ((induceFinset G' S).degree v : ℝ) =
            ∑ u ∈ S, ((G'.neighborFinset u ∩ S).card : ℝ) := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact_mod_cast Finset.card_bij (fun (w : S) _ => w.1)
            (fun w hw => Finset.mem_inter.mpr ⟨(G'.mem_neighborFinset v.1 w.1).mpr
              (((induceFinset G' S).mem_neighborFinset v w).mp hw), w.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_inter.mp hy).2⟩,
              ((induceFinset G' S).mem_neighborFinset v ⟨y, (Finset.mem_inter.mp hy).2⟩).mpr
                ((G'.mem_neighborFinset v.1 y).mp (Finset.mem_inter.mp hy).1), rfl⟩)
        rw [hS_deg, ← Finset.sum_sdiff (Finset.subset_univ S)]
        have hS_diff : ∑ u ∈ S, ((G'.degree u : ℝ) - ((G'.neighborFinset u ∩ S).card : ℝ)) =
            ∑ u ∈ S, ((G'.neighborFinset u \ S).card : ℝ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hnat := Finset.card_sdiff_add_card_inter (G'.neighborFinset u) S
          rw [G'.card_neighborFinset_eq_degree] at hnat
          have hR : ((G'.neighborFinset u \ S).card : ℝ) + ((G'.neighborFinset u ∩ S).card : ℝ) =
              (G'.degree u : ℝ) := by exact_mod_cast hnat
          linarith
        have hcross_le : ∑ u ∈ S, ((G'.neighborFinset u \ S).card : ℝ) ≤
            ∑ w ∈ Finset.univ \ S, (G'.degree w : ℝ) := by
          have h1 : ∀ u ∈ S, ((G'.neighborFinset u \ S).card : ℝ) =
              ∑ w ∈ Finset.univ \ S, if G'.Adj u w then (1 : ℝ) else 0 := fun u _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← G'.card_neighborFinset_eq_degree]
          have hsub_w : S.filter (fun u => G'.Adj u w) ⊆ G'.neighborFinset w := fun u hu =>
            (G'.mem_neighborFinset w u).mpr ((G'.adj_comm w u).mpr (Finset.mem_filter.mp hu).2)
          exact_mod_cast Finset.card_le_card hsub_w
        rw [Finset.sum_sub_distrib] at hS_diff
        linarith
      have hdel_ub : ∑ u ∈ Finset.univ \ S, (G'.degree u : ℝ) ≤
          ((Fintype.card V' - S.card : ℕ) : ℝ) * (3 * δ_C * (d : ℝ)) := by
        have hcard_del : (Finset.univ \ S).card = Fintype.card V' - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        calc ∑ u ∈ Finset.univ \ S, (G'.degree u : ℝ)
            ≤ ∑ _u ∈ Finset.univ \ S, (3 * δ_C * (d : ℝ)) := Finset.sum_le_sum fun u _ => (hdeg_V' u).2
          _ = ((Fintype.card V' - S.card : ℕ) : ℝ) * (3 * δ_C * (d : ℝ)) := by
                rw [Finset.sum_const, hcard_del, nsmul_eq_mul]
      have hS_frac : (40 : ℝ) * ((Fintype.card V' - S.card : ℕ) : ℝ) ≤ (Fintype.card V' : ℝ) := by
        exact_mod_cast hS_big
      have hS_le_V' : (S.card : ℝ) ≤ (Fintype.card V' : ℝ) := by exact_mod_cast Finset.card_le_univ S
      have hV'_pos : (0 : ℝ) < (Fintype.card V' : ℝ) := by
        rw [Fintype.card_coe]
        have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hprod : 0 < (δ_C / 12 : ℝ) * (Fintype.card V : ℝ) := mul_pos (by positivity) hVpos
        linarith [hV'_card_lb]
      have hδd : 1000 ≤ δ_C * (d : ℝ) := by
        have := (div_le_iff₀ hδC_pos).mp hd_pack; linarith
      nlinarith
    have hsum_S_nat : 4 * S.card < ∑ v : S, (induceFinset G' S).degree v := by
      exact_mod_cast hsum_S
    obtain ⟨Tset, hTsub, hTne, hTdeg⟩ := exists_induced_min_deg_three G' S hsum_S_nat
    have : Nonempty Tset := hTne.to_subtype
    have hcard_Tset : Fintype.card Tset < 3 * 2 ^ k_bfs := by
      have h1 : (Fintype.card Tset : ℝ) ≤ Real.exp T := by
        have hle : Fintype.card Tset ≤ Fintype.card V := by
          rw [Fintype.card_coe]
          calc Tset.card ≤ Fintype.card V' := Finset.card_le_univ Tset
            _ = V'.card := Fintype.card_coe V'
            _ ≤ Fintype.card V := Finset.card_le_univ V'
        exact le_trans (by exact_mod_cast hle) hcardV
      have h2 : Real.exp T < (3 * 2 ^ k_bfs : ℝ) := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
        have hk_ge : 2 * T ≤ (k_bfs : ℝ) := Nat.le_ceil _
        have hpow_ge : Real.exp T < (2 : ℝ) ^ k_bfs := by
          have hlog_lt : T < Real.log ((2 : ℝ) ^ k_bfs) := by
            rw [Real.log_pow]; nlinarith
          have h1' := Real.exp_lt_exp.mpr hlog_lt
          rwa [Real.exp_log (pow_pos (by norm_num) _)] at h1'
        linarith [Real.exp_pos T]
      exact_mod_cast lt_of_le_of_lt h1 h2
    obtain ⟨u, c, hc, hclen⟩ := exists_cycle_le_of_min_deg_three (induceFinset G' Tset) hTdeg k_bfs hcard_Tset
    let emb : induceFinset G' Tset ↪g induceFinset G' S :=
      { toFun := fun x => ⟨x.1, hTsub x.2⟩
        inj' := fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → V') h)
        map_rel_iff' := Iff.rfl }
    exact ⟨emb u, c.map emb.toHom, hc.map emb.injective, by rw [SimpleGraph.Walk.length_map]; exact hclen⟩
  obtain ⟨Cs_V', hCs_len, hCs_prop_V', hCs_disj_V'⟩ :=
    sec9_even_cycle_packing_frac (induceFinset H V') hbip_V' L_cyc hL_ge1 hshort_V'
  let liftC : CycleIn (induceFinset H V') → CycleIn H := fun C =>
    CycleIn.liftInduce C.base C.walk C.isCycle
  let Cs : List (CycleIn H) := Cs_V'.map liftC
  have hCs_len_eq : Cs.length = Cs_V'.length := List.length_map _
  have hCs_sub : ∀ C ∈ Cs, C.verts ⊆ V' := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨C₀, _, rfl⟩
    exact CycleIn.liftInduce_verts_subset C₀.base C₀.walk C₀.isCycle
  have hCs_prop : ∀ C ∈ Cs, Even C.walk.length ∧ 4 ≤ C.walk.length ∧ C.walk.length ≤ L_cyc := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
    simpa [liftC, CycleIn.liftInduce_length] using hCs_prop_V' C₀ hC₀
  have hCs_disj : Cs.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) := by
    rw [List.pairwise_map]
    refine hCs_disj_V'.imp fun {C₁ C₂} hdisj => ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hmem : ∀ (C₀ : CycleIn (induceFinset H V')), x ∈ (liftC C₀).verts →
        ∃ y ∈ C₀.verts, y.1 = x := by
      intro C₀ hx
      change x ∈ (C₀.walk.map (SimpleGraph.Embedding.induce (V' : Set V)).toHom).support.toFinset at hx
      rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, List.mem_toFinset.mpr hy, rfl⟩
    rcases hmem C₁ hx1 with ⟨y₁, hy₁, rfl⟩
    rcases hmem C₂ hx2 with ⟨y₂, hy₂, hyeq⟩
    have : y₁ = y₂ := Subtype.ext hyeq.symm
    exact Finset.disjoint_left.mp hdisj hy₁ (this ▸ hy₂)
  refine ⟨Cs, ?_, hV'_card_lb, hCs_sub, hCs_prop, hCs_disj⟩
  rw [hCs_len_eq, ← Fintype.card_coe]; exact hCs_len

/-- Step 6: Combine `Q`, `F_out`, and `h72`'s switch matching `Sw` into a connected spanning
2-regular subgraph of `H`, yielding `IsHamiltonian H`. -/
theorem step6_assemble_hamiltonian
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {s : ℕ} (U P₀ Z : Finset V)
    (Cyc : Fin (s - 1) → SimpleGraph V) [∀ i, DecidableRel (Cyc i).Adj]
    (CVert : Fin (s - 1) → Finset V)
    (hCyc_le : ∀ i, Cyc i ≤ H)
    (hP₀_sub_U : P₀ ⊆ U)
    (hUC_disj : Disjoint U (Finset.univ.biUnion CVert))
    (hZ_disj_UC : Disjoint Z (U ∪ Finset.univ.biUnion CVert))
    (Pair Q F_out : SimpleGraph V) [DecidableRel Pair.Adj]
    [DecidableRel Q.Adj] [DecidableRel F_out.Adj]
    (hQ_le : Q ≤ H)
    (hQ_adj_in : ∀ u v : V, Q.Adj u v → u ∈ (P₀ ∪ Finset.univ.biUnion CVert) ∪ Z ∧
      v ∈ (P₀ ∪ Finset.univ.biUnion CVert) ∪ Z)
    (hQ_no_AA : ∀ u v : V, Q.Adj u v →
      ¬ (u ∈ P₀ ∪ Finset.univ.biUnion CVert ∧ v ∈ P₀ ∪ Finset.univ.biUnion CVert))
    (hQ_degA : ∀ u ∈ P₀ ∪ Finset.univ.biUnion CVert, Q.degree u = 1)
    (hQ_degZ : ∀ u ∈ Z, Q.degree u = 2)
    (hQ_deg0 : ∀ u ∉ (P₀ ∪ Finset.univ.biUnion CVert) ∪ Z, Q.degree u = 0)
    (hQ_reach : ∀ u v : V, Pair.Adj u v → Q.Reachable u v)
    (hQ_acyc : Q.IsAcyclic)
    (hFout_le : F_out ≤ H)
    (hFout_in : ∀ u v : V, F_out.Adj u v →
      u ∈ U ∪ (Finset.univ \ (U ∪ (Finset.univ.biUnion CVert ∪ Z))) ∧
      v ∈ U ∪ (Finset.univ \ (U ∪ (Finset.univ.biUnion CVert ∪ Z))))
    (hFout_degP0 : ∀ u ∈ P₀, F_out.degree u = 1)
    (hFout_degRest : ∀ u ∈ (U ∪ (Finset.univ \ (U ∪ (Finset.univ.biUnion CVert ∪ Z)))) \ P₀,
      F_out.degree u = 2)
    (hFout_deg0 : ∀ u ∉ U ∪ (Finset.univ \ (U ∪ (Finset.univ.biUnion CVert ∪ Z))),
      F_out.degree u = 0)
    (hFout_acyc : F_out.IsAcyclic)
    (h72_cont :
      let C : Finset V := Finset.univ.biUnion CVert
      ∀ (Q' : SimpleGraph V) [DecidableRel Q'.Adj] (Z' : Finset V),
        Disjoint Z' (P₀ ∪ C) →
        (∀ u v : V, Q'.Adj u v → u ∈ (P₀ ∪ C) ∪ Z' ∧ v ∈ (P₀ ∪ C) ∪ Z') →
        (∀ u v : V, Q'.Adj u v → ¬ (u ∈ P₀ ∪ C ∧ v ∈ P₀ ∪ C)) →
        (∀ u ∈ P₀ ∪ C, Q'.degree u = 1) →
        (∀ u ∈ Z', Q'.degree u = 2) →
        (∀ u ∉ (P₀ ∪ C) ∪ Z', Q'.degree u = 0) →
        (∀ u v : V, Pair.Adj u v → Q'.Reachable u v) →
        Q'.IsAcyclic →
        ∀ (F' : SimpleGraph V) [DecidableRel F'.Adj] (U_out : Finset V),
          P₀ ⊆ U_out →
          Disjoint U_out (C ∪ Z') →
          (∀ u v : V, F'.Adj u v → u ∈ U_out ∧ v ∈ U_out) →
          (∀ u ∈ P₀, F'.degree u = 1) →
          (∀ u ∈ U_out \ P₀, F'.degree u = 2) →
          (∀ u ∉ U_out, F'.degree u = 0) →
          F'.IsAcyclic →
          ∃ (Sw : SimpleGraph V) (_ : DecidableRel Sw.Adj),
            (∀ u v : V, Sw.Adj u v → ∃ i, (Cyc i).Adj u v) ∧
            (∀ u ∈ C, Sw.degree u = 1) ∧
            (∀ u ∉ C, Sw.degree u = 0) ∧
            let Full := Q' ⊔ F' ⊔ Sw
            let V_all : Finset V := U_out ∪ C ∪ Z'
            (∀ u v : V, Full.Adj u v → u ∈ V_all ∧ v ∈ V_all) ∧
            (∀ u ∈ V_all, Full.degree u = 2) ∧
            (∀ u v : V, u ∈ V_all → v ∈ V_all → Full.Reachable u v)) :
    IsHamiltonian H := by
  classical
  let C : Finset V := Finset.univ.biUnion CVert
  let B : Finset V := C ∪ Z
  let W : Finset V := Finset.univ \ (U ∪ B)
  have hUB_disj : Disjoint U B :=
    Finset.disjoint_union_right.mpr ⟨hUC_disj, (Disjoint.mono_right Finset.subset_union_left hZ_disj_UC).symm⟩
  have hZ_disj_P0C : Disjoint Z (P₀ ∪ C) :=
    Disjoint.mono_right (Finset.union_subset_union_left hP₀_sub_U) hZ_disj_UC
  have hUW_disj_CZ : Disjoint (U ∪ W) (C ∪ Z) := by
    refine Finset.disjoint_union_left.mpr ⟨hUB_disj, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxW hxB
    exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right U hxB)
  obtain ⟨Sw, _, hSw_cyc, _, _, _, hFull_deg2, hFull_reach⟩ :=
    h72_cont Q Z hZ_disj_P0C hQ_adj_in hQ_no_AA hQ_degA hQ_degZ hQ_deg0 hQ_reach hQ_acyc
      F_out (U ∪ W) (hP₀_sub_U.trans Finset.subset_union_left) hUW_disj_CZ
      hFout_in hFout_degP0 hFout_degRest hFout_deg0 hFout_acyc
  let Full : SimpleGraph V := Q ⊔ F_out ⊔ Sw
  have hVall_eq : (U ∪ W) ∪ C ∪ Z = Finset.univ := by
    ext x
    simp only [W, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  have hFull_le_H : Full ≤ H := by
    refine sup_le (sup_le hQ_le hFout_le) ?_
    intro u v huv
    rcases hSw_cyc u v huv with ⟨i, hi⟩
    exact hCyc_le i hi
  have hFull_reg2 : ∀ u : V, Full.degree u = 2 := fun u =>
    hFull_deg2 u (hVall_eq.symm ▸ Finset.mem_univ u)
  have hFull_conn : Full.Connected :=
    SimpleGraph.Connected.mk fun u v =>
      hFull_reach u v (hVall_eq.symm ▸ Finset.mem_univ u) (hVall_eq.symm ▸ Finset.mem_univ v)
  have hcard3 : 3 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h2 : 2 = (Full.neighborFinset v₀).card := by
      rw [Full.card_neighborFinset_eq_degree, hFull_reg2 v₀]
    have hnot : v₀ ∉ Full.neighborFinset v₀ := by simp
    have hcard_ins : (insert v₀ (Full.neighborFinset v₀)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot, ← h2]
    calc 3 = (insert v₀ (Full.neighborFinset v₀)).card := hcard_ins.symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  obtain ⟨u, c, hc_cyc, hc_supp⟩ :=
    exists_hamilton_cycle_of_connected_two_regular Full hcard3 hFull_conn hFull_reg2
  refine ⟨u, c.mapLe hFull_le_H, (SimpleGraph.Walk.isCycle_mapLe hFull_le_H).mpr hc_cyc, ?_⟩
  intro x
  simpa [SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE] using hc_supp x

end Conjectures.Erdos.P585
