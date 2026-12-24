import Mathlib

namespace Conjectures.Erdos.P585

open scoped Classical
open Finset SimpleGraph

/-!
# Loop-Erased Walks, Linear Forests, Posa Rotation, and Bridge Exchange

This module formalizes deterministic path, linear forest, and rotation primitives
supporting Sections 7 and 8 of the Erdos Problem 585 proof:

1. **Loop-Erased Walk and Bridge Extraction (Section 7, Lemma 7.1)**:
   - Extracting a simple path `w.toPath` from any walk `w : G.Walk u v` whose internal
     vertices lie in a prescribed subset `J ⊆ V`, preserving endpoints, staying inside
     `J ∪ {u, v}`, preserving edge membership, and non-increasing length.
   - Minimal bridge extraction between disjoint vertex subsets `A, B ⊆ V`.
   - Gluing two vertex-disjoint simple paths via a single edge or a vertex-disjoint
     simple bridge path.
2. **Linear Forests and Component-Endpoint Invariants (Section 8)**:
   - `IsLinearForest F := F.IsAcyclic ∧ ∀ v, F.degree v ≤ 2`.
   - Degree trichotomy (`0, 1, 2`), monotonicity under subgraphs and edge deletion,
     exact degree and edge-count updates for single-edge addition and deletion.
   - Joining two endpoints of distinct components preserves `IsLinearForest` and
     decreases `Nat.card F.ConnectedComponent` by exactly `1`.
3. **Section 8, Lemma 8.1 (Posa / Path-Endpoint Rotation in a Linear Forest)**:
   - Replacing `v_i - v_{i+1}` with `v_k - v_i` (`0 ≤ i < k - 1`) produces a new
     linear forest `F'` with identical reachability / connected components, moves the
     endpoint from `v_k` to `v_{i+1}`, fixes `v_0` and all other components, and
     realizes a rotated simple path `p' : F'.Walk v_0 v_{i+1}` on the exact same
     vertex set (`p'.support.Perm p.support`) of the same length.
4. **Section 8, Lemma 8.2 (Alternating Bridge Exchange / Path Gluing)**:
   - Gluing two disjoint paths `L_j, R_j` (including singleton degree-0 paths) via a
     simple bridge path `B` whose internal vertices are isolated in `F` preserves
     `IsLinearForest`, leaves any protected subgraph `P_0 ≤ F` untouched, decreases
     component count by `B.length`, and merges `L_j`, `B`, `R_j` into a single simple path.
-/

/-! ## Section 1: Loop-Erased Walk and Bridge Extraction (Sec 7, Lemma 7.1) -/

section LoopErasedWalk

variable {V : Type*} (G : SimpleGraph V)

lemma toPath_isPath {u v : V} (w : G.Walk u v) : (w.toPath : G.Walk u v).IsPath :=
  w.toPath.isPath

lemma toPath_length_le {u v : V} (w : G.Walk u v) : (w.toPath : G.Walk u v).length ≤ w.length :=
  w.length_bypass_le_length

lemma toPath_support_subset {u v : V} (w : G.Walk u v) :
    (w.toPath : G.Walk u v).support ⊆ w.support :=
  w.support_bypass_subset_support

lemma toPath_edges_subset {u v : V} (w : G.Walk u v) :
    ∀ e ∈ (w.toPath : G.Walk u v).edges, e ∈ w.edges :=
  fun _ he => w.edges_bypass_subset_edges he

/-- If every internal vertex of a walk `w : G.Walk u v` lies in `J`, then every internal
vertex of its loop erasure `w.toPath` also lies in `J`. -/
theorem toPath_internal_mem {u v : V} {J : Set V} (w : G.Walk u v)
    (hJ : ∀ z ∈ w.support, z ≠ u → z ≠ v → z ∈ J) :
    ∀ z ∈ (w.toPath : G.Walk u v).support, z ≠ u → z ≠ v → z ∈ J :=
  fun z hz hu hv => hJ z (w.support_bypass_subset_support hz) hu hv

/-- If every internal vertex of `w : G.Walk u v` lies in `J`, then every vertex of `w.toPath`
lies in `J ∪ {u, v}`. -/
theorem toPath_support_subset_insert {u v : V} {J : Set V} (w : G.Walk u v)
    (hJ : ∀ z ∈ w.support, z ≠ u → z ≠ v → z ∈ J) :
    ∀ z ∈ (w.toPath : G.Walk u v).support, z ∈ J ∨ z = u ∨ z = v := by
  intro z hz
  by_cases hu : z = u
  · exact Or.inr (Or.inl hu)
  · by_cases hv : z = v
    · exact Or.inr (Or.inr hv)
    · exact Or.inl (toPath_internal_mem G w hJ z hz hu hv)

/-- Loop-erased walk extraction packaging simplicity, length bound, internal-vertex
containment, and edge containment. -/
theorem exists_isPath_internal_subset {u v : V} {J : Set V} (w : G.Walk u v)
    (hJ : ∀ z ∈ w.support, z ≠ u → z ≠ v → z ∈ J) :
    ∃ p : G.Walk u v,
      p.IsPath ∧
      p.length ≤ w.length ∧
      (∀ z ∈ p.support, z ≠ u → z ≠ v → z ∈ J) ∧
      (∀ z ∈ p.support, z ∈ J ∨ z = u ∨ z = v) ∧
      (∀ e ∈ p.edges, e ∈ w.edges) :=
  ⟨w.toPath, w.toPath.isPath, w.length_bypass_le_length,
    toPath_internal_mem G w hJ, toPath_support_subset_insert G w hJ,
    toPath_edges_subset G w⟩

/-- Minimal bridge extraction: given any walk from `A` to `B` with internal vertices in `J`,
extract a simple path from some `u' ∈ A` to some `v' ∈ B` whose internal vertices lie in `J`
and are completely disjoint from `A ∪ B`. -/
theorem exists_minimal_bridge_between {A B J : Set V} {u v : V}
    (huA : u ∈ A) (hvB : v ∈ B) (hdisj : Disjoint A B)
    (w : G.Walk u v) (hJ : ∀ z ∈ w.support, z ≠ u → z ≠ v → z ∈ J) :
    ∃ (u' v' : V) (p : G.Walk u' v'),
      u' ∈ A ∧ v' ∈ B ∧ p.IsPath ∧ 1 ≤ p.length ∧ p.length ≤ w.length ∧
      (∀ z ∈ p.support, z ≠ u' → z ≠ v' → z ∈ J ∧ z ∉ A ∧ z ∉ B) ∧
      (∀ e ∈ p.edges, e ∈ w.edges) := by
  have haux :
      ∀ (n : ℕ) (a b : V) (p : G.Walk a b),
        p.length = n → a ∈ A → b ∈ B → p.IsPath →
        (∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ J) →
        ∃ (u' v' : V) (q : G.Walk u' v'),
          u' ∈ A ∧ v' ∈ B ∧ q.IsPath ∧ 1 ≤ q.length ∧ q.length ≤ p.length ∧
          (∀ z ∈ q.support, z ≠ u' → z ≠ v' → z ∈ J ∧ z ∉ A ∧ z ∉ B) ∧
          (∀ e ∈ q.edges, e ∈ p.edges) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b p hpn ha hb hp hpJ
      have hab : a ≠ b := fun h => Set.disjoint_left.mp hdisj ha (h ▸ hb)
      have hp1 : 1 ≤ p.length := by
        cases p with
        | nil => exact absurd rfl hab
        | cons _ _ => simp
      by_cases hA : ∃ z ∈ p.support, z ≠ a ∧ z ≠ b ∧ z ∈ A
      · obtain ⟨z, hz, hza, hzb, hzA⟩ := hA
        let q : G.Walk z b := p.dropUntil z hz
        have hq_len : q.length < n := by
          have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hz)
          rw [SimpleGraph.Walk.length_append] at hspec
          change (p.takeUntil z hz).length + q.length = p.length at hspec
          have ht_pos : 1 ≤ (p.takeUntil z hz).length := by
            cases htu : p.takeUntil z hz with
            | nil => exact absurd rfl hza
            | cons _ _ => simp
          omega
        have hqJ : ∀ y ∈ q.support, y ≠ z → y ≠ b → y ∈ J := by
          intro y hy hyz hyb
          have hyp : y ∈ p.support := p.support_dropUntil_subset_support hz hy
          have hya : y ≠ a := by
            intro hya
            rw [hya] at hy
            have hnodup := hp.support_nodup
            have hspec := congrArg SimpleGraph.Walk.support (p.take_spec hz)
            rw [SimpleGraph.Walk.support_append] at hspec
            rw [← hspec] at hnodup
            have htail : a ∈ q.support.tail := by
              cases hq_eq : q with
              | nil => exact absurd rfl hzb
              | cons _ q' =>
                rw [hq_eq] at hy
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
                rcases hy with rfl | hy'
                · exact absurd rfl hza
                · simpa [hq_eq] using hy'
            exact (List.nodup_append.mp hnodup).2.2 a (p.takeUntil z hz).start_mem_support a htail rfl
          exact hpJ y hyp hya hyb
        obtain ⟨u', v', q', hu', hv', hq'p, hq'1, hq'le, hq'int, hq'ed⟩ :=
          ih q.length hq_len z b q rfl hzA hb (hp.dropUntil hz) hqJ
        refine ⟨u', v', q', hu', hv', hq'p, hq'1, hq'le.trans (by omega), hq'int, ?_⟩
        intro e he
        exact p.edges_dropUntil_subset_edges hz (hq'ed e he)
      · by_cases hB : ∃ z ∈ p.support, z ≠ a ∧ z ≠ b ∧ z ∈ B
        · obtain ⟨z, hz, hza, hzb, hzB⟩ := hB
          let q : G.Walk a z := p.takeUntil z hz
          have hq_len : q.length < n := by
            have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hz)
            rw [SimpleGraph.Walk.length_append] at hspec
            change q.length + (p.dropUntil z hz).length = p.length at hspec
            have hd_pos : 1 ≤ (p.dropUntil z hz).length := by
              cases hdu : p.dropUntil z hz with
              | nil => exact absurd rfl hzb
              | cons _ _ => simp
            omega
          have hqJ : ∀ y ∈ q.support, y ≠ a → y ≠ z → y ∈ J := by
            intro y hy hya hyz
            have hyp : y ∈ p.support := p.support_takeUntil_subset_support hz hy
            have hyb : y ≠ b := by
              intro hyb
              subst hyb
              exact SimpleGraph.Walk.endpoint_notMem_support_takeUntil hp hz hzb.symm hy
            exact hpJ y hyp hya hyb
          obtain ⟨u', v', q', hu', hv', hq'p, hq'1, hq'le, hq'int, hq'ed⟩ :=
            ih q.length hq_len a z q rfl ha hzB (hp.takeUntil hz) hqJ
          refine ⟨u', v', q', hu', hv', hq'p, hq'1, hq'le.trans (by omega), hq'int, ?_⟩
          intro e he
          exact p.edges_takeUntil_subset_edges hz (hq'ed e he)
        · push Not at hA hB
          refine ⟨a, b, p, ha, hb, hp, hp1, le_rfl, ?_, fun _ h => h⟩
          intro z hz hza hzb
          exact ⟨hpJ z hz hza hzb, hA z hz hza hzb, hB z hz hza hzb⟩
  let p₀ : G.Walk u v := w.toPath
  obtain ⟨u', v', q, hu', hv', hqp, hq1, hqle, hqint, hqed⟩ :=
    haux p₀.length u v p₀ rfl huA hvB w.toPath.isPath (toPath_internal_mem G w hJ)
  refine ⟨u', v', q, hu', hv', hqp, hq1, hqle.trans w.length_bypass_le_length, hqint, ?_⟩
  intro e he
  exact toPath_edges_subset G w e (hqed e he)

/-- Gluing two simple paths `p : G.Walk a b` and `q : G.Walk b c` whose supports meet only
at their shared endpoint `b` produces a simple path `p.append q`. -/
theorem isPath_append_of_inter_eq_singleton {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z, z ∈ p.support → z ∈ q.support → z = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hxq : x ∈ q.support := List.mem_of_mem_tail hy
  have hxb : x = b := hinter x hx hxq
  subst hxb
  have hcons : q.support = x :: q.support.tail := by
    cases q <;> simp
  have hnd := hq.support_nodup
  rw [hcons, List.nodup_cons] at hnd
  exact hnd.1 hy

/-- Gluing two vertex-disjoint simple paths `p₁ : G.Walk a b` and `p₂ : G.Walk c d` via a
single edge `b - c` produces a simple path of length `p₁.length + 1 + p₂.length`. -/
theorem isPath_append_edge {a b c d : V}
    {p₁ : G.Walk a b} {p₂ : G.Walk c d} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ z, z ∈ p₁.support → z ∉ p₂.support) (hbc : G.Adj b c) :
    (p₁.append (SimpleGraph.Walk.cons hbc p₂)).IsPath := by
  have hcons : (SimpleGraph.Walk.cons hbc p₂).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨hp₂, hdisj b p₁.end_mem_support⟩
  refine isPath_append_of_inter_eq_singleton G hp₁ hcons ?_
  intro z hz₁ hz₂
  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz₂
  rcases hz₂ with rfl | hz₂
  · rfl
  · exact absurd hz₂ (hdisj z hz₁)

/-- Combining two vertex-disjoint simple paths `p₁ : G.Walk a b` and `p₂ : G.Walk c d` via
a simple bridge path `bridge : G.Walk b c` whose internal vertices are disjoint from both
paths yields a single simple path `p₁.append (bridge.append p₂)`. -/
theorem isPath_append_bridge {a b c d : V}
    {p₁ : G.Walk a b} {bridge : G.Walk b c} {p₂ : G.Walk c d}
    (hp₁ : p₁.IsPath) (hbr : bridge.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ z, z ∈ p₁.support → z ∉ p₂.support)
    (hbr₁ : ∀ z ∈ bridge.support, z ∈ p₁.support → z = b)
    (hbr₂ : ∀ z ∈ bridge.support, z ∈ p₂.support → z = c) :
    (p₁.append (bridge.append p₂)).IsPath := by
  have hbp₂ : (bridge.append p₂).IsPath :=
    isPath_append_of_inter_eq_singleton G hbr hp₂ (fun z hz₁ hz₂ => hbr₂ z hz₁ hz₂)
  refine isPath_append_of_inter_eq_singleton G hp₁ hbp₂ ?_
  intro z hz₁ hz₂
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz₂
  rcases hz₂ with hzb | hzp₂
  · exact hbr₁ z hzb hz₁
  · exact absurd (List.mem_of_mem_tail hzp₂) (hdisj z hz₁)

lemma support_append_bridge {a b c d : V}
    (p₁ : G.Walk a b) (bridge : G.Walk b c) (p₂ : G.Walk c d) (z : V) :
    z ∈ (p₁.append (bridge.append p₂)).support ↔
      z ∈ p₁.support ∨ z ∈ bridge.support ∨ z ∈ p₂.support := by
  simp only [SimpleGraph.Walk.mem_support_append_iff]

end LoopErasedWalk

/-! ## Section 2: Linear Forests and Component-Endpoint Invariants (Sec 8) -/

/-- A linear forest is an acyclic simple graph of maximum degree at most `2`
(equivalently, a vertex-disjoint union of paths, allowing singleton paths of degree `0`). -/
def IsLinearForest {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] : Prop :=
  F.IsAcyclic ∧ ∀ v : V, F.degree v ≤ 2

section LinearForest

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma linearForest_degree_trichotomy {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : IsLinearForest F) (v : V) :
    F.degree v = 0 ∨ F.degree v = 1 ∨ F.degree v = 2 := by
  have h := hF.2 v
  omega

omit [DecidableEq V] in
lemma isLinearForest_anti {F H : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hle : H ≤ F) (hF : IsLinearForest F) : IsLinearForest H := by
  refine ⟨hF.1.anti hle, fun v => ?_⟩
  have hsub : H.neighborFinset v ⊆ F.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hle hw
  have hdeg : H.degree v ≤ F.degree v := by
    rw [← H.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  exact hdeg.trans (hF.2 v)

omit [DecidableEq V] in
lemma isLinearForest_deleteEdges {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : IsLinearForest F) (s : Set (Sym2 V)) [DecidableRel (F.deleteEdges s).Adj] :
    IsLinearForest (F.deleteEdges s) :=
  isLinearForest_anti (F.deleteEdges_le s) hF

omit [DecidableEq V] in
lemma not_reachable_of_degree_eq_zero {F : SimpleGraph V} [DecidableRel F.Adj]
    {u v : V} (hu0 : F.degree u = 0) (hne : u ≠ v) : ¬ F.Reachable u v := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ hadj _ =>
    have hpos : 0 < F.degree u := by
      rw [← F.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (SimpleGraph.mem_neighborFinset F u w).mpr hadj⟩
    omega

omit [Fintype V] [DecidableEq V] in
lemma sup_edge_adj_iff (F : SimpleGraph V) {u v a b : V} :
    (F ⊔ SimpleGraph.edge u v).Adj a b ↔
      F.Adj a b ∨ ((a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b) := by
  simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]

lemma neighborFinset_sup_edge_left (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} (hne : u ≠ v) [DecidableRel (F ⊔ SimpleGraph.edge u v).Adj] :
    (F ⊔ SimpleGraph.edge u v).neighborFinset u = insert v (F.neighborFinset u) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, sup_edge_adj_iff]
  constructor
  · rintro (h | ⟨(⟨_, rfl⟩ | ⟨rfl, _⟩), _⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact absurd rfl hne
  · rintro (rfl | h)
    · simp [hne]
    · exact Or.inl h

lemma neighborFinset_sup_edge_right (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} (hne : u ≠ v) [DecidableRel (F ⊔ SimpleGraph.edge u v).Adj] :
    (F ⊔ SimpleGraph.edge u v).neighborFinset v = insert u (F.neighborFinset v) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, sup_edge_adj_iff]
  constructor
  · rintro (h | ⟨(⟨rfl, _⟩ | ⟨_, rfl⟩), _⟩)
    · exact Or.inr h
    · exact absurd rfl hne
    · exact Or.inl rfl
  · rintro (rfl | h)
    · simp [hne.symm]
    · exact Or.inl h

omit [DecidableEq V] in
lemma neighborFinset_sup_edge_other (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) [DecidableRel (F ⊔ SimpleGraph.edge u v).Adj] :
    (F ⊔ SimpleGraph.edge u v).neighborFinset w = F.neighborFinset w := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, sup_edge_adj_iff]
  constructor
  · rintro (h | ⟨(⟨rfl, _⟩ | ⟨rfl, _⟩), _⟩)
    · exact h
    · exact absurd rfl hwu
    · exact absurd rfl hwv
  · exact Or.inl

lemma degree_sup_edge_left (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} (hne : u ≠ v) (hnadj : ¬ F.Adj u v)
    [DecidableRel (F ⊔ SimpleGraph.edge u v).Adj] :
    (F ⊔ SimpleGraph.edge u v).degree u = F.degree u + 1 := by
  rw [← (F ⊔ SimpleGraph.edge u v).card_neighborFinset_eq_degree,
    neighborFinset_sup_edge_left F hne, Finset.card_insert_of_notMem,
    F.card_neighborFinset_eq_degree]
  simpa [SimpleGraph.mem_neighborFinset] using hnadj

lemma degree_sup_edge_right (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} (hne : u ≠ v) (hnadj : ¬ F.Adj u v)
    [DecidableRel (F ⊔ SimpleGraph.edge u v).Adj] :
    (F ⊔ SimpleGraph.edge u v).degree v = F.degree v + 1 := by
  rw [← (F ⊔ SimpleGraph.edge u v).card_neighborFinset_eq_degree,
    neighborFinset_sup_edge_right F hne, Finset.card_insert_of_notMem,
    F.card_neighborFinset_eq_degree]
  simpa [SimpleGraph.mem_neighborFinset, F.adj_comm] using hnadj

omit [DecidableEq V] in
lemma degree_sup_edge_other (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v)
    [DecidableRel (F ⊔ SimpleGraph.edge u v).Adj] :
    (F ⊔ SimpleGraph.edge u v).degree w = F.degree w := by
  rw [← (F ⊔ SimpleGraph.edge u v).card_neighborFinset_eq_degree,
    neighborFinset_sup_edge_other F hwu hwv, F.card_neighborFinset_eq_degree]

lemma neighborFinset_deleteEdge_left (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} [DecidableRel (F.deleteEdges {s(u, v)}).Adj] :
    (F.deleteEdges {s(u, v)}).neighborFinset u = (F.neighborFinset u).erase v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Finset.mem_erase, Sym2.eq_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    refine ⟨?_, hadj⟩
    intro hwv
    subst hwv
    simp at hne
  · rintro ⟨hwv, hadj⟩
    refine ⟨hadj, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hwv rfl
    · exact hadj.ne rfl

lemma neighborFinset_deleteEdge_right (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} [DecidableRel (F.deleteEdges {s(u, v)}).Adj] :
    (F.deleteEdges {s(u, v)}).neighborFinset v = (F.neighborFinset v).erase u := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Finset.mem_erase, Sym2.eq_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    refine ⟨?_, hadj⟩
    intro hwu
    subst hwu
    simp at hne
  · rintro ⟨hwu, hadj⟩
    refine ⟨hadj, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨_, rfl⟩)
    · exact hadj.ne rfl
    · exact hwu rfl

omit [DecidableEq V] in
lemma neighborFinset_deleteEdge_other (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v)
    [DecidableRel (F.deleteEdges {s(u, v)}).Adj] :
    (F.deleteEdges {s(u, v)}).neighborFinset w = F.neighborFinset w := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, and_iff_left_iff_imp]
  rintro _ (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · exact hwu rfl
  · exact hwv rfl

lemma degree_deleteEdge_left (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} (hadj : F.Adj u v) [DecidableRel (F.deleteEdges {s(u, v)}).Adj] :
    (F.deleteEdges {s(u, v)}).degree u = F.degree u - 1 := by
  rw [← (F.deleteEdges {s(u, v)}).card_neighborFinset_eq_degree,
    neighborFinset_deleteEdge_left F, Finset.card_erase_of_mem,
    F.card_neighborFinset_eq_degree]
  exact (SimpleGraph.mem_neighborFinset F u v).mpr hadj

lemma degree_deleteEdge_right (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v : V} (hadj : F.Adj u v) [DecidableRel (F.deleteEdges {s(u, v)}).Adj] :
    (F.deleteEdges {s(u, v)}).degree v = F.degree v - 1 := by
  rw [← (F.deleteEdges {s(u, v)}).card_neighborFinset_eq_degree,
    neighborFinset_deleteEdge_right F, Finset.card_erase_of_mem,
    F.card_neighborFinset_eq_degree]
  exact (SimpleGraph.mem_neighborFinset F v u).mpr hadj.symm

omit [DecidableEq V] in
lemma degree_deleteEdge_other (F : SimpleGraph V) [DecidableRel F.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) [DecidableRel (F.deleteEdges {s(u, v)}).Adj] :
    (F.deleteEdges {s(u, v)}).degree w = F.degree w := by
  rw [← (F.deleteEdges {s(u, v)}).card_neighborFinset_eq_degree,
    neighborFinset_deleteEdge_other F hwu hwv, F.card_neighborFinset_eq_degree]

/-- Joining two endpoints (`deg ≤ 1`) of distinct connected components of a linear forest `F`
by an edge produces a new linear forest `F ⊔ edge u v`. -/
theorem isLinearForest_sup_edge_of_not_reachable {F : SimpleGraph V} [DecidableRel F.Adj]
    {u v : V} (hF : IsLinearForest F) (hu : F.degree u ≤ 1) (hv : F.degree v ≤ 1)
    (hnreach : ¬ F.Reachable u v) [DecidableRel (F ⊔ SimpleGraph.edge u v).Adj] :
    IsLinearForest (F ⊔ SimpleGraph.edge u v) := by
  have hne : u ≠ v := fun h => hnreach (h ▸ SimpleGraph.Reachable.refl u)
  have hnadj : ¬ F.Adj u v := fun h => hnreach h.reachable
  refine ⟨hF.1.sup_edge_of_not_reachable hnreach, fun w => ?_⟩
  by_cases hwu : w = u
  · subst hwu
    rw [degree_sup_edge_left F hne hnadj]
    omega
  · by_cases hwv : w = v
    · subst hwv
      rw [degree_sup_edge_right F hne hnadj]
      omega
    · rw [degree_sup_edge_other F hwu hwv]
      exact hF.2 w

/-- Joining two vertices of distinct components of an acyclic graph decreases the number
of connected components by exactly `1`. -/
theorem card_connectedComponent_sup_edge {F : SimpleGraph V}
    {u v : V} (hacyc : F.IsAcyclic) (hnreach : ¬ F.Reachable u v) :
    Nat.card (F ⊔ SimpleGraph.edge u v).ConnectedComponent + 1 =
      Nat.card F.ConnectedComponent := by
  have hne : u ≠ v := fun h => hnreach (h ▸ SimpleGraph.Reachable.refl u)
  have hnadj : ¬ F.Adj u v := fun h => hnreach h.reachable
  have hacyc' : (F ⊔ SimpleGraph.edge u v).IsAcyclic :=
    hacyc.sup_edge_of_not_reachable hnreach
  have h1 := hacyc.ncard_edgeSet_add_card_connectedComponent
  have h2 := hacyc'.ncard_edgeSet_add_card_connectedComponent
  have hedges : (F ⊔ SimpleGraph.edge u v).edgeSet.ncard = F.edgeSet.ncard + 1 := by
    have hfin := F.card_edgeFinset_sup_edge (s := u) (t := v) hnadj hne
    have he1 : F.edgeSet.ncard = F.edgeFinset.card := by
      rw [← F.coe_edgeFinset, Set.ncard_coe_finset]
    have he2 : (F ⊔ SimpleGraph.edge u v).edgeSet.ncard =
        (F ⊔ SimpleGraph.edge u v).edgeFinset.card := by
      rw [← (F ⊔ SimpleGraph.edge u v).coe_edgeFinset, Set.ncard_coe_finset]
    omega
  omega

theorem card_connectedComponent_sup_edge_eq_sub {F : SimpleGraph V}
    {u v : V} (hacyc : F.IsAcyclic) (hnreach : ¬ F.Reachable u v) :
    Nat.card (F ⊔ SimpleGraph.edge u v).ConnectedComponent =
      Nat.card F.ConnectedComponent - 1 := by
  have h := card_connectedComponent_sup_edge hacyc hnreach
  omega

end LinearForest

/-! ## Section 3: Posa / Path-Endpoint Rotation Lemma (Sec 8, Lemma 8.1) -/

section PosaRotation

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma reachable_of_adj_reachable {G H : SimpleGraph V}
    (hstep : ∀ x y, G.Adj x y → H.Reachable x y) {a b : V} (hr : G.Reachable a b) :
    H.Reachable a b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hstep _ _ hadj).trans ih

omit [Fintype V] [DecidableEq V] in
private lemma not_mem_edges_of_not_mem_support {G : SimpleGraph V} {a b x y : V}
    (p : G.Walk a b) (hx : x ∉ p.support) : s(x, y) ∉ p.edges := by
  intro he
  exact hx (SimpleGraph.Walk.fst_mem_support_of_mem_edges p he)

omit [Fintype V] [DecidableEq V] in
private lemma not_mem_edges_of_not_mem_support_right {G : SimpleGraph V} {a b x y : V}
    (p : G.Walk a b) (hy : y ∉ p.support) : s(x, y) ∉ p.edges := by
  rw [Sym2.eq_swap]
  exact not_mem_edges_of_not_mem_support p hy

/-- **Section 8, Lemma 8.1 (Posa / Path-Endpoint Rotation Lemma)**:
Given a linear forest `F`, a simple path `p : F.Walk v₀ v_k` ending at an endpoint `v_k`
(`F.degree v_k ≤ 1`), and an index `i` with `i + 1 < p.length`, let `u := p.getVert i` and
`u' := p.getVert (i + 1)`. Replacing edge `u - u'` with `v_k - u` yields
`F' := (F.deleteEdges {s(u, u')}) ⊔ edge v_k u` which:
1. is a linear forest (`IsLinearForest F'`),
2. has the exact same reachability / connected components (`F'.Reachable = F.Reachable`),
3. moves the endpoint from `v_k` (`F'.degree v_k = 2`) to `u'` (`F'.degree u' = 1`),
4. preserves `F'.degree v₀ = F.degree v₀` and `F'.degree z = F.degree z` for all `z ∉ {u', v_k}`,
5. leaves every other connected component completely untouched, and
6. realizes a rotated simple path `p' : F'.Walk v₀ u'` of length `p.length` on the exact
   same vertex set (`p'.support.Perm p.support`). -/
theorem posa_rotation_linearForest {F : SimpleGraph V} [DecidableRel F.Adj]
    {v₀ v_k : V} (hF : IsLinearForest F) (p : F.Walk v₀ v_k) (hp : p.IsPath)
    (hvk : F.degree v_k ≤ 1) {i : ℕ} (hi : i + 1 < p.length)
    [DecidableRel ((F.deleteEdges {s(p.getVert i, p.getVert (i + 1))}) ⊔
      SimpleGraph.edge v_k (p.getVert i)).Adj] :
    let u := p.getVert i
    let u' := p.getVert (i + 1)
    let F' := (F.deleteEdges {s(u, u')}) ⊔ SimpleGraph.edge v_k u
    IsLinearForest F' ∧
    F'.Reachable = F.Reachable ∧
    Nat.card F'.ConnectedComponent = Nat.card F.ConnectedComponent ∧
    F'.degree u' = 1 ∧
    F'.degree v_k = 2 ∧
    F'.degree v₀ = F.degree v₀ ∧
    (∀ z, z ≠ u' → z ≠ v_k → F'.degree z = F.degree z) ∧
    (∀ a b, ¬ F.Reachable v₀ a → (F'.Adj a b ↔ F.Adj a b)) ∧
    ∃ p' : F'.Walk v₀ u', p'.IsPath ∧ p'.length = p.length ∧ p'.support.Perm p.support := by
  intro u u' F'
  let F_del := F.deleteEdges {s(u, u')}
  have hi_lt : i < p.length := by omega
  have hi2_le : i + 2 ≤ p.length := by omega
  have hadj_uu' : F.Adj u u' := p.adj_getVert_succ hi_lt
  have hadj_u'next : F.Adj u' (p.getVert (i + 2)) := p.adj_getVert_succ hi
  have hvk_eq : p.getVert p.length = v_k := p.getVert_length
  have hinj := hp.getVert_injOn
  have hu_ne_u' : u ≠ u' := hadj_uu'.ne
  have hu_ne_vk : u ≠ v_k := by
    intro heq
    have h1 : p.getVert i = p.getVert p.length := by rw [hvk_eq]; exact heq
    have := hinj (Set.mem_ofPred.mpr (show i ≤ p.length by omega))
      (Set.mem_ofPred.mpr (le_refl p.length)) h1
    omega
  have hu'_ne_vk : u' ≠ v_k := by
    intro heq
    have h1 : p.getVert (i + 1) = p.getVert p.length := by rw [hvk_eq]; exact heq
    have := hinj (Set.mem_ofPred.mpr (show i + 1 ≤ p.length by omega))
      (Set.mem_ofPred.mpr (le_refl p.length)) h1
    omega
  have hu_ne_next : u ≠ p.getVert (i + 2) := by
    intro heq
    have := hinj (Set.mem_ofPred.mpr (show i ≤ p.length by omega))
      (Set.mem_ofPred.mpr hi2_le) heq
    omega
  -- Split `p` into initial `p_left : F.Walk v₀ u` and suffix `p_right : F.Walk u' v_k`
  let p_left : F.Walk v₀ u := p.take i
  let p_right : F.Walk u' v_k := p.drop (i + 1)
  have hp_left_supp : p_left.support = p.support.take (i + 1) := p.support_take i
  have hp_right_supp : p_right.support = p.support.drop (i + 1) := by
    change (p.drop (i + 1)).support = p.support.drop (i + 1)
    rw [p.drop_support_eq_support_drop_min, Nat.min_eq_left hi.le]
  have hsupp_split : p.support = p_left.support ++ p_right.support := by
    rw [hp_left_supp, hp_right_supp, List.take_append_drop]
  have hdisj_lr : ∀ z, z ∈ p_left.support → z ∉ p_right.support := by
    have hnd := hp.support_nodup
    rw [hsupp_split, List.nodup_append] at hnd
    intro z hz₁ hz₂
    exact hnd.2.2 z hz₁ z hz₂ rfl
  have hu'_not_left : u' ∉ p_left.support := by
    intro hmem
    exact hdisj_lr u' hmem p_right.start_mem_support
  have hu_not_right : u ∉ p_right.support := by
    intro hmem
    exact hdisj_lr u p_left.end_mem_support hmem
  -- Both `p_left` and `p_right` avoid the deleted edge `s(u, u')`, so they transfer to `F_del`
  have hleft_edges : ∀ e ∈ p_left.edges, e ∈ F_del.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨p_left.edges_subset_edgeSet he, ?_⟩
    rw [Set.mem_singleton_iff]
    intro heq
    subst heq
    exact not_mem_edges_of_not_mem_support_right p_left hu'_not_left he
  have hright_edges : ∀ e ∈ p_right.edges, e ∈ F_del.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨p_right.edges_subset_edgeSet he, ?_⟩
    rw [Set.mem_singleton_iff]
    intro heq
    subst heq
    exact not_mem_edges_of_not_mem_support p_right hu_not_right he
  let p_left_del : F_del.Walk v₀ u := p_left.transfer F_del hleft_edges
  let p_right_del : F_del.Walk u' v_k := p_right.transfer F_del hright_edges
  -- `s(u, u')` is a bridge in `F`, so `¬ F_del.Reachable u u'`; hence `¬ F_del.Reachable v_k u`
  have hbridge : F.IsBridge s(u, u') :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hF.1 hadj_uu'
  have hnot_uu' : ¬ F_del.Reachable u u' :=
    SimpleGraph.isBridge_iff.mp hbridge
  have hnot_vku : ¬ F_del.Reachable v_k u := by
    intro hr
    exact hnot_uu' (p_right_del.reachable.trans hr).symm
  have hnadj_del_vku : ¬ F_del.Adj v_k u := fun h => hnot_vku h.reachable
  -- Acyclicity of `F'`
  have hF_del_acyc : F_del.IsAcyclic := hF.1.anti (F.deleteEdges_le _)
  have hF'_acyc : F'.IsAcyclic := hF_del_acyc.sup_edge_of_not_reachable hnot_vku
  -- Degree analysis in `F` and `F'`
  have hdeg_u_ge1 : 1 ≤ F.degree u := by
    rw [← F.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u', (SimpleGraph.mem_neighborFinset F u u').mpr hadj_uu'⟩
  have hdeg_u'_eq2 : F.degree u' = 2 := by
    have hge2 : 2 ≤ F.degree u' := by
      rw [← F.card_neighborFinset_eq_degree]
      have hsub : ({u, p.getVert (i + 2)} : Finset V) ⊆ F.neighborFinset u' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact hadj_uu'.symm
        · exact hadj_u'next
      have hcard2 : ({u, p.getVert (i + 2)} : Finset V).card = 2 :=
        Finset.card_pair hu_ne_next
      exact hcard2 ▸ Finset.card_le_card hsub
    have hle2 := hF.2 u'
    omega
  have hdeg_vk_eq1 : F.degree v_k = 1 := by
    have hprev_adj : F.Adj (p.getVert (p.length - 1)) v_k := by
      have hstep := p.adj_getVert_succ (i := p.length - 1) (by omega)
      have hlen_eq : p.length - 1 + 1 = p.length := by omega
      rw [hlen_eq, hvk_eq] at hstep
      exact hstep
    have hge1 : 1 ≤ F.degree v_k := by
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr
        ⟨p.getVert (p.length - 1), (SimpleGraph.mem_neighborFinset F v_k _).mpr hprev_adj.symm⟩
    omega
  have hdeg_F'_u : F'.degree u = F.degree u := by
    have h1 : F'.degree u = F_del.degree u + 1 :=
      degree_sup_edge_right F_del hu_ne_vk.symm hnadj_del_vku
    have h2 : F_del.degree u = F.degree u - 1 := degree_deleteEdge_left F hadj_uu'
    omega
  have hdeg_F'_u' : F'.degree u' = 1 := by
    have h1 : F'.degree u' = F_del.degree u' :=
      degree_sup_edge_other F_del hu'_ne_vk hu_ne_u'.symm
    have h2 : F_del.degree u' = F.degree u' - 1 := degree_deleteEdge_right F hadj_uu'
    omega
  have hdeg_F'_vk : F'.degree v_k = 2 := by
    have h1 : F'.degree v_k = F_del.degree v_k + 1 :=
      degree_sup_edge_left F_del hu_ne_vk.symm hnadj_del_vku
    have h2 : F_del.degree v_k = F.degree v_k :=
      degree_deleteEdge_other F hu_ne_vk.symm hu'_ne_vk.symm
    omega
  have hdeg_F'_other : ∀ z, z ≠ u' → z ≠ v_k → F'.degree z = F.degree z := by
    intro z hzu' hzvk
    by_cases hzu : z = u
    · subst hzu; exact hdeg_F'_u
    · rw [degree_sup_edge_other F_del hzvk hzu, degree_deleteEdge_other F hzu hzu']
  have hF'_lin : IsLinearForest F' := by
    refine ⟨hF'_acyc, fun z => ?_⟩
    by_cases hzu' : z = u'
    · subst hzu'; omega
    · by_cases hzvk : z = v_k
      · subst hzvk; omega
      · rw [hdeg_F'_other z hzu' hzvk]; exact hF.2 z
  have hdeg_F'_v0 : F'.degree v₀ = F.degree v₀ := by
    have hv0_eq : p.getVert 0 = v₀ := p.getVert_zero
    have hv0_ne_u' : v₀ ≠ u' := by
      intro heq
      have h1 : p.getVert 0 = p.getVert (i + 1) := by rw [hv0_eq]; exact heq
      have := hinj (Set.mem_ofPred.mpr (Nat.zero_le p.length))
        (Set.mem_ofPred.mpr (show i + 1 ≤ p.length by omega)) h1
      omega
    have hv0_ne_vk : v₀ ≠ v_k := by
      intro heq
      have h1 : p.getVert 0 = p.getVert p.length := by rw [hv0_eq, hvk_eq]; exact heq
      have := hinj (Set.mem_ofPred.mpr (Nat.zero_le p.length))
        (Set.mem_ofPred.mpr (le_refl p.length)) h1
      omega
    exact hdeg_F'_other v₀ hv0_ne_u' hv0_ne_vk
  -- Exact same reachability relation (`F'.Reachable = F.Reachable`)
  have hreach_eq : F'.Reachable = F.Reachable := by
    ext a b
    constructor
    · refine reachable_of_adj_reachable fun x y hxy => ?_
      rw [sup_edge_adj_iff] at hxy
      rcases hxy with hdel | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · exact (F.deleteEdges_le _ hdel).reachable
      · exact (p.drop i).reachable.symm
      · exact (p.drop i).reachable
    · refine reachable_of_adj_reachable fun x y hxy => ?_
      by_cases hxy_eq : s(x, y) = s(u, u')
      · have hF'_uk : F'.Adj u v_k := by
          rw [sup_edge_adj_iff]
          exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hu_ne_vk⟩
        have hF'_ku' : F'.Reachable v_k u' :=
          p_right_del.reachable.symm.mono le_sup_left
        have hF'_uu' : F'.Reachable u u' := hF'_uk.reachable.trans hF'_ku'
        rw [Sym2.eq_iff] at hxy_eq
        rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hF'_uu'
        · exact hF'_uu'.symm
      · have hdel : F_del.Adj x y := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hxy, hxy_eq⟩
        have hF'xy : F'.Adj x y := Or.inl hdel
        exact hF'xy.reachable
  have hcomp_card : Nat.card F'.ConnectedComponent = Nat.card F.ConnectedComponent := by
    have h1 := hF.1.ncard_edgeSet_add_card_connectedComponent
    have h2 := hF'_acyc.ncard_edgeSet_add_card_connectedComponent
    have hedges_del : F_del.edgeSet.ncard + 1 = F.edgeSet.ncard := by
      have hfin : F_del.edgeFinset = F.edgeFinset.erase s(u, u') := by
        ext e
        simp only [F_del, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
      have heF : F.edgeSet.ncard = F.edgeFinset.card := by
        rw [← F.coe_edgeFinset, Set.ncard_coe_finset]
      have heD : F_del.edgeSet.ncard = F_del.edgeFinset.card := by
        rw [← F_del.coe_edgeFinset, Set.ncard_coe_finset]
      have hmem : s(u, u') ∈ F.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr hadj_uu'
      have hcard := Finset.card_erase_add_one hmem
      rw [heF, heD, hfin]
      exact hcard
    have hedges_add : F'.edgeSet.ncard = F_del.edgeSet.ncard + 1 := by
      have hfin := F_del.card_edgeFinset_sup_edge (s := v_k) (t := u) hnadj_del_vku hu_ne_vk.symm
      change F'.edgeFinset.card = F_del.edgeFinset.card + 1 at hfin
      have heD : F_del.edgeSet.ncard = F_del.edgeFinset.card := by
        rw [← F_del.coe_edgeFinset, Set.ncard_coe_finset]
      have heF' : F'.edgeSet.ncard = F'.edgeFinset.card := by
        rw [← F'.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    omega
  -- Other components completely untouched
  have hother_comp : ∀ a b, ¬ F.Reachable v₀ a → (F'.Adj a b ↔ F.Adj a b) := by
    intro a b hnot
    have hau : a ≠ u := fun h => hnot (h ▸ p_left.reachable)
    have hau' : a ≠ u' := fun h => hnot (h ▸ (p.take (i + 1)).reachable)
    have havk : a ≠ v_k := fun h => hnot (h ▸ p.reachable)
    simp only [F', sup_edge_adj_iff, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨(⟨rfl, _⟩ | ⟨rfl, _⟩), _⟩)
      · exact hadj
      · exact absurd rfl havk
      · exact absurd rfl hau
    · intro hadj
      left
      refine ⟨hadj, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hau rfl
      · exact hau' rfl
  -- Construct the rotated simple path `p' : F'.Walk v₀ u'`
  have hF'_uk : F'.Adj u v_k := by
    rw [sup_edge_adj_iff]
    exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hu_ne_vk⟩
  let p_left' : F'.Walk v₀ u := p_left_del.mapLe le_sup_left
  let p_right'_rev : F'.Walk v_k u' := p_right_del.reverse.mapLe le_sup_left
  let p' : F'.Walk v₀ u' := p_left'.append (SimpleGraph.Walk.cons hF'_uk p_right'_rev)
  have hp_left'_isPath : p_left'.IsPath := (hp.take i |>.transfer hleft_edges).mapLe le_sup_left
  have hp_right'_isPath : p_right'_rev.IsPath :=
    ((hp.drop (i + 1) |>.transfer hright_edges).reverse).mapLe le_sup_left
  have hp_left'_supp : p_left'.support = p_left.support := by
    simp [p_left', p_left_del, SimpleGraph.Walk.support_transfer]
  have hp_right'_supp : p_right'_rev.support = p_right.support.reverse := by
    simp [p_right'_rev, p_right_del, SimpleGraph.Walk.support_reverse,
      SimpleGraph.Walk.support_transfer]
  have hp'_isPath : p'.IsPath := by
    refine isPath_append_edge F' hp_left'_isPath hp_right'_isPath ?_ hF'_uk
    intro z hz₁ hz₂
    rw [hp_left'_supp] at hz₁
    rw [hp_right'_supp, List.mem_reverse] at hz₂
    exact hdisj_lr z hz₁ hz₂
  have hp'_len : p'.length = p.length := by
    simp only [p', p_left', p_right'_rev, p_left_del, p_right_del, p_left, p_right,
      SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_mapLe, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length, Nat.min_eq_left hi_lt.le]
    omega
  have hp'_perm : p'.support.Perm p.support := by
    have hsupp' : p'.support = p_left.support ++ p_right.support.reverse := by
      simp [p', SimpleGraph.Walk.support_append, hp_left'_supp, hp_right'_supp]
    rw [hsupp', hsupp_split]
    exact List.Perm.append_left p_left.support (List.reverse_perm p_right.support)
  exact ⟨hF'_lin, hreach_eq, hcomp_card, hdeg_F'_u', hdeg_F'_vk, hdeg_F'_v0,
    hdeg_F'_other, hother_comp, ⟨p', hp'_isPath, hp'_len, hp'_perm⟩⟩

end PosaRotation

/-! ## Section 4: Alternating Bridge Exchange / Path Gluing (Sec 8, Lemma 8.2) -/

/-- The simple graph spanned by the edges of a walk `p`. -/
def walkGraph {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ p.edges}

section BridgeExchange

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma walkGraph_nil {G : SimpleGraph V} (u : V) :
    walkGraph (SimpleGraph.Walk.nil : G.Walk u u) = ⊥ := by
  ext a b
  simp [walkGraph]

omit [Fintype V] in
lemma walkGraph_cons {G : SimpleGraph V} {u w v : V} (h : G.Adj u w) (q : G.Walk w v) :
    walkGraph (SimpleGraph.Walk.cons h q) = SimpleGraph.edge u w ⊔ walkGraph q := by
  ext a b
  simp only [walkGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_ofPred_eq, SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
  tauto

omit [Fintype V] [DecidableEq V] in
lemma walkGraph_edges_subset {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ e ∈ p.edges, e ∈ (walkGraph p).edgeSet := by
  intro e he
  rw [walkGraph, SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨he, ?_⟩
  exact G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)

omit [Fintype V] [DecidableEq V] in
lemma walkGraph_adj_mem_support {G : SimpleGraph V} {u v a b : V} (p : G.Walk u v)
    (hadj : (walkGraph p).Adj a b) : a ∈ p.support ∧ b ∈ p.support := by
  rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at hadj
  exact ⟨SimpleGraph.Walk.fst_mem_support_of_mem_edges p hadj.1,
    SimpleGraph.Walk.snd_mem_support_of_mem_edges p hadj.1⟩

private lemma reachable_sup_edge_of_isolated {F : SimpleGraph V} [DecidableRel F.Adj]
    {u w v : V} (hw0 : F.degree w = 0) (hwv : w ≠ v)
    (hnreach : ¬ F.Reachable u v) :
    ¬ (F ⊔ SimpleGraph.edge u w).Reachable w v := by
  rintro ⟨p⟩
  have haux :
      ∀ {a b : V} (q : (F ⊔ SimpleGraph.edge u w).Walk a b),
        (a = w ∨ F.Reachable u a) → (b = w ∨ F.Reachable u b) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      rw [sup_edge_adj_iff] at hxy
      rcases hxy with hF | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · rcases hx with rfl | hux
        · have hpos : 0 < F.degree x := by
            rw [← F.card_neighborFinset_eq_degree, Finset.card_pos]
            exact ⟨y, (SimpleGraph.mem_neighborFinset F x y).mpr hF⟩
          omega
        · exact Or.inr (hux.trans hF.reachable)
      · exact Or.inl rfl
      · exact Or.inr (SimpleGraph.Reachable.refl _)
  rcases haux p (Or.inl rfl) with rfl | huv
  · exact hwv rfl
  · exact hnreach huv

/-- **Section 8, Lemma 8.2 (Linear Forest Bridge Gluing)**:
Adding a simple bridge path `B : G.Walk rL lR` (`1 ≤ B.length`) between endpoints `rL, lR`
of distinct components of a linear forest `F` (allowing singleton components `deg = 0`),
whose internal vertices are isolated in `F`, produces a linear forest `F' := F ⊔ walkGraph B`
that:
1. preserves `IsLinearForest F'`,
2. leaves any protected subgraph `P₀ ≤ F` completely intact (`P₀ ≤ F'`),
3. connects `rL` and `lR` (`F'.Reachable rL lR`),
4. reduces the number of connected components by exactly `B.length`, and
5. leaves all edges and degrees outside `B.support` completely unchanged. -/
theorem bridge_glue_linearForest {G F P₀ : SimpleGraph V} [DecidableRel F.Adj]
    {rL lR : V} (hF : IsLinearForest F) (hP₀ : P₀ ≤ F)
    (hrL : F.degree rL ≤ 1) (hlR : F.degree lR ≤ 1) (hdiff : ¬ F.Reachable rL lR)
    (B : G.Walk rL lR) (hB : B.IsPath) (hB_len : 1 ≤ B.length)
    (hB_int : ∀ z ∈ B.support, z ≠ rL → z ≠ lR → F.degree z = 0)
    [DecidableRel (F ⊔ walkGraph B).Adj] :
    let F' := F ⊔ walkGraph B
    IsLinearForest F' ∧
    P₀ ≤ F' ∧
    F'.Reachable rL lR ∧
    Nat.card F'.ConnectedComponent + B.length = Nat.card F.ConnectedComponent ∧
    (∀ a b, a ∉ B.support → b ∉ B.support → (F'.Adj a b ↔ F.Adj a b)) ∧
    (∀ a, a ∉ B.support → F'.degree a = F.degree a) := by
  have hmain :
      ∀ {u v : V} (B : G.Walk u v) (F : SimpleGraph V) [DecidableRel F.Adj]
        [DecidableRel (F ⊔ walkGraph B).Adj],
        IsLinearForest F → F.degree u ≤ 1 → F.degree v ≤ 1 → ¬ F.Reachable u v →
        B.IsPath → 1 ≤ B.length →
        (∀ z ∈ B.support, z ≠ u → z ≠ v → F.degree z = 0) →
        IsLinearForest (F ⊔ walkGraph B) ∧
        (F ⊔ walkGraph B).Reachable u v ∧
        Nat.card (F ⊔ walkGraph B).ConnectedComponent + B.length =
          Nat.card F.ConnectedComponent := by
    intro u v B
    induction B with
    | nil =>
      intro _ _ _ _ _ _ _ _ hlen _
      simp at hlen
    | @cons u w v hadj B' ih =>
      intro F _ _ hF hu hv hdiff hB _ hB_int
      cases B' with
      | nil =>
        have hwg : walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) =
            SimpleGraph.edge u w := by
          rw [walkGraph_cons, walkGraph_nil, sup_bot_eq]
        have hlin : IsLinearForest (F ⊔ walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)) := by
          have h1 := isLinearForest_sup_edge_of_not_reachable hF hu hv hdiff
          convert h1 using 1
          rw [hwg]
        have hreach : (F ⊔ walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).Reachable u w := by
          have hadj' : (F ⊔ walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).Adj u w := by
            rw [hwg, sup_edge_adj_iff]
            exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩
          exact hadj'.reachable
        have hcard :
            Nat.card (F ⊔ walkGraph (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).ConnectedComponent + 1 =
              Nat.card F.ConnectedComponent := by
          rw [hwg]
          exact card_connectedComponent_sup_edge hF.1 hdiff
        exact ⟨hlin, hreach, hcard⟩
      | @cons _ w₂ _ hadj₂ B'' =>
        let B_tail : G.Walk w v := SimpleGraph.Walk.cons hadj₂ B''
        have hB_tail_isPath : B_tail.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj B_tail).mp hB |>.1
        have hu_not_tail : u ∉ B_tail.support := (SimpleGraph.Walk.cons_isPath_iff hadj B_tail).mp hB |>.2
        have hw_ne_u : w ≠ u := hadj.ne.symm
        have hw_ne_v : w ≠ v := by
          intro heq
          subst heq
          have hnd := hB_tail_isPath.support_nodup
          simp only [B_tail, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 B''.end_mem_support
        have hv_ne_u : v ≠ u := fun h => hdiff (h ▸ SimpleGraph.Reachable.refl _)
        have hw_mem : w ∈ (SimpleGraph.Walk.cons hadj B_tail).support := by
          simp [B_tail]
        have hw0 : F.degree w = 0 := hB_int w hw_mem hw_ne_u hw_ne_v
        have hnot_uw : ¬ F.Reachable u w := fun hr =>
          not_reachable_of_degree_eq_zero hw0 hw_ne_u hr.symm
        let F₁ := F ⊔ SimpleGraph.edge u w
        have hF₁_lin : IsLinearForest F₁ :=
          isLinearForest_sup_edge_of_not_reachable hF hu (by omega) hnot_uw
        have hF₁_w : F₁.degree w ≤ 1 := by
          have hnadj : ¬ F.Adj u w := fun h => hnot_uw h.reachable
          rw [degree_sup_edge_right F hadj.ne hnadj]
          omega
        have hF₁_v : F₁.degree v ≤ 1 := by
          rw [degree_sup_edge_other F hv_ne_u hw_ne_v.symm]
          exact hv
        have hF₁_diff : ¬ F₁.Reachable w v :=
          reachable_sup_edge_of_isolated hw0 hw_ne_v hdiff
        have hF₁_int : ∀ z ∈ B_tail.support, z ≠ w → z ≠ v → F₁.degree z = 0 := by
          intro z hz hzw hzv
          have hzu : z ≠ u := fun h => hu_not_tail (h ▸ hz)
          rw [degree_sup_edge_other F hzu hzw]
          exact hB_int z (List.mem_cons_of_mem u hz) hzu hzv
        have hF₁_card : Nat.card F₁.ConnectedComponent + 1 = Nat.card F.ConnectedComponent :=
          card_connectedComponent_sup_edge hF.1 hnot_uw
        have hwg_eq : F ⊔ walkGraph (SimpleGraph.Walk.cons hadj B_tail) = F₁ ⊔ walkGraph B_tail := by
          rw [walkGraph_cons, sup_assoc]
        obtain ⟨hlin', hreach', hcard'⟩ :=
          ih F₁ hF₁_lin hF₁_w hF₁_v hF₁_diff hB_tail_isPath (by simp) hF₁_int
        have hlin_final : IsLinearForest (F ⊔ walkGraph (SimpleGraph.Walk.cons hadj B_tail)) := by
          convert hlin' using 1
        have hreach_final : (F ⊔ walkGraph (SimpleGraph.Walk.cons hadj B_tail)).Reachable u v := by
          rw [hwg_eq]
          have huw_adj : (F₁ ⊔ walkGraph B_tail).Adj u w := by
            left
            rw [sup_edge_adj_iff]
            exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩
          exact huw_adj.reachable.trans hreach'
        have hcard_final :
            Nat.card (F ⊔ walkGraph (SimpleGraph.Walk.cons hadj B_tail)).ConnectedComponent +
              (SimpleGraph.Walk.cons hadj B_tail).length = Nat.card F.ConnectedComponent := by
          rw [hwg_eq, SimpleGraph.Walk.length_cons]
          dsimp only [B_tail] at hcard' ⊢
          omega
        exact ⟨hlin_final, hreach_final, hcard_final⟩
  obtain ⟨hlin, hreach, hcard⟩ := hmain B F hF hrL hlR hdiff hB hB_len hB_int
  refine ⟨hlin, hP₀.trans le_sup_left, hreach, hcard, ?_, ?_⟩
  · intro a b ha _
    simp only [SimpleGraph.sup_adj, or_iff_left_iff_imp]
    intro hwg
    exact absurd (walkGraph_adj_mem_support B hwg).1 ha
  · intro a ha
    rw [← (F ⊔ walkGraph B).card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree]
    congr 1
    ext b
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, or_iff_left_iff_imp]
    intro hwg
    exact absurd (walkGraph_adj_mem_support B hwg).1 ha

/-- **Section 8, Lemma 8.2 (Alternating Bridge Exchange — Merged Simple Path)**:
Given a linear forest `F`, a protected subgraph `P₀ ≤ F`, two paths `pL : F.Walk lL rL`
and `pR : F.Walk lR rR` in distinct components (allowing singleton degree-0 paths where
`pL = .nil` or `pR = .nil`), and a simple bridge path `B : G.Walk rL lR` (`1 ≤ B.length`)
whose internal vertices are isolated in `F`:
adding `walkGraph B` yields a linear forest `F'` preserving `P₀ ≤ F'`, decreasing the
component count by `B.length`, and containing a single simple path `pM : F'.Walk lL rR`
merging `pL`, `B`, and `pR` with `pM.length = pL.length + B.length + pR.length`. -/
theorem alternating_bridge_exchange {G F P₀ : SimpleGraph V} [DecidableRel F.Adj]
    {lL rL lR rR : V} (hF : IsLinearForest F) (hP₀ : P₀ ≤ F)
    (pL : F.Walk lL rL) (hpL : pL.IsPath)
    (pR : F.Walk lR rR) (hpR : pR.IsPath)
    (hrL : F.degree rL ≤ 1) (hlR : F.degree lR ≤ 1) (hdiff : ¬ F.Reachable rL lR)
    (B : G.Walk rL lR) (hB : B.IsPath) (hB_len : 1 ≤ B.length)
    (hB_int : ∀ z ∈ B.support, z ≠ rL → z ≠ lR → F.degree z = 0)
    [DecidableRel (F ⊔ walkGraph B).Adj] :
    let F' := F ⊔ walkGraph B
    IsLinearForest F' ∧
    P₀ ≤ F' ∧
    Nat.card F'.ConnectedComponent + B.length = Nat.card F.ConnectedComponent ∧
    ∃ pM : F'.Walk lL rR,
      pM.IsPath ∧
      pM.length = pL.length + B.length + pR.length ∧
      ∀ z, z ∈ pM.support ↔ z ∈ pL.support ∨ z ∈ B.support ∨ z ∈ pR.support := by
  intro F'
  obtain ⟨hlin, hP₀', _, hcard, _, _⟩ :=
    bridge_glue_linearForest hF hP₀ hrL hlR hdiff B hB hB_len hB_int
  -- Transfer `pL`, `B`, `pR` into `F'`
  let pL' : F'.Walk lL rL := pL.mapLe le_sup_left
  let pR' : F'.Walk lR rR := pR.mapLe le_sup_left
  have hB_edges : ∀ e ∈ B.edges, e ∈ F'.edgeSet :=
    fun e he => SimpleGraph.edgeSet_mono le_sup_right (walkGraph_edges_subset B e he)
  let B' : F'.Walk rL lR := B.transfer F' hB_edges
  have hpL'_supp : pL'.support = pL.support := by simp [pL']
  have hpR'_supp : pR'.support = pR.support := by simp [pR']
  have hB'_supp : B'.support = B.support := B.support_transfer hB_edges
  -- Vertex disjointness of `pL` and `pR` from `¬ F.Reachable rL lR`
  have hdisj_LR : ∀ z, z ∈ pL.support → z ∉ pR.support := by
    intro z hzL hzR
    have h1 : F.Reachable z rL := (pL.dropUntil z hzL).reachable
    have h2 : F.Reachable lR z := (pR.takeUntil z hzR).reachable
    exact hdiff (h1.symm.trans h2.symm)
  -- Internal vertices of `B` have degree 0 in `F`, so they cannot lie on `pL` (except `rL`)
  -- or on `pR` (except `lR`)
  have hdeg_pos_of_mem_ne_end :
      ∀ {a b z : V} (q : F.Walk a b), z ∈ q.support → z ≠ b → 1 ≤ F.degree z := by
    intro a b z q hz hzb
    have hdu := q.dropUntil z hz
    cases hdu_eq : hdu with
    | nil => exact absurd rfl hzb
    | @cons _ w _ hadj _ =>
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset F z w).mpr hadj⟩
  have hdeg_pos_of_mem_ne_start :
      ∀ {a b z : V} (q : F.Walk a b), z ∈ q.support → z ≠ a → 1 ≤ F.degree z := by
    intro a b z q hz hza
    exact hdeg_pos_of_mem_ne_end q.reverse (by simpa using hz) hza
  have hbr_L : ∀ z ∈ B'.support, z ∈ pL'.support → z = rL := by
    intro z hzB hzL
    rw [hB'_supp] at hzB
    rw [hpL'_supp] at hzL
    by_contra hzrL
    have hzlR : z ≠ lR := fun h => hdisj_LR z hzL (h ▸ pR.start_mem_support)
    have hdeg0 := hB_int z hzB hzrL hzlR
    have hdeg1 := hdeg_pos_of_mem_ne_end pL hzL hzrL
    omega
  have hbr_R : ∀ z ∈ B'.support, z ∈ pR'.support → z = lR := by
    intro z hzB hzR
    rw [hB'_supp] at hzB
    rw [hpR'_supp] at hzR
    by_contra hzlR
    have hzrL : z ≠ rL := fun h => hdisj_LR rL pL.end_mem_support (h ▸ hzR)
    have hdeg0 := hB_int z hzB hzrL hzlR
    have hdeg1 := hdeg_pos_of_mem_ne_start pR hzR hzlR
    omega
  let pM : F'.Walk lL rR := pL'.append (B'.append pR')
  have hpM_isPath : pM.IsPath := by
    refine isPath_append_bridge F' (hpL.mapLe le_sup_left) (hB.transfer hB_edges)
      (hpR.mapLe le_sup_left) ?_ hbr_L hbr_R
    intro z hzL hzR
    rw [hpL'_supp] at hzL
    rw [hpR'_supp] at hzR
    exact hdisj_LR z hzL hzR
  have hpM_len : pM.length = pL.length + B.length + pR.length := by
    simp only [pM, pL', pR', B', SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_mapLe, SimpleGraph.Walk.length_transfer]
    omega
  have hpM_supp : ∀ z, z ∈ pM.support ↔ z ∈ pL.support ∨ z ∈ B.support ∨ z ∈ pR.support := by
    intro z
    rw [support_append_bridge F' pL' B' pR', hpL'_supp, hB'_supp, hpR'_supp]
  exact ⟨hlin, hP₀', hcard, ⟨pM, hpM_isPath, hpM_len, hpM_supp⟩⟩

end BridgeExchange

end Conjectures.Erdos.P585
