import Mathlib

/-!
# Foundations, K_{4,4} Two-Cycle Theorem, log log Reduction, and Core Definitions for Erdos #585

This file provides the shared zero-placeholder foundations for Erdos Problem #585
following Xiaolin Wang and Guangmiao Yu,
A Solution to Erdos's Problem on Edge-Disjoint Cycles (hexagon:2612.05410v1):

1. The exact frozen predicate `HasTwoEdgeDisjointCycles` matching `statement.txt` verbatim,
   together with functoriality and monotonicity lemmas under subgraphs, injective
   homomorphisms, embeddings, induced subgraphs, and isomorphisms.
2. The complete `K_{4,4}` theorem (Section 3, p. 3): any graph containing a copy of `K_{4,4}`
   contains two edge-disjoint cycles on the same vertex set.
3. The `log log` base-change threshold reduction lemma (Section 1): reducing the natural
   `Real.log (Real.log n)` statement to a `Real.logb 2 (Real.logb 2 n)` threshold.
4. Core shared definitions and structural lemmas for Sections 2-5:
   `BipartiteParts`, regularity and almost-regularity predicates, `ConditionP` (Dirichlet
   Poincare expansion), `ConditionB` (cut discrepancy and balanced edge weights), and
   `BlockPartition` with the short-cycle block condition (2.1).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ### 1. Exact Frozen Predicate and Functoriality -/

/-- Exact frozen predicate matching `statement.txt` verbatim: `G` contains two edge-disjoint
cycles with the exact same vertex support. -/
def HasTwoEdgeDisjointCycles {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u u) (q : G.Walk v v),
    p.IsCycle ∧ q.IsCycle ∧ (∀ x : V, x ∈ p.support ↔ x ∈ q.support) ∧
    ∀ e ∈ p.edges, e ∉ q.edges

/-- Exact frozen statement of Erdos Problem #585 matching `statement.txt`. -/
def ErdosP585Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n),
    C * (n : ℝ) * Real.log (Real.log (n : ℝ)) < (G.edgeSet.ncard : ℝ) →
      HasTwoEdgeDisjointCycles G

/-- Transport `HasTwoEdgeDisjointCycles` along any injective graph homomorphism. -/
theorem HasTwoEdgeDisjointCycles.of_hom_injective {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f)
    (h : HasTwoEdgeDisjointCycles G) : HasTwoEdgeDisjointCycles H := by
  rcases h with ⟨u, v, p, q, hp, hq, hsupp, hdisj⟩
  refine ⟨f u, f v, p.map f, q.map f, ?_, ?_, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isCycle_map_iff_of_injective hf).2 hp
  · exact (SimpleGraph.Walk.isCycle_map_iff_of_injective hf).2 hq
  · intro x
    simp only [SimpleGraph.Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (hsupp y).1 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (hsupp y).2 hy, rfl⟩
  · intro e he hqe
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he hqe
    rcases he with ⟨e₁, he₁, rfl⟩
    rcases hqe with ⟨e₂, he₂, hEq⟩
    have heEq : e₂ = e₁ := Sym2.map.injective hf hEq
    exact hdisj e₁ he₁ (heEq ▸ he₂)

/-- Monotonicity of `HasTwoEdgeDisjointCycles` under adding edges (`G₁ ≤ G₂`). -/
theorem HasTwoEdgeDisjointCycles.mono {V : Type} {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) (hG : HasTwoEdgeDisjointCycles G₁) : HasTwoEdgeDisjointCycles G₂ :=
  hG.of_hom_injective (SimpleGraph.Hom.ofLE h) Function.injective_id

/-- Transport `HasTwoEdgeDisjointCycles` along a graph embedding `G ↪g H`. -/
theorem HasTwoEdgeDisjointCycles.of_embedding {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hG : HasTwoEdgeDisjointCycles G) : HasTwoEdgeDisjointCycles H :=
  hG.of_hom_injective f.toHom f.injective

/-- Transport `HasTwoEdgeDisjointCycles` from an induced subgraph `G.induce S` to `G`. -/
theorem HasTwoEdgeDisjointCycles.of_induce {V : Type} {G : SimpleGraph V} {S : Set V}
    (hS : HasTwoEdgeDisjointCycles (G.induce S)) : HasTwoEdgeDisjointCycles G :=
  hS.of_embedding (SimpleGraph.Embedding.induce S)

/-- Transport `HasTwoEdgeDisjointCycles` from a subgraph `H : G.Subgraph` to `G`. -/
theorem HasTwoEdgeDisjointCycles.of_subgraph {V : Type} {G : SimpleGraph V}
    (H : G.Subgraph) (hH : HasTwoEdgeDisjointCycles H.coe) : HasTwoEdgeDisjointCycles G :=
  hH.of_hom_injective H.hom Subtype.val_injective

/-- Transport `HasTwoEdgeDisjointCycles` along a graph isomorphism `G ≃g H`. -/
theorem HasTwoEdgeDisjointCycles.of_iso {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : HasTwoEdgeDisjointCycles G) : HasTwoEdgeDisjointCycles H :=
  hG.of_embedding e.toEmbedding

/-- Invariance of `HasTwoEdgeDisjointCycles` under graph isomorphism. -/
theorem hasTwoEdgeDisjointCycles_iff_of_iso {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasTwoEdgeDisjointCycles G ↔ HasTwoEdgeDisjointCycles H :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-! ### 2. The K_{4,4} Two-Cycle Theorem (Section 3, p. 3) -/

/-- `HasK44 G` asserts that `G` contains a copy of the complete bipartite graph `K_{4,4}`
as a subgraph: two disjoint 4-element vertex tuples `a, b : Fin 4 → V` with all 16 edges
between them present in `G`. -/
def HasK44 {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b : Fin 4 → V,
    Function.Injective a ∧ Function.Injective b ∧
    (∀ i j : Fin 4, a i ≠ b j) ∧
    (∀ i j : Fin 4, G.Adj (a i) (b j))

theorem HasK44.mono {V : Type} {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) (hK : HasK44 G₁) : HasK44 G₂ := by
  rcases hK with ⟨a, b, ha, hb, hdisj, hadj⟩
  exact ⟨a, b, ha, hb, hdisj, fun i j => h (hadj i j)⟩

theorem HasK44.of_hom_injective {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (hK : HasK44 G) : HasK44 H := by
  rcases hK with ⟨a, b, ha, hb, hdisj, hadj⟩
  refine ⟨f ∘ a, f ∘ b, hf.comp ha, hf.comp hb, ?_, ?_⟩
  · intro i j hij
    exact hdisj i j (hf hij)
  · intro i j
    exact f.map_rel (hadj i j)

private abbrev K44V : Type := Fin 4 ⊕ Fin 4

private abbrev K44G : SimpleGraph K44V := completeBipartiteGraph (Fin 4) (Fin 4)

private lemma k44_adj_lr (i j : Fin 4) : K44G.Adj (Sum.inl i) (Sum.inr j) :=
  Or.inl ⟨rfl, rfl⟩

private lemma k44_adj_rl (j i : Fin 4) : K44G.Adj (Sum.inr j) (Sum.inl i) :=
  Or.inr ⟨rfl, rfl⟩

/-- First Hamilton cycle of `K_{4,4}`:
`inl 0 - inr 0 - inl 1 - inr 1 - inl 2 - inr 2 - inl 3 - inr 3 - inl 0`. -/
private def k44Cycle1 : K44G.Walk (Sum.inl 0) (Sum.inl 0) :=
  .cons (k44_adj_lr 0 0) <|
  .cons (k44_adj_rl 0 1) <|
  .cons (k44_adj_lr 1 1) <|
  .cons (k44_adj_rl 1 2) <|
  .cons (k44_adj_lr 2 2) <|
  .cons (k44_adj_rl 2 3) <|
  .cons (k44_adj_lr 3 3) <|
  .cons (k44_adj_rl 3 0) .nil

/-- Second edge-disjoint Hamilton cycle of `K_{4,4}`:
`inl 0 - inr 2 - inl 1 - inr 3 - inl 2 - inr 0 - inl 3 - inr 1 - inl 0`. -/
private def k44Cycle2 : K44G.Walk (Sum.inl 0) (Sum.inl 0) :=
  .cons (k44_adj_lr 0 2) <|
  .cons (k44_adj_rl 2 1) <|
  .cons (k44_adj_lr 1 3) <|
  .cons (k44_adj_rl 3 2) <|
  .cons (k44_adj_lr 2 0) <|
  .cons (k44_adj_rl 0 3) <|
  .cons (k44_adj_lr 3 1) <|
  .cons (k44_adj_rl 1 0) .nil

private lemma k44Cycle1_isCycle : k44Cycle1.IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · decide
  · intro h
    cases h
  · decide

private lemma k44Cycle2_isCycle : k44Cycle2.IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · decide
  · intro h
    cases h
  · decide

private lemma k44Cycle1_support_iff (x : K44V) :
    x ∈ k44Cycle1.support ↔ x ∈ k44Cycle2.support := by
  revert x
  decide

private lemma k44Cycle1_edges_disjoint :
    ∀ e ∈ k44Cycle1.edges, e ∉ k44Cycle2.edges := by
  decide

/-- The canonical complete bipartite graph `K_{4,4}` contains two edge-disjoint
Hamilton cycles. -/
theorem hasTwoEdgeDisjointCycles_completeBipartiteGraph_4_4 :
    HasTwoEdgeDisjointCycles (completeBipartiteGraph (Fin 4) (Fin 4)) :=
  ⟨Sum.inl 0, Sum.inl 0, k44Cycle1, k44Cycle2,
    k44Cycle1_isCycle, k44Cycle2_isCycle,
    k44Cycle1_support_iff, k44Cycle1_edges_disjoint⟩

/-- Any graph containing a copy of `K_{4,4}` contains two edge-disjoint cycles on
the same vertex set (Section 3, p. 3 of `2612.05410v1`). -/
theorem hasTwoEdgeDisjointCycles_of_hasK44 {V : Type} {G : SimpleGraph V}
    (h : HasK44 G) : HasTwoEdgeDisjointCycles G := by
  rcases h with ⟨a, b, ha, hb, hdisj, hadj⟩
  let f : K44G →g G :=
    { toFun := Sum.elim a b
      map_rel' := by
        intro u v huv
        cases u with
        | inl i =>
          cases v with
          | inl j => exact False.elim (by simp [K44G, completeBipartiteGraph] at huv)
          | inr j => exact hadj i j
        | inr i =>
          cases v with
          | inl j => exact (hadj j i).symm
          | inr j => exact False.elim (by simp [K44G, completeBipartiteGraph] at huv) }
  have hf : Function.Injective f := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl j => exact congrArg Sum.inl (ha huv)
      | inr j => exact False.elim (hdisj i j huv)
    | inr i =>
      cases v with
      | inl j => exact False.elim (hdisj j i huv.symm)
      | inr j => exact congrArg Sum.inr (hb huv)
  exact hasTwoEdgeDisjointCycles_completeBipartiteGraph_4_4.of_hom_injective f hf

/-- Contrapositive of `hasTwoEdgeDisjointCycles_of_hasK44`: a graph with no two edge-disjoint
cycles on the same vertex set is `K_{4,4}`-free. -/
theorem not_hasK44_of_not_hasTwoEdgeDisjointCycles {V : Type} {G : SimpleGraph V}
    (h : ¬ HasTwoEdgeDisjointCycles G) : ¬ HasK44 G :=
  fun hK => h (hasTwoEdgeDisjointCycles_of_hasK44 hK)

/-! ### 3. Base-Change `log log` Threshold Reduction (Section 1) -/

lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 := by
      rw [← Real.exp_add]
      norm_num
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp
  rwa [Real.log_exp] at hlog

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog := Real.log_lt_log (by norm_num) h2e
  rwa [Real.log_exp] at hlog

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) he3
  rwa [Real.log_exp] at hlog

lemma one_lt_log_log_of_ge_27 {x : ℝ} (hx : 27 ≤ x) : 1 < Real.log (Real.log x) := by
  have hlog27 : (3 : ℝ) < Real.log 27 := by
    have h27 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h27, Real.log_pow]
    push_cast
    linarith [one_lt_log_three]
  have he_lt_logx : Real.exp 1 < Real.log x := by
    have hlog_le : Real.log 27 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith [Real.exp_one_lt_d9]
  have h := Real.log_lt_log (Real.exp_pos 1) he_lt_logx
  rwa [Real.log_exp] at h

/-- For all `x ≥ 27`, `log₂(log₂ x) ≤ 3 log(log x)`. -/
theorem logb_two_logb_two_le_three_mul_log_log {x : ℝ} (hx : 27 ≤ x) :
    Real.logb 2 (Real.logb 2 x) ≤ 3 * Real.log (Real.log x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hll_gt_one : 1 < Real.log (Real.log x) := one_lt_log_log_of_ge_27 hx
  have hneg_log_log2 : -Real.log (Real.log 2) < Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) < Real.log (Real.log 2) :=
      Real.log_lt_log (by norm_num) hhalf
    rw [one_div, Real.log_inv] at h1
    linarith
  rw [Real.logb, Real.logb, Real.log_div hlogx_pos.ne' hlog2_pos.ne']
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

/-- For all `x ≥ 27`, `log(log x) ≤ log₂(log₂ x)`. -/
theorem log_log_le_logb_two_logb_two {x : ℝ} (hx : 27 ≤ x) :
    Real.log (Real.log x) ≤ Real.logb 2 (Real.logb 2 x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := log_two_lt_one
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hll_pos : 0 < Real.log (Real.log x) := lt_trans zero_lt_one (one_lt_log_log_of_ge_27 hx)
  have hlog_log2_neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2_pos hlog2_lt_one
  rw [Real.logb, Real.logb, Real.log_div hlogx_pos.ne' hlog2_pos.ne']
  rw [le_div_iff₀ hlog2_pos]
  nlinarith

/-- Base-change threshold reduction (Section 1): a `C₁ * n * log₂(log₂ n)` edge threshold
implies the exact `Real.log (Real.log n)` statement of `statement.txt`. -/
theorem log_log_reduction
    (h : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∀ G : SimpleGraph (Fin n),
      C₁ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) < (G.edgeSet.ncard : ℝ) →
        HasTwoEdgeDisjointCycles G) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ G : SimpleGraph (Fin n),
      C * (n : ℝ) * Real.log (Real.log (n : ℝ)) < (G.edgeSet.ncard : ℝ) →
        HasTwoEdgeDisjointCycles G := by
  rcases h with ⟨C₁, hC₁, N₁, hN₁⟩
  refine ⟨3 * C₁, by linarith, max N₁ 27, ?_⟩
  intro n hn G hcard
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn27 : (27 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_right N₁ 27) hn
  have hlog : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ 3 * Real.log (Real.log (n : ℝ)) :=
    logb_two_logb_two_le_three_mul_log_log hn27
  have hcn_nonneg : 0 ≤ C₁ * (n : ℝ) := mul_nonneg hC₁.le (Nat.cast_nonneg n)
  have hbound :
      C₁ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
        3 * C₁ * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    calc
      C₁ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ))
          ≤ C₁ * (n : ℝ) * (3 * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog hcn_nonneg
      _ = 3 * C₁ * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by ring
  exact hN₁ n hn1 G (lt_of_le_of_lt hbound hcard)

/-- Non-strict variant of `log_log_reduction`, for hypotheses phrased with `≤`. -/
theorem log_log_reduction_of_le
    (h : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∀ G : SimpleGraph (Fin n),
      C₁ * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (G.edgeSet.ncard : ℝ) →
        HasTwoEdgeDisjointCycles G) :
    ErdosP585Statement := by
  rcases h with ⟨C₁, hC₁, N₁, hN₁⟩
  exact log_log_reduction ⟨C₁, hC₁, N₁, fun n hn G hlt => hN₁ n hn G hlt.le⟩

/-! ### 4. Core Shared Definitions for Sections 2-5 of `2612.05410v1` -/

/-! #### 4.1 Bipartite Graph View -/

/-- A bipartition `(L, R)` of the vertex set of `G`: `L` and `R` are disjoint sets
covering all vertices, and every edge of `G` has one endpoint in `L` and one in `R`. -/
structure BipartiteParts {V : Type*} (G : SimpleGraph V) (L R : Set V) : Prop where
  disjoint : Disjoint L R
  cover : L ∪ R = Set.univ
  edges_between : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)

/-- A graph `G` is bipartite if it admits a `BipartiteParts` decomposition. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ L R : Set V, BipartiteParts G L R

namespace BipartiteParts

variable {V : Type*} {G : SimpleGraph V} {L R : Set V}

lemma mem_left_or_right (h : BipartiteParts G L R) (x : V) : x ∈ L ∨ x ∈ R := by
  have hx : x ∈ L ∪ R := h.cover ▸ Set.mem_univ x
  exact hx

lemma not_mem_right_of_mem_left (h : BipartiteParts G L R) {x : V} (hx : x ∈ L) : x ∉ R :=
  Set.disjoint_left.1 h.disjoint hx

lemma not_mem_left_of_mem_right (h : BipartiteParts G L R) {x : V} (hx : x ∈ R) : x ∉ L :=
  Set.disjoint_right.1 h.disjoint hx

lemma mem_right_iff_not_mem_left (h : BipartiteParts G L R) (x : V) : x ∈ R ↔ x ∉ L := by
  constructor
  · exact h.not_mem_left_of_mem_right
  · intro hx
    exact (h.mem_left_or_right x).resolve_left hx

lemma adj_mem_right_of_mem_left (h : BipartiteParts G L R) {u v : V}
    (huv : G.Adj u v) (hu : u ∈ L) : v ∈ R := by
  rcases h.edges_between huv with ⟨_, hv⟩ | ⟨huR, _⟩
  · exact hv
  · exact False.elim (h.not_mem_right_of_mem_left hu huR)

lemma adj_mem_left_of_mem_right (h : BipartiteParts G L R) {u v : V}
    (huv : G.Adj u v) (hu : u ∈ R) : v ∈ L := by
  rcases h.edges_between huv with ⟨huL, _⟩ | ⟨_, hv⟩
  · exact False.elim (h.not_mem_left_of_mem_right hu huL)
  · exact hv

lemma symm (h : BipartiteParts G L R) : BipartiteParts G R L where
  disjoint := h.disjoint.symm
  cover := by rw [Set.union_comm, h.cover]
  edges_between := fun _ _ huv => (h.edges_between huv).symm

lemma mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (h : BipartiteParts G₂ L R) :
    BipartiteParts G₁ L R where
  disjoint := h.disjoint
  cover := h.cover
  edges_between := fun _ _ huv => h.edges_between (hle huv)

lemma induce (h : BipartiteParts G L R) (S : Set V) :
    BipartiteParts (G.induce S) ((Subtype.val : S → V) ⁻¹' L) ((Subtype.val : S → V) ⁻¹' R) where
  disjoint := h.disjoint.preimage Subtype.val
  cover := by rw [← Set.preimage_union, h.cover, Set.preimage_univ]
  edges_between := fun _ _ huv => h.edges_between huv

end BipartiteParts

lemma bipartiteParts_completeBipartiteGraph (V W : Type*) :
    BipartiteParts (completeBipartiteGraph V W) (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    cases hj
  cover := by
    ext x
    cases x with
    | inl i => simp
    | inr j => simp
  edges_between := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [completeBipartiteGraph] at huv
      | inr j => exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | inr i =>
      cases v with
      | inl j => exact Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      | inr j => simp [completeBipartiteGraph] at huv

/-- The bipartition sign function `ε_x = 1` on `L` and `ε_x = -1` outside `L` (Section 4, p. 5). -/
def partSign {V : Type*} (L : Set V) [DecidablePred (· ∈ L)] (x : V) : ℝ :=
  if x ∈ L then 1 else -1

/-- The bipartition imbalance `j(S) = ∑ x ∈ S, ε_x` of a finite vertex subset `S`
(Section 4, p. 5). -/
def partImbalance {V : Type*} (L : Set V) [DecidablePred (· ∈ L)] (S : Finset V) : ℝ :=
  ∑ x ∈ S, partSign L x

lemma partImbalance_singleton_left {V : Type*} {L : Set V} [DecidablePred (· ∈ L)]
    {x : V} (hx : x ∈ L) : partImbalance L {x} = 1 := by
  simp [partImbalance, partSign, hx]

lemma partImbalance_singleton_right {V : Type*} {G : SimpleGraph V} {L R : Set V}
    [DecidablePred (· ∈ L)] (h : BipartiteParts G L R) {x : V} (hx : x ∈ R) :
    partImbalance L {x} = -1 := by
  simp [partImbalance, partSign, h.not_mem_left_of_mem_right hx]

lemma partImbalance_univ {V : Type*} [Fintype V] {G : SimpleGraph V} {L R : Set V}
    [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] (h : BipartiteParts G L R) :
    partImbalance L Finset.univ =
      ((Finset.univ.filter (· ∈ L)).card : ℝ) - ((Finset.univ.filter (· ∈ R)).card : ℝ) := by
  unfold partImbalance partSign
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hcomp : Finset.univ.filter (fun x : V => x ∉ L) = Finset.univ.filter (· ∈ R) := by
    ext x
    simp [h.mem_right_iff_not_mem_left]
  rw [hcomp]
  simp [sub_eq_add_neg]

/-! #### 4.2 Regularity and Almost-Regularity Predicates -/

/-- Average degree of a finite simple graph: `(∑ v, deg v) / |V|`. -/
noncomputable def avgDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

lemma avgDegree_eq_two_mul_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  unfold avgDegree
  have h := G.sum_degrees_eq_twice_card_edges
  have hcast : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast h
  rw [hcast]

/-- Every vertex degree lies in the interval `[lo, hi]`. -/
def HasDegreeBetween {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lo hi : ℝ) : Prop :=
  ∀ v : V, lo ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ hi

/-- Multiplicative `eps`-regularity around `D`: `|deg(v) - D| ≤ eps * D` for all `v`
(used in Sections 4 and 5, e.g. Lemma 5.3). -/
def IsEpsRegular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D eps : ℝ) : Prop :=
  ∀ v : V, |(G.degree v : ℝ) - D| ≤ eps * D

/-- Almost-regularity (Section 3): average degree at least `d` and maximum degree at most
`lam` times the average degree. -/
def IsAlmostRegular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d lam : ℝ) : Prop :=
  d ≤ avgDegree G ∧ ∀ v : V, (G.degree v : ℝ) ≤ lam * avgDegree G

lemma isEpsRegular_iff_hasDegreeBetween {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D eps : ℝ) :
    IsEpsRegular G D eps ↔ HasDegreeBetween G ((1 - eps) * D) ((1 + eps) * D) := by
  constructor
  · intro h v
    have hv := abs_le.1 (h v)
    constructor <;> linarith
  · intro h v
    rcases h v with ⟨hlo, hhi⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩

lemma avgDegree_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    avgDegree G = (d : ℝ) := by
  unfold avgDegree
  have hsum : (∑ v : V, (G.degree v : ℝ)) = (Fintype.card V : ℝ) * (d : ℝ) := by
    simp [hreg.degree_eq]
  rw [hsum]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp [hcard]

lemma isEpsRegular_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {eps : ℝ} (heps : 0 ≤ eps) :
    IsEpsRegular G (d : ℝ) eps := by
  intro v
  rw [hreg.degree_eq v, sub_self, abs_zero]
  exact mul_nonneg heps (Nat.cast_nonneg d)

lemma isAlmostRegular_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    IsAlmostRegular G (d : ℝ) lam := by
  have havg := avgDegree_of_isRegularOfDegree hreg
  refine ⟨by linarith, ?_⟩
  intro v
  rw [hreg.degree_eq v, havg]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-! #### 4.3 Dirichlet Energy, Random Walk Operator, and Condition (P) (Section 4, p. 4-5) -/

/-- Degree-weighted inner product `⟨f, g⟩_d = ∑ x, d_x f_x g_x`. -/
def degInner {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : V → ℝ) : ℝ :=
  ∑ x : V, (G.degree x : ℝ) * f x * g x

/-- Squared degree-weighted norm `‖f‖_d^2 = ∑ x, d_x (f_x)^2`. -/
def degNormSq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : ℝ :=
  degInner G f f

/-- Degree-weighted mean of `f` (zero if the graph has no edges). -/
noncomputable def degMean {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : ℝ :=
  (∑ x : V, (G.degree x : ℝ) * f x) / (∑ x : V, (G.degree x : ℝ))

/-- Transition operator `P` of simple random walk on `G`:
`(P f)(x) = (1 / d_x) ∑_{y ~ x} f(y)` (zero at isolated vertices). -/
noncomputable def rwOp {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ G.neighborFinset x, f y) / (G.degree x : ℝ)

/-- Local Dirichlet energy `E_x(f) = ∑_{y ~ x} (f_x - f_y)^2`. -/
def localDirichlet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (f : V → ℝ) : ℝ :=
  ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2

/-- Global Dirichlet energy `E(f) = ∑_{xy ∈ E(G)} (f_x - f_y)^2 = (1/2) ∑_x E_x(f)`. -/
noncomputable def dirichletEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, localDirichlet G x f

/-- Condition (P) from Section 4 (p. 4): the degree-weighted Poincare inequality
`min_{a ∈ ℝ} ‖f - a‖_d^2 ≤ C T^2 E(f)` for all `f : V → ℝ`. -/
def ConditionP {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C T : ℝ) : Prop :=
  ∀ f : V → ℝ, ∃ a : ℝ,
    degNormSq G (fun x => f x - a) ≤ C * T ^ 2 * dirichletEnergy G f

lemma degNormSq_eq_sum_sq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) :
    degNormSq G f = ∑ x : V, (G.degree x : ℝ) * (f x) ^ 2 := by
  unfold degNormSq degInner
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma degNormSq_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : 0 ≤ degNormSq G f := by
  rw [degNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma localDirichlet_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (f : V → ℝ) : 0 ≤ localDirichlet G x f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dirichletEnergy_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : 0 ≤ dirichletEnergy G f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => localDirichlet_nonneg G x f)

lemma dirichletEnergy_sub_const {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (a : ℝ) :
    dirichletEnergy G (fun x => f x - a) = dirichletEnergy G f := by
  unfold dirichletEnergy localDirichlet
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Symmetry of the double sum over adjacent pairs in a simple graph. -/
private lemma sum_neighbor_swap {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → V → ℝ) :
    (∑ x : V, ∑ y ∈ G.neighborFinset x, φ x y) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, φ y x := by
  have h1 : ∀ x : V, (∑ y ∈ G.neighborFinset x, φ x y) =
      ∑ y : V, if G.Adj x y then φ x y else 0 := fun x => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp
  have h2 : ∀ x : V, (∑ y ∈ G.neighborFinset x, φ y x) =
      ∑ y : V, if G.Adj x y then φ y x else 0 := fun x => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : G.Adj x y
  · simp [hxy, hxy.symm]
  · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
    simp [hxy, hyx]

/-- Fundamental identity `E(f) = ⟨f, (I - P) f⟩_d` from Section 4 (p. 4). -/
theorem dirichletEnergy_eq_degInner_sub_rwOp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    dirichletEnergy G f = degInner G f (fun x => f x - rwOp G f x) := by
  have hrhs : degInner G f (fun x => f x - rwOp G f x) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, (f x * f x - f x * f y) := by
    unfold degInner rwOp
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hdeg : G.degree x = 0
    · have hemp : G.neighborFinset x = ∅ := by
        rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
      simp [hdeg, hemp]
    · have hne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hdeg
      have hcard : ((G.neighborFinset x).card : ℝ) = (G.degree x : ℝ) := by
        exact_mod_cast G.card_neighborFinset_eq_degree x
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      field_simp [hne]
  rw [hrhs]
  unfold dirichletEnergy localDirichlet
  have hsq : (∑ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2) =
      (∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f x) -
      2 * (∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f y) +
      (∑ x : V, ∑ y ∈ G.neighborFinset x, f y * f y) := by
    have hexp : ∀ x y : V, (f x - f y) ^ 2 = f x * f x - 2 * (f x * f y) + f y * f y := by
      intro x y
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap : (∑ x : V, ∑ y ∈ G.neighborFinset x, f y * f y) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f x :=
    (sum_neighbor_swap G (fun x y => f x * f x)).symm
  rw [hsq, hswap]
  have hsplit : (∑ x : V, ∑ y ∈ G.neighborFinset x, (f x * f x - f x * f y)) =
      (∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f x) -
      (∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f y) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hsplit]
  ring

/-- The degree-weighted mean `degMean G f` minimizes `‖f - a‖_d^2` over all `a ∈ ℝ`. -/
theorem degNormSq_sub_degMean_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (a : ℝ) :
    degNormSq G (fun x => f x - degMean G f) ≤ degNormSq G (fun x => f x - a) := by
  let μ : ℝ := degMean G f
  let Dtot : ℝ := ∑ x : V, (G.degree x : ℝ)
  have hDnonneg : 0 ≤ Dtot := Finset.sum_nonneg fun x _ => Nat.cast_nonneg _
  have horth : ∑ x : V, (G.degree x : ℝ) * (f x - μ) = 0 := by
    by_cases hD0 : Dtot = 0
    · have hzero : ∀ x : V, (G.degree x : ℝ) = 0 := fun x => by
        have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Nat.cast_nonneg (G.degree y))).1
          hD0 x (Finset.mem_univ x)
        exact hmem
      simp [hzero]
    · simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change (∑ x : V, (G.degree x : ℝ) * f x) - Dtot * ((∑ x : V, (G.degree x : ℝ) * f x) / Dtot) = 0
      field_simp [hD0]
      ring
  have hpyth : degNormSq G (fun x => f x - a) =
      degNormSq G (fun x => f x - μ) + Dtot * (μ - a) ^ 2 := by
    rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq]
    have hstep : ∀ x : V,
        (G.degree x : ℝ) * (f x - a) ^ 2 =
          (G.degree x : ℝ) * (f x - μ) ^ 2 +
          2 * (μ - a) * ((G.degree x : ℝ) * (f x - μ)) +
          (G.degree x : ℝ) * (μ - a) ^ 2 := by
      intro x
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [horth]
    ring
  rw [hpyth]
  linarith [mul_nonneg hDnonneg (sq_nonneg (μ - a))]

/-- Equivalent formulation of `ConditionP` evaluated directly at `degMean G f`. -/
theorem conditionP_iff_degMean {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C T : ℝ) :
    ConditionP G C T ↔
      ∀ f : V → ℝ, degNormSq G (fun x => f x - degMean G f) ≤ C * T ^ 2 * dirichletEnergy G f := by
  constructor
  · intro h f
    rcases h f with ⟨a, ha⟩
    exact le_trans (degNormSq_sub_degMean_le G f a) ha
  · intro h f
    exact ⟨degMean G f, h f⟩

lemma ConditionP.mono_const {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C₁ C₂ T₁ T₂ : ℝ}
    (hP : ConditionP G C₁ T₁) (hCT : C₁ * T₁ ^ 2 ≤ C₂ * T₂ ^ 2) :
    ConditionP G C₂ T₂ := by
  intro f
  rcases hP f with ⟨a, ha⟩
  exact ⟨a, le_trans ha (mul_le_mul_of_nonneg_right hCT (dirichletEnergy_nonneg G f))⟩

/-! #### 4.4 Cut Discrepancy Condition (B) and Balanced Edge Weights (Section 4, p. 5) -/

/-- Number of edges in the cut `∂_G S` whose endpoint inside `S` lies in `L` (`a` in Section 4). -/
def cutLeftCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set V) [DecidablePred (· ∈ L)] (S : Finset V) : ℕ :=
  ∑ u ∈ S.filter (· ∈ L), (G.neighborFinset u \ S).card

/-- Number of edges in the cut `∂_G S` whose endpoint inside `S` lies in `R` (`b` in Section 4). -/
def cutRightCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Set V) [DecidablePred (· ∈ R)] (S : Finset V) : ℕ :=
  ∑ u ∈ S.filter (· ∈ R), (G.neighborFinset u \ S).card

/-- Condition (B) from Section 4 (p. 5): for every vertex subset `S`,
`|a(S) - b(S) - D * j(S)| ≤ γ * (a(S) + b(S))`. -/
def ConditionB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (D γ : ℝ) : Prop :=
  ∀ S : Finset V,
    |(cutLeftCount G L S : ℝ) - (cutRightCount G R S : ℝ) - D * partImbalance L S| ≤
      γ * ((cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ))

lemma ConditionB.mono_gamma {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {D γ₁ γ₂ : ℝ} (hB : ConditionB G L R D γ₁) (hγ : γ₁ ≤ γ₂) :
    ConditionB G L R D γ₂ := by
  intro S
  refine le_trans (hB S) (mul_le_mul_of_nonneg_right hγ ?_)
  positivity

/-- Condition (B) with `D > 0` forces the two bipartition parts `L` and `R` to have equal size
(Section 4, p. 5). -/
theorem ConditionB.card_left_eq_card_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {D γ : ℝ} (hD : 0 < D) (hB : ConditionB G L R D γ) :
    (Finset.univ.filter (· ∈ L)).card = (Finset.univ.filter (· ∈ R)).card := by
  have huniv := hB Finset.univ
  have ha0 : cutLeftCount G L Finset.univ = 0 := by
    simp [cutLeftCount]
  have hb0 : cutRightCount G R Finset.univ = 0 := by
    simp [cutRightCount]
  rw [ha0, hb0] at huniv
  simp only [Nat.cast_zero, sub_zero, zero_sub, abs_neg, add_zero, mul_zero] at huniv
  have hzero : D * partImbalance L Finset.univ = 0 :=
    abs_eq_zero.1 (le_antisymm huniv (abs_nonneg _))
  have himb : partImbalance L Finset.univ = 0 :=
    (mul_eq_zero.1 hzero).resolve_left hD.ne'
  rw [partImbalance_univ hbip, sub_eq_zero] at himb
  exact_mod_cast himb

/-- Condition (B) with `0 ≤ γ < 1` forces `D / (1 + γ) ≤ deg(x) ≤ D / (1 - γ)` for every `x`
(Section 4, p. 5). -/
theorem ConditionB.degree_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {D γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hB : ConditionB G L R D γ) (x : V) :
    D / (1 + γ) ≤ (G.degree x : ℝ) ∧ (G.degree x : ℝ) ≤ D / (1 - γ) := by
  have hsdiff : G.neighborFinset x \ {x} = G.neighborFinset x := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem]
    simp
  have hcard : (G.neighborFinset x \ {x}).card = G.degree x := by
    rw [hsdiff, G.card_neighborFinset_eq_degree]
  have habs : |(G.degree x : ℝ) - D| ≤ γ * (G.degree x : ℝ) := by
    have hsing := hB {x}
    rcases hbip.mem_left_or_right x with hxL | hxR
    · have hxR' : x ∉ R := hbip.not_mem_right_of_mem_left hxL
      have ha : cutLeftCount G L {x} = G.degree x := by
        unfold cutLeftCount
        rw [Finset.filter_singleton]
        simp [hxL, hcard]
      have hb : cutRightCount G R {x} = 0 := by
        simp [cutRightCount, hxR']
      rw [ha, hb, partImbalance_singleton_left hxL] at hsing
      simpa using hsing
    · have hxL' : x ∉ L := hbip.not_mem_left_of_mem_right hxR
      have ha : cutLeftCount G L {x} = 0 := by
        simp [cutLeftCount, hxL']
      have hb : cutRightCount G R {x} = G.degree x := by
        unfold cutRightCount
        rw [Finset.filter_singleton]
        simp [hxR, hcard]
      rw [ha, hb, partImbalance_singleton_right hbip hxR] at hsing
      have hsing' : |D - (G.degree x : ℝ)| ≤ γ * (G.degree x : ℝ) := by
        simpa [sub_eq_add_neg, add_comm] using hsing
      rwa [abs_sub_comm] at hsing'
  have h1 : (1 - γ) * (G.degree x : ℝ) ≤ D ∧ D ≤ (1 + γ) * (G.degree x : ℝ) := by
    have hle := abs_le.1 habs
    constructor <;> linarith
  have hpos1 : 0 < 1 + γ := by linarith
  have hpos2 : 0 < 1 - γ := by linarith
  exact ⟨(div_le_iff₀ hpos1).2 (by linarith), (le_div_iff₀ hpos2).2 (by linarith)⟩

/-- Edge weights on `G` lying in `[1 - γ, 1 + γ]` with weighted degree `D` at every vertex
(Section 4, p. 5 and Theorem 1.2). -/
structure BalancedEdgeWeights {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D γ : ℝ) where
  weight : V → V → ℝ
  symm : ∀ u v : V, weight u v = weight v u
  lower : ∀ ⦃u v : V⦄, G.Adj u v → 1 - γ ≤ weight u v
  upper : ∀ ⦃u v : V⦄, G.Adj u v → weight u v ≤ 1 + γ
  weighted_deg : ∀ u : V, ∑ v ∈ G.neighborFinset u, weight u v = D

/-- Existence of balanced edge weights in `[1 - γ, 1 + γ]` of uniform weighted degree `D`
implies Condition (B) (easy direction of Hoffman's circulation equivalence, Section 4, p. 5). -/
theorem BalancedEdgeWeights.conditionB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {D γ : ℝ} (W : BalancedEdgeWeights G D γ) :
    ConditionB G L R D γ := by
  intro S
  have hsplit : ∀ u ∈ S,
      (∑ v ∈ G.neighborFinset u, W.weight u v) =
        (∑ v ∈ G.neighborFinset u ∩ S, W.weight u v) +
        (∑ v ∈ G.neighborFinset u \ S, W.weight u v) := fun u _ => by
    have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u \ S) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.1 hv2).2 (Finset.mem_inter.1 hv1).2
    have hunion : G.neighborFinset u ∩ S ∪ G.neighborFinset u \ S = G.neighborFinset u := by
      ext v
      by_cases hv : v ∈ S <;> simp
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_all : D * partImbalance L S =
      ∑ u ∈ S, partSign L u * (∑ v ∈ G.neighborFinset u, W.weight u v) := by
    unfold partImbalance
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [W.weighted_deg u, mul_comm]
  have hdecomp : D * partImbalance L S =
      (∑ u ∈ S, partSign L u * ∑ v ∈ G.neighborFinset u ∩ S, W.weight u v) +
      (∑ u ∈ S, partSign L u * ∑ v ∈ G.neighborFinset u \ S, W.weight u v) := by
    rw [hsum_all, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hsplit u hu, mul_add]
  have hcancel : (∑ u ∈ S, partSign L u * ∑ v ∈ G.neighborFinset u ∩ S, W.weight u v) = 0 := by
    have hrewrite :
        (∑ u ∈ S, partSign L u * ∑ v ∈ G.neighborFinset u ∩ S, W.weight u v) =
          ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then partSign L u * W.weight u v else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp [and_comm]
    rw [hrewrite]
    have hneg :
        (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then partSign L u * W.weight u v else 0) =
          -(∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then partSign L u * W.weight u v else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : G.Adj u v
      · have hvu : G.Adj v u := huv.symm
        have hsign : partSign L v = -partSign L u := by
          rcases hbip.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
          · simp [partSign, huL, hbip.not_mem_left_of_mem_right hvR]
          · simp [partSign, hvL, hbip.not_mem_left_of_mem_right huR]
        simp [huv, hvu, hsign, W.symm v u]
      · have hvu : ¬ G.Adj v u := fun h => huv h.symm
        simp [huv, hvu]
    linarith
  rw [hcancel, zero_add] at hdecomp
  have hpart :
      (∑ u ∈ S, partSign L u * ∑ v ∈ G.neighborFinset u \ S, W.weight u v) =
        (∑ u ∈ S.filter (· ∈ L), ∑ v ∈ G.neighborFinset u \ S, W.weight u v) -
        (∑ u ∈ S.filter (· ∈ R), ∑ v ∈ G.neighborFinset u \ S, W.weight u v) := by
    have hnotL : S.filter (fun u => u ∉ L) = S.filter (· ∈ R) := by
      ext u
      simp [hbip.mem_right_iff_not_mem_left]
    rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ L)]
    rw [hnotL]
    have hL : (∑ u ∈ S.filter (· ∈ L), partSign L u * ∑ v ∈ G.neighborFinset u \ S, W.weight u v) =
        ∑ u ∈ S.filter (· ∈ L), ∑ v ∈ G.neighborFinset u \ S, W.weight u v := by
      refine Finset.sum_congr rfl fun u hu => ?_
      simp [partSign, (Finset.mem_filter.1 hu).2]
    have hR : (∑ u ∈ S.filter (· ∈ R), partSign L u * ∑ v ∈ G.neighborFinset u \ S, W.weight u v) =
        -(∑ u ∈ S.filter (· ∈ R), ∑ v ∈ G.neighborFinset u \ S, W.weight u v) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huL : u ∉ L := hbip.not_mem_left_of_mem_right (Finset.mem_filter.1 hu).2
      simp [partSign, huL]
    rw [hL, hR, sub_eq_add_neg]
  rw [hpart] at hdecomp
  have hL_bounds :
      (1 - γ) * (cutLeftCount G L S : ℝ) ≤
        (∑ u ∈ S.filter (· ∈ L), ∑ v ∈ G.neighborFinset u \ S, W.weight u v) ∧
      (∑ u ∈ S.filter (· ∈ L), ∑ v ∈ G.neighborFinset u \ S, W.weight u v) ≤
        (1 + γ) * (cutLeftCount G L S : ℝ) := by
    unfold cutLeftCount
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun u _ => ?_
      calc
        (1 - γ) * ((G.neighborFinset u \ S).card : ℝ)
            = ∑ _v ∈ G.neighborFinset u \ S, (1 - γ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ G.neighborFinset u \ S, W.weight u v := by
              refine Finset.sum_le_sum fun v hv => W.lower ?_
              exact (SimpleGraph.mem_neighborFinset G u v).1 (Finset.mem_sdiff.1 hv).1
    · refine Finset.sum_le_sum fun u _ => ?_
      calc
        ∑ v ∈ G.neighborFinset u \ S, W.weight u v
            ≤ ∑ _v ∈ G.neighborFinset u \ S, (1 + γ) := by
              refine Finset.sum_le_sum fun v hv => W.upper ?_
              exact (SimpleGraph.mem_neighborFinset G u v).1 (Finset.mem_sdiff.1 hv).1
        _ = (1 + γ) * ((G.neighborFinset u \ S).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hR_bounds :
      (1 - γ) * (cutRightCount G R S : ℝ) ≤
        (∑ u ∈ S.filter (· ∈ R), ∑ v ∈ G.neighborFinset u \ S, W.weight u v) ∧
      (∑ u ∈ S.filter (· ∈ R), ∑ v ∈ G.neighborFinset u \ S, W.weight u v) ≤
        (1 + γ) * (cutRightCount G R S : ℝ) := by
    unfold cutRightCount
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun u _ => ?_
      calc
        (1 - γ) * ((G.neighborFinset u \ S).card : ℝ)
            = ∑ _v ∈ G.neighborFinset u \ S, (1 - γ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ G.neighborFinset u \ S, W.weight u v := by
              refine Finset.sum_le_sum fun v hv => W.lower ?_
              exact (SimpleGraph.mem_neighborFinset G u v).1 (Finset.mem_sdiff.1 hv).1
    · refine Finset.sum_le_sum fun u _ => ?_
      calc
        ∑ v ∈ G.neighborFinset u \ S, W.weight u v
            ≤ ∑ _v ∈ G.neighborFinset u \ S, (1 + γ) := by
              refine Finset.sum_le_sum fun v hv => W.upper ?_
              exact (SimpleGraph.mem_neighborFinset G u v).1 (Finset.mem_sdiff.1 hv).1
        _ = (1 + γ) * ((G.neighborFinset u \ S).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [abs_le]
  constructor <;> linarith

/-! #### 4.5 Block Partition on Right Part and Condition (2.1) (Sections 2-5) -/

/-- A partition of the incident edges at each right vertex `y ∈ R` of a bipartite graph
`G` into pairwise disjoint blocks of size at most `r`, represented via the equivalence
relation `sameBlock y` on neighbors of `y` (Section 2, eq. (2.1)). -/
structure BlockPartition {V : Type*} (G : SimpleGraph V) (L R : Set V) (r : ℕ) where
  bipartite : BipartiteParts G L R
  sameBlock : V → V → V → Prop
  refl : ∀ y x : V, sameBlock y x x
  symm : ∀ y x₁ x₂ : V, sameBlock y x₁ x₂ → sameBlock y x₂ x₁
  trans : ∀ y x₁ x₂ x₃ : V, sameBlock y x₁ x₂ → sameBlock y x₂ x₃ → sameBlock y x₁ x₃
  block_finite : ∀ y ∈ R, ∀ x : V, G.Adj y x → {z : V | G.Adj y z ∧ sameBlock y x z}.Finite
  block_size_le : ∀ y ∈ R, ∀ x : V, G.Adj y x → {z : V | G.Adj y z ∧ sameBlock y x z}.ncard ≤ r

namespace BlockPartition

variable {V : Type*} {G : SimpleGraph V} {L R : Set V} {r : ℕ}

/-- The block of incident neighbors of `y` containing `x`. -/
def blockAt (bp : BlockPartition G L R r) (y x : V) : Set V :=
  {z : V | G.Adj y z ∧ bp.sameBlock y x z}

lemma mem_blockAt_self (bp : BlockPartition G L R r) {y x : V} (h : G.Adj y x) :
    x ∈ bp.blockAt y x :=
  ⟨h, bp.refl y x⟩

lemma blockAt_eq_of_sameBlock (bp : BlockPartition G L R r) {y x₁ x₂ : V}
    (h : bp.sameBlock y x₁ x₂) : bp.blockAt y x₁ = bp.blockAt y x₂ := by
  ext z
  exact ⟨fun ⟨hz, h1z⟩ => ⟨hz, bp.trans y x₂ x₁ z (bp.symm y x₁ x₂ h) h1z⟩,
         fun ⟨hz, h2z⟩ => ⟨hz, bp.trans y x₁ x₂ z h h2z⟩⟩

lemma blockAt_disjoint_or_eq (bp : BlockPartition G L R r) (y x₁ x₂ : V) :
    Disjoint (bp.blockAt y x₁) (bp.blockAt y x₂) ∨ bp.blockAt y x₁ = bp.blockAt y x₂ := by
  by_cases h : bp.sameBlock y x₁ x₂
  · exact Or.inr (bp.blockAt_eq_of_sameBlock h)
  · left
    rw [Set.disjoint_left]
    intro z ⟨_, h1z⟩ ⟨_, h2z⟩
    exact h (bp.trans y x₁ z x₂ h1z (bp.symm y x₂ z h2z))

lemma blockAt_ncard_le (bp : BlockPartition G L R r) {y : V} (hy : y ∈ R) {x : V}
    (hx : G.Adj y x) : (bp.blockAt y x).ncard ≤ r :=
  bp.block_size_le y hy x hx

lemma eq_of_sameBlock_singleton (bp : BlockPartition G L R 1) {y : V} (hy : y ∈ R)
    {x₁ x₂ : V} (h₁ : G.Adj y x₁) (h₂ : G.Adj y x₂) (hs : bp.sameBlock y x₁ x₂) :
    x₁ = x₂ := by
  have hfin : (bp.blockAt y x₁).Finite := bp.block_finite y hy x₁ h₁
  have hcard : (bp.blockAt y x₁).ncard ≤ 1 := bp.block_size_le y hy x₁ h₁
  have hx₁ : x₁ ∈ bp.blockAt y x₁ := ⟨h₁, bp.refl y x₁⟩
  have hx₂ : x₂ ∈ bp.blockAt y x₁ := ⟨h₂, hs⟩
  by_contra hne
  have hsub : ({x₁, x₂} : Set V) ⊆ bp.blockAt y x₁ := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hx₁
    · exact hx₂
  have htwo : ({x₁, x₂} : Set V).ncard = 2 := Set.ncard_pair hne
  have hle : ({x₁, x₂} : Set V).ncard ≤ (bp.blockAt y x₁).ncard :=
    Set.ncard_le_ncard hsub hfin
  omega

/-- Canonical singleton block partition (`r = 1`) for any bipartite graph. -/
def singletons (hbip : BipartiteParts G L R) : BlockPartition G L R 1 where
  bipartite := hbip
  sameBlock := fun _ x₁ x₂ => x₁ = x₂
  refl := fun _ _ => rfl
  symm := fun _ _ _ h => h.symm
  trans := fun _ _ _ _ h₁ h₂ => h₁.trans h₂
  block_finite := fun y _ x _ =>
    (Set.finite_singleton x).subset fun _ hz => hz.2.symm
  block_size_le := fun y _ x _ => by
    have hsub : {z : V | G.Adj y z ∧ x = z} ⊆ {x} := fun _ hz => hz.2.symm
    calc
      {z : V | G.Adj y z ∧ x = z}.ncard ≤ ({x} : Set V).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton x)
      _ = 1 := Set.ncard_singleton x

/-- Restriction of a block partition to a spanning subgraph `G₁ ≤ G₂`. -/
def ofSubgraph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (bp : BlockPartition G₂ L R r) : BlockPartition G₁ L R r where
  bipartite := bp.bipartite.mono hle
  sameBlock := bp.sameBlock
  refl := bp.refl
  symm := bp.symm
  trans := bp.trans
  block_finite := fun y hy x hx =>
    (bp.block_finite y hy x (hle hx)).subset fun _ ⟨hz, hs⟩ => ⟨hle hz, hs⟩
  block_size_le := fun y hy x hx => by
    have hsub : {z : V | G₁.Adj y z ∧ bp.sameBlock y x z} ⊆
        {z : V | G₂.Adj y z ∧ bp.sameBlock y x z} :=
      fun _ ⟨hz, hs⟩ => ⟨hle hz, hs⟩
    exact le_trans (Set.ncard_le_ncard hsub (bp.block_finite y hy x (hle hx)))
      (bp.block_size_le y hy x (hle hx))

/-- Restriction of a block partition to an induced subgraph `G.induce S`. -/
def induce (bp : BlockPartition G L R r) (S : Set V) :
    BlockPartition (G.induce S) ((Subtype.val : S → V) ⁻¹' L) ((Subtype.val : S → V) ⁻¹' R) r where
  bipartite := bp.bipartite.induce S
  sameBlock := fun y x₁ x₂ => bp.sameBlock y.1 x₁.1 x₂.1
  refl := fun y x => bp.refl y.1 x.1
  symm := fun y x₁ x₂ h => bp.symm y.1 x₁.1 x₂.1 h
  trans := fun y x₁ x₂ x₃ h₁ h₂ => bp.trans y.1 x₁.1 x₂.1 x₃.1 h₁ h₂
  block_finite := fun y hy x hx => by
    have hfin := bp.block_finite y.1 hy x.1 hx
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    exact hfin.subset fun v hv => by
      rcases hv with ⟨z, ⟨hz, hs⟩, rfl⟩
      exact ⟨hz, hs⟩
  block_size_le := fun y hy x hx => by
    have hfin := bp.block_finite y.1 hy x.1 hx
    have himg : Subtype.val '' {z : S | (G.induce S).Adj y z ∧ bp.sameBlock y.1 x.1 z.1} ⊆
        {z : V | G.Adj y.1 z ∧ bp.sameBlock y.1 x.1 z} := by
      rintro v ⟨z, ⟨hz, hs⟩, rfl⟩
      exact ⟨hz, hs⟩
    calc
      {z : S | (G.induce S).Adj y z ∧ bp.sameBlock y.1 x.1 z.1}.ncard
          = (Subtype.val '' {z : S | (G.induce S).Adj y z ∧ bp.sameBlock y.1 x.1 z.1}).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {z : V | G.Adj y.1 z ∧ bp.sameBlock y.1 x.1 z}.ncard :=
            Set.ncard_le_ncard himg hfin
      _ ≤ r := bp.block_size_le y.1 hy x.1 hx

/-- Condition (2.1) of `2612.05410v1`: at every right vertex `y ∈ R` of every cycle of length
at most `g₀`, any two incident edges of the cycle at `y` belong to the same block. -/
def SatisfiesCycleCond (bp : BlockPartition G L R r) (g₀ : ℕ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.length ≤ g₀ →
    ∀ y ∈ R, ∀ x₁ x₂ : V,
      s(y, x₁) ∈ p.edges → s(y, x₂) ∈ p.edges → bp.sameBlock y x₁ x₂

/-- Condition (2.1) passes to spanning subgraphs (Section 2, p. 2). -/
theorem SatisfiesCycleCond.ofSubgraph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {bp : BlockPartition G₂ L R r} {g₀ : ℕ} (hcond : bp.SatisfiesCycleCond g₀) :
    (bp.ofSubgraph hle).SatisfiesCycleCond g₀ := by
  intro u p hp hlen y hy x₁ x₂ hx₁ hx₂
  have hp2 : (p.mapLe hle).IsCycle := (SimpleGraph.Walk.isCycle_mapLe hle).2 hp
  have hlen2 : (p.mapLe hle).length ≤ g₀ := by
    simpa [SimpleGraph.Walk.length_mapLe] using hlen
  have hx₁' : s(y, x₁) ∈ (p.mapLe hle).edges := by
    simpa [SimpleGraph.Walk.edges_mapLe_eq_edges] using hx₁
  have hx₂' : s(y, x₂) ∈ (p.mapLe hle).edges := by
    simpa [SimpleGraph.Walk.edges_mapLe_eq_edges] using hx₂
  exact hcond u (p.mapLe hle) hp2 hlen2 y hy x₁ x₂ hx₁' hx₂'

/-- If `G` has no cycle of length at most `g₀`, then Condition (2.1) holds vacuously. -/
theorem SatisfiesCycleCond.of_no_short_cycle (bp : BlockPartition G L R r) {g₀ : ℕ}
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → g₀ < p.length) :
    bp.SatisfiesCycleCond g₀ := by
  intro u p hp hlen
  exact False.elim ((not_lt_of_ge hlen) (hgirth u p hp))

private lemma walk_cycle_two_incident_edges {V : Type*} {G : SimpleGraph V}
    {y : V} (q : G.Walk y y) (hq : q.IsCycle) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ s(y, x₁) ∈ q.edges ∧ s(y, x₂) ∈ q.edges := by
  have h3 : 3 ≤ q.length := hq.three_le_length
  cases q with
  | nil => exact False.elim (hq.ne_nil rfl)
  | @cons _ x₁ _ h₁ r =>
    have hr_ne : ¬ r.Nil := by
      intro hr
      cases hr
      simp at h3
    have hrev_ne : ¬ r.reverse.Nil := by
      simpa using hr_ne
    cases hrev : r.reverse with
    | nil => exact False.elim (hrev_ne (by simp [hrev]))
    | @cons _ x₂ _ h₂ r' =>
      have he1 : s(y, x₁) ∈ (SimpleGraph.Walk.cons h₁ r).edges := by simp
      have he2_rev : s(y, x₂) ∈ r.reverse.edges := by simp [hrev]
      have he2_r : s(y, x₂) ∈ r.edges := by
        simpa [SimpleGraph.Walk.edges_reverse] using he2_rev
      have he2 : s(y, x₂) ∈ (SimpleGraph.Walk.cons h₁ r).edges :=
        List.mem_cons_of_mem _ he2_r
      have hne : x₁ ≠ x₂ := by
        intro hEq
        subst hEq
        have hnodup : (SimpleGraph.Walk.cons h₁ r).edges.Nodup := hq.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        exact hnodup.1 he2_r
      exact ⟨x₁, x₂, hne, he1, he2⟩

/-- For singleton blocks (`r = 1`), Condition (2.1) says precisely that every cycle has
length strictly greater than `g₀` (Section 2, p. 2). -/
theorem SatisfiesCycleCond.no_short_cycle_of_singleton
    {bp : BlockPartition G L R 1} {g₀ : ℕ} (hcond : bp.SatisfiesCycleCond g₀) :
    ∀ (u : V) (p : G.Walk u u), p.IsCycle → g₀ < p.length := by
  classical
  intro u p hp
  by_contra hle
  have hlen : p.length ≤ g₀ := not_lt.1 hle
  have hy_exists : ∃ y ∈ p.support, y ∈ R := by
    cases p with
    | nil => exact False.elim (hp.ne_nil rfl)
    | @cons _ w _ h _ =>
      rcases bp.bipartite.edges_between h with ⟨_, hwR⟩ | ⟨huR, _⟩
      · exact ⟨w, by simp, hwR⟩
      · exact ⟨u, by simp, huR⟩
  rcases hy_exists with ⟨y, hy_supp, hyR⟩
  let q : G.Walk y y := p.rotate y hy_supp
  have hq : q.IsCycle := hp.rotate hy_supp
  have hq_len : q.length ≤ g₀ := by
    simpa [q, SimpleGraph.Walk.length_rotate] using hlen
  rcases walk_cycle_two_incident_edges q hq with ⟨x₁, x₂, hne, he₁, he₂⟩
  have hadj₁ : G.Adj y x₁ := q.adj_of_mem_edges he₁
  have hadj₂ : G.Adj y x₂ := q.adj_of_mem_edges he₂
  have hsame : bp.sameBlock y x₁ x₂ := hcond y q hq hq_len y hyR x₁ x₂ he₁ he₂
  exact hne (bp.eq_of_sameBlock_singleton hyR hadj₁ hadj₂ hsame)

/-- Exact equivalence for singleton blocks (`r = 1`): Condition (2.1) holds iff every cycle
has length strictly greater than `g₀`. -/
theorem satisfiesCycleCond_singleton_iff (bp : BlockPartition G L R 1) (g₀ : ℕ) :
    bp.SatisfiesCycleCond g₀ ↔ ∀ (u : V) (p : G.Walk u u), p.IsCycle → g₀ < p.length :=
  ⟨fun h => h.no_short_cycle_of_singleton, fun h => SatisfiesCycleCond.of_no_short_cycle bp h⟩

end BlockPartition

end Conjectures.Erdos.P585
