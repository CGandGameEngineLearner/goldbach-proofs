import Mathlib
import Conjectures.Erdos.P585.K44

/-!
# Regular-Subgraph, Bernoulli Edge-Sampling, and Density Reduction Toolkit for Erdos #585

This module provides zero-placeholder foundations for Track B2 and Section 3 of
Xiaolin Wang and Guangmiao Yu,
A Solution to Erdos's Problem on Edge-Disjoint Cycles (hexagon:2612.05410v1),
and Janzer-Sudakov (2023):

1. Exact finite-space Bernoulli `p`-sampling on a finite ground set and on `G.edgeFinset`:
   `expected_edge_count`, `expected_subgraph_count`, `expected_short_cycle_count`,
   and the first-moment alteration theorem `exists_pruned_subgraph_from_expectations`
   (Claim 3.1 and Forming Blocks, Section 3, pp. 3-4).
2. Konig's edge-disjoint perfect matching decomposition and `j`-regular spanning subgraph
   extraction for bipartite regular graphs via Hall's Marriage Theorem:
   `exists_perfect_matching_of_bipartite_regular`, `konig_matching_decomposition`,
   `bipartite_regular_subgraph_of_balanced_degrees`, and `konig_edge_coloring`.
3. Janzer-Sudakov (2023) bipartite density-cleaning and degree-regularization helpers:
   exact edge-sum identities, dyadic degree-band `|L| / |R|` ratio bounds and
   almost-regularity deduction (`bipartite_ratio_bounds_of_dyadic_degrees`),
   maximum-cut bipartite subgraph extraction (`exists_bipartite_subgraph_half_edges`),
   minimum-degree core pruning (`exists_induced_subgraph_min_degree`,
   `exists_bipartite_min_degree_core_of_edges`), and dyadic degree bucketing
   (`exists_dyadic_degree_bucket_bipartite`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ### 1. Finite Bernoulli Sampling and Alteration Lemmas (Section 3, pp. 3-4) -/

section BernoulliSampling

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The subset of `α` selected by a Boolean assignment `ω : α → Bool`. -/
def sampledSet (ω : α → Bool) : Finset α :=
  Finset.univ.filter (fun e => ω e = true)

/-- Exact product probability mass of `ω : α → Bool` under i.i.d. `Bernoulli(p)`. -/
def bernoulliProb (p : ℝ) (ω : α → Bool) : ℝ :=
  ∏ e : α, if ω e then p else (1 - p)

/-- Expectation of a real-valued random variable on `α → Bool` under i.i.d. `Bernoulli(p)`. -/
def bernoulliExp (p : ℝ) (X : (α → Bool) → ℝ) : ℝ :=
  ∑ ω : α → Bool, bernoulliProb p ω * X ω

omit [DecidableEq α] in
lemma mem_sampledSet_iff (ω : α → Bool) (e : α) : e ∈ sampledSet ω ↔ ω e = true := by
  simp [sampledSet]

omit [DecidableEq α] in
/-- The product probability mass equals `p^|S| * (1 - p)^(|α| - |S|)`. -/
theorem bernoulliProb_eq_pow (p : ℝ) (ω : α → Bool) :
    bernoulliProb p ω =
      p ^ (sampledSet ω).card * (1 - p) ^ (Fintype.card α - (sampledSet ω).card) := by
  unfold bernoulliProb sampledSet
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : α => ω e = true)]
  have htrue : (∏ e ∈ Finset.univ.filter (fun e : α => ω e = true),
      if ω e then p else (1 - p)) =
      p ^ (Finset.univ.filter (fun e : α => ω e = true)).card := by
    calc
      (∏ e ∈ Finset.univ.filter (fun e : α => ω e = true), if ω e then p else (1 - p))
          = ∏ _e ∈ Finset.univ.filter (fun e : α => ω e = true), p := by
            refine Finset.prod_congr rfl fun e he => ?_
            have hwe : ω e = true := (Finset.mem_filter.1 he).2
            simp [hwe]
      _ = p ^ (Finset.univ.filter (fun e : α => ω e = true)).card := by
            rw [Finset.prod_const]
  have hfalse : (∏ e ∈ Finset.univ.filter (fun e : α => ¬ ω e = true),
      if ω e then p else (1 - p)) =
      (1 - p) ^ (Finset.univ.filter (fun e : α => ¬ ω e = true)).card := by
    calc
      (∏ e ∈ Finset.univ.filter (fun e : α => ¬ ω e = true), if ω e then p else (1 - p))
          = ∏ _e ∈ Finset.univ.filter (fun e : α => ¬ ω e = true), (1 - p) := by
            refine Finset.prod_congr rfl fun e he => ?_
            have hwe : ω e = false := Bool.eq_false_iff.2 (Finset.mem_filter.1 he).2
            simp [hwe]
      _ = (1 - p) ^ (Finset.univ.filter (fun e : α => ¬ ω e = true)).card := by
            rw [Finset.prod_const]
  have hcard :
      (Finset.univ.filter (fun e : α => ¬ ω e = true)).card =
        Fintype.card α - (Finset.univ.filter (fun e : α => ω e = true)).card := by
    have hsum :
        (Finset.univ.filter (fun e : α => ω e = true)).card +
          (Finset.univ.filter (fun e : α => ¬ ω e = true)).card = Fintype.card α := by
      simpa using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
        (fun e : α => ω e = true) (fun _ => (1 : ℕ))
    omega
  rw [htrue, hfalse, hcard]

omit [DecidableEq α] in
lemma bernoulliProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : α → Bool) :
    0 ≤ bernoulliProb p ω := by
  unfold bernoulliProb
  refine Finset.prod_nonneg fun e _ => ?_
  cases h : ω e <;> simp <;> linarith

/-- The `Bernoulli(p)` probabilities over `α → Bool` sum to `1`. -/
theorem sum_bernoulliProb_eq_one (p : ℝ) :
    ∑ ω : α → Bool, bernoulliProb p ω = 1 := by
  unfold bernoulliProb
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => if b then p else (1 - p))]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp

lemma bernoulliExp_add (p : ℝ) (X Y : (α → Bool) → ℝ) :
    bernoulliExp p (fun ω => X ω + Y ω) = bernoulliExp p X + bernoulliExp p Y := by
  unfold bernoulliExp
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma bernoulliExp_sub (p : ℝ) (X Y : (α → Bool) → ℝ) :
    bernoulliExp p (fun ω => X ω - Y ω) = bernoulliExp p X - bernoulliExp p Y := by
  unfold bernoulliExp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma bernoulliExp_const (p c : ℝ) :
    bernoulliExp p (fun _ : α → Bool => c) = c := by
  unfold bernoulliExp
  rw [← Finset.sum_mul, sum_bernoulliProb_eq_one, one_mul]

lemma bernoulliExp_sum {ι : Type*} (p : ℝ) (s : Finset ι) (X : ι → (α → Bool) → ℝ) :
    bernoulliExp p (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, bernoulliExp p (X i) := by
  unfold bernoulliExp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- First-moment existence: for `p ∈ [0, 1]`, some sample `ω` achieves at least the expectation. -/
theorem exists_ge_bernoulliExp {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : (α → Bool) → ℝ} (hm : m ≤ bernoulliExp p X) :
    ∃ ω : α → Bool, m ≤ X ω := by
  classical
  by_contra hlt
  have hall : ∀ ω : α → Bool, X ω < m := fun ω => not_le.1 (fun h => hlt ⟨ω, h⟩)
  have hsum_pos : 0 < ∑ ω : α → Bool, bernoulliProb p ω := by
    rw [sum_bernoulliProb_eq_one]
    exact zero_lt_one
  have hex_pos : ∃ ω₀ : α → Bool, 0 < bernoulliProb p ω₀ := by
    by_contra hno
    have hzero : ∀ ω : α → Bool, bernoulliProb p ω = 0 := fun ω =>
      le_antisymm (not_lt.1 fun h => hno ⟨ω, h⟩) (bernoulliProb_nonneg hp0 hp1 ω)
    have : ∑ ω : α → Bool, bernoulliProb p ω = 0 := by simp [hzero]
    linarith
  rcases hex_pos with ⟨ω₀, hω₀⟩
  have hstrict : bernoulliExp p X < bernoulliExp p (fun _ : α → Bool => m) := by
    unfold bernoulliExp
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hall ω).le (bernoulliProb_nonneg hp0 hp1 ω)
    · exact mul_lt_mul_of_pos_left (hall ω₀) hω₀
  rw [bernoulliExp_const] at hstrict
  linarith

/-- Exact cylinder probability: for any fixed `H : Finset α`, `Pr(H ⊆ sampledSet ω) = p ^ |H|`. -/
theorem prob_subset_sampledSet (p : ℝ) (H : Finset α) :
    bernoulliExp p (fun ω : α → Bool => if H ⊆ sampledSet ω then (1 : ℝ) else 0) = p ^ H.card := by
  let g : α → Bool → ℝ := fun e b =>
    if e ∈ H then (if b then p else 0) else (if b then p else 1 - p)
  have hterm : ∀ ω : α → Bool,
      bernoulliProb p ω * (if H ⊆ sampledSet ω then (1 : ℝ) else 0) =
        ∏ e : α, g e (ω e) := by
    intro ω
    by_cases hsub : H ⊆ sampledSet ω
    · rw [if_pos_aux hsub]
      · unfold bernoulliProb
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases he : e ∈ H
        · have hwe : ω e = true := (mem_sampledSet_iff ω e).1 (hsub he)
          simp [g, he, hwe]
        · simp [g, he]
    · have hex : ∃ e ∈ H, ω e = false := by
        by_contra hno
        apply hsub
        intro e he
        rw [mem_sampledSet_iff]
        cases hwe : ω e
        · exact False.elim (hno ⟨e, he, hwe⟩)
        · rfl
      rcases hex with ⟨e₀, he₀, hwe₀⟩
      have hprod0 : (∏ e : α, g e (ω e)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
        simp [g, he₀, hwe₀]
      simp [hsub, hprod0]
  unfold bernoulliExp
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum_each : ∀ e : α, (∑ b : Bool, g e b) = if e ∈ H then p else 1 := by
    intro e
    by_cases he : e ∈ H <;> simp [g, he]
  simp_rw [hsum_each]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have hfilt : Finset.univ.filter (fun e : α => e ∈ H) = H := by
    ext e
    simp
  rw [hfilt]
where
  if_pos_aux {P : Prop} [Decidable P] (h : P) {x : ℝ} :
      x * (if P then (1 : ℝ) else 0) = x := by
    simp [h]

/-- Expected number of sets in a finite family `𝒞` contained in `sampledSet ω`. -/
theorem bernoulliExp_family_count (p : ℝ) (𝒞 : Finset (Finset α)) :
    bernoulliExp p (fun ω : α → Bool => ((𝒞.filter (fun C => C ⊆ sampledSet ω)).card : ℝ)) =
      ∑ C ∈ 𝒞, p ^ C.card := by
  have hcard : ∀ ω : α → Bool,
      ((𝒞.filter (fun C => C ⊆ sampledSet ω)).card : ℝ) =
        ∑ C ∈ 𝒞, if C ⊆ sampledSet ω then (1 : ℝ) else 0 := fun ω => by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hC : C ⊆ sampledSet ω <;> simp [hC]
  simp_rw [hcard]
  rw [bernoulliExp_sum]
  refine Finset.sum_congr rfl fun C _ => prob_subset_sampledSet p C

/-- Expected cardinality of `sampledSet ω` is `p * |α|`. -/
theorem bernoulliExp_sampledSet_card (p : ℝ) :
    bernoulliExp p (fun ω : α → Bool => ((sampledSet ω).card : ℝ)) =
      p * (Fintype.card α : ℝ) := by
  have hcard : ∀ ω : α → Bool,
      ((sampledSet ω).card : ℝ) =
        ∑ e : α, if ({e} : Finset α) ⊆ sampledSet ω then (1 : ℝ) else 0 := fun ω => by
    unfold sampledSet
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hwe : ω e = true <;> simp [hwe]
  simp_rw [hcard]
  rw [bernoulliExp_sum]
  have hterm : ∀ e : α,
      bernoulliExp p (fun ω : α → Bool => if ({e} : Finset α) ⊆ sampledSet ω then (1 : ℝ) else 0) =
        p := fun e => by
    simpa using prob_subset_sampledSet p {e}
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end BernoulliSampling

section GraphBernoulliSampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spanning subgraph of `G` obtained by retaining edges selected by `ω : G.edgeFinset → Bool`. -/
def sampledGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : G.edgeFinset → Bool) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, ω ⟨s(u, v), G.mem_edgeFinset.2 h⟩ = true
  symm := ⟨fun u v ⟨h, hw⟩ => by
    refine ⟨h.symm, ?_⟩
    have hsub :
        (⟨s(v, u), G.mem_edgeFinset.2 h.symm⟩ : G.edgeFinset) =
          ⟨s(u, v), G.mem_edgeFinset.2 h⟩ :=
      Subtype.ext Sym2.eq_swap
    rwa [hsub]⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

instance instDecidableRelSampledGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : G.edgeFinset → Bool) : DecidableRel (sampledGraph G ω).Adj :=
  fun u v =>
    if h : G.Adj u v then
      if hw : ω ⟨s(u, v), G.mem_edgeFinset.2 h⟩ = true then
        isTrue ⟨h, hw⟩
      else
        isFalse fun ⟨_, hw'⟩ => hw hw'
    else
      isFalse fun ⟨h', _⟩ => h h'

omit [DecidableEq V] in
lemma sampledGraph_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : G.edgeFinset → Bool) : sampledGraph G ω ≤ G :=
  fun _ _ ⟨h, _⟩ => h

omit [DecidableEq V] in
lemma mem_sampledGraph_edgeFinset_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : G.edgeFinset → Bool) (e : Sym2 V) :
    e ∈ (sampledGraph G ω).edgeFinset ↔
      ∃ h : e ∈ G.edgeFinset, ω ⟨e, h⟩ = true := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨h, hw⟩
      exact ⟨h, hw⟩
    · rintro ⟨h, hw⟩
      exact ⟨h, hw⟩

lemma sampledGraph_edgeFinset_eq_image (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : G.edgeFinset → Bool) :
    (sampledGraph G ω).edgeFinset = (sampledSet ω).image Subtype.val := by
  ext e
  rw [mem_sampledGraph_edgeFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨h, hw⟩
    exact ⟨⟨e, h⟩, (mem_sampledSet_iff ω ⟨e, h⟩).2 hw, rfl⟩
  · rintro ⟨⟨e', h'⟩, hmem, rfl⟩
    exact ⟨h', (mem_sampledSet_iff ω ⟨e', h'⟩).1 hmem⟩

lemma sampledGraph_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : G.edgeFinset → Bool) :
    (sampledGraph G ω).edgeFinset.card = (sampledSet ω).card := by
  rw [sampledGraph_edgeFinset_eq_image, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Lift an edge subset `H ⊆ G.edgeFinset` to a finset of `G.edgeFinset`. -/
private def liftEdgeSubset (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) (hH : H ⊆ G.edgeFinset) : Finset G.edgeFinset :=
  H.attach.image (fun e => ⟨e.1, hH e.2⟩)

private lemma liftEdgeSubset_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) (hH : H ⊆ G.edgeFinset) :
    (liftEdgeSubset G H hH).card = H.card := by
  unfold liftEdgeSubset
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro a b hab
    dsimp only at hab
    exact Subtype.ext (congrArg (Subtype.val : G.edgeFinset → Sym2 V) hab)

private lemma liftEdgeSubset_subset_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) (hH : H ⊆ G.edgeFinset) (ω : G.edgeFinset → Bool) :
    H ⊆ (sampledGraph G ω).edgeFinset ↔ liftEdgeSubset G H hH ⊆ sampledSet ω := by
  constructor
  · intro hsub x hx
    unfold liftEdgeSubset at hx
    rcases Finset.mem_image.1 hx with ⟨⟨e, he⟩, _, rfl⟩
    have hmem := (mem_sampledGraph_edgeFinset_iff G ω e).1 (hsub he)
    rcases hmem with ⟨_, hw⟩
    exact (mem_sampledSet_iff ω ⟨e, hH he⟩).2 hw
  · intro hsub e he
    have hx : (⟨e, hH he⟩ : G.edgeFinset) ∈ liftEdgeSubset G H hH := by
      unfold liftEdgeSubset
      exact Finset.mem_image.2 ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
    have hw := (mem_sampledSet_iff ω ⟨e, hH he⟩).1 (hsub hx)
    exact (mem_sampledGraph_edgeFinset_iff G ω e).2 ⟨hH he, hw⟩

/-- Expected number of retained edges in `p`-sampling of `G`: `E[|E_p|] = p * |E(G)|`. -/
theorem expected_edge_count (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    bernoulliExp p (fun ω : G.edgeFinset → Bool => ((sampledGraph G ω).edgeFinset.card : ℝ)) =
      p * (G.edgeFinset.card : ℝ) := by
  simp_rw [sampledGraph_edgeFinset_card]
  rw [bernoulliExp_sampledSet_card, Fintype.card_coe]

/-- Exact probability that a fixed edge subset `H ⊆ E(G)` survives `p`-sampling is `p ^ |H|`. -/
theorem expected_subgraph_count (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (H : Finset (Sym2 V)) (hH : H ⊆ G.edgeFinset) :
    bernoulliExp p (fun ω : G.edgeFinset → Bool =>
        if H ⊆ (sampledGraph G ω).edgeFinset then (1 : ℝ) else 0) =
      p ^ H.card := by
  have hcongr : ∀ ω : G.edgeFinset → Bool,
      (if H ⊆ (sampledGraph G ω).edgeFinset then (1 : ℝ) else 0) =
        if liftEdgeSubset G H hH ⊆ sampledSet ω then (1 : ℝ) else 0 := fun ω => by
    by_cases h : H ⊆ (sampledGraph G ω).edgeFinset
    · have h' := (liftEdgeSubset_subset_iff G H hH ω).1 h
      simp [h, h']
    · have h' : ¬ liftEdgeSubset G H hH ⊆ sampledSet ω :=
        fun h'' => h ((liftEdgeSubset_subset_iff G H hH ω).2 h'')
      simp [h, h']
  simp_rw [hcongr]
  rw [prob_subset_sampledSet, liftEdgeSubset_card]

/-- Linearity of expectation for a family `𝒞` of edge subsets of `G` (e.g., short cycles):
`E[|{C ∈ 𝒞 : C ⊆ E_p}|] = ∑_{C ∈ 𝒞} p ^ |C|`. -/
theorem expected_short_cycle_count (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (𝒞 : Finset (Finset (Sym2 V))) (h𝒞 : ∀ C ∈ 𝒞, C ⊆ G.edgeFinset) :
    bernoulliExp p (fun ω : G.edgeFinset → Bool =>
        ((𝒞.filter (fun C => C ⊆ (sampledGraph G ω).edgeFinset)).card : ℝ)) =
      ∑ C ∈ 𝒞, p ^ C.card := by
  have hcard : ∀ ω : G.edgeFinset → Bool,
      ((𝒞.filter (fun C => C ⊆ (sampledGraph G ω).edgeFinset)).card : ℝ) =
        ∑ C ∈ 𝒞, if C ⊆ (sampledGraph G ω).edgeFinset then (1 : ℝ) else 0 := fun ω => by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hC : C ⊆ (sampledGraph G ω).edgeFinset <;> simp [hC]
  simp_rw [hcard]
  rw [bernoulliExp_sum]
  refine Finset.sum_congr rfl fun C hC => expected_subgraph_count G p C (h𝒞 C hC)

/-- Bad edge subsets from `𝒞` surviving in sample `ω`. -/
def survivingBadSets (G : SimpleGraph V) [DecidableRel G.Adj]
    (𝒞 : Finset (Finset (Sym2 V))) (ω : G.edgeFinset → Bool) : Finset (Finset (Sym2 V)) :=
  𝒞.filter (fun C => C ⊆ (sampledGraph G ω).edgeFinset)

/-- Retained edges incident to at least one vertex of sampled degree strictly greater than `Δ`. -/
def highDegSampledEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (ω : G.edgeFinset → Bool) : Finset (Sym2 V) :=
  (sampledGraph G ω).edgeFinset.filter (fun e => ∃ v ∈ e, Δ < (sampledGraph G ω).degree v)

/-- First-moment alteration lemma (Section 3, Claim 3.1):
if `E[|E_p| - |bad(E_p)| - |high_deg_edges(E_p)|] ≥ m` for `p ∈ [0, 1]`, then there exists
an explicit spanning subgraph `G' ≤ G` with at least `m` edges, containing NO bad edge-set
from `𝒞`, and having maximum degree at most `Δ`. -/
theorem exists_pruned_subgraph_from_expectations
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (𝒞 : Finset (Finset (Sym2 V))) (h𝒞_ne : ∀ C ∈ 𝒞, C.Nonempty)
    (Δ : ℕ) {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hexp : m ≤ bernoulliExp p (fun ω : G.edgeFinset → Bool =>
      ((sampledGraph G ω).edgeFinset.card : ℝ) -
      ((survivingBadSets G 𝒞 ω).card : ℝ) -
      ((highDegSampledEdges G Δ ω).card : ℝ))) :
    ∃ G' : SimpleGraph V, ∃ (_ : DecidableRel G'.Adj),
      G' ≤ G ∧
      m ≤ (G'.edgeFinset.card : ℝ) ∧
      (∀ C ∈ 𝒞, ¬ (C ⊆ G'.edgeFinset)) ∧
      (∀ v : V, G'.degree v ≤ Δ) := by
  classical
  rcases exists_ge_bernoulliExp hp0 hp1 hexp with ⟨ω, hω⟩
  let Gp : SimpleGraph V := sampledGraph G ω
  let bad : Finset (Finset (Sym2 V)) := survivingBadSets G 𝒞 ω
  let hi : Finset (Sym2 V) := highDegSampledEdges G Δ ω
  let pickBad : Finset (Sym2 V) :=
    bad.attach.image (fun C => Classical.choose (h𝒞_ne C.1 (Finset.mem_filter.1 C.2).1))
  let toDel : Finset (Sym2 V) := pickBad ∪ hi
  let G' : SimpleGraph V := Gp.deleteEdges (toDel : Set (Sym2 V))
  have hG'_le_Gp : G' ≤ Gp := SimpleGraph.deleteEdges_le (toDel : Set (Sym2 V))
  have hedge_eq : G'.edgeFinset = Gp.edgeFinset \ toDel := by
    ext e
    simp [G', SimpleGraph.edgeFinset_deleteEdges]
  refine ⟨G', inferInstance, ?_, ?_, ?_, ?_⟩
  · exact le_trans hG'_le_Gp (sampledGraph_le G ω)
  · have hpick_card : pickBad.card ≤ bad.card := by
      calc
        pickBad.card ≤ bad.attach.card := Finset.card_image_le
        _ = bad.card := Finset.card_attach
    have hdel_card : toDel.card ≤ bad.card + hi.card :=
      le_trans (Finset.card_union_le pickBad hi) (Nat.add_le_add_right hpick_card hi.card)
    have hcard_ge : (Gp.edgeFinset.card : ℝ) - (toDel.card : ℝ) ≤ (G'.edgeFinset.card : ℝ) := by
      rw [hedge_eq]
      have hsub : Gp.edgeFinset.card ≤ (Gp.edgeFinset \ toDel).card + toDel.card := by
        calc
          Gp.edgeFinset.card ≤ (Gp.edgeFinset \ toDel ∪ toDel).card :=
            Finset.card_le_card (fun e he => by
              by_cases h : e ∈ toDel
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨he, h⟩))
          _ ≤ (Gp.edgeFinset \ toDel).card + toDel.card := Finset.card_union_le _ _
      have hsubR : (Gp.edgeFinset.card : ℝ) ≤
          ((Gp.edgeFinset \ toDel).card : ℝ) + (toDel.card : ℝ) := by
        exact_mod_cast hsub
      linarith
    have hdelR : (toDel.card : ℝ) ≤ (bad.card : ℝ) + (hi.card : ℝ) := by
      exact_mod_cast hdel_card
    linarith
  · intro C hC hCsub
    have hCsub_p : C ⊆ Gp.edgeFinset := by
      intro e he
      have he' : e ∈ Gp.edgeFinset \ toDel := hedge_eq ▸ hCsub he
      exact (Finset.mem_sdiff.1 he').1
    have hCbad : C ∈ bad := Finset.mem_filter.2 ⟨hC, hCsub_p⟩
    let e₀ : Sym2 V := Classical.choose (h𝒞_ne C hC)
    have he₀C : e₀ ∈ C := Classical.choose_spec (h𝒞_ne C hC)
    have he₀pick : e₀ ∈ pickBad :=
      Finset.mem_image.2 ⟨⟨C, hCbad⟩, Finset.mem_attach _ _, rfl⟩
    have he₀del : e₀ ∈ toDel := Finset.mem_union_left hi he₀pick
    have he₀G' : e₀ ∈ Gp.edgeFinset \ toDel := hedge_eq ▸ hCsub he₀C
    exact (Finset.mem_sdiff.1 he₀G').2 he₀del
  · intro v
    by_cases hdeg : Gp.degree v ≤ Δ
    · exact le_trans (SimpleGraph.degree_le_of_le hG'_le_Gp) hdeg
    · have hgt : Δ < Gp.degree v := not_le.1 hdeg
      have hzero : G'.degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hadj' : G'.Adj v u := (SimpleGraph.mem_neighborFinset G' v u).1 hu
        have he_mem : s(v, u) ∈ Gp.edgeFinset \ toDel :=
          hedge_eq ▸ SimpleGraph.mem_edgeFinset.2 hadj'
        have hGp_adj : Gp.Adj v u := SimpleGraph.mem_edgeFinset.1 (Finset.mem_sdiff.1 he_mem).1
        have hnot_del : s(v, u) ∉ toDel := (Finset.mem_sdiff.1 he_mem).2
        have hhi : s(v, u) ∈ hi := by
          refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 hGp_adj, ?_⟩
          exact ⟨v, Sym2.mem_mk_left v u, hgt⟩
        exact hnot_del (Finset.mem_union_right pickBad hhi)
      omega

/-- Explicit-sum corollary of `exists_pruned_subgraph_from_expectations`, expanding
`E[|E_p|] = p |E(G)|` and `E[|bad(E_p)|] = ∑_{C ∈ 𝒞} p^|C|`. -/
theorem exists_pruned_subgraph_from_expectations_explicit
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (𝒞 : Finset (Finset (Sym2 V))) (h𝒞_sub : ∀ C ∈ 𝒞, C ⊆ G.edgeFinset)
    (h𝒞_ne : ∀ C ∈ 𝒞, C.Nonempty)
    (Δ : ℕ) {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hexp : m ≤ p * (G.edgeFinset.card : ℝ) - (∑ C ∈ 𝒞, p ^ C.card) -
      bernoulliExp p (fun ω : G.edgeFinset → Bool => ((highDegSampledEdges G Δ ω).card : ℝ))) :
    ∃ G' : SimpleGraph V, ∃ (_ : DecidableRel G'.Adj),
      G' ≤ G ∧
      m ≤ (G'.edgeFinset.card : ℝ) ∧
      (∀ C ∈ 𝒞, ¬ (C ⊆ G'.edgeFinset)) ∧
      (∀ v : V, G'.degree v ≤ Δ) := by
  refine exists_pruned_subgraph_from_expectations G 𝒞 h𝒞_ne Δ hp0 hp1 ?_
  unfold survivingBadSets
  rw [bernoulliExp_sub, bernoulliExp_sub, expected_edge_count,
    expected_short_cycle_count G p 𝒞 h𝒞_sub]
  exact hexp

end GraphBernoulliSampling

/-! ### 2. Konig Matching Decomposition and Bipartite `j`-Regular Subgraphs via Hall -/

section BipartiteRegularMatchings

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Double counting for bipartite graphs: the sum of left degrees equals the sum of right degrees. -/
theorem bipartite_sum_left_degrees_eq_sum_right_degrees
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) :
    (∑ u ∈ Finset.univ.filter (· ∈ L), G.degree u) =
      ∑ v ∈ Finset.univ.filter (· ∈ R), G.degree v := by
  have hL : (∑ u ∈ Finset.univ.filter (· ∈ L), G.degree u) =
      ∑ u ∈ Finset.univ.filter (· ∈ L),
        ∑ v ∈ Finset.univ.filter (· ∈ R), if G.Adj u v then 1 else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have huL : u ∈ L := (Finset.mem_filter.1 hu).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huv => ⟨hbip.adj_mem_right_of_mem_left huv huL, huv⟩, fun h => h.2⟩
  have hR : (∑ v ∈ Finset.univ.filter (· ∈ R), G.degree v) =
      ∑ v ∈ Finset.univ.filter (· ∈ R),
        ∑ u ∈ Finset.univ.filter (· ∈ L), if G.Adj u v then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvR : v ∈ R := (Finset.mem_filter.1 hv).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hvu => ⟨hbip.adj_mem_left_of_mem_right hvu hvR, hvu.symm⟩, fun h => h.2.symm⟩
  rw [hL, hR, Finset.sum_comm]

omit [DecidableEq V] in
/-- Exact edge count of a bipartite graph equals the sum of degrees on the left part. -/
theorem bipartite_card_edges_eq_sum_left
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) :
    G.edgeFinset.card = ∑ u ∈ Finset.univ.filter (· ∈ L), G.degree u := by
  have htwice := G.sum_degrees_eq_twice_card_edges
  have hsplit : (∑ v : V, G.degree v) =
      (∑ u ∈ Finset.univ.filter (· ∈ L), G.degree u) +
      (∑ v ∈ Finset.univ.filter (· ∈ R), G.degree v) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
    congr 2
    ext v
    simp [hbip.mem_right_iff_not_mem_left]
  rw [hsplit, ← bipartite_sum_left_degrees_eq_sum_right_degrees hbip] at htwice
  omega

omit [DecidableEq V] in
/-- Exact edge count of a bipartite graph equals the sum of degrees on the right part. -/
theorem bipartite_card_edges_eq_sum_right
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) :
    G.edgeFinset.card = ∑ v ∈ Finset.univ.filter (· ∈ R), G.degree v := by
  rw [bipartite_card_edges_eq_sum_left hbip,
    bipartite_sum_left_degrees_eq_sum_right_degrees hbip]

omit [DecidableEq V] in
/-- A `d`-regular bipartite graph with `d > 0` has equal part sizes `|L| = |R|`. -/
theorem bipartite_regular_card_left_eq_card_right
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    (Finset.univ.filter (· ∈ L)).card = (Finset.univ.filter (· ∈ R)).card := by
  have hsum := bipartite_sum_left_degrees_eq_sum_right_degrees hbip
  have hL : (∑ u ∈ Finset.univ.filter (· ∈ L), G.degree u) =
      (Finset.univ.filter (· ∈ L)).card * d := by
    simp [hreg.degree_eq]
  have hR : (∑ v ∈ Finset.univ.filter (· ∈ R), G.degree v) =
      (Finset.univ.filter (· ∈ R)).card * d := by
    simp [hreg.degree_eq]
  rw [hL, hR] at hsum
  exact Nat.eq_of_mul_eq_mul_right hd hsum

/-- Every finite `d`-regular bipartite graph with `d > 0` contains a perfect matching
(a 1-regular spanning subgraph `M ≤ G`), proved via Hall's Marriage Theorem. -/
theorem exists_perfect_matching_of_bipartite_regular
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    ∃ M : SimpleGraph V, ∃ (_ : DecidableRel M.Adj),
      M ≤ G ∧ M.IsRegularOfDegree 1 := by
  classical
  let Lfin : Finset V := Finset.univ.filter (· ∈ L)
  let Rfin : Finset V := Finset.univ.filter (· ∈ R)
  have hcard_eq : Lfin.card = Rfin.card :=
    bipartite_regular_card_left_eq_card_right hbip hd hreg
  let t : {u : V // u ∈ Lfin} → Finset V := fun u => G.neighborFinset u.1
  have hhall : ∀ s : Finset {u : V // u ∈ Lfin}, s.card ≤ (s.biUnion t).card := by
    intro s
    let T : Finset V := s.biUnion t
    have hmul : s.card * d ≤ T.card * d := by
      have hleft : s.card * d =
          ∑ u ∈ s, ∑ v ∈ T, if G.Adj u.1 v then 1 else 0 := by
        calc
          s.card * d = ∑ u ∈ s, G.degree u.1 := by simp [hreg.degree_eq]
          _ = ∑ u ∈ s, ∑ v ∈ T, if G.Adj u.1 v then 1 else 0 := by
                refine Finset.sum_congr rfl fun u hu => ?_
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
                congr 1
                ext v
                simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
                constructor
                · intro huv
                  refine ⟨Finset.mem_biUnion.2 ⟨u, hu, ?_⟩, huv⟩
                  exact (SimpleGraph.mem_neighborFinset G u.1 v).2 huv
                · exact fun h => h.2
      have hright : (∑ v ∈ T, ∑ u ∈ s, if G.Adj u.1 v then 1 else 0) ≤ T.card * d := by
        calc
          (∑ v ∈ T, ∑ u ∈ s, if G.Adj u.1 v then 1 else 0)
              ≤ ∑ v ∈ T, G.degree v := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
                have hsub : (s.filter (fun u : {u : V // u ∈ Lfin} => G.Adj u.1 v)).image Subtype.val ⊆
                    G.neighborFinset v := by
                  intro x hx
                  rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
                  exact (SimpleGraph.mem_neighborFinset G v u.1).2 (Finset.mem_filter.1 hu).2.symm
                calc
                  (s.filter (fun u : {u : V // u ∈ Lfin} => G.Adj u.1 v)).card
                      = ((s.filter (fun u : {u : V // u ∈ Lfin} => G.Adj u.1 v)).image Subtype.val).card :=
                        (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
          _ = T.card * d := by simp [hreg.degree_eq]
      rw [hleft, Finset.sum_comm]
      exact hright
    exact Nat.le_of_mul_le_mul_right hmul hd
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hhall with
    ⟨f, hfinj, hfmem⟩
  have hf_adj : ∀ u : {u : V // u ∈ Lfin}, G.Adj u.1 (f u) := fun u =>
    (SimpleGraph.mem_neighborFinset G u.1 (f u)).1 (hfmem u)
  have hf_R : ∀ u : {u : V // u ∈ Lfin}, f u ∈ Rfin := fun u => by
    have huL : u.1 ∈ L := (Finset.mem_filter.1 u.2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbip.adj_mem_right_of_mem_left (hf_adj u) huL⟩
  have himg_eq : Finset.univ.image f = Rfin := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rcases Finset.mem_image.1 hv with ⟨u, _, rfl⟩
      exact hf_R u
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hcard_eq]
  have hf_surj : ∀ v ∈ Rfin, ∃ u : {u : V // u ∈ Lfin}, f u = v := fun v hv => by
    have hv' : v ∈ Finset.univ.image f := himg_eq ▸ hv
    rcases Finset.mem_image.1 hv' with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  let M : SimpleGraph V :=
    { Adj := fun x y => (∃ hx : x ∈ Lfin, f ⟨x, hx⟩ = y) ∨ (∃ hy : y ∈ Lfin, f ⟨y, hy⟩ = x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hx, hfx⟩ | ⟨hx, hfx⟩
        · have hxL : x ∈ L := (Finset.mem_filter.1 hx).2
          have hxR : x ∈ R := by
            have := (Finset.mem_filter.1 (hf_R ⟨x, hx⟩)).2
            rwa [hfx] at this
          exact hbip.not_mem_right_of_mem_left hxL hxR
        · have hxL : x ∈ L := (Finset.mem_filter.1 hx).2
          have hxR : x ∈ R := by
            have := (Finset.mem_filter.1 (hf_R ⟨x, hx⟩)).2
            rwa [hfx] at this
          exact hbip.not_mem_right_of_mem_left hxL hxR⟩ }
  refine ⟨M, inferInstance, ?_, ?_⟩
  · intro x y hxy
    rcases hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hf_adj ⟨x, hx⟩
    · exact (hf_adj ⟨y, hy⟩).symm
  · intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases hbip.mem_left_or_right x with hxL | hxR
    · have hxLfin : x ∈ Lfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxL⟩
      have hnb : M.neighborFinset x = {f ⟨x, hxLfin⟩} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro (⟨hx', hfx⟩ | ⟨hy, hfy⟩)
          · exact hfx.symm
          · have hxR : x ∈ R := by
              have := (Finset.mem_filter.1 (hf_R ⟨y, hy⟩)).2
              rwa [hfy] at this
            exact False.elim (hbip.not_mem_right_of_mem_left hxL hxR)
        · rintro rfl
          exact Or.inl ⟨hxLfin, rfl⟩
      rw [hnb, Finset.card_singleton]
    · have hxRfin : x ∈ Rfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxR⟩
      have hxNotL : x ∉ Lfin := fun h => hbip.not_mem_left_of_mem_right hxR (Finset.mem_filter.1 h).2
      rcases hf_surj x hxRfin with ⟨u, hfu⟩
      have hnb : M.neighborFinset x = {u.1} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro (⟨hx', _⟩ | ⟨hy, hfy⟩)
          · exact False.elim (hxNotL hx')
          · have heq : (⟨y, hy⟩ : {z : V // z ∈ Lfin}) = u := hfinj (hfy.trans hfu.symm)
            exact congrArg Subtype.val heq
        · rintro rfl
          exact Or.inr ⟨u.2, hfu⟩
      rw [hnb, Finset.card_singleton]

/-- Degree of the edge-difference graph `G \ H` when `H ≤ G`. -/
lemma degree_sdiff_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H ≤ G) (v : V) :
    (G \ H).degree v = G.degree v - H.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (G \ H).neighborFinset v = G.neighborFinset v \ H.neighborFinset v := by
    ext u
    simp
  have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun u hu =>
    (SimpleGraph.mem_neighborFinset G v u).2 (hle ((SimpleGraph.mem_neighborFinset H v u).1 hu))
  rw [hnb, Finset.card_sdiff_of_subset hsub]

/-- Degree of the union of two edge-disjoint graphs equals the sum of their degrees. -/
lemma degree_sup_of_disjoint {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdisj : Disjoint G₁ G₂) (v : V) :
    (G₁ ⊔ G₂).degree v = G₁.degree v + G₂.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (G₁ ⊔ G₂).neighborFinset v = G₁.neighborFinset v ∪ G₂.neighborFinset v := by
    ext u
    simp
  have hdj : Disjoint (G₁.neighborFinset v) (G₂.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 : G₁.Adj v u := (SimpleGraph.mem_neighborFinset G₁ v u).1 hu1
    have h2 : G₂.Adj v u := (SimpleGraph.mem_neighborFinset G₂ v u).1 hu2
    have hinf : (G₁ ⊓ G₂).Adj v u := ⟨h1, h2⟩
    have hbot : G₁ ⊓ G₂ = ⊥ := disjoint_iff.1 hdisj
    rw [hbot] at hinf
    exact hinf
  rw [hnb, Finset.card_union_of_disjoint hdj]

/-- Konig's `d`-factor decomposition: every finite `d`-regular bipartite graph decomposes into
`d` pairwise edge-disjoint perfect matchings (1-regular spanning subgraphs) partitioning `E(G)`. -/
theorem konig_matching_decomposition
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] :
    ∀ (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      BipartiteParts G L R → G.IsRegularOfDegree d →
      ∃ M : Fin d → SimpleGraph V,
        (∀ i : Fin d, ∃ (_ : DecidableRel (M i).Adj), (M i).IsRegularOfDegree 1) ∧
        (∀ i j : Fin d, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ u v : V, G.Adj u v ↔ ∃ i : Fin d, (M i).Adj u v) := by
  intro d
  induction d with
  | zero =>
    intro G _ _ hreg
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro u v
    constructor
    · intro huv
      have hdeg0 : G.degree u = 0 := hreg.degree_eq u
      have hmem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).2 huv
      have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.2 ⟨v, hmem⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg0] at hpos
      exact False.elim (Nat.not_lt_zero 0 hpos)
    · rintro ⟨i, _⟩
      exact i.elim0
  | succ d ih =>
    intro G _ hbip hreg
    classical
    rcases exists_perfect_matching_of_bipartite_regular hbip (Nat.succ_pos d) hreg with
      ⟨M₀, instM₀, hM₀le, hM₀reg⟩
    let G' : SimpleGraph V := G \ M₀
    have hbip' : BipartiteParts G' L R := hbip.mono sdiff_le
    have hreg' : G'.IsRegularOfDegree d := by
      intro v
      have hsub := degree_sdiff_of_le (G := G) (H := M₀) hM₀le v
      rw [hreg.degree_eq v, hM₀reg.degree_eq v] at hsub
      simpa [G'] using hsub
    rcases ih G' hbip' hreg' with ⟨M', hM'reg, hM'disj, hM'part⟩
    let M : Fin (d + 1) → SimpleGraph V := Fin.cons M₀ M'
    have hM'le : ∀ i : Fin d, M' i ≤ G' := fun i u v huv => (hM'part u v).2 ⟨i, huv⟩
    refine ⟨M, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨instM₀, hM₀reg⟩
      · intro j
        exact hM'reg j
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => False.elim (h rfl)) (fun j' _ => ?_) j
        show Disjoint M₀ (M' j')
        exact Disjoint.mono_right (hM'le j') disjoint_sdiff_self_right
      · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
        · show Disjoint (M' i') M₀
          exact (Disjoint.mono_right (hM'le i') disjoint_sdiff_self_right).symm
        · have hne : i' ≠ j' := fun hEq => h (congrArg Fin.succ hEq)
          exact hM'disj i' j' hne
    · intro u v
      constructor
      · intro huv
        by_cases h0 : M₀.Adj u v
        · exact ⟨0, h0⟩
        · have huv' : G'.Adj u v := ⟨huv, h0⟩
          rcases (hM'part u v).1 huv' with ⟨j, hj⟩
          exact ⟨j.succ, hj⟩
      · rintro ⟨i, hi⟩
        refine Fin.cases (fun h0 => hM₀le h0) (fun j hj => ?_) i hi
        exact (sdiff_le : G' ≤ G) ((hM'part u v).2 ⟨j, hj⟩)

/-- Union of a subset `I` of pairwise edge-disjoint 1-regular graphs is `|I|`-regular. -/
private lemma union_matchings_isRegular
    {d : ℕ} (M : Fin d → SimpleGraph V)
    (hreg : ∀ i : Fin d, ∃ (_ : DecidableRel (M i).Adj), (M i).IsRegularOfDegree 1)
    (hdisj : ∀ i j : Fin d, i ≠ j → Disjoint (M i) (M j))
    (I : Finset (Fin d)) :
    ∃ (_ : DecidableRel (I.sup M).Adj), (I.sup M).IsRegularOfDegree I.card := by
  classical
  induction I using Finset.induction with
  | empty =>
    refine ⟨inferInstance, ?_⟩
    intro v
    simp
  | @insert a s ha ih =>
    rcases ih with ⟨instS, hsreg⟩
    rcases hreg a with ⟨instA, hareg⟩
    have hdj : Disjoint (M a) (s.sup M) := by
      rw [Finset.disjoint_sup_right]
      intro b hb
      exact hdisj a b (fun hEq => ha (hEq ▸ hb))
    refine ⟨inferInstance, ?_⟩
    intro v
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    have hdeg := degree_sup_of_disjoint (G₁ := M a) (G₂ := s.sup M) hdj v
    rw [hareg.degree_eq v, hsreg.degree_eq v, Nat.add_comm] at hdeg
    convert hdeg

/-- Bipartite `j`-regular spanning subgraph criterion: every finite `d`-regular bipartite graph
contains a `j`-regular spanning subgraph for every `j ≤ d`. -/
theorem bipartite_regular_subgraph_of_balanced_degrees
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {d j : ℕ} (hjd : j ≤ d) (hreg : G.IsRegularOfDegree d) :
    ∃ H : SimpleGraph V, ∃ (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.IsRegularOfDegree j := by
  classical
  rcases konig_matching_decomposition d G hbip hreg with ⟨M, hMreg, hMdisj, hMpart⟩
  let I : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.1 < j)
  have hIcard : I.card = j := by
    have hbij : I = (Finset.range j).attach.image (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.1 k.2) hjd⟩) := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hi
        exact ⟨i.1, Finset.mem_range.2 hi, Fin.ext rfl⟩
      · rintro ⟨k, hk, hEq⟩
        have : i.1 = k := congrArg Fin.val hEq.symm
        rw [this]
        exact Finset.mem_range.1 hk
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  rcases union_matchings_isRegular M hMreg hMdisj I with ⟨instH, hHreg⟩
  refine ⟨I.sup M, instH, ?_, ?_⟩
  · refine Finset.sup_le fun i _ u v huv => ?_
    exact (hMpart u v).2 ⟨i, huv⟩
  · rwa [hIcard] at hHreg

/-- Splitting a `d`-regular bipartite graph into two edge-disjoint regular spanning subgraphs
of degrees `j₁` and `j₂` whenever `j₁ + j₂ ≤ d`. -/
theorem bipartite_two_disjoint_regular_subgraphs
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {d j₁ j₂ : ℕ} (hj : j₁ + j₂ ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    ∃ H₁ H₂ : SimpleGraph V, ∃ (_ : DecidableRel H₁.Adj) (_ : DecidableRel H₂.Adj),
      H₁ ≤ G ∧ H₂ ≤ G ∧ Disjoint H₁ H₂ ∧
      H₁.IsRegularOfDegree j₁ ∧ H₂.IsRegularOfDegree j₂ := by
  classical
  rcases bipartite_regular_subgraph_of_balanced_degrees hbip (le_trans (Nat.le_add_right j₁ j₂) hj)
    hreg with ⟨H₁, inst₁, hH₁le, hH₁reg⟩
  let G' : SimpleGraph V := G \ H₁
  have hbip' : BipartiteParts G' L R := hbip.mono sdiff_le
  have hreg' : G'.IsRegularOfDegree (d - j₁) := by
    intro v
    have hsub := degree_sdiff_of_le hH₁le v
    rw [hreg.degree_eq v, hH₁reg.degree_eq v] at hsub
    simpa [G'] using hsub
  have hj₂ : j₂ ≤ d - j₁ := by omega
  rcases bipartite_regular_subgraph_of_balanced_degrees hbip' hj₂ hreg' with
    ⟨H₂, inst₂, hH₂le, hH₂reg⟩
  refine ⟨H₁, H₂, inst₁, inst₂, hH₁le, le_trans hH₂le sdiff_le, ?_, hH₁reg, hH₂reg⟩
  exact Disjoint.mono_right hH₂le disjoint_sdiff_self_right

/-- Konig's proper `d`-edge-coloring of any finite `d`-regular bipartite graph:
distinct edges sharing an endpoint receive distinct colors in `Fin d`. -/
theorem konig_edge_coloring
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ∃ c : G.edgeFinset → Fin d,
      ∀ ⦃u v w : V⦄ (huv : G.Adj u v) (huw : G.Adj u w),
        v ≠ w →
        c ⟨s(u, v), G.mem_edgeFinset.2 huv⟩ ≠ c ⟨s(u, w), G.mem_edgeFinset.2 huw⟩ := by
  classical
  rcases konig_matching_decomposition d G hbip hreg with ⟨M, hMreg, _, hMpart⟩
  have hex : ∀ e : G.edgeFinset, ∃ i : Fin d, e.1 ∈ (M i).edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      rcases (hMpart u v).1 huv with ⟨i, hi⟩
      exact ⟨i, hi⟩
  refine ⟨fun e => Classical.choose (hex e), ?_⟩
  intro u v w huv huw hvw hcol
  let i : Fin d := Classical.choose (hex ⟨s(u, v), G.mem_edgeFinset.2 huv⟩)
  have hiv : (M i).Adj u v := Classical.choose_spec (hex ⟨s(u, v), G.mem_edgeFinset.2 huv⟩)
  have hiw : (M i).Adj u w := by
    have hspec := Classical.choose_spec (hex ⟨s(u, w), G.mem_edgeFinset.2 huw⟩)
    have hiEq : Classical.choose (hex ⟨s(u, w), G.mem_edgeFinset.2 huw⟩) = i := hcol.symm
    rw [hiEq] at hspec
    exact hspec
  rcases hMreg i with ⟨instMi, hMireg⟩
  have hcard1 : ((M i).neighborFinset u).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hMireg.degree_eq u]
  have hv_mem : v ∈ (M i).neighborFinset u := (SimpleGraph.mem_neighborFinset (M i) u v).2 hiv
  have hw_mem : w ∈ (M i).neighborFinset u := (SimpleGraph.mem_neighborFinset (M i) u w).2 hiw
  have htwo : ({v, w} : Finset V).card ≤ ((M i).neighborFinset u).card := by
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hv_mem
    · rw [Finset.mem_singleton.1 hx']
      exact hw_mem
  rw [Finset.card_pair hvw, hcard1] at htwo
  omega

end BipartiteRegularMatchings

/-! ### 3. Janzer-Sudakov (2023) Density Cleaning and Regularization Helpers (E3 Core) -/

section JanzerSudakovHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Exact `|L| / |R|` ratio bounds and average-degree bounds for a bipartite graph whose left
and right degrees lie in dyadic bands `[d_L, 2 d_L]` and `[d_R, 2 d_R]` with `d_L ≤ d_R`
(core counting lemma of Janzer-Sudakov Theorem 5.3). -/
theorem bipartite_ratio_bounds_of_dyadic_degrees
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R)
    {dL dR c : ℝ} (hdL : 0 < dL) (hdLR : dL ≤ dR)
    (hL : ∀ u ∈ Finset.univ.filter (· ∈ L),
      dL ≤ (G.degree u : ℝ) ∧ (G.degree u : ℝ) ≤ 2 * dL)
    (hR : ∀ v ∈ Finset.univ.filter (· ∈ R),
      dR ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ 2 * dR)
    (hdens : c * (((Finset.univ.filter (· ∈ L)).card : ℝ) +
      ((Finset.univ.filter (· ∈ R)).card : ℝ)) ≤ (G.edgeFinset.card : ℝ)) :
    let nL : ℝ := (Finset.univ.filter (· ∈ L)).card
    let nR : ℝ := (Finset.univ.filter (· ∈ R)).card
    (dR * nR ≤ 2 * dL * nL ∧ dL * nL ≤ 2 * dR * nR) ∧
    (0 < nR → dR / (2 * dL) ≤ nL / nR ∧ nL / nR ≤ 2 * dR / dL) ∧
    (0 < nL → c / 2 ≤ dL ∧ (2 / 3 : ℝ) * dL ≤ avgDegree G ∧ avgDegree G ≤ 4 * dL) ∧
    (0 < nL → ∀ lam : ℝ, 1 ≤ lam → dR ≤ lam * dL →
      IsAlmostRegular G (max (2 * c) ((2 / 3 : ℝ) * dL)) (3 * lam)) := by
  let Lfin : Finset V := Finset.univ.filter (· ∈ L)
  let Rfin : Finset V := Finset.univ.filter (· ∈ R)
  let nL : ℝ := Lfin.card
  let nR : ℝ := Rfin.card
  have hcard_sum : (Fintype.card V : ℝ) = nL + nR := by
    have hnat : Fintype.card V = Lfin.card + Rfin.card := by
      have h : Lfin.card + (Finset.univ.filter (fun x : V => x ∉ L)).card = Fintype.card V := by
        simpa [Lfin] using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
          (fun x : V => x ∈ L) (fun _ => (1 : ℕ))
      have hcomp : Finset.univ.filter (fun x : V => x ∉ L) = Rfin := by
        ext x
        simp [Rfin, hbip.mem_right_iff_not_mem_left]
      rw [hcomp] at h
      exact h.symm
    change (Fintype.card V : ℝ) = (Lfin.card : ℝ) + (Rfin.card : ℝ)
    exact_mod_cast hnat
  have hEL_lo : dL * nL ≤ (G.edgeFinset.card : ℝ) := by
    rw [bipartite_card_edges_eq_sum_left hbip, Nat.cast_sum]
    calc
      dL * nL = ∑ _u ∈ Lfin, dL := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ Lfin, (G.degree u : ℝ) := Finset.sum_le_sum fun u hu => (hL u hu).1
  have hEL_hi : (G.edgeFinset.card : ℝ) ≤ 2 * dL * nL := by
    rw [bipartite_card_edges_eq_sum_left hbip, Nat.cast_sum]
    calc
      ∑ u ∈ Lfin, (G.degree u : ℝ) ≤ ∑ _u ∈ Lfin, (2 * dL) :=
        Finset.sum_le_sum fun u hu => (hL u hu).2
      _ = 2 * dL * nL := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hER_lo : dR * nR ≤ (G.edgeFinset.card : ℝ) := by
    rw [bipartite_card_edges_eq_sum_right hbip, Nat.cast_sum]
    calc
      dR * nR = ∑ _v ∈ Rfin, dR := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Rfin, (G.degree v : ℝ) := Finset.sum_le_sum fun v hv => (hR v hv).1
  have hER_hi : (G.edgeFinset.card : ℝ) ≤ 2 * dR * nR := by
    rw [bipartite_card_edges_eq_sum_right hbip, Nat.cast_sum]
    calc
      ∑ v ∈ Rfin, (G.degree v : ℝ) ≤ ∑ _v ∈ Rfin, (2 * dR) :=
        Finset.sum_le_sum fun v hv => (hR v hv).2
      _ = 2 * dR * nR := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcross1 : dR * nR ≤ 2 * dL * nL := le_trans hER_lo hEL_hi
  have hcross2 : dL * nL ≤ 2 * dR * nR := le_trans hEL_lo hER_hi
  have hnL_nonneg : 0 ≤ nL := Nat.cast_nonneg _
  have hnR_nonneg : 0 ≤ nR := Nat.cast_nonneg _
  have hpart1 : dR * nR ≤ 2 * dL * nL ∧ dL * nL ≤ 2 * dR * nR := ⟨hcross1, hcross2⟩
  have hpart2 : 0 < nR → dR / (2 * dL) ≤ nL / nR ∧ nL / nR ≤ 2 * dR / dL := by
    intro hnR
    constructor
    · rw [div_le_div_iff₀ (by linarith) hnR]
      linarith
    · rw [div_le_div_iff₀ hnR hdL]
      linarith
  have hpart3 : 0 < nL → c / 2 ≤ dL ∧ (2 / 3 : ℝ) * dL ≤ avgDegree G ∧ avgDegree G ≤ 4 * dL := by
    intro hnL
    have hnR_le : nR ≤ 2 * nL := by
      have : dR * nR ≤ dR * (2 * nL) := by nlinarith
      nlinarith
    have hV_pos : 0 < (Fintype.card V : ℝ) := by linarith
    have hV_le : (Fintype.card V : ℝ) ≤ 3 * nL := by linarith
    have hc_le : c / 2 ≤ dL := by
      have h1 : c * nL ≤ 2 * dL * nL := by nlinarith
      nlinarith
    have havg_lo : (2 / 3 : ℝ) * dL ≤ avgDegree G := by
      rw [avgDegree_eq_two_mul_card_edges, le_div_iff₀ hV_pos]
      nlinarith
    have havg_hi : avgDegree G ≤ 4 * dL := by
      rw [avgDegree_eq_two_mul_card_edges, div_le_iff₀ hV_pos]
      nlinarith
    exact ⟨hc_le, havg_lo, havg_hi⟩
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro hnL lam hlam hdRlam
  rcases hpart3 hnL with ⟨_, havg_lo, _⟩
  have hV_pos : 0 < (Fintype.card V : ℝ) := by linarith
  have havg_c : 2 * c ≤ avgDegree G := by
    rw [avgDegree_eq_two_mul_card_edges, le_div_iff₀ hV_pos]
    rw [hcard_sum]
    linarith
  refine ⟨max_le havg_c havg_lo, ?_⟩
  intro v
  rcases hbip.mem_left_or_right v with hvL | hvR
  · have hv := (hL v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvL⟩)).2
    nlinarith
  · have hv := (hR v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvR⟩)).2
    nlinarith

/-- Probability that two distinct vertices `u ≠ v` receive different Boolean labels under
uniform `Bernoulli(1/2)` vertex bipartitioning is `1 / 2`. -/
private lemma bernoulliExp_ne_half {u v : V} (huv : u ≠ v) :
    bernoulliExp (1 / 2 : ℝ) (fun ω : V → Bool => if ω u ≠ ω v then (1 : ℝ) else 0) =
      1 / 2 := by
  let g1 : V → Bool → ℝ := fun x b =>
    if x = u then (if b then (1 / 2 : ℝ) else 0)
    else if x = v then (if b then 0 else (1 / 2 : ℝ))
    else (1 / 2 : ℝ)
  let g2 : V → Bool → ℝ := fun x b =>
    if x = u then (if b then 0 else (1 / 2 : ℝ))
    else if x = v then (if b then (1 / 2 : ℝ) else 0)
    else (1 / 2 : ℝ)
  have hprob : ∀ ω : V → Bool,
      bernoulliProb (1 / 2 : ℝ) ω * (if ω u ≠ ω v then (1 : ℝ) else 0) =
        (∏ x : V, g1 x (ω x)) + (∏ x : V, g2 x (ω x)) := by
    intro ω
    have hbase : bernoulliProb (1 / 2 : ℝ) ω = ∏ _x : V, (1 / 2 : ℝ) := by
      unfold bernoulliProb
      refine Finset.prod_congr rfl fun x _ => ?_
      cases ω x <;> norm_num
    cases hu : ω u <;> cases hv : ω v
    · have h1 : (∏ x : V, g1 x (ω x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u) (by simp [g1, hu])
      have h2 : (∏ x : V, g2 x (ω x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g2, huv.symm, hv])
      rw [h1, h2]
      simp
    · have h1 : (∏ x : V, g1 x (ω x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u) (by simp [g1, hu])
      have h2 : (∏ x : V, g2 x (ω x)) = ∏ _x : V, (1 / 2 : ℝ) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hxu : x = u
        · subst hxu
          simp [g2, hu]
        · by_cases hxv : x = v
          · subst hxv
            simp [g2, hxu, hv]
          · simp [g2, hxu, hxv]
      rw [h1, h2, hbase]
      simp
    · have h2 : (∏ x : V, g2 x (ω x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u) (by simp [g2, hu])
      have h1 : (∏ x : V, g1 x (ω x)) = ∏ _x : V, (1 / 2 : ℝ) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hxu : x = u
        · subst hxu
          simp [g1, hu]
        · by_cases hxv : x = v
          · subst hxv
            simp [g1, hxu, hv]
          · simp [g1, hxu, hxv]
      rw [h1, h2, hbase]
      simp
    · have h1 : (∏ x : V, g1 x (ω x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g1, huv.symm, hv])
      have h2 : (∏ x : V, g2 x (ω x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u) (by simp [g2, hu])
      rw [h1, h2]
      simp
  unfold bernoulliExp
  simp_rw [hprob]
  rw [Finset.sum_add_distrib, ← Fintype.prod_sum g1, ← Fintype.prod_sum g2]
  have h1prod : (∏ x : V, ∑ b : Bool, g1 x b) = 1 / 4 := by
    have hval : ∀ x : V, (∑ b : Bool, g1 x b) = if x = u ∨ x = v then (1 / 2 : ℝ) else 1 := by
      intro x
      by_cases hxu : x = u
      · subst hxu
        simp [g1]
      · by_cases hxv : x = v
        · subst hxv
          simp [g1, hxu]
        · simp [g1, hxu, hxv]
    simp_rw [hval]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hfilt : Finset.univ.filter (fun x : V => x = u ∨ x = v) = {u, v} := by
      ext x
      simp
    rw [hfilt, Finset.card_pair huv]
    norm_num
  have h2prod : (∏ x : V, ∑ b : Bool, g2 x b) = 1 / 4 := by
    have hval : ∀ x : V, (∑ b : Bool, g2 x b) = if x = u ∨ x = v then (1 / 2 : ℝ) else 1 := by
      intro x
      by_cases hxu : x = u
      · subst hxu
        simp [g2]
      · by_cases hxv : x = v
        · subst hxv
          simp [g2, hxu]
        · simp [g2, hxu, hxv]
    simp_rw [hval]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hfilt : Finset.univ.filter (fun x : V => x = u ∨ x = v) = {u, v} := by
      ext x
      simp
    rw [hfilt, Finset.card_pair huv]
    norm_num
  rw [h1prod, h2prod]
  norm_num

/-- Maximum-cut bipartite subgraph lemma (Section 3, Labelled neighbourhoods, p. 3):
every finite graph `G` contains a spanning bipartite subgraph `H ≤ G` with at least half
the edges of `G` (`G.edgeFinset.card ≤ 2 * H.edgeFinset.card`). -/
theorem exists_bipartite_subgraph_half_edges
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (L R : Set V)
      (_ : DecidablePred (· ∈ L)) (_ : DecidablePred (· ∈ R)),
      H ≤ G ∧ BipartiteParts H L R ∧ G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  classical
  let cutGraph : (V → Bool) → SimpleGraph V := fun ω =>
    { Adj := fun u v => G.Adj u v ∧ ω u ≠ ω v
      symm := ⟨fun _ _ ⟨h, hne⟩ => ⟨h.symm, hne.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  let crosses : (V → Bool) → Sym2 V → Prop := fun ω e =>
    Sym2.lift ⟨fun u v => ω u ≠ ω v, fun _ _ => propext ne_comm⟩ e
  have hcross_card : ∀ ω : V → Bool,
      ((cutGraph ω).edgeFinset.card : ℝ) =
        ∑ e ∈ G.edgeFinset, if crosses ω e then (1 : ℝ) else 0 := fun ω => by
    have hfilt : (cutGraph ω).edgeFinset = G.edgeFinset.filter (crosses ω) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp [cutGraph, crosses]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rfl
  have hexp : bernoulliExp (1 / 2 : ℝ) (fun ω : V → Bool => ((cutGraph ω).edgeFinset.card : ℝ)) =
      (1 / 2 : ℝ) * (G.edgeFinset.card : ℝ) := by
    simp_rw [hcross_card]
    rw [bernoulliExp_sum]
    have hterm : ∀ e ∈ G.edgeFinset,
        bernoulliExp (1 / 2 : ℝ) (fun ω : V → Bool => if crosses ω e then (1 : ℝ) else 0) =
          1 / 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.1 he)
        have hfun : (fun ω : V → Bool => if crosses ω s(u, v) then (1 : ℝ) else 0) =
            (fun ω : V → Bool => if ω u ≠ ω v then (1 : ℝ) else 0) := by
          funext ω
          by_cases h : ω u ≠ ω v <;> simp [crosses, h]
        rw [hfun]
        exact bernoulliExp_ne_half huv
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rcases exists_ge_bernoulliExp (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hexp.ge with
    ⟨ω, hω⟩
  let L : Set V := {u : V | ω u = true}
  let R : Set V := {u : V | ω u = false}
  refine ⟨cutGraph ω, inferInstance, L, R, inferInstance, inferInstance,
    fun _ _ h => h.1, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro u huL huR
      change ω u = true at huL
      change ω u = false at huR
      rw [huL] at huR
      cases huR
    · ext u
      cases h : ω u <;> simp [L, R, h]
    · intro u v ⟨_, hne⟩
      cases hu : ω u <;> cases hv : ω v
      · exact False.elim (hne (hu.trans hv.symm))
      · exact Or.inr ⟨hu, hv⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact False.elim (hne (hu.trans hv.symm))
  · have h2 : (G.edgeFinset.card : ℝ) ≤ 2 * ((cutGraph ω).edgeFinset.card : ℝ) := by linarith
    exact_mod_cast h2

/-- Deleting one vertex `v ∈ S` from an induced subgraph `G.induce S` reduces the edge count
by exactly the degree of `v` inside `G.induce S`. -/
private lemma induced_card_edges_erase
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card +
        (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
  classical
  let E_S : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)
  let E_S' : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S.erase v)
  let E_v : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => (∀ x ∈ e, x ∈ S) ∧ v ∈ e)
  have hES_card : (G.induce (S : Set V)).edgeFinset.card = E_S.card := by
    have himg : (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) = E_S := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, E_S, Finset.mem_filter]
        constructor
        · rintro ⟨e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ a b =>
            change s(a.1, b.1) = s(x, y) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨he', fun z hz => ?_⟩
              rcases Sym2.mem_iff.1 hz with rfl | rfl
              · exact a.2
              · exact b.2
            · refine ⟨he'.symm, fun z hz => ?_⟩
              rcases Sym2.mem_iff.1 hz with rfl | rfl
              · exact b.2
              · exact a.2
        · rintro ⟨hxy, hmem⟩
          have hx : x ∈ S := hmem x (Sym2.mem_mk_left x y)
          have hy : y ∈ S := hmem y (Sym2.mem_mk_right x y)
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hES'_card : (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card = E_S'.card := by
    have himg :
        (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val) =
          E_S' := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, E_S', Finset.mem_filter]
        constructor
        · rintro ⟨e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ a b =>
            change s(a.1, b.1) = s(x, y) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨he', fun z hz => ?_⟩
              rcases Sym2.mem_iff.1 hz with rfl | rfl
              · exact a.2
              · exact b.2
            · refine ⟨he'.symm, fun z hz => ?_⟩
              rcases Sym2.mem_iff.1 hz with rfl | rfl
              · exact b.2
              · exact a.2
        · rintro ⟨hxy, hmem⟩
          have hx : x ∈ S.erase v := hmem x (Sym2.mem_mk_left x y)
          have hy : y ∈ S.erase v := hmem y (Sym2.mem_mk_right x y)
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hEv_card : (G.induce (S : Set V)).degree ⟨v, hv⟩ = E_v.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let f : {x : V // x ∈ (S : Set V)} → Sym2 V := fun u => s(v, u.1)
    have hfinj : Function.Injective f := by
      intro a b hab
      simp only [f, Sym2.eq_iff] at hab
      rcases hab with ⟨_, hEq⟩ | ⟨h1, h2⟩
      · exact Subtype.ext hEq
      · exact Subtype.ext (h2.trans h1)
    have himg : ((G.induce (S : Set V)).neighborFinset ⟨v, hv⟩).image f = E_v := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, E_v, Finset.mem_filter,
          SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨u, hu, hEq⟩
          simp only [f, Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hu, ⟨fun z hz => ?_, Sym2.mem_mk_left _ _⟩⟩
            rcases Sym2.mem_iff.1 hz with rfl | rfl
            · exact hv
            · exact u.2
          · refine ⟨hu.symm, ⟨fun z hz => ?_, Sym2.mem_mk_right _ _⟩⟩
            rcases Sym2.mem_iff.1 hz with rfl | rfl
            · exact u.2
            · exact hv
        · rintro ⟨hxy, hmem, hvmem⟩
          rcases Sym2.mem_iff.1 hvmem with rfl | rfl
          · have hy : y ∈ S := hmem y (Sym2.mem_mk_right _ _)
            exact ⟨⟨y, hy⟩, hxy, rfl⟩
          · have hx : x ∈ S := hmem x (Sym2.mem_mk_left _ _)
            exact ⟨⟨x, hx⟩, hxy.symm, Sym2.eq_swap⟩
    rw [← himg, Finset.card_image_of_injective _ hfinj]
  have hunion : E_S = E_S' ∪ E_v := by
    ext e
    simp only [E_S, E_S', E_v, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨he, hmem⟩
      by_cases hve : v ∈ e
      · exact Or.inr ⟨he, hmem, hve⟩
      · refine Or.inl ⟨he, fun x hx => ⟨?_, hmem x hx⟩⟩
        intro hxv
        exact hve (hxv ▸ hx)
    · rintro (⟨he, hmem⟩ | ⟨he, hmem, _⟩)
      · exact ⟨he, fun x hx => (hmem x hx).2⟩
      · exact ⟨he, hmem⟩
  have hdisj : Disjoint E_S' E_v := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E_S', E_v, Finset.mem_filter, Finset.mem_erase] at he1 he2
    exact (he1.2 v he2.2.2).1 rfl
  rw [hES_card, hES'_card, hEv_card, hunion, Finset.card_union_of_disjoint hdisj]

/-- Minimum-degree core pruning lemma (Section 3, p. 3 and Janzer-Sudakov Theorem 5.3):
if `k * |V| < |E(G)|`, there exists a nonempty vertex subset `S : Finset V` such that
every vertex of `G.induce S` has degree strictly greater than `k`, and the pruned graph
loses at most `k` edges per deleted vertex (`|E(G)| ≤ |E(G[S])| + k * (|V| - |S|)`). -/
theorem exists_induced_subgraph_min_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hcard : k * Fintype.card V < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧
      G.edgeFinset.card ≤ (G.induce (S : Set V)).edgeFinset.card + k * (Fintype.card V - S.card) ∧
      k * S.card < (G.induce (S : Set V)).edgeFinset.card ∧
      ∀ v : {x : V // x ∈ (S : Set V)}, k < (G.induce (S : Set V)).degree v := by
  classical
  let P : Finset V → Prop := fun S =>
    G.edgeFinset.card ≤ (G.induce (S : Set V)).edgeFinset.card + k * (Fintype.card V - S.card)
  have huniv : P Finset.univ := by
    show G.edgeFinset.card ≤
      (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card +
        k * (Fintype.card V - (Finset.univ : Finset V).card)
    have hEq : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
        G.edgeFinset.card := by
      have himg : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.image
          (Sym2.map Subtype.val) = G.edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
          constructor
          · rintro ⟨e', he', hmap⟩
            induction e' using Sym2.ind with
            | _ a b =>
              change s(a.1, b.1) = s(x, y) at hmap
              rw [Sym2.eq_iff] at hmap
              rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · intro hxy
            exact ⟨s(⟨x, Finset.mem_univ x⟩, ⟨y, Finset.mem_univ y⟩), hxy, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    rw [hEq, Finset.card_univ, Nat.sub_self, mul_zero, add_zero]
  let valid : Finset (Finset V) := Finset.univ.filter P
  have hvalid_ne : valid.Nonempty := ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, huniv⟩⟩
  rcases Finset.exists_min_image valid Finset.card hvalid_ne with ⟨S, hSvalid, hSmin⟩
  have hSP : P S := (Finset.mem_filter.1 hSvalid).2
  have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hS_edges : k * S.card < (G.induce (S : Set V)).edgeFinset.card := by
    have hsum : k * S.card + k * (Fintype.card V - S.card) = k * Fintype.card V := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hS_le_V]
    omega
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have h0 : (G.induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a _ => exact False.elim (Finset.notMem_empty a.1 a.2)
    rw [h0] at hS_edges
    exact Nat.not_lt_zero _ hS_edges
  refine ⟨S, hS_ne, hSP, hS_edges, ?_⟩
  rintro ⟨v, hv⟩
  by_contra hdeg
  have hdeg_le : (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ k := not_lt.1 hdeg
  let S' : Finset V := S.erase v
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
  have hS_pos : 1 ≤ S.card := Finset.card_pos.2 hS_ne
  have herase := induced_card_edges_erase G S hv
  have hS'P : P S' := by
    change G.edgeFinset.card ≤
      (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card + k * (Fintype.card V - S'.card)
    have hdiff : Fintype.card V - S'.card = (Fintype.card V - S.card) + 1 := by omega
    rw [hdiff, Nat.mul_add, Nat.mul_one]
    omega
  have hS'valid : S' ∈ valid := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'P⟩
  have hle : S.card ≤ S'.card := hSmin S' hS'valid
  omega

/-- Combined Section 3 opening step (Labelled neighbourhoods, p. 3):
if `4 * |V| * s ≤ |E(G)|` with `V` nonempty and `1 ≤ s`, then `G` contains a nonempty bipartite
subgraph on some vertex subset `S ⊆ V` with minimum degree at least `s` and strictly more than
`|V| * s` edges. -/
theorem exists_bipartite_min_degree_core_of_edges
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : 1 ≤ s)
    (hedges : 4 * Fintype.card V * s ≤ G.edgeFinset.card) :
    ∃ (S : Finset V) (H : SimpleGraph {x : V // x ∈ (S : Set V)}) (_ : DecidableRel H.Adj)
      (L R : Set {x : V // x ∈ (S : Set V)}),
      S.Nonempty ∧
      H ≤ G.induce (S : Set V) ∧
      BipartiteParts H L R ∧
      Fintype.card V * s < H.edgeFinset.card ∧
      ∀ v : {x : V // x ∈ (S : Set V)}, s ≤ H.degree v := by
  classical
  rcases exists_bipartite_subgraph_half_edges G with
    ⟨B, instB, Lb, Rb, _, _, hBle, hBbip, hBedges⟩
  have hB_ge : 2 * Fintype.card V * s ≤ B.edgeFinset.card := by
    have h4 : 4 * Fintype.card V * s = 2 * (2 * Fintype.card V * s) := by ring
    omega
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  have hk_lt : (s - 1) * Fintype.card V < B.edgeFinset.card := by
    have h1 : (s - 1) * Fintype.card V < s * Fintype.card V :=
      Nat.mul_lt_mul_of_pos_right (by omega) hV_pos
    have h2 : s * Fintype.card V ≤ 2 * Fintype.card V * s := by nlinarith
    omega
  rcases exists_induced_subgraph_min_degree B hk_lt with
    ⟨S, hSne, hSloss, _, hSmindeg⟩
  refine ⟨S, B.induce (S : Set V), inferInstance,
    (Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' Lb,
    (Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' Rb,
    hSne, fun _ _ h => hBle h, hBbip.induce (S : Set V), ?_, ?_⟩
  · have hloss_le : (s - 1) * (Fintype.card V - S.card) ≤ (s - 1) * Fintype.card V :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hstrict : (s - 1) * Fintype.card V + Fintype.card V * s < 2 * Fintype.card V * s := by
      have : (s - 1) * Fintype.card V + Fintype.card V = s * Fintype.card V := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      nlinarith
    omega
  · intro v
    have hv := hSmindeg v
    omega

/-- Dyadic degree-bucketing pigeonhole lemma for bipartite graphs (Janzer-Sudakov Theorem 5.3):
if every vertex `u ∈ L` of a bipartite graph `G` satisfies `1 ≤ deg(u) < 2 ^ K` (`K ≥ 1`),
then some dyadic bucket `L_i = {u ∈ L | 2^i ≤ deg(u) < 2^(i+1)}` (`i : Fin K`) captures
at least `|E(G)| / K` edges of `G`. -/
theorem exists_dyadic_degree_bucket_bipartite
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {K : ℕ} (hK : 1 ≤ K)
    (hdeg_pos : ∀ u ∈ Finset.univ.filter (· ∈ L), 1 ≤ G.degree u)
    (hdeg_lt : ∀ u ∈ Finset.univ.filter (· ∈ L), G.degree u < 2 ^ K) :
    ∃ i : Fin K,
      let Li : Finset V :=
        (Finset.univ.filter (· ∈ L)).filter
          (fun u => 2 ^ (i : ℕ) ≤ G.degree u ∧ G.degree u < 2 ^ ((i : ℕ) + 1))
      G.edgeFinset.card ≤ K * (∑ u ∈ Li, G.degree u) ∧
      ∀ u ∈ Li, 2 ^ (i : ℕ) ≤ G.degree u ∧ G.degree u < 2 ^ ((i : ℕ) + 1) := by
  let Lfin : Finset V := Finset.univ.filter (· ∈ L)
  let bucket : Fin K → Finset V := fun i =>
    Lfin.filter (fun u => 2 ^ (i : ℕ) ≤ G.degree u ∧ G.degree u < 2 ^ ((i : ℕ) + 1))
  have hcover : Lfin = Finset.univ.biUnion bucket := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
    constructor
    · intro hu
      have h1 : 1 ≤ G.degree u := hdeg_pos u hu
      have h2 : G.degree u < 2 ^ K := hdeg_lt u hu
      let idx : ℕ := Nat.log 2 (G.degree u)
      have hidx_lt : idx < K := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).2 h2
      refine ⟨⟨idx, hidx_lt⟩, hu, ?_, ?_⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by omega) (G.degree u)
    · rintro ⟨_, hu, _⟩
      exact hu
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) bucket := by
    intro i _ j _ hij
    change Disjoint (bucket i) (bucket j)
    rw [Finset.disjoint_left]
    intro u hui huj
    have hi := (Finset.mem_filter.1 hui).2
    have hj := (Finset.mem_filter.1 huj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hpow : 2 ^ ((i : ℕ) + 1) ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have hpow : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ (i : ℕ) := Nat.pow_le_pow_right (by omega) hgt
      omega
  have hsum_eq : G.edgeFinset.card = ∑ i : Fin K, ∑ u ∈ bucket i, G.degree u := by
    rw [bipartite_card_edges_eq_sum_left hbip]
    change ∑ u ∈ Lfin, G.degree u = _
    conv_lhs => rw [hcover]
    rw [Finset.sum_biUnion hdisj]
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin K))
      (fun i => ∑ u ∈ bucket i, G.degree u) hne with ⟨i₀, _, hi₀max⟩
  refine ⟨i₀, ?_, fun u hu => (Finset.mem_filter.1 hu).2⟩
  calc
    G.edgeFinset.card = ∑ i : Fin K, ∑ u ∈ bucket i, G.degree u := hsum_eq
    _ ≤ ∑ _i : Fin K, ∑ u ∈ bucket i₀, G.degree u :=
      Finset.sum_le_sum fun i _ => hi₀max i (Finset.mem_univ i)
    _ = K * ∑ u ∈ bucket i₀, G.degree u := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end JanzerSudakovHelpers

end Conjectures.Erdos.P585
