import Mathlib
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.Sec3Regularization
import Conjectures.Erdos.P585.E3AlmostRegCore
import Conjectures.Erdos.P585.E3AlmostRegSampling

namespace Conjectures.Erdos.P585

open Finset

/-!
# External Theorem E3: Janzer-Sudakov Almost-Regular Subgraph Theorem (Completion)

Proves `Spec.Prop_E3` (Theorem 5.3 of Janzer and Sudakov, Forum Math. Pi 2023, for K_{4,4}-free
graphs) with zero sorries, importing `E3AlmostRegCore.lean` and `Sec3Regularization.lean`.
-/

/-- Explicit absolute constants witnessing `Spec.Prop_E3`. -/
def e3Cin : ℝ := 10 ^ 16
noncomputable def e3Cout : ℝ := (1 : ℝ) / 100
def e3Lambda : ℝ := 1280
def e3R0 : ℝ := 4000000

section BridgeAndBasicGraph

lemma bipK44Free_of_spec {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hfree : Spec.IsK44Free G) {A B : Finset V} (hdisj : Disjoint A B) :
    BipK44Free A B G.Adj := by
  intro S hSA hS4 T hTB hT4
  exact hfree S T (Disjoint.mono hSA hTB hdisj) hS4 hT4

lemma bipEdges_univ_eq_twice_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    bipEdges Finset.univ Finset.univ G.Adj = 2 * G.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold bipEdges degL
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

lemma bipEdges_union_left {α β : Type*} [DecidableEq α] {A₁ A₂ : Finset α} {B : Finset β}
    (hdisj : Disjoint A₁ A₂) (adj : α → β → Prop) [DecidableRel adj] :
    bipEdges (A₁ ∪ A₂) B adj = bipEdges A₁ B adj + bipEdges A₂ B adj :=
  Finset.sum_union hdisj

lemma bipEdges_union_right {α β : Type*} [DecidableEq β] {A : Finset α} {B₁ B₂ : Finset β}
    (hdisj : Disjoint B₁ B₂) (adj : α → β → Prop) [DecidableRel adj] :
    bipEdges A (B₁ ∪ B₂) adj = bipEdges A B₁ adj + bipEdges A B₂ adj := by
  rw [bipEdges_eq_sum_degR, bipEdges_eq_sum_degR, bipEdges_eq_sum_degR]
  exact Finset.sum_union hdisj

lemma bipEdges_symm_graph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    bipEdges A B G.Adj = bipEdges B A G.Adj := by
  rw [bipEdges_eq_sum_degR]
  unfold bipEdges degL degR
  refine Finset.sum_congr rfl (fun v _ => ?_)
  congr 1
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩, fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩⟩

lemma bipEdges_union_self {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) :
    bipEdges (A ∪ B) (A ∪ B) G.Adj =
      bipEdges A A G.Adj + bipEdges B B G.Adj + 2 * bipEdges A B G.Adj := by
  rw [bipEdges_union_left hdisj, bipEdges_union_right hdisj, bipEdges_union_right hdisj,
    bipEdges_symm_graph G B A]
  omega

lemma bipEdges_biUnion_left {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
    (I : Finset γ) (f : γ → Finset α)
    (hdisj : Set.PairwiseDisjoint (I : Set γ) f)
    (B : Finset β) (adj : α → β → Prop) [DecidableRel adj] :
    bipEdges (I.biUnion f) B adj = ∑ i ∈ I, bipEdges (f i) B adj :=
  Finset.sum_biUnion hdisj

lemma bipEdges_biUnion_right {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (I : Finset γ) (f : γ → Finset β)
    (hdisj : Set.PairwiseDisjoint (I : Set γ) f)
    (adj : α → β → Prop) [DecidableRel adj] :
    bipEdges A (I.biUnion f) adj = ∑ i ∈ I, bipEdges A (f i) adj := by
  rw [bipEdges_eq_sum_degR, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl (fun i _ => (bipEdges_eq_sum_degR A (f i) adj).symm)

lemma degL_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    degL S G.Adj u ≤ G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold degL
  refine Finset.card_le_card (fun v hv => ?_)
  exact (SimpleGraph.mem_neighborFinset G u v).mpr (Finset.mem_filter.mp hv).2

lemma exists_max_cut_bipEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ A ⊆ S, bipEdges S S G.Adj ≤ 4 * bipEdges A (S \ A) G.Adj := by
  let H : SimpleGraph ↑S := {
    Adj := fun x y => G.Adj x.1 y.1
    symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
    loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩
  }
  let : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))
  obtain ⟨Asub, hcut⟩ := exists_bipartite_half_edges H
  let A : Finset V := Asub.image Subtype.val
  have hA_sub : A ⊆ S := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact x.2
  have hS_edges : 2 * H.edgeFinset.card = bipEdges S S G.Adj := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    unfold bipEdges degL
    rw [← Finset.sum_coe_sort S (fun u => (S.filter (fun v => G.Adj u v)).card)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_filter.mpr ⟨y.2, hy⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro v hv
      obtain ⟨hvS, hadj⟩ := Finset.mem_filter.mp hv
      refine ⟨⟨v, hvS⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj
  have hcut_edges : (cutSubgraph H Asub).edgeFinset.card = bipEdges A (S \ A) G.Adj := by
    have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (cutSubgraph H Asub)
    have hsplit : ∑ x : ↑S, (cutSubgraph H Asub).degree x =
        ∑ x ∈ Asub, (cutSubgraph H Asub).degree x +
          ∑ x ∈ (Finset.univ \ Asub), (cutSubgraph H Asub).degree x := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hdeg_in : ∀ x ∈ Asub, (cutSubgraph H Asub).degree x = degL (S \ A) G.Adj x.1 := by
      intro x hx
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      unfold degL
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases hy with ⟨hadj, ⟨_, hy_nA⟩ | ⟨hx_nA, _⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨y.2, ?_⟩, hadj⟩
          intro hyimg
          obtain ⟨z, hzA, hzEq⟩ := Finset.mem_image.mp hyimg
          have : z = y := Subtype.ext hzEq
          exact hy_nA (this ▸ hzA)
        · exact absurd hx hx_nA
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro v hv
        obtain ⟨hvSA, hadj⟩ := Finset.mem_filter.mp hv
        obtain ⟨hvS, hvnA⟩ := Finset.mem_sdiff.mp hvSA
        refine ⟨⟨v, hvS⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨hadj, Or.inl ⟨hx, ?_⟩⟩
        intro hvAsub
        exact hvnA (Finset.mem_image.mpr ⟨⟨v, hvS⟩, hvAsub, rfl⟩)
    have hdeg_out : ∀ x ∈ Finset.univ \ Asub, (cutSubgraph H Asub).degree x = degR A G.Adj x.1 := by
      intro x hx
      have hx_nA : x ∉ Asub := (Finset.mem_sdiff.mp hx).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      unfold degR
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rcases hy with ⟨hadj, ⟨hxA, _⟩ | ⟨_, hyA⟩⟩
        · exact absurd hxA hx_nA
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hyA, rfl⟩, (G.adj_comm _ _).mp hadj⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro u hu
        obtain ⟨huA, hadj⟩ := Finset.mem_filter.mp hu
        obtain ⟨y, hyAsub, rfl⟩ := Finset.mem_image.mp huA
        refine ⟨y, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨(G.adj_comm _ _).mp hadj, Or.inr ⟨hx_nA, hyAsub⟩⟩
    have hsum1 : ∑ x ∈ Asub, (cutSubgraph H Asub).degree x = bipEdges A (S \ A) G.Adj := by
      unfold bipEdges
      rw [Finset.sum_congr rfl hdeg_in]
      symm
      exact Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
    have hsum2 : ∑ x ∈ Finset.univ \ Asub, (cutSubgraph H Asub).degree x = bipEdges A (S \ A) G.Adj := by
      rw [bipEdges_eq_sum_degR, Finset.sum_congr rfl hdeg_out]
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_sdiff.mpr ⟨x.2, ?_⟩
        intro hximg
        obtain ⟨y, hyA, hyEq⟩ := Finset.mem_image.mp hximg
        exact (Finset.mem_sdiff.mp hx).2 ((Subtype.ext hyEq) ▸ hyA)
      · intro x₁ _ x₂ _ h
        exact Subtype.ext h
      · intro v hv
        obtain ⟨hvS, hvnA⟩ := Finset.mem_sdiff.mp hv
        refine ⟨⟨v, hvS⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        intro hvAsub
        exact hvnA (Finset.mem_image.mpr ⟨⟨v, hvS⟩, hvAsub, rfl⟩)
      · intro _ _
        rfl
    omega
  exact ⟨A, hA_sub, by omega⟩

/-- Bridge from a disjoint bipartite subgraph `(A, B, adj)` of `G` to the exact `Spec.Prop_E3`
existential output. -/
lemma bip_to_spec_result {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (adj : V → V → Prop) [DecidableRel adj]
    (hsub : ∀ u ∈ A, ∀ v ∈ B, adj u v → G.Adj u v)
    (hcard : 0 < A.card + B.card)
    (c_out lam_out R : ℝ)
    (havg : c_out * R / Real.log R ≤
      (2 * (bipEdges A B adj : ℝ)) / ((A.card + B.card : ℕ) : ℝ))
    (hmaxA : ∀ u ∈ A, (degL B adj u : ℝ) ≤
      lam_out * ((2 * (bipEdges A B adj : ℝ)) / ((A.card + B.card : ℕ) : ℝ)))
    (hmaxB : ∀ v ∈ B, (degR A adj v : ℝ) ≤
      lam_out * ((2 * (bipEdges A B adj : ℝ)) / ((A.card + B.card : ℕ) : ℝ))) :
    ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
      (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
      S.Nonempty ∧
      (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
      BipartiteParts H Ls Rs ∧
      let dH : ℝ := 2 * (H.edgeFinset.card : ℝ) / (S.card : ℝ)
      c_out * R / Real.log R ≤ dH ∧
      ∀ u : S, (H.degree u : ℝ) ≤ lam_out * dH := by
  let S : Finset V := A ∪ B
  have hScard : S.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let H : SimpleGraph S := {
    Adj := fun x y => (x.1 ∈ A ∧ y.1 ∈ B ∧ adj x.1 y.1) ∨ (y.1 ∈ A ∧ x.1 ∈ B ∧ adj y.1 x.1)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => by
      rcases h with ⟨hxA, hxB, _⟩ | ⟨hxA, hxB, _⟩
      · exact Finset.disjoint_left.mp hdisj hxA hxB
      · exact Finset.disjoint_left.mp hdisj hxA hxB⟩
  }
  let : DecidableRel H.Adj := fun x y =>
    inferInstanceAs (Decidable
      ((x.1 ∈ A ∧ y.1 ∈ B ∧ adj x.1 y.1) ∨ (y.1 ∈ A ∧ x.1 ∈ B ∧ adj y.1 x.1)))
  let Ls : Set S := {x : S | x.1 ∈ A}
  let Rs : Set S := {x : S | x.1 ∈ B}
  let : DecidablePred (· ∈ Ls) := fun x => inferInstanceAs (Decidable (x.1 ∈ A))
  let : DecidablePred (· ∈ Rs) := fun x => inferInstanceAs (Decidable (x.1 ∈ B))
  have hdegA : ∀ x : S, x.1 ∈ A → H.degree x = degL B adj x.1 := by
    intro x hxA
    have hx_nB : x.1 ∉ B := Finset.disjoint_left.mp hdisj hxA
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold degL
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hy with ⟨_, hyB, hadj⟩ | ⟨_, hxB, _⟩
      · exact Finset.mem_filter.mpr ⟨hyB, hadj⟩
      · exact absurd hxB hx_nB
    · intro y₁ _ y₂ _ heq
      exact Subtype.ext heq
    · intro v hv
      obtain ⟨hvB, hadj⟩ := Finset.mem_filter.mp hv
      refine ⟨⟨v, Finset.mem_union_right A hvB⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inl ⟨hxA, hvB, hadj⟩
  have hdegB : ∀ x : S, x.1 ∈ B → H.degree x = degR A adj x.1 := by
    intro x hxB
    have hx_nA : x.1 ∉ A := Finset.disjoint_right.mp hdisj hxB
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold degR
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases hy with ⟨hxA, _, _⟩ | ⟨hyA, _, hadj⟩
      · exact absurd hxA hx_nA
      · exact Finset.mem_filter.mpr ⟨hyA, hadj⟩
    · intro y₁ _ y₂ _ heq
      exact Subtype.ext heq
    · intro u hu
      obtain ⟨huA, hadj⟩ := Finset.mem_filter.mp hu
      refine ⟨⟨u, Finset.mem_union_left B huA⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inr ⟨huA, hxB, hadj⟩
  have hEdge_eq : H.edgeFinset.card = bipEdges A B adj := by
    have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges H
    let SA : Finset S := Finset.univ.filter (fun x : S => x.1 ∈ A)
    let SB : Finset S := Finset.univ.filter (fun x : S => x.1 ∈ B)
    have hdisjS : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    have hunionS : SA ∪ SB = Finset.univ := by
      ext x
      simp only [SA, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union.mp x.2
    have hsumA : ∑ x ∈ SA, H.degree x = bipEdges A B adj := by
      unfold bipEdges
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq
        exact Subtype.ext heq
      · intro u hu
        refine ⟨⟨u, Finset.mem_union_left B hu⟩, ?_, rfl⟩
        simp [SA, hu]
      · intro x hx
        exact hdegA x (Finset.mem_filter.mp hx).2
    have hsumB : ∑ x ∈ SB, H.degree x = bipEdges A B adj := by
      rw [bipEdges_eq_sum_degR]
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq
        exact Subtype.ext heq
      · intro v hv
        refine ⟨⟨v, Finset.mem_union_right A hv⟩, ?_, rfl⟩
        simp [SB, hv]
      · intro x hx
        exact hdegB x (Finset.mem_filter.mp hx).2
    have hsum_all : ∑ x : S, H.degree x = 2 * bipEdges A B adj := by
      rw [← hunionS, Finset.sum_union hdisjS, hsumA, hsumB]
      omega
    omega
  refine ⟨S, H, inferInstance, Ls, Rs, inferInstance, inferInstance, hSne, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    rcases huv with ⟨huA, hvB, hadj⟩ | ⟨hvA, huB, hadj⟩
    · exact hsub u.1 huA v.1 hvB hadj
    · exact (G.adj_comm _ _).mp (hsub v.1 hvA u.1 huB hadj)
  · refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hxL hxR
      exact Finset.disjoint_left.mp hdisj hxL hxR
    · ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true, Ls, Rs, Set.mem_ofPred_eq]
      exact Finset.mem_union.mp x.2
    · intro u v huv
      rcases huv with ⟨huA, hvB, _⟩ | ⟨hvA, huB, _⟩
      · exact Or.inl ⟨huA, hvB⟩
      · exact Or.inr ⟨huB, hvA⟩
  · rw [hEdge_eq, hScard]
    exact havg
  · intro u
    rw [hEdge_eq, hScard]
    rcases Finset.mem_union.mp u.2 with huA | huB
    · rw [hdegA u huA]
      exact hmaxA u.1 huA
    · rw [hdegB u huB]
      exact hmaxB u.1 huB

end BridgeAndBasicGraph

section Case1LowDegree

/-- Case I (low-degree regime): if `Vlow` has max degree `< 2^(100 r)` and average degree at least
`(e3Cin / 2) * R^2`, then `G` contains a nonempty bipartite `1280`-almost-regular subgraph of
average degree at least `e3Cout * R / Real.log R`. -/
lemma case1_low_degree_almost_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : ℝ) (hR : e3R0 ≤ R) (r : ℕ)
    (hr_ge : 1000 ≤ r) (hr_le1 : (r : ℝ) ≤ 2 * (R / Real.log R)) (hr_leR : (r : ℝ) ≤ R)
    (Vlow : Finset V) (hVlow_ne : Vlow.Nonempty)
    (hVlow_deg : ∀ v ∈ Vlow, (G.degree v : ℝ) < (2 : ℝ) ^ (100 * r))
    (hVlow_avg : (e3Cin / 2) * R ^ 2 * (Vlow.card : ℝ) ≤ (bipEdges Vlow Vlow G.Adj : ℝ)) :
    ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
      (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
      S.Nonempty ∧
      (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
      BipartiteParts H Ls Rs ∧
      let dH : ℝ := 2 * (H.edgeFinset.card : ℝ) / (S.card : ℝ)
      e3Cout * R / Real.log R ≤ dH ∧
      ∀ u : S, (H.degree u : ℝ) ≤ e3Lambda * dH := by
  have hR_pos : 0 < R := by unfold e3R0 at hR; linarith
  have hlogR_gt1 : 1 < Real.log R := by
    have h1 : Real.exp 1 < R := by
      have he := Real.exp_one_lt_d9
      unfold e3R0 at hR
      linarith
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogR_pos : 0 < Real.log R := by linarith
  let nonemptySubs : Finset (Finset V) := Vlow.powerset.filter Finset.Nonempty
  have hVlow_in : Vlow ∈ nonemptySubs :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hVlow_ne⟩
  let dens : Finset V → ℝ := fun T => (bipEdges T T G.Adj : ℝ) / (T.card : ℝ)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image nonemptySubs dens ⟨Vlow, hVlow_in⟩
  have hS_sub : S ⊆ Vlow := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hS_ne : S.Nonempty := (Finset.mem_filter.mp hS_mem).2
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  let dS : ℝ := dens S
  have hdS_ge : (e3Cin / 2) * R ^ 2 ≤ dS := by
    have hVlow_pos : (0 : ℝ) < (Vlow.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hVlow_ne
    have h1 : (e3Cin / 2) * R ^ 2 ≤ dens Vlow := (le_div_iff₀ hVlow_pos).mpr hVlow_avg
    exact le_trans h1 (hS_max Vlow hVlow_in)
  have hdS_pos : 0 < dS := by
    have : 0 < (e3Cin / 2) * R ^ 2 := by unfold e3Cin; positivity
    linarith
  have heS_eq : (bipEdges S S G.Adj : ℝ) = dS * (S.card : ℝ) := by
    dsimp only [dS, dens]
    exact (div_mul_cancel₀ _ (ne_of_gt hS_pos)).symm
  let L : Finset V := S.filter (fun v => 8 * dS < (degL S G.Adj v : ℝ))
  let Rset : Finset V := S.filter (fun v => ¬ 8 * dS < (degL S G.Adj v : ℝ))
  have hdisj_LR : Disjoint L Rset := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion_LR : L ∪ Rset = S := by
    ext v; simp only [L, Rset, Finset.mem_union, Finset.mem_filter]; tauto
  have hL_card : (L.card : ℝ) ≤ (S.card : ℝ) / 8 := by
    have hsumL : (L.card : ℝ) * (8 * dS) ≤ (bipEdges S S G.Adj : ℝ) := by
      calc
        (L.card : ℝ) * (8 * dS) = ∑ _v ∈ L, (8 * dS) := by simp
        _ ≤ ∑ v ∈ L, (degL S G.Adj v : ℝ) :=
          Finset.sum_le_sum (fun v hv => le_of_lt (Finset.mem_filter.mp hv).2)
        _ ≤ ∑ v ∈ S, (degL S G.Adj v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => Nat.cast_nonneg _)
        _ = (bipEdges S S G.Adj : ℝ) := by unfold bipEdges; push_cast; rfl
    rw [heS_eq] at hsumL
    nlinarith only [hsumL, hdS_pos]
  have heL_le : (bipEdges L L G.Adj : ℝ) ≤ (bipEdges S S G.Adj : ℝ) / 8 := by
    by_cases hLne : L.Nonempty
    · have hL_in : L ∈ nonemptySubs :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.filter_subset _ S) hS_sub), hLne⟩
      have hL_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hLne
      have h1 : (bipEdges L L G.Adj : ℝ) / (L.card : ℝ) ≤ dS := hS_max L hL_in
      have h2 : (bipEdges L L G.Adj : ℝ) ≤ dS * (L.card : ℝ) := (div_le_iff₀ hL_pos).mp h1
      rw [heS_eq]
      nlinarith only [h2, hL_card, hdS_pos]
    · rw [Finset.not_nonempty_iff_eq_empty] at hLne
      have h0 : bipEdges L L G.Adj = 0 := by rw [hLne]; rfl
      rw [h0, Nat.cast_zero]
      positivity
  have hsplit_S :
      (bipEdges S S G.Adj : ℝ) =
        (bipEdges L L G.Adj : ℝ) + (bipEdges Rset Rset G.Adj : ℝ) +
          2 * (bipEdges L Rset G.Adj : ℝ) := by
    have hnat := bipEdges_union_self G hdisj_LR
    rw [hunion_LR] at hnat
    exact_mod_cast hnat
  by_cases hRset_heavy : (bipEdges S S G.Adj : ℝ) / 4 ≤ (bipEdges Rset Rset G.Adj : ℝ)
  · obtain ⟨A', hA'sub, hcut⟩ := exists_max_cut_bipEdges G Rset
    let B' : Finset V := Rset \ A'
    have hdisj' : Disjoint A' B' := Finset.disjoint_sdiff
    have hunion' : A' ∪ B' = Rset := Finset.union_sdiff_of_subset hA'sub
    have hcard' : A'.card + B'.card = Rset.card := by
      rw [← Finset.card_union_of_disjoint hdisj', hunion']
    have hRset_card_le : (Rset.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
    have hcut_r : (bipEdges Rset Rset G.Adj : ℝ) ≤ 4 * (bipEdges A' B' G.Adj : ℝ) := by
      exact_mod_cast hcut
    have hE'_pos : 0 < bipEdges A' B' G.Adj := by
      have : (0 : ℝ) < (bipEdges A' B' G.Adj : ℝ) := by
        have : 0 < (bipEdges S S G.Adj : ℝ) := by rw [heS_eq]; exact mul_pos hdS_pos hS_pos
        linarith
      exact_mod_cast this
    have hRset_pos_nat : 0 < A'.card + B'.card := by
      by_contra h0
      have hA0 : A' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hA0] at hE'_pos
      unfold bipEdges at hE'_pos
      rw [Finset.sum_empty] at hE'_pos
      omega
    have hRset_pos_r : (0 : ℝ) < ((A'.card + B'.card : ℕ) : ℝ) := by exact_mod_cast hRset_pos_nat
    have hdH_ge : dS / 8 ≤ (2 * (bipEdges A' B' G.Adj : ℝ)) / ((A'.card + B'.card : ℕ) : ℝ) := by
      rw [le_div_iff₀ hRset_pos_r]
      have h1 : (bipEdges S S G.Adj : ℝ) ≤ 16 * (bipEdges A' B' G.Adj : ℝ) := by linarith
      rw [heS_eq] at h1
      have hcard_r : ((A'.card + B'.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        rw [hcard']
        exact hRset_card_le
      nlinarith only [h1, hcard_r, hdS_pos]
    have hcout_le : e3Cout * R / Real.log R ≤ dS / 8 := by
      have h1 : e3Cout * R / Real.log R ≤ e3Cout * R := div_le_self (by unfold e3Cout; positivity) (le_of_lt hlogR_gt1)
      have h2 : e3Cout * R ≤ (e3Cin / 2) * R ^ 2 / 8 := by
        unfold e3Cout e3Cin e3R0 at *
        nlinarith only [hR]
      linarith
    have hmax_Rset : ∀ v ∈ Rset, (degL S G.Adj v : ℝ) ≤ 8 * dS := by
      intro v hv
      have := (Finset.mem_filter.mp hv).2
      linarith
    refine bip_to_spec_result G A' B' hdisj' G.Adj (fun _ _ _ _ h => h) hRset_pos_nat
      e3Cout e3Lambda R (le_trans hcout_le hdH_ge) ?_ ?_
    · intro u hu
      have huR : u ∈ Rset := hA'sub hu
      have hle : (degL B' G.Adj u : ℝ) ≤ (degL S G.Adj u : ℝ) := by
        exact_mod_cast degL_le_of_subset
          (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ S)) G.Adj u
      have h8 := hmax_Rset u huR
      unfold e3Lambda
      linarith
    · intro v hv
      have hvR : v ∈ Rset := (Finset.mem_sdiff.mp hv).1
      have hle : (degR A' G.Adj v : ℝ) ≤ (degL S G.Adj v : ℝ) := by
        have h1 : degR A' G.Adj v = degL A' G.Adj v := by
          unfold degR degL
          congr 1
          ext u
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩, fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩⟩
        rw [h1]
        exact_mod_cast degL_le_of_subset
          (Finset.Subset.trans hA'sub (Finset.filter_subset _ S)) G.Adj v
      have h8 := hmax_Rset v hvR
      unfold e3Lambda
      linarith
  · push Not at hRset_heavy
    have heLR_ge : (bipEdges S S G.Adj : ℝ) / 4 ≤ (bipEdges L Rset G.Adj : ℝ) := by linarith
    have heLR_pos_r : 0 < (bipEdges L Rset G.Adj : ℝ) := by
      have : 0 < (bipEdges S S G.Adj : ℝ) := by rw [heS_eq]; exact mul_pos hdS_pos hS_pos
      linarith
    have heLR_pos : 0 < bipEdges L Rset G.Adj := by exact_mod_cast heLR_pos_r
    have hL_ne : L.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0] at heLR_pos
      unfold bipEdges at heLR_pos
      rw [Finset.sum_empty] at heLR_pos
      omega
    have hRset_ne : Rset.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have : bipEdges L Rset G.Adj = 0 := by rw [h0]; unfold bipEdges degL; simp
      omega
    have hL_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hL_ne
    have hRset_pos : (0 : ℝ) < (Rset.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hRset_ne
    have hRset_le : (Rset.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
    let dL0 : ℝ := (bipEdges L Rset G.Adj : ℝ) / (L.card : ℝ)
    let dR0 : ℝ := (bipEdges L Rset G.Adj : ℝ) / (Rset.card : ℝ)
    have hdL0_ge : 2 * dS ≤ dL0 := by
      dsimp only [dL0]
      rw [le_div_iff₀ hL_pos]
      rw [heS_eq] at heLR_ge
      nlinarith only [heLR_ge, hL_card, hdS_pos]
    have hdR0_ge : dS / 4 ≤ dR0 := by
      dsimp only [dR0]
      rw [le_div_iff₀ hRset_pos]
      rw [heS_eq] at heLR_ge
      nlinarith only [heLR_ge, hRset_le, hdS_pos]
    let L1 : Finset V := L.filter (fun u => dL0 / 2 ≤ (degL Rset G.Adj u : ℝ))
    have heL1_ge : (bipEdges L Rset G.Adj : ℝ) / 2 ≤ (bipEdges L1 Rset G.Adj : ℝ) := by
      have hsplit :
          (bipEdges L Rset G.Adj : ℝ) =
            (bipEdges L1 Rset G.Adj : ℝ) +
              ∑ u ∈ L.filter (fun u => ¬ dL0 / 2 ≤ (degL Rset G.Adj u : ℝ)), (degL Rset G.Adj u : ℝ) := by
        have hnat := Finset.sum_filter_add_sum_filter_not L
          (fun u => dL0 / 2 ≤ (degL Rset G.Adj u : ℝ)) (fun u => degL Rset G.Adj u)
        unfold bipEdges
        exact_mod_cast hnat.symm
      have hsmall :
          ∑ u ∈ L.filter (fun u => ¬ dL0 / 2 ≤ (degL Rset G.Adj u : ℝ)), (degL Rset G.Adj u : ℝ) ≤
            (bipEdges L Rset G.Adj : ℝ) / 2 := by
        calc
          ∑ u ∈ L.filter (fun u => ¬ dL0 / 2 ≤ (degL Rset G.Adj u : ℝ)), (degL Rset G.Adj u : ℝ)
              ≤ ∑ _u ∈ L.filter (fun u => ¬ dL0 / 2 ≤ (degL Rset G.Adj u : ℝ)), (dL0 / 2) :=
            Finset.sum_le_sum (fun u hu => by have := (Finset.mem_filter.mp hu).2; linarith)
          _ ≤ ∑ _u ∈ L, (dL0 / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ L)
              (fun _ _ _ => by linarith)
          _ = (L.card : ℝ) * (dL0 / 2) := by simp
          _ = (bipEdges L Rset G.Adj : ℝ) / 2 := by
            dsimp only [dL0]
            rw [← mul_div_assoc, mul_div_cancel₀ _ (ne_of_gt hL_pos)]
      linarith
    have hL1_range : ∀ u : ↑L1, (1 : ℝ) ≤ (degL Rset G.Adj u.1 : ℝ) ∧
        (degL Rset G.Adj u.1 : ℝ) ≤ (2 : ℝ) ^ (100 * r) := by
      intro u
      have hu1 := Finset.mem_filter.mp u.2
      have huL : u.1 ∈ L := hu1.1
      have huVlow : u.1 ∈ Vlow := hS_sub (Finset.filter_subset _ S huL)
      refine ⟨?_, ?_⟩
      · have : (1 : ℝ) ≤ dS := by unfold e3Cin e3R0 at *; nlinarith only [hdS_ge, hR]
        linarith [hu1.2]
      · have hle : (degL Rset G.Adj u.1 : ℝ) ≤ (G.degree u.1 : ℝ) := by
          exact_mod_cast degL_le_degree G Rset u.1
        exact le_of_lt (lt_of_le_of_lt hle (hVlow_deg u.1 huVlow))
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (100 * r) := one_le_pow₀ (by norm_num)
    obtain ⟨k, _, Vk, _, hVk_sum, hVk_ratio⟩ :=
      dyadic_bucket_pigeonhole (V := ↑L1) (fun u => (degL Rset G.Adj u.1 : ℝ)) 1
        ((2 : ℝ) ^ (100 * r)) 2 (by norm_num) hpow_ge1 (by norm_num) hL1_range
    have hp_buck_eq : Nat.ceil (Real.log ((2 : ℝ) ^ (100 * r) / 1) / Real.log 2) + 1 = 100 * r + 1 := by
      rw [div_one, Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
      rw [Nat.ceil_natCast]
    rw [hp_buck_eq] at hVk_sum
    let L2 : Finset V := Vk.image Subtype.val
    have hL2_sub_L1 : L2 ⊆ L1 := by
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      exact x.2
    have hL2_sub_L : L2 ⊆ L := Finset.Subset.trans hL2_sub_L1 (Finset.filter_subset _ L)
    have hL2_sum : (bipEdges L2 Rset G.Adj : ℝ) = ∑ x ∈ Vk, (degL Rset G.Adj x.1 : ℝ) := by
      unfold bipEdges
      have hnat : ∑ u ∈ L2, degL Rset G.Adj u = ∑ x ∈ Vk, degL Rset G.Adj x.1 :=
        Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
      exact_mod_cast hnat
    have hL1_sum : ∑ u : ↑L1, (degL Rset G.Adj u.1 : ℝ) = (bipEdges L1 Rset G.Adj : ℝ) := by
      unfold bipEdges
      have hnat : ∑ u : ↑L1, degL Rset G.Adj u.1 = ∑ u ∈ L1, degL Rset G.Adj u :=
        Finset.sum_coe_sort L1 (fun u => degL Rset G.Adj u)
      exact_mod_cast hnat
    rw [hL1_sum, ← hL2_sum] at hVk_sum
    have hp1_le : ((100 * r + 1 : ℕ) : ℝ) ≤ 101 * (r : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      linarith
    have hp1_pos : (0 : ℝ) < ((100 * r + 1 : ℕ) : ℝ) := by positivity
    have heL2_ge : (bipEdges L Rset G.Adj : ℝ) / (202 * (r : ℝ)) ≤ (bipEdges L2 Rset G.Adj : ℝ) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      calc
        (bipEdges L Rset G.Adj : ℝ) / (202 * (r : ℝ))
            = ((bipEdges L Rset G.Adj : ℝ) / 2) / (101 * (r : ℝ)) := by ring
        _ ≤ ((bipEdges L Rset G.Adj : ℝ) / 2) / ((100 * r + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hp1_pos hp1_le
        _ ≤ (bipEdges L1 Rset G.Adj : ℝ) / ((100 * r + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right heL1_ge (le_of_lt hp1_pos)
        _ ≤ (bipEdges L2 Rset G.Adj : ℝ) := hVk_sum
    have hE2_pos_r : 0 < (bipEdges L2 Rset G.Adj : ℝ) :=
      lt_of_lt_of_le (by positivity) heL2_ge
    have hE2_pos : 0 < bipEdges L2 Rset G.Adj := by exact_mod_cast hE2_pos_r
    have hL2_ne : L2.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0] at hE2_pos
      unfold bipEdges at hE2_pos
      rw [Finset.sum_empty] at hE2_pos
      omega
    have hL2_pos : (0 : ℝ) < (L2.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hL2_ne
    have hmax_L2 : ∀ u ∈ L2,
        (degL Rset G.Adj u : ℝ) ≤ 4 * ((bipEdges L2 Rset G.Adj : ℝ) / (L2.card : ℝ)) := by
      intro u hu
      obtain ⟨x, hxVk, rfl⟩ := Finset.mem_image.mp hu
      have hsum_ub : (L2.card : ℝ) * (degL Rset G.Adj x.1 : ℝ) ≤ 2 * (bipEdges L2 Rset G.Adj : ℝ) := by
        have h1 : ∑ _w ∈ L2, (degL Rset G.Adj x.1 : ℝ) ≤ ∑ w ∈ L2, 2 * (degL Rset G.Adj w : ℝ) := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          obtain ⟨y, hyVk, rfl⟩ := Finset.mem_image.mp hw
          exact hVk_ratio x hxVk y hyVk
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
        have h2 : (∑ w ∈ L2, (degL Rset G.Adj w : ℝ)) = (bipEdges L2 Rset G.Adj : ℝ) := by
          unfold bipEdges; push_cast; rfl
        linarith
      have hle2 : (degL Rset G.Adj x.1 : ℝ) ≤ 2 * ((bipEdges L2 Rset G.Adj : ℝ) / (L2.card : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hL2_pos]
        linarith
      have hnn : 0 ≤ (bipEdges L2 Rset G.Adj : ℝ) / (L2.card : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hL2_pos)
      linarith
    have hdL2_ge : dS ≤ (bipEdges L2 Rset G.Adj : ℝ) / (L2.card : ℝ) := by
      rw [le_div_iff₀ hL2_pos]
      have h1 : ∑ _u ∈ L2, dS ≤ ∑ u ∈ L2, (degL Rset G.Adj u : ℝ) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have := (Finset.mem_filter.mp (hL2_sub_L1 hu)).2
        linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (∑ u ∈ L2, (degL Rset G.Adj u : ℝ)) = (bipEdges L2 Rset G.Adj : ℝ) := by
        unfold bipEdges; push_cast; rfl
      linarith
    have hdR2_ge : dS / (808 * (r : ℝ)) ≤ (bipEdges L2 Rset G.Adj : ℝ) / (Rset.card : ℝ) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      calc
        dS / (808 * (r : ℝ)) = (dS / 4) / (202 * (r : ℝ)) := by ring
        _ ≤ dR0 / (202 * (r : ℝ)) := div_le_div_of_nonneg_right hdR0_ge (by positivity)
        _ = ((bipEdges L Rset G.Adj : ℝ) / (202 * (r : ℝ))) / (Rset.card : ℝ) := by
          dsimp only [dR0]; ring
        _ ≤ (bipEdges L2 Rset G.Adj : ℝ) / (Rset.card : ℝ) :=
          div_le_div_of_nonneg_right heL2_ge (le_of_lt hRset_pos)
    have hmax_Rset2 : ∀ v ∈ Rset,
        (degR L2 G.Adj v : ℝ) ≤ ((6464 * r : ℕ) : ℝ) * ((bipEdges L2 Rset G.Adj : ℝ) / (Rset.card : ℝ)) := by
      intro v hv
      have hle1 : (degR L2 G.Adj v : ℝ) ≤ (degL S G.Adj v : ℝ) := by
        have h1 : degR L2 G.Adj v = degL L2 G.Adj v := by
          unfold degR degL
          congr 1; ext u; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩, fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩⟩
        rw [h1]
        exact_mod_cast degL_le_of_subset (Finset.Subset.trans hL2_sub_L (Finset.filter_subset _ S)) G.Adj v
      have hle2 : (degL S G.Adj v : ℝ) ≤ 8 * dS := by
        have := (Finset.mem_filter.mp hv).2
        linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hmul := mul_le_mul_of_nonneg_left hdR2_ge (by positivity : (0 : ℝ) ≤ 6464 * (r : ℝ))
      have hsimp : 6464 * (r : ℝ) * (dS / (808 * (r : ℝ))) = 8 * dS := by
        field_simp [ne_of_gt hr_pos]; ring
      push_cast
      linarith
    obtain ⟨A1, hA1_sub, B1, hB1_sub, hA1_ne, hB1_ne, hE1_pos, hmin1_ge, hmaxA1, hmaxB1⟩ :=
      bipartite_logstar_almost_biregular (6464 * r) L2 Rset G.Adj hL2_ne hRset_ne hE2_pos
        hmax_L2 hmax_Rset2
    have hmin_L2R : dS / (808 * (r : ℝ)) ≤
        min ((bipEdges L2 Rset G.Adj : ℝ) / (L2.card : ℝ))
            ((bipEdges L2 Rset G.Adj : ℝ) / (Rset.card : ℝ)) := by
      refine le_min ?_ hdR2_ge
      have : (1 : ℝ) ≤ 808 * (r : ℝ) := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        linarith
      exact le_trans (div_le_self (le_of_lt hdS_pos) this) hdL2_ge
    have hloss_ub : logStarLoss (6464 * r) ≤ 4 * 10 ^ 8 * (Real.log R) ^ 2 := by
      have h1 := logStarLoss_le_sq_log (6464 * r) (by omega)
      have h6464_le : ((6464 * r : ℕ) : ℝ) ≤ R ^ 2 := by
        push_cast
        unfold e3R0 at hR
        nlinarith only [hr_leR, hR]
      have hlog_le : Real.log ((6464 * r : ℕ) : ℝ) ≤ 2 * Real.log R := by
        calc
          Real.log ((6464 * r : ℕ) : ℝ) ≤ Real.log (R ^ 2) :=
            Real.log_le_log (by positivity) h6464_le
          _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
      have hlog_nn : 0 ≤ Real.log ((6464 * r : ℕ) : ℝ) := by
        apply Real.log_nonneg
        have : 1 ≤ 6464 * r := by omega
        exact_mod_cast this
      have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
      nlinarith only [h1, hsq]
    have hdMin1_ge : 1000 * (R / Real.log R) ≤
        min ((bipEdges A1 B1 G.Adj : ℝ) / (A1.card : ℝ))
            ((bipEdges A1 B1 G.Adj : ℝ) / (B1.card : ℝ)) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hls_pos := logStarLoss_pos (6464 * r)
      have hstep1 :
          (dS / (808 * (r : ℝ))) / logStarLoss (6464 * r) ≤
            min ((bipEdges A1 B1 G.Adj : ℝ) / (A1.card : ℝ))
                ((bipEdges A1 B1 G.Adj : ℝ) / (B1.card : ℝ)) :=
        le_trans (div_le_div_of_nonneg_right hmin_L2R (le_of_lt hls_pos)) hmin1_ge
      have hnum : 1000 * (R / Real.log R) * (808 * (r : ℝ) * (4 * 10 ^ 8 * (Real.log R) ^ 2)) ≤ dS := by
        have h1 : 808 * (r : ℝ) * (4 * 10 ^ 8 * (Real.log R) ^ 2) ≤
            808 * (2 * (R / Real.log R)) * (4 * 10 ^ 8 * (Real.log R) ^ 2) := by
          have hnn : 0 ≤ 4 * 10 ^ 8 * (Real.log R) ^ 2 := by positivity
          nlinarith only [hr_le1, hnn]
        have h2 :
            1000 * (R / Real.log R) * (808 * (2 * (R / Real.log R)) * (4 * 10 ^ 8 * (Real.log R) ^ 2)) =
              6464 * 10 ^ 11 * R ^ 2 := by
          field_simp [ne_of_gt hlogR_pos]
          ring
        have h3 : 6464 * 10 ^ 11 * R ^ 2 ≤ (e3Cin / 2) * R ^ 2 := by
          unfold e3Cin
          nlinarith only [sq_nonneg R]
        have h4 : 0 ≤ 1000 * (R / Real.log R) := by positivity
        nlinarith only [h1, h2, h3, h4, hdS_ge]
      have hdenom_le :
          808 * (r : ℝ) * logStarLoss (6464 * r) ≤ 808 * (r : ℝ) * (4 * 10 ^ 8 * (Real.log R) ^ 2) :=
        mul_le_mul_of_nonneg_left hloss_ub (by positivity)
      have hstep2 : 1000 * (R / Real.log R) ≤ (dS / (808 * (r : ℝ))) / logStarLoss (6464 * r) := by
        rw [div_div, le_div_iff₀ (mul_pos (by positivity) hls_pos)]
        have h4 : 0 ≤ 1000 * (R / Real.log R) := by positivity
        nlinarith only [hnum, hdenom_le, h4]
      exact le_trans hstep2 hstep1
    have hRdiv_ge1 : 1 ≤ R / Real.log R := by
      rw [le_div_iff₀ hlogR_pos, one_mul]
      have := Real.log_le_sub_one_of_pos hR_pos
      linarith
    have hmin1_ge1 : 1 ≤
        min ((bipEdges A1 B1 G.Adj : ℝ) / (A1.card : ℝ))
            ((bipEdges A1 B1 G.Adj : ℝ) / (B1.card : ℝ)) := by linarith
    obtain ⟨A2, hA2_sub, B2, hB2_sub, hcard2, havg2, hmaxA2, hmaxB2⟩ :=
      almost_biregular80_to_almost_regular A1 B1 G.Adj hA1_ne hB1_ne hE1_pos hmin1_ge1 hmaxA1 hmaxB1
    have hdisj2 : Disjoint A2 B2 :=
      Disjoint.mono
        (Finset.Subset.trans hA2_sub (Finset.Subset.trans hA1_sub hL2_sub_L))
        (Finset.Subset.trans hB2_sub hB1_sub) hdisj_LR
    let dMin1 := min ((bipEdges A1 B1 G.Adj : ℝ) / (A1.card : ℝ))
      ((bipEdges A1 B1 G.Adj : ℝ) / (B1.card : ℝ))
    have havg_out : e3Cout * R / Real.log R ≤
        (2 * (bipEdges A2 B2 G.Adj : ℝ)) / ((A2.card + B2.card : ℕ) : ℝ) := by
      have h1 : e3Cout * R / Real.log R ≤ dMin1 / 2 := by
        unfold e3Cout
        have hrr : 0 < R / Real.log R := by positivity
        change 1000 * (R / Real.log R) ≤ dMin1 at hdMin1_ge
        rw [mul_div_assoc]
        linarith
      exact le_trans h1 (le_of_lt havg2)
    refine bip_to_spec_result G A2 B2 hdisj2 G.Adj (fun _ _ _ _ h => h) hcard2
      e3Cout e3Lambda R havg_out ?_ ?_
    · intro u hu
      have h1 := hmaxA2 u hu
      unfold e3Lambda
      linarith
    · intro v hv
      have h1 := hmaxB2 v hv
      unfold e3Lambda
      linarith

end Case1LowDegree

section CloningAndTwoSidedCleaning

/-- Right-side degree-`r` cloning: splits each `v ∈ B` with `degR A adj v ≥ r` into
`degR A adj v / r` clones `(v, i)` of exact degree `r` with pairwise disjoint neighborhoods in `A`,
preserving K_{4,4}-freeness and at least half the edges. -/
lemma bip_clone_right {V : Type*} [DecidableEq V]
    (A B : Finset V) (adj : V → V → Prop) [DecidableRel adj]
    (hfree : BipK44Free A B adj) (r : ℕ) (hr : 1 ≤ r)
    (hdegB : ∀ v ∈ B, r ≤ degR A adj v) :
    ∃ (B2 : Finset (V × ℕ)) (adj2 : V → (V × ℕ) → Prop) (_ : DecidableRel adj2),
      (∀ w ∈ B2, w.1 ∈ B) ∧
      (∀ u ∈ A, ∀ w ∈ B2, adj2 u w → adj u w.1) ∧
      BipK44Free A B2 adj2 ∧
      (∀ w ∈ B2, degR A adj2 w = r) ∧
      (∀ u ∈ A, degL B2 adj2 u ≤ degL B adj u) ∧
      bipEdges A B adj ≤ 2 * bipEdges A B2 adj2 ∧
      (∀ v ∈ B, (B2.filter (fun w => w.1 = v)).card = degR A adj v / r) ∧
      (∀ w₁ ∈ B2, ∀ w₂ ∈ B2, w₁.1 = w₂.1 → w₁ ≠ w₂ →
        Disjoint (A.filter (fun u => adj2 u w₁)) (A.filter (fun u => adj2 u w₂))) := by
  classical
  let nb : V → Finset V := fun v => A.filter (fun u => adj u v)
  let eqv : ∀ v : V, ↑(nb v) ≃ Fin (nb v).card := fun v => (nb v).equivFin
  let B2 : Finset (V × ℕ) :=
    B.biUnion (fun v => (Finset.range (degR A adj v / r)).image (fun i => (v, i)))
  let adj2 : V → (V × ℕ) → Prop :=
    fun u w => w ∈ B2 ∧ ∃ hu : u ∈ nb w.1, ((eqv w.1 ⟨u, hu⟩).1 / r = w.2)
  have hB2_mem : ∀ w : V × ℕ, w ∈ B2 ↔ w.1 ∈ B ∧ w.2 < degR A adj w.1 / r := by
    intro ⟨v, i⟩
    simp only [B2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨v', hv'B, i', hi', heq⟩
      have h1 : v' = v := congrArg Prod.fst heq
      have h2 : i' = i := congrArg Prod.snd heq
      subst h1; subst h2
      exact ⟨hv'B, hi'⟩
    · rintro ⟨hvB, hi⟩
      exact ⟨v, hvB, i, hi, rfl⟩
  have hdegR_eq : ∀ w ∈ B2, degR A adj2 w = r := by
    intro ⟨v, i⟩ hw
    obtain ⟨hvB, hi⟩ := (hB2_mem (v, i)).mp hw
    unfold degR
    symm
    have hfinr : (Finset.univ : Finset (Fin r)).card = r := by simp
    refine Eq.trans hfinr.symm ?_
    refine Finset.card_bij (fun (k : Fin r) _ =>
      ((eqv v).symm ⟨i * r + k.1, by
        have hlt : i * r + k.1 < (degR A adj v / r) * r := by
          have hk := k.2
          have h1 : i + 1 ≤ degR A adj v / r := hi
          have h2 : (i + 1) * r ≤ (degR A adj v / r) * r := Nat.mul_le_mul_right r h1
          nlinarith only [h2, hk]
        have hle : (degR A adj v / r) * r ≤ degR A adj v := Nat.div_mul_le_self _ r
        exact lt_of_lt_of_le hlt hle⟩).1) ?_ ?_ ?_
    · intro k _
      set idx : Fin (nb v).card := ⟨i * r + k.1, by
        have hlt : i * r + k.1 < (degR A adj v / r) * r := by
          have hk := k.2
          have h1 : i + 1 ≤ degR A adj v / r := hi
          have h2 : (i + 1) * r ≤ (degR A adj v / r) * r := Nat.mul_le_mul_right r h1
          nlinarith only [h2, hk]
        have hle : (degR A adj v / r) * r ≤ degR A adj v := Nat.div_mul_le_self _ r
        exact lt_of_lt_of_le hlt hle⟩
      have hmem_nb : ((eqv v).symm idx).1 ∈ nb v := ((eqv v).symm idx).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem_nb).1, hw, hmem_nb, ?_⟩
      have heqv_cancel : eqv v ⟨((eqv v).symm idx).1, hmem_nb⟩ = idx := (eqv v).apply_symm_apply idx
      rw [heqv_cancel]
      dsimp only [idx]
      have hk := k.2
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt hk, add_zero]
    · intro k₁ _ k₂ _ heq
      have hsub := Subtype.ext heq
      have hinj := (eqv v).symm.injective hsub
      have hval := congrArg Fin.val hinj
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro u hu
      obtain ⟨_, _, hu_nb, hdiv⟩ := Finset.mem_filter.mp hu
      let idx := eqv v ⟨u, hu_nb⟩
      have hrem : idx.1 % r < r := Nat.mod_lt _ (by omega)
      refine ⟨⟨idx.1 % r, hrem⟩, Finset.mem_univ _, ?_⟩
      have hidx_eq : i * r + idx.1 % r = idx.1 := by
        have hdm := Nat.div_add_mod idx.1 r
        have hd : idx.1 / r = i := hdiv
        rw [hd] at hdm
        linarith
      have hfin : (⟨i * r + idx.1 % r, by
          have hlt : i * r + idx.1 % r < (degR A adj v / r) * r := by
            have h1 : i + 1 ≤ degR A adj v / r := hi
            have h2 : (i + 1) * r ≤ (degR A adj v / r) * r := Nat.mul_le_mul_right r h1
            nlinarith only [h2, hrem]
          have hle : (degR A adj v / r) * r ≤ degR A adj v := Nat.div_mul_le_self _ r
          exact lt_of_lt_of_le hlt hle⟩ : Fin (nb v).card) = idx := Fin.ext hidx_eq
      have hsym := (eqv v).symm_apply_apply ⟨u, hu_nb⟩
      rw [hfin]
      exact congrArg Subtype.val hsym
  have hdisj_clones : ∀ w₁ ∈ B2, ∀ w₂ ∈ B2, w₁.1 = w₂.1 → w₁ ≠ w₂ →
      Disjoint (A.filter (fun u => adj2 u w₁)) (A.filter (fun u => adj2 u w₂)) := by
    intro ⟨v₁, i₁⟩ _ ⟨v₂, i₂⟩ _ hv hne
    dsimp only at hv
    subst hv
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨_, _, hu_nb1, hdiv1⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, _, hu_nb2, hdiv2⟩ := Finset.mem_filter.mp hu₂
    have hi : i₁ = i₂ := by
      dsimp only at hdiv1 hdiv2
      rw [← hdiv1, ← hdiv2]
    exact hne (Prod.ext rfl hi)
  have hdegL_le : ∀ u ∈ A, degL B2 adj2 u ≤ degL B adj u := by
    intro u _
    unfold degL
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro w hw
      obtain ⟨hwB2, _, hu_nb, _⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨((hB2_mem w).mp hwB2).1, (Finset.mem_filter.mp hu_nb).2⟩
    · intro w₁ hw₁ w₂ hw₂ hfst
      by_contra hne
      obtain ⟨hw₁B2, hadj₁⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨hw₂B2, hadj₂⟩ := Finset.mem_filter.mp hw₂
      exact Finset.disjoint_left.mp (hdisj_clones w₁ hw₁B2 w₂ hw₂B2 hfst hne)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hadj₁.2.choose).1, hadj₁⟩)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hadj₂.2.choose).1, hadj₂⟩)
  have hfree2 : BipK44Free A B2 adj2 := by
    intro S hSA hS4 T hTB2 hT4 hall
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀S⟩ := hSne
    have hinj : Set.InjOn Prod.fst (T : Set (V × ℕ)) := by
      intro w₁ hw₁ w₂ hw₂ hfst
      by_contra hne
      have hadj₁ := hall u₀ hu₀S w₁ hw₁
      have hadj₂ := hall u₀ hu₀S w₂ hw₂
      exact Finset.disjoint_left.mp (hdisj_clones w₁ (hTB2 hw₁) w₂ (hTB2 hw₂) hfst hne)
        (Finset.mem_filter.mpr ⟨hSA hu₀S, hadj₁⟩)
        (Finset.mem_filter.mpr ⟨hSA hu₀S, hadj₂⟩)
    let T' : Finset V := T.image Prod.fst
    have hT'_sub : T' ⊆ B := by
      intro v hv
      obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hv
      exact ((hB2_mem w).mp (hTB2 hwT)).1
    have hT'_card : T'.card = 4 := by
      rw [Finset.card_image_of_injOn hinj, hT4]
    refine hfree S hSA hS4 T' hT'_sub hT'_card ?_
    intro u hu v hv
    obtain ⟨w, hwT, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (hall u hu w hwT).2.choose).2
  have hclones_card : ∀ v ∈ B, (B2.filter (fun w => w.1 = v)).card = degR A adj v / r := by
    intro v hvB
    have hfilt : B2.filter (fun w => w.1 = v) =
        (Finset.range (degR A adj v / r)).image (fun i => (v, i)) := by
      ext ⟨v', i⟩
      simp only [Finset.mem_filter, hB2_mem, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hi⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i', hi', heq⟩
        have h1 : v = v' := congrArg Prod.fst heq
        have h2 : i' = i := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨⟨hvB, hi'⟩, rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_range]
  have hedges_ge : bipEdges A B adj ≤ 2 * bipEdges A B2 adj2 := by
    rw [bipEdges_eq_sum_degR, bipEdges_eq_sum_degR]
    have hsum_B2 : ∑ w ∈ B2, degR A adj2 w = ∑ v ∈ B, (degR A adj v / r) * r := by
      rw [Finset.sum_congr rfl hdegR_eq, Finset.sum_const, smul_eq_mul]
      have hcard_B2 : B2.card = ∑ v ∈ B, degR A adj v / r := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_range]
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hw₂
          exact hne (congrArg Prod.fst heq).symm
      rw [hcard_B2, Finset.sum_mul]
    rw [hsum_B2, Finset.mul_sum]
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hd := hdegB v hv
    have hdm := Nat.div_add_mod (degR A adj v) r
    have hmod : degR A adj v % r < r := Nat.mod_lt _ (by omega)
    have hq1 : 1 ≤ degR A adj v / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    nlinarith only [hdm, hmod, hq1]
  refine ⟨B2, adj2, inferInstance, ?_, ?_, hfree2, hdegR_eq, hdegL_le, hedges_ge, hclones_card,
    hdisj_clones⟩
  · intro w hw
    exact ((hB2_mem w).mp hw).1
  · intro u _ w _ hadj2
    exact (Finset.mem_filter.mp hadj2.2.choose).2

/-- Two-sided minimum-degree cleaning: if `|A| * dA_lo + |B| * dB_lo < bipEdges A B adj`, then
there exist subsets `A' ⊆ A`, `B' ⊆ B` with positive edge count and minimum degrees `≥ dA_lo`
on `A'` and `≥ dB_lo` on `B'`. -/
lemma bip_clean_two_sided {α β : Type*} [DecidableEq α] [DecidableEq β]
    (adj : α → β → Prop) [DecidableRel adj] (dA_lo dB_lo : ℝ)
    (hdA_nn : 0 ≤ dA_lo) (hdB_nn : 0 ≤ dB_lo) :
    ∀ n : ℕ, ∀ (A : Finset α) (B : Finset β), A.card + B.card ≤ n →
      (A.card : ℝ) * dA_lo + (B.card : ℝ) * dB_lo < (bipEdges A B adj : ℝ) →
      ∃ A' ⊆ A, ∃ B' ⊆ B,
        0 < bipEdges A' B' adj ∧
        (∀ u ∈ A', dA_lo ≤ (degL B' adj u : ℝ)) ∧
        (∀ v ∈ B', dB_lo ≤ (degR A' adj v : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro A B hle hlt
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hA0] at hlt
    unfold bipEdges at hlt
    rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at hlt
    have : 0 ≤ (B.card : ℝ) * dB_lo := by positivity
    linarith
  | succ n ih =>
    intro A B hle hlt
    by_cases hA_ok : ∀ u ∈ A, dA_lo ≤ (degL B adj u : ℝ)
    · by_cases hB_ok : ∀ v ∈ B, dB_lo ≤ (degR A adj v : ℝ)
      · have hEpos : 0 < bipEdges A B adj := by
          have : (0 : ℝ) < (bipEdges A B adj : ℝ) := by
            have : 0 ≤ (A.card : ℝ) * dA_lo + (B.card : ℝ) * dB_lo := by positivity
            linarith
          exact_mod_cast this
        exact ⟨A, Finset.Subset.refl _, B, Finset.Subset.refl _, hEpos, hA_ok, hB_ok⟩
      · push Not at hB_ok
        obtain ⟨v₀, hv₀B, hv₀_lt⟩ := hB_ok
        have hB_card : (B.erase v₀).card + 1 = B.card := Finset.card_erase_add_one hv₀B
        have hE_eq : bipEdges A (B.erase v₀) adj + degR A adj v₀ = bipEdges A B adj := by
          rw [bipEdges_eq_sum_degR, bipEdges_eq_sum_degR]
          exact Finset.sum_erase_add B (fun v => degR A adj v) hv₀B
        have hlt' : (A.card : ℝ) * dA_lo + ((B.erase v₀).card : ℝ) * dB_lo <
            (bipEdges A (B.erase v₀) adj : ℝ) := by
          have h1 : ((B.erase v₀).card : ℝ) + 1 = (B.card : ℝ) := by exact_mod_cast hB_card
          have h2 : (bipEdges A (B.erase v₀) adj : ℝ) + (degR A adj v₀ : ℝ) =
              (bipEdges A B adj : ℝ) := by exact_mod_cast hE_eq
          have h3 : (B.card : ℝ) * dB_lo = ((B.erase v₀).card : ℝ) * dB_lo + dB_lo := by
            rw [← h1]; ring
          linarith
        obtain ⟨A', hA', B', hB', hpos, hA'ok, hB'ok⟩ :=
          ih A (B.erase v₀) (by omega) hlt'
        exact ⟨A', hA', B', Finset.Subset.trans hB' (Finset.erase_subset _ _), hpos, hA'ok, hB'ok⟩
    · push Not at hA_ok
      obtain ⟨u₀, hu₀A, hu₀_lt⟩ := hA_ok
      have hA_card : (A.erase u₀).card + 1 = A.card := Finset.card_erase_add_one hu₀A
      have hE_eq : bipEdges (A.erase u₀) B adj + degL B adj u₀ = bipEdges A B adj :=
        Finset.sum_erase_add A (fun u => degL B adj u) hu₀A
      have hlt' : ((A.erase u₀).card : ℝ) * dA_lo + (B.card : ℝ) * dB_lo <
          (bipEdges (A.erase u₀) B adj : ℝ) := by
        have h1 : ((A.erase u₀).card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hA_card
        have h2 : (bipEdges (A.erase u₀) B adj : ℝ) + (degL B adj u₀ : ℝ) =
            (bipEdges A B adj : ℝ) := by exact_mod_cast hE_eq
        have h3 : (A.card : ℝ) * dA_lo = ((A.erase u₀).card : ℝ) * dA_lo + dA_lo := by
          rw [← h1]; ring
        linarith
      obtain ⟨A', hA', B', hB', hpos, hA'ok, hB'ok⟩ :=
        ih (A.erase u₀) B (by omega) hlt'
      exact ⟨A', Finset.Subset.trans hA' (Finset.erase_subset _ _), B', hB', hpos, hA'ok, hB'ok⟩

end CloningAndTwoSidedCleaning

section Case2HighDegreeAndMain

private noncomputable def tSeq (r : ℕ) (m : ℕ) : ℝ :=
  100 * (r : ℝ) * (1 + 1 / (20 * (r : ℝ))) ^ m

private noncomputable def DSeq (r : ℕ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (tSeq r m)

private lemma tSeq_succ (r m : ℕ) :
    tSeq r (m + 1) = tSeq r m * (1 + 1 / (20 * (r : ℝ))) := by
  unfold tSeq
  rw [pow_succ]
  ring

private lemma tSeq_ge_base (r m : ℕ) (hr : 1 ≤ r) : 100 * (r : ℝ) ≤ tSeq r m := by
  unfold tSeq
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : (1 : ℝ) ≤ (1 + 1 / (20 * (r : ℝ))) ^ m := by
    apply one_le_pow₀
    have h0 : (0 : ℝ) ≤ 1 / (20 * (r : ℝ)) := by positivity
    linarith
  nlinarith only [h1, hr_pos]

private lemma DSeq_lt_of_lt {r m₁ m₂ : ℕ} (hr : 1 ≤ r) (h : m₁ < m₂) :
    DSeq r m₁ < DSeq r m₂ := by
  unfold DSeq tSeq
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hbase : 1 < 1 + 1 / (20 * (r : ℝ)) := by
    have : 0 < 1 / (20 * (r : ℝ)) := by positivity
    linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hbase h) (by positivity)

private lemma DSeq_top_gt_Delta (r : ℕ) (hr : 1 ≤ r) (Δ : ℝ) (hΔ : 4 ≤ Δ) :
    let K := Nat.ceil (21 * (r : ℝ) * Real.log (Real.log Δ + 2)) + 1
    Δ < DSeq r K := by
  intro K
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlog_lb : 1 / (21 * (r : ℝ)) ≤ Real.log (1 + 1 / (20 * (r : ℝ))) := by
    have hx_pos : 0 < 1 + 1 / (20 * (r : ℝ)) := by positivity
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at hinv
    have h1 : 1 - (1 + 1 / (20 * (r : ℝ)))⁻¹ = 1 / (20 * (r : ℝ) + 1) := by
      field_simp [ne_of_gt hr_pos, ne_of_gt hx_pos]
      ring
    have h2 : 1 / (21 * (r : ℝ)) ≤ 1 / (20 * (r : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    linarith
  have hK_ge : 21 * (r : ℝ) * Real.log (Real.log Δ + 2) ≤ (K : ℝ) := by
    dsimp only [K]
    have h1 := Nat.le_ceil (21 * (r : ℝ) * Real.log (Real.log Δ + 2))
    push_cast
    linarith
  have hpow_ge : Real.log Δ + 2 ≤ (1 + 1 / (20 * (r : ℝ))) ^ K := by
    have hlogΔ_pos : 0 < Real.log Δ + 2 := by
      have : 0 < Real.log Δ := Real.log_pos (by linarith)
      linarith
    have hexp1 : Real.log (Real.log Δ + 2) ≤ (K : ℝ) * Real.log (1 + 1 / (20 * (r : ℝ))) := by
      have h1 : Real.log (Real.log Δ + 2) ≤ (K : ℝ) / (21 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have h2 : (K : ℝ) / (21 * (r : ℝ)) ≤ (K : ℝ) * Real.log (1 + 1 / (20 * (r : ℝ))) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hlog_lb hK_nn
      linarith
    have hexp2 := Real.exp_le_exp.mpr hexp1
    rw [Real.exp_log hlogΔ_pos, ← Real.log_pow, Real.exp_log (pow_pos (by positivity) K)] at hexp2
    exact hexp2
  have htK_gt : Real.log Δ / Real.log 2 < tSeq r K := by
    unfold tSeq
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogΔ_nn : 0 ≤ Real.log Δ := Real.log_nonneg (by linarith)
    have h1 : Real.log Δ / Real.log 2 ≤ 2 * Real.log Δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hlog2, hlogΔ_nn]
    have h2 : 100 * (r : ℝ) * (Real.log Δ + 2) ≤ 100 * (r : ℝ) * (1 + 1 / (20 * (r : ℝ))) ^ K :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith only [h1, h2, hr1, hlogΔ_nn]
  unfold DSeq
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 : Real.log Δ < Real.log 2 * tSeq r K := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := (div_lt_iff₀ hlog2_pos).mp htK_gt
    linarith
  have h2 := Real.exp_lt_exp.mpr h1
  rwa [Real.exp_log (by linarith)] at h2

/-- Case II (high-degree regime): if `Vhigh = {v | d_G(v) ≥ 2^(100 r)}` carries at least half
the edge incidences, then `G` contains a nonempty bipartite `1280`-almost-regular subgraph of
average degree at least `e3Cout * R / Real.log R`. -/
lemma case2_high_degree_almost_regular {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : Spec.IsK44Free G)
    (R Δ : ℝ) (hR : e3R0 ≤ R) (hΔ : 4 ≤ Δ)
    (hmaxdeg : ∀ v : V, (G.degree v : ℝ) ≤ Δ)
    (r : ℕ) (hr_ge : 1000 ≤ r) (hr_ge_R : R / Real.log R ≤ (r : ℝ)) (hr_leR : (r : ℝ) ≤ R)
    (havg_G : e3Cin * R ^ 2 * Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ))
    (Vhigh Vlow : Finset V) (hdisj_HL : Disjoint Vhigh Vlow) (_hunion_HL : Vhigh ∪ Vlow = Finset.univ)
    (hVhigh_def : ∀ v ∈ Vhigh, (2 : ℝ) ^ (100 * r) ≤ (G.degree v : ℝ))
    (hVlow_def : ∀ v ∈ Vlow, (G.degree v : ℝ) < (2 : ℝ) ^ (100 * r))
    (hhigh_heavy : (G.edgeFinset.card : ℝ) ≤
      (bipEdges Vhigh Vhigh G.Adj : ℝ) + 2 * (bipEdges Vhigh Vlow G.Adj : ℝ)) :
    ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
      (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
      S.Nonempty ∧
      (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
      BipartiteParts H Ls Rs ∧
      let dH : ℝ := 2 * (H.edgeFinset.card : ℝ) / (S.card : ℝ)
      e3Cout * R / Real.log R ≤ dH ∧
      ∀ u : S, (H.degree u : ℝ) ≤ e3Lambda * dH := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hR_pos : 0 < R := by unfold e3R0 at hR; linarith
  have hloglog_gt1 : 1 < Real.log (Real.log Δ + 2) := by
    have hlog4 : 1 < Real.log Δ := by
      have h1 : Real.exp 1 < Δ := by have := Real.exp_one_lt_d9; linarith
      have h2 := Real.log_lt_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have h1 : Real.exp 1 < Real.log Δ + 2 := by have := Real.exp_one_lt_d9; linarith
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let K : ℕ := Nat.ceil (21 * (r : ℝ) * Real.log (Real.log Δ + 2)) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ub : (K : ℝ) ≤ 25 * (r : ℝ) * Real.log (Real.log Δ + 2) := by
    dsimp only [K]
    have hnn : 0 ≤ 21 * (r : ℝ) * Real.log (Real.log Δ + 2) := by positivity
    have hceil := Nat.ceil_lt_add_one hnn
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    push_cast
    nlinarith only [hceil, hr1, hloglog_gt1]
  have hDK_gt : Δ < DSeq r K := DSeq_top_gt_Delta r (by omega) Δ hΔ
  let W : ℕ → Finset V :=
    fun m => Vhigh.filter (fun v => DSeq r m ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) < DSeq r (m + 1))
  have hW_disj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) W := by
    intro m₁ _ m₂ _ hne
    change Disjoint (W m₁) (W m₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, h1l, h1u⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_, h2l, h2u⟩ := Finset.mem_filter.mp hv₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : DSeq r (m₁ + 1) ≤ DSeq r m₂ := by
        by_cases heq : m₁ + 1 = m₂
        · rw [heq]
        · exact le_of_lt (DSeq_lt_of_lt (by omega) (by omega))
      linarith
    · have : DSeq r (m₂ + 1) ≤ DSeq r m₁ := by
        by_cases heq : m₂ + 1 = m₁
        · rw [heq]
        · exact le_of_lt (DSeq_lt_of_lt (by omega) (by omega))
      linarith
  have hW_cover : (Finset.range K).biUnion W = Vhigh := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, W, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hv, _, _⟩; exact hv
    · intro hv
      have h0 : DSeq r 0 ≤ (G.degree v : ℝ) := by
        have hD0 : DSeq r 0 = (2 : ℝ) ^ (100 * r) := by
          unfold DSeq tSeq
          rw [pow_zero, mul_one, ← Real.rpow_natCast]
          push_cast; rfl
        rw [hD0]
        exact hVhigh_def v hv
      have htop : (G.degree v : ℝ) < DSeq r K := lt_of_le_of_lt (hmaxdeg v) hDK_gt
      -- Find largest m < K with DSeq r m ≤ G.degree v
      let S_m := (Finset.range K).filter (fun m => DSeq r m ≤ (G.degree v : ℝ))
      have h0_mem : 0 ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, h0⟩
      obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S_m id ⟨0, h0_mem⟩
      obtain ⟨hmK, hm_le⟩ := Finset.mem_filter.mp hm_mem
      have hmK_lt : m < K := Finset.mem_range.mp hmK
      refine ⟨m, hmK_lt, hv, hm_le, ?_⟩
      by_cases hm1 : m + 1 = K
      · rwa [hm1]
      · by_contra hge
        push Not at hge
        have hm1_in : m + 1 ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
        have hle := hm_max (m + 1) hm1_in
        dsimp only [id] at hle
        omega
  -- Define lower vertices below layer m: U_lt m = Vlow ∪ ⋃_{i < m} W i
  let Ult : ℕ → Finset V := fun m => Vlow ∪ (Finset.range m).biUnion W
  have hUlt_disj_W : ∀ m < K, Disjoint (W m) (Ult m) := by
    intro m hmK
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj_HL, ?_⟩
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    exact hW_disj (Finset.mem_coe.mpr (Finset.mem_range.mpr hmK))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hmK)))
      (ne_of_gt (Finset.mem_range.mp hi))
  -- Ordered edge counts per layer m
  let Em : ℕ → ℕ := fun m => bipEdges (W m) (W m) G.Adj + 2 * bipEdges (W m) (Ult m) G.Adj
  have hsum_Em : ∑ m ∈ Finset.range K, Em m =
      bipEdges Vhigh Vhigh G.Adj + 2 * bipEdges Vhigh Vlow G.Adj := by
    have hsplit_Em : ∀ m ∈ Finset.range K,
        Em m = (bipEdges (W m) (W m) G.Adj + 2 * ∑ i ∈ Finset.range m, bipEdges (W m) (W i) G.Adj) +
          2 * bipEdges (W m) Vlow G.Adj := by
      intro m hm
      have hdisj_VL : Disjoint Vlow ((Finset.range m).biUnion W) := by
        rw [Finset.disjoint_biUnion_right]
        intro i _
        exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_HL.symm
      have hW_disj_m : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) W :=
        hW_disj.subset (Finset.coe_subset.mpr (Finset.range_mono (le_of_lt (Finset.mem_range.mp hm))))
      dsimp only [Em, Ult]
      rw [bipEdges_union_right hdisj_VL, bipEdges_biUnion_right (W m) (Finset.range m) W hW_disj_m]
      omega
    rw [Finset.sum_congr rfl hsplit_Em, Finset.sum_add_distrib]
    congr 1
    · -- ∑_{m < K} (e(Wm, Wm) + 2 ∑_{i < m} e(Wm, Wi)) = e(Vhigh, Vhigh)
      have hVH : bipEdges Vhigh Vhigh G.Adj =
          ∑ m ∈ Finset.range K, ∑ i ∈ Finset.range K, bipEdges (W m) (W i) G.Adj := by
        rw [← hW_cover, bipEdges_biUnion_left (Finset.range K) W hW_disj]
        refine Finset.sum_congr rfl (fun m _ => bipEdges_biUnion_right (W m) (Finset.range K) W hW_disj G.Adj)
      rw [hVH]
      have htri :
          ∑ m ∈ Finset.range K, ∑ i ∈ Finset.range K, bipEdges (W m) (W i) G.Adj =
            ∑ m ∈ Finset.range K, bipEdges (W m) (W m) G.Adj +
            ∑ m ∈ Finset.range K, ∑ i ∈ Finset.range m, bipEdges (W m) (W i) G.Adj +
            ∑ m ∈ Finset.range K, ∑ i ∈ Finset.range K,
              if m < i then bipEdges (W m) (W i) G.Adj else 0 := by
        have hpart : ∀ m ∈ Finset.range K,
            ∑ i ∈ Finset.range K, bipEdges (W m) (W i) G.Adj =
              bipEdges (W m) (W m) G.Adj +
              ∑ i ∈ Finset.range m, bipEdges (W m) (W i) G.Adj +
              ∑ i ∈ Finset.range K, if m < i then bipEdges (W m) (W i) G.Adj else 0 := by
          intro m hm
          have hmK : m < K := Finset.mem_range.mp hm
          have h1 : ∀ i ∈ Finset.range K,
              bipEdges (W m) (W i) G.Adj =
                (if i = m then bipEdges (W m) (W i) G.Adj else 0) +
                (if i < m then bipEdges (W m) (W i) G.Adj else 0) +
                (if m < i then bipEdges (W m) (W i) G.Adj else 0) := by
            intro i _
            rcases lt_trichotomy i m with hlt | rfl | hgt
            · have hn1 : i ≠ m := ne_of_lt hlt
              have hn2 : ¬ m < i := not_lt_of_gt hlt
              simp [hlt, hn1, hn2]
            · simp
            · have hn1 : i ≠ m := ne_of_gt hgt
              have hn2 : ¬ i < m := not_lt_of_gt hgt
              simp [hgt, hn1, hn2]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hdiag : ∑ i ∈ Finset.range K, (if i = m then bipEdges (W m) (W i) G.Adj else 0) =
              bipEdges (W m) (W m) G.Adj := by simp [Finset.sum_ite_eq', hm]
          have hlt_sum : ∑ i ∈ Finset.range K, (if i < m then bipEdges (W m) (W i) G.Adj else 0) =
              ∑ i ∈ Finset.range m, bipEdges (W m) (W i) G.Adj := by
            rw [← Finset.sum_filter]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hdiag, hlt_sum]
        rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hupper :
          ∑ m ∈ Finset.range K, ∑ i ∈ Finset.range K,
            (if m < i then bipEdges (W m) (W i) G.Adj else 0) =
          ∑ i ∈ Finset.range K, ∑ m ∈ Finset.range i, bipEdges (W i) (W m) G.Adj := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hiK : i < K := Finset.mem_range.mp hi
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range K).filter (fun m => m < i) = Finset.range i := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        exact Finset.sum_congr rfl (fun m _ => bipEdges_symm_graph G (W m) (W i))
      rw [htri, hupper, Finset.sum_add_distrib, ← Finset.mul_sum]
      omega
    · rw [← Finset.mul_sum, ← hW_cover, bipEdges_biUnion_left (Finset.range K) W hW_disj]
  -- 4-line pigeonhole: ∃ m < K with 4 * Em m - DSeq r m * |W m| ≥ 2 * |E(G)| / K
  have hsum_DW : ∑ m ∈ Finset.range K, DSeq r m * ((W m).card : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have h1 : ∑ m ∈ Finset.range K, DSeq r m * ((W m).card : ℝ) ≤ ∑ v ∈ Vhigh, (G.degree v : ℝ) := by
      rw [← hW_cover, Finset.sum_biUnion hW_disj]
      refine Finset.sum_le_sum (fun m _ => ?_)
      calc
        DSeq r m * ((W m).card : ℝ) = ∑ _v ∈ W m, DSeq r m := by simp [mul_comm]
        _ ≤ ∑ v ∈ W m, (G.degree v : ℝ) := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.1)
    have h2 : ∑ v ∈ Vhigh, (G.degree v : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
    linarith
  have hsum_Em_real : (G.edgeFinset.card : ℝ) ≤ ∑ m ∈ Finset.range K, (Em m : ℝ) := by
    have hcast : (∑ m ∈ Finset.range K, (Em m : ℝ)) =
        (bipEdges Vhigh Vhigh G.Adj : ℝ) + 2 * (bipEdges Vhigh Vlow G.Adj : ℝ) := by
      exact_mod_cast hsum_Em
    linarith
  have hsum_score :
      2 * (G.edgeFinset.card : ℝ) ≤
        ∑ m ∈ Finset.range K, (4 * (Em m : ℝ) - DSeq r m * ((W m).card : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hrange_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hK_pos)
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image (Finset.range K)
      (fun j => 4 * (Em j : ℝ) - DSeq r j * ((W j).card : ℝ)) hrange_ne
  have hmK : m < K := Finset.mem_range.mp hm_mem
  have hm_lb : 2 * (G.edgeFinset.card : ℝ) / (K : ℝ) ≤
      4 * (Em m : ℝ) - DSeq r m * ((W m).card : ℝ) := by
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    rw [div_le_iff₀ hK_pos_r]
    calc
      2 * (G.edgeFinset.card : ℝ)
          ≤ ∑ j ∈ Finset.range K, (4 * (Em j : ℝ) - DSeq r j * ((W j).card : ℝ)) := hsum_score
      _ ≤ ∑ _j ∈ Finset.range K, (4 * (Em m : ℝ) - DSeq r m * ((W m).card : ℝ)) :=
        Finset.sum_le_sum (fun j hj => hm_max j hj)
      _ = (4 * (Em m : ℝ) - DSeq r m * ((W m).card : ℝ)) * (K : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hEm_ge_rV : 400 * (r : ℝ) * (Fintype.card V : ℝ) ≤ (Em m : ℝ) := by
    have hDW_nn : 0 ≤ DSeq r m * ((W m).card : ℝ) := by unfold DSeq; positivity
    have h1 : 2 * (G.edgeFinset.card : ℝ) / (K : ℝ) ≤ 4 * (Em m : ℝ) := by linarith
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have h2 : 1600 * (r : ℝ) * (Fintype.card V : ℝ) * (K : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      have hK1 : 1600 * (r : ℝ) * (Fintype.card V : ℝ) * (K : ℝ) ≤
          1600 * (r : ℝ) * (Fintype.card V : ℝ) * (25 * (r : ℝ) * Real.log (Real.log Δ + 2)) :=
        mul_le_mul_of_nonneg_left hK_ub (by positivity)
      have hK2 : 1600 * (r : ℝ) * (Fintype.card V : ℝ) * (25 * (r : ℝ) * Real.log (Real.log Δ + 2)) =
          40000 * (r : ℝ) ^ 2 * Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) := by ring
      have hr2_le : (r : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hr_leR 2
      have hK3 : 40000 * (r : ℝ) ^ 2 * Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) ≤
          e3Cin * R ^ 2 * Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) := by
        unfold e3Cin
        have hfac : 0 ≤ Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) := by positivity
        nlinarith only [hr2_le, hfac, sq_nonneg R]
      linarith
    have h3 : 1600 * (r : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / (K : ℝ) :=
      (le_div_iff₀ hK_pos_r).mpr h2
    linarith
  have hDW_le_Em : DSeq r m * ((W m).card : ℝ) ≤ 4 * (Em m : ℝ) := by
    have h1 : 0 ≤ 2 * (G.edgeFinset.card : ℝ) / (K : ℝ) := by positivity
    linarith
  -- Extract disjoint bipartite (A, B) with e ≥ 50 r |B|, e ≥ (D_m / 32) |A|, max deg ≤ D_{m+1}
  have hexists_AB : ∃ A B : Finset V, Disjoint A B ∧
      50 * (r : ℝ) * (B.card : ℝ) ≤ (bipEdges A B G.Adj : ℝ) ∧
      (DSeq r m / 32) * (A.card : ℝ) ≤ (bipEdges A B G.Adj : ℝ) ∧
      (∀ u ∈ A, (degL B G.Adj u : ℝ) ≤ DSeq r (m + 1)) ∧
      (∀ v ∈ B, (degR A G.Adj v : ℝ) ≤ DSeq r (m + 1)) ∧
      0 < bipEdges A B G.Adj := by
    have hEm_pos : 0 < (Em m : ℝ) := by
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      have : 0 < 400 * (r : ℝ) * (Fintype.card V : ℝ) := by positivity
      linarith
    by_cases hcross : (Em m : ℝ) / 2 ≤ 2 * (bipEdges (W m) (Ult m) G.Adj : ℝ)
    · refine ⟨W m, Ult m, hUlt_disj_W m hmK, ?_, ?_, ?_, ?_, ?_⟩
      · have hUlt_le : ((Ult m).card : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_le_univ (Ult m)
        nlinarith only [hcross, hEm_ge_rV, hUlt_le, hr_pos]
      · nlinarith only [hcross, hDW_le_Em]
      · intro u hu
        have h1 : (degL (Ult m) G.Adj u : ℝ) ≤ (G.degree u : ℝ) := by
          exact_mod_cast degL_le_degree G (Ult m) u
        exact le_trans h1 (le_of_lt (Finset.mem_filter.mp hu).2.2)
      · intro v hv
        have h1 : (degR (W m) G.Adj v : ℝ) ≤ (G.degree v : ℝ) := by
          have hsym : degR (W m) G.Adj v = degL (W m) G.Adj v := by
            unfold degR degL; congr 1; ext u; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩, fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩⟩
          rw [hsym]
          exact_mod_cast degL_le_degree G (W m) v
        have hv_lt : (G.degree v : ℝ) < DSeq r (m + 1) := by
          rcases Finset.mem_union.mp hv with hvL | hvW
          · have h0 : (2 : ℝ) ^ (100 * r) = DSeq r 0 := by
              unfold DSeq tSeq
              rw [pow_zero, mul_one, ← Real.rpow_natCast]
              push_cast; rfl
            have hD0_le : DSeq r 0 ≤ DSeq r (m + 1) :=
              le_of_lt (DSeq_lt_of_lt (by omega) (Nat.succ_pos m))
            linarith [hVlow_def v hvL]
          · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvW
            have hi_lt : i < m := Finset.mem_range.mp hi
            have hDi1 : DSeq r (i + 1) ≤ DSeq r (m + 1) :=
              le_of_lt (DSeq_lt_of_lt (by omega) (by omega))
            linarith [(Finset.mem_filter.mp hvi).2.2]
        exact le_trans h1 (le_of_lt hv_lt)
      · have : (0 : ℝ) < (bipEdges (W m) (Ult m) G.Adj : ℝ) := by linarith
        exact_mod_cast this
    · push Not at hcross
      have hWW_ge : (Em m : ℝ) / 2 ≤ (bipEdges (W m) (W m) G.Adj : ℝ) := by
        have hdef : (Em m : ℝ) = (bipEdges (W m) (W m) G.Adj : ℝ) + 2 * (bipEdges (W m) (Ult m) G.Adj : ℝ) := by
          exact_mod_cast rfl
        linarith
      obtain ⟨A, hA_sub, hcut⟩ := exists_max_cut_bipEdges G (W m)
      let B : Finset V := W m \ A
      have hdisj : Disjoint A B := Finset.disjoint_sdiff
      have hcut_r : (bipEdges (W m) (W m) G.Adj : ℝ) ≤ 4 * (bipEdges A B G.Adj : ℝ) := by
        exact_mod_cast hcut
      have hA_le : (A.card : ℝ) ≤ ((W m).card : ℝ) := by exact_mod_cast Finset.card_le_card hA_sub
      have hB_le : (B.card : ℝ) ≤ ((W m).card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have hDm_ge_1600r : 1600 * (r : ℝ) ≤ DSeq r m := by
        have h1 : (2 : ℝ) ^ (100 * r) ≤ DSeq r m := by
          unfold DSeq
          have htm := tSeq_ge_base r m (by omega)
          have h2 : (2 : ℝ) ^ (100 * r) = (2 : ℝ) ^ (100 * (r : ℝ)) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
          rw [h2]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) htm
        have h2 : 1600 * (r : ℝ) ≤ (2 : ℝ) ^ (100 * r) := by
          have hnat : 1600 * r ≤ 2 ^ (100 * r) := by
            have hsplit : 2 ^ (100 * r) = 2 ^ 5 * 2 ^ (100 * r - 5) := by
              rw [← pow_add]; congr 1; omega
            have hlt2 : 100 * r - 5 < 2 ^ (100 * r - 5) := Nat.lt_two_pow_self
            rw [hsplit]
            omega
          exact_mod_cast hnat
        linarith
      refine ⟨A, B, hdisj, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : (DSeq r m / 32) * (B.card : ℝ) ≤ (bipEdges A B G.Adj : ℝ) := by
          have hDnn : 0 ≤ DSeq r m := by unfold DSeq; positivity
          nlinarith only [hWW_ge, hcut_r, hDW_le_Em, hB_le, hDnn]
        have hBnn : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, hDm_ge_1600r, hBnn]
      · have hDnn : 0 ≤ DSeq r m := by unfold DSeq; positivity
        nlinarith only [hWW_ge, hcut_r, hDW_le_Em, hA_le, hDnn]
      · intro u hu
        have h1 : (degL B G.Adj u : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast degL_le_degree G B u
        exact le_trans h1 (le_of_lt (Finset.mem_filter.mp (hA_sub hu)).2.2)
      · intro v hv
        have h1 : (degR A G.Adj v : ℝ) ≤ (G.degree v : ℝ) := by
          have hsym : degR A G.Adj v = degL A G.Adj v := by
            unfold degR degL; congr 1; ext u; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩, fun h => ⟨h.1, (G.adj_comm _ _).mp h.2⟩⟩
          rw [hsym]
          exact_mod_cast degL_le_degree G A v
        exact le_trans h1 (le_of_lt (Finset.mem_filter.mp (Finset.sdiff_subset hv)).2.2)
      · have : (0 : ℝ) < (bipEdges A B G.Adj : ℝ) := by linarith
        exact_mod_cast this
  obtain ⟨A, B, hdisj_AB, heB, heA, hmaxA, hmaxB, hE_AB_pos⟩ := hexists_AB
  -- Prune B to B1 = {v ∈ B | r ≤ degR A G.Adj v}
  let B1 : Finset V := B.filter (fun v => r ≤ degR A G.Adj v)
  have heB1_ge : (49 / 50 : ℝ) * (bipEdges A B G.Adj : ℝ) ≤ (bipEdges A B1 G.Adj : ℝ) := by
    have hsplit :
        (bipEdges A B G.Adj : ℝ) = (bipEdges A B1 G.Adj : ℝ) +
          ∑ v ∈ B.filter (fun v => ¬ r ≤ degR A G.Adj v), (degR A G.Adj v : ℝ) := by
      rw [bipEdges_eq_sum_degR, bipEdges_eq_sum_degR]
      have hnat := Finset.sum_filter_add_sum_filter_not B (fun v => r ≤ degR A G.Adj v) (fun v => degR A G.Adj v)
      exact_mod_cast hnat.symm
    have hsmall :
        ∑ v ∈ B.filter (fun v => ¬ r ≤ degR A G.Adj v), (degR A G.Adj v : ℝ) ≤ (r : ℝ) * (B.card : ℝ) := by
      calc
        ∑ v ∈ B.filter (fun v => ¬ r ≤ degR A G.Adj v), (degR A G.Adj v : ℝ)
            ≤ ∑ _v ∈ B.filter (fun v => ¬ r ≤ degR A G.Adj v), (r : ℝ) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have : degR A G.Adj v < r := by have := (Finset.mem_filter.mp hv).2; omega
          exact_mod_cast le_of_lt this
        _ ≤ ∑ _v ∈ B, (r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B) (fun _ _ _ => le_of_lt hr_pos)
        _ = (r : ℝ) * (B.card : ℝ) := by simp [mul_comm]
    linarith
  have hfree_AB1 : BipK44Free A B1 G.Adj :=
    bipK44Free_of_spec hfree (Finset.disjoint_of_subset_right (Finset.filter_subset _ B) hdisj_AB)
  -- Clone B1 -> B2
  obtain ⟨B2, adj2, _, hB2_proj, hadj2_G, hfree2, hdegR2, hdegL2, he2_ge, hclones2, hdisj2⟩ :=
    bip_clone_right A B1 G.Adj hfree_AB1 r (by omega) (fun v hv => (Finset.mem_filter.mp hv).2)
  -- Apply Lemma 3.2 (codegree reduction) to (A, B2, adj2) with m_deg = ⌊DSeq r (m + 1)⌋
  let mDeg : ℕ := Nat.floor (DSeq r (m + 1))
  have hmDeg_le : (mDeg : ℝ) ≤ DSeq r (m + 1) := Nat.floor_le (by unfold DSeq; positivity)
  have hdegL2_le_mDeg : ∀ u ∈ A, degL B2 adj2 u ≤ mDeg := by
    intro u hu
    have h1 : (degL B2 adj2 u : ℝ) ≤ DSeq r (m + 1) := by
      have hle : (degL B2 adj2 u : ℝ) ≤ (degL B1 G.Adj u : ℝ) := by exact_mod_cast hdegL2 u hu
      have hle2 : (degL B1 G.Adj u : ℝ) ≤ (degL B G.Adj u : ℝ) := by
        exact_mod_cast degL_le_of_subset (Finset.filter_subset _ B) G.Adj u
      exact le_trans hle (le_trans hle2 (hmaxA u hu))
    exact Nat.le_floor h1
  obtain ⟨adj3, _, hadj3_sub, he3_ge, hcodeg3⟩ :=
    bip_k44_free_codeg_reduction A B2 adj2 hfree2 mDeg hdegL2_le_mDeg
  -- Two-sided cleaning on (A, B2, adj3) with thresholds Dlow = D_m / 2800 and r' = r / 28
  let r' : ℕ := r / 28
  let Dlow : ℝ := DSeq r m / 2800
  have hDm_pos : 0 < DSeq r m := by unfold DSeq; positivity
  have hE3_ge_A : (DSeq r m / 700) * (A.card : ℝ) ≤ (bipEdges A B2 adj3 : ℝ) := by
    have h1 : (bipEdges A B1 G.Adj : ℝ) ≤ 2 * (bipEdges A B2 adj2 : ℝ) := by exact_mod_cast he2_ge
    have h2 : (bipEdges A B2 adj2 : ℝ) ≤ 7 * (bipEdges A B2 adj3 : ℝ) := by exact_mod_cast he3_ge
    nlinarith only [heA, heB1_ge, h1, h2]
  have hE3_ge_B2 : ((r : ℝ) / 7) * (B2.card : ℝ) ≤ (bipEdges A B2 adj3 : ℝ) := by
    have hB2_edges : (B2.card : ℝ) * (r : ℝ) = (bipEdges A B2 adj2 : ℝ) := by
      have hnat : B2.card * r = bipEdges A B2 adj2 := by
        rw [bipEdges_eq_sum_degR, Finset.sum_congr rfl hdegR2, Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have h2 : (bipEdges A B2 adj2 : ℝ) ≤ 7 * (bipEdges A B2 adj3 : ℝ) := by exact_mod_cast he3_ge
    nlinarith only [hB2_edges, h2]
  have hE3_pos : 0 < (bipEdges A B2 adj3 : ℝ) := by
    have h1 : (bipEdges A B1 G.Adj : ℝ) ≤ 2 * (bipEdges A B2 adj2 : ℝ) := by exact_mod_cast he2_ge
    have h2 : (bipEdges A B2 adj2 : ℝ) ≤ 7 * (bipEdges A B2 adj3 : ℝ) := by exact_mod_cast he3_ge
    have h3 : (0 : ℝ) < (bipEdges A B G.Adj : ℝ) := by exact_mod_cast hE_AB_pos
    nlinarith only [heB1_ge, h1, h2, h3]
  have hclean_cond : (A.card : ℝ) * Dlow + (B2.card : ℝ) * (r' : ℝ) < (bipEdges A B2 adj3 : ℝ) := by
    have hr'_le : (r' : ℝ) ≤ (r : ℝ) / 28 := by
      have h1 : 28 * r' ≤ r := Nat.mul_div_le r 28
      have h1r : 28 * (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
      linarith
    have hB2_nn : (0 : ℝ) ≤ (B2.card : ℝ) := Nat.cast_nonneg _
    have htermB : (B2.card : ℝ) * (r' : ℝ) ≤ (bipEdges A B2 adj3 : ℝ) / 4 := by
      nlinarith only [hr'_le, hB2_nn, hE3_ge_B2]
    have htermA : (A.card : ℝ) * Dlow ≤ (bipEdges A B2 adj3 : ℝ) / 4 := by
      dsimp only [Dlow]
      linarith
    linarith
  obtain ⟨A4, hA4_sub, B4, hB4_sub, hE4_pos, hminA4, hminB4⟩ :=
    bip_clean_two_sided adj3 Dlow (r' : ℝ) (by positivity) (Nat.cast_nonneg _)
      (A.card + B2.card) A B2 (le_refl _) hclean_cond
  -- Verify all hypotheses of case2_random_sampling on (A4, B4, adj3)!
  have hDm1_eq : DSeq r (m + 1) = (2 : ℝ) ^ (tSeq r m * (1 + 1 / (20 * (r : ℝ)))) := by
    unfold DSeq; rw [tSeq_succ]
  have hcodeg4 : ∀ u ∈ A4, ∀ u' ∈ A4, u ≠ u' →
      (codegL B4 adj3 u u' : ℝ) ≤ 4 * ((2 : ℝ) ^ (tSeq r m * (1 + 1 / (20 * (r : ℝ))))) ^ ((3 : ℝ) / 4) := by
    intro u hu u' hu' hne
    have hsub_co : codegL B4 adj3 u u' ≤ codegL B2 adj3 u u' :=
      Finset.card_le_card (Finset.filter_subset_filter _ hB4_sub)
    have h1 : (codegL B4 adj3 u u' : ℝ) ≤ (Nat.ceil (3 * (mDeg : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) := by
      exact_mod_cast le_trans hsub_co (hcodeg3 u (hA4_sub hu) u' (hA4_sub hu') hne)
    have h2 : (Nat.ceil (3 * (mDeg : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) ≤ 3 * (mDeg : ℝ) ^ ((3 : ℝ) / 4) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h3 : (mDeg : ℝ) ^ ((3 : ℝ) / 4) ≤ (DSeq r (m + 1)) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hmDeg_le (by norm_num)
    have h4 : (1 : ℝ) ≤ (DSeq r (m + 1)) ^ ((3 : ℝ) / 4) := by
      apply Real.one_le_rpow _ (by norm_num)
      unfold DSeq
      exact Real.one_le_rpow (by norm_num) (le_trans (by positivity) (tSeq_ge_base r (m + 1) (by omega)))
    rw [← hDm1_eq]
    linarith
  have hclone_cnt4 : ∀ v ∈ B1,
      ((B4.filter (fun w => w.1 = v)).card : ℝ) ≤
        (2 : ℝ) ^ (tSeq r m * (1 + 1 / (20 * (r : ℝ)))) / (r : ℝ) := by
    intro v hv
    have hsub_f : (B4.filter (fun w => w.1 = v)).card ≤ (B2.filter (fun w => w.1 = v)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hB4_sub)
    rw [hclones2 v hv] at hsub_f
    have hdiv_r : ((degR A G.Adj v / r : ℕ) : ℝ) ≤ (degR A G.Adj v : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      have : (degR A G.Adj v / r) * r ≤ degR A G.Adj v := Nat.div_mul_le_self _ r
      exact_mod_cast this
    have hdeg_le : (degR A G.Adj v : ℝ) ≤ DSeq r (m + 1) := hmaxB v (Finset.filter_subset _ B hv)
    have h1 : ((B4.filter (fun w => w.1 = v)).card : ℝ) ≤ ((degR A G.Adj v / r : ℕ) : ℝ) := by
      exact_mod_cast hsub_f
    rw [← hDm1_eq]
    exact le_trans h1 (le_trans hdiv_r (div_le_div_of_nonneg_right hdeg_le (le_of_lt hr_pos)))
  obtain ⟨U', B1', adj_out, _, hU'_sub, hB1'_sub, hadj_out_G, hcard_out, havg_out, hmaxU', hmaxB1'⟩ :=
    case2_random_sampling G A B1 A4 B4
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ B) hdisj_AB)
      hA4_sub (fun w hw => hB2_proj w (hB4_sub hw))
      adj3 (fun u hu w hw h => hadj2_G u (hA4_sub hu) w (hB4_sub hw) (hadj3_sub u w h))
      (bipK44Free_mono hfree2 hA4_sub hB4_sub (fun u _ w _ h => hadj3_sub u w h))
      r r' hr_ge rfl (tSeq r m) (tSeq_ge_base r m (by omega)) hE4_pos
      (fun u hu => ⟨hminA4 u hu, by
        rw [← hDm1_eq]
        have h1 : degL B4 adj3 u ≤ degL B2 adj2 u := by
          unfold degL
          refine Finset.card_le_card (fun w hw => ?_)
          obtain ⟨hwB4, hadj3⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨hB4_sub hwB4, hadj3_sub u w hadj3⟩
        have h2 : (degL B2 adj2 u : ℝ) ≤ DSeq r (m + 1) :=
          le_trans (by exact_mod_cast hdegL2_le_mDeg u (hA4_sub hu)) hmDeg_le
        exact le_trans (by exact_mod_cast h1) h2⟩)
      (fun w hw => ⟨by exact_mod_cast hminB4 w hw, by
        have h1 : degR A4 adj3 w ≤ degR A adj2 w := by
          unfold degR
          refine Finset.card_le_card (fun u hu => ?_)
          obtain ⟨huA4, hadj3⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hA4_sub huA4, hadj3_sub u w hadj3⟩
        rw [hdegR2 w (hB4_sub hw)] at h1
        exact h1⟩)
      hcodeg4 hclone_cnt4
      (fun w₁ hw₁ w₂ hw₂ hfst hne => by
        have hd := hdisj2 w₁ (hB4_sub hw₁) w₂ (hB4_sub hw₂) hfst hne
        rw [Finset.disjoint_left] at hd ⊢
        intro u hu₁ hu₂
        exact hd
          (Finset.mem_filter.mpr ⟨hA4_sub (Finset.mem_filter.mp hu₁).1, hadj3_sub _ _ (Finset.mem_filter.mp hu₁).2⟩)
          (Finset.mem_filter.mpr ⟨hA4_sub (Finset.mem_filter.mp hu₂).1, hadj3_sub _ _ (Finset.mem_filter.mp hu₂).2⟩))
  have hdisj_out : Disjoint U' B1' :=
    Disjoint.mono (Finset.Subset.trans hU'_sub hA4_sub)
      (Finset.Subset.trans hB1'_sub (Finset.filter_subset _ B)) hdisj_AB
  have hcout_le : e3Cout * R / Real.log R ≤ (r' : ℝ) / 2 := by
    have h1 : (r : ℝ) ≤ 29 * (r' : ℝ) := by
      have : r ≤ 29 * r' := by dsimp only [r']; omega
      exact_mod_cast this
    unfold e3Cout
    rw [mul_div_assoc]
    linarith
  have hr_le_29r' : (r : ℝ) ≤ 29 * (r' : ℝ) := by
    have : r ≤ 29 * r' := by dsimp only [r']; omega
    exact_mod_cast this
  refine bip_to_spec_result G U' B1' hdisj_out adj_out hadj_out_G hcard_out
    e3Cout e3Lambda R (le_trans hcout_le (le_of_lt havg_out)) ?_ ?_
  · intro u hu
    have h1 := hmaxU' u hu
    unfold e3Lambda
    linarith
  · intro v hv
    have h1 := hmaxB1' v hv
    unfold e3Lambda
    linarith

/-- **External Theorem E3 (Janzer-Sudakov 2023, Theorem 5.3 for `K_{4,4}`-free graphs)**:
complete constructive-free-of-gaps proof of `Spec.Prop_E3`. -/
theorem janzer_sudakov_almost_regular : Spec.Prop_E3 := by
  refine ⟨e3Cin, e3Cout, e3Lambda, e3R0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold e3Cin; norm_num
  · unfold e3Cout; norm_num
  · unfold e3Lambda; norm_num
  · unfold e3R0; norm_num
  · intro R Δ hR hΔ V _ _ _ G _ hfree hmaxdeg havg_G
    have hR_pos : 0 < R := by unfold e3R0 at hR; linarith
    have hlogR_gt1 : 1 < Real.log R := by
      have h1 : Real.exp 1 < R := by have := Real.exp_one_lt_d9; unfold e3R0 at hR; linarith
      have h2 := Real.log_lt_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hlogR_pos : 0 < Real.log R := by linarith
    have hlogR_le : Real.log R ≤ 2 * R ^ ((1 : ℝ) / 2) := by
      have hz := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR_pos ((1 : ℝ) / 2))
      rw [Real.log_rpow hR_pos] at hz
      linarith
    have hRdiv_ge : 1000 ≤ R / Real.log R := by
      rw [le_div_iff₀ hlogR_pos]
      have hsqrt : (2000 : ℝ) ≤ R ^ ((1 : ℝ) / 2) := by
        calc
          (2000 : ℝ) = ((4000000 : ℝ) ^ ((1 : ℝ) / 2)) := by
            have h1 : (4000000 : ℝ) = (2000 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          _ ≤ R ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hR (by norm_num)
      have hsq : R ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 2) = R := by
        rw [← Real.rpow_add hR_pos]; norm_num
      nlinarith only [hlogR_le, hsqrt, hsq]
    let r : ℕ := Nat.ceil (R / Real.log R)
    have hr_ge : 1000 ≤ r := by
      have h1 : (1000 : ℝ) ≤ (r : ℝ) := le_trans hRdiv_ge (Nat.le_ceil _)
      exact_mod_cast h1
    have hr_ge_R : R / Real.log R ≤ (r : ℝ) := Nat.le_ceil _
    have hr_lt : (r : ℝ) < R / Real.log R + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr_le1 : (r : ℝ) ≤ 2 * (R / Real.log R) := by linarith
    have hr_leR : (r : ℝ) ≤ R := by
      have h1 : R / Real.log R ≤ R / 2 := by
        have hlog2 : 2 < Real.log R := by
          have h1 : Real.exp 2 < R := by
            have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
            have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            unfold e3R0 at hR
            nlinarith only [he, he2, Real.exp_pos 1, hR]
          have h2 := Real.log_lt_log (Real.exp_pos 2) h1
          rwa [Real.log_exp] at h2
        exact div_le_div_of_nonneg_left (le_of_lt hR_pos) (by norm_num) (le_of_lt hlog2)
      unfold e3R0 at hR
      linarith
    -- Split vertices into Vlow (degree < 2^(100 r)) and Vhigh (degree ≥ 2^(100 r))
    let Vlow : Finset V := Finset.univ.filter (fun v => (G.degree v : ℝ) < (2 : ℝ) ^ (100 * r))
    let Vhigh : Finset V := Finset.univ.filter (fun v => ¬ (G.degree v : ℝ) < (2 : ℝ) ^ (100 * r))
    have hdisj_LH : Disjoint Vlow Vhigh := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion_LH : Vlow ∪ Vhigh = Finset.univ := by
      ext v; simp only [Vlow, Vhigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsplit_all :
        2 * (G.edgeFinset.card : ℝ) =
          (bipEdges Vlow Vlow G.Adj : ℝ) +
          ((bipEdges Vhigh Vhigh G.Adj : ℝ) + 2 * (bipEdges Vhigh Vlow G.Adj : ℝ)) := by
      have h1 := bipEdges_union_self G hdisj_LH
      rw [hunion_LH, bipEdges_univ_eq_twice_edges, bipEdges_symm_graph G Vlow Vhigh] at h1
      have h1r : (2 * G.edgeFinset.card : ℝ) =
          (bipEdges Vlow Vlow G.Adj : ℝ) + (bipEdges Vhigh Vhigh G.Adj : ℝ) +
            2 * (bipEdges Vhigh Vlow G.Adj : ℝ) := by
        exact_mod_cast h1
      linarith
    by_cases hlow_heavy : (G.edgeFinset.card : ℝ) ≤ (bipEdges Vlow Vlow G.Adj : ℝ)
    · have hloglog_ge1 : 1 ≤ Real.log (Real.log Δ + 2) := by
        have hlog4 : 1 < Real.log Δ := by
          have h1 : Real.exp 1 < Δ := by have := Real.exp_one_lt_d9; linarith
          have h2 := Real.log_lt_log (Real.exp_pos 1) h1
          rwa [Real.log_exp] at h2
        have h1 : Real.exp 1 < Real.log Δ + 2 := by have := Real.exp_one_lt_d9; linarith
        have h2 := Real.log_lt_log (Real.exp_pos 1) h1
        rw [Real.log_exp] at h2
        exact le_of_lt h2
      have hVlow_avg : (e3Cin / 2) * R ^ 2 * (Vlow.card : ℝ) ≤ (bipEdges Vlow Vlow G.Adj : ℝ) := by
        have hVlow_le : (Vlow.card : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_le_univ Vlow
        have h1 : e3Cin * R ^ 2 * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
          have hbase : 0 ≤ e3Cin * R ^ 2 * (Fintype.card V : ℝ) := by unfold e3Cin; positivity
          have hmul : e3Cin * R ^ 2 * (Fintype.card V : ℝ) * 1 ≤
              e3Cin * R ^ 2 * (Fintype.card V : ℝ) * Real.log (Real.log Δ + 2) :=
            mul_le_mul_of_nonneg_left hloglog_ge1 hbase
          linarith
        have hpos_c : 0 ≤ (e3Cin / 2) * R ^ 2 := by unfold e3Cin; positivity
        nlinarith only [hlow_heavy, h1, hVlow_le, hpos_c]
      have hVlow_ne : Vlow.Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        have hE0 : bipEdges Vlow Vlow G.Adj = 0 := by rw [h0]; rfl
        have hGpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
          have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
          have : 0 < e3Cin * R ^ 2 * Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) := by
            unfold e3Cin; positivity
          linarith
        rw [hE0, Nat.cast_zero] at hlow_heavy
        linarith
      exact case1_low_degree_almost_regular G R hR r hr_ge hr_le1 hr_leR Vlow hVlow_ne
        (fun v hv => (Finset.mem_filter.mp hv).2) hVlow_avg
    · push Not at hlow_heavy
      have hhigh_heavy : (G.edgeFinset.card : ℝ) ≤
          (bipEdges Vhigh Vhigh G.Adj : ℝ) + 2 * (bipEdges Vhigh Vlow G.Adj : ℝ) := by linarith
      exact case2_high_degree_almost_regular G hfree R Δ hR hΔ hmaxdeg r hr_ge hr_ge_R hr_leR
        havg_G Vhigh Vlow hdisj_LH.symm (by rw [Finset.union_comm]; exact hunion_LH)
        (fun v hv => by have := (Finset.mem_filter.mp hv).2; linarith)
        (fun v hv => (Finset.mem_filter.mp hv).2)
        hhigh_heavy

end Case2HighDegreeAndMain

end Conjectures.Erdos.P585
