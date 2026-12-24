import Mathlib

/-!
# Deterministic Combinatorial Engines for Sections 3, 4, and 5 of Erdős Problem #585

This module formalizes four core deterministic combinatorial engines from
Wang and Yu (2026), A Solution to Erdős's Problem on Edge-Disjoint Cycles
(hexagon:2612.05410v1):

1. Section 3 K_{4,4}-Free Auxiliary Graph Block-Size Bound (p. 4):
   `kbb_free_common_labels_lt`, `kbb_free_bad_labels_le`, `k44_free_small_blocks`,
   `good_label_components_lt_b`, `connected_subsets_card_le`.
2. Section 5 Proposition 2.1 Maximizer Conductance Lemma (p. 9):
   `maximizer_cut_bound`, `maximizer_min_degree`, `maximizer_conductance_bound`,
   `maximizer_conductance_log_penalty`, `maximizer_conductance_nonincreasing_penalty`.
3. Section 4 BFS-Tree Block-Outdegree Orientation Theorem (p. 5):
   `bfs_block_orientation`, `bfs_ball_edge_bound`, `bfs_ball_growth_and_degeneracy`.
4. Section 5 Lemma 5.4 Deterministic Trail Decomposition and Block-Preserving Pairing (pp. 8-9):
   `block_preserving_trail_decomposition`, `block_preserving_signing_beta_bound`.
-/

open scoped BigOperators
open Finset SimpleGraph

namespace Conjectures.Erdos.P585

/-!
## Part 1: Section 3 K_{4,4}-Free Auxiliary Graph Block-Size Bound
-/

/-- A bipartite incidence relation between left vertices `L` and right labels `R`
is `K_{b,b}`-free if no `b`-subset of `L` and `b`-subset of `R` are completely adjacent. -/
def IsBipartiteKbbFree {L R : Type*} (adj : L → R → Prop) (b : ℕ) : Prop :=
  ¬ ∃ (A : Finset L) (B : Finset R),
      A.card = b ∧ B.card = b ∧ ∀ x ∈ A, ∀ y ∈ B, adj x y

/-- In a `K_{b,b}`-free bipartite incidence relation, every `b`-subset of left vertices
lies in fewer than `b` right label neighborhoods (hence at most `b - 1`). -/
theorem kbb_free_common_labels_lt {L R : Type*} [Fintype R]
    (adj : L → R → Prop) [∀ x y, Decidable (adj x y)]
    {b : ℕ} (hfree : IsBipartiteKbbFree adj b)
    (A : Finset L) (hA : A.card = b) :
    (Finset.univ.filter (fun y : R => ∀ x ∈ A, adj x y)).card ≤ b - 1 := by
  by_contra hlt
  have hge : b ≤ (Finset.univ.filter (fun y : R => ∀ x ∈ A, adj x y)).card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
  apply hfree
  refine ⟨A, B, hA, hBcard, fun x hx y hy => ?_⟩
  have hy' := hBsub hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
  exact hy' x hx

/-- Double-counting bound: if a bipartite relation is `K_{b,b}`-free and `F` is a family
of at most `K` subsets of `L` each of cardinality `b`, then at most `(b - 1) * K`
right labels contain some set in `F`. -/
theorem kbb_free_bad_labels_le {L R : Type*} [Fintype R] [DecidableEq R]
    (adj : L → R → Prop) [∀ x y, Decidable (adj x y)]
    {b K : ℕ} (hfree : IsBipartiteKbbFree adj b)
    (F : Finset (Finset L)) (hFcard : F.card ≤ K) (hFb : ∀ A ∈ F, A.card = b) :
    (Finset.univ.filter (fun y : R => ∃ A ∈ F, ∀ x ∈ A, adj x y)).card ≤ (b - 1) * K := by
  have hsub :
      Finset.univ.filter (fun y : R => ∃ A ∈ F, ∀ x ∈ A, adj x y) ⊆
        F.biUnion (fun A => Finset.univ.filter (fun y : R => ∀ x ∈ A, adj x y)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hy ⊢
    exact hy
  calc
    (Finset.univ.filter (fun y : R => ∃ A ∈ F, ∀ x ∈ A, adj x y)).card
        ≤ (F.biUnion (fun A => Finset.univ.filter (fun y : R => ∀ x ∈ A, adj x y))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ A ∈ F, (Finset.univ.filter (fun y : R => ∀ x ∈ A, adj x y)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ F, (b - 1) :=
          Finset.sum_le_sum (fun A hA => kbb_free_common_labels_lt adj hfree A (hFb A hA))
    _ = F.card * (b - 1) := by simp
    _ = (b - 1) * F.card := Nat.mul_comm _ _
    _ ≤ (b - 1) * K := Nat.mul_le_mul_left _ hFcard

/-- Avoiding a vertex in an induced walk transfers reachability to the erased subset. -/
private lemma reachable_induce_erase_of_walk {L : Type*} [DecidableEq L] {H : SimpleGraph L}
    {S : Finset L} {v : L} {a b : ↥(S : Set L)}
    (p : (H.induce (S : Set L)).Walk a b)
    (havoid : ∀ u ∈ p.support, u.val ≠ v) :
    (H.induce ((S.erase v : Finset L) : Set L)).Reachable
      ⟨a.val, Finset.mem_erase.mpr ⟨havoid a p.start_mem_support, a.property⟩⟩
      ⟨b.val, Finset.mem_erase.mpr ⟨havoid b p.end_mem_support, b.property⟩⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q ih =>
    have hx : x.val ≠ v := havoid x (by simp)
    have hy : y.val ≠ v := havoid y (by simp [Walk.start_mem_support])
    have hq : ∀ u ∈ q.support, u.val ≠ v := fun u hu => havoid u (by simp [hu])
    have hadj : (H.induce ((S.erase v : Finset L) : Set L)).Adj
        ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
        ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩ := hxy
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) (ih hq)

/-- Every finite connected induced subgraph on at least 2 vertices contains a vertex
whose removal leaves the induced subgraph connected (namely, a vertex of maximum
distance from a chosen root). -/
theorem exists_erase_connected {L : Type*} [DecidableEq L] (H : SimpleGraph L)
    {S : Finset L} (hconn : (H.induce (S : Set L)).Connected) (hcard : 2 ≤ S.card) :
    ∃ v ∈ S, (H.induce ((S.erase v : Finset L) : Set L)).Connected := by
  obtain ⟨⟨r, hr⟩⟩ := hconn.nonempty
  let G_S := H.induce (S : Set L)
  let r' : ↥(S : Set L) := ⟨r, hr⟩
  have hne_univ : (Finset.univ : Finset ↥(S : Set L)).Nonempty := ⟨r', Finset.mem_univ _⟩
  obtain ⟨v', _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u => G_S.dist r' u) hne_univ
  have hv_ne_r : v' ≠ r' := by
    have hgt1 : 1 < S.card := by omega
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp hgt1
    have hex : ∃ u : ↥(S : Set L), u ≠ r' := by
      by_cases h1 : u1 = r
      · exact ⟨⟨u2, hu2⟩, fun h => hne (by rw [h1]; exact congrArg Subtype.val h.symm)⟩
      · exact ⟨⟨u1, hu1⟩, fun h => h1 (congrArg Subtype.val h)⟩
    obtain ⟨u, hu⟩ := hex
    have hpos : 0 < G_S.dist r' u := by
      have hne0 : G_S.dist r' u ≠ 0 :=
        SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨Ne.symm hu, hconn r' u⟩
      omega
    have hle : G_S.dist r' u ≤ G_S.dist r' v' := hvmax u (Finset.mem_univ u)
    intro heq
    rw [heq, SimpleGraph.dist_self] at hle
    omega
  have hr_er : r ∈ S.erase v'.val := Finset.mem_erase.mpr ⟨fun h => hv_ne_r (Subtype.ext h.symm), hr⟩
  refine ⟨v'.val, v'.property, { preconnected := ?_, nonempty := ⟨⟨r, hr_er⟩⟩ }⟩
  intro x y
  have hreach_from_r : ∀ z : ↥((S.erase v'.val : Finset L) : Set L),
      (H.induce ((S.erase v'.val : Finset L) : Set L)).Reachable ⟨r, hr_er⟩ z := by
    intro z
    have hzS : z.val ∈ S := Finset.mem_of_mem_erase z.property
    have hz_ne_v : z.val ≠ v'.val := (Finset.mem_erase.mp z.property).1
    let z' : ↥(S : Set L) := ⟨z.val, hzS⟩
    obtain ⟨p, hp⟩ := (hconn r' z').exists_walk_length_eq_dist
    change p.length = G_S.dist r' z' at hp
    have havoid : ∀ u ∈ p.support, u.val ≠ v'.val := by
      intro u hu huv
      have hu_eq : u = v' := Subtype.ext huv
      subst hu_eq
      let pref := p.takeUntil u hu
      have hlen_le : pref.length ≤ p.length := Walk.length_takeUntil_le_length p hu
      have hdist_le : G_S.dist r' u ≤ pref.length := SimpleGraph.dist_le pref
      have hmax_z : G_S.dist r' z' ≤ G_S.dist r' u := hvmax z' (Finset.mem_univ z')
      have hlen_eq : pref.length = p.length := by omega
      have hdrop : (p.dropUntil u hu).length = 0 := by
        have hsum := congrArg Walk.length (Walk.take_spec p hu)
        rw [Walk.length_append] at hsum
        change pref.length + (p.dropUntil u hu).length = p.length at hsum
        omega
      have hu_eq_z : u = z' := Walk.eq_of_length_eq_zero hdrop
      exact hz_ne_v (congrArg Subtype.val hu_eq_z).symm
    exact reachable_induce_erase_of_walk p havoid
  exact SimpleGraph.Reachable.trans (hreach_from_r x).symm (hreach_from_r y)

/-- Any connected induced subgraph of cardinality at least `b ≥ 1` contains a connected
induced subgraph of cardinality exactly `b`. -/
theorem exists_connected_subset_card_eq {L : Type*} [DecidableEq L] (H : SimpleGraph L)
    {b : ℕ} (hb : 1 ≤ b) :
    ∀ k : ℕ, ∀ S : Finset L,
      S.card = b + k → (H.induce (S : Set L)).Connected →
      ∃ A ⊆ S, A.card = b ∧ (H.induce (A : Set L)).Connected := by
  intro k
  induction k with
  | zero =>
    intro S hS hconn
    exact ⟨S, Finset.Subset.refl S, by omega, hconn⟩
  | succ k ih =>
    intro S hS hconn
    have h2 : 2 ≤ S.card := by omega
    obtain ⟨v, hv, hconn'⟩ := exists_erase_connected H hconn h2
    have hcard' : (S.erase v).card = b + k := by
      rw [Finset.card_erase_of_mem hv]
      omega
    obtain ⟨A, hAsub, hAcard, hAconn⟩ := ih (S.erase v) hcard' hconn'
    exact ⟨A, Finset.Subset.trans hAsub (Finset.erase_subset v S), hAcard, hAconn⟩

/-- Every surviving (good) right label whose neighborhood contains no connected `b`-subset
in `H_aux` has every induced connected component of size strictly less than `b`. -/
theorem good_label_components_lt_b {L : Type*} [DecidableEq L] (H_aux : SimpleGraph L)
    {b : ℕ} (hb : 1 ≤ b) (N_y : Finset L)
    (hgood : ¬ ∃ A ⊆ N_y, A.card = b ∧ (H_aux.induce (A : Set L)).Connected)
    (C : Finset L) (hCsub : C ⊆ N_y) (hCconn : (H_aux.induce (C : Set L)).Connected) :
    C.card < b := by
  by_contra hge
  push Not at hge
  obtain ⟨A, hAsub, hAcard, hAconn⟩ :=
    exists_connected_subset_card_eq H_aux hb (C.card - b) C (by omega) hCconn
  exact hgood ⟨A, Finset.Subset.trans hAsub hCsub, hAcard, hAconn⟩

/-- Section 3 `K_{4,4}`-Free Auxiliary Graph Block-Size Bound (p. 4 of 2612.05410v1):
If a bipartite graph between `L` and right labels `R` is `K_{4,4}`-free, then:
1. Every 4-subset of `L` lies in at most 3 right label neighborhoods.
2. If the auxiliary graph `H_aux` on `L` has at most `K` connected 4-subsets, then at most
   `3 * K` right labels contain a connected 4-subset.
3. For every surviving right label `y` not containing a connected 4-subset, every connected
   component induced by `y`'s neighborhood in `H_aux` has size at most 3 (strictly less than 4). -/
theorem k44_free_small_blocks {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (adj : L → R → Prop) [∀ x y, Decidable (adj x y)]
    (H_aux : SimpleGraph L)
    (hfree : IsBipartiteKbbFree adj 4)
    (K : ℕ)
    (F4 : Finset (Finset L))
    (hF4_eq : ∀ A : Finset L, A ∈ F4 ↔ A.card = 4 ∧ (H_aux.induce (A : Set L)).Connected)
    (hF4_le : F4.card ≤ K) :
    (∀ A : Finset L, A.card = 4 →
      (Finset.univ.filter (fun y : R => ∀ x ∈ A, adj x y)).card ≤ 3) ∧
    (Finset.univ.filter (fun y : R => ∃ A ∈ F4, ∀ x ∈ A, adj x y)).card ≤ 3 * K ∧
    (∀ y : R, ¬ (∃ A ∈ F4, ∀ x ∈ A, adj x y) →
      ∀ C : Finset L, (∀ x ∈ C, adj x y) → (H_aux.induce (C : Set L)).Connected → C.card ≤ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    convert kbb_free_common_labels_lt adj hfree A hA
  · have hF4_card : ∀ A ∈ F4, A.card = 4 := fun A hA => ((hF4_eq A).mp hA).1
    convert kbb_free_bad_labels_le adj hfree F4 hF4_le hF4_card
  · intro y hy C hC hCconn
    let N_y : Finset L := Finset.univ.filter (fun x => adj x y)
    have hCsub : C ⊆ N_y := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hC x hx⟩
    have hgood : ¬ ∃ A ⊆ N_y, A.card = 4 ∧ (H_aux.induce (A : Set L)).Connected := by
      rintro ⟨A, hAsub, hAcard, hAconn⟩
      apply hy
      refine ⟨A, (hF4_eq A).mpr ⟨hAcard, hAconn⟩, fun x hx => ?_⟩
      exact (Finset.mem_filter.mp (hAsub hx)).2
    have hlt := good_label_components_lt_b H_aux (by decide : 1 ≤ 4) N_y hgood C hCsub hCconn
    omega

/-- Counting connected `b`-subsets in an auxiliary graph of maximum degree at most `Delta`
by growing one vertex at a time (p. 4 of 2612.05410v1):
there are at most `(b - 1)! * |L| * Delta ^ (b - 1)` connected `b`-subsets. -/
theorem connected_subsets_card_le {L : Type*} [Fintype L] [DecidableEq L]
    (H : SimpleGraph L) [DecidableRel H.Adj]
    {Delta : ℕ} (hdeg : ∀ v : L, (H.neighborFinset v).card ≤ Delta) :
    ∀ b : ℕ, 1 ≤ b →
      ∀ F : Finset (Finset L),
        (∀ A : Finset L, A ∈ F → A.card = b ∧ (H.induce (A : Set L)).Connected) →
        F.card ≤ (b - 1).factorial * Fintype.card L * Delta ^ (b - 1) := by
  intro b hb
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  induction m with
  | zero =>
    intro F hF
    simp only [Nat.add_sub_cancel, Nat.factorial_zero, pow_zero, one_mul, mul_one]
    have hsub : F ⊆ Finset.univ.image (fun x : L => ({x} : Finset L)) := by
      intro A hA
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hF A hA).1
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    calc
      F.card ≤ (Finset.univ.image (fun x : L => ({x} : Finset L))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset L).card := Finset.card_image_le
      _ = Fintype.card L := Finset.card_univ
  | succ m ih =>
    intro F hF
    classical
    let Fprev : Finset (Finset L) :=
      Finset.univ.filter (fun A : Finset L => A.card = m + 1 ∧ (H.induce (A : Set L)).Connected)
    have hFprev_bound :
        Fprev.card ≤ m.factorial * Fintype.card L * Delta ^ m := by
      have h := ih (by omega) Fprev (fun A hA => (Finset.mem_filter.mp hA).2)
      simpa using h
    have hsub :
        F ⊆ Fprev.biUnion (fun A =>
          (A.biUnion (fun u => H.neighborFinset u)).image (fun v => insert v A)) := by
      intro B hB
      obtain ⟨hBcard, hBconn⟩ := hF B hB
      have h2 : 2 ≤ B.card := by omega
      obtain ⟨v, hv, hconn'⟩ := exists_erase_connected H hBconn h2
      let A := B.erase v
      have hAcard : A.card = m + 1 := by
        rw [Finset.card_erase_of_mem hv]
        omega
      have hA_in : A ∈ Fprev := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAcard, hconn'⟩
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hwA⟩ := hA_ne
      have hwB : w ∈ B := Finset.mem_of_mem_erase hwA
      have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hwA).1
      obtain ⟨p⟩ := hBconn ⟨v, hv⟩ ⟨w, hwB⟩
      have h_exists_nbr : ∃ u ∈ A, H.Adj u v := by
        cases p with
        | nil => exact absurd rfl hw_ne_v
        | @cons _ y _ hvy _ =>
          have hy_ne_v : y.val ≠ v := fun heq => H.ne_of_adj hvy heq.symm
          exact ⟨y.val, Finset.mem_erase.mpr ⟨hy_ne_v, y.property⟩, hvy.symm⟩
      obtain ⟨u, huA, huv⟩ := h_exists_nbr
      refine Finset.mem_biUnion.mpr ⟨A, hA_in, Finset.mem_image.mpr ⟨v, ?_, Finset.insert_erase hv⟩⟩
      exact Finset.mem_biUnion.mpr ⟨u, huA, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩
    have hstep :
        F.card ≤ Fprev.card * ((m + 1) * Delta) := by
      calc
        F.card
            ≤ (Fprev.biUnion (fun A =>
                (A.biUnion (fun u => H.neighborFinset u)).image (fun v => insert v A))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ A ∈ Fprev,
              ((A.biUnion (fun u => H.neighborFinset u)).image (fun v => insert v A)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ A ∈ Fprev, (A.biUnion (fun u => H.neighborFinset u)).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ ≤ ∑ A ∈ Fprev, ∑ u ∈ A, (H.neighborFinset u).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
        _ ≤ ∑ A ∈ Fprev, ∑ _u ∈ A, Delta :=
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun u _ => hdeg u))
        _ = ∑ A ∈ Fprev, A.card * Delta := by simp
        _ = ∑ _A ∈ Fprev, (m + 1) * Delta := by
              refine Finset.sum_congr rfl (fun A hA => ?_)
              rw [(Finset.mem_filter.mp hA).2.1]
        _ = Fprev.card * ((m + 1) * Delta) := by simp
    calc
      F.card ≤ Fprev.card * ((m + 1) * Delta) := hstep
      _ ≤ (m.factorial * Fintype.card L * Delta ^ m) * ((m + 1) * Delta) :=
            Nat.mul_le_mul_right _ hFprev_bound
      _ = (m + 1).factorial * Fintype.card L * Delta ^ (m + 1) := by
            rw [Nat.factorial_succ, pow_succ]
            ring

/-!
## Part 2: Section 5 Proposition 2.1 Maximizer Conductance Lemma
-/

/-- Undirected edges of `G` with both endpoints in `S`. -/
def inducedEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

/-- Undirected edges of `G` with one endpoint in `S` and one endpoint in `T`. -/
def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∃ u ∈ S, u ∈ e) ∧ (∃ v ∈ T, v ∈ e))

/-- Degree of vertex `v` inside the induced subgraph on `J`. -/
def inducedDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ J).card

/-- Volume of `S` inside the induced subgraph on `J`. -/
def inducedVol {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J S : Finset V) : ℕ :=
  ∑ v ∈ S, inducedDeg G J v

/-- Edge partition identity: for `S ⊆ J`, every edge inside `J` lies in exactly one of
`inducedEdges G S`, `inducedEdges G (J \ S)`, or `cutEdges G S (J \ S)`. -/
theorem inducedEdges_card_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J S : Finset V} (hSJ : S ⊆ J) :
    (inducedEdges G J).card =
      (inducedEdges G S).card + (inducedEdges G (J \ S)).card + (cutEdges G S (J \ S)).card := by
  have hd12 : Disjoint (inducedEdges G S) (inducedEdges G (J \ S)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      have ha1 : a ∈ S := (Finset.mem_filter.mp he1).2 a (by simp)
      have ha2 : a ∈ J \ S := (Finset.mem_filter.mp he2).2 a (by simp)
      exact (Finset.mem_sdiff.mp ha2).2 ha1
  have hd13 : Disjoint (inducedEdges G S) (cutEdges G S (J \ S)) := by
    rw [Finset.disjoint_left]
    intro e he1 he3
    obtain ⟨_, v, hv, hve⟩ := (Finset.mem_filter.mp he3).2
    have hvS : v ∈ S := (Finset.mem_filter.mp he1).2 v hve
    exact (Finset.mem_sdiff.mp hv).2 hvS
  have hd23 : Disjoint (inducedEdges G (J \ S)) (cutEdges G S (J \ S)) := by
    rw [Finset.disjoint_left]
    intro e he2 he3
    obtain ⟨⟨u, hu, hue⟩, _⟩ := (Finset.mem_filter.mp he3).2
    have huJS : u ∈ J \ S := (Finset.mem_filter.mp he2).2 u hue
    exact (Finset.mem_sdiff.mp huJS).2 hu
  have hunion :
      inducedEdges G J = (inducedEdges G S ∪ inducedEdges G (J \ S)) ∪ cutEdges G S (J \ S) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [inducedEdges, cutEdges, Finset.mem_union, Finset.mem_filter, Sym2.mem_iff]
      constructor
      · rintro ⟨he, hJ⟩
        have ha : a ∈ J := hJ a (Or.inl rfl)
        have hb : b ∈ J := hJ b (Or.inr rfl)
        by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
        · left; left; exact ⟨he, by rintro v (rfl | rfl) <;> assumption⟩
        · right; exact ⟨he, ⟨a, haS, Or.inl rfl⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbS⟩, Or.inr rfl⟩⟩
        · right; exact ⟨he, ⟨b, hbS, Or.inr rfl⟩, ⟨a, Finset.mem_sdiff.mpr ⟨ha, haS⟩, Or.inl rfl⟩⟩
        · left; right; exact ⟨he, by
            rintro v (rfl | rfl)
            · exact Finset.mem_sdiff.mpr ⟨ha, haS⟩
            · exact Finset.mem_sdiff.mpr ⟨hb, hbS⟩⟩
      · rintro ((⟨he, hS⟩ | ⟨he, hJS⟩) | ⟨he, ⟨u, huS, huab⟩, ⟨v, hvJS, hvab⟩⟩)
        · exact ⟨he, fun x hx => hSJ (hS x hx)⟩
        · exact ⟨he, fun x hx => (Finset.mem_sdiff.mp (hJS x hx)).1⟩
        · refine ⟨he, ?_⟩
          rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl
          · exfalso; exact (Finset.mem_sdiff.mp hvJS).2 huS
          · rintro x (rfl | rfl)
            · exact hSJ huS
            · exact (Finset.mem_sdiff.mp hvJS).1
          · rintro x (rfl | rfl)
            · exact (Finset.mem_sdiff.mp hvJS).1
            · exact hSJ huS
          · exfalso; exact (Finset.mem_sdiff.mp hvJS).2 huS
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12]

/-- Removing a single vertex `v ∈ J` removes exactly `inducedDeg G J v` edges from `inducedEdges G J`. -/
theorem inducedEdges_card_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J : Finset V} {v : V} (hv : v ∈ J) :
    (inducedEdges G J).card = (inducedEdges G (J.erase v)).card + inducedDeg G J v := by
  have hpart := inducedEdges_card_partition G (Finset.singleton_subset_iff.mpr hv)
  have hsdiff : J \ {v} = J.erase v := by
    ext x
    simp [Finset.mem_erase, Finset.mem_sdiff, and_comm]
  rw [hsdiff] at hpart
  have hsing : (inducedEdges G {v}).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [inducedEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff, Finset.mem_singleton] at he
      have ha : a = v := he.2 a (Or.inl rfl)
      have hb : b = v := he.2 b (Or.inr rfl)
      subst ha; subst hb
      exact G.ne_of_adj he.1 rfl
  have hcut : (cutEdges G {v} (J.erase v)).card = inducedDeg G J v := by
    let f : V → Sym2 V := fun u => s(v, u)
    have hbij : cutEdges G {v} (J.erase v) = (G.neighborFinset v ∩ J).image f := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.mem_singleton, Finset.mem_erase, Finset.mem_image, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset, Sym2.mem_iff, f]
        constructor
        · rintro ⟨hadj, ⟨u, rfl, (rfl | rfl)⟩, ⟨w, ⟨hwv, hwJ⟩, (rfl | rfl)⟩⟩
          · exact absurd rfl hwv
          · exact ⟨w, ⟨hadj, hwJ⟩, rfl⟩
          · exact ⟨w, ⟨hadj.symm, hwJ⟩, Sym2.eq_swap⟩
          · exact absurd rfl hwv
        · rintro ⟨w, ⟨hvw, hwJ⟩, heq⟩
          have hwv : w ≠ v := fun h => G.ne_of_adj hvw h.symm
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hvw, ⟨v, rfl, Or.inl rfl⟩, ⟨w, ⟨hwv, hwJ⟩, Or.inr rfl⟩⟩
          · exact ⟨hvw.symm, ⟨v, rfl, Or.inr rfl⟩, ⟨w, ⟨hwv, hwJ⟩, Or.inl rfl⟩⟩
    rw [hbij, inducedDeg, Finset.card_image_of_injOn]
    intro x _ y _ hxy
    rcases Sym2.eq_iff.mp hxy with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  rw [hsing, hcut] at hpart
  omega

/-- Handshaking identity on `J`: `inducedVol G J J = 2 * (inducedEdges G J).card`. -/
theorem inducedVol_self_eq_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :
    inducedVol G J J = 2 * (inducedEdges G J).card := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have he : inducedEdges G ∅ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.notMem_empty a ((Finset.mem_filter.mp he).2 a (by simp))
    simp [inducedVol, he]
  | @insert v S hvS ih =>
    have hv_mem : v ∈ insert v S := Finset.mem_insert_self v S
    have herase : (insert v S).erase v = S := Finset.erase_insert hvS
    have hedge := inducedEdges_card_erase G hv_mem
    rw [herase] at hedge
    have hvol :
        inducedVol G (insert v S) (insert v S) =
          inducedVol G S S + 2 * inducedDeg G (insert v S) v := by
      unfold inducedVol
      rw [Finset.sum_insert hvS]
      have hsum :
          ∑ x ∈ S, inducedDeg G (insert v S) x =
            ∑ x ∈ S, inducedDeg G S x + inducedDeg G (insert v S) v := by
        have hstep : ∀ x ∈ S,
            inducedDeg G (insert v S) x =
              inducedDeg G S x + if G.Adj v x then 1 else 0 := by
          intro x _
          unfold inducedDeg
          by_cases h : G.Adj v x
          · have hv_nbr : v ∈ G.neighborFinset x :=
              (SimpleGraph.mem_neighborFinset G x v).mpr h.symm
            have hset : G.neighborFinset x ∩ insert v S = insert v (G.neighborFinset x ∩ S) := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hz, rfl | hzS⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hz, hzS⟩
              · rintro (rfl | ⟨hz, hzS⟩)
                · exact ⟨hv_nbr, Or.inl rfl⟩
                · exact ⟨hz, Or.inr hzS⟩
            rw [hset, Finset.card_insert_of_notMem (fun h' => hvS (Finset.mem_inter.mp h').2)]
            simp [h]
          · have hset : G.neighborFinset x ∩ insert v S = G.neighborFinset x ∩ S := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hz, rfl | hzS⟩
                · exact absurd ((SimpleGraph.mem_neighborFinset G x z).mp hz).symm h
                · exact ⟨hz, hzS⟩
              · rintro ⟨hz, hzS⟩
                exact ⟨hz, Or.inr hzS⟩
            rw [hset]
            simp [h]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        unfold inducedDeg
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert]
        constructor
        · rintro ⟨hxS, hvx⟩
          exact ⟨hvx, Or.inr hxS⟩
        · rintro ⟨hvx, rfl | hxS⟩
          · exact absurd rfl (G.ne_of_adj hvx)
          · exact ⟨hxS, hvx⟩
      rw [hsum]
      omega
    rw [hvol, ih, hedge]
    omega

/-- Volume additivity for `S ⊆ J`. -/
theorem inducedVol_add_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J S : Finset V} (hSJ : S ⊆ J) :
    inducedVol G J S + inducedVol G J (J \ S) = inducedVol G J J := by
  unfold inducedVol
  rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSJ]

/-- Existence of a nonempty maximizer of any real-valued objective on nonempty vertex subsets. -/
theorem exists_nonempty_maximizer {V : Type*} [Fintype V] [Nonempty V]
    (obj : Finset V → ℝ) :
    ∃ J : Finset V, J.Nonempty ∧ ∀ K : Finset V, K.Nonempty → obj K ≤ obj J := by
  classical
  let nonemp : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  have hne : nonemp.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty v⟩⟩
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image nonemp obj hne
  exact ⟨J, (Finset.mem_filter.mp hJ).2, fun K hK =>
    hmax K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)⟩

/-- Section 5 Proposition 2.1 Exact Maximizer Cut Bound (p. 9 of 2612.05410v1):
For any positive penalty function `w : ℕ → ℝ`, if nonempty `J ⊆ V` maximizes
`e(K) / (|K| * w(|K|))` over all nonempty `K ⊆ V`, then for every nonempty proper
subset `S ⊂ J`, the cut `e_J(S, J \ S)` satisfies the exact variational lower bound. -/
theorem maximizer_cut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℕ → ℝ) (hw_pos : ∀ k, 1 ≤ k → 0 < w k)
    {J : Finset V} (hJne : J.Nonempty)
    (hmax : ∀ K : Finset V, K.Nonempty →
      ((inducedEdges G K).card : ℝ) / ((K.card : ℝ) * w K.card) ≤
        ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card))
    {S : Finset V} (hSJ : S ⊆ J) (hSne : S.Nonempty) (hJSne : (J \ S).Nonempty) :
    ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) *
        ((J.card : ℝ) * w J.card - (S.card : ℝ) * w S.card -
          ((J \ S).card : ℝ) * w (J \ S).card) ≤
      ((cutEdges G S (J \ S)).card : ℝ) := by
  have hJpos : (0 : ℝ) < (J.card : ℝ) * w J.card :=
    mul_pos (Nat.cast_pos.mpr hJne.card_pos) (hw_pos J.card hJne.card_pos)
  have hSpos : (0 : ℝ) < (S.card : ℝ) * w S.card :=
    mul_pos (Nat.cast_pos.mpr hSne.card_pos) (hw_pos S.card hSne.card_pos)
  have hJSpos : (0 : ℝ) < ((J \ S).card : ℝ) * w (J \ S).card :=
    mul_pos (Nat.cast_pos.mpr hJSne.card_pos) (hw_pos (J \ S).card hJSne.card_pos)
  have heS : ((inducedEdges G S).card : ℝ) ≤
      ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) * ((S.card : ℝ) * w S.card) :=
    (div_le_iff₀ hSpos).mp (hmax S hSne)
  have heJS : ((inducedEdges G (J \ S)).card : ℝ) ≤
      ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) *
        (((J \ S).card : ℝ) * w (J \ S).card) :=
    (div_le_iff₀ hJSpos).mp (hmax (J \ S) hJSne)
  have hpart : ((inducedEdges G J).card : ℝ) =
      ((inducedEdges G S).card : ℝ) + ((inducedEdges G (J \ S)).card : ℝ) +
        ((cutEdges G S (J \ S)).card : ℝ) := by
    exact_mod_cast inducedEdges_card_partition G hSJ
  have hJcancel :
      ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) * ((J.card : ℝ) * w J.card) =
        ((inducedEdges G J).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hJpos)
  linarith

/-- One-vertex deletion comparison (p. 9 of 2612.05410v1): if `w` is positive and non-decreasing,
every vertex `v ∈ J` has induced degree at least `e(J) / |J|`. -/
theorem maximizer_min_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℕ → ℝ) (hw_pos : ∀ k, 1 ≤ k → 0 < w k)
    (hw_mono : ∀ a b, 1 ≤ a → a ≤ b → w a ≤ w b)
    {J : Finset V} (hJne : J.Nonempty)
    (hmax : ∀ K : Finset V, K.Nonempty →
      ((inducedEdges G K).card : ℝ) / ((K.card : ℝ) * w K.card) ≤
        ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card))
    {v : V} (hv : v ∈ J) :
    ((inducedEdges G J).card : ℝ) / (J.card : ℝ) ≤ (inducedDeg G J v : ℝ) := by
  by_cases h1 : J.card = 1
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    have hedge0 : (inducedEdges G {u}).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [inducedEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.mem_iff, Finset.mem_singleton] at he
        have ha : a = u := he.2 a (Or.inl rfl)
        have hb : b = u := he.2 b (Or.inr rfl)
        subst ha; subst hb
        exact G.ne_of_adj he.1 rfl
    rw [hedge0]
    simp
  · have hJ2 : 2 ≤ J.card := by
      have := hJne.card_pos
      omega
    have hKne : (J.erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_erase_of_mem hv
      rw [hemp, Finset.card_empty] at this
      omega
    have hKcard : (J.erase v).card = J.card - 1 := Finset.card_erase_of_mem hv
    have hKpos_nat : 1 ≤ (J.erase v).card := hKne.card_pos
    have hJpos_real : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwJ : 0 < w J.card := hw_pos J.card (by omega)
    have hwK : 0 < w (J.erase v).card := hw_pos _ hKpos_nat
    have hKpos : (0 : ℝ) < ((J.erase v).card : ℝ) * w (J.erase v).card :=
      mul_pos (Nat.cast_pos.mpr hKpos_nat) hwK
    have heK : ((inducedEdges G (J.erase v)).card : ℝ) ≤
        ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) *
          (((J.erase v).card : ℝ) * w (J.erase v).card) :=
      (div_le_iff₀ hKpos).mp (hmax (J.erase v) hKne)
    have hw_le : w (J.erase v).card ≤ w J.card := hw_mono _ _ hKpos_nat (by omega)
    have heK_simp : ((inducedEdges G (J.erase v)).card : ℝ) ≤
        ((inducedEdges G J).card : ℝ) / (J.card : ℝ) * ((J.erase v).card : ℝ) := by
      have hnonneg : 0 ≤ ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos hJpos_real hwJ))
      have hmul : ((J.erase v).card : ℝ) * w (J.erase v).card ≤
          ((J.erase v).card : ℝ) * w J.card :=
        mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg _)
      calc
        ((inducedEdges G (J.erase v)).card : ℝ)
            ≤ ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) *
                (((J.erase v).card : ℝ) * w J.card) :=
              le_trans heK (mul_le_mul_of_nonneg_left hmul hnonneg)
        _ = ((inducedEdges G J).card : ℝ) / (J.card : ℝ) * ((J.erase v).card : ℝ) := by
              field_simp [ne_of_gt hJpos_real, ne_of_gt hwJ]
    have herase : ((inducedEdges G J).card : ℝ) =
        ((inducedEdges G (J.erase v)).card : ℝ) + (inducedDeg G J v : ℝ) := by
      exact_mod_cast inducedEdges_card_erase G hv
    have hcard_cast : ((J.erase v).card : ℝ) = (J.card : ℝ) - 1 := by
      rw [hKcard, Nat.cast_sub (by omega : 1 ≤ J.card), Nat.cast_one]
    rw [hcard_cast] at heK_simp
    have hJcancel : ((inducedEdges G J).card : ℝ) / (J.card : ℝ) * (J.card : ℝ) =
        ((inducedEdges G J).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hJpos_real)
    linarith

/-- Section 5 Proposition 2.1 Maximizer Conductance Bound (p. 9 of 2612.05410v1):
For any positive non-decreasing penalty `w : ℕ → ℝ`, if `J` maximizes `e(K) / (|K| * w(|K|))`
and every vertex of `J` has induced degree at most `Delta > 0`, then for every nonempty proper
subset `S ⊂ J` with `2 * vol_J(S) ≤ vol_J(J)` and `0 < vol_J(S)`:
1. `e_J(S, J \ S) ≥ (e(J) / (|J| * w(|J|))) * min(|S|, |J \ S|) * (w(|J|) - w(min(|S|, |J \ S|)))`.
2. `e_J(S, J \ S) / vol_J(S) ≥ (e(J) / (|J| * w(|J|) * Delta)) * (w(|J|) - w(|J| / 2))`. -/
theorem maximizer_conductance_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : ℕ → ℝ) (hw_pos : ∀ k, 1 ≤ k → 0 < w k)
    (hw_mono : ∀ a b, 1 ≤ a → a ≤ b → w a ≤ w b)
    {J : Finset V} (hJne : J.Nonempty)
    (hmax : ∀ K : Finset V, K.Nonempty →
      ((inducedEdges G K).card : ℝ) / ((K.card : ℝ) * w K.card) ≤
        ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card))
    {Delta : ℝ} (hDelta_pos : 0 < Delta)
    (hdeg_le : ∀ v ∈ J, (inducedDeg G J v : ℝ) ≤ Delta)
    {S : Finset V} (hSJ : S ⊆ J) (hSne : S.Nonempty) (hJSne : (J \ S).Nonempty)
    (hvol_half : 2 * inducedVol G J S ≤ inducedVol G J J)
    (hvol_pos : 0 < inducedVol G J S) :
    let m := J.card
    let s := min S.card (J \ S).card
    (((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m) *
        ((s : ℝ) * (w m - w s)) ≤ ((cutEdges G S (J \ S)).card : ℝ)) ∧
    (((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m * Delta) *
        (w m - w (m / 2)) ≤ ((cutEdges G S (J \ S)).card : ℝ) / (inducedVol G J S : ℝ)) := by
  intro m s
  have hcut := maximizer_cut_bound G w hw_pos hJne hmax hSJ hSne hJSne
  have hm_eq : S.card + (J \ S).card = m := by
    have := Finset.card_sdiff_add_card_eq_card hSJ
    omega
  have hm_cast : (m : ℝ) = (S.card : ℝ) + ((J \ S).card : ℝ) := by
    exact_mod_cast hm_eq.symm
  have hs_le_half : s ≤ m / 2 := by
    dsimp [s]
    omega
  have hs_pos : 1 ≤ s := by
    have h1 := hSne.card_pos
    have h2 := hJSne.card_pos
    dsimp [s]
    omega
  have hS_le_m : S.card ≤ m := by omega
  have hJS_le_m : (J \ S).card ≤ m := by omega
  have hdiff_id :
      (m : ℝ) * w m - (S.card : ℝ) * w S.card - ((J \ S).card : ℝ) * w (J \ S).card =
        (S.card : ℝ) * (w m - w S.card) + ((J \ S).card : ℝ) * (w m - w (J \ S).card) := by
    rw [hm_cast]; ring
  have hterm1 : 0 ≤ (S.card : ℝ) * (w m - w S.card) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hw_mono _ _ hSne.card_pos hS_le_m))
  have hterm2 : 0 ≤ ((J \ S).card : ℝ) * (w m - w (J \ S).card) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hw_mono _ _ hJSne.card_pos hJS_le_m))
  have hmin_le :
      (s : ℝ) * (w m - w s) ≤
        (m : ℝ) * w m - (S.card : ℝ) * w S.card - ((J \ S).card : ℝ) * w (J \ S).card := by
    rw [hdiff_id]
    by_cases hcmp : S.card ≤ (J \ S).card
    · have hs_eq : s = S.card := min_eq_left hcmp
      rw [hs_eq]
      linarith
    · have hs_eq : s = (J \ S).card := min_eq_right (le_of_not_ge hcmp)
      rw [hs_eq]
      linarith
  have hJpos : (0 : ℝ) < (m : ℝ) * w m :=
    mul_pos (Nat.cast_pos.mpr hJne.card_pos) (hw_pos m hJne.card_pos)
  have hcoeff_nonneg : 0 ≤ ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hJpos)
  have hpart1 :
      ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m) * ((s : ℝ) * (w m - w s)) ≤
        ((cutEdges G S (J \ S)).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hmin_le hcoeff_nonneg) hcut
  refine ⟨hpart1, ?_⟩
  have hvol_S_le : (inducedVol G J S : ℝ) ≤ Delta * (S.card : ℝ) := by
    unfold inducedVol
    push_cast
    calc
      ∑ v ∈ S, (inducedDeg G J v : ℝ) ≤ ∑ _v ∈ S, Delta :=
        Finset.sum_le_sum (fun v hv => hdeg_le v (hSJ hv))
      _ = (S.card : ℝ) * Delta := by simp
      _ = Delta * (S.card : ℝ) := mul_comm _ _
  have hvol_JS_le : (inducedVol G J (J \ S) : ℝ) ≤ Delta * ((J \ S).card : ℝ) := by
    unfold inducedVol
    push_cast
    calc
      ∑ v ∈ J \ S, (inducedDeg G J v : ℝ) ≤ ∑ _v ∈ J \ S, Delta :=
        Finset.sum_le_sum (fun v hv => hdeg_le v (Finset.mem_sdiff.mp hv).1)
      _ = ((J \ S).card : ℝ) * Delta := by simp
      _ = Delta * ((J \ S).card : ℝ) := mul_comm _ _
  have hvol_S_le_JS : inducedVol G J S ≤ inducedVol G J (J \ S) := by
    have := inducedVol_add_sdiff G hSJ
    omega
  have hvol_le_s : (inducedVol G J S : ℝ) ≤ Delta * (s : ℝ) := by
    by_cases hcmp : S.card ≤ (J \ S).card
    · rw [show s = S.card from min_eq_left hcmp]
      exact hvol_S_le
    · rw [show s = (J \ S).card from min_eq_right (le_of_not_ge hcmp)]
      exact le_trans (by exact_mod_cast hvol_S_le_JS) hvol_JS_le
  have hw_s_le : w s ≤ w (m / 2) := hw_mono s (m / 2) hs_pos hs_le_half
  have hw_half_le : w (m / 2) ≤ w m := hw_mono (m / 2) m (by omega) (Nat.div_le_self m 2)
  have hgap_nonneg : 0 ≤ w m - w (m / 2) := sub_nonneg.mpr hw_half_le
  have hgap_le : w m - w (m / 2) ≤ w m - w s := by linarith
  have hvol_pos_r : (0 : ℝ) < (inducedVol G J S : ℝ) := Nat.cast_pos.mpr hvol_pos
  rw [le_div_iff₀ hvol_pos_r]
  have hstep1 :
      ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m * Delta) * (w m - w (m / 2)) *
          (inducedVol G J S : ℝ) ≤
        ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m * Delta) * (w m - w (m / 2)) *
          (Delta * (s : ℝ)) := by
    refine mul_le_mul_of_nonneg_left hvol_le_s ?_
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos hJpos hDelta_pos)))
      hgap_nonneg
  have hstep2 :
      ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m * Delta) * (w m - w (m / 2)) *
          (Delta * (s : ℝ)) =
        ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m) * ((s : ℝ) * (w m - w (m / 2))) := by
    field_simp [ne_of_gt hDelta_pos, ne_of_gt hJpos]
  have hstep3 :
      ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m) * ((s : ℝ) * (w m - w (m / 2))) ≤
        ((inducedEdges G J).card : ℝ) / ((m : ℝ) * w m) * ((s : ℝ) * (w m - w s)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap_le (Nat.cast_nonneg _)) hcoeff_nonneg
  exact le_trans hstep1 (by rw [hstep2]; exact le_trans hstep3 hpart1)

/-- Exact specialization to Wang and Yu p. 9 penalty `w(k) = 1 + Real.log k / (2 * T)`:
if `G` has `|V| ≤ exp T`, average degree at least `D_*` (i.e. `2 * e(G) ≥ D_* * |V|`), and
maximum degree at most `D_*` (`D_* > 0`, `T > 0`), then any maximizer `J` of
`e(K) / (|K| * w(|K|))` satisfies:
1. `e(J) / |J| ≥ D_* / 3`,
2. `deg_J(v) ≥ D_* / 3` for all `v ∈ J`,
3. `e_J(S, J \ S) / vol_J(S) ≥ Real.log 2 / (6 * T)` for every nonempty proper `S ⊂ J`
   with `2 * vol_J(S) ≤ vol_J(J)`. -/
theorem maximizer_conductance_log_penalty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {T D_star : ℝ} (hT : 0 < T) (hD : 0 < D_star)
    (hV_ne : (Finset.univ : Finset V).Nonempty)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (havg : D_star * (Fintype.card V : ℝ) ≤ 2 * ((inducedEdges G Finset.univ).card : ℝ))
    (hmaxdeg : ∀ v : V, (G.degree v : ℝ) ≤ D_star)
    {J : Finset V} (hJne : J.Nonempty)
    (hmax : ∀ K : Finset V, K.Nonempty →
      ((inducedEdges G K).card : ℝ) / ((K.card : ℝ) * (1 + Real.log (K.card : ℝ) / (2 * T))) ≤
        ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * (1 + Real.log (J.card : ℝ) / (2 * T)))) :
    (D_star / 3 ≤ ((inducedEdges G J).card : ℝ) / (J.card : ℝ)) ∧
    (∀ v ∈ J, D_star / 3 ≤ (inducedDeg G J v : ℝ)) ∧
    (∀ S : Finset V, S ⊆ J → S.Nonempty → (J \ S).Nonempty →
      2 * inducedVol G J S ≤ inducedVol G J J →
      Real.log 2 / (6 * T) ≤ ((cutEdges G S (J \ S)).card : ℝ) / (inducedVol G J S : ℝ)) := by
  let w : ℕ → ℝ := fun k => 1 + Real.log (k : ℝ) / (2 * T)
  have hw_ge_one : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) ≤ w k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hdiv : 0 ≤ Real.log (k : ℝ) / (2 * T) := div_nonneg hlog (by linarith)
    dsimp [w]
    linarith
  have hw_pos : ∀ k : ℕ, 1 ≤ k → 0 < w k := fun k hk => lt_of_lt_of_le zero_lt_one (hw_ge_one k hk)
  have hw_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → w a ≤ w b := by
    intro a b ha hab
    dsimp [w]
    have hlog : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr ha) (by exact_mod_cast hab)
    have hdiv : Real.log (a : ℝ) / (2 * T) ≤ Real.log (b : ℝ) / (2 * T) :=
      div_le_div_of_nonneg_right hlog (by linarith)
    linarith
  have hN_ge1 : 1 ≤ Fintype.card V := Nat.succ_le_of_lt (by simpa using hV_ne.card_pos)
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_univ : w (Fintype.card V) ≤ 3 / 2 := by
    dsimp [w]
    have hlog : Real.log (Fintype.card V : ℝ) ≤ T := by
      calc
        Real.log (Fintype.card V : ℝ) ≤ Real.log (Real.exp T) :=
          Real.log_le_log hN_pos hV_card
        _ = T := Real.log_exp T
    have hdiv : Real.log (Fintype.card V : ℝ) / (2 * T) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * T)]
      linarith
    linarith
  have hobj_ge : D_star / 3 ≤
      ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) := by
    have hcomp := hmax Finset.univ hV_ne
    rw [Finset.card_univ] at hcomp
    have hw_univ_pos : 0 < w (Fintype.card V) := hw_pos _ hN_ge1
    have hlb : D_star / 3 ≤
        ((inducedEdges G Finset.univ).card : ℝ) / ((Fintype.card V : ℝ) * w (Fintype.card V)) := by
      rw [le_div_iff₀ (mul_pos hN_pos hw_univ_pos)]
      have h1 : D_star / 3 * ((Fintype.card V : ℝ) * w (Fintype.card V)) ≤
          D_star / 3 * ((Fintype.card V : ℝ) * (3 / 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_univ (le_of_lt hN_pos))
          (by linarith)
      linarith
    exact le_trans hlb hcomp
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJne.card_pos
  have hwJ_ge1 : (1 : ℝ) ≤ w J.card := hw_ge_one J.card hJne.card_pos
  have havgJ : D_star / 3 ≤ ((inducedEdges G J).card : ℝ) / (J.card : ℝ) := by
    have h1 : ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) ≤
        ((inducedEdges G J).card : ℝ) / (J.card : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hJ_pos (lt_of_lt_of_le zero_lt_one hwJ_ge1)) hJ_pos]
      have : (J.card : ℝ) ≤ (J.card : ℝ) * w J.card :=
        le_mul_of_one_le_right (le_of_lt hJ_pos) hwJ_ge1
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    exact le_trans hobj_ge h1
  have hmindeg : ∀ v ∈ J, D_star / 3 ≤ (inducedDeg G J v : ℝ) := fun v hv =>
    le_trans havgJ (maximizer_min_degree G w hw_pos hw_mono hJne hmax hv)
  refine ⟨havgJ, hmindeg, ?_⟩
  intro S hSJ hSne hJSne hvol_half
  have hdeg_le : ∀ v ∈ J, (inducedDeg G J v : ℝ) ≤ D_star := by
    intro v _
    have hle : inducedDeg G J v ≤ G.degree v := by
      unfold inducedDeg
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    exact le_trans (by exact_mod_cast hle) (hmaxdeg v)
  have hvol_pos : 0 < inducedVol G J S := by
    obtain ⟨v0, hv0S⟩ := hSne
    have hdeg_pos : 0 < inducedDeg G J v0 := by
      have h3 := hmindeg v0 (hSJ hv0S)
      have hpos : (0 : ℝ) < (inducedDeg G J v0 : ℝ) := by linarith
      exact_mod_cast hpos
    have hle : inducedDeg G J v0 ≤ inducedVol G J S :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0S
    omega
  have hcond := (maximizer_conductance_bound G w hw_pos hw_mono hJne hmax hD hdeg_le
    hSJ hSne hJSne hvol_half hvol_pos).2
  have hm2 : 2 ≤ J.card := by
    have := Finset.card_sdiff_add_card_eq_card hSJ
    have h1 := hSne.card_pos
    have h2 := hJSne.card_pos
    omega
  have hhalf_pos : (0 : ℝ) < ((J.card / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gap : Real.log 2 / (2 * T) ≤ w J.card - w (J.card / 2) := by
    dsimp [w]
    have h2half : (2 : ℝ) * ((J.card / 2 : ℕ) : ℝ) ≤ (J.card : ℝ) := by
      have : 2 * (J.card / 2) ≤ J.card := Nat.mul_div_le J.card 2
      exact_mod_cast this
    have hlog_le : Real.log 2 + Real.log ((J.card / 2 : ℕ) : ℝ) ≤ Real.log (J.card : ℝ) := by
      rw [← Real.log_mul (by norm_num) (ne_of_gt hhalf_pos)]
      exact Real.log_le_log (mul_pos (by norm_num) hhalf_pos) h2half
    have hsub_log : Real.log 2 ≤ Real.log (J.card : ℝ) - Real.log ((J.card / 2 : ℕ) : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub_log (by linarith : (0 : ℝ) ≤ 2 * T)
    rw [sub_div] at hdiv
    linarith
  have hcoeff_ge : (1 : ℝ) / 3 ≤
      ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card * D_star) := by
    have h1 : (D_star / 3) / D_star ≤
        (((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card)) / D_star :=
      div_le_div_of_nonneg_right hobj_ge (le_of_lt hD)
    have h2 : (D_star / 3) / D_star = 1 / 3 := by field_simp [ne_of_gt hD]
    rw [h2, div_div] at h1
    exact h1
  have hlog2_nonneg : 0 ≤ Real.log 2 / (2 * T) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)
  calc
    Real.log 2 / (6 * T) = (1 / 3) * (Real.log 2 / (2 * T)) := by ring
    _ ≤ ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card * D_star) *
          (w J.card - w (J.card / 2)) :=
        mul_le_mul hcoeff_ge hlog_gap hlog2_nonneg (by linarith)
    _ ≤ ((cutEdges G S (J \ S)).card : ℝ) / (inducedVol G J S : ℝ) := hcond

/-- Reciprocal formulation for a positive non-increasing penalty `b : ℕ → ℝ`
(e.g., `b(m) = (log(m + 2)) ^ (-alpha)`), where `J` maximizes `e(K) * b(|K|) / |K|`:
gives the exact conductance lower bound in terms of `b(|J| / 2) - b(|J|)`. -/
theorem maximizer_conductance_nonincreasing_penalty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ → ℝ) (hb_pos : ∀ k, 1 ≤ k → 0 < b k)
    (hb_anti : ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → b k2 ≤ b k1)
    {J : Finset V} (hJne : J.Nonempty)
    (hmax : ∀ K : Finset V, K.Nonempty →
      ((inducedEdges G K).card : ℝ) * b K.card / (K.card : ℝ) ≤
        ((inducedEdges G J).card : ℝ) * b J.card / (J.card : ℝ))
    {Delta : ℝ} (hDelta_pos : 0 < Delta)
    (hdeg_le : ∀ v ∈ J, (inducedDeg G J v : ℝ) ≤ Delta)
    {S : Finset V} (hSJ : S ⊆ J) (hSne : S.Nonempty) (hJSne : (J \ S).Nonempty)
    (hvol_half : 2 * inducedVol G J S ≤ inducedVol G J J)
    (hvol_pos : 0 < inducedVol G J S) :
    ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * Delta) *
        ((b (J.card / 2) - b J.card) / b (J.card / 2)) ≤
      ((cutEdges G S (J \ S)).card : ℝ) / (inducedVol G J S : ℝ) := by
  let w : ℕ → ℝ := fun k => (b k)⁻¹
  have hw_pos : ∀ k, 1 ≤ k → 0 < w k := fun k hk => inv_pos.mpr (hb_pos k hk)
  have hw_mono : ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → w k1 ≤ w k2 := fun k1 k2 h1 h12 =>
    inv_anti₀ (hb_pos k2 (le_trans h1 h12)) (hb_anti k1 k2 h1 h12)
  have hmax' : ∀ K : Finset V, K.Nonempty →
      ((inducedEdges G K).card : ℝ) / ((K.card : ℝ) * w K.card) ≤
        ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) := by
    intro K hK
    have hKeq : ((inducedEdges G K).card : ℝ) / ((K.card : ℝ) * w K.card) =
        ((inducedEdges G K).card : ℝ) * b K.card / (K.card : ℝ) := by
      dsimp [w]; field_simp [ne_of_gt (hb_pos K.card hK.card_pos)]
    have hJeq : ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card) =
        ((inducedEdges G J).card : ℝ) * b J.card / (J.card : ℝ) := by
      dsimp [w]; field_simp [ne_of_gt (hb_pos J.card hJne.card_pos)]
    rw [hKeq, hJeq]
    exact hmax K hK
  have hcond := (maximizer_conductance_bound G w hw_pos hw_mono hJne hmax' hDelta_pos hdeg_le
    hSJ hSne hJSne hvol_half hvol_pos).2
  have hm2 : 2 ≤ J.card := by
    have := Finset.card_sdiff_add_card_eq_card hSJ
    have h1 := hSne.card_pos
    have h2 := hJSne.card_pos
    omega
  have hbJ : b J.card ≠ 0 := ne_of_gt (hb_pos J.card hJne.card_pos)
  have hbH : b (J.card / 2) ≠ 0 := ne_of_gt (hb_pos (J.card / 2) (by omega))
  have hJnz : (J.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hJne.card_pos)
  have hDnz : Delta ≠ 0 := ne_of_gt hDelta_pos
  have heq :
      ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * w J.card * Delta) *
          (w J.card - w (J.card / 2)) =
        ((inducedEdges G J).card : ℝ) / ((J.card : ℝ) * Delta) *
          ((b (J.card / 2) - b J.card) / b (J.card / 2)) := by
    dsimp [w]
    field_simp [hbJ, hbH, hJnz, hDnz]
  rw [heq] at hcond
  exact hcond

/-!
## Part 3: Section 4 BFS-Tree Block-Outdegree Orientation Theorem
-/

/-- Condition (2.1) of Wang and Yu (p. 2): at every right vertex `y ∈ R` of any simple cycle
of length at most `g₀`, the two incident edges of the cycle belong to the same block of `y`. -/
def BlockCycleCond {V β : Type*} (G : SimpleGraph V) (R : Finset V)
    (block : V → V → β) (g₀ : ℕ) : Prop :=
  ∀ y ∈ R, ∀ c : G.Walk y y, c.IsCycle → c.length ≤ g₀ →
    block y (c.getVert 1) = block y (c.getVert (c.length - 1))

/-- The radius-`R₀` BFS ball around `root` in `G`. -/
noncomputable def bfsBall {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root : V) (R₀ : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.Reachable root v ∧ G.dist root v ≤ R₀)

private lemma mem_bfsBall {V : Type*} [Fintype V] {G : SimpleGraph V}
    {root v : V} {R₀ : ℕ} :
    v ∈ bfsBall G root R₀ ↔ G.Reachable root v ∧ G.dist root v ≤ R₀ := by
  classical
  simp [bfsBall]

/-- Helper: in any walk `q : G.Walk a b`, if `S b` holds, there is a first vertex `w ∈ q.support`
satisfying `S w` (so every strictly earlier vertex on `q` fails `S`). -/
private lemma exists_first_mem_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (S : V → Prop) [DecidablePred S] (hb : S b) :
    ∃ (w : V) (hw : w ∈ q.support), S w ∧
      ∀ z ∈ (q.takeUntil w hw).support, z ≠ w → ¬ S z := by
  induction q with
  | @nil u =>
    refine ⟨u, by simp, hb, fun z hz hne => ?_⟩
    simp at hz
    exact absurd hz hne
  | @cons x y z hxy q' ih =>
    by_cases hSx : S x
    · refine ⟨x, by simp, hSx, fun u hu hne => ?_⟩
      simp at hu
      exact absurd hu hne
    · obtain ⟨w, hw, hSw, hmin⟩ := ih hb
      have hw' : w ∈ (Walk.cons hxy q').support := List.mem_cons_of_mem x hw
      have hwx : w ≠ x := fun h => hSx (h ▸ hSw)
      refine ⟨w, hw', hSw, fun u hu huw => ?_⟩
      have htake : (Walk.cons hxy q').takeUntil w hw' = Walk.cons hxy (q'.takeUntil w hw) := by
        simp [Walk.takeUntil, hwx.symm]
      rw [htake, Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hSx
      · exact hmin u hu' huw

/-- Helper: every vertex `v ∈ bfsBall G root R₀` with `v ≠ root` has a BFS parent
at distance `G.dist root v - 1` from `root`. -/
private lemma exists_bfs_parent {V : Type*} [Fintype V] {G : SimpleGraph V}
    {root : V} {R₀ : ℕ} {v : V} (hv : v ∈ bfsBall G root R₀) (hne : v ≠ root) :
    ∃ p : V, G.Adj v p ∧ p ∈ bfsBall G root R₀ ∧ G.dist root p + 1 = G.dist root v := by
  obtain ⟨hreach, hle⟩ := mem_bfsBall.mp hv
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  have hrev_len : w.reverse.length = G.dist root v := by rw [Walk.length_reverse, hw]
  cases hrev : w.reverse with
  | nil => exact absurd rfl hne
  | @cons _ p _ hvp q =>
    have hq_len : q.length + 1 = G.dist root v := by
      rw [← hrev_len, hrev, Walk.length_cons]
    have hreach_p : G.Reachable root p := ⟨q.reverse⟩
    have hdist_p_le : G.dist root p ≤ q.length := by
      have := SimpleGraph.dist_le q.reverse
      simpa [Walk.length_reverse] using this
    have htri : G.dist root v ≤ G.dist root p + 1 := by
      have h := hreach_p.dist_triangle_left v
      have hadj1 : G.dist p v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvp.symm
      rw [hadj1] at h
      exact h
    have hdist_eq : G.dist root p + 1 = G.dist root v := by omega
    have hp_ball : p ∈ bfsBall G root R₀ := mem_bfsBall.mpr ⟨hreach_p, by omega⟩
    exact ⟨p, hvp, hp_ball, hdist_eq⟩

/-- Construct the BFS parent walk from `w ∈ bfsBall G root R₀` to `root` by recursion on distance. -/
private noncomputable def bfsTreeWalk {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root : V) (R₀ : ℕ) (parent : V → V)
    (hparent : ∀ v ∈ bfsBall G root R₀, v ≠ root →
      G.Adj v (parent v) ∧ parent v ∈ bfsBall G root R₀ ∧
        G.dist root (parent v) + 1 = G.dist root v) :
    ∀ (d : ℕ) (w : V), w ∈ bfsBall G root R₀ → G.dist root w = d → G.Walk w root
  | 0, w, hw, hd => by
    have hreach := (mem_bfsBall.mp hw).1
    have hwr : w = root := by
      by_contra hne
      have hne0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨Ne.symm hne, hreach⟩
      exact hne0 hd
    subst hwr
    exact Walk.nil
  | d + 1, w, hw, hd => by
    have hne : w ≠ root := by
      intro heq
      subst heq
      rw [SimpleGraph.dist_self] at hd
      omega
    have hp := hparent w hw hne
    exact Walk.cons hp.1 (bfsTreeWalk G root R₀ parent hparent d (parent w) hp.2.1 (by omega))

private lemma bfsTreeWalk_length {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root : V) (R₀ : ℕ) (parent : V → V)
    (hparent : ∀ v ∈ bfsBall G root R₀, v ≠ root →
      G.Adj v (parent v) ∧ parent v ∈ bfsBall G root R₀ ∧
        G.dist root (parent v) + 1 = G.dist root v) :
    ∀ (d : ℕ) (w : V) (hw : w ∈ bfsBall G root R₀) (hd : G.dist root w = d),
      (bfsTreeWalk G root R₀ parent hparent d w hw hd).length = d := by
  intro d
  induction d with
  | zero =>
    intro w hw hd
    dsimp [bfsTreeWalk]
    have hreach := (mem_bfsBall.mp hw).1
    have hwr : w = root := by
      by_contra hne
      have hne0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨Ne.symm hne, hreach⟩
      exact hne0 hd
    subst hwr
    rfl
  | succ d ih =>
    intro w hw hd
    dsimp [bfsTreeWalk]
    rw [ih]

private lemma bfsTreeWalk_support_dist {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root : V) (R₀ : ℕ) (parent : V → V)
    (hparent : ∀ v ∈ bfsBall G root R₀, v ≠ root →
      G.Adj v (parent v) ∧ parent v ∈ bfsBall G root R₀ ∧
        G.dist root (parent v) + 1 = G.dist root v) :
    ∀ (d : ℕ) (w : V) (hw : w ∈ bfsBall G root R₀) (hd : G.dist root w = d),
      ∀ z ∈ (bfsTreeWalk G root R₀ parent hparent d w hw hd).support,
        (z = w ∧ G.dist root z = d) ∨ G.dist root z < d := by
  intro d
  induction d with
  | zero =>
    intro w hw hd z hz
    dsimp [bfsTreeWalk] at hz
    have hreach := (mem_bfsBall.mp hw).1
    have hwr : w = root := by
      by_contra hne
      have hne0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨Ne.symm hne, hreach⟩
      exact hne0 hd
    subst hwr
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact Or.inl ⟨rfl, SimpleGraph.dist_self⟩
  | succ d ih =>
    intro w hw hd z hz
    dsimp [bfsTreeWalk] at hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Or.inl ⟨rfl, hd⟩
    · have hp := hparent w hw (by intro heq; subst heq; rw [SimpleGraph.dist_self] at hd; omega)
      have hsub := ih (parent w) hp.2.1 (by omega) z hz'
      rcases hsub with ⟨_, hdz⟩ | hlt
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)

private lemma bfsTreeWalk_support_of_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root : V) (R₀ : ℕ) (parent : V → V)
    (hparent : ∀ v ∈ bfsBall G root R₀, v ≠ root →
      G.Adj v (parent v) ∧ parent v ∈ bfsBall G root R₀ ∧
        G.dist root (parent v) + 1 = G.dist root v) :
    ∀ (d : ℕ) (w : V) (hw : w ∈ bfsBall G root R₀) (hd : G.dist root w = d + 1),
      ∀ z ∈ (bfsTreeWalk G root R₀ parent hparent (d + 1) w hw hd).support,
        z = w ∨ z = parent w ∨ G.dist root z < d := by
  intro d w hw hd z hz
  dsimp [bfsTreeWalk] at hz
  rw [List.mem_cons] at hz
  rcases hz with rfl | hz'
  · exact Or.inl rfl
  · have hne : w ≠ root := by intro heq; subst heq; rw [SimpleGraph.dist_self] at hd; omega
    have hp := hparent w hw hne
    have hsub := bfsTreeWalk_support_dist G root R₀ parent hparent d (parent w) hp.2.1 (by omega) z hz'
    rcases hsub with ⟨hzw, _⟩ | hlt
    · exact Or.inr (Or.inl hzw)
    · exact Or.inr (Or.inr hlt)

private lemma bfsTreeWalk_isPath {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root : V) (R₀ : ℕ) (parent : V → V)
    (hparent : ∀ v ∈ bfsBall G root R₀, v ≠ root →
      G.Adj v (parent v) ∧ parent v ∈ bfsBall G root R₀ ∧
        G.dist root (parent v) + 1 = G.dist root v) :
    ∀ (d : ℕ) (w : V) (hw : w ∈ bfsBall G root R₀) (hd : G.dist root w = d),
      (bfsTreeWalk G root R₀ parent hparent d w hw hd).IsPath := by
  intro d
  induction d with
  | zero =>
    intro w hw hd
    dsimp [bfsTreeWalk]
    have hreach := (mem_bfsBall.mp hw).1
    have hwr : w = root := by
      by_contra hne
      have hne0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨Ne.symm hne, hreach⟩
      exact hne0 hd
    subst hwr
    exact Walk.IsPath.nil
  | succ d ih =>
    intro w hw hd
    dsimp [bfsTreeWalk]
    have hne : w ≠ root := by intro heq; subst heq; rw [SimpleGraph.dist_self] at hd; omega
    have hp := hparent w hw hne
    have htail := ih (parent w) hp.2.1 (by omega)
    refine Walk.IsPath.cons htail ?_
    intro hmem
    have hdist := bfsTreeWalk_support_dist G root R₀ parent hparent d (parent w) hp.2.1 (by omega)
      w hmem
    rcases hdist with ⟨_, hdw⟩ | hlt <;> omega

/-- Section 4 BFS-Tree Block-Outdegree Orientation Theorem (p. 5 of 2612.05410v1):
Let `G` be a finite bipartite `SimpleGraph V` with bipartition `(L, R)`, block partition `block`
at each right vertex `y ∈ R` of block size at most `r`, satisfying the block-cycle condition
(2.1) up to `g₀`. Then for any `root : V` and radius `R₀` with `2 * R₀ + 1 ≤ g₀` (in particular
`2 * R₀ + 2 ≤ g₀`), the radius-`R₀` ball `B = bfsBall G root R₀` admits an orientation `orient`
of all edges inside `B` (directing a BFS tree toward `root` and all non-tree edges right-to-left)
such that every vertex in `B` has outdegree at most `r` (hence at most `r + 1`). -/
theorem bfs_block_orientation {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (hdisj : Disjoint L R)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (block : V → V → β) {r g₀ : ℕ}
    (hblock_size : ∀ y ∈ R, ∀ b : β,
      ((G.neighborFinset y).filter (fun x => block y x = b)).card ≤ r)
    (hcycle : BlockCycleCond G R block g₀)
    (root : V) (R₀ : ℕ) (hR₀ : 2 * R₀ + 1 ≤ g₀) :
    let B := bfsBall G root R₀
    ∃ (orient : V → V → Prop) (_ : DecidableRel orient),
      (∀ u v, orient u v → u ∈ B ∧ v ∈ B ∧ G.Adj u v) ∧
      (∀ u v, orient u v → ¬ orient v u) ∧
      (∀ u ∈ B, ∀ v ∈ B, G.Adj u v → orient u v ∨ orient v u) ∧
      (∀ u ∈ B, (B.filter (fun v => orient u v)).card ≤ r) := by
  classical
  intro B
  let parent : V → V := fun v =>
    if hv : v ∈ B ∧ v ≠ root then
      Classical.choose (exists_bfs_parent hv.1 hv.2)
    else root
  have hparent : ∀ v ∈ B, v ≠ root →
      G.Adj v (parent v) ∧ parent v ∈ B ∧ G.dist root (parent v) + 1 = G.dist root v := by
    intro v hv hne
    have hcond : v ∈ B ∧ v ≠ root := ⟨hv, hne⟩
    have hpeq : parent v = Classical.choose (exists_bfs_parent hv hne) := by
      simp [parent, hcond]
    rw [hpeq]
    exact Classical.choose_spec (exists_bfs_parent hv hne)
  let orient : V → V → Prop := fun u v =>
    u ∈ B ∧ v ∈ B ∧ G.Adj u v ∧
      ((u ≠ root ∧ v = parent u) ∨ (¬ (v ≠ root ∧ u = parent v) ∧ u ∈ R ∧ v ∈ L))
  refine ⟨orient, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact ⟨huv.1, huv.2.1, huv.2.2.1⟩
  · intro u v huv hvu
    rcases huv.2.2.2 with ⟨hu_ne, rfl⟩ | ⟨hnot_tree, huR, hvL⟩
    · rcases hvu.2.2.2 with ⟨hv_ne, hu_eq⟩ | ⟨hnot_tree', _, _⟩
      · have h1 := (hparent u huv.1 hu_ne).2.2
        have h2 := (hparent (parent u) hvu.1 hv_ne).2.2
        rw [← hu_eq] at h2
        omega
      · exact hnot_tree' ⟨hu_ne, rfl⟩
    · rcases hvu.2.2.2 with ⟨hv_ne, hu_eq⟩ | ⟨_, hvR, _⟩
      · exact hnot_tree ⟨hv_ne, hu_eq⟩
      · exact Finset.disjoint_left.mp hdisj hvL hvR
  · intro u hu v hv hadj
    by_cases h1 : u ≠ root ∧ v = parent u
    · exact Or.inl ⟨hu, hv, hadj, Or.inl h1⟩
    · by_cases h2 : v ≠ root ∧ u = parent v
      · exact Or.inr ⟨hv, hu, hadj.symm, Or.inl h2⟩
      · rcases hbip u v hadj with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
        · exact Or.inr ⟨hv, hu, hadj.symm, Or.inr ⟨h1, hvR, huL⟩⟩
        · exact Or.inl ⟨hu, hv, hadj, Or.inr ⟨h2, huR, hvL⟩⟩
  · intro u hu
    by_cases huR : u ∈ R
    · by_cases hur : u = root
      · subst hur
        have hemp : B.filter (fun v => orient u v) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have hov := (Finset.mem_filter.mp hv).2
          rcases hov.2.2.2 with ⟨hne, _⟩ | ⟨hnot_tree, _, _⟩
          · exact hne rfl
          · have hv_ne : v ≠ u := fun heq => G.ne_of_adj hov.2.2.1 heq.symm
            have hdist_v : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hov.2.2.1
            have hpv := hparent v hov.2.1 hv_ne
            have hp_reach := (mem_bfsBall.mp hpv.2.1).1
            have hp_dist0 : G.dist u (parent v) = 0 := by omega
            have hp_eq : parent v = u := by
              by_contra hne'
              exact SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr
                ⟨Ne.symm hne', hp_reach⟩ hp_dist0
            exact hnot_tree ⟨hv_ne, hp_eq.symm⟩
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le r
      · let p := parent u
        have hp_spec : G.Adj u p ∧ p ∈ B ∧ G.dist root p + 1 = G.dist root u := hparent u hu hur
        have hsub : B.filter (fun v => orient u v) ⊆
            (G.neighborFinset u).filter (fun x => block u x = block u p) := by
          intro v hv
          have hv_B : v ∈ B := (Finset.mem_filter.mp hv).1
          have hov := (Finset.mem_filter.mp hv).2
          have hadj_uv : G.Adj u v := hov.2.2.1
          refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj_uv, ?_⟩
          by_cases hvp : v = p
          · rw [hvp]
          · have hv_ne_root : v ≠ root := by
              intro hvr
              subst hvr
              have hdist_u : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_uv.symm
              have hp_reach := (mem_bfsBall.mp hp_spec.2.1).1
              have hp_dist0 : G.dist v p = 0 := by
                have := hp_spec.2.2
                omega
              have hp_eq : p = v := by
                by_contra hne'
                exact SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr
                  ⟨Ne.symm hne', hp_reach⟩ hp_dist0
              exact hvp hp_eq.symm
            have hu_ne_pv : u ≠ parent v := by
              rcases hov.2.2.2 with ⟨_, hveq⟩ | ⟨hnot_tree, _, _⟩
              · exact absurd hveq hvp
              · intro heq
                exact hnot_tree ⟨hv_ne_root, heq⟩
            let dv := G.dist root (parent v)
            have hpv_spec := hparent v hv_B hv_ne_root
            have hdv_eq : G.dist root v = dv + 1 := hpv_spec.2.2.symm
            let Pv := bfsTreeWalk G root R₀ parent hparent (dv + 1) v hv_B hdv_eq
            let Pp := bfsTreeWalk G root R₀ parent hparent (G.dist root p) p hp_spec.2.1 rfl
            have hu_not_Pp : u ∉ Pp.support := by
              intro hmem
              have hd := bfsTreeWalk_support_dist G root R₀ parent hparent
                (G.dist root p) p hp_spec.2.1 rfl u hmem
              have hdu_eq := hp_spec.2.2
              rcases hd with ⟨_, hdu⟩ | hlt <;> omega
            have hu_not_Pv : u ∉ Pv.support := by
              intro hmem
              have hsupp := bfsTreeWalk_support_of_succ G root R₀ parent hparent
                dv v hv_B hdv_eq u hmem
              rcases hsupp with rfl | hupv | hlt
              · exact G.ne_of_adj hadj_uv rfl
              · exact hu_ne_pv hupv
              · have hu_reach := (mem_bfsBall.mp hu).1
                have htri : G.dist root v ≤ G.dist root u + 1 := by
                  have h := hu_reach.dist_triangle_left v
                  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_uv] at h
                  exact h
                omega
            have hroot_Pp : root ∈ Pp.support := Walk.end_mem_support Pp
            obtain ⟨w, hw_Pv, hw_Pp, hmin⟩ :=
              exists_first_mem_walk Pv (fun z => z ∈ Pp.support) hroot_Pp
            let q1 := Pv.takeUntil w hw_Pv
            let q2 := (Pp.takeUntil w hw_Pp).reverse
            let q : G.Walk v p := q1.append q2
            have hq1_path : q1.IsPath :=
              (bfsTreeWalk_isPath G root R₀ parent hparent (dv + 1) v hv_B hdv_eq).takeUntil hw_Pv
            have hq2_path : q2.IsPath :=
              ((bfsTreeWalk_isPath G root R₀ parent hparent (G.dist root p) p hp_spec.2.1 rfl).takeUntil hw_Pp).reverse
            have hq_path : q.IsPath := by
              rw [Walk.isPath_def]
              have hsup : q.support = q1.support ++ q2.support.tail := Walk.support_append q1 q2
              rw [hsup, List.nodup_append]
              refine ⟨hq1_path.support_nodup, hq2_path.support_nodup.tail, fun a ha b hb hab => ?_⟩
              subst hab
              have ha_ne_w : a ≠ w := by
                intro haw
                subst haw
                have hnodup2 := hq2_path.support_nodup
                have hhead : q2.support = a :: q2.support.tail := by
                  cases q2 with
                  | nil => rfl
                  | cons _ _ => rfl
                rw [hhead, List.nodup_cons] at hnodup2
                exact hnodup2.1 hb
              have ha_in_q2 : a ∈ q2.support := List.mem_of_mem_tail hb
              have ha_in_Pp : a ∈ Pp.support := by
                have h1 : a ∈ (Pp.takeUntil w hw_Pp).support := by
                  simpa [q2, Walk.support_reverse] using ha_in_q2
                exact Walk.support_takeUntil_subset_support Pp hw_Pp h1
              exact hmin a ha ha_ne_w ha_in_Pp
            have hu_not_q : u ∉ q.support := by
              intro hmem
              rw [Walk.support_append] at hmem
              rcases List.mem_append.mp hmem with h1 | h2
              · exact hu_not_Pv (Walk.support_takeUntil_subset_support Pv hw_Pv h1)
              · have h3 : u ∈ (Pp.takeUntil w hw_Pp).support := by
                  simpa [q2, Walk.support_reverse] using List.mem_of_mem_tail h2
                exact hu_not_Pp (Walk.support_takeUntil_subset_support Pp hw_Pp h3)
            let qcat : G.Walk v u := q.concat hp_spec.1.symm
            have hqcat_path : qcat.IsPath := by
              rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
              refine ⟨hq_path.support_nodup, List.nodup_singleton u, fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb
              subst hb
              intro hab
              subst hab
              exact hu_not_q ha
            let cyc : G.Walk u u := Walk.cons hadj_uv qcat
            have hq_pos : 1 ≤ q.length := by
              cases hq : q with
              | nil => exact absurd rfl hvp
              | cons _ _ => simp [Walk.length_cons]
            have hcyc_len : cyc.length = q.length + 2 := by
              simp [cyc, qcat, Walk.length_cons, Walk.length_concat]
            have hcyc_isCycle : cyc.IsCycle := by
              rw [Walk.isCycle_iff_isPath_tail_and_le_length]
              exact ⟨by simpa [cyc] using hqcat_path, by omega⟩
            have hq1_len : q1.length ≤ R₀ := by
              have h1 : q1.length ≤ Pv.length := Walk.length_takeUntil_le_length Pv hw_Pv
              have h2 : Pv.length = dv + 1 :=
                bfsTreeWalk_length G root R₀ parent hparent (dv + 1) v hv_B hdv_eq
              have h3 := (mem_bfsBall.mp hv_B).2
              omega
            have hq2_len : q2.length + 1 ≤ R₀ := by
              have h1 : q2.length = (Pp.takeUntil w hw_Pp).length := Walk.length_reverse _
              have h2 : (Pp.takeUntil w hw_Pp).length ≤ Pp.length :=
                Walk.length_takeUntil_le_length Pp hw_Pp
              have h3 : Pp.length = G.dist root p :=
                bfsTreeWalk_length G root R₀ parent hparent (G.dist root p) p hp_spec.2.1 rfl
              have h4 := (mem_bfsBall.mp hu).2
              have h5 := hp_spec.2.2
              omega
            have hcyc_le : cyc.length ≤ g₀ := by
              have hq_len : q.length = q1.length + q2.length := Walk.length_append q1 q2
              omega
            have hbc := hcycle u huR cyc hcyc_isCycle hcyc_le
            have hv1 : cyc.getVert 1 = v := by
              simp [cyc]
            have hvlast : cyc.getVert (cyc.length - 1) = p := by
              have hidx : cyc.length - 1 = q.length + 1 := by omega
              rw [hidx]
              change (Walk.cons hadj_uv qcat).getVert (q.length + 1) = p
              rw [Walk.getVert_cons_succ]
              have hgv : qcat.getVert q.length = q.getVert q.length := by
                unfold qcat
                rw [Walk.concat_eq_append, Walk.getVert_append]
                simp
              rw [hgv, Walk.getVert_length]
            rw [hv1, hvlast] at hbc
            exact hbc
        exact le_trans (Finset.card_le_card hsub) (hblock_size u huR (block u p))
    · by_cases hur : u = root
      · subst hur
        have hemp : B.filter (fun v => orient u v) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have hov := (Finset.mem_filter.mp hv).2
          rcases hov.2.2.2 with ⟨hne, _⟩ | ⟨_, huR', _⟩
          · exact hne rfl
          · exact huR huR'
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le r
      · have hsub : B.filter (fun v => orient u v) ⊆ {parent u} := by
          intro v hv
          have hov := (Finset.mem_filter.mp hv).2
          rcases hov.2.2.2 with ⟨_, hveq⟩ | ⟨_, huR', _⟩
          · exact Finset.mem_singleton.mpr hveq
          · exact absurd huR' huR
        have hle1 : (B.filter (fun v => orient u v)).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by simp)
        by_cases hr0 : r = 0
        · exfalso
          have hp_spec := hparent u hu hur
          have hpR : parent u ∈ R := by
            rcases hbip u (parent u) hp_spec.1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h huR
          have hmem : u ∈ (G.neighborFinset (parent u)).filter
              (fun x => block (parent u) x = block (parent u) u) :=
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hp_spec.1.symm, rfl⟩
          have hpos : 1 ≤ ((G.neighborFinset (parent u)).filter
              (fun x => block (parent u) x = block (parent u) u)).card :=
            Finset.card_pos.mpr ⟨u, hmem⟩
          have hle0 := hblock_size (parent u) hpR (block (parent u) u)
          omega
        · omega

/-- Edge-density bound from an outdegree-`≤ r` orientation: if every vertex in `S` has
outdegree at most `r` under an orientation of `G[S]`, then `e(S) ≤ r * |S|`. -/
theorem inducedEdges_le_of_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : ℕ)
    (orient : V → V → Prop) [DecidableRel orient]
    (hcomp : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → orient u v ∨ orient v u)
    (hout : ∀ u ∈ S, (S.filter (fun v => orient u v)).card ≤ r) :
    (inducedEdges G S).card ≤ r * S.card := by
  let D : Finset (V × V) := (S ×ˢ S).filter (fun p => orient p.1 p.2)
  have hD_card : D.card = ∑ u ∈ S, (S.filter (fun v => orient u v)).card := by
    have hbij : D = S.biUnion (fun u => (S.filter (fun v => orient u v)).image (fun v => (u, v))) := by
      ext ⟨u, v⟩
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, hv⟩, hov⟩
        exact ⟨u, hu, v, ⟨hv, hov⟩, rfl, rfl⟩
      · rintro ⟨u', hu', v', ⟨hv', hov'⟩, rfl, rfl⟩
        exact ⟨⟨hu', hv'⟩, hov'⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2))
    · intro u1 _ u2 _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨v2, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
  have hsub : inducedEdges G S ⊆ D.image (fun p => s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [inducedEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff] at he
      have ha : a ∈ S := he.2 a (Or.inl rfl)
      have hb : b ∈ S := he.2 b (Or.inr rfl)
      rcases hcomp a ha b hb he.1 with hab | hba
      · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩,
          Sym2.eq_swap⟩
  calc
    (inducedEdges G S).card ≤ (D.image (fun p => s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ D.card := Finset.card_image_le
    _ = ∑ u ∈ S, (S.filter (fun v => orient u v)).card := hD_card
    _ ≤ ∑ _u ∈ S, r := Finset.sum_le_sum (fun u hu => hout u hu)
    _ = S.card * r := by simp
    _ = r * S.card := Nat.mul_comm _ _

/-- Corollary of `bfs_block_orientation`: every induced subgraph on any subset `S`
of a radius-`R₀` ball (`2 * R₀ + 1 ≤ g₀`) satisfies `e(S) ≤ r * |S|`
(hence average degree `≤ 2 * r ≤ 2 * (r + 1)`). -/
theorem bfs_ball_edge_bound {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (hdisj : Disjoint L R)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (block : V → V → β) {r g₀ : ℕ}
    (hblock_size : ∀ y ∈ R, ∀ b : β,
      ((G.neighborFinset y).filter (fun x => block y x = b)).card ≤ r)
    (hcycle : BlockCycleCond G R block g₀)
    (root : V) (R₀ : ℕ) (hR₀ : 2 * R₀ + 1 ≤ g₀)
    (S : Finset V) (hSB : S ⊆ bfsBall G root R₀) :
    (inducedEdges G S).card ≤ r * S.card := by
  obtain ⟨orient, hdec, _, _, hcomp, hout⟩ :=
    bfs_block_orientation G L R hdisj hbip block hblock_size hcycle root R₀ hR₀
  let _ : DecidableRel orient := hdec
  exact inducedEdges_le_of_orientation G S r orient
    (fun u hu v hv hadj => hcomp u (hSB hu) v (hSB hv) hadj)
    (fun u hu => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hSB)) (hout u (hSB hu)))

/-- Section 4 Exponential Ball Growth and `5r`-Degeneracy (p. 5 of 2612.05410v1):
Under condition (2.1) up to `g₀` with block sizes at most `r ≥ 1` and `2 * R₀ + 1 ≤ g₀`,
every nonempty induced subgraph on `W : Finset V` with `|W| < (5 / 2) ^ R₀` contains
a vertex of induced degree strictly less than `5 * r` (establishing `5r`-degeneracy on
all subgraphs of order at most `T^2 < (5 / 2) ^ R₀`). -/
theorem bfs_ball_growth_and_degeneracy {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (hdisj : Disjoint L R)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (block : V → V → β) {r g₀ R₀ : ℕ} (hr : 1 ≤ r)
    (hblock_size : ∀ y ∈ R, ∀ b : β,
      ((G.neighborFinset y).filter (fun x => block y x = b)).card ≤ r)
    (hcycle : BlockCycleCond G R block g₀)
    (hR₀ : 2 * R₀ + 1 ≤ g₀)
    (W : Finset V) (hWne : W.Nonempty) (hWsmall : (W.card : ℝ) < (5 / 2 : ℝ) ^ R₀) :
    ∃ v ∈ W, inducedDeg G W v < 5 * r := by
  classical
  by_contra hmin
  push Not at hmin
  let GW := G.induce (W : Set V)
  let LW : Finset ↥(W : Set V) := Finset.univ.filter (fun x => x.val ∈ L)
  let RW : Finset ↥(W : Set V) := Finset.univ.filter (fun x => x.val ∈ R)
  have hdisjW : Disjoint LW RW := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
  have hbipW : ∀ u v : ↥(W : Set V), GW.Adj u v → (u ∈ LW ∧ v ∈ RW) ∨ (u ∈ RW ∧ v ∈ LW) := by
    intro u v huv
    rcases hbip u.val v.val huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  let blockW : ↥(W : Set V) → ↥(W : Set V) → β := fun y x => block y.val x.val
  have hblockW : ∀ y ∈ RW, ∀ b : β,
      ((GW.neighborFinset y).filter (fun x => blockW y x = b)).card ≤ r := by
    intro y hy b
    have hyR : y.val ∈ R := (Finset.mem_filter.mp hy).2
    have hmap : ((GW.neighborFinset y).filter (fun x => blockW y x = b)).image Subtype.val ⊆
        (G.neighborFinset y.val).filter (fun x => block y.val x = b) := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      have hx'f := Finset.mem_filter.mp hx'
      exact Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G y.val x'.val).mpr
          ((SimpleGraph.mem_neighborFinset GW y x').mp hx'f.1), hx'f.2⟩
    calc
      ((GW.neighborFinset y).filter (fun x => blockW y x = b)).card
          = (((GW.neighborFinset y).filter (fun x => blockW y x = b)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((G.neighborFinset y.val).filter (fun x => block y.val x = b)).card :=
            Finset.card_le_card hmap
      _ ≤ r := hblock_size y.val hyR b
  have hcycleW : BlockCycleCond GW RW blockW g₀ := by
    intro y hy c hc hclen
    have hyR : y.val ∈ R := (Finset.mem_filter.mp hy).2
    let f : GW →g G := (SimpleGraph.Embedding.induce (W : Set V)).toHom
    let cG : G.Walk y.val y.val := c.map f
    have hcG_len_eq : cG.length = c.length := Walk.length_map f c
    have hcG_cyc : cG.IsCycle := by
      rw [Walk.isCycle_def] at hc ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def]
        have htr : c.edges.Nodup := hc.1.edges_nodup
        change (c.map f).edges.Nodup
        rw [Walk.edges_map]
        exact htr.map (Sym2.map.injective Subtype.val_injective)
      · intro hnil
        have h0 : cG.length = 0 := by rw [hnil]; rfl
        have hlen3 : 3 ≤ c.length := (Walk.isCycle_def c |>.mpr hc).three_le_length
        omega
      · change (c.map f).support.tail.Nodup
        rw [Walk.support_map, ← List.map_tail]
        exact hc.2.2.map Subtype.val_injective
    have hlenG : cG.length ≤ g₀ := by rw [hcG_len_eq]; exact hclen
    have hres := hcycle y.val hyR cG hcG_cyc hlenG
    have h1 : cG.getVert 1 = (c.getVert 1).val := Walk.getVert_map f c 1
    have h2 : cG.getVert (cG.length - 1) = (c.getVert (c.length - 1)).val := by
      rw [hcG_len_eq]
      exact Walk.getVert_map f c (c.length - 1)
    rw [h1, h2] at hres
    exact hres
  obtain ⟨r0, hr0⟩ := hWne
  let root : ↥(W : Set V) := ⟨r0, hr0⟩
  have hgrow : ∀ i : ℕ, i ≤ R₀ →
      ((5 / 2 : ℝ) ^ i) ≤ ((bfsBall GW root i).card : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hroot_mem : root ∈ bfsBall GW root 0 :=
        mem_bfsBall.mpr ⟨SimpleGraph.Reachable.refl _, by simp⟩
      have hpos : 1 ≤ (bfsBall GW root 0).card := Finset.card_pos.mpr ⟨root, hroot_mem⟩
      simpa using (by exact_mod_cast hpos : (1 : ℝ) ≤ ((bfsBall GW root 0).card : ℝ))
    | succ i ih =>
      intro hi
      have hih := ih (by omega)
      let Bi := bfsBall GW root i
      let Bi1 := bfsBall GW root (i + 1)
      have hBi_sub : Bi ⊆ Bi1 := by
        intro v hv
        have hv' := mem_bfsBall.mp hv
        exact mem_bfsBall.mpr ⟨hv'.1, by omega⟩
      have hdeg_in_Bi1 : ∀ v ∈ Bi, 5 * r ≤ inducedDeg GW Bi1 v := by
        intro v hv
        have hv_info := mem_bfsBall.mp hv
        have hsub_nbr : GW.neighborFinset v ⊆ Bi1 := by
          intro u hu
          have hadj : GW.Adj v u := (SimpleGraph.mem_neighborFinset GW v u).mp hu
          have hreach : GW.Reachable root u :=
            SimpleGraph.Reachable.trans hv_info.1 hadj.reachable
          have hdist : GW.dist root u ≤ i + 1 := by
            have htri := hv_info.1.dist_triangle_left u
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
            omega
          exact mem_bfsBall.mpr ⟨hreach, hdist⟩
        have hinter : GW.neighborFinset v ∩ Bi1 = GW.neighborFinset v :=
          Finset.inter_eq_left.mpr hsub_nbr
        have hdeg_eq : (GW.neighborFinset v).card = inducedDeg G W v.val := by
          unfold inducedDeg
          have hbij : (GW.neighborFinset v).image Subtype.val = G.neighborFinset v.val ∩ W := by
            ext x
            simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_inter]
            constructor
            · rintro ⟨u, huv, rfl⟩
              exact ⟨huv, u.property⟩
            · rintro ⟨hvx, hxW⟩
              exact ⟨⟨x, hxW⟩, hvx, rfl⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        unfold inducedDeg
        rw [hinter, hdeg_eq]
        exact hmin v.val v.property
      have hedge_Bi1 : (inducedEdges GW Bi1).card ≤ r * Bi1.card :=
        bfs_ball_edge_bound GW LW RW hdisjW hbipW blockW hblockW hcycleW root (i + 1)
          (by omega) Bi1 (Finset.Subset.refl _)
      have hvol_le : 5 * r * Bi.card ≤ 2 * r * Bi1.card := by
        calc
          5 * r * Bi.card = Bi.card * (5 * r) := Nat.mul_comm _ _
          _ = ∑ _v ∈ Bi, (5 * r) := by simp
          _ ≤ ∑ v ∈ Bi, inducedDeg GW Bi1 v := Finset.sum_le_sum hdeg_in_Bi1
          _ ≤ ∑ v ∈ Bi1, inducedDeg GW Bi1 v :=
                Finset.sum_le_sum_of_subset hBi_sub
          _ = inducedVol GW Bi1 Bi1 := rfl
          _ = 2 * (inducedEdges GW Bi1).card := inducedVol_self_eq_two_mul_edges GW Bi1
          _ ≤ 2 * (r * Bi1.card) := Nat.mul_le_mul_left 2 hedge_Bi1
          _ = 2 * r * Bi1.card := by ring
      have h52 : 5 * Bi.card ≤ 2 * Bi1.card := by
        have : r * (5 * Bi.card) ≤ r * (2 * Bi1.card) := by linarith
        exact Nat.le_of_mul_le_mul_left this hr
      have h52_r : (5 / 2 : ℝ) * (Bi.card : ℝ) ≤ (Bi1.card : ℝ) := by
        have hcast : (5 : ℝ) * (Bi.card : ℝ) ≤ (2 : ℝ) * (Bi1.card : ℝ) := by exact_mod_cast h52
        linarith
      calc
        (5 / 2 : ℝ) ^ (i + 1) = (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ i := by rw [pow_succ']
        _ ≤ (5 / 2 : ℝ) * (Bi.card : ℝ) := mul_le_mul_of_nonneg_left hih (by norm_num)
        _ ≤ (Bi1.card : ℝ) := h52_r
  have hfinal := hgrow R₀ le_rfl
  have hleW : (bfsBall GW root R₀).card ≤ W.card := by
    calc
      (bfsBall GW root R₀).card ≤ Fintype.card ↥(W : Set V) := Finset.card_le_univ _
      _ = W.card := Fintype.card_coe W
  have hleW_r : ((bfsBall GW root R₀).card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hleW
  linarith

end Conjectures.Erdos.P585
