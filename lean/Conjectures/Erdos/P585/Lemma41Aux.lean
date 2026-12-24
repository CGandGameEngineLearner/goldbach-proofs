import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.Sec4Sampling
import Conjectures.Erdos.P585.SpectralFoundations
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec45Blocks

/-!
# Auxiliary Engine for Section 4 Lemma 4.1 (`2612.05410v1`, pp. 5-6)

This module provides the deterministic spectral, short-walk, and coupled-redraw building
blocks for `Lemma41.lean`:

1. **Short-walk bound `(4.1)` (`short_walk_bound_41`)**:
   Bridging `BlockPartition.SatisfiesCycleCond` to `Sec45Blocks.bfs_block_orientation` and
   applying `SpectralFoundations.schur_test_l2` to bound `Spec.rwPow H i x₀ y`.
2. **Spectral subspace eigenbasis & localization `(4.2)`**:
   Diagonalizing `K44.rwOp` on `EuclideanSpace ℝ V` via `LinearMap.IsSymmetric.eigenvectorBasis`
   to prove invariance, preimage norm bound, orthogonal spectral gap, `S`-restricted orthogonal
   projection, and pointwise Dirichlet energy localization `localDirichlet_le_of_short_walk`.
3. **Coupled LLL redraw engine (`coupled_redraw_exists`, `eligibleSet_prob_le`)**:
   Row-hop distance `s_y`, eligible redraw set `B(S₀)`, local coordinate dependence,
   union bound `Pr(y ∈ B) ≤ D^(-3)`, and conditional LLL redraw existence via
   `Sec4Sampling.coupled_redraw_mean_shift` + `ProbFoundations.symmetric_lll_exists`.
4. **Bridges & greedy coloring**:
   Exact bridge lemmas between `K44`, `Sec4Sampling`, and `HoffmanRounding`, plus
   finite conflict-graph greedy coloring (`exists_coloring_disjoint_supp`).
-/

open scoped BigOperators
open Conjectures.Erdos.P585.Spec

namespace Conjectures.Erdos.P585.Lemma41

/-! ## Section 1: Bridges between K44, HoffmanRounding, and Sec4Sampling -/

lemma s4DegInner_eq_degInner {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V → ℝ) :
    s4DegInner H u v = degInner H u v := rfl

lemma s4RwOp_eq_rwOp {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u : V → ℝ) :
    s4RwOp H u = rwOp H u := by
  ext x
  simp [s4RwOp, rwOp, div_eq_inv_mul]

lemma localEnergy_eq_localDirichlet {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : V → ℝ) (x : V) :
    localEnergy H f x = localDirichlet H x f := rfl

lemma totalEnergy_eq_dirichletEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : V → ℝ) :
    totalEnergy H f = dirichletEnergy H f := rfl

lemma degreeNormSq_eq_degNormSq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : V → ℝ) :
    degreeNormSq H f = degNormSq H f := by
  rw [degNormSq_eq_sum_sq]
  rfl

lemma induced_degree_eq_card_inter {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (x : S) :
    (induceFinset H S).degree x = (H.neighborFinset x.1 ∩ S).card := by
  rw [← (induceFinset H S).card_neighborFinset_eq_degree x]
  refine Finset.card_bij (fun (y : S) _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyN, hyS⟩
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    exact ((induceFinset H S).mem_neighborFinset x ⟨y, hyS⟩).mpr ((H.mem_neighborFinset x.1 y).mp hyN)

lemma inducedEnergy_eq_dirichletEnergy {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (f : V → ℝ) :
    inducedEnergy H S f = dirichletEnergy (induceFinset H S) (fun x : S => f x.1) := by
  unfold inducedEnergy dirichletEnergy localDirichlet
  congr 1
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  refine Finset.sum_bij (fun (y : S) _ => y.1) ?_ ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyN, hyS⟩
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    exact ((induceFinset H S).mem_neighborFinset x ⟨y, hyS⟩).mpr ((H.mem_neighborFinset x.1 y).mp hyN)
  · intro _ _
    rfl

lemma induced_degNormSq_eq {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (f : V → ℝ) (μ : ℝ) :
    degNormSq (induceFinset H S) (fun x : S => f x.1 - μ) =
      ∑ x ∈ S, ((H.neighborFinset x ∩ S).card : ℝ) * (f x - μ) ^ 2 := by
  rw [degNormSq_eq_sum_sq, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [induced_degree_eq_card_inter H S x]

/-! ## Section 2: Short-Walk Bound (4.1) via BFS Orientation and Schur's Test -/

/-- Random-walk transition matrix `P` corresponding to `Spec.rwStep`. -/
noncomputable def rwMatrix {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    Matrix V V ℝ :=
  Matrix.of (fun x y => rwStep H x y)

lemma rwPow_eq_matrix_pow {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ (k : ℕ) (x y : V), rwPow H k x y = (rwMatrix H ^ k) x y
  | 0, x, y => by
      simp [rwPow, Matrix.one_apply]
  | k + 1, x, y => by
      rw [pow_succ', Matrix.mul_apply]
      unfold rwPow
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [rwPow_eq_matrix_pow H k z y]
      rfl

lemma rwPow_nonneg {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ (k : ℕ) (x y : V), 0 ≤ rwPow H k x y
  | 0, x, y => by
      unfold rwPow
      split_ifs <;> norm_num
  | k + 1, x, y => by
      unfold rwPow
      refine Finset.sum_nonneg fun z _ => mul_nonneg ?_ (rwPow_nonneg H k z y)
      unfold rwStep
      split_ifs
      · positivity
      · norm_num

lemma rwPow_sum_eq_one {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hpos : ∀ x : V, 0 < H.degree x) :
    ∀ (k : ℕ) (x : V), ∑ y : V, rwPow H k x y = 1
  | 0, x => by
      classical
      simp [rwPow]
  | k + 1, x => by
      unfold rwPow
      rw [Finset.sum_comm]
      have h1 : ∀ z : V, ∑ y : V, rwStep H x z * rwPow H k z y = rwStep H x z := by
        intro z
        rw [← Finset.mul_sum, rwPow_sum_eq_one H hpos k z, mul_one]
      simp_rw [h1]
      unfold rwStep
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun z => H.Adj x z)) = H.neighborFinset x := by
        ext z
        simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, H.card_neighborFinset_eq_degree x]
      have hd_ne : (H.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos x))
      field_simp [hd_ne]

lemma rwPow_mul_apply_eq_iter {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ (k : ℕ) (u : V → ℝ) (x : V), ∑ y : V, rwPow H k x y * u y = (rwOp H)^[k] u x
  | 0, u, x => by
      classical
      simp [rwPow]
  | k + 1, u, x => by
      rw [Function.iterate_succ_apply']
      unfold rwPow
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ z : V,
          ∑ y : V, rwStep H x z * rwPow H k z y * u y =
            rwStep H x z * ((rwOp H)^[k] u z) := by
        intro z
        rw [← rwPow_mul_apply_eq_iter H k u z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hinner]
      unfold rwStep
      have hfilt :
          ∑ z : V, (if H.Adj x z then (1 : ℝ) / (H.degree x : ℝ) else 0) * ((rwOp H)^[k] u z) =
            ∑ z ∈ H.neighborFinset x, (1 : ℝ) / (H.degree x : ℝ) * ((rwOp H)^[k] u z) := by
        have hpt : ∀ z : V,
            (if H.Adj x z then (1 : ℝ) / (H.degree x : ℝ) else 0) * ((rwOp H)^[k] u z) =
              if H.Adj x z then (1 : ℝ) / (H.degree x : ℝ) * ((rwOp H)^[k] u z) else 0 := by
          intro z
          split_ifs <;> ring
        simp_rw [hpt, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext z
        simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, ← Finset.mul_sum, one_div, ← div_eq_inv_mul]
      rfl

lemma rwPow_reversible {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x) :
    ∀ (k : ℕ) (x y : V), (H.degree x : ℝ) * rwPow H k x y = (H.degree y : ℝ) * rwPow H k y x
  | 0, x, y => by
      classical
      by_cases h : x = y
      · subst h
        simp [rwPow]
      · have h' : y ≠ x := Ne.symm h
        simp [rwPow, h, h']
  | k + 1, x, y => by
      have hstep : ∀ a b : V, (H.degree a : ℝ) * rwStep H a b = (H.degree b : ℝ) * rwStep H b a := by
        intro a b
        unfold rwStep
        by_cases hab : H.Adj a b
        · have hba : H.Adj b a := (H.adj_comm a b).mp hab
          simp only [hab, hba, ↓reduceIte]
          have hda : (H.degree a : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos a))
          have hdb : (H.degree b : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos b))
          field_simp [hda, hdb]
        · have hba : ¬ H.Adj b a := fun h => hab ((H.adj_comm b a).mp h)
          simp [hab, hba]
      have hright : rwPow H (k + 1) y x = ∑ z : V, rwPow H k y z * rwStep H z x := by
        rw [rwPow_eq_matrix_pow, pow_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [rwPow_eq_matrix_pow]
        rfl
      have hleft : rwPow H (k + 1) x y = ∑ z : V, rwStep H x z * rwPow H k z y := rfl
      rw [hleft, hright, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hs := hstep x z
      have hi := rwPow_reversible H hpos k z y
      calc (H.degree x : ℝ) * (rwStep H x z * rwPow H k z y)
          = ((H.degree x : ℝ) * rwStep H x z) * rwPow H k z y := by ring
        _ = ((H.degree z : ℝ) * rwStep H z x) * rwPow H k z y := by rw [hs]
        _ = rwStep H z x * ((H.degree z : ℝ) * rwPow H k z y) := by ring
        _ = rwStep H z x * ((H.degree y : ℝ) * rwPow H k y z) := by rw [hi]
        _ = (H.degree y : ℝ) * (rwPow H k y z * rwStep H z x) := by ring

lemma rwPow_eq_zero_of_not_mem_bfsBall {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ (k : ℕ) (x₀ y : V), y ∉ bfsBall H x₀ k → rwPow H k x₀ y = 0
  | 0, x₀, y, hy => by
      classical
      unfold rwPow
      have hne : x₀ ≠ y := by
        intro heq
        subst heq
        apply hy
        simp [bfsBall]
      simp [hne]
  | k + 1, x₀, y, hy => by
      have hright : rwPow H (k + 1) x₀ y = ∑ z : V, rwPow H k x₀ z * rwStep H z y := by
        rw [rwPow_eq_matrix_pow, pow_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [rwPow_eq_matrix_pow]
        rfl
      rw [hright]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ∈ bfsBall H x₀ k
      · by_cases hadj : H.Adj z y
        · exfalso
          apply hy
          classical
          simp only [bfsBall, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rcases hz with ⟨hreach, hdist⟩
          have hreach_y : H.Reachable x₀ y := hreach.trans hadj.reachable
          refine ⟨hreach_y, ?_⟩
          have htri := hreach.dist_triangle_left y
          have hdy : H.dist z y ≤ 1 := H.dist_le hadj.toWalk
          omega
        · simp [rwStep, hadj]
      · rw [rwPow_eq_zero_of_not_mem_bfsBall H k x₀ z hz, zero_mul]

lemma rwPow_eq_restricted_pow {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x₀ : V) (R₀ : ℕ) :
    let B := bfsBall H x₀ R₀
    let Q : Matrix V V ℝ := Matrix.of (fun u v => if u ∈ B ∧ v ∈ B then rwStep H u v else 0)
    ∀ (k : ℕ), k ≤ R₀ → ∀ y : V, rwPow H k x₀ y = (Q ^ k) x₀ y := by
  intro B Q k hk
  induction k with
  | zero =>
    intro y
    classical
    simp [rwPow, Matrix.one_apply]
  | succ m ih =>
    intro y
    have hm : m ≤ R₀ := Nat.le_of_succ_le hk
    have hright : rwPow H (m + 1) x₀ y = ∑ z : V, rwPow H m x₀ z * rwStep H z y := by
      rw [rwPow_eq_matrix_pow, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [rwPow_eq_matrix_pow]
      rfl
    rw [hright, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih hm z]
    by_cases hz : z ∈ bfsBall H x₀ m
    · have hzB : z ∈ B := by
        classical
        simp only [B, bfsBall, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨hz.1, hz.2.trans hm⟩
      by_cases hadj : H.Adj z y
      · have hyB : y ∈ B := by
          classical
          simp only [B, bfsBall, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have hreach_y : H.Reachable x₀ y := hz.1.trans hadj.reachable
          have htri := hz.1.dist_triangle_left y
          have hdy : H.dist z y ≤ 1 := H.dist_le hadj.toWalk
          exact ⟨hreach_y, by omega⟩
        simp [Q, hzB, hyB]
      · simp [Q, rwStep, hadj]
    · have h0 : rwPow H m x₀ z = 0 := rwPow_eq_zero_of_not_mem_bfsBall H m x₀ z hz
      rw [← ih hm z, h0, zero_mul, zero_mul]

/-- **Short-walk bound `(4.1)` (Section 4, p. 5)**:
Under `bp.SatisfiesCycleCond (2 * i + 1)` and degree bounds `c_deg * D ≤ d_x ≤ C_deg * D`,
every `i`-step random-walk transition probability satisfies
`rwPow H i x₀ y ≤ ((2 * √C_deg / c_deg) * √(r / D)) ^ i`. -/
theorem short_walk_bound_41
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {r : ℕ} (bp : BlockPartition H L R r)
    {c_deg C_deg D : ℝ} (hc : 0 < c_deg) (hC : 0 ≤ C_deg) (hD : 0 < D)
    (hdeg : ∀ x : V, c_deg * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ C_deg * D)
    {i g₀ : ℕ} (hi : 2 * i + 1 ≤ g₀) (hcond : bp.SatisfiesCycleCond g₀)
    (x₀ y : V) :
    rwPow H i x₀ y ≤
      ((2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)) ^ i := by
  classical
  -- Build Finset bipartition and block coloring for bfs_block_orientation.
  let L_fin : Finset V := Finset.univ.filter (· ∈ L)
  let R_fin : Finset V := Finset.univ.filter (· ∈ R)
  have hdisj : Disjoint L_fin R_fin := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp hvL).2 (Finset.mem_filter.mp hvR).2
  have hbip : ∀ u v, H.Adj u v → (u ∈ L_fin ∧ v ∈ R_fin) ∨ (u ∈ R_fin ∧ v ∈ L_fin) := by
    intro u v huv
    rcases bp.bipartite.edges_between huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let block : V → V → Finset V :=
    fun v x => (H.neighborFinset v).filter (fun z => bp.sameBlock v x z)
  have hblock_size : ∀ v ∈ R_fin, ∀ b : Finset V,
      ((H.neighborFinset v).filter (fun x => block v x = b)).card ≤ r := by
    intro v hv b
    have hvR : v ∈ R := (Finset.mem_filter.mp hv).2
    by_cases hne : ((H.neighborFinset v).filter (fun x => block v x = b)).Nonempty
    · rcases hne with ⟨x₀', hx₀'⟩
      rcases Finset.mem_filter.mp hx₀' with ⟨hx₀N, hx₀b⟩
      have hsub : (H.neighborFinset v).filter (fun x => block v x = b) ⊆ block v x₀' := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxN, hxb⟩
        have hmem : x ∈ block v x := Finset.mem_filter.mpr ⟨hxN, bp.refl v x⟩
        rw [hxb, ← hx₀b] at hmem
        exact hmem
      have hcard_le := Finset.card_le_card hsub
      have hset : ((block v x₀' : Finset V) : Set V) = {z : V | H.Adj v z ∧ bp.sameBlock v x₀' z} := by
        ext z
        simp [block, SimpleGraph.mem_neighborFinset]
      have hncard : (block v x₀').card = {z : V | H.Adj v z ∧ bp.sameBlock v x₀' z}.ncard := by
        rw [← hset, Set.ncard_coe_finset]
      rw [hncard] at hcard_le
      exact hcard_le.trans (bp.block_size_le v hvR x₀' ((H.mem_neighborFinset v x₀').mp hx₀N))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le r
  have hcycle : BlockCycleCond H R_fin block g₀ := by
    intro v hv c hc hlen
    have hvR : v ∈ R := (Finset.mem_filter.mp hv).2
    have hlen3 : 3 ≤ c.length := hc.three_le_length
    have he1 : s(v, c.getVert 1) ∈ c.edges := by
      cases c with
      | nil => simp at hlen3
      | cons hadj p =>
        simp
    have he2 : s(v, c.getVert (c.length - 1)) ∈ c.edges := by
      have hrev : c.reverse.IsCycle := hc.reverse
      have hrev1 : s(v, c.reverse.getVert 1) ∈ c.reverse.edges := by
        cases hrc : c.reverse with
        | nil =>
          have h1 := hrev.three_le_length
          rw [hrc] at h1
          simp at h1
        | cons hadj p =>
          simp
      have hget : c.reverse.getVert 1 = c.getVert (c.length - 1) := by
        rw [SimpleGraph.Walk.getVert_reverse c 1]
      rw [hget, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hrev1
      exact hrev1
    have hsb : bp.sameBlock v (c.getVert 1) (c.getVert (c.length - 1)) :=
      hcond v c hc hlen v hvR _ _ he1 he2
    ext z
    simp only [block, Finset.mem_filter]
    exact ⟨fun ⟨hz, hs⟩ => ⟨hz, bp.trans v _ _ _ (bp.symm v _ _ hsb) hs⟩,
      fun ⟨hz, hs⟩ => ⟨hz, bp.trans v _ _ _ hsb hs⟩⟩
  -- Apply bfs_block_orientation on B = bfsBall H x₀ i.
  obtain ⟨orient, _, hor_mem, hor_asym, hor_cover, hor_out⟩ :=
    bfs_block_orientation H L_fin R_fin hdisj hbip block hblock_size hcycle x₀ i hi
  let B := bfsBall H x₀ i
  let Q : Matrix V V ℝ := Matrix.of (fun u v => if u ∈ B ∧ v ∈ B then rwStep H u v else 0)
  let Q₁ : V → V → ℝ := fun u v => if orient u v then (1 : ℝ) / (H.degree u : ℝ) else 0
  let Q₂ : V → V → ℝ := fun u v => if orient v u then (1 : ℝ) / (H.degree u : ℝ) else 0
  have hQ_eq : ∀ u v, Q u v = Q₁ u v + Q₂ u v := by
    intro u v
    by_cases huv : u ∈ B ∧ v ∈ B
    · by_cases hadj : H.Adj u v
      · rcases hor_cover u huv.1 v huv.2 hadj with h1 | h2
        · have h2 : ¬ orient v u := hor_asym u v h1
          simp [Q, Q₁, Q₂, huv, rwStep, hadj, h1, h2]
        · have h1 : ¬ orient u v := fun h => hor_asym v u h2 h
          simp [Q, Q₁, Q₂, huv, rwStep, hadj, h1, h2]
      · have h1 : ¬ orient u v := fun h => hadj (hor_mem u v h).2.2
        have h2 : ¬ orient v u := fun h => hadj ((H.adj_comm v u).mp (hor_mem v u h).2.2)
        simp [Q, Q₁, Q₂, huv, rwStep, hadj, h1, h2]
    · have h1 : ¬ orient u v := fun h => huv ⟨(hor_mem u v h).1, (hor_mem u v h).2.1⟩
      have h2 : ¬ orient v u := fun h => huv ⟨(hor_mem v u h).2.1, (hor_mem v u h).1⟩
      simp [Q, Q₁, Q₂, huv, h1, h2]
  have hcd_pos : 0 < c_deg * D := mul_pos hc hD
  -- Schur test bounds on Q₁ and Q₂.
  have hQ1_row : ∀ u, ∑ v, |Q₁ u v| ≤ (r : ℝ) / (c_deg * D) := by
    intro u
    by_cases huB : u ∈ B
    · have h1 : ∑ v, |Q₁ u v| ≤ ∑ v ∈ B.filter (fun v => orient u v), (1 : ℝ) / (c_deg * D) := by
        have hpt : ∀ v : V, |Q₁ u v| = if orient u v then (1 : ℝ) / (H.degree u : ℝ) else 0 := by
          intro v
          unfold Q₁
          split_ifs
          · exact abs_of_nonneg (by positivity)
          · simp
        simp_rw [hpt, ← Finset.sum_filter]
        have hsub : Finset.univ.filter (fun v => orient u v) ⊆ B.filter (fun v => orient u v) := by
          intro v hv
          have hov := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨(hor_mem u v hov).2.1, hov⟩
        calc ∑ v ∈ Finset.univ.filter (fun v => orient u v), (1 : ℝ) / (H.degree u : ℝ)
            ≤ ∑ v ∈ B.filter (fun v => orient u v), (1 : ℝ) / (H.degree u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑ _v ∈ B.filter (fun v => orient u v), (1 : ℝ) / (c_deg * D) :=
              Finset.sum_le_sum fun _ _ => one_div_le_one_div_of_le hcd_pos (hdeg u).1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard : ((B.filter (fun v => orient u v)).card : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hor_out u huB
      calc ∑ v, |Q₁ u v|
          ≤ ((B.filter (fun v => orient u v)).card : ℝ) * (1 / (c_deg * D)) := h1
        _ ≤ (r : ℝ) * (1 / (c_deg * D)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (r : ℝ) / (c_deg * D) := by ring
    · have hzero : ∑ v, |Q₁ u v| = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        have hno : ¬ orient u v := fun h => huB (hor_mem u v h).1
        simp [Q₁, hno]
      rw [hzero]
      positivity
  have hQ1_col : ∀ v, ∑ u, |Q₁ u v| ≤ C_deg / c_deg := by
    intro v
    have h1 : ∑ u, |Q₁ u v| ≤ ∑ _u ∈ H.neighborFinset v, (1 : ℝ) / (c_deg * D) := by
      have hpt : ∀ u : V, |Q₁ u v| = if orient u v then (1 : ℝ) / (H.degree u : ℝ) else 0 := by
        intro u
        unfold Q₁
        split_ifs
        · exact abs_of_nonneg (by positivity)
        · simp
      simp_rw [hpt, ← Finset.sum_filter]
      have hsub : Finset.univ.filter (fun u => orient u v) ⊆ H.neighborFinset v := by
        intro u hu
        have hov := (Finset.mem_filter.mp hu).2
        exact (H.mem_neighborFinset v u).mpr ((H.adj_comm u v).mp (hor_mem u v hov).2.2)
      calc ∑ u ∈ Finset.univ.filter (fun u => orient u v), (1 : ℝ) / (H.degree u : ℝ)
          ≤ ∑ u ∈ H.neighborFinset v, (1 : ℝ) / (H.degree u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ _u ∈ H.neighborFinset v, (1 : ℝ) / (c_deg * D) :=
            Finset.sum_le_sum fun u _ => one_div_le_one_div_of_le hcd_pos (hdeg u).1
    rw [Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree v] at h1
    calc ∑ u, |Q₁ u v|
        ≤ (H.degree v : ℝ) * (1 / (c_deg * D)) := h1
      _ ≤ (C_deg * D) * (1 / (c_deg * D)) := mul_le_mul_of_nonneg_right (hdeg v).2 (by positivity)
      _ = C_deg / c_deg := by field_simp [ne_of_gt hD, ne_of_gt hc]
  have hQ2_row : ∀ u, ∑ v, |Q₂ u v| ≤ C_deg / c_deg := by
    intro u
    have h1 : ∑ v, |Q₂ u v| ≤ ∑ _v ∈ H.neighborFinset u, (1 : ℝ) / (c_deg * D) := by
      have hpt : ∀ v : V, |Q₂ u v| = if orient v u then (1 : ℝ) / (H.degree u : ℝ) else 0 := by
        intro v
        unfold Q₂
        split_ifs
        · exact abs_of_nonneg (by positivity)
        · simp
      simp_rw [hpt, ← Finset.sum_filter]
      have hsub : Finset.univ.filter (fun v => orient v u) ⊆ H.neighborFinset u := by
        intro v hv
        have hov := (Finset.mem_filter.mp hv).2
        exact (H.mem_neighborFinset u v).mpr ((H.adj_comm v u).mp (hor_mem v u hov).2.2)
      calc ∑ v ∈ Finset.univ.filter (fun v => orient v u), (1 : ℝ) / (H.degree u : ℝ)
          ≤ ∑ v ∈ H.neighborFinset u, (1 : ℝ) / (H.degree u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ _v ∈ H.neighborFinset u, (1 : ℝ) / (c_deg * D) :=
            Finset.sum_le_sum fun _ _ => one_div_le_one_div_of_le hcd_pos (hdeg u).1
    rw [Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree u] at h1
    calc ∑ v, |Q₂ u v|
        ≤ (H.degree u : ℝ) * (1 / (c_deg * D)) := h1
      _ ≤ (C_deg * D) * (1 / (c_deg * D)) := mul_le_mul_of_nonneg_right (hdeg u).2 (by positivity)
      _ = C_deg / c_deg := by field_simp [ne_of_gt hD, ne_of_gt hc]
  have hQ2_col : ∀ v, ∑ u, |Q₂ u v| ≤ (r : ℝ) / (c_deg * D) := by
    intro v
    by_cases hvB : v ∈ B
    · have h1 : ∑ u, |Q₂ u v| ≤ ∑ _u ∈ B.filter (fun u => orient v u), (1 : ℝ) / (c_deg * D) := by
        have hpt : ∀ u : V, |Q₂ u v| = if orient v u then (1 : ℝ) / (H.degree u : ℝ) else 0 := by
          intro u
          unfold Q₂
          split_ifs
          · exact abs_of_nonneg (by positivity)
          · simp
        simp_rw [hpt, ← Finset.sum_filter]
        have hsub : Finset.univ.filter (fun u => orient v u) ⊆ B.filter (fun u => orient v u) := by
          intro u hu
          have hov := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨(hor_mem v u hov).2.1, hov⟩
        calc ∑ u ∈ Finset.univ.filter (fun u => orient v u), (1 : ℝ) / (H.degree u : ℝ)
            ≤ ∑ u ∈ B.filter (fun u => orient v u), (1 : ℝ) / (H.degree u : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑ _u ∈ B.filter (fun u => orient v u), (1 : ℝ) / (c_deg * D) :=
              Finset.sum_le_sum fun u _ => one_div_le_one_div_of_le hcd_pos (hdeg u).1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard : ((B.filter (fun u => orient v u)).card : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hor_out v hvB
      calc ∑ u, |Q₂ u v|
          ≤ ((B.filter (fun u => orient v u)).card : ℝ) * (1 / (c_deg * D)) := h1
        _ ≤ (r : ℝ) * (1 / (c_deg * D)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (r : ℝ) / (c_deg * D) := by ring
    · have hzero : ∑ u, |Q₂ u v| = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hno : ¬ orient v u := fun h => hvB (hor_mem v u h).1
        simp [Q₂, hno]
      rw [hzero]
      positivity
  -- Combine Q₁ and Q₂ via Schur test and (a + b)^2 ≤ 2 a^2 + 2 b^2.
  let ρ : ℝ := (2 * Real.sqrt C_deg / c_deg) * Real.sqrt ((r : ℝ) / D)
  have hρ_sq : ρ ^ 2 = 4 * ((r : ℝ) / (c_deg * D)) * (C_deg / c_deg) := by
    dsimp only [ρ]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (by positivity)]
    ring
  have hQ_l2 : ∀ z : V → ℝ, ∑ u, (Q.mulVec z u) ^ 2 ≤ ρ ^ 2 * ∑ u, (z u) ^ 2 := by
    intro z
    have hsplit : ∀ u, Q.mulVec z u = (∑ v, Q₁ u v * z v) + (∑ v, Q₂ u v * z v) := by
      intro u
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by rw [hQ_eq u v]; ring
    have h1 := schur_test_l2 Q₁ (by positivity : 0 ≤ (r : ℝ) / (c_deg * D))
      (by positivity : 0 ≤ C_deg / c_deg) hQ1_row hQ1_col z
    have h2 := schur_test_l2 Q₂ (by positivity : 0 ≤ C_deg / c_deg)
      (by positivity : 0 ≤ (r : ℝ) / (c_deg * D)) hQ2_row hQ2_col z
    have hsum :
        ∑ u, (Q.mulVec z u) ^ 2 ≤
          2 * ∑ u, (∑ v, Q₁ u v * z v) ^ 2 + 2 * ∑ u, (∑ v, Q₂ u v * z v) ^ 2 := by
      calc ∑ u, (Q.mulVec z u) ^ 2
          ≤ ∑ u, (2 * (∑ v, Q₁ u v * z v) ^ 2 + 2 * (∑ v, Q₂ u v * z v) ^ 2) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [hsplit u]
            nlinarith [sq_nonneg ((∑ v, Q₁ u v * z v) - (∑ v, Q₂ u v * z v))]
        _ = 2 * ∑ u, (∑ v, Q₁ u v * z v) ^ 2 + 2 * ∑ u, (∑ v, Q₂ u v * z v) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hρ_sq]
    linarith
  have hQ_pow_l2 : ∀ (k : ℕ) (z : V → ℝ),
      ∑ u, ((Q ^ k).mulVec z u) ^ 2 ≤ (ρ ^ 2) ^ k * ∑ u, (z u) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro z
      simp
    | succ m ih =>
      intro z
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc ∑ u, (Q.mulVec ((Q ^ m).mulVec z) u) ^ 2
          ≤ ρ ^ 2 * ∑ u, ((Q ^ m).mulVec z u) ^ 2 := hQ_l2 _
        _ ≤ ρ ^ 2 * ((ρ ^ 2) ^ m * ∑ u, (z u) ^ 2) :=
            mul_le_mul_of_nonneg_left (ih z) (sq_nonneg ρ)
        _ = (ρ ^ 2) ^ (m + 1) * ∑ u, (z u) ^ 2 := by rw [pow_succ']; ring
  -- Evaluate at standard basis vector e_y and read off entry x₀.
  let ey : V → ℝ := Pi.single y (1 : ℝ)
  have hey_norm : ∑ u, (ey u) ^ 2 = 1 := by
    simp [ey, Pi.single_apply]
  have hentry : (Q ^ i).mulVec ey x₀ = (Q ^ i) x₀ y := by
    simp [Matrix.mulVec, dotProduct, ey, Pi.single_apply]
  have hsq_le : ((Q ^ i) x₀ y) ^ 2 ≤ (ρ ^ i) ^ 2 := by
    have h1 := hQ_pow_l2 i ey
    rw [hey_norm, mul_one] at h1
    have hsingle : ((Q ^ i).mulVec ey x₀) ^ 2 ≤ ∑ u, ((Q ^ i).mulVec ey u) ^ 2 :=
      Finset.single_le_sum (fun u _ => sq_nonneg _) (Finset.mem_univ x₀)
    rw [hentry] at hsingle
    have hrhs : (ρ ^ 2) ^ i = (ρ ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    linarith
  rw [rwPow_eq_restricted_pow H x₀ i i le_rfl y]
  exact le_of_sq_le_sq hsq_le (pow_nonneg (by positivity) i)

/-! ## Section 3: Spectral Subspace Eigenbasis and Localization (4.2) -/

/-- Weighted diagonal isomorphism `Φ(f)(x) = √(d_x) * f(x)` identifying `degInner H` with
the Euclidean inner product on `EuclideanSpace ℝ V`. -/
private noncomputable def degIso {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x) :
    (V → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ V where
  toFun f := WithLp.toLp 2 (fun x => Real.sqrt (H.degree x : ℝ) * f x)
  invFun u x := u.ofLp x / Real.sqrt (H.degree x : ℝ)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring
  left_inv f := by
    ext x
    have hs : Real.sqrt (H.degree x : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos x)))
    simp [hs]
  right_inv u := by
    ext x
    have hs : Real.sqrt (H.degree x : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos x)))
    simp [mul_div_cancel₀ _ hs]

private lemma degIso_inner {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x)
    (f g : V → ℝ) :
    @inner ℝ (EuclideanSpace ℝ V) _ (degIso H hpos f) (degIso H hpos g) = degInner H f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, degIso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, degInner]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd : 0 ≤ (H.degree x : ℝ) := Nat.cast_nonneg _
  calc Real.sqrt (H.degree x : ℝ) * g x * (Real.sqrt (H.degree x : ℝ) * f x)
      = (Real.sqrt (H.degree x : ℝ) * Real.sqrt (H.degree x : ℝ)) * f x * g x := by ring
    _ = (H.degree x : ℝ) * f x * g x := by rw [Real.mul_self_sqrt hd]

private lemma rwOp_selfAdjoint_degInner {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x)
    (f g : V → ℝ) :
    degInner H f (rwOp H g) = degInner H (rwOp H f) g := by
  unfold degInner rwOp
  have h1 : ∀ u v : V → ℝ,
      ∑ x : V, (H.degree x : ℝ) * u x * ((∑ y ∈ H.neighborFinset x, v y) / (H.degree x : ℝ)) =
        ∑ x : V, ∑ y : V, if H.Adj x y then u x * v y else 0 := by
    intro u v
    refine Finset.sum_congr rfl fun x _ => ?_
    have hd_ne : (H.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos x))
    have hcancel :
        (H.degree x : ℝ) * u x * ((∑ y ∈ H.neighborFinset x, v y) / (H.degree x : ℝ)) =
          u x * ∑ y ∈ H.neighborFinset x, v y := by
      field_simp [hd_ne]
    rw [hcancel, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  have h2 :
      ∑ x : V, (H.degree x : ℝ) * ((∑ y ∈ H.neighborFinset x, f y) / (H.degree x : ℝ)) * g x =
        ∑ x : V, (H.degree x : ℝ) * g x * ((∑ y ∈ H.neighborFinset x, f y) / (H.degree x : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h2, h1 f g, h1 g f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hadj : H.Adj x y
  · have hba : H.Adj y x := (H.adj_comm x y).mp hadj
    simp [hadj, hba, mul_comm]
  · have hba : ¬ H.Adj y x := fun h => hadj ((H.adj_comm y x).mp h)
    simp [hadj, hba]

/-- Linear map version of `K44.rwOp`. -/
private noncomputable def rwOpLM {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := rwOp H
  map_add' f g := by
    ext x
    simp [rwOp, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    ext x
    simp [rwOp, ← Finset.mul_sum, mul_div_assoc]

/-- Conjugated self-adjoint random-walk operator on `EuclideanSpace ℝ V`. -/
private noncomputable def rwOpEuc {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x) :
    Module.End ℝ (EuclideanSpace ℝ V) :=
  (degIso H hpos).toLinearMap.comp ((rwOpLM H).comp (degIso H hpos).symm.toLinearMap)

private lemma rwOpEuc_isSymmetric {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x) :
    (rwOpEuc H hpos).IsSymmetric := by
  intro u v
  let f := (degIso H hpos).symm u
  let g := (degIso H hpos).symm v
  have hu : u = degIso H hpos f := ((degIso H hpos).apply_symm_apply u).symm
  have hv : v = degIso H hpos g := ((degIso H hpos).apply_symm_apply v).symm
  have hTu : rwOpEuc H hpos u = degIso H hpos (rwOp H f) := by
    simp [rwOpEuc, rwOpLM, f]
  have hTv : rwOpEuc H hpos v = degIso H hpos (rwOp H g) := by
    simp [rwOpEuc, rwOpLM, g]
  rw [hTu, hTv, hu, hv, degIso_inner, degIso_inner, rwOp_selfAdjoint_degInner H hpos]

/-- `Spec.spectralSubspace H ν` is invariant under `K44.rwOp H`. -/
theorem spectralSubspace_rwOp_mem {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ν : ℝ)
    {g : V → ℝ} (hg : g ∈ spectralSubspace H ν) :
    rwOp H g ∈ spectralSubspace H ν := by
  change rwOpLM H g ∈ spectralSubspace H ν
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro v ⟨μ, hμ, hv⟩
    have hveq : rwOpLM H v = μ • v := by ext x; exact hv x
    rw [hveq]
    exact Submodule.smul_mem _ μ (Submodule.subset_span ⟨μ, hμ, hv⟩)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- Constant functions lie in `Spec.spectralSubspace H ν` whenever `ν ≤ 1`. -/
theorem const_mem_spectralSubspace {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x)
    {ν : ℝ} (hν : ν ≤ 1) (a : ℝ) :
    (fun _ : V => a) ∈ spectralSubspace H ν := by
  refine Submodule.subset_span ⟨1, ?_, fun x => ?_⟩
  · simpa using hν
  · unfold rwOp
    rw [Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree x, one_mul]
    have hd_ne : (H.degree x : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos x))
    field_simp [hd_ne]

/-- **Spectral preimage and orthogonal spectral gap on `Spec.spectralSubspace H ν` (Sec 4, p. 5)**:
1. Every `g ∈ spectralSubspace H ν` (`0 < ν`) admits for any `k : ℕ` a preimage `w` with
   `(rwOp H)^[k] w = g` and `degNormSq H w ≤ ν⁻¹ ^ (2 * k) * degNormSq H g`.
2. Every `w ⊥_d spectralSubspace H ν` satisfies `degInner H w (rwOp H w) ≤ ν * degNormSq H w`. -/
theorem spectralSubspace_preimage_and_gap {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x)
    {ν : ℝ} (hν : 0 < ν) :
    (∀ (k : ℕ) (g : V → ℝ), g ∈ spectralSubspace H ν →
      ∃ w : V → ℝ, (rwOp H)^[k] w = g ∧ degNormSq H w ≤ ν⁻¹ ^ (2 * k) * degNormSq H g) ∧
    (∀ w : V → ℝ, (∀ u ∈ spectralSubspace H ν, degInner H w u = 0) →
      degInner H w (rwOp H w) ≤ ν * degNormSq H w) := by
  have hsym := rwOpEuc_isSymmetric H hpos
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let b := hsym.eigenvectorBasis hn
  let lam := hsym.eigenvalues hn
  -- Eigenvectors pulled back via degIso⁻¹.
  let e : Fin (Fintype.card V) → (V → ℝ) := fun j => (degIso H hpos).symm (b j)
  have he_eig : ∀ j x, rwOp H (e j) x = lam j * e j x := by
    intro j x
    have h1 := hsym.apply_eigenvectorBasis hn j
    have h2 : rwOpEuc H hpos (b j) = degIso H hpos (rwOp H (e j)) := by
      simp [rwOpEuc, rwOpLM, e]
    rw [h2] at h1
    have h3 : rwOp H (e j) = lam j • e j := by
      apply (degIso H hpos).injective
      rw [map_smul, h1]
      simp only [e, LinearEquiv.apply_symm_apply]
      rfl
    exact congrFun h3 x
  have hrepr_rwOp : ∀ (u : V → ℝ) (j : Fin (Fintype.card V)),
      b.repr (degIso H hpos (rwOp H u)) j = lam j * b.repr (degIso H hpos u) j := by
    intro u j
    have h1 : degIso H hpos (rwOp H u) = rwOpEuc H hpos (degIso H hpos u) := by
      simp [rwOpEuc, rwOpLM]
    rw [h1]
    exact hsym.eigenvectorBasis_apply_self_apply hn (degIso H hpos u) j
  have hrepr_iter : ∀ (k : ℕ) (u : V → ℝ) (j : Fin (Fintype.card V)),
      b.repr (degIso H hpos ((rwOp H)^[k] u)) j = (lam j) ^ k * b.repr (degIso H hpos u) j := by
    intro k
    induction k with
    | zero => intro u j; simp
    | succ m ih =>
      intro u j
      rw [Function.iterate_succ_apply', hrepr_rwOp, ih u j, pow_succ', mul_assoc]
  have hinner_eq : ∀ u v : V → ℝ,
      degInner H u v = ∑ j, b.repr (degIso H hpos u) j * b.repr (degIso H hpos v) j := by
    intro u v
    rw [← degIso_inner H hpos u v, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hnorm_eq : ∀ u : V → ℝ, degNormSq H u = ∑ j, (b.repr (degIso H hpos u) j) ^ 2 := by
    intro u
    unfold degNormSq
    rw [hinner_eq]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Any g ∈ spectralSubspace H ν has zero coordinate whenever |lam j| < ν.
  have hL_coord : ∀ g ∈ spectralSubspace H ν,
      ∀ j, |lam j| < ν → b.repr (degIso H hpos g) j = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro v ⟨μ, hμ, hv⟩ j hj
      have h1 : b.repr (degIso H hpos (rwOp H v)) j = μ * b.repr (degIso H hpos v) j := by
        have hveq : rwOp H v = μ • v := by ext x; exact hv x
        rw [hveq, map_smul, map_smul]
        rfl
      have h2 := hrepr_rwOp v j
      have hne : lam j ≠ μ := by
        intro heq
        rw [heq] at hj
        linarith
      have hdiff : (lam j - μ) * b.repr (degIso H hpos v) j = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact False.elim (hne (sub_eq_zero.mp h0))
      · exact h0
    · intro j _
      simp
    · intro x y _ _ hx hy j hj
      rw [map_add, map_add]
      change b.repr (degIso H hpos x) j + b.repr (degIso H hpos y) j = 0
      rw [hx j hj, hy j hj, AddZeroClass.add_zero]
    · intro c x _ hx j hj
      rw [map_smul, map_smul]
      change c * b.repr (degIso H hpos x) j = 0
      rw [hx j hj, mul_zero]
  constructor
  · -- Part 1: Preimage w with (rwOp H)^[k] w = g.
    intro k g hg
    let coeff : EuclideanSpace ℝ (Fin (Fintype.card V)) :=
      WithLp.toLp 2 (fun j =>
        if ν ≤ |lam j| then b.repr (degIso H hpos g) j / (lam j) ^ k else 0)
    let w : V → ℝ := (degIso H hpos).symm (b.repr.symm coeff)
    have hw_repr : ∀ j, b.repr (degIso H hpos w) j = coeff j := by
      intro j
      simp [w]
    refine ⟨w, ?_, ?_⟩
    · apply (degIso H hpos).injective
      apply b.repr.injective
      ext j
      change b.repr (degIso H hpos ((rwOp H)^[k] w)) j = b.repr (degIso H hpos g) j
      rw [hrepr_iter, hw_repr]
      simp only [coeff]
      by_cases hj : ν ≤ |lam j|
      · simp only [hj, ↓reduceIte]
        have hlam_ne : lam j ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hj
          linarith
        have hpow_ne : (lam j) ^ k ≠ 0 := pow_ne_zero k hlam_ne
        field_simp [hpow_ne]
      · simp only [hj, ↓reduceIte, mul_zero]
        exact (hL_coord g hg j (lt_of_not_ge hj)).symm
    · rw [hnorm_eq w, hnorm_eq g, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hw_repr]
      simp only [coeff]
      by_cases hj : ν ≤ |lam j|
      · simp only [hj, ↓reduceIte, div_pow]
        have hlam_sq : ν ^ (2 * k) ≤ ((lam j) ^ k) ^ 2 := by
          have h1 : ν ^ k ≤ |lam j| ^ k := pow_le_pow_left₀ (le_of_lt hν) hj k
          have h2 : (ν ^ k) ^ 2 ≤ (|lam j| ^ k) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (le_of_lt hν) k) h1 2
          have h3 : (|lam j| ^ k) ^ 2 = ((lam j) ^ k) ^ 2 := by
            rw [← abs_pow, sq_abs]
          have h4 : (ν ^ k) ^ 2 = ν ^ (2 * k) := by rw [← pow_mul, mul_comm]
          linarith
        have hpow_pos : 0 < ν ^ (2 * k) := pow_pos hν (2 * k)
        calc (b.repr (degIso H hpos g) j) ^ 2 / ((lam j) ^ k) ^ 2
            = (b.repr (degIso H hpos g) j) ^ 2 * (((lam j) ^ k) ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ (b.repr (degIso H hpos g) j) ^ 2 * (ν ^ (2 * k))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ hpow_pos hlam_sq) (sq_nonneg _)
          _ = ν⁻¹ ^ (2 * k) * (b.repr (degIso H hpos g) j) ^ 2 := by rw [inv_pow]; ring
      · simp only [hj, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
        positivity
  · -- Part 2: Spectral gap on L^⊥.
    intro w hw
    rw [hinner_eq w (rwOp H w), hnorm_eq w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hrepr_rwOp w j]
    by_cases hj : ν ≤ |lam j|
    · have he_mem : e j ∈ spectralSubspace H ν := Submodule.subset_span ⟨lam j, hj, he_eig j⟩
      have hcoord0 : b.repr (degIso H hpos w) j = 0 := by
        have h0 := hw (e j) he_mem
        rw [← degIso_inner H hpos w (e j)] at h0
        have he_eq : degIso H hpos (e j) = b j := (degIso H hpos).apply_symm_apply (b j)
        rw [he_eq, real_inner_comm] at h0
        rw [b.repr_apply_apply]
        exact h0
      simp [hcoord0]
    · have hlt : lam j ≤ ν := (le_abs_self (lam j)).trans (le_of_lt (lt_of_not_ge hj))
      have hrew : b.repr (degIso H hpos w) j * (lam j * b.repr (degIso H hpos w) j) =
          lam j * (b.repr (degIso H hpos w) j) ^ 2 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hlt (sq_nonneg _)

/-- **Orthogonal projection onto `L|_S` in the `d_x / p_x`-weighted inner product (Lemma 4.1, p. 6)**:
For any `f : V → ℝ` and `S : Finset V`, there exists `g ∈ L` such that
`h x = if x ∈ S then f x - g x else 0` satisfies `w = h / p ⊥_d L`. -/
theorem spectralSubspace_proj_on_S {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Submodule ℝ (V → ℝ)) (S : Finset V) (p : V → ℝ) (hp : ∀ x : V, 0 < p x)
    (f : V → ℝ) :
    ∃ g ∈ L,
      let h : V → ℝ := fun x => if x ∈ S then f x - g x else 0
      ∀ u ∈ L, degInner H (fun x => h x / p x) u = 0 := by
  -- Map u : V → ℝ to EuclideanSpace ℝ S via x ↦ √(d_x / p_x) * u x.
  let φ : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S :=
    { toFun := fun u => WithLp.toLp 2 (fun x : S => Real.sqrt ((H.degree x.1 : ℝ) / p x.1) * u x.1)
      map_add' := fun u v => by ext x; simp [mul_add]
      map_smul' := fun c u => by ext x; simp; ring }
  let K : Submodule ℝ (EuclideanSpace ℝ S) := L.map φ
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  obtain ⟨y, hyK, z, hzK, hfyz⟩ := K.exists_add_mem_mem_orthogonal (φ f)
  rcases Submodule.mem_map.mp hyK with ⟨g, hgL, rfl⟩
  refine ⟨g, hgL, ?_⟩
  intro h u huL
  have hinner : @inner ℝ (EuclideanSpace ℝ S) _ (φ u) z = 0 :=
    (Submodule.mem_orthogonal K z).mp hzK (φ u) (Submodule.mem_map_of_mem huL)
  have hz_eq : z = φ f - φ g := by
    have h1 := eq_sub_of_add_eq' hfyz.symm
    exact h1
  rw [hz_eq, ← map_sub, EuclideanSpace.inner_eq_star_dotProduct] at hinner
  simp only [star_trivial, dotProduct, φ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    Pi.sub_apply] at hinner
  unfold degInner
  have hsupp :
      ∑ x : V, (H.degree x : ℝ) * (h x / p x) * u x =
        ∑ x ∈ S, (H.degree x : ℝ) * ((f x - g x) / p x) * u x := by
    have hpt : ∀ x : V, (H.degree x : ℝ) * (h x / p x) * u x =
        if x ∈ S then (H.degree x : ℝ) * ((f x - g x) / p x) * u x else 0 := by
      intro x
      by_cases hx : x ∈ S <;> simp [h, hx]
    simp_rw [hpt, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp
  rw [hsupp, ← Finset.sum_coe_sort S]
  have hmatch :
      ∑ x : S, (H.degree x.1 : ℝ) * ((f x.1 - g x.1) / p x.1) * u x.1 =
        ∑ x : S, (Real.sqrt ((H.degree x.1 : ℝ) / p x.1) * (f x.1 - g x.1)) *
          (Real.sqrt ((H.degree x.1 : ℝ) / p x.1) * u x.1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hnn : 0 ≤ (H.degree x.1 : ℝ) / p x.1 := div_nonneg (Nat.cast_nonneg _) (le_of_lt (hp x.1))
    calc (H.degree x.1 : ℝ) * ((f x.1 - g x.1) / p x.1) * u x.1
        = ((H.degree x.1 : ℝ) / p x.1) * (f x.1 - g x.1) * u x.1 := by ring
      _ = (Real.sqrt ((H.degree x.1 : ℝ) / p x.1) * Real.sqrt ((H.degree x.1 : ℝ) / p x.1)) *
            (f x.1 - g x.1) * u x.1 := by rw [Real.mul_self_sqrt hnn]
      _ = _ := by ring
  rw [hmatch]
  exact hinner

/-- Pointwise Jensen inequality for `k`-step random walks: `((P^k w)(x))^2 ≤ ∑_y P^k(x, y) (w y)^2`. -/
lemma rwPow_jensen_sq {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x)
    (k : ℕ) (w : V → ℝ) (x : V) :
    ((rwOp H)^[k] w x) ^ 2 ≤ ∑ y : V, rwPow H k x y * (w y) ^ 2 := by
  rw [← rwPow_mul_apply_eq_iter H k w x]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun y => Real.sqrt (rwPow H k x y))
    (fun y => Real.sqrt (rwPow H k x y) * w y)
  have hL :
      ∑ y : V, Real.sqrt (rwPow H k x y) * (Real.sqrt (rwPow H k x y) * w y) =
        ∑ y : V, rwPow H k x y * w y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (rwPow_nonneg H k x y)]
  have hR1 : ∑ y : V, (Real.sqrt (rwPow H k x y)) ^ 2 = 1 := by
    have hpt : ∀ y : V, (Real.sqrt (rwPow H k x y)) ^ 2 = rwPow H k x y :=
      fun y => Real.sq_sqrt (rwPow_nonneg H k x y)
    simp_rw [hpt]
    exact rwPow_sum_eq_one H hpos k x
  have hR2 : ∑ y : V, (Real.sqrt (rwPow H k x y) * w y) ^ 2 = ∑ y : V, rwPow H k x y * (w y) ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_pow, Real.sq_sqrt (rwPow_nonneg H k x y)]
  rw [hL, hR1, hR2, one_mul] at hCS
  exact hCS

/-- **Pointwise Spectral Energy Localization `(4.2)` (Section 4, p. 5)**:
If `rwPow H i x y ≤ α` for all `x, y` and `ConditionP H C_P T` holds (`0 < ν ≤ 1`), then
for every `x : V` and every `g ∈ spectralSubspace H ν`,
`localDirichlet H x g ≤ 4 * C_P * T ^ 2 * (α * ν⁻¹ ^ (2 * i)) * dirichletEnergy H g`. -/
theorem localDirichlet_le_of_short_walk
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hpos : ∀ x : V, 0 < H.degree x)
    {ν C_P T α : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hα : 0 ≤ α)
    (hP : ConditionP H C_P T)
    (i : ℕ) (hwalk : ∀ u v : V, rwPow H i u v ≤ α)
    (x : V) (g : V → ℝ) (hg : g ∈ spectralSubspace H ν) :
    localDirichlet H x g ≤
      4 * C_P * T ^ 2 * (α * ν⁻¹ ^ (2 * i)) * dirichletEnergy H g := by
  -- Subtract the degree-weighted mean so ‖g'‖_d^2 ≤ C_P T^2 E(g).
  let a := degMean H g
  let g' : V → ℝ := fun u => g u - a
  have hg'_mem : g' ∈ spectralSubspace H ν :=
    Submodule.sub_mem _ hg (const_mem_spectralSubspace H hpos hν1 a)
  have hE_eq : dirichletEnergy H g' = dirichletEnergy H g := dirichletEnergy_sub_const H g a
  have hloc_eq : localDirichlet H x g' = localDirichlet H x g := by
    unfold localDirichlet
    refine Finset.sum_congr rfl fun y _ => by dsimp only [g']; ring
  have hnorm_g' : degNormSq H g' ≤ C_P * T ^ 2 * dirichletEnergy H g := by
    rw [conditionP_iff_degMean] at hP
    exact hP g
  -- Write g' = P^i w with ‖w‖_d^2 ≤ ν^{-2i} ‖g'‖_d^2.
  obtain ⟨w, hw_eq, hw_norm⟩ := (spectralSubspace_preimage_and_gap H hpos hν0).1 i g' hg'_mem
  -- Bound d_x (g' x)^2 ≤ α ‖w‖_d^2.
  have hterm1 : (H.degree x : ℝ) * (g' x) ^ 2 ≤ α * degNormSq H w := by
    rw [← hw_eq]
    have hj := rwPow_jensen_sq H hpos i w x
    have hmul := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (H.degree x))
    rw [Finset.mul_sum] at hmul
    have hrev :
        ∑ y : V, (H.degree x : ℝ) * (rwPow H i x y * (w y) ^ 2) =
          ∑ y : V, rwPow H i y x * ((H.degree y : ℝ) * (w y) ^ 2) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hr := rwPow_reversible H hpos i x y
      calc (H.degree x : ℝ) * (rwPow H i x y * (w y) ^ 2)
          = ((H.degree x : ℝ) * rwPow H i x y) * (w y) ^ 2 := by ring
        _ = ((H.degree y : ℝ) * rwPow H i y x) * (w y) ^ 2 := by rw [hr]
        _ = rwPow H i y x * ((H.degree y : ℝ) * (w y) ^ 2) := by ring
    rw [hrev] at hmul
    calc (H.degree x : ℝ) * ((rwOp H)^[i] w x) ^ 2
        ≤ ∑ y : V, rwPow H i y x * ((H.degree y : ℝ) * (w y) ^ 2) := hmul
      _ ≤ ∑ y : V, α * ((H.degree y : ℝ) * (w y) ^ 2) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hwalk y x)
            (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = α * degNormSq H w := by rw [← Finset.mul_sum, degNormSq_eq_sum_sq]
  -- Bound ∑_{y ~ x} (g' y)^2 ≤ α ‖w‖_d^2 using P^{i+1}(z, x) ≤ α.
  have hterm2 : ∑ y ∈ H.neighborFinset x, (g' y) ^ 2 ≤ α * degNormSq H w := by
    have hstep1 :
        ∑ y ∈ H.neighborFinset x, (g' y) ^ 2 ≤
          ∑ y ∈ H.neighborFinset x, ∑ z : V, rwPow H i y z * (w z) ^ 2 := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← hw_eq]
      exact rwPow_jensen_sq H hpos i w y
    have hrew :
        ∑ y ∈ H.neighborFinset x, ∑ z : V, rwPow H i y z * (w z) ^ 2 =
          ∑ z : V, (∑ y ∈ H.neighborFinset x, rwPow H i y z) * (w z) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    have hinner : ∀ z : V,
        (∑ y ∈ H.neighborFinset x, rwPow H i y z) * (w z) ^ 2 ≤
          α * ((H.degree z : ℝ) * (w z) ^ 2) := by
      intro z
      have hrev_sum :
          ∑ y ∈ H.neighborFinset x, rwPow H i y z =
            (H.degree z : ℝ) * ∑ y : V, rwPow H i z y * rwStep H y x := by
        have h1 : ∀ y : V, rwStep H y x = if y ∈ H.neighborFinset x then (H.degree y : ℝ)⁻¹ else 0 := by
          intro y
          unfold rwStep
          by_cases hadj : H.Adj y x
          · have hmem : y ∈ H.neighborFinset x := (H.mem_neighborFinset x y).mpr ((H.adj_comm y x).mp hadj)
            simp [hadj, hmem]
          · have hmem : y ∉ H.neighborFinset x := fun h => hadj ((H.adj_comm x y).mp ((H.mem_neighborFinset x y).mp h))
            simp [hadj, hmem]
        simp_rw [h1]
        have h2 :
            ∑ y : V, rwPow H i z y * (if y ∈ H.neighborFinset x then (H.degree y : ℝ)⁻¹ else 0) =
              ∑ y ∈ H.neighborFinset x, rwPow H i z y * (H.degree y : ℝ)⁻¹ := by
          have hpt : ∀ y : V,
              rwPow H i z y * (if y ∈ H.neighborFinset x then (H.degree y : ℝ)⁻¹ else 0) =
                if y ∈ H.neighborFinset x then rwPow H i z y * (H.degree y : ℝ)⁻¹ else 0 := by
            intro y
            split_ifs <;> ring
          simp_rw [hpt, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hr := rwPow_reversible H hpos i y z
        have hdy_ne : (H.degree y : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos y))
        calc rwPow H i y z
            = ((H.degree y : ℝ) * rwPow H i y z) * (H.degree y : ℝ)⁻¹ := by field_simp [hdy_ne]
          _ = ((H.degree z : ℝ) * rwPow H i z y) * (H.degree y : ℝ)⁻¹ := by rw [hr]
          _ = (H.degree z : ℝ) * (rwPow H i z y * (H.degree y : ℝ)⁻¹) := by ring
      have hwalk1 : ∑ y : V, rwPow H i z y * rwStep H y x ≤ α := by
        have hmul : ∑ y : V, rwPow H i z y * rwStep H y x = rwPow H (i + 1) z x := by
          rw [rwPow_eq_matrix_pow, pow_succ, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [rwPow_eq_matrix_pow]
          rfl
        rw [hmul]
        unfold rwPow
        calc ∑ u : V, rwStep H z u * rwPow H i u x
            ≤ ∑ u : V, rwStep H z u * α := by
              refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hwalk u x) ?_
              unfold rwStep
              split_ifs <;> positivity
          _ = (∑ u : V, rwStep H z u) * α := (Finset.sum_mul _ _ _).symm
          _ = 1 * α := by
              have h1 := rwPow_sum_eq_one H hpos 1 z
              have h2 : ∑ y : V, rwPow H 1 z y = ∑ u : V, rwStep H z u := by
                have hpt : ∀ y : V, rwPow H 1 z y = rwStep H z y := by
                  intro y
                  classical
                  simp [rwPow]
                simp_rw [hpt]
              rw [← h2, h1]
          _ = α := one_mul α
      rw [hrev_sum]
      calc (H.degree z : ℝ) * (∑ y : V, rwPow H i z y * rwStep H y x) * (w z) ^ 2
          = (∑ y : V, rwPow H i z y * rwStep H y x) * ((H.degree z : ℝ) * (w z) ^ 2) := by ring
        _ ≤ α * ((H.degree z : ℝ) * (w z) ^ 2) :=
            mul_le_mul_of_nonneg_right hwalk1 (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    calc ∑ y ∈ H.neighborFinset x, (g' y) ^ 2
        ≤ ∑ z : V, (∑ y ∈ H.neighborFinset x, rwPow H i y z) * (w z) ^ 2 := by linarith [hstep1, hrew]
      _ ≤ ∑ z : V, α * ((H.degree z : ℝ) * (w z) ^ 2) := Finset.sum_le_sum fun z _ => hinner z
      _ = α * degNormSq H w := by rw [← Finset.mul_sum, degNormSq_eq_sum_sq]
  -- Combine: E_x(g') ≤ 2 d_x (g' x)^2 + 2 ∑_{y ~ x} (g' y)^2 ≤ 4 α ‖w‖_d^2.
  have hEx_le : localDirichlet H x g' ≤ 4 * α * degNormSq H w := by
    unfold localDirichlet
    have h1 :
        ∑ y ∈ H.neighborFinset x, (g' x - g' y) ^ 2 ≤
          2 * (H.degree x : ℝ) * (g' x) ^ 2 + 2 * ∑ y ∈ H.neighborFinset x, (g' y) ^ 2 := by
      calc ∑ y ∈ H.neighborFinset x, (g' x - g' y) ^ 2
          ≤ ∑ y ∈ H.neighborFinset x, (2 * (g' x) ^ 2 + 2 * (g' y) ^ 2) :=
            Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (g' x + g' y)]
        _ = 2 * (H.degree x : ℝ) * (g' x) ^ 2 + 2 * ∑ y ∈ H.neighborFinset x, (g' y) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              H.card_neighborFinset_eq_degree x, ← Finset.mul_sum]
            ring
    linarith [h1, hterm1, hterm2]
  rw [← hloc_eq]
  have hchain :
      4 * α * degNormSq H w ≤
        4 * α * (ν⁻¹ ^ (2 * i) * (C_P * T ^ 2 * dirichletEnergy H g)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact hw_norm.trans (mul_le_mul_of_nonneg_left hnorm_g' (pow_nonneg (inv_nonneg.mpr (le_of_lt hν0)) _))
  calc localDirichlet H x g'
      ≤ 4 * α * degNormSq H w := hEx_le
    _ ≤ 4 * α * (ν⁻¹ ^ (2 * i) * (C_P * T ^ 2 * dirichletEnergy H g)) := hchain
    _ = 4 * C_P * T ^ 2 * (α * ν⁻¹ ^ (2 * i)) * dirichletEnergy H g := by ring

/-! ## Section 4: Coupled LLL Redraw Engine (Lemma 4.1, p. 6) -/

/-- One-step row-hop expansion of a vertex set `U` along a row family `rows`. -/
def rowStep {V : Type*} [DecidableEq V] (rows : Finset (Finset V)) (U : Finset V) : Finset V :=
  U ∪ (rows.filter (fun A => (A ∩ U).Nonempty)).biUnion id

/-- `k`-step row-hop ball around `U`. -/
def rowExpand {V : Type*} [DecidableEq V] (rows : Finset (Finset V)) :
    ℕ → Finset V → Finset V
  | 0, U => U
  | k + 1, U => rowStep rows (rowExpand rows k U)

/-- `k`-step row-hop neighborhood around a single vertex `y`. -/
def rowBall {V : Type*} [DecidableEq V] (rows : Finset (Finset V)) (y : V) (k : ℕ) : Finset V :=
  rowExpand rows k {y}

lemma subset_rowStep {V : Type*} [DecidableEq V] (rows : Finset (Finset V)) (U : Finset V) :
    U ⊆ rowStep rows U := Finset.subset_union_left

lemma rowStep_mono {V : Type*} [DecidableEq V] (rows : Finset (Finset V))
    {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) : rowStep rows U₁ ⊆ rowStep rows U₂ := by
  intro x hx
  rcases Finset.mem_union.mp hx with hxU | hxB
  · exact Finset.mem_union_left _ (h hxU)
  · rcases Finset.mem_biUnion.mp hxB with ⟨A, hA, hxA⟩
    rcases Finset.mem_filter.mp hA with ⟨hArows, ⟨z, hz⟩⟩
    rcases Finset.mem_inter.mp hz with ⟨hzA, hzU⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, ?_, hxA⟩)
    exact Finset.mem_filter.mpr ⟨hArows, ⟨z, Finset.mem_inter.mpr ⟨hzA, h hzU⟩⟩⟩

lemma rowExpand_mono_step {V : Type*} [DecidableEq V] (rows : Finset (Finset V))
    (U : Finset V) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rowExpand rows k₁ U ⊆ rowExpand rows k₂ U := by
  induction k₂, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ m _ ih => exact ih.trans (subset_rowStep rows _)

lemma mem_rowStep_of_mem_row {V : Type*} [DecidableEq V] (rows : Finset (Finset V))
    {U A : Finset V} (hA : A ∈ rows) {y z : V} (hy : y ∈ A) (hz : z ∈ A) (hzU : z ∈ U) :
    y ∈ rowStep rows U := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, ?_, hy⟩)
  exact Finset.mem_filter.mpr ⟨hA, ⟨z, Finset.mem_inter.mpr ⟨hz, hzU⟩⟩⟩

lemma rowStep_card_le {V : Type*} [DecidableEq V]
    (rows : Finset (Finset V)) {M_row M_inc : ℕ}
    (hrow_card : ∀ A ∈ rows, A.card ≤ M_row)
    (hinc_card : ∀ x : V, (rows.filter (fun A => x ∈ A)).card ≤ M_inc)
    (U : Finset V) :
    (rowStep rows U).card ≤ (1 + M_inc * M_row) * U.card := by
  have h1 : (rowStep rows U).card ≤
      U.card + ((rows.filter (fun A => (A ∩ U).Nonempty)).biUnion id).card :=
    Finset.card_union_le _ _
  have h2 :
      ((rows.filter (fun A => (A ∩ U).Nonempty)).biUnion id).card ≤
        (rows.filter (fun A => (A ∩ U).Nonempty)).card * M_row := by
    calc ((rows.filter (fun A => (A ∩ U).Nonempty)).biUnion id).card
        ≤ ∑ A ∈ rows.filter (fun A => (A ∩ U).Nonempty), A.card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ rows.filter (fun A => (A ∩ U).Nonempty), M_row :=
          Finset.sum_le_sum fun A hA => hrow_card A (Finset.mem_filter.mp hA).1
      _ = (rows.filter (fun A => (A ∩ U).Nonempty)).card * M_row := by
          rw [Finset.sum_const, smul_eq_mul]
  have h3 : (rows.filter (fun A => (A ∩ U).Nonempty)).card ≤ M_inc * U.card := by
    have hsub : rows.filter (fun A => (A ∩ U).Nonempty) ⊆
        U.biUnion (fun x => rows.filter (fun A => x ∈ A)) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hArows, ⟨x, hx⟩⟩
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxU⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hArows, hxA⟩⟩
    calc (rows.filter (fun A => (A ∩ U).Nonempty)).card
        ≤ (U.biUnion (fun x => rows.filter (fun A => x ∈ A))).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ U, (rows.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ U, M_inc := Finset.sum_le_sum fun x _ => hinc_card x
      _ = M_inc * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h4 : (rows.filter (fun A => (A ∩ U).Nonempty)).card * M_row ≤ M_inc * U.card * M_row :=
    Nat.mul_le_mul_right M_row h3
  have h5 : U.card + M_inc * U.card * M_row = (1 + M_inc * M_row) * U.card := by ring
  omega

lemma rowBall_card_le {V : Type*} [DecidableEq V]
    (rows : Finset (Finset V)) {M_row M_inc : ℕ}
    (hrow_card : ∀ A ∈ rows, A.card ≤ M_row)
    (hinc_card : ∀ x : V, (rows.filter (fun A => x ∈ A)).card ≤ M_inc)
    (y : V) :
    ∀ k : ℕ, (rowBall rows y k).card ≤ (1 + M_inc * M_row) ^ k
  | 0 => by simp [rowBall, rowExpand]
  | k + 1 => by
      have h1 := rowStep_card_le rows hrow_card hinc_card (rowBall rows y k)
      have h2 := rowBall_card_le rows hrow_card hinc_card y k
      calc (rowBall rows y (k + 1)).card
          ≤ (1 + M_inc * M_row) * (rowBall rows y k).card := h1
        _ ≤ (1 + M_inc * M_row) * (1 + M_inc * M_row) ^ k := Nat.mul_le_mul_left _ h2
        _ = (1 + M_inc * M_row) ^ (k + 1) := by rw [pow_succ']

/-- Symmetry of row-hop reachability: `z ∈ rowBall rows y k ↔ y ∈ rowBall rows z k`. -/
lemma mem_rowBall_comm {V : Type*} [DecidableEq V] (rows : Finset (Finset V)) :
    ∀ (k : ℕ) (y z : V), z ∈ rowBall rows y k ↔ y ∈ rowBall rows z k := by
  have hfwd : ∀ (k : ℕ) (y z : V), z ∈ rowBall rows y k → y ∈ rowBall rows z k := by
    intro k
    induction k with
    | zero =>
      intro y z hz
      simp only [rowBall, rowExpand, Finset.mem_singleton] at hz ⊢
      exact hz.symm
    | succ m ih =>
      intro y z hz
      rcases Finset.mem_union.mp hz with hzm | hzB
      · exact subset_rowStep rows _ (ih y z hzm)
      · rcases Finset.mem_biUnion.mp hzB with ⟨A, hA, hzA⟩
        rcases Finset.mem_filter.mp hA with ⟨hArows, ⟨w, hw⟩⟩
        rcases Finset.mem_inter.mp hw with ⟨hwA, hwm⟩
        have hyw : y ∈ rowBall rows w m := ih y w hwm
        have hsub : rowBall rows w m ⊆ rowBall rows z (m + 1) := by
          have hw1 : {w} ⊆ rowBall rows z 1 := by
            intro u hu
            rw [Finset.mem_singleton.mp hu]
            exact mem_rowStep_of_mem_row rows hArows hwA hzA (Finset.mem_singleton_self z)
          have hiter : ∀ (t : ℕ) (U₁ U₂ : Finset V), U₁ ⊆ U₂ →
              rowExpand rows t U₁ ⊆ rowExpand rows t U₂ := by
            intro t
            induction t with
            | zero => intro U₁ U₂ h; exact h
            | succ t' iht => intro U₁ U₂ h; exact rowStep_mono rows (iht U₁ U₂ h)
          have hshift : ∀ t : ℕ, rowExpand rows t (rowBall rows z 1) = rowBall rows z (t + 1) := by
            intro t
            induction t with
            | zero => rfl
            | succ t' iht =>
              change rowStep rows (rowExpand rows t' (rowBall rows z 1)) =
                rowStep rows (rowBall rows z (t' + 1))
              rw [iht]
          have h := hiter m {w} (rowBall rows z 1) hw1
          rw [hshift m] at h
          exact h
        exact hsub hyw
  intro k y z
  exact ⟨hfwd k y z, hfwd k z y⟩

/-- Marked rows for an initial sample `ω : V → Bool` at threshold `δ / 4`. -/
noncomputable def markedRows {V : Type*} [DecidableEq V]
    (rows : Finset (Finset V)) (p : V → ℝ) (δ : ℝ) (ω : V → Bool) : Finset (Finset V) := by
  classical
  exact rows.filter (fun A =>
    (δ / 4) * (A.card : ℝ) <
      |∑ y ∈ A, ((if ω y then (1 : ℝ) else 0) / p y - 1)|)

/-- Vertices eligible for redraw: within `M - 1` row-hops of a marked row (`M = ⌈40 / δ⌉`). -/
noncomputable def eligibleSet {V : Type*} [DecidableEq V]
    (rows : Finset (Finset V)) (p : V → ℝ) (δ : ℝ) (M : ℕ) (ω : V → Bool) : Finset V :=
  rowExpand rows M ((markedRows rows p δ ω).biUnion id)

/-- Row-hop distance `s_y` to the union of marked rows, capped at `M`. -/
noncomputable def markedDist {V : Type*} [DecidableEq V]
    (rows : Finset (Finset V)) (p : V → ℝ) (δ : ℝ) (M : ℕ) (ω : V → Bool) (y : V) : ℕ := by
  classical
  let U₀ := (markedRows rows p δ ω).biUnion id
  exact if h : ∃ k < M, y ∈ rowExpand rows k U₀ then Nat.find h else M

/-- Membership `y ∈ eligibleSet rows p δ M ω` holds iff some row intersecting `rowBall rows y M`
is marked. -/
lemma mem_eligibleSet_iff {V : Type*} [DecidableEq V]
    (rows : Finset (Finset V)) (p : V → ℝ) (δ : ℝ) (M : ℕ) (ω : V → Bool) (y : V) :
    y ∈ eligibleSet rows p δ M ω ↔
      ∃ A ∈ markedRows rows p δ ω, (A ∩ rowBall rows y M).Nonempty := by
  -- Prove the general duality: y ∈ rowExpand rows k U ↔ (U ∩ rowBall rows y k).Nonempty.
  have hdual : ∀ (k : ℕ) (U : Finset V) (u : V),
      u ∈ rowExpand rows k U ↔ (U ∩ rowBall rows u k).Nonempty := by
    intro k
    induction k with
    | zero =>
      intro U u
      simp only [rowExpand, rowBall, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun hu => ⟨u, hu, rfl⟩, fun ⟨w, hwU, hwu⟩ => hwu ▸ hwU⟩
    | succ m ih =>
      intro U u
      constructor
      · intro hu
        rcases Finset.mem_union.mp hu with hum | huB
        · rcases (ih U u).mp hum with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hwU, hwb⟩
          exact ⟨w, Finset.mem_inter.mpr ⟨hwU, subset_rowStep rows _ hwb⟩⟩
        · rcases Finset.mem_biUnion.mp huB with ⟨A, hA, huA⟩
          rcases Finset.mem_filter.mp hA with ⟨hArows, ⟨z, hz⟩⟩
          rcases Finset.mem_inter.mp hz with ⟨hzA, hzm⟩
          rcases (ih U z).mp hzm with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hwU, hwb⟩
          have hzw : z ∈ rowBall rows w m := (mem_rowBall_comm rows m z w).mp hwb
          have huw : u ∈ rowBall rows w (m + 1) := mem_rowStep_of_mem_row rows hArows huA hzA hzw
          exact ⟨w, Finset.mem_inter.mpr ⟨hwU, (mem_rowBall_comm rows (m + 1) w u).mp huw⟩⟩
      · rintro ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hwU, hwu⟩
        have huw : u ∈ rowBall rows w (m + 1) := (mem_rowBall_comm rows (m + 1) u w).mp hwu
        rcases Finset.mem_union.mp huw with hum | huB
        · exact subset_rowStep rows _ ((ih U u).mpr
            ⟨w, Finset.mem_inter.mpr ⟨hwU, (mem_rowBall_comm rows m w u).mp hum⟩⟩)
        · rcases Finset.mem_biUnion.mp huB with ⟨A, hA, huA⟩
          rcases Finset.mem_filter.mp hA with ⟨hArows, ⟨z, hz⟩⟩
          rcases Finset.mem_inter.mp hz with ⟨hzA, hzm⟩
          have hzm' : z ∈ rowExpand rows m U :=
            (ih U z).mpr ⟨w, Finset.mem_inter.mpr ⟨hwU, (mem_rowBall_comm rows m w z).mp hzm⟩⟩
          exact mem_rowStep_of_mem_row rows hArows huA hzA hzm'
  rw [eligibleSet, hdual M ((markedRows rows p δ ω).biUnion id) y]
  constructor
  · rintro ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwU, hwb⟩
    rcases Finset.mem_biUnion.mp hwU with ⟨A, hA, hwA⟩
    exact ⟨A, hA, ⟨w, Finset.mem_inter.mpr ⟨hwA, hwb⟩⟩⟩
  · rintro ⟨A, hA, ⟨w, hw⟩⟩
    rcases Finset.mem_inter.mp hw with ⟨hwA, hwb⟩
    exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hwA⟩, hwb⟩⟩

/-- Local coordinate dependence of `y ∈ eligibleSet rows p δ M ω`: depends ONLY on
coordinates in `rowBall rows y (M + 1)`. -/
lemma eligibleSet_local_dependence {V : Type*} [DecidableEq V]
    (rows : Finset (Finset V)) (p : V → ℝ) (δ : ℝ) (M : ℕ) (y : V)
    (ω₁ ω₂ : V → Bool)
    (hagree : ∀ z ∈ rowBall rows y (M + 1), ω₁ z = ω₂ z) :
    y ∈ eligibleSet rows p δ M ω₁ ↔ y ∈ eligibleSet rows p δ M ω₂ := by
  rw [mem_eligibleSet_iff, mem_eligibleSet_iff]
  have hrow_eq : ∀ A ∈ rows, (A ∩ rowBall rows y M).Nonempty →
      (A ∈ markedRows rows p δ ω₁ ↔ A ∈ markedRows rows p δ ω₂) := by
    intro A hArows ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwA, hwb⟩
    have hAsub : A ⊆ rowBall rows y (M + 1) := fun z hzA =>
      mem_rowStep_of_mem_row rows hArows hzA hwA hwb
    have hsum_eq :
        ∑ z ∈ A, ((if ω₁ z then (1 : ℝ) else 0) / p z - 1) =
          ∑ z ∈ A, ((if ω₂ z then (1 : ℝ) else 0) / p z - 1) := by
      refine Finset.sum_congr rfl fun z hzA => ?_
      rw [hagree z (hAsub hzA)]
    classical
    simp only [markedRows, Finset.mem_filter, hArows, true_and, hsum_eq]
  constructor
  · rintro ⟨A, hAm, hne⟩
    have hArows : A ∈ rows := by
      classical
      exact (Finset.mem_filter.mp hAm).1
    exact ⟨A, (hrow_eq A hArows hne).mp hAm, hne⟩
  · rintro ⟨A, hAm, hne⟩
    have hArows : A ∈ rows := by
      classical
      exact (Finset.mem_filter.mp hAm).1
    exact ⟨A, (hrow_eq A hArows hne).mpr hAm, hne⟩

/-- Coordinate projections restricted to a subset `A ⊆ V` are mutually independent in a
product probability space `FinProbSpace.pi Q`. -/
private lemma pi_subset_coord_mutuallyIndep {V : Type} [Fintype V] [DecidableEq V]
    {Ω : V → Type} [∀ v, Fintype (Ω v)] [∀ v, DecidableEq (Ω v)]
    (Q : ∀ v, FinProbSpace (Ω v)) (A : Finset V) (g : ∀ v : V, Ω v → ℝ) :
    (FinProbSpace.pi Q).MutuallyIndep (fun (z : A) (ω : ∀ v, Ω v) => g z.1 (ω z.1)) := by
  classical
  apply FinProbSpace.mutuallyIndep_of_joint_prob
  intro v
  let S_ev : Finset (∀ x, Ω x) := Finset.univ.filter (fun ω => ∀ z : A, g z.1 (ω z.1) = v z)
  have hprod_ind :
      (FinProbSpace.pi Q).prob S_ev =
        (FinProbSpace.pi Q).expect
          (fun ω => ∏ x : V,
            if hx : x ∈ A then (if g x (ω x) = v ⟨x, hx⟩ then (1 : ℝ) else 0) else 1) := by
    rw [← FinProbSpace.expect_indicator]
    congr 1
    ext ω
    by_cases hω : ω ∈ S_ev
    · have hall : ∀ z : A, g z.1 (ω z.1) = v z := (Finset.mem_filter.mp hω).2
      simp only [hω, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun x _ => ?_
      by_cases hx : x ∈ A
      · simp [hx, hall ⟨x, hx⟩]
      · simp [hx]
    · simp only [hω, ↓reduceIte]
      have hex : ∃ z : A, g z.1 (ω z.1) ≠ v z := by
        by_contra hall
        push Not at hall
        exact hω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hall⟩)
      rcases hex with ⟨z, hz⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ z.1) ?_
      simp [z.2, hz]
  rw [hprod_ind, FinProbSpace.pi_expect_prod Q
    (fun x b => if hx : x ∈ A then (if g x b = v ⟨x, hx⟩ then (1 : ℝ) else 0) else 1)]
  have hcoord : ∀ x : V,
      (Q x).expect (fun b =>
        if hx : x ∈ A then (if g x b = v ⟨x, hx⟩ then (1 : ℝ) else 0) else 1) =
      if hx : x ∈ A then
        (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω => g x (ω x) = v ⟨x, hx⟩))
      else 1 := by
    intro x
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceDIte]
      rw [← FinProbSpace.expect_indicator]
      have h1 := FinProbSpace.pi_expect_coord Q x
        (fun b => if g x b = v ⟨x, hx⟩ then (1 : ℝ) else 0)
      rw [← h1]
      congr 1
      ext ω
      simp
    · simp [hx, FinProbSpace.expect_const]
  simp_rw [hcoord]
  rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h; exact Subtype.ext (congrArg (Subtype.val : A → V) h)
  · intro z _; exact ⟨⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, z.2⟩⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- **Union bound on `Pr(y ∈ eligibleSet)` (Lemma 4.1, p. 6)**:
Under independent `Bern(p_x)` sampling with `p₀ ≤ p_x ≤ 1`,
`Pr(y ∈ eligibleSet rows p δ M) ≤ 2 * M_inc * (1 + M_inc * M_row)^M * exp(-p₀² δ² c_min / 8)`. -/
theorem eligibleSet_prob_le {V : Type} [Fintype V] [DecidableEq V]
    (rows : Finset (Finset V)) (p : V → ℝ) (p₀ δ c_min : ℝ)
    (hp₀ : 0 < p₀) (hp : ∀ x : V, p₀ ≤ p x ∧ p x ≤ 1)
    (hδ : 0 < δ) (hcmin : 0 < c_min)
    (hrow_lo : ∀ A ∈ rows, c_min ≤ (A.card : ℝ))
    {M_row M_inc : ℕ}
    (hrow_hi : ∀ A ∈ rows, A.card ≤ M_row)
    (hinc : ∀ x : V, (rows.filter (fun A => x ∈ A)).card ≤ M_inc)
    (M : ℕ) (y : V) :
    let Q : V → FinProbSpace Bool :=
      fun x => FinProbSpace.bernoulli (p x) (le_trans (le_of_lt hp₀) (hp x).1) (hp x).2
    (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω => y ∈ eligibleSet rows p δ M ω)) ≤
      2 * (M_inc : ℝ) * ((1 + M_inc * M_row : ℕ) : ℝ) ^ M *
        Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 8) := by
  classical
  intro Q
  let nearRows : Finset (Finset V) := rows.filter (fun A => (A ∩ rowBall rows y M).Nonempty)
  let badRow : Finset V → Finset (V → Bool) := fun A =>
    Finset.univ.filter (fun ω => A ∈ markedRows rows p δ ω)
  have hsub : Finset.univ.filter (fun ω => y ∈ eligibleSet rows p δ M ω) ⊆
      nearRows.biUnion badRow := by
    intro ω hω
    have hel := (Finset.mem_filter.mp hω).2
    rcases (mem_eligibleSet_iff rows p δ M ω y).mp hel with ⟨A, hAm, hne⟩
    have hArows : A ∈ rows := (Finset.mem_filter.mp hAm).1
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hArows, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hAm⟩⟩
  -- Hoeffding bound for each single row A ∈ rows.
  have hrow_prob : ∀ A ∈ rows,
      (FinProbSpace.pi Q).prob (badRow A) ≤ 2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 8) := by
    intro A hA
    have hA_card : c_min ≤ (A.card : ℝ) := hrow_lo A hA
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le hcmin hA_card
    let X : A → (V → Bool) → ℝ := fun z ω => (if ω z.1 then (1 : ℝ) else 0) / p z.1
    have hX_lo : ∀ z ω, (0 : ℝ) ≤ X z ω := by
      intro z ω
      dsimp only [X]
      split_ifs
      · exact div_nonneg (by norm_num) (le_of_lt (lt_of_lt_of_le hp₀ (hp z.1).1))
      · simp
    have hX_hi : ∀ z ω, X z ω ≤ p₀⁻¹ := by
      intro z ω
      dsimp only [X]
      split_ifs
      · rw [one_div]
        exact inv_anti₀ hp₀ (hp z.1).1
      · simp [inv_nonneg.mpr (le_of_lt hp₀)]
    have hX_exp : ∀ z : A, (FinProbSpace.pi Q).expect (X z) = 1 := by
      intro z
      have h1 : (FinProbSpace.pi Q).expect (X z) =
          (Q z.1).expect (fun b : Bool => (p z.1)⁻¹ * (if b then (1 : ℝ) else 0)) := by
        have h := FinProbSpace.pi_expect_coord Q z.1
          (fun b : Bool => (if b then (1 : ℝ) else 0) / p z.1)
        rw [h]
        congr 1
        ext b
        rw [div_eq_inv_mul]
      rw [h1, FinProbSpace.expect_smul, FinProbSpace.bernoulli_expect_ind]
      exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le hp₀ (hp z.1).1))
    have hX_indep : (FinProbSpace.pi Q).MutuallyIndep X :=
      pi_subset_coord_mutuallyIndep Q A (fun x b => (if b then (1 : ℝ) else 0) / p x)
    have hhoef := hoeffding_ineq_abs (FinProbSpace.pi Q) X (fun _ => 0) (fun _ => p₀⁻¹)
      hX_lo hX_hi hX_indep (by positivity : 0 ≤ (δ / 4) * (A.card : ℝ))
    have hsub_ev : badRow A ⊆
        Finset.univ.filter (fun ω => (δ / 4) * (A.card : ℝ) ≤ |∑ z : A, (X z ω - (FinProbSpace.pi Q).expect (X z))|) := by
      intro ω hω
      have hmark : (δ / 4) * (A.card : ℝ) < |∑ z ∈ A, ((if ω z then (1 : ℝ) else 0) / p z - 1)| :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hω).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_⟩
      have hsum_eq :
          ∑ z : A, (X z ω - (FinProbSpace.pi Q).expect (X z)) =
            ∑ z ∈ A, ((if ω z then (1 : ℝ) else 0) / p z - 1) := by
        simp_rw [hX_exp]
        exact Finset.sum_coe_sort A (fun z => (if ω z then (1 : ℝ) else 0) / p z - 1)
      rw [hsum_eq]
      exact le_of_lt hmark
    have hden : ∑ _z : A, (p₀⁻¹ - 0) ^ 2 = (A.card : ℝ) * p₀⁻¹ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hden] at hhoef
    have hexp_le :
        -2 * ((δ / 4) * (A.card : ℝ)) ^ 2 / ((A.card : ℝ) * p₀⁻¹ ^ 2) ≤
          - p₀ ^ 2 * δ ^ 2 * c_min / 8 := by
      have hsimp :
          -2 * ((δ / 4) * (A.card : ℝ)) ^ 2 / ((A.card : ℝ) * p₀⁻¹ ^ 2) =
            - p₀ ^ 2 * δ ^ 2 * (A.card : ℝ) / 8 := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hp₀]
        ring
      rw [hsimp]
      have hfac : 0 ≤ p₀ ^ 2 * δ ^ 2 := by positivity
      nlinarith
    calc (FinProbSpace.pi Q).prob (badRow A)
        ≤ (FinProbSpace.pi Q).prob _ := FinProbSpace.prob_mono _ hsub_ev
      _ ≤ 2 * Real.exp (-2 * ((δ / 4) * (A.card : ℝ)) ^ 2 / ((A.card : ℝ) * p₀⁻¹ ^ 2)) := hhoef
      _ ≤ 2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 8) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  -- Count nearRows ≤ M_inc * |rowBall rows y M| ≤ M_inc * (1 + M_inc * M_row)^M.
  have hnear_card : nearRows.card ≤ M_inc * (1 + M_inc * M_row) ^ M := by
    have hsub_n : nearRows ⊆ (rowBall rows y M).biUnion (fun z => rows.filter (fun A => z ∈ A)) := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hArows, ⟨z, hz⟩⟩
      rcases Finset.mem_inter.mp hz with ⟨hzA, hzb⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzb, Finset.mem_filter.mpr ⟨hArows, hzA⟩⟩
    calc nearRows.card
        ≤ ((rowBall rows y M).biUnion (fun z => rows.filter (fun A => z ∈ A))).card :=
          Finset.card_le_card hsub_n
      _ ≤ ∑ z ∈ rowBall rows y M, (rows.filter (fun A => z ∈ A)).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ rowBall rows y M, M_inc := Finset.sum_le_sum fun z _ => hinc z
      _ = M_inc * (rowBall rows y M).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ M_inc * (1 + M_inc * M_row) ^ M :=
          Nat.mul_le_mul_left M_inc (rowBall_card_le rows hrow_hi hinc y M)
  calc (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω => y ∈ eligibleSet rows p δ M ω))
      ≤ (FinProbSpace.pi Q).prob (nearRows.biUnion badRow) := FinProbSpace.prob_mono _ hsub
    _ ≤ ∑ A ∈ nearRows, (FinProbSpace.pi Q).prob (badRow A) := FinProbSpace.prob_biUnion_le _ _ _
    _ ≤ ∑ _A ∈ nearRows, (2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 8)) :=
        Finset.sum_le_sum fun A hA => hrow_prob A (Finset.mem_filter.mp hA).1
    _ = (nearRows.card : ℝ) * (2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 8)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((M_inc * (1 + M_inc * M_row) ^ M : ℕ) : ℝ) *
          (2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 8)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnear_card
    _ = 2 * (M_inc : ℝ) * ((1 + M_inc * M_row : ℕ) : ℝ) ^ M *
          Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 8) := by
        push_cast
        ring

/-- **Coupled LLL Redraw Existence (Lemma 4.1, p. 6)**:
For ANY fixed initial sample `ω₀ : V → Bool`, if `e * 2 * exp(-p₀² δ² c_min / 2) * (M_row * M_inc + 1) ≤ 1`,
then there exists a redrawn sample `ω₁ : V → Bool` agreeing with `ω₀` outside
`eligibleSet rows p δ M ω₀` (for `M = Nat.ceil (40 / δ)`) such that EVERY row `A ∈ rows`
satisfies `|(∑ y ∈ A, (if ω₁ y then 1 else 0) / p y) - A.card| ≤ δ * A.card`. -/
theorem coupled_redraw_exists {V : Type} [Fintype V] [DecidableEq V]
    (rows : Finset (Finset V)) (p : V → ℝ) (p₀ δ c_min : ℝ)
    (hp₀ : 0 < p₀) (hp : ∀ x : V, p₀ ≤ p x ∧ p x ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hcmin : 0 < c_min)
    (hrow_lo : ∀ A ∈ rows, c_min ≤ (A.card : ℝ))
    {M_row M_inc : ℕ}
    (hrow_hi : ∀ A ∈ rows, A.card ≤ M_row)
    (hinc : ∀ x : V, (rows.filter (fun A => x ∈ A)).card ≤ M_inc)
    (hlll : Real.exp 1 * (2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 2)) *
      (((M_row * M_inc : ℕ) : ℝ) + 1) ≤ 1)
    (ω₀ : V → Bool) :
    let M := Nat.ceil (40 / δ)
    ∃ ω₁ : V → Bool,
      (∀ y : V, y ∉ eligibleSet rows p δ M ω₀ → ω₁ y = ω₀ y) ∧
      (∀ A ∈ rows,
        |(∑ y ∈ A, (if ω₁ y then (1 : ℝ) else 0) / p y) - (A.card : ℝ)| ≤ δ * (A.card : ℝ)) := by
  classical
  intro M
  let q : V → ℝ := fun y => redrawProb δ (markedDist rows p δ M ω₀ y : ℝ)
  have hcm := coupled_redraw_mean_shift (V := V) δ hδ0 hδ1
  have hq_bounds : ∀ y : V, 0 ≤ q y ∧ q y ≤ 1 := fun y => hcm.1 _ (Nat.cast_nonneg _)
  have hq_zero_outside : ∀ y : V, y ∉ eligibleSet rows p δ M ω₀ → q y = 0 := by
    intro y hy
    have hdist_M : markedDist rows p δ M ω₀ y = M := by
      unfold markedDist
      have hno : ¬ ∃ k < M, y ∈ rowExpand rows k ((markedRows rows p δ ω₀).biUnion id) := by
        rintro ⟨k, hk, hyk⟩
        exact hy (rowExpand_mono_step rows _ (Nat.le_of_lt hk) hyk)
      simp [hno]
    dsimp only [q]
    rw [hdist_M]
    exact hcm.2.1 (M : ℝ) (Nat.le_ceil (40 / δ))
  -- Effective independent Bernoulli retention probabilities p_eff y = (1 - q y) X₀ y + q y * p y.
  let X₀ : V → ℝ := fun y => if ω₀ y then 1 else 0
  let p_eff : V → ℝ := fun y => (1 - q y) * X₀ y + q y * p y
  have hpeff_0 : ∀ y : V, 0 ≤ p_eff y := by
    intro y
    rcases hq_bounds y with ⟨hq0, hq1⟩
    have hX0 : 0 ≤ X₀ y := by dsimp only [X₀]; split_ifs <;> norm_num
    have hp_nn : 0 ≤ p y := le_trans (le_of_lt hp₀) (hp y).1
    dsimp only [p_eff]
    nlinarith
  have hpeff_1 : ∀ y : V, p_eff y ≤ 1 := by
    intro y
    rcases hq_bounds y with ⟨hq0, hq1⟩
    have hX1 : X₀ y ≤ 1 := by dsimp only [X₀]; split_ifs <;> norm_num
    have hp1 : p y ≤ 1 := (hp y).2
    dsimp only [p_eff]
    nlinarith
  let Q_red : ∀ y : V, FinProbSpace Bool :=
    fun y => FinProbSpace.bernoulli (p_eff y) (hpeff_0 y) (hpeff_1 y)
  let P_red := FinProbSpace.pi Q_red
  -- Bad event for row A ∈ rows: |∑_{y ∈ A} (X_y / p_y - 1)| > δ |A|.
  let badEv : {A // A ∈ rows} → Finset (V → Bool) := fun A =>
    Finset.univ.filter (fun ω =>
      δ * (A.1.card : ℝ) < |∑ y ∈ A.1, ((if ω y then (1 : ℝ) else 0) / p y - 1)|)
  -- Dependency graph Γ(A) = rows ≠ A sharing a vertex with A.
  let Γ : {A // A ∈ rows} → Finset {A // A ∈ rows} := fun A =>
    Finset.univ.filter (fun B => B ≠ A ∧ (A.1 ∩ B.1).Nonempty)
  have hΓ_card : ∀ A : {A // A ∈ rows}, (Γ A).card ≤ M_row * M_inc := by
    intro A
    let near : Finset (Finset V) := A.1.biUnion (fun z => rows.filter (fun B => z ∈ B))
    have hcard_inj : (Γ A).card ≤ near.card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro B hB
        rcases Finset.mem_filter.mp hB with ⟨_, _, ⟨z, hz⟩⟩
        rcases Finset.mem_inter.mp hz with ⟨hzA, hzB⟩
        exact Finset.mem_biUnion.mpr ⟨z, hzA, Finset.mem_filter.mpr ⟨B.2, hzB⟩⟩
      · intro B₁ _ B₂ _ h; exact Subtype.ext h
    calc (Γ A).card ≤ near.card := hcard_inj
      _ ≤ ∑ z ∈ A.1, (rows.filter (fun B => z ∈ B)).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ A.1, M_inc := Finset.sum_le_sum fun z _ => hinc z
      _ = A.1.card * M_inc := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M_row * M_inc := Nat.mul_le_mul_right M_inc (hrow_hi A.1 A.2)
  have hind : ∀ (A : {A // A ∈ rows}) (S : Finset {A // A ∈ rows}),
      Disjoint S (insert A (Γ A)) →
      P_red.prob (badEv A ∩ avoid badEv S) = P_red.prob (badEv A) * P_red.prob (avoid badEv S) := by
    refine pi_lll_indep Q_red badEv (fun A => A.1) Γ ?_ ?_
    · intro A ω₁ ω₂ hagree
      have hsum :
          ∑ y ∈ A.1, ((if ω₁ y then (1 : ℝ) else 0) / p y - 1) =
            ∑ y ∈ A.1, ((if ω₂ y then (1 : ℝ) else 0) / p y - 1) :=
        Finset.sum_congr rfl fun y hy => by rw [hagree y hy]
      simp only [badEv, Finset.mem_filter, Finset.mem_univ, true_and, hsum]
    · intro A B hB
      rw [Finset.disjoint_iff_ne]
      intro u hu v hv heq
      subst heq
      apply hB
      by_cases hAB : B = A
      · exact hAB ▸ Finset.mem_insert_self A (Γ A)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hAB, ⟨u, Finset.mem_inter.mpr ⟨hu, hv⟩⟩⟩)
  -- Bound P_red.prob (badEv A) ≤ 2 * exp(-p₀² δ² c_min / 2) for every row A.
  have hprob : ∀ A : {A // A ∈ rows},
      P_red.prob (badEv A) ≤ 2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 2) := by
    intro A
    have hA_card : c_min ≤ (A.1.card : ℝ) := hrow_lo A.1 A.2
    have hA_pos : (0 : ℝ) < (A.1.card : ℝ) := lt_of_lt_of_le hcmin hA_card
    have hA_ne : A.1.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA_pos)
    let X : A.1 → (V → Bool) → ℝ := fun z ω => (if ω z.1 then (1 : ℝ) else 0) / p z.1
    have hX_exp : ∀ z : A.1, P_red.expect (X z) = (1 - q z.1) * (X₀ z.1 / p z.1) + q z.1 := by
      intro z
      have h1 : P_red.expect (X z) =
          (Q_red z.1).expect (fun b => (p z.1)⁻¹ * (if b then (1 : ℝ) else 0)) := by
        have h := FinProbSpace.pi_expect_coord Q_red z.1
          (fun b => (if b then (1 : ℝ) else 0) / p z.1)
        rw [h]
        congr 1
        ext b
        rw [div_eq_inv_mul]
      rw [h1, FinProbSpace.expect_smul, FinProbSpace.bernoulli_expect_ind]
      have hpz_ne : p z.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le hp₀ (hp z.1).1)
      dsimp only [p_eff]
      field_simp [hpz_ne]
    -- Show conditional mean shift |∑_{y ∈ A} (E[X y] - 1)| ≤ (δ / 2) * |A|.
    have hmean_shift :
        |∑ z : A.1, (P_red.expect (X z) - 1)| ≤ (δ / 2) * (A.1.card : ℝ) := by
      have hrew : ∑ z : A.1, (P_red.expect (X z) - 1) =
          ∑ y ∈ A.1, ((1 - q y) * (X₀ y / p y) + q y - 1) := by
        simp_rw [hX_exp]
        exact Finset.sum_coe_sort A.1 (fun y => (1 - q y) * (X₀ y / p y) + q y - 1)
      rw [hrew]
      by_cases hmark : A.1 ∈ markedRows rows p δ ω₀
      · -- Marked row: every y ∈ A has markedDist = 0, so q y = 1, hence shift = 0!
        have hzero : ∑ y ∈ A.1, ((1 - q y) * (X₀ y / p y) + q y - 1) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
          have hy0 : y ∈ rowExpand rows 0 ((markedRows rows p δ ω₀).biUnion id) :=
            Finset.mem_biUnion.mpr ⟨A.1, hmark, hy⟩
          have hd0 : markedDist rows p δ M ω₀ y = 0 := by
            have hex : ∃ k < M, y ∈ rowExpand rows k ((markedRows rows p δ ω₀).biUnion id) :=
              ⟨0, hMpos, hy0⟩
            simp only [markedDist, hex, ↓reduceDIte]
            exact Nat.eq_zero_of_le_zero (Nat.find_min' hex ⟨hMpos, hy0⟩)
          have hq1 : q y = 1 := by
            dsimp only [q]
            rw [hd0, Nat.cast_zero]
            exact hcm.2.2.1
          rw [hq1]
          ring
        rw [hzero, abs_zero]
        positivity
      · -- Unmarked row: apply coupled_redraw_mean_shift!
        have hold : |∑ y ∈ A.1, (X₀ y / p y - 1)| ≤ (δ / 4) * (A.1.card : ℝ) := by
          have hnot : ¬ ((δ / 4) * (A.1.card : ℝ) < |∑ y ∈ A.1, (X₀ y / p y - 1)|) := by
            intro hlt
            exact hmark (Finset.mem_filter.mpr ⟨A.2, hlt⟩)
          exact le_of_not_gt hnot
        rcases hA_ne with ⟨y₀, hy₀⟩
        have hq_diff : ∀ y ∈ A.1, |q y - q y₀| ≤ δ / 20 := by
          intro y hy
          have hdist_diff :
              |(markedDist rows p δ M ω₀ y : ℝ) - (markedDist rows p δ M ω₀ y₀ : ℝ)| ≤ 2 := by
            have hstep : ∀ a ∈ A.1, ∀ b ∈ A.1,
                markedDist rows p δ M ω₀ a ≤ markedDist rows p δ M ω₀ b + 1 := by
              intro a ha b hb
              by_cases hex : ∃ k < M, b ∈ rowExpand rows k ((markedRows rows p δ ω₀).biUnion id)
              · simp only [markedDist, hex, ↓reduceDIte]
                set kb := Nat.find hex
                have hkb_spec := Nat.find_spec hex
                by_cases hkb1 : kb + 1 < M
                · have ha1 : a ∈ rowExpand rows (kb + 1) ((markedRows rows p δ ω₀).biUnion id) :=
                    mem_rowStep_of_mem_row rows A.2 ha hb hkb_spec.2
                  have hexa : ∃ k < M, a ∈ rowExpand rows k ((markedRows rows p δ ω₀).biUnion id) :=
                    ⟨kb + 1, hkb1, ha1⟩
                  simp only [hexa, ↓reduceDIte]
                  exact Nat.find_min' hexa ⟨hkb1, ha1⟩
                · by_cases hexa : ∃ k < M, a ∈ rowExpand rows k ((markedRows rows p δ ω₀).biUnion id)
                  · simp only [hexa, ↓reduceDIte]
                    exact Nat.le_of_lt (Nat.find_spec hexa).1 |>.trans (by omega)
                  · simp only [hexa, ↓reduceDIte]
                    omega
              · simp only [markedDist, hex, ↓reduceDIte]
                by_cases hexa : ∃ k < M, a ∈ rowExpand rows k ((markedRows rows p δ ω₀).biUnion id)
                · simp only [hexa, ↓reduceDIte]
                  exact Nat.le_of_lt (Nat.find_spec hexa).1 |>.trans (Nat.le_succ M)
                · simp only [hexa, ↓reduceDIte]
                  exact Nat.le_succ M
            have h1 : (markedDist rows p δ M ω₀ y : ℝ) ≤ (markedDist rows p δ M ω₀ y₀ : ℝ) + 1 := by
              exact_mod_cast hstep y hy y₀ hy₀
            have h2 : (markedDist rows p δ M ω₀ y₀ : ℝ) ≤ (markedDist rows p δ M ω₀ y : ℝ) + 1 := by
              exact_mod_cast hstep y₀ hy₀ y hy
            rw [abs_le]
            constructor <;> linarith
          exact hcm.2.2.2.1 _ _ hdist_diff
        have hv_nn : ∀ y ∈ A.1, 0 ≤ X₀ y / p y := by
          intro y _
          have hX0 : 0 ≤ X₀ y := by dsimp only [X₀]; split_ifs <;> norm_num
          exact div_nonneg hX0 (le_of_lt (lt_of_lt_of_le hp₀ (hp y).1))
        have hshift := hcm.2.2.2.2 A.1 ⟨y₀, hy₀⟩ (fun y => X₀ y / p y) q (q y₀)
          hv_nn (hq_bounds y₀) hq_diff hold
        exact hshift.1.trans (le_of_lt hshift.2)
    -- Apply Hoeffding to X on P_red.
    have hX_lo : ∀ z ω, (0 : ℝ) ≤ X z ω := by
      intro z ω
      dsimp only [X]
      split_ifs
      · exact div_nonneg (by norm_num) (le_of_lt (lt_of_lt_of_le hp₀ (hp z.1).1))
      · simp
    have hX_hi : ∀ z ω, X z ω ≤ p₀⁻¹ := by
      intro z ω
      dsimp only [X]
      split_ifs
      · rw [one_div]; exact inv_anti₀ hp₀ (hp z.1).1
      · simp [inv_nonneg.mpr (le_of_lt hp₀)]
    have hX_indep : P_red.MutuallyIndep X :=
      pi_subset_coord_mutuallyIndep Q_red A.1 (fun x b => (if b then (1 : ℝ) else 0) / p x)
    have hhoef := hoeffding_ineq_abs P_red X (fun _ => 0) (fun _ => p₀⁻¹)
      hX_lo hX_hi hX_indep (by positivity : 0 ≤ (δ / 2) * (A.1.card : ℝ))
    have hsub_ev : badEv A ⊆
        Finset.univ.filter (fun ω => (δ / 2) * (A.1.card : ℝ) ≤ |∑ z : A.1, (X z ω - P_red.expect (X z))|) := by
      intro ω hω
      have hbad : δ * (A.1.card : ℝ) < |∑ y ∈ A.1, ((if ω y then (1 : ℝ) else 0) / p y - 1)| :=
        (Finset.mem_filter.mp hω).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_⟩
      have hsplit :
          ∑ y ∈ A.1, ((if ω y then (1 : ℝ) else 0) / p y - 1) =
            (∑ z : A.1, (X z ω - P_red.expect (X z))) + ∑ z : A.1, (P_red.expect (X z) - 1) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∑ z : A.1, ((X z ω - P_red.expect (X z)) + (P_red.expect (X z) - 1)) =
            ∑ z : A.1, (X z ω - 1) :=
          Finset.sum_congr rfl fun z _ => by ring
        rw [h1]
        exact (Finset.sum_coe_sort A.1 (fun y => (if ω y then (1 : ℝ) else 0) / p y - 1)).symm
      rw [hsplit] at hbad
      have htri := abs_add_le (∑ z : A.1, (X z ω - P_red.expect (X z)))
        (∑ z : A.1, (P_red.expect (X z) - 1))
      linarith
    have hden : ∑ _z : A.1, (p₀⁻¹ - 0) ^ 2 = (A.1.card : ℝ) * p₀⁻¹ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hden] at hhoef
    have hexp_le :
        -2 * ((δ / 2) * (A.1.card : ℝ)) ^ 2 / ((A.1.card : ℝ) * p₀⁻¹ ^ 2) ≤
          - p₀ ^ 2 * δ ^ 2 * c_min / 2 := by
      have hsimp :
          -2 * ((δ / 2) * (A.1.card : ℝ)) ^ 2 / ((A.1.card : ℝ) * p₀⁻¹ ^ 2) =
            - p₀ ^ 2 * δ ^ 2 * (A.1.card : ℝ) / 2 := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hp₀]
      rw [hsimp]
      have hfac : 0 ≤ p₀ ^ 2 * δ ^ 2 := by positivity
      nlinarith
    calc P_red.prob (badEv A)
        ≤ P_red.prob _ := FinProbSpace.prob_mono _ hsub_ev
      _ ≤ 2 * Real.exp (-2 * ((δ / 2) * (A.1.card : ℝ)) ^ 2 / ((A.1.card : ℝ) * p₀⁻¹ ^ 2)) := hhoef
      _ ≤ 2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  -- Apply symmetric LLL!
  obtain ⟨ω₁, hω₁_avoid, hω₁_pos⟩ :=
    symmetric_lll_exists P_red badEv Γ (M_row * M_inc)
      (2 * Real.exp (- p₀ ^ 2 * δ ^ 2 * c_min / 2)) hΓ_card hprob hlll hind
  refine ⟨ω₁, ?_, ?_⟩
  · -- Outside eligibleSet, q y = 0, so p_eff y = X₀ y ∈ {0, 1}; positivity of w ω₁ forces ω₁ y = ω₀ y.
    intro y hy
    have hqy : q y = 0 := hq_zero_outside y hy
    have hpeff_y : p_eff y = X₀ y := by dsimp only [p_eff]; rw [hqy]; ring
    have hw_y : 0 < (Q_red y).w (ω₁ y) := by
      by_contra hle
      have h0 : (Q_red y).w (ω₁ y) = 0 := le_antisymm (le_of_not_gt hle) ((Q_red y).w_nonneg _)
      have hprod0 : P_red.w ω₁ = 0 := Finset.prod_eq_zero (Finset.mem_univ y) h0
      linarith
    dsimp only [Q_red, FinProbSpace.bernoulli] at hw_y
    rw [hpeff_y] at hw_y
    cases h0 : ω₀ y <;> cases h1 : ω₁ y <;> simp [X₀, h0, h1] at hw_y ⊢
  · intro A hA
    have hnot : ω₁ ∉ badEv ⟨A, hA⟩ := (mem_avoid.mp hω₁_avoid) ⟨A, hA⟩ (Finset.mem_univ _)
    have hle : |∑ y ∈ A, ((if ω₁ y then (1 : ℝ) else 0) / p y - 1)| ≤ δ * (A.card : ℝ) := by
      by_contra hgt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₁, lt_of_not_ge hgt⟩)
    have hrew :
        (∑ y ∈ A, (if ω₁ y then (1 : ℝ) else 0) / p y) - (A.card : ℝ) =
          ∑ y ∈ A, ((if ω₁ y then (1 : ℝ) else 0) / p y - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrew]
    exact hle

/-! ## Section 5: Greedy Conflict-Graph Coloring -/

/-- Greedy coloring of a finite index type `J` whose support conflict graph has maximum
degree `≤ Δ`: produces `cls : J → Fin (Δ + 1)` with pairwise disjoint supports in each class. -/
theorem exists_coloring_disjoint_supp {V J : Type} [Fintype J] [DecidableEq J] [DecidableEq V]
    (supp : J → Finset V) (Δ : ℕ)
    (hdeg : ∀ j : J, (Finset.univ.filter (fun k : J => k ≠ j ∧ ¬ Disjoint (supp j) (supp k))).card ≤ Δ) :
    ∃ cls : J → Fin (Δ + 1),
      ∀ j₁ j₂ : J, j₁ ≠ j₂ → cls j₁ = cls j₂ → Disjoint (supp j₁) (supp j₂) := by
  classical
  -- Prove by induction on S : Finset J that S admits a proper coloring.
  suffices h : ∀ S : Finset J, ∃ cls : J → Fin (Δ + 1),
      ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → cls j₁ = cls j₂ → Disjoint (supp j₁) (supp j₂) by
    obtain ⟨cls, hcls⟩ := h Finset.univ
    exact ⟨cls, fun j₁ j₂ hne heq => hcls j₁ (Finset.mem_univ j₁) j₂ (Finset.mem_univ j₂) hne heq⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, Nat.succ_pos Δ⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert j S hjS ih =>
    obtain ⟨cls, hcls⟩ := ih
    let nbrs : Finset J := S.filter (fun k => ¬ Disjoint (supp j) (supp k))
    have hnbrs_le : nbrs.card ≤ Δ := by
      have hsub : nbrs ⊆ Finset.univ.filter (fun k => k ≠ j ∧ ¬ Disjoint (supp j) (supp k)) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkS, hnd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun heq => hjS (heq ▸ hkS), hnd⟩
      exact (Finset.card_le_card hsub).trans (hdeg j)
    let used : Finset (Fin (Δ + 1)) := nbrs.image cls
    have hused_lt : used.card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_image_le.trans hnbrs_le).trans_lt (Nat.lt_succ_self Δ)
    have hfree : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
      omega
    rcases hfree with ⟨c, hc⟩
    have hc_not : c ∉ used := (Finset.mem_sdiff.mp hc).2
    refine ⟨Function.update cls j c, ?_⟩
    intro j₁ hj₁ j₂ hj₂ hne heq
    rcases Finset.mem_insert.mp hj₁ with rfl | hj₁S <;>
    rcases Finset.mem_insert.mp hj₂ with rfl | hj₂S
    · exact False.elim (hne rfl)
    · simp only [Function.update_self, Function.update_of_ne hne.symm] at heq
      by_contra hnd
      apply hc_not
      exact Finset.mem_image.mpr ⟨j₂, Finset.mem_filter.mpr ⟨hj₂S, hnd⟩, heq.symm⟩
    · simp only [Function.update_self, Function.update_of_ne hne] at heq
      by_contra hnd
      apply hc_not
      exact Finset.mem_image.mpr ⟨j₁, Finset.mem_filter.mpr ⟨hj₁S, fun hd => hnd hd.symm⟩, heq⟩
    · have h1 : j₁ ≠ j := fun h => hjS (h ▸ hj₁S)
      have h2 : j₂ ≠ j := fun h => hjS (h ▸ hj₂S)
      simp only [Function.update_of_ne h1, Function.update_of_ne h2] at heq
      exact hcls j₁ hj₁S j₂ hj₂S hne heq

end Conjectures.Erdos.P585.Lemma41
