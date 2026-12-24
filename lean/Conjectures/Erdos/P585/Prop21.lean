import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.SpectralFoundations
import Conjectures.Erdos.P585.Sec4Sampling
import Conjectures.Erdos.P585.Sec45Blocks
import Conjectures.Erdos.P585.CyclesSwitches

/-!
# Proof of Proposition 2.1 assuming Theorem 1.2 (Section 5, p. 9 of Wang-Yu)

Formalizes `prop21_of_lemmas`, proving `Spec.Prop_Prop21` from:
- `Spec.Prop_Lemma41` (vertex sampling),
- `Spec.Prop_Lemma53` (balancing to obtain Condition (B)),
- `Spec.Prop_Lemma54` (signing any edge subset),
- `Spec.Prop_Theorem12` (Hamiltonicity criterion for high-girth balanced expanders).

Blueprint (page 9 of `2612.05410v1.pdf`, specialized to `k = 2`, `a = 2`, `Dstar = 64 * d_target`):
1. Density-regularized maximizer `J` (`Sec45Blocks.maximizer_conductance_log_penalty`) +
   degree-weighted Cheeger inequality (`SpectralFoundations.cheeger_inequality`) =>
   `ConditionP J 288 T` and degrees in `[Dstar / 3, Dstar]`.
2. Vertex sampling (`h41`) + dyadic rounding (`h54`) + balancing (`h53`) to fix a common
   vertex set `W` with `(P)` and `(B)` at reference degree `D_0 = 4 * d_target`.
3. Two bisections (`h54` twice) halving block sizes `3 -> 2 -> 1`, yielding two edge-disjoint
   spanning subgraphs `H_a, H_b` on `W` with singleton blocks (hence high girth), `(P)`, and `(B)`
   at degree `d_target` with error `d_target^(-1/40)`.
4. Applying `h12` to both `H_a` and `H_b` yields two edge-disjoint Hamiltonian cycles on `W`,
   which embed into `G` as `HasTwoEdgeDisjointCycles G`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Elementary Analytic Threshold Lemmas -/

/-- For any `C : ℝ` and `α > 0`, eventually `C * Real.log x ≤ x ^ α`. -/
private lemma prop21_exists_log_le_rpow (C α : ℝ) (hα : 0 < α) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * Real.log x ≤ x ^ α := by
  let M : ℝ := max 1 (2 * max C 0 / α)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 2 (M ^ (2 / α)), le_max_left _ _, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hα2 : 0 < α / 2 := by linarith
  have hlog_pow : Real.log (x ^ (α / 2)) ≤ x ^ (α / 2) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (α / 2))]
  rw [Real.log_rpow hxpos] at hlog_pow
  have hlog_le : Real.log x ≤ (2 / α) * x ^ (α / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_pow (show (0 : ℝ) ≤ 2 / α by positivity)
    have hsimp : (2 / α) * (α / 2 * Real.log x) = Real.log x := by field_simp [hα.ne']
    linarith
  have hM_le_pow : M ≤ x ^ (α / 2) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hMpos.le _)
      (le_trans (le_max_right _ _) hx) hα2.le
    rw [← Real.rpow_mul hMpos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
      Real.rpow_one] at h1
    exact h1
  have hpow_nn : 0 ≤ x ^ (α / 2) := Real.rpow_nonneg hxpos.le _
  have hsq : x ^ (α / 2) * x ^ (α / 2) = x ^ α := by rw [← Real.rpow_add hxpos]; ring_nf
  calc C * Real.log x
      ≤ max C 0 * Real.log x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by linarith))
    _ ≤ max C 0 * ((2 / α) * x ^ (α / 2)) := mul_le_mul_of_nonneg_left hlog_le (le_max_right _ _)
    _ = (2 * max C 0 / α) * x ^ (α / 2) := by ring
    _ ≤ M * x ^ (α / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn
    _ ≤ x ^ (α / 2) * x ^ (α / 2) := mul_le_mul_of_nonneg_right hM_le_pow hpow_nn
    _ = x ^ α := hsq

/-- For any `C : ℝ` and `α > 0`, eventually `C ≤ x ^ α`. -/
private lemma prop21_exists_const_le_rpow (C α : ℝ) (hα : 0 < α) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C ≤ x ^ α := by
  let M : ℝ := max 1 C
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 2 (M ^ (1 / α)), le_max_left _ _, fun x hx => ?_⟩
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hMpos.le _)
    (le_trans (le_max_right _ _) hx) hα.le
  rw [← Real.rpow_mul hMpos.le, show (1 / α) * α = 1 by field_simp [hα.ne'], Real.rpow_one] at h1
  exact le_trans (le_max_right 1 C) h1

/-! ## Section 2: Graph, Induced Subgraph, and Block-Partition Helpers -/

private lemma prop21_satisfiesCycleCond_mono {V : Type*} {G : SimpleGraph V} {L R : Set V}
    {r g₁ g₂ : ℕ} {bp : BlockPartition G L R r}
    (hle : g₁ ≤ g₂) (h : bp.SatisfiesCycleCond g₂) :
    bp.SatisfiesCycleCond g₁ :=
  fun u p hp hlen => h u p hp (le_trans hlen hle)

private lemma prop21_satisfiesCycleCond_induce {V : Type*} {G : SimpleGraph V} {L R : Set V}
    {r g₀ : ℕ} {bp : BlockPartition G L R r} (S : Set V)
    (h : bp.SatisfiesCycleCond g₀) :
    (bp.induce S).SatisfiesCycleCond g₀ := by
  intro u p hp hlen y hy x₁ x₂ hx₁ hx₂
  let f : G.induce S →g G := (SimpleGraph.Embedding.induce S).toHom
  have hpc : (p.map f).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).2 hp
  have hplen : (p.map f).length ≤ g₀ := by simpa [SimpleGraph.Walk.length_map] using hlen
  have he1 : s(y.1, x₁.1) ∈ (p.map f).edges := by
    rw [SimpleGraph.Walk.edges_map, List.mem_map]; exact ⟨s(y, x₁), hx₁, rfl⟩
  have he2 : s(y.1, x₂.1) ∈ (p.map f).edges := by
    rw [SimpleGraph.Walk.edges_map, List.mem_map]; exact ⟨s(y, x₂), hx₂, rfl⟩
  exact h u.1 (p.map f) hpc hplen y.1 hy x₁.1 x₂.1 he1 he2

private lemma prop21_induceFinset_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : S) :
    (Spec.induceFinset G S).degree x = (G.neighborFinset x.1 ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (y : S) _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset x.1 y.1).2 hy, y.2⟩
  · intro y hy
    rcases Finset.mem_inter.1 hy with ⟨hny, hyS⟩
    exact ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 ((G.mem_neighborFinset _ _).1 hny), rfl⟩

private lemma prop21_induceFinset_degree_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : S) :
    (Spec.induceFinset G S).degree x ≤ G.degree x.1 := by
  rw [prop21_induceFinset_degree, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

private lemma prop21_sum_induceFinset_neighbor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : S) (φ : V → ℝ) :
    (∑ y ∈ (Spec.induceFinset G S).neighborFinset x, φ y.1) =
      ∑ y ∈ G.neighborFinset x.1 ∩ S, φ y := by
  refine Finset.sum_bij (fun (y : S) _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset x.1 y.1).2 hy, y.2⟩
  · intro y hy
    rcases Finset.mem_inter.1 hy with ⟨hny, hyS⟩
    exact ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 ((G.mem_neighborFinset _ _).1 hny), rfl⟩

private lemma prop21_sum_neighbor_swap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → V → ℝ) :
    (∑ x : V, ∑ y ∈ G.neighborFinset x, φ x y) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, φ y x := by
  have hrew : ∀ ψ : V → V → ℝ,
      (∑ x : V, ∑ y ∈ G.neighborFinset x, ψ x y) =
        ∑ x : V, ∑ y : V, if G.Adj x y then ψ x y else 0 := fun ψ =>
    Finset.sum_congr rfl fun x _ => by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext y; simp) fun _ _ => rfl
  rw [hrew, hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : G.Adj y x
  · simp [hxy, hxy.symm]
  · have hyx : ¬ G.Adj x y := fun h => hxy h.symm
    simp [hxy, hyx]

private lemma prop21_dirichletEnergy_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) (S : Finset V) :
    dirichletEnergy G (fun x => if x ∈ S then (1 : ℝ) else 0) =
      (cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ) := by
  let f : V → ℝ := fun x => if x ∈ S then 1 else 0
  have h1 :
      (∑ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2) =
        (∑ x : V, ∑ y ∈ G.neighborFinset x, if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) +
        (∑ x : V, ∑ y ∈ G.neighborFinset x, if x ∉ S ∧ y ∈ S then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [f, hx, hy]
  have h2 :
      (∑ x : V, ∑ y ∈ G.neighborFinset x, if x ∉ S ∧ y ∈ S then (1 : ℝ) else 0) =
        ∑ x : V, ∑ y ∈ G.neighborFinset x, if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0 := by
    rw [prop21_sum_neighbor_swap G (fun x y => if x ∉ S ∧ y ∈ S then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp [and_comm]
  have h3 :
      (∑ x : V, ∑ y ∈ G.neighborFinset x, if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) =
        ∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ) := by
    have ha : ∀ x : V,
        (∑ y ∈ G.neighborFinset x, if x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) =
          if x ∈ S then ((G.neighborFinset x \ S).card : ℝ) else 0 := fun x => by
      by_cases hx : x ∈ S
      · simp only [hx, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp
      · simp [hx]
    simp_rw [ha, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h4 :
      (∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ)) =
        (cutLeftCount G L S : ℝ) + (cutRightCount G R S : ℝ) := by
    unfold cutLeftCount cutRightCount
    rw [Nat.cast_sum, Nat.cast_sum]
    have hnotL : S.filter (fun u => u ∉ L) = S.filter (· ∈ R) := by
      ext u; simp [hbip.mem_right_iff_not_mem_left]
    rw [← hnotL]
    exact (Finset.sum_filter_add_sum_filter_not S (· ∈ L) _).symm
  unfold dirichletEnergy localDirichlet
  change (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 = _
  rw [h1, h2, h3, h4]
  ring

private lemma prop21_bipartite_signed_sum_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) (φ : V → V → ℝ) (hφ : ∀ u v, φ u v = φ v u)
    (S : Finset V) :
    (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, φ x y) =
      (∑ x ∈ S.filter (· ∈ L), ∑ y ∈ G.neighborFinset x \ S, φ x y) -
      (∑ x ∈ S.filter (· ∈ R), ∑ y ∈ G.neighborFinset x \ S, φ x y) := by
  have hsplit : ∀ x ∈ S,
      (∑ y ∈ G.neighborFinset x, φ x y) =
        (∑ y ∈ G.neighborFinset x ∩ S, φ x y) + (∑ y ∈ G.neighborFinset x \ S, φ x y) := by
    intro x _
    have hdisj : Disjoint (G.neighborFinset x ∩ S) (G.neighborFinset x \ S) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.1 hy2).2 (Finset.mem_inter.1 hy1).2
    have hunion : G.neighborFinset x ∩ S ∪ G.neighborFinset x \ S = G.neighborFinset x := by
      ext y; by_cases hy : y ∈ S <;> simp
    rw [← Finset.sum_union hdisj, hunion]
  have hdecomp :
      (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x, φ x y) =
        (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x ∩ S, φ x y) +
        (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x \ S, φ x y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [hsplit x hx, mul_add]
  have hcancel : (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x ∩ S, φ x y) = 0 := by
    have hrew :
        (∑ x ∈ S, partSign L x * ∑ y ∈ G.neighborFinset x ∩ S, φ x y) =
          ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then partSign L x * φ x y else 0 :=
      Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext y; simp [and_comm]) fun _ _ => rfl
    rw [hrew]
    have hneg :
        (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then partSign L x * φ x y else 0) =
          -(∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then partSign L x * φ x y else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : G.Adj x y
      · have hsign : partSign L y = -partSign L x := by
          rcases hbip.edges_between hxy with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
          · simp [partSign, hxL, hbip.not_mem_left_of_mem_right hyR]
          · simp [partSign, hyL, hbip.not_mem_left_of_mem_right hxR]
        simp [hxy, hxy.symm, hsign, hφ y x]
      · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
        simp [hxy, hyx]
    linarith
  rw [hdecomp, hcancel, zero_add]
  have hnotL : S.filter (fun u => u ∉ L) = S.filter (· ∈ R) := by
    ext u; simp [hbip.mem_right_iff_not_mem_left]
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ L), hnotL]
  have hL :
      (∑ x ∈ S.filter (· ∈ L), partSign L x * ∑ y ∈ G.neighborFinset x \ S, φ x y) =
        ∑ x ∈ S.filter (· ∈ L), ∑ y ∈ G.neighborFinset x \ S, φ x y :=
    Finset.sum_congr rfl fun x hx => by simp [partSign, (Finset.mem_filter.1 hx).2]
  have hR :
      (∑ x ∈ S.filter (· ∈ R), partSign L x * ∑ y ∈ G.neighborFinset x \ S, φ x y) =
        -(∑ x ∈ S.filter (· ∈ R), ∑ y ∈ G.neighborFinset x \ S, φ x y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by
      simp [partSign, hbip.not_mem_left_of_mem_right (Finset.mem_filter.1 hx).2]
  rw [hL, hR, sub_eq_add_neg]

/-! ## Section 3: Density-Regularized Maximizer + Cheeger Inequality -/

/-- Step 1 (p. 9 of `2612.05410v1.pdf`): Choosing a nonempty `U ⊆ V` maximizing
`e(G[U]) / (|U| (1 + ln|U| / (2T)))` yields `J = G[U]` with degrees in `[Dstar / 3, Dstar]`
and `ConditionP J 288 T` via `Sec45Blocks.maximizer_conductance_log_penalty` and
`SpectralFoundations.cheeger_inequality`. -/
private lemma prop21_density_maximizer_cheeger
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Dstar : ℕ) (hDstar : 64 ≤ Dstar)
    (T : ℝ) (hT : 2 ≤ T)
    (hV : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hreg : G.IsRegularOfDegree Dstar) :
    ∃ U : Finset V, U.Nonempty ∧
      (∀ x : U, (Dstar : ℝ) / 3 ≤ ((Spec.induceFinset G U).degree x : ℝ) ∧
        ((Spec.induceFinset G U).degree x : ℝ) ≤ (Dstar : ℝ)) ∧
      ConditionP (Spec.induceFinset G U) 288 T := by
  have hTpos : 0 < T := by linarith
  have hDpos : (0 : ℝ) < (Dstar : ℝ) := by exact_mod_cast (by omega : 0 < Dstar)
  let obj : Finset V → ℝ := fun K =>
    ((inducedEdges G K).card : ℝ) / ((K.card : ℝ) * (1 + Real.log (K.card : ℝ) / (2 * T)))
  obtain ⟨U, hUne, hUmax⟩ := exists_nonempty_maximizer obj
  have havg : (Dstar : ℝ) * (Fintype.card V : ℝ) ≤
      2 * ((inducedEdges G Finset.univ).card : ℝ) := by
    have hvol := inducedVol_self_eq_two_mul_edges G Finset.univ
    have hvol_eq : inducedVol G Finset.univ Finset.univ = Fintype.card V * Dstar := by
      unfold inducedVol inducedDeg
      have hpt : ∀ v : V, (G.neighborFinset v ∩ Finset.univ).card = Dstar := fun v => by
        rw [Finset.inter_univ, G.card_neighborFinset_eq_degree, hreg.degree_eq v]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcast : ((Fintype.card V * Dstar : ℕ) : ℝ) =
        2 * ((inducedEdges G Finset.univ).card : ℝ) := by
      exact_mod_cast (hvol_eq.symm.trans hvol)
    push_cast at hcast
    linarith
  have hmaxdeg : ∀ v : V, (G.degree v : ℝ) ≤ (Dstar : ℝ) := fun v => by
    rw [hreg.degree_eq v]
  obtain ⟨_, hmindeg, hcond_raw⟩ :=
    maximizer_conductance_log_penalty G hTpos hDpos Finset.univ_nonempty hV havg hmaxdeg hUne hUmax
  let J : SimpleGraph U := Spec.induceFinset G U
  have hdeg : ∀ x : U, (Dstar : ℝ) / 3 ≤ (J.degree x : ℝ) ∧ (J.degree x : ℝ) ≤ (Dstar : ℝ) := by
    intro x
    constructor
    · rw [prop21_induceFinset_degree]
      exact hmindeg x.1 x.2
    · have hle := prop21_induceFinset_degree_le G U x
      rw [hreg.degree_eq x.1] at hle
      exact_mod_cast hle
  let w : U → U → ℝ := fun u v => if J.Adj u v then 1 else 0
  have hw_symm : ∀ u v : U, w u v = w v u := fun u v => by
    by_cases h : J.Adj u v
    · simp [w, h, h.symm]
    · have h' : ¬ J.Adj v u := fun hv => h hv.symm
      simp [w, h, h']
  have hw_nonneg : ∀ u v : U, 0 ≤ w u v := fun u v => by dsimp only [w]; split_ifs <;> norm_num
  have hw_deg : ∀ u : U, weightedDeg w u = (J.degree u : ℝ) := fun u => by
    unfold weightedDeg
    dsimp only [w]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 2; ext v; simp
  have hcond : ∀ S : Finset U, 0 < weightedVol w S →
      2 * weightedVol w S ≤ weightedVol w Finset.univ →
      (1 / (12 * T)) * weightedVol w S ≤ weightedCut w S := by
    intro S hvol_pos hvol_half
    let A : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hAU : A ⊆ U := fun v hv => by rcases Finset.mem_map.1 hv with ⟨u, _, rfl⟩; exact u.2
    have hvolS_eq : weightedVol w S = (inducedVol G U A : ℝ) := by
      unfold weightedVol inducedVol
      rw [Finset.sum_map, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by
        rw [hw_deg u, prop21_induceFinset_degree]; rfl
    have hvolU_eq : weightedVol w Finset.univ = (inducedVol G U U : ℝ) := by
      unfold weightedVol inducedVol
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun (u : U) _ => u.1) (fun u _ => u.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => by rw [hw_deg u, prop21_induceFinset_degree]; rfl)
    have hvol_nat : 2 * inducedVol G U A ≤ inducedVol G U U := by
      have hcast : ((2 * inducedVol G U A : ℕ) : ℝ) ≤ (inducedVol G U U : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    have hAne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, inducedVol] at hvolS_eq
      linarith
    have hUAne : (U \ A).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hsum := inducedVol_add_sdiff G hAU
      have h0 : inducedVol G U (U \ A) = 0 := by simp [h, inducedVol]
      have hpos_nat : 0 < inducedVol G U A := by
        have : (0 : ℝ) < (inducedVol G U A : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hcut_eq : weightedCut w S = ((cutEdges G A (U \ A)).card : ℝ) := by
      have h1 : weightedCut w S = (((S ×ˢ Sᶜ).filter (fun p => J.Adj p.1 p.2)).card : ℝ) := by
        unfold weightedCut
        dsimp only [w]
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      congr 1
      refine Finset.card_bij (fun p _ => s(p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpS, hadj⟩
        rcases Finset.mem_product.1 hpS with ⟨hp1, hp2⟩
        refine Finset.mem_filter.2 ⟨G.mem_edgeFinset.2 hadj,
          ⟨p.1.1, Finset.mem_map.2 ⟨p.1, hp1, rfl⟩, by simp⟩,
          ⟨p.2.1, Finset.mem_sdiff.2 ⟨p.2.2, ?_⟩, by simp⟩⟩
        intro hmem
        rcases Finset.mem_map.1 hmem with ⟨u, huS, hueq⟩
        exact (Finset.mem_compl.1 hp2) (Subtype.ext hueq ▸ huS)
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1m := Finset.mem_product.1 (Finset.mem_filter.1 hp₁).1
        have h2m := Finset.mem_product.1 (Finset.mem_filter.1 hp₂).1
        rcases Sym2.eq_iff.1 hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
        · exact False.elim ((Finset.mem_compl.1 h2m.2) (Subtype.ext ha.symm ▸ h1m.1))
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rcases Finset.mem_filter.1 he with ⟨hadj, ⟨x, hxA, hxe⟩, ⟨y, hyUA, hye⟩⟩
          rcases Finset.mem_map.1 hxA with ⟨u, huS, rfl⟩
          rcases Finset.mem_sdiff.1 hyUA with ⟨hyU, hyNA⟩
          let v : U := ⟨y, hyU⟩
          have hvSc : v ∈ Sᶜ := Finset.mem_compl.2 fun hvS =>
            hyNA (Finset.mem_map.2 ⟨v, hvS, rfl⟩)
          have hadj' : G.Adj a b := G.mem_edgeFinset.1 hadj
          simp only [Sym2.mem_iff] at hxe hye
          rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
          · exact False.elim (hyNA (Finset.mem_map.2 ⟨u, huS, rfl⟩))
          · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨huS, hvSc⟩, hadj'⟩, rfl⟩
          · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨huS, hvSc⟩, hadj'.symm⟩,
              Sym2.eq_swap⟩
          · exact False.elim (hyNA (Finset.mem_map.2 ⟨u, huS, rfl⟩))
    have hcond_A := hcond_raw A hAU hAne hUAne hvol_nat
    rw [← hcut_eq, ← hvolS_eq, le_div_iff₀ hvol_pos] at hcond_A
    have hlog_cmp : (1 / (12 * T)) ≤ Real.log 2 / (6 * T) := by
      have hhalf := half_lt_log_two
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right hlog_cmp hvol_pos.le) hcond_A
  refine ⟨U, hUne, hdeg, ?_⟩
  intro f
  refine ⟨degMean J f, ?_⟩
  let g : U → ℝ := fun x => f x - degMean J f
  have hDtot_pos : (0 : ℝ) < ∑ x : U, (J.degree x : ℝ) := by
    have : Nonempty U := hUne.to_subtype
    obtain ⟨u₀⟩ := this
    exact lt_of_lt_of_le (by linarith [(hdeg u₀).1])
      (Finset.single_le_sum (fun x _ => Nat.cast_nonneg (J.degree x)) (Finset.mem_univ u₀))
  have hg_mean : ∑ u : U, weightedDeg w u * g u = 0 := by
    simp_rw [hw_deg]
    dsimp only [g, degMean]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp [hDtot_pos.ne']
    ring
  have hcheeg := cheeger_inequality w (show (0 : ℝ) ≤ 1 / (12 * T) by positivity)
    hw_symm hw_nonneg hcond g hg_mean
  have hlhs_eq : ∑ u : U, weightedDeg w u * (g u) ^ 2 = degNormSq J g := by
    rw [degNormSq_eq_sum_sq]
    exact Finset.sum_congr rfl fun u _ => by rw [hw_deg u]
  have hrhs_eq : (1 / 2 : ℝ) * ∑ u : U, ∑ v : U, w u v * (g u - g v) ^ 2 = dirichletEnergy J f := by
    unfold dirichletEnergy localDirichlet
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hite : ∀ v : U, w u v * (g u - g v) ^ 2 =
        if J.Adj u v then (f u - f v) ^ 2 else 0 := fun v => by
      dsimp only [w, g]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun v _ => hite v, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl
  rw [hlhs_eq, hrhs_eq, show ((1 / (12 * T)) ^ 2 / 2) = 1 / (288 * T ^ 2) by ring] at hcheeg
  have hmul := mul_le_mul_of_nonneg_left hcheeg (show (0 : ℝ) ≤ 288 * T ^ 2 by positivity)
  have hcancel : (288 * T ^ 2) * ((1 / (288 * T ^ 2)) * degNormSq J g) = degNormSq J g := by
    have hne : (288 * T ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-! ## Section 4: Dyadic Rounding of Edge Weights via Lemma 5.4 -/

private lemma prop21_dyadic_round_ind
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (β ε : ℝ) (_hβ : 0 ≤ β) (_hε : 0 ≤ ε)
    (hsign : ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F ≤ H →
      ∃ σ : V → V → ℝ,
        (∀ u v, σ u v = σ v u) ∧
        (∀ u v, F.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
        (∀ u v, ¬ F.Adj u v → σ u v = 0) ∧
        (∀ x, |∑ y ∈ H.neighborFinset x, σ x y| ≤ β * (H.degree x : ℝ)) ∧
        (∀ f : V → ℝ,
          |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
            ε * dirichletEnergy H f)) :
    ∀ (j : ℕ) (k : V → V → ℕ),
      (∀ u v, k u v = k v u) →
      (∀ u v, k u v ≤ 2 ^ j) →
      (∀ u v, ¬ H.Adj u v → k u v = 0) →
      ∃ k0 : V → V → ℕ,
        (∀ u v, k0 u v = k0 v u) ∧
        (∀ u v, k0 u v ≤ 1) ∧
        (∀ u v, ¬ H.Adj u v → k0 u v = 0) ∧
        (∀ x : V,
          |∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k x y : ℝ) / (2 : ℝ) ^ j)| ≤
            (1 - (1 / 2 : ℝ) ^ j) * β * (H.degree x : ℝ)) ∧
        (∀ f : V → ℝ,
          |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
              ((k0 x y : ℝ) - (k x y : ℝ) / (2 : ℝ) ^ j) * (f x - f y) ^ 2| ≤
            (1 - (1 / 2 : ℝ) ^ j) * ε * dirichletEnergy H f) := by
  intro j
  induction j with
  | zero =>
    intro k hsymm hle hzero
    exact ⟨k, hsymm, by simpa using hle, hzero, fun _ => by simp, fun _ => by simp⟩
  | succ j ih =>
    intro k hsymm hle hzero
    classical
    let F : SimpleGraph V :=
      { Adj := fun u v => H.Adj u v ∧ k u v % 2 = 1
        symm := ⟨fun u v ⟨huv, hodd⟩ => ⟨huv.symm, by rwa [hsymm v u]⟩⟩
        loopless := ⟨fun u ⟨huu, _⟩ => H.loopless.irrefl u huu⟩ }
    obtain ⟨σ, hσ_symm, hσ_val, hσ_zero, hσ_deg, hσ_eng⟩ := hsign F (fun _ _ h => h.1)
    let k' : V → V → ℕ := fun u v =>
      if σ u v = 1 then (k u v + 1) / 2
      else if σ u v = -1 then (k u v - 1) / 2
      else k u v / 2
    have hk'_symm : ∀ u v, k' u v = k' v u := fun u v => by
      dsimp only [k']; rw [hσ_symm u v, hsymm u v]
    have hk'_le : ∀ u v, k' u v ≤ 2 ^ j := fun u v => by
      have hkuv : k u v ≤ 2 ^ (j + 1) := hle u v
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      dsimp only [k']
      by_cases hFuv : F.Adj u v
      · have hodd : k u v % 2 = 1 := hFuv.2
        rcases hσ_val u v hFuv with h1 | hm1
        · simp only [h1, ↓reduceIte]; omega
        · simp only [hm1, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; omega
      · simp only [hσ_zero u v hFuv, show (0 : ℝ) ≠ 1 by norm_num,
          show (0 : ℝ) ≠ -1 by norm_num, ↓reduceIte]
        omega
    have hk'_zero : ∀ u v, ¬ H.Adj u v → k' u v = 0 := fun u v hn => by
      have h0 := hσ_zero u v (fun h => hn h.1)
      simp [k', h0, hzero u v hn]
    have hk'_diff : ∀ u v,
        (k' u v : ℝ) / (2 : ℝ) ^ j - (k u v : ℝ) / (2 : ℝ) ^ (j + 1) =
          (1 / 2 : ℝ) ^ (j + 1) * σ u v := fun u v => by
      have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have hstep : 2 * (k' u v : ℝ) - (k u v : ℝ) = σ u v := by
        dsimp only [k']
        by_cases hFuv : F.Adj u v
        · have hodd : k u v % 2 = 1 := hFuv.2
          rcases hσ_val u v hFuv with h1 | hm1
          · simp only [h1, ↓reduceIte]
            have hcast : 2 * (((k u v + 1) / 2 : ℕ) : ℝ) = (k u v : ℝ) + 1 := by
              exact_mod_cast (by omega : 2 * ((k u v + 1) / 2) = k u v + 1)
            linarith
          · simp only [hm1, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
            have hcast : 2 * (((k u v - 1) / 2 : ℕ) : ℝ) + 1 = (k u v : ℝ) := by
              exact_mod_cast (by omega : 2 * ((k u v - 1) / 2) + 1 = k u v)
            linarith
        · simp only [hσ_zero u v hFuv, show (0 : ℝ) ≠ 1 by norm_num,
            show (0 : ℝ) ≠ -1 by norm_num, ↓reduceIte]
          have heven : k u v % 2 = 0 := by
            by_cases hH : H.Adj u v
            · have : ¬ k u v % 2 = 1 := fun ho => hFuv ⟨hH, ho⟩
              omega
            · simp [hzero u v hH]
          have hcast : 2 * ((k u v / 2 : ℕ) : ℝ) = (k u v : ℝ) := by
            exact_mod_cast (by omega : 2 * (k u v / 2) = k u v)
          linarith
      rw [← hstep, pow_succ, one_div, inv_pow, pow_succ]
      field_simp [h2j_ne]
    obtain ⟨k0, hk0_symm, hk0_le, hk0_zero, hk0_deg, hk0_eng⟩ := ih k' hk'_symm hk'_le hk'_zero
    refine ⟨k0, hk0_symm, hk0_le, hk0_zero, ?_, ?_⟩
    · intro x
      have hdecomp :
          (∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k x y : ℝ) / (2 : ℝ) ^ (j + 1))) =
            (∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k' x y : ℝ) / (2 : ℝ) ^ j)) +
            (1 / 2 : ℝ) ^ (j + 1) * (∑ y ∈ H.neighborFinset x, σ x y) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by linarith [hk'_diff x y]
      rw [hdecomp]
      have h1 := abs_add_le
        (∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k' x y : ℝ) / (2 : ℝ) ^ j))
        ((1 / 2 : ℝ) ^ (j + 1) * (∑ y ∈ H.neighborFinset x, σ x y))
      have habs2 : |(1 / 2 : ℝ) ^ (j + 1) * (∑ y ∈ H.neighborFinset x, σ x y)| =
          (1 / 2 : ℝ) ^ (j + 1) * |∑ y ∈ H.neighborFinset x, σ x y| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have h2 := hk0_deg x
      have h3 := mul_le_mul_of_nonneg_left (hσ_deg x) (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) by positivity)
      have hcomb :
          (1 - (1 / 2 : ℝ) ^ j) * β * (H.degree x : ℝ) +
          (1 / 2 : ℝ) ^ (j + 1) * (β * (H.degree x : ℝ)) =
            (1 - (1 / 2 : ℝ) ^ (j + 1)) * β * (H.degree x : ℝ) := by
        rw [pow_succ]; ring
      linarith
    · intro f
      have hdecomp :
          (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
              ((k0 x y : ℝ) - (k x y : ℝ) / (2 : ℝ) ^ (j + 1)) * (f x - f y) ^ 2 =
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
              ((k0 x y : ℝ) - (k' x y : ℝ) / (2 : ℝ) ^ j) * (f x - f y) ^ 2) +
          (1 / 2 : ℝ) ^ (j + 1) *
            ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2) := by
        have hstep : ∀ x y : V,
            ((k0 x y : ℝ) - (k x y : ℝ) / (2 : ℝ) ^ (j + 1)) * (f x - f y) ^ 2 =
              ((k0 x y : ℝ) - (k' x y : ℝ) / (2 : ℝ) ^ j) * (f x - f y) ^ 2 +
              (1 / 2 : ℝ) ^ (j + 1) * (σ x y * (f x - f y) ^ 2) := fun x y => by
          have hd := hk'_diff x y
          have heq : (k0 x y : ℝ) - (k x y : ℝ) / (2 : ℝ) ^ (j + 1) =
              ((k0 x y : ℝ) - (k' x y : ℝ) / (2 : ℝ) ^ j) + (1 / 2 : ℝ) ^ (j + 1) * σ x y := by
            linarith
          rw [heq]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hdecomp]
      have h1 := abs_add_le
        ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
          ((k0 x y : ℝ) - (k' x y : ℝ) / (2 : ℝ) ^ j) * (f x - f y) ^ 2)
        ((1 / 2 : ℝ) ^ (j + 1) *
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2))
      have habs2 :
          |(1 / 2 : ℝ) ^ (j + 1) *
            ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2)| =
          (1 / 2 : ℝ) ^ (j + 1) *
            |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have h2 := hk0_eng f
      have h3 := mul_le_mul_of_nonneg_left (hσ_eng f) (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) by positivity)
      have hcomb :
          (1 - (1 / 2 : ℝ) ^ j) * ε * dirichletEnergy H f +
          (1 / 2 : ℝ) ^ (j + 1) * (ε * dirichletEnergy H f) =
            (1 - (1 / 2 : ℝ) ^ (j + 1)) * ε * dirichletEnergy H f := by
        rw [pow_succ]; ring
      linarith

private lemma prop21_round_weights_to_subgraph
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (Dstar : ℕ) (hDstar : 100 ≤ Dstar)
    (C_1 T : ℝ) (hC_1 : 0 < C_1) (hP : ConditionP H C_1 T)
    (hdeg_le : ∀ x : V, (H.degree x : ℝ) ≤ (Dstar : ℝ))
    (w : V → V → ℝ)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_range : ∀ u v, H.Adj u v → (1 / 16 : ℝ) ≤ w u v ∧ w u v ≤ 9 / 16)
    (hw_deg : ∀ x : V,
      |(∑ y ∈ H.neighborFinset x, w x y) - (Dstar : ℝ) / 16| ≤
        (Dstar : ℝ) ^ (-(1 / 16 : ℝ)) * ((Dstar : ℝ) / 16))
    (hsign : ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F ≤ H →
      ∃ σ : V → V → ℝ,
        (∀ u v, σ u v = σ v u) ∧
        (∀ u v, F.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
        (∀ u v, ¬ F.Adj u v → σ u v = 0) ∧
        (∀ x, |∑ y ∈ H.neighborFinset x, σ x y| ≤
          ((Dstar : ℝ) / 3) ^ (-(1 / 20 : ℝ)) * (H.degree x : ℝ)) ∧
        (∀ f : V → ℝ,
          |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
            (1 / 100 : ℝ) * dirichletEnergy H f)) :
    let D_0 : ℝ := (Dstar : ℝ) / 16
    ∃ (H_0 : SimpleGraph V) (_ : DecidableRel H_0.Adj),
      H_0 ≤ H ∧
      ConditionP H_0 (25 * C_1) T ∧
      ∀ x : V, |(H_0.degree x : ℝ) / D_0 - 1| ≤ 18 * D_0 ^ (-(1 / 20 : ℝ)) := by
  intro D_0
  have hDstar_pos : (0 : ℝ) < (Dstar : ℝ) := by exact_mod_cast (by omega : 0 < Dstar)
  have hD0_ge1 : (1 : ℝ) ≤ D_0 := by
    dsimp only [D_0]
    have h100 : (100 : ℝ) ≤ (Dstar : ℝ) := by exact_mod_cast hDstar
    linarith
  have hD0_pos : 0 < D_0 := by linarith
  let l : ℕ := Dstar
  have h2l_ge : (Dstar : ℝ) ≤ (2 : ℝ) ^ l := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := Dstar))
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  let k_l : V → V → ℕ := fun u v => if H.Adj u v then Nat.floor ((2 : ℝ) ^ l * w u v) else 0
  have hkl_symm : ∀ u v, k_l u v = k_l v u := fun u v => by
    dsimp only [k_l]
    by_cases h : H.Adj u v
    · simp [h, h.symm, hw_symm u v]
    · have h' : ¬ H.Adj v u := fun hv => h hv.symm
      simp [h, h']
  have hkl_le : ∀ u v, k_l u v ≤ 2 ^ l := fun u v => by
    dsimp only [k_l]
    by_cases h : H.Adj u v
    · simp only [h, ↓reduceIte]
      have hw1 : w u v ≤ 1 := le_trans (hw_range u v h).2 (by norm_num)
      exact Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left hw1 h2l_pos.le)
    · simp [h]
  have hkl_zero : ∀ u v, ¬ H.Adj u v → k_l u v = 0 := fun u v hn => by simp [k_l, hn]
  have hkl_approx : ∀ u v, H.Adj u v →
      |(k_l u v : ℝ) / (2 : ℝ) ^ l - w u v| ≤ 1 / (Dstar : ℝ) := fun u v huv => by
    dsimp only [k_l]
    simp only [huv, ↓reduceIte]
    have hw0 : 0 ≤ w u v := le_trans (by norm_num) (hw_range u v huv).1
    have hlo : (Nat.floor ((2 : ℝ) ^ l * w u v) : ℝ) ≤ (2 : ℝ) ^ l * w u v :=
      Nat.floor_le (mul_nonneg h2l_pos.le hw0)
    have hhi : (2 : ℝ) ^ l * w u v < (Nat.floor ((2 : ℝ) ^ l * w u v) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have habs : |(Nat.floor ((2 : ℝ) ^ l * w u v) : ℝ) / (2 : ℝ) ^ l - w u v| ≤
        1 / (2 : ℝ) ^ l := by
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ h2l_pos]
        have hcalc : (-(1 / (2 : ℝ) ^ l) + w u v) * (2 : ℝ) ^ l = -1 + (2 : ℝ) ^ l * w u v := by
          field_simp [h2l_pos.ne']
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ h2l_pos]
        have hcalc : (1 / (2 : ℝ) ^ l + w u v) * (2 : ℝ) ^ l = 1 + (2 : ℝ) ^ l * w u v := by
          field_simp [h2l_pos.ne']
        linarith
    exact le_trans habs (one_div_le_one_div_of_le hDstar_pos h2l_ge)
  have hβ_nn : (0 : ℝ) ≤ ((Dstar : ℝ) / 3) ^ (-(1 / 20 : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  obtain ⟨k0, hk0_symm, hk0_le, hk0_zero, hk0_deg, hk0_eng⟩ :=
    prop21_dyadic_round_ind H (((Dstar : ℝ) / 3) ^ (-(1 / 20 : ℝ))) (1 / 100)
      hβ_nn (by norm_num) hsign l k_l hkl_symm hkl_le hkl_zero
  let H_0 : SimpleGraph V :=
    { Adj := fun u v => H.Adj u v ∧ k0 u v = 1
      symm := ⟨fun u v ⟨huv, h1⟩ => ⟨huv.symm, by rwa [hk0_symm v u]⟩⟩
      loopless := ⟨fun u ⟨huu, _⟩ => H.loopless.irrefl u huu⟩ }
  let instH0 : DecidableRel H_0.Adj :=
    fun u v => inferInstanceAs (Decidable (H.Adj u v ∧ k0 u v = 1))
  have hH0_le : H_0 ≤ H := fun _ _ h => h.1
  have hk0_ind : ∀ u v, H.Adj u v → (k0 u v : ℝ) = if H_0.Adj u v then 1 else 0 := fun u v huv => by
    have hle1 := hk0_le u v
    by_cases h1 : k0 u v = 1
    · have hH0 : H_0.Adj u v := ⟨huv, h1⟩; simp [hH0, h1]
    · have h0 : k0 u v = 0 := by omega
      have hH0 : ¬ H_0.Adj u v := fun h => h1 h.2
      simp [hH0, h0]
  have hdeg0_eq : ∀ x : V, (H_0.degree x : ℝ) = ∑ y ∈ H.neighborFinset x, (k0 x y : ℝ) := fun x => by
    have h1 : ∑ y ∈ H.neighborFinset x, (k0 x y : ℝ) =
        ∑ y ∈ H.neighborFinset x, if H_0.Adj x y then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun y hy => hk0_ind x y ((H.mem_neighborFinset x y).1 hy)
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 2; ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  have hE0_eq : ∀ f : V → ℝ,
      dirichletEnergy H_0 f =
        (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, (k0 x y : ℝ) * (f x - f y) ^ 2 := fun f => by
    unfold dirichletEnergy localDirichlet
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 :
        ∑ y ∈ H.neighborFinset x, (k0 x y : ℝ) * (f x - f y) ^ 2 =
          ∑ y ∈ H.neighborFinset x, if H_0.Adj x y then (f x - f y) ^ 2 else 0 :=
      Finset.sum_congr rfl fun y hy => by
        rw [hk0_ind x y ((H.mem_neighborFinset x y).1 hy)]; split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  refine ⟨H_0, instH0, hH0_le, ?_, ?_⟩
  · intro f
    obtain ⟨a, ha⟩ := hP f
    refine ⟨a, ?_⟩
    have hnorm_le : degNormSq H_0 (fun x => f x - a) ≤ degNormSq H (fun x => f x - a) := by
      rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast SimpleGraph.degree_le_of_le hH0_le) (sq_nonneg _)
    have hEw_ge : (1 / 16 : ℝ) * dirichletEnergy H f ≤
        (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, w x y * (f x - f y) ^ 2 := by
      unfold dirichletEnergy localDirichlet
      have hmul :
          (1 / 16 : ℝ) * ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x - f y) ^ 2) =
            (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, (1 / 16 : ℝ) * (f x - f y) ^ 2 := by
        simp_rw [← Finset.mul_sum]; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_right (hw_range x y ((H.mem_neighborFinset x y).1 hy)).1 (sq_nonneg _))
        (by norm_num)
    have hEkl_err :
        |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
            ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y) * (f x - f y) ^ 2| ≤
          (1 / 100 : ℝ) * dirichletEnergy H f := by
      have h100 : 1 / (Dstar : ℝ) ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hDstar)
      calc |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
              ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y) * (f x - f y) ^ 2|
          = (1 / 2 : ℝ) * |∑ x : V, ∑ y ∈ H.neighborFinset x,
              ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y) * (f x - f y) ^ 2| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
              |((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y) * (f x - f y) ^ 2| :=
            mul_le_mul_of_nonneg_left
              (le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
              (1 / 100 : ℝ) * (f x - f y) ^ 2 := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_) (by norm_num)
            rw [abs_mul, abs_of_nonneg (sq_nonneg (f x - f y))]
            exact mul_le_mul_of_nonneg_right
              (le_trans (hkl_approx x y ((H.mem_neighborFinset x y).1 hy)) h100) (sq_nonneg _)
        _ = (1 / 100 : ℝ) * dirichletEnergy H f := by
            unfold dirichletEnergy localDirichlet
            simp_rw [← Finset.mul_sum]; ring
    have hE0_err :
        |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
            ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l) * (f x - f y) ^ 2| ≤
          (1 / 100 : ℝ) * dirichletEnergy H f := by
      have h1 := hk0_eng f
      have h1ml : 1 - (1 / 2 : ℝ) ^ l ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l by positivity]
      have hEnn := dirichletEnergy_nonneg H f
      nlinarith
    have hE_split :
        dirichletEnergy H_0 f =
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, w x y * (f x - f y) ^ 2) +
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
            ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y) * (f x - f y) ^ 2) +
          ((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x,
            ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l) * (f x - f y) ^ 2) := by
      rw [hE0_eq f]
      have hpt : ∀ x y : V,
          (k0 x y : ℝ) * (f x - f y) ^ 2 =
            w x y * (f x - f y) ^ 2 +
            ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y) * (f x - f y) ^ 2 +
            ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l) * (f x - f y) ^ 2 := fun x y => by ring
      simp_rw [hpt, Finset.sum_add_distrib]
      ring
    have hE_cmp : dirichletEnergy H f ≤ 25 * dirichletEnergy H_0 f := by
      have h1 := (abs_le.1 hEkl_err).1
      have h2 := (abs_le.1 hE0_err).1
      have hEnn := dirichletEnergy_nonneg H f
      linarith
    calc degNormSq H_0 (fun x => f x - a)
        ≤ degNormSq H (fun x => f x - a) := hnorm_le
      _ ≤ C_1 * T ^ 2 * dirichletEnergy H f := ha
      _ ≤ C_1 * T ^ 2 * (25 * dirichletEnergy H_0 f) :=
          mul_le_mul_of_nonneg_left hE_cmp (mul_nonneg hC_1.le (sq_nonneg T))
      _ = 25 * C_1 * T ^ 2 * dirichletEnergy H_0 f := by ring
  · intro x
    have hdiff :
        (H_0.degree x : ℝ) - D_0 =
          (∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l)) +
          (∑ y ∈ H.neighborFinset x, ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y)) +
          ((∑ y ∈ H.neighborFinset x, w x y) - D_0) := by
      rw [hdeg0_eq x]; simp_rw [Finset.sum_sub_distrib]; ring
    have ht1 :
        |∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l)| ≤
          16 * D_0 ^ (-(1 / 20 : ℝ)) * D_0 := by
      have h1 := hk0_deg x
      have h1ml : 1 - (1 / 2 : ℝ) ^ l ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l by positivity]
      have hrpow_le : ((Dstar : ℝ) / 3) ^ (-(1 / 20 : ℝ)) ≤ D_0 ^ (-(1 / 20 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hD0_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hD0_pos _)
          (Real.rpow_le_rpow hD0_pos.le (by dsimp only [D_0]; linarith) (by norm_num))
      have hdx : (H.degree x : ℝ) ≤ 16 * D_0 := by have := hdeg_le x; dsimp only [D_0]; linarith
      calc |∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l)|
          ≤ (1 - (1 / 2 : ℝ) ^ l) * ((Dstar : ℝ) / 3) ^ (-(1 / 20 : ℝ)) * (H.degree x : ℝ) := h1
        _ ≤ 1 * ((Dstar : ℝ) / 3) ^ (-(1 / 20 : ℝ)) * (H.degree x : ℝ) := by
            nlinarith [mul_nonneg hβ_nn (Nat.cast_nonneg (α := ℝ) (H.degree x))]
        _ ≤ D_0 ^ (-(1 / 20 : ℝ)) * (16 * D_0) := by
            rw [one_mul]
            exact mul_le_mul hrpow_le hdx (Nat.cast_nonneg _) (Real.rpow_nonneg hD0_pos.le _)
        _ = 16 * D_0 ^ (-(1 / 20 : ℝ)) * D_0 := by ring
    have ht2 :
        |∑ y ∈ H.neighborFinset x, ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y)| ≤
          D_0 ^ (-(1 / 20 : ℝ)) * D_0 := by
      have h1 : |∑ y ∈ H.neighborFinset x, ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y)| ≤
          (H.degree x : ℝ) / (Dstar : ℝ) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (le_trans (Finset.sum_le_sum fun y hy => hkl_approx x y ((H.mem_neighborFinset x y).1 hy))
            (by rw [Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree, mul_one_div]))
      have h2 : (H.degree x : ℝ) / (Dstar : ℝ) ≤ 1 := (div_le_one hDstar_pos).2 (hdeg_le x)
      have h3 : (1 : ℝ) ≤ D_0 ^ (-(1 / 20 : ℝ)) * D_0 := by
        have hr : D_0 ^ (-(1 / 20 : ℝ)) * D_0 = D_0 ^ (19 / 20 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one D_0]
          rw [← Real.rpow_add hD0_pos]; norm_num
        rw [hr]; exact Real.one_le_rpow hD0_ge1 (by norm_num)
      linarith
    have ht3 : |(∑ y ∈ H.neighborFinset x, w x y) - D_0| ≤ D_0 ^ (-(1 / 20 : ℝ)) * D_0 := by
      have hr1 : (Dstar : ℝ) ^ (-(1 / 16 : ℝ)) ≤ D_0 ^ (-(1 / 16 : ℝ)) := by
        rw [Real.rpow_neg hDstar_pos.le, Real.rpow_neg hD0_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hD0_pos _)
          (Real.rpow_le_rpow hD0_pos.le (by dsimp only [D_0]; linarith) (by norm_num))
      have hr2 : D_0 ^ (-(1 / 16 : ℝ)) ≤ D_0 ^ (-(1 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hD0_ge1 (by norm_num)
      exact le_trans (hw_deg x) (mul_le_mul_of_nonneg_right (le_trans hr1 hr2) hD0_pos.le)
    have htotal : |(H_0.degree x : ℝ) - D_0| ≤ 18 * D_0 ^ (-(1 / 20 : ℝ)) * D_0 := by
      rw [hdiff]
      have htri1 := abs_add_le
        ((∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l)) +
          (∑ y ∈ H.neighborFinset x, ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y)))
        ((∑ y ∈ H.neighborFinset x, w x y) - D_0)
      have htri2 := abs_add_le
        (∑ y ∈ H.neighborFinset x, ((k0 x y : ℝ) - (k_l x y : ℝ) / (2 : ℝ) ^ l))
        (∑ y ∈ H.neighborFinset x, ((k_l x y : ℝ) / (2 : ℝ) ^ l - w x y))
      linarith
    have hrew : (H_0.degree x : ℝ) / D_0 - 1 = ((H_0.degree x : ℝ) - D_0) / D_0 := by
      field_simp [hD0_pos.ne']
    rw [hrew, abs_div, abs_of_pos hD0_pos, div_le_iff₀ hD0_pos]
    exact htotal

/-! ## Section 5: Bisection Step via Lemma 5.4 -/

private lemma prop21_bisect_half_of_sign
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {r g₀ : ℕ} (bp : BlockPartition H L R r) (hcyc : bp.SatisfiesCycleCond g₀)
    (C_P T D γ C_54 : ℝ) (hC_P : 0 < C_P) (hD : 0 < D)
    (hP : ConditionP H C_P T)
    (hB : ConditionB H L R D γ)
    (hγ : γ ≤ D ^ (-(1 / 40 : ℝ)))
    (herr : C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D ≤
      ((999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) - 1) * D ^ (-(1 / 40 : ℝ)))
    (σ : V → V → ℝ)
    (hσ_symm : ∀ u v, σ u v = σ v u)
    (hσ_val : ∀ u v, H.Adj u v → σ u v = 1 ∨ σ u v = -1)
    (hσ_blk : ∀ y ∈ R, ∀ x : V, H.Adj y x →
      letI := Classical.decPred (fun z => bp.sameBlock y x z)
      |∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ y z| ≤ 1)
    (hσ_eng : ∀ f : V → ℝ,
      |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
        (1 / 1000 : ℝ) * dirichletEnergy H f)
    (hσ_cut : ∀ S : Finset V,
      |∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y| ≤
        C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D *
          ((cutLeftCount H L S : ℝ) + (cutRightCount H R S : ℝ))) :
    let H_pos : SimpleGraph V :=
      { Adj := fun u v => H.Adj u v ∧ σ u v = 1
        symm := ⟨fun u v ⟨huv, h1⟩ => ⟨huv.symm, by rwa [hσ_symm v u]⟩⟩
        loopless := ⟨fun u ⟨huu, _⟩ => H.loopless.irrefl u huu⟩ }
    ∀ [DecidableRel H_pos.Adj],
      H_pos ≤ H ∧
      ConditionP H_pos (3 * C_P) T ∧
      ConditionB H_pos L R (D / 2) ((D / 2) ^ (-(1 / 40 : ℝ))) ∧
      ∃ bp' : BlockPartition H_pos L R ((r + 1) / 2), bp'.SatisfiesCycleCond g₀ := by
  intro H_pos _
  have hle : H_pos ≤ H := fun _ _ h => h.1
  have hind : ∀ u v, H.Adj u v → (1 + σ u v) / 2 = if H_pos.Adj u v then 1 else 0 := fun u v huv => by
    rcases hσ_val u v huv with h1 | hm1
    · have hp : H_pos.Adj u v := ⟨huv, h1⟩; simp [hp, h1]
    · have hp : ¬ H_pos.Adj u v := fun h => by linarith [h.2]
      simp [hp, hm1]
  have hE_eq : ∀ f : V → ℝ,
      dirichletEnergy H_pos f =
        (1 / 2 : ℝ) * dirichletEnergy H f +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
          ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2) := fun f => by
    unfold dirichletEnergy localDirichlet
    have hsum :
        (∑ x : V, ∑ y ∈ H_pos.neighborFinset x, (f x - f y) ^ 2) =
          ∑ x : V, ∑ y ∈ H.neighborFinset x, ((1 + σ x y) / 2) * (f x - f y) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        have h1 :
            (∑ y ∈ H.neighborFinset x, ((1 + σ x y) / 2) * (f x - f y) ^ 2) =
              ∑ y ∈ H.neighborFinset x, if H_pos.Adj x y then (f x - f y) ^ 2 else 0 :=
          Finset.sum_congr rfl fun y hy => by
            rw [hind x y ((H.mem_neighborFinset x y).1 hy)]; split_ifs <;> ring
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    rw [hsum]
    have hexp : ∀ x y : V,
        ((1 + σ x y) / 2) * (f x - f y) ^ 2 =
          (1 / 2 : ℝ) * (f x - f y) ^ 2 + (1 / 2 : ℝ) * (σ x y * (f x - f y) ^ 2) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hE_lo : ∀ f : V → ℝ, (999 / 2000 : ℝ) * dirichletEnergy H f ≤ dirichletEnergy H_pos f :=
    fun f => by rw [hE_eq f]; linarith [(abs_le.1 (hσ_eng f)).1]
  refine ⟨hle, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨a, ha⟩ := hP f
    refine ⟨a, ?_⟩
    have hnorm : degNormSq H_pos (fun x => f x - a) ≤ degNormSq H (fun x => f x - a) := by
      rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast SimpleGraph.degree_le_of_le hle) (sq_nonneg _)
    have hE3 : dirichletEnergy H f ≤ 3 * dirichletEnergy H_pos f := by
      linarith [hE_lo f, dirichletEnergy_nonneg H f]
    calc degNormSq H_pos (fun x => f x - a)
        ≤ degNormSq H (fun x => f x - a) := hnorm
      _ ≤ C_P * T ^ 2 * dirichletEnergy H f := ha
      _ ≤ C_P * T ^ 2 * (3 * dirichletEnergy H_pos f) :=
          mul_le_mul_of_nonneg_left hE3 (mul_nonneg hC_P.le (sq_nonneg T))
      _ = 3 * C_P * T ^ 2 * dirichletEnergy H_pos f := by ring
  · intro S
    let a : ℝ := (cutLeftCount H L S : ℝ)
    let b : ℝ := (cutRightCount H R S : ℝ)
    let ap : ℝ := (cutLeftCount H_pos L S : ℝ)
    let bp_cut : ℝ := (cutRightCount H_pos R S : ℝ)
    have hcut_lo : (999 / 1000 : ℝ) * ((a + b) / 2) ≤ ap + bp_cut := by
      have h1 := hE_lo (fun x => if x ∈ S then (1 : ℝ) else 0)
      rw [prop21_dirichletEnergy_indicator H bp.bipartite S,
        prop21_dirichletEnergy_indicator H_pos (bp.bipartite.mono hle) S] at h1
      dsimp only [a, b, ap, bp_cut]; linarith
    have hdiff_id :
        ap - bp_cut =
          (1 / 2 : ℝ) * (a - b) +
          (1 / 2 : ℝ) * (∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y) := by
      have hsum1 := prop21_bipartite_signed_sum_cut H bp.bipartite (fun _ _ => (1 : ℝ))
        (fun _ _ => rfl) S
      have hsum_half := prop21_bipartite_signed_sum_cut H bp.bipartite
        (fun u v => (1 + σ u v) / 2) (fun u v => by rw [hσ_symm u v]) S
      have hlhs :
          (∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, (1 + σ x y) / 2) =
            (1 / 2 : ℝ) * (∑ x ∈ S, partSign L x * ∑ _y ∈ H.neighborFinset x, (1 : ℝ)) +
            (1 / 2 : ℝ) * (∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y) := by
        have hstep : ∀ x : V,
            partSign L x * (∑ y ∈ H.neighborFinset x, (1 + σ x y) / 2) =
              (1 / 2 : ℝ) * (partSign L x * ∑ _y ∈ H.neighborFinset x, (1 : ℝ)) +
              (1 / 2 : ℝ) * (partSign L x * ∑ y ∈ H.neighborFinset x, σ x y) := fun x => by
          have hs : (∑ y ∈ H.neighborFinset x, (1 + σ x y) / 2) =
              (1 / 2 : ℝ) * (∑ _y ∈ H.neighborFinset x, (1 : ℝ)) +
              (1 / 2 : ℝ) * (∑ y ∈ H.neighborFinset x, σ x y) := by
            have hpt : ∀ y : V, (1 + σ x y) / 2 = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * σ x y :=
              fun _ => by ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hs]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcut_eq_part : ∀ (P : V → Prop) [DecidablePred P],
          (∑ x ∈ S.filter P, ∑ y ∈ H.neighborFinset x \ S, (1 + σ x y) / 2) =
            ((∑ x ∈ S.filter P, (H_pos.neighborFinset x \ S).card : ℕ) : ℝ) := fun P _ => by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 :
            (∑ y ∈ H.neighborFinset x \ S, (1 + σ x y) / 2) =
              ∑ y ∈ H.neighborFinset x \ S, if H_pos.Adj x y then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun y hy =>
            hind x y ((H.mem_neighborFinset x y).1 (Finset.mem_sdiff.1 hy).1)
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨⟨_, hyS⟩, hp⟩ => ⟨hp, hyS⟩, fun ⟨hp, hyS⟩ => ⟨⟨hp.1, hyS⟩, hp⟩⟩
      have hcut1_part : ∀ (P : V → Prop) [DecidablePred P],
          (∑ x ∈ S.filter P, ∑ _y ∈ H.neighborFinset x \ S, (1 : ℝ)) =
            ((∑ x ∈ S.filter P, (H.neighborFinset x \ S).card : ℕ) : ℝ) := fun P _ => by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hap_bp :
          (∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, (1 + σ x y) / 2) = ap - bp_cut := by
        rw [hsum_half, hcut_eq_part (· ∈ L), hcut_eq_part (· ∈ R)]; rfl
      have hab :
          (∑ x ∈ S, partSign L x * ∑ _y ∈ H.neighborFinset x, (1 : ℝ)) = a - b := by
        rw [hsum1, hcut1_part (· ∈ L), hcut1_part (· ∈ R)]; rfl
      rw [hap_bp, hab] at hlhs
      exact hlhs
    have htri :
        |ap - bp_cut - (D / 2) * partImbalance L S| ≤
          (γ + C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D) * ((a + b) / 2) := by
      have hrew :
          ap - bp_cut - (D / 2) * partImbalance L S =
            (1 / 2 : ℝ) * (a - b - D * partImbalance L S) +
            (1 / 2 : ℝ) * (∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y) := by
        rw [hdiff_id]; ring
      rw [hrew]
      have h1 := abs_add_le
        ((1 / 2 : ℝ) * (a - b - D * partImbalance L S))
        ((1 / 2 : ℝ) * (∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y))
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
      have hB_S := hB S
      have hcut_S := hσ_cut S
      dsimp only [a, b] at h1 ⊢
      linarith
    by_cases hab0 : a + b = 0
    · have h0 : |ap - bp_cut - (D / 2) * partImbalance L S| ≤ 0 := by simpa [hab0] using htri
      have hrhs_nn : 0 ≤ (D / 2) ^ (-(1 / 40 : ℝ)) * (ap + bp_cut) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (by dsimp only [ap, bp_cut]; positivity)
      exact le_trans h0 hrhs_nn
    · have hab_pos : 0 < (a + b) / 2 := by
        have hnn : 0 ≤ a + b := by dsimp only [a, b]; positivity
        rcases eq_or_lt_of_le hnn with h | h
        · exact False.elim (hab0 h.symm)
        · linarith
      have hsum_nn : 0 ≤ γ + C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D :=
        nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) htri) hab_pos
      have hdiv_ab : (a + b) / 2 ≤ (ap + bp_cut) / (999 / 1000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 999 / 1000)]; linarith [hcut_lo]
      have hcontract := prop21_bisection_error_contraction D γ
        (C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D) hD hγ herr
      have hap_nn : 0 ≤ ap + bp_cut := by dsimp only [ap, bp_cut]; positivity
      calc |ap - bp_cut - (D / 2) * partImbalance L S|
          ≤ (γ + C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D) * ((a + b) / 2) := htri
        _ ≤ (γ + C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D) * ((ap + bp_cut) / (999 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_ab hsum_nn
        _ = ((γ + C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D) / (999 / 1000 : ℝ)) * (ap + bp_cut) := by
            ring
        _ ≤ (D / 2) ^ (-(1 / 40 : ℝ)) * (ap + bp_cut) :=
            mul_le_mul_of_nonneg_right hcontract hap_nn
  · let bp' : BlockPartition H_pos L R ((r + 1) / 2) :=
      { bipartite := bp.bipartite.mono hle
        sameBlock := bp.sameBlock
        refl := bp.refl
        symm := bp.symm
        trans := bp.trans
        block_finite := fun y hy x hx =>
          (bp.block_finite y hy x (hle hx)).subset fun _ ⟨hz, hs⟩ => ⟨hle hz, hs⟩
        block_size_le := fun y hy x hx => by
          classical
          let A : Finset V := (H.neighborFinset y).filter (fun z => bp.sameBlock y x z)
          let Ap : Finset V := A.filter (fun z => σ y z = 1)
          let Am : Finset V := A.filter (fun z => σ y z = -1)
          have hA_set : (A : Set V) = {z : V | H.Adj y z ∧ bp.sameBlock y x z} := by
            ext z; simp [A, SimpleGraph.mem_neighborFinset]
          have hAp_set : (Ap : Set V) = {z : V | H_pos.Adj y z ∧ bp.sameBlock y x z} := by
            ext z; simp [Ap, A, H_pos, SimpleGraph.mem_neighborFinset]; tauto
          have hA_le : A.card ≤ r := by
            have hnc := bp.block_size_le y hy x (hle hx)
            rwa [← hA_set, Set.ncard_coe_finset] at hnc
          have hdisj : Disjoint Ap Am := by
            rw [Finset.disjoint_left]
            intro z h1 h2
            linarith [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
          have hunion : Ap ∪ Am = A := by
            ext z
            simp only [Ap, Am, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              rcases hσ_val y z ((H.mem_neighborFinset y z).1 (Finset.mem_filter.1 hz).1) with h1 | hm1
              · exact Or.inl ⟨hz, h1⟩
              · exact Or.inr ⟨hz, hm1⟩
          have hcard_sum : Ap.card + Am.card = A.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hsum_eq : (∑ z ∈ A, σ y z) = (Ap.card : ℝ) - (Am.card : ℝ) := by
            rw [← hunion, Finset.sum_union hdisj]
            have hp : ∑ z ∈ Ap, σ y z = (Ap.card : ℝ) := by
              calc ∑ z ∈ Ap, σ y z
                  = ∑ _z ∈ Ap, (1 : ℝ) := Finset.sum_congr rfl fun z hz => (Finset.mem_filter.1 hz).2
                _ = (Ap.card : ℝ) := by simp
            have hm : ∑ z ∈ Am, σ y z = -(Am.card : ℝ) := by
              calc ∑ z ∈ Am, σ y z
                  = ∑ _z ∈ Am, (-1 : ℝ) := Finset.sum_congr rfl fun z hz => (Finset.mem_filter.1 hz).2
                _ = -(Am.card : ℝ) := by simp
            rw [hp, hm, sub_eq_add_neg]
          have hdiff_le1 : (Ap.card : ℝ) - (Am.card : ℝ) ≤ 1 := by
            have h := (abs_le.1 (hσ_blk y hy x (hle hx))).2
            have hcongr :
                (∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ y z) =
                  ∑ z ∈ A, σ y z :=
              Finset.sum_congr (by ext z; simp [A]) fun _ _ => rfl
            rwa [hcongr, hsum_eq] at h
          have hAp_le_nat : Ap.card ≤ Am.card + 1 := by
            have hcast : (Ap.card : ℝ) ≤ ((Am.card + 1 : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast hcast
          rw [← hAp_set, Set.ncard_coe_finset]
          omega }
    exact ⟨bp', BlockPartition.SatisfiesCycleCond.ofSubgraph hle hcyc⟩

private lemma prop21_bisect_pair_of_sign
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {r g₀ : ℕ} (bp : BlockPartition H L R r) (hcyc : bp.SatisfiesCycleCond g₀)
    (C_P T D γ C_54 : ℝ) (hC_P : 0 < C_P) (hD : 0 < D)
    (hP : ConditionP H C_P T)
    (hB : ConditionB H L R D γ)
    (hγ : γ ≤ D ^ (-(1 / 40 : ℝ)))
    (herr : C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D ≤
      ((999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) - 1) * D ^ (-(1 / 40 : ℝ)))
    (σ : V → V → ℝ)
    (hσ_symm : ∀ u v, σ u v = σ v u)
    (hσ_val : ∀ u v, H.Adj u v → σ u v = 1 ∨ σ u v = -1)
    (hσ_blk : ∀ y ∈ R, ∀ x : V, H.Adj y x →
      letI := Classical.decPred (fun z => bp.sameBlock y x z)
      |∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ y z| ≤ 1)
    (hσ_eng : ∀ f : V → ℝ,
      |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
        (1 / 1000 : ℝ) * dirichletEnergy H f)
    (hσ_cut : ∀ S : Finset V,
      |∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y| ≤
        C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D *
          ((cutLeftCount H L S : ℝ) + (cutRightCount H R S : ℝ))) :
    ∃ (H_a H_b : SimpleGraph V) (_ : DecidableRel H_a.Adj) (_ : DecidableRel H_b.Adj),
      H_a ≤ H ∧ H_b ≤ H ∧ Spec.EdgeDisjoint H_a H_b ∧
      ConditionP H_a (3 * C_P) T ∧
      ConditionB H_a L R (D / 2) ((D / 2) ^ (-(1 / 40 : ℝ))) ∧
      (∃ bp_a : BlockPartition H_a L R ((r + 1) / 2), bp_a.SatisfiesCycleCond g₀) ∧
      ConditionP H_b (3 * C_P) T ∧
      ConditionB H_b L R (D / 2) ((D / 2) ^ (-(1 / 40 : ℝ))) ∧
      (∃ bp_b : BlockPartition H_b L R ((r + 1) / 2), bp_b.SatisfiesCycleCond g₀) := by
  classical
  let σ' : V → V → ℝ := fun u v => -σ u v
  have hσ'_symm : ∀ u v, σ' u v = σ' v u := fun u v => by dsimp only [σ']; rw [hσ_symm u v]
  have hσ'_val : ∀ u v, H.Adj u v → σ' u v = 1 ∨ σ' u v = -1 := fun u v huv => by
    rcases hσ_val u v huv with h1 | hm1
    · right; dsimp only [σ']; linarith
    · left; dsimp only [σ']; linarith
  have hσ'_blk : ∀ y ∈ R, ∀ x : V, H.Adj y x →
      letI := Classical.decPred (fun z => bp.sameBlock y x z)
      |∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ' y z| ≤ 1 := fun y hy x hx => by
    dsimp only [σ']; rw [Finset.sum_neg_distrib, abs_neg]; exact hσ_blk y hy x hx
  have hσ'_eng : ∀ f : V → ℝ,
      |(1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ' x y * (f x - f y) ^ 2| ≤
        (1 / 1000 : ℝ) * dirichletEnergy H f := fun f => by
    have hneg :
        (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ' x y * (f x - f y) ^ 2 =
          -((1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2) := by
      dsimp only [σ']; simp_rw [neg_mul, Finset.sum_neg_distrib]; ring
    rw [hneg, abs_neg]; exact hσ_eng f
  have hσ'_cut : ∀ S : Finset V,
      |∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ' x y| ≤
        C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D *
          ((cutLeftCount H L S : ℝ) + (cutRightCount H R S : ℝ)) := fun S => by
    have hneg :
        (∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ' x y) =
          -(∑ x ∈ S, partSign L x * ∑ y ∈ H.neighborFinset x, σ x y) := by
      dsimp only [σ']; simp_rw [Finset.sum_neg_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [hneg, abs_neg]; exact hσ_cut S
  let H_a : SimpleGraph V :=
    { Adj := fun u v => H.Adj u v ∧ σ u v = 1
      symm := ⟨fun u v ⟨huv, h1⟩ => ⟨huv.symm, by rwa [hσ_symm v u]⟩⟩
      loopless := ⟨fun u ⟨huu, _⟩ => H.loopless.irrefl u huu⟩ }
  let H_b : SimpleGraph V :=
    { Adj := fun u v => H.Adj u v ∧ σ' u v = 1
      symm := ⟨fun u v ⟨huv, h1⟩ => ⟨huv.symm, by rwa [hσ'_symm v u]⟩⟩
      loopless := ⟨fun u ⟨huu, _⟩ => H.loopless.irrefl u huu⟩ }
  have ha := prop21_bisect_half_of_sign H L R bp hcyc C_P T D γ C_54 hC_P hD hP hB hγ herr
    σ hσ_symm hσ_val hσ_blk hσ_eng hσ_cut
  have hb := prop21_bisect_half_of_sign H L R bp hcyc C_P T D γ C_54 hC_P hD hP hB hγ herr
    σ' hσ'_symm hσ'_val hσ'_blk hσ'_eng hσ'_cut
  have hdisj : Spec.EdgeDisjoint H_a H_b := fun u v ⟨hu, hv⟩ => by
    have h1 : σ u v = 1 := hu.2
    have h2 : -σ u v = 1 := hv.2
    linarith
  exact ⟨H_a, H_b, inferInstance, inferInstance, ha.1, hb.1, hdisj,
    ha.2.1, ha.2.2.1, ha.2.2.2, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-! ## Section 6: Lifting Two Edge-Disjoint Hamiltonian Cycles and Main Theorem -/

private lemma prop21_two_cycles_of_disjoint_hamiltonian
    {V : Type} {H H_a H_b : SimpleGraph V}
    (ha_le : H_a ≤ H) (hb_le : H_b ≤ H)
    (hdisj : Spec.EdgeDisjoint H_a H_b)
    (hham_a : Spec.IsHamiltonian H_a)
    (hham_b : Spec.IsHamiltonian H_b) :
    HasTwoEdgeDisjointCycles H := by
  rcases hham_a with ⟨u, p, hp, hsupp_p⟩
  rcases hham_b with ⟨v, q, hq, hsupp_q⟩
  refine ⟨u, v, p.mapLe ha_le, q.mapLe hb_le,
    (SimpleGraph.Walk.isCycle_mapLe ha_le).2 hp,
    (SimpleGraph.Walk.isCycle_mapLe hb_le).2 hq, ?_, ?_⟩
  · intro x
    simp only [SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE, List.map_id_fun, id_eq]
    exact ⟨fun _ => hsupp_q x, fun _ => hsupp_p x⟩
  · intro e hep heq
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hep heq
    have hea : e ∈ H_a.edgeSet := p.edges_subset_edgeSet hep
    have heb : e ∈ H_b.edgeSet := q.edges_subset_edgeSet heq
    rcases e with ⟨x, y⟩
    exact hdisj x y ⟨hea, heb⟩

/-- Steps 3-4: Given `H_1` on `W` with `(P)`, `(B)` at `4 * d_target`, and block size `3`,
perform two bisections (`3 -> 2 -> 1`, `4d -> 2d -> d`) and apply Theorem 1.2 twice to obtain
`HasTwoEdgeDisjointCycles H_1`. -/
private lemma prop21_bisect_twice_and_finish
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H_1 : SimpleGraph W) [DecidableRel H_1.Adj]
    (L_1 R_1 : Set W) [DecidablePred (· ∈ L_1)] [DecidablePred (· ∈ R_1)]
    (bp_1 : BlockPartition H_1 L_1 R_1 3)
    (d_target : ℕ) (hd_pos : (0 : ℝ) < (d_target : ℝ))
    (C_3 C_54 T : ℝ) (hC_3_pos : 0 < C_3)
    (M_g M_g_b1 M_g_b2 M_g_12 : ℝ)
    (hMg_b1 : M_g_b1 ≤ M_g) (hMg_b2 : M_g_b2 ≤ M_g) (hMg_12 : M_g_12 ≤ M_g)
    (hlogT_nn : 0 ≤ Real.log T)
    (hWcard : (Fintype.card W : ℝ) ≤ Real.exp T)
    (hcyc_1 : bp_1.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)))
    (hW_P : ConditionP H_1 C_3 T)
    (hW_B : ConditionB H_1 L_1 R_1 (4 * (d_target : ℝ)) ((4 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ))))
    (hγ0 : (4 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ)) ≤ 1 / 2)
    (hγ1 : (2 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ)) ≤ 1 / 2)
    (herr0 : C_54 * (4 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) * Real.log (4 * (d_target : ℝ)) ≤
      ((999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) - 1) * (4 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ)))
    (herr1 : C_54 * (2 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) * Real.log (2 * (d_target : ℝ)) ≤
      ((999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) - 1) * (2 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ)))
    (h54_b1_T :
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj]
        (bp : BlockPartition H L_1 R_1 3) (F : SimpleGraph W) [DecidableRel F.Adj],
        F ≤ H → (Fintype.card W : ℝ) ≤ Real.exp T →
        bp.SatisfiesCycleCond (Nat.ceil (M_g_b1 * Real.log T)) →
        ConditionP H C_3 T →
        (∀ x : W, (4 * (d_target : ℝ)) / 4 ≤ (H.degree x : ℝ) ∧
          (H.degree x : ℝ) ≤ 4 * (4 * (d_target : ℝ))) →
        ∃ σ : W → W → ℝ,
          (∀ u v, σ u v = σ v u) ∧
          (∀ u v, F.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
          (∀ u v, ¬ F.Adj u v → σ u v = 0) ∧
          (∀ y ∈ R_1, ∀ x : W, H.Adj y x →
            letI := Classical.decPred (fun z => bp.sameBlock y x z)
            |∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ y z| ≤ 1) ∧
          (∀ x : W, |∑ y ∈ H.neighborFinset x, σ x y| ≤
            (4 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) * (H.degree x : ℝ)) ∧
          (∀ f : W → ℝ,
            |(1 / 2 : ℝ) * ∑ x : W, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
              (1 / 1000 : ℝ) * dirichletEnergy H f) ∧
          (∀ S : Finset W,
            |∑ x ∈ S, partSign L_1 x * ∑ y ∈ H.neighborFinset x, σ x y| ≤
              C_54 * (4 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) * Real.log (4 * (d_target : ℝ)) *
                ((cutLeftCount H L_1 S : ℝ) + (cutRightCount H R_1 S : ℝ))))
    (h54_b2_T :
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj]
        (bp : BlockPartition H L_1 R_1 2) (F : SimpleGraph W) [DecidableRel F.Adj],
        F ≤ H → (Fintype.card W : ℝ) ≤ Real.exp T →
        bp.SatisfiesCycleCond (Nat.ceil (M_g_b2 * Real.log T)) →
        ConditionP H (3 * C_3) T →
        (∀ x : W, (2 * (d_target : ℝ)) / 4 ≤ (H.degree x : ℝ) ∧
          (H.degree x : ℝ) ≤ 4 * (2 * (d_target : ℝ))) →
        ∃ σ : W → W → ℝ,
          (∀ u v, σ u v = σ v u) ∧
          (∀ u v, F.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
          (∀ u v, ¬ F.Adj u v → σ u v = 0) ∧
          (∀ y ∈ R_1, ∀ x : W, H.Adj y x →
            letI := Classical.decPred (fun z => bp.sameBlock y x z)
            |∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ y z| ≤ 1) ∧
          (∀ x : W, |∑ y ∈ H.neighborFinset x, σ x y| ≤
            (2 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) * (H.degree x : ℝ)) ∧
          (∀ f : W → ℝ,
            |(1 / 2 : ℝ) * ∑ x : W, ∑ y ∈ H.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
              (1 / 1000 : ℝ) * dirichletEnergy H f) ∧
          (∀ S : Finset W,
            |∑ x ∈ S, partSign L_1 x * ∑ y ∈ H.neighborFinset x, σ x y| ≤
              C_54 * (2 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) * Real.log (2 * (d_target : ℝ)) *
                ((cutLeftCount H L_1 S : ℝ) + (cutRightCount H R_1 S : ℝ))))
    (h12_T :
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj],
        BipartiteParts H L_1 R_1 →
        (Fintype.card W : ℝ) ≤ Real.exp T →
        Spec.girthGt H (Nat.ceil (M_g_12 * Real.log T)) →
        ConditionP H (3 * (3 * C_3)) T →
        ConditionB H L_1 R_1 (d_target : ℝ) ((d_target : ℝ) ^ (-(1 / 40 : ℝ))) →
        Spec.IsHamiltonian H) :
    HasTwoEdgeDisjointCycles H_1 := by
  have hD0_pos : 0 < 4 * (d_target : ℝ) := by linarith
  have hD1_pos : 0 < 2 * (d_target : ℝ) := by linarith
  have hceil_le : ∀ {m : ℝ}, m ≤ M_g → Nat.ceil (m * Real.log T) ≤ Nat.ceil (M_g * Real.log T) :=
    fun hm => Nat.ceil_mono (mul_le_mul_of_nonneg_right hm hlogT_nn)
  have hH1_deg : ∀ x : W, (4 * (d_target : ℝ)) / 4 ≤ (H_1.degree x : ℝ) ∧
      (H_1.degree x : ℝ) ≤ 4 * (4 * (d_target : ℝ)) := fun x => by
    have hdb := hW_B.degree_bounds bp_1.bipartite (Real.rpow_nonneg hD0_pos.le _) (by linarith) x
    exact ⟨le_trans ((div_le_div_iff₀ (by norm_num)
        (by linarith [Real.rpow_nonneg hD0_pos.le (-(1 / 40 : ℝ))])).2 (by nlinarith)) hdb.1,
      le_trans hdb.2 ((div_le_iff₀ (by linarith)).2 (by nlinarith))⟩
  obtain ⟨σ₁, hσ₁_symm, hσ₁_val, _, hσ₁_blk, _, hσ₁_eng, hσ₁_cut⟩ :=
    h54_b1_T H_1 bp_1 H_1 le_rfl hWcard
      (prop21_satisfiesCycleCond_mono (hceil_le hMg_b1) hcyc_1) hW_P hH1_deg
  obtain ⟨H_2, _, _, _, hH2_le, _, _, hH2_P, hH2_B, ⟨bp_2, hcyc_2⟩, _, _, _⟩ :=
    prop21_bisect_pair_of_sign H_1 L_1 R_1 bp_1 hcyc_1 C_3 T (4 * (d_target : ℝ))
      ((4 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ))) C_54 hC_3_pos hD0_pos hW_P hW_B le_rfl herr0
      σ₁ hσ₁_symm hσ₁_val hσ₁_blk hσ₁_eng hσ₁_cut
  rw [show (4 * (d_target : ℝ)) / 2 = 2 * (d_target : ℝ) by ring] at hH2_B
  have hH2_deg : ∀ x : W, (2 * (d_target : ℝ)) / 4 ≤ (H_2.degree x : ℝ) ∧
      (H_2.degree x : ℝ) ≤ 4 * (2 * (d_target : ℝ)) := fun x => by
    have hdb := hH2_B.degree_bounds bp_2.bipartite (Real.rpow_nonneg hD1_pos.le _) (by linarith) x
    exact ⟨le_trans ((div_le_div_iff₀ (by norm_num)
        (by linarith [Real.rpow_nonneg hD1_pos.le (-(1 / 40 : ℝ))])).2 (by nlinarith)) hdb.1,
      le_trans hdb.2 ((div_le_iff₀ (by linarith)).2 (by nlinarith))⟩
  obtain ⟨σ₂, hσ₂_symm, hσ₂_val, _, hσ₂_blk, _, hσ₂_eng, hσ₂_cut⟩ :=
    h54_b2_T H_2 bp_2 H_2 le_rfl hWcard
      (prop21_satisfiesCycleCond_mono (hceil_le hMg_b2) hcyc_2) hH2_P hH2_deg
  obtain ⟨H_a, H_b, _, _, hHa_le, hHb_le, hHab_disj,
      hHa_P, hHa_B, ⟨bp_a, hcyc_a⟩, hHb_P, hHb_B, ⟨bp_b, hcyc_b⟩⟩ :=
    prop21_bisect_pair_of_sign H_2 L_1 R_1 bp_2 hcyc_2 (3 * C_3) T (2 * (d_target : ℝ))
      ((2 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ))) C_54 (by positivity) hD1_pos hH2_P hH2_B le_rfl herr1
      σ₂ hσ₂_symm hσ₂_val hσ₂_blk hσ₂_eng hσ₂_cut
  rw [show (2 * (d_target : ℝ)) / 2 = (d_target : ℝ) by ring] at hHa_B hHb_B
  have hgirth_a : Spec.girthGt H_a (Nat.ceil (M_g_12 * Real.log T)) :=
    (prop21_satisfiesCycleCond_mono (hceil_le hMg_12) hcyc_a).no_short_cycle_of_singleton
  have hgirth_b : Spec.girthGt H_b (Nat.ceil (M_g_12 * Real.log T)) :=
    (prop21_satisfiesCycleCond_mono (hceil_le hMg_12) hcyc_b).no_short_cycle_of_singleton
  exact prop21_two_cycles_of_disjoint_hamiltonian
    (le_trans hHa_le hH2_le) (le_trans hHb_le hH2_le) hHab_disj
    (h12_T H_a bp_a.bipartite hWcard hgirth_a hHa_P hHa_B)
    (h12_T H_b bp_b.bipartite hWcard hgirth_b hHb_P hHb_B)

/-- **Proposition 2.1 of `2612.05410v1` assuming Theorem 1.2** (specialized to `k = 2`,
blocks of size at most `3`). -/
theorem prop21_of_lemmas
    (h41 : Spec.Prop_Lemma41)
    (h53 : Spec.Prop_Lemma53)
    (h54 : Spec.Prop_Lemma54)
    (h12 : Spec.Prop_Theorem12) :
    Spec.Prop_Prop21 := by
  -- 1. Extract all Dstar-independent constants along the pipeline.
  obtain ⟨C_1, hC_1_pos, h41_row⟩ :=
    h41 (1 / 3) 1 (1 / 3) (1 / 20) 288 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega)
  obtain ⟨D₀_41, _, h41_D⟩ := h41_row 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_54, _, h54_body⟩ := h54
  obtain ⟨R_Dr_round, _, h54_round⟩ := h54_body (1 / 100) C_1 (by norm_num) hC_1_pos
  obtain ⟨C_3, C_53, hC_3_pos, _, h53_row⟩ :=
    h53 (1 / 20) (25 * C_1) 3 (by norm_num) (by norm_num) (by positivity) (by omega)
  obtain ⟨D₀_53, _, h53_D⟩ := h53_row 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R_Dr_b1, _, h54_b1⟩ := h54_body (1 / 1000) C_3 (by norm_num) hC_3_pos
  obtain ⟨R_Dr_b2, _, h54_b2⟩ := h54_body (1 / 1000) (3 * C_3) (by norm_num) (by positivity)
  obtain ⟨d₀, _, h12_d⟩ := h12
  -- 2. Extract elementary asymptotic thresholds for rpow / log comparisons.
  let κ : ℝ := (999 / 1000 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 40) - 1
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith [prop21_contraction_const]
  obtain ⟨X_log48, _, hlog48⟩ := prop21_exists_log_le_rpow 1 (1 / 48) (by norm_num)
  obtain ⟨X_log60, _, hlog60⟩ := prop21_exists_log_le_rpow C_53 (1 / 60) (by norm_num)
  obtain ⟨X_log40, _, hlog40⟩ := prop21_exists_log_le_rpow (C_54 / κ) (1 / 40) (by norm_num)
  obtain ⟨X_pow120, _, hpow120⟩ := prop21_exists_const_le_rpow 36 (1 / 120) (by norm_num)
  obtain ⟨X_pow16, _, hpow16⟩ := prop21_exists_const_le_rpow 4 (1 / 16) (by norm_num)
  obtain ⟨X_pow40, _, hpow40⟩ := prop21_exists_const_le_rpow 2 (1 / 40) (by norm_num)
  -- 3. Choose a sufficiently large integer d_target and set Dstar = 64 * d_target.
  let B_real : ℝ :=
    max (max D₀_41 (max R_Dr_round (max D₀_53 (max R_Dr_b1 R_Dr_b2))))
      (max (max X_log48 X_log60) (max X_log40 (max X_pow120 (max X_pow16 X_pow40))))
  obtain ⟨d_target, hd_ge_d0, hd_ge_16, hd_ge_B⟩ :
      ∃ d : ℕ, d₀ ≤ d ∧ 16 ≤ d ∧ B_real ≤ (d : ℝ) :=
    ⟨max (max d₀ 16) (Nat.ceil B_real),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (Nat.le_ceil B_real) (by exact_mod_cast le_max_right _ _)⟩
  have hd_pos : (0 : ℝ) < (d_target : ℝ) := by exact_mod_cast (by omega : 0 < d_target)
  have hDstar_ge64 : 64 ≤ 64 * d_target := by omega
  have hDstar_ge100 : 100 ≤ 64 * d_target := by omega
  have hD0_eq : ((64 * d_target : ℕ) : ℝ) / 16 = 4 * (d_target : ℝ) := by push_cast; ring
  have hD0_ge_d : (d_target : ℝ) ≤ 4 * (d_target : ℝ) := by linarith
  have hD1_ge_d : (d_target : ℝ) ≤ 2 * (d_target : ℝ) := by linarith
  have hDstar_ge_d : (d_target : ℝ) ≤ ((64 * d_target : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d_target ≤ 64 * d_target)
  have hD0_pos : 0 < 4 * (d_target : ℝ) := by linarith
  have hD1_pos : 0 < 2 * (d_target : ℝ) := by linarith
  have hDstar_pos : (0 : ℝ) < ((64 * d_target : ℕ) : ℝ) := by linarith
  have hD0_ge2 : (2 : ℝ) ≤ 4 * (d_target : ℝ) := by
    have : (16 : ℝ) ≤ (d_target : ℝ) := by exact_mod_cast hd_ge_16
    linarith
  have hB_unp := max_le_iff.1 hd_ge_B
  have hB1 := hB_unp.1
  have hB2 := hB_unp.2
  simp only [max_le_iff] at hB1 hB2
  have hd_ge_D041 : D₀_41 ≤ ((64 * d_target : ℕ) : ℝ) := le_trans hB1.1 hDstar_ge_d
  have hd_ge_Rround : R_Dr_round * (3 : ℕ) ≤ ((64 * d_target : ℕ) : ℝ) / 3 := by
    push_cast; linarith [hB1.2.1]
  have hd_ge_D053 : D₀_53 ≤ 4 * (d_target : ℝ) := le_trans hB1.2.2.1 hD0_ge_d
  have hd_ge_Rb1 : R_Dr_b1 * (3 : ℕ) ≤ 4 * (d_target : ℝ) := by push_cast; linarith [hB1.2.2.2.1]
  have hd_ge_Rb2 : R_Dr_b2 * (2 : ℕ) ≤ 2 * (d_target : ℝ) := by push_cast; linarith [hB1.2.2.2.2]
  -- Verify all quantitative rpow inequalities at 64*d_target, 4*d_target, 2*d_target.
  let ρ : ℝ := (4 * (d_target : ℝ)) ^ (-(1 / 24 : ℝ))
  have hρ_lo : (4 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) ≤ ρ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hρ_hi : ρ ≤ (Real.log (4 * (d_target : ℝ))) ^ (-2 : ℤ) := by
    have hlog_pos : 0 < Real.log (4 * (d_target : ℝ)) := Real.log_pos (by linarith)
    have h1 := hlog48 (4 * (d_target : ℝ)) (le_trans hB2.1.1 hD0_ge_d)
    rw [one_mul] at h1
    have hsq : (Real.log (4 * (d_target : ℝ))) ^ 2 ≤ (4 * (d_target : ℝ)) ^ (1 / 24 : ℝ) := by
      have h2 := pow_le_pow_left₀ hlog_pos.le h1 2
      have hpow : ((4 * (d_target : ℝ)) ^ (1 / 48 : ℝ)) ^ (2 : ℕ) =
          (4 * (d_target : ℝ)) ^ (1 / 24 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD0_pos.le]; norm_num
      rwa [hpow] at h2
    dsimp only [ρ]
    rw [Real.rpow_neg hD0_pos.le, zpow_neg, zpow_two]
    exact inv_anti₀ (mul_pos hlog_pos hlog_pos) (by simpa [sq] using hsq)
  have h53_err_le :
      C_53 * ρ * Real.log (4 * (d_target : ℝ)) ≤ (4 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left (hlog60 (4 * (d_target : ℝ)) (le_trans hB2.1.2 hD0_ge_d))
      (Real.rpow_nonneg hD0_pos.le (-(1 / 24 : ℝ)))
    have hadd : (4 * (d_target : ℝ)) ^ (-(1 / 24 : ℝ)) * (4 * (d_target : ℝ)) ^ (1 / 60 : ℝ) =
        (4 * (d_target : ℝ)) ^ (-(1 / 40 : ℝ)) := by
      rw [← Real.rpow_add hD0_pos]; norm_num
    dsimp only [ρ]; linarith
  have hdeg_round_le : 18 * (4 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) ≤ ρ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hpow120 (4 * (d_target : ℝ)) (le_trans hB2.2.2.1 hD0_ge_d))
      (Real.rpow_nonneg hD0_pos.le (-(1 / 20 : ℝ)))
    have hadd : (4 * (d_target : ℝ)) ^ (-(1 / 20 : ℝ)) * (4 * (d_target : ℝ)) ^ (1 / 120 : ℝ) =
        (4 * (d_target : ℝ)) ^ (-(1 / 24 : ℝ)) := by
      rw [← Real.rpow_add hD0_pos]; norm_num
    dsimp only [ρ]; linarith
  have hDstar_16 : ((64 * d_target : ℕ) : ℝ) ^ (-(1 / 16 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hDstar_pos.le]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4)
      (hpow16 ((64 * d_target : ℕ) : ℝ) (le_trans hB2.2.2.2.1 hDstar_ge_d))
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hgamma_le_half : ∀ {D : ℝ}, 0 < D → X_pow40 ≤ D → D ^ (-(1 / 40 : ℝ)) ≤ 1 / 2 := by
    intro D hDpos hX
    rw [Real.rpow_neg hDpos.le]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) (hpow40 D hX)
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hbis_err_le : ∀ {D : ℝ}, 0 < D → X_log40 ≤ D →
      C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D ≤ κ * D ^ (-(1 / 40 : ℝ)) := by
    intro D hDpos hX
    have h2 : C_54 * Real.log D ≤ κ * D ^ (1 / 40 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hlog40 D hX) hκ_pos.le
      have hsimp : κ * (C_54 / κ * Real.log D) = C_54 * Real.log D := by field_simp [hκ_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hDpos.le (-(1 / 20 : ℝ)))
    have hadd : D ^ (-(1 / 20 : ℝ)) * D ^ (1 / 40 : ℝ) = D ^ (-(1 / 40 : ℝ)) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have hlhs : D ^ (-(1 / 20 : ℝ)) * (C_54 * Real.log D) =
        C_54 * D ^ (-(1 / 20 : ℝ)) * Real.log D := by ring
    have hrhs : D ^ (-(1 / 20 : ℝ)) * (κ * D ^ (1 / 40 : ℝ)) = κ * D ^ (-(1 / 40 : ℝ)) := by
      calc D ^ (-(1 / 20 : ℝ)) * (κ * D ^ (1 / 40 : ℝ))
          = κ * (D ^ (-(1 / 20 : ℝ)) * D ^ (1 / 40 : ℝ)) := by ring
        _ = κ * D ^ (-(1 / 40 : ℝ)) := by rw [hadd]
    linarith
  -- 4. Instantiate all six (M_g, T₀) pairs at the fixed degrees.
  obtain ⟨M_g_41, T₀_41, hMg41_pos, hT41_ge, h41_app⟩ := h41_D ((64 * d_target : ℕ) : ℝ) hd_ge_D041
  obtain ⟨M_g_round, T₀_round, _, _, h54_round_app⟩ :=
    h54_round (((64 * d_target : ℕ) : ℝ) / 3) 3 (by omega) hd_ge_Rround
  obtain ⟨M_g_53, T₀_53, _, _, h53_app⟩ := h53_D (4 * (d_target : ℝ)) ρ hd_ge_D053 hρ_lo hρ_hi
  obtain ⟨M_g_b1, T₀_b1, _, _, h54_b1_app⟩ := h54_b1 (4 * (d_target : ℝ)) 3 (by omega) hd_ge_Rb1
  obtain ⟨M_g_b2, T₀_b2, _, _, h54_b2_app⟩ := h54_b2 (2 * (d_target : ℝ)) 2 (by omega) hd_ge_Rb2
  obtain ⟨M_g_12, T₀_12, _, _, h12_app⟩ := h12_d d_target hd_ge_d0 (3 * (3 * C_3)) (by positivity)
  obtain ⟨M_g, hMg_pos, hMg_41, hMg_round, hMg_53, hMg_b1, hMg_b2, hMg_12⟩ :
      ∃ M : ℝ, 0 < M ∧ M_g_41 ≤ M ∧ M_g_round ≤ M ∧ M_g_53 ≤ M ∧
        M_g_b1 ≤ M ∧ M_g_b2 ≤ M ∧ M_g_12 ≤ M := by
    let M : ℝ := max M_g_41 (max M_g_round (max M_g_53 (max M_g_b1 (max M_g_b2 M_g_12))))
    have h : M ≤ M := le_rfl
    simp only [M, max_le_iff] at h
    exact ⟨M, lt_of_lt_of_le hMg41_pos h.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  obtain ⟨T₀, hT₀_ge2, hT₀_41, hT₀_round, hT₀_53, hT₀_b1, hT₀_b2, hT₀_12⟩ :
      ∃ T : ℝ, 2 ≤ T ∧ T₀_41 ≤ T ∧ T₀_round ≤ T ∧ T₀_53 ≤ T ∧
        T₀_b1 ≤ T ∧ T₀_b2 ≤ T ∧ T₀_12 ≤ T := by
    let Tm : ℝ := max T₀_41 (max T₀_round (max T₀_53 (max T₀_b1 (max T₀_b2 T₀_12))))
    have h : Tm ≤ Tm := le_rfl
    simp only [Tm, max_le_iff] at h
    exact ⟨Tm, le_trans hT41_ge h.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  refine ⟨64 * d_target, hDstar_ge64, M_g, T₀, hMg_pos, hT₀_ge2, ?_⟩
  -- 5. Execute Steps 1-2 to fix W, then call prop21_bisect_twice_and_finish for Steps 3-4.
  intro T hT V _ _ _ G _ L R _ _ bp hVcard hreg hcyc_G
  have hT_ge2 : 2 ≤ T := le_trans hT₀_ge2 hT
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hceil_le : ∀ {m : ℝ}, m ≤ M_g → Nat.ceil (m * Real.log T) ≤ Nat.ceil (M_g * Real.log T) :=
    fun hm => Nat.ceil_mono (mul_le_mul_of_nonneg_right hm hlogT_nn)
  obtain ⟨U, hUne, hJ_deg, hJ_P⟩ :=
    prop21_density_maximizer_cheeger G (64 * d_target) hDstar_ge64 T hT_ge2 hVcard hreg
  have : Nonempty U := hUne.to_subtype
  let J : SimpleGraph U := Spec.induceFinset G U
  let L_J : Set U := Spec.induceLeft L U
  let R_J : Set U := Spec.induceRight R U
  let bp_J : BlockPartition J L_J R_J 3 := bp.induce (U : Set V)
  have hcyc_J : bp_J.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) :=
    prop21_satisfiesCycleCond_induce (U : Set V) hcyc_G
  have hUcard : (Fintype.card U : ℝ) ≤ Real.exp T :=
    le_trans (by exact_mod_cast (by simpa using Finset.card_le_univ U : Fintype.card U ≤ Fintype.card V))
      hVcard
  let p : U → ℝ := fun x => (J.degree x : ℝ) / ((64 * d_target : ℕ) : ℝ)
  have hp_bounds : ∀ x : U, (1 / 3 : ℝ) ≤ p x ∧ p x ≤ 1 := fun x =>
    ⟨(le_div_iff₀ hDstar_pos).2 (by linarith [(hJ_deg x).1]),
      (div_le_one hDstar_pos).2 (hJ_deg x).2⟩
  have hJ_deg' : ∀ x : U, (1 / 3 : ℝ) * ((64 * d_target : ℕ) : ℝ) ≤ (J.degree x : ℝ) ∧
      (J.degree x : ℝ) ≤ 1 * ((64 * d_target : ℕ) : ℝ) := fun x =>
    ⟨by linarith [(hJ_deg x).1], by linarith [(hJ_deg x).2]⟩
  obtain ⟨S, hSne, hS_wdeg, hS_P, _⟩ :=
    h41_app T (le_trans hT₀_41 hT) J L_J R_J bp_J p ∅ hUcard
      (prop21_satisfiesCycleCond_mono (hceil_le hMg_41) hcyc_J)
      hJ_deg' hJ_P hp_bounds (by simp) (by simp)
  have : Nonempty S := hSne.to_subtype
  let H_S : SimpleGraph S := Spec.induceFinset J S
  let L_S : Set S := Spec.induceLeft L_J S
  let R_S : Set S := Spec.induceRight R_J S
  let bp_S : BlockPartition H_S L_S R_S 3 := bp_J.induce (S : Set U)
  have hcyc_S : bp_S.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) :=
    prop21_satisfiesCycleCond_induce (S : Set U) hcyc_J
  have hScard : (Fintype.card S : ℝ) ≤ Real.exp T :=
    le_trans (by exact_mod_cast (by simpa using Finset.card_le_univ S : Fintype.card S ≤ Fintype.card U))
      hUcard
  have hHS_deg_bounds : ∀ x : S,
      (((64 * d_target : ℕ) : ℝ) / 3) / 4 ≤ (H_S.degree x : ℝ) ∧
        (H_S.degree x : ℝ) ≤ 4 * (((64 * d_target : ℕ) : ℝ) / 3) := fun x => by
    have hle_Dstar : (H_S.degree x : ℝ) ≤ ((64 * d_target : ℕ) : ℝ) :=
      le_trans (by exact_mod_cast prop21_induceFinset_degree_le J S x) (hJ_deg x.1).2
    constructor
    · have h1 := (abs_le.1 (hS_wdeg x.1)).1
      have hlo_sum : (3 / 4 : ℝ) * (J.degree x.1 : ℝ) ≤
          ∑ y ∈ J.neighborFinset x.1 ∩ S, (1 : ℝ) / p y := by
        have hmul := mul_le_mul_of_nonneg_right hDstar_16 (Nat.cast_nonneg (α := ℝ) (J.degree x.1))
        linarith
      have hhi_sum : (∑ y ∈ J.neighborFinset x.1 ∩ S, (1 : ℝ) / p y) ≤ 3 * (H_S.degree x : ℝ) := by
        calc (∑ y ∈ J.neighborFinset x.1 ∩ S, (1 : ℝ) / p y)
            ≤ ∑ _y ∈ J.neighborFinset x.1 ∩ S, (3 : ℝ) :=
              Finset.sum_le_sum fun y _ =>
                (div_le_iff₀ (by linarith [(hp_bounds y).1])).2 (by linarith [(hp_bounds y).1])
          _ = 3 * (H_S.degree x : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm, prop21_induceFinset_degree]
      linarith [(hJ_deg x.1).1]
    · linarith
  let w : S → S → ℝ := fun u v => if H_S.Adj u v then 1 / (16 * p u.1 * p v.1) else 0
  have hw_symm : ∀ u v : S, w u v = w v u := fun u v => by
    dsimp only [w]
    by_cases h : H_S.Adj u v
    · simp only [h, h.symm, ↓reduceIte]; ring
    · have h' : ¬ H_S.Adj v u := fun hv => h hv.symm
      simp [h, h']
  have hw_range : ∀ u v : S, H_S.Adj u v → (1 / 16 : ℝ) ≤ w u v ∧ w u v ≤ 9 / 16 := fun u v huv => by
    dsimp only [w]; simp only [huv, ↓reduceIte]
    have hpu := hp_bounds u.1
    have hpv := hp_bounds v.1
    have hden_pos : 0 < 16 * p u.1 * p v.1 := by nlinarith only [hpu.1, hpv.1]
    exact ⟨(div_le_div_iff₀ (by norm_num) hden_pos).2 (by nlinarith only [hpu.1, hpu.2, hpv.1, hpv.2]),
      (div_le_div_iff₀ hden_pos (by norm_num)).2 (by nlinarith only [hpu.1, hpu.2, hpv.1, hpv.2])⟩
  have hw_deg : ∀ x : S,
      |(∑ y ∈ H_S.neighborFinset x, w x y) - ((64 * d_target : ℕ) : ℝ) / 16| ≤
        ((64 * d_target : ℕ) : ℝ) ^ (-(1 / 16 : ℝ)) * (((64 * d_target : ℕ) : ℝ) / 16) := fun x => by
    have hsum :
        (∑ y ∈ H_S.neighborFinset x, w x y) =
          (1 / (16 * p x.1)) * ∑ y ∈ J.neighborFinset x.1 ∩ S, (1 : ℝ) / p y := by
      have h1 :
          (∑ y ∈ H_S.neighborFinset x, w x y) =
            ∑ y ∈ H_S.neighborFinset x, (1 / (16 * p x.1)) * ((1 : ℝ) / p y.1) :=
        Finset.sum_congr rfl fun y hy => by
          dsimp only [w]; simp only [(H_S.mem_neighborFinset x y).1 hy, ↓reduceIte]; ring
      rw [h1, ← Finset.mul_sum, prop21_sum_induceFinset_neighbor J S x (fun y => (1 : ℝ) / p y)]
    have hpx_pos : 0 < p x.1 := by linarith [(hp_bounds x.1).1]
    have hdj_eq : (1 / (16 * p x.1)) * (J.degree x.1 : ℝ) = ((64 * d_target : ℕ) : ℝ) / 16 := by
      have hdj_pos : (0 : ℝ) < (J.degree x.1 : ℝ) := by linarith [(hJ_deg x.1).1]
      dsimp only [p]; field_simp [hdj_pos.ne', hDstar_pos.ne']
    rw [hsum, show (1 / (16 * p x.1)) * (∑ y ∈ J.neighborFinset x.1 ∩ S, (1 : ℝ) / p y) -
        ((64 * d_target : ℕ) : ℝ) / 16 = (1 / (16 * p x.1)) *
        ((∑ y ∈ J.neighborFinset x.1 ∩ S, (1 : ℝ) / p y) - (J.degree x.1 : ℝ)) by
          rw [mul_sub, hdj_eq],
      abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (16 * p x.1) by positivity)]
    calc (1 / (16 * p x.1)) *
            |(∑ y ∈ J.neighborFinset x.1 ∩ S, (1 : ℝ) / p y) - (J.degree x.1 : ℝ)|
        ≤ (1 / (16 * p x.1)) *
            (((64 * d_target : ℕ) : ℝ) ^ (-(1 / 16 : ℝ)) * (J.degree x.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hS_wdeg x.1) (by positivity)
      _ = ((64 * d_target : ℕ) : ℝ) ^ (-(1 / 16 : ℝ)) *
            ((1 / (16 * p x.1)) * (J.degree x.1 : ℝ)) := by ring
      _ = ((64 * d_target : ℕ) : ℝ) ^ (-(1 / 16 : ℝ)) * (((64 * d_target : ℕ) : ℝ) / 16) := by
          rw [hdj_eq]
  have hsign_round : ∀ (F : SimpleGraph S) [DecidableRel F.Adj], F ≤ H_S →
      ∃ σ : S → S → ℝ,
        (∀ u v, σ u v = σ v u) ∧
        (∀ u v, F.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
        (∀ u v, ¬ F.Adj u v → σ u v = 0) ∧
        (∀ x, |∑ y ∈ H_S.neighborFinset x, σ x y| ≤
          (((64 * d_target : ℕ) : ℝ) / 3) ^ (-(1 / 20 : ℝ)) * (H_S.degree x : ℝ)) ∧
        (∀ f : S → ℝ,
          |(1 / 2 : ℝ) * ∑ x : S, ∑ y ∈ H_S.neighborFinset x, σ x y * (f x - f y) ^ 2| ≤
            (1 / 100 : ℝ) * dirichletEnergy H_S f) := fun F _ hFH => by
    obtain ⟨σ, h1, h2, h3, _, h5, h6, _⟩ :=
      h54_round_app T (le_trans hT₀_round hT) H_S L_S R_S bp_S F hFH hScard
        (prop21_satisfiesCycleCond_mono (hceil_le hMg_round) hcyc_S) hS_P hHS_deg_bounds
    exact ⟨σ, h1, h2, h3, h5, h6⟩
  obtain ⟨H_0, _, hH0_le, hH0_P, hH0_deg⟩ :=
    prop21_round_weights_to_subgraph H_S (64 * d_target) hDstar_ge100 C_1 T hC_1_pos hS_P
      (fun x => le_trans (by exact_mod_cast prop21_induceFinset_degree_le J S x) (hJ_deg x.1).2)
      w hw_symm hw_range hw_deg hsign_round
  let bp_0 : BlockPartition H_0 L_S R_S 3 := bp_S.ofSubgraph hH0_le
  have hcyc_0 : bp_0.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) :=
    BlockPartition.SatisfiesCycleCond.ofSubgraph hH0_le hcyc_S
  have hH0_reg : ∀ x : S, |(H_0.degree x : ℝ) / (4 * (d_target : ℝ)) - 1| ≤ ρ / 2 := fun x => by
    have h1 := hH0_deg x
    rw [hD0_eq] at h1
    exact le_trans h1 hdeg_round_le
  obtain ⟨W, hWne, hW_P, hW_B_raw, _, _, _⟩ :=
    h53_app T (le_trans hT₀_53 hT) H_0 L_S R_S bp_0 ∅ hScard
      (prop21_satisfiesCycleCond_mono (hceil_le hMg_53) hcyc_0)
      hH0_P hH0_reg (by simp) (by simp)
  have : Nonempty W := hWne.to_subtype
  have hWcard : (Fintype.card W : ℝ) ≤ Real.exp T :=
    le_trans (by exact_mod_cast (by simpa using Finset.card_le_univ W : Fintype.card W ≤ Fintype.card S))
      hScard
  have h2_H1 : HasTwoEdgeDisjointCycles (Spec.induceFinset H_0 W) :=
    prop21_bisect_twice_and_finish (Spec.induceFinset H_0 W) (Spec.induceLeft L_S W)
      (Spec.induceRight R_S W) (bp_0.induce (W : Set S)) d_target hd_pos C_3 C_54 T hC_3_pos
      M_g M_g_b1 M_g_b2 M_g_12 hMg_b1 hMg_b2 hMg_12 hlogT_nn hWcard
      (prop21_satisfiesCycleCond_induce (W : Set S) hcyc_0)
      hW_P (hW_B_raw.mono_gamma h53_err_le)
      (hgamma_le_half hD0_pos (le_trans hB2.2.2.2.2 hD0_ge_d))
      (hgamma_le_half hD1_pos (le_trans hB2.2.2.2.2 hD1_ge_d))
      (hbis_err_le hD0_pos (le_trans hB2.2.1 hD0_ge_d))
      (hbis_err_le hD1_pos (le_trans hB2.2.1 hD1_ge_d))
      (fun H _ bp' F _ => h54_b1_app T (le_trans hT₀_b1 hT) H (Spec.induceLeft L_S W)
        (Spec.induceRight R_S W) bp' F)
      (fun H _ bp' F _ => h54_b2_app T (le_trans hT₀_b2 hT) H (Spec.induceLeft L_S W)
        (Spec.induceRight R_S W) bp' F)
      (fun H _ => h12_app T (le_trans hT₀_12 hT) H (Spec.induceLeft L_S W) (Spec.induceRight R_S W))
  exact (((h2_H1.of_induce).mono hH0_le).of_induce).of_induce

end Conjectures.Erdos.P585
