import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.SpectralFoundations
import Conjectures.Erdos.P585.Sec45Trails
import Conjectures.Erdos.P585.Lemma54Trails

/-!
# Section 5 Lemma 5.4 (Part 2): Signed Adjacency Spectral Norm (Event 1)

Proves `event1_spectral_norm_prob_lt`: under the independent trail-coin distribution
`FinProbSpace.pi (fun _ => fairCoin54)`, with failure probability `< 1/4`, the signed
adjacency matrix `ts.σ ω` has spectral norm at most `xi * D`, via `small_set_discrepancy54`,
Hoeffding + tree-traversal union bound, connected-component Cauchy-Schwarz, and
`SpectralFoundations.bilu_linial_converse`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 2: Elementary Numeric and Product-Coin Helpers -/

/-- Fair `±1` coin probability space on `Bool`. -/
noncomputable def fairCoin54 : FinProbSpace Bool :=
  FinProbSpace.bernoulli (1 / 2) (by norm_num) (by norm_num)

lemma fairCoin54_expect_sign :
    fairCoin54.expect (fun b : Bool => if b then (1 : ℝ) else -1) = 0 := by
  simp [fairCoin54, FinProbSpace.expect, FinProbSpace.bernoulli]
  norm_num

lemma fairCoin54_expect_pos_ind (s : ℝ) (hs : s = 1 ∨ s = -1) :
    fairCoin54.expect (fun b : Bool =>
      if (if b then (1 : ℝ) else -1) * s = 1 then (1 : ℝ) else 0) = 1 / 2 := by
  rcases hs with rfl | rfl <;>
    simp [fairCoin54, FinProbSpace.expect, FinProbSpace.bernoulli] <;> norm_num

/-- Elementary inequality `1 + log x <= 2 * √x` for all `x >= 1`. -/
private lemma one_add_log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have h1 : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx_pos.le).symm
    conv_lhs => rw [h1, Real.log_pow]
    ring
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

/-- Elementary inequality `log x <= 5 * x^(1/5)` for all `x > 0`. -/
private lemma log_le_five_rpow_one_fifth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 5 * x ^ ((1 : ℝ) / 5) := by
  have h1 : Real.log (x ^ ((1 : ℝ) / 5)) ≤ x ^ ((1 : ℝ) / 5) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- Geometric tail bound `∑ s ∈ Finset.Icc a b, (1/2 : ℝ)^s <= 2 * (1/2 : ℝ)^a`. -/
private lemma sum_Icc_half_pow_le (a b : ℕ) :
    ∑ s ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ s ≤ 2 * (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ']
        simp only [pow_zero]
        have hhalf : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
        rw [hhalf]
        linarith
    have hbij : ∑ s ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ s =
        (1 / 2 : ℝ) ^ a * ∑ k ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ => s - a) ?_ ?_ ?_ ?_
      · intro s hs
        have h := Finset.mem_Icc.mp hs
        exact Finset.mem_range.mpr (by omega)
      · intro s₁ hs₁ s₂ hs₂ h
        have h1 := (Finset.mem_Icc.mp hs₁).1
        have h2 := (Finset.mem_Icc.mp hs₂).1
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs
        have h1 := (Finset.mem_Icc.mp hs).1
        rw [← pow_add, Nat.add_sub_of_le h1]
    rw [hbij]
    have h1 := hsum (b + 1 - a)
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
    nlinarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

/-- For `T >= 4` and `2 * Real.exp (-(T + 4)) < 1 / 4`. -/
lemma two_mul_exp_neg_lt_quarter {T : ℝ} (hT : 4 ≤ T) :
    2 * Real.exp (-(T + 4)) < 1 / 4 := by
  have hexp : (9 : ℝ) ≤ Real.exp (T + 4) := by
    have h1 := Real.add_one_le_exp (T + 4)
    linarith
  have hpos : 0 < Real.exp (T + 4) := Real.exp_pos _
  rw [Real.exp_neg]
  have hinv : (Real.exp (T + 4))⁻¹ ≤ 1 / 9 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hexp
  linarith


/-! ## Section 3: Event 1 — Hoeffding, Connected Components, and Bilu-Linial Spectral Norm -/

/-- Lift a walk in `H.induce A` whose vertices all lie in `B` to `H.induce B`. -/
private def walkLiftComp54 {V : Type*} {H : SimpleGraph V} {A B : Set V} :
    ∀ {u v : A} (q : (H.induce A).Walk u v) (hmem : ∀ z ∈ q.support, z.1 ∈ B),
      (H.induce B).Walk ⟨u.1, hmem u (SimpleGraph.Walk.start_mem_support q)⟩
        ⟨v.1, hmem v (SimpleGraph.Walk.end_mem_support q)⟩
  | _, _, .nil, _ => .nil
  | x, _, @SimpleGraph.Walk.cons _ _ _ y _ hadj q', hmem =>
    .cons
      (show (H.induce B).Adj
        ⟨x.1, hmem x (SimpleGraph.Walk.start_mem_support (.cons hadj q'))⟩
        ⟨y.1, hmem y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))⟩
        from hadj)
      (walkLiftComp54 q' (fun z hz => hmem z (List.mem_cons_of_mem _ hz)))

/-- Reduction of disjoint-subset cut discrepancy to connected disjoint subsets via
connected component decomposition and Cauchy-Schwarz. -/
private lemma discrepancy_of_connected54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : V → V → ℝ) (hA_supp : ∀ u v, ¬ H.Adj u v → A u v = 0)
    {α : ℝ} (hα : 0 ≤ α)
    (hconn_disc : ∀ U W : Finset V, Disjoint U W →
      (H.induce ((U ∪ W : Finset V) : Set V)).Connected →
      |∑ u ∈ U, ∑ v ∈ W, A u v| ≤ α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)))
    (U W : Finset V) (hdisj : Disjoint U W) :
    |∑ u ∈ U, ∑ v ∈ W, A u v| ≤ α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) := by
  classical
  let S : Finset V := U ∪ W
  let GS : SimpleGraph S := H.induce (S : Set V)
  let Wc : GS.ConnectedComponent → Finset V := fun c =>
    S.filter (fun v => ∃ hv : v ∈ S, GS.connectedComponentMk ⟨v, hv⟩ = c)
  let Uc : GS.ConnectedComponent → Finset V := fun c => U ∩ Wc c
  let Vc : GS.ConnectedComponent → Finset V := fun c => W ∩ Wc c
  have hWc_sub : ∀ c, Wc c ⊆ S := fun c => Finset.filter_subset _ _
  have hWc_ne : ∀ c, (Wc c).Nonempty := by
    intro c
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep c
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, rfl⟩⟩
  have hWc_disj : ((Finset.univ : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint Wc := by
    intro c₁ _ c₂ _ hne
    show Disjoint (Wc c₁) (Wc c₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hv₂
    exact hne (h1.symm.trans h2)
  have hWc_union : Finset.univ.biUnion Wc = S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Wc, Finset.mem_filter]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv; exact ⟨GS.connectedComponentMk ⟨v, hv⟩, hv, hv, rfl⟩
  have hUc_disj : ((Finset.univ : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint Uc := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact (hWc_disj hc₁ hc₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hVc_disj : ((Finset.univ : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint Vc := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact (hWc_disj hc₁ hc₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hUc_union : Finset.univ.biUnion Uc = U := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Uc, Finset.mem_inter]
    constructor
    · rintro ⟨_, hvU, _⟩; exact hvU
    · intro hvU
      have hvS : v ∈ S := Finset.mem_union_left W hvU
      exact ⟨GS.connectedComponentMk ⟨v, hvS⟩, hvU, Finset.mem_filter.mpr ⟨hvS, hvS, rfl⟩⟩
  have hVc_union : Finset.univ.biUnion Vc = W := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Vc, Finset.mem_inter]
    constructor
    · rintro ⟨_, hvW, _⟩; exact hvW
    · intro hvW
      have hvS : v ∈ S := Finset.mem_union_right U hvW
      exact ⟨GS.connectedComponentMk ⟨v, hvS⟩, hvW, Finset.mem_filter.mpr ⟨hvS, hvS, rfl⟩⟩
  have hUVc_eq : ∀ c, Uc c ∪ Vc c = Wc c := by
    intro c
    ext v
    simp only [Uc, Vc, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
    · intro hv
      rcases Finset.mem_union.mp (hWc_sub c hv) with hvU | hvW
      · exact Or.inl ⟨hvU, hv⟩
      · exact Or.inr ⟨hvW, hv⟩
  have hWc_conn : ∀ c, (H.induce (Wc c : Set V)).Connected := by
    intro c
    have hne : Nonempty (Wc c) := Finset.Nonempty.coe_sort (hWc_ne c)
    refine ⟨fun u v => ?_⟩
    obtain ⟨huS, huS', hcu⟩ := Finset.mem_filter.mp u.2
    obtain ⟨hvS, hvS', hcv⟩ := Finset.mem_filter.mp v.2
    obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hcu.trans hcv.symm)
    have hq_mem : ∀ z ∈ q.support, z.1 ∈ (Wc c : Set V) := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨z.2, z.2, ?_⟩
      have hz_reach : GS.Reachable ⟨u.1, huS'⟩ z := ⟨q.takeUntil z hz⟩
      rw [← hcu]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hz_reach).symm
    exact ⟨walkLiftComp54 q hq_mem⟩
  have hcross_zero : ∀ c₁ c₂ : GS.ConnectedComponent, c₁ ≠ c₂ →
      ∀ u ∈ Uc c₁, ∀ v ∈ Vc c₂, A u v = 0 := by
    intro c₁ c₂ hne u hu v hv
    apply hA_supp u v
    intro hadj
    obtain ⟨_, huS, hc₁⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hu).2
    obtain ⟨_, hvS, hc₂⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hv).2
    have hreach : GS.Reachable ⟨u, huS⟩ ⟨v, hvS⟩ :=
      (show GS.Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj).reachable
    exact hne (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hc₂))
  have hsum_split :
      ∑ u ∈ U, ∑ v ∈ W, A u v = ∑ c : GS.ConnectedComponent, ∑ u ∈ Uc c, ∑ v ∈ Vc c, A u v := by
    rw [← hUc_union, Finset.sum_biUnion hUc_disj]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [← hVc_union]
    have hinner : ∀ u ∈ Uc c₁, ∑ v ∈ Finset.univ.biUnion Vc, A u v = ∑ v ∈ Vc c₁, A u v := by
      intro u hu
      rw [Finset.sum_biUnion hVc_disj]
      rw [Finset.sum_eq_single c₁]
      · intro c₂ _ hne
        exact Finset.sum_eq_zero fun v hv => hcross_zero c₁ c₂ hne.symm u hu v hv
      · intro h; exact absurd (Finset.mem_univ c₁) h
    exact Finset.sum_congr rfl hinner
  have hU_card : ∑ c : GS.ConnectedComponent, ((Uc c).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_biUnion hUc_disj, hUc_union])
  have hV_card : ∑ c : GS.ConnectedComponent, ((Vc c).card : ℝ) = (W.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_biUnion hVc_disj, hVc_union])
  have hcs_sum :
      ∑ c : GS.ConnectedComponent, Real.sqrt (((Uc c).card : ℝ) * ((Vc c).card : ℝ)) ≤
        Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset GS.ConnectedComponent)
      (fun c => Real.sqrt ((Uc c).card : ℝ)) (fun c => Real.sqrt ((Vc c).card : ℝ))
    have hrew_l : ∑ c : GS.ConnectedComponent,
        Real.sqrt ((Uc c).card : ℝ) * Real.sqrt ((Vc c).card : ℝ) =
        ∑ c : GS.ConnectedComponent, Real.sqrt (((Uc c).card : ℝ) * ((Vc c).card : ℝ)) :=
      Finset.sum_congr rfl fun c _ =>
        (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
    have hrew_r1 : ∑ c : GS.ConnectedComponent, Real.sqrt ((Uc c).card : ℝ) ^ 2 = (U.card : ℝ) := by
      calc ∑ c : GS.ConnectedComponent, Real.sqrt ((Uc c).card : ℝ) ^ 2
          = ∑ c : GS.ConnectedComponent, ((Uc c).card : ℝ) :=
            Finset.sum_congr rfl fun c _ => Real.sq_sqrt (Nat.cast_nonneg _)
        _ = (U.card : ℝ) := hU_card
    have hrew_r2 : ∑ c : GS.ConnectedComponent, Real.sqrt ((Vc c).card : ℝ) ^ 2 = (W.card : ℝ) := by
      calc ∑ c : GS.ConnectedComponent, Real.sqrt ((Vc c).card : ℝ) ^ 2
          = ∑ c : GS.ConnectedComponent, ((Vc c).card : ℝ) :=
            Finset.sum_congr rfl fun c _ => Real.sq_sqrt (Nat.cast_nonneg _)
        _ = (W.card : ℝ) := hV_card
    rw [hrew_l, hrew_r1, hrew_r2] at hcs
    have hlhs_nn : 0 ≤ ∑ c : GS.ConnectedComponent,
        Real.sqrt (((Uc c).card : ℝ) * ((Vc c).card : ℝ)) :=
      Finset.sum_nonneg fun c _ => Real.sqrt_nonneg _
    have hrhs_sq : (Real.sqrt ((U.card : ℝ) * (W.card : ℝ))) ^ 2 = (U.card : ℝ) * (W.card : ℝ) :=
      Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg ((∑ c : GS.ConnectedComponent,
        Real.sqrt (((Uc c).card : ℝ) * ((Vc c).card : ℝ))) -
        Real.sqrt ((U.card : ℝ) * (W.card : ℝ))), Real.sqrt_nonneg ((U.card : ℝ) * (W.card : ℝ))]
  rw [hsum_split]
  calc |∑ c : GS.ConnectedComponent, ∑ u ∈ Uc c, ∑ v ∈ Vc c, A u v|
      ≤ ∑ c : GS.ConnectedComponent, |∑ u ∈ Uc c, ∑ v ∈ Vc c, A u v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : GS.ConnectedComponent,
          α * Real.sqrt (((Uc c).card : ℝ) * ((Vc c).card : ℝ)) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hdisj_c : Disjoint (Uc c) (Vc c) :=
          hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
        have hconn_c : (H.induce ((Uc c ∪ Vc c : Finset V) : Set V)).Connected := by
          rw [hUVc_eq c]; exact hWc_conn c
        exact hconn_disc (Uc c) (Vc c) hdisj_c hconn_c
    _ = α * ∑ c : GS.ConnectedComponent,
          Real.sqrt (((Uc c).card : ℝ) * ((Vc c).card : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) := mul_le_mul_of_nonneg_left hcs_sum hα

/-- Per-pair Hoeffding tail bound for a disjoint pair `(U, W)` under the independent trail coins. -/
private lemma hoeffding_pair_tail54 {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    (bp : BlockPartition H L R r)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFH : F ≤ H)
    {L_tr : ℕ} (hL_tr : 1 ≤ L_tr)
    (ts : TrailSigning54 H L R bp F L_tr)
    {D α : ℝ} (hD : 0 < D) (hα_ge : D ^ ((3 : ℝ) / 4) ≤ α)
    (hdeg : ∀ x : V, (H.degree x : ℝ) ≤ 4 * D)
    (U W : Finset V) (hdisj : Disjoint U W) :
    let P := FinProbSpace.pi (fun _ : Fin ts.k => fairCoin54)
    P.prob (Finset.univ.filter (fun ω : Fin ts.k → Bool =>
      α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) < |∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v|)) ≤
      2 * Real.exp (-Real.sqrt D * ((U.card + W.card : ℕ) : ℝ) / (160 * (L_tr : ℝ))) := by
  classical
  intro P
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hD _) hα_ge
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  let E := BipEdge F Lf Rf
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
  -- Express `∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v` as a linear combination of trail coins `∑ t, coin ω t * coeff t`.
  let cross : E → Prop := fun e => (e.1.1 ∈ U ∧ e.1.2 ∈ W) ∨ (e.1.1 ∈ W ∧ e.1.2 ∈ U)
  let coeff : Fin ts.k → ℝ := fun t =>
    ∑ e ∈ Finset.univ.filter (fun e : E => ts.trailId e = t ∧ cross e), ts.baseSign e
  have hsum_eq : ∀ ω : Fin ts.k → Bool,
      ∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v =
        ∑ t : Fin ts.k, (if ω t then (1 : ℝ) else -1) * coeff t := by
    intro ω
    have h1 : ∑ t : Fin ts.k, (if ω t then (1 : ℝ) else -1) * coeff t =
        ∑ e ∈ Finset.univ.filter cross, ts.σ ω e.1.1 e.1.2 := by
      have hfib : (Finset.univ.filter cross).sum (fun e : E => ts.σ ω e.1.1 e.1.2) =
          ∑ t : Fin ts.k, ∑ e ∈ (Finset.univ.filter cross).filter (fun e : E => ts.trailId e = t),
            ts.σ ω e.1.1 e.1.2 :=
        (Finset.sum_fiberwise_of_maps_to (g := ts.trailId) (t := Finset.univ)
          (f := fun e : E => ts.σ ω e.1.1 e.1.2) (fun _ _ => Finset.mem_univ _)).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hfilt : (Finset.univ.filter cross).filter (fun e : E => ts.trailId e = t) =
          Finset.univ.filter (fun e : E => ts.trailId e = t ∧ cross e) := by
        ext e; simp [and_comm]
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [ts.σ_edge_eq ω e, (Finset.mem_filter.mp he).2.1]
    rw [h1]
    -- Biject cross edges of `F` between `U` and `W` with `(U × W).filter (fun p => F.Adj p.1 p.2)`.
    have hprod : ∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v =
        ∑ p ∈ (U ×ˢ W).filter (fun p => F.Adj p.1 p.2), ts.σ ω p.1 p.2 := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      have hnotF : ¬ F.Adj p.1 p.2 := fun hF => hp (Finset.mem_filter.mpr ⟨‹_›, hF⟩)
      exact ts.σ_off_F ω p.1 p.2 hnotF
    rw [hprod]
    symm
    refine Finset.sum_bij (fun e he =>
        if e.1.1 ∈ U then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_ ?_ ?_ ?_
    · intro e he
      have hc : cross e := (Finset.mem_filter.mp he).2
      by_cases h1U : e.1.1 ∈ U
      · have h2W : e.1.2 ∈ W := by
          rcases hc with ⟨_, hW⟩ | ⟨hW, _⟩
          · exact hW
          · exact False.elim (Finset.disjoint_left.mp hdisj h1U hW)
        simp only [h1U, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1U, h2W⟩, e.2.2.2⟩
      · have h1W : e.1.1 ∈ W ∧ e.1.2 ∈ U := hc.resolve_left (fun h => h1U h.1)
        simp only [h1U, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1W.2, h1W.1⟩, e.2.2.2.symm⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hc₁ : cross e₁ := (Finset.mem_filter.mp he₁).2
      have hc₂ : cross e₂ := (Finset.mem_filter.mp he₂).2
      by_cases h1 : e₁.1.1 ∈ U <;> by_cases h2 : e₂.1.1 ∈ U
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        apply Subtype.ext; exact Prod.ext heq.1 heq.2
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        exact False.elim (Finset.disjoint_left.mp hLR_disj e₁.2.1 (heq.1 ▸ e₂.2.2.1))
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        exact False.elim (Finset.disjoint_left.mp hLR_disj e₂.2.1 (heq.1.symm ▸ e₁.2.2.1))
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
        apply Subtype.ext; exact Prod.ext heq.2 heq.1
    · intro p hp
      obtain ⟨hpUW, hpF⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpU, hpW⟩ := Finset.mem_product.mp hpUW
      rcases bp.bipartite.edges_between (hFH hpF) with ⟨hL, hR⟩ | ⟨hR, hL⟩
      · let e : E := ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, hpF⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hpU, hpW⟩⟩, ?_⟩
        simp [e, hpU]
      · let e : E := ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, hpF.symm⟩
        have hnotU : p.2 ∉ U := Finset.disjoint_right.mp hdisj hpW
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hpW, hpU⟩⟩, ?_⟩
        simp [e, hnotU]
    · intro e _
      by_cases h1 : e.1.1 ∈ U
      · simp [h1]
      · simp [h1, ts.σ_symm]
  -- Bounds on `|coeff t|` and `∑ t, |coeff t|`.
  have hcoeff_le : ∀ t : Fin ts.k, |coeff t| ≤ 10 * (L_tr : ℝ) := by
    intro t
    calc |coeff t|
        ≤ ∑ e ∈ Finset.univ.filter (fun e : E => ts.trailId e = t ∧ cross e), |ts.baseSign e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ((Finset.univ.filter (fun e : E => ts.trailId e = t ∧ cross e)).card : ℝ) := by
          have hunit : ∀ e : E, |ts.baseSign e| = 1 := fun e => by
            rcases ts.baseSign_unit e with h | h <;> simp [h]
          simp [hunit]
      _ ≤ ((Finset.univ.filter (fun e : E => ts.trailId e = t)).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun e he => ?_)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
      _ ≤ 10 * (L_tr : ℝ) := by exact_mod_cast ts.trail_card_le t
  have hcross_card_U : ((Finset.univ.filter cross).card : ℝ) ≤ 4 * D * (U.card : ℝ) := by
    have hsub : (Finset.univ.filter cross).card ≤ ∑ u ∈ U, (H.neighborFinset u).card := by
      have hinj : (Finset.univ.filter cross).card ≤
          (U.biUnion (fun u => (H.neighborFinset u).image (fun v => (u, v)))).card := by
        refine Finset.card_le_card_of_injOn
          (fun e : E => if e.1.1 ∈ U then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_ ?_
        · intro e he
          have hc : cross e := (Finset.mem_filter.mp he).2
          by_cases h1 : e.1.1 ∈ U
          · simp only [h1, ↓reduceIte, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
            exact ⟨e.1.1, h1, e.1.2, (SimpleGraph.mem_neighborFinset H _ _).mpr (hFH e.2.2.2), rfl⟩
          · have h2 := hc.resolve_left (fun h => h1 h.1)
            simp only [h1, ↓reduceIte, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
            exact ⟨e.1.2, h2.2, e.1.1,
              (SimpleGraph.mem_neighborFinset H _ _).mpr (hFH e.2.2.2.symm), rfl⟩
        · intro e₁ he₁ e₂ he₂ heq
          by_cases h1 : e₁.1.1 ∈ U <;> by_cases h2 : e₂.1.1 ∈ U
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            apply Subtype.ext; exact Prod.ext heq.1 heq.2
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact False.elim (Finset.disjoint_left.mp hLR_disj e₁.2.1 (heq.1 ▸ e₂.2.2.1))
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact False.elim (Finset.disjoint_left.mp hLR_disj e₂.2.1 (heq.1.symm ▸ e₁.2.2.1))
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            apply Subtype.ext; exact Prod.ext heq.2 heq.1
      calc (Finset.univ.filter cross).card
          ≤ (U.biUnion (fun u => (H.neighborFinset u).image (fun v => (u, v)))).card := hinj
        _ ≤ ∑ u ∈ U, ((H.neighborFinset u).image (fun v => (u, v))).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ U, (H.neighborFinset u).card := Finset.sum_le_sum fun u _ => Finset.card_image_le
    calc ((Finset.univ.filter cross).card : ℝ)
        ≤ ∑ u ∈ U, ((H.neighborFinset u).card : ℝ) := by exact_mod_cast hsub
      _ = ∑ u ∈ U, (H.degree u : ℝ) := by simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ _u ∈ U, (4 * D) := Finset.sum_le_sum fun u _ => hdeg u
      _ = 4 * D * (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcross_card_W : ((Finset.univ.filter cross).card : ℝ) ≤ 4 * D * (W.card : ℝ) := by
    have hsub : (Finset.univ.filter cross).card ≤ ∑ w ∈ W, (H.neighborFinset w).card := by
      have hinj : (Finset.univ.filter cross).card ≤
          (W.biUnion (fun w => (H.neighborFinset w).image (fun v => (w, v)))).card := by
        refine Finset.card_le_card_of_injOn
          (fun e : E => if e.1.1 ∈ W then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_ ?_
        · intro e he
          have hc : cross e := (Finset.mem_filter.mp he).2
          by_cases h1 : e.1.1 ∈ W
          · simp only [h1, ↓reduceIte, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
            exact ⟨e.1.1, h1, e.1.2, (SimpleGraph.mem_neighborFinset H _ _).mpr (hFH e.2.2.2), rfl⟩
          · have h2 := hc.resolve_right (fun h => h1 h.1)
            simp only [h1, ↓reduceIte, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
            exact ⟨e.1.2, h2.2, e.1.1,
              (SimpleGraph.mem_neighborFinset H _ _).mpr (hFH e.2.2.2.symm), rfl⟩
        · intro e₁ he₁ e₂ he₂ heq
          by_cases h1 : e₁.1.1 ∈ W <;> by_cases h2 : e₂.1.1 ∈ W
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            apply Subtype.ext; exact Prod.ext heq.1 heq.2
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact False.elim (Finset.disjoint_left.mp hLR_disj e₁.2.1 (heq.1 ▸ e₂.2.2.1))
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            exact False.elim (Finset.disjoint_left.mp hLR_disj e₂.2.1 (heq.1.symm ▸ e₁.2.2.1))
          · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
            apply Subtype.ext; exact Prod.ext heq.2 heq.1
      calc (Finset.univ.filter cross).card
          ≤ (W.biUnion (fun w => (H.neighborFinset w).image (fun v => (w, v)))).card := hinj
        _ ≤ ∑ w ∈ W, ((H.neighborFinset w).image (fun v => (w, v))).card := Finset.card_biUnion_le
        _ ≤ ∑ w ∈ W, (H.neighborFinset w).card := Finset.sum_le_sum fun w _ => Finset.card_image_le
    calc ((Finset.univ.filter cross).card : ℝ)
        ≤ ∑ w ∈ W, ((H.neighborFinset w).card : ℝ) := by exact_mod_cast hsub
      _ = ∑ w ∈ W, (H.degree w : ℝ) := by simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ _w ∈ W, (4 * D) := Finset.sum_le_sum fun w _ => hdeg w
      _ = 4 * D * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_abs_coeff : ∑ t : Fin ts.k, |coeff t| ≤ 4 * D * min (U.card : ℝ) (W.card : ℝ) := by
    have hle_cross : ∑ t : Fin ts.k, |coeff t| ≤ ((Finset.univ.filter cross).card : ℝ) := by
      have hcard_split : ∑ t : Fin ts.k,
          ((Finset.univ.filter (fun e : E => ts.trailId e = t ∧ cross e)).card : ℝ) =
          ((Finset.univ.filter cross).card : ℝ) := by
        exact_mod_cast (by
          have h := Finset.card_eq_sum_card_fiberwise (f := ts.trailId)
            (s := Finset.univ.filter cross) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          rw [h]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1; ext e; simp [and_comm])
      rw [← hcard_split]
      refine Finset.sum_le_sum fun t _ => ?_
      calc |coeff t|
          ≤ ∑ e ∈ Finset.univ.filter (fun e : E => ts.trailId e = t ∧ cross e), |ts.baseSign e| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ((Finset.univ.filter (fun e : E => ts.trailId e = t ∧ cross e)).card : ℝ) := by
            have hunit : ∀ e : E, |ts.baseSign e| = 1 := fun e => by
              rcases ts.baseSign_unit e with h | h <;> simp [h]
            simp [hunit]
    have hmin : 4 * D * min (U.card : ℝ) (W.card : ℝ) =
        min (4 * D * (U.card : ℝ)) (4 * D * (W.card : ℝ)) := by
      rcases le_total (U.card : ℝ) (W.card : ℝ) with h | h
      · rw [min_eq_left h, min_eq_left (by nlinarith)]
      · rw [min_eq_right h, min_eq_right (by nlinarith)]
    rw [hmin]
    exact le_min (le_trans hle_cross hcross_card_U) (le_trans hle_cross hcross_card_W)
  -- Sum of squared Hoeffding ranges `∑ t, (2 * |coeff t|)^2 <= 160 * D * L_tr * min |U| |W|`.
  set Vsum : ℝ := ∑ t : Fin ts.k, (|coeff t| - -|coeff t|) ^ 2
  have hVsum_le : Vsum ≤ 160 * D * (L_tr : ℝ) * min (U.card : ℝ) (W.card : ℝ) := by
    calc Vsum = ∑ t : Fin ts.k, 4 * |coeff t| * |coeff t| := by
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t : Fin ts.k, 4 * (10 * (L_tr : ℝ)) * |coeff t| :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoeff_le t) (by norm_num))
              (abs_nonneg _)
      _ = 40 * (L_tr : ℝ) * ∑ t : Fin ts.k, |coeff t| := by rw [← Finset.mul_sum]; ring
      _ ≤ 40 * (L_tr : ℝ) * (4 * D * min (U.card : ℝ) (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_abs_coeff (by positivity)
      _ = 160 * D * (L_tr : ℝ) * min (U.card : ℝ) (W.card : ℝ) := by ring
  have hVsum_nn : 0 ≤ Vsum := Finset.sum_nonneg fun t _ => sq_nonneg _
  rcases eq_or_lt_of_le hVsum_nn with hV0 | hVpos
  · -- Degenerate case: every `coeff t = 0`, so the signed sum is identically `0`.
    have hc0 : ∀ t : Fin ts.k, coeff t = 0 := fun t => by
      have hterm : (|coeff t| - -|coeff t|) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hV0.symm t (Finset.mem_univ t)
      have h2 : 2 * |coeff t| = 0 := by nlinarith [sq_eq_zero_iff.mp hterm]
      exact abs_eq_zero.mp (by linarith)
    have hemp : Finset.univ.filter (fun ω : Fin ts.k → Bool =>
        α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) < |∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _
      rw [hsum_eq ω]
      have h0 : ∑ t : Fin ts.k, (if ω t then (1 : ℝ) else -1) * coeff t = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hc0 t, mul_zero]
      rw [h0, abs_zero, not_lt]
      exact mul_nonneg hα_pos.le (Real.sqrt_nonneg _)
    rw [hemp, FinProbSpace.prob_empty]
    positivity
  · -- Nondegenerate case: apply `ProbFoundations.hoeffding_ineq_abs`.
    have hmin_pos : 0 < min (U.card : ℝ) (W.card : ℝ) := by
      by_contra hle
      push Not at hle
      have hnonpos : 160 * D * (L_tr : ℝ) * min (U.card : ℝ) (W.card : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith
    let X : Fin ts.k → (Fin ts.k → Bool) → ℝ := fun t ω => (if ω t then (1 : ℝ) else -1) * coeff t
    have hX_mean : ∀ t : Fin ts.k, P.expect (X t) = 0 := by
      intro t
      have h1 : P.expect (X t) = fairCoin54.expect (fun b : Bool => (if b then (1 : ℝ) else -1) * coeff t) :=
        FinProbSpace.pi_expect_coord (fun _ : Fin ts.k => fairCoin54) t
          (fun b : Bool => (if b then (1 : ℝ) else -1) * coeff t)
      rw [h1]
      have h2 : (fun b : Bool => (if b then (1 : ℝ) else -1) * coeff t) =
          (fun b : Bool => coeff t * (if b then (1 : ℝ) else -1)) := by ext b; ring
      rw [h2, fairCoin54.expect_smul, fairCoin54_expect_sign, mul_zero]
    have hX_lo : ∀ t ω, -|coeff t| ≤ X t ω := fun t ω => by
      by_cases h : ω t <;> simp only [X, h, ↓reduceIte, Bool.false_eq_true]
      · linarith [neg_abs_le (coeff t)]
      · linarith [le_abs_self (coeff t)]
    have hX_hi : ∀ t ω, X t ω ≤ |coeff t| := fun t ω => by
      by_cases h : ω t <;> simp only [X, h, ↓reduceIte, Bool.false_eq_true]
      · linarith [le_abs_self (coeff t)]
      · linarith [neg_abs_le (coeff t)]
    have hX_ind : P.MutuallyIndep X :=
      FinProbSpace.pi_mutuallyIndep (fun _ : Fin ts.k => fairCoin54)
        (fun t b => (if b then (1 : ℝ) else -1) * coeff t)
    set thr : ℝ := α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ))
    have hhoef := hoeffding_ineq_abs P X (fun t => -|coeff t|) (fun t => |coeff t|)
      hX_lo hX_hi hX_ind (s := thr) (by positivity)
    have hsub : Finset.univ.filter (fun ω : Fin ts.k → Bool =>
        thr < |∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v|) ⊆
        Finset.univ.filter (fun ω : Fin ts.k → Bool =>
          thr ≤ |∑ t : Fin ts.k, (X t ω - P.expect (X t))|) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      simp_rw [hX_mean, sub_zero]
      rw [← hsum_eq ω]
      exact hω.le
    -- Compare Hoeffding exponent `-2 * thr^2 / Vsum <= -√D * (|U| + |W|) / (160 * L_tr)`.
    have hexp_le : -2 * thr ^ 2 / Vsum ≤
        -Real.sqrt D * ((U.card + W.card : ℕ) : ℝ) / (160 * (L_tr : ℝ)) := by
      have hthr_sq : thr ^ 2 = α ^ 2 * ((U.card : ℝ) * (W.card : ℝ)) := by
        simp only [thr, mul_pow]
        rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have hprod_mm : (U.card : ℝ) * (W.card : ℝ) =
          min (U.card : ℝ) (W.card : ℝ) * max (U.card : ℝ) (W.card : ℝ) := by
        rcases le_total (U.card : ℝ) (W.card : ℝ) with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, mul_comm]
      have hmax_ge : ((U.card + W.card : ℕ) : ℝ) / 2 ≤ max (U.card : ℝ) (W.card : ℝ) := by
        push_cast
        have h1 : (U.card : ℝ) ≤ max (U.card : ℝ) (W.card : ℝ) := le_max_left _ _
        have h2 : (W.card : ℝ) ≤ max (U.card : ℝ) (W.card : ℝ) := le_max_right _ _
        linarith
      have hα_sq : D * Real.sqrt D ≤ α ^ 2 := by
        have h1 : (D ^ ((3 : ℝ) / 4)) ^ 2 ≤ α ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hD.le _) hα_ge 2
        have h2 : (D ^ ((3 : ℝ) / 4)) ^ 2 = D * Real.sqrt D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le, Real.sqrt_eq_rpow]
          have hexp : (3 : ℝ) / 4 * (2 : ℕ) = 1 + (1 : ℝ) / 2 := by norm_num
          rw [hexp, Real.rpow_add hD, Real.rpow_one]
        linarith
      have hL_pos : (0 : ℝ) < (L_tr : ℝ) := Nat.cast_pos.mpr hL_tr
      have h160L_pos : (0 : ℝ) < 160 * (L_tr : ℝ) := mul_pos (by norm_num) hL_pos
      have hden_pos : 0 < 160 * D * (L_tr : ℝ) * min (U.card : ℝ) (W.card : ℝ) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hD) hL_pos) hmin_pos
      have hstep1 : Real.sqrt D * ((U.card + W.card : ℕ) : ℝ) / (160 * (L_tr : ℝ)) ≤
          2 * thr ^ 2 / (160 * D * (L_tr : ℝ) * min (U.card : ℝ) (W.card : ℝ)) := by
        rw [hthr_sq, hprod_mm, div_le_div_iff₀ h160L_pos hden_pos]
        have hmul1 : D * Real.sqrt D * (((U.card + W.card : ℕ) : ℝ) / 2) ≤
            α ^ 2 * max (U.card : ℝ) (W.card : ℝ) :=
          mul_le_mul hα_sq hmax_ge (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (sq_nonneg α)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1
          (mul_nonneg h160L_pos.le hmin_pos.le)
        nlinarith
      have hstep2 : 2 * thr ^ 2 / (160 * D * (L_tr : ℝ) * min (U.card : ℝ) (W.card : ℝ)) ≤
          2 * thr ^ 2 / Vsum :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg thr)) hVpos hVsum_le
      have hneg1 : -2 * thr ^ 2 / Vsum = -(2 * thr ^ 2 / Vsum) := by ring
      have hneg2 : -Real.sqrt D * ((U.card + W.card : ℕ) : ℝ) / (160 * (L_tr : ℝ)) =
          -(Real.sqrt D * ((U.card + W.card : ℕ) : ℝ) / (160 * (L_tr : ℝ))) := by ring
      linarith
    calc P.prob (Finset.univ.filter (fun ω : Fin ts.k → Bool =>
            thr < |∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v|))
        ≤ P.prob (Finset.univ.filter (fun ω : Fin ts.k → Bool =>
            thr ≤ |∑ t : Fin ts.k, (X t ω - P.expect (X t))|)) := P.prob_mono hsub
      _ ≤ 2 * Real.exp (-2 * thr ^ 2 / Vsum) := hhoef
      _ ≤ 2 * Real.exp (-Real.sqrt D * ((U.card + W.card : ℕ) : ℝ) / (160 * (L_tr : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

/-- Pure real-analysis helper: Bilu-Linial constant bound `64 * α * (1 + log (4 * D / α)) <= ξ * D`. -/
private lemma event1_bilu_const {r : ℕ} {D ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hD_big : (30000 : ℝ) ^ 4 ≤ D)
    (hDr_xi : (10 * 256 ^ 2 / ξ ^ 2) ^ 2 * (r : ℝ) ≤ D)
    (hD_xi : (256 / ξ) ^ 8 ≤ D) :
    let α : ℝ := max (10 * Real.sqrt ((r : ℝ) * D)) (D ^ ((3 : ℝ) / 4))
    α ≤ 4 * D ∧ 64 * α * (1 + Real.log (4 * D / α)) ≤ ξ * D := by
  intro α
  have hD_pos : 0 < D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD1 : 1 ≤ D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos _) (le_max_right _ _)
  have hα_le_4D : α ≤ 4 * D := by
    refine max_le ?_ ?_
    · have h100 : 100 * (r : ℝ) ≤ 16 * D := by
        have hr_le_D : (r : ℝ) ≤ D / 100 := by
          have hbig : (100 : ℝ) ≤ (10 * 256 ^ 2 / ξ ^ 2) ^ 2 := by
            have h2 : 10 * 256 ^ 2 ≤ 10 * 256 ^ 2 / ξ ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hξ)]
              nlinarith [sq_nonneg (1 - ξ)]
            nlinarith
          nlinarith
        linarith
      have hsq : (10 * Real.sqrt ((r : ℝ) * D)) ^ 2 ≤ (4 * D) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((r : ℝ) * D)]
    · calc D ^ ((3 : ℝ) / 4) ≤ D ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        _ = D := Real.rpow_one D
        _ ≤ 4 * D := by linarith
  refine ⟨hα_le_4D, ?_⟩
  have h4D_div : 1 ≤ 4 * D / α := (one_le_div hα_pos).mpr hα_le_4D
  have hlog := one_add_log_le_two_sqrt h4D_div
  have hstep1 : 64 * α * (1 + Real.log (4 * D / α)) ≤ 256 * Real.sqrt (α * D) := by
    have h1 : 64 * α * (1 + Real.log (4 * D / α)) ≤ 64 * α * (2 * Real.sqrt (4 * D / α)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : 64 * α * (2 * Real.sqrt (4 * D / α)) = 256 * Real.sqrt (α * D) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_mul hα_pos.le]
      have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
      have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
      field_simp [hsα]
      nlinarith [hsqα]
    linarith
  have hα_over_D : α ≤ (ξ / 256) ^ 2 * D := by
    refine max_le ?_ ?_
    · have hsq : (10 * Real.sqrt ((r : ℝ) * D)) ^ 2 ≤ ((ξ / 256) ^ 2 * D) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hdiv : 100 * (r : ℝ) ≤ (ξ / 256) ^ 4 * D := by
          have hpos4 : 0 < (ξ / 256) ^ 4 := by positivity
          have hrew : (ξ / 256) ^ 4 * ((10 * 256 ^ 2 / ξ ^ 2) ^ 2 * (r : ℝ)) = 100 * (r : ℝ) := by
            field_simp [hξ.ne']; ring
          nlinarith
        nlinarith
      nlinarith [Real.sqrt_nonneg ((r : ℝ) * D), show (0 : ℝ) ≤ (ξ / 256) ^ 2 * D by positivity]
    · have h2 : ((256 / ξ) ^ 8) ^ ((1 : ℝ) / 4) ≤ D ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hD_xi (by norm_num)
      have h3 : ((256 / ξ) ^ 8) ^ ((1 : ℝ) / 4) = (256 / ξ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h3] at h2
      have h4 : D ^ ((3 : ℝ) / 4) * D ^ ((1 : ℝ) / 4) = D := by
        rw [← Real.rpow_add hD_pos]; norm_num
      have h5 : (ξ / 256) ^ 2 * (256 / ξ) ^ 2 = 1 := by field_simp [hξ.ne']
      calc D ^ ((3 : ℝ) / 4) = D ^ ((3 : ℝ) / 4) * ((ξ / 256) ^ 2 * (256 / ξ) ^ 2) := by
            rw [h5, mul_one]
        _ ≤ D ^ ((3 : ℝ) / 4) * ((ξ / 256) ^ 2 * D ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        _ = (ξ / 256) ^ 2 * (D ^ ((3 : ℝ) / 4) * D ^ ((1 : ℝ) / 4)) := by ring
        _ = (ξ / 256) ^ 2 * D := by rw [h4]
  have hstep2 : 256 * Real.sqrt (α * D) ≤ ξ * D := by
    have hsq : (256 * Real.sqrt (α * D)) ^ 2 ≤ (ξ * D) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hα_over_D hD_pos.le
      nlinarith
    nlinarith [Real.sqrt_nonneg (α * D), mul_pos hξ hD_pos]
  exact le_trans hstep1 hstep2

/-- Pure real-analysis helper: exponent gap `log (32 * D^2) + 2 <= √D / (160 * L_tr)`. -/
private lemma event1_exp_gap {D : ℝ} {L_tr : ℕ} (hD_big : (30000 : ℝ) ^ 4 ≤ D)
    (hL_tr : 1 ≤ L_tr) (hL_le : (L_tr : ℝ) ≤ 11 * D ^ ((1 : ℝ) / 20)) :
    Real.log (32 * D ^ 2) + 2 ≤ Real.sqrt D / (160 * (L_tr : ℝ)) := by
  have hD_pos : 0 < D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD1 : 1 ≤ D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD_fourth : (30000 : ℝ) ≤ D ^ ((1 : ℝ) / 4) := by
    have h1 : ((30000 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) ≤ D ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by norm_num) hD_big (by norm_num)
    have h2 : ((30000 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 30000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hD_fifth : 1 ≤ D ^ ((1 : ℝ) / 5) := Real.one_le_rpow hD1 (by norm_num)
  have hlog32 : Real.log (32 * D ^ 2) ≤ 4 + 10 * D ^ ((1 : ℝ) / 5) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h32 : Real.log 32 ≤ 4 := by
      have hexp4 : (32 : ℝ) ≤ Real.exp 4 := by
        have h25 : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        have hpow : (2.5 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
        linarith [show (32 : ℝ) ≤ (2.5 : ℝ) ^ 4 by norm_num]
      have := Real.log_le_log (by norm_num) hexp4
      rwa [Real.log_exp] at this
    have hlogD := log_le_five_rpow_one_fifth hD_pos
    push_cast
    linarith
  have hsplit : Real.sqrt D / D ^ ((1 : ℝ) / 20) = D ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 5) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hD_pos, ← Real.rpow_add hD_pos]
    norm_num
  have hrhs_ge : 16 * D ^ ((1 : ℝ) / 5) ≤ Real.sqrt D / (160 * (L_tr : ℝ)) := by
    have h1 : 160 * (L_tr : ℝ) ≤ 1760 * D ^ ((1 : ℝ) / 20) := by linarith
    have hLpos : (0 : ℝ) < 160 * (L_tr : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hL_tr)
    calc 16 * D ^ ((1 : ℝ) / 5)
        ≤ (30000 / 1760 : ℝ) * D ^ ((1 : ℝ) / 5) := by nlinarith
      _ ≤ (D ^ ((1 : ℝ) / 4) / 1760) * D ^ ((1 : ℝ) / 5) := by
          have : (30000 : ℝ) / 1760 ≤ D ^ ((1 : ℝ) / 4) / 1760 := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (D ^ ((1 : ℝ) / 4) * D ^ ((1 : ℝ) / 5)) / 1760 := by ring
      _ = Real.sqrt D / (1760 * D ^ ((1 : ℝ) / 20)) := by
          rw [← hsplit, div_div, mul_comm (D ^ ((1 : ℝ) / 20)) 1760]
      _ ≤ Real.sqrt D / (160 * (L_tr : ℝ)) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hLpos h1
  linarith

/-- Event 1: with failure probability `< 1/4`, the signed adjacency matrix `ts.σ ω` has
spectral norm at most `xi * D` (via `small_set_discrepancy54`, Hoeffding + tree-traversal
union bound, `discrepancy_of_connected54`, and `SpectralFoundations.bilu_linial_converse`). -/
lemma event1_spectral_norm_prob_lt {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r g₀ : ℕ}
    (hr : 1 ≤ r) (bp : BlockPartition H L R r) (hcyc : bp.SatisfiesCycleCond g₀)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFH : F ≤ H)
    {D T ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hT : 4 ≤ T)
    (hD_big : (30000 : ℝ) ^ 4 ≤ D)
    (hDr_xi : (10 * 256 ^ 2 / ξ ^ 2) ^ 2 * (r : ℝ) ≤ D)
    (hD_xi : (256 / ξ) ^ 8 ≤ D)
    (hV_card : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hg₀ : 2 * Nat.ceil (3 * Real.log T) + 1 ≤ g₀)
    (hdeg : ∀ x : V, (H.degree x : ℝ) ≤ 4 * D)
    {L_tr : ℕ} (hL_tr : 1 ≤ L_tr) (hL_le : (L_tr : ℝ) ≤ 11 * D ^ ((1 : ℝ) / 20))
    (ts : TrailSigning54 H L R bp F L_tr) :
    let P := FinProbSpace.pi (fun _ : Fin ts.k => fairCoin54)
    ∃ bad1 : Finset (Fin ts.k → Bool),
      P.prob bad1 < 1 / 4 ∧
      ∀ ω : Fin ts.k → Bool, ω ∉ bad1 →
        ∀ u v : V → ℝ,
          |∑ x : V, ∑ y : V, u x * ts.σ ω x y * v y| ≤
            ξ * D * Real.sqrt (∑ x : V, (u x) ^ 2) * Real.sqrt (∑ y : V, (v y) ^ 2) := by
  classical
  intro P
  have hD_pos : 0 < D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  have hD1 : 1 ≤ D := by linarith [show (16 : ℝ) ≤ (30000 : ℝ) ^ 4 by norm_num]
  set α : ℝ := max (10 * Real.sqrt ((r : ℝ) * D)) (D ^ ((3 : ℝ) / 4))
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos _) (le_max_right _ _)
  have hα_ge1 : 10 * Real.sqrt ((r : ℝ) * D) ≤ α := le_max_left _ _
  have hα_ge2 : D ^ ((3 : ℝ) / 4) ≤ α := le_max_right _ _
  obtain ⟨hα_le_4D, hbilu_const⟩ := event1_bilu_const hξ hξ1 hD_big hDr_xi hD_xi
  -- Define bad event over connected disjoint pairs `(U, W)` with `|U| + |W| > T^2`.
  let sMin : ℕ := Nat.floor (T ^ 2) + 1
  let largePairs : Finset (Finset V × Finset V) :=
    Finset.univ.filter (fun p : Finset V × Finset V =>
      Disjoint p.1 p.2 ∧ sMin ≤ p.1.card + p.2.card ∧
        (H.induce ((p.1 ∪ p.2 : Finset V) : Set V)).Connected)
  let badPair : Finset V × Finset V → Finset (Fin ts.k → Bool) := fun p =>
    Finset.univ.filter (fun ω : Fin ts.k → Bool =>
      α * Real.sqrt ((p.1.card : ℝ) * (p.2.card : ℝ)) <
        |∑ u ∈ p.1, ∑ v ∈ p.2, ts.σ ω u v|)
  let bad1 : Finset (Fin ts.k → Bool) := largePairs.biUnion badPair
  refine ⟨bad1, ?_, ?_⟩
  · -- Bound `P.prob bad1 < 1/4` by union bound over `s ∈ Icc sMin |V|`.
    let pairsAt : ℕ → Finset (Finset V × Finset V) := fun s =>
      Finset.univ.filter (fun p : Finset V × Finset V =>
        Disjoint p.1 p.2 ∧ p.1.card + p.2.card = s ∧
          (H.induce ((p.1 ∪ p.2 : Finset V) : Set V)).Connected)
    have hpart : largePairs ⊆ (Finset.Icc sMin (Fintype.card V)).biUnion pairsAt := by
      intro p hp
      obtain ⟨hdisj, hge, hconn⟩ := (Finset.mem_filter.mp hp).2
      have hle : p.1.card + p.2.card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      exact Finset.mem_biUnion.mpr ⟨p.1.card + p.2.card,
        Finset.mem_Icc.mpr ⟨hge, hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, rfl, hconn⟩⟩
    have hΔ : ∀ v : V, H.degree v ≤ Nat.floor (4 * D) := fun v =>
      Nat.le_floor (hdeg v)
    have hΔ_le : (Nat.floor (4 * D) : ℝ) ≤ 4 * D := Nat.floor_le (by positivity)
    have hexp_gap : Real.log (32 * D ^ 2) + 2 ≤ Real.sqrt D / (160 * (L_tr : ℝ)) :=
      event1_exp_gap hD_big hL_tr hL_le
    -- Per-size `s` failure probability bound `<= 2 * (1/2)^s`.
    have hsize_bound : ∀ s ∈ Finset.Icc sMin (Fintype.card V),
        ∑ p ∈ pairsAt s, P.prob (badPair p) ≤ 2 * (1 / 2 : ℝ) ^ s := by
      intro s hs
      have hs_ge : sMin ≤ s := (Finset.mem_Icc.mp hs).1
      have hs1 : 1 ≤ s := by omega
      have hs_T2 : T ^ 2 < (s : ℝ) := by
        have h1 : T ^ 2 < (Nat.floor (T ^ 2) : ℝ) + 1 := Nat.lt_floor_add_one (T ^ 2)
        have h2 : (sMin : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_ge
        simp only [sMin, Nat.cast_add, Nat.cast_one] at h2
        linarith
      have hcard_p : ((pairsAt s).card : ℝ) ≤ Real.exp T * (32 * D ^ 2) ^ s := by
        have hc := connected_disjoint_pairs_card_le54 H hΔ hs1
        have hc' : (pairsAt s).card ≤ Fintype.card V * (Nat.floor (4 * D)) ^ (2 * (s - 1)) * 2 ^ s :=
          le_trans (Finset.card_le_card fun p hp => by
            obtain ⟨hdisj, hcard, hconn⟩ := (Finset.mem_filter.mp hp).2
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨Finset.mem_univ _, hdisj, hcard, hconn⟩) hc
        have hcast : ((pairsAt s).card : ℝ) ≤
            (Fintype.card V : ℝ) * (Nat.floor (4 * D) : ℝ) ^ (2 * (s - 1)) * (2 : ℝ) ^ s := by
          exact_mod_cast hc'
        have hpow_le : (Nat.floor (4 * D) : ℝ) ^ (2 * (s - 1)) ≤ (4 * D) ^ (2 * s) := by
          calc (Nat.floor (4 * D) : ℝ) ^ (2 * (s - 1))
              ≤ (4 * D) ^ (2 * (s - 1)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le _
            _ ≤ (4 * D) ^ (2 * s) :=
                pow_le_pow_right₀ (by linarith) (by omega)
        have h32 : (4 * D) ^ (2 * s) * (2 : ℝ) ^ s = (32 * D ^ 2) ^ s := by
          rw [pow_mul, ← mul_pow]
          congr 1; ring
        calc ((pairsAt s).card : ℝ)
            ≤ (Fintype.card V : ℝ) * (Nat.floor (4 * D) : ℝ) ^ (2 * (s - 1)) * (2 : ℝ) ^ s := hcast
          _ ≤ Real.exp T * (4 * D) ^ (2 * s) * (2 : ℝ) ^ s := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hV_card hpow_le (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
                (pow_nonneg (by norm_num) _)
          _ = Real.exp T * (32 * D ^ 2) ^ s := by rw [mul_assoc, h32]
      have hterm_p : ∀ p ∈ pairsAt s,
          P.prob (badPair p) ≤ 2 * Real.exp (-Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ))) := by
        intro p hp
        obtain ⟨hdisj, hcard, _⟩ := (Finset.mem_filter.mp hp).2
        have h := hoeffding_pair_tail54 H L R bp F hFH hL_tr ts hD_pos hα_ge2 hdeg p.1 p.2 hdisj
        rwa [hcard] at h
      have hexp_s : Real.exp T * (32 * D ^ 2) ^ s *
          Real.exp (-Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ))) ≤ (1 / 2 : ℝ) ^ s := by
        have h32D_pos : 0 < 32 * D ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hD_pos)
        have hpow_exp : (32 * D ^ 2) ^ s = Real.exp ((s : ℝ) * Real.log (32 * D ^ 2)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos h32D_pos, mul_comm]
        rw [hpow_exp, ← Real.exp_add, ← Real.exp_add]
        have hT_le_s : T ≤ (s : ℝ) := by nlinarith
        have htot : T + (s : ℝ) * Real.log (32 * D ^ 2) +
            -Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ)) ≤ -(s : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hexp_gap (Nat.cast_nonneg s)
          have h2 : -Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ)) =
              -((s : ℝ) * (Real.sqrt D / (160 * (L_tr : ℝ)))) := by ring
          linarith
        have hhalf : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        calc Real.exp (T + (s : ℝ) * Real.log (32 * D ^ 2) +
                -Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ)))
            ≤ Real.exp (-(s : ℝ)) := Real.exp_le_exp.mpr htot
          _ = (Real.exp (-1)) ^ s := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (Real.exp_pos _).le hhalf s
      calc ∑ p ∈ pairsAt s, P.prob (badPair p)
          ≤ ∑ _p ∈ pairsAt s, (2 * Real.exp (-Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ)))) :=
            Finset.sum_le_sum hterm_p
        _ = ((pairsAt s).card : ℝ) * (2 * Real.exp (-Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ)))) := by
            simp
        _ ≤ (Real.exp T * (32 * D ^ 2) ^ s) *
              (2 * Real.exp (-Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard_p (by positivity)
        _ = 2 * (Real.exp T * (32 * D ^ 2) ^ s *
              Real.exp (-Real.sqrt D * (s : ℝ) / (160 * (L_tr : ℝ)))) := by ring
        _ ≤ 2 * (1 / 2 : ℝ) ^ s := mul_le_mul_of_nonneg_left hexp_s (by norm_num)
    have hsMin_ge : 5 ≤ sMin := by
      have h16 : (16 : ℝ) ≤ T ^ 2 := by nlinarith
      have hfl : 16 ≤ Nat.floor (T ^ 2) := Nat.le_floor h16
      omega
    have hpow5 : (1 / 2 : ℝ) ^ sMin ≤ 1 / 32 := by
      calc (1 / 2 : ℝ) ^ sMin ≤ (1 / 2 : ℝ) ^ 5 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hsMin_ge
        _ = 1 / 32 := by norm_num
    calc P.prob bad1
        ≤ ∑ p ∈ largePairs, P.prob (badPair p) := P.prob_biUnion_le largePairs badPair
      _ ≤ ∑ p ∈ (Finset.Icc sMin (Fintype.card V)).biUnion pairsAt, P.prob (badPair p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpart fun p _ _ => P.prob_nonneg _
      _ = ∑ s ∈ Finset.Icc sMin (Fintype.card V), ∑ p ∈ pairsAt s, P.prob (badPair p) := by
          refine Finset.sum_biUnion fun s₁ _ s₂ _ hne => ?_
          show Disjoint (pairsAt s₁) (pairsAt s₂)
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
      _ ≤ ∑ s ∈ Finset.Icc sMin (Fintype.card V), (2 * (1 / 2 : ℝ) ^ s) :=
          Finset.sum_le_sum hsize_bound
      _ = 2 * ∑ s ∈ Finset.Icc sMin (Fintype.card V), (1 / 2 : ℝ) ^ s := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 * (1 / 2 : ℝ) ^ sMin) :=
          mul_le_mul_of_nonneg_left (sum_Icc_half_pow_le sMin (Fintype.card V)) (by norm_num)
      _ ≤ 2 * (2 * (1 / 32 : ℝ)) := by linarith
      _ < 1 / 4 := by norm_num
  · -- For `ω ∉ bad1`, verify cut discrepancy on all disjoint `U, W` and apply Bilu-Linial.
    intro ω hω
    have hσ_supp : ∀ u v : V, ¬ H.Adj u v → ts.σ ω u v = 0 := fun u v hna =>
      ts.σ_off_F ω u v (fun hF => hna (hFH hF))
    have hσ_le1 : ∀ u v : V, |ts.σ ω u v| ≤ 1 := fun u v => by
      by_cases hF : F.Adj u v
      · rcases ts.σ_on_F ω u v hF with h | h <;> simp [h]
      · simp [ts.σ_off_F ω u v hF]
    have hσ_diag : ∀ u : V, ts.σ ω u u = 0 := fun u => ts.σ_off_F ω u u (F.loopless.irrefl u)
    have hσ_row : ∀ u : V, ∑ v : V, |ts.σ ω u v| ≤ 4 * D := fun u => by
      calc ∑ v : V, |ts.σ ω u v|
          ≤ ∑ v : V, if H.Adj u v then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hadj : H.Adj u v
            · simp [hadj, hσ_le1 u v]
            · simp [hadj, hσ_supp u v hadj]
        _ = (H.degree u : ℝ) := by
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun v => H.Adj u v) = H.neighborFinset u := by
              ext v; simp [SimpleGraph.mem_neighborFinset]
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
              SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ 4 * D := hdeg u
    -- Show `T^2 < (5/2)^(Nat.ceil (3 * Real.log T))`.
    let R₀ : ℕ := Nat.ceil (3 * Real.log T)
    have hT2_lt : T ^ 2 < (5 / 2 : ℝ) ^ R₀ := by
      have hT_pos : 0 < T := by linarith
      have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
      have he2 : Real.exp 2 < (5 / 2 : ℝ) ^ 3 := by
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      have hstep1 : T ^ 2 = (Real.exp 2) ^ (Real.log T) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos,
          Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp]
        congr 1; ring
      have hstep2 : (Real.exp 2) ^ (Real.log T) < ((5 / 2 : ℝ) ^ 3) ^ (Real.log T) :=
        Real.rpow_lt_rpow (Real.exp_pos 2).le he2 hlogT_pos
      have hstep3 : ((5 / 2 : ℝ) ^ 3) ^ (Real.log T) = (5 / 2 : ℝ) ^ (3 * Real.log T) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hstep4 : (5 / 2 : ℝ) ^ (3 * Real.log T) ≤ (5 / 2 : ℝ) ^ (R₀ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      rw [Real.rpow_natCast] at hstep4
      linarith
    have hconn_disc : ∀ U W : Finset V, Disjoint U W →
        (H.induce ((U ∪ W : Finset V) : Set V)).Connected →
        |∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v| ≤ α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) := by
      intro U W hdisj hconn
      by_cases hbig : sMin ≤ U.card + W.card
      · by_contra hgt
        push Not at hgt
        apply hω
        refine Finset.mem_biUnion.mpr ⟨(U, W), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, hbig, hconn⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      · have hle_T2 : ((U.card + W.card : ℕ) : ℝ) ≤ T ^ 2 := by
          have hnat : U.card + W.card ≤ Nat.floor (T ^ 2) := by omega
          exact le_trans (Nat.cast_le.mpr hnat) (Nat.floor_le (sq_nonneg T))
        have hsmall : ((U.card + W.card : ℕ) : ℝ) < (5 / 2 : ℝ) ^ R₀ := lt_of_le_of_lt hle_T2 hT2_lt
        have hsm := small_set_discrepancy54 H L R hr hg₀ bp hcyc hD_pos.le hdeg (ts.σ ω)
          hσ_supp hσ_le1 U W hdisj hsmall
        exact le_trans hsm (mul_le_mul_of_nonneg_right hα_ge1 (Real.sqrt_nonneg _))
    have hdisc : ∀ U W : Finset V, Disjoint U W →
        |∑ u ∈ U, ∑ v ∈ W, ts.σ ω u v| ≤ α * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) :=
      fun U W hdisj => discrepancy_of_connected54 H (ts.σ ω) hσ_supp hα_pos.le hconn_disc U W hdisj
    intro u v
    have hbl := bilu_linial_converse (ts.σ ω) hα_pos hα_le_4D (ts.σ_symm ω) hσ_diag hσ_row hdisc u v
    have hnn : 0 ≤ Real.sqrt (∑ x : V, (u x) ^ 2) * Real.sqrt (∑ y : V, (v y) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc |∑ x : V, ∑ y : V, u x * ts.σ ω x y * v y|
        ≤ (64 * α * (1 + Real.log (4 * D / α))) *
            (Real.sqrt (∑ x : V, (u x) ^ 2) * Real.sqrt (∑ y : V, (v y) ^ 2)) := by
          linarith only [hbl]
      _ ≤ (ξ * D) * (Real.sqrt (∑ x : V, (u x) ^ 2) * Real.sqrt (∑ y : V, (v y) ^ 2)) :=
          mul_le_mul_of_nonneg_right hbilu_const hnn
      _ = ξ * D * Real.sqrt (∑ x : V, (u x) ^ 2) * Real.sqrt (∑ y : V, (v y) ^ 2) := by ring


end Conjectures.Erdos.P585
