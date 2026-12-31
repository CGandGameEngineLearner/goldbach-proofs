import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingWalk

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- Independent edge-switch union bound for `remExp` on a set of distinct-layer free edges. -/
lemma remProb_both_edges_true_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (E_set : Finset (EdgeSw d L N hd))
    (hE_free : ∀ e ∈ E_set, (Sum.inl e : SwIdx d L N hd) ∈ γ.freeSw) :
    γ.remExp β q (fun ω => γ.remExp β q (fun ω' =>
      if ∀ e ∈ E_set, ω (Sum.inl e) = true ∨ ω' (Sum.inl e) = true then (1 : ℝ) else 0)) ≤
    (2 * pEdge β N) ^ E_set.card := by
  let S_E : Finset (SwIdx d L N hd) := E_set.image Sum.inl
  have hSE_sub : S_E ⊆ γ.freeSw := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩; exact hE_free e he
  have hSE_card : S_E.card = E_set.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)
  -- Pointwise product factorization: `E_{ω, ω'}[∏_{e ∈ E_set} 1_{ω(e) ∨ ω'(e)}] = (2 p - p^2)^|E_set|`:
  have hprod_id : ∀ ω ω' : SwCfg d L N hd,
      (if ∀ e ∈ E_set, ω (Sum.inl e) = true ∨ ω' (Sum.inl e) = true then (1 : ℝ) else 0) =
      ∏ i ∈ S_E, if ω i = true ∨ ω' i = true then (1 : ℝ) else 0 := by
    intro ω ω'
    rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
    by_cases h : ∀ e ∈ E_set, ω (Sum.inl e) = true ∨ ω' (Sum.inl e) = true
    · rw [if_pos h]; symm; exact Finset.prod_eq_one (fun e he => if_pos (h e he))
    · rw [if_neg h]; push Not at h; rcases h with ⟨e, he, h1, h2⟩
      symm; exact Finset.prod_eq_zero he (by simp [h1, h2])
  -- Compute exact expectation over `(u, u') : (freeSw → Bool) × (freeSw → Bool)`:
  have hexact : γ.remExp β q (fun ω => γ.remExp β q (fun ω' =>
        ∏ i ∈ S_E, if ω i = true ∨ ω' i = true then (1 : ℝ) else 0)) =
      (2 * pEdge β N - pEdge β N ^ 2) ^ E_set.card := by
    simp_rw [γ.remExp_free, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    have hterm : ∀ p : (γ.freeSw → Bool) × (γ.freeSw → Bool),
        (∏ i : γ.freeSw, if p.1 i then swProb β q i.1 else 1 - swProb β q i.1) *
          ((∏ i : γ.freeSw, if p.2 i then swProb β q i.1 else 1 - swProb β q i.1) *
            ∏ i ∈ S_E, if γ.extendFree p.1 i = true ∨ γ.extendFree p.2 i = true then (1 : ℝ) else 0) =
        ∏ i : γ.freeSw,
          (if p.1 i then swProb β q i.1 else 1 - swProb β q i.1) *
          (if p.2 i then swProb β q i.1 else 1 - swProb β q i.1) *
          (if i.1 ∈ S_E then (if p.1 i = true ∨ p.2 i = true then (1 : ℝ) else 0) else 1) := by
      intro p
      have hSE_prod : (∏ i ∈ S_E, if γ.extendFree p.1 i = true ∨ γ.extendFree p.2 i = true then (1 : ℝ) else 0) =
          ∏ i : γ.freeSw, if i.1 ∈ S_E then (if p.1 i = true ∨ p.2 i = true then (1 : ℝ) else 0) else 1 := by
        rw [← Finset.prod_filter]
        symm
        refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro i hi; exact ⟨⟨i, hSE_sub hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
        · intro i _; simp [extendFree, i.2]
      rw [hSE_prod, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    -- Use equivalence `((freeSw → Bool) × (freeSw → Bool)) ≃ (freeSw → Bool × Bool)`!
    let eB : ((γ.freeSw → Bool) × (γ.freeSw → Bool)) ≃ (γ.freeSw → Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    letI : Fintype (γ.freeSw → Bool × Bool) := Pi.instFintype
    letI : Fintype ((γ.freeSw → Bool) × (γ.freeSw → Bool)) := instFintypeProd _ _
    rw [← Equiv.sum_comp eB.symm]
    simp only [eB, Equiv.coe_fn_symm_mk]
    rw [← Fintype.prod_sum (fun (i : γ.freeSw) (bb : Bool × Bool) =>
      (if bb.1 then swProb β q i.1 else 1 - swProb β q i.1) *
      (if bb.2 then swProb β q i.1 else 1 - swProb β q i.1) *
      (if i.1 ∈ S_E then (if bb.1 = true ∨ bb.2 = true then (1 : ℝ) else 0) else 1))]
    have hfac : ∀ i : γ.freeSw,
        (∑ bb : Bool × Bool,
          (if bb.1 then swProb β q i.1 else 1 - swProb β q i.1) *
          (if bb.2 then swProb β q i.1 else 1 - swProb β q i.1) *
          (if i.1 ∈ S_E then (if bb.1 = true ∨ bb.2 = true then (1 : ℝ) else 0) else 1)) =
        if i.1 ∈ S_E then 2 * pEdge β N - pEdge β N ^ 2 else 1 := by
      intro i; rw [Fintype.sum_prod_type]
      by_cases hi : i.1 ∈ S_E
      · rcases Finset.mem_image.mp hi with ⟨e, _, heq⟩
        simp only [hi, ite_true]; simp [Fintype.sum_bool, ← heq, swProb]; ring
      · simp [hi, Fintype.sum_bool]; ring
    simp_rw [hfac, ← Finset.prod_filter, Finset.prod_const]
    congr 1
    rw [← hSE_card]
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro i hi; exact ⟨⟨i, hSE_sub hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  simp_rw [hprod_id]; rw [hexact]
  apply pow_le_pow_left₀
  · have hp0 := (pEdge_pos hβ hN).le; have hp1 := (pEdge_lt_one (β := β) (N := N)).le; nlinarith only [hp0, hp1]
  · linarith only [sq_nonneg (pEdge β N)]

set_option maxHeartbeats 700000 in
/-- Master §16.7.3 confined-exit bound for the remaining network (`≤ 2^K_jump * exp(4 d e β - (A - K_jump))`):
holds for ANY injective one-period schedule `lay` (both forward AND backward!) and ANY `u ∈ boxT x₀ (A / 2)`
or anchor `u = redT x₀`! -/
theorem remExp_remExitMass_le_exp (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q A : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ)
    (lay : ℕ → Fin (numLayers d N)) {K : ℕ} (hK_le : K ≤ numLayers d N)
    (hlay_inj : ∀ a < K, ∀ b < K, lay a = lay b → a = b) (hA0 : 0 ≤ A) :
    γ.remExp β q (fun ω => γ.remExitMassSeq β P ω x₀ A lay K (redT x₀)) ≤
      (2 : ℝ) ^ K_jump * Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K_jump : ℝ) - A) := by
  have hx0_in : redT (L := L) x₀ ∈ boxT x₀ A := by simp [boxT, rhoT_self, hA0]
  -- Rewrite `remExitMassSeq` using `remSegBoxSeq_eq_remExp_merged`:
  have hrew : ∀ ω : SwCfg d L N hd,
      γ.remExitMassSeq β P ω x₀ A lay K (redT x₀) =
      γ.remExp β q (fun ω' =>
        if ∃ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∉ boxT x₀ A then (1 : ℝ) else 0) := by
    intro ω; unfold remExitMassSeq
    simp_rw [γ.remSegBoxSeq_eq_remExp_merged (q := q) P ω x₀ A lay hlay_inj (redT x₀) _ hx0_in]
    unfold remExp
    rw [Finset.sum_comm]
    have h1 : (∑ ω' : SwCfg d L N hd, γ.remMass β q ω') = 1 := γ.sum_remMass_eq_one β q
    conv_lhs => lhs; rw [← h1]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ω' _
    rw [← Finset.mul_sum]
    by_cases hall : ∀ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∈ boxT x₀ A
    · have hnot : ¬ ∃ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∉ boxT x₀ A := by push Not; exact hall
      have hsum1 : (∑ v ∈ boxT x₀ A,
          if (∀ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∈ boxT x₀ A) ∧
            γ.remMergedWalk P ω ω' lay (redT x₀) K = v then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (γ.remMergedWalk P ω ω' lay (redT x₀) K)]
        · exact if_pos ⟨hall,rfl⟩
        · intro v _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (hall K le_rfl) h
      rw [hsum1]; simp [hnot]
    · have hex : ∃ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∉ boxT x₀ A := by push Not at hall; exact hall
      simp [hall, hex]
  simp_rw [hrew]
  -- Let `J_γ` be the `≤ K_jump` indices `k < K` where `lay k` is a `γ`-jump layer:
  let J_γ : Finset ℕ := (Finset.range K).filter (fun k => γ.isJumpLayer (lay k))
  have hJγ_card : J_γ.card ≤ K_jump := by
    have hinj_J : Set.InjOn lay (J_γ : Set ℕ) := fun a ha b hb =>
      hlay_inj a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        b (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
    rw [← Finset.card_image_of_injOn hinj_J]
    exact (Finset.card_le_card (fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)).trans γ.card_isJumpLayer_le
  -- Pointwise bound: if `remMergedWalk` exits `boxT x₀ A` (for `isRemCfg ω, isRemCfg ω'`),
  -- let `S := J_act ∩ J_γ ⊆ J_γ` and `T := J_act \ J_γ ⊆ range K \ J_γ`:
  -- then `A < S.card + T.card ≤ K_jump + T.card`, and for EVERY `k ∈ T`, the edge `e_k` of `detWalkSeq (S ∪ T)`
  -- is in `freeSw` and has `ω(e_k) ∨ ω'(e_k)`!
  let b₀ : ℕ := if K_jump < Nat.floor A + 1 then Nat.floor A + 1 - K_jump else 0
  have hb0_ge : A - (K_jump : ℝ) ≤ (b₀ : ℝ) := by
    dsimp only [b₀]; split_ifs with hlt
    · have h1 := Nat.lt_floor_add_one A
      have h2 : (Nat.floor A + 1 - K_jump : ℕ) + K_jump = Nat.floor A + 1 := by omega
      have h2R : ((Nat.floor A + 1 - K_jump : ℕ) : ℝ) + (K_jump : ℝ) = (Nat.floor A : ℝ) + 1 := by exact_mod_cast h2
      linarith
    · have h1 := Nat.lt_floor_add_one A; have h2 : (Nat.floor A : ℝ) + 1 ≤ (K_jump : ℝ) := by exact_mod_cast (not_lt.mp hlt)
      linarith
  let GoodPairs : Finset (Finset ℕ × Finset ℕ) :=
    (J_γ.powerset ×ˢ ((Finset.range K \ J_γ).powerset.filter (fun T => b₀ ≤ T.card)))
  let edgeAtST (S T : Finset ℕ) (k : ℕ) : EdgeSw d L N hd :=
    edgeSwOf hL hd (lay k) (detWalkSeq hd lay (S ∪ T) (redT x₀) k)
  have hpt_cov : ∀ ω ω' : SwCfg d L N hd, γ.isRemCfg ω → γ.isRemCfg ω' →
      (if ∃ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∉ boxT x₀ A then (1 : ℝ) else 0) ≤
      ∑ p ∈ GoodPairs,
        if (∀ k ∈ p.2, (Sum.inl (edgeAtST p.1 p.2 k) : SwIdx d L N hd) ∈ γ.freeSw ∧
            (ω (Sum.inl (edgeAtST p.1 p.2 k)) = true ∨ ω' (Sum.inl (edgeAtST p.1 p.2 k)) = true))
        then (1 : ℝ) else 0 := by
    intro ω ω' hω hω'
    split_ifs with hex
    · obtain ⟨k₀, hk0_le, hk0_out⟩ := hex
      let J_act : Finset ℕ := (Finset.range K).filter (fun k =>
        γ.remMergedWalk P ω ω' lay (redT x₀) (k + 1) ≠ γ.remMergedWalk P ω ω' lay (redT x₀) k)
      let S : Finset ℕ := J_act ∩ J_γ
      let T : Finset ℕ := J_act \ J_γ
      have hST_eq : S ∪ T = J_act := by ext k; simp only [S,T,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto
      have hcard_gt : A < (J_act.card : ℝ) := by
        have h1 := γ.remMergedWalk_eq_detWalkSeq P ω ω' lay (redT x₀) K k₀ hk0_le
        have h2 : A < rhoT (γ.remMergedWalk P ω ω' lay (redT x₀) k₀) (redT x₀) := by
          simp only [boxT, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk0_out; exact hk0_out
        rw [h1] at h2
        have h3 := rhoT_detWalkSeq_le_card (L := L) (N := N) hd lay J_act (redT x₀) k₀
        have h4 : (J_act ∩ Finset.range k₀).card ≤ J_act.card := Finset.card_le_card Finset.inter_subset_left
        have h4R : ((J_act ∩ Finset.range k₀).card : ℝ) ≤ (J_act.card : ℝ) := by exact_mod_cast h4
        exact h2.trans_le (h3.trans h4R)
      have hT_ge_b0 : b₀ ≤ T.card := by
        have hsum_card : J_act.card = S.card + T.card := by
          rw [← hST_eq, Finset.card_union_of_disjoint disjoint_inf_sdiff]
        have hS_le : S.card ≤ K_jump := (Finset.card_le_card Finset.inter_subset_right).trans hJγ_card
        have hJ_ge : Nat.floor A + 1 ≤ J_act.card := by
          have : (Nat.floor A : ℝ) < (J_act.card : ℝ) := lt_of_le_of_lt (Nat.floor_le hA0) hcard_gt
          have : Nat.floor A < J_act.card := by exact_mod_cast this
          omega
        dsimp only [b₀]; split_ifs <;> omega
      have hp_mem : (S, T) ∈ GoodPairs := by
        refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hT_ge_b0⟩⟩
        intro k hk
        have h1 := Finset.mem_sdiff.mp hk
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
      have hcond_T : ∀ k ∈ T, (Sum.inl (edgeAtST S T k) : SwIdx d L N hd) ∈ γ.freeSw ∧
          (ω (Sum.inl (edgeAtST S T k)) = true ∨ ω' (Sum.inl (edgeAtST S T k)) = true) := by
        intro k hk
        have hkT := Finset.mem_sdiff.mp hk
        have hk_act := Finset.mem_filter.mp hkT.1
        have hk_lt : k < K := Finset.mem_range.mp hk_act.1
        have hk_noJ : ¬ γ.isJumpLayer (lay k) := fun h => hkT.2 (Finset.mem_filter.mpr ⟨hk_act.1, h⟩)
        have hpos_eq := γ.remMergedWalk_eq_detWalkSeq P ω ω' lay (redT x₀) K k hk_lt.le
        have hne_step : γ.remMergedStep P ω ω' (lay k) (detWalkSeq hd lay (S ∪ T) (redT x₀) k) ≠
            detWalkSeq hd lay (S ∪ T) (redT x₀) k := by
          rw [hST_eq, ← hpos_eq]; exact hk_act.2
        have hor : ω (Sum.inl (edgeAtST S T k)) = true ∨ ω' (Sum.inl (edgeAtST S T k)) = true := by
          unfold remMergedStep layerPerm at hne_step; dsimp only at hne_step
          by_contra hboth; push Not at hboth
          have hf1 : ω (Sum.inl (edgeAtST S T k)) = false := Bool.eq_false_iff.mpr hboth.1
          have hf2 : ω' (Sum.inl (edgeAtST S T k)) = false := Bool.eq_false_iff.mpr hboth.2
          dsimp only [edgeAtST] at hf1 hf2
          split_ifs at hne_step <;> simp [hf1, hf2] at hne_step
        have hfree : (Sum.inl (edgeAtST S T k) : SwIdx d L N hd) ∈ γ.freeSw := by
          simp only [freeSw, Finset.mem_sdiff, Finset.mem_univ, true_and, fixedSw, Finset.mem_union,
            Finset.mem_image, not_or]
          refine ⟨?_, by rintro ⟨_, _, h⟩; cases h⟩
          rintro ⟨e, he, h_inl⟩
          have heq := Sum.inl.inj h_inl
          rcases Finset.mem_image.mp he with ⟨⟨a, s⟩, _, hfe⟩
          have heq' : γ.fixedEdgeOf a s = edgeAtST S T k := hfe.trans heq
          have hs : s = lay k := layer_eq_of_edgeSw_eq heq'
          subst s
          have hstay : γ.pos a (lay k).succ = γ.pos a (lay k).castSucc := by
            by_contra hne; exact hk_noJ ⟨a, hne⟩
          have hjb : γ.jumpBit a (lay k) = false := by simp [jumpBit, hstay]
          have h1 := hω.1 a (lay k); have h2 := hω'.1 a (lay k)
          rw [heq', hjb] at h1 h2
          rcases hor with h | h <;> [rw [h1] at h; rw [h2] at h] <;> cases h
        exact ⟨hfree, hor⟩
      calc (1 : ℝ) = if (∀ k ∈ T, (Sum.inl (edgeAtST S T k) : SwIdx d L N hd) ∈ γ.freeSw ∧
              (ω (Sum.inl (edgeAtST S T k)) = true ∨ ω' (Sum.inl (edgeAtST S T k)) = true))
            then 1 else 0 := (if_pos hcond_T).symm
        _ ≤ _ := Finset.single_le_sum (f := fun p : Finset ℕ × Finset ℕ => if (∀ k ∈ p.2, (Sum.inl (edgeAtST p.1 p.2 k) : SwIdx d L N hd) ∈ γ.freeSw ∧
              (ω (Sum.inl (edgeAtST p.1 p.2 k)) = true ∨ ω' (Sum.inl (edgeAtST p.1 p.2 k)) = true)) then (1:ℝ) else 0) (fun p _ => by split_ifs <;> norm_num) hp_mem
    · exact Finset.sum_nonneg (fun p _ => by split_ifs <;> norm_num)
  -- Take `remExp` over `ω` and `ω'` and sum `remProb_both_edges_true_le` over `GoodPairs`:
  have hexp_le : γ.remExp β q (fun ω => γ.remExp β q (fun ω' =>
        if ∃ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∉ boxT x₀ A then (1 : ℝ) else 0)) ≤
      ∑ p ∈ GoodPairs, (2 * pEdge β N) ^ p.2.card := by
    have h1 : γ.remExp β q (fun ω => γ.remExp β q (fun ω' =>
          if ∃ k ≤ K, γ.remMergedWalk P ω ω' lay (redT x₀) k ∉ boxT x₀ A then (1 : ℝ) else 0)) ≤
        γ.remExp β q (fun ω => γ.remExp β q (fun ω' =>
          ∑ p ∈ GoodPairs,
            if (∀ k ∈ p.2, (Sum.inl (edgeAtST p.1 p.2 k) : SwIdx d L N hd) ∈ γ.freeSw ∧
                (ω (Sum.inl (edgeAtST p.1 p.2 k)) = true ∨ ω' (Sum.inl (edgeAtST p.1 p.2 k)) = true))
            then (1 : ℝ) else 0)) :=
      γ.remExp_mono hβ hq0 hq1 (fun ω hω => γ.remExp_mono hβ hq0 hq1 (fun ω' hω' => hpt_cov ω ω' hω hω'))
    refine h1.trans ?_
    -- Pull `∑ p ∈ GoodPairs` outside `remExp`:
    have hpull2 : ∀ f : (Finset ℕ × Finset ℕ) → SwCfg d L N hd → SwCfg d L N hd → ℝ,
        γ.remExp β q (fun ω => γ.remExp β q (fun ω' => ∑ p ∈ GoodPairs, f p ω ω')) =
        ∑ p ∈ GoodPairs, γ.remExp β q (fun ω => γ.remExp β q (fun ω' => f p ω ω')) := by
      intro f
      have hinner : ∀ ω, γ.remExp β q (fun ω' => ∑ p ∈ GoodPairs, f p ω ω') =
          ∑ p ∈ GoodPairs, γ.remExp β q (fun ω' => f p ω ω') := by
        intro ω; unfold remExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      simp_rw [hinner]; unfold remExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hpull2]
    apply Finset.sum_le_sum; intro p hp
    by_cases hfree_all : ∀ k ∈ p.2, (Sum.inl (edgeAtST p.1 p.2 k) : SwIdx d L N hd) ∈ γ.freeSw
    · let E_p : Finset (EdgeSw d L N hd) := p.2.image (edgeAtST p.1 p.2)
      have hT_sub : p.2 ⊆ Finset.range K :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1).trans Finset.sdiff_subset
      have hinj_E : Set.InjOn (edgeAtST p.1 p.2) (p.2 : Set ℕ) := by
        intro a ha b hb heq
        have hs : lay a = lay b := layer_eq_of_edgeSw_eq heq
        exact hlay_inj a (Finset.mem_range.mp (hT_sub ha)) b (Finset.mem_range.mp (hT_sub hb)) hs
      have hEp_card : E_p.card = p.2.card := Finset.card_image_of_injOn hinj_E
      have hEp_free : ∀ e ∈ E_p, (Sum.inl e : SwIdx d L N hd) ∈ γ.freeSw := by
        intro e he; rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩; exact hfree_all k hk
      have hiff_E : ∀ ω ω' : SwCfg d L N hd,
          (∀ k ∈ p.2, (Sum.inl (edgeAtST p.1 p.2 k) : SwIdx d L N hd) ∈ γ.freeSw ∧
            (ω (Sum.inl (edgeAtST p.1 p.2 k)) = true ∨ ω' (Sum.inl (edgeAtST p.1 p.2 k)) = true)) ↔
          (∀ e ∈ E_p, ω (Sum.inl e) = true ∨ ω' (Sum.inl e) = true) := by
        intro ω ω'; constructor
        · intro h e he; rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩; exact (h k hk).2
        · intro h k hk; exact ⟨hfree_all k hk, h _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)⟩
      have hcongr : ∀ ω ω' : SwCfg d L N hd,
          (if (∀ k ∈ p.2, (Sum.inl (edgeAtST p.1 p.2 k) : SwIdx d L N hd) ∈ γ.freeSw ∧
              (ω (Sum.inl (edgeAtST p.1 p.2 k)) = true ∨ ω' (Sum.inl (edgeAtST p.1 p.2 k)) = true))
           then (1 : ℝ) else 0) =
          (if ∀ e ∈ E_p, ω (Sum.inl e) = true ∨ ω' (Sum.inl e) = true then 1 else 0) := fun ω ω' =>
        ite_eq_ite_of_iff (hiff_E ω ω') (fun _ => rfl) (fun _ => rfl)
      simp_rw [hcongr]
      rw [← hEp_card]
      exact γ.remProb_both_edges_true_le hβ hq0 hq1 E_p hEp_free
    · have hz : ∀ ω ω' : SwCfg d L N hd, (if (∀ k ∈ p.2, (Sum.inl (edgeAtST p.1 p.2 k) : SwIdx d L N hd) ∈ γ.freeSw ∧
            (ω (Sum.inl (edgeAtST p.1 p.2 k)) = true ∨ ω' (Sum.inl (edgeAtST p.1 p.2 k)) = true))
          then (1 : ℝ) else 0) = 0 := by
        intro ω ω'; rw [if_neg]; intro h; exact hfree_all (fun k hk => (h k hk).1)
      simp only [hz, remExp, mul_zero, Finset.sum_const_zero]
      exact pow_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (pEdge_pos hβ hN).le) p.2.card
  -- Finally bound `∑_{p ∈ GoodPairs} (2 * pEdge)^|T| ≤ 2^K_jump * exp(4 d e β + K_jump - A)`!
  refine hexp_le.trans ?_
  rw [Finset.sum_product]
  have hS_card : ((J_γ.powerset).card : ℝ) ≤ (2 : ℝ) ^ K_jump := by
    rw [Finset.card_powerset]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hJγ_card)
  have hT_sum : (∑ T ∈ (Finset.range K \ J_γ).powerset.filter (fun T => b₀ ≤ T.card),
      (2 * pEdge β N) ^ T.card) ≤ Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K_jump : ℝ) - A) := by
    -- Group by `b = T.card ∈ Finset.Icc b₀ K`:
    have hsub : (Finset.range K \ J_γ).powerset.filter (fun T => b₀ ≤ T.card) ⊆
        (Finset.Icc b₀ K).biUnion (fun b => (Finset.range K).powersetCard b) := by
      intro T hT
      have h1 := Finset.mem_filter.mp hT
      have hsubK : T ⊆ Finset.range K := (Finset.mem_powerset.mp h1.1).trans Finset.sdiff_subset
      have hleK : T.card ≤ K := (Finset.card_le_card hsubK).trans (by simp)
      exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_Icc.mpr ⟨h1.2, hleK⟩,
        Finset.mem_powersetCard.mpr ⟨hsubK, rfl⟩⟩
    have hpEdge := pEdge_pos hβ hN
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun T : Finset ℕ => (2 * pEdge β N)^T.card) hsub (fun T _ _ => pow_nonneg (by positivity) _)
    refine hle1.trans ?_
    have hle2 : ∑ T ∈ (Finset.Icc b₀ K).biUnion (fun b => (Finset.range K).powersetCard b), (2 * pEdge β N) ^ T.card ≤
        ∑ b ∈ Finset.Icc b₀ K, (Nat.choose K b : ℝ) * (2 * pEdge β N) ^ b := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc b₀ K) : Set ℕ) (fun b => (Finset.range K).powersetCard b) := by
        intro a _ b _ hab
        rw [Function.onFun,Finset.disjoint_left]; intro T hTa hTb
        exact hab ((Finset.mem_powersetCard.mp hTa).2.symm.trans (Finset.mem_powersetCard.mp hTb).2)
      rw [Finset.sum_biUnion hdisj]
      apply le_of_eq; apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    refine hle2.trans ?_
    -- Bound each term by `e^(-b₀) * ((4 d e β)^b / b!)` and sum to `e^(-b₀) * exp(4 d e β)`:
    have hKp : (K : ℝ) * (2 * pEdge β N) ≤ 4 * (d : ℝ) * β := by
      have hKL : (K : ℝ) ≤ 2 * (d : ℝ) * (N : ℝ) := by exact_mod_cast hK_le
      have hp : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      calc (K : ℝ) * (2 * pEdge β N) ≤ (2 * (d : ℝ) * (N : ℝ)) * (2 * (β / (N : ℝ))) :=
            mul_le_mul hKL (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity) (by positivity)
        _ = 4 * (d : ℝ) * β := by field_simp; ring
    have hterm_b : ∀ b ∈ Finset.Icc b₀ K,
        (Nat.choose K b : ℝ) * (2 * pEdge β N) ^ b ≤
        Real.exp (-(b₀ : ℝ)) * ((4 * (d : ℝ) * Real.exp 1 * β) ^ b / (b.factorial : ℝ)) := by
      intro b hb
      have hb0 : b₀ ≤ b := (Finset.mem_Icc.mp hb).1
      have hch : (Nat.choose K b : ℝ) ≤ (K : ℝ) ^ b / (b.factorial : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (b.factorial : ℝ)), mul_comm]
        have hnat : b.factorial * Nat.choose K b ≤ K ^ b := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow K b
        exact_mod_cast hnat
      have hexp_ge : 1 ≤ Real.exp (-(b₀ : ℝ)) * (Real.exp 1) ^ b := by
        rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
        exact Real.one_le_exp (by linarith only [show (b₀ : ℝ) ≤ (b : ℝ) by exact_mod_cast hb0])
      calc (Nat.choose K b : ℝ) * (2 * pEdge β N) ^ b
          ≤ ((K : ℝ) ^ b / (b.factorial : ℝ)) * (2 * pEdge β N) ^ b :=
            mul_le_mul_of_nonneg_right hch (pow_nonneg (by positivity) _)
        _ = ((K : ℝ) * (2 * pEdge β N)) ^ b / (b.factorial : ℝ) := by rw [div_mul_eq_mul_div, ← mul_pow]
        _ ≤ (4 * (d : ℝ) * β) ^ b / (b.factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKp b) (Nat.cast_nonneg _)
        _ ≤ (Real.exp (-(b₀ : ℝ)) * (Real.exp 1) ^ b) * ((4 * (d : ℝ) * β) ^ b / (b.factorial : ℝ)) :=
            le_mul_of_one_le_left (by positivity) hexp_ge
        _ = Real.exp (-(b₀ : ℝ)) * ((4 * (d : ℝ) * Real.exp 1 * β) ^ b / (b.factorial : ℝ)) := by
            rw [mul_assoc, ← mul_div_assoc, ← mul_pow]; congr 3; ring
    refine (Finset.sum_le_sum hterm_b).trans ?_
    rw [← Finset.mul_sum]
    have hsum_exp : ∑ b ∈ Finset.Icc b₀ K, (4 * (d : ℝ) * Real.exp 1 * β) ^ b / (b.factorial : ℝ) ≤
        Real.exp (4 * (d : ℝ) * Real.exp 1 * β) := by
      have hsub_r : Finset.Icc b₀ K ⊆ Finset.range (K + 1) := by
        intro b hb; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hb).2; omega)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity)).trans
        (Real.sum_le_exp_of_nonneg (by positivity) (K + 1))
    calc Real.exp (-(b₀ : ℝ)) * ∑ b ∈ Finset.Icc b₀ K, (4 * (d : ℝ) * Real.exp 1 * β) ^ b / (b.factorial : ℝ)
        ≤ Real.exp (-(b₀ : ℝ)) * Real.exp (4 * (d : ℝ) * Real.exp 1 * β) :=
          mul_le_mul_of_nonneg_left hsum_exp (Real.exp_pos _).le
      _ = Real.exp (4 * (d : ℝ) * Real.exp 1 * β - (b₀ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K_jump : ℝ) - A) := Real.exp_le_exp.mpr (by linarith)
  calc ∑ _S ∈ J_γ.powerset, ∑ T ∈ (Finset.range K \ J_γ).powerset.filter (fun T => b₀ ≤ T.card),
        (2 * pEdge β N) ^ T.card
      = ((J_γ.powerset).card : ℝ) *
        ∑ T ∈ (Finset.range K \ J_γ).powerset.filter (fun T => b₀ ≤ T.card), (2 * pEdge β N) ^ T.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ K_jump * Real.exp (4 * (d : ℝ) * Real.exp 1 * β + (K_jump : ℝ) - A) :=
        mul_le_mul hS_card hT_sum (Finset.sum_nonneg (fun _ _ => pow_nonneg (by have := pEdge_pos hβ hN; positivity) _)) (by positivity)

end GoodTraj
end
end TothOCW
