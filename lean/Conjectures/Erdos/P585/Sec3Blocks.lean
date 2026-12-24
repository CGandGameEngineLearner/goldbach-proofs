import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.Sec3Regularization
import Conjectures.Erdos.P585.Sec3BlockAux
import Conjectures.Erdos.P585.RegularSubgraphs
import Conjectures.Erdos.P585.Sunflower
import Conjectures.Erdos.P585.Sec3Claim31

/-!
# Section 3 High-Degree Branch: Bucketing, Rao Sunflower, and Bounded Block Formation

This module formalizes the second half of Section 3 of Wang-Yu (`2612.05410v1`, pp. 3-4):
1. `weighted_geom_bucket_pigeonhole`: grouping high-degree vertices into geometric
   exponent intervals `(2^z, 2^{z * q_exp}]` preserving a `1 / p` fraction of total degree.
2. `dedup_hypergraph_of_k44Free`: deduplicating an `h`-uniform multihypergraph (`h ≥ 4`)
   in a `K_{4,4}`-free graph with at most a factor-of-3 loss.
3. `extract_q_regular_hypergraph`: greedy matching count + Rao sunflower extraction of a
   nonempty simple `q`-regular `h`-uniform subhypergraph.
4. `extract_bounded_block_subgraph_from_q_regular`: auxiliary co-degree graph, discarding
   bad labels via `sec3_good_labels_count`, independent Bernoulli(`h / q`) label sampling,
   and alteration yielding a bipartite subgraph with blocks of size `≤ 3`, Condition (2.1)
   up to `g₀`, max degree `≤ 6 h`, and average degree `≥ 2 h / 3`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Weighted Geometric Exponent Bucketing -/

/-- Weighted geometric exponent bucketing: given positive natural degrees in `[2^A, 2^B]`
on a finset `X_hi` with `0 < A ≤ B` and `1 < q_exp`, partitioning `log₂(deg)` into
`p = ⌈log(B / A) / log q_exp⌉ + 1` intervals `[A * q_exp^k, A * q_exp^(k+1))` yields a
bucket `X' ⊆ X_hi` capturing at least `1 / p` of the total degree sum. -/
theorem weighted_geom_bucket_pigeonhole {V : Type*} [DecidableEq V]
    (X_hi : Finset V) (deg : V → ℕ) (A B q_exp : ℝ)
    (hA : 0 < A) (_hAB : A ≤ B) (hq : 1 < q_exp)
    (hdeg : ∀ x ∈ X_hi, (2 : ℝ) ^ A ≤ (deg x : ℝ) ∧ (deg x : ℝ) ≤ (2 : ℝ) ^ B) :
    let p : ℕ := Nat.ceil (Real.log (B / A) / Real.log q_exp) + 1
    ∃ k < p, ∃ X' : Finset V,
      X' ⊆ X_hi ∧
      (∀ x ∈ X', (2 : ℝ) ^ (A * q_exp ^ k) ≤ (deg x : ℝ) ∧
        (deg x : ℝ) ≤ (2 : ℝ) ^ (A * q_exp ^ k * q_exp)) ∧
      (∑ x ∈ X_hi, (deg x : ℝ)) / (p : ℝ) ≤ ∑ x ∈ X', (deg x : ℝ) := by
  classical
  intro p
  set m : ℕ := Nat.ceil (Real.log (B / A) / Real.log q_exp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hq_pos : 0 < q_exp := by linarith
  have hlogq : 0 < Real.log q_exp := Real.log_pos hq
  let f : V → ℝ := fun x => Real.logb 2 (deg x : ℝ)
  have hf_bounds : ∀ x ∈ X_hi, A ≤ f x ∧ f x ≤ B := by
    intro x hx
    rcases hdeg x hx with ⟨hlo, hhi⟩
    have hd_pos : (0 : ℝ) < (deg x : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) A) hlo
    exact ⟨(Real.le_logb_iff_rpow_le (by norm_num) hd_pos).mpr hlo,
      (Real.logb_le_iff_le_rpow (by norm_num) hd_pos).mpr hhi⟩
  let bucket : ℕ → Finset V := fun k =>
    X_hi.filter (fun x => A * q_exp ^ k ≤ f x ∧ f x < A * q_exp ^ (k + 1))
  have hcover : ∀ x ∈ X_hi, ∃ k ∈ Finset.range p, x ∈ bucket k := by
    intro x hx
    rcases hf_bounds x hx with ⟨hlo, hhi⟩
    have hfx_pos : 0 < f x := lt_of_lt_of_le hA hlo
    have hdiv_ge1 : 1 ≤ f x / A := (one_le_div hA).mpr hlo
    have hdiv_pos : 0 < f x / A := div_pos hfx_pos hA
    have hrat_nn : 0 ≤ Real.log (f x / A) / Real.log q_exp :=
      div_nonneg (Real.log_nonneg hdiv_ge1) hlogq.le
    set k : ℕ := Nat.floor (Real.log (f x / A) / Real.log q_exp)
    have hk_le : (k : ℝ) ≤ Real.log (f x / A) / Real.log q_exp := Nat.floor_le hrat_nn
    have hk_lt : Real.log (f x / A) / Real.log q_exp < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlow : A * q_exp ^ k ≤ f x := by
      have h1 : (k : ℝ) * Real.log q_exp ≤ Real.log (f x / A) := (le_div_iff₀ hlogq).mp hk_le
      have h2 := Real.exp_le_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos k), Real.exp_log hdiv_pos] at h2
      have h3 := (le_div_iff₀ hA).mp h2
      linarith
    have hupp : f x < A * q_exp ^ (k + 1) := by
      have h1 : Real.log (f x / A) < ((k + 1 : ℕ) : ℝ) * Real.log q_exp := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hlogq).mp hk_lt
      have h2 := Real.exp_lt_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos (k + 1)), Real.exp_log hdiv_pos] at h2
      have h3 := (div_lt_iff₀ hA).mp h2
      linarith
    have hk_lt_p : k < p := by
      have hdiv_le : f x / A ≤ B / A := div_le_div_of_nonneg_right hhi hA.le
      have hlog_le : Real.log (f x / A) ≤ Real.log (B / A) := Real.log_le_log hdiv_pos hdiv_le
      have hrat_le : Real.log (f x / A) / Real.log q_exp ≤ (m : ℝ) :=
        le_trans (div_le_div_of_nonneg_right hlog_le hlogq.le) (Nat.le_ceil _)
      have hk_le_m : k ≤ m := Nat.floor_le_of_le hrat_le
      omega
    exact ⟨k, Finset.mem_range.mpr hk_lt_p, Finset.mem_filter.mpr ⟨hx, hlow, hupp⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) bucket := by
    intro k₁ _ k₂ _ hne
    change Disjoint (bucket k₁) (bucket k₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : q_exp ^ (k₁ + 1) ≤ q_exp ^ k₂ := pow_le_pow_right₀ hq.le hlt
      have hmul : A * q_exp ^ (k₁ + 1) ≤ A * q_exp ^ k₂ := mul_le_mul_of_nonneg_left hpow hA.le
      linarith
    · have hpow : q_exp ^ (k₂ + 1) ≤ q_exp ^ k₁ := pow_le_pow_right₀ hq.le hgt
      have hmul : A * q_exp ^ (k₂ + 1) ≤ A * q_exp ^ k₁ := mul_le_mul_of_nonneg_left hpow hA.le
      linarith
  have hunion : (Finset.range p).biUnion bucket = X_hi := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, _, hxk⟩
      exact (Finset.mem_filter.mp hxk).1
    · exact hcover x
  have hsum_eq : ∑ x ∈ X_hi, (deg x : ℝ) = ∑ k ∈ Finset.range p, ∑ x ∈ bucket k, (deg x : ℝ) := by
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hrange_ne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)
  rcases Finset.exists_max_image (Finset.range p) (fun k => ∑ x ∈ bucket k, (deg x : ℝ)) hrange_ne with
    ⟨k, hk_mem, hk_max⟩
  refine ⟨k, Finset.mem_range.mp hk_mem, bucket k, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxX, hlo, hhi⟩
    have hd_pos : (0 : ℝ) < (deg x : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) A) (hdeg x hxX).1
    have h1 : (2 : ℝ) ^ (A * q_exp ^ k) ≤ (deg x : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) hd_pos).mp hlo
    have hpow_eq : A * q_exp ^ (k + 1) = A * q_exp ^ k * q_exp := by rw [pow_succ]; ring
    have h2 : (deg x : ℝ) ≤ (2 : ℝ) ^ (A * q_exp ^ k * q_exp) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hd_pos).mp (by linarith)
    exact ⟨h1, h2⟩
  · have hsum_le : ∑ x ∈ X_hi, (deg x : ℝ) ≤ (p : ℝ) * ∑ x ∈ bucket k, (deg x : ℝ) := by
      rw [hsum_eq]
      calc
        ∑ j ∈ Finset.range p, ∑ x ∈ bucket j, (deg x : ℝ)
            ≤ ∑ _j ∈ Finset.range p, ∑ x ∈ bucket k, (deg x : ℝ) := Finset.sum_le_sum hk_max
        _ = (p : ℝ) * ∑ x ∈ bucket k, (deg x : ℝ) := by simp
    exact (div_le_iff₀ hp_pos).mpr (by linarith)

/-! ## Section 2: `K_{4,4}`-Free Deduplication of Labelled `h`-Uniform Multihypergraphs -/

/-- In a `K_{4,4}`-free graph, assigning an `h`-subset (`h ≥ 4`) of neighbors in `X'` to each
vertex `y ∈ Y'` (with `Disjoint X' Y'`, `Y'.Nonempty`) maps at most `3` labels to each
`h`-subset, so the deduplicated simple hypergraph `H_simp = Y'.image edgeOf` has cardinality
at least `|Y'| / 3` and admits an injective label selector `labelOf : Finset V → V`. -/
theorem dedup_hypergraph_of_k44Free {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (hfree : Spec.IsK44Free G)
    (X' Y' : Finset V) (hdisj : Disjoint X' Y') (hYne : Y'.Nonempty)
    (h : ℕ) (hh4 : 4 ≤ h)
    (edgeOf : V → Finset V)
    (hedge : ∀ y ∈ Y', edgeOf y ⊆ X' ∧ (edgeOf y).card = h ∧ ∀ x ∈ edgeOf y, G.Adj x y) :
    let H_simp : Finset (Finset V) := Y'.image edgeOf
    Y'.card ≤ 3 * H_simp.card ∧
    H_simp.Nonempty ∧
    (∀ e ∈ H_simp, e ⊆ X' ∧ e.card = h) ∧
    ∃ labelOf : Finset V → V,
      (∀ e ∈ H_simp, labelOf e ∈ Y' ∧ edgeOf (labelOf e) = e ∧ ∀ x ∈ e, G.Adj x (labelOf e)) ∧
      Set.InjOn labelOf (H_simp : Set (Finset V)) := by
  classical
  intro H_simp
  have hfiber_le3 : ∀ e ∈ H_simp, (Y'.filter (fun y => edgeOf y = e)).card ≤ 3 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨y₀, hy₀, rfl⟩
    have h4e : 4 ≤ (edgeOf y₀).card := by rw [(hedge y₀ hy₀).2.1]; omega
    rcases Finset.exists_subset_card_eq h4e with ⟨A, hAe, hAcard⟩
    by_contra hgt
    push Not at hgt
    rcases Finset.exists_subset_card_eq (show 4 ≤ (Y'.filter (fun y => edgeOf y = edgeOf y₀)).card by omega) with
      ⟨B, hBf, hBcard⟩
    have hAX' : A ⊆ X' := Finset.Subset.trans hAe (hedge y₀ hy₀).1
    have hBY' : B ⊆ Y' := Finset.Subset.trans hBf (Finset.filter_subset _ _)
    have hAB_disj : Disjoint A B := Disjoint.mono hAX' hBY' hdisj
    refine hfree A B hAB_disj hAcard hBcard ?_
    intro a ha b hb
    rcases Finset.mem_filter.mp (hBf hb) with ⟨hbY', hbeq⟩
    have ha_eb : a ∈ edgeOf b := by rw [hbeq]; exact hAe ha
    exact (hedge b hbY').2.2 a ha_eb
  have hcard : Y'.card ≤ 3 * H_simp.card := by
    have hpart : Y' = H_simp.biUnion (fun e => Y'.filter (fun y => edgeOf y = e)) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, H_simp, Finset.mem_image]
      constructor
      · intro hy
        exact ⟨edgeOf y, ⟨y, hy, rfl⟩, hy, rfl⟩
      · rintro ⟨_, _, hy, _⟩
        exact hy
    have hle : Y'.card ≤ ∑ e ∈ H_simp, (Y'.filter (fun y => edgeOf y = e)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion_le
    calc
      Y'.card ≤ ∑ e ∈ H_simp, (Y'.filter (fun y => edgeOf y = e)).card := hle
      _ ≤ ∑ _e ∈ H_simp, 3 := Finset.sum_le_sum hfiber_le3
      _ = 3 * H_simp.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hHne : H_simp.Nonempty := hYne.image edgeOf
  have hHprop : ∀ e ∈ H_simp, e ⊆ X' ∧ e.card = h := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
    exact ⟨(hedge y hy).1, (hedge y hy).2.1⟩
  rcases hYne with ⟨y_def, _⟩
  let labelOf : Finset V → V := fun e =>
    if he : ∃ y ∈ Y', edgeOf y = e then Classical.choose he else y_def
  have hlabel_spec : ∀ e ∈ H_simp, labelOf e ∈ Y' ∧ edgeOf (labelOf e) = e ∧ ∀ x ∈ e, G.Adj x (labelOf e) := by
    intro e he
    have hex : ∃ y ∈ Y', edgeOf y = e := Finset.mem_image.mp he
    have hspec := Classical.choose_spec hex
    have hval : labelOf e = Classical.choose hex := by simp only [labelOf, hex, ↓reduceDIte]
    rw [hval]
    refine ⟨hspec.1, hspec.2, fun x hx => ?_⟩
    rw [← hspec.2] at hx
    exact (hedge _ hspec.1).2.2 x hx
  have hlabel_inj : Set.InjOn labelOf (H_simp : Set (Finset V)) := by
    intro e₁ he₁ e₂ he₂ hEq
    have h1 := (hlabel_spec e₁ he₁).2.1
    have h2 := (hlabel_spec e₂ he₂).2.1
    rw [← h1, hEq, h2]
  exact ⟨hcard, hHne, hHprop, labelOf, hlabel_spec, hlabel_inj⟩

/-! ## Section 3: Rao Sunflower Extraction of a Simple `q`-Regular `h`-Uniform Hypergraph -/

private lemma mem_unorderedMatchings_iff {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {l : ℕ} {M : Finset (Finset V)} :
    M ∈ unorderedMatchings H l ↔
      (M ⊆ H ∧ M.card = l) ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
  simp [unorderedMatchings, Finset.mem_filter, Finset.mem_powersetCard]

private lemma sunflower_matchings_to_q_regular {V : Type*} [DecidableEq V]
    {X' W : Finset V} {H_simp : Finset (Finset V)} {𝒢 : Finset (Finset (Finset V))}
    {Core : Finset (Finset V)} {h l q : ℕ}
    (hHunif : ∀ e ∈ H_simp, e.card = h)
    (hWX' : W ⊆ X')
    (hq : 2 ≤ q)
    (h𝒢card : 𝒢.card = q)
    (hCore : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A ≠ B → A ∩ B = Core)
    (hM_props : ∀ M ∈ 𝒢,
      M ⊆ H_simp ∧ M.card = l ∧ M.biUnion id = W ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)) :
    ∃ (W_rem : Finset V) (E_reg : Finset (Finset V)),
      W_rem ⊆ X' ∧
      h ≤ W_rem.card ∧
      E_reg ⊆ H_simp ∧
      (∀ e ∈ E_reg, e ⊆ W_rem ∧ e.card = h) ∧
      (∀ x ∈ W_rem, (E_reg.filter (fun e => x ∈ e)).card = q) ∧
      h * E_reg.card = q * W_rem.card := by
  rcases Finset.one_lt_card.mp (by omega : 1 < 𝒢.card) with ⟨M₁, hM₁, M₂, hM₂, hM₁₂⟩
  have hCore_sub : ∀ M ∈ 𝒢, Core ⊆ M := by
    intro M hM
    by_cases hMM₁ : M = M₁
    · subst hMM₁
      rw [← hCore M hM M₂ hM₂ hM₁₂]
      exact Finset.inter_subset_left
    · rw [← hCore M hM M₁ hM₁ hMM₁]
      exact Finset.inter_subset_left
  have hCore_lt : Core.card < l := by
    have hsub1 : Core ⊆ M₁ := hCore_sub M₁ hM₁
    have hne : Core ≠ M₁ := by
      intro hEq
      have hM₁subM₂ : M₁ ⊆ M₂ := by
        rw [← hEq, ← hCore M₁ hM₁ M₂ hM₂ hM₁₂]
        exact Finset.inter_subset_right
      have hM₁eq : M₁ = M₂ := Finset.eq_of_subset_of_card_le hM₁subM₂
        (by rw [(hM_props M₁ hM₁).2.1, (hM_props M₂ hM₂).2.1])
      exact hM₁₂ hM₁eq
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne⟩)
    rwa [(hM_props M₁ hM₁).2.1] at hlt
  let W_rem : Finset V := W \ Core.biUnion id
  let E_reg : Finset (Finset V) := 𝒢.biUnion (fun M => M \ Core)
  have hM_rem_union : ∀ M ∈ 𝒢, (M \ Core).biUnion id = W_rem := by
    intro M hM
    rcases hM_props M hM with ⟨_, _, hMbi, hMdisj⟩
    ext x
    simp only [Finset.mem_biUnion, id_eq, W_rem, Finset.mem_sdiff]
    constructor
    · rintro ⟨e, ⟨heM, heCore⟩, hxe⟩
      refine ⟨?_, ?_⟩
      · rw [← hMbi]
        exact Finset.mem_biUnion.mpr ⟨e, heM, hxe⟩
      · rintro ⟨e', he'Core, hxe'⟩
        have he'M : e' ∈ M := hCore_sub M hM he'Core
        have hne : e ≠ e' := fun hEq => heCore (hEq ▸ he'Core)
        exact Finset.disjoint_left.mp (hMdisj e heM e' he'M hne) hxe hxe'
    · rintro ⟨hxW, hxnot⟩
      rw [← hMbi] at hxW
      rcases Finset.mem_biUnion.mp hxW with ⟨e, heM, hxe⟩
      refine ⟨e, ⟨heM, ?_⟩, hxe⟩
      intro heCore
      exact hxnot ⟨e, heCore, hxe⟩
  have hE_sub : E_reg ⊆ H_simp := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨M, hM, heM⟩
    exact (hM_props M hM).1 (Finset.mem_sdiff.mp heM).1
  have hE_in_W : ∀ e ∈ E_reg, e ⊆ W_rem ∧ e.card = h := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨M, hM, heM⟩
    refine ⟨?_, hHunif e (hE_sub he)⟩
    intro x hx
    rw [← hM_rem_union M hM]
    exact Finset.mem_biUnion.mpr ⟨e, heM, hx⟩
  have hW_rem_sub : W_rem ⊆ X' := Finset.Subset.trans Finset.sdiff_subset hWX'
  have hW_rem_card : h ≤ W_rem.card := by
    have hdiff_ne : (M₁ \ Core).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (hCore_sub M₁ hM₁), (hM_props M₁ hM₁).2.1]
      omega
    rcases hdiff_ne with ⟨e₀, he₀⟩
    have he₀E : e₀ ∈ E_reg := Finset.mem_biUnion.mpr ⟨M₁, hM₁, he₀⟩
    have hsub := (hE_in_W e₀ he₀E).1
    have hcard := (hE_in_W e₀ he₀E).2
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hreg : ∀ x ∈ W_rem, (E_reg.filter (fun e => x ∈ e)).card = q := by
    intro x hx
    have hex_uniq : ∀ M ∈ 𝒢, ∃! e, e ∈ M \ Core ∧ x ∈ e := by
      intro M hM
      have hxM : x ∈ (M \ Core).biUnion id := (hM_rem_union M hM).symm ▸ hx
      rcases Finset.mem_biUnion.mp hxM with ⟨e, he, hxe⟩
      refine ⟨e, ⟨he, hxe⟩, ?_⟩
      rintro e' ⟨he', hxe'⟩
      by_contra hne
      exact Finset.disjoint_left.mp
        ((hM_props M hM).2.2.2 e' (Finset.mem_sdiff.mp he').1 e (Finset.mem_sdiff.mp he).1 hne)
        hxe' hxe
    rw [← h𝒢card]
    symm
    refine Finset.card_bij (fun M hM => Classical.choose (hex_uniq M hM)) ?_ ?_ ?_
    · intro M hM
      have hspec := (Classical.choose_spec (hex_uniq M hM)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨M, hM, hspec.1⟩, hspec.2⟩
    · intro M₁' hM₁' M₂' hM₂' hEq
      by_contra hne
      have h1 := (Classical.choose_spec (hex_uniq M₁' hM₁')).1.1
      have h2 := (Classical.choose_spec (hex_uniq M₂' hM₂')).1.1
      rw [← hEq] at h2
      have hmemInter : Classical.choose (hex_uniq M₁' hM₁') ∈ M₁' ∩ M₂' :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩
      rw [hCore M₁' hM₁' M₂' hM₂' hne] at hmemInter
      exact (Finset.mem_sdiff.mp h1).2 hmemInter
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hxe⟩
      rcases Finset.mem_biUnion.mp heE with ⟨M, hM, heM⟩
      refine ⟨M, hM, ?_⟩
      exact ((Classical.choose_spec (hex_uniq M hM)).2 e ⟨heM, hxe⟩).symm
  have hdouble : h * E_reg.card = q * W_rem.card := by
    have h1 : ∑ e ∈ E_reg, e.card = h * E_reg.card := by
      have hcongr : ∑ e ∈ E_reg, e.card = ∑ _e ∈ E_reg, h :=
        Finset.sum_congr rfl fun e he => (hE_in_W e he).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ e ∈ E_reg, e.card = ∑ x ∈ W_rem, (E_reg.filter (fun e => x ∈ e)).card := by
      have hL : ∑ e ∈ E_reg, e.card = ∑ e ∈ E_reg, ∑ x ∈ W_rem, if x ∈ e then 1 else 0 := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.card_filter]
        congr 1
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(hE_in_W e he).1 h, h⟩, fun h => h.2⟩
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    have h3 : ∑ x ∈ W_rem, (E_reg.filter (fun e => x ∈ e)).card = q * W_rem.card := by
      have hcongr := Finset.sum_congr rfl fun x hx => hreg x hx
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  exact ⟨W_rem, E_reg, hW_rem_sub, hW_rem_card, hE_sub, hE_in_W, hreg, hdouble⟩

/-- Greedy matching count + Rao sunflower extraction (Wang-Yu p. 4):
any `h`-uniform hypergraph `H_simp` on `X'` with max vertex degree `≤ Δ_H`, `l = |H_simp| / (2 h Δ_H) ≥ 1`,
and `(C_rao * q * log (q * l + 2)) ^ l < (|H_simp| / (2 l)) ^ l / C(|X'|, h * l)` contains a
nonempty simple `q`-regular `h`-uniform subhypergraph `E_reg ⊆ H_simp` on some `W_rem ⊆ X'`
with `h ≤ |W_rem|` and `h * |E_reg| = q * |W_rem|`. -/
theorem extract_q_regular_hypergraph {V : Type} [DecidableEq V]
    {X' : Finset V} {H_simp : Finset (Finset V)} {h Δ_H q : ℕ} {C_rao : ℝ}
    (hrao : ∀ (w p : ℕ), 1 ≤ w → 2 ≤ p →
      ∀ F : Finset (Finset (Finset V)), (∀ S ∈ F, S.card = w) →
      (C_rao * (p : ℝ) * Real.log ((p : ℝ) * (w : ℝ) + 2)) ^ w < (F.card : ℝ) →
      ∃ G ⊆ F, IsSunflower p G)
    (hh : 1 ≤ h) (hq : 2 ≤ q) (hHne : H_simp.Nonempty)
    (hHX : ∀ e ∈ H_simp, e ⊆ X')
    (hHunif : ∀ e ∈ H_simp, e.card = h)
    (hdeg : ∀ v : V, (H_simp.filter (fun e => v ∈ e)).card ≤ Δ_H)
    (hl1 : 1 ≤ H_simp.card / (2 * h * Δ_H))
    (hsun :
      let l : ℕ := H_simp.card / (2 * h * Δ_H)
      (C_rao * (q : ℝ) * Real.log ((q : ℝ) * (l : ℝ) + 2)) ^ l <
        ((H_simp.card : ℝ) / (2 * (l : ℝ))) ^ l / (Nat.choose X'.card (h * l) : ℝ)) :
    ∃ (W_rem : Finset V) (E_reg : Finset (Finset V)),
      W_rem ⊆ X' ∧
      h ≤ W_rem.card ∧
      E_reg ⊆ H_simp ∧
      (∀ e ∈ E_reg, e ⊆ W_rem ∧ e.card = h) ∧
      (∀ x ∈ W_rem, (E_reg.filter (fun e => x ∈ e)).card = q) ∧
      h * E_reg.card = q * W_rem.card := by
  let l : ℕ := H_simp.card / (2 * h * Δ_H)
  have hcond : 2 * l * h * Δ_H ≤ H_simp.card := by
    have hmul : 2 * l * h * Δ_H = l * (2 * h * Δ_H) := by ring
    rw [hmul]
    exact Nat.div_mul_le_self H_simp.card (2 * h * Δ_H)
  rcases greedy_matching_count hh hl1 hHne hHX hHunif hdeg hcond with ⟨_, _, W, hWpow, hWcount⟩
  have hstep : ∀ (ℱ : Finset (Finset (Finset V))),
      (∀ M, M ∈ ℱ ↔ M ∈ unorderedMatchings H_simp l ∧ M.biUnion id = W) →
      ((H_simp.card : ℝ) / (2 * (l : ℝ))) ^ l / (Nat.choose X'.card (h * l) : ℝ) ≤ (ℱ.card : ℝ) →
      ∃ (W_rem : Finset V) (E_reg : Finset (Finset V)),
        W_rem ⊆ X' ∧ h ≤ W_rem.card ∧ E_reg ⊆ H_simp ∧
        (∀ e ∈ E_reg, e ⊆ W_rem ∧ e.card = h) ∧
        (∀ x ∈ W_rem, (E_reg.filter (fun e => x ∈ e)).card = q) ∧
        h * E_reg.card = q * W_rem.card := by
    intro ℱ hℱ_mem hℱ_lo
    have hℱ_unif : ∀ M ∈ ℱ, M.card = l := fun M hM =>
      ((mem_unorderedMatchings_iff.mp (hℱ_mem M |>.mp hM).1).1).2
    have hℱ_card : (C_rao * (q : ℝ) * Real.log ((q : ℝ) * (l : ℝ) + 2)) ^ l < (ℱ.card : ℝ) :=
      lt_of_lt_of_le hsun hℱ_lo
    rcases hrao l q hl1 hq ℱ hℱ_unif hℱ_card with ⟨𝒢, h𝒢sub, h𝒢card, Core, hCore⟩
    have hM_props : ∀ M ∈ 𝒢,
        M ⊆ H_simp ∧ M.card = l ∧ M.biUnion id = W ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
      intro M hM
      rcases (hℱ_mem M).mp (h𝒢sub hM) with ⟨hMunord, hMbi⟩
      rcases mem_unorderedMatchings_iff.mp hMunord with ⟨⟨hMsub, hMcard⟩, hMdisj⟩
      exact ⟨hMsub, hMcard, hMbi, hMdisj⟩
    exact sunflower_matchings_to_q_regular hHunif (Finset.mem_powersetCard.mp hWpow).1 hq
      h𝒢card hCore hM_props
  exact hstep _ (fun _ => Finset.mem_filter) hWcount

/-! ## Section 4: Block Formation and Independent Label Sampling -/

/-- Helper: counting alternating vertex-label walk tuples of length `m` in a `q`-regular
`h`-uniform hypergraph `α`. -/
lemma card_alt_path_tuples_le {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (inc : W → α → Prop) [DecidableRel inc] (h q : ℕ)
    (hdegW : ∀ x : W, (Finset.univ.filter (fun a : α => inc x a)).card ≤ q)
    (hdegA : ∀ a : α, (Finset.univ.filter (fun x : W => inc x a)).card ≤ h) :
    ∀ m : ℕ,
      ((Finset.univ : Finset ((Fin (m + 1) → W) × (Fin m → α))).filter (fun p =>
        ∀ t : Fin m, inc (p.1 t.castSucc) (p.2 t) ∧ inc (p.1 t.succ) (p.2 t))).card ≤
        Fintype.card W * (h * q) ^ m := by
  intro m
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    have hinj : ((Finset.univ : Finset ((Fin 1 → W) × (Fin 0 → α))).filter (fun p =>
        ∀ t : Fin 0, inc (p.1 t.castSucc) (p.2 t) ∧ inc (p.1 t.succ) (p.2 t))).card ≤
        (Finset.univ : Finset W).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1 0) (fun _ _ => Finset.mem_univ _) ?_
      intro p₁ _ p₂ _ hEq
      ext i
      · have hi : i = 0 := Fin.eq_zero i
        rw [hi]; exact hEq
      · exact i.elim0
    simp
  | succ m ih =>
    let Prev := (Finset.univ : Finset ((Fin (m + 1) → W) × (Fin m → α))).filter (fun p =>
      ∀ t : Fin m, inc (p.1 t.castSucc) (p.2 t) ∧ inc (p.1 t.succ) (p.2 t))
    let Curr := (Finset.univ : Finset ((Fin (m + 2) → W) × (Fin (m + 1) → α))).filter (fun p =>
      ∀ t : Fin (m + 1), inc (p.1 t.castSucc) (p.2 t) ∧ inc (p.1 t.succ) (p.2 t))
    let Step (x : W) : Finset (α × W) :=
      (Finset.univ.filter (fun a : α => inc x a)).sigma (fun a => Finset.univ.filter (fun y : W => inc y a))
        |>.image (fun z => (z.1, z.2))
    have hStep_card : ∀ x : W, (Step x).card ≤ h * q := by
      intro x
      calc
        (Step x).card ≤ ((Finset.univ.filter (fun a : α => inc x a)).sigma
            (fun a => Finset.univ.filter (fun y : W => inc y a))).card := Finset.card_image_le
        _ = ∑ a ∈ Finset.univ.filter (fun a : α => inc x a),
              (Finset.univ.filter (fun y : W => inc y a)).card := Finset.card_sigma _ _
        _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : α => inc x a), h :=
              Finset.sum_le_sum fun a _ => hdegA a
        _ = (Finset.univ.filter (fun a : α => inc x a)).card * h := by simp
        _ ≤ q * h := Nat.mul_le_mul_right h (hdegW x)
        _ = h * q := mul_comm _ _
    let Ext := Prev.sigma (fun p => Step (p.1 (Fin.last m)))
    have hinj : Curr.card ≤ Ext.card := by
      refine Finset.card_le_card_of_injOn
        (fun p => ⟨(fun i : Fin (m + 1) => p.1 i.castSucc, fun t : Fin m => p.2 t.castSucc),
          (p.2 (Fin.last m), p.1 (Fin.last (m + 1)))⟩) ?_ ?_
      · intro p hp
        have hcond := (Finset.mem_filter.mp hp).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => hcond t.castSucc⟩, ?_⟩
        have hlast := hcond (Fin.last m)
        exact Finset.mem_image.mpr ⟨⟨p.2 (Fin.last m), p.1 (Fin.last (m + 1))⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast.2⟩⟩, rfl⟩
      · intro p₁ _ p₂ _ hEq
        have hf := congrArg Sigma.fst hEq
        have hs : (p₁.2 (Fin.last m), p₁.1 (Fin.last (m + 1))) =
            (p₂.2 (Fin.last m), p₂.1 (Fin.last (m + 1))) := by
          have := congrArg Sigma.snd hEq
          simpa using this
        have hf1 := congrArg Prod.fst hf
        have hf2 := congrArg Prod.snd hf
        apply Prod.ext
        · funext i
          refine Fin.lastCases ?_ ?_ i
          · exact congrArg Prod.snd hs
          · intro j
            exact congrFun hf1 j
        · funext t
          refine Fin.lastCases ?_ ?_ t
          · exact congrArg Prod.fst hs
          · intro j
            exact congrFun hf2 j
    have hExt_card : Ext.card ≤ Prev.card * (h * q) := by
      rw [Finset.card_sigma]
      calc
        ∑ p ∈ Prev, (Step (p.1 (Fin.last m))).card
            ≤ ∑ _p ∈ Prev, h * q := Finset.sum_le_sum fun p _ => hStep_card (p.1 (Fin.last m))
        _ = Prev.card * (h * q) := by simp
    rw [pow_succ, ← mul_assoc]
    exact le_trans hinj (le_trans hExt_card (Nat.mul_le_mul_right (h * q) ih))

/-- Helper: in a bipartite graph, vertices at even distance along a walk starting in `R` lie
in `R`, and vertices at odd distance lie in `L`. -/
lemma bipartite_walk_getVert_parity {V : Type*} {G : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts G L R) {u v : V} (p : G.Walk u v) (huR : u ∈ R) :
    ∀ i ≤ p.length, (Even i → p.getVert i ∈ R) ∧ (Odd i → p.getVert i ∈ L) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun _ => by simpa using huR, fun h => False.elim (by rcases h with ⟨k, hk⟩; omega)⟩
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) :=
      p.adj_getVert_succ (by omega)
    constructor
    · intro hev
      have hodd : Odd i := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      exact hbip.adj_mem_right_of_mem_left hadj (hprev.2 hodd)
    · intro hodd
      have hev : Even i := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      exact hbip.adj_mem_left_of_mem_right hadj (hprev.1 hev)

/-- Helper: in a cycle `q : G.Walk y y`, every edge `s(y, x) ∈ q.edges` satisfies
`x = q.getVert 1 ∨ x = q.getVert (q.length - 1)`. -/
lemma cycle_incident_vert_eq_first_or_last {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {y x : V} (q : G.Walk y y) (hq : q.IsCycle) (he : s(y, x) ∈ q.edges) :
    x = q.getVert 1 ∨ x = q.getVert (q.length - 1) := by
  rw [walk_edges_eq_map_walkDirSteps, List.mem_map] at he
  rcases he with ⟨e, he_mem, hsym⟩
  rcases List.mem_iff_getElem.mp he_mem with ⟨idx, hidx, rfl⟩
  rw [walkDirSteps_getElem q idx hidx] at hsym
  have hlen : (walkDirSteps q).length = q.length := walkDirSteps_length q
  have hidx_lt : idx < q.length := by omega
  have h3 : 3 ≤ q.length := hq.three_le_length
  have hget_tail : ∀ k : ℕ, 1 ≤ k → k < q.length → q.getVert k ≠ y := by
    intro k hk1 hklt hEq
    have hnodup : q.support.tail.Nodup := hq.support_nodup
    have hlen_supp : q.support.length = q.length + 1 := q.length_support
    have hlen_tail : q.support.tail.length = q.length := by
      rw [List.length_tail, hlen_supp]; omega
    have hk_in : k - 1 < q.support.tail.length := by omega
    have hlast_in : q.length - 1 < q.support.tail.length := by omega
    have hne_idx : k - 1 ≠ q.length - 1 := by omega
    have hget_eq : ∀ t (ht : t < q.support.tail.length),
        q.support.tail[t] = q.getVert (t + 1) := by
      intro t ht
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
    have h1 : q.support.tail[k - 1]'hk_in = y := by
      rw [hget_eq (k - 1) hk_in, show k - 1 + 1 = k by omega, hEq]
    have h2 : q.support.tail[q.length - 1]'hlast_in = y := by
      rw [hget_eq (q.length - 1) hlast_in, show q.length - 1 + 1 = q.length by omega, q.getVert_length]
    have hidx_eq : (⟨k - 1, hk_in⟩ : Fin q.support.tail.length) = ⟨q.length - 1, hlast_in⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (h1.trans h2.symm)
    exact hne_idx (congrArg Fin.val hidx_eq)
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hidx0 : idx = 0
    · left
      subst hidx0
      exact h2.symm
    · exact False.elim (hget_tail idx (by omega) hidx_lt h1)
  · by_cases hidxlast : idx + 1 = q.length
    · right
      have : idx = q.length - 1 := by omega
      rw [← this]
      exact h1.symm
    · exact False.elim (hget_tail (idx + 1) (by omega) (by omega) h2)

set_option maxHeartbeats 2400000 in
/-- Section 3 p. 4 Block Formation & Label Sampling:
from a nonempty simple `q`-regular `h`-uniform hypergraph `(W_rem, E_reg)` embedded in a
`K_{4,4}`-free graph `G` with injective labels in `Y'` (`Disjoint W_rem Y'`), under the
margin conditions `h ≤ q`, `192 * h ^ 4 ≤ q ^ (1 / 4)`, and `g₀ * log h + log 16 ≤ log q / 4`,
there exists a nonempty bipartite subgraph `G_inc` of `G` with a `BlockPartition` of block
size `≤ 3`, satisfying Condition (2.1) up to `g₀`, average degree `≥ 2 * h / 3`, and
maximum degree `≤ 6 * h`. -/
theorem extract_bounded_block_subgraph_from_q_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : Spec.IsK44Free G)
    (W_rem Y' : Finset V) (hdisj : Disjoint W_rem Y')
    (E_reg : Finset (Finset V)) (h q g₀ : ℕ)
    (hh4 : 4 ≤ h) (hWcard : h ≤ W_rem.card)
    (hEinW : ∀ e ∈ E_reg, e ⊆ W_rem ∧ e.card = h)
    (hqreg : ∀ x ∈ W_rem, (E_reg.filter (fun e => x ∈ e)).card = q)
    (hdouble : h * E_reg.card = q * W_rem.card)
    (labelOf : Finset V → V)
    (hlabel : ∀ e ∈ E_reg, labelOf e ∈ Y' ∧ ∀ x ∈ e, G.Adj x (labelOf e))
    (hlabel_inj : Set.InjOn labelOf (E_reg : Set (Finset V)))
    (hhq : h ≤ q)
    (hmargin_good : 192 * (h : ℝ) ^ 4 ≤ (q : ℝ) ^ ((1 : ℝ) / 4))
    (hmargin_cyc : (g₀ : ℝ) * Real.log (h : ℝ) + Real.log 16 ≤ Real.log (q : ℝ) / 4) :
    ∃ (V_inc : Finset V) (G_inc : SimpleGraph V_inc) (_ : DecidableRel G_inc.Adj)
      (L_inc R_inc : Set V_inc) (_ : DecidablePred (· ∈ L_inc)) (_ : DecidablePred (· ∈ R_inc))
      (bp : BlockPartition G_inc L_inc R_inc 3),
      V_inc.Nonempty ∧
      (∀ u v : V_inc, G_inc.Adj u v → G.Adj u.1 v.1) ∧
      bp.SatisfiesCycleCond g₀ ∧
      (2 * (h : ℝ) / 3) * (Fintype.card V_inc : ℝ) ≤ 2 * (G_inc.edgeFinset.card : ℝ) ∧
      (∀ v : V_inc, (G_inc.degree v : ℝ) ≤ 6 * (h : ℝ)) := by
  classical
  let N : ℕ := W_rem.card
  have hN_pos : 0 < N := by omega
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hhR_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  -- 1. Auxiliary co-degree graph `Aux` on `W_rem`.
  let Aux : SimpleGraph ↑(W_rem : Set V) :=
    { Adj := fun u v => u ≠ v ∧
        (q : ℝ) ^ ((3 : ℝ) / 4) ≤ ((E_reg.filter (fun e => u.1 ∈ e ∧ v.1 ∈ e)).card : ℝ)
      symm := ⟨fun u v ⟨hne, hle⟩ => ⟨hne.symm, by
        have hEq : E_reg.filter (fun e => v.1 ∈ e ∧ u.1 ∈ e) =
            E_reg.filter (fun e => u.1 ∈ e ∧ v.1 ∈ e) := by
          ext e; simp [and_comm]
        rw [hEq]; exact hle⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let Δ_aux : ℕ := Nat.floor ((h : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 4))
  have hAux_deg : ∀ u : ↑(W_rem : Set V), Aux.degree u ≤ Δ_aux := by
    intro u
    have hsum_lo : (Aux.degree u : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) ≤
        ∑ v ∈ Aux.neighborFinset u, ((E_reg.filter (fun e => u.1 ∈ e ∧ v.1 ∈ e)).card : ℝ) := by
      calc
        (Aux.degree u : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4)
            = ∑ _v ∈ Aux.neighborFinset u, (q : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [Finset.sum_const, Aux.card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Aux.neighborFinset u, ((E_reg.filter (fun e => u.1 ∈ e ∧ v.1 ∈ e)).card : ℝ) :=
              Finset.sum_le_sum fun v hv => ((Aux.mem_neighborFinset u v).1 hv).2
    have hsum_hi : ∑ v ∈ Aux.neighborFinset u, (E_reg.filter (fun e => u.1 ∈ e ∧ v.1 ∈ e)).card ≤
        h * q := by
      have hswap :
          ∑ v ∈ Aux.neighborFinset u, (E_reg.filter (fun e => u.1 ∈ e ∧ v.1 ∈ e)).card =
          ∑ e ∈ E_reg.filter (fun e => u.1 ∈ e), ((Aux.neighborFinset u).filter (fun v => v.1 ∈ e)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hu : u.1 ∈ e
        · simp [hu]
        · simp [hu]
      rw [hswap]
      calc
        ∑ e ∈ E_reg.filter (fun e => u.1 ∈ e), ((Aux.neighborFinset u).filter (fun v => v.1 ∈ e)).card
            ≤ ∑ e ∈ E_reg.filter (fun e => u.1 ∈ e), e.card := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hsub : ((Aux.neighborFinset u).filter (fun v => v.1 ∈ e)).image Subtype.val ⊆ e := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
                exact (Finset.mem_filter.mp hv).2
              rw [← Finset.card_image_of_injective _ Subtype.val_injective]
              exact Finset.card_le_card hsub
        _ = ∑ _e ∈ E_reg.filter (fun e => u.1 ∈ e), h :=
              Finset.sum_congr rfl fun e he => (hEinW e (Finset.mem_filter.mp he).1).2
        _ = (E_reg.filter (fun e => u.1 ∈ e)).card * h := by simp
        _ = h * q := by rw [hqreg u.1 u.2, mul_comm]
    have hsum_hiR : (Aux.degree u : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) ≤ (h : ℝ) * (q : ℝ) :=
      le_trans hsum_lo (by exact_mod_cast hsum_hi)
    have hdeg_le : (Aux.degree u : ℝ) ≤ (h : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 4) := by
      have hq34_pos : 0 < (q : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hqR_pos _
      have hq_split : (q : ℝ) = (q : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hqR_pos]
        norm_num
      have hmul : (Aux.degree u : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) ≤
          ((h : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 4)) * (q : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [mul_assoc, ← hq_split]
        exact hsum_hiR
      exact le_of_mul_le_mul_right hmul hq34_pos
    exact Nat.le_floor hdeg_le
  -- 2. Discard bad labels containing connected 4-subsets of `Aux`.
  let N_map : ↑(E_reg : Set (Finset V)) → Finset ↑(W_rem : Set V) :=
    fun e => Finset.univ.filter (fun x : ↑(W_rem : Set V) => x.1 ∈ e.1)
  have hK44_aux : ∀ S ∈ connectedSubsets Aux 4,
      (Finset.univ.filter (fun e : ↑(E_reg : Set (Finset V)) => S ⊆ N_map e)).card ≤ 3 := by
    intro S hS
    simp only [connectedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hScard : S.card = 4 := hS.1
    by_contra hgt
    have h4le : 4 ≤ (Finset.univ.filter (fun e : ↑(E_reg : Set (Finset V)) => S ⊆ N_map e)).card :=
      Nat.succ_le_of_lt (lt_of_not_ge hgt)
    rcases Finset.exists_subset_card_eq h4le with
      ⟨T, hTf, hTcard⟩
    let A : Finset V := S.image Subtype.val
    let B : Finset V := T.image (fun e => labelOf e.1)
    have hAcard : A.card = 4 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hScard]
    have hBcard : B.card = 4 := by
      rw [Finset.card_image_of_injOn, hTcard]
      intro e₁ _ e₂ _ hEq
      exact Subtype.ext (hlabel_inj e₁.2 e₂.2 hEq)
    have hAB_disj : Disjoint A B := by
      refine Disjoint.mono ?_ ?_ hdisj
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
        exact x.2
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨e, _, rfl⟩
        exact (hlabel e.1 e.2).1
    refine hfree A B hAB_disj hAcard hBcard ?_
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨e, heT, rfl⟩
    have hx_in_e : x.1 ∈ e.1 := (Finset.mem_filter.mp ((Finset.mem_filter.mp (hTf heT)).2 hxS)).2
    exact (hlabel e.1 e.2).2 x.1 hx_in_e
  rcases sec3_good_labels_count Aux N_map hK44_aux with ⟨E_good, hEgood_card, _, hEgood_comp⟩
  have hconn4_le : ((connectedSubsets Aux 4).card : ℝ) ≤
      16 * (N : ℝ) * (h : ℝ) ^ 3 * (q : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 := card_connected_4subsets_le Aux Δ_aux hAux_deg
    have h1R : ((connectedSubsets Aux 4).card : ℝ) ≤ 16 * (N : ℝ) * (Δ_aux : ℝ) ^ 3 := by
      have hWcard_eq : Fintype.card ↑(W_rem : Set V) = N := Fintype.card_coe W_rem
      rw [hWcard_eq] at h1
      exact_mod_cast h1
    have hΔle : (Δ_aux : ℝ) ≤ (h : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hΔ3 : (Δ_aux : ℝ) ^ 3 ≤ (h : ℝ) ^ 3 * (q : ℝ) ^ ((3 : ℝ) / 4) := by
      calc
        (Δ_aux : ℝ) ^ 3 ≤ ((h : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hΔle 3
        _ = (h : ℝ) ^ 3 * ((q : ℝ) ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) := mul_pow _ _ 3
        _ = (h : ℝ) ^ 3 * (q : ℝ) ^ ((3 : ℝ) / 4) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqR_pos.le]
          norm_num
    calc
      ((connectedSubsets Aux 4).card : ℝ) ≤ 16 * (N : ℝ) * (Δ_aux : ℝ) ^ 3 := h1R
      _ ≤ 16 * (N : ℝ) * ((h : ℝ) ^ 3 * (q : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hΔ3 (by positivity)
      _ = 16 * (N : ℝ) * (h : ℝ) ^ 3 * (q : ℝ) ^ ((3 : ℝ) / 4) := by ring
  have hEgood_lower : 3 * (N : ℝ) * (q : ℝ) / (4 * (h : ℝ)) ≤ (E_good.card : ℝ) := by
    have hEreg_eq : (E_reg.card : ℝ) = (N : ℝ) * (q : ℝ) / (h : ℝ) := by
      have hcast : (h : ℝ) * (E_reg.card : ℝ) = (q : ℝ) * (N : ℝ) := by exact_mod_cast hdouble
      rw [eq_div_iff hhR_pos.ne']
      linarith
    have hsubR : (E_reg.card : ℝ) - 3 * ((connectedSubsets Aux 4).card : ℝ) ≤ (E_good.card : ℝ) := by
      have hnat : E_reg.card ≤ E_good.card + 3 * (connectedSubsets Aux 4).card := by
        have hF : Fintype.card ↑(E_reg : Set (Finset V)) = E_reg.card := Fintype.card_coe E_reg
        rw [hF] at hEgood_card
        omega
      have hcast : (E_reg.card : ℝ) ≤ (E_good.card : ℝ) + 3 * ((connectedSubsets Aux 4).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hbad_le : 3 * ((connectedSubsets Aux 4).card : ℝ) ≤ (N : ℝ) * (q : ℝ) / (4 * (h : ℝ)) := by
      have hq_split : (q : ℝ) = (q : ℝ) ^ ((3 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hqR_pos]; norm_num
      have h1 : 48 * (N : ℝ) * (h : ℝ) ^ 3 * (q : ℝ) ^ ((3 : ℝ) / 4) * (4 * (h : ℝ)) ≤ (N : ℝ) * (q : ℝ) := by
        have hprod : 48 * (N : ℝ) * (h : ℝ) ^ 3 * (q : ℝ) ^ ((3 : ℝ) / 4) * (4 * (h : ℝ)) =
            (N : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (192 * (h : ℝ) ^ 4) := by ring
        rw [hprod]
        calc
          (N : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (192 * (h : ℝ) ^ 4)
              ≤ (N : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left hmargin_good
                  (mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hqR_pos.le _))
          _ = (N : ℝ) * ((q : ℝ) ^ ((3 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ = (N : ℝ) * (q : ℝ) := by rw [← hq_split]
      rw [le_div_iff₀ (by positivity : 0 < 4 * (h : ℝ))]
      nlinarith
    have hfrac : (N : ℝ) * (q : ℝ) / (h : ℝ) - (N : ℝ) * (q : ℝ) / (4 * (h : ℝ)) =
        3 * (N : ℝ) * (q : ℝ) / (4 * (h : ℝ)) := by ring
    rw [hEreg_eq] at hsubR
    linarith
  -- 3. Independent Bernoulli(`h / q`) sampling on good labels `α := E_good`.
  let α := ↑(E_good : Set ↑(E_reg : Set (Finset V)))
  let eVal : α → Finset V := fun a => a.1.1
  have heVal_inj : Function.Injective eVal := Subtype.val_injective.comp Subtype.val_injective
  let p_lbl : ℝ := (h : ℝ) / (q : ℝ)
  have hp0 : 0 ≤ p_lbl := div_nonneg hhR_pos.le hqR_pos.le
  have hp1 : p_lbl ≤ 1 := (div_le_one hqR_pos).mpr (by exact_mod_cast hhq)
  -- Violating label sets of size `j ∈ Icc 2 (g₀ / 2)`.
  let ViolSets (j : ℕ) : Finset (Finset α) :=
    if hj : 2 ≤ j then
      Finset.univ.filter (fun C : Finset α =>
        C.card = j ∧ ∃ (x : Fin j → ↑(W_rem : Set V)) (e : Fin j → α),
          Finset.univ.image e = C ∧
          (∀ t : Fin (j - 1), (x ⟨t.1, by omega⟩).1 ∈ eVal (e ⟨t.1 + 1, by omega⟩) ∧
            (x ⟨t.1 + 1, by omega⟩).1 ∈ eVal (e ⟨t.1 + 1, by omega⟩)) ∧
          (x ⟨0, by omega⟩).1 ∈ eVal (e ⟨0, by omega⟩) ∧
          (x ⟨j - 1, by omega⟩).1 ∈ eVal (e ⟨0, by omega⟩) ∧
          x ⟨0, by omega⟩ ≠ x ⟨j - 1, by omega⟩ ∧
          ¬ Aux.Adj (x ⟨0, by omega⟩) (x ⟨j - 1, by omega⟩))
    else ∅
  have hViolSets_card : ∀ j ∈ Finset.Icc 2 (g₀ / 2),
      ((ViolSets j).card : ℝ) ≤ (N : ℝ) * ((h : ℝ) * (q : ℝ)) ^ (j - 1) * (q : ℝ) ^ ((3 : ℝ) / 4) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjeq : (j - 1) + 1 = j := by omega
    let eFin : Fin ((j - 1) + 1) ≃ Fin j := finCongr hjeq
    let inc : ↑(W_rem : Set V) → α → Prop := fun x a => x.1 ∈ eVal a
    let PathTuples := (Finset.univ : Finset ((Fin ((j - 1) + 1) → ↑(W_rem : Set V)) × (Fin (j - 1) → α))).filter
      (fun p => ∀ t : Fin (j - 1), inc (p.1 t.castSucc) (p.2 t) ∧ inc (p.1 t.succ) (p.2 t))
    let GoodPaths := PathTuples.filter (fun p =>
      p.1 0 ≠ p.1 (Fin.last (j - 1)) ∧ ¬ Aux.Adj (p.1 0) (p.1 (Fin.last (j - 1))))
    let FullTuples := GoodPaths.sigma (fun p =>
      Finset.univ.filter (fun e₀ : α => inc (p.1 0) e₀ ∧ inc (p.1 (Fin.last (j - 1))) e₀))
    let toSet : (Σ _ : (Fin ((j - 1) + 1) → ↑(W_rem : Set V)) × (Fin (j - 1) → α), α) → Finset α :=
      fun z => insert z.2 (Finset.univ.image z.1.2)
    have hsub : ViolSets j ⊆ FullTuples.image toSet := by
      intro C hC
      simp only [ViolSets, hj2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rcases hC with ⟨_, x, e, himg, hsteps, hx0, hxlast, hne, hnadj⟩
      let px : Fin ((j - 1) + 1) → ↑(W_rem : Set V) := fun i => x (eFin i)
      let pe : Fin (j - 1) → α := fun t => e ⟨t.1 + 1, by omega⟩
      let e₀ : α := e ⟨0, by omega⟩
      have hpath : (px, pe) ∈ GoodPaths := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => ?_⟩, ?_, ?_⟩
        · have h1 : eFin t.castSucc = ⟨t.1, by omega⟩ := Fin.ext rfl
          have h2 : eFin t.succ = ⟨t.1 + 1, by omega⟩ := Fin.ext rfl
          dsimp only [px, pe, inc]
          rw [h1, h2]
          exact hsteps t
        · have h0 : eFin 0 = ⟨0, by omega⟩ := Fin.ext rfl
          have hl : eFin (Fin.last (j - 1)) = ⟨j - 1, by omega⟩ := Fin.ext (by simp [eFin])
          dsimp only [px]; rw [h0, hl]; exact hne
        · have h0 : eFin 0 = ⟨0, by omega⟩ := Fin.ext rfl
          have hl : eFin (Fin.last (j - 1)) = ⟨j - 1, by omega⟩ := Fin.ext (by simp [eFin])
          dsimp only [px]; rw [h0, hl]; exact hnadj
      have he₀_mem : e₀ ∈ Finset.univ.filter (fun a : α => inc (px 0) a ∧ inc (px (Fin.last (j - 1))) a) := by
        have h0 : eFin 0 = ⟨0, by omega⟩ := Fin.ext rfl
        have hl : eFin (Fin.last (j - 1)) = ⟨j - 1, by omega⟩ := Fin.ext (by simp [eFin])
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [px, e₀, inc]; rw [h0]; exact hx0
        · dsimp only [px, e₀, inc]; rw [hl]; exact hxlast
      refine Finset.mem_image.mpr ⟨⟨(px, pe), e₀⟩, Finset.mem_sigma.mpr ⟨hpath, he₀_mem⟩, ?_⟩
      rw [← himg]
      ext a
      simp only [toSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨t.1 + 1, by omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        by_cases hi0 : i.1 = 0
        · left
          congr 1; exact Fin.ext hi0
        · right
          refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
          dsimp only [pe]
          congr 1; exact Fin.ext (by dsimp; omega)
    have hdegW : ∀ x : ↑(W_rem : Set V), (Finset.univ.filter (fun a : α => inc x a)).card ≤ q := by
      intro x
      have hsub_e : (Finset.univ.filter (fun a : α => inc x a)).image eVal ⊆ E_reg.filter (fun e => x.1 ∈ e) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨a.1.2, (Finset.mem_filter.mp ha).2⟩
      rw [← Finset.card_image_of_injective _ heVal_inj]
      exact le_trans (Finset.card_le_card hsub_e) (le_of_eq (hqreg x.1 x.2))
    have hdegA : ∀ a : α, (Finset.univ.filter (fun x : ↑(W_rem : Set V) => inc x a)).card ≤ h := by
      intro a
      have hsub_x : (Finset.univ.filter (fun x : ↑(W_rem : Set V) => inc x a)).image Subtype.val ⊆ eVal a := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.mp hw).2
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact le_trans (Finset.card_le_card hsub_x) (le_of_eq (hEinW (eVal a) a.1.2).2)
    have hPath_card : PathTuples.card ≤ N * (h * q) ^ (j - 1) := by
      have h1 := card_alt_path_tuples_le inc h q hdegW hdegA (j - 1)
      have hWcard_eq : Fintype.card ↑(W_rem : Set V) = N := Fintype.card_coe W_rem
      rwa [hWcard_eq] at h1
    have hclose : ∀ p ∈ GoodPaths,
        ((Finset.univ.filter (fun e₀ : α => inc (p.1 0) e₀ ∧ inc (p.1 (Fin.last (j - 1))) e₀)).card : ℝ) ≤
          (q : ℝ) ^ ((3 : ℝ) / 4) := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hne, hnadj⟩
      have hlt : ((E_reg.filter (fun e => (p.1 0).1 ∈ e ∧ (p.1 (Fin.last (j - 1))).1 ∈ e)).card : ℝ) <
          (q : ℝ) ^ ((3 : ℝ) / 4) := by
        by_contra hge
        push Not at hge
        exact hnadj ⟨hne, hge⟩
      have hsub_e :
          (Finset.univ.filter (fun e₀ : α => inc (p.1 0) e₀ ∧ inc (p.1 (Fin.last (j - 1))) e₀)).image eVal ⊆
            E_reg.filter (fun e => (p.1 0).1 ∈ e ∧ (p.1 (Fin.last (j - 1))).1 ∈ e) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨a.1.2, (Finset.mem_filter.mp ha).2⟩
      have hle_nat :
          (Finset.univ.filter (fun e₀ : α => inc (p.1 0) e₀ ∧ inc (p.1 (Fin.last (j - 1))) e₀)).card ≤
            (E_reg.filter (fun e => (p.1 0).1 ∈ e ∧ (p.1 (Fin.last (j - 1))).1 ∈ e)).card := by
        rw [← Finset.card_image_of_injective _ heVal_inj]
        exact Finset.card_le_card hsub_e
      have hle_R : ((Finset.univ.filter (fun e₀ : α => inc (p.1 0) e₀ ∧ inc (p.1 (Fin.last (j - 1))) e₀)).card : ℝ) ≤
          ((E_reg.filter (fun e => (p.1 0).1 ∈ e ∧ (p.1 (Fin.last (j - 1))).1 ∈ e)).card : ℝ) := by
        exact_mod_cast hle_nat
      exact le_trans hle_R hlt.le
    have hnat_viol : (ViolSets j).card ≤ FullTuples.card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hFull_R : (FullTuples.card : ℝ) ≤ (GoodPaths.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) := by
      have hsig : FullTuples.card = ∑ p ∈ GoodPaths,
          (Finset.univ.filter (fun e₀ : α => inc (p.1 0) e₀ ∧ inc (p.1 (Fin.last (j - 1))) e₀)).card :=
        Finset.card_sigma _ _
      rw [hsig, Nat.cast_sum]
      calc
        ∑ p ∈ GoodPaths, ((Finset.univ.filter (fun e₀ : α =>
            inc (p.1 0) e₀ ∧ inc (p.1 (Fin.last (j - 1))) e₀)).card : ℝ)
            ≤ ∑ _p ∈ GoodPaths, (q : ℝ) ^ ((3 : ℝ) / 4) := Finset.sum_le_sum hclose
        _ = (GoodPaths.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hGP_le : (GoodPaths.card : ℝ) ≤ (N : ℝ) * ((h : ℝ) * (q : ℝ)) ^ (j - 1) := by
      have h1 : GoodPaths.card ≤ N * (h * q) ^ (j - 1) :=
        le_trans (Finset.card_filter_le _ _) hPath_card
      exact_mod_cast h1
    calc
      ((ViolSets j).card : ℝ) ≤ (FullTuples.card : ℝ) := by exact_mod_cast hnat_viol
      _ ≤ (GoodPaths.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) := hFull_R
      _ ≤ (N : ℝ) * ((h : ℝ) * (q : ℝ)) ^ (j - 1) * (q : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hGP_le (Real.rpow_nonneg hqR_pos.le _)
  let 𝒞_viol : Finset (Finset α) := (Finset.Icc 2 (g₀ / 2)).biUnion ViolSets
  have h𝒞_viol_ne : ∀ C ∈ 𝒞_viol, C.Nonempty := by
    intro C hC
    rcases Finset.mem_biUnion.mp hC with ⟨j, hj, hCj⟩
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    simp only [ViolSets, hj2, ↓reduceDIte, Finset.mem_filter] at hCj
    exact Finset.card_pos.mp (by omega)
  have hExp_viol : bernoulliExp p_lbl (fun ω : α → Bool =>
      ((𝒞_viol.filter (fun C => C ⊆ sampledSet ω)).card : ℝ)) ≤ (1 / 16 : ℝ) * (N : ℝ) := by
    rw [bernoulliExp_family_count]
    have hsum1 : ∑ C ∈ 𝒞_viol, p_lbl ^ C.card ≤
        ∑ j ∈ Finset.Icc 2 (g₀ / 2), ∑ C ∈ ViolSets j, p_lbl ^ C.card := by
      have hbi : ∀ s : Finset ℕ, ∑ C ∈ s.biUnion ViolSets, p_lbl ^ C.card ≤
          ∑ j ∈ s, ∑ C ∈ ViolSets j, p_lbl ^ C.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hj]
          have hunion : ∑ C ∈ ViolSets j ∪ s.biUnion ViolSets, p_lbl ^ C.card ≤
              (∑ C ∈ ViolSets j, p_lbl ^ C.card) + ∑ C ∈ s.biUnion ViolSets, p_lbl ^ C.card := by
            have hdisj_eq : ViolSets j ∪ s.biUnion ViolSets =
                ViolSets j ∪ ((s.biUnion ViolSets) \ ViolSets j) := by
              ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
            rw [hdisj_eq, Finset.sum_union Finset.disjoint_sdiff]
            exact add_le_add le_rfl
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => pow_nonneg hp0 _)
          linarith
      exact hbi (Finset.Icc 2 (g₀ / 2))
    have hterm : ∀ j ∈ Finset.Icc 2 (g₀ / 2),
        ∑ C ∈ ViolSets j, p_lbl ^ C.card ≤
          (N : ℝ) * ((h : ℝ) * (q : ℝ)) ^ (j - 1) * (q : ℝ) ^ ((3 : ℝ) / 4) * ((h : ℝ) / (q : ℝ)) ^ j := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcongr : ∑ C ∈ ViolSets j, p_lbl ^ C.card = ((ViolSets j).card : ℝ) * p_lbl ^ j := by
        have h1 : ∑ C ∈ ViolSets j, p_lbl ^ C.card = ∑ _C ∈ ViolSets j, p_lbl ^ j := by
          refine Finset.sum_congr rfl fun C hC => ?_
          simp only [ViolSets, hj2, ↓reduceDIte, Finset.mem_filter] at hC
          rw [hC.2.1]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      exact mul_le_mul_of_nonneg_right (hViolSets_card j hj) (pow_nonneg hp0 j)
    have hmargin_N := sec3_block_cycle_expectation_N N g₀ (h : ℝ) (q : ℝ) (1 / 16 : ℝ)
      (by exact_mod_cast (show 2 ≤ h by omega)) hqR_pos (by norm_num)
      (by simpa [one_div] using hmargin_cyc)
    exact le_trans hsum1 (le_trans (Finset.sum_le_sum hterm) hmargin_N)
  -- Bad-degree labels under Bernoulli(`h / q`) sampling.
  let badDeg (ω : α → Bool) : Finset α :=
    (sampledSet ω).filter (fun a =>
      ∃ x ∈ eVal a, 6 * h < ((sampledSet ω).filter (fun a' => x ∈ eVal a')).card)
  have hExp_badDeg : bernoulliExp p_lbl (fun ω : α → Bool => ((badDeg ω).card : ℝ)) ≤
      (1 / 8 : ℝ) * p_lbl * (Fintype.card α : ℝ) := by
    let indAx : (a : α) → (x : {x : V // x ∈ eVal a}) → (α → Bool) → ℝ := fun a x ω =>
      if ω a = true ∧ 6 * h ≤ (((Finset.univ.erase a).filter (fun a' => x.1 ∈ eVal a')).filter
        (fun a' => ω a' = true)).card then 1 else 0
    have hpt : ∀ ω : α → Bool, ((badDeg ω).card : ℝ) ≤
        ∑ a : α, ∑ x : {x : V // x ∈ eVal a}, indAx a x ω := by
      intro ω
      have hcard_eq : ((badDeg ω).card : ℝ) = ∑ a : α, if a ∈ badDeg ω then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        have hEq : Finset.univ.filter (fun a : α => a ∈ badDeg ω) = badDeg ω := by ext a; simp
        rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a ∈ badDeg ω
      · simp only [ha, ↓reduceIte]
        rcases Finset.mem_filter.mp ha with ⟨ha_samp, x, hxe, hxgt⟩
        have hωa : ω a = true := (mem_sampledSet_iff ω a).mp ha_samp
        have hge6h : 6 * h ≤ (((Finset.univ.erase a).filter (fun a' => x ∈ eVal a')).filter
            (fun a' => ω a' = true)).card := by
          have ha_in : a ∈ (sampledSet ω).filter (fun a' => x ∈ eVal a') :=
            Finset.mem_filter.mpr ⟨ha_samp, hxe⟩
          have herase : ((sampledSet ω).filter (fun a' => x ∈ eVal a')).erase a =
              ((Finset.univ.erase a).filter (fun a' => x ∈ eVal a')).filter (fun a' => ω a' = true) := by
            ext a'
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, mem_sampledSet_iff]
            tauto
          have hcard_er := Finset.card_erase_of_mem ha_in
          rw [herase] at hcard_er
          omega
        have h1 : (1 : ℝ) = indAx a ⟨x, hxe⟩ ω := by simp [indAx, hωa, hge6h]
        rw [h1]
        exact Finset.single_le_sum (f := fun y : {x : V // x ∈ eVal a} => indAx a y ω)
          (fun y _ => by dsimp only [indAx]; split_ifs <;> norm_num)
          (Finset.mem_univ (⟨x, hxe⟩ : {x : V // x ∈ eVal a}))
      · simp only [ha, ↓reduceIte]
        exact Finset.sum_nonneg fun y _ => by dsimp only [indAx]; split_ifs <;> norm_num
    have hmono : bernoulliExp p_lbl (fun ω => ((badDeg ω).card : ℝ)) ≤
        ∑ a : α, ∑ x : {x : V // x ∈ eVal a}, bernoulliExp p_lbl (indAx a x) := by
      have h1 : bernoulliExp p_lbl (fun ω => ((badDeg ω).card : ℝ)) ≤
          bernoulliExp p_lbl (fun ω => ∑ a : α, ∑ x : {x : V // x ∈ eVal a}, indAx a x ω) := by
        unfold bernoulliExp
        exact Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hpt ω) (bernoulliProb_nonneg hp0 hp1 ω)
      rw [bernoulliExp_sum] at h1
      have h2 : (∑ a : α, bernoulliExp p_lbl (fun ω => ∑ x : {x : V // x ∈ eVal a}, indAx a x ω)) =
          ∑ a : α, ∑ x : {x : V // x ∈ eVal a}, bernoulliExp p_lbl (indAx a x) :=
        Finset.sum_congr rfl fun a _ => bernoulliExp_sum p_lbl Finset.univ (indAx a)
      rwa [h2] at h1
    have heach : ∀ (a : α) (x : {x : V // x ∈ eVal a}),
        bernoulliExp p_lbl (indAx a x) ≤ p_lbl * Real.exp (-(3 * (h : ℝ))) := by
      intro a x
      let S_ax : Finset α := (Finset.univ.erase a).filter (fun a' => x.1 ∈ eVal a')
      have ha_not : a ∉ S_ax := by simp [S_ax]
      have hS_card : S_ax.card ≤ q := by
        have hxW : x.1 ∈ W_rem := (hEinW (eVal a) a.1.2).1 x.2
        have hsub : S_ax.image eVal ⊆ E_reg.filter (fun e => x.1 ∈ e) := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨a', ha', rfl⟩
          exact Finset.mem_filter.mpr ⟨a'.1.2, (Finset.mem_filter.mp ha').2⟩
        rw [← Finset.card_image_of_injective _ heVal_inj]
        exact le_trans (Finset.card_le_card hsub) (le_of_eq (hqreg x.1 hxW))
      have hΔ : 2 * Real.exp 1 * ((S_ax.card : ℝ) * p_lbl) ≤ ((6 * h : ℕ) : ℝ) := by
        have hSc : (S_ax.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hS_card
        have hqp : (q : ℝ) * p_lbl = (h : ℝ) := by dsimp only [p_lbl]; field_simp [hqR_pos.ne']
        have hSp : (S_ax.card : ℝ) * p_lbl ≤ (h : ℝ) := by
          calc (S_ax.card : ℝ) * p_lbl ≤ (q : ℝ) * p_lbl := mul_le_mul_of_nonneg_right hSc hp0
          _ = (h : ℝ) := hqp
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : 2 * Real.exp 1 * ((S_ax.card : ℝ) * p_lbl) ≤ 2 * Real.exp 1 * (h : ℝ) :=
          mul_le_mul_of_nonneg_left hSp (by positivity)
        push_cast
        nlinarith [Real.exp_pos 1]
      have hcher := bernoulliExp_cond_high_sum_le hp0 hp1 a S_ax ha_not (6 * h) hΔ
      have hexp_le : Real.exp (-((6 * h : ℕ) : ℝ) * Real.log 2) ≤ Real.exp (-(3 * (h : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
        push_cast
        nlinarith
      exact le_trans hcher (mul_le_mul_of_nonneg_left hexp_le hp0)
    calc
      bernoulliExp p_lbl (fun ω => ((badDeg ω).card : ℝ))
          ≤ ∑ a : α, ∑ x : {x : V // x ∈ eVal a}, bernoulliExp p_lbl (indAx a x) := hmono
      _ ≤ ∑ a : α, ∑ _x : {x : V // x ∈ eVal a}, (p_lbl * Real.exp (-(3 * (h : ℝ)))) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => heach a x
      _ = ∑ a : α, ((eVal a).card : ℝ) * (p_lbl * Real.exp (-(3 * (h : ℝ)))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = ∑ _a : α, p_lbl * ((h : ℝ) * Real.exp (-(3 * (h : ℝ)))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [(hEinW (eVal a) a.1.2).2]
          ring
      _ ≤ ∑ _a : α, p_lbl * ((1 : ℝ) / 8) :=
          Finset.sum_le_sum fun _ _ =>
            mul_le_mul_of_nonneg_left (nat_mul_exp_neg_three_le (by omega)) hp0
      _ = (1 / 8 : ℝ) * p_lbl * (Fintype.card α : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  -- 4. First-moment existence and pruning to obtain `L_final`.
  have hnet_exp : (N : ℝ) / 2 ≤ bernoulliExp p_lbl (fun ω : α → Bool =>
      ((sampledSet ω).card : ℝ) - ((badDeg ω).card : ℝ) -
        ((𝒞_viol.filter (fun C => C ⊆ sampledSet ω)).card : ℝ)) := by
    rw [bernoulliExp_sub, bernoulliExp_sub, bernoulliExp_sampledSet_card]
    have hα_card : (Fintype.card α : ℝ) = (E_good.card : ℝ) := by exact_mod_cast Fintype.card_coe E_good
    have hpα : 3 * (N : ℝ) / 4 ≤ p_lbl * (Fintype.card α : ℝ) := by
      rw [hα_card]
      dsimp only [p_lbl]
      have h1 := mul_le_mul_of_nonneg_left hEgood_lower (div_nonneg hhR_pos.le hqR_pos.le)
      have hsimp : (h : ℝ) / (q : ℝ) * (3 * (N : ℝ) * (q : ℝ) / (4 * (h : ℝ))) = 3 * (N : ℝ) / 4 := by
        field_simp [hhR_pos.ne', hqR_pos.ne']
      linarith
    linarith
  rcases exists_ge_bernoulliExp hp0 hp1 hnet_exp with ⟨ω, hω⟩
  let survViol : Finset (Finset α) := 𝒞_viol.filter (fun C => C ⊆ sampledSet ω)
  let pickViol : Finset α :=
    survViol.attach.image (fun C => Classical.choose (h𝒞_viol_ne C.1 (Finset.mem_filter.mp C.2).1))
  let L_final : Finset α := sampledSet ω \ (badDeg ω ∪ pickViol)
  have hL_final_card : N ≤ 2 * L_final.card := by
    have hpick_le : pickViol.card ≤ survViol.card :=
      le_trans Finset.card_image_le (le_of_eq Finset.card_attach)
    have hdel_le : (badDeg ω ∪ pickViol).card ≤ (badDeg ω).card + survViol.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hpick_le _)
    have hsub_card : (sampledSet ω).card ≤ L_final.card + (badDeg ω ∪ pickViol).card := by
      calc
        (sampledSet ω).card ≤ (L_final ∪ (badDeg ω ∪ pickViol)).card :=
          Finset.card_le_card fun a ha => by
            by_cases hd : a ∈ badDeg ω ∪ pickViol
            · exact Finset.mem_union_right _ hd
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hd⟩)
        _ ≤ L_final.card + (badDeg ω ∪ pickViol).card := Finset.card_union_le _ _
    have hsubR : ((sampledSet ω).card : ℝ) ≤ (L_final.card : ℝ) + ((badDeg ω).card : ℝ) + (survViol.card : ℝ) := by
      have h1 : (sampledSet ω).card ≤ L_final.card + (badDeg ω).card + survViol.card := by omega
      exact_mod_cast h1
    have h2 : (N : ℝ) ≤ 2 * (L_final.card : ℝ) := by linarith
    exact_mod_cast h2
  have hL_final_sub_samp : L_final ⊆ sampledSet ω := Finset.sdiff_subset
  have hL_final_no_bad : ∀ a ∈ L_final, a ∉ badDeg ω := fun a ha hbad =>
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ hbad)
  have hL_final_no_viol : ∀ C ∈ 𝒞_viol, ¬ (C ⊆ L_final) := by
    intro C hC hCL
    have hCsamp : C ⊆ sampledSet ω := Finset.Subset.trans hCL hL_final_sub_samp
    have hCsurv : C ∈ survViol := Finset.mem_filter.mpr ⟨hC, hCsamp⟩
    let a₀ : α := Classical.choose (h𝒞_viol_ne C hC)
    have ha₀C : a₀ ∈ C := Classical.choose_spec (h𝒞_viol_ne C hC)
    have ha₀pick : a₀ ∈ pickViol := Finset.mem_image.mpr ⟨⟨C, hCsurv⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hCL ha₀C)).2 (Finset.mem_union_right _ ha₀pick)
  -- 5. Build the incidence graph `G_inc` and its `BlockPartition` of block size `≤ 3`.
  let Y_final : Finset V := L_final.image (fun a => labelOf (eVal a))
  have hY_final_sub : Y_final ⊆ Y' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact (hlabel (eVal a) a.1.2).1
  have hWY_disj : Disjoint W_rem Y_final := Disjoint.mono_right hY_final_sub hdisj
  have hlabel_inj_α : Function.Injective (fun a : α => labelOf (eVal a)) := fun a₁ a₂ hEq =>
    heVal_inj (hlabel_inj a₁.1.2 a₂.1.2 hEq)
  have hY_final_card : Y_final.card = L_final.card :=
    Finset.card_image_of_injective L_final hlabel_inj_α
  let V_inc : Finset V := W_rem ∪ Y_final
  have hV_inc_ne : V_inc.Nonempty :=
    Finset.Nonempty.mono Finset.subset_union_left (Finset.card_pos.mp hN_pos)
  have hV_inc_card : V_inc.card = N + L_final.card := by
    rw [Finset.card_union_of_disjoint hWY_disj, hY_final_card]
  let L_inc : Set V_inc := {v : V_inc | v.1 ∈ W_rem}
  let R_inc : Set V_inc := {v : V_inc | v.1 ∈ Y_final}
  let G_inc : SimpleGraph V_inc :=
    { Adj := fun u v =>
        (u.1 ∈ W_rem ∧ ∃ a ∈ L_final, v.1 = labelOf (eVal a) ∧ u.1 ∈ eVal a) ∨
        (v.1 ∈ W_rem ∧ ∃ a ∈ L_final, u.1 = labelOf (eVal a) ∧ v.1 ∈ eVal a)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨huW, a, ha, hua, _⟩ | ⟨huW, a, ha, hua, _⟩
        · exact Finset.disjoint_left.mp hWY_disj huW (hua ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        · exact Finset.disjoint_left.mp hWY_disj huW (hua ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩)⟩ }
  have hG_inc_le : ∀ u v : V_inc, G_inc.Adj u v → G.Adj u.1 v.1 := by
    intro u v huv
    rcases huv with ⟨_, a, _, hv, hu⟩ | ⟨_, a, _, hu, hv⟩
    · rw [hv]; exact (hlabel (eVal a) a.1.2).2 u.1 hu
    · rw [hu]; exact ((hlabel (eVal a) a.1.2).2 v.1 hv).symm
  have hG_inc_bip : BipartiteParts G_inc L_inc R_inc := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hvL hvR
      exact Finset.disjoint_left.mp hWY_disj hvL hvR
    · ext v
      simp only [Set.mem_union, Set.mem_univ, iff_true, L_inc, R_inc, Set.mem_ofPred_eq]
      exact Finset.mem_union.mp v.2
    · intro u v huv
      rcases huv with ⟨huW, a, ha, hv, _⟩ | ⟨hvW, a, ha, hu, _⟩
      · refine Or.inl ⟨huW, ?_⟩
        change v.1 ∈ Y_final
        rw [hv]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      · refine Or.inr ⟨?_, hvW⟩
        change u.1 ∈ Y_final
        rw [hu]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  -- Right degree is exact `h`, left degree is `≤ 6 * h`.
  have hright_deg : ∀ v : V_inc, v ∈ R_inc → G_inc.degree v = h := by
    intro v hvR
    rcases Finset.mem_image.mp hvR with ⟨a, ha, hva⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : (G_inc.neighborFinset v).image Subtype.val = eVal a := by
      ext x
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨u, huv, rfl⟩
        rcases huv with ⟨hvW, _, _, _, _⟩ | ⟨_, a', _, hEq, hux⟩
        · exact False.elim (Finset.disjoint_left.mp hWY_disj hvW hvR)
        · have haEq : a' = a := hlabel_inj_α (hEq.symm.trans hva.symm)
          rwa [← haEq]
      · intro hxa
        have hxW : x ∈ W_rem := (hEinW (eVal a) a.1.2).1 hxa
        refine ⟨⟨x, Finset.mem_union_left _ hxW⟩, Or.inr ⟨hxW, a, ha, hva.symm, hxa⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    exact (hEinW (eVal a) a.1.2).2
  have hG_inc_edges : G_inc.edgeFinset.card = h * L_final.card := by
    rw [bipartite_card_edges_eq_sum_right hG_inc_bip]
    have hsum : ∑ v ∈ Finset.univ.filter (· ∈ R_inc), G_inc.degree v =
        (Finset.univ.filter (· ∈ R_inc)).card * h := by
      have hcongr : ∑ v ∈ Finset.univ.filter (· ∈ R_inc), G_inc.degree v =
          ∑ _v ∈ Finset.univ.filter (· ∈ R_inc), h :=
        Finset.sum_congr rfl fun v hv => hright_deg v (Finset.mem_filter.mp hv).2
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hsum, mul_comm]
    congr 1
    have himg : (Finset.univ.filter (fun v : V_inc => v ∈ R_inc)).image Subtype.val = Y_final := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, R_inc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hy; exact ⟨⟨y, Finset.mem_union_right _ hy⟩, hy, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hY_final_card]
  have hG_inc_avg : (2 * (h : ℝ) / 3) * (Fintype.card V_inc : ℝ) ≤ 2 * (G_inc.edgeFinset.card : ℝ) := by
    have hsurv := surviving_label_avg_deg N L_final.card h hN_pos hL_final_card (by omega)
    have hcardR : (Fintype.card V_inc : ℝ) = (N : ℝ) + (L_final.card : ℝ) := by
      rw [Fintype.card_coe, hV_inc_card]; push_cast; rfl
    have hVpos : 0 < (N : ℝ) + (L_final.card : ℝ) := by positivity
    rw [hcardR, hG_inc_edges]
    have hmul := (le_div_iff₀ hVpos).mp hsurv
    push_cast
    linarith
  have hG_inc_max : ∀ v : V_inc, (G_inc.degree v : ℝ) ≤ 6 * (h : ℝ) := by
    intro v
    rcases hG_inc_bip.mem_left_or_right v with hvL | hvR
    · by_cases hdeg0 : G_inc.degree v = 0
      · rw [hdeg0]; positivity
      · have hne : (G_inc.neighborFinset v).Nonempty := by
          rw [← Finset.card_pos, G_inc.card_neighborFinset_eq_degree]; omega
        rcases hne with ⟨u₀, hu₀⟩
        have hadj₀ : G_inc.Adj v u₀ := (G_inc.mem_neighborFinset v u₀).1 hu₀
        rcases hadj₀ with ⟨_, a₀, ha₀L, _, hv_in_a₀⟩ | ⟨hu₀W, _, _, hv_eq, _⟩
        · have hnotbad : a₀ ∉ badDeg ω := hL_final_no_bad a₀ ha₀L
          have hle6h : ((sampledSet ω).filter (fun a' => v.1 ∈ eVal a')).card ≤ 6 * h := by
            by_contra hgt
            push Not at hgt
            exact hnotbad (Finset.mem_filter.mpr ⟨hL_final_sub_samp ha₀L, v.1, hv_in_a₀, hgt⟩)
          have hdeg_le : G_inc.degree v ≤ ((sampledSet ω).filter (fun a' => v.1 ∈ eVal a')).card := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : (G_inc.neighborFinset v).image Subtype.val ⊆
                ((sampledSet ω).filter (fun a' => v.1 ∈ eVal a')).image (fun a => labelOf (eVal a)) := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
              rcases (G_inc.mem_neighborFinset v u).1 hu with ⟨_, a, haL, hu_eq, hva⟩ | ⟨_, a, haL, hv_eq, _⟩
              · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hL_final_sub_samp haL, hva⟩, hu_eq.symm⟩
              · exact False.elim (Finset.disjoint_left.mp hWY_disj hvL
                  (by rw [hv_eq]; exact Finset.mem_image.mpr ⟨a, haL, rfl⟩))
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
          have hfinal : G_inc.degree v ≤ 6 * h := le_trans hdeg_le hle6h
          exact_mod_cast hfinal
        · exact False.elim (Finset.disjoint_left.mp hWY_disj hvL
            (hv_eq ▸ Finset.mem_image.mpr ⟨_, ‹_›, rfl⟩))
    · rw [hright_deg v hvR]
      have : h ≤ 6 * h := by omega
      exact_mod_cast this
  -- Define the `BlockPartition G_inc L_inc R_inc 3` via connected components in `Aux`.
  let sameBlk : V_inc → V_inc → V_inc → Prop := fun y x₁ x₂ =>
    if hy : ∃ a ∈ L_final, y.1 = labelOf (eVal a) then
      let a := Classical.choose hy
      x₁ = x₂ ∨ (∃ (h₁ : x₁.1 ∈ eVal a) (h₂ : x₂.1 ∈ eVal a),
        (Aux.induce (N_map a.1 : Set ↑(W_rem : Set V))).connectedComponentMk
          ⟨⟨x₁.1, (hEinW (eVal a) a.1.2).1 h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩ =
        (Aux.induce (N_map a.1 : Set ↑(W_rem : Set V))).connectedComponentMk
          ⟨⟨x₂.1, (hEinW (eVal a) a.1.2).1 h₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩⟩)
    else x₁ = x₂
  have hsameBlk_spec : ∀ {y : V_inc} {a : α} (ha : a ∈ L_final) (hy : y.1 = labelOf (eVal a))
      (x₁ x₂ : V_inc),
      sameBlk y x₁ x₂ ↔
        x₁ = x₂ ∨ (∃ (h₁ : x₁.1 ∈ eVal a) (h₂ : x₂.1 ∈ eVal a),
          (Aux.induce (N_map a.1 : Set ↑(W_rem : Set V))).connectedComponentMk
            ⟨⟨x₁.1, (hEinW (eVal a) a.1.2).1 h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩ =
          (Aux.induce (N_map a.1 : Set ↑(W_rem : Set V))).connectedComponentMk
            ⟨⟨x₂.1, (hEinW (eVal a) a.1.2).1 h₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩⟩) := by
    intro y a ha hy x₁ x₂
    have hex : ∃ a' ∈ L_final, y.1 = labelOf (eVal a') := ⟨a, ha, hy⟩
    have hch : Classical.choose hex = a := hlabel_inj_α ((Classical.choose_spec hex).2.symm.trans hy)
    dsimp only [sameBlk]
    simp only [hex, ↓reduceDIte]
    generalize Classical.choose hex = b at hch ⊢
    subst hch
    rfl
  let bp : BlockPartition G_inc L_inc R_inc 3 :=
    { bipartite := hG_inc_bip
      sameBlock := sameBlk
      refl := fun y x => by
        dsimp only [sameBlk]
        split_ifs
        · exact Or.inl rfl
        · rfl
      symm := fun y x₁ x₂ h => by
        dsimp only [sameBlk] at h ⊢
        split_ifs at h ⊢
        · rcases h with rfl | ⟨h₁, h₂, hEq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h₂, h₁, hEq.symm⟩
        · exact h.symm
      trans := fun y x₁ x₂ x₃ h₁₂ h₂₃ => by
        dsimp only [sameBlk] at h₁₂ h₂₃ ⊢
        split_ifs at h₁₂ h₂₃ ⊢
        · rcases h₁₂ with rfl | ⟨hx₁, hx₂, hEq₁⟩
          · exact h₂₃
          · rcases h₂₃ with rfl | ⟨hx₂', hx₃, hEq₂⟩
            · exact Or.inr ⟨hx₁, hx₂, hEq₁⟩
            · exact Or.inr ⟨hx₁, hx₃, hEq₁.trans hEq₂⟩
        · exact h₁₂.trans h₂₃
      block_finite := fun _ _ _ _ => Set.toFinite _
      block_size_le := fun y hyR x hxadj => by
        rcases Finset.mem_image.mp hyR with ⟨a, ha, hva⟩
        have hx_in : x.1 ∈ eVal a := by
          rcases hxadj with ⟨hyW, _, _, _, _⟩ | ⟨_, a', _, hEq, hxa'⟩
          · exact False.elim (Finset.disjoint_left.mp hWY_disj hyW hyR)
          · have haEq : a' = a := hlabel_inj_α (hEq.symm.trans hva.symm)
            rwa [← haEq]
        let c := (Aux.induce (N_map a.1 : Set ↑(W_rem : Set V))).connectedComponentMk
          ⟨⟨x.1, (hEinW (eVal a) a.1.2).1 hx_in⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in⟩⟩
        let compF : Finset ↑(N_map a.1 : Set ↑(W_rem : Set V)) :=
          Finset.univ.filter (fun z => (Aux.induce (N_map a.1 : Set ↑(W_rem : Set V))).connectedComponentMk z = c)
        have hcomp_le3 : compF.card ≤ 3 := hEgood_comp a.1 a.2 c
        have hsub : {z : V_inc | G_inc.Adj y z ∧ sameBlk y x z} ⊆
            ((compF.image (fun z => (⟨z.1.1, Finset.mem_union_left _ z.1.2⟩ : V_inc)) : Finset V_inc) : Set V_inc) := by
          intro z hz
          rcases hz with ⟨hyz, hsame⟩
          have hz_in : z.1 ∈ eVal a := by
            rcases hyz with ⟨hyW, _, _, _, _⟩ | ⟨_, a', _, hEq, hza'⟩
            · exact False.elim (Finset.disjoint_left.mp hWY_disj hyW hyR)
            · have haEq : a' = a := hlabel_inj_α (hEq.symm.trans hva.symm)
              rwa [← haEq]
          have hsame' := (hsameBlk_spec ha hva.symm x z).mp hsame
          let z' : ↑(N_map a.1 : Set ↑(W_rem : Set V)) :=
            ⟨⟨z.1, (hEinW (eVal a) a.1.2).1 hz_in⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_in⟩⟩
          have hz'_mem : z' ∈ compF := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hsame' with rfl | ⟨_, _, hEq⟩
            · rfl
            · exact hEq.symm
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z', hz'_mem, Subtype.ext rfl⟩)
        calc
          {z : V_inc | G_inc.Adj y z ∧ sameBlk y x z}.ncard
              ≤ ((compF.image (fun z => (⟨z.1.1, Finset.mem_union_left _ z.1.2⟩ : V_inc)) : Finset V_inc) : Set V_inc).ncard :=
                Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = (compF.image (fun z => (⟨z.1.1, Finset.mem_union_left _ z.1.2⟩ : V_inc))).card :=
                Set.ncard_coe_finset _
          _ ≤ compF.card := Finset.card_image_le
          _ ≤ 3 := hcomp_le3 }
  -- 6. Verify `bp.SatisfiesCycleCond g₀` from `hL_final_no_viol`.
  have hcond : bp.SatisfiesCycleCond g₀ := by
    intro u p hp hplen y hyR x₁ x₂ hx₁ hx₂
    by_contra hnot_same
    have hy_supp : y ∈ p.support := p.fst_mem_support_of_mem_edges hx₁
    let q : G_inc.Walk y y := p.rotate y hy_supp
    have hq : q.IsCycle := hp.rotate hy_supp
    have hq_len : q.length ≤ g₀ := by simpa [q, SimpleGraph.Walk.length_rotate] using hplen
    have hq_even : Even q.length := by
      have hbip_col : G_inc.IsBipartite := by
        refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ L_inc then (0 : Fin 2) else 1) ?_⟩
        intro a b hab
        rcases hG_inc_bip.edges_between hab with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
        · simp [haL, hG_inc_bip.not_mem_left_of_mem_right hbR]
        · simp [hbL, hG_inc_bip.not_mem_left_of_mem_right haR]
      exact even_length_of_isBipartite hbip_col q
    rcases hq_even with ⟨j, hj_eq⟩
    have hj_len : q.length = 2 * j := by omega
    have hj2 : 2 ≤ j := by have := hq.three_le_length; omega
    have hj_le : j ≤ g₀ / 2 := by omega
    have hedges_rot : ∀ e : Sym2 V_inc, e ∈ p.edges → e ∈ q.edges := by
      intro e he
      have hspec : p = (p.takeUntil y hy_supp).append (p.dropUntil y hy_supp) :=
        (p.take_spec hy_supp).symm
      have he' : e ∈ (p.takeUntil y hy_supp).edges ∨ e ∈ (p.dropUntil y hy_supp).edges := by
        rw [hspec, SimpleGraph.Walk.edges_append, List.mem_append] at he
        exact he
      change e ∈ ((p.dropUntil y hy_supp).append (p.takeUntil y hy_supp)).edges
      rw [SimpleGraph.Walk.edges_append, List.mem_append]
      exact he'.symm
    have hx₁q : s(y, x₁) ∈ q.edges := hedges_rot _ hx₁
    have hx₂q : s(y, x₂) ∈ q.edges := hedges_rot _ hx₂
    have hx₁_end := cycle_incident_vert_eq_first_or_last q hq hx₁q
    have hx₂_end := cycle_incident_vert_eq_first_or_last q hq hx₂q
    have hfirst_last_not_same : ¬ bp.sameBlock y (q.getVert 1) (q.getVert (q.length - 1)) := by
      intro hsame_fl
      rcases hx₁_end with rfl | rfl <;> rcases hx₂_end with rfl | rfl
      · exact hnot_same (bp.refl y _)
      · exact hnot_same hsame_fl
      · exact hnot_same (bp.symm y _ _ hsame_fl)
      · exact hnot_same (bp.refl y _)
    have hparity := bipartite_walk_getVert_parity hG_inc_bip q hyR
    have heven_R : ∀ t : Fin j, q.getVert (2 * t.1) ∈ R_inc := fun t =>
      (hparity (2 * t.1) (by omega)).1 ⟨t.1, by omega⟩
    have hodd_L : ∀ t : Fin j, q.getVert (2 * t.1 + 1) ∈ L_inc := fun t =>
      (hparity (2 * t.1 + 1) (by omega)).2 ⟨t.1, rfl⟩
    let xv : Fin j → ↑(W_rem : Set V) := fun t => ⟨(q.getVert (2 * t.1 + 1)).1, hodd_L t⟩
    have hex_a : ∀ t : Fin j, ∃ a ∈ L_final, (q.getVert (2 * t.1)).1 = labelOf (eVal a) := by
      intro t
      rcases Finset.mem_image.mp (heven_R t) with ⟨a, ha, hEq⟩
      exact ⟨a, ha, hEq.symm⟩
    let ev : Fin j → α := fun t => Classical.choose (hex_a t)
    have hev_mem : ∀ t : Fin j, ev t ∈ L_final := fun t => (Classical.choose_spec (hex_a t)).1
    have hev_eq : ∀ t : Fin j, (q.getVert (2 * t.1)).1 = labelOf (eVal (ev t)) := fun t =>
      (Classical.choose_spec (hex_a t)).2
    have hstep_adj : ∀ k < q.length, G_inc.Adj (q.getVert k) (q.getVert (k + 1)) := fun k hk =>
      q.adj_getVert_succ hk
    have hmem_eVal : ∀ (t : Fin j) (w : V_inc), w.1 ∈ W_rem → G_inc.Adj (q.getVert (2 * t.1)) w →
        w.1 ∈ eVal (ev t) := by
      intro t w hwW hadj
      rcases hadj with ⟨hqW, _, _, _, _⟩ | ⟨_, a', _, hEq, hwa'⟩
      · exact False.elim (Finset.disjoint_left.mp hWY_disj hqW (heven_R t))
      · have haEq : a' = ev t := hlabel_inj_α (hEq.symm.trans (hev_eq t))
        rwa [← haEq]
    have hC_steps : ∀ t : Fin (j - 1),
        (xv ⟨t.1, by omega⟩).1 ∈ eVal (ev ⟨t.1 + 1, by omega⟩) ∧
        (xv ⟨t.1 + 1, by omega⟩).1 ∈ eVal (ev ⟨t.1 + 1, by omega⟩) := by
      intro t
      have h1 : G_inc.Adj (q.getVert (2 * (t.1 + 1))) (q.getVert (2 * t.1 + 1)) := by
        have h := (hstep_adj (2 * t.1 + 1) (by omega)).symm
        rwa [show 2 * t.1 + 1 + 1 = 2 * (t.1 + 1) by omega] at h
      have h2 : G_inc.Adj (q.getVert (2 * (t.1 + 1))) (q.getVert (2 * (t.1 + 1) + 1)) :=
        hstep_adj (2 * (t.1 + 1)) (by omega)
      exact ⟨hmem_eVal ⟨t.1 + 1, by omega⟩ _ (hodd_L ⟨t.1, by omega⟩) h1,
             hmem_eVal ⟨t.1 + 1, by omega⟩ _ (hodd_L ⟨t.1 + 1, by omega⟩) h2⟩
    have hx0_in : (xv ⟨0, by omega⟩).1 ∈ eVal (ev ⟨0, by omega⟩) := by
      have h := hstep_adj 0 (by omega)
      exact hmem_eVal ⟨0, by omega⟩ _ (hodd_L ⟨0, by omega⟩) h
    have hxlast_in : (xv ⟨j - 1, by omega⟩).1 ∈ eVal (ev ⟨0, by omega⟩) := by
      have h := (hstep_adj (q.length - 1) (by omega)).symm
      have h0 : q.getVert (q.length - 1 + 1) = q.getVert 0 := by
        rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length, SimpleGraph.Walk.getVert_zero]
      rw [h0] at h
      have hidx : 2 * (j - 1) + 1 = q.length - 1 := by omega
      rw [← hidx] at h
      exact hmem_eVal ⟨0, by omega⟩ _ (hodd_L ⟨j - 1, by omega⟩) h
    have hfl_ne : xv ⟨0, by omega⟩ ≠ xv ⟨j - 1, by omega⟩ := by
      intro hEq
      have hval : q.getVert 1 = q.getVert (q.length - 1) := by
        apply Subtype.ext
        have h := congrArg Subtype.val hEq
        dsimp only [xv] at h
        rwa [show 2 * (j - 1) + 1 = q.length - 1 by omega] at h
      rw [hval] at hfirst_last_not_same
      exact hfirst_last_not_same (bp.refl y _)
    have hfl_nadj : ¬ Aux.Adj (xv ⟨0, by omega⟩) (xv ⟨j - 1, by omega⟩) := by
      intro hadj_aux
      have hy0 : (q.getVert (2 * (⟨0, by omega⟩ : Fin j).1)).1 = y.1 := by simp
      have hy_eq : y.1 = labelOf (eVal (ev ⟨0, by omega⟩)) := by
        rw [← hy0]; exact hev_eq ⟨0, by omega⟩
      have hsame_fl : bp.sameBlock y (q.getVert 1) (q.getVert (q.length - 1)) := by
        change sameBlk y (q.getVert 1) (q.getVert (q.length - 1))
        rw [hsameBlk_spec (hev_mem ⟨0, by omega⟩) hy_eq]
        right
        have h1 : (q.getVert 1).1 ∈ eVal (ev ⟨0, by omega⟩) := hx0_in
        have h2 : (q.getVert (q.length - 1)).1 ∈ eVal (ev ⟨0, by omega⟩) := by
          simpa [xv, show 2 * (j - 1) + 1 = q.length - 1 by omega] using hxlast_in
        refine ⟨h1, h2, ?_⟩
        apply SimpleGraph.ConnectedComponent.sound
        refine SimpleGraph.Adj.reachable ?_
        change Aux.Adj ⟨(q.getVert 1).1, _⟩ ⟨(q.getVert (q.length - 1)).1, _⟩
        have hcast1 : (⟨(q.getVert 1).1, (hEinW (eVal (ev ⟨0, by omega⟩)) (ev ⟨0, by omega⟩).1.2).1 h1⟩ :
            ↑(W_rem : Set V)) = xv ⟨0, by omega⟩ := Subtype.ext rfl
        have hcast2 : (⟨(q.getVert (q.length - 1)).1, (hEinW (eVal (ev ⟨0, by omega⟩)) (ev ⟨0, by omega⟩).1.2).1 h2⟩ :
            ↑(W_rem : Set V)) = xv ⟨j - 1, by omega⟩ := by
          apply Subtype.ext
          dsimp only [xv]
          rw [show 2 * (j - 1) + 1 = q.length - 1 by omega]
        rw [hcast1, hcast2]
        exact hadj_aux
      exact hfirst_last_not_same hsame_fl
    -- All `j` labels `ev t` are distinct because `q.support.tail.Nodup`.
    have hget_inj : ∀ a b : ℕ, 1 ≤ a → a ≤ q.length → 1 ≤ b → b ≤ q.length →
        q.getVert a = q.getVert b → a = b := by
      intro a b ha1 hal hb1 hbl hEq
      have hnodup : q.support.tail.Nodup := hq.support_nodup
      have hlen_tail : q.support.tail.length = q.length := by
        rw [List.length_tail, q.length_support]; omega
      have ha_in : a - 1 < q.support.tail.length := by omega
      have hb_in : b - 1 < q.support.tail.length := by omega
      have h1 : q.support.tail[a - 1]'ha_in = q.getVert a := by
        rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
        congr 1; omega
      have h2 : q.support.tail[b - 1]'hb_in = q.getVert b := by
        rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
        congr 1; omega
      have hfin : (⟨a - 1, ha_in⟩ : Fin q.support.tail.length) = ⟨b - 1, hb_in⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) (h1.trans (hEq.trans h2.symm))
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      omega
    have hev_inj : Function.Injective ev := by
      intro t₁ t₂ hEq
      have hqEq : q.getVert (2 * t₁.1) = q.getVert (2 * t₂.1) := by
        apply Subtype.ext
        rw [hev_eq t₁, hev_eq t₂, hEq]
      by_cases h1 : t₁.1 = 0
      · by_cases h2 : t₂.1 = 0
        · exact Fin.ext (h1.trans h2.symm)
        · exfalso
          have hqend : q.getVert q.length = q.getVert (2 * t₂.1) := by
            have h0 : q.getVert q.length = q.getVert 0 := by
              rw [q.getVert_length, SimpleGraph.Walk.getVert_zero]
            rw [h0]
            simpa [h1] using hqEq
          have := hget_inj q.length (2 * t₂.1) (by omega) le_rfl (by omega) (by omega) hqend
          omega
      · by_cases h2 : t₂.1 = 0
        · exfalso
          have hqend : q.getVert (2 * t₁.1) = q.getVert q.length := by
            have h0 : q.getVert q.length = q.getVert 0 := by
              rw [q.getVert_length, SimpleGraph.Walk.getVert_zero]
            rw [h0]
            simpa [h2] using hqEq
          have := hget_inj (2 * t₁.1) q.length (by omega) (by omega) (by omega) le_rfl hqend
          omega
        · have := hget_inj (2 * t₁.1) (2 * t₂.1) (by omega) (by omega) (by omega) (by omega) hqEq
          exact Fin.ext (by omega)
    let C : Finset α := Finset.univ.image ev
    have hC_card : C.card = j := by
      rw [Finset.card_image_of_injective _ hev_inj, Finset.card_univ, Fintype.card_fin]
    have hC_viol : C ∈ 𝒞_viol := by
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj2, hj_le⟩, ?_⟩
      simp only [ViolSets, hj2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hC_card, xv, ev, rfl, hC_steps, hx0_in, hxlast_in, hfl_ne, hfl_nadj⟩
    have hC_sub : C ⊆ L_final := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨t, _, rfl⟩
      exact hev_mem t
    exact hL_final_no_viol C hC_viol hC_sub
  exact ⟨V_inc, G_inc, inferInstance, L_inc, R_inc, inferInstance, inferInstance, bp,
    hV_inc_ne, hG_inc_le, hcond, hG_inc_avg, hG_inc_max⟩

end Conjectures.Erdos.P585
