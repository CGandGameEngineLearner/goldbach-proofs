import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff Classical
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgDiag

/-! ### Grid Diagonalization Identity and Per-Box Exterior Bound -/

/-- Exact partition difference identity for `bivSignedOffDiag` over a finite disjoint measurable partition
`Q = ⋃ k ∈ G, D k` with a symmetric integrable kernel `K`. -/
private lemma bivSignedOffDiag_partition_diff {d M : ℕ} {ι : Type*} [DecidableEq ι]
    (pts : Fin M → Ed d) (ρ : ℝ) (G : Finset ι) (D : ι → Set (Ed d)) (Q : Set (Ed d))
    (hQ_eq : Q = ⋃ k ∈ G, D k)
    (hDm : ∀ k ∈ G, MeasurableSet (D k))
    (hD_disj : ∀ k1 ∈ G, ∀ k2 ∈ G, k1 ≠ k2 → Disjoint (D k1) (D k2))
    (K : Ed d → Ed d → ℝ)
    (hK_symm : ∀ u v : Ed d, K u v = K v u)
    (hK_iy : ∀ x ∈ Q, IntegrableOn (K x) Q volume)
    (hK_out : IntegrableOn (fun x => ∫ y in Q, K x y ∂volume) Q volume)
    (hK_out_D : ∀ k ∈ G, IntegrableOn (fun x => ∫ y in D k, K x y ∂volume) (D k) volume) :
    bivSignedOffDiag d M pts ρ Q K - ∑ k ∈ G, bivSignedOffDiag d M pts ρ (D k) K =
      ∑ k ∈ G, (
        (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ D k),
          ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ Q \ D k), K (pts p) (pts q)) -
        2 * ρ * (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ D k), ∫ y in Q \ D k, K (pts p) y ∂volume) +
        ρ ^ 2 * ∫ x in D k, ∫ y in Q \ D k, K x y ∂volume ∂volume) := by
  have hD_sub : ∀ k ∈ G, D k ⊆ Q := fun k hk => by rw [hQ_eq]; exact Set.subset_biUnion_of_mem hk
  let F_Q : Finset (Fin M) := Finset.univ.filter fun p => pts p ∈ Q
  let F_k : ι → Finset (Fin M) := fun k => Finset.univ.filter fun p => pts p ∈ D k
  let F_c : ι → Finset (Fin M) := fun k => Finset.univ.filter fun q => pts q ∈ Q \ D k
  have hF_disj : Set.PairwiseDisjoint (G : Set ι) F_k := fun k1 hk1 k2 hk2 hne => by
    show Disjoint (F_k k1) (F_k k2)
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact Set.disjoint_left.mp (hD_disj k1 hk1 k2 hk2 hne) (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hF_cov : F_Q = G.biUnion F_k := by
    ext p; simp only [F_Q, F_k, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hQ_eq, Set.mem_iUnion, exists_prop]
  have hF_split : ∀ k ∈ G, F_Q = F_k k ∪ F_c k ∧ Disjoint (F_k k) (F_c k) := fun k hk => by
    refine ⟨?_, ?_⟩
    · ext q; simp only [F_Q, F_k, F_c, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff]
      constructor
      · intro hq; by_cases h : pts q ∈ D k; exact Or.inl h; exact Or.inr ⟨hq, h⟩
      · rintro (h | ⟨hq, _⟩); exact hD_sub k hk h; exact hq
    · rw [Finset.disjoint_left]; intro q h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  -- Term 1: double sum difference
  have hT1 : (∑ p ∈ F_Q, ∑ q ∈ F_Q, if p = q then 0 else K (pts p) (pts q)) -
      (∑ k ∈ G, ∑ p ∈ F_k k, ∑ q ∈ F_k k, if p = q then 0 else K (pts p) (pts q)) =
      ∑ k ∈ G, ∑ p ∈ F_k k, ∑ q ∈ F_c k, K (pts p) (pts q) := by
    rw [hF_cov, Finset.sum_biUnion hF_disj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hu, hd⟩ := hF_split k hk
    rw [← hF_cov, hu, Finset.sum_union hd, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hpq : p ≠ q := fun heq => by
      subst heq; exact (Finset.mem_filter.mp hq).2.2 (Finset.mem_filter.mp hp).2
    simp only [hpq, ite_false]
  -- Integral split `∫_Q f = ∫_{D k} f + ∫_{Q \ D k} f`
  have hint_split : ∀ k ∈ G, ∀ {f : Ed d → ℝ}, IntegrableOn f Q volume →
      ∫ y in Q, f y ∂volume = (∫ y in D k, f y ∂volume) + ∫ y in Q \ D k, f y ∂volume := fun k hk {f} hf => by
    have hEq : Q = D k ∪ (Q \ D k) := (Set.union_sdiff_cancel (hD_sub k hk)).symm
    have hdj : Disjoint (D k) (Q \ D k) := disjoint_sdiff_self_right
    have hQm : MeasurableSet Q := by rw [hQ_eq]; exact Finset.measurableSet_biUnion G hDm
    conv_lhs => rw [hEq]
    exact setIntegral_union hdj (hQm.diff (hDm k hk)) (hf.mono_set (hD_sub k hk)) (hf.mono_set Set.sdiff_subset)
  -- Term 2: single sum + integral difference
  have hT2 : (∑ p ∈ F_Q, ∫ y in Q, K (pts p) y ∂volume) -
      (∑ k ∈ G, ∑ p ∈ F_k k, ∫ y in D k, K (pts p) y ∂volume) =
      ∑ k ∈ G, ∑ p ∈ F_k k, ∫ y in Q \ D k, K (pts p) y ∂volume := by
    rw [hF_cov, Finset.sum_biUnion hF_disj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpQ : pts p ∈ Q := hD_sub k hk (Finset.mem_filter.mp hp).2
    rw [hint_split k hk (hK_iy (pts p) hpQ), add_sub_cancel_left]
  -- Term 3: equal to Term 2 by symmetry `hK_symm`
  have hT3 : (∑ q ∈ F_Q, ∫ x in Q, K x (pts q) ∂volume) -
      (∑ k ∈ G, ∑ q ∈ F_k k, ∫ x in D k, K x (pts q) ∂volume) =
      ∑ k ∈ G, ∑ p ∈ F_k k, ∫ y in Q \ D k, K (pts p) y ∂volume := by
    have ha : ∑ q ∈ F_Q, ∫ x in Q, K x (pts q) ∂volume = ∑ q ∈ F_Q, ∫ y in Q, K (pts q) y ∂volume :=
      Finset.sum_congr rfl fun q _ => integral_congr_ae (Eventually.of_forall fun x => hK_symm x (pts q))
    have hb : ∑ k ∈ G, ∑ q ∈ F_k k, ∫ x in D k, K x (pts q) ∂volume =
        ∑ k ∈ G, ∑ q ∈ F_k k, ∫ y in D k, K (pts q) y ∂volume :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ =>
        integral_congr_ae (Eventually.of_forall fun x => hK_symm x (pts q))
    rw [ha, hb]; exact hT2
  -- Term 4: double integral difference
  have hT4 : (∫ x in Q, ∫ y in Q, K x y ∂volume ∂volume) -
      (∑ k ∈ G, ∫ x in D k, ∫ y in D k, K x y ∂volume ∂volume) =
      ∑ k ∈ G, ∫ x in D k, ∫ y in Q \ D k, K x y ∂volume ∂volume := by
    have hbi : ∫ x in Q, ∫ y in Q, K x y ∂volume ∂volume =
        ∑ k ∈ G, ∫ x in D k, ∫ y in Q, K x y ∂volume ∂volume := by
      have hbi0 := integral_biUnion_finset_aux (g := fun x => ∫ y in Q, K x y ∂volume) G hDm hD_disj
        fun k hk => hK_out.mono_set (hD_sub k hk)
      rwa [← hQ_eq] at hbi0
    rw [hbi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hQ_sub_int : IntegrableOn (fun x => ∫ y in Q, K x y ∂volume) (D k) volume :=
      hK_out.mono_set (hD_sub k hk)
    have hdiff_int : IntegrableOn (fun x => ∫ y in Q \ D k, K x y ∂volume) (D k) volume := by
      refine (hQ_sub_int.sub (hK_out_D k hk)).congr_fun (fun x hx => ?_) (hDm k hk)
      simp only [Pi.sub_apply]
      rw [hint_split k hk (hK_iy x (hD_sub k hk hx)), add_sub_cancel_left]
    have hadd : ∫ x in D k, ∫ y in Q, K x y ∂volume ∂volume =
        (∫ x in D k, ∫ y in D k, K x y ∂volume ∂volume) + ∫ x in D k, ∫ y in Q \ D k, K x y ∂volume ∂volume := by
      rw [← integral_add (hK_out_D k hk) hdiff_int]
      exact setIntegral_congr_fun (hDm k hk) fun x hx => hint_split k hk (hK_iy x (hD_sub k hk hx))
    linarith only [hadd]
  have hL_eq : bivSignedOffDiag d M pts ρ Q K =
      (∑ p ∈ F_Q, ∑ q ∈ F_Q, if p = q then 0 else K (pts p) (pts q)) -
        ρ * (∑ p ∈ F_Q, ∫ y in Q, K (pts p) y ∂volume) -
        ρ * (∑ q ∈ F_Q, ∫ x in Q, K x (pts q) ∂volume) +
        ρ ^ 2 * ∫ x in Q, ∫ y in Q, K x y ∂volume ∂volume := by
    unfold bivSignedOffDiag; congr 1
  have hR_eq : ∑ k ∈ G, bivSignedOffDiag d M pts ρ (D k) K =
      (∑ k ∈ G, ∑ p ∈ F_k k, ∑ q ∈ F_k k, if p = q then 0 else K (pts p) (pts q)) -
        ρ * (∑ k ∈ G, ∑ p ∈ F_k k, ∫ y in D k, K (pts p) y ∂volume) -
        ρ * (∑ k ∈ G, ∑ q ∈ F_k k, ∫ x in D k, K x (pts q) ∂volume) +
        ρ ^ 2 * ∑ k ∈ G, ∫ x in D k, ∫ y in D k, K x y ∂volume ∂volume := by
    unfold bivSignedOffDiag
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [hL_eq, hR_eq]
  change _ = ∑ k ∈ G, ((∑ p ∈ F_k k, ∑ q ∈ F_c k, K (pts p) (pts q)) -
      2 * ρ * (∑ p ∈ F_k k, ∫ y in Q \ D k, K (pts p) y ∂volume) +
      ρ ^ 2 * ∫ x in D k, ∫ y in Q \ D k, K x y ∂volume ∂volume)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcomb :
      ((∑ p ∈ F_Q, ∑ q ∈ F_Q, if p = q then 0 else K (pts p) (pts q)) -
          ρ * (∑ p ∈ F_Q, ∫ y in Q, K (pts p) y ∂volume) -
          ρ * (∑ q ∈ F_Q, ∫ x in Q, K x (pts q) ∂volume) +
          ρ ^ 2 * ∫ x in Q, ∫ y in Q, K x y ∂volume ∂volume) -
      ((∑ k ∈ G, ∑ p ∈ F_k k, ∑ q ∈ F_k k, if p = q then 0 else K (pts p) (pts q)) -
          ρ * (∑ k ∈ G, ∑ p ∈ F_k k, ∫ y in D k, K (pts p) y ∂volume) -
          ρ * (∑ k ∈ G, ∑ q ∈ F_k k, ∫ x in D k, K x (pts q) ∂volume) +
          ρ ^ 2 * ∑ k ∈ G, ∫ x in D k, ∫ y in D k, K x y ∂volume ∂volume) =
      ((∑ p ∈ F_Q, ∑ q ∈ F_Q, if p = q then 0 else K (pts p) (pts q)) -
          ∑ k ∈ G, ∑ p ∈ F_k k, ∑ q ∈ F_k k, if p = q then 0 else K (pts p) (pts q)) -
        ρ * ((∑ p ∈ F_Q, ∫ y in Q, K (pts p) y ∂volume) -
          ∑ k ∈ G, ∑ p ∈ F_k k, ∫ y in D k, K (pts p) y ∂volume) -
        ρ * ((∑ q ∈ F_Q, ∫ x in Q, K x (pts q) ∂volume) -
          ∑ k ∈ G, ∑ q ∈ F_k k, ∫ x in D k, K x (pts q) ∂volume) +
        ρ ^ 2 * ((∫ x in Q, ∫ y in Q, K x y ∂volume ∂volume) -
          ∑ k ∈ G, ∫ x in D k, ∫ y in D k, K x y ∂volume ∂volume) := by ring
  rw [hcomb, hT1, hT2, hT3, hT4]; ring

/-- Volume and separated-point cardinality of the boundary strip `D \ Int_D` of a `W`-cube `D = boxSet d z0 W`. -/
private lemma box_strip_card_and_volume {d M : ℕ} (hd : 2 ≤ d)
    {pts : Fin M → Ed d} {c_sep : ℝ} (hc_pos : 0 < c_sep)
    (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (z0 : Ed d) {W δ : ℝ} (hδ1 : 1 ≤ δ) (h2δW : 2 * δ ≤ W) :
    let D := boxSet d z0 W
    let IntD := boxSet d (WithLp.toLp 2 fun j : Fin d => z0.ofLp j + δ) (W - 2 * δ)
    let Strip := D \ IntD
    let C_slab := (2 / min (c_sep / (2 * (d : ℝ))) 1) ^ d
    IntD ⊆ D ∧
    ((Finset.univ.filter fun p : Fin M => pts p ∈ IntD).card : ℝ) ≤ C_slab * W ^ d ∧
    ((Finset.univ.filter fun p : Fin M => pts p ∈ Strip).card : ℝ) ≤ 2 * (d : ℝ) * C_slab * δ * W ^ (d - 1) ∧
    (volume IntD).toReal ≤ W ^ d ∧
    (volume Strip).toReal ≤ 2 * (d : ℝ) * δ * W ^ (d - 1) := by
  have hδ_pos : 0 < δ := by linarith only [hδ1]
  have hW1 : 1 ≤ W := by linarith only [hδ1, h2δW]
  have hW_pos : 0 < W := by linarith only [hW1]
  let D := boxSet d z0 W
  let IntD := boxSet d (WithLp.toLp 2 fun j : Fin d => z0.ofLp j + δ) (W - 2 * δ)
  let Strip := D \ IntD
  let C_slab : ℝ := (2 / min (c_sep / (2 * (d : ℝ))) 1) ^ d
  have hInt_sub : IntD ⊆ D := fun u hu i => by
    have hi := hu i; dsimp only [WithLp.toLp_ofLp] at hi
    constructor <;> linarith only [hi.1, hi.2, hδ_pos]
  -- Card of `IntD` via `slab_sep_card_le` on `D`
  have hInt_card : ((Finset.univ.filter fun p : Fin M => pts p ∈ IntD).card : ℝ) ≤ C_slab * W ^ d := by
    have hsub : (Finset.univ.filter fun p : Fin M => pts p ∈ IntD) ⊆
        Finset.univ.filter fun p : Fin M => ∀ j : Fin d, z0.ofLp j ≤ (pts p).ofLp j ∧ (pts p).ofLp j ≤ z0.ofLp j + W :=
      fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun j => by
        have h := hInt_sub (Finset.mem_filter.mp hp).2 j; exact ⟨h.1, h.2.le⟩⟩
    have hc1 : ((Finset.univ.filter fun p : Fin M => pts p ∈ IntD).card : ℝ) ≤
        ((Finset.univ.filter fun p : Fin M => ∀ j : Fin d, z0.ofLp j ≤ (pts p).ofLp j ∧ (pts p).ofLp j ≤ z0.ofLp j + W).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hc2 := slab_sep_card_le (by omega) hc_pos hsep (fun j => z0.ofLp j) (fun _ => W) (fun _ => hW1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc2
    exact hc1.trans hc2
  -- Cover `Strip` by `2 * d` slabs of side `(δ, W, ..., W)`
  let SlabL : Fin d → Set (Ed d) := fun j =>
    {u : Ed d | ∀ i : Fin d, z0.ofLp i ≤ u.ofLp i ∧ u.ofLp i < z0.ofLp i + (if i = j then δ else W)}
  let SlabH : Fin d → Set (Ed d) := fun j =>
    {u : Ed d | ∀ i : Fin d, (if i = j then z0.ofLp i + (W - δ) else z0.ofLp i) ≤ u.ofLp i ∧
      u.ofLp i < (if i = j then z0.ofLp i + (W - δ) else z0.ofLp i) + (if i = j then δ else W)}
  have hStrip_cov : Strip ⊆ ⋃ j : Fin d, (SlabL j ∪ SlabH j) := by
    intro u ⟨huD, huNotInt⟩
    have hex : ∃ j : Fin d, ¬(z0.ofLp j + δ ≤ u.ofLp j ∧ u.ofLp j < z0.ofLp j + δ + (W - 2 * δ)) := by
      by_contra hall; push Not at hall; exact huNotInt fun j => hall j
    obtain ⟨j, hj⟩ := hex
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    by_cases hlt : u.ofLp j < z0.ofLp j + δ
    · left; intro i; split_ifs with hij
      · subst hij; exact ⟨(huD i).1, hlt⟩
      · exact huD i
    · push Not at hlt
      have hge : z0.ofLp j + (W - δ) ≤ u.ofLp j := by
        have hnot2 : ¬(u.ofLp j < z0.ofLp j + δ + (W - 2 * δ)) := fun h2 => hj ⟨hlt, h2⟩
        push Not at hnot2; linarith only [hnot2]
      right; intro i; split_ifs with hij
      · subst hij; exact ⟨hge, by linarith only [(huD i).2]⟩
      · exact huD i
  have hprod_s : ∀ j : Fin d, ∏ i : Fin d, (if i = j then δ else W) = δ * W ^ (d - 1) := fun j => by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) (fun i => if i = j then δ else W) (Finset.mem_univ j)
    rw [← hsplit, show (if j = j then δ else W) = δ by simp]
    have hrest : ∏ i ∈ Finset.univ.erase j, (if i = j then δ else W) = W ^ (d - 1) := by
      have heq : ∏ i ∈ Finset.univ.erase j, (if i = j then δ else W) = ∏ _i ∈ Finset.univ.erase j, W :=
        Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [hrest]
  -- Card of `Strip`
  have hStrip_card : ((Finset.univ.filter fun p : Fin M => pts p ∈ Strip).card : ℝ) ≤
      2 * (d : ℝ) * C_slab * δ * W ^ (d - 1) := by
    let F_L : Fin d → Finset (Fin M) := fun j => Finset.univ.filter fun p =>
      ∀ i : Fin d, z0.ofLp i ≤ (pts p).ofLp i ∧ (pts p).ofLp i ≤ z0.ofLp i + (if i = j then δ else W)
    let F_H : Fin d → Finset (Fin M) := fun j => Finset.univ.filter fun p =>
      ∀ i : Fin d, (if i = j then z0.ofLp i + (W - δ) else z0.ofLp i) ≤ (pts p).ofLp i ∧
        (pts p).ofLp i ≤ (if i = j then z0.ofLp i + (W - δ) else z0.ofLp i) + (if i = j then δ else W)
    have hsub : (Finset.univ.filter fun p : Fin M => pts p ∈ Strip) ⊆ Finset.univ.biUnion fun j : Fin d => F_L j ∪ F_H j := by
      intro p hp
      rcases Set.mem_iUnion.mp (hStrip_cov (Finset.mem_filter.mp hp).2) with ⟨j, hjL | hjH⟩
      · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun i => ⟨(hjL i).1, (hjL i).2.le⟩⟩
      · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun i => ⟨(hjH i).1, (hjH i).2.le⟩⟩
    have hc_le : ((Finset.univ.filter fun p : Fin M => pts p ∈ Strip).card : ℝ) ≤
        ∑ j : Fin d, (((F_L j).card : ℝ) + ((F_H j).card : ℝ)) := by
      have h1 : (Finset.univ.filter fun p : Fin M => pts p ∈ Strip).card ≤
          ∑ j : Fin d, ((F_L j).card + (F_H j).card) :=
        (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun j _ => Finset.card_union_le _ _))
      exact_mod_cast h1
    have hj_bd : ∀ j : Fin d, ((F_L j).card : ℝ) + ((F_H j).card : ℝ) ≤ 2 * C_slab * δ * W ^ (d - 1) := fun j => by
      have hs1 : ∀ i : Fin d, 1 ≤ (if i = j then δ else W) := fun i => by split_ifs; exact hδ1; exact hW1
      have hL := slab_sep_card_le (by omega) hc_pos hsep (fun i => z0.ofLp i) (fun i => if i = j then δ else W) hs1
      have hH := slab_sep_card_le (by omega) hc_pos hsep
        (fun i => if i = j then z0.ofLp i + (W - δ) else z0.ofLp i) (fun i => if i = j then δ else W) hs1
      rw [hprod_s j] at hL hH
      linarith only [hL, hH]
    calc _ ≤ ∑ _j : Fin d, (2 * C_slab * δ * W ^ (d - 1)) := hc_le.trans (Finset.sum_le_sum fun j _ => hj_bd j)
      _ = (d : ℝ) * (2 * C_slab * δ * W ^ (d - 1)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (d : ℝ) * C_slab * δ * W ^ (d - 1) := by ring
  -- Volumes of `IntD` and `Strip`
  have hInt_vol : (volume IntD).toReal ≤ W ^ d := by
    have hle : volume IntD ≤ volume D := measure_mono hInt_sub
    have hfin : volume D ≠ ⊤ := by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.toReal_mono hfin hle).trans_eq (volume_boxSet d z0 hW_pos.le)
  have hvol_slab : ∀ (a s : Fin d → ℝ), (∀ i, 0 ≤ s i) →
      volume {u : Ed d | ∀ i : Fin d, a i ≤ u.ofLp i ∧ u.ofLp i < a i + s i} = ENNReal.ofReal (∏ i : Fin d, s i) := fun a s hs => by
    have hmp := PiLp.volume_preserving_ofLp (Fin d)
    let Q_s : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d => Ico (a i) (a i + s i)
    have hQm_s : MeasurableSet Q_s := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hpre : (WithLp.ofLp : Ed d → (Fin d → ℝ)) ⁻¹' Q_s =
        {u : Ed d | ∀ i : Fin d, a i ≤ u.ofLp i ∧ u.ofLp i < a i + s i} := by ext u; simp [Q_s]
    rw [← hpre, hmp.measure_preimage hQm_s.nullMeasurableSet, volume_pi_pi]
    have hprod : ∏ i : Fin d, volume (Ico (a i) (a i + s i)) = ∏ i : Fin d, ENNReal.ofReal (s i) :=
      Finset.prod_congr rfl fun i _ => by rw [Real.volume_Ico, add_sub_cancel_left]
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun i _ => hs i]
  have hStrip_vol : (volume Strip).toReal ≤ 2 * (d : ℝ) * δ * W ^ (d - 1) := by
    have hle1 : volume Strip ≤ ∑ j : Fin d, (volume (SlabL j) + volume (SlabH j)) := by
      calc volume Strip ≤ volume (⋃ j : Fin d, (SlabL j ∪ SlabH j)) := measure_mono hStrip_cov
        _ ≤ ∑ j : Fin d, volume (SlabL j ∪ SlabH j) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ j : Fin d, (volume (SlabL j) + volume (SlabH j)) := Finset.sum_le_sum fun j _ => measure_union_le _ _
    have hs_nn : ∀ j : Fin d, ∀ i : Fin d, 0 ≤ (if i = j then δ else W) := fun j i => by split_ifs; exact hδ_pos.le; exact hW_pos.le
    have hterm : ∀ j : Fin d, volume (SlabL j) + volume (SlabH j) = ENNReal.ofReal (2 * δ * W ^ (d - 1)) := fun j => by
      rw [hvol_slab _ _ (hs_nn j), hvol_slab _ _ (hs_nn j), hprod_s j,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle1
    have hEq : (d : ℝ≥0∞) * ENNReal.ofReal (2 * δ * W ^ (d - 1)) = ENNReal.ofReal (2 * (d : ℝ) * δ * W ^ (d - 1)) := by
      rw [show (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) from (ENNReal.ofReal_natCast d).symm,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
      congr 1; ring
    rw [hEq] at hle1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1).trans_eq (ENNReal.toReal_ofReal (by positivity))
  exact ⟨hInt_sub, hInt_card, hStrip_card, hInt_vol, hStrip_vol⟩

/-- Per-box exterior interaction bound for a single grid cell `D = boxSet d z0 W ⊆ Q`. -/
private lemma bivSignedOffDiag_box_exterior_bound {d M : ℕ} (hd : 2 ≤ d)
    {pts : Fin M → Ed d} {c_sep ρ C_K C_disc C_int : ℝ}
    (hc_pos : 0 < c_sep) (hρ : 0 < ρ) (hCK_pos : 0 < C_K) (hCdisc_pos : 0 < C_disc) (hCint_pos : 0 < C_int)
    (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (hdisc : ∀ (p : Fin M) {L : ℝ}, 1 ≤ L →
      ∑ q ∈ Finset.univ.erase p, ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (16 * L ^ 2)) ≤ C_disc * L)
    (hint16 : ∀ {L : ℝ}, 0 < L →
      Integrable (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (16 * L ^ 2))) volume ∧
      ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (16 * L ^ 2)) ∂volume ≤ C_int * L)
    (z0 : Ed d) {W L δ B : ℝ} (hL1 : 1 ≤ L) (hδ1 : 1 ≤ δ) (h2δW : 2 * δ ≤ W) (hB : 0 ≤ B)
    {Q : Set (Ed d)} (hQm : MeasurableSet Q) (hDQ : boxSet d z0 W ⊆ Q)
    {K : Ed d → Ed d → ℝ}
    (hK_iy : ∀ x ∈ Q, IntegrableOn (K x) Q volume)
    (hK_out : IntegrableOn (fun x => ∫ y in Q, K x y ∂volume) Q volume)
    (hK_out_D : IntegrableOn (fun x => ∫ y in boxSet d z0 W, K x y ∂volume) (boxSet d z0 W) volume)
    (hK_bd : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
      |K u v| ≤ C_K * B * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) :
    let D := boxSet d z0 W
    let C_slab := (2 / min (c_sep / (2 * (d : ℝ))) 1) ^ d
    let C_box := C_K * (C_disc + 2 * ρ * C_int + ρ ^ 2 * C_int) * (2 * (d : ℝ) * (C_slab + 1))
    |(∑ p ∈ Finset.univ.filter (fun p => pts p ∈ D),
        ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ Q \ D), K (pts p) (pts q)) -
      2 * ρ * (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ D), ∫ y in Q \ D, K (pts p) y ∂volume) +
      ρ ^ 2 * ∫ x in D, ∫ y in Q \ D, K x y ∂volume ∂volume| ≤
      C_box * B * (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hL_pos : 0 < L := by linarith only [hL1]
  have hδ_pos : 0 < δ := by linarith only [hδ1]
  have hW_pos : 0 < W := by linarith only [hδ1, h2δW]
  let D := boxSet d z0 W
  let IntD := boxSet d (WithLp.toLp 2 fun j : Fin d => z0.ofLp j + δ) (W - 2 * δ)
  let Strip := D \ IntD
  let E_δ : ℝ := Real.exp (-(δ ^ 2) / (16 * L ^ 2))
  let C_slab : ℝ := (2 / min (c_sep / (2 * (d : ℝ))) 1) ^ d
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hInt_m : MeasurableSet IntD := measurableSet_boxSet d _ _
  have hStrip_m : MeasurableSet Strip := hDm.diff hInt_m
  obtain ⟨hInt_sub, hInt_card, hStrip_card, hInt_vol, hStrip_vol⟩ :=
    box_strip_card_and_volume hd hc_pos hsep z0 hδ1 h2δW
  obtain ⟨hh16_int, hh16_le⟩ := hint16 hL_pos
  -- Distance from `IntD` to `Q \ D` is `≥ δ`
  have hdist_Int : ∀ u ∈ IntD, ∀ v ∈ Q \ D, δ ≤ ‖u - v‖ := fun u hu v hv => by
    have hv_notD : v ∉ D := hv.2
    have hex : ∃ i : Fin d, ¬(z0.ofLp i ≤ v.ofLp i ∧ v.ofLp i < z0.ofLp i + W) := by
      by_contra hall; push Not at hall; exact hv_notD hall
    obtain ⟨i, hi⟩ := hex
    have hui := hu i; dsimp only [WithLp.toLp_ofLp] at hui
    have habs : δ ≤ |u.ofLp i - v.ofLp i| := by
      by_cases hlt : v.ofLp i < z0.ofLp i
      · rw [abs_of_pos (by linarith only [hui.1, hlt, hδ_pos])]; linarith only [hui.1, hlt]
      · push Not at hlt
        have hge : z0.ofLp i + W ≤ v.ofLp i := by
          by_contra hlt2; push Not at hlt2; exact hi ⟨hlt, hlt2⟩
        rw [abs_of_neg (by linarith only [hui.2, hge, hδ_pos])]; linarith only [hui.2, hge]
    have hnorm := PiLp.norm_apply_le (u - v) i
    have hsub : ‖(u - v).ofLp i‖ = |u.ofLp i - v.ofLp i| := by rw [Real.norm_eq_abs]; rfl
    rw [hsub] at hnorm; linarith only [hnorm, habs]
  -- Pointwise decay with `exp(-r^2 / (16 L^2))` for `Strip` (factor `1`) and `IntD` (factor `E_δ`)
  have hK_strip : ∀ u ∈ Strip, ∀ v ∈ Q \ D,
      |K u v| ≤ C_K * B * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (16 * L ^ 2)) := fun u hu v hv => by
    have huv : u ≠ v := fun heq => hv.2 (heq ▸ hu.1)
    have h1 := hK_bd u (hDQ hu.1) v hv.1 huv
    have hexp : Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) ≤ Real.exp (-(‖u - v‖ ^ 2) / (16 * L ^ 2)) :=
      Real.exp_le_exp.mpr (by
        have hnn : 0 ≤ ‖u - v‖ ^ 2 / (16 * L ^ 2) := by positivity
        have hEq : -(‖u - v‖ ^ 2) / (8 * L ^ 2) = -(2 * (‖u - v‖ ^ 2 / (16 * L ^ 2))) := by ring
        have hEq2 : -(‖u - v‖ ^ 2) / (16 * L ^ 2) = -(‖u - v‖ ^ 2 / (16 * L ^ 2)) := by ring
        linarith only [hnn, hEq, hEq2])
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hK_int : ∀ u ∈ IntD, ∀ v ∈ Q \ D,
      |K u v| ≤ (C_K * B * E_δ) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (16 * L ^ 2)) := fun u hu v hv => by
    have hδ_le : δ ≤ ‖u - v‖ := hdist_Int u hu v hv
    have huv : u ≠ v := fun heq => by rw [heq, sub_self, norm_zero] at hδ_le; linarith only [hδ_pos, hδ_le]
    have h1 := hK_bd u (hDQ (hInt_sub hu)) v hv.1 huv
    have hexp : Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) ≤ E_δ * Real.exp (-(‖u - v‖ ^ 2) / (16 * L ^ 2)) := by
      dsimp only [E_δ]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : δ ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
      have hsp : -(‖u - v‖ ^ 2) / (8 * L ^ 2) = -(‖u - v‖ ^ 2) / (16 * L ^ 2) + -(‖u - v‖ ^ 2) / (16 * L ^ 2) := by ring
      have hdiv : -(‖u - v‖ ^ 2) / (16 * L ^ 2) ≤ -(δ ^ 2) / (16 * L ^ 2) :=
        div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
      linarith only [hsp, hdiv]
    exact (h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)
  -- Per-point sum and integral helpers over `Q \ D`
  have hsum_pt : ∀ (p : Fin M) (c0 : ℝ), 0 ≤ c0 →
      (∀ q ∈ Finset.univ.filter (fun q => pts q ∈ Q \ D),
        |K (pts p) (pts q)| ≤ c0 * ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (16 * L ^ 2))) →
      pts p ∈ D →
      ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ Q \ D), |K (pts p) (pts q)| ≤ c0 * (C_disc * L) := fun p c0 hc0 hbd hpD => by
    have hsub_er : Finset.univ.filter (fun q : Fin M => pts q ∈ Q \ D) ⊆ Finset.univ.erase p := fun q hq => by
      refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_filter.mp hq).2.2 (heq ▸ hpD), Finset.mem_univ q⟩
    calc ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ Q \ D), |K (pts p) (pts q)|
        ≤ ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ Q \ D),
            (c0 * (‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (16 * L ^ 2)))) :=
          Finset.sum_le_sum fun q hq => (hbd q hq).trans_eq (mul_assoc _ _ _)
      _ ≤ ∑ q ∈ Finset.univ.erase p,
            (c0 * (‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (16 * L ^ 2)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun _ _ _ => by positivity
      _ = c0 * ∑ q ∈ Finset.univ.erase p,
            ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (16 * L ^ 2)) := by rw [← Finset.mul_sum]
      _ ≤ c0 * (C_disc * L) := mul_le_mul_of_nonneg_left (hdisc p hL1) hc0
  have hint_pt : ∀ (u : Ed d) (c0 : ℝ), 0 ≤ c0 → u ∈ D →
      (∀ v ∈ Q \ D, |K u v| ≤ c0 * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (16 * L ^ 2))) →
      |∫ y in Q \ D, K u y ∂volume| ≤ c0 * (C_int * L) := fun u c0 hc0 huD hbd => by
    have hdom : Integrable (fun y : Ed d => c0 * (‖u - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - y‖ ^ 2) / (16 * L ^ 2)))) volume :=
      ((hh16_int.comp_sub_right u).congr (Eventually.of_forall fun y => by rw [norm_sub_rev])).const_mul c0
    have hshift : ∫ y : Ed d, ‖u - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - y‖ ^ 2) / (16 * L ^ 2)) ∂volume =
        ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (16 * L ^ 2)) ∂volume := by
      have h1 := integral_sub_right_eq_self (μ := (volume : Measure (Ed d)))
        (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (16 * L ^ 2))) u
      simpa only [norm_sub_rev] using h1
    calc |∫ y in Q \ D, K u y ∂volume| ≤ ∫ y in Q \ D, |K u y| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ y in Q \ D, (c0 * (‖u - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - y‖ ^ 2) / (16 * L ^ 2)))) ∂volume :=
          setIntegral_mono_on (IntegrableOn.mono_set (hK_iy u (hDQ huD)).abs Set.sdiff_subset) hdom.integrableOn (hQm.diff hDm)
            fun y hy => (hbd y hy).trans_eq (mul_assoc _ _ _)
      _ ≤ ∫ y : Ed d, (c0 * (‖u - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - y‖ ^ 2) / (16 * L ^ 2)))) ∂volume :=
          setIntegral_le_integral hdom (Eventually.of_forall fun _ => by positivity)
      _ = c0 * ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (16 * L ^ 2)) ∂volume := by
          rw [integral_const_mul, hshift]
      _ ≤ c0 * (C_int * L) := mul_le_mul_of_nonneg_left hh16_le hc0
  -- Split outer point set `F_D = F_Int ∪ F_Strip` and outer set `D = IntD ∪ Strip`
  let F_D : Finset (Fin M) := Finset.univ.filter fun p => pts p ∈ D
  let F_Int : Finset (Fin M) := Finset.univ.filter fun p => pts p ∈ IntD
  let F_Strip : Finset (Fin M) := Finset.univ.filter fun p => pts p ∈ Strip
  let F_c : Finset (Fin M) := Finset.univ.filter fun q => pts q ∈ Q \ D
  have hFD_split : F_D = F_Int ∪ F_Strip ∧ Disjoint F_Int F_Strip := by
    refine ⟨?_, ?_⟩
    · ext p; simp only [F_D, F_Int, F_Strip, Strip, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff]
      constructor
      · intro hp; by_cases h : pts p ∈ IntD; exact Or.inl h; exact Or.inr ⟨hp, h⟩
      · rintro (h | ⟨hp, _⟩); exact hInt_sub h; exact hp
    · rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  -- Bound Term 1 (`∑_{p ∈ F_D} ∑_{q ∈ F_c} K`)
  have hB1 : |∑ p ∈ F_D, ∑ q ∈ F_c, K (pts p) (pts q)| ≤
      C_K * C_disc * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by
    rw [hFD_split.1, Finset.sum_union hFD_split.2]
    have h1 : |∑ p ∈ F_Int, ∑ q ∈ F_c, K (pts p) (pts q)| ≤ (F_Int.card : ℝ) * ((C_K * B * E_δ) * (C_disc * L)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ F_Int, |∑ q ∈ F_c, K (pts p) (pts q)|
          ≤ ∑ p ∈ F_Int, ∑ q ∈ F_c, |K (pts p) (pts q)| := Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ F_Int, ((C_K * B * E_δ) * (C_disc * L)) := Finset.sum_le_sum fun p hp =>
            hsum_pt p (C_K * B * E_δ) (by positivity)
              (fun q hq => hK_int (pts p) (Finset.mem_filter.mp hp).2 (pts q) (Finset.mem_filter.mp hq).2)
              (hInt_sub (Finset.mem_filter.mp hp).2)
        _ = (F_Int.card : ℝ) * ((C_K * B * E_δ) * (C_disc * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : |∑ p ∈ F_Strip, ∑ q ∈ F_c, K (pts p) (pts q)| ≤ (F_Strip.card : ℝ) * ((C_K * B) * (C_disc * L)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ F_Strip, |∑ q ∈ F_c, K (pts p) (pts q)|
          ≤ ∑ p ∈ F_Strip, ∑ q ∈ F_c, |K (pts p) (pts q)| := Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ F_Strip, ((C_K * B) * (C_disc * L)) := Finset.sum_le_sum fun p hp =>
            hsum_pt p (C_K * B) (by positivity)
              (fun q hq => hK_strip (pts p) (Finset.mem_filter.mp hp).2 (pts q) (Finset.mem_filter.mp hq).2)
              (Finset.mem_filter.mp hp).2.1
        _ = (F_Strip.card : ℝ) * ((C_K * B) * (C_disc * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1' : (F_Int.card : ℝ) * ((C_K * B * E_δ) * (C_disc * L)) ≤
        C_K * C_disc * (2 * (d : ℝ) * C_slab) * B * (W ^ d * L * E_δ) := by
      have h2d : C_slab ≤ 2 * (d : ℝ) * C_slab := le_mul_of_one_le_left (by positivity) (by linarith only [hd1])
      calc _ ≤ (C_slab * W ^ d) * ((C_K * B * E_δ) * (C_disc * L)) := mul_le_mul_of_nonneg_right hInt_card (by positivity)
        _ ≤ (2 * (d : ℝ) * C_slab * W ^ d) * ((C_K * B * E_δ) * (C_disc * L)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2d (pow_nonneg hW_pos.le d)) (by positivity)
        _ = C_K * C_disc * (2 * (d : ℝ) * C_slab) * B * (W ^ d * L * E_δ) := by ring
    have h2' : (F_Strip.card : ℝ) * ((C_K * B) * (C_disc * L)) ≤
        C_K * C_disc * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L) :=
      (mul_le_mul_of_nonneg_right hStrip_card (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, h1', h2'])
  -- Bound Term 2 (`2 * ρ * ∑_{p ∈ F_D} ∫_{Q \ D} K`)
  have hB2 : |2 * ρ * (∑ p ∈ F_D, ∫ y in Q \ D, K (pts p) y ∂volume)| ≤
      C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by
    rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hρ), hFD_split.1, Finset.sum_union hFD_split.2]
    have h1 : |∑ p ∈ F_Int, ∫ y in Q \ D, K (pts p) y ∂volume| ≤ (F_Int.card : ℝ) * ((C_K * B * E_δ) * (C_int * L)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _p ∈ F_Int, ((C_K * B * E_δ) * (C_int * L)) := Finset.sum_le_sum fun p hp =>
            hint_pt (pts p) (C_K * B * E_δ) (by positivity) (hInt_sub (Finset.mem_filter.mp hp).2)
              (fun y hy => hK_int (pts p) (Finset.mem_filter.mp hp).2 y hy)
        _ = (F_Int.card : ℝ) * ((C_K * B * E_δ) * (C_int * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : |∑ p ∈ F_Strip, ∫ y in Q \ D, K (pts p) y ∂volume| ≤ (F_Strip.card : ℝ) * ((C_K * B) * (C_int * L)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _p ∈ F_Strip, ((C_K * B) * (C_int * L)) := Finset.sum_le_sum fun p hp =>
            hint_pt (pts p) (C_K * B) (by positivity) (Finset.mem_filter.mp hp).2.1
              (fun y hy => hK_strip (pts p) (Finset.mem_filter.mp hp).2 y hy)
        _ = (F_Strip.card : ℝ) * ((C_K * B) * (C_int * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2d : C_slab ≤ 2 * (d : ℝ) * C_slab := le_mul_of_one_le_left (by positivity) (by linarith only [hd1])
    have hsum_le : |∑ p ∈ F_Int, ∫ y in Q \ D, K (pts p) y ∂volume| + |∑ p ∈ F_Strip, ∫ y in Q \ D, K (pts p) y ∂volume| ≤
        C_K * C_int * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by
      have ha : (F_Int.card : ℝ) * ((C_K * B * E_δ) * (C_int * L)) ≤
          C_K * C_int * (2 * (d : ℝ) * C_slab) * B * (W ^ d * L * E_δ) := by
        calc _ ≤ (C_slab * W ^ d) * ((C_K * B * E_δ) * (C_int * L)) := mul_le_mul_of_nonneg_right hInt_card (by positivity)
          _ ≤ (2 * (d : ℝ) * C_slab * W ^ d) * ((C_K * B * E_δ) * (C_int * L)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2d (pow_nonneg hW_pos.le d)) (by positivity)
          _ = C_K * C_int * (2 * (d : ℝ) * C_slab) * B * (W ^ d * L * E_δ) := by ring
      have hb : (F_Strip.card : ℝ) * ((C_K * B) * (C_int * L)) ≤
          C_K * C_int * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L) :=
        (mul_le_mul_of_nonneg_right hStrip_card (by positivity)).trans_eq (by ring)
      linarith only [h1, h2, ha, hb]
    calc (2 * ρ) * |(∑ p ∈ F_Int, ∫ y in Q \ D, K (pts p) y ∂volume) + ∑ p ∈ F_Strip, ∫ y in Q \ D, K (pts p) y ∂volume|
        ≤ (2 * ρ) * (C_K * C_int * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans hsum_le) (by positivity)
      _ = C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by ring
  -- Bound Term 3 (`ρ^2 * ∫_D ∫_{Q \ D} K`)
  have hB3 : |ρ ^ 2 * ∫ x in D, ∫ y in Q \ D, K x y ∂volume ∂volume| ≤
      C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ)) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hρ)]
    have hdiff_int : IntegrableOn (fun x => ∫ y in Q \ D, K x y ∂volume) D volume := by
      refine ((hK_out.mono_set hDQ).sub hK_out_D).congr_fun (fun x hx => ?_) hDm
      have hEq : Q = D ∪ (Q \ D) := (Set.union_sdiff_cancel hDQ).symm
      have hint_sp : ∫ y in Q, K x y ∂volume = (∫ y in D, K x y ∂volume) + ∫ y in Q \ D, K x y ∂volume := by
        conv_lhs => rw [hEq]
        exact setIntegral_union disjoint_sdiff_self_right (hQm.diff hDm) ((hK_iy x (hDQ hx)).mono_set hDQ)
          ((hK_iy x (hDQ hx)).mono_set Set.sdiff_subset)
      simp only [Pi.sub_apply]
      change (∫ y in Q, K x y ∂volume) - (∫ y in D, K x y ∂volume) = ∫ y in Q \ D, K x y ∂volume
      linarith only [hint_sp]
    have hInt_fin : volume IntD ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono hInt_sub)
      rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_ne_top
    have hStrip_fin : volume Strip ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono Set.sdiff_subset)
      rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_ne_top
    have hsp : ∫ x in D, ∫ y in Q \ D, K x y ∂volume ∂volume =
        (∫ x in IntD, ∫ y in Q \ D, K x y ∂volume ∂volume) + ∫ x in Strip, ∫ y in Q \ D, K x y ∂volume ∂volume := by
      have h := setIntegral_union (μ := volume) (f := fun x => ∫ y in Q \ D, K x y ∂volume)
        disjoint_sdiff_self_right hStrip_m (hdiff_int.mono_set hInt_sub) (hdiff_int.mono_set Set.sdiff_subset)
      rwa [Set.union_sdiff_cancel hInt_sub] at h
    have h1 : |∫ x in IntD, ∫ y in Q \ D, K x y ∂volume ∂volume| ≤ (volume IntD).toReal * ((C_K * B * E_δ) * (C_int * L)) := by
      calc |∫ x in IntD, ∫ y in Q \ D, K x y ∂volume ∂volume|
          ≤ ∫ x in IntD, |∫ y in Q \ D, K x y ∂volume| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ _x in IntD, ((C_K * B * E_δ) * (C_int * L)) ∂volume :=
            setIntegral_mono_on (hdiff_int.mono_set hInt_sub).abs (integrableOn_const hInt_fin) hInt_m fun x hx =>
              hint_pt x (C_K * B * E_δ) (by positivity) (hInt_sub hx) (fun y hy => hK_int x hx y hy)
        _ = (volume IntD).toReal * ((C_K * B * E_δ) * (C_int * L)) := by rw [setIntegral_const, smul_eq_mul]; rfl
    have h2 : |∫ x in Strip, ∫ y in Q \ D, K x y ∂volume ∂volume| ≤ (volume Strip).toReal * ((C_K * B) * (C_int * L)) := by
      calc |∫ x in Strip, ∫ y in Q \ D, K x y ∂volume ∂volume|
          ≤ ∫ x in Strip, |∫ y in Q \ D, K x y ∂volume| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ _x in Strip, ((C_K * B) * (C_int * L)) ∂volume :=
            setIntegral_mono_on (hdiff_int.mono_set Set.sdiff_subset).abs (integrableOn_const hStrip_fin) hStrip_m fun x hx =>
              hint_pt x (C_K * B) (by positivity) hx.1 (fun y hy => hK_strip x hx y hy)
        _ = (volume Strip).toReal * ((C_K * B) * (C_int * L)) := by rw [setIntegral_const, smul_eq_mul]; rfl
    have ha : (volume IntD).toReal * ((C_K * B * E_δ) * (C_int * L)) ≤
        C_K * C_int * (2 * (d : ℝ)) * B * (W ^ d * L * E_δ) := by
      have h1_2d : (1 : ℝ) ≤ 2 * (d : ℝ) := by linarith only [hd1]
      calc _ ≤ W ^ d * ((C_K * B * E_δ) * (C_int * L)) := mul_le_mul_of_nonneg_right hInt_vol (by positivity)
        _ = 1 * (C_K * C_int * B * (W ^ d * L * E_δ)) := by ring
        _ ≤ (2 * (d : ℝ)) * (C_K * C_int * B * (W ^ d * L * E_δ)) := mul_le_mul_of_nonneg_right h1_2d (by positivity)
        _ = C_K * C_int * (2 * (d : ℝ)) * B * (W ^ d * L * E_δ) := by ring
    have hb : (volume Strip).toReal * ((C_K * B) * (C_int * L)) ≤
        C_K * C_int * (2 * (d : ℝ)) * B * (δ * W ^ (d - 1) * L) :=
      (mul_le_mul_of_nonneg_right hStrip_vol (by positivity)).trans_eq (by ring)
    rw [hsp]
    calc ρ ^ 2 * |(∫ x in IntD, ∫ y in Q \ D, K x y ∂volume ∂volume) + ∫ x in Strip, ∫ y in Q \ D, K x y ∂volume ∂volume|
        ≤ ρ ^ 2 * (C_K * C_int * (2 * (d : ℝ)) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith only [h1, h2, ha, hb])) (sq_nonneg ρ)
      _ = C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ)) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by ring
  -- Combine Terms 1, 2, 3
  have htri1 := abs_add_le
    ((∑ p ∈ F_D, ∑ q ∈ F_c, K (pts p) (pts q)) - 2 * ρ * (∑ p ∈ F_D, ∫ y in Q \ D, K (pts p) y ∂volume))
    (ρ ^ 2 * ∫ x in D, ∫ y in Q \ D, K x y ∂volume ∂volume)
  have htri2 := abs_sub
    (∑ p ∈ F_D, ∑ q ∈ F_c, K (pts p) (pts q))
    (2 * ρ * (∑ p ∈ F_D, ∫ y in Q \ D, K (pts p) y ∂volume))
  have hsum_nn : 0 ≤ B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by positivity
  have hmono1 : C_K * C_disc * (2 * (d : ℝ) * C_slab) ≤ C_K * C_disc * (2 * (d : ℝ) * (C_slab + 1)) := by
    have h1 : 2 * (d : ℝ) * C_slab ≤ 2 * (d : ℝ) * (C_slab + 1) := by linarith only [hd_pos]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmono2 : C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * C_slab) ≤ C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * (C_slab + 1)) := by
    have h1 : 2 * (d : ℝ) * C_slab ≤ 2 * (d : ℝ) * (C_slab + 1) := by linarith only [hd_pos]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmono3 : C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ)) ≤ C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ) * (C_slab + 1)) := by
    have h1 : 2 * (d : ℝ) ≤ 2 * (d : ℝ) * (C_slab + 1) := le_mul_of_one_le_right (by positivity) (by
      have : 0 ≤ C_slab := by positivity
      linarith only [this])
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hB1' := hB1.trans (by
    calc C_K * C_disc * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)
        = (C_K * C_disc * (2 * (d : ℝ) * C_slab)) * (B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) := by ring
      _ ≤ (C_K * C_disc * (2 * (d : ℝ) * (C_slab + 1))) * (B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) :=
          mul_le_mul_of_nonneg_right hmono1 hsum_nn)
  have hB2' := hB2.trans (by
    calc C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * C_slab) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)
        = (C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * C_slab)) * (B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) := by ring
      _ ≤ (C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * (C_slab + 1))) * (B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) :=
          mul_le_mul_of_nonneg_right hmono2 hsum_nn)
  have hB3' := hB3.trans (by
    calc C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ)) * B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)
        = (C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ))) * (B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) := by ring
      _ ≤ (C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ) * (C_slab + 1))) * (B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) :=
          mul_le_mul_of_nonneg_right hmono3 hsum_nn)
  change |(∑ p ∈ F_D, ∑ q ∈ F_c, K (pts p) (pts q)) -
      2 * ρ * (∑ p ∈ F_D, ∫ y in Q \ D, K (pts p) y ∂volume) +
      ρ ^ 2 * ∫ x in D, ∫ y in Q \ D, K x y ∂volume ∂volume| ≤ _
  calc _ ≤ (C_K * C_disc * (2 * (d : ℝ) * (C_slab + 1)) +
        C_K * (2 * ρ * C_int) * (2 * (d : ℝ) * (C_slab + 1)) +
        C_K * (ρ ^ 2 * C_int) * (2 * (d : ℝ) * (C_slab + 1))) *
        (B * (δ * W ^ (d - 1) * L + W ^ d * L * E_δ)) := by linarith only [htri1, htri2, hB1', hB2', hB3']
    _ = (C_K * (C_disc + 2 * ρ * C_int + ρ ^ 2 * C_int) * (2 * (d : ℝ) * (C_slab + 1))) * B *
        (δ * W ^ (d - 1) * L + W ^ d * L * E_δ) := by ring

/-- Grid diagonalization theorem: replacing `bivSignedOffDiag (gridUnion d W K_g) K_chart_short` by
the sum of diagonal box blocks `∑ k ∈ gridFinset d K_g, bivSignedOffDiag (gridBox d W k) K_chart_short`
incurs at most `C_grid * B * (2 K_g)^d * (δ W^(d-1) L + W^d L exp(-δ^2 / (16 L^2)))`. -/
theorem bivSignedOffDiag_grid_diag_approx (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_grid > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T W L δ B : ℝ} {K_g : ℕ},
        16 ≤ W → 1 ≤ L → 1 ≤ δ → 2 * δ ≤ W → W ≤ T →
        4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R_scale d N / 4 → T ≤ R_scale d N / 16 → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, ‖w u‖ ≤ B * T) →
          (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
          |bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
              (gridUnion d W K_g) (K_chart_short d hd U (R_scale d N) L w) -
            ∑ k ∈ gridFinset d K_g,
              bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
                (gridBox d W k) (K_chart_short d hd U (R_scale d N) L w)| ≤
            C_grid * B * (2 * (K_g : ℝ)) ^ d *
              (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hc_pos : 0 < c_sep d / 2 := div_pos (c_sep_pos hd) zero_lt_two
  have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  obtain ⟨C_K, hCK_pos, hCK⟩ := K_chart_short_abs_bound d hd
  obtain ⟨C_disc, hCdisc_pos, hdisc⟩ := sep_disc_sum_rpow_gauss_le d hd hc_pos (c_g := 16) (by norm_num)
  obtain ⟨C_int, hCint_pos, hint16⟩ := integrable_and_integral_rpow_neg_gauss d hd (c_g := 16) (by norm_num)
  let C_slab : ℝ := (2 / min ((c_sep d / 2) / (2 * (d : ℝ))) 1) ^ d
  let C_grid : ℝ := C_K * (C_disc + 2 * ρ_sph d * C_int + (ρ_sph d) ^ 2 * C_int) * (2 * (d : ℝ) * (C_slab + 1))
  refine ⟨C_grid, by positivity, fun {N} hN {x} hx U {T W L δ B} {K_g} hW16 hL1 hδ1 h2δW hWT hKgR hTR16 hB {w} hw hw0 hw1 => ?_⟩
  let R : ℝ := R_scale d N
  have hR1 : 1 ≤ R := R_scale_ge_one (by omega)
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hW_pos : 0 < W := by linarith only [hW16]
  have hL_pos : 0 < L := by linarith only [hL1]
  have hT_pos : 0 < T := by linarith only [hW16, hWT]
  let Q := gridUnion d W K_g
  let G := gridFinset d K_g
  let D : (Fin d → ℤ) → Set (Ed d) := gridBox d W
  let K := K_chart_short d hd U R L w
  let pts := chartPts d hd U N x
  let M := chartCard d hd U N x
  have hsep := chartPts_separation hd hN U hx
  have hQm : MeasurableSet Q := measurableSet_boxSet d _ _
  have hQ_sub : Q ⊆ Metric.closedBall (0 : Ed d) (R / 2) := fun u hu => by
    have hmem := (mem_gridUnion_iff d W K_g u).mp hu
    have hKgW_nn : 0 ≤ (K_g : ℝ) * W := mul_nonneg (Nat.cast_nonneg K_g) hW_pos.le
    have hsq : ‖u‖ ^ 2 ≤ (d : ℝ) * ((K_g : ℝ) * W) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, ((K_g : ℝ) * W) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨(hmem i).1, (hmem i).2.le⟩) 2
        _ = (d : ℝ) * ((K_g : ℝ) * W) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hsq2 : ‖u‖ ^ 2 ≤ ((d : ℝ) * ((K_g : ℝ) * W)) ^ 2 := by
      rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _))
    have hnorm : ‖u‖ ≤ (d : ℝ) * ((K_g : ℝ) * W) := by
      have h := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hd_pos.le hKgW_nn)] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : 0 ≤ (d : ℝ) * ((K_g : ℝ) * W) := mul_nonneg hd_pos.le hKgW_nn
    linarith only [hnorm, hKgR, h1, hR_pos]
  have hQ_fin : volume Q ≠ ⊤ := by
    unfold Q gridUnion
    rw [volume_boxSet_ennreal d _ (by positivity)]
    exact ENNReal.ofReal_ne_top
  have hDm : ∀ k ∈ G, MeasurableSet (D k) := fun k _ => measurableSet_boxSet d _ _
  have hD_sub : ∀ k ∈ G, D k ⊆ Q := fun k hk => by
    rw [show Q = ⋃ j ∈ G, D j from gridUnion_eq_biUnion d hW_pos K_g]; exact Set.subset_biUnion_of_mem hk
  have hD_fin : ∀ k ∈ G, volume (D k) ≠ ⊤ := fun k _ => by
    dsimp only [D, gridBox]; rw [volume_boxSet_ennreal d _ hW_pos.le]; exact ENNReal.ofReal_ne_top
  obtain ⟨hK_iy, _, hK_out⟩ := K_chart_short_integrable hd U hR1 hT_pos hTR16 hL_pos hB hw hw0 hw1 hQm hQ_sub hQ_fin
  have hK_out_D : ∀ k ∈ G, IntegrableOn (fun x => ∫ y in D k, K x y ∂volume) (D k) volume := fun k hk =>
    (K_chart_short_integrable hd U hR1 hT_pos hTR16 hL_pos hB hw hw0 hw1 (hDm k hk) ((hD_sub k hk).trans hQ_sub) (hD_fin k hk)).2.2
  have hpart := bivSignedOffDiag_partition_diff pts (ρ_sph d) G D Q (gridUnion_eq_biUnion d hW_pos K_g) hDm
    (fun k1 _ k2 _ hne => gridBox_pairwiseDisjoint d hW_pos hne) K
    (K_chart_short_symm d hd U R L w) hK_iy hK_out hK_out_D
  rw [hpart]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk_bd : ∀ k ∈ G,
      |(∑ p ∈ Finset.univ.filter (fun p => pts p ∈ D k),
          ∑ q ∈ Finset.univ.filter (fun q => pts q ∈ Q \ D k), K (pts p) (pts q)) -
        2 * ρ_sph d * (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ D k), ∫ y in Q \ D k, K (pts p) y ∂volume) +
        (ρ_sph d) ^ 2 * ∫ x in D k, ∫ y in Q \ D k, K x y ∂volume ∂volume| ≤
      C_grid * B * (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2))) := fun k hk =>
    bivSignedOffDiag_box_exterior_bound hd hc_pos hρ_pos hCK_pos hCdisc_pos hCint_pos hsep
      (fun p {L'} hL' => hdisc M pts hsep p hL') (fun {L'} hL' => hint16 hL')
      (latCorner d W k) hL1 hδ1 h2δW hB hQm (hD_sub k hk) hK_iy hK_out (hK_out_D k hk)
      (fun u hu v hv huv => hCK U hR1 hT_pos hTR16 hL_pos hB hw hw0 hw1
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hQ_sub hu)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hQ_sub hv) huv)
  calc _ ≤ ∑ _k ∈ G, (C_grid * B * (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2)))) :=
        Finset.sum_le_sum hk_bd
    _ = (G.card : ℝ) * (C_grid * B * (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_grid * B * (2 * (K_g : ℝ)) ^ d * (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2))) := by
        dsimp only [G]; rw [gridFinset_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgDiag
