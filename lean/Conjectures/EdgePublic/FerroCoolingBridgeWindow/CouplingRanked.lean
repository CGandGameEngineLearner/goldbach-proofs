import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingIdeal

/-
PD(2) stick-breaking initial state verification (`PD2_initial_states`),
countable dense rational state approximation (`toState`, `state_dense_toState`),
capped l1 metric and measurable McShane extension (`d1_cap`, `mcShaneExt`),
and invocation of `Conjectures.EdgePublic.FerroCoolingRankedLaw` with `q = 2`
to prove `ideal_initial_limit`.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical ENNReal

lemma stick_sum_range (u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, u k * ∏ j ∈ Finset.range k, (1 - u j)) =
      1 - ∏ j ∈ Finset.range n, (1 - u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

lemma PD2_initial_states {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (_hU : Measurable U)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1 - (1 - t i) ^ 2))
    (hP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    ∀ᵐ θ ∂ν, RefreshPath.State (P θ) := by
  let A (m : ℕ) : Set Θ := {θ | ∀ j : ℕ, m ≤ j → U θ j ≤ 1 / 2}
  have hAm_zero (m : ℕ) : ν (A m) = 0 := by
    have hle_k (k : ℕ) : (ν (A m)).toReal ≤ (3 / 4 : ℝ) ^ k := by
      let t : Fin (m + k) → ℝ := fun i => if i.val < m then 1 else 1 / 2
      have ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        dsimp only [t]; split_ifs <;> constructor <;> norm_num
      have hsub : A m ⊆ {θ | ∀ i : Fin (m + k), U θ i.val ≤ t i} := by
        intro θ hθ i
        dsimp only [t]
        split_ifs with hi
        · exact (hU01 θ i.val).2.le
        · exact hθ i.val (Nat.le_of_not_lt hi)
      have hmono := ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
      rw [hUlaw (m + k) t ht] at hmono
      have hprod : (∏ i : Fin (m + k), (1 - (1 - t i) ^ 2)) = (3 / 4 : ℝ) ^ k := by
        rw [Fin.prod_univ_add (f := fun i : Fin (m + k) => 1 - (1 - t i) ^ 2)]
        have h1 : (∏ i : Fin m, (1 - (1 - t (Fin.castAdd k i)) ^ 2)) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          have : (Fin.castAdd k i).val < m := i.isLt
          simp [t]
        have h2 : (∏ j : Fin k, (1 - (1 - t (Fin.natAdd m j)) ^ 2)) = (3 / 4 : ℝ) ^ k := by
          trans (∏ _j : Fin k, (3 / 4 : ℝ))
          · refine Finset.prod_congr rfl fun j _ => ?_
            have : ¬ (Fin.natAdd m j).val < m := by simp
            simp [t]; norm_num
          · simp [div_pow]
        rw [h1, h2, one_mul]
      rwa [hprod] at hmono
    have htend : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : (ν (A m)).toReal ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hle_k)
    have heq0 : (ν (A m)).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right (measure_ne_top ν _)
  have hunion_zero : ν (⋃ m : ℕ, A m) = 0 := measure_iUnion_null hAm_zero
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ => ?_) hunion_zero
  by_contra hnot
  simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hnot
  apply hθ
  obtain ⟨hanti, e, he⟩ := hP θ
  refine ⟨hanti, fun i => ?_, ?_⟩
  · rw [he i]
    exact mul_nonneg (hU01 θ (e i)).1.le
      (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hU01 θ j).2.le)
  · have hstick : HasSum (fun k => U θ k * ∏ j ∈ Finset.range k, (1 - U θ j)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (hU01 θ k).1.le
        (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hU01 θ j).2.le))]
      simp_rw [stick_sum_range]
      suffices hprod : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, (1 - U θ j)) atTop (nhds 0) by
        simpa using tendsto_const_nhds.sub hprod
      have hanti_p : Antitone (fun n : ℕ => ∏ j ∈ Finset.range n, (1 - U θ j)) := by
        refine antitone_nat_of_succ_le fun n => ?_
        rw [Finset.prod_range_succ]
        exact mul_le_of_le_one_right
          (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hU01 θ j).2.le)
          (by linarith [(hU01 θ n).1])
      have hstep : ∀ r : ℕ, ∃ N : ℕ, ∏ j ∈ Finset.range N, (1 - U θ j) ≤ (1 / 2 : ℝ) ^ r := by
        intro r
        induction r with
        | zero => exact ⟨0, by simp⟩
        | succ r ih =>
          obtain ⟨N, hN⟩ := ih
          obtain ⟨j, hjge, hjgt⟩ := hnot N
          refine ⟨j + 1, ?_⟩
          have h1 : (∏ i ∈ Finset.range (j + 1), (1 - U θ i)) =
              (∏ i ∈ Finset.range j, (1 - U θ i)) * (1 - U θ j) := Finset.prod_range_succ _ j
          rw [h1, pow_succ]
          exact mul_le_mul ((hanti_p hjge).trans hN) (by linarith)
            (sub_nonneg.mpr (hU01 θ j).2.le) (by positivity)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hp0 : Tendsto (fun r : ℕ => (1 / 2 : ℝ) ^ r) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp hp0) ε hε
      have hre : (1 / 2 : ℝ) ^ r < ε := by
        have := hr r le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      obtain ⟨N, hN⟩ := hstep r
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hU01 θ j).2.le)]
      exact ((hanti_p hn).trans hN).trans_lt hre
    have heq_f : P θ = (fun k => U θ k * ∏ j ∈ Finset.range k, (1 - U θ j)) ∘ e := funext he
    rw [heq_f]
    exact (Equiv.hasSum_iff e).mpr hstick

def toState (xs : List ℕ) : Y :=
  let s : ℝ := (xs.sum : ℝ)
  RefreshPath.rank (fun i => ((xs[i]?.getD 0 : ℕ) : ℝ) / s)

lemma toState_state {xs : List ℕ} (hxs : 0 < xs.sum) : RefreshPath.State (toState xs) := by
  have hs : (0 : ℝ) < (xs.sum : ℝ) := by exact_mod_cast hxs
  have hnn : ∀ i : ℕ, 0 ≤ ((xs[i]?.getD 0 : ℕ) : ℝ) / (xs.sum : ℝ) := fun _ => by positivity
  have hsum : HasSum (fun i : ℕ => ((xs[i]?.getD 0 : ℕ) : ℝ) / (xs.sum : ℝ)) 1 := by
    have hfin : (∑ i ∈ Finset.range xs.length, ((xs[i]?.getD 0 : ℕ) : ℝ) / (xs.sum : ℝ)) = 1 := by
      rw [← Finset.sum_div]
      have hnum : (∑ i ∈ Finset.range xs.length, ((xs[i]?.getD 0 : ℕ) : ℝ)) = (xs.sum : ℝ) := by
        rw [← Nat.cast_sum]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        trans (List.ofFn (fun i : Fin xs.length => xs[i.val]?.getD 0)).sum
        · exact (Fin.sum_ofFn _).symm
        · congr 1
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            rw [List.getElem_ofFn, List.getElem?_eq_getElem hi2]
            rfl
      rw [hnum, div_self hs.ne']
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      have hge : xs.length ≤ i := Nat.le_of_not_lt (by simpa using hi)
      simp [List.getElem?_eq_none hge]
  exact RefreshPath.rank_state hnn hsum

private lemma rank_eq_self_of_state {x : Y} (hx : RefreshPath.State x) : RefreshPath.rank x = x := by
  funext n
  by_contra hne
  have hrx := RefreshPath.rank_state hx.2.1 hx.2.2
  have hlt_iff : ∀ t : ℝ, 0 < t → (t < RefreshPath.rank x n ↔ t < x n) := by
    intro t ht
    rw [TothMixing.lt_rank_iff_lt_ncard hx.2.1 hx.2.2.summable ht n]
    have hfin : {k : ℕ | t < x k}.Finite := by
      have h0 : Tendsto x atTop (nhds 0) := hx.2.2.summable.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) t ht
      refine (Finset.range N).finite_toSet.subset fun k hk => ?_
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hle := hN k (Nat.le_of_not_lt hge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx.2.1 k)] at hle
      exact not_lt_of_ge hle.le hk
    constructor
    · intro hcard
      by_contra hle
      have hsub : {k : ℕ | t < x k} ⊆ ((Finset.range n : Finset ℕ) : Set ℕ) := fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_range]
        have htk : t < x k := hk
        by_contra hge
        have := hx.1 (Nat.le_of_not_lt hge)
        linarith
      have hc := Set.ncard_le_ncard hsub (Finset.range n).finite_toSet
      rw [Set.ncard_coe_finset, Finset.card_range] at hc
      omega
    · intro htx
      have hsub : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) ⊆ {k : ℕ | t < x k} := fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hk
        exact lt_of_lt_of_le htx (hx.1 hk)
      have hc := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, Finset.card_range] at hc
      omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : 0 < (RefreshPath.rank x n + x n) / 2 := by linarith [hrx.2.1 n, hx.2.1 n]
    have := (hlt_iff _ hm).mpr (by linarith)
    linarith
  · have hm : 0 < (RefreshPath.rank x n + x n) / 2 := by linarith [hrx.2.1 n, hx.2.1 n]
    have := (hlt_iff _ hm).mp (by linarith)
    linarith

lemma state_dense_toState {x : Y} (hx : RefreshPath.State x) {ε : ℝ} (hε : 0 < ε) :
    ∃ xs : List ℕ, 0 < xs.sum ∧ TothMixing.d1 x (toState xs) < ε := by
  have htend := hx.2.2.tendsto_sum_nat
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) (ε / 4) (by linarith)
  set N := max N0 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have htail : 1 - ∑ i ∈ Finset.range N, x i < ε / 4 := by
    have h := hN0 N (le_max_left _ _)
    rw [Real.dist_eq, abs_sub_comm] at h
    have hle : ∑ i ∈ Finset.range N, x i ≤ 1 :=
      sum_le_hasSum (Finset.range N) (fun i _ => hx.2.1 i) hx.2.2
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * (N : ℝ) / ε + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < 8 * (N : ℝ) / ε + 1 := by positivity
    linarith
  let a : Fin N → ℕ := fun i => Nat.floor ((M : ℝ) * x i.val) + 1
  let xs : List ℕ := List.ofFn a
  have hxs_sum_pos : 0 < xs.sum := by
    have h0 : 0 < a ⟨0, hN_pos⟩ := Nat.succ_pos _
    have hmem : a ⟨0, hN_pos⟩ ∈ xs := List.mem_ofFn.mpr ⟨⟨0, hN_pos⟩, rfl⟩
    exact lt_of_lt_of_le h0 (List.le_sum_of_mem hmem)
  refine ⟨xs, hxs_sum_pos, ?_⟩
  let S : ℝ := (xs.sum : ℝ)
  have hS_eq : S = ∑ i ∈ Finset.range N, ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) := by
    dsimp only [S, xs]
    rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i => Nat.floor ((M : ℝ) * x i) + 1) N,
      Nat.cast_sum]
  let y : Y := fun i => ((xs[i]?.getD 0 : ℕ) : ℝ) / S
  have hy_nn : ∀ i, 0 ≤ y i := fun _ => by dsimp only [y, S]; positivity
  have hy_sum : HasSum y 1 := by
    have hfin : (∑ i ∈ Finset.range xs.length, y i) = 1 := by
      rw [← Finset.sum_div]
      have hnum : (∑ i ∈ Finset.range xs.length, ((xs[i]?.getD 0 : ℕ) : ℝ)) = S := by
        dsimp only [S]; rw [← Nat.cast_sum]; congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        trans (List.ofFn (fun i : Fin xs.length => xs[i.val]?.getD 0)).sum
        · exact (Fin.sum_ofFn _).symm
        · congr 1; apply List.ext_getElem
          · simp
          · intro i hi1 hi2; rw [List.getElem_ofFn, List.getElem?_eq_getElem hi2]; rfl
      have hSpos : 0 < S := by dsimp only [S]; exact_mod_cast hxs_sum_pos
      rw [hnum, div_self hSpos.ne']
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      have hge : xs.length ≤ i := Nat.le_of_not_lt (by simpa using hi)
      simp [y, List.getElem?_eq_none hge]
  have hrank_x : RefreshPath.rank x = x := rank_eq_self_of_state hx
  have hcontr : TothMixing.d1 x (toState xs) ≤ TothMixing.d1 x y := by
    have h1 := TothMixing.rank_l1_contr hx.2.1 hy_nn hx.2.2.summable hy_sum.summable
    rw [hrank_x] at h1
    exact h1
  refine hcontr.trans_lt ?_
  have hS_lo : (M : ℝ) * (∑ i ∈ Finset.range N, x i) ≤ S := by
    rw [hS_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := Nat.lt_floor_add_one ((M : ℝ) * x i)
    push_cast; linarith
  have hS_hi : S ≤ (M : ℝ) * (∑ i ∈ Finset.range N, x i) + (N : ℝ) := by
    rw [hS_eq, Finset.mul_sum]
    have hNcast : (N : ℝ) = ∑ _i ∈ Finset.range N, (1 : ℝ) := by simp
    rw [hNcast, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := Nat.floor_le (mul_nonneg hM_pos.le (hx.2.1 i))
    push_cast; linarith
  have hsumN_le1 : ∑ i ∈ Finset.range N, x i ≤ 1 :=
    sum_le_hasSum (Finset.range N) (fun i _ => hx.2.1 i) hx.2.2
  have hS_pos : 0 < S := by dsimp only [S]; exact_mod_cast hxs_sum_pos
  have hd_sum : TothMixing.d1 x y =
      (∑ i ∈ Finset.range N, |x i - y i|) + ∑' k : ℕ, |x (k + N) - y (k + N)| :=
    ((hx.2.2.summable.sub hy_sum.summable).abs.sum_add_tsum_nat_add N).symm
  rw [hd_sum]
  have hpart2 : (∑' k : ℕ, |x (k + N) - y (k + N)|) < ε / 4 := by
    have hzero : ∀ k : ℕ, y (k + N) = 0 := fun k => by
      have hge : xs.length ≤ k + N := by simp [xs]
      simp [y, List.getElem?_eq_none hge]
    simp_rw [hzero, sub_zero, abs_of_nonneg (hx.2.1 _)]
    have hs_tail := hx.2.2.summable.sum_add_tsum_nat_add N
    rw [hx.2.2.tsum_eq] at hs_tail
    linarith
  have hpart1 : (∑ i ∈ Finset.range N, |x i - y i|) ≤
      (2 * (N : ℝ)) / (M : ℝ) + (1 - ∑ i ∈ Finset.range N, x i) := by
    have htri (i : ℕ) (_hi : i ∈ Finset.range N) :
        |x i - y i| ≤ 1 / (M : ℝ) + |((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ) - y i| := by
      have h1 : |x i - ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
        have hlo := Nat.floor_le (mul_nonneg hM_pos.le (hx.2.1 i))
        have hhi := Nat.lt_floor_add_one ((M : ℝ) * x i)
        have hfl_div : (Nat.floor ((M : ℝ) * x i) : ℝ) / (M : ℝ) ≤ x i :=
          (div_le_iff₀ hM_pos).mpr (by linarith)
        have hhi_div : x i ≤ ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hM_pos]; push_cast; linarith
        rw [abs_le]
        constructor
        · push_cast; rw [add_div]; linarith
        · linarith [div_nonneg zero_le_one hM_pos.le]
      calc |x i - y i|
          = |(x i - ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ)) +
              (((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ) - y i)| := by ring_nf
        _ ≤ |x i - ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ)| +
              |((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ) - y i| := abs_add_le _ _
        _ ≤ 1 / (M : ℝ) + |((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ) - y i| := by
            exact add_le_add h1 le_rfl
    have hsum_step : (∑ i ∈ Finset.range N, |x i - y i|) ≤
        (N : ℝ) / (M : ℝ) + |S - (M : ℝ)| / (M : ℝ) := by
      refine (Finset.sum_le_sum htri).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      refine add_le_add le_rfl ?_
      have hterm_eq : ∀ i ∈ Finset.range N,
          |((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ) - y i| =
          ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) * (|S - (M : ℝ)| / (S * (M : ℝ))) := by
        intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        have hyi : y i = ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / S := by
          dsimp only [y, xs]
          rw [List.getElem?_eq_getElem (by simp [hiN]), Option.getD_some, List.getElem_ofFn]
        rw [hyi]
        have hrew : ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / (M : ℝ) -
            ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) / S =
            ((Nat.floor ((M : ℝ) * x i) + 1 : ℕ) : ℝ) * ((S - (M : ℝ)) / (S * (M : ℝ))) := by
          field_simp [hM_pos.ne', hS_pos.ne']
        rw [hrew, abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos (mul_pos hS_pos hM_pos)]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← hS_eq]
      have : S * (|S - (M : ℝ)| / (S * (M : ℝ))) = |S - (M : ℝ)| / (M : ℝ) := by
        field_simp [hS_pos.ne', hM_pos.ne']
      exact this.le
    have hSM_div : |S - (M : ℝ)| / (M : ℝ) ≤ (1 - ∑ i ∈ Finset.range N, x i) + (N : ℝ) / (M : ℝ) := by
      rw [div_le_iff₀ hM_pos]
      have h1 : |S - (M : ℝ)| ≤ (M : ℝ) * (1 - ∑ i ∈ Finset.range N, x i) + (N : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith
      calc |S - (M : ℝ)| ≤ (M : ℝ) * (1 - ∑ i ∈ Finset.range N, x i) + (N : ℝ) := h1
        _ = ((1 - ∑ i ∈ Finset.range N, x i) + (N : ℝ) / (M : ℝ)) * (M : ℝ) := by
            field_simp [hM_pos.ne']
    have h2N : (N : ℝ) / (M : ℝ) + (N : ℝ) / (M : ℝ) = 2 * (N : ℝ) / (M : ℝ) := by ring
    linarith
  have hNM : 2 * (N : ℝ) / (M : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hM_pos]
    have h8 : 8 * (N : ℝ) / ε < (M : ℝ) := by linarith
    have : 8 * (N : ℝ) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h8
    linarith
  linarith

def d1_cap (x y : Y) : ℝ :=
  (min (ENNReal.ofReal 2) (∑' i : ℕ, ENNReal.ofReal |x i - y i|)).toReal

lemma d1_cap_meas (y : Y) : Measurable (fun x : Y => d1_cap x y) := by
  unfold d1_cap
  refine ENNReal.measurable_toReal.comp (measurable_const.min ?_)
  have heq : (fun x : Y => ∑' i : ℕ, ENNReal.ofReal |x i - y i|) =
      fun x => ⨆ n : ℕ, ∑ i ∈ Finset.range n, ENNReal.ofReal |x i - y i| := by
    funext x; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun n => Finset.measurable_fun_sum _ fun i _ =>
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).sub measurable_const).abs)

lemma d1_cap_nonneg (x y : Y) : 0 ≤ d1_cap x y := ENNReal.toReal_nonneg

lemma d1_cap_le_two (x y : Y) : d1_cap x y ≤ 2 := by
  unfold d1_cap
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (min_le_left (ENNReal.ofReal 2) (∑' i : ℕ, ENNReal.ofReal |x i - y i|))
  simpa using h

lemma d1_cap_eq_d1 {x y : Y} (hx : RefreshPath.State x) (hy : RefreshPath.State y) :
    d1_cap x y = TothMixing.d1 x y := by
  unfold d1_cap TothMixing.d1
  have hs := (hx.2.2.summable.sub hy.2.2.summable).abs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hs]
  have hle2 : (∑' i : ℕ, |x i - y i|) ≤ 2 := by
    have hmaj : Summable (fun i => x i + y i) := hx.2.2.summable.add hy.2.2.summable
    have h1 := hs.tsum_le_tsum (fun i => by
      calc |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
        _ = x i + y i := by rw [abs_of_nonneg (hx.2.1 i), abs_of_nonneg (hy.2.1 i)]) hmaj
    rw [hx.2.2.summable.tsum_add hy.2.2.summable, hx.2.2.tsum_eq, hy.2.2.tsum_eq] at h1
    linarith
  rw [min_eq_right (ENNReal.ofReal_le_ofReal hle2), ENNReal.toReal_ofReal (tsum_nonneg fun _ => abs_nonneg _)]

lemma d1_cap_triangle {x y : Y} (hxy : Summable (fun i => |x i - y i|)) (z : Y) :
    d1_cap x z ≤ d1_cap y z + ∑' i : ℕ, |x i - y i| := by
  unfold d1_cap
  set A : ℝ≥0∞ := ENNReal.ofReal (∑' i : ℕ, |x i - y i|)
  set B : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal |y i - z i|
  have hsum : (∑' i : ℕ, ENNReal.ofReal |x i - z i|) ≤ A + B := by
    rw [show A = ∑' i : ℕ, ENNReal.ofReal |x i - y i| from
      ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hxy,
      ← (CompleteLattice.summable.tsum_add CompleteLattice.summable)]
    refine tsum_le_tsum fun i => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le (x i) (y i) (z i))
  have hmin : min (ENNReal.ofReal 2) (∑' i : ℕ, ENNReal.ofReal |x i - z i|) ≤
      min (ENNReal.ofReal 2) B + A := by
    rcases le_total B (ENNReal.ofReal 2) with hB | hB
    · rw [min_eq_right hB]
      exact (min_le_right _ _).trans (hsum.trans_eq (add_comm _ _))
    · rw [min_eq_left hB]
      exact (min_le_left _ _).trans le_self_add
  have hne : min (ENNReal.ofReal 2) B + A ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _),
      ENNReal.ofReal_ne_top⟩
  have htr := ENNReal.toReal_mono hne hmin
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tsum_nonneg fun _ => abs_nonneg _)] at htr
  exact htr

def mcShaneExt (g : Y → ℝ) (x : Y) : ℝ :=
  min 1 ((⨅ q : {xs : List ℕ // 0 < xs.sum},
    ENNReal.ofReal (g (toState q.1) + 1 + d1_cap x (toState q.1))).toReal - 1)

lemma mcShaneExt_meas (g : Y → ℝ) : Measurable (mcShaneExt g) := by
  unfold mcShaneExt
  refine measurable_const.min ((ENNReal.measurable_toReal.comp ?_).sub measurable_const)
  exact Measurable.iInf fun q =>
    ENNReal.measurable_ofReal.comp ((measurable_const.add (d1_cap_meas (toState q.1))))

lemma mcShaneExt_bound (g : Y → ℝ) (x : Y) : |mcShaneExt g x| ≤ 1 := by
  unfold mcShaneExt
  rw [abs_le]
  constructor
  · exact le_min (by norm_num) (by linarith [ENNReal.toReal_nonneg (a := ⨅ q : {xs : List ℕ // 0 < xs.sum},
      ENNReal.ofReal (g (toState q.1) + 1 + d1_cap x (toState q.1)))])
  · exact min_le_left _ _

lemma mcShaneExt_lip {g : Y → ℝ} (hg_bd : ∀ z, RefreshPath.State z → |g z| ≤ 1)
    {x y : Y} (hxy : Summable (fun i => |x i - y i|)) :
    |mcShaneExt g x - mcShaneExt g y| ≤ ∑' i : ℕ, |x i - y i| := by
  have h1 : ∀ a b : Y, Summable (fun i => |a i - b i|) →
      mcShaneExt g a - mcShaneExt g b ≤ ∑' i : ℕ, |a i - b i| := by
    intro a b hab
    set Ia := ⨅ q : {xs : List ℕ // 0 < xs.sum},
      ENNReal.ofReal (g (toState q.1) + 1 + d1_cap a (toState q.1))
    set Ib := ⨅ q : {xs : List ℕ // 0 < xs.sum},
      ENNReal.ofReal (g (toState q.1) + 1 + d1_cap b (toState q.1))
    have hIb_ne : Ib ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iInf_le (fun q : {xs : List ℕ // 0 < xs.sum} =>
        ENNReal.ofReal (g (toState q.1) + 1 + d1_cap b (toState q.1))) ⟨[1], by simp⟩)
    have hIa_le : Ia ≤ Ib + ENNReal.ofReal (∑' i : ℕ, |a i - b i|) := by
      rw [ENNReal.iInf_add]
      refine le_iInf fun q => ?_
      refine (iInf_le (fun q : {xs : List ℕ // 0 < xs.sum} =>
        ENNReal.ofReal (g (toState q.1) + 1 + d1_cap a (toState q.1))) q).trans ?_
      have hnn : 0 ≤ g (toState q.1) + 1 + d1_cap b (toState q.1) := by
        have hgb := (abs_le.mp (hg_bd _ (toState_state q.2))).1
        have hdc := d1_cap_nonneg b (toState q.1)
        linarith
      rw [← ENNReal.ofReal_add hnn (tsum_nonneg fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [d1_cap_triangle hab (toState q.1)])
    have hto : Ia.toReal ≤ Ib.toReal + ∑' i : ℕ, |a i - b i| := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hIb_ne, ENNReal.ofReal_ne_top⟩) hIa_le
      rwa [ENNReal.toReal_add hIb_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ => abs_nonneg _)] at h
    unfold mcShaneExt
    change min 1 (Ia.toReal - 1) - min 1 (Ib.toReal - 1) ≤ ∑' i : ℕ, |a i - b i|
    have hsum_nn : 0 ≤ ∑' i : ℕ, |a i - b i| := tsum_nonneg fun _ => abs_nonneg _
    rcases le_total 1 (Ib.toReal - 1) with hb1 | hb1
    · rw [min_eq_left hb1]; linarith [min_le_left 1 (Ia.toReal - 1)]
    · rw [min_eq_right hb1]; linarith [min_le_right 1 (Ia.toReal - 1)]
  rw [abs_le]
  have hsymm : Summable (fun i => |y i - x i|) := hxy.congr fun i => abs_sub_comm _ _
  have hsymm_eq : (∑' i : ℕ, |y i - x i|) = ∑' i : ℕ, |x i - y i| :=
    tsum_congr fun i => abs_sub_comm _ _
  constructor
  · have := h1 y x hsymm; linarith
  · exact h1 x y hxy

lemma mcShaneExt_eq_on_state {g : Y → ℝ}
    (hg_bd : ∀ z, RefreshPath.State z → |g z| ≤ 1)
    (hg_lip : ∀ z w, RefreshPath.State z → RefreshPath.State w → |g z - g w| ≤ TothMixing.d1 z w)
    {x : Y} (hx : RefreshPath.State x) :
    mcShaneExt g x = g x := by
  set I := ⨅ q : {xs : List ℕ // 0 < xs.sum},
    ENNReal.ofReal (g (toState q.1) + 1 + d1_cap x (toState q.1))
  have hI_ne : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le (fun q : {xs : List ℕ // 0 < xs.sum} =>
      ENNReal.ofReal (g (toState q.1) + 1 + d1_cap x (toState q.1))) ⟨[1], by simp⟩)
  have hgx_ge : g x ≤ mcShaneExt g x := by
    have hge : ENNReal.ofReal (g x + 1) ≤ I := by
      refine le_iInf fun q => ENNReal.ofReal_le_ofReal ?_
      rw [d1_cap_eq_d1 hx (toState_state q.2)]
      have h := (abs_le.mp (hg_lip x (toState q.1) hx (toState_state q.2))).2
      linarith
    have hto := ENNReal.toReal_mono hI_ne hge
    rw [ENNReal.toReal_ofReal (by linarith [(abs_le.mp (hg_bd x hx)).1])] at hto
    unfold mcShaneExt
    change g x ≤ min 1 (I.toReal - 1)
    exact le_min (abs_le.mp (hg_bd x hx)).2 (by linarith)
  have hgx_le : mcShaneExt g x ≤ g x := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨xs, hxs, hdist⟩ := state_dense_toState hx (ε := ε / 2) (by linarith)
    have hle : I ≤ ENNReal.ofReal (g (toState xs) + 1 + d1_cap x (toState xs)) :=
      iInf_le (fun q : {xs : List ℕ // 0 < xs.sum} =>
        ENNReal.ofReal (g (toState q.1) + 1 + d1_cap x (toState q.1))) ⟨xs, hxs⟩
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    have hnn : 0 ≤ g (toState xs) + 1 + d1_cap x (toState xs) := by
      linarith [(abs_le.mp (hg_bd _ (toState_state hxs))).1, d1_cap_nonneg x (toState xs)]
    rw [ENNReal.toReal_ofReal hnn, d1_cap_eq_d1 hx (toState_state hxs)] at hto
    have hlip := (abs_le.mp (hg_lip (toState xs) x (toState_state hxs) hx)).2
    have hsymm : TothMixing.d1 (toState xs) x = TothMixing.d1 x (toState xs) :=
      tsum_congr fun i => abs_sub_comm _ _
    unfold mcShaneExt
    change min 1 (I.toReal - 1) ≤ g x + ε
    have hmin : min 1 (I.toReal - 1) ≤ I.toReal - 1 := min_le_right _ _
    linarith
  exact le_antisymm hgx_le hgx_ge

theorem ideal_initial_limit (β : ℕ → ℝ) (hβ : ∀ l, 0 < β l) (hAr : Ar β)
    (α T : ℝ) (hT : 0 < T) (F : (ℝ → Y) → ℝ) (hF : JL T F)
    {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (U P : Θ → ℕ → ℝ) (hU : Measurable U) (hP_meas : Measurable P)
    (hU01 : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hUlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1 - (1 - t i) ^ 2))
    (hP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (hranks_state : ∀ l (σ : Equiv.Perm (X l)), RefreshPath.State (ranks l σ)) :
    Tendsto (fun l => av0 l (β l) (fun σ => ideal α T F (ranks l σ)))
      atTop (nhds (∫ θ, ideal α T F (P θ) ∂ν)) := by
  let L : ℝ := 3 * aRate α * T + 1
  have hL : 1 ≤ L := by have := aRate_pos α; dsimp only [L]; nlinarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let g (x : Y) : ℝ := ideal α T F x / L
  have hg_bd : ∀ z, RefreshPath.State z → |g z| ≤ 1 := fun z hz => by
    dsimp only [g]
    rw [abs_div, abs_of_pos hL_pos, div_le_one hL_pos]
    exact (ideal_bound α hT hF hz).trans hL
  have hg_lip : ∀ z w, RefreshPath.State z → RefreshPath.State w → |g z - g w| ≤ TothMixing.d1 z w := by
    intro z w hz hw
    dsimp only [g]
    rw [← sub_div, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
    have := ideal_lip_d1 α hT hF hz hw
    linarith
  let G : Y → ℝ := mcShaneExt g
  have hlim := Conjectures.EdgePublic.FerroCoolingRankedLaw β hβ hAr 2 (by omega)
    Θ ν U P hU hP_meas hU01 hUlaw hP G (mcShaneExt_meas g) (mcShaneExt_bound g)
    (fun x y hxy => mcShaneExt_lip hg_bd hxy)
  have hlimL := hlim.const_mul L
  have hLHS : (fun l => L * (bg l (β l) (fun σ => (∏ x : X l, ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / len σ x)) *
        G (ranks l σ)) / bg l (β l) (fun σ => ∏ x : X l, ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / len σ x)))) =
      fun l => av0 l (β l) (fun σ => ideal α T F (ranks l σ)) := by
    funext l
    have hwt : (fun σ : Equiv.Perm (X l) => ∏ x : X l, ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / len σ x)) = wt0 := by
      funext σ; unfold wt0; simp
    have hG_eq : ∀ σ : Equiv.Perm (X l), L * G (ranks l σ) = ideal α T F (ranks l σ) := fun σ => by
      dsimp only [G]
      rw [mcShaneExt_eq_on_state hg_bd hg_lip (hranks_state l σ)]
      dsimp only [g]
      exact mul_div_cancel₀ _ hL_pos.ne'
    have hbg_mul : ∀ c (f : Equiv.Perm (X l) → ℝ), c * bg l (β l) f = bg l (β l) (fun σ => c * f σ) := by
      intro c f
      unfold bg tot
      rw [← mul_assoc, mul_comm c, mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun n => ?_
      rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
    dsimp only [av0]
    rw [mul_div_assoc', hbg_mul]
    have hnum : bg l (β l) (fun σ => L * ((∏ x : X l, ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / len σ x)) * G (ranks l σ))) =
        bg l (β l) (fun σ => wt0 σ * ideal α T F (ranks l σ)) := by
      refine congrArg (bg l (β l)) (funext fun σ => ?_)
      rw [← mul_assoc, mul_comm L, mul_assoc, hG_eq σ, congrFun hwt σ]
    have hden : bg l (β l) (fun σ => ∏ x : X l, ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / len σ x)) = bg l (β l) wt0 :=
      congrArg (bg l (β l)) hwt
    rw [hnum, hden]
  have hRHS : L * (∫ θ, G (P θ) ∂ν) = ∫ θ, ideal α T F (P θ) ∂ν := by
    trans ∫ θ, L * G (P θ) ∂ν
    · exact (MeasureTheory.integral_const_mul (μ := ν) L (fun θ => G (P θ))).symm
    · refine integral_congr_ae ?_
      filter_upwards [PD2_initial_states ν U P hU hU01 hUlaw hP] with θ hθ
      dsimp only [G]
      rw [mcShaneExt_eq_on_state hg_bd hg_lip hθ]
      dsimp only [g]
      exact mul_div_cancel₀ _ hL_pos.ne'
  have hlimL' : Tendsto (fun l => L * (bg l (β l) (fun σ => (∏ x : X l, ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / len σ x)) *
      G (ranks l σ)) / bg l (β l) (fun σ => ∏ x : X l, ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / len σ x))))
      atTop (nhds (L * ∫ θ, G (P θ) ∂ν)) := hlimL
  rw [hLHS, hRHS] at hlimL'
  exact hlimL'

end FerroBridge
