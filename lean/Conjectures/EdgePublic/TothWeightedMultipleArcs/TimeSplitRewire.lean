import Mathlib
import Conjectures.EdgePublic.TothWeightedMultipleArcs.TimeSplitLaw

/-!
  Step 3b for `TothWeightedMultipleArcs`:
  1. `measurable_multiArcDev_of_measurable`: measurability of `w ↦ multiArcDev (σ w) shiftA (W w) η μ`
     under ANY σ-algebra `m` for which `σ` and `W` are measurable (applied to `mPost`).
  2. `localY_trunc_L2_le`: truncating `localY` from `(0, t_end]` to `(s, t_end]` costs
     `≤ M^2 * r * s` in `L^2(ρ)`.
  3. `integral_multiArcDev_sq_rewire_bound`: combines `TimeSplitLaw.integral_perm0_post`,
     Q25 at `u_q = SeqAvgBridgePrep.u_q_param d l`, and `MultiArcRewireMain.unifK_multiArcDev_sq_le`
     to reduce `∫ w, (multiArcDev (endp w) shiftA (u * localY w) η μ)^2 ∂ρ` to pure
     `TorusModel.avg d l t_end` expectations + `∑ Pt, ∫ (partTotalWeight - μ Pt)^2 ∂ρ` +
     `O(1/G^2 + 1/√k + r * u_q)`.
-/

namespace TothWeightedMultipleArcs.TimeSplitRewire

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep
open TothWeightedMultipleArcs.EditReduction
open TothWeightedMultipleArcs.GridArcRewire
open TothWeightedMultipleArcs.MultiArcBound
open TothWeightedMultipleArcs.MultiArcRewireMain
open TothWeightedMultipleArcs.TimeSplitLaw
open scoped BigOperators Classical

noncomputable section

/-- Measurability of `multiArcDev` with respect to an arbitrary σ-algebra `m` on `W0`. -/
lemma measurable_multiArcDev_of_measurable {d l j : ℕ} {W0 : Type} {m : MeasurableSpace W0}
    (σ : W0 → Equiv.Perm (TorusModel.X d l))
    (hσ : ∀ τ : Equiv.Perm (TorusModel.X d l), MeasurableSet[m] {w | σ w = τ})
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (W : W0 → TorusModel.X d l → ℝ) (hW : ∀ z, Measurable[m] (fun w => W w z))
    (η : ℝ) (μ : FinPart j → ℝ) :
    Measurable[m] (fun w => multiArcDev (σ w) shiftA (W w) η μ) := by
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hlen_le_V : ∀ (τ : Equiv.Perm (TorusModel.X d l)) (x : TorusModel.X d l),
      TorusModel.len d l τ x ≤ TorusModel.V d l := fun τ x => by
    rw [ArcDiscrepancyFejer.len_eq_cycleLen d l τ x, ← CyclicFourierFejer.card_cycleFinset τ x]
    exact (Finset.card_le_univ _).trans_eq hcardV
  -- For a fixed permutation `τ`, `w ↦ multiArcDev τ shiftA (W w) η μ` is a finite `Finset.sup'` of `m`-measurable functions!
  have hfixed : ∀ τ : Equiv.Perm (TorusModel.X d l),
      Measurable[m] (fun w => multiArcDev τ shiftA (W w) η μ) := by
    intro τ
    let Idx := (Fin j → TorusModel.X d l) × (Fin j → Fin (TorusModel.V d l + 1))
    let fIdx : Idx → W0 → ℝ := fun p w =>
      if ∀ i : Fin j, (p.2 i).val ≤ TorusModel.len d l τ (p.1 i) then
        let I : Fin j → Finset (TorusModel.X d l) := fun i => arcP d l τ (p.1 i) (p.2 i).val
        |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then W w z else 0) -
          ∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ))|
      else 0
    have hfIdx_m : ∀ p : Idx, Measurable[m] (fIdx p) := by
      intro p
      dsimp only [fIdx]
      split_ifs
      · refine Measurable.abs (Measurable.sub ?_ measurable_const)
        refine Finset.measurable_sum Finset.univ fun z _ => ?_
        split_ifs
        · exact hW z
        · exact measurable_const
      · exact measurable_const
    have hne : (Finset.univ : Finset Idx).Nonempty :=
      ⟨(fun _ => 0, fun _ => ⟨0, Nat.succ_pos _⟩), Finset.mem_univ _⟩
    have heq : (fun w => multiArcDev τ shiftA (W w) η μ) =
        fun w => (Finset.univ : Finset Idx).sup' hne (fun p => fIdx p w) := by
      funext w
      unfold multiArcDev
      apply le_antisymm
      · have hneS : {v : ℝ | ∃ (xs : Fin j → TorusModel.X d l) (ns : Fin j → ℕ),
            (∀ i, ns i ≤ TorusModel.len d l τ (xs i)) ∧
            let I : Fin j → Finset (TorusModel.X d l) := fun i => arcP d l τ (xs i) (ns i)
            v = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then W w z else 0) -
                  ∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
                    ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                      (η * (TorusModel.V d l : ℝ))|}.Nonempty :=
          ⟨_, fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, rfl⟩
        refine csSup_le hneS ?_
        rintro v ⟨xs, ns, hns, rfl⟩
        let p : Idx := (xs, fun i => ⟨ns i, Nat.lt_succ_of_le ((hns i).trans (hlen_le_V τ (xs i)))⟩)
        have hp : fIdx p w = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ arcP d l τ (xs i) (ns i) then W w z else 0) -
              ∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
                ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ arcP d l τ (xs i) (ns i))).card : ℝ) /
                  (η * (TorusModel.V d l : ℝ))| := by
          dsimp only [fIdx, p]; rw [ite_eq_left hns]
        rw [← hp]
        exact Finset.le_sup' (fun q : Idx => fIdx q w) (Finset.mem_univ p)
      · refine Finset.sup'_le hne _ fun p _ => ?_
        have hbdd : BddAbove {v : ℝ | ∃ (xs : Fin j → TorusModel.X d l) (ns : Fin j → ℕ),
            (∀ i, ns i ≤ TorusModel.len d l τ (xs i)) ∧
            let I : Fin j → Finset (TorusModel.X d l) := fun i => arcP d l τ (xs i) (ns i)
            v = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then W w z else 0) -
                  ∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
                    ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                      (η * (TorusModel.V d l : ℝ))|} := by
          refine ⟨(Finset.univ : Finset Idx).sup' hne (fun q => fIdx q w), ?_⟩
          rintro v ⟨xs, ns, hns, rfl⟩
          let q : Idx := (xs, fun i => ⟨ns i, Nat.lt_succ_of_le ((hns i).trans (hlen_le_V τ (xs i)))⟩)
          have hq : fIdx q w = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ arcP d l τ (xs i) (ns i) then W w z else 0) -
                ∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
                  ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ arcP d l τ (xs i) (ns i))).card : ℝ) /
                    (η * (TorusModel.V d l : ℝ))| := by
            dsimp only [fIdx, q]; rw [ite_eq_left hns]
          rw [← hq]
          exact Finset.le_sup' (fun q : Idx => fIdx q w) (Finset.mem_univ q)
        dsimp only [fIdx]
        by_cases hp : ∀ i : Fin j, (p.2 i).val ≤ TorusModel.len d l τ (p.1 i)
        · rw [ite_eq_left hp]
          exact le_csSup hbdd ⟨p.1, fun i => (p.2 i).val, hp, rfl⟩
        · rw [ite_eq_right hp]
          exact Real.sSup_nonneg fun _ ⟨_, _, _, hv⟩ => hv ▸ abs_nonneg _
    rw [heq]
    -- Finite `sup'` of `m`-measurable real functions is `m`-measurable:
    have hsup_m : ∀ (s : Finset Idx) (hs : s.Nonempty),
        Measurable[m] (fun w => s.sup' hs (fun p => fIdx p w)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have heq' : (fun w => (insert a s).sup' (Finset.insert_nonempty a s) (fun p => fIdx p w)) =
              fun w => max (fIdx a w) (s.sup' hs (fun p => fIdx p w)) := by
            funext w; exact Finset.sup'_insert hs (f := fun p => fIdx p w)
          rw [heq']
          exact (hfIdx_m a).sup (ih hs)
        · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs_eq
          simpa using hfIdx_m a
    exact hsup_m Finset.univ hne
  have hsum : (fun w => multiArcDev (σ w) shiftA (W w) η μ) =
      fun w => ∑ τ : Equiv.Perm (TorusModel.X d l), if σ w = τ then multiArcDev τ shiftA (W w) η μ else 0 := by
    funext w; simp
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun τ _ =>
    Measurable.ite (hσ τ) (hfixed τ) measurable_const

/-- `localY_post` defined using only `(s, t_end]` bells is `mPost`-measurable, bounded in `[0, M]`,
and its `u`-weighted `L^2` difference from `localY` is at most `M^2 * r * s`. -/
lemma localY_trunc_L2_le {d l r : ℕ} {s t_end : ℝ} (hs0 : 0 < s) (hs_lt : s < t_end)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (shiftB : TorusModel.X d l → Fin r → TorusModel.E d l)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hY_nn : ∀ p, 0 ≤ Y p) (hY_le : ∀ p, Y p ≤ M)
    (u : TorusModel.X d l → ℝ) (hu_nn : ∀ z, 0 ≤ u z) (hu_sum : ∑ z : TorusModel.X d l, u z = 1) :
    let num : TorusModel.E d l → Set ℝ → W0 → ℕ := fun edge A w =>
      ((Finset.range (N w)).filter (fun k => e w k = edge ∧ t w k ∈ A)).card
    let localY : W0 → TorusModel.X d l → ℝ := fun w z =>
      Y (fun i q => num (shiftB z i) (Set.Ioc 0 (q : ℝ)) w)
    let localY_post : W0 → TorusModel.X d l → ℝ := fun w z =>
      Y (fun i q => num (shiftB z i) (Set.Ioc s (min t_end (q : ℝ))) w)
    (∀ z, Measurable[mPost num s t_end] (fun w => localY_post w z)) ∧
    (∀ z, Measurable (fun w => localY w z)) ∧
    Integrable (fun w => (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2) ρ ∧
    ∫ w, (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 ∂ρ ≤ M ^ 2 * (r : ℝ) * s := by
  intro num localY localY_post
  have hM_nn : 0 ≤ M := le_trans (hY_nn (fun _ _ => 0)) (hY_le (fun _ _ => 0))
  have hpost_m : ∀ z, Measurable[mPost num s t_end] (fun w => localY_post w z) := by
    intro z
    refine hY_meas.comp ?_
    refine @measurable_pi_lambda _ _ _ (mPost num s t_end) _ _ fun i => ?_
    refine @measurable_pi_lambda _ _ _ (mPost num s t_end) _ _ fun q => ?_
    exact measurable_num_mPost num s t_end (shiftB z i) measurableSet_Ioc
      (fun x hx => ⟨hx.1, le_trans hx.2 (min_le_left _ _)⟩)
  have hloc_m : ∀ z, Measurable (fun w => localY w z) := by
    intro z
    refine hY_meas.comp ?_
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
    exact hMeas (shiftB z i) (Set.Ioc 0 (q : ℝ)) measurableSet_Ioc
  have hmle := mPost_le num s t_end hMeas
  have hdiff_le_M : ∀ w z, |localY w z - localY_post w z| ≤ M := fun w z => by
    rw [abs_le]
    constructor
    · linarith [hY_nn (fun i q => num (shiftB z i) (Set.Ioc 0 (q : ℝ)) w),
        hY_le (fun i q => num (shiftB z i) (Set.Ioc s (min t_end (q : ℝ))) w)]
    · linarith [hY_le (fun i q => num (shiftB z i) (Set.Ioc 0 (q : ℝ)) w),
        hY_nn (fun i q => num (shiftB z i) (Set.Ioc s (min t_end (q : ℝ))) w)]
  have hsum_le_M : ∀ w, ∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z| ≤ M := fun w => by
    calc _ ≤ ∑ z : TorusModel.X d l, u z * M :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hdiff_le_M w z) (hu_nn z)
      _ = (∑ z : TorusModel.X d l, u z) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hu_sum, one_mul]
  have hdiff_m : Measurable (fun w => (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2) := by
    refine (Finset.measurable_sum Finset.univ fun z _ => ?_).pow_const 2
    exact measurable_const.mul ((hloc_m z).sub ((hpost_m z).mono hmle le_rfl)).abs
  have hdiff_int : Integrable (fun w => (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2) ρ :=
    Integrable.of_bound hdiff_m.aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => mul_nonneg (hu_nn z) (abs_nonneg _))
          (hsum_le_M w) 2)
  refine ⟨hpost_m, hloc_m, hdiff_int, ?_⟩
  -- Pointwise bound: if no bell in `(0, s]` on `shiftB z i` for any `i`, then `localY w z = localY_post w z`!
  have hpt_z : ∀ w z, |localY w z - localY_post w z| ≤
      M * ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0 := by
    intro w z
    by_cases h0 : ∀ i : Fin r, num (shiftB z i) (Set.Ioc 0 s) w = 0
    · have heq : localY w z = localY_post w z := by
        dsimp only [localY, localY_post]
        congr 1; funext i q
        dsimp only [num]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc, le_min_iff]
        constructor
        · rintro ⟨hkN, hke, hk0, hkq⟩
          have hkt_end : t w k ≤ t_end := (hOrd w k hkN).2.1
          have hks : s < t w k := by
            by_contra hle
            have hpos : 0 < num (shiftB z i) (Set.Ioc 0 s) w :=
              Finset.card_pos.mpr ⟨k, by simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc]; exact ⟨hkN, hke, hk0, not_lt.mp hle⟩⟩
            have := h0 i; omega
          exact ⟨hkN, hke, hks, hkt_end, hkq⟩
        · rintro ⟨hkN, hke, hks, _, hkq⟩
          exact ⟨hkN, hke, lt_trans hs0 hks, hkq⟩
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg hM_nn (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · push Not at h0
      rcases h0 with ⟨i₀, hi₀⟩
      have hpos : 0 < num (shiftB z i₀) (Set.Ioc 0 s) w := Nat.pos_of_ne_zero hi₀
      have h1 : (1 : ℝ) ≤ ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0 := by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀))
        rw [ite_eq_left hpos]
      calc |localY w z - localY_post w z| ≤ M := hdiff_le_M w z
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0 :=
            mul_le_mul_of_nonneg_left h1 hM_nn
  have hpt_sq : ∀ w, (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 ≤
      M ^ 2 * ∑ z : TorusModel.X d l, u z *
        ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0 := by
    intro w
    have hnn : 0 ≤ ∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z| :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hu_nn z) (abs_nonneg _)
    have hlin : (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ≤
        M * ∑ z : TorusModel.X d l, u z *
          ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← mul_assoc, mul_comm M (u z), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpt_z w z) (hu_nn z)
    calc (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2
        = (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) *
          (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) := sq _
      _ ≤ M * (M * ∑ z : TorusModel.X d l, u z *
            ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0) :=
          mul_le_mul (hsum_le_M w) hlin hnn hM_nn
      _ = M ^ 2 * ∑ z : TorusModel.X d l, u z *
            ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0 := by ring
  have hind_int : ∀ (z : TorusModel.X d l) (i : Fin r),
      Integrable (fun w => if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0) ρ := by
    intro z i
    have hm : MeasurableSet {w | 0 < num (shiftB z i) (Set.Ioc 0 s) w} :=
      (hMeas (shiftB z i) (Set.Ioc 0 s) measurableSet_Ioc) (measurableSet_Ioi)
    exact Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by split_ifs <;> simp)
  have hrhs_int : Integrable (fun w => M ^ 2 * ∑ z : TorusModel.X d l, u z *
      ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0) ρ :=
    (integrable_finset_sum _ fun z _ => (integrable_finset_sum _ fun i _ => hind_int z i).const_mul _).const_mul _
  have hint_ind : ∀ (z : TorusModel.X d l) (i : Fin r),
      ∫ w, (if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0) ∂ρ ≤ s := by
    intro z i
    have hset0 : MeasurableSet {w | num (shiftB z i) (Set.Ioc 0 s) w = 0} :=
      (hMeas (shiftB z i) (Set.Ioc 0 s) measurableSet_Ioc) (measurableSet_singleton 0)
    have hset_pos : {w | 0 < num (shiftB z i) (Set.Ioc 0 s) w} = {w | num (shiftB z i) (Set.Ioc 0 s) w = 0}ᶜ := by
      ext w; simp [Nat.pos_iff_ne_zero]
    have h1 : ∫ w, (if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0) ∂ρ =
        (ρ {w | 0 < num (shiftB z i) (Set.Ioc 0 s) w}).toReal := by
      have heq : (fun w => if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0) =
          Set.indicator {w | 0 < num (shiftB z i) (Set.Ioc 0 s) w} (fun _ => (1 : ℝ)) := by
        funext w; by_cases h : 0 < num (shiftB z i) (Set.Ioc 0 s) w <;> simp [Set.indicator, h]
      rw [heq, integral_indicator (hset_pos ▸ hset0.compl), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
    rw [h1, hset_pos, measure_compl hset0 (measure_ne_top ρ _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
    have hp0 := hPoiss 1 (fun _ => shiftB z i) (fun _ => Set.Ioc 0 s) (fun _ => 0)
      (fun _ => ⟨measurableSet_Ioc, fun x hx => ⟨hx.1, le_trans hx.2 hs_lt.le⟩⟩)
      (fun a b hab _ => absurd (Subsingleton.elim a b) hab)
    simp only [Fin.forall_fin_one, Fin.prod_univ_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs0.le] at hp0
    change 1 - (ρ {w | num (shiftB z i) (Set.Ioc 0 s) w = 0}).toReal ≤ s
    rw [hp0]
    have := Real.add_one_le_exp (-s)
    linarith
  calc ∫ w, (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 ∂ρ
      ≤ ∫ w, M ^ 2 * ∑ z : TorusModel.X d l, u z *
          ∑ i : Fin r, if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0 ∂ρ :=
        integral_mono hdiff_int hrhs_int hpt_sq
    _ = M ^ 2 * ∑ z : TorusModel.X d l, u z *
          ∑ i : Fin r, ∫ w, (if 0 < num (shiftB z i) (Set.Ioc 0 s) w then (1 : ℝ) else 0) ∂ρ := by
        rw [integral_const_mul, integral_finset_sum _ (fun z _ => (integrable_finset_sum _ fun i _ => hind_int z i).const_mul _)]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [integral_const_mul, integral_finset_sum _ (fun i _ => hind_int z i)]
    _ ≤ M ^ 2 * ∑ z : TorusModel.X d l, u z * ∑ _i : Fin r, s := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hint_ind z i) (hu_nn z)) (sq_nonneg M)
    _ = M ^ 2 * (r : ℝ) * s := by
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hu_sum]; ring

/-- Bridge helper: for any bounded nonnegative function `f : Equiv.Perm (X d l) → ℝ`,
`∫ w, f (endp w) ∂ρ = TorusModel.avg d l t_end f`. -/
lemma integral_endp_eq_avg {d l : ℕ} (hd : 0 < d) {t_end : ℝ} (ht_pos : 0 < t_end)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (f : Equiv.Perm (TorusModel.X d l) → ℝ) (hf_nn : ∀ σ, 0 ≤ f σ) :
    let endp : W0 → Equiv.Perm (TorusModel.X d l) := fun w =>
      ((List.range (N w)).map (fun k => TorusModel.step d l (e w k))).reverse.prod
    Integrable (fun w => f (endp w)) ρ ∧ ∫ w, f (endp w) ∂ρ = TorusModel.avg d l t_end f := by
  intro endp
  let C_bnd : ℝ := ∑ σ : Equiv.Perm (TorusModel.X d l), f σ
  have hC_nn : 0 ≤ C_bnd := Finset.sum_nonneg fun σ _ => hf_nn σ
  have hf_le : ∀ σ, f σ ≤ C_bnd := fun σ =>
    Finset.single_le_sum (fun τ _ => hf_nn τ) (Finset.mem_univ σ)
  let Φ : (n : ℕ) → (Fin n → TorusModel.E d l) → ℝ := fun n seq => f (endpL d l n seq)
  have hΦ_nn : ∀ n seq, 0 ≤ Φ n seq := fun n seq => hf_nn _
  have hΦ_le : ∀ n seq, Φ n seq ≤ C_bnd * (1 + (n : ℝ) ^ 2) := fun n seq => by
    have h1 : (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    exact (hf_le _).trans (le_mul_of_one_le_right hC_nn h1)
  have hword := integral_word_eq_seqAvg hd ht_pos ρ N e t hOrd hMeas hPoiss Φ hΦ_nn hC_nn hΦ_le
  have hfeq : (fun w => Φ (N w) (fun j => e w j.val)) = fun w => f (endp w) := by
    funext w; dsimp only [Φ, endpL, runL, endp]
    congr 2; congr 1
    refine List.map_congr_left fun k hk => by rw [dite_eq_left (List.mem_range.mp hk)]
  rw [hfeq] at hword
  refine ⟨hword.1, hword.2.trans ?_⟩
  rw [PoissonInsertion.avg_eq_seqAvg]
  -- `endpL d l n seq` vs `TorusModel.net d l n seq` (which is `((List.finRange n).map ...).prod` vs `.reverse.prod`)!
  -- Wait: `TorusModel.net d l n seq` is reversed in `avg_eq_seqAvg`? Let's match by reversing `seq`!
  unfold PoissonInsertion.seqAvg
  congr 1; apply tsum_congr; intro n; congr 1
  let rev : (Fin n → TorusModel.E d l) ≃ (Fin n → TorusModel.E d l) :=
    Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
  refine Fintype.sum_equiv rev _ _ fun seq => ?_
  dsimp only [Φ, rev, Equiv.arrowCongr_apply, Equiv.refl_apply]
  congr 1
  -- Show `endpL d l n seq = TorusModel.net d l n (seq ∘ Fin.rev)`:
  unfold endpL runL TorusModel.net
  congr 1
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  simp only [List.length_reverse, List.length_map, List.length_range] at hk1
  simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, List.getElem_finRange]
  have hlt : n - 1 - k < n := by omega
  rw [dite_eq_left hlt]
  congr 2; ext; simp [Fin.revPerm, Fin.rev]; omega

set_option maxHeartbeats 800000 in
/-- **Master Time-Split + Q25 + `S_k`-Rewiring Bound** for nonnegative bounded weights `0 ≤ Y ≤ M`. -/
theorem integral_multiArcDev_sq_rewire_bound {d l r j G : ℕ} (hd : 3 ≤ d) (hG : 0 < G)
    {t_end : ℝ} (huq_lt : u_q_param d l < t_end)
    (hk8 : 8 * max 1 j ^ 2 ≤ WindowParamsQ31.k_param d l)
    (hr_le : WindowParamsQ31.r_param d l ≤ l + 3)
    (hkr : WindowParamsQ31.k_param d l ≤ (WindowParamsQ31.r_param d l) ^ d)
    (hQ25_u : ∀ (F : Equiv.Perm (TorusModel.X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
      |(1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l (WindowParamsQ31.r_param d l) (WindowParamsQ31.k_param d l) (fun t =>
            (1 / ((WindowParamsQ31.k_param d l).factorial : ℝ)) *
              ∑ τ : Equiv.Perm (Fin (WindowParamsQ31.k_param d l)),
                TorusModel.avg d l (u_q_param d l) (fun σ =>
                  F (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                    (BoxReconnectQ25.shiftedCut_injective t z) τ))) -
        TorusModel.avg d l (u_q_param d l) F| ≤ 3 / Real.sqrt (WindowParamsQ31.k_param d l : ℝ))
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ m, m < k → t w m < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i m, i ≠ m → u i = u m → Disjoint (A i) (A m)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun m => e w m = u i ∧ t w m ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (shiftB : TorusModel.X d l → Fin r → TorusModel.E d l)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hY_nn : ∀ p, 0 ≤ Y p) (hY_le : ∀ p, Y p ≤ M)
    (u : TorusModel.X d l → ℝ) (hu_nn : ∀ z, 0 ≤ u z) (hu_sum : ∑ z : TorusModel.X d l, u z = 1)
    {η : ℝ} (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1)
    (μ : FinPart j → ℝ) (hμ_sum : ∑ Pt : FinPart j, |μ Pt| ≤ M) :
    let endp : W0 → Equiv.Perm (TorusModel.X d l) := fun w =>
      ((List.range (N w)).map (fun k => TorusModel.step d l (e w k))).reverse.prod
    let num : TorusModel.E d l → Set ℝ → W0 → ℕ := fun edge A w =>
      ((Finset.range (N w)).filter (fun k => e w k = edge ∧ t w k ∈ A)).card
    let localY : W0 → TorusModel.X d l → ℝ := fun w z =>
      Y (fun i q => num (shiftB z i) (Set.Ioc 0 (q : ℝ)) w)
    let r_p := WindowParamsQ31.r_param d l
    let k_p := WindowParamsQ31.k_param d l
    let cutAvg (F : Equiv.Perm (TorusModel.X d l) → BoxReconnectQ25.BoxInj d l r_p k_p → TorusModel.X d l → ℝ) : ℝ :=
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
          TorusModel.avg d l t_end (fun σ => F σ tb z₀))
    Integrable (fun w => (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2) ρ ∧
    ∫ w, (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2 ∂ρ ≤
      2 * (M ^ 2 * (r : ℝ) * u_q_param d l) +
      2 * ((M + M * 8 ^ j + 1) ^ 2 * (3 / Real.sqrt (k_p : ℝ))) +
      2 * ((1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2) +
      2 * rewireConst j G M * (
        1 / (k_p : ℝ) +
        cutAvg (fun σ tb z₀ => (CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut tb z₀)) ^ 2) +
        cutAvg (fun σ tb z₀ => (CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) - η) ^ 2) +
        cutAvg (fun σ tb z₀ => ∑ x : Fin k_p, (CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) x) ^ 2) +
        M ^ 2 * cutAvg (fun σ tb z₀ => ∑ i : Fin j, ∑ x : Fin k_p,
          (coordSegWeight σ (BoxReconnectQ25.shiftedCut tb z₀) (BoxReconnectQ25.shiftedCut_injective tb z₀)
            shiftA u i x) ^ 2) +
        M ^ 2 * cutAvg (fun σ tb z₀ => ∑ i : Fin j,
          uncutCycleSq σ (BoxReconnectQ25.shiftedCut tb z₀) shiftA u i) +
        2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * u_q_param d l) +
        2 * (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
            ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp w) (BoxReconnectQ25.shiftedCut tb z₀)
              (BoxReconnectQ25.shiftedCut_injective tb z₀) shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 ∂ρ)) := by
  intro endp num localY r_p k_p cutAvg
  have hd0 : 0 < d := by omega
  have huq_pos : 0 < u_q_param d l := u_q_param_pos hd
  have ht_pos : 0 < t_end := lt_trans huq_pos huq_lt
  have hM_nn : 0 ≤ M := le_trans (hY_nn (fun _ _ => 0)) (hY_le (fun _ _ => 0))
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  let s : ℝ := u_q_param d l
  let localY_post : W0 → TorusModel.X d l → ℝ := fun w z =>
    Y (fun i q => num (shiftB z i) (Set.Ioc s (min t_end (q : ℝ))) w)
  let n₀ : W0 → ℕ := fun w => ((Finset.range (N w)).filter (fun k => t w k ≤ s)).card
  let σ₀ : W0 → Equiv.Perm (TorusModel.X d l) := fun w =>
    ((List.range (n₀ w)).map (fun k => TorusModel.step d l (e w k))).reverse.prod
  let σ₁ : W0 → Equiv.Perm (TorusModel.X d l) := fun w =>
    ((List.range (N w - n₀ w)).map (fun k => TorusModel.step d l (e w (n₀ w + k)))).reverse.prod
  have hendp_split : ∀ w, endp w = σ₁ w * σ₀ w := fun w =>
    endp_eq_mul_split (N w) (e w) (t w) s (fun k hk m hm => (hOrd w k hk).2.2 m hm)
  obtain ⟨hpost_m, hloc_m, hdiff_int, hdiff_L2⟩ :=
    localY_trunc_L2_le huq_pos huq_lt ρ N e t hOrd hMeas hPoiss shiftB Y hY_meas hY_nn hY_le u hu_nn hu_sum
  have hmle := mPost_le num s t_end hMeas
  have hσ₁_m : ∀ τ₁, MeasurableSet[mPost num s t_end] {w | σ₁ w = τ₁} :=
    measurable_perm1_mPost hd0 huq_pos huq_lt N e t hOrd
  -- Measurability of `endp w`:
  have hendp_m : ∀ τ, MeasurableSet {w | endp w = τ} := by
    intro τ
    have hcyl_m : ∀ (n : ℕ) (f : Fin n → TorusModel.E d l),
        MeasurableSet {w | N w = n ∧ ∀ i : Fin n, e w i.val = f i} := by
      intro n f
      have h1 := poisson_word_law hd0 ht_pos ρ N e t hOrd hMeas hPoiss n f
      exact h1.1
    have heq : {w | endp w = τ} =
        ⋃ (p : Σ n : ℕ, Fin n → TorusModel.E d l),
          if endpL d l p.1 p.2 = τ then {w | N w = p.1 ∧ ∀ i : Fin p.1, e w i.val = p.2 i} else ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        refine ⟨⟨N w, fun i => e w i.val⟩, ?_⟩
        have he : endpL d l (N w) (fun i => e w i.val) = endp w := by
          dsimp only [endpL, runL, endp]; congr 2
          refine List.map_congr_left fun k hk => by rw [dite_eq_left (List.mem_range.mp hk)]
        rw [he, h, ite_eq_left rfl]; exact ⟨rfl, fun _ => rfl⟩
      · rintro ⟨⟨n, f⟩, hmem⟩
        by_cases h : endpL d l n f = τ
        · rw [ite_eq_left h] at hmem; rcases hmem with ⟨hn, hf⟩
          have he : endp w = endpL d l n f := by
            dsimp only [endp, endpL, runL]; rw [hn]; congr 2
            refine List.map_congr_left fun k hk => by
              have hkn := List.mem_range.mp hk; rw [dite_eq_left hkn, hf ⟨k, hkn⟩]
          exact he.trans h
        · rw [ite_eq_right h] at hmem; exact False.elim hmem
    rw [heq]
    exact MeasurableSet.iUnion fun p => by split_ifs; exact hcyl_m p.1 p.2; exact MeasurableSet.empty
  -- Weight bounds for `u * localY` and `u * localY_post`:
  have hW_nn : ∀ w z, 0 ≤ u z * localY w z := fun w z => mul_nonneg (hu_nn z) (hY_nn _)
  have hWp_nn : ∀ w z, 0 ≤ u z * localY_post w z := fun w z => mul_nonneg (hu_nn z) (hY_nn _)
  have hW_sum : ∀ w, ∑ z : TorusModel.X d l, u z * localY w z ≤ M := fun w => by
    calc _ ≤ ∑ z : TorusModel.X d l, u z * M :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z)
      _ = M := by rw [← Finset.sum_mul, hu_sum, one_mul]
  have hWp_sum : ∀ w, ∑ z : TorusModel.X d l, u z * localY_post w z ≤ M := fun w => by
    calc _ ≤ ∑ z : TorusModel.X d l, u z * M :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z)
      _ = M := by rw [← Finset.sum_mul, hu_sum, one_mul]
  have hW_abs : ∀ w, ∑ z : TorusModel.X d l, |u z * localY w z| ≤ M := fun w => by
    simp_rw [abs_of_nonneg (hW_nn w _)]; exact hW_sum w
  have hWp_abs : ∀ w, ∑ z : TorusModel.X d l, |u z * localY_post w z| ≤ M := fun w => by
    simp_rw [abs_of_nonneg (hWp_nn w _)]; exact hWp_sum w
  set B : ℝ := M + M * 8 ^ j + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hdev_le_B : ∀ (τ : Equiv.Perm (TorusModel.X d l)) (W : TorusModel.X d l → ℝ),
      (∑ z, |W z| ≤ M) → multiArcDev τ shiftA W η μ ≤ B := fun τ W hW =>
    (multiArcDev_le_bound τ shiftA W hM_nn hW hη_lo μ hμ_sum).trans (by dsimp only [B]; linarith)
  have hdev_m : Measurable (fun w => (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2) :=
    (measurable_multiArcDev_of_measurable endp hendp_m shiftA
      (fun w z => u z * localY w z) (fun z => measurable_const.mul (hloc_m z)) η μ).pow_const 2
  have hdev_int : Integrable (fun w => (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2) ρ :=
    Integrable.of_bound hdev_m.aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (multiArcDev_nonneg _ _ _ _ _) (hdev_le_B _ _ (hW_abs w)) 2)
  refine ⟨hdev_int, ?_⟩
  -- Define the `mPost`-measurable kernel `H τ₀ w := (multiArcDev (σ₁ w * τ₀) shiftA (u * localY_post w) η μ)^2`:
  let H : Equiv.Perm (TorusModel.X d l) → W0 → ℝ := fun τ₀ w =>
    (multiArcDev (σ₁ w * τ₀) shiftA (fun z => u z * localY_post w z) η μ) ^ 2
  have hH_nn : ∀ τ₀ w, 0 ≤ H τ₀ w := fun _ _ => sq_nonneg _
  have hH_le : ∀ τ₀ w, H τ₀ w ≤ B ^ 2 := fun τ₀ w =>
    pow_le_pow_left₀ (multiArcDev_nonneg _ _ _ _ _) (hdev_le_B _ _ (hWp_abs w)) 2
  have hH_mPost : ∀ τ₀, Measurable[mPost num s t_end] (H τ₀) := by
    intro τ₀
    refine (measurable_multiArcDev_of_measurable (fun w => σ₁ w * τ₀) (fun τ => ?_) shiftA
      (fun w z => u z * localY_post w z) (fun z => measurable_const.mul (hpost_m z)) η μ).pow_const 2
    have heq : {w | σ₁ w * τ₀ = τ} = {w | σ₁ w = τ * τ₀⁻¹} := by
      ext w; simp [eq_mul_inv_iff_mul_eq]
    rw [heq]; exact hσ₁_m (τ * τ₀⁻¹)
  -- Step 1: Truncate `localY` → `localY_post` using `(a)^2 ≤ 2*(a - b)^2 + 2*b^2`:
  have hfact0 := integral_perm0_post hd0 huq_pos huq_lt ρ N e t hOrd hMeas hPoiss H hH_nn hH_le hH_mPost
  have htrunc_pt : ∀ w,
      (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2 ≤
      2 * (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 + 2 * H (σ₀ w) w := by
    intro w
    have habs := abs_multiArcDev_sub_le (endp w) shiftA (fun z => u z * localY w z)
      (fun z => u z * localY_post w z) (hW_abs w) (hWp_abs w) hη_lo μ hμ_sum
    have hsum_eq : (∑ z : TorusModel.X d l, |u z * localY w z - u z * localY_post w z|) =
        ∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z| := by
      refine Finset.sum_congr rfl fun z _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (hu_nn z)]
    rw [hsum_eq] at habs
    have h1 : multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ ≤
        (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) +
        multiArcDev (endp w) shiftA (fun z => u z * localY_post w z) η μ := by
      linarith [(abs_le.mp habs).2]
    have hnn1 := multiArcDev_nonneg (endp w) shiftA (fun z => u z * localY w z) η μ
    have hsq1 : (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2 ≤
        ((∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) +
          multiArcDev (endp w) shiftA (fun z => u z * localY_post w z) η μ) ^ 2 :=
      pow_le_pow_left₀ hnn1 h1 2
    have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      nlinarith [sq_nonneg (a - b)]
    have hH_eq : H (σ₀ w) w = (multiArcDev (endp w) shiftA (fun z => u z * localY_post w z) η μ) ^ 2 := by
      dsimp only [H]; rw [hendp_split w]
    rw [hH_eq]
    exact hsq1.trans (hsq2 _ _)
  have hstep1 : ∫ w, (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2 ∂ρ ≤
      2 * (M ^ 2 * (r : ℝ) * s) + 2 * ∫ w, TorusModel.avg d l s (fun τ₀ => H τ₀ w) ∂ρ := by
    have h1 : ∫ w, (multiArcDev (endp w) shiftA (fun z => u z * localY w z) η μ) ^ 2 ∂ρ ≤
        ∫ w, (2 * (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 + 2 * H (σ₀ w) w) ∂ρ :=
      integral_mono hdev_int ((hdiff_int.const_mul 2).add (hfact0.1.const_mul 2)) htrunc_pt
    rw [integral_add (hdiff_int.const_mul 2) (hfact0.1.const_mul 2),
      integral_const_mul, integral_const_mul, hfact0.2.2] at h1
    linarith [hdiff_L2]
  -- Step 2: Apply `hQ25_u` pointwise for each `w` to `F τ₀ := H τ₀ w / B^2`:
  have hQ25_pt : ∀ w, TorusModel.avg d l s (fun τ₀ => H τ₀ w) ≤
      B ^ 2 * (3 / Real.sqrt (k_p : ℝ)) +
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
          (1 / (k_p.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k_p),
            TorusModel.avg d l s (fun τ₀ =>
              H (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
                (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w)) := by
    intro w
    have hB2_pos : 0 < B ^ 2 := pow_pos hB_pos 2
    let F : Equiv.Perm (TorusModel.X d l) → ℝ := fun τ₀ => H τ₀ w / B ^ 2
    have hF_bd : ∀ τ₀, |F τ₀| ≤ 1 := fun τ₀ => by
      dsimp only [F]
      rw [abs_of_nonneg (div_nonneg (hH_nn τ₀ w) hB2_pos.le), div_le_one hB2_pos]
      exact hH_le τ₀ w
    have hq := (abs_le.mp (hQ25_u F hF_bd)).1
    have hq2 : TorusModel.avg d l s F ≤
        3 / Real.sqrt (k_p : ℝ) +
        (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
            (1 / (k_p.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k_p),
              TorusModel.avg d l s (fun τ₀ =>
                F (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
                  (BoxReconnectQ25.shiftedCut_injective tb z₀) τ))) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hq2 hB2_pos.le
    have hL : B ^ 2 * TorusModel.avg d l s F = TorusModel.avg d l s (fun τ₀ => H τ₀ w) := by
      rw [← PoissonInsertion.avg_mul_const]
      congr 1; funext τ₀; dsimp only [F]; field_simp [hB2_pos.ne']
    have hR : ∀ (z₀ : TorusModel.X d l) (tb : BoxReconnectQ25.BoxInj d l r_p k_p)
        (τ : Equiv.Perm (Fin k_p)),
        B ^ 2 * TorusModel.avg d l s (fun τ₀ =>
          F (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
            (BoxReconnectQ25.shiftedCut_injective tb z₀) τ)) =
        TorusModel.avg d l s (fun τ₀ =>
          H (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
            (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w) := by
      intro z₀ tb τ
      rw [← PoissonInsertion.avg_mul_const]
      congr 1; funext τ₀; dsimp only [F]; field_simp [hB2_pos.ne']
    rw [hL] at hmul
    refine hmul.trans_eq ?_
    rw [mul_add, ← mul_assoc, mul_comm (B ^ 2) (1 / (TorusModel.V d l : ℝ)), mul_assoc, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun z₀ _ => ?_
    unfold BoxReconnectQ25.boxInjAvg
    rw [← mul_assoc, mul_comm (B ^ 2), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun tb _ => ?_
    rw [← mul_assoc, mul_comm (B ^ 2), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun τ _ => hR z₀ tb τ
  -- Step 3: Reverse `integral_perm0_post` for each `(z₀, tb, τ)`!
  have hrev_int : ∀ (z₀ : TorusModel.X d l) (tb : BoxReconnectQ25.BoxInj d l r_p k_p)
      (τ : Equiv.Perm (Fin k_p)),
      Integrable (fun w => TorusModel.avg d l s (fun τ₀ =>
        H (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w)) ρ ∧
      Integrable (fun w => H (σ₀ w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w) ρ ∧
      ∫ w, TorusModel.avg d l s (fun τ₀ =>
        H (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w) ∂ρ =
      ∫ w, H (σ₀ w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w ∂ρ := by
    intro z₀ tb τ
    let H' : Equiv.Perm (TorusModel.X d l) → W0 → ℝ := fun τ₀ w =>
      H (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
        (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w
    have h := integral_perm0_post hd0 huq_pos huq_lt ρ N e t hOrd hMeas hPoiss H'
      (fun τ₀ w => hH_nn _ w) (fun τ₀ w => hH_le _ w) (fun τ₀ => hH_mPost _)
    exact ⟨h.2.1, h.1, h.2.2.symm⟩
  -- Integrate `hQ25_pt` over `ρ` and swap `∫_w` with the finite sums over `(z₀, tb, τ)`:
  have hQ25_rhs_int : Integrable (fun w => B ^ 2 * (3 / Real.sqrt (k_p : ℝ)) +
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
          (1 / (k_p.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k_p),
            TorusModel.avg d l s (fun τ₀ =>
              H (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
                (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w))) ρ := by
    refine (integrable_const _).add ?_
    refine (integrable_finset_sum _ fun z₀ _ => ?_).const_mul _
    unfold BoxReconnectQ25.boxInjAvg
    refine (integrable_finset_sum _ fun tb _ => ?_).const_mul _
    exact (integrable_finset_sum _ fun τ _ => (hrev_int z₀ tb τ).1).const_mul _
  have hstep2 : ∫ w, TorusModel.avg d l s (fun τ₀ => H τ₀ w) ∂ρ ≤
      B ^ 2 * (3 / Real.sqrt (k_p : ℝ)) +
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
          ∫ w, unifK k_p (fun τ =>
            (multiArcDev (endp w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
              (BoxReconnectQ25.shiftedCut_injective tb z₀) τ)
              shiftA (fun z => u z * localY_post w z) η μ) ^ 2) ∂ρ) := by
    have h1 := integral_mono hfact0.2.1 hQ25_rhs_int hQ25_pt
    rw [integral_add (integrable_const _) (by
        refine (integrable_finset_sum _ fun z₀ _ => ?_).const_mul _
        unfold BoxReconnectQ25.boxInjAvg
        refine (integrable_finset_sum _ fun tb _ => ?_).const_mul _
        exact (integrable_finset_sum _ fun τ _ => (hrev_int z₀ tb τ).1).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finset_sum _ (fun z₀ _ => by
        unfold BoxReconnectQ25.boxInjAvg
        exact (integrable_finset_sum _ fun tb _ => (integrable_finset_sum _ fun τ _ => (hrev_int z₀ tb τ).1).const_mul _).const_mul _)] at h1
    refine h1.trans_eq ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun z₀ _ => ?_
    unfold BoxReconnectQ25.boxInjAvg
    rw [integral_const_mul, integral_finset_sum _ (fun tb _ => (integrable_finset_sum _ fun τ _ => (hrev_int z₀ tb τ).1).const_mul _)]
    congr 1; refine Finset.sum_congr rfl fun tb _ => ?_
    rw [integral_const_mul, integral_finset_sum _ (fun τ _ => (hrev_int z₀ tb τ).1)]
    have heq_t : ∀ τ : Equiv.Perm (Fin k_p),
        ∫ w, TorusModel.avg d l s (fun τ₀ =>
          H (τ₀ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
            (BoxReconnectQ25.shiftedCut_injective tb z₀) τ) w) ∂ρ =
        ∫ w, (multiArcDev (endp w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) τ)
          shiftA (fun z => u z * localY_post w z) η μ) ^ 2 ∂ρ := by
      intro τ
      rw [(hrev_int z₀ tb τ).2.2]
      congr 1; funext w; dsimp only [H]; rw [← mul_assoc, ← hendp_split w]
    simp_rw [heq_t]
    unfold unifK
    have hint_k : ∀ τ : Equiv.Perm (Fin k_p),
        Integrable (fun w => (multiArcDev (endp w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) τ)
          shiftA (fun z => u z * localY_post w z) η μ) ^ 2) ρ := by
      intro τ
      convert (hrev_int z₀ tb τ).2.1 using 1
      funext w; dsimp only [H]; rw [← mul_assoc, ← hendp_split w]
    rw [← integral_finset_sum _ (fun τ _ => hint_k τ), ← integral_const_mul]
  -- Step 4: Apply `unifK_multiArcDev_sq_le` pointwise for each `(z₀, tb, w)`, bound `coordSegWeight` and
  -- `uncutCycleSq` by `M * ...` / `M^2 * ...`, and replace `localY_post` back by `localY` in `partTotalWeight`!
  have hstep3 : ∀ (z₀ : TorusModel.X d l) (tb : BoxReconnectQ25.BoxInj d l r_p k_p),
      ∫ w, unifK k_p (fun τ =>
        (multiArcDev (endp w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) τ)
          shiftA (fun z => u z * localY_post w z) η μ) ^ 2) ∂ρ ≤
      (1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 +
      rewireConst j G M * (
        1 / (k_p : ℝ) +
        TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut tb z₀)) ^ 2) +
        TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut tb z₀) (BoxReconnectQ25.shiftedCut_injective tb z₀) - η) ^ 2) +
        TorusModel.avg d l t_end (fun σ => ∑ x : Fin k_p, (CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) x) ^ 2) +
        M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j, ∑ x : Fin k_p,
          (coordSegWeight σ (BoxReconnectQ25.shiftedCut tb z₀) (BoxReconnectQ25.shiftedCut_injective tb z₀)
            shiftA u i x) ^ 2) +
        M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j,
          uncutCycleSq σ (BoxReconnectQ25.shiftedCut tb z₀) shiftA u i) +
        2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * s) +
        2 * ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp w) (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 ∂ρ) := by
    intro z₀ tb
    set T := BoxReconnectQ25.shiftedCut tb z₀
    have hT := BoxReconnectQ25.shiftedCut_injective tb z₀
    have hrc_nn : 0 ≤ rewireConst j G M := (rewireConst_pos j G hM_nn).le
    -- Pointwise comparison:
    have hpt : ∀ w, unifK k_p (fun τ => (multiArcDev (endp w * BoxReconnectQ25.liftPerm T hT τ)
          shiftA (fun z => u z * localY_post w z) η μ) ^ 2) ≤
        (1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 +
        rewireConst j G M * (
          1 / (k_p : ℝ) +
          (CutSegmentQ26.maxUncut (endp w) T) ^ 2 +
          (CutSegmentQ26.cutMass (endp w) T hT - η) ^ 2 +
          ∑ x : Fin k_p, (CutSegmentQ26.segWeight (endp w) T hT x) ^ 2 +
          M ^ 2 * (∑ i : Fin j, ∑ x : Fin k_p, (coordSegWeight (endp w) T hT shiftA u i x) ^ 2) +
          M ^ 2 * (∑ i : Fin j, uncutCycleSq (endp w) T shiftA u i) +
          2 * (Fintype.card (FinPart j) : ℝ) *
            (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 +
          2 * ∑ Pt : FinPart j, (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2) := by
      intro w
      have hrew := unifK_multiArcDev_sq_le hk8 hG (endp w) T hT shiftA
        (fun z => u z * localY_post w z) (hWp_nn w) hM_nn (hWp_sum w) hη_lo hη_hi μ hμ_sum
      -- Bound `coordSegWeight(u * localY_post) ≤ M * coordSegWeight(u)`:
      have hcoord_le : ∑ i : Fin j, ∑ x : Fin k_p,
            (coordSegWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) i x) ^ 2 ≤
          M ^ 2 * ∑ i : Fin j, ∑ x : Fin k_p, (coordSegWeight (endp w) T hT shiftA u i x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 : coordSegWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) i x ≤
            M * coordSegWeight (endp w) T hT shiftA u i x := by
          unfold coordSegWeight
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ => ?_
          split_ifs
          · rw [mul_comm M (u z)]; exact mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z)
          · rw [mul_zero]
        have hnn : 0 ≤ coordSegWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) i x :=
          Finset.sum_nonneg fun z _ => by split_ifs; exact hWp_nn w z; exact le_rfl
        calc _ ≤ (M * coordSegWeight (endp w) T hT shiftA u i x) ^ 2 := pow_le_pow_left₀ hnn h1 2
          _ = M ^ 2 * (coordSegWeight (endp w) T hT shiftA u i x) ^ 2 := mul_pow _ _ 2
      -- Bound `uncutCycleSq(u * localY_post) ≤ M^2 * uncutCycleSq(u)`:
      have hunc_le : ∑ i : Fin j, uncutCycleSq (endp w) T shiftA (fun z => u z * localY_post w z) i ≤
          M ^ 2 * ∑ i : Fin j, uncutCycleSq (endp w) T shiftA u i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        unfold uncutCycleSq
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z₂ _ => ?_
        split_ifs
        · calc (u z₁ * localY_post w z₁) * (u z₂ * localY_post w z₂)
              ≤ (u z₁ * M) * (u z₂ * M) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z₁))
                  (mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z₂)) (hWp_nn w z₂) (mul_nonneg (hu_nn z₁) hM_nn)
            _ = M ^ 2 * (u z₁ * u z₂) := by ring
        · rw [mul_zero]
      -- Bound `(partTotalWeight(u * localY_post) - μ Pt)^2 ≤ 2*(partTotalWeight(u * localY) - μ Pt)^2 + 2*(∑ u|Y - Y_post|)^2`:
      have hpart_le : ∑ Pt : FinPart j,
            (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) Pt - μ Pt) ^ 2 ≤
          2 * (Fintype.card (FinPart j) : ℝ) *
            (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 +
          2 * ∑ Pt : FinPart j, (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 := by
        have hper : ∀ Pt : FinPart j,
            (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) Pt - μ Pt) ^ 2 ≤
            2 * (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 +
            2 * (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 := by
          intro Pt
          have hdiff_pt : |partTotalWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) Pt -
              partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt| ≤
              ∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z| := by
            unfold partTotalWeight partTensor
            rw [← Finset.sum_sub_distrib]
            have hswap : ∀ s : Fin Pt.val.card → Fin k_p,
                (if Function.Injective s then
                  ∑ z : TorusModel.X d l, if ∀ b, ∀ i ∈ (partEnum Pt b).val,
                    shiftA z i ∈ CutSegmentQ26.inArc (endp w) T hT (s b)
                  then u z * localY_post w z else 0 else 0) -
                (if Function.Injective s then
                  ∑ z : TorusModel.X d l, if ∀ b, ∀ i ∈ (partEnum Pt b).val,
                    shiftA z i ∈ CutSegmentQ26.inArc (endp w) T hT (s b)
                  then u z * localY w z else 0 else 0) =
                ∑ z : TorusModel.X d l,
                  if Function.Injective s ∧ ∀ b, ∀ i ∈ (partEnum Pt b).val,
                    shiftA z i ∈ CutSegmentQ26.inArc (endp w) T hT (s b)
                  then u z * (localY_post w z - localY w z) else 0 := by
              intro s
              by_cases hs : Function.Injective s
              · rw [ite_eq_left hs, ite_eq_left hs, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun z _ => ?_
                by_cases hz : ∀ b, ∀ i ∈ (partEnum Pt b).val,
                    shiftA z i ∈ CutSegmentQ26.inArc (endp w) T hT (s b)
                · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left ⟨hs, hz⟩]; ring
                · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right (fun h => hz h.2), sub_self]
              · simp [hs]
            simp_rw [hswap]
            rw [Finset.sum_comm]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
            -- At most ONE `s` satisfies the predicate for a given `(z, Pt)`!
            by_cases hex : ∃ s : Fin Pt.val.card → Fin k_p,
                Function.Injective s ∧ ∀ b, ∀ i ∈ (partEnum Pt b).val,
                  shiftA z i ∈ CutSegmentQ26.inArc (endp w) T hT (s b)
            · rcases hex with ⟨s₀, hs₀⟩
              rw [Finset.sum_eq_single s₀]
              · rw [ite_eq_left hs₀, abs_mul, abs_of_nonneg (hu_nn z), abs_sub_comm]
              · intro s _ hne; rw [ite_eq_right]; intro hs; apply hne; funext b
                obtain ⟨i_b, hib⟩ := Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property
                exact inArc_unique (endp w) T hT (hs.2 b i_b hib) (hs₀.2 b i_b hib)
              · intro h; exact absurd (Finset.mem_univ s₀) h
            · rw [Finset.sum_eq_zero (fun s _ => by rw [ite_eq_right]; intro hs; exact hex ⟨s, hs⟩), abs_zero]
              exact mul_nonneg (hu_nn z) (abs_nonneg _)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff_pt 2
          rw [sq_abs] at hsq
          nlinarith only [hsq, sq_nonneg ((partTotalWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) Pt -
            partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt) -
            (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt))]
        calc _ ≤ ∑ Pt : FinPart j,
              (2 * (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 +
               2 * (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2) :=
              Finset.sum_le_sum fun Pt _ => hper Pt
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
      refine hrew.trans ?_
      have hsum_ineq : 1 / (k_p : ℝ) + (CutSegmentQ26.maxUncut (endp w) T) ^ 2 +
            (CutSegmentQ26.cutMass (endp w) T hT - η) ^ 2 +
            ∑ x : Fin k_p, (CutSegmentQ26.segWeight (endp w) T hT x) ^ 2 +
            ∑ i : Fin j, ∑ x : Fin k_p,
              (coordSegWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) i x) ^ 2 +
            ∑ i : Fin j, uncutCycleSq (endp w) T shiftA (fun z => u z * localY_post w z) i +
            ∑ Pt : FinPart j,
              (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY_post w z) Pt - μ Pt) ^ 2 ≤
          1 / (k_p : ℝ) + (CutSegmentQ26.maxUncut (endp w) T) ^ 2 +
            (CutSegmentQ26.cutMass (endp w) T hT - η) ^ 2 +
            ∑ x : Fin k_p, (CutSegmentQ26.segWeight (endp w) T hT x) ^ 2 +
            M ^ 2 * ∑ i : Fin j, ∑ x : Fin k_p, (coordSegWeight (endp w) T hT shiftA u i x) ^ 2 +
            M ^ 2 * ∑ i : Fin j, uncutCycleSq (endp w) T shiftA u i +
            2 * (Fintype.card (FinPart j) : ℝ) *
              (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 +
            2 * ∑ Pt : FinPart j, (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 := by
        linarith only [hcoord_le, hunc_le, hpart_le]
      have hmul_rc := mul_le_mul_of_nonneg_left hsum_ineq hrc_nn
      linarith only [hmul_rc]
    -- Integrate `hpt` over `ρ`, using `integral_endp_eq_avg` on the 5 pure-`endp` terms!
    have hI1 := integral_endp_eq_avg hd0 ht_pos ρ N e t hOrd hMeas hPoiss
      (fun σ => (CutSegmentQ26.maxUncut σ T) ^ 2) (fun _ => sq_nonneg _)
    have hI2 := integral_endp_eq_avg hd0 ht_pos ρ N e t hOrd hMeas hPoiss
      (fun σ => (CutSegmentQ26.cutMass σ T hT - η) ^ 2) (fun _ => sq_nonneg _)
    have hI3 := integral_endp_eq_avg hd0 ht_pos ρ N e t hOrd hMeas hPoiss
      (fun σ => ∑ x : Fin k_p, (CutSegmentQ26.segWeight σ T hT x) ^ 2)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hI4 := integral_endp_eq_avg hd0 ht_pos ρ N e t hOrd hMeas hPoiss
      (fun σ => ∑ i : Fin j, ∑ x : Fin k_p, (coordSegWeight σ T hT shiftA u i x) ^ 2)
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hI5 := integral_endp_eq_avg hd0 ht_pos ρ N e t hOrd hMeas hPoiss
      (fun σ => ∑ i : Fin j, uncutCycleSq σ T shiftA u i)
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun z₁ _ => Finset.sum_nonneg fun z₂ _ => by
        split_ifs; exact mul_nonneg (hu_nn z₁) (hu_nn z₂); exact le_rfl)
    have hI_part : ∀ Pt : FinPart j,
        Integrable (fun w => (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2) ρ := by
      intro Pt
      have hm : Measurable (fun w => partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt) := by
        have hsum : (fun w => partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt) =
            fun w => ∑ τ : Equiv.Perm (TorusModel.X d l),
              if endp w = τ then partTotalWeight τ T hT shiftA (fun z => u z * localY w z) Pt else 0 := by
          funext w; simp
        rw [hsum]
        refine Finset.measurable_sum Finset.univ fun τ _ => Measurable.ite (hendp_m τ) ?_ measurable_const
        unfold partTotalWeight partTensor
        refine Finset.measurable_sum Finset.univ fun s _ => ?_
        split_ifs
        · refine Finset.measurable_sum Finset.univ fun z _ => ?_
          split_ifs
          · exact measurable_const.mul (hloc_m z)
          · exact measurable_const
        · exact measurable_const
      have hbd : ∀ w, |(partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2| ≤
          (M + |μ Pt|) ^ 2 := by
        intro w
        rw [abs_of_nonneg (sq_nonneg _)]
        have hptw_nn : 0 ≤ partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt :=
          Finset.sum_nonneg fun s _ => partTensor_nonneg _ _ _ _ _ (hW_nn w) _ _
        have hptw_le : partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt ≤ M := by
          have h1 := lhs_eq_sum_partTensor (endp w) T hT shiftA (fun z => u z * localY w z)
            (fun _ => Finset.univ.biUnion (CutSegmentQ26.inArc (endp w) T hT)) (fun _ => Subset.rfl)
          have h2 : partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt ≤
              ∑ Pt' : FinPart j, partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt' :=
            Finset.single_le_sum (fun Pt' _ => Finset.sum_nonneg fun s _ =>
              partTensor_nonneg _ _ _ _ _ (hW_nn w) Pt' s) (Finset.mem_univ Pt)
          have h3 : (∑ Pt' : FinPart j, partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt') =
              ∑ z : TorusModel.X d l,
                if ∀ i, shiftA z i ∈ Finset.univ.biUnion (CutSegmentQ26.inArc (endp w) T hT)
                then u z * localY w z else 0 := by
            rw [h1]; unfold partTotalWeight; refine Finset.sum_congr rfl fun Pt' _ => Finset.sum_congr rfl fun s _ => ?_
            unfold partTensor; split_ifs with hs
            · refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hz : ∀ b, ∀ i ∈ (partEnum Pt' b).val,
                  shiftA z i ∈ CutSegmentQ26.inArc (endp w) T hT (s b)
              · have hall : ∀ i, shiftA z i ∈ Finset.univ.biUnion (CutSegmentQ26.inArc (endp w) T hT) := fun i => by
                  obtain ⟨B, ⟨hB, hiB⟩, _⟩ := Pt'.property.2 i
                  let b := (partEnum Pt').symm ⟨B, hB⟩
                  have hBeq : (partEnum Pt' b).val = B := congrArg Subtype.val ((partEnum Pt').apply_symm_apply ⟨B, hB⟩)
                  exact Finset.mem_biUnion.mpr ⟨s b, Finset.mem_univ _, hz b i (hBeq.symm ▸ hiB)⟩
                rw [ite_eq_left hz, ite_eq_left ⟨hall, hz⟩]
              · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2)]
            · rfl
          calc _ ≤ ∑ z : TorusModel.X d l,
                if ∀ i, shiftA z i ∈ Finset.univ.biUnion (CutSegmentQ26.inArc (endp w) T hT)
                then u z * localY w z else 0 := h3 ▸ h2
            _ ≤ ∑ z : TorusModel.X d l, u z * localY w z :=
                Finset.sum_le_sum fun z _ => by split_ifs; exact le_rfl; exact hW_nn w z
            _ ≤ M := hW_sum w
        have habs : |partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt| ≤ M + |μ Pt| := by
          calc _ ≤ |partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt| + |μ Pt| := abs_sub _ _
            _ = partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt + |μ Pt| := by rw [abs_of_nonneg hptw_nn]
            _ ≤ M + |μ Pt| := by linarith
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact Integrable.of_bound ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable ((M + |μ Pt|) ^ 2)
        (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hbd w)
    have hL_int : Integrable (fun w => unifK k_p (fun τ =>
        (multiArcDev (endp w * BoxReconnectQ25.liftPerm T hT τ) shiftA (fun z => u z * localY_post w z) η μ) ^ 2)) ρ := by
      unfold unifK
      refine (integrable_finset_sum _ fun τ _ => ?_).const_mul _
      convert (hrev_int z₀ tb τ).2.1 using 1
      funext w; dsimp only [H]; rw [← mul_assoc, ← hendp_split w]
    have hconst_i : ∀ c : ℝ,
        Integrable (fun _ : W0 => c) ρ ∧ ∫ _ : W0, c ∂ρ = c := fun c =>
      ⟨integrable_const c, by rw [integral_const, probReal_univ, one_smul]⟩
    have hadd_i : ∀ {f g : W0 → ℝ} {If Ig : ℝ},
        (Integrable f ρ ∧ ∫ w, f w ∂ρ = If) →
        (Integrable g ρ ∧ ∫ w, g w ∂ρ = Ig) →
        Integrable (fun w => f w + g w) ρ ∧ ∫ w, (f w + g w) ∂ρ = If + Ig := by
      rintro f g If Ig ⟨hf, hIf⟩ ⟨hg, hIg⟩
      exact ⟨hf.add hg, by rw [integral_add hf hg, hIf, hIg]⟩
    have hmul_i : ∀ (c : ℝ) {f : W0 → ℝ} {If : ℝ},
        (Integrable f ρ ∧ ∫ w, f w ∂ρ = If) →
        Integrable (fun w => c * f w) ρ ∧ ∫ w, (c * f w) ∂ρ = c * If := by
      rintro c f If ⟨hf, hIf⟩
      exact ⟨hf.const_mul c, by rw [integral_const_mul, hIf]⟩
    have hA0 := hconst_i (1 / (k_p : ℝ))
    have hA1 := hadd_i hA0 hI1
    have hA2 := hadd_i hA1 hI2
    have hA3 := hadd_i hA2 hI3
    have hA4 := hadd_i hA3 (hmul_i (M ^ 2) hI4)
    have hA5 := hadd_i hA4 (hmul_i (M ^ 2) hI5)
    have hA6 := hadd_i hA5 (hmul_i (2 * (Fintype.card (FinPart j) : ℝ)) ⟨hdiff_int, rfl⟩)
    have hA7 := hadd_i hA6 (hmul_i 2
      ⟨integrable_finset_sum (Finset.univ : Finset (FinPart j)) (fun Pt _ => hI_part Pt),
       integral_finset_sum (Finset.univ : Finset (FinPart j)) (fun Pt _ => hI_part Pt)⟩)
    have hR_pair := hadd_i
      (hconst_i ((1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2))
      (hmul_i (rewireConst j G M) hA7)
    have hm := integral_mono hL_int hR_pair.1 hpt
    rw [hR_pair.2] at hm
    have hmul_d : 2 * (Fintype.card (FinPart j) : ℝ) *
        ∫ w, (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 ∂ρ ≤
        2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * s) :=
      mul_le_mul_of_nonneg_left hdiff_L2 (by positivity)
    have hrc_mul := mul_le_mul_of_nonneg_left (show
      1 / (k_p : ℝ) +
        TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.maxUncut σ T) ^ 2) +
        TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.cutMass σ T hT - η) ^ 2) +
        TorusModel.avg d l t_end (fun σ => ∑ x : Fin k_p, (CutSegmentQ26.segWeight σ T hT x) ^ 2) +
        M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j, ∑ x : Fin k_p, (coordSegWeight σ T hT shiftA u i x) ^ 2) +
        M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j, uncutCycleSq σ T shiftA u i) +
        2 * (Fintype.card (FinPart j) : ℝ) *
          ∫ w, (∑ z : TorusModel.X d l, u z * |localY w z - localY_post w z|) ^ 2 ∂ρ +
        2 * ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 ∂ρ ≤
      1 / (k_p : ℝ) +
        TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.maxUncut σ T) ^ 2) +
        TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.cutMass σ T hT - η) ^ 2) +
        TorusModel.avg d l t_end (fun σ => ∑ x : Fin k_p, (CutSegmentQ26.segWeight σ T hT x) ^ 2) +
        M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j, ∑ x : Fin k_p, (coordSegWeight σ T hT shiftA u i x) ^ 2) +
        M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j, uncutCycleSq σ T shiftA u i) +
        2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * s) +
        2 * ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 ∂ρ by
      linarith only [hmul_d]) hrc_nn
    linarith only [hm, hrc_mul]
  -- Step 5: Average `hstep3` over `z₀` and `tb`, using `boxInjAvg_const` and linearity!
  have havg_const : ∀ c : ℝ,
      (1 / (TorusModel.V d l : ℝ)) * ∑ _z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun _ => c) = c := by
    intro c
    have hbi_pos : 0 < (Fintype.card (BoxReconnectQ25.BoxInj d l r_p k_p) : ℝ) :=
      Nat.cast_pos.mpr (BoxReconnectQ25.card_boxInj_pos hr_le hkr)
    have h1 : BoxReconnectQ25.boxInjAvg d l r_p k_p (fun _ => c) = c := by
      unfold BoxReconnectQ25.boxInjAvg
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hbi_pos.ne']
    have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
      simp [TorusModel.X, TorusModel.V, ZMod.card]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]
    field_simp [hV_pos.ne']
  have havg_add : ∀ F₁ F₂ : TorusModel.X d l → BoxReconnectQ25.BoxInj d l r_p k_p → ℝ,
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb => F₁ z₀ tb + F₂ z₀ tb) =
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb => F₁ z₀ tb) +
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb => F₂ z₀ tb) := by
    intro F₁ F₂
    simp_rw [BoxReconnectQ25.boxInjAvg, Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_add_distrib, mul_add]
  have havg_mul : ∀ (c : ℝ) (F : TorusModel.X d l → BoxReconnectQ25.BoxInj d l r_p k_p → ℝ),
      (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb => c * F z₀ tb) =
      c * ((1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb => F z₀ tb)) := by
    intro c F
    simp_rw [BoxReconnectQ25.boxInjAvg, ← Finset.mul_sum]
    ring
  have hstep3_avg : (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
          ∫ w, unifK k_p (fun τ =>
            (multiArcDev (endp w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
              (BoxReconnectQ25.shiftedCut_injective tb z₀) τ)
              shiftA (fun z => u z * localY_post w z) η μ) ^ 2) ∂ρ) ≤
      (1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 +
      rewireConst j G M * (
        1 / (k_p : ℝ) +
        cutAvg (fun σ tb z₀ => (CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut tb z₀)) ^ 2) +
        cutAvg (fun σ tb z₀ => (CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut tb z₀) (BoxReconnectQ25.shiftedCut_injective tb z₀) - η) ^ 2) +
        cutAvg (fun σ tb z₀ => ∑ x : Fin k_p, (CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut tb z₀)
          (BoxReconnectQ25.shiftedCut_injective tb z₀) x) ^ 2) +
        M ^ 2 * cutAvg (fun σ tb z₀ => ∑ i : Fin j, ∑ x : Fin k_p,
          (coordSegWeight σ (BoxReconnectQ25.shiftedCut tb z₀) (BoxReconnectQ25.shiftedCut_injective tb z₀)
            shiftA u i x) ^ 2) +
        M ^ 2 * cutAvg (fun σ tb z₀ => ∑ i : Fin j,
          uncutCycleSq σ (BoxReconnectQ25.shiftedCut tb z₀) shiftA u i) +
        2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * s) +
        2 * (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
            ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp w) (BoxReconnectQ25.shiftedCut tb z₀)
              (BoxReconnectQ25.shiftedCut_injective tb z₀) shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 ∂ρ)) := by
    have hmono : (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
          ∫ w, unifK k_p (fun τ =>
            (multiArcDev (endp w * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut tb z₀)
              (BoxReconnectQ25.shiftedCut_injective tb z₀) τ)
              shiftA (fun z => u z * localY_post w z) η μ) ^ 2) ∂ρ) ≤
        (1 / (TorusModel.V d l : ℝ)) * ∑ z₀ : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r_p k_p (fun tb =>
            (1000 * ((j : ℝ) + 1) ^ 2 * (M + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 +
            rewireConst j G M * (
              1 / (k_p : ℝ) +
              TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut tb z₀)) ^ 2) +
              TorusModel.avg d l t_end (fun σ => (CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut tb z₀) (BoxReconnectQ25.shiftedCut_injective tb z₀) - η) ^ 2) +
              TorusModel.avg d l t_end (fun σ => ∑ x : Fin k_p, (CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut tb z₀)
                (BoxReconnectQ25.shiftedCut_injective tb z₀) x) ^ 2) +
              M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j, ∑ x : Fin k_p,
                (coordSegWeight σ (BoxReconnectQ25.shiftedCut tb z₀) (BoxReconnectQ25.shiftedCut_injective tb z₀)
                  shiftA u i x) ^ 2) +
              M ^ 2 * TorusModel.avg d l t_end (fun σ => ∑ i : Fin j,
                uncutCycleSq σ (BoxReconnectQ25.shiftedCut tb z₀) shiftA u i) +
              2 * (Fintype.card (FinPart j) : ℝ) * (M ^ 2 * (r : ℝ) * s) +
              2 * ∑ Pt : FinPart j, ∫ w, (partTotalWeight (endp w) (BoxReconnectQ25.shiftedCut tb z₀)
                (BoxReconnectQ25.shiftedCut_injective tb z₀) shiftA (fun z => u z * localY w z) Pt - μ Pt) ^ 2 ∂ρ)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => ?_) (by positivity)
      unfold BoxReconnectQ25.boxInjAvg
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => hstep3 z₀ tb) (by positivity)
    refine hmono.trans_eq ?_
    rw [havg_add, havg_const, havg_mul]
    congr 1; congr 1
    simp only [havg_add, havg_const, havg_mul, cutAvg]
    ring
  linarith [hstep1, hstep2, hstep3_avg]

end

end TothWeightedMultipleArcs.TimeSplitRewire
