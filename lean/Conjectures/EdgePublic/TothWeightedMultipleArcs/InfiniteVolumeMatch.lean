import Mathlib
import Conjectures.EdgePublic.TothWeightedMultipleArcs.LocalBoxEscape

/-!
  Steps C3a and C3b for `TothWeightedMultipleArcs` (`InfiniteVolumeMatch`):
  1. `local_expectation_torus_eq_inf`: exact expectation match `E_ρ[g(Φ_ρ 0)] = E_μ[g(Φ_μ)]`
     when `t_end = β`, via `LocalBoxCoupling.measure_map_counts_eq`.
  2. `mu_simulBox_eq_zero` & `inf_const_eq_poisson_series`: dyadic mesh convergence on `(Ω, μ)`
     proving both zero probability of simultaneous bells in `boxEdges d R₀` AND the exact Poisson
     series formula for `E_μ[1_{indLocPerm (boxPerm_μ)}]`.
  3. `local_expectation_torus_close_inf_const`: when `Y ≡ 1` and `T l` varies near `β`,
     `|E_ρ[1_{indLocPerm (boxPerm_ρ)}] - E_μ[1_{indLocPerm (boxPerm_μ)}]| ≤ |boxEdges d R₀| * |t_end - β|`.
  4. `inf_box_tendsto_noBox`: as `R₀ → ∞`, `E_μ[gLoc(n₀, R₀)] → E_μ[gNoBox(n₀)]` via the frozen
     statement's `ReflTransGen (step ω)` characterization and dominated convergence.
  5. `inf_noBox_tendsto_target`: as `n₀ → ∞`, `E_μ[gNoBox(n₀)] → ∫ ω, 1_{free ∧ blocks = Pt} * infY ∂μ`
     via pointwise stabilization and dominated convergence.
-/

namespace TothWeightedMultipleArcs.InfiniteVolumeMatch

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open TothWeightedMultipleArcs.MultiArcBound
open TothWeightedMultipleArcs.LocalBoxCoupling
open TothWeightedMultipleArcs.LocalLimitMatch
open TothWeightedMultipleArcs.LocalBoxEscape
open TothWeightedMultipleArcs.TimeSplitLaw
open scoped BigOperators Classical

noncomputable section

/-- Step C3a (case `t_end = β`): exact torus-to-infinite-volume expectation match for ANY
bounded measurable local observable `g : (boxEdges d R_tot → ℚ → ℕ) → ℝ`. -/
theorem local_expectation_torus_eq_inf {d l R_tot : ℕ} (hfit : 2 * R_tot + 1 ≤ l + 2)
    {β : ℝ} (hβ : 0 < β)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hBells_rng : ∀ ed ω, ∀ u ∈ bells ed ω, 0 < u ∧ u ≤ β)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (hPoiss_μ : ∀ (n : ℕ) (edge : Fin n → LatE d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / ((k i).factorial : ℝ)))
    (g : (boxEdges d R_tot → ℚ → ℕ) → ℝ) (hg_meas : Measurable g) :
    let Φ_ρ : W0 → (boxEdges d R_tot → ℚ → ℕ) := fun w ed q =>
      ((Finset.range (N w)).filter (fun k => e w k = shiftEdge 0 ed.1 ∧ t w k ∈ Set.Ioc 0 (q : ℝ))).card
    let Φ_μ : Ω → (boxEdges d R_tot → ℚ → ℕ) := fun ω ed q =>
      ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card
    ∫ w, g (Φ_ρ w) ∂ρ = ∫ ω, g (Φ_μ ω) ∂μ := by
  intro Φ_ρ Φ_μ
  let C₁ : boxEdges d R_tot → ℝ → ℝ → W0 → ℕ := fun ed a b w =>
    ((Finset.range (N w)).filter (fun k => e w k = shiftEdge 0 ed.1 ∧ t w k ∈ Set.Ioc a b)).card
  let C₂ : boxEdges d R_tot → ℝ → ℝ → Ω → ℕ := fun ed a b ω =>
    ((bells ed.1 ω).filter (fun u => a < u ∧ u ≤ b)).card
  have hC₁_m : ∀ ed a b, Measurable (C₁ ed a b) := fun ed a b => by
    have hm := hMeas (shiftEdge 0 ed.1) (Set.Ioc a b) measurableSet_Ioc
    convert hm using 1
    funext w; dsimp only [C₁]; congr 1; ext r; simp
  have hC₂_m : ∀ ed a b, Measurable (C₂ ed a b) := fun ed a b => hCount_meas ed.1 a b
  have hlaw : Measure.map Φ_ρ ρ = Measure.map Φ_μ μ :=
    measure_map_counts_eq hβ ρ C₁ hC₁_m
      (fun ed q w hq => by
        dsimp only [C₁]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨_, h1, h2⟩; linarith)
      (fun ed q w hq => by
        dsimp only [C₁]; congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3, (hOrd w k h1).2.1⟩,
          fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, le_trans h4 hq⟩⟩)
      (fun ed s m t' w hsm hmt => by
        dsimp only [C₁]
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_union, Set.mem_Ioc]
          constructor
          · rintro ⟨hk, hke, hks, hkt⟩
            by_cases hkm : t w k ≤ m
            · exact Or.inl ⟨hk, hke, hks, hkm⟩
            · exact Or.inr ⟨hk, hke, not_le.mp hkm, hkt⟩
          · rintro (⟨hk, hke, hks, hkm⟩ | ⟨hk, hke, hkm, hkt⟩)
            · exact ⟨hk, hke, hks, le_trans hkm hmt⟩
            · exact ⟨hk, hke, lt_of_le_of_lt hsm hkm, hkt⟩
        · rw [Finset.disjoint_left]; intro k h1 h2
          linarith [(Finset.mem_filter.mp h1).2.2.2, (Finset.mem_filter.mp h2).2.2.1])
      (fun n ed s t' k hst hdisj => by
        have h1 := hPoiss n (fun i => shiftEdge 0 (ed i).1) (fun i => Set.Ioc (s i) (t' i)) k
          (fun i => ⟨measurableSet_Ioc, fun x hx => ⟨lt_of_le_of_lt (hst i).1 hx.1, le_trans hx.2 (hst i).2.2⟩⟩)
          (fun i j hij heq => by
            have hed : ed i = ed j := Subtype.ext (shiftEdge_injOn_boxEdges hfit 0 (ed i).2 (ed j).2 heq)
            rw [Set.disjoint_left]; intro x hx1 hx2
            rcases hdisj i j hij hed with h | h <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2])
        have h1' : (ρ {w | ∀ i, C₁ (ed i) (s i) (t' i) w = k i}).toReal =
            ∏ i, let v := (volume (Set.Ioc (s i) (t' i))).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ) := by
          convert h1 using 3
          ext w; simp only [Set.mem_setOf_eq, C₁]
          exact forall_congr' fun i => iff_of_eq (by congr 2; ext r; simp)
        refine h1'.trans (Finset.prod_congr rfl fun i _ => ?_)
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hst i).2.1.le)])
      μ C₂ hC₂_m
      (fun ed q ω hq => by
        dsimp only [C₂]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨h1, h2⟩; linarith)
      (fun ed q ω hq => by
        dsimp only [C₂]; congr 1; ext u
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hu, h1, _⟩ => ⟨hu, h1, (hBells_rng ed.1 ω u hu).2⟩,
          fun ⟨hu, h1, h2⟩ => ⟨hu, h1, le_trans h2 hq⟩⟩)
      (fun ed s m t' ω hsm hmt => by
        dsimp only [C₂]
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hu, h1, h2⟩
            by_cases hum : u ≤ m
            · exact Or.inl ⟨hu, h1, hum⟩
            · exact Or.inr ⟨hu, not_le.mp hum, h2⟩
          · rintro (⟨hu, h1, h2⟩ | ⟨hu, h1, h2⟩)
            · exact ⟨hu, h1, le_trans h2 hmt⟩
            · exact ⟨hu, lt_of_le_of_lt hsm h1, h2⟩
        · rw [Finset.disjoint_left]; intro u h1 h2
          linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.1])
      (fun n ed s t' k hst hdisj =>
        hPoiss_μ n (fun i => (ed i).1) s t' k hst
          (fun i j hij heq => hdisj i j hij (Subtype.ext heq)))
  have hΦ₁_m : Measurable Φ_ρ := measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun q => hC₁_m ed 0 (q : ℝ)
  have hΦ₂_m : Measurable Φ_μ := measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun q => hC₂_m ed 0 (q : ℝ)
  have h1 : ∫ y, g y ∂(Measure.map Φ_ρ ρ) = ∫ w, g (Φ_ρ w) ∂ρ :=
    integral_map hΦ₁_m.aemeasurable hg_meas.aestronglyMeasurable
  have h2 : ∫ y, g y ∂(Measure.map Φ_μ μ) = ∫ ω, g (Φ_μ ω) ∂μ :=
    integral_map hΦ₂_m.aemeasurable hg_meas.aestronglyMeasurable
  exact h1.symm.trans (by rw [hlaw]; exact h2)

/-- Event that two distinct edges in `boxEdges d R₀` share a simultaneous bell time on `Ω`. -/
def SimulBox (d R₀ : ℕ) {Ω : Type} (bells : LatE d → Ω → Finset ℝ) : Set Ω :=
  {ω | ∃ ed₁ ∈ boxEdges d R₀, ∃ ed₂ ∈ boxEdges d R₀, ed₁ ≠ ed₂ ∧
    ∃ u : ℝ, u ∈ bells ed₁ ω ∧ u ∈ bells ed₂ ω}

private lemma mem_dyadic_slice_unique {β u : ℝ} {nS : ℕ} (hβ : 0 < β) (hnS : 0 < nS)
    (hu : 0 < u ∧ u ≤ β) :
    ∃! m : Fin nS, (m.val : ℝ) * β / (nS : ℝ) < u ∧ u ≤ ((m.val + 1 : ℕ) : ℝ) * β / (nS : ℝ) := by
  have hnS_r : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hnS
  let y : ℝ := u * (nS : ℝ) / β
  have hy_pos : 0 < y := div_pos (mul_pos hu.1 hnS_r) hβ
  have hy_le : y ≤ (nS : ℝ) := by
    dsimp only [y]; rw [div_le_iff₀ hβ]
    exact (mul_le_mul_of_nonneg_right hu.2 hnS_r.le).trans_eq (mul_comm _ _)
  let c : ℕ := Nat.ceil y
  have hc_pos : 0 < c := Nat.ceil_pos.mpr hy_pos
  have hc_le : c ≤ nS := Nat.ceil_le.mpr hy_le
  let m₀ : Fin nS := ⟨c - 1, by omega⟩
  have hm₀_cast : ((m₀.val + 1 : ℕ) : ℝ) = (c : ℝ) := by
    dsimp only [m₀]; exact_mod_cast Nat.sub_add_cancel hc_pos
  have hm₀_lt : (m₀.val : ℝ) < y := by
    by_contra hge
    have hcle : c ≤ m₀.val := Nat.ceil_le.mpr (not_lt.mp hge)
    dsimp only [m₀] at hcle; omega
  have hm₀_hi : y ≤ (c : ℝ) := Nat.le_ceil y
  refine ⟨m₀, ?_, ?_⟩
  · dsimp only; rw [hm₀_cast]
    constructor
    · rw [div_lt_iff₀ hnS_r]; exact (lt_div_iff₀ hβ).mp hm₀_lt
    · rw [le_div_iff₀ hnS_r]; exact (div_le_iff₀ hβ).mp hm₀_hi
  · rintro m ⟨hmlo, hmhi⟩
    have h1 : (m.val : ℝ) < y := by
      dsimp only [y]; rw [lt_div_iff₀ hβ]; exact (div_lt_iff₀ hnS_r).mp hmlo
    have h2 : y ≤ ((m.val + 1 : ℕ) : ℝ) := by
      dsimp only [y]; rw [div_le_iff₀ hβ]; exact (le_div_iff₀ hnS_r).mp hmhi
    have hc_le1 : c ≤ m.val + 1 := Nat.ceil_le.mpr h2
    have hmlt : m.val < c := by
      by_contra hge
      have : (c : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast not_lt.mp hge
      linarith
    exact Fin.ext (by dsimp only [m₀]; omega)

set_option maxHeartbeats 1600000 in
/-- Dyadic-mesh analysis on `(Ω, μ)` for `boxEdges d R₀`:
1. `μ (SimulBox d R₀ bells) = 0`.
2. For any `q_top : ℚ` with `β ≤ q_top` and `R₀ ≤ R_tot`, `E_μ[1_{indLocPerm (boxPermOfCounts ...)}]`
   equals the exact Poisson series over `boxEdges d R₀` at time `β`! -/
theorem inf_simul_zero_and_const_series {d R₀ R_tot j n₀ : ℕ} (hd : 0 < d) (hR : R₀ ≤ R_tot)
    {β : ℝ} (hβ : 0 < β) {q_top : ℚ} (hβ_le_q : β ≤ (q_top : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hBells_rng : ∀ ed ω, ∀ u ∈ bells ed ω, 0 < u ∧ u ≤ β)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (hPoiss_μ : ∀ (n : ℕ) (edge : Fin n → LatE d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / ((k i).factorial : ℝ)))
    (a : Fin j → LatV d) (Pt : FinPart j) :
    let Φ_μ : Ω → (boxEdges d R_tot → ℚ → ℕ) := fun ω ed q =>
      ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card
    μ (SimulBox d R₀ bells) = 0 ∧
    ∫ ω, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top (Φ_μ ω)) then (1 : ℝ) else 0) ∂μ =
      Real.exp (-((boxEdges d R₀).card : ℝ) * β) *
        ∑' k : ℕ, β ^ k / (k.factorial : ℝ) *
          ∑ f : Fin k → boxEdges d R₀,
            if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
            then (1 : ℝ) else 0 := by
  intro Φ_μ
  set c_nat := (boxEdges d R₀).card
  set c : ℝ := (c_nat : ℝ)
  have hc_pos : 0 < c_nat := by
    dsimp only [c_nat]; rw [card_boxEdges]; positivity
  have hc_rpos : 0 < c := Nat.cast_pos.mpr hc_pos
  let count : LatE d → ℝ → ℝ → Ω → ℕ := fun ed s t' ω =>
    ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card
  -- For each dyadic scale `M`, partition `(0, β]` into `nS = 2^M` slices of width `δ = β / 2^M`:
  let sPt (M : ℕ) (m : ℕ) : ℝ := (m : ℝ) * β / ((2 ^ M : ℕ) : ℝ)
  let GoodM (M : ℕ) : Set Ω :=
    {ω | ∀ m : Fin (2 ^ M), (∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω) ≤ 1}
  have hGoodM_meas : ∀ M, MeasurableSet (GoodM M) := fun M => by
    have heq : GoodM M = ⋂ m : Fin (2 ^ M),
        {ω | (∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω) ≤ 1} := by
      ext ω; simp [GoodM]
    rw [heq]
    refine MeasurableSet.iInter fun m => ?_
    have hm : Measurable (fun ω => ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω) :=
      Finset.measurable_sum Finset.univ fun ed _ => hCount_meas ed.1 _ _
    exact hm (measurableSet_Iic)
  -- Helper: exact probability of any fixed count matrix `K : boxEdges d R₀ × Fin (2^M) → ℕ`:
  have hcell_prob : ∀ (M : ℕ) (K : boxEdges d R₀ × Fin (2 ^ M) → ℕ),
      (μ {ω | ∀ p : boxEdges d R₀ × Fin (2 ^ M),
        count p.1.1 (sPt M p.2.val) (sPt M (p.2.val + 1)) ω = K p}).toReal =
      Real.exp (-c * β) *
        ∏ p : boxEdges d R₀ × Fin (2 ^ M), (β / ((2 ^ M : ℕ) : ℝ)) ^ (K p) / ((K p).factorial : ℝ) := by
    intro M K
    let nS := 2 ^ M
    have hnS_pos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos M)
    let Ntot := Fintype.card (boxEdges d R₀ × Fin nS)
    let eN : Fin Ntot ≃ boxEdges d R₀ × Fin nS := (Fintype.equivFin _).symm
    have h1 := hPoiss_μ Ntot (fun i => (eN i).1.1)
      (fun i => sPt M (eN i).2.val) (fun i => sPt M ((eN i).2.val + 1)) (fun i => K (eN i))
      (fun i => by
        dsimp only [sPt, nS]
        refine ⟨by positivity, ?_, ?_⟩
        · apply div_lt_div_of_pos_right _ hnS_pos
          have : ((eN i).2.val : ℝ) < (((eN i).2.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
          exact mul_lt_mul_of_pos_right this hβ
        · rw [div_le_iff₀ hnS_pos]
          have : (((eN i).2.val + 1 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast (eN i).2.isLt
          nlinarith)
      (fun i j hij heq => by
        have hed : (eN i).1 = (eN j).1 := Subtype.ext heq
        have hne : (eN i).2 ≠ (eN j).2 := fun h => hij (eN.injective (Prod.ext hed h))
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · left; dsimp only [sPt, nS]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hβ.le) hnS_pos.le
        · right; dsimp only [sPt, nS]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hβ.le) hnS_pos.le)
    have hset : {ω | ∀ i : Fin Ntot, count (eN i).1.1 (sPt M (eN i).2.val) (sPt M ((eN i).2.val + 1)) ω = K (eN i)} =
        {ω | ∀ p : boxEdges d R₀ × Fin (2 ^ M), count p.1.1 (sPt M p.2.val) (sPt M (p.2.val + 1)) ω = K p} := by
      ext ω; simp only [Set.mem_setOf_eq]
      exact ⟨fun h x => by simpa using h (eN.symm x), fun h i => h (eN i)⟩
    rw [hset] at h1
    rw [h1]
    rw [Fintype.prod_equiv eN _ (fun p : boxEdges d R₀ × Fin nS =>
      Real.exp (-(sPt M (p.2.val + 1) - sPt M p.2.val)) *
        (sPt M (p.2.val + 1) - sPt M p.2.val) ^ (K p) / ((K p).factorial : ℝ)) (fun _ => rfl)]
    have hwidth : ∀ m : ℕ, sPt M (m + 1) - sPt M m = β / (nS : ℝ) := fun m => by
      dsimp only [sPt, nS]; push_cast; ring
    simp_rw [hwidth, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [c, c_nat, nS]
    push_cast
    field_simp [hnS_pos.ne']
  -- Step 1: Bound `μ (GoodM M)ᶜ ≤ (c * β)^2 / 2^M`!
  have hGoodM_compl : ∀ M : ℕ, (μ (GoodM M)ᶜ).toReal ≤ (c * β) ^ 2 / ((2 ^ M : ℕ) : ℝ) := by
    intro M
    set nS := 2 ^ M
    have hnS_pos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos M)
    let BadSlice (m : Fin nS) : Set Ω :=
      {ω | 1 < ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω}
    have hBad_meas : ∀ m : Fin nS, MeasurableSet (BadSlice m) := fun m => by
      have hm : Measurable (fun ω => ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω) :=
        Finset.measurable_sum Finset.univ fun ed _ => hCount_meas ed.1 _ _
      exact hm measurableSet_Ioi
    have hsub : (GoodM M)ᶜ ⊆ ⋃ m : Fin nS, BadSlice m := by
      intro ω hω
      simp only [GoodM, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hω
      rcases hω with ⟨m, hm⟩
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
    have hslice_prob : ∀ m : Fin nS, (μ (BadSlice m)).toReal ≤ (c * β / (nS : ℝ)) ^ 2 := by
      intro m
      -- Complement `(BadSlice m)ᶜ` is the disjoint union of `0` events (`S0`) and single-edge `1` events (`S1 ed₀`):
      let S0 : Set Ω := {ω | ∀ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0}
      let S1 (ed₀ : boxEdges d R₀) : Set Ω :=
        {ω | ∀ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = if ed = ed₀ then 1 else 0}
      have hS0_m : MeasurableSet S0 := by
        have : S0 = ⋂ ed : boxEdges d R₀, {ω | count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0} := by ext ω; simp [S0]
        rw [this]; exact MeasurableSet.iInter fun ed => hCount_meas ed.1 _ _ (measurableSet_singleton _)
      have hS1_m : ∀ ed₀, MeasurableSet (S1 ed₀) := fun ed₀ => by
        have : S1 ed₀ = ⋂ ed : boxEdges d R₀,
            {ω | count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = if ed = ed₀ then 1 else 0} := by ext ω; simp [S1]
        rw [this]; exact MeasurableSet.iInter fun ed => hCount_meas ed.1 _ _ (measurableSet_singleton _)
      have hcompl_eq : (BadSlice m)ᶜ = S0 ∪ ⋃ ed₀ : boxEdges d R₀, S1 ed₀ := by
        ext ω
        simp only [BadSlice, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt, Set.mem_union, Set.mem_iUnion, S0, S1]
        constructor
        · intro hle
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · left; intro ed
            have := Finset.sum_eq_zero_iff.mp h0 ed (Finset.mem_univ ed)
            exact this
          · right
            have hex : ∃ ed₀ : boxEdges d R₀, count ed₀.1 (sPt M m.val) (sPt M (m.val + 1)) ω ≠ 0 := by
              by_contra hall
              have h0 : ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0 :=
                Finset.sum_eq_zero fun ed _ => by by_contra hne; exact hall ⟨ed, hne⟩
              omega
            rcases hex with ⟨ed₀, hed₀⟩
            refine ⟨ed₀, fun ed => ?_⟩
            have hsplit := Finset.add_sum_erase Finset.univ
              (fun x : boxEdges d R₀ => count x.1 (sPt M m.val) (sPt M (m.val + 1)) ω) (Finset.mem_univ ed₀)
            rw [h1] at hsplit
            have hed₀_1 : count ed₀.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 1 := by omega
            have hrest_0 : ∑ x ∈ Finset.univ.erase ed₀, count x.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0 := by omega
            by_cases he : ed = ed₀
            · subst he; rw [ite_eq_left rfl, hed₀_1]
            · rw [ite_eq_right he]
              exact Finset.sum_eq_zero_iff.mp hrest_0 ed (Finset.mem_erase.mpr ⟨he, Finset.mem_univ ed⟩)
        · rintro (h0 | ⟨ed₀, h1⟩)
          · have : ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0 :=
              Finset.sum_eq_zero fun ed _ => h0 ed
            omega
          · have : ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 1 := by
              simp_rw [h1]; simp
            omega
      have hprob_slice : ∀ k : boxEdges d R₀ → ℕ,
          (μ {ω | ∀ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = k ed}).toReal =
          Real.exp (-c * (β / (nS : ℝ))) * ∏ ed : boxEdges d R₀, (β / (nS : ℝ)) ^ (k ed) / ((k ed).factorial : ℝ) := by
        intro k
        let eC : Fin c_nat ≃ boxEdges d R₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
        have h1 := hPoiss_μ c_nat (fun i => (eC i).1) (fun _ => sPt M m.val) (fun _ => sPt M (m.val + 1))
          (fun i => k (eC i))
          (fun _ => by
            dsimp only [sPt, nS]
            refine ⟨by positivity, div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) hβ) hnS_pos, ?_⟩
            rw [div_le_iff₀ hnS_pos]
            have hle : ((m.val + 1 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast m.isLt
            nlinarith)
          (fun i j hij heq => absurd (eC.injective (Subtype.ext heq)) hij)
        have hset : {ω | ∀ i : Fin c_nat, count (eC i).1 (sPt M m.val) (sPt M (m.val + 1)) ω = k (eC i)} =
            {ω | ∀ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = k ed} := by
          ext ω; simp only [Set.mem_setOf_eq]
          exact ⟨fun h x => by simpa using h (eC.symm x), fun h i => h (eC i)⟩
        rw [hset] at h1; rw [h1]
        rw [Fintype.prod_equiv eC _ (fun ed : boxEdges d R₀ =>
          Real.exp (-(sPt M (m.val + 1) - sPt M m.val)) *
            (sPt M (m.val + 1) - sPt M m.val) ^ (k ed) / ((k ed).factorial : ℝ)) (fun _ => rfl)]
        have hw : sPt M (m.val + 1) - sPt M m.val = β / (nS : ℝ) := by dsimp only [sPt, nS]; push_cast; ring
        simp_rw [hw, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        congr 1; rw [← Real.exp_nat_mul]; congr 1; dsimp only [c, c_nat]; ring
      have hS0_p : (μ S0).toReal = Real.exp (-c * (β / (nS : ℝ))) := by
        have h := hprob_slice (fun _ => 0)
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_const_one, mul_one] at h
        exact h
      have hS1_p : ∀ ed₀ : boxEdges d R₀, (μ (S1 ed₀)).toReal = Real.exp (-c * (β / (nS : ℝ))) * (β / (nS : ℝ)) := by
        intro ed₀
        have h := hprob_slice (fun ed => if ed = ed₀ then 1 else 0)
        rw [h]; congr 1
        rw [Finset.prod_eq_single ed₀]
        · simp
        · intro ed _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ ed₀) h
      have hdisj_S1 : Pairwise (Function.onFun Disjoint S1) := by
        intro a b hab; rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
        have h1 := ha a; have h2 := hb a; simp [hab] at h1 h2; omega
      have hdisj_01 : Disjoint S0 (⋃ ed₀ : boxEdges d R₀, S1 ed₀) := by
        rw [Set.disjoint_left]; intro ω h0 h1
        rcases Set.mem_iUnion.mp h1 with ⟨ed₀, hed₀⟩
        have a := h0 ed₀; have b := hed₀ ed₀; simp at b; omega
      have hμ_compl : (μ (BadSlice m)ᶜ).toReal =
          Real.exp (-c * (β / (nS : ℝ))) * (1 + c * (β / (nS : ℝ))) := by
        rw [hcompl_eq, measure_union hdisj_01 (MeasurableSet.iUnion hS1_m),
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
          measure_iUnion hdisj_S1 hS1_m,
          tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _), hS0_p]
        simp_rw [hS1_p, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        dsimp only [c, c_nat]; ring
      have hprob_add : (μ (BadSlice m)).toReal + (μ (BadSlice m)ᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
          measure_add_measure_compl (hBad_meas m), measure_univ, ENNReal.toReal_one]
      have hbad_eq : (μ (BadSlice m)).toReal = 1 - Real.exp (-c * (β / (nS : ℝ))) * (1 + c * (β / (nS : ℝ))) := by
        linarith
      rw [hbad_eq]
      set x := c * β / (nS : ℝ)
      have hx_eq : c * (β / (nS : ℝ)) = x := by dsimp only [x]; ring
      rw [show -c * (β / (nS : ℝ)) = -x by dsimp only [x]; ring, hx_eq]
      have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
      have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hmul : (1 - x) * (1 + x) ≤ Real.exp (-x) * (1 + x) :=
        mul_le_mul_of_nonneg_right hexp (by linarith)
      nlinarith
    have hμ_le : μ (GoodM M)ᶜ ≤ ∑ m : Fin nS, μ (BadSlice m) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le μ BadSlice)
    have htoReal : (μ (GoodM M)ᶜ).toReal ≤ ∑ m : Fin nS, (μ (BadSlice m)).toReal := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _) hμ_le
    calc (μ (GoodM M)ᶜ).toReal
        ≤ ∑ _m : Fin nS, (c * β / (nS : ℝ)) ^ 2 := htoReal.trans (Finset.sum_le_sum fun m _ => hslice_prob m)
      _ = (nS : ℝ) * (c * β / (nS : ℝ)) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (c * β) ^ 2 / (nS : ℝ) := by field_simp [hnS_pos.ne']
  -- Step 2: Prove `μ (SimulBox d R₀ bells) = 0`!
  have hSimul_zero : μ (SimulBox d R₀ bells) = 0 := by
    have hsub_all : ∀ M : ℕ, SimulBox d R₀ bells ⊆ (GoodM M)ᶜ := by
      intro M ω ⟨ed₁, hed₁, ed₂, hed₂, hne, u, hu1, hu2⟩
      simp only [GoodM, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le]
      have hu_rng := hBells_rng ed₁ ω u hu1
      obtain ⟨m, hm, _⟩ := mem_dyadic_slice_unique hβ (Nat.two_pow_pos M) hu_rng
      refine ⟨m, ?_⟩
      have h1 : 1 ≤ count ed₁ (sPt M m.val) (sPt M (m.val + 1)) ω :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu1, by simpa [sPt] using hm⟩⟩
      have h2 : 1 ≤ count ed₂ (sPt M m.val) (sPt M (m.val + 1)) ω :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu2, by simpa [sPt] using hm⟩⟩
      have hpair : ({⟨ed₁, hed₁⟩, ⟨ed₂, hed₂⟩} : Finset (boxEdges d R₀)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_ge := Finset.sum_le_sum_of_subset (f := fun ed : boxEdges d R₀ =>
        count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω) hpair
      rw [Finset.sum_pair (fun h => hne (congrArg Subtype.val h))] at hsum_ge
      dsimp only at hsum_ge
      omega
    have hle_zero : (μ (SimulBox d R₀ bells)).toReal ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (show Filter.Tendsto (fun M : ℕ => (c * β) ^ 2 / ((2 ^ M : ℕ) : ℝ)) Filter.atTop (nhds 0) from ?_)
        (fun M => (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hsub_all M))).trans (hGoodM_compl M))
      have h2 : Filter.Tendsto (fun M : ℕ => ((2 ^ M : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_mono (fun M => ?_) tendsto_natCast_atTop_atTop
        exact_mod_cast Nat.lt_two_pow_self.le
      exact tendsto_const_nhds.div_atTop h2
    have hto0 : (μ (SimulBox d R₀ bells)).toReal = 0 := le_antisymm hle_zero ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hto0 |>.resolve_right (measure_ne_top μ _)
  refine ⟨hSimul_zero, ?_⟩
  -- Step 3: Dyadic slice permutation `slicePermM M ω` on `(Ω, μ)` and exact integral formula on `GoodM M`:
  let slicePermM (M : ℕ) (ω : Ω) : Equiv.Perm (LatV d) :=
    let sliceSwap (m : ℕ) : Equiv.Perm (LatV d) :=
      let active : Finset (boxEdges d R₀) :=
        Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω)
      if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1
    ((List.range (2 ^ M)).map sliceSwap).reverse.prod
  let fM (M : ℕ) (ω : Ω) : ℝ :=
    if ω ∈ GoodM M ∧ indLocPerm n₀ a Pt (slicePermM M ω) then (1 : ℝ) else 0
  let fLim (ω : Ω) : ℝ :=
    if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top (Φ_μ ω)) then (1 : ℝ) else 0
  -- Exact integral of `fM M` via disjoint cell decomposition over `(k, I, g)`!
  have hfM_int : ∀ M : ℕ,
      Integrable (fM M) μ ∧
      ∫ ω, fM M ω ∂μ =
        Real.exp (-c * β) * ∑ k ∈ Finset.range (2 ^ M + 1),
          ((Nat.choose (2 ^ M) k : ℝ) / ((2 ^ M : ℕ) : ℝ) ^ k) * β ^ k *
            ∑ f : Fin k → boxEdges d R₀,
              if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
              then (1 : ℝ) else 0 := by
    intro M
    set nS := 2 ^ M
    have hnS_pos : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos M)
    -- Index all valid `GoodM M` configurations by `(k : Fin (nS + 1), I : {I : Finset (Fin nS) // I.card = k.val}, f : Fin k.val → boxEdges d R₀)`:
    let Cfg := Σ (k : Fin (nS + 1)), {I : Finset (Fin nS) // I.card = k.val} × (Fin k.val → boxEdges d R₀)
    let K_of (cfg : Cfg) : boxEdges d R₀ × Fin nS → ℕ := fun ⟨ed, m⟩ =>
      if hm : m ∈ cfg.2.1.1 then
        if ed = cfg.2.2 ((cfg.2.1.1.orderIsoOfFin cfg.2.1.2).symm ⟨m, hm⟩) then 1 else 0
      else 0
    let Cell (cfg : Cfg) : Set Ω :=
      {ω | ∀ p : boxEdges d R₀ × Fin nS, count p.1.1 (sPt M p.2.val) (sPt M (p.2.val + 1)) ω = K_of cfg p}
    have hCell_meas : ∀ cfg : Cfg, MeasurableSet (Cell cfg) := fun cfg => by
      have : Cell cfg = ⋂ p : boxEdges d R₀ × Fin nS,
          {ω | count p.1.1 (sPt M p.2.val) (sPt M (p.2.val + 1)) ω = K_of cfg p} := by ext ω; simp [Cell]
      rw [this]; exact MeasurableSet.iInter fun p => hCount_meas p.1.1 _ _ (measurableSet_singleton _)
    have hCell_prob : ∀ cfg : Cfg, (μ (Cell cfg)).toReal = Real.exp (-c * β) * (β / (nS : ℝ)) ^ cfg.1.val := by
      intro cfg
      rw [hcell_prob M (K_of cfg)]
      congr 1
      have hprod_split : (∏ p : boxEdges d R₀ × Fin nS,
            (β / (nS : ℝ)) ^ (K_of cfg p) / ((K_of cfg p).factorial : ℝ)) =
          ∏ m : Fin nS, ∏ ed : boxEdges d R₀,
            (β / (nS : ℝ)) ^ (K_of cfg (ed, m)) / ((K_of cfg (ed, m)).factorial : ℝ) := by
        rw [Fintype.prod_prod_type_right]
      rw [hprod_split]
      have hper_m : ∀ m : Fin nS,
          (∏ ed : boxEdges d R₀, (β / (nS : ℝ)) ^ (K_of cfg (ed, m)) / ((K_of cfg (ed, m)).factorial : ℝ)) =
          if m ∈ cfg.2.1.1 then β / (nS : ℝ) else 1 := by
        intro m
        by_cases hm : m ∈ cfg.2.1.1
        · rw [ite_eq_left hm]
          set ed₀ := cfg.2.2 ((cfg.2.1.1.orderIsoOfFin cfg.2.1.2).symm ⟨m, hm⟩)
          rw [Finset.prod_eq_single ed₀]
          · dsimp only [K_of]; rw [dite_eq_left hm, ite_eq_left rfl]; simp
          · intro ed _ hne; dsimp only [K_of]; rw [dite_eq_left hm, ite_eq_right hne]; simp
          · intro h; exact absurd (Finset.mem_univ ed₀) h
        · rw [ite_eq_right hm]
          refine Finset.prod_eq_one fun ed _ => ?_
          dsimp only [K_of]; rw [dite_eq_right hm]; simp
      simp_rw [hper_m, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ.filter (fun m : Fin nS => m ∈ cfg.2.1.1)).card = cfg.1.val := by
        convert cfg.2.1.2; ext m; simp
      rw [hfilt]
    -- On `Cell cfg`, `slicePermM M ω = ((List.finRange cfg.1.val).map (fun i => latSwap (cfg.2.2 i).1)).reverse.prod`!
    have hCell_perm : ∀ cfg : Cfg, ∀ ω ∈ Cell cfg,
        slicePermM M ω = ((List.finRange cfg.1.val).map (fun i => latSwap (cfg.2.2 i).1)).reverse.prod := by
      intro cfg ω hω
      dsimp only [slicePermM]
      -- Compute `sliceSwap m` on `Cell cfg`:
      have hsw : ∀ (m : ℕ) (hm_lt : m < nS),
          (let active : Finset (boxEdges d R₀) :=
            Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω)
           if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1) =
          if hm : (⟨m, hm_lt⟩ : Fin nS) ∈ cfg.2.1.1 then
            latSwap (cfg.2.2 ((cfg.2.1.1.orderIsoOfFin cfg.2.1.2).symm ⟨⟨m, hm_lt⟩, hm⟩)).1
          else 1 := by
        intro m hm_lt
        by_cases hm : (⟨m, hm_lt⟩ : Fin nS) ∈ cfg.2.1.1
        · rw [dite_eq_left hm]
          set ed₀ := cfg.2.2 ((cfg.2.1.1.orderIsoOfFin cfg.2.1.2).symm ⟨⟨m, hm_lt⟩, hm⟩)
          have hact : Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω) = {ed₀} := by
            ext ed
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hcnt := hω (ed, ⟨m, hm_lt⟩)
            dsimp only [K_of] at hcnt
            rw [dite_eq_left hm] at hcnt
            rw [hcnt]
            by_cases he : ed = ed₀
            · subst he; simp [ed₀]
            · simp [ed₀, he]
          dsimp only
          rw [hact, dite_eq_left (Finset.card_singleton ed₀)]
          have hch : (Finset.card_eq_one.mp (Finset.card_singleton ed₀)).choose = ed₀ :=
            Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton ed₀)).choose_spec.symm
          rw [hch]
        · rw [dite_eq_right hm]
          have hact : Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro ed _
            have hcnt := hω (ed, ⟨m, hm_lt⟩); dsimp only [K_of] at hcnt; rw [dite_eq_right hm] at hcnt
            omega
          have hcard0 : (Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω)).card ≠ 1 := by
            rw [hact, Finset.card_empty]; decide
          dsimp only; rw [dite_eq_right hcard0]
      -- Induction on `r ≤ nS` (identical to `hprod_k` in `LocalLimitMatch`):
      let sl : Fin cfg.1.val → Fin nS := fun i => (cfg.2.1.1.orderIsoOfFin cfg.2.1.2 i).1
      have hsl_mono : StrictMono sl := fun i j hij => (cfg.2.1.1.orderIsoOfFin cfg.2.1.2).strictMono hij
      have hprod_r : ∀ r ≤ nS,
          (((List.range r).map (fun m =>
            let active : Finset (boxEdges d R₀) :=
              Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω)
            if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1)).reverse).prod =
          (((List.finRange cfg.1.val).filter (fun i => (sl i).val < r)).map (fun i => latSwap (cfg.2.2 i).1)).reverse.prod := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
            List.prod_append, List.prod_singleton, ih (by omega), hsw r (by omega)]
          by_cases hm : (⟨r, by omega⟩ : Fin nS) ∈ cfg.2.1.1
          · rw [dite_eq_left hm]
            set i₀ := (cfg.2.1.1.orderIsoOfFin cfg.2.1.2).symm ⟨⟨r, by omega⟩, hm⟩
            have hi₀ : (sl i₀).val = r := congrArg (fun x => x.1.val)
              ((cfg.2.1.1.orderIsoOfFin cfg.2.1.2).apply_symm_apply ⟨⟨r, by omega⟩, hm⟩)
            have hlt_iff : ∀ i : Fin cfg.1.val, (sl i).val < r ↔ i.val < i₀.val := fun i => by
              constructor
              · intro h; by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
                · rw [Fin.ext heq.symm, hi₀] at h; omega
                · have := hsl_mono (show i₀ < i from hgt); rw [Fin.lt_def, hi₀] at this; omega
              · intro h; have := hsl_mono (show i < i₀ from h); rw [Fin.lt_def, hi₀] at this; exact this
            have hle_iff : ∀ i : Fin cfg.1.val, (sl i).val < r + 1 ↔ i.val < i₀.val + 1 := fun i => by
              constructor
              · intro h; by_contra hge
                have := hsl_mono (show i₀ < i by show i₀.val < i.val; omega); rw [Fin.lt_def, hi₀] at this; omega
              · intro h
                rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
                · exact Nat.lt_succ_of_lt ((hlt_iff i).mpr hlt)
                · rw [Fin.ext heq, hi₀]; omega
            have htake : ∀ t : ℕ, (List.finRange cfg.1.val).filter (fun i : Fin cfg.1.val => decide (i.val < t)) =
                (List.finRange cfg.1.val).take t := fun t => by
              conv_lhs => rw [← List.take_append_drop t (List.finRange cfg.1.val)]
              rw [List.filter_append]
              have ht1 : ((List.finRange cfg.1.val).take t).filter (fun i : Fin cfg.1.val => decide (i.val < t)) =
                  (List.finRange cfg.1.val).take t := by
                refine List.filter_eq_self.mpr fun i hi => ?_
                rw [decide_eq_true_eq]
                rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
                rw [List.getElem_take]; simp only [List.getElem_finRange, Fin.val_cast]
                rw [List.length_take, List.length_finRange] at hidx; omega
              have ht2 : ((List.finRange cfg.1.val).drop t).filter (fun i : Fin cfg.1.val => decide (i.val < t)) = [] := by
                refine List.filter_eq_nil_iff.mpr fun i hi => ?_
                rw [decide_eq_true_eq]
                rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
                rw [List.getElem_drop]; simp only [List.getElem_finRange, Fin.val_cast]; omega
              rw [ht1, ht2, List.append_nil]
            have h1 : (List.finRange cfg.1.val).filter (fun i => (sl i).val < r + 1) =
                (List.finRange cfg.1.val).take (i₀.val + 1) := by
              convert htake (i₀.val + 1) using 2; ext i; simp [hle_iff i]
            have h2 : (List.finRange cfg.1.val).filter (fun i => (sl i).val < r) =
                (List.finRange cfg.1.val).take i₀.val := by
              convert htake i₀.val using 2; ext i; simp [hlt_iff i]
            rw [h1, h2, List.take_succ_eq_append_getElem (by simp [i₀.isLt])]
            simp [List.map_append, List.reverse_append, List.prod_append]
          · rw [dite_eq_right hm, one_mul]
            have hfilt : (List.finRange cfg.1.val).filter (fun i => (sl i).val < r + 1) =
                (List.finRange cfg.1.val).filter (fun i => (sl i).val < r) := by
              refine List.filter_congr fun i _ => ?_
              simp only [decide_eq_decide]
              constructor
              · intro h; by_contra hge
                have heq : sl i = ⟨r, by omega⟩ := Fin.ext (show (sl i).val = r by omega)
                exact hm (heq ▸ (cfg.2.1.1.orderIsoOfFin cfg.2.1.2 i).2)
              · intro h; omega
            rw [hfilt]
      have hall := hprod_r nS le_rfl
      have hfilt_all : (List.finRange cfg.1.val).filter (fun i => (sl i).val < nS) = List.finRange cfg.1.val :=
        List.filter_eq_self.mpr fun i _ => by simp [(sl i).isLt]
      rw [hfilt_all] at hall
      exact hall
    -- Disjoint union of `Cell cfg` covers `GoodM M`!
    have hCell_disj : Pairwise (Function.onFun Disjoint Cell) := by
      intro c₁ c₂ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      apply hne
      have hKeq : K_of c₁ = K_of c₂ := funext fun p => (h1 p).symm.trans (h2 p)
      have hIeq : c₁.2.1.1 = c₂.2.1.1 := by
        ext m; constructor
        · intro hm
          set ed₀ := c₁.2.2 ((c₁.2.1.1.orderIsoOfFin c₁.2.1.2).symm ⟨m, hm⟩)
          have := congrFun hKeq (ed₀, m)
          dsimp only [K_of] at this; rw [dite_eq_left hm, ite_eq_left rfl] at this
          by_contra hnot; rw [dite_eq_right hnot] at this; omega
        · intro hm
          set ed₀ := c₂.2.2 ((c₂.2.1.1.orderIsoOfFin c₂.2.1.2).symm ⟨m, hm⟩)
          have := congrFun hKeq (ed₀, m)
          dsimp only [K_of] at this; rw [dite_eq_left hm, ite_eq_left rfl] at this
          by_contra hnot; rw [dite_eq_right hnot] at this; omega
      have hkeq : c₁.1 = c₂.1 := Fin.ext (by rw [← c₁.2.1.2, ← c₂.2.1.2, hIeq])
      rcases c₁ with ⟨k₁, ⟨I₁, hI₁⟩, f₁⟩
      rcases c₂ with ⟨k₂, ⟨I₂, hI₂⟩, f₂⟩
      dsimp only at hkeq hIeq; subst hkeq; subst hIeq
      congr 1; refine Prod.ext rfl (funext fun i => ?_)
      set m := (I₁.orderIsoOfFin hI₁ i).1
      have hm : m ∈ I₁ := (I₁.orderIsoOfFin hI₁ i).2
      have hsym : (I₁.orderIsoOfFin hI₁).symm ⟨m, hm⟩ = i :=
        (I₁.orderIsoOfFin hI₁).symm_apply_apply i
      have := congrFun hKeq (f₁ i, m)
      dsimp only [K_of] at this
      rw [dite_eq_left hm, dite_eq_left hm, hsym, ite_eq_left rfl] at this
      by_contra hne_f; rw [ite_eq_right hne_f] at this; omega
    have hGood_cover : GoodM M = ⋃ cfg : Cfg, Cell cfg := by
      ext ω
      simp only [Set.mem_iUnion, Cell, Set.mem_setOf_eq]
      constructor
      · intro hω
        let I : Finset (Fin nS) := Finset.univ.filter (fun m : Fin nS =>
          (∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω) = 1)
        have hI_le : I.card ≤ nS := (Finset.card_le_univ I).trans_eq (Fintype.card_fin nS)
        let k : Fin (nS + 1) := ⟨I.card, Nat.lt_succ_of_le hI_le⟩
        have hex_ed : ∀ m ∈ I, ∃ ed₀ : boxEdges d R₀,
            ∀ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = if ed = ed₀ then 1 else 0 := by
          intro m hm
          have hsum1 : ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 1 :=
            (Finset.mem_filter.mp hm).2
          have hex : ∃ ed₀ : boxEdges d R₀, count ed₀.1 (sPt M m.val) (sPt M (m.val + 1)) ω ≠ 0 := by
            by_contra hall
            have h0 : ∑ ed : boxEdges d R₀, count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0 :=
              Finset.sum_eq_zero fun ed _ => by by_contra hne; exact hall ⟨ed, hne⟩
            omega
          rcases hex with ⟨ed₀, hed₀⟩
          refine ⟨ed₀, fun ed => ?_⟩
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun x : boxEdges d R₀ => count x.1 (sPt M m.val) (sPt M (m.val + 1)) ω) (Finset.mem_univ ed₀)
          rw [hsum1] at hsplit
          have hed₀_1 : count ed₀.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 1 := by omega
          have hrest_0 : ∑ x ∈ Finset.univ.erase ed₀, count x.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0 := by omega
          by_cases he : ed = ed₀
          · subst he; rw [ite_eq_left rfl, hed₀_1]
          · rw [ite_eq_right he]
            exact Finset.sum_eq_zero_iff.mp hrest_0 ed (Finset.mem_erase.mpr ⟨he, Finset.mem_univ ed⟩)
        let g : ↥I → boxEdges d R₀ := fun p => (hex_ed p.1 p.2).choose
        let f : Fin k.val → boxEdges d R₀ := fun i => g (I.orderIsoOfFin (rfl : I.card = k.val) i)
        refine ⟨⟨k, ⟨I, rfl⟩, f⟩, fun ⟨ed, m⟩ => ?_⟩
        dsimp only [K_of]
        by_cases hm : m ∈ I
        · rw [dite_eq_left hm]
          have hspec := (hex_ed m hm).choose_spec ed
          have happly : ∀ (eI : Fin k.val ≃o ↥I), g (eI (eI.symm ⟨m, hm⟩)) = (hex_ed m hm).choose :=
            fun eI => by rw [eI.apply_symm_apply]
          have hch_eq : f ((I.orderIsoOfFin (rfl : I.card = k.val)).symm ⟨m, hm⟩) = (hex_ed m hm).choose :=
            happly (I.orderIsoOfFin (rfl : I.card = k.val))
          rw [hspec]
          by_cases he : ed = (hex_ed m hm).choose
          · rw [ite_eq_left he, ite_eq_left (he.trans hch_eq.symm)]
          · rw [ite_eq_right he, ite_eq_right (fun h => he (h.trans hch_eq))]
        · rw [dite_eq_right hm]
          have hle1 := hω m
          have hne1 : ∑ x : boxEdges d R₀, count x.1 (sPt M m.val) (sPt M (m.val + 1)) ω ≠ 1 := fun h =>
            hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h0 : ∑ x : boxEdges d R₀, count x.1 (sPt M m.val) (sPt M (m.val + 1)) ω = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp h0 ed (Finset.mem_univ ed)
      · rintro ⟨cfg, hω⟩ m
        simp_rw [fun ed => hω (ed, m)]
        dsimp only [K_of]
        by_cases hm : m ∈ cfg.2.1.1
        · simp [hm]
        · simp [hm]
    -- Now express `fM M` as a finite sum of indicator functions of `Cell cfg`!
    let GoodCfg : Finset Cfg := Finset.univ.filter (fun cfg : Cfg =>
      indLocPerm n₀ a Pt (((List.finRange cfg.1.val).map (fun i => latSwap (cfg.2.2 i).1)).reverse.prod))
    have hfM_eq' : fM M = fun ω => ∑ cfg ∈ GoodCfg, (Cell cfg).indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      dsimp only [fM]
      by_cases hG : ω ∈ GoodM M
      · have hG' := hGood_cover ▸ hG
        rcases Set.mem_iUnion.mp hG' with ⟨cfg₀, hcfg₀⟩
        have hperm := hCell_perm cfg₀ ω hcfg₀
        have hzero_other : ∀ cfg : Cfg, cfg ≠ cfg₀ → (Cell cfg).indicator (fun _ => (1 : ℝ)) ω = 0 :=
          fun cfg hne => Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hCell_disj hne) h hcfg₀) _
        by_cases hp : indLocPerm n₀ a Pt (slicePermM M ω)
        · have hmem : cfg₀ ∈ GoodCfg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperm ▸ hp⟩
          rw [ite_eq_left ⟨hG, hp⟩, Finset.sum_eq_single_of_mem cfg₀ hmem (fun cfg _ hne => hzero_other cfg hne),
            Set.indicator_of_mem hcfg₀]
        · rw [ite_eq_right (fun h => hp h.2)]
          symm; refine Finset.sum_eq_zero fun cfg hcfg => ?_
          have hne : cfg ≠ cfg₀ := by
            rintro rfl; exact hp (hperm.symm ▸ (Finset.mem_filter.mp hcfg).2)
          exact hzero_other cfg hne
      · rw [ite_eq_right (fun h => hG h.1)]
        symm; refine Finset.sum_eq_zero fun cfg _ => Set.indicator_of_notMem (fun h => hG (hGood_cover ▸ Set.mem_iUnion.mpr ⟨cfg, h⟩)) _
    have hint_each : ∀ cfg : Cfg, Integrable ((Cell cfg).indicator (fun _ => (1 : ℝ))) μ := fun cfg =>
      (integrable_const (1 : ℝ)).indicator (hCell_meas cfg)
    refine ⟨by rw [hfM_eq']; exact integrable_finset_sum _ fun cfg _ => hint_each cfg, ?_⟩
    rw [hfM_eq', integral_finset_sum _ fun cfg _ => hint_each cfg]
    simp_rw [integral_indicator (hCell_meas _), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    simp_rw [hCell_prob]
    rw [Finset.sum_filter, Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ∑ I : {I : Finset (Fin nS) // I.card = k}, ∑ f : Fin k → boxEdges d R₀,
        if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
        then Real.exp (-c * β) * (β / (nS : ℝ)) ^ k else 0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcard_I : Fintype.card {I : Finset (Fin nS) // I.card = k} = Nat.choose nS k := by
      rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp_rw [Finset.sum_const, Finset.card_univ, hcard_I, nsmul_eq_mul]
    have hpull : (∑ f : Fin k → boxEdges d R₀,
        if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
        then Real.exp (-c * β) * (β / (nS : ℝ)) ^ k else 0) =
        Real.exp (-c * β) * (β / (nS : ℝ)) ^ k *
          ∑ f : Fin k → boxEdges d R₀,
            if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
            then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hpull, div_pow]; ring
  -- Step 4: Take `M → ∞` on BOTH sides!
  -- RHS limit via `tendsto_tsum_of_dominated_convergence`:
  let gTerm (k : ℕ) : ℝ :=
    β ^ k / (k.factorial : ℝ) *
      ∑ f : Fin k → boxEdges d R₀,
        if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod) then (1 : ℝ) else 0
  have hRHS_lim : Filter.Tendsto (fun M : ℕ =>
      Real.exp (-c * β) * ∑ k ∈ Finset.range (2 ^ M + 1),
        ((Nat.choose (2 ^ M) k : ℝ) / ((2 ^ M : ℕ) : ℝ) ^ k) * β ^ k *
          ∑ f : Fin k → boxEdges d R₀,
            if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod) then (1 : ℝ) else 0)
      Filter.atTop (nhds (Real.exp (-c * β) * ∑' k : ℕ, gTerm k)) := by
    refine Filter.Tendsto.const_mul _ ?_
    let aM (M k : ℕ) : ℝ :=
      if k ≤ 2 ^ M then ((Nat.choose (2 ^ M) k : ℝ) * (k.factorial : ℝ) / ((2 ^ M : ℕ) : ℝ) ^ k) * gTerm k else 0
    have hsum_eq : ∀ M : ℕ,
        (∑ k ∈ Finset.range (2 ^ M + 1),
          ((Nat.choose (2 ^ M) k : ℝ) / ((2 ^ M : ℕ) : ℝ) ^ k) * β ^ k *
            ∑ f : Fin k → boxEdges d R₀,
              if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod) then (1 : ℝ) else 0) =
        ∑' k : ℕ, aM M k := by
      intro M
      rw [tsum_eq_sum (s := Finset.range (2 ^ M + 1)) (fun k hk => by
        dsimp only [aM]; rw [ite_eq_right (by have := Finset.mem_range.not.mp hk; omega)])]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ 2 ^ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [aM, gTerm]; rw [ite_eq_left hk_le]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hkf]
    simp_rw [hsum_eq]
    have hdom_sum : Summable (fun k : ℕ => (c * β) ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (c * β)
    have hratio_le : ∀ (n k : ℕ), 0 < n →
        (Nat.choose n k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k ≤ 1 := by
      intro n k hn
      have hdesc : (Nat.choose n k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial n k : ℝ) := by
        exact_mod_cast (mul_comm (n.choose k) k.factorial).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      rw [hdesc, div_le_one (by positivity)]
      have hle : Nat.descFactorial n k ≤ n ^ k := Nat.descFactorial_le_pow n k
      exact_mod_cast hle
    have hratio_lim : ∀ k : ℕ,
        Filter.Tendsto (fun M : ℕ => (Nat.choose (2 ^ M) k : ℝ) * (k.factorial : ℝ) / ((2 ^ M : ℕ) : ℝ) ^ k)
          Filter.atTop (nhds 1) := by
      intro k
      refine Filter.Tendsto.congr' ?_ (by
        have h2M : Filter.Tendsto (fun M : ℕ => ((2 ^ M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_mono (fun M => by exact_mod_cast Nat.lt_two_pow_self.le) tendsto_natCast_atTop_atTop
        have hprod : ∀ m : ℕ, Filter.Tendsto
            (fun M : ℕ => ∏ r ∈ Finset.range m, (1 - (r : ℝ) / ((2 ^ M : ℕ) : ℝ))) Filter.atTop (nhds 1) := by
          intro m
          induction m with
          | zero => simp [tendsto_const_nhds]
          | succ m ihm =>
            simp_rw [Finset.prod_range_succ]
            have ht : Filter.Tendsto (fun M : ℕ => 1 - (m : ℝ) / ((2 ^ M : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := (m : ℝ))).div_atTop h2M)
            simpa using ihm.mul ht
        exact hprod k)
      filter_upwards [Filter.eventually_ge_atTop k] with M hM
      have hk_le : k ≤ 2 ^ M := le_trans hM Nat.lt_two_pow_self.le
      have h2M_pos : (0 : ℝ) < ((2 ^ M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos M)
      have h1 : (Nat.choose (2 ^ M) k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial (2 ^ M) k : ℝ) := by
        exact_mod_cast (mul_comm ((2 ^ M).choose k) k.factorial).trans
          (Nat.descFactorial_eq_factorial_mul_choose (2 ^ M) k).symm
      rw [h1]
      clear h1 hM
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Finset.prod_range_succ, ih (by omega),
          Nat.cast_sub (by omega : k ≤ 2 ^ M)]
        field_simp [h2M_pos.ne']
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun k => ?_) ?_
    · refine Filter.Tendsto.congr' ?_ (by have h := (hratio_lim k).mul_const (gTerm k); rwa [one_mul] at h)
      filter_upwards [Filter.eventually_ge_atTop k] with M hM
      dsimp only [aM]; rw [ite_eq_left (le_trans hM Nat.lt_two_pow_self.le)]
    · refine Filter.Eventually.of_forall fun M k => ?_
      dsimp only [aM]
      have hg_nn : 0 ≤ gTerm k := mul_nonneg (div_nonneg (pow_nonneg hβ.le k) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      have hg_le : gTerm k ≤ (c * β) ^ k / (k.factorial : ℝ) := by
        dsimp only [gTerm]
        have hs : (∑ f : Fin k → boxEdges d R₀,
            if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
            then (1 : ℝ) else 0) ≤ c ^ k := by
          calc _ ≤ ∑ _f : Fin k → boxEdges d R₀, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = c ^ k := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
                  Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]; rfl
        calc β ^ k / (k.factorial : ℝ) * _ ≤ β ^ k / (k.factorial : ℝ) * c ^ k :=
              mul_le_mul_of_nonneg_left hs (div_nonneg (pow_nonneg hβ.le k) (Nat.cast_nonneg _))
          _ = (c * β) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
      split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hg_nn)]
        exact (mul_le_of_le_one_left hg_nn (hratio_le (2 ^ M) k (Nat.two_pow_pos M))).trans hg_le
      · rw [norm_zero]; positivity
  -- LHS limit via `tendsto_integral_of_dominated_convergence`:
  have hLHS_lim : Filter.Tendsto (fun M : ℕ => ∫ ω, fM M ω ∂μ) Filter.atTop (nhds (∫ ω, fLim ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun M => (hfM_int M).1.aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun M => Filter.Eventually.of_forall fun ω => by dsimp only [fM]; split_ifs <;> simp) ?_
    -- Show `fM M ω → fLim ω` for every `ω ∉ SimulBox d R₀ bells`!
    have hae : ∀ᵐ ω ∂μ, ω ∉ SimulBox d R₀ bells := by
      rw [ae_iff]; simpa using hSimul_zero
    filter_upwards [hae] with ω hω
    -- Collect all `(ed, u)` pairs with `ed ∈ boxEdges d R₀` and `u ∈ bells ed.1 ω` into a strictly sorted list `ev`!
    let evSet : Finset (boxEdges d R₀ × ℝ) :=
      (Finset.univ : Finset (boxEdges d R₀)).biUnion (fun ed => (bells ed.1 ω).image (fun u => (ed, u)))
    let times : Finset ℝ := evSet.image Prod.snd
    have huniq_ed : ∀ u ∈ times, ∃! ed : boxEdges d R₀, (ed, u) ∈ evSet := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨ed₀, u'⟩, hp, rfl⟩
      refine ⟨ed₀, hp, fun ed hed => ?_⟩
      by_contra hne
      rcases Finset.mem_biUnion.mp hp with ⟨ed₁, _, hp1⟩
      rcases Finset.mem_image.mp hp1 with ⟨u1, hu1, heq1⟩
      have h1 : u' ∈ bells ed₀.1 ω := by cases heq1; exact hu1
      rcases Finset.mem_biUnion.mp hed with ⟨ed₂, _, hp2⟩
      rcases Finset.mem_image.mp hp2 with ⟨u2, hu2, heq2⟩
      have h2 : u' ∈ bells ed.1 ω := by cases heq2; exact hu2
      exact hω ⟨ed.1, ed.2, ed₀.1, ed₀.2, fun h => hne (Subtype.ext h), u', h2, h1⟩
    let ev : List (boxEdges d R₀ × ℝ) :=
      (List.finRange times.card).map (fun i =>
        let u := times.orderEmbOfFin rfl i
        ((huniq_ed u (times.orderEmbOfFin_mem rfl i)).choose, u))
    have hev_rng : ∀ p ∈ ev, 0 < p.2 ∧ p.2 ≤ β := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      have hmem := (huniq_ed _ (times.orderEmbOfFin_mem rfl i)).choose_spec.1
      rcases Finset.mem_biUnion.mp hmem with ⟨ed₁, _, hp1⟩
      rcases Finset.mem_image.mp hp1 with ⟨u1, hu1, heq1⟩
      have : (times.orderEmbOfFin rfl i) ∈ bells ed₁.1 ω := by cases heq1; exact hu1
      exact hBells_rng ed₁.1 ω _ this
    have hev_ord : ev.Pairwise (fun p₁ p₂ => p₁.2 < p₂.2) :=
      List.pairwise_map.mpr ((List.pairwise_lt_finRange times.card).imp fun h => (times.orderEmbOfFin rfl).strictMono h)
    have hev_count : ∀ (ed : boxEdges d R₀) (s' t' : ℝ), 0 ≤ s' → s' ≤ t' →
        count ed.1 s' t' ω = (ev.filter (fun p => p.1 = ed ∧ s' < p.2 ∧ p.2 ≤ t')).length := by
      intro ed s' t' hs' _
      have hnd : (ev.filter (fun p => p.1 = ed ∧ s' < p.2 ∧ p.2 ≤ t')).Nodup := by
        refine List.Nodup.filter _ (List.Nodup.map ?_ (List.nodup_finRange _))
        intro i₁ i₂ h; exact (times.orderEmbOfFin rfl).injective (congrArg Prod.snd h)
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun u _ => (ed, u)) (fun u hu => ?_) (fun _ _ _ _ h => congrArg Prod.snd h) (fun p hp => ?_)
      · rcases Finset.mem_filter.mp hu with ⟨hu_b, hu_s, hu_t⟩
        have hmem_evSet : (ed, u) ∈ evSet := Finset.mem_biUnion.mpr ⟨ed, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu_b, rfl⟩⟩
        have hu_t_mem : u ∈ times := Finset.mem_image.mpr ⟨(ed, u), hmem_evSet, rfl⟩
        have hu_rng : u ∈ Set.range (times.orderEmbOfFin rfl) := by rw [times.range_orderEmbOfFin rfl]; exact hu_t_mem
        rcases Set.mem_range.mp hu_rng with ⟨i, hi⟩
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩, by simp [hu_s, hu_t]⟩
        refine Prod.ext ?_ hi
        exact ((huniq_ed _ (times.orderEmbOfFin_mem rfl i)).choose_spec.2 ed (hi.symm ▸ hmem_evSet)).symm
      · rw [List.mem_toFinset, List.mem_filter] at hp
        rcases hp with ⟨hp_ev, hp_pred⟩
        simp only [decide_eq_true_eq] at hp_pred
        rcases List.mem_map.mp hp_ev with ⟨i, _, rfl⟩
        have hmem := (huniq_ed _ (times.orderEmbOfFin_mem rfl i)).choose_spec.1
        rcases Finset.mem_biUnion.mp hmem with ⟨ed₁, _, hp1⟩
        rcases Finset.mem_image.mp hp1 with ⟨u1, hu1, heq1⟩
        have hed_eq : ed₁ = ed := by
          have h1 : ed₁ = (huniq_ed _ (times.orderEmbOfFin_mem rfl i)).choose := congrArg Prod.fst heq1
          exact h1.trans hp_pred.1
        have hu_eq : u1 = times.orderEmbOfFin rfl i := congrArg Prod.snd heq1
        refine ⟨times.orderEmbOfFin rfl i, Finset.mem_filter.mpr ⟨hed_eq ▸ hu_eq ▸ hu1, hp_pred.2.1, hp_pred.2.2⟩,
          Prod.ext hp_pred.1.symm rfl⟩
    -- By `boxPermOfCounts_eq_of_sorted_events`, `boxPermOfCounts ... (Φ_μ ω) = (ev.map latSwap).reverse.prod`!
    have hbox_eq : boxPermOfCounts d R₀ R_tot hR q_top (Φ_μ ω) = (ev.map (fun p => latSwap p.1.1)).reverse.prod := by
      refine boxPermOfCounts_eq_of_sorted_events hR (lt_of_lt_of_le hβ hβ_le_q) ev
        (fun p hp => ⟨(hev_rng p hp).1, le_trans (hev_rng p hp).2 hβ_le_q⟩) hev_ord (Φ_μ ω) fun ed q => ?_
      by_cases hq0 : (0 : ℝ) ≤ (q : ℝ)
      · have h1 := hev_count ed 0 (q : ℝ) le_rfl hq0
        change count ed.1 0 (q : ℝ) ω = _
        rw [h1]; congr 1
        refine List.filter_congr fun p hp => ?_
        simp only [decide_eq_decide, (hev_rng p hp).1, true_and]
      · have h1 : Φ_μ ω ⟨ed.1, boxEdges_mono hR ed.2⟩ q = 0 := by
          dsimp only [Φ_μ]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ ⟨h1, h2⟩; linarith
        rw [h1]; symm; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; simp only [decide_eq_true_eq, not_and]; intro _; linarith [(hev_rng p hp).1]
    -- Choose `M₀` such that `β / 2^M₀` is strictly smaller than every gap between consecutive events in `ev`!
    have hexM : ∃ M₀ : ℕ, ∀ M ≥ M₀, ω ∈ GoodM M ∧ slicePermM M ω = (ev.map (fun p => latSwap p.1.1)).reverse.prod := by
      have hgap : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ i j : Fin ev.length, i < j →
          β / ((2 ^ M : ℕ) : ℝ) < (ev.get j).2 - (ev.get i).2 := by
        by_cases hlen : ev.length ≤ 1
        · exact ⟨0, fun _ _ i j hij => by omega⟩
        · let pairs := (Finset.univ : Finset (Fin ev.length × Fin ev.length)).filter (fun p => p.1 < p.2)
          have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 1 by omega⟩⟩
          let δ := pairs.inf' hne (fun p => (ev.get p.2).2 - (ev.get p.1).2)
          have hδ_pos : 0 < δ := by
            rw [Finset.lt_inf'_iff]; intro p hp
            have hlt := List.pairwise_iff_get.mp hev_ord p.1 p.2 (Finset.mem_filter.mp hp).2
            linarith
          obtain ⟨M₀, hM₀⟩ := exists_nat_gt (β / δ)
          refine ⟨M₀, fun M hM i j hij => ?_⟩
          have hδ_le : δ ≤ (ev.get j).2 - (ev.get i).2 :=
            Finset.inf'_le (f := fun p : Fin ev.length × Fin ev.length => (ev.get p.2).2 - (ev.get p.1).2)
              (b := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
          have h2M_pos : (0 : ℝ) < ((2 ^ M : ℕ) : ℝ) := by positivity
          have h2M_gt : (M₀ : ℝ) < ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast lt_of_le_of_lt hM Nat.lt_two_pow_self
          have hdiv : β / ((2 ^ M : ℕ) : ℝ) < δ := by
            rw [div_lt_iff₀ h2M_pos]
            have h1 : β < (M₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM₀
            exact lt_trans h1 ((mul_lt_mul_of_pos_right h2M_gt hδ_pos).trans_eq (mul_comm _ _))
          exact lt_of_lt_of_le hdiv hδ_le
      rcases hgap with ⟨M₀, hM₀⟩
      refine ⟨M₀, fun M hM => ?_⟩
      set nS := 2 ^ M
      have hnS_pos : 0 < nS := Nat.two_pow_pos M
      have hnS_r : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hnS_pos
      have hsl_ex : ∀ i : Fin ev.length, ∃! m : Fin nS, sPt M m.val < (ev.get i).2 ∧ (ev.get i).2 ≤ sPt M (m.val + 1) := by
        intro i
        simpa only [sPt, nS] using mem_dyadic_slice_unique hβ hnS_pos (hev_rng _ (List.get_mem ev i))
      let sl : Fin ev.length → Fin nS := fun i => (hsl_ex i).choose
      have hsl_mem : ∀ i : Fin ev.length, sPt M (sl i).val < (ev.get i).2 ∧ (ev.get i).2 ≤ sPt M ((sl i).val + 1) :=
        fun i => (hsl_ex i).choose_spec.1
      have hsl_mono : StrictMono sl := by
        intro i j hij
        have hg := hM₀ M hM i j hij
        have hi := hsl_mem i; have hj := hsl_mem j
        dsimp only [sPt, nS] at hi hj
        by_contra hge
        have hle : ((sl j).val : ℝ) ≤ ((sl i).val : ℝ) := by exact_mod_cast not_lt.mp hge
        have hsub : (((sl j).val + 1 : ℕ) : ℝ) * β / ((2 ^ M : ℕ) : ℝ) - ((sl i).val : ℝ) * β / ((2 ^ M : ℕ) : ℝ) ≤ β / ((2 ^ M : ℕ) : ℝ) := by
          push_cast
          have : (((sl j).val : ℝ) + 1) * β / (2 : ℝ) ^ M - ((sl i).val : ℝ) * β / (2 : ℝ) ^ M =
              (((sl j).val : ℝ) - ((sl i).val : ℝ) + 1) * (β / (2 : ℝ) ^ M) := by ring
          rw [this]; nlinarith [div_nonneg hβ.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M)]
        linarith
      -- At each slice `m`, count of edge `ed` is `1` if `∃ i, sl i = m ∧ (ev.get i).1 = ed`, else `0`!
      have hcnt_m : ∀ (m : Fin nS) (ed : boxEdges d R₀),
          count ed.1 (sPt M m.val) (sPt M (m.val + 1)) ω =
            if ∃ i : Fin ev.length, sl i = m ∧ (ev.get i).1 = ed then 1 else 0 := by
        intro m ed
        have hsle : sPt M m.val ≤ sPt M (m.val + 1) := by
          dsimp only [sPt, nS]; exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m.val) hβ.le) hnS_r.le
        rw [hev_count ed (sPt M m.val) (sPt M (m.val + 1)) (by dsimp only [sPt]; positivity) hsle]
        by_cases hex : ∃ i : Fin ev.length, sl i = m ∧ (ev.get i).1 = ed
        · rw [ite_eq_left hex]
          rcases hex with ⟨i₀, hi₀m, hi₀e⟩
          have hnd : (ev.filter (fun p => p.1 = ed ∧ sPt M m.val < p.2 ∧ p.2 ≤ sPt M (m.val + 1))).Nodup :=
            List.Nodup.filter _ (List.Nodup.map (fun i₁ i₂ h => (times.orderEmbOfFin rfl).injective (congrArg Prod.snd h))
              (List.nodup_finRange _))
          rw [← List.toFinset_card_of_nodup hnd]
          have hsing : (ev.filter (fun p => p.1 = ed ∧ sPt M m.val < p.2 ∧ p.2 ≤ sPt M (m.val + 1))).toFinset = {ev.get i₀} := by
            ext p; rw [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
            simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨hp_ev, _, hp_lo, hp_hi⟩
              rcases List.mem_iff_get.mp hp_ev with ⟨j, rfl⟩
              have hslj : sl j = m := ((hsl_ex j).choose_spec.2 m ⟨hp_lo, hp_hi⟩).symm
              rw [hsl_mono.injective (hslj.trans hi₀m.symm)]
            · rintro rfl
              exact ⟨List.get_mem ev i₀, hi₀e, hi₀m ▸ hsl_mem i₀⟩
          rw [hsing, Finset.card_singleton]
        · rw [ite_eq_right hex, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp; simp only [decide_eq_true_eq]; rintro ⟨hpe, hp_lo, hp_hi⟩
          rcases List.mem_iff_get.mp hp with ⟨j, rfl⟩
          exact hex ⟨j, ((hsl_ex j).choose_spec.2 m ⟨hp_lo, hp_hi⟩).symm, hpe⟩
      constructor
      · -- `ω ∈ GoodM M`:
        intro m
        simp_rw [hcnt_m m]
        by_cases hex : ∃ i : Fin ev.length, sl i = m
        · rcases hex with ⟨i₀, hi₀⟩
          have hle1 : ∑ ed : boxEdges d R₀, (if ∃ i : Fin ev.length, sl i = m ∧ (ev.get i).1 = ed then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (ev.get i₀).1]
            · exact ite_eq_left ⟨i₀, hi₀, rfl⟩
            · intro ed _ hne; refine ite_eq_right fun ⟨i, hi, heq⟩ => hne ?_
              rw [← heq, hsl_mono.injective (hi.trans hi₀.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          omega
        · have h0 : ∑ ed : boxEdges d R₀, (if ∃ i : Fin ev.length, sl i = m ∧ (ev.get i).1 = ed then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun ed _ => ite_eq_right fun ⟨i, hi, _⟩ => hex ⟨i, hi⟩
          omega
      · -- `slicePermM M ω = (ev.map latSwap).reverse.prod`:
        dsimp only [slicePermM]
        have hsw : ∀ (m : ℕ) (hm : m < nS),
            (let active : Finset (boxEdges d R₀) :=
              Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω)
             if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1) =
            if h : ∃ i : Fin ev.length, (sl i).val = m then latSwap (ev.get h.choose).1.1 else 1 := by
          intro m hm
          by_cases hex : ∃ i : Fin ev.length, (sl i).val = m
          · rw [dite_eq_left hex]
            set i₀ := hex.choose
            have hi₀ : sl i₀ = ⟨m, hm⟩ := Fin.ext hex.choose_spec
            have hact : Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω) =
                {(ev.get i₀).1} := by
              ext ed
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              rw [show sPt M m = sPt M (⟨m, hm⟩ : Fin nS).val from rfl,
                show sPt M (m + 1) = sPt M ((⟨m, hm⟩ : Fin nS).val + 1) from rfl, hcnt_m ⟨m, hm⟩ ed]
              constructor
              · intro hpos; split_ifs at hpos with h
                · rcases h with ⟨i, hi, heq⟩; rw [← heq, hsl_mono.injective (hi.trans hi₀.symm)]
                · omega
              · rintro rfl; rw [ite_eq_left ⟨i₀, hi₀, rfl⟩]; decide
            dsimp only; rw [hact, dite_eq_left (Finset.card_singleton _)]
            have hch : (Finset.card_eq_one.mp (Finset.card_singleton (ev.get i₀).1)).choose = (ev.get i₀).1 :=
              Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton _)).choose_spec.symm
            rw [hch]
          · rw [dite_eq_right hex]
            have hact : Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro ed _
              rw [show sPt M m = sPt M (⟨m, hm⟩ : Fin nS).val from rfl,
                show sPt M (m + 1) = sPt M ((⟨m, hm⟩ : Fin nS).val + 1) from rfl, hcnt_m ⟨m, hm⟩ ed,
                ite_eq_right (fun ⟨i, hi, _⟩ => hex ⟨i, congrArg Fin.val hi⟩)]
              decide
            have hcard0 : (Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω)).card ≠ 1 := by
              rw [hact, Finset.card_empty]; decide
            dsimp only; rw [dite_eq_right hcard0]
        have hprod_k : ∀ k ≤ nS,
            (((List.range k).map (fun m =>
              let active : Finset (boxEdges d R₀) :=
                Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < count ed.1 (sPt M m) (sPt M (m + 1)) ω)
              if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1)).reverse).prod =
            (((List.finRange ev.length).filter (fun i => (sl i).val < k)).map (fun i => latSwap (ev.get i).1.1)).reverse.prod := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.prod_append, List.prod_singleton, ih (by omega), hsw k (by omega)]
            by_cases hex : ∃ i : Fin ev.length, (sl i).val = k
            · rw [dite_eq_left hex]
              set i₀ := hex.choose
              have hi₀ : (sl i₀).val = k := hex.choose_spec
              have hlt_iff : ∀ i : Fin ev.length, (sl i).val < k ↔ i.val < i₀.val := fun i => by
                constructor
                · intro h; by_contra hge
                  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
                  · rw [Fin.ext heq.symm, hi₀] at h; omega
                  · have := hsl_mono (show i₀ < i from hgt); rw [Fin.lt_def, hi₀] at this; omega
                · intro h; have := hsl_mono (show i < i₀ from h); rw [Fin.lt_def, hi₀] at this; exact this
              have hle_iff : ∀ i : Fin ev.length, (sl i).val < k + 1 ↔ i.val < i₀.val + 1 := fun i => by
                constructor
                · intro h; by_contra hge
                  have := hsl_mono (show i₀ < i by show i₀.val < i.val; omega); rw [Fin.lt_def, hi₀] at this; omega
                · intro h
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
                  · exact Nat.lt_succ_of_lt ((hlt_iff i).mpr hlt)
                  · rw [Fin.ext heq, hi₀]; omega
              have htake : ∀ t : ℕ, (List.finRange ev.length).filter (fun i : Fin ev.length => decide (i.val < t)) =
                  (List.finRange ev.length).take t := fun t => by
                conv_lhs => rw [← List.take_append_drop t (List.finRange ev.length)]
                rw [List.filter_append]
                have ht1 : ((List.finRange ev.length).take t).filter (fun i : Fin ev.length => decide (i.val < t)) =
                    (List.finRange ev.length).take t := by
                  refine List.filter_eq_self.mpr fun i hi => ?_
                  rw [decide_eq_true_eq]
                  rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
                  rw [List.getElem_take]; simp only [List.getElem_finRange, Fin.val_cast]
                  rw [List.length_take, List.length_finRange] at hidx; omega
                have ht2 : ((List.finRange ev.length).drop t).filter (fun i : Fin ev.length => decide (i.val < t)) = [] := by
                  refine List.filter_eq_nil_iff.mpr fun i hi => ?_
                  rw [decide_eq_true_eq]
                  rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
                  rw [List.getElem_drop]; simp only [List.getElem_finRange, Fin.val_cast]; omega
                rw [ht1, ht2, List.append_nil]
              have h1 : (List.finRange ev.length).filter (fun i => (sl i).val < k + 1) =
                  (List.finRange ev.length).take (i₀.val + 1) := by
                convert htake (i₀.val + 1) using 2; ext i; simp [hle_iff i]
              have h2 : (List.finRange ev.length).filter (fun i => (sl i).val < k) =
                  (List.finRange ev.length).take i₀.val := by
                convert htake i₀.val using 2; ext i; simp [hlt_iff i]
              rw [h1, h2, List.take_succ_eq_append_getElem (by simp [i₀.isLt])]
              simp [List.map_append, List.reverse_append, List.prod_append]
            · rw [dite_eq_right hex, one_mul]
              have hfilt : (List.finRange ev.length).filter (fun i => (sl i).val < k + 1) =
                  (List.finRange ev.length).filter (fun i => (sl i).val < k) := by
                refine List.filter_congr fun i _ => ?_
                simp only [decide_eq_decide]
                exact ⟨fun h => by by_contra hge; exact hex ⟨i, by omega⟩, fun h => by omega⟩
              rw [hfilt]
        have hall := hprod_k nS le_rfl
        have hfilt_all : (List.finRange ev.length).filter (fun i => (sl i).val < nS) = List.finRange ev.length :=
          List.filter_eq_self.mpr fun i _ => by simp [(sl i).isLt]
        rw [hfilt_all] at hall
        have hmap_ev : (List.finRange ev.length).map (fun i => latSwap (ev.get i).1.1) =
            ev.map (fun p => latSwap p.1.1) := by
          refine List.ext_getElem (by simp) fun i _ _ => by simp
        rw [hmap_ev] at hall; exact hall
    rcases hexM with ⟨M₀, hM₀⟩
    refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM => ?_
    obtain ⟨hGM, hPM⟩ := hM₀ M hM
    dsimp only [fM, fLim]
    rw [hPM, ← hbox_eq]
    simp [hGM]
  have hEq : ∀ M, ∫ ω, fM M ω ∂μ =
      Real.exp (-c * β) * ∑ k ∈ Finset.range (2 ^ M + 1),
        ((Nat.choose (2 ^ M) k : ℝ) / ((2 ^ M : ℕ) : ℝ) ^ k) * β ^ k *
          ∑ f : Fin k → boxEdges d R₀,
            if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
            then (1 : ℝ) else 0 := fun M => (hfM_int M).2
  simp_rw [hEq] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- Step C3a (case `Y ≡ 1`, `T l → β`): total-variation Lipschitz bound between torus and
infinite-volume box expectations. -/
theorem local_expectation_torus_close_inf_const {d l R₀ R_tot j n₀ : ℕ}
    (hd : 0 < d) (hR : R₀ ≤ R_tot) (hfit : 2 * R₀ + 1 ≤ l + 2)
    {t_end β : ℝ} (ht_pos : 0 < t_end) (hβ : 0 < β) {q_top : ℚ}
    (ht_le_q : t_end ≤ (q_top : ℝ)) (hβ_le_q : β ≤ (q_top : ℝ))
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hBells_rng : ∀ ed ω, ∀ u ∈ bells ed ω, 0 < u ∧ u ≤ β)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (hPoiss_μ : ∀ (n : ℕ) (edge : Fin n → LatE d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / ((k i).factorial : ℝ)))
    (a : Fin j → LatV d) (Pt : FinPart j) :
    let Φ_ρ : W0 → (boxEdges d R_tot → ℚ → ℕ) := fun w ed q =>
      ((Finset.range (N w)).filter (fun k => e w k = shiftEdge 0 ed.1 ∧ t w k ∈ Set.Ioc 0 (q : ℝ))).card
    let Φ_μ : Ω → (boxEdges d R_tot → ℚ → ℕ) := fun ω ed q =>
      ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card
    |∫ w, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top (Φ_ρ w)) then (1 : ℝ) else 0) ∂ρ -
     ∫ ω, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top (Φ_μ ω)) then (1 : ℝ) else 0) ∂μ| ≤
      ((boxEdges d R₀).card : ℝ) * |t_end - β| := by
  intro Φ_ρ Φ_μ
  have hq_pos : (0 : ℝ) < (q_top : ℝ) := lt_of_lt_of_le ht_pos ht_le_q
  -- Express the `ρ`-integral via `integral_word_eq_seqAvg` and `PoissonInsertion.seqAvg_of_subseqIn`:
  let S : Finset (E d l) := (boxEdges d R₀).image (shiftEdge 0)
  have hScard : S.card = (boxEdges d R₀).card :=
    Finset.card_image_of_injOn (shiftEdge_injOn_boxEdges hfit 0)
  let unshift (edT : E d l) : Option (LatE d) :=
    if h : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = edT then some h.choose else none
  let ψ : List (E d l) → ℝ := fun L =>
    if indLocPerm n₀ a Pt (((L.filterMap unshift).map latSwap).reverse.prod) then (1 : ℝ) else 0
  have hρ_eq_word : ∀ w : W0,
      (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top (Φ_ρ w)) then (1 : ℝ) else 0) =
      ψ (PoissonInsertion.subseqIn S (N w) (fun i => e w i.val)) := by
    intro w
    rw [boxPermOfCounts_rho_eq_filterMap hR hfit hq_pos ht_le_q 0 (N w) (e w) (t w) (hOrd w)]
    dsimp only [ψ, PoissonInsertion.subseqIn]
    congr 1; apply congrArg (indLocPerm n₀ a Pt); apply congrArg List.prod
    apply congrArg List.reverse; apply congrArg (List.map latSwap)
    have hfm : ∀ L : List (Fin (N w)),
        (L.filterMap (fun i =>
          if h : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = e w i.val then some h.choose else none)) =
        (((L.map (fun i => e w i.val)).filter (fun edT => decide (edT ∈ S))).filterMap unshift) := by
      intro L
      induction L with
      | nil => simp
      | cons i is ih =>
        simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
        by_cases h : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = e w i.val
        · have hin : e w i.val ∈ S := by
            rcases h with ⟨ed, hed, heq⟩; exact Finset.mem_image.mpr ⟨ed, hed, heq⟩
          rw [dite_eq_left h, decide_eq_true hin]
          simp only [↓reduceIte, List.filterMap_cons]
          dsimp only [unshift]; rw [dite_eq_left h, ih]
        · have hnot : e w i.val ∉ S := by
            intro hin; rcases Finset.mem_image.mp hin with ⟨ed, hed, heq⟩; exact h ⟨ed, hed, heq⟩
          rw [dite_eq_right h, decide_eq_false hnot]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
    exact hfm (List.finRange (N w))
  have hρ_seq : ∫ w, (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top (Φ_ρ w)) then (1 : ℝ) else 0) ∂ρ =
      Real.exp (-((boxEdges d R₀).card : ℝ) * t_end) *
        ∑' k : ℕ, t_end ^ k / (k.factorial : ℝ) *
          ∑ f : Fin k → boxEdges d R₀,
            if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
            then (1 : ℝ) else 0 := by
    simp_rw [hρ_eq_word]
    rw [(integral_word_eq_seqAvg hd ht_pos ρ N e t hOrd hMeas hPoiss
      (fun n f => ψ (PoissonInsertion.subseqIn S n f)) (fun _ _ => by dsimp only [ψ]; split_ifs <;> norm_num)
      (C_bnd := 1) (by norm_num) (fun n _ => by dsimp only [ψ]; split_ifs <;> nlinarith [sq_nonneg (n : ℝ)])).2]
    rw [PoissonInsertion.seqAvg_of_subseqIn S t_end ψ (B := 1) (by norm_num)
      (fun _ => by dsimp only [ψ]; split_ifs <;> norm_num), hScard]
    congr 1; refine tsum_congr fun k => ?_; congr 1
    -- Biject `{e₁ : Fin k → E d l | ∀ i, e₁ i ∈ S}` with `Fin k → boxEdges d R₀`!
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun e₁ he₁ => fun i =>
        let h : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = e₁ i := by
          rcases Finset.mem_image.mp ((Finset.mem_filter.mp he₁).2 i) with ⟨ed, hed, heq⟩
          exact ⟨ed, hed, heq⟩
        ⟨h.choose, h.choose_spec.1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun e₁ he₁ e₂ he₂ heq => funext fun i => by
        have h1 := congrArg Subtype.val (congrFun heq i)
        dsimp only at h1
        have hs1 := (Finset.mem_image.mp ((Finset.mem_filter.mp he₁).2 i))
        have hs2 := (Finset.mem_image.mp ((Finset.mem_filter.mp he₂).2 i))
        have he1 : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = e₁ i := by
          rcases hs1 with ⟨ed, hed, h⟩; exact ⟨ed, hed, h⟩
        have he2 : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = e₂ i := by
          rcases hs2 with ⟨ed, hed, h⟩; exact ⟨ed, hed, h⟩
        rw [← he1.choose_spec.2, ← he2.choose_spec.2, h1])
      (fun f _ => ⟨fun i => shiftEdge 0 (f i).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Finset.mem_image_of_mem _ (f i).2⟩,
        funext fun i => Subtype.ext (by
          dsimp only
          have hex : ∃ ed ∈ boxEdges d R₀, shiftEdge (0 : X d l) ed = shiftEdge (0 : X d l) (f i).1 := ⟨(f i).1, (f i).2, rfl⟩
          exact shiftEdge_injOn_boxEdges hfit 0 (Classical.choose_spec hex).1 (f i).2 (Classical.choose_spec hex).2)⟩)
      (fun e₁ he₁ => by
        dsimp only [ψ]
        congr 1; apply congrArg (indLocPerm n₀ a Pt); apply congrArg List.prod; apply congrArg List.reverse
        have hfm : ∀ L : List (Fin k),
            ((L.map e₁).filterMap unshift) =
            L.map (fun i =>
              let h : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = e₁ i := by
                rcases Finset.mem_image.mp ((Finset.mem_filter.mp he₁).2 i) with ⟨ed, hed, heq⟩
                exact ⟨ed, hed, heq⟩
              h.choose) := by
          intro L; induction L with
          | nil => simp
          | cons i is ih =>
            simp only [List.map_cons, List.filterMap_cons]
            have h : ∃ ed ∈ boxEdges d R₀, shiftEdge 0 ed = e₁ i := by
              rcases Finset.mem_image.mp ((Finset.mem_filter.mp he₁).2 i) with ⟨ed, hed, heq⟩
              exact ⟨ed, hed, heq⟩
            dsimp only [unshift]; rw [dite_eq_left h, ih]
        rw [hfm (List.finRange k), List.map_map]; rfl)
  have hμ_seq := (inf_simul_zero_and_const_series (n₀ := n₀) hd hR hβ hβ_le_q μ bells hBells_rng hCount_meas hPoiss_μ a Pt).2
  rw [hρ_seq, hμ_seq]
  set c : ℝ := ((boxEdges d R₀).card : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; rw [card_boxEdges]; positivity
  let aSer (k : ℕ) : ℝ :=
    (∑ f : Fin k → boxEdges d R₀,
      if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
      then (1 : ℝ) else 0) / c ^ k
  have ha_nn : ∀ k, 0 ≤ aSer k := fun k =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (pow_nonneg hc_pos.le k)
  have ha_le : ∀ k, aSer k ≤ 1 := fun k => by
    dsimp only [aSer]
    rw [div_le_one (pow_pos hc_pos k)]
    calc _ ≤ ∑ _f : Fin k → boxEdges d R₀, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = c ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]; rfl
  have hrew : ∀ t' : ℝ,
      (∑' k : ℕ, t' ^ k / (k.factorial : ℝ) *
        ∑ f : Fin k → boxEdges d R₀,
          if indLocPerm n₀ a Pt (((List.finRange k).map (fun i => latSwap (f i).1)).reverse.prod)
          then (1 : ℝ) else 0) =
      ∑' k : ℕ, (c * t') ^ k / (k.factorial : ℝ) * aSer k := fun t' =>
    tsum_congr fun k => by
      dsimp only [aSer]; rw [mul_pow]
      have hck : c ^ k ≠ 0 := (pow_pos hc_pos k).ne'
      field_simp [hck]
  rw [hrew t_end, hrew β]
  exact poisson_series_lipschitz hc_pos.le aSer ha_nn ha_le ht_pos.le hβ.le

/-- Step C3b Part 1: On `(Ω, μ)`, as `R₀ → ∞`, the finite-box expectation converges to the
no-box expectation `∫ ω, if indLocPerm n₀ a Pt (π β ω) then infY ω else 0 ∂μ`. -/
theorem inf_box_tendsto_noBox {d j r R_a R_b n₀ : ℕ} (hd : 0 < d)
    {β : ℝ} (hβ : 0 < β) {q_top : ℚ} (hβ_le_q : β ≤ (q_top : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hBells_rng : ∀ ed ω, ∀ u ∈ bells ed ω, 0 < u ∧ u ≤ β)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (hPoiss_μ : ∀ (n : ℕ) (edge : Fin n → LatE d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / ((k i).factorial : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (LatV d))
    (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (hπ_ae : μ {ω | ¬ (∀ x y, π β ω x = y ↔
      (∃ a' : ℝ, a' ≤ β ∧
        Relation.ReflTransGen (fun (p q : ℝ × LatV d) =>
          p.1 < q.1 ∧
          (∀ e, latTouches e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < q.1 → False) ∧
          ∃ e, q.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ q.2 = latTip e) ∨ (p.2 = latTip e ∧ q.2 = e.1)))
          (0, x) (a', y) ∧
        ∀ e, latTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a'))} = 0)
    (a : Fin j → LatV d) (ha_box : ∀ i, a i ∈ boxVerts d R_a)
    (b : Fin r → LatE d) (hb_box : ∀ i, b i ∈ boxEdges d R_b)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hY_nn : ∀ p, 0 ≤ Y p) (hY_le : ∀ p, Y p ≤ M)
    (Pt : FinPart j) :
    let infY : Ω → ℝ := fun ω => Y (fun i q => ((bells (b i) ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card)
    let gLoc_μ : (R₀ : ℕ) → Ω → ℝ := fun R₀ ω =>
      let Φ_μ : boxEdges d (max R₀ R_b) → ℚ → ℕ := fun ed q =>
        ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card
      if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ (max R₀ R_b) (le_max_left R₀ R_b) q_top Φ_μ)
      then infY ω else 0
    let gNoBox_μ : Ω → ℝ := fun ω =>
      if indLocPerm n₀ a Pt (π β ω) then infY ω else 0
    Filter.Tendsto (fun R₀ : ℕ => ∫ ω, gLoc_μ R₀ ω ∂μ) Filter.atTop (nhds (∫ ω, gNoBox_μ ω ∂μ)) := by
  intro infY gLoc_μ gNoBox_μ
  have hM_nn : 0 ≤ M := le_trans (hY_nn (fun _ _ => 0)) (hY_le (fun _ _ => 0))
  have hq_pos : (0 : ℝ) < (q_top : ℝ) := lt_of_lt_of_le hβ hβ_le_q
  have hinfY_m : Measurable infY :=
    hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => hCount_meas (b i) 0 (q : ℝ))
  have hgLoc_m : ∀ R₀ : ℕ, Measurable (gLoc_μ R₀) := fun R₀ => by
    have hΦ_m : Measurable (fun ω (ed : boxEdges d (max R₀ R_b)) (q : ℚ) =>
        ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card) :=
      measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun q => hCount_meas ed.1 0 (q : ℝ)
    exact Measurable.ite
      (hΦ_m (measurableSet_indLocPerm_boxPermOfCounts d R₀ (max R₀ R_b) j n₀ (le_max_left R₀ R_b) q_top a Pt))
      hinfY_m measurable_const
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun R₀ => (hgLoc_m R₀).aestronglyMeasurable) (integrable_const M)
    (fun R₀ => Filter.Eventually.of_forall fun ω => by
      dsimp only [gLoc_μ]
      split_ifs
      · rw [Real.norm_of_nonneg (hY_nn _)]; exact hY_le _
      · rw [norm_zero]; exact hM_nn) ?_
  -- Combine `hπ_ae` with `⋃ R, SimulBox d R bells` (measure 0!):
  have hSimulAll_zero : μ (⋃ R : ℕ, SimulBox d R bells) = 0 :=
    measure_iUnion_null fun R =>
      (inf_simul_zero_and_const_series (n₀ := n₀) hd (le_refl R) hβ hβ_le_q μ bells hBells_rng hCount_meas hPoiss_μ a Pt).1
  have hae1 : ∀ᵐ ω ∂μ, ∀ x y, π β ω x = y ↔
      (∃ a' : ℝ, a' ≤ β ∧
        Relation.ReflTransGen (fun (p q : ℝ × LatV d) =>
          p.1 < q.1 ∧
          (∀ e, latTouches e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < q.1 → False) ∧
          ∃ e, q.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ q.2 = latTip e) ∨ (p.2 = latTip e ∧ q.2 = e.1)))
          (0, x) (a', y) ∧
        ∀ e, latTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a') := by
    rw [ae_iff]; exact hπ_ae
  have hae2 : ∀ᵐ ω ∂μ, ∀ R : ℕ, ω ∉ SimulBox d R bells := by
    have : ∀ᵐ ω ∂μ, ω ∉ ⋃ R : ℕ, SimulBox d R bells := by
      rw [ae_iff]; convert hSimulAll_zero using 2; ext ω; simp
    filter_upwards [this] with ω hω R hR; exact hω (Set.mem_iUnion.mpr ⟨R, hR⟩)
  filter_upwards [hae1, hae2] with ω hπ_ω hNoSim
  let stepRel (p q : ℝ × LatV d) : Prop :=
    p.1 < q.1 ∧
    (∀ e, latTouches e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < q.1 → False) ∧
    ∃ e, q.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ q.2 = latTip e) ∨ (p.2 = latTip e ∧ q.2 = e.1))
  -- Key deterministic lemma: for any `x : LatV d`, there exists `R_x` such that for ALL `R₀ ≥ R_x`,
  -- `boxPermOfCounts d R₀ (max R₀ R_b) ... (Φ_μ ω) x = π β ω x`!
  have hsingle : ∀ x : LatV d, ∃ R_x : ℕ, ∀ R₀ ≥ R_x,
      boxPermOfCounts d R₀ (max R₀ R_b) (le_max_left R₀ R_b) q_top
        (fun ed q => ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card) x = π β ω x := by
    intro x
    obtain ⟨a_fin, ha_le, hchain, hquiet_end⟩ := (hπ_ω x (π β ω x)).mp rfl
    -- Every `ReflTransGen stepRel` chain visits vertices contained in `boxVerts d R_c` for some `R_c`!
    have hex_bound : ∀ {p q : ℝ × LatV d}, Relation.ReflTransGen stepRel p q →
        ∃ R_c : ℕ, ∀ R₀ ≥ R_c + 1,
          ∀ (ev : List (boxEdges d R₀ × ℝ)),
            (∀ r ∈ ev, 0 < r.2 ∧ r.2 ≤ β) →
            ev.Pairwise (fun r₁ r₂ => r₁.2 < r₂.2) →
            (∀ (ed : boxEdges d R₀) (u : ℝ), (ed, u) ∈ ev ↔ u ∈ bells ed.1 ω) →
            (((ev.filter (fun r => p.1 < r.2 ∧ r.2 ≤ q.1)).map (fun r => latSwap r.1.1)).reverse.prod) p.2 = q.2 := by
      intro p q hch
      induction hch with
      | refl =>
        refine ⟨0, fun _ _ ev _ _ _ => ?_⟩
        have hempty : ev.filter (fun r => p.1 < r.2 ∧ r.2 ≤ p.1) = [] :=
          List.filter_eq_nil_iff.mpr fun r _ => by simp only [decide_eq_true_eq, not_and]; intro h1 h2; linarith
        rw [hempty]; simp
      | @tail b c hpb hbc ih =>
        rcases ih with ⟨R₁, hR₁⟩
        -- Choose `R_b` so that `b.2 ∈ boxVerts d R_b`:
        let R_b_v : ℕ := Finset.univ.sup (fun idx : Fin d => (b.2 idx).natAbs)
        have hb_mem : b.2 ∈ boxVerts d R_b_v := by
          rw [mem_boxVerts_iff]; intro idx
          have hle : (b.2 idx).natAbs ≤ R_b_v := Finset.le_sup (f := fun idx : Fin d => (b.2 idx).natAbs) (Finset.mem_univ idx)
          omega
        refine ⟨max R₁ R_b_v, fun R₀ hR₀ ev hev_rng hev_ord hev_iff => ?_⟩
        have hpb_le : p.1 ≤ b.1 := by
          clear hbc hR₁ R₁ R_b_v hb_mem hR₀ ev hev_rng hev_ord hev_iff
          induction hpb with
          | refl => exact le_rfl
          | tail _ hstep ih' => exact le_trans ih' hstep.1.le
        rcases hbc with ⟨hlt, hquiet, e_step, he_bell, hswap_case⟩
        have htouch_b : latTouches e_step b.2 := by
          rcases hswap_case with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have he_in_box : e_step ∈ boxEdges d R₀ :=
          boxEdges_mono (by omega) (mem_boxEdges_of_touches_inner hb_mem htouch_b)
        -- Split `ev.filter (p.1 < · ≤ c.1)` into `(p.1 < · ≤ b.1) ++ (b.1 < · < c.1) ++ [(e_step, c.1)]`!
        have hsplit1 : ev.filter (fun r => p.1 < r.2 ∧ r.2 ≤ c.1) =
            ev.filter (fun r => p.1 < r.2 ∧ r.2 ≤ b.1) ++ ev.filter (fun r => b.1 < r.2 ∧ r.2 ≤ c.1) := by
          clear hR₁ hpb hev_rng hev_iff
          induction ev with
          | nil => simp
          | cons r rs ihL =>
            rw [List.pairwise_cons] at hev_ord
            have ih' := ihL hev_ord.2
            simp only [List.filter_cons]
            by_cases h1 : p.1 < r.2 ∧ r.2 ≤ b.1
            · have h2 : p.1 < r.2 ∧ r.2 ≤ c.1 := ⟨h1.1, le_trans h1.2 hlt.le⟩
              have h3 : ¬ (b.1 < r.2 ∧ r.2 ≤ c.1) := fun h => not_lt.mpr h1.2 h.1
              rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
              simp only [↓reduceIte, Bool.false_eq_true, List.cons_append]
              rw [ih']
            · by_cases h2 : b.1 < r.2 ∧ r.2 ≤ c.1
              · have h3 : p.1 < r.2 ∧ r.2 ≤ c.1 := ⟨lt_of_le_of_lt hpb_le h2.1, h2.2⟩
                have hnil : rs.filter (fun x => p.1 < x.2 ∧ x.2 ≤ b.1) = [] := by
                  refine List.filter_eq_nil_iff.mpr fun x hx => ?_
                  simp only [decide_eq_true_eq, not_and]; intro _ hxb
                  linarith [hev_ord.1 x hx, h2.1]
                rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
                simp only [↓reduceIte, Bool.false_eq_true, hnil, List.nil_append]
                rw [ih', hnil, List.nil_append]
              · have h3 : ¬ (p.1 < r.2 ∧ r.2 ≤ c.1) := fun h => by
                  by_cases hrb : r.2 ≤ b.1
                  · exact h1 ⟨h.1, hrb⟩
                  · exact h2 ⟨not_le.mp hrb, h.2⟩
                rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ih'
        have hsplit2 : ev.filter (fun r => b.1 < r.2 ∧ r.2 ≤ c.1) =
            ev.filter (fun r => b.1 < r.2 ∧ r.2 < c.1) ++ [(⟨e_step, he_in_box⟩, c.1)] := by
          have hmem_step : (⟨e_step, he_in_box⟩, c.1) ∈ ev := (hev_iff ⟨e_step, he_in_box⟩ c.1).mpr he_bell
          have hsplit_eq : ev.filter (fun r => b.1 < r.2 ∧ r.2 ≤ c.1) =
              ev.filter (fun r => b.1 < r.2 ∧ r.2 < c.1) ++ ev.filter (fun r => r.2 = c.1) := by
            clear hR₁ hpb hev_rng hev_iff hsplit1 hmem_step
            induction ev with
            | nil => simp
            | cons r rs ihL =>
              rw [List.pairwise_cons] at hev_ord
              have ih' := ihL hev_ord.2
              simp only [List.filter_cons]
              by_cases h1 : b.1 < r.2 ∧ r.2 < c.1
              · have h2 : b.1 < r.2 ∧ r.2 ≤ c.1 := ⟨h1.1, h1.2.le⟩
                have h3 : r.2 ≠ c.1 := h1.2.ne
                rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
                simp only [↓reduceIte, Bool.false_eq_true, List.cons_append]
                rw [ih']
              · by_cases h2 : r.2 = c.1
                · have h3 : b.1 < r.2 ∧ r.2 ≤ c.1 := ⟨h2 ▸ hlt, h2.le⟩
                  have hnil : rs.filter (fun x => b.1 < x.2 ∧ x.2 < c.1) = [] := by
                    refine List.filter_eq_nil_iff.mpr fun x hx => ?_
                    simp only [decide_eq_true_eq, not_and]; intro _ hxc
                    linarith [hev_ord.1 x hx]
                  rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
                  simp only [↓reduceIte, Bool.false_eq_true, hnil, List.nil_append]
                  rw [ih', hnil, List.nil_append]
                · have h3 : ¬ (b.1 < r.2 ∧ r.2 ≤ c.1) := fun h =>
                    h1 ⟨h.1, lt_of_le_of_ne h.2 h2⟩
                  rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ih'
          rw [hsplit_eq]; congr 1
          -- `ev.filter (fun r => r.2 = c.1) = [(⟨e_step, he_in_box⟩, c.1)]` since `ev` is strictly ordered in `.2`!
          have hsub_len : ∀ L : List (boxEdges d R₀ × ℝ), L.Pairwise (fun r₁ r₂ => r₁.2 < r₂.2) →
              (⟨e_step, he_in_box⟩, c.1) ∈ L → L.filter (fun r => r.2 = c.1) = [(⟨e_step, he_in_box⟩, c.1)] := by
            intro L hord hm
            induction L with
            | nil => cases hm
            | cons r rs ihL =>
              rw [List.pairwise_cons] at hord
              simp only [List.filter_cons]
              rcases List.mem_cons.mp hm with rfl | hms
              · have hnil : rs.filter (fun x => x.2 = c.1) = [] :=
                  List.filter_eq_nil_iff.mpr fun x hx => by
                    simp only [decide_eq_true_eq]; linarith [hord.1 x hx]
                simp [hnil]
              · have hne : r.2 ≠ c.1 := by linarith [hord.1 _ hms]
                simp [hne, ihL hord.2 hms]
          exact hsub_len ev hev_ord hmem_step
        rw [hsplit1, hsplit2, List.map_append, List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_append, List.reverse_singleton,
          List.prod_append, List.prod_append, List.prod_singleton,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hR₁ R₀ (by omega) ev hev_rng hev_ord hev_iff]
        -- All swaps in `ev.filter (b.1 < · < c.1)` fix `b.2` by `hquiet`!
        have hfix : (((ev.filter (fun r => b.1 < r.2 ∧ r.2 < c.1)).map (fun r => latSwap r.1.1)).reverse.prod) b.2 = b.2 := by
          have hgen : ∀ L : List (boxEdges d R₀ × ℝ),
              (∀ r ∈ L, ¬ latTouches r.1.1 b.2) → ((L.map (fun r => latSwap r.1.1)).reverse.prod) b.2 = b.2 := by
            intro L hL
            induction L with
            | nil => simp
            | cons r rs ihL =>
              simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Equiv.Perm.mul_apply]
              have hnt := hL r List.mem_cons_self
              have hsw : latSwap r.1.1 b.2 = b.2 :=
                Equiv.swap_apply_of_ne_of_ne (fun h => hnt (Or.inl h)) (fun h => hnt (Or.inr h))
              rw [hsw]; exact ihL fun x hx => hL x (List.mem_cons_of_mem r hx)
          refine hgen _ fun r hr => ?_
          rw [List.mem_filter] at hr
          simp only [decide_eq_true_eq] at hr
          intro ht
          exact hquiet r.1.1 ht r.2 ((hev_iff r.1 r.2).mp hr.1) hr.2.1 hr.2.2
        rw [hfix]
        dsimp only [latSwap]
        rcases hswap_case with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, Equiv.swap_apply_left, h2]
        · rw [h1, Equiv.swap_apply_right, h2]
    rcases hex_bound hchain with ⟨R_c, hR_c⟩
    refine ⟨R_c + 1, fun R₀ hR₀ => ?_⟩
    -- Build the strictly sorted event list `ev` for `boxEdges d R₀` (using `hNoSim R₀`):
    let evSet : Finset (boxEdges d R₀ × ℝ) :=
      (Finset.univ : Finset (boxEdges d R₀)).biUnion (fun ed => (bells ed.1 ω).image (fun u => (ed, u)))
    let times : Finset ℝ := evSet.image Prod.snd
    have huniq_ed : ∀ u ∈ times, ∃! ed : boxEdges d R₀, (ed, u) ∈ evSet := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨ed₀, u'⟩, hp, rfl⟩
      refine ⟨ed₀, hp, fun ed hed => ?_⟩
      by_contra hne
      rcases Finset.mem_biUnion.mp hp with ⟨ed₁, _, hp1⟩
      rcases Finset.mem_image.mp hp1 with ⟨u1, hu1, heq1⟩
      have h1 : u' ∈ bells ed₀.1 ω := by cases heq1; exact hu1
      rcases Finset.mem_biUnion.mp hed with ⟨ed₂, _, hp2⟩
      rcases Finset.mem_image.mp hp2 with ⟨u2, hu2, heq2⟩
      have h2 : u' ∈ bells ed.1 ω := by cases heq2; exact hu2
      exact hNoSim R₀ ⟨ed.1, ed.2, ed₀.1, ed₀.2, fun h => hne (Subtype.ext h), u', h2, h1⟩
    let ev : List (boxEdges d R₀ × ℝ) :=
      (List.finRange times.card).map (fun i =>
        let u := times.orderEmbOfFin rfl i
        ((huniq_ed u (times.orderEmbOfFin_mem rfl i)).choose, u))
    have hev_iff : ∀ (ed : boxEdges d R₀) (u : ℝ), (ed, u) ∈ ev ↔ u ∈ bells ed.1 ω := by
      intro ed u; constructor
      · intro h
        rcases List.mem_map.mp h with ⟨i, _, heq⟩
        have hmem := (huniq_ed _ (times.orderEmbOfFin_mem rfl i)).choose_spec.1
        rcases Finset.mem_biUnion.mp hmem with ⟨ed₁, _, hp1⟩
        rcases Finset.mem_image.mp hp1 with ⟨u1, hu1, heq1⟩
        have he1 : ed₁ = ed := (congrArg Prod.fst heq1).trans (congrArg Prod.fst heq)
        have hu1' : u1 = u := (congrArg Prod.snd heq1).trans (congrArg Prod.snd heq)
        rw [← he1, ← hu1']; exact hu1
      · intro hu
        have hmem_evSet : (ed, u) ∈ evSet := Finset.mem_biUnion.mpr ⟨ed, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
        have hu_t : u ∈ times := Finset.mem_image.mpr ⟨(ed, u), hmem_evSet, rfl⟩
        have hu_rng : u ∈ Set.range (times.orderEmbOfFin rfl) := by rw [times.range_orderEmbOfFin rfl]; exact hu_t
        rcases Set.mem_range.mp hu_rng with ⟨i, hi⟩
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, Prod.ext ?_ hi⟩
        have hmem_i : (ed, times.orderEmbOfFin rfl i) ∈ evSet := by rwa [hi]
        exact ((huniq_ed _ (times.orderEmbOfFin_mem rfl i)).choose_spec.2 ed hmem_i).symm
    have hev_rng : ∀ r ∈ ev, 0 < r.2 ∧ r.2 ≤ β := fun ⟨ed, u⟩ h => hBells_rng ed.1 ω u ((hev_iff ed u).mp h)
    have hev_ord : ev.Pairwise (fun r₁ r₂ => r₁.2 < r₂.2) :=
      List.pairwise_map.mpr ((List.pairwise_lt_finRange times.card).imp fun h => (times.orderEmbOfFin rfl).strictMono h)
    have hbox_eq : boxPermOfCounts d R₀ (max R₀ R_b) (le_max_left R₀ R_b) q_top
        (fun ed q => ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card) =
        (ev.map (fun r => latSwap r.1.1)).reverse.prod := by
      refine boxPermOfCounts_eq_of_sorted_events (le_max_left R₀ R_b) hq_pos ev
        (fun r hr => ⟨(hev_rng r hr).1, le_trans (hev_rng r hr).2 hβ_le_q⟩) hev_ord _ fun ed q => ?_
      have hnd : (ev.filter (fun p => p.1 = ed ∧ p.2 ≤ (q : ℝ))).Nodup :=
        List.Nodup.filter _ (List.Nodup.map (fun i₁ i₂ h => (times.orderEmbOfFin rfl).injective (congrArg Prod.snd h))
          (List.nodup_finRange _))
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun u _ => (ed, u))
        (fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨hu_b, _, hu_q⟩
          rw [List.mem_toFinset, List.mem_filter]; exact ⟨(hev_iff ed u).mpr hu_b, by simp [hu_q]⟩)
        (fun _ _ _ _ h => congrArg Prod.snd h)
        (fun p hp => by
          rw [List.mem_toFinset, List.mem_filter] at hp
          simp only [decide_eq_true_eq] at hp
          have hu_b : p.2 ∈ bells ed.1 ω := (hev_iff ed p.2).mp (hp.2.1 ▸ hp.1)
          exact ⟨p.2, Finset.mem_filter.mpr ⟨hu_b, (hBells_rng ed.1 ω p.2 hu_b).1, hp.2.2⟩,
            Prod.ext hp.2.1.symm rfl⟩)
    rw [hbox_eq]
    -- Split `ev` into `ev.filter (0 < · ≤ a_fin)` ++ `ev.filter (a_fin < ·)`!
    have hsplit_gen : ∀ L : List (boxEdges d R₀ × ℝ),
        (∀ r ∈ L, 0 < r.2 ∧ r.2 ≤ β) → L.Pairwise (fun r₁ r₂ => r₁.2 < r₂.2) →
        L = L.filter (fun r => 0 < r.2 ∧ r.2 ≤ a_fin) ++ L.filter (fun r => a_fin < r.2) := by
      intro L hL_rng hL_ord
      induction L with
      | nil => simp
      | cons r rs ihL =>
        rw [List.pairwise_cons] at hL_ord
        have ih' := ihL (fun x hx => hL_rng x (List.mem_cons_of_mem r hx)) hL_ord.2
        have hr0 : 0 < r.2 := (hL_rng r List.mem_cons_self).1
        simp only [List.filter_cons]
        by_cases hra : r.2 ≤ a_fin
        · have h1 : 0 < r.2 ∧ r.2 ≤ a_fin := ⟨hr0, hra⟩
          have h2 : ¬ (a_fin < r.2) := not_lt.mpr hra
          rw [decide_eq_true h1, decide_eq_false h2]
          simp only [↓reduceIte, Bool.false_eq_true, List.cons_append]
          exact congrArg (List.cons r) ih'
        · have h1 : ¬ (0 < r.2 ∧ r.2 ≤ a_fin) := fun h => hra h.2
          have h2 : a_fin < r.2 := not_le.mp hra
          have hnil : rs.filter (fun x => 0 < x.2 ∧ x.2 ≤ a_fin) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx => by
              simp only [decide_eq_true_eq, not_and]; intro _ hxa; linarith [hL_ord.1 x hx]
          rw [decide_eq_false h1, decide_eq_true h2]
          simp only [↓reduceIte, Bool.false_eq_true, hnil, List.nil_append]
          conv_lhs => rw [ih', hnil, List.nil_append]
    have hsplit : ev = ev.filter (fun r => 0 < r.2 ∧ r.2 ≤ a_fin) ++ ev.filter (fun r => a_fin < r.2) :=
      hsplit_gen ev hev_rng hev_ord
    rw [hsplit, List.map_append, List.reverse_append, List.prod_append, Equiv.Perm.mul_apply,
      hR_c R₀ hR₀ ev hev_rng hev_ord hev_iff]
    -- All remaining bells with `a_fin < r.2 ≤ β` do not touch `π β ω x` by `hquiet_end`!
    have hfix_tail : ∀ L : List (boxEdges d R₀ × ℝ),
        (∀ r ∈ L, ¬ latTouches r.1.1 (π β ω x)) →
        ((L.map (fun r => latSwap r.1.1)).reverse.prod) (π β ω x) = π β ω x := by
      intro L hL
      induction L with
      | nil => simp
      | cons r rs ihL =>
        simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Equiv.Perm.mul_apply]
        have hnt := hL r List.mem_cons_self
        have hsw : latSwap r.1.1 (π β ω x) = π β ω x :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hnt (Or.inl h)) (fun h => hnt (Or.inr h))
        rw [hsw]
        exact ihL fun y hy => hL y (List.mem_cons_of_mem r hy)
    refine hfix_tail _ fun r hr => ?_
    rw [List.mem_filter] at hr; simp only [decide_eq_true_eq] at hr
    intro ht
    have hle := hquiet_end r.1.1 ht r.2 ((hev_iff r.1 r.2).mp hr.1) (hev_rng r hr.1).2
    linarith [hr.2]
  -- Pick `R_ω` covering all iterates `(π β ω)^[m] (a i)` for `i : Fin j`, `m < n₀`:
  let pts : Finset (LatV d) :=
    (Finset.univ : Finset (Fin j)).biUnion (fun i =>
      (Finset.range n₀).image (fun m => (π β ω : LatV d → LatV d)^[m] (a i)))
  let R_ω : ℕ := pts.sup (fun x => (hsingle x).choose)
  refine tendsto_atTop_of_eventually_const (i₀ := R_ω) fun R₀ hR₀ => ?_
  set τ_R := boxPermOfCounts d R₀ (max R₀ R_b) (le_max_left R₀ R_b) q_top
    (fun ed q => ((bells ed.1 ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card)
  have hiter_eq : ∀ (i : Fin j) (m : ℕ), m ≤ n₀ →
      (τ_R : LatV d → LatV d)^[m] (a i) = (π β ω : LatV d → LatV d)^[m] (a i) := by
    intro i m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hmem : (π β ω : LatV d → LatV d)^[m] (a i) ∈ pts :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩⟩
      have hge : (hsingle ((π β ω : LatV d → LatV d)^[m] (a i))).choose ≤ R₀ :=
        le_trans (Finset.le_sup (f := fun x => (hsingle x).choose) hmem) hR₀
      exact (hsingle _).choose_spec R₀ hge
  have hind_iff : indLocPerm n₀ a Pt τ_R ↔ indLocPerm n₀ a Pt (π β ω) := by
    unfold indLocPerm
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i m hm1 hmn => by rw [← hiter_eq i m hmn]; exact h1 i m hm1 hmn, fun i₁ i₂ => ?_⟩
      rw [h2 i₁ i₂]
      exact or_congr (exists_congr fun m => and_congr_right fun hm => by rw [hiter_eq i₁ m hm])
        (exists_congr fun m => and_congr_right fun hm => by rw [hiter_eq i₂ m hm])
    · rintro ⟨h1, h2⟩
      refine ⟨fun i m hm1 hmn => by rw [hiter_eq i m hmn]; exact h1 i m hm1 hmn, fun i₁ i₂ => ?_⟩
      rw [h2 i₁ i₂]
      exact or_congr (exists_congr fun m => and_congr_right fun hm => by rw [hiter_eq i₁ m hm])
        (exists_congr fun m => and_congr_right fun hm => by rw [hiter_eq i₂ m hm])
  dsimp only [gLoc_μ, gNoBox_μ]
  by_cases hp : indLocPerm n₀ a Pt (π β ω)
  · rw [ite_eq_left (hind_iff.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (fun h => hp (hind_iff.mp h)), ite_eq_right hp]

/-- Step C3b Part 2: On `(Ω, μ)`, as `n₀ → ∞`, `E_μ[gNoBox(n₀)]` converges to the target
infinite-volume partition integral `∫ ω, 1_{free ∧ blocks = Pt} * infY ∂μ`. -/
theorem inf_noBox_tendsto_target {d j r : ℕ} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatE d → Ω → Finset ℝ)
    (hCount_meas : ∀ ed s t', Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card))
    (π : ℝ → Ω → Equiv.Perm (LatV d))
    (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (a : Fin j → LatV d) (b : Fin r → LatE d)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hY_nn : ∀ p, 0 ≤ Y p) (hY_le : ∀ p, Y p ≤ M)
    (Pt : FinPart j) :
    let infY : Ω → ℝ := fun ω => Y (fun i q => ((bells (b i) ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card)
    let free : Ω → LatV d → Prop := fun ω x => ∀ k : ℕ, 0 < k → (π β ω : LatV d → LatV d)^[k] x ≠ x
    let same : Ω → LatV d → LatV d → Prop := fun ω x y =>
      ∃ m n : ℕ, (π β ω : LatV d → LatV d)^[m] x = (π β ω : LatV d → LatV d)^[n] y
    let blocks : Ω → Finset (Finset (Fin j)) := fun ω =>
      Finset.univ.image (fun i : Fin j => Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)))
    let gNoBox_μ : ℕ → Ω → ℝ := fun n₀ ω => if indLocPerm n₀ a Pt (π β ω) then infY ω else 0
    Filter.Tendsto (fun n₀ : ℕ => ∫ ω, gNoBox_μ n₀ ω ∂μ) Filter.atTop
      (nhds (∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val then infY ω else 0) ∂μ)) := by
  intro infY free same blocks gNoBox_μ
  have hM_nn : 0 ≤ M := le_trans (hY_nn (fun _ _ => 0)) (hY_le (fun _ _ => 0))
  have hinfY_m : Measurable infY :=
    hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => hCount_meas (b i) 0 (q : ℝ))
  -- Measurability of `ω ↦ (π β ω)^[m] x` by induction on `m` (using countability of `LatV d`):
  have hiter_m : ∀ (m : ℕ) (x : LatV d), Measurable (fun ω => (π β ω : LatV d → LatV d)^[m] x) := by
    intro m
    induction m with
    | zero => intro x; exact measurable_const
    | succ m ih =>
      intro x
      haveI : MeasurableSingletonClass (LatV d) := inferInstance
      intro s _
      have hpre : (fun ω => (π β ω : LatV d → LatV d)^[m + 1] x) ⁻¹' s =
          ⋃ y : LatV d, {ω | (π β ω : LatV d → LatV d)^[m] x = y} ∩ {ω | π β ω y ∈ s} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Function.iterate_succ_apply']
        exact ⟨fun h => ⟨(π β ω : LatV d → LatV d)^[m] x, rfl, h⟩, fun ⟨y, hy, hs⟩ => hy ▸ hs⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun y =>
        (ih x (measurableSet_singleton y)).inter (hπ_meas β y MeasurableSet.of_discrete)
  have hgNoBox_m : ∀ n₀ : ℕ, Measurable (gNoBox_μ n₀) := fun n₀ => by
    have hset : MeasurableSet {ω | indLocPerm n₀ a Pt (π β ω)} := by
      have heq : {ω | indLocPerm n₀ a Pt (π β ω)} =
          (⋂ i : Fin j, ⋂ m : Fin n₀, {ω | (π β ω : LatV d → LatV d)^[m.val + 1] (a i) ≠ a i}) ∩
          (⋂ i₁ : Fin j, ⋂ i₂ : Fin j,
            if ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B then
              (⋃ m : Fin (n₀ + 1), {ω | (π β ω : LatV d → LatV d)^[m.val] (a i₁) = a i₂}) ∪
              (⋃ m : Fin (n₀ + 1), {ω | (π β ω : LatV d → LatV d)^[m.val] (a i₂) = a i₁})
            else
              ((⋃ m : Fin (n₀ + 1), {ω | (π β ω : LatV d → LatV d)^[m.val] (a i₁) = a i₂}) ∪
               (⋃ m : Fin (n₀ + 1), {ω | (π β ω : LatV d → LatV d)^[m.val] (a i₂) = a i₁}))ᶜ) := by
        ext ω
        simp only [indLocPerm, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
          Set.mem_iUnion, Set.mem_compl_iff]
        refine and_congr ?_ (forall_congr' fun i₁ => forall_congr' fun i₂ => ?_)
        · constructor
          · intro h i m; exact h i (m.val + 1) (Nat.succ_pos _) m.isLt
          · intro h i m hm1 hmn
            have h' := h i ⟨m - 1, by omega⟩
            rwa [Nat.sub_add_cancel hm1] at h'
        · by_cases hB : ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B
          · rw [ite_eq_left hB]
            simp only [hB, true_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq]
            exact or_congr
              ⟨fun ⟨m, hm, heq⟩ => ⟨⟨m, Nat.lt_succ_of_le hm⟩, heq⟩, fun ⟨m, heq⟩ => ⟨m.val, Nat.le_of_lt_succ m.isLt, heq⟩⟩
              ⟨fun ⟨m, hm, heq⟩ => ⟨⟨m, Nat.lt_succ_of_le hm⟩, heq⟩, fun ⟨m, heq⟩ => ⟨m.val, Nat.le_of_lt_succ m.isLt, heq⟩⟩
          · rw [ite_eq_right hB]
            simp only [hB, false_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq]
            exact not_congr (or_congr
              ⟨fun ⟨m, hm, heq⟩ => ⟨⟨m, Nat.lt_succ_of_le hm⟩, heq⟩, fun ⟨m, heq⟩ => ⟨m.val, Nat.le_of_lt_succ m.isLt, heq⟩⟩
              ⟨fun ⟨m, hm, heq⟩ => ⟨⟨m, Nat.lt_succ_of_le hm⟩, heq⟩, fun ⟨m, heq⟩ => ⟨m.val, Nat.le_of_lt_succ m.isLt, heq⟩⟩)
      rw [heq]
      refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun (m : Fin n₀) =>
        (hiter_m (m.val + 1) (a i) (measurableSet_singleton (a i))).compl).inter ?_
      refine MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ => ?_
      have hU : MeasurableSet ((⋃ m : Fin (n₀ + 1), {ω | (π β ω : LatV d → LatV d)^[m.val] (a i₁) = a i₂}) ∪
          (⋃ m : Fin (n₀ + 1), {ω | (π β ω : LatV d → LatV d)^[m.val] (a i₂) = a i₁})) :=
        (MeasurableSet.iUnion fun (m : Fin (n₀ + 1)) => hiter_m m.val (a i₁) (measurableSet_singleton (a i₂))).union
          (MeasurableSet.iUnion fun (m : Fin (n₀ + 1)) => hiter_m m.val (a i₂) (measurableSet_singleton (a i₁)))
      split_ifs; exact hU; exact hU.compl
    exact Measurable.ite hset hinfY_m measurable_const
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n₀ => (hgNoBox_m n₀).aestronglyMeasurable) (integrable_const M)
    (fun n₀ => Filter.Eventually.of_forall fun ω => by
      dsimp only [gNoBox_μ]
      split_ifs
      · rw [Real.norm_of_nonneg (hY_nn _)]; exact hY_le _
      · rw [norm_zero]; exact hM_nn) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  -- Pointwise stabilization for EVERY `ω : Ω`!
  by_cases hfree : ∀ i : Fin j, free ω (a i)
  · -- When all `a i` are free, `same ω (a i₁) (a i₂) ↔ (∃ m, π^[m] (a i₁) = a i₂) ∨ (∃ m, π^[m] (a i₂) = a i₁)`!
    have hsame_iff : ∀ i₁ i₂ : Fin j,
        same ω (a i₁) (a i₂) ↔
          (∃ m : ℕ, (π β ω : LatV d → LatV d)^[m] (a i₁) = a i₂) ∨
          (∃ m : ℕ, (π β ω : LatV d → LatV d)^[m] (a i₂) = a i₁) := by
      intro i₁ i₂; constructor
      · rintro ⟨m, n, heq⟩
        rcases le_total n m with hnm | hmn
        · left; refine ⟨m - n, (π β ω).injective.iterate n ?_⟩
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hnm]; exact heq
        · right; refine ⟨n - m, (π β ω).injective.iterate m ?_⟩
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn]; exact heq.symm
      · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
        · exact ⟨m, 0, hm⟩
        · exact ⟨0, m, hm.symm⟩
    let wit (p : Fin j × Fin j) : ℕ :=
      if h : (∃ m : ℕ, (π β ω : LatV d → LatV d)^[m] (a p.1) = a p.2) ∨
             (∃ m : ℕ, (π β ω : LatV d → LatV d)^[m] (a p.2) = a p.1)
      then
        if h1 : ∃ m : ℕ, (π β ω : LatV d → LatV d)^[m] (a p.1) = a p.2 then h1.choose
        else (h.resolve_left h1).choose
      else 0
    let N_ω : ℕ := Finset.univ.sup wit
    refine tendsto_atTop_of_eventually_const (i₀ := N_ω) fun n₀ hn₀ => ?_
    have hsame_n0 : ∀ i₁ i₂ : Fin j,
        same ω (a i₁) (a i₂) ↔
          (∃ m ≤ n₀, (π β ω : LatV d → LatV d)^[m] (a i₁) = a i₂) ∨
          (∃ m ≤ n₀, (π β ω : LatV d → LatV d)^[m] (a i₂) = a i₁) := by
      intro i₁ i₂; constructor
      · intro hs
        have h := (hsame_iff i₁ i₂).mp hs
        have hle : wit (i₁, i₂) ≤ n₀ := le_trans (Finset.le_sup (f := wit) (Finset.mem_univ (i₁, i₂))) hn₀
        dsimp only [wit] at hle; rw [dite_eq_left h] at hle
        by_cases h1 : ∃ m : ℕ, (π β ω : LatV d → LatV d)^[m] (a i₁) = a i₂
        · rw [dite_eq_left h1] at hle; exact Or.inl ⟨h1.choose, hle, h1.choose_spec⟩
        · rw [dite_eq_right h1] at hle; exact Or.inr ⟨(h.resolve_left h1).choose, hle, (h.resolve_left h1).choose_spec⟩
      · rintro (⟨m, _, hm⟩ | ⟨m, _, hm⟩)
        · exact (hsame_iff i₁ i₂).mpr (Or.inl ⟨m, hm⟩)
        · exact (hsame_iff i₁ i₂).mpr (Or.inr ⟨m, hm⟩)
    -- Show `same ω (a ·) (a ·)` is an equivalence relation, hence `(∀ i₁ i₂, (∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B) ↔ same) ↔ blocks ω = Pt.val`!
    have hsame_refl : ∀ i : Fin j, same ω (a i) (a i) := fun i => ⟨0, 0, rfl⟩
    have hsame_symm : ∀ {i₁ i₂ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₁) :=
      fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
    have hsame_trans : ∀ {i₁ i₂ i₃ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₃) → same ω (a i₁) (a i₃) := by
      rintro i₁ i₂ i₃ ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩
      refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
      rw [add_comm m₁ m₂, Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
        Function.iterate_add_apply, h2, ← Function.iterate_add_apply]
    have hblk_iff : (∀ i₁ i₂ : Fin j, (∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B) ↔ same ω (a i₁) (a i₂)) ↔
        blocks ω = Pt.val := by
      constructor
      · intro h
        ext B; simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨B₀, ⟨hB₀, hiB₀⟩, _⟩ := Pt.property.2 i
          have hBeq : Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)) = B₀ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← h i k]
            exact ⟨fun ⟨B', hB', hi', hk'⟩ => ((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB₀, hiB₀⟩) ▸ hk',
              fun hk => ⟨B₀, hB₀, hiB₀, hk⟩⟩
          rwa [hBeq]
        · intro hB
          obtain ⟨i, hi⟩ := Pt.property.1 B hB
          refine ⟨i, ?_⟩
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← h i k]
          exact ⟨fun ⟨B', hB', hi', hk'⟩ => ((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB, hi⟩) ▸ hk',
            fun hk => ⟨B, hB, hi, hk⟩⟩
      · intro hEq i₁ i₂
        rw [← hEq]; simp only [blocks, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨i₀, rfl⟩, h1, h2⟩
          exact hsame_trans (hsame_symm (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
        · intro hs
          exact ⟨Finset.univ.filter (fun k : Fin j => same ω (a i₁) (a k)), ⟨i₁, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_refl i₁⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    have hind_eq : indLocPerm n₀ a Pt (π β ω) ↔ ((∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val) := by
      unfold indLocPerm
      refine ⟨fun ⟨_, h2⟩ => ⟨hfree, hblk_iff.mp fun i₁ i₂ => (h2 i₁ i₂).trans (hsame_n0 i₁ i₂).symm⟩,
        fun ⟨_, h2⟩ => ⟨fun i m hm1 _ => hfree i m hm1,
          fun i₁ i₂ => (hblk_iff.mpr h2 i₁ i₂).trans (hsame_n0 i₁ i₂)⟩⟩
    dsimp only [gNoBox_μ]
    by_cases hp : (∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val
    · rw [ite_eq_left (hind_eq.mpr hp), ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp (hind_eq.mp h)), ite_eq_right hp]
  · -- Some `a i₀` has a finite cycle of length `k₀ > 0`: for all `n₀ ≥ k₀`, both sides are `0`!
    push Not at hfree
    rcases hfree with ⟨i₀, hnotf⟩
    dsimp only [free] at hnotf; push Not at hnotf
    rcases hnotf with ⟨k₀, hk₀_pos, hk₀_eq⟩
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n₀ hn₀ => ?_
    have hnot1 : ¬ indLocPerm n₀ a Pt (π β ω) := fun h => h.1 i₀ k₀ hk₀_pos hn₀ hk₀_eq
    have hnot2 : ¬ ((∀ i : Fin j, free ω (a i)) ∧ blocks ω = Pt.val) := fun h => h.1 i₀ k₀ hk₀_pos hk₀_eq
    dsimp only [gNoBox_μ]
    rw [ite_eq_right hnot1, ite_eq_right hnot2]

end

end TothWeightedMultipleArcs.InfiniteVolumeMatch
