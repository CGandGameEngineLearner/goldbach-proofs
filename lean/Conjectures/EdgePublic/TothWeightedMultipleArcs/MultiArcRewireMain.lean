import Mathlib
import Conjectures.EdgePublic.TothWeightedMultipleArcs.MultiArcBound

/-!
  Step 2c for `TothWeightedMultipleArcs`:
  Proves `unifK_multiArcDev_sq_le`: the uniform `S_k`-rewired second moment of `multiArcDev`
  is bounded by a constant `C(j, G, M_w)` times:
    `1 / G^2 + 1 / k + maxUncut^2 + (cutMass - η)^2 + ∑_x segWeight(x)^2
     + ∑_i ∑_x coordSegWeight(i, x)^2 + ∑_i uncutCycleSq(i) + ∑_Pt (partTotalWeight Pt - μ Pt)^2`.
-/

namespace TothWeightedMultipleArcs.MultiArcRewireMain

open Finset
open Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open TothWeightedMultipleArcs.EditReduction
open TothWeightedMultipleArcs.GridArcRewire
open TothWeightedMultipleArcs.MultiArcBound
open scoped BigOperators Classical

/-- Cauchy-Schwarz for finite sums: `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

/-- `unifK k` is invariant under pre/post-composition by a fixed permutation and inversion. -/
lemma unifK_comp_equiv {k : ℕ} (e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k))
    (f : Equiv.Perm (Fin k) → ℝ) :
    unifK k (fun τ => f (e τ)) = unifK k f := by
  unfold unifK
  congr 1
  exact Fintype.sum_equiv e (fun τ => f (e τ)) f (fun _ => rfl)

/-- 1-dimensional specialization of `unifK_tensor_box_sq_le`: for `f : Fin k → ℝ` (`f ≥ 0`)
and any `A : Finset (Fin k)`, the `unifK k` variance of `∑ x, if w x ∈ A then f x else 0`
around `(∑ x, f x) * (A.card / k)` is at most `64 / k * (∑ x, f x)^2 + 2 * ∑ x, (f x)^2`. -/
lemma unifK_1d_box_sq_le {k : ℕ} (hk : 8 ≤ k) (A : Finset (Fin k))
    (f : Fin k → ℝ) (hf : ∀ x, 0 ≤ f x) :
    unifK k (fun w =>
      ((∑ x : Fin k, if w x ∈ A then f x else 0) -
        (∑ x : Fin k, f x) * ((A.card : ℝ) / (k : ℝ))) ^ 2) ≤
      64 / (k : ℝ) * (∑ x : Fin k, f x) ^ 2 + 2 * ∑ x : Fin k, (f x) ^ 2 := by
  have hk0 : 0 < k := by omega
  have h8 : 8 * 1 ^ 2 ≤ k := by omega
  let Q : Fin 1 → Finset (Fin k) := fun _ => A
  let M : (Fin 1 → Fin k) → ℝ := fun s => f (s 0)
  have hM_nn : ∀ s, 0 ≤ M s := fun s => hf (s 0)
  have hM_hol : ∀ s, ¬ Function.Injective s → M s = 0 := fun s hni => by
    exfalso; apply hni; intro a b _; exact Subsingleton.elim a b
  have hmain := unifK_tensor_box_sq_le hk0 h8 Q M hM_nn hM_hol
  -- Rewrite sums over `Fin 1 → Fin k` as sums over `Fin k` via `Equiv.funUnique (Fin 1) (Fin k)`:
  let e1 : (Fin 1 → Fin k) ≃ Fin k := Equiv.funUnique (Fin 1) (Fin k)
  have hMtot : (∑ s : Fin 1 → Fin k, M s) = ∑ x : Fin k, f x :=
    Fintype.sum_equiv e1 M f (fun _ => rfl)
  have hprodQ : (∏ b : Fin 1, ((Q b).card : ℝ) / (k : ℝ)) = ((A.card : ℝ) / (k : ℝ)) := by
    simp [Q]
  have hSw : ∀ w : Equiv.Perm (Fin k),
      (∑ s : Fin 1 → Fin k, if ∀ b : Fin 1, w (s b) ∈ Q b then M s else 0) =
      ∑ x : Fin k, if w x ∈ A then f x else 0 := by
    intro w
    refine Fintype.sum_equiv e1 _ _ fun s => ?_
    simp [Q, M, e1]
  have hmarg : ∀ x : Fin k, (∑ s : Fin 1 → Fin k, if s 0 = x then M s else 0) = f x := by
    intro x
    rw [Fintype.sum_equiv e1 (fun s => if s 0 = x then M s else 0) (fun y => if y = x then f y else 0) (fun _ => rfl)]
    simp
  simp only [hSw, hMtot, hprodQ, Fin.sum_univ_one, hmarg] at hmain
  convert hmain using 2 <;> norm_num

private lemma sum_union_le_real {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hi : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_real {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_real (t a) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

/-- Grid-block intersection set for a fixed partition `Pt` and grid shape tuple `p : Fin j → GridShape G`. -/
noncomputable def blockGridSet {k G j : ℕ} (Pt : FinPart j) (p : Fin j → GridShape G) (b : Fin Pt.val.card) :
    Finset (Fin k) :=
  Finset.univ.filter (fun x : Fin k => ∀ i ∈ (partEnum Pt b).val, x ∈ gridTwoInt k G (p i))

set_option maxHeartbeats 800000 in
/-- Deterministic upper bound on `multiArcDev` at `σ' = σ * liftPerm T hT τ` with
`foataInv w_p = segPerm σ' T hT`, in terms of `w_p.symm` (which is uniform over `S_k`). -/
lemma multiArcDev_le_grid_errors {d l k G j : ℕ} (hk : 0 < k) (hG : 0 < G)
    (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (τ w_p : Equiv.Perm (Fin k))
    (hfoata : foataInv w_p = CutSegmentQ26.segPerm (σ * BoxReconnectQ25.liftPerm T hT τ) T hT)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (hw_nn : ∀ z, 0 ≤ w z)
    {M_w : ℝ} (hMw_nn : 0 ≤ M_w) (hw_sum : ∑ z : TorusModel.X d l, w z ≤ M_w)
    {η : ℝ} (hη_lo : 1 / 8 ≤ η) (_hη_hi : η ≤ 1)
    (μ : FinPart j → ℝ) (hμ_sum : ∑ Pt : FinPart j, |μ Pt| ≤ M_w) :
    let σ' := σ * BoxReconnectQ25.liftPerm T hT τ
    let wInv := w_p.symm
    let segW : Fin k → ℝ := CutSegmentQ26.segWeight σ T hT
    let cMass : ℝ := CutSegmentQ26.cutMass σ T hT
    let E_tens : ℝ := ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G,
      |(∑ s : Fin Pt.val.card → Fin k,
          if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
        partTotalWeight σ T hT shiftA w Pt *
          ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)|
    let E_seg : ℝ := ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G, ∑ b : Fin Pt.val.card,
      |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
        cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|
    let E_blkM : ℝ := ∑ i : Fin j, ∑ q : Fin G,
      |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
        (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|
    let E_blkS : ℝ := ∑ q : Fin G,
      |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then segW x else 0) -
        cMass * (((gridBlock k G q).card : ℝ) / (k : ℝ))|
    let S_marg : ℝ := ∑ i : Fin j, Real.sqrt (∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2)
    let S_seg : ℝ := Real.sqrt (∑ x : Fin k, (segW x) ^ 2)
    let S_uncut : ℝ := ∑ i : Fin j, Real.sqrt (uncutCycleSq σ T shiftA w i)
    let S_part : ℝ := ∑ Pt : FinPart j, |partTotalWeight σ T hT shiftA w Pt - μ Pt|
    multiArcDev σ' shiftA w η μ ≤
      S_uncut + M_w * 8 ^ j * CutSegmentQ26.maxUncut σ T +
      E_tens + S_part +
      4 * (j : ℝ) * (M_w * (1 / (G : ℝ) + 1 / (k : ℝ))) + 4 * E_blkM + 2 * S_marg +
      M_w * 8 ^ j * (E_seg + (j : ℝ) * |cMass - η| +
        4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg) := by
  intro σ' wInv segW cMass E_tens E_seg E_blkM E_blkS S_marg S_seg S_uncut S_part
  have hη_pos : 0 < η := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hsegW_nn : ∀ x : Fin k, 0 ≤ segW x := fun x => by
    dsimp only [segW, CutSegmentQ26.segWeight]; positivity
  have hcMass_le1 : cMass ≤ 1 := by
    dsimp only [cMass, CutSegmentQ26.cutMass, CutSegmentQ26.segWeight]
    rw [← Finset.sum_div, div_le_one hV_pos]
    have hcard_bi : (Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT)).card =
        ∑ x : Fin k, CutSegmentQ26.inLen σ T hT x := by
      rw [Finset.card_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab)]
      exact Finset.sum_congr rfl fun x _ => CutSegmentQ26.card_inArc σ T hT x
    rw [← Nat.cast_sum, ← hcard_bi]
    exact_mod_cast (Finset.card_le_univ _).trans_eq hcardV
  have hcMass_nn : 0 ≤ cMass := Finset.sum_nonneg fun x _ => hsegW_nn x
  have hcoord_nn : ∀ i x, 0 ≤ coordSegWeight σ T hT shiftA w i x := fun i x =>
    Finset.sum_nonneg fun z _ => by split_ifs; exact hw_nn z; exact le_rfl
  have hcoord_sum_le : ∀ i : Fin j, ∑ x : Fin k, coordSegWeight σ T hT shiftA w i x ≤ M_w := by
    intro i
    unfold coordSegWeight
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun z _ => ?_).trans hw_sum
    by_cases hex : ∃ x : Fin k, shiftA z i ∈ CutSegmentQ26.inArc σ T hT x
    · rcases hex with ⟨x₀, hx₀⟩
      rw [Finset.sum_eq_single x₀]
      · rw [ite_eq_left hx₀]
      · intro x _ hne; rw [ite_eq_right]; intro hx; exact hne (inArc_unique σ T hT hx hx₀)
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · push Not at hex
      rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (hex x))]
      exact hw_nn z
  have hsingle_coord_le : ∀ i x, coordSegWeight σ T hT shiftA w i x ≤
      Real.sqrt (∑ y : Fin k, (coordSegWeight σ T hT shiftA w i y) ^ 2) := by
    intro i x
    rw [← Real.sqrt_sq (hcoord_nn i x)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun y _ => sq_nonneg _) (Finset.mem_univ x))
  have hsingle_seg_le : ∀ x, segW x ≤ S_seg := by
    intro x
    rw [← Real.sqrt_sq (hsegW_nn x)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun y _ => sq_nonneg _) (Finset.mem_univ x))
  -- Nonnegativity of all RHS terms:
  have hS_uncut_nn : 0 ≤ S_uncut := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hmaxUncut_nn : 0 ≤ CutSegmentQ26.maxUncut σ T := by unfold CutSegmentQ26.maxUncut; positivity
  have hE_tens_nn : 0 ≤ E_tens := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS_part_nn : 0 ≤ S_part := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE_seg_nn : 0 ≤ E_seg := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE_blkM_nn : 0 ≤ E_blkM := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hE_blkS_nn : 0 ≤ E_blkS := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS_marg_nn : 0 ≤ S_marg := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hS_seg_nn : 0 ≤ S_seg := Real.sqrt_nonneg _
  set RHS_tot := S_uncut + M_w * 8 ^ j * CutSegmentQ26.maxUncut σ T +
      E_tens + S_part +
      4 * (j : ℝ) * (M_w * (1 / (G : ℝ) + 1 / (k : ℝ))) + 4 * E_blkM + 2 * S_marg +
      M_w * 8 ^ j * (E_seg + (j : ℝ) * |cMass - η| +
        4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg)
  have hRHS_nn : 0 ≤ RHS_tot := by positivity
  -- Apply `Real.sSup_le`:
  unfold multiArcDev
  apply Real.sSup_le _ hRHS_nn
  rintro v ⟨xs, ns, hns, hv⟩
  rw [hv]
  set I : Fin j → Finset (TorusModel.X d l) := fun i => arcP d l σ' (xs i) (ns i)
  -- Split into Case 1 (some `xs i₀` is on an uncut cycle) vs Case 2 (all `xs i` are on cut cycles):
  by_cases hall_cut : ∀ i : Fin j, ∃ s : Fin k, T s ∈ CyclicFourierFejer.cycleFinset σ' (xs i)
  · -- CASE 2: Every `I i` lies on a cut cycle of `σ'`!
    have hI_in_cut : ∀ i : Fin j, I i ⊆ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT) := by
      intro i y hy
      rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
      have hcy : CyclicFourierFejer.cycleFinset σ' ((σ' : TorusModel.X d l → TorusModel.X d l)^[m] (xs i)) =
          CyclicFourierFejer.cycleFinset σ' (xs i) :=
        CyclicFourierFejer.cycleFinset_eq_of_mem σ'
          ((CyclicFourierFejer.mem_cycleFinset_iff_exists_iterate σ' (xs i) _).mpr ⟨m, rfl⟩)
      have hmem' : (σ' : TorusModel.X d l → TorusModel.X d l)^[m] (xs i) ∈
          Finset.univ.biUnion (CutSegmentQ26.inArc σ' T hT) := by
        rw [CutSegmentQ26.biUnion_inArc_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy ▸ hall_cut i⟩
      rcases Finset.mem_biUnion.mp hmem' with ⟨s, _, hs⟩
      rw [inArc_mul_liftPerm] at hs
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hs⟩
    -- For each `i`, apply `cut_arc_sandwich` + `foata_arc_grid_sandwich`:
    have hsand : ∀ i : Fin j, ∃ (p_i : GridShape G) (qs_i : Fin 4 → Fin G) (j1_i j2_i : Fin k),
        let S_i : Finset (Fin k) := (gridTwoInt k G p_i).image w_p
        let R_i : Finset (Fin k) :=
          (Finset.univ.biUnion (fun t : Fin 4 => (gridBlock k G (qs_i t)).image w_p)) ∪ {j1_i, j2_i}
        S_i.biUnion (CutSegmentQ26.inArc σ T hT) ⊆ I i ∧
        I i ⊆ (S_i ∪ R_i).biUnion (CutSegmentQ26.inArc σ T hT) := by
      intro i
      obtain ⟨i₀, m, j₁, j₂, hm_le, hA_sub, hA_diff⟩ :=
        cut_arc_sandwich σ' T hT (xs i) (ns i) (hns i) (hall_cut i)
      rw [← hfoata] at hm_le
      obtain ⟨p_i, qs_i, hG_sub, hG_diff⟩ := foata_arc_grid_sandwich hk hG w_p i₀ m hm_le
      refine ⟨p_i, qs_i, j₁, j₂, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨s, hs, hys⟩
        have hs_arc : s ∈ (Finset.range m).image (fun r => ((CutSegmentQ26.segPerm σ' T hT) ^ r) i₀) := by
          rw [← hfoata]; exact hG_sub hs
        have hys' : y ∈ CutSegmentQ26.inArc σ' T hT s := by rwa [inArc_mul_liftPerm]
        exact hA_sub (Finset.mem_biUnion.mpr ⟨s, hs_arc, hys'⟩)
      · intro y hy
        by_cases hyA : y ∈ ((Finset.range m).image (fun r => ((CutSegmentQ26.segPerm σ' T hT) ^ r) i₀)).biUnion
            (CutSegmentQ26.inArc σ' T hT)
        · rcases Finset.mem_biUnion.mp hyA with ⟨s, hs, hys'⟩
          rw [inArc_mul_liftPerm] at hys'
          rw [← hfoata] at hs
          by_cases hsG : s ∈ (gridTwoInt k G p_i).image w_p
          · exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_union_left _ hsG, hys'⟩
          · have hsR : s ∈ Finset.univ.biUnion (fun t : Fin 4 => (gridBlock k G (qs_i t)).image w_p) :=
              hG_diff (Finset.mem_sdiff.mpr ⟨hs, hsG⟩)
            exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_union_right _ (Finset.mem_union_left _ hsR), hys'⟩
        · have hyD := hA_diff (Finset.mem_sdiff.mpr ⟨hy, hyA⟩)
          rcases Finset.mem_union.mp hyD with hy1 | hy2
          · rw [inArc_mul_liftPerm] at hy1
            exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_union_right _
              (Finset.mem_union_right _ (by simp)), hy1⟩
          · rw [inArc_mul_liftPerm] at hy2
            exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_union_right _
              (Finset.mem_union_right _ (by simp)), hy2⟩
    choose p qs j1 j2 hsand_spec using hsand
    let S : Fin j → Finset (Fin k) := fun i => (gridTwoInt k G (p i)).image w_p
    let R : Fin j → Finset (Fin k) := fun i =>
      (Finset.univ.biUnion (fun t : Fin 4 => (gridBlock k G (qs i t)).image w_p)) ∪ {j1 i, j2 i}
    -- Helper: bound `∑_{x ∈ R i} coordSegWeight i x` and `∑_{x ∈ R i} segW x`!
    have hR_coord : ∀ i : Fin j,
        ∑ x ∈ R i, coordSegWeight σ T hT shiftA w i x ≤
          4 * (M_w * (1 / (G : ℝ) + 1 / (k : ℝ))) +
          4 * (∑ q : Fin G,
            |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
              (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|) +
          2 * Real.sqrt (∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2) := by
      intro i
      have h1 : ∑ x ∈ R i, coordSegWeight σ T hT shiftA w i x ≤
          (∑ t : Fin 4, ∑ x ∈ (gridBlock k G (qs i t)).image w_p, coordSegWeight σ T hT shiftA w i x) +
          coordSegWeight σ T hT shiftA w i (j1 i) + coordSegWeight σ T hT shiftA w i (j2 i) := by
        have hu1 := sum_union_le_real
          (Finset.univ.biUnion (fun t : Fin 4 => (gridBlock k G (qs i t)).image w_p))
          {j1 i, j2 i} (coordSegWeight σ T hT shiftA w i) (hcoord_nn i)
        have hu2 := sum_biUnion_le_real (Finset.univ : Finset (Fin 4))
          (fun t : Fin 4 => (gridBlock k G (qs i t)).image w_p)
          (coordSegWeight σ T hT shiftA w i) (hcoord_nn i)
        have hu3 : ∑ x ∈ ({j1 i, j2 i} : Finset (Fin k)), coordSegWeight σ T hT shiftA w i x ≤
            coordSegWeight σ T hT shiftA w i (j1 i) + coordSegWeight σ T hT shiftA w i (j2 i) := by
          by_cases h12 : j1 i = j2 i
          · rw [h12, Finset.pair_eq_singleton, Finset.sum_singleton]; linarith [hcoord_nn i (j2 i)]
          · rw [Finset.sum_pair h12]
        linarith
      have hblk : ∀ t : Fin 4,
          ∑ x ∈ (gridBlock k G (qs i t)).image w_p, coordSegWeight σ T hT shiftA w i x ≤
            M_w * (1 / (G : ℝ) + 1 / (k : ℝ)) +
            ∑ q : Fin G,
              |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
                (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))| := by
        intro t
        have heq_img : ∑ x ∈ (gridBlock k G (qs i t)).image w_p, coordSegWeight σ T hT shiftA w i x =
            ∑ x : Fin k, if wInv x ∈ gridBlock k G (qs i t) then coordSegWeight σ T hT shiftA w i x else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, wInv]
          constructor
          · rintro ⟨a, ha, rfl⟩; simpa using ha
          · intro hx; exact ⟨w_p.symm x, hx, by simp⟩
        rw [heq_img]
        have htri := le_abs_self ((∑ x : Fin k, if wInv x ∈ gridBlock k G (qs i t) then coordSegWeight σ T hT shiftA w i x else 0) -
          (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ)))
        have hcard : ((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ) ≤ 1 / (G : ℝ) + 1 / (k : ℝ) := by
          have hc := card_gridBlock_le (k := k) hG (qs i t)
          rw [div_le_iff₀ hk_pos]
          calc ((gridBlock k G (qs i t)).card : ℝ) ≤ (k : ℝ) / (G : ℝ) + 1 := hc
            _ = (1 / (G : ℝ) + 1 / (k : ℝ)) * (k : ℝ) := by field_simp [hk_pos.ne', hG_pos.ne']
        have hmain_le : (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) *
            (((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ)) ≤ M_w * (1 / (G : ℝ) + 1 / (k : ℝ)) :=
          mul_le_mul (hcoord_sum_le i) hcard (by positivity) hMw_nn
        have herr_le : |(∑ x : Fin k, if wInv x ∈ gridBlock k G (qs i t) then coordSegWeight σ T hT shiftA w i x else 0) -
            (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ))| ≤
            ∑ q : Fin G,
              |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
                (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))| :=
          Finset.single_le_sum (f := fun q : Fin G =>
            |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
              (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (qs i t))
        linarith
      have hsum4 : (∑ t : Fin 4, ∑ x ∈ (gridBlock k G (qs i t)).image w_p, coordSegWeight σ T hT shiftA w i x) ≤
          4 * (M_w * (1 / (G : ℝ) + 1 / (k : ℝ)) +
            ∑ q : Fin G,
              |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
                (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|) := by
        calc _ ≤ ∑ _t : Fin 4, _ := Finset.sum_le_sum fun t _ => hblk t
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      linarith [h1, hsum4, hsingle_coord_le i (j1 i), hsingle_coord_le i (j2 i)]
    have hR_seg : ∀ i : Fin j,
        ∑ x ∈ R i, segW x ≤ 4 * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * E_blkS + 2 * S_seg := by
      intro i
      have h1 : ∑ x ∈ R i, segW x ≤
          (∑ t : Fin 4, ∑ x ∈ (gridBlock k G (qs i t)).image w_p, segW x) +
          segW (j1 i) + segW (j2 i) := by
        have hu1 := sum_union_le_real
          (Finset.univ.biUnion (fun t : Fin 4 => (gridBlock k G (qs i t)).image w_p))
          {j1 i, j2 i} segW hsegW_nn
        have hu2 := sum_biUnion_le_real (Finset.univ : Finset (Fin 4))
          (fun t : Fin 4 => (gridBlock k G (qs i t)).image w_p)
          segW hsegW_nn
        have hu3 : ∑ x ∈ ({j1 i, j2 i} : Finset (Fin k)), segW x ≤ segW (j1 i) + segW (j2 i) := by
          by_cases h12 : j1 i = j2 i
          · rw [h12, Finset.pair_eq_singleton, Finset.sum_singleton]; linarith [hsegW_nn (j2 i)]
          · rw [Finset.sum_pair h12]
        linarith
      have hblk : ∀ t : Fin 4,
          ∑ x ∈ (gridBlock k G (qs i t)).image w_p, segW x ≤ (1 / (G : ℝ) + 1 / (k : ℝ)) + E_blkS := by
        intro t
        have heq_img : ∑ x ∈ (gridBlock k G (qs i t)).image w_p, segW x =
            ∑ x : Fin k, if wInv x ∈ gridBlock k G (qs i t) then segW x else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, wInv]
          constructor
          · rintro ⟨a, ha, rfl⟩; simpa using ha
          · intro hx; exact ⟨w_p.symm x, hx, by simp⟩
        rw [heq_img]
        have htri := le_abs_self ((∑ x : Fin k, if wInv x ∈ gridBlock k G (qs i t) then segW x else 0) -
          cMass * (((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ)))
        have hcard : ((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ) ≤ 1 / (G : ℝ) + 1 / (k : ℝ) := by
          have hc := card_gridBlock_le (k := k) hG (qs i t)
          rw [div_le_iff₀ hk_pos]
          calc ((gridBlock k G (qs i t)).card : ℝ) ≤ (k : ℝ) / (G : ℝ) + 1 := hc
            _ = (1 / (G : ℝ) + 1 / (k : ℝ)) * (k : ℝ) := by field_simp [hk_pos.ne', hG_pos.ne']
        have hmain_le : cMass * (((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ)) ≤
            1 / (G : ℝ) + 1 / (k : ℝ) := by
          calc _ ≤ 1 * (1 / (G : ℝ) + 1 / (k : ℝ)) :=
                mul_le_mul hcMass_le1 hcard (by positivity) zero_le_one
            _ = _ := one_mul _
        have herr_le : |(∑ x : Fin k, if wInv x ∈ gridBlock k G (qs i t) then segW x else 0) -
            cMass * (((gridBlock k G (qs i t)).card : ℝ) / (k : ℝ))| ≤ E_blkS :=
          Finset.single_le_sum (f := fun q : Fin G =>
            |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then segW x else 0) -
              cMass * (((gridBlock k G q).card : ℝ) / (k : ℝ))|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (qs i t))
        linarith
      have hsum4 : (∑ t : Fin 4, ∑ x ∈ (gridBlock k G (qs i t)).image w_p, segW x) ≤
          4 * ((1 / (G : ℝ) + 1 / (k : ℝ)) + E_blkS) := by
        calc _ ≤ ∑ _t : Fin 4, _ := Finset.sum_le_sum fun t _ => hblk t
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      linarith [h1, hsum4, hsingle_seg_le (j1 i), hsingle_seg_le (j2 i)]
    -- Now decompose `lhs(I)` over `Pt : FinPart j` via `lhs_eq_sum_partTensor`!
    rw [lhs_eq_sum_partTensor σ T hT shiftA w I hI_in_cut, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    -- Bound each `Pt : FinPart j` term by splitting at `partTotalWeight Pt * ∏ b, |blockGridSet Pt p b| / k`:
    have hper_part : ∀ Pt : FinPart j,
        |(∑ s : Fin Pt.val.card → Fin k,
            if Function.Injective s then
              ∑ z : TorusModel.X d l,
                if (∀ i, shiftA z i ∈ I i) ∧
                   (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                      shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
                then w z else 0
            else 0) -
          μ Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ))| ≤
        (∑ z : TorusModel.X d l,
            if (∀ i, shiftA z i ∈ I i) ∧
               (∃ (s : Fin Pt.val.card → Fin k), Function.Injective s ∧
                 (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
                 ¬ (∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b))
            then w z else 0) +
        |(∑ s : Fin Pt.val.card → Fin k,
            if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
          partTotalWeight σ T hT shiftA w Pt *
            ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)| +
        |partTotalWeight σ T hT shiftA w Pt - μ Pt| +
        |μ Pt| * 8 ^ j *
          ((∑ b : Fin Pt.val.card,
              |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
                cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|) +
           (j : ℝ) * |cMass - η| +
           4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) +
           4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg) := by
      intro Pt
      let Q : Fin Pt.val.card → Finset (Fin k) := blockGridSet (k := k) Pt p
      let lhs_Pt := ∑ s : Fin Pt.val.card → Fin k,
        if Function.Injective s then
          ∑ z : TorusModel.X d l,
            if (∀ i, shiftA z i ∈ I i) ∧
               (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                  shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
            then w z else 0
        else 0
      let grid_Pt := ∑ s : Fin Pt.val.card → Fin k,
        if ∀ b, wInv (s b) ∈ Q b then partTensor σ T hT shiftA w Pt s else 0
      let prodQ := ∏ b : Fin Pt.val.card, ((Q b).card : ℝ) / (k : ℝ)
      let prodI := ∏ B ∈ Pt.val,
        ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
          (η * (TorusModel.V d l : ℝ))
      -- (1) `grid_Pt ≤ lhs_Pt` and `lhs_Pt - grid_Pt ≤ rem_Pt`:
      have hgrid_le_lhs : grid_Pt ≤ lhs_Pt ∧
          lhs_Pt - grid_Pt ≤ ∑ z : TorusModel.X d l,
            if (∀ i, shiftA z i ∈ I i) ∧
               (∃ (s : Fin Pt.val.card → Fin k), Function.Injective s ∧
                 (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
                 ¬ (∀ b, wInv (s b) ∈ Q b))
            then w z else 0 := by
        -- Notice: if `∀ b, wInv (s b) ∈ Q b`, then for every `b` and `i ∈ enum b`, `s b ∈ S i`,
        -- so `inArc (s b) ⊆ (S i).biUnion inArc ⊆ I i`, hence `∀ i, shiftA z i ∈ I i` holds automatically!
        have hQ_imp_I : ∀ (s : Fin Pt.val.card → Fin k) (z : TorusModel.X d l),
            (∀ b, wInv (s b) ∈ Q b) →
            (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) →
            ∀ i : Fin j, shiftA z i ∈ I i := by
          intro s z hsQ hza i
          obtain ⟨B, ⟨hB, hiB⟩, _⟩ := Pt.property.2 i
          let b := (partEnum Pt).symm ⟨B, hB⟩
          have hBeq : (partEnum Pt b).val = B := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B, hB⟩)
          have hmem_Q : wInv (s b) ∈ Q b := hsQ b
          have hmem_U : wInv (s b) ∈ gridTwoInt k G (p i) :=
            (Finset.mem_filter.mp hmem_Q).2 i (hBeq.symm ▸ hiB)
          have hmem_S : s b ∈ S i :=
            Finset.mem_image.mpr ⟨wInv (s b), hmem_U, by simp [wInv]⟩
          exact (hsand_spec i).1 (Finset.mem_biUnion.mpr ⟨s b, hmem_S, hza b i (hBeq.symm ▸ hiB)⟩)
        constructor
        · dsimp only [grid_Pt, lhs_Pt]
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hsQ : ∀ b, wInv (s b) ∈ Q b
          · rw [ite_eq_left hsQ]; unfold partTensor
            split_ifs with hsinj
            · refine Finset.sum_le_sum fun z _ => ?_
              by_cases hza : ∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)
              · rw [ite_eq_left hza, ite_eq_left ⟨hQ_imp_I s z hsQ hza, hza⟩]
              · rw [ite_eq_right hza, ite_eq_right (fun h => hza h.2)]
            · exact le_rfl
          · rw [ite_eq_right hsQ]
            split_ifs
            · exact Finset.sum_nonneg fun z _ => by split_ifs; exact hw_nn z; exact le_rfl
            · exact le_rfl
        · dsimp only [lhs_Pt, grid_Pt]
          rw [← Finset.sum_sub_distrib]
          have hrewrite : (∑ s : Fin Pt.val.card → Fin k,
              ((if Function.Injective s then
                  ∑ z : TorusModel.X d l,
                    if (∀ i, shiftA z i ∈ I i) ∧
                       (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                          shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
                    then w z else 0
                else 0) -
               (if ∀ b, wInv (s b) ∈ Q b then partTensor σ T hT shiftA w Pt s else 0))) =
              ∑ z : TorusModel.X d l, ∑ s : Fin Pt.val.card → Fin k,
                if Function.Injective s ∧ (∀ i, shiftA z i ∈ I i) ∧
                   (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                      shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
                   ¬ (∀ b, wInv (s b) ∈ Q b)
                then w z else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            unfold partTensor
            by_cases hsinj : Function.Injective s
            · by_cases hsQ : ∀ b, wInv (s b) ∈ Q b
              · have hrhs0 : (∑ z : TorusModel.X d l,
                    if Function.Injective s ∧ (∀ i, shiftA z i ∈ I i) ∧
                      (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
                      ¬ (∀ b, wInv (s b) ∈ Q b) then w z else 0) = 0 :=
                  Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => h.2.2.2 hsQ
                rw [hrhs0, ite_eq_left hsinj, ite_eq_left hsQ, ite_eq_left hsinj, sub_eq_zero]
                refine Finset.sum_congr rfl fun z _ => ?_
                by_cases hza : ∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)
                · rw [ite_eq_left ⟨hQ_imp_I s z hsQ hza, hza⟩, ite_eq_left hza]
                · rw [ite_eq_right (fun h => hza h.2), ite_eq_right hza]
              · simp only [hsinj, hsQ, ↓reduceIte, not_false_eq_true, and_true, sub_zero, true_and]
            · simp [hsinj]
          rw [hrewrite]
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hex : (∀ i, shiftA z i ∈ I i) ∧
              ∃ s : Fin Pt.val.card → Fin k, Function.Injective s ∧
                (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
                ¬ (∀ b, wInv (s b) ∈ Q b)
          · rw [ite_eq_left hex]
            rcases hex with ⟨hzI, s₀, hs0_inj, hs0_arc, hs0_nQ⟩
            rw [Finset.sum_eq_single s₀]
            · rw [ite_eq_left ⟨hs0_inj, hzI, hs0_arc, hs0_nQ⟩]
            · intro s _ hne
              rw [ite_eq_right]
              intro hs
              apply hne
              funext b
              obtain ⟨i_b, hib⟩ := Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property
              exact inArc_unique σ T hT (hs.2.2.1 b i_b hib) (hs0_arc b i_b hib)
            · intro h; exact absurd (Finset.mem_univ s₀) h
          · rw [ite_eq_right hex]
            refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
            rw [ite_eq_right]
            intro hs
            exact hex ⟨hs.2.1, s, hs.1, hs.2.2.1, hs.2.2.2⟩
      -- (2) Bound `|prodI - prodQ|` via `abs_prod_sub_prod_le`:
      have hprodI_close : |prodI - prodQ| ≤
          8 ^ j * ((∑ b : Fin Pt.val.card,
              |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) -
                cMass * (((Q b).card : ℝ) / (k : ℝ))|) +
            (j : ℝ) * |cMass - η| +
            4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) +
            4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg) := by
        let a_b : Fin Pt.val.card → ℝ := fun b =>
          ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ (partEnum Pt b).val, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ))
        let c_b : Fin Pt.val.card → ℝ := fun b => ((Q b).card : ℝ) / (k : ℝ)
        have hprodI_eq : prodI = ∏ b : Fin Pt.val.card, a_b b := by
          dsimp only [prodI, a_b]
          rw [← Finset.prod_attach Pt.val]
          exact (Fintype.prod_equiv (partEnum Pt) _ _ (fun _ => rfl)).symm
        have ha_le8 : ∀ b, |a_b b| ≤ 8 := by
          intro b
          have hnn : 0 ≤ a_b b := by dsimp only [a_b]; positivity
          rw [abs_of_nonneg hnn]
          dsimp only [a_b]
          have hcard_le : ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ (partEnum Pt b).val, x ∈ I i)).card : ℝ) ≤
              (TorusModel.V d l : ℝ) := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq hcardV
          rw [div_le_iff₀ (mul_pos hη_pos hV_pos)]
          nlinarith
        have hc_le8 : ∀ b, |c_b b| ≤ 8 := by
          intro b
          have hnn : 0 ≤ c_b b := by dsimp only [c_b]; positivity
          rw [abs_of_nonneg hnn]
          dsimp only [c_b]
          have hle1 : ((Q b).card : ℝ) / (k : ℝ) ≤ 1 := by
            rw [div_le_one hk_pos]
            exact_mod_cast (Q b).card_le_univ.trans_eq (Fintype.card_fin k)
          linarith
        have hper_b : ∀ b : Fin Pt.val.card, |a_b b - c_b b| ≤
            8 * (|(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b| +
              |cMass - η| +
              ∑ i ∈ (partEnum Pt b).val, (4 * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * E_blkS + 2 * S_seg)) := by
          intro b
          -- Sandwich `F_b := {x | ∀ i ∈ enum b, x ∈ I i}` between `((Q b).image w_p).biUnion inArc`
          -- and `((Q b).image w_p ∪ ⋃_{i ∈ enum b} R i).biUnion inArc`:
          set F_b := Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ (partEnum Pt b).val, x ∈ I i)
          have hlo_sub : ((Q b).image w_p).biUnion (CutSegmentQ26.inArc σ T hT) ⊆ F_b := by
            intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨s, hs, hxs⟩
            rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
            have huU : u ∈ gridTwoInt k G (p i) := (Finset.mem_filter.mp hu).2 i hi
            exact (hsand_spec i).1 (Finset.mem_biUnion.mpr ⟨w_p u, Finset.mem_image_of_mem w_p huU, hxs⟩)
          have hhi_sub : F_b ⊆ (((Q b).image w_p) ∪ (partEnum Pt b).val.biUnion R).biUnion
              (CutSegmentQ26.inArc σ T hT) := by
            intro x hx
            have hxI := (Finset.mem_filter.mp hx).2
            obtain ⟨i₀, hi₀⟩ := Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property
            rcases Finset.mem_biUnion.mp (hI_in_cut i₀ (hxI i₀ hi₀)) with ⟨s, _, hxs⟩
            refine Finset.mem_biUnion.mpr ⟨s, ?_, hxs⟩
            by_cases hsQ : wInv s ∈ Q b
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨wInv s, hsQ, by simp [wInv]⟩)
            · apply Finset.mem_union_right
              simp only [Q, blockGridSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hsQ
              rcases hsQ with ⟨i, hi, hi_notU⟩
              refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
              have hxi := (hsand_spec i).2 (hxI i hi)
              rcases Finset.mem_biUnion.mp hxi with ⟨s', hs', hxs'⟩
              have hss' : s = s' := inArc_unique σ T hT hxs hxs'
              subst hss'
              rcases Finset.mem_union.mp hs' with hsS | hsR
              · exfalso; apply hi_notU
                rcases Finset.mem_image.mp hsS with ⟨u, hu, hequ⟩
                have : wInv (w_p u) = u := by simp [wInv]
                rw [← hequ, this]; exact hu
              · exact hsR
          -- Convert cardinalities of `biUnion inArc` to sums of `segW`!
          have hcard_inArc : ∀ (A : Finset (Fin k)),
              ((A.biUnion (CutSegmentQ26.inArc σ T hT)).card : ℝ) / (TorusModel.V d l : ℝ) =
                ∑ s ∈ A, segW s := by
            intro A
            rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne => CutSegmentQ26.inArc_disjoint σ T hT hne),
              Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun s _ => ?_
            dsimp only [segW, CutSegmentQ26.segWeight]
            rw [CutSegmentQ26.card_inArc]
          have hlo_val : ∑ x : Fin k, (if wInv x ∈ Q b then segW x else 0) ≤
              (F_b.card : ℝ) / (TorusModel.V d l : ℝ) := by
            have h1 := hcard_inArc ((Q b).image w_p)
            have h2 : ∑ s ∈ (Q b).image w_p, segW s =
                ∑ x : Fin k, if wInv x ∈ Q b then segW x else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext x
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, wInv]
              constructor
              · rintro ⟨u, hu, rfl⟩; simpa using hu
              · intro hx; exact ⟨w_p.symm x, hx, by simp⟩
            rw [← h2, ← h1]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hlo_sub)) hV_pos.le
          have hhi_val : (F_b.card : ℝ) / (TorusModel.V d l : ℝ) ≤
              (∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) +
              ∑ i ∈ (partEnum Pt b).val, ∑ x ∈ R i, segW x := by
            have h1 := hcard_inArc (((Q b).image w_p) ∪ (partEnum Pt b).val.biUnion R)
            have h2 : (F_b.card : ℝ) / (TorusModel.V d l : ℝ) ≤
                ∑ s ∈ ((Q b).image w_p) ∪ (partEnum Pt b).val.biUnion R, segW s := by
              rw [← h1]
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hhi_sub)) hV_pos.le
            have h3 := sum_union_le_real ((Q b).image w_p) ((partEnum Pt b).val.biUnion R) segW hsegW_nn
            have h4 := sum_biUnion_le_real (partEnum Pt b).val R segW hsegW_nn
            have h5 : ∑ s ∈ (Q b).image w_p, segW s =
                ∑ x : Fin k, if wInv x ∈ Q b then segW x else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext x
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, wInv]
              constructor
              · rintro ⟨u, hu, rfl⟩; simpa using hu
              · intro hx; exact ⟨w_p.symm x, hx, by simp⟩
            linarith
          have hab_eq : a_b b - c_b b = ((F_b.card : ℝ) / (TorusModel.V d l : ℝ) - η * c_b b) / η := by
            have hab_def : a_b b = (F_b.card : ℝ) / (η * (TorusModel.V d l : ℝ)) := rfl
            rw [hab_def]
            field_simp [hη_pos.ne', hV_pos.ne']
          rw [hab_eq, abs_div, abs_of_pos hη_pos]
          have hinv_le8 : 1 / η ≤ 8 := by rw [div_le_iff₀ hη_pos]; linarith
          have hnum : |(F_b.card : ℝ) / (TorusModel.V d l : ℝ) - η * c_b b| ≤
              |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b| +
              |cMass - η| +
              ∑ i ∈ (partEnum Pt b).val, (4 * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * E_blkS + 2 * S_seg) := by
            have hcb_le1 : 0 ≤ c_b b ∧ c_b b ≤ 1 := by
              refine ⟨by dsimp only [c_b]; positivity, ?_⟩
              dsimp only [c_b]; rw [div_le_one hk_pos]
              exact_mod_cast (Q b).card_le_univ.trans_eq (Fintype.card_fin k)
            have hrem_le : ∑ i ∈ (partEnum Pt b).val, ∑ x ∈ R i, segW x ≤
                ∑ i ∈ (partEnum Pt b).val, (4 * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * E_blkS + 2 * S_seg) :=
              Finset.sum_le_sum fun i _ => hR_seg i
            have hdiff1 : |(F_b.card : ℝ) / (TorusModel.V d l : ℝ) -
                ∑ x : Fin k, if wInv x ∈ Q b then segW x else 0| ≤
                ∑ i ∈ (partEnum Pt b).val, (4 * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * E_blkS + 2 * S_seg) := by
              rw [abs_of_nonneg (by linarith)]; linarith
            have hdiff2 : |(cMass - η) * c_b b| ≤ |cMass - η| := by
              rw [abs_mul, abs_of_nonneg hcb_le1.1]
              exact mul_le_of_le_one_right (abs_nonneg _) hcb_le1.2
            have hdecomp : (F_b.card : ℝ) / (TorusModel.V d l : ℝ) - η * c_b b =
                ((F_b.card : ℝ) / (TorusModel.V d l : ℝ) -
                  ∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) +
                ((∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b) +
                (cMass - η) * c_b b := by ring
            rw [hdecomp]
            have t1 := abs_add_le
              (((F_b.card : ℝ) / (TorusModel.V d l : ℝ) -
                  ∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) +
                ((∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b))
              ((cMass - η) * c_b b)
            have t2 := abs_add_le
              ((F_b.card : ℝ) / (TorusModel.V d l : ℝ) -
                  ∑ x : Fin k, if wInv x ∈ Q b then segW x else 0)
              ((∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b)
            linarith
          calc |(F_b.card : ℝ) / (TorusModel.V d l : ℝ) - η * c_b b| / η
              = (1 / η) * |(F_b.card : ℝ) / (TorusModel.V d l : ℝ) - η * c_b b| := by ring
            _ ≤ 8 * _ := mul_le_mul hinv_le8 hnum (abs_nonneg _) (by norm_num)
        rw [hprodI_eq]
        have htele := abs_prod_sub_prod_le (by norm_num : (0 : ℝ) ≤ 8) a_b c_b ha_le8 hc_le8
        have hsum_b : ∑ b : Fin Pt.val.card, |a_b b - c_b b| ≤
            8 * ((∑ b : Fin Pt.val.card,
                |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b|) +
              (j : ℝ) * |cMass - η| +
              4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) +
              4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg) := by
          have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Pt.val.card))) fun b _ => hper_b b
          rw [← Finset.mul_sum] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hcard_le_j : (Pt.val.card : ℝ) ≤ (j : ℝ) := by exact_mod_cast part_card_le Pt
          -- Sum of `∑ i ∈ (partEnum Pt b).val, const` over `b` equals `j * const` because `Pt` partitions `Fin j`!
          have hpart_sum : ∑ b : Fin Pt.val.card, (partEnum Pt b).val.card = j := by
            have hbi : (Finset.univ : Finset (Fin Pt.val.card)).biUnion (fun b => (partEnum Pt b).val) = Finset.univ := by
              ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
              obtain ⟨B, ⟨hB, hiB⟩, _⟩ := Pt.property.2 i
              exact ⟨(partEnum Pt).symm ⟨B, hB⟩, by
                have := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B, hB⟩)
                rwa [this]⟩
            have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Pt.val.card)))
                (fun b => (partEnum Pt b).val) := by
              intro b₁ _ b₂ _ hne
              change Disjoint (partEnum Pt b₁).val (partEnum Pt b₂).val
              rw [Finset.disjoint_left]
              intro i hi1 hi2
              apply hne
              apply (partEnum Pt).injective
              apply Subtype.ext
              exact (Pt.property.2 i).unique ⟨(partEnum Pt b₁).property, hi1⟩ ⟨(partEnum Pt b₂).property, hi2⟩
            have hc := Finset.card_biUnion hdisj
            rw [hbi, Finset.card_univ, Fintype.card_fin] at hc
            exact hc.symm
          have hsum_c : ∀ c : ℝ, (∑ b : Fin Pt.val.card, ((partEnum Pt b).val.card : ℝ) * c) = (j : ℝ) * c := fun c => by
            rw [← Finset.sum_mul, ← Nat.cast_sum, hpart_sum]
          rw [hsum_c (4 * (1 / (G : ℝ) + 1 / (k : ℝ))), hsum_c (4 * E_blkS), hsum_c (2 * S_seg)]
          have h2 : (Pt.val.card : ℝ) * |cMass - η| ≤ (j : ℝ) * |cMass - η| :=
            mul_le_mul_of_nonneg_right hcard_le_j (abs_nonneg _)
          linarith
        by_cases hm0 : Pt.val.card = 0
        · -- `m = 0`: both products are `1`!
          have ha1 : ∏ b : Fin Pt.val.card, a_b b = 1 := by
            have : IsEmpty (Fin Pt.val.card) := by rw [hm0]; infer_instance
            simp
          have hc1 : prodQ = 1 := by
            have : IsEmpty (Fin Pt.val.card) := by rw [hm0]; infer_instance
            dsimp only [prodQ]; simp
          rw [ha1, hc1, sub_self, abs_zero]
          have hinner_nn : 0 ≤ (∑ b : Fin Pt.val.card,
              |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * (((Q b).card : ℝ) / (k : ℝ))|) +
            (j : ℝ) * |cMass - η| +
            4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) +
            4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg := by
            have : 0 ≤ ∑ b : Fin Pt.val.card, |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * (((Q b).card : ℝ) / (k : ℝ))| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            positivity
          positivity
        · have h8pow : (8 : ℝ) ^ (Pt.val.card - 1) * 8 ≤ 8 ^ j := by
            have heq : (8 : ℝ) ^ (Pt.val.card - 1) * 8 = 8 ^ Pt.val.card := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [heq]
            exact pow_le_pow_right₀ (by norm_num) (part_card_le Pt)
          have hinner_nn : 0 ≤ (∑ b : Fin Pt.val.card,
              |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b|) +
            (j : ℝ) * |cMass - η| +
            4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) +
            4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg := by
            have : 0 ≤ ∑ b : Fin Pt.val.card, |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) - cMass * c_b b| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            positivity
          calc |∏ b : Fin Pt.val.card, a_b b - ∏ b : Fin Pt.val.card, c_b b|
              ≤ (8 : ℝ) ^ (Pt.val.card - 1) * ∑ b : Fin Pt.val.card, |a_b b - c_b b| := htele
            _ ≤ (8 : ℝ) ^ (Pt.val.card - 1) * (8 * _) :=
                mul_le_mul_of_nonneg_left hsum_b (by positivity)
            _ = ((8 : ℝ) ^ (Pt.val.card - 1) * 8) * _ := by ring
            _ ≤ 8 ^ j * _ := mul_le_mul_of_nonneg_right h8pow hinner_nn
      -- (3) Combine `(lhs_Pt - grid_Pt) + (grid_Pt - W_Pt * prodQ) + (W_Pt - μ Pt) * prodQ + μ Pt * (prodQ - prodI)`:
      have hprodQ_le1 : 0 ≤ prodQ ∧ prodQ ≤ 1 := by
        refine ⟨Finset.prod_nonneg fun _ _ => by positivity, ?_⟩
        have hle1 : ∀ (S : Finset (Fin Pt.val.card)), ∏ b ∈ S, ((Q b).card : ℝ) / (k : ℝ) ≤ 1 := fun S => by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert b s hb ih =>
            rw [Finset.prod_insert hb]
            have hqb : ((Q b).card : ℝ) / (k : ℝ) ≤ 1 := by
              rw [div_le_one hk_pos]
              exact_mod_cast (Q b).card_le_univ.trans_eq (Fintype.card_fin k)
            calc _ ≤ 1 * 1 := mul_le_mul hqb ih (Finset.prod_nonneg fun _ _ => by positivity) zero_le_one
              _ = 1 := one_mul 1
        exact hle1 Finset.univ
      have hdecomp : lhs_Pt - μ Pt * prodI =
          (lhs_Pt - grid_Pt) + (grid_Pt - partTotalWeight σ T hT shiftA w Pt * prodQ) +
          (partTotalWeight σ T hT shiftA w Pt - μ Pt) * prodQ + μ Pt * (prodQ - prodI) := by ring
      change |lhs_Pt - μ Pt * prodI| ≤ _
      rw [hdecomp]
      have h1 : |lhs_Pt - grid_Pt| ≤ ∑ z : TorusModel.X d l,
          if (∀ i, shiftA z i ∈ I i) ∧
             (∃ (s : Fin Pt.val.card → Fin k), Function.Injective s ∧
               (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
               ¬ (∀ b, wInv (s b) ∈ Q b))
          then w z else 0 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hgrid_le_lhs.1)]; exact hgrid_le_lhs.2
      have h3 : |(partTotalWeight σ T hT shiftA w Pt - μ Pt) * prodQ| ≤
          |partTotalWeight σ T hT shiftA w Pt - μ Pt| := by
        rw [abs_mul, abs_of_nonneg hprodQ_le1.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hprodQ_le1.2
      have h4 : |μ Pt * (prodQ - prodI)| ≤ |μ Pt| * (8 ^ j * ((∑ b : Fin Pt.val.card,
          |(∑ x : Fin k, if wInv x ∈ Q b then segW x else 0) -
            cMass * (((Q b).card : ℝ) / (k : ℝ))|) +
          (j : ℝ) * |cMass - η| +
          4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) +
          4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg)) := by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hprodI_close (abs_nonneg _)
      have ht1 := abs_add_le
        ((lhs_Pt - grid_Pt) + (grid_Pt - partTotalWeight σ T hT shiftA w Pt * prodQ) +
          (partTotalWeight σ T hT shiftA w Pt - μ Pt) * prodQ)
        (μ Pt * (prodQ - prodI))
      have ht2 := abs_add_le
        ((lhs_Pt - grid_Pt) + (grid_Pt - partTotalWeight σ T hT shiftA w Pt * prodQ))
        ((partTotalWeight σ T hT shiftA w Pt - μ Pt) * prodQ)
      have ht3 := abs_add_le (lhs_Pt - grid_Pt) (grid_Pt - partTotalWeight σ T hT shiftA w Pt * prodQ)
      linarith
    -- Now sum `hper_part` over ALL `Pt : FinPart j`!
    -- Notice: summing the first term (the boundary remainder `z`) over ALL `Pt : FinPart j` counts each `z` AT MOST ONCE
    -- and every such `z` has `∃ i, shiftA z i ∈ (R i).biUnion inArc`!
    have hrem_tot : (∑ Pt : FinPart j, ∑ z : TorusModel.X d l,
        if (∀ i, shiftA z i ∈ I i) ∧
           (∃ (s : Fin Pt.val.card → Fin k), Function.Injective s ∧
             (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
             ¬ (∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b))
        then w z else 0) ≤
        ∑ i : Fin j, ∑ x ∈ R i, coordSegWeight σ T hT shiftA w i x := by
      rw [Finset.sum_comm]
      have hper_z : ∀ z : TorusModel.X d l,
          (∑ Pt : FinPart j,
            if (∀ i, shiftA z i ∈ I i) ∧
               (∃ (s : Fin Pt.val.card → Fin k), Function.Injective s ∧
                 (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
                 ¬ (∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b))
            then w z else 0) ≤
          ∑ i : Fin j, ∑ x ∈ R i, if shiftA z i ∈ CutSegmentQ26.inArc σ T hT x then w z else 0 := by
        intro z
        by_cases hex : ∃ Pt : FinPart j, (∀ i, shiftA z i ∈ I i) ∧
            ∃ (s : Fin Pt.val.card → Fin k), Function.Injective s ∧
              (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
              ¬ (∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b)
        · rcases hex with ⟨Pt₀, hzI, s₀, hs0_inj, hs0_arc, hs0_nQ⟩
          -- First: ONLY `Pt = Pt₀` can satisfy the condition for this `z` (unique fiber partition)!
          have hsum_single : (∑ Pt : FinPart j,
              if (∀ i, shiftA z i ∈ I i) ∧
                 (∃ (s : Fin Pt.val.card → Fin k), Function.Injective s ∧
                   (∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)) ∧
                   ¬ (∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b))
              then w z else 0) = w z := by
            rw [Finset.sum_eq_single Pt₀]
            · rw [ite_eq_left ⟨hzI, s₀, hs0_inj, hs0_arc, hs0_nQ⟩]
            · intro Pt _ hPtne
              rw [ite_eq_right]
              rintro ⟨_, s, hs_inj, hs_arc, _⟩
              apply hPtne
              -- Both `Pt` and `Pt₀` have the same fibers (from `inArc_unique`):
              apply Subtype.ext
              ext B
              constructor
              · intro hB
                let b := (partEnum Pt).symm ⟨B, hB⟩
                have hBeq : (partEnum Pt b).val = B := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B, hB⟩)
                obtain ⟨i₀, hi₀⟩ := Pt.property.1 B hB
                obtain ⟨B₀, ⟨hB₀, hi₀B₀⟩, _⟩ := Pt₀.property.2 i₀
                let b₀ := (partEnum Pt₀).symm ⟨B₀, hB₀⟩
                have hB₀eq : (partEnum Pt₀ b₀).val = B₀ := congrArg Subtype.val ((partEnum Pt₀).apply_symm_apply ⟨B₀, hB₀⟩)
                have hs_eq : s b = s₀ b₀ := inArc_unique σ T hT
                  (hs_arc b i₀ (hBeq.symm ▸ hi₀)) (hs0_arc b₀ i₀ (hB₀eq.symm ▸ hi₀B₀))
                have hBB₀ : B = B₀ := by
                  ext t
                  constructor
                  · intro htB
                    obtain ⟨B₀', ⟨hB₀', htB₀'⟩, _⟩ := Pt₀.property.2 t
                    let b₀' := (partEnum Pt₀).symm ⟨B₀', hB₀'⟩
                    have hB₀'eq : (partEnum Pt₀ b₀').val = B₀' := congrArg Subtype.val ((partEnum Pt₀).apply_symm_apply ⟨B₀', hB₀'⟩)
                    have : s₀ b₀' = s₀ b₀ := (inArc_unique σ T hT
                      (hs0_arc b₀' t (hB₀'eq.symm ▸ htB₀')) (hs_arc b t (hBeq.symm ▸ htB))).trans hs_eq
                    have hb_eq := hs0_inj this
                    have : B₀' = B₀ := by rw [← hB₀'eq, hb_eq, hB₀eq]
                    exact this ▸ htB₀'
                  · intro htB₀
                    obtain ⟨B', ⟨hB', htB'⟩, _⟩ := Pt.property.2 t
                    let b' := (partEnum Pt).symm ⟨B', hB'⟩
                    have hB'eq : (partEnum Pt b').val = B' := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B', hB'⟩)
                    have : s b' = s b := (inArc_unique σ T hT
                      (hs_arc b' t (hB'eq.symm ▸ htB')) (hs0_arc b₀ t (hB₀eq.symm ▸ htB₀))).trans hs_eq.symm
                    have hb_eq := hs_inj this
                    have : B' = B := by rw [← hB'eq, hb_eq, hBeq]
                    exact this ▸ htB'
                exact hBB₀ ▸ hB₀
              · intro hB₀
                let b₀ := (partEnum Pt₀).symm ⟨B, hB₀⟩
                have hB₀eq : (partEnum Pt₀ b₀).val = B := congrArg Subtype.val ((partEnum Pt₀).apply_symm_apply ⟨B, hB₀⟩)
                obtain ⟨i₀, hi₀⟩ := Pt₀.property.1 B hB₀
                obtain ⟨B', ⟨hB', hi₀B'⟩, _⟩ := Pt.property.2 i₀
                let b' := (partEnum Pt).symm ⟨B', hB'⟩
                have hB'eq : (partEnum Pt b').val = B' := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B', hB'⟩)
                have hs_eq : s₀ b₀ = s b' := inArc_unique σ T hT
                  (hs0_arc b₀ i₀ (hB₀eq.symm ▸ hi₀)) (hs_arc b' i₀ (hB'eq.symm ▸ hi₀B'))
                have hBB' : B = B' := by
                  ext t
                  constructor
                  · intro htB
                    obtain ⟨B'', ⟨hB'', htB''⟩, _⟩ := Pt.property.2 t
                    let b'' := (partEnum Pt).symm ⟨B'', hB''⟩
                    have hB''eq : (partEnum Pt b'').val = B'' := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B'', hB''⟩)
                    have : s b'' = s b' := (inArc_unique σ T hT
                      (hs_arc b'' t (hB''eq.symm ▸ htB'')) (hs0_arc b₀ t (hB₀eq.symm ▸ htB))).trans hs_eq
                    have hb_eq := hs_inj this
                    have : B'' = B' := by rw [← hB''eq, hb_eq, hB'eq]
                    exact this ▸ htB''
                  · intro htB'
                    obtain ⟨B₀', ⟨hB₀', htB₀'⟩, _⟩ := Pt₀.property.2 t
                    let b₀' := (partEnum Pt₀).symm ⟨B₀', hB₀'⟩
                    have hB₀'eq : (partEnum Pt₀ b₀').val = B₀' := congrArg Subtype.val ((partEnum Pt₀).apply_symm_apply ⟨B₀', hB₀'⟩)
                    have : s₀ b₀' = s₀ b₀ := (inArc_unique σ T hT
                      (hs0_arc b₀' t (hB₀'eq.symm ▸ htB₀')) (hs_arc b' t (hB'eq.symm ▸ htB'))).trans hs_eq.symm
                    have hb_eq := hs0_inj this
                    have : B₀' = B := by rw [← hB₀'eq, hb_eq, hB₀eq]
                    exact this ▸ htB₀'
                exact hBB' ▸ hB'
            · intro h; exact absurd (Finset.mem_univ Pt₀) h
          rw [hsum_single]
          -- Second: pick `b₀` and `i₀ ∈ enum b₀` with `wInv (s₀ b₀) ∉ gridTwoInt (p i₀)`, so `s₀ b₀ ∈ R i₀`!
          push Not at hs0_nQ
          rcases hs0_nQ with ⟨b₀, hb₀⟩
          simp only [blockGridSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hb₀
          rcases hb₀ with ⟨i₀, hi₀, hi₀_nU⟩
          have hmem_I : shiftA z i₀ ∈ I i₀ := hzI i₀
          have hmem_SR := (hsand_spec i₀).2 hmem_I
          rcases Finset.mem_biUnion.mp hmem_SR with ⟨x₀, hx₀SR, hzx₀⟩
          have hx₀_eq : s₀ b₀ = x₀ := inArc_unique σ T hT (hs0_arc b₀ i₀ hi₀) hzx₀
          have hs0_R : s₀ b₀ ∈ R i₀ := by
            rw [hx₀_eq]
            rcases Finset.mem_union.mp hx₀SR with hS | hR
            · exfalso; apply hi₀_nU
              rcases Finset.mem_image.mp hS with ⟨u, hu, hequ⟩
              have : wInv (w_p u) = u := by simp [wInv]
              rw [hx₀_eq, ← hequ, this]; exact hu
            · exact hR
          refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun x _ =>
            by split_ifs; exact hw_nn z; exact le_rfl) (Finset.mem_univ i₀))
          refine le_trans ?_ (Finset.single_le_sum (fun x _ =>
            by split_ifs; exact hw_nn z; exact le_rfl) hs0_R)
          rw [ite_eq_left (hs0_arc b₀ i₀ hi₀)]
        · rw [Finset.sum_eq_zero]
          · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ =>
              by split_ifs; exact hw_nn z; exact le_rfl
          · intro Pt _
            rw [ite_eq_right]
            rintro ⟨hzI, s, hs⟩
            exact hex ⟨Pt, hzI, s, hs⟩
      calc _ ≤ ∑ z : TorusModel.X d l, ∑ i : Fin j, ∑ x ∈ R i,
              if shiftA z i ∈ CutSegmentQ26.inArc σ T hT x then w z else 0 :=
            Finset.sum_le_sum fun z _ => hper_z z
        _ = ∑ i : Fin j, ∑ x ∈ R i, coordSegWeight σ T hT shiftA w i x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            rfl
    have hsum_R_coord : ∑ i : Fin j, ∑ x ∈ R i, coordSegWeight σ T hT shiftA w i x ≤
        4 * (j : ℝ) * (M_w * (1 / (G : ℝ) + 1 / (k : ℝ))) + 4 * E_blkM + 2 * S_marg := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin j))) fun i _ => hR_coord i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at h1
      linarith [h1]
    have hsum_per := Finset.sum_le_sum (s := (Finset.univ : Finset (FinPart j))) fun Pt _ => hper_part Pt
    simp only [Finset.sum_add_distrib] at hsum_per
    -- Bound the `E_tens` slice at `p` by `E_tens`, and the `|μ Pt| * 8^j * ...` sum by `M_w * 8^j * ...`:
    have htens_le : (∑ Pt : FinPart j,
        |(∑ s : Fin Pt.val.card → Fin k,
            if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
          partTotalWeight σ T hT shiftA w Pt *
            ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)|) ≤ E_tens :=
      Finset.sum_le_sum fun Pt _ => Finset.single_le_sum
        (f := fun q : Fin j → GridShape G =>
          |(∑ s : Fin Pt.val.card → Fin k,
              if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt q b then partTensor σ T hT shiftA w Pt s else 0) -
            partTotalWeight σ T hT shiftA w Pt *
              ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt q b).card : ℝ) / (k : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    have hseg_sum_le : ∀ Pt : FinPart j,
        (∑ b : Fin Pt.val.card,
          |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
            cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|) ≤ E_seg := by
      intro Pt
      have h1 : (∑ b : Fin Pt.val.card,
          |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
            cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|) ≤
          ∑ q : Fin j → GridShape G, ∑ b : Fin Pt.val.card,
            |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt q b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt q b).card : ℝ) / (k : ℝ))| :=
        Finset.single_le_sum (f := fun q : Fin j → GridShape G => ∑ b : Fin Pt.val.card,
            |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt q b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt q b).card : ℝ) / (k : ℝ))|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
      refine h1.trans ?_
      exact Finset.single_le_sum (f := fun Pt' : FinPart j => ∑ q : Fin j → GridShape G, ∑ b : Fin Pt'.val.card,
          |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt' q b then segW x else 0) -
            cMass * (((blockGridSet (k := k) Pt' q b).card : ℝ) / (k : ℝ))|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Pt)
    have hmu_term_le : (∑ Pt : FinPart j, |μ Pt| * 8 ^ j *
        ((∑ b : Fin Pt.val.card,
            |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|) +
         (j : ℝ) * |cMass - η| +
         4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) +
         4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg)) ≤
        M_w * 8 ^ j * (E_seg + (j : ℝ) * |cMass - η| +
          4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg) := by
      calc _ ≤ ∑ Pt : FinPart j, |μ Pt| * 8 ^ j *
              (E_seg + (j : ℝ) * |cMass - η| +
                4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg) :=
            Finset.sum_le_sum fun Pt _ =>
              mul_le_mul_of_nonneg_left (by linarith [hseg_sum_le Pt]) (by positivity)
        _ = (∑ Pt : FinPart j, |μ Pt|) * (8 ^ j *
              (E_seg + (j : ℝ) * |cMass - η| +
                4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg)) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]
        _ ≤ M_w * (8 ^ j * (E_seg + (j : ℝ) * |cMass - η| +
              4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg)) :=
            mul_le_mul_of_nonneg_right hμ_sum (by positivity)
        _ = _ := by ring
    have hfirst_nn : 0 ≤ S_uncut + M_w * 8 ^ j * CutSegmentQ26.maxUncut σ T := by positivity
    linarith [hsum_per, hrem_tot, hsum_R_coord, htens_le, hmu_term_le, hfirst_nn]
  · -- CASE 1: Some `xs i₀` lies on an uncut cycle of `σ'`!
    push Not at hall_cut
    rcases hall_cut with ⟨i₀, hi₀_uncut⟩
    have hI0_sub : I i₀ ⊆ CyclicFourierFejer.cycleFinset σ' (xs i₀) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
      exact (CyclicFourierFejer.mem_cycleFinset_iff_exists_iterate σ' (xs i₀) _).mpr ⟨m, rfl⟩
    have hlhs_le : |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0)| ≤ S_uncut := by
      have hnn : 0 ≤ ∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0 :=
        Finset.sum_nonneg fun z _ => by split_ifs; exact hw_nn z; exact le_rfl
      rw [abs_of_nonneg hnn]
      have h1 : (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0) ≤
          ∑ z : TorusModel.X d l, if shiftA z i₀ ∈ I i₀ then w z else 0 :=
        Finset.sum_le_sum fun z _ => by
          by_cases hz : ∀ i, shiftA z i ∈ I i
          · rw [ite_eq_left hz, ite_eq_left (hz i₀)]
          · rw [ite_eq_right hz]; split_ifs; exact hw_nn z; exact le_rfl
      have h2 := uncut_arc_lhs_le_sqrt σ' T shiftA w hw_nn i₀ (xs i₀) hi₀_uncut (I i₀) hI0_sub
      rw [uncutCycleSq_mul_liftPerm] at h2
      have h3 : (∑ z : TorusModel.X d l, if shiftA z i₀ ∈ I i₀ then w z else 0) ≤
          Real.sqrt (uncutCycleSq σ T shiftA w i₀) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun z _ => by split_ifs; exact hw_nn z; exact le_rfl)]
        exact Real.sqrt_le_sqrt h2
      exact h1.trans (h3.trans (Finset.single_le_sum (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i₀)))
    have hrhs_le : |∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
        ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
          (η * (TorusModel.V d l : ℝ))| ≤ M_w * 8 ^ j * CutSegmentQ26.maxUncut σ T := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper : ∀ Pt : FinPart j,
          |μ Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ))| ≤ |μ Pt| * (8 ^ j * CutSegmentQ26.maxUncut σ T) := by
        intro Pt
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
        obtain ⟨B₀, ⟨hB₀, hi₀B₀⟩, _⟩ := Pt.property.2 i₀
        rw [← Finset.mul_prod_erase Pt.val _ hB₀]
        have hB₀_le : ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B₀, x ∈ I i)).card : ℝ) /
            (η * (TorusModel.V d l : ℝ)) ≤ 8 * CutSegmentQ26.maxUncut σ T := by
          have hsub : Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B₀, x ∈ I i) ⊆ I i₀ :=
            fun x hx => (Finset.mem_filter.mp hx).2 i₀ hi₀B₀
          have hc1 := uncut_arc_card_div_V_le σ' T (xs i₀) (ns i₀) hi₀_uncut
          rw [maxUncut_mul_liftPerm] at hc1
          have hc2 : ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B₀, x ∈ I i)).card : ℝ) /
              (TorusModel.V d l : ℝ) ≤ CutSegmentQ26.maxUncut σ T :=
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hV_pos.le).trans hc1
          have hinv : 1 / η ≤ 8 := by rw [div_le_iff₀ hη_pos]; linarith
          calc ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B₀, x ∈ I i)).card : ℝ) /
                  (η * (TorusModel.V d l : ℝ))
              = (1 / η) * (((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B₀, x ∈ I i)).card : ℝ) /
                  (TorusModel.V d l : ℝ)) := by ring
            _ ≤ 8 * CutSegmentQ26.maxUncut σ T :=
                mul_le_mul hinv hc2 (by positivity) (by norm_num)
        have hrest_le : ∏ B ∈ Pt.val.erase B₀,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ)) ≤ 8 ^ (j - 1) := by
          have h1 : ∀ B ∈ Pt.val.erase B₀,
              ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                (η * (TorusModel.V d l : ℝ)) ≤ 8 := by
            intro B _
            have hc : ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) ≤
                (TorusModel.V d l : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans_eq hcardV
            rw [div_le_iff₀ (mul_pos hη_pos hV_pos)]; nlinarith
          have hprod8 : ∀ (S : Finset (Finset (Fin j))),
              (∀ B ∈ S, ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                (η * (TorusModel.V d l : ℝ)) ≤ 8) →
              ∏ B ∈ S, ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                (η * (TorusModel.V d l : ℝ)) ≤ ∏ _B ∈ S, (8 : ℝ) := fun S => by
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ih =>
              intro hS
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hS a (Finset.mem_insert_self a s))
                (ih (fun B hB => hS B (Finset.mem_insert_of_mem hB)))
                (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
          calc _ ≤ ∏ _B ∈ Pt.val.erase B₀, (8 : ℝ) := hprod8 _ h1
            _ = (8 : ℝ) ^ (Pt.val.erase B₀).card := by simp
            _ ≤ (8 : ℝ) ^ (j - 1) := by
                apply pow_le_pow_right₀ (by norm_num)
                rw [Finset.card_erase_of_mem hB₀]
                have := part_card_le Pt; omega
        have hj1 : 1 ≤ j := by have := i₀.isLt; omega
        have h8j : 8 * CutSegmentQ26.maxUncut σ T * (8 : ℝ) ^ (j - 1) = 8 ^ j * CutSegmentQ26.maxUncut σ T := by
          have hpow : (8 : ℝ) * (8 : ℝ) ^ (j - 1) = 8 ^ j := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          rw [← hpow]; ring
        calc _ ≤ (8 * CutSegmentQ26.maxUncut σ T) * 8 ^ (j - 1) :=
              mul_le_mul hB₀_le hrest_le (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
          _ = 8 ^ j * CutSegmentQ26.maxUncut σ T := h8j
      calc _ ≤ ∑ Pt : FinPart j, |μ Pt| * (8 ^ j * CutSegmentQ26.maxUncut σ T) :=
            Finset.sum_le_sum fun Pt _ => hper Pt
        _ = (∑ Pt : FinPart j, |μ Pt|) * (8 ^ j * CutSegmentQ26.maxUncut σ T) := (Finset.sum_mul _ _ _).symm
        _ ≤ M_w * (8 ^ j * CutSegmentQ26.maxUncut σ T) :=
            mul_le_mul_of_nonneg_right hμ_sum (by positivity)
        _ = _ := by ring
    have hrest_nn : 0 ≤ E_tens + S_part +
        4 * (j : ℝ) * (M_w * (1 / (G : ℝ) + 1 / (k : ℝ))) + 4 * E_blkM + 2 * S_marg +
        M_w * 8 ^ j * (E_seg + (j : ℝ) * |cMass - η| +
          4 * (j : ℝ) * (1 / (G : ℝ) + 1 / (k : ℝ)) + 4 * (j : ℝ) * E_blkS + 2 * (j : ℝ) * S_seg) := by
      positivity
    have htri := abs_sub (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0)
      (∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
        ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
          (η * (TorusModel.V d l : ℝ)))
    linarith

/-- Explicit constant depending only on `(j, G, M_w)` for the `S_k`-rewiring bound. -/
noncomputable def rewireConst (j G : ℕ) (M_w : ℝ) : ℝ :=
  let Pj : ℝ := (Fintype.card (FinPart j) : ℝ)
  let Nshape : ℝ := ((G + 1 : ℝ) ^ (4 * j))
  100000 * (Pj + 1) ^ 2 * (Nshape + 1) ^ 2 * ((G : ℝ) + 1) ^ 2 *
    ((j : ℝ) + 1) ^ 6 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j

lemma rewireConst_pos (j G : ℕ) {M_w : ℝ} (hMw : 0 ≤ M_w) : 0 < rewireConst j G M_w := by
  unfold rewireConst; positivity

set_option maxHeartbeats 2000000 in
/-- Main `S_k`-rewiring second-moment bound for `multiArcDev` (fixed grid `G`, arbitrary `j`). -/
theorem unifK_multiArcDev_sq_le {d l k G j : ℕ} (hk8 : 8 * max 1 j ^ 2 ≤ k) (hG : 0 < G)
    (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (hw_nn : ∀ z, 0 ≤ w z)
    {M_w : ℝ} (hMw_nn : 0 ≤ M_w) (hw_sum : ∑ z : TorusModel.X d l, w z ≤ M_w)
    {η : ℝ} (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1)
    (μ : FinPart j → ℝ) (hμ_sum : ∑ Pt : FinPart j, |μ Pt| ≤ M_w) :
    unifK k (fun τ => (multiArcDev (σ * BoxReconnectQ25.liftPerm T hT τ) shiftA w η μ) ^ 2) ≤
      rewireConst j G M_w * (1 / (k : ℝ) +
        (CutSegmentQ26.maxUncut σ T) ^ 2 +
        (CutSegmentQ26.cutMass σ T hT - η) ^ 2 +
        ∑ x : Fin k, (CutSegmentQ26.segWeight σ T hT x) ^ 2 +
        ∑ i : Fin j, ∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2 +
        ∑ i : Fin j, uncutCycleSq σ T shiftA w i +
        ∑ Pt : FinPart j, (partTotalWeight σ T hT shiftA w Pt - μ Pt) ^ 2) +
      (1000 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 := by
  have hk0 : 0 < k := by have := le_max_left 1 j; nlinarith
  have hk8_1 : 8 ≤ k := by have := le_max_left 1 j; nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hinv_sq_le : 1 / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hk_pos 2) hk_pos]; nlinarith
  let foataEquiv : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
    Equiv.ofBijective (@foataInv k) foataInv_bijective
  let φ : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
    (Equiv.inv (Equiv.Perm (Fin k))).trans (foataEquiv.trans (Equiv.mulLeft (CutSegmentQ26.segPerm σ T hT)⁻¹))
  have hφ_foata : ∀ wInv : Equiv.Perm (Fin k),
      foataInv wInv.symm = CutSegmentQ26.segPerm (σ * BoxReconnectQ25.liftPerm T hT (φ wInv)) T hT := by
    intro wInv
    rw [segPerm_mul_liftPerm]
    change foataInv wInv⁻¹ = CutSegmentQ26.segPerm σ T hT *
      ((CutSegmentQ26.segPerm σ T hT)⁻¹ * foataInv wInv⁻¹)
    simp
  rw [← unifK_comp_equiv φ]
  have hunif_const : ∀ c : ℝ, unifK k (fun _ => c) = c := by
    intro c; unfold unifK
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hf]
  have hunif_add : ∀ f g : Equiv.Perm (Fin k) → ℝ,
      unifK k (fun x => f x + g x) = unifK k f + unifK k g := fun f g => by
    unfold unifK; rw [Finset.sum_add_distrib, mul_add]
  have hunif_mul : ∀ (c : ℝ) (f : Equiv.Perm (Fin k) → ℝ),
      unifK k (fun x => c * f x) = c * unifK k f := fun c f => by
    unfold unifK; rw [← Finset.mul_sum]; ring
  have hunif_sum : ∀ {ι : Type} (I : Finset ι) (f : ι → Equiv.Perm (Fin k) → ℝ),
      unifK k (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, unifK k (f i) := by
    intro ι I f; unfold unifK; rw [Finset.sum_comm, Finset.mul_sum]
  have hunif_mono : ∀ f g : Equiv.Perm (Fin k) → ℝ, (∀ x, f x ≤ g x) → unifK k f ≤ unifK k g :=
    fun f g h => by unfold unifK; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)
  set segW : Fin k → ℝ := CutSegmentQ26.segWeight σ T hT
  set cMass : ℝ := CutSegmentQ26.cutMass σ T hT
  set M_uncut : ℝ := CutSegmentQ26.maxUncut σ T
  set V_seg : ℝ := ∑ x : Fin k, (segW x) ^ 2
  set V_coord : ℝ := ∑ i : Fin j, ∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2
  set V_uncut : ℝ := ∑ i : Fin j, uncutCycleSq σ T shiftA w i
  set V_part : ℝ := ∑ Pt : FinPart j, (partTotalWeight σ T hT shiftA w Pt - μ Pt) ^ 2
  set S_marg : ℝ := ∑ i : Fin j, Real.sqrt (∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2)
  set S_seg : ℝ := Real.sqrt V_seg
  set S_uncut : ℝ := ∑ i : Fin j, Real.sqrt (uncutCycleSq σ T shiftA w i)
  set S_part : ℝ := ∑ Pt : FinPart j, |partTotalWeight σ T hT shiftA w Pt - μ Pt|
  have hsegW_nn : ∀ x, 0 ≤ segW x := fun x => by dsimp only [segW, CutSegmentQ26.segWeight]; positivity
  have hcMass_le1 : cMass ≤ 1 := by
    have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
    have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
      simp [TorusModel.X, TorusModel.V, ZMod.card]
    dsimp only [cMass, CutSegmentQ26.cutMass, CutSegmentQ26.segWeight]
    rw [← Finset.sum_div, div_le_one hV_pos]
    have hcard_bi : (Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT)).card =
        ∑ x : Fin k, CutSegmentQ26.inLen σ T hT x := by
      rw [Finset.card_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint σ T hT hab)]
      exact Finset.sum_congr rfl fun x _ => CutSegmentQ26.card_inArc σ T hT x
    rw [← Nat.cast_sum, ← hcard_bi]
    exact_mod_cast (Finset.card_le_univ _).trans_eq hcardV
  have hcMass_nn : 0 ≤ cMass := Finset.sum_nonneg fun x _ => hsegW_nn x
  have hcoord_nn : ∀ i x, 0 ≤ coordSegWeight σ T hT shiftA w i x := fun i x =>
    Finset.sum_nonneg fun z _ => by split_ifs; exact hw_nn z; exact le_rfl
  have hcoord_sum_le : ∀ i : Fin j, ∑ x : Fin k, coordSegWeight σ T hT shiftA w i x ≤ M_w := by
    intro i; unfold coordSegWeight; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun z _ => ?_).trans hw_sum
    by_cases hex : ∃ x : Fin k, shiftA z i ∈ CutSegmentQ26.inArc σ T hT x
    · rcases hex with ⟨x₀, hx₀⟩
      rw [Finset.sum_eq_single x₀]
      · rw [ite_eq_left hx₀]
      · intro x _ hne; rw [ite_eq_right]; intro hx; exact hne (inArc_unique σ T hT hx hx₀)
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · push Not at hex; rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (hex x))]; exact hw_nn z
  have hpart_tot_le : ∀ Pt : FinPart j, partTotalWeight σ T hT shiftA w Pt ≤ M_w := by
    intro Pt
    unfold partTotalWeight partTensor
    have hswap : (∑ s : Fin Pt.val.card → Fin k,
        if Function.Injective s then
          ∑ z : TorusModel.X d l,
            if ∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)
            then w z else 0
        else 0) =
        ∑ z : TorusModel.X d l, ∑ s : Fin Pt.val.card → Fin k,
          if Function.Injective s ∧
            ∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)
          then w z else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by by_cases h : Function.Injective s <;> simp [h]
    rw [hswap]
    refine (Finset.sum_le_sum fun z _ => ?_).trans hw_sum
    by_cases hex : ∃ s : Fin Pt.val.card → Fin k, Function.Injective s ∧
        ∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)
    · rcases hex with ⟨s₀, hs0⟩
      rw [Finset.sum_eq_single s₀]
      · rw [ite_eq_left hs0]
      · intro s _ hne; rw [ite_eq_right]; intro hs; apply hne; funext b
        obtain ⟨i_b, hib⟩ := Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property
        exact inArc_unique σ T hT (hs.2 b i_b hib) (hs0.2 b i_b hib)
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · rw [Finset.sum_eq_zero (fun s _ => ite_eq_right (fun hs => hex ⟨s, hs⟩))]
      exact hw_nn z
  have huncut_nn : ∀ i, 0 ≤ uncutCycleSq σ T shiftA w i := fun i =>
    Finset.sum_nonneg fun z₁ _ => Finset.sum_nonneg fun z₂ _ => by
      split_ifs; exact mul_nonneg (hw_nn z₁) (hw_nn z₂); exact le_rfl
  have hV_seg_nn : 0 ≤ V_seg := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_coord_nn : 0 ≤ V_coord := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_uncut_nn : 0 ≤ V_uncut := Finset.sum_nonneg fun i _ => huncut_nn i
  have hV_part_nn : 0 ≤ V_part := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let E_tens : Equiv.Perm (Fin k) → ℝ := fun wInv =>
    ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G,
      |(∑ s : Fin Pt.val.card → Fin k,
          if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
        partTotalWeight σ T hT shiftA w Pt *
          ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)|
  let E_seg : Equiv.Perm (Fin k) → ℝ := fun wInv =>
    ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G, ∑ b : Fin Pt.val.card,
      |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
        cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|
  let E_blkM : Equiv.Perm (Fin k) → ℝ := fun wInv =>
    ∑ i : Fin j, ∑ q : Fin G,
      |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
        (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|
  let E_blkS : Equiv.Perm (Fin k) → ℝ := fun wInv =>
    ∑ q : Fin G,
      |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then segW x else 0) -
        cMass * (((gridBlock k G q).card : ℝ) / (k : ℝ))|
  have hpt_sq : ∀ wInv : Equiv.Perm (Fin k),
      (multiArcDev (σ * BoxReconnectQ25.liftPerm T hT (φ wInv)) shiftA w η μ) ^ 2 ≤
        13 * (S_uncut ^ 2 +
          (M_w * 8 ^ j * M_uncut) ^ 2 +
          (E_tens wInv) ^ 2 +
          S_part ^ 2 +
          (4 * (j : ℝ) * M_w / (k : ℝ)) ^ 2 +
          (4 * E_blkM wInv) ^ 2 +
          (2 * S_marg) ^ 2 +
          (M_w * 8 ^ j * E_seg wInv) ^ 2 +
          (M_w * 8 ^ j * (j : ℝ) * |cMass - η|) ^ 2 +
          (M_w * 8 ^ j * 4 * (j : ℝ) / (k : ℝ)) ^ 2 +
          (M_w * 8 ^ j * 4 * (j : ℝ) * E_blkS wInv) ^ 2 +
          (M_w * 8 ^ j * 2 * (j : ℝ) * S_seg) ^ 2) +
        (1000 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 := by
    intro wInv
    have hdev_nn : 0 ≤ multiArcDev (σ * BoxReconnectQ25.liftPerm T hT (φ wInv)) shiftA w η μ := by
      unfold multiArcDev
      exact Real.sSup_nonneg fun _ ⟨_, _, _, hv⟩ => hv ▸ abs_nonneg _
    have hbound := multiArcDev_le_grid_errors hk0 hG σ T hT (φ wInv) wInv.symm (hφ_foata wInv)
      shiftA w hw_nn hMw_nn hw_sum hη_lo hη_hi μ hμ_sum
    simp only [Equiv.symm_symm] at hbound
    have hcs13_abs : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ x₁₃ : ℝ,
        (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀ + x₁₁ + x₁₂ + x₁₃) ^ 2 ≤
        13 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2 + x₇ ^ 2 + x₈ ^ 2 + x₉ ^ 2 +
          x₁₀ ^ 2 + x₁₁ ^ 2 + x₁₂ ^ 2 + x₁₃ ^ 2) := by
      intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ x₁₃
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin 13))
        ![x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁, x₁₂, x₁₃]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
        Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h1
      have hL : x₁ + (x₂ + (x₃ + (x₄ + (x₅ + (x₆ + (x₇ + (x₈ + (x₉ + (x₁₀ + (x₁₁ + (x₁₂ + x₁₃))))))))))) =
          x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀ + x₁₁ + x₁₂ + x₁₃ := by ring
      have hR : x₁ ^ 2 + (x₂ ^ 2 + (x₃ ^ 2 + (x₄ ^ 2 + (x₅ ^ 2 + (x₆ ^ 2 + (x₇ ^ 2 + (x₈ ^ 2 +
          (x₉ ^ 2 + (x₁₀ ^ 2 + (x₁₁ ^ 2 + (x₁₂ ^ 2 + x₁₃ ^ 2))))))))))) =
          x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2 + x₇ ^ 2 + x₈ ^ 2 + x₉ ^ 2 +
          x₁₀ ^ 2 + x₁₁ ^ 2 + x₁₂ ^ 2 + x₁₃ ^ 2 := by ring
      rwa [hL, hR] at h1
    let B_G : ℝ := (4 * (j : ℝ) * M_w + M_w * 8 ^ j * (4 * (j : ℝ))) / (G : ℝ)
    have hBG_sq : 13 * B_G ^ 2 ≤ (1000 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 := by
      have h8j_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hBG_le : B_G ≤ 8 * ((j : ℝ) + 1) * (M_w + 1) * (8 : ℝ) ^ j / (G : ℝ) := by
        dsimp only [B_G]
        rw [div_le_div_iff_of_pos_right hG_pos]
        have hjm : (j : ℝ) * M_w ≤ ((j : ℝ) + 1) * (M_w + 1) := by
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          exact mul_le_mul (by linarith) (by linarith) hMw_nn (by linarith)
        have h1 : 4 * (j : ℝ) * M_w ≤ 4 * ((j : ℝ) + 1) * (M_w + 1) * (8 : ℝ) ^ j := by
          calc 4 * (j : ℝ) * M_w = 4 * ((j : ℝ) * M_w) * 1 := by ring
            _ ≤ 4 * (((j : ℝ) + 1) * (M_w + 1)) * (8 : ℝ) ^ j := by
              refine mul_le_mul ?_ h8j_ge1 (by norm_num) (by positivity)
              exact mul_le_mul_of_nonneg_left hjm (by norm_num)
            _ = 4 * ((j : ℝ) + 1) * (M_w + 1) * (8 : ℝ) ^ j := by ring
        have h2 : M_w * (8 : ℝ) ^ j * (4 * (j : ℝ)) ≤ 4 * ((j : ℝ) + 1) * (M_w + 1) * (8 : ℝ) ^ j := by
          calc M_w * (8 : ℝ) ^ j * (4 * (j : ℝ)) = 4 * ((j : ℝ) * M_w) * (8 : ℝ) ^ j := by ring
            _ ≤ 4 * (((j : ℝ) + 1) * (M_w + 1)) * (8 : ℝ) ^ j := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hjm (by norm_num)
            _ = 4 * ((j : ℝ) + 1) * (M_w + 1) * (8 : ℝ) ^ j := by ring
        linarith only [h1, h2]
      have hBG_nn : 0 ≤ B_G := by dsimp only [B_G]; positivity
      have hsq : B_G ^ 2 ≤ (8 * ((j : ℝ) + 1) * (M_w + 1) * (8 : ℝ) ^ j / (G : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hBG_nn hBG_le 2
      have h64 : ((8 : ℝ) ^ j) ^ 2 = (64 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hrhs_sq : (8 * ((j : ℝ) + 1) * (M_w + 1) * (8 : ℝ) ^ j / (G : ℝ)) ^ 2 =
          8 ^ 2 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j / (G : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, h64]
      rw [hrhs_sq] at hsq
      calc 13 * B_G ^ 2
          ≤ 13 * (8 ^ 2 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j / (G : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (832 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 := by ring
        _ ≤ (1000 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hpos_fac : 0 ≤ ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j := by positivity
            linarith only [hpos_fac]
    have hrearr : ∀ (u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ c_j c_M c_8 c_G c_k : ℝ),
        u₁ + c_M * c_8 * u₂ + u₃ + u₄ + 4 * c_j * (c_M * (1 / c_G + 1 / c_k)) + 4 * u₅ + 2 * u₆ +
          c_M * c_8 * (u₇ + c_j * u₈ + 4 * c_j * (1 / c_G + 1 / c_k) + 4 * c_j * u₉ + 2 * c_j * u₁₀) =
        u₁ + c_M * c_8 * u₂ + u₃ + u₄ + 4 * c_j * c_M / c_k + 4 * u₅ + 2 * u₆ +
          c_M * c_8 * u₇ + c_M * c_8 * c_j * u₈ + c_M * c_8 * 4 * c_j / c_k +
          c_M * c_8 * 4 * c_j * u₉ + c_M * c_8 * 2 * c_j * u₁₀ +
          (4 * c_j * c_M + c_M * c_8 * (4 * c_j)) / c_G := by
      intros; ring
    have hdev_le : multiArcDev (σ * BoxReconnectQ25.liftPerm T hT (φ wInv)) shiftA w η μ ≤
        S_uncut + M_w * 8 ^ j * M_uncut + E_tens wInv + S_part +
        4 * (j : ℝ) * M_w / (k : ℝ) + 4 * E_blkM wInv + 2 * S_marg +
        M_w * 8 ^ j * E_seg wInv + M_w * 8 ^ j * (j : ℝ) * |cMass - η| +
        M_w * 8 ^ j * 4 * (j : ℝ) / (k : ℝ) + M_w * 8 ^ j * 4 * (j : ℝ) * E_blkS wInv +
        M_w * 8 ^ j * 2 * (j : ℝ) * S_seg + B_G := by
      refine hbound.trans_eq ?_
      exact hrearr S_uncut M_uncut (E_tens wInv) S_part (E_blkM wInv) S_marg
        (E_seg wInv) |cMass - η| (E_blkS wInv) S_seg (j : ℝ) M_w ((8 : ℝ) ^ j) (G : ℝ) (k : ℝ)
    have hsq1 := pow_le_pow_left₀ hdev_nn hdev_le 2
    have hcs := hcs13_abs S_uncut (M_w * 8 ^ j * M_uncut) (E_tens wInv) S_part
      (4 * (j : ℝ) * M_w / (k : ℝ)) (4 * E_blkM wInv) (2 * S_marg)
      (M_w * 8 ^ j * E_seg wInv) (M_w * 8 ^ j * (j : ℝ) * |cMass - η|)
      (M_w * 8 ^ j * 4 * (j : ℝ) / (k : ℝ)) (M_w * 8 ^ j * 4 * (j : ℝ) * E_blkS wInv)
      (M_w * 8 ^ j * 2 * (j : ℝ) * S_seg) B_G
    have hfin : ∀ (lhs sum12 bg rhs : ℝ), lhs ≤ 13 * (sum12 + bg) → 13 * bg ≤ rhs → lhs ≤ 13 * sum12 + rhs := by
      intro lhs sum12 bg rhs h1 h2; linarith only [h1, h2]
    exact hfin _ _ (B_G ^ 2) _ (hsq1.trans hcs) hBG_sq
  -- Now bound `unifK k` of the 4 random squared terms `E_tens^2`, `E_seg^2`, `E_blkM^2`, `E_blkS^2`:
  set Pj : ℝ := (Fintype.card (FinPart j) : ℝ)
  set Nshape : ℝ := ((G + 1 : ℝ) ^ (4 * j))
  have hcard_shape : (Fintype.card (Fin j → GridShape G) : ℝ) = Nshape := by
    have h1 : Fintype.card (GridShape G) = (G + 1) ^ 4 := by
      dsimp only [GridShape]
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
    rw [Fintype.card_fun, Fintype.card_fin, h1, ← pow_mul]
    push_cast; rfl
  have hE_tens_sq : unifK k (fun wInv => (E_tens wInv) ^ 2) ≤
      Pj ^ 2 * Nshape ^ 2 * (64 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 / (k : ℝ) +
        2 * ((j : ℝ) + 1) ^ 3 * V_coord) := by
    have hcs_pt : ∀ wInv : Equiv.Perm (Fin k),
        (E_tens wInv) ^ 2 ≤ Pj * Nshape * ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G,
          ((∑ s : Fin Pt.val.card → Fin k,
              if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
            partTotalWeight σ T hT shiftA w Pt *
              ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)) ^ 2 := by
      intro wInv
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (FinPart j))
        (fun Pt => ∑ p : Fin j → GridShape G,
          |(∑ s : Fin Pt.val.card → Fin k,
              if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
            partTotalWeight σ T hT shiftA w Pt *
              ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)|)
      rw [Finset.card_univ] at h1
      have h2 : ∀ Pt : FinPart j,
          (∑ p : Fin j → GridShape G,
            |(∑ s : Fin Pt.val.card → Fin k,
                if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
              partTotalWeight σ T hT shiftA w Pt *
                ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)|) ^ 2 ≤
          Nshape * ∑ p : Fin j → GridShape G,
            ((∑ s : Fin Pt.val.card → Fin k,
                if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
              partTotalWeight σ T hT shiftA w Pt *
                ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)) ^ 2 := by
        intro Pt
        have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin j → GridShape G))
          (fun p => |(∑ s : Fin Pt.val.card → Fin k,
              if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
            partTotalWeight σ T hT shiftA w Pt *
              ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)|)
        simp_rw [sq_abs] at h
        rw [Finset.card_univ, hcard_shape] at h
        exact h
      calc (E_tens wInv) ^ 2
          ≤ Pj * ∑ Pt : FinPart j, _ := h1
        _ ≤ Pj * ∑ Pt : FinPart j, Nshape * ∑ p : Fin j → GridShape G, _ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Pt _ => h2 Pt) (by positivity)
        _ = _ := by rw [← Finset.mul_sum, mul_assoc]
    have hterm : ∀ (Pt : FinPart j) (p : Fin j → GridShape G),
        unifK k (fun wInv =>
          ((∑ s : Fin Pt.val.card → Fin k,
              if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
            partTotalWeight σ T hT shiftA w Pt *
              ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)) ^ 2) ≤
        64 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 / (k : ℝ) + 2 * ((j : ℝ) + 1) ^ 3 * V_coord := by
      intro Pt p
      have hm_le_j : Pt.val.card ≤ j := part_card_le Pt
      have hm8 : 8 * Pt.val.card ^ 2 ≤ k := by
        have : Pt.val.card ≤ max 1 j := hm_le_j.trans (le_max_right 1 j)
        nlinarith
      have hM_nn : ∀ s, 0 ≤ partTensor σ T hT shiftA w Pt s := fun s => by
        unfold partTensor; split_ifs
        · exact Finset.sum_nonneg fun z _ => by split_ifs; exact hw_nn z; exact le_rfl
        · exact le_rfl
      have hM_hol : ∀ s, ¬ Function.Injective s → partTensor σ T hT shiftA w Pt s = 0 := fun s h => by
        unfold partTensor; rw [ite_eq_right h]
      have hraw := unifK_tensor_box_sq_le hk0 hm8 (blockGridSet (k := k) Pt p)
        (partTensor σ T hT shiftA w Pt) hM_nn hM_hol
      -- Compare `partTotalWeight Pt ≤ M_w` and marginal square sum `≤ V_coord`:
      have hW_nn : 0 ≤ partTotalWeight σ T hT shiftA w Pt := Finset.sum_nonneg fun s _ => hM_nn s
      have hW_sq : (partTotalWeight σ T hT shiftA w Pt) ^ 2 ≤ M_w ^ 2 :=
        pow_le_pow_left₀ hW_nn (hpart_tot_le Pt) 2
      have hm_le : (Pt.val.card : ℝ) ≤ (j : ℝ) + 1 := by
        have : (Pt.val.card : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm_le_j
        linarith
      have hcoeff1 : (48 * (Pt.val.card : ℝ) ^ 2 + 16 * (Pt.val.card : ℝ) ^ 4) / (k : ℝ) *
          (partTotalWeight σ T hT shiftA w Pt) ^ 2 ≤
          64 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 / (k : ℝ) := by
        have h1 : (Pt.val.card : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ 4 := by
          have : (Pt.val.card : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
          have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
          exact this.trans (pow_le_pow_right₀ hj1 (by norm_num))
        have h2 : (Pt.val.card : ℝ) ^ 4 ≤ ((j : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 4
        have h3 : 48 * (Pt.val.card : ℝ) ^ 2 + 16 * (Pt.val.card : ℝ) ^ 4 ≤ 64 * ((j : ℝ) + 1) ^ 4 := by linarith
        have h4 := mul_le_mul (div_le_div_of_nonneg_right h3 hk_pos.le) hW_sq (sq_nonneg _) (by positivity)
        linarith [show 64 * ((j : ℝ) + 1) ^ 4 / (k : ℝ) * M_w ^ 2 =
            64 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 / (k : ℝ) by ring]
      have hmarg_le_V : (∑ b : Fin Pt.val.card, ∑ x : Fin k,
          (∑ s : Fin Pt.val.card → Fin k, if s b = x then partTensor σ T hT shiftA w Pt s else 0) ^ 2) ≤
          V_coord := by
        -- Pick a representative `rep b ∈ (partEnum Pt b).val`; `rep` is injective since blocks are disjoint!
        let rep : Fin Pt.val.card → Fin j := fun b =>
          Classical.choose (Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property)
        have hrep_mem : ∀ b, rep b ∈ (partEnum Pt b).val := fun b =>
          Classical.choose_spec (Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property)
        have hrep_inj : Function.Injective rep := by
          intro b₁ b₂ heq
          apply (partEnum Pt).injective
          apply Subtype.ext
          exact (Pt.property.2 (rep b₁)).unique
            ⟨(partEnum Pt b₁).property, hrep_mem b₁⟩
            ⟨(partEnum Pt b₂).property, heq ▸ hrep_mem b₂⟩
        have hper_b : ∀ b : Fin Pt.val.card,
            (∑ x : Fin k, (∑ s : Fin Pt.val.card → Fin k,
              if s b = x then partTensor σ T hT shiftA w Pt s else 0) ^ 2) ≤
            ∑ x : Fin k, (coordSegWeight σ T hT shiftA w (rep b) x) ^ 2 := by
          intro b
          refine Finset.sum_le_sum fun x _ => ?_
          have hnn : 0 ≤ ∑ s : Fin Pt.val.card → Fin k,
              if s b = x then partTensor σ T hT shiftA w Pt s else 0 :=
            Finset.sum_nonneg fun s _ => by split_ifs; exact hM_nn s; exact le_rfl
          exact pow_le_pow_left₀ hnn
            (partTensor_marginal_le_coordSegWeight σ T hT shiftA w hw_nn Pt b (rep b) (hrep_mem b) x) 2
        calc _ ≤ ∑ b : Fin Pt.val.card, ∑ x : Fin k, (coordSegWeight σ T hT shiftA w (rep b) x) ^ 2 :=
              Finset.sum_le_sum fun b _ => hper_b b
          _ = ∑ i ∈ (Finset.univ : Finset (Fin Pt.val.card)).image rep,
                ∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2 :=
              (Finset.sum_image (f := fun i : Fin j => ∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2)
                (fun _ _ _ _ h => hrep_inj h)).symm
          _ ≤ ∑ i : Fin j, ∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm3_le : (Pt.val.card : ℝ) ^ 3 ≤ ((j : ℝ) + 1) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 3
      have hcoeff2 : 2 * (Pt.val.card : ℝ) ^ 3 *
          (∑ b : Fin Pt.val.card, ∑ x : Fin k,
            (∑ s : Fin Pt.val.card → Fin k, if s b = x then partTensor σ T hT shiftA w Pt s else 0) ^ 2) ≤
          2 * ((j : ℝ) + 1) ^ 3 * V_coord := by
        have hsum_nn : 0 ≤ ∑ b : Fin Pt.val.card, ∑ x : Fin k,
            (∑ s : Fin Pt.val.card → Fin k, if s b = x then partTensor σ T hT shiftA w Pt s else 0) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (by linarith) hmarg_le_V hsum_nn (by positivity)
      exact hraw.trans (add_le_add hcoeff1 hcoeff2)
    calc unifK k (fun wInv => (E_tens wInv) ^ 2)
        ≤ unifK k (fun wInv => Pj * Nshape * ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G,
            ((∑ s : Fin Pt.val.card → Fin k,
                if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
              partTotalWeight σ T hT shiftA w Pt *
                ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)) ^ 2) :=
          hunif_mono _ _ hcs_pt
      _ = Pj * Nshape * ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G, unifK k (fun wInv =>
            ((∑ s : Fin Pt.val.card → Fin k,
                if ∀ b, wInv (s b) ∈ blockGridSet (k := k) Pt p b then partTensor σ T hT shiftA w Pt s else 0) -
              partTotalWeight σ T hT shiftA w Pt *
                ∏ b : Fin Pt.val.card, ((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ)) ^ 2) := by
          rw [hunif_mul, hunif_sum]; simp_rw [hunif_sum]
      _ ≤ Pj * Nshape * ∑ _Pt : FinPart j, ∑ _p : Fin j → GridShape G,
            (64 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 / (k : ℝ) + 2 * ((j : ℝ) + 1) ^ 3 * V_coord) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun Pt _ => Finset.sum_le_sum fun p _ => hterm Pt p) (by positivity)
      _ = Pj ^ 2 * Nshape ^ 2 * (64 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 / (k : ℝ) +
            2 * ((j : ℝ) + 1) ^ 3 * V_coord) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_shape]
          ring
  have hE_seg_sq : unifK k (fun wInv => (E_seg wInv) ^ 2) ≤
      Pj ^ 2 * Nshape ^ 2 * (j : ℝ) ^ 2 * (64 / (k : ℝ) + 2 * V_seg) := by
    have hcs_pt : ∀ wInv : Equiv.Perm (Fin k),
        (E_seg wInv) ^ 2 ≤ Pj * Nshape * (j : ℝ) * ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G,
          ∑ b : Fin Pt.val.card,
            ((∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))) ^ 2 := by
      intro wInv
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (FinPart j))
        (fun Pt => ∑ p : Fin j → GridShape G, ∑ b : Fin Pt.val.card,
          |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
            cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|)
      rw [Finset.card_univ] at h1
      have h2 : ∀ Pt : FinPart j,
          (∑ p : Fin j → GridShape G, ∑ b : Fin Pt.val.card,
            |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|) ^ 2 ≤
          Nshape * (j : ℝ) * ∑ p : Fin j → GridShape G, ∑ b : Fin Pt.val.card,
            ((∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))) ^ 2 := by
        intro Pt
        have hp := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin j → GridShape G))
          (fun p => ∑ b : Fin Pt.val.card,
            |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|)
        rw [Finset.card_univ, hcard_shape] at hp
        have hb : ∀ p : Fin j → GridShape G,
            (∑ b : Fin Pt.val.card,
              |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
                cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|) ^ 2 ≤
            (j : ℝ) * ∑ b : Fin Pt.val.card,
              ((∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
                cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))) ^ 2 := by
          intro p
          have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin Pt.val.card))
            (fun b => |(∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
              cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))|)
          simp_rw [sq_abs] at h
          rw [Finset.card_univ, Fintype.card_fin] at h
          have hj : (Pt.val.card : ℝ) ≤ (j : ℝ) := by exact_mod_cast part_card_le Pt
          exact h.trans (mul_le_mul_of_nonneg_right hj (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        calc _ ≤ Nshape * ∑ p : Fin j → GridShape G, _ := hp
          _ ≤ Nshape * ∑ p : Fin j → GridShape G, (j : ℝ) * _ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hb p) (by positivity)
          _ = _ := by rw [← Finset.mul_sum, mul_assoc]
      calc (E_seg wInv) ^ 2
          ≤ Pj * ∑ Pt : FinPart j, _ := h1
        _ ≤ Pj * ∑ Pt : FinPart j, Nshape * (j : ℝ) * _ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Pt _ => h2 Pt) (by positivity)
        _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
    have hterm : ∀ (Pt : FinPart j) (p : Fin j → GridShape G) (b : Fin Pt.val.card),
        unifK k (fun wInv =>
          ((∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
            cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))) ^ 2) ≤
        64 / (k : ℝ) + 2 * V_seg := by
      intro Pt p b
      have h := unifK_1d_box_sq_le hk8_1 (blockGridSet (k := k) Pt p b) segW hsegW_nn
      have hcm_eq : ∑ x : Fin k, segW x = cMass := by rfl
      rw [hcm_eq] at h
      have hcm_sq : cMass ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hcMass_nn hcMass_le1 2
      have hmul : 64 / (k : ℝ) * cMass ^ 2 ≤ 64 / (k : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hcm_sq (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hk_pos.le)
      exact h.trans (add_le_add hmul le_rfl)
    calc unifK k (fun wInv => (E_seg wInv) ^ 2)
        ≤ unifK k (fun wInv => Pj * Nshape * (j : ℝ) * ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G,
            ∑ b : Fin Pt.val.card,
              ((∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
                cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))) ^ 2) :=
          hunif_mono _ _ hcs_pt
      _ = Pj * Nshape * (j : ℝ) * ∑ Pt : FinPart j, ∑ p : Fin j → GridShape G, ∑ b : Fin Pt.val.card,
            unifK k (fun wInv =>
              ((∑ x : Fin k, if wInv x ∈ blockGridSet (k := k) Pt p b then segW x else 0) -
                cMass * (((blockGridSet (k := k) Pt p b).card : ℝ) / (k : ℝ))) ^ 2) := by
          rw [hunif_mul, hunif_sum]; simp_rw [hunif_sum]
      _ ≤ Pj * Nshape * (j : ℝ) * ∑ Pt : FinPart j, ∑ _p : Fin j → GridShape G, ∑ _b : Fin Pt.val.card,
            (64 / (k : ℝ) + 2 * V_seg) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun Pt _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun b _ =>
              hterm Pt p b) (by positivity)
      _ ≤ Pj * Nshape * (j : ℝ) * ∑ _Pt : FinPart j, ∑ _p : Fin j → GridShape G,
            ((j : ℝ) * (64 / (k : ℝ) + 2 * V_seg)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Pt _ => Finset.sum_le_sum fun _ _ => ?_) (by positivity)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hj : (Pt.val.card : ℝ) ≤ (j : ℝ) := by exact_mod_cast part_card_le Pt
          exact mul_le_mul_of_nonneg_right hj (by positivity)
      _ = Pj ^ 2 * Nshape ^ 2 * (j : ℝ) ^ 2 * (64 / (k : ℝ) + 2 * V_seg) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_shape]
          ring
  have hE_blkM_sq : unifK k (fun wInv => (E_blkM wInv) ^ 2) ≤
      (j : ℝ) * (G : ℝ) ^ 2 * (64 * (j : ℝ) * M_w ^ 2 / (k : ℝ) + 2 * V_coord) := by
    have hcs_pt : ∀ wInv : Equiv.Perm (Fin k),
        (E_blkM wInv) ^ 2 ≤ (j : ℝ) * (G : ℝ) * ∑ i : Fin j, ∑ q : Fin G,
          ((∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
            (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))) ^ 2 := by
      intro wInv
      have h1 := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin j))
        (fun i => ∑ q : Fin G,
          |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
            (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ∀ i : Fin j,
          (∑ q : Fin G,
            |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
              (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|) ^ 2 ≤
          (G : ℝ) * ∑ q : Fin G,
            ((∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
              (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))) ^ 2 := by
        intro i
        have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin G))
          (fun q => |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
            (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))|)
        simp_rw [sq_abs] at h
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact h
      calc (E_blkM wInv) ^ 2
          ≤ (j : ℝ) * ∑ i : Fin j, _ := h1
        _ ≤ (j : ℝ) * ∑ i : Fin j, (G : ℝ) * _ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i) (Nat.cast_nonneg _)
        _ = _ := by rw [← Finset.mul_sum, mul_assoc]
    calc unifK k (fun wInv => (E_blkM wInv) ^ 2)
        ≤ unifK k (fun wInv => (j : ℝ) * (G : ℝ) * ∑ i : Fin j, ∑ q : Fin G,
            ((∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
              (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))) ^ 2) :=
          hunif_mono _ _ hcs_pt
      _ = (j : ℝ) * (G : ℝ) * ∑ i : Fin j, ∑ q : Fin G,
            unifK k (fun wInv =>
              ((∑ x : Fin k, if wInv x ∈ gridBlock k G q then coordSegWeight σ T hT shiftA w i x else 0) -
                (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) * (((gridBlock k G q).card : ℝ) / (k : ℝ))) ^ 2) := by
          rw [hunif_mul, hunif_sum]; simp_rw [hunif_sum]
      _ ≤ (j : ℝ) * (G : ℝ) * ∑ i : Fin j, ∑ _q : Fin G,
            (64 / (k : ℝ) * M_w ^ 2 + 2 * ∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => ?_) (by positivity)
          have h := unifK_1d_box_sq_le hk8_1 (gridBlock k G q) (coordSegWeight σ T hT shiftA w i) (hcoord_nn i)
          have hsq : (∑ x : Fin k, coordSegWeight σ T hT shiftA w i x) ^ 2 ≤ M_w ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hcoord_nn i x) (hcoord_sum_le i) 2
          exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hk_pos.le)) le_rfl)
      _ = (j : ℝ) * (G : ℝ) ^ 2 * (64 * (j : ℝ) * M_w ^ 2 / (k : ℝ) + 2 * V_coord) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          dsimp only [V_coord]; ring
  have hE_blkS_sq : unifK k (fun wInv => (E_blkS wInv) ^ 2) ≤ (G : ℝ) ^ 2 * (64 / (k : ℝ) + 2 * V_seg) := by
    have hcs_pt : ∀ wInv : Equiv.Perm (Fin k),
        (E_blkS wInv) ^ 2 ≤ (G : ℝ) * ∑ q : Fin G,
          ((∑ x : Fin k, if wInv x ∈ gridBlock k G q then segW x else 0) -
            cMass * (((gridBlock k G q).card : ℝ) / (k : ℝ))) ^ 2 := by
      intro wInv
      have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin G))
        (fun q => |(∑ x : Fin k, if wInv x ∈ gridBlock k G q then segW x else 0) -
          cMass * (((gridBlock k G q).card : ℝ) / (k : ℝ))|)
      simp_rw [sq_abs] at h
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h
    calc unifK k (fun wInv => (E_blkS wInv) ^ 2)
        ≤ unifK k (fun wInv => (G : ℝ) * ∑ q : Fin G,
            ((∑ x : Fin k, if wInv x ∈ gridBlock k G q then segW x else 0) -
              cMass * (((gridBlock k G q).card : ℝ) / (k : ℝ))) ^ 2) :=
          hunif_mono _ _ hcs_pt
      _ = (G : ℝ) * ∑ q : Fin G, unifK k (fun wInv =>
            ((∑ x : Fin k, if wInv x ∈ gridBlock k G q then segW x else 0) -
              cMass * (((gridBlock k G q).card : ℝ) / (k : ℝ))) ^ 2) := by
          rw [hunif_mul, hunif_sum]
      _ ≤ (G : ℝ) * ∑ _q : Fin G, (64 / (k : ℝ) + 2 * V_seg) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (Nat.cast_nonneg _)
          have h := unifK_1d_box_sq_le hk8_1 (gridBlock k G q) segW hsegW_nn
          have hcm_eq : ∑ x : Fin k, segW x = cMass := by rfl
          rw [hcm_eq] at h
          have hcm_sq : cMass ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ hcMass_nn hcMass_le1 2
          have hmul : 64 / (k : ℝ) * cMass ^ 2 ≤ 64 / (k : ℝ) := by
            simpa using mul_le_mul_of_nonneg_left hcm_sq (div_nonneg (by norm_num : (0 : ℝ) ≤ 64) hk_pos.le)
          exact h.trans (add_le_add hmul le_rfl)
      _ = (G : ℝ) ^ 2 * (64 / (k : ℝ) + 2 * V_seg) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Deterministic Cauchy-Schwarz bounds for `S_uncut^2`, `S_part^2`, `S_marg^2`, `S_seg^2`:
  have hS_uncut_sq : S_uncut ^ 2 ≤ (j : ℝ) * V_uncut := by
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin j))
      (fun i => Real.sqrt (uncutCycleSq σ T shiftA w i))
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hsq : ∀ i : Fin j, (Real.sqrt (uncutCycleSq σ T shiftA w i)) ^ 2 = uncutCycleSq σ T shiftA w i :=
      fun i => Real.sq_sqrt (huncut_nn i)
    simp_rw [hsq] at h; exact h
  have hS_part_sq : S_part ^ 2 ≤ Pj * V_part := by
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (FinPart j))
      (fun Pt => |partTotalWeight σ T hT shiftA w Pt - μ Pt|)
    rw [Finset.card_univ] at h
    simp_rw [sq_abs] at h; exact h
  have hS_marg_sq : S_marg ^ 2 ≤ (j : ℝ) * V_coord := by
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin j))
      (fun i => Real.sqrt (∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2))
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hsq : ∀ i : Fin j,
        (Real.sqrt (∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2)) ^ 2 =
        ∑ x : Fin k, (coordSegWeight σ T hT shiftA w i x) ^ 2 :=
      fun i => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq] at h; exact h
  have hS_seg_sq : S_seg ^ 2 = V_seg := Real.sq_sqrt hV_seg_nn
  -- Apply `unifK` monotonicity to `hpt_sq` and pull out all constants!
  have h64 : ((8 : ℝ) ^ j) ^ 2 = (64 : ℝ) ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hbase_le : unifK k (fun wInv => (multiArcDev (σ * BoxReconnectQ25.liftPerm T hT (φ wInv)) shiftA w η μ) ^ 2) ≤
      13 * (S_uncut ^ 2 +
        M_w ^ 2 * (64 : ℝ) ^ j * M_uncut ^ 2 +
        unifK k (fun wInv => (E_tens wInv) ^ 2) +
        S_part ^ 2 +
        16 * (j : ℝ) ^ 2 * M_w ^ 2 * (1 / (k : ℝ)) +
        16 * unifK k (fun wInv => (E_blkM wInv) ^ 2) +
        4 * S_marg ^ 2 +
        M_w ^ 2 * (64 : ℝ) ^ j * unifK k (fun wInv => (E_seg wInv) ^ 2) +
        M_w ^ 2 * (64 : ℝ) ^ j * (j : ℝ) ^ 2 * (cMass - η) ^ 2 +
        M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * (1 / (k : ℝ)) +
        M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * unifK k (fun wInv => (E_blkS wInv) ^ 2) +
        M_w ^ 2 * (64 : ℝ) ^ j * 4 * (j : ℝ) ^ 2 * S_seg ^ 2) +
      (1000 * ((j : ℝ) + 1) ^ 2 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j) / (G : ℝ) ^ 2 := by
    have hstep1 := hunif_mono _ _ hpt_sq
    simp_rw [hunif_add, hunif_mul, hunif_const] at hstep1
    have hsq_k1 : (4 * (j : ℝ) * M_w / (k : ℝ)) ^ 2 ≤ 16 * (j : ℝ) ^ 2 * M_w ^ 2 * (1 / (k : ℝ)) := by
      have : (4 * (j : ℝ) * M_w / (k : ℝ)) ^ 2 = 16 * (j : ℝ) ^ 2 * M_w ^ 2 * (1 / (k : ℝ) ^ 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)
    have hsq_k2 : (M_w * 8 ^ j * 4 * (j : ℝ) / (k : ℝ)) ^ 2 ≤
        M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * (1 / (k : ℝ)) := by
      have : (M_w * 8 ^ j * 4 * (j : ℝ) / (k : ℝ)) ^ 2 =
          M_w ^ 2 * ((8 : ℝ) ^ j) ^ 2 * 16 * (j : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) := by ring
      rw [this, h64]; exact mul_le_mul_of_nonneg_left hinv_sq_le (by positivity)
    have hrew1 : (M_w * (8 : ℝ) ^ j * M_uncut) ^ 2 = M_w ^ 2 * (64 : ℝ) ^ j * M_uncut ^ 2 := by
      rw [mul_pow, mul_pow, h64]
    have hrew2 : ∀ x : ℝ, (4 * x) ^ 2 = 16 * x ^ 2 := fun x => by ring
    have hrew3 : (2 * S_marg) ^ 2 = 4 * S_marg ^ 2 := by ring
    have hrew4 : ∀ x : ℝ, (M_w * (8 : ℝ) ^ j * x) ^ 2 = M_w ^ 2 * (64 : ℝ) ^ j * x ^ 2 := fun x => by
      rw [mul_pow, mul_pow, h64]
    have hrew5 : (M_w * (8 : ℝ) ^ j * (j : ℝ) * |cMass - η|) ^ 2 =
        M_w ^ 2 * (64 : ℝ) ^ j * (j : ℝ) ^ 2 * (cMass - η) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, h64, sq_abs]
    have hrew6 : ∀ x : ℝ, (M_w * (8 : ℝ) ^ j * 4 * (j : ℝ) * x) ^ 2 =
        M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * x ^ 2 := fun x => by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, h64]; ring
    have hrew7 : (M_w * (8 : ℝ) ^ j * 2 * (j : ℝ) * S_seg) ^ 2 =
        M_w ^ 2 * (64 : ℝ) ^ j * 4 * (j : ℝ) ^ 2 * S_seg ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, h64]; ring
    simp only [hrew1, hrew2, hrew3, hrew4, hrew5, hrew6, hrew7, hunif_add, hunif_mul, hunif_const] at hstep1
    linarith only [hstep1, hsq_k1, hsq_k2]
  -- Collect every coefficient under `C_base = (Pj+1)^2 * (Nshape+1)^2 * (G+1)^2 * (j+1)^6 * (M_w+1)^2 * 64^j`:
  set B_unit : ℝ := (Pj + 1) ^ 2 * (Nshape + 1) ^ 2 * ((G : ℝ) + 1) ^ 2 *
    ((j : ℝ) + 1) ^ 6 * (M_w + 1) ^ 2 * (64 : ℝ) ^ j
  have hrewire_eq : rewireConst j G M_w = 100000 * B_unit := by
    unfold rewireConst; dsimp only [B_unit, Pj, Nshape]; ring
  have hPj_nn : (0 : ℝ) ≤ Pj := Nat.cast_nonneg _
  have hNs_nn : (0 : ℝ) ≤ Nshape := by dsimp only [Nshape]; positivity
  have hG_nn : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg _
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hPj1 : (1 : ℝ) ≤ Pj + 1 := by linarith only [hPj_nn]
  have hNs1 : (1 : ℝ) ≤ Nshape + 1 := by linarith only [hNs_nn]
  have hG1 : (1 : ℝ) ≤ (G : ℝ) + 1 := by linarith only [hG_nn]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith only [hj_nn]
  have hMw1 : (1 : ℝ) ≤ M_w + 1 := by linarith only [hMw_nn]
  have h64_ge1 : (1 : ℝ) ≤ (64 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hPj_le : Pj ≤ Pj + 1 := by linarith only []
  have hPj_sq : Pj ^ 2 ≤ (Pj + 1) ^ 2 := pow_le_pow_left₀ hPj_nn hPj_le 2
  have hPj_le_sq : Pj ≤ (Pj + 1) ^ 2 := hPj_le.trans (le_self_pow₀ hPj1 (by norm_num))
  have hNs_sq : Nshape ^ 2 ≤ (Nshape + 1) ^ 2 := pow_le_pow_left₀ hNs_nn (by linarith only []) 2
  have hG_sq : (G : ℝ) ^ 2 ≤ ((G : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hG_nn (by linarith only []) 2
  have hj_le6 : (j : ℝ) ≤ ((j : ℝ) + 1) ^ 6 :=
    (show (j : ℝ) ≤ (j : ℝ) + 1 by linarith only []).trans (le_self_pow₀ hj1 (by norm_num))
  have hj2_le6 : (j : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ 6 :=
    (pow_le_pow_left₀ hj_nn (by linarith only []) 2).trans (pow_le_pow_right₀ hj1 (by norm_num))
  have hj3_le6 : ((j : ℝ) + 1) ^ 3 ≤ ((j : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hj1 (by norm_num)
  have hj4_le6 : ((j : ℝ) + 1) ^ 4 ≤ ((j : ℝ) + 1) ^ 6 := pow_le_pow_right₀ hj1 (by norm_num)
  have hj4_raw_le6 : (j : ℝ) ^ 4 ≤ ((j : ℝ) + 1) ^ 6 :=
    (pow_le_pow_left₀ hj_nn (by linarith only []) 4).trans hj4_le6
  have hMw_sq : M_w ^ 2 ≤ (M_w + 1) ^ 2 := pow_le_pow_left₀ hMw_nn (by linarith only []) 2
  have h1_le_Pj2 : (1 : ℝ) ≤ (Pj + 1) ^ 2 := one_le_pow₀ hPj1
  have h1_le_Ns2 : (1 : ℝ) ≤ (Nshape + 1) ^ 2 := one_le_pow₀ hNs1
  have h1_le_G2 : (1 : ℝ) ≤ ((G : ℝ) + 1) ^ 2 := one_le_pow₀ hG1
  have h1_le_j6 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 6 := one_le_pow₀ hj1
  have h1_le_Mw2 : (1 : ℝ) ≤ (M_w + 1) ^ 2 := one_le_pow₀ hMw1
  -- Helper: any product `a * b * c * d * e * f` of nonnegative factors bounded by the 6 components of `B_unit` is `≤ B_unit`!
  have hprod_le_B : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ : ℝ},
      0 ≤ a₁ → a₁ ≤ (Pj + 1) ^ 2 →
      0 ≤ a₂ → a₂ ≤ (Nshape + 1) ^ 2 →
      0 ≤ a₃ → a₃ ≤ ((G : ℝ) + 1) ^ 2 →
      0 ≤ a₄ → a₄ ≤ ((j : ℝ) + 1) ^ 6 →
      0 ≤ a₅ → a₅ ≤ (M_w + 1) ^ 2 →
      0 ≤ a₆ → a₆ ≤ (64 : ℝ) ^ j →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ B_unit := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h10 h1 h20 h2 h30 h3 h40 h4 h50 h5 h60 h6
    dsimp only [B_unit]
    have m12 := mul_le_mul h1 h2 h20 (by positivity)
    have m123 := mul_le_mul m12 h3 h30 (by positivity)
    have m1234 := mul_le_mul m123 h4 h40 (by positivity)
    have m12345 := mul_le_mul m1234 h5 h50 (by positivity)
    exact mul_le_mul m12345 h6 h60 (by positivity)
  -- Bound each of the 12 terms inside `13 * (...)`:
  have ht1 : S_uncut ^ 2 ≤ B_unit * V_uncut :=
    hS_uncut_sq.trans (mul_le_mul_of_nonneg_right
      (by
        simpa using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
          (Nat.cast_nonneg j) hj_le6 zero_le_one h1_le_Mw2 zero_le_one h64_ge1) hV_uncut_nn)
  have ht2 : M_w ^ 2 * (64 : ℝ) ^ j * M_uncut ^ 2 ≤ B_unit * M_uncut ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by
        simpa using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
          zero_le_one h1_le_j6 (sq_nonneg _) hMw_sq (by positivity) le_rfl) (sq_nonneg _)
  have ht3 : unifK k (fun wInv => (E_tens wInv) ^ 2) ≤
      64 * B_unit * (1 / (k : ℝ)) + 2 * B_unit * V_coord := by
    refine hE_tens_sq.trans ?_
    have hc1 : Pj ^ 2 * Nshape ^ 2 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B (sq_nonneg _) hPj_sq (sq_nonneg _) hNs_sq zero_le_one h1_le_G2
        (by positivity) hj4_le6 (sq_nonneg _) hMw_sq zero_le_one h64_ge1
    have hc2 : Pj ^ 2 * Nshape ^ 2 * ((j : ℝ) + 1) ^ 3 ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B (sq_nonneg _) hPj_sq (sq_nonneg _) hNs_sq zero_le_one h1_le_G2
        (by positivity) hj3_le6 zero_le_one h1_le_Mw2 zero_le_one h64_ge1
    have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ 64 * (1 / (k : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 2 * V_coord)
    have heq : Pj ^ 2 * Nshape ^ 2 * (64 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2 / (k : ℝ) +
        2 * ((j : ℝ) + 1) ^ 3 * V_coord) =
        (Pj ^ 2 * Nshape ^ 2 * ((j : ℝ) + 1) ^ 4 * M_w ^ 2) * (64 * (1 / (k : ℝ))) +
        (Pj ^ 2 * Nshape ^ 2 * ((j : ℝ) + 1) ^ 3) * (2 * V_coord) := by ring
    linarith only [heq, h1, h2]
  have ht4 : S_part ^ 2 ≤ B_unit * V_part :=
    hS_part_sq.trans (mul_le_mul_of_nonneg_right
      (by
        simpa using hprod_le_B (Nat.cast_nonneg _) hPj_le_sq zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
          zero_le_one h1_le_j6 zero_le_one h1_le_Mw2 zero_le_one h64_ge1) hV_part_nn)
  have ht5 : 16 * (j : ℝ) ^ 2 * M_w ^ 2 * (1 / (k : ℝ)) ≤ 16 * B_unit * (1 / (k : ℝ)) := by
    have hc : (j : ℝ) ^ 2 * M_w ^ 2 ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
        (sq_nonneg _) hj2_le6 (sq_nonneg _) hMw_sq zero_le_one h64_ge1
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16))
      (div_nonneg zero_le_one hk_pos.le)
    linarith only [h1, show 16 * (j : ℝ) ^ 2 * M_w ^ 2 * (1 / (k : ℝ)) = 16 * ((j : ℝ) ^ 2 * M_w ^ 2) * (1 / (k : ℝ)) by ring]
  have ht6 : 16 * unifK k (fun wInv => (E_blkM wInv) ^ 2) ≤
      1024 * B_unit * (1 / (k : ℝ)) + 32 * B_unit * V_coord := by
    refine (mul_le_mul_of_nonneg_left hE_blkM_sq (by norm_num)).trans ?_
    have hc1 : (G : ℝ) ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2 ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 (sq_nonneg _) hG_sq
        (sq_nonneg _) hj2_le6 (sq_nonneg _) hMw_sq zero_le_one h64_ge1
    have hc2 : (G : ℝ) ^ 2 * (j : ℝ) ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 (sq_nonneg _) hG_sq
        (Nat.cast_nonneg _) hj_le6 zero_le_one h1_le_Mw2 zero_le_one h64_ge1
    have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ 1024 * (1 / (k : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 32 * V_coord)
    have heq : 16 * ((j : ℝ) * (G : ℝ) ^ 2 * (64 * (j : ℝ) * M_w ^ 2 / (k : ℝ) + 2 * V_coord)) =
        ((G : ℝ) ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2) * (1024 * (1 / (k : ℝ))) +
        ((G : ℝ) ^ 2 * (j : ℝ)) * (32 * V_coord) := by ring
    linarith only [heq, h1, h2]
  have ht7 : 4 * S_marg ^ 2 ≤ 4 * B_unit * V_coord := by
    have hc : (j : ℝ) ≤ B_unit := by
      simpa using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
        (Nat.cast_nonneg _) hj_le6 zero_le_one h1_le_Mw2 zero_le_one h64_ge1
    have h1 := mul_le_mul_of_nonneg_left (hS_marg_sq.trans (mul_le_mul_of_nonneg_right hc hV_coord_nn)) (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [h1]
  have ht8 : M_w ^ 2 * (64 : ℝ) ^ j * unifK k (fun wInv => (E_seg wInv) ^ 2) ≤
      64 * B_unit * (1 / (k : ℝ)) + 2 * B_unit * V_seg := by
    refine (mul_le_mul_of_nonneg_left hE_seg_sq (by positivity)).trans ?_
    have hc : Pj ^ 2 * Nshape ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B (sq_nonneg _) hPj_sq (sq_nonneg _) hNs_sq zero_le_one h1_le_G2
        (sq_nonneg _) hj2_le6 (sq_nonneg _) hMw_sq (by positivity) le_rfl
    have h1 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 64 * (1 / (k : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * V_seg)
    have heq : M_w ^ 2 * (64 : ℝ) ^ j * (Pj ^ 2 * Nshape ^ 2 * (j : ℝ) ^ 2 * (64 / (k : ℝ) + 2 * V_seg)) =
        (Pj ^ 2 * Nshape ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j) * (64 * (1 / (k : ℝ))) +
        (Pj ^ 2 * Nshape ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j) * (2 * V_seg) := by ring
    linarith only [heq, h1, h2]
  have ht9 : M_w ^ 2 * (64 : ℝ) ^ j * (j : ℝ) ^ 2 * (cMass - η) ^ 2 ≤ B_unit * (cMass - η) ^ 2 := by
    have hc : (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
        (sq_nonneg _) hj2_le6 (sq_nonneg _) hMw_sq (by positivity) le_rfl
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (cMass - η))
    linarith only [h1, show M_w ^ 2 * (64 : ℝ) ^ j * (j : ℝ) ^ 2 * (cMass - η) ^ 2 =
      ((j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j) * (cMass - η) ^ 2 by ring]
  have ht10 : M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * (1 / (k : ℝ)) ≤ 16 * B_unit * (1 / (k : ℝ)) := by
    have hc : (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
        (sq_nonneg _) hj2_le6 (sq_nonneg _) hMw_sq (by positivity) le_rfl
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16))
      (div_nonneg zero_le_one hk_pos.le)
    linarith only [h1, show M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * (1 / (k : ℝ)) =
      16 * ((j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j) * (1 / (k : ℝ)) by ring]
  have ht11 : M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * unifK k (fun wInv => (E_blkS wInv) ^ 2) ≤
      1024 * B_unit * (1 / (k : ℝ)) + 32 * B_unit * V_seg := by
    refine (mul_le_mul_of_nonneg_left hE_blkS_sq (by positivity)).trans ?_
    have hc : (G : ℝ) ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 (sq_nonneg _) hG_sq
        (sq_nonneg _) hj2_le6 (sq_nonneg _) hMw_sq (by positivity) le_rfl
    have h1 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1024 * (1 / (k : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 32 * V_seg)
    have heq : M_w ^ 2 * (64 : ℝ) ^ j * 16 * (j : ℝ) ^ 2 * ((G : ℝ) ^ 2 * (64 / (k : ℝ) + 2 * V_seg)) =
        ((G : ℝ) ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j) * (1024 * (1 / (k : ℝ))) +
        ((G : ℝ) ^ 2 * (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j) * (32 * V_seg) := by ring
    linarith only [heq, h1, h2]
  have ht12 : M_w ^ 2 * (64 : ℝ) ^ j * 4 * (j : ℝ) ^ 2 * S_seg ^ 2 ≤ 4 * B_unit * V_seg := by
    rw [hS_seg_sq]
    have hc : (j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j ≤ B_unit := by
      simpa [mul_assoc] using hprod_le_B zero_le_one h1_le_Pj2 zero_le_one h1_le_Ns2 zero_le_one h1_le_G2
        (sq_nonneg _) hj2_le6 (sq_nonneg _) hMw_sq (by positivity) le_rfl
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4)) hV_seg_nn
    linarith only [h1, show M_w ^ 2 * (64 : ℝ) ^ j * 4 * (j : ℝ) ^ 2 * V_seg =
      4 * ((j : ℝ) ^ 2 * M_w ^ 2 * (64 : ℝ) ^ j) * V_seg by ring]
  have hB_nn : 0 ≤ B_unit := by dsimp only [B_unit]; positivity
  have hinv_k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
  have hnn1 : 0 ≤ B_unit * (1 / (k : ℝ)) := mul_nonneg hB_nn hinv_k_nn
  have hnn2 : 0 ≤ B_unit * M_uncut ^ 2 := mul_nonneg hB_nn (sq_nonneg M_uncut)
  have hnn3 : 0 ≤ B_unit * (cMass - η) ^ 2 := mul_nonneg hB_nn (sq_nonneg (cMass - η))
  have hnn4 : 0 ≤ B_unit * V_seg := mul_nonneg hB_nn hV_seg_nn
  have hnn5 : 0 ≤ B_unit * V_coord := mul_nonneg hB_nn hV_coord_nn
  have hnn6 : 0 ≤ B_unit * V_uncut := mul_nonneg hB_nn hV_uncut_nn
  have hnn7 : 0 ≤ B_unit * V_part := mul_nonneg hB_nn hV_part_nn
  rw [hrewire_eq]
  linarith only [hbase_le, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12,
    hnn1, hnn2, hnn3, hnn4, hnn5, hnn6, hnn7]

end TothWeightedMultipleArcs.MultiArcRewireMain


