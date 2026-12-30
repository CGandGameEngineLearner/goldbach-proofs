import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure

/-!
# Discrete Backward Trajectory `physTrajBwd`, Quiet Slices, and Static Hole Dirichlet Energy

Shared discrete-time engine for Sections 15.1–15.4 (`BoxVariancePrep`/`BoxVarianceQ5`)
and Section 15.8 (`ArcDiscrepancy`):
- Exact one-step recurrence for `physTrajBwd` on revealed forced steps and unrevealed hole-hole
  steps, boundary values at `m = M` (`v`) and `m = 0` (`expKernel *ᵥ v`), range preservation,
  and total-mass conservation.
- Exact slice bijection `sliceEdgeEquiv`: each chronological slice `t : Fin N` enumerates every
  torus edge `e : E d l` once, with at most `2 * d` edges incident to any vertex `y : X d l`.
- `quietSlices ex`: chronological slices with no active forced switch (`revealed ≠ some true`),
  where `expHoles` is constant, `|physTrajBwd (t*K+r) y - physTrajBwd (t*K) y| ≤ 2 * d * p`,
  and static `holeDirichlet` is bounded directly by the stepwise dissipation sum!
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd

open Finset BigOperators Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure

section PhysTrajBwdEvolution

/-- Number of unrevealed hole-hole steps at index `≥ m`. -/
def kAfter {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) : ℕ :=
  ((List.finRange (K_hh ex)).filter
    (fun r => decide (m ≤ ((hhSteps ex)[r.val]'r.isLt).val))).length

theorem kAfter_le {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) : kAfter ex m ≤ K_hh ex := by
  unfold kAfter
  have h := List.length_filter_le
    (fun r : Fin (K_hh ex) => decide (m ≤ ((hhSteps ex)[r.val]'r.isLt).val))
    (List.finRange (K_hh ex))
  simpa [List.length_finRange] using h

theorem kAfter_zero {d l N : ℕ} (ex : Exposure d l N) : kAfter ex 0 = K_hh ex := by
  unfold kAfter
  have h : (List.finRange (K_hh ex)).filter
      (fun r => decide (0 ≤ ((hhSteps ex)[r.val]'r.isLt).val)) = List.finRange (K_hh ex) := by
    rw [List.filter_eq_self]
    intro r _; exact decide_eq_true (Nat.zero_le _)
  rw [h, List.length_finRange]

theorem kAfter_full {d l N : ℕ} (ex : Exposure d l N) : kAfter ex (M_steps d l N) = 0 := by
  unfold kAfter
  have h : (List.finRange (K_hh ex)).filter
      (fun r => decide (M_steps d l N ≤ ((hhSteps ex)[r.val]'r.isLt).val)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r _
    have hlt := ((hhSteps ex)[r.val]'r.isLt).isLt
    simp [show ¬ M_steps d l N ≤ ((hhSteps ex)[r.val]'r.isLt).val by omega]
  rw [h]; rfl

theorem kAfter_step_revealed {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (hm : m < M_steps d l N)
    (hrev : ex.revealed ⟨m, hm⟩ ≠ none) :
    kAfter ex m = kAfter ex (m + 1) := by
  unfold kAfter
  congr 1
  congr 1
  funext r
  have hne : ((hhSteps ex)[r.val]'r.isLt).val ≠ m := by
    intro heq
    have hfeq : (hhSteps ex)[r.val]'r.isLt = ⟨m, hm⟩ := Fin.ext heq
    have hnone := (mem_hhSteps_iff ex _).mp (List.getElem_mem r.isLt)
    rw [hfeq] at hnone
    exact hrev hnone
  exact decide_eq_decide.mpr (by omega)

theorem kAfter_step_none {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (hm : m < M_steps d l N)
    (hnone : ex.revealed ⟨m, hm⟩ = none) :
    let hmem : (⟨m, hm⟩ : Fin (M_steps d l N)) ∈ hhSteps ex := (mem_hhSteps_iff ex _).mpr hnone
    let r₀ : Fin (K_hh ex) := ⟨(hhSteps ex).idxOf ⟨m, hm⟩, List.idxOf_lt_length_iff.mpr hmem⟩
    kAfter ex (m + 1) = K_hh ex - 1 - r₀.val ∧
    kAfter ex m = kAfter ex (m + 1) + 1 := by
  intro hmem r₀
  have hr₀_eq : (hhSteps ex)[r₀.val]'r₀.isLt = ⟨m, hm⟩ := List.getElem_idxOf _
  have hge_iff : ∀ r : Fin (K_hh ex), m ≤ ((hhSteps ex)[r.val]'r.isLt).val ↔ r₀.val ≤ r.val := by
    intro r
    constructor
    · intro h
      by_contra hlt; push Not at hlt
      have := hhSteps_get_lt ex (r₁ := r) (r₂ := r₀) hlt
      simp only [hr₀_eq] at this; omega
    · intro h
      rcases eq_or_lt_of_le h with heq | hgt
      · have hfeq : r₀ = r := Fin.ext heq
        subst hfeq; rw [hr₀_eq]
      · have := hhSteps_get_lt ex (r₁ := r₀) (r₂ := r) hgt
        simp only [hr₀_eq] at this; omega
  have hgt_iff : ∀ r : Fin (K_hh ex), m + 1 ≤ ((hhSteps ex)[r.val]'r.isLt).val ↔ r₀.val + 1 ≤ r.val := by
    intro r
    constructor
    · intro h
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hle) with heq | hlt
      · have hfeq : r = r₀ := Fin.ext heq
        subst hfeq; rw [hr₀_eq] at h; dsimp only at h; omega
      · have := hhSteps_get_lt ex (r₁ := r) (r₂ := r₀) hlt
        simp only [hr₀_eq] at this; omega
    · intro h
      have := hhSteps_get_lt ex (r₁ := r₀) (r₂ := r) (by omega)
      simp only [hr₀_eq] at this; omega
  have hdrop_len : ∀ (n c : ℕ), c ≤ n →
      ((List.finRange n).filter (fun r : Fin n => decide (c ≤ r.val))).length = n - c := by
    intro n c hcn
    have hsplit := (List.take_append_drop c (List.finRange n)).symm
    have hfilt : (List.finRange n).filter (fun r : Fin n => decide (c ≤ r.val)) =
        (List.finRange n).drop c := by
      conv_lhs => rw [hsplit, List.filter_append]
      have h1 : ((List.finRange n).take c).filter (fun r : Fin n => decide (c ≤ r.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        rw [List.mem_iff_getElem] at hr
        rcases hr with ⟨i, hi, rfl⟩
        simp only [List.length_take, List.length_finRange, Nat.min_eq_left hcn] at hi
        simp [show ¬ c ≤ i by omega]
      have h2 : ((List.finRange n).drop c).filter (fun r : Fin n => decide (c ≤ r.val)) =
          (List.finRange n).drop c := by
        rw [List.filter_eq_self]
        intro r hr
        rw [List.mem_iff_getElem] at hr
        rcases hr with ⟨i, hi, rfl⟩
        simp
      rw [h1, h2, List.nil_append]
    rw [hfilt, List.length_drop, List.length_finRange]
  have h1 : kAfter ex (m + 1) = K_hh ex - 1 - r₀.val := by
    unfold kAfter
    have hf : (List.finRange (K_hh ex)).filter
        (fun r => decide (m + 1 ≤ ((hhSteps ex)[r.val]'r.isLt).val)) =
        (List.finRange (K_hh ex)).filter (fun r => decide (r₀.val + 1 ≤ r.val)) := by
      congr 1; funext r; exact decide_eq_decide.mpr (hgt_iff r)
    rw [hf, hdrop_len (K_hh ex) (r₀.val + 1) r₀.isLt]
    omega
  have h2 : kAfter ex m = K_hh ex - r₀.val := by
    unfold kAfter
    have hf : (List.finRange (K_hh ex)).filter
        (fun r => decide (m ≤ ((hhSteps ex)[r.val]'r.isLt).val)) =
        (List.finRange (K_hh ex)).filter (fun r => decide (r₀.val ≤ r.val)) := by
      congr 1; funext r; exact decide_eq_decide.mpr (hge_iff r)
    rw [hf, hdrop_len (K_hh ex) r₀.val r₀.isLt.le]
  have hrlt := r₀.isLt
  exact ⟨h1, by omega⟩

/-- Helper: `physTrajBwd` evaluated at a hole `y` expressed directly via `kAfter`. -/
theorem physTrajBwd_eq_trajStep {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) (m : ℕ)
    (y : X d l) (hy : y ∈ expHoles ex m) :
    physTrajBwd ex hval p v m y =
      trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
        (kAfter ex m) (kAfter_le ex m)
        ⟨(cumForced ex m)⁻¹ y, (cumForced_mem_expHoles_iff ex m _).mp (by simpa using hy)⟩ := by
  unfold physTrajBwd
  rw [dif_pos hy]
  rfl

theorem physTrajBwd_of_not_hole {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) (m : ℕ)
    (y : X d l) (hy : y ∉ expHoles ex m) :
    physTrajBwd ex hval p v m y = 0 := by
  unfold physTrajBwd; exact dif_neg hy

/-- Boundary value at step `M`: `physTrajBwd ... M y.1 = v y` for every seam-0 hole `y : H0 ex`. -/
theorem physTrajBwd_full {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) (y : H0 ex) :
    physTrajBwd ex hval p v (M_steps d l N) y.1 = v y := by
  have hyM : y.1 ∈ expHoles ex (M_steps d l N) := by
    rw [mem_expHoles_iff, hval.2.1]
    exact (mem_expHoles_iff ex 0 y.1).mp y.2 |> fun h => by rwa [expBlocked_zero] at h
  rw [physTrajBwd_eq_trajStep ex hval p v (M_steps d l N) y.1 hyM]
  have hk0 : kAfter ex (M_steps d l N) = 0 := kAfter_full ex
  have htr : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
      (kAfter ex (M_steps d l N)) (kAfter_le ex (M_steps d l N))
      ⟨(cumForced ex (M_steps d l N))⁻¹ y.1,
        (cumForced_mem_expHoles_iff ex (M_steps d l N) _).mp (by simpa using hyM)⟩ =
      v (gFinal ex hval ⟨(cumForced ex (M_steps d l N))⁻¹ y.1,
        (cumForced_mem_expHoles_iff ex (M_steps d l N) _).mp (by simpa using hyM)⟩) := by
    generalize_proofs hp1 hp2
    revert hp1
    rw [hk0]
    intro _; rfl
  rw [htr]
  congr 1
  apply Subtype.ext
  change cumForced ex (M_steps d l N) ((cumForced ex (M_steps d l N))⁻¹ y.1) = y.1
  simp

/-- Boundary value at step `0`: `physTrajBwd ... 0 y.1 = (expKernel *ᵥ v) y`. -/
theorem physTrajBwd_zero {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) (y : H0 ex) :
    physTrajBwd ex hval p v 0 y.1 = (expKernel ex hval p *ᵥ v) y := by
  rw [physTrajBwd_eq_trajStep ex hval p v 0 y.1 y.2, expKernel_mulVec_eq_trajStep]
  have hk : kAfter ex 0 = K_hh ex := kAfter_zero ex
  have hy0 : (⟨(cumForced ex 0)⁻¹ y.1,
      (cumForced_mem_expHoles_iff ex 0 _).mp (by simpa using y.2)⟩ : H0 ex) = y := by
    apply Subtype.ext; simp [cumForced]
  rw [hy0]
  generalize_proofs hp1
  revert hp1
  rw [hk]
  intro _; rfl

/-- One-step transport on a revealed step (`ex.revealed m ≠ none`):
`forcedStep` maps `expHoles m` bijectively to `expHoles (m + 1)` and preserves `physTrajBwd`. -/
theorem physTrajBwd_step_revealed {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ)
    (m : ℕ) (hm : m < M_steps d l N) (hrev : ex.revealed ⟨m, hm⟩ ≠ none)
    (y : X d l) (hy : y ∈ expHoles ex m) :
    forcedStep ex ⟨m, hm⟩ y ∈ expHoles ex (m + 1) ∧
    physTrajBwd ex hval p v m y =
      physTrajBwd ex hval p v (m + 1) (forcedStep ex ⟨m, hm⟩ y) := by
  have hcum : cumForced ex (m + 1) = forcedStep ex ⟨m, hm⟩ * cumForced ex m := by
    simp only [cumForced, hm, ↓reduceDIte]
  have hinv : (cumForced ex (m + 1))⁻¹ (forcedStep ex ⟨m, hm⟩ y) = (cumForced ex m)⁻¹ y := by
    apply (cumForced ex (m + 1)).injective
    simp [hcum]
  have hy1 : forcedStep ex ⟨m, hm⟩ y ∈ expHoles ex (m + 1) := by
    have h0 := (cumForced_mem_expHoles_iff ex m ((cumForced ex m)⁻¹ y)).mp (by simpa using hy)
    have h1 := (cumForced_mem_expHoles_iff ex (m + 1) ((cumForced ex m)⁻¹ y)).mpr h0
    rw [hcum, Equiv.Perm.coe_mul, Function.comp_apply] at h1
    simpa using h1
  refine ⟨hy1, ?_⟩
  rw [physTrajBwd_eq_trajStep ex hval p v m y hy,
    physTrajBwd_eq_trajStep ex hval p v (m + 1) (forcedStep ex ⟨m, hm⟩ y) hy1]
  have hk := kAfter_step_revealed ex m hm hrev
  have hx_eq : (⟨(cumForced ex m)⁻¹ y,
        (cumForced_mem_expHoles_iff ex m _).mp (by simpa using hy)⟩ : H0 ex) =
      ⟨(cumForced ex (m + 1))⁻¹ (forcedStep ex ⟨m, hm⟩ y),
        (cumForced_mem_expHoles_iff ex (m + 1) _).mp (by simpa using hy1)⟩ :=
    Subtype.ext hinv.symm
  rw [hx_eq]
  generalize_proofs hp1 hp2 hp3
  revert hp1
  rw [hk]
  intro _; rfl

/-- On an unrevealed hole-hole step (`ex.revealed m = none`), `cumForced` and `expHoles` do not change,
and `physTrajBwd` updates by `swapStepOp` on `stepEdges m`! -/
theorem physTrajBwd_step_none {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ)
    (m : ℕ) (hm : m < M_steps d l N) (hnone : ex.revealed ⟨m, hm⟩ = none) :
    cumForced ex (m + 1) = cumForced ex m ∧
    expHoles ex (m + 1) = expHoles ex m ∧
    ∀ y : X d l,
      let u := (stepEdges d l N ⟨m, hm⟩).1
      let w := (stepEdges d l N ⟨m, hm⟩).2
      physTrajBwd ex hval p v m y =
        if y = u then (1 - p) * physTrajBwd ex hval p v (m + 1) u + p * physTrajBwd ex hval p v (m + 1) w
        else if y = w then (1 - p) * physTrajBwd ex hval p v (m + 1) w + p * physTrajBwd ex hval p v (m + 1) u
        else physTrajBwd ex hval p v (m + 1) y := by
  have hcum : cumForced ex (m + 1) = cumForced ex m := by
    simp only [cumForced, hm, ↓reduceDIte, forcedStep, hnone, one_mul]
  have hholes : expHoles ex (m + 1) = expHoles ex m := by
    unfold expHoles expBlocked; rw [hcum]
  refine ⟨hcum, hholes, fun y => ?_⟩
  intro u w
  have hboth := (hval.2.2 ⟨m, hm⟩).mp hnone
  have huH : u ∈ expHoles ex m := (mem_expHoles_iff ex m u).mpr hboth.1
  have hwH : w ∈ expHoles ex m := (mem_expHoles_iff ex m w).mpr hboth.2
  have huH1 : u ∈ expHoles ex (m + 1) := hholes ▸ huH
  have hwH1 : w ∈ expHoles ex (m + 1) := hholes ▸ hwH
  have hmem : (⟨m, hm⟩ : Fin (M_steps d l N)) ∈ hhSteps ex := (mem_hhSteps_iff ex _).mpr hnone
  let r₀ : Fin (K_hh ex) := ⟨(hhSteps ex).idxOf ⟨m, hm⟩, List.idxOf_lt_length_iff.mpr hmem⟩
  have hr₀_eq : (hhSteps ex)[r₀.val]'r₀.isLt = ⟨m, hm⟩ := List.getElem_idxOf _
  obtain ⟨hk1, hkm⟩ := kAfter_step_none ex m hm hnone
  have hr₀_lt : r₀.val < K_hh ex := r₀.isLt
  have hk1' : kAfter ex (m + 1) = K_hh ex - 1 - r₀.val := hk1
  have hk1_lt : kAfter ex (m + 1) < K_hh ex := by omega
  let s₀ : Fin (K_hh ex) := ⟨kAfter ex (m + 1), hk1_lt⟩
  have hs₀_rev : s₀.rev = r₀ := by
    apply Fin.ext
    simp only [Fin.val_rev, s₀, hk1']
    omega
  have hedge_eq : hhEdgeRev ex hval s₀ = hhEdge ex hval r₀ := by
    unfold hhEdgeRev; rw [hs₀_rev]
  have he1 : (hhEdge ex hval r₀).1.1 = (cumForced ex m)⁻¹ u := by simp only [hhEdge, hr₀_eq, u]
  have he2 : (hhEdge ex hval r₀).2.1 = (cumForced ex m)⁻¹ w := by simp only [hhEdge, hr₀_eq, w]
  by_cases hyH : y ∈ expHoles ex m
  · have hyH1 : y ∈ expHoles ex (m + 1) := hholes ▸ hyH
    rw [physTrajBwd_eq_trajStep ex hval p v m y hyH]
    let y0 : H0 ex := ⟨(cumForced ex m)⁻¹ y, (cumForced_mem_expHoles_iff ex m _).mp (by simpa using hyH)⟩
    have hstep_tr :
        trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
          (kAfter ex m) (kAfter_le ex m) y0 =
        swapStepOp (hhEdge ex hval r₀).1 (hhEdge ex hval r₀).2 p
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
            (kAfter ex (m + 1)) (kAfter_le ex (m + 1))) y0 := by
      have hk_le : kAfter ex (m + 1) + 1 ≤ K_hh ex := by omega
      have hcast : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
          (kAfter ex m) (kAfter_le ex m) y0 =
        trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
          (kAfter ex (m + 1) + 1) hk_le y0 := by
        generalize_proofs hp1
        revert hp1
        rw [hkm]
        intro _; rfl
      rw [hcast]
      simp only [trajStep, Equiv.Perm.coe_one, id_eq]
      change swapStepOp (hhEdgeRev ex hval s₀).1 (hhEdgeRev ex hval s₀).2 p _ y0 = _
      rw [hedge_eq]
    rw [hstep_tr]
    have hval1 : ∀ (z : X d l) (hz : z ∈ expHoles ex (m + 1)),
        trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun q => v (gFinal ex hval q))
          (kAfter ex (m + 1)) (kAfter_le ex (m + 1))
          ⟨(cumForced ex m)⁻¹ z, (cumForced_mem_expHoles_iff ex m _).mp (by simpa using (hholes ▸ hz))⟩ =
        physTrajBwd ex hval p v (m + 1) z := by
      intro z hz
      rw [physTrajBwd_eq_trajStep ex hval p v (m + 1) z hz]
      congr 1; apply Subtype.ext; dsimp only; rw [hcum]
    have he1_sub : (hhEdge ex hval r₀).1 =
        ⟨(cumForced ex m)⁻¹ u, (cumForced_mem_expHoles_iff ex m _).mp (by simpa using huH)⟩ :=
      Subtype.ext he1
    have he2_sub : (hhEdge ex hval r₀).2 =
        ⟨(cumForced ex m)⁻¹ w, (cumForced_mem_expHoles_iff ex m _).mp (by simpa using hwH)⟩ :=
      Subtype.ext he2
    have hval_e1 : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun q => v (gFinal ex hval q))
        (kAfter ex (m + 1)) (kAfter_le ex (m + 1)) (hhEdge ex hval r₀).1 =
        physTrajBwd ex hval p v (m + 1) u := by
      rw [he1_sub]; exact hval1 u huH1
    have hval_e2 : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun q => v (gFinal ex hval q))
        (kAfter ex (m + 1)) (kAfter_le ex (m + 1)) (hhEdge ex hval r₀).2 =
        physTrajBwd ex hval p v (m + 1) w := by
      rw [he2_sub]; exact hval1 w hwH1
    have hval_y0 : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun q => v (gFinal ex hval q))
        (kAfter ex (m + 1)) (kAfter_le ex (m + 1)) y0 =
        physTrajBwd ex hval p v (m + 1) y := hval1 y hyH1
    unfold swapStepOp
    by_cases hyu : y = u
    · have hy0e1 : y0 = (hhEdge ex hval r₀).1 := Subtype.ext (by simp [y0, he1, hyu])
      rw [if_pos hyu, if_pos hy0e1, hval_e1, hval_e2]
    · by_cases hyw : y = w
      · have hy0e1 : y0 ≠ (hhEdge ex hval r₀).1 := fun h =>
          hyu ((cumForced ex m).symm.injective (by
            have := congrArg Subtype.val h; simpa [y0, he1] using this))
        have hy0e2 : y0 = (hhEdge ex hval r₀).2 := Subtype.ext (by simp [y0, he2, hyw])
        rw [if_neg hyu, if_pos hyw, if_neg hy0e1, if_pos hy0e2, hval_e1, hval_e2]
      · have hy0e1 : y0 ≠ (hhEdge ex hval r₀).1 := fun h =>
          hyu ((cumForced ex m).symm.injective (by
            have := congrArg Subtype.val h; simpa [y0, he1] using this))
        have hy0e2 : y0 ≠ (hhEdge ex hval r₀).2 := fun h =>
          hyw ((cumForced ex m).symm.injective (by
            have := congrArg Subtype.val h; simpa [y0, he2] using this))
        rw [if_neg hyu, if_neg hyw, if_neg hy0e1, if_neg hy0e2, hval_y0]
  · have hyH1 : y ∉ expHoles ex (m + 1) := by rwa [hholes]
    have hyu : y ≠ u := fun h => hyH (h ▸ huH)
    have hyw : y ≠ w := fun h => hyH (h ▸ hwH)
    rw [if_neg hyu, if_neg hyw, physTrajBwd_of_not_hole _ _ _ _ _ _ hyH,
      physTrajBwd_of_not_hole _ _ _ _ _ _ hyH1]

/-- Range preservation for `trajStep`: if `0 ≤ p ≤ 1` and `lo ≤ w ≤ hi`, then `lo ≤ trajStep ... ≤ hi`. -/
theorem trajStep_bounds {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}
    (edges : Fin K → α × α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : α → ℝ) (lo hi : ℝ) (hw : ∀ x, lo ≤ w x ∧ w x ≤ hi) :
    ∀ (m : ℕ) (hm : m ≤ K) (x : α),
      lo ≤ trajStep edges (fun _ => p) (fun _ => 1) w m hm x ∧
      trajStep edges (fun _ => p) (fun _ => 1) w m hm x ≤ hi := by
  intro m
  induction m with
  | zero => intro _ x; exact hw x
  | succ k ih =>
    intro hk x
    simp only [trajStep, Equiv.Perm.coe_one, id_eq]
    have hprev := ih (Nat.le_of_succ_le hk)
    unfold swapStepOp
    split_ifs
    · constructor <;> nlinarith [(hprev (edges ⟨k, hk⟩).1).1, (hprev (edges ⟨k, hk⟩).1).2,
        (hprev (edges ⟨k, hk⟩).2).1, (hprev (edges ⟨k, hk⟩).2).2]
    · constructor <;> nlinarith [(hprev (edges ⟨k, hk⟩).1).1, (hprev (edges ⟨k, hk⟩).1).2,
        (hprev (edges ⟨k, hk⟩).2).1, (hprev (edges ⟨k, hk⟩).2).2]
    · exact hprev x

/-- Mass conservation for `trajStep`: `∑ x, trajStep ... m x = ∑ x, w x`. -/
theorem trajStep_sum_eq {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}
    (edges : Fin K → α × α) (hedges : ∀ r, (edges r).1 ≠ (edges r).2) (p : ℝ) (w : α → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ K),
      ∑ x : α, trajStep edges (fun _ => p) (fun _ => 1) w m hm x = ∑ x : α, w x := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [trajStep, Equiv.Perm.coe_one, id_eq]
    rw [← ih (Nat.le_of_succ_le hk)]
    set f := trajStep edges (fun _ => p) (fun _ => 1) w k (Nat.le_of_succ_le hk)
    set u := (edges ⟨k, hk⟩).1
    set v := (edges ⟨k, hk⟩).2
    have huv : u ≠ v := hedges ⟨k, hk⟩
    have hsum : ∀ g : α → ℝ, ∑ x : α, g x =
        g u + g v + ∑ x ∈ (univ.erase u).erase v, g x := by
      intro g
      rw [← Finset.add_sum_erase univ g (mem_univ u),
        ← Finset.add_sum_erase (univ.erase u) g (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)]
      ring
    rw [hsum (swapStepOp u v p f), hsum f]
    have hrest : ∑ x ∈ (univ.erase u).erase v, swapStepOp u v p f x =
        ∑ x ∈ (univ.erase u).erase v, f x := by
      apply Finset.sum_congr rfl; intro x hx
      have hxv : x ≠ v := (mem_erase.mp hx).1
      have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
      simp [swapStepOp, hxu, hxv]
    rw [hrest]
    simp only [swapStepOp, ↓reduceIte, huv.symm]
    ring

theorem physTrajBwd_bounds {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : H0 ex → ℝ) (hi : ℝ) (hhi : 0 ≤ hi) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ hi)
    (m : ℕ) (y : X d l) :
    0 ≤ physTrajBwd ex hval p v m y ∧ physTrajBwd ex hval p v m y ≤ hi := by
  by_cases hy : y ∈ expHoles ex m
  · rw [physTrajBwd_eq_trajStep ex hval p v m y hy]
    exact trajStep_bounds (hhEdgeRev ex hval) p hp0 hp1 (fun z => v (gFinal ex hval z)) 0 hi
      (fun z => hv (gFinal ex hval z)) (kAfter ex m) (kAfter_le ex m) _
  · rw [physTrajBwd_of_not_hole ex hval p v m y hy]
    exact ⟨le_rfl, hhi⟩

theorem physTrajBwd_sum_eq {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) (m : ℕ) :
    ∑ y : X d l, physTrajBwd ex hval p v m y = ∑ z : H0 ex, v z := by
  have hfilt : ∑ y : X d l, physTrajBwd ex hval p v m y =
      ∑ y ∈ expHoles ex m, physTrajBwd ex hval p v m y := by
    rw [← Finset.sum_subset (subset_univ (expHoles ex m))]
    intro y _ hy; exact physTrajBwd_of_not_hole ex hval p v m y hy
  rw [hfilt]
  have hbij : ∑ y ∈ expHoles ex m, physTrajBwd ex hval p v m y =
      ∑ z : H0 ex, trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
        (fun q => v (gFinal ex hval q)) (kAfter ex m) (kAfter_le ex m) z := by
    refine Finset.sum_bij (fun y hy => ⟨(cumForced ex m)⁻¹ y,
        (cumForced_mem_expHoles_iff ex m _).mp (by simpa using hy)⟩)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro y₁ _ y₂ _ heq
      exact (cumForced ex m).symm.injective (congrArg Subtype.val heq)
    · intro z _
      refine ⟨cumForced ex m z.1, (cumForced_mem_expHoles_iff ex m z.1).mpr z.2, ?_⟩
      apply Subtype.ext; simp
    · intro y hy
      exact physTrajBwd_eq_trajStep ex hval p v m y hy
  rw [hbij, trajStep_sum_eq (hhEdgeRev ex hval) (hhEdgeRev_ne ex hval) p _ (kAfter ex m) (kAfter_le ex m)]
  exact Fintype.sum_equiv (gFinal ex hval) _ _ (fun _ => rfl)

end PhysTrajBwdEvolution

section QuietSlicesAndDirichlet

/-- Step index inside chronological slice `t : Fin N` at sub-index `j : Fin (K_edge d l)`. -/
def sliceStep {d l N : ℕ} (t : Fin N) (j : Fin (K_edge d l)) : Fin (M_steps d l N) :=
  ⟨t.val * K_edge d l + j.val, by
    have hj : j.val < K_edge d l := j.isLt
    have h1 : (t.val + 1) * K_edge d l ≤ N * K_edge d l := Nat.mul_le_mul_right _ t.isLt
    have h2 : (t.val + 1) * K_edge d l = t.val * K_edge d l + K_edge d l := by ring
    have h3 : t.val * K_edge d l + j.val < (t.val + 1) * K_edge d l := by
      rw [h2]; exact Nat.add_lt_add_left hj _
    exact Nat.lt_of_lt_of_le h3 h1⟩

theorem sliceStep_revProd {d l N : ℕ} (t : Fin N) (j : Fin (K_edge d l)) :
    (revProdEquiv N (K_edge d l)).symm (sliceStep t j) = (t.rev, j.rev) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only [revProdEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Fin.revPerm_apply, Fin.rev_rev, finProdFinEquiv, Equiv.coe_fn_mk, sliceStep]
  ring

theorem stepEdges_sliceStep {d l N : ℕ} (t : Fin N) (j : Fin (K_edge d l)) :
    stepEdges d l N (sliceStep t j) = edgePair d l (edgeEnum d l j.rev) := by
  simp only [stepEdges, sliceStep_revProd]

/-- Bijection between edges `E d l` and sub-steps `Fin (K_edge d l)` in any chronological slice `t`. -/
noncomputable def sliceEdgeEquiv (d l : ℕ) : Fin (K_edge d l) ≃ E d l :=
  Fin.revPerm.trans (edgeEnum d l)

theorem stepEdges_sliceStep_eq_sliceEdgeEquiv {d l N : ℕ} (t : Fin N) (j : Fin (K_edge d l)) :
    stepEdges d l N (sliceStep t j) = edgePair d l (sliceEdgeEquiv d l j) :=
  stepEdges_sliceStep t j

/-- Number of edges in `E d l` incident to a fixed vertex `y : X d l` is at most `2 * d`. -/
theorem card_edges_incident_le (d l : ℕ) (y : X d l) :
    (univ.filter (fun e : E d l => (edgePair d l e).1 = y ∨ (edgePair d l e).2 = y)).card ≤ 2 * d := by
  let S1 : Finset (E d l) := univ.image (fun i : Fin d => (y, i))
  let S2 : Finset (E d l) := univ.image (fun i : Fin d => (fun k => y k - (if k = i then (1 : ZMod (l + 3)) else 0), i))
  have hsub : univ.filter (fun e : E d l => (edgePair d l e).1 = y ∨ (edgePair d l e).2 = y) ⊆ S1 ∪ S2 := by
    rintro ⟨u, i⟩ he
    have hor := (mem_filter.mp he).2
    rcases hor with h1 | h2
    · apply mem_union_left
      simp only [edgePair] at h1
      subst h1
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    · apply mem_union_right
      simp only [edgePair] at h2
      refine mem_image.mpr ⟨i, mem_univ i, ?_⟩
      ext k
      · have hk := congrFun h2 k
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte] at hk ⊢; linear_combination -hk
        · simp only [hki, ↓reduceIte, sub_zero] at hk ⊢; rw [add_zero] at hk; exact hk.symm
      · rfl
  calc (univ.filter (fun e : E d l => (edgePair d l e).1 = y ∨ (edgePair d l e).2 = y)).card
      ≤ (S1 ∪ S2).card := card_le_card hsub
    _ ≤ S1.card + S2.card := card_union_le S1 S2
    _ ≤ d + d := add_le_add
        (le_trans card_image_le (by simp))
        (le_trans card_image_le (by simp))
    _ = 2 * d := by ring

/-- Number of sub-steps `j : Fin (K_edge d l)` in slice `t` touching `y` is at most `2 * d`. -/
theorem card_sliceSteps_incident_le (d l N : ℕ) (t : Fin N) (y : X d l) :
    (univ.filter (fun j : Fin (K_edge d l) =>
      (stepEdges d l N (sliceStep t j)).1 = y ∨ (stepEdges d l N (sliceStep t j)).2 = y)).card ≤ 2 * d := by
  have hcard : (univ.filter (fun j : Fin (K_edge d l) =>
        (stepEdges d l N (sliceStep t j)).1 = y ∨ (stepEdges d l N (sliceStep t j)).2 = y)).card =
      (univ.filter (fun e : E d l => (edgePair d l e).1 = y ∨ (edgePair d l e).2 = y)).card := by
    refine Finset.card_bij (fun j _ => sliceEdgeEquiv d l j) ?_ ?_ ?_
    · intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, ?_⟩
      simpa [stepEdges_sliceStep_eq_sliceEdgeEquiv] using hj.2
    · intro j₁ _ j₂ _ heq; exact (sliceEdgeEquiv d l).injective heq
    · intro e he
      refine ⟨(sliceEdgeEquiv d l).symm e, ?_, Equiv.apply_symm_apply _ _⟩
      rw [mem_filter] at he ⊢
      refine ⟨mem_univ _, ?_⟩
      simpa [stepEdges_sliceStep_eq_sliceEdgeEquiv] using he.2
  rw [hcard]
  exact card_edges_incident_le d l y

/-- A chronological slice `t : Fin N` is forced-quiet for `ex` if no revealed switch in slice `t` fires. -/
def isQuietSlice {d l N : ℕ} (ex : Exposure d l N) (t : Fin N) : Prop :=
  ∀ j : Fin (K_edge d l), ex.revealed (sliceStep t j) ≠ some true

instance {d l N : ℕ} (ex : Exposure d l N) : DecidablePred (isQuietSlice ex) := fun _ =>
  Fintype.decidableForallFintype

/-- Finset of all forced-quiet chronological slices of `ex`. -/
def quietSlices {d l N : ℕ} (ex : Exposure d l N) : Finset (Fin N) :=
  univ.filter (isQuietSlice ex)

/-- Number of revealed active (`some true`) forced switches in `ex`. -/
def numActiveForced {d l N : ℕ} (ex : Exposure d l N) : ℕ :=
  (univ.filter (fun m : Fin (M_steps d l N) => ex.revealed m = some true)).card

/-- At least `N - numActiveForced ex` slices are forced-quiet! -/
theorem card_quietSlices_ge {d l N : ℕ} (ex : Exposure d l N) :
    N - numActiveForced ex ≤ (quietSlices ex).card := by
  let Sbad := univ.filter (fun t : Fin N => ¬ isQuietSlice ex t)
  have hbad : Sbad.card ≤ numActiveForced ex := by
    by_cases hne : Sbad.Nonempty
    · have hex : ∀ t ∈ Sbad, ∃ j : Fin (K_edge d l), ex.revealed (sliceStep t j) = some true := by
        intro t ht
        have hnot := (mem_filter.mp ht).2
        unfold isQuietSlice at hnot
        push Not at hnot
        exact hnot
      choose f hf using hex
      rcases hne with ⟨t₀, ht₀⟩
      let m₀ : Fin (M_steps d l N) := sliceStep t₀ (f t₀ ht₀)
      refine Finset.card_le_card_of_injOn
        (fun t => if ht : t ∈ Sbad then sliceStep t (f t ht) else m₀) ?_ ?_
      · intro t ht
        have ht' : t ∈ Sbad := Finset.mem_coe.mp ht
        dsimp only
        rw [dif_pos ht']
        exact Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hf t ht'⟩)
      · intro t₁ h1 t₂ h2 heq
        have h1' : t₁ ∈ Sbad := Finset.mem_coe.mp h1
        have h2' : t₂ ∈ Sbad := Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dif_pos h1', dif_pos h2'] at heq
        have hval := congrArg Fin.val heq
        dsimp only [sliceStep] at hval
        have hKpos : 0 < K_edge d l := Nat.lt_of_le_of_lt (Nat.zero_le _) (f t₁ h1').isLt
        have hdiv1 : (t₁.val * K_edge d l + (f t₁ h1').val) / K_edge d l = t₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (f t₁ h1').isLt, add_zero]
        have hdiv2 : (t₂.val * K_edge d l + (f t₂ h2').val) / K_edge d l = t₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (f t₂ h2').isLt, add_zero]
        apply Fin.ext
        rw [← hdiv1, hval, hdiv2]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hcomp : (quietSlices ex).card + Sbad.card = N := by
    unfold quietSlices Sbad
    rw [Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  omega

/-- Inside a quiet slice `t`, `cumForced` and `expHoles` are constant for all `0 ≤ r ≤ K_edge d l`! -/
theorem quietSlice_const_holes {d l N : ℕ} (ex : Exposure d l N) (t : Fin N)
    (hqt : isQuietSlice ex t) (r : ℕ) (hr : r ≤ K_edge d l) :
    cumForced ex (t.val * K_edge d l + r) = cumForced ex (t.val * K_edge d l) ∧
    expHoles ex (t.val * K_edge d l + r) = expHoles ex (t.val * K_edge d l) := by
  have hcum : cumForced ex (t.val * K_edge d l + r) = cumForced ex (t.val * K_edge d l) := by
    induction r with
    | zero => simp
    | succ r' ih =>
      have hr' : r' < K_edge d l := hr
      have hm : t.val * K_edge d l + r' < M_steps d l N := (sliceStep t ⟨r', hr'⟩).isLt
      rw [← add_assoc]
      simp only [cumForced, hm, ↓reduceDIte]
      have hnf := hqt ⟨r', hr'⟩
      have hf1 : forcedStep ex ⟨t.val * K_edge d l + r', hm⟩ = 1 := by
        unfold forcedStep
        cases h : ex.revealed ⟨t.val * K_edge d l + r', hm⟩ with
        | none => rfl
        | some b =>
          cases b
          · rfl
          · exact absurd h hnf
      rw [hf1, one_mul]
      exact ih (Nat.le_of_succ_le hr)
  refine ⟨hcum, ?_⟩
  unfold expHoles expBlocked; rw [hcum]

/-- Inside a quiet slice `t`, for any `0 ≤ v ≤ 1`, `physTrajBwd` moves by at most `2 * d * p` per vertex! -/
theorem quietSlice_physTrajBwd_diff_le {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : H0 ex → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1)
    (t : Fin N) (hqt : isQuietSlice ex t) (r : ℕ) (hr : r ≤ K_edge d l) (y : X d l) :
    |physTrajBwd ex hval p v (t.val * K_edge d l + r) y -
      physTrajBwd ex hval p v (t.val * K_edge d l) y| ≤ 2 * (d : ℝ) * p := by
  let K := K_edge d l
  let ind : Fin K → ℝ := fun j =>
    if (stepEdges d l N (sliceStep t j)).1 = y ∨ (stepEdges d l N (sliceStep t j)).2 = y then p else 0
  have hstep_le : ∀ j : Fin K,
      |physTrajBwd ex hval p v (t.val * K + j.val) y -
        physTrajBwd ex hval p v (t.val * K + j.val + 1) y| ≤ ind j := by
    intro j
    dsimp only [ind]
    have hm : t.val * K + j.val < M_steps d l N := (sliceStep t j).isLt
    cases hrev : ex.revealed (sliceStep t j) with
    | none =>
      have hst := (physTrajBwd_step_none ex hval p v (t.val * K + j.val) hm hrev).2.2 y
      set u := (stepEdges d l N (sliceStep t j)).1
      set w := (stepEdges d l N (sliceStep t j)).2
      change physTrajBwd ex hval p v (t.val * K + j.val) y =
        if y = u then (1 - p) * physTrajBwd ex hval p v (t.val * K + j.val + 1) u +
            p * physTrajBwd ex hval p v (t.val * K + j.val + 1) w
        else if y = w then (1 - p) * physTrajBwd ex hval p v (t.val * K + j.val + 1) w +
            p * physTrajBwd ex hval p v (t.val * K + j.val + 1) u
        else physTrajBwd ex hval p v (t.val * K + j.val + 1) y at hst
      have hbu := physTrajBwd_bounds ex hval hp0 hp1 v 1 zero_le_one hv (t.val * K + j.val + 1) u
      have hbw := physTrajBwd_bounds ex hval hp0 hp1 v 1 zero_le_one hv (t.val * K + j.val + 1) w
      rw [hst]
      by_cases hy1 : y = u
      · rw [if_pos hy1, if_pos (Or.inl hy1.symm), hy1]
        have hdiff : (1 - p) * physTrajBwd ex hval p v (t.val * K + j.val + 1) u +
            p * physTrajBwd ex hval p v (t.val * K + j.val + 1) w -
            physTrajBwd ex hval p v (t.val * K + j.val + 1) u =
            p * (physTrajBwd ex hval p v (t.val * K + j.val + 1) w -
                 physTrajBwd ex hval p v (t.val * K + j.val + 1) u) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg hp0]
        exact mul_le_of_le_one_right hp0 (abs_le.mpr ⟨by linarith, by linarith⟩)
      · by_cases hy2 : y = w
        · rw [if_neg hy1, if_pos hy2, if_pos (Or.inr hy2.symm), hy2]
          have hdiff : (1 - p) * physTrajBwd ex hval p v (t.val * K + j.val + 1) w +
              p * physTrajBwd ex hval p v (t.val * K + j.val + 1) u -
              physTrajBwd ex hval p v (t.val * K + j.val + 1) w =
              p * (physTrajBwd ex hval p v (t.val * K + j.val + 1) u -
                   physTrajBwd ex hval p v (t.val * K + j.val + 1) w) := by ring
          rw [hdiff, abs_mul, abs_of_nonneg hp0]
          exact mul_le_of_le_one_right hp0 (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [if_neg hy1, if_neg hy2, sub_self, abs_zero]
          split_ifs <;> linarith
    | some b =>
      cases b with
      | true => exact absurd hrev (hqt j)
      | false =>
        have hrev' : ex.revealed ⟨t.val * K + j.val, hm⟩ = some false := hrev
        have hne : ex.revealed ⟨t.val * K + j.val, hm⟩ ≠ none := by rw [hrev']; simp
        have hf1 : forcedStep ex ⟨t.val * K + j.val, hm⟩ = 1 := by simp [forcedStep, hrev']
        have heq : physTrajBwd ex hval p v (t.val * K + j.val) y =
            physTrajBwd ex hval p v (t.val * K + j.val + 1) y := by
          by_cases hyH : y ∈ expHoles ex (t.val * K + j.val)
          · have hst := (physTrajBwd_step_revealed ex hval p v (t.val * K + j.val) hm hne y hyH).2
            rwa [hf1, Equiv.Perm.coe_one, id_eq] at hst
          · have hh1 : expHoles ex (t.val * K + j.val + 1) = expHoles ex (t.val * K + j.val) := by
              have hc1 := (quietSlice_const_holes ex t hqt j.val j.isLt.le).2
              have hc2 := (quietSlice_const_holes ex t hqt (j.val + 1) j.isLt).2
              rw [← add_assoc] at hc2; rw [hc2, hc1]
            rw [physTrajBwd_of_not_hole _ _ _ _ _ _ hyH,
              physTrajBwd_of_not_hole _ _ _ _ _ _ (by rwa [hh1])]
        rw [heq, sub_self, abs_zero]
        split_ifs <;> linarith
  have htele : ∀ s ≤ K,
      |physTrajBwd ex hval p v (t.val * K + s) y - physTrajBwd ex hval p v (t.val * K) y| ≤
        ∑ j ∈ univ.filter (fun j : Fin K => j.val < s), ind j := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s' ih =>
      intro hs'
      have htri : |physTrajBwd ex hval p v (t.val * K + (s' + 1)) y - physTrajBwd ex hval p v (t.val * K) y| ≤
          |physTrajBwd ex hval p v (t.val * K + s') y - physTrajBwd ex hval p v (t.val * K) y| +
          |physTrajBwd ex hval p v (t.val * K + s') y - physTrajBwd ex hval p v (t.val * K + s' + 1) y| := by
        rw [← add_assoc]
        calc |physTrajBwd ex hval p v (t.val * K + s' + 1) y - physTrajBwd ex hval p v (t.val * K) y|
            = |(physTrajBwd ex hval p v (t.val * K + s') y - physTrajBwd ex hval p v (t.val * K) y) -
                (physTrajBwd ex hval p v (t.val * K + s') y - physTrajBwd ex hval p v (t.val * K + s' + 1) y)| := by
              congr 1; ring
          _ ≤ _ := abs_sub _ _
      let j₀ : Fin K := ⟨s', hs'⟩
      have hfilt_eq : univ.filter (fun j : Fin K => j.val < s' + 1) =
          insert j₀ (univ.filter (fun j : Fin K => j.val < s')) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j₀]; omega
      have hnotmem : j₀ ∉ univ.filter (fun j : Fin K => j.val < s') := by simp [j₀]
      have hs0 : |physTrajBwd ex hval p v (t.val * K + s') y -
          physTrajBwd ex hval p v (t.val * K + s' + 1) y| ≤ ind j₀ := hstep_le j₀
      rw [hfilt_eq, Finset.sum_insert hnotmem, add_comm (ind j₀)]
      exact le_trans htri (add_le_add (ih (Nat.le_of_succ_le hs')) hs0)
  calc |physTrajBwd ex hval p v (t.val * K + r) y - physTrajBwd ex hval p v (t.val * K) y|
      ≤ ∑ j ∈ univ.filter (fun j : Fin K => j.val < r), ind j :=
        htele r hr
    _ ≤ ∑ j : Fin K, ind j :=
        Finset.sum_le_univ_sum_of_nonneg fun j => by dsimp only [ind]; split_ifs <;> linarith
    _ = ∑ j ∈ univ.filter (fun j : Fin K =>
          (stepEdges d l N (sliceStep t j)).1 = y ∨ (stepEdges d l N (sliceStep t j)).2 = y), p := by
        rw [Finset.sum_filter]
    _ = ((univ.filter (fun j : Fin K =>
          (stepEdges d l N (sliceStep t j)).1 = y ∨ (stepEdges d l N (sliceStep t j)).2 = y)).card : ℝ) * p := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ)) * p := by
        apply mul_le_mul_of_nonneg_right _ hp0
        exact_mod_cast card_sliceSteps_incident_le d l N t y
    _ = 2 * (d : ℝ) * p := by ring

/-- Static hole Dirichlet energy of a function `w : X d l → ℝ` at step `m` (`0 ≤ m ≤ M_steps`). -/
noncomputable def holeDirichlet {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (w : X d l → ℝ) : ℝ :=
  ∑ e : E d l,
    if (edgePair d l e).1 ∈ expHoles ex m ∧ (edgePair d l e).2 ∈ expHoles ex m
    then (w (edgePair d l e).1 - w (edgePair d l e).2) ^ 2 else 0

theorem holeDirichlet_nonneg {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (w : X d l → ℝ) :
    0 ≤ holeDirichlet ex m w :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]

/-- Relating static `holeDirichlet` at `t * K` on all quiet slices to the stepwise dissipation sum
from `discrete_Q6` / `discrete_Q19` (for any truncation `h ≥ 0` or untruncated `h = 1`)! -/
theorem sum_quietSlices_holeDirichlet_le {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : H0 ex → ℝ) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1) :
    ∑ t ∈ quietSlices ex,
      p * holeDirichlet ex (t.val * K_edge d l) (fun y => min (physTrajBwd ex hval p v (t.val * K_edge d l) y) h) ≤
      2 * (∑ r : Fin (K_hh ex), p *
        (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
         min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2) +
      32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by
  let K := K_edge d l
  have hmin_lip : ∀ a b : ℝ, |min a h - min b h| ≤ |a - b| := fun a b => by
    rw [abs_le]; constructor
    · rcases le_total a h with ha | ha <;> rcases le_total b h with hb | hb <;>
        simp [min_eq_left, min_eq_right, ha, hb] <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rcases le_total a h with ha | ha <;> rcases le_total b h with hb | hb <;>
        simp [min_eq_left, min_eq_right, ha, hb] <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  have hslice_bound : ∀ t ∈ quietSlices ex,
      p * holeDirichlet ex (t.val * K) (fun y => min (physTrajBwd ex hval p v (t.val * K) y) h) ≤
      2 * (∑ j : Fin K,
        if hm : ex.revealed (sliceStep t j) = none then
          let u := (stepEdges d l N (sliceStep t j)).1
          let w := (stepEdges d l N (sliceStep t j)).2
          p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) u) h -
               min (physTrajBwd ex hval p v (t.val * K + j.val + 1) w) h) ^ 2
        else 0) +
      32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by
    intro t ht
    have hqt : isQuietSlice ex t := (mem_filter.mp ht).2
    unfold holeDirichlet
    rw [← Equiv.sum_comp (sliceEdgeEquiv d l), Finset.mul_sum]
    have hpt : ∀ j : Fin K,
        p * (if (edgePair d l (sliceEdgeEquiv d l j)).1 ∈ expHoles ex (t.val * K) ∧
                (edgePair d l (sliceEdgeEquiv d l j)).2 ∈ expHoles ex (t.val * K)
             then (min (physTrajBwd ex hval p v (t.val * K) (edgePair d l (sliceEdgeEquiv d l j)).1) h -
                   min (physTrajBwd ex hval p v (t.val * K) (edgePair d l (sliceEdgeEquiv d l j)).2) h) ^ 2
             else 0) ≤
        2 * (if hm : ex.revealed (sliceStep t j) = none then
          let u := (stepEdges d l N (sliceStep t j)).1
          let w := (stepEdges d l N (sliceStep t j)).2
          p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) u) h -
               min (physTrajBwd ex hval p v (t.val * K + j.val + 1) w) h) ^ 2
        else 0) + 32 * (d : ℝ) ^ 2 * p ^ 3 := by
      intro j
      have hholes_j : expHoles ex (t.val * K + j.val) = expHoles ex (t.val * K) :=
        (quietSlice_const_holes ex t hqt j.val j.isLt.le).2
      have hedge : edgePair d l (sliceEdgeEquiv d l j) = stepEdges d l N (sliceStep t j) :=
        (stepEdges_sliceStep_eq_sliceEdgeEquiv t j).symm
      rw [hedge]
      set u := (stepEdges d l N (sliceStep t j)).1
      set w := (stepEdges d l N (sliceStep t j)).2
      by_cases hboth : u ∈ expHoles ex (t.val * K) ∧ w ∈ expHoles ex (t.val * K)
      · have hnone : ex.revealed (sliceStep t j) = none := by
          rw [hval.2.2 (sliceStep t j)]
          have hu : u ∉ expBlocked ex (t.val * K + j.val) := by
            rw [← mem_expHoles_iff, hholes_j]; exact hboth.1
          have hw : w ∉ expBlocked ex (t.val * K + j.val) := by
            rw [← mem_expHoles_iff, hholes_j]; exact hboth.2
          exact ⟨hu, hw⟩
        rw [if_pos hboth, dif_pos hnone]
        have hd1 := quietSlice_physTrajBwd_diff_le ex hval hp0 hp1 v hv t hqt (j.val + 1) j.isLt u
        have hd2 := quietSlice_physTrajBwd_diff_le ex hval hp0 hp1 v hv t hqt (j.val + 1) j.isLt w
        rw [← add_assoc] at hd1 hd2
        have hdu := le_trans (hmin_lip _ _) hd1
        have hdw := le_trans (hmin_lip _ _) hd2
        set a0 := min (physTrajBwd ex hval p v (t.val * K) u) h
        set b0 := min (physTrajBwd ex hval p v (t.val * K) w) h
        set a1 := min (physTrajBwd ex hval p v (t.val * K + j.val + 1) u) h
        set b1 := min (physTrajBwd ex hval p v (t.val * K + j.val + 1) w) h
        have hδ : |(a0 - b0) - (a1 - b1)| ≤ 4 * (d : ℝ) * p := by
          calc |(a0 - b0) - (a1 - b1)| = |(a0 - a1) - (b0 - b1)| := by congr 1; ring
            _ ≤ |a0 - a1| + |b0 - b1| := abs_sub _ _
            _ = |a1 - a0| + |b1 - b0| := by rw [abs_sub_comm a0 a1, abs_sub_comm b0 b1]
            _ ≤ 2 * (d : ℝ) * p + 2 * (d : ℝ) * p := add_le_add hdu hdw
            _ = 4 * (d : ℝ) * p := by ring
        have hsq_le : (a0 - b0) ^ 2 ≤ 2 * (a1 - b1) ^ 2 + 2 * (4 * (d : ℝ) * p) ^ 2 := by
          have h1 : (a0 - b0) ^ 2 ≤ 2 * (a1 - b1) ^ 2 + 2 * ((a0 - b0) - (a1 - b1)) ^ 2 := by
            nlinarith [sq_nonneg ((a1 - b1) - ((a0 - b0) - (a1 - b1)))]
          have h2 : ((a0 - b0) - (a1 - b1)) ^ 2 ≤ (4 * (d : ℝ) * p) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
          linarith
        calc p * (a0 - b0) ^ 2
            ≤ p * (2 * (a1 - b1) ^ 2 + 2 * (4 * (d : ℝ) * p) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le hp0
          _ = 2 * (p * (a1 - b1) ^ 2) + 32 * (d : ℝ) ^ 2 * p ^ 3 := by ring
      · rw [if_neg hboth, mul_zero]
        have hnn1 : 0 ≤ 2 * (if hm : ex.revealed (sliceStep t j) = none then
            p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) u) h -
                 min (physTrajBwd ex hval p v (t.val * K + j.val + 1) w) h) ^ 2 else 0) := by
          split_ifs
          · exact mul_nonneg zero_le_two (mul_nonneg hp0 (sq_nonneg _))
          · simp
        have hnn2 : 0 ≤ 32 * (d : ℝ) ^ 2 * p ^ 3 := by positivity
        linarith
    refine le_trans (b := ∑ j : Fin K,
      (2 * (if hm : ex.revealed (sliceStep t j) = none then
          let u := (stepEdges d l N (sliceStep t j)).1
          let w := (stepEdges d l N (sliceStep t j)).2
          p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) u) h -
               min (physTrajBwd ex hval p v (t.val * K + j.val + 1) w) h) ^ 2
        else 0) + 32 * (d : ℝ) ^ 2 * p ^ 3))
      (Finset.sum_le_sum fun j _ => hpt j) (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hK : (K : ℝ) = (d : ℝ) * (V d l : ℝ) := by simp [K, K_edge]
    rw [hK]; ring
  calc ∑ t ∈ quietSlices ex,
        p * holeDirichlet ex (t.val * K) (fun y => min (physTrajBwd ex hval p v (t.val * K) y) h)
      ≤ ∑ t ∈ quietSlices ex,
          (2 * (∑ j : Fin K, if hm : ex.revealed (sliceStep t j) = none then
            let u := (stepEdges d l N (sliceStep t j)).1
            let w := (stepEdges d l N (sliceStep t j)).2
            p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) u) h -
                 min (physTrajBwd ex hval p v (t.val * K + j.val + 1) w) h) ^ 2 else 0) +
          32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) :=
        Finset.sum_le_sum hslice_bound
    _ = 2 * (∑ t ∈ quietSlices ex, ∑ j : Fin K,
          if hm : ex.revealed (sliceStep t j) = none then
            let u := (stepEdges d l N (sliceStep t j)).1
            let w := (stepEdges d l N (sliceStep t j)).2
            p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) u) h -
                 min (physTrajBwd ex hval p v (t.val * K + j.val + 1) w) h) ^ 2 else 0) +
        ((quietSlices ex).card : ℝ) * (32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (∑ r : Fin (K_hh ex), p *
          (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
              r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
           min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
              r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2) +
        32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ zero_le_two
          have hle_univ : (∑ t ∈ quietSlices ex, ∑ j : Fin K,
                if hm : ex.revealed (sliceStep t j) = none then
                  p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).1) h -
                       min (physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).2) h) ^ 2
                else 0) ≤
              ∑ t : Fin N, ∑ j : Fin K,
                if hm : ex.revealed (sliceStep t j) = none then
                  p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).1) h -
                       min (physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).2) h) ^ 2
                else 0 := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro t; apply Finset.sum_nonneg; intro j _
            split_ifs <;> [exact mul_nonneg hp0 (sq_nonneg _); exact le_rfl]
          refine le_trans hle_univ (le_of_eq ?_)
          rw [← Fintype.sum_prod_type' (fun (t : Fin N) (j : Fin K) =>
            if hm : ex.revealed (sliceStep t j) = none then
              p * (min (physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).1) h -
                   min (physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).2) h) ^ 2
            else 0)]
          have hfilt : (∑ tj : Fin N × Fin K,
                if hm : ex.revealed (sliceStep tj.1 tj.2) = none then
                  p * (min (physTrajBwd ex hval p v (tj.1.val * K + tj.2.val + 1) (stepEdges d l N (sliceStep tj.1 tj.2)).1) h -
                       min (physTrajBwd ex hval p v (tj.1.val * K + tj.2.val + 1) (stepEdges d l N (sliceStep tj.1 tj.2)).2) h) ^ 2
                else 0) =
              ∑ tj ∈ univ.filter (fun tj : Fin N × Fin K => ex.revealed (sliceStep tj.1 tj.2) = none),
                p * (min (physTrajBwd ex hval p v (tj.1.val * K + tj.2.val + 1) (stepEdges d l N (sliceStep tj.1 tj.2)).1) h -
                     min (physTrajBwd ex hval p v (tj.1.val * K + tj.2.val + 1) (stepEdges d l N (sliceStep tj.1 tj.2)).2) h) ^ 2 := by
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro tj _; split_ifs <;> rfl
          rw [hfilt]
          refine Finset.sum_bij
            (fun tj htj =>
              let hmem : sliceStep tj.1 tj.2 ∈ hhSteps ex :=
                (mem_hhSteps_iff ex _).mpr (mem_filter.mp htj).2
              (⟨(hhSteps ex).idxOf (sliceStep tj.1 tj.2), List.idxOf_lt_length_iff.mpr hmem⟩ : Fin (K_hh ex)).rev)
            (fun _ _ => mem_univ _) ?_ ?_ ?_
          · intro ⟨t₁, j₁⟩ h1 ⟨t₂, j₂⟩ h2 heq
            have hrev := Fin.rev_injective heq
            have hidx := congrArg Fin.val hrev
            dsimp only at hidx
            have hm1 : sliceStep t₁ j₁ ∈ hhSteps ex := (mem_hhSteps_iff ex _).mpr (mem_filter.mp h1).2
            have hm2 : sliceStep t₂ j₂ ∈ hhSteps ex := (mem_hhSteps_iff ex _).mpr (mem_filter.mp h2).2
            have hst_eq : sliceStep t₁ j₁ = sliceStep t₂ j₂ := by
              have hg1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm1)
              have hg2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm2)
              rw [← hg1, ← hg2]; congr 1
            have hpair := congrArg (revProdEquiv N K).symm hst_eq
            rw [sliceStep_revProd, sliceStep_revProd] at hpair
            exact Prod.ext (Fin.rev_injective (congrArg Prod.fst hpair))
              (Fin.rev_injective (congrArg Prod.snd hpair))
          · intro r _
            let m := (hhSteps ex)[r.rev.val]'r.rev.isLt
            have hnone : ex.revealed m = none := (mem_hhSteps_iff ex m).mp (List.getElem_mem r.rev.isLt)
            let p_rev := (revProdEquiv N K).symm m
            let t : Fin N := p_rev.1.rev
            let j : Fin K := p_rev.2.rev
            have hst : sliceStep t j = m := by
              apply (revProdEquiv N K).symm.injective
              rw [sliceStep_revProd]
              ext <;> simp [t, j, p_rev]
            refine ⟨(t, j), mem_filter.mpr ⟨mem_univ _, by rw [hst]; exact hnone⟩, ?_⟩
            dsimp only
            have hidx : (hhSteps ex).idxOf m = r.rev.val :=
              List.Nodup.idxOf_getElem (hhSteps_nodup ex) r.rev.val r.rev.isLt
            have hfeq : (⟨(hhSteps ex).idxOf (sliceStep t j),
                List.idxOf_lt_length_iff.mpr ((mem_hhSteps_iff ex _).mpr (by rw [hst]; exact hnone))⟩ :
                Fin (K_hh ex)) = r.rev := Fin.ext (by simp [hst, hidx])
            rw [hfeq, Fin.rev_rev]
          · intro ⟨t, j⟩ htj
            have hnone : ex.revealed (sliceStep t j) = none := (mem_filter.mp htj).2
            have hm_lt : t.val * K + j.val < M_steps d l N := (sliceStep t j).isLt
            have hmem : sliceStep t j ∈ hhSteps ex := (mem_hhSteps_iff ex _).mpr hnone
            let r₀ : Fin (K_hh ex) := ⟨(hhSteps ex).idxOf (sliceStep t j), List.idxOf_lt_length_iff.mpr hmem⟩
            have hr₀_eq : (hhSteps ex)[r₀.val]'r₀.isLt = sliceStep t j := List.getElem_idxOf _
            obtain ⟨hk1, _⟩ := kAfter_step_none ex (t.val * K + j.val) hm_lt hnone
            have hstep_n := physTrajBwd_step_none ex hval p v (t.val * K + j.val) hm_lt hnone
            have hboth := (hval.2.2 (sliceStep t j)).mp hnone
            have huH1 : (stepEdges d l N (sliceStep t j)).1 ∈ expHoles ex (t.val * K + j.val + 1) := by
              rw [hstep_n.2.1, mem_expHoles_iff]; exact hboth.1
            have hwH1 : (stepEdges d l N (sliceStep t j)).2 ∈ expHoles ex (t.val * K + j.val + 1) := by
              rw [hstep_n.2.1, mem_expHoles_iff]; exact hboth.2
            have hr₀_lt : r₀.val < K_hh ex := r₀.isLt
            have hk_eq : kAfter ex (t.val * K + j.val + 1) = r₀.rev.val := by
              rw [hk1, Fin.val_rev]
              dsimp only [r₀]
              have hidx_eq : List.idxOf (⟨t.val * K + j.val, hm_lt⟩ : Fin (M_steps d l N)) (hhSteps ex) =
                  List.idxOf (sliceStep t j) (hhSteps ex) := rfl
              rw [hidx_eq]; omega
            have he1_eq : (⟨(cumForced ex (t.val * K + j.val + 1))⁻¹ (stepEdges d l N (sliceStep t j)).1,
                (cumForced_mem_expHoles_iff ex (t.val * K + j.val + 1) _).mp (by simpa using huH1)⟩ : H0 ex) =
                (hhEdgeRev ex hval r₀.rev).1 := by
              apply Subtype.ext
              dsimp only [hhEdgeRev, hhEdge]
              rw [Fin.rev_rev, hr₀_eq, hstep_n.1]
              rfl
            have he2_eq : (⟨(cumForced ex (t.val * K + j.val + 1))⁻¹ (stepEdges d l N (sliceStep t j)).2,
                (cumForced_mem_expHoles_iff ex (t.val * K + j.val + 1) _).mp (by simpa using hwH1)⟩ : H0 ex) =
                (hhEdgeRev ex hval r₀.rev).2 := by
              apply Subtype.ext
              dsimp only [hhEdgeRev, hhEdge]
              rw [Fin.rev_rev, hr₀_eq, hstep_n.1]
              rfl
            have htr1 : physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).1 =
                trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
                  r₀.rev.val r₀.rev.isLt.le (hhEdgeRev ex hval r₀.rev).1 := by
              rw [physTrajBwd_eq_trajStep ex hval p v (t.val * K + j.val + 1) _ huH1, he1_eq]
              generalize_proofs hp1
              revert hp1
              rw [hk_eq]
              intro _; rfl
            have htr2 : physTrajBwd ex hval p v (t.val * K + j.val + 1) (stepEdges d l N (sliceStep t j)).2 =
                trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
                  r₀.rev.val r₀.rev.isLt.le (hhEdgeRev ex hval r₀.rev).2 := by
              rw [physTrajBwd_eq_trajStep ex hval p v (t.val * K + j.val + 1) _ hwH1, he2_eq]
              generalize_proofs hp1
              revert hp1
              rw [hk_eq]
              intro _; rfl
            rw [htr1, htr2]
        · have hcard : ((quietSlices ex).card : ℝ) ≤ (N : ℝ) := by
            have := Finset.card_le_univ (quietSlices ex)
            rw [Fintype.card_fin] at this
            exact_mod_cast this
          have hnn : 0 ≤ 32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by positivity
          calc ((quietSlices ex).card : ℝ) * (32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3)
              ≤ (N : ℝ) * (32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) := mul_le_mul_of_nonneg_right hcard hnn
            _ = 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by ring

end QuietSlicesAndDirichlet

end Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
