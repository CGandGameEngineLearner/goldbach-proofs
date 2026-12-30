import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase

/-!
# Exact Finite-Volume Discrete-Time Exposure and Dissipation Identities

Formalizes the finite discrete-time exposure decomposition on the `N`-slice torus switch network:
1. `Exposure d l N`, `extractExposure`, deterministic reconstruction of `expBlocked`, `expHoles`,
   `cumForced`, hole-hole steps `hhSteps`, and `isValidExposure`.
2. Exact fiber factorization `exposure_fiber_sum` showing that conditioning on an exposure `ex`
   gives the exact independent Bernoulli(`p`) hole-hole swap network weighted by
   `det (1 - D_T * permMat (holePerm ex hval ω_hh))`.
3. Immediate algebraic corollaries from `Rank1Det` and `SwitchEntropy`:
   - `expProb_eq` (`P(ex) = expFixedWeight ex p q * det (1 - D_T * expKernel ex hval p)`)
   - `discrete_eq35` (eq (35) resolvent quadratic form expectation for `T = ∅`)
   - `discrete_singlePin_Q15_1` (§15.1 single-pin hitting probability vector `f = (1 - a D P₀)⁻¹ 1_x`)
   - `discrete_eq6` (§2 eq (6) multi-pin return probability and Dirichlet form identity)
   - `physTrajBwd` / `physTrajFwd`, `discrete_eq7_bwd`, `discrete_eq7_fwd`,
     `discrete_Q6` (§15.1 convex truncation dissipation), and `discrete_Q19` (§15.8 energy payment).
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase

section ExposureStructure

/-- Forward chronological product of the first `m` switch steps (`0 ≤ m ≤ M_steps d l N`). -/
noncomputable def partStepPerm (d l N : ℕ) (bits : Fin (M_steps d l N) → Bool) :
    ℕ → Equiv.Perm (X d l)
  | 0 => 1
  | m + 1 =>
    if hm : m < M_steps d l N then
      (if bits ⟨m, hm⟩ then
        Equiv.swap (stepEdges d l N ⟨m, hm⟩).1 (stepEdges d l N ⟨m, hm⟩).2 else 1) *
        partStepPerm d l N bits m
    else partStepPerm d l N bits m

theorem partStepPerm_full (d l N : ℕ) (ω : SwitchCfg d l N) :
    partStepPerm d l N (flatCfg d l N ω) (M_steps d l N) = permOf d l N ω := by
  rw [permOf_eq_swapPerm, swapPerm_one_eq_listProd]
  let M := M_steps d l N
  have hgen : ∀ m : ℕ, m ≤ M →
      partStepPerm d l N (flatCfg d l N ω) m =
        (((List.finRange M).take m).reverse.map
          (fun k => if flatCfg d l N ω k then
            Equiv.swap (stepEdges d l N k).1 (stepEdges d l N k).2 else 1)).prod := by
    intro m
    induction m with
    | zero => intro _; simp [partStepPerm]
    | succ k ih =>
      intro hk
      have hlt : k < M_steps d l N := hk
      simp only [partStepPerm, hlt, ↓reduceDIte]
      rw [ih (Nat.le_of_succ_le hk)]
      have htake : (List.finRange M).take (k + 1) = (List.finRange M).take k ++ [⟨k, hlt⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hk, Nat.min_eq_left (Nat.le_of_succ_le hk)]
        · intro i h1 h2
          simp only [List.getElem_take, List.getElem_finRange]
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_succ_le hk)]; exact hik)]
            simp
          · have hieq : i = k := by
              simp only [List.length_take, List.length_finRange, Nat.min_eq_left hk] at h1; omega
            subst hieq
            rw [List.getElem_append_right (by simp [Nat.min_eq_left (Nat.le_of_succ_le hk)])]
            simp [Nat.min_eq_left (Nat.le_of_succ_le hk)]
      rw [htake, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]
  have hM := hgen M le_rfl
  have htakeM : (List.finRange M).take M = List.finRange M := by
    rw [List.take_of_length_le]; simp
  rwa [htakeM] at hM

/-- At slice boundaries `k * K_edge d l`, `partStepPerm` agrees with `partialSlicePerm`. -/
theorem partStepPerm_slice (d l N : ℕ) (ω : SwitchCfg d l N) (k : ℕ) (hk : k ≤ N) :
    partStepPerm d l N (flatCfg d l N ω) (k * K_edge d l) = partialSlicePerm d l N ω k := by
  let K := K_edge d l
  let M := M_steps d l N
  have hgen : ∀ m : ℕ, m ≤ M →
      partStepPerm d l N (flatCfg d l N ω) m =
        (((List.finRange M).take m).reverse.map
          (fun t => if flatCfg d l N ω t then
            Equiv.swap (stepEdges d l N t).1 (stepEdges d l N t).2 else 1)).prod := by
    intro m
    induction m with
    | zero => intro _; simp [partStepPerm]
    | succ r ih =>
      intro hr
      have hlt : r < M_steps d l N := hr
      simp only [partStepPerm, hlt, ↓reduceDIte]
      rw [ih (Nat.le_of_succ_le hr)]
      have htake : (List.finRange M).take (r + 1) = (List.finRange M).take r ++ [⟨r, hlt⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hr, Nat.min_eq_left (Nat.le_of_succ_le hr)]
        · intro i h1 h2
          simp only [List.getElem_take, List.getElem_finRange]
          by_cases hir : i < r
          · rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_succ_le hr)]; exact hir)]
            simp
          · have hieq : i = r := by
              simp only [List.length_take, List.length_finRange, Nat.min_eq_left hr] at h1; omega
            subst hieq
            rw [List.getElem_append_right (by simp [Nat.min_eq_left (Nat.le_of_succ_le hr)])]
            simp [Nat.min_eq_left (Nat.le_of_succ_le hr)]
      rw [htake, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]
  rw [hgen (k * K) (Nat.mul_le_mul_right K hk)]
  unfold partialSlicePerm slicePerm
  have hflat_prod : ∀ (L : List (Fin N)) (g : Fin N → List (Equiv.Perm (X d l))),
      (L.map (fun s => (g s).prod)).prod = (L.flatMap g).prod := by
    intro L g
    induction L with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [hflat_prod]
  congr 1
  -- Compare the two lists of length `k * K` elementwise!
  have hlen1 : (((List.finRange M).take (k * K)).reverse.map
      (fun t => if flatCfg d l N ω t then
        Equiv.swap (stepEdges d l N t).1 (stepEdges d l N t).2 else 1)).length = k * K := by
    simp only [List.length_map, List.length_reverse, List.length_take, List.length_finRange]
    exact Nat.min_eq_left (Nat.mul_le_mul_right K hk)
  have hlen2 : (((List.finRange N).drop (N - k)).flatMap (fun s => (List.finRange K).map
      (fun j => if ω s j then step d l (edgeEnum d l j) else 1))).length = k * K := by
    rw [List.length_flatMap]
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_finRange,
      List.map_const', List.length_drop, List.sum_replicate, smul_eq_mul]
    congr 1; omega
  apply List.ext_getElem (hlen1.trans hlen2.symm)
  intro idx h1 h2
  have hidx : idx < k * K := hlen1 ▸ h1
  have hKpos : 0 < K := by
    by_cases hKz : K = 0
    · rw [hKz, mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    · omega
  let q : ℕ := idx / K
  let r : ℕ := idx % K
  have hq_lt : q < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr_lt : r < K := Nat.mod_lt idx hKpos
  let s₀ : Fin N := ⟨N - k + q, by omega⟩
  let j₀ : Fin K := ⟨r, hr_lt⟩
  -- Compute RHS element at `idx`:
  have hrhs : (((List.finRange N).drop (N - k)).flatMap (fun s => (List.finRange K).map
      (fun j => if ω s j then step d l (edgeEnum d l j) else 1)))[idx]'h2 =
      if ω s₀ j₀ then step d l (edgeEnum d l j₀) else 1 := by
    have hdrop_eq : (List.finRange N).drop (N - k) =
        (List.finRange k).map (fun t : Fin k => (⟨N - k + t.val, by omega⟩ : Fin N)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_finRange, List.getElem_map]
        ext; dsimp only; rfl
    have hflat_eq : ∀ (n : ℕ) (g : Fin n → Fin K → Equiv.Perm (X d l)),
        (List.finRange n).flatMap (fun s => (List.finRange K).map (g s)) =
          (List.finRange (n * K)).map (fun t =>
            g ⟨t.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (Nat.mul_comm n K))⟩
              ⟨t.val % K, Nat.mod_lt t.val hKpos⟩) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n' ih =>
        intro g
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih (fun s => g s.succ)]
        apply List.ext_getElem
        · simp [Nat.succ_mul]; ring
        · intro i hi1 hi2
          simp only [List.length_append, List.length_map, List.length_finRange] at hi1 hi2
          by_cases hlt : i < K
          · rw [List.getElem_append_left (by simp [hlt])]
            simp only [List.getElem_map, List.getElem_finRange]
            congr 1 <;> [ext; ext] <;> simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            congr 1
            · ext; simp only [Fin.val_succ, Fin.val_cast]
              have hdiv : i / K = (i - K) / K + 1 := by
                conv_lhs => rw [show i = (i - K) + K by omega]
                rw [Nat.add_div_right _ hKpos]
              omega
            · ext; simp only [Fin.val_cast]
              conv_rhs => rw [show i = (i - K) + K by omega]
              rw [Nat.add_mod_right]
    have hlist : ((List.finRange N).drop (N - k)).flatMap (fun s => (List.finRange K).map
        (fun j => if ω s j then step d l (edgeEnum d l j) else 1)) =
        (List.finRange (k * K)).map (fun t =>
          if ω ⟨N - k + t.val / K, by
              have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (Nat.mul_comm k K)); omega⟩
              ⟨t.val % K, Nat.mod_lt t.val hKpos⟩
          then step d l (edgeEnum d l ⟨t.val % K, Nat.mod_lt t.val hKpos⟩) else 1) := by
      rw [hdrop_eq, List.flatMap_map]
      exact hflat_eq k (fun t j => if ω ⟨N - k + t.val, by omega⟩ j then step d l (edgeEnum d l j) else 1)
    have hget : (((List.finRange N).drop (N - k)).flatMap (fun s => (List.finRange K).map
        (fun j => if ω s j then step d l (edgeEnum d l j) else 1)))[idx]'h2 =
        ((List.finRange (k * K)).map (fun t =>
          if ω ⟨N - k + t.val / K, by
              have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (Nat.mul_comm k K)); omega⟩
              ⟨t.val % K, Nat.mod_lt t.val hKpos⟩
          then step d l (edgeEnum d l ⟨t.val % K, Nat.mod_lt t.val hKpos⟩) else 1))[idx]'(by simp [hidx]) := by
      congr 1
    rw [hget]
    simp [s₀, j₀, q, r]
  rw [hrhs]
  simp only [List.getElem_map, List.getElem_reverse, List.length_take, List.length_finRange,
    Nat.min_eq_left (Nat.mul_le_mul_right K hk), List.getElem_take, List.getElem_finRange]
  have hleM : k * K ≤ M := Nat.mul_le_mul_right K hk
  let m₀ : Fin M := ⟨k * K - 1 - idx, by omega⟩
  have hrev_eq : revProdEquiv N K (s₀, j₀) = m₀ := by
    ext
    simp only [revProdEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Fin.revPerm_apply, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_rev, s₀, j₀, m₀]
    have hdm : K * q + r = idx := Nat.div_add_mod idx K
    have h1kK : 1 ≤ k * K := by omega
    have hidxle : idx ≤ k * K - 1 := by omega
    zify [show N - k + q + 1 ≤ N by omega, show r + 1 ≤ K by omega, h1kK, hidxle, hk]
    have hdmZ : (K : ℤ) * (q : ℤ) + (r : ℤ) = (idx : ℤ) := by exact_mod_cast hdm
    nlinarith
  have hsymm : (revProdEquiv N K).symm m₀ = (s₀, j₀) := by
    rw [← hrev_eq, Equiv.symm_apply_apply]
  have harg : (Fin.cast (List.length_finRange (n := M_steps d l N))
      ⟨min (k * K) M - 1 - idx, by
        have : min (k * K) M = k * K := Nat.min_eq_left hleM
        simp only [List.length_finRange]; omega⟩ : Fin (M_steps d l N)) = m₀ := by
    ext; simp [m₀, Nat.min_eq_left hleM]
  rw [harg]
  have hb : flatCfg d l N ω m₀ = ω s₀ j₀ := by
    change ω ((revProdEquiv N K).symm m₀).1 ((revProdEquiv N K).symm m₀).2 = ω s₀ j₀
    rw [hsymm]
  have he : stepEdges d l N m₀ = edgePair d l (edgeEnum d l j₀) := by
    change edgePair d l (edgeEnum d l ((revProdEquiv N K).symm m₀).2) = edgePair d l (edgeEnum d l j₀)
    rw [hsymm]
  rw [hb, he]
  rfl

/-- Finite exposure data for the `N`-slice torus switch network:
records the blocked set at seam `0` and the revealed bit (or `none` if hole-hole) at each step. -/
structure Exposure (d l N : ℕ) where
  blocked0 : Finset (X d l)
  revealed : Fin (M_steps d l N) → Option Bool
  deriving DecidableEq

/-- Fintype instance for `Exposure d l N` via equivalence with a product type. -/
def exposureEquiv (d l N : ℕ) :
    Exposure d l N ≃ Finset (X d l) × (Fin (M_steps d l N) → Option Bool) where
  toFun ex := (ex.blocked0, ex.revealed)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (d l N : ℕ) : Fintype (Exposure d l N) :=
  Fintype.ofEquiv _ (exposureEquiv d l N).symm

/-- Forced transport step determined purely by the exposure at step `m`. -/
noncomputable def forcedStep {d l N : ℕ} (ex : Exposure d l N) (m : Fin (M_steps d l N)) :
    Equiv.Perm (X d l) :=
  match ex.revealed m with
  | some true => Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2
  | _ => 1

/-- Cumulative forced transport permutation from step `0` to step `m`. -/
noncomputable def cumForced {d l N : ℕ} (ex : Exposure d l N) : ℕ → Equiv.Perm (X d l)
  | 0 => 1
  | m + 1 =>
    if hm : m < M_steps d l N then forcedStep ex ⟨m, hm⟩ * cumForced ex m
    else cumForced ex m

/-- Blocked vertices at step `m` reconstructed deterministically from `ex`. -/
noncomputable def expBlocked {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) : Finset (X d l) :=
  ex.blocked0.image (cumForced ex m)

/-- Hole vertices at step `m` reconstructed deterministically from `ex`. -/
noncomputable def expHoles {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) : Finset (X d l) :=
  (expBlocked ex m)ᶜ

theorem expBlocked_zero {d l N : ℕ} (ex : Exposure d l N) : expBlocked ex 0 = ex.blocked0 := by
  simp [expBlocked, cumForced]

theorem mem_expHoles_iff {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (x : X d l) :
    x ∈ expHoles ex m ↔ x ∉ expBlocked ex m := by
  simp [expHoles]

theorem cumForced_mem_expBlocked_iff {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (x : X d l) :
    cumForced ex m x ∈ expBlocked ex m ↔ x ∈ ex.blocked0 := by
  simp only [expBlocked, mem_image]
  exact ⟨fun ⟨y, hy, heq⟩ => ((cumForced ex m).injective heq) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem cumForced_mem_expHoles_iff {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (x : X d l) :
    cumForced ex m x ∈ expHoles ex m ↔ x ∈ expHoles ex 0 := by
  rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero, cumForced_mem_expBlocked_iff]

/-- Seam-0 hole subtype for a given exposure `ex`. -/
abbrev H0 {d l N : ℕ} (ex : Exposure d l N) : Type := {x : X d l // x ∈ expHoles ex 0}

/-- Extract the exposure of `(ω, ξ)` with hard pin set `T`. -/
noncomputable def extractExposure (d l N : ℕ) (T : Finset (X d l))
    (ω : SwitchCfg d l N) (ξ : SoftCfg d l) : Exposure d l N :=
  let σ := permOf d l N ω
  let B₀ : Finset (X d l) :=
    univ.filter (fun x => Disjoint (cycleFinset σ x) T ∧ ∀ y ∈ cycleFinset σ x, ξ y = false)
  let bits := flatCfg d l N ω
  { blocked0 := B₀
    revealed := fun m =>
      let Bm := B₀.image (partStepPerm d l N bits m.val)
      if (stepEdges d l N m).1 ∈ Bm ∨ (stepEdges d l N m).2 ∈ Bm then some (bits m) else none }

/-- Validity predicate characterizing exposures that can arise with hard pins `T`. -/
def isValidExposure (d l N : ℕ) (T : Finset (X d l)) (ex : Exposure d l N) : Prop :=
  Disjoint ex.blocked0 T ∧
  expBlocked ex (M_steps d l N) = ex.blocked0 ∧
  ∀ m : Fin (M_steps d l N),
    ex.revealed m = none ↔
      (stepEdges d l N m).1 ∉ expBlocked ex m.val ∧
      (stepEdges d l N m).2 ∉ expBlocked ex m.val

noncomputable instance (d l N : ℕ) (T : Finset (X d l)) : DecidablePred (isValidExposure d l N T) :=
  fun _ => Classical.dec _

theorem expBlocked_extractExposure_eq (d l N : ℕ) (T : Finset (X d l))
    (ω : SwitchCfg d l N) (ξ : SoftCfg d l) (m : ℕ) (hm : m ≤ M_steps d l N) :
    let ex := extractExposure d l N T ω ξ
    (∀ x ∈ ex.blocked0, cumForced ex m x = partStepPerm d l N (flatCfg d l N ω) m x) ∧
    expBlocked ex m = ex.blocked0.image (partStepPerm d l N (flatCfg d l N ω) m) := by
  intro ex
  induction m with
  | zero =>
    exact ⟨fun _ _ => rfl, by simp [expBlocked, cumForced, partStepPerm]⟩
  | succ k ih =>
    obtain ⟨ih_pt, ih_set⟩ := ih (Nat.le_of_succ_le hm)
    have hk : k < M_steps d l N := hm
    have hpt : ∀ x ∈ ex.blocked0,
        cumForced ex (k + 1) x = partStepPerm d l N (flatCfg d l N ω) (k + 1) x := by
      intro x hx
      simp only [cumForced, partStepPerm, hk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih_pt x hx]
      set y := partStepPerm d l N (flatCfg d l N ω) k x
      have hy_mem : y ∈ ex.blocked0.image (partStepPerm d l N (flatCfg d l N ω) k) :=
        mem_image_of_mem _ hx
      -- Check revealed bit at step `⟨k, hk⟩`
      by_cases htouch : (stepEdges d l N ⟨k, hk⟩).1 ∈ ex.blocked0.image (partStepPerm d l N (flatCfg d l N ω) k) ∨
          (stepEdges d l N ⟨k, hk⟩).2 ∈ ex.blocked0.image (partStepPerm d l N (flatCfg d l N ω) k)
      · have hrev : ex.revealed ⟨k, hk⟩ = some (flatCfg d l N ω ⟨k, hk⟩) := by
          dsimp only [ex, extractExposure] at htouch ⊢
          rw [if_pos htouch]
        unfold forcedStep
        rw [hrev]
        cases hbit : flatCfg d l N ω ⟨k, hk⟩ <;> simp
      · have hrev : ex.revealed ⟨k, hk⟩ = none := by
          dsimp only [ex, extractExposure] at htouch ⊢
          rw [if_neg htouch]
        unfold forcedStep
        rw [hrev]
        push Not at htouch
        have hne1 : y ≠ (stepEdges d l N ⟨k, hk⟩).1 := fun h => htouch.1 (h ▸ hy_mem)
        have hne2 : y ≠ (stepEdges d l N ⟨k, hk⟩).2 := fun h => htouch.2 (h ▸ hy_mem)
        cases hbit : flatCfg d l N ω ⟨k, hk⟩
        · simp
        · simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    refine ⟨hpt, ?_⟩
    unfold expBlocked
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hpt x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hpt x hx⟩

theorem extractExposure_valid (d l N : ℕ) (T : Finset (X d l))
    (ω : SwitchCfg d l N) (ξ : SoftCfg d l) :
    isValidExposure d l N T (extractExposure d l N T ω ξ) := by
  let ex := extractExposure d l N T ω ξ
  refine ⟨?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro x hxB hxT
    have hspec := (mem_filter.mp hxB).2
    exact disjoint_left.mp hspec.1 (mem_cycleFinset_self _ x) hxT
  · rw [(expBlocked_extractExposure_eq d l N T ω ξ (M_steps d l N) le_rfl).2, partStepPerm_full]
    ext y
    simp only [mem_image, ex, extractExposure, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hd, hξ⟩, rfl⟩
      have hceq : cycleFinset (permOf d l N ω) (permOf d l N ω x) = cycleFinset (permOf d l N ω) x :=
        cycleFinset_eq_of_mem _ ((mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨1, rfl⟩)
      rw [hceq]; exact ⟨hd, hξ⟩
    · rintro ⟨hd, hξ⟩
      refine ⟨(permOf d l N ω)⁻¹ y, ?_, Equiv.apply_symm_apply _ y⟩
      have hceq : cycleFinset (permOf d l N ω) ((permOf d l N ω)⁻¹ y) = cycleFinset (permOf d l N ω) y := by
        have := cycleFinset_eq_of_mem (permOf d l N ω)
          ((mem_cycleFinset_iff_exists_iterate (permOf d l N ω) ((permOf d l N ω)⁻¹ y) y).mpr
            ⟨1, Equiv.apply_symm_apply _ y⟩)
        exact this.symm
      rw [hceq]; exact ⟨hd, hξ⟩
  · intro m
    have hBm := (expBlocked_extractExposure_eq d l N T ω ξ m.val m.isLt.le).2
    rw [hBm]
    simp only [ex, extractExposure]
    split_ifs with h
    · simp only [reduceCtorEq, false_iff, not_and_or, not_not]; exact h
    · push Not at h; simp [h]

theorem extractExposure_blocked0_subset_blockedSeam (d l N : ℕ) (T : Finset (X d l))
    (ω : SwitchCfg d l N) (ξ : SoftCfg d l) :
    (extractExposure d l N T ω ξ).blocked0 ⊆ blockedSeam d l (permOf d l N ω) ξ := by
  intro x hx
  simp only [extractExposure, mem_filter, mem_univ, true_and] at hx
  exact (mem_blockedSeam_iff _ _ _ _ x).mpr hx.2

theorem extractExposure_empty_blocked0 (d l N : ℕ) (ω : SwitchCfg d l N) (ξ : SoftCfg d l) :
    (extractExposure d l N ∅ ω ξ).blocked0 = blockedSeam d l (permOf d l N ω) ξ := by
  ext x
  simp [extractExposure, blockedSeam]

theorem expBlocked_extractExposure_subset_blockedAtSlice (d l N : ℕ) (T : Finset (X d l))
    (ω : SwitchCfg d l N) (ξ : SoftCfg d l) (k : ℕ) (hk : k ≤ N) :
    expBlocked (extractExposure d l N T ω ξ) (k * K_edge d l) ⊆ blockedAtSlice d l N ω ξ k := by
  rw [(expBlocked_extractExposure_eq d l N T ω ξ (k * K_edge d l) (Nat.mul_le_mul_right _ hk)).2,
    partStepPerm_slice d l N ω k hk]
  exact Finset.image_subset_image (extractExposure_blocked0_subset_blockedSeam d l N T ω ξ)

end ExposureStructure

section FiberFactorization

/-- List of chronological indices where `ex.revealed m = none` (hole-hole steps), in increasing order. -/
def hhSteps {d l N : ℕ} (ex : Exposure d l N) : List (Fin (M_steps d l N)) :=
  (List.finRange (M_steps d l N)).filter (fun m => decide (ex.revealed m = none))

/-- Number of unrevealed (hole-hole) steps in `ex`. -/
def K_hh {d l N : ℕ} (ex : Exposure d l N) : ℕ := (hhSteps ex).length

lemma hhSteps_nodup {d l N : ℕ} (ex : Exposure d l N) : (hhSteps ex).Nodup :=
  (List.nodup_finRange _).filter _

lemma mem_hhSteps_iff {d l N : ℕ} (ex : Exposure d l N) (m : Fin (M_steps d l N)) :
    m ∈ hhSteps ex ↔ ex.revealed m = none := by
  simp [hhSteps, List.mem_filter, List.mem_finRange]

lemma hhSteps_get_lt {d l N : ℕ} (ex : Exposure d l N) {r₁ r₂ : Fin (K_hh ex)} (h : r₁ < r₂) :
    ((hhSteps ex)[r₁.val]'r₁.isLt).val < ((hhSteps ex)[r₂.val]'r₂.isLt).val := by
  have hsorted : (hhSteps ex).Pairwise (fun a b : Fin (M_steps d l N) => a.val < b.val) := by
    apply List.Pairwise.filter
    exact List.pairwise_lt_finRange _
  exact (List.pairwise_iff_getElem.mp hsorted) r₁.val r₂.val r₁.isLt r₂.isLt h

/-- Pullback of the `r`-th hole-hole edge to `H0 ex × H0 ex` via `(cumForced ex m_r)⁻¹`. -/
noncomputable def hhEdge {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (r : Fin (K_hh ex)) : H0 ex × H0 ex :=
  let m := (hhSteps ex)[r.val]'r.isLt
  have hnone : ex.revealed m = none := (mem_hhSteps_iff ex m).mp (List.getElem_mem r.isLt)
  have hboth := (hval.2.2 m).mp hnone
  let u0 : X d l := (cumForced ex m.val)⁻¹ (stepEdges d l N m).1
  let v0 : X d l := (cumForced ex m.val)⁻¹ (stepEdges d l N m).2
  have hu0 : u0 ∈ expHoles ex 0 := by
    rw [← cumForced_mem_expHoles_iff ex m.val]
    have hcu : cumForced ex m.val u0 = (stepEdges d l N m).1 := by simp [u0]
    rw [hcu, mem_expHoles_iff]
    exact hboth.1
  have hv0 : v0 ∈ expHoles ex 0 := by
    rw [← cumForced_mem_expHoles_iff ex m.val]
    have hcv : cumForced ex m.val v0 = (stepEdges d l N m).2 := by simp [v0]
    rw [hcv, mem_expHoles_iff]
    exact hboth.2
  (⟨u0, hu0⟩, ⟨v0, hv0⟩)

theorem hhEdge_ne {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (r : Fin (K_hh ex)) :
    (hhEdge ex hval r).1 ≠ (hhEdge ex hval r).2 := by
  intro heq
  have h1 := congrArg Subtype.val heq
  dsimp only [hhEdge] at h1
  exact stepEdges_ne d l N ((hhSteps ex)[r.val]'r.isLt) ((cumForced ex _).symm.injective h1)

/-- Final forced-transport permutation restricted to `H0 ex`. -/
noncomputable def gFinal {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) : Equiv.Perm (H0 ex) :=
  let Φ := cumForced ex (M_steps d l N)
  have hpres : ∀ x : X d l, Φ x ∈ expHoles ex 0 ↔ x ∈ expHoles ex 0 := by
    intro x
    have h1 := cumForced_mem_expHoles_iff ex (M_steps d l N) x
    have hholes : expHoles ex (M_steps d l N) = expHoles ex 0 := by
      unfold expHoles; rw [hval.2.1, expBlocked_zero]
    rw [hholes] at h1; exact h1
  { toFun := fun x => ⟨Φ x.1, (hpres x.1).mpr x.2⟩
    invFun := fun x => ⟨Φ⁻¹ x.1, (hpres (Φ⁻¹ x.1)).mp (by simpa using x.2)⟩
    left_inv := fun x => by ext; simp
    right_inv := fun x => by ext; simp }

/-- Separator permutations for `Rank1Det.swapPerm`: identity at steps `0..K-1`, `gFinal` at last step `K`. -/
noncomputable def gSep {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (k : Fin (K_hh ex + 1)) : Equiv.Perm (H0 ex) :=
  if k.val = K_hh ex then gFinal ex hval else 1

/-- Induced hole permutation on `H0 ex` from unrevealed hole-hole bits `ω_hh : Fin (K_hh ex) → Bool`. -/
noncomputable def holePerm {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (ω_hh : Fin (K_hh ex) → Bool) : Equiv.Perm (H0 ex) :=
  swapPerm (gSep ex hval) (hhEdge ex hval) ω_hh

/-- Expected 1-period row-forward transition kernel `P₀ = E[permMat (holePerm ex hval ω_hh)]` on `H0 ex`. -/
noncomputable def expKernel {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) : Matrix (H0 ex) (H0 ex) ℝ :=
  meanSwapProd (fun k => permMat (gSep ex hval k)) (hhEdge ex hval) (fun _ => p)

/-- Fixed probability weight of all revealed switch bits and blocked-cycle seam soft pins. -/
def expFixedWeight {d l N : ℕ} (ex : Exposure d l N) (p q : ℝ) : ℝ :=
  (∏ m : Fin (M_steps d l N),
    match ex.revealed m with
    | some true => p
    | some false => 1 - p
    | none => 1) * (1 - q) ^ ex.blocked0.card

/-- Marginal probability of exposure `ex` under `jointWeight d l N p q`. -/
noncomputable def expProb (d l N : ℕ) (p q : ℝ) (T : Finset (X d l)) (ex : Exposure d l N) : ℝ :=
  ∑ cfg : SwitchCfg d l N × SoftCfg d l,
    if extractExposure d l N T cfg.1 cfg.2 = ex then jointWeight d l N p q cfg else 0

/-- Hard pin set `T` embedded into `H0 ex` (valid because `Disjoint ex.blocked0 T`). -/
noncomputable def hardPinsInH0 {d l N : ℕ} (T : Finset (X d l)) (ex : Exposure d l N) : Finset (H0 ex) :=
  univ.filter (fun x : H0 ex => x.1 ∈ T)

/-- Restrict a permutation `σ` that preserves `expHoles ex 0` to `Equiv.Perm (H0 ex)`. -/
def restrictPermH0 {d l N : ℕ} (ex : Exposure d l N) (σ : Equiv.Perm (X d l))
    (hpres : ∀ x : X d l, σ x ∈ expHoles ex 0 ↔ x ∈ expHoles ex 0) : Equiv.Perm (H0 ex) where
  toFun x := ⟨σ x.1, (hpres x.1).mpr x.2⟩
  invFun x := ⟨σ⁻¹ x.1, (hpres (σ⁻¹ x.1)).mp (by simpa using x.2)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- Reconstruct full chronological bits from exposure `ex` and hole-hole bits `ω_hh`. -/
def fillBits {d l N : ℕ} (ex : Exposure d l N) (ω_hh : Fin (K_hh ex) → Bool)
    (m : Fin (M_steps d l N)) : Bool :=
  match ex.revealed m with
  | some b => b
  | none =>
    if h : m ∈ hhSteps ex then ω_hh ⟨(hhSteps ex).idxOf m, List.idxOf_lt_length_iff.mpr h⟩
    else false

/-- Reconstruct full soft-pin config from exposure `ex` and hole soft pins `ξ_H : H0 ex → Bool`. -/
noncomputable def fillSoft {d l N : ℕ} (ex : Exposure d l N) (ξ_H : H0 ex → Bool) (x : X d l) : Bool :=
  if hx : x ∈ expHoles ex 0 then ξ_H ⟨x, hx⟩ else false

private lemma swapPerm_gSep_eq {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) :
    ∀ {K : ℕ} (edges : Fin K → α × α) (ω : Fin K → Bool),
      swapPerm (fun k : Fin (K + 1) => if k.val = K then g else 1) edges ω =
        g * swapPerm (fun _ : Fin (K + 1) => (1 : Equiv.Perm α)) edges ω
  | 0, _, _ => by simp [swapPerm]
  | K + 1, edges, ω => by
    simp only [swapPerm, mul_one]
    have h0 : (0 : Fin (K + 1 + 1)).val ≠ K + 1 := by simp
    rw [if_neg h0, mul_one]
    have hsucc : (fun k : Fin (K + 1) => if (k.succ : Fin (K + 1 + 1)).val = K + 1 then g else 1) =
        fun k : Fin (K + 1) => if k.val = K then g else 1 := by
      funext k; simp [Fin.val_succ]
    rw [hsucc, swapPerm_gSep_eq g (fun k => edges k.succ) (fun k => ω k.succ), mul_assoc]

/-- Key structural lemma: running `partStepPerm` on `fillBits ex ω_hh` acts as `cumForced` on
`ex.blocked0`, and at step `M` restricts to `holePerm ex hval ω_hh` on `H0 ex`! -/
private lemma partStepPerm_fillBits_spec {d l N : ℕ} {T : Finset (X d l)}
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex) (ω_hh : Fin (K_hh ex) → Bool) :
    let bits := fillBits ex ω_hh
    (∀ m ≤ M_steps d l N, ∀ x ∈ ex.blocked0, partStepPerm d l N bits m x = cumForced ex m x) ∧
    (∀ x : H0 ex, partStepPerm d l N bits (M_steps d l N) x.1 = (holePerm ex hval ω_hh x).1) := by
  intro bits
  let M := M_steps d l N
  -- Helper: track hole action at step `m` via the list of `r : Fin (K_hh ex)` with `hhSteps[r] < m`.
  have hblk : ∀ m ≤ M, ∀ x ∈ ex.blocked0, partStepPerm d l N bits m x = cumForced ex m x := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk x hx
      have hlt : k < M_steps d l N := hk
      simp only [partStepPerm, cumForced, hlt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih (Nat.le_of_succ_le hk) x hx]
      have hmem : cumForced ex k x ∈ expBlocked ex k := (cumForced_mem_expBlocked_iff ex k x).mpr hx
      cases hrev : ex.revealed ⟨k, hlt⟩ with
      | none =>
        have hboth := (hval.2.2 ⟨k, hlt⟩).mp hrev
        have hne1 : cumForced ex k x ≠ (stepEdges d l N ⟨k, hlt⟩).1 := fun h => hboth.1 (h ▸ hmem)
        have hne2 : cumForced ex k x ≠ (stepEdges d l N ⟨k, hlt⟩).2 := fun h => hboth.2 (h ▸ hmem)
        simp only [forcedStep, hrev, Equiv.Perm.coe_one, id_eq]
        split_ifs
        · exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · rfl
      | some b =>
        have hbit : bits ⟨k, hlt⟩ = b := by simp [bits, fillBits, hrev]
        rw [hbit]
        cases b <;> simp [forcedStep, hrev]
  -- Now track the hole action by induction on `m`!
  -- At step `m`, let `cnt m` be the number of `r < K_hh ex` with `(hhSteps ex)[r] < m`.
  let hhTake (m : ℕ) : List (Fin (K_hh ex)) :=
    (List.finRange (K_hh ex)).filter (fun r => decide (((hhSteps ex)[r.val]'r.isLt).val < m))
  let hhProd (m : ℕ) : Equiv.Perm (H0 ex) :=
    ((hhTake m).reverse.map (fun r =>
      if ω_hh r then Equiv.swap (hhEdge ex hval r).1 (hhEdge ex hval r).2 else 1)).prod
  have hhole : ∀ m ≤ M, ∀ x : H0 ex,
      partStepPerm d l N bits m x.1 = cumForced ex m (hhProd m x).1 := by
    intro m
    induction m with
    | zero =>
      intro _ x
      have hempty : hhTake 0 = [] := by
        simp [hhTake]
      simp [partStepPerm, cumForced, hhProd, hempty]
    | succ k ih =>
      intro hk x
      have hlt : k < M_steps d l N := hk
      simp only [partStepPerm, cumForced, hlt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih (Nat.le_of_succ_le hk) x]
      cases hrev : ex.revealed ⟨k, hlt⟩ with
      | some b =>
        have hbit : bits ⟨k, hlt⟩ = b := by simp [bits, fillBits, hrev]
        have htake_eq : hhTake (k + 1) = hhTake k := by
          unfold hhTake
          congr 1
          funext r
          by_cases h1 : ((hhSteps ex)[r.val]'r.isLt).val < k
          · simp [h1, show ((hhSteps ex)[r.val]'r.isLt).val < k + 1 by omega]
          · have hne : ((hhSteps ex)[r.val]'r.isLt).val ≠ k := by
              intro heq
              have hfeq : (hhSteps ex)[r.val]'r.isLt = ⟨k, hlt⟩ := Fin.ext heq
              have hnone := (mem_hhSteps_iff ex _).mp (List.getElem_mem r.isLt)
              rw [hfeq, hrev] at hnone; cases hnone
            simp [h1, show ¬ ((hhSteps ex)[r.val]'r.isLt).val < k + 1 by omega]
        rw [hbit, show hhProd (k + 1) = hhProd k by simp [hhProd, htake_eq]]
        cases b <;> simp [forcedStep, hrev]
      | none =>
        have hmem_k : (⟨k, hlt⟩ : Fin M) ∈ hhSteps ex := (mem_hhSteps_iff ex _).mpr hrev
        let r₀ : Fin (K_hh ex) := ⟨(hhSteps ex).idxOf ⟨k, hlt⟩, List.idxOf_lt_length_iff.mpr hmem_k⟩
        have hr₀_eq : (hhSteps ex)[r₀.val]'r₀.isLt = ⟨k, hlt⟩ := List.getElem_idxOf _
        have hbit : bits ⟨k, hlt⟩ = ω_hh r₀ := by
          simp [bits, fillBits, hrev, hmem_k, r₀]
        have htake_eq : hhTake (k + 1) = hhTake k ++ [r₀] := by
          -- Both lists are strictly increasing filters of `List.finRange (K_hh ex)`!
          -- `hhTake k` contains `{r | r < r₀}` and `hhTake (k+1)` contains `{r | r ≤ r₀}`!
          have hlt_iff : ∀ r : Fin (K_hh ex), ((hhSteps ex)[r.val]'r.isLt).val < k ↔ r.val < r₀.val := by
            intro r
            constructor
            · intro h
              by_contra hge
              push Not at hge
              rcases eq_or_lt_of_le hge with heq | hgt
              · have hfeq : r = r₀ := Fin.ext heq.symm
                rw [hfeq, hr₀_eq] at h; exact lt_irrefl k h
              · have := hhSteps_get_lt ex (r₁ := r₀) (r₂ := r) hgt
                simp only [hr₀_eq] at this; omega
            · intro h
              have := hhSteps_get_lt ex (r₁ := r) (r₂ := r₀) h
              rw [hr₀_eq] at this; exact this
          have hle_iff : ∀ r : Fin (K_hh ex), ((hhSteps ex)[r.val]'r.isLt).val < k + 1 ↔ r.val ≤ r₀.val := by
            intro r
            constructor
            · intro h
              by_contra hgt
              push Not at hgt
              have := hhSteps_get_lt ex (r₁ := r₀) (r₂ := r) hgt
              simp only [hr₀_eq] at this; omega
            · intro h
              rcases eq_or_lt_of_le h with heq | hlt'
              · have hfeq : r = r₀ := Fin.ext heq
                subst hfeq; rw [hr₀_eq]; dsimp only; omega
              · have := hhSteps_get_lt ex (r₁ := r) (r₂ := r₀) hlt'
                simp only [hr₀_eq] at this; omega
          have htake_k : hhTake k = (List.finRange (K_hh ex)).take r₀.val := by
            unfold hhTake
            have hfilt : (List.finRange (K_hh ex)).filter
                (fun r => decide (((hhSteps ex)[r.val]'r.isLt).val < k)) =
                (List.finRange (K_hh ex)).filter (fun r => decide (r.val < r₀.val)) := by
              congr 1; funext r; exact decide_eq_decide.mpr (hlt_iff r)
            rw [hfilt]
            -- Prove `filter (< m) (finRange n) = take m (finRange n)`
            have hgen : ∀ (n m : ℕ), m ≤ n →
                (List.finRange n).filter (fun r : Fin n => decide (r.val < m)) =
                  (List.finRange n).take m := by
              intro n m hmn
              have hsplit := (List.take_append_drop m (List.finRange n)).symm
              conv_lhs => rw [hsplit, List.filter_append]
              have h1 : ((List.finRange n).take m).filter (fun r : Fin n => decide (r.val < m)) =
                  (List.finRange n).take m := by
                rw [List.filter_eq_self]
                intro r hr
                rw [List.mem_iff_getElem] at hr
                rcases hr with ⟨i, hi, rfl⟩
                simp only [List.length_take, List.length_finRange, Nat.min_eq_left hmn] at hi
                simp [hi]
              have h2 : ((List.finRange n).drop m).filter (fun r : Fin n => decide (r.val < m)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro r hr
                rw [List.mem_iff_getElem] at hr
                rcases hr with ⟨i, hi, rfl⟩
                simp
              rw [h1, h2, List.append_nil]
            exact hgen (K_hh ex) r₀.val r₀.isLt.le
          have htake_k1 : hhTake (k + 1) = (List.finRange (K_hh ex)).take (r₀.val + 1) := by
            unfold hhTake
            have hfilt : (List.finRange (K_hh ex)).filter
                (fun r => decide (((hhSteps ex)[r.val]'r.isLt).val < k + 1)) =
                (List.finRange (K_hh ex)).filter (fun r => decide (r.val < r₀.val + 1)) := by
              congr 1; funext r; exact decide_eq_decide.mpr ((hle_iff r).trans Nat.lt_succ_iff.symm)
            rw [hfilt]
            have hgen : ∀ (n m : ℕ), m ≤ n →
                (List.finRange n).filter (fun r : Fin n => decide (r.val < m)) =
                  (List.finRange n).take m := by
              intro n m hmn
              have hsplit := (List.take_append_drop m (List.finRange n)).symm
              conv_lhs => rw [hsplit, List.filter_append]
              have h1 : ((List.finRange n).take m).filter (fun r : Fin n => decide (r.val < m)) =
                  (List.finRange n).take m := by
                rw [List.filter_eq_self]; intro r hr
                rw [List.mem_iff_getElem] at hr; rcases hr with ⟨i, hi, rfl⟩
                simp only [List.length_take, List.length_finRange, Nat.min_eq_left hmn] at hi; simp [hi]
              have h2 : ((List.finRange n).drop m).filter (fun r : Fin n => decide (r.val < m)) = [] := by
                rw [List.filter_eq_nil_iff]; intro r hr
                rw [List.mem_iff_getElem] at hr; rcases hr with ⟨i, hi, rfl⟩; simp
              rw [h1, h2, List.append_nil]
            exact hgen (K_hh ex) (r₀.val + 1) r₀.isLt
          rw [htake_k, htake_k1]
          apply List.ext_getElem
          · simp [Nat.min_eq_left r₀.isLt, Nat.min_eq_left r₀.isLt.le]
          · intro i hi1 hi2
            simp only [List.getElem_take, List.getElem_finRange]
            by_cases hir : i < r₀.val
            · rw [List.getElem_append_left (by simp [Nat.min_eq_left r₀.isLt.le]; exact hir)]
              simp
            · have hieq : i = r₀.val := by
                simp only [List.length_take, List.length_finRange, Nat.min_eq_left r₀.isLt] at hi1; omega
              subst hieq
              rw [List.getElem_append_right (by simp [Nat.min_eq_left r₀.isLt.le])]
              simp [Nat.min_eq_left r₀.isLt.le, r₀]
        have hprod_step : hhProd (k + 1) =
            (if ω_hh r₀ then Equiv.swap (hhEdge ex hval r₀).1 (hhEdge ex hval r₀).2 else 1) *
              hhProd k := by
          unfold hhProd
          rw [htake_eq, List.reverse_append, List.reverse_singleton, List.map_append,
            List.map_singleton, List.prod_append, List.prod_singleton]
        rw [hbit, hprod_step]
        simp only [forcedStep, hrev, one_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_one,
          Function.comp_apply, id_eq]
        cases hω : ω_hh r₀
        · simp
        · simp only [↓reduceIte]
          -- Conjugate swap by `cumForced ex k`!
          set y : H0 ex := hhProd k x
          have he1 : (hhEdge ex hval r₀).1.1 = (cumForced ex k)⁻¹ (stepEdges d l N ⟨k, hlt⟩).1 := by
            simp only [hhEdge, hr₀_eq]
          have he2 : (hhEdge ex hval r₀).2.1 = (cumForced ex k)⁻¹ (stepEdges d l N ⟨k, hlt⟩).2 := by
            simp only [hhEdge, hr₀_eq]
          by_cases hy1 : y = (hhEdge ex hval r₀).1
          · rw [hy1, Equiv.swap_apply_left, he1, he2]
            simp [Equiv.swap_apply_left]
          · by_cases hy2 : y = (hhEdge ex hval r₀).2
            · rw [hy2, Equiv.swap_apply_right, he1, he2]
              simp [Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
              have hne1 : cumForced ex k y.1 ≠ (stepEdges d l N ⟨k, hlt⟩).1 := by
                intro h; apply hy1; apply Subtype.ext; rw [he1, ← h]; simp
              have hne2 : cumForced ex k y.1 ≠ (stepEdges d l N ⟨k, hlt⟩).2 := by
                intro h; apply hy2; apply Subtype.ext; rw [he2, ← h]; simp
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  refine ⟨hblk, fun x => ?_⟩
  rw [hhole M le_rfl x]
  have htake_full : hhTake M = List.finRange (K_hh ex) := by
    unfold hhTake
    rw [List.filter_eq_self]
    intro r _
    exact decide_eq_true ((hhSteps ex)[r.val]'r.isLt).isLt
  have hprod_full : hhProd M =
      swapPerm (fun _ : Fin (K_hh ex + 1) => (1 : Equiv.Perm (H0 ex))) (hhEdge ex hval) ω_hh := by
    rw [swapPerm_one_eq_listProd]
    simp [hhProd, htake_full]
  rw [hprod_full]
  unfold holePerm gSep
  rw [swapPerm_gSep_eq (gFinal ex hval)]
  rfl

/-- Master fiber factorization theorem for finite discrete-time exposure:
summing `jointWeight * F (restrictPermH0 ...)` over all `(ω, ξ)` realizing valid exposure `ex`
equals `expFixedWeight ex p q * ∑ ω_hh, bernProdWeight p ω_hh * det (1 - D_T * permMat (holePerm)) * F (holePerm)`. -/
theorem exposure_fiber_sum (d l N : ℕ) (T : Finset (X d l)) (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p q : ℝ)
    (F : Equiv.Perm (H0 ex) → ℝ) :
    let T_H := hardPinsInH0 T ex
    let D_T : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun x => if x ∈ T_H then 0 else 1 - q)
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if h : extractExposure d l N T cfg.1 cfg.2 = ex then
          jointWeight d l N p q cfg *
            F (restrictPermH0 ex (permOf d l N cfg.1) (by
              intro x
              have hB := (expBlocked_extractExposure_eq d l N T cfg.1 cfg.2 (M_steps d l N) le_rfl).2
              rw [h, hval.2.1, partStepPerm_full] at hB
              rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
              constructor
              · intro hnot hxB
                apply hnot
                rw [hB]
                exact mem_image_of_mem _ hxB
              · intro hnot hσxB
                apply hnot
                rw [hB] at hσxB
                rcases mem_image.mp hσxB with ⟨y, hyB, heq⟩
                exact ((permOf d l N cfg.1).injective heq) ▸ hyB))
        else 0) =
      expFixedWeight ex p q *
        ∑ ω_hh : Fin (K_hh ex) → Bool,
          bernProdWeight (fun _ => p) ω_hh *
            (1 - D_T * permMat (holePerm ex hval ω_hh)).det *
            F (holePerm ex hval ω_hh) := by
  intro T_H D_T
  -- Construct bijection between `{cfg | extractExposure cfg = ex}` and
  -- `{(ω_hh, ξ_H) | every cycle of holePerm ω_hh disjoint from T_H has some ξ_H x = true}`!
  let fiberEquiv_to (ω_hh : Fin (K_hh ex) → Bool) (ξ_H : H0 ex → Bool) :
      SwitchCfg d l N × SoftCfg d l :=
    ((flatCfg d l N).symm (fillBits ex ω_hh), fillSoft ex ξ_H)
  -- Characterize when `extractExposure (fiberEquiv_to ω_hh ξ_H) = ex`!
  have hrealize_iff : ∀ (ω_hh : Fin (K_hh ex) → Bool) (ξ_H : H0 ex → Bool),
      extractExposure d l N T ((flatCfg d l N).symm (fillBits ex ω_hh)) (fillSoft ex ξ_H) = ex ↔
        ∀ C ∈ (permCycles (holePerm ex hval ω_hh)).filter (fun C => Disjoint C T_H),
          ∃ x ∈ C, ξ_H x = true := by
    intro ω_hh ξ_H
    let ω := (flatCfg d l N).symm (fillBits ex ω_hh)
    let ξ := fillSoft ex ξ_H
    have hflat : flatCfg d l N ω = fillBits ex ω_hh := Equiv.apply_symm_apply _ _
    obtain ⟨hblk, hhole⟩ := partStepPerm_fillBits_spec ex hval ω_hh
    have hperm_blk : ∀ x ∈ ex.blocked0, permOf d l N ω x = cumForced ex (M_steps d l N) x := by
      intro x hx; rw [← partStepPerm_full, hflat]; exact hblk (M_steps d l N) le_rfl x hx
    have hperm_hole : ∀ x : H0 ex, permOf d l N ω x.1 = (holePerm ex hval ω_hh x).1 := by
      intro x; rw [← partStepPerm_full, hflat]; exact hhole x
    have hiter_hole : ∀ (k : ℕ) (x : H0 ex),
        (permOf d l N ω : X d l → X d l)^[k] x.1 = ((holePerm ex hval ω_hh : H0 ex → H0 ex)^[k] x).1 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x, hperm_hole]
    have hcyc_hole : ∀ x : H0 ex,
        cycleFinset (permOf d l N ω) x.1 = (cycleFinset (holePerm ex hval ω_hh) x).image Subtype.val := by
      intro x; ext y
      rw [mem_cycleFinset_iff_exists_iterate, mem_image]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(holePerm ex hval ω_hh : H0 ex → H0 ex)^[k] x,
          (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨k, rfl⟩, (hiter_hole k x).symm⟩
      · rintro ⟨z, hz, rfl⟩
        rcases (mem_cycleFinset_iff_exists_iterate _ _ _).mp hz with ⟨k, rfl⟩
        exact ⟨k, hiter_hole k x⟩
    have hcyc_blk : ∀ x ∈ ex.blocked0, cycleFinset (permOf d l N ω) x ⊆ ex.blocked0 := by
      intro x hx y hy
      rcases (mem_cycleFinset_iff_exists_iterate _ _ _).mp hy with ⟨k, rfl⟩
      clear hy
      induction k with
      | zero => exact hx
      | succ n ih =>
        rw [Function.iterate_succ_apply', hperm_blk _ ih]
        have : cumForced ex (M_steps d l N) ((permOf d l N ω : X d l → X d l)^[n] x) ∈
            expBlocked ex (M_steps d l N) := (cumForced_mem_expBlocked_iff _ _ _).mpr ih
        rwa [hval.2.1] at this
    have hblk_sub : ex.blocked0 ⊆ (extractExposure d l N T ω ξ).blocked0 := by
      intro x hx
      simp only [extractExposure, mem_filter, mem_univ, true_and]
      have hsub := hcyc_blk x hx
      refine ⟨Disjoint.mono_left hsub hval.1, fun y hy => ?_⟩
      have hyB : y ∈ ex.blocked0 := hsub hy
      have hyNotH : y ∉ expHoles ex 0 := by rw [mem_expHoles_iff, expBlocked_zero]; exact not_not.mpr hyB
      simp [ξ, fillSoft, hyNotH]
    have hrev_of_blk : (extractExposure d l N T ω ξ).blocked0 = ex.blocked0 →
        extractExposure d l N T ω ξ = ex := by
      intro hbeq
      cases ex with
      | mk B₀ rev =>
        dsimp only at hbeq
        unfold extractExposure
        dsimp only
        rw [Exposure.mk.injEq]
        refine ⟨hbeq, ?_⟩
        funext m
        have hBm : B₀.image (partStepPerm d l N (flatCfg d l N ω) m.val) = expBlocked ⟨B₀, rev⟩ m.val := by
          unfold expBlocked; ext z; simp only [mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hflat, hblk m.val m.isLt.le x hx]⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hflat, hblk m.val m.isLt.le x hx]⟩
        have hB₀_eq : univ.filter (fun x => Disjoint (cycleFinset (permOf d l N ω) x) T ∧
            ∀ y ∈ cycleFinset (permOf d l N ω) x, ξ y = false) = B₀ := hbeq
        rw [hB₀_eq, hBm]
        cases hrm : rev m with
        | none =>
          have hboth := (hval.2.2 m).mp hrm
          have hnot : ¬ ((stepEdges d l N m).1 ∈ expBlocked ⟨B₀, rev⟩ m.val ∨
              (stepEdges d l N m).2 ∈ expBlocked ⟨B₀, rev⟩ m.val) := by
            push Not; exact hboth
          rw [if_neg hnot]
        | some b =>
          have htouch : (stepEdges d l N m).1 ∈ expBlocked ⟨B₀, rev⟩ m.val ∨
              (stepEdges d l N m).2 ∈ expBlocked ⟨B₀, rev⟩ m.val := by
            by_contra hnot; push Not at hnot
            have hnone := (hval.2.2 m).mpr hnot
            dsimp only at hnone
            rw [hrm] at hnone; cases hnone
          rw [if_pos htouch, hflat]
          simp [fillBits, hrm]
    constructor
    · intro hex_eq C hC
      rw [mem_filter] at hC
      obtain ⟨x, hxC⟩ := permCycles_nonempty _ hC.1
      have hCeq : cycleFinset (holePerm ex hval ω_hh) x = C := by
        rcases mem_image.mp hC.1 with ⟨r, _, rfl⟩
        exact cycleFinset_eq_of_mem _ hxC
      by_contra hno
      push Not at hno
      have hallf : ∀ z ∈ C, ξ_H z = false := fun z hz => by
        cases h : ξ_H z with | false => rfl | true => exact absurd h (hno z hz)
      have hx_in : x.1 ∈ (extractExposure d l N T ω ξ).blocked0 := by
        simp only [extractExposure, mem_filter, mem_univ, true_and]
        rw [hcyc_hole x, hCeq]
        refine ⟨?_, ?_⟩
        · rw [disjoint_left]
          intro y hy hyT
          rcases mem_image.mp hy with ⟨z, hzC, rfl⟩
          exact disjoint_left.mp hC.2 hzC (mem_filter.mpr ⟨mem_univ z, hyT⟩)
        · intro y hy
          rcases mem_image.mp hy with ⟨z, hzC, rfl⟩
          simp [ξ, fillSoft, z.2, hallf z hzC]
      rw [hex_eq] at hx_in
      exact (mem_expHoles_iff ex 0 x.1).mp x.2 (by rwa [expBlocked_zero])
    · intro hall
      apply hrev_of_blk
      apply Finset.Subset.antisymm _ hblk_sub
      intro x hx
      by_contra hxnot
      have hxH : x ∈ expHoles ex 0 := (mem_expHoles_iff ex 0 x).mpr (by rwa [expBlocked_zero])
      let xH : H0 ex := ⟨x, hxH⟩
      let C := cycleFinset (holePerm ex hval ω_hh) xH
      have hspec := (mem_filter.mp hx).2
      have hdisj_TH : Disjoint C T_H := by
        rw [disjoint_left]; intro z hzC hzT
        have hzmem : z.1 ∈ cycleFinset (permOf d l N ω) x := by
          rw [show x = xH.1 from rfl, hcyc_hole xH]; exact mem_image_of_mem _ hzC
        exact disjoint_left.mp hspec.1 hzmem (mem_filter.mp hzT).2
      have hC_in : C ∈ permCycles (holePerm ex hval ω_hh) := mem_image.mpr ⟨xH, mem_univ xH, rfl⟩
      obtain ⟨z, hzC, hz_true⟩ := hall C (mem_filter.mpr ⟨hC_in, hdisj_TH⟩)
      have hzmem : z.1 ∈ cycleFinset (permOf d l N ω) x := by
        rw [show x = xH.1 from rfl, hcyc_hole xH]; exact mem_image_of_mem _ hzC
      have hzf := hspec.2 z.1 hzmem
      simp [ξ, fillSoft, z.2, hz_true] at hzf
  -- Also check: every `cfg` with `extractExposure cfg = ex` is uniquely of the form `fiberEquiv_to ω_hh ξ_H`!
  have hwt_factor : ∀ (ω_hh : Fin (K_hh ex) → Bool) (ξ_H : H0 ex → Bool),
      jointWeight d l N p q (fiberEquiv_to ω_hh ξ_H) =
        expFixedWeight ex p q * bernProdWeight (fun _ => p) ω_hh *
          ∏ x : H0 ex, if ξ_H x then q else 1 - q := by
    intro ω_hh ξ_H
    unfold jointWeight expFixedWeight bernProdWeight
    rw [bernWeight_eq_bernProdWeight]
    have hflat : flatCfg d l N ((flatCfg d l N).symm (fillBits ex ω_hh)) = fillBits ex ω_hh :=
      Equiv.apply_symm_apply _ _
    rw [hflat]
    unfold bernProdWeight
    -- Split `∏ m : Fin M` into revealed and unrevealed (`hhSteps`)
    have hprod_M : (∏ m : Fin (M_steps d l N), if fillBits ex ω_hh m then p else 1 - p) =
        (∏ m : Fin (M_steps d l N), match ex.revealed m with
          | some true => p | some false => 1 - p | none => 1) *
        (∏ r : Fin (K_hh ex), if ω_hh r then p else 1 - p) := by
      let S_none : Finset (Fin (M_steps d l N)) := univ.filter (fun m => ex.revealed m = none)
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun m => ex.revealed m = none)]
      have hpart1 : (∏ m ∈ univ.filter (fun m => ex.revealed m = none),
            if fillBits ex ω_hh m then p else 1 - p) =
          ∏ r : Fin (K_hh ex), if ω_hh r then p else 1 - p := by
        symm
        refine Finset.prod_bij (fun (r : Fin (K_hh ex)) _ => (hhSteps ex)[r.val]'r.isLt) ?_ ?_ ?_ ?_
        · intro r _
          exact mem_filter.mpr ⟨mem_univ _, (mem_hhSteps_iff ex _).mp (List.getElem_mem r.isLt)⟩
        · intro r₁ _ r₂ _ heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff (hhSteps_nodup ex)).mp heq)
        · intro m hm
          have hmem : m ∈ hhSteps ex := (mem_hhSteps_iff ex m).mpr (mem_filter.mp hm).2
          exact ⟨⟨(hhSteps ex).idxOf m, List.idxOf_lt_length_iff.mpr hmem⟩, mem_univ _,
            List.getElem_idxOf _⟩
        · intro r _
          have hmem : (hhSteps ex)[r.val]'r.isLt ∈ hhSteps ex := List.getElem_mem r.isLt
          have hnone : ex.revealed ((hhSteps ex)[r.val]'r.isLt) = none := (mem_hhSteps_iff ex _).mp hmem
          have hidx : (hhSteps ex).idxOf ((hhSteps ex)[r.val]'r.isLt) = r.val :=
            List.Nodup.idxOf_getElem (hhSteps_nodup ex) r.val r.isLt
          simp only [fillBits, hnone, hmem, ↓reduceDIte]
          have hfeq : (⟨(hhSteps ex).idxOf ((hhSteps ex)[r.val]'r.isLt),
              List.idxOf_lt_length_iff.mpr hmem⟩ : Fin (K_hh ex)) = r := Fin.ext hidx
          rw [hfeq]
      have hpart2 : (∏ m ∈ univ.filter (fun m => ¬ ex.revealed m = none),
            if fillBits ex ω_hh m then p else 1 - p) =
          ∏ m : Fin (M_steps d l N), match ex.revealed m with
            | some true => p | some false => 1 - p | none => 1 := by
        rw [← Finset.prod_subset (filter_subset (fun m : Fin (M_steps d l N) => ¬ ex.revealed m = none) univ)]
        · apply Finset.prod_congr rfl
          intro m hm
          cases hrm : ex.revealed m with
          | none => exact absurd hrm (mem_filter.mp hm).2
          | some b => cases b <;> simp [fillBits, hrm]
        · intro m _ hnot
          simp only [mem_filter, mem_univ, true_and, not_not] at hnot
          simp [hnot]
      rw [hpart1, hpart2, mul_comm]
    -- Split `softWeight` into `ex.blocked0` and `H0 ex`
    have hprod_X : softWeight d l q (fillSoft ex ξ_H) =
        (1 - q) ^ ex.blocked0.card * ∏ x : H0 ex, if ξ_H x then q else 1 - q := by
      unfold softWeight
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun x => x ∈ expHoles ex 0)]
      have h1 : (∏ x ∈ univ.filter (fun x => x ∈ expHoles ex 0), if fillSoft ex ξ_H x then q else 1 - q) =
          ∏ x : H0 ex, if ξ_H x then q else 1 - q := by
        symm
        refine Finset.prod_bij (fun (x : H0 ex) _ => x.1) ?_ ?_ ?_ ?_
        · intro x _; exact mem_filter.mpr ⟨mem_univ _, x.2⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx; exact ⟨⟨x, (mem_filter.mp hx).2⟩, mem_univ _, rfl⟩
        · intro x _; simp [fillSoft, x.2]
      have h2 : (∏ x ∈ univ.filter (fun x => x ∉ expHoles ex 0), if fillSoft ex ξ_H x then q else 1 - q) =
          (1 - q) ^ ex.blocked0.card := by
        have hfilt : univ.filter (fun x => x ∉ expHoles ex 0) = ex.blocked0 := by
          ext x; simp [mem_expHoles_iff, expBlocked_zero]
        rw [hfilt, ← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro x hx
        have hnot : x ∉ expHoles ex 0 := by rw [mem_expHoles_iff, expBlocked_zero]; exact not_not.mpr hx
        simp [fillSoft, hnot]
      rw [h1, h2, mul_comm]
    rw [hprod_M, hprod_X]
    ring
  -- Sum over `ξ_H` for each fixed `ω_hh` yields `det (1 - D_T * permMat (holePerm ex hval ω_hh))`!
  have hsum_ξ : ∀ ω_hh : Fin (K_hh ex) → Bool,
      (∑ ξ_H : H0 ex → Bool,
        if ∀ C ∈ (permCycles (holePerm ex hval ω_hh)).filter (fun C => Disjoint C T_H),
            ∃ x ∈ C, ξ_H x = true
        then ∏ x : H0 ex, if ξ_H x then q else 1 - q else 0) =
      (1 - D_T * permMat (holePerm ex hval ω_hh)).det := by
    intro ω_hh
    rw [det_one_sub_diagOutside_permMat T_H (1 - q) (holePerm ex hval ω_hh)]
    let cycs := permCycles (holePerm ex hval ω_hh)
    -- Product over disjoint cycles `C ∈ cycs` of `∑ ξ_C : C → Bool, ...`!
    -- Identify `(H0 ex → Bool)` with `∀ C : cycs, C.1 → Bool` via cycle partition!
    let cycProd : (H0 ex → Bool) → ℝ := fun ξ_H =>
      ∏ C ∈ cycs, (if Disjoint C T_H ∧ ∀ x ∈ C, ξ_H x = false then 0 else ∏ x ∈ C, if ξ_H x then q else 1 - q)
    have hmatch : ∀ ξ_H : H0 ex → Bool,
        (if ∀ C ∈ cycs.filter (fun C => Disjoint C T_H), ∃ x ∈ C, ξ_H x = true
          then ∏ x : H0 ex, if ξ_H x then q else 1 - q else 0) = cycProd ξ_H := by
      intro ξ_H
      have hbi := Finset.prod_biUnion (s := cycs) (t := id)
        (f := fun x : H0 ex => if ξ_H x then q else 1 - q)
        (fun C₁ h1 C₂ h2 hne => permCycles_disjoint _ h1 h2 hne)
      rw [permCycles_biUnion] at hbi
      by_cases hall : ∀ C ∈ cycs.filter (fun C => Disjoint C T_H), ∃ x ∈ C, ξ_H x = true
      · rw [if_pos hall, hbi]
        unfold cycProd
        apply Finset.prod_congr rfl
        intro C hC
        have hnot : ¬ (Disjoint C T_H ∧ ∀ x ∈ C, ξ_H x = false) := by
          rintro ⟨hd, hf⟩
          obtain ⟨x, hxC, hxt⟩ := hall C (mem_filter.mpr ⟨hC, hd⟩)
          rw [hf x hxC] at hxt; cases hxt
        rw [if_neg hnot]; rfl
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨C, hCf, hno⟩
        have hC := (mem_filter.mp hCf).1
        have hd := (mem_filter.mp hCf).2
        have hf : ∀ x ∈ C, ξ_H x = false := fun x hx => by
          cases h : ξ_H x with | false => rfl | true => exact absurd h (hno x hx)
        symm
        exact Finset.prod_eq_zero hC (if_pos ⟨hd, hf⟩)
    trans ∑ ξ_H : H0 ex → Bool, cycProd ξ_H
    · exact Finset.sum_congr rfl fun ξ_H _ => hmatch ξ_H
    -- Re-index `ξ_H : H0 ex → Bool` by `(C : cycs) → (C.1 → Bool)` using `Fintype.prod_sum`!
    let ePart : (H0 ex → Bool) ≃ (∀ C : cycs, C.1 → Bool) :=
      { toFun := fun ξ_H C x => ξ_H x.1
        invFun := fun f x =>
          f ⟨cycleFinset (holePerm ex hval ω_hh) x, mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩
            ⟨x, mem_cycleFinset_self _ x⟩
        left_inv := fun ξ_H => by funext x; rfl
        right_inv := fun f => by
          funext ⟨C, hC⟩ ⟨x, hxC⟩
          have hCeq : cycleFinset (holePerm ex hval ω_hh) x = C := by
            rcases mem_image.mp hC with ⟨r, _, rfl⟩
            exact cycleFinset_eq_of_mem _ hxC
          dsimp only
          have hsub : (⟨cycleFinset (holePerm ex hval ω_hh) x, mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩ : cycs) =
              ⟨C, hC⟩ := Subtype.ext hCeq
          -- Transport across `hCeq`
          clear * - hCeq
          subst hCeq
          rfl }
    rw [← Equiv.sum_comp ePart.symm]
    have hfactor : ∀ g : (∀ C : cycs, C.1 → Bool),
        cycProd (ePart.symm g) =
          ∏ C : cycs, (if Disjoint C.1 T_H ∧ ∀ x : C.1, g C x = false then 0
            else ∏ x : C.1, if g C x then q else 1 - q) := by
      intro g
      unfold cycProd
      rw [← Finset.prod_attach cycs]
      apply Finset.prod_congr rfl
      rintro ⟨C, hC⟩ _
      have hg : ∀ x : C, ePart.symm g x.1 = g ⟨C, hC⟩ x := fun x => by
        have := congrFun (congrFun (ePart.apply_symm_apply g) ⟨C, hC⟩) x
        exact this
      have hiff : (∀ x ∈ C, ePart.symm g x = false) ↔ ∀ x : C, g ⟨C, hC⟩ x = false :=
        ⟨fun h x => by rw [← hg x]; exact h x.1 x.2, fun h x hx => by rw [hg ⟨x, hx⟩]; exact h ⟨x, hx⟩⟩
      have hpr : (∏ x ∈ C, if ePart.symm g x then q else 1 - q) =
          ∏ x : C, if g ⟨C, hC⟩ x then q else 1 - q := by
        rw [← Finset.prod_attach C]
        apply Finset.prod_congr rfl; intro x _; rw [hg x]
      simp only [hiff, hpr]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun (C : cycs) (f : C.1 → Bool) =>
      if Disjoint C.1 T_H ∧ ∀ x : C.1, f x = false then 0 else ∏ x : C.1, if f x then q else 1 - q)]
    have hC_sum : ∀ C : cycs,
        (∑ f : C.1 → Bool, if Disjoint C.1 T_H ∧ ∀ x : C.1, f x = false then 0
          else ∏ x : C.1, if f x then q else 1 - q) =
        if Disjoint C.1 T_H then 1 - (1 - q) ^ C.1.card else 1 := by
      intro C
      have htot : (∑ f : C.1 → Bool, ∏ x : C.1, if f x then q else 1 - q) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : C.1) (b : Bool) => if b then q else 1 - q)]
        apply Finset.prod_eq_one; intro _ _; simp
      by_cases hd : Disjoint C.1 T_H
      · rw [if_pos hd]
        let f0 : C.1 → Bool := fun _ => false
        have hsplit : ∑ f : C.1 → Bool,
            (if Disjoint C.1 T_H ∧ ∀ x : C.1, f x = false then 0 else ∏ x : C.1, if f x then q else 1 - q) =
            (∑ f : C.1 → Bool, ∏ x : C.1, if f x then q else 1 - q) - ∏ x : C.1, if f0 x then q else 1 - q := by
          rw [← Finset.add_sum_erase _ _ (mem_univ f0), ← Finset.add_sum_erase _ (fun f => ∏ x : C.1, if f x then q else 1 - q) (mem_univ f0)]
          have hzero : (if Disjoint C.1 T_H ∧ ∀ x : C.1, f0 x = false then (0 : ℝ)
              else ∏ x : C.1, if f0 x then q else 1 - q) = 0 := if_pos ⟨hd, fun _ => rfl⟩
          have hrest : ∑ f ∈ univ.erase f0,
              (if Disjoint C.1 T_H ∧ ∀ x : C.1, f x = false then 0 else ∏ x : C.1, if f x then q else 1 - q) =
              ∑ f ∈ univ.erase f0, ∏ x : C.1, if f x then q else 1 - q := by
            apply Finset.sum_congr rfl; intro f hf
            have hne : ¬ ∀ x : C.1, f x = false := fun hall => (mem_erase.mp hf).1 (funext hall)
            rw [if_neg (fun h => hne h.2)]
          rw [hzero, zero_add, hrest]; ring
        rw [hsplit, htot]
        simp [f0]
      · rw [if_neg hd]
        trans ∑ f : C.1 → Bool, ∏ x : C.1, if f x then q else 1 - q
        · apply Finset.sum_congr rfl; intro f _; rw [if_neg (fun h => hd h.1)]
        · exact htot
    simp_rw [hC_sum]
    rw [Finset.prod_coe_sort cycs (fun C => if Disjoint C T_H then 1 - (1 - q) ^ C.card else 1),
      Finset.prod_ite, Finset.prod_const_one, mul_one]
  -- Finally biject the non-zero terms on LHS with `(ω_hh, ξ_H)`!
  trans ∑ p_pair : (Fin (K_hh ex) → Bool) × (H0 ex → Bool),
      if ∀ C ∈ (permCycles (holePerm ex hval p_pair.1)).filter (fun C => Disjoint C T_H),
          ∃ x ∈ C, p_pair.2 x = true
      then jointWeight d l N p q (fiberEquiv_to p_pair.1 p_pair.2) * F (holePerm ex hval p_pair.1)
      else 0
  · have hLHS_filt : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if h : extractExposure d l N T cfg.1 cfg.2 = ex then
          jointWeight d l N p q cfg *
            F (restrictPermH0 ex (permOf d l N cfg.1) (by
              intro x
              have hB := (expBlocked_extractExposure_eq d l N T cfg.1 cfg.2 (M_steps d l N) le_rfl).2
              rw [h, hval.2.1, partStepPerm_full] at hB
              rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
              constructor
              · intro hnot hxB
                apply hnot
                rw [hB]
                exact mem_image_of_mem _ hxB
              · intro hnot hσxB
                apply hnot
                rw [hB] at hσxB
                rcases mem_image.mp hσxB with ⟨y, hyB, heq⟩
                exact ((permOf d l N cfg.1).injective heq) ▸ hyB))
        else 0) =
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          extractExposure d l N T cfg.1 cfg.2 = ex),
        if h : extractExposure d l N T cfg.1 cfg.2 = ex then
          jointWeight d l N p q cfg *
            F (restrictPermH0 ex (permOf d l N cfg.1) (by
              intro x
              have hB := (expBlocked_extractExposure_eq d l N T cfg.1 cfg.2 (M_steps d l N) le_rfl).2
              rw [h, hval.2.1, partStepPerm_full] at hB
              rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
              constructor
              · intro hnot hxB
                apply hnot
                rw [hB]
                exact mem_image_of_mem _ hxB
              · intro hnot hσxB
                apply hnot
                rw [hB] at hσxB
                rcases mem_image.mp hσxB with ⟨y, hyB, heq⟩
                exact ((permOf d l N cfg.1).injective heq) ▸ hyB))
        else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro cfg _; split_ifs <;> rfl
    rw [hLHS_filt]
    rw [← Finset.sum_filter (p := fun p_pair : (Fin (K_hh ex) → Bool) × (H0 ex → Bool) =>
      ∀ C ∈ (permCycles (holePerm ex hval p_pair.1)).filter (fun C => Disjoint C T_H),
        ∃ x ∈ C, p_pair.2 x = true)]
    symm
    refine Finset.sum_bij (fun p_pair _ => fiberEquiv_to p_pair.1 p_pair.2) ?_ ?_ ?_ ?_
    · intro ⟨ω_hh, ξ_H⟩ hp
      exact mem_filter.mpr ⟨mem_univ _, (hrealize_iff ω_hh ξ_H).mpr (mem_filter.mp hp).2⟩
    · rintro ⟨ω₁, ξ₁⟩ _ ⟨ω₂, ξ₂⟩ _ heq
      have h1 : fillBits ex ω₁ = fillBits ex ω₂ :=
        (flatCfg d l N).symm.injective (congrArg Prod.fst heq)
      have h2 : fillSoft ex ξ₁ = fillSoft ex ξ₂ := congrArg Prod.snd heq
      apply Prod.ext
      · funext r
        have hm := congrFun h1 ((hhSteps ex)[r.val]'r.isLt)
        have hmem : (hhSteps ex)[r.val]'r.isLt ∈ hhSteps ex := List.getElem_mem r.isLt
        have hnone : ex.revealed ((hhSteps ex)[r.val]'r.isLt) = none := (mem_hhSteps_iff ex _).mp hmem
        have hidx : (hhSteps ex).idxOf ((hhSteps ex)[r.val]'r.isLt) = r.val :=
          List.Nodup.idxOf_getElem (hhSteps_nodup ex) r.val r.isLt
        simp only [fillBits, hnone, hmem, ↓reduceDIte] at hm
        have hfeq : (⟨(hhSteps ex).idxOf ((hhSteps ex)[r.val]'r.isLt),
            List.idxOf_lt_length_iff.mpr hmem⟩ : Fin (K_hh ex)) = r := Fin.ext hidx
        simpa [hfeq] using hm
      · funext x
        have hx := congrFun h2 x.1
        simpa [fillSoft, x.2] using hx
    · intro ⟨ω, ξ⟩ hcfg
      have hex_eq : extractExposure d l N T ω ξ = ex := (mem_filter.mp hcfg).2
      let ω_hh : Fin (K_hh ex) → Bool := fun r => flatCfg d l N ω ((hhSteps ex)[r.val]'r.isLt)
      let ξ_H : H0 ex → Bool := fun x => ξ x.1
      have hbits_eq : fillBits ex ω_hh = flatCfg d l N ω := by
        funext m
        cases hrm : ex.revealed m with
        | none =>
          have hmem : m ∈ hhSteps ex := (mem_hhSteps_iff ex m).mpr hrm
          simp only [fillBits, hrm, hmem, ↓reduceDIte, ω_hh]
          exact congrArg (flatCfg d l N ω) (List.getElem_idxOf _)
        | some b =>
          simp only [fillBits, hrm]
          have hrev := congrArg Exposure.revealed hex_eq
          have hm := congrFun hrev m
          rw [hrm] at hm
          simp only [extractExposure] at hm
          split_ifs at hm with h
          exact (Option.some.inj hm).symm
      have hsoft_eq : fillSoft ex ξ_H = ξ := by
        funext x
        by_cases hxH : x ∈ expHoles ex 0
        · simp [fillSoft, hxH, ξ_H]
        · simp only [fillSoft, hxH, ↓reduceDIte]
          have hxB : x ∈ ex.blocked0 := by
            rw [mem_expHoles_iff, expBlocked_zero, not_not] at hxH; exact hxH
          have hxB' : x ∈ (extractExposure d l N T ω ξ).blocked0 := hex_eq.symm ▸ hxB
          have hspec := (mem_filter.mp hxB').2
          exact (hspec.2 x (mem_cycleFinset_self _ x)).symm
      have hpair_eq : fiberEquiv_to ω_hh ξ_H = (ω, ξ) := by
        apply Prod.ext
        · change (flatCfg d l N).symm (fillBits ex ω_hh) = ω
          rw [hbits_eq, Equiv.symm_apply_apply]
        · exact hsoft_eq
      refine ⟨(ω_hh, ξ_H), mem_filter.mpr ⟨mem_univ _, (hrealize_iff ω_hh ξ_H).mp ?_⟩, hpair_eq⟩
      change extractExposure d l N T (fiberEquiv_to ω_hh ξ_H).1 (fiberEquiv_to ω_hh ξ_H).2 = ex
      rw [hpair_eq]
      exact hex_eq
    · rintro ⟨ω_hh, ξ_H⟩ hp
      have hex_eq := (hrealize_iff ω_hh ξ_H).mpr (mem_filter.mp hp).2
      rw [dif_pos hex_eq]
      congr 2
      apply Equiv.ext; intro x; apply Subtype.ext
      have hhole := (partStepPerm_fillBits_spec ex hval ω_hh).2 x
      have hflat : flatCfg d l N ((flatCfg d l N).symm (fillBits ex ω_hh)) = fillBits ex ω_hh :=
        Equiv.apply_symm_apply _ _
      change (holePerm ex hval ω_hh x).1 = permOf d l N ((flatCfg d l N).symm (fillBits ex ω_hh)) x.1
      rw [← partStepPerm_full, hflat]
      exact hhole.symm
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω_hh _
    have hfactor_ξ : ∀ ξ_H : H0 ex → Bool,
        (if ∀ C ∈ (permCycles (holePerm ex hval ω_hh)).filter (fun C => Disjoint C T_H),
            ∃ x ∈ C, ξ_H x = true
          then jointWeight d l N p q (fiberEquiv_to ω_hh ξ_H) * F (holePerm ex hval ω_hh) else 0) =
        expFixedWeight ex p q * bernProdWeight (fun _ => p) ω_hh * F (holePerm ex hval ω_hh) *
          (if ∀ C ∈ (permCycles (holePerm ex hval ω_hh)).filter (fun C => Disjoint C T_H),
              ∃ x ∈ C, ξ_H x = true
            then ∏ x : H0 ex, if ξ_H x then q else 1 - q else 0) := by
      intro ξ_H
      split_ifs
      · rw [hwt_factor ω_hh ξ_H]; ring
      · ring
    simp_rw [hfactor_ξ, ← Finset.mul_sum, hsum_ξ ω_hh]
    ring

theorem expProb_eq (d l N : ℕ) (T : Finset (X d l)) (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p q : ℝ) :
    let T_H := hardPinsInH0 T ex
    let D_T : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun x => if x ∈ T_H then 0 else 1 - q)
    expProb d l N p q T ex =
      expFixedWeight ex p q * (1 - D_T * expKernel ex hval p).det := by
  intro T_H D_T
  have h := exposure_fiber_sum d l N T ex hval p q (fun _ => 1)
  simp only [mul_one] at h
  have hLHS : expProb d l N p q T ex =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if _ : extractExposure d l N T cfg.1 cfg.2 = ex then jointWeight d l N p q cfg else 0 := by
    unfold expProb; apply Finset.sum_congr rfl; intro cfg _; split_ifs <;> rfl
  rw [hLHS, h]
  congr 1
  have hdet : ∀ ω_hh : Fin (K_hh ex) → Bool,
      (1 - D_T * permMat (holePerm ex hval ω_hh)).det =
        (1 + (-D_T) * swapProd (fun k => permMat (gSep ex hval k)) (hhEdge ex hval) ω_hh * 1).det := by
    intro ω_hh
    rw [swapProd_permMat]
    congr 1
    ext r c; simp [holePerm, sub_eq_add_neg]
  trans (∑ ω_hh : Fin (K_hh ex) → Bool,
      bernProdWeight (fun _ => p) ω_hh *
        (1 + (-D_T) * swapProd (fun k => permMat (gSep ex hval k)) (hhEdge ex hval) ω_hh * 1).det)
  · apply Finset.sum_congr rfl; intro ω_hh _; rw [hdet ω_hh]
  rw [expect_det_swapProd 1 (-D_T) 1 (fun k => permMat (gSep ex hval k)) (hhEdge ex hval) (fun _ => p)]
  congr 1
  ext r c; simp [expKernel, sub_eq_add_neg]

end FiberFactorization

section CorollariesEq35Eq15Eq6

/-- Section 10.3 eq (35): conditional expectation of the resolvent quadratic form `(1 - a P_π)⁻¹`
for `T = ∅` and any exposure-measurable function `f : Exposure d l N → X d l → ℝ`. -/
theorem discrete_eq35 (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : Exposure d l N → X d l → ℝ) :
    let a := 1 - q
    (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        let ex := extractExposure d l N ∅ cfg.1 cfg.2
        let hval := extractExposure_valid d l N ∅ cfg.1 cfg.2
        let σH := restrictPermH0 ex (permOf d l N cfg.1) (by
          intro x
          have hB := (expBlocked_extractExposure_eq d l N ∅ cfg.1 cfg.2 (M_steps d l N) le_rfl).2
          rw [hval.2.1, partStepPerm_full] at hB
          rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
          constructor
          · intro hnot hxB; apply hnot; rw [hB]; exact mem_image_of_mem _ hxB
          · intro hnot hσxB; apply hnot; rw [hB] at hσxB
            rcases mem_image.mp hσxB with ⟨y, hyB, heq⟩
            exact ((permOf d l N cfg.1).injective heq) ▸ hyB)
        jointWeight d l N p q cfg *
          ∑ i : H0 ex, f ex i.1 * ((1 - a • permMat σH)⁻¹ *ᵥ (fun j : H0 ex => f ex j.1)) i) =
      ∑ ex : Exposure d l N,
        if hval : isValidExposure d l N ∅ ex then
          expProb d l N p q ∅ ex *
            ∑ i : H0 ex, f ex i.1 * ((1 - a • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f ex j.1)) i
        else 0 := by
  intro a
  -- Partition the sum over `cfg` by `ex = extractExposure d l N ∅ cfg.1 cfg.2`!
  have hpart : ∀ g : SwitchCfg d l N × SoftCfg d l → ℝ,
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, g cfg =
        ∑ ex : Exposure d l N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if extractExposure d l N ∅ cfg.1 cfg.2 = ex then g cfg else 0 := by
    intro g
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro cfg _
    rw [Finset.sum_ite_eq]; simp
  rw [hpart]
  apply Finset.sum_congr rfl
  intro ex _
  by_cases hval : isValidExposure d l N ∅ ex
  · rw [dif_pos hval]
    trans (∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if h : extractExposure d l N ∅ cfg.1 cfg.2 = ex then
            jointWeight d l N p q cfg *
              ∑ i : H0 ex, f ex i.1 *
                ((1 - a • permMat (restrictPermH0 ex (permOf d l N cfg.1) (by
                  intro x
                  have hB := (expBlocked_extractExposure_eq d l N ∅ cfg.1 cfg.2 (M_steps d l N) le_rfl).2
                  rw [h, hval.2.1, partStepPerm_full] at hB
                  rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
                  constructor
                  · intro hnot hxB; apply hnot; rw [hB]; exact mem_image_of_mem _ hxB
                  · intro hnot hσxB; apply hnot; rw [hB] at hσxB
                    rcases mem_image.mp hσxB with ⟨y, hyB, heq⟩
                    exact ((permOf d l N cfg.1).injective heq) ▸ hyB)))⁻¹ *ᵥ
                  (fun j : H0 ex => f ex j.1)) i
          else 0)
    · apply Finset.sum_congr rfl; intro cfg _
      by_cases h : extractExposure d l N ∅ cfg.1 cfg.2 = ex
      · rw [if_pos h, dif_pos h]
        subst h
        rfl
      · rw [if_neg h, dif_neg h]
    have hfib := exposure_fiber_sum d l N ∅ ex hval p q (fun σH =>
      ∑ i : H0 ex, f ex i.1 * ((1 - a • permMat σH)⁻¹ *ᵥ (fun j : H0 ex => f ex j.1)) i)
    rw [hfib, expProb_eq d l N ∅ ex hval p q]
    have hD_eq : Matrix.diagonal (fun x : H0 ex => if x ∈ hardPinsInH0 ∅ ex then (0 : ℝ) else 1 - q) =
        a • (1 : Matrix (H0 ex) (H0 ex) ℝ) := by
      ext r c; simp [hardPinsInH0, Matrix.diagonal_apply, Matrix.one_apply, a]
    simp only [hD_eq, Matrix.smul_mul, Matrix.one_mul]
    rw [mul_assoc]
    congr 1
    exact condExpect_resolvent_quadForm_Q35 (gSep ex hval) (hhEdge ex hval) (fun _ => p)
      (fun _ => ⟨hp0, hp1⟩) (show 0 ≤ a by dsimp only [a]; linarith)
      (show a < 1 by dsimp only [a]; linarith) (fun j : H0 ex => f ex j.1)
  · rw [dif_neg hval]
    apply Finset.sum_eq_zero
    intro cfg _
    rw [if_neg (fun (heq : extractExposure d l N ∅ cfg.1 cfg.2 = ex) =>
      hval (heq ▸ extractExposure_valid d l N ∅ cfg.1 cfg.2))]

/-- Section 15.1 single-pin hitting probability formula:
For `T = {x}`, `sHit i x = E_exp [f_ex(i)]` where `f_ex = (1 - D_{x} * expKernel)⁻¹ *ᵥ 1_x` on `H0 ex`
and `0` on `ex.blocked0`. -/
theorem discrete_singlePin_Q15_1 (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (x i : X d l) :
    sHit d l N p q i x =
      ∑ ex : Exposure d l N,
        if hval : isValidExposure d l N {x} ex then
          expProb d l N p q {x} ex *
            if hi : i ∈ expHoles ex 0 then
              let D : Matrix (H0 ex) (H0 ex) ℝ :=
                Matrix.diagonal (fun y : H0 ex => if y.1 = x then 0 else 1 - q)
              ((1 - D * expKernel ex hval p)⁻¹ *ᵥ (fun y : H0 ex => if y.1 = x then 1 else 0)) ⟨i, hi⟩
            else 0
        else 0 := by
  -- Rewrite `sHit` as expectation over `jointWeight` (summing out `ξ`), then partition by `ex`!
  have hs_joint : sHit d l N p q i x =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * hitWeightTo (permOf d l N cfg.1) {x} (1 - q) i := by
    rw [Fintype.sum_prod_type]
    unfold sHit
    apply Finset.sum_congr rfl; intro ω _
    simp only [jointWeight, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_softWeight_eq_one,
      one_mul]
  rw [hs_joint]
  have hpart : ∀ g : SwitchCfg d l N × SoftCfg d l → ℝ,
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, g cfg =
        ∑ ex : Exposure d l N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if extractExposure d l N {x} cfg.1 cfg.2 = ex then g cfg else 0 := by
    intro g; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro cfg _; rw [Finset.sum_ite_eq]; simp
  rw [hpart]
  apply Finset.sum_congr rfl
  intro ex _
  by_cases hval : isValidExposure d l N {x} ex
  · rw [dif_pos hval]
    have hxH : x ∈ expHoles ex 0 := by
      rw [mem_expHoles_iff, expBlocked_zero]
      exact fun hxB => disjoint_left.mp hval.1 hxB (mem_singleton_self x)
    let xH : H0 ex := ⟨x, hxH⟩
    by_cases hi : i ∈ expHoles ex 0
    · rw [dif_pos hi]
      let iH : H0 ex := ⟨i, hi⟩
      have hrew : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if extractExposure d l N {x} cfg.1 cfg.2 = ex then
              jointWeight d l N p q cfg * hitWeightTo (permOf d l N cfg.1) {x} (1 - q) i
            else 0) =
          ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if h : extractExposure d l N {x} cfg.1 cfg.2 = ex then
              jointWeight d l N p q cfg *
                hitWeightTo (restrictPermH0 ex (permOf d l N cfg.1) (by
                  intro z
                  have hB := (expBlocked_extractExposure_eq d l N {x} cfg.1 cfg.2 (M_steps d l N) le_rfl).2
                  rw [h, hval.2.1, partStepPerm_full] at hB
                  rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
                  constructor
                  · intro hnot hzB; apply hnot; rw [hB]; exact mem_image_of_mem _ hzB
                  · intro hnot hσzB; apply hnot; rw [hB] at hσzB
                    rcases mem_image.mp hσzB with ⟨y, hyB, heq⟩
                    exact ((permOf d l N cfg.1).injective heq) ▸ hyB)) {xH} (1 - q) iH
            else 0 := by
        apply Finset.sum_congr rfl; intro cfg _
        by_cases h : extractExposure d l N {x} cfg.1 cfg.2 = ex
        · rw [if_pos h, dif_pos h]
          congr 1
          -- `hitWeightTo σ {x} a i = hitWeightTo σ|_H0 {xH} a iH` because iterates of `iH` stay in `H0`!
          let σ := permOf d l N cfg.1
          have hpres : ∀ z : X d l, σ z ∈ expHoles ex 0 ↔ z ∈ expHoles ex 0 := by
            intro z
            have hB := (expBlocked_extractExposure_eq d l N {x} cfg.1 cfg.2 (M_steps d l N) le_rfl).2
            rw [h, hval.2.1, partStepPerm_full] at hB
            rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
            constructor
            · intro hnot hzB; apply hnot; rw [hB]; exact mem_image_of_mem _ hzB
            · intro hnot hσzB; apply hnot; rw [hB] at hσzB
              rcases mem_image.mp hσzB with ⟨y, hyB, heq⟩
              exact (σ.injective heq) ▸ hyB
          have hiter : ∀ k : ℕ, ((restrictPermH0 ex σ hpres : H0 ex → H0 ex)^[k] iH).1 =
              (σ : X d l → X d l)^[k] i := by
            intro k; induction k with | zero => rfl | succ n ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg σ ih
          have hiff : ∀ k : ℕ,
              (restrictPermH0 ex σ hpres : H0 ex → H0 ex)^[k] iH ∈ ({xH} : Finset (H0 ex)) ↔
                (σ : X d l → X d l)^[k] i ∈ ({x} : Finset (X d l)) := by
            intro k; simp only [mem_singleton, Subtype.ext_iff, hiter k]; rfl
          unfold hitWeightTo hitStepsTo
          have hex_iff : (∃ k : ℕ, (restrictPermH0 ex σ hpres : H0 ex → H0 ex)^[k] iH ∈ ({xH} : Finset (H0 ex))) ↔
              (∃ k : ℕ, (σ : X d l → X d l)^[k] i ∈ ({x} : Finset (X d l))) := exists_congr hiff
          by_cases hex : ∃ k : ℕ, (σ : X d l → X d l)^[k] i ∈ ({x} : Finset (X d l))
          · rw [if_pos hex, if_pos (hex_iff.mpr hex), dif_pos hex, dif_pos (hex_iff.mpr hex)]
            congr 1
            exact le_antisymm
              (Nat.find_min' hex ((hiff _).mp (Nat.find_spec (hex_iff.mpr hex))))
              (Nat.find_min' (hex_iff.mpr hex) ((hiff _).mpr (Nat.find_spec hex)))
          · rw [if_neg hex, if_neg (fun h => hex (hex_iff.mp h))]
        · rw [if_neg h, dif_neg h]
      rw [hrew, exposure_fiber_sum d l N {x} ex hval p q (fun σH => hitWeightTo σH {xH} (1 - q) iH),
        expProb_eq d l N {x} ex hval p q]
      have hxeq_iff : ∀ y : H0 ex, y.1 = x ↔ y = xH := fun y =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have hD_eq : Matrix.diagonal (fun y : H0 ex => if y ∈ hardPinsInH0 {x} ex then (0 : ℝ) else 1 - q) =
          Matrix.diagonal (fun y : H0 ex => if y = xH then (0 : ℝ) else 1 - q) := by
        ext r c; simp [hardPinsInH0, hxeq_iff]
      have hD_eq2 : Matrix.diagonal (fun y : H0 ex => if y.1 = x then (0 : ℝ) else 1 - q) =
          Matrix.diagonal (fun y : H0 ex => if y = xH then (0 : ℝ) else 1 - q) := by
        ext r c; simp [hxeq_iff]
      have hvec_eq : (fun y : H0 ex => if y.1 = x then (1 : ℝ) else 0) =
          (fun y : H0 ex => if y = xH then (1 : ℝ) else 0) := by
        funext y; simp [hxeq_iff]
      rw [hD_eq, hD_eq2, hvec_eq, mul_assoc]
      congr 1
      exact condExpect_singlePinHit_Q15_1 (gSep ex hval) (hhEdge ex hval) (fun _ => p)
        (fun _ => ⟨hp0, hp1⟩) (by linarith) (by linarith) xH iH
    · -- `i ∈ ex.blocked0`: then `i` is in a cycle disjoint from `{x}`, so `hitWeightTo σ {x} a i = 0`!
      rw [dif_neg hi, mul_zero]
      apply Finset.sum_eq_zero; intro cfg _
      by_cases h : extractExposure d l N {x} cfg.1 cfg.2 = ex
      · rw [if_pos h]
        have hiB : i ∈ (extractExposure d l N {x} cfg.1 cfg.2).blocked0 := by
          rw [h]; rw [mem_expHoles_iff, expBlocked_zero, not_not] at hi; exact hi
        have hdisj : Disjoint (cycleFinset (permOf d l N cfg.1) i) {x} := (mem_filter.mp hiB).2.1
        have hno : ¬ ∃ k : ℕ, (permOf d l N cfg.1 : X d l → X d l)^[k] i ∈ ({x} : Finset (X d l)) := by
          rintro ⟨k, hk⟩
          rw [mem_singleton] at hk
          exact disjoint_left.mp hdisj ((mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨k, hk⟩)
            (mem_singleton_self x)
        unfold hitWeightTo
        rw [if_neg hno, mul_zero]
      · rw [if_neg h]
  · rw [dif_neg hval]
    apply Finset.sum_eq_zero; intro cfg _
    rw [if_neg (fun (heq : extractExposure d l N {x} cfg.1 cfg.2 = ex) =>
      hval (heq ▸ extractExposure_valid d l N {x} cfg.1 cfg.2))]

/-- Section 2 eq (6) on the `N`-slice discrete torus switch network:
`∑ i ∈ T, E[a ^ returnTimeTo (permOf ω) T i]` equals the exposure-averaged Dirichlet expression! -/
theorem discrete_eq6 (d l N : ℕ) (T : Finset (X d l)) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let a := 1 - q
    (∑ i ∈ T, ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * a ^ returnTimeTo (permOf d l N ω) T i) =
      ∑ ex : Exposure d l N,
        if hval : isValidExposure d l N T ex then
          let T_H := hardPinsInH0 T ex
          let M := expKernel ex hval p
          let U : Matrix (H0 ex) (H0 ex) ℝ := a • Mᵀ
          let η : H0 ex → ℝ := fun x => if x ∈ T_H then 1 else 0
          let D : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun x => if x ∈ T_H then 0 else a)
          let f : H0 ex → ℝ := (1 - D * M)⁻¹ *ᵥ η
          let g : H0 ex → ℝ := fun x => f x - η x
          expProb d l N p q T ex *
            (dotProduct (U *ᵥ η) η + dotProduct ((U + Uᵀ) *ᵥ η) g - dirichletForm U g)
        else 0 := by
  intro a
  -- Rewrite LHS over `jointWeight` and partition by `ex = extractExposure T`!
  have hLHS : (∑ i ∈ T, ∑ ω : SwitchCfg d l N,
        bernWeight d l N p ω * a ^ returnTimeTo (permOf d l N ω) T i) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * ∑ i ∈ T, a ^ returnTimeTo (permOf d l N cfg.1) T i := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ω _
    calc (∑ i ∈ T, bernWeight d l N p ω * a ^ returnTimeTo (permOf d l N ω) T i)
        = bernWeight d l N p ω * ∑ i ∈ T, a ^ returnTimeTo (permOf d l N ω) T i := by
          rw [← Finset.mul_sum]
      _ = (bernWeight d l N p ω * ∑ ξ : SoftCfg d l, softWeight d l q ξ) *
            ∑ i ∈ T, a ^ returnTimeTo (permOf d l N ω) T i := by
          rw [sum_softWeight_eq_one, mul_one]
      _ = (∑ ξ : SoftCfg d l, jointWeight d l N p q (ω, ξ)) *
            ∑ i ∈ T, a ^ returnTimeTo (permOf d l N ω) T i := by
          congr 1; rw [Finset.mul_sum]; rfl
      _ = ∑ ξ : SoftCfg d l, jointWeight d l N p q (ω, ξ) *
            ∑ i ∈ T, a ^ returnTimeTo (permOf d l N ω) T i := by
          rw [Finset.sum_mul]
  rw [hLHS]
  have hpart : ∀ g : SwitchCfg d l N × SoftCfg d l → ℝ,
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, g cfg =
        ∑ ex : Exposure d l N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if extractExposure d l N T cfg.1 cfg.2 = ex then g cfg else 0 := by
    intro g; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro cfg _; rw [Finset.sum_ite_eq]; simp
  rw [hpart]
  apply Finset.sum_congr rfl
  intro ex _
  by_cases hval : isValidExposure d l N T ex
  · rw [dif_pos hval]
    let T_H := hardPinsInH0 T ex
    let M := expKernel ex hval p
    let U : Matrix (H0 ex) (H0 ex) ℝ := a • Mᵀ
    let η : H0 ex → ℝ := fun x => if x ∈ T_H then 1 else 0
    let D : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun x => if x ∈ T_H then 0 else a)
    let f : H0 ex → ℝ := (1 - D * M)⁻¹ *ᵥ η
    let g : H0 ex → ℝ := fun x => f x - η x
    have hrew : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if extractExposure d l N T cfg.1 cfg.2 = ex then
            jointWeight d l N p q cfg * ∑ i ∈ T, a ^ returnTimeTo (permOf d l N cfg.1) T i
          else 0) =
        ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if h : extractExposure d l N T cfg.1 cfg.2 = ex then
            jointWeight d l N p q cfg *
              ∑ i ∈ T_H, a ^ returnTimeTo (restrictPermH0 ex (permOf d l N cfg.1) (by
                intro z
                have hB := (expBlocked_extractExposure_eq d l N T cfg.1 cfg.2 (M_steps d l N) le_rfl).2
                rw [h, hval.2.1, partStepPerm_full] at hB
                rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
                constructor
                · intro hnot hzB; apply hnot; rw [hB]; exact mem_image_of_mem _ hzB
                · intro hnot hσzB; apply hnot; rw [hB] at hσzB
                  rcases mem_image.mp hσzB with ⟨y, hyB, heq⟩
                  exact ((permOf d l N cfg.1).injective heq) ▸ hyB)) T_H i
          else 0 := by
      apply Finset.sum_congr rfl; intro cfg _
      by_cases h : extractExposure d l N T cfg.1 cfg.2 = ex
      · rw [if_pos h, dif_pos h]
        congr 1
        let σ := permOf d l N cfg.1
        have hpres : ∀ z : X d l, σ z ∈ expHoles ex 0 ↔ z ∈ expHoles ex 0 := by
          intro z
          have hB := (expBlocked_extractExposure_eq d l N T cfg.1 cfg.2 (M_steps d l N) le_rfl).2
          rw [h, hval.2.1, partStepPerm_full] at hB
          rw [mem_expHoles_iff, mem_expHoles_iff, expBlocked_zero]
          constructor
          · intro hnot hzB; apply hnot; rw [hB]; exact mem_image_of_mem _ hzB
          · intro hnot hσzB; apply hnot; rw [hB] at hσzB
            rcases mem_image.mp hσzB with ⟨y, hyB, heq⟩
            exact (σ.injective heq) ▸ hyB
        symm
        refine Finset.sum_bij (fun (i : H0 ex) _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
        · intro i hiT
          have hiH : i ∈ expHoles ex 0 := by
            rw [mem_expHoles_iff, expBlocked_zero]
            exact fun hiB => disjoint_left.mp hval.1 hiB hiT
          exact ⟨⟨i, hiH⟩, mem_filter.mpr ⟨mem_univ _, hiT⟩, rfl⟩
        · intro i _
          have hiter : ∀ k : ℕ, ((restrictPermH0 ex σ hpres : H0 ex → H0 ex)^[k] i).1 =
              (σ : X d l → X d l)^[k] i.1 := by
            intro k; induction k with | zero => rfl | succ n ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg σ ih
          have hiff : ∀ k : ℕ,
              (0 < k ∧ (restrictPermH0 ex σ hpres : H0 ex → H0 ex)^[k] i ∈ T_H) ↔
                (0 < k ∧ (σ : X d l → X d l)^[k] i.1 ∈ T) := by
            intro k; simp only [T_H, hardPinsInH0, mem_filter, mem_univ, true_and, hiter k]
          unfold returnTimeTo
          have hex_iff : (∃ k : ℕ, 0 < k ∧ (restrictPermH0 ex σ hpres : H0 ex → H0 ex)^[k] i ∈ T_H) ↔
              (∃ k : ℕ, 0 < k ∧ (σ : X d l → X d l)^[k] i.1 ∈ T) := exists_congr hiff
          by_cases hex : ∃ k : ℕ, 0 < k ∧ (σ : X d l → X d l)^[k] i.1 ∈ T
          · rw [dif_pos hex, dif_pos (hex_iff.mpr hex)]
            congr 1
            exact le_antisymm
              (Nat.find_min' (hex_iff.mpr hex) ((hiff _).mpr (Nat.find_spec hex)))
              (Nat.find_min' hex ((hiff _).mp (Nat.find_spec (hex_iff.mpr hex))))
          · rw [dif_neg hex, dif_neg (fun h => hex (hex_iff.mp h))]
      · rw [if_neg h, dif_neg h]
    rw [hrew, exposure_fiber_sum d l N T ex hval p q (fun σH => ∑ i ∈ T_H, a ^ returnTimeTo σH T_H i),
      expProb_eq d l N T ex hval p q, mul_assoc]
    congr 1
    have ha0 : 0 ≤ a := by dsimp only [a]; linarith
    have ha1 : a < 1 := by dsimp only [a]; linarith
    have hce6 := condExpect_multiPinReturn_eq6 (gSep ex hval) (hhEdge ex hval) (fun _ => p)
      (fun _ => ⟨hp0, hp1⟩) ha0 ha1 T_H
    change (∑ ω_hh : Fin (K_hh ex) → Bool, bernProdWeight (fun _ => p) ω_hh *
        (1 - D * permMat (swapPerm (gSep ex hval) (hhEdge ex hval) ω_hh)).det *
        ∑ i ∈ T_H, a ^ returnTimeTo (swapPerm (gSep ex hval) (hhEdge ex hval) ω_hh) T_H i) = _
    rw [hce6]
    congr 1
    -- Match `∑ i ∈ T_H, ((a • M) *ᵥ f) i = dotProduct (U *ᵥ η) f` and apply `eq6_hitting_dirichlet_identities`!
    have hM0 : ∀ r c, 0 ≤ M r c := meanSwapProd_nonneg _ _ _ (fun _ => ⟨hp0, hp1⟩)
    have hMrow : ∀ r, ∑ c, M r c ≤ 1 := fun r => le_of_eq (meanSwapProd_rowSum _ _ _ r)
    have hQ0 : ∀ r c, 0 ≤ (D * M) r c := by
      intro r c; simp only [D, Matrix.diagonal_mul]; split_ifs <;> [simp; exact mul_nonneg (by linarith) (hM0 r c)]
    have hQrow : ∀ r, ∑ c, (D * M) r c ≤ a := by
      intro r; simp only [D, Matrix.diagonal_mul]; split_ifs
      · simp [show 0 ≤ a by linarith]
      · rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by linarith) (hMrow r)
    have hunit := isUnit_one_sub_of_rowSum_lt_one hQ0 hQrow ha1
    have hmul : (1 - D * M) *ᵥ f = η := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hfT : ∀ x ∈ T_H, f x = 1 := (hitting_vec_bounds T_H hM0 hMrow ha0 ha1).2
    have hfOut : ∀ x ∉ T_H, f x = (Uᵀ *ᵥ f) x := by
      intro x hx
      have h0 := congrFun hmul x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
      simp only [Pi.sub_apply, η, hx, ↓reduceIte] at h0
      have hDM : ((D * M) *ᵥ f) x = (Uᵀ *ᵥ f) x := by
        simp only [U, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mulVec, dotProduct,
          D, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hx, ↓reduceIte]
      linarith
    have heq6 := eq6_hitting_dirichlet_identities U T_H f hfT hfOut
    have hdot : ∑ i ∈ T_H, ((a • M) *ᵥ f) i = dotProduct (U *ᵥ η) f := by
      have hUη : dotProduct (U *ᵥ η) f = dotProduct η (Uᵀ *ᵥ f) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hUη]
      unfold dotProduct
      rw [← Finset.sum_subset (subset_univ T_H) (fun x _ hx => by simp [η, hx])]
      apply Finset.sum_congr rfl; intro x hx
      simp [η, hx, U, Matrix.transpose_smul, Matrix.transpose_transpose]
    change ∑ i ∈ T_H, ((a • M) *ᵥ f) i =
      dotProduct (U *ᵥ η) η + dotProduct ((U + Uᵀ) *ᵥ η) g - dirichletForm U g
    rw [hdot, heq6.1, heq6.2]
  · rw [dif_neg hval]
    apply Finset.sum_eq_zero; intro cfg _
    rw [if_neg (fun (heq : extractExposure d l N T cfg.1 cfg.2 = ex) =>
      hval (heq ▸ extractExposure_valid d l N T cfg.1 cfg.2))]

end CorollariesEq35Eq15Eq6

section PhysicalTrajectoriesAndDissipation

/-- Reversed edge list on `H0 ex` for backward propagation (`M` down to `0`). -/
noncomputable def hhEdgeRev {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (r : Fin (K_hh ex)) : H0 ex × H0 ex :=
  hhEdge ex hval r.rev

theorem hhEdgeRev_ne {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (r : Fin (K_hh ex)) :
    (hhEdgeRev ex hval r).1 ≠ (hhEdgeRev ex hval r).2 :=
  hhEdge_ne ex hval r.rev

/-- Single swap step matrix `(1 - p) 1 + p swapMat u v` acts as `swapStepOp u v p`. -/
lemma meanSwapStep_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {u v : α} (huv : u ≠ v) (p : ℝ) (Y : α → ℝ) :
    (((1 - p) • (1 : Matrix α α ℝ) + p • swapMat u v) *ᵥ Y) = swapStepOp u v p Y := by
  funext x
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, swapMat, permMat_mulVec, swapStepOp]
  by_cases hxu : x = u
  · subst hxu; simp [Equiv.swap_apply_left]
  · by_cases hxv : x = v
    · subst hxv; simp [huv.symm, Equiv.swap_apply_right]
    · simp [hxu, hxv, Equiv.swap_apply_of_ne_of_ne hxu hxv]; ring

/-- Backward `trajStep` along `hhEdgeRev` equals `expKernel *ᵥ v`! -/
theorem expKernel_mulVec_eq_trajStep {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) :
    expKernel ex hval p *ᵥ v =
      trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun x => v (gFinal ex hval x))
        (K_hh ex) le_rfl := by
  -- Prove by induction on `K` for arbitrary `edges : Fin K → α × α`!
  have hgen : ∀ {α : Type} [Fintype α] [DecidableEq α] {K : ℕ}
      (edges : Fin K → α × α) (hedges : ∀ r, (edges r).1 ≠ (edges r).2)
      (g : Equiv.Perm α) (w : α → ℝ),
      meanSwapProd (fun k : Fin (K + 1) => permMat (if k.val = K then g else 1)) edges (fun _ => p) *ᵥ w =
        trajStep (fun r : Fin K => edges r.rev) (fun _ => p) (fun _ => 1) (fun x => w (g x)) K le_rfl := by
    intro α _ _ K
    induction K with
    | zero =>
      intro edges _ g w
      funext x
      simp [meanSwapProd, trajStep, permMat_mulVec]
    | succ K' ih =>
      intro edges hedges g w
      have h0 : (0 : Fin (K' + 1 + 1)).val ≠ K' + 1 := by simp
      have hsucc : (fun k : Fin (K' + 1) => permMat (if (k.succ : Fin (K' + 1 + 1)).val = K' + 1 then g else 1)) =
          fun k : Fin (K' + 1) => permMat (if k.val = K' then g else 1) := by
        funext k; simp [Fin.val_succ]
      simp only [meanSwapProd, h0, ↓reduceIte, permMat_one, Matrix.one_mul, hsucc]
      rw [← Matrix.mulVec_mulVec, ih (fun k => edges k.succ) (fun k => hedges k.succ) g w,
        meanSwapStep_mulVec (hedges 0)]
      -- Match `trajStep` on `K' + 1`!
      have hlast : (fun r : Fin (K' + 1) => edges r.rev) ⟨K', Nat.lt_succ_self K'⟩ = edges 0 :=
        congrArg edges (Fin.ext (by simp [Fin.val_rev]))
      have hinit : ∀ (m : ℕ) (hm : m ≤ K'),
          trajStep (fun r : Fin (K' + 1) => edges r.rev) (fun _ => p) (fun _ => 1) (fun x => w (g x)) m
            (Nat.le_succ_of_le hm) =
          trajStep (fun r : Fin K' => edges r.rev.succ) (fun _ => p) (fun _ => 1) (fun x => w (g x)) m hm := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hm'
          simp only [trajStep, Equiv.Perm.coe_one, id_eq]
          rw [ihm (Nat.le_of_succ_le hm')]
          have hrev_eq : (⟨m', Nat.lt_succ_of_lt hm'⟩ : Fin (K' + 1)).rev =
              (⟨m', hm'⟩ : Fin K').rev.succ := by
            ext; simp only [Fin.val_rev, Fin.val_succ]; omega
          rw [hrev_eq]
      simp only [trajStep, Equiv.Perm.coe_one, id_eq, hlast, hinit K' le_rfl]
  exact hgen (hhEdge ex hval) (hhEdge_ne ex hval) (gFinal ex hval) v

/-- Forward `trajStep` along `hhEdge` equals `(expKernel)ᵀ *ᵥ v` (with `gFinal⁻¹` applied at the end)! -/
theorem expKernel_transpose_mulVec_eq_trajStep {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) :
    (expKernel ex hval p)ᵀ *ᵥ v =
      fun x => trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) v (K_hh ex) le_rfl
        ((gFinal ex hval)⁻¹ x) := by
  have hgen : ∀ {α : Type} [Fintype α] [DecidableEq α] {K : ℕ}
      (edges : Fin K → α × α) (hedges : ∀ r, (edges r).1 ≠ (edges r).2)
      (g : Equiv.Perm α) (w : α → ℝ),
      (meanSwapProd (fun k : Fin (K + 1) => permMat (if k.val = K then g else 1)) edges (fun _ => p))ᵀ *ᵥ w =
        fun x => trajStep edges (fun _ => p) (fun _ => 1) w K le_rfl (g⁻¹ x) := by
    intro α _ _ K
    induction K with
    | zero =>
      intro edges _ g w
      funext x
      simp only [meanSwapProd, trajStep, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        permMat, Matrix.of_apply, ↓reduceIte]
      rw [Finset.sum_eq_single (g⁻¹ x)]
      · simp
      · intro j _ hj
        have hne : g j ≠ x := fun h => hj (by rw [← h]; exact (g.symm_apply_apply j).symm)
        simp [hne]
      · intro h; exact absurd (mem_univ _) h
    | succ K' ih =>
      intro edges hedges g w
      have h0 : (0 : Fin (K' + 1 + 1)).val ≠ K' + 1 := by simp
      have hsucc : (fun k : Fin (K' + 1) => permMat (if (k.succ : Fin (K' + 1 + 1)).val = K' + 1 then g else 1)) =
          fun k : Fin (K' + 1) => permMat (if k.val = K' then g else 1) := by
        funext k; simp [Fin.val_succ]
      simp only [meanSwapProd, h0, ↓reduceIte, permMat_one, Matrix.one_mul, hsucc]
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have hsym : ((1 - p) • (1 : Matrix α α ℝ) + p • swapMat (edges 0).1 (edges 0).2)ᵀ =
          (1 - p) • 1 + p • swapMat (edges 0).1 (edges 0).2 := by
        ext r c
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          swapMat, permMat, Matrix.of_apply, smul_eq_mul]
        have hsw : (Equiv.swap (edges 0).1 (edges 0).2 c = r) ↔
            (Equiv.swap (edges 0).1 (edges 0).2 r = c) := by
          constructor <;> intro h <;> rw [← h, Equiv.swap_apply_self]
        by_cases hrc : r = c
        · subst hrc; simp
        · by_cases hs : Equiv.swap (edges 0).1 (edges 0).2 r = c
          · rw [if_neg (Ne.symm hrc), if_neg hrc, if_pos (hsw.mpr hs), if_pos hs]
          · rw [if_neg (Ne.symm hrc), if_neg hrc, if_neg (fun h => hs (hsw.mp h)), if_neg hs]
      rw [hsym, meanSwapStep_mulVec (hedges 0), ih (fun k => edges k.succ) (fun k => hedges k.succ) g]
      -- Show `trajStep (edges ∘ succ) (swapStepOp (edges 0) w) K' = trajStep edges w (K' + 1)`
      have hshift : ∀ (m : ℕ) (hm : m ≤ K'),
          trajStep (fun k : Fin K' => edges k.succ) (fun _ => p) (fun _ => 1)
            (swapStepOp (edges 0).1 (edges 0).2 p w) m hm =
          trajStep edges (fun _ => p) (fun _ => 1) w (m + 1) (Nat.succ_le_succ hm) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hm'
          simp only [trajStep, Equiv.Perm.coe_one, id_eq]
          rw [ihm (Nat.le_of_succ_le hm')]
          rfl
      funext x
      rw [hshift K' le_rfl]
  exact hgen (hhEdge ex hval) (hhEdge_ne ex hval) (gFinal ex hval) v

/-- Physical-time backward trajectory on `X d l` from step `M` down to `0`, starting at `v` on `H0 ex`
(extended by `0` on blocked vertices). At step `m` (`0 ≤ m ≤ M`), `physTrajBwd ex hval p v m` is the
potential at physical time `m`! -/
noncomputable def physTrajBwd {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) (m : ℕ) (x : X d l) : ℝ :=
  if hx : x ∈ expHoles ex m then
    let x0 : H0 ex := ⟨(cumForced ex m)⁻¹ x,
      (cumForced_mem_expHoles_iff ex m _).mp (by simpa using hx)⟩
    let k_after := ((List.finRange (K_hh ex)).filter (fun r => decide (m ≤ ((hhSteps ex)[r.val]'r.isLt).val))).length
    have hk : k_after ≤ K_hh ex := by
      have := List.length_filter_le (fun r : Fin (K_hh ex) => decide (m ≤ ((hhSteps ex)[r.val]'r.isLt).val))
        (List.finRange (K_hh ex))
      simpa [List.length_finRange] using this
    trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y)) k_after hk x0
  else 0

/-- Discrete-time eq (7) (backward direction) directly on `H0 ex` hole-hole steps! -/
theorem discrete_eq7_bwd {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (g : H0 ex → ℝ) :
    ∑ r : Fin (K_hh ex), p * (1 - p) *
      (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun x => g (gFinal ex hval x))
        r.val r.isLt.le (hhEdgeRev ex hval r).1 -
       trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun x => g (gFinal ex hval x))
        r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 ≤
      dirichletForm (a • expKernel ex hval p) g := by
  -- Use `eq7_discrete_period_dissipation` on `g' = g ∘ gFinal` (same L2 norm!) and `K_mat' = expKernel * permMat (gFinal⁻¹)`?
  -- Even simpler: direct telescoping from `eq7_l2_diff_identity`!
  have htele : 2 * ∑ r : Fin (K_hh ex), p * (1 - p) *
      (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun x => g (gFinal ex hval x))
        r.val r.isLt.le (hhEdgeRev ex hval r).1 -
       trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun x => g (gFinal ex hval x))
        r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 =
      (∑ x : H0 ex, (g x) ^ 2) - (∑ x : H0 ex, (expKernel ex hval p *ᵥ g) x ^ 2) := by
    have hinit : ∑ x : H0 ex, (g (gFinal ex hval x)) ^ 2 = ∑ x : H0 ex, (g x) ^ 2 :=
      l2_norm_perm_invariant (gFinal ex hval) g
    have hstep_sum : ∀ (m : ℕ) (hm : m ≤ K_hh ex),
        2 * ∑ r : Fin m, p * (1 - p) *
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun x => g (gFinal ex hval x))
            r.val (le_trans r.isLt.le hm) (hhEdgeRev ex hval ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).1 -
           trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun x => g (gFinal ex hval x))
            r.val (le_trans r.isLt.le hm) (hhEdgeRev ex hval ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).2) ^ 2 =
          (∑ x : H0 ex, (g (gFinal ex hval x)) ^ 2) -
          (∑ x : H0 ex, (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
            (fun x => g (gFinal ex hval x)) m hm x) ^ 2) := by
      intro m; induction m with
      | zero => intro _; simp [trajStep]
      | succ m' ih =>
        intro hm'
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm')]
        have hstep := l2_dissipation_swapStep (hhEdgeRev_ne ex hval ⟨m', hm'⟩) p
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
            (fun x => g (gFinal ex hval x)) m' (Nat.le_of_succ_le hm'))
        change _ + 2 * _ = _
        have htr : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
            (fun x => g (gFinal ex hval x)) (m' + 1) hm' =
            swapStepOp (hhEdgeRev ex hval ⟨m', hm'⟩).1 (hhEdgeRev ex hval ⟨m', hm'⟩).2 p
              (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
                (fun x => g (gFinal ex hval x)) m' (Nat.le_of_succ_le hm')) := rfl
        rw [htr]; linarith
    have hfull := hstep_sum (K_hh ex) le_rfl
    rw [hinit, ← expKernel_mulVec_eq_trajStep ex hval p g] at hfull
    exact hfull
  have h7 := eq7_l2_diff_identity (a • expKernel ex hval p) g
  have hsq : ∑ x : H0 ex, ((a • expKernel ex hval p) *ᵥ g) x ^ 2 =
      a ^ 2 * ∑ x : H0 ex, (expKernel ex hval p *ᵥ g) x ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    simp [Matrix.smul_mulVec]; ring
  have ha_le : a ^ 2 ≤ 1 := by nlinarith
  have hnorm_nn : 0 ≤ ∑ x : H0 ex, (expKernel ex hval p *ᵥ g) x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiff_nn : 0 ≤ ∑ x : H0 ex, (g x - ((a • expKernel ex hval p) *ᵥ g) x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [htele, h7, hsq, ha_le, hnorm_nn, hdiff_nn]

/-- Discrete-time eq (7) (forward direction) directly on `H0 ex` hole-hole steps! -/
theorem discrete_eq7_fwd {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (g : H0 ex → ℝ) :
    ∑ r : Fin (K_hh ex), p * (1 - p) *
      (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g r.val r.isLt.le (hhEdge ex hval r).1 -
       trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g r.val r.isLt.le (hhEdge ex hval r).2) ^ 2 ≤
      dirichletForm (a • (expKernel ex hval p)ᵀ) g := by
  have hK_act : (expKernel ex hval p)ᵀ *ᵥ g =
      fun x => trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g (K_hh ex) le_rfl ((gFinal ex hval)⁻¹ x) :=
    expKernel_transpose_mulVec_eq_trajStep ex hval p g
  have htele : 2 * ∑ r : Fin (K_hh ex), p * (1 - p) *
      (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g r.val r.isLt.le (hhEdge ex hval r).1 -
       trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g r.val r.isLt.le (hhEdge ex hval r).2) ^ 2 =
      (∑ x : H0 ex, (g x) ^ 2) - (∑ x : H0 ex, ((expKernel ex hval p)ᵀ *ᵥ g) x ^ 2) := by
    have hstep_sum : ∀ (m : ℕ) (hm : m ≤ K_hh ex),
        2 * ∑ r : Fin m, p * (1 - p) *
          (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g
            r.val (le_trans r.isLt.le hm) (hhEdge ex hval ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).1 -
           trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g
            r.val (le_trans r.isLt.le hm) (hhEdge ex hval ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).2) ^ 2 =
          (∑ x : H0 ex, (g x) ^ 2) -
          (∑ x : H0 ex, (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g m hm x) ^ 2) := by
      intro m; induction m with
      | zero => intro _; simp [trajStep]
      | succ m' ih =>
        intro hm'
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm')]
        have hstep := l2_dissipation_swapStep (hhEdge_ne ex hval ⟨m', hm'⟩) p
          (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g m' (Nat.le_of_succ_le hm'))
        have htr : trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g (m' + 1) hm' =
            swapStepOp (hhEdge ex hval ⟨m', hm'⟩).1 (hhEdge ex hval ⟨m', hm'⟩).2 p
              (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g m' (Nat.le_of_succ_le hm')) := rfl
        rw [htr]; linarith
    have hfull := hstep_sum (K_hh ex) le_rfl
    have hperm : ∑ x : H0 ex, ((expKernel ex hval p)ᵀ *ᵥ g) x ^ 2 =
        ∑ x : H0 ex, (trajStep (hhEdge ex hval) (fun _ => p) (fun _ => 1) g (K_hh ex) le_rfl x) ^ 2 := by
      rw [hK_act]; exact l2_norm_perm_invariant (gFinal ex hval)⁻¹ _
    rw [hperm]; exact hfull
  have h7 := eq7_l2_diff_identity (a • (expKernel ex hval p)ᵀ) g
  have hsq : ∑ x : H0 ex, ((a • (expKernel ex hval p)ᵀ) *ᵥ g) x ^ 2 =
      a ^ 2 * ∑ x : H0 ex, ((expKernel ex hval p)ᵀ *ᵥ g) x ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    simp [Matrix.smul_mulVec]; ring
  have ha_le : a ^ 2 ≤ 1 := by nlinarith
  have hnorm_nn : 0 ≤ ∑ x : H0 ex, ((expKernel ex hval p)ᵀ *ᵥ g) x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiff_nn : 0 ≤ ∑ x : H0 ex, (g x - ((a • (expKernel ex hval p)ᵀ) *ᵥ g) x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [htele, h7, hsq, ha_le, hnorm_nn, hdiff_nn]

/-- Section 15.1 eq (Q6): Discrete-time convex truncation dissipation bound `≤ h`
for single hard pin `T = {x}`! -/
theorem discrete_Q6 {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    let a := 1 - q
    let D : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun y : H0 ex => if y.1 = x then 0 else a)
    let f : H0 ex → ℝ := (1 - D * expKernel ex hval p)⁻¹ *ᵥ (fun y : H0 ex => if y.1 = x then 1 else 0)
    let vStart : H0 ex → ℝ := fun y => a * f (gFinal ex hval y)
    ∑ r : Fin (K_hh ex), p * (1 - p) *
      (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) vStart r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
       min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) vStart r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2 ≤ h := by
  intro a D f vStart
  have hper := psiTrunc_dissipation_period (hhEdgeRev ex hval) (hhEdgeRev_ne ex hval)
    (fun _ => p) (fun _ => ⟨hp0, hp1⟩) (fun _ => 1) h vStart
  have hxH : x ∈ expHoles ex 0 := by
    rw [mem_expHoles_iff, expBlocked_zero]
    exact fun hxB => disjoint_left.mp hval.1 hxB (mem_singleton_self x)
  let xH : H0 ex := ⟨x, hxH⟩
  have hM0 : ∀ r c, 0 ≤ expKernel ex hval p r c := meanSwapProd_nonneg _ _ _ (fun _ => ⟨hp0, hp1⟩)
  have hMrow : ∀ r, ∑ c, expKernel ex hval p r c ≤ 1 := fun r => le_of_eq (meanSwapProd_rowSum _ _ _ r)
  have hxeq_iff : ∀ y : H0 ex, y.1 = x ↔ y = xH := fun y =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hD_eq : D = Matrix.diagonal (fun y : H0 ex => if y ∈ ({xH} : Finset (H0 ex)) then (0 : ℝ) else a) := by
    ext r c; simp [D, hxeq_iff]
  have hη_eq : (fun y : H0 ex => if y.1 = x then (1 : ℝ) else 0) =
      (fun y : H0 ex => if y ∈ ({xH} : Finset (H0 ex)) then (1 : ℝ) else 0) := by
    funext y; simp [hxeq_iff]
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hf_bounds : (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ f xH = 1 := by
    have hb := hitting_vec_bounds ({xH} : Finset (H0 ex)) hM0 hMrow ha0 ha1
    refine ⟨fun y => ?_, ?_⟩
    · have := hb.1 y; simpa [f, hD_eq, hη_eq] using this
    · have := hb.2 xH (mem_singleton_self xH); simpa [f, hD_eq, hη_eq] using this
  have hQ0 : ∀ r c, 0 ≤ (D * expKernel ex hval p) r c := by
    intro r c; simp only [D, Matrix.diagonal_mul]; split_ifs <;> [simp; exact mul_nonneg (by linarith) (hM0 r c)]
  have hQrow : ∀ r, ∑ c, (D * expKernel ex hval p) r c ≤ a := by
    intro r; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp [show 0 ≤ a by linarith]
    · rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by linarith) (hMrow r)
  have hunit := isUnit_one_sub_of_rowSum_lt_one hQ0 hQrow (by linarith : a < 1)
  have hmul : (1 - D * expKernel ex hval p) *ᵥ f = fun y : H0 ex => if y.1 = x then 1 else 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hend_eq : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) vStart (K_hh ex) le_rfl =
      expKernel ex hval p *ᵥ (fun y => a * f y) :=
    (expKernel_mulVec_eq_trajStep ex hval p (fun y => a * f y)).symm
  have hsum_vStart : ∑ z : H0 ex, psiTrunc h (vStart z) = ∑ z : H0 ex, psiTrunc h (a * f z) :=
    Fintype.sum_equiv (gFinal ex hval) _ _ (fun _ => rfl)
  rw [hsum_vStart, hend_eq] at hper
  have hle_end : ∀ z : H0 ex, z ≠ xH → a * f z ≤ (expKernel ex hval p *ᵥ (fun y => a * f y)) z := by
    intro z hzx
    have hzx' : z.1 ≠ x := fun h => hzx (Subtype.ext h)
    have h0 := congrFun hmul z
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
    simp only [Pi.sub_apply, hzx', ↓reduceIte] at h0
    have hDz : ((D * expKernel ex hval p) *ᵥ f) z = (expKernel ex hval p *ᵥ (fun y => a * f y)) z := by
      simp only [Matrix.mulVec, dotProduct, D, Matrix.diagonal_mul, hzx', ↓reduceIte]
      apply Finset.sum_congr rfl; intro y _; ring
    have hfz : f z = (expKernel ex hval p *ᵥ (fun y => a * f y)) z := by linarith
    have hf0 := (hf_bounds.1 z).1
    nlinarith [show a ≤ 1 by linarith]
  have hve0 : 0 ≤ (expKernel ex hval p *ᵥ (fun y => a * f y)) xH := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hM0 xH y) (mul_nonneg (by linarith) (hf_bounds.1 y).1)
  have hend_le_h := psiTrunc_period_le_h hh0 hh1 xH (fun y => a * f y)
    (expKernel ex hval p *ᵥ (fun y => a * f y))
    (fun z => mul_nonneg (by linarith) (hf_bounds.1 z).1)
    (by rw [hf_bounds.2, mul_one]; linarith)
    hve0 hle_end
  exact le_trans hper hend_le_h

/-- Section 15.8 eq (Q19): exact discrete-time energy identity for `T = ∅` and `v = (1 - a P₀)⁻¹ *ᵥ f`! -/
theorem discrete_Q19 {d l N : ℕ} (ex : Exposure d l N)
    (hval : isValidExposure d l N ∅ ex) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (f : H0 ex → ℝ) :
    let a := 1 - q
    let P0 := expKernel ex hval p
    let v : H0 ex → ℝ := (1 - a • P0)⁻¹ *ᵥ f
    let wStart : H0 ex → ℝ := fun y => v (gFinal ex hval y)
    q * (∑ x : H0 ex, (v x) ^ 2) +
      (a / 2) * (∑ x : H0 ex, (v x - (P0 *ᵥ v) x) ^ 2) +
      a * ∑ r : Fin (K_hh ex), p * (1 - p) *
        (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).1 -
         trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 =
      dotProduct f v := by
  intro a P0 v wStart
  have hP0_nn : ∀ r c, 0 ≤ P0 r c := meanSwapProd_nonneg _ _ _ (fun _ => ⟨hp0, hp1⟩)
  have hP0_row : ∀ r, ∑ c, P0 r c = 1 := meanSwapProd_rowSum _ _ _
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have hunit := isUnit_one_sub_of_rowSum_lt_one (Q := a • P0) (a := a)
    (fun r c => by simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg ha0 (hP0_nn r c))
    (fun r => by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hP0_row, mul_one]
      exact le_rfl)
    ha1
  have hfv : (1 - a • P0) *ᵥ v = f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hdot : dotProduct f v = q * (∑ x : H0 ex, (v x) ^ 2) + a * dirichletForm P0 v := by
    rw [← hfv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      sub_dotProduct, smul_dotProduct, smul_eq_mul, dirichletForm_eq_sub,
      dotProduct_comm (P0 *ᵥ v) v]
    have hvv : dotProduct v v = ∑ x : H0 ex, (v x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => (sq (v x)).symm
    rw [hvv]; dsimp only [a]; ring
  have h7 := eq7_l2_diff_identity P0 v
  have htele : 2 * ∑ r : Fin (K_hh ex), p * (1 - p) *
      (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).1 -
       trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 =
      (∑ x : H0 ex, (v x) ^ 2) - (∑ x : H0 ex, (P0 *ᵥ v) x ^ 2) := by
    have hinit : ∑ x : H0 ex, (wStart x) ^ 2 = ∑ x : H0 ex, (v x) ^ 2 :=
      l2_norm_perm_invariant (gFinal ex hval) v
    have hstep_sum : ∀ (m : ℕ) (hm : m ≤ K_hh ex),
        2 * ∑ r : Fin m, p * (1 - p) *
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart
            r.val (le_trans r.isLt.le hm) (hhEdgeRev ex hval ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).1 -
           trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart
            r.val (le_trans r.isLt.le hm) (hhEdgeRev ex hval ⟨r.val, lt_of_lt_of_le r.isLt hm⟩).2) ^ 2 =
          (∑ x : H0 ex, (wStart x) ^ 2) -
          (∑ x : H0 ex, (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart m hm x) ^ 2) := by
      intro m; induction m with
      | zero => intro _; simp [trajStep]
      | succ m' ih =>
        intro hm'
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm')]
        have hstep := l2_dissipation_swapStep (hhEdgeRev_ne ex hval ⟨m', hm'⟩) p
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart m' (Nat.le_of_succ_le hm'))
        have htr : trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart (m' + 1) hm' =
            swapStepOp (hhEdgeRev ex hval ⟨m', hm'⟩).1 (hhEdgeRev ex hval ⟨m', hm'⟩).2 p
              (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart m' (Nat.le_of_succ_le hm')) := rfl
        rw [htr]; linarith
    have hfull := hstep_sum (K_hh ex) le_rfl
    rw [hinit, ← expKernel_mulVec_eq_trajStep ex hval p v] at hfull
    exact hfull
  have hmid : a * dirichletForm P0 v =
      (a / 2) * (∑ x : H0 ex, (v x - (P0 *ᵥ v) x) ^ 2) +
      a * ∑ r : Fin (K_hh ex), p * (1 - p) *
        (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).1 -
         trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 := by
    have hcomb : 2 * dirichletForm P0 v =
        (∑ x : H0 ex, (v x - (P0 *ᵥ v) x) ^ 2) +
        2 * ∑ r : Fin (K_hh ex), p * (1 - p) *
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).1 -
           trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 := by
      linarith [h7, htele]
    have hmul := congrArg (fun t => (a / 2) * t) hcomb
    linarith [hmul, show (a / 2) * (2 * dirichletForm P0 v) = a * dirichletForm P0 v by ring,
      show (a / 2) * ((∑ x : H0 ex, (v x - (P0 *ᵥ v) x) ^ 2) +
        2 * ∑ r : Fin (K_hh ex), p * (1 - p) *
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).1 -
           trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2) =
        (a / 2) * (∑ x : H0 ex, (v x - (P0 *ᵥ v) x) ^ 2) +
        a * ∑ r : Fin (K_hh ex), p * (1 - p) *
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).1 -
           trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) wStart r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 by ring]
  linarith [hdot, hmid]

end PhysicalTrajectoriesAndDissipation

end Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
