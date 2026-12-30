import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd

/-!
# Section 15.8 Part B: Discrete Clock-Gap Bounds (Q17), Walk Jump Tail, and Local Path Energy (Q20)

Proves in finite discrete `N`-slice time (`p = β / N`, pure finite sums):
1. Torus `l_infty` balls `ballX`, local edges `localEdges`, and local steps `localSteps` with
   cardinality and overlap bounds.
2. Discrete minimum slice gap `hasSmallGap` / `rhoGap` with union-bound tail `prob_rhoGap_lt_le`
   and dyadic inverse-moment bound `expect_inv_rhoGap_le` (eq (Q17)).
3. Real-walk jump count tail `prob_realWalk_jumps_ge_le` via `TreeSparsity.ordered_walk_prob_le`.
4. Local energy `locEnergy`, global sum bound via `discrete_Q19`, and discrete real-hole path
   oscillation bound `realHolePath_multiPeriod_diff_le` (eq (Q20)).
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap

open scoped BigOperators
open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd

section BallsAndLocalEdges

/-- Torus `l_infty` ball of radius `D` centered at `x : X d l`. -/
def ballX (d l : ℕ) (x : X d l) (D : ℕ) : Finset (X d l) :=
  univ.filter (fun y : X d l => torusDist d (l + 3) x y ≤ D)

theorem mem_ballX_iff (d l : ℕ) (x y : X d l) (D : ℕ) :
    y ∈ ballX d l x D ↔ torusDist d (l + 3) x y ≤ D := by
  simp [ballX]

theorem mem_ballX_comm (d l : ℕ) (x y : X d l) (D : ℕ) :
    y ∈ ballX d l x D ↔ x ∈ ballX d l y D := by
  simp only [mem_ballX_iff, torusDist_comm]

theorem ballX_mono (d l : ℕ) (x : X d l) {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    ballX d l x D₁ ⊆ ballX d l x D₂ := fun y hy =>
  (mem_ballX_iff d l x y D₂).mpr (le_trans ((mem_ballX_iff d l x y D₁).mp hy) h)

theorem card_ballX_le (d l : ℕ) (x : X d l) (D : ℕ) :
    (ballX d l x D).card ≤ (2 * D + 1) ^ d := by
  rw [← card_boxZ (d := d) 0 D]
  refine Finset.card_le_card_of_injOn (liftPt d l x) ?_ ?_
  · intro y hy
    have hle : torusDist d (l + 3) x y ≤ D := (mem_ballX_iff d l x y D).mp (Finset.mem_coe.mp hy)
    have hlinf : linfDist 0 (liftPt d l x y) ≤ D := by rwa [linfDist_zero_liftPt]
    exact Finset.mem_coe.mpr ((mem_boxZ_iff (z := (0 : ZPt d)) (y := liftPt d l x y) (r := D)).mpr hlinf)
  · intro y₁ _ y₂ _ heq
    have := congrArg (projPt d l x) heq
    rwa [projPt_liftPt, projPt_liftPt] at this

theorem torusDist_edgePair_le_one (d l : ℕ) (e : E d l) :
    torusDist d (l + 3) (edgePair d l e).1 (edgePair d l e).2 ≤ 1 := by
  rcases e with ⟨u, i⟩
  unfold torusDist zmodDist edgePair
  apply Finset.sup_le
  intro k _
  dsimp only
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte, sub_add_cancel_left]
    have hval1 : (1 : ZMod (l + 3)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
    calc min ((-1 : ZMod (l + 3)).val) ((- (-1 : ZMod (l + 3))).val)
        ≤ (- (-1 : ZMod (l + 3))).val := min_le_right _ _
      _ = 1 := by rw [neg_neg, hval1]
  · simp only [hki, ↓reduceIte, add_zero, sub_self, neg_zero, ZMod.val_zero]
    omega

theorem torusDist_stepEdges_le_one (d l N : ℕ) (m : Fin (M_steps d l N)) :
    torusDist d (l + 3) (stepEdges d l N m).1 (stepEdges d l N m).2 ≤ 1 := by
  unfold stepEdges
  exact torusDist_edgePair_le_one d l _

theorem endpoint_mem_ballX_succ {d l : ℕ} {x : X d l} {D : ℕ} {e : E d l}
    (he : (edgePair d l e).1 ∈ ballX d l x D ∨ (edgePair d l e).2 ∈ ballX d l x D) :
    (edgePair d l e).1 ∈ ballX d l x (D + 1) ∧ (edgePair d l e).2 ∈ ballX d l x (D + 1) := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have h1 := torusDist_edgePair_le_one d l e
  rcases he with h | h
  · have hd := (mem_ballX_iff d l x _ D).mp h
    refine ⟨(mem_ballX_iff _ _ _ _ _).mpr (by omega), (mem_ballX_iff _ _ _ _ _).mpr ?_⟩
    have htri := torusDist_triangle d (l + 3) x (edgePair d l e).1 (edgePair d l e).2
    omega
  · have hd := (mem_ballX_iff d l x _ D).mp h
    refine ⟨(mem_ballX_iff _ _ _ _ _).mpr ?_, (mem_ballX_iff _ _ _ _ _).mpr (by omega)⟩
    have htri := torusDist_triangle d (l + 3) x (edgePair d l e).2 (edgePair d l e).1
    rw [torusDist_comm d (l + 3) (edgePair d l e).2] at htri
    omega

/-- All edges in `E d l` with at least one endpoint in `ballX d l x D`. -/
def localEdges (d l : ℕ) (x : X d l) (D : ℕ) : Finset (E d l) :=
  univ.filter (fun e : E d l => (edgePair d l e).1 ∈ ballX d l x D ∨ (edgePair d l e).2 ∈ ballX d l x D)

theorem localEdges_mono (d l : ℕ) (x : X d l) {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    localEdges d l x D₁ ⊆ localEdges d l x D₂ := by
  intro e he
  rw [localEdges, mem_filter] at he ⊢
  exact ⟨mem_univ _, he.2.imp (fun h1 => ballX_mono d l x h h1) (fun h2 => ballX_mono d l x h h2)⟩

theorem card_localEdges_le (d l : ℕ) (x : X d l) (D : ℕ) :
    (localEdges d l x D).card ≤ 2 * d * (2 * D + 1) ^ d := by
  have hsub : localEdges d l x D ⊆
      (ballX d l x D).biUnion (fun y =>
        univ.filter (fun e : E d l => (edgePair d l e).1 = y ∨ (edgePair d l e).2 = y)) := by
    intro e he
    rcases (mem_filter.mp he).2 with h1 | h2
    · exact mem_biUnion.mpr ⟨(edgePair d l e).1, h1, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨(edgePair d l e).2, h2, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩
  calc (localEdges d l x D).card
      ≤ ((ballX d l x D).biUnion (fun y =>
          univ.filter (fun e : E d l => (edgePair d l e).1 = y ∨ (edgePair d l e).2 = y))).card :=
        card_le_card hsub
    _ ≤ ∑ y ∈ ballX d l x D,
          (univ.filter (fun e : E d l => (edgePair d l e).1 = y ∨ (edgePair d l e).2 = y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ ballX d l x D, (2 * d) := Finset.sum_le_sum fun y _ => card_edges_incident_le d l y
    _ = (ballX d l x D).card * (2 * d) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * D + 1) ^ d * (2 * d) := Nat.mul_le_mul_right _ (card_ballX_le d l x D)
    _ = 2 * d * (2 * D + 1) ^ d := by ring

/-- All chronological steps `m : Fin (M_steps d l N)` whose edge touches `ballX d l x D`. -/
noncomputable def localSteps (d l N : ℕ) (x : X d l) (D : ℕ) : Finset (Fin (M_steps d l N)) :=
  univ.filter (fun m => (stepEdges d l N m).1 ∈ ballX d l x D ∨ (stepEdges d l N m).2 ∈ ballX d l x D)

theorem card_centers_localSteps_le (d l N : ℕ) (m : Fin (M_steps d l N)) (D : ℕ) :
    (univ.filter (fun i : X d l => m ∈ localSteps d l N i D)).card ≤ 2 * (2 * D + 1) ^ d := by
  have hsub : univ.filter (fun i : X d l => m ∈ localSteps d l N i D) ⊆
      ballX d l (stepEdges d l N m).1 D ∪ ballX d l (stepEdges d l N m).2 D := by
    intro i hi
    have hm := (mem_filter.mp (mem_filter.mp hi).2).2
    rcases hm with h1 | h2
    · exact mem_union_left _ ((mem_ballX_comm d l _ _ D).mp h1)
    · exact mem_union_right _ ((mem_ballX_comm d l _ _ D).mp h2)
  calc (univ.filter (fun i : X d l => m ∈ localSteps d l N i D)).card
      ≤ (ballX d l (stepEdges d l N m).1 D ∪ ballX d l (stepEdges d l N m).2 D).card := card_le_card hsub
    _ ≤ (ballX d l (stepEdges d l N m).1 D).card + (ballX d l (stepEdges d l N m).2 D).card := card_union_le _ _
    _ ≤ (2 * D + 1) ^ d + (2 * D + 1) ^ d := add_le_add (card_ballX_le _ _ _ _) (card_ballX_le _ _ _ _)
    _ = 2 * (2 * D + 1) ^ d := by ring

end BallsAndLocalEdges

section DiscreteClockGapQ17

/-- Bad slice-gap event at scale `k` slices in `localEdges d l i D` around slice `u`:
holds if `u` is within `k` of `0` or `N`, or some local firing switch is within `k` of `0`, `N`,
or `u`, or two distinct local firing switches occur within `k` slices of each other. -/
def hasSmallGap (d l N : ℕ) (i : X d l) (D k : ℕ) (u : Fin N) (ω : SwitchCfg d l N) : Prop :=
  u.val < k ∨ N - u.val ≤ k ∨
  (∃ (t : Fin N) (j : Fin (K_edge d l)),
    sliceEdgeEquiv d l j ∈ localEdges d l i D ∧
    flatCfg d l N ω (sliceStep t j) = true ∧
    (t.val < k ∨ N - t.val ≤ k ∨ Int.natAbs ((t.val : ℤ) - (u.val : ℤ)) ≤ k)) ∨
  (∃ (t₁ : Fin N) (j₁ : Fin (K_edge d l)) (t₂ : Fin N) (j₂ : Fin (K_edge d l)),
    (t₁, j₁) ≠ (t₂, j₂) ∧
    sliceEdgeEquiv d l j₁ ∈ localEdges d l i D ∧
    sliceEdgeEquiv d l j₂ ∈ localEdges d l i D ∧
    flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
    flatCfg d l N ω (sliceStep t₂ j₂) = true ∧
    Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k)

noncomputable instance (d l N : ℕ) (i : X d l) (D k : ℕ) (u : Fin N) (ω : SwitchCfg d l N) :
    Decidable (hasSmallGap d l N i D k u ω) := Classical.dec _

theorem hasSmallGap_mono {d l N : ℕ} {i : X d l} {D k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {u : Fin N} {ω : SwitchCfg d l N} (h : hasSmallGap d l N i D k₁ u ω) :
    hasSmallGap d l N i D k₂ u ω := by
  rcases h with h1 | h2 | ⟨t, j, hj, hf, h3⟩ | ⟨t₁, j₁, t₂, j₂, hne, h1, h2, hf1, hf2, hd⟩
  · exact Or.inl (lt_of_lt_of_le h1 hk)
  · exact Or.inr (Or.inl (le_trans h2 hk))
  · refine Or.inr (Or.inr (Or.inl ⟨t, j, hj, hf, ?_⟩))
    rcases h3 with ha | hb | hc
    · exact Or.inl (lt_of_lt_of_le ha hk)
    · exact Or.inr (Or.inl (le_trans hb hk))
    · exact Or.inr (Or.inr (le_trans hc hk))
  · exact Or.inr (Or.inr (Or.inr ⟨t₁, j₁, t₂, j₂, hne, h1, h2, hf1, hf2, le_trans hd hk⟩))

private lemma prob_flatCfg_single (d l N : ℕ) {p : ℝ} (m : Fin (M_steps d l N)) :
    (∑ ω : SwitchCfg d l N, if flatCfg d l N ω m = true then bernWeight d l N p ω else 0) = p := by
  rw [← Equiv.sum_comp (flatCfg d l N).symm]
  have hrew : ∀ b : Fin (M_steps d l N) → Bool,
      (if flatCfg d l N ((flatCfg d l N).symm b) m = true
       then bernWeight d l N p ((flatCfg d l N).symm b) else 0) =
      ∏ k : Fin (M_steps d l N), if k = m then (if b k then p else 0) else (if b k then p else 1 - p) := by
    intro b
    rw [Equiv.apply_symm_apply, bernWeight_eq_bernProdWeight, Equiv.apply_symm_apply]
    unfold bernProdWeight
    by_cases hbm : b m = true
    · rw [if_pos hbm]
      apply Finset.prod_congr rfl; intro k _
      by_cases hk : k = m
      · subst hk; simp [hbm]
      · simp [hk]
    · rw [if_neg hbm]
      have hbf : b m = false := by cases h : b m <;> [rfl; exact absurd h hbm]
      symm; exact Finset.prod_eq_zero (mem_univ m) (by simp [hbf])
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (k : Fin (M_steps d l N)) (x : Bool) =>
    if k = m then (if x then p else 0) else (if x then p else 1 - p))]
  rw [← Finset.mul_prod_erase univ _ (mem_univ m)]
  have hrest : ∀ k ∈ univ.erase m,
      (∑ x : Bool, if k = m then (if x then p else 0) else (if x then p else 1 - p)) = 1 := by
    intro k hk; simp [Finset.ne_of_mem_erase hk, Fintype.sum_bool]
  rw [Finset.prod_eq_one hrest, mul_one]
  simp [Fintype.sum_bool]

private lemma prob_flatCfg_pair (d l N : ℕ) {p : ℝ} {m₁ m₂ : Fin (M_steps d l N)} (hne : m₁ ≠ m₂) :
    (∑ ω : SwitchCfg d l N,
      if flatCfg d l N ω m₁ = true ∧ flatCfg d l N ω m₂ = true then bernWeight d l N p ω else 0) = p ^ 2 := by
  rw [← Equiv.sum_comp (flatCfg d l N).symm]
  have hrew : ∀ b : Fin (M_steps d l N) → Bool,
      (if flatCfg d l N ((flatCfg d l N).symm b) m₁ = true ∧
          flatCfg d l N ((flatCfg d l N).symm b) m₂ = true
       then bernWeight d l N p ((flatCfg d l N).symm b) else 0) =
      ∏ k : Fin (M_steps d l N),
        if k = m₁ ∨ k = m₂ then (if b k then p else 0) else (if b k then p else 1 - p) := by
    intro b
    rw [Equiv.apply_symm_apply, bernWeight_eq_bernProdWeight, Equiv.apply_symm_apply]
    unfold bernProdWeight
    by_cases h12 : b m₁ = true ∧ b m₂ = true
    · rw [if_pos h12]
      apply Finset.prod_congr rfl; intro k _
      by_cases hk : k = m₁ ∨ k = m₂
      · rcases hk with rfl | rfl <;> simp [h12.1, h12.2]
      · simp [hk]
    · rw [if_neg h12]
      symm
      by_cases h1 : b m₁ = true
      · have h2f : b m₂ = false := by cases h : b m₂ <;> [rfl; exact absurd ⟨h1, h⟩ h12]
        exact Finset.prod_eq_zero (mem_univ m₂) (by simp [h2f])
      · have h1f : b m₁ = false := by cases h : b m₁ <;> [rfl; exact absurd h h1]
        exact Finset.prod_eq_zero (mem_univ m₁) (by simp [h1f])
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (k : Fin (M_steps d l N)) (x : Bool) =>
    if k = m₁ ∨ k = m₂ then (if x then p else 0) else (if x then p else 1 - p))]
  rw [← Finset.mul_prod_erase univ _ (mem_univ m₁)]
  have hm2 : m₂ ∈ univ.erase m₁ := mem_erase.mpr ⟨hne.symm, mem_univ m₂⟩
  rw [← Finset.mul_prod_erase (univ.erase m₁) _ hm2]
  have hrest : ∀ k ∈ (univ.erase m₁).erase m₂,
      (∑ x : Bool, if k = m₁ ∨ k = m₂ then (if x then p else 0) else (if x then p else 1 - p)) = 1 := by
    intro k hk
    have h2 : k ≠ m₂ := Finset.ne_of_mem_erase hk
    have h1 : k ≠ m₁ := Finset.ne_of_mem_erase (mem_of_mem_erase hk)
    simp [h1, h2, Fintype.sum_bool]
  rw [Finset.prod_eq_one hrest, mul_one]
  simp [Fintype.sum_bool, sq]

private lemma card_fin_near_le (N k : ℕ) (t₀ : Fin N) :
    (univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (t₀.val : ℤ)) ≤ k)).card ≤ 2 * k + 1 := by
  have hsub : univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (t₀.val : ℤ)) ≤ k) ⊆
      (Finset.Icc ((t₀.val : ℤ) - (k : ℤ)) ((t₀.val : ℤ) + (k : ℤ))).biUnion (fun z =>
        univ.filter (fun t : Fin N => (t.val : ℤ) = z)) := by
    intro t ht
    have hd := (mem_filter.mp ht).2
    refine mem_biUnion.mpr ⟨(t.val : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  calc (univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (t₀.val : ℤ)) ≤ k)).card
      ≤ ((Finset.Icc ((t₀.val : ℤ) - (k : ℤ)) ((t₀.val : ℤ) + (k : ℤ))).biUnion (fun z =>
          univ.filter (fun t : Fin N => (t.val : ℤ) = z))).card := card_le_card hsub
    _ ≤ ∑ z ∈ Finset.Icc ((t₀.val : ℤ) - (k : ℤ)) ((t₀.val : ℤ) + (k : ℤ)),
          (univ.filter (fun t : Fin N => (t.val : ℤ) = z)).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ Finset.Icc ((t₀.val : ℤ) - (k : ℤ)) ((t₀.val : ℤ) + (k : ℤ)), 1 := by
        apply Finset.sum_le_sum; intro z _
        rw [Finset.card_le_one]; intro a ha b hb
        exact Fin.ext (by have h1 := (mem_filter.mp ha).2; have h2 := (mem_filter.mp hb).2; omega)
    _ = (Finset.Icc ((t₀.val : ℤ) - (k : ℤ)) ((t₀.val : ℤ) + (k : ℤ))).card := by simp
    _ = 2 * k + 1 := by rw [Int.card_Icc]; omega

private lemma card_fin_bdry_le (N k : ℕ) :
    (univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k)).card ≤ 2 * k := by
  let S1 := univ.filter (fun t : Fin N => t.val < k)
  let S2 := univ.filter (fun t : Fin N => N - t.val ≤ k)
  have h1 : S1.card ≤ k := by
    rw [← Finset.card_range k]
    refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
    · intro t ht; exact Finset.mem_coe.mpr (mem_range.mpr (mem_filter.mp (Finset.mem_coe.mp ht)).2)
    · intro a _ b _ h; exact Fin.ext h
  have h2 : S2.card ≤ k := by
    rw [← Finset.card_range k]
    refine Finset.card_le_card_of_injOn (fun t : Fin N => N - 1 - t.val) ?_ ?_
    · intro t ht
      have ht' : t ∈ S2 := Finset.mem_coe.mp ht
      have hle : N - t.val ≤ k := (mem_filter.mp ht').2
      have hlt : t.val < N := t.isLt
      exact Finset.mem_coe.mpr (mem_range.mpr (by dsimp only; omega))
    · intro a _ b _ h
      dsimp only at h
      have ha : a.val < N := a.isLt
      have hb : b.val < N := b.isLt
      exact Fin.ext (by omega)
  have hsub : univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k) ⊆ S1 ∪ S2 := by
    intro t ht; rcases (mem_filter.mp ht).2 with ha | hb
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hb⟩)
  calc (univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k)).card
      ≤ (S1 ∪ S2).card := card_le_card hsub
    _ ≤ S1.card + S2.card := card_union_le S1 S2
    _ ≤ k + k := add_le_add h1 h2
    _ = 2 * k := by ring

theorem sliceStep_injective {d l N : ℕ} :
    Function.Injective (fun tj : Fin N × Fin (K_edge d l) => sliceStep tj.1 tj.2) := by
  intro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ heq
  have hp := congrArg (revProdEquiv N (K_edge d l)).symm heq
  rw [sliceStep_revProd, sliceStep_revProd] at hp
  exact Prod.ext (Fin.rev_injective (congrArg Prod.fst hp)) (Fin.rev_injective (congrArg Prod.snd hp))

/-- Union bound on the discrete slice-gap event `hasSmallGap` averaged over `(u, ω)`. -/
theorem prob_hasSmallGap_le (d l N : ℕ) (hN : 1 ≤ N) (i : X d l) (D k : ℕ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ)) :
    let p := β / (N : ℝ)
    let L : ℝ := ((localEdges d l i D).card : ℝ)
    (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      (if hasSmallGap d l N i D k u ω then bernWeight d l N p ω else 0) ≤
      ((2 * (k : ℝ) + 1) / (N : ℝ)) * (1 + L * β) ^ 2 := by
  intro p L
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := bernWeight_nonneg d l N p hp0 hp1
  let Jloc : Finset (Fin (K_edge d l)) :=
    univ.filter (fun j : Fin (K_edge d l) => sliceEdgeEquiv d l j ∈ localEdges d l i D)
  have hJcard : Jloc.card = (localEdges d l i D).card := by
    refine Finset.card_bij (fun j _ => sliceEdgeEquiv d l j)
      (fun j hj => (mem_filter.mp hj).2)
      (fun _ _ _ _ h => (sliceEdgeEquiv d l).injective h)
      (fun e he => ⟨(sliceEdgeEquiv d l).symm e, mem_filter.mpr ⟨mem_univ _, by simp [he]⟩, by simp⟩)
  have hJcardR : (Jloc.card : ℝ) = L := by dsimp only [L]; exact_mod_cast hJcard
  -- Pointwise union bound over the 4 clauses of `hasSmallGap`
  have hpt : ∀ (u : Fin N) (ω : SwitchCfg d l N),
      (if hasSmallGap d l N i D k u ω then bernWeight d l N p ω else 0) ≤
        (if u.val < k ∨ N - u.val ≤ k then bernWeight d l N p ω else 0) +
        (∑ t ∈ univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k), ∑ j ∈ Jloc,
          if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) +
        (∑ t ∈ univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (u.val : ℤ)) ≤ k), ∑ j ∈ Jloc,
          if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) +
        (∑ t₁ : Fin N, ∑ j₁ ∈ Jloc,
          ∑ t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k),
          ∑ j₂ ∈ Jloc,
            if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
               flatCfg d l N ω (sliceStep t₂ j₂) = true
            then bernWeight d l N p ω else 0) := by
    intro u ω
    let w := bernWeight d l N p ω
    have hw0 : 0 ≤ w := hw_nn ω
    let f_single : Fin N → Fin (K_edge d l) → ℝ := fun t j =>
      if flatCfg d l N ω (sliceStep t j) = true then w else 0
    have hf_s_nn : ∀ t j, 0 ≤ f_single t j := fun t j => by dsimp only [f_single]; split_ifs <;> linarith
    let f_pair : Fin N → Fin (K_edge d l) → Fin N → Fin (K_edge d l) → ℝ := fun t₁ j₁ t₂ j₂ =>
      if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
         flatCfg d l N ω (sliceStep t₂ j₂) = true then w else 0
    have hf_p_nn : ∀ t₁ j₁ t₂ j₂, 0 ≤ f_pair t₁ j₁ t₂ j₂ := fun t₁ j₁ t₂ j₂ => by
      dsimp only [f_pair]; split_ifs <;> linarith
    let T1 : ℝ := if u.val < k ∨ N - u.val ≤ k then w else 0
    let T2 : ℝ := ∑ t ∈ univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k), ∑ j ∈ Jloc, f_single t j
    let T3 : ℝ := ∑ t ∈ univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (u.val : ℤ)) ≤ k), ∑ j ∈ Jloc, f_single t j
    let T4 : ℝ := ∑ t₁ : Fin N, ∑ j₁ ∈ Jloc,
      ∑ t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k),
      ∑ j₂ ∈ Jloc, f_pair t₁ j₁ t₂ j₂
    change (if hasSmallGap d l N i D k u ω then w else 0) ≤ T1 + T2 + T3 + T4
    have hnn1 : 0 ≤ T1 := by dsimp only [T1]; split_ifs <;> linarith
    have hnn2 : 0 ≤ T2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf_s_nn _ _
    have hnn3 : 0 ≤ T3 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf_s_nn _ _
    have hnn4 : 0 ≤ T4 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf_p_nn _ _ _ _
    by_cases hgap : hasSmallGap d l N i D k u ω
    · rw [if_pos hgap]
      rcases hgap with hu1 | hu2 | ⟨t, j, hj, hf, h3⟩ | ⟨t₁, j₁, t₂, j₂, hne, hj1, hj2, hf1, hf2, hd⟩
      · have hT1 : T1 = w := if_pos (Or.inl hu1)
        linarith only [hT1, hnn2, hnn3, hnn4]
      · have hT1 : T1 = w := if_pos (Or.inr hu2)
        linarith only [hT1, hnn2, hnn3, hnn4]
      · have hjmem : j ∈ Jloc := mem_filter.mpr ⟨mem_univ _, hj⟩
        have h1 : w ≤ ∑ j' ∈ Jloc, f_single t j' := by
          have : w = f_single t j := (if_pos hf).symm
          rw [this]
          exact Finset.single_le_sum (f := fun j' => f_single t j') (fun j' _ => hf_s_nn t j') hjmem
        rcases h3 with ha | hb | hc
        · have htmem : t ∈ univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k) :=
            mem_filter.mpr ⟨mem_univ _, Or.inl ha⟩
          have h2 : ∑ j' ∈ Jloc, f_single t j' ≤ T2 :=
            Finset.single_le_sum (f := fun t' => ∑ j' ∈ Jloc, f_single t' j')
              (fun t' _ => Finset.sum_nonneg fun j' _ => hf_s_nn t' j') htmem
          linarith only [h1, h2, hnn1, hnn3, hnn4]
        · have htmem : t ∈ univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k) :=
            mem_filter.mpr ⟨mem_univ _, Or.inr hb⟩
          have h2 : ∑ j' ∈ Jloc, f_single t j' ≤ T2 :=
            Finset.single_le_sum (f := fun t' => ∑ j' ∈ Jloc, f_single t' j')
              (fun t' _ => Finset.sum_nonneg fun j' _ => hf_s_nn t' j') htmem
          linarith only [h1, h2, hnn1, hnn3, hnn4]
        · have htmem : t ∈ univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (u.val : ℤ)) ≤ k) :=
            mem_filter.mpr ⟨mem_univ _, hc⟩
          have h2 : ∑ j' ∈ Jloc, f_single t j' ≤ T3 :=
            Finset.single_le_sum (f := fun t' => ∑ j' ∈ Jloc, f_single t' j')
              (fun t' _ => Finset.sum_nonneg fun j' _ => hf_s_nn t' j') htmem
          linarith only [h1, h2, hnn1, hnn2, hnn4]
      · have hj1m : j₁ ∈ Jloc := mem_filter.mpr ⟨mem_univ _, hj1⟩
        have hj2m : j₂ ∈ Jloc := mem_filter.mpr ⟨mem_univ _, hj2⟩
        have ht2m : t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k) :=
          mem_filter.mpr ⟨mem_univ _, hd⟩
        let G3 : Fin N → Fin (K_edge d l) → Fin N → ℝ := fun t₁' j₁' t₂' =>
          ∑ j₂' ∈ Jloc, f_pair t₁' j₁' t₂' j₂'
        let G2 : Fin N → Fin (K_edge d l) → ℝ := fun t₁' j₁' =>
          ∑ t₂' ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁'.val : ℤ) - (t₂.val : ℤ)) ≤ k),
            G3 t₁' j₁' t₂'
        let G1 : Fin N → ℝ := fun t₁' => ∑ j₁' ∈ Jloc, G2 t₁' j₁'
        have hG3_nn : ∀ t₁' j₁' t₂', 0 ≤ G3 t₁' j₁' t₂' := fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => hf_p_nn _ _ _ _
        have hG2_nn : ∀ t₁' j₁', 0 ≤ G2 t₁' j₁' := fun _ _ =>
          Finset.sum_nonneg fun _ _ => hG3_nn _ _ _
        have hG1_nn : ∀ t₁', 0 ≤ G1 t₁' := fun _ => Finset.sum_nonneg fun _ _ => hG2_nn _ _
        have h1 : w ≤ G3 t₁ j₁ t₂ := by
          have : w = f_pair t₁ j₁ t₂ j₂ := (if_pos ⟨hne, hf1, hf2⟩).symm
          rw [this]
          exact Finset.single_le_sum (f := fun j₂' => f_pair t₁ j₁ t₂ j₂') (fun _ _ => hf_p_nn _ _ _ _) hj2m
        have h2 : G3 t₁ j₁ t₂ ≤ G2 t₁ j₁ :=
          Finset.single_le_sum (f := fun t₂' => G3 t₁ j₁ t₂') (fun t₂' _ => hG3_nn t₁ j₁ t₂') ht2m
        have h3 : G2 t₁ j₁ ≤ G1 t₁ :=
          Finset.single_le_sum (f := fun j₁' => G2 t₁ j₁') (fun j₁' _ => hG2_nn t₁ j₁') hj1m
        have h4 : G1 t₁ ≤ T4 :=
          Finset.single_le_sum (f := G1) (fun t₁' _ => hG1_nn t₁') (mem_univ t₁)
        have hle4 : w ≤ T4 := le_trans h1 (le_trans h2 (le_trans h3 h4))
        linarith only [hle4, hnn1, hnn2, hnn3]
    · rw [if_neg hgap]; linarith only [hnn1, hnn2, hnn3, hnn4]
  -- Sum each of the 4 terms over `u` and `ω`!
  have hT1 : (∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      if u.val < k ∨ N - u.val ≤ k then bernWeight d l N p ω else 0) ≤ 2 * (k : ℝ) := by
    have hinner : ∀ u : Fin N, (∑ ω : SwitchCfg d l N,
        if u.val < k ∨ N - u.val ≤ k then bernWeight d l N p ω else 0) =
        if u.val < k ∨ N - u.val ≤ k then (1 : ℝ) else 0 := by
      intro u; split_ifs; exact sum_bernWeight_eq_one d l N p; simp
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_fin_bdry_le N k
  have hT2 : (∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      ∑ t ∈ univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k), ∑ j ∈ Jloc,
        if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) ≤
      (N : ℝ) * (2 * (k : ℝ) * L * p) := by
    have hper_u : ∀ _u : Fin N, (∑ ω : SwitchCfg d l N,
        ∑ t ∈ univ.filter (fun t : Fin N => t.val < k ∨ N - t.val ≤ k), ∑ j ∈ Jloc,
          if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) ≤
        2 * (k : ℝ) * L * p := by
      intro _u
      rw [Finset.sum_comm]
      have hswap : ∀ t : Fin N, (∑ ω : SwitchCfg d l N, ∑ j ∈ Jloc,
          if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) = L * p := by
        intro t
        rw [Finset.sum_comm]
        simp_rw [prob_flatCfg_single d l N]
        rw [Finset.sum_const, nsmul_eq_mul, hJcardR]
      simp_rw [hswap, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_fin_bdry_le N k
    calc ∑ u : Fin N, _ ≤ ∑ _u : Fin N, (2 * (k : ℝ) * L * p) := Finset.sum_le_sum fun u _ => hper_u u
      _ = (N : ℝ) * (2 * (k : ℝ) * L * p) := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT3 : (∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      ∑ t ∈ univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (u.val : ℤ)) ≤ k), ∑ j ∈ Jloc,
        if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) ≤
      (N : ℝ) * ((2 * (k : ℝ) + 1) * L * p) := by
    have hper_u : ∀ u : Fin N, (∑ ω : SwitchCfg d l N,
        ∑ t ∈ univ.filter (fun t : Fin N => Int.natAbs ((t.val : ℤ) - (u.val : ℤ)) ≤ k), ∑ j ∈ Jloc,
          if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) ≤
        (2 * (k : ℝ) + 1) * L * p := by
      intro u
      rw [Finset.sum_comm]
      have hswap : ∀ t : Fin N, (∑ ω : SwitchCfg d l N, ∑ j ∈ Jloc,
          if flatCfg d l N ω (sliceStep t j) = true then bernWeight d l N p ω else 0) = L * p := by
        intro t; rw [Finset.sum_comm]; simp_rw [prob_flatCfg_single d l N]
        rw [Finset.sum_const, nsmul_eq_mul, hJcardR]
      simp_rw [hswap, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_fin_near_le N k u
    calc ∑ u : Fin N, _ ≤ ∑ _u : Fin N, ((2 * (k : ℝ) + 1) * L * p) := Finset.sum_le_sum fun u _ => hper_u u
      _ = (N : ℝ) * ((2 * (k : ℝ) + 1) * L * p) := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT4 : (∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      ∑ t₁ : Fin N, ∑ j₁ ∈ Jloc,
        ∑ t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k),
        ∑ j₂ ∈ Jloc,
          if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
             flatCfg d l N ω (sliceStep t₂ j₂) = true
          then bernWeight d l N p ω else 0) ≤
      (N : ℝ) * ((N : ℝ) * (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2) := by
    have hper_u : ∀ _u : Fin N, (∑ ω : SwitchCfg d l N,
        ∑ t₁ : Fin N, ∑ j₁ ∈ Jloc,
          ∑ t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k),
          ∑ j₂ ∈ Jloc,
            if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
               flatCfg d l N ω (sliceStep t₂ j₂) = true
            then bernWeight d l N p ω else 0) ≤
        (N : ℝ) * (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2 := by
      intro _u
      rw [Finset.sum_comm]
      have ht1_le : ∀ t₁ : Fin N, (∑ ω : SwitchCfg d l N, ∑ j₁ ∈ Jloc,
          ∑ t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k),
          ∑ j₂ ∈ Jloc,
            if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
               flatCfg d l N ω (sliceStep t₂ j₂) = true
            then bernWeight d l N p ω else 0) ≤ (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2 := by
        intro t₁
        rw [Finset.sum_comm]
        have hj1_le : ∀ j₁ ∈ Jloc, (∑ ω : SwitchCfg d l N,
            ∑ t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k),
            ∑ j₂ ∈ Jloc,
              if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
                 flatCfg d l N ω (sliceStep t₂ j₂) = true
              then bernWeight d l N p ω else 0) ≤ (2 * (k : ℝ) + 1) * L * p ^ 2 := by
          intro j₁ _
          rw [Finset.sum_comm]
          have ht2_le : ∀ t₂ : Fin N, (∑ ω : SwitchCfg d l N, ∑ j₂ ∈ Jloc,
              if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
                 flatCfg d l N ω (sliceStep t₂ j₂) = true
              then bernWeight d l N p ω else 0) ≤ L * p ^ 2 := by
            intro t₂
            rw [Finset.sum_comm]
            calc ∑ j₂ ∈ Jloc, ∑ ω : SwitchCfg d l N,
                  (if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
                     flatCfg d l N ω (sliceStep t₂ j₂) = true
                   then bernWeight d l N p ω else 0)
                ≤ ∑ _j₂ ∈ Jloc, p ^ 2 := by
                  apply Finset.sum_le_sum; intro j₂ _
                  by_cases hne : (t₁, j₁) ≠ (t₂, j₂)
                  · have hne_step : sliceStep t₁ j₁ ≠ sliceStep t₂ j₂ := fun heq => hne (sliceStep_injective heq)
                    have hrew : (∑ ω : SwitchCfg d l N,
                        if (t₁, j₁) ≠ (t₂, j₂) ∧ flatCfg d l N ω (sliceStep t₁ j₁) = true ∧
                           flatCfg d l N ω (sliceStep t₂ j₂) = true
                        then bernWeight d l N p ω else 0) = p ^ 2 := by
                      rw [← prob_flatCfg_pair d l N hne_step]
                      apply Finset.sum_congr rfl; intro ω _; simp [hne]
                    exact le_of_eq hrew
                  · simp [hne]; exact sq_nonneg p
              _ = L * p ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hJcardR]
          calc ∑ t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k), _
              ≤ ∑ _t₂ ∈ univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k), (L * p ^ 2) :=
                Finset.sum_le_sum fun t₂ _ => ht2_le t₂
            _ = ((univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k)).card : ℝ) * (L * p ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (k : ℝ) + 1) * (L * p ^ 2) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hnear := card_fin_near_le N k t₁
                have hcomm : univ.filter (fun t₂ : Fin N => Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) ≤ k) =
                    univ.filter (fun t₂ : Fin N => Int.natAbs ((t₂.val : ℤ) - (t₁.val : ℤ)) ≤ k) := by
                  ext t₂; simp only [mem_filter, mem_univ, true_and]
                  have : Int.natAbs ((t₁.val : ℤ) - (t₂.val : ℤ)) = Int.natAbs ((t₂.val : ℤ) - (t₁.val : ℤ)) := by
                    rw [← Int.natAbs_neg, neg_sub]
                  rw [this]
                rw [hcomm]; exact_mod_cast hnear
            _ = (2 * (k : ℝ) + 1) * L * p ^ 2 := by ring
        calc ∑ j₁ ∈ Jloc, _ ≤ ∑ _j₁ ∈ Jloc, ((2 * (k : ℝ) + 1) * L * p ^ 2) := Finset.sum_le_sum hj1_le
          _ = L * ((2 * (k : ℝ) + 1) * L * p ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul, hJcardR]
          _ = (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2 := by ring
      calc ∑ t₁ : Fin N, _ ≤ ∑ _t₁ : Fin N, ((2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2) := Finset.sum_le_sum fun t₁ _ => ht1_le t₁
        _ = (N : ℝ) * (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2 := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc ∑ u : Fin N, _ ≤ ∑ _u : Fin N, ((N : ℝ) * (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2) :=
          Finset.sum_le_sum fun u _ => hper_u u
      _ = (N : ℝ) * ((N : ℝ) * (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_all : (∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      if hasSmallGap d l N i D k u ω then bernWeight d l N p ω else 0) ≤
      2 * (k : ℝ) + (N : ℝ) * (2 * (k : ℝ) * L * p) +
      (N : ℝ) * ((2 * (k : ℝ) + 1) * L * p) +
      (N : ℝ) * ((N : ℝ) * (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2) := by
    have h1 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin N))) =>
      Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset (SwitchCfg d l N))) => hpt u ω
    refine le_trans h1 ?_
    simp_rw [Finset.sum_add_distrib]
    exact add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
  have hdiv := mul_le_mul_of_nonneg_left hsum_all (by positivity : 0 ≤ 1 / (N : ℝ))
  refine le_trans hdiv ?_
  have hp_eq : (N : ℝ) * p = β := mul_div_cancel₀ β hNpos.ne'
  have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hLβ_nn : 0 ≤ L * β := by positivity
  have h_alg : (1 / (N : ℝ)) * (2 * (k : ℝ) + (N : ℝ) * (2 * (k : ℝ) * L * p) +
        (N : ℝ) * ((2 * (k : ℝ) + 1) * L * p) +
        (N : ℝ) * ((N : ℝ) * (2 * (k : ℝ) + 1) * L ^ 2 * p ^ 2)) =
      (2 * (k : ℝ)) / (N : ℝ) + (4 * (k : ℝ) + 1) / (N : ℝ) * (L * β) +
        ((2 * (k : ℝ) + 1) / (N : ℝ)) * (L * β) ^ 2 := by
    dsimp only [p]; field_simp [hN_ne]; ring
  rw [h_alg]
  have h1 : (2 * (k : ℝ)) / (N : ℝ) ≤ (2 * (k : ℝ) + 1) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hNpos.le
  have h2 : (4 * (k : ℝ) + 1) / (N : ℝ) * (L * β) ≤ 2 * ((2 * (k : ℝ) + 1) / (N : ℝ)) * (L * β) := by
    apply mul_le_mul_of_nonneg_right _ hLβ_nn
    rw [show 2 * ((2 * (k : ℝ) + 1) / (N : ℝ)) = (4 * (k : ℝ) + 2) / (N : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  nlinarith

/-- Largest integer gap `k ≤ N` such that `¬ hasSmallGap d l N i D k u ω` (or `0` if none). -/
noncomputable def kMaxGap (d l N : ℕ) (i : X d l) (D : ℕ) (u : Fin N) (ω : SwitchCfg d l N) : ℕ :=
  ((Finset.range (N + 1)).filter (fun k => ¬ hasSmallGap d l N i D k u ω)).fold max 0 id

/-- Normalized discrete minimum clock gap `rhoGap ∈ [0, 1]`. -/
noncomputable def rhoGap (d l N : ℕ) (i : X d l) (D : ℕ) (u : Fin N) (ω : SwitchCfg d l N) : ℝ :=
  (kMaxGap d l N i D u ω : ℝ) / (N : ℝ)

theorem kMaxGap_le_N (d l N : ℕ) (i : X d l) (D : ℕ) (u : Fin N) (ω : SwitchCfg d l N) :
    kMaxGap d l N i D u ω ≤ N := by
  unfold kMaxGap
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le N, fun k hk => ?_⟩
  have hlt : k < N + 1 := mem_range.mp (mem_filter.mp hk).1
  change k ≤ N; omega

theorem rhoGap_bounds (d l N : ℕ) (hN : 1 ≤ N) (i : X d l) (D : ℕ) (u : Fin N) (ω : SwitchCfg d l N) :
    0 ≤ rhoGap d l N i D u ω ∧ rhoGap d l N i D u ω ≤ 1 := by
  unfold rhoGap
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast kMaxGap_le_N d l N i D u ω)⟩

theorem not_hasSmallGap_of_pos_kMaxGap {d l N : ℕ} {i : X d l} {D : ℕ} {u : Fin N}
    {ω : SwitchCfg d l N} (hpos : 0 < kMaxGap d l N i D u ω) :
    ¬ hasSmallGap d l N i D (kMaxGap d l N i D u ω) u ω := by
  let S := (Finset.range (N + 1)).filter (fun k => ¬ hasSmallGap d l N i D k u ω)
  have hne : S.Nonempty := by
    by_contra hemp
    have h0 : kMaxGap d l N i D u ω = 0 := by
      unfold kMaxGap; change S.fold max 0 id = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.fold_empty]
    omega
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image S id hne
  have heq : kMaxGap d l N i D u ω = k₀ := by
    apply le_antisymm
    · unfold kMaxGap; change S.fold max 0 id ≤ k₀
      exact (Finset.fold_max_le k₀).mpr ⟨Nat.zero_le _, fun k hk => hmax k hk⟩
    · unfold kMaxGap; change k₀ ≤ S.fold max 0 id
      exact (Finset.le_fold_max k₀).mpr (Or.inr ⟨k₀, hk₀, le_rfl⟩)
  rw [heq]
  exact (mem_filter.mp hk₀).2

theorem hasSmallGap_of_rhoGap_lt {d l N : ℕ} (hN : 1 ≤ N) {i : X d l} {D : ℕ}
    {u : Fin N} {ω : SwitchCfg d l N} {s : ℝ} (hs1 : s ≤ 1)
    (hlt : rhoGap d l N i D u ω < s) :
    hasSmallGap d l N i D (Nat.ceil (s * (N : ℝ))) u ω := by
  by_contra hnot
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let k := Nat.ceil (s * (N : ℝ))
  have hk_le : k ≤ N := Nat.ceil_le.mpr (by nlinarith)
  have hk_mem : k ∈ (Finset.range (N + 1)).filter (fun k => ¬ hasSmallGap d l N i D k u ω) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hnot⟩
  have hk_le_max : k ≤ kMaxGap d l N i D u ω :=
    (Finset.le_fold_max k).mpr (Or.inr ⟨k, hk_mem, le_rfl⟩)
  have hs_le : s ≤ rhoGap d l N i D u ω := by
    unfold rhoGap
    rw [le_div_iff₀ hNpos]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hk_le_max)
  linarith

/-- Tail bound for `rhoGap < s` (first part of discrete (Q17)). -/
theorem prob_rhoGap_lt_le (d l N : ℕ) (hN : 1 ≤ N) (i : X d l) (D : ℕ)
    {β s : ℝ} (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let p := β / (N : ℝ)
    let L : ℝ := ((localEdges d l i D).card : ℝ)
    (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      (if rhoGap d l N i D u ω < s then bernWeight d l N p ω else 0) ≤
      (2 * s + 3 / (N : ℝ)) * (1 + L * β) ^ 2 := by
  intro p L
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := bernWeight_nonneg d l N p hp0 hp1
  let k := Nat.ceil (s * (N : ℝ))
  have hle_gap : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      (if rhoGap d l N i D u ω < s then bernWeight d l N p ω else 0) ≤
      (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
        (if hasSmallGap d l N i D k u ω then bernWeight d l N p ω else 0) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro ω _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hasSmallGap_of_rhoGap_lt hN hs1 h1) h2
    · exact hw_nn ω
    · exact le_rfl
  refine le_trans hle_gap (le_trans (prob_hasSmallGap_le d l N hN i D k hβ0 hβN) ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hk_lt : (k : ℝ) < s * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [show (2 * s + 3 / (N : ℝ)) = (2 * s * (N : ℝ) + 3) / (N : ℝ) by field_simp [hNpos.ne']]
  exact div_le_div_of_nonneg_right (by linarith) hNpos.le

/-- Inverse-moment bound `E[1_{rhoGap ≥ s₀} / rhoGap]` by dyadic shelling (second part of discrete (Q17)). -/
theorem expect_inv_rhoGap_le (d l N : ℕ) (hN : 1 ≤ N) (i : X d l) (D : ℕ)
    {β s₀ : ℝ} (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ))
    (hs0 : 0 < s₀) (hs1 : s₀ ≤ 1) (hNs : 1 / (N : ℝ) ≤ s₀) :
    let p := β / (N : ℝ)
    let L : ℝ := ((localEdges d l i D).card : ℝ)
    (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
      (if s₀ ≤ rhoGap d l N i D u ω then bernWeight d l N p ω / rhoGap d l N i D u ω else 0) ≤
      2 + 16 * (1 + L * β) ^ 2 * (Real.log (2 / s₀) / Real.log 2 + 2) := by
  intro p L
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := bernWeight_nonneg d l N p hp0 hp1
  let M : ℕ := Nat.ceil (Real.log (1 / s₀) / Real.log 2) + 1
  have h2powM : (1 / 2 : ℝ) ^ M ≤ s₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hMge : Real.log (1 / s₀) / Real.log 2 ≤ (M : ℝ) := by
      have := Nat.le_ceil (Real.log (1 / s₀) / Real.log 2)
      push_cast [M]; linarith
    have hlog_le : Real.log (1 / s₀) ≤ (M : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hMge
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity : 0 < 1 / s₀), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    rw [div_pow, one_pow, one_div, inv_le_comm₀ (pow_pos (by norm_num) M) hs0]
    simpa [one_div] using hexp
  have hM_le : (M : ℝ) ≤ Real.log (2 / s₀) / Real.log 2 + 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log (1 / s₀) / Real.log 2 ≤ Real.log (2 / s₀) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ hlog2.le
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hs0.le)
    have hnonneg : 0 ≤ Real.log (1 / s₀) / Real.log 2 := by
      apply div_nonneg _ hlog2.le
      exact Real.log_nonneg ((one_le_div hs0).mpr hs1)
    have hlt := Nat.ceil_lt_add_one hnonneg
    push_cast [M]; linarith
  -- Pointwise dyadic bound on `1_{s₀ ≤ ρ} / ρ`
  have hpt : ∀ (u : Fin N) (ω : SwitchCfg d l N),
      (if s₀ ≤ rhoGap d l N i D u ω then bernWeight d l N p ω / rhoGap d l N i D u ω else 0) ≤
        2 * bernWeight d l N p ω +
        ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) *
          (if rhoGap d l N i D u ω < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0) := by
    intro u ω
    set ρ := rhoGap d l N i D u ω
    have hsum_nn : 0 ≤ ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) *
        (if ρ < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0) :=
      Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (by split_ifs <;> [exact hw_nn ω; exact le_rfl])
    by_cases hge : s₀ ≤ ρ
    · rw [if_pos hge]
      have hρpos : 0 < ρ := lt_of_lt_of_le hs0 hge
      by_cases hhalf : (1 / 2 : ℝ) ≤ ρ
      · have hdiv : bernWeight d l N p ω / ρ ≤ 2 * bernWeight d l N p ω := by
          rw [div_le_iff₀ hρpos]; nlinarith [hw_nn ω]
        linarith
      · push Not at hhalf
        -- Find largest `m < M` with `ρ < (1/2)^m`
        let Sm := (range M).filter (fun m => ρ < (1 / 2 : ℝ) ^ m)
        have h0mem : 0 ∈ Sm := mem_filter.mpr ⟨mem_range.mpr (by omega), by
          rw [pow_zero]; linarith⟩
        obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image Sm id ⟨0, h0mem⟩
        have hm₀_lt : m₀ < M := mem_range.mp (mem_filter.mp hm₀).1
        have hm₀_r : ρ < (1 / 2 : ℝ) ^ m₀ := (mem_filter.mp hm₀).2
        have hge_next : (1 / 2 : ℝ) ^ (m₀ + 1) ≤ ρ := by
          by_cases htop : m₀ + 1 = M
          · rw [htop]; exact le_trans h2powM hge
          · by_contra hlt_next
            push Not at hlt_next
            have hmem1 : m₀ + 1 ∈ Sm := mem_filter.mpr ⟨mem_range.mpr (by omega), hlt_next⟩
            have hle := hmax (m₀ + 1) hmem1
            dsimp only [id] at hle; omega
        have hinv : bernWeight d l N p ω / ρ ≤ (2 : ℝ) ^ (m₀ + 1) * bernWeight d l N p ω := by
          rw [div_le_iff₀ hρpos]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m₀ + 1) * ρ := by
            have := mul_le_mul_of_nonneg_left hge_next (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m₀ + 1))
            rwa [← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow] at this
          have h2 := mul_le_mul_of_nonneg_right h1 (hw_nn ω)
          linarith
        have hterm : (2 : ℝ) ^ (m₀ + 1) * bernWeight d l N p ω ≤
            ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) * (if ρ < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0) := by
          have heq : (2 : ℝ) ^ (m₀ + 1) * bernWeight d l N p ω =
              (2 : ℝ) ^ (m₀ + 1) * (if ρ < (1 / 2 : ℝ) ^ m₀ then bernWeight d l N p ω else 0) := by
            rw [if_pos hm₀_r]
          rw [heq]
          exact Finset.single_le_sum
            (f := fun m => (2 : ℝ) ^ (m + 1) * (if ρ < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0))
            (fun m _ => mul_nonneg (by positivity) (by split_ifs <;> [exact hw_nn ω; exact le_rfl]))
            (mem_range.mpr hm₀_lt)
        linarith [hw_nn ω]
    · rw [if_neg hge]; linarith [hw_nn ω]
  calc (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
        (if s₀ ≤ rhoGap d l N i D u ω then bernWeight d l N p ω / rhoGap d l N i D u ω else 0)
      ≤ (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
          (2 * bernWeight d l N p ω +
            ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) *
              (if rhoGap d l N i D u ω < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun ω _ => hpt u ω) (by positivity)
    _ = 2 + ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) *
          ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
            if rhoGap d l N i D u ω < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0) := by
        have hsplit : ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
            (2 * bernWeight d l N p ω +
              ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) *
                (if rhoGap d l N i D u ω < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0)) =
            (N : ℝ) * 2 + ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) *
              ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
                if rhoGap d l N i D u ω < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, sum_bernWeight_eq_one, mul_one]
          · trans ∑ u : Fin N, ∑ m ∈ range M, (2 : ℝ) ^ (m + 1) *
                ∑ ω : SwitchCfg d l N, if rhoGap d l N i D u ω < (1 / 2 : ℝ) ^ m then bernWeight d l N p ω else 0
            · apply Finset.sum_congr rfl; intro u _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro m _; rw [← Finset.mul_sum]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro m _; rw [← Finset.mul_sum]
        rw [hsplit, mul_add]
        have h1 : (1 / (N : ℝ)) * ((N : ℝ) * 2) = 2 := by field_simp [hNpos.ne']
        rw [h1, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro m _; ring
    _ ≤ 2 + ∑ m ∈ range M, (16 * (1 + L * β) ^ 2) := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum; intro m hm
        have hm_lt : m < M := mem_range.mp hm
        have hs_m1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have htail := prob_rhoGap_lt_le d l N hN i D hβ0 hβN (by positivity) hs_m1
        have h3N_le : 3 / (N : ℝ) ≤ 6 * (1 / 2 : ℝ) ^ m := by
          have hs_half_le_pow : s₀ / 2 ≤ (1 / 2 : ℝ) ^ m := by
            by_cases hm0 : m = 0
            · rw [hm0, pow_zero]; linarith
            · have hm1_lt : m - 1 < Nat.ceil (Real.log (1 / s₀) / Real.log 2) := by omega
              have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have hm1_r : ((m - 1 : ℕ) : ℝ) < Real.log (1 / s₀) / Real.log 2 := Nat.lt_ceil.mp hm1_lt
              have hlog_lt : ((m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (1 / s₀) := (lt_div_iff₀ hlog2).mp hm1_r
              have hexp := Real.exp_lt_exp.mpr hlog_lt
              rw [Real.exp_log (by positivity : 0 < 1 / s₀), Real.exp_nat_mul,
                Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
              have hs_lt : s₀ < (1 / 2 : ℝ) ^ (m - 1) := by
                rw [div_pow, one_pow, one_div, lt_inv_comm₀ hs0 (pow_pos (by norm_num) _)]
                simpa [one_div] using hexp
              have hm_eq : m = (m - 1) + 1 := by omega
              rw [hm_eq, pow_succ]
              linarith
          have h1N : 3 / (N : ℝ) = 3 * (1 / (N : ℝ)) := by ring
          linarith
        have hprod : (2 : ℝ) ^ (m + 1) * ((2 * (1 / 2 : ℝ) ^ m + 3 / (N : ℝ)) * (1 + L * β) ^ 2) ≤
            16 * (1 + L * β) ^ 2 := by
          have h8 : 2 * (1 / 2 : ℝ) ^ m + 3 / (N : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ m := by linarith
          calc (2 : ℝ) ^ (m + 1) * ((2 * (1 / 2 : ℝ) ^ m + 3 / (N : ℝ)) * (1 + L * β) ^ 2)
              ≤ (2 : ℝ) ^ (m + 1) * ((8 * (1 / 2 : ℝ) ^ m) * (1 + L * β) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)) (by positivity)
            _ = 16 * ((2 : ℝ) * (1 / 2 : ℝ)) ^ m * (1 + L * β) ^ 2 := by
                rw [pow_succ, mul_pow]; ring
            _ = 16 * (1 + L * β) ^ 2 := by norm_num
        exact le_trans (mul_le_mul_of_nonneg_left htail (by positivity)) hprod
    _ = 2 + (M : ℝ) * (16 * (1 + L * β) ^ 2) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 + 16 * (1 + L * β) ^ 2 * (Real.log (2 / s₀) / Real.log 2 + 2) := by
        have hmul := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 16 * (1 + L * β) ^ 2)
        linarith

end DiscreteClockGapQ17

section RealWalkJumpTail

/-- Real particle trajectory in `ω` starting at `y` at seam `0`, tracked across chronological steps `0..M`. -/
noncomputable def realWalkPos (d l N : ℕ) (ω : SwitchCfg d l N) (y : X d l) (m : ℕ) : X d l :=
  partStepPerm d l N (flatCfg d l N ω) m y

theorem realWalkPos_zero (d l N : ℕ) (ω : SwitchCfg d l N) (y : X d l) :
    realWalkPos d l N ω y 0 = y := rfl

theorem realWalkPos_full (d l N : ℕ) (ω : SwitchCfg d l N) (y : X d l) :
    realWalkPos d l N ω y (M_steps d l N) = permOf d l N ω y := by
  unfold realWalkPos; rw [partStepPerm_full]

theorem realWalkPos_step (d l N : ℕ) (ω : SwitchCfg d l N) (y : X d l)
    (m : ℕ) (hm : m < M_steps d l N) :
    realWalkPos d l N ω y (m + 1) =
      if flatCfg d l N ω ⟨m, hm⟩ = true
      then Equiv.swap (stepEdges d l N ⟨m, hm⟩).1 (stepEdges d l N ⟨m, hm⟩).2 (realWalkPos d l N ω y m)
      else realWalkPos d l N ω y m := by
  unfold realWalkPos
  simp only [partStepPerm, hm, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
  split_ifs <;> rfl

/-- Chronological steps `m` where the real walk from `y` actually jumps across a firing edge of `ω`. -/
noncomputable def realWalkJumpSteps (d l N : ℕ) (ω : SwitchCfg d l N) (y : X d l) :
    Finset (Fin (M_steps d l N)) :=
  univ.filter (fun m : Fin (M_steps d l N) =>
    flatCfg d l N ω m = true ∧
    (realWalkPos d l N ω y m.val = (stepEdges d l N m).1 ∨
     realWalkPos d l N ω y m.val = (stepEdges d l N m).2))

/-- Number of jumps taken by the real walk starting at `y` during one full period `[0, M]`. -/
noncomputable def realWalkJumps (d l N : ℕ) (ω : SwitchCfg d l N) (y : X d l) : ℕ :=
  (realWalkJumpSteps d l N ω y).card

theorem realWalkPos_const_between_jumps (d l N : ℕ) (ω : SwitchCfg d l N) (y : X d l)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M_steps d l N)
    (hno : ∀ m : Fin (M_steps d l N), a ≤ m.val → m.val < b → m ∉ realWalkJumpSteps d l N ω y) :
    realWalkPos d l N ω y b = realWalkPos d l N ω y a := by
  have hind : ∀ r : ℕ, a + r ≤ b → realWalkPos d l N ω y (a + r) = realWalkPos d l N ω y a := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r' ih =>
      intro hr
      rw [← add_assoc]
      have hm : a + r' < M_steps d l N := by omega
      rw [realWalkPos_step d l N ω y (a + r') hm]
      have hnot : (⟨a + r', hm⟩ : Fin (M_steps d l N)) ∉ realWalkJumpSteps d l N ω y :=
        hno ⟨a + r', hm⟩ (by dsimp only; omega) (by dsimp only; omega)
      simp only [realWalkJumpSteps, mem_filter, mem_univ, true_and, not_and, not_or] at hnot
      split_ifs with hf
      · obtain ⟨hne1, hne2⟩ := hnot hf
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact ih (by omega)
      · exact ih (by omega)
  have hsub := hind (b - a) (by omega)
  rwa [Nat.add_sub_cancel' hab] at hsub

private lemma choose_le_pow_div_factorial (N J : ℕ) (hNJ : J ≤ N) :
    (Nat.choose (N + J - 1) J : ℝ) ≤ (2 * (N : ℝ)) ^ J / (J.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (J.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos J)
  rw [le_div_iff₀ hfac_pos]
  have hmul : J.factorial * Nat.choose (N + J - 1) J = Nat.descFactorial (N + J - 1) J :=
    (Nat.descFactorial_eq_factorial_mul_choose (N + J - 1) J).symm
  have hdesc_le : Nat.descFactorial (N + J - 1) J ≤ (2 * N) ^ J := by
    calc Nat.descFactorial (N + J - 1) J
        ≤ (N + J - 1) ^ J := Nat.descFactorial_le_pow (N + J - 1) J
      _ ≤ (2 * N) ^ J := Nat.pow_le_pow_left (by omega) J
  have hcast : (J.factorial : ℝ) * (Nat.choose (N + J - 1) J : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ J := by
    exact_mod_cast (hmul ▸ hdesc_le)
  have hcast' : (Nat.choose (N + J - 1) J : ℝ) * (J.factorial : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ J := by
    linarith
  simpa [Nat.cast_mul] using hcast'

/-- Exponential tail on `realWalkJumps ≥ J`: for `N ≥ max 1 J` and `J ≥ 8 e d β`,
`P(realWalkJumps ω x ≥ J) ≤ (1 / 2)^J`! -/
theorem prob_realWalk_jumps_ge_le (d l N J : ℕ) (hN1 : 1 ≤ N) (hNJ : J ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβN : β ≤ (N : ℝ))
    (hJ : 8 * Real.exp 1 * (d : ℝ) * β ≤ (J : ℝ)) (x : X d l) :
    let p := β / (N : ℝ)
    (∑ ω : SwitchCfg d l N, if J ≤ realWalkJumps d l N ω x then bernWeight d l N p ω else 0) ≤
      (1 / 2 : ℝ) ^ J := by
  intro p
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg hβ0 hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβN
  have hw_nn : ∀ ω, 0 ≤ bernWeight d l N p ω := bernWeight_nonneg d l N p hp0 hp1
  let K := K_edge d l
  -- Reverse slices so chronological order aligns with `Fin N` monotone order in `ordered_walk_prob_le`
  let revSlice : SwitchCfg d l N ≃ SwitchCfg d l N :=
    { toFun := fun ω s j => ω s.rev j
      invFun := fun ω s j => ω s.rev j
      left_inv := fun ω => by funext s j; simp
      right_inv := fun ω => by funext s j; simp }
  have hwt_rev : ∀ ω : SwitchCfg d l N, bernWeight d l N p (revSlice ω) = bernWeight d l N p ω := by
    intro ω; unfold bernWeight
    exact Equiv.prod_comp Fin.revPerm (fun s => ∏ j : Fin (d * V d l), if ω s j then p else 1 - p)
  let adj : X d l → Fin K → X d l → Prop := fun u j v =>
    (u = (edgePair d l (edgeEnum d l j)).1 ∧ v = (edgePair d l (edgeEnum d l j)).2) ∨
    (u = (edgePair d l (edgeEnum d l j)).2 ∧ v = (edgePair d l (edgeEnum d l j)).1)
  have hdeg : ∀ u : X d l, (univ.filter (fun q : Fin K × X d l => adj u q.1 q.2)).card ≤ 2 * d := by
    intro u
    have hcard_eq : (univ.filter (fun q : Fin K × X d l => adj u q.1 q.2)).card ≤
        (univ.filter (fun e : E d l => (edgePair d l e).1 = u ∨ (edgePair d l e).2 = u)).card := by
      refine Finset.card_le_card_of_injOn (fun q : Fin K × X d l => edgeEnum d l q.1) ?_ ?_
      · intro q hq
        have hadj := (mem_filter.mp (Finset.mem_coe.mp hq)).2
        refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1.symm
        · exact Or.inr h1.symm
      · intro q₁ h1 q₂ h2 heq
        have hj : q₁.1 = q₂.1 := (edgeEnum d l).injective heq
        have ha1 := (mem_filter.mp (Finset.mem_coe.mp h1)).2
        have ha2 := (mem_filter.mp (Finset.mem_coe.mp h2)).2
        rw [← hj] at ha2
        have hne : (edgePair d l (edgeEnum d l q₁.1)).1 ≠ (edgePair d l (edgeEnum d l q₁.1)).2 := by
          have hst := stepEdges_ne d l N (sliceStep ⟨0, by omega⟩ q₁.1.rev)
          simpa [stepEdges_sliceStep] using hst
        apply Prod.ext hj
        rcases ha1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases ha2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
        · exact h12.trans h22.symm
        · exact absurd (h11.symm.trans h21) hne
        · exact absurd (h21.symm.trans h11) hne
        · exact h12.trans h22.symm
    exact le_trans hcard_eq (card_edges_incident_le d l u)
  -- Every `ω` with `J ≤ realWalkJumps ω x` maps under `revSlice` into the ordered-walk event!
  have himp : ∀ ω : SwitchCfg d l N, J ≤ realWalkJumps d l N ω x →
      ∃ (v : Fin (J + 1) → X d l) (s : Fin J → Fin N) (e : Fin J → Fin K),
        v 0 = x ∧ Monotone s ∧
        Function.Injective (fun r : Fin J => (s r, e r)) ∧
        ∀ r : Fin J, adj (v r.castSucc) (e r) (v r.succ) ∧ (revSlice ω) (s r) (e r) = true := by
    intro ω hJ_le
    let S := realWalkJumpSteps d l N ω x
    let emb : Fin S.card ↪o Fin (M_steps d l N) := S.orderEmbOfFin rfl
    let m : Fin J → Fin (M_steps d l N) := fun r => emb ⟨r.val, lt_of_lt_of_le r.isLt hJ_le⟩
    have hm_strict : StrictMono m := fun a b hab => emb.strictMono (by exact hab)
    have hm_mem : ∀ r : Fin J, m r ∈ S := fun r => Finset.orderEmbOfFin_mem S rfl _
    let v : Fin (J + 1) → X d l := fun r =>
      if h : r.val = 0 then x
      else realWalkPos d l N ω x ((m ⟨r.val - 1, by omega⟩).val + 1)
    let p_rev : Fin J → Fin N × Fin K := fun r => (revProdEquiv N K).symm (m r)
    let s : Fin J → Fin N := fun r => (p_rev r).1.rev
    let e : Fin J → Fin K := fun r => (p_rev r).2
    have hms_val : ∀ r : Fin J, (s r).val = (m r).val / K := by
      intro r
      have hback : sliceStep (s r) (e r).rev = m r := by
        apply (revProdEquiv N K).symm.injective
        rw [sliceStep_revProd]; ext <;> simp [s, e, p_rev]
      have hKpos : 0 < K := by
        have hlt := (e r).isLt; omega
      have hv := congrArg Fin.val hback
      dsimp only [sliceStep] at hv
      rw [← hv, Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (e r).rev.isLt, add_zero]
    have hs_mono : Monotone s := by
      intro a b hab
      change (s a).val ≤ (s b).val
      rw [hms_val a, hms_val b]
      exact Nat.div_le_div_right (hm_strict.monotone hab)
    have hinj : Function.Injective (fun r : Fin J => (s r, e r)) := by
      intro a b heq
      dsimp only at heq
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      have h1 : p_rev a = p_rev b := Prod.ext (Fin.rev_injective hfst) hsnd
      have h2 : m a = m b := (revProdEquiv N K).symm.injective h1
      exact hm_strict.injective h2
    have hv_at_m : ∀ r : Fin J, realWalkPos d l N ω x (m r).val = v r.castSucc := by
      intro r
      by_cases hr0 : r.val = 0
      · dsimp only [v]
        simp only [Fin.val_castSucc, hr0, ↓reduceDIte]
        apply realWalkPos_const_between_jumps d l N ω x (Nat.zero_le _) (m r).isLt.le
        intro k _ hk_lt hkS
        have hidx : ∃ idx : Fin S.card, emb idx = k := by
          have hk_ran : k ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hkS
          exact hk_ran
        rcases hidx with ⟨idx, rfl⟩
        have hlt_fin : emb idx < m r := hk_lt
        have hlt_idx : idx.val < r.val := emb.strictMono.lt_iff_lt.mp hlt_fin
        omega
      · dsimp only [v]
        simp only [Fin.val_castSucc, hr0, ↓reduceDIte]
        let rprev : Fin J := ⟨r.val - 1, by omega⟩
        have hle_m : (m rprev).val + 1 ≤ (m r).val := by
          have hlt := hm_strict (show rprev < r by change r.val - 1 < r.val; omega)
          exact Nat.succ_le_of_lt hlt
        apply realWalkPos_const_between_jumps d l N ω x hle_m (m r).isLt.le
        intro k hk_ge hk_lt hkS
        have hk_ran : k ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hkS
        rcases hk_ran with ⟨idx, rfl⟩
        have h1 : (⟨rprev.val, lt_of_lt_of_le rprev.isLt hJ_le⟩ : Fin S.card) < idx :=
          emb.strictMono.lt_iff_lt.mp (by change (m rprev).val < (emb idx).val; omega)
        have h2 : idx < (⟨r.val, lt_of_lt_of_le r.isLt hJ_le⟩ : Fin S.card) :=
          emb.strictMono.lt_iff_lt.mp hk_lt
        change r.val - 1 < idx.val at h1
        change idx.val < r.val at h2
        omega
    refine ⟨v, s, e, by simp [v], hs_mono, hinj, fun r => ?_⟩
    have hm_spec := (mem_filter.mp (hm_mem r)).2
    have hflat_eq : (revSlice ω) (s r) (e r) = flatCfg d l N ω (m r) := by
      simp only [revSlice, s, e, p_rev, Equiv.coe_fn_mk, Fin.rev_rev, flatCfg, Equiv.trans_apply,
        Equiv.curry_symm_apply]
      rfl
    have hedge_eq : stepEdges d l N (m r) = edgePair d l (edgeEnum d l (e r)) := by
      simp only [stepEdges, e, p_rev]; rfl
    have hv_succ : v r.succ = realWalkPos d l N ω x ((m r).val + 1) := by
      dsimp only [v]
      have hne : r.succ.val ≠ 0 := Nat.succ_ne_zero r.val
      simp only [hne, ↓reduceDIte]
      have hr_eq : (⟨r.succ.val - 1, by omega⟩ : Fin J) = r := Fin.ext (by simp)
      rw [hr_eq]
    have hstep := realWalkPos_step d l N ω x (m r).val (m r).isLt
    have hmr_eta : (⟨(m r).val, (m r).isLt⟩ : Fin (M_steps d l N)) = m r := Fin.eta (m r) _
    rw [hmr_eta, if_pos hm_spec.1, hv_at_m r] at hstep
    refine ⟨?_, by rw [hflat_eq]; exact hm_spec.1⟩
    rw [hv_succ, hstep]
    have hor := hm_spec.2
    rw [hv_at_m r, hedge_eq] at hor
    rw [hedge_eq]
    rcases hor with h1 | h2
    · left; refine ⟨h1, ?_⟩; rw [h1, Equiv.swap_apply_left]
    · right; refine ⟨h2, ?_⟩; rw [h2, Equiv.swap_apply_right]
  -- Apply `ordered_walk_prob_le` via `revSlice`!
  have hbound_walk : (∑ ω : SwitchCfg d l N, if J ≤ realWalkJumps d l N ω x then bernWeight d l N p ω else 0) ≤
      ((2 * d : ℕ) : ℝ) ^ J * (Nat.choose (N + J - 1) J : ℝ) * p ^ J := by
    have hrew : (∑ ω : SwitchCfg d l N, if J ≤ realWalkJumps d l N ω x then bernWeight d l N p ω else 0) ≤
        ∑ ω' ∈ univ.filter (fun ω' : SwitchCfg d l N =>
          ∃ (v : Fin (J + 1) → X d l) (s : Fin J → Fin N) (e : Fin J → Fin K),
            v 0 = x ∧ Monotone s ∧
            Function.Injective (fun r : Fin J => (s r, e r)) ∧
            ∀ r : Fin J, adj (v r.castSucc) (e r) (v r.succ) ∧ ω' (s r) (e r) = true),
          bernWeight d l N p ω' := by
      rw [← Equiv.sum_comp revSlice.symm, Finset.sum_filter]
      apply Finset.sum_le_sum; intro ω' _
      have hwt_eq : bernWeight d l N p (revSlice.symm ω') = bernWeight d l N p ω' := by
        have := hwt_rev (revSlice.symm ω')
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      rw [hwt_eq]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have := himp (revSlice.symm ω') h1
        rwa [Equiv.apply_symm_apply] at this
      · exact hw_nn ω'
      · exact le_rfl
    have hord := ordered_walk_prob_le N J (2 * d) hN1 p hp0 hp1 adj hdeg x
    refine le_trans hrew (le_trans (le_of_eq ?_) hord)
    apply Finset.sum_congr (by ext ω'; simp)
    intro ω' _
    rfl
  -- Convert `((2d)^J * choose(N+J-1, J) * p^J)` to `(4 * d * β)^J / J! ≤ (1/2)^J`
  have hcho := choose_le_pow_div_factorial N J hNJ
  have hpow_le : ((2 * d : ℕ) : ℝ) ^ J * (Nat.choose (N + J - 1) J : ℝ) * p ^ J ≤
      (4 * (d : ℝ) * β) ^ J / (J.factorial : ℝ) := by
    calc ((2 * d : ℕ) : ℝ) ^ J * (Nat.choose (N + J - 1) J : ℝ) * p ^ J
        ≤ ((2 * d : ℕ) : ℝ) ^ J * ((2 * (N : ℝ)) ^ J / (J.factorial : ℝ)) * p ^ J := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp0 J)
          exact mul_le_mul_of_nonneg_left hcho (by positivity)
      _ = (((2 * d : ℕ) : ℝ) * (2 * (N : ℝ)) * p) ^ J / (J.factorial : ℝ) := by
          rw [mul_div_assoc', div_mul_eq_mul_div, ← mul_pow, ← mul_pow]
      _ = (4 * (d : ℝ) * β) ^ J / (J.factorial : ℝ) := by
          congr 2
          dsimp only [p]; push_cast; field_simp [hNpos.ne']; ring
  exact le_trans hbound_walk (le_trans hpow_le
    (pow_div_factorial_le_half_pow (by positivity) J (by linarith)))

end RealWalkJumpTail

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap
