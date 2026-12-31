import Mathlib
import Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
import Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ConfinedExit

/-!
# Section 16.7.3 Remaining Network Base: `GoodTraj`, Seam-Swap Factorization & Confined Exit

This module constructs the conditioned remaining network of Section 16.7.3 on the finite torus
`(L, N)` given a discrete good `j`-strand trajectory `γ` from `x` to `y` (`x ≠ y`):
1. `GoodTraj`: discrete `j`-strand trajectory with separation `> M' ≥ 4`, seam-disjointness,
   and total jumps `≤ K_jump`.
2. Exact seam-swap factorization `remBasePerm σ` (`σ = Equiv.swap x y`), proving that
   `remPeriodPerm σ ω` decomposes `Tor d L` into the closed `j`-cycle `occAfter γ` and the
   exact remaining network on `vRem γ = Tor d L \ occAfter γ` with seam wire `w : x → y`,
   and that `cycleLen (torusPerm ω) x = j + cycleLen (remPeriodPerm σ ω) y`.
3. Exact product-measure conditioning `remMass`, `remProb`, `remExp`, and `P_real(γ ∧ E) =
   ordTrajWeight γ β * remProb γ β q E`.
4. Step 1 avoidance bound `remProb_blocked_le_returnRateStep1_pow` (via
   `TothSwitchPathEntropyAndAvoidance`) and Step 2 cycle-survival identity
   `remReturnRateStep2_eq_cycle_exp`.
5. Exposed remaining-network kernel `remLayerMat`, `remSegMat`, deterministic Chernoff
   confined-exit bound `remExitMass_le_exp`, and abstract substochastic killed-return
   dissipation identity `substoch_killed_return_dissipation`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


/-! ## Section 1: Discrete Good `j`-Strand Trajectory `GoodTraj` -/

set_option maxHeartbeats 700000 in
/-- A discrete good `j`-strand trajectory on the `(L, N)` layered torus from `x` to `y`,
with pairwise strand separation `> M'` (`M' ≥ 4`) at every layer and at most `K_jump` jumps. -/
structure GoodTraj (d L N j : ℕ) [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (x y : Tor d L) (M' K_jump : ℕ) where
  hj1 : 1 ≤ j
  hxy : x ≠ y
  hM' : 4 ≤ M'
  pos : Fin j → Fin (numLayers d N + 1) → Tor d L
  hstart : pos ⟨0, by omega⟩ ⟨0, by omega⟩ = x
  hseam : ∀ (a : Fin j) (ha : a.val + 1 < j),
    pos a ⟨numLayers d N, by omega⟩ = pos ⟨a.val + 1, ha⟩ ⟨0, by omega⟩
  hend : pos ⟨j - 1, by omega⟩ ⟨numLayers d N, by omega⟩ = y
  hint : ∀ a : Fin j, 0 < a.val → pos a ⟨0, by omega⟩ ≠ x ∧ pos a ⟨0, by omega⟩ ≠ y
  hstep : ∀ (a : Fin j) (s : Fin (numLayers d N)),
    pos a s.succ = pos a s.castSucc ∨ pos a s.succ = mate (layerM hd s) (pos a s.castSucc)
  hsep : ∀ (s : Fin (numLayers d N + 1)) (a b : Fin j), a ≠ b →
    (M' : ℝ) < rhoT (pos a s) (pos b s)
  hjumps : (Finset.univ.filter (fun p : Fin j × Fin (numLayers d N) =>
    pos p.1 p.2.succ ≠ pos p.1 p.2.castSucc)).card ≤ K_jump

namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- Occupied torus sites at layer `s`. -/
def occAt (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (s : Fin (numLayers d N)) :
    Finset (Tor d L) :=
  Finset.univ.image (fun a : Fin j => γ.pos a s.castSucc)

set_option maxHeartbeats 700000 in
/-- Occupied torus sites immediately after the seam (`s = 0`). -/
def occAfter (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : Finset (Tor d L) :=
  Finset.univ.image (fun a : Fin j => γ.pos a ⟨0, by omega⟩)

set_option maxHeartbeats 700000 in
/-- Occupied torus sites immediately before the seam (`s = numLayers d N`). -/
def occBefore (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : Finset (Tor d L) :=
  Finset.univ.image (fun a : Fin j => γ.pos a ⟨numLayers d N, by omega⟩)

set_option maxHeartbeats 700000 in
/-- Remaining vertices after the seam (`Tor d L \ occAfter γ`). -/
def vRem (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : Finset (Tor d L) :=
  Finset.univ \ γ.occAfter

set_option maxHeartbeats 700000 in
lemma x_mem_occAfter (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : x ∈ γ.occAfter :=
  Finset.mem_image.mpr ⟨⟨0, by have := γ.hj1; omega⟩, Finset.mem_univ _, γ.hstart⟩

set_option maxHeartbeats 700000 in
lemma y_not_mem_occAfter (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : y ∉ γ.occAfter := by
  intro hy; rcases Finset.mem_image.mp hy with ⟨a, _, ha⟩
  by_cases ha0 : a.val = 0
  · have : a = ⟨0, by have := γ.hj1; omega⟩ := Fin.ext ha0
    rw [this] at ha; exact γ.hxy (γ.hstart.symm.trans ha)
  · exact (γ.hint a (by omega)).2 ha

set_option maxHeartbeats 700000 in
lemma y_mem_vRem (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : y ∈ γ.vRem :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, γ.y_not_mem_occAfter⟩

set_option maxHeartbeats 700000 in
lemma x_not_mem_occBefore (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : x ∉ γ.occBefore := by
  intro hx; rcases Finset.mem_image.mp hx with ⟨a, _, ha⟩
  by_cases hal : a.val + 1 < j
  · rw [γ.hseam a hal] at ha
    exact (γ.hint ⟨a.val + 1, hal⟩ (Nat.succ_pos _)).1 ha
  · have : a = ⟨j - 1, by have := γ.hj1; omega⟩ := Fin.ext (by change a.val = j - 1; omega)
    rw [this] at ha; exact γ.hxy (ha.symm.trans γ.hend)

set_option maxHeartbeats 700000 in
lemma y_mem_occBefore (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : y ∈ γ.occBefore :=
  Finset.mem_image.mpr ⟨⟨j - 1, by have := γ.hj1; omega⟩, Finset.mem_univ _, γ.hend⟩

set_option maxHeartbeats 700000 in
lemma occBefore_eq_swap_occAfter (γ : GoodTraj d L N j hL hd hN x y M' K_jump) :
    γ.occBefore.image (Equiv.swap x y) = γ.occAfter := by
  ext z
  simp only [Finset.mem_image, occBefore, occAfter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
    by_cases hal : a.val + 1 < j
    · rw [γ.hseam a hal]
      have hne := γ.hint ⟨a.val + 1, hal⟩ (Nat.succ_pos _)
      rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
      exact ⟨⟨a.val + 1, hal⟩, rfl⟩
    · have ha : a = ⟨j - 1, by have := γ.hj1; omega⟩ := Fin.ext (by change a.val = j - 1; omega)
      rw [ha, γ.hend, Equiv.swap_apply_right]
      exact ⟨⟨0, by have := γ.hj1; omega⟩, γ.hstart⟩
  · rintro ⟨a, rfl⟩
    by_cases ha0 : a.val = 0
    · have ha : a = ⟨0, by have := γ.hj1; omega⟩ := Fin.ext ha0
      rw [ha, γ.hstart]
      exact ⟨y, ⟨⟨j - 1, by have := γ.hj1; omega⟩, γ.hend⟩, Equiv.swap_apply_right x y⟩
    · have hne := γ.hint a (by omega)
      have ha' : a.val - 1 < j := by have := a.isLt; omega
      have ha_s : (⟨a.val - 1, ha'⟩ : Fin j).val + 1 < j := by dsimp only; omega
      have hEq : γ.pos ⟨a.val - 1, ha'⟩ ⟨numLayers d N, by omega⟩ = γ.pos a ⟨0, by omega⟩ := by
        rw [γ.hseam ⟨a.val - 1, ha'⟩ ha_s]
        congr 1; exact Fin.ext (by dsimp only; omega)
      exact ⟨γ.pos a ⟨0, by omega⟩, ⟨⟨a.val - 1, ha'⟩, hEq⟩,
        Equiv.swap_apply_of_ne_of_ne hne.1 hne.2⟩

set_option maxHeartbeats 700000 in
/-- The edge switch touched by strand `a` at layer `s`. -/
def fixedEdgeOf (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (a : Fin j) (s : Fin (numLayers d N)) : EdgeSw d L N hd :=
  edgeSwOf hL hd s (γ.pos a s.castSucc)

set_option maxHeartbeats 700000 in
/-- Prescribed Boolean bit for strand `a` at layer `s` (`true` iff strand `a` jumps at `s`). -/
def jumpBit (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (a : Fin j) (s : Fin (numLayers d N)) : Bool :=
  decide (γ.pos a s.succ ≠ γ.pos a s.castSucc)

@[simp] lemma edgeSw_layer (hL : Even L) (hd : 0 < d)
    (s : Fin (numLayers d N)) (z : Tor d L) : (edgeSwOf hL hd s z).1.1 = s := by
  unfold edgeSwOf
  split <;> rfl

set_option maxHeartbeats 700000 in
lemma layer_eq_of_edgeSw_eq {s t : Fin (numLayers d N)} {a b : Tor d L}
    (h : edgeSwOf hL hd s a = edgeSwOf hL hd t b) : s = t := by
  simpa only [edgeSw_layer] using congrArg (fun e : EdgeSw d L N hd => e.1.1) h

set_option maxHeartbeats 700000 in
lemma edgeSw_anchor (hL : Even L) (hd : 0 < d) (s : Fin (numLayers d N)) (z : Tor d L) :
    (edgeSwOf hL hd s z).1.2 = if isAnchor (layerM hd s) z then z else mate (layerM hd s) z := by
  unfold edgeSwOf mate
  split_ifs <;> rfl

set_option maxHeartbeats 700000 in
lemma edgeSw_eq_cases {s : Fin (numLayers d N)} {a b : Tor d L}
    (h : edgeSwOf hL hd s a = edgeSwOf hL hd s b) :
    b = a ∨ mate (layerM hd s) b = a := by
  have ha := congrArg (fun e : EdgeSw d L N hd => e.1.2) h
  simp only [edgeSw_anchor] at ha
  split_ifs at ha
  · exact Or.inl ha.symm
  · exact Or.inr ha.symm
  · exact Or.inr (by rw [← ha, mate_invol hL])
  · exact Or.inl (by rw [← mate_invol hL (layerM hd s) b, ← ha, mate_invol hL])

set_option maxHeartbeats 700000 in
lemma fixedEdgeOf_injective (γ : GoodTraj d L N j hL hd hN x y M' K_jump) :
    Function.Injective (fun p : Fin j × Fin (numLayers d N) => γ.fixedEdgeOf p.1 p.2) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ heq
  change edgeSwOf hL hd s (γ.pos a s.castSucc) = edgeSwOf hL hd t (γ.pos b t.castSucc) at heq
  have hs := layer_eq_of_edgeSw_eq heq
  subst t
  by_cases hab : a = b
  · rw [hab]
  have hsep := γ.hsep s.castSucc a b hab
  have hM4 : (4 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast γ.hM'
  rcases edgeSw_eq_cases heq with h | h
  · rw [h, rhoT_self] at hsep
    linarith
  · rw [← h] at hsep
    linarith [rhoT_mate_le_one (layerM hd s) (γ.pos b s.castSucc)]

set_option maxHeartbeats 700000 in
/-- The `j * numLayers d N` fixed edge switches of `γ`. -/
def fixedEdges (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : Finset (EdgeSw d L N hd) :=
  Finset.univ.image (fun p : Fin j × Fin (numLayers d N) => γ.fixedEdgeOf p.1 p.2)

set_option maxHeartbeats 700000 in
/-- Fixed switch indices (the `fixedEdges` plus the soft pins on `occAfter γ`). -/
def fixedSw (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : Finset (SwIdx d L N hd) :=
  γ.fixedEdges.image Sum.inl ∪ γ.occAfter.image Sum.inr

set_option maxHeartbeats 700000 in
/-- Free switch indices complementary to `fixedSw γ`. -/
def freeSw (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : Finset (SwIdx d L N hd) :=
  Finset.univ \ γ.fixedSw

set_option maxHeartbeats 700000 in
/-- Event that `ω` realizes all `j` strands of `γ` on its fixed edge switches. -/
def realizes (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (ω : SwCfg d L N hd) : Prop :=
  ∀ (a : Fin j) (s : Fin (numLayers d N)), ω (Sum.inl (γ.fixedEdgeOf a s)) = γ.jumpBit a s

set_option maxHeartbeats 700000 in
/-- Conditioned switch configurations: `realizes γ ω` and soft pins on `occAfter γ` set to `true`. -/
def isRemCfg (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (ω : SwCfg d L N hd) : Prop :=
  γ.realizes ω ∧ ∀ z ∈ γ.occAfter, ω (Sum.inr z) = true

set_option maxHeartbeats 700000 in
/-- Number of discrete jumps of `γ`. -/
def numJumps (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : ℕ :=
  (Finset.univ.filter (fun p : Fin j × Fin (numLayers d N) => γ.jumpBit p.1 p.2 = true)).card

set_option maxHeartbeats 700000 in
lemma numJumps_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : γ.numJumps ≤ K_jump := by
  have heq : (Finset.univ.filter (fun p : Fin j × Fin (numLayers d N) => γ.jumpBit p.1 p.2 = true)) =
      Finset.univ.filter (fun p : Fin j × Fin (numLayers d N) => γ.pos p.1 p.2.succ ≠ γ.pos p.1 p.2.castSucc) := by
    ext p; simp [jumpBit]
  rw [numJumps, heq]; exact γ.hjumps

set_option maxHeartbeats 700000 in
/-- Exact ordinary-RW probability weight of the discrete `j`-strand trajectory `γ`. -/
def ordWeight (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ) : ℝ :=
  ∏ p : Fin j × Fin (numLayers d N),
    if γ.jumpBit p.1 p.2 then pEdge β N else 1 - pEdge β N

set_option maxHeartbeats 700000 in
lemma ordWeight_nonneg (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {β : ℝ} (hβ : 0 < β) :
    0 ≤ γ.ordWeight β := by
  unfold ordWeight; apply Finset.prod_nonneg; intro p _
  split_ifs
  · exact (pEdge_pos hβ hN).le
  · linarith [pEdge_lt_one (β := β) (N := N)]

set_option maxHeartbeats 700000 in
lemma realizes_layerPerm (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {ω : SwCfg d L N hd}
    (hω : γ.realizes ω) (a : Fin j) (s : Fin (numLayers d N)) :
    layerPerm hL hd ω s (γ.pos a s.castSucc) = γ.pos a s.succ := by
  change (if ω (Sum.inl (edgeSwOf hL hd s (γ.pos a s.castSucc))) then
    mate (layerM hd s) (γ.pos a s.castSucc) else γ.pos a s.castSucc) = _
  have hbit := hω a s
  change ω (Sum.inl (edgeSwOf hL hd s (γ.pos a s.castSucc))) = γ.jumpBit a s at hbit
  rw [hbit]
  rcases γ.hstep a s with hstay | hjmp
  · have hjb : γ.jumpBit a s = false := by simp [jumpBit, hstay]
    simp [hjb, hstay]
  · have hne : γ.pos a s.succ ≠ γ.pos a s.castSucc := by
      rw [hjmp]; exact mate_ne hL (layerM hd s) (γ.pos a s.castSucc)
    have hjb : γ.jumpBit a s = true := by simp [jumpBit, hne]
    rw [hjb]; simp [hjmp]

set_option maxHeartbeats 700000 in
lemma realizes_segPerm (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {ω : SwCfg d L N hd}
    (hω : γ.realizes ω) (a : Fin j) (k : ℕ) (hk : k ≤ numLayers d N) :
    segPerm hL hd ω 0 k (by omega) (γ.pos a ⟨0, by omega⟩) = γ.pos a ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < numLayers d N := by omega
    simp only [segPerm, Equiv.Perm.mul_apply, Nat.zero_add]
    rw [ih (by omega)]
    exact γ.realizes_layerPerm hω a ⟨k, hlt⟩

set_option maxHeartbeats 700000 in
lemma realizes_torusPerm (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {ω : SwCfg d L N hd}
    (hω : γ.realizes ω) (a : Fin j) :
    torusPerm hL hd ω (γ.pos a ⟨0, by omega⟩) = γ.pos a ⟨numLayers d N, by omega⟩ :=
  γ.realizes_segPerm hω a (numLayers d N) le_rfl

set_option maxHeartbeats 700000 in
lemma realizes_torusPerm_iterate (γ : GoodTraj d L N j hL hd hN x y M' K_jump) {ω : SwCfg d L N hd}
    (hω : γ.realizes ω) :
    (∀ k : ℕ, (hk : k < j) →
      ((torusPerm hL hd ω : Tor d L → Tor d L)^[k]) x = γ.pos ⟨k, hk⟩ ⟨0, by omega⟩) ∧
    ((torusPerm hL hd ω : Tor d L → Tor d L)^[j]) x = y := by
  have h1 : ∀ k : ℕ, (hk : k < j) →
      ((torusPerm hL hd ω : Tor d L → Tor d L)^[k]) x = γ.pos ⟨k, hk⟩ ⟨0, by omega⟩ := by
    intro k; induction k with
    | zero => intro hk; simpa using γ.hstart.symm
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega), γ.realizes_torusPerm hω ⟨k, by omega⟩]
      exact γ.hseam ⟨k, by omega⟩ hk
  refine ⟨h1, ?_⟩
  have hj0 : 1 ≤ j := γ.hj1
  rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply',
    h1 (j - 1) (by omega), γ.realizes_torusPerm hω ⟨j - 1, by omega⟩]
  exact γ.hend

/-! ## Section 2: Seam-Swap Factorization (`Equiv.swap x y`) -/

set_option maxHeartbeats 700000 in
/-- Seam-twisted base wiring permutation: applies `σ` when entering `Sum.inr (·, false)`. -/
def remBasePerm (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L)) : Equiv.Perm (VNet d L N) where
  toFun
    | Sum.inl (s, z) =>
      if h : s.val + 1 < numLayers d N then Sum.inl (⟨s.val + 1, h⟩, z)
      else Sum.inr (σ z, false)
    | Sum.inr (z, false) => Sum.inl (⟨0, numLayers_pos hd hN⟩, z)
    | Sum.inr (z, true) => Sum.inr (z, true)
  invFun
    | Sum.inl (s, z) =>
      if h : 0 < s.val then Sum.inl (⟨s.val - 1, by omega⟩, z)
      else Sum.inr (z, false)
    | Sum.inr (z, false) => Sum.inl (⟨numLayers d N - 1, by have := numLayers_pos hd hN; omega⟩, σ.symm z)
    | Sum.inr (z, true) => Sum.inr (z, true)
  left_inv v := by
    have hpos := numLayers_pos hd hN
    rcases v with ⟨s, z⟩ | ⟨z, b⟩
    · by_cases h : s.val + 1 < numLayers d N
      · simp [h]
      · have hs : s.val = numLayers d N - 1 := by omega
        simp only [h, dite_false, Equiv.symm_apply_apply, Sum.inl.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext hs.symm
    · cases b <;> simp
  right_inv v := by
    have hpos := numLayers_pos hd hN
    rcases v with ⟨s, z⟩ | ⟨z, b⟩
    · by_cases h : 0 < s.val
      · have hlt : s.val - 1 + 1 < numLayers d N := by omega
        simp only [h, dite_true, hlt, Sum.inl.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext (Nat.sub_add_cancel h)
      · have hs : s.val = 0 := by omega
        simp only [h, dite_false, Sum.inl.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext hs.symm
    · cases b
      · have hnot : ¬ (numLayers d N - 1 + 1 < numLayers d N) := by omega
        simp [hnot]
      · simp

set_option maxHeartbeats 700000 in
/-- Full seam-twisted layered network permutation `remBasePerm σ * swPerm ω`. -/
def remNetPerm (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (ω : SwCfg d L N hd) : Equiv.Perm (VNet d L N) :=
  remBasePerm hd hN σ * swPerm hL hd ω

set_option maxHeartbeats 700000 in
/-- Seam-twisted one-period permutation `(torusPerm ω).trans σ` (applies `torusPerm ω` then `σ`). -/
def remPeriodPerm (hL : Even L) (hd : 0 < d) (_hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (ω : SwCfg d L N hd) : Equiv.Perm (Tor d L) :=
  (torusPerm hL hd ω).trans σ

set_option maxHeartbeats 700000 in
lemma remNetPerm_iterate_inl (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (ω : SwCfg d L N hd) (k : ℕ) (hk : k < numLayers d N) (z : Tor d L) :
    ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[k]) (Sum.inl (⟨0, numLayers_pos hd hN⟩, z)) =
      Sum.inl (⟨k, hk⟩, segPerm hL hd ω 0 k (by omega) z) := by
  induction k with
  | zero => simp [segPerm]
  | succ k ih =>
    have hk' : k < numLayers d N := by omega
    rw [Function.iterate_succ_apply', ih hk']
    change remBasePerm hd hN σ (swPerm hL hd ω (Sum.inl (⟨k, hk'⟩, segPerm hL hd ω 0 k (by omega) z))) = _
    simp only [swPerm, Equiv.coe_fn_mk, remBasePerm, hk, dite_true, segPerm, Equiv.Perm.mul_apply, Nat.zero_add]

set_option maxHeartbeats 700000 in
lemma remNetPerm_period_from_zero (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (ω : SwCfg d L N hd) (z : Tor d L) :
    ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[numLayers d N])
      (Sum.inl (⟨0, numLayers_pos hd hN⟩, z)) =
    Sum.inr (remPeriodPerm hL hd hN σ ω z, false) := by
  have hpos := numLayers_pos hd hN
  have hS : numLayers d N = (numLayers d N - 1) + 1 := by omega
  refine (congrArg (fun k : ℕ => ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[k])
    (Sum.inl (⟨0, hpos⟩, z))) hS).trans ?_
  rw [Function.iterate_succ_apply',
    remNetPerm_iterate_inl hL hd hN σ ω (numLayers d N - 1) (by omega) z]
  change remBasePerm hd hN σ (swPerm hL hd ω (Sum.inl (⟨numLayers d N - 1, by omega⟩,
    segPerm hL hd ω 0 (numLayers d N - 1) (by omega) z))) = _
  have hnot : ¬ (numLayers d N - 1 + 1 < numLayers d N) := by omega
  simp only [swPerm, Equiv.coe_fn_mk, remBasePerm, hnot, dite_false, Sum.inr.injEq, and_true]
  unfold remPeriodPerm torusPerm
  rw [Equiv.trans_apply]
  congr 1
  have hseg : ∀ (m : ℕ) (hm : 0 + m ≤ numLayers d N) (hm' : m = (numLayers d N - 1) + 1),
      segPerm hL hd ω 0 m hm z =
        layerPerm hL hd ω ⟨numLayers d N - 1, by omega⟩
          (segPerm hL hd ω 0 (numLayers d N - 1) (by omega) z) := by
    rintro _ hm rfl; simp [segPerm]
  exact congrArg σ (hseg (numLayers d N) (by simp) hS).symm

set_option maxHeartbeats 700000 in
lemma remNetPerm_from_seam_false (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (ω : SwCfg d L N hd) (z : Tor d L) :
    remNetPerm hL hd hN σ ω (Sum.inr (z, false)) =
      if ω (Sum.inr z) then Sum.inr (z, true) else Sum.inl (⟨0, numLayers_pos hd hN⟩, z) := by
  change remBasePerm hd hN σ (swPerm hL hd ω (Sum.inr (z, false))) = _
  cases h : ω (Sum.inr z) <;> simp [swPerm, remBasePerm, h]

set_option maxHeartbeats 700000 in
/-- Key seam-swap cycle correspondence: under `σ = Equiv.swap x y`, if `ω` realizes `γ`, then
`remPeriodPerm σ ω` fixes `occAfter γ` as a closed `j`-cycle, preserves `vRem γ`, and
`cycleLen (torusPerm ω) x = j + cycleLen (remPeriodPerm σ ω) y`. -/
theorem remPeriodPerm_cycle_eq (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {ω : SwCfg d L N hd} (hω : γ.realizes ω) :
    let σ := Equiv.swap x y
    let π := torusPerm hL hd ω
    let πr := remPeriodPerm hL hd hN σ ω
    (∀ z ∈ γ.occAfter, πr z ∈ γ.occAfter) ∧
    (∀ z ∈ γ.vRem, πr z ∈ γ.vRem) ∧
    cycleLen π x = j + cycleLen πr y := by
  intro σ π πr
  have hocc : ∀ z ∈ γ.occAfter, πr z ∈ γ.occAfter := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
    have h1 : π (γ.pos a ⟨0, by omega⟩) ∈ γ.occBefore := by
      rw [γ.realizes_torusPerm hω a]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    rw [← γ.occBefore_eq_swap_occAfter]
    exact Finset.mem_image.mpr ⟨π (γ.pos a ⟨0, by omega⟩), h1, rfl⟩
  have hvrem : ∀ z ∈ γ.vRem, πr z ∈ γ.vRem := by
    intro z hz
    rw [vRem, Finset.mem_sdiff] at hz ⊢
    refine ⟨Finset.mem_univ _, fun hmem => hz.2 ?_⟩
    -- Since `πr` is injective and maps `occAfter` into `occAfter`, `occAfter.image πr = occAfter`:
    have himg : γ.occAfter.image πr = γ.occAfter :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hocc)
        (by rw [Finset.card_image_of_injective _ πr.injective])
    rw [← himg] at hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
    exact πr.injective hu_eq ▸ hu
  refine ⟨hocc, hvrem, ?_⟩
  set ℓ := cycleLen πr y
  obtain ⟨hℓpos, _, hℓeq, hℓmin⟩ := cycleLen_spec πr y
  -- Show `(πr)^[k] y ∈ vRem` for all `k`:
  have hiter_vRem : ∀ k : ℕ, ((πr : Tor d L → Tor d L)^[k]) y ∈ γ.vRem := by
    intro k; induction k with
    | zero => simpa using γ.y_mem_vRem
    | succ k ih => rw [Function.iterate_succ_apply']; exact hvrem _ ih
  -- Show `(π)^[k] y = (πr)^[k] y` for `0 ≤ k < ℓ`, and `(π)^[ℓ] y = x`:
  have hagree : ∀ k : ℕ, k < ℓ → ((π : Tor d L → Tor d L)^[k]) y = ((πr : Tor d L → Tor d L)^[k]) y := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
      set u := ((πr : Tor d L → Tor d L)^[k]) y
      have hu_vrem : u ∈ γ.vRem := hiter_vRem k
      -- `π u ≠ y` (because `π u ∈ occBefore → u ∈ occAfter`, contradicting `u ∈ vRem`):
      have hπu_ne_y : π u ≠ y := by
        intro hEq
        have h1 : π (γ.pos ⟨j - 1, by have := γ.hj1; omega⟩ ⟨0, by omega⟩) = y := by
          rw [γ.realizes_torusPerm hω]; exact γ.hend
        have hu_eq : u = γ.pos ⟨j - 1, by have := γ.hj1; omega⟩ ⟨0, by omega⟩ := π.injective (hEq.trans h1.symm)
        exact (Finset.mem_sdiff.mp hu_vrem).2 (hu_eq ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      -- `π u ≠ x` (otherwise `πr u = σ x = y`, contradicting minimality of `ℓ`):
      have hπu_ne_x : π u ≠ x := by
        intro hEq
        have hret : ((πr : Tor d L → Tor d L)^[k + 1]) y = y := by
          rw [Function.iterate_succ_apply']; change σ (π u) = y; rw [hEq]; exact Equiv.swap_apply_left x y
        exact (Nat.not_le_of_gt hk) (hℓmin (k + 1) (Nat.succ_pos k) hret)
      exact (Equiv.swap_apply_of_ne_of_ne hπu_ne_x hπu_ne_y).symm
  have hπ_ℓ : ((π : Tor d L → Tor d L)^[ℓ]) y = x := by
    have hprev := hagree (ℓ - 1) (by omega)
    have h1 : ((πr : Tor d L → Tor d L)^[ℓ]) y = σ (π (((π : Tor d L → Tor d L)^[ℓ - 1]) y)) := by
      rw [hprev, show ℓ = (ℓ - 1) + 1 by omega, Function.iterate_succ_apply']; rfl
    rw [hℓeq] at h1
    have h2 : σ.symm y = π (((π : Tor d L → Tor d L)^[ℓ - 1]) y) := by
      exact (Equiv.symm_apply_eq σ).mpr h1
    rw [show ℓ = (ℓ - 1) + 1 by omega, Function.iterate_succ_apply', ← h2]
    exact Equiv.swap_apply_right x y
  -- Combine with `(π)^[j] x = y`:
  obtain ⟨hpre, hj_y⟩ := γ.realizes_torusPerm_iterate hω
  have hclose : ((π : Tor d L → Tor d L)^[j + ℓ]) x = x := by
    rw [add_comm, Function.iterate_add_apply, hj_y, hπ_ℓ]
  have hmin : ∀ m : ℕ, 0 < m → m < j + ℓ → ((π : Tor d L → Tor d L)^[m]) x ≠ x := by
    intro m hm0 hm_lt
    by_cases hmj : m < j
    · rw [hpre m hmj]; exact (γ.hint ⟨m, hmj⟩ hm0).1
    · push Not at hmj
      rw [show m = (m - j) + j by omega, Function.iterate_add_apply, hj_y, hagree (m - j) (by omega)]
      intro hEq
      have hm_vrem := hiter_vRem (m - j)
      rw [hEq] at hm_vrem
      exact (Finset.mem_sdiff.mp hm_vrem).2 γ.x_mem_occAfter
  obtain ⟨hlx0, _, hlx_eq, hlx_min⟩ := cycleLen_spec π x
  exact le_antisymm
    (by by_contra hgt; push Not at hgt; exact (Nat.not_le_of_gt hgt) (hlx_min (j + ℓ) (by omega) hclose))
    (by by_contra hlt; push Not at hlt; exact hmin (cycleLen π x) hlx0 hlt hlx_eq)

/-! ## Section 3: Exact Conditioned Measure `remMass`, `remProb`, `remExp` -/

set_option maxHeartbeats 700000 in
/-- Conditioned switch mass on `isRemCfg γ`: free switches are i.i.d. `swProb β q`. -/
def remMass (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ) (ω : SwCfg d L N hd) : ℝ :=
  if γ.isRemCfg ω then
    ∏ i ∈ γ.freeSw, if ω i then swProb β q i else 1 - swProb β q i
  else 0

set_option maxHeartbeats 700000 in
def remProb (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ)
    (P : SwCfg d L N hd → Prop) : ℝ :=
  ∑ ω : SwCfg d L N hd, if P ω then γ.remMass β q ω else 0

set_option maxHeartbeats 700000 in
def remExp (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ)
    (f : SwCfg d L N hd → ℝ) : ℝ :=
  ∑ ω : SwCfg d L N hd, γ.remMass β q ω * f ω

set_option maxHeartbeats 700000 in
lemma remMass_nonneg (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ω : SwCfg d L N hd) :
    0 ≤ γ.remMass β q ω := by
  unfold remMass; split_ifs
  · apply Finset.prod_nonneg; intro i _
    have h := swProb_mem_Icc (L := L) hβ hN hq0 hq1 i
    split_ifs <;> linarith
  · exact le_rfl

set_option maxHeartbeats 700000 in
/-- Canonical bijection between free-switch assignments and `isRemCfg γ`. -/
def extendFree (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (u : γ.freeSw → Bool) : SwCfg d L N hd :=
  fun i =>
    if hi : i ∈ γ.freeSw then u ⟨i, hi⟩
    else match i with
    | Sum.inl e =>
      if h : ∃ p : Fin j × Fin (numLayers d N), γ.fixedEdgeOf p.1 p.2 = e then
        γ.jumpBit h.choose.1 h.choose.2
      else false
    | Sum.inr _ => true

set_option maxHeartbeats 700000 in
lemma isRemCfg_extendFree (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (u : γ.freeSw → Bool) :
    γ.isRemCfg (γ.extendFree u) := by
  constructor
  · intro a s
    have hnot : (Sum.inl (γ.fixedEdgeOf a s) : SwIdx d L N hd) ∉ γ.freeSw := by
      simp only [freeSw, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, fixedSw,
        Finset.mem_union, Finset.mem_image]
      left; exact ⟨γ.fixedEdgeOf a s, Finset.mem_image.mpr ⟨(a, s), Finset.mem_univ _, rfl⟩, rfl⟩
    unfold extendFree; simp only [hnot, dite_false]
    have hex : ∃ p : Fin j × Fin (numLayers d N), γ.fixedEdgeOf p.1 p.2 = γ.fixedEdgeOf a s :=
      ⟨(a, s), rfl⟩
    simp only [hex, dite_true]
    have heq : hex.choose = (a, s) := γ.fixedEdgeOf_injective hex.choose_spec
    rw [heq]
  · intro z hz
    have hnot : (Sum.inr z : SwIdx d L N hd) ∉ γ.freeSw := by
      simp only [freeSw, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, fixedSw,
        Finset.mem_union, Finset.mem_image]
      right; exact ⟨z, hz, rfl⟩
    simp [extendFree, hnot]

set_option maxHeartbeats 700000 in
lemma extendFree_eq_of_isRemCfg (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω) :
    γ.extendFree (fun i : γ.freeSw => ω i.1) = ω := by
  funext i
  by_cases hi : i ∈ γ.freeSw
  · simp [extendFree, hi]
  · have hfix : i ∈ γ.fixedSw := by
      simp only [freeSw, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi; exact hi
    simp only [fixedSw, Finset.mem_union, Finset.mem_image] at hfix
    rcases hfix with ⟨e, he, rfl⟩ | ⟨z, hz, rfl⟩
    · rcases Finset.mem_image.mp he with ⟨⟨a, s⟩, _, rfl⟩
      unfold extendFree; simp only [hi, dite_false]
      have hex : ∃ p : Fin j × Fin (numLayers d N), γ.fixedEdgeOf p.1 p.2 = γ.fixedEdgeOf a s :=
        ⟨(a, s), rfl⟩
      simp only [hex, dite_true]
      have heq : hex.choose = (a, s) := γ.fixedEdgeOf_injective hex.choose_spec
      rw [heq, hω.1 a s]
    · simp [extendFree, hi, hω.2 z hz]

set_option maxHeartbeats 700000 in
lemma sum_remMass_eq_one (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ) :
    ∑ ω : SwCfg d L N hd, γ.remMass β q ω = 1 := by
  have hbij : ∑ ω : SwCfg d L N hd, γ.remMass β q ω =
      ∑ u : γ.freeSw → Bool, ∏ i : γ.freeSw, if u i then swProb β q i.1 else 1 - swProb β q i.1 := by
    rw [← Finset.sum_filter_of_ne (p := fun ω => γ.isRemCfg ω) (fun ω _ hne => by
      by_contra hn; exact hne (by simp [remMass, hn]))]
    refine Finset.sum_bij (fun ω _ => fun i : γ.freeSw => ω i.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ω₁ h1 ω₂ h2 heq
      rw [← γ.extendFree_eq_of_isRemCfg (Finset.mem_filter.mp h1).2,
          ← γ.extendFree_eq_of_isRemCfg (Finset.mem_filter.mp h2).2, heq]
    · intro u _
      refine ⟨γ.extendFree u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.isRemCfg_extendFree u⟩, ?_⟩
      funext i; simp [extendFree, i.2]
    · intro ω hω
      simp only [remMass, (Finset.mem_filter.mp hω).2, ite_true]
      exact (Finset.prod_coe_sort γ.freeSw _).symm
  rw [hbij, ← Fintype.prod_sum (fun (i : γ.freeSw) (b : Bool) => if b then swProb β q i.1 else 1 - swProb β q i.1)]
  apply Finset.prod_eq_one; intro i _; simp [Fintype.sum_bool]

set_option maxHeartbeats 700000 in
lemma remProb_nonneg (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : SwCfg d L N hd → Prop) :
    0 ≤ γ.remProb β q P :=
  Finset.sum_nonneg (fun ω _ => by by_cases h : P ω <;> simp [h, γ.remMass_nonneg hβ hq0 hq1 ω])

set_option maxHeartbeats 700000 in
lemma remProb_le_one (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : SwCfg d L N hd → Prop) :
    γ.remProb β q P ≤ 1 := by
  calc γ.remProb β q P
      ≤ ∑ ω : SwCfg d L N hd, γ.remMass β q ω :=
        Finset.sum_le_sum (fun ω _ => by by_cases h : P ω <;> simp [h, γ.remMass_nonneg hβ hq0 hq1 ω])
    _ = 1 := γ.sum_remMass_eq_one β q

set_option maxHeartbeats 700000 in
lemma remProb_mono (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {P Q : SwCfg d L N hd → Prop}
    (hPQ : ∀ ω, P ω → Q ω) : γ.remProb β q P ≤ γ.remProb β q Q :=
  Finset.sum_le_sum (fun ω _ => by
    by_cases hp : P ω
    · simp [hp, hPQ ω hp]
    · by_cases hq : Q ω <;> simp [hp, hq, γ.remMass_nonneg hβ hq0 hq1 ω])

set_option maxHeartbeats 700000 in
lemma remExp_mono (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f g : SwCfg d L N hd → ℝ}
    (hfg : ∀ ω, γ.isRemCfg ω → f ω ≤ g ω) : γ.remExp β q f ≤ γ.remExp β q g :=
  Finset.sum_le_sum (fun ω _ => by
    by_cases hω : γ.isRemCfg ω
    · exact mul_le_mul_of_nonneg_left (hfg ω hω) (γ.remMass_nonneg hβ hq0 hq1 ω)
    · simp [remMass, hω])

set_option maxHeartbeats 700000 in
lemma remExp_nonneg (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : SwCfg d L N hd → ℝ}
    (hf : ∀ ω, γ.isRemCfg ω → 0 ≤ f ω) : 0 ≤ γ.remExp β q f :=
  Finset.sum_nonneg (fun ω _ => by
    by_cases hω : γ.isRemCfg ω
    · exact mul_nonneg (γ.remMass_nonneg hβ hq0 hq1 ω) (hf ω hω)
    · simp [remMass, hω])

set_option maxHeartbeats 700000 in
lemma cfgProb_realizes_edge_sum (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β q : ℝ) (E : SwCfg d L N hd → Prop)
    (hE_edge : ∀ ω₁ ω₂ : SwCfg d L N hd, (∀ e, ω₁ (Sum.inl e) = ω₂ (Sum.inl e)) → (E ω₁ ↔ E ω₂)) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => γ.realizes ω ∧ E ω) =
      ∑ ωe : EdgeCfg d L N hd,
        if (γ.realizes (mkSwCfg ωe (fun _ => true)) ∧ E (mkSwCfg ωe (fun _ => true))) then
          edgeMass β ωe
        else 0 := by
    unfold cfgProb
    let eSw : SwCfg d L N hd ≃ EdgeCfg d L N hd × (Tor d L → Bool) :=
      { toFun := fun ω => (fun e => ω (Sum.inl e), fun z => ω (Sum.inr z))
        invFun := fun p => mkSwCfg p.1 p.2
        left_inv := fun ω => by funext i; cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp eSw.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ωe _
    have hsplit_mass : ∀ ωp : Tor d L → Bool,
        cfgMass β q (mkSwCfg ωe ωp) = edgeMass β ωe * ∏ z : Tor d L, if ωp z then q else 1 - q := by
      intro ωp; unfold cfgMass edgeMass
      rw [Fintype.prod_sum_type]; rfl
    have hiff_p : ∀ ωp : Tor d L → Bool,
        (γ.realizes (mkSwCfg ωe ωp) ∧ E (mkSwCfg ωe ωp)) ↔
        (γ.realizes (mkSwCfg ωe (fun _ => true)) ∧ E (mkSwCfg ωe (fun _ => true))) := fun ωp =>
      and_congr Iff.rfl (hE_edge _ _ (fun _ => rfl))
    simp_rw [eSw, Equiv.coe_fn_symm_mk, hiff_p, hsplit_mass]
    by_cases hcond : γ.realizes (mkSwCfg ωe (fun _ => true)) ∧ E (mkSwCfg ωe (fun _ => true))
    · simp only [hcond, true_and, ite_true, ← Finset.mul_sum]
      have hpin1 : ∑ ωp : Tor d L → Bool, ∏ z : Tor d L, (if ωp z then q else 1 - q) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Tor d L) (b : Bool) => if b then q else 1 - q)]
        apply Finset.prod_eq_one; intro _ _; simp [Fintype.sum_bool]
      rw [hpin1, mul_one]
    · simp [hcond]

set_option maxHeartbeats 700000 in
/-- Exact product factorization for any edge-only event `E` (independent of soft-pin bits):
`cfgProb β q (fun ω => γ.realizes ω ∧ E ω) = γ.ordWeight β * γ.remProb β q E`. -/
theorem cfgProb_realizes_and_edgeEvent (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β q : ℝ) (E : SwCfg d L N hd → Prop)
    (hE_edge : ∀ ω₁ ω₂ : SwCfg d L N hd, (∀ e, ω₁ (Sum.inl e) = ω₂ (Sum.inl e)) → (E ω₁ ↔ E ω₂)) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => γ.realizes ω ∧ E ω) =
      γ.ordWeight β * γ.remProb β q E := by
  have hrem_edge : γ.remProb β q E =
      ∑ ωe : EdgeCfg d L N hd,
        if (γ.realizes (mkSwCfg ωe (fun _ => true)) ∧ E (mkSwCfg ωe (fun _ => true))) then
          ∏ e ∈ Finset.univ \ γ.fixedEdges, if ωe e then pEdge β N else 1 - pEdge β N
        else 0 := by
    unfold remProb remMass
    let eSw : SwCfg d L N hd ≃ EdgeCfg d L N hd × (Tor d L → Bool) :=
      { toFun := fun ω => (fun e => ω (Sum.inl e), fun z => ω (Sum.inr z))
        invFun := fun p => mkSwCfg p.1 p.2
        left_inv := fun ω => by funext i; cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp eSw.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ωe _
    have hfree_split : γ.freeSw = (Finset.univ \ γ.fixedEdges).image Sum.inl ∪ γ.vRem.image Sum.inr := by
      ext i; cases i with
      | inl e => simp [freeSw, fixedSw]
      | inr z => simp [freeSw, fixedSw, vRem]
    have hfree_disj : Disjoint ((Finset.univ \ γ.fixedEdges).image Sum.inl) (γ.vRem.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    have hprod_split : ∀ ωp : Tor d L → Bool,
        (∏ i ∈ γ.freeSw, if mkSwCfg ωe ωp i then swProb β q i else 1 - swProb β q i) =
        (∏ e ∈ Finset.univ \ γ.fixedEdges, if ωe e then pEdge β N else 1 - pEdge β N) *
        (∏ z ∈ γ.vRem, if ωp z then q else 1 - q) := by
      intro ωp; rw [hfree_split, Finset.prod_union hfree_disj,
        Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
      rfl
    have hE_eq : ∀ ωp, E (mkSwCfg ωe ωp) ↔ E (mkSwCfg ωe (fun _ => true)) :=
      fun ωp => hE_edge _ _ (fun _ => rfl)
    by_cases hcond : γ.realizes (mkSwCfg ωe (fun _ => true)) ∧ E (mkSwCfg ωe (fun _ => true))
    · simp only [hcond, true_and, ite_true]
      have hterm : ∀ ωp : Tor d L → Bool,
          (if E (mkSwCfg ωe ωp) then
            if γ.isRemCfg (mkSwCfg ωe ωp) then
              ∏ i ∈ γ.freeSw, if mkSwCfg ωe ωp i then swProb β q i else 1 - swProb β q i
            else 0
          else 0) =
          (∏ e ∈ Finset.univ \ γ.fixedEdges, if ωe e then pEdge β N else 1 - pEdge β N) *
          (if ∀ z ∈ γ.occAfter, ωp z = true then ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) := by
        intro ωp
        have h1 : E (mkSwCfg ωe ωp) := (hE_eq ωp).mpr hcond.2
        have h2 : γ.realizes (mkSwCfg ωe ωp) := hcond.1
        simp only [h1, ite_true, isRemCfg, h2, true_and, hprod_split]
        simp only [mkSwCfg, Sum.elim_inr]
        rw [mul_ite, mul_zero] <;> congr 1
      simp only [eSw, Equiv.coe_fn_symm_mk]
      simp_rw [hterm, ← Finset.mul_sum]
      have hpin_vrem : ∑ ωp : Tor d L → Bool,
          (if ∀ z ∈ γ.occAfter, ωp z = true then ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) = 1 := by
        rw [← Finset.sum_filter_of_ne (p := fun ωp : Tor d L → Bool => ∀ z ∈ γ.occAfter, ωp z = true)
          (fun _ _ hne => by by_contra hn; exact hne (by simp [hn]))]
        let eP : (γ.vRem → Bool) → (Tor d L → Bool) := fun u z => if hz : z ∈ γ.vRem then u ⟨z, hz⟩ else true
        have hbij : ∑ ωp ∈ Finset.univ.filter (fun ωp : Tor d L → Bool => ∀ z ∈ γ.occAfter, ωp z = true),
            (if ∀ z ∈ γ.occAfter, ωp z = true then ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) =
            ∑ u : γ.vRem → Bool, ∏ z : γ.vRem, if u z then q else 1 - q := by
          refine Finset.sum_bij (fun ωp _ => fun z : γ.vRem => ωp z.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ω₁ h1 ω₂ h2 heq
            funext z
            by_cases hz : z ∈ γ.occAfter
            · rw [(Finset.mem_filter.mp h1).2 z hz, (Finset.mem_filter.mp h2).2 z hz]
            · exact congrFun heq ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩
          · intro u _
            refine ⟨eP u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩, ?_⟩
            · have : z ∉ γ.vRem := by simp [vRem, hz]
              simp [eP, this]
            · funext z; simp [eP, z.2]
          · intro ωp hωp
            rw [if_pos (Finset.mem_filter.mp hωp).2]
            exact (Finset.prod_coe_sort γ.vRem _).symm
        rw [hbij, ← Fintype.prod_sum (fun (_ : γ.vRem) (b : Bool) => if b then q else 1 - q)]
        apply Finset.prod_eq_one; intro _ _; simp [Fintype.sum_bool]
      rw [hpin_vrem, mul_one]
    · simp only [hcond, ite_false]
      apply Finset.sum_eq_zero; intro ωp _
      simp only [eSw, Equiv.coe_fn_symm_mk]
      by_cases hE : E (mkSwCfg ωe ωp)
      · have hnr : ¬ γ.realizes (mkSwCfg ωe ωp) := fun hr => hcond ⟨hr, (hE_eq ωp).mp hE⟩
        simp [hE, isRemCfg, hnr]
      · simp [hE]
  rw [γ.cfgProb_realizes_edge_sum β q E hE_edge, hrem_edge, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ωe _
  by_cases hcond : γ.realizes (mkSwCfg ωe (fun _ => true)) ∧ E (mkSwCfg ωe (fun _ => true))
  · simp only [hcond, true_and, ite_true]
    unfold edgeMass
    rw [← Finset.prod_sdiff (Finset.subset_univ γ.fixedEdges), mul_comm]
    congr 1
    unfold ordWeight fixedEdges
    rw [Finset.prod_image (fun a _ b _ h => γ.fixedEdgeOf_injective h)]
    apply Finset.prod_congr rfl; intro p _
    have hbit := hcond.1 p.1 p.2
    change ωe (γ.fixedEdgeOf p.1 p.2) = γ.jumpBit p.1 p.2 at hbit
    rw [hbit]
  · simp [hcond]

/-! ## Section 4: Step 1 Avoidance Bound & Step 2 Cycle-Survival Identity -/

set_option maxHeartbeats 700000 in
/-- Vertices of `VNet d L N` on cycles of `remNetPerm (Equiv.swap x y) ω` avoiding `P`. -/
def remBlockedSet (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) : Finset (VNet d L N) :=
  Finset.univ.filter (fun v => ∀ k : ℕ, ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[k]) v ∉ P)

set_option maxHeartbeats 700000 in
/-- Torus vertices at layer `s` belonging to `remBlockedSet`. -/
def remBlockedAtLayer (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (P : Finset (VNet d L N)) (s : Fin (numLayers d N)) (ω : SwCfg d L N hd) : Finset (Tor d L) :=
  Finset.univ.filter (fun z => Sum.inl (s, z) ∈ remBlockedSet hL hd hN σ P ω)

set_option maxHeartbeats 700000 in
/-- Permanent Step-1 pin set: soft pins plus the seam wire `w = (0, y)`. -/
def step1BasePins (γ : GoodTraj d L N j hL hd hN x y M' K_jump) : Finset (VNet d L N) :=
  softPins d L N ∪ {Sum.inl (⟨0, numLayers_pos hd hN⟩, y)}

set_option maxHeartbeats 700000 in
/-- Torus vertices at layer `s` avoiding soft pins AND the seam wire `w = (0, y)`. -/
def remBlockedEAt (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (s : Fin (numLayers d N)) (ω : SwCfg d L N hd) : Finset (Tor d L) :=
  remBlockedAtLayer hL hd hN (Equiv.swap x y) γ.step1BasePins s ω

set_option maxHeartbeats 700000 in
/-- `remBlockedAtLayer` is always disjoint from `occAt γ s` on `isRemCfg γ ω` (since `occAfter` is soft-pinned). -/
lemma remBlockedAtLayer_disjoint_occAt (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {P : Finset (VNet d L N)} (hsoft : softPins d L N ⊆ P)
    {ω : SwCfg d L N hd} (hω : γ.isRemCfg ω) (s : Fin (numLayers d N)) :
    Disjoint (remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω) (γ.occAt s) := by
  rw [Finset.disjoint_left]; intro z hz hocc
  rcases Finset.mem_image.mp hocc with ⟨a, _, rfl⟩
  have hblk := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
  set σ := Equiv.swap x y
  -- Advance from `(0, γ.pos a 0)` to `(s, γ.pos a s)` in `s.val` steps, then to seam in `numLayers - s.val` steps:
  have hto_s := remNetPerm_iterate_inl hL hd hN σ ω s.val s.isLt (γ.pos a ⟨0, by omega⟩)
  rw [γ.realizes_segPerm hω.1 a s.val s.isLt.le] at hto_s
  have hto_seam := remNetPerm_period_from_zero hL hd hN σ ω (γ.pos a ⟨0, by omega⟩)
  have hcomp : ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[numLayers d N - s.val + 1])
      (Sum.inl (s, γ.pos a s.castSucc)) =
      Sum.inr (remPeriodPerm hL hd hN σ ω (γ.pos a ⟨0, by omega⟩), true) := by
    have hstep1 : ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[numLayers d N - s.val])
        (Sum.inl (s, γ.pos a s.castSucc)) =
        Sum.inr (remPeriodPerm hL hd hN σ ω (γ.pos a ⟨0, by omega⟩), false) := by
      change _ = Sum.inl (s, γ.pos a s.castSucc) at hto_s
      rw [← hto_s, ← Function.iterate_add_apply,
        show numLayers d N - s.val + s.val = numLayers d N by omega]
      exact hto_seam
    rw [Function.iterate_succ_apply', hstep1, remNetPerm_from_seam_false]
    have hmem_occ : remPeriodPerm hL hd hN σ ω (γ.pos a ⟨0, by omega⟩) ∈ γ.occAfter :=
      (γ.remPeriodPerm_cycle_eq hω.1).1 _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [hω.2 _ hmem_occ]; rfl
  have hmemP : Sum.inr (remPeriodPerm hL hd hN σ ω (γ.pos a ⟨0, by omega⟩), true) ∈ P :=
    hsoft (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  exact hblk (numLayers d N - s.val + 1) (hcomp ▸ hmemP)

set_option maxHeartbeats 700000 in
/-- First hitting step of `P` along `remNetPerm σ ω`. -/
def remHitStep (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (v : VNet d L N) : ℕ :=
  if h : ∃ k : ℕ, 0 < k ∧ ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[k]) v ∈ P
  then Nat.find h else 0

set_option maxHeartbeats 700000 in
/-- Next pin vertex hit from `v` under `remNetPerm σ ω`. -/
def remNextPinV (hL : Even L) (hd : 0 < d) (hN : 0 < N) (σ : Equiv.Perm (Tor d L))
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (v : VNet d L N) : VNet d L N :=
  ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[remHitStep hL hd hN σ P ω v]) v

set_option maxHeartbeats 700000 in
/-- Step 1 return rate for a test set `T₀` at slice `s_l` (with permanent pin at `w = (0, y)`). -/
def remReturnRateStep1 (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) : ℝ :=
  (∑ z ∈ T₀, γ.remProb β q (fun ω =>
    remNextPinV hL hd hN (Equiv.swap x y) (γ.step1BasePins ∪ testPins s_l T₀) ω (Sum.inl (s_l, z)) ∈
      testPins s_l T₀)) / (T₀.card : ℝ)

set_option maxHeartbeats 700000 in
/-- Step 2 return rate for the single seam-wire test pin `w = (0, y)` (soft pins everywhere on `vRem`). -/
def remReturnRateStep2 (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ) : ℝ :=
  γ.remProb β q (fun ω =>
    remNextPinV hL hd hN (Equiv.swap x y) γ.step1BasePins ω (Sum.inl (⟨0, numLayers_pos hd hN⟩, y)) =
      Sum.inl (⟨0, numLayers_pos hd hN⟩, y))

end GoodTraj

end
end TothOCW
