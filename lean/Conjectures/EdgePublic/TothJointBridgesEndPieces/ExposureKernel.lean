import Mathlib
import Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork

/-!
# Exposed Layer Transition Matrices and Killed Return Kernel

Defines the block-diagonal extended layer transition matrix `extLayerMat` on `Tor d L`,
the ordinary matching RW layer matrix `rwLayerMat`, the single-period matrix `Kext`,
the killed operator `Uext = (1 - q) • Kext`, the Dirichlet form `dirichletT`, and extracts
`KilledData` from `TothKilledReturnKernelAndDissipation`.
-/

namespace TothJBE

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-- Cyclic next layer `(s + 1) mod (2*d*N)`. -/
def nextLayer {d N : ℕ} (s : Fin (numLayers d N)) : Fin (numLayers d N) :=
  if h : s.val + 1 < numLayers d N then ⟨s.val + 1, h⟩
  else ⟨0, Nat.zero_lt_of_lt s.isLt⟩

/-- Cyclic layer `k` steps after `s₀`. -/
def cycLayer {d N : ℕ} (s₀ : Fin (numLayers d N)) (k : ℕ) : Fin (numLayers d N) :=
  ⟨(s₀.val + k) % numLayers d N, Nat.mod_lt _ (Nat.zero_lt_of_lt s₀.isLt)⟩

lemma cycLayer_zero {d N : ℕ} (s₀ : Fin (numLayers d N)) : cycLayer s₀ 0 = s₀ := by
  apply Fin.ext
  simp [cycLayer, Nat.mod_eq_of_lt s₀.isLt]

lemma cycLayer_succ {d N : ℕ} (s₀ : Fin (numLayers d N)) (k : ℕ) :
    cycLayer s₀ (k + 1) = nextLayer (cycLayer s₀ k) := by
  apply Fin.ext
  let S := numLayers d N
  have hS : 0 < S := Nat.zero_lt_of_lt s₀.isLt
  let r := (s₀.val + k) % S
  have hr : r < S := Nat.mod_lt _ hS
  have hmod : (s₀.val + (k + 1)) % S = (r + 1) % S := by
    change (s₀.val + (k + 1)) % S = ((s₀.val + k) % S + 1) % S
    rw [show s₀.val + (k + 1) = (s₀.val + k) + 1 by omega]
    simp [Nat.add_mod]
  change (s₀.val + (k + 1)) % S = (if h : r + 1 < S then (⟨r + 1, h⟩ : Fin S) else ⟨0, hS⟩).val
  rw [hmod]
  by_cases hlt : r + 1 < S
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · have heq : r + 1 = S := by omega
    simp [heq]

/-- Inner product on `Tor d L → ℝ`. -/
def ipT {d L : ℕ} [NeZero L] (v w : Tor d L → ℝ) : ℝ :=
  ∑ x : Tor d L, v x * w x

lemma ipT_comm {d L : ℕ} [NeZero L] (v w : Tor d L → ℝ) : ipT v w = ipT w v := by
  unfold ipT; apply Finset.sum_congr rfl; intro x _; ring

lemma ipT_mulVec {d L : ℕ} [NeZero L] (A : Matrix (Tor d L) (Tor d L) ℝ) (v w : Tor d L → ℝ) :
    ipT (A *ᵥ v) w = ipT v (Aᵀ *ᵥ w) := by
  unfold ipT
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Indicator vector `η` of `T₀ ⊆ Tor d L`. -/
def etaT {d L : ℕ} (T₀ : Finset (Tor d L)) : Tor d L → ℝ :=
  fun x => if x ∈ T₀ then 1 else 0

/-- Switches touching a blocked set `B ⊆ VNet`. -/
def usedSw {d L N : ℕ} [NeZero L] {hd : 0 < d} (B : Finset (VNet d L N)) :
    Finset (SwIdx d L N hd) :=
  Finset.univ.filter (fun j => portA j ∈ B ∨ portB j ∈ B)

/-- Complete exposure data `(blockedSet P ω, used_bits)`. -/
def exposureOf {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) :
    Finset (VNet d L N) × Finset (SwIdx d L N hd × Bool) :=
  let B := blockedSet hL hd hN P ω
  (B, (usedSw B).image (fun j => (j, ω j)))

lemma blockedSet_inv {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (v : VNet d L N) :
    netPerm hL hd hN ω v ∈ blockedSet hL hd hN P ω ↔ v ∈ blockedSet hL hd hN P ω := by
  set f := netPerm hL hd hN ω
  simp only [blockedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k
    cases k with
    | zero =>
      obtain ⟨hpos, _, hcy, _⟩ := cycleLen_spec f v
      have hsub : ((f : VNet d L N → VNet d L N)^[cycleLen f v - 1]) (f v) = v := by
        rw [← Function.iterate_succ_apply,
          show (cycleLen f v - 1).succ = cycleLen f v by omega, hcy]
      have hh := h (cycleLen f v - 1)
      change ((f : VNet d L N → VNet d L N)^[cycleLen f v - 1]) (f v) ∉ P at hh
      rwa [hsub] at hh
    | succ k =>
      simpa [Function.iterate_succ_apply] using h k
  · intro h k
    simpa [Function.iterate_succ_apply] using h (k + 1)

lemma blockedSet_disjoint_P {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) {v : VNet d L N} (hv : v ∈ P) :
    v ∉ blockedSet hL hd hN P ω := by
  simp only [blockedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
  exact ⟨0, by simpa using hv⟩

/-- Seam-false vertex `inr (x, false)` is blocked iff layer-`0` vertex `inl (0, x)` is blocked,
and in that case the soft-pin switch at `x` is `false` (for any `P ⊇ softPins`). -/
lemma seam_blocked_iff_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P) (ω : SwCfg d L N hd) (x : Tor d L) :
    (Sum.inr (x, false) ∈ blockedSet hL hd hN P ω → ω (Sum.inr x) = false) ∧
    (Sum.inr (x, false) ∈ blockedSet hL hd hN P ω ↔
      Sum.inl (⟨0, numLayers_pos hd hN⟩, x) ∈ blockedSet hL hd hN P ω) := by
  have hfalse : Sum.inr (x, false) ∈ blockedSet hL hd hN P ω → ω (Sum.inr x) = false := by
    intro hblk
    cases hx : ω (Sum.inr x)
    · rfl
    · exfalso
      have h1 := (blockedSet_inv hL hd hN P ω _).mpr hblk
      rw [netPerm_from_seam_false, hx] at h1
      exact blockedSet_disjoint_P hL hd hN P ω
        (hSoft (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)) h1
  refine ⟨hfalse, ?_⟩
  constructor
  · intro hblk
    have h1 := (blockedSet_inv hL hd hN P ω _).mpr hblk
    rw [netPerm_from_seam_false, hfalse hblk] at h1
    simpa using h1
  · intro hblk
    by_cases hx : ω (Sum.inr x) = true
    · exfalso
      have hprev : netPerm hL hd hN ω (Sum.inr (x, true)) = Sum.inl (⟨0, numLayers_pos hd hN⟩, x) := by
        rw [netPerm_from_seam_true, hx]; rfl
      have htrue_blk : Sum.inr (x, true) ∈ blockedSet hL hd hN P ω :=
        (blockedSet_inv hL hd hN P ω _).mp (hprev.symm ▸ hblk)
      exact blockedSet_disjoint_P hL hd hN P ω
        (hSoft (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)) htrue_blk
    · have hxf : ω (Sum.inr x) = false := Bool.eq_false_iff.mpr hx
      apply (blockedSet_inv hL hd hN P ω _).mp
      rw [netPerm_from_seam_false, hxf]
      simpa using hblk

lemma seam_blocked_iff {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) (x : Tor d L) :
    let P := softPins d L N ∪ testPins s₀ T₀
    (Sum.inr (x, false) ∈ blockedSet hL hd hN P ω → ω (Sum.inr x) = false) ∧
    (Sum.inr (x, false) ∈ blockedSet hL hd hN P ω ↔
      Sum.inl (⟨0, numLayers_pos hd hN⟩, x) ∈ blockedSet hL hd hN P ω) :=
  seam_blocked_iff_of hL hd hN Finset.subset_union_left ω x

/-- `layerPerm ω s` maps `blockedAtLayer P s ω` bijectively to `blockedAtLayer P (nextLayer s) ω`. -/
lemma layerPerm_mem_blockedAtLayer_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (x : Tor d L) :
    layerPerm hL hd ω s x ∈ blockedAtLayer hL hd hN P (nextLayer s) ω ↔
      x ∈ blockedAtLayer hL hd hN P s ω := by
  simp only [blockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and]
  have hinv := blockedSet_inv hL hd hN P ω (Sum.inl (s, x))
  rw [← hinv]
  simp only [netPerm, Equiv.Perm.mul_apply, swPerm, basePerm, Equiv.coe_fn_mk]
  unfold nextLayer
  by_cases hlt : s.val + 1 < numLayers d N
  · simp [hlt]
  · simp only [hlt, dite_false]
    exact (seam_blocked_iff_of hL hd hN hSoft ω _).2.symm

lemma layerPerm_mem_blockedAtLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (x : Tor d L) :
    let P := softPins d L N ∪ testPins s₀ T₀
    layerPerm hL hd ω s x ∈ blockedAtLayer hL hd hN P (nextLayer s) ω ↔
      x ∈ blockedAtLayer hL hd hN P s ω :=
  layerPerm_mem_blockedAtLayer_of hL hd hN Finset.subset_union_left ω s x

/-- Extended layer transition matrix on `Tor d L` (block-diagonal on `H_s → H_{s'}` ⊕ `B_s → B_{s'}`). -/
def extLayerMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x =>
    if x ∉ blockedAtLayer hL hd hN P s ω ∧
        mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω then
      if y = x then 1 - pEdge β N else if y = mate (layerM hd s) x then pEdge β N else 0
    else
      if y = layerPerm hL hd ω s x then 1 else 0

/-- Ordinary (unexposed) single-layer matching RW matrix on `Tor d L`. -/
def rwLayerMat {d L N : ℕ} [NeZero L] (hd : 0 < d) (β : ℝ) (s : Fin (numLayers d N)) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x =>
    if y = x then 1 - pEdge β N else if y = mate (layerM hd s) x then pEdge β N else 0

lemma extLayerMat_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (y x : Tor d L) :
    0 ≤ extLayerMat hL hd hN β P ω s y x := by
  unfold extLayerMat
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
  split_ifs <;> linarith

lemma extLayerMat_col_sum {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (x : Tor d L) :
    ∑ y : Tor d L, extLayerMat hL hd hN β P ω s y x = 1 := by
  unfold extLayerMat
  have hne : x ≠ mate (layerM hd s) x := (mate_ne hL (layerM hd s) x).symm
  by_cases h : x ∉ blockedAtLayer hL hd hN P s ω ∧
      mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω
  · have hsplit : ∀ y : Tor d L,
        (if x ∉ blockedAtLayer hL hd hN P s ω ∧
            mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω then
          if y = x then 1 - pEdge β N else if y = mate (layerM hd s) x then pEdge β N else 0
        else if y = layerPerm hL hd ω s x then 1 else 0) =
        (if y = x then 1 - pEdge β N else 0) + (if y = mate (layerM hd s) x then pEdge β N else 0) := by
      intro y
      simp only [h, and_self, not_false_eq_true, ite_true]
      by_cases hyx : y = x
      · subst hyx; simp [hne]
      · simp [hyx]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  · simp [h]

lemma extLayerMat_row_sum {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (y : Tor d L) :
    ∑ x : Tor d L, extLayerMat hL hd hN β P ω s y x = 1 := by
  set B := blockedAtLayer hL hd hN P s ω
  set m := layerM hd s
  set my := mate m y
  have hne : y ≠ my := (mate_ne hL m y).symm
  have hinv_y : mate m my = y := mate_invol hL m y
  have hpair : ∀ x : Tor d L, x ≠ y → x ≠ my → extLayerMat hL hd hN β P ω s y x = 0 := by
    intro x hxy hxmy
    unfold extLayerMat
    have hyx : y ≠ x := hxy.symm
    have hmx : y ≠ mate m x := by
      intro heq
      have := congrArg (mate m) heq
      rw [mate_invol hL] at this
      exact hxmy this.symm
    have hlp : y ≠ layerPerm hL hd ω s x := by
      unfold layerPerm
      dsimp only [Equiv.coe_fn_mk]
      split_ifs
      · exact hmx
      · exact hyx
    split_ifs <;> first | rfl | exact absurd ‹_› hyx | exact absurd ‹_› hmx | exact absurd ‹_› hlp
  have hsum2 : ∑ x : Tor d L, extLayerMat hL hd hN β P ω s y x =
      extLayerMat hL hd hN β P ω s y y + extLayerMat hL hd hN β P ω s y my := by
    rw [← Finset.sum_subset (s₁ := {y, my}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hpair x hx.1 hx.2
  rw [hsum2]
  unfold extLayerMat
  have hcond_eq : (my ∉ B ∧ mate m my ∉ B) ↔ (y ∉ B ∧ my ∉ B) := by
    rw [hinv_y, and_comm]
  by_cases h : y ∉ B ∧ my ∉ B
  · have h' : my ∉ B ∧ mate m my ∉ B := hcond_eq.mpr h
    have h1 : y ∉ blockedAtLayer hL hd hN P s ω ∧
        mate (layerM hd s) y ∉ blockedAtLayer hL hd hN P s ω := h
    have h2 : my ∉ blockedAtLayer hL hd hN P s ω ∧
        mate (layerM hd s) my ∉ blockedAtLayer hL hd hN P s ω := h'
    simp [h1, h2, hne, my, m, mate_invol hL]
  · have h' : ¬ (my ∉ B ∧ mate m my ∉ B) := mt hcond_eq.mp h
    have h1 : ¬ (y ∉ blockedAtLayer hL hd hN P s ω ∧
        mate (layerM hd s) y ∉ blockedAtLayer hL hd hN P s ω) := h
    have h2 : ¬ (my ∉ blockedAtLayer hL hd hN P s ω ∧
        mate (layerM hd s) my ∉ blockedAtLayer hL hd hN P s ω) := h'
    simp only [h1, h2, ite_false]
    have hlp1 : layerPerm hL hd ω s y = if ω (Sum.inl (edgeSwOf hL hd s y)) then my else y := rfl
    have hlp2 : layerPerm hL hd ω s my = if ω (Sum.inl (edgeSwOf hL hd s y)) then y else my := by
      unfold layerPerm
      dsimp only [Equiv.coe_fn_mk]
      rw [edgeSwOf_mate hL hd s y, hinv_y]
    rw [hlp1, hlp2]
    cases ω (Sum.inl (edgeSwOf hL hd s y))
    · simp [hne]
    · simp [hne]

/-- Block-diagonality of `extLayerMat`: it never maps a hole to a blocked site or vice versa. -/
lemma extLayerMat_block_diag_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (y x : Tor d L)
    (hdiff : (y ∈ blockedAtLayer hL hd hN P (nextLayer s) ω) ≠
      (x ∈ blockedAtLayer hL hd hN P s ω)) :
    extLayerMat hL hd hN β P ω s y x = 0 := by
  set B := blockedAtLayer hL hd hN P s ω
  set B' := blockedAtLayer hL hd hN P (nextLayer s) ω
  set m := layerM hd s
  set mx := mate m x
  unfold extLayerMat
  by_cases h : x ∉ B ∧ mx ∉ B
  · have h' : x ∉ blockedAtLayer hL hd hN P s ω ∧
        mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω := h
    have hxB' : x ∉ B' := by
      have h1 := (layerPerm_mem_blockedAtLayer_of hL hd hN hSoft ω s x).not.mpr h.1
      have h2 := (layerPerm_mem_blockedAtLayer_of hL hd hN hSoft ω s mx).not.mpr h.2
      unfold layerPerm at h1 h2
      dsimp only [Equiv.coe_fn_mk] at h1 h2
      rw [edgeSwOf_mate, mate_invol hL] at h2
      cases hω : ω (Sum.inl (edgeSwOf hL hd s x)) <;> simp_all [B', m, mx]
    have hmxB' : mx ∉ B' := by
      have h1 := (layerPerm_mem_blockedAtLayer_of hL hd hN hSoft ω s x).not.mpr h.1
      have h2 := (layerPerm_mem_blockedAtLayer_of hL hd hN hSoft ω s mx).not.mpr h.2
      unfold layerPerm at h1 h2
      dsimp only [Equiv.coe_fn_mk] at h1 h2
      rw [edgeSwOf_mate, mate_invol hL] at h2
      cases hω : ω (Sum.inl (edgeSwOf hL hd s x)) <;> simp_all [B', m, mx]
    have hyB' : y ∈ B' := by
      by_contra hy
      exact hdiff (propext ⟨fun hh => absurd hh hy, fun hh => absurd hh h.1⟩)
    have hyx : y ≠ x := fun heq => hxB' (heq ▸ hyB')
    have hymx : y ≠ mx := fun heq => hmxB' (heq ▸ hyB')
    simp [h', hyx, hymx, mx, m]
  · have h' : ¬ (x ∉ blockedAtLayer hL hd hN P s ω ∧
        mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω) := h
    simp only [h', ite_false]
    have hne : y ≠ layerPerm hL hd ω s x := by
      intro heq
      apply hdiff
      rw [heq]
      exact propext (layerPerm_mem_blockedAtLayer_of hL hd hN hSoft ω s x)
    simp [hne]

lemma extLayerMat_block_diag {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (y x : Tor d L)
    (hdiff : (y ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (nextLayer s) ω) ≠
      (x ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s ω)) :
    extLayerMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s y x = 0 :=
  extLayerMat_block_diag_of hL hd hN β Finset.subset_union_left ω s y x hdiff

/-- `extLayerMat` depends ONLY on `exposureOf P ω`! -/
lemma extLayerMat_eq_of_exposure {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) {ω₁ ω₂ : SwCfg d L N hd}
    (hexp : exposureOf hL hd hN P ω₁ = exposureOf hL hd hN P ω₂) (s : Fin (numLayers d N)) :
    extLayerMat hL hd hN β P ω₁ s = extLayerMat hL hd hN β P ω₂ s := by
  have hB : blockedSet hL hd hN P ω₁ = blockedSet hL hd hN P ω₂ := congrArg Prod.fst hexp
  have hBits : (usedSw (blockedSet hL hd hN P ω₁)).image (fun j => (j, ω₁ j)) =
      (usedSw (blockedSet hL hd hN P ω₂)).image (fun j => (j, ω₂ j)) := congrArg Prod.snd hexp
  have hAgree : ∀ j ∈ usedSw (blockedSet hL hd hN P ω₁), ω₁ j = ω₂ j := by
    intro j hj
    have hmem : (j, ω₁ j) ∈ (usedSw (blockedSet hL hd hN P ω₂)).image (fun j => (j, ω₂ j)) := by
      rw [← hBits]; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨j', _, hpair⟩
    have hjeq : j' = j := congrArg Prod.fst hpair
    subst hjeq
    exact (congrArg Prod.snd hpair).symm
  have hBs : blockedAtLayer hL hd hN P s ω₁ = blockedAtLayer hL hd hN P s ω₂ := by
    ext x; simp [blockedAtLayer, hB]
  ext y x
  unfold extLayerMat
  rw [hBs]
  by_cases h : x ∉ blockedAtLayer hL hd hN P s ω₂ ∧
      mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω₂
  · simp [h]
  · simp only [h, ite_false]
    have hj : Sum.inl (edgeSwOf hL hd s x) ∈ usedSw (blockedSet hL hd hN P ω₁) := by
      rw [hB]
      simp only [usedSw, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : x ∈ blockedAtLayer hL hd hN P s ω₂ ∨
          mate (layerM hd s) x ∈ blockedAtLayer hL hd hN P s ω₂ := by
        by_contra hcon; push Not at hcon; exact h hcon
      have hv1 : (Sum.inl (s, x) : VNet d L N) = portA (Sum.inl (edgeSwOf hL hd s x)) ∨
          Sum.inl (s, x) = portB (Sum.inl (edgeSwOf hL hd s x)) :=
        vertex_is_port hL hd (Sum.inl (s, x))
      have hv2 : (Sum.inl (s, mate (layerM hd s) x) : VNet d L N) =
            portA (Sum.inl (edgeSwOf hL hd s x)) ∨
          Sum.inl (s, mate (layerM hd s) x) = portB (Sum.inl (edgeSwOf hL hd s x)) := by
        rw [← edgeSwOf_mate hL hd s x]
        exact vertex_is_port hL hd (Sum.inl (s, mate (layerM hd s) x))
      simp only [blockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rcases hnot with hx | hmx
      · rcases hv1 with h1 | h1 <;> rw [← h1] <;> [exact Or.inl hx; exact Or.inr hx]
      · rcases hv2 with h2 | h2 <;> rw [← h2] <;> [exact Or.inl hmx; exact Or.inr hmx]
    have hbit := hAgree _ hj
    have hlp : layerPerm hL hd ω₁ s x = layerPerm hL hd ω₂ s x := by
      unfold layerPerm; dsimp only [Equiv.coe_fn_mk]; rw [hbit]
    rw [hlp]

/-- Composition of `k` consecutive `extLayerMat`s starting from layer `s₀` (layer `s₀` acts first). -/
def extSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s₀ : Fin (numLayers d N)) : ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k + 1 => extLayerMat hL hd hN β P ω (cycLayer s₀ k) * extSegMat hL hd hN β P ω s₀ k

/-- Single-period extended hole transition matrix `K_ext` for general pin set `P`, starting at `s₀`. -/
def KextP {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N)) (ω : SwCfg d L N hd) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  extSegMat hL hd hN β P ω s₀ (numLayers d N)

/-- Killed single-period operator `U_ext = (1 - q) • K_ext` for general pin set `P`. -/
def UextP {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N)) (ω : SwCfg d L N hd) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  (1 - q) • KextP hL hd hN β P s₀ ω

/-- Single-period extended hole transition matrix `K_ext` starting at layer `s₀`. -/
abbrev Kext {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  KextP hL hd hN β (softPins d L N ∪ testPins s₀ T₀) s₀ ω

/-- Killed single-period operator `U_ext = (1 - q) • K_ext`. -/
abbrev Uext {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  UextP hL hd hN β q (softPins d L N ∪ testPins s₀ T₀) s₀ ω

/-- Doubly stochastic closure under matrix multiplication. -/
lemma doubly_stoch_mul {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℝ)
    (hAn : ∀ i j, 0 ≤ A i j) (hBn : ∀ i j, 0 ≤ B i j)
    (hAr : ∀ i, ∑ j, A i j = 1) (hAc : ∀ j, ∑ i, A i j = 1)
    (hBr : ∀ i, ∑ j, B i j = 1) (hBc : ∀ j, ∑ i, B i j = 1) :
    (∀ i j, 0 ≤ (A * B) i j) ∧ (∀ i, ∑ j, (A * B) i j = 1) ∧ (∀ j, ∑ i, (A * B) i j = 1) := by
  refine ⟨fun i j => Finset.sum_nonneg (fun k _ => mul_nonneg (hAn i k) (hBn k j)), ?_, ?_⟩
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hBr, mul_one]
    exact hAr i
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hAc, one_mul]
    exact hBc j

lemma extSegMat_doubly_stoch {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s₀ : Fin (numLayers d N)) (k : ℕ) :
    (∀ y x, 0 ≤ extSegMat hL hd hN β P ω s₀ k y x) ∧
    (∀ y, ∑ x, extSegMat hL hd hN β P ω s₀ k y x = 1) ∧
    (∀ x, ∑ y, extSegMat hL hd hN β P ω s₀ k y x = 1) := by
  induction k with
  | zero =>
    refine ⟨fun y x => by simp [extSegMat, Matrix.one_apply]; split_ifs <;> norm_num,
      fun y => by simp [extSegMat, Matrix.one_apply],
      fun x => by simp [extSegMat, Matrix.one_apply]⟩
  | succ k ih =>
    exact doubly_stoch_mul _ _
      (extLayerMat_nonneg hL hd hN hβ P ω _) ih.1
      (extLayerMat_row_sum hL hd hN β P ω _) (extLayerMat_col_sum hL hd hN β P ω _)
      ih.2.1 ih.2.2

lemma KextP_doubly_stoch {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N))
    (ω : SwCfg d L N hd) :
    (∀ y x, 0 ≤ KextP hL hd hN β P s₀ ω y x) ∧
    (∀ y, ∑ x, KextP hL hd hN β P s₀ ω y x = 1) ∧
    (∀ x, ∑ y, KextP hL hd hN β P s₀ ω y x = 1) :=
  extSegMat_doubly_stoch hL hd hN hβ P ω s₀ (numLayers d N)

lemma Kext_doubly_stoch {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (ω : SwCfg d L N hd) :
    (∀ y x, 0 ≤ Kext hL hd hN β s₀ T₀ ω y x) ∧
    (∀ y, ∑ x, Kext hL hd hN β s₀ T₀ ω y x = 1) ∧
    (∀ x, ∑ y, Kext hL hd hN β s₀ T₀ ω y x = 1) :=
  KextP_doubly_stoch hL hd hN hβ _ s₀ ω

lemma extSegMat_block_diag_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s₀ : Fin (numLayers d N)) (ω : SwCfg d L N hd)
    (k : ℕ) (y x : Tor d L)
    (hdiff : (y ∈ blockedAtLayer hL hd hN P (cycLayer s₀ k) ω) ≠
      (x ∈ blockedAtLayer hL hd hN P s₀ ω)) :
    extSegMat hL hd hN β P ω s₀ k y x = 0 := by
  induction k generalizing y with
  | zero =>
    rw [cycLayer_zero] at hdiff
    have hne : y ≠ x := fun h => hdiff (by rw [h])
    simp [extSegMat, hne]
  | succ k ih =>
    rw [cycLayer_succ] at hdiff
    unfold extSegMat
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : (z ∈ blockedAtLayer hL hd hN P (cycLayer s₀ k) ω) =
        (x ∈ blockedAtLayer hL hd hN P s₀ ω)
    · have h1 := extLayerMat_block_diag_of hL hd hN β hSoft ω (cycLayer s₀ k) y z (hz ▸ hdiff)
      rw [h1, zero_mul]
    · rw [ih z hz, mul_zero]

lemma extSegMat_block_diag {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (k : ℕ) (y x : Tor d L)
    (hdiff : (y ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer s₀ k) ω) ≠
      (x ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s₀ ω)) :
    extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ k y x = 0 :=
  extSegMat_block_diag_of hL hd hN β Finset.subset_union_left s₀ ω k y x hdiff

lemma KextP_block_diag {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s₀ : Fin (numLayers d N)) (ω : SwCfg d L N hd)
    (y x : Tor d L)
    (hdiff : (y ∈ blockedAtLayer hL hd hN P s₀ ω) ≠
      (x ∈ blockedAtLayer hL hd hN P s₀ ω)) :
    KextP hL hd hN β P s₀ ω y x = 0 := by
  have hcyc : cycLayer s₀ (numLayers d N) = s₀ := by
    apply Fin.ext
    simp [cycLayer, Nat.add_mod_right, Nat.mod_eq_of_lt s₀.isLt]
  exact extSegMat_block_diag_of hL hd hN β hSoft s₀ ω (numLayers d N) y x (hcyc.symm ▸ hdiff)

lemma Kext_block_diag {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (y x : Tor d L)
    (hdiff : (y ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s₀ ω) ≠
      (x ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s₀ ω)) :
    Kext hL hd hN β s₀ T₀ ω y x = 0 :=
  KextP_block_diag hL hd hN β Finset.subset_union_left s₀ ω y x hdiff

lemma extSegMat_shift_one {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (m : ℕ) :
    extSegMat hL hd hN β P ω s (m + 1) =
      extSegMat hL hd hN β P ω (nextLayer s) m * extLayerMat hL hd hN β P ω s := by
  induction m with
  | zero =>
    change extLayerMat hL hd hN β P ω (cycLayer s 0) * 1 =
      1 * extLayerMat hL hd hN β P ω s
    rw [cycLayer_zero, Matrix.mul_one, Matrix.one_mul]
  | succ m ih =>
    have hcyc : cycLayer s (m + 1) = cycLayer (nextLayer s) m := by
      clear ih
      induction m with
      | zero => rw [cycLayer_zero, cycLayer_succ, cycLayer_zero]
      | succ m ihm => rw [cycLayer_succ, ihm, ← cycLayer_succ]
    change extLayerMat hL hd hN β P ω (cycLayer s (m + 1)) * extSegMat hL hd hN β P ω s (m + 1) =
      (extLayerMat hL hd hN β P ω (cycLayer (nextLayer s) m) *
        extSegMat hL hd hN β P ω (nextLayer s) m) * extLayerMat hL hd hN β P ω s
    rw [hcyc, ih, Matrix.mul_assoc]

lemma extSegMat_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (k₁ k₂ : ℕ) :
    extSegMat hL hd hN β P ω (cycLayer s k₁) k₂ * extSegMat hL hd hN β P ω s k₁ =
      extSegMat hL hd hN β P ω s (k₁ + k₂) := by
  induction k₂ with
  | zero =>
    change 1 * extSegMat hL hd hN β P ω s k₁ = extSegMat hL hd hN β P ω s k₁
    rw [Matrix.one_mul]
  | succ k₂ ih =>
    change (extLayerMat hL hd hN β P ω (cycLayer (cycLayer s k₁) k₂) *
        extSegMat hL hd hN β P ω (cycLayer s k₁) k₂) * extSegMat hL hd hN β P ω s k₁ =
      extLayerMat hL hd hN β P ω (cycLayer s (k₁ + k₂)) * extSegMat hL hd hN β P ω s (k₁ + k₂)
    rw [Matrix.mul_assoc, ih]
    congr 2
    apply Fin.ext
    simp only [cycLayer]
    have hS : 0 < numLayers d N := Nat.zero_lt_of_lt s.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Dirichlet form `D(v) = ⟨v, v - (U + Uᵀ)/2 v⟩` for general pin set `P`. -/
def dirichletTP {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N))
    (ω : SwCfg d L N hd) (v : Tor d L → ℝ) : ℝ :=
  let U := UextP hL hd hN β q P s₀ ω
  ipT v (v - (1 / 2 : ℝ) • (U *ᵥ v + Uᵀ *ᵥ v))

/-- Dirichlet form `D(v) = ⟨v, v - (U + Uᵀ)/2 v⟩` on `Tor d L → ℝ`. -/
abbrev dirichletT {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (ω : SwCfg d L N hd) (v : Tor d L → ℝ) : ℝ :=
  dirichletTP hL hd hN β q (softPins d L N ∪ testPins s₀ T₀) s₀ ω v

/-- Bundle of Section 2 killed-return kernel data for general pin set `P` and target `(s₀, T₀)`. -/
structure KilledDataP {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (ω : SwCfg d L N hd) where
  f : Tor d L → ℝ
  A : Matrix (Tor d L) (Tor d L) ℝ
  hA_def : A = fun i j => if i ∈ T₀ then 0 else UextP hL hd hN β q P s₀ ω j i
  hf_sum : HasSum (fun k : ℕ => (A ^ k) *ᵥ etaT T₀) f
  hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  hf_on_T : ∀ x ∈ T₀, f x = 1
  hf_off_T : ∀ x, x ∉ T₀ → f x = ((UextP hL hd hN β q P s₀ ω)ᵀ *ᵥ f) x
  hf_unique : ∀ h : Tor d L → ℝ, (∀ x ∈ T₀, h x = 1) →
    (∀ x, x ∉ T₀ → h x = ((UextP hL hd hN β q P s₀ ω)ᵀ *ᵥ h) x) → h = f
  hD_coercive : ∀ v : Tor d L → ℝ, q * ipT v v ≤ dirichletTP hL hd hN β q P s₀ ω v
  h_energy :
    let U := UextP hL hd hN β q P s₀ ω
    let g := f - etaT T₀
    ipT (U *ᵥ etaT T₀) f = ipT (U *ᵥ etaT T₀) (etaT T₀) +
      ipT ((U + Uᵀ) *ᵥ etaT T₀) g - dirichletTP hL hd hN β q P s₀ ω g
  h_norm_drop : ∀ back : Bool,
    let U := UextP hL hd hN β q P s₀ ω
    let W := if back then Uᵀ else U
    let g := f - etaT T₀
    ipT g g - ipT (W *ᵥ g) (W *ᵥ g) =
      2 * dirichletTP hL hd hN β q P s₀ ω g - ipT (g - W *ᵥ g) (g - W *ᵥ g)

/-- Bundle of Section 2 killed-return kernel data for `P = softPins ∪ testPins s₀ T₀`. -/
abbrev KilledData {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) :=
  KilledDataP hL hd hN β q (softPins d L N ∪ testPins s₀ T₀) s₀ T₀ ω

/-- Construct `KilledDataP` for any `P`, `0 < β`, `0 < q < 1`, nonempty `T₀`, and `ω` via
`TothKilledReturnKernelAndDissipation`. -/
def mkKilledDataP {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (hT₀ : T₀.Nonempty) (ω : SwCfg d L N hd) : KilledDataP hL hd hN β q P s₀ T₀ ω := by
  let nT := Fintype.card (Tor d L)
  let eT : Tor d L ≃ Fin nT := Fintype.equivFin (Tor d L)
  let K := KextP hL hd hN β P s₀ ω
  let KF : Matrix (Fin nT) (Fin nT) ℝ := fun i j => K (eT.symm i) (eT.symm j)
  let TF : Finset (Fin nT) := T₀.map eT.toEmbedding
  have hK := KextP_doubly_stoch hL hd hN hβ P s₀ ω
  have hKFn : ∀ i j, 0 ≤ KF i j := fun i j => hK.1 _ _
  have hKFr : ∀ i, ∑ j, KF i j = 1 := fun i => by
    change ∑ j : Fin nT, K (eT.symm i) (eT.symm j) = 1
    rw [Equiv.sum_comp eT.symm (fun x => K (eT.symm i) x)]
    exact hK.2.1 _
  have hKFc : ∀ j, ∑ i, KF i j = 1 := fun j => by
    change ∑ i : Fin nT, K (eT.symm i) (eT.symm j) = 1
    rw [Equiv.sum_comp eT.symm (fun x => K x (eT.symm j))]
    exact hK.2.2 _
  have hTFne : TF.Nonempty := by
    obtain ⟨x, hx⟩ := hT₀
    exact ⟨eT x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hthm := Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation
    nT KF q TF hKFn hKFr hKFc hq0 hq1 hTFne
  let UF : Matrix (Fin nT) (Fin nT) ℝ := (1 - q) • KF
  let AF : Matrix (Fin nT) (Fin nT) ℝ := fun i j => if i ∈ TF then 0 else UF j i
  let A : Matrix (Tor d L) (Tor d L) ℝ :=
    fun i j => if i ∈ T₀ then 0 else UextP hL hd hN β q P s₀ ω j i
  let etaF : Fin nT → ℝ := fun i => if i ∈ TF then 1 else 0
  let fF : Fin nT → ℝ := Classical.choose hthm.2
  have hfF := Classical.choose_spec hthm.2
  let f : Tor d L → ℝ := fun x => fF (eT x)
  have hip_eq : ∀ v w : Tor d L → ℝ,
      ipT v w = ∑ i : Fin nT, v (eT.symm i) * w (eT.symm i) := fun v w =>
    (Equiv.sum_comp eT.symm (fun x => v x * w x)).symm
  have hU_mul : ∀ (v : Tor d L → ℝ) (x : Tor d L),
      (UextP hL hd hN β q P s₀ ω *ᵥ v) x = (UF *ᵥ (fun i => v (eT.symm i))) (eT x) := by
    intro v x
    simp only [Matrix.mulVec, dotProduct, UF, UextP, Matrix.smul_apply, smul_eq_mul, KF, K]
    rw [← Equiv.sum_comp eT.symm (fun y => (1 - q) * KextP hL hd hN β P s₀ ω x y * v y)]
    apply Finset.sum_congr rfl
    intro j _
    change (1 - q) * KextP hL hd hN β P s₀ ω x (eT.symm j) * v (eT.symm j) =
      (1 - q) * KextP hL hd hN β P s₀ ω (eT.symm (eT x)) (eT.symm j) * v (eT.symm j)
    rw [eT.symm_apply_apply]
  have hUt_mul : ∀ (v : Tor d L → ℝ) (x : Tor d L),
      ((UextP hL hd hN β q P s₀ ω)ᵀ *ᵥ v) x = (UFᵀ *ᵥ (fun i => v (eT.symm i))) (eT x) := by
    intro v x
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, UF, UextP,
      Matrix.smul_apply, smul_eq_mul, KF, K]
    rw [← Equiv.sum_comp eT.symm (fun y => (1 - q) * KextP hL hd hN β P s₀ ω y x * v y)]
    apply Finset.sum_congr rfl
    intro j _
    change (1 - q) * KextP hL hd hN β P s₀ ω (eT.symm j) x * v (eT.symm j) =
      (1 - q) * KextP hL hd hN β P s₀ ω (eT.symm j) (eT.symm (eT x)) * v (eT.symm j)
    rw [eT.symm_apply_apply]
  have hetaF : (fun i : Fin nT => etaT T₀ (eT.symm i)) = etaF := by
    funext i; unfold etaT etaF TF
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    have hiff : (eT.symm i ∈ T₀) ↔ (∃ a ∈ T₀, eT a = i) :=
      ⟨fun h => ⟨eT.symm i, h, eT.apply_symm_apply i⟩,
        fun ⟨a, ha, h⟩ => by rw [← h, eT.symm_apply_apply]; exact ha⟩
    exact ite_eq_ite_of_iff hiff (fun _ => rfl) (fun _ => rfl)
  have hA_pow : ∀ k : ℕ, ∀ x : Tor d L,
      ((A ^ k) *ᵥ etaT T₀) x = ((AF ^ k) *ᵥ etaF) (eT x) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [pow_zero, Matrix.one_mulVec]
      have := congrFun hetaF (eT x)
      simpa using this
    | succ k ih =>
      intro x
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ y : Tor d L, A x y * ((A ^ k) *ᵥ etaT T₀) y =
        ∑ j : Fin nT, AF (eT x) j * ((AF ^ k) *ᵥ etaF) j
      rw [← Equiv.sum_comp eT.symm (fun y => A x y * ((A ^ k) *ᵥ etaT T₀) y)]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (eT.symm j), eT.apply_symm_apply]
      congr 1
      change (if x ∈ T₀ then 0 else UextP hL hd hN β q P s₀ ω (eT.symm j) x) =
        if eT x ∈ TF then 0 else UF j (eT x)
      have hiff : x ∈ T₀ ↔ eT x ∈ TF := by simp [TF]
      exact ite_eq_ite_of_iff hiff (fun _ => rfl) (fun _ => by
        change (1 - q) * KextP hL hd hN β P s₀ ω (eT.symm j) x =
          (1 - q) * KextP hL hd hN β P s₀ ω (eT.symm j) (eT.symm (eT x))
        rw [eT.symm_apply_apply])
  have hD_eq : ∀ v : Tor d L → ℝ,
      dirichletTP hL hd hN β q P s₀ ω v =
        ∑ i : Fin nT, v (eT.symm i) *
          ((fun j => v (eT.symm j)) - (1 / 2 : ℝ) •
            (UF *ᵥ (fun j => v (eT.symm j)) + UFᵀ *ᵥ (fun j => v (eT.symm j)))) i := by
    intro v
    unfold dirichletTP
    rw [hip_eq]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hU_mul, hUt_mul, eT.apply_symm_apply]
  refine
    { f := f
      A := A
      hA_def := rfl
      hf_sum := ?_
      hf_bounds := fun x => hfF.2.1 (eT x)
      hf_on_T := fun x hx => hfF.2.2.1 (eT x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      hf_off_T := fun x hx => by
        rw [hUt_mul]
        have hfe : (fun i => f (eT.symm i)) = fF := by funext i; simp [f]
        rw [hfe]
        exact hfF.2.2.2.1 (eT x) (by simp [TF, hx])
      hf_unique := fun h hT hoff => by
        have hF : (fun i => h (eT.symm i)) = fF := by
          apply hfF.2.2.2.2.1
          · intro i hi
            rcases Finset.mem_map.mp hi with ⟨x, hx, rfl⟩
            simpa using hT x hx
          · intro i hi
            have hx : eT.symm i ∉ T₀ := by
              intro hm; exact hi (Finset.mem_map.mpr ⟨eT.symm i, hm, eT.apply_symm_apply i⟩)
            have := hoff (eT.symm i) hx
            rw [hUt_mul, eT.apply_symm_apply] at this
            exact this
        funext x
        have := congrFun hF (eT x)
        simpa [f] using this
      hD_coercive := fun v => by
        rw [hD_eq, hip_eq]
        exact hthm.1 (fun i => v (eT.symm i))
      h_energy := ?_
      h_norm_drop := ?_ }
  · rw [Pi.hasSum]
    intro x
    have hpt := (Pi.hasSum.mp hfF.1) (eT x)
    exact hpt.congr_fun (fun k => hA_pow k x)
  · have he := hfF.2.2.2.2.2.2.2.2.1
    have hfe : (fun i => f (eT.symm i)) = fF := by funext i; simp [f]
    have hge : (fun i => (f - etaT T₀) (eT.symm i)) = fF - etaF := by
      funext i
      change f (eT.symm i) - etaT T₀ (eT.symm i) = fF i - etaF i
      rw [← congrFun hetaF i]
      simp [f]
    dsimp only
    rw [hip_eq, hip_eq, hip_eq, hD_eq]
    have hU_eta : ∀ i, (UextP hL hd hN β q P s₀ ω *ᵥ etaT T₀) (eT.symm i) = (UF *ᵥ etaF) i := by
      intro i; rw [hU_mul, eT.apply_symm_apply, hetaF]
    have hUt_eta : ∀ i, ((UextP hL hd hN β q P s₀ ω)ᵀ *ᵥ etaT T₀) (eT.symm i) = (UFᵀ *ᵥ etaF) i := by
      intro i; rw [hUt_mul, eT.apply_symm_apply, hetaF]
    have hsum_add : ∀ i,
        (((UextP hL hd hN β q P s₀ ω + (UextP hL hd hN β q P s₀ ω)ᵀ) *ᵥ etaT T₀) (eT.symm i)) =
        ((UF + UFᵀ) *ᵥ etaF) i := by
      intro i
      rw [Matrix.add_mulVec, Pi.add_apply, hU_eta, hUt_eta, Matrix.add_mulVec, Pi.add_apply]
    have hge_pt : ∀ i, (f - etaT T₀) (eT.symm i) = (fF - etaF) i := fun i => congrFun hge i
    have hD_rhs : (∑ i : Fin nT, (f - etaT T₀) (eT.symm i) *
        ((fun j => (f - etaT T₀) (eT.symm j)) -
          (1 / 2 : ℝ) • (UF *ᵥ (fun j => (f - etaT T₀) (eT.symm j)) +
            UFᵀ *ᵥ (fun j => (f - etaT T₀) (eT.symm j)))) i) =
        ∑ i : Fin nT, (fF - etaF) i *
          ((fF - etaF) - (1 / 2 : ℝ) • (UF *ᵥ (fF - etaF) + UFᵀ *ᵥ (fF - etaF))) i := by
      rw [hge]
      apply Finset.sum_congr rfl; intro i _; rw [hge_pt i]
    rw [hD_rhs]
    simp_rw [hU_eta, hsum_add, congrFun hfe, congrFun hetaF, hge_pt]
    exact he
  · intro back
    have hd_drop := hfF.2.2.2.2.2.2.2.2.2.1 back
    have hge : (fun i => (f - etaT T₀) (eT.symm i)) = fF - etaF := by
      funext i
      change f (eT.symm i) - etaT T₀ (eT.symm i) = fF i - etaF i
      rw [← congrFun hetaF i]
      simp [f]
    dsimp only
    rw [hip_eq, hip_eq, hip_eq, hD_eq]
    have hW : ∀ i,
        ((if back then (UextP hL hd hN β q P s₀ ω)ᵀ else UextP hL hd hN β q P s₀ ω) *ᵥ
          (f - etaT T₀)) (eT.symm i) =
        ((if back then UFᵀ else UF) *ᵥ (fF - etaF)) i := by
      intro i
      cases back
      · simp only [Bool.false_eq_true, ite_false]
        rw [hU_mul, eT.apply_symm_apply, hge]
      · simp only [ite_true]
        rw [hUt_mul, eT.apply_symm_apply, hge]
    have hge_pt : ∀ i, (f - etaT T₀) (eT.symm i) = (fF - etaF) i := fun i => congrFun hge i
    have hdiffW : ∀ i,
        ((f - etaT T₀) - (if back then (UextP hL hd hN β q P s₀ ω)ᵀ else UextP hL hd hN β q P s₀ ω) *ᵥ
          (f - etaT T₀)) (eT.symm i) =
        ((fF - etaF) - (if back then UFᵀ else UF) *ᵥ (fF - etaF)) i := by
      intro i
      change (f - etaT T₀) (eT.symm i) -
          ((if back then (UextP hL hd hN β q P s₀ ω)ᵀ else UextP hL hd hN β q P s₀ ω) *ᵥ
            (f - etaT T₀)) (eT.symm i) =
        (fF - etaF) i - ((if back then UFᵀ else UF) *ᵥ (fF - etaF)) i
      rw [hW i, hge_pt i]
    have hD_rhs : (∑ i : Fin nT, (f - etaT T₀) (eT.symm i) *
        ((fun j => (f - etaT T₀) (eT.symm j)) -
          (1 / 2 : ℝ) • (UF *ᵥ (fun j => (f - etaT T₀) (eT.symm j)) +
            UFᵀ *ᵥ (fun j => (f - etaT T₀) (eT.symm j)))) i) =
        ∑ i : Fin nT, (fF - etaF) i *
          ((fF - etaF) - (1 / 2 : ℝ) • (UF *ᵥ (fF - etaF) + UFᵀ *ᵥ (fF - etaF))) i := by
      rw [hge]
      apply Finset.sum_congr rfl; intro i _; rw [hge_pt i]
    rw [hD_rhs]
    simp_rw [hW, hdiffW, hge_pt]
    exact hd_drop

/-- Construct `KilledData` for `P = softPins ∪ testPins s₀ T₀`. -/
abbrev mkKilledData {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (ω : SwCfg d L N hd) : KilledData hL hd hN β q s₀ T₀ ω :=
  mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s₀ T₀) s₀ T₀ hT₀ ω

/-- `f` vanishes identically on blocked sites `blockedAtLayer P s₀ ω`. -/
lemma killedDataP_f_zero_on_blocked {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hTest : testPins s₀ T₀ ⊆ P)
    (hT₀ : T₀.Nonempty) (ω : SwCfg d L N hd) (x : Tor d L)
    (hx : x ∈ blockedAtLayer hL hd hN P s₀ ω) :
    (mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω).f x = 0 := by
  set kd := mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω
  let h : Tor d L → ℝ := fun z => if z ∈ blockedAtLayer hL hd hN P s₀ ω then 0 else kd.f z
  have hT_hole : ∀ z ∈ T₀, z ∉ blockedAtLayer hL hd hN P s₀ ω := by
    intro z hz
    simp only [blockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    exact blockedSet_disjoint_P hL hd hN P ω (hTest (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
  have heq : h = kd.f := by
    apply kd.hf_unique
    · intro z hz
      simp only [h, hT_hole z hz, ite_false]
      exact kd.hf_on_T z hz
    · intro z hz
      by_cases hzb : z ∈ blockedAtLayer hL hd hN P s₀ ω
      · simp only [h, hzb, ite_true]
        symm
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, UextP, Matrix.smul_apply,
          smul_eq_mul]
        apply Finset.sum_eq_zero
        intro y _
        by_cases hyb : y ∈ blockedAtLayer hL hd hN P s₀ ω
        · simp [hyb]
        · have hdiff : (y ∈ blockedAtLayer hL hd hN P s₀ ω) ≠
              (z ∈ blockedAtLayer hL hd hN P s₀ ω) := by simp [hyb, hzb]
          rw [KextP_block_diag hL hd hN β hSoft s₀ ω y z hdiff, mul_zero, zero_mul]
      · simp only [h, hzb, ite_false]
        rw [kd.hf_off_T z hz]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, UextP, Matrix.smul_apply,
          smul_eq_mul]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hyb : y ∈ blockedAtLayer hL hd hN P s₀ ω
        · have hdiff : (y ∈ blockedAtLayer hL hd hN P s₀ ω) ≠
              (z ∈ blockedAtLayer hL hd hN P s₀ ω) := by simp [hyb, hzb]
          rw [KextP_block_diag hL hd hN β hSoft s₀ ω y z hdiff, mul_zero, zero_mul, zero_mul]
        · simp [hyb]
  have := congrFun heq x
  simpa [h, hx] using this.symm

lemma killedData_f_zero_on_blocked {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (ω : SwCfg d L N hd) (x : Tor d L)
    (hx : x ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s₀ ω) :
    (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f x = 0 :=
  killedDataP_f_zero_on_blocked hL hd hN hβ hq0 hq1 Finset.subset_union_left s₀ T₀
    Finset.subset_union_right hT₀ ω x hx

/-- `mkKilledDataP.f` depends only on `exposureOf P`. -/
lemma killedDataP_f_eq_of_exposure {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {ω₁ ω₂ : SwCfg d L N hd}
    (hexp : exposureOf hL hd hN P ω₁ = exposureOf hL hd hN P ω₂) :
    (mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω₁).f =
      (mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω₂).f ∧
    KextP hL hd hN β P s₀ ω₁ = KextP hL hd hN β P s₀ ω₂ := by
  have hK : KextP hL hd hN β P s₀ ω₁ = KextP hL hd hN β P s₀ ω₂ := by
    unfold KextP
    have aux : ∀ k, extSegMat hL hd hN β P ω₁ s₀ k = extSegMat hL hd hN β P ω₂ s₀ k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold extSegMat
        rw [ih, extLayerMat_eq_of_exposure hL hd hN β P hexp]
    exact aux (numLayers d N)
  refine ⟨?_, hK⟩
  have hU : UextP hL hd hN β q P s₀ ω₁ = UextP hL hd hN β q P s₀ ω₂ := by
    unfold UextP; rw [hK]
  apply (mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω₂).hf_unique
  · exact (mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω₁).hf_on_T
  · intro x hx
    rw [← hU]
    exact (mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω₁).hf_off_T x hx

lemma killedData_f_eq_of_exposure {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {ω₁ ω₂ : SwCfg d L N hd}
    (hexp : exposureOf hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω₁ =
      exposureOf hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω₂) :
    (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₁).f =
      (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₂).f ∧
    Kext hL hd hN β s₀ T₀ ω₁ = Kext hL hd hN β s₀ T₀ ω₂ :=
  killedDataP_f_eq_of_exposure hL hd hN hβ hq0 hq1 _ s₀ T₀ hT₀ hexp

end
end TothJBE
