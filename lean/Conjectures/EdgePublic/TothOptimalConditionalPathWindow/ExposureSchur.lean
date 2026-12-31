import Mathlib
import Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel

/-!
# Schur Complement Next-Pin Identity and Section 2 Energy Identity (6)

Connects the exposed hole network on `VNet \ B₀` to `TothExteriorMinorsAndNextPinKernel`,
identifies the Schur complement sum over `T₀ × T₀` with `⟨U_ext η, f⟩`, and sums over all
exposure fibers to establish the Section 2 energy identity `(6)`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

section HoleNet

variable {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
variable (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω₀ : SwCfg d L N hd)

/-- Pin set `P = E ∪ T` at layer `s₀`. -/
abbrev pinP (d L N : ℕ) [NeZero L] (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) :
    Finset (VNet d L N) :=
  softPins d L N ∪ testPins s₀ T₀

/-- Blocked vertex set `B₀` for `ω₀`. -/
abbrev blk0 := blockedSet hL hd hN (pinP d L N s₀ T₀) ω₀

/-- Exposed switch set `J₀` for `ω₀`. -/
abbrev used0 := usedSw (hd := hd) (blk0 hL hd hN s₀ T₀ ω₀)

/-- Hole vertices `V_H = {v // v ∉ B₀}`. -/
abbrev HoleV := {v : VNet d L N // v ∉ blk0 hL hd hN s₀ T₀ ω₀}

/-- Unpinned hole vertices `Q = (univ \ B₀) \ P`. -/
abbrev unpinQ : Finset (VNet d L N) :=
  (Finset.univ \ blk0 hL hd hN s₀ T₀ ω₀) \ pinP d L N s₀ T₀

/-- Unexposed switches `SwFree = {j // j ∉ J₀}`. -/
private abbrev FreeSw := {j : SwIdx d L N hd // j ∉ used0 hL hd hN s₀ T₀ ω₀}

def pCard := (pinP d L N s₀ T₀).card
def qCard := (unpinQ hL hd hN s₀ T₀ ω₀).card
private def mFree := (Finset.univ \ used0 hL hd hN s₀ T₀ ω₀).card

def eqP : {v : VNet d L N // v ∈ pinP d L N s₀ T₀} ≃ Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

def eqQ : {v : VNet d L N // v ∈ unpinQ hL hd hN s₀ T₀ ω₀} ≃ Fin (qCard hL hd hN s₀ T₀ ω₀) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

private def eqFree : FreeSw hL hd hN s₀ T₀ ω₀ ≃ Fin (mFree hL hd hN s₀ T₀ ω₀) :=
  (Equiv.subtypeEquivRight (fun j => by simp)).trans
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ \ used0 hL hd hN s₀ T₀ ω₀)))

lemma pin_not_blk0 {v : VNet d L N} (hv : v ∈ pinP d L N s₀ T₀) :
    v ∉ blk0 hL hd hN s₀ T₀ ω₀ :=
  blockedSet_disjoint_P hL hd hN (pinP d L N s₀ T₀) ω₀ hv

/-- Equivalence `HoleV ≃ Fin pCard ⊕ Fin qCard`. -/
def eqVH : HoleV hL hd hN s₀ T₀ ω₀ ≃
    Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀) where
  toFun v :=
    if hv : v.1 ∈ pinP d L N s₀ T₀ then Sum.inl (eqP s₀ T₀ ⟨v.1, hv⟩)
    else Sum.inr (eqQ hL hd hN s₀ T₀ ω₀ ⟨v.1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩, hv⟩⟩)
  invFun
    | Sum.inl i => ⟨((eqP s₀ T₀).symm i).1, pin_not_blk0 hL hd hN s₀ T₀ ω₀ ((eqP s₀ T₀).symm i).2⟩
    | Sum.inr j => ⟨((eqQ hL hd hN s₀ T₀ ω₀).symm j).1,
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ((eqQ hL hd hN s₀ T₀ ω₀).symm j).2).1).2⟩
  left_inv v := by
    by_cases hv : v.1 ∈ pinP d L N s₀ T₀ <;> simp [hv]
  right_inv z := by
    cases z with
    | inl i => simp [((eqP s₀ T₀).symm i).2]
    | inr j =>
      have hnotP : ((eqQ hL hd hN s₀ T₀ ω₀).symm j).1 ∉ pinP d L N s₀ T₀ :=
        (Finset.mem_sdiff.mp ((eqQ hL hd hN s₀ T₀ ω₀).symm j).2).2
      simp [hnotP]

/-- Extend free-switch assignment `ωf` to `SwCfg` by fixing switches in `J₀` to `ω₀`. -/
private def extCfg (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool) : SwCfg d L N hd :=
  fun j => if hj : j ∈ used0 hL hd hN s₀ T₀ ω₀ then ω₀ j else ωf (eqFree hL hd hN s₀ T₀ ω₀ ⟨j, hj⟩)

/-- Frozen base permutation (exposed switches fixed to `ω₀`, free switches set to `false`). -/
private def baseHFull : Equiv.Perm (VNet d L N) :=
  netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ (fun _ => false))

private lemma netPerm_extCfg_on_blk0 (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool)
    {v : VNet d L N} (hv : v ∈ blk0 hL hd hN s₀ T₀ ω₀) :
    netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) v = netPerm hL hd hN ω₀ v := by
  simp only [netPerm, Equiv.Perm.mul_apply]
  congr 1
  rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm]
  have hjv : swOfVertex hL hd v ∈ used0 hL hd hN s₀ T₀ ω₀ := by
    simp only [used0, usedSw, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases vertex_is_port hL hd v with h1 | h1
    · exact Or.inl (h1 ▸ hv)
    · exact Or.inr (h1 ▸ hv)
  simp [swAtom, extCfg, hjv]

private lemma baseHFull_mem_blk0 (v : VNet d L N) :
    baseHFull hL hd hN s₀ T₀ ω₀ v ∈ blk0 hL hd hN s₀ T₀ ω₀ ↔ v ∈ blk0 hL hd hN s₀ T₀ ω₀ := by
  have himg : ∀ w ∈ blk0 hL hd hN s₀ T₀ ω₀, baseHFull hL hd hN s₀ T₀ ω₀ w ∈ blk0 hL hd hN s₀ T₀ ω₀ := by
    intro w hw
    rw [baseHFull, netPerm_extCfg_on_blk0 hL hd hN s₀ T₀ ω₀ _ hw]
    exact (blockedSet_inv hL hd hN _ ω₀ w).mpr hw
  have hcard : ((blk0 hL hd hN s₀ T₀ ω₀).image (baseHFull hL hd hN s₀ T₀ ω₀)).card =
      (blk0 hL hd hN s₀ T₀ ω₀).card :=
    Finset.card_image_of_injective _ (baseHFull hL hd hN s₀ T₀ ω₀).injective
  have heq : (blk0 hL hd hN s₀ T₀ ω₀).image (baseHFull hL hd hN s₀ T₀ ω₀) = blk0 hL hd hN s₀ T₀ ω₀ :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr himg) hcard.ge
  constructor
  · intro hbv
    rw [← heq] at hbv
    rcases Finset.mem_image.mp hbv with ⟨w, hw, hwv⟩
    exact ((baseHFull hL hd hN s₀ T₀ ω₀).injective hwv) ▸ hw
  · exact himg v

private def baseHVH : Equiv.Perm (HoleV hL hd hN s₀ T₀ ω₀) where
  toFun v := ⟨baseHFull hL hd hN s₀ T₀ ω₀ v.1, (baseHFull_mem_blk0 hL hd hN s₀ T₀ ω₀ v.1).not.mpr v.2⟩
  invFun v := ⟨(baseHFull hL hd hN s₀ T₀ ω₀).symm v.1, by
    intro h
    exact v.2 (by simpa using (baseHFull_mem_blk0 hL hd hN s₀ T₀ ω₀
      ((baseHFull hL hd hN s₀ T₀ ω₀).symm v.1)).mpr h)⟩
  left_inv v := Subtype.ext ((baseHFull hL hd hN s₀ T₀ ω₀).symm_apply_apply v.1)
  right_inv v := Subtype.ext ((baseHFull hL hd hN s₀ T₀ ω₀).apply_symm_apply v.1)

private def baseH : Equiv.Perm (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕
    Fin (qCard hL hd hN s₀ T₀ ω₀)) :=
  (eqVH hL hd hN s₀ T₀ ω₀).permCongr (baseHVH hL hd hN s₀ T₀ ω₀)

private lemma free_portA_not_blk0 (j : FreeSw hL hd hN s₀ T₀ ω₀) :
    portA j.1 ∉ blk0 hL hd hN s₀ T₀ ω₀ :=
  fun h => j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)

private lemma free_portB_not_blk0 (j : FreeSw hL hd hN s₀ T₀ ω₀) :
    portB j.1 ∉ blk0 hL hd hN s₀ T₀ ω₀ :=
  fun h => j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)

private def aH (k : Fin (mFree hL hd hN s₀ T₀ ω₀)) :
    Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀) :=
  eqVH hL hd hN s₀ T₀ ω₀ ⟨portA ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1,
    free_portA_not_blk0 hL hd hN s₀ T₀ ω₀ _⟩

private def bH (k : Fin (mFree hL hd hN s₀ T₀ ω₀)) :
    Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀) :=
  eqVH hL hd hN s₀ T₀ ω₀ ⟨portB ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1,
    free_portB_not_blk0 hL hd hN s₀ T₀ ω₀ _⟩

private def probH (k : Fin (mFree hL hd hN s₀ T₀ ω₀)) : ℝ :=
  swProb β q ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1

private def fixedH (k : Fin (mFree hL hd hN s₀ T₀ ω₀)) :
    Equiv.Perm (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) :=
  if k.val = 0 then baseH hL hd hN s₀ T₀ ω₀ else 1

private def lastH :
    Equiv.Perm (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) :=
  if mFree hL hd hN s₀ T₀ ω₀ = 0 then baseH hL hd hN s₀ T₀ ω₀ else 1

private def netH (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool) :
    Equiv.Perm (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) :=
  ((List.finRange (mFree hL hd hN s₀ T₀ ω₀)).map (fun k =>
    fixedH hL hd hN s₀ T₀ ω₀ k *
      (if ωf k then Equiv.swap (aH hL hd hN s₀ T₀ ω₀ k) (bH hL hd hN s₀ T₀ ω₀ k) else 1))).prod *
    lastH hL hd hN s₀ T₀ ω₀

private def massH (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool) : ℝ :=
  ∏ k : Fin (mFree hL hd hN s₀ T₀ ω₀),
    if ωf k then probH hL hd hN β q s₀ T₀ ω₀ k else 1 - probH hL hd hN β q s₀ T₀ ω₀ k

private def goodH (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool) : Prop :=
  ∀ z : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀),
    ∃ k ∈ Finset.range (pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀ + 1),
      ∃ i : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀),
        ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k]) z = Sum.inl i

def matMH :
    Matrix (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀))
           (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) ℝ :=
  Matrix.of fun i j =>
    ∑ ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool,
      massH hL hd hN β q s₀ T₀ ω₀ ωf *
        (if netH hL hd hN s₀ T₀ ω₀ ωf j = i then (1 : ℝ) else 0)

private lemma matMH_apply (i j) :
    matMH hL hd hN β q s₀ T₀ ω₀ i j =
      ∑ ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool,
        massH hL hd hN β q s₀ T₀ ω₀ ωf *
          (if netH hL hd hN s₀ T₀ ω₀ ωf j = i then (1 : ℝ) else 0) := rfl

private lemma aH_val (k : Fin (mFree hL hd hN s₀ T₀ ω₀)) :
    ((eqVH hL hd hN s₀ T₀ ω₀).symm (aH hL hd hN s₀ T₀ ω₀ k)).1 =
      portA ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 := by
  unfold aH; rw [Equiv.symm_apply_apply]

private lemma bH_val (k : Fin (mFree hL hd hN s₀ T₀ ω₀)) :
    ((eqVH hL hd hN s₀ T₀ ω₀).symm (bH hL hd hN s₀ T₀ ω₀ k)).1 =
      portB ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 := by
  unfold bH; rw [Equiv.symm_apply_apply]

/-- Helper: `swOfVertex` is invariant under applying `swPerm ω` or swapping the ports of `swOfVertex v`. -/
private lemma swOfVertex_swap_self (v : VNet d L N) :
    let jv := swOfVertex hL hd v
    swOfVertex hL hd (Equiv.swap (portA jv) (portB jv) v) = jv := by
  intro jv
  have hinj := ports_injective (L := L) (N := N) hL hd
  rcases vertex_is_port hL hd v with h1 | h1
  · rw [h1, Equiv.swap_apply_left]
    rcases vertex_is_port hL hd (portB jv) with hq | hq
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, true)) (a₂ := (_, false)) hq)).symm
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, true)) (a₂ := (_, true)) hq)).symm
  · rw [h1, Equiv.swap_apply_right]
    rcases vertex_is_port hL hd (portA jv) with hq | hq
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, false)) (a₂ := (_, false)) hq)).symm
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, false)) (a₂ := (_, true)) hq)).symm

private lemma swOfVertex_swPerm (ω : SwCfg d L N hd) (v : VNet d L N) :
    swOfVertex hL hd (swPerm hL hd ω v) = swOfVertex hL hd v := by
  rw [← swAtom_self_eq_swPerm]
  unfold swAtom
  cases ω (swOfVertex hL hd v)
  · simp
  · exact swOfVertex_swap_self hL hd v

private lemma prod_fixed_first {α : Type*} [Monoid α] (m : ℕ) (b : α) (g : Fin m → α) :
    ((List.finRange m).map (fun k => (if k.val = 0 then b else 1) * g k)).prod *
      (if m = 0 then b else 1) =
    b * ((List.finRange m).map g).prod := by
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.succ_ne_zero, ite_false, mul_one, List.finRange_succ, List.map_cons,
      Fin.val_zero, ite_true, List.map_map, Function.comp_def, Fin.val_succ, one_mul,
      List.prod_cons, mul_assoc]

/-- `netH ωf` agrees with `netPerm (extCfg ωf)` on `HoleV`. -/
private lemma netH_eq_netPerm (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool)
    (v : HoleV hL hd hN s₀ T₀ ω₀) :
    ((eqVH hL hd hN s₀ T₀ ω₀).symm (netH hL hd hN s₀ T₀ ω₀ ωf (eqVH hL hd hN s₀ T₀ ω₀ v))).1 =
      netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) v.1 := by
  let m := mFree hL hd hN s₀ T₀ ω₀
  have hprod : netH hL hd hN s₀ T₀ ω₀ ωf =
      baseH hL hd hN s₀ T₀ ω₀ * ((List.finRange m).map (fun k =>
        if ωf k then Equiv.swap (aH hL hd hN s₀ T₀ ω₀ k) (bH hL hd hN s₀ T₀ ω₀ k) else 1)).prod :=
    prod_fixed_first m (baseH hL hd hN s₀ T₀ ω₀) (fun k =>
      if ωf k then Equiv.swap (aH hL hd hN s₀ T₀ ω₀ k) (bH hL hd hN s₀ T₀ ω₀ k) else 1)
  -- Evaluate the swap product on `eqVH v`:
  set jv := swOfVertex hL hd v.1
  have hinj := ports_injective (L := L) (N := N) hL hd
  have hfix : ∀ (k : Fin m) (w : HoleV hL hd hN s₀ T₀ ω₀),
      ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 ≠ swOfVertex hL hd w.1 →
      (if ωf k then Equiv.swap (aH hL hd hN s₀ T₀ ω₀ k) (bH hL hd hN s₀ T₀ ω₀ k) else 1)
        (eqVH hL hd hN s₀ T₀ ω₀ w) = eqVH hL hd hN s₀ T₀ ω₀ w := by
    intro k w hne
    cases ωf k
    · simp
    · simp only [ite_true]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have h1 := Subtype.ext_iff.mp ((eqVH hL hd hN s₀ T₀ ω₀).injective h)
        rcases vertex_is_port hL hd w.1 with hw | hw
        · exact hne (congrArg Prod.fst (hinj (a₁ := (((eqFree hL hd hN s₀ T₀ ω₀).symm k).1, false))
            (a₂ := (swOfVertex hL hd w.1, false)) (h1.symm.trans hw)))
        · exact hne (congrArg Prod.fst (hinj (a₁ := (((eqFree hL hd hN s₀ T₀ ω₀).symm k).1, false))
            (a₂ := (swOfVertex hL hd w.1, true)) (h1.symm.trans hw)))
      · intro h
        have h1 := Subtype.ext_iff.mp ((eqVH hL hd hN s₀ T₀ ω₀).injective h)
        rcases vertex_is_port hL hd w.1 with hw | hw
        · exact hne (congrArg Prod.fst (hinj (a₁ := (((eqFree hL hd hN s₀ T₀ ω₀).symm k).1, true))
            (a₂ := (swOfVertex hL hd w.1, false)) (h1.symm.trans hw)))
        · exact hne (congrArg Prod.fst (hinj (a₁ := (((eqFree hL hd hN s₀ T₀ ω₀).symm k).1, true))
            (a₂ := (swOfVertex hL hd w.1, true)) (h1.symm.trans hw)))
  have hsw_not_blk : ∀ (hjv : jv ∉ used0 hL hd hN s₀ T₀ ω₀),
      swPerm hL hd (extCfg hL hd hN s₀ T₀ ω₀ ωf) v.1 ∉ blk0 hL hd hN s₀ T₀ ω₀ := by
    intro hjv
    rw [← swAtom_self_eq_swPerm]
    change swAtom (extCfg hL hd hN s₀ T₀ ω₀ ωf) jv v.1 ∉ blk0 hL hd hN s₀ T₀ ω₀
    rcases vertex_is_port hL hd v.1 with h1 | h1
    · rw [h1, swAtom_apply_portA]; split_ifs
      · exact free_portB_not_blk0 hL hd hN s₀ T₀ ω₀ ⟨jv, hjv⟩
      · exact free_portA_not_blk0 hL hd hN s₀ T₀ ω₀ ⟨jv, hjv⟩
    · rw [h1, swAtom_apply_portB]; split_ifs
      · exact free_portA_not_blk0 hL hd hN s₀ T₀ ω₀ ⟨jv, hjv⟩
      · exact free_portB_not_blk0 hL hd hN s₀ T₀ ω₀ ⟨jv, hjv⟩
  have haux : ∀ (ls : List (Fin m)), ls.Nodup →
      (ls.map (fun k => if ωf k then Equiv.swap (aH hL hd hN s₀ T₀ ω₀ k)
        (bH hL hd hN s₀ T₀ ω₀ k) else 1)).prod (eqVH hL hd hN s₀ T₀ ω₀ v) =
      if hmem : ∃ k ∈ ls, ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 = jv then
        eqVH hL hd hN s₀ T₀ ω₀ ⟨swPerm hL hd (extCfg hL hd hN s₀ T₀ ω₀ ωf) v.1,
          hsw_not_blk (by obtain ⟨k, _, hk⟩ := hmem; exact hk ▸ ((eqFree hL hd hN s₀ T₀ ω₀).symm k).2)⟩
      else eqVH hL hd hN s₀ T₀ ω₀ v := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons k tl ih =>
      obtain ⟨hk_not, htl⟩ := List.nodup_cons.mp hls
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih htl]
      by_cases hkj : ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 = jv
      · have hno_tl : ¬ ∃ k' ∈ tl, ((eqFree hL hd hN s₀ T₀ ω₀).symm k').1 = jv := by
          rintro ⟨k', hk', hk'j⟩
          have heq : k' = k := (eqFree hL hd hN s₀ T₀ ω₀).symm.injective (Subtype.ext (hk'j.trans hkj.symm))
          exact hk_not (heq ▸ hk')
        have hex_cons : ∃ k' ∈ k :: tl, ((eqFree hL hd hN s₀ T₀ ω₀).symm k').1 = jv :=
          ⟨k, List.mem_cons_self, hkj⟩
        simp only [hno_tl, dite_false, hex_cons, dite_true]
        apply (eqVH hL hd hN s₀ T₀ ω₀).symm.injective
        rw [Equiv.symm_apply_apply]
        apply Subtype.ext
        dsimp only
        rw [← swAtom_self_eq_swPerm]
        have hjv : jv ∉ used0 hL hd hN s₀ T₀ ω₀ := hkj ▸ ((eqFree hL hd hN s₀ T₀ ω₀).symm k).2
        have hbit : extCfg hL hd hN s₀ T₀ ω₀ ωf jv = ωf k := by
          have hk_eq : eqFree hL hd hN s₀ T₀ ω₀ ⟨jv, hjv⟩ = k := by
            apply (eqFree hL hd hN s₀ T₀ ω₀).symm.injective; apply Subtype.ext; simp [hkj]
          simp [extCfg, hjv, hk_eq]
        rcases vertex_is_port hL hd v.1 with h1 | h1
        · have hvA : eqVH hL hd hN s₀ T₀ ω₀ v = aH hL hd hN s₀ T₀ ω₀ k := by
            apply (eqVH hL hd hN s₀ T₀ ω₀).symm.injective
            apply Subtype.ext
            rw [Equiv.symm_apply_apply, aH_val, hkj]; exact h1
          rw [hvA]
          cases hω : ωf k
          · simp only [Bool.false_eq_true, ite_false, Equiv.Perm.one_apply]
            rw [aH_val, hkj]
            unfold swAtom
            rw [show swOfVertex hL hd v.1 = jv from rfl, hbit, hω]
            simp only [Bool.false_eq_true, ite_false, Equiv.Perm.one_apply]
            exact h1.symm
          · simp only [ite_true, Equiv.swap_apply_left]
            rw [bH_val, hkj]
            unfold swAtom
            rw [show swOfVertex hL hd v.1 = jv from rfl, hbit, hω]
            simp only [ite_true]
            conv_rhs => rw [h1]
            exact (Equiv.swap_apply_left (portA jv) (portB jv)).symm
        · have hvB : eqVH hL hd hN s₀ T₀ ω₀ v = bH hL hd hN s₀ T₀ ω₀ k := by
            apply (eqVH hL hd hN s₀ T₀ ω₀).symm.injective
            apply Subtype.ext
            rw [Equiv.symm_apply_apply, bH_val, hkj]; exact h1
          rw [hvB]
          cases hω : ωf k
          · simp only [Bool.false_eq_true, ite_false, Equiv.Perm.one_apply]
            rw [bH_val, hkj]
            unfold swAtom
            rw [show swOfVertex hL hd v.1 = jv from rfl, hbit, hω]
            simp only [Bool.false_eq_true, ite_false, Equiv.Perm.one_apply]
            exact h1.symm
          · simp only [ite_true, Equiv.swap_apply_right]
            rw [aH_val, hkj]
            unfold swAtom
            rw [show swOfVertex hL hd v.1 = jv from rfl, hbit, hω]
            simp only [ite_true]
            conv_rhs => rw [h1]
            exact (Equiv.swap_apply_right (portA jv) (portB jv)).symm
      · by_cases htl_ex : ∃ k' ∈ tl, ((eqFree hL hd hN s₀ T₀ ω₀).symm k').1 = jv
        · have hex_cons : ∃ k' ∈ k :: tl, ((eqFree hL hd hN s₀ T₀ ω₀).symm k').1 = jv := by
            obtain ⟨k', hk', hk'j⟩ := htl_ex
            exact ⟨k', List.mem_cons_of_mem _ hk', hk'j⟩
          simp only [htl_ex, hex_cons, dite_true]
          apply hfix k
          change ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 ≠
            swOfVertex hL hd (swPerm hL hd (extCfg hL hd hN s₀ T₀ ω₀ ωf) v.1)
          rw [swOfVertex_swPerm]
          exact hkj
        · have hno_cons : ¬ ∃ k' ∈ k :: tl, ((eqFree hL hd hN s₀ T₀ ω₀).symm k').1 = jv := by
            rintro ⟨k', hk', hk'j⟩
            rcases List.mem_cons.mp hk' with rfl | hmem
            · exact hkj hk'j
            · exact htl_ex ⟨k', hmem, hk'j⟩
          simp only [htl_ex, hno_cons, dite_false]
          exact hfix k v hkj
  rw [hprod, Equiv.Perm.mul_apply, haux (List.finRange m) (List.nodup_finRange m)]
  by_cases hj : jv ∈ used0 hL hd hN s₀ T₀ ω₀
  · have hno : ¬ ∃ k ∈ List.finRange m, ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 = jv := by
      rintro ⟨k, _, hk⟩; exact ((eqFree hL hd hN s₀ T₀ ω₀).symm k).2 (hk.symm ▸ hj)
    simp only [hno, dite_false, baseH, Equiv.permCongr_apply, Equiv.symm_apply_apply, baseHVH,
      Equiv.coe_fn_mk, baseHFull, netPerm, Equiv.Perm.mul_apply]
    congr 1
    rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm]
    simp [swAtom, extCfg, hj, jv]
  · have hex : ∃ k ∈ List.finRange m, ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 = jv :=
      ⟨eqFree hL hd hN s₀ T₀ ω₀ ⟨jv, hj⟩, List.mem_finRange _, by simp⟩
    simp only [hex, dite_true, baseH, Equiv.permCongr_apply, Equiv.symm_apply_apply, baseHVH,
      Equiv.coe_fn_mk, baseHFull, netPerm, Equiv.Perm.mul_apply]
    congr 1
    rw [← swAtom_self_eq_swPerm, swOfVertex_swPerm]
    simp [swAtom, extCfg, hj, jv]

private lemma netH_iter_eq (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool)
    (k : ℕ) (v : HoleV hL hd hN s₀ T₀ ω₀) :
    ((eqVH hL hd hN s₀ T₀ ω₀).symm (((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k])
      (eqVH hL hd hN s₀ T₀ ω₀ v))).1 =
      ((netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) : _ → _)^[k]) v.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set z := ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k]) (eqVH hL hd hN s₀ T₀ ω₀ v)
    have hz : z = eqVH hL hd hN s₀ T₀ ω₀ ((eqVH hL hd hN s₀ T₀ ω₀).symm z) :=
      ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply z).symm
    rw [hz, netH_eq_netPerm, ih]

/-- Direct 15-line characterization: `goodH ωf ↔ exposureOf (extCfg ωf) = exposureOf ω₀`! -/
private lemma goodH_iff_exposureOf (ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool) :
    goodH hL hd hN s₀ T₀ ω₀ ωf ↔
      exposureOf hL hd hN (pinP d L N s₀ T₀) (extCfg hL hd hN s₀ T₀ ω₀ ωf) =
        exposureOf hL hd hN (pinP d L N s₀ T₀) ω₀ := by
  set P := pinP d L N s₀ T₀
  set ω := extCfg hL hd hN s₀ T₀ ω₀ ωf
  -- First: `blk0 ⊆ blockedSet P ω` always holds because `ω` agrees with `ω₀` on `J₀`!
  have hsub : blk0 hL hd hN s₀ T₀ ω₀ ⊆ blockedSet hL hd hN P ω := by
    intro v hv
    simp only [blockedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hiter : ∀ k : ℕ, ((netPerm hL hd hN ω : _ → _)^[k]) v =
        ((netPerm hL hd hN ω₀ : _ → _)^[k]) v ∧
        ((netPerm hL hd hN ω₀ : _ → _)^[k]) v ∈ blk0 hL hd hN s₀ T₀ ω₀ := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hv⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
        exact ⟨netPerm_extCfg_on_blk0 hL hd hN s₀ T₀ ω₀ ωf ih.2,
          (blockedSet_inv hL hd hN P ω₀ _).mpr ih.2⟩
    intro k
    rw [(hiter k).1]
    exact (Finset.mem_filter.mp hv).2 k
  -- Second: `exposureOf ω = exposureOf ω₀ ↔ ∀ v ∈ HoleV, ∃ k, (netPerm ω)^[k] v ∈ P`!
  have hall_iff : (∀ v : HoleV hL hd hN s₀ T₀ ω₀, ∃ k : ℕ, ((netPerm hL hd hN ω : _ → _)^[k]) v.1 ∈ P) ↔
      exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ := by
    constructor
    · intro hall
      have hB : blockedSet hL hd hN P ω = blk0 hL hd hN s₀ T₀ ω₀ := by
        apply Finset.Subset.antisymm _ hsub
        intro v hv
        by_contra hnot
        obtain ⟨k, hk⟩ := hall ⟨v, hnot⟩
        exact (Finset.mem_filter.mp hv).2 k hk
      unfold exposureOf
      rw [hB]
      refine Prod.ext rfl ?_
      apply Finset.image_congr
      intro j hj
      have hj' : j ∈ used0 hL hd hN s₀ T₀ ω₀ := hj
      simp [ω, extCfg, hj']
    · intro hexp v
      have hB : blockedSet hL hd hN P ω = blk0 hL hd hN s₀ T₀ ω₀ := congrArg Prod.fst hexp
      have hv_not : v.1 ∉ blockedSet hL hd hN P ω := hB.symm ▸ v.2
      simp only [blockedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hv_not
      exact hv_not
  rw [← hall_iff]
  constructor
  · intro hg v
    obtain ⟨k, _, i, hi⟩ := hg (eqVH hL hd hN s₀ T₀ ω₀ v)
    refine ⟨k, ?_⟩
    rw [← netH_iter_eq hL hd hN s₀ T₀ ω₀ ωf k v, hi]
    exact ((eqP s₀ T₀).symm i).2
  · intro hall z
    obtain ⟨v, rfl⟩ := (eqVH hL hd hN s₀ T₀ ω₀).surjective z
    obtain ⟨k, hk⟩ := hall v
    obtain ⟨hpos, hle, hcy, _⟩ := cycleLen_spec (netH hL hd hN s₀ T₀ ω₀ ωf) (eqVH hL hd hN s₀ T₀ ω₀ v)
    set ℓ := cycleLen (netH hL hd hN s₀ T₀ ω₀ ωf) (eqVH hL hd hN s₀ T₀ ω₀ v)
    have hcard_sum : Fintype.card (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕
        Fin (qCard hL hd hN s₀ T₀ ω₀)) =
        pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀ := by simp
    have hmod : ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k]) (eqVH hL hd hN s₀ T₀ ω₀ v) =
        ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k % ℓ]) (eqVH hL hd hN s₀ T₀ ω₀ v) := by
      have hper : ∀ m : ℕ, ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[m * ℓ])
          (eqVH hL hd hN s₀ T₀ ω₀ v) = eqVH hL hd hN s₀ T₀ ω₀ v := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hcy, ih]
      have hdiv : k = k % ℓ + (k / ℓ) * ℓ := by linarith [Nat.div_add_mod k ℓ]
      conv_lhs => rw [hdiv, Function.iterate_add_apply, hper]
    refine ⟨k % ℓ, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt k hpos)
      (Nat.le_succ_of_le (hcard_sum ▸ hle))), ?_⟩
    set w := (eqVH hL hd hN s₀ T₀ ω₀).symm
      (((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k % ℓ]) (eqVH hL hd hN s₀ T₀ ω₀ v))
    have hmem : w.1 ∈ P := by
      dsimp only [w]
      rw [← hmod, netH_iter_eq]; exact hk
    refine ⟨eqP s₀ T₀ ⟨w.1, hmem⟩, ?_⟩
    have hw : ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k % ℓ]) (eqVH hL hd hN s₀ T₀ ω₀ v) =
        eqVH hL hd hN s₀ T₀ ω₀ w := ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply _).symm
    have hmem' : w.1 ∈ softPins d L N ∪ testPins s₀ T₀ := hmem
    rw [hw]
    simp only [eqVH, Equiv.coe_fn_mk, hmem', dite_true]

/-- Fiber factorization: summing over the exposure fiber reduces to summing over free switches. -/
private lemma fiber_sum_eq (F : SwCfg d L N hd → ℝ) :
    (∑ ω : SwCfg d L N hd,
      if exposureOf hL hd hN (pinP d L N s₀ T₀) ω = exposureOf hL hd hN (pinP d L N s₀ T₀) ω₀
      then cfgMass β q ω * F ω else 0) =
    (∏ j ∈ used0 hL hd hN s₀ T₀ ω₀, if ω₀ j then swProb β q j else 1 - swProb β q j) *
      ∑ ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool,
        if goodH hL hd hN s₀ T₀ ω₀ ωf then
          massH hL hd hN β q s₀ T₀ ω₀ ωf * F (extCfg hL hd hN s₀ T₀ ω₀ ωf) else 0 := by
  let J₀ := used0 hL hd hN s₀ T₀ ω₀
  let P := pinP d L N s₀ T₀
  have hmass_ext : ∀ ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool,
      cfgMass β q (extCfg hL hd hN s₀ T₀ ω₀ ωf) =
        (∏ j ∈ J₀, if ω₀ j then swProb β q j else 1 - swProb β q j) *
          massH hL hd hN β q s₀ T₀ ω₀ ωf := by
    intro ωf
    unfold cfgMass massH
    rw [← Finset.prod_sdiff (Finset.subset_univ J₀), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl; intro j hj; simp [extCfg, hj, J₀]
    · rw [← Finset.prod_coe_sort]
      let eCompl : {j : SwIdx d L N hd // j ∈ Finset.univ \ J₀} ≃ Fin (mFree hL hd hN s₀ T₀ ω₀) :=
        (Equiv.subtypeEquivRight (fun j => by simp [J₀])).trans (eqFree hL hd hN s₀ T₀ ω₀)
      exact Fintype.prod_equiv eCompl _ _ (fun j => by
        have hj : j.1 ∉ used0 hL hd hN s₀ T₀ ω₀ := (Finset.mem_sdiff.mp j.2).2
        simp only [extCfg, hj, dite_false, probH, eCompl, Equiv.trans_apply,
          Equiv.subtypeEquivRight_apply, Equiv.symm_apply_apply])
  let eqJ : {j : SwIdx d L N hd // j ∈ J₀} ≃ Fin J₀.card :=
    Fintype.equivFinOfCardEq (by simp [J₀])
  let eAll : (Fin J₀.card → Bool) × (Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool) ≃ SwCfg d L N hd :=
    { toFun := fun p j => if hj : j ∈ J₀ then p.1 (eqJ ⟨j, hj⟩) else p.2 (eqFree hL hd hN s₀ T₀ ω₀ ⟨j, hj⟩)
      invFun := fun ω => (fun k => ω (eqJ.symm k).1, fun k => ω ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1)
      left_inv := fun ⟨p1, p2⟩ => Prod.ext
        (by
          funext k
          have hmem : (eqJ.symm k).1 ∈ J₀ := (eqJ.symm k).2
          simp [hmem])
        (by
          funext k
          have hnot : ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 ∉ J₀ :=
            ((eqFree hL hd hN s₀ T₀ ω₀).symm k).2
          simp [hnot])
      right_inv := fun ω => by funext j; by_cases hj : j ∈ J₀ <;> simp [hj] }
  rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
  let p1₀ : Fin J₀.card → Bool := fun k => ω₀ (eqJ.symm k).1
  rw [Finset.sum_eq_single p1₀]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ωf _
    have he : eAll (p1₀, ωf) = extCfg hL hd hN s₀ T₀ ω₀ ωf := by
      funext j; by_cases hj : j ∈ J₀ <;> simp [eAll, p1₀, extCfg, hj, J₀]
    rw [he, hmass_ext ωf, mul_ite, mul_zero]
    exact ite_eq_ite_of_iff (goodH_iff_exposureOf hL hd hN s₀ T₀ ω₀ ωf).symm
      (fun _ => by ring) (fun _ => rfl)
  · intro p1 _ hne
    apply Finset.sum_eq_zero
    intro ωf _
    have hbad : exposureOf hL hd hN P (eAll (p1, ωf)) ≠ exposureOf hL hd hN P ω₀ := by
      intro hexp
      have hB : blockedSet hL hd hN P (eAll (p1, ωf)) = blk0 hL hd hN s₀ T₀ ω₀ :=
        congrArg Prod.fst hexp
      have hBits : (usedSw (blk0 hL hd hN s₀ T₀ ω₀)).image (fun j => (j, eAll (p1, ωf) j)) =
          (usedSw (blk0 hL hd hN s₀ T₀ ω₀)).image (fun j => (j, ω₀ j)) := by
        have h2 := congrArg Prod.snd hexp
        dsimp only [exposureOf] at h2
        rwa [hB] at h2
      apply hne
      funext k
      set j := (eqJ.symm k).1
      have hj : j ∈ J₀ := (eqJ.symm k).2
      have hmem : (j, eAll (p1, ωf) j) ∈ (usedSw (blk0 hL hd hN s₀ T₀ ω₀)).image (fun j => (j, ω₀ j)) := by
        rw [← hBits]; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨j', _, hpair⟩
      have hjeq : j' = j := congrArg Prod.fst hpair
      subst hjeq
      have hbit : eAll (p1, ωf) j = ω₀ j := (congrArg Prod.snd hpair).symm
      have hev : eAll (p1, ωf) j = p1 k := by
        dsimp only [eAll, Equiv.coe_fn_mk]
        simp only [hj, dite_true]
        congr 1
        exact eqJ.apply_symm_apply k
      rw [← hev, hbit]
    simp [P, hbad]
  · intro h; exact absurd (Finset.mem_univ p1₀) h

/-- Exact single-column expectation formula for `matMH`. -/
private lemma matMH_col_eval (v u : HoleV hL hd hN s₀ T₀ ω₀) :
    matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (eqVH hL hd hN s₀ T₀ ω₀ v) =
      let jv := swOfVertex hL hd v.1
      if jv ∈ used0 hL hd hN s₀ T₀ ω₀ then
        if baseHFull hL hd hN s₀ T₀ ω₀ v.1 = u.1 then 1 else 0
      else
        (1 - swProb β q jv) * (if basePerm hd hN v.1 = u.1 then 1 else 0) +
        swProb β q jv * (if basePerm hd hN (Equiv.swap (portA jv) (portB jv) v.1) = u.1 then 1 else 0) := by
  let m := mFree hL hd hN s₀ T₀ ω₀
  set jv := swOfVertex hL hd v.1
  rw [matMH_apply]
  have hnet_eq' : ∀ ωf : Fin m → Bool,
      (netH hL hd hN s₀ T₀ ω₀ ωf (eqVH hL hd hN s₀ T₀ ω₀ v) = eqVH hL hd hN s₀ T₀ ω₀ u) ↔
      (netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) v.1 = u.1) := by
    intro ωf
    rw [← netH_eq_netPerm hL hd hN s₀ T₀ ω₀ ωf v]
    exact ⟨fun h => by rw [h, Equiv.symm_apply_apply],
      fun h => (eqVH hL hd hN s₀ T₀ ω₀).symm.injective
        (Subtype.ext (h.trans (congrArg Subtype.val ((eqVH hL hd hN s₀ T₀ ω₀).symm_apply_apply u).symm)))⟩
  have hsum_massH : ∑ ωf : Fin m → Bool, massH hL hd hN β q s₀ T₀ ω₀ ωf = 1 := by
    unfold massH
    have hps := (Fintype.prod_sum (fun (k : Fin m) (b : Bool) =>
      if b then probH hL hd hN β q s₀ T₀ ω₀ k else 1 - probH hL hd hN β q s₀ T₀ ω₀ k)).symm
    rw [hps]
    apply Finset.prod_eq_one
    intro k _; simp
  by_cases hj : jv ∈ used0 hL hd hN s₀ T₀ ω₀
  · simp only [hj, ite_true]
    have hconst : ∀ ωf : Fin m → Bool,
        netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) v.1 = baseHFull hL hd hN s₀ T₀ ω₀ v.1 := by
      intro ωf
      simp only [baseHFull, netPerm, Equiv.Perm.mul_apply]
      congr 1
      rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm]
      simp [swAtom, extCfg, hj, jv]
    have hterms : ∀ ωf : Fin m → Bool,
        massH hL hd hN β q s₀ T₀ ω₀ ωf *
          (if netH hL hd hN s₀ T₀ ω₀ ωf (eqVH hL hd hN s₀ T₀ ω₀ v) = eqVH hL hd hN s₀ T₀ ω₀ u then (1 : ℝ) else 0) =
        massH hL hd hN β q s₀ T₀ ω₀ ωf * (if baseHFull hL hd hN s₀ T₀ ω₀ v.1 = u.1 then 1 else 0) := by
      intro ωf; congr 1
      exact ite_eq_ite_of_iff ((hnet_eq' ωf).trans (by rw [hconst ωf])) (fun _ => rfl) (fun _ => rfl)
    rw [Finset.sum_congr rfl (fun ωf _ => hterms ωf), ← Finset.sum_mul, hsum_massH, one_mul]
  · simp only [hj, ite_false]
    set kv : Fin m := eqFree hL hd hN s₀ T₀ ω₀ ⟨jv, hj⟩
    have hbit_eq : ∀ ωf : Fin m → Bool,
        netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) v.1 =
          if ωf kv then basePerm hd hN (Equiv.swap (portA jv) (portB jv) v.1)
          else basePerm hd hN v.1 := by
      intro ωf
      simp only [netPerm, Equiv.Perm.mul_apply]
      rw [← swAtom_self_eq_swPerm]
      change basePerm hd hN (swAtom (extCfg hL hd hN s₀ T₀ ω₀ ωf) jv v.1) = _
      have hext_kv : extCfg hL hd hN s₀ T₀ ω₀ ωf jv = ωf kv := by
        unfold extCfg; simp [hj, kv]
      unfold swAtom; rw [hext_kv]; cases ωf kv <;> simp
    let eKv : Bool × ({k : Fin m // k ≠ kv} → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun p k => if hk : k = kv then p.1 else p.2 ⟨k, hk⟩
        invFun := fun ωf => (ωf kv, fun k => ωf k.1)
        left_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (by funext ⟨k, hk⟩; simp [hk])
        right_inv := fun ωf => by funext k; by_cases hk : k = kv <;> simp [hk] }
    rw [← Equiv.sum_comp eKv, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsum_rest : ∀ (b : Bool) (c : ℝ),
        (∑ f : {k : Fin m // k ≠ kv} → Bool, massH hL hd hN β q s₀ T₀ ω₀ (eKv (b, f)) * c) =
        (if b then swProb β q jv else 1 - swProb β q jv) * c := by
      intro b c
      rw [← Finset.sum_mul]
      congr 1
      have hfac : ∀ f : {k : Fin m // k ≠ kv} → Bool,
          massH hL hd hN β q s₀ T₀ ω₀ (eKv (b, f)) =
            (if b then swProb β q jv else 1 - swProb β q jv) *
            ∏ k : {k : Fin m // k ≠ kv},
              if f k then probH hL hd hN β q s₀ T₀ ω₀ k.1 else 1 - probH hL hd hN β q s₀ T₀ ω₀ k.1 := by
        intro f
        unfold massH
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ kv)]
        congr 1
        · simp [eKv, probH, kv]
        · rw [← Finset.prod_coe_sort]
          let eErase : {k : Fin m // k ∈ Finset.univ.erase kv} ≃ {k : Fin m // k ≠ kv} :=
            Equiv.subtypeEquivRight (fun k => by simp)
          exact Fintype.prod_equiv eErase _ _ (fun k => by
            have hne : k.1 ≠ kv := (Finset.mem_erase.mp k.2).1
            exact ite_eq_ite_of_iff (by dsimp only [eErase, Equiv.subtypeEquivRight_apply]; simp [eKv, hne])
              (fun _ => rfl) (fun _ => rfl))
      simp_rw [hfac, ← Finset.mul_sum]
      have h1 : (∑ f : {k : Fin m // k ≠ kv} → Bool,
          ∏ k : {k : Fin m // k ≠ kv},
            if f k then probH hL hd hN β q s₀ T₀ ω₀ k.1 else 1 - probH hL hd hN β q s₀ T₀ ω₀ k.1) = 1 := by
        have hps := (Fintype.prod_sum (fun (k : {k : Fin m // k ≠ kv}) (c : Bool) =>
          if c then probH hL hd hN β q s₀ T₀ ω₀ k.1 else 1 - probH hL hd hN β q s₀ T₀ ω₀ k.1)).symm
        rw [hps]
        apply Finset.prod_eq_one
        intro k _; simp
      rw [h1, mul_one]
    have hT : ∀ f : {k : Fin m // k ≠ kv} → Bool,
        massH hL hd hN β q s₀ T₀ ω₀ (eKv (true, f)) *
          (if netH hL hd hN s₀ T₀ ω₀ (eKv (true, f)) (eqVH hL hd hN s₀ T₀ ω₀ v) =
            eqVH hL hd hN s₀ T₀ ω₀ u then (1 : ℝ) else 0) =
        massH hL hd hN β q s₀ T₀ ω₀ (eKv (true, f)) *
          (if basePerm hd hN (Equiv.swap (portA jv) (portB jv) v.1) = u.1 then 1 else 0) := by
      intro f; congr 1
      exact ite_eq_ite_of_iff ((hnet_eq' _).trans (by rw [hbit_eq]; simp [eKv]))
        (fun _ => rfl) (fun _ => rfl)
    have hF : ∀ f : {k : Fin m // k ≠ kv} → Bool,
        massH hL hd hN β q s₀ T₀ ω₀ (eKv (false, f)) *
          (if netH hL hd hN s₀ T₀ ω₀ (eKv (false, f)) (eqVH hL hd hN s₀ T₀ ω₀ v) =
            eqVH hL hd hN s₀ T₀ ω₀ u then (1 : ℝ) else 0) =
        massH hL hd hN β q s₀ T₀ ω₀ (eKv (false, f)) *
          (if basePerm hd hN v.1 = u.1 then 1 else 0) := by
      intro f; congr 1
      exact ite_eq_ite_of_iff ((hnet_eq' _).trans (by rw [hbit_eq]; simp [eKv]))
        (fun _ => rfl) (fun _ => rfl)
    simp_rw [hT, hF, hsum_rest]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [add_comm]

/-- Backward-propagated harmonic vector on layers, constructed from any `f : Tor d L → ℝ`. -/
def wLayerOf (f : Tor d L → ℝ) (s : Fin (numLayers d N)) : Tor d L → ℝ :=
  let P := pinP d L N s₀ T₀
  let bwd := fun (a : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ) =>
    (extSegMat hL hd hN β P ω₀ a k)ᵀ *ᵥ v
  if s.val ≤ s₀.val then bwd s (s₀.val - s.val) f
  else (1 - q) • bwd s (numLayers d N - s.val) (bwd ⟨0, numLayers_pos hd hN⟩ s₀.val f)

/-- Full harmonic extension `wFull : HoleV → ℝ`. -/
def wFullOf (f : Tor d L → ℝ) (v : HoleV hL hd hN s₀ T₀ ω₀) : ℝ :=
  match v.1 with
  | Sum.inl (s, x) => wLayerOf hL hd hN β q s₀ T₀ ω₀ f s x
  | Sum.inr (x, false) => (1 - q) * wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨0, numLayers_pos hd hN⟩ x
  | Sum.inr (_, true) => 0

private lemma wLayerOf_step (f : Tor d L → ℝ) (s : Fin (numLayers d N)) (x : Tor d L) :
    ((extLayerMat hL hd hN β (pinP d L N s₀ T₀) ω₀ s)ᵀ *ᵥ
      (fun y => if hlt : s.val + 1 < numLayers d N then
          wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨s.val + 1, hlt⟩ y
        else (1 - q) * wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨0, numLayers_pos hd hN⟩ y)) x =
    if s = s₀ then ((Uext hL hd hN β q s₀ T₀ ω₀)ᵀ *ᵥ f) x
    else wLayerOf hL hd hN β q s₀ T₀ ω₀ f s x := by
  have hSpos : 0 < numLayers d N := numLayers_pos hd hN
  let P := pinP d L N s₀ T₀
  have hbwd_step : ∀ (a : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ),
      (extSegMat hL hd hN β P ω₀ a (k + 1))ᵀ *ᵥ v =
        (extLayerMat hL hd hN β P ω₀ a)ᵀ *ᵥ ((extSegMat hL hd hN β P ω₀ (nextLayer a) k)ᵀ *ᵥ v) := by
    intro a k v
    rw [extSegMat_shift_one, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  rcases eq_or_ne s s₀ with rfl | hs
  · simp only [ite_true]
    have htarget : (fun y => if hlt : s.val + 1 < numLayers d N then
        wLayerOf hL hd hN β q s T₀ ω₀ f ⟨s.val + 1, hlt⟩ y
        else (1 - q) * wLayerOf hL hd hN β q s T₀ ω₀ f ⟨0, hSpos⟩ y) =
        (1 - q) • ((extSegMat hL hd hN β P ω₀ (nextLayer s) (numLayers d N - 1))ᵀ *ᵥ f) := by
      funext y
      by_cases hlt : s.val + 1 < numLayers d N
      · have hnotle : ¬ (s.val + 1 ≤ s.val) := by omega
        have hnext : nextLayer s = ⟨s.val + 1, hlt⟩ := by simp [nextLayer, hlt]
        simp only [hlt, dite_true, wLayerOf, hnotle, ite_false, Pi.smul_apply, smul_eq_mul, hnext]
        congr 1
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
        have hcyc_zero : cycLayer ⟨s.val + 1, hlt⟩ (numLayers d N - (s.val + 1)) = ⟨0, hSpos⟩ := by
          apply Fin.ext
          change (s.val + 1 + (numLayers d N - (s.val + 1))) % numLayers d N = 0
          rw [Nat.add_sub_of_le (by omega), Nat.mod_self]
        have hsum_len : numLayers d N - (s.val + 1) + s.val = numLayers d N - 1 := by omega
        have hc := extSegMat_add hL hd hN β P ω₀ ⟨s.val + 1, hlt⟩ (numLayers d N - (s.val + 1)) s.val
        rw [hcyc_zero, hsum_len] at hc
        rw [hc]
      · have hlast : s.val = numLayers d N - 1 := by have := s.isLt; omega
        have hnext : nextLayer s = ⟨0, hSpos⟩ := by simp [nextLayer, hlt]
        simp only [hlt, dite_false, wLayerOf, Nat.zero_le, ite_true, Nat.sub_zero,
          Pi.smul_apply, smul_eq_mul, hnext]
        rw [hlast]
    rw [htarget, Matrix.mulVec_smul, ← hbwd_step s (numLayers d N - 1) f]
    have hlen : numLayers d N - 1 + 1 = numLayers d N := by omega
    rw [hlen]
    simp [Uext, Kext, Matrix.transpose_smul, Matrix.smul_mulVec, P]
  · simp only [hs, ite_false]
    by_cases hle : s.val ≤ s₀.val
    · have hlt_s0 : s.val < s₀.val := by
        have : s.val ≠ s₀.val := fun h => hs (Fin.ext h)
        omega
      have hltS : s.val + 1 < numLayers d N := lt_of_le_of_lt hlt_s0 s₀.isLt
      have hle1 : s.val + 1 ≤ s₀.val := by omega
      have hnext : nextLayer s = ⟨s.val + 1, hltS⟩ := by simp [nextLayer, hltS]
      have htarget : (fun y => if hlt : s.val + 1 < numLayers d N then
          wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨s.val + 1, hlt⟩ y
          else (1 - q) * wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨0, hSpos⟩ y) =
          (extSegMat hL hd hN β P ω₀ (nextLayer s) (s₀.val - (s.val + 1)))ᵀ *ᵥ f := by
        funext y; simp [hltS, wLayerOf, hle1, hnext, P]
      rw [htarget, ← hbwd_step s (s₀.val - (s.val + 1)) f]
      have hsub : s₀.val - (s.val + 1) + 1 = s₀.val - s.val := by omega
      simp [wLayerOf, hle, hsub, P]
    · by_cases hltS : s.val + 1 < numLayers d N
      · have hnotle1 : ¬ (s.val + 1 ≤ s₀.val) := by omega
        have hnext : nextLayer s = ⟨s.val + 1, hltS⟩ := by simp [nextLayer, hltS]
        have htarget : (fun y => if hlt : s.val + 1 < numLayers d N then
            wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨s.val + 1, hlt⟩ y
            else (1 - q) * wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨0, hSpos⟩ y) =
            (1 - q) • ((extSegMat hL hd hN β P ω₀ (nextLayer s) (numLayers d N - (s.val + 1)))ᵀ *ᵥ
              ((extSegMat hL hd hN β P ω₀ ⟨0, hSpos⟩ s₀.val)ᵀ *ᵥ f)) := by
          funext y; simp [hltS, wLayerOf, hnotle1, hnext, P]
        rw [htarget, Matrix.mulVec_smul, ← hbwd_step s (numLayers d N - (s.val + 1))]
        have hsub : numLayers d N - (s.val + 1) + 1 = numLayers d N - s.val := by omega
        simp [wLayerOf, hle, hsub, P]
      · have hlast : numLayers d N - s.val = 1 := by have := s.isLt; omega
        have hnext : nextLayer s = ⟨0, hSpos⟩ := by simp [nextLayer, hltS]
        have htarget : (fun y => if hlt : s.val + 1 < numLayers d N then
            wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨s.val + 1, hlt⟩ y
            else (1 - q) * wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨0, hSpos⟩ y) =
            (1 - q) • ((extSegMat hL hd hN β P ω₀ (nextLayer s) 0)ᵀ *ᵥ
              ((extSegMat hL hd hN β P ω₀ ⟨0, hSpos⟩ s₀.val)ᵀ *ᵥ f)) := by
          funext y; simp [hltS, wLayerOf, extSegMat, P]
        rw [htarget, Matrix.mulVec_smul, ← hbwd_step s 0]
        simp [wLayerOf, hle, hlast, P]

/-- Action of `matMH` on `wFullOf f` at an interior layer vertex `Sum.inl (s, x)`. -/
lemma matMH_wFull_inl (f : Tor d L → ℝ) (s : Fin (numLayers d N)) (x : Tor d L)
    (hv : (Sum.inl (s, x) : VNet d L N) ∉ blk0 hL hd hN s₀ T₀ ω₀) :
    (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
      matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
        (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s, x), hv⟩) * wFullOf hL hd hN β q s₀ T₀ ω₀ f u) =
    if s = s₀ then ((Uext hL hd hN β q s₀ T₀ ω₀)ᵀ *ᵥ f) x
    else wLayerOf hL hd hN β q s₀ T₀ ω₀ f s x := by
  rw [← wLayerOf_step hL hd hN β q s₀ T₀ ω₀ f s x]
  let S := numLayers d N
  have hSpos : 0 < S := numLayers_pos hd hN
  let P := pinP d L N s₀ T₀
  set v : HoleV hL hd hN s₀ T₀ ω₀ := ⟨Sum.inl (s, x), hv⟩
  set target : Tor d L → ℝ := fun y =>
    if hlt : s.val + 1 < S then wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨s.val + 1, hlt⟩ y
    else (1 - q) * wLayerOf hL hd hN β q s₀ T₀ ω₀ f ⟨0, hSpos⟩ y
  have hbase_w : ∀ (y : Tor d L) (hy : basePerm hd hN (Sum.inl (s, y)) ∉ blk0 hL hd hN s₀ T₀ ω₀),
      wFullOf hL hd hN β q s₀ T₀ ω₀ f ⟨basePerm hd hN (Sum.inl (s, y)), hy⟩ = target y := by
    intro y hy
    simp only [wFullOf, basePerm, Equiv.coe_fn_mk, target]
    by_cases hlt : s.val + 1 < numLayers d N
    · simp [hlt, S]
    · simp [hlt, S]
  have hsum_single : ∀ (w : HoleV hL hd hN s₀ T₀ ω₀),
      (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
        (if w.1 = u.1 then (1 : ℝ) else 0) * wFullOf hL hd hN β q s₀ T₀ ω₀ f u) =
      wFullOf hL hd hN β q s₀ T₀ ω₀ f w := by
    intro w
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne; simp [show w.1 ≠ u.1 from fun h => hne (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ w) h
  set jv := swOfVertex hL hd v.1
  set mx := mate (layerM hd s) x
  have hjv_iff : jv ∉ used0 hL hd hN s₀ T₀ ω₀ ↔
      (x ∉ blockedAtLayer hL hd hN P s ω₀ ∧ mx ∉ blockedAtLayer hL hd hN P s ω₀) := by
    simp only [used0, usedSw, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      blockedAtLayer, blk0, jv, swOfVertex, P]
    have hpair : ({portA (Sum.inl (edgeSwOf hL hd s x)), portB (Sum.inl (edgeSwOf hL hd s x))} : Set (VNet d L N)) =
        {Sum.inl (s, x), Sum.inl (s, mx)} := by
      by_cases ha : isAnchor (layerM hd s) x = true
      · have hA : portA (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, x) := by simp [edgeSwOf, ha, portA]
        have hB : portB (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, mx) := by simp [edgeSwOf, ha, portB, mx, mate]
        rw [hA, hB]
      · have hB : portB (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, x) := by simp [edgeSwOf, ha, portB, stepT_prevT]
        have hA : portA (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, mx) := by simp [edgeSwOf, ha, portA, mx, mate]
        rw [hA, hB, Set.pair_comm]
    have hm1 : ∀ w, (w = portA (Sum.inl (edgeSwOf hL hd s x)) ∨ w = portB (Sum.inl (edgeSwOf hL hd s x))) ↔
        (w = Sum.inl (s, x) ∨ w = Sum.inl (s, mx)) := fun w => Set.ext_iff.mp hpair w
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨?_, ?_⟩
      · intro h; rcases (hm1 _).mpr (Or.inl rfl) with e1 | e1 <;> [exact hA (e1 ▸ h); exact hB (e1 ▸ h)]
      · intro h; rcases (hm1 _).mpr (Or.inr rfl) with e1 | e1 <;> [exact hA (e1 ▸ h); exact hB (e1 ▸ h)]
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · intro h; rcases (hm1 _).mp (Or.inl rfl) with e1 | e1 <;> [exact h1 (e1 ▸ h); exact h2 (e1 ▸ h)]
      · intro h; rcases (hm1 _).mp (Or.inr rfl) with e1 | e1 <;> [exact h1 (e1 ▸ h); exact h2 (e1 ▸ h)]
  simp_rw [matMH_col_eval hL hd hN β q s₀ T₀ ω₀ v]
  have hRHS_sum : ((extLayerMat hL hd hN β P ω₀ s)ᵀ *ᵥ target) x =
      ∑ y : Tor d L, extLayerMat hL hd hN β P ω₀ s y x * target y := rfl
  by_cases hj : jv ∈ used0 hL hd hN s₀ T₀ ω₀
  · have hnot_both : ¬ (x ∉ blockedAtLayer hL hd hN P s ω₀ ∧ mx ∉ blockedAtLayer hL hd hN P s ω₀) :=
      fun h => (hjv_iff.mpr h) hj
    have hbase_eq : baseHFull hL hd hN s₀ T₀ ω₀ v.1 =
        basePerm hd hN (Sum.inl (s, layerPerm hL hd ω₀ s x)) := by
      simp only [baseHFull, netPerm, Equiv.Perm.mul_apply]
      congr 1
      rw [← swAtom_self_eq_swPerm]
      have hbit : extCfg hL hd hN s₀ T₀ ω₀ (fun _ => false) jv = ω₀ jv := by simp [extCfg, hj]
      change swAtom (extCfg hL hd hN s₀ T₀ ω₀ (fun _ => false)) jv (Sum.inl (s, x)) = _
      have : swAtom (extCfg hL hd hN s₀ T₀ ω₀ (fun _ => false)) jv (Sum.inl (s, x)) =
          swAtom ω₀ jv (Sum.inl (s, x)) := by unfold swAtom; rw [hbit]
      rw [this]
      exact swAtom_self_eq_swPerm hL hd ω₀ (Sum.inl (s, x))
    simp only [show swOfVertex hL hd v.1 = jv from rfl, hj, ite_true]
    rw [hsum_single ⟨baseHFull hL hd hN s₀ T₀ ω₀ v.1, (baseHFull_mem_blk0 hL hd hN s₀ T₀ ω₀ v.1).not.mpr v.2⟩]
    have hw_eq : wFullOf hL hd hN β q s₀ T₀ ω₀ f
        ⟨baseHFull hL hd hN s₀ T₀ ω₀ v.1, (baseHFull_mem_blk0 hL hd hN s₀ T₀ ω₀ v.1).not.mpr v.2⟩ =
        target (layerPerm hL hd ω₀ s x) := by
      have h1 := hbase_w (layerPerm hL hd ω₀ s x) (hbase_eq ▸ (baseHFull_mem_blk0 hL hd hN s₀ T₀ ω₀ v.1).not.mpr v.2)
      convert h1 using 2
      exact Subtype.ext hbase_eq
    rw [hw_eq, hRHS_sum]
    symm
    rw [Finset.sum_eq_single (layerPerm hL hd ω₀ s x)]
    · unfold extLayerMat; simp [hnot_both, P, mx]
    · intro y _ hne; unfold extLayerMat; simp [hnot_both, hne, P, mx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hboth : x ∉ blockedAtLayer hL hd hN P s ω₀ ∧ mx ∉ blockedAtLayer hL hd hN P s ω₀ :=
      hjv_iff.mp hj
    have hswap_v : Equiv.swap (portA jv) (portB jv) v.1 = Sum.inl (s, mx) := by
      change Equiv.swap (portA (Sum.inl (edgeSwOf hL hd s x)))
        (portB (Sum.inl (edgeSwOf hL hd s x))) (Sum.inl (s, x)) = Sum.inl (s, mx)
      by_cases ha : isAnchor (layerM hd s) x = true
      · have hA : portA (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, x) := by simp [edgeSwOf, ha, portA]
        have hB : portB (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, mx) := by simp [edgeSwOf, ha, portB, mx, mate]
        rw [hA, hB, Equiv.swap_apply_left]
      · have hB : portB (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, x) := by simp [edgeSwOf, ha, portB, stepT_prevT]
        have hA : portA (Sum.inl (edgeSwOf hL hd s x)) = Sum.inl (s, mx) := by simp [edgeSwOf, ha, portA, mx, mate]
        rw [hA, hB, Equiv.swap_apply_right]
    have hbase_v_not : basePerm hd hN v.1 ∉ blk0 hL hd hN s₀ T₀ ω₀ := by
      have hsw : basePerm hd hN v.1 = baseHFull hL hd hN s₀ T₀ ω₀ v.1 := by
        simp only [baseHFull, netPerm, Equiv.Perm.mul_apply]
        congr 1; rw [← swAtom_self_eq_swPerm]; simp [swAtom, extCfg, hj, jv]
      rw [hsw]; exact (baseHFull_mem_blk0 hL hd hN s₀ T₀ ω₀ v.1).not.mpr v.2
    have hbase_sw_not : basePerm hd hN (Equiv.swap (portA jv) (portB jv) v.1) ∉ blk0 hL hd hN s₀ T₀ ω₀ := by
      have hv' : Equiv.swap (portA jv) (portB jv) v.1 ∉ blk0 hL hd hN s₀ T₀ ω₀ := by
        rcases vertex_is_port hL hd v.1 with h1 | h1
        · rw [h1, Equiv.swap_apply_left]; exact free_portB_not_blk0 hL hd hN s₀ T₀ ω₀ ⟨jv, hj⟩
        · rw [h1, Equiv.swap_apply_right]; exact free_portA_not_blk0 hL hd hN s₀ T₀ ω₀ ⟨jv, hj⟩
      have hbase' : basePerm hd hN (Equiv.swap (portA jv) (portB jv) v.1) =
          baseHFull hL hd hN s₀ T₀ ω₀ (Equiv.swap (portA jv) (portB jv) v.1) := by
        simp only [baseHFull, netPerm, Equiv.Perm.mul_apply]
        congr 1; rw [← swAtom_self_eq_swPerm, swOfVertex_swap_self]; simp [swAtom, extCfg, hj, jv]
      rw [hbase']; exact (baseHFull_mem_blk0 hL hd hN s₀ T₀ ω₀ _).not.mpr hv'
    simp only [show swOfVertex hL hd v.1 = jv from rfl, hj, ite_false]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_single ⟨basePerm hd hN v.1, hbase_v_not⟩,
      hsum_single ⟨basePerm hd hN (Equiv.swap (portA jv) (portB jv) v.1), hbase_sw_not⟩]
    have hw1 : wFullOf hL hd hN β q s₀ T₀ ω₀ f ⟨basePerm hd hN v.1, hbase_v_not⟩ = target x :=
      hbase_w x hbase_v_not
    have hw2 : wFullOf hL hd hN β q s₀ T₀ ω₀ f
        ⟨basePerm hd hN (Equiv.swap (portA jv) (portB jv) v.1), hbase_sw_not⟩ = target mx := by
      have h1 := hbase_w mx (hswap_v ▸ hbase_sw_not)
      convert h1 using 2
      exact Subtype.ext (congrArg (basePerm hd hN) hswap_v)
    rw [hw1, hw2, hRHS_sum]
    have hswp : swProb β q jv = pEdge β N := rfl
    rw [hswp]
    symm
    have hne : x ≠ mx := (mate_ne hL (layerM hd s) x).symm
    rw [← Finset.sum_subset (s₁ := {x, mx}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
      unfold extLayerMat
      simp [hboth, hne.symm, P, mx]
    · intro y _ hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      unfold extLayerMat
      simp [hboth, hy.1, hy.2, P, mx]

/-- Action of `matMH` on `wFullOf f` at seam-false vertex `Sum.inr (x, false)`. -/
lemma matMH_wFull_seam (f : Tor d L → ℝ) (x : Tor d L)
    (hv : (Sum.inr (x, false) : VNet d L N) ∉ blk0 hL hd hN s₀ T₀ ω₀) :
    (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
      matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
        (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inr (x, false), hv⟩) * wFullOf hL hd hN β q s₀ T₀ ω₀ f u) =
    wFullOf hL hd hN β q s₀ T₀ ω₀ f ⟨Sum.inr (x, false), hv⟩ := by
  set v : HoleV hL hd hN s₀ T₀ ω₀ := ⟨Sum.inr (x, false), hv⟩
  have hjv : swOfVertex hL hd v.1 ∉ used0 hL hd hN s₀ T₀ ω₀ := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with h1 | h2
    · exact hv h1
    · exact pin_not_blk0 hL hd hN s₀ T₀ ω₀
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)) h2
  have hsum_single : ∀ (w : HoleV hL hd hN s₀ T₀ ω₀),
      (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
        (if w.1 = u.1 then (1 : ℝ) else 0) * wFullOf hL hd hN β q s₀ T₀ ω₀ f u) =
      wFullOf hL hd hN β q s₀ T₀ ω₀ f w := by
    intro w
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne; simp [show w.1 ≠ u.1 from fun h => hne (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ w) h
  simp_rw [matMH_col_eval hL hd hN β q s₀ T₀ ω₀ v]
  simp only [hjv, ite_false]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0_notB : (Sum.inl (⟨0, numLayers_pos hd hN⟩, x) : VNet d L N) ∉ blk0 hL hd hN s₀ T₀ ω₀ :=
    fun h => hv ((seam_blocked_iff hL hd hN s₀ T₀ ω₀ x).2.mpr h)
  have hT_notB : (Sum.inr (x, true) : VNet d L N) ∉ blk0 hL hd hN s₀ T₀ ω₀ :=
    pin_not_blk0 hL hd hN s₀ T₀ ω₀
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
  have h1 : basePerm hd hN v.1 = Sum.inl (⟨0, numLayers_pos hd hN⟩, x) := rfl
  have h2 : basePerm hd hN (Equiv.swap (portA (swOfVertex hL hd v.1))
      (portB (swOfVertex hL hd v.1)) v.1) = Sum.inr (x, true) := by
    change basePerm hd hN (Equiv.swap (Sum.inr (x, false)) (Sum.inr (x, true)) (Sum.inr (x, false))) = _
    rw [Equiv.swap_apply_left]; rfl
  rw [h1, h2]
  rw [hsum_single ⟨Sum.inl (⟨0, numLayers_pos hd hN⟩, x), h0_notB⟩,
    hsum_single ⟨Sum.inr (x, true), hT_notB⟩]
  simp [wFullOf, swProb, swOfVertex, v]

end HoleNet

/-- Abstract wrapper around `TothExteriorMinorsAndNextPinKernel` aligning `Decidable` instances. -/
private lemma schur_next_pin_clean {p q m : ℕ}
    (fixed : Fin m → Equiv.Perm (Fin p ⊕ Fin q))
    (last : Equiv.Perm (Fin p ⊕ Fin q))
    (a b : Fin m → Fin p ⊕ Fin q) (prob : Fin m → ℝ)
    (hab : ∀ j, a j ≠ b j) (hprob : ∀ j, 0 ≤ prob j ∧ prob j ≤ 1)
    (net : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q))
    (mass : (Fin m → Bool) → ℝ)
    (good : (Fin m → Bool) → Prop)
    (hnet : ∀ ω, net ω = ((List.finRange m).map
      (fun j => fixed j * (if ω j then Equiv.swap (a j) (b j) else 1))).prod * last)
    (hmass : ∀ ω, mass ω = ∏ j, if ω j then prob j else 1 - prob j)
    (hgood : ∀ ω, good ω ↔ ∀ v : Fin p ⊕ Fin q, ∃ k ∈ Finset.range (p + q + 1),
      ∃ i : Fin p, ((net ω : _ → _)^[k]) v = Sum.inl i)
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hM : ∀ i j, M i j = ∑ ω, mass ω * (if net ω j = i then 1 else 0))
    (Z : ℝ) (hZ : Z = ∑ ω, if good ω then mass ω else 0) (hZpos : 0 < Z) :
    let A : Matrix (Fin p) (Fin p) ℝ := fun i j => M (Sum.inl i) (Sum.inl j)
    let B : Matrix (Fin p) (Fin q) ℝ := fun i j => M (Sum.inl i) (Sum.inr j)
    let C : Matrix (Fin q) (Fin p) ℝ := fun i j => M (Sum.inr i) (Sum.inl j)
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j => M (Sum.inr i) (Sum.inr j)
    let H := A + B * (1 - Q)⁻¹ * C
    0 < Matrix.det (1 - Q) ∧
    ∀ iy ix : Fin p,
      Z * H iy ix = ∑ ω, if good ω then mass ω *
        (if ((net ω : _ → _)^[
          ((List.range (p + q + 1)).filter (fun k => decide (0 < k ∧ ∃ i : Fin p,
            ((net ω : _ → _)^[k]) (Sum.inl ix) = Sum.inl i))).headD (p + q)])
          (Sum.inl ix) = Sum.inl iy then 1 else 0) else 0 := by
  intro A B C Q H
  obtain ⟨_, _, hSchur⟩ := Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
    p q m fixed last a b prob hab hprob
  set net0 : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q) := fun ω =>
    ((List.finRange m).map (fun j => fixed j * (if ω j then Equiv.swap (a j) (b j) else 1))).prod * last
  set mass0 : (Fin m → Bool) → ℝ := fun ω => ∏ j, if ω j then prob j else 1 - prob j
  set good0 : (Fin m → Bool) → Prop := fun ω => ∀ v : Fin p ⊕ Fin q,
    ∃ k ∈ Finset.range (p + q + 1), ∃ i : Fin p, ((fun z => net0 ω z)^[k]) v = Sum.inl i
  set Z0 : ℝ := ∑ ω : Fin m → Bool, if good0 ω then mass0 ω else 0
  set M0 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
    ∑ ω : Fin m → Bool, mass0 ω • (fun i j => if net0 ω j = i then (1 : ℝ) else 0)
  have hmat_sum_apply : ∀ (α ι : Type) [Fintype α] (c : α → ℝ) (F : α → Matrix ι ι ℝ) (i j : ι),
      (∑ a, c a • F a) i j = ∑ a, c a * F a i j := by
    intro α ι _ c F i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hZ0_eq : Z = Z0 := by
    rw [hZ]
    apply Finset.sum_congr rfl
    intro ω _
    refine ite_eq_ite_of_iff ((hgood ω).trans (by
      have hfn : (net ω : _ → _) = (fun z => net0 ω z) := funext fun z => by simp [net0, hnet ω]
      simp only [good0, hfn]))
      (fun _ => hmass ω) (fun _ => rfl)
  have hM0_eq : M = M0 := by
    ext i j
    rw [hM i j]
    have hm_ev := hmat_sum_apply (Fin m → Bool) (Fin p ⊕ Fin q) mass0
      (fun ω : Fin m → Bool => ((fun a b => if net0 ω b = a then (1 : ℝ) else 0) : Matrix _ _ ℝ)) i j
    rw [show M0 i j = _ from hm_ev]
    apply Finset.sum_congr rfl
    intro ω _
    rw [hmass ω]
    congr 1
    exact ite_eq_ite_of_iff (by rw [hnet ω]) (fun _ => rfl) (fun _ => rfl)
  have hZ0_pos : 0 < Z0 := hZ0_eq ▸ hZpos
  obtain ⟨_, hdet0, _, _, hSH0, _⟩ := hSchur hZ0_pos
  let A0 : Matrix (Fin p) (Fin p) ℝ := fun i j => M0 (Sum.inl i) (Sum.inl j)
  let B0 : Matrix (Fin p) (Fin q) ℝ := fun i j => M0 (Sum.inl i) (Sum.inr j)
  let C0 : Matrix (Fin q) (Fin p) ℝ := fun i j => M0 (Sum.inr i) (Sum.inl j)
  let Q0 : Matrix (Fin q) (Fin q) ℝ := fun i j => M0 (Sum.inr i) (Sum.inr j)
  have hQ0_eq : Q = Q0 := by
    ext i j; exact congrFun (congrFun hM0_eq (Sum.inr i)) (Sum.inr j)
  have hH0_eq : H = A0 + B0 * (1 - Q0)⁻¹ * C0 := by
    dsimp only [H, A, B, C, Q, A0, B0, C0, Q0]; rw [hM0_eq]
  refine ⟨hQ0_eq.symm ▸ hdet0, ?_⟩
  intro iy ix
  have hentry := congrFun (congrFun hSH0 iy) ix
  have hsh_ev := hmat_sum_apply (Fin m → Bool) (Fin p)
    (fun ω : Fin m → Bool => if good0 ω then mass0 ω / Z0 else 0)
    (fun ω : Fin m → Bool => ((fun i j : Fin p =>
      if ((fun z => net0 ω z)^[
        ((List.range (p + q + 1)).filter (fun k => decide (0 < k ∧ ∃ i' : Fin p,
          ((fun z => net0 ω z)^[k]) (Sum.inl j) = Sum.inl i'))).headD (p + q)])
        (Sum.inl j) = Sum.inl i then (1 : ℝ) else 0) : Matrix (Fin p) (Fin p) ℝ)) iy ix
  have hentry' : (∑ a : Fin m → Bool,
      (if good0 a then mass0 a / Z0 else 0) *
        if ((fun z => net0 a z)^[
          ((List.range (p + q + 1)).filter (fun k => decide (0 < k ∧ ∃ i' : Fin p,
            ((fun z => net0 a z)^[k]) (Sum.inl ix) = Sum.inl i'))).headD (p + q)])
          (Sum.inl ix) = Sum.inl iy then (1 : ℝ) else 0) = (A0 + B0 * (1 - Q0)⁻¹ * C0) iy ix :=
    hsh_ev.symm.trans hentry
  rw [hH0_eq, ← hentry', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hfn : (net ω : _ → _) = (fun z => net0 ω z) := funext fun z => by simp [net0, hnet ω]
  have hgd : good0 ω ↔ good ω := ((hgood ω).trans (by simp only [good0, hfn])).symm
  change Z * ((if good0 ω then mass0 ω / Z0 else 0) * _) = _
  rw [ite_eq_ite_of_iff (dQ := Classical.propDecidable _) hgd (fun _ => rfl) (fun _ => rfl)]
  by_cases hg : good ω
  · simp only [hg, ite_true]
    rw [← hZ0_eq, show mass0 ω = mass ω from (hmass ω).symm]
    have hZne : Z ≠ 0 := hZpos.ne'
    have hmul : Z * (mass ω / Z) = mass ω := mul_div_cancel₀ _ hZne
    rw [← mul_assoc, hmul]
    congr 1
    have hfilt : (List.range (p + q + 1)).filter (fun k =>
        decide (0 < k ∧ ∃ i : Fin p, ((fun z => net0 ω z)^[k]) (Sum.inl ix) = Sum.inl i)) =
        (List.range (p + q + 1)).filter (fun k =>
          decide (0 < k ∧ ∃ i : Fin p, ((net ω : _ → _)^[k]) (Sum.inl ix) = Sum.inl i)) := by
      congr 1; funext k
      exact decide_eq_decide.mpr (by rw [← hfn])
    exact ite_eq_ite_of_iff (by rw [hfilt, ← hfn]) (fun _ => rfl) (fun _ => rfl)
  · simp [hg]

/-- Step 1 of the fiber identity: invoke `TothExteriorMinorsAndNextPinKernel` to get invertibility
of `1 - QH` and identify each `(x, y)` fiber return probability with `Z * HH iy ix`. -/
lemma schur_data_fiber {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω₀ : SwCfg d L N hd) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let Z := cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀)
    let MH := matMH hL hd hN β q s₀ T₀ ω₀
    let AH : Matrix (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀))
        (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀)) ℝ := fun i j => MH (Sum.inl i) (Sum.inl j)
    let BH : Matrix (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀))
        (Fin (qCard hL hd hN s₀ T₀ ω₀)) ℝ := fun i j => MH (Sum.inl i) (Sum.inr j)
    let CH : Matrix (Fin (qCard hL hd hN s₀ T₀ ω₀))
        (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀)) ℝ := fun i j => MH (Sum.inr i) (Sum.inl j)
    let QH : Matrix (Fin (qCard hL hd hN s₀ T₀ ω₀))
        (Fin (qCard hL hd hN s₀ T₀ ω₀)) ℝ := fun i j => MH (Sum.inr i) (Sum.inr j)
    let HH := AH + BH * (1 - QH)⁻¹ * CH
    0 < Matrix.det (1 - QH) ∧
    ∀ (x y : Tor d L) (hx : x ∈ T₀) (hy : y ∈ T₀),
      let ix := eqP s₀ T₀ ⟨Sum.inl (s₀, x), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
      let iy := eqP s₀ T₀ ⟨Sum.inl (s₀, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
        nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) =
      Z * HH iy ix := by
  intro P Z MH AH BH CH QH HH
  have habH : ∀ k, aH hL hd hN s₀ T₀ ω₀ k ≠ bH hL hd hN s₀ T₀ ω₀ k := fun k h =>
    portA_ne_portB hL hd _ (Subtype.ext_iff.mp ((eqVH hL hd hN s₀ T₀ ω₀).injective h))
  have hprobH : ∀ k, 0 ≤ probH hL hd hN β q s₀ T₀ ω₀ k ∧ probH hL hd hN β q s₀ T₀ ω₀ k ≤ 1 :=
    fun k => swProb_mem_Icc hβ hN hq0.le hq1.le _
  set ZH : ℝ := ∑ ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool,
    if goodH hL hd hN s₀ T₀ ω₀ ωf then massH hL hd hN β q s₀ T₀ ω₀ ωf else 0
  have hZH_pos : 0 < ZH := by
    let ωf₀ : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool :=
      fun k => ω₀ ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1
    have hext0 : extCfg hL hd hN s₀ T₀ ω₀ ωf₀ = ω₀ := by
      ext j; by_cases hj : j ∈ used0 hL hd hN s₀ T₀ ω₀ <;> simp [extCfg, hj, ωf₀]
    have hgood0 : goodH hL hd hN s₀ T₀ ω₀ ωf₀ :=
      (goodH_iff_exposureOf hL hd hN s₀ T₀ ω₀ ωf₀).mpr (by rw [hext0])
    have hm0 : 0 < massH hL hd hN β q s₀ T₀ ω₀ ωf₀ := by
      apply Finset.prod_pos
      intro k _
      cases h : ((eqFree hL hd hN s₀ T₀ ω₀).symm k).1 with
      | inl _ =>
        cases ωf₀ k <;> simp [probH, swProb, h]
        · linarith [pEdge_lt_one (β := β) (N := N)]
        · exact pEdge_pos hβ hN
      | inr _ =>
        cases ωf₀ k <;> simp [probH, swProb, h] <;> linarith
    have hle : massH hL hd hN β q s₀ T₀ ω₀ ωf₀ ≤ ZH := by
      calc massH hL hd hN β q s₀ T₀ ω₀ ωf₀ =
            (if goodH hL hd hN s₀ T₀ ω₀ ωf₀ then massH hL hd hN β q s₀ T₀ ω₀ ωf₀ else 0) := by
            simp [hgood0]
        _ ≤ ZH := Finset.single_le_sum
            (f := fun ωf => if goodH hL hd hN s₀ T₀ ω₀ ωf then massH hL hd hN β q s₀ T₀ ω₀ ωf else 0)
            (fun ωf _ => by
              split_ifs
              · exact Finset.prod_nonneg (fun k _ => by
                  have := hprobH k; cases ωf k <;> simp <;> linarith)
              · exact le_rfl) (Finset.mem_univ ωf₀)
    exact lt_of_lt_of_le hm0 hle
  obtain ⟨hdetPos, hZH_HH⟩ := schur_next_pin_clean
    (fixedH hL hd hN s₀ T₀ ω₀) (lastH hL hd hN s₀ T₀ ω₀)
    (aH hL hd hN s₀ T₀ ω₀) (bH hL hd hN s₀ T₀ ω₀) (probH hL hd hN β q s₀ T₀ ω₀)
    habH hprobH
    (netH hL hd hN s₀ T₀ ω₀) (massH hL hd hN β q s₀ T₀ ω₀) (goodH hL hd hN s₀ T₀ ω₀)
    (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    MH (matMH_apply hL hd hN β q s₀ T₀ ω₀) ZH rfl hZH_pos
  refine ⟨hdetPos, ?_⟩
  let massUsed : ℝ := ∏ j ∈ used0 hL hd hN s₀ T₀ ω₀, if ω₀ j then swProb β q j else 1 - swProb β q j
  have hZ_eq : Z = massUsed * ZH := by
    have h1 := fiber_sum_eq hL hd hN β q s₀ T₀ ω₀ (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1]
    unfold Z cfgProb
    apply Finset.sum_congr rfl
    intro ω _
    exact ite_eq_ite_of_iff Iff.rfl (fun _ => rfl) (fun _ => rfl)
  intro x y hx hy ix iy
  have hLHS : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
      nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) =
      massUsed * ∑ ωf : Fin (mFree hL hd hN s₀ T₀ ω₀) → Bool,
        if goodH hL hd hN s₀ T₀ ω₀ ωf then massH hL hd hN β q s₀ T₀ ω₀ ωf *
          (if nextPinV hL hd hN P (extCfg hL hd hN s₀ T₀ ω₀ ωf) (Sum.inl (s₀, x)) = Sum.inl (s₀, y)
            then 1 else 0)
        else 0 := by
    have hfib := fiber_sum_eq hL hd hN β q s₀ T₀ ω₀
      (fun ω => if nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y) then 1 else 0)
    dsimp only [massUsed]
    rw [← hfib]
    unfold cfgProb
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h1 : exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ <;>
      by_cases h2 : nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y) <;>
      simp [h1, h2, P, pinP]
  rw [hLHS, hZ_eq, mul_assoc]
  congr 1
  rw [hZH_HH iy ix]
  apply Finset.sum_congr rfl
  intro ωf _
  by_cases hg : goodH hL hd hN s₀ T₀ ω₀ ωf
  · simp only [hg, ite_true]
    congr 1
    have hxP : (Sum.inl (s₀, x) : VNet d L N) ∈ pinP d L N s₀ T₀ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    set vx : HoleV hL hd hN s₀ T₀ ω₀ := ⟨Sum.inl (s₀, x), pin_not_blk0 hL hd hN s₀ T₀ ω₀ hxP⟩
    have hvx_eq : eqVH hL hd hN s₀ T₀ ω₀ vx = Sum.inl ix := by
      have hxP' : (Sum.inl (s₀, x) : VNet d L N) ∈ softPins d L N ∪ testPins s₀ T₀ := hxP
      simp only [eqVH, Equiv.coe_fn_mk, vx, hxP', dite_true]; rfl
    have hiff_hit : ∀ k : ℕ,
        (∃ i, ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k]) (Sum.inl ix) = Sum.inl i) ↔
        ((netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) : _ → _)^[k]) (Sum.inl (s₀, x)) ∈ P := by
      intro k
      rw [← hvx_eq]
      have hiter := netH_iter_eq hL hd hN s₀ T₀ ω₀ ωf k vx
      rw [← hiter]
      cases hz : ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k]) (eqVH hL hd hN s₀ T₀ ω₀ vx) with
      | inl i =>
        simp only [Sum.inl.injEq, exists_eq', true_iff]
        exact ((eqP s₀ T₀).symm i).2
      | inr j =>
        simp only [reduceCtorEq, exists_false, false_iff]
        exact (Finset.mem_sdiff.mp ((eqQ hL hd hN s₀ T₀ ω₀).symm j).2).2
    set k1 := ((List.range (pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀ + 1)).filter
      (fun k => decide (0 < k ∧ ∃ i, ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k])
        (Sum.inl ix) = Sum.inl i))).headD
      (pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀)
    set k2 := hitStep hL hd hN P (extCfg hL hd hN s₀ T₀ ω₀ ωf) (Sum.inl (s₀, x))
    have hk_eq : k1 = k2 := by
      have h2spec := hitStep_spec hL hd hN P (extCfg hL hd hN s₀ T₀ ω₀ ωf)
        (Finset.mem_union_right (softPins d L N) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
      obtain ⟨hc1, hc2, hc3, _⟩ := cycleLen_spec (netH hL hd hN s₀ T₀ ω₀ ωf) (Sum.inl ix)
      have hcard_sum : Fintype.card (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕
          Fin (qCard hL hd hN s₀ T₀ ω₀)) =
          pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀ := by simp
      set l1 := (List.range (pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀ + 1)).filter
        (fun k => decide (0 < k ∧ ∃ i, ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k])
          (Sum.inl ix) = Sum.inl i))
      have hm1 : ∀ k, k ∈ l1 ↔ k ≤ pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀ ∧
          0 < k ∧ ∃ i, ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k]) (Sum.inl ix) = Sum.inl i := by
        intro k; simp [l1]
      have hmem_cy : cycleLen (netH hL hd hN s₀ T₀ ω₀ ωf) (Sum.inl ix) ∈ l1 :=
        (hm1 _).mpr ⟨hcard_sum ▸ hc2, hc1, ix, hc3⟩
      have hpw : l1.Pairwise (· < ·) := List.pairwise_lt_range.filter _
      have hk1_spec : k1 ∈ l1 ∧ ∀ k ∈ l1, k1 ≤ k := by
        change l1.headD _ ∈ l1 ∧ ∀ t ∈ l1, l1.headD _ ≤ t
        generalize l1 = L at hmem_cy hpw ⊢
        cases L with
        | nil => simp at hmem_cy
        | cons a as =>
          simp only [List.headD_cons, List.mem_cons, true_or, true_and]
          rintro b (rfl | hb)
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw).1 b hb).le
      obtain ⟨hk1_le, hk1_pos, hk1_hit⟩ := (hm1 k1).mp hk1_spec.1
      apply le_antisymm
      · by_cases hle : k2 ≤ pCard (d := d) (L := L) (N := N) s₀ T₀ + qCard hL hd hN s₀ T₀ ω₀
        · exact hk1_spec.2 k2 ((hm1 k2).mpr ⟨hle, h2spec.1, (hiff_hit k2).mpr h2spec.2.2.1⟩)
        · omega
      · exact h2spec.2.2.2 k1 hk1_pos ((hiff_hit k1).mp hk1_hit)
    have hval_iff : nextPinV hL hd hN P (extCfg hL hd hN s₀ T₀ ω₀ ωf) (Sum.inl (s₀, x)) = Sum.inl (s₀, y) ↔
        ((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k1]) (Sum.inl ix) = Sum.inl iy := by
      change ((netPerm hL hd hN (extCfg hL hd hN s₀ T₀ ω₀ ωf) : _ → _)^[k2]) (Sum.inl (s₀, x)) =
          Sum.inl (s₀, y) ↔ _
      rw [← hk_eq, ← hvx_eq]
      have hiter := netH_iter_eq hL hd hN s₀ T₀ ω₀ ωf k1 vx
      rw [← hiter]
      constructor
      · intro h
        have heq_VH : (eqVH hL hd hN s₀ T₀ ω₀).symm
            (((netH hL hd hN s₀ T₀ ω₀ ωf : _ → _)^[k1]) (eqVH hL hd hN s₀ T₀ ω₀ vx)) =
            (eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inl iy) :=
          Subtype.ext (by simpa [eqVH, iy] using h)
        exact (eqVH hL hd hN s₀ T₀ ω₀).symm.injective heq_VH
      · intro h; rw [h]; simp [eqVH, iy]
    exact ite_eq_ite_of_iff hval_iff (fun _ => rfl) (fun _ => rfl)
  · simp [hg]

/-- Core fiber identity connecting `TothExteriorMinorsAndNextPinKernel` and `KilledData`:
On every exposure fiber `exposureOf ω = exposureOf ω₀`, the conditional sum of next-pin return
probabilities over `x ∈ T₀` equals `ipT (Uext ω₀ *ᵥ etaT T₀) (mkKilledData ω₀).f`. -/
theorem fiber_return_eq_ip_Uf {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (ω₀ : SwCfg d L N hd) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let Z := cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀)
    (∑ x ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
      nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀)) =
      Z * ipT (Uext hL hd hN β q s₀ T₀ ω₀ *ᵥ etaT T₀)
        (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₀).f := by
  intro P Z
  let MH := matMH hL hd hN β q s₀ T₀ ω₀
  let AH : Matrix (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀))
      (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀)) ℝ := fun i j => MH (Sum.inl i) (Sum.inl j)
  let BH : Matrix (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀))
      (Fin (qCard hL hd hN s₀ T₀ ω₀)) ℝ := fun i j => MH (Sum.inl i) (Sum.inr j)
  let CH : Matrix (Fin (qCard hL hd hN s₀ T₀ ω₀))
      (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀)) ℝ := fun i j => MH (Sum.inr i) (Sum.inl j)
  let QH : Matrix (Fin (qCard hL hd hN s₀ T₀ ω₀))
      (Fin (qCard hL hd hN s₀ T₀ ω₀)) ℝ := fun i j => MH (Sum.inr i) (Sum.inr j)
  let HH := AH + BH * (1 - QH)⁻¹ * CH
  obtain ⟨hdetPos, hnext_eq_HH⟩ := schur_data_fiber hL hd hN hβ hq0 hq1 s₀ T₀ ω₀
  -- Step 2: Solve the harmonic equation `wQ ᵥ* (1 - QH) = indT ᵥ* BH`!
  let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₀
  let indT : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) → ℝ :=
    fun i => if ((eqP s₀ T₀).symm i).1 ∈ testPins s₀ T₀ then 1 else 0
  let wQ : Fin (qCard hL hd hN s₀ T₀ ω₀) → ℝ :=
    fun j => wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr j))
  have hwP : ∀ i : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀),
      wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inl i)) = indT i := by
    intro i
    change wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f
      ⟨((eqP s₀ T₀).symm i).1, pin_not_blk0 hL hd hN s₀ T₀ ω₀ ((eqP s₀ T₀).symm i).2⟩ = indT i
    rcases Finset.mem_union.mp ((eqP s₀ T₀).symm i).2 with hE | hT
    · rcases Finset.mem_image.mp hE with ⟨x, _, hx⟩
      have hnotT : ((eqP s₀ T₀).symm i).1 ∉ testPins s₀ T₀ :=
        Finset.disjoint_left.mp (disjoint_softPins_testPins s₀ T₀) hE
      have hind : indT i = 0 := by simp [indT, hnotT]
      rw [hind]
      simp [wFullOf, ← hx]
    · rcases Finset.mem_image.mp hT with ⟨x, hx, heq⟩
      have hind : indT i = 1 := by simp [indT, hT]
      rw [hind]
      simp only [wFullOf, ← heq, wLayerOf, le_refl, Nat.sub_self,
        extSegMat, Matrix.transpose_one, Matrix.one_mulVec]
      exact kd.hf_on_T x hx
  have hHarmQ : indT ᵥ* BH + wQ ᵥ* QH = wQ := by
    funext j
    let vj : HoleV hL hd hN s₀ T₀ ω₀ := (eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr j)
    have hvj_notP : vj.1 ∉ P := (Finset.mem_sdiff.mp ((eqQ hL hd hN s₀ T₀ ω₀).symm j).2).2
    have hsum_split : (indT ᵥ* BH + wQ ᵥ* QH) j =
        ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u := by
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp (eqVH hL hd hN s₀ T₀ ω₀).symm
        (fun u => matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
          wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u),
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        exact (mul_comm _ _).trans (congrArg₂ (· * ·)
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inr j))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inl i)).symm)
          (hwP i).symm)
      · apply Finset.sum_congr rfl; intro k _
        exact (mul_comm _ _).trans (congrArg (· * wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f
            ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr k)))
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inr j))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr k)).symm))
    rw [hsum_split]
    cases hv1 : vj.1 with
    | inl sx =>
      rcases sx with ⟨s, x⟩
      have hveq : vj = ⟨Sum.inl (s, x), hv1 ▸ vj.2⟩ := Subtype.ext hv1
      have harg : (Sum.inr j : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) =
          eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s, x), hv1 ▸ vj.2⟩ :=
        ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr j)).symm.trans
          (congrArg (eqVH hL hd hN s₀ T₀ ω₀) hveq)
      have hsum_eq : (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u) =
          ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
            matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
              (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s, x), hv1 ▸ vj.2⟩) *
              wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u :=
        Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (matMH hL hd hN β q s₀ T₀ ω₀ _) harg))
      rw [hsum_eq, matMH_wFull_inl]
      rcases eq_or_ne s s₀ with rfl | hs
      · have hxnot : x ∉ T₀ := fun hx =>
          hvj_notP (hv1.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
        simp only [ite_true]
        rw [← kd.hf_off_T x hxnot]
        change kd.f x = wFullOf hL hd hN β q s T₀ ω₀ kd.f vj
        rw [hveq]
        simp [wFullOf, wLayerOf, extSegMat]
      · simp only [hs, ite_false]
        change wLayerOf hL hd hN β q s₀ T₀ ω₀ kd.f s x = wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f vj
        rw [hveq]; rfl
    | inr xb =>
      rcases xb with ⟨x, b⟩
      cases b with
      | false =>
        have hveq : vj = ⟨Sum.inr (x, false), hv1 ▸ vj.2⟩ := Subtype.ext hv1
        have harg : (Sum.inr j : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) =
            eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inr (x, false), hv1 ▸ vj.2⟩ :=
          ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr j)).symm.trans
            (congrArg (eqVH hL hd hN s₀ T₀ ω₀) hveq)
        have hsum_eq : (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
            matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
              wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u) =
            ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
              matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
                (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inr (x, false), hv1 ▸ vj.2⟩) *
                wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u :=
          Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (matMH hL hd hN β q s₀ T₀ ω₀ _) harg))
        rw [hsum_eq, matMH_wFull_seam]
        exact congrArg (wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f) hveq.symm
      | true =>
        exfalso
        exact hvj_notP (hv1.symm ▸ Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
  have hwQ_sol : wQ = indT ᵥ* (BH * (1 - QH)⁻¹) := by
    have hsub : wQ ᵥ* (1 - QH) = indT ᵥ* BH := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one]
      have h := congrArg (fun v => v - wQ ᵥ* QH) hHarmQ.symm
      simpa [add_sub_cancel_right] using h
    have hinv : (1 - QH) * (1 - QH)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (1 - QH) (isUnit_iff_ne_zero.mpr hdetPos.ne')
    calc wQ = wQ ᵥ* 1 := (Matrix.vecMul_one wQ).symm
      _ = wQ ᵥ* ((1 - QH) * (1 - QH)⁻¹) := by rw [hinv]
      _ = (wQ ᵥ* (1 - QH)) ᵥ* (1 - QH)⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (indT ᵥ* BH) ᵥ* (1 - QH)⁻¹ := by rw [hsub]
      _ = indT ᵥ* (BH * (1 - QH)⁻¹) := Matrix.vecMul_vecMul _ _ _
  -- Step 3: Evaluate `(indT ᵥ* HH) ix = (Uextᵀ *ᵥ kd.f) x` and sum over `x ∈ T₀`:
  have hindT_HH : ∀ (x : Tor d L) (hx : x ∈ T₀),
      let ix := eqP s₀ T₀ ⟨Sum.inl (s₀, x), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
      (indT ᵥ* HH) ix = ((Uext hL hd hN β q s₀ T₀ ω₀)ᵀ *ᵥ kd.f) x := by
    intro x hx ix
    have h1 : (indT ᵥ* HH) ix = (indT ᵥ* AH + wQ ᵥ* CH) ix := by
      dsimp only [HH]
      rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← hwQ_sol]
    rw [h1]
    let vx : HoleV hL hd hN s₀ T₀ ω₀ := (eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inl ix)
    have hvx1 : vx.1 = Sum.inl (s₀, x) := by simp [vx, eqVH, ix]
    have hsum_split : (indT ᵥ* AH + wQ ᵥ* CH) ix =
        ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inl ix) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u := by
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp (eqVH hL hd hN s₀ T₀ ω₀).symm
        (fun u => matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inl ix) *
          wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u),
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        exact (mul_comm _ _).trans (congrArg₂ (· * ·)
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inl ix))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inl i)).symm)
          (hwP i).symm)
      · apply Finset.sum_congr rfl; intro k _
        exact (mul_comm _ _).trans (congrArg (· * wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f
            ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr k)))
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inl ix))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr k)).symm))
    rw [hsum_split]
    have hveq : vx = ⟨Sum.inl (s₀, x), hvx1 ▸ vx.2⟩ := Subtype.ext hvx1
    have harg : (Sum.inl ix : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) =
        eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s₀, x), hvx1 ▸ vx.2⟩ :=
      ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inl ix)).symm.trans
        (congrArg (eqVH hL hd hN s₀ T₀ ω₀) hveq)
    have hsum_eq : (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
        matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inl ix) *
          wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u) =
        ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
            (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s₀, x), hvx1 ▸ vx.2⟩) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ kd.f u :=
      Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (matMH hL hd hN β q s₀ T₀ ω₀ _) harg))
    rw [hsum_eq, matMH_wFull_inl]
    simp
  -- Combine Step 1 and Step 3:
  have hLHS_sum : (∑ x ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
      nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀)) =
      ∑ x ∈ T₀, Z * ((Uext hL hd hN β q s₀ T₀ ω₀)ᵀ *ᵥ kd.f) x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← hindT_HH x hx]
    have hsplit : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
        nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀) =
        ∑ y ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
          exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
          nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) := by
      unfold cfgProb
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h1 : exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀
      · by_cases h2 : nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀
        · rcases Finset.mem_image.mp h2 with ⟨y₀, hy₀, heq⟩
          rw [Finset.sum_eq_single y₀]
          · simp only [h1, h2, and_self, ite_true]
            simp only [heq.symm, and_self, ite_true]
          · intro y _ hne
            have hne' : nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ≠ Sum.inl (s₀, y) := by
              rw [← heq]; intro h; injection h with h'; exact hne (Prod.mk.inj h').2.symm
            simp [hne']
          · intro h; exact absurd hy₀ h
        · simp only [h1, h2, and_false, ite_false]
          symm
          apply Finset.sum_eq_zero
          intro y hy
          have hne : nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ≠ Sum.inl (s₀, y) := fun h =>
            h2 (h ▸ Finset.mem_image.mpr ⟨y, hy, rfl⟩)
          simp [hne]
      · simp [h1]
    rw [hsplit]
    set ix := eqP s₀ T₀ ⟨Sum.inl (s₀, x), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    have hsum_y : (∑ y ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
        nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y))) =
        Z * ∑ y ∈ T₀.attach, HH (eqP s₀ T₀ ⟨Sum.inl (s₀, y.1),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩)⟩) ix := by
      rw [Finset.mul_sum, ← Finset.sum_attach T₀]
      apply Finset.sum_congr rfl
      intro y _
      exact hnext_eq_HH x y.1 hx y.2
    rw [hsum_y]
    congr 1
    simp only [Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp (eqP s₀ T₀) (fun i => indT i * HH i ix)]
    have hterm : ∀ i : {v : VNet d L N // v ∈ pinP d L N s₀ T₀},
        indT (eqP s₀ T₀ i) * HH (eqP s₀ T₀ i) ix =
        if i.1 ∈ testPins s₀ T₀ then HH (eqP s₀ T₀ i) ix else 0 := by
      intro i; simp [indT]
    simp_rw [hterm, ← Finset.sum_filter]
    refine Finset.sum_nbij
      (fun y => ⟨Sum.inl (s₀, y.1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩)⟩)
      ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩
    · intro a _ b _ h
      have h1 := congrArg Subtype.val h
      injection h1 with h2
      exact Subtype.ext (Prod.mk.inj h2).2
    · intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      rcases Finset.mem_image.mp hmem with ⟨y, hy, heq⟩
      exact ⟨⟨y, hy⟩, Finset.mem_attach _ _, Subtype.ext heq⟩
    · intro y _; rfl
  rw [hLHS_sum, ← Finset.mul_sum]
  congr 1
  rw [ipT_mulVec]
  unfold ipT etaT
  symm
  have hfilt : (Finset.univ.filter (fun x : Tor d L => x ∈ T₀)) = T₀ := by ext x; simp
  simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfilt]
  rfl

/-- Master Section 2 Identity:
`|T₀| * returnRate β q s₀ T₀ = cfgExp β q (fun ω => ipT (Uext ω *ᵥ etaT T₀) (mkKilledData ω).f)`. -/
theorem card_mul_returnRate_eq_cfgExp_ip_Uf {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty) :
    (T₀.card : ℝ) * returnRate hL hd hN β q s₀ T₀ =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
          (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f) := by
  let P := softPins d L N ∪ testPins s₀ T₀
  have hcard_pos : (0 : ℝ) < T₀.card := Nat.cast_pos.mpr hT₀.card_pos
  unfold returnRate
  rw [mul_div_cancel₀ _ hcard_pos.ne']
  set EImg := Finset.univ.image (exposureOf hL hd hN P)
  have hLHS : (∑ x ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀)) =
      ∑ e ∈ EImg, ∑ x ∈ T₀, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        exposureOf hL hd hN P ω = e ∧
        nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    unfold cfgProb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.sum_eq_single (exposureOf hL hd hN P ω)]
    · by_cases h : nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀ <;> simp [h]
    · intro e _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩) h
  have hRHS : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
        (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f) =
      ∑ e ∈ EImg, ∑ ω : SwCfg d L N hd,
        if exposureOf hL hd hN P ω = e then
          cfgMass β q ω * ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
            (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f
        else 0 := by
    unfold cfgExp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.sum_eq_single (exposureOf hL hd hN P ω)]
    · simp
    · intro e _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩) h
  rw [hLHS, hRHS]
  apply Finset.sum_congr rfl
  intro e he
  rcases Finset.mem_image.mp he with ⟨ω₀, _, rfl⟩
  rw [fiber_return_eq_ip_Uf hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₀]
  unfold cfgProb
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  rw [ite_mul, zero_mul]
  exact ite_eq_ite_of_iff Iff.rfl (fun h => by
    obtain ⟨hf, hK⟩ := killedData_f_eq_of_exposure hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ h
    have hU : Uext hL hd hN β q s₀ T₀ ω = Uext hL hd hN β q s₀ T₀ ω₀ := by
      unfold Uext; rw [hK]
    rw [hU, hf]) (fun _ => rfl)

/-- Exact Section 2 Energy Identity `(6)` in expectation over `SwCfg`. -/
theorem energy_identity_eq6 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty) :
    (T₀.card : ℝ) * returnRate hL hd hN β q s₀ T₀ =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀) (etaT T₀)) +
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
          ((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) +
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT ((Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ etaT T₀)
          ((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) -
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletT hL hd hN β q s₀ T₀ ω
          ((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀)) := by
  rw [card_mul_returnRate_eq_cfgExp_ip_Uf hL hd hN hβ hq0 hq1 s₀ T₀ hT₀]
  unfold cfgExp
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  have he := (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).h_energy
  have hadd : ipT ((Uext hL hd hN β q s₀ T₀ ω + (Uext hL hd hN β q s₀ T₀ ω)ᵀ) *ᵥ etaT T₀)
      ((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀) =
      ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
        ((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀) +
      ipT ((Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ etaT T₀)
        ((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀) := by
    unfold ipT
    simp only [Matrix.add_mulVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [he, hadd]
  ring

end
end TothOCW
