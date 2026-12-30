import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyPath

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGeom

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyPath

/-!
# Section 15.8 Real-Walk Exit Geometry, Filled-Cluster Escape, and Multiplicity Bound

Pure Mathlib (finite combinatorics only):
1. `fwdCircIdx` and `circSlice_uDirty_fwdCircIdx`: forward chronological slice alignment
   matching `dir = false` in `CoarseDirtyTail.isDirtyType2`.
2. `realWalk_jumpList` and `realWalk_seg_type2_of_ge_b`: any forward real-walk segment of
   length `≥ b` within one period `[u*K, M) ++ [0, u*K)` (or `[0, u*K)`) starts at a
   Type-2 dirty block.
3. `inFilled`, `mem_inFilled_of_dist_le_four`, `realWalk_seg_clean_end_short`, and
   `realWalk_seg_filled_connected`: deterministic walk escape and `U_thick` connectivity.
4. `realWalk_exit_geometry`: master §15.8 deterministic lemma giving pigeonhole short-cycle
   detection, fine-ball containment `ballX d l i (2 * b * (R_i + 4))`, clean exit block
   properties, and multiplicity distance bound `torusDist d m z_end (blockOf d l b i) ≤ R_{z_end}`.
-/

section ForwardSliceAlignment

/-- Forward circular index `s(t)` for chronological slice `t : Fin N` relative to `u : Fin N`,
increasing from `0` to `N - 1 - u` on `t ∈ [u, N - 1]` and from `N - u` to `N - 1` on `t ∈ [0, u - 1]`. -/
def fwdCircIdx {N : ℕ} (u t : Fin N) : Fin N :=
  if hut : u.val ≤ t.val then ⟨t.val - u.val, by omega⟩
  else ⟨N - u.val + t.val, by omega⟩

lemma circSlice_uDirty_fwdCircIdx {N : ℕ} (hN : 1 ≤ N) (u t : Fin N) :
    circSlice N false (uDirty hN u) (fwdCircIdx u t) = t.rev := by
  apply Fin.ext
  unfold circSlice uDirty fwdCircIdx
  simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_rev]
  have hu := u.isLt
  have ht := t.isLt
  by_cases hut : u.val ≤ t.val
  · rw [dif_pos hut]; dsimp only
    by_cases hu0 : u.val = 0
    · rw [hu0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]; omega
    · have hmod : (N - u.val) % N = N - u.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hsub : N - u.val + N - 1 - (t.val - u.val) = (N - 1 - t.val) + N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [dif_neg hut]; dsimp only
    have hu_pos : 0 < u.val := by omega
    have hmod : (N - u.val) % N = N - u.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hsub : N - u.val + N - 1 - (N - u.val + t.val) = N - 1 - t.val := by omega
    rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega

lemma fwdCircIdx_mono_ge {N : ℕ} {u t₁ t₂ : Fin N}
    (h1 : u.val ≤ t₁.val) (h2 : u.val ≤ t₂.val) (h12 : t₁.val ≤ t₂.val) :
    fwdCircIdx u t₁ ≤ fwdCircIdx u t₂ := by
  show (fwdCircIdx u t₁).val ≤ (fwdCircIdx u t₂).val
  unfold fwdCircIdx; rw [dif_pos h1, dif_pos h2]; dsimp only; omega

lemma fwdCircIdx_mono_lt {N : ℕ} {u t₁ t₂ : Fin N}
    (h1 : t₁.val < u.val) (h2 : t₂.val < u.val) (h12 : t₁.val ≤ t₂.val) :
    fwdCircIdx u t₁ ≤ fwdCircIdx u t₂ := by
  show (fwdCircIdx u t₁).val ≤ (fwdCircIdx u t₂).val
  unfold fwdCircIdx
  rw [dif_neg (by omega : ¬ u.val ≤ t₁.val), dif_neg (by omega : ¬ u.val ≤ t₂.val)]
  dsimp only; omega

lemma fwdCircIdx_lt_cross {N : ℕ} {u t₁ t₂ : Fin N}
    (h1 : u.val ≤ t₁.val) (h2 : t₂.val < u.val) :
    fwdCircIdx u t₁ < fwdCircIdx u t₂ := by
  show (fwdCircIdx u t₁).val < (fwdCircIdx u t₂).val
  unfold fwdCircIdx
  rw [dif_pos h1, dif_neg (by omega : ¬ u.val ≤ t₂.val)]
  have := t₁.isLt; dsimp only; omega

lemma fwdCircIdx_injective {N : ℕ} (u : Fin N) : Function.Injective (fwdCircIdx u) := by
  intro t₁ t₂ heq
  have hv := congrArg Fin.val heq
  unfold fwdCircIdx at hv
  by_cases h1 : u.val ≤ t₁.val <;> by_cases h2 : u.val ≤ t₂.val
  · rw [dif_pos h1, dif_pos h2] at hv; dsimp only at hv; exact Fin.ext (by omega)
  · rw [dif_pos h1, dif_neg h2] at hv; dsimp only at hv; have := t₁.isLt; omega
  · rw [dif_neg h1, dif_pos h2] at hv; dsimp only at hv; have := t₂.isLt; omega
  · rw [dif_neg h1, dif_neg h2] at hv; dsimp only at hv; exact Fin.ext (by omega)

end ForwardSliceAlignment

section RealWalkSegments

/-- Extract `ω pr.1 pr.2 = true` and `edgeApplies` when a single step of `realWalkPos` moves. -/
lemma realWalkStep_edgeApplies {d l N : ℕ} (ω : SwitchCfg d l N) (y : X d l)
    (m : Fin (M_steps d l N))
    (hne : realWalkPos d l N ω y (m.val + 1) ≠ realWalkPos d l N ω y m.val) :
    let pr := (revProdEquiv N (K_edge d l)).symm m
    ω pr.1 pr.2 = true ∧
    edgeApplies d l pr.2 (realWalkPos d l N ω y m.val) (realWalkPos d l N ω y (m.val + 1)) := by
  dsimp only
  set pr := (revProdEquiv N (K_edge d l)).symm m
  have hstep := realWalkPos_step d l N ω y m.val m.isLt
  have hflat : flatCfg d l N ω m = true := by
    cases hf : flatCfg d l N ω m with
    | false => exfalso; rw [hf] at hstep; simp at hstep; exact hne hstep
    | true => rfl
  rw [hflat] at hstep; simp only [↓reduceIte] at hstep
  have hω : ω pr.1 pr.2 = true := hflat
  have hedge : stepEdges d l N m = edgePair d l (edgeEnum d l pr.2) := rfl
  have hpair_eq : (edgePair d l (edgeEnum d l pr.2)).1 = (edgeEnum d l pr.2).1 ∧
      (edgePair d l (edgeEnum d l pr.2)).2 =
        (edgeEnum d l pr.2).1 + eVecT d (l + 3) (edgeEnum d l pr.2).2 := by
    refine ⟨rfl, ?_⟩; funext i; simp [edgePair, eVecT]
  refine ⟨hω, ?_⟩
  rw [hstep] at hne ⊢
  set cur := realWalkPos d l N ω y m.val
  by_cases h1 : cur = (stepEdges d l N m).1
  · rw [h1, Equiv.swap_apply_left, hedge, hpair_eq.1, hpair_eq.2]
    exact Or.inl ⟨rfl, rfl⟩
  · by_cases h2 : cur = (stepEdges d l N m).2
    · rw [h2, Equiv.swap_apply_right, hedge, hpair_eq.1, hpair_eq.2]
      exact Or.inr ⟨rfl, rfl⟩
    · exfalso; exact hne (Equiv.swap_apply_of_ne_of_ne h1 h2)

/-- Forward jump list along `realWalkPos d l N ω y` from chronological step `a` to step `c`,
recording every intermediate position visited in `[a, c]`. -/
lemma realWalk_forward_jumpList {d l N : ℕ} (ω : SwitchCfg d l N) (y : X d l)
    (a c : ℕ) (hac : a ≤ c) (hc : c ≤ M_steps d l N) :
    ∃ J : List (Fin (M_steps d l N) × X d l × X d l),
      (∀ e ∈ J, a ≤ e.1.val ∧ e.1.val < c ∧
        let pr := (revProdEquiv N (K_edge d l)).symm e.1
        ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2) ∧
      (∀ k (hk : k + 1 < J.length), J[k].1.val < J[k + 1].1.val) ∧
      (∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) ∧
      (J = [] → ∀ m, a ≤ m → m ≤ c → realWalkPos d l N ω y m = realWalkPos d l N ω y a) ∧
      (∀ hne : J ≠ [],
        (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = realWalkPos d l N ω y a ∧
        (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 =
          realWalkPos d l N ω y c) ∧
      (∀ m, a ≤ m → m ≤ c →
        realWalkPos d l N ω y m = realWalkPos d l N ω y a ∨
        ∃ e ∈ J, realWalkPos d l N ω y m = e.2.2) := by
  have hind : ∀ r : ℕ, a + r ≤ M_steps d l N →
      ∃ J : List (Fin (M_steps d l N) × X d l × X d l),
        (∀ e ∈ J, a ≤ e.1.val ∧ e.1.val < a + r ∧
          let pr := (revProdEquiv N (K_edge d l)).symm e.1
          ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2) ∧
        (∀ k (hk : k + 1 < J.length), J[k].1.val < J[k + 1].1.val) ∧
        (∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) ∧
        (J = [] → ∀ m, a ≤ m → m ≤ a + r → realWalkPos d l N ω y m = realWalkPos d l N ω y a) ∧
        (∀ hne : J ≠ [],
          (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = realWalkPos d l N ω y a ∧
          (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 =
            realWalkPos d l N ω y (a + r)) ∧
        (∀ m, a ≤ m → m ≤ a + r →
          realWalkPos d l N ω y m = realWalkPos d l N ω y a ∨
          ∃ e ∈ J, realWalkPos d l N ω y m = e.2.2) := by
    intro r; induction r with
    | zero =>
      intro _
      refine ⟨[], by simp, by simp, by simp, ?_, by simp, ?_⟩
      · intro _ m h1 h2; rw [show m = a by omega]
      · intro m h1 h2; left; rw [show m = a by omega]
    | succ r' ih =>
      intro har
      obtain ⟨J, hmem, hinc, hchain, hnil, hend, hvis⟩ := ih (by omega)
      let mStep : Fin (M_steps d l N) := ⟨a + r', by omega⟩
      by_cases hmv : realWalkPos d l N ω y (a + r' + 1) = realWalkPos d l N ω y (a + r')
      · refine ⟨J, fun e he => ?_, hinc, hchain, ?_, ?_, ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hmem e he; exact ⟨h1, by omega, h3, h4⟩
        · intro hJ m hm1 hm2
          by_cases hlast : m = a + r' + 1
          · rw [hlast, hmv]; exact hnil hJ (a + r') (by omega) le_rfl
          · exact hnil hJ m hm1 (by omega)
        · intro hne; rw [show a + (r' + 1) = a + r' + 1 by omega, hmv]; exact hend hne
        · intro m hm1 hm2
          by_cases hlast : m = a + r' + 1
          · rw [hlast, hmv]; exact hvis (a + r') (by omega) le_rfl
          · exact hvis m hm1 (by omega)
      · have hap := realWalkStep_edgeApplies ω y mStep hmv
        let entry : Fin (M_steps d l N) × X d l × X d l :=
          (mStep, realWalkPos d l N ω y (a + r'), realWalkPos d l N ω y (a + r' + 1))
        refine ⟨J ++ [entry], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with heJ | he1
          · obtain ⟨h1, h2, h3, h4⟩ := hmem e heJ; exact ⟨h1, by omega, h3, h4⟩
          · rw [List.mem_singleton.mp he1]
            exact ⟨by dsimp only [entry, mStep]; omega, by dsimp only [entry, mStep]; omega, hap.1, hap.2⟩
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k + 1 < J.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hinc k hlt
          · have hkeq : k = J.length - 1 := by omega
            have hJne : J ≠ [] := by intro h0; subst h0; simp at hk
            have hkJ : k < J.length := by omega
            rw [List.getElem_append_left hkJ, List.getElem_append_right (by omega)]
            simp only [show k + 1 - J.length = 0 by omega, List.getElem_singleton]
            exact (hmem _ (List.getElem_mem hkJ)).2.1
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k + 1 < J.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hchain k hlt
          · have hkeq : k = J.length - 1 := by omega
            have hJne : J ≠ [] := by intro h0; subst h0; simp at hk
            have hkJ : k < J.length := by omega
            rw [List.getElem_append_left hkJ, List.getElem_append_right (by omega)]
            simp only [show k + 1 - J.length = 0 by omega, List.getElem_singleton]
            have hlast := (hend hJne).2
            simpa [hkeq, entry] using hlast
        · intro hnil'; exfalso; exact List.append_ne_nil_of_right_ne_nil J (List.cons_ne_nil _ _) hnil'
        · intro _
          constructor
          · cases J with
            | nil => simp [entry, hnil rfl (a + r') (by omega) le_rfl]
            | cons hd tl =>
              rw [List.getElem_append_left (by simp)]
              exact (hend (List.cons_ne_nil _ _)).1
          · rw [List.getElem_append_right (by simp)]
            simp [entry, show a + (r' + 1) = a + r' + 1 by omega]
        · intro m hm1 hm2
          by_cases hlast : m = a + r' + 1
          · right; refine ⟨entry, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
            rw [hlast]
          · rcases hvis m hm1 (by omega) with h0 | ⟨e, heJ, heq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨e, List.mem_append_left _ heJ, heq⟩
  have hsub := hind (c - a) (by omega)
  rwa [Nat.add_sub_cancel' hac] at hsub

lemma torusDist_edgeApplies_le_one {d l : ℕ} {idx : Fin (d * V d l)} {x y : X d l}
    (h : edgeApplies d l idx x y) : torusDist d (l + 3) x y ≤ 1 := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have h1 := torusDist_edgePair_le_one d l (edgeEnum d l idx)
  have hp1 : (edgePair d l (edgeEnum d l idx)).1 = (edgeEnum d l idx).1 := rfl
  have hp2 : (edgePair d l (edgeEnum d l idx)).2 =
      (edgeEnum d l idx).1 + eVecT d (l + 3) (edgeEnum d l idx).2 := by
    funext i; simp [edgePair, eVecT]
  rw [hp1, hp2] at h1
  unfold edgeApplies at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · rw [torusDist_comm]; exact h1

lemma blockOf_edgeApplies_le_one {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3)
    {idx : Fin (d * V d l)} {x y : X d l} (h : edgeApplies d l idx x y) :
    torusDist d ((l + 3) / b) (blockOf d l b x) (blockOf d l b y) ≤ 1 := by
  unfold edgeApplies at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact blockOf_adj_le_one hb hL _ _
  · rw [torusDist_comm]; exact blockOf_adj_le_one hb hL _ _

/-- Distance along any edge-chain `J` between index `p` and index `q` is at most `q - p`. -/
lemma jumpList_torusDist_le {d l N : ℕ}
    (J : List (Fin (M_steps d l N) × X d l × X d l))
    (hedge : ∀ e ∈ J, edgeApplies d l ((revProdEquiv N (K_edge d l)).symm e.1).2 e.2.1 e.2.2)
    (hchain : ∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) :
    (∀ (k : ℕ) (hk : k < J.length),
      torusDist d (l + 3) (J[0]'(by omega)).2.1 (J[k]'hk).2.2 ≤ k + 1) ∧
    (∀ (k : ℕ) (hk : k < J.length),
      torusDist d (l + 3) (J[k]'hk).2.1 (J[J.length - 1]'(by omega)).2.2 ≤ J.length - k) := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  have h1 : ∀ (k : ℕ) (hk : k < J.length),
      torusDist d (l + 3) (J[0]'(by omega)).2.1 (J[k]'hk).2.2 ≤ k + 1 := by
    intro k; induction k with
    | zero =>
      intro hk
      exact torusDist_edgeApplies_le_one (hedge _ (List.getElem_mem hk))
    | succ k' ih =>
      intro hk
      have hk' : k' < J.length := by omega
      have htri := torusDist_triangle d (l + 3) (J[0]'(by omega)).2.1 (J[k']'hk').2.2 (J[k' + 1]'hk).2.2
      have hstep : torusDist d (l + 3) (J[k']'hk').2.2 (J[k' + 1]'hk).2.2 ≤ 1 := by
        rw [hchain k' hk]
        exact torusDist_edgeApplies_le_one (hedge _ (List.getElem_mem hk))
      have hih := ih hk'
      omega
  have h2 : ∀ (r : ℕ) (k : ℕ) (hk : k < J.length), J.length - 1 - k = r →
      torusDist d (l + 3) (J[k]'hk).2.1 (J[J.length - 1]'(by omega)).2.2 ≤ r + 1 := by
    intro r; induction r with
    | zero =>
      intro k hk hkeq
      have heq : k = J.length - 1 := by omega
      subst heq
      exact torusDist_edgeApplies_le_one (hedge _ (List.getElem_mem hk))
    | succ r' ih =>
      intro k hk hkeq
      have hk1 : k + 1 < J.length := by omega
      have htri := torusDist_triangle d (l + 3) (J[k]'hk).2.1 (J[k]'hk).2.2 (J[J.length - 1]'(by omega)).2.2
      have hstep : torusDist d (l + 3) (J[k]'hk).2.1 (J[k]'hk).2.2 ≤ 1 :=
        torusDist_edgeApplies_le_one (hedge _ (List.getElem_mem hk))
      rw [hchain k hk1] at htri hstep
      have hih := ih (k + 1) hk1 (by omega)
      omega
  exact ⟨h1, fun k hk => by
    have := h2 (J.length - 1 - k) k hk rfl
    omega⟩

/-- If a jump list `J` has monotone `fwdCircIdx u (m / K)` and injective `(fwdCircIdx, edgeIdx)`,
then for every `j` with `j + b ≤ J.length`, `blockOf (J[j].2.1)` is Type-2 dirty at `uDirty hN u`! -/
lemma isDirtyType2_of_fwdJumpList {d l N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b)
    (ω : SwitchCfg d l N) (u : Fin N)
    (J : List (Fin (M_steps d l N) × X d l × X d l))
    (hvalid : ∀ e ∈ J,
      let pr := (revProdEquiv N (K_edge d l)).symm e.1
      ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2)
    (hchain : ∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1)
    (hmono : ∀ k (hk : k + 1 < J.length),
      fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k].1).1.rev ≤
      fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k + 1].1).1.rev)
    (hinj : ∀ (k₁ k₂ : Fin J.length), J[k₁.val].1 = J[k₂.val].1 → k₁ = k₂)
    (j : ℕ) (hjb : j + b ≤ J.length) :
    isDirtyType2 d l N b ω (uDirty hN u) (blockOf d l b (J[j]'(by omega)).2.1) := by
  let v : Fin (b + 1) → X d l := fun k =>
    if hk : k.val < b then (J[j + k.val]'(by omega)).2.1
    else (J[j + b - 1]'(by omega)).2.2
  let s : Fin b → Fin N := fun k =>
    fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm (J[j + k.val]'(by omega)).1).1.rev
  let e : Fin b → Fin (d * V d l) := fun k =>
    ((revProdEquiv N (K_edge d l)).symm (J[j + k.val]'(by omega)).1).2
  refine ⟨false, (J[j]'(by omega)).2.1, mem_filter.mpr ⟨mem_univ _, rfl⟩, v, s, e, ?_, ?_, ?_, ?_⟩
  · dsimp only [v]; rw [dif_pos (show (0 : Fin (b + 1)).val < b by simp; omega)]; simp
  · intro a c hac
    have hac' : a.val ≤ c.val := hac
    have hstep : ∀ n : ℕ, (hn : a.val + n < b) →
        s a ≤ s ⟨a.val + n, hn⟩ := by
      intro n; induction n with
      | zero => intro _; exact le_rfl
      | succ n' ih =>
        intro hn
        exact (ih (by omega)).trans (by
          dsimp only [s]
          have := hmono (j + (a.val + n')) (by omega)
          simpa [Nat.add_assoc] using this)
    have hsub := hstep (c.val - a.val) (by omega)
    have heq : (⟨a.val + (c.val - a.val), by omega⟩ : Fin b) = c := Fin.ext (by dsimp only; omega)
    rwa [heq] at hsub
  · intro k₁ k₂ hpair
    rcases Prod.mk.inj hpair with ⟨hs_eq, he_eq⟩
    have ht_rev : ((revProdEquiv N (K_edge d l)).symm (J[j + k₁.val]'(by omega)).1).1.rev =
        ((revProdEquiv N (K_edge d l)).symm (J[j + k₂.val]'(by omega)).1).1.rev :=
      fwdCircIdx_injective u hs_eq
    have ht_eq : ((revProdEquiv N (K_edge d l)).symm (J[j + k₁.val]'(by omega)).1).1 =
        ((revProdEquiv N (K_edge d l)).symm (J[j + k₂.val]'(by omega)).1).1 := by
      simpa using congrArg Fin.rev ht_rev
    have hpr_eq : (revProdEquiv N (K_edge d l)).symm (J[j + k₁.val]'(by omega)).1 =
        (revProdEquiv N (K_edge d l)).symm (J[j + k₂.val]'(by omega)).1 :=
      Prod.ext ht_eq he_eq
    have hm_eq : (J[j + k₁.val]'(by omega)).1 = (J[j + k₂.val]'(by omega)).1 :=
      (revProdEquiv N (K_edge d l)).symm.injective hpr_eq
    have hfin := hinj ⟨j + k₁.val, by omega⟩ ⟨j + k₂.val, by omega⟩ hm_eq
    exact Fin.ext (by have := congrArg Fin.val hfin; dsimp only at this; omega)
  · intro k
    have hval := hvalid _ (List.getElem_mem (show j + k.val < J.length by omega))
    have hcirc := circSlice_uDirty_fwdCircIdx hN u
      ((revProdEquiv N (K_edge d l)).symm (J[j + k.val]'(by omega)).1).1.rev
    simp only [Fin.rev_rev] at hcirc
    refine ⟨by dsimp only [s, e]; rw [hcirc]; exact hval.1, ?_⟩
    dsimp only [v, e, Fin.val_castSucc, Fin.val_succ]
    rw [dif_pos k.isLt]
    by_cases hlast : k.val + 1 < b
    · rw [dif_pos hlast]
      have hch := hchain (j + k.val) (by omega)
      have hget : (J[j + (k.val + 1)]'(by omega)).2.1 = (J[j + k.val + 1]'(by omega)).2.1 := by
        congr 2
      rw [hget, ← hch]; exact hval.2
    · rw [dif_neg hlast]
      have heq : j + b - 1 = j + k.val := by omega
      simp only [heq]; exact hval.2

end RealWalkSegments

section FilledEscapeAndExitGeometry

/-- Predicate for a coarse block lying inside some maximal filled cluster of `D`. -/
def inFilled {d m : ℕ} (D : Finset (TPt d m)) (z : TPt d m) : Prop :=
  ∃ H ∈ coarseMaxFilled d m D, z ∈ H

open Classical in
/-- Every coarse block within `torusDist ≤ 4` of any `x ∈ D` lies in `inFilled D`! -/
lemma mem_inFilled_of_dist_le_four {d m : ℕ} (hd : 2 ≤ d) (hm : 200 ≤ m)
    {D : Finset (TPt d m)}
    (hsmall : ∀ z, diamTorus d m (torusStepComp d m 24 D z) < m / 100)
    {x w : TPt d m} (hx : x ∈ D) (hdist : torusDist d m x w ≤ 4) :
    inFilled D w := by
  haveI : NeZero m := ⟨by omega⟩
  let C := torusStepComp d m 8 D x
  have hCne : C.Nonempty := ⟨x, mem_torusStepComp_self hx⟩
  have hdiamC : diamTorus d m C < m / 100 := lt_of_le_of_lt (by
    unfold diamTorus; rw [Finset.sup_le_iff]; intro a ha; rw [Finset.sup_le_iff]; intro b hb
    exact torusDist_le_diamTorus (torusStepComp_mono (by omega : 8 ≤ 24) D x ha)
      (torusStepComp_mono (by omega : 8 ≤ 24) D x hb)) (hsmall x)
  have hxC : ∀ y ∈ C, torusDist d m x y ≤ m / 8 := fun y hy => by
    have h1 := torusDist_le_diamTorus (S := C) (mem_torusStepComp_self hx) hy
    omega
  obtain ⟨heq, _⟩ := filledOfComp_eq_lift_at hd hm hCne hdiamC x hxC
  have hw_f : w ∈ filledOfComp d m C := by
    rw [heq]
    refine mem_image.mpr ⟨liftFrom d m x w, HoleDetour.subset_fillHoles _ ?_, projFrom_liftFrom d m x w⟩
    refine (HoleDetour.mem_fourNhbd_iff _ _).mpr ⟨liftFrom d m x x, mem_image_of_mem _ (mem_torusStepComp_self hx), ?_⟩
    rw [liftFrom_self]
    change TreeSparsity.linfDist 0 (liftFrom d m x w) ≤ 4
    rw [linfDist_zero_liftFrom]; exact hdist
  have hH : filledOfComp d m C ∈ coarseAllFilled d m D := mem_coarseAllFilled_iff.mpr ⟨x, hx, rfl⟩
  let S := (coarseAllFilled d m D).filter (fun K => filledOfComp d m C ⊆ K)
  obtain ⟨M, hM, hMmax⟩ := exists_max_image S card ⟨_, mem_filter.mpr ⟨hH, Subset.refl _⟩⟩
  refine ⟨M, mem_coarseMaxFilled_iff.mpr ⟨(mem_filter.mp hM).1, fun K hKa hMK => ?_⟩,
    (mem_filter.mp hM).2 hw_f⟩
  exact (eq_of_subset_of_card_le hMK (hMmax K (mem_filter.mpr ⟨hKa, (mem_filter.mp hM).2.trans hMK⟩))).symm

lemma inFilled_subset_U_thick {d m : ℕ} [NeZero m] {D : Finset (TPt d m)} {z : TPt d m}
    (hz : inFilled D z) : z ∈ U_thick d m D := by
  rcases hz with ⟨H, hH, hzH⟩
  exact mem_U_thick_iff.mpr ⟨H, hH, z, hzH, by rw [torusDist_self]; omega⟩

lemma not_mem_D_of_not_inFilled {d m : ℕ} (hm : 200 ≤ m) {D : Finset (TPt d m)} {z : TPt d m}
    (hz : ¬ inFilled D z) : z ∉ D := fun hzD =>
  hz (mem_coarseMaxFilled_of_mem_D hm hzD)

lemma torusDist_blockOf_le_two_of_lt_b {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3)
    {x₁ x₂ : X d l} (h : torusDist d (l + 3) x₁ x₂ < b) :
    torusDist d ((l + 3) / b) (blockOf d l b x₁) (blockOf d l b x₂) ≤ 2 := by
  have hcf := coarse_dist_le_fine_dist hb hL x₁ x₂
  have hlt : b * torusDist d ((l + 3) / b) (blockOf d l b x₁) (blockOf d l b x₂) < b * 3 := by omega
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

lemma torusDist_blockOf_le_three_of_le_b {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3)
    {x₁ x₂ : X d l} (h : torusDist d (l + 3) x₁ x₂ ≤ b) :
    torusDist d ((l + 3) / b) (blockOf d l b x₁) (blockOf d l b x₂) ≤ 3 := by
  have hcf := coarse_dist_le_fine_dist hb hL x₁ x₂
  have hle : b * torusDist d ((l + 3) / b) (blockOf d l b x₁) (blockOf d l b x₂) ≤ b * 3 := by omega
  exact Nat.le_of_mul_le_mul_left hle hb

/-- Build a single-period forward jump list with monotone `fwdCircIdx` and injective steps,
either on `[0, u*K)` (starting at `y_start = i`) or on `[u*K, M) ++ [0, u*K)` (starting at `y_u(k)`). -/
lemma realWalk_init_seg_jumpList {d l N : ℕ} (hN : 1 ≤ N) (ω : SwitchCfg d l N)
    (u : Fin N) (i : X d l) :
    ∃ J : List (Fin (M_steps d l N) × X d l × X d l),
      (∀ e ∈ J,
        let pr := (revProdEquiv N (K_edge d l)).symm e.1
        ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2) ∧
      (∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) ∧
      (∀ k (hk : k + 1 < J.length),
        fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k].1).1.rev ≤
        fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k + 1].1).1.rev) ∧
      (∀ (k₁ k₂ : Fin J.length), J[k₁.val].1 = J[k₂.val].1 → k₁ = k₂) ∧
      (J = [] → ∀ m ≤ u.val * K_edge d l, realWalkPos d l N ω i m = i) ∧
      (∀ hne : J ≠ [],
        (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = i ∧
        (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 =
          realWalkPos d l N ω i (u.val * K_edge d l)) ∧
      (∀ m ≤ u.val * K_edge d l,
        realWalkPos d l N ω i m = i ∨ ∃ e ∈ J, realWalkPos d l N ω i m = e.2.2) := by
  have huM : u.val * K_edge d l ≤ M_steps d l N :=
    Nat.mul_le_mul_right (K_edge d l) u.isLt.le
  obtain ⟨J, hmem, hinc, hchain, hnil, hend, hvis⟩ :=
    realWalk_forward_jumpList ω i 0 (u.val * K_edge d l) (Nat.zero_le _) huM
  refine ⟨J, fun e he => (hmem e he).2.2, hchain, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hm1 := step_slice_eq_div (J[k]'(by omega)).1
    have hm2 := step_slice_eq_div (J[k + 1]'hk).1
    have hlt := hinc k hk
    have h1_lt : ((revProdEquiv N (K_edge d l)).symm (J[k]'(by omega)).1).1.rev.val < u.val := by
      have he1 := (hmem _ (List.getElem_mem (show k < J.length by omega))).2.1
      rw [hm1.2]
      by_cases hK0 : K_edge d l = 0
      · exfalso; rw [hK0, mul_zero] at he1; omega
      · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hK0)).mpr he1
    have h2_lt : ((revProdEquiv N (K_edge d l)).symm (J[k + 1]'hk).1).1.rev.val < u.val := by
      have he2 := (hmem _ (List.getElem_mem hk)).2.1
      rw [hm2.2]
      by_cases hK0 : K_edge d l = 0
      · exfalso; rw [hK0, mul_zero] at he2; omega
      · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hK0)).mpr he2
    have hle : ((revProdEquiv N (K_edge d l)).symm (J[k]'(by omega)).1).1.rev.val ≤
        ((revProdEquiv N (K_edge d l)).symm (J[k + 1]'hk).1).1.rev.val := by
      rw [hm1.2, hm2.2]; exact Nat.div_le_div_right hlt.le
    exact fwdCircIdx_mono_lt h1_lt h2_lt hle
  · intro k₁ k₂ heq
    have hstrict : ∀ (a b : ℕ) (ha : a < J.length) (hb : b < J.length), a < b → (J[a]'ha).1.val < (J[b]'hb).1.val := by
      intro a b ha hb hab
      have hind : ∀ r : ℕ, (hr : a + r + 1 < J.length) → (J[a]'ha).1.val < (J[a + r + 1]'hr).1.val := by
        intro r; induction r with
        | zero => intro h0; exact hinc a h0
        | succ r' ih => intro hr; exact (ih (by omega)).trans (hinc (a + r' + 1) hr)
      have := hind (b - a - 1) (by omega)
      simpa [show a + (b - a - 1) + 1 = b by omega] using this
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hstrict k₁.val k₂.val k₁.isLt k₂.isLt hlt; rw [heq] at this; exact lt_irrefl _ this
    · have := hstrict k₂.val k₁.val k₂.isLt k₁.isLt hgt; rw [heq] at this; exact lt_irrefl _ this
  · intro hJ m hm; exact hnil hJ m (Nat.zero_le _) hm
  · intro hne; exact hend hne
  · intro m hm; exact hvis m (Nat.zero_le _) hm

/-- Full-period wrapped jump list from `y_u(y) = realWalkPos ω y (u * K)` through `σ y`
to `y_u(σ y) = realWalkPos ω (σ y) (u * K)`. -/
lemma realWalk_wrap_seg_jumpList {d l N : ℕ} (hN : 1 ≤ N) (ω : SwitchCfg d l N)
    (u : Fin N) (y : X d l) :
    let y0 := realWalkPos d l N ω y (u.val * K_edge d l)
    let y1 := realWalkPos d l N ω (permOf d l N ω y) (u.val * K_edge d l)
    ∃ J : List (Fin (M_steps d l N) × X d l × X d l),
      (∀ e ∈ J,
        let pr := (revProdEquiv N (K_edge d l)).symm e.1
        ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2) ∧
      (∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) ∧
      (∀ k (hk : k + 1 < J.length),
        fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k].1).1.rev ≤
        fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k + 1].1).1.rev) ∧
      (∀ (k₁ k₂ : Fin J.length), J[k₁.val].1 = J[k₂.val].1 → k₁ = k₂) ∧
      (J = [] → y1 = y0 ∧
        (∀ m, u.val * K_edge d l ≤ m → m ≤ M_steps d l N → realWalkPos d l N ω y m = y0) ∧
        (∀ m, m ≤ u.val * K_edge d l → realWalkPos d l N ω (permOf d l N ω y) m = y0)) ∧
      (∀ hne : J ≠ [],
        (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = y0 ∧
        (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 = y1) ∧
      (∀ m, u.val * K_edge d l ≤ m → m ≤ M_steps d l N →
        realWalkPos d l N ω y m = y0 ∨ ∃ e ∈ J, realWalkPos d l N ω y m = e.2.2) ∧
      (∀ m, m ≤ u.val * K_edge d l →
        realWalkPos d l N ω (permOf d l N ω y) m = y0 ∨
        ∃ e ∈ J, realWalkPos d l N ω (permOf d l N ω y) m = e.2.2) := by
  dsimp only
  set y0 := realWalkPos d l N ω y (u.val * K_edge d l)
  set y1 := realWalkPos d l N ω (permOf d l N ω y) (u.val * K_edge d l)
  have huM : u.val * K_edge d l ≤ M_steps d l N :=
    Nat.mul_le_mul_right (K_edge d l) u.isLt.le
  obtain ⟨J1, hmem1, hinc1, hch1, hnil1, hend1, hvis1⟩ :=
    realWalk_forward_jumpList ω y (u.val * K_edge d l) (M_steps d l N) huM le_rfl
  obtain ⟨J2, hmem2, hinc2, hch2, hnil2, hend2, hvis2⟩ :=
    realWalk_forward_jumpList ω (permOf d l N ω y) 0 (u.val * K_edge d l) (Nat.zero_le _) huM
  have hmid : realWalkPos d l N ω (permOf d l N ω y) 0 = realWalkPos d l N ω y (M_steps d l N) := by
    rw [realWalkPos_zero, realWalkPos_full]
  have hstrict_of : ∀ (L : List (Fin (M_steps d l N) × X d l × X d l)),
      (∀ k (hk : k + 1 < L.length), L[k].1.val < L[k + 1].1.val) →
      ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b → (L[a]'ha).1.val < (L[b]'hb).1.val := by
    intro L hinc a b ha hb hab
    have hind : ∀ r : ℕ, (hr : a + r + 1 < L.length) → (L[a]'ha).1.val < (L[a + r + 1]'hr).1.val := by
      intro r; induction r with
      | zero => intro h0; exact hinc a h0
      | succ r' ih => intro hr; exact (ih (by omega)).trans (hinc (a + r' + 1) hr)
    have := hind (b - a - 1) (by omega)
    simpa [show a + (b - a - 1) + 1 = b by omega] using this
  have hJ1_ge : ∀ e ∈ J1, u.val ≤ ((revProdEquiv N (K_edge d l)).symm e.1).1.rev.val := by
    intro e he
    have h1 := (hmem1 e he).1
    have hdiv := (step_slice_eq_div e.1).2
    rw [hdiv]
    by_cases hK0 : K_edge d l = 0
    · exfalso; have := e.1.isLt; simp [M_steps, hK0] at this
    · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hK0)).mpr h1
  have hJ2_lt : ∀ e ∈ J2, ((revProdEquiv N (K_edge d l)).symm e.1).1.rev.val < u.val := by
    intro e he
    have h2 := (hmem2 e he).2.1
    have hdiv := (step_slice_eq_div e.1).2
    rw [hdiv]
    by_cases hK0 : K_edge d l = 0
    · exfalso; rw [hK0, mul_zero] at h2; omega
    · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hK0)).mpr h2
  refine ⟨J1 ++ J2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact (hmem1 e h1).2.2
    · exact (hmem2 e h2).2.2
  · intro k hk
    rw [List.length_append] at hk
    by_cases h1 : k + 1 < J1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hch1 k h1
    · by_cases h2 : k < J1.length
      · have hkeq : k = J1.length - 1 := by omega
        have hJ1ne : J1 ≠ [] := by intro h0; subst h0; simp at h2
        have hJ2ne : J2 ≠ [] := by intro h0; subst h0; simp at hk; omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        simp only [show k + 1 - J1.length = 0 by omega]
        have he1 := (hend1 hJ1ne).2
        have he2 := (hend2 hJ2ne).1
        rw [hmid] at he2
        simpa [hkeq] using he1.trans he2.symm
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have := hch2 (k - J1.length) (by omega)
        simpa [show k + 1 - J1.length = k - J1.length + 1 by omega] using this
  · intro k hk
    rw [List.length_append] at hk
    by_cases h1 : k + 1 < J1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      have ha := hJ1_ge _ (List.getElem_mem (show k < J1.length by omega))
      have hb := hJ1_ge _ (List.getElem_mem h1)
      have hle : ((revProdEquiv N (K_edge d l)).symm J1[k].1).1.rev.val ≤
          ((revProdEquiv N (K_edge d l)).symm J1[k + 1].1).1.rev.val := by
        rw [(step_slice_eq_div J1[k].1).2, (step_slice_eq_div J1[k + 1].1).2]
        exact Nat.div_le_div_right (hinc1 k h1).le
      exact fwdCircIdx_mono_ge ha hb hle
    · by_cases h2 : k < J1.length
      · rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have ha := hJ1_ge _ (List.getElem_mem h2)
        have hb := hJ2_lt _ (List.getElem_mem (show k + 1 - J1.length < J2.length by omega))
        exact (fwdCircIdx_lt_cross ha hb).le
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have ha := hJ2_lt _ (List.getElem_mem (show k - J1.length < J2.length by omega))
        have hb := hJ2_lt _ (List.getElem_mem (show k + 1 - J1.length < J2.length by omega))
        have hlt := hinc2 (k - J1.length) (by omega)
        have hle : ((revProdEquiv N (K_edge d l)).symm J2[k - J1.length].1).1.rev.val ≤
            ((revProdEquiv N (K_edge d l)).symm J2[k + 1 - J1.length].1).1.rev.val := by
          rw [(step_slice_eq_div _).2, (step_slice_eq_div _).2]
          exact Nat.div_le_div_right (by simpa [show k + 1 - J1.length = k - J1.length + 1 by omega] using hlt.le)
        exact fwdCircIdx_mono_lt ha hb hle
  · intro k₁ k₂ heq
    have hlt1 : k₁.val < J1.length + J2.length := by simpa [List.length_append] using k₁.isLt
    have hlt2 : k₂.val < J1.length + J2.length := by simpa [List.length_append] using k₂.isLt
    by_cases h1 : k₁.val < J1.length <;> by_cases h2 : k₂.val < J1.length
    · rw [List.getElem_append_left h1, List.getElem_append_left h2] at heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hstrict_of J1 hinc1 k₁.val k₂.val h1 h2 hlt; rw [heq] at this; exact lt_irrefl _ this
      · have := hstrict_of J1 hinc1 k₂.val k₁.val h2 h1 hgt; rw [heq] at this; exact lt_irrefl _ this
    · rw [List.getElem_append_left h1, List.getElem_append_right (by omega)] at heq
      exfalso
      have ha := (hmem1 _ (List.getElem_mem h1)).1
      have hb := (hmem2 _ (List.getElem_mem (show k₂.val - J1.length < J2.length by omega))).2.1
      rw [heq] at ha; omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_left h2] at heq
      exfalso
      have ha := (hmem2 _ (List.getElem_mem (show k₁.val - J1.length < J2.length by omega))).2.1
      have hb := (hmem1 _ (List.getElem_mem h2)).1
      rw [heq] at ha; omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hstrict_of J2 hinc2 (k₁.val - J1.length) (k₂.val - J1.length) (by omega) (by omega) (by omega)
        rw [heq] at this; exact lt_irrefl _ this
      · have := hstrict_of J2 hinc2 (k₂.val - J1.length) (k₁.val - J1.length) (by omega) (by omega) (by omega)
        rw [heq] at this; exact lt_irrefl _ this
  · intro happ
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp happ
    have hperm : permOf d l N ω y = y0 := by
      rw [← realWalkPos_full]; exact hnil1 h1 (M_steps d l N) huM le_rfl
    refine ⟨?_, fun m hm1 hm2 => hnil1 h1 m hm1 hm2, fun m hm => ?_⟩
    · dsimp only [y1]; rw [hnil2 h2 (u.val * K_edge d l) (Nat.zero_le _) le_rfl, realWalkPos_zero, hperm]
    · rw [hnil2 h2 m (Nat.zero_le _) hm, realWalkPos_zero, hperm]
  · intro hne
    constructor
    · by_cases h1 : J1 = []
      · subst h1
        have hJ2ne : J2 ≠ [] := by simpa using hne
        have hperm : permOf d l N ω y = y0 := by
          rw [← realWalkPos_full]; exact hnil1 rfl (M_steps d l N) huM le_rfl
        simpa [hperm, realWalkPos_zero] using (hend2 hJ2ne).1
      · rw [List.getElem_append_left (List.length_pos_of_ne_nil h1)]
        exact (hend1 h1).1
    · by_cases h2 : J2 = []
      · subst h2
        have hJ1ne : J1 ≠ [] := by simpa using hne
        have hy1_eq : y1 = realWalkPos d l N ω y (M_steps d l N) := by
          dsimp only [y1]; rw [hnil2 rfl (u.val * K_edge d l) (Nat.zero_le _) le_rfl, hmid]
        simpa [hy1_eq] using (hend1 hJ1ne).2
      · rw [List.getElem_append_right (by rw [List.length_append]; have := List.length_pos_of_ne_nil h2; omega)]
        have hlen2 : 0 < J2.length := List.length_pos_of_ne_nil h2
        have hidx : (J1 ++ J2).length - 1 - J1.length = J2.length - 1 := by
          rw [List.length_append]; omega
        have heq_get : (J2[(J1 ++ J2).length - 1 - J1.length]'(by rw [hidx]; omega)).2.2 =
            (J2[J2.length - 1]'(by omega)).2.2 := by simp only [hidx]
        rw [heq_get]; exact (hend2 h2).2
  · intro m hm1 hm2
    rcases hvis1 m hm1 hm2 with h0 | ⟨e, he1, heq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨e, List.mem_append_left _ he1, heq⟩
  · intro m hm
    rcases hvis2 m (Nat.zero_le _) hm with h0 | ⟨e, he2, heq⟩
    · rw [hmid] at h0
      rcases hvis1 (M_steps d l N) huM le_rfl with hm0 | ⟨e, he1, heq⟩
      · exact Or.inl (h0.trans hm0)
      · exact Or.inr ⟨e, List.mem_append_left _ he1, h0.trans heq⟩
    · exact Or.inr ⟨e, List.mem_append_right _ he2, heq⟩

open Classical in
/-- Core single-segment geometric dichotomy for any forward jump list `J` of a real walk:
1. If the endpoint `x_end` has `¬ inFilled D_u (blockOf x_end)`, then `J.length < b` and every
   point visited on the segment has coarse distance `≤ 2` from both `blockOf x_start` and `blockOf x_end`.
2. If `inFilled D_u (blockOf x_start)`, then EVERY visited point has its block in `U_thick d m D_u`
   and lies in the SAME `torusStepComp d m 1 (U_thick d m D_u)` as `blockOf x_start`!
3. Even without assuming `inFilled D_u (blockOf x_start)`, if `inFilled D_u (blockOf x_end)`, then
   every visited point lies within coarse distance `2` of `torusStepComp d m 1 (U_thick d m D_u) (blockOf x_end)`! -/
lemma realWalk_seg_dichotomy {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hN : 1 ≤ N) (hL : 200 * b ≤ l + 3)
    (ω : SwitchCfg d l N) (u : Fin N) (B_u : Finset (X d l))
    (hsmall : ∀ z, diamTorus d ((l + 3) / b)
      (torusStepComp d ((l + 3) / b) 24 (dirtySet d l N b ω (uDirty hN u) B_u) z) < ((l + 3) / b) / 100)
    (x_start x_end : X d l)
    (J : List (Fin (M_steps d l N) × X d l × X d l))
    (hvalid : ∀ e ∈ J,
      let pr := (revProdEquiv N (K_edge d l)).symm e.1
      ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2)
    (hchain : ∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1)
    (hmono : ∀ k (hk : k + 1 < J.length),
      fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k].1).1.rev ≤
      fwdCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k + 1].1).1.rev)
    (hinj : ∀ (k₁ k₂ : Fin J.length), J[k₁.val].1 = J[k₂.val].1 → k₁ = k₂)
    (hnil : J = [] → x_end = x_start)
    (hend : ∀ hne : J ≠ [],
      (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = x_start ∧
      (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 = x_end) :
    let m := (l + 3) / b
    let D_u := dirtySet d l N b ω (uDirty hN u) B_u
    let U := U_thick d m D_u
    (¬ inFilled D_u (blockOf d l b x_end) →
      J.length < b ∧
      torusDist d m (blockOf d l b x_start) (blockOf d l b x_end) ≤ 2 ∧
      ∀ e ∈ J, torusDist d m (blockOf d l b x_start) (blockOf d l b e.2.2) ≤ 2 ∧
        torusDist d m (blockOf d l b e.2.2) (blockOf d l b x_end) ≤ 2) ∧
    (inFilled D_u (blockOf d l b x_start) →
      torusStepRel d m 1 U (blockOf d l b x_start) (blockOf d l b x_end) ∧
      ∀ e ∈ J, torusStepRel d m 1 U (blockOf d l b x_start) (blockOf d l b e.2.2)) ∧
    (inFilled D_u (blockOf d l b x_end) →
      (torusDist d m (blockOf d l b x_start) (blockOf d l b x_end) ≤ 2 ∨
        torusStepRel d m 1 U (blockOf d l b x_start) (blockOf d l b x_end)) ∧
      ∀ e ∈ J, torusDist d m (blockOf d l b e.2.2) (blockOf d l b x_end) ≤ 2 ∨
        torusStepRel d m 1 U (blockOf d l b e.2.2) (blockOf d l b x_end)) := by
  dsimp only
  let m := (l + 3) / b
  let D_u := dirtySet d l N b ω (uDirty hN u) B_u
  let U := U_thick d m D_u
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hLb : b ≤ l + 3 := by omega
  have hedge : ∀ e ∈ J, edgeApplies d l ((revProdEquiv N (K_edge d l)).symm e.1).2 e.2.1 e.2.2 :=
    fun e he => (hvalid e he).2
  obtain ⟨hd_start, hd_end⟩ := jumpList_torusDist_le J hedge hchain
  -- Helper: when `J.length ≥ b`, every vertex `J[k].2.1` (and `J[k].2.2`) is in `U_thick`!
  have hall_U_of_ge : b ≤ J.length →
      (blockOf d l b x_start ∈ U) ∧
      (∀ (k : ℕ) (hk : k < J.length), blockOf d l b (J[k]'hk).2.2 ∈ U) := by
    intro hlen
    have hne : J ≠ [] := by intro h0; subst h0; simp at hlen; omega
    have h0D : blockOf d l b x_start ∈ D_u := by
      rw [← (hend hne).1]
      exact mem_dirtySet_iff.mpr (Or.inr (isDirtyType2_of_fwdJumpList hN hb ω u J hvalid hchain hmono hinj 0 (by omega)))
    refine ⟨inFilled_subset_U_thick (mem_coarseMaxFilled_of_mem_D hm200 h0D), fun k hk => ?_⟩
    by_cases htail : k + 1 + b ≤ J.length
    · have hk1 : k + 1 < J.length := by omega
      have hD : blockOf d l b (J[k]'hk).2.2 ∈ D_u := by
        rw [hchain k hk1]
        exact mem_dirtySet_iff.mpr (Or.inr (isDirtyType2_of_fwdJumpList hN hb ω u J hvalid hchain hmono hinj (k + 1) htail))
      exact inFilled_subset_U_thick (mem_coarseMaxFilled_of_mem_D hm200 hD)
    · -- Within `b` steps of `J[J.length - b].2.1`, which is in `D_u`!
      let j₀ := J.length - b
      have hj₀D : blockOf d l b (J[j₀]'(by omega)).2.1 ∈ D_u :=
        mem_dirtySet_iff.mpr (Or.inr (isDirtyType2_of_fwdJumpList hN hb ω u J hvalid hchain hmono hinj j₀ (by omega)))
      have hdist_fine : torusDist d (l + 3) (J[j₀]'(by omega)).2.1 (J[k]'hk).2.2 ≤ b := by
        have hstep_dist : ∀ (r : ℕ) (hr : j₀ + r < J.length),
            torusDist d (l + 3) (J[j₀]'(by omega)).2.1 (J[j₀ + r]'hr).2.2 ≤ r + 1 := by
          intro r; induction r with
          | zero => intro hr; exact torusDist_edgeApplies_le_one (hedge _ (List.getElem_mem hr))
          | succ r' ih =>
            intro hr
            have hr' : j₀ + r' < J.length := by omega
            have hr1 : j₀ + r' + 1 < J.length := by omega
            have hget : (J[j₀ + (r' + 1)]'hr).2.2 = (J[j₀ + r' + 1]'hr1).2.2 := by congr 2
            rw [hget]
            have htri := torusDist_triangle d (l + 3) (J[j₀]'(by omega)).2.1
              (J[j₀ + r']'hr').2.2 (J[j₀ + r' + 1]'hr1).2.2
            have h1 : torusDist d (l + 3) (J[j₀ + r']'hr').2.2 (J[j₀ + r' + 1]'hr1).2.2 ≤ 1 := by
              rw [hchain (j₀ + r') hr1]
              exact torusDist_edgeApplies_le_one (hedge _ (List.getElem_mem hr1))
            have hih := ih hr'
            omega
        have hk_ge : j₀ ≤ k := by omega
        have := hstep_dist (k - j₀) (by omega)
        simpa [show j₀ + (k - j₀) = k by omega] using this.trans (by omega)
      have hdist_c : torusDist d m (blockOf d l b (J[j₀]'(by omega)).2.1) (blockOf d l b (J[k]'hk).2.2) ≤ 3 :=
        torusDist_blockOf_le_three_of_le_b hb hLb hdist_fine
      exact inFilled_subset_U_thick (mem_inFilled_of_dist_le_four hd hm200 hsmall hj₀D (by omega))
  -- Helper: step-1 induction along `J` inside `U`!
  have hrel_along : blockOf d l b x_start ∈ U →
      (∀ (k : ℕ) (hk : k < J.length), blockOf d l b (J[k]'hk).2.2 ∈ U) →
      (torusStepRel d m 1 U (blockOf d l b x_start) (blockOf d l b x_end) ∧
       ∀ (k : ℕ) (hk : k < J.length), torusStepRel d m 1 U (blockOf d l b x_start) (blockOf d l b (J[k]'hk).2.2)) := by
    intro h0U hallU
    have hind : ∀ (k : ℕ) (hk : k < J.length),
        torusStepRel d m 1 U (blockOf d l b x_start) (blockOf d l b (J[k]'hk).2.2) := by
      intro k; induction k with
      | zero =>
        intro hk
        have hne : J ≠ [] := by intro h0; subst h0; simp at hk
        have h1 : torusDist d m (blockOf d l b x_start) (blockOf d l b (J[0]'hk).2.2) ≤ 1 := by
          rw [← (hend hne).1]
          exact blockOf_edgeApplies_le_one hb hLb (hedge _ (List.getElem_mem hk))
        exact Relation.EqvGen.rel _ _ ⟨h0U, hallU 0 hk, h1⟩
      | succ k' ih =>
        intro hk
        have hk' : k' < J.length := by omega
        have h1 : torusDist d m (blockOf d l b (J[k']'hk').2.2) (blockOf d l b (J[k' + 1]'hk).2.2) ≤ 1 := by
          rw [hchain k' hk]
          exact blockOf_edgeApplies_le_one hb hLb (hedge _ (List.getElem_mem hk))
        exact Relation.EqvGen.trans _ _ _ (ih hk')
          (Relation.EqvGen.rel _ _ ⟨hallU k' hk', hallU (k' + 1) hk, h1⟩)
    refine ⟨?_, hind⟩
    by_cases hne : J = []
    · rw [hnil hne]; exact Relation.EqvGen.refl _
    · rw [← (hend hne).2]; exact hind (J.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `¬ inFilled D_u (blockOf x_end)`
    intro hnot
    have hlt_b : J.length < b := by
      by_contra hge; push Not at hge
      have hne : J ≠ [] := by intro h0; subst h0; simp at hge; omega
      let j₀ := J.length - b
      have hj₀D : blockOf d l b (J[j₀]'(by omega)).2.1 ∈ D_u :=
        mem_dirtySet_iff.mpr (Or.inr (isDirtyType2_of_fwdJumpList hN hb ω u J hvalid hchain hmono hinj j₀ (by omega)))
      have hdist_fine : torusDist d (l + 3) (J[j₀]'(by omega)).2.1 x_end ≤ b := by
        rw [← (hend hne).2]
        exact (hd_end j₀ (by omega)).trans (by omega)
      have hdist_c : torusDist d m (blockOf d l b (J[j₀]'(by omega)).2.1) (blockOf d l b x_end) ≤ 3 :=
        torusDist_blockOf_le_three_of_le_b hb hLb hdist_fine
      exact hnot (mem_inFilled_of_dist_le_four hd hm200 hsmall hj₀D (by omega))
    refine ⟨hlt_b, ?_, ?_⟩
    · by_cases hne : J = []
      · rw [hnil hne, torusDist_self]; exact Nat.zero_le _
      · have hJpos : 0 < J.length := List.length_pos_of_ne_nil hne
        apply torusDist_blockOf_le_two_of_lt_b hb hLb
        rw [← (hend hne).1, ← (hend hne).2]
        exact (hd_start (J.length - 1) (by omega)).trans_lt (by omega)
    · intro e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      have hne : J ≠ [] := by intro h0; subst h0; simp at hk
      refine ⟨torusDist_blockOf_le_two_of_lt_b hb hLb ?_, torusDist_blockOf_le_two_of_lt_b hb hLb ?_⟩
      · rw [← (hend hne).1]; exact (hd_start k hk).trans_lt (by omega)
      · by_cases hlast : k = J.length - 1
        · have heq : (J[k]'hk).2.2 = x_end := by simpa [hlast] using (hend hne).2
          rw [heq, torusDist_self]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hb
        · have hk1 : k + 1 < J.length := by omega
          rw [hchain k hk1, ← (hend hne).2]
          exact (hd_end (k + 1) hk1).trans_lt (by omega)
  · -- Part 2: `inFilled D_u (blockOf x_start)`
    intro hst
    by_cases hlen : b ≤ J.length
    · obtain ⟨h0U, hallU⟩ := hall_U_of_ge hlen
      obtain ⟨hrel_end, hrel_k⟩ := hrel_along h0U hallU
      exact ⟨hrel_end, fun e he => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he; exact hrel_k k hk⟩
    · have h0U : blockOf d l b x_start ∈ U := inFilled_subset_U_thick hst
      rcases hst with ⟨H, hH, hstH⟩
      have hallU : ∀ (k : ℕ) (hk : k < J.length), blockOf d l b (J[k]'hk).2.2 ∈ U := by
        intro k hk
        have hne : J ≠ [] := by intro h0; subst h0; simp at hk
        have hdist : torusDist d m (blockOf d l b x_start) (blockOf d l b (J[k]'hk).2.2) ≤ 2 := by
          apply torusDist_blockOf_le_two_of_lt_b hb hLb
          rw [← (hend hne).1]; exact (hd_start k hk).trans_lt (by omega)
        exact mem_U_thick_iff.mpr ⟨H, hH, blockOf d l b x_start, hstH, by omega⟩
      obtain ⟨hrel_end, hrel_k⟩ := hrel_along h0U hallU
      exact ⟨hrel_end, fun e he => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he; exact hrel_k k hk⟩
  · -- Part 3: `inFilled D_u (blockOf x_end)`
    intro hend_in
    by_cases hlen : b ≤ J.length
    · obtain ⟨h0U, hallU⟩ := hall_U_of_ge hlen
      obtain ⟨hrel_end, hrel_k⟩ := hrel_along h0U hallU
      refine ⟨Or.inr hrel_end, fun e he => Or.inr ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hrel_k k hk)) hrel_end
    · refine ⟨Or.inl ?_, fun e he => Or.inl ?_⟩
      · by_cases hne : J = []
        · rw [hnil hne, torusDist_self]; exact Nat.zero_le _
        · have hJpos : 0 < J.length := List.length_pos_of_ne_nil hne
          apply torusDist_blockOf_le_two_of_lt_b hb hLb
          rw [← (hend hne).1, ← (hend hne).2]
          exact (hd_start (J.length - 1) (by omega)).trans_lt (by omega)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        have hne : J ≠ [] := by intro h0; subst h0; simp at hk
        by_cases hlast : k = J.length - 1
        · have heq : (J[k]'hk).2.2 = x_end := by simpa [hlast] using (hend hne).2
          rw [heq, torusDist_self]; exact Nat.zero_le _
        · have hk1 : k + 1 < J.length := by omega
          apply torusDist_blockOf_le_two_of_lt_b hb hLb
          rw [hchain k hk1, ← (hend hne).2]
          exact (hd_end (k + 1) hk1).trans_lt (by omega)

/-- Number of fine vertices whose coarse block lies within distance `R` of `z₀` is at most
`(6 * b * R)^d` whenever `1 ≤ R`. -/
lemma card_fine_in_coarseBall_le {d l b : ℕ} [NeZero ((l + 3) / b)]
    (hb : 1 ≤ b) (hL : b ≤ l + 3) (z₀ : TPt d ((l + 3) / b)) {R : ℕ} (hR : 1 ≤ R) :
    (univ.filter (fun x : X d l => torusDist d ((l + 3) / b) z₀ (blockOf d l b x) ≤ R)).card ≤
      (6 * b * R) ^ d := by
  let m := (l + 3) / b
  let B_c : Finset (TPt d m) := univ.filter (fun z : TPt d m => torusDist d m z₀ z ≤ R)
  have hsub : univ.filter (fun x : X d l => torusDist d m z₀ (blockOf d l b x) ≤ R) ⊆
      B_c.biUnion (fun z => fineBlock d l b z) := by
    intro x hx
    exact mem_biUnion.mpr ⟨blockOf d l b x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hBc_card : B_c.card ≤ (2 * R + 1) ^ d := by
    have hcomm : B_c = univ.filter (fun z : TPt d m => torusDist d m z z₀ ≤ R) := by
      ext z; simp only [B_c, mem_filter, mem_univ, true_and, torusDist_comm]
    rw [hcomm]
    exact card_torusBall_le d m z₀ R
  calc (univ.filter (fun x : X d l => torusDist d m z₀ (blockOf d l b x) ≤ R)).card
      ≤ (B_c.biUnion (fun z => fineBlock d l b z)).card := card_le_card hsub
    _ ≤ ∑ z ∈ B_c, (fineBlock d l b z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ B_c, (2 * b) ^ d := Finset.sum_le_sum fun z _ => (fineBlock_card_bounds hb hL z).2
    _ = B_c.card * (2 * b) ^ d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * R + 1) ^ d * (2 * b) ^ d := Nat.mul_le_mul_right _ hBc_card
    _ ≤ (3 * R) ^ d * (2 * b) ^ d :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
    _ = (6 * b * R) ^ d := by rw [← mul_pow]; congr 1; ring

private lemma torusStepRel_mem_iff {d m R : ℕ} {S : Finset (TPt d m)} {a c : TPt d m}
    (h : torusStepRel d m R S a c) : a ∈ S ↔ c ∈ S := by
  induction h with
  | rel _ _ hr => exact ⟨fun _ => hr.2.1, fun _ => hr.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

open Classical in
private lemma diam_comp_le_coarseRadius {d m : ℕ} [NeZero m] {D : Finset (TPt d m)}
    {z y : TPt d m} (hyU : y ∈ U_thick d m D) (hzy : torusDist d m z y ≤ 5) :
    diamTorus d m (torusStepComp d m 1 (U_thick d m D) y) + 10 ≤ coarseRadius d m D z := by
  have hmemF : y ∈ (U_thick d m D).filter (fun v => torusDist d m z v ≤ 5) :=
    mem_filter.mpr ⟨hyU, hzy⟩
  have hsup := le_sup (f := fun v => diamTorus d m (torusStepComp d m 1 (U_thick d m D) v)) hmemF
  unfold coarseRadius; dsimp only; omega

open Classical in
/-- Master Section 15.8 Deterministic Exit Geometry Theorem:
On `goodGeom` at slice `u`, for any starting vertex `i : X d l`, let
`y_u(k) := realWalkPos d l N ω ((permOf d l N ω)^[k] i) (u.val * K_edge d l)`.
1. (Pigeonhole) If `(6 * b * R_i)^d < n₀` and `∀ k < n₀, inFilled D_u (blockOf (y_u k))`,
   then `(cycleFinset (permOf d l N ω) i).card ≤ n₀`.
2. (Clean Exit) If `k` is the first index with `¬ inFilled D_u (blockOf (y_u k))`
   (i.e. `∀ j < k, inFilled D_u (blockOf (y_u j))` and `¬ inFilled D_u (blockOf (y_u k))`), then:
   - `z_end := blockOf (y_u k)` satisfies `z_end ∉ D_u` and `coarseReroute ... D_u z_end = z_end`;
   - Every fine point visited during periods `0, ..., k - 1` (all steps `0..M_steps`) and during
     period `k` (steps `0..u * K`) lies in `ballX d l i (2 * b * (R_i + 4))`;
   - `torusDist d m z_end (blockOf d l b i) ≤ coarseRadius d m D_u z_end`. -/
theorem realWalk_exit_geometry {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hN : 1 ≤ N) (hL : 200 * b ≤ l + 3)
    (ω : SwitchCfg d l N) (u : Fin N) (B_u : Finset (X d l))
    (hsmall : ∀ z, diamTorus d ((l + 3) / b)
      (torusStepComp d ((l + 3) / b) 24 (dirtySet d l N b ω (uDirty hN u) B_u) z) < ((l + 3) / b) / 100)
    (i : X d l) :
    let m := (l + 3) / b
    let D_u := dirtySet d l N b ω (uDirty hN u) B_u
    let σ : Equiv.Perm (X d l) := permOf d l N ω
    let y_u : ℕ → X d l := fun k => realWalkPos d l N ω ((σ : X d l → X d l)^[k] i) (u.val * K_edge d l)
    let R_i := coarseRadius d m D_u (blockOf d l b i)
    (∀ n₀ : ℕ, (6 * b * R_i) ^ d < n₀ → (∀ k < n₀, inFilled D_u (blockOf d l b (y_u k))) →
      (cycleFinset σ i).card ≤ n₀) ∧
    (∀ k : ℕ, (∀ j < k, inFilled D_u (blockOf d l b (y_u j))) →
      ¬ inFilled D_u (blockOf d l b (y_u k)) →
      let z_end := blockOf d l b (y_u k)
      z_end ∉ D_u ∧
      coarseReroute d m (by omega) D_u z_end = z_end ∧
      (∀ r' < k, ∀ step ≤ M_steps d l N,
        realWalkPos d l N ω ((σ : X d l → X d l)^[r'] i) step ∈ ballX d l i (2 * b * (R_i + 4))) ∧
      (∀ step ≤ u.val * K_edge d l,
        realWalkPos d l N ω ((σ : X d l → X d l)^[k] i) step ∈ ballX d l i (2 * b * (R_i + 4))) ∧
      torusDist d m z_end (blockOf d l b i) ≤ coarseRadius d m D_u z_end) := by
  dsimp only
  let m := (l + 3) / b
  let D_u := dirtySet d l N b ω (uDirty hN u) B_u
  let U := U_thick d m D_u
  let σ : Equiv.Perm (X d l) := permOf d l N ω
  let y_u : ℕ → X d l := fun k => realWalkPos d l N ω ((σ : X d l → X d l)^[k] i) (u.val * K_edge d l)
  let R_i := coarseRadius d m D_u (blockOf d l b i)
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hLb : b ≤ l + 3 := by omega
  have hRi10 : 10 ≤ R_i := by dsimp only [R_i, coarseRadius]; omega
  -- Helper A: Given `∀ j < k, inFilled D_u (blockOf (y_u j))`, all `blockOf (y_u j)` (`j < k`)
  -- lie in the SAME `torusStepComp 1 U (blockOf (y_u 0))` AND within `R_i` of `blockOf i`!
  have hstay_comp : ∀ (k : ℕ), (∀ j < k, inFilled D_u (blockOf d l b (y_u j))) →
      ∀ j < k,
        torusStepRel d m 1 U (blockOf d l b (y_u 0)) (blockOf d l b (y_u j)) ∧
        torusDist d m (blockOf d l b i) (blockOf d l b (y_u j)) ≤ R_i := by
    intro k hfill
    have hcomp : ∀ j < k, torusStepRel d m 1 U (blockOf d l b (y_u 0)) (blockOf d l b (y_u j)) := by
      intro j; induction j with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ j' ih =>
        intro hj
        obtain ⟨J, hval, hch, hmo, hin, hnil, hend, _, _⟩ :=
          realWalk_wrap_seg_jumpList hN ω u ((σ : X d l → X d l)^[j'] i)
        have hstep := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
          (y_u j') (y_u (j' + 1)) J hval hch hmo hin
          (fun h => by simpa [y_u, Function.iterate_succ_apply'] using (hnil h).1)
          (fun hne => by simpa [y_u, Function.iterate_succ_apply'] using hend hne)).2.1 (hfill j' (by omega))
        exact Relation.EqvGen.trans _ _ _ (ih (by omega)) hstep.1
    intro j hj
    refine ⟨hcomp j hj, ?_⟩
    -- Compare `blockOf i` to `blockOf (y_u 0)` via the initial segment `[0, u * K]`!
    obtain ⟨J0, hval0, hch0, hmo0, hin0, hnil0, hend0, _⟩ := realWalk_init_seg_jumpList hN ω u i
    have hinit := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
      i (y_u 0) J0 hval0 hch0 hmo0 hin0 (fun h => hnil0 h (u.val * K_edge d l) le_rfl) hend0).2.2
      (hfill 0 (by omega))
    have hy0U : blockOf d l b (y_u 0) ∈ U := inFilled_subset_U_thick (hfill 0 (by omega))
    have hyjK : blockOf d l b (y_u j) ∈ torusStepComp d m 1 U (blockOf d l b (y_u 0)) :=
      mem_torusStepComp_iff.mpr ⟨inFilled_subset_U_thick (hfill j hj), hcomp j hj⟩
    rcases hinit.1 with hdist2 | hrel0
    · change torusDist d m (blockOf d l b i) (blockOf d l b (y_u 0)) ≤ 2 at hdist2
      have hdiam : diamTorus d m (torusStepComp d m 1 U (blockOf d l b (y_u 0))) + 10 ≤ R_i :=
        diam_comp_le_coarseRadius hy0U (by omega)
      have htri := torusDist_triangle d m (blockOf d l b i) (blockOf d l b (y_u 0)) (blockOf d l b (y_u j))
      have h0j := torusDist_le_diamTorus (mem_torusStepComp_self hy0U) hyjK
      omega
    · have hiU : blockOf d l b i ∈ U := (torusStepRel_mem_iff hrel0).mpr hy0U
      have hiK : blockOf d l b i ∈ torusStepComp d m 1 U (blockOf d l b (y_u 0)) :=
        mem_torusStepComp_iff.mpr ⟨hiU, Relation.EqvGen.symm _ _ hrel0⟩
      have hcomp_eq : torusStepComp d m 1 U (blockOf d l b i) = torusStepComp d m 1 U (blockOf d l b (y_u 0)) := by
        ext z; simp only [mem_torusStepComp_iff]
        exact ⟨fun ⟨hz, hr⟩ => ⟨hz, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel0) hr⟩,
          fun ⟨hz, hr⟩ => ⟨hz, Relation.EqvGen.trans _ _ _ hrel0 hr⟩⟩
      have hdiam : diamTorus d m (torusStepComp d m 1 U (blockOf d l b (y_u 0))) + 10 ≤ R_i := by
        rw [← hcomp_eq]
        exact diam_comp_le_coarseRadius hiU (by rw [torusDist_self]; exact Nat.zero_le _)
      have h0j := torusDist_le_diamTorus hiK hyjK
      omega
  refine ⟨?_, ?_⟩
  · -- Part 1: Pigeonhole short-cycle bound!
    intro n₀ hn₀ hfill
    let S_fine : Finset (X d l) :=
      univ.filter (fun x : X d l => torusDist d m (blockOf d l b i) (blockOf d l b x) ≤ R_i)
    have hcard_S : S_fine.card < n₀ :=
      lt_of_le_of_lt (card_fine_in_coarseBall_le hb hLb (blockOf d l b i) (by omega)) hn₀
    have hmaps : ∀ k ∈ range n₀, y_u k ∈ S_fine := fun k hk =>
      mem_filter.mpr ⟨mem_univ _, (hstay_comp n₀ hfill k (mem_range.mp hk)).2⟩
    have hcard_lt : S_fine.card < (range n₀).card := by rwa [card_range]
    obtain ⟨a, ha, c, hc, hne, hy_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    have ha_lt : a < n₀ := mem_range.mp ha
    have hc_lt : c < n₀ := mem_range.mp hc
    -- `partStepPerm (u * K)` is a bijection, so `σ^[a] i = σ^[c] i`!
    have hiter_eq : (σ : X d l → X d l)^[a] i = (σ : X d l → X d l)^[c] i :=
      (partStepPerm d l N (flatCfg d l N ω) (u.val * K_edge d l)).injective hy_eq
    have hex_pow : ∃ t : ℕ, 1 ≤ t ∧ t < n₀ ∧ (σ : X d l → X d l)^[t] i = i := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨c - a, by omega, by omega, ?_⟩
        have h1 : (σ ^ a) i = (σ ^ c) i := by simpa [Equiv.Perm.coe_pow] using hiter_eq
        have h2 : (σ ^ (c - a)) i = i := by
          apply (σ ^ a).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, ← h1]
        simpa [Equiv.Perm.coe_pow] using h2
      · refine ⟨a - c, by omega, by omega, ?_⟩
        have h1 : (σ ^ c) i = (σ ^ a) i := by simpa [Equiv.Perm.coe_pow] using hiter_eq.symm
        have h2 : (σ ^ (a - c)) i = i := by
          apply (σ ^ c).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, ← h1]
        simpa [Equiv.Perm.coe_pow] using h2
    obtain ⟨t, ht1, ht_lt, hσt⟩ := hex_pow
    -- Every element of `cycleFinset σ i` is `σ^[r] i` for some `r < t`!
    have hsub : cycleFinset σ i ⊆ (range t).image (fun r => (σ : X d l → X d l)^[r] i) := by
      intro x hx
      obtain ⟨r, rfl⟩ := (mem_cycleFinset_iff_exists_iterate σ i x).mp hx
      refine mem_image.mpr ⟨r % t, mem_range.mpr (Nat.mod_lt r (by omega)), ?_⟩
      have hmod : ∀ q : ℕ, (σ : X d l → X d l)^[q * t + r % t] i = (σ : X d l → X d l)^[r % t] i := by
        intro q; induction q with
        | zero => simp
        | succ q' ih =>
          rw [show (q' + 1) * t + r % t = q' * t + r % t + t by ring, Function.iterate_add_apply, hσt]
          exact ih
      have := hmod (r / t)
      rw [mul_comm (r / t) t, Nat.div_add_mod] at this
      exact this.symm
    calc (cycleFinset σ i).card
        ≤ ((range t).image (fun r => (σ : X d l → X d l)^[r] i)).card := card_le_card hsub
      _ ≤ (range t).card := card_image_le
      _ = t := card_range t
      _ ≤ n₀ := ht_lt.le
  · -- Part 2: Clean exit properties!
    intro k hfill hnot
    let z_end := blockOf d l b (y_u k)
    have hz_notD : z_end ∉ D_u := not_mem_D_of_not_inFilled hm200 hnot
    have hrer : coarseReroute d m (by omega) D_u z_end = z_end :=
      coarseReroute_eq_self (by omega) D_u (fun H hH hzH => hnot ⟨H, hH, hzH⟩)
    -- Helper: convert coarse distance `≤ R_i + 3` from `blockOf i` into `ballX d l i (2 * b * (R_i + 4))`!
    have hball_of_c : ∀ x : X d l, torusDist d m (blockOf d l b i) (blockOf d l b x) ≤ R_i + 3 →
        x ∈ ballX d l i (2 * b * (R_i + 4)) := by
      intro x hx
      rw [mem_ballX_iff]
      have hf := fine_dist_le_coarse_dist hb hLb i x
      calc torusDist d (l + 3) i x
          ≤ 2 * b * (torusDist d m (blockOf d l b i) (blockOf d l b x) + 1) := hf
        _ ≤ 2 * b * (R_i + 4) := Nat.mul_le_mul_left (2 * b) (by omega)
    -- First handle `k = 0` separately (clean, direct from initial segment)!
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨J0, hval0, hch0, hmo0, hin0, hnil0, hend0, hvis0⟩ := realWalk_init_seg_jumpList hN ω u i
      have hdic0 := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
        i (y_u 0) J0 hval0 hch0 hmo0 hin0 (fun h => hnil0 h (u.val * K_edge d l) le_rfl) hend0).1 hnot
      refine ⟨hz_notD, hrer, fun r' hr' => (Nat.not_lt_zero r' hr').elim, ?_, ?_⟩
      · intro step hstep
        apply hball_of_c
        rcases hvis0 step hstep with h0 | ⟨e, heJ, heq⟩
        · simp only [Function.iterate_zero_apply]; rw [h0, torusDist_self]; exact Nat.zero_le _
        · simp only [Function.iterate_zero_apply]; rw [heq]
          have h1 : torusDist d m (blockOf d l b i) (blockOf d l b e.2.2) ≤ 2 := (hdic0.2.2 e heJ).1
          omega
      · have hcomm : torusDist d m z_end (blockOf d l b i) ≤ 2 := by
          rw [torusDist_comm]; exact hdic0.2.1
        have hRz10 : 10 ≤ coarseRadius d m D_u z_end := by unfold coarseRadius; dsimp only; omega
        exact le_trans hcomm (le_trans (by norm_num) hRz10)
    · -- `k ≥ 1`: `y_u 0, ..., y_u (k - 1)` all lie in `K := torusStepComp 1 U (blockOf (y_u 0))`!
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hy0U : blockOf d l b (y_u 0) ∈ U := inFilled_subset_U_thick (hfill 0 (by omega))
      -- Helper: bound `torusDist m (blockOf i) x` for any `x` with `torusStepRel 1 U (blockOf (y_u 0)) x`!
      have hrel_dist : ∀ z : TPt d m, torusStepRel d m 1 U (blockOf d l b (y_u 0)) z →
          torusDist d m (blockOf d l b i) z ≤ R_i := by
        intro z hz
        obtain ⟨J0, hval0, hch0, hmo0, hin0, hnil0, hend0, _⟩ := realWalk_init_seg_jumpList hN ω u i
        have hinit := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
          i (y_u 0) J0 hval0 hch0 hmo0 hin0 (fun h => hnil0 h (u.val * K_edge d l) le_rfl) hend0).2.2
          (hfill 0 (by omega))
        have hzU : z ∈ U := (torusStepRel_mem_iff hz).mp hy0U
        have hzK : z ∈ torusStepComp d m 1 U (blockOf d l b (y_u 0)) := mem_torusStepComp_iff.mpr ⟨hzU, hz⟩
        rcases hinit.1 with hdist2 | hrel0
        · change torusDist d m (blockOf d l b i) (blockOf d l b (y_u 0)) ≤ 2 at hdist2
          have hdiam : diamTorus d m (torusStepComp d m 1 U (blockOf d l b (y_u 0))) + 10 ≤ R_i :=
            diam_comp_le_coarseRadius hy0U (by omega)
          have htri := torusDist_triangle d m (blockOf d l b i) (blockOf d l b (y_u 0)) z
          have h0z := torusDist_le_diamTorus (mem_torusStepComp_self hy0U) hzK
          omega
        · have hiU : blockOf d l b i ∈ U := (torusStepRel_mem_iff hrel0).mpr hy0U
          have hiK : blockOf d l b i ∈ torusStepComp d m 1 U (blockOf d l b (y_u 0)) :=
            mem_torusStepComp_iff.mpr ⟨hiU, Relation.EqvGen.symm _ _ hrel0⟩
          have hcomp_eq : torusStepComp d m 1 U (blockOf d l b i) = torusStepComp d m 1 U (blockOf d l b (y_u 0)) := by
            ext w; simp only [mem_torusStepComp_iff]
            exact ⟨fun ⟨hw, hr⟩ => ⟨hw, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel0) hr⟩,
              fun ⟨hw, hr⟩ => ⟨hw, Relation.EqvGen.trans _ _ _ hrel0 hr⟩⟩
          have hdiam : diamTorus d m (torusStepComp d m 1 U (blockOf d l b (y_u 0))) + 10 ≤ R_i := by
            rw [← hcomp_eq]
            exact diam_comp_le_coarseRadius hiU (by rw [torusDist_self]; exact Nat.zero_le _)
          have hiz := torusDist_le_diamTorus hiK hzK
          omega
      -- Helper: any step in `[0, u*K]` for `r' = 0` is within `R_i + 2`!
      have hinit_steps : ∀ step ≤ u.val * K_edge d l,
          torusDist d m (blockOf d l b i) (blockOf d l b (realWalkPos d l N ω i step)) ≤ R_i + 2 := by
        intro step hstep
        obtain ⟨J0, hval0, hch0, hmo0, hin0, hnil0, hend0, hvis0⟩ := realWalk_init_seg_jumpList hN ω u i
        have hinit := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
          i (y_u 0) J0 hval0 hch0 hmo0 hin0 (fun h => hnil0 h (u.val * K_edge d l) le_rfl) hend0).2.2
          (hfill 0 (by omega))
        rcases hvis0 step hstep with h0 | ⟨e, heJ, heq⟩
        · rw [h0, torusDist_self]; exact Nat.zero_le _
        · rw [heq]
          rcases hinit.2 e heJ with hdist2 | hrel_e
          · change torusDist d m (blockOf d l b e.2.2) (blockOf d l b (y_u 0)) ≤ 2 at hdist2
            have htri := torusDist_triangle d m (blockOf d l b i) (blockOf d l b (y_u 0)) (blockOf d l b e.2.2)
            rw [torusDist_comm d m (blockOf d l b (y_u 0))] at htri
            have hy0_d := (hstay_comp k hfill 0 (by omega)).2
            omega
          · exact (hrel_dist _ (Relation.EqvGen.symm _ _ hrel_e)).trans (by omega)
      -- Helper: any wrapped segment from `y_u j` to `y_u (j + 1)` (`j < k`) stays within `R_i + 2`!
      have hwrap_steps : ∀ (j : ℕ), j < k →
          (∀ step, u.val * K_edge d l ≤ step → step ≤ M_steps d l N →
            torusDist d m (blockOf d l b i)
              (blockOf d l b (realWalkPos d l N ω ((σ : X d l → X d l)^[j] i) step)) ≤ R_i + 2) ∧
          (∀ step, step ≤ u.val * K_edge d l →
            torusDist d m (blockOf d l b i)
              (blockOf d l b (realWalkPos d l N ω ((σ : X d l → X d l)^[j + 1] i) step)) ≤ R_i + 2) := by
        intro j hj
        obtain ⟨Jw, hvalw, hchw, hmow, hinw, hnilw, hendw, hvisw1, hvisw2⟩ :=
          realWalk_wrap_seg_jumpList hN ω u ((σ : X d l → X d l)^[j] i)
        have hdicw := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
          (y_u j) (y_u (j + 1)) Jw hvalw hchw hmow hinw
          (fun h => by simpa [y_u, Function.iterate_succ_apply'] using (hnilw h).1)
          (fun hne => by simpa [y_u, Function.iterate_succ_apply'] using hendw hne)).2.1 (hfill j hj)
        have hj_rel := (hstay_comp k hfill j hj).1
        have hj_dist := (hstay_comp k hfill j hj).2
        refine ⟨fun step h1 h2 => ?_, fun step h1 => ?_⟩
        · rcases hvisw1 step h1 h2 with h0 | ⟨e, heJ, heq⟩
          · rw [h0]; exact hj_dist.trans (by omega)
          · rw [heq]; exact (hrel_dist _ (Relation.EqvGen.trans _ _ _ hj_rel (hdicw.2 e heJ))).trans (by omega)
        · have hiter : (σ : X d l → X d l)^[j + 1] i = permOf d l N ω ((σ : X d l → X d l)^[j] i) :=
            Function.iterate_succ_apply' _ _ _
          rw [hiter]
          rcases hvisw2 step h1 with h0 | ⟨e, heJ, heq⟩
          · rw [h0]; exact hj_dist.trans (by omega)
          · rw [heq]; exact (hrel_dist _ (Relation.EqvGen.trans _ _ _ hj_rel (hdicw.2 e heJ))).trans (by omega)
      -- Now prove ALL 5 conclusions!
      refine ⟨hz_notD, hrer, ?_, ?_, ?_⟩
      · intro r' hr' step hstep
        apply hball_of_c
        by_cases hle : step ≤ u.val * K_edge d l
        · cases r' with
          | zero => simp only [Function.iterate_zero_apply]; exact (hinit_steps step hle).trans (by omega)
          | succ r'' => exact ((hwrap_steps r'' (by omega)).2 step hle).trans (by omega)
        · exact ((hwrap_steps r' hr').1 step (by omega) hstep).trans (by omega)
      · intro step hstep
        apply hball_of_c
        have heq_k : k = (k - 1) + 1 := by omega
        rw [heq_k]
        exact ((hwrap_steps (k - 1) (by omega)).2 step hstep).trans (by omega)
      · -- `torusDist d m z_end (blockOf d l b i) ≤ coarseRadius d m D_u z_end`!
        obtain ⟨Jlast, hvalL, hchL, hmoL, hinL, hnilL, hendL, _, _⟩ :=
          realWalk_wrap_seg_jumpList hN ω u ((σ : X d l → X d l)^[k - 1] i)
        have hiter_k : (σ : X d l → X d l)^[k] i = permOf d l N ω ((σ : X d l → X d l)^[k - 1] i) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          exact Function.iterate_succ_apply' _ _ _
        have hdicL := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
          (y_u (k - 1)) (y_u k) Jlast hvalL hchL hmoL hinL
          (fun h => by simpa [y_u, hiter_k] using (hnilL h).1)
          (fun hne => by simpa [y_u, hiter_k] using hendL hne)).1 hnot
        have hzk1 : torusDist d m z_end (blockOf d l b (y_u (k - 1))) ≤ 2 := by
          rw [torusDist_comm]; exact hdicL.2.1
        have hyk1_U : blockOf d l b (y_u (k - 1)) ∈ U := inFilled_subset_U_thick (hfill (k - 1) (by omega))
        have hyk1_rel := (hstay_comp k hfill (k - 1) (by omega)).1
        have hcomp_eq : torusStepComp d m 1 U (blockOf d l b (y_u (k - 1))) =
            torusStepComp d m 1 U (blockOf d l b (y_u 0)) := by
          ext w; simp only [mem_torusStepComp_iff]
          exact ⟨fun ⟨hw, hr⟩ => ⟨hw, Relation.EqvGen.trans _ _ _ hyk1_rel hr⟩,
            fun ⟨hw, hr⟩ => ⟨hw, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hyk1_rel) hr⟩⟩
        have hdiam_z : diamTorus d m (torusStepComp d m 1 U (blockOf d l b (y_u 0))) + 10 ≤
            coarseRadius d m D_u z_end := by
          rw [← hcomp_eq]
          exact diam_comp_le_coarseRadius hyk1_U (by omega)
        -- Compare `blockOf (y_u (k - 1))` to `blockOf i` via `y_u 0`!
        obtain ⟨J0, hval0, hch0, hmo0, hin0, hnil0, hend0, _⟩ := realWalk_init_seg_jumpList hN ω u i
        have hinit := (realWalk_seg_dichotomy hd hb hN hL ω u B_u hsmall
          i (y_u 0) J0 hval0 hch0 hmo0 hin0 (fun h => hnil0 h (u.val * K_edge d l) le_rfl) hend0).2.2
          (hfill 0 (by omega))
        have hyk1_K : blockOf d l b (y_u (k - 1)) ∈ torusStepComp d m 1 U (blockOf d l b (y_u 0)) :=
          mem_torusStepComp_iff.mpr ⟨hyk1_U, hyk1_rel⟩
        change torusDist d m z_end (blockOf d l b i) ≤ coarseRadius d m D_u z_end
        rcases hinit.1 with hdist2 | hrel0
        · change torusDist d m (blockOf d l b i) (blockOf d l b (y_u 0)) ≤ 2 at hdist2
          have htri1 := torusDist_triangle d m z_end (blockOf d l b (y_u (k - 1))) (blockOf d l b i)
          have htri2 := torusDist_triangle d m (blockOf d l b (y_u (k - 1))) (blockOf d l b (y_u 0)) (blockOf d l b i)
          have h0k1 := torusDist_le_diamTorus hyk1_K (mem_torusStepComp_self hy0U)
          rw [torusDist_comm d m (blockOf d l b (y_u 0))] at htri2
          omega
        · have hiU : blockOf d l b i ∈ U := (torusStepRel_mem_iff hrel0).mpr hy0U
          have hiK : blockOf d l b i ∈ torusStepComp d m 1 U (blockOf d l b (y_u 0)) :=
            mem_torusStepComp_iff.mpr ⟨hiU, Relation.EqvGen.symm _ _ hrel0⟩
          have htri1 := torusDist_triangle d m z_end (blockOf d l b (y_u (k - 1))) (blockOf d l b i)
          have hk1i := torusDist_le_diamTorus hyk1_K hiK
          omega

end FilledEscapeAndExitGeometry

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGeom
