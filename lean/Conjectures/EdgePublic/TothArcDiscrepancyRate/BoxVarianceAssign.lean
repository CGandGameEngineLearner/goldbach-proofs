import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVariancePrep
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVariancePrep
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity

/-!
# Section 15.2 Deterministic High-Potential Assignment, Mark Multiplicity, and Holder Bound

Pure Mathlib (finite sums only):
1. `uDirty`: slice index alignment between chronological slices `u` and `SwitchCfg` slices `u.rev`.
2. `cyclicLinePos_dist_lt_b_of_not_dirtyType2`: on any clean block outside Type-2 dirty blocks,
   a cyclic forced line moves strictly less than `b` fine steps between `m0` and `u * K`,
   hence its starting coarse block at slice `u` is within coarse distance `2` of the exit block.
3. `highPotential_assignment_Q15_2`: deterministic §15.2 assignment sending every fine vertex `i`
   with `2 * h < singlePinF i` to a high coarse block or an exceptional mark within `min (R_y, R_z)`.
4. `coarseBox_cover_box` and `holder_radius_sum_le`: coarse box coverage for any fine box `box z r`
   and elementary finite-sum Holder inequality for `∑_{z ∈ M} R_z ^ d`.
-/

section ForcedLineWalkBound

/-- Slice index in `SwitchCfg` aligned with chronological slice `u : Fin N` so that backward
chronological traversal from any step back to `u * K` has monotonically increasing index in
`circSlice N true (uDirty hN u)`. -/
def uDirty {N : ℕ} (hN : 1 ≤ N) (u : Fin N) : Fin N :=
  ⟨(N - u.val) % N, Nat.mod_lt _ (by omega)⟩

/-- Monotone circular index `s(t)` for chronological slice `t : Fin N` relative to `u : Fin N`. -/
def backCircIdx {N : ℕ} (u t : Fin N) : Fin N :=
  if htu : t.val < u.val then ⟨u.val - 1 - t.val, by omega⟩
  else ⟨u.val + (N - 1 - t.val), by omega⟩

lemma circSlice_uDirty_backCircIdx {N : ℕ} (hN : 1 ≤ N) (u t : Fin N) :
    circSlice N true (uDirty hN u) (backCircIdx u t) = t.rev := by
  apply Fin.ext
  unfold circSlice uDirty backCircIdx
  simp only [↓reduceIte, Fin.val_rev]
  have hu := u.isLt
  have ht := t.isLt
  by_cases htu : t.val < u.val
  · rw [dif_pos htu]
    dsimp only
    have hu_pos : 0 < u.val := by omega
    have hmod : (N - u.val) % N = N - u.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hadd : N - u.val + (u.val - 1 - t.val) = N - 1 - t.val := by omega
    rw [hadd, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [dif_neg htu]
    dsimp only
    by_cases hu0 : u.val = 0
    · rw [hu0, Nat.sub_zero, Nat.mod_self, zero_add, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hmod : (N - u.val) % N = N - u.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hadd : N - u.val + (u.val + (N - 1 - t.val)) = (N - 1 - t.val) + N := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

lemma step_slice_eq_div {d l N : ℕ} (m : Fin (M_steps d l N)) :
    let K := K_edge d l
    let pr := (revProdEquiv N K).symm m
    m.val = pr.1.rev.val * K + pr.2.rev.val ∧ pr.1.rev.val = m.val / K := by
  dsimp only
  set K := K_edge d l
  set pr := (revProdEquiv N K).symm m
  have hK : 0 < K := by
    dsimp only [K, K_edge]
    have hV : 0 < V d l := V_pos d l
    by_cases hd0 : d = 0
    · exfalso
      have hm : m.val < 0 := by
        have := m.isLt
        simpa [M_steps, K_edge, hd0] using this
      omega
    · exact Nat.mul_pos (Nat.pos_of_ne_zero hd0) hV
  have hst : sliceStep pr.1.rev pr.2.rev = m := by
    apply (revProdEquiv N K).symm.injective
    rw [sliceStep_revProd]
    ext <;> simp [pr]
  have hval : m.val = pr.1.rev.val * K + pr.2.rev.val := by
    have hv := congrArg Fin.val hst
    dsimp only [sliceStep] at hv
    exact hv.symm
  refine ⟨hval, ?_⟩
  rw [hval, mul_comm pr.1.rev.val K, Nat.mul_add_div hK, Nat.div_eq_of_lt pr.2.rev.isLt, add_zero]

lemma extractExposure_revealed_eq_flatCfg_T {d l N : ℕ} (T : Finset (X d l))
    (ω : SwitchCfg d l N) (ξ : SoftCfg d l) (m : Fin (M_steps d l N)) {b : Bool}
    (hrev : (extractExposure d l N T ω ξ).revealed m = some b) :
    flatCfg d l N ω m = b := by
  unfold extractExposure at hrev
  dsimp only at hrev
  split_ifs at hrev
  exact Option.some.inj hrev

lemma forcedStep_apply_edgeApplies {d l N : ℕ} {T : Finset (X d l)}
    {ω : SwitchCfg d l N} {ξ : SoftCfg d l} (m : Fin (M_steps d l N)) (y : X d l)
    (hne : forcedStep (extractExposure d l N T ω ξ) m y ≠ y) :
    let ex := extractExposure d l N T ω ξ
    let idx := ((revProdEquiv N (K_edge d l)).symm m).2
    let t := ((revProdEquiv N (K_edge d l)).symm m).1
    ω t idx = true ∧
    edgeApplies d l idx (forcedStep ex m y) y ∧
    forcedStep ex m (forcedStep ex m y) = y := by
  dsimp only
  set ex := extractExposure d l N T ω ξ
  set pr := (revProdEquiv N (K_edge d l)).symm m
  have hrev : ex.revealed m = some true := by
    cases h : ex.revealed m with
    | none => exfalso; apply hne; simp [forcedStep, h]
    | some b =>
      cases b with
      | false => exfalso; apply hne; simp [forcedStep, h]
      | true => rfl
  have hflat : flatCfg d l N ω m = true := extractExposure_revealed_eq_flatCfg_T T ω ξ m hrev
  have hω : ω pr.1 pr.2 = true := hflat
  have hfs : forcedStep ex m = Equiv.swap (stepEdges d l N m).1 (stepEdges d l N m).2 := by
    simp [forcedStep, hrev]
  have hinv : forcedStep ex m (forcedStep ex m y) = y := by
    rw [hfs, Equiv.swap_apply_self]
  have hedge : stepEdges d l N m = edgePair d l (edgeEnum d l pr.2) := rfl
  have hpair_eq : (edgePair d l (edgeEnum d l pr.2)).1 = (edgeEnum d l pr.2).1 ∧
      (edgePair d l (edgeEnum d l pr.2)).2 =
        (edgeEnum d l pr.2).1 + eVecT d (l + 3) (edgeEnum d l pr.2).2 := by
    refine ⟨rfl, ?_⟩
    funext i; simp [edgePair, eVecT]
  refine ⟨hω, ?_, hinv⟩
  rw [hfs] at hne ⊢
  by_cases h1 : y = (stepEdges d l N m).1
  · rw [h1, Equiv.swap_apply_left, hedge, hpair_eq.1, hpair_eq.2]
    exact Or.inr ⟨rfl, rfl⟩
  · by_cases h2 : y = (stepEdges d l N m).2
    · rw [h2, Equiv.swap_apply_right, hedge, hpair_eq.1, hpair_eq.2]
      exact Or.inl ⟨rfl, rfl⟩
    · exfalso; exact hne (Equiv.swap_apply_of_ne_of_ne h1 h2)

/-- Backward jump list along `forcedLinePos ex z` from step `c` down to step `a` (`a ≤ c ≤ M_steps`).
Every entry `(m, src, dst)` has `a ≤ m.val < c`, `m.val` strictly decreasing, `ω t idx = true`,
and `edgeApplies d l idx src dst`. -/
lemma forcedLine_backward_jumpList {d l N : ℕ} (T : Finset (X d l))
    (ω : SwitchCfg d l N) (ξ : SoftCfg d l)
    (z : H0 (extractExposure d l N T ω ξ)) (a c : ℕ) (hac : a ≤ c) (hc : c ≤ M_steps d l N) :
    let ex := extractExposure d l N T ω ξ
    ∃ J : List (Fin (M_steps d l N) × X d l × X d l),
      (∀ e ∈ J, a ≤ e.1.val ∧ e.1.val < c ∧
        let pr := (revProdEquiv N (K_edge d l)).symm e.1
        ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2) ∧
      (∀ k (hk : k + 1 < J.length), J[k + 1].1.val < J[k].1.val) ∧
      (∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) ∧
      (J = [] → forcedLinePos ex z c = forcedLinePos ex z a) ∧
      (∀ hne : J ≠ [],
        (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = forcedLinePos ex z c ∧
        (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 =
          forcedLinePos ex z a) := by
  intro ex
  have hind : ∀ r : ℕ, a + r ≤ M_steps d l N →
      ∃ J : List (Fin (M_steps d l N) × X d l × X d l),
        (∀ e ∈ J, a ≤ e.1.val ∧ e.1.val < a + r ∧
          let pr := (revProdEquiv N (K_edge d l)).symm e.1
          ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2) ∧
        (∀ k (hk : k + 1 < J.length), J[k + 1].1.val < J[k].1.val) ∧
        (∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) ∧
        (J = [] → forcedLinePos ex z (a + r) = forcedLinePos ex z a) ∧
        (∀ hne : J ≠ [],
          (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = forcedLinePos ex z (a + r) ∧
          (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 =
            forcedLinePos ex z a) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨[], by simp, by intro k hk; simp at hk, by intro k hk; simp at hk,
        fun _ => by simp, fun hne => absurd rfl hne⟩
    | succ r' ih =>
      intro hr
      obtain ⟨J, hJmem, hJdec, hJchain, hJnil, hJcons⟩ := ih (by omega)
      have hm_lt : a + r' < M_steps d l N := by omega
      let mf : Fin (M_steps d l N) := ⟨a + r', hm_lt⟩
      have hpos_step : forcedLinePos ex z (a + (r' + 1)) =
          forcedStep ex mf (forcedLinePos ex z (a + r')) := by
        rw [← add_assoc]
        unfold forcedLinePos
        dsimp only [cumForced]
        rw [dif_pos hm_lt]
        rfl
      by_cases hfix : forcedStep ex mf (forcedLinePos ex z (a + r')) = forcedLinePos ex z (a + r')
      · refine ⟨J, ?_, hJdec, hJchain, ?_, ?_⟩
        · intro e he
          have h := hJmem e he
          exact ⟨h.1, by omega, h.2.2⟩
        · intro hnil; rw [hpos_step, hfix]; exact hJnil hnil
        · intro hne; rw [hpos_step, hfix]; exact hJcons hne
      · have hact := forcedStep_apply_edgeApplies (T := T) (ω := ω) (ξ := ξ) mf
          (forcedLinePos ex z (a + r')) hfix
        let head_e : Fin (M_steps d l N) × X d l × X d l :=
          (mf, forcedLinePos ex z (a + (r' + 1)), forcedLinePos ex z (a + r'))
        refine ⟨head_e :: J, ?_, ?_, ?_, by simp, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | heJ
          · refine ⟨by dsimp only [head_e, mf]; omega, by dsimp only [head_e, mf]; omega, hact.1, ?_⟩
            dsimp only [head_e]
            rw [hpos_step]
            exact hact.2.1
          · have h := hJmem e heJ
            exact ⟨h.1, by omega, h.2.2⟩
        · intro k hk
          cases k with
          | zero =>
            have hJpos : 0 < J.length := by simpa using hk
            have hmem0 : J[0]'hJpos ∈ J := List.getElem_mem hJpos
            have hlt := (hJmem _ hmem0).2.1
            simpa [head_e, mf] using hlt
          | succ k' =>
            exact hJdec k' (by simpa using hk)
        · intro k hk
          cases k with
          | zero =>
            have hJpos : 0 < J.length := by simpa using hk
            have hJne : J ≠ [] := List.ne_nil_of_length_pos hJpos
            simpa [head_e] using (hJcons hJne).1.symm
          | succ k' =>
            exact hJchain k' (by simpa using hk)
        · intro _
          refine ⟨rfl, ?_⟩
          cases J with
          | nil =>
            simpa [head_e] using hJnil rfl
          | cons b bs =>
            have hJne : b :: bs ≠ [] := List.cons_ne_nil b bs
            have hlast := (hJcons hJne).2
            simpa [List.length_cons] using hlast
  have hres := hind (c - a) (by omega)
  rwa [Nat.add_sub_cancel' hac] at hres

lemma torusDist_le_of_edgeApplies_chain {d l N : ℕ}
    (J : List (Fin (M_steps d l N) × X d l × X d l))
    (hstep : ∀ e ∈ J, edgeApplies d l ((revProdEquiv N (K_edge d l)).symm e.1).2 e.2.1 e.2.2)
    (hchain : ∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1)
    {y0 y1 : X d l}
    (hnil : J = [] → y0 = y1)
    (hcons : ∀ hne : J ≠ [],
      (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = y0 ∧
      (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 = y1) :
    torusDist d (l + 3) y0 y1 ≤ J.length := by
  induction J generalizing y0 with
  | nil =>
    rw [hnil rfl, torusDist_self]
    exact Nat.zero_le _
  | cons a rest ih =>
    have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
    have h0 : a.2.1 = y0 := (hcons hne).1
    have h1 : torusDist d (l + 3) a.2.1 a.2.2 ≤ 1 := by
      have ha := hstep a List.mem_cons_self
      have he : ∀ (u : X d l) (j : Fin d), torusDist d (l + 3) u (u + eVecT d (l + 3) j) ≤ 1 := by
        intro u j
        unfold torusDist; rw [Finset.sup_le_iff]; intro i _
        by_cases hij : i = j
        · subst hij
          rw [show u i - (u + eVecT d (l + 3) i) i = -1 by simp [eVecT], zmodDist_neg]
          simpa using zmodDist_natCast_le (l + 3) 1
        · rw [show u i - (u + eVecT d (l + 3) j) i = 0 by simp [eVecT, hij], zmodDist_zero]
          exact Nat.zero_le 1
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact he _ _
      · rw [h1, h2, torusDist_comm]; exact he _ _
    cases rest with
    | nil =>
      have hl := (hcons hne).2
      dsimp only [List.length_singleton, Nat.sub_self] at hl
      rw [← h0, ← hl]
      exact h1
    | cons b bs =>
      have hmid : a.2.2 = b.2.1 := hchain 0 (by simp)
      have hrest : torusDist d (l + 3) b.2.1 y1 ≤ (b :: bs).length := by
        apply ih (fun e he => hstep e (List.mem_cons_of_mem a he))
          (fun k hk => hchain (k + 1) (by simpa using hk))
          (fun h => absurd h (List.cons_ne_nil b bs))
        intro _
        refine ⟨rfl, ?_⟩
        simpa [List.length_cons] using (hcons hne).2
      have htri := torusDist_triangle d (l + 3) a.2.1 a.2.2 y1
      rw [h0, hmid] at htri h1
      simp only [List.length_cons] at hrest ⊢
      omega

/-- Key §15.2 forced-line locality lemma: if the exit block `z_exit = blockOf y₀` is NOT a
Type-2 dirty block at `uDirty hN u`, then the cyclic forced line passing through `(m₀, y₀)` has
fewer than `b` jumps between `m₀` and `u * K`, so `torusDist y₀ y_u < b` and
`torusDist z_exit (blockOf y_u) ≤ 2`! -/
theorem cyclicLinePos_dist_lt_b_of_not_dirtyType2 {d l N b : ℕ}
    (hb : 1 ≤ b) (hN : 1 ≤ N) (hL : b ≤ l + 3)
    (x : X d l) (ω : SwitchCfg d l N) (ξ : SoftCfg d l)
    (u : Fin N) (z0 : H0 (extractExposure d l N {x} ω ξ))
    (m₀ : ℕ) (hm₀ : m₀ ≤ M_steps d l N)
    (hnot2 : ¬ isDirtyType2 d l N b ω (uDirty hN u)
      (blockOf d l b (cyclicLinePos (extractExposure d l N {x} ω ξ)
        (extractExposure_valid d l N {x} ω ξ) u z0 m₀))) :
    let ex := extractExposure d l N {x} ω ξ
    let hval := extractExposure_valid d l N {x} ω ξ
    let y₀ := cyclicLinePos ex hval u z0 m₀
    let y_u := forcedLinePos ex z0 (u.val * K_edge d l)
    torusDist d (l + 3) y₀ y_u < b ∧
    torusDist d ((l + 3) / b) (blockOf d l b y₀) (blockOf d l b y_u) ≤ 2 := by
  intro ex hval y₀ y_u
  have hK_le : u.val * K_edge d l ≤ M_steps d l N := Nat.mul_le_mul_right (K_edge d l) u.isLt.le
  -- Construct a single backward jump list `J` from `y₀` to `y_u` with monotone `backCircIdx` and injective steps!
  have hex_J : ∃ J : List (Fin (M_steps d l N) × X d l × X d l),
      (∀ e ∈ J,
        let pr := (revProdEquiv N (K_edge d l)).symm e.1
        ω pr.1 pr.2 = true ∧ edgeApplies d l pr.2 e.2.1 e.2.2) ∧
      (∀ k (hk : k + 1 < J.length),
        (backCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k].1).1.rev).val ≤
          (backCircIdx u ((revProdEquiv N (K_edge d l)).symm J[k + 1].1).1.rev).val) ∧
      (J.map Prod.fst).Nodup ∧
      (∀ k (hk : k + 1 < J.length), J[k].2.2 = J[k + 1].2.1) ∧
      (J = [] → y₀ = y_u) ∧
      (∀ hne : J ≠ [],
        (J[0]'(List.length_pos_of_ne_nil hne)).2.1 = y₀ ∧
        (J[J.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).2.2 = y_u) := by
    by_cases hum : u.val * K_edge d l ≤ m₀
    · obtain ⟨J, hJmem, hJdec, hJchain, hJnil, hJcons⟩ :=
        forcedLine_backward_jumpList {x} ω ξ z0 (u.val * K_edge d l) m₀ hum hm₀
      have hy0_eq : y₀ = forcedLinePos ex z0 m₀ := by
        dsimp only [y₀, cyclicLinePos, forcedLinePos]; rw [if_pos hum]
      have hnodup : (J.map Prod.fst).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at heq
        have hlt_strict : ∀ a b : ℕ, (hab : a < b) → (hb : b < J.length) →
            (J[b]'hb).1.val < (J[a]'(lt_trans hab hb)).1.val := by
          intro a b hab
          induction b with
          | zero => omega
          | succ b' ih =>
            intro hb'
            by_cases hab' : a = b'
            · subst hab'; exact hJdec a hb'
            · exact lt_trans (hJdec b' hb') (ih (by omega) (by omega))
        apply Fin.ext
        rcases lt_trichotomy i j with hij | rfl | hji
        · exfalso; have := hlt_strict i j hij hj; rw [heq] at this; exact lt_irrefl _ this
        · rfl
        · exfalso; have := hlt_strict j i hji hi; rw [heq] at this; exact lt_irrefl _ this
      refine ⟨J, fun e he => (hJmem e he).2.2, ?_, hnodup, hJchain,
        fun h => by rw [hy0_eq]; exact hJnil h,
        fun h => by rw [hy0_eq]; exact hJcons h⟩
      intro k hk
      have h1 := (hJmem (J[k]'(by omega)) (List.getElem_mem _)).1
      have h2 := (hJmem (J[k + 1]'hk) (List.getElem_mem _)).1
      have hdec := hJdec k hk
      have hd1 := (step_slice_eq_div (J[k]'(by omega)).1).2
      have hd2 := (step_slice_eq_div (J[k + 1]'hk).1).2
      set t1 := ((revProdEquiv N (K_edge d l)).symm (J[k]'(by omega)).1).1.rev
      set t2 := ((revProdEquiv N (K_edge d l)).symm (J[k + 1]'hk).1).1.rev
      have hK_pos : 0 < K_edge d l := by
        by_contra h0; push Not at h0
        have hK0 : K_edge d l = 0 := by omega
        have := (J[k + 1]'hk).1.isLt; simp [M_steps, hK0] at this
      have ht1_ge : u.val ≤ t1.val := by
        rw [hd1]; exact (Nat.le_div_iff_mul_le hK_pos).mpr h1
      have ht2_ge : u.val ≤ t2.val := by
        rw [hd2]; exact (Nat.le_div_iff_mul_le hK_pos).mpr h2
      have ht2_le_t1 : t2.val ≤ t1.val := by
        rw [hd1, hd2]; exact Nat.div_le_div_right hdec.le
      unfold backCircIdx
      rw [dif_neg (by omega), dif_neg (by omega)]
      dsimp only
      have := t1.isLt; have := t2.isLt
      omega
    · push Not at hum
      let z1 : H0 ex := gFinal ex hval z0
      have hy0_eq : y₀ = forcedLinePos ex z1 m₀ := by
        dsimp only [y₀, cyclicLinePos, forcedLinePos, z1]; rw [if_neg (not_le.mpr hum)]
      have hseam : forcedLinePos ex z1 0 = forcedLinePos ex z0 (M_steps d l N) := by
        simp [forcedLinePos, cumForced, z1, gFinal]
      obtain ⟨J1, hJ1mem, hJ1dec, hJ1chain, hJ1nil, hJ1cons⟩ :=
        forcedLine_backward_jumpList {x} ω ξ z1 0 m₀ (Nat.zero_le m₀) hm₀
      obtain ⟨J2, hJ2mem, hJ2dec, hJ2chain, hJ2nil, hJ2cons⟩ :=
        forcedLine_backward_jumpList {x} ω ξ z0 (u.val * K_edge d l) (M_steps d l N) hK_le le_rfl
      have hnodup_dec : ∀ (L : List (Fin (M_steps d l N) × X d l × X d l)),
          (∀ k (hk : k + 1 < L.length), L[k + 1].1.val < L[k].1.val) → (L.map Prod.fst).Nodup := by
        intro L hLdec
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at heq
        have hlt_strict : ∀ a b : ℕ, (hab : a < b) → (hb : b < L.length) →
            (L[b]'hb).1.val < (L[a]'(lt_trans hab hb)).1.val := by
          intro a b hab
          induction b with
          | zero => omega
          | succ b' ih =>
            intro hb'
            by_cases hab' : a = b'
            · subst hab'; exact hLdec a hb'
            · exact lt_trans (hLdec b' hb') (ih (by omega) (by omega))
        apply Fin.ext
        rcases lt_trichotomy i j with hij | rfl | hji
        · exfalso; have := hlt_strict i j hij hj; rw [heq] at this; exact lt_irrefl _ this
        · rfl
        · exfalso; have := hlt_strict j i hji hi; rw [heq] at this; exact lt_irrefl _ this
      have hnodup_app : ((J1 ++ J2).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hnodup_dec J1 hJ1dec, hnodup_dec J2 hJ2dec, ?_⟩
        intro a ha b hb heq
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp ha
        obtain ⟨e2, he2, rfl⟩ := List.mem_map.mp hb
        have h1 := (hJ1mem e1 he1).2.1
        have h2 := (hJ2mem e2 he2).1
        rw [heq] at h1; omega
      refine ⟨J1 ++ J2, ?_, ?_, hnodup_app, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact (hJ1mem e h1).2.2
        · exact (hJ2mem e h2).2.2
      · intro k hk
        simp only [List.length_append] at hk
        have hK_pos : 0 < K_edge d l := by
          by_contra h0; push Not at h0
          have hK0 : K_edge d l = 0 := by omega
          have := ((J1 ++ J2)[k + 1]'(by simpa using hk)).1.isLt; simp [M_steps, hK0] at this
        have hJ1_lt_u : ∀ e ∈ J1, ((revProdEquiv N (K_edge d l)).symm e.1).1.rev.val < u.val := by
          intro e he
          rw [(step_slice_eq_div e.1).2]
          exact Nat.div_lt_of_lt_mul (lt_trans (hJ1mem e he).2.1 (by rwa [mul_comm]))
        have hJ2_ge_u : ∀ e ∈ J2, u.val ≤ ((revProdEquiv N (K_edge d l)).symm e.1).1.rev.val := by
          intro e he
          rw [(step_slice_eq_div e.1).2]
          exact (Nat.le_div_iff_mul_le hK_pos).mpr (hJ2mem e he).1
        by_cases hk1 : k + 1 < J1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
          have ht1 := hJ1_lt_u (J1[k]'(by omega)) (List.getElem_mem _)
          have ht2 := hJ1_lt_u (J1[k + 1]'hk1) (List.getElem_mem _)
          have hdec := hJ1dec k hk1
          have hdiv : ((revProdEquiv N (K_edge d l)).symm (J1[k + 1]'hk1).1).1.rev.val ≤
              ((revProdEquiv N (K_edge d l)).symm (J1[k]'(by omega)).1).1.rev.val := by
            rw [(step_slice_eq_div _).2, (step_slice_eq_div _).2]
            exact Nat.div_le_div_right hdec.le
          simp only [backCircIdx, ht1, ht2, ↓reduceDIte]; omega
        · by_cases hk2 : k < J1.length
          · rw [List.getElem_append_left hk2, List.getElem_append_right (by omega)]
            have hlt2 : k + 1 - J1.length < J2.length := by omega
            have ht1 := hJ1_lt_u _ (List.getElem_mem hk2)
            have ht2 := hJ2_ge_u _ (List.getElem_mem hlt2)
            unfold backCircIdx; rw [dif_pos ht1, dif_neg (by omega)]; dsimp only; omega
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hlt1 : k - J1.length < J2.length := by omega
            have hlt2 : k + 1 - J1.length < J2.length := by omega
            have hidx : k + 1 - J1.length = (k - J1.length) + 1 := by omega
            have ht1 := hJ2_ge_u _ (List.getElem_mem hlt1)
            have ht2 := hJ2_ge_u _ (List.getElem_mem hlt2)
            have hdec : (J2[k + 1 - J1.length]'hlt2).1.val < (J2[k - J1.length]'hlt1).1.val := by
              simpa [hidx] using hJ2dec (k - J1.length) (by omega)
            have hdiv : ((revProdEquiv N (K_edge d l)).symm (J2[k + 1 - J1.length]'hlt2).1).1.rev.val ≤
                ((revProdEquiv N (K_edge d l)).symm (J2[k - J1.length]'hlt1).1).1.rev.val := by
              rw [(step_slice_eq_div _).2, (step_slice_eq_div _).2]
              exact Nat.div_le_div_right hdec.le
            unfold backCircIdx; rw [dif_neg (by omega), dif_neg (by omega)]; dsimp only
            have := ((revProdEquiv N (K_edge d l)).symm (J2[k - J1.length]'hlt1).1).1.rev.isLt
            have := ((revProdEquiv N (K_edge d l)).symm (J2[k + 1 - J1.length]'hlt2).1).1.rev.isLt
            omega
      · intro k hk
        simp only [List.length_append] at hk
        by_cases hk1 : k + 1 < J1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
          exact hJ1chain k hk1
        · by_cases hk2 : k < J1.length
          · rw [List.getElem_append_left hk2, List.getElem_append_right (by omega)]
            have hJ1ne : J1 ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hJ2ne : J2 ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hkeq : k = J1.length - 1 := by omega
            have hz0 : k + 1 - J1.length = 0 := by omega
            have hl1 : (J1[k]'hk2).2.2 = forcedLinePos ex z1 0 := by
              simpa [hkeq] using (hJ1cons hJ1ne).2
            have hh2 : (J2[k + 1 - J1.length]'(by omega)).2.1 = forcedLinePos ex z0 (M_steps d l N) := by
              simpa [hz0] using (hJ2cons hJ2ne).1
            rw [hl1, hh2, hseam]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hidx : k + 1 - J1.length = (k - J1.length) + 1 := by omega
            simpa [hidx] using hJ2chain (k - J1.length) (by omega)
      · intro hnil
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hnil
        rw [hy0_eq, hJ1nil h1, hseam, hJ2nil h2]
      · intro hne
        constructor
        · by_cases h1 : J1 = []
          · subst h1
            have h2ne : J2 ≠ [] := by simpa using hne
            simp only [List.nil_append]
            rw [hy0_eq, hJ1nil rfl, hseam]
            exact (hJ2cons h2ne).1
          · have h1pos : 0 < J1.length := List.length_pos_of_ne_nil h1
            rw [List.getElem_append_left h1pos, hy0_eq]
            exact (hJ1cons h1).1
        · by_cases h2 : J2 = []
          · subst h2
            have h1ne : J1 ≠ [] := by simpa using hne
            simp only [List.append_nil]
            rw [(hJ1cons h1ne).2, hseam, hJ2nil rfl]
          · have h2pos : 0 < J2.length := List.length_pos_of_ne_nil h2
            have hidx : (J1 ++ J2).length - 1 = J1.length + (J2.length - 1) := by
              simp only [List.length_append]; omega
            have hge : J1.length ≤ (J1 ++ J2).length - 1 := by omega
            rw [List.getElem_append_right hge]
            have hsub : J1.length + J2.length - 1 - J1.length = J2.length - 1 := by omega
            simpa [List.length_append, hsub] using (hJ2cons h2).2
  obtain ⟨J, hJact, hJmono, hJnodup, hJchain, hJnil, hJcons⟩ := hex_J
  -- Show `J.length < b` by contradicting `hnot2` if `b ≤ J.length`!
  have hJlen : J.length < b := by
    by_contra hge; push Not at hge
    apply hnot2
    refine ⟨true, y₀, by simp only [fineBlock, mem_filter, mem_univ, true_and]; rfl, ?_⟩
    have hJne : J ≠ [] := List.ne_nil_of_length_pos (by omega)
    let v : Fin (b + 1) → X d l := fun k =>
      if hk : k.val < b then (J[k.val]'(by omega)).2.1
      else (J[b - 1]'(by omega)).2.2
    let s : Fin b → Fin N := fun k =>
      backCircIdx u ((revProdEquiv N (K_edge d l)).symm (J[k.val]'(by omega)).1).1.rev
    let e : Fin b → Fin (d * V d l) := fun k =>
      ((revProdEquiv N (K_edge d l)).symm (J[k.val]'(by omega)).1).2
    refine ⟨v, s, e, ?_, ?_, ?_, ?_⟩
    · simp only [v, Fin.val_zero, show (0 : ℕ) < b by omega, ↓reduceDIte]
      exact (hJcons hJne).1
    · intro k1 k2 hk12
      have hk12' : k1.val ≤ k2.val := hk12
      change (s k1).val ≤ (s k2).val
      have hind_le : ∀ (r : ℕ) (hr : k1.val + r < b),
          (s k1).val ≤ (backCircIdx u ((revProdEquiv N (K_edge d l)).symm (J[k1.val + r]'(by omega)).1).1.rev).val := by
        intro r; induction r with
        | zero => intro _; simp [s]
        | succ r' ih =>
          intro hr'
          have h1 := ih (by omega)
          have h2 := hJmono (k1.val + r') (by omega)
          exact le_trans h1 (by simpa [Nat.add_assoc] using h2)
      have hk2_lt := k2.isLt
      have hres := hind_le (k2.val - k1.val) (by omega)
      have hsub : k1.val + (k2.val - k1.val) = k2.val := Nat.add_sub_cancel' hk12'
      simpa [s, hsub] using hres
    · intro k1 k2 heq
      have hpair := Prod.mk.inj heq
      have hs_eq : s k1 = s k2 := hpair.1
      have he_eq : e k1 = e k2 := hpair.2
      have ht_eq : ((revProdEquiv N (K_edge d l)).symm (J[k1.val]'(by omega)).1).1 =
          ((revProdEquiv N (K_edge d l)).symm (J[k2.val]'(by omega)).1).1 := by
        have hc1 := circSlice_uDirty_backCircIdx hN u
          ((revProdEquiv N (K_edge d l)).symm (J[k1.val]'(by omega)).1).1.rev
        have hc2 := circSlice_uDirty_backCircIdx hN u
          ((revProdEquiv N (K_edge d l)).symm (J[k2.val]'(by omega)).1).1.rev
        rw [Fin.rev_rev] at hc1 hc2
        rw [← hc1, ← hc2]
        exact congrArg (circSlice N true (uDirty hN u)) hs_eq
      have hm_eq : (J[k1.val]'(by omega)).1 = (J[k2.val]'(by omega)).1 := by
        apply (revProdEquiv N (K_edge d l)).symm.injective
        exact Prod.ext ht_eq he_eq
      have hmap_eq : (J.map Prod.fst)[k1.val]'(by simp; omega) =
          (J.map Prod.fst)[k2.val]'(by simp; omega) := by
        simpa using hm_eq
      have hidx := (List.nodup_iff_injective_getElem.mp hJnodup)
        (a₁ := ⟨k1.val, by simp; omega⟩) (a₂ := ⟨k2.val, by simp; omega⟩) hmap_eq
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · intro k
      have hk_act := hJact (J[k.val]'(by omega)) (List.getElem_mem _)
      have hcirc : circSlice N true (uDirty hN u) (s k) =
          ((revProdEquiv N (K_edge d l)).symm (J[k.val]'(by omega)).1).1 := by
        have h := circSlice_uDirty_backCircIdx hN u
          ((revProdEquiv N (K_edge d l)).symm (J[k.val]'(by omega)).1).1.rev
        simpa [s] using h
      refine ⟨by rw [hcirc]; exact hk_act.1, ?_⟩
      have hsrc : v k.castSucc = (J[k.val]'(by omega)).2.1 := by
        simp [v, k.isLt]
      have hdst : v k.succ = (J[k.val]'(by omega)).2.2 := by
        simp only [v, Fin.val_succ]
        by_cases hlt : k.val + 1 < b
        · rw [dif_pos hlt]
          exact (hJchain k.val (by omega)).symm
        · rw [dif_neg hlt]
          have hkeq : b - 1 = k.val := by omega
          simp only [hkeq]
      rw [hsrc, hdst]
      exact hk_act.2
  have hdist_fine : torusDist d (l + 3) y₀ y_u < b :=
    lt_of_le_of_lt (torusDist_le_of_edgeApplies_chain J (fun e he => (hJact e he).2) hJchain hJnil hJcons) hJlen
  refine ⟨hdist_fine, ?_⟩
  have hcf := coarse_dist_le_fine_dist hb hL y₀ y_u
  have hlt3 : b * torusDist d ((l + 3) / b) (blockOf d l b y₀) (blockOf d l b y_u) < b * 3 := by omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt3)

end ForcedLineWalkBound

section DeterministicAssignment

lemma holeDirichlet_eq_fineHoleDirichlet {d l N : ℕ} (ex : Exposure d l N) (m : ℕ) (w : X d l → ℝ) :
    holeDirichlet ex m w = fineHoleDirichlet d l (expBlocked ex m) w := by
  unfold holeDirichlet fineHoleDirichlet
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro j _
  have hp : (edgePair d l (x, j)).1 = x ∧ (edgePair d l (x, j)).2 = x + eVecT d (l + 3) j := by
    refine ⟨rfl, ?_⟩; funext i; simp [edgePair, eVecT]
  simp only [hp.1, hp.2, mem_expHoles_iff]

/-- Sum of local block Dirichlet energies over all coarse blocks `z` is at most `5 ^ d` times
the global fine hole Dirichlet energy! -/
lemma sum_fineHoleDirichletLocal_le {d l b : ℕ} (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b)
    (hL : 200 * b ≤ l + 3) [NeZero ((l + 3) / b)]
    (B_u : Finset (X d l)) (w_u : X d l → ℝ) :
    ∑ z : TPt d ((l + 3) / b), fineHoleDirichletLocal d l b z B_u w_u ≤
      (5 : ℝ) ^ d * fineHoleDirichlet d l B_u w_u := by
  let m := (l + 3) / b
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hLb : b ≤ l + 3 := by omega
  have hMb : LatticeNash.M_star d + 2 < b := by unfold LatticeNash.M_star at hbM ⊢; omega
  let near (z : TPt d m) (x : X d l) : Prop :=
    ∃ p ∈ fineBlock d l b z, torusDist d (l + 3) p x ≤ LatticeNash.M_star d + 2
  letI : ∀ z, DecidablePred (near z) := fun _ _ => Classical.dec _
  let g (x : X d l) : ℝ :=
    ∑ j : Fin d, if x ∉ B_u ∧ x + eVecT d (l + 3) j ∉ B_u then (w_u x - w_u (x + eVecT d (l + 3) j)) ^ 2 else 0
  have hg_nn : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hrew : (∑ z : TPt d m, fineHoleDirichletLocal d l b z B_u w_u) =
      ∑ x : X d l, ((univ.filter (fun z : TPt d m => near z x)).card : ℝ) * g x := by
    have h1 : ∀ z : TPt d m, fineHoleDirichletLocal d l b z B_u w_u =
        ∑ x : X d l, if near z x then g x else 0 := by
      intro z; unfold fineHoleDirichletLocal; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [mem_filter, mem_univ, true_and, near]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hrew]
  calc ∑ x : X d l, ((univ.filter (fun z : TPt d m => near z x)).card : ℝ) * g x
      ≤ ∑ x : X d l, (5 : ℝ) ^ d * g x := by
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_right _ (hg_nn x)
        have hsub : univ.filter (fun z : TPt d m => near z x) ⊆
            univ.filter (fun z : TPt d m => torusDist d m z (blockOf d l b x) ≤ 2) := by
          intro z hz
          obtain ⟨p, hp, hpx⟩ := (mem_filter.mp hz).2
          have hcf := coarse_dist_le_fine_dist hb1 hLb p x
          rw [(mem_filter.mp hp).2] at hcf
          have hlt3 : b * torusDist d m z (blockOf d l b x) < b * 3 := by nlinarith
          exact mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt3)⟩
        have hcard : (univ.filter (fun z : TPt d m => near z x)).card ≤ 5 ^ d :=
          (card_le_card hsub).trans (by simpa using card_torusBall_le d m (blockOf d l b x) 2)
        exact_mod_cast hcard
    _ = (5 : ℝ) ^ d * fineHoleDirichlet d l B_u w_u := by
        rw [← Finset.mul_sum]; rfl

/-- Constant bounding the number of exceptional coarse marks at level `h` (`|E_marks| ≤ C_exc / h`). -/
noncomputable def C_exc (d b : ℕ) (β : ℝ) : ℝ :=
  3 + 256 * (d : ℝ) * β + 320 * (5 : ℝ) ^ d * C_blk d b / β

lemma C_exc_pos {d b : ℕ} {β : ℝ} (hd : 1 ≤ d) (hβ : 0 < β) : 0 < C_exc d b β := by
  unfold C_exc; have := C_blk_pos hd b; positivity

/-- Scale-10 truncated potential `w_u' = (1/10) * min (singlePinV u) h` whose Dirichlet energy
matches `CoarseCapacity.coarse_density_bound_Q12` at threshold `h / 10`. -/
noncomputable def scaledTruncV {d l N : ℕ} (x : X d l) (p q h : ℝ) (u : Fin N)
    (cfg : SwitchCfg d l N × SoftCfg d l) (y : X d l) : ℝ :=
  let ex := extractExposure d l N {x} cfg.1 cfg.2
  (1 / 10 : ℝ) * min (singlePinV x ex (extractExposure_valid d l N {x} cfg.1 cfg.2) p q (u.val * K_edge d l) y) h

lemma scaledTruncV_bounds {d l N : ℕ} (x : X d l) {p q h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hh0 : 0 ≤ h)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) :
    (∀ y : X d l, 0 ≤ scaledTruncV x p q h u cfg y ∧ scaledTruncV x p q h u cfg y ≤ h / 10) ∧
    (∑ y : X d l, scaledTruncV x p q h u cfg y ≤ 1 / q) := by
  set ex := extractExposure d l N {x} cfg.1 cfg.2
  set hval := extractExposure_valid d l N {x} cfg.1 cfg.2
  have hspec := singlePinF_spec x ex hval hp0 hp1 hq0 hq1
  have hv_nn : ∀ y : X d l, 0 ≤ singlePinV x ex hval p q (u.val * K_edge d l) y := fun y =>
    (physTrajBwd_bounds ex hval hp0 hp1 _ 1 zero_le_one
      (fun z => ⟨mul_nonneg (by linarith) (hspec.1 z).1, mul_le_one₀ (by linarith) (hspec.1 z).1 (hspec.1 z).2⟩)
      _ y).1
  constructor
  · intro y
    unfold scaledTruncV
    constructor
    · exact mul_nonneg (by norm_num) (le_min (hv_nn y) hh0)
    · have hle : min (singlePinV x ex hval p q (u.val * K_edge d l) y) h ≤ h := min_le_right _ _
      linarith
  · have hsum_v := singlePinV_sum_le x ex hval hp0 hp1 hq0 hq1 (u.val * K_edge d l)
    calc ∑ y : X d l, scaledTruncV x p q h u cfg y
        = (1 / 10 : ℝ) * ∑ y : X d l, min (singlePinV x ex hval p q (u.val * K_edge d l) y) h := by
          unfold scaledTruncV; rw [← Finset.mul_sum]
      _ ≤ (1 / 10 : ℝ) * ∑ y : X d l, singlePinV x ex hval p q (u.val * K_edge d l) y := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum fun y _ => min_le_left _ _
      _ ≤ (1 / 10 : ℝ) * (1 / q) := mul_le_mul_of_nonneg_left hsum_v (by norm_num)
      _ ≤ 1 / q := by
          have hqinv : 0 ≤ 1 / q := by positivity
          linarith

lemma fineHoleDirichlet_scaledTruncV_le {d l N : ℕ} (x : X d l) {p q h β : ℝ}
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l)
    (hdir : holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
      (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
        (extractExposure_valid d l N {x} cfg.1 cfg.2) p q (u.val * K_edge d l) y) h) ≤ 20 * h / β) :
    fineHoleDirichlet d l (expBlocked (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l))
      (scaledTruncV x p q h u cfg) ≤ 2 * (h / 10) / β := by
  set ex := extractExposure d l N {x} cfg.1 cfg.2
  set hval := extractExposure_valid d l N {x} cfg.1 cfg.2
  set w := fun y => min (singlePinV x ex hval p q (u.val * K_edge d l) y) h
  have hscale : fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (scaledTruncV x p q h u cfg) =
      (1 / 100 : ℝ) * fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) w := by
    unfold fineHoleDirichlet
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs
    · unfold scaledTruncV; dsimp only [w, ex, hval]; ring
    · ring
  rw [hscale, ← holeDirichlet_eq_fineHoleDirichlet]
  calc (1 / 100 : ℝ) * holeDirichlet ex (u.val * K_edge d l) w
      ≤ (1 / 100 : ℝ) * (20 * h / β) := mul_le_mul_of_nonneg_left hdir (by norm_num)
    _ = 2 * (h / 10) / β := by ring

open Classical in
/-- §15.2 Deterministic High-Potential Assignment Theorem:
On `goodGeom`, when `numActiveForced ex ≤ N` and `u` is a usable quiet slice
(`holeDirichlet ex (u * K) w_u ≤ 20 * h / β`), there exists a set `E_marks` of at most
`C_exc d b β / h` exceptional coarse blocks such that every fine vertex `i ∈ H0 ex` with
`i ≠ x` and `2 * h < singlePinF i` has a mark `z_m ∈ S_hi ∪ E_marks` satisfying
`torusDist (blockOf i) z_m ≤ min (radiusR (blockOf i)) (radiusR z_m)`! -/
theorem highPotential_assignment_Q15_2 {d l N b : ℕ} [NeZero ((l + 3) / b)] {β q h : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (hN : 1 ≤ N) (hp_le : β / (N : ℝ) ≤ 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (x : X d l) (u : Fin N)
    (G : (SwitchCfg d l N × SoftCfg d l) → Prop)
    (cfg : SwitchCfg d l N × SoftCfg d l)
    (hgood : goodGeom d l N b Prod.fst (uDirty hN u)
      (fun c => expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)) G cfg)
    (hforced : numActiveForced (extractExposure d l N {x} cfg.1 cfg.2) ≤ N)
    (hdir : holeDirichlet (extractExposure d l N {x} cfg.1 cfg.2) (u.val * K_edge d l)
      (fun y => min (singlePinV x (extractExposure d l N {x} cfg.1 cfg.2)
        (extractExposure_valid d l N {x} cfg.1 cfg.2) (β / (N : ℝ)) q (u.val * K_edge d l) y) h) ≤
      20 * h / β) :
    let m := (l + 3) / b
    let ex := extractExposure d l N {x} cfg.1 cfg.2
    let hval := extractExposure_valid d l N {x} cfg.1 cfg.2
    let p := β / (N : ℝ)
    let B_fn := fun c : SwitchCfg d l N × SoftCfg d l =>
      expBlocked (extractExposure d l N {x} c.1 c.2) (u.val * K_edge d l)
    let rad := radiusR d l N b Prod.fst (uDirty hN u) B_fn G cfg
    let W' := coarseExt d l N b (by omega) Prod.fst (uDirty hN u) B_fn G (scaledTruncV x p q h u) cfg
    let S_hi : Finset (TPt d m) := univ.filter (fun z : TPt d m => (h / 10) / 4 ≤ W' z)
    ∃ E_marks : Finset (TPt d m),
      (E_marks.card : ℝ) ≤ C_exc d b β / h ∧
      ∀ (i : X d l) (hi : i ∈ expHoles ex 0), i ≠ x →
        2 * h < singlePinF x ex hval p q ⟨i, hi⟩ →
        ∃ z_m ∈ S_hi ∪ E_marks,
          torusDist d m (blockOf d l b i) z_m ≤ rad (blockOf d l b i) ∧
          torusDist d m (blockOf d l b i) z_m ≤ rad z_m := by
  intro m ex hval p B_fn rad W' S_hi
  have hb1 : 1 ≤ b := by unfold LatticeNash.M_star at hbM; omega
  have hLb : b ≤ l + 3 := by omega
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp0 : 0 < p := div_pos (by linarith) hNpos
  have hNp : (N : ℝ) * p = β := mul_div_cancel₀ β hNpos.ne'
  set B_u : Finset (X d l) := B_fn cfg
  set D : Finset (TPt d m) := dirtySet d l N b cfg.1 (uDirty hN u) B_u
  set U : Finset (TPt d m) := U_thick d m D
  set w_u : X d l → ℝ := fun y => min (singlePinV x ex hval p q (u.val * K_edge d l) y) h
  have hrad_eq : ∀ z : TPt d m, rad z = coarseRadius d m D z := fun z => by
    dsimp only [rad, radiusR]; rw [if_pos hgood]
  -- Define the three parts of `E_marks`: `{blockOf x}`, exceptional forced lines at `2 * h`, and oscillating clean blocks!
  let excLines : Finset (H0 ex) := univ.filter (fun z0 : H0 ex =>
    z0.1 = x ∨ (gFinal ex hval z0).1 = x ∨
    (singlePinV x ex hval p q (u.val * K_edge d l) (forcedLinePos ex z0 (u.val * K_edge d l)) < (2 * h) / 4 ∧
     ∃ s ≤ M_steps d l N, 2 * h ≤ singlePinV x ex hval p q s (cyclicLinePos ex hval u z0 s)))
  let S_exc : Finset (TPt d m) :=
    excLines.image (fun z0 => blockOf d l b (forcedLinePos ex z0 (u.val * K_edge d l)))
  let S_osc : Finset (TPt d m) :=
    univ.filter (fun z : TPt d m =>
      ¬ isDirtyType1 d l b B_u z ∧ h ^ 2 / 16 ≤ C_blk d b * fineHoleDirichletLocal d l b z B_u w_u)
  let E_marks : Finset (TPt d m) := insert (blockOf d l b x) (S_exc ∪ S_osc)
  -- Bound `E_marks.card`!
  have hcard_exc : (S_exc.card : ℝ) ≤ 256 * (d : ℝ) * β / h + 2 := by
    have h1 := card_exceptionalLines_le x ex hval hp0.le hp_le hq0 hq1 (by linarith : 0 < 2 * h)
      (by linarith : 2 * h ≤ 1 / 2) hforced u
    have h2 : (S_exc.card : ℝ) ≤ (excLines.card : ℝ) := by exact_mod_cast card_image_le
    have h3 : 512 * (d : ℝ) * ((N : ℝ) * p) / (2 * h) + 2 = 256 * (d : ℝ) * β / h + 2 := by
      rw [hNp]; ring
    linarith
  have hcard_osc : (S_osc.card : ℝ) ≤ 320 * (5 : ℝ) ^ d * C_blk d b / (β * h) := by
    have hsum_loc := sum_fineHoleDirichletLocal_le hd hbM hL B_u w_u
    have hdir_fine : fineHoleDirichlet d l B_u w_u ≤ 20 * h / β := by
      rw [← holeDirichlet_eq_fineHoleDirichlet]; exact hdir
    have hCpos : 0 < C_blk d b := C_blk_pos (by omega) b
    have hmarkov : (S_osc.card : ℝ) * (h ^ 2 / 16) ≤ C_blk d b * ((5 : ℝ) ^ d * (20 * h / β)) := by
      calc (S_osc.card : ℝ) * (h ^ 2 / 16)
          = ∑ _z ∈ S_osc, (h ^ 2 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S_osc, C_blk d b * fineHoleDirichletLocal d l b z B_u w_u :=
            Finset.sum_le_sum fun z hz => (mem_filter.mp hz).2.2
        _ = C_blk d b * ∑ z ∈ S_osc, fineHoleDirichletLocal d l b z B_u w_u := (Finset.mul_sum _ _ _).symm
        _ ≤ C_blk d b * ∑ z : TPt d m, fineHoleDirichletLocal d l b z B_u w_u := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact Finset.sum_le_univ_sum_of_nonneg fun z => by
              unfold fineHoleDirichletLocal
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ ≤ C_blk d b * ((5 : ℝ) ^ d * fineHoleDirichlet d l B_u w_u) :=
            mul_le_mul_of_nonneg_left hsum_loc hCpos.le
        _ ≤ C_blk d b * ((5 : ℝ) ^ d * (20 * h / β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir_fine (by positivity)) hCpos.le
    rw [le_div_iff₀ (by positivity : 0 < β * h)]
    have hβpos : 0 < β := by linarith
    have hsimp : C_blk d b * ((5 : ℝ) ^ d * (20 * h / β)) * (16 * β) =
        320 * (5 : ℝ) ^ d * C_blk d b * h := by
      field_simp [hβpos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right hmarkov (by positivity : (0 : ℝ) ≤ 16 * β)
    rw [hsimp] at hmul
    have hL_eq : (S_osc.card : ℝ) * (h ^ 2 / 16) * (16 * β) = ((S_osc.card : ℝ) * (β * h)) * h := by ring
    rw [hL_eq] at hmul
    exact le_of_mul_le_mul_right hmul hh0
  have hE_card : (E_marks.card : ℝ) ≤ C_exc d b β / h := by
    have hnat : E_marks.card ≤ 1 + S_exc.card + S_osc.card := by
      have h1 : E_marks.card ≤ (S_exc ∪ S_osc).card + 1 := card_insert_le _ _
      have h2 : (S_exc ∪ S_osc).card ≤ S_exc.card + S_osc.card := card_union_le _ _
      omega
    have hcast : (E_marks.card : ℝ) ≤ 1 + (S_exc.card : ℝ) + (S_osc.card : ℝ) := by exact_mod_cast hnat
    have h3_le : (3 : ℝ) ≤ 3 / h := by rw [le_div_iff₀ hh0]; linarith
    have hdiv_eq : 320 * (5 : ℝ) ^ d * C_blk d b / (β * h) = (320 * (5 : ℝ) ^ d * C_blk d b / β) / h := by
      rw [div_div]
    unfold C_exc
    rw [add_div, add_div, ← hdiv_eq]
    linarith
  refine ⟨E_marks, hE_card, ?_⟩
  intro i hi hix hfi
  have hreach := exists_highPotential_path x ex hval hp0.le (by linarith) hq0 (by linarith)
    (by linarith : 0 < 2 * h) hi hix hfi
  obtain ⟨L, hLhead, hLlast, hLall, hLstep⟩ := highReach_to_list hreach
  have hLlen : 0 < L.length := by cases L with | nil => simp at hLhead | cons _ _ => simp
  have hL0 : L[0]'hLlen = (0, i) := by
    cases L with | nil => simp at hLhead | cons a as => simpa using hLhead
  have hLend : L[L.length - 1]'(by omega) = (Fin.last (M_steps d l N), x) := by
    have hgl : L.getLast? = L[L.length - 1]? := List.getLast?_eq_getElem?
    rw [hLlast, List.getElem?_eq_getElem (by omega)] at hgl
    exact Option.some.inj hgl.symm
  -- Consecutive coarse blocks along `L` have `torusDist ≤ 1`!
  have hstep_blk : ∀ k (hk : k + 1 < L.length),
      torusDist d m (blockOf d l b (L[k]'(by omega)).2) (blockOf d l b (L[k + 1]'hk).2) ≤ 1 := by
    intro k hk
    have hst := hLstep k hk
    have hadj_or_eq : (L[k + 1]'hk).2 = (L[k]'(by omega)).2 ∨
        ∃ j : Fin d, (L[k + 1]'hk).2 = (L[k]'(by omega)).2 + eVecT d (l + 3) j ∨
                     (L[k]'(by omega)).2 = (L[k + 1]'hk).2 + eVecT d (l + 3) j := by
      have hedg : ∀ m : Fin (M_steps d l N),
          ∃ j : Fin d, (stepEdges d l N m).2 = (stepEdges d l N m).1 + eVecT d (l + 3) j := by
        intro mf
        let e := edgeEnum d l ((revProdEquiv N (K_edge d l)).symm mf).2
        refine ⟨e.2, ?_⟩
        funext r; simp [stepEdges, edgePair, eVecT, e]
      rcases hst.2.2 with ⟨hm, _, ⟨_, hfor⟩ | ⟨_, heq | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩⟩ | ⟨_, _, _, heq⟩
      · cases hr : ex.revealed ⟨(L[k]'(by omega)).1.val, hm⟩ with
        | none => left; simp [forcedStep, hr] at hfor; exact hfor
        | some flag =>
          cases flag with
          | false => left; simp [forcedStep, hr] at hfor; exact hfor
          | true =>
            simp only [forcedStep, hr] at hfor
            set mf : Fin (M_steps d l N) := ⟨(L[k]'(by omega)).1.val, hm⟩
            by_cases h1 : (L[k]'(by omega)).2 = (stepEdges d l N mf).1
            · rw [h1, Equiv.swap_apply_left] at hfor
              obtain ⟨j, hj⟩ := hedg mf
              right; exact ⟨j, Or.inl (by rw [hfor, h1, hj])⟩
            · by_cases h2 : (L[k]'(by omega)).2 = (stepEdges d l N mf).2
              · rw [h2, Equiv.swap_apply_right] at hfor
                obtain ⟨j, hj⟩ := hedg mf
                right; exact ⟨j, Or.inr (by rw [hfor, h2, hj])⟩
              · left; rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hfor; exact hfor
      · left; exact heq
      · obtain ⟨j, hj⟩ := hedg ⟨(L[k]'(by omega)).1.val, hm⟩
        right; exact ⟨j, Or.inl (by rw [hb, ha, hj])⟩
      · obtain ⟨j, hj⟩ := hedg ⟨(L[k]'(by omega)).1.val, hm⟩
        right; exact ⟨j, Or.inr (by rw [ha, hb, hj])⟩
      · left; exact heq
    rcases hadj_or_eq with heq | ⟨j, h1 | h2⟩
    · rw [heq, torusDist_self]; omega
    · rw [h1]; exact blockOf_adj_le_one hb1 hLb _ j
    · rw [h2, torusDist_comm]; exact blockOf_adj_le_one hb1 hLb _ j
  -- Helper: any initial segment of `L` staying inside `U` has `torusStepRel 1 U` from `blockOf i` to it!
  have hrel_U : ∀ k (hk : k < L.length),
      (∀ (r : ℕ) (hr : r ≤ k), blockOf d l b (L[r]'(Nat.lt_of_le_of_lt hr hk)).2 ∈ U) →
      torusStepRel d m 1 U (blockOf d l b i) (blockOf d l b (L[k]'hk).2) := by
    intro k
    induction k with
    | zero =>
      intro hk _; rw [hL0]; exact Relation.EqvGen.refl _
    | succ k' ih =>
      intro hk hall
      have hprev := ih (by omega) (fun r hr => hall r (by omega))
      exact Relation.EqvGen.trans _ _ _ hprev
        (Relation.EqvGen.rel _ _ ⟨hall k' (by omega), hall (k' + 1) le_rfl, hstep_blk k' hk⟩)
  -- Case split: does `L` ever exit `U`?
  by_cases hexit : ∃ k : ℕ, ∃ hk : k < L.length, blockOf d l b (L[k]'hk).2 ∉ U
  · let k₀ := Nat.find hexit
    obtain ⟨hk₀_lt, hk₀_notU⟩ := Nat.find_spec hexit
    have hprev_inU : ∀ r < k₀, ∀ hr : r < L.length, blockOf d l b (L[r]'hr).2 ∈ U := by
      intro r hr hr_lt
      by_contra hnot
      exact Nat.find_min hexit hr ⟨hr_lt, hnot⟩
    let s₀ := L[k₀]'hk₀_lt
    have hs₀_mem : s₀ ∈ L := List.getElem_mem hk₀_lt
    have hs₀_hole : s₀.2 ∈ expHoles ex s₀.1.val := (hLall s₀ hs₀_mem).1
    have hs₀_val : 2 * h ≤ singlePinV x ex hval p q s₀.1.val s₀.2 := (hLall s₀ hs₀_mem).2
    let z_exit : TPt d m := blockOf d l b s₀.2
    -- `z_exit ∉ U` implies `z_exit ∉ D` (so `¬ isDirtyType2`)!
    have hz_exit_notD : z_exit ∉ D := by
      intro hmemD
      obtain ⟨H, hH, hzH⟩ := mem_coarseMaxFilled_of_mem_D hm200 hmemD
      exact hk₀_notU (mem_U_thick_iff.mpr ⟨H, hH, z_exit, hzH, by rw [torusDist_self]; omega⟩)
    have hz_not2 : ¬ isDirtyType2 d l N b cfg.1 (uDirty hN u) z_exit := fun h2 =>
      hz_exit_notD (mem_dirtySet_iff.mpr (Or.inr h2))
    -- Recover the unique forced line `z_line : H0 ex` passing through `(s₀.1.val, s₀.2)`!
    let base_z : H0 ex := ⟨(cumForced ex s₀.1.val)⁻¹ s₀.2,
      (cumForced_mem_expHoles_iff ex s₀.1.val _).mp (by simpa using hs₀_hole)⟩
    let z_line : H0 ex :=
      if u.val * K_edge d l ≤ s₀.1.val then base_z else (gFinal ex hval)⁻¹ base_z
    have hcyc_eq : cyclicLinePos ex hval u z_line s₀.1.val = s₀.2 := by
      unfold cyclicLinePos
      by_cases hum : u.val * K_edge d l ≤ s₀.1.val
      · simp [z_line, hum, base_z]
      · simp [z_line, hum, base_z]
    let y_u : X d l := forcedLinePos ex z_line (u.val * K_edge d l)
    let z_m : TPt d m := blockOf d l b y_u
    have hdist_exit := cyclicLinePos_dist_lt_b_of_not_dirtyType2 hb1 hN hLb x cfg.1 cfg.2 u z_line
      s₀.1.val (Nat.lt_succ_iff.mp s₀.1.isLt) (by rw [hcyc_eq]; exact hz_not2)
    dsimp only at hdist_exit
    rw [hcyc_eq] at hdist_exit
    have hz_dist2 : torusDist d m z_exit z_m ≤ 2 := hdist_exit.2
    -- Since `z_exit ∉ U` and `torusDist z_exit z_m ≤ 2`, `z_m` is outside every `H ∈ coarseMaxFilled` and clean!
    have hzm_notH : ∀ H ∈ coarseMaxFilled d m D, z_m ∉ H := by
      intro H hH hzmH
      exact hk₀_notU (mem_U_thick_iff.mpr ⟨H, hH, z_m, hzmH, by
        change torusDist d m z_m z_exit ≤ 3
        rw [torusDist_comm]; omega⟩)
    have hzm_notD : z_m ∉ D := by
      intro hmemD
      obtain ⟨H, hH, hzH⟩ := mem_coarseMaxFilled_of_mem_D hm200 hmemD
      exact hzm_notH H hH hzH
    have hzm_clean1 : ¬ isDirtyType1 d l b B_u z_m := fun h1 =>
      hzm_notD (mem_dirtySet_iff.mpr (Or.inl h1))
    -- Show `z_m ∈ S_hi ∪ E_marks`!
    have hzm_mem : z_m ∈ S_hi ∪ E_marks := by
      by_cases hexc : z_line ∈ excLines
      · exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hexc)))
      · have hv_ge : h / 2 ≤ singlePinV x ex hval p q (u.val * K_edge d l) y_u := by
          by_contra hlt; push Not at hlt
          apply hexc
          refine mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨by linarith, s₀.1.val,
            Nat.lt_succ_iff.mp s₀.1.isLt, by rw [hcyc_eq]; exact hs₀_val⟩)⟩
        have hwu_ge : h / 2 ≤ w_u y_u := le_min hv_ge (by linarith)
        have hW_eq : W' z_m = (1 / 10 : ℝ) * w_u (cleanBlockRep d l b B_u z_m) := by
          dsimp only [W', coarseExt]
          rw [if_pos hgood, coarseReroute_eq_self (by omega) D hzm_notH]
          rfl
        by_cases hhi : (h / 10) / 4 ≤ W' z_m
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hhi⟩)
        · push Not at hhi
          rw [hW_eq] at hhi
          have hrep := cleanBlockRep_spec hd hbM hL hzm_clean1
          have hyu_hole : y_u ∉ B_u := by
            rw [← mem_expHoles_iff]
            exact (cumForced_mem_expHoles_iff ex (u.val * K_edge d l) z_line.1).mpr z_line.2
          have hdiff := same_block_hole_diff_le hd hbM hL hzm_clean1
            (by simp [fineBlock, z_m]) hrep.1 hyu_hole hrep.2 w_u
          have hsq : h ^ 2 / 16 ≤ (w_u y_u - w_u (cleanBlockRep d l b B_u z_m)) ^ 2 := by
            nlinarith
          have hosc : z_m ∈ S_osc := mem_filter.mpr ⟨mem_univ _, hzm_clean1, le_trans hsq hdiff⟩
          exact mem_union_right _ (mem_insert_of_mem (mem_union_right _ hosc))
    -- Distance bound: `torusDist (blockOf i) z_m ≤ min (rad (blockOf i)) (rad z_m)`!
    refine ⟨z_m, hzm_mem, ?_⟩
    rw [hrad_eq, hrad_eq]
    by_cases hk0 : k₀ = 0
    · have hbi : blockOf d l b i = z_exit := by
        have h0 : s₀ = (0, i) := by dsimp only [s₀]; simp [hk0, hL0]
        simp [z_exit, h0]
      rw [hbi]
      have hr1 : 10 ≤ coarseRadius d m D z_exit := by unfold coarseRadius; dsimp only; omega
      have hr2 : 10 ≤ coarseRadius d m D z_m := by unfold coarseRadius; dsimp only; omega
      omega
    · have hk1_lt : k₀ - 1 < L.length := by omega
      let z_prev : TPt d m := blockOf d l b (L[k₀ - 1]'hk1_lt).2
      have hzp_U : z_prev ∈ U := hprev_inU (k₀ - 1) (by omega) hk1_lt
      have hbi_U : blockOf d l b i ∈ U := by
        have h := hprev_inU 0 (by omega) hLlen
        rwa [hL0] at h
      have hrel := hrel_U (k₀ - 1) hk1_lt (fun r hr => hprev_inU r (by omega) (by omega))
      have hzp_comp : z_prev ∈ torusStepComp d m 1 U (blockOf d l b i) :=
        mem_torusStepComp_iff.mpr ⟨hzp_U, hrel⟩
      have hbi_comp : blockOf d l b i ∈ torusStepComp d m 1 U z_prev :=
        mem_torusStepComp_iff.mpr ⟨hbi_U, Relation.EqvGen.symm _ _ hrel⟩
      have hzp_exit : torusDist d m z_prev z_exit ≤ 1 := by
        have h := hstep_blk (k₀ - 1) (by omega)
        have hadd : k₀ - 1 + 1 = k₀ := by omega
        simpa [z_prev, z_exit, s₀, hadd] using h
      have hzp_zm : torusDist d m z_m z_prev ≤ 3 := by
        have htri := torusDist_triangle d m z_m z_exit z_prev
        rw [torusDist_comm d m z_m z_exit, torusDist_comm d m z_exit z_prev] at htri
        omega
      have hbi_zp : torusDist d m (blockOf d l b i) z_prev ≤
          diamTorus d m (torusStepComp d m 1 U (blockOf d l b i)) :=
        torusDist_le_diamTorus (mem_torusStepComp_self hbi_U) hzp_comp
      have hcomp_eq : torusStepComp d m 1 U (blockOf d l b i) = torusStepComp d m 1 U z_prev :=
        torusStepComp_eq_of_mem hbi_comp
      have hbi_zm : torusDist d m (blockOf d l b i) z_m ≤
          diamTorus d m (torusStepComp d m 1 U (blockOf d l b i)) + 3 := by
        have htri := torusDist_triangle d m (blockOf d l b i) z_prev z_m
        rw [torusDist_comm d m z_prev z_m] at htri
        omega
      have hrad_bi : diamTorus d m (torusStepComp d m 1 U (blockOf d l b i)) + 10 ≤
          coarseRadius d m D (blockOf d l b i) := by
        unfold coarseRadius; dsimp only
        have hmem : blockOf d l b i ∈ U.filter (fun y => torusDist d m (blockOf d l b i) y ≤ 5) :=
          mem_filter.mpr ⟨hbi_U, by rw [torusDist_self]; omega⟩
        have hle := le_sup (f := fun y => diamTorus d m (torusStepComp d m 1 U y)) hmem
        dsimp only [U] at hle ⊢
        omega
      have hrad_zm : diamTorus d m (torusStepComp d m 1 U z_prev) + 10 ≤
          coarseRadius d m D z_m := by
        unfold coarseRadius; dsimp only
        have hmem : z_prev ∈ U.filter (fun y => torusDist d m z_m y ≤ 5) :=
          mem_filter.mpr ⟨hzp_U, by omega⟩
        have hle := le_sup (f := fun y => diamTorus d m (torusStepComp d m 1 U y)) hmem
        dsimp only [U] at hle ⊢
        omega
      rw [hcomp_eq] at hbi_zm hrad_bi
      omega
  · -- Entire high-potential path stays inside `U`: assign `i` to `blockOf x ∈ E_marks`!
    push Not at hexit
    refine ⟨blockOf d l b x, mem_union_right _ (mem_insert_self _ _), ?_⟩
    rw [hrad_eq, hrad_eq]
    have hbi_U : blockOf d l b i ∈ U := by
      have := hexit 0 hLlen; rwa [hL0] at this
    have hbx_U : blockOf d l b x ∈ U := by
      have := hexit (L.length - 1) (by omega); rwa [hLend] at this
    have hrel : torusStepRel d m 1 U (blockOf d l b i) (blockOf d l b x) := by
      have h := hrel_U (L.length - 1) (by omega) (fun r hr => hexit r (by omega))
      rwa [hLend] at h
    have hbx_comp : blockOf d l b x ∈ torusStepComp d m 1 U (blockOf d l b i) :=
      mem_torusStepComp_iff.mpr ⟨hbx_U, hrel⟩
    have hbi_comp : blockOf d l b i ∈ torusStepComp d m 1 U (blockOf d l b x) :=
      mem_torusStepComp_iff.mpr ⟨hbi_U, Relation.EqvGen.symm _ _ hrel⟩
    have hdist_le : torusDist d m (blockOf d l b i) (blockOf d l b x) ≤
        diamTorus d m (torusStepComp d m 1 U (blockOf d l b i)) :=
      torusDist_le_diamTorus (mem_torusStepComp_self hbi_U) hbx_comp
    have hcomp_eq : torusStepComp d m 1 U (blockOf d l b i) = torusStepComp d m 1 U (blockOf d l b x) :=
      torusStepComp_eq_of_mem hbi_comp
    have hrad_bi : diamTorus d m (torusStepComp d m 1 U (blockOf d l b i)) + 10 ≤
        coarseRadius d m D (blockOf d l b i) := by
      unfold coarseRadius; dsimp only
      have hmem : blockOf d l b i ∈ U.filter (fun y => torusDist d m (blockOf d l b i) y ≤ 5) :=
        mem_filter.mpr ⟨hbi_U, by rw [torusDist_self]; omega⟩
      have hle := le_sup (f := fun y => diamTorus d m (torusStepComp d m 1 U y)) hmem
      dsimp only [U] at hle ⊢
      omega
    have hrad_bx : diamTorus d m (torusStepComp d m 1 U (blockOf d l b x)) + 10 ≤
        coarseRadius d m D (blockOf d l b x) := by
      unfold coarseRadius; dsimp only
      have hmem : blockOf d l b x ∈ U.filter (fun y => torusDist d m (blockOf d l b x) y ≤ 5) :=
        mem_filter.mpr ⟨hbx_U, by rw [torusDist_self]; omega⟩
      have hle := le_sup (f := fun y => diamTorus d m (torusStepComp d m 1 U y)) hmem
      dsimp only [U] at hle ⊢
      omega
    rw [hcomp_eq] at hdist_le hrad_bi
    omega

end DeterministicAssignment

section CoarseBoxAndHolder

/-- Deterministic coarse box covering the `s_r`-neighborhood of `blockOf (box d l z_box r)`
for ANY center `z_box : X d l` and scale `r`. -/
def boxCoverCorner {d l b : ℕ} (z_box : X d l) (r : ℕ) : TPt d ((l + 3) / b) :=
  let m := (l + 3) / b
  let s_r := r / b + 2
  fun j => blockOf d l b z_box j - ((2 * s_r : ℕ) : ZMod m)

def boxCoverSide (l b r : ℕ) : ℕ :=
  min ((l + 3) / b) (4 * (r / b + 2) + 1)

lemma boxCoverSide_bounds {l b r : ℕ} (hb : 1 ≤ b) (hL : 200 * b ≤ l + 3)
    (hr_lo : 2 * b ≤ r) (hr_hi : r ≤ l + 3) :
    let m := (l + 3) / b
    let s_Q := boxCoverSide l b r
    1 ≤ s_Q ∧ s_Q ≤ m ∧ (r : ℝ) / (2 * (b : ℝ)) ≤ (s_Q : ℝ) ∧ (s_Q : ℝ) ≤ 9 * ((r : ℝ) / (b : ℝ)) := by
  dsimp only
  set m := (l + 3) / b
  set s_Q := boxCoverSide l b r
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hrb2 : 2 ≤ r / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hsQ_le_m : s_Q ≤ m := min_le_left _ _
  have hsQ_ge1 : 1 ≤ s_Q := le_min (by omega) (by omega)
  have hbm_ge : l + 3 < (m + 1) * b := by
    have h := Nat.lt_div_mul_add (a := l + 3) (b := b) hb
    change l + 3 < m * b + b at h
    nlinarith
  have hm_ge_r : (r : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) := by
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [div_le_iff₀ (by positivity)]
    have h1 : (r : ℝ) ≤ ((m + 1) * b : ℕ) := by exact_mod_cast le_trans hr_hi hbm_ge.le
    push_cast at h1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  have h4s_ge_r : (r : ℝ) / (2 * (b : ℝ)) ≤ ((4 * (r / b + 2) + 1 : ℕ) : ℝ) := by
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [div_le_iff₀ (by positivity)]
    have h1 : r < (r / b + 1) * b := by
      have := Nat.lt_div_mul_add (a := r) (b := b) hb
      nlinarith
    have h1R : (r : ℝ) ≤ (((r / b + 1) * b : ℕ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h1R ⊢
    nlinarith
  have hsQ_ge_r : (r : ℝ) / (2 * (b : ℝ)) ≤ (s_Q : ℝ) := by
    dsimp only [s_Q, boxCoverSide]
    rw [Nat.cast_min]
    exact le_min hm_ge_r h4s_ge_r
  have hsQ_le_9 : (s_Q : ℝ) ≤ 9 * ((r : ℝ) / (b : ℝ)) := by
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have h1 : s_Q ≤ 4 * (r / b + 2) + 1 := min_le_right _ _
    have h2 : 4 * (r / b + 2) + 1 ≤ 9 * (r / b) := by omega
    have h3 : ((r / b : ℕ) : ℝ) ≤ (r : ℝ) / (b : ℝ) := by
      rw [le_div_iff₀ hbpos]
      exact_mod_cast Nat.div_mul_le_self r b
    have h12 : (s_Q : ℝ) ≤ 9 * ((r / b : ℕ) : ℝ) := by exact_mod_cast le_trans h1 h2
    linarith
  exact ⟨hsQ_ge1, hsQ_le_m, hsQ_ge_r, hsQ_le_9⟩

lemma blockOf_mem_ball_of_mem_box {d l b : ℕ} (hb : 1 ≤ b) (hL : b ≤ l + 3)
    (z_box : X d l) (r : ℕ) {i : X d l} (hi : i ∈ box d l z_box r) :
    torusDist d ((l + 3) / b) (blockOf d l b z_box) (blockOf d l b i) ≤ r / b + 2 := by
  have hfine : torusDist d (l + 3) z_box i ≤ r := by
    unfold torusDist; rw [Finset.sup_le_iff]; intro j _
    have hj : (i j - z_box j).val < r := (mem_filter.mp hi).2 j
    have hneg : z_box j - i j = -(i j - z_box j) := by ring
    rw [hneg, zmodDist_neg]
    exact le_trans (min_le_left _ _) hj.le
  have hcf := coarse_dist_le_fine_dist hb hL z_box i
  have hmul : b * torusDist d ((l + 3) / b) (blockOf d l b z_box) (blockOf d l b i) ≤
      b * (r / b + 2) + (r % b) := by
    have hdiv := Nat.div_add_mod r b
    nlinarith
  have hlt : b * torusDist d ((l + 3) / b) (blockOf d l b z_box) (blockOf d l b i) <
      b * (r / b + 3) := by
    have hmod := Nat.mod_lt r hb
    nlinarith
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)

lemma mem_coarseBox_of_torusDist_le {d l b : ℕ} [NeZero ((l + 3) / b)]
    (z_box : X d l) (r : ℕ) {z : TPt d ((l + 3) / b)}
    (hdist : torusDist d ((l + 3) / b) (blockOf d l b z_box) z ≤ 2 * (r / b + 2)) :
    z ∈ coarseBox d ((l + 3) / b) (boxCoverCorner z_box r) (boxCoverSide l b r) := by
  let m := (l + 3) / b
  let s_r := r / b + 2
  rw [coarseBox, mem_filter]
  refine ⟨mem_univ _, fun j => ?_⟩
  by_cases hm_small : m ≤ 4 * s_r + 1
  · have hsQ : boxCoverSide l b r = m := min_eq_left hm_small
    rw [hsQ]
    exact ZMod.val_lt _
  · push Not at hm_small
    have hsQ : boxCoverSide l b r = 4 * s_r + 1 := min_eq_right hm_small.le
    rw [hsQ]
    have hzd : zmodDist m (z j - blockOf d l b z_box j) ≤ 2 * s_r := by
      rw [← zmodDist_neg, neg_sub]
      exact le_trans (le_sup (f := fun i => zmodDist m (blockOf d l b z_box i - z i)) (mem_univ j)) hdist
    have hsub_eq : z j - boxCoverCorner z_box r j =
        (z j - blockOf d l b z_box j) + ((2 * s_r : ℕ) : ZMod m) := by
      dsimp only [boxCoverCorner]; ring
    rw [hsub_eq]
    set a : ZMod m := z j - blockOf d l b z_box j
    rcases le_or_gt a.val (-a).val with hle | hgt
    · have ha : a.val ≤ 2 * s_r := by
        unfold zmodDist at hzd; rw [min_eq_left hle] at hzd; exact hzd
      have hcast : a + ((2 * s_r : ℕ) : ZMod m) = ((a.val + 2 * s_r : ℕ) : ZMod m) := by
        push_cast; simp
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      omega
    · have hna : (-a).val ≤ 2 * s_r := by
        unfold zmodDist at hzd; rw [min_eq_right hgt.le] at hzd; exact hzd
      have hcast : a + ((2 * s_r : ℕ) : ZMod m) = ((2 * s_r - (-a).val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hna, ZMod.natCast_zmod_val]; ring
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      omega

/-- Count of fine vertices in `B.erase x` assigned to marks `z_m ∈ M` with
`torusDist (blockOf i) z_m ≤ rad z_m` is at most `(6 * b) ^ d * ∑ z ∈ M, (rad z) ^ d`
(assuming `1 ≤ rad z` for all `z ∈ M`, e.g., `10 ≤ coarseRadius` on `goodGeom`)! -/
lemma card_assigned_fine_le {d l b : ℕ} [NeZero ((l + 3) / b)]
    (hb : 1 ≤ b) (hL : b ≤ l + 3)
    (A : Finset (X d l)) (M : Finset (TPt d ((l + 3) / b)))
    (rad : TPt d ((l + 3) / b) → ℕ) (hrad1 : ∀ z ∈ M, 1 ≤ rad z)
    (hassign : ∀ i ∈ A, ∃ z ∈ M, torusDist d ((l + 3) / b) (blockOf d l b i) z ≤ rad z) :
    (A.card : ℝ) ≤ (6 * (b : ℝ)) ^ d * ∑ z ∈ M, (rad z : ℝ) ^ d := by
  let m := (l + 3) / b
  let cover (z : TPt d m) : Finset (X d l) :=
    (univ.filter (fun y : TPt d m => torusDist d m y z ≤ rad z)).biUnion (fineBlock d l b)
  have hsub : A ⊆ M.biUnion cover := by
    intro i hi
    obtain ⟨z, hzM, hdist⟩ := hassign i hi
    refine mem_biUnion.mpr ⟨z, hzM, mem_biUnion.mpr ⟨blockOf d l b i,
      mem_filter.mpr ⟨mem_univ _, hdist⟩, by simp [fineBlock]⟩⟩
  have hcover_card : ∀ z ∈ M, (cover z).card ≤ (6 * b) ^ d * (rad z) ^ d := by
    intro z hzM
    have hr1 : 1 ≤ rad z := hrad1 z hzM
    calc (cover z).card
        ≤ ∑ y ∈ univ.filter (fun y : TPt d m => torusDist d m y z ≤ rad z), (fineBlock d l b y).card :=
          card_biUnion_le
      _ ≤ ∑ _y ∈ univ.filter (fun y : TPt d m => torusDist d m y z ≤ rad z), (2 * b) ^ d :=
          Finset.sum_le_sum fun y _ => (fineBlock_card_bounds hb hL y).2
      _ = (univ.filter (fun y : TPt d m => torusDist d m y z ≤ rad z)).card * (2 * b) ^ d := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * rad z + 1) ^ d * (2 * b) ^ d :=
          Nat.mul_le_mul_right _ (card_torusBall_le d m z (rad z))
      _ ≤ (3 * rad z) ^ d * (2 * b) ^ d :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
      _ = (6 * b) ^ d * (rad z) ^ d := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hnat : A.card ≤ ∑ z ∈ M, (6 * b) ^ d * (rad z) ^ d :=
    (card_le_card hsub).trans (card_biUnion_le.trans (Finset.sum_le_sum hcover_card))
  have hcast : (A.card : ℝ) ≤ ∑ z ∈ M, ((6 * b) ^ d * (rad z) ^ d : ℕ) := by
    exact_mod_cast hnat
  refine hcast.trans (le_of_eq ?_)
  push_cast
  rw [← Finset.mul_sum]

/-- Elementary finite-sum Holder inequality via weighted AM-GM (`p = 2 * d`, `q = 2 * d / (2 * d - 1)`):
`(∑ z ∈ M, (R z) ^ d) / s ^ d ≤ ((1 / s ^ d) * ∑ z ∈ Q, (R z) ^ (2 * d ^ 2)) ^ (1 / (2 * d)) * (|M| / s ^ d) ^ (1 - 1 / (2 * d))`! -/
theorem holder_radius_sum_le {ι : Type*} [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d)
    {Q M : Finset ι} (hMQ : M ⊆ Q) {s : ℝ} (hs : 0 < s)
    (R : ι → ℝ) (hR : ∀ z, 0 ≤ R z) :
    (∑ z ∈ M, (R z) ^ d) / s ^ d ≤
      ((1 / s ^ d) * ∑ z ∈ Q, (R z) ^ (2 * d ^ 2)) ^ ((1 : ℝ) / (2 * (d : ℝ))) *
      ((M.card : ℝ) / s ^ d) ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let w1 : ℝ := 1 / (2 * (d : ℝ))
  let w2 : ℝ := 1 - 1 / (2 * (d : ℝ))
  have hw1 : 0 < w1 := by positivity
  have hw2 : 0 < w2 := by
    dsimp only [w2]
    rw [sub_pos, div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hw12 : w1 + w2 = 1 := by ring
  let A : ℝ := ∑ z ∈ Q, (R z) ^ (2 * d ^ 2)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun z _ => pow_nonneg (hR z) _
  by_cases hM0 : M.card = 0
  · rw [Finset.card_eq_zero.mp hM0, Finset.sum_empty, zero_div]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) hA_nn) _)
      (Real.rpow_nonneg (by positivity) _)
  have hMpos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  by_cases hA0 : A = 0
  · have hRz0 : ∀ z ∈ M, R z = 0 := by
      intro z hzM
      have hterm0 : (R z) ^ (2 * d ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => pow_nonneg (hR y) _)).mp hA0 z (hMQ hzM)
      exact eq_zero_of_pow_eq_zero hterm0
    have hsum0 : ∑ z ∈ M, (R z) ^ d = 0 :=
      Finset.sum_eq_zero fun z hzM => by rw [hRz0 z hzM, zero_pow (by omega)]
    rw [hsum0, zero_div]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) hA_nn) _)
      (Real.rpow_nonneg (by positivity) _)
  have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  -- Apply weighted AM-GM termwise to normalized `a_z = (R z)^(2*d^2) / A` and `b_z = 1 / M.card`!
  have hterm : ∀ z ∈ M, (R z) ^ d / (A ^ w1 * (M.card : ℝ) ^ w2) ≤
      w1 * ((R z) ^ (2 * d ^ 2) / A) + w2 * (1 / (M.card : ℝ)) := by
    intro z _
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
      (div_nonneg (pow_nonneg (hR z) (2 * d ^ 2)) hApos.le) (div_nonneg zero_le_one hMpos.le) hw12
    refine le_trans (le_of_eq ?_) hgm
    rw [Real.div_rpow (pow_nonneg (hR z) _) hApos.le, Real.div_rpow zero_le_one hMpos.le,
      Real.one_rpow, ← Real.rpow_natCast (R z) (2 * d ^ 2), ← Real.rpow_mul (hR z)]
    have hexp : ((2 * d ^ 2 : ℕ) : ℝ) * w1 = (d : ℝ) := by
      push_cast; dsimp only [w1]; field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_natCast, div_mul_div_comm, mul_one]
  have hsum_norm : (∑ z ∈ M, (R z) ^ d) / (A ^ w1 * (M.card : ℝ) ^ w2) ≤ 1 := by
    rw [Finset.sum_div]
    calc ∑ z ∈ M, (R z) ^ d / (A ^ w1 * (M.card : ℝ) ^ w2)
        ≤ ∑ z ∈ M, (w1 * ((R z) ^ (2 * d ^ 2) / A) + w2 * (1 / (M.card : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = w1 * ((∑ z ∈ M, (R z) ^ (2 * d ^ 2)) / A) + w2 * ((M.card : ℝ) / (M.card : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
            Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ w1 * 1 + w2 * 1 := by
          have hMA : (∑ z ∈ M, (R z) ^ (2 * d ^ 2)) / A ≤ 1 := by
            rw [div_le_one hApos]
            exact Finset.sum_le_sum_of_subset_of_nonneg hMQ fun _ _ _ => pow_nonneg (hR _) _
          rw [div_self hMpos.ne']
          exact add_le_add (mul_le_mul_of_nonneg_left hMA hw1.le) le_rfl
      _ = 1 := by linarith
  have hraw : ∑ z ∈ M, (R z) ^ d ≤ A ^ w1 * (M.card : ℝ) ^ w2 :=
    (div_le_one (mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hMpos _))).mp hsum_norm
  have hsd_pos : 0 < s ^ d := pow_pos hs d
  have hsd_split : s ^ d = (s ^ d) ^ w1 * (s ^ d) ^ w2 := by
    rw [← Real.rpow_add hsd_pos, hw12, Real.rpow_one]
  calc (∑ z ∈ M, (R z) ^ d) / s ^ d
      ≤ (A ^ w1 * (M.card : ℝ) ^ w2) / ((s ^ d) ^ w1 * (s ^ d) ^ w2) := by
        rw [← hsd_split]; exact div_le_div_of_nonneg_right hraw hsd_pos.le
    _ = (A / s ^ d) ^ w1 * ((M.card : ℝ) / s ^ d) ^ w2 := by
        rw [Real.div_rpow hApos.le hsd_pos.le, Real.div_rpow hMpos.le hsd_pos.le, div_mul_div_comm]
    _ = ((1 / s ^ d) * A) ^ w1 * ((M.card : ℝ) / s ^ d) ^ w2 := by
        congr 1; ring_nf

end CoarseBoxAndHolder

end Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
