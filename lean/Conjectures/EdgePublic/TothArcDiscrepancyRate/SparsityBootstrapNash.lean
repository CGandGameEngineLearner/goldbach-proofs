import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapProp

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
  (ZPt linfDist boxZ linfDist_self linfDist_comm linfDist_triangle mem_boxZ_iff card_boxZ)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
  (eVecT torusDist torusDist_self torusDist_comm torusDist_triangle)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy

/-! ## Section 3: Chronological Slices, Regular-Slice Nash Decay, and Semigroup Halving -/

/-- Chronological list of the `K_edge d l` steps belonging to chronological slice `t : Fin N`. -/
def sliceList (d l N : ℕ) (t : Fin N) : List (Fin (M_steps d l N)) :=
  stepRange d l N (t.val * K_edge d l) ((t.val + 1) * K_edge d l)

lemma sliceList_length (d l N : ℕ) (t : Fin N) : (sliceList d l N t).length = K_edge d l := by
  unfold sliceList stepRange
  have hle : (t.val + 1) * K_edge d l ≤ M_steps d l N :=
    Nat.mul_le_mul_right _ t.isLt
  rw [List.length_drop, List.length_take, List.length_finRange, Nat.min_eq_left hle,
    Nat.succ_mul, Nat.add_sub_cancel_left]

lemma mem_sliceList_iff (d l N : ℕ) (t : Fin N) (m : Fin (M_steps d l N)) :
    m ∈ sliceList d l N t ↔ t.val * K_edge d l ≤ m.val ∧ m.val < (t.val + 1) * K_edge d l := by
  unfold sliceList stepRange
  have hle : (t.val + 1) * K_edge d l ≤ M_steps d l N := Nat.mul_le_mul_right _ t.isLt
  have hsucc : (t.val + 1) * K_edge d l = t.val * K_edge d l + K_edge d l := Nat.succ_mul _ _
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_drop, List.length_take, List.length_finRange, Nat.min_eq_left hle] at hi
    simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨m.val - t.val * K_edge d l, ?_, ?_⟩
    · simp only [List.length_drop, List.length_take, List.length_finRange, Nat.min_eq_left hle]; omega
    · ext; simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega

/-- Each chronological slice `t` bijects onto `E d l = X d l × Fin d` via `edgeEnum ∘ edgeOf`. -/
lemma sliceList_edge_bij (d l N : ℕ) (t : Fin N) (e : E d l) :
    ∃! m : Fin (M_steps d l N), m ∈ sliceList d l N t ∧
      edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2 = e := by
  let j : Fin (K_edge d l) := (edgeEnum d l).symm e
  let m₀ : Fin (M_steps d l N) := revProdEquiv N (K_edge d l) (t.rev, j)
  have hm₀_val : m₀.val = t.val * K_edge d l + j.rev.val := by
    simp [m₀, revProdEquiv, finProdFinEquiv]; ring
  have hm₀_mem : m₀ ∈ sliceList d l N t := by
    rw [mem_sliceList_iff, hm₀_val]
    have hj := j.rev.isLt
    rw [Nat.succ_mul]; omega
  refine ⟨m₀, ⟨hm₀_mem, by simp [m₀, j]⟩, ?_⟩
  rintro m ⟨hm_mem, hm_e⟩
  have hKpos : 0 < K_edge d l := by
    by_contra h0; push Not at h0
    have hKz : K_edge d l = 0 := by omega
    rw [mem_sliceList_iff, hKz, mul_zero, mul_zero] at hm_mem; omega
  have hj_eq : ((revProdEquiv N (K_edge d l)).symm m).2 = j := by
    dsimp only [j]; rw [← hm_e, Equiv.symm_apply_apply]
  have hs_eq : ((revProdEquiv N (K_edge d l)).symm m).1 = t.rev := by
    have hmem := (mem_sliceList_iff d l N t m).mp hm_mem
    have hq : ((((revProdEquiv N (K_edge d l)).symm m).1).rev).val = m.val / K_edge d l := by
      simp [revProdEquiv, finProdFinEquiv]
    have hdiv : m.val / K_edge d l = t.val := by
      have hm_eq : m.val = K_edge d l * t.val + (m.val - t.val * K_edge d l) := by
        rw [mul_comm]; exact (Nat.add_sub_of_le hmem.1).symm
      have hrem : m.val - t.val * K_edge d l < K_edge d l := by
        have := hmem.2; rw [Nat.succ_mul] at this; omega
      rw [hm_eq, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hrem, add_zero]
    rw [hdiv] at hq
    have hrev_eq : ((revProdEquiv N (K_edge d l)).symm m).1.rev = t := Fin.ext hq
    exact Fin.rev_injective (by simpa using hrev_eq)
  have hm₀_symm : (revProdEquiv N (K_edge d l)).symm m₀ = (t.rev, j) :=
    Equiv.symm_apply_apply _ _
  exact (revProdEquiv N (K_edge d l)).symm.injective (by rw [hm₀_symm]; exact Prod.ext hs_eq hj_eq)

/-- A chronological slice `t : Fin N` is quiet in exposure `ex` if no revealed step fires (`some true`). -/
def isQuietSlice {d l N : ℕ} (ex : Exposure d l N) (t : Fin N) : Prop :=
  ∀ m : Fin (M_steps d l N), m ∈ sliceList d l N t → ex.revealed m ≠ some true

instance {d l N : ℕ} (ex : Exposure d l N) : DecidablePred (isQuietSlice ex) := fun _ =>
  Fintype.decidableForallFintype

/-- A chronological slice `t` is good for anchor `x` if it is quiet and regular at `x`. -/
def isGoodSlice (d l N A : ℕ) (x : X d l) (ex : Exposure d l N) (t : Fin N) : Prop :=
  isQuietSlice ex t ∧ isRegularAt d l A x (expBlocked ex (t.val * K_edge d l))

noncomputable instance (d l N A : ℕ) (x : X d l) (ex : Exposure d l N) :
    DecidablePred (isGoodSlice d l N A x ex) := fun _ => Classical.dec _

/-- An exposure `ex` is time-good for anchor `x` if at most `N / 100` slices fail to be good. -/
def isTimeGood (d l N A : ℕ) (x : X d l) (ex : Exposure d l N) : Prop :=
  (univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card * 100 ≤ N

noncomputable instance (d l N A : ℕ) (x : X d l) :
    DecidablePred (isTimeGood d l N A x) := fun _ => Classical.dec _

lemma expBlocked_const_on_quietSlice {d l N : ℕ} (ex : Exposure d l N) (t : Fin N)
    (hq : isQuietSlice ex t) (m : ℕ) (h1 : t.val * K_edge d l ≤ m)
    (h2 : m ≤ (t.val + 1) * K_edge d l) :
    expBlocked ex m = expBlocked ex (t.val * K_edge d l) := by
  have hcf : cumForced ex m = cumForced ex (t.val * K_edge d l) := by
    induction m, h1 using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hklt : k < (t.val + 1) * K_edge d l := Nat.lt_of_succ_le h2
      have hkM : k < M_steps d l N := lt_of_lt_of_le hklt (Nat.mul_le_mul_right _ t.isLt)
      have hmem : (⟨k, hkM⟩ : Fin (M_steps d l N)) ∈ sliceList d l N t :=
        (mem_sliceList_iff d l N t _).mpr ⟨hk, hklt⟩
      have hnt := hq ⟨k, hkM⟩ hmem
      have hfs : forcedStep ex ⟨k, hkM⟩ = 1 := by
        unfold forcedStep; cases hr : ex.revealed ⟨k, hkM⟩ with
        | none => rfl
        | some b => cases b <;> [rfl; exact absurd hr hnt]
      simp only [cumForced, hkM, ↓reduceDIte, hfs, one_mul]
      exact ih (Nat.le_of_succ_le h2)
  simp [expBlocked, hcf]

/-- Oscillation bound on a quiet slice: for any `Nodup` sublist of `sliceList t` and any `v` with `0 ≤ v ≤ 1`,
applying either `applyPhysSteps` or `applyLocSteps` changes any entry by at most `2 * d * p`. -/
lemma quietSlice_osc_bound {d l N : ℕ} (ex : Exposure d l N) (t : Fin N)
    (hq : isQuietSlice ex t) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L : List (Fin (M_steps d l N))) (hnd : L.Nodup) (hsub : ∀ m ∈ L, m ∈ sliceList d l N t)
    (A : ℕ) (x : X d l) (isLoc : Bool) (v : X d l → ℝ)
    (hv0 : ∀ z, 0 ≤ v z) (hv1 : ∀ z, v z ≤ 1)
    (hmask : isLoc = true → ∀ z, A < torusDist d (l + 3) x z → v z = 0) (z : X d l) :
    |(if isLoc then applyLocSteps ex p A x L v z else applyPhysSteps ex p L v z) - v z| ≤
      2 * (d : ℝ) * p := by
  let stepOp : Fin (M_steps d l N) → (X d l → ℝ) → (X d l → ℝ) := fun m w =>
    if isLoc then ballMask d l A x (physStep ex p m (ballMask d l A x w)) else physStep ex p m w
  let applyOp : List (Fin (M_steps d l N)) → (X d l → ℝ) → (X d l → ℝ) := fun L' w =>
    if isLoc then applyLocSteps ex p A x L' w else applyPhysSteps ex p L' w
  have htouch_step : ∀ (m : Fin (M_steps d l N)), m ∈ sliceList d l N t →
      ∀ (w : X d l → ℝ), (∀ u, 0 ≤ w u) → (∀ u, w u ≤ 1) →
      (isLoc = true → ∀ u, A < torusDist d (l + 3) x u → w u = 0) →
      |stepOp m w z - w z| ≤ if z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2 then p else 0 := by
    intro m hm w hw0 hw1 hwm
    have hnt := hq m hm
    have hwm_eq : isLoc = true → ballMask d l A x w = w := fun hloc => by
      funext u; unfold ballMask; split_ifs with hle; rfl; exact (hwm hloc u (by omega)).symm
    have hphys : ∀ u, |physStep ex p m w u - w u| ≤
        if u = (stepEdges d l N m).1 ∨ u = (stepEdges d l N m).2 then p else 0 := by
      intro u; unfold physStep
      cases hr : ex.revealed m with
      | some b =>
        cases b
        · simp; split_ifs <;> linarith
        · exact absurd hr hnt
      | none =>
        unfold swapStepOp
        set a := (stepEdges d l N m).1; set b := (stepEdges d l N m).2
        by_cases hua : u = a
        · rw [hua]; simp only [↓reduceIte, true_or]
          have h1 : (1 - p) * w a + p * w b - w a = p * (w b - w a) := by ring
          rw [h1, abs_mul, abs_of_nonneg hp0]
          have habs : |w b - w a| ≤ 1 := abs_le.mpr ⟨by linarith [hw0 b, hw1 a], by linarith [hw1 b, hw0 a]⟩
          nlinarith
        · by_cases hub : u = b
          · have hba : b ≠ a := Ne.symm (stepEdges_ne d l N m)
            rw [hub]; simp only [hba, ↓reduceIte, or_true]
            have h1 : (1 - p) * w b + p * w a - w b = p * (w a - w b) := by ring
            rw [h1, abs_mul, abs_of_nonneg hp0]
            have habs : |w a - w b| ≤ 1 := abs_le.mpr ⟨by linarith [hw0 a, hw1 b], by linarith [hw1 a, hw0 b]⟩
            nlinarith
          · simp [hua, hub]
    dsimp only [stepOp]; cases hloc : isLoc
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hphys z
    · simp only [↓reduceIte, hwm_eq hloc]
      by_cases hball : torusDist d (l + 3) x z ≤ A
      · simp only [ballMask, hball, ↓reduceIte]; exact hphys z
      · rw [show ballMask d l A x (physStep ex p m w) z = 0 by simp [ballMask, hball],
          hwm hloc z (by omega), sub_self, abs_zero]
        split_ifs <;> linarith
  have hlist : ∀ (L' : List (Fin (M_steps d l N))), L'.Nodup →
      (∀ m ∈ L', m ∈ sliceList d l N t) →
      ∀ (w : X d l → ℝ), (∀ u, 0 ≤ w u) → (∀ u, w u ≤ 1) →
      (isLoc = true → ∀ u, A < torusDist d (l + 3) x u → w u = 0) →
      |applyOp L' w z - w z| ≤
        ((L'.filter (fun m => decide (z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2))).length : ℝ) * p := by
    intro L'
    induction L' with
    | nil =>
      intro _ _ w _ _ hwm
      dsimp only [applyOp]; cases hloc : isLoc
      · simp [applyPhysSteps]
      · simp only [↓reduceIte, applyLocSteps, List.filter_nil, List.length_nil, Nat.cast_zero, zero_mul]
        have : ballMask d l A x w z = w z := by
          unfold ballMask; split_ifs with hle; rfl; exact (hwm hloc z (by omega)).symm
        rw [this, sub_self, abs_zero]
    | cons m rest ih =>
      intro hnd' hsub' w hw0 hw1 hwm
      rw [List.nodup_cons] at hnd'
      have hm_sl := hsub' m List.mem_cons_self
      have hw'_0 : ∀ u, 0 ≤ stepOp m w u := fun u => by
        dsimp only [stepOp]; split_ifs
        · exact ballMask_nonneg (physStep_nonneg ex hp0 hp1 m (ballMask_nonneg hw0)) u
        · exact physStep_nonneg ex hp0 hp1 m hw0 u
      have hw'_1 : ∀ u, stepOp m w u ≤ 1 := fun u => by
        dsimp only [stepOp]; split_ifs
        · exact (ballMask_mono (physStep_le_const ex hp0 hp1 m (c := 1)
            (fun a => (ballMask_mono hw1 a).trans (by unfold ballMask; split_ifs <;> norm_num))) u).trans
            (by unfold ballMask; split_ifs <;> norm_num)
        · exact physStep_le_const ex hp0 hp1 m hw1 u
      have hw'_m : isLoc = true → ∀ u, A < torusDist d (l + 3) x u → stepOp m w u = 0 := by
        intro hloc u hu; simp [stepOp, hloc, ballMask, show ¬ torusDist d (l + 3) x u ≤ A by omega]
      have hrec := ih hnd'.2 (fun m' hm' => hsub' m' (List.mem_cons_of_mem m hm'))
        (stepOp m w) hw'_0 hw'_1 hw'_m
      have hst := htouch_step m hm_sl w hw0 hw1 hwm
      have heq : applyOp (m :: rest) w z = applyOp rest (stepOp m w) z := by
        dsimp only [applyOp, stepOp]; cases isLoc <;> rfl
      rw [heq]
      have htri : |applyOp rest (stepOp m w) z - w z| ≤
          |applyOp rest (stepOp m w) z - stepOp m w z| + |stepOp m w z - w z| := by
        have := abs_add_le (applyOp rest (stepOp m w) z - stepOp m w z) (stepOp m w z - w z)
        simpa using this
      rw [List.filter_cons]
      by_cases htch : z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2
      · simp only [htch, ↓reduceIte] at hst
        simp only [decide_eq_true htch, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
      · simp only [htch, ↓reduceIte] at hst
        simp only [decide_eq_false htch, Bool.false_eq_true, ↓reduceIte]
        linarith
  have hcount : (L.filter (fun m => decide (z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2))).length ≤ 2 * d := by
    let F := (L.filter (fun m => decide (z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2))).toFinset
    have hlen : (L.filter (fun m => decide (z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2))).length = F.card :=
      (List.toFinset_card_of_nodup (hnd.filter _)).symm
    rw [hlen]
    let g : Bool × Fin d → E d l := fun ⟨sgn, dir⟩ => if sgn then (z, dir) else (z - eVecT d (l + 3) dir, dir)
    have hinj : Set.InjOn (fun m => edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2) (F : Set (Fin (M_steps d l N))) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ ∈ sliceList d l N t := hsub m₁ (List.mem_of_mem_filter (List.mem_toFinset.mp hm₁))
      have h2 : m₂ ∈ sliceList d l N t := hsub m₂ (List.mem_of_mem_filter (List.mem_toFinset.mp hm₂))
      obtain ⟨m₀, _, huniq⟩ := sliceList_edge_bij d l N t (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m₁).2)
      rw [huniq m₁ ⟨h1, rfl⟩, huniq m₂ ⟨h2, heq.symm⟩]
    have himg : F.image (fun m => edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2) ⊆ univ.image g := by
      intro ed hed
      rcases mem_image.mp hed with ⟨m, hm, rfl⟩
      have htch : z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2 := by
        simpa using (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
      set e := edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2
      rcases htch with h1 | h2
      · refine mem_image.mpr ⟨(true, e.2), mem_univ _, ?_⟩
        simp only [g, ↓reduceIte]; exact Prod.ext h1 rfl
      · refine mem_image.mpr ⟨(false, e.2), mem_univ _, ?_⟩
        simp only [g, Bool.false_eq_true, ↓reduceIte]
        have hadd : e.1 + eVecT d (l + 3) e.2 = z := by rw [h2]; funext i; simp [stepEdges, edgePair, eVecT, e]
        exact Prod.ext (eq_sub_of_add_eq hadd).symm rfl
    calc F.card = (F.image (fun m => edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (univ.image g).card := Finset.card_le_card himg
      _ ≤ (univ : Finset (Bool × Fin d)).card := Finset.card_image_le
      _ = 2 * d := by simp [Fintype.card_prod]
  have h1 := hlist L hnd hsub v hv0 hv1 hmask
  have h2 : ((L.filter (fun m => decide (z = (stepEdges d l N m).1 ∨ z = (stepEdges d l N m).2))).length : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast hcount
  have hite : (if isLoc then applyLocSteps ex p A x L v z else applyPhysSteps ex p L v z) = applyOp L v z := by
    dsimp only [applyOp]; cases isLoc <;> rfl
  rw [hite]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hp0)

/-- Lower bound on L2 drop over a quiet slice `t` (for both forward `sliceList t` and backward `(sliceList t).reverse`)
in terms of `fineHoleDirichlet` at the slice start! Works for both localized and unlocalized propagation. -/
lemma quietSlice_dirichlet_diss_le {d l N : ℕ} {T : Finset (X d l)}
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex) (t : Fin N)
    (hq : isQuietSlice ex t) {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2)
    (L : List (Fin (M_steps d l N))) (hnd : L.Nodup)
    (hmem_iff : ∀ m, m ∈ L ↔ m ∈ sliceList d l N t)
    (A : ℕ) (x : X d l) (isLoc : Bool) (v : X d l → ℝ)
    (hv0 : ∀ z, 0 ≤ v z) (hv1 : ∀ z, v z ≤ 1)
    (hmask : isLoc = true → ∀ z, A < torusDist d (l + 3) x z → v z = 0) :
    (p / 2) * fineHoleDirichlet d l (expBlocked ex (t.val * K_edge d l)) v -
        32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 ≤
      (∑ z : X d l, (v z) ^ 2) -
        (∑ z : X d l, (if isLoc then applyLocSteps ex p A x L v z else applyPhysSteps ex p L v z) ^ 2) := by
  have hp1 : p ≤ 1 := by linarith
  set B_t := expBlocked ex (t.val * K_edge d l)
  let applyOp : List (Fin (M_steps d l N)) → (X d l → ℝ) → (X d l → ℝ) := fun L' w =>
    if isLoc then applyLocSteps ex p A x L' w else applyPhysSteps ex p L' w
  -- Prove by induction on initial segment `L₁` and remaining segment `L₂` that the total L2 drop is at least
  -- `∑ m ∈ L, if ex.revealed m = none then 2 p (1 - p) (w_m u - w_m w)^2 else 0`,
  -- where `w_m` is the state immediately before step `m`!
  have hdrop_list : ∀ (L₁ L₂ : List (Fin (M_steps d l N))),
      L₁.Nodup → L₂.Nodup → (∀ m ∈ L₁, m ∉ L₂) →
      (∀ m ∈ L₁, m ∈ sliceList d l N t) → (∀ m ∈ L₂, m ∈ sliceList d l N t) →
      (∑ m ∈ L₂.toFinset, if ex.revealed m = none then
        p * (1 - p) * ((v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 -
          32 * (d : ℝ) ^ 2 * p ^ 2) else 0) ≤
      (∑ z : X d l, (applyOp L₁ v z) ^ 2) - (∑ z : X d l, (applyOp (L₁ ++ L₂) v z) ^ 2) := by
    intro L₁ L₂
    induction L₂ generalizing L₁ with
    | nil =>
      intro _ _ _ _ _; simp [applyOp]
    | cons m rest ih =>
      intro hnd1 hnd2 hdisj hsub1 hsub2
      rw [List.nodup_cons] at hnd2
      have hm_sl : m ∈ sliceList d l N t := hsub2 m List.mem_cons_self
      have hm_not1 : m ∉ L₁ := fun h => hdisj m h List.mem_cons_self
      have hL1'_nd : (L₁ ++ [m]).Nodup := by
        rw [List.nodup_append]; exact ⟨hnd1, List.nodup_singleton m, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hm_not1 (h ▸ ha)⟩
      have hrec := ih (L₁ ++ [m]) hL1'_nd hnd2.2
        (fun a ha hrest => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact hdisj a h1 (List.mem_cons_of_mem m hrest)
          · rw [List.mem_singleton.mp h2] at hrest; exact hnd2.1 hrest)
        (fun a ha => (List.mem_append.mp ha).elim (hsub1 a) (fun h => by rw [List.mem_singleton.mp h]; exact hm_sl))
        (fun a ha => hsub2 a (List.mem_cons_of_mem m ha))
      rw [List.append_assoc, List.singleton_append] at hrec
      -- Single step `L₁ → L₁ ++ [m]` L2 drop:
      set w := applyOp L₁ v
      have hw0 : ∀ z, 0 ≤ w z := fun z => by
        dsimp only [w, applyOp]; split_ifs
        · exact applyLocSteps_nonneg ex hp0 hp1 A x L₁ hv0 z
        · exact applyPhysSteps_nonneg ex hp0 hp1 L₁ hv0 z
      have hw1 : ∀ z, w z ≤ 1 := fun z => by
        dsimp only [w, applyOp]; split_ifs
        · exact applyLocSteps_le_const ex hp0 hp1 A x L₁ zero_le_one hv1 z
        · exact applyPhysSteps_le_const ex hp0 hp1 L₁ hv1 z
      have hw_next : ∑ z : X d l, (applyOp (L₁ ++ [m]) v z) ^ 2 ≤
          ∑ z : X d l, (physStep ex p m w z) ^ 2 := by
        dsimp only [applyOp, w]
        cases hloc : isLoc
        · simp only [Bool.false_eq_true, ↓reduceIte, applyPhysSteps_append, applyPhysSteps]; exact le_rfl
        · simp only [↓reduceIte, applyLocSteps_append, applyLocSteps]
          have hbm : ballMask d l A x (applyLocSteps ex p A x L₁ v) = applyLocSteps ex p A x L₁ v := by
            funext z; unfold ballMask; split_ifs with hle; rfl
            exact (applyLocSteps_supp_ball ex p A x L₁ v (by omega)).symm
          rw [ballMask_idem, hbm]
          exact ballMask_l2_le d l A x _
      have hstep_drop : (if ex.revealed m = none then
            2 * p * (1 - p) * (w (stepEdges d l N m).1 - w (stepEdges d l N m).2) ^ 2 else 0) ≤
          (∑ z : X d l, (w z) ^ 2) - (∑ z : X d l, (applyOp (L₁ ++ [m]) v z) ^ 2) := by
        have hpd := physStep_l2_diff ex p m w
        linarith
      have hosc1 := quietSlice_osc_bound ex t hq hp0 hp1 L₁ hnd1 hsub1 A x isLoc v hv0 hv1 hmask (stepEdges d l N m).1
      have hosc2 := quietSlice_osc_bound ex t hq hp0 hp1 L₁ hnd1 hsub1 A x isLoc v hv0 hv1 hmask (stepEdges d l N m).2
      have hsq_cmp : (v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 - 32 * (d : ℝ) ^ 2 * p ^ 2 ≤
          2 * (w (stepEdges d l N m).1 - w (stepEdges d l N m).2) ^ 2 := by
        set d1 := w (stepEdges d l N m).1 - v (stepEdges d l N m).1
        set d2 := w (stepEdges d l N m).2 - v (stepEdges d l N m).2
        have hite_w : ∀ u, (if isLoc then applyLocSteps ex p A x L₁ v u else applyPhysSteps ex p L₁ v u) = w u := by
          intro u; dsimp only [w, applyOp]; cases isLoc <;> rfl
        rw [hite_w] at hosc1 hosc2
        have h1sq : d1 ^ 2 ≤ 4 * (d : ℝ) ^ 2 * p ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg d1) hosc1 2; rw [sq_abs] at this; nlinarith
        have h2sq : d2 ^ 2 ≤ 4 * (d : ℝ) ^ 2 * p ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg d2) hosc2 2; rw [sq_abs] at this; nlinarith
        have htri1 : ((v (stepEdges d l N m).1 - v (stepEdges d l N m).2) -
            (w (stepEdges d l N m).1 - w (stepEdges d l N m).2)) ^ 2 ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
          have : (v (stepEdges d l N m).1 - v (stepEdges d l N m).2) -
              (w (stepEdges d l N m).1 - w (stepEdges d l N m).2) = d2 - d1 := by dsimp only [d1, d2]; ring
          rw [this]; nlinarith [sq_nonneg (d1 + d2)]
        have htri2 : (v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 ≤
            2 * (w (stepEdges d l N m).1 - w (stepEdges d l N m).2) ^ 2 +
            2 * ((v (stepEdges d l N m).1 - v (stepEdges d l N m).2) -
              (w (stepEdges d l N m).1 - w (stepEdges d l N m).2)) ^ 2 := by
          nlinarith [sq_nonneg ((v (stepEdges d l N m).1 - v (stepEdges d l N m).2) -
            2 * (w (stepEdges d l N m).1 - w (stepEdges d l N m).2))]
        linarith
      have hm_not_rest : m ∉ rest.toFinset := by simpa using hnd2.1
      rw [List.toFinset_cons, Finset.sum_insert hm_not_rest]
      have hterm_m : (if ex.revealed m = none then
            p * (1 - p) * ((v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 -
              32 * (d : ℝ) ^ 2 * p ^ 2) else 0) ≤
          (if ex.revealed m = none then
            2 * p * (1 - p) * (w (stepEdges d l N m).1 - w (stepEdges d l N m).2) ^ 2 else 0) := by
        split_ifs
        · have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
          nlinarith
        · exact le_rfl
      linarith
  have hmain := hdrop_list [] L List.nodup_nil hnd (fun _ h => absurd h (List.not_mem_nil))
    (fun _ h => absurd h (List.not_mem_nil)) (fun m hm => (hmem_iff m).mp hm)
  simp only [List.nil_append] at hmain
  have hv_init : ∑ z : X d l, (applyOp [] v z) ^ 2 = ∑ z : X d l, (v z) ^ 2 := by
    dsimp only [applyOp]; cases hloc : isLoc
    · rfl
    · simp only [↓reduceIte, applyLocSteps]
      apply Finset.sum_congr rfl; intro z _
      unfold ballMask; split_ifs with hle; rfl; rw [hmask hloc z (by omega)]
  rw [hv_init] at hmain
  -- Rewrite the LHS sum over `L.toFinset` as a sum over `E d l = X d l × Fin d`!
  have hsum_dir : (∑ m ∈ L.toFinset, if ex.revealed m = none then
        (v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 else 0) =
      fineHoleDirichlet d l B_t v := by
    unfold fineHoleDirichlet
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun m _ => edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro m₁ hm₁ m₂ hm₂ heq
      obtain ⟨m₀, _, huniq⟩ := sliceList_edge_bij d l N t (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m₁).2)
      rw [huniq m₁ ⟨(hmem_iff m₁).mp (List.mem_toFinset.mp hm₁), rfl⟩,
        huniq m₂ ⟨(hmem_iff m₂).mp (List.mem_toFinset.mp hm₂), heq.symm⟩]
    · intro e _
      obtain ⟨m, ⟨hm_sl, hm_e⟩, _⟩ := sliceList_edge_bij d l N t e
      exact ⟨m, List.mem_toFinset.mpr ((hmem_iff m).mpr hm_sl), hm_e⟩
    · intro m hm
      have hm_sl := (hmem_iff m).mp (List.mem_toFinset.mp hm)
      have hm_rng := (mem_sliceList_iff d l N t m).mp hm_sl
      have hBm : expBlocked ex m.val = B_t :=
        expBlocked_const_on_quietSlice ex t hq m.val hm_rng.1 (le_of_lt hm_rng.2)
      have he_eq1 : (stepEdges d l N m).1 = (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).1 := rfl
      have he_eq2 : (stepEdges d l N m).2 =
          (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).1 +
          eVecT d (l + 3) (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).2 := by
        funext i; simp [stepEdges, edgePair, eVecT]
      have hiff : ex.revealed m = none ↔
          (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).1 ∉ B_t ∧
          (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).1 +
            eVecT d (l + 3) (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).2 ∉ B_t := by
        rw [hval.2.2 m, hBm, he_eq1, he_eq2]
      by_cases hr : ex.revealed m = none
      · simp [hr, hiff.mp hr, he_eq1, he_eq2]
      · have hnot : ¬ ((edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).1 ∉ B_t ∧
            (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).1 +
              eVecT d (l + 3) (edgeEnum d l ((revProdEquiv N (K_edge d l)).symm m).2).2 ∉ B_t) :=
          fun h => hr (hiff.mpr h)
        simp [hr, hnot]
  have hcardL : (L.toFinset.card : ℝ) ≤ (d : ℝ) * (V d l : ℝ) := by
    have hsub : L.toFinset ⊆ (sliceList d l N t).toFinset := fun m hm =>
      List.mem_toFinset.mpr ((hmem_iff m).mp (List.mem_toFinset.mp hm))
    have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [sliceList_length] at hc
    exact_mod_cast hc
  have hsplit_lhs : (p * (1 - p)) * fineHoleDirichlet d l B_t v -
      p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2) * ((d : ℝ) * (V d l : ℝ)) ≤
      ∑ m ∈ L.toFinset, if ex.revealed m = none then
        p * (1 - p) * ((v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 -
          32 * (d : ℝ) ^ 2 * p ^ 2) else 0 := by
    have hrew : (∑ m ∈ L.toFinset, if ex.revealed m = none then
          p * (1 - p) * ((v (stepEdges d l N m).1 - v (stepEdges d l N m).2) ^ 2 -
            32 * (d : ℝ) ^ 2 * p ^ 2) else 0) =
        p * (1 - p) * fineHoleDirichlet d l B_t v -
        (∑ m ∈ L.toFinset, if ex.revealed m = none then p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2) else 0) := by
      rw [← hsum_dir, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
    rw [hrew]
    have herr : (∑ m ∈ L.toFinset, if ex.revealed m = none then p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2) else 0) ≤
        p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2) * ((d : ℝ) * (V d l : ℝ)) := by
      calc _ ≤ ∑ _m ∈ L.toFinset, p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2) :=
            Finset.sum_le_sum fun m _ => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg hp0 (by linarith)) (by positivity)
        _ = (L.toFinset.card : ℝ) * (p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d : ℝ) * (V d l : ℝ)) * (p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2)) :=
            mul_le_mul_of_nonneg_right hcardL (mul_nonneg (mul_nonneg hp0 (by linarith)) (by positivity))
        _ = _ := by ring
    linarith
  have hp_lb : p / 2 ≤ p * (1 - p) := by nlinarith
  have hp_ub : p * (1 - p) ≤ p := by nlinarith [sq_nonneg p]
  have hdir_nn : 0 ≤ fineHoleDirichlet d l B_t v := fineHoleDirichlet_nonneg d l B_t v
  have hterm1 : (p / 2) * fineHoleDirichlet d l B_t v ≤ p * (1 - p) * fineHoleDirichlet d l B_t v :=
    mul_le_mul_of_nonneg_right hp_lb hdir_nn
  have hterm2 : p * (1 - p) * (32 * (d : ℝ) ^ 2 * p ^ 2) * ((d : ℝ) * (V d l : ℝ)) ≤
      32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by
    have hnn : 0 ≤ 32 * (d : ℝ) ^ 2 * p ^ 2 * ((d : ℝ) * (V d l : ℝ)) := by positivity
    nlinarith
  have hite_L : ∑ z : X d l, (if isLoc then applyLocSteps ex p A x L v z else applyPhysSteps ex p L v z) ^ 2 =
      ∑ z : X d l, (applyOp L v z) ^ 2 :=
    Finset.sum_congr rfl fun z _ => by dsimp only [applyOp]; cases isLoc <;> rfl
  rw [hite_L]
  linarith

/-- Torus-lifted regular-slice Nash inequality: on any regular slice `isRegularAt d l A x B`,
any function `v` supported on `B_inf(x, A) \ B` with `∑ z, |v z| ≤ 1` satisfies
`(∑ z, (v z)^2)^(1 + 2/d) ≤ C_reg d * fineHoleDirichlet d l B v`. -/
lemma torus_regular_slice_nash {d l A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (x : X d l) (B : Finset (X d l)) (hreg : isRegularAt d l A x B)
    (v : X d l → ℝ) (hsuppB : ∀ z, z ∈ B → v z = 0)
    (hsuppA : ∀ z, A < torusDist d (l + 3) x z → v z = 0)
    (hl1 : ∑ z : X d l, |v z| ≤ 1) :
    (∑ z : X d l, (v z) ^ 2) ^ (1 + 2 / (d : ℝ)) ≤
      LatticeNash.C_reg d * fineHoleDirichlet d l B v := by
  set BL := liftBlocked d l x B
  let vl : ZPt d → ℝ := fun z => if linfDist 0 z ≤ A then v (projPt d l x z) else 0
  have hbox_eq : ∀ (u : ZPt d) (R : ℕ), LatticeNash.linfBall d u R = boxZ d u R := fun u R => by
    ext z; rw [LatticeNash.mem_linfBall_iff, mem_boxZ_iff]; rfl
  have hreg' : ∀ z ∈ LatticeNash.linfBall d 0 (A + 3),
      (LatticeNash.linfBall d z (LatticeNash.M_star d) ∩ BL).card < 2 * d := by
    intro z hz
    rw [hbox_eq] at hz ⊢
    have h11 : z ∈ boxZ d 0 (11 * A) := by
      rw [mem_boxZ_iff] at hz ⊢; unfold A0 at hA; omega
    exact hreg.1 z h11
  have hsupp_vl : ∀ y : ZPt d, y ∉ (LatticeNash.linfBall d 0 A \ BL) → vl y = 0 := by
    intro y hy
    dsimp only [vl]
    split_ifs with hle
    · have hyB : y ∈ BL := by
        by_contra hnot; apply hy; exact mem_sdiff.mpr ⟨(hbox_eq 0 A).symm ▸ (mem_boxZ_iff 0 y A).mpr hle, hnot⟩
      exact hsuppB _ ((mem_liftBlocked_iff d l x B y).mp hyB).2
    · rfl
  have hnash := LatticeNash.regular_slice_nash hd 0 BL hreg' vl hsupp_vl
  -- Match L2, L1, and Dirichlet norms between `vl` on `Z^d` and `v` on `X d l`!
  have hA4 : A + 2 ≤ (l + 3) / 4 := by
    have hA1 : 1 ≤ A := by
      have : 1 ≤ A0 d := by unfold A0; omega
      omega
    omega
  have hsum_ball : ∀ (g : ℝ → ℝ), g 0 = 0 →
      ∑ y ∈ LatticeNash.linfBall d 0 A \ BL, g (vl y) = ∑ z : X d l, g (v z) := by
    intro g hg0
    rw [← Finset.sum_subset (filter_subset (fun z : X d l => torusDist d (l + 3) x z ≤ A ∧ z ∉ B) univ)]
    · refine Finset.sum_bij (fun y _ => projPt d l x y) ?_ ?_ ?_ ?_
      · intro y hy
        have h1 : linfDist 0 y ≤ A := (mem_boxZ_iff 0 y A).mp ((hbox_eq 0 A) ▸ (mem_sdiff.mp hy).1)
        have h2 : y ∉ BL := (mem_sdiff.mp hy).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · have hd := torusDist_projPt_eq d l x (by rw [linfDist_self]; exact Nat.zero_le _) (by omega : linfDist 0 y ≤ (l + 3) / 4)
          rw [projPt_zero] at hd; rw [hd]; exact h1
        · intro hB; exact h2 ((mem_liftBlocked_iff d l x B y).mpr ⟨by omega, hB⟩)
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : linfDist 0 y₁ ≤ A := (mem_boxZ_iff 0 y₁ A).mp ((hbox_eq 0 A) ▸ (mem_sdiff.mp hy₁).1)
        have h2 : linfDist 0 y₂ ≤ A := (mem_boxZ_iff 0 y₂ A).mp ((hbox_eq 0 A) ▸ (mem_sdiff.mp hy₂).1)
        rw [← liftPt_projPt_of_le d l x (by omega : linfDist 0 y₁ ≤ (l + 3) / 4),
          ← liftPt_projPt_of_le d l x (by omega : linfDist 0 y₂ ≤ (l + 3) / 4), heq]
      · intro z hz
        rcases (mem_filter.mp hz).2 with ⟨hd, hzB⟩
        refine ⟨liftPt d l x z, mem_sdiff.mpr ⟨(hbox_eq 0 A).symm ▸ (mem_boxZ_iff 0 _ A).mpr (by rw [linfDist_zero_liftPt]; exact hd),
          fun hBL => hzB (by rw [← projPt_liftPt d l x z]; exact ((mem_liftBlocked_iff d l x B _).mp hBL).2)⟩,
          projPt_liftPt d l x z⟩
      · intro y hy
        have h1 : linfDist 0 y ≤ A := (mem_boxZ_iff 0 y A).mp ((hbox_eq 0 A) ▸ (mem_sdiff.mp hy).1)
        simp [vl, h1]
    · intro z _ hnot
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hnot
      rcases hnot with hgt | hzB
      · rw [hsuppA z (by omega), hg0]
      · rw [hsuppB z hzB, hg0]
  have hl2_eq : ∑ y ∈ LatticeNash.linfBall d 0 A \ BL, (vl y) ^ 2 = ∑ z : X d l, (v z) ^ 2 :=
    hsum_ball (fun t => t ^ 2) (by norm_num)
  have hl1_eq : ∑ y ∈ LatticeNash.linfBall d 0 A \ BL, |vl y| = ∑ z : X d l, |v z| :=
    hsum_ball abs abs_zero
  have hdir_le : LatticeNash.dirichletHole d BL vl (LatticeNash.linfBall d 0 (A + 1)) ≤
      fineHoleDirichlet d l B v := by
    unfold LatticeNash.dirichletHole fineHoleDirichlet
    have hinj : Set.InjOn (projPt d l x) (LatticeNash.linfBall d 0 (A + 1) : Set (ZPt d)) := by
      intro a ha b hb heq
      have h1 : linfDist 0 a ≤ A + 1 := (mem_boxZ_iff 0 a _).mp ((hbox_eq 0 _) ▸ ha)
      have h2 : linfDist 0 b ≤ A + 1 := (mem_boxZ_iff 0 b _).mp ((hbox_eq 0 _) ▸ hb)
      rw [← liftPt_projPt_of_le d l x (by omega : linfDist 0 a ≤ (l + 3) / 4),
        ← liftPt_projPt_of_le d l x (by omega : linfDist 0 b ≤ (l + 3) / 4), heq]
    have hmatch : ∀ y ∈ LatticeNash.linfBall d 0 (A + 1),
        (∑ i : Fin d, if y ∉ BL ∧ y + LatticeNash.eVec d i ∉ BL then (vl (y + LatticeNash.eVec d i) - vl y) ^ 2 else 0) =
        ∑ i : Fin d, if projPt d l x y ∉ B ∧ projPt d l x y + eVecT d (l + 3) i ∉ B then
          (v (projPt d l x y) - v (projPt d l x y + eVecT d (l + 3) i)) ^ 2 else 0 := by
      intro y hy
      have hy1 : linfDist 0 y ≤ A + 1 := (mem_boxZ_iff 0 y _).mp ((hbox_eq 0 _) ▸ hy)
      apply Finset.sum_congr rfl; intro i _
      have hyi2 : linfDist 0 (y + LatticeNash.eVec d i) ≤ A + 2 := by
        have ht := linfDist_triangle 0 y (y + LatticeNash.eVec d i)
        have h1 : linfDist y (y + LatticeNash.eVec d i) ≤ 1 :=
          LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_add_eVec y i)
        omega
      have hp1 : y ∉ BL ↔ projPt d l x y ∉ B := by
        rw [mem_liftBlocked_iff]; simp [show linfDist 0 y ≤ (l + 3) / 4 by omega]
      have hp2 : y + LatticeNash.eVec d i ∉ BL ↔ projPt d l x y + eVecT d (l + 3) i ∉ B := by
        rw [mem_liftBlocked_iff, projPt_add_eVec]; simp [show linfDist 0 (y + LatticeNash.eVec d i) ≤ (l + 3) / 4 by omega]
      have hvl_eq : ∀ w : ZPt d, linfDist 0 w ≤ (l + 3) / 4 → vl w = v (projPt d l x w) := fun w hw => by
        dsimp only [vl]; split_ifs with hle
        · rfl
        · symm; apply hsuppA
          have hd := torusDist_projPt_eq d l x (by rw [linfDist_self]; exact Nat.zero_le _) hw
          rw [projPt_zero] at hd; rw [hd]; omega
      simp only [hp1, hp2]
      rw [hvl_eq y (by omega), hvl_eq (y + LatticeNash.eVec d i) (by omega), projPt_add_eVec]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hmatch]
    have hsum_img := Finset.sum_image (f := fun z => ∑ i : Fin d,
        if z ∉ B ∧ z + eVecT d (l + 3) i ∉ B then (v z - v (z + eVecT d (l + 3) i)) ^ 2 else 0)
      (g := projPt d l x) (s := LatticeNash.linfBall d 0 (A + 1)) hinj
    rw [← hsum_img]
    exact Finset.sum_le_univ_sum_of_nonneg fun z =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  rw [hl2_eq, hl1_eq] at hnash
  have hl1_pow : (∑ z : X d l, |v z|) ^ (4 / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1 (by positivity)
  have hCnn : 0 ≤ LatticeNash.C_reg d := le_of_lt (LatticeNash.C_reg_pos hd)
  calc (∑ z : X d l, (v z) ^ 2) ^ (1 + 2 / (d : ℝ))
      ≤ LatticeNash.C_reg d * LatticeNash.dirichletHole d BL vl (LatticeNash.linfBall d 0 (A + 1)) *
          (∑ z : X d l, |v z|) ^ (4 / (d : ℝ)) := hnash
    _ ≤ LatticeNash.C_reg d * fineHoleDirichlet d l B v * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdir_le hCnn) hl1_pow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
          (mul_nonneg hCnn (fineHoleDirichlet_nonneg d l B v))
    _ = LatticeNash.C_reg d * fineHoleDirichlet d l B v := mul_one _

/-- Nash decay constant depending only on dimension `d`. -/
noncomputable def c_nash (d : ℕ) : ℝ := min (1 / (4 * LatticeNash.C_reg d)) (1 / 2)

lemma c_nash_pos {d : ℕ} (hd : 3 ≤ d) : 0 < c_nash d := by
  unfold c_nash; have := LatticeNash.C_reg_pos hd; positivity

lemma c_nash_le_half (d : ℕ) : c_nash d ≤ 1 / 2 := min_le_right _ _

/-- Pointwise Nash constant `C_pt d` from semigroup halving. -/
noncomputable def C_pt (d : ℕ) : ℝ :=
  (min 1 ((2 / (d : ℝ)) * c_nash d / 10)) ^ (-(d : ℝ) / 2)

lemma C_pt_ge_one {d : ℕ} (hd : 3 ≤ d) : 1 ≤ C_pt d := by
  unfold C_pt
  have hm_pos : 0 < min 1 ((2 / (d : ℝ)) * c_nash d / 10) := by
    have := c_nash_pos hd; positivity
  have hm_le1 : min 1 ((2 / (d : ℝ)) * c_nash d / 10) ≤ 1 := min_le_left _ _
  have h1 := Real.rpow_le_rpow_of_nonpos hm_pos hm_le1
    (show -(d : ℝ) / 2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])
  simpa using h1

/-- Minimum slice count `N_nash d l β` for discrete Nash decay error absorption. -/
noncomputable def N_nash (d l : ℕ) (β : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (128 * LatticeNash.C_reg d * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 *
    (1 + β) ^ (((d : ℝ) + 2) / 2))) + 2 * Nat.ceil β + 100

/-- Multi-slice localized L2 Nash decay over any slice interval `[s₁, s₂]` (forward or backward)
whenever `ex` is valid and `isTimeGood` holds and `s₂ - s₁ ≥ N / 6`! -/
theorem locProp_l2_decay_of_timeGood {d l N A : ℕ} {T : Finset (X d l)}
    (hd : 3 ≤ d) (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β : ℝ} (hβ : 1 ≤ β) (hN : N_nash d l β ≤ N)
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex)
    (x : X d l) (htg : isTimeGood d l N A x ex)
    {s₁ s₂ : ℕ} (hs12 : s₁ ≤ s₂) (hs2N : s₂ ≤ N) (hlen : N ≤ 7 * (s₂ - s₁))
    (isBwd : Bool) (y : X d l)
    (hy : y ∈ expHoles ex (if isBwd then s₂ * K_edge d l else s₁ * K_edge d l)) :
    let p := β / (N : ℝ)
    let L := if isBwd then (stepRange d l N (s₁ * K_edge d l) (s₂ * K_edge d l)).reverse
             else stepRange d l N (s₁ * K_edge d l) (s₂ * K_edge d l)
    ∑ z : X d l, (applyLocSteps ex p A x L (deltaVec y) z) ^ 2 ≤
      C_pt d * (1 + β) ^ (-(d : ℝ) / 2) := by
  intro p L
  have hN100 : 100 ≤ N := by unfold N_nash at hN; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (2 * Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at hN; exact_mod_cast (show 2 * Nat.ceil β ≤ N by omega)
    linarith
  have hp1 : p ≤ 1 := by linarith
  -- Define step-by-step slice states `V_k` for `k = 0 .. s₂ - s₁`!
  let nSlices := s₂ - s₁
  let slIdx : ℕ → ℕ := fun k => if isBwd then s₂ - 1 - k else s₁ + k
  let prefixList : ℕ → List (Fin (M_steps d l N)) := fun k =>
    if isBwd then (stepRange d l N ((s₂ - min k nSlices) * K_edge d l) (s₂ * K_edge d l)).reverse
    else stepRange d l N (s₁ * K_edge d l) ((s₁ + min k nSlices) * K_edge d l)
  let H2 : ℕ → ℝ := fun k => ∑ z : X d l, (applyLocSteps ex p A x (prefixList k) (deltaVec y) z) ^ 2
  set θ : ℝ := (1 + β) ^ (-(d : ℝ) / 2)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by linarith) _
  have hθ_le1 : θ ≤ 1 := by
    have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ 1 + β)
      (show -(d : ℝ) / 2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])
    simpa [θ] using this
  let Htilde : ℕ → ℝ := fun k => if H2 k ≤ θ then 0 else H2 k
  let good : ℕ → Prop := fun k =>
    ∃ hk : k < nSlices, isGoodSlice d l N A x ex ⟨slIdx k, by dsimp only [slIdx, nSlices]; split_ifs <;> omega⟩
  classical
  have hH2_nn : ∀ k, 0 ≤ H2 k := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH2_0 : H2 0 ≤ 1 := by
    have hpre0 : prefixList 0 = [] := by
      dsimp only [prefixList]; split_ifs <;> simp [stepRange_nil]
    dsimp only [H2]; rw [hpre0]
    calc ∑ z : X d l, (applyLocSteps ex p A x [] (deltaVec y) z) ^ 2
        ≤ ∑ z : X d l, (deltaVec y z) ^ 2 := ballMask_l2_le d l A x _
      _ = 1 := by
          rw [Finset.sum_eq_single y]
          · simp [deltaVec]
          · intro z _ hzy; simp [deltaVec, hzy]
          · intro h; exact absurd (mem_univ y) h
  -- Step relation `prefixList (k + 1) = prefixList k ++ stepSlice k` for `k < nSlices`:
  have hpre_succ : ∀ (k : ℕ) (hk : k < nSlices),
      prefixList (k + 1) = prefixList k ++
        (if isBwd then (sliceList d l N ⟨slIdx k, by dsimp only [slIdx, nSlices] at hk ⊢; split_ifs <;> omega⟩).reverse
         else sliceList d l N ⟨slIdx k, by dsimp only [slIdx, nSlices] at hk ⊢; split_ifs <;> omega⟩) := by
    intro k hk
    dsimp only [prefixList, slIdx, sliceList]
    cases isBwd
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hk),
        Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      rw [show s₁ + (k + 1) = s₁ + k + 1 by omega]
      exact stepRange_append d l N (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
    · simp only [↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hk), Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      have h1 : s₂ - (k + 1) + 1 = s₂ - k := by dsimp only [nSlices] at hk; omega
      have h2 : s₂ - 1 - k = s₂ - (k + 1) := by dsimp only [nSlices] at hk; omega
      rw [h2, h1, stepRange_append d l N (b := (s₂ - k) * K_edge d l)
        (Nat.mul_le_mul_right _ (by dsimp only [nSlices] at hk; omega))
        (Nat.mul_le_mul_right _ (by dsimp only [nSlices] at hk; omega)), List.reverse_append]
  have hH2_mono : ∀ k, H2 (k + 1) ≤ H2 k := by
    intro k
    by_cases hk : k < nSlices
    · dsimp only [H2]; rw [hpre_succ k hk, applyLocSteps_append]
      exact applyLocSteps_l2_le ex hp0 hp1 A x _ _
    · have hmin1 : min (k + 1) nSlices = nSlices := Nat.min_eq_right (by omega)
      have hmin2 : min k nSlices = nSlices := Nat.min_eq_right (by omega)
      have hpre_eq : prefixList (k + 1) = prefixList k := by
        dsimp only [prefixList]; rw [hmin1, hmin2]
      dsimp only [H2]; rw [hpre_eq]
  have hH2_le1 : ∀ k, H2 k ≤ 1 := by
    intro k; induction k with
    | zero => exact hH2_0
    | succ k ih => exact (hH2_mono k).trans ih
  -- Error absorption: `32 * d^3 * V * p^3 ≤ (1 / (4 * C_reg d)) * p * θ^(1 + 2/d)`!
  have herr_abs : 32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 ≤
      (1 / (4 * LatticeNash.C_reg d)) * p * θ ^ (1 + 2 / (d : ℝ)) := by
    have hθpow : θ ^ (1 + 2 / (d : ℝ)) = (1 + β) ^ (-(((d : ℝ) + 2) / 2)) := by
      dsimp only [θ]
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + β)]
      congr 1; field_simp [show (d : ℝ) ≠ 0 by positivity]
    rw [hθpow]
    have hCpos := LatticeNash.C_reg_pos hd
    have hN_sq : 128 * LatticeNash.C_reg d * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 *
        (1 + β) ^ (((d : ℝ) + 2) / 2) ≤ (N : ℝ) ^ 2 := by
      set R := 128 * LatticeNash.C_reg d * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 *
        (1 + β) ^ (((d : ℝ) + 2) / 2)
      have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
      have hsqrt_le : Real.sqrt R ≤ (N : ℝ) := by
        have h1 : Real.sqrt R ≤ (Nat.ceil (Real.sqrt R) : ℝ) := Nat.le_ceil _
        have hleN : Nat.ceil (Real.sqrt R) ≤ N := by
          dsimp only [R]; unfold N_nash at hN; omega
        have h2 : (Nat.ceil (Real.sqrt R) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN
        exact h1.trans h2
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg R) hsqrt_le 2
      rwa [Real.sq_sqrt hR_nn] at hsq
    have hrpow_inv : (1 + β) ^ (-(((d : ℝ) + 2) / 2)) = ((1 + β) ^ (((d : ℝ) + 2) / 2))⁻¹ :=
      Real.rpow_neg (by linarith) _
    rw [hrpow_inv]
    have hpos_pow : 0 < (1 + β) ^ (((d : ℝ) + 2) / 2) := Real.rpow_pos_of_pos (by linarith) _
    dsimp only [p]
    have hmul_eq : 32 * (d : ℝ) ^ 3 * (V d l : ℝ) * (β / (N : ℝ)) ^ 3 =
        (β / (N : ℝ)) * (32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 / (N : ℝ) ^ 2) := by ring
    rw [hmul_eq]
    have hfrac : 32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 / (N : ℝ) ^ 2 ≤
        1 / (4 * LatticeNash.C_reg d) * ((1 + β) ^ (((d : ℝ) + 2) / 2))⁻¹ := by
      rw [div_le_iff₀ (pow_pos hNpos 2)]
      have h1 : 32 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 * (4 * LatticeNash.C_reg d * (1 + β) ^ (((d : ℝ) + 2) / 2)) ≤
          (N : ℝ) ^ 2 := by linarith
      rw [show 1 / (4 * LatticeNash.C_reg d) * ((1 + β) ^ (((d : ℝ) + 2) / 2))⁻¹ * (N : ℝ) ^ 2 =
          (N : ℝ) ^ 2 / (4 * LatticeNash.C_reg d * (1 + β) ^ (((d : ℝ) + 2) / 2)) by ring]
      rw [le_div_iff₀ (by positivity)]
      exact h1
    nlinarith [div_nonneg (show 0 ≤ β by linarith) (le_of_lt hNpos)]
  -- Good-slice drop for `Htilde`:
  have hgood_tilde : ∀ k, good k →
      Htilde (k + 1) ≤ Htilde k - c_nash d * p * (Htilde k) ^ (1 + 2 / (d : ℝ)) := by
    intro k ⟨hk, hgood_k⟩
    set t : Fin N := ⟨slIdx k, by dsimp only [slIdx, nSlices]; split_ifs <;> omega⟩
    dsimp only [Htilde]
    by_cases hle : H2 k ≤ θ
    · have hle1 : H2 (k + 1) ≤ θ := (hH2_mono k).trans hle
      simp only [hle, hle1, ↓reduceIte]
      rw [Real.zero_rpow (by positivity)]; simp
    · simp only [hle, ↓reduceIte]
      by_cases hle1 : H2 (k + 1) ≤ θ
      · simp only [hle1, ↓reduceIte]
        have hH2_pos : 0 ≤ H2 k := hH2_nn k
        have hpow_le : (H2 k) ^ (1 + 2 / (d : ℝ)) ≤ H2 k := by
          have h1 : (H2 k) ^ (1 + 2 / (d : ℝ)) ≤ (H2 k) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le hθ_pos (le_of_not_ge hle)) (hH2_le1 k)
              (by linarith [show (0 : ℝ) ≤ 2 / (d : ℝ) by positivity])
          simpa using h1
        have hcp : c_nash d * p ≤ 1 := by
          have := c_nash_le_half d; nlinarith
        nlinarith [mul_nonneg (le_of_lt (c_nash_pos hd)) hp0]
      · simp only [hle1, ↓reduceIte]
        set v := applyLocSteps ex p A x (prefixList k) (deltaVec y)
        have hδ0 : ∀ z, 0 ≤ deltaVec y z := fun z => by unfold deltaVec; split_ifs <;> norm_num
        have hδ1 : ∀ z, deltaVec y z ≤ 1 := fun z => by unfold deltaVec; split_ifs <;> norm_num
        have hv0 : ∀ z, 0 ≤ v z := applyLocSteps_nonneg ex hp0 hp1 A x _ hδ0
        have hv1 : ∀ z, v z ≤ 1 := applyLocSteps_le_const ex hp0 hp1 A x _ zero_le_one hδ1
        have hv_ball : ∀ z, A < torusDist d (l + 3) x z → v z = 0 :=
          fun z hz => applyLocSteps_supp_ball ex p A x _ _ hz
        have hv_l1 : ∑ z : X d l, |v z| ≤ 1 := by
          calc ∑ z : X d l, |v z| = ∑ z : X d l, v z :=
                Finset.sum_congr rfl fun z _ => abs_of_nonneg (hv0 z)
            _ ≤ ∑ z : X d l, deltaVec y z := applyLocSteps_sum_le ex hp0 hp1 A x _ hδ0
            _ = 1 := by
                rw [Finset.sum_eq_single y]; simp [deltaVec]
                intro z _ hzy; simp [deltaVec, hzy]
                intro h; exact absurd (mem_univ y) h
        have hv_hole : ∀ z, z ∈ expBlocked ex (t.val * K_edge d l) → v z = 0 := by
          intro z hz
          have hδ_supp : ∀ w, w ∈ expBlocked ex (if isBwd then s₂ * K_edge d l else s₁ * K_edge d l) →
              deltaVec y w = 0 := by
            intro w hw
            have hne : w ≠ y := fun h => by
              rw [h] at hw; exact (mem_expHoles_iff ex _ y).mp hy hw
            simp [deltaVec, hne]
          dsimp only [v, prefixList]
          cases hb : isBwd
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hk)]
            have hteq : t.val = s₁ + k := by simp [t, slIdx, hb]
            rw [hteq] at hz
            exact applyLocSteps_stepRange_holes ex hval hp0 hp1 A x
              (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by dsimp only [nSlices] at hk; omega))
              hδ0 (by simpa [hb] using hδ_supp) z hz
          · simp only [↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hk)]
            have hteq : t.val + 1 = s₂ - k := by dsimp only [t, slIdx, nSlices] at hk ⊢; simp [hb]; omega
            have hB_eq : expBlocked ex ((s₂ - k) * K_edge d l) = expBlocked ex (t.val * K_edge d l) := by
              rw [← hteq]
              exact expBlocked_const_on_quietSlice ex t hgood_k.1 ((t.val + 1) * K_edge d l)
                (Nat.mul_le_mul_right _ (by omega)) le_rfl
            exact applyLocSteps_stepRange_rev_holes ex hval hp0 hp1 A x
              (Nat.mul_le_mul_right _ (by dsimp only [nSlices] at hk; omega))
              (Nat.mul_le_mul_right _ hs2N) hδ0 (by simpa [hb] using hδ_supp) z (hB_eq.symm ▸ hz)
        have hnash := torus_regular_slice_nash hd hA hL x (expBlocked ex (t.val * K_edge d l))
          hgood_k.2 v hv_hole hv_ball hv_l1
        let L_sl := if isBwd then (sliceList d l N t).reverse else sliceList d l N t
        have hLsl_nd : L_sl.Nodup := by
          dsimp only [L_sl]; split_ifs
          · exact List.nodup_reverse.mpr (stepRange_nodup _ _ _ _ _)
          · exact stepRange_nodup _ _ _ _ _
        have hLsl_mem : ∀ m, m ∈ L_sl ↔ m ∈ sliceList d l N t := fun m => by
          dsimp only [L_sl]; split_ifs
          · exact List.mem_reverse
          · exact Iff.rfl
        have hdiss := quietSlice_dirichlet_diss_le ex hval t hgood_k.1 hp0 hp_half L_sl hLsl_nd
          hLsl_mem A x true v hv0 hv1 (fun _ => hv_ball)
        have hH2_next : H2 (k + 1) = ∑ z : X d l, (applyLocSteps ex p A x L_sl v z) ^ 2 := by
          dsimp only [H2, v, L_sl]; rw [hpre_succ k hk, applyLocSteps_append]
        simp only [↓reduceIte] at hdiss
        rw [← hH2_next] at hdiss
        have hCpos := LatticeNash.C_reg_pos hd
        have hdir_lb : (1 / LatticeNash.C_reg d) * (H2 k) ^ (1 + 2 / (d : ℝ)) ≤
            fineHoleDirichlet d l (expBlocked ex (t.val * K_edge d l)) v := by
          rw [one_div_mul_eq_div, div_le_iff₀ hCpos, mul_comm]; exact hnash
        have hθ_lt : θ ^ (1 + 2 / (d : ℝ)) ≤ (H2 k) ^ (1 + 2 / (d : ℝ)) :=
          Real.rpow_le_rpow (le_of_lt hθ_pos) (le_of_not_ge hle) (by positivity)
        have hcn_le : c_nash d ≤ 1 / (4 * LatticeNash.C_reg d) := min_le_left _ _
        have hHpow_nn : 0 ≤ (H2 k) ^ (1 + 2 / (d : ℝ)) := Real.rpow_nonneg (hH2_nn k) _
        have h1 : (p / 2) * ((1 / LatticeNash.C_reg d) * (H2 k) ^ (1 + 2 / (d : ℝ))) ≤
            (p / 2) * fineHoleDirichlet d l (expBlocked ex (t.val * K_edge d l)) v :=
          mul_le_mul_of_nonneg_left hdir_lb (by linarith)
        have h2 : (1 / (4 * LatticeNash.C_reg d)) * p * θ ^ (1 + 2 / (d : ℝ)) ≤
            (1 / (4 * LatticeNash.C_reg d)) * p * (H2 k) ^ (1 + 2 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hθ_lt (by positivity)
        have h3 : c_nash d * p * (H2 k) ^ (1 + 2 / (d : ℝ)) ≤
            (1 / (4 * LatticeNash.C_reg d)) * p * (H2 k) ^ (1 + 2 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcn_le hp0) hHpow_nn
        have h4 : (p / 2) * ((1 / LatticeNash.C_reg d) * (H2 k) ^ (1 + 2 / (d : ℝ))) =
            2 * ((1 / (4 * LatticeNash.C_reg d)) * p * (H2 k) ^ (1 + 2 / (d : ℝ))) := by ring
        linarith
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hdecay := TreeSparsity.discrete_nash_decay d (by omega) (c_nash d) p (c_nash_pos hd) hp_pos
    Htilde good
    (fun k => by dsimp only [Htilde]; split_ifs; exact le_rfl; exact hH2_nn k)
    (by dsimp only [Htilde]; split_ifs; exact zero_le_one; exact hH2_0)
    (fun k => by
      dsimp only [Htilde]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact hH2_nn k
      · exfalso; exact h1 ((hH2_mono k).trans h2)
      · exact hH2_mono k)
    hgood_tilde nSlices
  -- Lower bound the number of good slices in `range nSlices` using `isTimeGood`!
  have hgood_card : (N : ℝ) / 10 ≤ (((Finset.range nSlices).filter good).card : ℝ) := by
    let badK := (Finset.range nSlices).filter (fun k => ¬ good k)
    have hbad_inj : Set.InjOn (fun k : ℕ =>
        if hk : k < nSlices then (⟨slIdx k, by dsimp only [slIdx, nSlices]; split_ifs <;> omega⟩ : Fin N)
        else ⟨0, by omega⟩) (badK : Set ℕ) := by
      intro a ha b hb heq
      have ha' : a < nSlices := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < nSlices := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at heq
      dsimp only [slIdx] at heq; cases isBwd <;> simp at heq <;> dsimp only [nSlices] at ha' hb' <;> omega
    have hbad_img : badK.image (fun k : ℕ =>
        if hk : k < nSlices then (⟨slIdx k, by dsimp only [slIdx, nSlices]; split_ifs <;> omega⟩ : Fin N)
        else ⟨0, by omega⟩) ⊆ univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t) := by
      intro t ht
      rcases mem_image.mp ht with ⟨k, hk, rfl⟩
      have hk1 : k < nSlices := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hk2 : ¬ good k := (Finset.mem_filter.mp hk).2
      simp only [hk1, ↓reduceDIte, mem_filter, mem_univ, true_and]
      exact fun hg => hk2 ⟨hk1, hg⟩
    have hbad_le : badK.card ≤ (univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card := by
      rw [← Finset.card_image_of_injOn hbad_inj]; exact Finset.card_le_card hbad_img
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range nSlices) (p := good)
    rw [Finset.card_range] at hpart
    have hgood_nat : N ≤ 10 * ((Finset.range nSlices).filter good).card := by
      have htg' : (univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card * 100 ≤ N := htg
      dsimp only [badK] at hbad_le
      dsimp only [nSlices] at hbad_le hpart ⊢
      omega
    have hgood_R : (N : ℝ) ≤ 10 * (((Finset.range nSlices).filter good).card : ℝ) := by exact_mod_cast hgood_nat
    linarith
  have hpre_final : prefixList nSlices = L := by
    dsimp only [prefixList, L, nSlices]; split_ifs <;> simp [Nat.sub_sub_self hs12, Nat.add_sub_cancel' hs12]
  have hfinal_eq : ∑ z : X d l, (applyLocSteps ex p A x L (deltaVec y) z) ^ 2 = H2 nSlices := by
    dsimp only [H2]; rw [hpre_final]
  rw [hfinal_eq]
  by_cases hle : H2 nSlices ≤ θ
  · calc H2 nSlices ≤ 1 * θ := by linarith
      _ ≤ C_pt d * θ := mul_le_mul_of_nonneg_right (C_pt_ge_one hd) (le_of_lt hθ_pos)
  · have hEq : Htilde nSlices = H2 nSlices := by simp only [Htilde, hle, ↓reduceIte]
    rw [← hEq]
    set α := min 1 ((2 / (d : ℝ)) * c_nash d / 10)
    have hα_pos : 0 < α := by dsimp only [α]; have := c_nash_pos hd; positivity
    have hbase_ge : α * (1 + β) ≤
        1 + (2 / (d : ℝ)) * c_nash d * p * (((Finset.range nSlices).filter good).card : ℝ) := by
      have h1 : α ≤ 1 := min_le_left _ _
      have h2 : α ≤ (2 / (d : ℝ)) * c_nash d / 10 := min_le_right _ _
      have h3 : p * (((Finset.range nSlices).filter good).card : ℝ) ≥ β / 10 := by
        dsimp only [p]
        have hmul := mul_le_mul_of_nonneg_left hgood_card (div_nonneg (show 0 ≤ β by linarith) (le_of_lt hNpos))
        have heq : β / (N : ℝ) * ((N : ℝ) / 10) = β / 10 := by field_simp [ne_of_gt hNpos]
        linarith
      have hcn_pos : 0 < (2 / (d : ℝ)) * c_nash d := by have := c_nash_pos hd; positivity
      nlinarith
    have hrpow_le : (1 + (2 / (d : ℝ)) * c_nash d * p * (((Finset.range nSlices).filter good).card : ℝ)) ^ (-(d : ℝ) / 2) ≤
        (α * (1 + β)) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hα_pos (by linarith)) hbase_ge
        (show -(d : ℝ) / 2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])
    rw [Real.mul_rpow (le_of_lt hα_pos) (by linarith)] at hrpow_le
    exact hdecay.trans hrpow_le

/-- Semigroup halving pointwise bound on `isTimeGood`: for any slice interval `[s₁, s₂]` of length `≥ N / 3`
(with `N ≥ N_nash d l β`), any `y ∈ expHoles ex (s₁ * K)`, and ANY `z : X d l`:
`applyLocSteps ex (β / N) A x (stepRange (s₁*K) (s₂*K)) (deltaVec y) z ≤ C_pt d * (1 + β)^(-d/2)`! -/
theorem locProp_pointwise_le_of_timeGood {d l N A : ℕ} {T : Finset (X d l)}
    (hd : 3 ≤ d) (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    {β : ℝ} (hβ : 1 ≤ β) (hN : N_nash d l β ≤ N)
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex)
    (x : X d l) (htg : isTimeGood d l N A x ex)
    {s₁ s₂ : ℕ} (hs12 : s₁ ≤ s₂) (hs2N : s₂ ≤ N) (hlen : N ≤ 3 * (s₂ - s₁))
    (isBwd : Bool) (y z : X d l)
    (hy : y ∈ expHoles ex (if isBwd then s₂ * K_edge d l else s₁ * K_edge d l)) :
    let p := β / (N : ℝ)
    let L := if isBwd then (stepRange d l N (s₁ * K_edge d l) (s₂ * K_edge d l)).reverse
             else stepRange d l N (s₁ * K_edge d l) (s₂ * K_edge d l)
    applyLocSteps ex p A x L (deltaVec y) z ≤ C_pt d * (1 + β) ^ (-(d : ℝ) / 2) := by
  intro p L
  have hN100 : 100 ≤ N := by unfold N_nash at hN; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt hNpos)
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hNpos]
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by unfold N_nash at hN; exact_mod_cast (show Nat.ceil β ≤ N by omega)
    linarith
  -- If `z` is NOT a hole at the end of the interval, then `applyLocSteps L δ_y z = 0`!
  by_cases hz : z ∈ expHoles ex (if isBwd then s₁ * K_edge d l else s₂ * K_edge d l)
  · set smid := (s₁ + s₂) / 2
    have hsm1 : s₁ ≤ smid := by omega
    have hsm2 : smid ≤ s₂ := by omega
    have hlen1 : N ≤ 7 * (smid - s₁) := by omega
    have hlen2 : N ≤ 7 * (s₂ - smid) := by omega
    have hsplit : L =
        (if isBwd then (stepRange d l N (smid * K_edge d l) (s₂ * K_edge d l)).reverse
         else stepRange d l N (s₁ * K_edge d l) (smid * K_edge d l)) ++
        (if isBwd then (stepRange d l N (s₁ * K_edge d l) (smid * K_edge d l)).reverse
         else stepRange d l N (smid * K_edge d l) (s₂ * K_edge d l)) := by
      dsimp only [L]; cases isBwd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact stepRange_append d l N (Nat.mul_le_mul_right _ hsm1) (Nat.mul_le_mul_right _ hsm2)
      · simp only [↓reduceIte]
        rw [stepRange_append d l N (Nat.mul_le_mul_right _ hsm1) (Nat.mul_le_mul_right _ hsm2),
          List.reverse_append]
    let L₁ := if isBwd then (stepRange d l N (smid * K_edge d l) (s₂ * K_edge d l)).reverse
              else stepRange d l N (s₁ * K_edge d l) (smid * K_edge d l)
    let L₂ := if isBwd then (stepRange d l N (s₁ * K_edge d l) (smid * K_edge d l)).reverse
              else stepRange d l N (smid * K_edge d l) (s₂ * K_edge d l)
    have heval : applyLocSteps ex p A x L (deltaVec y) z =
        ∑ a : X d l, applyLocSteps ex p A x L₁ (deltaVec y) a *
          applyLocSteps ex p A x L₂.reverse (deltaVec z) a := by
      have hdz : applyLocSteps ex p A x L (deltaVec y) z =
          ∑ a : X d l, applyLocSteps ex p A x L (deltaVec y) a * deltaVec z a := by
        rw [Finset.sum_eq_single z]
        · simp [deltaVec]
        · intro a _ haz; simp [deltaVec, haz]
        · intro h; exact absurd (mem_univ z) h
      rw [hdz, hsplit, applyLocSteps_append, applyLocSteps_dual]
    rw [heval]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (X d l))
      (applyLocSteps ex p A x L₁ (deltaVec y)) (applyLocSteps ex p A x L₂.reverse (deltaVec z))
    have hnn1 : 0 ≤ ∑ a : X d l, (applyLocSteps ex p A x L₁ (deltaVec y) a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ a : X d l, (applyLocSteps ex p A x L₂.reverse (deltaVec z) a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB1 : ∑ a : X d l, (applyLocSteps ex p A x L₁ (deltaVec y) a) ^ 2 ≤
        C_pt d * (1 + β) ^ (-(d : ℝ) / 2) := by
      dsimp only [L₁]; cases hb : isBwd
      · exact locProp_l2_decay_of_timeGood hd hA hL hβ hN ex hval x htg hsm1 (by omega) hlen1 false y (by simpa [hb] using hy)
      · exact locProp_l2_decay_of_timeGood hd hA hL hβ hN ex hval x htg hsm2 hs2N hlen2 true y (by simpa [hb] using hy)
    have hB2 : ∑ a : X d l, (applyLocSteps ex p A x L₂.reverse (deltaVec z) a) ^ 2 ≤
        C_pt d * (1 + β) ^ (-(d : ℝ) / 2) := by
      dsimp only [L₂]; cases hb : isBwd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact locProp_l2_decay_of_timeGood hd hA hL hβ hN ex hval x htg hsm2 hs2N hlen2 true z (by simpa [hb] using hz)
      · simp only [↓reduceIte, List.reverse_reverse]
        exact locProp_l2_decay_of_timeGood hd hA hL hβ hN ex hval x htg hsm1 (by omega) hlen1 false z (by simpa [hb] using hz)
    have hBpos : 0 ≤ C_pt d * (1 + β) ^ (-(d : ℝ) / 2) :=
      mul_nonneg (le_trans zero_le_one (C_pt_ge_one hd)) (Real.rpow_nonneg (by linarith) _)
    have hsum_le : ∑ a : X d l, applyLocSteps ex p A x L₁ (deltaVec y) a *
          applyLocSteps ex p A x L₂.reverse (deltaVec z) a ≤
        Real.sqrt ((∑ a : X d l, (applyLocSteps ex p A x L₁ (deltaVec y) a) ^ 2) *
          (∑ a : X d l, (applyLocSteps ex p A x L₂.reverse (deltaVec z) a) ^ 2)) := by
      calc _ ≤ |∑ a : X d l, applyLocSteps ex p A x L₁ (deltaVec y) a *
            applyLocSteps ex p A x L₂.reverse (deltaVec z) a| := le_abs_self _
        _ = Real.sqrt ((∑ a : X d l, applyLocSteps ex p A x L₁ (deltaVec y) a *
            applyLocSteps ex p A x L₂.reverse (deltaVec z) a) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt hcs
    calc _ ≤ Real.sqrt ((C_pt d * (1 + β) ^ (-(d : ℝ) / 2)) * (C_pt d * (1 + β) ^ (-(d : ℝ) / 2))) :=
          hsum_le.trans (Real.sqrt_le_sqrt (mul_le_mul hB1 hB2 hnn2 hBpos))
      _ = C_pt d * (1 + β) ^ (-(d : ℝ) / 2) := Real.sqrt_mul_self hBpos
  · have hδ0 : ∀ w, 0 ≤ deltaVec y w := fun w => by unfold deltaVec; split_ifs <;> norm_num
    have hδ_supp : ∀ w, w ∈ expBlocked ex (if isBwd then s₂ * K_edge d l else s₁ * K_edge d l) →
        deltaVec y w = 0 := by
      intro w hw
      have hne : w ≠ y := fun h => by rw [h] at hw; exact (mem_expHoles_iff ex _ y).mp hy hw
      simp [deltaVec, hne]
    have hzB : z ∈ expBlocked ex (if isBwd then s₁ * K_edge d l else s₂ * K_edge d l) := by
      rw [mem_expHoles_iff, not_not] at hz; exact hz
    have h0 : applyLocSteps ex p A x L (deltaVec y) z = 0 := by
      dsimp only [L]; cases hb : isBwd
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hzB hδ_supp ⊢
        exact applyLocSteps_stepRange_holes ex hval hp0 hp1 A x
          (Nat.mul_le_mul_right _ hs12) (Nat.mul_le_mul_right _ hs2N) hδ0 hδ_supp z hzB
      · simp only [hb, ↓reduceIte] at hzB hδ_supp ⊢
        exact applyLocSteps_stepRange_rev_holes ex hval hp0 hp1 A x
          (Nat.mul_le_mul_right _ hs12) (Nat.mul_le_mul_right _ hs2N) hδ0 hδ_supp z hzB
    rw [h0]
    exact mul_nonneg (le_trans zero_le_one (C_pt_ge_one hd)) (Real.rpow_nonneg (by linarith) _)

/-- Expected probability that slice `t` is NOT quiet is at most `d * V * p`. -/
lemma prob_not_quietSlice_le (d l N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : Finset (X d l)) (t : Fin N) :
    ∑ ex : Exposure d l N, (if ¬ isQuietSlice ex t then expProb d l N p q T ex else 0) ≤
      (d : ℝ) * (V d l : ℝ) * p := by
  have hrew : (∑ ex : Exposure d l N, if ¬ isQuietSlice ex t then expProb d l N p q T ex else 0) =
      ∑ ex : Exposure d l N, expProb d l N p q T ex * if ¬ isQuietSlice ex t then 1 else 0 :=
    Finset.sum_congr rfl fun ex _ => by split_ifs <;> ring
  rw [hrew, sum_expProb_mul]
  have hbit_prob : ∀ m : Fin (M_steps d l N),
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * (if flatCfg d l N cfg.1 m = true then 1 else 0) = p := by
    intro m
    rw [Fintype.sum_prod_type]
    have hsum_ξ : ∀ ω : SwitchCfg d l N,
        ∑ ξ : SoftCfg d l, jointWeight d l N p q (ω, ξ) * (if flatCfg d l N ω m = true then 1 else 0) =
          bernWeight d l N p ω * (if flatCfg d l N ω m = true then 1 else 0) := fun ω => by
      simp only [jointWeight, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_softWeight_eq_one, one_mul]
    simp_rw [hsum_ξ]
    rw [← Equiv.sum_comp (flatCfg d l N).symm]
    have hbw : ∀ bits : Fin (M_steps d l N) → Bool,
        bernWeight d l N p ((flatCfg d l N).symm bits) * (if flatCfg d l N ((flatCfg d l N).symm bits) m = true then 1 else 0) =
          ∏ k : Fin (M_steps d l N), if k = m then (if bits k then p else 0) else (if bits k then p else 1 - p) := by
      intro bits
      rw [bernWeight_eq_bernProdWeight, Equiv.apply_symm_apply]
      unfold bernProdWeight
      by_cases hm : bits m = true
      · simp only [hm, ↓reduceIte, mul_one]
        apply Finset.prod_congr rfl; intro k _
        by_cases hkm : k = m
        · subst hkm; simp [hm]
        · simp [hkm]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), mul_zero]
        have hmf : bits m = false := by cases h : bits m <;> [rfl; exact absurd h hm]
        symm; exact Finset.prod_eq_zero (mem_univ m) (by simp [hmf])
    simp_rw [hbw]
    rw [← Fintype.prod_sum (fun (k : Fin (M_steps d l N)) (b : Bool) =>
      if k = m then (if b then p else 0) else (if b then p else 1 - p))]
    have hev : ∀ k : Fin (M_steps d l N),
        (∑ b : Bool, if k = m then (if b then p else 0) else (if b then p else 1 - p)) =
          if k = m then p else 1 := fun k => by
      by_cases hkm : k = m
      · simp [hkm]
      · simp only [hkm, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]; ring
    simp_rw [hev, Finset.prod_ite_eq']; simp
  have hpt : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
      (if ¬ isQuietSlice (extractExposure d l N T cfg.1 cfg.2) t then (1 : ℝ) else 0) ≤
        ∑ m ∈ (sliceList d l N t).toFinset, if flatCfg d l N cfg.1 m = true then 1 else 0 := by
    intro ⟨ω, ξ⟩
    by_cases hnq : ¬ isQuietSlice (extractExposure d l N T ω ξ) t
    · rw [ite_eq_left_iff.mpr (fun h => absurd hnq h)]
      unfold isQuietSlice at hnq; push Not at hnq
      rcases hnq with ⟨m₀, hm₀, hrev⟩
      have hbit : flatCfg d l N ω m₀ = true := by
        dsimp only [extractExposure] at hrev; split_ifs at hrev; exact Option.some.inj hrev
      have h1 := Finset.single_le_sum (f := fun m => if flatCfg d l N ω m = true then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (List.mem_toFinset.mpr hm₀)
      simpa [hbit] using h1
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnq)]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * (if ¬ isQuietSlice (extractExposure d l N T cfg.1 cfg.2) t then 1 else 0)
      ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * ∑ m ∈ (sliceList d l N t).toFinset, if flatCfg d l N cfg.1 m = true then 1 else 0 :=
        Finset.sum_le_sum fun cfg _ => mul_le_mul_of_nonneg_left (hpt cfg) (jointWeight_nonneg d l N hp0 hp1 hq0 hq1 cfg)
    _ = ∑ m ∈ (sliceList d l N t).toFinset, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * (if flatCfg d l N cfg.1 m = true then 1 else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ _m ∈ (sliceList d l N t).toFinset, p := Finset.sum_congr rfl fun m _ => hbit_prob m
    _ = ((sliceList d l N t).toFinset.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) * (V d l : ℝ)) * p := by
        apply mul_le_mul_of_nonneg_right _ hp0
        have hc := List.toFinset_card_le (sliceList d l N t)
        rw [sliceList_length] at hc
        exact_mod_cast hc
    _ = (d : ℝ) * (V d l : ℝ) * p := by ring

open Classical in
/-- Markov bound on `P(G ∧ ¬ isTimeGood d l N A x ex)`. -/
theorem prob_not_timeGood_le {d l N A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A) (hN : 1 ≤ N)
    {p_sw q p : ℝ} (hpw0 : 0 ≤ p_sw) (hpw1 : p_sw ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (T : Finset (X d l)) (G : Exposure d l N → Prop)
    (hsparse : ∀ k ≤ N, ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ex ∈ univ.filter (fun ex => G ex ∧ S ⊆ expBlocked ex (k * K_edge d l)),
        expProb d l N p_sw q T ex ≤ p ^ S.card)
    (x : X d l) :
    let Δ_A := C10 d * ((A : ℝ) ^ d * p ^ (2 * d) + Real.exp (-c10 d * (A : ℝ) ^ (ξ10 d)))
    ∑ ex : Exposure d l N, (if G ex ∧ ¬ isTimeGood d l N A x ex then expProb d l N p_sw q T ex else 0) ≤
      100 * Δ_A + 100 * (d : ℝ) * (V d l : ℝ) * p_sw := by
  intro Δ_A
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmarkov : ∀ ex : Exposure d l N,
      (if G ex ∧ ¬ isTimeGood d l N A x ex then expProb d l N p_sw q T ex else 0) ≤
        (100 / (N : ℝ)) * ∑ t : Fin N,
          if G ex ∧ ¬ isGoodSlice d l N A x ex t then expProb d l N p_sw q T ex else 0 := by
    intro ex
    have hw := expProb_nonneg d l N hpw0 hpw1 hq0 hq1 T ex
    by_cases hcond : G ex ∧ ¬ isTimeGood d l N A x ex
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have hgt : (N : ℝ) < 100 * ((univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card : ℝ) := by
        have h1 : N < (univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card * 100 := by
          unfold isTimeGood at hcond; omega
        have h2 : (N : ℝ) < (((univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card * 100 : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h2; linarith
      have hsum_t : (∑ t : Fin N, if G ex ∧ ¬ isGoodSlice d l N A x ex t then expProb d l N p_sw q T ex else 0) =
          ((univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card : ℝ) * expProb d l N p_sw q T ex := by
        rw [← Finset.sum_filter]
        have hf : univ.filter (fun t : Fin N => G ex ∧ ¬ isGoodSlice d l N A x ex t) =
            univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t) := by
          ext t; simp [hcond.1]
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_t]
      have hge1 : 1 ≤ (100 / (N : ℝ)) * ((univ.filter (fun t : Fin N => ¬ isGoodSlice d l N A x ex t)).card : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div hNpos]; linarith
      nlinarith
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
  have hslice_t : ∀ t : Fin N,
      (∑ ex : Exposure d l N, if G ex ∧ ¬ isGoodSlice d l N A x ex t then expProb d l N p_sw q T ex else 0) ≤
        Δ_A + (d : ℝ) * (V d l : ℝ) * p_sw := by
    intro t
    have hsplit : ∀ ex : Exposure d l N,
        (if G ex ∧ ¬ isGoodSlice d l N A x ex t then expProb d l N p_sw q T ex else 0) ≤
        (if G ex ∧ ¬ isRegularAt d l A x (expBlocked ex (t.val * K_edge d l)) then expProb d l N p_sw q T ex else 0) +
        (if ¬ isQuietSlice ex t then expProb d l N p_sw q T ex else 0) := by
      intro ex; have hw := expProb_nonneg d l N hpw0 hpw1 hq0 hq1 T ex
      unfold isGoodSlice; by_cases hG : G ex <;> by_cases hq' : isQuietSlice ex t <;>
        by_cases hr : isRegularAt d l A x (expBlocked ex (t.val * K_edge d l)) <;> simp [hG, hq', hr] <;> linarith
    have hreg := prob_not_regular_eq10 hd hA (expProb d l N p_sw q T)
      (expProb_nonneg d l N hpw0 hpw1 hq0 hq1 T) (sum_expProb_eq_one d l N p_sw q T)
      G (fun ex => expBlocked ex (t.val * K_edge d l)) hp0 hp (hsparse t.val (le_of_lt t.isLt)) x
    rw [Finset.sum_filter] at hreg
    have hq_bd := prob_not_quietSlice_le d l N hpw0 hpw1 hq0 hq1 T t
    calc (∑ ex : Exposure d l N, if G ex ∧ ¬ isGoodSlice d l N A x ex t then expProb d l N p_sw q T ex else 0)
        ≤ (∑ ex : Exposure d l N, if G ex ∧ ¬ isRegularAt d l A x (expBlocked ex (t.val * K_edge d l)) then
            expProb d l N p_sw q T ex else 0) +
          (∑ ex : Exposure d l N, if ¬ isQuietSlice ex t then expProb d l N p_sw q T ex else 0) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun ex _ => hsplit ex
      _ ≤ Δ_A + (d : ℝ) * (V d l : ℝ) * p_sw := add_le_add hreg hq_bd
  calc ∑ ex : Exposure d l N, (if G ex ∧ ¬ isTimeGood d l N A x ex then expProb d l N p_sw q T ex else 0)
      ≤ ∑ ex : Exposure d l N, (100 / (N : ℝ)) * ∑ t : Fin N,
          if G ex ∧ ¬ isGoodSlice d l N A x ex t then expProb d l N p_sw q T ex else 0 :=
        Finset.sum_le_sum fun ex _ => hmarkov ex
    _ = (100 / (N : ℝ)) * ∑ t : Fin N, ∑ ex : Exposure d l N,
          if G ex ∧ ¬ isGoodSlice d l N A x ex t then expProb d l N p_sw q T ex else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (100 / (N : ℝ)) * ∑ _t : Fin N, (Δ_A + (d : ℝ) * (V d l : ℝ) * p_sw) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hslice_t t) (by positivity)
    _ = 100 * Δ_A + 100 * (d : ℝ) * (V d l : ℝ) * p_sw := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hNpos]

/-- Sum of quiet-slice `fineHoleDirichlet` over middle slices `u ∈ I_mid`
for backward or forward propagation of `extH0 ex g`, bounded by `dirichletForm U g`. -/
lemma sum_mid_quiet_dirichlet_le {d l N : ℕ} {T : Finset (X d l)}
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex)
    {p a : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (g : H0 ex → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (isBwd : Bool) :
    let I_mid : Finset (Fin N) := univ.filter (fun u : Fin N => N / 3 ≤ u.val ∧ u.val ≤ 2 * N / 3)
    let U : Matrix (H0 ex) (H0 ex) ℝ := a • (expKernel ex hval p)ᵀ
    let Y : Fin N → X d l → ℝ := fun u =>
      if isBwd then applyPhysSteps ex p (stepRange d l N (u.val * K_edge d l) (M_steps d l N)).reverse (extH0 ex g)
      else applyPhysSteps ex p (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex g)
    ∑ u ∈ I_mid, (if isQuietSlice ex u then
        fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) else 0) ≤
      (8 / p) * dirichletForm U g + 160 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 2 := by
  intro I_mid U Y
  have hp1 : p ≤ 1 := by linarith
  have hvg0 : ∀ z, 0 ≤ extH0 ex g z := fun z => by unfold extH0; split_ifs; exact hg0 _; exact le_rfl
  have hvg1 : ∀ z, extH0 ex g z ≤ 1 := fun z => by unfold extH0; split_ifs; exact hg1 _; exact zero_le_one
  let Y_end : Fin N → X d l → ℝ := fun u =>
    if isBwd then applyPhysSteps ex p (stepRange d l N ((u.val + 1) * K_edge d l) (M_steps d l N)).reverse (extH0 ex g)
    else applyPhysSteps ex p (stepRange d l N 0 ((u.val + 1) * K_edge d l)) (extH0 ex g)
  let slDrop : Fin N → ℝ := fun u =>
    if isBwd then
      (∑ z : X d l, (Y_end u z) ^ 2) - (∑ z : X d l, (Y u z) ^ 2)
    else
      (∑ z : X d l, (Y u z) ^ 2) - (∑ z : X d l, (Y_end u z) ^ 2)
  have hslDrop_nn : ∀ u : Fin N, 0 ≤ slDrop u := by
    intro u; dsimp only [slDrop, Y, Y_end]; cases isBwd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [stepRange_append d l N (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ u.val)),
        applyPhysSteps_append]
      linarith [applyPhysSteps_l2_le ex (le_of_lt hp0) hp1
        (stepRange d l N (u.val * K_edge d l) ((u.val + 1) * K_edge d l))
        (applyPhysSteps ex p (stepRange d l N 0 (u.val * K_edge d l)) (extH0 ex g))]
    · simp only [↓reduceIte]
      rw [stepRange_append d l N (Nat.mul_le_mul_right _ (Nat.le_succ u.val)) (Nat.mul_le_mul_right _ u.isLt),
        List.reverse_append, applyPhysSteps_append]
      linarith [applyPhysSteps_l2_le ex (le_of_lt hp0) hp1
        (stepRange d l N (u.val * K_edge d l) ((u.val + 1) * K_edge d l)).reverse
        (applyPhysSteps ex p (stepRange d l N ((u.val + 1) * K_edge d l) (M_steps d l N)).reverse (extH0 ex g))]
  have hquiet_u : ∀ u : Fin N, isQuietSlice ex u →
      (p / 4) * fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) -
        40 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 ≤ slDrop u := by
    intro u hq
    cases hb : isBwd
    · have hY0 : ∀ z, 0 ≤ Y u z := fun z => by
        dsimp only [Y]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact applyPhysSteps_nonneg ex (le_of_lt hp0) hp1 _ hvg0 z
      have hY1 : ∀ z, Y u z ≤ 1 := fun z => by
        dsimp only [Y]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact applyPhysSteps_le_const ex (le_of_lt hp0) hp1 _ hvg1 z
      have hd := quietSlice_dirichlet_diss_le ex hval u hq (le_of_lt hp0) hp_half (sliceList d l N u)
        (stepRange_nodup _ _ _ _ _) (fun _ => Iff.rfl) 0 (0 : X d l) false (Y u) hY0 hY1 (fun h => by cases h)
      have hnext : applyPhysSteps ex p (sliceList d l N u) (Y u) = Y_end u := by
        dsimp only [Y, Y_end, sliceList]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [← applyPhysSteps_append, ← stepRange_append d l N (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ u.val))]
      simp only [Bool.false_eq_true, ↓reduceIte, hnext] at hd
      have hdir_nn := fineHoleDirichlet_nonneg d l (expBlocked ex (u.val * K_edge d l)) (Y u)
      have herr_nn : 0 ≤ (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by positivity
      dsimp only [slDrop]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · have hYe0 : ∀ z, 0 ≤ Y_end u z := fun z => by
        dsimp only [Y_end]; simp only [hb, ↓reduceIte]
        exact applyPhysSteps_nonneg ex (le_of_lt hp0) hp1 _ hvg0 z
      have hYe1 : ∀ z, Y_end u z ≤ 1 := fun z => by
        dsimp only [Y_end]; simp only [hb, ↓reduceIte]
        exact applyPhysSteps_le_const ex (le_of_lt hp0) hp1 _ hvg1 z
      have hd := quietSlice_dirichlet_diss_le ex hval u hq (le_of_lt hp0) hp_half (sliceList d l N u).reverse
        (List.nodup_reverse.mpr (stepRange_nodup _ _ _ _ _)) (fun _ => List.mem_reverse)
        0 (0 : X d l) false (Y_end u) hYe0 hYe1 (fun h => by cases h)
      have hprev : applyPhysSteps ex p (sliceList d l N u).reverse (Y_end u) = Y u := by
        dsimp only [Y, Y_end, sliceList]; simp only [hb, ↓reduceIte]
        rw [← applyPhysSteps_append, ← List.reverse_append,
          ← stepRange_append d l N (Nat.mul_le_mul_right _ (Nat.le_succ u.val)) (Nat.mul_le_mul_right _ u.isLt)]
      simp only [Bool.false_eq_true, ↓reduceIte, hprev] at hd
      have hcmp : fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) ≤
          2 * fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y_end u) +
            32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 2 := by
        unfold fineHoleDirichlet
        have hosc : ∀ z : X d l, |Y u z - Y_end u z| ≤ 2 * (d : ℝ) * p := fun z => by
          rw [← hprev]
          exact quietSlice_osc_bound ex u hq (le_of_lt hp0) hp1 (sliceList d l N u).reverse
            (List.nodup_reverse.mpr (stepRange_nodup _ _ _ _ _)) (fun m hm => List.mem_reverse.mp hm)
            0 (0 : X d l) false (Y_end u) hYe0 hYe1 (fun h => by cases h) z
        have hpt : ∀ (a : X d l) (j : Fin d),
            (Y u a - Y u (a + eVecT d (l + 3) j)) ^ 2 ≤
              2 * (Y_end u a - Y_end u (a + eVecT d (l + 3) j)) ^ 2 + 32 * (d : ℝ) ^ 2 * p ^ 2 := by
          intro a j
          set b := a + eVecT d (l + 3) j
          set d1 := Y u a - Y_end u a; set d2 := Y u b - Y_end u b
          have h1sq : d1 ^ 2 ≤ 4 * (d : ℝ) ^ 2 * p ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg d1) (hosc a) 2; rw [sq_abs] at this; nlinarith
          have h2sq : d2 ^ 2 ≤ 4 * (d : ℝ) ^ 2 * p ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg d2) (hosc b) 2; rw [sq_abs] at this; nlinarith
          have heq : Y u a - Y u b = (Y_end u a - Y_end u b) + (d1 - d2) := by dsimp only [d1, d2]; ring
          rw [heq]; nlinarith [sq_nonneg ((Y_end u a - Y_end u b) - (d1 - d2)), sq_nonneg (d1 + d2)]
        have hsum_const : ∑ _a : X d l, ∑ _j : Fin d, (32 * (d : ℝ) ^ 2 * p ^ 2) =
            32 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, card_X, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [← hsum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro a _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro j _
        split_ifs
        · exact hpt a j
        · positivity
      have hmul := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ p / 4 by linarith)
      dsimp only [slDrop]; simp only [hb, ↓reduceIte]
      linarith
  have htele_sum : ∑ u : Fin N, slDrop u ≤ 2 * dirichletForm U g := by
    let F : ℕ → ℝ := fun k =>
      if isBwd then
        ∑ z : X d l, (applyPhysSteps ex p (stepRange d l N (k * K_edge d l) (M_steps d l N)).reverse (extH0 ex g) z) ^ 2
      else
        ∑ z : X d l, (applyPhysSteps ex p (stepRange d l N 0 (k * K_edge d l)) (extH0 ex g) z) ^ 2
    have htele : ∀ (n : ℕ) (hn : n ≤ N),
        ∑ u : Fin n, slDrop ⟨u.val, lt_of_lt_of_le u.isLt hn⟩ =
          if isBwd then F n - F 0 else F 0 - F n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n' ih =>
        intro hn'
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hn')]
        simp only [slDrop, Y, Y_end, F]
        cases isBwd <;> simp
    have hfull := htele N le_rfl
    have hsum_eq : ∑ u : Fin N, slDrop u = if isBwd then F N - F 0 else F 0 - F N := hfull
    rw [hsum_eq]
    have hnorm_ext : ∀ w : H0 ex → ℝ, ∑ z : X d l, (extH0 ex w z) ^ 2 = ∑ x : H0 ex, (w x) ^ 2 := by
      intro w
      rw [← Finset.sum_subset (filter_subset (fun z : X d l => z ∈ expHoles ex 0) univ)]
      · symm
        refine Finset.sum_bij (fun (x : H0 ex) _ => x.1)
          (fun x _ => mem_filter.mpr ⟨mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (mem_filter.mp hz).2⟩, mem_univ _, rfl⟩)
          (fun x _ => by simp [extH0, x.2])
      · intro z _ hnot
        have hz : z ∉ expHoles ex 0 := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp [extH0, hz]
    cases hb : isBwd
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, F, zero_mul, stepRange_nil, applyPhysSteps]
      change (∑ z : X d l, (extH0 ex g z) ^ 2) -
          (∑ z : X d l, (applyPhysSteps ex p (stepRange d l N 0 (M_steps d l N)) (extH0 ex g) z) ^ 2) ≤ _
      rw [stepRange_full, applyPhysSteps_full_fwd_eq ex hval p g, hnorm_ext, hnorm_ext]
      have h7 := eq7_l2_diff_identity U g
      have hsq : ∑ x : H0 ex, (U *ᵥ g) x ^ 2 = a ^ 2 * ∑ x : H0 ex, ((expKernel ex hval p)ᵀ *ᵥ g) x ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        simp [U, Matrix.smul_mulVec]; ring
      have ha_sq : a ^ 2 ≤ 1 := by nlinarith
      have hnn1 : 0 ≤ ∑ x : H0 ex, ((expKernel ex hval p)ᵀ *ᵥ g) x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ x : H0 ex, (g x - (U *ᵥ g) x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · simp only [hb, ↓reduceIte, F, zero_mul]
      change (∑ z : X d l, (applyPhysSteps ex p (stepRange d l N (M_steps d l N) (M_steps d l N)).reverse (extH0 ex g) z) ^ 2) -
          (∑ z : X d l, (applyPhysSteps ex p (stepRange d l N 0 (M_steps d l N)).reverse (extH0 ex g) z) ^ 2) ≤ _
      rw [stepRange_nil, List.reverse_nil, applyPhysSteps, stepRange_full,
        applyPhysSteps_full_bwd_eq ex hval p g, hnorm_ext, hnorm_ext]
      have h7 := eq7_l2_diff_identity Uᵀ g
      rw [dirichletForm_transpose] at h7
      have hsq : ∑ x : H0 ex, (Uᵀ *ᵥ g) x ^ 2 = a ^ 2 * ∑ x : H0 ex, (expKernel ex hval p *ᵥ g) x ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        simp [U, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mulVec]; ring
      have ha_sq : a ^ 2 ≤ 1 := by nlinarith
      have hnn1 : 0 ≤ ∑ x : H0 ex, (expKernel ex hval p *ᵥ g) x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ x : H0 ex, (g x - (Uᵀ *ᵥ g) x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
  have hsum_mid : (p / 4) * ∑ u ∈ I_mid, (if isQuietSlice ex u then
        fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) else 0) ≤
      (∑ u : Fin N, slDrop u) + 40 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by
    have h1 : (p / 4) * ∑ u ∈ I_mid, (if isQuietSlice ex u then
          fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) else 0) ≤
        ∑ u ∈ I_mid, (slDrop u + 40 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro u _
      by_cases hq : isQuietSlice ex u
      · simp only [hq, ↓reduceIte]; linarith [hquiet_u u hq]
      · simp only [hq, ↓reduceIte, mul_zero]; linarith [hslDrop_nn u, show (0 : ℝ) ≤ 40 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 by positivity]
    have h2 : ∑ u ∈ I_mid, (slDrop u + 40 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) ≤
        ∑ u : Fin N, (slDrop u + 40 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) :=
      Finset.sum_le_univ_sum_of_nonneg fun u => by linarith [hslDrop_nn u, show (0 : ℝ) ≤ 40 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 by positivity]
    have h2_rhs : ∑ u : Fin N, (slDrop u + 40 * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) =
        (∑ u : Fin N, slDrop u) + 40 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h2_rhs] at h2
    linarith
  have hmul4 : ∑ u ∈ I_mid, (if isQuietSlice ex u then
        fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) else 0) =
      (4 / p) * ((p / 4) * ∑ u ∈ I_mid, (if isQuietSlice ex u then
        fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) else 0)) := by
    field_simp [ne_of_gt hp0]
  rw [hmul4]
  calc (4 / p) * ((p / 4) * ∑ u ∈ I_mid, (if isQuietSlice ex u then
          fineHoleDirichlet d l (expBlocked ex (u.val * K_edge d l)) (Y u) else 0))
      ≤ (4 / p) * (2 * dirichletForm U g + 40 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (8 / p) * dirichletForm U g + 160 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 2 := by
        field_simp [ne_of_gt hp0]; ring


end Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase
