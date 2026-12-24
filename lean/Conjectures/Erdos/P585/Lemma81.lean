import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.LoopErasedWalk
import Conjectures.Erdos.P585.Lemma81Step

/-!
# Section 8 Lemma 8.1: Separating Ends via Posa Rotations

Unconditional formalization of Lemma 8.1 (pages 14-15 of 2612.05410v1):
proves `theorem lemma81_main : Spec.Prop_Lemma81` unconditionally by assembling
the sequential Posa-rotation trials from `Lemma81Step` into the multi-tracker
rejection-sampling survival theorem `lemma8_1_rejection_sampling_survival` from
`Sec678Engine`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical
open Finset SimpleGraph

/-! ## Section 1: Bundled Context and History-Replay Definitions -/

/-- Global history state after processing a initial of original end labels. -/
structure HistState (V : Type) (W : Finset V) (L : ℕ) where
  F : SimpleGraph W
  pos : Fin L → Option W
  forb : Finset V

/-- Core invariant maintained across every history (including zero-probability ones). -/
def CoreHistInv {V : Type} [Fintype V] [DecidableEq V] {W : Finset V} {L : ℕ}
    (G : SimpleGraph W) (orig : Fin L → W) (t : ℕ) (S : HistState V W L) : Prop :=
  S.F ≤ G ∧
  LinFor S.F ∧
  (∀ z : W, degCl S.F z + labelCount S.pos z = 2) ∧
  (∀ j : Fin L, t ≤ j.1 → S.pos j = some (orig j) ∨ S.pos j = none)

/-- Bundled fixed data and hypotheses for a single instance of Lemma 8.1. -/
structure L81Ctx where
  d : ℕ
  T : ℝ
  V : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  nonemptyV : Nonempty V
  H : SimpleGraph V
  decAdjH : DecidableRel H.Adj
  L_part : Set V
  R_part : Set V
  decL : DecidablePred (· ∈ L_part)
  decR : DecidablePred (· ∈ R_part)
  W : Finset V
  F₀ : SimpleGraph W
  decAdjF0 : DecidableRel F₀.Adj
  A₁ : Finset V
  A₂ : Finset V
  Rel : V → V → Prop
  decRel : DecidableRel Rel
  hd : 2 ^ 40 ≤ d
  hT : max (d : ℝ) 100 ≤ T
  hbip : BipartiteParts H L_part R_part
  hcardV : (Fintype.card V : ℝ) ≤ Real.exp T
  hgirth : Spec.girthGt H (Nat.ceil ((10 ^ 12 : ℝ) * Real.log T))
  hB : ConditionB H L_part R_part (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ)))
  hWne : W.Nonempty
  hminDeg : ∀ w : W, (d : ℝ) / 2 ≤ ((Spec.induceFinset H W).degree w : ℝ)
  hF₀_le : F₀ ≤ Spec.induceFinset H W
  hF₀_lin : Spec.IsLinearForest F₀
  hF₀_ends : ((Spec.endSet F₀).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆ A₁ ∪ A₂
  hF₀_noiso : ∀ w : W, F₀.degree w ≠ 0
  hA₁ : ∀ x : V, ((A₁ ∩ Spec.ballFinset H x (2 * Spec.sec6_t1 d T)).card : ℝ) ≤
    (d : ℝ) ^ ((Spec.sec6_t1 d T : ℝ) / 4)
  hA₂ : ∀ x : V, ((A₂ ∩ Spec.ballFinset H x (2 * Spec.sec6_t2 d T)).card : ℝ) ≤
    (d : ℝ) ^ ((Spec.sec6_t2 d T : ℝ) / 4)
  hRel_refl : ∀ x : V, Rel x x
  hRel_symm : ∀ x y : V, Rel x y → Rel y x
  hRel_deg : ∀ x : V, (Finset.univ.filter (fun y => Rel x y)).card ≤ (Spec.sec6_K d T) ^ 2000

namespace L81Ctx

instance instFintypeV (c : L81Ctx) : Fintype c.V := c.fintypeV
instance instDecEqV (c : L81Ctx) : DecidableEq c.V := c.decEqV
instance instNonemptyV (c : L81Ctx) : Nonempty c.V := c.nonemptyV
instance instDecAdjH (c : L81Ctx) : DecidableRel c.H.Adj := c.decAdjH
instance instDecL (c : L81Ctx) : DecidablePred (· ∈ c.L_part) := c.decL
instance instDecR (c : L81Ctx) : DecidablePred (· ∈ c.R_part) := c.decR
instance instDecAdjF0 (c : L81Ctx) : DecidableRel c.F₀.Adj := c.decAdjF0
instance instDecRel (c : L81Ctx) : DecidableRel c.Rel := c.decRel

variable (c : L81Ctx)

abbrev G : SimpleGraph c.W := Spec.induceFinset c.H c.W

noncomputable def wDef : c.W := ⟨c.hWne.choose, c.hWne.choose_spec⟩

noncomputable abbrev u : ℕ := Spec.sec6_u c.d c.T
noncomputable abbrev K : ℕ := Spec.sec6_K c.d c.T
noncomputable abbrev t1 : ℕ := Spec.sec6_t1 c.d c.T
noncomputable abbrev t2 : ℕ := Spec.sec6_t2 c.d c.T
noncomputable abbrev s : ℕ := 10000 * c.u
noncomputable abbrev alpha : ℝ := (5 / (c.d : ℝ)) ^ c.s
noncomputable abbrev stepB : ℝ := 1 / c.T ^ 2

noncomputable def numEnds : ℕ := (Spec.endSet c.F₀).card

noncomputable def eEnd : Fin c.numEnds ≃ {w : c.W // w ∈ Spec.endSet c.F₀} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (Spec.endSet c.F₀))).symm

noncomputable def orig (j : Fin c.numEnds) : c.W := (c.eEnd j).1

noncomputable def trialLen (j : Fin c.numEnds) : ℕ :=
  if (c.orig j).1 ∈ c.A₁ then c.t1 else c.t2

noncomputable def trialLenNat (t : ℕ) : ℕ :=
  if ht : t < c.numEnds then c.trialLen ⟨t, ht⟩ else 0

def relSet (x : c.V) : Finset c.V :=
  Finset.univ.filter (fun y => c.Rel x y)

abbrev Outcome : Type := Fin c.t2 → c.W

lemma alpha_nonneg : 0 ≤ c.alpha := by
  unfold alpha; positivity

lemma stepB_pos : 0 < c.stepB := by
  unfold stepB
  have h100 : (100 : ℝ) ≤ c.T := le_trans (le_max_right _ _) c.hT
  positivity

lemma d_ge_one : 1 ≤ c.d := le_trans (by norm_num) c.hd

lemma s_le_t1 : c.s ≤ c.t1 := by
  unfold s t1 u Spec.sec6_t1; omega

lemma t1_le_t2 : c.t1 ≤ c.t2 := by
  unfold t1 t2 Spec.sec6_t2; omega

lemma s_le_t2 : c.s ≤ c.t2 := le_trans c.s_le_t1 c.t1_le_t2

lemma trialLenNat_le (t : ℕ) : c.trialLenNat t ≤ c.t2 := by
  unfold trialLenNat
  split_ifs with ht
  · unfold trialLen
    split_ifs
    · exact c.t1_le_t2
    · exact le_rfl
  · exact Nat.zero_le _

lemma trialLen_ge_s (j : Fin c.numEnds) : c.s ≤ c.trialLen j := by
  unfold trialLen
  split_ifs
  · exact c.s_le_t1
  · exact c.s_le_t2

lemma girth_k {k : ℕ} (hk : k ≤ c.t2) (x : c.V) (p : c.H.Walk x x) (hp : p.IsCycle) :
    2 * (2 * k) < p.length := by
  have h4 := lt_trans (l81_four_mul_t2_lt_girth c.hd c.hT) (c.hgirth x p hp)
  have ht2 : c.t2 = Spec.sec6_t2 c.d c.T := rfl
  omega

lemma host_deg_le (x : c.V) : c.H.degree x ≤ 2 * c.d :=
  l81_host_degree_le_two_mul_d c.H c.L_part c.R_part c.hd c.hbip c.hB x

lemma degCl_G_ge (w : c.W) : (c.d : ℝ) / 2 ≤ (degCl c.G w : ℝ) := by
  rw [degCl_eq_degree]
  exact c.hminDeg w

lemma orig_inj : Function.Injective c.orig :=
  Subtype.val_injective.comp c.eEnd.injective

lemma orig_mem_endSet (j : Fin c.numEnds) : c.orig j ∈ Spec.endSet c.F₀ :=
  (c.eEnd j).2

lemma orig_mem_A (j : Fin c.numEnds) : (c.orig j).1 ∈ c.A₁ ∪ c.A₂ :=
  c.hF₀_ends (Finset.mem_map.mpr ⟨c.orig j, c.orig_mem_endSet j, rfl⟩)

lemma relSet_card_le (x : c.V) : (c.relSet x).card ≤ ((Spec.sec6_K c.d c.T) ^ 2000) :=
  c.hRel_deg x

noncomputable def initStep (t : ℕ) (S : HistState c.V c.W c.numEnds) : StepState c.W c.numEnds :=
  if ht : t < c.numEnds then
    match S.pos ⟨t, ht⟩ with
    | none => .done S.F S.pos
    | some w => .active S.F S.pos ⟨t, ht⟩ w none
  else .done S.F S.pos

noncomputable def trialEnd (t : ℕ) (S : HistState c.V c.W c.numEnds) (a : c.Outcome) :
    StepState c.W c.numEnds :=
  runK c.G (c.trialLenNat t) (c.initStep t S) (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a)

noncomputable def rawProbOf (t : ℕ) (S : HistState c.V c.W c.numEnds) (a : c.Outcome) : ℝ :=
  if ∀ i : Fin c.t2, c.trialLenNat t ≤ i.1 → a i = c.wDef then
    probK c.G c.wDef (c.trialLenNat t) (c.initStep t S)
      (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a)
  else 0

noncomputable def nextHist (t : ℕ) (S : HistState c.V c.W c.numEnds) (a : c.Outcome) :
    HistState c.V c.W c.numEnds :=
  if 0 < c.rawProbOf t S a then
    let endSt := c.trialEnd t S a
    ⟨endSt.forest, endSt.pos,
      match endSt.completedAt with
      | none => S.forb
      | some z => S.forb ∪ c.relSet z.1⟩
  else S

noncomputable def initHist : HistState c.V c.W c.numEnds :=
  ⟨c.F₀, fun j => some (c.orig j), ∅⟩

noncomputable def replay :
    (t : ℕ) → (Fin t → c.Outcome) → HistState c.V c.W c.numEnds
  | 0, _ => c.initHist
  | t + 1, h => c.nextHist t (replay t (Fin.init h)) (h (Fin.last t))

noncomputable def K_raw (t : ℕ) (h : Fin t → c.Outcome) (a : c.Outcome) : ℝ :=
  c.rawProbOf t (c.replay t h) a

noncomputable def rawDelta (y : c.V) (t : ℕ) (h : Fin t → c.Outcome) (a : c.Outcome) : ℝ :=
  if 0 < c.rawProbOf t (c.replay t h) a then
    match (c.trialEnd t (c.replay t h) a).completedAt with
    | none => 0
    | some z => c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)
  else 0

def stopped (t : ℕ) (h : Fin t → c.Outcome) : Prop :=
  ∃ y : c.V, (1 / 3 : ℝ) ≤ ∑ r : Fin t, c.rawDelta y r.1 (histPrefix h r) (h r)

noncomputable def delta (y : c.V) (t : ℕ) (h : Fin t → c.Outcome) (a : c.Outcome) : ℝ :=
  if c.stopped t h then 0 else c.rawDelta y t h a

noncomputable def accSet (t : ℕ) (h : Fin t → c.Outcome) : Finset c.Outcome :=
  Finset.univ.filter (fun a =>
    match (c.trialEnd t (c.replay t h) a).completedAt with
    | none => True
    | some z => z.1 ∉ (c.replay t h).forb)

noncomputable def piBar (t : ℕ) (v : c.V) : ℝ :=
  if ht : t < c.numEnds then
    if v ∈ Spec.ballFinset c.H (c.orig ⟨t, ht⟩).1 (2 * c.trialLen ⟨t, ht⟩) then
      (5 / (c.d : ℝ)) ^ (c.trialLen ⟨t, ht⟩)
    else 0
  else 0

noncomputable def muBound (y : c.V) (t : ℕ) : ℝ :=
  c.alpha * ∑ x ∈ Spec.ballFinset c.H y (2 * c.s), ∑ v ∈ c.relSet x, c.piBar t v

/-! ## Section 2: Core Invariants, Kernel Normalization, and Acceptance Probability -/

lemma init_core : CoreHistInv c.G c.orig 0 c.initHist := by
  refine ⟨c.hF₀_le, (linFor_iff_spec c.F₀).mpr c.hF₀_lin, ?_, fun _ _ => Or.inl rfl⟩
  intro w
  change degCl c.F₀ w + labelCount (fun j => some (c.orig j)) w = 2
  rw [degCl_eq_degree]
  by_cases hmem : w ∈ Spec.endSet c.F₀
  · have hw1 : c.F₀.degree w = 1 := (Finset.mem_filter.mp hmem).2
    let j₀ : Fin c.numEnds := c.eEnd.symm ⟨w, hmem⟩
    have hfilt : Finset.univ.filter (fun j : Fin c.numEnds => some (c.orig j) = some w) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Option.some.injEq]
      constructor
      · intro h
        have hsub : c.eEnd j = ⟨w, hmem⟩ := Subtype.ext h
        simpa [j₀] using congrArg c.eEnd.symm hsub
      · intro h
        subst h
        simp [orig, j₀]
    have hlbl : labelCount (fun j => some (c.orig j)) w = 1 := by
      unfold labelCount
      rw [hfilt, Finset.card_singleton]
    omega
  · have hw_ne1 : c.F₀.degree w ≠ 1 := by
      intro h1
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩)
    have hw_ne0 : c.F₀.degree w ≠ 0 := c.hF₀_noiso w
    have hw_le2 : c.F₀.degree w ≤ 2 := c.hF₀_lin.2 w
    have hfilt : Finset.univ.filter (fun j : Fin c.numEnds => some (c.orig j) = some w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ heq
      exact hmem ((Option.some.inj heq) ▸ c.orig_mem_endSet j)
    have hlbl : labelCount (fun j => some (c.orig j)) w = 0 := by
      unfold labelCount
      rw [hfilt, Finset.card_empty]
    omega

lemma initStep_inv {t : ℕ} (ht : t < c.numEnds) {S : HistState c.V c.W c.numEnds}
    (hcore : CoreHistInv c.G c.orig t S) :
    StepStateInv c.G ⟨t, ht⟩ (c.initStep t S) := by
  rcases hcore with ⟨hFG, hFlin, hdl, _⟩
  unfold initStep
  simp only [ht, ↓reduceDIte]
  cases hpos : S.pos ⟨t, ht⟩ with
  | none => exact ⟨hFG, hFlin, hdl, hpos⟩
  | some w => exact ⟨rfl, hFG, hFlin, hdl, hpos⟩

private lemma histPrefix_init {α : Type*} {t : ℕ} (h : Fin (t + 1) → α) (r : Fin t) :
    histPrefix (Fin.init h) r = histPrefix h r.castSucc := by
  ext i; rfl

lemma replay_inv : ∀ (t : ℕ) (h : Fin t → c.Outcome),
    CoreHistInv c.G c.orig t (c.replay t h) ∧
    ∀ y : c.V, c.alpha * (((c.replay t h).forb ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) ≤
      ∑ r : Fin t, c.rawDelta y r.1 (histPrefix h r) (h r)
  | 0, _ => ⟨c.init_core, fun _ => by simp [replay, initHist]⟩
  | t + 1, h => by
    obtain ⟨hcore_t, hforb_t⟩ := replay_inv t (Fin.init h)
    dsimp only [replay]
    set S := c.replay t (Fin.init h)
    set a := h (Fin.last t)
    have hsum_split : ∀ y : c.V,
        ∑ r : Fin (t + 1), c.rawDelta y r.1 (histPrefix h r) (h r) =
          (∑ r : Fin t, c.rawDelta y r.1 (histPrefix (Fin.init h) r) (Fin.init h r)) +
            c.rawDelta y t (Fin.init h) a := by
      intro y
      rw [Fin.sum_univ_castSucc]
      rfl
    have hraw_nn : ∀ y : c.V, 0 ≤ c.rawDelta y t (Fin.init h) a := by
      intro y
      unfold rawDelta
      split_ifs
      · cases (c.trialEnd t S a).completedAt with
        | none => exact le_rfl
        | some z => exact mul_nonneg c.alpha_nonneg (Nat.cast_nonneg _)
      · exact le_rfl
    by_cases hpos : 0 < c.rawProbOf t S a
    · have hprobK_pos : 0 < probK c.G c.wDef (c.trialLenNat t) (c.initStep t S)
          (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a) := by
        unfold rawProbOf at hpos
        by_contra hnp
        split_ifs at hpos with htc
        · exact hnp hpos
        · linarith
      unfold nextHist
      simp only [hpos, ↓reduceIte]
      have hcore_next : CoreHistInv c.G c.orig (t + 1)
          ⟨(c.trialEnd t S a).forest, (c.trialEnd t S a).pos,
            match (c.trialEnd t S a).completedAt with
            | none => S.forb
            | some z => S.forb ∪ c.relSet z.1⟩ := by
        by_cases ht : t < c.numEnds
        · have hinv_st := c.initStep_inv ht hcore_t
          obtain ⟨hinv_end, hpos_other⟩ :=
            runK_preserves_inv c.G c.wDef (c.trialLenNat t) (c.initStep t S)
              (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a) hinv_st hprobK_pos
          have hinv_fields : (c.trialEnd t S a).forest ≤ c.G ∧
              LinFor (c.trialEnd t S a).forest ∧
              ∀ z : c.W, degCl (c.trialEnd t S a).forest z + labelCount (c.trialEnd t S a).pos z = 2 := by
            cases hst_end : c.trialEnd t S a with
            | done F' pos' =>
              change StepStateInv c.G ⟨t, ht⟩ (c.trialEnd t S a) at hinv_end
              rw [hst_end] at hinv_end
              exact ⟨hinv_end.1, hinv_end.2.1, hinv_end.2.2.1⟩
            | active F' pos' j' w' prev' =>
              change StepStateInv c.G ⟨t, ht⟩ (c.trialEnd t S a) at hinv_end
              rw [hst_end] at hinv_end
              exact ⟨hinv_end.2.1, hinv_end.2.2.1, hinv_end.2.2.2.1⟩
          refine ⟨hinv_fields.1, hinv_fields.2.1, hinv_fields.2.2, ?_⟩
          intro j hj
          have hne : j ≠ ⟨t, ht⟩ := fun heq => by
            have hval : j.1 = t := congrArg Fin.val heq
            omega
          have hinit_pos : (c.initStep t S).pos j = S.pos j := by
            unfold initStep
            simp only [ht, ↓reduceDIte]
            cases S.pos ⟨t, ht⟩ <;> rfl
          rcases hpos_other j hne with heq | hnone
          · change (c.trialEnd t S a).pos j = (c.initStep t S).pos j at heq
            dsimp only
            rw [heq, hinit_pos]
            exact hcore_t.2.2.2 j (by omega)
          · exact Or.inr hnone
        · have hend_eq : c.trialEnd t S a = .done S.F S.pos := by
            unfold trialEnd initStep
            simp only [ht, ↓reduceDIte]
            exact runK_done c.G S.F S.pos _ _
          rw [hend_eq]
          exact ⟨hcore_t.1, hcore_t.2.1, hcore_t.2.2.1, fun j hj => hcore_t.2.2.2 j (by omega)⟩
      refine ⟨hcore_next, fun y => ?_⟩
      rw [hsum_split y]
      have hraw_eq : c.rawDelta y t (Fin.init h) a =
          match (c.trialEnd t S a).completedAt with
          | none => 0
          | some z => c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) := by
        unfold rawDelta
        simp [S, hpos]
      rw [hraw_eq]
      cases hca : (c.trialEnd t S a).completedAt with
      | none =>
        have hft := hforb_t y
        linarith
      | some z =>
        have hcard_un : ((S.forb ∪ c.relSet z.1) ∩ Spec.ballFinset c.H y (2 * c.s)).card ≤
            (S.forb ∩ Spec.ballFinset c.H y (2 * c.s)).card +
              (c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card := by
          rw [Finset.union_inter_distrib_right]
          exact Finset.card_union_le _ _
        have hcard_r : (((S.forb ∪ c.relSet z.1) ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) ≤
            ((S.forb ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) +
              ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) := by
          exact_mod_cast hcard_un
        have hft := hforb_t y
        have hα := c.alpha_nonneg
        nlinarith
    · unfold nextHist
      simp only [hpos, ↓reduceIte]
      refine ⟨⟨hcore_t.1, hcore_t.2.1, hcore_t.2.2.1, fun j hj => hcore_t.2.2.2 j (by omega)⟩, fun y => ?_⟩
      rw [hsum_split y]
      linarith [hforb_t y, hraw_nn y]

lemma K_raw_nonneg (t : ℕ) (h : Fin t → c.Outcome) (a : c.Outcome) : 0 ≤ c.K_raw t h a := by
  unfold K_raw rawProbOf
  split_ifs
  · exact probK_nonneg c.G c.wDef _ _ _
  · exact le_rfl

lemma K_raw_sum_one (t : ℕ) (h : Fin t → c.Outcome) : ∑ a : c.Outcome, c.K_raw t h a = 1 := by
  unfold K_raw rawProbOf
  rw [sum_tailConst_eq (c.trialLenNat_le t) c.wDef]
  by_cases ht : t < c.numEnds
  · exact probK_sum_eq_one c.G c.wDef c.hd c.degCl_G_ge (c.trialLenNat t)
      (c.initStep t (c.replay t h)) (c.initStep_inv ht (c.replay_inv t h).1)
  · have hlen0 : c.trialLenNat t = 0 := by simp [trialLenNat, ht]
    generalize hm : c.trialLenNat t = m
    rw [hlen0] at hm
    subst hm
    simp [probK]

lemma acc_ge_two_thirds (t : ℕ) (h : Fin t → c.Outcome) (hns : ¬ c.stopped t h) :
    (2 / 3 : ℝ) ≤ ∑ a ∈ c.accSet t h, c.K_raw t h a := by
  have hnot_stop : ∀ y : c.V, ∑ r : Fin t, c.rawDelta y r.1 (histPrefix h r) (h r) < 1 / 3 := by
    intro y
    by_contra hge
    push Not at hge
    exact hns ⟨y, hge⟩
  have hforb_bound : ∀ y : c.V,
      (5 / (c.d : ℝ)) ^ c.s * (((c.replay t h).forb ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) ≤ 1 / 3 :=
    fun y => le_trans ((c.replay_inv t h).2 y) (le_of_lt (hnot_stop y))
  by_cases ht : t < c.numEnds
  · have hinv_st := c.initStep_inv ht (c.replay_inv t h).1
    have hsk : c.s ≤ c.trialLenNat t := by
      unfold trialLenNat
      simp only [ht, ↓reduceDIte]
      exact c.trialLen_ge_s ⟨t, ht⟩
    have hrej_sum :
        ∑ a ∈ (c.accSet t h)ᶜ, c.K_raw t h a =
          ∑ a₁ : Fin (c.trialLenNat t) → c.W,
            probK c.G c.wDef (c.trialLenNat t) (c.initStep t (c.replay t h)) a₁ *
              rejectInd (c.replay t h).forb
                (runK c.G (c.trialLenNat t) (c.initStep t (c.replay t h)) a₁) := by
      have hcompl_eq :
          ∑ a ∈ (c.accSet t h)ᶜ, c.K_raw t h a =
            ∑ a : c.Outcome,
              if ∀ i : Fin c.t2, c.trialLenNat t ≤ i.1 → a i = c.wDef then
                probK c.G c.wDef (c.trialLenNat t) (c.initStep t (c.replay t h))
                  (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a) *
                rejectInd (c.replay t h).forb (c.trialEnd t (c.replay t h) a)
              else 0 := by
        have hstep : ∑ a ∈ (c.accSet t h)ᶜ, c.K_raw t h a =
            ∑ a : c.Outcome, if a ∈ (c.accSet t h)ᶜ then c.K_raw t h a else 0 := by
          symm
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hstep]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold K_raw rawProbOf accSet rejectInd
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hca : (c.trialEnd t (c.replay t h) a).completedAt with
        | none => simp
        | some z =>
          by_cases hzf : z.1 ∈ (c.replay t h).forb <;>
          by_cases htc : ∀ i : Fin c.t2, c.trialLenNat t ≤ i.1 → a i = c.wDef <;>
          simp [hzf, htc]
      rw [hcompl_eq]
      unfold trialEnd
      exact sum_tailConst_eq (c.trialLenNat_le t) c.wDef (fun a₁ =>
        probK c.G c.wDef (c.trialLenNat t) (c.initStep t (c.replay t h)) a₁ *
          rejectInd (c.replay t h).forb
            (runK c.G (c.trialLenNat t) (c.initStep t (c.replay t h)) a₁))
    have hrej_le : ∑ a ∈ (c.accSet t h)ᶜ, c.K_raw t h a ≤ 1 / 3 := by
      rw [hrej_sum]
      exact probK_reject_le_of_forb_bound c.H c.wDef c.hd hsk c.degCl_G_ge
        (c.girth_k c.s_le_t2) (c.replay t h).forb hforb_bound hinv_st
    have htot := c.K_raw_sum_one t h
    rw [← Finset.sum_add_sum_compl (c.accSet t h)] at htot
    linarith
  · have hacc_univ : c.accSet t h = Finset.univ := by
      ext a
      simp only [accSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hend : c.trialEnd t (c.replay t h) a = .done (c.replay t h).F (c.replay t h).pos := by
        unfold trialEnd initStep
        simp only [ht, ↓reduceDIte]
        exact runK_done c.G (c.replay t h).F (c.replay t h).pos _ _
      rw [hend]
      trivial
    rw [hacc_univ, c.K_raw_sum_one t h]
    norm_num

/-! ## Section 3: Increment Bounds, Equation (8.1), and Budget Verification -/

lemma piBar_nonneg (t : ℕ) (v : c.V) : 0 ≤ c.piBar t v := by
  unfold piBar
  split_ifs <;> positivity

lemma muBound_nonneg (y : c.V) (t : ℕ) : 0 ≤ c.muBound y t := by
  unfold muBound
  exact mul_nonneg c.alpha_nonneg
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun v _ => c.piBar_nonneg t v)

lemma delta_nonneg (y : c.V) (t : ℕ) (h : Fin t → c.Outcome) (a : c.Outcome) :
    0 ≤ c.delta y t h a := by
  unfold delta rawDelta
  split_ifs
  · exact le_rfl
  · cases (c.trialEnd t (c.replay t h) a).completedAt with
    | none => exact le_rfl
    | some z => exact mul_nonneg c.alpha_nonneg (Nat.cast_nonneg _)
  · exact le_rfl

lemma delta_le_stepB (y : c.V) (t : ℕ) (h : Fin t → c.Outcome) (a : c.Outcome) :
    c.delta y t h a ≤ c.stepB := by
  unfold delta rawDelta
  split_ifs
  · exact le_of_lt c.stepB_pos
  · cases hca : (c.trialEnd t (c.replay t h) a).completedAt with
    | none => exact le_of_lt c.stepB_pos
    | some z =>
      have hcard : (c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card ≤ ((Spec.sec6_K c.d c.T) ^ 2000) :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (c.relSet_card_le z.1)
      have hcr : ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) ≤
          (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) := by exact_mod_cast hcard
      have hbd : c.alpha * (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) ≤ c.stepB := by
        dsimp only [L81Ctx.alpha, L81Ctx.stepB, L81Ctx.s, L81Ctx.u]
        exact l81_alpha_K2000_le_inv_Tsq c.hd c.hT
      exact le_trans (mul_le_mul_of_nonneg_left hcr c.alpha_nonneg) hbd
  · exact le_of_lt c.stepB_pos

lemma delta_of_stopped (y : c.V) (t : ℕ) (h : Fin t → c.Outcome) (a : c.Outcome)
    (hs : c.stopped t h) : c.delta y t h a = 0 := by
  simp [delta, hs]

lemma raw_mean_le_mu (y : c.V) (t : ℕ) (h : Fin t → c.Outcome) :
    ∑ a : c.Outcome, c.K_raw t h a * c.delta y t h a ≤ c.muBound y t := by
  by_cases hs : c.stopped t h
  · have hzero : ∑ a : c.Outcome, c.K_raw t h a * c.delta y t h a = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [c.delta_of_stopped y t h a hs, mul_zero]
    rw [hzero]
    exact c.muBound_nonneg y t
  · by_cases ht : t < c.numEnds
    · set S := c.replay t h
      have hcore := (c.replay_inv t h).1
      rcases hcore.2.2.2 ⟨t, ht⟩ le_rfl with hpos_some | hpos_none
      · change S.pos ⟨t, ht⟩ = some (c.orig ⟨t, ht⟩) at hpos_some
        have hst_eq : c.initStep t S = .active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none := by
          unfold initStep
          simp only [ht, ↓reduceDIte, hpos_some]
        have hinv_st : StepStateInv c.G ⟨t, ht⟩ (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) := by
          rw [← hst_eq]
          exact c.initStep_inv ht hcore
        have hlen_eq : c.trialLenNat t = c.trialLen ⟨t, ht⟩ := by simp [trialLenNat, ht]
        have hcollapse :
            ∑ a : c.Outcome, c.K_raw t h a * c.delta y t h a =
              ∑ a₁ : Fin (c.trialLenNat t) → c.W,
                probK c.G c.wDef (c.trialLenNat t) (c.initStep t S) a₁ *
                  (match (runK c.G (c.trialLenNat t) (c.initStep t S) a₁).completedAt with
                  | none => 0
                  | some z => c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) := by
          have hite : ∀ a : c.Outcome,
              c.K_raw t h a * c.delta y t h a =
                if ∀ i : Fin c.t2, c.trialLenNat t ≤ i.1 → a i = c.wDef then
                  probK c.G c.wDef (c.trialLenNat t) (c.initStep t S)
                    (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a) *
                  (match (runK c.G (c.trialLenNat t) (c.initStep t S)
                    (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a)).completedAt with
                  | none => 0
                  | some z => c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ))
                else 0 := by
            intro a
            change c.rawProbOf t S a * (if c.stopped t h then 0 else c.rawDelta y t h a) = _
            simp only [hs, ↓reduceIte]
            change c.rawProbOf t S a *
              (if 0 < c.rawProbOf t S a then
                match (c.trialEnd t S a).completedAt with
                | none => 0
                | some z => c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)
              else 0) = _
            by_cases htc : ∀ i : Fin c.t2, c.trialLenNat t ≤ i.1 → a i = c.wDef
            · have hraw_eq : c.rawProbOf t S a =
                  probK c.G c.wDef (c.trialLenNat t) (c.initStep t S)
                    (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a) := by
                dsimp only [rawProbOf]
                split_ifs
                rfl
              rw [hraw_eq]
              split_ifs with hp
              · rfl
              · have h0 : probK c.G c.wDef (c.trialLenNat t) (c.initStep t S)
                    (takePrefix (c.trialLenNat t) (c.trialLenNat_le t) a) = 0 :=
                  le_antisymm (not_lt.mp hp) (probK_nonneg c.G c.wDef _ _ _)
                rw [h0, zero_mul, zero_mul]
            · have hraw0 : c.rawProbOf t S a = 0 := by
                dsimp only [rawProbOf]
                split_ifs
                rfl
              rw [hraw0, zero_mul]
              split_ifs
              rfl
          simp_rw [hite]
          exact sum_tailConst_eq (c.trialLenNat_le t) c.wDef (fun a₁ =>
            probK c.G c.wDef (c.trialLenNat t) (c.initStep t S) a₁ *
              (match (runK c.G (c.trialLenNat t) (c.initStep t S) a₁).completedAt with
              | none => 0
              | some z => c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)))
        rw [hcollapse, hst_eq]
        have hrew_z : ∀ a₁ : Fin (c.trialLenNat t) → c.W,
            probK c.G c.wDef (c.trialLenNat t) (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) a₁ *
              (match (runK c.G (c.trialLenNat t) (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) a₁).completedAt with
              | none => 0
              | some z => c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) =
            ∑ z : c.W,
              (if (runK c.G (c.trialLenNat t) (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) a₁).completedAt = some z
                then probK c.G c.wDef (c.trialLenNat t) (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) a₁ else 0) *
              (c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) := by
          intro a₁
          cases hca : (runK c.G (c.trialLenNat t) (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) a₁).completedAt with
          | none => simp
          | some z₀ =>
            rw [Finset.sum_eq_single z₀]
            · simp
            · intro z _ hne; simp [hne.symm]
            · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim
        simp_rw [hrew_z]
        rw [Finset.sum_comm]
        have hsum_W_le :
            ∑ z : c.W,
              (∑ a₁ : Fin (c.trialLenNat t) → c.W,
                (if (runK c.G (c.trialLenNat t) (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) a₁).completedAt = some z
                  then probK c.G c.wDef (c.trialLenNat t) (.active S.F S.pos ⟨t, ht⟩ (c.orig ⟨t, ht⟩) none) a₁ else 0) *
                (c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ))) ≤
            ∑ z : c.W, c.piBar t z.1 * (c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg c.alpha_nonneg (Nat.cast_nonneg _))
          have hpt := probK_completedAt_le c.H c.wDef c.hd c.degCl_G_ge
            (c.girth_k (c.trialLenNat_le t)) hinv_st z
          simpa only [piBar, ht, ↓reduceDIte, hlen_eq] using hpt
        have hW_to_V :
            ∑ z : c.W, c.piBar t z.1 * (c.alpha * ((c.relSet z.1 ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) ≤
              ∑ v : c.V, c.piBar t v * (c.alpha * ((c.relSet v ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) := by
          rw [← Finset.sum_image
            (f := fun v : c.V => c.piBar t v * (c.alpha * ((c.relSet v ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)))
            (g := Subtype.val) (fun _ _ _ _ h => Subtype.val_injective h)]
          exact Finset.sum_le_univ_sum_of_nonneg fun v =>
            mul_nonneg (c.piBar_nonneg t v) (mul_nonneg c.alpha_nonneg (Nat.cast_nonneg _))
        have hV_eq_mu :
            ∑ v : c.V, c.piBar t v * (c.alpha * ((c.relSet v ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) =
              c.muBound y t := by
          have hcard_sum : ∀ v : c.V,
              ((c.relSet v ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ) =
                ∑ x ∈ Spec.ballFinset c.H y (2 * c.s), if c.Rel x v then (1 : ℝ) else 0 := by
            intro v
            have hset : c.relSet v ∩ Spec.ballFinset c.H y (2 * c.s) =
                (Spec.ballFinset c.H y (2 * c.s)).filter (fun x => c.Rel x v) := by
              ext x
              simp only [Finset.mem_inter, relSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hvx, hx⟩ => ⟨hx, c.hRel_symm v x hvx⟩,
                fun ⟨hx, hxv⟩ => ⟨c.hRel_symm x v hxv, hx⟩⟩
            rw [hset, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hterm_eq : ∀ v : c.V,
              c.piBar t v * (c.alpha * ((c.relSet v ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ)) =
                c.alpha * ∑ x ∈ Spec.ballFinset c.H y (2 * c.s), if c.Rel x v then c.piBar t v else 0 := by
            intro v
            rw [hcard_sum v, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
          calc
            ∑ v : c.V, c.piBar t v * (c.alpha * ((c.relSet v ∩ Spec.ballFinset c.H y (2 * c.s)).card : ℝ))
                = ∑ v : c.V, c.alpha * ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
                    if c.Rel x v then c.piBar t v else 0 :=
                  Finset.sum_congr rfl fun v _ => hterm_eq v
            _ = c.alpha * ∑ v : c.V, ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
                    if c.Rel x v then c.piBar t v else 0 := (Finset.mul_sum _ _ _).symm
            _ = c.alpha * ∑ x ∈ Spec.ballFinset c.H y (2 * c.s), ∑ v : c.V,
                    if c.Rel x v then c.piBar t v else 0 := by
                  rw [Finset.sum_comm]
            _ = c.muBound y t := by
                  unfold muBound
                  congr 1
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [← Finset.sum_filter]
                  rfl
        exact le_trans hsum_W_le (le_trans hW_to_V (le_of_eq hV_eq_mu))
      · change S.pos ⟨t, ht⟩ = none at hpos_none
        have hzero : ∑ a : c.Outcome, c.K_raw t h a * c.delta y t h a = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hend : c.trialEnd t S a = .done S.F S.pos := by
            unfold trialEnd initStep
            simp only [ht, ↓reduceDIte, hpos_none]
            exact runK_done c.G S.F S.pos _ _
          unfold delta rawDelta
          simp [hs, S, hend, StepState.completedAt]
        rw [hzero]
        exact c.muBound_nonneg y t
    · have hzero : ∑ a : c.Outcome, c.K_raw t h a * c.delta y t h a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hend : c.trialEnd t (c.replay t h) a = .done (c.replay t h).F (c.replay t h).pos := by
          unfold trialEnd initStep
          simp only [ht, ↓reduceDIte]
          exact runK_done c.G (c.replay t h).F (c.replay t h).pos _ _
        unfold delta rawDelta
        simp [hs, hend, StepState.completedAt]
      rw [hzero]
      exact c.muBound_nonneg y t

lemma eq81_piBar_sum (v : c.V) :
    ∑ j : Fin c.numEnds, c.piBar j.1 v ≤ 1 / (c.d : ℝ) ^ (50000 * c.u) := by
  have hsplit_A :
      ∑ j : Fin c.numEnds, c.piBar j.1 v =
        (∑ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∈ c.A₁), c.piBar j.1 v) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∉ c.A₁), c.piBar j.1 v) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin c.numEnds => (c.orig j).1 ∈ c.A₁) (fun j => c.piBar j.1 v)).symm
  have hsum1 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∈ c.A₁), c.piBar j.1 v ≤
        (c.d : ℝ) ^ ((c.t1 : ℝ) / 4) * (5 / (c.d : ℝ)) ^ c.t1 := by
    let J₁ := (Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∈ c.A₁)).filter
      (fun j => (c.orig j).1 ∈ Spec.ballFinset c.H v (2 * c.t1))
    have heq1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∈ c.A₁), c.piBar j.1 v =
          (J₁.card : ℝ) * (5 / (c.d : ℝ)) ^ c.t1 := by
      have hrew : ∀ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∈ c.A₁),
          c.piBar j.1 v =
            if (c.orig j).1 ∈ Spec.ballFinset c.H v (2 * c.t1) then (5 / (c.d : ℝ)) ^ c.t1 else 0 := by
        intro j hj
        have hjA1 : (c.orig j).1 ∈ c.A₁ := (Finset.mem_filter.mp hj).2
        have hlen1 : c.trialLen j = c.t1 := by simp [trialLen, hjA1]
        unfold piBar
        simp only [j.2, ↓reduceDIte, Fin.eta, hlen1, l81_mem_ballFinset_comm c.H (c.orig j).1 v (2 * c.t1)]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard1 : J₁.card ≤ (c.A₁ ∩ Spec.ballFinset c.H v (2 * c.t1)).card := by
      have hinj : Function.Injective (fun j : Fin c.numEnds => (c.orig j).1) :=
        Subtype.val_injective.comp c.orig_inj
      have himg : J₁.image (fun j => (c.orig j).1) ⊆ c.A₁ ∩ Spec.ballFinset c.H v (2 * c.t1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_inter.mpr ⟨hj.1, hj.2⟩
      rw [← Finset.card_image_of_injective J₁ hinj]
      exact Finset.card_le_card himg
    rw [heq1]
    have hcr : (J₁.card : ℝ) ≤ (c.d : ℝ) ^ ((c.t1 : ℝ) / 4) :=
      le_trans (by exact_mod_cast hcard1) (c.hA₁ v)
    exact mul_le_mul_of_nonneg_right hcr (by positivity)
  have hsum2 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∉ c.A₁), c.piBar j.1 v ≤
        (c.d : ℝ) ^ ((c.t2 : ℝ) / 4) * (5 / (c.d : ℝ)) ^ c.t2 := by
    let J₂ := (Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∉ c.A₁)).filter
      (fun j => (c.orig j).1 ∈ Spec.ballFinset c.H v (2 * c.t2))
    have heq2 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∉ c.A₁), c.piBar j.1 v =
          (J₂.card : ℝ) * (5 / (c.d : ℝ)) ^ c.t2 := by
      have hrew : ∀ j ∈ Finset.univ.filter (fun j : Fin c.numEnds => (c.orig j).1 ∉ c.A₁),
          c.piBar j.1 v =
            if (c.orig j).1 ∈ Spec.ballFinset c.H v (2 * c.t2) then (5 / (c.d : ℝ)) ^ c.t2 else 0 := by
        intro j hj
        have hjA1 : (c.orig j).1 ∉ c.A₁ := (Finset.mem_filter.mp hj).2
        have hlen2 : c.trialLen j = c.t2 := by simp [trialLen, hjA1]
        unfold piBar
        simp only [j.2, ↓reduceDIte, Fin.eta, hlen2, l81_mem_ballFinset_comm c.H (c.orig j).1 v (2 * c.t2)]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard2 : J₂.card ≤ (c.A₂ ∩ Spec.ballFinset c.H v (2 * c.t2)).card := by
      have hinj : Function.Injective (fun j : Fin c.numEnds => (c.orig j).1) :=
        Subtype.val_injective.comp c.orig_inj
      have himg : J₂.image (fun j => (c.orig j).1) ⊆ c.A₂ ∩ Spec.ballFinset c.H v (2 * c.t2) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjA2 : (c.orig j).1 ∈ c.A₂ :=
          (Finset.mem_union.mp (c.orig_mem_A j)).resolve_left hj.1
        exact Finset.mem_inter.mpr ⟨hjA2, hj.2⟩
      rw [← Finset.card_image_of_injective J₂ hinj]
      exact Finset.card_le_card himg
    rw [heq2]
    have hcr : (J₂.card : ℝ) ≤ (c.d : ℝ) ^ ((c.t2 : ℝ) / 4) :=
      le_trans (by exact_mod_cast hcard2) (c.hA₂ v)
    exact mul_le_mul_of_nonneg_right hcr (by positivity)
  rw [hsplit_A]
  exact le_trans (by linarith) (l81_eq81_arith c.hd c.hT)

lemma budget_mu_sum (y : c.V) :
    3 * (∑ j : Fin c.numEnds, c.muBound y j.1) + 1 / 4 ≤ 1 / 3 := by
  have hsum_mu :
      ∑ j : Fin c.numEnds, c.muBound y j.1 ≤
        c.alpha * (((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) * (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) *
          (1 / (c.d : ℝ) ^ (50000 * c.u)) := by
    have hcomm :
        ∑ j : Fin c.numEnds, c.muBound y j.1 =
          c.alpha * ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
            ∑ v ∈ c.relSet x, ∑ j : Fin c.numEnds, c.piBar j.1 v := by
      unfold muBound
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    rw [hcomm]
    have hinner :
        ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
          ∑ v ∈ c.relSet x, ∑ j : Fin c.numEnds, c.piBar j.1 v ≤
          (((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) * (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) *
            (1 / (c.d : ℝ) ^ (50000 * c.u)) := by
      calc
        ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
            ∑ v ∈ c.relSet x, ∑ j : Fin c.numEnds, c.piBar j.1 v
            ≤ ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
                ∑ _v ∈ c.relSet x, (1 / (c.d : ℝ) ^ (50000 * c.u)) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => c.eq81_piBar_sum v
        _ = ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
              ((c.relSet x).card : ℝ) * (1 / (c.d : ℝ) ^ (50000 * c.u)) := by
              refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _x ∈ Spec.ballFinset c.H y (2 * c.s),
              (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) * (1 / (c.d : ℝ) ^ (50000 * c.u)) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have hcr : ((c.relSet x).card : ℝ) ≤ (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) := by
                exact_mod_cast c.relSet_card_le x
              exact mul_le_mul_of_nonneg_right hcr (by positivity)
        _ = ((Spec.ballFinset c.H y (2 * c.s)).card : ℝ) *
              ((((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) * (1 / (c.d : ℝ) ^ (50000 * c.u))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) *
              ((((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) * (1 / (c.d : ℝ) ^ (50000 * c.u))) := by
              have hball : ((Spec.ballFinset c.H y (2 * c.s)).card : ℝ) ≤
                  (((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) := by
                exact_mod_cast l81_ballFinset_card_le c.H c.d_ge_one c.host_deg_le y (2 * c.s)
              exact mul_le_mul_of_nonneg_right hball (by positivity)
        _ = (((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) * (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) *
              (1 / (c.d : ℝ) ^ (50000 * c.u)) := by ring
    calc
      c.alpha * ∑ x ∈ Spec.ballFinset c.H y (2 * c.s),
          ∑ v ∈ c.relSet x, ∑ j : Fin c.numEnds, c.piBar j.1 v
          ≤ c.alpha * ((((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) * (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) *
              (1 / (c.d : ℝ) ^ (50000 * c.u))) :=
            mul_le_mul_of_nonneg_left hinner c.alpha_nonneg
      _ = c.alpha * (((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) * (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) *
            (1 / (c.d : ℝ) ^ (50000 * c.u)) := by ring
  have hba : 3 * (c.alpha * (((3 * c.d) ^ (2 * c.s) : ℕ) : ℝ) * (((Spec.sec6_K c.d c.T) ^ 2000 : ℕ) : ℝ) *
      (1 / (c.d : ℝ) ^ (50000 * c.u))) + 1 / 4 ≤ 1 / 3 := by
    dsimp only [L81Ctx.alpha, L81Ctx.s, L81Ctx.u]
    exact l81_budget_arith c.hd c.hT
  linarith

/-! ## Section 4: Extracting a Non-Stopping Accepted Run and Concluding Lemma 8.1 -/

def prefRun (ω : Fin c.numEnds → c.Outcome) (k : ℕ) (hk : k ≤ c.numEnds) : Fin k → c.Outcome :=
  fun i => ω ⟨i.1, lt_of_lt_of_le i.2 hk⟩

private lemma histPrefix_prefRun (ω : Fin c.numEnds → c.Outcome) {k : ℕ} (hk : k ≤ c.numEnds)
    (r : Fin k) :
    histPrefix (c.prefRun ω k hk) r = histPrefix ω ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := by
  ext i; rfl

lemma never_stop_of_surv (ω : Fin c.numEnds → c.Outcome)
    (hsurv : ∀ y : c.V, ∑ r : Fin c.numEnds, c.delta y r.1 (histPrefix ω r) (ω r) < 1 / 3) :
    ∀ (k : ℕ) (hk : k ≤ c.numEnds),
      (∀ r : Fin k, ¬ c.stopped r.1 (histPrefix (c.prefRun ω k hk) r)) ∧
      (∀ y : c.V, ∑ r : Fin k,
        c.rawDelta y r.1 (histPrefix (c.prefRun ω k hk) r) (c.prefRun ω k hk r) < 1 / 3)
  | 0, _ => ⟨fun r => Fin.elim0 r, fun _ => by norm_num⟩
  | k + 1, hk => by
    have hk_le : k ≤ c.numEnds := Nat.le_of_succ_le hk
    obtain ⟨hns_k, hsum_k⟩ := never_stop_of_surv ω hsurv k hk_le
    have hns_at_k : ¬ c.stopped k (c.prefRun ω k hk_le) := by
      rintro ⟨y, hy⟩
      linarith [hsum_k y]
    have hns_all : ∀ r : Fin (k + 1), ¬ c.stopped r.1 (histPrefix (c.prefRun ω (k + 1) hk) r) := by
      intro r
      by_cases hrk : r.1 < k
      · have h1 := hns_k ⟨r.1, hrk⟩
        have h2 : histPrefix (c.prefRun ω (k + 1) hk) r =
            histPrefix (c.prefRun ω k hk_le) ⟨r.1, hrk⟩ := by ext i; rfl
        rwa [h2]
      · have hreq : r = Fin.last k := Fin.ext (by dsimp; omega)
        subst hreq
        have h2 : histPrefix (c.prefRun ω (k + 1) hk) (Fin.last k) = c.prefRun ω k hk_le := by
          ext i; rfl
        simpa [h2] using hns_at_k
    refine ⟨hns_all, fun y => ?_⟩
    have heq_delta :
        ∑ r : Fin (k + 1),
          c.rawDelta y r.1 (histPrefix (c.prefRun ω (k + 1) hk) r) (c.prefRun ω (k + 1) hk r) =
        ∑ r : Fin (k + 1),
          c.delta y r.1 (histPrefix ω ⟨r.1, lt_of_lt_of_le r.2 hk⟩)
            (ω ⟨r.1, lt_of_lt_of_le r.2 hk⟩) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpref_eq := c.histPrefix_prefRun ω hk r
      have hnsr := hns_all r
      rw [hpref_eq] at hnsr ⊢
      simp [delta, hnsr, prefRun]
    rw [heq_delta]
    have hle_full :
        ∑ r : Fin (k + 1),
          c.delta y r.1 (histPrefix ω ⟨r.1, lt_of_lt_of_le r.2 hk⟩)
            (ω ⟨r.1, lt_of_lt_of_le r.2 hk⟩) ≤
        ∑ r : Fin c.numEnds, c.delta y r.1 (histPrefix ω r) (ω r) := by
      let emb : Fin (k + 1) ↪ Fin c.numEnds :=
        ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hk⟩,
          fun r₁ r₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      change ∑ r : Fin (k + 1), c.delta y (emb r).1 (histPrefix ω (emb r)) (ω (emb r)) ≤ _
      rw [← Finset.sum_map Finset.univ emb (fun r => c.delta y r.1 (histPrefix ω r) (ω r))]
      exact Finset.sum_le_univ_sum_of_nonneg fun r => c.delta_nonneg y r.1 (histPrefix ω r) (ω r)
    exact lt_of_le_of_lt hle_full (hsurv y)

lemma step_ok_of_surv (ω : Fin c.numEnds → c.Outcome)
    (hpos : 0 < pathProb (rejectionKernel c.K_raw c.stopped c.accSet) c.numEnds ω)
    (hsurv : ∀ y : c.V, ∑ r : Fin c.numEnds, c.delta y r.1 (histPrefix ω r) (ω r) < 1 / 3)
    (r : Fin c.numEnds) :
    0 < c.rawProbOf r.1 (c.replay r.1 (histPrefix ω r)) (ω r) ∧
    ω r ∈ c.accSet r.1 (histPrefix ω r) := by
  have hns_r : ¬ c.stopped r.1 (histPrefix ω r) := by
    have h := (c.never_stop_of_surv ω hsurv c.numEnds le_rfl).1 r
    have hpref : c.prefRun ω c.numEnds le_rfl = ω := by ext i; rfl
    rwa [hpref] at h
  have hfac_pos : 0 < rejectionKernel c.K_raw c.stopped c.accSet r.1 (histPrefix ω r) (ω r) := by
    by_contra hnp
    have h0 : rejectionKernel c.K_raw c.stopped c.accSet r.1 (histPrefix ω r) (ω r) = 0 :=
      le_antisymm (not_lt.mp hnp) (rejectionKernel_nonneg c.K_raw c.stopped c.accSet c.K_raw_nonneg _ _ _)
    have hprod0 : pathProb (rejectionKernel c.K_raw c.stopped c.accSet) c.numEnds ω = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) h0
    linarith
  unfold rejectionKernel at hfac_pos
  simp only [hns_r, ↓reduceIte] at hfac_pos
  have hmem_acc : ω r ∈ c.accSet r.1 (histPrefix ω r) := by
    by_contra hna
    simp [hna] at hfac_pos
  simp only [hmem_acc, ↓reduceIte] at hfac_pos
  have hraw_pos : 0 < c.K_raw r.1 (histPrefix ω r) (ω r) := by
    by_contra hnp
    have h0 : c.K_raw r.1 (histPrefix ω r) (ω r) = 0 :=
      le_antisymm (not_lt.mp hnp) (c.K_raw_nonneg _ _ _)
    simp [h0] at hfac_pos
  exact ⟨hraw_pos, hmem_acc⟩

lemma rel_inv_along_run (ω : Fin c.numEnds → c.Outcome)
    (hstep : ∀ r : Fin c.numEnds,
      0 < c.rawProbOf r.1 (c.replay r.1 (histPrefix ω r)) (ω r) ∧
      ω r ∈ c.accSet r.1 (histPrefix ω r)) :
    ∀ (k : ℕ) (hk : k ≤ c.numEnds),
      let S := c.replay k (c.prefRun ω k hk)
      (∀ j : Fin c.numEnds, j.1 < k → ∀ w : c.W, S.pos j = some w → ∀ z : c.V, c.Rel w.1 z → z ∈ S.forb) ∧
      (∀ j₁ j₂ : Fin c.numEnds, j₁.1 < k → j₂.1 < k → j₁ ≠ j₂ →
        ∀ w₁ w₂ : c.W, S.pos j₁ = some w₁ → S.pos j₂ = some w₂ → ¬ c.Rel w₁.1 w₂.1)
  | 0, _ =>
    ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj),
      fun _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, hk => by
    have hk_lt : k < c.numEnds := hk
    have hk_le : k ≤ c.numEnds := Nat.le_of_succ_le hk
    obtain ⟨hinv4_k, hinv5_k⟩ := rel_inv_along_run ω hstep k hk_le
    have hrew_S : c.replay (k + 1) (c.prefRun ω (k + 1) hk) =
        c.nextHist k (c.replay k (c.prefRun ω k hk_le)) (ω ⟨k, hk_lt⟩) := by
      dsimp only [replay]
      have hinit : Fin.init (c.prefRun ω (k + 1) hk) = c.prefRun ω k hk_le := by ext i; rfl
      have hlast : c.prefRun ω (k + 1) hk (Fin.last k) = ω ⟨k, hk_lt⟩ := rfl
      rw [hinit, hlast]
    set S_k := c.replay k (c.prefRun ω k hk_le)
    have hpref_eq : histPrefix ω ⟨k, hk_lt⟩ = c.prefRun ω k hk_le := by ext i; rfl
    obtain ⟨hraw_pos, hacc_k⟩ := hstep ⟨k, hk_lt⟩
    rw [hpref_eq] at hraw_pos hacc_k
    have hprobK_pos : 0 < probK c.G c.wDef (c.trialLenNat k) (c.initStep k S_k)
        (takePrefix (c.trialLenNat k) (c.trialLenNat_le k) (ω ⟨k, hk_lt⟩)) := by
      unfold rawProbOf at hraw_pos
      by_contra hnp
      split_ifs at hraw_pos with htc
      · exact hnp hraw_pos
      · linarith
    have hcore_k := (c.replay_inv k (c.prefRun ω k hk_le)).1
    have hinv_st := c.initStep_inv hk_lt hcore_k
    obtain ⟨hinv_end, hpos_other⟩ :=
      runK_preserves_inv c.G c.wDef (c.trialLenNat k) (c.initStep k S_k)
        (takePrefix (c.trialLenNat k) (c.trialLenNat_le k) (ω ⟨k, hk_lt⟩)) hinv_st hprobK_pos
    set endSt := c.trialEnd k S_k (ω ⟨k, hk_lt⟩)
    have hS_succ : c.replay (k + 1) (c.prefRun ω (k + 1) hk) =
        ⟨endSt.forest, endSt.pos,
          match endSt.completedAt with
          | none => S_k.forb
          | some z => S_k.forb ∪ c.relSet z.1⟩ := by
      rw [hrew_S]
      unfold nextHist
      simp [S_k, endSt, hraw_pos]
    have hforb_sub : S_k.forb ⊆ (c.replay (k + 1) (c.prefRun ω (k + 1) hk)).forb := by
      rw [hS_succ]
      dsimp only
      cases endSt.completedAt
      · exact Finset.Subset.rfl
      · exact Finset.subset_union_left
    have hold_pos : ∀ j : Fin c.numEnds, j.1 < k → ∀ w : c.W,
        (c.replay (k + 1) (c.prefRun ω (k + 1) hk)).pos j = some w → S_k.pos j = some w := by
      intro j hjk w hw
      rw [hS_succ] at hw
      dsimp only at hw
      have hne : j ≠ ⟨k, hk_lt⟩ := fun h => by
        have hval : j.1 = k := congrArg Fin.val h
        omega
      have hinit_pos : (c.initStep k S_k).pos j = S_k.pos j := by
        unfold initStep
        simp only [hk_lt, ↓reduceDIte]
        cases S_k.pos ⟨k, hk_lt⟩ <;> rfl
      rcases hpos_other j hne with heq | hnone
      · change endSt.pos j = (c.initStep k S_k).pos j at heq
        rw [hinit_pos] at heq
        rw [← heq, hw]
      · change endSt.pos j = none at hnone
        rw [hnone] at hw
        cases hw
    have hpos_k_eq : ∀ w : c.W,
        (c.replay (k + 1) (c.prefRun ω (k + 1) hk)).pos ⟨k, hk_lt⟩ = some w →
          endSt.completedAt = some w := by
      intro w hw
      rw [hS_succ] at hw
      dsimp only at hw
      cases hend : endSt with
      | done F' pos' =>
        change StepStateInv c.G ⟨k, hk_lt⟩ endSt at hinv_end
        rw [hend] at hinv_end hw
        dsimp only [StepState.pos] at hw
        rw [hinv_end.2.2.2] at hw
        cases hw
      | active F' pos' j' w' prev' =>
        change StepStateInv c.G ⟨k, hk_lt⟩ endSt at hinv_end
        rw [hend] at hinv_end hw
        dsimp only [StepState.pos] at hw
        rw [hinv_end.2.2.2.2] at hw
        simp [StepState.completedAt, Option.some.inj hw]
    have hacc_not_forb : ∀ w : c.W, endSt.completedAt = some w → w.1 ∉ S_k.forb := by
      intro w hca
      have ha := (Finset.mem_filter.mp hacc_k).2
      change (match endSt.completedAt with | none => True | some z => z.1 ∉ S_k.forb) at ha
      rwa [hca] at ha
    refine ⟨?_, ?_⟩
    · intro j hj w hw z hrel
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjeq
      · exact hforb_sub (hinv4_k j hjk w (hold_pos j hjk w hw) z hrel)
      · have hj_fin : j = ⟨k, hk_lt⟩ := Fin.ext hjeq
        subst hj_fin
        have hca := hpos_k_eq w hw
        rw [hS_succ]
        dsimp only
        rw [hca]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hrel⟩)
    · intro j₁ j₂ hj₁ hj₂ hne w₁ w₂ hw₁ hw₂
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hj₁k | hj₁eq
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hj₂k | hj₂eq
        · exact hinv5_k j₁ j₂ hj₁k hj₂k hne w₁ w₂
            (hold_pos j₁ hj₁k w₁ hw₁) (hold_pos j₂ hj₂k w₂ hw₂)
        · have hj₂_fin : j₂ = ⟨k, hk_lt⟩ := Fin.ext hj₂eq
          subst hj₂_fin
          have hca := hpos_k_eq w₂ hw₂
          have hnot := hacc_not_forb w₂ hca
          intro hrel
          exact hnot (hinv4_k j₁ hj₁k w₁ (hold_pos j₁ hj₁k w₁ hw₁) w₂.1 hrel)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hj₂k | hj₂eq
        · have hj₁_fin : j₁ = ⟨k, hk_lt⟩ := Fin.ext hj₁eq
          subst hj₁_fin
          have hca := hpos_k_eq w₁ hw₁
          have hnot := hacc_not_forb w₁ hca
          intro hrel
          exact hnot (hinv4_k j₂ hj₂k w₂ (hold_pos j₂ hj₂k w₂ hw₂) w₁.1 (c.hRel_symm w₁.1 w₂.1 hrel))
        · exact False.elim (hne (Fin.ext (hj₁eq.trans hj₂eq.symm)))

theorem solve :
    ∃ (F : SimpleGraph c.W) (_ : DecidableRel F.Adj),
      F ≤ Spec.induceFinset c.H c.W ∧
      Spec.IsLinearForest F ∧
      (∀ w : c.W, F.degree w ≠ 0) ∧
      (∀ u v : c.W, u ≠ v → F.degree u = 1 → F.degree v = 1 → ¬ c.Rel u.1 v.1) := by
  have hsurv := lemma8_1_rejection_sampling_survival c.numEnds (Finset.univ : Finset c.V)
    c.K_raw c.stopped c.accSet c.delta c.muBound c.stepB (1 / 4 : ℝ) (1 / 3 : ℝ) c.stepB_pos
    c.K_raw_nonneg c.K_raw_sum_one c.acc_ge_two_thirds
    (fun y _ => c.delta_nonneg y)
    (fun y _ => c.delta_le_stepB y)
    (fun y _ => c.delta_of_stopped y)
    (fun y _ => c.muBound_nonneg y)
    (fun y _ => c.raw_mean_le_mu y)
    (fun y _ => c.budget_mu_sum y)
  have hunion_lt : ((Finset.univ : Finset c.V).card : ℝ) * Real.exp (-(1 / 4 : ℝ) / c.stepB) < 1 := by
    rw [Finset.card_univ]
    have hT100 : (100 : ℝ) ≤ c.T := le_trans (le_max_right _ _) c.hT
    calc
      (Fintype.card c.V : ℝ) * Real.exp (-(1 / 4 : ℝ) / c.stepB)
          ≤ Real.exp c.T * Real.exp (-(1 / 4 : ℝ) / (1 / c.T ^ 2)) :=
            mul_le_mul_of_nonneg_right c.hcardV (le_of_lt (Real.exp_pos _))
      _ < 1 := l81_union_bound_arith hT100
  obtain ⟨ω, hω_pos, hω_surv⟩ := hsurv.2 hunion_lt
  have hsurv_all : ∀ y : c.V,
      ∑ r : Fin c.numEnds, c.delta y r.1 (histPrefix ω r) (ω r) < 1 / 3 :=
    fun y => hω_surv y (Finset.mem_univ y)
  have hstep := c.step_ok_of_surv ω hω_pos hsurv_all
  set S_final := c.replay c.numEnds (c.prefRun ω c.numEnds le_rfl)
  obtain ⟨hF_le_G, hF_lin, hdeg_lbl, _⟩ := (c.replay_inv c.numEnds (c.prefRun ω c.numEnds le_rfl)).1
  change ∀ z : c.W, degCl S_final.F z + labelCount S_final.pos z = 2 at hdeg_lbl
  have hinv5_final := (c.rel_inv_along_run ω hstep c.numEnds le_rfl).2
  let _inst : DecidableRel S_final.F.Adj := Classical.decRel S_final.F.Adj
  refine ⟨S_final.F, _inst, hF_le_G, (linFor_iff_spec S_final.F).mp hF_lin, ?_, ?_⟩
  · intro w hdeg0
    have hdeg0' : degCl S_final.F w = 0 := by rw [degCl_eq_degree]; exact hdeg0
    have hlbl2 : labelCount S_final.pos w = 2 := by
      have := hdeg_lbl w
      omega
    have hgt1 : 1 < (Finset.univ.filter (fun j : Fin c.numEnds => S_final.pos j = some w)).card := by
      unfold labelCount at hlbl2
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
    exact hinv5_final j₁ j₂ j₁.2 j₂.2 hne w w
      (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 (c.hRel_refl w.1)
  · intro u v huv hdu hdv
    have hdu' : degCl S_final.F u = 1 := by rw [degCl_eq_degree]; exact hdu
    have hdv' : degCl S_final.F v = 1 := by rw [degCl_eq_degree]; exact hdv
    have hlu : 0 < (Finset.univ.filter (fun j : Fin c.numEnds => S_final.pos j = some u)).card := by
      have := hdeg_lbl u
      unfold labelCount at this
      omega
    have hlv : 0 < (Finset.univ.filter (fun j : Fin c.numEnds => S_final.pos j = some v)).card := by
      have := hdeg_lbl v
      unfold labelCount at this
      omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp hlu
    obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp hlv
    have hp₁ : S_final.pos j₁ = some u := (Finset.mem_filter.mp hj₁).2
    have hp₂ : S_final.pos j₂ = some v := (Finset.mem_filter.mp hj₂).2
    have hne : j₁ ≠ j₂ := by
      intro heq
      rw [heq, hp₂] at hp₁
      exact huv (Option.some.inj hp₁).symm
    exact hinv5_final j₁ j₂ j₁.2 j₂.2 hne u v hp₁ hp₂

end L81Ctx

/-! ## Section 5: Exported Main Theorem (`Spec.Prop_Lemma81`) -/

/-- **Section 8 Lemma 8.1 (Separating ends via Posa rotations)**:
unconditional proof of `Spec.Prop_Lemma81`. -/
theorem lemma81_main : Spec.Prop_Lemma81 := by
  refine ⟨2 ^ 40, by norm_num, fun d hd => ?_⟩
  refine ⟨10 ^ 12, max (d : ℝ) 100, by norm_num, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro T hT V instF instDE instNE H instH L_part R_part instL instR W F₀ instF0 A₁ A₂ Rel instRel
    hbip hcardV hgirth hB hWne hminDeg hF₀_le hF₀_lin hF₀_ends hF₀_noiso
    hA₁ hA₂ hRel_refl hRel_symm hRel_deg
  let ctx : L81Ctx :=
    { d := d
      T := T
      V := V
      fintypeV := instF
      decEqV := instDE
      nonemptyV := instNE
      H := H
      decAdjH := instH
      L_part := L_part
      R_part := R_part
      decL := instL
      decR := instR
      W := W
      F₀ := F₀
      decAdjF0 := instF0
      A₁ := A₁
      A₂ := A₂
      Rel := Rel
      decRel := instRel
      hd := hd
      hT := hT
      hbip := hbip
      hcardV := hcardV
      hgirth := hgirth
      hB := hB
      hWne := hWne
      hminDeg := hminDeg
      hF₀_le := hF₀_le
      hF₀_lin := hF₀_lin
      hF₀_ends := hF₀_ends
      hF₀_noiso := hF₀_noiso
      hA₁ := hA₁
      hA₂ := hA₂
      hRel_refl := hRel_refl
      hRel_symm := hRel_symm
      hRel_deg := hRel_deg }
  exact ctx.solve

end Conjectures.Erdos.P585
