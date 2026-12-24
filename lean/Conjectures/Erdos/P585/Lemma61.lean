import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.Lemma61Chain
import Conjectures.Erdos.P585.Lemma61Bridges
import Conjectures.Erdos.P585.Lemma61CoinFlip
import Conjectures.Erdos.P585.Lemma61Admissible

/-!
# Section 6 Lemma 6.1: Conditional Partner Bound for Weighted Perfect Matchings

This module completes the unconditional formalization of Section 6 Lemma 6.1 (pp. 10-11 of
Wang-Yu, `2612.05410v1`):
1. Cycle-switch bijection `walkCyclePerm`, `(6.3)` exact detailed balance via
   `Sec678Engine.lazy_cycle_switch_balance`, and reverse-bridge upper bound `≤ (3 C_1 + 1) / (d N)`.
2. Bijection-level conditional edge bound via `Sec678Engine.switch_conditional_mass_ratio`.
3. Quantitative parameter verification (`C_part = 8 * (3 * (3 / c_J) + 1)` depending ONLY on `c_J`)
   and transfer to `SimpleGraph U` perfect matchings (`Prop_Lemma61`, `lemma61_main`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical

/-! ## Part G: Cycle Switch Equiv, `(6.3)` Balance, and Reverse Mass Upper Bound -/

section CycleSwitchRevMass

/-- Cyclic shift permutation on the image of an injective cycle `c : Fin m → S`,
fixing every vertex outside `range c`. -/
noncomputable def cyclePerm {S : Type*} [DecidableEq S] {m : ℕ} [NeZero m]
    (c : Fin m → S) (hc : Function.Injective c) : S ≃ S where
  toFun v := if h : ∃ i : Fin m, c i = v then c (Classical.choose h + 1) else v
  invFun v := if h : ∃ i : Fin m, c i = v then c (Classical.choose h - 1) else v
  left_inv v := by
    by_cases hv : ∃ i : Fin m, c i = v
    · obtain ⟨i, rfl⟩ := hv
      have h1 : ∃ j : Fin m, c j = c i := ⟨i, rfl⟩
      have hc1 : Classical.choose h1 = i := hc (Classical.choose_spec h1)
      have h2 : ∃ j : Fin m, c j = c (i + 1) := ⟨i + 1, rfl⟩
      have hc2 : Classical.choose h2 = i + 1 := hc (Classical.choose_spec h2)
      simp only [h1, ↓reduceDIte, hc1, h2, hc2, add_sub_cancel_right]
    · simp only [hv, ↓reduceDIte]
  right_inv v := by
    by_cases hv : ∃ i : Fin m, c i = v
    · obtain ⟨i, rfl⟩ := hv
      have h1 : ∃ j : Fin m, c j = c i := ⟨i, rfl⟩
      have hc1 : Classical.choose h1 = i := hc (Classical.choose_spec h1)
      have h2 : ∃ j : Fin m, c j = c (i - 1) := ⟨i - 1, rfl⟩
      have hc2 : Classical.choose h2 = i - 1 := hc (Classical.choose_spec h2)
      simp only [h1, ↓reduceDIte, hc1, h2, hc2, sub_add_cancel]
    · simp only [hv, ↓reduceDIte]

lemma cyclePerm_apply_cycle {S : Type*} [DecidableEq S] {m : ℕ} [NeZero m]
    (c : Fin m → S) (hc : Function.Injective c) (i : Fin m) :
    cyclePerm c hc (c i) = c (i + 1) := by
  unfold cyclePerm
  dsimp only [Equiv.coe_fn_mk]
  have h : ∃ j : Fin m, c j = c i := ⟨i, rfl⟩
  simp only [h, ↓reduceDIte]
  rw [hc (Classical.choose_spec h)]

lemma cyclePerm_apply_off {S : Type*} [DecidableEq S] {m : ℕ} [NeZero m]
    (c : Fin m → S) (hc : Function.Injective c) {v : S} (hv : ∀ i : Fin m, c i ≠ v) :
    cyclePerm c hc v = v := by
  unfold cyclePerm
  dsimp only [Equiv.coe_fn_mk]
  have h : ¬ ∃ i : Fin m, c i = v := by rintro ⟨i, hi⟩; exact hv i hi
  simp only [h, ↓reduceDIte]

lemma cyclePerm_eq_cycleSwitchMatching {S : Type*} [DecidableEq S] {m : ℕ} [NeZero m]
    (c : Fin m → S) (hc : Function.Injective c) (v : S) :
    cyclePerm c hc v = cycleSwitchMatching id c v := by
  by_cases hv : ∃ i : Fin m, c i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [cyclePerm_apply_cycle, cycleSwitchMatching_apply_cycle id hc]; rfl
  · push Not at hv
    rw [cyclePerm_apply_off c hc hv, cycleSwitchMatching_apply_off id c hv]; rfl

/-- Permutation associated with a trajectory `ω`: if `ω` makes at least one move and its
compressed cycle is injective, shift along that cycle; otherwise the identity. -/
noncomputable def walkCyclePerm {S : Type*} [DecidableEq S] {n : ℕ}
    (ω : Fin (n + 1) → S) : S ≃ S :=
  if h : 1 ≤ countTrue (moveBits ω) ∧
      Function.Injective (fun i : Fin (countTrue (moveBits ω)) => compressWalk ω i.castSucc) then
    @cyclePerm S _ (countTrue (moveBits ω)) ⟨by omega⟩
      (fun i : Fin (countTrue (moveBits ω)) => compressWalk ω i.castSucc) h.2
  else
    Equiv.refl S

/-- Set of reversed bridges `ω'` for a matching `φ'` with `φ' x ≠ y`: starts and ends at `x`,
and its first move steps directly from `x` to `φ'.symm y`. -/
def revBridgeSet {U : Type*} [Fintype U] [DecidableEq U]
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (τ : ℕ) (x : {u : U // u ∈ L}) (y : {v : U // v ∈ R})
    (φ' : {u : U // u ∈ L} ≃ {v : U // v ∈ R}) :
    Finset (Fin (3 * τ + 1) → {u : U // u ∈ L}) :=
  Finset.univ.filter (fun ω' =>
    ω' 0 = x ∧
    ω' (Fin.last (3 * τ)) = x ∧
    ∃ t₀ : Fin (3 * τ),
      (∀ s : Fin (3 * τ), s.1 < t₀.1 → ω' s.castSucc = x) ∧
      ω' t₀.castSucc = x ∧
      ω' t₀.succ = φ'.symm y)

/-- All switch properties for an admissible positive-probability bridge `ω` under `φ`:
`φ' := (walkCyclePerm ω).trans φ` stays in `J`, extends `F₀`, avoids `(x, y)`, sends
`revWalk ω` into `revBridgeSet τ x y φ'`, and satisfies exact `(6.3)` detailed balance. -/
theorem admissible_cycle_switch_props
    {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj]
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D : ℝ) (hD : 6 ≤ D)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (F₀ : SimpleGraph U) [DecidableRel F₀.Adj]
    (hF₀J : F₀ ≤ J) (hF₀deg : ∀ u : U, F₀.degree u ≤ 1)
    (φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R}) (hφ : ∀ i, J.Adj i.1 (φ i).1)
    (hF₀φ : F₀ ≤ matchingOfBijection hbip.disjoint φ)
    (x : {u : U // u ∈ L}) (y : {v : U // v ∈ R}) (hφx : φ x = y)
    {τ : ℕ}
    (ω : Fin (3 * τ + 1) → {u : U // u ∈ L})
    (hAdm : IsAdmissibleBridge
      ((Finset.univ.filter (fun u : U => F₀.degree u = 1)).map ⟨Subtype.val, Subtype.val_injective⟩)
      x ω)
    (hpos : walkProb (pmLazy p φ) (3 * τ) ω ≠ 0) :
    let φ' := (walkCyclePerm ω).trans φ
    (∀ i, J.Adj i.1 (φ' i).1) ∧
    F₀ ≤ matchingOfBijection hbip.disjoint φ' ∧
    φ' x ≠ y ∧
    revWalk ω ∈ revBridgeSet τ x y φ' ∧
    pmWeight p φ * walkProb (pmLazy p φ) (3 * τ) ω =
      pmWeight p φ' * walkProb (pmLazy p φ') (3 * τ) (revWalk ω) := by
  intro φ'
  set S : Finset V :=
    (Finset.univ.filter (fun u : U => F₀.degree u = 1)).map ⟨Subtype.val, Subtype.val_injective⟩
  rcases hAdm with ⟨h0, hlast, hnoS, hm1, hcinj⟩
  set b := moveBits ω
  set m := countTrue b
  have hm2 : 2 ≤ m := closed_walk_moveCount_ge_two (h0.trans hlast.symm) hm1
  have : NeZero m := ⟨by omega⟩
  set γ := compressWalk ω
  let c : Fin m → {u : U // u ∈ L} := fun i => γ i.castSucc
  have h1val : (1 : Fin m).1 = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hperm_eq : walkCyclePerm ω = cyclePerm c hcinj := by
    unfold walkCyclePerm
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hm1, hcinj⟩ hcond
  have hφ'_eq : ∀ v, φ' v = φ (cyclePerm c hcinj v) := fun v => by
    change φ (walkCyclePerm ω v) = φ (cyclePerm c hcinj v)
    rw [hperm_eq]
  have hγ_succ : ∀ i : Fin m, γ i.succ = c (i + 1) := by
    intro i
    by_cases hlt : i.1 + 1 < m
    · have hval : (i + 1 : Fin m).1 = i.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      dsimp only [c]
      congr 1; ext; simp [hval]
    · have heq : i.1 + 1 = m := by omega
      have hzero : i + 1 = 0 := by
        ext; rw [Fin.val_add, h1val, heq, Nat.mod_self]; rfl
      rw [hzero]
      have hlast_idx : i.succ = Fin.last m := Fin.ext (by simp [Fin.val_last, heq])
      rw [hlast_idx]
      change compressWalk ω (Fin.last m) = compressWalk ω 0
      rw [compressWalk_last, compressWalk_zero, hlast, h0]
  have hprob_fwd :
      walkProb (pmLazy p φ) (3 * τ) ω =
        (1 / 2 : ℝ) ^ (3 * τ) * ∏ i : Fin m, pmChainQ p φ (c i) (c (i + 1)) := by
    unfold pmLazy
    have hexp := walkProb_lazy_expandByBits (pmChainQ p φ) (fun a => by simp [pmChainQ]) b
      (compressWalk_isNonStay ω)
    rw [expandByBits_compressWalk ω] at hexp
    rw [hexp]; congr 1
    unfold walkProb
    refine Finset.prod_congr rfl fun i _ => ?_
    change pmChainQ p φ (γ i.castSucc) (γ i.succ) = pmChainQ p φ (c i) (c (i + 1))
    rw [hγ_succ i]
  have hstep_nz : ∀ i : Fin m, pmChainQ p φ (c i) (c (i + 1)) ≠ 0 := by
    intro i hz
    apply hpos
    rw [hprob_fwd, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  have hstep_adj : ∀ i : Fin m, c i ≠ c (i + 1) ∧ J.Adj (c i).1 (φ (c (i + 1))).1 := fun i =>
    pmChainQ_ne_zero_adj p hp_zero φ (hstep_nz i)
  -- (1) φ' stays in J
  have hφ'J : ∀ v, J.Adj v.1 (φ' v).1 := by
    intro v
    rw [hφ'_eq v]
    by_cases hv : ∃ i : Fin m, c i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [cyclePerm_apply_cycle]
      exact (hstep_adj i).2
    · push Not at hv
      rw [cyclePerm_apply_off c hcinj hv]
      exact hφ v
  -- (2) F₀ ≤ matchingOfBijection φ'
  have hc_not_S : ∀ i : Fin m, (c i).1.1 ∉ S := by
    intro i
    obtain ⟨t, ht⟩ := expandByBits_hit b i.castSucc
    have hωt : ω t = c i := by
      have h1 := congrFun (expandByBits_compressWalk ω) t
      rw [← h1]
      unfold expandByBits
      have hidx : (⟨prefixCount b t.1, Nat.lt_succ_of_le (prefixCount_le_countTrue b t.1)⟩ :
          Fin (m + 1)) = i.castSucc := Fin.ext ht
      rw [hidx]
    rw [← hωt]; exact hnoS t
  have hF₀φ' : F₀ ≤ matchingOfBijection hbip.disjoint φ' := by
    intro u v huv
    have hmemS : ∀ w : U, F₀.degree w = 1 → w.1 ∈ S := fun w hw =>
      Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    have hdeg1 : ∀ a b : U, F₀.Adj a b → F₀.degree a = 1 := fun a b hab => by
      have hle := hF₀deg a
      have hge : 1 ≤ F₀.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨b, (F₀.mem_neighborFinset a b).mpr hab⟩
      omega
    rcases hbip.edges_between (hF₀J huv) with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · have hu_off : ∀ i : Fin m, c i ≠ ⟨u, huL⟩ := fun i hi =>
        hc_not_S i (hi ▸ hmemS u (hdeg1 u v huv))
      have hφ_uv : φ ⟨u, huL⟩ = ⟨v, hvR⟩ :=
        (matchingOfBijection_adj_lr hbip.disjoint φ ⟨u, huL⟩ ⟨v, hvR⟩).mp (hF₀φ huv)
      refine (matchingOfBijection_adj_lr hbip.disjoint φ' ⟨u, huL⟩ ⟨v, hvR⟩).mpr ?_
      rw [hφ'_eq, cyclePerm_apply_off c hcinj hu_off, hφ_uv]
    · have hv_off : ∀ i : Fin m, c i ≠ ⟨v, hvL⟩ := fun i hi =>
        hc_not_S i (hi ▸ hmemS v (hdeg1 v u huv.symm))
      have hφ_vu : φ ⟨v, hvL⟩ = ⟨u, huR⟩ :=
        (matchingOfBijection_adj_lr hbip.disjoint φ ⟨v, hvL⟩ ⟨u, huR⟩).mp (hF₀φ huv.symm)
      refine ((matchingOfBijection_adj_lr hbip.disjoint φ' ⟨v, hvL⟩ ⟨u, huR⟩).mpr ?_).symm
      rw [hφ'_eq, cyclePerm_apply_off c hcinj hv_off, hφ_vu]
  -- (3) φ' x ≠ y
  have hc0 : c 0 = x := by
    change compressWalk ω 0 = x
    rw [compressWalk_zero, h0]
  have hφ'x_ne : φ' x ≠ y := by
    rw [← hc0, hφ'_eq, cyclePerm_apply_cycle, zero_add, ← hφx, ← hc0]
    intro heq
    have h10 : (1 : Fin m) = 0 := hcinj (φ.injective heq)
    have hv := congrArg Fin.val h10
    rw [h1val] at hv
    simp at hv
  -- (4) revWalk ω ∈ revBridgeSet τ x y φ'
  let γ' : Fin (countTrue (revBits b) + 1) → {u : U // u ∈ L} := fun j =>
    revWalk γ ⟨j.1, by rw [← countTrue_revBits b]; exact j.2⟩
  have hrev_exp : revWalk ω = expandByBits (revBits b) γ' := by
    conv_lhs => rw [← expandByBits_compressWalk ω]
    exact revWalk_expandByBits b γ
  have hγ'_ns : IsNonStay γ' := by
    intro j
    have hj_lt : j.1 < m := lt_of_lt_of_eq j.2 (countTrue_revBits b)
    let k : Fin m := ⟨m - 1 - j.1, by omega⟩
    have h1 : γ' j.castSucc = γ k.succ := by
      dsimp only [γ', revWalk]; congr 1; ext
      simp only [Fin.rev, Fin.val_succ, k]
      change m + 1 - (j.1 + 1) = m - 1 - j.1 + 1
      omega
    have h2 : γ' j.succ = γ k.castSucc := by
      dsimp only [γ', revWalk]; congr 1; ext
      simp only [Fin.rev, Fin.val_castSucc, k]
      change m + 1 - (j.1 + 1 + 1) = m - 1 - j.1
      omega
    rw [h1, h2]
    exact (compressWalk_isNonStay ω k).symm
  have hrev_mem : revWalk ω ∈ revBridgeSet τ x y φ' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [revWalk_zero, hlast],
      by rw [revWalk_last, h0], ?_⟩
    have hm_rev : 0 < countTrue (revBits b) := by rw [countTrue_revBits]; omega
    let t0sub := (moveIdx (revBits b)).symm ⟨0, hm_rev⟩
    let t₀ : Fin (3 * τ) := t0sub.1
    have hpc0 : prefixCount (revBits b) t₀.1 = 0 :=
      congrArg Fin.val ((moveIdx (revBits b)).apply_symm_apply ⟨0, hm_rev⟩)
    have hstay_before : ∀ (k : ℕ) (hk : k ≤ t₀.1),
        revWalk ω ⟨k, by have := t₀.2; omega⟩ = x := by
      intro k hk
      have hpc_k : prefixCount (revBits b) k = 0 := by
        have := prefixCount_mono (revBits b) hk; omega
      rw [hrev_exp]; unfold expandByBits
      have hidx : (⟨prefixCount (revBits b) k,
          Nat.lt_succ_of_le (prefixCount_le_countTrue (revBits b) k)⟩ :
          Fin (countTrue (revBits b) + 1)) = 0 := Fin.ext hpc_k
      rw [hidx]
      change revWalk γ 0 = x
      rw [revWalk_zero]; dsimp only [γ]; rw [compressWalk_last, hlast]
    refine ⟨t₀, fun s hs => hstay_before s.1 (le_of_lt hs), hstay_before t₀.1 le_rfl, ?_⟩
    have hpc1 : prefixCount (revBits b) (t₀.1 + 1) = 1 := by
      have hs := prefixCount_succ (revBits b) t₀
      have ht0_true : revBits b t₀ = true := t0sub.2
      simp only [ht0_true, ↓reduceIte] at hs
      omega
    have hnext : revWalk ω t₀.succ = c (-1 : Fin m) := by
      rw [hrev_exp]; unfold expandByBits
      have hidx : (⟨prefixCount (revBits b) t₀.succ.1,
          Nat.lt_succ_of_le (prefixCount_le_countTrue (revBits b) t₀.succ.1)⟩ :
          Fin (countTrue (revBits b) + 1)) = ⟨1, by omega⟩ := Fin.ext (by simp [hpc1])
      rw [hidx]
      dsimp only [γ', revWalk, c]
      congr 1; ext
      have h1ne0 : (1 : Fin m) ≠ 0 := fun h => by
        have h01 := congrArg Fin.val h
        rw [h1val, Fin.val_zero] at h01
        omega
      have hm1_val : (-1 : Fin m).1 = m - 1 := by
        rw [Fin.val_neg]; simp only [h1ne0, ↓reduceIte, h1val]
      simp only [Fin.rev, Fin.val_castSucc, hm1_val]
      change m + 1 - (1 + 1) = m - 1
      omega
    rw [hnext]
    refine (Equiv.eq_symm_apply φ').mpr ?_
    rw [hφ'_eq, cyclePerm_apply_cycle, neg_add_cancel, hc0, hφx]
  -- (5) Exact (6.3) balance via Sec678Engine.lazy_cycle_switch_balance
  have hprob_rev :
      walkProb (pmLazy p φ') (3 * τ) (revWalk ω) =
        (1 / 2 : ℝ) ^ (3 * τ) * ∏ i : Fin m, pmChainQ p φ' (c (i + 1)) (c i) := by
    unfold pmLazy
    rw [hrev_exp, walkProb_lazy_expandByBits (pmChainQ p φ') (fun a => by simp [pmChainQ])
      (revBits b) hγ'_ns]
    congr 1
    unfold walkProb
    have hreidx1 :
        ∏ j : Fin (countTrue (revBits b)), pmChainQ p φ' (γ' j.castSucc) (γ' j.succ) =
        ∏ j : Fin m, pmChainQ p φ' (revWalk γ j.castSucc) (revWalk γ j.succ) := by
      refine Finset.prod_bij (fun j _ => ⟨j.1, lt_of_lt_of_eq j.2 (countTrue_revBits b)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun j _ => ⟨⟨j.1, by rw [countTrue_revBits]; exact j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => rfl)
    rw [hreidx1]
    have hrev_val : ∀ j : Fin m, revWalk γ j.castSucc = c (-j) ∧ revWalk γ j.succ = c (-(j + 1)) := by
      intro j
      constructor
      · by_cases hj0 : j = 0
        · subst hj0; simp only [neg_zero, Fin.castSucc_zero, revWalk_zero, hc0]
          dsimp only [γ]; rw [compressWalk_last, hlast]
        · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
          have hneg : (-j).1 = m - j.1 := by
            rw [Fin.val_neg]; simp [hj0]
          dsimp only [revWalk, c]; congr 1; ext
          simp only [Fin.rev, Fin.val_castSucc, hneg]
          change m + 1 - (j.1 + 1) = m - j.1
          omega
      · by_cases hlastj : j.1 + 1 = m
        · have hj1 : j + 1 = 0 := by
            ext; rw [Fin.val_add, h1val, hlastj, Nat.mod_self]; rfl
          rw [hj1, neg_zero]
          dsimp only [revWalk, c]; congr 1; ext
          simp only [Fin.rev, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
          change m + 1 - (j.1 + 1 + 1) = 0
          omega
        · have hlt : j.1 + 1 < m := by omega
          have hj1_val : (j + 1 : Fin m).1 = j.1 + 1 := by
            rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
          have hj1_ne : j + 1 ≠ 0 := fun h => by
            have := congrArg Fin.val h; rw [hj1_val] at this; simp at this
          have hneg : (-(j + 1)).1 = m - (j.1 + 1) := by
            rw [Fin.val_neg]; simp [hj1_ne, hj1_val]
          dsimp only [revWalk, c]; congr 1; ext
          simp only [Fin.rev, Fin.val_succ, Fin.val_castSucc, hneg]
          change m + 1 - (j.1 + 1 + 1) = m - (j.1 + 1)
          omega
    have hprod_neg :
        ∏ j : Fin m, pmChainQ p φ' (revWalk γ j.castSucc) (revWalk γ j.succ) =
        ∏ j : Fin m, pmChainQ p φ' (c (-j)) (c (-(j + 1))) :=
      Finset.prod_congr rfl fun j _ => by rw [(hrev_val j).1, (hrev_val j).2]
    rw [hprod_neg]
    let e : Fin m ≃ Fin m := (Equiv.addRight (1 : Fin m)).trans (Equiv.neg (Fin m))
    refine Fintype.prod_equiv e _ _ fun j => ?_
    have hneg_add : -(j + 1) + 1 = -j := by simp
    change pmChainQ p φ' (c (-j)) (c (-(j + 1))) = pmChainQ p φ' (c (-(j + 1) + 1)) (c (-(j + 1)))
    rw [hneg_add]
  have hbal63 :
      pmWeight p φ * walkProb (pmLazy p φ) (3 * τ) ω =
        pmWeight p φ' * walkProb (pmLazy p φ') (3 * τ) (revWalk ω) := by
    let p' : {u : U // u ∈ L} → {u : U // u ∈ L} → ℝ := fun a b =>
      if 0 < p a.1 (φ b).1 then p a.1 (φ b).1 else 1 / 2
    have hp'_bnd : ∀ a b, 0 < p' a b ∧ p' a b < 1 := by
      intro a b
      dsimp only [p']
      split_ifs with hpos_p
      · refine ⟨hpos_p, ?_⟩
        have hadj : J.Adj a.1 (φ b).1 := by
          by_contra hn; rw [hp_zero _ _ hn] at hpos_p; exact lt_irrefl 0 hpos_p
        have hle := (hp_bnd a.1 (φ b).1 hadj).2
        have hlt : 3 / (2 * D) < 1 := by rw [div_lt_one (by linarith)]; linarith
        exact lt_of_le_of_lt hle hlt
      · norm_num
    have hp'_of_adj : ∀ a b, J.Adj a.1 (φ b).1 → p' a b = p a.1 (φ b).1 := by
      intro a b hadj
      have hpos_p : 0 < p a.1 (φ b).1 :=
        lt_of_lt_of_le (by positivity) (hp_bnd a.1 (φ b).1 hadj).1
      simp only [p', hpos_p, ↓reduceIte]
    have hcore := lazy_cycle_switch_balance hm2 p' id c hcinj hp'_bnd
    have hW1 : vertexMatchWeight p' id = pmWeight p φ := by
      unfold vertexMatchWeight pmWeight
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [id_eq, hp'_of_adj a a (hφ a)]
    have hW2 : vertexMatchWeight p' (cycleSwitchMatching id c) = pmWeight p φ' := by
      unfold vertexMatchWeight pmWeight
      refine Finset.prod_congr rfl fun a _ => ?_
      have hsw : cycleSwitchMatching id c a = cyclePerm c hcinj a :=
        (cyclePerm_eq_cycleSwitchMatching c hcinj a).symm
      rw [hsw]
      have hadj : J.Adj a.1 (φ (cyclePerm c hcinj a)).1 := by rw [← hφ'_eq a]; exact hφ'J a
      rw [hp'_of_adj a (cyclePerm c hcinj a) hadj, ← hφ'_eq a]
    have hQ1 :
        ∏ i : Fin m, matchingChainKernel p' id (c i) (c (i + 1)) =
        ∏ i : Fin m, pmChainQ p φ (c i) (c (i + 1)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold matchingChainKernel pmChainQ pmStay
      have hne := (hstep_adj i).1
      simp only [hne, ↓reduceIte, id_eq]
      rw [hp'_of_adj (c i) (c (i + 1)) (hstep_adj i).2, hp'_of_adj (c i) (c i) (hφ (c i))]
    have hQ2 :
        ∏ i : Fin m, matchingChainKernel p' (cycleSwitchMatching id c) (c (i + 1)) (c i) =
        ∏ i : Fin m, pmChainQ p φ' (c (i + 1)) (c i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold matchingChainKernel pmChainQ pmStay
      have hne : c (i + 1) ≠ c i := (hstep_adj i).1.symm
      simp only [hne, ↓reduceIte]
      have hs1 : cycleSwitchMatching id c (c i) = cyclePerm c hcinj (c i) :=
        (cyclePerm_eq_cycleSwitchMatching c hcinj (c i)).symm
      have hs2 : cycleSwitchMatching id c (c (i + 1)) = cyclePerm c hcinj (c (i + 1)) :=
        (cyclePerm_eq_cycleSwitchMatching c hcinj (c (i + 1))).symm
      rw [hs1, hs2]
      have hadj1 : J.Adj (c (i + 1)).1 (φ (cyclePerm c hcinj (c i))).1 := by
        rw [cyclePerm_apply_cycle]; exact hφ (c (i + 1))
      have hadj2 : J.Adj (c (i + 1)).1 (φ (cyclePerm c hcinj (c (i + 1)))).1 := by
        rw [← hφ'_eq]; exact hφ'J (c (i + 1))
      rw [hp'_of_adj _ _ hadj1, hp'_of_adj _ _ hadj2, ← hφ'_eq (c i), ← hφ'_eq (c (i + 1))]
    dsimp only at hcore
    rw [hW1, hW2, hQ1, hQ2] at hcore
    rw [hprob_fwd, hprob_rev]
    calc
      pmWeight p φ * ((1 / 2 : ℝ) ^ (3 * τ) * ∏ i : Fin m, pmChainQ p φ (c i) (c (i + 1)))
          = (1 / 2 : ℝ) ^ (3 * τ) * (pmWeight p φ * ∏ i : Fin m, pmChainQ p φ (c i) (c (i + 1))) := by
            ring
      _ = (1 / 2 : ℝ) ^ (3 * τ) * (pmWeight p φ' * ∏ i : Fin m, pmChainQ p φ' (c (i + 1)) (c i)) := by
            rw [hcore]
      _ = pmWeight p φ' * ((1 / 2 : ℝ) ^ (3 * τ) * ∏ i : Fin m, pmChainQ p φ' (c (i + 1)) (c i)) := by
            ring
  exact ⟨hφ'J, hF₀φ', hφ'x_ne, hrev_mem, hbal63⟩

/-- Prefix trajectory staying at `x` for `k` steps and then stepping to `z`. -/
def firstMovePrefix {S : Type*} (k : ℕ) (x z : S) : Fin (k + 2) → S :=
  fun i => if i.1 ≤ k then x else z

/-- Reverse-bridge mass upper bound for fixed `φ'` avoiding `(x, y)`:
`∑ ω' ∈ revBridgeSet τ x y φ', walkProb (pmLazy p φ') (3 * τ) ω' ≤ (3 * C_1 + 1) / (d * N)`. -/
theorem reverse_bridge_mass_ub
    {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D : ℝ) (hD : 6 ≤ D)
    (hp_symm : ∀ u v, p u v = p v u)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (hp_deg : ∀ u, ∑ v, p u v = 1)
    (φ' : {u : U // u ∈ L} ≃ {v : U // v ∈ R}) (hφ' : ∀ i, J.Adj i.1 (φ' i).1)
    (hne : Nonempty {u : U // u ∈ L})
    (x : {u : U // u ∈ L}) (y : {v : U // v ∈ R}) (hφ'x : φ' x ≠ y)
    {τ d : ℕ} {C_1 : ℝ} (hC1 : 0 ≤ C_1) (hd_pos : 0 < (d : ℝ))
    (h3D : 3 / D ≤ C_1 / (d : ℝ))
    (hmix : ∀ j : ℕ, τ ≤ j → ∀ a b : {u : U // u ∈ L},
      markovPow (pmLazy p φ') j a b ≤ (3 / 2 : ℝ) * pmStationary p φ' b)
    (htail_rev : (1 / 2 : ℝ) ^ τ ≤ 1 / ((d : ℝ) * (Fintype.card {u : U // u ∈ L} : ℝ))) :
    ∑ ω' ∈ revBridgeSet τ x y φ', walkProb (pmLazy p φ') (3 * τ) ω' ≤
      (3 * C_1 + 1) / ((d : ℝ) * (Fintype.card {u : U // u ∈ L} : ℝ)) := by
  rcases pmChainQ_props hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ' hφ' hne with
    ⟨hQ_nn, hQ_row, _, _, _, _, _, _, _, hQ_le, _, hpi_bnd⟩
  have hQ_diag : ∀ a, pmChainQ p φ' a a = 0 := fun a => by simp [pmChainQ]
  have hL_nn : ∀ a b, 0 ≤ pmLazy p φ' a b := lazyKernel_nonneg _ hQ_nn
  have hL_row : ∀ a, ∑ b, pmLazy p φ' a b = 1 := lazyKernel_row_sum _ hQ_row
  set N := (Fintype.card {u : U // u ∈ L} : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set z_y := φ'.symm y
  have hxz_ne : x ≠ z_y := fun h => hφ'x (by rw [h, φ'.apply_symm_apply])
  let B_at : Fin τ → Finset (Fin (3 * τ + 1) → {u : U // u ∈ L}) := fun t₀ =>
    Finset.univ.filter (fun ω' =>
      ω' 0 = x ∧ ω' (Fin.last (3 * τ)) = x ∧
      walkPrefix (t₀.1 + 1) (by omega) ω' = firstMovePrefix t₀.1 x z_y)
  let B_late : Finset (Fin (3 * τ + 1) → {u : U // u ∈ L}) :=
    Finset.univ.filter (fun ω' =>
      ω' 0 = x ∧ walkPrefix τ (by omega) ω' = fun _ => x)
  have hcover : revBridgeSet τ x y φ' ⊆ (Finset.univ : Finset (Fin τ)).biUnion B_at ∪ B_late := by
    intro ω' hω'
    rcases (Finset.mem_filter.mp hω').2 with ⟨h0, hl, t₀, hbefore, hat, hsucc⟩
    by_cases ht : t₀.1 < τ
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨t₀.1, ht⟩, Finset.mem_univ _, ?_⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl, ?_⟩
      funext i
      have hi_le : i.1 ≤ t₀.1 + 1 := Nat.le_of_lt_succ i.2
      unfold walkPrefix firstMovePrefix
      by_cases hi : i.1 ≤ t₀.1
      · simp only [hi, ↓reduceIte]
        by_cases hilt : i.1 < t₀.1
        · exact hbefore ⟨i.1, by omega⟩ hilt
        · have hieq : i.1 = t₀.1 := by omega
          have hidx : (⟨i.1, by omega⟩ : Fin (3 * τ + 1)) = t₀.castSucc := Fin.ext hieq
          rw [hidx]; exact hat
      · simp only [hi, ↓reduceIte]
        have hieq : i.1 = t₀.1 + 1 := by omega
        have hidx : (⟨i.1, by omega⟩ : Fin (3 * τ + 1)) = t₀.succ := Fin.ext hieq
        rw [hidx]; exact hsucc
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, ?_⟩)
      funext i
      unfold walkPrefix
      by_cases hilt : i.1 < t₀.1
      · exact hbefore ⟨i.1, by omega⟩ hilt
      · have hieq : i.1 = t₀.1 := by omega
        have hidx : (⟨i.1, by omega⟩ : Fin (3 * τ + 1)) = t₀.castSucc := Fin.ext hieq
        rw [hidx]; exact hat
  have hlate_le : ∑ ω' ∈ B_late, walkProb (pmLazy p φ') (3 * τ) ω' ≤ 1 / ((d : ℝ) * N) := by
    rw [sum_walkProb_prefix_uncond (pmLazy p φ') hL_row (by omega : τ ≤ 3 * τ) x
      (fun α => α = fun _ => x)]
    have hsing :
        Finset.univ.filter (fun α : Fin (τ + 1) → {u : U // u ∈ L} =>
          α 0 = x ∧ α = fun _ => x) = {fun _ => x} := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact h.2
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [hsing, Finset.sum_singleton]
    have hw : walkProb (pmLazy p φ') τ (fun _ => x) = (1 / 2 : ℝ) ^ τ := by
      unfold walkProb pmLazy lazyKernel; simp [hQ_diag]
    rw [hw]; exact htail_rev
  have hearly_t : ∀ t₀ : Fin τ,
      ∑ ω' ∈ B_at t₀, walkProb (pmLazy p φ') (3 * τ) ω' ≤
        (1 / 2 : ℝ) ^ (t₀.1 + 1) * ((3 * C_1) / ((d : ℝ) * N)) := by
    intro t₀
    rw [sum_walkProb_prefix_eq (pmLazy p φ') (k := t₀.1 + 1) (by omega) x x
      (fun α => α = firstMovePrefix t₀.1 x z_y)]
    have hsing :
        Finset.univ.filter (fun α : Fin (t₀.1 + 1 + 1) → {u : U // u ∈ L} =>
          α 0 = x ∧ α = firstMovePrefix t₀.1 x z_y) = {firstMovePrefix t₀.1 x z_y} := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact h.2
      · rintro rfl; exact ⟨by simp [firstMovePrefix], rfl⟩
    rw [hsing, Finset.sum_singleton]
    have hlast_z : firstMovePrefix t₀.1 x z_y (Fin.last (t₀.1 + 1)) = z_y := by
      unfold firstMovePrefix; simp
    rw [hlast_z]
    have hwp : walkProb (pmLazy p φ') (t₀.1 + 1) (firstMovePrefix t₀.1 x z_y) =
        (1 / 2 : ℝ) ^ (t₀.1 + 1) * pmChainQ p φ' x z_y := by
      unfold walkProb
      rw [Fin.prod_univ_castSucc]
      have hpre :
          ∏ i : Fin t₀.1, pmLazy p φ'
            (firstMovePrefix t₀.1 x z_y i.castSucc.castSucc)
            (firstMovePrefix t₀.1 x z_y i.castSucc.succ) = (1 / 2 : ℝ) ^ t₀.1 := by
        have hpt : ∀ i : Fin t₀.1,
            pmLazy p φ' (firstMovePrefix t₀.1 x z_y i.castSucc.castSucc)
              (firstMovePrefix t₀.1 x z_y i.castSucc.succ) = 1 / 2 := fun i => by
          have h1 : firstMovePrefix t₀.1 x z_y i.castSucc.castSucc = x := by
            unfold firstMovePrefix; simp [Nat.le_of_lt i.2]
          have h2 : firstMovePrefix t₀.1 x z_y i.castSucc.succ = x := by
            unfold firstMovePrefix; simp [Nat.succ_le_of_lt i.2]
          rw [h1, h2]; unfold pmLazy lazyKernel; simp [hQ_diag]
        simp [hpt]
      have hstep :
          pmLazy p φ'
            (firstMovePrefix t₀.1 x z_y (Fin.last t₀.1).castSucc)
            (firstMovePrefix t₀.1 x z_y (Fin.last t₀.1).succ) =
          (1 / 2 : ℝ) * pmChainQ p φ' x z_y := by
        have h1 : firstMovePrefix t₀.1 x z_y (Fin.last t₀.1).castSucc = x := by
          unfold firstMovePrefix; simp
        have h2 : firstMovePrefix t₀.1 x z_y (Fin.last t₀.1).succ = z_y := by
          unfold firstMovePrefix; simp
        rw [h1, h2]; unfold pmLazy lazyKernel; simp only [hxz_ne, ↓reduceIte]; ring
      rw [hpre, hstep, pow_succ]; ring
    have hmp : markovPow (pmLazy p φ') (3 * τ - (t₀.1 + 1)) z_y x ≤ 3 / N := by
      have h1 := hmix (3 * τ - (t₀.1 + 1)) (by omega) z_y x
      have h2 := (hpi_bnd x).2
      calc
        markovPow (pmLazy p φ') (3 * τ - (t₀.1 + 1)) z_y x
            ≤ (3 / 2 : ℝ) * pmStationary p φ' x := h1
        _ ≤ (3 / 2 : ℝ) * (2 / N) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 3 / N := by ring
    have hmp_nn : 0 ≤ markovPow (pmLazy p φ') (3 * τ - (t₀.1 + 1)) z_y x := by
      rw [← sum_walkProb_eq_markovPow]
      exact Finset.sum_nonneg fun _ _ => walkProb_nonneg hL_nn _ _
    rw [hwp]
    have hQ_ub : pmChainQ p φ' x z_y ≤ C_1 / (d : ℝ) := le_trans (hQ_le x z_y) h3D
    calc
      (1 / 2 : ℝ) ^ (t₀.1 + 1) * pmChainQ p φ' x z_y *
          markovPow (pmLazy p φ') (3 * τ - (t₀.1 + 1)) z_y x
          ≤ (1 / 2 : ℝ) ^ (t₀.1 + 1) * (C_1 / (d : ℝ)) * (3 / N) := by
            have h1 : (1 / 2 : ℝ) ^ (t₀.1 + 1) * pmChainQ p φ' x z_y ≤
                (1 / 2 : ℝ) ^ (t₀.1 + 1) * (C_1 / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hQ_ub (by positivity)
            exact mul_le_mul h1 hmp hmp_nn (by positivity)
      _ = (1 / 2 : ℝ) ^ (t₀.1 + 1) * ((3 * C_1) / ((d : ℝ) * N)) := by ring
  have hgeom : ∑ t₀ : Fin τ, (1 / 2 : ℝ) ^ (t₀.1 + 1) ≤ 1 := by
    have hrw : ∑ t₀ : Fin τ, (1 / 2 : ℝ) ^ (t₀.1 + 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range τ, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1))]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_comm]
    rw [hrw, geom_sum_eq (by norm_num)]
    have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ τ - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ τ := by ring
    rw [hrew]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ τ := by positivity
    linarith
  have hearly_le :
      ∑ ω' ∈ (Finset.univ : Finset (Fin τ)).biUnion B_at, walkProb (pmLazy p φ') (3 * τ) ω' ≤
        (3 * C_1) / ((d : ℝ) * N) := by
    calc
      _ ≤ ∑ t₀ : Fin τ, ∑ ω' ∈ B_at t₀, walkProb (pmLazy p φ') (3 * τ) ω' :=
          lemma61_sum_biUnion_le fun _ => walkProb_nonneg hL_nn _ _
      _ ≤ ∑ t₀ : Fin τ, (1 / 2 : ℝ) ^ (t₀.1 + 1) * ((3 * C_1) / ((d : ℝ) * N)) :=
          Finset.sum_le_sum fun t₀ _ => hearly_t t₀
      _ = (∑ t₀ : Fin τ, (1 / 2 : ℝ) ^ (t₀.1 + 1)) * ((3 * C_1) / ((d : ℝ) * N)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((3 * C_1) / ((d : ℝ) * N)) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = (3 * C_1) / ((d : ℝ) * N) := one_mul _
  have hnn : ∀ ω', 0 ≤ walkProb (pmLazy p φ') (3 * τ) ω' := fun ω' => walkProb_nonneg hL_nn _ ω'
  calc
    ∑ ω' ∈ revBridgeSet τ x y φ', walkProb (pmLazy p φ') (3 * τ) ω'
        ≤ ∑ ω' ∈ (Finset.univ : Finset (Fin τ)).biUnion B_at ∪ B_late,
            walkProb (pmLazy p φ') (3 * τ) ω' :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun ω' _ _ => hnn ω'
    _ ≤ (∑ ω' ∈ (Finset.univ : Finset (Fin τ)).biUnion B_at, walkProb (pmLazy p φ') (3 * τ) ω') +
          (∑ ω' ∈ B_late, walkProb (pmLazy p φ') (3 * τ) ω') :=
          lemma61_sum_union_le hnn
    _ ≤ (3 * C_1) / ((d : ℝ) * N) + 1 / ((d : ℝ) * N) := add_le_add hearly_le hlate_le
    _ = (3 * C_1 + 1) / ((d : ℝ) * N) := by ring

end CycleSwitchRevMass

/-! ## Part H: Parameter Verification, Transfer to `SimpleGraph`, and `Prop_Lemma61` -/

section MainLemma61

/-- Elementary exponential upper bound `Real.exp ((m : ℝ) / 2) ≤ 2 ^ m`. -/
lemma exp_half_nat_le_two_pow (m : ℕ) : Real.exp ((m : ℝ) / 2) ≤ (2 : ℝ) ^ m := by
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      norm_num; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hrew : Real.exp ((m : ℝ) / 2) = (Real.exp (1 / 2 : ℝ)) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hrew]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hhalf m

/-- Conditional edge inclusion bound at the level of left-to-right partner bijections `φ : LU ≃ RU`. -/
theorem bijection_conditional_edge_bound
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj]
    (hJU : J ≤ Spec.induceFinset H U)
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts J L R)
    (p : U → U → ℝ) (D C_P T : ℝ)
    (hD : 6 ≤ D) (hCP : 0 < C_P) (hT : 3 ≤ T) (hgap_le : 1 ≤ 6 * C_P * T ^ 2)
    (hp_symm : ∀ u v, p u v = p v u)
    (hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0)
    (hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D) ≤ p u v ∧ p u v ≤ 3 / (2 * D))
    (hp_deg : ∀ u, ∑ v, p u v = 1)
    (hdeg_lo : ∀ u : U, (2 / 3 : ℝ) * D ≤ (J.degree u : ℝ))
    (hP : ConditionP J C_P T)
    (hcard_exp : (Fintype.card {u : U // u ∈ L} : ℝ) ≤ Real.exp T)
    (hne : Nonempty {u : U // u ∈ L})
    {d τ u r : ℕ} {C_1 q : ℝ}
    (hC1 : 0 < C_1) (hd_pos : 0 < (d : ℝ)) (hdT : (d : ℝ) ≤ T)
    (h3D : 3 / D ≤ C_1 / (d : ℝ)) (hq_eq : q = C_1 / (d : ℝ))
    (hq_le : q ≤ 1 / 4) (h100q : 100 * q ≤ 1 / 48)
    (hr1 : 1 ≤ r) (h2ru : 2 * r ≤ u) (hu_lt : u < 2 * r + 2)
    (hgirth : Spec.girthGt H (4 * u))
    (hτ_mix : 12 * C_P * T ^ 2 * (T + 2) ≤ (τ : ℝ))
    (hτ_10T : 10 * T ≤ (τ : ℝ))
    (htail_S : ((2 * τ : ℕ) : ℝ) * 10 * (4 * (r : ℝ) + 1) * q ^ r ≤ 1 / 48)
    (htail_c1 : 6 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24)
    (htail_c2 : 3 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24)
    (F₀ : SimpleGraph U) [DecidableRel F₀.Adj]
    (hF₀J : F₀ ≤ J) (hF₀deg : ∀ u : U, F₀.degree u ≤ 1)
    (hS_ball : ∀ v : V, ∀ l : ℕ, 1 ≤ l → l ≤ u →
      (((Finset.univ.filter (fun u : U => F₀.degree u = 1)).map
          ⟨Subtype.val, Subtype.val_injective⟩) ∩ Spec.ballFinset H v l).card ≤ 10 * (2 * l + 1))
    (x : {u : U // u ∈ L}) (y : {v : U // v ∈ R})
    (hF₀x : F₀.degree x.1 = 0) :
    let Ω_F0 := Finset.univ.filter (fun φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R} =>
      (∀ i, J.Adj i.1 (φ i).1) ∧ F₀ ≤ matchingOfBijection hbip.disjoint φ)
    ∑ φ ∈ Ω_F0.filter (fun φ => φ x = y), pmWeight p φ ≤
      ((8 * (3 * C_1 + 1)) / (d : ℝ)) * ∑ φ ∈ Ω_F0, pmWeight p φ := by
  intro Ω_F0
  set S : Finset V :=
    (Finset.univ.filter (fun u : U => F₀.degree u = 1)).map ⟨Subtype.val, Subtype.val_injective⟩
  set N := (Fintype.card {u : U // u ∈ L} : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq_nn : 0 ≤ q := by rw [hq_eq]; positivity
  have h3Dq : 3 / D ≤ q := by rw [hq_eq]; exact h3D
  have hxS : x.1.1 ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rintro ⟨w, hw1, hweq⟩
    have : w = x.1 := Subtype.ext hweq
    rw [this, hF₀x] at hw1
    omega
  have hW_nn : ∀ φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R}, 0 ≤ pmWeight p φ := fun φ => by
    unfold pmWeight
    refine Finset.prod_nonneg fun i _ => ?_
    by_cases hadj : J.Adj i.1 (φ i).1
    · have hb := hp_bnd i.1 (φ i).1 hadj
      have hle : 3 / (2 * D) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact mul_nonneg (le_trans (by positivity) hb.1) (by linarith)
    · rw [hp_zero _ _ hadj]; norm_num
  have hmix_all : ∀ φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R}, (∀ i, J.Adj i.1 (φ i).1) →
      ∀ j : ℕ, τ ≤ j → ∀ a b : {u : U // u ∈ L},
        ((1 / 2 : ℝ) * pmStationary p φ b ≤ markovPow (pmLazy p φ) j a b ∧
          markovPow (pmLazy p φ) j a b ≤ (3 / 2 : ℝ) * pmStationary p φ b) ∧
        ((1 / 2 : ℝ) * pmStationary p φ b ≤ markovPow (pmLazyRev p φ) j a b ∧
          markovPow (pmLazyRev p φ) j a b ≤ (3 / 2 : ℝ) * pmStationary p φ b) := by
    intro φ hφ j hj a b
    exact pmLazy_mixing_62 J L R hbip p D C_P T hD hCP (by linarith) hgap_le
      hp_symm hp_zero hp_bnd hp_deg hdeg_lo hP hcard_exp φ hφ hne j
      (le_trans hτ_mix (by exact_mod_cast hj)) a b
  have htail_rev : (1 / 2 : ℝ) ^ τ ≤ 1 / ((d : ℝ) * N) := by
    have h2 : (d : ℝ) * N ≤ (2 : ℝ) ^ τ := by
      have h1 : (d : ℝ) * N ≤ Real.exp (2 * T) := by
        have hd_exp : (d : ℝ) ≤ Real.exp T := le_trans hdT (by linarith [Real.add_one_le_exp T])
        calc
          (d : ℝ) * N ≤ Real.exp T * Real.exp T :=
            mul_le_mul hd_exp hcard_exp (le_of_lt hN_pos) (le_of_lt (Real.exp_pos T))
          _ = Real.exp (2 * T) := by rw [← Real.exp_add]; congr 1; ring
      exact le_trans h1 (le_trans (Real.exp_le_exp.mpr (by linarith)) (exp_half_nat_le_two_pow τ))
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) h2
  have htail_stay_all : ∀ φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R}, (∀ i, J.Adj i.1 (φ i).1) →
      (1 / 2 : ℝ) ^ (3 * τ) ≤ (1 / 12 : ℝ) * markovPow (pmLazy p φ) (3 * τ) x x := by
    intro φ hφ
    have hM_lo := (hmix_all φ hφ (3 * τ) (by omega) x x).1.1
    have hpi_lo := (pmChainQ_props hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ hφ hne).2.2.2.2.2.2.2.2.2.2.2 x
    have h48_le : 48 * Real.exp T ≤ (2 : ℝ) ^ (3 * τ) := by
      have h64 : (48 : ℝ) ≤ Real.exp 6 := by
        have h2e : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 6
        rw [← Real.exp_nat_mul] at h2e; norm_num at h2e; linarith
      calc
        48 * Real.exp T ≤ Real.exp 6 * Real.exp T :=
          mul_le_mul_of_nonneg_right h64 (le_of_lt (Real.exp_pos T))
        _ = Real.exp (6 + T) := (Real.exp_add 6 T).symm
        _ ≤ Real.exp (((3 * τ : ℕ) : ℝ) / 2) := by
              apply Real.exp_le_exp.mpr
              push_cast; linarith
        _ ≤ (2 : ℝ) ^ (3 * τ) := exp_half_nat_le_two_pow (3 * τ)
    have h48N : (1 / 2 : ℝ) ^ (3 * τ) ≤ 1 / (48 * N) := by
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (le_trans (by linarith) h48_le)
    calc
      (1 / 2 : ℝ) ^ (3 * τ) ≤ 1 / (48 * N) := h48N
      _ = (1 / 12 : ℝ) * ((1 / 2 : ℝ) * (1 / (2 * N))) := by ring
      _ ≤ (1 / 12 : ℝ) * ((1 / 2 : ℝ) * pmStationary p φ x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi_lo.1 (by norm_num)) (by norm_num)
      _ ≤ (1 / 12 : ℝ) * markovPow (pmLazy p φ) (3 * τ) x x :=
            mul_le_mul_of_nonneg_left hM_lo (by norm_num)
  let Ω_e := Ω_F0.filter (fun φ => φ x = y)
  let Ω_not_e := Ω_F0.filter (fun φ => φ x ≠ y)
  let A : ({u : U // u ∈ L} ≃ {v : U // v ∈ R}) → Finset (Fin (3 * τ + 1) → {u : U // u ∈ L}) :=
    fun φ => Finset.univ.filter (fun ω => IsAdmissibleBridge S x ω ∧ walkProb (pmLazy p φ) (3 * τ) ω ≠ 0)
  let B : ({u : U // u ∈ L} ≃ {v : U // v ∈ R}) → Finset (Fin (3 * τ + 1) → {u : U // u ∈ L}) :=
    fun φ' => revBridgeSet τ x y φ'
  have hratio :
      ∑ φ ∈ Ω_e, pmWeight p φ ≤
        (((3 * C_1 + 1) / ((d : ℝ) * N)) / (1 / (8 * N))) * ∑ φ' ∈ Ω_not_e, pmWeight p φ' := by
    refine switch_conditional_mass_ratio Ω_e Ω_not_e (pmWeight p) hW_nn A B
      (fun φ ω => walkProb (pmLazy p φ) (3 * τ) ω)
      (fun φ' ω' => walkProb (pmLazy p φ') (3 * τ) ω')
      (fun φ' ω' => by
        by_cases hφ' : ∀ i, J.Adj i.1 (φ' i).1
        · exact walkProb_nonneg (lazyKernel_nonneg _
            (pmChainQ_props hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ' hφ' hne).1) _ ω'
        · -- Note: B φ' is only summed over φ' ∈ Ω_not_e, where hφ' holds, but switch_conditional_mass_ratio
          -- asks for universal nonnegativity; verify pmChainQ is nonneg for ALL φ' if 1 - pmStay > 0!
          refine walkProb_nonneg (lazyKernel_nonneg _ fun i j => ?_) _ ω'
          unfold pmChainQ pmStay
          split_ifs
          · exact le_rfl
          · have hnum : 0 ≤ p i.1 (φ' j).1 := by
              by_cases ha : J.Adj i.1 (φ' j).1
              · exact le_trans (by positivity) (hp_bnd _ _ ha).1
              · rw [hp_zero _ _ ha]
            have hden : 0 ≤ 1 - p i.1 (φ' i).1 := by
              by_cases ha : J.Adj i.1 (φ' i).1
              · have := (hp_bnd _ _ ha).2
                have hle : 3 / (2 * D) ≤ 1 / 4 := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                linarith
              · rw [hp_zero _ _ ha]; norm_num
            exact div_nonneg hnum hden)
      (fun φ ω => (walkCyclePerm ω).trans φ)
      (fun _ ω => revWalk ω)
      (1 / (8 * N)) ((3 * C_1 + 1) / ((d : ℝ) * N)) (by positivity)
      ?_ ?_ ?_ ?_ ?_
    · intro φ hφ
      have hφ_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2.1
      exact admissible_bridge_mass_lb H U J hJU hbip p D hD hp_symm hp_zero hp_bnd hp_deg
        φ hφ_mem hne S x hxS hq_nn h3Dq hq_le h100q hr1 h2ru hu_lt hgirth hS_ball
        (hmix_all φ hφ_mem) htail_S (htail_stay_all φ hφ_mem) htail_c1 htail_c2
    · intro φ' hφ'
      have hφ'_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ').1).2.1
      have hφ'_ne := (Finset.mem_filter.mp hφ').2
      exact reverse_bridge_mass_ub hbip p D hD hp_symm hp_zero hp_bnd hp_deg φ' hφ'_mem hne
        x y hφ'_ne (le_of_lt hC1) hd_pos h3D (fun j hj a b => (hmix_all φ' hφ'_mem j hj a b).1.2)
        htail_rev
    · intro φ hφ ω hω
      rcases Finset.mem_filter.mp hφ with ⟨hφF0, hφx⟩
      rcases (Finset.mem_filter.mp hφF0).2 with ⟨hφJ, hF₀φ⟩
      rcases (Finset.mem_filter.mp hω).2 with ⟨hAdm, hnz⟩
      rcases admissible_cycle_switch_props U J hbip p D hD hp_zero hp_bnd F₀ hF₀J hF₀deg
          φ hφJ hF₀φ x y hφx ω hAdm hnz with ⟨h1, h2, h3, h4, _⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, h3⟩, h4⟩
    · intro φ₁ _ ω₁ _ φ₂ _ ω₂ _ hswap hrev
      have hω : ω₁ = ω₂ := by rw [← revWalk_revWalk ω₁, hrev, revWalk_revWalk ω₂]
      subst hω
      refine ⟨?_, rfl⟩
      exact Equiv.ext fun i => by
        have h := congrArg (fun e => e ((walkCyclePerm ω₁).symm i)) hswap
        simpa using h
    · intro φ hφ ω hω
      rcases Finset.mem_filter.mp hφ with ⟨hφF0, hφx⟩
      rcases (Finset.mem_filter.mp hφF0).2 with ⟨hφJ, hF₀φ⟩
      rcases (Finset.mem_filter.mp hω).2 with ⟨hAdm, hnz⟩
      exact le_of_eq (admissible_cycle_switch_props U J hbip p D hD hp_zero hp_bnd F₀ hF₀J hF₀deg
        φ hφJ hF₀φ x y hφx ω hAdm hnz).2.2.2.2
  have hconst :
      ((3 * C_1 + 1) / ((d : ℝ) * N)) / (1 / (8 * N)) = (8 * (3 * C_1 + 1)) / (d : ℝ) := by
    field_simp [ne_of_gt hN_pos, ne_of_gt hd_pos]
  rw [hconst] at hratio
  have hsub_F0 : Ω_not_e ⊆ Ω_F0 := Finset.filter_subset _ _
  calc
    ∑ φ ∈ Ω_e, pmWeight p φ
        ≤ ((8 * (3 * C_1 + 1)) / (d : ℝ)) * ∑ φ' ∈ Ω_not_e, pmWeight p φ' := hratio
    _ ≤ ((8 * (3 * C_1 + 1)) / (d : ℝ)) * ∑ φ ∈ Ω_F0, pmWeight p φ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_F0 fun φ _ _ => hW_nn φ) (by positivity)

/-- Formal statement of Section 6 Lemma 6.1 (Conditional partner bound for weighted perfect matchings).
Note `C_part > 0` depends ONLY on `c_J, C_J`, preceding the universal quantifier over `C_P > 0`. -/
def Prop_Lemma61 : Prop :=
  ∀ (c_J C_J : ℝ), 0 < c_J → c_J ≤ C_J →
    ∃ C_part : ℝ, 0 < C_part ∧
      ∀ (C_P : ℝ), 0 < C_P →
        ∃ d₀ : ℕ, 16 ≤ d₀ ∧
          ∀ (d : ℕ), d₀ ≤ d →
            ∃ M_g T₀ : ℝ, 0 < M_g ∧ 2 ≤ T₀ ∧
              ∀ (T : ℝ), T₀ ≤ T →
                ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
                  (H : SimpleGraph V) [DecidableRel H.Adj]
                  (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
                  (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj] (D_J : ℝ),
                  BipartiteParts H L R →
                  (Fintype.card V : ℝ) ≤ Real.exp T →
                  Spec.girthGt H ⌈M_g * Real.log T⌉₊ →
                  ConditionP H C_P T →
                  ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
                  U.Nonempty →
                  J ≤ Spec.induceFinset H U →
                  c_J * (d : ℝ) ≤ D_J →
                  D_J ≤ C_J * (d : ℝ) →
                  ConditionP J C_P T →
                  ConditionB J (Spec.induceLeft L U) (Spec.induceRight R U) D_J (1 / 2) →
                  Nonempty {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} ∧
                  ∃ μ : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} → ℝ,
                    (∀ F, 0 ≤ μ F) ∧
                    (∑ F, μ F = 1) ∧
                    ∀ (F₀ : SimpleGraph U) [DecidableRel F₀.Adj],
                      F₀ ≤ J →
                      (∀ u : U, F₀.degree u ≤ 1) →
                      (∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}, F₀ ≤ F.1) →
                      (let S : Finset V :=
                        (Finset.univ.filter (fun u : U => F₀.degree u = 1)).map
                          ⟨Subtype.val, Subtype.val_injective⟩
                       ∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ Spec.sec6_u d T →
                         (S ∩ Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1)) →
                      ∀ (u v : U), J.Adj u v → F₀.degree u = 0 → F₀.degree v = 0 →
                        (∑ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F},
                          if F₀ ≤ F.1 ∧ F.1.Adj u v then μ F else 0) ≤
                        (C_part / (d : ℝ)) *
                        (∑ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F},
                          if F₀ ≤ F.1 then μ F else 0)

/-- Standalone quantitative parameter verification for Section 6 Lemma 6.1,
keeping numeric `nlinarith` calls isolated from graph-theoretic context. -/
lemma lemma61_param_bounds
    (c_J C_P T D_J : ℝ) (d : ℕ)
    (hcJ : 0 < c_J) (hCP : 0 < C_P)
    (hd16 : 16 ≤ d)
    (hd5000 : 5000 * (3 / c_J) ≤ (d : ℝ))
    (hd_sq : (3 / c_J) ^ 2 ≤ (d : ℝ))
    (hT3 : 3 ≤ T) (hdT : (d : ℝ) ≤ T)
    (hT_gap : 1 / (6 * C_P) + 1 ≤ T)
    (hT_S : 48 * 410000 * (24 * C_P + 11) ≤ T)
    (hT_c : 24 * 54 * (24 * C_P + 11) ^ 2 ≤ T)
    (hcJd : c_J * (d : ℝ) ≤ D_J) :
    let C_1 : ℝ := 3 / c_J
    let u : ℕ := Spec.sec6_u d T
    let r : ℕ := u / 2
    let τ : ℕ := max ⌈12 * C_P * T ^ 2 * (T + 2)⌉₊ ⌈10 * T⌉₊
    let q : ℝ := C_1 / (d : ℝ)
    (6 ≤ D_J) ∧
    (1 ≤ 6 * C_P * T ^ 2) ∧
    (3 / D_J ≤ C_1 / (d : ℝ)) ∧
    (q ≤ 1 / 4) ∧
    (100 * q ≤ 1 / 48) ∧
    (1 ≤ r ∧ 2 * r ≤ u ∧ u < 2 * r + 2) ∧
    (4 * u ≤ ⌈(50000 : ℝ) * Real.log T⌉₊) ∧
    (12 * C_P * T ^ 2 * (T + 2) ≤ (τ : ℝ)) ∧
    (10 * T ≤ (τ : ℝ)) ∧
    (((2 * τ : ℕ) : ℝ) * 10 * (4 * (r : ℝ) + 1) * q ^ r ≤ 1 / 48) ∧
    (6 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24) ∧
    (3 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24) := by
  intro C_1 u r τ q
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hC1_pos : 0 < C_1 := by positivity
  set A_τ : ℝ := 24 * C_P + 11
  have hAτ_pos : 0 < A_τ := by positivity
  have hDJ_ge : 6 ≤ D_J := by
    have h1 : 15000 ≤ c_J * (d : ℝ) := by
      have := mul_le_mul_of_nonneg_left hd5000 (le_of_lt hcJ)
      have hrw : c_J * (5000 * (3 / c_J)) = 15000 := by field_simp [ne_of_gt hcJ]; ring
      linarith
    linarith
  have hgap_le : 1 ≤ 6 * C_P * T ^ 2 := by
    have h1 : 1 ≤ 6 * C_P * T := by
      have : 1 / (6 * C_P) ≤ T := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    nlinarith
  have hlogd_ge1 : 1 ≤ Real.log (d : ℝ) := by
    have h1 : Real.exp 1 ≤ (d : ℝ) :=
      le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 16)))
        (by exact_mod_cast hd16)
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T :=
      le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))) hT3
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hratio_ge1 : 1 ≤ Real.log T / Real.log (d : ℝ) := by
    rw [one_le_div (by linarith)]
    exact Real.log_le_log hd_pos hdT
  have hu_ge : 10000 ≤ u := by
    have h1 : (10000 : ℝ) ≤ 10000 * (Real.log T / Real.log (d : ℝ)) := by linarith
    have h2 : (10000 : ℝ) ≤ (u : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hu_le : (u : ℝ) ≤ 10001 * T := by
    have h1 : (u : ℝ) < 10000 * (Real.log T / Real.log (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log T / Real.log (d : ℝ) ≤ Real.log T :=
      div_le_self (by linarith) hlogd_ge1
    have h3 : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < T)]
    linarith
  have h4u_le : 4 * u ≤ ⌈(50000 : ℝ) * Real.log T⌉₊ := by
    have h1 : (u : ℝ) < 10000 * (Real.log T / Real.log (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log T / Real.log (d : ℝ) ≤ Real.log T :=
      div_le_self (by linarith) hlogd_ge1
    have h3 : (4 * u : ℝ) ≤ 50000 * Real.log T := by linarith
    have h4 : ((4 * u : ℕ) : ℝ) ≤ (⌈(50000 : ℝ) * Real.log T⌉₊ : ℝ) := by
      push_cast; exact le_trans h3 (Nat.le_ceil _)
    exact_mod_cast h4
  have h3D : 3 / D_J ≤ C_1 / (d : ℝ) := by
    have : 3 / D_J ≤ 3 / (c_J * (d : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hcJd
    have hrw : 3 / (c_J * (d : ℝ)) = C_1 / (d : ℝ) := by
      dsimp only [C_1]; field_simp [ne_of_gt hcJ, ne_of_gt hd_pos]
    linarith
  have hq_5000 : q ≤ 1 / 5000 := by
    dsimp only [q]; rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
  have hqr_bound : q ^ r ≤ (1 / T) ^ 8 := by
    have hq_exp : q ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (d : ℝ)) := by
      have hsq : q ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ) * Real.log (d : ℝ))) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have hrw : (2 : ℕ) * (-(1 / 2 : ℝ) * Real.log (d : ℝ)) = -Real.log (d : ℝ) := by
          push_cast; ring
        rw [hrw, Real.exp_neg, Real.exp_log hd_pos]
        dsimp only [q]
        rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hd_pos]
        nlinarith
      have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * Real.log (d : ℝ))]
    have hr_ge : 4000 * (Real.log T / Real.log (d : ℝ)) ≤ (r : ℝ) := by
      have h1 : (u : ℝ) - 1 ≤ 2 * (r : ℝ) := by
        have : u ≤ 2 * r + 1 := by omega
        have : (u : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast this
        linarith
      have h2 : 10000 * (Real.log T / Real.log (d : ℝ)) ≤ (u : ℝ) := Nat.le_ceil _
      linarith
    have hexp_r : Real.exp (-(r : ℝ) * ((1 / 2 : ℝ) * Real.log (d : ℝ))) ≤ (1 / T) ^ 8 := by
      have harg : -(r : ℝ) * ((1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ -8 * Real.log T := by
        have hmul := mul_le_mul_of_nonneg_right hr_ge (by linarith : 0 ≤ (1 / 2 : ℝ) * Real.log (d : ℝ))
        have hrw : 4000 * (Real.log T / Real.log (d : ℝ)) * ((1 / 2 : ℝ) * Real.log (d : ℝ)) =
            2000 * Real.log T := by field_simp [ne_of_gt (by linarith : 0 < Real.log (d : ℝ))]; ring
        linarith
      have h1 : Real.exp (-(r : ℝ) * ((1 / 2 : ℝ) * Real.log (d : ℝ))) ≤
          Real.exp (-8 * Real.log T) := Real.exp_le_exp.mpr harg
      have h2 : Real.exp (-8 * Real.log T) = (1 / T) ^ 8 := by
        have hrw : -8 * Real.log T = (8 : ℕ) * (-Real.log T) := by push_cast; ring
        rw [hrw, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by linarith), inv_eq_one_div]
      linarith
    calc
      q ^ r ≤ (Real.exp (-(1 / 2 : ℝ) * Real.log (d : ℝ))) ^ r :=
        pow_le_pow_left₀ (by dsimp only [q]; positivity) hq_exp r
      _ = Real.exp (-(r : ℝ) * ((1 / 2 : ℝ) * Real.log (d : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / T) ^ 8 := hexp_r
  have hT3_ge1 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
  have hT_le_T2 : T ≤ T ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hT_le_T3 : T ≤ T ^ 3 := by
    have : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
    calc
      T = T * 1 := (mul_one T).symm
      _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
      _ = T ^ 3 := by ring
  have hT_S' : 48 * 410000 * A_τ ≤ T := hT_S
  have hT_c' : 24 * 54 * A_τ ^ 2 ≤ T := hT_c
  have hτ_le : (τ : ℝ) ≤ A_τ * T ^ 3 := by
    have h1 : (⌈12 * C_P * T ^ 2 * (T + 2)⌉₊ : ℝ) ≤ A_τ * T ^ 3 := by
      have hlt : (⌈12 * C_P * T ^ 2 * (T + 2)⌉₊ : ℝ) < 12 * C_P * T ^ 2 * (T + 2) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul : 12 * C_P * T ^ 2 * (T + 2) ≤ 24 * C_P * T ^ 3 := by
        have hT2 : T + 2 ≤ 2 * T := by linarith
        have := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ 12 * C_P * T ^ 2)
        linarith
      have hA_exp : A_τ * T ^ 3 = 24 * C_P * T ^ 3 + 11 * T ^ 3 := by dsimp only [A_τ]; ring
      linarith
    have h2 : (⌈10 * T⌉₊ : ℝ) ≤ A_τ * T ^ 3 := by
      have hlt : (⌈10 * T⌉₊ : ℝ) < 10 * T + 1 := Nat.ceil_lt_add_one (by positivity)
      have hA_exp : A_τ * T ^ 3 = 24 * C_P * T ^ 3 + 11 * T ^ 3 := by dsimp only [A_τ]; ring
      have hpos : 0 ≤ 24 * C_P * T ^ 3 := by positivity
      linarith
    have hmax : (τ : ℝ) = max (⌈12 * C_P * T ^ 2 * (T + 2)⌉₊ : ℝ) (⌈10 * T⌉₊ : ℝ) := by
      dsimp only [τ]; exact Nat.cast_max _ _
    rw [hmax]; exact max_le h1 h2
  have hτ_mix : 12 * C_P * T ^ 2 * (T + 2) ≤ (τ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left _ _)
  have hτ_10T : 10 * T ≤ (τ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  have hAτT3_ge1 : 1 ≤ A_τ * T ^ 3 := by
    have hA1 : 1 ≤ A_τ := by dsimp only [A_τ]; linarith
    calc
      (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ A_τ * T ^ 3 := mul_le_mul hA1 hT3_ge1 (by norm_num) (by positivity)
  have htail_S : ((2 * τ : ℕ) : ℝ) * 10 * (4 * (r : ℝ) + 1) * q ^ r ≤ 1 / 48 := by
    have h4r : 4 * (r : ℝ) + 1 ≤ 20003 * T := by
      have h2r : 2 * (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ u)
      linarith
    have hT4 : T ^ 4 * (1 / T) ^ 8 = 1 / T ^ 4 := by
      field_simp [ne_of_gt (by linarith : 0 < T)]
    have hT_le_T4 : T ≤ T ^ 4 := by
      calc
        T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 3 := mul_le_mul_of_nonneg_left hT3_ge1 (by linarith)
        _ = T ^ 4 := by ring
    calc
      ((2 * τ : ℕ) : ℝ) * 10 * (4 * (r : ℝ) + 1) * q ^ r
          = 20 * (τ : ℝ) * (4 * (r : ℝ) + 1) * q ^ r := by push_cast; ring
      _ ≤ 20 * (A_τ * T ^ 3) * (20003 * T) * (1 / T) ^ 8 := by
            have h1 : 20 * (τ : ℝ) * (4 * (r : ℝ) + 1) ≤ 20 * (A_τ * T ^ 3) * (20003 * T) :=
              mul_le_mul (by linarith) h4r (by positivity) (by positivity)
            exact mul_le_mul h1 hqr_bound (by dsimp only [q]; positivity) (by positivity)
      _ = 400060 * A_τ * (T ^ 4 * (1 / T) ^ 8) := by ring
      _ = 400060 * A_τ / T ^ 4 := by rw [hT4]; ring
      _ ≤ 410000 * A_τ / T := by
            refine le_trans (div_le_div_of_nonneg_right
              (by linarith : 400060 * A_τ ≤ 410000 * A_τ) (by positivity)) ?_
            exact div_le_div_of_nonneg_left (by positivity) (by linarith) hT_le_T4
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have htail_c1 : 6 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24 := by
    have h2τ1 : ((2 * τ + 1 : ℕ) : ℝ) ≤ 3 * A_τ * T ^ 3 := by push_cast; linarith
    have hT6 : T ^ 6 * (1 / T) ^ 8 = 1 / T ^ 2 := by
      field_simp [ne_of_gt (by linarith : 0 < T)]
    calc
      6 * ((2 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r
          ≤ 6 * (3 * A_τ * T ^ 3) ^ 2 * (1 / T) ^ 8 := by
            have hsq : ((2 * τ + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * A_τ * T ^ 3) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2τ1 2
            exact mul_le_mul (by linarith) hqr_bound (by dsimp only [q]; positivity) (by positivity)
      _ = 54 * A_τ ^ 2 * (T ^ 6 * (1 / T) ^ 8) := by ring
      _ = 54 * A_τ ^ 2 / T ^ 2 := by rw [hT6]; ring
      _ ≤ 54 * A_τ ^ 2 / T := div_le_div_of_nonneg_left (by positivity) (by linarith) hT_le_T2
      _ ≤ 1 / 24 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have htail_c2 : 3 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r ≤ 1 / 24 := by
    have h3τ1 : ((3 * τ + 1 : ℕ) : ℝ) ≤ 4 * A_τ * T ^ 3 := by push_cast; linarith
    have hT6 : T ^ 6 * (1 / T) ^ 8 = 1 / T ^ 2 := by
      field_simp [ne_of_gt (by linarith : 0 < T)]
    have h48_le : 48 * A_τ ^ 2 ≤ 54 * A_τ ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg A_τ)
    calc
      3 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * q ^ r
          ≤ 3 * (4 * A_τ * T ^ 3) ^ 2 * (1 / T) ^ 8 := by
            have hsq : ((3 * τ + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * A_τ * T ^ 3) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h3τ1 2
            exact mul_le_mul (by linarith) hqr_bound (by dsimp only [q]; positivity) (by positivity)
      _ = 48 * A_τ ^ 2 * (T ^ 6 * (1 / T) ^ 8) := by ring
      _ = 48 * A_τ ^ 2 / T ^ 2 := by rw [hT6]; ring
      _ ≤ 54 * A_τ ^ 2 / T := by
            refine le_trans (div_le_div_of_nonneg_right h48_le (by positivity)) ?_
            exact div_le_div_of_nonneg_left (by positivity) (by linarith) hT_le_T2
      _ ≤ 1 / 24 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨hDJ_ge, hgap_le, h3D, by linarith, by linarith, ⟨by omega, by omega, by omega⟩,
    h4u_le, hτ_mix, hτ_10T, htail_S, htail_c1, htail_c2⟩

/-- Transfer the bijection-level conditional edge bound to the `SimpleGraph U` perfect-matching
probability measure `μ`. -/
lemma lemma61_transfer_to_pm
    {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj]
    {L R : Set U} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbipJ : BipartiteParts J L R)
    (p : U → U → ℝ) (F₀ : SimpleGraph U) [DecidableRel F₀.Adj]
    (C_val : ℝ)
    (Z_W : ℝ) (hZW_pos : 0 < Z_W)
    (hbij_bound :
      ∀ (x : {u : U // u ∈ L}) (y : {v : U // v ∈ R}), F₀.degree x.1 = 0 →
        let Ω_F0 := Finset.univ.filter (fun φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R} =>
          (∀ i, J.Adj i.1 (φ i).1) ∧ F₀ ≤ matchingOfBijection hbipJ.disjoint φ)
        ∑ φ ∈ Ω_F0.filter (fun φ => φ x = y), pmWeight p φ ≤
          C_val * ∑ φ ∈ Ω_F0, pmWeight p φ)
    (u0 v0 : U) (huv_adj : J.Adj u0 v0) (hu0 : F₀.degree u0 = 0) (hv0 : F₀.degree v0 = 0) :
    let PM := {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}
    let μ : PM → ℝ := fun F => pmWeight p (partnerOfMatching hbipJ F.1 F.2.1 F.2.2) / Z_W
    (∑ F : PM, if F₀ ≤ F.1 ∧ F.1.Adj u0 v0 then μ F else 0) ≤
      C_val * (∑ F : PM, if F₀ ≤ F.1 then μ F else 0) := by
  intro PM μ
  let pmToBij : PM → ({u : U // u ∈ L} ≃ {v : U // v ∈ R}) :=
    fun F => partnerOfMatching hbipJ F.1 F.2.1 F.2.2
  let Ω_F0 := Finset.univ.filter (fun φ : {u : U // u ∈ L} ≃ {v : U // v ∈ R} =>
    (∀ i, J.Adj i.1 (φ i).1) ∧ F₀ ≤ matchingOfBijection hbipJ.disjoint φ)
  have hsum_F0 :
      (∑ F : PM, if F₀ ≤ F.1 then pmWeight p (pmToBij F) else 0) =
      ∑ φ ∈ Ω_F0, pmWeight p φ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun F _ => pmToBij F) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro F hF
      have hle : F₀ ≤ F.1 := (Finset.mem_filter.mp hF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i => F.2.1 (partnerOfMatching_adj hbipJ F.1 F.2.1 F.2.2 i), ?_⟩
      rwa [matchingOfBijection_partnerOfMatching hbipJ F.1 F.2.1 F.2.2]
    · intro F₁ _ F₂ _ heq
      apply Subtype.ext
      rw [← matchingOfBijection_partnerOfMatching hbipJ F₁.1 F₁.2.1 F₁.2.2,
          ← matchingOfBijection_partnerOfMatching hbipJ F₂.1 F₂.2.1 F₂.2.2]
      exact congrArg (matchingOfBijection hbipJ.disjoint) heq
    · intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with ⟨hφJ, hF₀φ⟩
      let F : PM := ⟨matchingOfBijection hbipJ.disjoint φ,
        matchingOfBijection_le hbipJ φ hφJ,
        matchingOfBijection_isPerfectMatching hbipJ.disjoint hbipJ.cover φ⟩
      refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀φ⟩, ?_⟩
      exact partnerOfMatching_matchingOfBijection hbipJ φ hφJ
  have hsum_edge : ∀ (x : {u : U // u ∈ L}) (y : {v : U // v ∈ R}),
      (∑ F : PM, if F₀ ≤ F.1 ∧ F.1.Adj x.1 y.1 then pmWeight p (pmToBij F) else 0) =
      ∑ φ ∈ Ω_F0.filter (fun φ => φ x = y), pmWeight p φ := by
    intro x y
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun F _ => pmToBij F) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro F hF
      rcases (Finset.mem_filter.mp hF).2 with ⟨hle, hadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i => F.2.1 (partnerOfMatching_adj hbipJ F.1 F.2.1 F.2.2 i), ?_⟩,
        (partnerOfMatching_adj_iff hbipJ F.1 F.2.1 F.2.2 x y).mp hadj⟩
      rwa [matchingOfBijection_partnerOfMatching hbipJ F.1 F.2.1 F.2.2]
    · intro F₁ _ F₂ _ heq
      apply Subtype.ext
      rw [← matchingOfBijection_partnerOfMatching hbipJ F₁.1 F₁.2.1 F₁.2.2,
          ← matchingOfBijection_partnerOfMatching hbipJ F₂.1 F₂.2.1 F₂.2.2]
      exact congrArg (matchingOfBijection hbipJ.disjoint) heq
    · intro φ hφ
      rcases Finset.mem_filter.mp hφ with ⟨hφF0, hφxy⟩
      rcases (Finset.mem_filter.mp hφF0).2 with ⟨hφJ, hF₀φ⟩
      let F : PM := ⟨matchingOfBijection hbipJ.disjoint φ,
        matchingOfBijection_le hbipJ φ hφJ,
        matchingOfBijection_isPerfectMatching hbipJ.disjoint hbipJ.cover φ⟩
      refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀φ,
        (matchingOfBijection_adj_lr hbipJ.disjoint φ x y).mpr hφxy⟩, ?_⟩
      exact partnerOfMatching_matchingOfBijection hbipJ φ hφJ
  have hreduce : ∀ (x : {u : U // u ∈ L}) (y : {v : U // v ∈ R}),
      F₀.degree x.1 = 0 →
      (∑ F : PM, if F₀ ≤ F.1 ∧ F.1.Adj x.1 y.1 then μ F else 0) ≤
      C_val * (∑ F : PM, if F₀ ≤ F.1 then μ F else 0) := by
    intro x y hx0
    have h1 :
        (∑ F : PM, if F₀ ≤ F.1 ∧ F.1.Adj x.1 y.1 then μ F else 0) =
        (∑ F : PM, if F₀ ≤ F.1 ∧ F.1.Adj x.1 y.1 then pmWeight p (pmToBij F) else 0) / Z_W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun F _ => by split_ifs <;> simp [μ, pmToBij]
    have h2 :
        (∑ F : PM, if F₀ ≤ F.1 then μ F else 0) =
        (∑ F : PM, if F₀ ≤ F.1 then pmWeight p (pmToBij F) else 0) / Z_W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun F _ => by split_ifs <;> simp [μ, pmToBij]
    rw [h1, h2, hsum_edge x y, hsum_F0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hbij_bound x y hx0) (le_of_lt hZW_pos)
  rcases hbipJ.edges_between huv_adj with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
  · exact hreduce ⟨u0, huL⟩ ⟨v0, hvR⟩ hu0
  · have hsym_sum :
        (∑ F : PM, if F₀ ≤ F.1 ∧ F.1.Adj u0 v0 then μ F else 0) =
        (∑ F : PM, if F₀ ≤ F.1 ∧ F.1.Adj v0 u0 then μ F else 0) :=
      Finset.sum_congr rfl fun F _ => by
        by_cases h : F₀ ≤ F.1 ∧ F.1.Adj u0 v0
        · have h' : F₀ ≤ F.1 ∧ F.1.Adj v0 u0 := ⟨h.1, h.2.symm⟩
          simp only [h, h']
        · have h' : ¬ (F₀ ≤ F.1 ∧ F.1.Adj v0 u0) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
          simp only [h, h', ↓reduceIte]
    rw [hsym_sum]
    exact hreduce ⟨v0, hvL⟩ ⟨u0, huR⟩ hv0

/-- Unconditional proof of Section 6 Lemma 6.1 (`Prop_Lemma61`). -/
theorem lemma61_main : Prop_Lemma61 := by
  intro c_J C_J hcJ _hC_le
  let C_1 : ℝ := 3 / c_J
  have hC1_pos : 0 < C_1 := by positivity
  refine ⟨8 * (3 * C_1 + 1), by positivity, ?_⟩
  intro C_P hCP
  let d₀ : ℕ := max 16 (max ⌈5000 * C_1⌉₊ (⌈C_1 ^ 2⌉₊ + 1))
  refine ⟨d₀, le_max_left _ _, ?_⟩
  intro d hd
  have hd16 : 16 ≤ d := le_trans (le_max_left _ _) hd
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd5000 : 5000 * C_1 ≤ (d : ℝ) := by
    have h1 : ⌈5000 * C_1⌉₊ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hd_sq : C_1 ^ 2 ≤ (d : ℝ) := by
    have h1 : ⌈C_1 ^ 2⌉₊ ≤ d := le_trans (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hd
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  let M_g : ℝ := 50000
  let A_τ : ℝ := 24 * C_P + 11
  let T₀ : ℝ := max (max 3 (d : ℝ))
    (max (1 / (6 * C_P) + 1) (max (48 * 410000 * A_τ) (24 * 54 * A_τ ^ 2)))
  refine ⟨M_g, T₀, by norm_num, le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro T hT V _ _ _ H _ L R _ _ U J _ D_J hbipH hcardV hgirthH _hPH _hBH hUne hJU hcJd _hCJd hPJ hBJ
  have hT3 : 3 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hdT : (d : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT_gap : 1 / (6 * C_P) + 1 ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_S : 48 * 410000 * A_τ ≤ T :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT
  have hT_c : 24 * 54 * A_τ ^ 2 ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT
  obtain ⟨hDJ_ge, hgap_le, h3D, hq_le, h100q, ⟨hr1, h2ru, hu_lt⟩, h4u_le, hτ_mix, hτ_10T,
      htail_S, htail_c1, htail_c2⟩ :=
    lemma61_param_bounds c_J C_P T D_J d hcJ hCP hd16 hd5000 hd_sq hT3 hdT hT_gap hT_S hT_c hcJd
  have hDJ_pos : 0 < D_J := by linarith
  have hgirth_4u : Spec.girthGt H (4 * Spec.sec6_u d T) := fun v c hc =>
    lt_of_le_of_lt h4u_le (hgirthH v c hc)
  -- Induced bipartition on J
  let LU_set : Set U := Spec.induceLeft L U
  let RU_set : Set U := Spec.induceRight R U
  have hbipJ : BipartiteParts J LU_set RU_set :=
    { disjoint := by
        rw [Set.disjoint_left]
        intro u huL huR
        exact Set.disjoint_left.mp hbipH.disjoint huL huR
      cover := by
        ext u
        simp only [Set.mem_union, Set.mem_univ, iff_true, LU_set, RU_set,
          Spec.induceLeft, Spec.induceRight, Set.mem_preimage]
        have : u.1 ∈ L ∪ R := hbipH.cover.symm ▸ Set.mem_univ u.1
        exact this
      edges_between := fun u v huv => hbipH.edges_between (hJU huv) }
  -- Balanced weights and normalized probabilities p
  obtain ⟨w, hw_symm, hw_zero, hw_bnd, hw_deg⟩ :=
    balanced_weights_of_conditionB J LU_set RU_set hbipJ D_J (1 / 2) (by norm_num) hBJ
  have hdeg_bnds := degree_bounds_of_balanced_weights J LU_set RU_set hbipJ w D_J (1 / 2)
    hDJ_pos (by norm_num) (by norm_num) hw_symm hw_zero hw_bnd hw_deg
  have hdeg_lo : ∀ u : U, (2 / 3 : ℝ) * D_J ≤ (J.degree u : ℝ) := fun u => by
    have := (hdeg_bnds.1 u).1
    have hrw : D_J / (1 + (1 / 2 : ℝ)) = (2 / 3 : ℝ) * D_J := by ring
    linarith
  have hne_LU : Nonempty {u : U // u ∈ LU_set} := by
    obtain ⟨v0, hv0⟩ := hUne
    let u0 : U := ⟨v0, hv0⟩
    have hdeg_pos : 0 < J.degree u0 := by
      have : (2 / 3 : ℝ) * D_J ≤ (J.degree u0 : ℝ) := hdeg_lo u0
      have h0 : (0 : ℝ) < (J.degree u0 : ℝ) := by linarith
      exact_mod_cast h0
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
    obtain ⟨v1, hv1⟩ := hdeg_pos
    rcases hbipJ.edges_between ((J.mem_neighborFinset u0 v1).mp hv1) with ⟨hL, _⟩ | ⟨_, hL⟩
    · exact ⟨⟨u0, hL⟩⟩
    · exact ⟨⟨v1, hL⟩⟩
  have hcard_LU : (Fintype.card {u : U // u ∈ LU_set} : ℝ) ≤ Real.exp T := by
    have h1 : Fintype.card {u : U // u ∈ LU_set} ≤ Fintype.card U :=
      Fintype.card_subtype_le _
    have h2 : Fintype.card U ≤ Fintype.card V := by
      rw [Fintype.card_coe]; exact Finset.card_le_univ U
    exact le_trans (by exact_mod_cast le_trans h1 h2) hcardV
  let p : U → U → ℝ := fun u v => w u v / D_J
  have hp_symm : ∀ u v, p u v = p v u := fun u v => by simp [p, hw_symm u v]
  have hp_zero : ∀ u v, ¬ J.Adj u v → p u v = 0 := fun u v h => by simp [p, hw_zero u v h]
  have hp_bnd : ∀ u v, J.Adj u v → 1 / (2 * D_J) ≤ p u v ∧ p u v ≤ 3 / (2 * D_J) := fun u v h => by
    rcases hw_bnd u v h with ⟨hl, hu⟩
    constructor
    · calc
        1 / (2 * D_J) = (1 - 1 / 2) / D_J := by ring
        _ ≤ w u v / D_J := div_le_div_of_nonneg_right hl (le_of_lt hDJ_pos)
    · calc
        w u v / D_J ≤ (1 + 1 / 2) / D_J := div_le_div_of_nonneg_right hu (le_of_lt hDJ_pos)
        _ = 3 / (2 * D_J) := by ring
  have hp_deg : ∀ u, ∑ v, p u v = 1 := fun u => by
    simp only [p, ← Finset.sum_div, hw_deg u, div_self (ne_of_gt hDJ_pos)]
  -- Perfect matching existence & equivalence PM ≃ Ω_bij
  obtain ⟨φ₀, hφ₀⟩ := exists_perfectMatching_bijection_of_balanced_weights J LU_set RU_set hbipJ
    w D_J (1 / 2) hDJ_pos (by norm_num) (by norm_num) hw_symm hw_zero hw_bnd hw_deg
  let PM := {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}
  have hPM_ne : Nonempty PM :=
    ⟨⟨matchingOfBijection hbipJ.disjoint φ₀,
      matchingOfBijection_le hbipJ φ₀ hφ₀,
      matchingOfBijection_isPerfectMatching hbipJ.disjoint hbipJ.cover φ₀⟩⟩
  let pmToBij : PM → ({u : U // u ∈ LU_set} ≃ {v : U // v ∈ RU_set}) :=
    fun F => partnerOfMatching hbipJ F.1 F.2.1 F.2.2
  have hpm_pos : ∀ F : PM, 0 < pmWeight p (pmToBij F) := fun F => by
    unfold pmWeight
    refine Finset.prod_pos fun i _ => ?_
    have hadj : J.Adj i.1 (pmToBij F i).1 := F.2.1 (partnerOfMatching_adj hbipJ F.1 F.2.1 F.2.2 i)
    have hb := hp_bnd i.1 (pmToBij F i).1 hadj
    have hle : 3 / (2 * D_J) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact mul_pos (lt_of_lt_of_le (by positivity) hb.1) (by linarith)
  set Z_W : ℝ := ∑ F : PM, pmWeight p (pmToBij F)
  have hZW_pos : 0 < Z_W := Finset.sum_pos (fun F _ => hpm_pos F) Finset.univ_nonempty
  let μ : PM → ℝ := fun F => pmWeight p (pmToBij F) / Z_W
  -- Package μ and prove the conditional edge bound for every F₀ and edge (u, v)
  refine ⟨hPM_ne, μ, fun F => div_nonneg (le_of_lt (hpm_pos F)) (le_of_lt hZW_pos), ?_, ?_⟩
  · change (∑ F : PM, pmWeight p (pmToBij F) / Z_W) = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZW_pos)
  · intro F₀ _ hF₀J hF₀deg _hF₀ext hS_ball u0 v0 huv_adj hu0 hv0
    exact lemma61_transfer_to_pm U J hbipJ p F₀ ((8 * (3 * C_1 + 1)) / (d : ℝ)) Z_W hZW_pos
      (fun x y hx0 =>
        bijection_conditional_edge_bound H U J hJU hbipJ p D_J C_P T hDJ_ge hCP hT3 hgap_le
          hp_symm hp_zero hp_bnd hp_deg hdeg_lo hPJ hcard_LU hne_LU hC1_pos hd_pos hdT h3D rfl
          hq_le h100q hr1 h2ru hu_lt hgirth_4u hτ_mix hτ_10T
          htail_S htail_c1 htail_c2 F₀ hF₀J hF₀deg hS_ball x y hx0)
      u0 v0 huv_adj hu0 hv0

/-- Convenience corollary with `(c_J, C_J, C_P)` bound together up front. -/
theorem lemma61_for_triple
    (c_J C_J C_P : ℝ) (hcJ : 0 < c_J) (hC_le : c_J ≤ C_J) (hCP : 0 < C_P) :
    ∃ C_part : ℝ, 0 < C_part ∧
      ∃ d₀ : ℕ, 16 ≤ d₀ ∧
        ∀ (d : ℕ), d₀ ≤ d →
          ∃ M_g T₀ : ℝ, 0 < M_g ∧ 2 ≤ T₀ ∧
            ∀ (T : ℝ), T₀ ≤ T →
              ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
                (H : SimpleGraph V) [DecidableRel H.Adj]
                (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
                (U : Finset V) (J : SimpleGraph U) [DecidableRel J.Adj] (D_J : ℝ),
                BipartiteParts H L R →
                (Fintype.card V : ℝ) ≤ Real.exp T →
                Spec.girthGt H ⌈M_g * Real.log T⌉₊ →
                ConditionP H C_P T →
                ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ))) →
                U.Nonempty →
                J ≤ Spec.induceFinset H U →
                c_J * (d : ℝ) ≤ D_J →
                D_J ≤ C_J * (d : ℝ) →
                ConditionP J C_P T →
                ConditionB J (Spec.induceLeft L U) (Spec.induceRight R U) D_J (1 / 2) →
                Nonempty {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} ∧
                ∃ μ : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} → ℝ,
                  (∀ F, 0 ≤ μ F) ∧
                  (∑ F, μ F = 1) ∧
                  ∀ (F₀ : SimpleGraph U) [DecidableRel F₀.Adj],
                    F₀ ≤ J →
                    (∀ u : U, F₀.degree u ≤ 1) →
                    (∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}, F₀ ≤ F.1) →
                    (let S : Finset V :=
                      (Finset.univ.filter (fun u : U => F₀.degree u = 1)).map
                        ⟨Subtype.val, Subtype.val_injective⟩
                     ∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ Spec.sec6_u d T →
                       (S ∩ Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1)) →
                    ∀ (u v : U), J.Adj u v → F₀.degree u = 0 → F₀.degree v = 0 →
                      (∑ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F},
                        if F₀ ≤ F.1 ∧ F.1.Adj u v then μ F else 0) ≤
                      (C_part / (d : ℝ)) *
                      (∑ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F},
                        if F₀ ≤ F.1 then μ F else 0) := by
  obtain ⟨C_part, hCpart, hrest⟩ := lemma61_main c_J C_J hcJ hC_le
  exact ⟨C_part, hCpart, hrest C_P hCP⟩

end MainLemma61

end Conjectures.Erdos.P585
