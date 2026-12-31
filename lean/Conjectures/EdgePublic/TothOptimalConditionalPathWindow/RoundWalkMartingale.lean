import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RoundWalkKernel

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 4: Single-Round Drift, MGF Bounds (Cases 1–3) & Global Martingale `L^P` Bound -/

/-- Nearby blocked-site predicate for round `r` around `z`. -/
def nearBlocked {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (z : Tor d L) : Prop :=
  ∃ (j : Fin (2 * d)) (w : Tor d L),
    rhoT w z ≤ 2 * (d : ℝ) + 1 ∧ w ∈ blockedAtLayer hL hd hN P (lay (2 * d * r + j.val)) ω

/-- Nearby forced-jump predicate for round `r` around `z`. -/
def nearForced {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (z : Tor d L) : Prop :=
  ∃ (j : Fin (2 * d)) (w : Tor d L),
    rhoT w z ≤ 2 * (d : ℝ) + 1 ∧
    ω (Sum.inl (edgeSwOf hL hd (lay (2 * d * r + j.val)) w)) = true ∧
    (w ∈ blockedAtLayer hL hd hN P (lay (2 * d * r + j.val)) ω ∨
     mate (layerM hd (lay (2 * d * r + j.val))) w ∈ blockedAtLayer hL hd hN P (lay (2 * d * r + j.val)) ω)

/-- Single-round coordinate-`i` lifted displacement. -/
def roundDisp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (z : Tor d L) (b : BitRound d) (i : Fin d) : ℝ :=
  (liftT x₀ (stepRound hL hd hN P ω x₀ A lay r b z) i : ℝ) - (liftT x₀ z i : ℝ)

/-- Single-round conditional mean of `roundDisp`. -/
def roundMean {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (z : Tor d L) (i : Fin d) : ℝ :=
  ∑ b : BitRound d, wRound (pEdge β N) b * roundDisp hL hd hN P ω x₀ A lay r z b i

/-- Scalar forced/adjacent-blocked drift weight `aRound ∈ [0, 1]` for `TothForcedTransportMoments`. -/
def aRound {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (z : Tor d L) : ℝ :=
  if z ∉ boxT x₀ A then 0
  else if nearForced hL hd hN P ω lay r z then 1
  else if nearBlocked hL hd hN P ω lay r z then 4 * pEdge β N
  else 0

lemma aRound_bounds {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (z : Tor d L) :
    0 ≤ aRound hL hd hN β P ω x₀ A lay r z ∧ aRound hL hd hN β P ω x₀ A lay r z ≤ 1 := by
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp4 : 4 * pEdge β N ≤ 1 := by
    have h1 : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
    have h2 : β / (N : ℝ) ≤ 1 / (8 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by positivity)]
      linarith
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h3 : 4 * (1 / (8 * (d : ℝ))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  unfold aRound
  split_ifs <;> constructor <;> linarith

/-- Every single round moves coordinate `i` by at most `2` (since only 2 layers have `mdir = i`)! -/
lemma abs_roundDisp_le_two {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) {A : ℝ}
    (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (r : ℕ) (z : Tor d L) (b : BitRound d) (i : Fin d) :
    |roundDisp hL hd hN P ω x₀ A (layDir dir s_start) r z b i| ≤ 2 := by
  set lay := layDir dir s_start
  unfold roundDisp stepRound
  by_cases hz : z ∈ boxT x₀ A
  · rw [if_pos hz]
    have hzA : rhoT z (redT x₀) ≤ A := (Finset.mem_filter.mp hz).2
    let eM := roundMatchEquivDir hd hN dir s_start r
    have htel : ∀ (m : ℕ) (hm : m ≤ 2 * d),
        |((liftT x₀ (stepRoundLayers hL hd hN P ω lay r b z m hm) i : ℝ) - (liftT x₀ z i : ℝ))| ≤
          (((Finset.univ.filter (fun j : Fin (2 * d) => j.val < m ∧ mdir (eM j) = i)).card : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => intro _; simp [stepRoundLayers]
      | succ m ih =>
        intro hm
        set zm := stepRoundLayers hL hd hN P ω lay r b z m (by omega)
        set zm1 := stepOneLayer hL hd hN P ω (lay (2 * d * r + m)) (b ⟨m, hm⟩) zm
        have hzm_rad : rhoT zm (redT x₀) + 2 < (L : ℝ) / 2 := by
          have h1 := rhoT_tri zm z (redT x₀)
          have h2 := rhoT_stepRoundLayers_le hL hd hN P ω lay r b z m (by omega)
          have hmR : (m : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show m ≤ 2 * d by omega)
          linarith
        have hstep_diff : |((liftT x₀ zm1 i : ℝ) - (liftT x₀ zm i : ℝ))| ≤
            if mdir (eM ⟨m, hm⟩) = i then 1 else 0 := by
          have hzm1_or : zm1 = zm ∨ zm1 = mate (layerM hd (lay (2 * d * r + m))) zm := by
            dsimp only [zm1, stepOneLayer]
            split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
            · rw [layerPerm_apply_eq]; split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
          rcases hzm1_or with heq | heq
          · rw [heq, sub_self, abs_zero]; split_ifs <;> norm_num
          · rw [heq]
            have hsub := liftT_mate_sub (layerM hd (lay (2 * d * r + m))) hzm_rad i
            have hcast : ((liftT x₀ (mate (layerM hd (lay (2 * d * r + m))) zm) i : ℝ) - (liftT x₀ zm i : ℝ)) =
                ((liftT x₀ (mate (layerM hd (lay (2 * d * r + m))) zm) i - liftT x₀ zm i : ℤ) : ℝ) := by
              push_cast; ring
            rw [hcast, hsub]
            have hmeq : mdir (layerM hd (lay (2 * d * r + m))) = mdir (eM ⟨m, hm⟩) := by cases dir <;> rfl
            by_cases hdir : mdir (eM ⟨m, hm⟩) = i
            · rw [if_pos hdir, if_pos (hmeq.trans hdir).symm]
              split_ifs <;> norm_num
            · rw [if_neg hdir, if_neg (fun h => hdir (hmeq.symm.trans h.symm))]
              norm_num
        have hfilt_card : (Finset.univ.filter (fun j : Fin (2 * d) => j.val < m + 1 ∧ mdir (eM j) = i)).card =
            (Finset.univ.filter (fun j : Fin (2 * d) => j.val < m ∧ mdir (eM j) = i)).card +
              (if mdir (eM ⟨m, hm⟩) = i then 1 else 0) := by
          by_cases hdir : mdir (eM ⟨m, hm⟩) = i
          · rw [if_pos hdir]
            have heq : Finset.univ.filter (fun j : Fin (2 * d) => j.val < m + 1 ∧ mdir (eM j) = i) =
                insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin (2 * d) => j.val < m ∧ mdir (eM j) = i)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨h1, h2⟩; by_cases he : j.val = m
                · exact Or.inl (Fin.ext he)
                · exact Or.inr ⟨by omega, h2⟩
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨by dsimp only; omega, hdir⟩
                · exact ⟨by omega, h2⟩
            rw [heq, Finset.card_insert_of_notMem (by simp)]
          · rw [if_neg hdir, add_zero]
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
              by_contra hge
              have hje : j = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
              rw [hje] at h2; exact hdir h2
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        have htri : |((liftT x₀ zm1 i : ℝ) - (liftT x₀ z i : ℝ))| ≤
            |((liftT x₀ zm1 i : ℝ) - (liftT x₀ zm i : ℝ))| + |((liftT x₀ zm i : ℝ) - (liftT x₀ z i : ℝ))| := by
          have := abs_add_le ((liftT x₀ zm1 i : ℝ) - (liftT x₀ zm i : ℝ)) ((liftT x₀ zm i : ℝ) - (liftT x₀ z i : ℝ))
          simpa using this
        have hih := ih (by omega)
        change |((liftT x₀ zm1 i : ℝ) - (liftT x₀ z i : ℝ))| ≤ _
        rw [hfilt_card]; push_cast
        by_cases hdir : mdir (eM ⟨m, hm⟩) = i
        · simp only [hdir, ↓reduceIte, Nat.cast_one] at hstep_diff ⊢; linarith
        · simp only [hdir, ↓reduceIte, Nat.cast_zero] at hstep_diff ⊢; linarith
    refine (htel (2 * d) le_rfl).trans ?_
    have hcard_le2 : (Finset.univ.filter (fun j : Fin (2 * d) => j.val < 2 * d ∧ mdir (eM j) = i)).card ≤ 2 := by
      have hsub : Finset.univ.filter (fun j : Fin (2 * d) => j.val < 2 * d ∧ mdir (eM j) = i) ⊆
          {eM.symm ⟨2 * i.val, by omega⟩, eM.symm ⟨2 * i.val + 1, by omega⟩} := by
        intro j hj
        have hdir : mdir (eM j) = i := (Finset.mem_filter.mp hj).2.2
        have hdiv : (eM j).val / 2 = i.val := congrArg Fin.val hdir
        have hor : (eM j).val = 2 * i.val ∨ (eM j).val = 2 * i.val + 1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hor with h1 | h1
        · left; exact (eM.apply_eq_iff_eq_symm_apply.mp (Fin.ext h1))
        · right; exact (eM.apply_eq_iff_eq_symm_apply.mp (Fin.ext h1))
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    exact_mod_cast hcard_le2
  · rw [if_neg hz, sub_self, abs_zero]; norm_num

/-- Case 1 (Clean round): conditional mean displacement is `≤ 8 * d^2 * p^2`! -/
lemma roundDisp_clean_mean_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ} (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (r : ℕ) {z : Tor d L}
    (hz : z ∈ boxT x₀ A) (hclean : ¬ nearBlocked hL hd hN P ω (layDir dir s_start) r z) (i : Fin d) :
    |roundMean hL hd hN β P ω x₀ A (layDir dir s_start) r z i| ≤ 8 * (d : ℝ) ^ 2 * (pEdge β N) ^ 2 := by
  set lay := layDir dir s_start
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  have hzA : rhoT z (redT x₀) ≤ A := (Finset.mem_filter.mp hz).2
  -- Along ANY bitstring `b`, every step in round `r` is on an open pair (no blocked site within `2d + 1`)!
  have hopen_step : ∀ (b : BitRound d) (k : ℕ) (hk : k < 2 * d),
      let zk := stepRoundLayers hL hd hN P ω lay r b z k (by omega)
      zk ∉ blockedAtLayer hL hd hN P (lay (2 * d * r + k)) ω ∧
      mate (layerM hd (lay (2 * d * r + k))) zk ∉ blockedAtLayer hL hd hN P (lay (2 * d * r + k)) ω := by
    intro b k hk zk
    have hrz : rhoT zk z ≤ (k : ℝ) := rhoT_stepRoundLayers_le hL hd hN P ω lay r b z k (by omega)
    have hkR : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk.le
    constructor
    · intro hmem
      exact hclean ⟨⟨k, hk⟩, zk, by linarith, hmem⟩
    · intro hmem
      have htri := rhoT_tri (mate (layerM hd (lay (2 * d * r + k))) zk) zk z
      have hm1 := rhoT_mate_le_one (layerM hd (lay (2 * d * r + k))) zk
      exact hclean ⟨⟨k, hk⟩, mate (layerM hd (lay (2 * d * r + k))) zk, by linarith, hmem⟩
  -- For any `b` with `b = fun _ => false`: `roundDisp = 0`!
  have hzero_disp : roundDisp hL hd hN P ω x₀ A lay r z (fun _ => false) i = 0 := by
    have hstay : ∀ (k : ℕ) (hk : k ≤ 2 * d), stepRoundLayers hL hd hN P ω lay r (fun _ => false) z k hk = z := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; dsimp only [stepRoundLayers, stepOneLayer]
        rw [if_pos (hopen_step (fun _ => false) k hk), if_neg Bool.false_ne_true]
        exact ih (by omega)
    unfold roundDisp stepRound; rw [if_pos hz, hstay (2 * d) le_rfl, sub_self]
  -- For any single-bit `b = Function.update (fun _ => false) j₀ true`: exact `mate` step!
  have hone_disp : ∀ j₀ : Fin (2 * d),
      roundDisp hL hd hN P ω x₀ A lay r z (Function.update (fun _ => false) j₀ true) i =
        if i = mdir (layerM hd (lay (2 * d * r + j₀.val))) then
          (if isAnchor (layerM hd (lay (2 * d * r + j₀.val))) z then 1 else -1)
        else 0 := by
    intro j₀
    set b1 : BitRound d := Function.update (fun _ => false) j₀ true
    have hpos : ∀ (k : ℕ) (hk : k ≤ 2 * d),
        stepRoundLayers hL hd hN P ω lay r b1 z k hk =
          if k ≤ j₀.val then z else mate (layerM hd (lay (2 * d * r + j₀.val))) z := by
      intro k; induction k with
      | zero => intro _; simp [stepRoundLayers]
      | succ k ih =>
        intro hk
        dsimp only [stepRoundLayers, stepOneLayer]
        rw [if_pos (hopen_step b1 k hk), ih (by omega)]
        by_cases hkj : k = j₀.val
        · have heq : (⟨k, hk⟩ : Fin (2 * d)) = j₀ := Fin.ext hkj
          rw [show b1 ⟨k, hk⟩ = true by simp [b1, heq]]
          simp [hkj]
        · have hne : (⟨k, hk⟩ : Fin (2 * d)) ≠ j₀ := fun h => hkj (congrArg Fin.val h)
          rw [show b1 ⟨k, hk⟩ = false by simp [b1, hne]]
          have hj0 := j₀.isLt
          by_cases hle : k ≤ j₀.val
          · have hle1 : k + 1 ≤ j₀.val := by omega
            simp [hle, hle1]
          · have hle1 : ¬ (k + 1 ≤ j₀.val) := by omega
            simp [hle, hle1]
    unfold roundDisp stepRound
    rw [if_pos hz, hpos (2 * d) le_rfl, if_neg (by have := j₀.isLt; omega)]
    have hsub := liftT_mate_sub (layerM hd (lay (2 * d * r + j₀.val))) (by linarith : rhoT z (redT x₀) + 2 < (L : ℝ) / 2) i
    have hcast : ((liftT x₀ (mate (layerM hd (lay (2 * d * r + j₀.val))) z) i : ℝ) - (liftT x₀ z i : ℝ)) =
        ((liftT x₀ (mate (layerM hd (lay (2 * d * r + j₀.val))) z) i - liftT x₀ z i : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast, hsub]; split_ifs <;> norm_num
  -- Partition `BitRound d` by `cnt b = #(univ.filter (fun j => b j = true))` (`= 0`, `= 1`, `≥ 2`):
  let cnt : BitRound d → ℕ := fun b => (Finset.univ.filter (fun j : Fin (2 * d) => b j = true)).card
  let S0 := (Finset.univ : Finset (BitRound d)).filter (fun b => cnt b = 0)
  let S1 := (Finset.univ : Finset (BitRound d)).filter (fun b => cnt b = 1)
  let S2 := (Finset.univ : Finset (BitRound d)).filter (fun b => 2 ≤ cnt b)
  have hpart : ∀ f : BitRound d → ℝ,
      ∑ b : BitRound d, f b = (∑ b ∈ S0, f b) + (∑ b ∈ S1, f b) + (∑ b ∈ S2, f b) := by
    intro f
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitRound d)) (fun b => cnt b = 0) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun b => ¬ cnt b = 0)) (fun b => cnt b = 1) f).symm
    have hS1 : (Finset.univ.filter (fun b => ¬ cnt b = 0)).filter (fun b => cnt b = 1) = S1 := by
      ext b; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hS2 : (Finset.univ.filter (fun b => ¬ cnt b = 0)).filter (fun b => ¬ cnt b = 1) = S2 := by
      ext b; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hS1, hS2] at h2
    linarith [h1, h2]
  have hsum0 : ∑ b ∈ S0, wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i = 0 := by
    apply Finset.sum_eq_zero; intro b hb
    have hcnt0 : cnt b = 0 := (Finset.mem_filter.mp hb).2
    have hbf : b = fun _ => false := by
      funext j
      by_contra hne
      have ht : b j = true := Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < cnt b := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩⟩
      omega
    rw [hbf, hzero_disp, mul_zero]
  have hsum1 : ∑ b ∈ S1, wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i = 0 := by
    -- Bijection `j₀ : Fin (2 * d) ↦ Function.update (fun _ => false) j₀ true` onto `S1`:
    have hbij : ∑ b ∈ S1, wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i =
        ∑ j₀ : Fin (2 * d), (p * (1 - p) ^ (2 * d - 1)) *
          roundDisp hL hd hN P ω x₀ A lay r z (Function.update (fun _ => false) j₀ true) i := by
      symm
      refine Finset.sum_bij (fun j₀ _ => Function.update (fun _ => false) j₀ true) ?_ ?_ ?_ ?_
      · intro j₀ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hfilt : Finset.univ.filter (fun j : Fin (2 * d) => Function.update (fun _ => false) j₀ true j = true) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hj : j = j₀ <;> simp [hj]
        simp [cnt, hfilt]
      · intro j₁ _ j₂ _ heq
        have hv := congrFun heq j₁; simp only [Function.update_self] at hv
        by_contra hne; simp [hne] at hv
      · intro b hb
        have hcnt1 : cnt b = 1 := (Finset.mem_filter.mp hb).2
        obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcnt1
        refine ⟨j₀, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = j₀
        · subst hj; simp only [Function.update_self]
          have hm : j ∈ Finset.univ.filter (fun k : Fin (2 * d) => b k = true) := by rw [hj₀]; simp
          exact (Finset.mem_filter.mp hm).2.symm
        · simp only [Function.update_of_ne hj]
          by_contra hne
          have ht : b j = true := Bool.eq_true_of_not_eq_false (Ne.symm hne)
          have hm : j ∈ ({j₀} : Finset (Fin (2 * d))) := by rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
          exact hj (Finset.mem_singleton.mp hm)
      · intro j₀ _
        congr 1; unfold wRound
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [Function.update_self, ↓reduceIte]
        congr 1
        have hrest : ∀ j ∈ Finset.univ.erase j₀,
            (if Function.update (fun _ => false) j₀ true j = true then p else 1 - p) = 1 - p := by
          intro j hj; simp [(Finset.mem_erase.mp hj).1]
        rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
    rw [hbij, ← Finset.mul_sum]
    suffices h0 : ∑ j₀ : Fin (2 * d),
        roundDisp hL hd hN P ω x₀ A lay r z (Function.update (fun _ => false) j₀ true) i = 0 by
      rw [h0, mul_zero]
    simp_rw [hone_disp]
    let eM := roundMatchEquivDir hd hN dir s_start r
    have hrew_m := Fintype.sum_equiv eM
      (fun j₀ : Fin (2 * d) => if i = mdir (eM j₀) then (if isAnchor (eM j₀) z then (1 : ℝ) else -1) else 0)
      (fun m : Fin (2 * d) => if i = mdir m then (if isAnchor m z then (1 : ℝ) else -1) else 0)
      (fun _ => rfl)
    have hmeq : ∀ j₀ : Fin (2 * d), layerM hd (lay (2 * d * r + j₀.val)) = eM j₀ := fun j₀ => by cases dir <;> rfl
    simp_rw [hmeq]
    rw [hrew_m]
    let m0 : Fin (2 * d) := ⟨2 * i.val, by omega⟩
    let m1 : Fin (2 * d) := ⟨2 * i.val + 1, by omega⟩
    have hm01 : m0 ≠ m1 := fun h => by have := congrArg Fin.val h; dsimp [m0, m1] at this; omega
    have hsupp : ∑ m : Fin (2 * d), (if i = mdir m then (if isAnchor m z then (1 : ℝ) else -1) else 0) =
        ∑ m ∈ ({m0, m1} : Finset (Fin (2 * d))), (if i = mdir m then (if isAnchor m z then (1 : ℝ) else -1) else 0) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hne : i ≠ mdir m := by
        intro heq
        have hdiv : i.val = m.val / 2 := congrArg Fin.val heq
        have hor : m.val = 2 * i.val ∨ m.val = 2 * i.val + 1 := by omega
        rcases hor with h1 | h1
        · exact hm.1 (Fin.ext h1)
        · exact hm.2 (Fin.ext h1)
      simp [hne]
    rw [hsupp, Finset.sum_pair hm01]
    have hdir0 : i = mdir m0 := Fin.ext (by dsimp [mdir, m0]; omega)
    have hdir1 : i = mdir m1 := Fin.ext (by dsimp [mdir, m1]; omega)
    rw [if_pos hdir0, if_pos hdir1]
    have hpar0 : mpar m0 = 0 := by dsimp [mpar, m0]; omega
    have hpar1 : mpar m1 = 1 := by dsimp [mpar, m1]; omega
    have ha0 : isAnchor m0 z = decide ((z i).val % 2 = 0) := by unfold isAnchor; rw [← hdir0, hpar0]
    have ha1 : isAnchor m1 z = decide ((z i).val % 2 = 1) := by unfold isAnchor; rw [← hdir1, hpar1]
    rw [ha0, ha1]
    rcases Nat.mod_two_eq_zero_or_one (z i).val with h | h <;> simp [h]
  -- Bound the `S2` (≥ 2 jumps) contribution by `2 * (2d)^2 * p^2 = 8 d^2 p^2`:
  have hS2_wt : ∑ b ∈ S2, wRound p b ≤ (2 * (d : ℝ)) ^ 2 * p ^ 2 := by
    have hpt : ∀ b ∈ S2, wRound p b ≤
        ∑ j₁ : Fin (2 * d), ∑ j₂ : Fin (2 * d),
          if j₁ ≠ j₂ ∧ b j₁ = true ∧ b j₂ = true then wRound p b else 0 := by
      intro b hb
      have hcnt2 : 2 ≤ cnt b := (Finset.mem_filter.mp hb).2
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < cnt b)
      have hb1 : b j₁ = true := (Finset.mem_filter.mp hj₁).2
      have hb2 : b j₂ = true := (Finset.mem_filter.mp hj₂).2
      have hterm_le : wRound p b ≤ ∑ j₂' : Fin (2 * d),
          if j₁ ≠ j₂' ∧ b j₁ = true ∧ b j₂' = true then wRound p b else 0 := by
        have h1 := Finset.single_le_sum
          (f := fun j₂' : Fin (2 * d) => if j₁ ≠ j₂' ∧ b j₁ = true ∧ b j₂' = true then wRound p b else 0)
          (fun _ _ => by split_ifs; exact wRound_nonneg hp0 hp1 b; exact le_rfl) (Finset.mem_univ j₂)
        simpa [hne, hb1, hb2] using h1
      exact hterm_le.trans (Finset.single_le_sum
        (f := fun j₁' : Fin (2 * d) => ∑ j₂' : Fin (2 * d),
          if j₁' ≠ j₂' ∧ b j₁' = true ∧ b j₂' = true then wRound p b else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact wRound_nonneg hp0 hp1 b; exact le_rfl)
        (Finset.mem_univ j₁))
    calc ∑ b ∈ S2, wRound p b
        ≤ ∑ b ∈ S2, ∑ j₁ : Fin (2 * d), ∑ j₂ : Fin (2 * d),
            if j₁ ≠ j₂ ∧ b j₁ = true ∧ b j₂ = true then wRound p b else 0 := Finset.sum_le_sum hpt
      _ ≤ ∑ b : BitRound d, ∑ j₁ : Fin (2 * d), ∑ j₂ : Fin (2 * d),
            if j₁ ≠ j₂ ∧ b j₁ = true ∧ b j₂ = true then wRound p b else 0 :=
          Finset.sum_le_univ_sum_of_nonneg (fun b => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs; exact wRound_nonneg hp0 hp1 b; exact le_rfl)
      _ = ∑ j₁ : Fin (2 * d), ∑ j₂ : Fin (2 * d), ∑ b : BitRound d,
            if j₁ ≠ j₂ ∧ b j₁ = true ∧ b j₂ = true then wRound p b else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j₁ _; rw [Finset.sum_comm]
      _ ≤ ∑ _j₁ : Fin (2 * d), ∑ _j₂ : Fin (2 * d), p ^ 2 := by
          apply Finset.sum_le_sum; intro j₁ _
          apply Finset.sum_le_sum; intro j₂ _
          by_cases hne : j₁ = j₂
          · subst hne; simp; positivity
          · have hpair : (∑ b : BitRound d, if j₁ ≠ j₂ ∧ b j₁ = true ∧ b j₂ = true then wRound p b else 0) = p ^ 2 := by
              have hrew : ∀ b : BitRound d,
                  (if j₁ ≠ j₂ ∧ b j₁ = true ∧ b j₂ = true then wRound p b else 0) =
                  ∏ j : Fin (2 * d),
                    if j = j₁ ∨ j = j₂ then (if b j = true then p else 0)
                    else (if b j = true then p else 1 - p) := by
                intro b
                by_cases h12 : b j₁ = true ∧ b j₂ = true
                · rw [if_pos ⟨hne, h12⟩]; unfold wRound
                  apply Finset.prod_congr rfl; intro j _
                  by_cases hj : j = j₁ ∨ j = j₂
                  · rcases hj with rfl | rfl <;> simp [h12.1, h12.2]
                  · simp [hj]
                · rw [if_neg (by tauto)]; symm
                  by_cases hb1 : b j₁ = true
                  · have hb2 : b j₂ ≠ true := fun h => h12 ⟨hb1, h⟩
                    apply Finset.prod_eq_zero (Finset.mem_univ j₂); simp [hb2]
                  · apply Finset.prod_eq_zero (Finset.mem_univ j₁); simp [hb1]
              simp_rw [hrew]
              change (∑ b : Fin (2 * d) → Bool, ∏ j : Fin (2 * d),
                if j = j₁ ∨ j = j₂ then (if b j = true then p else 0) else (if b j = true then p else 1 - p)) = p ^ 2
              rw [← Fintype.prod_sum (fun (j : Fin (2 * d)) (x : Bool) =>
                if j = j₁ ∨ j = j₂ then (if x = true then p else 0) else (if x = true then p else 1 - p))]
              have hfac : ∀ j : Fin (2 * d),
                  (∑ x : Bool, if j = j₁ ∨ j = j₂ then (if x = true then p else 0) else (if x = true then p else 1 - p)) =
                  if j = j₁ ∨ j = j₂ then p else 1 := fun j => by
                by_cases hj : j = j₁ ∨ j = j₂ <;> simp [hj]
              simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
              have hpair_set : (Finset.univ.filter (fun j : Fin (2 * d) => j = j₁ ∨ j = j₂)) = {j₁, j₂} := by
                ext j; simp
              rw [hpair_set, Finset.card_pair hne]
            rw [hpair]
      _ = (2 * (d : ℝ)) ^ 2 * p ^ 2 := by simp [sq]; ring
  unfold roundMean
  rw [hpart, hsum0, hsum1, zero_add, zero_add]
  calc |∑ b ∈ S2, wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i|
      ≤ ∑ b ∈ S2, |wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ S2, wRound p b * 2 := by
        apply Finset.sum_le_sum; intro b _
        rw [abs_mul, abs_of_nonneg (wRound_nonneg hp0 hp1 b)]
        exact mul_le_mul_of_nonneg_left (abs_roundDisp_le_two hL hd hN P ω x₀ hLA dir s_start r z b i)
          (wRound_nonneg hp0 hp1 b)
    _ = (∑ b ∈ S2, wRound p b) * 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ ((2 * (d : ℝ)) ^ 2 * p ^ 2) * 2 := mul_le_mul_of_nonneg_right hS2_wt (by norm_num)
    _ = 8 * (d : ℝ) ^ 2 * p ^ 2 := by ring

/-- Case 1 & 2 (no forced jump within `2d + 1`): probability that coordinate `i` changes is `≤ 2 * p`! -/
lemma roundDisp_notForced_prob_ne_zero_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ} (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (r : ℕ) {z : Tor d L}
    (hz : z ∈ boxT x₀ A) (hnf : ¬ nearForced hL hd hN P ω (layDir dir s_start) r z) (i : Fin d) :
    (∑ b : BitRound d, if roundDisp hL hd hN P ω x₀ A (layDir dir s_start) r z b i ≠ 0 then wRound (pEdge β N) b else 0) ≤
      2 * pEdge β N := by
  set lay := layDir dir s_start
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  have hzA : rhoT z (redT x₀) ≤ A := (Finset.mem_filter.mp hz).2
  let eM := roundMatchEquivDir hd hN dir s_start r
  let j0 : Fin (2 * d) := eM.symm ⟨2 * i.val, by omega⟩
  let j1 : Fin (2 * d) := eM.symm ⟨2 * i.val + 1, by omega⟩
  -- If `b j0 = false` AND `b j1 = false`, then coordinate `i` NEVER changes!
  have hstay_i : ∀ b : BitRound d, b j0 = false → b j1 = false →
      roundDisp hL hd hN P ω x₀ A lay r z b i = 0 := by
    intro b hb0 hb1
    have hconst : ∀ (m : ℕ) (hm : m ≤ 2 * d),
        liftT x₀ (stepRoundLayers hL hd hN P ω lay r b z m hm) i = liftT x₀ z i := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        set zm := stepRoundLayers hL hd hN P ω lay r b z m (by omega)
        set zm1 := stepOneLayer hL hd hN P ω (lay (2 * d * r + m)) (b ⟨m, hm⟩) zm
        have hzm_rad : rhoT zm (redT x₀) + 2 < (L : ℝ) / 2 := by
          have h1 := rhoT_tri zm z (redT x₀)
          have h2 := rhoT_stepRoundLayers_le hL hd hN P ω lay r b z m (by omega)
          have hmR : (m : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show m ≤ 2 * d by omega)
          linarith
        have hstep_eq : liftT x₀ zm1 i = liftT x₀ zm i := by
          by_cases hdir : mdir (layerM hd (lay (2 * d * r + m))) = i
          · -- Must be `⟨m, hm⟩ = j0 ∨ ⟨m, hm⟩ = j1`, so `b ⟨m, hm⟩ = false`!
            have hmeq : layerM hd (lay (2 * d * r + m)) = eM ⟨m, hm⟩ := by cases dir <;> rfl
            rw [hmeq] at hdir
            have hdiv : (eM ⟨m, hm⟩).val / 2 = i.val := congrArg Fin.val hdir
            have hbf : b ⟨m, hm⟩ = false := by
              have hor : (eM ⟨m, hm⟩).val = 2 * i.val ∨ (eM ⟨m, hm⟩).val = 2 * i.val + 1 := by omega
              rcases hor with h1 | h1
              · have heq : (⟨m, hm⟩ : Fin (2 * d)) = j0 := eM.apply_eq_iff_eq_symm_apply.mp (Fin.ext h1)
                rw [heq]; exact hb0
              · have heq : (⟨m, hm⟩ : Fin (2 * d)) = j1 := eM.apply_eq_iff_eq_symm_apply.mp (Fin.ext h1)
                rw [heq]; exact hb1
            -- Also by `¬ nearForced`, if the pair touches a blocked site then `ω(edge) = false`!
            have hzm1_eq : zm1 = zm := by
              dsimp only [zm1, stepOneLayer]
              by_cases hopen : zm ∉ blockedAtLayer hL hd hN P (lay (2 * d * r + m)) ω ∧
                  mate (layerM hd (lay (2 * d * r + m))) zm ∉ blockedAtLayer hL hd hN P (lay (2 * d * r + m)) ω
              · simp [hopen, hbf]
              · rw [if_neg hopen, layerPerm_apply_eq]
                have hsw_f : ω (Sum.inl (edgeSwOf hL hd (lay (2 * d * r + m)) zm)) ≠ true := by
                  intro hsw
                  have hor : zm ∈ blockedAtLayer hL hd hN P (lay (2 * d * r + m)) ω ∨
                      mate (layerM hd (lay (2 * d * r + m))) zm ∈ blockedAtLayer hL hd hN P (lay (2 * d * r + m)) ω := by
                    by_contra hc; push Not at hc; exact hopen hc
                  have hrz := rhoT_stepRoundLayers_le hL hd hN P ω lay r b z m (by omega)
                  have hmR : (m : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show m ≤ 2 * d by omega)
                  exact hnf ⟨⟨m, hm⟩, zm, by linarith, hsw, hor⟩
                rw [if_neg hsw_f]
            rw [hzm1_eq]
          · -- Different coordinate `mdir ≠ i`, so `liftT x₀ zm1 i = liftT x₀ zm i`!
            have hzm1_or : zm1 = zm ∨ zm1 = mate (layerM hd (lay (2 * d * r + m))) zm := by
              dsimp only [zm1, stepOneLayer]; split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
              · rw [layerPerm_apply_eq]; split_ifs
                · exact Or.inr rfl
                · exact Or.inl rfl
            rcases hzm1_or with heq | heq
            · rw [heq]
            · rw [heq]
              have hsub := liftT_mate_sub (layerM hd (lay (2 * d * r + m))) hzm_rad i
              rw [if_neg (Ne.symm hdir)] at hsub; omega
        exact hstep_eq.trans (ih (by omega))
    unfold roundDisp stepRound; rw [if_pos hz, hconst (2 * d) le_rfl, sub_self]
  have hsingle : ∀ j₀ : Fin (2 * d),
      (∑ b : BitRound d, if b j₀ = true then wRound p b else 0) = p := by
    intro j₀
    have hrew : ∀ b : BitRound d,
        (if b j₀ = true then wRound p b else 0) =
        ∏ j : Fin (2 * d), if j = j₀ then (if b j = true then p else 0) else (if b j = true then p else 1 - p) := by
      intro b; by_cases h : b j₀ = true
      · rw [if_pos h]; unfold wRound; apply Finset.prod_congr rfl; intro j _
        by_cases hj : j = j₀
        · subst hj; simp [h]
        · simp [hj]
      · rw [if_neg h]; symm; apply Finset.prod_eq_zero (Finset.mem_univ j₀); simp [h]
    simp_rw [hrew]
    change (∑ b : Fin (2 * d) → Bool, ∏ j : Fin (2 * d),
      if j = j₀ then (if b j = true then p else 0) else (if b j = true then p else 1 - p)) = p
    rw [← Fintype.prod_sum (fun (j : Fin (2 * d)) (x : Bool) =>
      if j = j₀ then (if x = true then p else 0) else (if x = true then p else 1 - p))]
    have hfac : ∀ j : Fin (2 * d),
        (∑ x : Bool, if j = j₀ then (if x = true then p else 0) else (if x = true then p else 1 - p)) =
        if j = j₀ then p else 1 := fun j => by by_cases hj : j = j₀ <;> simp [hj]
    simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hs : (Finset.univ.filter (fun j : Fin (2 * d) => j = j₀)) = {j₀} := by ext j; simp
    rw [hs, Finset.card_singleton, pow_one]
  calc ∑ b : BitRound d, (if roundDisp hL hd hN P ω x₀ A lay r z b i ≠ 0 then wRound p b else 0)
      ≤ ∑ b : BitRound d, ((if b j0 = true then wRound p b else 0) + (if b j1 = true then wRound p b else 0)) := by
        apply Finset.sum_le_sum; intro b _
        have hwn := wRound_nonneg hp0 hp1 b
        by_cases hne : roundDisp hL hd hN P ω x₀ A lay r z b i ≠ 0
        · rw [if_pos hne]
          have hor : b j0 = true ∨ b j1 = true := by
            by_contra hc; push Not at hc
            exact hne (hstay_i b (Bool.eq_false_iff.mpr hc.1) (Bool.eq_false_iff.mpr hc.2))
          rcases hor with h0 | h1
          · rw [if_pos h0]; split_ifs <;> linarith
          · rw [if_pos h1]; split_ifs <;> linarith
        · rw [if_neg hne]; split_ifs <;> linarith
    _ = (∑ b : BitRound d, if b j0 = true then wRound p b else 0) +
        (∑ b : BitRound d, if b j1 = true then wRound p b else 0) := Finset.sum_add_distrib
    _ = p + p := by rw [hsingle j0, hsingle j1]
    _ = 2 * p := by ring

/-- Case 2 (no forced jump nearby): conditional mean displacement is `≤ 4 * p`! -/
lemma roundDisp_notForced_mean_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ} (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (r : ℕ) {z : Tor d L}
    (hz : z ∈ boxT x₀ A) (hnf : ¬ nearForced hL hd hN P ω (layDir dir s_start) r z) (i : Fin d) :
    |roundMean hL hd hN β P ω x₀ A (layDir dir s_start) r z i| ≤ 4 * pEdge β N := by
  set lay := layDir dir s_start
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  unfold roundMean
  calc |∑ b : BitRound d, wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i|
      ≤ ∑ b : BitRound d, |wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : BitRound d, (if roundDisp hL hd hN P ω x₀ A lay r z b i ≠ 0 then wRound p b else 0) * 2 := by
        apply Finset.sum_le_sum; intro b _
        by_cases h0 : roundDisp hL hd hN P ω x₀ A lay r z b i = 0
        · simp [h0]
        · rw [if_pos h0, abs_mul, abs_of_nonneg (wRound_nonneg hp0 hp1 b)]
          exact mul_le_mul_of_nonneg_left (abs_roundDisp_le_two hL hd hN P ω x₀ hLA dir s_start r z b i)
            (wRound_nonneg hp0 hp1 b)
    _ = (∑ b : BitRound d, if roundDisp hL hd hN P ω x₀ A lay r z b i ≠ 0 then wRound p b else 0) * 2 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * p) * 2 :=
        mul_le_mul_of_nonneg_right (roundDisp_notForced_prob_ne_zero_le hL hd hN hβ P ω x₀ hLA dir s_start r hz hnf i) (by norm_num)
    _ = 4 * p := by ring

/-- Single-round conditional MGF bound for `|θ| ≤ 1` when `¬ nearForced`:
`E[exp(θ (Δ - μ))] ≤ exp(4 e^4 θ^2 p)`. -/
lemma roundDisp_notForced_mgf_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ} (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (r : ℕ) {z : Tor d L}
    (hz : z ∈ boxT x₀ A) (hnf : ¬ nearForced hL hd hN P ω (layDir dir s_start) r z) (i : Fin d)
    {θ : ℝ} (hθ : |θ| ≤ 1) :
    let lay := layDir dir s_start
    let μ := roundMean hL hd hN β P ω x₀ A lay r z i
    ∑ b : BitRound d, wRound (pEdge β N) b *
      Real.exp (θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)) ≤
      Real.exp (4 * Real.exp 4 * θ ^ 2 * pEdge β N) := by
  intro lay μ
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  have hμ_le : |μ| ≤ 2 := by
    dsimp only [μ, roundMean]
    calc |∑ b : BitRound d, wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i|
        ≤ ∑ b : BitRound d, |wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : BitRound d, wRound p b * 2 := by
          apply Finset.sum_le_sum; intro b _
          rw [abs_mul, abs_of_nonneg (wRound_nonneg hp0 hp1 b)]
          exact mul_le_mul_of_nonneg_left (abs_roundDisp_le_two hL hd hN P ω x₀ hLA dir s_start r z b i)
            (wRound_nonneg hp0 hp1 b)
      _ = 2 := by rw [← Finset.sum_mul, wRound_sum_eq_one, one_mul]
  have hquad : ∀ b : BitRound d,
      Real.exp (θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)) ≤
        1 + θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) +
          (Real.exp 4 / 2) * (θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)) ^ 2 := by
    intro b
    apply exp_sub_one_sub_le
    have hd2 := abs_roundDisp_le_two hL hd hN P ω x₀ hLA dir s_start r z b i
    have habs : |θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)| ≤ 4 := by
      rw [abs_mul]
      have hdiff : |roundDisp hL hd hN P ω x₀ A lay r z b i - μ| ≤ 4 := by
        calc |roundDisp hL hd hN P ω x₀ A lay r z b i - μ|
            ≤ |roundDisp hL hd hN P ω x₀ A lay r z b i| + |μ| := abs_sub _ _
          _ ≤ 2 + 2 := sum_mono_pair hd2 hμ_le
          _ = 4 := by norm_num
      calc |θ| * |roundDisp hL hd hN P ω x₀ A lay r z b i - μ|
          ≤ 1 * 4 := mul_le_mul hθ hdiff (abs_nonneg _) zero_le_one
        _ = 4 := one_mul 4
    exact (le_abs_self _).trans habs
  have hmean0 : ∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, wRound_sum_eq_one, one_mul]
    exact sub_self μ
  have hvar : ∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) ^ 2 ≤ 8 * p := by
    have hvar_eq : ∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) ^ 2 =
        (∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i) ^ 2) - μ ^ 2 := by
      have hexp : ∀ b : BitRound d,
          wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) ^ 2 =
          wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i) ^ 2 -
          2 * μ * (wRound p b * roundDisp hL hd hN P ω x₀ A lay r z b i) +
          wRound p b * μ ^ 2 := fun b => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        wRound_sum_eq_one, one_mul]
      change _ - 2 * μ * μ + μ ^ 2 = _; ring
    rw [hvar_eq]
    have hsq_le : ∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i) ^ 2 ≤ 8 * p := by
      calc ∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i) ^ 2
          ≤ ∑ b : BitRound d, (if roundDisp hL hd hN P ω x₀ A lay r z b i ≠ 0 then wRound p b else 0) * 4 := by
            apply Finset.sum_le_sum; intro b _
            by_cases h0 : roundDisp hL hd hN P ω x₀ A lay r z b i = 0
            · simp [h0]
            · rw [if_pos h0]
              have hd2 := abs_roundDisp_le_two hL hd hN P ω x₀ hLA dir s_start r z b i
              have hsq4 : (roundDisp hL hd hN P ω x₀ A lay r z b i) ^ 2 ≤ 4 := by
                have := pow_le_pow_left₀ (abs_nonneg _) hd2 2
                rw [sq_abs] at this; linarith
              exact mul_le_mul_of_nonneg_left hsq4 (wRound_nonneg hp0 hp1 b)
        _ = (∑ b : BitRound d, if roundDisp hL hd hN P ω x₀ A lay r z b i ≠ 0 then wRound p b else 0) * 4 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * p) * 4 :=
            mul_le_mul_of_nonneg_right (roundDisp_notForced_prob_ne_zero_le hL hd hN hβ P ω x₀ hLA dir s_start r hz hnf i) (by norm_num)
        _ = 8 * p := by ring
    linarith [sq_nonneg μ]
  calc ∑ b : BitRound d, wRound p b * Real.exp (θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ))
      ≤ ∑ b : BitRound d, wRound p b *
          (1 + θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) +
            (Real.exp 4 / 2) * (θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)) ^ 2) :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hquad b) (wRound_nonneg hp0 hp1 b))
    _ = 1 + θ * (∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)) +
        (Real.exp 4 / 2) * θ ^ 2 *
          (∑ b : BitRound d, wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) ^ 2) := by
        have hrew : ∀ b : BitRound d,
            wRound p b * (1 + θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) +
              (Real.exp 4 / 2) * (θ * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)) ^ 2) =
            wRound p b + θ * (wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ)) +
            (Real.exp 4 / 2) * θ ^ 2 * (wRound p b * (roundDisp hL hd hN P ω x₀ A lay r z b i - μ) ^ 2) :=
          fun b => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, wRound_sum_eq_one]
    _ ≤ 1 + 0 + (Real.exp 4 / 2) * θ ^ 2 * (8 * p) := by
        rw [hmean0, mul_zero]
        exact sum_mono_pair le_rfl (mul_le_mul_of_nonneg_left hvar (by positivity))
    _ = 1 + 4 * Real.exp 4 * θ ^ 2 * p := by ring
    _ ≤ Real.exp (4 * Real.exp 4 * θ ^ 2 * p) := by linarith [Real.add_one_le_exp (4 * Real.exp 4 * θ ^ 2 * p)]

/-- Martingale increment in round `r` for coordinate `i`: active on `z ∈ boxT x₀ A ∧ ¬ nearForced`. -/
def martStep {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (z : Tor d L) (b : BitRound d) (i : Fin d) : ℝ :=
  if z ∈ boxT x₀ A ∧ ¬ nearForced hL hd hN P ω lay r z then
    roundDisp hL hd hN P ω x₀ A lay r z b i - roundMean hL hd hN β P ω x₀ A lay r z i
  else 0

/-- Accumulated martingale sum `M_R(ξ)` over `R` rounds for coordinate `i`. -/
def martSum {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (R : ℕ) (ξ : BitWalk d R) (u : Tor d L) (i : Fin d) : ℝ :=
  ∑ r : Fin R, martStep hL hd hN β P ω x₀ A lay r.val
    (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i

/-- Global exponential martingale bound `E[exp(θ M_R)] ≤ exp(4 e^4 θ^2 R p)` for `|θ| ≤ 1`. -/
lemma martSum_mgf_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ} (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (R : ℕ) (u : Tor d L) (i : Fin d)
    {θ : ℝ} (hθ : |θ| ≤ 1) :
    ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
      Real.exp (θ * martSum hL hd hN β P ω x₀ A (layDir dir s_start) R ξ u i) ≤
      Real.exp (4 * Real.exp 4 * θ ^ 2 * (R : ℝ) * pEdge β N) := by
  set lay := layDir dir s_start
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  induction R with
  | zero =>
    simp [martSum, wWalk]
  | succ R ih =>
    rw [sum_wWalk_succ_last]
    have hsnoc_mart : ∀ (ξ' : BitWalk d R) (b : BitRound d),
        martSum hL hd hN β P ω x₀ A lay (R + 1) (Fin.snoc ξ' b) u i =
          martSum hL hd hN β P ω x₀ A lay R ξ' u i +
          martStep hL hd hN β P ω x₀ A lay R (roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl) b i := by
      intro ξ' b; unfold martSum
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl; intro r _
        rw [Fin.snoc_castSucc]; congr 1
        exact roundWalkPos_snoc_cast hL hd hN P ω x₀ A lay ξ' b u r.val r.isLt.le
      · rw [Fin.snoc_last]; congr 1
        exact roundWalkPos_snoc_cast hL hd hN P ω x₀ A lay ξ' b u R le_rfl
    have hstep_mgf : ∀ z : Tor d L,
        ∑ b : BitRound d, wRound p b * Real.exp (θ * martStep hL hd hN β P ω x₀ A lay R z b i) ≤
          Real.exp (4 * Real.exp 4 * θ ^ 2 * p) := by
      intro z; unfold martStep
      by_cases hcond : z ∈ boxT x₀ A ∧ ¬ nearForced hL hd hN P ω lay R z
      · simp only [hcond, and_self, ↓reduceIte]
        exact roundDisp_notForced_mgf_le hL hd hN hβ P ω x₀ hLA dir s_start R hcond.1 hcond.2 i hθ
      · simp only [hcond, ↓reduceIte, mul_zero, Real.exp_zero, mul_one, wRound_sum_eq_one]
        exact Real.one_le_exp (by positivity)
    calc ∑ ξ' : BitWalk d R, wWalk p R ξ' *
            ∑ b : BitRound d, wRound p b *
              Real.exp (θ * martSum hL hd hN β P ω x₀ A lay (R + 1) (Fin.snoc ξ' b) u i)
        = ∑ ξ' : BitWalk d R, wWalk p R ξ' *
            (Real.exp (θ * martSum hL hd hN β P ω x₀ A lay R ξ' u i) *
              ∑ b : BitRound d, wRound p b *
                Real.exp (θ * martStep hL hd hN β P ω x₀ A lay R
                  (roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl) b i)) := by
          apply Finset.sum_congr rfl; intro ξ' _; congr 1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          rw [hsnoc_mart, mul_add, Real.exp_add]; ring
      _ ≤ ∑ ξ' : BitWalk d R, wWalk p R ξ' *
            (Real.exp (θ * martSum hL hd hN β P ω x₀ A lay R ξ' u i) *
              Real.exp (4 * Real.exp 4 * θ ^ 2 * p)) := by
          apply Finset.sum_le_sum; intro ξ' _
          apply mul_le_mul_of_nonneg_left _ (wWalk_nonneg hp0 hp1 R ξ')
          exact mul_le_mul_of_nonneg_left (hstep_mgf _) (Real.exp_pos _).le
      _ = (∑ ξ' : BitWalk d R, wWalk p R ξ' *
            Real.exp (θ * martSum hL hd hN β P ω x₀ A lay R ξ' u i)) *
            Real.exp (4 * Real.exp 4 * θ ^ 2 * p) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ξ' _; ring
      _ ≤ Real.exp (4 * Real.exp 4 * θ ^ 2 * (R : ℝ) * p) * Real.exp (4 * Real.exp 4 * θ ^ 2 * p) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (4 * Real.exp 4 * θ ^ 2 * ((R + 1 : ℕ) : ℝ) * p) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Global martingale `L^P` bound: `‖M_R‖_{L^P} ≤ (2 P! exp(4 e^4))^(1/P) * (1 + √(R β / N))`. -/
theorem martingale_Lp_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ} (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (R : ℕ) (u : Tor d L) (i : Fin d)
    {pMom : ℕ} (hpMom : 1 ≤ pMom) :
    (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
      |martSum hL hd hN β P ω x₀ A (layDir dir s_start) R ξ u i| ^ pMom) ^ (1 / (pMom : ℝ)) ≤
      ((2 * (pMom.factorial : ℝ) * Real.exp (4 * Real.exp 4)) ^ (1 / (pMom : ℝ))) *
        (1 + Real.sqrt ((R : ℝ) * β / (N : ℝ))) := by
  set lay := layDir dir s_start
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  set S : ℝ := 1 + Real.sqrt ((R : ℝ) * β / (N : ℝ))
  have hS1 : 1 ≤ S := by dsimp only [S]; linarith [Real.sqrt_nonneg ((R : ℝ) * β / (N : ℝ))]
  have hS0 : 0 < S := by linarith
  set θ : ℝ := 1 / S
  have hθ0 : 0 < θ := one_div_pos.mpr hS0
  have hθ1 : |θ| ≤ 1 := by rw [abs_of_pos hθ0]; exact div_le_one_of_le₀ hS1 hS0.le
  have hnegθ1 : |-θ| ≤ 1 := by rwa [abs_neg]
  have hθ2Rp : θ ^ 2 * (R : ℝ) * p ≤ 1 := by
    have hp_div : p ≤ β / (N : ℝ) := pEdge_le_div
    have hRp : (R : ℝ) * p ≤ (R : ℝ) * β / (N : ℝ) := by
      calc (R : ℝ) * p ≤ (R : ℝ) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_left hp_div (Nat.cast_nonneg R)
        _ = (R : ℝ) * β / (N : ℝ) := by ring
    have hsq : (R : ℝ) * β / (N : ℝ) ≤ S ^ 2 := by
      have h1 : Real.sqrt ((R : ℝ) * β / (N : ℝ)) ≤ S := by dsimp only [S]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    calc θ ^ 2 * (R : ℝ) * p = θ ^ 2 * ((R : ℝ) * p) := by ring
      _ ≤ θ ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left (hRp.trans hsq) (sq_nonneg θ)
      _ = 1 := by dsimp only [θ]; field_simp
  have hmgf_pos := martSum_mgf_le hL hd hN hβ P ω x₀ hLA dir s_start R u i hθ1
  have hmgf_neg := martSum_mgf_le hL hd hN hβ P ω x₀ hLA dir s_start R u i hnegθ1
  have hexp_le : Real.exp (4 * Real.exp 4 * θ ^ 2 * (R : ℝ) * p) ≤ Real.exp (4 * Real.exp 4) := by
    apply Real.exp_le_exp.mpr
    calc 4 * Real.exp 4 * θ ^ 2 * (R : ℝ) * p = (4 * Real.exp 4) * (θ ^ 2 * (R : ℝ) * p) := by ring
      _ ≤ (4 * Real.exp 4) * 1 := mul_le_mul_of_nonneg_left hθ2Rp (by positivity)
      _ = 4 * Real.exp 4 := mul_one _
  have hmom : θ ^ pMom * ∑ ξ : BitWalk d R, wWalk p R ξ *
        |martSum hL hd hN β P ω x₀ A lay R ξ u i| ^ pMom ≤
      2 * (pMom.factorial : ℝ) * Real.exp (4 * Real.exp 4) := by
    calc θ ^ pMom * ∑ ξ : BitWalk d R, wWalk p R ξ * |martSum hL hd hN β P ω x₀ A lay R ξ u i| ^ pMom
        = ∑ ξ : BitWalk d R, wWalk p R ξ * (θ * |martSum hL hd hN β P ω x₀ A lay R ξ u i|) ^ pMom := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ξ _; rw [mul_pow]; ring
      _ ≤ ∑ ξ : BitWalk d R, wWalk p R ξ * ((pMom.factorial : ℝ) *
            (Real.exp (θ * martSum hL hd hN β P ω x₀ A lay R ξ u i) +
             Real.exp (-(θ * martSum hL hd hN β P ω x₀ A lay R ξ u i)))) :=
          Finset.sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_left
            (pow_le_factorial_mul_exp_symm pMom hθ0) (wWalk_nonneg hp0 hp1 R ξ))
      _ = (pMom.factorial : ℝ) *
            ((∑ ξ : BitWalk d R, wWalk p R ξ * Real.exp (θ * martSum hL hd hN β P ω x₀ A lay R ξ u i)) +
             (∑ ξ : BitWalk d R, wWalk p R ξ * Real.exp ((-θ) * martSum hL hd hN β P ω x₀ A lay R ξ u i))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ξ _; rw [neg_mul]; ring
      _ ≤ (pMom.factorial : ℝ) * (Real.exp (4 * Real.exp 4) + Real.exp (4 * Real.exp 4)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hneg' : ∑ ξ : BitWalk d R, wWalk p R ξ * Real.exp ((-θ) * martSum hL hd hN β P ω x₀ A lay R ξ u i) ≤
              Real.exp (4 * Real.exp 4) := by
            refine hmgf_neg.trans ?_; rw [neg_sq]; exact hexp_le
          exact sum_mono_pair (hmgf_pos.trans hexp_le) hneg'
      _ = 2 * (pMom.factorial : ℝ) * Real.exp (4 * Real.exp 4) := by ring
  have hmom2 : ∑ ξ : BitWalk d R, wWalk p R ξ * |martSum hL hd hN β P ω x₀ A lay R ξ u i| ^ pMom ≤
      (2 * (pMom.factorial : ℝ) * Real.exp (4 * Real.exp 4)) * S ^ pMom := by
    have hθinv : (θ ^ pMom)⁻¹ = S ^ pMom := by dsimp only [θ]; rw [one_div, inv_pow, inv_inv]
    have hpos : 0 < θ ^ pMom := pow_pos hθ0 pMom
    have hmul := mul_le_mul_of_nonneg_left hmom (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hθinv, mul_comm (S ^ pMom)] at hmul
    exact hmul
  have hp0R : (0 : ℝ) < (pMom : ℝ) := by exact_mod_cast (show 0 < pMom by omega)
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ) (pow_nonneg (abs_nonneg _) _))
    hmom2 (by positivity : (0 : ℝ) ≤ 1 / (pMom : ℝ))
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (pow_nonneg hS0.le _), ← Real.rpow_natCast S pMom,
    ← Real.rpow_mul hS0.le, mul_one_div_cancel hp0R.ne', Real.rpow_one]

/-- Pathwise decomposition of coordinate-`i` displacement into martingale + clean bias + `2 * ∑ aRound`! -/
lemma abs_walk_disp_le_mart_add_drift {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ} (hLA : A + 2 * (d : ℝ) + 2 < (L : ℝ) / 2)
    (dir : Bool) (s_start : Fin (numLayers d N)) (R : ℕ) (ξ : BitWalk d R) (u : Tor d L) (i : Fin d) :
    |(liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir s_start) ξ u R le_rfl) i : ℝ) -
        (liftT x₀ u i : ℝ)| ≤
      |martSum hL hd hN β P ω x₀ A (layDir dir s_start) R ξ u i| +
      8 * (d : ℝ) ^ 2 * (R : ℝ) * (pEdge β N) ^ 2 +
      2 * ∑ r : Fin R, aRound hL hd hN β P ω x₀ A (layDir dir s_start) r.val
        (roundWalkPos hL hd hN P ω x₀ A (layDir dir s_start) ξ u r.val r.isLt.le) := by
  set lay := layDir dir s_start
  set p := pEdge β N
  have hp0 : 0 ≤ p := (pEdge_pos hβ hN).le
  -- Telescope total displacement as sum of `roundDisp`:
  have htel : ((liftT x₀ (roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl) i : ℝ) - (liftT x₀ u i : ℝ)) =
      ∑ r : Fin R, roundDisp hL hd hN P ω x₀ A lay r.val
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i := by
    have hgen : ∀ (m : ℕ) (hm : m ≤ R),
        ((liftT x₀ (roundWalkPos hL hd hN P ω x₀ A lay ξ u m hm) i : ℝ) - (liftT x₀ u i : ℝ)) =
        ∑ r : Fin m, roundDisp hL hd hN P ω x₀ A lay r.val
          (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val (by omega)) (ξ ⟨r.val, by omega⟩) i := by
      intro m; induction m with
      | zero => intro _; simp [roundWalkPos]
      | succ m ih =>
        intro hm; rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih (by omega)]
        unfold roundDisp
        rw [show roundWalkPos hL hd hN P ω x₀ A lay ξ u (m + 1) hm =
              stepRound hL hd hN P ω x₀ A lay m (ξ ⟨m, hm⟩)
                (roundWalkPos hL hd hN P ω x₀ A lay ξ u m (by omega)) from rfl]
        ring
    exact hgen R le_rfl
  rw [htel]
  have hdiff_split : ∑ r : Fin R, roundDisp hL hd hN P ω x₀ A lay r.val
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i =
      martSum hL hd hN β P ω x₀ A lay R ξ u i +
      ∑ r : Fin R, (roundDisp hL hd hN P ω x₀ A lay r.val
          (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i -
        martStep hL hd hN β P ω x₀ A lay r.val
          (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i) := by
    unfold martSum; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hdiff_split]
  have hstep_rem : ∀ r : Fin R,
      let zr := roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le
      |roundDisp hL hd hN P ω x₀ A lay r.val zr (ξ r) i -
        martStep hL hd hN β P ω x₀ A lay r.val zr (ξ r) i| ≤
        8 * (d : ℝ) ^ 2 * p ^ 2 + 2 * aRound hL hd hN β P ω x₀ A lay r.val zr := by
    intro r zr
    unfold martStep aRound
    by_cases hz : zr ∈ boxT x₀ A
    · rw [if_neg (not_not.mpr hz)]
      by_cases hnf : nearForced hL hd hN P ω lay r.val zr
      · rw [if_neg (by tauto), if_pos hnf, sub_zero, mul_one]
        have h1 := abs_roundDisp_le_two hL hd hN P ω x₀ hLA dir s_start r.val zr (ξ r) i
        linarith [show 0 ≤ 8 * (d : ℝ) ^ 2 * p ^ 2 by positivity]
      · rw [if_pos ⟨hz, hnf⟩, if_neg hnf, sub_sub_cancel]
        by_cases hnb : nearBlocked hL hd hN P ω lay r.val zr
        · rw [if_pos hnb]
          have h1 := roundDisp_notForced_mean_le hL hd hN hβ P ω x₀ hLA dir s_start r.val hz hnf i
          linarith [show 0 ≤ 8 * (d : ℝ) ^ 2 * p ^ 2 by positivity]
        · rw [if_neg hnb, mul_zero, add_zero]
          exact roundDisp_clean_mean_le hL hd hN hβ P ω x₀ hLA dir s_start r.val hz hnb i
    · rw [if_neg (by tauto), if_pos hz, sub_zero, mul_zero, add_zero]
      unfold roundDisp stepRound; rw [if_neg hz, sub_self, abs_zero]; positivity
  have hrem_sum : |∑ r : Fin R, (roundDisp hL hd hN P ω x₀ A lay r.val
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i -
      martStep hL hd hN β P ω x₀ A lay r.val
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i)| ≤
      8 * (d : ℝ) ^ 2 * (R : ℝ) * p ^ 2 +
      2 * ∑ r : Fin R, aRound hL hd hN β P ω x₀ A lay r.val
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) := by
    calc |∑ r : Fin R, _|
        ≤ ∑ r : Fin R, |roundDisp hL hd hN P ω x₀ A lay r.val
            (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i -
          martStep hL hd hN β P ω x₀ A lay r.val
            (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) (ξ r) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin R, (8 * (d : ℝ) ^ 2 * p ^ 2 +
            2 * aRound hL hd hN β P ω x₀ A lay r.val
              (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le)) :=
          Finset.sum_le_sum (fun r _ => hstep_rem r)
      _ = (∑ _r : Fin R, (8 * (d : ℝ) ^ 2 * p ^ 2)) +
          2 * ∑ r : Fin R, aRound hL hd hN β P ω x₀ A lay r.val
            (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 8 * (d : ℝ) ^ 2 * (R : ℝ) * p ^ 2 +
          2 * ∑ r : Fin R, aRound hL hd hN β P ω x₀ A lay r.val
            (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc |martSum hL hd hN β P ω x₀ A lay R ξ u i + _|
      ≤ |martSum hL hd hN β P ω x₀ A lay R ξ u i| + |∑ r : Fin R, _| := abs_add_le _ _
    _ ≤ _ := by linarith only [hrem_sum]

end
end TothOCW

