import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingIdeal

/-
Path updates and patching on subintervals (`upd`, `patch`, `patch_sector_lip`,
`patch_time_lip`), linearity and integral/tsum swaps for `K_eff` and `kernel`,
and the elementary Fubini Volterra de-uniformization identity `volterra_deunif`.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory
open scoped Classical ENNReal

/-! ### Path updates, patching on subintervals, and time-perturbation bounds -/

def upd (q : ℝ → Y) (u : ℝ) (x : Y) (s : ℝ) : Y :=
  if s < u then q s else x

def patch (q : ℝ → Y) (u : ℝ) {n : ℕ} (t : Fin n → ℝ) (z : List Y) (s : ℝ) : Y :=
  if s < u then q s else path n t z s

lemma upd_eq_of_ge (q : ℝ → Y) {u s : ℝ} (h : u ≤ s) (x : Y) : upd q u x s = x := by
  simp [upd, not_lt.mpr h]

lemma upd_eq_self_of_const {q : ℝ → Y} {u : ℝ} {x : Y} (hq : ∀ s, u ≤ s → q s = x) :
    upd q u x = q := by
  funext s
  unfold upd
  by_cases h : s < u
  · simp [h]
  · simp [h, hq s (le_of_not_gt h)]

lemma patch_zero (q : ℝ → Y) (u : ℝ) (x : Y) :
    patch q u Fin.elim0 [x] = upd q u x := by
  funext s
  simp [patch, upd, path]

lemma patch_upd_eq (q : ℝ → Y) (v : ℝ) {n : ℕ} (t : Fin n → ℝ) (z : List Y) (x : Y) :
    patch (upd q v x) v t z = patch q v t z := by
  funext s
  unfold patch upd
  by_cases h : s < v <;> simp [h]

lemma patch_cons (q : ℝ → Y) {u v : ℝ} (huv : u ≤ v) {n : ℕ} {t' : Fin n → ℝ}
    (ht' : ∀ i, v < t' i) (x : Y) (w : List Y) :
    patch q u (Fin.cons v t') (x :: w) = patch (upd q u x) v t' w := by
  funext s
  unfold patch
  by_cases hsu : s < u
  · have hsv : s < v := hsu.trans_le huv
    simp [hsu, hsv, upd]
  · by_cases hsv : s < v
    · simp only [hsu, hsv, ↓reduceIte, upd]
      have hempty : Finset.univ.filter (fun i : Fin (n + 1) => Fin.cons (α := fun _ => ℝ) v t' i ≤ s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        cases i using Fin.cases with
        | zero => simpa using not_le.mpr hsv
        | succ j => simpa using not_le.mpr (hsv.trans (ht' j))
      simp [path, hempty]
    · simp only [hsu, hsv, ↓reduceIte]
      have hvs : v ≤ s := le_of_not_gt hsv
      have hcard : (Finset.univ.filter (fun i : Fin (n + 1) => Fin.cons (α := fun _ => ℝ) v t' i ≤ s)).card =
          (Finset.univ.filter (fun j : Fin n => t' j ≤ s)).card + 1 := by
        have hpart : Finset.univ.filter (fun i : Fin (n + 1) => Fin.cons (α := fun _ => ℝ) v t' i ≤ s) =
            insert 0 ((Finset.univ.filter (fun j : Fin n => t' j ≤ s)).image Fin.succ) := by
          ext i
          cases i using Fin.cases with
          | zero => simp [hvs]
          | succ j => simp [Fin.succ_ne_zero]
        rw [hpart, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
          Finset.card_image_of_injective _ (Fin.succ_injective _)]
      simp [path, hcard]

lemma patch_zero_F {T : ℝ} {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (q : ℝ → Y) {n : ℕ} (t : Fin n → ℝ) (z : List Y) :
    F (patch q 0 t z) = F (path n t z) := by
  have h0 : |F (patch q 0 t z) - F (path n t z)| ≤ 0 := by
    refine hF.2 (patch q 0 t z) (path n t z) (OrderIso.refl ℝ) 0 le_rfl rfl rfl ?_
    intro s hs
    refine ⟨by simp, fun i => ?_⟩
    have hns : ¬ s < 0 := not_lt.mpr hs.1
    simp [patch, hns]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

lemma patch_obs {T : ℝ} {F : (ℝ → Y) → ℝ} (hF : JL T F) (q : ℝ → Y) (v : ℝ)
    {n : ℕ} (r : Fin n → ℝ) :
    Obs (fun z => F (patch q v r (z.map clipState))) := by
  refine ⟨fun _ => hF.1 _, fun m y₁ y₂ u hu hy => ?_⟩
  refine hF.2 _ _ (OrderIso.refl ℝ) u hu rfl rfl fun s _ => ⟨by simpa using hu, fun k => ?_⟩
  change |patch q v r (List.map clipState (List.ofFn y₁)) s k -
    patch q v r (List.map clipState (List.ofFn y₂)) s k| ≤ u
  unfold patch
  by_cases hsv : s < v
  · simp [hsv, hu]
  · simp only [hsv, ↓reduceIte, path]
    set c := (Finset.univ.filter (fun j : Fin n => r j ≤ s)).card
    by_cases hc : c < m
    · simp only [List.getElem?_map, List.getElem?_ofFn, hc, ↓reduceDIte, Option.map_some, Option.getD_some]
      exact (clipState_lip (y₁ ⟨c, hc⟩) (y₂ ⟨c, hc⟩) k).trans (hy ⟨c, hc⟩ k)
    · simp only [List.getElem?_map, List.getElem?_ofFn, hc, ↓reduceDIte, Option.map_none,
        Option.getD_none, sub_self, abs_zero]
      exact hu

private lemma pwlFun_id_on_prefix {m : ℕ} {a b : Fin (m + 2) → ℝ} (ha : StrictMono a)
    {u : ℝ} (hu : 0 < u) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha1 : a 1 = u) (hb1 : b 1 = u)
    {r : ℝ} (hru : r ≤ u) : pwlFun a b r = r := by
  induction m with
  | zero =>
    unfold pwlFun
    have hle1 : r ≤ a (Fin.last 1) := by simpa [ha1] using hru
    by_cases h0 : r ≤ a (Fin.last 0).castSucc
    · rw [ite_eq_left h0]; simp [pwlFun, ha0, hb0]
    · rw [ite_eq_right h0, ite_eq_left hle1]
      change b 0 + (b 1 - b 0) / (a 1 - a 0) * (r - a 0) = r
      rw [ha0, hb0, ha1, hb1]; field_simp [hu.ne']; ring
  | succ m ih =>
    have h1le : a 1 ≤ a (Fin.last (m + 1)).castSucc :=
      ha.monotone (by change (1 : ℕ) ≤ m + 1; omega)
    unfold pwlFun
    rw [ite_eq_left (by linarith)]
    exact ih (fun i j hij => ha (Fin.castSucc_lt_castSucc_iff.mpr hij)) ha0 hb0 ha1 hb1

lemma patch_sector_lip {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (q : ℝ → Y) {v : ℝ} (hv0 : 0 ≤ v) (hvT : v < T) {n : ℕ}
    {s₁ s₂ : Fin n → ℝ} (hs₁ : s₁ ∈ sector v T) (hs₂ : s₂ ∈ sector v T)
    {δ : ℝ} (hδ : 0 ≤ δ) (hss : ∀ i, |s₁ i - s₂ i| ≤ δ) (z : List Y) :
    |F (patch q v s₁ (z.map clipState)) - F (patch q v s₂ (z.map clipState))| ≤ δ := by
  by_cases hv : v = 0
  · subst hv
    rw [patch_zero_F hF, patch_zero_F hF]
    exact sectorTime hT hF hs₁ hs₂ hδ hss z
  · have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
    let pad (t : Fin n → ℝ) : Fin (n + 3) → ℝ := Fin.cons 0 (Fin.cons v (Fin.snoc t T))
    have hsm : ∀ t ∈ sector (n := n) v T, StrictMono (pad t) := by
      intro t ht a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b1 =>
          simp only [pad, Fin.cons_zero, Fin.cons_succ]
          cases b1 using Fin.cases with
          | zero => exact hv_pos
          | succ b2 =>
            cases b2 using Fin.lastCases with
            | last => simpa [Fin.cons_succ, Fin.snoc_last] using hT
            | cast b3 => simpa [Fin.snoc_castSucc] using hv_pos.trans (ht.2 b3).1
      | succ a1 =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b1 =>
          simp only [pad, Fin.cons_succ]
          have hab1 : a1 < b1 := Fin.succ_lt_succ_iff.mp hab
          cases a1 using Fin.cases with
          | zero =>
            cases b1 using Fin.cases with
            | zero => exact absurd hab1 (lt_irrefl _)
            | succ b2 =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              cases b2 using Fin.lastCases with
              | last => simpa [Fin.snoc_last] using hvT
              | cast b3 => simpa [Fin.snoc_castSucc] using (ht.2 b3).1
          | succ a2 =>
            cases b1 using Fin.cases with
            | zero => exact absurd hab1 (Fin.not_lt_zero _)
            | succ b2 =>
              simp only [Fin.cons_succ]
              have hab2 : a2 < b2 := Fin.succ_lt_succ_iff.mp hab1
              cases a2 using Fin.lastCases with
              | last => exact absurd hab2 (not_lt.mpr (Fin.le_last _))
              | cast a3 =>
                cases b2 using Fin.lastCases with
                | last => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (ht.2 a3).2
                | cast b3 => simpa [Fin.snoc_castSucc] using ht.1 (Fin.castSucc_lt_castSucc_iff.mp hab2)
    have hsm1 := hsm s₁ hs₁
    have hsm2 := hsm s₂ hs₂
    let φ : ℝ ≃o ℝ := pwlIso hsm1 hsm2
    have hφ0 : φ 0 = 0 := by simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad s₂) 0
    have hφv : φ v = v := by simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad s₂) 1
    have hφT : φ T = T := by
      simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad s₂) (Fin.last (n + 2))
    have hφt (k : Fin n) : φ (s₁ k) = s₂ k := by
      simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad s₂) k.castSucc.succ.succ
    have hpad_d (j : Fin (n + 3)) : |pad s₂ j - pad s₁ j| ≤ δ := by
      cases j using Fin.cases with
      | zero => simpa [pad] using hδ
      | succ j1 =>
        simp only [pad, Fin.cons_succ]
        cases j1 using Fin.cases with
        | zero => simpa using hδ
        | succ j2 =>
          simp only [Fin.cons_succ]
          cases j2 using Fin.lastCases with
          | last => simpa using hδ
          | cast j3 => simpa [Fin.snoc_castSucc, abs_sub_comm] using hss j3
    refine hF.2 (patch q v s₁ (z.map clipState)) (patch q v s₂ (z.map clipState)) φ δ
      hδ hφ0 hφT ?_
    intro t _
    refine ⟨pwlFun_dist hsm1 hpad_d t, fun k => ?_⟩
    by_cases htv : t < v
    · have hφt' : φ t = t :=
        pwlFun_id_on_prefix (m := n + 1) hsm1 hv_pos rfl rfl rfl rfl htv.le
      simp [patch, hφt', htv, hδ]
    · have hφtv : ¬ φ t < v := by rw [← hφv]; exact not_lt.mpr (φ.monotone (le_of_not_gt htv))
      have hfilt : Finset.univ.filter (fun k : Fin n => s₂ k ≤ φ t) =
          Finset.univ.filter (fun k : Fin n => s₁ k ≤ t) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hφt k, φ.le_iff_le]
      simp [patch, htv, hφtv, path, hfilt, hδ]

lemma patch_time_lip {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {q : ℝ → Y} {u : ℝ} (hu0 : 0 ≤ u) {x : Y} (hq : ∀ r, u ≤ r → q r = x)
    {n : ℕ} {v₁ v₂ : ℝ} (hv₁ : u < v₁) (hv₁T : v₁ < T) (hv₂ : u < v₂) (hv₂T : v₂ < T)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : t₁ ∈ sector v₁ T) (ht₂ : t₂ ∈ sector v₂ T)
    {δ : ℝ} (hδ : 0 ≤ δ) (hv : |v₁ - v₂| ≤ δ) (ht : ∀ i, |t₁ i - t₂ i| ≤ δ) (z : List Y) :
    |F (patch q v₁ t₁ z) - F (patch q v₂ t₂ z)| ≤ δ := by
  by_cases hu : u = 0
  · subst hu
    let pad (v : ℝ) (t : Fin n → ℝ) : Fin (n + 3) → ℝ := Fin.cons 0 (Fin.cons v (Fin.snoc t T))
    have hpad_sm : ∀ v, 0 < v → v < T → ∀ t ∈ sector (n := n) v T, StrictMono (pad v t) := by
      intro v hv0 hvT t ht i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j1 =>
          simp only [pad, Fin.cons_zero, Fin.cons_succ]
          cases j1 using Fin.cases with
          | zero => exact hv0
          | succ j2 =>
            cases j2 using Fin.lastCases with
            | last => simpa [Fin.cons_succ, Fin.snoc_last] using hT
            | cast j3 => simpa [Fin.snoc_castSucc] using hv0.trans (ht.2 j3).1
      | succ i1 =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j1 =>
          simp only [pad, Fin.cons_succ]
          have hij1 : i1 < j1 := Fin.succ_lt_succ_iff.mp hij
          cases i1 using Fin.cases with
          | zero =>
            cases j1 using Fin.cases with
            | zero => exact absurd hij1 (lt_irrefl _)
            | succ j2 =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              cases j2 using Fin.lastCases with
              | last => simpa [Fin.snoc_last] using hvT
              | cast j3 => simpa [Fin.snoc_castSucc] using (ht.2 j3).1
          | succ i2 =>
            cases j1 using Fin.cases with
            | zero => exact absurd hij1 (Fin.not_lt_zero _)
            | succ j2 =>
              simp only [Fin.cons_succ]
              have hij2 : i2 < j2 := Fin.succ_lt_succ_iff.mp hij1
              cases i2 using Fin.lastCases with
              | last => exact absurd hij2 (not_lt.mpr (Fin.le_last _))
              | cast i3 =>
                cases j2 using Fin.lastCases with
                | last => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (ht.2 i3).2
                | cast j3 => simpa [Fin.snoc_castSucc] using ht.1 (Fin.castSucc_lt_castSucc_iff.mp hij2)
    have hsm1 := hpad_sm v₁ hv₁ hv₁T t₁ ht₁
    have hsm2 := hpad_sm v₂ hv₂ hv₂T t₂ ht₂
    let φ : ℝ ≃o ℝ := pwlIso hsm1 hsm2
    have hφ0 : φ 0 = 0 := by simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) 0
    have hφv : φ v₁ = v₂ := by simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) 1
    have hφT : φ T = T := by
      simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) (Fin.last (n + 2))
    have hφt (i : Fin n) : φ (t₁ i) = t₂ i := by
      simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) i.castSucc.succ.succ
    have hpad_d (j : Fin (n + 3)) : |pad v₂ t₂ j - pad v₁ t₁ j| ≤ δ := by
      cases j using Fin.cases with
      | zero => simpa [pad] using hδ
      | succ j1 =>
        simp only [pad, Fin.cons_succ]
        cases j1 using Fin.cases with
        | zero => simpa [abs_sub_comm] using hv
        | succ j2 =>
          simp only [Fin.cons_succ]
          cases j2 using Fin.lastCases with
          | last => simpa using hδ
          | cast j3 => simpa [Fin.snoc_castSucc, abs_sub_comm] using ht j3
    refine hF.2 (patch q v₁ t₁ z) (patch q v₂ t₂ z) φ δ hδ hφ0 hφT ?_
    intro r hr
    refine ⟨pwlFun_dist hsm1 hpad_d r, fun k => ?_⟩
    have hφr0 : 0 ≤ φ r := by rw [← hφ0]; exact φ.monotone hr.1
    by_cases hrv : r < v₁
    · have hφrv : φ r < v₂ := by rw [← hφv]; exact φ.strictMono hrv
      simp [patch, hrv, hφrv, hq r hr.1, hq (φ r) hφr0, hδ]
    · have hφrv : ¬ φ r < v₂ := by rw [← hφv]; exact not_lt.mpr (φ.monotone (le_of_not_gt hrv))
      have hfilt : Finset.univ.filter (fun i : Fin n => t₂ i ≤ φ r) =
          Finset.univ.filter (fun i : Fin n => t₁ i ≤ r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hφt i, φ.le_iff_le]
      simp [patch, hrv, hφrv, path, hfilt, hδ]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    let pad (v : ℝ) (t : Fin n → ℝ) : Fin (n + 4) → ℝ :=
      Fin.cons 0 (Fin.cons u (Fin.cons v (Fin.snoc t T)))
    have hpad_sm : ∀ v, u < v → v < T → ∀ t ∈ sector (n := n) v T, StrictMono (pad v t) := by
      intro v huv hvT t ht i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j0 =>
          simp only [pad, Fin.cons_zero, Fin.cons_succ]
          cases j0 using Fin.cases with
          | zero => exact hu_pos
          | succ j1 =>
            cases j1 using Fin.cases with
            | zero => exact hu_pos.trans huv
            | succ j2 =>
              cases j2 using Fin.lastCases with
              | last => simpa [Fin.cons_succ, Fin.snoc_last] using hT
              | cast j3 => simpa [Fin.snoc_castSucc] using (hu_pos.trans huv).trans (ht.2 j3).1
      | succ i0 =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j0 =>
          simp only [pad, Fin.cons_succ]
          have hij0 : i0 < j0 := Fin.succ_lt_succ_iff.mp hij
          cases i0 using Fin.cases with
          | zero =>
            cases j0 using Fin.cases with
            | zero => exact absurd hij0 (lt_irrefl _)
            | succ j1 =>
              simp only [Fin.cons_zero, Fin.cons_succ]
              cases j1 using Fin.cases with
              | zero => exact huv
              | succ j2 =>
                cases j2 using Fin.lastCases with
                | last => simpa [Fin.cons_succ, Fin.snoc_last] using huv.trans hvT
                | cast j3 => simpa [Fin.snoc_castSucc] using huv.trans (ht.2 j3).1
          | succ i1 =>
            cases j0 using Fin.cases with
            | zero => exact absurd hij0 (Fin.not_lt_zero _)
            | succ j1 =>
              simp only [Fin.cons_succ]
              have hij1 : i1 < j1 := Fin.succ_lt_succ_iff.mp hij0
              cases i1 using Fin.cases with
              | zero =>
                cases j1 using Fin.cases with
                | zero => exact absurd hij1 (lt_irrefl _)
                | succ j2 =>
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  cases j2 using Fin.lastCases with
                  | last => simpa [Fin.snoc_last] using hvT
                  | cast j3 => simpa [Fin.snoc_castSucc] using (ht.2 j3).1
              | succ i2 =>
                cases j1 using Fin.cases with
                | zero => exact absurd hij1 (Fin.not_lt_zero _)
                | succ j2 =>
                  simp only [Fin.cons_succ]
                  have hij2 : i2 < j2 := Fin.succ_lt_succ_iff.mp hij1
                  cases i2 using Fin.lastCases with
                  | last => exact absurd hij2 (not_lt.mpr (Fin.le_last _))
                  | cast i3 =>
                    cases j2 using Fin.lastCases with
                    | last => simpa [Fin.snoc_castSucc, Fin.snoc_last] using (ht.2 i3).2
                    | cast j3 => simpa [Fin.snoc_castSucc] using ht.1 (Fin.castSucc_lt_castSucc_iff.mp hij2)
    have hsm1 := hpad_sm v₁ hv₁ hv₁T t₁ ht₁
    have hsm2 := hpad_sm v₂ hv₂ hv₂T t₂ ht₂
    let φ : ℝ ≃o ℝ := pwlIso hsm1 hsm2
    have hφ0 : φ 0 = 0 := by simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) 0
    have hφu : φ u = u := by simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) 1
    have hφv : φ v₁ = v₂ := by
      have h := pwlFun_apply hsm1 (b := pad v₂ t₂) (0 : Fin (n + 2)).succ.succ
      simp only [pad, Fin.cons_succ, Fin.cons_zero] at h
      exact h
    have hφT : φ T = T := by
      simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) (Fin.last (n + 3))
    have hφt (i : Fin n) : φ (t₁ i) = t₂ i := by
      simpa [φ, pwlIso, pad] using pwlFun_apply hsm1 (b := pad v₂ t₂) i.castSucc.succ.succ.succ
    have hpad_d (j : Fin (n + 4)) : |pad v₂ t₂ j - pad v₁ t₁ j| ≤ δ := by
      cases j using Fin.cases with
      | zero => simpa [pad] using hδ
      | succ j0 =>
        simp only [pad, Fin.cons_succ]
        cases j0 using Fin.cases with
        | zero => simpa using hδ
        | succ j1 =>
          simp only [Fin.cons_succ]
          cases j1 using Fin.cases with
          | zero => simpa [abs_sub_comm] using hv
          | succ j2 =>
            simp only [Fin.cons_succ]
            cases j2 using Fin.lastCases with
            | last => simpa using hδ
            | cast j3 => simpa [Fin.snoc_castSucc, abs_sub_comm] using ht j3
    refine hF.2 (patch q v₁ t₁ z) (patch q v₂ t₂ z) φ δ hδ hφ0 hφT ?_
    intro r _
    refine ⟨pwlFun_dist hsm1 hpad_d r, fun k => ?_⟩
    by_cases hru : r ≤ u
    · have hφr : φ r = r :=
        pwlFun_id_on_prefix (m := n + 2) hsm1 hu_pos rfl rfl rfl rfl hru
      have hrv1 : r < v₁ := hru.trans_lt hv₁
      have hrv2 : r < v₂ := hru.trans_lt hv₂
      simp [patch, hφr, hrv1, hrv2, hδ]
    · have hur : u ≤ r := le_of_not_ge hru
      have huφr : u ≤ φ r := by rw [← hφu]; exact φ.monotone hur
      by_cases hrv : r < v₁
      · have hφrv : φ r < v₂ := by rw [← hφv]; exact φ.strictMono hrv
        simp [patch, hrv, hφrv, hq r hur, hq (φ r) huφr, hδ]
      · have hφrv : ¬ φ r < v₂ := by rw [← hφv]; exact not_lt.mpr (φ.monotone (le_of_not_gt hrv))
        have hfilt : Finset.univ.filter (fun i : Fin n => t₂ i ≤ φ r) =
            Finset.univ.filter (fun i : Fin n => t₁ i ≤ r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hφt i, φ.le_iff_le]
        simp [patch, hrv, hφrv, path, hfilt, hδ]

/-! ### Linearity and integral/tsum swaps for `K_eff` and `kernel` -/

lemma K_eff_const_mul (α c : ℝ) {h : Y → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (_hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (_hx : RefreshPath.State x) :
    K_eff α (fun z => c * h z) x = c * K_eff α h x := by
  have hks : K_split (fun z => c * h z) x = c * K_split h x := by
    unfold K_split; rw [← tsum_mul_left]
    refine tsum_congr fun i => by rw [intervalIntegral.integral_const_mul]; ring
  have hkm : K_merge (fun z => c * h z) x = c * K_merge h x := by
    unfold K_merge; rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun j => by split_ifs <;> ring
  simp only [K_eff_eq, hks, hkm]; ring

lemma pd2Kernel_const_mul (c : ℝ) {h : Y → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ z, RefreshPath.State z → |h z| ≤ C) {x : Y} (hx : RefreshPath.State x) :
    kernel (fun z => c * h z) x = c * kernel h x := by
  have ha := aRate_pos 1
  have h1 := aRate_mul_kernel 1 hC hh hx
  have h2 := aRate_mul_kernel 1 (mul_nonneg (abs_nonneg c) hC) (fun z hz => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh z hz) (abs_nonneg c)) hx
  rw [K_eff_const_mul 1 c hC hh hx] at h2
  have hmul : aRate 1 * kernel (fun z => c * h z) x = aRate 1 * (c * kernel h x) := by
    linear_combination h2 - c * h1
  exact mul_left_cancel₀ ha.ne' hmul

lemma K_eff_add (α : ℝ) {h₁ h₂ : Y → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∀ z, RefreshPath.State z → |h₁ z| ≤ C₁)
    (h2 : ∀ z, RefreshPath.State z → |h₂ z| ≤ C₂)
    {x : Y} (hx : RefreshPath.State x)
    (hi : ∀ i, IntervalIntegrable (fun t => h₁ (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1 ∧
      IntervalIntegrable (fun t => h₂ (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1) :
    K_eff α (fun z => h₁ z + h₂ z) x = K_eff α h₁ x + K_eff α h₂ x := by
  have hneg : K_eff α (fun z => -h₂ z) x = -K_eff α h₂ x := by
    simpa using K_eff_const_mul α (-1) hC₂ h2 hx
  have hsub := K_eff_sub α (h₁ := h₁) (h₂ := fun z => -h₂ z) hC₁ hC₂ h1
    (fun z hz => by simpa using h2 z hz) hx
    (fun i => ⟨(hi i).1, by simpa only [neg_one_mul] using (hi i).2.const_mul (-1)⟩)
  rw [hneg, sub_neg_eq_add] at hsub
  simpa only [sub_neg_eq_add] using hsub

lemma K_eff_integral_swap (α : ℝ) {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (f : A → Y → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf_bdd : ∀ a z, RefreshPath.State z → |f a z| ≤ C)
    (hf_meas_z : ∀ z, RefreshPath.State z → AEStronglyMeasurable (fun a => f a z) μ)
    (hf_joint : ∀ i : ℕ, {x : Y} → RefreshPath.State x →
      AEStronglyMeasurable (fun p : A × ℝ => f p.1 (RefreshPath.rank (RefreshPath.cut x i p.2)))
        (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    {x : Y} (hx : RefreshPath.State x) :
    K_eff α (fun z => ∫ a, f a z ∂μ) x = ∫ a, K_eff α (f a) x ∂μ := by
  have hj_int (i : ℕ) : Integrable (fun p : A × ℝ => f p.1 (RefreshPath.rank (RefreshPath.cut x i p.2)))
      (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound (hf_joint i hx) C ?_
    rw [ae_iff]
    refine measure_mono_null (μ := μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
      (t := Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ) (fun p hp => ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_le] at hp
      by_contra hmem
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_compl_iff, not_not] at hmem
      have hst : RefreshPath.State (RefreshPath.rank (RefreshPath.cut x i p.2)) :=
        RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨hmem.1.le, hmem.2⟩)
          (RefreshPath.cut_sum hx.2.2 i p.2)
      exact not_le.mpr hp ((Real.norm_eq_abs _).le.trans (hf_bdd p.1 _ hst))
    · rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
  have hks : K_split (fun z => ∫ a, f a z ∂μ) x = ∫ a, K_split (f a) x ∂μ := by
    unfold K_split
    have hterm (i : ℕ) :
        x i ^ 2 * (∫ t in (0 : ℝ)..1, ∫ a, f a (RefreshPath.rank (RefreshPath.cut x i t)) ∂μ) =
        ∫ a, x i ^ 2 * (∫ t in (0 : ℝ)..1, f a (RefreshPath.rank (RefreshPath.cut x i t))) ∂μ := by
      rw [integral_const_mul]
      congr 1
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact (integral_prod_symm _ (hj_int i)).symm.trans (integral_prod _ (hj_int i))
    simp_rw [hterm]
    rw [← integral_tsum]
    · intro i
      have heq : (fun a => x i ^ 2 * ∫ t in (0 : ℝ)..1, f a (RefreshPath.rank (RefreshPath.cut x i t))) =
          fun a => x i ^ 2 * ∫ t in Set.Ioc (0 : ℝ) 1, f a (RefreshPath.rank (RefreshPath.cut x i t)) := by
        funext a; rw [intervalIntegral.integral_of_le zero_le_one]
      rw [heq]
      exact (hj_int i).integral_prod_left.aestronglyMeasurable.const_mul _
    · refine ne_of_lt ?_
      have hbd (i : ℕ) :
          ∫⁻ a, ‖x i ^ 2 * ∫ t in (0 : ℝ)..1, f a (RefreshPath.rank (RefreshPath.cut x i t))‖ₑ ∂μ ≤
          μ Set.univ * ENNReal.ofReal (x i ^ 2 * C) := by
        refine (lintegral_mono (g := fun _ => ENNReal.ofReal (x i ^ 2 * C)) fun a => ?_).trans ?_
        · rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (K_split_term_bound hC (hf_bdd a) hx i)
            (sq_nonneg _))
        · rw [lintegral_const, mul_comm]
      refine lt_of_le_of_lt (tsum_le_tsum hbd) ?_
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
        ((state_sq_summable hx).1.mul_right C)]
      exact ENNReal.mul_lt_top (measure_lt_top μ _) ENNReal.ofReal_lt_top
  have hkm : K_merge (fun z => ∫ a, f a z ∂μ) x = ∫ a, K_merge (f a) x ∂μ := by
    unfold K_merge
    have hinner (i : ℕ) :
        (∑' j : ℕ, if i = j then 0 else x i * x j * ∫ a, f a (RefreshPath.rank (RefreshPath.join x i j)) ∂μ) =
        ∫ a, (∑' j : ℕ, if i = j then 0 else x i * x j * f a (RefreshPath.rank (RefreshPath.join x i j))) ∂μ := by
      have hterm (j : ℕ) :
          (if i = j then 0 else x i * x j * ∫ a, f a (RefreshPath.rank (RefreshPath.join x i j)) ∂μ) =
          ∫ a, (if i = j then 0 else x i * x j * f a (RefreshPath.rank (RefreshPath.join x i j))) ∂μ := by
        by_cases hij : i = j <;> simp [hij, integral_const_mul]
      simp_rw [hterm]
      rw [← integral_tsum]
      · intro j
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]; exact aestronglyMeasurable_const
        · simp only [hij, ↓reduceIte]
          have hst := RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij)
          exact (hf_meas_z _ hst).const_mul _
      · refine ne_of_lt ?_
        have hbd (j : ℕ) :
            ∫⁻ a, ‖if i = j then (0 : ℝ) else x i * x j * f a (RefreshPath.rank (RefreshPath.join x i j))‖ₑ ∂μ ≤
            μ Set.univ * ENNReal.ofReal (x i * x j * C) := by
          refine (lintegral_mono (g := fun _ => ENNReal.ofReal (x i * x j * C)) fun a => ?_).trans ?_
          · rw [Real.eNorm_eq_ofReal_abs]
            by_cases hij : i = j
            · simp only [hij, ↓reduceIte, abs_zero]
              exact ENNReal.ofReal_le_ofReal (mul_nonneg (mul_nonneg (hx.2.1 j) (hx.2.1 j)) hC)
            · simp only [hij, ↓reduceIte, abs_mul, abs_of_nonneg (mul_nonneg (hx.2.1 i) (hx.2.1 j))]
              have hst := RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij)
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hf_bdd a _ hst)
                (mul_nonneg (hx.2.1 i) (hx.2.1 j)))
          · rw [lintegral_const, mul_comm]
        refine lt_of_le_of_lt (tsum_le_tsum hbd) ?_
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (mul_nonneg (hx.2.1 i) (hx.2.1 j)) hC)
          ((hx.2.2.summable.mul_left (x i)).mul_right C)]
        exact ENNReal.mul_lt_top (measure_lt_top μ _) ENNReal.ofReal_lt_top
    simp_rw [hinner]
    rw [← integral_tsum]
    · intro i
      refine AEStronglyMeasurable.tsum fun j => ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact aestronglyMeasurable_const
      · simp only [hij, ↓reduceIte]
        have hst := RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij)
        exact (hf_meas_z _ hst).const_mul _
    · refine ne_of_lt ?_
      have hbd (i : ℕ) :
          ∫⁻ a, ‖∑' j : ℕ, if i = j then 0 else x i * x j * f a (RefreshPath.rank (RefreshPath.join x i j))‖ₑ ∂μ ≤
          μ Set.univ * ENNReal.ofReal (x i * C) := by
        refine (lintegral_mono (g := fun _ => ENNReal.ofReal (x i * C)) fun a => ?_).trans ?_
        · rw [Real.eNorm_eq_ofReal_abs]
          have hle := (K_merge_inner_summable hC (hf_bdd a) hx i).2
          have h1 : (1 - x i) ≤ 1 := by linarith [hx.2.1 i]
          exact ENNReal.ofReal_le_ofReal (hle.trans (by
            have : x i * (1 - x i) * C ≤ x i * 1 * C :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hx.2.1 i)) hC
            linarith))
        · rw [lintegral_const, mul_comm]
      refine lt_of_le_of_lt (tsum_le_tsum hbd) ?_
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (hx.2.1 i) hC) (hx.2.2.summable.mul_right C)]
      exact ENNReal.mul_lt_top (measure_lt_top μ _) ENNReal.ofReal_lt_top
  have hint_ks : Integrable (fun a => K_split (f a) x) μ := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun a => (Real.norm_eq_abs _).le.trans
      (((K_split_summable hC (hf_bdd a) hx).2).trans (by
        have := (state_sq_summable hx).2; nlinarith)))
    refine AEStronglyMeasurable.tsum fun i => ?_
    have heq : (fun a => x i ^ 2 * ∫ t in (0 : ℝ)..1, f a (RefreshPath.rank (RefreshPath.cut x i t))) =
        fun a => x i ^ 2 * ∫ t in Set.Ioc (0 : ℝ) 1, f a (RefreshPath.rank (RefreshPath.cut x i t)) := by
      funext a; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [heq]
    exact (hj_int i).integral_prod_left.aestronglyMeasurable.const_mul _
  have hint_km : Integrable (fun a => K_merge (f a) x) μ := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun a => (Real.norm_eq_abs _).le.trans
      (((K_merge_summable hC (hf_bdd a) hx).2).trans (by
        have := state_sq_nonneg (x := x); nlinarith)))
    refine AEStronglyMeasurable.tsum fun i => AEStronglyMeasurable.tsum fun j => ?_
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [hij, ↓reduceIte]
      have hst := RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij)
      exact (hf_meas_z _ hst).const_mul _
  simp_rw [K_eff_eq]
  rw [hks, hkm, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_ks.const_mul _) (hint_km.const_mul _)]

lemma pd2Kernel_integral_swap {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] (f : A → Y → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf_bdd : ∀ a z, RefreshPath.State z → |f a z| ≤ C)
    (hf_meas_z : ∀ z, RefreshPath.State z → AEStronglyMeasurable (fun a => f a z) μ)
    (hf_joint : ∀ i : ℕ, {x : Y} → RefreshPath.State x →
      AEStronglyMeasurable (fun p : A × ℝ => f p.1 (RefreshPath.rank (RefreshPath.cut x i p.2)))
        (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    {x : Y} (hx : RefreshPath.State x) :
    kernel (fun z => ∫ a, f a z ∂μ) x = ∫ a, kernel (f a) x ∂μ := by
  have ha := aRate_pos 1
  have hint_z : ∀ z, RefreshPath.State z → Integrable (fun a => f a z) μ := fun z hz =>
    Integrable.of_bound (hf_meas_z z hz) C (ae_of_all _ fun a => (Real.norm_eq_abs _).le.trans (hf_bdd a z hz))
  have hint_bd : ∀ z, RefreshPath.State z → |∫ a, f a z ∂μ| ≤ μ.real Set.univ * C := fun z hz => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := integral_mono (hint_z z hz).norm (integrable_const C)
      (fun a => (Real.norm_eq_abs _).le.trans (hf_bdd a z hz))
    rwa [integral_const, smul_eq_mul] at h
  have hL := aRate_mul_kernel 1 (mul_nonneg ENNReal.toReal_nonneg hC) hint_bd hx
  have hR (a : A) := aRate_mul_kernel 1 hC (hf_bdd a) hx
  have hint_ke : Integrable (fun a => K_eff 1 (f a) x) μ := by
    have hj_int (i : ℕ) : Integrable (fun p : A × ℝ => f p.1 (RefreshPath.rank (RefreshPath.cut x i p.2)))
        (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      refine Integrable.of_bound (hf_joint i hx) C ?_
      rw [ae_iff]
      refine measure_mono_null (μ := μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
        (t := Set.univ ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ) (fun p hp => ?_) ?_
      · simp only [Set.mem_ofPred_eq, not_le] at hp
        by_contra hmem
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_compl_iff, not_not] at hmem
        have hst := RefreshPath.rank_state (RefreshPath.cut_nn hx.2.1 i ⟨hmem.1.le, hmem.2⟩)
          (RefreshPath.cut_sum hx.2.2 i p.2)
        exact not_le.mpr hp ((Real.norm_eq_abs _).le.trans (hf_bdd p.1 _ hst))
      · rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, mul_zero]
    have h1 : AEStronglyMeasurable (fun a => K_split (f a) x) μ := by
      refine AEStronglyMeasurable.tsum fun i => ?_
      have heq : (fun a => x i ^ 2 * ∫ t in (0 : ℝ)..1, f a (RefreshPath.rank (RefreshPath.cut x i t))) =
          fun a => x i ^ 2 * ∫ t in Set.Ioc (0 : ℝ) 1, f a (RefreshPath.rank (RefreshPath.cut x i t)) := by
        funext a; rw [intervalIntegral.integral_of_le zero_le_one]
      rw [heq]
      exact (hj_int i).integral_prod_left.aestronglyMeasurable.const_mul _
    have h2 : AEStronglyMeasurable (fun a => K_merge (f a) x) μ := by
      refine AEStronglyMeasurable.tsum fun i => AEStronglyMeasurable.tsum fun j => ?_
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact aestronglyMeasurable_const
      · simp only [hij, ↓reduceIte]
        have hst := RefreshPath.rank_state (RefreshPath.join_nn hx.2.1 i j) (RefreshPath.join_sum hx.2.2 hij)
        exact (hf_meas_z _ hst).const_mul _
    have hsm : AEStronglyMeasurable (fun a => K_eff 1 (f a) x) μ := by
      simp_rw [K_eff_eq]; exact (h1.const_mul _).add (h2.const_mul _)
    exact Integrable.of_bound hsm (aRate 1 * C)
      (ae_of_all _ fun a => (Real.norm_eq_abs _).le.trans (K_eff_bound_aRate 1 hC (hf_bdd a) hx))
  have hmul : aRate 1 * kernel (fun z => ∫ a, f a z ∂μ) x = aRate 1 * ∫ a, kernel (f a) x ∂μ := by
    rw [hL, K_eff_integral_swap 1 μ f hC hf_bdd hf_meas_z hf_joint hx,
      ← integral_const_mul, ← integral_add hint_ke ((hint_z x hx).const_mul _),
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a => (hR a).symm)
  exact mul_left_cancel₀ ha.ne' hmul

lemma pd2Kernel_tsum_swap (f : ℕ → Y → ℝ) {b L : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hbs : Summable b)
    (hL : ∀ n, 0 ≤ L n) (hLs : Summable L)
    (hf_bdd : ∀ n z, RefreshPath.State z → |f n z| ≤ b n)
    (hf_lip : ∀ n z w, RefreshPath.State z → RefreshPath.State w → |f n z - f n w| ≤ L n * TothMixing.d1 z w)
    {x : Y} (hx : RefreshPath.State x) :
    kernel (fun z => ∑' n, f n z) x = ∑' n, kernel (f n) x := by
  have hs_z : ∀ z, RefreshPath.State z → Summable (fun n => f n z) := fun z hz =>
    Summable.of_norm_bounded hbs (fun n => by simpa [Real.norm_eq_abs] using hf_bdd n z hz)
  have hs_ker : Summable (fun n => kernel (f n) x) :=
    Summable.of_norm_bounded hbs (fun n => by
      simpa [Real.norm_eq_abs] using pd2Kernel_bound (hb n) (hf_bdd n) hx)
  have hint_n (n i : ℕ) :
      IntervalIntegrable (fun t => f n (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1 :=
    cut_int_of_lip (hL n) (hf_lip n) hx i
  have hint_fin (N i : ℕ) :
      IntervalIntegrable (fun t => ∑ n ∈ Finset.range N, f n (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1 := by
    have hfn : (fun t => ∑ n ∈ Finset.range N, f n (RefreshPath.rank (RefreshPath.cut x i t))) =
        ∑ n ∈ Finset.range N, fun t => f n (RefreshPath.rank (RefreshPath.cut x i t)) := by
      funext t; simp [Finset.sum_apply]
    rw [hfn]
    exact IntervalIntegrable.sum (Finset.range N) fun n _ => hint_n n i
  have hpart (N : ℕ) :
      kernel (fun z => ∑ n ∈ Finset.range N, f n z) x = ∑ n ∈ Finset.range N, kernel (f n) x := by
    induction N with
    | zero =>
      have h0 := pd2Kernel_const_mul 0 (h := fun _ => 1) zero_le_one (fun _ _ => by simp) hx
      simpa using h0
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have ha := aRate_pos 1
      have hBN : 0 ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_nonneg fun n _ => hb n
      have h1 : ∀ z, RefreshPath.State z → |∑ n ∈ Finset.range N, f n z| ≤ ∑ n ∈ Finset.range N, b n :=
        fun z hz => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hf_bdd n z hz)
      have hL1 := aRate_mul_kernel 1 (add_nonneg hBN (hb N)) (fun z hz =>
        (abs_add_le _ _).trans (add_le_add (h1 z hz) (hf_bdd N z hz))) hx
      have hR1 := aRate_mul_kernel 1 hBN h1 hx
      have hR2 := aRate_mul_kernel 1 (hb N) (hf_bdd N) hx
      rw [K_eff_add 1 hBN (hb N) h1 (hf_bdd N) hx (fun i => ⟨hint_fin N i, hint_n N i⟩)] at hL1
      have hadd : kernel (fun z => (∑ n ∈ Finset.range N, f n z) + f N z) x =
          kernel (fun z => ∑ n ∈ Finset.range N, f n z) x + kernel (f N) x :=
        mul_left_cancel₀ ha.ne' (by linarith)
      simpa only [Finset.sum_range_succ, ih] using hadd
  have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, kernel (f n) x) atTop
      (nhds (kernel (fun z => ∑' n, f n z) x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp (tendsto_sum_nat_add b)) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [Real.dist_eq, ← hpart N]
    have hrem_bd : ∀ z, RefreshPath.State z → |∑' n, f (n + N) z| ≤ ∑' n, b (n + N) := fun z hz => by
      rw [← Real.norm_eq_abs]
      have hsr := (summable_nat_add_iff N).mpr (hs_z z hz)
      exact (norm_tsum_le_tsum_norm hsr.norm).trans
        (hsr.norm.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hf_bdd (n + N) z hz)
          ((summable_nat_add_iff N).mpr hbs))
    have hrem_lip : ∀ z w, RefreshPath.State z → RefreshPath.State w →
        |∑' n, f (n + N) z - ∑' n, f (n + N) w| ≤ (∑' n, L (n + N)) * TothMixing.d1 z w := by
      intro z w hz hw
      have hsz := (summable_nat_add_iff N).mpr (hs_z z hz)
      have hsw := (summable_nat_add_iff N).mpr (hs_z w hw)
      have hLsN := (summable_nat_add_iff N).mpr hLs
      rw [← hsz.tsum_sub hsw, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (hsz.sub hsw).norm).trans ?_
      refine ((hsz.sub hsw).norm.tsum_le_tsum (fun n => ?_) (hLsN.mul_right (TothMixing.d1 z w))).trans_eq ?_
      · rw [Real.norm_eq_abs]; exact hf_lip (n + N) z w hz hw
      · rw [tsum_mul_right]
    have hdiff : kernel (fun z => ∑ n ∈ Finset.range N, f n z) x - kernel (fun z => ∑' n, f n z) x =
        -kernel (fun z => ∑' n, f (n + N) z) x := by
      have ha := aRate_pos 1
      have hsplit : ∀ z, RefreshPath.State z →
          (∑' n, f n z) = (∑ n ∈ Finset.range N, f n z) + ∑' n, f (n + N) z := fun z hz =>
        ((hs_z z hz).sum_add_tsum_nat_add N).symm
      have hBN : 0 ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_nonneg fun n _ => hb n
      have hRN : 0 ≤ ∑' n, b (n + N) := tsum_nonneg fun n => hb (n + N)
      have h1 : ∀ z, RefreshPath.State z → |∑ n ∈ Finset.range N, f n z| ≤ ∑ n ∈ Finset.range N, b n :=
        fun z hz => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hf_bdd n z hz)
      have hker_eq : kernel (fun z => ∑' n, f n z) x =
          kernel (fun z => (∑ n ∈ Finset.range N, f n z) + ∑' n, f (n + N) z) x :=
        pd2Kernel_congr_state hsplit hx
      have hL1 := aRate_mul_kernel 1 (add_nonneg hBN hRN) (fun z hz =>
        (abs_add_le _ _).trans (add_le_add (h1 z hz) (hrem_bd z hz))) hx
      have hR1 := aRate_mul_kernel 1 hBN h1 hx
      have hR2 := aRate_mul_kernel 1 hRN hrem_bd hx
      have hint_rem (i : ℕ) : IntervalIntegrable
          (fun t => ∑' n, f (n + N) (RefreshPath.rank (RefreshPath.cut x i t))) volume 0 1 :=
        cut_int_of_lip (tsum_nonneg fun n => hL (n + N)) hrem_lip hx i
      rw [K_eff_add 1 hBN hRN h1 hrem_bd hx (fun i => ⟨hint_fin N i, hint_rem i⟩)] at hL1
      have hsum_k : kernel (fun z => (∑ n ∈ Finset.range N, f n z) + ∑' n, f (n + N) z) x =
          kernel (fun z => ∑ n ∈ Finset.range N, f n z) x + kernel (fun z => ∑' n, f (n + N) z) x :=
        mul_left_cancel₀ ha.ne' (by linarith)
      rw [hker_eq, hsum_k]; ring
    rw [hdiff, abs_neg]
    have hkb := pd2Kernel_bound (tsum_nonneg fun n => hb (n + N)) hrem_bd hx
    have hdist := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => hb (n + N))] at hdist
    exact hkb.trans_lt hdist
  exact tendsto_nhds_unique htend hs_ker.hasSum.tendsto_sum_nat

/-! ### Elementary Fubini Volterra de-uniformization identity -/

lemma exp_mul_integral (a r u t : ℝ) :
    (∫ v in u..t, Real.exp (-(v - u) * r) * (a - r) * Real.exp (-(t - v) * a)) =
      Real.exp (-(t - u) * r) - Real.exp (-(t - u) * a) := by
  by_cases har : a = r
  · subst har; simp
  · have hfn : (fun v : ℝ => Real.exp (-(v - u) * r) * (a - r) * Real.exp (-(t - v) * a)) =
        fun v => Real.exp (-(t - u) * a) * ((a - r) * Real.exp ((a - r) * (v - u))) := by
      funext v
      have h1 : -(v - u) * r + -(t - v) * a = -(t - u) * a + (a - r) * (v - u) := by ring
      calc Real.exp (-(v - u) * r) * (a - r) * Real.exp (-(t - v) * a)
          = (a - r) * (Real.exp (-(v - u) * r) * Real.exp (-(t - v) * a)) := by ring
        _ = (a - r) * Real.exp (-(v - u) * r + -(t - v) * a) := by rw [← Real.exp_add]
        _ = (a - r) * Real.exp (-(t - u) * a + (a - r) * (v - u)) := by rw [h1]
        _ = (a - r) * (Real.exp (-(t - u) * a) * Real.exp ((a - r) * (v - u))) := by rw [Real.exp_add]
        _ = Real.exp (-(t - u) * a) * ((a - r) * Real.exp ((a - r) * (v - u))) := by ring
    rw [hfn, intervalIntegral.integral_const_mul]
    have hderiv : ∀ v ∈ Set.uIcc u t,
        HasDerivAt (fun s => Real.exp ((a - r) * (s - u)))
          ((a - r) * Real.exp ((a - r) * (v - u))) v := fun v _ => by
      have h1 : HasDerivAt (fun s => (a - r) * (s - u)) (a - r) v := by
        simpa using ((hasDerivAt_id v).sub_const u).const_mul (a - r)
      simpa [mul_comm] using h1.exp
    have hint : IntervalIntegrable (fun v => (a - r) * Real.exp ((a - r) * (v - u))) volume u t :=
      (Continuous.intervalIntegrable (by fun_prop) u t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_sub, mul_one, ← Real.exp_add]
    have h2 : -(t - u) * a + ((a - r) * t - (a - r) * u) = -(t - u) * r := by ring
    rw [h2]

lemma volterra_deunif {u T a r c : ℝ} (huT : u ≤ T)
    {φ ψ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ_cont : ContinuousOn φ (Set.Ioo u T))
    (hψ_cont : ContinuousOn ψ (Set.Ioo u T))
    (hφ_bdd : ∀ v ∈ Set.Icc u T, |φ v| ≤ M)
    (hψ_bdd : ∀ v ∈ Set.Icc u T, |ψ v| ≤ M)
    (heq : ∀ v ∈ Set.Icc u T,
      φ v = Real.exp (-(T - v) * a) * c +
        ∫ t in v..T, Real.exp (-(t - v) * a) * (ψ t + (a - r) * φ t)) :
    φ u = Real.exp (-(T - u) * r) * c + ∫ t in u..T, Real.exp (-(t - u) * r) * ψ t := by
  by_cases he : u = T
  · subst he; simpa using heq u ⟨le_rfl, le_rfl⟩
  have hlt : u < T := lt_of_le_of_ne huT he
  let g (t : ℝ) : ℝ := ψ t + (a - r) * φ t
  have hg_cont : ContinuousOn g (Set.Ioo u T) :=
    hψ_cont.add (continuousOn_const.mul hφ_cont)
  let Mg : ℝ := M + |a - r| * M
  have hMg : 0 ≤ Mg := by positivity
  have hg_bdd : ∀ t ∈ Set.Icc u T, |g t| ≤ Mg := fun t ht => by
    dsimp only [g, Mg]
    exact (abs_add_le _ _).trans (add_le_add (hψ_bdd t ht)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ_bdd t ht) (abs_nonneg _)))
  have hint_sub : ∀ {f : ℝ → ℝ} {C : ℝ}, 0 ≤ C → ContinuousOn f (Set.Ioo u T) →
      (∀ t ∈ Set.Icc u T, |f t| ≤ C) → IntervalIntegrable f volume u T := by
    intro f C _ hf_c hf_b
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huT]
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hf_c.aestronglyMeasurable measurableSet_Ioo) C ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun t ht => (Real.norm_eq_abs _).le.trans (hf_b t (Set.Ioo_subset_Icc_self ht))
  have hexp_le : ∀ {x y s : ℝ}, u ≤ x → x ≤ y → y ≤ T →
      Real.exp (-(y - x) * s) ≤ Real.exp (|s| * (T - u)) := fun {x y s} hux hxy hyT => by
    refine Real.exp_le_exp.mpr ?_
    have h0 : 0 ≤ y - x := sub_nonneg.mpr hxy
    calc -(y - x) * s ≤ |-(y - x) * s| := le_abs_self _
      _ = (y - x) * |s| := by rw [abs_mul, abs_neg, abs_of_nonneg h0]
      _ ≤ (T - u) * |s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)
      _ = |s| * (T - u) := mul_comm _ _
  let tri : Set (ℝ × ℝ) := {p | u < p.1 ∧ p.1 < p.2 ∧ p.2 < T}
  have htri_meas : MeasurableSet tri :=
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))).measurableSet
  have htri_sub : tri ⊆ Set.Ioo u T ×ˢ Set.Ioo u T := fun p hp =>
    ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  let K (p : ℝ × ℝ) : ℝ :=
    Real.exp (-(p.1 - u) * r) * (a - r) * Real.exp (-(p.2 - p.1) * a) * g p.2
  have hK_cont : ContinuousOn K tri :=
    (((Continuous.continuousOn (by fun_prop)).mul continuousOn_const).mul
      (Continuous.continuousOn (by fun_prop))).mul
      (hg_cont.comp continuousOn_snd (fun p hp => (htri_sub hp).2))
  let CK : ℝ := Real.exp (|r| * (T - u)) * |a - r| * Real.exp (|a| * (T - u)) * Mg
  have hK_int : Integrable (tri.indicator K) (volume.prod volume) := by
    rw [integrable_indicator_iff htri_meas]
    have hvol : (volume.prod volume) tri < ⊤ := by
      refine lt_of_le_of_lt (measure_mono htri_sub) ?_
      rw [Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hvol (hK_cont.aestronglyMeasurable htri_meas) CK ?_
    rw [ae_restrict_iff' htri_meas]
    exact ae_of_all _ fun p hp => by
      rw [Real.norm_eq_abs]; dsimp only [K, CK]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (hexp_le le_rfl hp.1.le (hp.2.1.trans hp.2.2).le) le_rfl (abs_nonneg _)
          (Real.exp_pos _).le) (hexp_le hp.1.le hp.2.1.le hp.2.2.le) (Real.exp_pos _).le (by positivity))
        (hg_bdd p.2 ⟨(hp.1.trans hp.2.1).le, hp.2.2.le⟩) (abs_nonneg _) (by positivity)
  have hfub : (∫ v, ∫ t, tri.indicator K (v, t)) = ∫ t, ∫ v, tri.indicator K (v, t) :=
    (integral_prod _ hK_int).symm.trans (integral_prod_symm _ hK_int)
  have hfub_L : (∫ v, ∫ t, tri.indicator K (v, t)) =
      ∫ v in u..T, Real.exp (-(v - u) * r) * (a - r) *
        ∫ t in v..T, Real.exp (-(t - v) * a) * g t := by
    have hslice (v : ℝ) : (∫ t, tri.indicator K (v, t)) =
        (Set.Ioo u T).indicator (fun v => Real.exp (-(v - u) * r) * (a - r) *
          ∫ t in v..T, Real.exp (-(t - v) * a) * g t) v := by
      by_cases hv : v ∈ Set.Ioo u T
      · rw [Set.indicator_of_mem hv, intervalIntegral.integral_of_le hv.2.le,
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        by_cases ht : t ∈ Set.Ioo v T
        · rw [Set.indicator_of_mem ht,
            Set.indicator_of_mem (s := tri) (show (v, t) ∈ tri from ⟨hv.1, ht.1, ht.2⟩)]
          dsimp only [K]; ring
        · rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (s := tri) (show (v, t) ∉ tri from fun h => ht ⟨h.2.1, h.2.2⟩)]
      · rw [Set.indicator_of_notMem hv]
        have hz : (fun t => tri.indicator K (v, t)) = fun _ => 0 := funext fun t =>
          Set.indicator_of_notMem (show (v, t) ∉ tri from fun h => hv ⟨h.1, h.2.1.trans h.2.2⟩) K
        rw [hz, integral_zero]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le huT]
  have hfub_R : (∫ t, ∫ v, tri.indicator K (v, t)) =
      ∫ t in u..T, (Real.exp (-(t - u) * r) - Real.exp (-(t - u) * a)) * g t := by
    have hslice (t : ℝ) : (∫ v, tri.indicator K (v, t)) =
        (Set.Ioo u T).indicator (fun t =>
          (Real.exp (-(t - u) * r) - Real.exp (-(t - u) * a)) * g t) t := by
      by_cases ht : t ∈ Set.Ioo u T
      · rw [Set.indicator_of_mem ht, ← exp_mul_integral a r u t,
          intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
          ← integral_mul_const, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only
        by_cases hv : v ∈ Set.Ioo u t
        · rw [Set.indicator_of_mem hv,
            Set.indicator_of_mem (s := tri) (show (v, t) ∈ tri from ⟨hv.1, hv.2, ht.2⟩)]
        · rw [Set.indicator_of_notMem hv,
            Set.indicator_of_notMem (s := tri) (show (v, t) ∉ tri from fun h => hv ⟨h.1, h.2.1⟩)]
      · rw [Set.indicator_of_notMem ht]
        have hz : (fun v => tri.indicator K (v, t)) = fun _ => 0 := funext fun v =>
          Set.indicator_of_notMem (show (v, t) ∉ tri from fun h => ht ⟨h.1.trans h.2.1, h.2.2⟩) K
        rw [hz, integral_zero]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le huT]
  have hint_er_phi : IntervalIntegrable (fun t => Real.exp (-(t - u) * r) * (a - r) * φ t) volume u T :=
    hint_sub (C := Real.exp (|r| * (T - u)) * |a - r| * M) (by positivity)
      (((Continuous.continuousOn (by fun_prop)).mul continuousOn_const).mul hφ_cont)
      (fun t ht => by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul (hexp_le le_rfl ht.1 ht.2) le_rfl (abs_nonneg _)
          (Real.exp_pos _).le) (hφ_bdd t ht) (abs_nonneg _) (by positivity))
  have hint_er_psi : IntervalIntegrable (fun t => Real.exp (-(t - u) * r) * ψ t) volume u T :=
    hint_sub (C := Real.exp (|r| * (T - u)) * M) (by positivity)
      ((Continuous.continuousOn (by fun_prop)).mul hψ_cont)
      (fun t ht => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hexp_le le_rfl ht.1 ht.2) (hψ_bdd t ht) (abs_nonneg _) (Real.exp_pos _).le)
  have hint_ea_g : IntervalIntegrable (fun t => Real.exp (-(t - u) * a) * g t) volume u T :=
    hint_sub (C := Real.exp (|a| * (T - u)) * Mg) (by positivity)
      ((Continuous.continuousOn (by fun_prop)).mul hg_cont)
      (fun t ht => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hexp_le le_rfl ht.1 ht.2) (hg_bdd t ht) (abs_nonneg _) (Real.exp_pos _).le)
  have hI_eq : (∫ v in u..T, Real.exp (-(v - u) * r) * (a - r) * φ v) =
      (Real.exp (-(T - u) * r) - Real.exp (-(T - u) * a)) * c +
        ∫ v in u..T, Real.exp (-(v - u) * r) * (a - r) *
          ∫ t in v..T, Real.exp (-(t - v) * a) * g t := by
    have h1 : (∫ v in u..T, Real.exp (-(v - u) * r) * (a - r) * φ v) =
        ∫ v in u..T, (Real.exp (-(v - u) * r) * (a - r) * Real.exp (-(T - v) * a) * c +
          Real.exp (-(v - u) * r) * (a - r) * ∫ t in v..T, Real.exp (-(t - v) * a) * g t) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le huT] at hv; rw [heq v hv]; dsimp only [g]; ring
    rw [h1]
    have hint1 : IntervalIntegrable
        (fun v => Real.exp (-(v - u) * r) * (a - r) * Real.exp (-(T - v) * a) * c) volume u T :=
      (Continuous.intervalIntegrable (by fun_prop) u T)
    have hint2 : IntervalIntegrable
        (fun v => Real.exp (-(v - u) * r) * (a - r) *
          ∫ t in v..T, Real.exp (-(t - v) * a) * g t) volume u T := by
      have heq_f : Set.EqOn
          (fun v => Real.exp (-(v - u) * r) * (a - r) *
            ∫ t in v..T, Real.exp (-(t - v) * a) * g t)
          (fun v => Real.exp (-(v - u) * r) * (a - r) * φ v -
            Real.exp (-(v - u) * r) * (a - r) * Real.exp (-(T - v) * a) * c)
          (Set.uIcc u T) := by
        intro v hv; dsimp only; rw [Set.uIcc_of_le huT] at hv; rw [heq v hv]; dsimp only [g]; ring
      exact (hint_er_phi.sub hint1).congr (heq_f.symm.mono Set.uIoc_subset_uIcc)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
      exp_mul_integral a r u T]
  have hR_split : (∫ t in u..T, (Real.exp (-(t - u) * r) - Real.exp (-(t - u) * a)) * g t) =
      (∫ t in u..T, Real.exp (-(t - u) * r) * ψ t) +
      (∫ t in u..T, Real.exp (-(t - u) * r) * (a - r) * φ t) -
      (∫ t in u..T, Real.exp (-(t - u) * a) * g t) := by
    have hfn : (fun t => (Real.exp (-(t - u) * r) - Real.exp (-(t - u) * a)) * g t) =
        fun t => (Real.exp (-(t - u) * r) * ψ t + Real.exp (-(t - u) * r) * (a - r) * φ t) -
          Real.exp (-(t - u) * a) * g t := by funext t; dsimp only [g]; ring
    rw [hfn, intervalIntegral.integral_sub (hint_er_psi.add hint_er_phi) hint_ea_g,
      intervalIntegral.integral_add hint_er_psi hint_er_phi]
  have hu_eq := heq u ⟨le_rfl, huT⟩
  rw [hfub_L, hfub_R] at hfub
  rw [hfub, hR_split] at hI_eq
  dsimp only [g] at hI_eq
  linarith

end FerroBridge
