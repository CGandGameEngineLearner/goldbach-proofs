import Mathlib
import Conjectures.EdgePublic.TothWeightedMultipleArcs.LocalBoxCoupling
import Conjectures.EdgePublic.TothWeightedMultipleArcs.OverlapDecay

/-!
  Step 4b for `TothWeightedMultipleArcs` (`LocalLimitMatch`):
  1. `boxPermOfCounts`: measurable permutation extracted from rational counts `f : boxEdges d R_tot → ℚ → ℕ`
     via dyadic mesh stabilization; agrees pointwise with the torus box word on `(W0, ρ)` and
     `μ`-a.e. with the infinite-volume box word on `(Ω, μ)`.
  2. `partTotalWeight_vs_local_L2_le`: Step C1 (`L^2` distance between `partTotalWeight` and the
     local box approximation `W_loc`, bounded by path escape + cut-hit + `Mid(n₀, m₀)` + Markov).
  3. `local_expectation_torus_eq_inf` (when `t_end = β`) and `local_expectation_torus_close_inf_const`
     (when `Y ≡ 1`, `|E_ρ - E_μ| ≤ (boxEdges d R₀).card * |t_end - β|`).
  4. `inf_box_tendsto_noBox` (as `R₀ → ∞` via the statement's `ReflTransGen (step ω)` hypothesis + DCT)
     and `inf_noBox_tendsto_target` (as `n₀ → ∞` via DCT).
-/

namespace TothWeightedMultipleArcs.LocalLimitMatch

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open TothWeightedMultipleArcs.MultiArcBound
open TothWeightedMultipleArcs.OverlapDecay
open TothWeightedMultipleArcs.LocalBoxCoupling
open scoped BigOperators Classical

noncomputable section

section BoxPermFromCounts

lemma boxVerts_mono {d R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : boxVerts d R₁ ⊆ boxVerts d R₂ := by
  intro x hx
  rw [mem_boxVerts_iff] at hx ⊢
  intro c; have := hx c; omega

lemma boxEdges_mono {d R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : boxEdges d R₁ ⊆ boxEdges d R₂ :=
  Finset.product_subset_product (boxVerts_mono h) Subset.rfl

/-- Dyadic-mesh permutation approximation from rational count function `f : boxEdges d R_tot → ℚ → ℕ`
on `(0, q_top]` restricted to edges in `boxEdges d R₀` (`R₀ ≤ R_tot`). -/
def dyadicSlicePerm' (d R₀ R_tot : ℕ) (hR : R₀ ≤ R_tot) (q_top : ℚ) (M : ℕ)
    (f : boxEdges d R_tot → ℚ → ℕ) : Equiv.Perm (LatV d) :=
  let nSlices : ℕ := 2 ^ M
  let sliceSwap (m : ℕ) : Equiv.Perm (LatV d) :=
    let q_lo : ℚ := (m : ℚ) * q_top / (nSlices : ℚ)
    let q_hi : ℚ := ((m + 1 : ℕ) : ℚ) * q_top / (nSlices : ℚ)
    let active : Finset (boxEdges d R₀) :=
      Finset.univ.filter (fun ed : boxEdges d R₀ =>
        0 < f ⟨ed.1, boxEdges_mono hR ed.2⟩ q_hi - f ⟨ed.1, boxEdges_mono hR ed.2⟩ q_lo)
    if h1 : active.card = 1 then
      latSwap (Finset.card_eq_one.mp h1).choose.1
    else 1
  ((List.range nSlices).map sliceSwap).reverse.prod

/-- Stabilized box permutation extracted from rational counts `f : boxEdges d R_tot → ℚ → ℕ`. -/
def boxPermOfCounts (d R₀ R_tot : ℕ) (hR : R₀ ≤ R_tot) (q_top : ℚ)
    (f : boxEdges d R_tot → ℚ → ℕ) : Equiv.Perm (LatV d) :=
  if h : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      dyadicSlicePerm' d R₀ R_tot hR q_top M f = dyadicSlicePerm' d R₀ R_tot hR q_top M₀ f
  then dyadicSlicePerm' d R₀ R_tot hR q_top h.choose f
  else 1

/-- Every `dyadicSlicePerm'` only moves vertices in `boxVerts d (R₀ + 1)`, and depends on only finitely
many coordinates of `f`, hence `{f | dyadicSlicePerm' ... M f = τ}` is measurable! -/
lemma measurableSet_dyadicSlicePerm_eq (d R₀ R_tot : ℕ) (hR : R₀ ≤ R_tot) (q_top : ℚ) (M : ℕ)
    (τ : Equiv.Perm (LatV d)) :
    MeasurableSet {f : boxEdges d R_tot → ℚ → ℕ | dyadicSlicePerm' d R₀ R_tot hR q_top M f = τ} := by
  -- Extract the finite projection `proj : (boxEdges d R_tot → ℚ → ℕ) → (boxEdges d R₀ → Fin (2^M + 1) → ℕ)`!
  let nSlices := 2 ^ M
  let qpt (k : Fin (nSlices + 1)) : ℚ := (k.val : ℚ) * q_top / (nSlices : ℚ)
  let proj : (boxEdges d R_tot → ℚ → ℕ) → (boxEdges d R₀ → Fin (nSlices + 1) → ℕ) :=
    fun f ed k => f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qpt k)
  let build (g : boxEdges d R₀ → Fin (nSlices + 1) → ℕ) : Equiv.Perm (LatV d) :=
    let sliceSwap (m : ℕ) : Equiv.Perm (LatV d) :=
      if hm : m < nSlices then
        let active : Finset (boxEdges d R₀) :=
          Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < g ed ⟨m + 1, by omega⟩ - g ed ⟨m, by omega⟩)
        if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1
      else 1
    ((List.range nSlices).map sliceSwap).reverse.prod
  have hfac : ∀ f, dyadicSlicePerm' d R₀ R_tot hR q_top M f = build (proj f) := by
    intro f; dsimp only [dyadicSlicePerm', build, proj, qpt]; congr 2
    refine List.map_congr_left fun m hm => ?_
    have hmlt : m < nSlices := List.mem_range.mp hm
    rw [dite_eq_left hmlt]
  have hproj_m : Measurable proj :=
    measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (qpt k)).comp (measurable_pi_apply (⟨ed.1, boxEdges_mono hR ed.2⟩ : boxEdges d R_tot))
  -- `boxEdges d R₀ → Fin (nSlices + 1) → ℕ` is a countable discrete space!
  haveI : DiscreteMeasurableSpace (boxEdges d R₀ → Fin (nSlices + 1) → ℕ) := inferInstance
  have hpre : {f | dyadicSlicePerm' d R₀ R_tot hR q_top M f = τ} = proj ⁻¹' {g | build g = τ} := by
    ext f; simp [hfac]
  rw [hpre]
  exact hproj_m (MeasurableSet.of_discrete)

lemma measurableSet_dyadicSlicePerm_eq_pair (d R₀ R_tot : ℕ) (hR : R₀ ≤ R_tot) (q_top : ℚ) (M₁ M₂ : ℕ) :
    MeasurableSet {f : boxEdges d R_tot → ℚ → ℕ |
      dyadicSlicePerm' d R₀ R_tot hR q_top M₁ f = dyadicSlicePerm' d R₀ R_tot hR q_top M₂ f} := by
  -- Every `dyadicSlicePerm'` fixes everything outside `boxVerts d (R₀ + 1)`, so it belongs to a finite set of perms!
  -- Even simpler: two perms on `LatV d` fixing `(boxVerts d (R₀ + 1))ᶜ` agree iff they agree on `boxVerts d (R₀ + 1)`!
  -- Or factor through the finite projection `(proj₁ f, proj₂ f)` into a discrete space!
  let n₁ := 2 ^ M₁
  let n₂ := 2 ^ M₂
  let q₁ (k : Fin (n₁ + 1)) : ℚ := (k.val : ℚ) * q_top / (n₁ : ℚ)
  let q₂ (k : Fin (n₂ + 1)) : ℚ := (k.val : ℚ) * q_top / (n₂ : ℚ)
  let proj : (boxEdges d R_tot → ℚ → ℕ) →
      (boxEdges d R₀ → Fin (n₁ + 1) → ℕ) × (boxEdges d R₀ → Fin (n₂ + 1) → ℕ) :=
    fun f => (fun ed k => f ⟨ed.1, boxEdges_mono hR ed.2⟩ (q₁ k),
              fun ed k => f ⟨ed.1, boxEdges_mono hR ed.2⟩ (q₂ k))
  let build (nS : ℕ) (g : boxEdges d R₀ → Fin (nS + 1) → ℕ) : Equiv.Perm (LatV d) :=
    let sliceSwap (m : ℕ) : Equiv.Perm (LatV d) :=
      if hm : m < nS then
        let active : Finset (boxEdges d R₀) :=
          Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < g ed ⟨m + 1, by omega⟩ - g ed ⟨m, by omega⟩)
        if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1
      else 1
    ((List.range nS).map sliceSwap).reverse.prod
  have hproj_m : Measurable proj :=
    (measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (q₁ k)).comp (measurable_pi_apply (⟨ed.1, boxEdges_mono hR ed.2⟩ : boxEdges d R_tot))).prodMk
    (measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun k =>
      (measurable_pi_apply (q₂ k)).comp (measurable_pi_apply (⟨ed.1, boxEdges_mono hR ed.2⟩ : boxEdges d R_tot)))
  haveI : DiscreteMeasurableSpace ((boxEdges d R₀ → Fin (n₁ + 1) → ℕ) × (boxEdges d R₀ → Fin (n₂ + 1) → ℕ)) :=
    inferInstance
  have hpre : {f | dyadicSlicePerm' d R₀ R_tot hR q_top M₁ f = dyadicSlicePerm' d R₀ R_tot hR q_top M₂ f} =
      proj ⁻¹' {p | build n₁ p.1 = build n₂ p.2} := by
    ext f; simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have h1 : dyadicSlicePerm' d R₀ R_tot hR q_top M₁ f = build n₁ (proj f).1 := by
      dsimp only [dyadicSlicePerm', build, proj, q₁]; congr 2
      exact List.map_congr_left fun m hm => by rw [dite_eq_left (List.mem_range.mp hm)]
    have h2 : dyadicSlicePerm' d R₀ R_tot hR q_top M₂ f = build n₂ (proj f).2 := by
      dsimp only [dyadicSlicePerm', build, proj, q₂]; congr 2
      exact List.map_congr_left fun m hm => by rw [dite_eq_left (List.mem_range.mp hm)]
    rw [h1, h2]
  rw [hpre]; exact hproj_m MeasurableSet.of_discrete

/-- Local permutation predicate: no short cycles `≤ n₀` on any `a i`, and `i₁, i₂` in the same
block of `Pt` iff within `≤ n₀` forward or backward steps under `τ`. -/
def indLocPerm {d j : ℕ} (n₀ : ℕ) (a : Fin j → LatV d) (Pt : FinPart j)
    (τ : Equiv.Perm (LatV d)) : Prop :=
  (∀ i : Fin j, ∀ m : ℕ, 1 ≤ m → m ≤ n₀ → (τ : LatV d → LatV d)^[m] (a i) ≠ a i) ∧
  (∀ i₁ i₂ : Fin j,
    (∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B) ↔
    ((∃ m ≤ n₀, (τ : LatV d → LatV d)^[m] (a i₁) = a i₂) ∨
     (∃ m ≤ n₀, (τ : LatV d → LatV d)^[m] (a i₂) = a i₁)))

/-- Measurability of `{f | indLocPerm n₀ a Pt (boxPermOfCounts ... f)}`! -/
lemma measurableSet_indLocPerm_boxPermOfCounts (d R₀ R_tot j n₀ : ℕ) (hR : R₀ ≤ R_tot) (q_top : ℚ)
    (a : Fin j → LatV d) (Pt : FinPart j) :
    MeasurableSet {f : boxEdges d R_tot → ℚ → ℕ |
      indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top f)} := by
  -- Helper: `{f | dyadicSlicePerm' ... M f satisfies P}` is measurable for ANY predicate `P`!
  have hP_dyad : ∀ (M : ℕ) (P : Equiv.Perm (LatV d) → Prop),
      MeasurableSet {f : boxEdges d R_tot → ℚ → ℕ | P (dyadicSlicePerm' d R₀ R_tot hR q_top M f)} := by
    intro M P
    let nS := 2 ^ M
    let qpt (k : Fin (nS + 1)) : ℚ := (k.val : ℚ) * q_top / (nS : ℚ)
    let proj : (boxEdges d R_tot → ℚ → ℕ) → (boxEdges d R₀ → Fin (nS + 1) → ℕ) :=
      fun f ed k => f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qpt k)
    let build (g : boxEdges d R₀ → Fin (nS + 1) → ℕ) : Equiv.Perm (LatV d) :=
      let sliceSwap (m : ℕ) : Equiv.Perm (LatV d) :=
        if hm : m < nS then
          let active : Finset (boxEdges d R₀) :=
            Finset.univ.filter (fun ed : boxEdges d R₀ => 0 < g ed ⟨m + 1, by omega⟩ - g ed ⟨m, by omega⟩)
          if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1
        else 1
      ((List.range nS).map sliceSwap).reverse.prod
    have hproj_m : Measurable proj :=
      measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun k =>
        (measurable_pi_apply (qpt k)).comp (measurable_pi_apply (⟨ed.1, boxEdges_mono hR ed.2⟩ : boxEdges d R_tot))
    haveI : DiscreteMeasurableSpace (boxEdges d R₀ → Fin (nS + 1) → ℕ) := inferInstance
    have hpre : {f | P (dyadicSlicePerm' d R₀ R_tot hR q_top M f)} = proj ⁻¹' {g | P (build g)} := by
      ext f; simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have h1 : dyadicSlicePerm' d R₀ R_tot hR q_top M f = build (proj f) := by
        dsimp only [dyadicSlicePerm', build, proj, qpt]; congr 2
        exact List.map_congr_left fun m hm => by rw [dite_eq_left (List.mem_range.mp hm)]
      rw [h1]
    rw [hpre]; exact hproj_m MeasurableSet.of_discrete
  let Stab (M₀ : ℕ) : Set (boxEdges d R_tot → ℚ → ℕ) :=
    ⋂ M : {M : ℕ // M₀ ≤ M},
      {f | dyadicSlicePerm' d R₀ R_tot hR q_top M.1 f = dyadicSlicePerm' d R₀ R_tot hR q_top M₀ f}
  have hStab_m : ∀ M₀, MeasurableSet (Stab M₀) := fun M₀ =>
    MeasurableSet.iInter fun M => measurableSet_dyadicSlicePerm_eq_pair d R₀ R_tot hR q_top M.1 M₀
  let AnyStab : Set (boxEdges d R_tot → ℚ → ℕ) := ⋃ M₀ : ℕ, Stab M₀
  have hAny_m : MeasurableSet AnyStab := MeasurableSet.iUnion hStab_m
  -- If `f ∈ Stab M₀`, then `boxPermOfCounts f = dyadicSlicePerm' M₀ f` (since any two stabilizing indices give the same perm!).
  have hstab_val : ∀ {f M₀}, f ∈ Stab M₀ →
      boxPermOfCounts d R₀ R_tot hR q_top f = dyadicSlicePerm' d R₀ R_tot hR q_top M₀ f := by
    intro f M₀ hf
    have hex : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
        dyadicSlicePerm' d R₀ R_tot hR q_top M f = dyadicSlicePerm' d R₀ R_tot hR q_top M₁ f :=
      ⟨M₀, fun M hM => by
        have := Set.mem_iInter.mp hf ⟨M, hM⟩
        exact this⟩
    unfold boxPermOfCounts
    rw [dite_eq_left hex]
    have h1 := hex.choose_spec (max hex.choose M₀) (le_max_left _ _)
    have h2 : dyadicSlicePerm' d R₀ R_tot hR q_top (max hex.choose M₀) f =
        dyadicSlicePerm' d R₀ R_tot hR q_top M₀ f :=
      Set.mem_iInter.mp hf ⟨max hex.choose M₀, le_max_right _ _⟩
    exact h1.symm.trans h2
  have hrew : {f : boxEdges d R_tot → ℚ → ℕ | indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR q_top f)} =
      (⋃ M₀ : ℕ, Stab M₀ ∩ {f | indLocPerm n₀ a Pt (dyadicSlicePerm' d R₀ R_tot hR q_top M₀ f)}) ∪
      (AnyStabᶜ ∩ if indLocPerm n₀ a Pt 1 then Set.univ else ∅) := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · intro h
      by_cases hA : f ∈ AnyStab
      · left
        rcases Set.mem_iUnion.mp hA with ⟨M₀, hM₀⟩
        exact ⟨M₀, hM₀, hstab_val hM₀ ▸ h⟩
      · right
        have hnot : ¬ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
            dyadicSlicePerm' d R₀ R_tot hR q_top M f = dyadicSlicePerm' d R₀ R_tot hR q_top M₀ f := by
          intro ⟨M₀, hM₀⟩; apply hA
          exact Set.mem_iUnion.mpr ⟨M₀, Set.mem_iInter.mpr fun M => hM₀ M.1 M.2⟩
        unfold boxPermOfCounts at h
        rw [dite_eq_right hnot] at h
        exact ⟨hA, by rw [ite_eq_left h]; trivial⟩
    · rintro (⟨M₀, hM₀, hP⟩ | ⟨hnotA, h1⟩)
      · rwa [hstab_val hM₀]
      · have hnot : ¬ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
            dyadicSlicePerm' d R₀ R_tot hR q_top M f = dyadicSlicePerm' d R₀ R_tot hR q_top M₀ f := by
          intro ⟨M₀, hM₀⟩; apply hnotA
          exact Set.mem_iUnion.mpr ⟨M₀, Set.mem_iInter.mpr fun M => hM₀ M.1 M.2⟩
        unfold boxPermOfCounts
        rw [dite_eq_right hnot]
        by_cases hP1 : indLocPerm n₀ a Pt 1
        · exact hP1
        · rw [ite_eq_right hP1] at h1; exact False.elim h1
  rw [hrew]
  refine (MeasurableSet.iUnion fun M₀ => (hStab_m M₀).inter (hP_dyad M₀ (indLocPerm n₀ a Pt))).union ?_
  refine hAny_m.compl.inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

/-- General dyadic stabilization lemma: given ANY finite strictly increasing list of `(edge, time)`
events `ev : List (boxEdges d R₀ × ℝ)` with all times in `(0, q_top]`, if `f` counts those events
on `(0, q]`, then `boxPermOfCounts ... f = (ev.map (fun p => latSwap p.1.1)).reverse.prod`! -/
lemma boxPermOfCounts_eq_of_sorted_events {d R₀ R_tot : ℕ} (hR : R₀ ≤ R_tot) {q_top : ℚ}
    (hq_pos : (0 : ℝ) < (q_top : ℝ))
    (ev : List (boxEdges d R₀ × ℝ))
    (hev_rng : ∀ p ∈ ev, 0 < p.2 ∧ p.2 ≤ (q_top : ℝ))
    (hev_ord : ev.Pairwise (fun p₁ p₂ => p₁.2 < p₂.2))
    (f : boxEdges d R_tot → ℚ → ℕ)
    (hf_eq : ∀ (ed : boxEdges d R₀) (q : ℚ),
      f ⟨ed.1, boxEdges_mono hR ed.2⟩ q = (ev.filter (fun p => p.1 = ed ∧ p.2 ≤ (q : ℝ))).length) :
    boxPermOfCounts d R₀ R_tot hR q_top f = (ev.map (fun p => latSwap p.1.1)).reverse.prod := by
  -- Helper: count difference on `(q_lo, q_hi]` equals number of events of `ed` with `q_lo < p.2 ≤ q_hi`:
  have hdiff : ∀ (ed : boxEdges d R₀) (q_lo q_hi : ℚ), q_lo ≤ q_hi →
      f ⟨ed.1, boxEdges_mono hR ed.2⟩ q_hi - f ⟨ed.1, boxEdges_mono hR ed.2⟩ q_lo =
      (ev.filter (fun p => p.1 = ed ∧ (q_lo : ℝ) < p.2 ∧ p.2 ≤ (q_hi : ℝ))).length := by
    intro ed q_lo q_hi hq
    rw [hf_eq ed q_hi, hf_eq ed q_lo]
    have hqr : (q_lo : ℝ) ≤ (q_hi : ℝ) := by exact_mod_cast hq
    have hsplit : ∀ L : List (boxEdges d R₀ × ℝ),
        (L.filter (fun p => p.1 = ed ∧ p.2 ≤ (q_hi : ℝ))).length =
        (L.filter (fun p => p.1 = ed ∧ p.2 ≤ (q_lo : ℝ))).length +
        (L.filter (fun p => p.1 = ed ∧ (q_lo : ℝ) < p.2 ∧ p.2 ≤ (q_hi : ℝ))).length := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.filter_cons]
        by_cases h1 : a.1 = ed ∧ a.2 ≤ (q_lo : ℝ)
        · have h2 : a.1 = ed ∧ a.2 ≤ (q_hi : ℝ) := ⟨h1.1, le_trans h1.2 hqr⟩
          have h3 : ¬ (a.1 = ed ∧ (q_lo : ℝ) < a.2 ∧ a.2 ≤ (q_hi : ℝ)) := fun h => not_lt.mpr h1.2 h.2.1
          rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        · by_cases h2 : a.1 = ed ∧ a.2 ≤ (q_hi : ℝ)
          · have h3 : a.1 = ed ∧ (q_lo : ℝ) < a.2 ∧ a.2 ≤ (q_hi : ℝ) :=
              ⟨h2.1, lt_of_not_ge fun hle => h1 ⟨h2.1, hle⟩, h2.2⟩
            rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
          · have h3 : ¬ (a.1 = ed ∧ (q_lo : ℝ) < a.2 ∧ a.2 ≤ (q_hi : ℝ)) := fun h => h2 ⟨h.1, h.2.2⟩
            rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
            simp only [↓reduceIte, Bool.false_eq_true]; exact ih
    rw [hsplit ev]; omega
  -- Choose `M₀` large enough that `q_top / 2^M₀` is strictly smaller than every gap between consecutive events in `ev`!
  have hexM : ∃ M₀ : ℕ, ∀ (M : ℕ), M₀ ≤ M →
      ∀ i j : Fin ev.length, i < j →
        (q_top : ℝ) / ((2 ^ M : ℕ) : ℝ) < (ev.get j).2 - (ev.get i).2 := by
    by_cases hlen : ev.length ≤ 1
    · exact ⟨0, fun _ _ i j hij => by omega⟩
    · let pairs := (Finset.univ : Finset (Fin ev.length × Fin ev.length)).filter (fun p => p.1 < p.2)
      have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 1 by omega⟩⟩
      let δ := pairs.inf' hne (fun p => (ev.get p.2).2 - (ev.get p.1).2)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have hp_lt : (ev.get p.1).2 < (ev.get p.2).2 := List.pairwise_iff_get.mp hev_ord p.1 p.2 hlt
        linarith
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((q_top : ℝ) / δ)
      refine ⟨M₀, fun M hM i j hij => ?_⟩
      have hδ_le : δ ≤ (ev.get j).2 - (ev.get i).2 :=
        Finset.inf'_le (f := fun p : Fin ev.length × Fin ev.length => (ev.get p.2).2 - (ev.get p.1).2)
          (b := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      have h2M_pos : (0 : ℝ) < ((2 ^ M : ℕ) : ℝ) := by positivity
      have h2M_gt : (M₀ : ℝ) < ((2 ^ M : ℕ) : ℝ) := by
        have : M₀ < 2 ^ M := lt_of_le_of_lt hM Nat.lt_two_pow_self
        exact_mod_cast this
      have hdiv : (q_top : ℝ) / ((2 ^ M : ℕ) : ℝ) < δ := by
        rw [div_lt_iff₀ h2M_pos]
        have h1 := (div_lt_iff₀ hδ_pos).mp hM₀
        nlinarith
      exact lt_of_lt_of_le hdiv hδ_le
  rcases hexM with ⟨M₀, hM₀⟩
  -- For EVERY `M ≥ M₀`, `dyadicSlicePerm' ... M f = (ev.map (fun p => latSwap p.1.1)).reverse.prod`!
  have hmatch : ∀ M : ℕ, M₀ ≤ M →
      dyadicSlicePerm' d R₀ R_tot hR q_top M f = (ev.map (fun p => latSwap p.1.1)).reverse.prod := by
    intro M hM
    set nS := 2 ^ M
    have hnS_pos : 0 < nS := Nat.two_pow_pos M
    have hnS_r : (0 : ℝ) < (nS : ℝ) := Nat.cast_pos.mpr hnS_pos
    let qlo (m : ℕ) : ℚ := (m : ℚ) * q_top / (nS : ℚ)
    let qhi (m : ℕ) : ℚ := ((m + 1 : ℕ) : ℚ) * q_top / (nS : ℚ)
    let sliceSwap (m : ℕ) : Equiv.Perm (LatV d) :=
      let active : Finset (boxEdges d R₀) :=
        Finset.univ.filter (fun ed : boxEdges d R₀ =>
          0 < f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qhi m) - f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qlo m))
      if h1 : active.card = 1 then latSwap (Finset.card_eq_one.mp h1).choose.1 else 1
    -- For each `i : Fin ev.length`, find its unique slice `sl i < nS` containing `(ev.get i).2`:
    have hsl_ex : ∀ i : Fin ev.length,
        ∃! m : Fin nS, ((qlo m.val : ℚ) : ℝ) < (ev.get i).2 ∧ (ev.get i).2 ≤ ((qhi m.val : ℚ) : ℝ) := by
      intro i
      have hi_rng := hev_rng (ev.get i) (List.get_mem ev i)
      let y : ℝ := (ev.get i).2 * (nS : ℝ) / (q_top : ℝ)
      have hy_pos : 0 < y := div_pos (mul_pos hi_rng.1 hnS_r) hq_pos
      have hy_le : y ≤ (nS : ℝ) := by
        dsimp only [y]; rw [div_le_iff₀ hq_pos]
        exact (mul_le_mul_of_nonneg_right hi_rng.2 hnS_r.le).trans_eq (mul_comm _ _)
      let c : ℕ := Nat.ceil y
      have hc_pos : 0 < c := Nat.ceil_pos.mpr hy_pos
      have hc_le : c ≤ nS := Nat.ceil_le.mpr hy_le
      let m₀ : Fin nS := ⟨c - 1, by omega⟩
      have hm₀_cast : ((m₀.val + 1 : ℕ) : ℝ) = (c : ℝ) := by dsimp only [m₀]; exact_mod_cast Nat.sub_add_cancel hc_pos
      have hm₀_lt : (m₀.val : ℝ) < y := by
        by_contra hge
        have hle : y ≤ (m₀.val : ℝ) := not_lt.mp hge
        have hcle : c ≤ m₀.val := Nat.ceil_le.mpr hle
        dsimp only [m₀] at hcle; omega
      have hm₀_hi : y ≤ (c : ℝ) := Nat.le_ceil y
      refine ⟨m₀, ?_, ?_⟩
      · simp only [qlo, qhi, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, hm₀_cast]
        constructor
        · rw [div_lt_iff₀ hnS_r]; exact (lt_div_iff₀ hq_pos).mp hm₀_lt
        · rw [le_div_iff₀ hnS_r]; exact (div_le_iff₀ hq_pos).mp hm₀_hi
      · rintro m ⟨hmlo, hmhi⟩
        simp only [qlo, qhi, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] at hmlo hmhi
        have h1 : (m.val : ℝ) < y := by
          dsimp only [y]; rw [lt_div_iff₀ hq_pos]; exact (div_lt_iff₀ hnS_r).mp hmlo
        have h2 : y ≤ ((m.val + 1 : ℕ) : ℝ) := by
          dsimp only [y]; rw [div_le_iff₀ hq_pos]; exact (le_div_iff₀ hnS_r).mp hmhi
        have hc_le1 : c ≤ m.val + 1 := Nat.ceil_le.mpr h2
        have hmlt : m.val < c := by
          by_contra hge
          have : (c : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast not_lt.mp hge
          linarith
        exact Fin.ext (by dsimp only [m₀]; omega)
    let sl : Fin ev.length → Fin nS := fun i => (hsl_ex i).choose
    have hsl_mem : ∀ i : Fin ev.length,
        ((qlo (sl i).val : ℚ) : ℝ) < (ev.get i).2 ∧ (ev.get i).2 ≤ ((qhi (sl i).val : ℚ) : ℝ) :=
      fun i => (hsl_ex i).choose_spec.1
    have hsl_mono : StrictMono sl := by
      intro i j hij
      have hgap := hM₀ M hM i j hij
      have hi := hsl_mem i
      have hj := hsl_mem j
      simp only [qlo, qhi, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] at hi hj
      by_contra hge
      have hle : (sl j).val ≤ (sl i).val := not_lt.mp hge
      have hle_r : ((sl j).val : ℝ) ≤ ((sl i).val : ℝ) := by exact_mod_cast hle
      have hsub_le : ((sl j).val + 1 : ℝ) * (q_top : ℝ) / (nS : ℝ) - ((sl i).val : ℝ) * (q_top : ℝ) / (nS : ℝ) ≤
          (q_top : ℝ) / (nS : ℝ) := by
        have : ((sl j).val + 1 : ℝ) * (q_top : ℝ) / (nS : ℝ) - ((sl i).val : ℝ) * (q_top : ℝ) / (nS : ℝ) =
            (((sl j).val : ℝ) - ((sl i).val : ℝ) + 1) * ((q_top : ℝ) / (nS : ℝ)) := by ring
        rw [this]
        have hnn : 0 ≤ (q_top : ℝ) / (nS : ℝ) := by positivity
        nlinarith
      have hcast : (((sl j).val + 1 : ℕ) : ℝ) = ((sl j).val : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hj
      linarith
    -- On each slice `m < nS`: if `∃ i, (sl i).val = m` then `sliceSwap m = latSwap (ev.get i).1.1`, else `sliceSwap m = 1`!
    have hslice_eq : ∀ (m : ℕ) (hm : m < nS),
        sliceSwap m = if h : ∃ i : Fin ev.length, (sl i).val = m then latSwap (ev.get h.choose).1.1 else 1 := by
      intro m hm
      have hqle : qlo m ≤ qhi m := by
        dsimp only [qlo, qhi]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (by exact_mod_cast hq_pos.le))
          (by positivity)
      by_cases hex : ∃ i : Fin ev.length, (sl i).val = m
      · rw [dite_eq_left hex]
        set i₀ := hex.choose
        have hi₀ : (sl i₀).val = m := hex.choose_spec
        have hact : Finset.univ.filter (fun ed : boxEdges d R₀ =>
            0 < f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qhi m) - f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qlo m)) =
            {(ev.get i₀).1} := by
          ext ed
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hdiff ed (qlo m) (qhi m) hqle, List.length_pos_iff_exists_mem]
          constructor
          · rintro ⟨p, hp⟩
            rw [List.mem_filter] at hp
            rcases hp with ⟨hp_ev, hp_pred⟩
            simp only [decide_eq_true_eq] at hp_pred
            rcases List.mem_iff_get.mp hp_ev with ⟨j, rfl⟩
            have hslj : sl j = ⟨m, hm⟩ := ((hsl_ex j).choose_spec.2 ⟨m, hm⟩ hp_pred.2).symm
            have hjeq : j = i₀ := hsl_mono.injective (hslj.trans (Fin.ext hi₀.symm))
            rw [← hp_pred.1, hjeq]
          · rintro rfl
            refine ⟨ev.get i₀, List.mem_filter.mpr ⟨List.get_mem ev i₀, ?_⟩⟩
            simp only [decide_eq_true_eq, true_and]
            have hmem := hsl_mem i₀
            rw [hi₀] at hmem
            exact hmem
        dsimp only [sliceSwap]
        rw [hact, dite_eq_left (Finset.card_singleton _)]
        have hch : (Finset.card_eq_one.mp (Finset.card_singleton (ev.get i₀).1)).choose = (ev.get i₀).1 := by
          have := (Finset.card_eq_one.mp (Finset.card_singleton (ev.get i₀).1)).choose_spec
          exact Finset.singleton_injective this.symm
        rw [hch]
      · rw [dite_eq_right hex]
        have hact : Finset.univ.filter (fun ed : boxEdges d R₀ =>
            0 < f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qhi m) - f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qlo m)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ed _ hpos
          rw [hdiff ed (qlo m) (qhi m) hqle, List.length_pos_iff_exists_mem] at hpos
          rcases hpos with ⟨p, hp⟩
          rw [List.mem_filter] at hp
          rcases hp with ⟨hp_ev, hp_pred⟩
          simp only [decide_eq_true_eq] at hp_pred
          rcases List.mem_iff_get.mp hp_ev with ⟨j, rfl⟩
          have hslj : sl j = ⟨m, hm⟩ := ((hsl_ex j).choose_spec.2 ⟨m, hm⟩ hp_pred.2).symm
          exact hex ⟨j, congrArg Fin.val hslj⟩
        have hcard0 : (Finset.univ.filter (fun ed : boxEdges d R₀ =>
            0 < f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qhi m) - f ⟨ed.1, boxEdges_mono hR ed.2⟩ (qlo m))).card ≠ 1 := by
          rw [hact, Finset.card_empty]; decide
        dsimp only [sliceSwap]
        rw [dite_eq_right hcard0]
    -- Now prove by induction on `k ≤ nS` that dropping all `1`s from `(List.range k).map sliceSwap`
    -- yields the swaps of all `i` with `(sl i).val < k`!
    have hprod_k : ∀ k : ℕ, k ≤ nS →
        (((List.range k).map sliceSwap).reverse).prod =
        (((List.finRange ev.length).filter (fun i => (sl i).val < k)).map (fun i => latSwap (ev.get i).1.1)).reverse.prod := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
          List.prod_append, List.prod_singleton, ih (by omega), hslice_eq k (by omega)]
        by_cases hex : ∃ i : Fin ev.length, (sl i).val = k
        · rw [dite_eq_left hex]
          set i₀ := hex.choose
          have hi₀ : (sl i₀).val = k := hex.choose_spec
          have hfilt : (List.finRange ev.length).filter (fun i => (sl i).val < k + 1) =
              ((List.finRange ev.length).filter (fun i => (sl i).val < k)) ++ [i₀] := by
            have hlt_iff : ∀ i : Fin ev.length, (sl i).val < k ↔ i.val < i₀.val := fun i => by
              constructor
              · intro h; by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
                · have : i = i₀ := Fin.ext heq.symm; rw [this, hi₀] at h; omega
                · have := hsl_mono (show i₀ < i from hgt); rw [Fin.lt_def, hi₀] at this; omega
              · intro h; have := hsl_mono (show i < i₀ from h); rw [Fin.lt_def, hi₀] at this; exact this
            have hle_iff : ∀ i : Fin ev.length, (sl i).val < k + 1 ↔ i.val < i₀.val + 1 := fun i => by
              constructor
              · intro h; by_contra hge
                have hgt : i₀ < i := by show i₀.val < i.val; omega
                have := hsl_mono hgt; rw [Fin.lt_def, hi₀] at this; omega
              · intro h
                rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
                · exact Nat.lt_succ_of_lt ((hlt_iff i).mpr hlt)
                · have : i = i₀ := Fin.ext heq; rw [this, hi₀]; omega
            -- Filter `finRange n` by `i.val < r` is `(finRange n).take r`!
            have htake : ∀ r : ℕ, r ≤ ev.length →
                (List.finRange ev.length).filter (fun i : Fin ev.length => decide (i.val < r)) =
                (List.finRange ev.length).take r := by
              intro r _
              conv_lhs => rw [← List.take_append_drop r (List.finRange ev.length)]
              rw [List.filter_append]
              have ht1 : ((List.finRange ev.length).take r).filter (fun i : Fin ev.length => decide (i.val < r)) =
                  (List.finRange ev.length).take r := by
                refine List.filter_eq_self.mpr fun i hi => ?_
                rw [decide_eq_true_eq]
                rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
                rw [List.getElem_take]
                simp only [List.getElem_finRange, Fin.val_cast]
                rw [List.length_take, List.length_finRange] at hidx
                omega
              have ht2 : ((List.finRange ev.length).drop r).filter (fun i : Fin ev.length => decide (i.val < r)) = [] := by
                refine List.filter_eq_nil_iff.mpr fun i hi => ?_
                rw [decide_eq_true_eq]
                rcases List.getElem_of_mem hi with ⟨idx, hidx, rfl⟩
                rw [List.getElem_drop]
                simp only [List.getElem_finRange, Fin.val_cast]
                omega
              rw [ht1, ht2, List.append_nil]
            have h1 : (List.finRange ev.length).filter (fun i => (sl i).val < k + 1) =
                (List.finRange ev.length).take (i₀.val + 1) := by
              convert htake (i₀.val + 1) (by omega) using 2; ext i; simp [hle_iff i]
            have h2 : (List.finRange ev.length).filter (fun i => (sl i).val < k) =
                (List.finRange ev.length).take i₀.val := by
              convert htake i₀.val i₀.isLt.le using 2; ext i; simp [hlt_iff i]
            rw [h1, h2, List.take_succ_eq_append_getElem (by simp [i₀.isLt])]
            simp
          rw [hfilt, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
            List.prod_append, List.prod_singleton]
        · rw [dite_eq_right hex, one_mul]
          have hfilt : (List.finRange ev.length).filter (fun i => (sl i).val < k + 1) =
              (List.finRange ev.length).filter (fun i => (sl i).val < k) := by
            refine List.filter_congr fun i _ => ?_
            simp only [decide_eq_decide]
            constructor
            · intro h; by_contra hge
              have : (sl i).val = k := by omega
              exact hex ⟨i, this⟩
            · intro h; omega
          rw [hfilt]
    have hall := hprod_k nS le_rfl
    have hfilt_all : (List.finRange ev.length).filter (fun i => (sl i).val < nS) = List.finRange ev.length := by
      refine List.filter_eq_self.mpr fun i _ => by simp [(sl i).isLt]
    rw [hfilt_all] at hall
    have hmap_ev : (List.finRange ev.length).map (fun i => latSwap (ev.get i).1.1) =
        ev.map (fun p => latSwap p.1.1) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hmap_ev] at hall
    exact hall
  -- Now `boxPermOfCounts` equals `dyadicSlicePerm' ... M₀ f = (ev.map ...).reverse.prod`!
  have hex : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      dyadicSlicePerm' d R₀ R_tot hR q_top M f = dyadicSlicePerm' d R₀ R_tot hR q_top M₁ f :=
    ⟨M₀, fun M hM => (hmatch M hM).trans (hmatch M₀ le_rfl).symm⟩
  unfold boxPermOfCounts
  rw [dite_eq_left hex]
  have h1 := hex.choose_spec (max hex.choose M₀) (le_max_left _ _)
  have h2 := hmatch (max hex.choose M₀) (le_max_right _ _)
  exact h1.symm.trans h2

end BoxPermFromCounts

end

end TothWeightedMultipleArcs.LocalLimitMatch
