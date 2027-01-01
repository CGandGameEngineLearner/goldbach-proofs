import Mathlib
import Conjectures.EdgePublic.TothWeightedMultipleArcs.LocalLimitMatch

/-!
  Step C1 for `TothWeightedMultipleArcs` (`LocalBoxEscape`):
  1. `partTotalWeight_eq_sum_partInd`: rewrites `partTotalWeight` as a site sum over `partInd`.
  2. `endp_eq_shiftLat_boxPerm_of_noBellPath`: single-round locality — if no vertex in `boxVerts d R₀`
     has a length-`L` bell path in `(N w, e w)`, then `endp w (shiftLat z x) = shiftLat z (τ_z x)`
     and `τ_z x ∈ boxVerts d (R + L)` for every `x ∈ boxVerts d R` (`R + L ≤ R₀`).
  3. `partInd_iff_indLocPerm_of_good`: deterministic 5-event equivalence (`NoEscape`, `NoCutHit`,
     `NoMid`, `NoLongSeg`, `NoBigUncut`) between `partInd` and `indLocPerm n₀ a Pt τ_z`.
  4. `partTotalWeight_vs_local_L2_le`: averages `(partTotalWeight - W_loc)^2` over `(z₀, tb)` and
     integrates over `w ∼ ρ`, yielding an explicit upper bound in terms of path escape
     `(2 R₀ + 1)^d * (2 d t_end)^L / L!`, cut-hit `j (n₀ + 1) k / V`, `TorusModel.avg` of `Mid(n₀, m₀)`,
     `∑ segWeight^2`, and `maxUncut`.
-/

namespace TothWeightedMultipleArcs.LocalBoxEscape

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open TothWeightedMultipleArcs.MultiArcBound
open TothWeightedMultipleArcs.OverlapDecay
open TothWeightedMultipleArcs.LocalBoxCoupling
open TothWeightedMultipleArcs.LocalLimitMatch
open TothWeightedMultipleArcs.TimeSplitLaw
open TothWeightedMultipleArcs.TimeSplitRewire
open scoped BigOperators Classical

noncomputable section

/-- Predicate stating that `z`'s shifted `j`-tuple lands in distinct cut segments matching `Pt`. -/
def partInd {d l k j : ℕ} (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (shiftA : X d l → Fin j → X d l) (Pt : FinPart j) (z : X d l) : Prop :=
  ∃ s : Fin Pt.val.card → Fin k, Function.Injective s ∧
    ∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ inArc σ T hT (s b)

lemma partTotalWeight_eq_sum_partInd {d l k j : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T)
    (shiftA : X d l → Fin j → X d l) (w : X d l → ℝ) (Pt : FinPart j) :
    partTotalWeight σ T hT shiftA w Pt =
      ∑ z : X d l, if partInd σ T hT shiftA Pt z then w z else 0 := by
  unfold partTotalWeight partTensor
  have hswap : (∑ s : Fin Pt.val.card → Fin k,
      if Function.Injective s then
        ∑ z : X d l, if ∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ inArc σ T hT (s b) then w z else 0
      else 0) =
      ∑ z : X d l, ∑ s : Fin Pt.val.card → Fin k,
        if Function.Injective s ∧ ∀ b, ∀ i ∈ (partEnum Pt b).val, shiftA z i ∈ inArc σ T hT (s b)
        then w z else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : Function.Injective s
    · rw [ite_eq_left hs]
      refine Finset.sum_congr rfl fun z _ => by simp [hs]
    · rw [ite_eq_right hs]
      symm; refine Finset.sum_eq_zero fun z _ => by simp [hs]
  rw [hswap]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : partInd σ T hT shiftA Pt z
  · rw [ite_eq_left hz]
    rcases hz with ⟨s₀, hs₀_inj, hs₀_mem⟩
    rw [Finset.sum_eq_single s₀]
    · exact ite_eq_left ⟨hs₀_inj, hs₀_mem⟩
    · intro s _ hne
      refine ite_eq_right fun h => hne (funext fun b => ?_)
      obtain ⟨i₀, hi₀⟩ := Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property
      exact inArc_unique σ T hT (h.2 b i₀ hi₀) (hs₀_mem b i₀ hi₀)
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · rw [ite_eq_right hz]
    exact Finset.sum_eq_zero fun s _ => ite_eq_right fun h => hz ⟨s, h⟩

/-- Staying inside an `inArc` when moving forward along `σ` without hitting any cutpoint `T x`. -/
lemma iterate_mem_inArc_of_no_cutHit {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {s : Fin k} {y : X d l}
    (hy : y ∈ inArc σ T hT s) {m : ℕ}
    (hno : ∀ r < m, ∀ x : Fin k, T x ≠ (σ : X d l → X d l)^[r] y) :
    (σ : X d l → X d l)^[m] y ∈ inArc σ T hT s := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    have hcur : (σ : X d l → X d l)^[m] y ∈ inArc σ T hT s :=
      ih (fun r hr => hno r (Nat.lt_succ_of_lt hr))
    rw [Function.iterate_succ_apply']
    rcases Finset.mem_image.mp hcur with ⟨p, hp, hpeq⟩
    rw [Finset.mem_Icc] at hp
    have hplt : p < inLen σ T hT s := by
      rcases lt_or_eq_of_le hp.2 with hlt | rfl
      · exact hlt
      · exfalso
        have hhit := iterate_inLen_eq σ T hT s
        rw [hpeq] at hhit
        exact hno m (Nat.lt_succ_self m) s hhit.symm
    refine Finset.mem_image.mpr ⟨p + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Function.iterate_succ_apply', hpeq]

/-- If a vertex's cycle is cut by some `T x`, then `y` lies in `inArc σ T hT s` for some `s`. -/
lemma exists_mem_inArc_of_cut_cycle {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {y : X d l} {x₀ : Fin k}
    (hcut : T x₀ ∈ cycleFinset σ y) :
    ∃ s : Fin k, y ∈ inArc σ T hT s := by
  -- Every vertex in a cycle containing some `T x₀` is covered by the disjoint union of `inArc`s!
  -- Specifically, walk backward from `y` (or forward from `y` to the first hit on `range T`):
  have hex : ∃ r : ℕ, ∃ s : Fin k, (σ : X d l → X d l)^[r] y = T s := by
    have hyc : y ∈ cycleFinset σ (T x₀) := by
      rw [cycleFinset_eq_of_mem σ hcut]; exact mem_cycleFinset_self σ y
    rcases (mem_cycleFinset_iff_exists_iterate σ y (T x₀)).mp hcut with ⟨r, hr⟩
    exact ⟨r, x₀, hr⟩
  let r₀ := Nat.find hex
  have hr₀_spec := Nat.find_spec hex
  rcases hr₀_spec with ⟨s, hs⟩
  have hr₀_min : ∀ t < r₀, ∀ s' : Fin k, (σ : X d l → X d l)^[t] y ≠ T s' := by
    intro t ht s' hEq
    exact Nat.find_min hex ht ⟨s', hEq⟩
  -- Compare with `inLen σ T hT s`!
  -- Wait: if `r₀ = 0`, then `y = T s = σ^[inLen s] (T (segPerm⁻¹ s)) ∈ inArc s`!
  -- If `r₀ > 0`, walk backward from `T s` by `r₀` steps along `σ` to reach `y`, hitting no cutpoint in between!
  refine ⟨s, ?_⟩
  let L := inLen σ T hT s
  have hL_pos : 0 < L := inLen_pos σ T hT s
  have hT_hit : (σ : X d l → X d l)^[L] (T ((segPerm σ T hT)⁻¹ s)) = T s := iterate_inLen_eq σ T hT s
  have hno_inner : ∀ t : ℕ, 0 < t → t < L → ∀ s' : Fin k,
      (σ : X d l → X d l)^[t] (T ((segPerm σ T hT)⁻¹ s)) ≠ T s' := by
    intro t ht htL s' hEq
    -- `σ^[t] (T (segPerm⁻¹ s))` is in `inArc s` and equals `T s'`, contradicting `inLen` minimality!
    have hmem : (σ : X d l → X d l)^[t] (T ((segPerm σ T hT)⁻¹ s)) ∈ inArc σ T hT s :=
      Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht, htL.le⟩, rfl⟩
    have hTs' : T s' ∈ inArc σ T hT s' :=
      Finset.mem_image.mpr ⟨inLen σ T hT s', Finset.mem_Icc.mpr ⟨inLen_pos σ T hT s', le_rfl⟩,
        iterate_inLen_eq σ T hT s'⟩
    have hss' : s = s' := inArc_unique σ T hT hmem (hEq ▸ hTs')
    subst hss'
    -- Now `σ^[t] (T (segPerm⁻¹ s)) = T s = σ^[L] (T (segPerm⁻¹ s))` with `0 < t < L`:
    -- Wait: `inArc` has size `L`, so `r ↦ σ^[r] (T (segPerm⁻¹ s))` is injective on `Icc 1 L`!
    have hinj : Set.InjOn (fun r => (σ : X d l → X d l)^[r] (T ((segPerm σ T hT)⁻¹ s))) (Finset.Icc 1 L) := by
      have hcard : ((Finset.Icc 1 L).image (fun r => (σ : X d l → X d l)^[r] (T ((segPerm σ T hT)⁻¹ s)))).card =
          (Finset.Icc 1 L).card := by
        rw [Nat.card_Icc]; change (inArc σ T hT s).card = L + 1 - 1
        rw [card_inArc]; omega
      exact Finset.injOn_of_card_image_eq hcard
    have heq_tL : t = L := hinj (Finset.mem_Icc.mpr ⟨ht, htL.le⟩)
      (Finset.mem_Icc.mpr ⟨hL_pos, le_rfl⟩) (hEq.trans hT_hit.symm)
    omega
  have hr₀_lt_L : r₀ < L := by
    by_contra hge
    have hle : L ≤ r₀ := not_lt.mp hge
    have hprev : (σ : X d l → X d l)^[r₀ - L] y = T ((segPerm σ T hT)⁻¹ s) := by
      apply σ.injective.iterate L
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hs, hT_hit]
    exact hr₀_min (r₀ - L) (by omega) ((segPerm σ T hT)⁻¹ s) hprev
  refine Finset.mem_image.mpr ⟨L - r₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  apply σ.injective.iterate r₀
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hr₀_lt_L.le, hT_hit, hs]

/-- Nearest-neighbor step on `LatV d`: `latSwap e x` moves at most 1 in `ℓ_∞`. -/
lemma latSwap_mem_boxVerts_succ {d R : ℕ} {e : LatE d} {x : LatV d}
    (hx : x ∈ boxVerts d R) : latSwap e x ∈ boxVerts d (R + 1) := by
  rw [mem_boxVerts_iff] at hx ⊢
  dsimp only [latSwap]
  by_cases h1 : x = e.1
  · rw [h1, Equiv.swap_apply_left]; intro c; dsimp only [latTip]; have := hx c; rw [h1] at this; split_ifs <;> omega
  · by_cases h2 : x = latTip e
    · rw [h2, Equiv.swap_apply_right]; intro c
      have hxc := hx c; rw [h2] at hxc; dsimp only [latTip] at hxc; split_ifs at hxc <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; intro c; have := hx c; omega

/-- Every torus edge touching `shiftLat z x` for `x ∈ boxVerts d R` (with `2*(R+2)+1 ≤ l+2`)
is `shiftEdge z ed` for a unique `ed ∈ boxEdges d (R + 1)`. -/
lemma exists_boxEdge_of_torTouches {d l R : ℕ} (hR : 2 * (R + 1) + 1 ≤ l + 2)
    (z : X d l) {x : LatV d} (hx : x ∈ boxVerts d R) {edT : E d l}
    (ht : torTouches edT (shiftLat z x)) :
    ∃ ed ∈ boxEdges d (R + 1), shiftEdge z ed = edT := by
  rcases ht with h1 | h2
  · refine ⟨(x, edT.2), Finset.mem_product.mpr ⟨boxVerts_mono (Nat.le_succ R) hx, Finset.mem_univ _⟩, ?_⟩
    exact Prod.ext h1 rfl
  · let y : LatV d := fun c => x c - (if c = edT.2 then 1 else 0)
    have hy : y ∈ boxVerts d (R + 1) := by
      rw [mem_boxVerts_iff] at hx ⊢
      intro c; dsimp only [y]; have := hx c; split_ifs <;> omega
    refine ⟨(y, edT.2), Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, Prod.ext ?_ rfl⟩
    funext c
    dsimp only [shiftEdge, shiftLat, y]
    have hc := congrFun h2 c
    dsimp only [shiftLat] at hc
    split_ifs at hc ⊢ with hce
    · push_cast; linear_combination hc
    · simp only [sub_zero, add_zero] at hc ⊢; exact hc

/-- Single-round locality: if `shiftLat z x` (`x ∈ boxVerts d R`, `R + L ≤ R₀`) has no length-`L`
bell path in `(n, f)`, then applying the full torus word `(f 0) .. (f (n-1))` to `shiftLat z x`
agrees with applying ONLY the `boxEdges d R₀` swaps to `x`, and lands in `boxVerts d (R + L)`. -/
lemma wordPerm_eq_shiftLat_boxPerm_of_noBellPath {d l R L R₀ : ℕ}
    (hRL : R + L ≤ R₀) (hfit : 2 * (R₀ + 1) + 1 ≤ l + 2)
    (z : X d l) {x : LatV d} (hx : x ∈ boxVerts d R)
    (n : ℕ) (f : Fin n → E d l) (hno : ¬ hasBellPath (shiftLat z x) L f) :
    let fullPerm : Equiv.Perm (X d l) :=
      ((List.finRange n).map (fun i => step d l (f i))).reverse.prod
    let boxList : List (LatE d) :=
      ((List.finRange n).filterMap (fun i =>
        if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = f i then some h.choose else none))
    let boxPerm : Equiv.Perm (LatV d) := (boxList.map latSwap).reverse.prod
    fullPerm (shiftLat z x) = shiftLat z (boxPerm x) ∧ boxPerm x ∈ boxVerts d (R + L) := by
  intro fullPerm boxList boxPerm
  -- Track the trajectory along prefixes `k ≤ n`:
  let prefFull (k : ℕ) : Equiv.Perm (X d l) :=
    (((List.finRange n).take k).map (fun i => step d l (f i))).reverse.prod
  let prefBoxList (k : ℕ) : List (LatE d) :=
    ((List.finRange n).take k).filterMap (fun i =>
      if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = f i then some h.choose else none)
  let prefBox (k : ℕ) : Equiv.Perm (LatV d) := ((prefBoxList k).map latSwap).reverse.prod
  let activeSet (k : ℕ) : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => i.val < k ∧ torTouches (f i) (prefFull i.val (shiftLat z x)))
  -- First, prove `(activeSet k).card < L` for every `k ≤ n` (otherwise construct a length-`L` bell path!):
  have hact_lt : ∀ k ≤ n, (activeSet k).card < L := by
    intro k _
    by_contra hge
    have hL_le : L ≤ (activeSet k).card := not_lt.mp hge
    let emb : Fin (activeSet k).card ↪o Fin n := (activeSet k).orderEmbOfFin rfl
    let idx : Fin L → Fin n := fun r => emb ⟨r.val, lt_of_lt_of_le r.isLt hL_le⟩
    have hmono : StrictMono idx := fun r₁ r₂ hr => emb.strictMono (by show r₁.val < r₂.val; exact hr)
    -- Between `idx r` and `idx (r+1)`, no intermediate step touches the vertex, so `prefFull` stays constant!
    have hstay : ∀ {a b : ℕ}, a ≤ b → b ≤ n →
        (∀ i : Fin n, a ≤ i.val → i.val < b → ¬ torTouches (f i) (prefFull i.val (shiftLat z x))) →
        prefFull b (shiftLat z x) = prefFull a (shiftLat z x) := by
      intro a b hab hbn hnt
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; rfl
      | succ b ih =>
        by_cases hba : a ≤ b
        · have hprev := ih hba (by omega) (fun i h1 h2 => hnt i h1 (Nat.lt_succ_of_lt h2))
          have hstep : prefFull (b + 1) = step d l (f ⟨b, hbn⟩) * prefFull b := by
            dsimp only [prefFull]
            rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.map_singleton,
              List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]
            simp
          rw [hstep, Equiv.Perm.mul_apply]
          have hntb := hnt ⟨b, hbn⟩ hba (Nat.lt_succ_self b)
          have hfix : step d l (f ⟨b, hbn⟩) (prefFull b (shiftLat z x)) = prefFull b (shiftLat z x) := by
            dsimp only [step]
            have hne1 : prefFull b (shiftLat z x) ≠ (f ⟨b, hbn⟩).1 := fun h => hntb (Or.inl h)
            have hne2 : prefFull b (shiftLat z x) ≠ fun c => (f ⟨b, hbn⟩).1 c + (if c = (f ⟨b, hbn⟩).2 then 1 else 0) :=
              fun h => hntb (Or.inr h)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          rw [hfix, hprev]
        · have : b + 1 = a := by omega
          rw [this]
    -- Define `pos : Fin (L + 1) → X d l` by `pos 0 = shiftLat z x`, `pos (r+1) = prefFull ((idx r).val + 1) (shiftLat z x)`!
    let pos : Fin (L + 1) → X d l := fun r =>
      if hr : r.val = 0 then shiftLat z x
      else prefFull ((idx ⟨r.val - 1, by omega⟩).val + 1) (shiftLat z x)
    have hpos_eq : ∀ r : Fin L, pos r.castSucc = prefFull (idx r).val (shiftLat z x) := by
      intro r
      have hidx_mem : idx r ∈ activeSet k := (activeSet k).orderEmbOfFin_mem rfl _
      have hidx_lt_k : (idx r).val < k := (Finset.mem_filter.mp hidx_mem).2.1
      by_cases hr0 : r.val = 0
      · dsimp only [pos, Fin.val_castSucc]; rw [dite_eq_left hr0]
        symm
        refine (hstay (Nat.zero_le _) (idx r).isLt.le fun i _ hilt => ?_).trans rfl
        intro ht
        have himem : i ∈ activeSet k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ht⟩
        have hrange := (activeSet k).range_orderEmbOfFin rfl
        have hi_img : i ∈ Set.range emb := by rw [hrange]; exact himem
        rcases Set.mem_range.mp hi_img with ⟨j, rfl⟩
        have hle : idx r ≤ emb j := by
          dsimp only [idx]; exact emb.monotone (by show r.val ≤ j.val; omega)
        exact not_lt.mpr hle hilt
      · dsimp only [pos, Fin.val_castSucc]; rw [dite_eq_right hr0]
        symm
        have hprev_lt : (idx ⟨r.val - 1, by omega⟩).val + 1 ≤ (idx r).val :=
          hmono (by show r.val - 1 < r.val; omega)
        refine hstay hprev_lt (idx r).isLt.le fun i h1 h2 ht => ?_
        have himem : i ∈ activeSet k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ht⟩
        have hi_img : i ∈ Set.range emb := by rw [(activeSet k).range_orderEmbOfFin rfl]; exact himem
        rcases Set.mem_range.mp hi_img with ⟨j, rfl⟩
        have hj1 : r.val - 1 < j.val := by
          have : emb ⟨r.val - 1, by omega⟩ < emb j := h1
          exact emb.lt_iff_lt.mp this
        have hj2 : j.val < r.val := by
          have : emb j < emb ⟨r.val, lt_of_lt_of_le r.isLt hL_le⟩ := h2
          exact emb.lt_iff_lt.mp this
        omega
    apply hno
    refine ⟨idx, pos, hmono, by simp [pos], fun r => ?_⟩
    have hidx_mem : idx r ∈ activeSet k := (activeSet k).orderEmbOfFin_mem rfl _
    have htouch : torTouches (f (idx r)) (prefFull (idx r).val (shiftLat z x)) :=
      (Finset.mem_filter.mp hidx_mem).2.2
    rw [hpos_eq r]
    refine ⟨htouch, ?_⟩
    dsimp only [pos, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero r.val)]
    have hstep : prefFull ((idx r).val + 1) = step d l (f (idx r)) * prefFull (idx r).val := by
      dsimp only [prefFull]
      rw [List.take_succ_eq_append_getElem (by simp), List.map_append, List.map_singleton,
        List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]
      simp
    have hfin : (⟨r.val + 1 - 1, by omega⟩ : Fin L) = r := Fin.ext (by simp)
    rw [hfin, hstep, Equiv.Perm.mul_apply]
  -- Now prove by induction on `k ≤ n` that `prefFull k (shiftLat z x) = shiftLat z (prefBox k x)`
  -- and `prefBox k x ∈ boxVerts d (R + (activeSet k).card)`!
  have hind : ∀ k ≤ n, prefFull k (shiftLat z x) = shiftLat z (prefBox k x) ∧
      prefBox k x ∈ boxVerts d (R + (activeSet k).card) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : activeSet 0 = ∅ := by ext i; simp [activeSet]
      rw [h0, Finset.card_empty, add_zero]
      simpa [prefFull, prefBox, prefBoxList] using hx
    | succ k ih =>
      intro hkn
      obtain ⟨hprev_eq, hprev_box⟩ := ih (by omega)
      have hact_k_lt : (activeSet k).card < L := hact_lt k (by omega)
      have hstep_full : prefFull (k + 1) = step d l (f ⟨k, hkn⟩) * prefFull k := by
        dsimp only [prefFull]
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]
        simp
      have hlist_step : prefBoxList (k + 1) = prefBoxList k ++
          if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = f ⟨k, hkn⟩ then [h.choose] else [] := by
        dsimp only [prefBoxList]
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.filterMap_append]
        simp only [List.getElem_finRange, Fin.cast_mk, List.filterMap_cons, List.filterMap_nil]
        by_cases h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = f ⟨k, hkn⟩
        · rw [dite_eq_left h, dite_eq_left h]
        · rw [dite_eq_right h, dite_eq_right h]
      have hprev_in_R0 : prefBox k x ∈ boxVerts d (R₀ - 1) :=
        boxVerts_mono (by omega) hprev_box
      by_cases ht : torTouches (f ⟨k, hkn⟩) (prefFull k (shiftLat z x))
      · -- Active step: `f ⟨k, hkn⟩` touches `shiftLat z (prefBox k x)`, so it MUST belong to `boxEdges d R₀`!
        have ht' : torTouches (f ⟨k, hkn⟩) (shiftLat z (prefBox k x)) := hprev_eq ▸ ht
        obtain ⟨ed₀, hed₀_mem, hed₀_eq⟩ := exists_boxEdge_of_torTouches (R := R₀ - 1)
          (by omega) z hprev_in_R0 ht'
        have hed₀_R0 : ed₀ ∈ boxEdges d R₀ := boxEdges_mono (by omega) hed₀_mem
        have hex : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = f ⟨k, hkn⟩ := ⟨ed₀, hed₀_R0, hed₀_eq⟩
        have hch_mem : hex.choose ∈ boxEdges d R₀ := hex.choose_spec.1
        have hch_eq : shiftEdge z hex.choose = f ⟨k, hkn⟩ := hex.choose_spec.2
        have hbox_step : prefBox (k + 1) = latSwap hex.choose * prefBox k := by
          dsimp only [prefBox]
          rw [hlist_step, dite_eq_left hex, List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]
        have hact_succ : activeSet (k + 1) = insert ⟨k, hkn⟩ (activeSet k) := by
          ext i
          simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hilt, hit⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
            · exact Or.inr ⟨hlt, hit⟩
            · left; exact Fin.ext heq
          · rintro (rfl | ⟨hlt, hit⟩)
            · exact ⟨Nat.lt_succ_self k, ht⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hit⟩
        have hnot_in : (⟨k, hkn⟩ : Fin n) ∉ activeSet k := by
          simp [activeSet]
        rw [hact_succ, Finset.card_insert_of_notMem hnot_in, hstep_full, hbox_step,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hprev_eq]
        refine ⟨?_, ?_⟩
        · have hst := step_shiftEdge_apply hfit z hch_mem (boxVerts_mono (by omega) hprev_box)
          rw [hch_eq] at hst; exact hst
        · rw [← add_assoc]
          exact latSwap_mem_boxVerts_succ hprev_box
      · -- Inactive step: `f ⟨k, hkn⟩` does NOT touch `shiftLat z (prefBox k x)`, so BOTH `step` and `latSwap` fix it!
        have hact_eq : activeSet (k + 1) = activeSet k := by
          ext i
          simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hilt, hit⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
            · exact ⟨hlt, hit⟩
            · exfalso
              have hi : i = ⟨k, hkn⟩ := Fin.ext heq
              rw [hi] at hit; exact ht hit
          · rintro ⟨hlt, hit⟩; exact ⟨Nat.lt_succ_of_lt hlt, hit⟩
        have hfix_full : step d l (f ⟨k, hkn⟩) (prefFull k (shiftLat z x)) = prefFull k (shiftLat z x) := by
          dsimp only [step]
          exact Equiv.swap_apply_of_ne_of_ne (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h))
        rw [hact_eq, hstep_full, Equiv.Perm.mul_apply, hfix_full, hprev_eq]
        by_cases hex : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = f ⟨k, hkn⟩
        · have hch_mem : hex.choose ∈ boxEdges d R₀ := hex.choose_spec.1
          have hch_eq : shiftEdge z hex.choose = f ⟨k, hkn⟩ := hex.choose_spec.2
          have hbox_step : prefBox (k + 1) = latSwap hex.choose * prefBox k := by
            dsimp only [prefBox]
            rw [hlist_step, dite_eq_left hex, List.map_append, List.map_singleton,
              List.reverse_append, List.reverse_singleton, List.prod_append, List.prod_singleton]
          have hfix_box : latSwap hex.choose (prefBox k x) = prefBox k x := by
            have h1 := step_shiftEdge_apply hfit z hch_mem (boxVerts_mono (by omega) hprev_box)
            rw [hch_eq, ← hprev_eq, hfix_full, hprev_eq] at h1
            have hinj := shiftLat_injOn_boxVerts (R := R₀ + 1) hfit z
            exact (hinj (boxVerts_mono (by omega) hprev_box)
              (latSwap_mem_boxVerts_succ (boxVerts_mono (by omega) hprev_box)) h1).symm
          rw [hbox_step, Equiv.Perm.mul_apply, hfix_box]
          exact ⟨rfl, hprev_box⟩
        · have hbox_eq : prefBox (k + 1) = prefBox k := by
            dsimp only [prefBox]
            rw [hlist_step, dite_eq_right hex, List.append_nil]
          rw [hbox_eq]
          exact ⟨rfl, hprev_box⟩
  obtain ⟨hfin_eq, hfin_box⟩ := hind n le_rfl
  have htake_all : (List.finRange n).take n = List.finRange n := by simp
  have hfp : prefFull n = fullPerm := by dsimp only [prefFull, fullPerm]; rw [htake_all]
  have hbp : prefBox n = boxPerm := by dsimp only [prefBox, prefBoxList, boxPerm, boxList]; rw [htake_all]
  rw [hfp, hbp] at hfin_eq
  rw [hbp] at hfin_box
  exact ⟨hfin_eq, boxVerts_mono (by have := hact_lt n le_rfl; omega) hfin_box⟩

/-- Connect `boxPermOfCounts` of `(Φ z w)` to the `boxEdges d R₀`-filtered word product of `(N w, e w)`. -/
lemma boxPermOfCounts_rho_eq_filterMap {d l R₀ R_tot : ℕ} (hR : R₀ ≤ R_tot)
    (hfit : 2 * R₀ + 1 ≤ l + 2) {t_end : ℝ} {q_top : ℚ}
    (hq_pos : (0 : ℝ) < (q_top : ℝ)) (ht_le : t_end ≤ (q_top : ℝ))
    (z : X d l) (Nw : ℕ) (ew : ℕ → E d l) (tw : ℕ → ℝ)
    (hOrd : ∀ k, k < Nw → 0 < tw k ∧ tw k ≤ t_end ∧ ∀ j, j < k → tw j < tw k) :
    let Φ_z : boxEdges d R_tot → ℚ → ℕ := fun ed q =>
      ((Finset.range Nw).filter (fun k => ew k = shiftEdge z ed.1 ∧ tw k ∈ Set.Ioc 0 (q : ℝ))).card
    let boxList : List (LatE d) :=
      (List.finRange Nw).filterMap (fun i =>
        if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew i.val then some h.choose else none)
    boxPermOfCounts d R₀ R_tot hR q_top Φ_z = (boxList.map latSwap).reverse.prod := by
  intro Φ_z boxList
  let ev : List (boxEdges d R₀ × ℝ) :=
    (List.finRange Nw).filterMap (fun i =>
      if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew i.val then
        some (⟨h.choose, h.choose_spec.1⟩, tw i.val)
      else none)
  have hev_rng : ∀ p ∈ ev, 0 < p.2 ∧ p.2 ≤ (q_top : ℝ) := by
    intro p hp
    rcases List.mem_filterMap.mp hp with ⟨i, _, hi⟩
    by_cases h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew i.val
    · rw [dite_eq_left h] at hi
      injection hi with hEq; rw [← hEq]
      exact ⟨(hOrd i.val i.isLt).1, le_trans (hOrd i.val i.isLt).2.1 ht_le⟩
    · rw [dite_eq_right h] at hi; cases hi
  have hev_ord : ev.Pairwise (fun p₁ p₂ => p₁.2 < p₂.2) := by
    have hfin := List.pairwise_lt_finRange Nw
    clear hev_rng
    have hgen : ∀ L : List (Fin Nw), L.Pairwise (· < ·) →
        (L.filterMap (fun i =>
          if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew i.val then
            some ((⟨h.choose, h.choose_spec.1⟩ : boxEdges d R₀), tw i.val)
          else none)).Pairwise (fun p₁ p₂ => p₁.2 < p₂.2) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.pairwise_cons] at hL
        simp only [List.filterMap_cons]
        by_cases h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew a.val
        · rw [dite_eq_left h]
          simp only [List.pairwise_cons]
          refine ⟨fun b hb => ?_, ih hL.2⟩
          rcases List.mem_filterMap.mp hb with ⟨c, hc, hce⟩
          by_cases hc' : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew c.val
          · rw [dite_eq_left hc'] at hce
            injection hce with hEq; rw [← hEq]
            exact (hOrd c.val c.isLt).2.2 a.val (hL.1 c hc)
          · rw [dite_eq_right hc'] at hce; cases hce
        · rw [dite_eq_right h]
          exact ih hL.2
    exact hgen (List.finRange Nw) hfin
  have hf_eq : ∀ (ed : boxEdges d R₀) (q : ℚ),
      Φ_z ⟨ed.1, boxEdges_mono hR ed.2⟩ q =
      (ev.filter (fun p => p.1 = ed ∧ p.2 ≤ (q : ℝ))).length := by
    intro ed q
    dsimp only [Φ_z]
    -- Biject filtered `Finset.range Nw` with filtered `ev`:
    have hlen : (ev.filter (fun p => p.1 = ed ∧ p.2 ≤ (q : ℝ))).length =
        ((List.finRange Nw).filter (fun i => decide (ew i.val = shiftEdge z ed.1 ∧ tw i.val ≤ (q : ℝ)))).length := by
      dsimp only [ev]
      have hgen : ∀ L : List (Fin Nw),
          ((L.filterMap (fun i =>
            if h : ∃ ed' ∈ boxEdges d R₀, shiftEdge z ed' = ew i.val then
              some ((⟨h.choose, h.choose_spec.1⟩ : boxEdges d R₀), tw i.val)
            else none)).filter (fun p => decide (p.1 = ed ∧ p.2 ≤ (q : ℝ)))).length =
          (L.filter (fun i => decide (ew i.val = shiftEdge z ed.1 ∧ tw i.val ≤ (q : ℝ)))).length := by
        intro L
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases h : ∃ ed' ∈ boxEdges d R₀, shiftEdge z ed' = ew a.val
          · rw [dite_eq_left h]
            dsimp only
            simp only [List.filter_cons]
            have heq_iff : ((⟨h.choose, h.choose_spec.1⟩ : boxEdges d R₀) = ed) ↔ ew a.val = shiftEdge z ed.1 := by
              constructor
              · intro h1; have hv : h.choose = ed.1 := congrArg Subtype.val h1
                rw [← h.choose_spec.2, hv]
              · intro h1; apply Subtype.ext
                exact shiftEdge_injOn_boxEdges hfit z h.choose_spec.1 ed.2 (h.choose_spec.2.trans h1)
            by_cases hp : ew a.val = shiftEdge z ed.1 ∧ tw a.val ≤ (q : ℝ)
            · have hp' : (⟨h.choose, h.choose_spec.1⟩ : boxEdges d R₀) = ed ∧ tw a.val ≤ (q : ℝ) :=
                ⟨heq_iff.mpr hp.1, hp.2⟩
              rw [decide_eq_true hp, decide_eq_true hp']
              simp only [↓reduceIte, List.length_cons, ih]
            · have hp' : ¬ ((⟨h.choose, h.choose_spec.1⟩ : boxEdges d R₀) = ed ∧ tw a.val ≤ (q : ℝ)) :=
                fun h1 => hp ⟨heq_iff.mp h1.1, h1.2⟩
              rw [decide_eq_false hp, decide_eq_false hp']
              simp only [Bool.false_eq_true, ↓reduceIte, ih]
          · rw [dite_eq_right h]
            dsimp only
            have hne : ¬ (ew a.val = shiftEdge z ed.1 ∧ tw a.val ≤ (q : ℝ)) :=
              fun h1 => h ⟨ed.1, ed.2, h1.1.symm⟩
            rw [decide_eq_false hne]
            simp only [Bool.false_eq_true, ↓reduceIte, ih]
      exact hgen (List.finRange Nw)
    rw [hlen]
    have hcard : ((Finset.range Nw).filter (fun k => ew k = shiftEdge z ed.1 ∧ tw k ∈ Set.Ioc 0 (q : ℝ))).card =
        ((Finset.univ : Finset (Fin Nw)).filter (fun i => ew i.val = shiftEdge z ed.1 ∧ tw i.val ≤ (q : ℝ))).card := by
      refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
        (fun k hk => by
          rcases Finset.mem_filter.mp hk with ⟨_, hke, _, hkq⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke, hkq⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun i hi => by
          rcases Finset.mem_filter.mp hi with ⟨_, hie, hiq⟩
          exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hie, (hOrd i.val i.isLt).1, hiq⟩,
            Fin.ext rfl⟩)
    rw [hcard]
    have hlist_card : ∀ (p : Fin Nw → Prop) [DecidablePred p],
        ((Finset.univ : Finset (Fin Nw)).filter p).card =
        ((List.finRange Nw).filter (fun i => decide (p i))).length := by
      intro p _
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange Nw).filter _)]
      congr 1; ext i; simp
    exact hlist_card _
  rw [boxPermOfCounts_eq_of_sorted_events hR hq_pos ev hev_rng hev_ord Φ_z hf_eq]
  congr 2
  dsimp only [ev, boxList]
  have hmap_fm : ∀ L : List (Fin Nw),
      (L.filterMap (fun i =>
        if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew i.val then
          some ((⟨h.choose, h.choose_spec.1⟩ : boxEdges d R₀), tw i.val)
        else none)).map (fun p => latSwap p.1.1) =
      (L.filterMap (fun i =>
        if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew i.val then some h.choose else none)).map latSwap := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.filterMap_cons]
      by_cases h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = ew a.val
      · rw [dite_eq_left h, dite_eq_left h]; dsimp only; rw [List.map_cons, List.map_cons, ih]
      · rw [dite_eq_right h, dite_eq_right h]; dsimp only; exact ih
  exact hmap_fm (List.finRange Nw)

/-- Deterministic 5-event equivalence between `partInd` and `indLocPerm n₀ a Pt τ_z`! -/
lemma partInd_iff_indLocPerm_of_good {d l k j R_a n₀ L R₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hL : 1 ≤ L) (hR₀ : R_a + (n₀ + 1) * L ≤ R₀)
    (hfit : 2 * (R₀ + 1) + 1 ≤ l + 2)
    (a : Fin j → LatV d) (ha_inj : Function.Injective a) (ha_box : ∀ i, a i ∈ boxVerts d R_a)
    (Pt : FinPart j) (z : X d l)
    (T : Fin k → X d l) (hT : Function.Injective T)
    (n : ℕ) (f : Fin n → E d l) (m₀ : ℕ)
    (hNoEscape : ∀ v ∈ boxVerts d R₀, ¬ hasBellPath (shiftLat z v) L f)
    (hNoCutHit : ∀ i : Fin j, ∀ m ≤ n₀, ∀ x : Fin k,
      T x ≠ ((((List.finRange n).map (fun r => step d l (f r))).reverse.prod : Equiv.Perm (X d l)) : X d l → X d l)^[m]
        (shiftLat z (a i)))
    (hNoMid : ∀ i₁ i₂ : Fin j,
      ¬ (∃ r : ℕ, n₀ ≤ r ∧ r ≤ m₀ ∧
          ((((List.finRange n).map (fun r => step d l (f r))).reverse.prod : Equiv.Perm (X d l)) : X d l → X d l)^[r]
            (shiftLat z (a i₁)) = shiftLat z (a i₂) ∧
          ∀ t : ℕ, 0 < t → t < r →
            ((((List.finRange n).map (fun r => step d l (f r))).reverse.prod : Equiv.Perm (X d l)) : X d l → X d l)^[t]
              (shiftLat z (a i₁)) ≠ shiftLat z (a i₂)))
    (hNoLongSeg : ¬ ∃ x : Fin k,
      m₀ < inLen (((List.finRange n).map (fun r => step d l (f r))).reverse.prod) T hT x)
    (hNoBigUncut : ¬ ((m₀ : ℝ) / (V d l : ℝ) <
      maxUncut (((List.finRange n).map (fun r => step d l (f r))).reverse.prod) T)) :
    let σ : Equiv.Perm (X d l) := ((List.finRange n).map (fun r => step d l (f r))).reverse.prod
    let boxList : List (LatE d) :=
      (List.finRange n).filterMap (fun i =>
        if h : ∃ ed ∈ boxEdges d R₀, shiftEdge z ed = f i then some h.choose else none)
    let τ_z : Equiv.Perm (LatV d) := (boxList.map latSwap).reverse.prod
    partInd σ T hT (fun z' i => shiftLat z' (a i)) Pt z ↔ indLocPerm n₀ a Pt τ_z := by
  intro σ boxList τ_z
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  -- Iterate locality for `m ≤ n₀ + 1`:
  have hiter : ∀ (i : Fin j) (m : ℕ), m ≤ n₀ + 1 →
      (σ : X d l → X d l)^[m] (shiftLat z (a i)) = shiftLat z ((τ_z : LatV d → LatV d)^[m] (a i)) ∧
      (τ_z : LatV d → LatV d)^[m] (a i) ∈ boxVerts d (R_a + m * L) := by
    intro i m
    induction m with
    | zero => intro _; exact ⟨rfl, by simpa using ha_box i⟩
    | succ m ih =>
      intro hm
      obtain ⟨hprev_eq, hprev_box⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev_eq]
      have hRL : R_a + m * L + L ≤ R₀ := by
        have h1 : (m + 1) * L ≤ (n₀ + 1) * L := Nat.mul_le_mul_right L hm
        linarith
      have hno_v : ¬ hasBellPath (shiftLat z ((τ_z : LatV d → LatV d)^[m] (a i))) L f :=
        hNoEscape _ (boxVerts_mono (by omega) hprev_box)
      have hloc := wordPerm_eq_shiftLat_boxPerm_of_noBellPath hRL hfit z hprev_box n f hno_v
      refine ⟨hloc.1, ?_⟩
      have hmul : R_a + (m + 1) * L = R_a + m * L + L := by ring
      rw [hmul]
      exact hloc.2
  have hinj_box := shiftLat_injOn_boxVerts (R := R₀) (by omega) z
  -- Helper: if `shiftLat z (a i₁)` and `shiftLat z (a i₂)` lie in the SAME `inArc`, then they are
  -- within `≤ n₀` steps under `τ_z`!
  have hsame_arc_short : ∀ {i₁ i₂ : Fin j} {s : Fin k},
      shiftLat z (a i₁) ∈ inArc σ T hT s → shiftLat z (a i₂) ∈ inArc σ T hT s →
      (∃ m ≤ n₀, (τ_z : LatV d → LatV d)^[m] (a i₁) = a i₂) ∨
      (∃ m ≤ n₀, (τ_z : LatV d → LatV d)^[m] (a i₂) = a i₁) := by
    intro i₁ i₂ s h1 h2
    by_cases heq : i₁ = i₂
    · subst heq; exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
    · have hne : shiftLat z (a i₁) ≠ shiftLat z (a i₂) := fun h =>
        heq (ha_inj (hinj_box (boxVerts_mono (by omega) (ha_box i₁)) (boxVerts_mono (by omega) (ha_box i₂)) h))
      have hinL : inLen σ T hT s ≤ m₀ := by
        by_contra hgt; exact hNoLongSeg ⟨s, not_le.mp hgt⟩
      rcases exists_firstHit_of_same_inArc σ T hT h1 h2 hne with
        ⟨r, hr1, hrC, hreq, hrmin⟩ | ⟨r, hr1, hrC, hreq, hrmin⟩
      · rw [card_inArc] at hrC
        have hr_lt : r < n₀ := by
          by_contra hge
          exact hNoMid i₁ i₂ ⟨r, not_lt.mp hge, by omega, hreq, hrmin⟩
        have hloc := hiter i₁ r (by omega)
        rw [hloc.1] at hreq
        have hτeq : (τ_z : LatV d → LatV d)^[r] (a i₁) = a i₂ :=
          hinj_box (boxVerts_mono (by nlinarith) hloc.2) (boxVerts_mono (by omega) (ha_box i₂)) hreq
        exact Or.inl ⟨r, hr_lt.le, hτeq⟩
      · rw [card_inArc] at hrC
        have hr_lt : r < n₀ := by
          by_contra hge
          exact hNoMid i₂ i₁ ⟨r, not_lt.mp hge, by omega, hreq, hrmin⟩
        have hloc := hiter i₂ r (by omega)
        rw [hloc.1] at hreq
        have hτeq : (τ_z : LatV d → LatV d)^[r] (a i₂) = a i₁ :=
          hinj_box (boxVerts_mono (by nlinarith) hloc.2) (boxVerts_mono (by omega) (ha_box i₁)) hreq
        exact Or.inr ⟨r, hr_lt.le, hτeq⟩
  constructor
  · -- Direction (⇒): `partInd → indLocPerm`
    rintro ⟨s, hs_inj, hs_mem⟩
    constructor
    · -- No short cycle `1 ≤ m ≤ n₀` on any `a i`:
      intro i m hm1 hmn hcyc
      have hloc := hiter i m (by omega)
      have hσ_cyc : (σ : X d l → X d l)^[m] (shiftLat z (a i)) = shiftLat z (a i) := by
        rw [hloc.1, hcyc]
      obtain ⟨B, ⟨hB, hiB⟩, _⟩ := Pt.property.2 i
      let b := (partEnum Pt).symm ⟨B, hB⟩
      have hBeq : (partEnum Pt b).val = B := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B, hB⟩)
      have hmem_arc : shiftLat z (a i) ∈ inArc σ T hT (s b) := hs_mem b i (hBeq.symm ▸ hiB)
      -- Since `shiftLat z (a i) ∈ inArc (s b)`, `T (s b)` lies in `cycleFinset σ (shiftLat z (a i))`!
      rcases Finset.mem_image.mp hmem_arc with ⟨p, hp, hpeq⟩
      have hTsb_cyc : T (s b) ∈ cycleFinset σ (shiftLat z (a i)) := by
        rw [Finset.mem_Icc] at hp
        have hreach : (σ : X d l → X d l)^[inLen σ T hT (s b) - p] (shiftLat z (a i)) = T (s b) := by
          rw [← hpeq, ← Function.iterate_add_apply, Nat.sub_add_cancel hp.2, iterate_inLen_eq]
        exact (mem_cycleFinset_iff_exists_iterate σ _ _).mpr ⟨_, hreach⟩
      rcases (mem_cycleFinset_iff_exists_iterate σ _ _).mp hTsb_cyc with ⟨q, hq⟩
      -- Reduce `q` modulo `m` (since `σ^[m]` fixes `shiftLat z (a i)`):
      have hmod : ∀ q' : ℕ, (σ : X d l → X d l)^[q'] (shiftLat z (a i)) =
          (σ : X d l → X d l)^[Nat.mod q' m] (shiftLat z (a i)) := by
        intro q'
        have hdiv : q' = m * (q' / m) + Nat.mod q' m := (Nat.div_add_mod q' m).symm
        conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
        have hmul : ∀ c : ℕ, (σ : X d l → X d l)^[m * c] (shiftLat z (a i)) = shiftLat z (a i) := by
          intro c; induction c with
          | zero => rfl
          | succ c ihc => rw [Nat.mul_succ, Function.iterate_add_apply, hσ_cyc, ihc]
        rw [hmul]
      rw [hmod q] at hq
      exact hNoCutHit i (Nat.mod q m) (le_trans (Nat.mod_lt q (by omega)).le hmn) (s b) hq.symm
    · -- Block equivalence:
      intro i₁ i₂
      constructor
      · rintro ⟨B, hB, hi₁, hi₂⟩
        let b := (partEnum Pt).symm ⟨B, hB⟩
        have hBeq : (partEnum Pt b).val = B := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B, hB⟩)
        exact hsame_arc_short (hs_mem b i₁ (hBeq.symm ▸ hi₁)) (hs_mem b i₂ (hBeq.symm ▸ hi₂))
      · rintro (⟨m, hm, heq⟩ | ⟨m, hm, heq⟩)
        · obtain ⟨B₁, ⟨hB₁, hi₁⟩, _⟩ := Pt.property.2 i₁
          obtain ⟨B₂, ⟨hB₂, hi₂⟩, _⟩ := Pt.property.2 i₂
          let b₁ := (partEnum Pt).symm ⟨B₁, hB₁⟩
          let b₂ := (partEnum Pt).symm ⟨B₂, hB₂⟩
          have hB₁eq : (partEnum Pt b₁).val = B₁ := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B₁, hB₁⟩)
          have hB₂eq : (partEnum Pt b₂).val = B₂ := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B₂, hB₂⟩)
          have h1 : shiftLat z (a i₁) ∈ inArc σ T hT (s b₁) := hs_mem b₁ i₁ (hB₁eq.symm ▸ hi₁)
          have h2 : shiftLat z (a i₂) ∈ inArc σ T hT (s b₂) := hs_mem b₂ i₂ (hB₂eq.symm ▸ hi₂)
          have hstep : shiftLat z (a i₂) ∈ inArc σ T hT (s b₁) := by
            have hloc := (hiter i₁ m (by omega)).1
            rw [heq] at hloc
            rw [← hloc]
            exact iterate_mem_inArc_of_no_cutHit σ T hT h1 (fun r hr => hNoCutHit i₁ r (by omega))
          have hsb : s b₁ = s b₂ := inArc_unique σ T hT hstep h2
          have hb : b₁ = b₂ := hs_inj hsb
          have hBeq : B₁ = B₂ := by rw [← hB₁eq, ← hB₂eq, hb]
          exact ⟨B₁, hB₁, hi₁, hBeq.symm ▸ hi₂⟩
        · obtain ⟨B₁, ⟨hB₁, hi₁⟩, _⟩ := Pt.property.2 i₁
          obtain ⟨B₂, ⟨hB₂, hi₂⟩, _⟩ := Pt.property.2 i₂
          let b₁ := (partEnum Pt).symm ⟨B₁, hB₁⟩
          let b₂ := (partEnum Pt).symm ⟨B₂, hB₂⟩
          have hB₁eq : (partEnum Pt b₁).val = B₁ := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B₁, hB₁⟩)
          have hB₂eq : (partEnum Pt b₂).val = B₂ := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B₂, hB₂⟩)
          have h1 : shiftLat z (a i₁) ∈ inArc σ T hT (s b₁) := hs_mem b₁ i₁ (hB₁eq.symm ▸ hi₁)
          have h2 : shiftLat z (a i₂) ∈ inArc σ T hT (s b₂) := hs_mem b₂ i₂ (hB₂eq.symm ▸ hi₂)
          have hstep : shiftLat z (a i₁) ∈ inArc σ T hT (s b₂) := by
            have hloc := (hiter i₂ m (by omega)).1
            rw [heq] at hloc
            rw [← hloc]
            exact iterate_mem_inArc_of_no_cutHit σ T hT h2 (fun r hr => hNoCutHit i₂ r (by omega))
          have hsb : s b₂ = s b₁ := inArc_unique σ T hT hstep h1
          have hb : b₂ = b₁ := hs_inj hsb
          have hBeq : B₂ = B₁ := by rw [← hB₁eq, ← hB₂eq, hb]
          exact ⟨B₁, hB₁, hi₁, hBeq ▸ hi₂⟩
  · -- Direction (⇐): `indLocPerm → partInd`
    rintro ⟨hfree, hblk⟩
    -- First, every `shiftLat z (a i)` must lie on a cut cycle, hence in some `inArc σ T hT (seg i)`:
    have hall : ∀ i : Fin j, ∃ s : Fin k, shiftLat z (a i) ∈ inArc σ T hT s := by
      intro i
      by_cases hcut : ∃ x : Fin k, T x ∈ cycleFinset σ (shiftLat z (a i))
      · rcases hcut with ⟨x₀, hx₀⟩
        exact exists_mem_inArc_of_cut_cycle σ T hT hx₀
      · exfalso
        have hunc : ∀ x : Fin k, T x ∉ cycleFinset σ (shiftLat z (a i)) := fun x hx => hcut ⟨x, hx⟩
        have hmax_le : maxUncut σ T ≤ (m₀ : ℝ) / (V d l : ℝ) := not_lt.mp hNoBigUncut
        have hlen_le_max : (len d l σ (shiftLat z (a i)) : ℝ) / (V d l : ℝ) ≤ maxUncut σ T := by
          unfold maxUncut
          refine div_le_div_of_nonneg_right ?_ hV_pos.le
          exact_mod_cast Finset.le_sup (f := len d l σ)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunc⟩)
        have hlen_le_m0 : len d l σ (shiftLat z (a i)) ≤ m₀ := by
          have hdiv : (len d l σ (shiftLat z (a i)) : ℝ) / (V d l : ℝ) ≤ (m₀ : ℝ) / (V d l : ℝ) :=
            hlen_le_max.trans hmax_le
          have hcast : (len d l σ (shiftLat z (a i)) : ℝ) ≤ (m₀ : ℝ) :=
            (div_le_div_iff_of_pos_right hV_pos).mp hdiv
          exact_mod_cast hcast
        obtain ⟨hpos, _, hper, hmin⟩ := len_spec d l σ (shiftLat z (a i))
        have hlen_lt_n0 : len d l σ (shiftLat z (a i)) < n₀ := by
          by_contra hge
          exact hNoMid i i ⟨len d l σ (shiftLat z (a i)), not_lt.mp hge, hlen_le_m0, hper, hmin⟩
        have hloc := hiter i (len d l σ (shiftLat z (a i))) (by omega)
        rw [hloc.1] at hper
        have hτ_cyc : (τ_z : LatV d → LatV d)^[len d l σ (shiftLat z (a i))] (a i) = a i :=
          hinj_box (boxVerts_mono (by nlinarith) hloc.2) (boxVerts_mono (by omega) (ha_box i)) hper
        exact hfree i (len d l σ (shiftLat z (a i))) hpos hlen_lt_n0.le hτ_cyc
    let seg : Fin j → Fin k := fun i => (hall i).choose
    have hseg_mem : ∀ i : Fin j, shiftLat z (a i) ∈ inArc σ T hT (seg i) := fun i => (hall i).choose_spec
    -- Pick a representative `rep b ∈ (partEnum Pt b).val` for each block `b`:
    let rep : Fin Pt.val.card → Fin j := fun b => (Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property).choose
    have hrep_mem : ∀ b, rep b ∈ (partEnum Pt b).val :=
      fun b => (Pt.property.1 (partEnum Pt b).val (partEnum Pt b).property).choose_spec
    let s : Fin Pt.val.card → Fin k := fun b => seg (rep b)
    refine ⟨s, ?_, ?_⟩
    · -- Injectivity of `s`:
      intro b₁ b₂ heq
      dsimp only [s] at heq
      have hshort := hsame_arc_short (hseg_mem (rep b₁)) (heq.symm ▸ hseg_mem (rep b₂))
      rcases (hblk (rep b₁) (rep b₂)).mpr hshort with ⟨B, hB, hr1, hr2⟩
      have hu1 := (Pt.property.2 (rep b₁)).unique ⟨hB, hr1⟩ ⟨(partEnum Pt b₁).property, hrep_mem b₁⟩
      have hu2 := (Pt.property.2 (rep b₂)).unique ⟨hB, hr2⟩ ⟨(partEnum Pt b₂).property, hrep_mem b₂⟩
      exact (partEnum Pt).injective (Subtype.ext (hu1.symm.trans hu2))
    · -- Every `i ∈ (partEnum Pt b).val` lands in `inArc (s b)`:
      intro b i hi
      dsimp only
      have hsame_blk : ∃ B ∈ Pt.val, rep b ∈ B ∧ i ∈ B :=
        ⟨(partEnum Pt b).val, (partEnum Pt b).property, hrep_mem b, hi⟩
      rcases (hblk (rep b) i).mp hsame_blk with ⟨m, hm, heq⟩ | ⟨m, hm, heq⟩
      · have hloc := (hiter (rep b) m (by omega)).1
        rw [heq] at hloc
        rw [← hloc]
        exact iterate_mem_inArc_of_no_cutHit σ T hT (hseg_mem (rep b)) (fun r hr => hNoCutHit (rep b) r (by omega))
      · have hloc := (hiter i m (by omega)).1
        rw [heq] at hloc
        have hstep : shiftLat z (a (rep b)) ∈ inArc σ T hT (seg i) := by
          rw [← hloc]
          exact iterate_mem_inArc_of_no_cutHit σ T hT (hseg_mem i) (fun r hr => hNoCutHit i r (by omega))
        have hseq : seg i = s b := inArc_unique σ T hT hstep (hseg_mem (rep b))
        exact hseq ▸ hseg_mem i

/-- Step C1: `L^2` distance between `partTotalWeight` and the local box approximation `W_loc`,
averaged over `(z₀, tb)` and integrated over `w ∼ ρ`. -/
theorem partTotalWeight_vs_local_L2_le {d l r_p k_p j r R_a R_b n₀ L R₀ R_tot : ℕ}
    (hd : 0 < d) (hr_le : r_p ≤ l + 3) (hkr : k_p ≤ r_p ^ d)
    (hn₀ : 1 ≤ n₀) (hL : 1 ≤ L) (hR₀ : R_a + (n₀ + 1) * L ≤ R₀)
    (hR_tot : max R₀ R_b ≤ R_tot) (hfit : 2 * (R_tot + 1) + 1 ≤ l + 2)
    {t_end : ℝ} (ht_pos : 0 < t_end) {q_top : ℚ}
    (hq_pos : (0 : ℝ) < (q_top : ℝ)) (ht_le_q : t_end ≤ (q_top : ℝ))
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ t_end ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 t_end) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (a : Fin j → LatV d) (ha_inj : Function.Injective a) (ha_box : ∀ i, a i ∈ boxVerts d R_a)
    (b : Fin r → LatE d) (hb_box : ∀ i, b i ∈ boxEdges d R_b)
    (Y : (Fin r → ℚ → ℕ) → ℝ) (hY_meas : Measurable Y)
    {M : ℝ} (hY_nn : ∀ p, 0 ≤ Y p) (hY_le : ∀ p, Y p ≤ M)
    (u : X d l → ℝ) (hu_nn : ∀ z, 0 ≤ u z) (hu_sum : ∑ z : X d l, u z = 1)
    (Pt : FinPart j) {m₀ : ℕ} (hm₀ : 0 < m₀)
    {q30_bd : ℝ} (hq30_nn : 0 ≤ q30_bd)
    (hq30 : ∀ x y : X d l,
      avg d l t_end (fun σ =>
        if ∃ r' : ℕ, n₀ ≤ r' ∧ r' ≤ m₀ ∧ (σ : X d l → X d l)^[r'] x = y ∧
          ∀ t' : ℕ, 0 < t' → t' < r' → (σ : X d l → X d l)^[t'] x ≠ y
        then (1 : ℝ) else 0) ≤ q30_bd) :
    let endp : W0 → Equiv.Perm (X d l) := fun w =>
      ((List.range (N w)).map (fun k => step d l (e w k))).reverse.prod
    let shiftA : X d l → Fin j → X d l := fun z i => shiftLat z (a i)
    let localY : W0 → X d l → ℝ := fun w z =>
      Y (fun i q => ((Finset.range (N w)).filter (fun k => e w k = shiftEdge z (b i) ∧ t w k ∈ Set.Ioc 0 (q : ℝ))).card)
    let Φ : X d l → W0 → (boxEdges d R_tot → ℚ → ℕ) := fun z w ed q =>
      ((Finset.range (N w)).filter (fun k => e w k = shiftEdge z ed.1 ∧ t w k ∈ Set.Ioc 0 (q : ℝ))).card
    let gLoc : (boxEdges d R_tot → ℚ → ℕ) → ℝ := fun f =>
      if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot (le_trans (le_max_left _ _) hR_tot) q_top f) then
        Y (fun i q => f ⟨b i, boxEdges_mono (le_trans (le_max_right _ _) hR_tot) (hb_box i)⟩ q)
      else 0
    let W_loc : W0 → ℝ := fun w => ∑ z : X d l, u z * gLoc (Φ z w)
    let cutAvg : (Equiv.Perm (X d l) → BoxInj d l r_p k_p → X d l → ℝ) → ℝ := fun F =>
      (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb => avg d l t_end (fun σ => F σ tb z₀))
    Measurable gLoc ∧ (∀ f, 0 ≤ gLoc f) ∧ (∀ f, gLoc f ≤ M) ∧
    (∀ (z₀ : X d l) (tb : BoxInj d l r_p k_p), Integrable (fun w =>
      (partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt - W_loc w) ^ 2) ρ) ∧
    (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb =>
      ∫ w, (partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt - W_loc w) ^ 2 ∂ρ) ≤
      M ^ 2 * (
        ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) +
        (k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) +
        (j : ℝ) ^ 2 * q30_bd +
        ((V d l : ℝ) / (m₀ : ℝ)) ^ 2 * cutAvg (fun σ tb z₀ =>
          ∑ x : Fin k_p, (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2) +
        ((V d l : ℝ) / (m₀ : ℝ)) * cutAvg (fun σ tb z₀ => maxUncut σ (shiftedCut tb z₀))) := by
  intro endp shiftA localY Φ gLoc W_loc cutAvg
  have hM_nn : 0 ≤ M := le_trans (hY_nn (fun _ _ => 0)) (hY_le (fun _ _ => 0))
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hR0_tot : R₀ ≤ R_tot := le_trans (le_max_left _ _) hR_tot
  have hRb_tot : R_b ≤ R_tot := le_trans (le_max_right _ _) hR_tot
  have hfit_R0 : 2 * (R₀ + 1) + 1 ≤ l + 2 := by omega
  -- 1. Measurability and bounds of `gLoc`:
  have hgLoc_meas : Measurable gLoc := by
    refine Measurable.ite
      (measurableSet_indLocPerm_boxPermOfCounts d R₀ R_tot j n₀ hR0_tot q_top a Pt) ?_ measurable_const
    exact hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q =>
      (measurable_pi_apply q).comp (measurable_pi_apply (⟨b i, boxEdges_mono hRb_tot (hb_box i)⟩ : boxEdges d R_tot)))
  have hgLoc_nn : ∀ f, 0 ≤ gLoc f := fun f => by
    dsimp only [gLoc]; split_ifs; exact hY_nn _; exact le_rfl
  have hgLoc_le : ∀ f, gLoc f ≤ M := fun f => by
    dsimp only [gLoc]; split_ifs; exact hY_le _; exact hM_nn
  have hΦ_m : ∀ z, Measurable (Φ z) := fun z =>
    measurable_pi_iff.mpr fun ed => measurable_pi_iff.mpr fun q => by
      have hm := hMeas (shiftEdge z ed.1) (Set.Ioc 0 (q : ℝ)) measurableSet_Ioc
      convert hm using 1; funext w; dsimp only [Φ]; congr 1; ext r; simp
  have hWloc_m : Measurable W_loc :=
    Finset.measurable_sum Finset.univ fun z _ => measurable_const.mul (hgLoc_meas.comp (hΦ_m z))
  -- Rewrite `endp w` in terms of `List.finRange (N w)`:
  have hendp_eq : ∀ w : W0, endp w =
      ((List.finRange (N w)).map (fun i => step d l (e w i.val))).reverse.prod := fun w => by
    dsimp only [endp]
    congr 2
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  -- Integrability of `(partTotalWeight - W_loc)^2` for every `(z₀, tb)`:
  have hdiff_int : ∀ (z₀ : X d l) (tb : BoxInj d l r_p k_p), Integrable (fun w =>
      (partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt - W_loc w) ^ 2) ρ := by
    intro z₀ tb
    have hlocY_m : ∀ z, Measurable (fun w => localY w z) := fun z =>
      hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => by
        have hm := hMeas (shiftEdge z (b i)) (Set.Ioc 0 (q : ℝ)) measurableSet_Ioc
        convert hm using 1; funext w; congr 1; ext r; simp)
    have hendp_m : ∀ τ : Equiv.Perm (X d l), MeasurableSet {w | endp w = τ} := fun τ => by
      have hset : {w | endp w = τ} =
          ⋃ p : {p : Σ n : ℕ, Fin n → E d l //
            ((List.finRange p.1).map (fun i => step d l (p.2 i))).reverse.prod = τ},
          {w | N w = p.1.1 ∧ ∀ i : Fin p.1.1, e w i.val = p.1.2 i} := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro h
          refine ⟨⟨⟨N w, fun i => e w i.val⟩, by rw [← hendp_eq w]; exact h⟩, rfl, fun _ => rfl⟩
        · rintro ⟨⟨⟨n, fn⟩, hτ⟩, rfl, he⟩
          rw [hendp_eq w, ← hτ]; congr 3; funext i; exact congrArg (step d l) (he i)
      rw [hset]
      exact MeasurableSet.iUnion fun p =>
        (poisson_word_law hd ht_pos ρ N e t hOrd hMeas hPoiss p.1.1 p.1.2).1
    have hptw_m : Measurable (fun w =>
        partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          shiftA (fun z => u z * localY w z) Pt) := by
      have heq : (fun w => partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          shiftA (fun z => u z * localY w z) Pt) =
          fun w => ∑ τ : Equiv.Perm (X d l), if endp w = τ then
            partTotalWeight τ (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
              shiftA (fun z => u z * localY w z) Pt else 0 := by funext w; simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun τ _ => Measurable.ite (hendp_m τ) ?_ measurable_const
      simp_rw [partTotalWeight_eq_sum_partInd]
      refine Finset.measurable_sum Finset.univ fun z _ => ?_
      split_ifs
      · exact measurable_const.mul (hlocY_m z)
      · exact measurable_const
    refine Integrable.of_bound ((hptw_m.sub hWloc_m).pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1_nn : 0 ≤ partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt := by
      rw [partTotalWeight_eq_sum_partInd]
      exact Finset.sum_nonneg fun z _ => by split_ifs; exact mul_nonneg (hu_nn z) (hY_nn _); exact le_rfl
    have h1_le : partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt ≤ M := by
      rw [partTotalWeight_eq_sum_partInd]
      calc _ ≤ ∑ z : X d l, u z * M := Finset.sum_le_sum fun z _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z)
            · exact mul_nonneg (hu_nn z) hM_nn
        _ = M := by rw [← Finset.sum_mul, hu_sum, one_mul]
    have h2_nn : 0 ≤ W_loc w := Finset.sum_nonneg fun z _ => mul_nonneg (hu_nn z) (hgLoc_nn _)
    have h2_le : W_loc w ≤ M := by
      calc W_loc w ≤ ∑ z : X d l, u z * M :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hgLoc_le _) (hu_nn z)
        _ = M := by rw [← Finset.sum_mul, hu_sum, one_mul]
    have habs : |partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt - W_loc w| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine ⟨hgLoc_meas, hgLoc_nn, hgLoc_le, hdiff_int, ?_⟩
  -- 2. Pointwise 5-event bound on `(partTotalWeight - W_loc)^2`:
  let BadEsc (z : X d l) (w : W0) : ℝ :=
    ∑ v ∈ boxVerts d R₀, if hasBellPath (shiftLat z v) L (fun r : Fin (N w) => e w r.val) then (1 : ℝ) else 0
  let BadCut (z : X d l) (z₀ : X d l) (tb : BoxInj d l r_p k_p) (σ : Equiv.Perm (X d l)) : ℝ :=
    if ∃ x : Fin k_p, shiftedCut tb z₀ x ∈
        (Finset.univ : Finset (Fin j)).biUnion (fun i =>
          (Finset.range (n₀ + 1)).image (fun m => (σ : X d l → X d l)^[m] (shiftA z i)))
    then (1 : ℝ) else 0
  let BadMid (z : X d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    ∑ i₁ : Fin j, ∑ i₂ : Fin j,
      if ∃ r' : ℕ, n₀ ≤ r' ∧ r' ≤ m₀ ∧ (σ : X d l → X d l)^[r'] (shiftA z i₁) = shiftA z i₂ ∧
        ∀ t' : ℕ, 0 < t' → t' < r' → (σ : X d l → X d l)^[t'] (shiftA z i₁) ≠ shiftA z i₂
      then (1 : ℝ) else 0
  let BadLong (z₀ : X d l) (tb : BoxInj d l r_p k_p) (σ : Equiv.Perm (X d l)) : ℝ :=
    ((V d l : ℝ) / (m₀ : ℝ)) ^ 2 *
      ∑ x : Fin k_p, (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2
  let BadUncut (z₀ : X d l) (tb : BoxInj d l r_p k_p) (σ : Equiv.Perm (X d l)) : ℝ :=
    ((V d l : ℝ) / (m₀ : ℝ)) * maxUncut σ (shiftedCut tb z₀)
  have hpt : ∀ z₀ tb w,
      (partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt - W_loc w) ^ 2 ≤
      M ^ 2 * ((∑ z : X d l, u z * BadEsc z w) +
        (∑ z : X d l, u z * BadCut z z₀ tb (endp w)) +
        (∑ z : X d l, u z * BadMid z (endp w)) +
        BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w)) := by
    intro z₀ tb w
    set T := shiftedCut tb z₀
    set hT := shiftedCut_injective tb z₀
    have hdiff_abs : |partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - W_loc w| ≤
        M * ∑ z : X d l, u z *
          (BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) + BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w)) := by
      rw [partTotalWeight_eq_sum_partInd]
      dsimp only [W_loc]
      rw [← Finset.sum_sub_distrib]
      calc |∑ z : X d l, ((if partInd (endp w) T hT shiftA Pt z then u z * localY w z else 0) -
              u z * gLoc (Φ z w))|
          ≤ ∑ z : X d l, |(if partInd (endp w) T hT shiftA Pt z then u z * localY w z else 0) -
              u z * gLoc (Φ z w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z : X d l, u z * (M * (BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) +
              BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w))) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have hBE_nn : 0 ≤ BadEsc z w := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have hBC_nn : 0 ≤ BadCut z z₀ tb (endp w) := by dsimp only [BadCut]; split_ifs <;> norm_num
            have hBM_nn : 0 ≤ BadMid z (endp w) := Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have hBL_nn : 0 ≤ BadLong z₀ tb (endp w) := mul_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hBU_nn : 0 ≤ BadUncut z₀ tb (endp w) := mul_nonneg (by positivity)
              (by unfold maxUncut; positivity)
            have hBsum_nn : 0 ≤ BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) +
                BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w) := by linarith
            have hgLoc_z : gLoc (Φ z w) =
                if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR0_tot q_top (Φ z w)) then localY w z else 0 := by
              dsimp only [gLoc, Φ, localY]
            rw [hgLoc_z]
            have htau_eq := boxPermOfCounts_rho_eq_filterMap hR0_tot (by omega) hq_pos ht_le_q z
              (N w) (e w) (t w) (hOrd w)
            by_cases hiff : partInd (endp w) T hT shiftA Pt z ↔
                indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR0_tot q_top (Φ z w))
            · by_cases hp : partInd (endp w) T hT shiftA Pt z
              · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp), sub_self, abs_zero]
                exact mul_nonneg (hu_nn z) (mul_nonneg hM_nn hBsum_nn)
              · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hiff.mpr h)), mul_zero, sub_self, abs_zero]
                exact mul_nonneg (hu_nn z) (mul_nonneg hM_nn hBsum_nn)
            · -- At least one of the 5 bad events MUST occur, so their sum is ≥ 1!
              have hge1 : 1 ≤ BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) +
                  BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w) := by
                by_contra hlt1
                have hlt : BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) +
                    BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w) < 1 := not_le.mp hlt1
                have hNoE : ∀ v ∈ boxVerts d R₀, ¬ hasBellPath (shiftLat z v) L (fun r : Fin (N w) => e w r.val) := by
                  intro v hv hpath
                  have h1 : (1 : ℝ) ≤ BadEsc z w := by
                    dsimp only [BadEsc]
                    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hv)
                    rw [ite_eq_left hpath]
                  linarith
                have hNoC : ∀ i : Fin j, ∀ m ≤ n₀, ∀ x : Fin k_p,
                    T x ≠ (endp w : X d l → X d l)^[m] (shiftA z i) := by
                  intro i m hm x hTx
                  have h1 : (1 : ℝ) ≤ BadCut z z₀ tb (endp w) := by
                    dsimp only [BadCut]
                    rw [ite_eq_left ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hTx.symm⟩⟩⟩]
                  linarith
                have hNoM : ∀ i₁ i₂ : Fin j,
                    ¬ (∃ r' : ℕ, n₀ ≤ r' ∧ r' ≤ m₀ ∧ (endp w : X d l → X d l)^[r'] (shiftA z i₁) = shiftA z i₂ ∧
                      ∀ t' : ℕ, 0 < t' → t' < r' → (endp w : X d l → X d l)^[t'] (shiftA z i₁) ≠ shiftA z i₂) := by
                  intro i₁ i₂ hmid
                  have h1 : (1 : ℝ) ≤ BadMid z (endp w) := by
                    dsimp only [BadMid]
                    refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
                      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₁))
                    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₂))
                    rw [ite_eq_left hmid]
                  linarith
                have hNoL : ¬ ∃ x : Fin k_p, m₀ < inLen (endp w) T hT x := by
                  intro hlong
                  have h1 := ind_exists_inLen_gt_le (endp w) T hT hm₀
                  rw [ite_eq_left hlong] at h1
                  linarith
                have hNoU : ¬ ((m₀ : ℝ) / (V d l : ℝ) < maxUncut (endp w) T) := by
                  intro hunc
                  have h1 := ind_maxUncut_gt_le (endp w) T hm₀
                  rw [ite_eq_left hunc] at h1
                  linarith
                have hgood := partInd_iff_indLocPerm_of_good hn₀ hL hR₀ hfit_R0 a ha_inj ha_box Pt z T hT
                  (N w) (fun r => e w r.val) m₀ hNoE (by simpa [hendp_eq w] using hNoC)
                  (by simpa [hendp_eq w] using hNoM) (by simpa [hendp_eq w] using hNoL)
                  (by simpa [hendp_eq w] using hNoU)
                dsimp only at hgood htau_eq
                rw [← hendp_eq w, ← htau_eq] at hgood
                exact hiff hgood
              have hterm_le : |(if partInd (endp w) T hT shiftA Pt z then u z * localY w z else 0) -
                  u z * (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR0_tot q_top (Φ z w)) then localY w z else 0)| ≤
                  u z * M := by
                have hnn1 : 0 ≤ if partInd (endp w) T hT shiftA Pt z then u z * localY w z else 0 := by
                  split_ifs; exact mul_nonneg (hu_nn z) (hY_nn _); exact le_rfl
                have hle1 : (if partInd (endp w) T hT shiftA Pt z then u z * localY w z else 0) ≤ u z * M := by
                  split_ifs; exact mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z); exact mul_nonneg (hu_nn z) hM_nn
                have hnn2 : 0 ≤ u z * (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR0_tot q_top (Φ z w)) then localY w z else 0) :=
                  mul_nonneg (hu_nn z) (by split_ifs; exact hY_nn _; exact le_rfl)
                have hle2 : u z * (if indLocPerm n₀ a Pt (boxPermOfCounts d R₀ R_tot hR0_tot q_top (Φ z w)) then localY w z else 0) ≤ u z * M :=
                  mul_le_mul_of_nonneg_left (by split_ifs; exact hY_le _; exact hM_nn) (hu_nn z)
                rw [abs_le]; constructor <;> linarith
              calc _ ≤ u z * (M * 1) := by linarith
                _ ≤ u z * (M * (BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) +
                      BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge1 hM_nn) (hu_nn z)
        _ = M * ∑ z : X d l, u z * (BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) +
              BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    have hdiff_le_M : |partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - W_loc w| ≤ M := by
      have h1_nn : 0 ≤ partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt := by
        rw [partTotalWeight_eq_sum_partInd]
        exact Finset.sum_nonneg fun z _ => by split_ifs; exact mul_nonneg (hu_nn z) (hY_nn _); exact le_rfl
      have h1_le : partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt ≤ M := by
        rw [partTotalWeight_eq_sum_partInd]
        calc _ ≤ ∑ z : X d l, u z * M := Finset.sum_le_sum fun z _ => by
              split_ifs; exact mul_le_mul_of_nonneg_left (hY_le _) (hu_nn z); exact mul_nonneg (hu_nn z) hM_nn
          _ = M := by rw [← Finset.sum_mul, hu_sum, one_mul]
      have h2_nn : 0 ≤ W_loc w := Finset.sum_nonneg fun z _ => mul_nonneg (hu_nn z) (hgLoc_nn _)
      have h2_le : W_loc w ≤ M := by
        calc W_loc w ≤ ∑ z : X d l, u z * M :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hgLoc_le _) (hu_nn z)
          _ = M := by rw [← Finset.sum_mul, hu_sum, one_mul]
      rw [abs_le]; constructor <;> linarith
    have hsum_simp : ∑ z : X d l, u z * (BadEsc z w + BadCut z z₀ tb (endp w) + BadMid z (endp w) +
          BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w)) =
        (∑ z : X d l, u z * BadEsc z w) + (∑ z : X d l, u z * BadCut z z₀ tb (endp w)) +
        (∑ z : X d l, u z * BadMid z (endp w)) + BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hu_sum, one_mul]
    rw [hsum_simp] at hdiff_abs
    calc (partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - W_loc w) ^ 2
        = |partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - W_loc w| *
            |partTotalWeight (endp w) T hT shiftA (fun z => u z * localY w z) Pt - W_loc w| := by rw [← sq, sq_abs]
      _ ≤ M * (M * ((∑ z : X d l, u z * BadEsc z w) + (∑ z : X d l, u z * BadCut z z₀ tb (endp w)) +
            (∑ z : X d l, u z * BadMid z (endp w)) + BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w))) :=
          mul_le_mul hdiff_le_M hdiff_abs (abs_nonneg _) hM_nn
      _ = _ := by ring
  -- 3. Integrate each of the 5 terms over `w ∼ ρ` and average over `(z₀, tb)`:
  have hEsc_int : ∀ z : X d l, Integrable (BadEsc z) ρ ∧
      ∫ w, BadEsc z w ∂ρ ≤ ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) := by
    intro z
    have hper : ∀ v ∈ boxVerts d R₀,
        Integrable (fun w => if hasBellPath (shiftLat z v) L (fun r : Fin (N w) => e w r.val) then (1 : ℝ) else 0) ρ ∧
        ∫ w, (if hasBellPath (shiftLat z v) L (fun r : Fin (N w) => e w r.val) then (1 : ℝ) else 0) ∂ρ ≤
          (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) := by
      intro v _
      have h1 := integral_word_eq_seqAvg hd ht_pos ρ N e t hOrd hMeas hPoiss
        (fun n f => if hasBellPath (shiftLat z v) L f then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (C_bnd := 1) (by norm_num)
        (fun n _ => by split_ifs <;> nlinarith [sq_nonneg (n : ℝ)])
      refine ⟨h1.1, h1.2.le.trans (seqAvg_hasBellPath_le hd ht_pos.le (shiftLat z v) L)⟩
    refine ⟨integrable_finset_sum _ fun v hv => (hper v hv).1, ?_⟩
    rw [integral_finset_sum _ fun v hv => (hper v hv).1]
    calc _ ≤ ∑ _v ∈ boxVerts d R₀, (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) :=
          Finset.sum_le_sum fun v hv => (hper v hv).2
      _ = ((boxVerts d R₀).card : ℝ) * ((2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) := by
          rw [card_boxVerts]; push_cast; ring
  have hSumEsc_int : Integrable (fun w => ∑ z : X d l, u z * BadEsc z w) ρ ∧
      ∫ w, (∑ z : X d l, u z * BadEsc z w) ∂ρ ≤
        ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) := by
    refine ⟨integrable_finset_sum _ fun z _ => (hEsc_int z).1.const_mul _, ?_⟩
    rw [integral_finset_sum _ fun z _ => (hEsc_int z).1.const_mul _]
    simp_rw [integral_const_mul]
    calc _ ≤ ∑ z : X d l, u z * (((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hEsc_int z).2 (hu_nn z)
      _ = _ := by rw [← Finset.sum_mul, hu_sum, one_mul]
  have hEndp_eq : ∀ (F : Equiv.Perm (X d l) → ℝ), (∀ σ, 0 ≤ F σ) →
      Integrable (fun w => F (endp w)) ρ ∧ ∫ w, F (endp w) ∂ρ = avg d l t_end F := fun F hF =>
    integral_endp_eq_avg hd ht_pos ρ N e t hOrd hMeas hPoiss F hF
  have hper_z0_tb : ∀ z₀ tb,
      ∫ w, (partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
        shiftA (fun z => u z * localY w z) Pt - W_loc w) ^ 2 ∂ρ ≤
      M ^ 2 * (
        ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) +
        avg d l t_end (fun σ => ∑ z : X d l, u z * BadCut z z₀ tb σ) +
        avg d l t_end (fun σ => ∑ z : X d l, u z * BadMid z σ) +
        avg d l t_end (BadLong z₀ tb) +
        avg d l t_end (BadUncut z₀ tb)) := by
    intro z₀ tb
    have hI2 := hEndp_eq (fun σ => ∑ z : X d l, u z * BadCut z z₀ tb σ) fun σ =>
      Finset.sum_nonneg fun z _ => mul_nonneg (hu_nn z) (by dsimp only [BadCut]; split_ifs <;> norm_num)
    have hI3 := hEndp_eq (fun σ => ∑ z : X d l, u z * BadMid z σ) fun σ =>
      Finset.sum_nonneg fun z _ => mul_nonneg (hu_nn z)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hI4 := hEndp_eq (BadLong z₀ tb) fun σ =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hI5 := hEndp_eq (BadUncut z₀ tb) fun σ =>
      mul_nonneg (by positivity) (by unfold maxUncut; positivity)
    have hadd_i : ∀ {f g : W0 → ℝ} {If Ig : ℝ},
        (Integrable f ρ ∧ ∫ w, f w ∂ρ = If) →
        (Integrable g ρ ∧ ∫ w, g w ∂ρ = Ig) →
        Integrable (fun w => f w + g w) ρ ∧ ∫ w, (f w + g w) ∂ρ = If + Ig := by
      rintro f g If Ig ⟨hf, hIf⟩ ⟨hg, hIg⟩
      exact ⟨hf.add hg, by rw [integral_add hf hg, hIf, hIg]⟩
    have hS12 := hadd_i ⟨hSumEsc_int.1, rfl⟩ hI2
    have hS123 := hadd_i hS12 hI3
    have hS1234 := hadd_i hS123 hI4
    have hSall := hadd_i hS1234 hI5
    have hR_pair : Integrable (fun w => M ^ 2 * ((∑ z : X d l, u z * BadEsc z w) +
          (∑ z : X d l, u z * BadCut z z₀ tb (endp w)) +
          (∑ z : X d l, u z * BadMid z (endp w)) +
          BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w))) ρ ∧
        ∫ w, M ^ 2 * ((∑ z : X d l, u z * BadEsc z w) +
          (∑ z : X d l, u z * BadCut z z₀ tb (endp w)) +
          (∑ z : X d l, u z * BadMid z (endp w)) +
          BadLong z₀ tb (endp w) + BadUncut z₀ tb (endp w)) ∂ρ =
        M ^ 2 * ((∫ w, (∑ z : X d l, u z * BadEsc z w) ∂ρ) +
          avg d l t_end (fun σ => ∑ z : X d l, u z * BadCut z z₀ tb σ) +
          avg d l t_end (fun σ => ∑ z : X d l, u z * BadMid z σ) +
          avg d l t_end (BadLong z₀ tb) + avg d l t_end (BadUncut z₀ tb)) :=
      ⟨hSall.1.const_mul (M ^ 2), by rw [integral_const_mul, hSall.2]⟩
    have hm := integral_mono (hdiff_int z₀ tb) hR_pair.1 (hpt z₀ tb)
    rw [hR_pair.2] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (by linarith only [hSumEsc_int.2]) (sq_nonneg M))
  -- Now average `hper_z0_tb` over `(z₀, tb)`!
  have hbi_pos : 0 < (Fintype.card (BoxInj d l r_p k_p) : ℝ) :=
    Nat.cast_pos.mpr (card_boxInj_pos hr_le hkr)
  have havg_const : ∀ c : ℝ,
      (1 / (V d l : ℝ)) * ∑ _z₀ : X d l, boxInjAvg d l r_p k_p (fun _ => c) = c := fun c => by
    have h1 : boxInjAvg d l r_p k_p (fun _ => c) = c := by
      unfold boxInjAvg; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hbi_pos.ne']
    have hcardV : Fintype.card (X d l) = V d l := by simp [X, V, ZMod.card]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']
  have hCut_bd : cutAvg (fun σ tb z₀ => ∑ z : X d l, u z * BadCut z z₀ tb σ) ≤
      (k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) := by
    dsimp only [cutAvg]
    -- Swap `z₀, tb` inside `avg d l t_end` via `PoissonInsertion.avg_sum` / `avg_mul_const`:
    have hswap : (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb =>
          avg d l t_end (fun σ => ∑ z : X d l, u z * BadCut z z₀ tb σ)) =
        avg d l t_end (fun σ => ∑ z : X d l, u z *
          boxInjAvg d l r_p k_p (fun tb => (1 / (V d l : ℝ)) * ∑ z₀ : X d l, BadCut z z₀ tb σ)) := by
      simp_rw [boxInjAvg, ← PoissonInsertion.avg_sum, ← PoissonInsertion.avg_mul_const]
      rw [← PoissonInsertion.avg_sum, ← PoissonInsertion.avg_mul_const]
      congr 1; funext σ
      rw [Finset.mul_sum]
      have h1 : ∀ z₀ : X d l, (1 / (V d l : ℝ)) * ((1 / (Fintype.card (BoxInj d l r_p k_p) : ℝ)) *
            ∑ tb : BoxInj d l r_p k_p, ∑ z : X d l, u z * BadCut z z₀ tb σ) =
          ∑ tb : BoxInj d l r_p k_p, ∑ z : X d l,
            u z * ((1 / (Fintype.card (BoxInj d l r_p k_p) : ℝ)) * ((1 / (V d l : ℝ)) * BadCut z z₀ tb σ)) := by
        intro z₀
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun tb _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans ∑ tb : BoxInj d l r_p k_p, ∑ z : X d l, ∑ z₀ : X d l,
          u z * ((1 / (Fintype.card (BoxInj d l r_p k_p) : ℝ)) * ((1 / (V d l : ℝ)) * BadCut z z₀ tb σ))
      · refine Finset.sum_congr rfl fun tb _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp_rw [← Finset.mul_sum]
    rw [hswap]
    have hpt_σ : ∀ σ : Equiv.Perm (X d l),
        (∑ z : X d l, u z * boxInjAvg d l r_p k_p (fun tb =>
          (1 / (V d l : ℝ)) * ∑ z₀ : X d l, BadCut z z₀ tb σ)) ≤
        (k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) := by
      intro σ
      calc _ ≤ ∑ z : X d l, u z * ((k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ)) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hu_nn z)
            have hper_tb : ∀ tb : BoxInj d l r_p k_p,
                (1 / (V d l : ℝ)) * ∑ z₀ : X d l, BadCut z z₀ tb σ ≤
                  (k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) := by
              intro tb
              let S_z := (Finset.univ : Finset (Fin j)).biUnion (fun i =>
                (Finset.range (n₀ + 1)).image (fun m => (σ : X d l → X d l)^[m] (shiftA z i)))
              have hcard_S : (S_z.card : ℝ) ≤ (j : ℝ) * ((n₀ : ℝ) + 1) := by
                have hc : S_z.card ≤ j * (n₀ + 1) := by
                  calc S_z.card ≤ ∑ _i : Fin j, ((Finset.range (n₀ + 1)).image (fun m => (σ : X d l → X d l)^[m] (shiftA z _i))).card :=
                        Finset.card_biUnion_le
                    _ ≤ ∑ _i : Fin j, (n₀ + 1) := Finset.sum_le_sum fun _ _ =>
                        Finset.card_image_le.trans (by rw [Finset.card_range])
                    _ = j * (n₀ + 1) := by simp
                exact_mod_cast hc
              refine (avg_shift_cut_hits_le tb S_z).trans ?_
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_S (Nat.cast_nonneg _)) hV_pos.le
            unfold boxInjAvg
            calc _ ≤ (1 / (Fintype.card (BoxInj d l r_p k_p) : ℝ)) *
                  ∑ _tb : BoxInj d l r_p k_p, ((k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => hper_tb tb) (by positivity)
              _ = (k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hbi_pos.ne']
        _ = (k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ) := by rw [← Finset.sum_mul, hu_sum, one_mul]
    calc _ ≤ avg d l t_end (fun _ => (k_p : ℝ) * ((j : ℝ) * ((n₀ : ℝ) + 1)) / (V d l : ℝ)) :=
          avg_mono d l t_end ht_pos.le _ _ hpt_σ
      _ = _ := avg_const d l t_end _
  have hMid_bd : avg d l t_end (fun σ => ∑ z : X d l, u z * BadMid z σ) ≤ (j : ℝ) ^ 2 * q30_bd := by
    rw [PoissonInsertion.avg_sum]
    calc _ ≤ ∑ z : X d l, u z * ((j : ℝ) ^ 2 * q30_bd) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [PoissonInsertion.avg_mul_const]
          refine mul_le_mul_of_nonneg_left ?_ (hu_nn z)
          dsimp only [BadMid]
          rw [PoissonInsertion.avg_sum]
          calc _ ≤ ∑ _i₁ : Fin j, ((j : ℝ) * q30_bd) := by
                refine Finset.sum_le_sum fun i₁ _ => ?_
                rw [PoissonInsertion.avg_sum]
                calc _ ≤ ∑ _i₂ : Fin j, q30_bd := Finset.sum_le_sum fun i₂ _ => hq30 (shiftA z i₁) (shiftA z i₂)
                  _ = (j : ℝ) * q30_bd := by simp
            _ = (j : ℝ) ^ 2 * q30_bd := by simp [sq, mul_assoc]
      _ = (j : ℝ) ^ 2 * q30_bd := by rw [← Finset.sum_mul, hu_sum, one_mul]
  have hLong_eq : cutAvg (fun σ tb z₀ => BadLong z₀ tb σ) =
      ((V d l : ℝ) / (m₀ : ℝ)) ^ 2 * cutAvg (fun σ tb z₀ =>
        ∑ x : Fin k_p, (segWeight σ (shiftedCut tb z₀) (shiftedCut_injective tb z₀) x) ^ 2) := by
    dsimp only [cutAvg, BadLong]
    simp_rw [PoissonInsertion.avg_mul_const, boxInjAvg, ← Finset.mul_sum]; ring
  have hUncut_eq : cutAvg (fun σ tb z₀ => BadUncut z₀ tb σ) =
      ((V d l : ℝ) / (m₀ : ℝ)) * cutAvg (fun σ tb z₀ => maxUncut σ (shiftedCut tb z₀)) := by
    dsimp only [cutAvg, BadUncut]
    simp_rw [PoissonInsertion.avg_mul_const, boxInjAvg, ← Finset.mul_sum]; ring
  calc (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb =>
        ∫ w, (partTotalWeight (endp w) (shiftedCut tb z₀) (shiftedCut_injective tb z₀)
          shiftA (fun z => u z * localY w z) Pt - W_loc w) ^ 2 ∂ρ)
      ≤ (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb =>
          M ^ 2 * (
            ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) +
            avg d l t_end (fun σ => ∑ z : X d l, u z * BadCut z z₀ tb σ) +
            avg d l t_end (fun σ => ∑ z : X d l, u z * BadMid z σ) +
            avg d l t_end (BadLong z₀ tb) +
            avg d l t_end (BadUncut z₀ tb))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ => ?_) (by positivity)
        unfold boxInjAvg
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tb _ => hper_z0_tb z₀ tb) (by positivity)
    _ = M ^ 2 * (
          ((2 * R₀ + 1 : ℝ) ^ d) * (2 * (d : ℝ) * t_end) ^ L / (L.factorial : ℝ) +
          cutAvg (fun σ tb z₀ => ∑ z : X d l, u z * BadCut z z₀ tb σ) +
          avg d l t_end (fun σ => ∑ z : X d l, u z * BadMid z σ) +
          cutAvg (fun σ tb z₀ => BadLong z₀ tb σ) +
          cutAvg (fun σ tb z₀ => BadUncut z₀ tb σ)) := by
        have havg_add : ∀ F₁ F₂ : X d l → BoxInj d l r_p k_p → ℝ,
            (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb => F₁ z₀ tb + F₂ z₀ tb) =
            (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb => F₁ z₀ tb) +
            (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb => F₂ z₀ tb) := by
          intro F₁ F₂; simp_rw [boxInjAvg, Finset.sum_add_distrib, mul_add]
          rw [Finset.sum_add_distrib, mul_add]
        have havg_mul : ∀ (c : ℝ) (F : X d l → BoxInj d l r_p k_p → ℝ),
            (1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb => c * F z₀ tb) =
            c * ((1 / (V d l : ℝ)) * ∑ z₀ : X d l, boxInjAvg d l r_p k_p (fun tb => F z₀ tb)) := by
          intro c F; simp_rw [boxInjAvg, ← Finset.mul_sum]; ring
        rw [havg_mul, havg_add, havg_add, havg_add, havg_add, havg_const, havg_const]
    _ ≤ _ := by
        rw [hLong_eq, hUncut_eq]
        exact mul_le_mul_of_nonneg_left (by linarith [hCut_bd, hMid_bd]) (sq_nonneg M)

end

end TothWeightedMultipleArcs.LocalBoxEscape
