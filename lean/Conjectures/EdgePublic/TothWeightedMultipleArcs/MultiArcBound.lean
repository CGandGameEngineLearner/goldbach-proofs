import Mathlib
import Conjectures.EdgePublic.TothWeightedMultipleArcs.EditReduction
import Conjectures.EdgePublic.TothWeightedMultipleArcs.GridArcRewire

/-!
  Step 2b for `TothWeightedMultipleArcs`:
  Assembles `GridArcRewire` + `ArcCutGeometry` + `PermMenshov` into a single uniform `S_k`
  average bound `unifK_multiArcErr_sq_le` for `h = 0` and nonnegative site weights `w : X d l → ℝ`.

  Every dependency on the random permutation `τ : Equiv.Perm (Fin k)` is averaged out via
  `foataInv_bijective` and `unifK_tensor_box_sq_le`, leaving only `τ`-invariant quantities:
  - `1 / G^2` (fixed grid fineness, chosen freely from `ε`),
  - `1 / k` (from falling factorial approximation),
  - `∑_x (marg_i x)^2` (cut-segment marginal overlap for diffuse `u`),
  - `∑_{C uncut} (∑_{z : shiftA z i ∈ C} w z)^2` (uncut cycle weight overlap),
  - `maxUncut^2`, `(cutMass - η)^2`, `∑_x (segWeight x)^2`,
  - `∑_{Pt : FinPart j} (cutPartWeight Pt - μ Pt)^2` (partition weight convergence).
-/

namespace TothWeightedMultipleArcs.MultiArcBound

open Finset
open Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TothWeightedMultipleArcs.EditReduction
open TothWeightedMultipleArcs.GridArcRewire
open scoped BigOperators Classical

/-- A set partition of `Fin j`: a `Finset` of nonempty subsets covering every `i : Fin j` uniquely. -/
abbrev FinPart (j : ℕ) :=
  {Pt : Finset (Finset (Fin j)) // (∀ B ∈ Pt, B.Nonempty) ∧ (∀ i : Fin j, ∃! B ∈ Pt, i ∈ B)}

/-- Type of a single grid shape (union of two grid intervals). -/
abbrev GridShape (G : ℕ) := Fin (G + 1) × Fin (G + 1) × Fin (G + 1) × Fin (G + 1)

/-- Cardinality bound `Pt.val.card ≤ j` for any `Pt : FinPart j`. -/
lemma part_card_le {j : ℕ} (Pt : FinPart j) : Pt.val.card ≤ j := by
  have hchoose : ∀ B ∈ Pt.val, ∃ i : Fin j, i ∈ B := fun B hB => Pt.property.1 B hB
  let f : Pt.val → Fin j := fun B => (hchoose B.val B.property).choose
  have hf_inj : Function.Injective f := by
    intro B₁ B₂ heq
    have h1 : f B₁ ∈ B₁.val := (hchoose B₁.val B₁.property).choose_spec
    have h2 : f B₁ ∈ B₂.val := heq ▸ (hchoose B₂.val B₂.property).choose_spec
    apply Subtype.ext
    have hu := Pt.property.2 (f B₁)
    have e1 := hu.unique ⟨B₁.property, h1⟩ ⟨B₂.property, h2⟩
    exact e1
  calc Pt.val.card = Fintype.card Pt.val := (Fintype.card_coe Pt.val).symm
    _ ≤ Fintype.card (Fin j) := Fintype.card_le_of_injective f hf_inj
    _ = j := Fintype.card_fin j

/-- Canonical partition induced by a map `c : Fin j → α`. -/
noncomputable def fiberPart {j : ℕ} {α : Type*} [DecidableEq α] (c : Fin j → α) : FinPart j :=
  ⟨Finset.univ.image (fun i : Fin j => Finset.univ.filter (fun k : Fin j => c k = c i)),
   ⟨by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩,
    by
      intro i
      refine ⟨Finset.univ.filter (fun k : Fin j => c k = c i),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩,
        ?_⟩
      intro B ⟨hB, hiB⟩
      rcases Finset.mem_image.mp hB with ⟨i₀, _, rfl⟩
      have hci : c i = c i₀ := (Finset.mem_filter.mp hiB).2
      ext k
      simp [hci]⟩⟩

/-- Every site `x` lies in at most one `inArc σ T hT s`. -/
lemma inArc_unique {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    {x : TorusModel.X d l} {s₁ s₂ : Fin k}
    (h₁ : x ∈ CutSegmentQ26.inArc σ T hT s₁) (h₂ : x ∈ CutSegmentQ26.inArc σ T hT s₂) :
    s₁ = s₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (CutSegmentQ26.inArc_disjoint σ T hT hne) h₁ h₂

/-- A `j`-tuple of shifts at `z` all lie on cut cycles of `(σ, T)`. -/
def allInCut {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l) (z : TorusModel.X d l) : Prop :=
  ∀ i : Fin j, ∃ s : Fin k, shiftA z i ∈ CutSegmentQ26.inArc σ T hT s

/-- For a site `z` with `allInCut`, the cut segment index of `shiftA z i`. -/
noncomputable def cutSegOf {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l) (z : TorusModel.X d l)
    (hz : allInCut σ T hT shiftA z) (i : Fin j) : Fin k :=
  (hz i).choose

lemma mem_inArc_cutSegOf {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l) (z : TorusModel.X d l)
    (hz : allInCut σ T hT shiftA z) (i : Fin j) :
    shiftA z i ∈ CutSegmentQ26.inArc σ T hT (cutSegOf σ T hT shiftA z hz i) :=
  (hz i).choose_spec

/-- Canonical enumeration of the blocks of `Pt : FinPart j`. -/
noncomputable def partEnum {j : ℕ} (Pt : FinPart j) : Fin Pt.val.card ≃ Pt.val :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe Pt.val)).symm

/-- Hollow `m`-tensor (`m = Pt.val.card`) of site weights `w` landing in cut segments `s : Fin m → Fin k`
according to partition `Pt`. -/
noncomputable def partTensor {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (Pt : FinPart j) (s : Fin Pt.val.card → Fin k) : ℝ :=
  if Function.Injective s then
    ∑ z : TorusModel.X d l,
      if ∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
          shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b)
      then w z else 0
  else 0

/-- Total cut-partition weight `W_Pt = ∑_s partTensor Pt s`. -/
noncomputable def partTotalWeight {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (Pt : FinPart j) : ℝ :=
  ∑ s : Fin Pt.val.card → Fin k, partTensor σ T hT shiftA w Pt s

/-- Cut-segment marginal weight in coordinate `i : Fin j` at segment `x : Fin k`. -/
noncomputable def coordSegWeight {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (i : Fin j) (x : Fin k) : ℝ :=
  ∑ z : TorusModel.X d l, if shiftA z i ∈ CutSegmentQ26.inArc σ T hT x then w z else 0

/-- Sum of squared uncut-cycle weights in coordinate `i : Fin j`. -/
noncomputable def uncutCycleSq {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (i : Fin j) : ℝ :=
  ∑ z₁ : TorusModel.X d l, ∑ z₂ : TorusModel.X d l,
    if (∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ (shiftA z₁ i)) ∧
       shiftA z₂ i ∈ CyclicFourierFejer.cycleFinset σ (shiftA z₁ i)
    then w z₁ * w z₂ else 0

lemma partTensor_nonneg {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (hw : ∀ z, 0 ≤ w z) (Pt : FinPart j)
    (s : Fin Pt.val.card → Fin k) : 0 ≤ partTensor σ T hT shiftA w Pt s := by
  unfold partTensor
  split_ifs
  · exact Finset.sum_nonneg fun z _ => by split_ifs; exact hw z; exact le_rfl
  · exact le_rfl

lemma partTensor_hollow {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (Pt : FinPart j)
    (s : Fin Pt.val.card → Fin k) (hni : ¬ Function.Injective s) :
    partTensor σ T hT shiftA w Pt s = 0 := by
  unfold partTensor; rw [ite_eq_right hni]

lemma partTensor_mul_liftPerm {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (Pt : FinPart j) (s : Fin Pt.val.card → Fin k) :
    partTensor (σ * BoxReconnectQ25.liftPerm T hT τ) T hT shiftA w Pt s =
      partTensor σ T hT shiftA w Pt s := by
  unfold partTensor
  simp_rw [inArc_mul_liftPerm]

lemma uncutCycleSq_mul_liftPerm {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T) (τ : Equiv.Perm (Fin k))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (i : Fin j) :
    uncutCycleSq (σ * BoxReconnectQ25.liftPerm T hT τ) T shiftA w i =
      uncutCycleSq σ T shiftA w i := by
  set σ' := σ * BoxReconnectQ25.liftPerm T hT τ
  have huncut_eq : ∀ v : TorusModel.X d l,
      (∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ' v) →
      CyclicFourierFejer.cycleFinset σ' v = CyclicFourierFejer.cycleFinset σ v := by
    intro v hv
    -- On an uncut cycle of `σ'`, `liftPerm T hT τ` fixes every point on the cycle, so `σ'` and `σ` agree on it!
    have hiter : ∀ m : ℕ, (σ' : TorusModel.X d l → TorusModel.X d l)^[m] v =
        (σ : TorusModel.X d l → TorusModel.X d l)^[m] v := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        -- `σ'^[m] v` is in `cycleFinset σ' v`, hence not in `range T`, so `liftPerm T hT τ` fixes it!
        have hnotT : ∀ s : Fin k, T s ≠ (σ' : TorusModel.X d l → TorusModel.X d l)^[m] v := by
          intro s heq
          apply hv s
          rw [heq]
          exact (CyclicFourierFejer.mem_cycleFinset_iff_exists_iterate σ' v _).mpr ⟨m, rfl⟩
        rw [← ih]
        change σ (BoxReconnectQ25.liftPerm T hT τ ((σ' : TorusModel.X d l → TorusModel.X d l)^[m] v)) = _
        rw [BoxReconnectQ25.liftPerm_apply_not_mem hT τ hnotT]
    ext u
    simp only [CyclicFourierFejer.mem_cycleFinset_iff_exists_iterate]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨m, (hiter m).symm⟩
    · rintro ⟨m, rfl⟩; exact ⟨m, hiter m⟩
  have huncut_iff : ∀ v : TorusModel.X d l,
      (∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ' v) ↔
      (∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ v) := by
    intro v
    have h1 : (∃ s : Fin k, T s ∈ CyclicFourierFejer.cycleFinset σ' v) ↔
        v ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ' T hT) := by
      rw [CutSegmentQ26.biUnion_inArc_eq]; simp
    have h2 : (∃ s : Fin k, T s ∈ CyclicFourierFejer.cycleFinset σ v) ↔
        v ∈ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT) := by
      rw [CutSegmentQ26.biUnion_inArc_eq]; simp
    have h3 : Finset.univ.biUnion (CutSegmentQ26.inArc σ' T hT) =
        Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT) := by
      congr 1; funext s; exact inArc_mul_liftPerm σ T hT τ s
    rw [h3] at h1
    have h4 := (h1.trans h2.symm).not
    simpa [not_exists] using h4
  unfold uncutCycleSq
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  by_cases h1 : ∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ' (shiftA z₁ i)
  · rw [huncut_eq (shiftA z₁ i) h1]
  · have h2 : ¬ (∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ (shiftA z₁ i)) :=
      fun h => h1 ((huncut_iff (shiftA z₁ i)).mpr h)
    simp [h1, h2]

/-- Bounding the marginal of `partTensor Pt` at block `b` by `coordSegWeight` for any `i₀ ∈ enum b`. -/
lemma partTensor_marginal_le_coordSegWeight {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (hw : ∀ z, 0 ≤ w z) (Pt : FinPart j)
    (b : Fin Pt.val.card) (i₀ : Fin j) (hi₀ : i₀ ∈ (partEnum Pt b).val) (x : Fin k) :
    (∑ s : Fin Pt.val.card → Fin k, if s b = x then partTensor σ T hT shiftA w Pt s else 0) ≤
      coordSegWeight σ T hT shiftA w i₀ x := by
  unfold partTensor coordSegWeight
  have h1 : (∑ s : Fin Pt.val.card → Fin k,
      if s b = x then
        (if Function.Injective s then
          ∑ z : TorusModel.X d l,
            if ∀ (c : Fin Pt.val.card), ∀ i ∈ (partEnum Pt c).val,
                shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s c)
            then w z else 0
        else 0)
      else 0) =
      ∑ z : TorusModel.X d l, ∑ s : Fin Pt.val.card → Fin k,
        if s b = x ∧ Function.Injective s ∧
          ∀ (c : Fin Pt.val.card), ∀ i ∈ (partEnum Pt c).val,
            shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s c)
        then w z else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsb : s b = x
    · by_cases hsinj : Function.Injective s
      · simp [hsb, hsinj]
      · simp [hsb, hsinj]
    · simp [hsb]
  rw [h1]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : shiftA z i₀ ∈ CutSegmentQ26.inArc σ T hT x
  · rw [ite_eq_left hz]
    -- At most ONE `s : Fin Pt.val.card → Fin k` can satisfy the condition for a fixed `z`!
    by_cases hex : ∃ s : Fin Pt.val.card → Fin k,
        s b = x ∧ Function.Injective s ∧
        ∀ (c : Fin Pt.val.card), ∀ i ∈ (partEnum Pt c).val,
          shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s c)
    · rcases hex with ⟨s₀, hs₀⟩
      rw [Finset.sum_eq_single s₀]
      · rw [ite_eq_left hs₀]
      · intro s _ hne
        rw [ite_eq_right]
        intro hs
        apply hne
        funext c
        obtain ⟨i_c, hic⟩ := Pt.property.1 (partEnum Pt c).val (partEnum Pt c).property
        exact inArc_unique σ T hT (hs.2.2 c i_c hic) (hs₀.2.2 c i_c hic)
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · rw [Finset.sum_eq_zero]
      · exact hw z
      · intro s _
        rw [ite_eq_right]
        intro hs
        exact hex ⟨s, hs⟩
  · rw [ite_eq_right hz]
    refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
    rw [ite_eq_right]
    intro hs
    exact hz (hs.1 ▸ hs.2.2 b i₀ hi₀)

/-- Decomposition of `∑ z, if ∀ i, shiftA z i ∈ I i then w z else 0` over `Pt : FinPart j`
when all `I i` are contained in `⋃_s inArc σ T hT s`. -/
lemma lhs_eq_sum_partTensor {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (hT : Function.Injective T)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ)
    (I : Fin j → Finset (TorusModel.X d l))
    (hI_cut : ∀ i, I i ⊆ Finset.univ.biUnion (CutSegmentQ26.inArc σ T hT)) :
    (∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0) =
      ∑ Pt : FinPart j, ∑ s : Fin Pt.val.card → Fin k,
        if Function.Injective s then
          ∑ z : TorusModel.X d l,
            if (∀ i, shiftA z i ∈ I i) ∧
               (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                  shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
            then w z else 0
        else 0 := by
  -- Swap `z` to the outside: for each `z` with `∀ i, shiftA z i ∈ I i`, there is a UNIQUE `(Pt, s)`.
  have hswap : (∑ Pt : FinPart j, ∑ s : Fin Pt.val.card → Fin k,
      if Function.Injective s then
        ∑ z : TorusModel.X d l,
          if (∀ i, shiftA z i ∈ I i) ∧
             (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
          then w z else 0
      else 0) =
      ∑ z : TorusModel.X d l, ∑ Pt : FinPart j, ∑ s : Fin Pt.val.card → Fin k,
        if Function.Injective s ∧ (∀ i, shiftA z i ∈ I i) ∧
           (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
              shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
        then w z else 0 := by
    have h1 : ∀ Pt : FinPart j,
        (∑ s : Fin Pt.val.card → Fin k,
          if Function.Injective s then
            ∑ z : TorusModel.X d l,
              if (∀ i, shiftA z i ∈ I i) ∧
                 (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                    shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
              then w z else 0
          else 0) =
        ∑ z : TorusModel.X d l, ∑ s : Fin Pt.val.card → Fin k,
          if Function.Injective s ∧ (∀ i, shiftA z i ∈ I i) ∧
             (∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val,
                shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s b))
          then w z else 0 := by
      intro Pt
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hsinj : Function.Injective s
      · simp [hsinj]
      · simp [hsinj]
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hzI : ∀ i, shiftA z i ∈ I i
  · rw [ite_eq_left hzI]
    have hcut : allInCut σ T hT shiftA z := by
      intro i
      rcases Finset.mem_biUnion.mp (hI_cut i (hzI i)) with ⟨s, _, hs⟩
      exact ⟨s, hs⟩
    let c : Fin j → Fin k := cutSegOf σ T hT shiftA z hcut
    let Pt₀ : FinPart j := fiberPart c
    let s₀ : Fin Pt₀.val.card → Fin k := fun b =>
      c (Pt₀.property.1 (partEnum Pt₀ b).val (partEnum Pt₀ b).property).choose
    have hs₀_mem : ∀ (b : Fin Pt₀.val.card), ∀ i ∈ (partEnum Pt₀ b).val, c i = s₀ b := by
      intro b i hi
      have hB : (partEnum Pt₀ b).val ∈ Finset.univ.image (fun t : Fin j => Finset.univ.filter (fun r : Fin j => c r = c t)) :=
        (partEnum Pt₀ b).property
      rcases Finset.mem_image.mp hB with ⟨i₁, _, heq⟩
      have h1 : i ∈ Finset.univ.filter (fun t : Fin j => c t = c i₁) := by rwa [heq]
      have h2 : (Pt₀.property.1 (partEnum Pt₀ b).val (partEnum Pt₀ b).property).choose ∈
          Finset.univ.filter (fun t : Fin j => c t = c i₁) := by
        have hspec := (Pt₀.property.1 (partEnum Pt₀ b).val (partEnum Pt₀ b).property).choose_spec
        rwa [heq]
      exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
    have hs₀_inj : Function.Injective s₀ := by
      intro b₁ b₂ heq
      apply (partEnum Pt₀).injective
      apply Subtype.ext
      have hB₁ : (partEnum Pt₀ b₁).val ∈ Finset.univ.image (fun t : Fin j => Finset.univ.filter (fun r : Fin j => c r = c t)) :=
        (partEnum Pt₀ b₁).property
      have hB₂ : (partEnum Pt₀ b₂).val ∈ Finset.univ.image (fun t : Fin j => Finset.univ.filter (fun r : Fin j => c r = c t)) :=
        (partEnum Pt₀ b₂).property
      rcases Finset.mem_image.mp hB₁ with ⟨i₁, _, heq₁⟩
      rcases Finset.mem_image.mp hB₂ with ⟨i₂, _, heq₂⟩
      have hi₁ : i₁ ∈ (partEnum Pt₀ b₁).val := by rw [← heq₁]; simp
      have hi₂ : i₂ ∈ (partEnum Pt₀ b₂).val := by rw [← heq₂]; simp
      have hc12 : c i₁ = c i₂ := by rw [hs₀_mem b₁ i₁ hi₁, hs₀_mem b₂ i₂ hi₂, heq]
      rw [← heq₁, ← heq₂]
      ext t; simp [hc12]
    have hs₀_arc : ∀ (b : Fin Pt₀.val.card), ∀ i ∈ (partEnum Pt₀ b).val,
        shiftA z i ∈ CutSegmentQ26.inArc σ T hT (s₀ b) := by
      intro b i hi
      rw [← hs₀_mem b i hi]
      exact mem_inArc_cutSegOf σ T hT shiftA z hcut i
    symm
    rw [Finset.sum_eq_single Pt₀]
    · rw [Finset.sum_eq_single s₀]
      · rw [ite_eq_left ⟨hs₀_inj, hzI, hs₀_arc⟩]
      · intro s _ hne
        rw [ite_eq_right]
        intro hs
        apply hne
        funext b
        obtain ⟨i_b, hib⟩ := Pt₀.property.1 (partEnum Pt₀ b).val (partEnum Pt₀ b).property
        exact inArc_unique σ T hT (hs.2.2 b i_b hib) (hs₀_arc b i_b hib)
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · intro Pt _ hPtne
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right]
      intro ⟨hsinj, _, hsarc⟩
      apply hPtne
      apply Subtype.ext
      -- Prove `Pt.val = Pt₀.val` since both are the fibers of `c`!
      have huniq : ∀ (b : Fin Pt.val.card), ∀ i ∈ (partEnum Pt b).val, c i = s b := fun b i hi =>
        inArc_unique σ T hT (mem_inArc_cutSegOf σ T hT shiftA z hcut i) (hsarc b i hi)
      ext B
      constructor
      · intro hB
        let b := (partEnum Pt).symm ⟨B, hB⟩
        have hBeq : (partEnum Pt b).val = B := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B, hB⟩)
        obtain ⟨i₀, hi₀⟩ := Pt.property.1 B hB
        have hci₀ : c i₀ = s b := huniq b i₀ (hBeq.symm ▸ hi₀)
        dsimp only [Pt₀, fiberPart]
        refine Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, ?_⟩
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hct
          obtain ⟨B', ⟨hB', htB'⟩, _⟩ := Pt.property.2 t
          let b' := (partEnum Pt).symm ⟨B', hB'⟩
          have hB'eq : (partEnum Pt b').val = B' := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B', hB'⟩)
          have hct' : c t = s b' := huniq b' t (hB'eq.symm ▸ htB')
          have hb_eq : b' = b := hsinj (hct'.symm.trans (hct.trans hci₀))
          have hBB' : B' = B := by rw [← hB'eq, hb_eq, hBeq]
          exact hBB' ▸ htB'
        · intro htB
          rw [huniq b t (hBeq.symm ▸ htB), hci₀]
      · intro hB
        dsimp only [Pt₀, fiberPart] at hB
        rcases Finset.mem_image.mp hB with ⟨i₀, _, rfl⟩
        obtain ⟨B', ⟨hB', hi₀B'⟩, _⟩ := Pt.property.2 i₀
        let b := (partEnum Pt).symm ⟨B', hB'⟩
        have hB'eq : (partEnum Pt b).val = B' := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B', hB'⟩)
        have hci₀ : c i₀ = s b := huniq b i₀ (hB'eq.symm ▸ hi₀B')
        have hEq : Finset.univ.filter (fun k : Fin j => c k = c i₀) = B' := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hct
            obtain ⟨B'', ⟨hB'', htB''⟩, _⟩ := Pt.property.2 t
            let b'' := (partEnum Pt).symm ⟨B'', hB''⟩
            have hB''eq : (partEnum Pt b'').val = B'' := congrArg Subtype.val ((partEnum Pt).apply_symm_apply ⟨B'', hB''⟩)
            have hct'' : c t = s b'' := huniq b'' t (hB''eq.symm ▸ htB'')
            have hb_eq : b'' = b := hsinj (hct''.symm.trans (hct.trans hci₀))
            have hBB'' : B'' = B' := by rw [← hB''eq, hb_eq, hB'eq]
            exact hBB'' ▸ htB''
          · intro htB'
            rw [huniq b t (hB'eq.symm ▸ htB'), hci₀]
        rwa [hEq]
    · intro h; exact absurd (Finset.mem_univ Pt₀) h
  · rw [ite_eq_right hzI]
    symm
    refine Finset.sum_eq_zero fun Pt _ => Finset.sum_eq_zero fun s _ => ?_
    simp [hzI]

/-- Telescoping bound on a product of `m` real numbers in `[0, B]`. -/
lemma abs_prod_sub_prod_le {m : ℕ} {B : ℝ} (hB : 0 ≤ B) (a c : Fin m → ℝ)
    (ha : ∀ i, |a i| ≤ B) (hc : ∀ i, |c i| ≤ B) :
    |∏ i : Fin m, a i - ∏ i : Fin m, c i| ≤ B ^ (m - 1) * ∑ i : Fin m, |a i - c i| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin m, a i.castSucc) * a (Fin.last m) -
        (∏ i : Fin m, c i.castSucc) * c (Fin.last m) =
        ((∏ i : Fin m, a i.castSucc) - (∏ i : Fin m, c i.castSucc)) * a (Fin.last m) +
        (∏ i : Fin m, c i.castSucc) * (a (Fin.last m) - c (Fin.last m)) := by ring
    rw [hsplit]
    have hprod_c : |∏ i : Fin m, c i.castSucc| ≤ B ^ m := by
      rw [Finset.abs_prod]
      have hB_nn : 0 ≤ B := le_trans (abs_nonneg (a (Fin.last m))) (ha (Fin.last m))
      have hle : ∀ (s : Finset (Fin m)), ∏ i ∈ s, |c i.castSucc| ≤ ∏ _i ∈ s, B := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          exact mul_le_mul (hc x.castSucc) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB_nn
      calc ∏ i : Fin m, |c i.castSucc|
          ≤ ∏ _i : Fin m, B := hle Finset.univ
        _ = B ^ m := by simp
    have hih := ih (fun i => a i.castSucc) (fun i => c i.castSucc)
      (fun i => ha i.castSucc) (fun i => hc i.castSucc)
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hBm : B ^ (m - 1) * B = B ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h1 : |((∏ i : Fin m, a i.castSucc) - (∏ i : Fin m, c i.castSucc)) * a (Fin.last m)| ≤
          B ^ m * ∑ i : Fin m, |a i.castSucc - c i.castSucc| := by
        rw [abs_mul]
        calc _ ≤ (B ^ (m - 1) * ∑ i : Fin m, |a i.castSucc - c i.castSucc|) * B :=
              mul_le_mul hih (ha _) (abs_nonneg _) (by positivity)
          _ = (B ^ (m - 1) * B) * ∑ i : Fin m, |a i.castSucc - c i.castSucc| := by ring
          _ = B ^ m * ∑ i : Fin m, |a i.castSucc - c i.castSucc| := by rw [hBm]
      have h2 : |(∏ i : Fin m, c i.castSucc) * (a (Fin.last m) - c (Fin.last m))| ≤
          B ^ m * |a (Fin.last m) - c (Fin.last m)| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hprod_c (abs_nonneg _)
      calc _ ≤ |((∏ i : Fin m, a i.castSucc) - (∏ i : Fin m, c i.castSucc)) * a (Fin.last m)| +
              |(∏ i : Fin m, c i.castSucc) * (a (Fin.last m) - c (Fin.last m))| := abs_add_le _ _
        _ ≤ B ^ m * ∑ i : Fin m, |a i.castSucc - c i.castSucc| +
            B ^ m * |a (Fin.last m) - c (Fin.last m)| := add_le_add h1 h2
        _ = B ^ m * ((∑ i : Fin m, |a i.castSucc - c i.castSucc|) + |a (Fin.last m) - c (Fin.last m)|) := by
            ring

/-- For an uncut cycle `C = cycleFinset σ' x`, any `I ⊆ C` satisfies
`∑_{z : shiftA z i ∈ I} w z ≤ Real.sqrt (uncutCycleSq σ' T shiftA w i)` (when `w ≥ 0`). -/
lemma uncut_arc_lhs_le_sqrt {d l k j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l)
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (hw : ∀ z, 0 ≤ w z)
    (i : Fin j) (x : TorusModel.X d l)
    (huncut : ∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ x)
    (I : Finset (TorusModel.X d l)) (hI : I ⊆ CyclicFourierFejer.cycleFinset σ x) :
    (∑ z : TorusModel.X d l, if shiftA z i ∈ I then w z else 0) ^ 2 ≤
      uncutCycleSq σ T shiftA w i := by
  have hle : (∑ z : TorusModel.X d l, if shiftA z i ∈ I then w z else 0) ≤
      ∑ z : TorusModel.X d l, if shiftA z i ∈ CyclicFourierFejer.cycleFinset σ x then w z else 0 :=
    Finset.sum_le_sum fun z _ => by
      by_cases h1 : shiftA z i ∈ I
      · rw [ite_eq_left h1, ite_eq_left (hI h1)]
      · rw [ite_eq_right h1]; split_ifs; exact hw z; exact le_rfl
  have hnn : 0 ≤ ∑ z : TorusModel.X d l, if shiftA z i ∈ I then w z else 0 :=
    Finset.sum_nonneg fun z _ => by split_ifs; exact hw z; exact le_rfl
  calc (∑ z : TorusModel.X d l, if shiftA z i ∈ I then w z else 0) ^ 2
      ≤ (∑ z : TorusModel.X d l, if shiftA z i ∈ CyclicFourierFejer.cycleFinset σ x then w z else 0) ^ 2 :=
        pow_le_pow_left₀ hnn hle 2
    _ = ∑ z₁ : TorusModel.X d l, ∑ z₂ : TorusModel.X d l,
          if shiftA z₁ i ∈ CyclicFourierFejer.cycleFinset σ x ∧
             shiftA z₂ i ∈ CyclicFourierFejer.cycleFinset σ x
          then w z₁ * w z₂ else 0 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        by_cases h1 : shiftA z₁ i ∈ CyclicFourierFejer.cycleFinset σ x <;>
          by_cases h2 : shiftA z₂ i ∈ CyclicFourierFejer.cycleFinset σ x <;> simp [h1, h2]
    _ ≤ uncutCycleSq σ T shiftA w i := by
        unfold uncutCycleSq
        refine Finset.sum_le_sum fun z₁ _ => Finset.sum_le_sum fun z₂ _ => ?_
        by_cases h12 : shiftA z₁ i ∈ CyclicFourierFejer.cycleFinset σ x ∧
            shiftA z₂ i ∈ CyclicFourierFejer.cycleFinset σ x
        · rw [ite_eq_left h12]
          have hcyc_eq : CyclicFourierFejer.cycleFinset σ (shiftA z₁ i) =
              CyclicFourierFejer.cycleFinset σ x :=
            CyclicFourierFejer.cycleFinset_eq_of_mem σ h12.1
          rw [ite_eq_left ⟨by rwa [hcyc_eq], by rw [hcyc_eq]; exact h12.2⟩]
        · rw [ite_eq_right h12]
          split_ifs
          · exact mul_nonneg (hw z₁) (hw z₂)
          · exact le_rfl

/-- Uncut arc cardinality bound: `|arcP d l σ x n| / V ≤ maxUncut σ T` whenever `x` is on an uncut cycle. -/
lemma uncut_arc_card_div_V_le {d l k : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (T : Fin k → TorusModel.X d l) (x : TorusModel.X d l) (n : ℕ)
    (huncut : ∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ x) :
    ((arcP d l σ x n).card : ℝ) / (TorusModel.V d l : ℝ) ≤ CutSegmentQ26.maxUncut σ T := by
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hsub : arcP d l σ x n ⊆ CyclicFourierFejer.cycleFinset σ x := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
    exact (CyclicFourierFejer.mem_cycleFinset_iff_exists_iterate σ x _).mpr ⟨m, rfl⟩
  have hcard : (arcP d l σ x n).card ≤ TorusModel.len d l σ x := by
    calc (arcP d l σ x n).card ≤ (CyclicFourierFejer.cycleFinset σ x).card := Finset.card_le_card hsub
      _ = TorusModel.len d l σ x := by
        rw [CyclicFourierFejer.card_cycleFinset, ← ArcDiscrepancyFejer.len_eq_cycleLen d l σ x]
  unfold CutSegmentQ26.maxUncut
  refine div_le_div_of_nonneg_right ?_ hV_pos.le
  have h2 : TorusModel.len d l σ x ≤
      (Finset.univ.filter (fun v : TorusModel.X d l =>
        ∀ s : Fin k, T s ∉ CyclicFourierFejer.cycleFinset σ v)).sup (TorusModel.len d l σ) :=
    Finset.le_sup (f := TorusModel.len d l σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, huncut⟩)
  exact_mod_cast hcard.trans h2

/-- Exact `h = 0` multi-arc deviation for fixed `σ`, site weights `w`, and target partition weights `μ`. -/
noncomputable def multiArcDev {d l j : ℕ} (σ : Equiv.Perm (TorusModel.X d l))
    (shiftA : TorusModel.X d l → Fin j → TorusModel.X d l)
    (w : TorusModel.X d l → ℝ) (η : ℝ) (μ : FinPart j → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (xs : Fin j → TorusModel.X d l) (ns : Fin j → ℕ),
    (∀ i, ns i ≤ TorusModel.len d l σ (xs i)) ∧
    let I : Fin j → Finset (TorusModel.X d l) := fun i => arcP d l σ (xs i) (ns i)
    v = |(∑ z : TorusModel.X d l, if ∀ i, shiftA z i ∈ I i then w z else 0) -
          ∑ Pt : FinPart j, μ Pt * ∏ B ∈ Pt.val,
            ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
              (η * (TorusModel.V d l : ℝ))|}

end TothWeightedMultipleArcs.MultiArcBound
