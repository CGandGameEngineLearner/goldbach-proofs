import Conjectures.Cuts.Refute79862646144ed6bb44188e94.TilePatterns
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of the field patterns

A compact family of witnesses allows projection of closed constraints.
For the field inequalities we first fix the onset and intersect over all
later windows. We then take the countable union over onsets. This keeps
one continuum for all the windows. No measurable choice of a continuum
is needed. The final lemma only requires spatial continuity of the fields
and measurability at each fixed spatial coordinate.
-/

open Set TopologicalSpace MeasureTheory Filter Metric

namespace Peres

/-- Compactness of each witness and of their family in the Vietoris space. -/
def IsCompactPattern (D : Pattern) : Prop :=
  (∀ C ∈ D, IsCompact C) ∧ IsCompact {K : Compacts ℂ | (K : Set ℂ) ∈ D}

private theorem isClosed_connected_compacts :
    IsClosed {K : Compacts ℂ | IsConnected (K : Set ℂ)} := by
  simpa only [Metric.diam_nonneg, and_true] using isClosed_connected_diam_ge 0

theorem isCompactPattern_central : IsCompactPattern central := by
  refine ⟨fun _ hc => hc.1, ?_⟩
  apply (Compacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0 : ℂ) 2)).of_isClosed_subset
    _ (fun _ h => Macroscopic.central_inside h)
  let box := {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1 / 8}
  have hbox : IsClosed box := by
    unfold box
    rw [Set.ofPred_and]
    exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  have h₁ : IsClosed {z : ℂ | z.re = -1} := isClosed_eq Complex.continuous_re continuous_const
  have h₂ : IsClosed {z : ℂ | z.re = 1} := isClosed_eq Complex.continuous_re continuous_const
  have h := isClosed_connected_compacts.inter
    ((Compacts.isClosed_subsets_of_isClosed hbox).inter
      ((Compacts.isClosed_inter_nonempty_of_isClosed h₁).inter
        (Compacts.isClosed_inter_nonempty_of_isClosed h₂)))
  refine Eq.mp (congrArg IsClosed ?_) h
  ext K
  exact ⟨fun ⟨hc, hb, hx, hy⟩ => ⟨K.isCompact, hc, fun _ hz => hb hz, hx, hy⟩,
    fun ⟨_, hc, hb, hx, hy⟩ => ⟨hc, fun z hz => hb z hz, hx, hy⟩⟩

/-- The test for a separator is closed even though the original
definition quantifies over noncompact sets. -/
theorem isClosed_separates_compacts (I O : Set ℂ) :
    IsClosed {K : Compacts ℂ | Frame.Separates (K : Set ℂ) I O} := by
  let test := fun C : Set ℂ =>
    IsCompact C ∧ IsPreconnected C ∧ (C ∩ I).Nonempty ∧ (C ∩ O).Nonempty
  have ht : IsClosed {K : Compacts ℂ | ∀ C, test C → ((K : Set ℂ) ∩ C).Nonempty} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun C => ?_
    by_cases h : test C
    · simp only [h, true_implies]
      exact Compacts.isClosed_inter_nonempty_of_isClosed h.1.isClosed
    · simp only [h, false_implies]
      exact isClosed_const
  refine Eq.mp (congrArg IsClosed ?_) ht
  ext K
  rw [mem_ofPred_eq, mem_ofPred_eq, separates_iff_compact_tests K.isCompact.isClosed]
  exact ⟨fun h C hk hc hi ho => h C ⟨hk, hc, hi, ho⟩,
    fun h C he => h C he.1 he.2.1 he.2.2.1 he.2.2.2⟩

theorem isCompactPattern_roundBand (o : ℂ) (r R : ℝ) :
    IsCompactPattern (roundBand o r R) := by
  refine ⟨fun _ hc => hc.1, ?_⟩
  refine (Compacts.isCompact_subsets_of_isCompact (isCompact_closedBall o R)).of_isClosed_subset
    ?_ (fun _ h => h.2.2.1.trans sdiff_subset)
  have hband : IsClosed (closedBall o R \ ball o r) := isClosed_closedBall.sdiff isOpen_ball
  have h := isClosed_connected_compacts.inter
    ((Compacts.isClosed_subsets_of_isClosed hband).inter
      (isClosed_separates_compacts (ball o r) (closedBall o R)ᶜ))
  refine Eq.mp (congrArg IsClosed ?_) h
  ext K
  exact ⟨fun hc => ⟨K.isCompact, hc⟩, fun hc => hc.2⟩

theorem isCompactPattern_innerBand : IsCompactPattern innerBand := isCompactPattern_roundBand _ _ _
theorem isCompactPattern_outerBand : IsCompactPattern outerBand := isCompactPattern_roundBand _ _ _
theorem isCompactPattern_localBand : IsCompactPattern localBand := isCompactPattern_roundBand _ _ _

namespace IsCompactPattern

variable {D : Pattern}

/-- Closed witness condition for any set-valued map with a closed graph. -/
theorem isClosed_witnessed (hD : IsCompactPattern D) {X : Type*} [TopologicalSpace X]
    {S : X → Set ℂ} (hs : IsClosed {p : X × ℂ | p.2 ∈ S p.1}) :
    IsClosed {x : X | witnessed D (S x)} := by
  let W := {K : Compacts ℂ | (K : Set ℂ) ∈ D}
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp hD.2
  let Φ := fun p : X × W => ({p.1} : Compacts X) ×ˢ p.2.val
  have hΦ : Continuous Φ := Compacts.continuous_prod.comp
    ((Compacts.continuous_singleton.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have h := isClosedMap_fst_of_compactSpace _
    ((Compacts.isClosed_subsets_of_isClosed hs).preimage hΦ)
  refine Eq.mp (congrArg IsClosed ?_) h
  ext x
  constructor
  · rintro ⟨⟨x, K⟩, hK, rfl⟩
    refine ⟨(K.val : Set ℂ), K.property, ?_⟩
    intro z hz
    exact hK (show (x, z) ∈ (Φ (x, K) : Set (X × ℂ)) from ⟨mem_singleton x, hz⟩)
  · rintro ⟨C, hc, hsub⟩
    let K : W := ⟨⟨C, hD.1 C hc⟩, hc⟩
    refine ⟨(x, K), ?_, rfl⟩
    change ({x} : Set X) ×ˢ C ⊆ {p : X × ℂ | p.2 ∈ S p.1}
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    obtain rfl : y = x := hy
    exact hsub hz

/-- In particular the event is Borel for a pair of compact sets with
their Vietoris topology. -/
theorem isClosed_pair (hD : IsCompactPattern D) :
    IsClosed {x : Compacts ℂ × Compacts ℂ |
      witnessed D ((x.1 : Set ℂ) ∩ (x.2 : Set ℂ))} := by
  apply hD.isClosed_witnessed
  have h₁ : IsClosed {p : (Compacts ℂ × Compacts ℂ) × ℂ |
      ({p.2} : Compacts ℂ) ≤ p.1.1} :=
    isClosed_le (Compacts.continuous_singleton.comp continuous_snd) continuous_fst.fst
  have h₂ : IsClosed {p : (Compacts ℂ × Compacts ℂ) × ℂ |
      ({p.2} : Compacts ℂ) ≤ p.1.2} :=
    isClosed_le (Compacts.continuous_singleton.comp continuous_snd) continuous_fst.snd
  simp_rw [Compacts.singleton_le_iff] at h₁ h₂
  exact h₁.inter h₂

/-- A fixed allowance gives a countable union of closed sets for jointly
continuous windows. The index of the union is the common onset. -/
theorem isFσ_display (hD : IsCompactPattern D) {X : Type*} [TopologicalSpace X]
    {H G : Windows X} (hH : ∀ n t, Continuous (fun p : X × ℂ => H p.1 n t p.2))
    (hG : ∀ n t, Continuous (fun p : X × ℂ => G p.1 n t p.2)) (L : ℝ) :
    ∃ A : ℕ → Set X, (∀ n, IsClosed (A n)) ∧ display D H G L = ⋃ n, A n := by
  let S := fun (N : ℕ) (x : X) =>
    {z : ℂ | ∀ n ≥ N, ∀ t ∈ Residual.shifts n, |G x n t z| - L ≤ H x n t z}
  have hs : ∀ N, IsClosed {p : X × ℂ | p.2 ∈ S N p.1} := by
    intro N
    change IsClosed {p : X × ℂ | ∀ n ≥ N, ∀ t ∈ Residual.shifts n,
      |G p.1 n t p.2| - L ≤ H p.1 n t p.2}
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le ((hG n t).abs.sub continuous_const) (hH n t)
  refine ⟨fun N => {x : X | witnessed D (S N x)}, fun N => hD.isClosed_witnessed (hs N), ?_⟩
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨C, hc, he⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    exact ⟨N, C, hc, fun z hz n hn t ht => hN n hn t ht z hz⟩
  · rintro ⟨N, C, hc, hsub⟩
    exact ⟨C, hc, eventually_atTop.mpr ⟨N, fun n hn t ht z hz => hsub hz n hn t ht⟩⟩

private abbrev Fields := ℕ → ℤ → ContinuousMap ℂ ℝ

/-- Each realization need only be continuous in space. The underlying
measurable sample space need not carry any topology. -/
theorem measurable_display (hD : IsCompactPattern D) {X : Type*} [MeasurableSpace X]
    {H G : Windows X}
    (hcH : ∀ x n t, Continuous (H x n t)) (hcG : ∀ x n t, Continuous (G x n t))
    (hmH : ∀ n t z, Measurable (fun x => H x n t z))
    (hmG : ∀ n t z, Measurable (fun x => G x n t z)) (L : ℝ) :
    MeasurableSet (display D H G L) := by
  let f := fun x n t => (⟨H x n t, hcH x n t⟩ : ContinuousMap ℂ ℝ)
  let g := fun x n t => (⟨G x n t, hcG x n t⟩ : ContinuousMap ℂ ℝ)
  have hf : Measurable f := Measurable.of_eval fun n => Measurable.of_eval fun t =>
    ContinuousMap.measurable_iff_eval.mpr (hmH n t)
  have hg : Measurable g := Measurable.of_eval fun n => Measurable.of_eval fun t =>
    ContinuousMap.measurable_iff_eval.mpr (hmG n t)
  let U : Windows (Fields × Fields) := fun x n t z => x.1 n t z
  let V : Windows (Fields × Fields) := fun x n t z => x.2 n t z
  have hU : ∀ n t, Continuous (fun p : (Fields × Fields) × ℂ => U p.1 n t p.2) := by
    intro n t
    unfold U
    fun_prop
  have hV : ∀ n t, Continuous (fun p : (Fields × Fields) × ℂ => V p.1 n t p.2) := by
    intro n t
    unfold V
    fun_prop
  obtain ⟨A, hA, he⟩ := hD.isFσ_display hU hV L
  have h : MeasurableSet (display D U V L) := by
    rw [he]
    exact MeasurableSet.iUnion fun n => (hA n).measurableSet
  exact h.preimage (hf.prodMk hg)

end IsCompactPattern
end Peres
