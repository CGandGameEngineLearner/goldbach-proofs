import Conjectures.Cuts.Refute79862646144ed6bb44188e94.PatternMeasurability

/-!
# Sign patterns requiring only local field data

Regularizations in a bounded domain may be defined arbitrarily away
from the pattern. We need continuity and pointwise measurability only
on its compact spatial band, and only for the admissible shifts at
sufficiently large mesh indices. In particular no field in the hole of
the unit annulus enters the proof.
-/

noncomputable section
open Set Topology TopologicalSpace MeasureTheory Filter Metric

namespace Peres.PatternWindows

variable {X : Type*} [MeasurableSpace X] {S : Set ℂ} {D : Pattern} {H G : Windows X}

/-- One onset works for all the admissible shifts and all samples.
This assumption is only on the spatial domain used by the pattern. -/
def RegularOn (S : Set ℂ) (H : Windows X) : Prop :=
  ∀ᶠ n in atTop, ∀ t ∈ Residual.shifts n, (∀ x, ContinuousOn (H x n t) S) ∧
    ∀ z ∈ S, Measurable (fun x => H x n t z)

theorem RegularOn.neg (hh : RegularOn S H) : RegularOn S (-H) :=
  hh.mono fun _ hn t ht =>
    ⟨fun x => ((hn t ht).1 x).neg, fun z hz => ((hn t ht).2 z hz).neg⟩

private abbrev Fields (S : Set ℂ) := ℕ → ℤ → ContinuousMap S ℝ

/-- Fill unused windows with zero in the auxiliary function space. -/
private theorem represent [CompactSpace S] (hh : RegularOn S H) :
    ∃ f : X → Fields S, Measurable f ∧
      ∀ᶠ n in atTop, ∀ t ∈ Residual.shifts n, ∀ x, ∀ z : S, f x n t z = H x n t z := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  let f : X → Fields S := fun x n t =>
    if h : N ≤ n ∧ t ∈ Residual.shifts n then
      ⟨fun z => H x n t z, ((hN n h.1 t h.2).1 x).domRestrict⟩
    else 0
  refine ⟨f, ?_, ?_⟩
  · refine Measurable.of_eval fun n => Measurable.of_eval fun t =>
      ContinuousMap.measurable_iff_eval.mpr fun z => ?_
    by_cases h : N ≤ n ∧ t ∈ Residual.shifts n
    · simp only [f, dite_eq_left h]
      exact (hN n h.1 t h.2).2 z z.property
    · simp only [f, dite_eq_right h]
      exact measurable_const
  · filter_upwards [eventually_ge_atTop N] with n hn t ht x z
    simp only [f, dite_eq_left (And.intro hn ht)]
    rfl

/-- Spatially admissible points satisfying all the inequalities from
one fixed onset onward. -/
private def allowed (L : ℝ) (N : ℕ) (p : Fields S × Fields S) : Set ℂ :=
  Subtype.val '' {z : S | ∀ n ≥ N, ∀ t ∈ Residual.shifts n,
    |p.2 n t z| - L ≤ p.1 n t z}

/-- The closed embedding of the spatial band into the plane allows
projection without a continuous extension through a hole. -/
private theorem closed_allowed [CompactSpace S] (hS : IsClosed S) (L : ℝ) (N : ℕ) :
    IsClosed {p : (Fields S × Fields S) × ℂ | p.2 ∈ allowed L N p.1} := by
  let T := {p : (Fields S × Fields S) × S | ∀ n ≥ N, ∀ t ∈ Residual.shifts n,
    |p.1.2 n t p.2| - L ≤ p.1.1 n t p.2}
  have hT : IsClosed T := by
    unfold T
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le ?_ ?_
    · fun_prop
    · fun_prop
  have hmap : IsClosedEmbedding (Prod.map (id : Fields S × Fields S → Fields S × Fields S)
      (Subtype.val : S → ℂ)) := IsClosedEmbedding.id.prodMap hS.isClosedEmbedding_subtypeVal
  refine Eq.mp (congrArg IsClosed ?_) (hmap.isClosedMap T hT)
  ext p
  constructor
  · rintro ⟨⟨q, z⟩, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨(p.1, z), hz, Prod.ext rfl he⟩

/-- Joint continuity in the field sample and the spatial variable is
unnecessary. Continuity in space and pointwise measurability on the
compact band, only for sufficiently late admissible windows, suffice. -/
theorem measurable_display (hD : IsCompactPattern D) (hS : IsCompact S)
    (hs : ∀ C ∈ D, C ⊆ S) (hh : RegularOn S H) (hg : RegularOn S G) (L : ℝ) :
    MeasurableSet (display D H G L) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨f, hf, hef⟩ := represent hh
  obtain ⟨g, hg', heg⟩ := represent hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hef.and heg)
  let F := fun x => (f x, g x)
  let A := ⋃ m : ℕ, {p : Fields S × Fields S | witnessed D (allowed L m p)}
  have hA : MeasurableSet A := MeasurableSet.iUnion fun m =>
    (hD.isClosed_witnessed (S := allowed L m) (closed_allowed hS.isClosed L m)).measurableSet
  have he : display D H G L = F ⁻¹' A := by
    ext x
    rw [mem_preimage, show F x = (f x, g x) from rfl]
    unfold A
    rw [mem_iUnion]
    constructor
    · rintro ⟨C, hC, hvalid⟩
      obtain ⟨m, hm⟩ := eventually_atTop.mp hvalid
      refine ⟨max N m, C, hC, ?_⟩
      intro z hz
      let w : S := ⟨z, hs C hC hz⟩
      refine ⟨w, ?_, rfl⟩
      intro n hn t ht
      obtain ⟨hnf, hng⟩ := hN n ((le_max_left _ _).trans hn)
      change |g x n t w| - L ≤ f x n t w
      rw [hnf t ht, hng t ht]
      exact hm n ((le_max_right _ _).trans hn) t ht z hz
    · rintro ⟨m, C, hC, hvalid⟩
      refine ⟨C, hC, eventually_atTop.mpr ⟨max N m, ?_⟩⟩
      intro n hn t ht z hz
      obtain ⟨w, hw, rfl⟩ := hvalid hz
      obtain ⟨hnf, hng⟩ := hN n ((le_max_left _ _).trans hn)
      have h : |g x n t w| - L ≤ f x n t w := hw n ((le_max_right _ _).trans hn) t ht
      rwa [hnf t ht, hng t ht] at h
  rw [he]
  exact hA.preimage (hf.prodMk hg')

/-- The three global patterns are supported in the radius-three disk. -/
theorem measurable_macroscopic (hh : RegularOn (closedBall 0 3) H)
    (hg : RegularOn (closedBall 0 3) G) (L : ℝ) :
    MeasurableSet (display central H G L) ∧
    MeasurableSet (display innerBand (-H) G L) ∧
    MeasurableSet (display outerBand (-H) G L) := by
  have hd := closedBall_subset_closedBall (x := (0:ℂ)) (by norm_num : (2:ℝ) ≤ 3)
  have hk := isCompact_closedBall (0:ℂ) 3
  exact ⟨measurable_display isCompactPattern_central hk
      (fun _ h => (Macroscopic.central_inside h).trans hd) hh hg L,
    measurable_display isCompactPattern_innerBand hk
      (fun _ h => (Macroscopic.inner_inside h).trans hd) hh.neg hg L,
    measurable_display isCompactPattern_outerBand hk
      (fun _ h => h.2.2.1.trans sdiff_subset) hh.neg hg L⟩

/-- Both signs of the local pattern use only data on the closed
annular band, which lies strictly inside the rescaled domain. -/
theorem measurable_local
    (hh : RegularOn (closedBall 0 3 \ ball 0 2) H)
    (hg : RegularOn (closedBall 0 3 \ ball 0 2) G) (L : ℝ) :
    MeasurableSet (display localBand H G L ∩ display localBand (-H) G L) := by
  have hk : IsCompact (closedBall (0 : ℂ) 3 \ ball 0 2) :=
    (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  exact (measurable_display isCompactPattern_localBand hk (fun _ h => h.2.2.1) hh hg L).inter
    (measurable_display isCompactPattern_localBand hk (fun _ h => h.2.2.1) hh.neg hg L)

end Peres.PatternWindows
end
