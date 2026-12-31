import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkBase

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

lemma gap_spec (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    1 ≤ gap root σ i ∧ gap root σ i ≤ len d l σ (root i) ∧
    (∃ j : Fin r, d0 σ (root i) (gap root σ i) = root j) ∧
    ∀ t : ℕ, 0 < t → t < gap root σ i → ∀ j : Fin r, d0 σ (root i) t ≠ root j := by
  exact outLen_spec σ root i

lemma gap_le (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    gap root σ i ≤ V d l :=
  (gap_spec root σ i).2.1.trans (len_spec d l σ (root i)).2.1

lemma gap_mem (root : Fin r → X d l) (σ : Perm (X d l)) (i : Fin r) :
    (gap root σ i : ℝ)/V d l ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos d l))).mpr (by exact_mod_cast gap_le root σ i)⟩

lemma residual_mem (root : Fin r → X d l) (σ : Perm (X d l)) (i : ℕ) :
    residual root σ i ∈ Set.Icc (0:ℝ) 1 := by
  unfold residual
  dsimp only
  refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (V_pos d l))).mpr (Nat.cast_le.mpr ?_)⟩
  apply Finset.sup_le
  intro j hj
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)

lemma d0_add (σ : Perm (X d l)) (x : X d l) (s t : ℕ) :
    d0 σ x (s+t) = d0 σ (d0 σ x s) t := by
  unfold d0
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma lifted_until {T : Fin k → X d l} (hT : Function.Injective T) (τ : Perm (Fin k))
    {σ : Perm (X d l)} {x : X d l} {t : ℕ}
    (h : ∀ u, u < t → d0 σ x u ∉ Set.range T) :
    d0 (σ * liftPerm T hT τ) x t = d0 σ x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [d0_add, d0_add σ x]
    rw [ih fun u hu => h u (Nat.lt_succ_of_lt hu)]
    change σ (liftPerm T hT τ (d0 σ x t)) = σ (d0 σ x t)
    rw [liftPerm_apply_not_mem hT τ (fun j hj => h t (Nat.lt_succ_self _) ⟨j,hj⟩)]

lemma safe_d {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k))
    (i : Fin r) (t : ℕ) (ht : t ≤ cut) :
    d0 (σ * liftPerm T hT τ) (root i) t = d0 σ (root i) t :=
  lifted_until hT τ fun s hs => h.1 i s (hs.le.trans ht)

lemma gap_agree {root : Fin r → X d l} {cut : ℕ} {σ σ' : Perm (X d l)}
    (i : Fin r) (h : ∀ t ≤ cut, d0 σ' (root i) t = d0 σ (root i) t)
    (hg : gap root σ i ≤ cut) :
    gap root σ' i = gap root σ i := by
  obtain ⟨ha, _, ⟨j,hj⟩, hn⟩ := gap_spec root σ i
  obtain ⟨ha', _, ⟨j',hj'⟩, hn'⟩ := gap_spec root σ' i
  rcases lt_trichotomy (gap root σ' i) (gap root σ i) with hlt | he | hgt
  · exact (hn _ ha' hlt j' ((h _ (hlt.le.trans hg)).symm.trans hj')).elim
  · exact he
  · exact (hn' _ ha hgt j ((h _ hg).trans hj)).elim

lemma safe_short {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k)) (i : Fin r) :
    gap root (σ * liftPerm T hT τ) i ≤ cut ↔ gap root σ i ≤ cut := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · exact (gap_agree i (fun t ht => (safe_d hT h τ i t ht).symm) hi).trans_le hi
  · exact (gap_agree i (safe_d hT h τ i) hi).trans_le hi

lemma safe_J {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (τ : Perm (Fin k)) :
    J root cut (σ * liftPerm T hT τ) = J root cut σ := by
  funext i j
  unfold J ends
  simp only [safe_short hT h τ]
  by_cases hi : gap root σ i ≤ cut
  · rw [gap_agree i (safe_d hT h τ i) hi, safe_d hT h τ i _ hi]
    congr 1
  · simp [hi]

lemma safe_event {root : Fin r → X d l} {cut : ℕ} {σ : Perm (X d l)} {T : Fin k → X d l}
    (hT : Function.Injective T) (h : Safe root cut σ T) (a b : Fin m → Fin r) (τ : Perm (Fin k)) :
    event root cut a b (σ * liftPerm T hT τ) ↔ event root cut a b σ := by
  unfold event
  simp only [safe_J hT h τ, ← not_le, safe_short hT h τ]

lemma seg_sqrt (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) (j : Fin k) :
    segWeight σ T hT j ≤ Real.sqrt (∑ i : Fin k, (segWeight σ T hT i)^2) :=
  (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (single_le_sum (f := fun i => (segWeight σ T hT i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))))

lemma gap_no_cut {root : Fin r → X d l} (σ : Perm (X d l)) (T : Fin k → X d l)
    (hT : Function.Injective T) (i : Fin r)
    (h : ∀ t : ℕ, t < gap root σ i → d0 σ (root i) t ∉ Set.range T) :
    (gap root σ i : ℝ) / V d l ≤
       maxUncut σ T + Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) := by
  by_cases hx : ∃ j, T j ∈ cycleFinset σ (root i)
  · have hmem : root i ∈ (univ : Finset (Fin k)).biUnion (inArc σ T hT) := by
      rw [biUnion_inArc_eq]
      exact mem_filter.mpr ⟨mem_univ _, hx⟩
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
    obtain ⟨u,hu,hu'⟩ := mem_image.mp hj
    have hle := (mem_Icc.mp hu).2
    have hw : d0 σ (root i) (inLen σ T hT j - u) = T j := by
      rw [← hu']
      change d0 σ (d0 σ _ u) _ = _
      rw [← d0_add, Nat.add_sub_of_le hle]
      exact iterate_inLen_eq σ T hT j
    have hlen : gap root σ i ≤ inLen σ T hT j := by
      by_contra! he
      exact h _ (lt_of_le_of_lt (Nat.sub_le _ _) he) ⟨j,hw.symm⟩
    have hg : (gap root σ i : ℝ) / V d l ≤ segWeight σ T hT j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
    exact hg.trans ((seg_sqrt σ T hT j).trans
      (le_add_of_nonneg_left (by unfold maxUncut; positivity)))
  · refine le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _)
    unfold maxUncut
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    exact (gap_spec root σ i).2.1.trans (le_sup (f := len d l σ) (mem_filter.mpr
      ⟨mem_univ _, fun j hj => hx ⟨j,hj⟩⟩))

end
end Mark783
