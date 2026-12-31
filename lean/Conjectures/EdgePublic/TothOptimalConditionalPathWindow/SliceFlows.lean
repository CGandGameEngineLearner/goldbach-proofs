import Mathlib
import Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
import Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices
import Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion
import Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence
import Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureSchur
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat

open scoped BigOperators Matrix Classical

namespace TothOCW
noncomputable section

/-! ## Section 1: Discrete probability measures on `SwCfg` and `Fin k` -/

/-- Discrete probability measure on `SwCfg d L N hd` induced by `cfgMass β q`. -/
def cfgMeasure {d L N : ℕ} [NeZero L] {hd : 0 < d} (β q : ℝ) :
    @MeasureTheory.Measure (SwCfg d L N hd) (⊤ : MeasurableSpace _) :=
  letI : MeasurableSpace (SwCfg d L N hd) := ⊤
  MeasureTheory.Measure.sum
    (fun ω => ENNReal.ofReal (cfgMass β q ω) • MeasureTheory.Measure.dirac ω)

lemma cfgMass_sum_eq_one {d L N : ℕ} [NeZero L] {hd : 0 < d} (β q : ℝ) :
    ∑ ω : SwCfg d L N hd, cfgMass β q ω = 1 := by
  unfold cfgMass
  rw [← Fintype.prod_sum (fun (j : SwIdx d L N hd) (b : Bool) =>
    if b then swProb β q j else 1 - swProb β q j)]
  exact Finset.prod_eq_one (fun j _ => by simp)

lemma cfgMeasure_apply {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : Set (SwCfg d L N hd)) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤;
      (cfgMeasure (L := L) (N := N) (hd := hd) β q) s) =
      ENNReal.ofReal (∑ ω : SwCfg d L N hd, if ω ∈ s then cfgMass β q ω else 0) := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  have hs : MeasurableSet s := trivial
  unfold cfgMeasure
  rw [MeasureTheory.Measure.sum_apply _ hs, tsum_fintype]
  have hterm : ∀ ω : SwCfg d L N hd,
      (ENNReal.ofReal (cfgMass β q ω) • MeasureTheory.Measure.dirac ω) s =
        ENNReal.ofReal (if ω ∈ s then cfgMass β q ω else 0) := by
    intro ω
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hs]
    by_cases h : ω ∈ s <;> simp [h]
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => by
    split_ifs <;> [exact cfgMass_nonneg hβ hN hq0 hq1 ω; exact le_rfl])]

lemma cfgMeasure_isProb {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    @MeasureTheory.IsProbabilityMeasure (SwCfg d L N hd) (⊤ : MeasurableSpace _) (cfgMeasure β q) := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  refine ⟨?_⟩
  rw [cfgMeasure_apply hβ hN hq0 hq1 Set.univ]
  simp [cfgMass_sum_eq_one]

lemma cfgMeasure_toReal_set {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : SwCfg d L N hd → Prop) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤;
      ((cfgMeasure (L := L) (N := N) (hd := hd) β q) {ω | P ω}).toReal) =
      cfgProb (L := L) (N := N) (hd := hd) β q P := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  rw [cfgMeasure_apply hβ hN hq0 hq1 {ω | P ω}]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun ω _ => by
    split_ifs <;> [exact cfgMass_nonneg hβ hN hq0 hq1 ω; exact le_rfl]))]
  unfold cfgProb
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : P ω <;> simp [h]

lemma cfgMeasure_integrable {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : SwCfg d L N hd → ℝ) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤;
      MeasureTheory.Integrable f (cfgMeasure (L := L) (N := N) (hd := hd) β q)) := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  have := cfgMeasure_isProb (L := L) (N := N) (hd := hd) hβ hN hq0 hq1
  exact MeasureTheory.Integrable.of_finite

lemma cfgMeasure_integral {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : SwCfg d L N hd → ℝ) :
    (letI : MeasurableSpace (SwCfg d L N hd) := ⊤;
      ∫ ω, f ω ∂(cfgMeasure (L := L) (N := N) (hd := hd) β q)) =
      cfgExp (L := L) (N := N) (hd := hd) β q f := by
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  have := cfgMeasure_isProb (L := L) (N := N) (hd := hd) hβ hN hq0 hq1
  rw [MeasureTheory.integral_fintype (cfgMeasure_integrable hβ hN hq0 hq1 f)]
  unfold cfgExp
  apply Finset.sum_congr rfl; intro ω _
  rw [MeasureTheory.Measure.real_def, smul_eq_mul, cfgMeasure_apply hβ hN hq0 hq1 {ω}]
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [ENNReal.toReal_ofReal (cfgMass_nonneg hβ hN hq0 hq1 ω)]

/-- Uniform discrete probability measure on `Fin k` for `0 < k`. -/
def finProbMeasure (k : ℕ) : @MeasureTheory.Measure (Fin k) (⊤ : MeasurableSpace _) :=
  letI : MeasurableSpace (Fin k) := ⊤
  MeasureTheory.Measure.sum
    (fun u => ENNReal.ofReal (1 / (k : ℝ)) • MeasureTheory.Measure.dirac u)

lemma finProbMeasure_apply {k : ℕ} (s : Set (Fin k)) :
    (letI : MeasurableSpace (Fin k) := ⊤;
      (finProbMeasure k) s) =
      ENNReal.ofReal (∑ u : Fin k, if u ∈ s then (1 / (k : ℝ)) else 0) := by
  let : MeasurableSpace (Fin k) := ⊤
  have hs : MeasurableSet s := trivial
  unfold finProbMeasure
  rw [MeasureTheory.Measure.sum_apply _ hs, tsum_fintype]
  have hterm : ∀ u : Fin k,
      (ENNReal.ofReal (1 / (k : ℝ)) • MeasureTheory.Measure.dirac u) s =
        ENNReal.ofReal (if u ∈ s then 1 / (k : ℝ) else 0) := by
    intro u
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hs]
    by_cases h : u ∈ s <;> simp [h]
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => by split_ifs <;> positivity)]

lemma finProbMeasure_isProb {k : ℕ} (hk : 0 < k) :
    @MeasureTheory.IsProbabilityMeasure (Fin k) (⊤ : MeasurableSpace _) (finProbMeasure k) := by
  let : MeasurableSpace (Fin k) := ⊤
  refine ⟨?_⟩
  rw [finProbMeasure_apply Set.univ]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [hk0]

lemma finProbMeasure_integrable {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    (letI : MeasurableSpace (Fin k) := ⊤;
      MeasureTheory.Integrable f (finProbMeasure k)) := by
  let : MeasurableSpace (Fin k) := ⊤
  have := finProbMeasure_isProb hk
  exact MeasureTheory.Integrable.of_finite

lemma finProbMeasure_integral {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    (letI : MeasurableSpace (Fin k) := ⊤;
      ∫ u, f u ∂(finProbMeasure k)) =
      (∑ u : Fin k, f u) / (k : ℝ) := by
  let : MeasurableSpace (Fin k) := ⊤
  have := finProbMeasure_isProb hk
  rw [MeasureTheory.integral_fintype (finProbMeasure_integrable hk f)]
  have hterm : ∀ u : Fin k, (finProbMeasure k).real {u} • f u = (1 / (k : ℝ)) * f u := by
    intro u
    rw [MeasureTheory.Measure.real_def, smul_eq_mul, finProbMeasure_apply {u}]
    simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-! ## Section 2: Avoidance probability bound, continuity, and `q = 1` vanishing -/

lemma cfgProb_blockedEAt_continuous {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) :
    Continuous (fun q : ℝ =>
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => T₀ ⊆ blockedEAt hL hd hN s₀ ω)) := by
  have hmass_cont : ∀ ω : SwCfg d L N hd, Continuous (fun q : ℝ => cfgMass β q ω) := by
    intro ω
    unfold cfgMass
    have hprod_cont : ∀ (t : Finset (SwIdx d L N hd)),
        Continuous (fun q : ℝ => ∏ j ∈ t,
          if ω j then swProb β q j else 1 - swProb β q j) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        change Continuous (fun _ : ℝ => (1 : ℝ))
        exact continuous_const
      | insert j t hj ihp =>
        simp_rw [Finset.prod_insert hj]
        have hfac : Continuous (fun q : ℝ =>
            if ω j then swProb β q j else 1 - swProb β q j) := by
          cases j with
          | inl e => simp only [swProb]; exact continuous_const
          | inr x =>
            cases h : ω (Sum.inr x)
            · have : (fun q : ℝ => if (false : Bool) then swProb (N := N) (hd := hd) β q (Sum.inr x : SwIdx d L N hd)
                  else 1 - swProb (N := N) (hd := hd) β q (Sum.inr x : SwIdx d L N hd)) =
                  fun q => 1 - q := funext (fun q => by simp [swProb])
              rw [this]; exact continuous_const.sub continuous_id
            · have : (fun q : ℝ => if (true : Bool) then swProb (N := N) (hd := hd) β q (Sum.inr x : SwIdx d L N hd)
                  else 1 - swProb (N := N) (hd := hd) β q (Sum.inr x : SwIdx d L N hd)) =
                  fun q => q := funext (fun q => by simp [swProb])
              rw [this]; exact continuous_id
        exact hfac.mul ihp
    exact hprod_cont Finset.univ
  unfold cfgProb
  have hsum_cont : ∀ (s : Finset (SwCfg d L N hd)),
      Continuous (fun q : ℝ => ∑ ω ∈ s,
        @ite ℝ (T₀ ⊆ blockedEAt hL hd hN s₀ ω) (Classical.propDecidable _) (cfgMass β q ω) 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      change Continuous (fun _ : ℝ => (0 : ℝ))
      exact continuous_const
    | insert ω s hω ih =>
      simp_rw [Finset.sum_insert hω]
      have hterm : Continuous (fun q : ℝ =>
          @ite ℝ (T₀ ⊆ blockedEAt hL hd hN s₀ ω) (Classical.propDecidable _) (cfgMass β q ω) 0) := by
        split_ifs
        · exact hmass_cont ω
        · exact continuous_const
      exact hterm.add ih
  exact hsum_cont Finset.univ

/-- At `q = 1`, every configuration with nonzero mass has all soft-pin switches ON,
so every torus site hits `softPins` within `numLayers d N + 1` steps. -/
lemma cfgProb_blockedEAt_one {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty) :
    cfgProb (L := L) (N := N) (hd := hd) β 1 (fun ω => T₀ ⊆ blockedEAt hL hd hN s₀ ω) = 0 := by
  unfold cfgProb
  apply Finset.sum_eq_zero
  intro ω _
  by_cases hall : ∀ x : Tor d L, ω (Sum.inr x) = true
  · have hnot : ¬ (T₀ ⊆ blockedEAt hL hd hN s₀ ω) := by
      intro hsub
      obtain ⟨x₀, hx₀⟩ := hT₀
      have hblk := (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub hx₀)).2).2
      -- Stepping `numLayers d N - s₀.val` times from `Sum.inl (s₀, x₀)` reaches `Sum.inr (y, false)`:
      have hstep_lay : ∀ (k : ℕ) (hk : s₀.val + k ≤ numLayers d N),
          ∃ y : Tor d L,
            ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k]) (Sum.inl (s₀, x₀)) =
              if hlt : s₀.val + k < numLayers d N then Sum.inl (⟨s₀.val + k, hlt⟩, y)
              else Sum.inr (y, false) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨x₀, ?_⟩
          simp
        | succ k ih =>
          intro hk
          have hk' : s₀.val + k < numLayers d N := by omega
          obtain ⟨y, hy⟩ := ih (by omega)
          simp only [hk', dite_true] at hy
          rw [Function.iterate_succ_apply', hy]
          set s_cur : Fin (numLayers d N) := ⟨s₀.val + k, hk'⟩
          set y' := layerPerm hL hd ω s_cur y
          have hsw : swPerm hL hd ω (Sum.inl (s_cur, y)) = Sum.inl (s_cur, y') := rfl
          have hnet : netPerm hL hd hN ω (Sum.inl (s_cur, y)) =
              basePerm hd hN (Sum.inl (s_cur, y')) := by
            unfold netPerm; simp [hsw]
          rw [hnet]
          refine ⟨y', ?_⟩
          unfold basePerm
          dsimp only [Equiv.coe_fn_mk, s_cur]
          by_cases hlt : s₀.val + (k + 1) < numLayers d N
          · have hlt' : s₀.val + k + 1 < numLayers d N := by omega
            simp [hlt, hlt']; omega
          · have hlt' : ¬ (s₀.val + k + 1 < numLayers d N) := by omega
            simp [hlt, hlt']
      obtain ⟨y, hy⟩ := hstep_lay (numLayers d N - s₀.val) (by have := s₀.isLt; omega)
      have hge : ¬ (s₀.val + (numLayers d N - s₀.val) < numLayers d N) := by
        have := s₀.isLt; omega
      simp only [hge, dite_false] at hy
      have hhit : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[numLayers d N - s₀.val + 1])
          (Sum.inl (s₀, x₀)) ∈ softPins d L N := by
        rw [Function.iterate_succ_apply', hy]
        have hsw : swPerm hL hd ω (Sum.inr (y, false)) = Sum.inr (y, true) := by
          unfold swPerm; simp [hall y]
        have hnet : netPerm hL hd hN ω (Sum.inr (y, false)) = Sum.inr (y, true) := by
          unfold netPerm; simp [hsw, basePerm]
        rw [hnet]
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
      exact hblk (numLayers d N - s₀.val + 1) hhit
    simp [hnot]
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    have hx' : ω (Sum.inr x) = false := Bool.eq_false_iff.mpr hx
    have hmass0 : cfgMass β 1 ω = 0 := by
      unfold cfgMass
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr x)) (by simp [hx', swProb])
    simp [hmass0]

/-- Avoidance probability bound via `TothSwitchPathEntropyAndAvoidance`:
`cfgProb β q (T₀ ⊆ blockedEAt s₀) ≤ (returnRate s₀ T₀)^|T₀|`. -/
theorem cfgProb_blockedEAt_le_returnRate_pow_at {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => T₀ ⊆ blockedEAt hL hd hN s₀ ω) ≤
      (returnRate hL hd hN β q s₀ T₀) ^ T₀.card := by
  let nV := Fintype.card (VNet d L N)
  let mSw := Fintype.card (SwIdx d L N hd)
  let eV : VNet d L N ≃ Fin nV := Fintype.equivFin (VNet d L N)
  let eSw : SwIdx d L N hd ≃ Fin mSw := Fintype.equivFin (SwIdx d L N hd)
  let baseF : Equiv.Perm (Fin nV) := eV.symm.trans ((basePerm hd hN).trans eV)
  let aF : Fin mSw → Fin nV := fun j => eV (portA (eSw.symm j))
  let bF : Fin mSw → Fin nV := fun j => eV (portB (eSw.symm j))
  let pF : Fin mSw → ℝ := fun j => swProb β q (eSw.symm j)
  let PF : Finset (Fin nV) := (softPins d L N ∪ testPins s₀ T₀).image eV
  let TF : Finset (Fin nV) := (testPins s₀ T₀).image eV
  have hinj : Function.Injective (fun z : Fin mSw × Bool => if z.2 then bF z.1 else aF z.1) := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
    have h' : (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1) (eSw.symm j₁, b₁) =
        (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1) (eSw.symm j₂, b₂) := by
      apply eV.injective
      cases b₁ <;> cases b₂ <;> simpa [aF, bF] using h
    have hp := ports_injective (L := L) (N := N) hL hd h'
    injection hp with hj hb
    exact Prod.ext (eSw.symm.injective hj) hb
  have hp_mem : ∀ j : Fin mSw, 0 ≤ pF j ∧ pF j ≤ 1 :=
    fun j => swProb_mem_Icc hβ hN hq0 hq1 (eSw.symm j)
  have hTP : TF ⊆ PF := Finset.image_subset_image Finset.subset_union_right
  have hTF_ne : TF.Nonempty := by
    obtain ⟨x, hx⟩ := hT₀
    exact ⟨eV (Sum.inl (s₀, x)), Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩⟩
  have hTF_card : TF.card = T₀.card := by
    rw [Finset.card_image_of_injective _ eV.injective]
    exact Finset.card_image_of_injective T₀ (fun a b h => by injection h with h'; exact (Prod.mk.inj h').2)
  obtain ⟨_, _, _, _, hAvoid_iff, hAvoid_le⟩ :=
    Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance nV mSw baseF aF bF pF PF TF hinj hp_mem hTP
  -- Transport `net`, `mass`, `hit`, `nextPin` along `eSw` and `eV`:
  let eCfg : (Fin mSw → Bool) ≃ SwCfg d L N hd := Equiv.arrowCongr eSw.symm (Equiv.refl Bool)
  let netF : (Fin mSw → Bool) → Equiv.Perm (Fin nV) := fun ωF =>
    baseF * ((List.finRange mSw).map (fun j => if ωF j then Equiv.swap (aF j) (bF j) else 1)).prod
  have hnet_conj : ∀ (ωF : Fin mSw → Bool) (v : VNet d L N),
      netF ωF (eV v) = eV (netPerm hL hd hN (eCfg ωF) v) := by
    intro ωF v
    have hsw_list : ∀ (l : List (Fin mSw)) (w : VNet d L N),
        (l.map (fun j => if ωF j then Equiv.swap (aF j) (bF j) else 1)).prod (eV w) =
        eV ((l.map (fun j => swAtom (eCfg ωF) (eSw.symm j))).prod w) := by
      intro l
      induction l with
      | nil => intro w; rfl
      | cons j tl ih =>
        intro w
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [ih w]
        have hbit : ωF j = eCfg ωF (eSw.symm j) := by simp [eCfg]
        rw [hbit]
        unfold swAtom
        cases (eCfg ωF) (eSw.symm j)
        · simp
        · simp only [ite_true, aF, bF]
          simp only [Equiv.swap_apply_def, eV.injective.eq_iff]
          split_ifs <;> rfl
    have hsw_prod : ((List.finRange mSw).map (fun j =>
        if ωF j then Equiv.swap (aF j) (bF j) else 1)).prod (eV v) =
        eV (swPerm hL hd (eCfg ωF) v) := by
      rw [hsw_list (List.finRange mSw) v]
      congr 1
      have hmap : (List.finRange mSw).map (fun j => swAtom (eCfg ωF) (eSw.symm j)) =
          ((List.finRange mSw).map eSw.symm).map (swAtom (eCfg ωF)) := by
        rw [List.map_map]; rfl
      rw [hmap, prod_swAtom_eq_swPerm hL hd (eCfg ωF) _
        ((List.nodup_finRange mSw).map eSw.symm.injective)
        (fun j => List.mem_map.mpr ⟨eSw j, List.mem_finRange _, eSw.symm_apply_apply j⟩)]
    dsimp only [netF]
    rw [Equiv.Perm.coe_mul, Function.comp_apply, hsw_prod]
    simp [baseF, netPerm]
  have hnet_iter : ∀ (ωF : Fin mSw → Bool) (k : ℕ) (v : VNet d L N),
      ((fun z => netF ωF z)^[k]) (eV v) =
        eV (((netPerm hL hd hN (eCfg ωF) : VNet d L N → VNet d L N)^[k]) v) := by
    intro ωF k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', ih v, hnet_conj, Function.iterate_succ_apply']
  have hmass_eq : ∀ ωF : Fin mSw → Bool,
      (∏ j : Fin mSw, if ωF j then pF j else 1 - pF j) = cfgMass β q (eCfg ωF) := by
    intro ωF
    unfold cfgMass
    exact Fintype.prod_equiv eSw.symm _ _ (fun j => by simp [eCfg, pF])
  -- Match LHS (`cfgProb (T₀ ⊆ blockedEAt s₀)`) with `∑ ωF, if image ωF = TF then mass ωF else 0`:
  have hPF_sdiff : PF \ TF = (softPins d L N).image eV := by
    ext v; simp only [PF, TF, Finset.mem_sdiff, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨⟨w, hw | hw, rfl⟩, hnot⟩
      · exact ⟨w, hw, rfl⟩
      · exact absurd ⟨w, hw, rfl⟩ hnot
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, Or.inl hw, rfl⟩, ?_⟩
      rintro ⟨u, hu, heq⟩
      have hwu := eV.injective heq
      subst hwu
      exact Finset.disjoint_left.mp (disjoint_softPins_testPins s₀ T₀) hw hu
  have hLHS : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => T₀ ⊆ blockedEAt hL hd hN s₀ ω) =
      ∑ ωF : Fin mSw → Bool,
        if (TF.image (fun x => ((fun z => netF ωF z)^[
            ((List.range (nV + 1)).filter (fun k => decide (0 < k ∧ ((fun z => netF ωF z)^[k]) x ∈ PF))).headD nV]) x)) = TF
        then (∏ j : Fin mSw, if ωF j then pF j else 1 - pF j) else 0 := by
    unfold cfgProb
    trans (∑ ωF : Fin mSw → Bool,
      if T₀ ⊆ blockedEAt hL hd hN s₀ (eCfg ωF) then cfgMass β q (eCfg ωF) else 0)
    · exact Fintype.sum_equiv eCfg.symm _ _ (fun ω => by simp [eCfg.apply_symm_apply])
    apply Finset.sum_congr rfl; intro ωF _
    rw [hmass_eq ωF]
    have hiff : (T₀ ⊆ blockedEAt hL hd hN s₀ (eCfg ωF)) ↔
        (∀ i ∈ TF, ∀ k : ℕ, ((fun z => netF ωF z)^[k]) i ∉ PF \ TF) := by
      rw [hPF_sdiff]
      constructor
      · intro hsub i hi k
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        rw [hnet_iter]
        intro hmem
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
        have hblk := (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub hx)).2).2 k
        exact hblk (eV.injective heq ▸ hw)
      · intro hall x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro k hk
        have hi : eV (Sum.inl (s₀, x)) ∈ TF :=
          Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
        have hnot := hall _ hi k
        rw [hnet_iter] at hnot
        exact hnot (Finset.mem_image.mpr ⟨_, hk, rfl⟩)
    exact ite_eq_ite_of_iff (hiff.trans (hAvoid_iff ωF)) (fun _ => rfl) (fun _ => rfl)
  -- Match RHS (`returnRate`) with `(∑ i ∈ TF, ∑ ωF, if nextPin ωF i ∈ TF then mass ωF else 0) / TF.card`:
  have hRHS : (∑ i ∈ TF, ∑ ωF : Fin mSw → Bool,
      if ((fun z => netF ωF z)^[
        ((List.range (nV + 1)).filter (fun k => decide (0 < k ∧ ((fun z => netF ωF z)^[k]) i ∈ PF))).headD nV]) i ∈ TF
      then (∏ j : Fin mSw, if ωF j then pF j else 1 - pF j) else 0) / (TF.card : ℝ) =
      returnRate hL hd hN β q s₀ T₀ := by
    rw [hTF_card]
    unfold returnRate
    congr 1
    dsimp only [TF]
    rw [Finset.sum_image (fun a _ b _ h => eV.injective h)]
    unfold testPins
    rw [Finset.sum_image (fun a _ b _ h => by injection h with h'; exact (Prod.mk.inj h').2)]
    apply Finset.sum_congr rfl; intro x _
    unfold cfgProb
    trans (∑ ωF : Fin mSw → Bool,
      if nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) (eCfg ωF) (Sum.inl (s₀, x)) ∈ testPins s₀ T₀
      then cfgMass β q (eCfg ωF) else 0)
    · apply Finset.sum_congr rfl; intro ωF _
      rw [hmass_eq ωF]
      -- Show `hitF ωF (eV v) = hitStep (softPins ∪ testPins) (eCfg ωF) v`:
      have hhit_eq : ((List.range (nV + 1)).filter (fun k =>
          decide (0 < k ∧ ((fun z => netF ωF z)^[k]) (eV (Sum.inl (s₀, x))) ∈ PF))).headD nV =
          hitStep hL hd hN (softPins d L N ∪ testPins s₀ T₀) (eCfg ωF) (Sum.inl (s₀, x)) := by
        unfold hitStep
        congr 1
        apply List.filter_congr
        intro k _
        rw [hnet_iter]
        have hmem_iff : (eV (((netPerm hL hd hN (eCfg ωF) : VNet d L N → VNet d L N)^[k]) (Sum.inl (s₀, x))) ∈ PF) ↔
            (((netPerm hL hd hN (eCfg ωF) : VNet d L N → VNet d L N)^[k]) (Sum.inl (s₀, x)) ∈
              softPins d L N ∪ testPins s₀ T₀) := by
          simp [PF, eV.injective.eq_iff]
        simp [hmem_iff]
      rw [hhit_eq, hnet_iter]
      have hmem_TF : (eV (nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) (eCfg ωF) (Sum.inl (s₀, x))) ∈ TF) ↔
          (nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) (eCfg ωF) (Sum.inl (s₀, x)) ∈ testPins s₀ T₀) := by
        simp [TF, eV.injective.eq_iff]
      exact ite_eq_ite_of_iff hmem_TF (fun _ => rfl) (fun _ => rfl)
    · exact Fintype.sum_equiv eCfg _ _ (fun ωF =>
        ite_eq_ite_of_iff Iff.rfl (fun _ => rfl) (fun _ => rfl))
  rw [hLHS, ← hTF_card, ← hRHS]
  exact hAvoid_le hTF_ne

/-! ## Section 3: Torus sparsity and `ℤ^d` lift sparsity bridge -/

/-- `(M, 1/100)`-sparsity predicate on `Tor d L` with respect to torus distance `rhoT`. -/
def sparseT {d L : ℕ} [NeZero L] (M : ℝ) (F : Finset (Tor d L)) : Prop :=
  ∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
    ((F.filter (fun w => rhoT w z ≤ r)).card : ℝ) ≤ M * (1 + r) ^ ((1 : ℝ) / 100)

/-- For `100 ≤ L` and `R_lift = L / 4 + 2`, lifting a cube to `Tor d L` shrinks distances by at most `2/3`. -/
lemma rhoZ_le_three_halves_rhoT {d L : ℕ} [NeZero L] (hL100 : 100 ≤ L) (x₀ u v : Fin d → ℤ)
    (hu : u ∈ cubeZ x₀ (L / 4 + 2)) (hv : v ∈ cubeZ x₀ (L / 4 + 2)) :
    (2 / 3 : ℝ) * rhoZ u v ≤ rhoT (redT (L := L) u) (redT (L := L) v) := by
  have hcoord : ∀ j : Fin d,
      (2 / 3 : ℝ) * |(u j : ℝ) - (v j : ℝ)| ≤
        ((min (deltaL (redT (L := L) u j) (redT (L := L) v j))
          (L - deltaL (redT (L := L) u j) (redT (L := L) v j)) : ℕ) : ℝ) := by
    intro j
    have hu' : |(u j : ℝ) - (x₀ j : ℝ)| ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
      have := mem_cubeZ_iff_rhoZ_le.mp hu
      have h1 := norm_le_pi_norm (fun i => (u i : ℝ) - (x₀ i : ℝ)) j
      rw [Real.norm_eq_abs] at h1; exact h1.trans this
    have hv' : |(v j : ℝ) - (x₀ j : ℝ)| ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
      have := mem_cubeZ_iff_rhoZ_le.mp hv
      have h1 := norm_le_pi_norm (fun i => (v i : ℝ) - (x₀ i : ℝ)) j
      rw [Real.norm_eq_abs] at h1; exact h1.trans this
    set k : ℕ := (u j - v j).natAbs
    have hk_le : k ≤ 2 * (L / 4 + 2) := by
      have hk_r : (k : ℝ) ≤ 2 * ((L / 4 + 2 : ℕ) : ℝ) := by
        have htri : |(u j : ℝ) - (v j : ℝ)| ≤ |(u j : ℝ) - (x₀ j : ℝ)| + |(v j : ℝ) - (x₀ j : ℝ)| := by
          have : (u j : ℝ) - (v j : ℝ) = ((u j : ℝ) - (x₀ j : ℝ)) - ((v j : ℝ) - (x₀ j : ℝ)) := by ring
          rw [this]; exact abs_sub _ _
        have hk_eq : (k : ℝ) = |(u j : ℝ) - (v j : ℝ)| := by
          unfold k; rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
        linarith
      exact_mod_cast hk_r
    have hk_ltL : k < L := by omega
    -- Show `min (deltaL (redT u j) (redT v j)) (L - ...) = min k (L - k)`:
    have hmin_eq : min (deltaL (redT (L := L) u j) (redT (L := L) v j))
        (L - deltaL (redT (L := L) u j) (redT (L := L) v j)) = min k (L - k) := by
      have hsub_val : ((redT (L := L) u j - redT (L := L) v j).val) =
          if v j ≤ u j then k else if k = 0 then 0 else L - k := by
        unfold redT
        have hcast : ((u j : ZMod L) - (v j : ZMod L)) = ((u j - v j : ℤ) : ZMod L) := by
          push_cast; ring
        rw [hcast]
        by_cases hle : v j ≤ u j
        · simp only [hle, ite_true]
          have hnn : 0 ≤ u j - v j := by omega
          have heq : (u j - v j : ℤ) = (k : ℤ) := by unfold k; omega
          rw [heq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk_ltL]
        · simp only [hle, ite_false]
          have hk0 : k ≠ 0 := by unfold k; omega
          simp only [hk0, ite_false]
          have heq : (u j - v j : ℤ) = -((k : ℤ)) := by unfold k; omega
          have hmod : ((- (k : ℤ) : ℤ) : ZMod L) = (((L - k : ℕ) : ℕ) : ZMod L) := by
            rw [Nat.cast_sub hk_ltL.le]; push_cast; simp
          rw [heq, hmod, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have h1 : min (deltaL (redT (L := L) u j) (redT (L := L) v j))
          (L - deltaL (redT (L := L) u j) (redT (L := L) v j)) =
          min (redT (L := L) u j - redT (L := L) v j).val
            (L - (redT (L := L) u j - redT (L := L) v j).val) := by
        have ha : (redT (L := L) u j).val < L := ZMod.val_lt _
        have hb : (redT (L := L) v j).val < L := ZMod.val_lt _
        have hLpos : 0 < L := NeZero.pos L
        have hval_sub : (redT (L := L) u j - redT (L := L) v j).val =
            if (redT (L := L) v j).val ≤ (redT (L := L) u j).val then
              (redT (L := L) u j).val - (redT (L := L) v j).val
            else L + (redT (L := L) u j).val - (redT (L := L) v j).val := by
          rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
          by_cases hv0 : redT (L := L) v j = 0
          · simp [hv0, ZMod.val_zero, Nat.mod_eq_of_lt ha]
          · simp only [hv0, ite_false]
            split_ifs with h
            · have : (redT (L := L) u j).val + (L - (redT (L := L) v j).val) =
                  L + ((redT (L := L) u j).val - (redT (L := L) v j).val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
        unfold deltaL; rw [hval_sub]; split_ifs <;> omega
      rw [h1, hsub_val]
      split_ifs <;> omega
    rw [hmin_eq]
    have hk_eq : (k : ℝ) = |(u j : ℝ) - (v j : ℝ)| := by
      unfold k; rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    rw [← hk_eq]
    have hnat : 2 * k ≤ 3 * min k (L - k) := by omega
    have hreal : (2 : ℝ) * (k : ℝ) ≤ 3 * ((min k (L - k) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hnn : 0 ≤ (3 / 2 : ℝ) * rhoT (redT (L := L) u) (redT (L := L) v) :=
    mul_nonneg (by norm_num) (rhoT_nonneg _ _)
  have hle : rhoZ u v ≤ (3 / 2 : ℝ) * rhoT (redT (L := L) u) (redT (L := L) v) := by
    unfold rhoZ
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro j
    rw [Real.norm_eq_abs]
    have hc1 := hcoord j
    have hc2 := coord_le_rhoT (redT (L := L) u) (redT (L := L) v) j
    linarith
  linarith

/-- Any `(M_sp, 1/100)`-sparse subset `F ⊆ cubeZ x₀ (L / 4 + 2)` maps bijectively under `redT`
to a `(3 * M_sp, 1/100)`-sparse subset of `Tor d L`. -/
lemma sparseT_image_of_sparseZ {d L : ℕ} [NeZero L] (hL100 : 100 ≤ L)
    (x₀ : Fin d → ℤ) {M_sp : ℝ} (hM : 0 ≤ M_sp) (F : Finset (Fin d → ℤ))
    (hF_sub : F ⊆ cubeZ x₀ (L / 4 + 2))
    (hF_sp : ∀ z : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
      ((F.filter (fun w => rhoZ w z ≤ r)).card : ℝ) ≤ M_sp * (1 + r) ^ ((1 : ℝ) / 100)) :
    (F.image (redT (L := L))).card = F.card ∧
    sparseT (3 * M_sp) (F.image (redT (L := L))) := by
  have hRL : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have : 2 * (L / 4 + 2) < L := by omega
    have hcast : (2 : ℝ) * ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast this
    linarith
  have hinj : Set.InjOn (redT (L := L)) (F : Set (Fin d → ℤ)) := by
    intro a ha b hb hab
    have ha' : rhoZ a x₀ < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp (hF_sub ha)) hRL
    have hb' : rhoZ b x₀ < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp (hF_sub hb)) hRL
    rw [← liftT_redT ha', ← liftT_redT hb', hab]
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro z r hr
  set S := (F.image (redT (L := L))).filter (fun w => rhoT w z ≤ r)
  by_cases hS : S.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hS
    obtain ⟨u₀, hu₀F, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw₀).1
    have hw₀_le : rhoT (redT (L := L) u₀) z ≤ r := (Finset.mem_filter.mp hw₀).2
    have hcard_le : S.card ≤ (F.filter (fun w => rhoZ w u₀ ≤ 3 * r)).card := by
      have hsub_img : S ⊆ (F.filter (fun w => rhoZ w u₀ ≤ 3 * r)).image (redT (L := L)) := by
        intro w hw
        obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
        have hw_le : rhoT (redT (L := L) u) z ≤ r := (Finset.mem_filter.mp hw).2
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huF, ?_⟩, rfl⟩
        have htri := rhoT_tri (redT (L := L) u) z (redT (L := L) u₀)
        have hsym : rhoT z (redT (L := L) u₀) = rhoT (redT (L := L) u₀) z := rhoT_symm _ _
        have h23 := rhoZ_le_three_halves_rhoT hL100 x₀ u u₀ (hF_sub huF) (hF_sub hu₀F)
        linarith
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    have h3r : ((F.filter (fun w => rhoZ w u₀ ≤ 3 * r)).card : ℝ) ≤ M_sp * (1 + 3 * r) ^ ((1 : ℝ) / 100) :=
      hF_sp u₀ (3 * r) (by linarith)
    have hpow : (1 + 3 * r) ^ ((1 : ℝ) / 100) ≤ 3 * (1 + r) ^ ((1 : ℝ) / 100) := by
      have h1 : 1 + 3 * r ≤ 3 * (1 + r) := by linarith
      have h2 : (1 + 3 * r) ^ ((1 : ℝ) / 100) ≤ (3 * (1 + r)) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow (by linarith) h1 (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
      have h3 : (3 : ℝ) ^ ((1 : ℝ) / 100) ≤ 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) / 100 ≤ 1)
      calc (1 + 3 * r) ^ ((1 : ℝ) / 100)
          ≤ (3 : ℝ) ^ ((1 : ℝ) / 100) * (1 + r) ^ ((1 : ℝ) / 100) := h2
        _ ≤ 3 * (1 + r) ^ ((1 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith) _)
    calc (S.card : ℝ) ≤ ((F.filter (fun w => rhoZ w u₀ ≤ 3 * r)).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ M_sp * (1 + 3 * r) ^ ((1 : ℝ) / 100) := h3r
      _ ≤ M_sp * (3 * (1 + r) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left hpow hM
      _ = 3 * M_sp * (1 + r) ^ ((1 : ℝ) / 100) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ## Section 4: Master Single-Slice Regularity & Adaptive Flow Pairing -/

/-- Regular slice predicate on a lifted obstacle set `B ⊆ ℤ^d` centered at `x₀` with scale `A`
and local sparsity radius `Mstar` (exact match to `TothSparseComponentsAndRegularSlices`). -/
def regSliceZ {d : ℕ} (Mstar : ℕ) (B : Finset (Fin d → ℤ)) (x₀ : Fin d → ℤ) (A : ℝ) : Prop :=
  (∀ z : Fin d → ℤ, rhoZ z x₀ ≤ 11 * A → (B.filter (fun w => rhoZ w z ≤ (Mstar : ℝ))).card < 2 * d) ∧
  ∀ z ∈ B, 10 * A < rhoZ z x₀ → ∀ w ∈ B,
    Relation.ReflTransGen (fun u v : Fin d → ℤ => u ∈ B ∧ v ∈ B ∧ rhoZ u v ≤ 8) z w →
      rhoZ w z ≤ (1 + rhoZ z x₀) ^ ((1 : ℝ) / (100 * (d : ℝ)))

/-- Lifted blocked set on `cubeZ x₀ (L / 4 + 2)` from torus blocked set `B`. -/
def liftBlocked {d L : ℕ} [NeZero L] (x₀ : Fin d → ℤ) (B : Finset (Tor d L)) : Finset (Fin d → ℤ) :=
  (cubeZ x₀ (L / 4 + 2)).filter (fun z => redT z ∈ B)

/-- Master bundle of dimension-only constants for single-slice regularity and adaptive flows. -/
structure SliceFlowConsts (d : ℕ) where
  M_nash : ℕ
  M_obs : ℕ
  Mstar : ℕ
  M_sp : ℕ
  p₀_sp : ℝ
  c_sp : ℝ
  C_sp : ℝ
  γ_sp : ℝ
  ξ_sp : ℝ
  A₀_flow : ℝ
  C₀_flow : ℝ
  C_dual : ℝ
  hM_nash : 20 * d + 20 < M_nash
  hM_obs : 20 * d + 20 < M_obs
  hMstar_nash : M_nash ≤ Mstar
  hMstar_obs : M_obs ≤ Mstar
  hM_sp : 2 * d ≤ M_sp
  hp₀_pos : 0 < p₀_sp
  hp₀_lt1 : p₀_sp < 1
  hc_sp : 0 < c_sp
  hC_sp : 0 < C_sp
  hγ_sp : 0 < γ_sp
  hξ_sp : 0 < ξ_sp
  hA₀_flow : 1 ≤ A₀_flow
  hC₀_flow : 1 ≤ C₀_flow
  hC_dual : 0 < C_dual

/-- Master single-slice theorem combining `TothSparseComponentsAndRegularSlices`,
`TothFilledObstaclesAndDetourCongestion`, `TothOrthantUnitFlowAndRoutedDivergence`, and
`TothAdaptiveMultisourceFlowsAndDuality` for ANY torus slice `s_mid` and ANY `B_tor ⊆ blockedEAt s_mid`. -/
theorem exists_sliceFlow_package {d : ℕ} (hd3 : 3 ≤ d) (M_nash_in : ℕ) (hMn_gt : 20 * d + 20 < M_nash_in)
    (C₀_in : ℝ) (hC₀_ge : 1 ≤ C₀_in) :
    ∃ fc : SliceFlowConsts d, fc.M_nash = M_nash_in ∧ fc.C₀_flow = C₀_in ∧
      (∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
        {A s p_boot : ℝ} (hA : fc.A₀_flow ≤ A) (hs1 : 1 ≤ s) (hsA : s ≤ A)
        (hLA : 100 * (A + 1) ≤ (L : ℝ))
        (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ fc.p₀_sp)
        (s_mid : Fin (numLayers d N))
        (B_tor : SwCfg d L N (by omega) → Finset (Tor d L))
        (hB_sub : ∀ ω, B_tor ω ⊆ blockedEAt hL (by omega) hN s_mid ω)
        (hBoot : ∀ F : Finset (Tor d L), F.Nonempty → sparseT (3 * (fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := by omega) β q
            (fun ω => F ⊆ blockedEAt hL (by omega) hN s_mid ω) ≤ p_boot ^ F.card)
        {m : ℕ} (x : Fin m → (Fin d → ℤ))
        (sourceMass : SwCfg d L N (by omega) → Fin m → (Fin d → ℤ) → ℝ)
        (hsrc_reg : ∀ ω i y, sourceMass ω i y ≠ 0 →
          regSliceZ fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A ∧
          rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ B_tor ω)
        (hsrc_bounds : ∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
          (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ fc.C₀_flow * s ^ (-(d : ℝ))) ∧
          (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1)
        (Y : SwCfg d L N (by omega) → Tor d L → ℝ),
        let Λ := fun (ω : SwCfg d L N (by omega)) (i : Fin m) (v : Tor d L) =>
          ∑' y : Fin d → ℤ, if redT (L := L) y = v then sourceMass ω i y else 0
        -- (1) Regular-slice failure probability for every anchor `i`:
        (∀ i : Fin m,
          cfgProb (L := L) (N := N) (hd := by omega) β q
            (fun ω => ¬ regSliceZ fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A) ≤
          fc.C_sp * A ^ d * p_boot ^ (2 * d) + fc.C_sp * Real.exp (-fc.c_sp * A ^ fc.ξ_sp)) ∧
        -- (2) Pairing bound with general `m` energy `m^2 * C_dual * s^(2-d)`:
        (cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt ((m : ℝ) ^ 2 * fc.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) *
            cfgExp (L := L) (N := N) (hd := by omega) β q (fun ω => dirAll (B_tor ω) (Y ω))) +
          fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (cfgExp (L := L) (N := N) (hd := by omega) β q (fun ω => normSqT (Y ω)))) ∧
        -- (3) Pairing bound with sparse-anchor energy `C_dual * (3*M_sp) * m * A^(1/100)`:
        (Function.Injective (fun i => redT (L := L) (x i)) →
          (∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
            ((Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L) (x i)) z ≤ r)).card : ℝ) ≤
              (3 * (fc.M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) →
          cfgExp (L := L) (N := N) (hd := by omega) β q
            (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt (fc.C_dual * (3 * (fc.M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100) *
            cfgExp (L := L) (N := N) (hd := by omega) β q (fun ω => dirAll (B_tor ω) (Y ω))) +
          fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (cfgExp (L := L) (N := N) (hd := by omega) β q (fun ω => normSqT (Y ω))))) ∧
      (∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
        {p_boot : ℝ} (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ fc.p₀_sp)
        (hL100 : 100 ≤ L) (s_mid : Fin (numLayers d N))
        (B_tor : SwCfg d L N (by omega) → Finset (Tor d L))
        (hB_sub : ∀ ω, B_tor ω ⊆ blockedEAt hL (by omega) hN s_mid ω)
        (hBoot : ∀ F : Finset (Tor d L), F.Nonempty → sparseT (3 * (fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := by omega) β q
            (fun ω => F ⊆ blockedEAt hL (by omega) hN s_mid ω) ≤ p_boot ^ F.card)
        (x₀ z : Fin d → ℤ) (h : ℝ), 1 ≤ h →
        cfgProb (L := L) (N := N) (hd := by omega) β q
          (fun ω => z ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧
            ∃ w ∈ liftBlocked (L := L) x₀ (B_tor ω),
              Relation.ReflTransGen (fun u v : Fin d → ℤ =>
                u ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧
                v ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧ rhoZ u v ≤ 8) z w ∧
              h ≤ rhoZ w z) ≤
        fc.C_sp * Real.exp (-fc.c_sp * h ^ fc.γ_sp)) := by
  have hd : 0 < d := by omega
  obtain ⟨⟨M_obs, C_obs, A₀_obs, hMobs_gt, hCobs1, hCobsA, hObsDet⟩, hObsProb⟩ :=
    Conjectures.EdgePublic.TothFilledObstaclesAndDetourCongestion d hd3
  let Mstar := max M_nash_in M_obs
  have hMstar_pos : 1 ≤ Mstar := by omega
  obtain ⟨M_sp, b_sp, p₀_sp, c_sp, C_sp, γ_sp, ξ_sp, _, hMsp_ge, _, _, hp0_pos, hp0_lt1, hc_sp, hC_sp, hγ_sp, hξ_sp, _, hSparse⟩ :=
    Conjectures.EdgePublic.TothSparseComponentsAndRegularSlices d hd3 Mstar 1 hMstar_pos
  obtain ⟨C_cong, c_cong, γ_cong, hCcong, _, _, hCongProb⟩ := hObsProb C_sp c_sp γ_sp hC_sp hc_sp hγ_sp
  obtain ⟨_, hOrthFlow⟩ := Conjectures.EdgePublic.TothOrthantUnitFlowAndRoutedDivergence d hd3
  obtain ⟨K_flow, hKflow_pos, hFlowDet⟩ := hOrthFlow C_obs hCobs1
  let C₁_flow : ℝ := max 1 (max K_flow C_cong)
  have hC₁_ge : 1 ≤ C₁_flow := le_max_left _ _
  obtain ⟨C_dual, A₀_dual, hCdual_pos, hA₀dual_ge, hDual⟩ :=
    Conjectures.EdgePublic.TothAdaptiveMultisourceFlowsAndDuality d hd3 C₀_in C₁_flow hC₀_ge hC₁_ge
  let A₀_flow : ℝ := max A₀_obs A₀_dual
  have hA₀_ge1 : 1 ≤ A₀_flow := le_trans hA₀dual_ge (le_max_right _ _)
  let fc : SliceFlowConsts d :=
    { M_nash := M_nash_in, M_obs := M_obs, Mstar := Mstar, M_sp := M_sp,
      p₀_sp := p₀_sp, c_sp := c_sp, C_sp := C_sp, γ_sp := γ_sp, ξ_sp := ξ_sp,
      A₀_flow := A₀_flow, C₀_flow := C₀_in, C_dual := C_dual,
      hM_nash := hMn_gt, hM_obs := hMobs_gt,
      hMstar_nash := le_max_left _ _, hMstar_obs := le_max_right _ _,
      hM_sp := hMsp_ge, hp₀_pos := hp0_pos, hp₀_lt1 := hp0_lt1,
      hc_sp := hc_sp, hC_sp := hC_sp, hγ_sp := hγ_sp, hξ_sp := hξ_sp,
      hA₀_flow := hA₀_ge1, hC₀_flow := hC₀_ge, hC_dual := hCdual_pos }
  refine ⟨fc, rfl, rfl, ?_, ?_⟩
  intro L N _ hL hN β q hβ hq0 hq1 A s p_boot hA hs1 hsA hLA hp0 hp_le s_mid B_tor hB_sub hBoot m x sourceMass hsrc_reg hsrc_bounds Y Λ
  let : MeasurableSpace (SwCfg d L N hd) := ⊤
  let μ := cfgMeasure (L := L) (N := N) (hd := hd) β q
  have : MeasureTheory.IsProbabilityMeasure μ := cfgMeasure_isProb hβ hN hq0 hq1
  have hA_obs : A₀_obs ≤ A := (le_max_left _ _).trans hA
  have hA_dual : A₀_dual ≤ A := (le_max_right _ _).trans hA
  have hA1 : 1 ≤ A := hA₀_ge1.trans hA
  have hL100 : 100 ≤ L := by
    have : (100 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  -- Step 1: For each anchor `i`, apply `TothSparseComponentsAndRegularSlices` to `B_Z i ω := liftBlocked (x i) (B_tor ω)`:
  let B_Z : Fin m → SwCfg d L N hd → Finset (Fin d → ℤ) := fun i ω => liftBlocked (L := L) (x i) (B_tor ω)
  have hB_Z_sparse : ∀ (i : Fin m) (F : Finset (Fin d → ℤ)),
      (∀ z : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
        ((F.filter (fun w => rhoZ w z ≤ r)).card : ℝ) ≤ (M_sp : ℝ) * (1 + r) ^ ((1 : ℝ) / 100)) →
      (μ {ω | (F : Set (Fin d → ℤ)) ⊆ (B_Z i ω : Set (Fin d → ℤ))}).toReal ≤ p_boot ^ F.card := by
    intro i F hF_sp
    rw [cfgMeasure_toReal_set hβ hN hq0 hq1]
    by_cases hFe : F = ∅
    · subst hFe; simp only [Finset.card_empty, pow_zero]
      unfold cfgProb
      refine (Finset.sum_le_sum (fun ω _ => by
        split_ifs <;> [exact le_rfl; exact cfgMass_nonneg hβ hN hq0 hq1 ω])).trans
        (le_of_eq (cfgMass_sum_eq_one β q))
    · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
      by_cases hsub : F ⊆ cubeZ (x i) (L / 4 + 2)
      · obtain ⟨hcard_eq, hspT⟩ := sparseT_image_of_sparseZ hL100 (x i) (Nat.cast_nonneg M_sp) F hsub hF_sp
        have hFimg_ne : (F.image (redT (L := L))).Nonempty := hFne.image _
        have hprob_le : cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => (F : Set (Fin d → ℤ)) ⊆ (B_Z i ω : Set (Fin d → ℤ))) ≤
            cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => F.image (redT (L := L)) ⊆ blockedEAt hL hd hN s_mid ω) := by
          unfold cfgProb
          apply Finset.sum_le_sum; intro ω _
          by_cases h1 : (F : Set (Fin d → ℤ)) ⊆ (B_Z i ω : Set (Fin d → ℤ))
          · have h2 : F.image (redT (L := L)) ⊆ blockedEAt hL hd hN s_mid ω := by
              intro v hv
              obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hv
              have hzB : z ∈ B_Z i ω := Finset.mem_coe.mp (h1 (Finset.mem_coe.mpr hzF))
              exact hB_sub ω (Finset.mem_filter.mp hzB).2
            simp [h1, h2]
          · simp [h1]; split_ifs <;> [exact cfgMass_nonneg hβ hN hq0 hq1 ω; exact le_rfl]
        exact hprob_le.trans (by rw [← hcard_eq]; exact hBoot _ hFimg_ne hspT)
      · have hzero : cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => (F : Set (Fin d → ℤ)) ⊆ (B_Z i ω : Set (Fin d → ℤ))) = 0 := by
          unfold cfgProb; apply Finset.sum_eq_zero; intro ω _
          have hnot : ¬ ((F : Set (Fin d → ℤ)) ⊆ (B_Z i ω : Set (Fin d → ℤ))) := by
            intro h1; apply hsub; intro z hz
            exact (Finset.mem_filter.mp (Finset.mem_coe.mp (h1 (Finset.mem_coe.mpr hz)))).1
          simp [hnot]
        rw [hzero]; positivity
  have hSparse_i : ∀ i : Fin m,
      (∀ z : Fin d → ℤ, ∀ h : ℝ, 1 ≤ h →
        (μ {ω | z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
          Relation.ReflTransGen (fun u v : Fin d → ℤ => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
          h ≤ rhoZ w z}).toReal ≤ C_sp * Real.exp (-c_sp * h ^ γ_sp)) ∧
      (μ {ω | ¬ regSliceZ Mstar (B_Z i ω) (x i) A}).toReal ≤
        C_sp * A ^ d * p_boot ^ (2 * d) + C_sp * Real.exp (-c_sp * A ^ ξ_sp) := by
    intro i
    have hres := hSparse (SwCfg d L N hd) μ (B_Z i) p_boot (fun _ => trivial) hp0 hp_le (hB_Z_sparse i)
    exact ⟨hres.1, hres.2 (x i) A hA1⟩
  -- Step 2: For each `(i, ω)`, extract deterministic obstacle routing cleanly without deep nested `.choose_spec`:
  let E := (Fin d → ℤ) × Fin d
  let edgeTip : E → (Fin d → ℤ) := fun e => Function.update e.1 e.2 (e.1 e.2 + 1)
  let nnZ : (Fin d → ℤ) → (Fin d → ℤ) → Prop := fun u v => ∑ j : Fin d, (u j - v j).natAbs = 1
  let compZ : Finset (Fin d → ℤ) → (Fin d → ℤ) → Set (Fin d → ℤ) := fun B z =>
    {w : Fin d → ℤ | w ∈ B ∧ Relation.ReflTransGen (fun u v => u ∈ B ∧ v ∈ B ∧ rhoZ u v ≤ 8) z w}
  let connZ : Set (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop := fun S =>
    Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ nnZ u v)
  let fillDZ : Finset (Fin d → ℤ) → (Fin d → ℤ) → Set (Fin d → ℤ) := fun B z =>
    let D := {y : Fin d → ℤ | ∃ u ∈ compZ B z, rhoZ y u ≤ 4}
    D ∪ {w : Fin d → ℤ | w ∉ D ∧ Set.Finite {v : Fin d → ℤ | v ∉ D ∧ connZ Dᶜ w v}}
  let maxFamZ : Finset (Fin d → ℤ) → Set (Set (Fin d → ℤ)) := fun B =>
    {H ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ B, H = fillDZ B z} |
      ∀ K ∈ {H : Set (Fin d → ℤ) | ∃ z ∈ B, H = fillDZ B z}, H ⊆ K → K ⊆ H}
  let uses_fn : (E → ℕ) → (E → ℕ → Fin d → ℤ) → E → E → Prop := fun n r e a =>
    ∃ k < n a, (r a k = e.1 ∧ r a (k + 1) = edgeTip e) ∨ (r a k = edgeTip e ∧ r a (k + 1) = e.1)
  have hDet_ex : ∀ B : Finset (Fin d → ℤ),
      ∃ (ψ : (Fin d → ℤ) → (Fin d → ℤ)) (n : E → ℕ) (r : E → ℕ → Fin d → ℤ),
        (∀ y : Fin d → ℤ, (∀ H ∈ maxFamZ B, y ∉ H) → ψ y = y) ∧
        (∀ e : E, r e 0 = ψ e.1 ∧ r e (n e) = ψ (edgeTip e) ∧
          (∀ k ≤ n e, r e k ∉ B) ∧ (∀ k < n e, nnZ (r e k) (r e (k + 1))) ∧
          Set.InjOn (r e) (Set.Iic (n e))) ∧
        (∀ a : E, ∀ k ≤ n a, r a k = a.1 ∨ r a k = edgeTip a ∨
          ∃ H ∈ maxFamZ B, (a.1 ∈ H ∨ edgeTip a ∈ H) ∧ ∃ z ∈ H, rhoZ (r a k) z ≤ 2) ∧
        (∀ e : E, Set.Finite {a : E | uses_fn n r e a}) ∧
        (∀ (x₀ : Fin d → ℤ) (A' : ℝ), A₀_obs ≤ A' →
          (∀ z : Fin d → ℤ, rhoZ z x₀ ≤ 11 * A' → (B.filter (fun w => rhoZ w z ≤ (M_obs : ℝ))).card < 2 * d) →
          (∀ z ∈ B, 10 * A' < rhoZ z x₀ → ∀ w ∈ compZ B z, rhoZ w z ≤ (1 + rhoZ z x₀) ^ ((1 : ℝ) / (100 * (d : ℝ)))) →
          (∀ y ∉ B, rhoZ y x₀ ≤ A' → ∃ l : ℕ, ∃ f : ℕ → Fin d → ℤ,
            f 0 = y ∧ f l = ψ y ∧ (l : ℝ) ≤ C_obs ∧
            (∀ k ≤ l, f k ∉ B ∧ rhoZ (f k) y ≤ C_obs) ∧ ∀ k < l, nnZ (f k) (f (k + 1))) ∧
          (∀ e : E, rhoZ e.1 x₀ ≤ 4 * A' → (Nat.card {a : E // uses_fn n r e a} : ℝ) ≤ C_obs) ∧
          ∀ (e a : E) (y : Fin d → ℤ), uses_fn n r e a → rhoZ y x₀ ≤ A' →
            (rhoZ e.1 x₀ ≤ 4 * A' → 1 + rhoZ e.1 y ≤ C_obs * (1 + rhoZ a.1 y)) ∧
            (4 * A' < rhoZ e.1 x₀ → 1 + rhoZ e.1 x₀ ≤ C_obs * (1 + rhoZ a.1 y))) := by
    intro B
    obtain ⟨_, _, _, ψ, n, r, _, _, hψ_id, _, hr_prop, hnear, hfin_u, hreg_d⟩ := hObsDet B
    exact ⟨ψ, n, r, hψ_id, hr_prop, hnear, hfin_u, hreg_d⟩
  let detB := fun B : Finset (Fin d → ℤ) => Classical.choose (hDet_ex B)
  let detN := fun B : Finset (Fin d → ℤ) => Classical.choose (Classical.choose_spec (hDet_ex B))
  let detR := fun B : Finset (Fin d → ℤ) => Classical.choose (Classical.choose_spec (Classical.choose_spec (hDet_ex B)))
  have hDetB := fun B : Finset (Fin d → ℤ) =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hDet_ex B)))
  let ψ_f : Fin m → SwCfg d L N hd → (Fin d → ℤ) → (Fin d → ℤ) := fun i ω => detB (B_Z i ω)
  let n_f : Fin m → SwCfg d L N hd → E → ℕ := fun i ω => detN (B_Z i ω)
  let r_f : Fin m → SwCfg d L N hd → E → ℕ → Fin d → ℤ := fun i ω => detR (B_Z i ω)
  -- Step 3: Congestion L² bound for `Z_cong ω i e = 1 + Nat.card {a // uses (n_f i ω) (r_f i ω) e a}` via `hCongProb`:
  let Z_cong : SwCfg d L N hd → Fin m → E → ℝ := fun ω i e =>
    1 + (Nat.card {a : E // uses_fn (n_f i ω) (r_f i ω) e a} : ℝ)
  have hZ_bound : ∀ (i : Fin m) (e : E),
      MeasureTheory.Integrable (fun ω => (Z_cong ω i e) ^ 2) μ ∧
      (∀ ω, 0 ≤ Z_cong ω i e) ∧
      (∫ ω, (Z_cong ω i e) ^ 2 ∂μ) ≤ C₁_flow := by
    intro i e
    have hcp := (hCongProb (SwCfg d L N hd) μ (B_Z i) (n_f i) (r_f i)
      (fun _ => trivial) (fun _ _ => trivial)
      (fun z h hh => by
        have hset : {ω | z ∈ B_Z i ω ∧ ∃ w ∈ compZ (B_Z i ω) z, h ≤ rhoZ w z} =
            {ω | z ∈ B_Z i ω ∧ ∃ w ∈ B_Z i ω,
              Relation.ReflTransGen (fun u v : Fin d → ℤ => u ∈ B_Z i ω ∧ v ∈ B_Z i ω ∧ rhoZ u v ≤ 8) z w ∧
              h ≤ rhoZ w z} := by
          ext ω; simp [compZ, and_assoc]
        change (μ {ω | z ∈ B_Z i ω ∧ ∃ w ∈ compZ (B_Z i ω) z, h ≤ rhoZ w z}).toReal ≤ _
        rw [hset]; exact (hSparse_i i).1 z h hh)
      (fun ω => (hDetB (B_Z i ω)).2.2.1)
      (fun ω e' => ((hDetB (B_Z i ω)).2.1 e').2.2.2.2)
      (fun ω e' => ((hDetB (B_Z i ω)).2.1 e').2.2.2.1)
      (fun ω e' => by
        by_cases hH : ∃ H ∈ maxFamZ (B_Z i ω), e'.1 ∈ H
        · exact Or.inr hH
        · exact Or.inl (((hDetB (B_Z i ω)).2.1 e').1.trans
            ((hDetB (B_Z i ω)).1 e'.1 (fun H hHm heH => hH ⟨H, hHm, heH⟩))))
      (fun ω e' => by
        by_cases hH : ∃ H ∈ maxFamZ (B_Z i ω), edgeTip e' ∈ H
        · exact Or.inr hH
        · exact Or.inl (((hDetB (B_Z i ω)).2.1 e').2.1.trans
            ((hDetB (B_Z i ω)).1 (edgeTip e') (fun H hHm heH => hH ⟨H, hHm, heH⟩))))).2 e
    refine ⟨cfgMeasure_integrable hβ hN hq0 hq1 _, fun ω => by unfold Z_cong; positivity, ?_⟩
    exact hcp.2.2.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Step 4: Construct routed unit flow `K_flow_fn ω i y e` whenever `sourceMass ω i y ≠ 0` via `hFlowDet`:
  let sign_fn : E → (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun e u v =>
    if u = e.1 ∧ v = edgeTip e then 1 else if v = e.1 ∧ u = edgeTip e then -1 else 0
  let signedUse_fn : (E → ℕ) → (E → ℕ → Fin d → ℤ) → E → E → ℝ := fun n r e b =>
    ∑ k ∈ Finset.range (n b), sign_fn e (r b k) (r b (k + 1))
  let F_orth : (Fin d → ℤ) → E → ℝ := fun y e =>
    if ∀ j, y j ≤ e.1 j then
      let n := ∑ j, (e.1 j - y j).toNat
      (((e.1 e.2 - y e.2).toNat + 1 : ℕ) : ℝ) /
        ((n + d : ℕ) : ℝ) / ((Nat.choose (n + d - 1) (d - 1) : ℕ) : ℝ)
    else 0
  have hK_exists : ∀ (ω : SwCfg d L N hd) (i : Fin m) (y : Fin d → ℤ),
      sourceMass ω i y ≠ 0 →
      ∃ K : E → ℝ,
        (∀ z : Fin d → ℤ, (∑ j : Fin d, (K (z, j) - K (Function.update z j (z j - 1), j))) =
          if z = y then 1 else 0) ∧
        (∀ e : E, rhoZ e.1 (x i) ≤ 4 * A →
          |K e| ≤ C₁_flow * (1 + rhoZ e.1 y) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : E, 4 * A < rhoZ e.1 (x i) →
          |K e| ≤ C₁_flow * Z_cong ω i e * (1 + rhoZ e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ))) ∧
        (∀ e : E, ‖fun j : Fin d => ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2 - (x i j : ℝ)‖ ≤ (L : ℝ) / 4 →
          redT (L := L) e.1 ∈ B_tor ω ∨ redT (L := L) (edgeTip e) ∈ B_tor ω → K e = 0) := by
    intro ω i y hy_nz
    obtain ⟨hreg, hyA, hy_nb⟩ := hsrc_reg ω i y hy_nz
    have hsp_Mobs : ∀ z : Fin d → ℤ, rhoZ z (x i) ≤ 11 * A →
        ((B_Z i ω).filter (fun w => rhoZ w z ≤ (M_obs : ℝ))).card < 2 * d := by
      intro z hz
      refine lt_of_le_of_lt (Finset.card_le_card (fun w hw => ?_)) (hreg.1 z hz)
      have hw' := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hw'.1, hw'.2.trans ?_⟩
      exact_mod_cast (le_max_right M_nash_in M_obs : M_obs ≤ Mstar)
    have hfar : ∀ z ∈ B_Z i ω, 10 * A < rhoZ z (x i) →
        ∀ w ∈ compZ (B_Z i ω) z,
          rhoZ w z ≤ (1 + rhoZ z (x i)) ^ ((1 : ℝ) / (100 * (d : ℝ))) :=
      fun z hz hgt w hw => hreg.2 z hz hgt w hw.1 hw.2
    have hRegDet := (hDetB (B_Z i ω)).2.2.2.2 (x i) A hA_obs hsp_Mobs hfar
    have hy_notBZ : y ∉ B_Z i ω := fun h => hy_nb (Finset.mem_filter.mp h).2
    obtain ⟨l, b_path, hb0, hbl, hlC, hb_in, hb_nn⟩ := hRegDet.1 y hy_notBZ hyA
    have hsigned_imp_uses : ∀ e a : E, signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0 →
        uses_fn (n_f i ω) (r_f i ω) e a := by
      intro e a hne
      by_contra hnu
      apply hne
      apply Finset.sum_eq_zero
      intro k hk
      have hkt : k < n_f i ω a := Finset.mem_range.mp hk
      have hno : ¬ ((r_f i ω a k = e.1 ∧ r_f i ω a (k + 1) = edgeTip e) ∨
          (r_f i ω a k = edgeTip e ∧ r_f i ω a (k + 1) = e.1)) :=
        fun h => hnu ⟨k, hkt, h⟩
      rw [not_or] at hno
      have hno2 : ¬ (r_f i ω a (k + 1) = e.1 ∧ r_f i ω a k = edgeTip e) :=
        fun h => hno.2 ⟨h.2, h.1⟩
      simp [sign_fn, hno.1, hno2]
    have hcard_signed_le : ∀ e : E,
        Nat.card {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} ≤
        Nat.card {a : E // uses_fn (n_f i ω) (r_f i ω) e a} := by
      intro e
      have hfin : Set.Finite {a : E | uses_fn (n_f i ω) (r_f i ω) e a} :=
        (hDetB (B_Z i ω)).2.2.2.1 e
      have : Finite {a : E // uses_fn (n_f i ω) (r_f i ω) e a} := Set.Finite.to_subtype hfin
      exact Nat.card_le_card_of_injective
        (fun a : {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} =>
          (⟨a.1, hsigned_imp_uses e a.1 a.2⟩ : {a : E // uses_fn (n_f i ω) (r_f i ω) e a}))
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hψ_fin : ∀ z : Fin d → ℤ, Set.Finite {w : Fin d → ℤ | ψ_f i ω w = z} := by
      intro z
      have hB_fin : (B_Z i ω : Set (Fin d → ℤ)).Finite := (B_Z i ω).finite_toSet
      apply ((Set.finite_singleton z).union
        (hB_fin.biUnion (fun u hu => ((hObsDet (B_Z i ω)).1 u hu).2.1))).subset
      intro w hw
      by_cases hzw : w = z
      · exact Or.inl hzw
      · right
        have hne : ψ_f i ω w ≠ w := fun h => hzw (h.symm.trans hw)
        by_contra hnone
        apply hne
        apply (hDetB (B_Z i ω)).1 w
        intro H hHm hwH
        obtain ⟨⟨u, hu, rfl⟩, _⟩ := hHm
        exact hnone (Set.mem_biUnion hu hwH)
    have hFlow := hFlowDet (B_Z i ω) (x i) y A (ψ_f i ω) (n_f i ω) (r_f i ω) l b_path
      (hCobsA.trans hA_obs) hyA hy_notBZ hψ_fin
      (hDetB (B_Z i ω)).2.1
      (fun e => ((hDetB (B_Z i ω)).2.2.2.1 e).subset (fun a ha => hsigned_imp_uses e a ha))
      hb0 hbl hlC hb_in hb_nn
      (fun e he => (Nat.cast_le (α := ℝ).mpr (hcard_signed_le e)).trans (hRegDet.2.1 e he))
      (fun e a ha => hRegDet.2.2 e a y (hsigned_imp_uses e a ha) hyA)
    let K : E → ℝ := fun e =>
      (∑' a : E, F_orth y a * signedUse_fn (n_f i ω) (r_f i ω) e a) +
      ∑ k ∈ Finset.range l, sign_fn e (b_path k) (b_path (k + 1))
    refine ⟨K, hFlow.1, ?_, ?_, ?_⟩
    · intro e he
      have hrho_nn : 0 ≤ ‖fun j : Fin d => (e.1 j : ℝ) - (y j : ℝ)‖ := norm_nonneg _
      exact (hFlow.2.2.1 e he).trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg (by linarith) _))
    · intro e he
      have h1 := hFlow.2.2.2 e he
      have hrho_nn : 0 ≤ ‖fun j : Fin d => (e.1 j : ℝ) - (x i j : ℝ)‖ := norm_nonneg _
      have hZ_le : 1 + (Nat.card {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} : ℝ) ≤ Z_cong ω i e := by
        unfold Z_cong
        have : (Nat.card {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} : ℝ) ≤
            (Nat.card {a : E // uses_fn (n_f i ω) (r_f i ω) e a} : ℝ) :=
          Nat.cast_le.mpr (hcard_signed_le e)
        linarith
      calc |K e| ≤ K_flow * (1 + (Nat.card {a : E // signedUse_fn (n_f i ω) (r_f i ω) e a ≠ 0} : ℝ)) *
              (1 + rhoZ e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ)) := h1
        _ ≤ C₁_flow * Z_cong ω i e * (1 + rhoZ e.1 (x i)) ^ ((1 : ℝ) - (d : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by unfold rhoZ; linarith) _)
            exact mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hZ_le (by positivity) (by positivity)
    · intro e hmid hblk
      -- Since midpoint is within `L/4` of `x i`, both endpoints lie in `cubeZ (x i) (L/4 + 2)`!
      have hend1 : e.1 ∈ cubeZ (x i) (L / 4 + 2) := by
        rw [mem_cubeZ_iff_rhoZ_le]
        unfold rhoZ
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
        intro j
        have hm := norm_le_pi_norm (fun k : Fin d => ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2 - (x i k : ℝ)) j
        rw [Real.norm_eq_abs] at hm ⊢
        have hstep : |(e.1 j : ℝ) - ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2| ≤ 1 / 2 := by
          unfold edgeTip; by_cases hj : j = e.2
          · subst hj; simp only [Function.update_self, Int.cast_add, Int.cast_one]; ring_nf; norm_num
          · simp [hj]
        have htri : |(e.1 j : ℝ) - (x i j : ℝ)| ≤
            |(e.1 j : ℝ) - ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2| +
            |((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2 - (x i j : ℝ)| := by
          have : (e.1 j : ℝ) - (x i j : ℝ) =
              ((e.1 j : ℝ) - ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2) +
              (((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2 - (x i j : ℝ)) := by ring
          rw [this]; exact abs_add_le _ _
        have hdiv : (L : ℝ) / 4 ≤ ((L / 4 + 1 : ℕ) : ℝ) := by
          have : L < 4 * (L / 4 + 1) := by omega
          have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hcast2 : ((L / 4 + 1 : ℕ) : ℝ) + 1 = ((L / 4 + 2 : ℕ) : ℝ) := by push_cast; ring
        linarith
      have hend2 : edgeTip e ∈ cubeZ (x i) (L / 4 + 2) := by
        rw [mem_cubeZ_iff_rhoZ_le]
        unfold rhoZ
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
        intro j
        have hm := norm_le_pi_norm (fun k : Fin d => ((e.1 k : ℝ) + (edgeTip e k : ℝ)) / 2 - (x i k : ℝ)) j
        rw [Real.norm_eq_abs] at hm ⊢
        have hstep : |(edgeTip e j : ℝ) - ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2| ≤ 1 / 2 := by
          unfold edgeTip; by_cases hj : j = e.2
          · subst hj; simp only [Function.update_self, Int.cast_add, Int.cast_one]; ring_nf; norm_num
          · simp [hj]
        have htri : |(edgeTip e j : ℝ) - (x i j : ℝ)| ≤
            |(edgeTip e j : ℝ) - ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2| +
            |((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2 - (x i j : ℝ)| := by
          have : (edgeTip e j : ℝ) - (x i j : ℝ) =
              ((edgeTip e j : ℝ) - ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2) +
              (((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2 - (x i j : ℝ)) := by ring
          rw [this]; exact abs_add_le _ _
        have hdiv : (L : ℝ) / 4 ≤ ((L / 4 + 1 : ℕ) : ℝ) := by
          have : L < 4 * (L / 4 + 1) := by omega
          have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hcast2 : ((L / 4 + 1 : ℕ) : ℝ) + 1 = ((L / 4 + 2 : ℕ) : ℝ) := by push_cast; ring
        linarith
      apply hFlow.2.1 e
      rcases hblk with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hend1, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hend2, h2⟩)
  let K_flow_fn : SwCfg d L N hd → Fin m → (Fin d → ℤ) → E → ℝ := fun ω i y =>
    if h : sourceMass ω i y ≠ 0 then (hK_exists ω i y h).choose else 0
  -- Step 5: Invoke `TothAdaptiveMultisourceFlowsAndDuality`!
  have hDualRes := hDual L m A s hA_dual hs1 hsA hLA (SwCfg d L N hd) μ x B_tor sourceMass K_flow_fn Z_cong
    (fun _ => trivial) (fun _ _ => measurable_of_finite _) (fun _ _ _ => measurable_of_finite _)
    hZ_bound hsrc_bounds
    (fun ω i y hy_nz => by
      obtain ⟨_, hyA, hy_nb⟩ := hsrc_reg ω i y hy_nz
      have hspec := (hK_exists ω i y hy_nz).choose_spec
      have hKeq : K_flow_fn ω i y = (hK_exists ω i y hy_nz).choose := by
        simp [K_flow_fn, hy_nz]
      rw [hKeq]
      exact ⟨hyA, hy_nb, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩)
  have hPair := hDualRes.2.2.1 Y (fun _ => measurable_of_finite _)
    (cfgMeasure_integrable hβ hN hq0 hq1 _)
  -- Rewrite integrals back to `cfgExp`:
  have hLHS_pair : (∫ ω, |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v| ∂μ) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) :=
    cfgMeasure_integral hβ hN hq0 hq1 _
  have hD_eq : (∫ ω, (∑ e : Tor d L × Fin d,
      if e.1 ∉ B_tor ω ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ B_tor ω then
        (Y ω (Function.update e.1 e.2 (e.1 e.2 + 1)) - Y ω e.1) ^ 2 else 0) ∂μ) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y ω)) := by
    rw [cfgMeasure_integral hβ hN hq0 hq1]
    unfold cfgExp
    apply Finset.sum_congr rfl; intro ω _
    congr 1; exact (dirAll_eq_prod_sum (B_tor ω) (Y ω)).symm
  have hY2_eq : (∫ ω, ∑ v : Tor d L, (Y ω v) ^ 2 ∂μ) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y ω)) :=
    cfgMeasure_integral hβ hN hq0 hq1 _
  have hPair' : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
      √((∫ ω, ∑ e : Tor d L × Fin d,
        (∑ i : Fin m, ∑' a : E, if redT (L := L) a.1 = e.1 ∧ a.2 = e.2 then
          max 0 (min 1 (2 - 10 * ‖fun j : Fin d => ((a.1 j : ℝ) + (edgeTip a j : ℝ)) / 2 - (x i j : ℝ)‖ / (L : ℝ))) *
          (∑' y : Fin d → ℤ, sourceMass ω i y * K_flow_fn ω i y a) else 0) ^ 2 ∂μ) *
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y ω))) +
      C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        √(cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y ω))) := by
    rw [← hLHS_pair, ← hD_eq, ← hY2_eq]
    exact hPair
  have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y ω)) := by
    unfold cfgExp
    exact Finset.sum_nonneg (fun ω _ => mul_nonneg (cfgMass_nonneg hβ hN hq0 hq1 ω) (dirAll_nonneg _ _))
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): regular-slice failure probability
    intro i
    rw [← cfgMeasure_toReal_set hβ hN hq0 hq1]
    exact (hSparse_i i).2
  · -- Part (2): general `m` energy bound via Cauchy-Schwarz `total^2 ≤ m * ∑ J_i^2`
    set cut := fun (i : Fin m) (e : E) =>
      max 0 (min 1 (2 - 10 * ‖fun j : Fin d => ((e.1 j : ℝ) + (edgeTip e j : ℝ)) / 2 - (x i j : ℝ)‖ / (L : ℝ)))
    set J := fun (ω : SwCfg d L N hd) (i : Fin m) (e : Tor d L × Fin d) =>
      ∑' a : E, if redT (L := L) a.1 = e.1 ∧ a.2 = e.2 then
        cut i a * (∑' y : Fin d → ℤ, sourceMass ω i y * K_flow_fn ω i y a) else 0
    have hE_tot : (∫ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ∂μ) ≤
        (m : ℝ) ^ 2 * C_dual * s ^ ((2 : ℝ) - (d : ℝ)) := by
      have hpt : ∀ ω : SwCfg d L N hd,
          ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ≤
          (m : ℝ) * ∑ i : Fin m, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 := by
        intro ω
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum; intro e _
        simpa [Fintype.card_fin] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin m => J ω i e)
      calc (∫ ω, ∑ e : Tor d L × Fin d, (∑ i : Fin m, J ω i e) ^ 2 ∂μ)
          ≤ ∫ ω, (m : ℝ) * ∑ i : Fin m, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ :=
            MeasureTheory.integral_mono (cfgMeasure_integrable hβ hN hq0 hq1 _)
              (cfgMeasure_integrable hβ hN hq0 hq1 _) hpt
        _ = (m : ℝ) * ∑ i : Fin m, ∫ ω, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ := by
            rw [MeasureTheory.integral_const_mul]
            congr 1
            have hint_sum : ∀ (s : Finset (Fin m)),
                (∫ ω, ∑ i ∈ s, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ) =
                  ∑ i ∈ s, ∫ ω, ∑ e : Tor d L × Fin d, (J ω i e) ^ 2 ∂μ := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert i s hi ih =>
                simp only [Finset.sum_insert hi]
                rw [MeasureTheory.integral_add (cfgMeasure_integrable hβ hN hq0 hq1 _)
                  (cfgMeasure_integrable hβ hN hq0 hq1 _), ih]
            exact hint_sum Finset.univ
        _ ≤ (m : ℝ) * ∑ _i : Fin m, C_dual * s ^ ((2 : ℝ) - (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hDualRes.1 i).2.1)) (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 * C_dual * s ^ ((2 : ℝ) - (d : ℝ)) := by
            simp; ring
    dsimp only [fc]
    refine hPair'.trans ?_
    have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hE_tot hD_nn)
    exact sum_mono_pair hsq le_rfl
  · -- Part (3): sparse-anchor energy bound
    intro hinj_x hsp_x
    have hMtor_ge1 : (1 : ℝ) ≤ 3 * (M_sp : ℝ) := by
      have : (6 : ℝ) ≤ (M_sp : ℝ) := by exact_mod_cast (show 6 ≤ M_sp by omega)
      linarith
    have hE_sp := hDualRes.2.2.2 (3 * (M_sp : ℝ)) hMtor_ge1 hinj_x hsp_x
    dsimp only [fc]
    refine hPair'.trans ?_
    have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hE_sp hD_nn)
    exact sum_mono_pair hsq le_rfl
  · -- Standalone component-tail bound from `TothSparseComponentsAndRegularSlices`:
    intro L N _ hL hN β q hβ hq0 hq1 p_boot hp0 hp_le hL100 s_mid B_tor hB_sub hBoot x₀ z h hh
    let : MeasurableSpace (SwCfg d L N hd) := ⊤
    let μ := cfgMeasure (L := L) (N := N) (hd := hd) β q
    have : MeasureTheory.IsProbabilityMeasure μ := cfgMeasure_isProb hβ hN hq0 hq1
    let B_Z : SwCfg d L N hd → Finset (Fin d → ℤ) := fun ω => liftBlocked (L := L) x₀ (B_tor ω)
    have hB_Z_sparse : ∀ (F : Finset (Fin d → ℤ)),
        (∀ z' : Fin d → ℤ, ∀ r : ℝ, 0 ≤ r →
          ((F.filter (fun w => rhoZ w z' ≤ r)).card : ℝ) ≤ (M_sp : ℝ) * (1 + r) ^ ((1 : ℝ) / 100)) →
        (μ {ω | (F : Set (Fin d → ℤ)) ⊆ (B_Z ω : Set (Fin d → ℤ))}).toReal ≤ p_boot ^ F.card := by
      intro F hF_sp
      rw [cfgMeasure_toReal_set hβ hN hq0 hq1]
      by_cases hFe : F = ∅
      · subst hFe; simp only [Finset.card_empty, pow_zero]
        unfold cfgProb
        refine (Finset.sum_le_sum (fun ω _ => by
          split_ifs <;> [exact le_rfl; exact cfgMass_nonneg hβ hN hq0 hq1 ω])).trans
          (le_of_eq (cfgMass_sum_eq_one β q))
      · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
        by_cases hsub : F ⊆ cubeZ x₀ (L / 4 + 2)
        · obtain ⟨hcard_eq, hspT⟩ := sparseT_image_of_sparseZ hL100 x₀ (Nat.cast_nonneg M_sp) F hsub hF_sp
          have hFimg_ne : (F.image (redT (L := L))).Nonempty := hFne.image _
          have hprob_le : cfgProb (L := L) (N := N) (hd := hd) β q
              (fun ω => (F : Set (Fin d → ℤ)) ⊆ (B_Z ω : Set (Fin d → ℤ))) ≤
              cfgProb (L := L) (N := N) (hd := hd) β q
              (fun ω => F.image (redT (L := L)) ⊆ blockedEAt hL hd hN s_mid ω) := by
            unfold cfgProb
            apply Finset.sum_le_sum; intro ω _
            by_cases h1 : (F : Set (Fin d → ℤ)) ⊆ (B_Z ω : Set (Fin d → ℤ))
            · have h2 : F.image (redT (L := L)) ⊆ blockedEAt hL hd hN s_mid ω := by
                intro v hv
                obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hv
                have huB : u ∈ B_Z ω := Finset.mem_coe.mp (h1 (Finset.mem_coe.mpr huF))
                exact hB_sub ω (Finset.mem_filter.mp huB).2
              simp [h1, h2]
            · simp [h1]; split_ifs <;> [exact cfgMass_nonneg hβ hN hq0 hq1 ω; exact le_rfl]
          exact hprob_le.trans (by rw [← hcard_eq]; exact hBoot _ hFimg_ne hspT)
        · have hzero : cfgProb (L := L) (N := N) (hd := hd) β q
              (fun ω => (F : Set (Fin d → ℤ)) ⊆ (B_Z ω : Set (Fin d → ℤ))) = 0 := by
            unfold cfgProb; apply Finset.sum_eq_zero; intro ω _
            have hnot : ¬ ((F : Set (Fin d → ℤ)) ⊆ (B_Z ω : Set (Fin d → ℤ))) := by
              intro h1; apply hsub; intro u hu
              exact (Finset.mem_filter.mp (Finset.mem_coe.mp (h1 (Finset.mem_coe.mpr hu)))).1
            simp [hnot]
          rw [hzero]; positivity
    have hres := (hSparse (SwCfg d L N hd) μ B_Z p_boot (fun _ => trivial) hp0 hp_le hB_Z_sparse).1 z h hh
    rw [cfgMeasure_toReal_set hβ hN hq0 hq1] at hres
    exact hres

end
end TothOCW
