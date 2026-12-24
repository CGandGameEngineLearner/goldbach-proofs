import Mathlib

open MeasureTheory Submodule
open scoped Pointwise Function

namespace UnitReducedCoordinates

/-- Helper: `volume (e '' s) = volume s` for a measure-preserving measurable equiv. -/
private lemma mimg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (s : Set α) :
    ν (e '' s) = μ s := by
  rw [e.image_eq_preimage_symm s]; exact he.symm.measure_preimage_equiv s

/-- Given a full-rank `ℤ`-lattice `L'` in `ℝ^r` containing `ℤ^r` and `k ≤ r`,
split `L'` into `Lk = L' ∩ (ℝ^k × {0})` and `Lp = π(L') ⊆ ℝ^{r-k}`, both with
strict fundamental domains `Fk, Fp` (`ZSpan.fundamentalDomain`). -/
private lemma exists_sublattice_split {r : ℕ} (L' : Submodule ℤ (Fin r → ℝ))
    (hL'_disc : DiscreteTopology L')
    (hZ_le : ∀ z : Fin r → ℤ, (fun i => (z i : ℝ)) ∈ L')
    (k : ℕ) (hk : k ≤ r) :
    ∃ (Lk : Submodule ℤ (Fin k → ℝ)) (Lp : Submodule ℤ (Fin (r - k) → ℝ))
      (Fk : Set (Fin k → ℝ)) (Fp : Set (Fin (r - k) → ℝ)),
      (∀ w : Fin k → ℝ, w ∈ Lk ↔ (fun i : Fin r => if h : i.1 < k then w ⟨i.1, h⟩ else 0) ∈ L') ∧
      (∀ y : Fin (r - k) → ℝ, y ∈ Lp ↔ ∃ u ∈ L', ∀ j : Fin (r - k), u ⟨k + j.1, by omega⟩ = y j) ∧
      DiscreteTopology Lk ∧ DiscreteTopology Lp ∧
      MeasurableSet Fk ∧ MeasurableSet Fp ∧
      (∀ w : Fin k → ℝ, ∃! a : Lk, a.1 + w ∈ Fk) ∧
      (∀ y : Fin (r - k) → ℝ, ∃! q : Lp, q.1 + y ∈ Fp) := by
  let emb : (Fin k → ℝ) →ₗ[ℤ] (Fin r → ℝ) :=
    { toFun := fun w i => if h : i.1 < k then w ⟨i.1, h⟩ else 0
      map_add' := fun u v => by ext i; by_cases h : i.1 < k <;> simp [h]
      map_smul' := fun c u => by ext i; by_cases h : i.1 < k <;> simp [h] }
  let proj : (Fin r → ℝ) →ₗ[ℤ] (Fin (r - k) → ℝ) :=
    { toFun := fun u j => u ⟨k + j.1, by omega⟩
      map_add' := fun u v => by ext j; simp
      map_smul' := fun c u => by ext j; simp }
  let Lk : Submodule ℤ (Fin k → ℝ) := L'.comap emb
  let Lp : Submodule ℤ (Fin (r - k) → ℝ) := L'.map proj
  have hLk_disc : DiscreteTopology Lk := by
    let e : (Fin k → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := emb
        map_add' := emb.map_add'
        map_smul' := fun c u => by ext i; by_cases h : i.1 < k <;> simp [h, emb] }
    have hinj : Function.Injective e := fun u v h => funext fun i => by
      have := congrFun h ⟨i.1, by omega⟩
      simpa [e, emb, i.isLt] using this
    have hcont : Topology.IsInducing e :=
      (e.toContinuousLinearMap.isClosedEmbedding_of_injective (by
        rw [LinearMap.ker_eq_bot]; exact hinj)).isInducing
    rw [discreteTopology_iff_isOpen_singleton_zero]
    haveI := hL'_disc
    obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp
      (discreteTopology_iff_isOpen_singleton_zero.mp hL'_disc)
    have h0U : (0 : Fin r → ℝ) ∈ U := by
      have : (0 : L') ∈ ((↑) : L' → Fin r → ℝ) ⁻¹' U := by rw [hUeq]; simp
      exact this
    have hpre_eq : ((↑) : Lk → Fin k → ℝ) ⁻¹' (e ⁻¹' U) = {0} := by
      ext ⟨w, hw⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hmem
        have : (⟨e w, hw⟩ : L') ∈ ((↑) : L' → Fin r → ℝ) ⁻¹' U := hmem
        rw [hUeq, Set.mem_singleton_iff] at this
        exact Subtype.ext (hinj (by simpa using congrArg Subtype.val this))
      · intro h0; have hw0 : w = 0 := congrArg Subtype.val h0; simpa [hw0, map_zero] using h0U
    rw [← hpre_eq]
    exact (hUopen.preimage hcont.continuous).preimage continuous_subtype_val
  have hLp_disc : DiscreteTopology Lp := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    haveI := hL'_disc
    have hfin : ((Lp : Set (Fin (r - k) → ℝ)) ∩ Metric.closedBall 0 1).Finite := by
      let box : Set (Fin r → ℝ) := Metric.closedBall 0 1
      have hfin_L' : ((L' : Set (Fin r → ℝ)) ∩ box).Finite :=
        IsCompact.finite
          (by haveI : DiscreteTopology L'.toAddSubgroup := hL'_disc
              exact (isCompact_closedBall (0 : Fin r → ℝ) 1).inter_left
                L'.toAddSubgroup.isClosed_of_discreteTopology)
          (hL'_disc.isDiscrete.mono Set.inter_subset_left)
      refine (hfin_L'.image proj).subset ?_
      rintro y ⟨⟨u, huL', rfl⟩, hy⟩
      let z : Fin r → ℤ := fun i => if h : i.1 < k then -⌊u i⌋ else 0
      let u' : Fin r → ℝ := u + fun i => (z i : ℝ)
      refine ⟨u', ⟨L'.add_mem huL' (hZ_le z), ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        by_cases h : i.1 < k
        · simp only [u', z, h, ↓reduceDIte, Pi.add_apply, Int.cast_neg, Real.norm_eq_abs]
          rw [abs_le]
          constructor <;> linarith [Int.floor_le (u i), Int.lt_floor_add_one (u i)]
        · have hji : (⟨k + (i.1 - k), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hy
          have hhy := hy ⟨i.1 - k, by omega⟩
          simp only [u', z, h, ↓reduceDIte, Pi.add_apply, Int.cast_zero, add_zero]
          simpa [proj, hji] using hhy
      · ext j
        have hn : ¬ k + j.1 < k := by omega
        simp [proj, u', z, hn]
    have hfin' : ((Lp : Set (Fin (r - k) → ℝ)) ∩ (Metric.closedBall 0 1 \ {0})).Finite :=
      hfin.subset (Set.inter_subset_inter_right _ Set.sdiff_subset)
    have hclosed : IsClosed ((Lp : Set (Fin (r - k) → ℝ)) ∩ (Metric.closedBall 0 1 \ {0})) :=
      hfin'.isClosed
    have hopen : IsOpen (Metric.ball (0 : Fin (r - k) → ℝ) 1 \
        ((Lp : Set (Fin (r - k) → ℝ)) ∩ (Metric.closedBall 0 1 \ {0}))) :=
      Metric.isOpen_ball.sdiff hclosed
    have hpre_eq : ((↑) : Lp → Fin (r - k) → ℝ) ⁻¹' (Metric.ball 0 1 \
        ((Lp : Set (Fin (r - k) → ℝ)) ∩ (Metric.closedBall 0 1 \ {0}))) = {0} := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
        Set.mem_inter_iff, Set.mem_singleton_iff, Metric.mem_closedBall]
      constructor
      · rintro ⟨hlt, hnot⟩
        by_contra hne
        have hy_ne : y ≠ 0 := fun hz => hne (Subtype.ext hz)
        exact hnot ⟨hy, hlt.le, hy_ne⟩
      · intro h0; have hy0 : y = 0 := congrArg Subtype.val h0; simp [hy0]
    rw [← hpre_eq]
    exact hopen.preimage continuous_subtype_val
  have hLk_lat : IsZLattice ℝ Lk := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin k)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ?_
    change (fun j : Fin r => if h : j.1 < k then (Pi.basisFun ℝ (Fin k) i) ⟨j.1, h⟩ else 0) ∈ L'
    have heq : (fun j : Fin r => if h : j.1 < k then (Pi.basisFun ℝ (Fin k) i) ⟨j.1, h⟩ else 0) =
        fun j : Fin r => ((if j.1 = i.1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      ext j
      by_cases h : j.1 < k
      · simp [h, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff]
      · have hne : j.1 ≠ i.1 := by omega
        simp [h, hne]
    rw [heq]; exact hZ_le _
  have hLp_lat : IsZLattice ℝ Lp := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin (r - k))).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨fun i : Fin r => ((if i.1 = k + j.1 then (1 : ℤ) else 0 : ℤ) : ℝ), hZ_le _, ?_⟩
    ext t
    simp [proj, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff]
  haveI := hLk_disc; haveI := hLp_disc; haveI := hLk_lat; haveI := hLp_lat
  let bk := (Module.Free.chooseBasis ℤ Lk).ofZLatticeBasis ℝ Lk
  let bp := (Module.Free.chooseBasis ℤ Lp).ofZLatticeBasis ℝ Lp
  have hLk_eq : Submodule.span ℤ (Set.range bk) = Lk := by
    simpa [bk] using (Module.Free.chooseBasis ℤ Lk).ofZLatticeBasis_span ℝ
  have hLp_eq : Submodule.span ℤ (Set.range bp) = Lp := by
    simpa [bp] using (Module.Free.chooseBasis ℤ Lp).ofZLatticeBasis_span ℝ
  refine ⟨Lk, Lp, ZSpan.fundamentalDomain bk, ZSpan.fundamentalDomain bp,
    fun _ => Iff.rfl,
    fun y => by simp only [Lp, Submodule.mem_map, proj, LinearMap.coe_mk, AddHom.coe_mk]
                exact ⟨fun ⟨u, hu, heq⟩ => ⟨u, hu, fun j => congrFun heq j⟩,
                  fun ⟨u, hu, heq⟩ => ⟨u, hu, funext heq⟩⟩,
    hLk_disc, hLp_disc,
    ZSpan.fundamentalDomain_measurableSet bk, ZSpan.fundamentalDomain_measurableSet bp, ?_, ?_⟩
  · intro w
    obtain ⟨⟨a, ha⟩, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain bk w
    have ha' : a ∈ Lk := hLk_eq ▸ ha
    have hmem : a + w ∈ ZSpan.fundamentalDomain bk := by
      change (⟨a, ha⟩ : Submodule.span ℤ (Set.range bk)) +ᵥ w ∈ ZSpan.fundamentalDomain bk
      exact huniq.1
    refine ⟨⟨a, ha'⟩, hmem, fun ⟨b, hb⟩ hbm => ?_⟩
    apply Subtype.ext
    have hbm' : (⟨b, hLk_eq.symm ▸ hb⟩ : Submodule.span ℤ (Set.range bk)) +ᵥ w ∈ ZSpan.fundamentalDomain bk := hbm
    have heq := huniq.2 ⟨b, hLk_eq.symm ▸ hb⟩ hbm'
    exact congrArg (fun x : Submodule.span ℤ (Set.range bk) => x.1) heq
  · intro y
    obtain ⟨⟨q, hq⟩, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain bp y
    have hq' : q ∈ Lp := hLp_eq ▸ hq
    have hmem : q + y ∈ ZSpan.fundamentalDomain bp := by
      change (⟨q, hq⟩ : Submodule.span ℤ (Set.range bp)) +ᵥ y ∈ ZSpan.fundamentalDomain bp
      exact huniq.1
    refine ⟨⟨q, hq'⟩, hmem, fun ⟨p, hp⟩ hpm => ?_⟩
    apply Subtype.ext
    have hpm' : (⟨p, hLp_eq.symm ▸ hp⟩ : Submodule.span ℤ (Set.range bp)) +ᵥ y ∈ ZSpan.fundamentalDomain bp := hpm
    have heq := huniq.2 ⟨p, hLp_eq.symm ▸ hp⟩ hpm'
    exact congrArg (fun x : Submodule.span ℤ (Set.range bp) => x.1) heq

/-- Translation invariance of `volume ((L + A) ∩ F)` where `F` is a strict fundamental domain of `L`. -/
private lemma measure_periodic_inter_shift {m : ℕ} (L : Submodule ℤ (Fin m → ℝ))
    [Countable L] {F : Set (Fin m → ℝ)} (hF_meas : MeasurableSet F)
    (hF_uniq : ∀ x : Fin m → ℝ, ∃! a : L, a.1 + x ∈ F)
    {A : Set (Fin m → ℝ)} (hA_meas : MeasurableSet A) (hA_inv : ∀ a : L, (fun x => a.1 + x) '' A = A)
    (s : Fin m → ℝ) :
    volume (((fun x => s + x) '' A) ∩ F) = volume (A ∩ F) := by
  let S := (fun x => s + x) '' A
  have hS_meas : MeasurableSet S := by
    have : S = (fun x => -s + x) ⁻¹' A := by
      ext x; simp only [S, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, h⟩ => by convert hy using 1; rw [← h]; abel,
        fun h => ⟨-s + x, h, by abel⟩⟩
    rw [this]; exact hA_meas.preimage (measurable_const.add measurable_id)
  have hS_inv : ∀ a : L, (fun x => a.1 + x) '' S = S := fun a => by
    ext x; simp only [S, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have : a.1 + y ∈ A := by rw [← hA_inv a]; exact ⟨y, hy, rfl⟩
      exact ⟨a.1 + y, this, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      have : -a.1 + y ∈ A := by rw [← hA_inv (-a)]; exact ⟨y, hy, rfl⟩
      exact ⟨s + (-a.1 + y), ⟨-a.1 + y, this, rfl⟩, by abel⟩
  let Fs := (fun x => s + x) '' F
  have hFs_meas : MeasurableSet Fs := by
    have : Fs = (fun x => -s + x) ⁻¹' F := by
      ext x; simp only [Fs, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, h⟩ => by convert hy using 1; rw [← h]; abel,
        fun h => ⟨-s + x, h, by abel⟩⟩
    rw [this]; exact hF_meas.preimage (measurable_const.add measurable_id)
  have hFs_uniq : ∀ x, ∃! a : L, a.1 + x ∈ Fs := by
    intro x
    obtain ⟨a, ha, huniq⟩ := hF_uniq (-s + x)
    refine ⟨a, ⟨a.1 + (-s + x), ha, by abel⟩, fun b hb => ?_⟩
    rcases hb with ⟨y, hy, hby⟩
    refine huniq b ?_
    change b.1 + (-s + x) ∈ F
    have heq : b.1 + (-s + x) = y := by
      have := congrArg (fun z => -s + z) hby; dsimp at this
      have : b.1 + (-s + x) = -s + (b.1 + x) := by abel
      rw [this]; rw [← congrArg (fun z => -s + z) hby]; dsimp; abel
    rwa [heq]
  have hpart1 : S ∩ F = ⋃ a : L, (S ∩ F) ∩ ((fun x => a.1 + x) '' Fs) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
    refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
    obtain ⟨a, ha, _⟩ := hFs_uniq x
    exact ⟨-a, hx, ⟨a.1 + x, ha, by simp⟩⟩
  have hdisj1 : Pairwise (Disjoint on fun a : L => (S ∩ F) ∩ ((fun x => a.1 + x) '' Fs)) := by
    intro a₁ a₂ hne; change Disjoint _ _; rw [Set.disjoint_iff]
    rintro x ⟨⟨_, ⟨y₁, hy₁, rfl⟩⟩, ⟨_, ⟨y₂, hy₂, heq⟩⟩⟩
    have huniq := (hFs_uniq (a₁.1 + y₁)).unique
      (by show (-a₁).1 + (a₁.1 + y₁) ∈ Fs; simpa using hy₁)
      (by show (-a₂).1 + (a₁.1 + y₁) ∈ Fs
          have h1 : (-a₂).1 + (a₁.1 + y₁) = y₂ := by
            have heq' : a₂.1 + y₂ = a₁.1 + y₁ := heq
            change -a₂.1 + (a₁.1 + y₁) = y₂
            rw [← heq']; abel
          rw [h1]; exact hy₂)
    exact hne (neg_injective huniq)
  have hpart2 : A ∩ F = ⋃ a : L, (A ∩ F) ∩ ((fun x => (-a).1 - s + x) '' F) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
    refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
    obtain ⟨a, ha, _⟩ := hF_uniq (s + x)
    exact ⟨a, hx, ⟨a.1 + (s + x), ha, by simp; abel⟩⟩
  have hdisj2 : Pairwise (Disjoint on fun a : L => (A ∩ F) ∩ ((fun x => (-a).1 - s + x) '' F)) := by
    intro a₁ a₂ hne; change Disjoint _ _; rw [Set.disjoint_iff]
    rintro x ⟨⟨_, ⟨y₁, hy₁, rfl⟩⟩, ⟨_, ⟨y₂, hy₂, heq⟩⟩⟩
    have huniq := (hF_uniq (s + ((-a₁).1 - s + y₁))).unique
      (by show a₁.1 + (s + ((-a₁).1 - s + y₁)) ∈ F
          have : a₁.1 + (s + ((-a₁).1 - s + y₁)) = y₁ := by simp; abel
          rwa [this])
      (by show a₂.1 + (s + ((-a₁).1 - s + y₁)) ∈ F
          have heq' : (-a₂).1 - s + y₂ = (-a₁).1 - s + y₁ := heq
          have : a₂.1 + (s + ((-a₁).1 - s + y₁)) = y₂ := by rw [← heq']; simp; abel
          rwa [this])
    exact hne huniq
  calc volume (S ∩ F)
      = volume (⋃ a : L, (S ∩ F) ∩ ((fun x => a.1 + x) '' Fs)) := by rw [← hpart1]
    _ = ∑' a : L, volume ((S ∩ F) ∩ ((fun x => a.1 + x) '' Fs)) :=
        measure_iUnion hdisj1 fun a => (hS_meas.inter hF_meas).inter (by
          have : (fun x => a.1 + x) '' Fs = (fun x => -a.1 + x) ⁻¹' Fs := by
            ext x; simp only [Set.mem_image, Set.mem_preimage]
            exact ⟨fun ⟨y, hy, h⟩ => by convert hy using 1; rw [← h]; abel,
              fun h => ⟨-a.1 + x, h, by abel⟩⟩
          rw [this]; exact hFs_meas.preimage (measurable_const.add measurable_id))
    _ = ∑' a : L, volume ((A ∩ F) ∩ ((fun x => (-a).1 - s + x) '' F)) := by
        refine tsum_congr fun a => ?_
        have hmv : volume ((fun x => (-a).1 - s + x) '' ((S ∩ F) ∩ ((fun x => a.1 + x) '' Fs))) =
            volume ((S ∩ F) ∩ ((fun x => a.1 + x) '' Fs)) := by
          rw [Set.image_add_left, measure_preimage_add]
        rw [← hmv]; congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Fs, S]
        constructor
        · rintro ⟨w, ⟨⟨⟨y, hyA, rfl⟩, hwF⟩, ⟨_, ⟨z, hzF, rfl⟩, hzw⟩⟩, rfl⟩
          have hxA : (-a).1 - s + (s + y) ∈ A := by
            rw [← hA_inv (-a)]; exact ⟨y, hyA, by abel⟩
          have hxz : (-a).1 - s + (s + y) = z := by
            have : s + y = a.1 + (s + z) := hzw.symm
            rw [this]; simp; abel
          exact ⟨⟨hxA, hxz ▸ hzF⟩, ⟨s + y, hwF, rfl⟩⟩
        · rintro ⟨⟨hxA, hxF⟩, ⟨w, hwF, rfl⟩⟩
          have hsw : w ∈ (fun x => s + x) '' A := by
            have : a.1 + ((-a).1 - s + w) ∈ A := by rw [← hA_inv a]; exact ⟨_, hxA, rfl⟩
            exact ⟨a.1 + ((-a).1 - s + w), this, by simp; abel⟩
          exact ⟨w, ⟨⟨hsw, hwF⟩, ⟨s + ((-a).1 - s + w), ⟨_, hxF, rfl⟩, by simp; abel⟩⟩, rfl⟩
    _ = volume (⋃ a : L, (A ∩ F) ∩ ((fun x => (-a).1 - s + x) '' F)) :=
        (measure_iUnion hdisj2 fun a => (hA_meas.inter hF_meas).inter (by
          have : (fun x => (-a).1 - s + x) '' F = (fun x => a.1 + s + x) ⁻¹' F := by
            ext x; simp only [Set.mem_image, Set.mem_preimage]
            exact ⟨fun ⟨y, hy, h⟩ => by convert hy using 1; rw [← h]; simp; abel,
              fun h => ⟨a.1 + s + x, h, by simp; abel⟩⟩
          rw [this]; exact hF_meas.preimage (measurable_const.add measurable_id))).symm
    _ = volume (A ∩ F) := by rw [← hpart2]

private lemma minkowski_mono_step {r : ℕ}
    (L' : Submodule ℤ (Fin r → ℝ)) (hL'_disc : DiscreteTopology L')
    (hZ_le : ∀ z : Fin r → ℤ, (fun i => (z i : ℝ)) ∈ L')
    (N' : (Fin r → ℝ) → ℝ)
    (hN'_smul : ∀ (c : ℝ) (x : Fin r → ℝ), N' (c • x) = |c| * N' x)
    (hN'_add : ∀ x y, N' (x + y) ≤ N' x + N' y)
    (hN'_neg : ∀ x, N' (-x) = N' x)
    (c : Fin r → ℝ)
    (hmin' : ∀ (k : Fin r) (x : Fin r → ℝ), x ∈ L' → N' x < 2 * c k → ∀ j : Fin r, k ≤ j → x j = 0)
    (F_top : Set (Fin r → ℝ)) (hF_top_meas : MeasurableSet F_top)
    (hB'_conv : Convex ℝ {x : Fin r → ℝ | N' x < 1})
    (hopen_smul : ∀ t : ℝ, 0 < t → IsOpen (t • {x : Fin r → ℝ | N' x < 1}))
    (hΩ_meas : ∀ t : ℝ, 0 < t → MeasurableSet (⋃ u : L', (fun x => u.1 + x) '' (t • {x : Fin r → ℝ | N' x < 1})))
    (hvol_indep : ∀ (t : ℝ) (_ht : 0 < t) (F : Set (Fin r → ℝ)),
      MeasurableSet F → (∀ x, ∃! u : L', u.1 + x ∈ F) →
      volume ((⋃ u : L', (fun x => u.1 + x) '' (t • {x : Fin r → ℝ | N' x < 1})) ∩ F_top) =
      volume ((⋃ u : L', (fun x => u.1 + x) '' (t • {x : Fin r → ℝ | N' x < 1})) ∩ F))
    (k : ℕ) (hk : k ≤ r) (t₁ t₂ : ℝ)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (htc : ∀ h : k < r, t₂ ≤ c ⟨k, h⟩) :
    ENNReal.ofReal (t₂ ^ (r - k)) * volume ((⋃ u : L', (fun x => u.1 + x) '' (t₁ • {x : Fin r → ℝ | N' x < 1})) ∩ F_top) ≤
    ENNReal.ofReal (t₁ ^ (r - k)) * volume ((⋃ u : L', (fun x => u.1 + x) '' (t₂ • {x : Fin r → ℝ | N' x < 1})) ∩ F_top) := by
  let B' : Set (Fin r → ℝ) := {x | N' x < 1}
  let Ω (t : ℝ) : Set (Fin r → ℝ) := ⋃ u : L', (fun x => u.1 + x) '' (t • B')
  obtain ⟨Lk, Lp, Fk, Fp, hLk_iff, hLp_iff, hDk, hDp, hFk_m, hFp_m, hFk_u, hFp_u⟩ :=
    exists_sublattice_split L' hL'_disc hZ_le k hk
  haveI := hDk; haveI := hDp
  haveI : Countable Lk := Pairwise.countable_of_isOpen_disjoint (s := fun s : Lk => ({s} : Set Lk))
    (fun a b h => by change Disjoint ({a} : Set Lk) {b}; exact Set.disjoint_singleton.mpr h)
    (fun _ => isOpen_discrete _) (fun s => ⟨s, rfl⟩)
  haveI : Countable Lp := Pairwise.countable_of_isOpen_disjoint (s := fun s : Lp => ({s} : Set Lp))
    (fun a b h => by change Disjoint ({a} : Set Lp) {b}; exact Set.disjoint_singleton.mpr h)
    (fun _ => isOpen_discrete _) (fun s => ⟨s, rfl⟩)
  let splitEquiv : (Fin r → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin (r - k) → ℝ) :=
    { toFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨k + j.1, by omega⟩)
      invFun := fun p i => if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
      left_inv := fun x => funext fun i => by
        by_cases h : i.1 < k
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨w, y⟩ => Prod.ext (funext fun i => by simp only [i.isLt, ↓reduceDIte])
        (funext fun j => by
          have hn : ¬ k + j.1 < k := by omega
          simp only [hn, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega)
      measurable_toFun := Measurable.prodMk
        (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
        (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
      measurable_invFun := measurable_pi_iff.mpr fun i => by
        change Measurable (fun p : (Fin k → ℝ) × (Fin (r - k) → ℝ) =>
          if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩)
        by_cases h : i.1 < k
        · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_fst
        · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd }
  have hmp : MeasurePreserving splitEquiv volume volume := by
    let eFin : Fin k ⊕ Fin (r - k) ≃ Fin r := finSumFinEquiv.trans (finCongr (by omega))
    let e1 := (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) eFin).symm
    let e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (r - k) => ℝ)
    have heq : (splitEquiv : (Fin r → ℝ) → (Fin k → ℝ) × (Fin (r - k) → ℝ)) = e2 ∘ e1 := by
      funext x; refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · change x ⟨i.1, by omega⟩ = (Equiv.piCongrLeft (fun _ : Fin r => ℝ) eFin).symm x (Sum.inl i)
        change x ⟨i.1, by omega⟩ = x (eFin (Sum.inl i))
        congr 1
      · change x ⟨k + j.1, by omega⟩ = (Equiv.piCongrLeft (fun _ : Fin r => ℝ) eFin).symm x (Sum.inr j)
        change x ⟨k + j.1, by omega⟩ = x (eFin (Sum.inr j))
        congr 1
    rw [heq]
    exact (volume_measurePreserving_sumPiEquivProdPi _).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) eFin).symm
  let lift (q : Lp) : L' := ⟨((hLp_iff q.1).mp q.2).choose, ((hLp_iff q.1).mp q.2).choose_spec.1⟩
  have hlift_p : ∀ (q : Lp) (j : Fin (r - k)), (lift q).1 ⟨k + j.1, by omega⟩ = q.1 j :=
    fun q => ((hLp_iff q.1).mp q.2).choose_spec.2
  let F' : Set (Fin r → ℝ) := splitEquiv.symm '' (Fk ×ˢ Fp)
  have hF'_m : MeasurableSet F' := splitEquiv.symm.measurableEmbedding.measurableSet_image.mpr (hFk_m.prod hFp_m)
  have hF'_u : ∀ x, ∃! u : L', u.1 + x ∈ F' := fun x => by
    obtain ⟨q, hq, hq_u⟩ := hFp_u (splitEquiv x).2
    obtain ⟨a, ha, ha_u⟩ := hFk_u ((splitEquiv (lift q).1).1 + (splitEquiv x).1)
    let av : Fin r → ℝ := fun i => if h : i.1 < k then a.1 ⟨i.1, h⟩ else 0
    let u0 : L' := ⟨(lift q).1 + av, L'.add_mem (lift q).2 ((hLk_iff a.1).mp a.2)⟩
    have hu0_mem : u0.1 + x ∈ F' := by
      refine ⟨splitEquiv (u0.1 + x), ⟨?_, ?_⟩, splitEquiv.symm_apply_apply _⟩
      · convert ha using 1; ext i; simp [splitEquiv, u0, av, i.isLt]; ring
      · convert hq using 1; ext j
        have hn : ¬ k + j.1 < k := by omega
        simp [splitEquiv, u0, av, hn, hlift_p q j]
    refine ⟨u0, hu0_mem, fun u1 hu1_mem => ?_⟩
    rcases hu1_mem with ⟨⟨w1, y1⟩, ⟨hw1, hy1⟩, h1eq⟩
    have hs1 : splitEquiv (u1.1 + x) = (w1, y1) := by rw [← h1eq, splitEquiv.apply_symm_apply]
    have hq1_mem : (fun j => u1.1 ⟨k + j.1, by omega⟩) ∈ Lp := (hLp_iff _).mpr ⟨u1.1, u1.2, fun _ => rfl⟩
    have hq_eq : (⟨fun j => u1.1 ⟨k + j.1, by omega⟩, hq1_mem⟩ : Lp) = q :=
      hq_u _ (by convert hy1 using 1; ext j; simpa [splitEquiv] using congrArg (fun p => p.2 j) hs1)
    have ha1_v : (fun i : Fin k => (u1.1 - (lift q).1) ⟨i.1, by omega⟩) ∈ Lk := (hLk_iff _).mpr (by
      have heq : (fun i : Fin r => if h : i.1 < k then (u1.1 - (lift q).1) ⟨i.1, by omega⟩ else 0) =
          u1.1 - (lift q).1 := funext fun i => by
        by_cases h : i.1 < k
        · simp [h]
        · simp only [h, ↓reduceDIte, Pi.sub_apply]
          have hi : i = ⟨k + (i.1 - k), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi, hlift_p q ⟨i.1 - k, by omega⟩]
          have hqv := congrFun (congrArg Subtype.val hq_eq) ⟨i.1 - k, by omega⟩
          dsimp at hqv; linarith
      rw [heq]; exact L'.sub_mem u1.2 (lift q).2)
    have ha_eq : (⟨fun i : Fin k => (u1.1 - (lift q).1) ⟨i.1, by omega⟩, ha1_v⟩ : Lk) = a :=
      ha_u _ (by
        convert hw1 using 1; ext i
        have := congrArg (fun p => p.1 i) hs1
        simp [splitEquiv, i.isLt] at this ⊢; linarith)
    apply Subtype.ext; ext i
    by_cases h : i.1 < k
    · have := congrFun (congrArg Subtype.val ha_eq) ⟨i.1, h⟩
      simp [u0, av, h] at this ⊢; linarith
    · have hi : i = ⟨k + (i.1 - k), by omega⟩ := Fin.ext (by dsimp; omega)
      have hqv := congrFun (congrArg Subtype.val hq_eq) ⟨i.1 - k, by omega⟩
      have hqv' : u1.1 ⟨k + (i.1 - k), by omega⟩ = q.1 ⟨i.1 - k, by omega⟩ := hqv
      rw [hi]; dsimp only [u0, av]; simp only [Pi.add_apply, show ¬ k + (i.1 - k) < k by omega, ↓reduceDIte, add_zero]
      rw [hlift_p q ⟨i.1 - k, by omega⟩, hqv']
  have hcompute : ∀ (t : ℝ), 0 < t → (∀ h : k < r, t ≤ c ⟨k, h⟩) →
      volume (Ω t ∩ F_top) = ENNReal.ofReal (t ^ (r - k)) *
        ∫⁻ z : Fin (r - k) → ℝ,
          volume ({w : Fin k → ℝ | ∃ a : Lk, splitEquiv.symm (w - a.1, t • z) ∈ t • B'} ∩ Fk) := by
    intro t ht htc_t
    classical
    rw [hvol_indep t ht F' hF'_m hF'_u]
    have hvol_ton : volume (Ω t ∩ F') = ∫⁻ y in Fp, volume {w ∈ Fk | splitEquiv.symm (w, y) ∈ Ω t} := by
      rw [← mimg hmp (Ω t ∩ F'), Measure.volume_eq_prod,
        Measure.prod_apply_symm (splitEquiv.measurableEmbedding.measurableSet_image.mpr ((hΩ_meas t ht).inter hF'_m))]
      have hsec : ∀ y : Fin (r - k) → ℝ,
          (Prod.mk · y) ⁻¹' (splitEquiv '' (Ω t ∩ F')) =
            if y ∈ Fp then {w ∈ Fk | splitEquiv.symm (w, y) ∈ Ω t} else ∅ := fun y => by
        ext w; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, F']
        split_ifs with hy
        · exact ⟨fun ⟨_, ⟨hxO, ⟨⟨w', y'⟩, ⟨hw', _⟩, hxeq⟩⟩, hx⟩ => by
              subst hxeq
              rw [splitEquiv.apply_symm_apply] at hx
              exact ⟨by have h1 := congrArg Prod.fst hx; dsimp at h1; rwa [← h1], by rw [← hx]; exact hxO⟩,
            fun ⟨hw, hxO⟩ => ⟨splitEquiv.symm (w, y), ⟨hxO, ⟨(w, y), ⟨hw, hy⟩, rfl⟩⟩, splitEquiv.apply_symm_apply _⟩⟩
        · exact ⟨fun ⟨_, ⟨_, ⟨⟨_, y'⟩, ⟨_, hy'⟩, hxeq⟩⟩, hx⟩ => by
              subst hxeq
              rw [splitEquiv.apply_symm_apply] at hx
              exact hy (by have h2 := congrArg Prod.snd hx; dsimp at h2; rwa [← h2]),
            False.elim⟩
      rw [show (fun y => volume ((Prod.mk · y) ⁻¹' (splitEquiv '' (Ω t ∩ F')))) =
          (fun y => if y ∈ Fp then volume {w ∈ Fk | splitEquiv.symm (w, y) ∈ Ω t} else 0) from
          funext fun y => by rw [hsec y]; split_ifs <;> simp]
      rw [← lintegral_indicator hFp_m]
      exact lintegral_congr fun y => by by_cases hy : y ∈ Fp <;> simp [hy]
    rw [hvol_ton]
    let Aset (y : Fin (r - k) → ℝ) : Set (Fin k → ℝ) :=
      {w | ∃ a : Lk, splitEquiv.symm (w - a.1, y) ∈ t • B'}
    have hsplit_cont : Continuous (splitEquiv.symm : (Fin k → ℝ) × (Fin (r - k) → ℝ) → Fin r → ℝ) :=
      continuous_pi fun i => by
        change Continuous (fun p : (Fin k → ℝ) × (Fin (r - k) → ℝ) =>
          if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩)
        by_cases h : i.1 < k
        · simp only [h, ↓reduceDIte]; exact (continuous_apply _).comp continuous_fst
        · simp only [h, ↓reduceDIte]; exact (continuous_apply _).comp continuous_snd
    have hsplit_symm_lt : ∀ w y (i : Fin r) (h : i.1 < k), splitEquiv.symm (w, y) i = w ⟨i.1, h⟩ :=
      fun _ _ _ h => dif_pos h
    have hsplit_symm_ge : ∀ w y (i : Fin r) (h : ¬ i.1 < k), splitEquiv.symm (w, y) i = y ⟨i.1 - k, by omega⟩ :=
      fun _ _ _ h => dif_neg h
    have hsplit_fst : ∀ x (i : Fin k), (splitEquiv x).1 i = x ⟨i.1, by omega⟩ := fun _ _ => rfl
    have hA_m : ∀ y, MeasurableSet (Aset y) := fun y => by
      rw [show Aset y = ⋃ a : Lk, {w | splitEquiv.symm (w - a.1, y) ∈ t • B'} by ext w; simp [Aset]]
      exact MeasurableSet.iUnion fun (a : Lk) =>
        ((hopen_smul t ht).preimage (hsplit_cont.comp ((continuous_id.sub continuous_const).prodMk continuous_const))).measurableSet
    have hA_inv : ∀ y (a : Lk), (fun w => a.1 + w) '' Aset y = Aset y := fun y a => by
      ext w; simp only [Aset, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w', ⟨b, hb⟩, rfl⟩
        exact ⟨b + a, by
          have heq : (a.1 + w' - (b + a).1, y) = (w' - b.1, y) :=
            Prod.ext (funext fun i => by change a.1 i + w' i - (b.1 i + a.1 i) = w' i - b.1 i; ring) rfl
          rwa [heq]⟩
      · rintro ⟨b, hb⟩
        exact ⟨w - a.1, ⟨b - a, by
          have heq : (w - a.1 - (b - a).1, y) = (w - b.1, y) :=
            Prod.ext (funext fun i => by change w i - a.1 i - (b.1 i - a.1 i) = w i - b.1 i; ring) rfl
          rwa [heq]⟩, by abel⟩
    let piece (y : Fin (r - k) → ℝ) (q : Lp) : Set (Fin k → ℝ) :=
      ((fun w => (splitEquiv (lift q).1).1 + w) '' Aset (y - q.1)) ∩ Fk
    have hunion_p : ∀ y, {w ∈ Fk | splitEquiv.symm (w, y) ∈ Ω t} = ⋃ q : Lp, piece y q := by
      intro y; ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, piece, Aset, Set.mem_inter_iff, Set.mem_image, Ω]
      constructor
      · rintro ⟨hw, u, hbu⟩
        let q : Lp := ⟨fun j => u.1 ⟨k + j.1, by omega⟩, (hLp_iff _).mpr ⟨u.1, u.2, fun _ => rfl⟩⟩
        let av : Fin k → ℝ := fun i => (u.1 - (lift q).1) ⟨i.1, by omega⟩
        have haLk : av ∈ Lk := (hLk_iff av).mpr (by
          have heq : (fun i : Fin r => if h : i.1 < k then av ⟨i.1, h⟩ else 0) = u.1 - (lift q).1 := funext fun i => by
            by_cases h : i.1 < k
            · simp [h, av]
            · simp only [h, ↓reduceDIte, Pi.sub_apply]
              have hi : i = ⟨k + (i.1 - k), by omega⟩ := Fin.ext (by change i.1 = k + (i.1 - k); omega)
              rw [hi, hlift_p q ⟨i.1 - k, by omega⟩]; dsimp [q]; ring
          rw [heq]; exact L'.sub_mem u.2 (lift q).2)
        rcases hbu with ⟨b, hb, hbeq⟩
        refine ⟨q, ⟨w - (splitEquiv (lift q).1).1, ⟨⟨av, haLk⟩, ?_⟩, by abel⟩, hw⟩
        have heq_b : splitEquiv.symm (w - (splitEquiv (lift q).1).1 - av, y - q.1) = b := by
          ext i
          have hbi := congrFun hbeq i
          by_cases h : i.1 < k
          · rw [hsplit_symm_lt _ _ i h] at hbi ⊢
            simp only [Pi.sub_apply, Pi.add_apply, av, hsplit_fst] at hbi ⊢
            linarith
          · rw [hsplit_symm_ge _ _ i h] at hbi ⊢
            have hi : i = ⟨k + (i.1 - k), by omega⟩ := Fin.ext (by change i.1 = k + (i.1 - k); omega)
            have hq_i : q.1 ⟨i.1 - k, by omega⟩ = u.1 i := by
              change u.1 ⟨k + (i.1 - k), by omega⟩ = u.1 i; exact congrArg u.1 hi.symm
            simp only [Pi.sub_apply, Pi.add_apply] at hbi ⊢
            rw [hq_i]; linarith
        rw [heq_b]; exact hb
      · rintro ⟨q, ⟨w', ⟨a, hb⟩, hw'⟩, hw⟩
        let u : L' := ⟨(lift q).1 + fun i => if h : i.1 < k then a.1 ⟨i.1, h⟩ else 0,
          L'.add_mem (lift q).2 ((hLk_iff a.1).mp a.2)⟩
        refine ⟨hw, u, ⟨splitEquiv.symm (w' - a.1, y - q.1), hb, ?_⟩⟩
        ext i
        by_cases h : i.1 < k
        · have hwi := congrFun hw' ⟨i.1, h⟩
          simp only [Pi.add_apply]
          rw [hsplit_symm_lt _ _ i h, hsplit_symm_lt _ _ i h]
          simp only [u, Pi.add_apply, Pi.sub_apply, h, ↓reduceDIte, hsplit_fst] at hwi ⊢
          linarith
        · have hi : i = ⟨k + (i.1 - k), by omega⟩ := Fin.ext (by change i.1 = k + (i.1 - k); omega)
          have hq := hlift_p q ⟨i.1 - k, by omega⟩; rw [← hi] at hq
          simp only [Pi.add_apply]
          rw [hsplit_symm_ge _ _ i h, hsplit_symm_ge _ _ i h]
          simp only [u, Pi.add_apply, Pi.sub_apply, h, ↓reduceDIte, add_zero, hq]
          ring
    have hdisj_p : ∀ y, Pairwise (Disjoint on piece y) := by
      intro y q₁ q₂ hne; change Disjoint (piece y q₁) (piece y q₂); rw [Set.disjoint_iff]
      rintro w ⟨⟨⟨w₁, ⟨a₁, b₁, hb₁B, hb₁⟩, hw₁⟩, _⟩, ⟨⟨w₂, ⟨a₂, b₂, hb₂B, hb₂⟩, hw₂⟩, _⟩⟩
      let u₁ : Fin r → ℝ := (lift q₁).1 + fun i => if h : i.1 < k then a₁.1 ⟨i.1, h⟩ else 0
      let u₂ : Fin r → ℝ := (lift q₂).1 + fun i => if h : i.1 < k then a₂.1 ⟨i.1, h⟩ else 0
      have hu_d : u₁ - u₂ ∈ L' := L'.sub_mem
        (L'.add_mem (lift q₁).2 ((hLk_iff a₁.1).mp a₁.2))
        (L'.add_mem (lift q₂).2 ((hLk_iff a₂.1).mp a₂.2))
      have heq_sub : u₁ - u₂ = t • (b₂ - b₁) := funext fun i => by
        have h1 := congrFun hb₁ i; have h2 := congrFun hb₂ i
        by_cases h : i.1 < k
        · have hw1i := congrFun hw₁ ⟨i.1, h⟩; have hw2i := congrFun hw₂ ⟨i.1, h⟩
          rw [hsplit_symm_lt _ _ i h] at h1 h2
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂, h, ↓reduceDIte, hsplit_fst] at h1 h2 hw1i hw2i ⊢
          linarith
        · have hi : i = ⟨k + (i.1 - k), by omega⟩ := Fin.ext (by change i.1 = k + (i.1 - k); omega)
          have hq1 := hlift_p q₁ ⟨i.1 - k, by omega⟩; rw [← hi] at hq1
          have hq2 := hlift_p q₂ ⟨i.1 - k, by omega⟩; rw [← hi] at hq2
          rw [hsplit_symm_ge _ _ i h] at h1 h2
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂, h, ↓reduceDIte, add_zero, hq1, hq2] at h1 h2 ⊢
          linarith
      apply hne; apply Subtype.ext; ext j
      by_cases hkr : k < r
      · have hn : N' (u₁ - u₂) < 2 * c ⟨k, hkr⟩ := by
          rw [heq_sub, hN'_smul, abs_of_pos ht]
          have h12 : N' (b₂ - b₁) < 2 := by
            calc N' (b₂ - b₁) ≤ N' b₂ + N' b₁ := by rw [sub_eq_add_neg]; exact (hN'_add _ _).trans (by rw [hN'_neg])
              _ < 1 + 1 := add_lt_add hb₂B hb₁B
              _ = 2 := by norm_num
          nlinarith [htc_t hkr]
        have hz := hmin' ⟨k, hkr⟩ (u₁ - u₂) hu_d hn ⟨k + j.1, by omega⟩ (by simp [Fin.le_def])
        have hnj : ¬ k + j.1 < k := by omega
        simp only [u₁, u₂, Pi.sub_apply, Pi.add_apply, hnj, ↓reduceDIte, add_zero, hlift_p] at hz
        linarith
      · exact absurd j.2 (by omega)
    have hsum_y : ∀ y, volume {w ∈ Fk | splitEquiv.symm (w, y) ∈ Ω t} =
        ∑' q : Lp, volume (Aset (y - q.1) ∩ Fk) := fun y => by
      rw [hunion_p y, measure_iUnion (hdisj_p y) fun q => (by
        dsimp only [piece]
        have : ((fun w => (splitEquiv (lift q).1).1 + w) '' Aset (y - q.1)) =
            (fun w => -(splitEquiv (lift q).1).1 + w) ⁻¹' Aset (y - q.1) := by
          ext w; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨z, hz, h⟩ => by convert hz using 1; rw [← h]; abel,
            fun h => ⟨-(splitEquiv (lift q).1).1 + w, h, by abel⟩⟩
        rw [this]; exact ((hA_m _).preimage (measurable_const.add measurable_id)).inter hFk_m)]
      exact tsum_congr fun q => measure_periodic_inter_shift Lk hFk_m hFk_u (hA_m _) (hA_inv _) _
    simp_rw [hsum_y]
    let f (y : Fin (r - k) → ℝ) : ENNReal := volume (Aset y ∩ Fk)
    have hf_m : Measurable f := by
      have hopen : IsOpen {p : (Fin k → ℝ) × (Fin (r - k) → ℝ) | splitEquiv.symm p ∈ t • B'} :=
        (hopen_smul t ht).preimage hsplit_cont
      let U : Set ((Fin k → ℝ) × (Fin (r - k) → ℝ)) :=
        (Prod.fst ⁻¹' Fk) ∩ ⋃ a : Lk, (fun p => (p.1 - a.1, p.2)) ⁻¹' {p | splitEquiv.symm p ∈ t • B'}
      have hU_m : MeasurableSet U :=
        (hFk_m.preimage measurable_fst).inter (MeasurableSet.iUnion fun (a : Lk) =>
          (hopen.preimage ((continuous_fst.sub continuous_const).prodMk continuous_snd)).measurableSet)
      have hf_eq : f = fun y => volume ((fun x => (x, y)) ⁻¹' U) := funext fun y => by
        show volume (Aset y ∩ Fk) = volume ((fun x => (x, y)) ⁻¹' U)
        congr 1; ext w; simp [U, Aset, and_comm]
      rw [hf_eq]
      exact measurable_measure_prodMk_right hU_m
    change ∫⁻ y in Fp, ∑' q : Lp, f (y - q.1) = _
    rw [lintegral_tsum (f := fun (q : Lp) (y : Fin (r - k) → ℝ) => f (y - q.1))
      (fun q => (hf_m.comp (measurable_id.sub measurable_const)).aemeasurable)]
    have hcomb : ∑' q : Lp, ∫⁻ y in Fp, f (y - q.1) = ∫⁻ y, f y := by
      have hshift : ∀ q : Lp, ∫⁻ y in Fp, f (y - q.1) = ∫⁻ y in ((fun z => -q.1 + z) '' Fp), f y := fun q => by
        rw [← lintegral_indicator hFp_m, ← lintegral_indicator (by
          have : (fun z => -q.1 + z) '' Fp = (fun z => q.1 + z) ⁻¹' Fp := by
            ext z; simp only [Set.mem_image, Set.mem_preimage]
            exact ⟨fun ⟨w, hw, h⟩ => by convert hw using 1; rw [← h]; abel,
              fun h => ⟨q.1 + z, h, by abel⟩⟩
          rw [this]; exact hFp_m.preimage (measurable_const.add measurable_id))]
        have h := lintegral_add_left_eq_self (μ := volume)
          (fun y => Set.indicator ((fun z => -q.1 + z) '' Fp) f y) (-q.1)
        rw [← h]; congr 1; ext y
        by_cases hy : y ∈ Fp
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show -q.1 + y ∈ (fun z => -q.1 + z) '' Fp from ⟨y, hy, rfl⟩)]
          congr 1; abel
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show -q.1 + y ∉ (fun z => -q.1 + z) '' Fp from
            fun ⟨w, hw, h⟩ => hy (add_left_cancel h ▸ hw))]
      simp_rw [hshift]
      have hcov : (⋃ q : Lp, (fun z => -q.1 + z) '' Fp) = Set.univ := by
        ext y; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
        obtain ⟨q, hq, _⟩ := hFp_u y; exact ⟨q, q.1 + y, hq, by simp⟩
      have hdisj_Fp : Pairwise (Disjoint on fun q : Lp => (fun z => -q.1 + z) '' Fp) := by
        intro q₁ q₂ hne; change Disjoint _ _; rw [Set.disjoint_iff]; rintro y ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, h⟩⟩
        exact hne ((hFp_u (-q₁.1 + w₁)).unique
          (by convert hw₁ using 1; abel)
          (by show q₂.1 + (-q₁.1 + w₁) ∈ Fp; rw [show -q₁.1 + w₁ = -q₂.1 + w₂ from h.symm]; convert hw₂ using 1; abel))
      rw [← lintegral_iUnion (fun q => by
        have : (fun z => -q.1 + z) '' Fp = (fun z => q.1 + z) ⁻¹' Fp := by
          ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨w, hw, h⟩ => by convert hw using 1; rw [← h]; abel,
            fun h => ⟨q.1 + z, h, by abel⟩⟩
        rw [this]; exact hFp_m.preimage (measurable_const.add measurable_id)) hdisj_Fp, hcov, setLIntegral_univ]
    rw [hcomb]
    -- Change of variable `y = t • z`!
    have hscale : ∫⁻ y : Fin (r - k) → ℝ, f y =
        ENNReal.ofReal (t ^ (r - k)) * ∫⁻ z : Fin (r - k) → ℝ, f (t • z) := by
      have h1 := lintegral_map (μ := (volume : Measure (Fin (r - k) → ℝ))) hf_m (measurable_const_smul t)
      rw [Measure.map_addHaar_smul volume ht.ne'] at h1
      rw [lintegral_smul_measure] at h1
      have : Module.finrank ℝ (Fin (r - k) → ℝ) = r - k := Module.finrank_fin_fun _
      rw [this, abs_of_pos (inv_pos.mpr (pow_pos ht _))] at h1
      -- `t^(-(r-k)) * ∫ f y = ∫ f (t • z)`!
      have hpos_t : ENNReal.ofReal (t ^ (r - k)) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos ht _)).ne'
      have hfin_t : ENNReal.ofReal (t ^ (r - k)) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_inv_of_pos (pow_pos ht _)] at h1
      rw [← h1, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hpos_t hfin_t, one_mul]
    exact hscale
  rw [hcompute t₁ ht₁ (fun h => ht₁₂.trans (htc h)), hcompute t₂ (ht₁.trans_le ht₁₂) htc]
  rw [← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (t₂ ^ (r - k))), mul_assoc, mul_assoc]
  refine mul_le_mul_right (mul_le_mul_right (lintegral_mono fun z => ?_) _) _
  by_cases hne : ∃ w₀ : Fin k → ℝ, splitEquiv.symm (w₀, z) ∈ B'
  · obtain ⟨w₀, hw₀⟩ := hne
    have ht₂_pos : 0 < t₂ := ht₁.trans_le ht₁₂
    have hinc : (fun w => (t₂ - t₁) • w₀ + w) ''
        {w : Fin k → ℝ | ∃ a : Lk, splitEquiv.symm (w - a.1, t₁ • z) ∈ t₁ • B'} ⊆
        {w : Fin k → ℝ | ∃ a : Lk, splitEquiv.symm (w - a.1, t₂ • z) ∈ t₂ • B'} := by
      rintro _ ⟨w, ⟨a, b, hbB, hbeq⟩, rfl⟩
      refine ⟨a, (1 - t₁ / t₂) • splitEquiv.symm (w₀, z) + (t₁ / t₂) • b,
        hB'_conv hw₀ hbB (by rw [sub_nonneg, div_le_one ht₂_pos]; exact ht₁₂)
          (div_nonneg ht₁.le ht₂_pos.le) (by ring), ?_⟩
      ext i
      have hbi := congrFun hbeq i
      have hsplit_symm_lt : ∀ w y (i : Fin r) (h : i.1 < k), splitEquiv.symm (w, y) i = w ⟨i.1, h⟩ :=
        fun _ _ _ h => dif_pos h
      have hsplit_symm_ge : ∀ w y (i : Fin r) (h : ¬ i.1 < k), splitEquiv.symm (w, y) i = y ⟨i.1 - k, by omega⟩ :=
        fun _ _ _ h => dif_neg h
      by_cases h : i.1 < k
      · rw [hsplit_symm_lt _ _ i h] at hbi
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hsplit_symm_lt _ _ i h] at hbi ⊢
        have hb_eq : t₁ * b i = w ⟨i.1, h⟩ - a.1 ⟨i.1, h⟩ := hbi
        symm
        calc (t₂ - t₁) * w₀ ⟨i.1, h⟩ + w ⟨i.1, h⟩ - a.1 ⟨i.1, h⟩
            = (t₂ - t₁) * w₀ ⟨i.1, h⟩ + t₁ * b i := by rw [hb_eq]; ring
          _ = t₂ * ((1 - t₁ / t₂) * w₀ ⟨i.1, h⟩ + t₁ / t₂ * b i) := by field_simp [ht₂_pos.ne']
      · rw [hsplit_symm_ge _ _ i h] at hbi
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hsplit_symm_ge _ _ i h] at hbi ⊢
        have hz_eq : z ⟨i.1 - k, by omega⟩ = b i := (mul_left_cancel₀ ht₁.ne' hbi).symm
        rw [← hz_eq]; field_simp [ht₂_pos.ne']; ring
    have hA_m' : MeasurableSet {w : Fin k → ℝ | ∃ a : Lk, splitEquiv.symm (w - a.1, t₁ • z) ∈ t₁ • B'} := by
      have hsplit_cont : Continuous (splitEquiv.symm : (Fin k → ℝ) × (Fin (r - k) → ℝ) → Fin r → ℝ) :=
        continuous_pi fun i => by
          change Continuous (fun p : (Fin k → ℝ) × (Fin (r - k) → ℝ) =>
            if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩)
          by_cases h : i.1 < k
          · simp only [h, ↓reduceDIte]; exact (continuous_apply _).comp continuous_fst
          · simp only [h, ↓reduceDIte]; exact (continuous_apply _).comp continuous_snd
      rw [show {w : Fin k → ℝ | ∃ a : Lk, splitEquiv.symm (w - a.1, t₁ • z) ∈ t₁ • B'} =
        ⋃ a : Lk, {w | splitEquiv.symm (w - a.1, t₁ • z) ∈ t₁ • B'} by ext w; simp]
      exact MeasurableSet.iUnion fun (a : Lk) =>
        ((hopen_smul t₁ ht₁).preimage (hsplit_cont.comp ((continuous_id.sub continuous_const).prodMk continuous_const))).measurableSet
    have hA_inv' : ∀ a : Lk, (fun w => a.1 + w) '' {w | ∃ c : Lk, splitEquiv.symm (w - c.1, t₁ • z) ∈ t₁ • B'} =
        {w | ∃ c : Lk, splitEquiv.symm (w - c.1, t₁ • z) ∈ t₁ • B'} := fun a => by
      ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w', ⟨c, hc⟩, rfl⟩
        exact ⟨c + a, by
          have heq : (a.1 + w' - (c + a).1, t₁ • z) = (w' - c.1, t₁ • z) :=
            Prod.ext (funext fun i => by change a.1 i + w' i - (c.1 i + a.1 i) = w' i - c.1 i; ring) rfl
          rwa [heq]⟩
      · rintro ⟨c, hc⟩
        exact ⟨w - a.1, ⟨c - a, by
          have heq : (w - a.1 - (c - a).1, t₁ • z) = (w - c.1, t₁ • z) :=
            Prod.ext (funext fun i => by change w i - a.1 i - (c.1 i - a.1 i) = w i - c.1 i; ring) rfl
          rwa [heq]⟩, by abel⟩
    rw [← measure_periodic_inter_shift Lk hFk_m hFk_u hA_m' hA_inv' ((t₂ - t₁) • w₀)]
    exact measure_mono (Set.inter_subset_inter_left Fk hinc)
  · have hempty : {w : Fin k → ℝ | ∃ a : Lk, splitEquiv.symm (w - a.1, t₁ • z) ∈ t₁ • B'} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro a ⟨b, hbB, hbeq⟩; apply hne; refine ⟨(splitEquiv b).1, ?_⟩
      have hz : (splitEquiv b).2 = z := funext fun j => by
        have hbj := congrFun hbeq ⟨k + j.1, by omega⟩
        have hn : ¬ k + j.1 < k := by omega
        have hsg : splitEquiv.symm (w - a.1, t₁ • z) ⟨k + j.1, by omega⟩ = (t₁ • z) j := by
          change (if h : k + j.1 < k then _ else (t₁ • z) ⟨k + j.1 - k, _⟩) = _
          rw [dif_neg hn]; exact congrArg (t₁ • z) (Fin.ext (by change k + j.1 - k = j.1; omega))
        rw [hsg] at hbj
        change b ⟨k + j.1, by omega⟩ = z j
        exact mul_left_cancel₀ ht₁.ne' hbj
      rw [← hz, splitEquiv.symm_apply_apply]; exact hbB
    rw [hempty]; simp

private lemma triangular_basis_reduction {r : ℕ}
    (L : Submodule ℤ (Fin r → ℝ)) (N : (Fin r → ℝ) → ℝ)
    (hN_nonneg : ∀ x, 0 ≤ N x) (hN_zero : N 0 = 0)
    (hN_smul : ∀ (c : ℝ) (x : Fin r → ℝ), N (c • x) = |c| * N x)
    (hN_add : ∀ x y, N (x + y) ≤ N x + N y)
    (hfin_ball : ∀ R : ℝ, {x : Fin r → ℝ | x ∈ L ∧ N x ≤ R}.Finite)
    (v : Fin r → Fin r → ℝ) (hvL : ∀ i, v i ∈ L) (hvmono : Monotone fun i => N (v i))
    (T : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) (hTe : ∀ i : Fin r, T (Pi.single i 1) = v i) :
    ∀ m : ℕ, (hm : m ≤ r) →
      ∃ u : Fin m → Fin r → ℝ,
        (∀ i, u i ∈ L) ∧
        (∀ i, u i ∈ span ℝ (v '' {j : Fin r | j.1 < i.1 + 1})) ∧
        (∀ x ∈ L, x ∈ span ℝ (v '' {j : Fin r | j.1 < m}) → ∃ t : Fin m → ℤ, x = ∑ i, t i • u i) ∧
        LinearIndependent ℝ u ∧
        (∀ i : Fin m, N (u i) ≤ max 1 (((i.1 + 1 : ℕ) : ℝ) / 2) * N (v ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun x _ hx => ⟨Fin.elim0, by
        have : ({j : Fin r | j.1 < 0} : Set (Fin r)) = ∅ := by ext j; simp
        rw [this, Set.image_empty, span_empty, mem_bot] at hx; simp [hx]⟩,
      linearIndependent_empty_type, fun i => i.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨u, huL, huSpan, huGen, huLI, huBnd⟩ := ih (by omega)
    -- Let `Vk = span ℝ {v_0, ..., v_{m-1}}`, `Vk1 = span ℝ {v_0, ..., v_m}`.
    -- Minimize `|coeff_m (x)|` over `x ∈ L ∩ Vk1` with `coeff_m (x) > 0`!
    let coeff (x : Fin r → ℝ) (j : Fin r) : ℝ := T.symm x j
    have hmem_Vk : ∀ (n : ℕ) (x : Fin r → ℝ),
        x ∈ span ℝ (v '' {j : Fin r | j.1 < n}) ↔ ∀ j : Fin r, n ≤ j.1 → coeff x j = 0 := by
      intro n x; constructor
      · intro hx j hj
        have hsub : span ℝ (v '' {t : Fin r | t.1 < n}) ≤
            LinearMap.ker ((LinearMap.proj j).comp T.symm.toLinearMap) := by
          rw [span_le]; rintro _ ⟨t, ht, rfl⟩
          change T.symm (v t) j = 0
          rw [← hTe t, T.symm_apply_apply, Pi.single_eq_of_ne (fun h => by
            change t.1 < n at ht; have := congrArg Fin.val h; omega)]
        exact hsub hx
      · intro hzero
        have hx_eq : x = ∑ j : Fin r, coeff x j • v j := by
          have hsum : T.symm x = ∑ j : Fin r, coeff x j • Pi.single j (1 : ℝ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply, coeff]
          calc x = T (T.symm x) := (T.apply_symm_apply x).symm
            _ = ∑ j : Fin r, coeff x j • v j := by rw [hsum, map_sum]; simp_rw [map_smul, hTe]
        rw [hx_eq]
        refine sum_mem fun j _ => ?_
        by_cases hj : j.1 < n
        · exact smul_mem _ _ (subset_span ⟨j, hj, rfl⟩)
        · rw [hzero j (by omega), zero_smul]; exact zero_mem _
    -- Any `x ∈ L ∩ Vk1` can be reduced mod `v_0, ..., v_{m-1}` into a bounded box!
    have hbox_fin : {x : Fin r → ℝ | x ∈ L ∧ (∀ j : Fin r, m + 1 ≤ j.1 → coeff x j = 0) ∧
        (∀ j : Fin r, j.1 < m → |coeff x j| ≤ 1 / 2) ∧
        0 < coeff x ⟨m, by omega⟩ ∧ coeff x ⟨m, by omega⟩ ≤ 1}.Finite := by
      let R := ∑ j : Fin r, N (v j)
      refine (hfin_ball R).subset fun x ⟨hxL, hzero, hsmall, hpos, hle1⟩ => ⟨hxL, ?_⟩
      have hx_eq : x = ∑ j : Fin r, coeff x j • v j := by
        have hsum : T.symm x = ∑ j : Fin r, coeff x j • Pi.single j (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply, coeff]
        calc x = T (T.symm x) := (T.apply_symm_apply x).symm
          _ = ∑ j : Fin r, coeff x j • v j := by rw [hsum, map_sum]; simp_rw [map_smul, hTe]
      rw [hx_eq]
      calc N (∑ j : Fin r, coeff x j • v j)
          ≤ ∑ j : Fin r, N (coeff x j • v j) := by
              have hgen : ∀ S : Finset (Fin r), N (∑ j ∈ S, coeff x j • v j) ≤ ∑ j ∈ S, N (coeff x j • v j) := fun S => by
                induction S using Finset.induction_on with
                | empty => simp [hN_zero]
                | @insert a S ha ihS => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (hN_add _ _).trans (add_le_add le_rfl ihS)
              exact hgen Finset.univ
        _ = ∑ j : Fin r, |coeff x j| * N (v j) := Finset.sum_congr rfl fun j _ => hN_smul _ _
        _ ≤ ∑ j : Fin r, 1 * N (v j) := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (by
              by_cases h1 : j.1 < m
              · linarith [hsmall j h1]
              · by_cases h2 : j.1 = m
                · rw [show j = ⟨m, by omega⟩ from Fin.ext h2, abs_of_pos hpos]; exact hle1
                · rw [hzero j (by omega), abs_zero]; norm_num) (hN_nonneg _)
        _ = R := by simp [R]
    have hvm_mem : v ⟨m, by omega⟩ ∈ {x | x ∈ L ∧ (∀ j : Fin r, m + 1 ≤ j.1 → coeff x j = 0) ∧
        (∀ j : Fin r, j.1 < m → |coeff x j| ≤ 1 / 2) ∧
        0 < coeff x ⟨m, by omega⟩ ∧ coeff x ⟨m, by omega⟩ ≤ 1} := by
      refine ⟨hvL _, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
      · change T.symm (v ⟨m, by omega⟩) j = 0
        rw [← hTe, T.symm_apply_apply, Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · change |T.symm (v ⟨m, by omega⟩) j| ≤ 1 / 2
        rw [← hTe, T.symm_apply_apply, Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega), abs_zero]; norm_num
      · change 0 < T.symm (v ⟨m, by omega⟩) ⟨m, by omega⟩; rw [← hTe, T.symm_apply_apply, Pi.single_eq_same]; norm_num
      · change T.symm (v ⟨m, by omega⟩) ⟨m, by omega⟩ ≤ 1; rw [← hTe, T.symm_apply_apply, Pi.single_eq_same]
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hbox_fin.toFinset.exists_min_image
      (fun x => coeff x ⟨m, by omega⟩) ⟨v ⟨m, by omega⟩, hbox_fin.mem_toFinset.mpr hvm_mem⟩
    obtain ⟨hw₀L, hw₀_z, hw₀_sm, hw₀_pos, hw₀_le1⟩ := hbox_fin.mem_toFinset.mp hw₀_mem
    -- In case `1/2 < coeff w₀ m < 1`, `coeff (v_m - w₀) m = 1 - coeff w₀ m < coeff w₀ m`, contradicting minimality of `w₀`!
    have hw_le_half_or_one : coeff w₀ ⟨m, by omega⟩ = 1 ∨ coeff w₀ ⟨m, by omega⟩ ≤ 1 / 2 := by
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨hne1, hgt⟩
      have hlt1 : coeff w₀ ⟨m, by omega⟩ < 1 := lt_of_le_of_ne hw₀_le1 hne1
      let y := v ⟨m, by omega⟩ - w₀
      let y' := y - ∑ j : Fin r, (if j.1 < m then (round (coeff y j) : ℝ) else 0) • v j
      have hshL : (∑ j : Fin r, (if j.1 < m then (round (coeff y j) : ℝ) else 0) • v j) ∈ L :=
        L.sum_mem fun j _ => by
          split_ifs
          · rw [Int.cast_smul_eq_zsmul ℝ]; exact L.smul_mem _ (hvL j)
          · rw [zero_smul]; exact L.zero_mem
      have hcoeff_y' : ∀ j : Fin r, coeff y' j = coeff y j - (if j.1 < m then (round (coeff y j) : ℝ) else 0) := fun j => by
        simp only [coeff, y', map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        rw [Finset.sum_eq_single j (fun t _ ht => by
          rw [← hTe t, T.symm_apply_apply, Pi.single_eq_of_ne ht.symm, mul_zero])
          (fun h => absurd (Finset.mem_univ j) h)]
        rw [← hTe j, T.symm_apply_apply, Pi.single_eq_same, mul_one]
      have heq : coeff y' ⟨m, by omega⟩ = 1 - coeff w₀ ⟨m, by omega⟩ := by
        rw [hcoeff_y', if_neg (by simp), sub_zero]
        simp only [coeff, y, map_sub, Pi.sub_apply]
        rw [← hTe ⟨m, by omega⟩, T.symm_apply_apply, Pi.single_eq_same]
      have hy'_mem : y' ∈ {x | x ∈ L ∧ (∀ j : Fin r, m + 1 ≤ j.1 → coeff x j = 0) ∧
          (∀ j : Fin r, j.1 < m → |coeff x j| ≤ 1 / 2) ∧
          0 < coeff x ⟨m, by omega⟩ ∧ coeff x ⟨m, by omega⟩ ≤ 1} := by
        refine ⟨L.sub_mem (L.sub_mem (hvL _) hw₀L) hshL,
          fun j hj => by
            rw [hcoeff_y', if_neg (by omega), sub_zero]
            simp only [coeff, y, map_sub, Pi.sub_apply]
            rw [← hTe ⟨m, by omega⟩, T.symm_apply_apply,
              Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
              show T.symm w₀ j = 0 from hw₀_z j hj, sub_self],
          fun j hj => by
            rw [hcoeff_y', if_pos hj]; exact abs_sub_round (coeff y j),
          by rw [heq]; linarith,
          by rw [heq]; linarith⟩
      have hle := hw₀_min y' (hbox_fin.mem_toFinset.mpr hy'_mem)
      linarith
    -- Therefore `w₀` itself (or `v_m` if `coeff w₀ m = 1`) works!
    let w_final : Fin r → ℝ := if coeff w₀ ⟨m, by omega⟩ = 1 then v ⟨m, by omega⟩ else w₀
    have hwf_L : w_final ∈ L := by dsimp [w_final]; split_ifs <;> [exact hvL _; exact hw₀L]
    have hwf_z : ∀ j : Fin r, m + 1 ≤ j.1 → coeff w_final j = 0 := fun j hj => by
      dsimp [w_final]; split_ifs
      · change T.symm (v ⟨m, by omega⟩) j = 0; rw [← hTe, T.symm_apply_apply, Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · exact hw₀_z j hj
    have hwf_pos : 0 < coeff w_final ⟨m, by omega⟩ := by
      dsimp [w_final]; split_ifs
      · change 0 < T.symm (v ⟨m, by omega⟩) ⟨m, by omega⟩; rw [← hTe, T.symm_apply_apply, Pi.single_eq_same]; norm_num
      · exact hw₀_pos
    have hwf_bnd : N w_final ≤ max 1 (((m + 1 : ℕ) : ℝ) / 2) * N (v ⟨m, by omega⟩) := by
      dsimp [w_final]; split_ifs with h1
      · nlinarith [le_max_left (1 : ℝ) (((m + 1 : ℕ) : ℝ) / 2), hN_nonneg (v ⟨m, by omega⟩)]
      · have hhalf : coeff w₀ ⟨m, by omega⟩ ≤ 1 / 2 := hw_le_half_or_one.resolve_left h1
        have hw_eq : w₀ = ∑ j : Fin r, coeff w₀ j • v j := by
          have hsum : T.symm w₀ = ∑ j : Fin r, coeff w₀ j • Pi.single j (1 : ℝ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply, coeff]
          calc w₀ = T (T.symm w₀) := (T.apply_symm_apply w₀).symm
            _ = ∑ j : Fin r, coeff w₀ j • v j := by rw [hsum, map_sum]; simp_rw [map_smul, hTe]
        rw [hw_eq]
        calc N (∑ j : Fin r, coeff w₀ j • v j)
            ≤ ∑ j : Fin r, |coeff w₀ j| * N (v j) := by
                have hgen : ∀ S : Finset (Fin r), N (∑ j ∈ S, coeff w₀ j • v j) ≤ ∑ j ∈ S, |coeff w₀ j| * N (v j) := fun S => by
                  induction S using Finset.induction_on with
                  | empty => simp [hN_zero]
                  | @insert a S ha ihS =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hN_smul]
                    exact (hN_add _ _).trans (add_le_add le_rfl ihS)
                exact hgen Finset.univ
          _ ≤ ∑ j : Fin r, (if j.1 < m + 1 then (1 / 2 : ℝ) * N (v ⟨m, by omega⟩) else 0) :=
              Finset.sum_le_sum fun j _ => by
                split_ifs with hj
                · refine mul_le_mul ?_ (hvmono (show j ≤ ⟨m, by omega⟩ by simp [Fin.le_def]; omega))
                    (hN_nonneg _) (by norm_num)
                  by_cases hjm : j.1 < m
                  · exact hw₀_sm j hjm
                  · rw [show j = ⟨m, by omega⟩ from Fin.ext (by change j.1 = m; omega), abs_of_pos hw₀_pos]; exact hhalf
                · rw [hw₀_z j (by omega), abs_zero, zero_mul]
          _ = (((m + 1 : ℕ) : ℝ) / 2) * N (v ⟨m, by omega⟩) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hcard : (Finset.univ.filter (fun j : Fin r => j.1 < m + 1)).card = m + 1 := by
                have : (Finset.univ.filter (fun j : Fin r => j.1 < m + 1)).image Fin.val = Finset.range (m + 1) := by
                  ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                  exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun ht => ⟨⟨t, by omega⟩, ht, rfl⟩⟩
                rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
              rw [hcard]; ring
          _ ≤ max 1 (((m + 1 : ℕ) : ℝ) / 2) * N (v ⟨m, by omega⟩) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (hN_nonneg _)
    -- Show `w_final` minimizes `coeff x m` among ALL `x ∈ L ∩ Vk1` with `coeff x m > 0`, hence divides every `coeff x m`!
    have hwf_div : ∀ x ∈ L, (∀ j : Fin r, m + 1 ≤ j.1 → coeff x j = 0) →
        ∃ q : ℤ, coeff x ⟨m, by omega⟩ = (q : ℝ) * coeff w_final ⟨m, by omega⟩ := by
      intro x hxL hxz
      have hwf_eq_min : coeff w_final ⟨m, by omega⟩ = coeff w₀ ⟨m, by omega⟩ := by
        dsimp [w_final]; split_ifs with h1
        · change T.symm (v ⟨m, by omega⟩) ⟨m, by omega⟩ = _; rw [← hTe, T.symm_apply_apply, Pi.single_eq_same, h1]
        · rfl
      set q : ℤ := ⌊coeff x ⟨m, by omega⟩ / coeff w_final ⟨m, by omega⟩⌋
      refine ⟨q, ?_⟩
      set rem : ℝ := coeff x ⟨m, by omega⟩ - (q : ℝ) * coeff w_final ⟨m, by omega⟩
      have hrem_nn : 0 ≤ rem := by
        have := Int.floor_le (coeff x ⟨m, by omega⟩ / coeff w_final ⟨m, by omega⟩)
        have h := (le_div_iff₀ hwf_pos).mp this; linarith
      have hrem_lt : rem < coeff w_final ⟨m, by omega⟩ := by
        have := Int.lt_floor_add_one (coeff x ⟨m, by omega⟩ / coeff w_final ⟨m, by omega⟩)
        have h := (div_lt_iff₀ hwf_pos).mp this; linarith
      by_contra hne
      have hrem_pos : 0 < rem := lt_of_le_of_ne hrem_nn (fun h0 => hne (by linarith))
      let y := x - q • w_final
      let y' := y - ∑ j : Fin r, (if j.1 < m then (round (coeff y j) : ℝ) else 0) • v j
      have hshL : (∑ j : Fin r, (if j.1 < m then (round (coeff y j) : ℝ) else 0) • v j) ∈ L :=
        L.sum_mem fun j _ => by
          split_ifs
          · rw [Int.cast_smul_eq_zsmul ℝ]; exact L.smul_mem _ (hvL j)
          · rw [zero_smul]; exact L.zero_mem
      have hcoeff_y' : ∀ j : Fin r, coeff y' j = coeff y j - (if j.1 < m then (round (coeff y j) : ℝ) else 0) := fun j => by
        simp only [coeff, y', map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        rw [Finset.sum_eq_single j (fun t _ ht => by
          rw [← hTe t, T.symm_apply_apply, Pi.single_eq_of_ne ht.symm, mul_zero])
          (fun h => absurd (Finset.mem_univ j) h)]
        rw [← hTe j, T.symm_apply_apply, Pi.single_eq_same, mul_one]
      have heq : coeff y' ⟨m, by omega⟩ = rem := by
        rw [hcoeff_y', if_neg (by simp), sub_zero]
        change T.symm (x - q • w_final) ⟨m, by omega⟩ = T.symm x ⟨m, by omega⟩ - (q : ℝ) * T.symm w_final ⟨m, by omega⟩
        rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul]
      have hy'_mem : y' ∈ {z | z ∈ L ∧ (∀ j : Fin r, m + 1 ≤ j.1 → coeff z j = 0) ∧
          (∀ j : Fin r, j.1 < m → |coeff z j| ≤ 1 / 2) ∧
          0 < coeff z ⟨m, by omega⟩ ∧ coeff z ⟨m, by omega⟩ ≤ 1} := by
        refine ⟨L.sub_mem (L.sub_mem hxL (L.smul_mem q hwf_L)) hshL,
          fun j hj => by
            rw [hcoeff_y', if_neg (by omega), sub_zero]
            change T.symm (x - q • w_final) j = 0
            rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul,
              show T.symm x j = 0 from hxz j hj, show T.symm w_final j = 0 from hwf_z j hj, mul_zero, sub_self],
          fun j hj => by
            rw [hcoeff_y', if_pos hj]; exact abs_sub_round (coeff y j),
          by rw [heq]; exact hrem_pos,
          by rw [heq]; linarith [hw₀_le1]⟩
      have hle := hw₀_min y' (hbox_fin.mem_toFinset.mpr hy'_mem)
      linarith
    refine ⟨Fin.snoc u w_final,
      fun i => Fin.lastCases (by simpa using hwf_L) (fun j => by simpa using huL j) i,
      fun i => Fin.lastCases (by simpa using (hmem_Vk (m + 1) w_final).mpr hwf_z)
        (fun j => by
          simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact huSpan j) i,
      ?_, ?_, ?_⟩
    · intro x hxL hxS
      obtain ⟨q, hq⟩ := hwf_div x hxL ((hmem_Vk (m + 1) x).mp hxS)
      have hdiff_in : x - q • w_final ∈ span ℝ (v '' {j : Fin r | j.1 < m}) :=
        (hmem_Vk m _).mpr fun j hj => by
          change T.symm (x - q • w_final) j = 0
          rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul]
          by_cases hjm : j.1 = m
          · rw [show j = ⟨m, by omega⟩ from Fin.ext hjm, show T.symm x ⟨m, by omega⟩ = (q : ℝ) * T.symm w_final ⟨m, by omega⟩ from hq, sub_self]
          · rw [show T.symm x j = 0 from (hmem_Vk (m + 1) x).mp hxS j (by omega),
              show T.symm w_final j = 0 from hwf_z j (by omega), mul_zero, sub_self]
      obtain ⟨t, ht⟩ := huGen (x - q • w_final) (L.sub_mem hxL (L.smul_mem q hwf_L)) hdiff_in
      refine ⟨Fin.snoc t q, ?_⟩
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [← ht]; abel
    · rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fin.sum_univ_castSucc] at hg; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
      have hgl : g (Fin.last m) = 0 := by
        have hc := congrFun (congrArg T.symm hg) ⟨m, by omega⟩
        rw [map_add, map_sum, map_smul, map_zero] at hc
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hc
        have hs0 : ∑ i : Fin m, T.symm (g i.castSucc • u i) ⟨m, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
            have hu0 : T.symm (u i) ⟨m, by omega⟩ = 0 :=
              (hmem_Vk (i.1 + 1) (u i)).mp (huSpan i) ⟨m, by omega⟩ (by change i.1 + 1 ≤ m; have := i.isLt; omega)
            rw [hu0, mul_zero]
        rw [hs0, zero_add] at hc
        exact (mul_eq_zero.mp hc).resolve_right (show T.symm w_final ⟨m, by omega⟩ ≠ 0 from hwf_pos.ne')
      rw [hgl, zero_smul, add_zero] at hg
      have hgi : ∀ i : Fin m, g i.castSucc = 0 := (Fintype.linearIndependent_iff.mp huLI) (fun i => g i.castSucc) hg
      exact fun i => Fin.lastCases hgl hgi i
    · intro i
      exact Fin.lastCases (by simpa using hwf_bnd) (fun j => by simpa using huBnd j) i

/-- Minkowski's Second Theorem + triangular basis reduction:
for any `r ≥ 1`, any `ℝ`-basis `b` of `ℝ^r`, and any norm `N` on `ℝ^r`,
there is a `ℤ`-basis `u` of `L = span ℤ (range b)` with
`volume {x | N x ≤ 1} * ∏ i, ENNReal.ofReal (N (u i)) ≤ (r! / 2^(r-1)) * 2^r * |det b|`. -/
theorem minkowski_second_and_basis {r : ℕ} (hr : 1 ≤ r)
    (b : Module.Basis (Fin r) ℝ (Fin r → ℝ))
    (N : (Fin r → ℝ) → ℝ)
    (hN_nonneg : ∀ x, 0 ≤ N x)
    (hN_pos : ∀ x, x ≠ 0 → 0 < N x)
    (hN_smul : ∀ (c : ℝ) (x : Fin r → ℝ), N (c • x) = |c| * N x)
    (hN_add : ∀ x y, N (x + y) ≤ N x + N y)
    (hN_cont : Continuous N) :
    let L : Submodule ℤ (Fin r → ℝ) := span ℤ (Set.range b)
    ∃ (u : Fin r → Fin r → ℝ),
      (∀ i, u i ∈ L) ∧
      (∀ x ∈ L, ∃ t : Fin r → ℤ, x = ∑ i, t i • u i) ∧
      LinearIndependent ℝ u ∧
      volume {x : Fin r → ℝ | N x ≤ 1} * ∏ i : Fin r, ENNReal.ofReal (N (u i)) ≤
        ENNReal.ofReal (((r.factorial : ℝ) / (2 : ℝ) ^ (r - 1)) * (2 : ℝ) ^ r *
          |(Matrix.of (fun i j => b j i)).det|) := by
  intro L
  have hN_zero : N 0 = 0 := by simpa using hN_smul 0 0
  have hN_neg : ∀ x, N (-x) = N x := fun x => by simpa using hN_smul (-1) x
  have hN_sub : ∀ x y, N (x - y) ≤ N x + N y := fun x y => by
    rw [sub_eq_add_neg]; exact (hN_add x (-y)).trans (by rw [hN_neg])
  -- Norm equivalence on `ℝ^r`: `∃ cN > 0, ∀ x, cN * ‖x‖ ≤ N x`.
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : Fin r → ℝ) 1).exists_isMinOn
    ⟨Pi.single ⟨0, by omega⟩ 1, by
      rw [Metric.mem_sphere, dist_zero_right]
      rw [Pi.norm_single]; simp⟩
    hN_cont.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    intro h; rw [h, Metric.mem_sphere, dist_self] at hx₀_mem; norm_num at hx₀_mem
  set cN := N x₀
  have hcN_pos : 0 < cN := hN_pos x₀ hx₀_ne
  have hN_lb : ∀ x : Fin r → ℝ, cN * ‖x‖ ≤ N x := fun x => by
    by_cases hx : x = 0
    · simp [hx, hN_zero]
    · have hnp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmin : N x₀ ≤ N (‖x‖⁻¹ • x) := hx₀_min (show ‖x‖⁻¹ • x ∈ Metric.sphere 0 1 by
        simp [norm_smul, hnp.ne'])
      rw [hN_smul, abs_of_pos (inv_pos.mpr hnp)] at hmin
      exact ((le_inv_mul_iff₀ hnp).mp hmin).trans_eq (by ring) |> fun h => by linarith
  have hfin_ball : ∀ R : ℝ, {x : Fin r → ℝ | x ∈ L ∧ N x ≤ R}.Finite := fun R => by
    let R' := max R 0 / cN
    have hcomp : IsCompact ((L : Set (Fin r → ℝ)) ∩ Metric.closedBall 0 R') :=
      (isCompact_closedBall (0 : Fin r → ℝ) R').inter_left
        L.toAddSubgroup.isClosed_of_discreteTopology
    have hfd : IsDiscrete ((L : Set (Fin r → ℝ)) ∩ Metric.closedBall 0 R') :=
      (inferInstance : DiscreteTopology L).isDiscrete.mono Set.inter_subset_left
    refine (hcomp.finite hfd).subset fun x ⟨hxL, hxN⟩ => ⟨hxL, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀ hcN_pos).mpr (by nlinarith [hN_lb x, le_max_left R 0])
  -- Step 1: Successive minima `v : Fin r → L`.
  have hsucc : ∀ k : ℕ, k ≤ r →
      ∃ v : Fin k → Fin r → ℝ,
        (∀ i, v i ∈ L) ∧
        LinearIndependent ℝ v ∧
        (∀ i j : Fin k, i ≤ j → N (v i) ≤ N (v j)) ∧
        (∀ i : Fin k, ∀ x ∈ L, N x < N (v i) → x ∈ span ℝ (v '' {j : Fin k | j < i})) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hvL, hvLI, hvmono, hvmin⟩ := ih (by omega)
      let S := span ℝ (Set.range v)
      have hdim : Module.finrank ℝ S = k := by rw [finrank_span_eq_card hvLI, Fintype.card_fin]
      have hex_out : ∃ x ∈ L, x ∉ S := by
        by_contra hall; push Not at hall
        have htop : ⊤ ≤ S := by
          rw [← b.span_eq, span_le]; rintro _ ⟨j, rfl⟩; exact hall (b j) (subset_span ⟨j, rfl⟩)
        have hge := Submodule.finrank_mono htop
        rw [finrank_top, Module.finrank_fin_fun, hdim] at hge; omega
      obtain ⟨x₁, hx₁L, hx₁S⟩ := hex_out
      classical
      let cand := (hfin_ball (N x₁)).toFinset.filter (fun x => x ∉ S)
      have hcand_ne : cand.Nonempty := ⟨x₁, Finset.mem_filter.mpr
        ⟨(hfin_ball _).mem_toFinset.mpr ⟨hx₁L, le_rfl⟩, hx₁S⟩⟩
      obtain ⟨w, hw_mem, hw_min⟩ := cand.exists_min_image N hcand_ne
      have hwL : w ∈ L := ((hfin_ball _).mem_toFinset.mp (Finset.mem_filter.mp hw_mem).1).1
      have hwS : w ∉ S := (Finset.mem_filter.mp hw_mem).2
      have hw_opt : ∀ x ∈ L, x ∉ S → N w ≤ N x := fun x hxL hxS => by
        by_cases hle : N x ≤ N x₁
        · exact hw_min x (Finset.mem_filter.mpr ⟨(hfin_ball _).mem_toFinset.mpr ⟨hxL, hle⟩, hxS⟩)
        · linarith [hw_min x₁ (Finset.mem_filter.mpr ⟨(hfin_ball _).mem_toFinset.mpr ⟨hx₁L, le_rfl⟩, hx₁S⟩)]
      refine ⟨Fin.snoc v w, ?_, ?_, ?_, ?_⟩
      · intro i; exact Fin.lastCases (by simpa using hwL) (fun j => by simpa using hvL j) i
      · rw [Fintype.linearIndependent_iff]; intro g hg
        rw [Fin.sum_univ_castSucc] at hg; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
        have hgl : g (Fin.last k) = 0 := by
          by_contra hne; apply hwS
          have hweq : w = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i := by
            have hadd := eq_neg_of_add_eq_zero_right hg
            have hmul := congrArg (fun z => (g (Fin.last k))⁻¹ • z) hadd
            simpa [smul_neg, inv_smul_smul₀ hne, neg_smul] using hmul
          rw [hweq]; exact S.smul_mem _ (S.sum_mem fun i _ => S.smul_mem _ (subset_span ⟨i, rfl⟩))
        rw [hgl, zero_smul, add_zero] at hg
        exact fun i => Fin.lastCases hgl ((Fintype.linearIndependent_iff.mp hvLI) _ hg) i
      · intro i j hij
        refine Fin.lastCases ?_ (fun j' => ?_) j hij
        · intro _
          refine Fin.lastCases (by simp only [Fin.snoc_last, le_rfl]) (fun i' => ?_) i
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          by_contra hlt; push Not at hlt
          exact hwS (span_mono (by rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩) (hvmin i' w hwL hlt))
        · refine Fin.lastCases (fun h => absurd h (by simp [Fin.le_def])) (fun i' h => ?_) i
          simp only [Fin.snoc_castSucc]; exact hvmono i' j' (by exact_mod_cast h)
      · intro i x hxL hxN
        revert hxN
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hxN'
          simp only [Fin.snoc_last] at hxN'
          by_contra hxS
          linarith [hw_opt x hxL (fun hm => hxS (span_mono (by
            rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, by simp [Fin.lt_def, j.isLt], by simp only [Fin.snoc_castSucc]⟩) hm))]
        · intro hxN'
          simp only [Fin.snoc_castSucc] at hxN'
          exact span_mono (by rintro _ ⟨j, hj, rfl⟩; exact ⟨j.castSucc, by simpa using hj, by simp only [Fin.snoc_castSucc]⟩)
            (hvmin i' x hxL hxN')
  obtain ⟨v, hvL, hvLI, hvmono, hvmin⟩ := hsucc r le_rfl
  -- Step 2: Change coordinates via `T : e_i ↦ v_i`.
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let bv : Module.Basis (Fin r) ℝ (Fin r → ℝ) := basisOfLinearIndependentOfCardEqFinrank hvLI (by simp)
  let T : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) := (Pi.basisFun ℝ (Fin r)).equiv bv (Equiv.refl (Fin r))
  have hTe : ∀ i : Fin r, T (Pi.single i 1) = v i := fun i => by
    rw [show Pi.single i (1 : ℝ) = (Pi.basisFun ℝ (Fin r)) i by simp [Pi.basisFun_apply],
      Module.Basis.equiv_apply, Equiv.refl_apply]
    simp [bv]
  let L' : Submodule ℤ (Fin r → ℝ) := L.map (T.symm.restrictScalars ℤ).toLinearMap
  let N' : (Fin r → ℝ) → ℝ := fun x => N (T x)
  have hN'_smul : ∀ c x, N' (c • x) = |c| * N' x := fun c x => by dsimp [N']; rw [map_smul, hN_smul]
  have hN'_add : ∀ x y, N' (x + y) ≤ N' x + N' y := fun x y => by dsimp [N']; rw [map_add]; exact hN_add _ _
  have hN'_neg : ∀ x, N' (-x) = N' x := fun x => by dsimp [N']; rw [map_neg, hN_neg]
  have hN'_cont : Continuous N' := hN_cont.comp T.toContinuousLinearMap.continuous
  let B' : Set (Fin r → ℝ) := {x | N' x < 1}
  have hB'_open : IsOpen B' := isOpen_lt hN'_cont continuous_const
  have hB'_conv : Convex ℝ B' := fun x hx y hy a b ha hb hab => by
    change N' (a • x + b • y) < 1
    calc N' (a • x + b • y) ≤ a * N' x + b * N' y :=
          (hN'_add _ _).trans_eq (by rw [hN'_smul, hN'_smul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | hpa
          · rw [show b = 1 by linarith]; linarith [show N' y < 1 from hy]
          · nlinarith [show N' x < 1 from hx, show N' y < 1 from hy]
      _ = 1 := by linarith
  have hvol_lt_eq : volume {x : Fin r → ℝ | N x < 1} = volume {x : Fin r → ℝ | N x ≤ 1} := by
    refine le_antisymm (measure_mono fun x hx => show N x ≤ 1 from le_of_lt hx) ?_
    have htend : ∀ n : ℕ, ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ r) *
        volume {x : Fin r → ℝ | N x ≤ 1} ≤ volume {x : Fin r → ℝ | N x < 1} := fun n => by
      set t : ℝ := 1 - 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by
        dsimp [t]; rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
      have ht1 : t < 1 := by dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have hsub : t • {x : Fin r → ℝ | N x ≤ 1} ⊆ {x : Fin r → ℝ | N x < 1} := by
        rintro _ ⟨x, hx, rfl⟩; change N (t • x) < 1; rw [hN_smul, abs_of_pos ht0]; nlinarith [show N x ≤ 1 from hx]
      have hsmul_eq : volume (t • {x : Fin r → ℝ | N x ≤ 1}) =
          ENNReal.ofReal (t ^ r) * volume {x : Fin r → ℝ | N x ≤ 1} := by
        rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos ht0 r)]
      exact hsmul_eq.symm.trans_le (measure_mono hsub)
    have hsup : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ r))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow r)
    have hmul := ENNReal.Tendsto.mul_const (b := volume {x : Fin r → ℝ | N x ≤ 1}) hsup
      (Or.inl (by norm_num : (1 : ENNReal) ≠ 0))
    rw [one_mul] at hmul
    exact le_of_tendsto' hmul htend
  let c : Fin r → ℝ := fun i => N (v i) / 2
  have hc_pos : ∀ i, 0 < c i := fun i => half_pos (hN_pos _ (hvLI.ne_zero i))
  have hc_mono : ∀ i j : Fin r, i ≤ j → c i ≤ c j := fun i j h => by dsimp [c]; linarith [hvmono i j h]
  have hmin' : ∀ (k : Fin r) (x : Fin r → ℝ), x ∈ L' → N' x < 2 * c k → ∀ j : Fin r, k ≤ j → x j = 0 := by
    intro k x hxL' hxN j hj
    rcases hxL' with ⟨y, hyL, rfl⟩
    have hy_in := hvmin k y hyL (by
      have hTT : T ((LinearEquiv.restrictScalars ℤ T.symm) y) = y := T.apply_symm_apply y
      dsimp [c, N'] at hxN; rw [hTT] at hxN; linarith)
    have hsub : span ℝ (v '' {t : Fin r | t < k}) ≤
        LinearMap.ker ((LinearMap.proj j).comp T.symm.toLinearMap) := by
      rw [span_le]; rintro _ ⟨t, ht, rfl⟩
      change (T.symm (v t)) j = 0
      rw [← hTe t, T.symm_apply_apply, Pi.single_eq_of_ne (fun h => by subst h; exact absurd ht (not_lt.mpr hj))]
    exact hsub hy_in
  have hZ_le : ∀ z : Fin r → ℤ, (fun i => (z i : ℝ)) ∈ L' := fun z =>
    ⟨∑ i : Fin r, z i • v i, L.sum_mem fun i _ => L.smul_mem _ (hvL i), by
      ext j
      change (T.symm (∑ i : Fin r, z i • v i)) j = (z j : ℝ)
      rw [map_sum]; simp_rw [map_zsmul, ← hTe, T.symm_apply_apply]
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h⟩
  have hL'_disc : DiscreteTopology L' := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp
      (discreteTopology_iff_isOpen_singleton_zero.mp (inferInstance : DiscreteTopology L))
    have h0U : (0 : Fin r → ℝ) ∈ U := by
      have : (0 : L) ∈ ((↑) : L → Fin r → ℝ) ⁻¹' U := by rw [hUeq]; simp
      exact this
    have hpre_eq : ((↑) : L' → Fin r → ℝ) ⁻¹' (T ⁻¹' U) = {0} := by
      ext ⟨x, hx⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hmem
        rcases hx with ⟨y, hy, rfl⟩
        have hTy : T ((LinearEquiv.restrictScalars ℤ T.symm) y) = y := T.apply_symm_apply y
        have : (⟨y, hy⟩ : L) ∈ ((↑) : L → Fin r → ℝ) ⁻¹' U := by simpa [hTy] using hmem
        rw [hUeq, Set.mem_singleton_iff] at this
        have hy0 : y = 0 := congrArg Subtype.val this
        exact Subtype.ext (by simp [hy0])
      · intro h0; have hx0 : x = 0 := congrArg Subtype.val h0; simpa [hx0, map_zero] using h0U
    rw [← hpre_eq]
    exact (hUopen.preimage T.toContinuousLinearMap.continuous).preimage continuous_subtype_val
  have hL'_lat : IsZLattice ℝ L' := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin r)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ?_
    have : (Pi.basisFun ℝ (Fin r)) i = fun j => ((if j = i then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      ext j; simp [Pi.basisFun_apply, Pi.single_apply]
    rw [this]; exact hZ_le _
  haveI := hL'_disc; haveI := hL'_lat
  -- Step 3: Fundamental monotonicity lemma for `g(t) = volume ((L' + t • B') ∩ F')`!
  let F_top := ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L')
  let Ω (t : ℝ) : Set (Fin r → ℝ) := ⋃ u : L', (fun x => u.1 + x) '' (t • B')
  have hopen_smul : ∀ t : ℝ, 0 < t → IsOpen (t • B') := fun t ht =>
    (Homeomorph.smulOfNeZero t ht.ne' : (Fin r → ℝ) ≃ₜ (Fin r → ℝ)).isOpenMap _ hB'_open
  have hΩ_meas : ∀ t : ℝ, 0 < t → MeasurableSet (Ω t) := fun t ht =>
    MeasurableSet.iUnion fun u => ((Homeomorph.addLeft u.1).isOpenMap _ (hopen_smul t ht)).measurableSet
  have hΩ_inv : ∀ t (u : L'), (fun x => u.1 + x) '' Ω t = Ω t := fun t u => by
    ext x; simp only [Ω, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨w, y, hy, rfl⟩, rfl⟩
      exact ⟨u + w, y, hy, by change (u + w).1 + y = u.1 + (w.1 + y); rw [Submodule.coe_add, add_assoc]⟩
    · rintro ⟨w, y, hy, rfl⟩
      exact ⟨(w - u).1 + y, ⟨w - u, y, hy, rfl⟩, by
        change u.1 + ((w - u).1 + y) = w.1 + y
        rw [Submodule.coe_sub]; abel⟩
  have hF_top_meas : MeasurableSet F_top := ZSpan.fundamentalDomain_measurableSet _
  have hF_top_uniq : ∀ x, ∃! u : L', u.1 + x ∈ F_top := fun x => by
    have hspan : span ℤ (Set.range ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L')) = L' := by
      simpa using (Module.Free.chooseBasis ℤ L').ofZLatticeBasis_span ℝ
    obtain ⟨⟨u, hu⟩, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain
      ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L') x
    have hu' : u ∈ L' := hspan ▸ hu
    have hmem : u + x ∈ F_top := by
      change (⟨u, hu⟩ : span ℤ (Set.range ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L'))) +ᵥ x ∈ F_top
      exact huniq.1
    refine ⟨⟨u, hu'⟩, hmem, fun ⟨w, hw⟩ hwm => ?_⟩
    apply Subtype.ext
    have hwm' : (⟨w, hspan.symm ▸ hw⟩ : span ℤ (Set.range ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L'))) +ᵥ x ∈ F_top := hwm
    exact congrArg (fun z : span ℤ (Set.range ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L')) => z.1)
      (huniq.2 ⟨w, hspan.symm ▸ hw⟩ hwm')
  have hvol_indep : ∀ (t : ℝ) (ht : 0 < t) (F : Set (Fin r → ℝ)),
      MeasurableSet F → (∀ x, ∃! u : L', u.1 + x ∈ F) →
      volume (Ω t ∩ F_top) = volume (Ω t ∩ F) := fun t ht F hFm hFu => by
    have h1 : Ω t ∩ F_top = ⋃ u : L', (Ω t ∩ F_top) ∩ ((fun x => u.1 + x) '' F) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
      exact ⟨fun hx => by obtain ⟨u, hu, _⟩ := hFu x; exact ⟨-u, hx, ⟨u.1 + x, hu, by simp⟩⟩,
        fun ⟨_, hx, _⟩ => hx⟩
    have h2 : Ω t ∩ F = ⋃ u : L', (Ω t ∩ F) ∩ ((fun x => (-u).1 + x) '' F_top) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
      exact ⟨fun hx => by obtain ⟨u, hu, _⟩ := hF_top_uniq x; exact ⟨u, hx, ⟨u.1 + x, hu, by simp⟩⟩,
        fun ⟨_, hx, _⟩ => hx⟩
    have hd1 : Pairwise (Disjoint on fun u : L' => (Ω t ∩ F_top) ∩ ((fun x => u.1 + x) '' F)) := by
      intro u₁ u₂ hne; change Disjoint _ _; rw [Set.disjoint_iff]
      rintro x ⟨⟨_, ⟨y₁, hy₁, rfl⟩⟩, ⟨_, ⟨y₂, hy₂, heq⟩⟩⟩
      have huniq := (hFu (u₁.1 + y₁)).unique
        (by show (-u₁).1 + (u₁.1 + y₁) ∈ F; simpa using hy₁)
        (by show (-u₂).1 + (u₁.1 + y₁) ∈ F
            have heq' : u₂.1 + y₂ = u₁.1 + y₁ := heq
            have : (-u₂).1 + (u₁.1 + y₁) = y₂ := by change -u₂.1 + (u₁.1 + y₁) = y₂; rw [← heq']; abel
            rwa [this])
      exact hne (neg_injective huniq)
    have hd2 : Pairwise (Disjoint on fun u : L' => (Ω t ∩ F) ∩ ((fun x => (-u).1 + x) '' F_top)) := by
      intro u₁ u₂ hne; change Disjoint _ _; rw [Set.disjoint_iff]
      rintro x ⟨⟨_, ⟨y₁, hy₁, rfl⟩⟩, ⟨_, ⟨y₂, hy₂, heq⟩⟩⟩
      have huniq := (hF_top_uniq ((-u₁).1 + y₁)).unique
        (by show u₁.1 + ((-u₁).1 + y₁) ∈ F_top; simpa using hy₁)
        (by show u₂.1 + ((-u₁).1 + y₁) ∈ F_top
            have heq' : (-u₂).1 + y₂ = (-u₁).1 + y₁ := heq
            have : u₂.1 + ((-u₁).1 + y₁) = y₂ := by rw [← heq']; change u₂.1 + (-u₂.1 + y₂) = y₂; abel
            rwa [this])
      exact hne huniq
    rw [h1, measure_iUnion hd1 fun u => ((hΩ_meas t ht).inter hF_top_meas).inter (by
      have : (fun x => u.1 + x) '' F = (fun x => -u.1 + x) ⁻¹' F := by
        ext x; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, h⟩ => by convert hy using 1; rw [← h]; abel,
          fun h => ⟨-u.1 + x, h, by abel⟩⟩
      rw [this]; exact hFm.preimage (measurable_const.add measurable_id))]
    trans ∑' u : L', volume ((Ω t ∩ F) ∩ ((fun x => (-u).1 + x) '' F_top))
    · refine tsum_congr fun u => ?_
      have hmv : volume ((fun x => -u.1 + x) '' ((Ω t ∩ F_top) ∩ ((fun x => u.1 + x) '' F))) =
          volume ((Ω t ∩ F_top) ∩ ((fun x => u.1 + x) '' F)) := by
        rw [Set.image_add_left, measure_preimage_add]
      rw [← hmv]; congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff]
      exact ⟨fun ⟨w, ⟨⟨hwO, hwT⟩, ⟨z, hzF, hzw⟩⟩, hx⟩ =>
          ⟨⟨by rw [← hΩ_inv t (-u)]; exact ⟨w, hwO, hx⟩, by rw [← hx, ← hzw]; simpa using hzF⟩,
            ⟨w, hwT, hx⟩⟩,
        fun ⟨⟨hxO, hxF⟩, ⟨w, hwT, hx⟩⟩ =>
          ⟨w, ⟨⟨by rw [← hΩ_inv t u]; exact ⟨x, hxO, by rw [← hx]; simp⟩, hwT⟩,
            ⟨x, hxF, by rw [← hx]; simp⟩⟩, hx⟩⟩
    · rw [← measure_iUnion hd2 fun u => ((hΩ_meas t ht).inter hFm).inter (by
        have : (fun x => (-u).1 + x) '' F_top = (fun x => u.1 + x) ⁻¹' F_top := by
          ext x; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨y, hy, h⟩ => by
              convert hy using 1; rw [← h]; change u.1 + (-u.1 + y) = y; abel,
            fun h => ⟨u.1 + x, h, by change -u.1 + (u.1 + x) = x; abel⟩⟩
        rw [this]; exact hF_top_meas.preimage (measurable_const.add measurable_id)), ← h2]
  have hmono_step : ∀ (k : ℕ) (hk : k ≤ r) (t₁ t₂ : ℝ),
      0 < t₁ → t₁ ≤ t₂ → (∀ h : k < r, t₂ ≤ c ⟨k, h⟩) →
      ENNReal.ofReal (t₂ ^ (r - k)) * volume (Ω t₁ ∩ F_top) ≤
      ENNReal.ofReal (t₁ ^ (r - k)) * volume (Ω t₂ ∩ F_top) :=
    minkowski_mono_step L' hL'_disc hZ_le N' hN'_smul hN'_add hN'_neg c hmin' F_top hF_top_meas hB'_conv hopen_smul hΩ_meas hvol_indep
  -- Chain `hmono_step` from `k = 0` (`t = c 0`) to `k = r` (`t = c (r-1)`):
  have hchain : ∀ k : ℕ, (hk : k < r) →
      volume B' * ENNReal.ofReal ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i) *
        (c ⟨k, hk⟩) ^ (r - k)) ≤ volume (Ω (c ⟨k, hk⟩) ∩ F_top) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun i : Fin r => i.1 < 0) = ∅ := by ext i; simp
      rw [hfilt, Finset.prod_empty, one_mul, Nat.sub_zero]
      have hbase := hmono_step 0 (by omega) (c ⟨0, hk⟩) (c ⟨0, hk⟩) (hc_pos _) le_rfl (fun _ => le_rfl)
      -- Directly compute `volume (Ω (c 0) ∩ F_top) = (c 0)^r * volume B'`!
      have hdisj : Pairwise (Disjoint on fun u : L' => (fun x => u.1 + x) '' (c ⟨0, hk⟩ • B')) := by
        intro u₁ u₂ hne; change Disjoint _ _; rw [Set.disjoint_iff]
        rintro x ⟨⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, heq⟩⟩
        rcases hb₁ with ⟨z₁, hz₁, rfl⟩; rcases hb₂ with ⟨z₂, hz₂, rfl⟩
        have hn : N' (u₁.1 - u₂.1) < 2 * c ⟨0, hk⟩ := by
          have hsub : u₁.1 - u₂.1 = c ⟨0, hk⟩ • (z₂ - z₁) := by
            ext i; have := congrFun heq i; simp [Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
          rw [hsub, hN'_smul, abs_of_pos (hc_pos _)]
          have h12 : N' (z₂ - z₁) < 2 := by
            calc N' (z₂ - z₁) ≤ N' z₂ + N' z₁ := by rw [sub_eq_add_neg]; exact (hN'_add _ _).trans (by rw [hN'_neg])
              _ < 1 + 1 := add_lt_add hz₂ hz₁
              _ = 2 := by norm_num
          nlinarith [hc_pos ⟨0, hk⟩]
        have hu0 : u₁.1 - u₂.1 = 0 := funext fun j =>
          hmin' ⟨0, hk⟩ (u₁.1 - u₂.1) (L'.sub_mem u₁.2 u₂.2) hn j (by simp [Fin.le_def])
        exact hne (Subtype.ext (sub_eq_zero.mp hu0))
      have hcov : Ω (c ⟨0, hk⟩) ∩ F_top = ⋃ u : L', ((fun x => u.1 + x) '' (c ⟨0, hk⟩ • B')) ∩ F_top :=
        Set.iUnion_inter _ _
      rw [hcov, measure_iUnion (fun u₁ u₂ hne => (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun u => ((Homeomorph.addLeft u.1).isOpenMap _ (hopen_smul _ (hc_pos _))).measurableSet.inter hF_top_meas)]
      have htsum : ∑' u : L', volume (((fun x => u.1 + x) '' (c ⟨0, hk⟩ • B')) ∩ F_top) =
          volume (c ⟨0, hk⟩ • B') := by
        have h1 : ∀ u : L', volume (((fun x => u.1 + x) '' (c ⟨0, hk⟩ • B')) ∩ F_top) =
            volume ((c ⟨0, hk⟩ • B') ∩ ((fun x => -u.1 + x) '' F_top)) := fun u => by
          have hmv : volume ((fun x => -u.1 + x) '' (((fun x => u.1 + x) '' (c ⟨0, hk⟩ • B')) ∩ F_top)) =
              volume (((fun x => u.1 + x) '' (c ⟨0, hk⟩ • B')) ∩ F_top) := by
            rw [Set.image_add_left, measure_preimage_add]
          rw [← hmv]
          congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff]
          exact ⟨fun ⟨w, ⟨hwB, hwF⟩, hx⟩ => ⟨by rcases hwB with ⟨z, hz, rfl⟩; convert hz using 1; rw [← hx]; abel, ⟨w, hwF, hx⟩⟩,
            fun ⟨hxB, ⟨w, hwF, hx⟩⟩ => ⟨w, ⟨⟨x, hxB, by rw [← hx]; simp⟩, hwF⟩, hx⟩⟩
        simp_rw [h1]
        rw [← measure_iUnion (fun u₁ u₂ hne => by
            change Disjoint _ _; rw [Set.disjoint_iff]
            rintro x ⟨⟨_, ⟨y₁, hy₁, rfl⟩⟩, ⟨_, ⟨y₂, hy₂, h⟩⟩⟩
            have huniq := (hF_top_uniq (-u₁.1 + y₁)).unique
              (by show u₁.1 + (-u₁.1 + y₁) ∈ F_top; simpa using hy₁)
              (by show u₂.1 + (-u₁.1 + y₁) ∈ F_top
                  have : u₂.1 + (-u₁.1 + y₁) = y₂ := by
                    have := congrArg (fun z => u₂.1 + z) h.symm; dsimp at this; rw [this]; simp
                  rwa [this])
            exact hne huniq)
          (fun u => (hopen_smul _ (hc_pos _)).measurableSet.inter (by
            have : (fun x => -u.1 + x) '' F_top = (fun x => u.1 + x) ⁻¹' F_top := by
              ext x; simp only [Set.mem_image, Set.mem_preimage]
              exact ⟨fun ⟨y, hy, h⟩ => by convert hy using 1; rw [← h]; abel,
                fun h => ⟨u.1 + x, h, by abel⟩⟩
            rw [this]; exact hF_top_meas.preimage (measurable_const.add measurable_id)))]
        have : (⋃ u : L', (c ⟨0, hk⟩ • B') ∩ ((fun x => -u.1 + x) '' F_top)) = c ⟨0, hk⟩ • B' := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image]
          exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => by obtain ⟨u, hu, _⟩ := hF_top_uniq x; exact ⟨u, hx, ⟨u.1 + x, hu, by simp⟩⟩⟩
        rw [this]
      rw [htsum, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos (hc_pos _) r), mul_comm]
    | succ k ih =>
      intro hk
      have hk' : k < r := by omega
      have hih := ih hk'
      have hst := hmono_step (k + 1) (by omega) (c ⟨k, hk'⟩) (c ⟨k + 1, hk⟩)
        (hc_pos _) (hc_mono _ _ (by simp [Fin.le_def])) (fun _ => le_rfl)
      have hpow_ne : ENNReal.ofReal ((c ⟨k, hk'⟩) ^ (r - (k + 1))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (pow_pos (hc_pos _) _)).ne'
      have hpow_top : ENNReal.ofReal ((c ⟨k, hk'⟩) ^ (r - (k + 1))) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hprod_split : (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k + 1), c i) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i) * c ⟨k, hk'⟩ := by
        have hins : Finset.univ.filter (fun i : Fin r => i.1 < k + 1) =
            insert ⟨k, hk'⟩ (Finset.univ.filter (fun i : Fin r => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hins, Finset.prod_insert (by simp), mul_comm]
      have hmul_le : ENNReal.ofReal ((c ⟨k, hk'⟩) ^ (r - (k + 1))) *
          (volume B' * ENNReal.ofReal ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k + 1), c i) *
            (c ⟨k + 1, hk⟩) ^ (r - (k + 1)))) ≤
          ENNReal.ofReal ((c ⟨k, hk'⟩) ^ (r - (k + 1))) * volume (Ω (c ⟨k + 1, hk⟩) ∩ F_top) := by
        refine le_trans ?_ hst
        have hrearr : ENNReal.ofReal ((c ⟨k, hk'⟩) ^ (r - (k + 1))) *
            (volume B' * ENNReal.ofReal ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k + 1), c i) *
              (c ⟨k + 1, hk⟩) ^ (r - (k + 1)))) =
            ENNReal.ofReal ((c ⟨k + 1, hk⟩) ^ (r - (k + 1))) *
            (volume B' * ENNReal.ofReal ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i) *
              (c ⟨k, hk'⟩) ^ (r - k))) := by
          rw [hprod_split, show r - k = (r - (k + 1)) + 1 by omega, pow_succ]
          have hnn1 : 0 ≤ (c ⟨k, hk'⟩) ^ (r - (k + 1)) := pow_nonneg (hc_pos _).le _
          have hnn2 : 0 ≤ (c ⟨k + 1, hk⟩) ^ (r - (k + 1)) := pow_nonneg (hc_pos _).le _
          have hnn3 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i :=
            Finset.prod_nonneg fun i _ => (hc_pos i).le
          calc _ = volume B' * (ENNReal.ofReal ((c ⟨k, hk'⟩) ^ (r - (k + 1))) *
                  ENNReal.ofReal ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i) *
                    c ⟨k, hk'⟩ * (c ⟨k + 1, hk⟩) ^ (r - (k + 1)))) := by ring
            _ = volume B' * ENNReal.ofReal ((c ⟨k, hk'⟩) ^ (r - (k + 1)) *
                  ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i) *
                    c ⟨k, hk'⟩ * (c ⟨k + 1, hk⟩) ^ (r - (k + 1)))) := by
                  rw [ENNReal.ofReal_mul hnn1]
            _ = volume B' * ENNReal.ofReal ((c ⟨k + 1, hk⟩) ^ (r - (k + 1)) *
                  ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i) *
                    ((c ⟨k, hk'⟩) ^ (r - (k + 1)) * c ⟨k, hk'⟩))) := by ring_nf
            _ = volume B' * (ENNReal.ofReal ((c ⟨k + 1, hk⟩) ^ (r - (k + 1))) *
                  ENNReal.ofReal ((∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k), c i) *
                    ((c ⟨k, hk'⟩) ^ (r - (k + 1)) * c ⟨k, hk'⟩))) := by
                  rw [ENNReal.ofReal_mul hnn2]
            _ = _ := by ring
        rw [hrearr]
        exact mul_le_mul_right hih _
      exact (ENNReal.mul_le_mul_iff_right hpow_ne hpow_top).mp hmul_le
  -- Conclude `volume B' * ∏ c i ≤ volume F_top`!
  have hmink_L' : volume B' * ∏ i : Fin r, ENNReal.ofReal (c i) ≤ volume F_top := by
    have hc_last := hchain (r - 1) (by omega)
    have hfilt : Finset.univ = insert (⟨r - 1, by omega⟩ : Fin r)
        (Finset.univ.filter (fun i : Fin r => i.1 < r - 1)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
      have := i.isLt; omega
    have hprod_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < r - 1), c i) *
        (c ⟨r - 1, by omega⟩) ^ (r - (r - 1)) = ∏ i : Fin r, c i := by
      rw [show r - (r - 1) = 1 by omega, pow_one, mul_comm, ← Finset.prod_insert (by simp), ← hfilt]
    rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg (fun i _ => (hc_pos i).le)] at hc_last
    exact hc_last.trans (measure_mono Set.inter_subset_right)
  -- Transform back via `T` to get `volume {x | N x ≤ 1} * ∏ N (v i) ≤ 2^r * |det b|`!
  have hmink_v : volume {x : Fin r → ℝ | N x ≤ 1} * ∏ i : Fin r, ENNReal.ofReal (N (v i)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ r * |(Matrix.of (fun i j => b j i)).det|) := by
    have hvol_B' : volume B' = ENNReal.ofReal |(T.symm.toLinearMap.det)| * volume {x : Fin r → ℝ | N x < 1} := by
      have : B' = T.toLinearMap ⁻¹' {x | N x < 1} := by
        ext x; rfl
      rw [this]
      exact Measure.addHaar_preimage_linearEquiv volume T {x | N x < 1}
    have hvol_F : volume F_top = ENNReal.ofReal |(T.symm.toLinearMap.det)| *
        ENNReal.ofReal |(Matrix.of (fun i j => b j i)).det| := by
      have hcov_L' : volume F_top = ENNReal.ofReal (ZLattice.covolume L') := by
        have hspan : span ℤ (Set.range ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L')) = L' := by
          simpa using (Module.Free.chooseBasis ℤ L').ofZLatticeBasis_span ℝ
        have hfd := ZSpan.isAddFundamentalDomain ((Module.Free.chooseBasis ℤ L').ofZLatticeBasis ℝ L') volume
        rw [hspan] at hfd
        have h := ZLattice.covolume_eq_measure_fundamentalDomain L' volume hfd
        have hlt : volume F_top ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
        rw [← ENNReal.ofReal_toReal hlt]; congr 1
        simpa [Measure.real] using h.symm
      rw [hcov_L']
      have hdet_L' : ZLattice.covolume L' = |(T.symm.toLinearMap.det)| * ZLattice.covolume L := by
        have hbL_li : LinearIndependent ℤ (fun i : Fin r => (⟨b i, subset_span ⟨i, rfl⟩⟩ : L)) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h0 : ∑ i : Fin r, (g i : ℝ) • b i = 0 := by
            have := congrArg Subtype.val hg; simpa [← Int.cast_smul_eq_zsmul ℝ] using this
          exact fun i => by exact_mod_cast (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h0 i
        have hbL_sp : ⊤ ≤ span ℤ (Set.range (fun i : Fin r => (⟨b i, subset_span ⟨i, rfl⟩⟩ : L))) := by
          rintro ⟨x, hx⟩ _
          have hrepr := (b.mem_span_iff_repr_mem ℤ x).mp hx
          choose t ht using hrepr
          have hxeq : (⟨x, hx⟩ : L) = ∑ i : Fin r, t i • (⟨b i, subset_span ⟨i, rfl⟩⟩ : L) := by
            apply Subtype.ext; rw [Submodule.coe_sum]
            change x = ∑ i : Fin r, t i • b i
            have := b.sum_repr x; rw [← this]
            exact Finset.sum_congr rfl fun i _ => by
              rw [← ht i]; change ((algebraMap ℤ ℝ) (t i)) • b i = t i • b i; rw [eq_intCast, Int.cast_smul_eq_zsmul ℝ]
          rw [hxeq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        let bL : Module.Basis (Fin r) ℤ L := Module.Basis.mk hbL_li hbL_sp
        have hbL_coe : ∀ i, (bL i : Fin r → ℝ) = b i := fun i => by simp [bL]
        let fL : L ≃ₗ[ℤ] L' :=
          { toFun := fun x => ⟨T.symm x.1, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y => ⟨T y.1, by
              rcases y.2 with ⟨x, hx, h⟩
              change T.symm x = y.1 at h
              rw [← h, T.apply_symm_apply]; exact hx⟩
            map_add' := fun x y => Subtype.ext (map_add T.symm x.1 y.1)
            map_smul' := fun c x => Subtype.ext (map_zsmul T.symm c x.1)
            left_inv := fun x => Subtype.ext (T.apply_symm_apply x.1)
            right_inv := fun y => Subtype.ext (T.symm_apply_apply y.1) }
        let bL' : Module.Basis (Fin r) ℤ L' := bL.map fL
        rw [ZLattice.covolume_eq_det L' bL', ZLattice.covolume_eq_det L bL]
        have hM_eq : Matrix.of (fun i j => (bL' j : Fin r → ℝ) i) =
            (LinearMap.toMatrix (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin r)) T.symm.toLinearMap) *
            Matrix.of (fun i j => (bL j : Fin r → ℝ) i) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.of_apply, LinearMap.toMatrix_apply,
            Pi.basisFun_apply, Pi.basisFun_repr, bL', Module.Basis.map_apply, hbL_coe]
          have hfl : ((fL (bL j)) : Fin r → ℝ) i = (T.symm (b j)) i := by
            show (T.symm (bL j : Fin r → ℝ)) i = (T.symm (b j)) i
            rw [hbL_coe]
          rw [hfl]
          have hbj : b j = ∑ k : Fin r, b j k • Pi.single k (1 : ℝ) := by
            ext t; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hbj, map_sum]
          simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
          rfl
        have hdet_eq : (Matrix.of (Subtype.val ∘ ⇑bL')).det =
            (LinearMap.toMatrix (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin r)) T.symm.toLinearMap).det *
            (Matrix.of (Subtype.val ∘ ⇑bL)).det := by
          rw [show (Matrix.of (Subtype.val ∘ ⇑bL')).det = (Matrix.of (fun i j => (bL' j : Fin r → ℝ) i)).det by
              rw [← Matrix.det_transpose]; rfl,
            show (Matrix.of (Subtype.val ∘ ⇑bL)).det = (Matrix.of (fun i j => (bL j : Fin r → ℝ) i)).det by
              rw [← Matrix.det_transpose]; rfl,
            hM_eq, Matrix.det_mul]
        rw [hdet_eq, abs_mul, LinearMap.det_toMatrix]
      rw [hdet_L', ← ENNReal.ofReal_mul (abs_nonneg _)]
      have hcov_b : ZLattice.covolume L = |(Matrix.of (fun i j => b j i)).det| := by
        have hbL_li : LinearIndependent ℤ (fun i : Fin r => (⟨b i, subset_span ⟨i, rfl⟩⟩ : L)) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h0 : ∑ i : Fin r, (g i : ℝ) • b i = 0 := by
            have := congrArg Subtype.val hg; simpa [← Int.cast_smul_eq_zsmul ℝ] using this
          exact fun i => by exact_mod_cast (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h0 i
        have hbL_sp : ⊤ ≤ span ℤ (Set.range (fun i : Fin r => (⟨b i, subset_span ⟨i, rfl⟩⟩ : L))) := by
          rintro ⟨x, hx⟩ _
          choose t ht using (b.mem_span_iff_repr_mem ℤ x).mp hx
          have hxeq : (⟨x, hx⟩ : L) = ∑ i : Fin r, t i • (⟨b i, subset_span ⟨i, rfl⟩⟩ : L) := by
            apply Subtype.ext; rw [Submodule.coe_sum]
            change x = ∑ i : Fin r, t i • b i
            rw [← b.sum_repr x]; exact Finset.sum_congr rfl fun i _ => by
              rw [← ht i]; change ((algebraMap ℤ ℝ) (t i)) • b i = t i • b i; rw [eq_intCast, Int.cast_smul_eq_zsmul ℝ]
          rw [hxeq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (t i) (Submodule.subset_span ⟨i, rfl⟩)
        let bL : Module.Basis (Fin r) ℤ L := Module.Basis.mk hbL_li hbL_sp
        rw [ZLattice.covolume_eq_det L bL, ← Matrix.det_transpose]
        congr 2; ext i j; simp [bL]
      exact congrArg ENNReal.ofReal (congrArg (|(T.symm.toLinearMap.det)| * ·) hcov_b)
    rw [hvol_B', hvol_F, hvol_lt_eq] at hmink_L'
    have hdetT_pos : 0 < |(T.symm.toLinearMap.det)| := abs_pos.mpr (LinearEquiv.isUnit_det' T.symm).ne_zero
    rw [mul_assoc] at hmink_L'
    have hcancel := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hdetT_pos).ne' ENNReal.ofReal_ne_top).mp hmink_L'
    have h2prod : ∏ i : Fin r, ENNReal.ofReal (N (v i)) =
        ENNReal.ofReal ((2 : ℝ) ^ r) * ∏ i : Fin r, ENNReal.ofReal (c i) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hN_nonneg (v i)),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hc_pos i).le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : (2 : ℝ) ^ r = ∏ _i : Fin r, (2 : ℝ) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by dsimp [c]; ring
    rw [h2prod, ← mul_assoc, mul_comm (volume _), mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hcancel _
  -- Step 4: Triangular basis reduction!
  -- From `v_0, ..., v_{r-1}` (with `N (v_0) ≤ ... ≤ N (v_{r-1})`) build a `ℤ`-basis `u_0, ..., u_{r-1}`
  -- of `L` with `N (u_k) ≤ max 1 ((k+1)/2) * N (v_k)`!
  have hred := triangular_basis_reduction L N hN_nonneg hN_zero hN_smul hN_add hfin_ball v hvL hvmono T hTe
  obtain ⟨u, huL, _, huGen, huLI, huBnd⟩ := hred r le_rfl
  refine ⟨u, huL, fun x hxL => huGen x hxL (by
      have h1 : ({j : Fin r | j.1 < r} : Set (Fin r)) = Set.univ := by ext j; simp
      have hsp : span ℝ (Set.range v) = ⊤ := by simpa [bv] using bv.span_eq
      rw [h1, Set.image_univ, hsp]
      exact Submodule.mem_top),
    huLI, ?_⟩
  have hprod_red : ∏ i : Fin r, max 1 (((i.1 + 1 : ℕ) : ℝ) / 2) = (r.factorial : ℝ) / (2 : ℝ) ^ (r - 1) := by
    have hfac : ∀ n : ℕ, 1 ≤ n →
        ∏ i : Fin n, max (1 : ℝ) (((i.1 + 1 : ℕ) : ℝ) / 2) = (n.factorial : ℝ) / (2 : ℝ) ^ (n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rw [Fin.prod_univ_castSucc]
        cases n with
        | zero => norm_num
        | succ n' =>
          have hih := ih (by omega)
          simp only [Fin.val_castSucc, Fin.val_last] at hih ⊢
          rw [hih, max_eq_right (by
            have : (2 : ℝ) ≤ ((n' + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n' + 1 + 1 by omega)
            linarith)]
          rw [show (n' + 1 + 1) - 1 = (n' + 1 - 1) + 1 by omega, pow_succ,
            show (n' + 1 + 1).factorial = (n' + 2) * (n' + 1).factorial from Nat.factorial_succ (n' + 1)]
          push_cast; field_simp; ring
    exact hfac r hr
  have hprod_u : ∏ i : Fin r, ENNReal.ofReal (N (u i)) ≤
      ENNReal.ofReal ((r.factorial : ℝ) / (2 : ℝ) ^ (r - 1)) * ∏ i : Fin r, ENNReal.ofReal (N (v i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hN_nonneg (u i)),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hN_nonneg (v i)),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hprod_red, ← Finset.prod_mul_distrib]
    have hple : ∀ S : Finset (Fin r),
        ∏ i ∈ S, N (u i) ≤ ∏ i ∈ S, max 1 (((i.1 + 1 : ℕ) : ℝ) / 2) * N (v i) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ihS =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (huBnd a) ihS (Finset.prod_nonneg fun i _ => hN_nonneg _)
          (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (hN_nonneg _))
    exact hple Finset.univ
  calc volume {x : Fin r → ℝ | N x ≤ 1} * ∏ i : Fin r, ENNReal.ofReal (N (u i))
      ≤ volume {x : Fin r → ℝ | N x ≤ 1} *
          (ENNReal.ofReal ((r.factorial : ℝ) / (2 : ℝ) ^ (r - 1)) * ∏ i : Fin r, ENNReal.ofReal (N (v i))) :=
        mul_le_mul_right hprod_u _
    _ = ENNReal.ofReal ((r.factorial : ℝ) / (2 : ℝ) ^ (r - 1)) *
          (volume {x : Fin r → ℝ | N x ≤ 1} * ∏ i : Fin r, ENNReal.ofReal (N (v i))) := by ring
    _ ≤ ENNReal.ofReal ((r.factorial : ℝ) / (2 : ℝ) ^ (r - 1)) *
          ENNReal.ofReal ((2 : ℝ) ^ r * |(Matrix.of (fun i j => b j i)).det|) :=
        mul_le_mul_right hmink_v _
    _ = ENNReal.ofReal (((r.factorial : ℝ) / (2 : ℝ) ^ (r - 1)) * (2 : ℝ) ^ r *
          |(Matrix.of (fun i j => b j i)).det|) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]

end UnitReducedCoordinates
