import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWKernelBridge

/-!
# Measure-Theoretic TV Extension & Multi-Time RW Factorization

1. Elementary Monotone Class Theorem for algebras of sets.
2. Finite measures `realMeasure` and `refMeasure` on `J × Y` (`J = Fin r → ℕ`, `Y = Fin r → ℚ → X`)
   and reduction of total variation bounds `|μ_real(B) - μ_ref(B)| ≤ E` for arbitrary
   `MeasurableSet B` to finite-dimensional cylinder sets `proj_Q ⁻¹' S_fin` with finite
   `Q : Finset ℚ` and finite `S_fin : Finset (J × (Fin r → Q → X))`.
3. Exact multi-time product formula for the continuous-time simple random walk `rw`
   and strict positivity / Lipschitz continuity of `TothGreen.kernel`.
-/

namespace TothJBE

open scoped BigOperators Classical
open MeasureTheory

noncomputable section

/-! ## Section 1: Monotone Class Theorem for Algebras -/

/-- A collection of sets closed under countable increasing unions and countable decreasing
intersections. -/
def IsMonotoneClass {α : Type*} (M : Set (Set α)) : Prop :=
  (∀ f : ℕ → Set α, Monotone f → (∀ n, f n ∈ M) → (⋃ n, f n) ∈ M) ∧
  (∀ f : ℕ → Set α, Antitone f → (∀ n, f n ∈ M) → (⋂ n, f n) ∈ M)

/-- A Boolean algebra of sets (contains `∅`, closed under complements and binary unions). -/
def IsSetAlgebra {α : Type*} (A : Set (Set α)) : Prop :=
  ∅ ∈ A ∧ (∀ s ∈ A, sᶜ ∈ A) ∧ (∀ s ∈ A, ∀ t ∈ A, s ∪ t ∈ A)

/-- Halmos's Monotone Class Theorem: if `A` is an algebra of sets and `M` is a monotone class
containing `A`, then every `generateFrom A`-measurable set lies in `M`. -/
theorem monotone_class_theorem {α : Type*} {A M : Set (Set α)}
    (hA : IsSetAlgebra A) (hM : IsMonotoneClass M) (hAM : A ⊆ M) :
    ∀ s : Set α, MeasurableSet[MeasurableSpace.generateFrom A] s → s ∈ M := by
  let M0 : Set (Set α) := {s | ∀ N : Set (Set α), IsMonotoneClass N → A ⊆ N → s ∈ N}
  have hAM0 : A ⊆ M0 := fun s hs N _ hAN => hAN hs
  have hM0M : M0 ⊆ M := fun s hs => hs M hM hAM
  have hM0_mono : IsMonotoneClass M0 := by
    refine ⟨fun f hf hfm N hN hAN => hN.1 f hf (fun n => hfm n N hN hAN),
      fun f hf hfm N hN hAN => hN.2 f hf (fun n => hfm n N hN hAN)⟩
  have hM0_compl : ∀ s ∈ M0, sᶜ ∈ M0 := by
    let Mc : Set (Set α) := {s | s ∈ M0 ∧ sᶜ ∈ M0}
    have hMc_mono : IsMonotoneClass Mc := by
      refine ⟨fun f hf hfm => ⟨hM0_mono.1 f hf (fun n => (hfm n).1), ?_⟩,
        fun f hf hfm => ⟨hM0_mono.2 f hf (fun n => (hfm n).1), ?_⟩⟩
      · rw [Set.compl_iUnion]
        exact hM0_mono.2 (fun n => (f n)ᶜ) (fun m n hmn => Set.compl_subset_compl.mpr (hf hmn))
          (fun n => (hfm n).2)
      · rw [Set.compl_iInter]
        exact hM0_mono.1 (fun n => (f n)ᶜ) (fun m n hmn => Set.compl_subset_compl.mpr (hf hmn))
          (fun n => (hfm n).2)
    have hAMc : A ⊆ Mc := fun s hs => ⟨hAM0 hs, hAM0 (hA.2.1 s hs)⟩
    intro s hs; exact (hs Mc hMc_mono hAMc).2
  have hM0_union_A : ∀ s ∈ A, ∀ t ∈ M0, s ∪ t ∈ M0 := by
    intro s hs
    let M1 : Set (Set α) := {t | t ∈ M0 ∧ s ∪ t ∈ M0}
    have hM1_mono : IsMonotoneClass M1 := by
      refine ⟨fun f hf hfm => ⟨hM0_mono.1 f hf (fun n => (hfm n).1), ?_⟩,
        fun f hf hfm => ⟨hM0_mono.2 f hf (fun n => (hfm n).1), ?_⟩⟩
      · rw [Set.union_iUnion]
        exact hM0_mono.1 (fun n => s ∪ f n) (fun m n hmn => Set.union_subset_union_right s (hf hmn))
          (fun n => (hfm n).2)
      · rw [Set.union_iInter]
        exact hM0_mono.2 (fun n => s ∪ f n) (fun m n hmn => Set.union_subset_union_right s (hf hmn))
          (fun n => (hfm n).2)
    have hAM1 : A ⊆ M1 := fun t ht => ⟨hAM0 ht, hAM0 (hA.2.2 s hs t ht)⟩
    intro t ht; exact (ht M1 hM1_mono hAM1).2
  have hM0_union : ∀ s ∈ M0, ∀ t ∈ M0, s ∪ t ∈ M0 := by
    intro s hs t ht
    let M2 : Set (Set α) := {u | u ∈ M0 ∧ u ∪ t ∈ M0}
    have hM2_mono : IsMonotoneClass M2 := by
      refine ⟨fun f hf hfm => ⟨hM0_mono.1 f hf (fun n => (hfm n).1), ?_⟩,
        fun f hf hfm => ⟨hM0_mono.2 f hf (fun n => (hfm n).1), ?_⟩⟩
      · rw [Set.iUnion_union]
        exact hM0_mono.1 (fun n => f n ∪ t) (fun m n hmn => Set.union_subset_union_left t (hf hmn))
          (fun n => (hfm n).2)
      · rw [Set.iInter_union]
        exact hM0_mono.2 (fun n => f n ∪ t) (fun m n hmn => Set.union_subset_union_left t (hf hmn))
          (fun n => (hfm n).2)
    have hAM2 : A ⊆ M2 := fun u hu => ⟨hAM0 hu, hM0_union_A u hu t ht⟩
    exact (hs M2 hM2_mono hAM2).2
  have hM0_iUnion : ∀ f : ℕ → Set α, (∀ n, f n ∈ M0) → (⋃ n, f n) ∈ M0 := by
    intro f hfm
    let g : ℕ → Set α := fun n => ⋃ k ≤ n, f k
    have hg_mem : ∀ n, g n ∈ M0 := by
      intro n
      induction n with
      | zero =>
        have : g 0 = f 0 := by ext x; simp [g]
        rw [this]; exact hfm 0
      | succ n ih =>
        have : g (n + 1) = g n ∪ f (n + 1) := by
          ext x; simp only [g, Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨k, hk, hxk⟩
            rcases Nat.lt_or_eq_of_le hk with hlt | rfl
            · exact Or.inl ⟨k, Nat.lt_succ_iff.mp hlt, hxk⟩
            · exact Or.inr hxk
          · rintro (⟨k, hk, hxk⟩ | hxk)
            · exact ⟨k, Nat.le_succ_of_le hk, hxk⟩
            · exact ⟨n + 1, le_rfl, hxk⟩
        rw [this]; exact hM0_union _ ih _ (hfm (n + 1))
    have hg_mono : Monotone g := fun m n hmn x hx => by
      simp only [g, Set.mem_iUnion] at hx ⊢
      obtain ⟨k, hk, hxk⟩ := hx
      exact ⟨k, hk.trans hmn, hxk⟩
    have heq : (⋃ n, f n) = ⋃ n, g n := by
      ext x; simp only [g, Set.mem_iUnion]
      exact ⟨fun ⟨n, hxn⟩ => ⟨n, n, le_rfl, hxn⟩, fun ⟨_, k, _, hxk⟩ => ⟨k, hxk⟩⟩
    rw [heq]; exact hM0_mono.1 g hg_mono hg_mem
  let ms : MeasurableSpace α :=
    { MeasurableSet' := fun s => s ∈ M0
      measurableSet_empty := hAM0 hA.1
      measurableSet_compl := hM0_compl
      measurableSet_iUnion := hM0_iUnion }
  have hle : MeasurableSpace.generateFrom A ≤ ms :=
    MeasurableSpace.generateFrom_le (fun s hs => hAM0 hs)
  intro s hs
  exact hM0M (hle s hs)

/-! ## Section 2: Finite-Cylinder TV Reduction on `J × Y` -/

/-- Projection of `J × (Fin r → ℚ → X)` onto a finite rational time set `Q : Finset ℚ`. -/
def pathProjQ {d r : ℕ} (Q : Finset ℚ) (p : (Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ))) :
    (Fin r → ℕ) × (Fin r → ↥Q → (Fin d → ℤ)) :=
  (p.1, fun i q => p.2 i q.1)

lemma measurable_pathProjQ {d r : ℕ} (Q : Finset ℚ) :
    Measurable (pathProjQ (d := d) (r := r) Q) := by
  refine Measurable.prodMk measurable_fst ?_
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro q
  exact (measurable_pi_apply q.1).comp ((measurable_pi_apply i).comp measurable_snd)

/-- For two finite measures `μ₁, μ₂` on `J × Y`, a uniform bound `|μ₁(B) - μ₂(B)| ≤ E` over
all finite sets of cylinder atoms `pathProjQ Q ⁻¹' S_fin` extends to ALL `MeasurableSet B`. -/
theorem tv_bound_of_fin_cylinders {d r : ℕ}
    (μ₁ μ₂ : Measure ((Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ))))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {E : ℝ}
    (hfin : ∀ (Q : Finset ℚ) (S : Finset ((Fin r → ℕ) × (Fin r → ↥Q → (Fin d → ℤ)))),
      |(μ₁ (pathProjQ Q ⁻¹' (S : Set _))).toReal - (μ₂ (pathProjQ Q ⁻¹' (S : Set _))).toReal| ≤ E) :
    ∀ B : Set ((Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ))), MeasurableSet B →
      |(μ₁ B).toReal - (μ₂ B).toReal| ≤ E := by
  let Ω₀ := (Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ))
  let Alg : Set (Set Ω₀) :=
    {B | ∃ (Q : Finset ℚ) (S : Set ((Fin r → ℕ) × (Fin r → ↥Q → (Fin d → ℤ)))),
      B = pathProjQ Q ⁻¹' S}
  have hAlg : IsSetAlgebra Alg := by
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨∅, ∅, rfl⟩
    · rintro B ⟨Q, S, rfl⟩
      exact ⟨Q, Sᶜ, rfl⟩
    · rintro B₁ ⟨Q₁, S₁, rfl⟩ B₂ ⟨Q₂, S₂, rfl⟩
      let Q := Q₁ ∪ Q₂
      let r₁ : ((Fin r → ℕ) × (Fin r → ↥Q → (Fin d → ℤ))) →
          ((Fin r → ℕ) × (Fin r → ↥Q₁ → (Fin d → ℤ))) :=
        fun u => (u.1, fun i q => u.2 i ⟨q.1, Finset.mem_union_left Q₂ q.2⟩)
      let r₂ : ((Fin r → ℕ) × (Fin r → ↥Q → (Fin d → ℤ))) →
          ((Fin r → ℕ) × (Fin r → ↥Q₂ → (Fin d → ℤ))) :=
        fun u => (u.1, fun i q => u.2 i ⟨q.1, Finset.mem_union_right Q₁ q.2⟩)
      refine ⟨Q, r₁ ⁻¹' S₁ ∪ r₂ ⁻¹' S₂, ?_⟩
      ext p; simp [pathProjQ, r₁, r₂]
  have hgen : (inferInstance : MeasurableSpace Ω₀) ≤ MeasurableSpace.generateFrom Alg := by
    have hfst : @Measurable Ω₀ _ (MeasurableSpace.generateFrom Alg) _ Prod.fst := fun U _ =>
      MeasurableSpace.measurableSet_generateFrom
        ⟨∅, U ×ˢ Set.univ, by ext p; simp [pathProjQ]⟩
    have hsnd : @Measurable Ω₀ _ (MeasurableSpace.generateFrom Alg) _ Prod.snd := by
      rw [@measurable_pi_iff Ω₀ _ _ (MeasurableSpace.generateFrom Alg) _]; intro i
      rw [@measurable_pi_iff Ω₀ _ _ (MeasurableSpace.generateFrom Alg) _]; intro q
      intro U _
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{q}, {u | u.2 i ⟨q, Finset.mem_singleton_self q⟩ ∈ U}, by ext p; rfl⟩
    have hpair : @Measurable Ω₀ Ω₀ (MeasurableSpace.generateFrom Alg) inferInstance id :=
      hfst.prodMk hsnd
    simpa [MeasurableSpace.comap_id] using hpair.comap_le
  -- Step 1: Extend from `Finset` to arbitrary `Set` for fixed `Q` via countable exhaustion:
  have hAlg_bound : ∀ B ∈ Alg, MeasurableSet B ∧ |(μ₁ B).toReal - (μ₂ B).toReal| ≤ E := by
    rintro B ⟨Q, S, rfl⟩
    have hBm : MeasurableSet (pathProjQ (d := d) (r := r) Q ⁻¹' S) :=
      measurable_pathProjQ Q (MeasurableSet.of_discrete)
    refine ⟨hBm, ?_⟩
    let ZQ := (Fin r → ℕ) × (Fin r → ↥Q → (Fin d → ℤ))
    haveI : Countable ZQ := inferInstance
    obtain ⟨f, hf⟩ := exists_surjective_nat (Option ZQ)
    let Sn : ℕ → Finset ZQ := fun n =>
      ((Finset.range n).biUnion (fun k =>
        match f k with
        | none => ∅
        | some z => if z ∈ S then {z} else ∅))
    have hSn_mono : Monotone Sn := fun m n hmn z hz => by
      simp only [Sn, Finset.mem_biUnion, Finset.mem_range] at hz ⊢
      obtain ⟨k, hkm, hzk⟩ := hz
      exact ⟨k, lt_of_lt_of_le hkm hmn, hzk⟩
    have hSn_union : (⋃ n : ℕ, (Sn n : Set ZQ)) = S := by
      ext z; simp only [Set.mem_iUnion, Finset.mem_coe, Sn, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨n, k, _, hzk⟩
        cases hfk : f k with
        | none => rw [hfk] at hzk; exact absurd hzk (Finset.notMem_empty _)
        | some w =>
          rw [hfk] at hzk
          by_cases hw : w ∈ S
          · simp only [hw, ite_true, Finset.mem_singleton] at hzk; rwa [hzk]
          · simp only [hw, ite_false] at hzk; exact absurd hzk (Finset.notMem_empty _)
      · intro hz
        obtain ⟨k, hk⟩ := hf (some z)
        refine ⟨k + 1, k, Nat.lt_succ_self k, ?_⟩
        rw [hk]; simp [hz]
    let Bn : ℕ → Set Ω₀ := fun n => pathProjQ Q ⁻¹' (Sn n : Set ZQ)
    have hBn_mono : Monotone Bn := fun m n hmn => Set.preimage_mono (Finset.coe_subset.mpr (hSn_mono hmn))
    have hBn_union : (⋃ n : ℕ, Bn n) = pathProjQ Q ⁻¹' S := by
      rw [← Set.preimage_iUnion, hSn_union]
    have ht1 : Filter.Tendsto (fun n => (μ₁ (Bn n)).toReal) Filter.atTop
        (nhds (μ₁ (pathProjQ Q ⁻¹' S)).toReal) := by
      rw [← hBn_union]
      have h1 := MeasureTheory.tendsto_measure_iUnion_atTop hBn_mono (μ := μ₁)
      exact (ENNReal.continuousAt_toReal (measure_ne_top μ₁ _)).tendsto.comp h1
    have ht2 : Filter.Tendsto (fun n => (μ₂ (Bn n)).toReal) Filter.atTop
        (nhds (μ₂ (pathProjQ Q ⁻¹' S)).toReal) := by
      rw [← hBn_union]
      have h2 := MeasureTheory.tendsto_measure_iUnion_atTop hBn_mono (μ := μ₂)
      exact (ENNReal.continuousAt_toReal (measure_ne_top μ₂ _)).tendsto.comp h2
    have htab : Filter.Tendsto (fun n => |(μ₁ (Bn n)).toReal - (μ₂ (Bn n)).toReal|) Filter.atTop
        (nhds |(μ₁ (pathProjQ Q ⁻¹' S)).toReal - (μ₂ (pathProjQ Q ⁻¹' S)).toReal|) :=
      (ht1.sub ht2).abs
    exact le_of_tendsto htab (Filter.Eventually.of_forall (fun n => hfin Q (Sn n)))
  -- Step 2: Monotone class `{B | MeasurableSet B ∧ |(μ₁ B).toReal - (μ₂ B).toReal| ≤ E}`:
  let M : Set (Set Ω₀) := {B | MeasurableSet B ∧ |(μ₁ B).toReal - (μ₂ B).toReal| ≤ E}
  have hM : IsMonotoneClass M := by
    refine ⟨fun f hf hfm => ⟨MeasurableSet.iUnion (fun n => (hfm n).1), ?_⟩,
      fun f hf hfm => ⟨MeasurableSet.iInter (fun n => (hfm n).1), ?_⟩⟩
    · have ht1 := (ENNReal.continuousAt_toReal (measure_ne_top μ₁ _)).tendsto.comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hf (μ := μ₁))
      have ht2 := (ENNReal.continuousAt_toReal (measure_ne_top μ₂ _)).tendsto.comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hf (μ := μ₂))
      exact le_of_tendsto (ht1.sub ht2).abs (Filter.Eventually.of_forall (fun n => (hfm n).2))
    · have ht1 := (ENNReal.continuousAt_toReal (measure_ne_top μ₁ _)).tendsto.comp
        (MeasureTheory.tendsto_measure_iInter_atTop (fun n => (hfm n).1.nullMeasurableSet) hf
          ⟨0, measure_ne_top μ₁ _⟩ (μ := μ₁))
      have ht2 := (ENNReal.continuousAt_toReal (measure_ne_top μ₂ _)).tendsto.comp
        (MeasureTheory.tendsto_measure_iInter_atTop (fun n => (hfm n).1.nullMeasurableSet) hf
          ⟨0, measure_ne_top μ₂ _⟩ (μ := μ₂))
      exact le_of_tendsto (ht1.sub ht2).abs (Filter.Eventually.of_forall (fun n => (hfm n).2))
  intro B hBm
  exact (monotone_class_theorem hAlg hM hAlg_bound B (hgen B hBm)).2

/-! ## Section 3: Measurability & Construction of `realMeasure` and `refMeasure` -/

lemma measurable_orbit_iterate {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (πβ : Ω → Equiv.Perm (Fin d → ℤ)) (hπ : ∀ x, Measurable (fun ω => πβ ω x)) :
    ∀ k x, Measurable (fun ω => Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) k x) := by
  intro k
  induction k with
  | zero => intro x; exact measurable_const
  | succ k ih =>
    intro x
    intro S _
    have heq : (fun ω => Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) (k + 1) x) ⁻¹' S =
        ⋃ y : Fin d → ℤ,
          ((fun ω => Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) k x) ⁻¹' {y}) ∩
          ((fun ω => πβ ω y) ⁻¹' S) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        Function.iterate_succ_apply']
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨y, hy, hS⟩ => hy ▸ hS⟩
    rw [heq]
    exact MeasurableSet.iUnion (fun y =>
      (ih x (MeasurableSet.singleton y)).inter (hπ y MeasurableSet.of_discrete))

lemma measurable_comp_perm {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (p : Ω → Equiv.Perm (Fin d → ℤ)) (hp : ∀ x, Measurable (fun ω => p ω x))
    (g : Ω → (Fin d → ℤ)) (hg : Measurable g) :
    Measurable (fun ω => p ω (g ω)) := by
  intro S _
  have heq : (fun ω => p ω (g ω)) ⁻¹' S =
      ⋃ x : Fin d → ℤ, (g ⁻¹' {x}) ∩ ((fun ω => p ω x) ⁻¹' S) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g ω, rfl, h⟩, fun ⟨x, hx, hS⟩ => hx ▸ hS⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun x =>
    (hg (MeasurableSet.singleton x)).inter (hp x MeasurableSet.of_discrete))

lemma measurable_actual {d r : ℕ} {Ω : Type} [MeasurableSpace Ω] {β : ℝ}
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (a : Fin r → (Fin d → ℤ)) (j : Fin r → ℕ) :
    Measurable (fun ω =>
      (j, fun i (q : ℚ) =>
        let t := max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ))
        let k := ⌊t / β⌋₊
        π (t - (k : ℝ) * β) ω (Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k (a i)))) := by
  refine Measurable.prodMk measurable_const ?_
  rw [measurable_pi_iff]; intro i
  rw [measurable_pi_iff]; intro q
  exact measurable_comp_perm (π _) (hπm _) _ (measurable_orbit_iterate (π β) (hπm β) _ (a i))

lemma measurableSet_graph {d r : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (πβ : Ω → Equiv.Perm (Fin d → ℤ)) (hπ : ∀ x, Measurable (fun ω => πβ ω x))
    (T : Finset (Fin d → ℤ)) (a b : Fin r → (Fin d → ℤ)) (j : Fin r → ℕ) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    let hit := fun ω (S : Finset (Fin d → ℤ)) x y (n : ℕ) =>
      0 < n ∧ orbit ω n x = y ∧ ∀ k : ℕ, 0 < k → k < n → orbit ω k x ∉ S
    MeasurableSet {ω | (∀ i, hit ω T (a i) (b i) (j i + 1)) ∧
      (∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T)} := by
  intro orbit hit
  have hm_orb : ∀ k x, Measurable (fun ω => orbit ω k x) := measurable_orbit_iterate πβ hπ
  have h1 : MeasurableSet {ω | ∀ i, hit ω T (a i) (b i) (j i + 1)} := by
    have heq : {ω | ∀ i, hit ω T (a i) (b i) (j i + 1)} =
        ⋂ i : Fin r,
          ((fun ω => orbit ω (j i + 1) (a i)) ⁻¹' {b i}) ∩
          (⋂ k : ℕ, ⋂ (_ : 0 < k), ⋂ (_ : k < j i + 1),
            (fun ω => orbit ω k (a i)) ⁻¹' (T : Set (Fin d → ℤ))ᶜ) := by
      ext ω; simp [hit]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      (hm_orb _ _ (MeasurableSet.singleton _)).inter
        (MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun _ =>
          hm_orb k (a i) MeasurableSet.of_discrete)))))
  have h2 : MeasurableSet {ω | ∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T} := by
    have heq : {ω | ∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T} =
        ⋂ x : ↥T, ⋂ (_ : x.1 ∉ Set.range a), ⋂ k : ℕ, ⋂ (_ : 0 < k),
          (fun ω => orbit ω k x.1) ⁻¹' (T : Set (Fin d → ℤ))ᶜ := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter (fun x => MeasurableSet.iInter (fun _ =>
      MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
        hm_orb k x.1 MeasurableSet.of_discrete))))
  exact h1.inter h2

/-- Unique determination of lap tuple `j` by `graph ω j`. -/
lemma graph_unique_j {d r : ℕ} {Ω : Type}
    (πβ : Ω → Equiv.Perm (Fin d → ℤ)) (T : Finset (Fin d → ℤ)) (a b : Fin r → (Fin d → ℤ))
    (hbT : ∀ i, b i ∈ T) (ω : Ω) {j₁ j₂ : Fin r → ℕ}
    (h1 : ∀ i, 0 < j₁ i + 1 ∧ Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) (j₁ i + 1) (a i) = b i ∧
      ∀ k, 0 < k → k < j₁ i + 1 → Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) k (a i) ∉ T)
    (h2 : ∀ i, 0 < j₂ i + 1 ∧ Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) (j₂ i + 1) (a i) = b i ∧
      ∀ k, 0 < k → k < j₂ i + 1 → Nat.iterate (πβ ω : (Fin d → ℤ) → (Fin d → ℤ)) k (a i) ∉ T) :
    j₁ = j₂ := by
  funext i
  obtain ⟨_, heq1, hno1⟩ := h1 i
  obtain ⟨_, heq2, hno2⟩ := h2 i
  rcases lt_trichotomy (j₁ i) (j₂ i) with hlt | heq | hgt
  · exact absurd (heq1 ▸ hbT i) (hno2 (j₁ i + 1) (Nat.succ_pos _) (by omega))
  · exact heq
  · exact absurd (heq2 ▸ hbT i) (hno1 (j₂ i + 1) (Nat.succ_pos _) (by omega))

/-- Sub-probability measure on `J × Y` induced by `(j, actual ω j)` on `{ω | graph ω j}`. -/
def realMeasure {d r : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {β : ℝ} (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (T : Finset (Fin d → ℤ)) (a b : Fin r → (Fin d → ℤ)) :
    Measure ((Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ))) :=
  let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
  let hit := fun ω (S : Finset (Fin d → ℤ)) x y (n : ℕ) =>
    0 < n ∧ orbit ω n x = y ∧ ∀ k : ℕ, 0 < k → k < n → orbit ω k x ∉ S
  let graph := fun (ω : Ω) (j : Fin r → ℕ) =>
    (∀ i, hit ω T (a i) (b i) (j i + 1)) ∧
    (∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T)
  let actual := fun (ω : Ω) (j : Fin r → ℕ) i (q : ℚ) =>
    let t := max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ))
    let k := ⌊t / β⌋₊
    π (t - (k : ℝ) * β) ω (orbit ω k (a i))
  Measure.sum (fun j : Fin r → ℕ =>
    Measure.map (fun ω => (j, actual ω j)) (μ.restrict {ω | graph ω j}))

lemma realMeasure_apply {d r : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {β : ℝ} (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (T : Finset (Fin d → ℤ)) (a b : Fin r → (Fin d → ℤ)) (hbT : ∀ i, b i ∈ T)
    (B : Set ((Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ)))) (hBm : MeasurableSet B) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    let hit := fun ω (S : Finset (Fin d → ℤ)) x y (n : ℕ) =>
      0 < n ∧ orbit ω n x = y ∧ ∀ k : ℕ, 0 < k → k < n → orbit ω k x ∉ S
    let graph := fun (ω : Ω) (j : Fin r → ℕ) =>
      (∀ i, hit ω T (a i) (b i) (j i + 1)) ∧
      (∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T)
    let actual := fun (ω : Ω) (j : Fin r → ℕ) i (q : ℚ) =>
      let t := max 0 (min (((j i : ℝ) + 1) * β) (q : ℝ))
      let k := ⌊t / β⌋₊
      π (t - (k : ℝ) * β) ω (orbit ω k (a i))
    realMeasure μ (β := β) π T a b B = μ {ω | ∃ j, graph ω j ∧ (j, actual ω j) ∈ B} := by
  intro orbit hit graph actual
  unfold realMeasure
  rw [Measure.sum_apply _ hBm]
  have hterm : ∀ j : Fin r → ℕ,
      Measure.map (fun ω => (j, actual ω j)) (μ.restrict {ω | graph ω j}) B =
      μ {ω | graph ω j ∧ (j, actual ω j) ∈ B} := by
    intro j
    rw [Measure.map_apply (measurable_actual π hπm a j) hBm,
      Measure.restrict_apply ((measurable_actual π hπm a j) hBm)]
    congr 1; ext ω; exact and_comm
  rw [tsum_congr hterm]
  have hdisj : Pairwise (Function.onFun Disjoint (fun j : Fin r → ℕ =>
      {ω | graph ω j ∧ (j, actual ω j) ∈ B})) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    exact hne (graph_unique_j (π β) T a b hbT ω h1.1.1 h2.1.1)
  have hmeas : ∀ j : Fin r → ℕ, MeasurableSet {ω | graph ω j ∧ (j, actual ω j) ∈ B} := fun j =>
    (measurableSet_graph (π β) (hπm β) T a b j).inter ((measurable_actual π hπm a j) hBm)
  rw [← MeasureTheory.measure_iUnion hdisj hmeas]
  congr 1; ext ω; simp only [Set.mem_iUnion]; rfl

lemma isFiniteMeasure_realMeasure {d r : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {β : ℝ} (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (T : Finset (Fin d → ℤ)) (a b : Fin r → (Fin d → ℤ)) (hbT : ∀ i, b i ∈ T) :
    IsFiniteMeasure (realMeasure μ (β := β) π T a b) := by
  refine ⟨?_⟩
  rw [realMeasure_apply μ π hπm T a b hbT Set.univ MeasurableSet.univ]
  exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)

/-- Reference finite measure on `J × Y` weighted by `wt j` and kernel `ρ j ω`. -/
def refMeasure {d r : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (wt : (Fin r → ℕ) → ℝ)
    (ρ : (Fin r → ℕ) → Ω → Measure (Fin r → ℚ → (Fin d → ℤ)))
    (hρm : ∀ j B, MeasurableSet B → Measurable (fun ω => ρ j ω B)) :
    Measure ((Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ))) :=
  Measure.ofMeasurable
    (fun B _ => ∑' j : Fin r → ℕ, ENNReal.ofReal (wt j) * ∫⁻ ω, ρ j ω {y | (j, y) ∈ B} ∂μ)
    (by simp)
    (fun f hfm hdisj => by
      have hslice_m : ∀ j n, MeasurableSet {y | (j, y) ∈ f n} := fun j n =>
        (Measurable.prodMk measurable_const measurable_id) (hfm n)
      have hslice_disj : ∀ j, Pairwise (Function.onFun Disjoint (fun n => {y | (j, y) ∈ f n})) := by
        intro j n₁ n₂ hne
        rw [Function.onFun, Set.disjoint_left]; intro y h1 h2
        exact Set.disjoint_left.mp (hdisj hne) h1 h2
      have hrw : ∀ j : Fin r → ℕ,
          ∫⁻ ω, ρ j ω {y | (j, y) ∈ ⋃ n, f n} ∂μ =
          ∑' n : ℕ, ∫⁻ ω, ρ j ω {y | (j, y) ∈ f n} ∂μ := by
        intro j
        have hEq : (fun ω => ρ j ω {y | (j, y) ∈ ⋃ n, f n}) =
            fun ω => ∑' n : ℕ, ρ j ω {y | (j, y) ∈ f n} := by
          funext ω
          have hset : {y | (j, y) ∈ ⋃ n, f n} = ⋃ n, {y | (j, y) ∈ f n} := by
            ext y; simp only [Set.mem_iUnion]; rfl
          rw [hset, measure_iUnion (hslice_disj j) (hslice_m j)]
        rw [hEq, lintegral_tsum (fun n => (hρm j _ (hslice_m j n)).aemeasurable)]
      simp_rw [hrw, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_comm)

lemma refMeasure_toReal {d r : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (wt : (Fin r → ℕ) → ℝ) (hwt_nn : ∀ j, 0 ≤ wt j) (hwt_sum : Summable wt)
    (ρ : (Fin r → ℕ) → Ω → Measure (Fin r → ℚ → (Fin d → ℤ)))
    (hρp : ∀ j ω, IsProbabilityMeasure (ρ j ω))
    (hρm : ∀ j B, MeasurableSet B → Measurable (fun ω => ρ j ω B))
    (B : Set ((Fin r → ℕ) × (Fin r → ℚ → (Fin d → ℤ)))) (hBm : MeasurableSet B) :
    (refMeasure μ wt ρ hρm B).toReal =
      ∑' j : Fin r → ℕ, wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ := by
  unfold refMeasure
  rw [Measure.ofMeasurable_apply _ hBm]
  have hterm_eq : ∀ j : Fin r → ℕ,
      ENNReal.ofReal (wt j) * ∫⁻ ω, ρ j ω {y | (j, y) ∈ B} ∂μ =
      ENNReal.ofReal (wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ) := by
    intro j
    have hsm : MeasurableSet {y | (j, y) ∈ B} :=
      (Measurable.prodMk measurable_const measurable_id) hBm
    have hle1 : ∀ ω, ρ j ω {y | (j, y) ∈ B} ≤ 1 := fun ω => by
      have := hρp j ω
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    have hlint : ∫⁻ ω, ρ j ω {y | (j, y) ∈ B} ∂μ =
        ENNReal.ofReal (∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ) := by
      have hmeas_r : Measurable (fun ω => (ρ j ω {y | (j, y) ∈ B}).toReal) :=
        (hρm j _ hsm).ennreal_toReal
      have hint : Integrable (fun ω => (ρ j ω {y | (j, y) ∈ B}).toReal) μ := by
        refine (integrable_const (1 : ℝ)).mono' hmeas_r.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (hle1 ω)).trans_eq ENNReal.toReal_one
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      congr 1; funext ω
      exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 ω))).symm
    rw [hlint, ← ENNReal.ofReal_mul (hwt_nn j)]
  simp_rw [hterm_eq]
  have hsum_term : Summable (fun j : Fin r → ℕ =>
      wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ) := by
    refine hwt_sum.of_nonneg_of_le (fun j => mul_nonneg (hwt_nn j)
      (integral_nonneg (fun _ => ENNReal.toReal_nonneg))) (fun j => ?_)
    have hle1 : ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ ≤ 1 := by
      have hsm : MeasurableSet {y | (j, y) ∈ B} :=
        (Measurable.prodMk measurable_const measurable_id) hBm
      have hmeas_r : Measurable (fun ω => (ρ j ω {y | (j, y) ∈ B}).toReal) :=
        (hρm j _ hsm).ennreal_toReal
      have hint : Integrable (fun ω => (ρ j ω {y | (j, y) ∈ B}).toReal) μ := by
        refine (integrable_const (1 : ℝ)).mono' hmeas_r.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        have := hρp j ω
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (Set.subset_univ _)).trans (by simp))).trans_eq ENNReal.toReal_one
      calc ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ
          ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
            integral_mono hint (integrable_const 1) (fun ω => by
              have := hρp j ω
              exact (ENNReal.toReal_mono ENNReal.one_ne_top
                ((measure_mono (Set.subset_univ _)).trans (by simp))).trans_eq ENNReal.toReal_one)
        _ = 1 := by simp
    exact mul_le_of_le_one_right (hwt_nn j) hle1
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (hwt_nn j) (integral_nonneg (fun _ => ENNReal.toReal_nonneg))) hsum_term,
    ENNReal.toReal_ofReal (tsum_nonneg fun j =>
      mul_nonneg (hwt_nn j) (integral_nonneg (fun _ => ENNReal.toReal_nonneg)))]

lemma isFiniteMeasure_refMeasure {d r : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (wt : (Fin r → ℕ) → ℝ) (hwt_nn : ∀ j, 0 ≤ wt j) (hwt_sum : Summable wt)
    (ρ : (Fin r → ℕ) → Ω → Measure (Fin r → ℚ → (Fin d → ℤ)))
    (hρp : ∀ j ω, IsProbabilityMeasure (ρ j ω))
    (hρm : ∀ j B, MeasurableSet B → Measurable (fun ω => ρ j ω B)) :
    IsFiniteMeasure (refMeasure μ wt ρ hρm) := by
  refine ⟨?_⟩
  unfold refMeasure
  rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
  have h1 : ∀ j : Fin r → ℕ,
      ENNReal.ofReal (wt j) * ∫⁻ ω, ρ j ω {y | (j, y) ∈ Set.univ} ∂μ = ENNReal.ofReal (wt j) := by
    intro j
    have hset : {y : Fin r → ℚ → (Fin d → ℤ) | (j, y) ∈ Set.univ} = Set.univ := rfl
    rw [hset]
    have hprob : ∀ ω, ρ j ω Set.univ = 1 := fun ω => by have := hρp j ω; exact measure_univ
    simp_rw [hprob]; simp
  simp_rw [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg hwt_nn hwt_sum]
  exact ENNReal.ofReal_lt_top

/-! ## Section 4: `TothGreen.kernel` Positivity, Time-Lipschitz, and Multi-Time RW Product -/

lemma kernel_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (z : Fin d → ℤ) :
    0 < TothGreen.kernel t z := by
  have hrew : TothGreen.kernel t z =
      ∏ i : Fin d, ∑' n : ℕ, poissonW t (n + (z i).natAbs) * poissonW t n := by
    unfold TothGreen.kernel
    apply Finset.prod_congr rfl; intro i _
    unfold TothHeatLine.q poissonW
    rw [← tsum_mul_left]
    apply tsum_congr; intro n
    have hexp : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : t ^ (2 * n + (z i).natAbs) = t ^ (n + (z i).natAbs) * t ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [hexp, hpow]; ring
  rw [hrew]
  refine Finset.prod_pos (fun i _ => ?_)
  have hsum : Summable (fun n : ℕ => poissonW t (n + (z i).natAbs) * poissonW t n) := by
    refine (summable_poissonW t).of_nonneg_of_le
      (fun n => mul_nonneg (poissonW_nonneg ht.le _) (poissonW_nonneg ht.le _))
      (fun n => ?_)
    have hle1 : poissonW t (n + (z i).natAbs) ≤ 1 := by
      have hts := tsum_poissonW t
      rw [← hts]
      exact (summable_poissonW t).le_tsum _ (fun k _ => poissonW_nonneg ht.le k)
    exact mul_le_of_le_one_left (poissonW_nonneg ht.le n) hle1
  have h0_pos : 0 < poissonW t (0 + (z i).natAbs) * poissonW t 0 := by
    unfold poissonW; positivity
  exact lt_of_lt_of_le h0_pos (hsum.le_tsum 0 (fun n _ =>
    mul_nonneg (poissonW_nonneg ht.le _) (poissonW_nonneg ht.le _)))

lemma kernel_nonneg {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (z : Fin d → ℤ) :
    0 ≤ TothGreen.kernel t z := by
  unfold TothGreen.kernel
  exact Finset.prod_nonneg (fun i _ => TothHeatLine.q_nonneg ht _)

lemma kernel_le_one {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (z : Fin d → ℤ) :
    TothGreen.kernel t z ≤ 1 := by
  unfold TothGreen.kernel
  refine Finset.prod_le_one₀ (fun i _ => TothHeatLine.q_nonneg ht _) (fun i _ => ?_)
  rw [← tsum_q_int ht]
  exact (summable_q_int ht).le_tsum (z i) (fun m _ => TothHeatLine.q_nonneg ht _)

/-- Uniform time-Lipschitz bound for `TothGreen.kernel`:
`|kernel t₂ z - kernel t₁ z| ≤ 2 * d * |t₂ - t₁|` for all `t₁, t₂ ≥ 0` and all `z : ℤ^d`. -/
lemma abs_kernel_sub_kernel_time_le {d : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (z : Fin d → ℤ) :
    |TothGreen.kernel t₂ z - TothGreen.kernel t₁ z| ≤ 2 * (d : ℝ) * |t₂ - t₁| := by
  have h1d : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ m : ℤ,
      |TothHeatLine.q b m.natAbs - TothHeatLine.q a m.natAbs| ≤ 2 * (b - a) := by
    intro a b ha hab m
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hq_nn : ∀ {s : ℝ}, 0 ≤ s → ∀ k : ℤ, 0 ≤ TothHeatLine.q s k.natAbs := fun hs k =>
      TothHeatLine.q_nonneg hs _
    have hq_le1 : ∀ {s : ℝ}, 0 ≤ s → ∀ k : ℤ, TothHeatLine.q s k.natAbs ≤ 1 := fun hs k => by
      rw [← tsum_q_int hs]; exact (summable_q_int hs).le_tsum k (fun l _ => hq_nn hs l)
    have hconv : TothHeatLine.q b m.natAbs =
        ∑' k : ℤ, TothHeatLine.q a (m - k).natAbs * TothHeatLine.q (b - a) k.natAbs := by
      have h := q_conv ha hba m
      have hsum : a + (b - a) = b := by ring
      rw [hsum] at h
      rw [← h]
      let e : ℤ ≃ ℤ := Equiv.subLeft m
      rw [← e.tsum_eq]
      congr 1; funext k; simp [e]
    have hq0_ge : 1 - 2 * (b - a) ≤ TothHeatLine.q (b - a) (0 : ℤ).natAbs := by
      have h0 : Real.exp (-2 * (b - a)) ≤ TothHeatLine.q (b - a) (0 : ℤ).natAbs := by
        have hrew : TothHeatLine.q (b - a) (0 : ℤ).natAbs =
            ∑' n : ℕ, poissonW (b - a) n * poissonW (b - a) n := by
          unfold TothHeatLine.q poissonW; rw [← tsum_mul_left]
          apply tsum_congr; intro n
          have hexp : Real.exp (-2 * (b - a)) = Real.exp (-(b - a)) * Real.exp (-(b - a)) := by
            rw [← Real.exp_add]; congr 1; ring
          simp only [Int.natAbs_zero, add_zero, hexp]; ring
        rw [hrew]
        have hsum_n : Summable (fun n : ℕ => poissonW (b - a) n * poissonW (b - a) n) :=
          (summable_poissonW (b - a)).of_nonneg_of_le
            (fun n => mul_nonneg (poissonW_nonneg hba n) (poissonW_nonneg hba n))
            (fun n => mul_le_of_le_one_left (poissonW_nonneg hba n)
              (((summable_poissonW (b - a)).le_tsum n (fun _ _ => poissonW_nonneg hba _)).trans_eq
                (tsum_poissonW (b - a))))
        have hle := hsum_n.le_tsum 0 (fun n _ => mul_nonneg (poissonW_nonneg hba n) (poissonW_nonneg hba n))
        have h0_eq : poissonW (b - a) 0 * poissonW (b - a) 0 = Real.exp (-2 * (b - a)) := by
          unfold poissonW; simp [← Real.exp_add]; congr 1; ring
        rwa [h0_eq] at hle
      linarith [Real.add_one_le_exp (-2 * (b - a))]
    have hsumm : Summable (fun k : ℤ => TothHeatLine.q a (m - k).natAbs * TothHeatLine.q (b - a) k.natAbs) :=
      (summable_q_int hba).of_nonneg_of_le
        (fun k => mul_nonneg (hq_nn ha _) (hq_nn hba _))
        (fun k => mul_le_of_le_one_left (hq_nn hba k) (hq_le1 ha _))
    have hlo : TothHeatLine.q a m.natAbs - 2 * (b - a) ≤ TothHeatLine.q b m.natAbs := by
      have h0 : TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs ≤ TothHeatLine.q b m.natAbs := by
        rw [hconv]
        simpa using hsumm.le_tsum 0 (fun k _ => mul_nonneg (hq_nn ha _) (hq_nn hba _))
      have h1 : TothHeatLine.q a m.natAbs * (1 - 2 * (b - a)) ≤
          TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs :=
        mul_le_mul_of_nonneg_left hq0_ge (hq_nn ha m)
      have h2 : TothHeatLine.q a m.natAbs * (2 * (b - a)) ≤ 2 * (b - a) :=
        mul_le_of_le_one_left (by linarith) (hq_le1 ha m)
      linarith
    have hhi : TothHeatLine.q b m.natAbs ≤ TothHeatLine.q a m.natAbs + 2 * (b - a) := by
      have hdom : ∀ k : ℤ, TothHeatLine.q a (m - k).natAbs * TothHeatLine.q (b - a) k.natAbs ≤
          if k = 0 then TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs
          else TothHeatLine.q (b - a) k.natAbs := by
        intro k; split_ifs with hk
        · subst hk; simp
        · exact mul_le_of_le_one_left (hq_nn hba k) (hq_le1 ha _)
      have hsum_rhs : Summable (fun k : ℤ =>
          if k = 0 then TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs
          else TothHeatLine.q (b - a) k.natAbs) := by
        refine (summable_q_int hba).of_nonneg_of_le
          (fun k => by split_ifs; exact mul_nonneg (hq_nn ha _) (hq_nn hba _); exact hq_nn hba _)
          (fun k => by
            split_ifs with hk
            · subst hk; exact mul_le_of_le_one_left (hq_nn hba 0) (hq_le1 ha m)
            · exact le_rfl)
      have hsplit : (∑' k : ℤ, if k = 0 then TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs
            else TothHeatLine.q (b - a) k.natAbs) =
          TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs +
            (1 - TothHeatLine.q (b - a) (0 : ℤ).natAbs) := by
        have hdiff : (fun k : ℤ => (if k = 0 then TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs
              else TothHeatLine.q (b - a) k.natAbs) - TothHeatLine.q (b - a) k.natAbs) =
            (fun k : ℤ => if k = 0 then (TothHeatLine.q a m.natAbs - 1) * TothHeatLine.q (b - a) (0 : ℤ).natAbs else 0) := by
          funext k; split_ifs with hk
          · subst hk; ring
          · ring
        have hsub := hsum_rhs.tsum_sub (summable_q_int hba)
        rw [hdiff, tsum_ite_eq, tsum_q_int hba] at hsub
        linarith
      have hle_tsum := hsumm.tsum_le_tsum hdom hsum_rhs
      rw [← hconv, hsplit] at hle_tsum
      have hqa0 : TothHeatLine.q a m.natAbs * TothHeatLine.q (b - a) (0 : ℤ).natAbs ≤ TothHeatLine.q a m.natAbs :=
        mul_le_of_le_one_right (hq_nn ha m) (hq_le1 hba 0)
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htele : ∀ (s : Finset (Fin d)) (f g : Fin d → ℝ),
      (∀ i ∈ s, |f i| ≤ 1) → (∀ i ∈ s, |g i| ≤ 1) →
      |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
    intro s f g hf hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
          (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
      rw [hsplit]
      have hprod_le : ∀ (t : Finset (Fin d)), (∀ i ∈ t, |f i| ≤ 1) → ∏ i ∈ t, |f i| ≤ 1 := by
        intro t hft
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) hft
      have h1 : |(f a - g a) * ∏ i ∈ s, f i| ≤ |f a - g a| := by
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (hprod_le s (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      have h2 : |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg a (Finset.mem_insert_self a s))).trans
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
              (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hq_abs : ∀ {s : ℝ}, 0 ≤ s → ∀ k : ℤ, |TothHeatLine.q s k.natAbs| ≤ 1 := fun hs k => by
    rw [abs_of_nonneg (TothHeatLine.q_nonneg hs _), ← tsum_q_int hs]
    exact (summable_q_int hs).le_tsum k (fun l _ => TothHeatLine.q_nonneg hs _)
  unfold TothGreen.kernel
  refine (htele Finset.univ _ _ (fun i _ => hq_abs ht₂ _) (fun i _ => hq_abs ht₁ _)).trans ?_
  have hbound : ∀ i : Fin d, |TothHeatLine.q t₂ (z i).natAbs - TothHeatLine.q t₁ (z i).natAbs| ≤ 2 * |t₂ - t₁| := by
    intro i
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact h1d ht₁ hle (z i)
    · rw [abs_sub_comm, abs_sub_comm t₂ t₁, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1d ht₂ hle (z i)
  calc ∑ i : Fin d, |TothHeatLine.q t₂ (z i).natAbs - TothHeatLine.q t₁ (z i).natAbs|
      ≤ ∑ _ : Fin d, 2 * |t₂ - t₁| := Finset.sum_le_sum (fun i _ => hbound i)
    _ = 2 * (d : ℝ) * |t₂ - t₁| := by simp; ring

lemma summable_pi_prod_fin : ∀ {m : ℕ} (g : Fin m → ℕ → ℝ),
    (∀ i n, 0 ≤ g i n) → (∀ i, Summable (g i)) →
    Summable (fun k : Fin m → ℕ => ∏ i : Fin m, g i (k i))
  | 0, _, _, _ =>
    summable_of_ne_finset_zero (s := {Fin.elim0})
      (fun k hk => (hk (Finset.mem_singleton.mpr (Subsingleton.elim k Fin.elim0))).elim)
  | m + 1, g, hgnn, hgsum => by
    let ep : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun k => (k 0, fun j => k j.succ)
        invFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
        left_inv := fun k => by funext j; cases j using Fin.cases <;> simp
        right_inv := fun p => by ext <;> simp }
    have htail := summable_pi_prod_fin (fun j => g j.succ) (fun j n => hgnn j.succ n) (fun j => hgsum j.succ)
    have hprod := Summable.mul_of_nonneg (hgsum 0) htail (hgnn 0)
      (fun k' => Finset.prod_nonneg (fun j _ => hgnn j.succ _))
    rw [← Equiv.summable_iff ep.symm]
    convert hprod using 1
    funext p
    change (∏ j : Fin (m + 1), g j (Fin.cons (α := fun _ => ℕ) p.1 p.2 j)) = _
    rw [Fin.prod_univ_succ]; simp

lemma tsum_pi_prod_fin : ∀ {m : ℕ} (g : Fin m → ℕ → ℝ),
    (∀ i n, 0 ≤ g i n) → (∀ i, Summable (g i)) →
    (∑' k : Fin m → ℕ, ∏ i : Fin m, g i (k i)) = ∏ i : Fin m, ∑' n : ℕ, g i n
  | 0, _, _, _ => by simp
  | m + 1, g, hgnn, hgsum => by
    let ep : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun k => (k 0, fun j => k j.succ)
        invFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
        left_inv := fun k => by funext j; cases j using Fin.cases <;> simp
        right_inv := fun p => by ext <;> simp }
    have htail := summable_pi_prod_fin (fun j => g j.succ) (fun j n => hgnn j.succ n) (fun j => hgsum j.succ)
    have hprod := Summable.mul_of_nonneg (hgsum 0) htail (hgnn 0)
      (fun k' => Finset.prod_nonneg (fun j _ => hgnn j.succ _))
    rw [← ep.symm.tsum_eq]
    have hstep : (fun p : ℕ × (Fin m → ℕ) => ∏ j : Fin (m + 1), g j (ep.symm p j)) =
        (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j)) := by
      funext p
      change (∏ j : Fin (m + 1), g j (Fin.cons (α := fun _ => ℕ) p.1 p.2 j)) = _
      rw [Fin.prod_univ_succ]; simp
    rw [hstep, ← (hgsum 0).tsum_mul_tsum htail hprod,
      tsum_pi_prod_fin (fun j => g j.succ) (fun j n => hgnn j.succ n) (fun j => hgsum j.succ),
      Fin.prod_univ_succ]

private lemma tsum_pi_prod_fintype {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    (∑' k : ι → ℕ, ∏ i : ι, f i (k i)) = ∏ i : ι, ∑' n : ℕ, f i n := by
  let e := Fintype.equivFin ι
  let efun : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  rw [← efun.symm.tsum_eq]
  have hrew : (fun k : Fin (Fintype.card ι) → ℕ => ∏ i : ι, f i (efun.symm k i)) =
      fun k : Fin (Fintype.card ι) → ℕ => ∏ j : Fin (Fintype.card ι), f (e.symm j) (k j) := by
    funext k; rw [← e.symm.prod_comp]
    apply Finset.prod_congr rfl; intro j _; simp [efun]
  rw [hrew, ← e.symm.prod_comp (fun i => ∑' n, f i n)]
  exact tsum_pi_prod_fin (fun j => f (e.symm j)) (fun j n => hnn _ n) (fun j => hsum _)

private def rwCellT {d K : ℕ} (w : Fin (K + 1) → (Fin d → ℤ))
    (m : Fin K × Fin d → ℕ) (k : Fin K) (i : Fin d) : ℕ :=
  if 0 ≤ w k.succ i - w k.castSucc i then m (k, i) + (w k.succ i - w k.castSucc i).natAbs
  else m (k, i)

private def rwCellF {d K : ℕ} (w : Fin (K + 1) → (Fin d → ℤ))
    (m : Fin K × Fin d → ℕ) (k : Fin K) (i : Fin d) : ℕ :=
  if 0 ≤ w k.succ i - w k.castSucc i then m (k, i)
  else m (k, i) + (w k.succ i - w k.castSucc i).natAbs

private def rwCell {d K : ℕ} {Ξ : Type}
    (N : (Fin d × Bool) → ℝ → Ξ → ℕ) (s : Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → (Fin d → ℤ)) (m : Fin K × Fin d → ℕ) : Set Ξ :=
  {ξ | ∀ k : Fin K, ∀ i : Fin d,
    N (i, true) (s k.succ) ξ - N (i, true) (s k.castSucc) ξ = rwCellT w m k i ∧
    N (i, false) (s k.succ) ξ - N (i, false) (s k.castSucc) ξ = rwCellF w m k i}

private lemma rwCell_measurable {d K : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (N : (Fin d × Bool) → ℝ → Ξ → ℕ) (hNm : ∀ i t, Measurable (N i t))
    (s : Fin (K + 1) → ℝ) (w : Fin (K + 1) → (Fin d → ℤ)) (m : Fin K × Fin d → ℕ) :
    MeasurableSet (rwCell N s w m) := by
  have heq : rwCell N s w m = ⋂ k : Fin K, ⋂ i : Fin d,
      ((fun ξ => N (i, true) (s k.succ) ξ - N (i, true) (s k.castSucc) ξ) ⁻¹' {rwCellT w m k i}) ∩
      ((fun ξ => N (i, false) (s k.succ) ξ - N (i, false) (s k.castSucc) ξ) ⁻¹' {rwCellF w m k i}) := by
    ext ξ; simp [rwCell]
  rw [heq]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun i =>
    (((hNm _ _).sub (hNm _ _)) (MeasurableSet.singleton _)).inter
    (((hNm _ _).sub (hNm _ _)) (MeasurableSet.singleton _))))

private lemma rwCell_pairwise_disjoint {d K : ℕ} {Ξ : Type}
    (N : (Fin d × Bool) → ℝ → Ξ → ℕ) (s : Fin (K + 1) → ℝ)
    (w : Fin (K + 1) → (Fin d → ℤ)) :
    Pairwise (Function.onFun Disjoint (rwCell N s w)) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
  apply hne; funext ⟨k, i⟩
  have ha := h1 k i; have hb := h2 k i
  unfold rwCellT rwCellF at ha hb
  split_ifs at ha hb <;> omega

private lemma rw_multitime_eq_iUnion_rwCell {d K : ℕ} {Ξ : Type}
    (N : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hN0 : ∀ i ξ, N i 0 ξ = 0)
    (hNmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    (s : Fin (K + 1) → ℝ) (hs0 : s 0 = 0) (hs_strict : StrictMono s)
    (w : Fin (K + 1) → (Fin d → ℤ)) :
    {ξ | ∀ k : Fin K,
        (fun i => w 0 i + (N (i, true) (s k.succ) ξ : ℤ) - (N (i, false) (s k.succ) ξ : ℤ)) =
          w k.succ} =
      ⋃ m, rwCell N s w m := by
  ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, rwCell]
  let pos : Fin (K + 1) → Fin d → ℤ := fun t i =>
    w 0 i + (N (i, true) (s t) ξ : ℤ) - (N (i, false) (s t) ξ : ℤ)
  have hincr : ∀ k : Fin K, ∀ i : Fin d,
      pos k.succ i - pos k.castSucc i =
      ((N (i, true) (s k.succ) ξ - N (i, true) (s k.castSucc) ξ : ℕ) : ℤ) -
      ((N (i, false) (s k.succ) ξ - N (i, false) (s k.castSucc) ξ : ℕ) : ℤ) := by
    intro k i
    have hmt : N (i, true) (s k.castSucc) ξ ≤ N (i, true) (s k.succ) ξ :=
      hNmono (i, true) ξ (le_of_lt (hs_strict (Fin.castSucc_lt_succ (i := k))))
    have hmf : N (i, false) (s k.castSucc) ξ ≤ N (i, false) (s k.succ) ξ :=
      hNmono (i, false) ξ (le_of_lt (hs_strict (Fin.castSucc_lt_succ (i := k))))
    dsimp only [pos]
    rw [Nat.cast_sub hmt, Nat.cast_sub hmf]
    ring
  have hpos0 : pos 0 = w 0 := by
    funext i; dsimp only [pos]; rw [hs0, hN0, hN0]; simp
  constructor
  · intro h
    have hstep : ∀ k : Fin K, ∀ i : Fin d,
        ((N (i, true) (s k.succ) ξ - N (i, true) (s k.castSucc) ξ : ℕ) : ℤ) -
        ((N (i, false) (s k.succ) ξ - N (i, false) (s k.castSucc) ξ : ℕ) : ℤ) =
        w k.succ i - w k.castSucc i := by
      intro k i
      rw [← hincr k i]
      have hcur : pos k.succ = w k.succ := h k
      have hprev : pos k.castSucc = w k.castSucc := by
        by_cases hk0 : k.val = 0
        · rw [show k.castSucc = 0 from Fin.ext hk0]; exact hpos0
        · let k' : Fin K := ⟨k.val - 1, by omega⟩
          rw [show k.castSucc = k'.succ from Fin.ext (by simp [k']; omega)]; exact h k'
      rw [hcur, hprev]
    refine ⟨fun p => if 0 ≤ w p.1.succ p.2 - w p.1.castSucc p.2 then
        N (p.2, false) (s p.1.succ) ξ - N (p.2, false) (s p.1.castSucc) ξ
      else
        N (p.2, true) (s p.1.succ) ξ - N (p.2, true) (s p.1.castSucc) ξ, fun k i => ?_⟩
    have hi := hstep k i
    unfold rwCellT rwCellF
    dsimp only
    split_ifs <;> omega
  · rintro ⟨m, hm⟩
    have hstep : ∀ k : Fin K, pos k.succ =
        fun i => pos k.castSucc i + (w k.succ i - w k.castSucc i) := by
      intro k; funext i
      have hi := hm k i; have hinc := hincr k i
      unfold rwCellT rwCellF at hi
      split_ifs at hi <;> omega
    have hall : ∀ n : ℕ, ∀ hn : n < K + 1, pos ⟨n, hn⟩ = w ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro _; exact hpos0
      | succ n ih =>
        intro hn
        let k : Fin K := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
        have hk_s : k.succ = ⟨n + 1, hn⟩ := rfl
        have hk_c : k.castSucc = ⟨n, Nat.lt_of_succ_lt hn⟩ := rfl
        rw [← hk_s, hstep k, hk_c, ih (Nat.lt_of_succ_lt hn)]
        funext i; ring
    intro k
    exact hall (k.val + 1) k.succ.isLt

private lemma rwCell_prob {d K : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ)
    (N : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNlaw : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (s : Fin (K + 1) → ℝ) (hs0 : s 0 = 0) (hs_strict : StrictMono s)
    (w : Fin (K + 1) → (Fin d → ℤ)) (m : Fin K × Fin d → ℕ) :
    (ν (rwCell N s w m)).toReal =
      ∏ p : Fin K × Fin d,
        poissonW (s p.1.succ - s p.1.castSucc) (m p + (w p.1.succ p.2 - w p.1.castSucc p.2).natAbs) *
        poissonW (s p.1.succ - s p.1.castSucc) (m p) := by
  have hs_nn : ∀ k : Fin (K + 1), 0 ≤ s k := fun k => by
    rcases eq_or_ne k 0 with rfl | hne
    · exact hs0.ge
    · rw [← hs0]; exact (hs_strict (Fin.pos_iff_ne_zero.mpr hne)).le
  let eI : (Fin K × Fin d × Bool) ≃ Fin (Fintype.card (Fin K × Fin d × Bool)) :=
    Fintype.equivFin _
  let dirF : Fin (Fintype.card (Fin K × Fin d × Bool)) → Fin d × Bool := fun j => (eI.symm j).2
  let aF : Fin (Fintype.card (Fin K × Fin d × Bool)) → ℝ := fun j => s (eI.symm j).1.castSucc
  let bF : Fin (Fintype.card (Fin K × Fin d × Bool)) → ℝ := fun j => s (eI.symm j).1.succ
  let kF : Fin (Fintype.card (Fin K × Fin d × Bool)) → ℕ := fun j =>
    if (eI.symm j).2.2 then rwCellT w m (eI.symm j).1 (eI.symm j).2.1
    else rwCellF w m (eI.symm j).1 (eI.symm j).2.1
  have hset : rwCell N s w m = {ξ | ∀ j : Fin (Fintype.card (Fin K × Fin d × Bool)),
      N (dirF j) (bF j) ξ - N (dirF j) (aF j) ξ = kF j} := by
    ext ξ; simp only [rwCell, Set.mem_ofPred_eq]
    constructor
    · intro h j
      dsimp only [dirF, aF, bF, kF]
      rcases eI.symm j with ⟨k, i, b⟩
      cases b
      · exact (h k i).2
      · exact (h k i).1
    · intro h k i
      constructor
      · have h1 := h (eI (k, i, true))
        dsimp only [dirF, aF, bF, kF] at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      · have h2 := h (eI (k, i, false))
        dsimp only [dirF, aF, bF, kF] at h2
        rw [Equiv.symm_apply_apply] at h2
        exact h2
  rw [hset, hNlaw (Fintype.card (Fin K × Fin d × Bool)) dirF aF bF kF]
  · rw [← eI.prod_comp]
    have hrew : (∏ x : Fin K × Fin d × Bool,
          Real.exp (-(bF (eI x) - aF (eI x))) *
            (bF (eI x) - aF (eI x)) ^ kF (eI x) / (Nat.factorial (kF (eI x)) : ℝ)) =
        ∏ x : Fin K × Fin d × Bool,
          poissonW (s x.1.succ - s x.1.castSucc)
            (if x.2.2 then rwCellT w m x.1 x.2.1 else rwCellF w m x.1 x.2.1) := by
      apply Finset.prod_congr rfl; intro x _
      dsimp only [aF, bF, kF, poissonW]
      rw [Equiv.symm_apply_apply]
    rw [hrew]
    let eP : (Fin K × Fin d × Bool) ≃ (Fin K × Fin d) × Bool :=
      (Equiv.prodAssoc (Fin K) (Fin d) Bool).symm
    rw [← eP.symm.prod_comp, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro p _
    rw [Fintype.prod_bool]
    change poissonW (s p.1.succ - s p.1.castSucc) (rwCellT w m p.1 p.2) *
        poissonW (s p.1.succ - s p.1.castSucc) (rwCellF w m p.1 p.2) = _
    unfold rwCellT rwCellF
    split_ifs <;> ring
  · intro j
    exact ⟨hs_nn _, hs_strict (Fin.castSucc_lt_succ (i := (eI.symm j).1))⟩
  · intro j₁ j₂ hne hdir
    have hk_ne : (eI.symm j₁).1 ≠ (eI.symm j₂).1 := fun hk =>
      hne (eI.symm.injective (Prod.ext hk hdir))
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · left
      exact hs_strict.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt))
    · right
      exact hs_strict.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt))

private lemma summable_poissonW_mul {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Summable (fun n : ℕ => poissonW t (n + m) * poissonW t n) := by
  have hle1 : ∀ k : ℕ, poissonW t k ≤ 1 := fun k =>
    ((summable_poissonW t).le_tsum k (fun _ _ => poissonW_nonneg ht _)).trans_eq (tsum_poissonW t)
  exact (summable_poissonW t).of_nonneg_of_le
    (fun n => mul_nonneg (poissonW_nonneg ht (n + m)) (poissonW_nonneg ht n))
    (fun n => mul_le_of_le_one_left (poissonW_nonneg ht n) (hle1 (n + m)))

private lemma tsum_poissonW_mul_eq_q (t : ℝ) (m : ℕ) :
    (∑' n : ℕ, poissonW t (n + m) * poissonW t n) = TothHeatLine.q t m := by
  unfold TothHeatLine.q poissonW
  rw [← tsum_mul_left]
  apply tsum_congr; intro n
  have hexp : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : t ^ (2 * n + m) = t ^ (n + m) * t ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [hexp, hpow]; ring

/-- Multi-time exact transition product formula for the continuous-time Poisson RW `rw`:
for `0 = s 0 < s 1 < ... < s K`, the joint probability of hitting `w 1, ..., w K` at times
`s 1, ..., s K` starting from `w 0` is `∏ k, TothGreen.kernel (s (k+1) - s k) (w (k+1) - w k)`. -/
theorem rw_multitime_prob_eq_prod_kernel {d K : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (N : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i t, Measurable (N i t))
    (hN0 : ∀ i ξ, N i 0 ξ = 0)
    (hNmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (s : Fin (K + 1) → ℝ) (hs0 : s 0 = 0) (hs_strict : StrictMono s)
    (w : Fin (K + 1) → (Fin d → ℤ)) :
    let rw := fun (x : Fin d → ℤ) ξ t i => x i + (N (i, true) t ξ : ℤ) - (N (i, false) t ξ : ℤ)
    (ν {ξ | ∀ k : Fin K, rw (w 0) ξ (s k.succ) = w k.succ}).toReal =
      ∏ k : Fin K, TothGreen.kernel (s k.succ - s k.castSucc)
        (fun i => w k.succ i - w k.castSucc i) := by
  intro rw
  have hdt_nn : ∀ k : Fin K, 0 ≤ s k.succ - s k.castSucc := fun k =>
    (sub_pos.mpr (hs_strict (Fin.castSucc_lt_succ (i := k)))).le
  have hmeas_union : (ν {ξ | ∀ k : Fin K, rw (w 0) ξ (s k.succ) = w k.succ}).toReal =
      ∑' m : Fin K × Fin d → ℕ, (ν (rwCell N s w m)).toReal := by
    have heq := rw_multitime_eq_iUnion_rwCell N hN0 hNmono s hs0 hs_strict w
    change (ν {ξ | ∀ k : Fin K,
        (fun i => w 0 i + (N (i, true) (s k.succ) ξ : ℤ) - (N (i, false) (s k.succ) ξ : ℤ)) =
          w k.succ}).toReal = _
    rw [heq, measure_iUnion (rwCell_pairwise_disjoint N s w) (rwCell_measurable N hNm s w),
      ENNReal.tsum_toReal_eq (fun m => measure_ne_top ν (rwCell N s w m))]
  have hprob : (∑' m : Fin K × Fin d → ℕ, (ν (rwCell N s w m)).toReal) =
      ∑' m : Fin K × Fin d → ℕ,
        ∏ p : Fin K × Fin d,
          poissonW (s p.1.succ - s p.1.castSucc) (m p + (w p.1.succ p.2 - w p.1.castSucc p.2).natAbs) *
          poissonW (s p.1.succ - s p.1.castSucc) (m p) :=
    tsum_congr (rwCell_prob ν N hNlaw s hs0 hs_strict w)
  have hfact := tsum_pi_prod_fintype
    (fun (p : Fin K × Fin d) (n : ℕ) =>
      poissonW (s p.1.succ - s p.1.castSucc) (n + (w p.1.succ p.2 - w p.1.castSucc p.2).natAbs) *
      poissonW (s p.1.succ - s p.1.castSucc) n)
    (fun p n => mul_nonneg (poissonW_nonneg (hdt_nn p.1) _) (poissonW_nonneg (hdt_nn p.1) _))
    (fun p => summable_poissonW_mul (hdt_nn p.1) _)
  calc (ν {ξ | ∀ k : Fin K, rw (w 0) ξ (s k.succ) = w k.succ}).toReal
      = ∑' m : Fin K × Fin d → ℕ, (ν (rwCell N s w m)).toReal := hmeas_union
    _ = ∑' m : Fin K × Fin d → ℕ,
          ∏ p : Fin K × Fin d,
            poissonW (s p.1.succ - s p.1.castSucc) (m p + (w p.1.succ p.2 - w p.1.castSucc p.2).natAbs) *
            poissonW (s p.1.succ - s p.1.castSucc) (m p) := hprob
    _ = ∏ p : Fin K × Fin d, ∑' n : ℕ,
          poissonW (s p.1.succ - s p.1.castSucc) (n + (w p.1.succ p.2 - w p.1.castSucc p.2).natAbs) *
          poissonW (s p.1.succ - s p.1.castSucc) n := hfact
    _ = ∏ k : Fin K, ∏ i : Fin d, ∑' n : ℕ,
          poissonW (s k.succ - s k.castSucc) (n + (w k.succ i - w k.castSucc i).natAbs) *
          poissonW (s k.succ - s k.castSucc) n := Fintype.prod_prod_type _
    _ = ∏ k : Fin K, TothGreen.kernel (s k.succ - s k.castSucc)
          (fun i => w k.succ i - w k.castSucc i) := by
        apply Finset.prod_congr rfl; intro k _
        unfold TothGreen.kernel
        apply Finset.prod_congr rfl; intro i _
        exact tsum_poissonW_mul_eq_q _ _

end
end TothJBE
