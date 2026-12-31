import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.ThreeBlockMeasure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Three-block constant terms in stages

First integrate along the center, where changing lifts translates the variable
by a constant. Then group the two coordinates of the (2,1) radical together.
Compactness and continuity give integrability on every fiber, even when the
chosen measurable section is discontinuous.
-/

noncomputable section

namespace LFInfra.RepAuto.ThreeBlock.Chart

open MeasureTheory Function Matrix

variable {R A : Type*} [CommRing R] [AddCommGroup A] (C : Chart R A)
  {f : Triple R → ℂ} [MeasurableSpace A] (μ : Measure A)

/-- Integration along the 13 root. -/
def center (f : Triple R → ℂ) (x y : R) : ℂ := ∫ z, f ((x, y), C.s z) ∂μ

/-- The two-dimensional radical of P(2,1) acts to the left of the 12 root. -/
def radical (f : Triple R → ℂ) (x : R) : ℂ :=
  ∫ yz : A × A, f (mul ((0, C.s yz.1), C.s yz.2) ((x, 0), 0)) ∂μ.prod μ

theorem center_lifts [MeasurableAdd A] [μ.IsAddRightInvariant]
    (hf : C.LeftInvariant f) (x y : R) {w : A → R} (hw : ∀ a, C.p (w a) = a) :
    (∫ z, f ((x, y), w z) ∂μ) = C.center μ f (C.s (C.p x)) (C.s (C.p y)) := by
  let d := -C.p ((x - C.s (C.p x)) * y)
  let g (a : A) := f ((C.s (C.p x), C.s (C.p y)), C.s a)
  have h (z : A) : f ((x, y), w z) = g (z + d) := by
    have hq := congrArg (C.descend hf) (C.frame_coord ((x, y), w z)).symm
    change f ((x, y), w z) = f (C.rep (C.coord ((x, y), w z))) at hq
    simp only [coord, rep, map_sub, hw] at hq
    simpa only [sub_eq_add_neg, g, d] using hq
  simp_rw [h]
  exact integral_add_right_eq_self g d

theorem center_independent [MeasurableAdd A] [μ.IsAddRightInvariant]
    (hf : C.LeftInvariant f) {x y x' y' : R} (hx : C.p x = C.p x') (hy : C.p y = C.p y') :
    C.center μ f x y = C.center μ f x' y' := by
  calc
    _ = C.center μ f (C.s (C.p x)) (C.s (C.p y)) := C.center_lifts μ hf x y C.ps
    _ = _ := by rw [hx, hy]; exact (C.center_lifts μ hf x' y' C.ps).symm

variable [MeasurableSpace R]

/-- Full unnormalized constant term with the quotient probability. -/
def borel (hf : C.LeftInvariant f) : ℂ := ∫ q, C.descend hf q ∂C.probability μ

omit [MeasurableSpace A] in
theorem measurable_descend (hf : C.LeftInvariant f) (hm : Measurable f) :
    Measurable (C.descend hf) := measurable_from_quotient.mpr hm

variable [IsProbabilityMeasure μ] [TopologicalSpace R] [OpensMeasurableSpace (Triple R)]
  [CompactSpace C.Space]

omit [MeasurableSpace A] in
theorem integrable_family (hf : C.LeftInvariant f) (hc : Continuous f)
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {u : X → Triple R} (hu : Measurable u) : Integrable (fun a => f (u a)) ν := by
  have hd : Continuous (C.descend hf) := hc.quotient_lift _
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  exact ⟨(hc.measurable.comp hu).aestronglyMeasurable, HasFiniteIntegral.of_bounded
    (C := b) (Filter.Eventually.of_forall fun a => hb (C.project (u a)) (Set.mem_univ _))⟩

theorem integrable_descend (hf : C.LeftInvariant f) (hc : Continuous f)
    (hs : Measurable C.s) : Integrable (C.descend hf) (C.probability μ) :=
  (integrable_map_measure (C.measurable_descend hf hc.measurable).aestronglyMeasurable
    (C.measurable_frame hs).aemeasurable).mpr (C.integrable_family hf hc (C.measurable_rep hs))

/-- Central disintegration of the actual left quotient integral. -/
theorem integral_center (hf : C.LeftInvariant f) (hc : Continuous f) (hs : Measurable C.s) :
    C.borel μ hf = ∫ xy : A × A, C.center μ f (C.s xy.1) (C.s xy.2) ∂μ.prod μ := by
  unfold borel probability
  rw [integral_map (C.measurable_frame hs).aemeasurable
    (C.measurable_descend hf hc.measurable).aestronglyMeasurable]
  exact integral_prod (fun a => f (C.rep a)) (C.integrable_family hf hc (C.measurable_rep hs))

/-- All three sections can be changed. The resulting inner integral coincides
pointwise with the integrable function in the canonical disintegration. -/
theorem integral_lifts [MeasurableAdd A] [μ.IsAddRightInvariant]
    (hf : C.LeftInvariant f) (hc : Continuous f) (hs : Measurable C.s)
    {u v w : A → R} (hu : ∀ a, C.p (u a) = a) (hv : ∀ a, C.p (v a) = a)
    (hw : ∀ a, C.p (w a) = a) :
    C.borel μ hf = ∫ xy : A × A, ∫ z, f ((u xy.1, v xy.2), w z) ∂μ ∂μ.prod μ := by
  rw [C.integral_center μ hf hc hs]
  simp_rw [C.center_lifts μ hf _ _ hw, hu, hv]

theorem radical_center (hf : C.LeftInvariant f) (hc : Continuous f) (hs : Measurable C.s)
    (x : R) : C.radical μ f x = ∫ y, C.center μ f x (C.s y) ∂μ := by
  simp only [radical, mul, zero_add, add_zero, zero_mul]
  exact integral_prod (fun yz : A × A => f ((x, C.s yz.1), C.s yz.2))
    (C.integrable_family hf hc (ν := μ.prod μ) (u := fun yz : A × A => ((x, C.s yz.1), C.s yz.2))
      (by fun_prop))

theorem radical_independent [MeasurableAdd A] [μ.IsAddRightInvariant]
    (hf : C.LeftInvariant f) (hc : Continuous f) (hs : Measurable C.s)
    {x x' : R} (hx : C.p x = C.p x') : C.radical μ f x = C.radical μ f x' := by
  rw [C.radical_center μ hf hc hs, C.radical_center μ hf hc hs]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => C.center_independent μ hf hx rfl)

/-- B ⊂ P(2,1) ⊂ GL₃. There are no modular twists in either stage. -/
theorem transitivity (hf : C.LeftInvariant f) (hc : Continuous f) (hs : Measurable C.s) :
    C.borel μ hf = ∫ x, C.radical μ f (C.s x) ∂μ := by
  rw [C.integral_center μ hf hc hs]
  simp_rw [C.radical_center μ hf hc hs]
  have hi : Integrable (fun a => f (C.rep a)) ((μ.prod μ).prod μ) :=
    C.integrable_family hf hc (C.measurable_rep hs)
  exact integral_prod _ hi.integral_prod_left

theorem transitivity_fixed [IsTopologicalRing R] (hf : C.LeftInvariant f)
    {K : Set (Triple R)} (ho : IsOpen K) (he : 0 ∈ K)
    (hK : ∀ n, ∀ k ∈ K, f (mul n k) = f n) (hs : Measurable C.s) :
    C.borel μ hf = ∫ x, C.radical μ f (C.s x) ∂μ :=
  C.transitivity μ hf (locallyConstant_of_right_fixed ho he hK).continuous hs

end LFInfra.RepAuto.ThreeBlock.Chart

namespace LFInfra.RepAuto.ThreeBlock

open Matrix MeasureTheory

variable {R A : Type*} [CommRing R] [AddCommGroup A]

theorem continuous_unipotent [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (unipotent (R := R)) := by
  have hv : Continuous (fun n : Triple R => (unipotent n).val) := by
    change Continuous (fun n : Triple R =>
      (!![1, n.1.1, n.2; 0, 1, n.1.2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) R))
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  apply Units.continuous_iff.mpr
  refine ⟨hv, ?_⟩
  simp_rw [unipotent_inv]
  exact hv.comp (show Continuous (inverse (R := R)) by unfold inverse; fun_prop)

namespace Chart

variable (C : Chart R A) {φ : GL (Fin 3) R → ℂ}

theorem left_at (hl : ∀ l, C.lattice l → ∀ g, φ (unipotent l * g) = φ g)
    (g : GL (Fin 3) R) : C.LeftInvariant (fun n => φ (unipotent n * g)) := by
  intro l h n
  dsimp only
  rw [unipotent_mul, Semigroup.mul_assoc, hl l h]

variable [MeasurableSpace A] (μ : Measure A)

/-- Unnormalized P(2,1) constant term at a general matrix argument. -/
def parabolic (φ : GL (Fin 3) R → ℂ) (g : GL (Fin 3) R) : ℂ :=
  ∫ yz : A × A, φ (unipotent ((0, C.s yz.1), C.s yz.2) * g) ∂μ.prod μ

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem locallyConstant_at {K : Subgroup (GL (Fin 3) R)} (ho : IsOpen (K : Set (GL (Fin 3) R)))
    (hk : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (g : GL (Fin 3) R) :
    IsLocallyConstant (fun n => φ (unipotent n * g)) := by
  let d (k : Triple R) := g⁻¹ * unipotent k * g
  have hd : Continuous d := (continuous_const.mul continuous_unipotent).mul continuous_const
  apply locallyConstant_of_right_fixed (ho.preimage hd)
  · change d 0 ∈ K
    simp [d, unipotent_zero]
  · intro n k h
    have h₀ := hk (unipotent n * g) (d k) h
    rw [unipotent_mul]
    simpa only [d, Semigroup.mul_assoc, mul_inv_cancel_left] using h₀

/-- On GL₃, for any right-invariant quotient probability and any open level,
the Borel constant term equals the 12 constant term of the P(2,1) constant term. -/
theorem gl3_transitivity [MeasurableSpace R] [OpensMeasurableSpace (Triple R)]
    [MeasurableAdd₂ R] [MeasurableSub₂ R] [MeasurableMul₂ R]
    [MeasurableAdd₂ A] [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [CompactSpace C.Space]
    (hp : Measurable C.p) (hs : Measurable C.s)
    (ν : Measure C.Space) [IsProbabilityMeasure ν]
    (hinv : ∀ n, MeasurePreserving (C.translate n) ν ν)
    (hl : ∀ l, C.lattice l → ∀ g, φ (unipotent l * g) = φ g)
    {K : Subgroup (GL (Fin 3) R)} (ho : IsOpen (K : Set (GL (Fin 3) R)))
    (hk : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (g : GL (Fin 3) R) :
    (∫ q, C.descend (C.left_at hl g) q ∂ν) =
      ∫ x, C.parabolic μ φ (unipotent ((C.s x, 0), 0) * g) ∂μ := by
  rw [C.probability_unique μ hp hs ν hinv]
  change C.borel μ (C.left_at hl g) = _
  rw [C.transitivity μ _ (locallyConstant_at ho hk g).continuous hs]
  simp only [radical, parabolic, unipotent_mul, Semigroup.mul_assoc]

/-- Specialization to an open additive quotient and its normalized Haar measure.
The full quotient is compact by a finite cover, and its probability is the unique
right-invariant one by `probability_unique`. -/
theorem gl3_haar_transitivity [WeaklyLocallyCompactSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CompactSpace A] [SecondCountableTopology A] [BorelSpace A]
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (hp : Continuous C.p) (ho : IsOpenMap C.p) (hs : Measurable C.s)
    (hl : ∀ l, C.lattice l → ∀ g, φ (unipotent l * g) = φ g)
    {K : Subgroup (GL (Fin 3) R)} (hK : IsOpen (K : Set (GL (Fin 3) R)))
    (hk : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (g : GL (Fin 3) R) :
    C.borel μ (C.left_at hl g) =
      ∫ x, C.parabolic μ φ (unipotent ((C.s x, 0), 0) * g) ∂μ := by
  let _ := C.compact_of_open ho
  let _ := C.probability_normalized μ
  exact C.gl3_transitivity μ hp.measurable hs (C.probability μ)
    (C.right_invariant μ hp.measurable hs) hl hK hk g

end Chart

end LFInfra.RepAuto.ThreeBlock
