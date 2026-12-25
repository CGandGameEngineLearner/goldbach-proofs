import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Passage
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Residual
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional residuals on random first-passage sets

The marginal law of a mark and the residual field is given by a kernel.
All mesh tests are jointly measurable. We restrict a bad mesh event to
marks for which its conditional probability is small. This avoids a
measurable selection of a continuum, a test space or a Riesz representative.
The coupling and the laws of the conditional Gaussian pairings remain
explicit hypotheses.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology ProbabilityTheory RealInnerProductSpace

namespace Peres.ConditionalResidual

open Peres.Residual

section ConditionalTails

variable {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {Q : Measure A} [IsProbabilityMeasure Q] {κ : Kernel A B} [IsMarkovKernel κ]

/-- Keep only outcomes for which the conditional probability of s is
at most u. The resulting joint event also has probability at most u. -/
def restrictedBad (κ : Kernel A B) (s : Set (A × B)) (u : ℝ) : Set (A × B) :=
  s ∩ Prod.fst ⁻¹' {a | (κ a).real (Prod.mk a ⁻¹' s) ≤ u}

theorem measurable_restrictedBad {s : Set (A × B)} (hs : MeasurableSet s) (u : ℝ) :
    MeasurableSet (restrictedBad κ s u) :=
  hs.inter (measurable_fst (measurableSet_le
    (Kernel.measurable_kernel_prodMk_left (κ := κ) hs).ennreal_toReal measurable_const))

theorem measure_restrictedBad {s : Set (A × B)} (hs : MeasurableSet s)
    {u : ℝ} (hu : 0 ≤ u) :
    (Q ⊗ₘ κ).real (restrictedBad κ s u) ≤ u := by
  apply (ENNReal.ofReal_le_ofReal_iff hu).mp
  rw [ofReal_measureReal (measure_ne_top _ _), Measure.compProd_apply (measurable_restrictedBad hs u)]
  calc
    _ ≤ ∫⁻ _a, ENNReal.ofReal u ∂Q := by
      refine lintegral_mono fun a ↦ ?_
      by_cases ha : (κ a).real (Prod.mk a ⁻¹' s) ≤ u
      · refine (measure_mono (μ := κ a) (show Prod.mk a ⁻¹' restrictedBad κ s u ⊆
            Prod.mk a ⁻¹' s from fun _ h ↦ h.1)).trans ?_
        exact (ofReal_measureReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal ha)
      · have hempty : Prod.mk a ⁻¹' restrictedBad κ s u = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ ha h.2
        rw [hempty, measure_empty]
        exact bot_le
    _ = _ := by simp

/-- Any almost-everywhere property of the mark lifts to the joint law.
No measurability of the property itself is needed. -/
theorem ae_mark {p : A → Prop} (h : ∀ᵐ a ∂Q, p a) :
    ∀ᵐ z ∂Q ⊗ₘ κ, p z.1 := by
  apply ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable
  change ∀ᵐ a ∂(Q ⊗ₘ κ).fst, p a
  rwa [Measure.fst_compProd]

private theorem absorb_sites {n : ℕ} {A N : ℝ} (hA : 0 ≤ A)
    (hN : N ≤ A * n * (2 : ℝ) ^ (24 * n)) :
    N * (2 * Real.exp (-26 * (n : ℝ))) ≤ 2 * A * Real.exp (-(n : ℝ)) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hp : (2 : ℝ) ^ (24 * n) ≤ Real.exp (24 * (n : ℝ)) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) h2 (24 * n)).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  calc
    _ ≤ A * Real.exp n * Real.exp (24 * (n : ℝ)) * (2 * Real.exp (-26 * (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn hA) hp (by positivity)
        (by positivity))
    _ = 2 * A * (Real.exp n * Real.exp (24 * (n : ℝ)) *
        Real.exp (-26 * (n : ℝ))) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- Eventually every mesh variable whose conditional Gaussian law has
sufficiently small variance satisfies the bound, simultaneously.
The Gaussian law and variance here need only hold at the realized mark. -/
theorem marked_grid {T : ℕ → Finset ι} {X : ℕ → ι → A × B → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (C : ℝ)
    (hcard : ∀ᶠ n in atTop, ((T n).card : ℝ) ≤ L * n * (2 : ℝ) ^ (24 * n))
    (hmeas : ∀ n i, Measurable (X n i)) :
    ∀ᵐ z ∂Q ⊗ₘ κ, ∀ᶠ n in atTop, ∀ i ∈ T n, ∀ v : ℝ≥0,
      HasLaw (fun b ↦ X n i (z.1, b)) (gaussianReal 0 v) (κ z.1) →
      (v : ℝ) ≤ C / n → |X n i z| < C / 2 + 26 := by
  let site (n : ℕ) (i : ι) := {z | C / 2 + 26 ≤ |X n i z|}
  let τ (n : ℕ) := 2 * Real.exp (-26 * (n : ℝ))
  let bad (n : ℕ) := ⋃ i ∈ T n, restrictedBad κ (site n i) (τ n)
  have hms (n : ℕ) (i : ι) : MeasurableSet (site n i) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hmeas n i))
  have tsum : (∑' n, (Q ⊗ₘ κ) (bad n)) ≠ ∞ := by
    apply tail_sum (B := 2 * L)
    filter_upwards [hcard] with n hn
    refine (measureReal_biUnion_finset_le (T n) _).trans ?_
    calc
      _ ≤ ∑ _i ∈ T n, τ n :=
        Finset.sum_le_sum fun i _ ↦ measure_restrictedBad (hms n i) (by unfold τ; positivity)
      _ = (T n).card * τ n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := absorb_sites hL hn
  filter_upwards [ae_eventually_notMem tsum] with z hz
  filter_upwards [hz, eventually_gt_atTop 0] with n hbad hn i hi v hlaw hv
  refine lt_of_not_ge fun hx ↦ hbad (Set.mem_iUnion₂.mpr ⟨i, hi, hx, ?_⟩)
  exact gaussian_tail hlaw hn hv

end ConditionalTails

section MarkedField

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Q : Measure A} [IsProbabilityMeasure Q] {κ : Kernel A B} [IsMarkovKernel κ]
    {H : A → Type*} [∀ a, NormedAddCommGroup (H a)] [∀ a, InnerProductSpace ℝ (H a)]
    {ψ : A → ℝ → ℂ → B → ℝ} {φ : ℂ → ℝ} {S : A → Set ℂ} {K : ℕ} {D M : ℝ}

/-- Simultaneous residual bound under a joint law with a mark and
conditional fields. Only the sample evaluations need to be jointly
measurable. In particular, S need not be a measurable multifunction. -/
theorem marked_residual (hS : ∀ᵐ a ∂Q, ∀ x ∈ S a, ‖x‖ ≤ K)
    (hm : Mollifier φ M) (hD : 0 < D)
    (hrep : ∀ᵐ a ∂Q, LocalLaw (H a) (κ a) (ψ a) φ (S a) D)
    (hmeas : ∀ r : ℝ, ∀ y : ℂ, Measurable (fun z : A × B ↦ ψ z.1 r y z.2))
    (hgrad : ∀ᵐ z ∂Q ⊗ₘ κ, GradientBound (ψ z.1) K z.2) :
    ∀ᵐ z ∂Q ⊗ₘ κ, ∀ᶠ n in atTop, ∀ t ∈ shifts n, ∀ x ∈ S z.1,
      |smoothed (ψ z.1) n t x z.2| ≤ uniformBound M := by
  let X (n : ℕ) (i : ℤ × ℤ × ℤ) (z : A × B) :=
    smoothed (ψ z.1) n i.1 (node n i.2) z.2
  have mx (n : ℕ) (i : ℤ × ℤ × ℤ) : Measurable (X n i) := by
    exact (Finset.measurable_fun_sum (Finset.range n)
      (fun j _ ↦ hmeas (firstRadius n i.1 * (1 / 2) ^ j) (node n i.2))).const_mul _
  have hcard : ∀ᶠ n in atTop,
      ((grid K n).card : ℝ) ≤ (2 * (K : ℝ) + 1) ^ 2 * n * (2 : ℝ) ^ (24 * n) :=
    (eventually_gt_atTop 0).mono fun _ hn ↦ grid_card K hn
  have ha := marked_grid (Q := Q) (κ := κ) (T := grid K) (X := X)
    (by positivity) (varianceConstant M) hcard mx
  filter_upwards [ha, ae_mark (κ := κ) hS, ae_mark (κ := κ) hrep, hgrad]
    with z hz hsize hlocal hreg
  obtain ⟨L, hL, hl⟩ := hreg
  unfold LocalLaw at hlocal
  filter_upwards [hz, hlocal, firstRadius_small hD, eventually_gt_atTop 0,
    (interpolation_decay L).eventually_lt_const zero_lt_one]
    with n hbound hr hR hn herr t ht x hx
  obtain ⟨p, hp, hpx⟩ := mesh_cover n (hsize x hx)
  obtain ⟨c, hc⟩ := hr t ht x hx _ hpx
  obtain ⟨v, hv, hvar⟩ := hc.small_variance hm hn ht hpx (hR t ht)
  have hv' : |smoothed (ψ z.1) n t (node n p) z.2| < varianceConstant M / 2 + 26 :=
    hbound (t, p) (Finset.mem_product.mpr ⟨ht, hp⟩) v hv hvar
  have he := interpolation_error hL hl hn ht (hsize x hx) hpx
  have hab := abs_sub_abs_le_abs_sub (smoothed (ψ z.1) n t x z.2)
    (smoothed (ψ z.1) n t (node n p) z.2)
  unfold uniformBound
  linarith only [hv', he, hab, herr]

end MarkedField

section Recenter

/-- Geometry common to the specified pattern, in physical coordinates. -/
structure Geometry (D : Pattern) (K : ℕ) (d : ℝ) : Prop where
  positive : 0 < d
  connected : ∀ C ∈ D, IsPreconnected C
  diameter : ∀ C ∈ D, 2 * d ≤ Metric.diam C
  bounded : ∀ C ∈ D, ∀ x ∈ C, ‖x‖ ≤ K

/-- All points on eligible continua. There is no choice of a witness. -/
def eligible (D : Pattern) (F : Set ℂ) : Set ℂ :=
  {x | ∃ C ∈ D, C ⊆ F ∧ x ∈ C}

/-- Smooth tests for a Dirichlet space in the complement of F. -/
structure Tests (H : Type*) [NormedAddCommGroup H] (F : Set ℂ) where
  family : Set H
  dense : Dense family
  value : H → ℂ → ℝ
  smooth : ∀ u ∈ family, ContDiff ℝ 1 (value u)
  compact : ∀ u ∈ family, HasCompactSupport (value u)
  vanish : ∀ u ∈ family, ∀ z ∈ F, value u z = 0
  energy : ∀ u ∈ family, (∫ z, ‖fderiv ℝ (value u) z‖ ^ 2) = ‖u‖ ^ 2

variable {H B : Type*} [NormedAddCommGroup H] [MeasurableSpace B]
    {F C : Set ℂ} {D : Pattern} {K : ℕ} {d : ℝ} {x : ℂ}

private theorem translate_energy {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℂ) :
    (∫ z, ‖fderiv ℝ (fun w ↦ f (x + w)) z‖ ^ 2) =
      ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have hd (z : ℂ) : fderiv ℝ (fun w ↦ f (x + w)) z = fderiv ℝ f (x + z) := by
    have ha : HasFDerivAt (fun w ↦ x + w) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_add x
    have hb := ((hf.differentiable (by simp) (x + z)).hasFDerivAt.comp z ha).fderiv
    rw [ContinuousLinearMap.comp_id] at hb
    exact hb
  simp_rw [hd]
  exact integral_add_left_eq_self (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) x

private theorem translate_pair (f φ : ℂ → ℝ) (x y : ℂ) (n : ℕ) (t : ℤ) :
    (∫ z, f z * windowKernel φ n t y z) =
      ∫ z, f (x + z) * windowKernel φ n t (y - x) z := by
  have he (z : ℂ) : windowKernel φ n t y (x + z) = windowKernel φ n t (y - x) z := by
    simp only [windowKernel, Peres.Residual.average, scaled, show y - (x + z) = y - x - z by abel]
  rw [← integral_add_left_eq_self (fun z ↦ f z * windowKernel φ n t y z) x]
  simp only [he]

/-- Translate the tests and the continuum by the same vector. -/
def Tests.recenter (u : Tests H F) (hg : Geometry D K d) (hC : C ∈ D)
    (hCF : C ⊆ F) (hx : x ∈ C) : Core H d where
  obstacle := (fun z ↦ z - x) '' C
  connected := (hg.connected C hC).image _ (by fun_prop)
  contains_zero := ⟨x, hx, sub_self _⟩
  diameter := by
    have ht : Isometry (fun z : ℂ ↦ z - x) :=
      Isometry.of_dist_eq fun a b ↦ by simp only [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [ht.diam_image]
    exact hg.diameter C hC
  tests := u.family
  dense := u.dense
  value := fun h z ↦ u.value h (x + z)
  smooth h hh := (u.smooth h hh).comp (contDiff_const.add contDiff_id)
  compact h hh := (u.compact h hh).comp_homeomorph (Homeomorph.addLeft x)
  vanish := by
    rintro h hh _ ⟨z, hz, rfl⟩
    rw [add_sub_cancel]
    exact u.vanish h hh z (hCF hz)
  energy h hh := (translate_energy (u.smooth h hh) x).trans (u.energy h hh)

variable [InnerProductSpace ℝ H] {P : Measure B}
    {ψ : ℝ → ℂ → B → ℝ} {φ : ℂ → ℝ}

/-- The unshifted test-function specification of the field law. No
variance bound, simultaneous modulus or exceptional set is assumed. -/
def Tests.Gaussian (u : Tests H F) (P : Measure B)
    (ψ : ℝ → ℂ → B → ℝ) (φ : ℂ → ℝ) (K : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ t ∈ shifts n, ∀ y : ℂ, ‖y‖ ≤ (K : ℝ) + 2 →
    ∃ g : H, (∀ h ∈ u.family, ⟪h, g⟫ = ∫ z, u.value h z * windowKernel φ n t y z) ∧
      HasLaw (smoothed ψ n t y) (gaussianReal 0 ⟨‖g‖ ^ 2, sq_nonneg _⟩) P

theorem Tests.Gaussian.localLaw (hg : Geometry D K d) {u : Tests H F}
    (hu : u.Gaussian P ψ φ K) : LocalLaw H P ψ φ (eligible D F) d := by
  unfold LocalLaw
  unfold Tests.Gaussian at hu
  filter_upwards [hu] with n hn t ht x hx y hy
  obtain ⟨C, hC, hCF, hxC⟩ := hx
  have hm : meshError n ≤ 2 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hnorm : ‖y‖ ≤ (K : ℝ) + 2 := by
    linarith [hg.bounded C hC x hxC, norm_sub_norm_le y x]
  obtain ⟨g, hpair, hlaw⟩ := hn t ht y hnorm
  exact ⟨u.recenter hg hC hCF hxC, g,
    fun h hh ↦ (hpair h hh).trans (translate_pair (u.value h) φ x y n t), hlaw⟩

/-- A sufficient condition for the window laws from a single isonormal
process on the energy space. The Riesz pairings and sample identities
are required only for the individual mollifiers. Neither simultaneous
versions nor independence at different radii are required. -/
theorem Tests.gaussian_of_isonormal (u : Tests H F) {M : ℝ} (hm : Mollifier φ M)
    (W : H →ₗ[ℝ] Lp ℝ 2 P)
    (law : ∀ g, HasLaw (⇑(W g)) (gaussianReal 0 ⟨‖g‖ ^ 2, sq_nonneg _⟩) P)
    (pairing : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ y : ℂ, ‖y‖ ≤ (K : ℝ) + 2 →
      ∃ g : H, (∀ h ∈ u.family, ⟪h, g⟫ = ∫ z, u.value h z * scaled φ y r z) ∧
        ψ r y =ᵐ[P] ⇑(W g)) : u.Gaussian P ψ φ K := by
  refine Eventually.of_forall fun n t _ y hy ↦ ?_
  let r (i : ℕ) := firstRadius n t * (1 / 2 : ℝ) ^ i
  have hr (i : ℕ) : 0 < r i ∧ r i ≤ 1 := by
    unfold r
    rw [firstRadius, ← pow_add]
    exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  choose g hpair hW using fun i ↦ pairing (r i) (hr i).1 (hr i).2 y hy
  refine ⟨(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g i, ?_, (law _).congr ?_⟩
  · intro h hh
    have hc := (u.smooth h hh).continuous
    obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport (u.compact h hh).norm
    have hi (i : ℕ) (_ : i ∈ Finset.range n) :
        Integrable (fun z ↦ u.value h z * scaled φ y (r i) z) := by
      have hs : Integrable (scaled φ y (r i)) :=
        Integrable.of_integral_ne_zero ((hm.scaled_mass (hr i).1 y).trans_ne one_ne_zero)
      exact hs.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun z ↦ hC ⟨z, rfl⟩)
    have he (z : ℂ) : u.value h z * windowKernel φ n t y z =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u.value h z * scaled φ y (r i) z := by
      rw [windowKernel, Peres.Residual.average, mul_left_comm, Finset.mul_sum]
    simp_rw [he]
    rw [real_inner_smul_right, inner_sum, integral_const_mul, integral_finsetSum _ hi]
    exact congrArg (fun a : ℝ ↦ (n : ℝ)⁻¹ * a) (Finset.sum_congr rfl fun i _ ↦ hpair i h hh)
  · rw [map_smul, map_sum]
    have hs := Lp.coeFn_smul (n : ℝ)⁻¹ (∑ i ∈ Finset.range n, W (g i))
    have ht := Lp.coeFn_finsetSum (Finset.range n) fun i ↦ W (g i)
    have hu : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, ψ (r i) y ω = W (g i) ω :=
      (eventually_all_finset _).mpr fun i _ ↦ hW i
    filter_upwards [hs, ht, hu] with ω hω hsum hψ
    rw [hω, Pi.smul_apply, hsum, Finset.sum_apply, smul_eq_mul]
    exact congrArg (fun a : ℝ ↦ (n : ℝ)⁻¹ * a) (Finset.sum_congr rfl hψ)

end Recenter

section Passage

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Input for one residual field, at one excursion level.

The ambient sample may include the excursion cloud and other random
variables. Projection to the mark and the residual suffices, so no
conditional independence given the cloud is requested. The scale factor
allows the rotating coordinates to use units multiplied by √2. -/
structure Input (P : Measure Ω) (D : Pattern) (F : Ω → Set ℂ)
    (R : Windows Ω) (L : ℝ) where
  A : Type
  B : Type
  [measA : MeasurableSpace A]
  [measB : MeasurableSpace B]
  Q : Measure A
  [prob : IsProbabilityMeasure Q]
  κ : Kernel A B
  [markov : IsMarkovKernel κ]
  project : Ω → A × B
  projected : HasLaw project (Q ⊗ₘ κ) P
  mark : A → Set ℂ
  covered : ∀ᵐ ω ∂P, F ω ⊆ mark (project ω).1
  K : ℕ
  d : ℝ
  geometry : Geometry D K d
  φ : ℂ → ℝ
  M : ℝ
  mollifier : Mollifier φ M
  H : A → Type
  [normed : ∀ a, NormedAddCommGroup (H a)]
  [inner : ∀ a, InnerProductSpace ℝ (H a)]
  ψ : A → ℝ → ℂ → B → ℝ
  samples : ∀ r : ℝ, ∀ y : ℂ, Measurable (fun z : A × B ↦ ψ z.1 r y z.2)
  conditional : ∀ᵐ a ∂Q, ∃ u : Tests (H a) (mark a), u.Gaussian (κ a) (ψ a) φ K
  gradients : ∀ᵐ z ∂Q ⊗ₘ κ, GradientBound (ψ z.1) K z.2
  scale : ℝ
  allowance : |scale| * uniformBound M ≤ L
  identify : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ∈ shifts n, ∀ x : ℂ, ‖x‖ ≤ K →
    R ω n t x = scale * smoothed (ψ (project ω).1) n t x (project ω).2

section
variable {P : Measure Ω} {D : Pattern} {F : Ω → Set ℂ} {R : Windows Ω} {L : ℝ}
  (u : Input P D F R L)
instance : MeasurableSpace u.A := u.measA
instance : MeasurableSpace u.B := u.measB
instance : IsProbabilityMeasure u.Q := u.prob
instance : IsMarkovKernel u.κ := u.markov
instance (a : u.A) : NormedAddCommGroup (u.H a) := u.normed a
instance (a : u.A) : InnerProductSpace ℝ (u.H a) := u.inner a
end

theorem Input.bound {P : Measure Ω} {D : Pattern} {F : Ω → Set ℂ}
    {R : Windows Ω} {L : ℝ} (u : Input P D F R L) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ∈ shifts n, ∀ C ∈ D, C ⊆ F ω →
      ∀ x ∈ C, |R ω n t x| ≤ L := by
  have hS : ∀ᵐ a ∂u.Q, ∀ x ∈ eligible D (u.mark a), ‖x‖ ≤ u.K := by
    refine ae_of_all _ ?_
    rintro a x ⟨C, hC, _, hx⟩
    exact u.geometry.bounded C hC x hx
  have hr : ∀ᵐ a ∂u.Q,
      LocalLaw (u.H a) (u.κ a) (u.ψ a) u.φ (eligible D (u.mark a)) u.d := by
    filter_upwards [u.conditional] with a ha
    obtain ⟨test, ht⟩ := ha
    exact ht.localLaw u.geometry
  have hb := marked_residual (H := u.H) hS u.mollifier u.geometry.positive hr u.samples u.gradients
  rw [← u.projected.map_eq] at hb
  filter_upwards [ae_of_ae_map u.projected.aemeasurable hb, u.covered, u.identify]
    with ω hω hc hid
  filter_upwards [hω, hid] with n hn hi t ht C hC hsub x hx
  rw [hi t ht x (u.geometry.bounded C hC x hx), abs_mul]
  exact (mul_le_mul_of_nonneg_left (hn t ht x ⟨C, hC, hsub.trans hc, hx⟩)
    (abs_nonneg u.scale)).trans u.allowance

/-- This conclusion has exactly the type of the residual field in
PassageCoupling. The two representations can use different kernels
and different mark spaces. -/
theorem pair {law : ℕ → Measure Ω} {D : Pattern} {F₁ F₂ : ℕ → Ω → Set ℂ}
    {ψ₁ ψ₂ : ℕ → Windows Ω} {M : ℕ → ℝ}
    (one : ∀ k, Input (law k) D (F₁ k) (ψ₁ k) (M k))
    (two : ∀ k, Input (law k) D (F₂ k) (ψ₂ k) (M k)) :
    ∀ k, ∀ᵐ ω ∂law k, ∀ᶠ n in atTop, ∀ t ∈ shifts n,
      ∀ C ∈ D, C ⊆ F₁ k ω ∩ F₂ k ω → ∀ x ∈ C,
        |ψ₁ k ω n t x| ≤ M k ∧ |ψ₂ k ω n t x| ≤ M k := by
  intro k
  filter_upwards [(one k).bound, (two k).bound] with ω h₁ h₂
  filter_upwards [h₁, h₂] with n hn₁ hn₂ t ht C hC hs x hx
  exact ⟨hn₁ t ht C hC (hs.trans inter_subset_left) x hx,
    hn₂ t ht C hC (hs.trans inter_subset_right) x hx⟩

end Passage

end Peres.ConditionalResidual
end
