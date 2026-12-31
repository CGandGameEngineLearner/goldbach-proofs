-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Leaf.Tube.LongLeaves
import GaussianModel.RankTwo.Leaf.Tube.ValueLengths
import GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LineIntegrals
import GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LengthContinuity

noncomputable section
namespace RankTwoForms.Leaf.Tube
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices ValuedField MeasureTheory Congruence.Rows

section
variable {f c : G → ℝ} {a b : ℝ} {𝒰 : Ultrafilter ℝ}

theorem eventually_long {p : G → Prop} : (∀ᶠ g in long, p g) ↔ ∃ R, ∀ g, R ≤ markLen (mark g) → p g := by
  rw [long, (atTop_basis.comap _).eventually_iff]; simp

theorem integrable_cell {f : Adele → ℝ} (c : Continuous f) : IntegrableOn f (Adele.cell 1) :=
  (c.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set fun _ h => mem_closedBall_zero_iff.2 (Adele.norm_le_of_mem_cell le_rfl h)

theorem integrable_leaf (g : G) (m : Measurable f) (b : Bdd f) : IntegrableOn (fun φ : Adele => f (g * slide φ)) (Adele.cell 1) :=
  Integrable.of_bound (m.comp (Continuous.measurable (by fun_prop))).aestronglyMeasurable _ (.of_forall fun _ => b.choose_spec _)

theorem tendsto_short (ρ : ℝ) : Tendsto (fun R => (marked R).real {g | markLen (mark g) < ρ}) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun R => axesConst * (max ρ 1 / R)) (by simp) ?_ (by simpa using (tendsto_id.const_div_atTop (max ρ 1)).const_mul axesConst)
  filter_upwards [eventually_gt_atTop 0] with R r
  refine (measureReal_mono fun g h => ?_).trans (boxLaw_axes r)
  obtain ⟨v, l⟩ := not_forall.1 (mt le_markLen (not_le.2 h))
  exact ⟨0, v, (le_markAt (mark g) 0 v).trans (by simp [r.ne', le_of_not_ge l])⟩

theorem eventually_integral_le (h : ∀ᶠ g in long, ∫ φ in Adele.cell 1, f (g * slide φ) ≤ a) (l : a < b) (m : Measurable f := by fun_prop)
    (B : Bdd f := by fun_prop) : ∀ᶠ R in atTop, ∫ g, f g ∂marked R ≤ b := by
  obtain ⟨ρ, h⟩ := eventually_long.1 h
  obtain ⟨C, k⟩ := id B
  filter_upwards [((tendsto_short ρ).mul_const (C - a)).eventually_le_const (u := b - a) (by simpa), eventually_gt_atTop 0] with R t r
  have := isProbability_markBall (c := 0) r
  have s : MeasurableSet {g : G | markLen (mark g) < ρ} := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have i : Integrable f (marked R) := .of_bound m.aestronglyMeasurable C (.of_forall k)
  have j := (integrable_const (μ := marked R) (C - a)).indicator s
  suffices ∫ g, (f - {g : G | markLen (mark g) < ρ}.indicator fun _ => C - a) g ∂marked R ≤ a by
    rw [integral_sub' i j, integral_indicator_const _ s, smul_eq_mul] at this; linarith
  replace i := i.sub j
  rw [marked, boxLaw_eq, cond_cell_one] at i ⊢
  replace j := i.comp_measurable measurable_horo
  rw [integral_map measurable_horo.aemeasurable i.1]
  refine (integral_prod _ j).trans_le ((integral_mono j.integral_prod_left (integrable_const a) fun y => ?_).trans (by simp))
  obtain ⟨g, e⟩ : ∃ g : G, ∀ θ, horo y θ = g * slide θ := ⟨horo y 0, fun _ => by rw [← horo_add, zero_add]⟩
  by_cases c : markLen (mark g) < ρ
  · simpa [e, c] using integral_mono ((integrable_leaf g m B).sub (integrable_const (C - a))) (integrable_const a) fun φ => by
      dsimp; linarith [le_of_abs_le (k (g * slide φ))]
  · simpa [e, c] using h g (not_lt.1 c)

theorem mean_le_const (u : (𝒰 : Filter ℝ) ≤ atTop) (h : ∀ η > 0, ∀ᶠ g in long, ∫ φ in Adele.cell 1, f (g * slide φ) ≤ a + η)
    (m : Measurable f := by fun_prop) (B : Bdd f := by fun_prop) : mean 𝒰 f ≤ a := le_of_forall_pos_le_add fun η e =>
  le_of_tendsto (tendsto_mean u f) (u (eventually_integral_le (h _ (half_pos e)) (by linarith)))

theorem mean_le_of_long (u : (𝒰 : Filter ℝ) ≤ atTop) (p : ∀ g (a : FldInt), f (g * slide (a : Adele)) = f g)
    (h : ∀ η > 0, ∀ᶠ g in long, ∫ φ in Adele.cell 1, f (g * slide φ) ≤ c g + η) (m : Measurable f := by fun_prop) (B : Bdd f := by fun_prop)
    (m' : Measurable c := by fun_prop) (B' : Bdd c := by fun_prop) : mean 𝒰 f ≤ mean 𝒰 c := by
  rw [← sub_nonpos, ← Weight.map_sub]
  refine mean_le_const u fun η e => ?_
  obtain ⟨R, h⟩ := eventually_long.1 (h η e)
  refine eventually_long.2 ⟨R, fun g l => ?_⟩
  obtain ⟨F, q⟩ : ∃ F : Angle → ℝ, ∀ φ : Adele, f (g * slide φ) = F φ := ⟨fun θ => f (g * slide θ.lift), fun φ => by
    simp only [Angle.lift_coe, sub_eq_add_neg, ← map_neg, slide_add, ← mul_assoc, p]⟩
  have := integral_mono (integrable_const ((∫ θ, F θ) - η)) (integrable_leaf g m' B') fun ψ => by
    simpa [mul_assoc, ← slide_add, q, Angle.integral_cell fun θ => F (ψ + θ), integral_add_left_eq_self] using h (g * slide ψ) (by simpa)
  rw [integral_sub (integrable_leaf g m B) (integrable_leaf g m' B')]
  simp only [q, Angle.integral_cell F]
  simp at this; linarith

theorem integral_circle (f : Angle → ℝ) : ∫ θ, f θ = ∫ φ in Adele.cell 1, f φ := (Angle.integral_cell f).symm

end

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (V : Place 𝓛.toFunctions K)
  (X : Marked 𝓛) {P : Ultrafilter Pt} {𝒰 : Ultrafilter ℝ} {r o : ℝ}

@[fun_prop] theorem bdd_r : Bdd X.r := .of_mem X.r_mem

@[fun_prop] theorem measurable_r : Measurable X.r := X.continuous_r.measurable

theorem tubeContinuous (p : (P : Filter Pt) ≤ generic) : TubeContinuous P (V.tube X) := fun g η e =>
  (X.continuous_fn g η e).mono fun _ h => by simpa [Place.tube] using h.filter_mono p

theorem tendsto_excess_tube (p : (P : Filter Pt) ≤ generic) (g) : Tendsto (fun z => exc ⊤ (V.tube X (g, z))) P (𝓝 (X.r g)) :=
  X.target_fn g ▸ (V.tendsto_target (X.fn_fn g)).mono_left p

theorem isSystem (p : (P : Filter Pt) ≤ generic) (z : 0 < r) (h : (mean 𝒰 fun g => |X.r g - r|) = 0) : IsSystem 𝒰 P ⊤ (V.tube X) r :=
  ⟨inferInstance, tubeContinuous V X p, z, by simpa only [ultrafilterLimitMean_eq (tendsto_excess_tube V X p _)] using h⟩

theorem length_lower (P L L' g) (φ : Adele) : V.length (X.fn g) P L L' φ = tubeLen P (V.tube X) L L' (g * slide φ) := by
  simp only [Place.length, tubeLen, V.tube_lower]

theorem exponent_lower (P L L' g) (φ : Adele) : V.exponent (X.fn g) P L L' φ = tubeExp P (V.tube X) L L' (g * slide φ) := by
  simp only [Place.exponent, tubeExp, length_lower]

@[simp] theorem tubeLen_lower_int (P L L' g) (a : FldInt) : tubeLen P (V.tube X) L L' (g * slide (a : Adele)) = tubeLen P (V.tube X) L L' g := by simp [tubeLen]

@[simp] theorem tubeExp_lower_int (P L L' g) (a : FldInt) : tubeExp P (V.tube X) L L' (g * slide (a : Adele)) = tubeExp P (V.tube X) L L' g := by simp [tubeExp]

variable {V} (O : Origin V) (Y : F.Sub Unit)

theorem short_lower (o g) (φ : Adele) : O.short (X.fn g) Y o φ = O.short (X.fn (g * slide φ)) Y o 0 := by
  simp [Origin.short, Place.length, X.fn_lower, Prod.mk_zero_zero]

@[simp] theorem fn_lower_int (g) (a : FldInt) : X.fn (g * slide (a : Adele)) = X.fn g := by funext; simp [X.fn_lower, Prod.mk_zero_zero]

theorem continuous_short_fn (p : 0 ≤ o) (θ) : Continuous fun g => O.short (X.fn g) Y o θ := Metric.continuous_iff'.2 fun g _ e =>
  have ⟨c, q, l⟩ := exists_pos_mul_lt e o
  (X.continuous_fn g c q).mono fun g' h => (abs_short_sub_le O Y (X.fn_fn g') (X.fn_fn g) p h θ).trans_lt l

theorem bdd_short_fn (p : 0 ≤ o) (θ) : Bdd fun g => O.short (X.fn g) Y o θ := .of_mem (b := o) fun g =>
  (short_mem O Y (X.fn_fn g) p θ).imp_right fun h => h.trans (mul_le_of_le_one_right p (by simpa using (X.r_mem g).2))

end RankTwoForms.Leaf.Tube
