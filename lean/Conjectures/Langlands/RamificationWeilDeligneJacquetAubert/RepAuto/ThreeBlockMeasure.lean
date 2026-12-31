import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.ThreeBlockQuotient
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Invariant probability on the three-block quotient

A translation in the two simple roots and a fiberwise central translation
preserve the product of three additive Haar probabilities. Applied to the
matrix multiplication law, this gives right invariance on the orbit space.
-/

noncomputable section

namespace LFInfra.RepAuto.ThreeBlock.Chart

open MeasureTheory Function

variable {R A : Type*} [CommRing R] [AddCommGroup A] (C : Chart R A)

def read : C.Space → Triple A :=
  Quotient.lift C.coord (fun _ _ h => h)

theorem frame_read (q : C.Space) : C.frame (C.read q) = q := by
  induction q using Quotient.inductionOn with
  | _ n => exact C.frame_coord n

theorem read_frame (a : Triple A) : C.read (C.frame a) = a := C.coord_rep a

variable [MeasurableSpace R] [MeasurableSpace A] (μ : Measure A)

/-- Product probability expressed on the left quotient, with its quotient σ-algebra. -/
def probability : Measure C.Space := ((μ.prod μ).prod μ).map C.frame

theorem probability_normalized [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (C.probability μ) := by unfold probability; infer_instance

omit [MeasurableSpace A] in
theorem measurable_project : Measurable C.project := measurable_quotient_mk''

theorem measurable_rep (hs : Measurable C.s) : Measurable C.rep := by
  unfold rep
  fun_prop

theorem measurable_frame (hs : Measurable C.s) : Measurable C.frame :=
  C.measurable_project.comp (C.measurable_rep hs)

variable [MeasurableAdd₂ R] [MeasurableSub₂ R] [MeasurableMul₂ R]

omit [MeasurableAdd₂ R] in
theorem measurable_read (hp : Measurable C.p) (hs : Measurable C.s) : Measurable C.read := by
  apply measurable_from_quotient.mpr
  change Measurable C.coord
  unfold coord
  fun_prop

omit [MeasurableSub₂ R] [MeasurableSpace A] in
theorem measurable_translate (g : Triple R) : Measurable (C.translate g) := by
  apply measurable_from_quotient.mpr
  change Measurable (C.project ∘ (fun n => mul n g))
  apply C.measurable_project.comp
  unfold mul
  fun_prop

variable [MeasurableAdd₂ A] [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]

omit [MeasurableAdd₂ R] in
/-- The central shear is allowed to depend on both base coordinates. -/
theorem map_shift (hp : Measurable C.p) (hs : Measurable C.s)
    {u v : A → R} {w : A × A → R} (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w) (b c : A) (h₁ : ∀ x, C.p (u x) = x + b)
    (h₂ : ∀ y, C.p (v y) = y + c) :
    ((μ.prod μ).prod μ).map (fun a : Triple A =>
      C.project ((u a.1.1, v a.1.2), C.s a.2 + w a.1)) = C.probability μ := by
  let d (xy : A × A) :=
    C.p (w xy - (u xy.1 - C.s (C.p (u xy.1))) * v xy.2)
  have hd : Measurable d := by unfold d; fun_prop
  let T (a : Triple A) : Triple A := ((a.1.1 + b, a.1.2 + c), a.2 + d a.1)
  have hT : MeasurePreserving T ((μ.prod μ).prod μ) ((μ.prod μ).prod μ) := by
    refine ((measurePreserving_add_right μ b).prod
      (measurePreserving_add_right μ c)).skew_product (g := fun xy z => z + d xy) ?_ ?_
    · unfold uncurry
      fun_prop
    · exact Filter.Eventually.of_forall fun xy => map_add_right_eq_self μ (d xy)
  have eq : (fun a : Triple A => C.project ((u a.1.1, v a.1.2), C.s a.2 + w a.1)) =
      C.frame ∘ T := by
    funext a
    rw [← C.frame_coord, comp_apply]
    congr 1
    simp only [coord, T, d, add_sub_assoc, map_add, C.ps, h₁, h₂]
  rw [eq, ← Measure.map_map (C.measurable_frame hs) hT.measurable, hT.map_eq]
  rfl

/-- Right translation on the quotient preserves the constructed probability. -/
theorem right_invariant (hp : Measurable C.p) (hs : Measurable C.s) (g : Triple R) :
    MeasurePreserving (C.translate g) (C.probability μ) (C.probability μ) := by
  refine ⟨C.measurable_translate g, ?_⟩
  unfold probability
  rw [Measure.map_map (C.measurable_translate g) (C.measurable_frame hs)]
  have eq : C.translate g ∘ C.frame = fun a : Triple A =>
      C.project ((C.s a.1.1 + g.1.1, C.s a.1.2 + g.1.2),
        C.s a.2 + (g.2 + C.s a.1.1 * g.1.2)) := by
    funext a
    change C.project (mul (C.rep a) g) = _
    simp only [mul, rep, add_assoc]
  rw [eq]
  exact C.map_shift μ hp hs (u := fun x => C.s x + g.1.1) (v := fun y => C.s y + g.1.2)
    (w := fun xy => g.2 + C.s xy.1 * g.1.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (C.p g.1.1) (C.p g.1.2) (by simp [C.ps]) (by simp [C.ps])

/-- From each starting point, sampling an element with the three additive
probabilities and translating on the right gives the same quotient law. -/
theorem map_orbit (hp : Measurable C.p) (hs : Measurable C.s) (q : C.Space) :
    ((μ.prod μ).prod μ).map (fun a => C.translate (C.rep a) q) = C.probability μ := by
  induction q using Quotient.inductionOn with
  | _ g =>
    have eq : (fun a => C.translate (C.rep a) (C.project g)) = fun a : Triple A =>
        C.project ((g.1.1 + C.s a.1.1, g.1.2 + C.s a.1.2),
          C.s a.2 + (g.2 + g.1.1 * C.s a.1.2)) := by
      funext a
      change C.project (mul g (C.rep a)) = _
      simp only [mul, rep, add_assoc, add_left_comm]
    change ((μ.prod μ).prod μ).map (fun a => C.translate (C.rep a) (C.project g)) = _
    rw [eq]
    exact C.map_shift μ hp hs (u := fun x => g.1.1 + C.s x) (v := fun y => g.1.2 + C.s y)
      (w := fun xy => g.2 + g.1.1 * C.s xy.2) (by fun_prop) (by fun_prop) (by fun_prop)
      (C.p g.1.1) (C.p g.1.2) (by simp [C.ps, add_comm]) (by simp [C.ps, add_comm])

omit [MeasurableAdd₂ A] in
theorem measurable_orbit (hp : Measurable C.p) (hs : Measurable C.s) :
    Measurable (uncurry (fun (q : C.Space) (a : Triple A) => C.translate (C.rep a) q)) := by
  have eq : (fun t : C.Space × Triple A => C.translate (C.rep t.2) t.1) =
      C.project ∘ (fun t => mul (C.rep (C.read t.1)) (C.rep t.2)) := by
    funext t
    exact congrArg (C.translate (C.rep t.2)) (C.frame_read t.1).symm
  unfold uncurry
  rw [eq]
  apply C.measurable_project.comp
  have hr := C.measurable_read hp hs
  have hm := C.measurable_rep hs
  unfold mul
  fun_prop

/-- Uniqueness among all right-invariant probabilities, by averaging orbits
and interchanging the two nonnegative integrals. -/
theorem probability_unique (hp : Measurable C.p) (hs : Measurable C.s)
    (ν : Measure C.Space) [IsProbabilityMeasure ν]
    (hinv : ∀ g, MeasurePreserving (C.translate g) ν ν) : ν = C.probability μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  let m := (μ.prod μ).prod μ
  have horb := C.measurable_orbit hp hs
  have h (q : C.Space) :
      MeasurePreserving (fun a => C.translate (C.rep a) q) m (C.probability μ) :=
    ⟨horb.of_uncurry_left (x := q), C.map_orbit μ hp hs q⟩
  have swap := lintegral_lintegral_swap (μ := ν) (ν := m)
    (f := fun q a => f (C.translate (C.rep a) q)) (hf.comp horb).aemeasurable
  have h₁ (q : C.Space) : (∫⁻ a, f (C.translate (C.rep a) q) ∂m) =
      ∫⁻ q, f q ∂C.probability μ := (h q).lintegral_comp hf
  have h₂ (a : Triple A) : (∫⁻ q, f (C.translate (C.rep a) q) ∂ν) =
      ∫⁻ q, f q ∂ν := (hinv _).lintegral_comp hf
  simpa only [h₁, h₂, lintegral_const, measure_univ, mul_one] using swap.symm

end LFInfra.RepAuto.ThreeBlock.Chart
