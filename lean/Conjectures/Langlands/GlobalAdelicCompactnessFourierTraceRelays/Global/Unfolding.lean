import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Whittaker
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace LanglandsBCKit.GlobalInterfaces

/-! Unfolding with a summable Whittaker expansion. The geometric changes
of variables can be supplied by the arithmetic quotient construction. -/

noncomputable section
namespace LanglandsBCGlobal.Rankin

open MeasureTheory

variable {F Q G C X B Y Z : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [Group G] [MeasurableSpace Q] [MeasurableSpace C] [MeasurableSpace Fˣ]
  [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Z]
  {D : Frame F Q G} {μ : Measure Q}
  {dx : Measure X} {db : Measure B} {dy : Measure Y} {dz : Measure Z}

structure ChartLaws (D : Frame F Q G) (C : Type*) [MeasurableSpace C]
    (μ : Measure Q) (dx : Measure X) (db : Measure B) (dy : Measure Y) (dz : Measure Z)
    (base : X → G) (borel : B → G) (mirabolic : Y → G) (finalRep : Z → G)
    (upper : Subgroup G) (gamma : C → G)
    (cosets : X × C ≃ᵐ B) (torus : B × Fˣ ≃ᵐ Y) (fiber : Z × Q ≃ᵐ Y) : Prop where
  incl : upper ≤ D.rational
  diag : ∀ i, D.t i ∈ upper
  mem : ∀ c, gamma c ∈ D.rational

  cosetVolume : MeasurePreserving cosets (dx.prod Measure.count) db
  torusVolume : MeasurePreserving torus (db.prod Measure.count) dy
  fiberVolume : MeasurePreserving fiber (dz.prod μ) dy
  cosetRep : ∀ x c, ∃ z : Subgroup.center G, ∃ b ∈ upper,
    borel (cosets (x,c)) = z.val * (b * (gamma c * base x))
  torusRep : ∀ b i, ∃ z : Subgroup.center G, ∃ u ∈ upper, (∀ x, D.n x * u = u * D.n x) ∧
    mirabolic (torus (b,i)) = z.val * (u * (D.t i * borel b))
  fiberRep : ∀ r x, mirabolic (fiber (r,x)) = D.n x * finalRep r

def Charts (D : Frame F Q G) (C : Type*) [MeasurableSpace C]
    (μ : Measure Q) (dx : Measure X) (db : Measure B) (dy : Measure Y) (dz : Measure Z) :=
  {p : ((X → G) × (B → G) × (Y → G) × (Z → G)) × (Subgroup G × (C → G)) ×
      (X × C ≃ᵐ B) × (B × Fˣ ≃ᵐ Y) × (Z × Q ≃ᵐ Y) //
    ChartLaws D C μ dx db dy dz p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
      p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2}

theorem sumAlong [Countable C] [MeasurableSingletonClass C] [SFinite dx]
    (e : X × C ≃ᵐ B) (change : MeasurePreserving e (dx.prod Measure.count) db)
    {f : B → ℂ} (hi : Integrable f db) :
    (∫ b, f b ∂db) = ∫ x, ∑' c : C, f (e (x,c)) ∂dx := by
  have hint := change.integrable_comp_of_integrable hi
  rw [← change.integral_comp' f, integral_prod (fun p => f (e p)) hint]
  apply integral_congr_ae
  filter_upwards [hint.prod_right_ae] with x h
  change Integrable (fun y => f (e (x,y))) Measure.count at h
  rw [integral_countable h]
  simp [Measure.real_def]

namespace Charts

variable (T : Charts D C μ dx db dy dz) {a b f : G → ℂ}

abbrev base : X → G := T.1.1.1
abbrev borel : B → G := T.1.1.2.1
abbrev mirabolic : Y → G := T.1.1.2.2.1
abbrev finalRep : Z → G := T.1.1.2.2.2
abbrev upper : Subgroup G := T.1.2.1.1
abbrev gamma : C → G := T.1.2.1.2
abbrev cosets : X × C ≃ᵐ B := T.1.2.2.1
abbrev torus : B × Fˣ ≃ᵐ Y := T.1.2.2.2.1
abbrev fiber : Z × Q ≃ᵐ Y := T.1.2.2.2.2

theorem laws : ChartLaws D C μ dx db dy dz T.base T.borel T.mirabolic T.finalRep
    T.upper T.gamma T.cosets T.torus T.fiber := T.2

def series (f : G → ℂ) (g : G) := ∑' c, f (T.gamma c * g)

def globalIntegral (a b f : G → ℂ) := ∫ x, product a b (T.series f) (T.base x) ∂dx

def unfolded (a b f : G → ℂ) :=
  ∫ r, D.coefficient μ a (T.finalRep r) * D.opposite μ b (T.finalRep r) * f (T.finalRep r) ∂dz

theorem cosetChange (h : Balance D T.upper a b f) (x : X) (c : C) :
    product a b f (T.borel (T.cosets (x,c))) =
      a (T.base x) * b (T.base x) * f (T.gamma c * T.base x) := by
  obtain ⟨z,u,hu,he⟩ := T.laws.cosetRep x c
  rw [product, he, h.central, h.first u (T.laws.incl hu), h.second u (T.laws.incl hu),
    h.sectionInv u hu, h.first _ (T.laws.mem c), h.second _ (T.laws.mem c)]

theorem torusChange (h : Balance D T.upper a b f) (y : B) (i : Fˣ) :
    D.projected μ a b f (T.mirabolic (T.torus (y,i))) =
      D.coefficient μ a (D.t i * T.borel y) * b (T.borel y) * f (T.borel y) := by
  obtain ⟨z,u,hu,hc,he⟩ := T.laws.torusRep y i
  rw [he, Frame.central μ h, Frame.translated μ h T.laws.incl hu hc, Frame.projected,
    h.second _ (D.torus i), h.sectionInv _ (T.laws.diag i)]

theorem unfolding [Countable C] [MeasurableSingletonClass C]
    [Countable Fˣ] [MeasurableSingletonClass Fˣ] [SFinite dx] [SFinite db] [SFinite dz]
    [MeasurableAdd Q] [μ.IsAddLeftInvariant] [SFinite μ]
    (h : Balance D T.upper a b f) (expand : D.Expansion μ a)
    (hb : Integrable (fun r => product a b f (T.borel r)) db)
    (hy : Integrable (fun y => D.projected μ a b f (T.mirabolic y)) dy) :
    T.globalIntegral a b f = T.unfolded a b f := by
  calc
    _ = ∫ r, product a b f (T.borel r) ∂db := by
      rw [sumAlong T.cosets T.laws.cosetVolume hb]
      simp only [cosetChange T h, tsum_mul_left]
      rfl
    _ = ∫ y, D.projected μ a b f (T.mirabolic y) ∂dy := by
      rw [sumAlong T.torus T.laws.torusVolume hy]
      simp only [torusChange T h]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
        (((expand _).mul_right (b (T.borel y))).mul_right (f (T.borel y))).tsum_eq.symm)
    _ = _ := by
      rw [← T.laws.fiberVolume.integral_comp' (fun y => D.projected μ a b f (T.mirabolic y)),
        integral_prod (fun p => D.projected μ a b f (T.mirabolic (T.fiber p)))
          (T.laws.fiberVolume.integrable_comp_of_integrable hy)]
      simp only [unfolded, T.laws.fiberRep, Frame.fiber μ h]

end Charts
end LanglandsBCGlobal.Rankin
end

end LanglandsBCKit.GlobalInterfaces
