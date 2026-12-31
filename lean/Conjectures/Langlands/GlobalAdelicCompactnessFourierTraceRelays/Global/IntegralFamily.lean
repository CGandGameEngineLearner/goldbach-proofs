import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Petersson
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Unfolding

namespace LanglandsBCKit.GlobalInterfaces

/-! Input for the incomplete product on a right interval at one.
Separate the Euler factorization of the unfolded expression from the
regularized limit of the global integral. The latter is measured against
an invariant form, for example the quotient Petersson integral. -/

noncomputable section
namespace LanglandsBCGlobal.Rankin

open MeasureTheory Filter Topology Pole
variable {F Q G C X B Y Z : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [Group G] [MeasurableSpace Q] [MeasurableSpace C] [MeasurableSpace Fˣ]
  [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Z]
  {D : Frame F Q G} {μ : Measure Q}
  {dx : Measure X} {db : Measure B} {dy : Measure Y} {dz : Measure Z}
  {V U T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G U}
  {P : Pair ρ σ} {L : ℂ → ℂ}

structure IntegralLaws (H : Charts D C μ dx db dy dz) (A : Realization ρ) (J : Realization σ)
    (S : P.Samples T) (L : ℂ → ℂ) (sectionAt : T → ℝ → G → ℂ)
    (factor : T → ℝ → ℂ) (value : T → ℂ) : Prop where
  continuation : MeromorphicAt L 1
  limit : ∀ t, Tendsto (factor t) (𝓝[>] 1) (𝓝 (value t))
  unit : ∃ t, value t ≠ 0
  expand : ∀ t, D.Expansion μ (A.coeff (S.first t))
  convergence : ∀ t, ∀ᶠ s : ℝ in 𝓝[>] 1,
    let a := A.coeff (S.first t)
    let b := J.coeff (S.second t)
    let f := sectionAt t s
    Balance D H.upper a b f ∧
    Integrable (fun r => product a b f (H.borel r)) db ∧
    Integrable (fun y => D.projected μ a b f (H.mirabolic y)) dy
  euler : ∀ t, ∀ᶠ s : ℝ in 𝓝[>] 1,
    H.unfolded (A.coeff (S.first t)) (J.coeff (S.second t)) (sectionAt t s) = L s * factor t s
  residue : ∀ t, Tendsto (fun s : ℝ => ((s : ℂ) - 1) *
    H.globalIntegral (A.coeff (S.first t)) (J.coeff (S.second t)) (sectionAt t s))
    (𝓝[>] 1) (𝓝 (S.residue t))

def IntegralFamily (H : Charts D C μ dx db dy dz) (A : Realization ρ) (J : Realization σ)
    (S : P.Samples T) (L : ℂ → ℂ) :=
  {z : (T → ℝ → G → ℂ) × (T → ℝ → ℂ) × (T → ℂ) //
    IntegralLaws H A J S L z.1 z.2.1 z.2.2}

variable [Countable C] [MeasurableSingletonClass C] [Countable Fˣ] [MeasurableSingletonClass Fˣ]
  [SFinite dx] [SFinite db] [SFinite dz] [MeasurableAdd Q] [μ.IsAddLeftInvariant] [SFinite μ]
  {H : Charts D C μ dx db dy dz} {A : Realization ρ} {J : Realization σ}
  {S : P.Samples T}

def IntegralFamily.toFamily (R : IntegralFamily H A J S L) : Family L S.residue := by
  refine ⟨R.1.2,R.2.continuation,R.2.limit,R.2.unit,fun t => ?_⟩
  apply (R.2.residue t).congr'
  filter_upwards [R.2.convergence t, R.2.euler t] with s hs he
  obtain ⟨bal,h₁,h₂⟩ := hs
  rw [H.unfolding bal (R.2.expand t) h₁ h₂, he]

theorem poleIff (R : IntegralFamily H A J S L) :
    Simple L ↔ ∃ t, S.scale t ≠ 0 ∧ P.form (S.first t) (S.second t) ≠ 0 := by
  rw [R.toFamily.detect]
  exact exists_congr fun _ => mul_ne_zero_iff

end LanglandsBCGlobal.Rankin
end

/-! Integrability descends twice from the projected expression. A
constant residue of the Eisenstein series and a majorant against the
two coefficients then give the Petersson residue of the integral. -/

noncomputable section
namespace LanglandsBCGlobal.Rankin

open MeasureTheory Filter Topology

theorem integrableSumAlong {X C B : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace B] [Countable C] [MeasurableSingletonClass C]
    {dx : Measure X} {db : Measure B} [SFinite dx]
    (e : X × C ≃ᵐ B) (change : MeasurePreserving e (dx.prod Measure.count) db)
    {f : B → ℂ} (hi : Integrable f db) :
    Integrable (fun x => ∑' c : C, f (e (x,c))) dx := by
  have hint := change.integrable_comp_of_integrable hi
  apply hint.integral_prod_left.congr
  filter_upwards [hint.prod_right_ae] with x h
  change Integrable (fun y => f (e (x,y))) Measure.count at h
  change (∫ y, f (e (x,y)) ∂Measure.count) = _
  rw [integral_countable h]
  simp [Measure.real_def]

namespace Charts
variable {F Q G C X B Y Z : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [Group G] [MeasurableSpace Q] [MeasurableSpace C] [MeasurableSpace Fˣ]
  [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Z]
  {D : Frame F Q G} {μ : Measure Q}
  {dx : Measure X} {db : Measure B} {dy : Measure Y} {dz : Measure Z}
  (T : Charts D C μ dx db dy dz) {a b f : G → ℂ}

theorem borelIntegrable [Countable Fˣ] [MeasurableSingletonClass Fˣ] [SFinite db]
    (h : Balance D T.upper a b f) (expand : D.Expansion μ a)
    (hy : Integrable (fun y => D.projected μ a b f (T.mirabolic y)) dy) :
    Integrable (fun r => product a b f (T.borel r)) db := by
  have hi := integrableSumAlong T.torus T.laws.torusVolume hy
  simp only [torusChange T h] at hi
  exact hi.congr (Eventually.of_forall fun y =>
    (((expand _).mul_right (b (T.borel y))).mul_right (f (T.borel y))).tsum_eq)

theorem globalIntegrable [Countable C] [MeasurableSingletonClass C] [SFinite dx]
    (h : Balance D T.upper a b f)
    (hb : Integrable (fun r => product a b f (T.borel r)) db) :
    Integrable (fun x => product a b (T.series f) (T.base x)) dx := by
  have hi := integrableSumAlong T.cosets T.laws.cosetVolume hb
  simp only [cosetChange T h,tsum_mul_left] at hi
  exact hi

def Majorized (a b : G → ℂ) (e : ℝ → G → ℂ) : Prop :=
  ∃ m : X → ℝ, Integrable m dx ∧ ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ᵐ x ∂dx,
    ‖((s : ℂ) - 1) * product a b (T.series (e s)) (T.base x)‖ ≤ m x

def ConstantResidue (e : ℝ → G → ℂ) (r : ℂ) : Prop :=
  ∀ᵐ x ∂dx, Tendsto (fun s : ℝ => ((s : ℂ) - 1) * T.series (e s) (T.base x))
    (𝓝[>] 1) (𝓝 r)

theorem residue [Countable C] [MeasurableSingletonClass C] [SFinite dx]
    {e : ℝ → G → ℂ} {r : ℂ}
    (near : ∀ᶠ s : ℝ in 𝓝[>] 1, Balance D T.upper a b (e s) ∧
      Integrable (fun y => product a b (e s) (T.borel y)) db)
    (limit : T.ConstantResidue e r) (bound : T.Majorized a b e) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * T.globalIntegral a b (e s)) (𝓝[>] 1)
      (𝓝 (r * ∫ x, a (T.base x) * b (T.base x) ∂dx)) := by
  obtain ⟨m,hm,dom⟩ := bound
  let F := fun s : ℝ => fun x => ((s : ℂ) - 1) * product a b (T.series (e s)) (T.base x)
  have hmeas : ∀ᶠ s : ℝ in 𝓝[>] 1, AEStronglyMeasurable (F s) dx := by
    filter_upwards [near] with s h
    exact ((T.globalIntegrable h.1 h.2).const_mul _).aestronglyMeasurable
  have he : ∀ᵐ x ∂dx, Tendsto (fun s : ℝ => F s x) (𝓝[>] 1)
      (𝓝 (r * (a (T.base x) * b (T.base x)))) := by
    filter_upwards [limit] with x hx
    apply (hx.mul_const (a (T.base x) * b (T.base x))).congr'
    exact Eventually.of_forall fun s => by
      dsimp only [F,product]
      rw [mul_assoc,mul_comm (T.series (e s) (T.base x))]
  have ht := tendsto_integral_filter_of_dominated_convergence m hmeas dom hm he
  simpa only [F,integral_const_mul,globalIntegral] using ht

end Charts
end LanglandsBCGlobal.Rankin
end

end LanglandsBCKit.GlobalInterfaces
