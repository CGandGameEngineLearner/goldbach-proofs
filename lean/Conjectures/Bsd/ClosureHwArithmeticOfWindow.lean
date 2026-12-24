import Mathlib
import Conjectures.Bsd.ClosureExportErAnalyticCut
import Conjectures.Bsd.ClosureHwExistsEnvGeneral
import Conjectures.Bsd.ClosureHwCelltestsRadial
import Conjectures.Bsd.ClosureHwKernelFactsCofinite
import Conjectures.Bsd.ClosureErCoreContinuedScores
import Conjectures.Bsd.PortErSeparateRadial
import Conjectures.Bsd.PortErRadialImpliesPair

/-!
Window reduction as in OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
RankCircuits/Analytic/HW. We compose the certified cofinite kernel,
score continuation and separate radial criteria. Each universal assertion
supplies its own L-function, so an existence theorem for completions is unnecessary.
-/
open Conjectures.Bsd Filter

noncomputable def AnalyticWindow.project (e : SeedEc.Env) : SeedECEnv.Env :=
  ⟨e.r,e.r_pos,e.rad,e.rad_ne,e.bad,e.ell,e.ell_large,e.C,e.C_large,e.bad_le,e.θ,e.flip⟩

theorem AnalyticWindow.angles (e : SeedEc.Env) (p : Nat.Primes) (hp : 4 < p.val)
    (ht : ∃ a : ℤ, 2 * Real.sqrt p.val * Real.cos (e.angle p) = a) :
    SeedTests.Window.TraceAngle p (e.θ p) := by
  obtain ⟨a,ha⟩ := ht
  refine ⟨hp, ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩, ?_⟩
  by_cases h : e.flip p = true
  · refine ⟨-a,?_⟩
    simp only [SeedEc.Base.angle,ite_eq_left h,Real.cos_add_pi,mul_neg] at ha
    rw [Int.cast_neg,← ha,neg_neg]
  · exact ⟨a,by simpa only [SeedEc.Base.angle,ite_eq_right h] using ha⟩

theorem AnalyticWindow.scores (he : SeedEc.Existence) (hw : SeedTests.HW.Tests)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℕ)
    (hr : (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point) :
    ∃ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), Sᶜ.Finite ∧
      SeedTests.Window.RadialScores S θ r ∧ ∀ p ∈ S, SeedTests.HW.Nice E p (θ p) := by
  obtain ⟨e,he',good⟩ := ClosureHwExistsEnvGeneral he E r hr
  let T := {p : Nat.Primes | SeedTests.HW.Nice E p (e.angle p) ∧
    SeedTests.Window.TraceAngle p (e.θ p)}
  have gt : ∀ᶠ p : Nat.Primes in cofinite, 4 < p.val := by
    change {p : Nat.Primes | 4 < p.val}ᶜ.Finite
    exact ((Set.finite_Iic 4).preimage Subtype.val_injective.injOn).subset
      (fun p h => le_of_not_gt h)
  have hT : T ∈ cofinite := by
    filter_upwards [gt,good] with p hp h
    exact ⟨h.1,angles e p hp h.2⟩
  obtain ⟨S,hST,hS,cell⟩ := hw (project e) r he' T hT
  have score : SeedTests.Window.RadialScores S e.angle r :=
    ClosureHwCelltestsRadial cell hS (fun p hp => (hST hp).2)
      (ClosureHwKernelFactsCofinite S hS)
  exact ⟨S,e.angle,hS,score,fun p hp => (hST hp).1⟩

theorem AnalyticWindow.coeff (q : Nat.Primes × Bool) :
    (if q.2 then (2:ℝ) else 1) = (SeedTests.Window.ppow q : ℝ) := by
  simp [SeedTests.Window.ppow]

theorem AnalyticWindow.radial (he : SeedEc.Existence) (hw : SeedTests.HW.Tests)
    (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] : ErAnalyticCut.HW.Radial E := by
  apply (PortErSeparateRadial E hE).mpr
  intro r hr
  obtain ⟨S,θ,hS,score,nice⟩ := scores he hw E r hr
  have cont := ClosureErCoreContinuedScores (θ := θ) (r := r) (E := E) hS
  simp only [coeff] at cont
  obtain ⟨L,⟨euler,diff⟩,nz,est⟩ := cont ⟨score.poly_K,score.lap_K⟩ nice
  exact ⟨L,euler,fun s hs => ⟨diff hs,nz s hs⟩,est⟩

theorem Conjectures.Bsd.ClosureHwArithmeticOfWindow : (Conjectures.Bsd.ErAnalyticCut.PNT.Effective → Conjectures.Bsd.SeedEc.Existence → Conjectures.Bsd.SeedTests.HW.Tests → Conjectures.Bsd.ErAnalyticCut.Arithmetic) := by
  intro _ he hw E hE
  have h := AnalyticWindow.radial he hw E
  refine ⟨?_,?_,h⟩
  · intro L hl
    exact (PortErRadialImpliesPair E hE h ⟨L,hl⟩).1 L hl
  · intro L Λ hc
    exact (PortErRadialImpliesPair E hE h ⟨L,hc.1⟩).2 L Λ hc
