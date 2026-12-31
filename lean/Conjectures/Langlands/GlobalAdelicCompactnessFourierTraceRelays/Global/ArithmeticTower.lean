import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CenterQuotient
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Unfolding

namespace LanglandsBCKit.GlobalInterfaces

/-! The two discrete charts and the compact fiber from arithmetic
representatives. No measure transformation is a field of the input. -/

noncomputable section
namespace LanglandsBCGlobal.Rankin

open MeasureTheory Automorphic Centered

variable {F Q G C Z : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [Group G] {D : Frame F Q G} {B N : Subgroup G}

structure TowerLaws (D : Frame F Q G) (B N : Subgroup G)
    (second : Transversal (image B) (image N) Fˣ) : Prop where
  incl : B ≤ D.rational
  unip : N ≤ B
  diag : ∀ i, D.t i ∈ B
  torus : ∀ i, second.gamma i = quotient (D.t i)
  commute : ∀ u ∈ N, ∀ x, D.n x * u = u * D.n x
  add : ∀ x y, ∃ u ∈ N, D.n x * D.n y = u * D.n (x + y)

def Tower (D : Frame F Q G) (B N : Subgroup G) (C : Type*) :=
  Transversal (image D.rational) (image B) C ×
    {p : Transversal (image B) (image N) Fˣ // TowerLaws D B N p}

namespace Tower

variable (P : Tower D B N C)

abbrev first : Transversal (image D.rational) (image B) C := P.1
abbrev second : Transversal (image B) (image N) Fˣ := P.2.1

theorem laws : TowerLaws D B N P.second := P.2.2

def gamma (c : C) : G := (P.first.mem c).choose

theorem rational (c : C) : P.gamma c ∈ D.rational := (P.first.mem c).choose_spec.1

theorem gammaEq (c : C) : quotient (P.gamma c) = P.first.gamma c := (P.first.mem c).choose_spec.2

include P in
theorem central (t : Q) (g : Adj G) (hg : g ∈ image N) :
    quotient (D.n t) * g = g * quotient (D.n t) := by
  obtain ⟨u, hu, rfl⟩ := hg
  rw [← map_mul, ← map_mul, P.laws.commute u hu t]

variable [MeasurableSpace Z] [MeasurableSpace Q] [MeasurableSpace (Adj G)]

def FiberData (D : Frame F Q G) (N : Subgroup G) (Z : Type*) [MeasurableSpace Z] :=
  {p : (Z → G) × (Z × Q ≃ᵐ Space N) //
    ∀ z x, p.2 (z,x) = point N (D.n x * p.1 z)}

variable (U : FiberData D N Z)

abbrev FiberData.rep : Z → G := U.1.1
abbrev FiberData.coords : Z × Q ≃ᵐ Space N := U.1.2

theorem FiberData.realize (z : Z) (x : Q) :
    U.coords (z,x) = point N (D.n x * U.rep z) := U.2 z x

def unipotentRep (y : Space N) := D.n (U.coords.symm y).2 * U.rep (U.coords.symm y).1

theorem unipotentPoint (y : Space N) : point N (unipotentRep U y) = y := by
  rw [unipotentRep, ← U.realize, Prod.mk.eta, MeasurableEquiv.apply_symm_apply]

theorem translate (z : Z) (x t : Q) :
    U.coords (z, x+t) = leftMove (quotient (D.n t)) (P.central t) (U.coords (z,x)) := by
  rw [U.realize, U.realize, point, point, leftProject, ← map_mul, ← mul_assoc]
  obtain ⟨u, hu, e⟩ := P.laws.add t x
  rw [e, mul_assoc, add_comm t x]
  exact (pointLeft N hu _).symm

variable [MeasurableMul₂ (Adj G)] [MeasurableInv (Adj G)] [MeasurableSingletonClass (Adj G)]
  [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Countable Fˣ] [MeasurableSpace Fˣ] [MeasurableSingletonClass Fˣ]
  [Countable (image B)] [Countable (image N)]
  (s : Section (image D.rational))

omit [MeasurableSpace Q] [Countable Fˣ] [MeasurableSpace Fˣ] [MeasurableSingletonClass Fˣ]
  [Countable (image N)] in
theorem cosetRep (x : Space D.rational) (c : C) :
    ∃ z : Subgroup.center G, ∃ b ∈ B, representative (P.first.smaller s) (P.first.coords s (x,c)) =
      z.val * (b * (P.gamma c * representative s x)) := by
  apply (pointEq _ _ _).mp
  rw [pointRep, point, map_mul, P.gammaEq, repQuotient]
  rfl

theorem torusRep (x : Space B) (i : Fˣ) :
    ∃ z : Subgroup.center G, ∃ u ∈ B, (∀ y, D.n y * u = u * D.n y) ∧
      unipotentRep U (P.second.coords (P.first.smaller s) (x,i)) =
      z.val * (u * (D.t i * representative (P.first.smaller s) x)) := by
  have e : point N (D.t i * representative (P.first.smaller s) x) =
      point N (unipotentRep U (P.second.coords (P.first.smaller s) (x,i))) := by
    rw [unipotentPoint, point, map_mul, ← P.laws.torus, repQuotient]
    rfl
  obtain ⟨z,u,hu,he⟩ := (pointEq _ _ _).mp e
  exact ⟨z,u,P.laws.unip hu,P.laws.commute u hu,he⟩

variable [MeasurableAdd₂ Q] (ν : Measure (Adj G)) [SFinite ν] [ν.IsMulLeftInvariant]
  (μ : Measure Q) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

def charts : Charts D C μ (s.volume ν) ((P.first.smaller s).volume ν)
    ((P.second.smaller (P.first.smaller s)).volume ν)
    (Fiber.marginal U.coords ((P.second.smaller (P.first.smaller s)).volume ν)) := by
  let _ := s.sfinite ν
  let _ := (P.first.smaller s).sfinite ν
  exact ⟨⟨⟨representative s, representative (P.first.smaller s), unipotentRep U, U.rep⟩,
      ⟨B, P.gamma⟩, P.first.coords s, P.second.coords (P.first.smaller s), U.coords⟩,
    { incl := P.laws.incl
      diag := P.laws.diag
      mem := P.rational
      cosetVolume := P.first.preserving s ν
      torusVolume := P.second.preserving _ ν
      fiberVolume := fiberMeasure _ ν U.coords (fun x => quotient (D.n x)) P.central (P.translate U) μ
      cosetRep := P.cosetRep s
      torusRep := P.torusRep U s
      fiberRep := fun z x => by dsimp only; rw [unipotentRep, MeasurableEquiv.symm_apply_apply] }⟩

theorem unfoldQuotient {a b f : G → ℂ} (h : Balance D B a b f)
    (expand : D.Expansion μ a)
    (hb : Integrable (fun x => product a b f (representative (P.first.smaller s) x))
      ((P.first.smaller s).volume ν))
    (hy : Integrable (fun y => D.projected μ a b f (unipotentRep U y))
      ((P.second.smaller (P.first.smaller s)).volume ν)) :
    (P.charts U s ν μ).globalIntegral a b f = (P.charts U s ν μ).unfolded a b f := by
  let _ := s.sfinite ν
  let _ := (P.first.smaller s).sfinite ν
  let _ := (P.second.smaller (P.first.smaller s)).sfinite ν
  let _ : SFinite (Fiber.marginal U.coords ((P.second.smaller (P.first.smaller s)).volume ν)) := by
    unfold Fiber.marginal
    infer_instance
  exact (P.charts U s ν μ).unfolding h expand hb hy

end Tower
end LanglandsBCGlobal.Rankin
end

end LanglandsBCKit.GlobalInterfaces
